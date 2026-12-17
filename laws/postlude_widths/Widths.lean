-- SPDX-FileCopyrightText: 2026 Luke Galea
--
-- SPDX-License-Identifier: MIT

module
public import Lynx
public import Elixir.Base
public import Elixir.AshStrangler.UuidV8
public import Erlang.program
public import DecodeBits
public import RoundTrip
@[expose] public section

set_option maxHeartbeats 8000000
set_option maxRecDepth 200000

open Lynx.Term.Bitstring
open Elixir.AshStrangler.UuidV8.RT

namespace Elixir.AshStrangler.UuidV8.W

def fld (x : Nat × Nat) : List Bool := integerBits (x.2 : Int) x.1 false
def packL (xs : List (Nat × Nat)) : List Bool := xs.flatMap fld
def wT (x : Nat × Nat) : Lynx.Term := .integer (x.1 : Int)
def pT (x : Nat × Nat) : Lynx.Term := .integer ((x.2 : Int) - 2 ^ (x.1 - 1))
def Fit (x : Nat × Nat) : Prop := (x.1 = 16 ∨ x.1 = 32 ∨ x.1 = 64) ∧ x.2 < 2 ^ x.1

theorem step_unpack (x : Nat × Nat) (hx : Fit x) (R : List Bool) :
    AshStrangler.UuidV8.«-unpack/2-fun-0-/2» (wT x) (ofBits (fld x ++ R))
      = .ok (Lynx.Term.tuple #[pT x, ofBits R]) := by
  have hlen : (fld x).length = x.1 := by simp [fld]
  have hm := matchInteger_prefix (fld x) R
  rw [hlen] at hm
  have hdec : decodeInteger (fld x) false = x.2 := by
    have := decodeInteger_integerBits x.2 x.1
    simp only [fld]; rw [this]; exact Nat.mod_eq_of_lt hx.2
  rw [hdec] at hm
  simp only [AshStrangler.UuidV8.«-unpack/2-fun-0-/2», wT, pT]
  have hw : x.1 ≥ 1 := by rcases hx.1 with h | h | h <;> omega
  have hsub : (x.1 : Int) - 1 = ((x.1 - 1 : Nat) : Int) := by omega
  rw [hm]
  simp [Lynx.Term.Bitstring.extract_some, matchTail_bits, Erlang.erlang.«-/2», Erlang.erlang.«bsl/2», Erlang.erlang.«-/2_integers», hsub, Int.shiftLeft_eq]


def unpackFun : Lynx.Term := Lynx.Term.function Bool.false "Elixir.AshStrangler.UuidV8" "-unpack/2-fun-0-" 2 #[]

theorem mapfoldl_unpack (depth : Nat) (xs : List (Nat × Nat)) (hxs : ∀ x ∈ xs, Fit x) (R : List Bool) :
    Elixir.Enum.«-map_reduce/3-lists^mapfoldl/2-/3» (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth) (Lynx.Term.list (xs.map wT)) (ofBits (packL xs ++ R)) unpackFun
      = .ok (Lynx.Term.tuple #[Lynx.Term.list (xs.map pT), ofBits R]) := by
  induction xs with
  | nil =>
    simp [packL, Elixir.Enum.«-map_reduce/3-lists^mapfoldl/2-/3», Lynx.Except.guard, Erlang.erlang.«is_function/2», unpackFun]
  | cons x xs ih =>
    have hx := hxs x (by simp)
    have hxs' : ∀ y ∈ xs, Fit y := fun y hy => hxs y (by simp [hy])
    have e : packL (x :: xs) ++ R = fld x ++ (packL xs ++ R) := by simp [packL]
    rw [e]
    simp only [List.map_cons, Lynx.Term.list_cons, Elixir.Enum.«-map_reduce/3-lists^mapfoldl/2-/3»]
    have ih' := ih hxs'
    simp only [unpackFun] at ih' ⊢
    simp [Erlang.program.«Elixir.AshStrangler.UuidV8:-unpack/2-fun-0-/2».pure, step_unpack x hx, ih']



theorem is_list_list (l : List Lynx.Term) : Erlang.erlang.«is_list/1» (Lynx.Term.list l) = .ok (Lynx.Term.atom "true") := by
  cases l <;> simp [Erlang.erlang.«is_list/1»]

theorem unpack_gen (depth : Nat) (xs : List (Nat × Nat)) (hxs : ∀ x ∈ xs, Fit x) (k : Nat) :
    AshStrangler.UuidV8.«unpack/2» (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth)
      (ofBits (packL xs ++ integerBits 0 k false)) (Lynx.Term.list (xs.map wT))
      = .ok (Lynx.Term.tuple #[Lynx.Term.atom "ok", Lynx.Term.list (xs.map pT)]) := by
  have hm := mapfoldl_unpack depth xs hxs (integerBits 0 k false)
  have hmr : Elixir.Enum.«map_reduce/3» (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth) (Lynx.Term.list (xs.map wT)) (ofBits (packL xs ++ integerBits 0 k false)) unpackFun
      = .ok (Lynx.Term.tuple #[Lynx.Term.list (xs.map pT), ofBits (integerBits 0 k false)]) := by
    simp [Elixir.Enum.«map_reduce/3», Lynx.Except.guard, Lynx.Except.guard, is_list_list, hm]
  have hp := matchInteger_prefix (integerBits 0 k false) []
  have hl : (integerBits 0 k false).length = k := by simp
  simp only [hl, List.append_nil] at hp
  have hd : decodeInteger (integerBits 0 k false) false = 0 := by
    have := decodeInteger_integerBits 0 k
    simpa using this
  rw [hd] at hp
  simp only [unpackFun] at hmr
  simp only [AshStrangler.UuidV8.«unpack/2»]
  simp [hmr, bsz, hl, hp, extract_some, matchEnd_bits]


/-- header, 94 payload bits split 20/12/62 and the version and variant bits, as one integer. -/
theorem hLc (a b c N : Nat) (ha : a < 1048576) (hb : b < 4096) (hc : c < 2 ^ 62)
    (hN : N = 2 ^ 100 + a * 2 ^ 80 + 8 * 2 ^ 76 + b * 2 ^ 64 + 2 * 2 ^ 62 + c) :
    integerBits 0 16 false ++ (integerBits 1 12 false ++ (integerBits (a : Int) 20 false ++ (integerBits 8 4 false ++ (integerBits (b : Int) 12 false ++ (integerBits 2 2 false ++ integerBits (c : Int) 62 false))))) =
    integerBits (N : Int) 128 false := by
  have hNd := hN
  rw [show (128 : Nat) = 16 + 112 from rfl, integerBits_add, ← Int.natCast_shiftRight]
  congr 1
  · exact hcong 0 _ 16 (by rw [hNd]; simp only [Nat.shiftRight_eq_div_pow, Nat.reducePow]; omega)
  rw [show (112 : Nat) = 12 + 100 from rfl, integerBits_add, ← Int.natCast_shiftRight]
  congr 1
  · exact hcong 1 _ 12 (by rw [hNd]; simp only [Nat.shiftRight_eq_div_pow, Nat.reducePow]; omega)
  rw [show (100 : Nat) = 20 + 80 from rfl, integerBits_add, ← Int.natCast_shiftRight]
  congr 1
  · exact hcong a _ 20 (by rw [hNd]; simp only [Nat.shiftRight_eq_div_pow, Nat.reducePow]; omega)
  rw [show (80 : Nat) = 4 + 76 from rfl, integerBits_add, ← Int.natCast_shiftRight]
  congr 1
  · exact hcong 8 _ 4 (by rw [hNd]; simp only [Nat.shiftRight_eq_div_pow, Nat.reducePow]; omega)
  rw [show (76 : Nat) = 12 + 64 from rfl, integerBits_add, ← Int.natCast_shiftRight]
  congr 1
  · exact hcong b _ 12 (by rw [hNd]; simp only [Nat.shiftRight_eq_div_pow, Nat.reducePow]; omega)
  rw [show (64 : Nat) = 2 + 62 from rfl, integerBits_add, ← Int.natCast_shiftRight]
  congr 1
  · exact hcong 2 _ 2 (by rw [hNd]; simp only [Nat.shiftRight_eq_div_pow, Nat.reducePow]; omega)
  · exact hcong c _ 62 (by rw [hNd]; simp only [Nat.reducePow] <;> omega)

/-- The three payload fields of a 94-bit integer, rejoined. -/
theorem payload94 (P : Nat) (hP : P < 2 ^ 94) :
    integerBits ((P / 2 ^ 74 : Nat) : Int) 20 false ++ (integerBits ((P / 2 ^ 62 % 4096 : Nat) : Int) 12 false ++ integerBits ((P % 2 ^ 62 : Nat) : Int) 62 false)
      = integerBits (P : Int) 94 false := by
  rw [show (94 : Nat) = 20 + 74 from rfl, integerBits_add, ← Int.natCast_shiftRight]
  congr 1
  · exact hcong _ _ 20 (by simp only [Nat.shiftRight_eq_div_pow, Nat.reducePow] <;> omega)
  rw [show (74 : Nat) = 12 + 62 from rfl, integerBits_add, ← Int.natCast_shiftRight]
  congr 1
  · exact hcong _ _ 12 (by simp only [Nat.shiftRight_eq_div_pow, Nat.reducePow] <;> omega)
  · exact hcong _ _ 62 (by simp only [Nat.reducePow] <;> omega)

open Elixir.AshStrangler.UuidV8 in
theorem split_gen2 (a b c N : Nat)
    (f16 : (N >>> 112) % 2 ^ 16 = 0) (f12 : (N >>> 100) % 2 ^ 12 = 1)
    (fA : (N >>> 80) % 2 ^ 20 = a) (f4 : (N >>> 76) % 2 ^ 4 = 8)
    (fB : (N >>> 64) % 2 ^ 12 = b) (f2 : (N >>> 62) % 2 ^ 2 = 2)
    (fC : (N >>> 0) % 2 ^ 62 = c) :
    «split_bits/1» (ofBits (integerBits (N : Int) 128 false)) =
      Except.ok (Lynx.Term.tuple #[Lynx.Term.atom "ok", Lynx.Term.tuple #[Lynx.Term.integer 0, Lynx.Term.integer 1, ofBits (integerBits (a : Int) 20 false ++ (integerBits (b : Int) 12 false ++ integerBits (c : Int) 62 false))]]) := by
  have hend : matchEnd (ofBits []) = true := by simp [matchEnd_bits]
  simp only [«split_bits/1»]
  rw [decode_bits_mi1 N]
  simp only [extract_some]
  rw [decode_bits_mi2 N]
  simp only [extract_some]
  rw [decode_bits_mi3 N]
  simp only [extract_some]
  rw [decode_bits_mi4 N]
  simp only [extract_some]
  rw [decode_bits_mi5 N]
  simp only [extract_some]
  rw [decode_bits_mi6 N]
  simp only [extract_some]
  rw [decode_bits_mi7 N]
  simp only [extract_some]
  simp only [f16, f12, fA, f4, fB, f2, fC]
  have hz : integerBits (N : Int) 0 false = [] := List.eq_nil_of_length_eq_zero (by simp)
  have hs7 : integerSegment (Lynx.Term.integer ((0 : Nat) : Int)) (Lynx.Term.integer 62) 1 false = Except.ok (ofBits (integerBits ((0 : Nat) : Int) 62 false)) := integerSegment_bits _ 62
  have hs8 : integerSegment (Lynx.Term.integer (a : Int)) (Lynx.Term.integer 20) 1 false = Except.ok (ofBits (integerBits (a : Int) 20 false)) := integerSegment_bits _ 20
  have hs9 : integerSegment (Lynx.Term.integer (b : Int)) (Lynx.Term.integer 12) 1 false = Except.ok (ofBits (integerBits (b : Int) 12 false)) := integerSegment_bits _ 12
  have hs10 : integerSegment (Lynx.Term.integer (c : Int)) (Lynx.Term.integer 62) 1 false = Except.ok (ofBits (integerBits (c : Int) 62 false)) := integerSegment_bits _ 62
  have e8 : Lynx.Term.integer ((8 : Nat) : Int) = Lynx.Term.integer 8 := by simp
  have e2 : Lynx.Term.integer ((2 : Nat) : Int) = Lynx.Term.integer 2 := by simp
  have e1 : Lynx.Term.integer ((1 : Nat) : Int) = Lynx.Term.integer 1 := by simp
  have e0 : Lynx.Term.integer ((0 : Nat) : Int) = Lynx.Term.integer 0 := by simp
  simp only [e8, e2, e1, e0, hz, hend, Except.bind, ↓Lynx.Except.bindReturned, Lynx.Except.pure_eq_ok, pure_bind, reduceCtorEq, hs7, hs8, hs9, hs10, append_bits]

theorem vw_gen (xs : List (Nat × Nat)) (hxs : ∀ x ∈ xs, Fit x) :
    AshStrangler.UuidV8.«valid_widths?/1» (Lynx.Term.list (xs.map wT)) = .ok (Lynx.Term.atom "true") := by
  induction xs with
  | nil => simp [AshStrangler.UuidV8.«valid_widths?/1»]
  | cons x xs ih =>
    have hx := hxs x (by simp)
    have ih' := ih (fun y hy => hxs y (by simp [hy]))
    rcases hx with ⟨h | h | h, _⟩ <;>
      simp [AshStrangler.UuidV8.«valid_widths?/1», wT, h, Lynx.Except.guard, Lynx.Term.isMember, ih']

theorem sw_gen (xs : List (Nat × Nat)) :
    AshStrangler.UuidV8.«sum_widths/1» (Lynx.Term.list (xs.map wT)) = .ok (Lynx.Term.integer ((xs.map (·.1)).sum : Nat)) := by
  induction xs with
  | nil => simp [AshStrangler.UuidV8.«sum_widths/1»]
  | cons x xs ih =>
    simp [AshStrangler.UuidV8.«sum_widths/1», ih, Erlang.erlang.«+/2», wT, Int.natCast_add]

theorem cmp1 (o h : Int) (ho : 0 ≤ o) (hh : 0 ≤ h) : ¬ (compare (o - h) (-h) = Ordering.lt) := by
  rw [Int.compare_eq_lt]; omega

theorem cmp2 (o h : Int) (ho : o < 2 * h) : (compare (o - h) h).isGE = false := by
  have : compare (o - h) h = Ordering.lt := by rw [Int.compare_eq_lt]; omega
  rw [this]; rfl

theorem off_gen (x : Nat × Nat) (hx : Fit x) :
    AshStrangler.UuidV8.«offset!/2» (pT x) (wT x) = .ok (Lynx.Term.integer (x.2 : Int)) := by
  have hw : x.1 ≥ 1 := by rcases hx.1 with h | h | h <;> omega
  have hsub : (x.1 : Int) - 1 = ((x.1 - 1 : Nat) : Int) := by omega
  have hpow : (2 : Int) ^ x.1 = 2 * 2 ^ (x.1 - 1) := by
    have h := Int.pow_succ (2 : Int) (x.1 - 1)
    rw [Nat.succ_eq_add_one, show x.1 - 1 + 1 = x.1 by omega] at h
    omega
  have hlt := hx.2
  have hlt' : (x.2 : Int) < 2 * 2 ^ (x.1 - 1) := by
    rw [← hpow]; exact_mod_cast hlt
  simp [AshStrangler.UuidV8.«offset!/2», wT, pT, Erlang.erlang.«-/2», Erlang.erlang.«bsl/2», Erlang.erlang.«-/1», Erlang.erlang.«</2», Erlang.erlang.«>=/2», Erlang.erlang.«+/2», hsub, Int.shiftLeft_eq, cmp1 (x.2 : Int) (2 ^ (x.1 - 1)) (by omega) (Int.pow_nonneg (by omega) |> fun h => h), cmp2 _ _ hlt']

theorem off_gen' (x : Nat × Nat) (hx : Fit x) :
    AshStrangler.UuidV8.«offset!/2» (pT x) (Lynx.Term.integer (x.1 : Int)) = .ok (Lynx.Term.integer (x.2 : Int)) := off_gen x hx

theorem pp_gen (xs : List (Nat × Nat)) (hxs : ∀ x ∈ xs, Fit x) :
    AshStrangler.UuidV8.«pack_payload/2» (Lynx.Term.list (xs.map wT)) (Lynx.Term.list (xs.map pT))
      = .ok (ofBits (packL xs)) := by
  induction xs with
  | nil =>
    simp [AshStrangler.UuidV8.«pack_payload/2», packL, ofBits]
    rfl
  | cons x xs ih =>
    have hx := hxs x (by simp)
    have ih' := ih (fun y hy => hxs y (by simp [hy]))
    simp [AshStrangler.UuidV8.«pack_payload/2», off_gen' x hx, ih', integerSegment_bits, binarySegment_bits, append_bits, packL, fld, wT]
    simp only [Except.bind, append_bits]

theorem pl_gen (depth : Nat) (xs : List (Nat × Nat)) :
    Elixir.Enum.«predicate_list/3» (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth) (Lynx.Term.list (xs.map pT))
      (Lynx.Term.atom "false") (Lynx.Term.function Bool.false "Elixir.AshStrangler.UuidV8" "-encode/4-fun-0-" 1 #[])
      = .ok (Lynx.Term.atom "false") := by
  induction xs with
  | nil => simp [Elixir.Enum.«predicate_list/3»]
  | cons x xs ih =>
    simp [Elixir.Enum.«predicate_list/3», Lynx.Except.guard, Erlang.program.«Elixir.AshStrangler.UuidV8:-encode/4-fun-0-/1».pure, AshStrangler.UuidV8.«-encode/4-fun-0-/1», Erlang.erlang.«==/2», pT, ih]

theorem any_gen (depth : Nat) (xs : List (Nat × Nat)) :
    Elixir.Enum.«any?/2» (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth) (Lynx.Term.list (xs.map pT))
      (Lynx.Term.function Bool.false "Elixir.AshStrangler.UuidV8" "-encode/4-fun-0-" 1 #[])
      = .ok (Lynx.Term.atom "false") := by
  simp [Elixir.Enum.«any?/2», Lynx.Except.guard, is_list_list, pl_gen]

theorem packL_len (xs : List (Nat × Nat)) : (packL xs).length = (xs.map (·.1)).sum := by
  induction xs with
  | nil => simp [packL]
  | cons x xs ih =>
    simp [packL, fld] at ih ⊢
    try omega

theorem encode_gen (depth : Nat) (x : Nat × Nat) (xs : List (Nat × Nat)) (hxs : ∀ y ∈ x :: xs, Fit y)
    (hsum : ((x :: xs).map (·.1)).sum ≤ 94) (P0 N : Nat) (hP0lt : P0 < 2 ^ 94)
    (hP0 : packL (x :: xs) ++ integerBits 0 (94 - ((x :: xs).map (·.1)).sum) false = integerBits (P0 : Int) 94 false)
    (hN : N = 2 ^ 100 + P0 / 2 ^ 74 * 2 ^ 80 + 8 * 2 ^ 76 + P0 / 2 ^ 62 % 4096 * 2 ^ 64 + 2 * 2 ^ 62 + P0 % 2 ^ 62) :
    AshStrangler.UuidV8.«encode/4» (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth)
      (Lynx.Term.integer 0) (Lynx.Term.integer 1) (Lynx.Term.list ((x :: xs).map wT)) (Lynx.Term.list ((x :: xs).map pT))
      = AshStrangler.UuidV8.«format/1» (ofBits (integerBits (N : Int) 128 false)) := by
  have hv := vw_gen (x :: xs) hxs
  have hs := sw_gen (x :: xs)
  have ha := any_gen depth (x :: xs)
  have hp := pp_gen (x :: xs) hxs
  have hlW : Erlang.erlang.«length/1» (Lynx.Term.list ((x :: xs).map wT)) = .ok (Lynx.Term.integer ((x :: xs).length : Int)) := by
    rw [Erlang.erlang.«length/1_list», List.length_map]
  have hlP : Erlang.erlang.«length/1» (Lynx.Term.list ((x :: xs).map pT)) = .ok (Lynx.Term.integer ((x :: xs).length : Int)) := by
    rw [Erlang.erlang.«length/1_list», List.length_map]
  have hne : Erlang.erlang.«==/2» (Lynx.Term.list ((x :: xs).map wT)) Lynx.Term.nil = .ok (Lynx.Term.atom "false") := by
    simp [Erlang.erlang.«==/2»]
  have hlenP : (packL (x :: xs)).length = ((x :: xs).map (·.1)).sum := packL_len (x :: xs)
  have hsub : (94 : Int) - ((x :: xs).map (·.1)).sum = ((94 - ((x :: xs).map (·.1)).sum : Nat) : Int) := by omega
  have hc : ¬ (compare ((((x :: xs).map (·.1)).sum : Nat) : Int) 94 = Ordering.gt) := by rw [Int.compare_eq_gt]; omega
  generalize Lynx.Term.list ((x :: xs).map wT) = W at *
  generalize Lynx.Term.list ((x :: xs).map pT) = P at *
  generalize ((x :: xs).map (·.1)).sum = S at *
  generalize hL : packL (x :: xs) = L at *
  generalize (x :: xs).length = n at *
  simp (config := {decide := true}) [AshStrangler.UuidV8.«encode/4», AshStrangler.UuidV8.«check_header!/3», hv, hs, ha, hp, hlW, hlP, hne, Lynx.Except.orElse, Lynx.Except.andAlso, Lynx.Except.guard, Erlang.erlang.«not/1», Erlang.erlang.«>/2», Erlang.erlang.«/=/2», Erlang.erlang.«is_integer/1», Erlang.erlang.«>=/2», Erlang.erlang.«=</2», hc, bsz, hlenP, hsub, binarySegment_bits, integerSegment_bits, append_bits]


  simp only [bind, Except.bind, append_bits]
  rw [hP0]
  have mb1 : matchInteger (ofBits (integerBits (P0 : Int) 94 false)) (Lynx.Term.integer 20) 1 false false
      = some (Lynx.Term.integer (((P0 >>> 74) % 2 ^ 20 : Nat) : Int), ofBits (integerBits (P0 : Int) 74 false)) := matchInteger_big P0 20 74
  have mb2 : matchInteger (ofBits (integerBits (P0 : Int) 74 false)) (Lynx.Term.integer 12) 1 false false
      = some (Lynx.Term.integer (((P0 >>> 62) % 2 ^ 12 : Nat) : Int), ofBits (integerBits (P0 : Int) 62 false)) := matchInteger_big P0 12 62
  have mb3 : matchInteger (ofBits (integerBits (P0 : Int) 62 false)) (Lynx.Term.integer 62) 1 false false
      = some (Lynx.Term.integer (((P0 >>> 0) % 2 ^ 62 : Nat) : Int), ofBits (integerBits (P0 : Int) 0 false)) := matchInteger_big P0 62 0
  have hz : integerBits (P0 : Int) 0 false = [] := List.eq_nil_of_length_eq_zero (by simp)
  have hend : matchEnd (ofBits ([] : List Bool)) = true := by simp [matchEnd_bits]
  simp only [mb1, mb2, mb3, extract_some, hz, hend]
  simp only [sg16, sg12, sg20, sg4, sg2, sg62, append_bits]
  have eA : (P0 >>> 74) % 2 ^ 20 = P0 / 2 ^ 74 := by simp only [Nat.shiftRight_eq_div_pow, Nat.reducePow] <;> omega
  have eB : (P0 >>> 62) % 2 ^ 12 = P0 / 2 ^ 62 % 4096 := by simp only [Nat.shiftRight_eq_div_pow, Nat.reducePow] <;> omega
  have eC : (P0 >>> 0) % 2 ^ 62 = P0 % 2 ^ 62 := by simp only [Nat.shiftRight_zero]
  rw [eA, eB, eC, hLc (P0 / 2 ^ 74) (P0 / 2 ^ 62 % 4096) (P0 % 2 ^ 62) N (by omega) (by omega) (by omega) hN]

theorem facts_N (a b c N : Nat) (ha : a < 1048576) (hb : b < 4096) (hc : c < 2 ^ 62)
    (hN : N = 2 ^ 100 + a * 2 ^ 80 + 8 * 2 ^ 76 + b * 2 ^ 64 + 2 * 2 ^ 62 + c) :
    (N >>> 112) % 2 ^ 16 = 0 ∧ (N >>> 100) % 2 ^ 12 = 1 ∧ (N >>> 80) % 2 ^ 20 = a ∧
      (N >>> 76) % 2 ^ 4 = 8 ∧ (N >>> 64) % 2 ^ 12 = b ∧ (N >>> 62) % 2 ^ 2 = 2 ∧ (N >>> 0) % 2 ^ 62 = c := by
  rw [hN]
  clear hN
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [Nat.shiftRight_eq_div_pow, Nat.reducePow] <;> omega

open Elixir.AshStrangler.UuidV8 in
theorem decode_gen (depth : Nat) (x : Nat × Nat) (xs : List (Nat × Nat)) (hxs : ∀ y ∈ x :: xs, Fit y)
    (hsum : ((x :: xs).map (·.1)).sum ≤ 94) (P0 N : Nat) (hP0lt : P0 < 2 ^ 94)
    (hP0 : packL (x :: xs) ++ integerBits 0 (94 - ((x :: xs).map (·.1)).sum) false = integerBits (P0 : Int) 94 false)
    (hN : N = 2 ^ 100 + P0 / 2 ^ 74 * 2 ^ 80 + 8 * 2 ^ 76 + P0 / 2 ^ 62 % 4096 * 2 ^ 64 + 2 * 2 ^ 62 + P0 % 2 ^ 62) :
    «decode_bits/4» (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth)
      (Lynx.Term.integer 0) (Lynx.Term.integer 1) (Lynx.Term.list ((x :: xs).map wT)) (ofBits (integerBits (N : Int) 128 false))
      = .ok (Lynx.Term.tuple #[Lynx.Term.atom "ok", Lynx.Term.list ((x :: xs).map pT)]) := by
  have hv := vw_gen (x :: xs) hxs
  have hs := sw_gen (x :: xs)
  have hu := unpack_gen depth (x :: xs) hxs (94 - ((x :: xs).map (·.1)).sum)
  have hne : Erlang.erlang.«==/2» (Lynx.Term.list ((x :: xs).map wT)) Lynx.Term.nil = .ok (Lynx.Term.atom "false") := by
    simp [Erlang.erlang.«==/2»]
  have hc : ¬ (compare ((((x :: xs).map (·.1)).sum : Nat) : Int) 94 = Ordering.gt) := by rw [Int.compare_eq_gt]; omega
  have hfacts := facts_N (P0 / 2 ^ 74) (P0 / 2 ^ 62 % 4096) (P0 % 2 ^ 62) N (by simp only [Nat.reducePow]; omega) (by omega) (by simp only [Nat.reducePow]; omega) hN
  obtain ⟨f16, f12, fA, f4, fB, f2, fC⟩ := hfacts
  have hsp := split_gen2 (P0 / 2 ^ 74) (P0 / 2 ^ 62 % 4096) (P0 % 2 ^ 62) N f16 f12 fA f4 fB f2 fC
  rw [payload94 P0 hP0lt, ← hP0] at hsp
  obtain ⟨bytesN, validN, hobN⟩ := decode_bits_hob N
  rw [hobN]
  generalize Lynx.Term.list ((x :: xs).map wT) = W at *
  generalize ((x :: xs).map (·.1)).sum = S at *
  rw [hobN] at hsp
  simp (config := {decide := true}) [«decode_bits/4», «check_header!/3», hv, hs, hne, hc, hsp, hu, Lynx.Except.orElse, Lynx.Except.andAlso, Lynx.Except.guard, Erlang.erlang.«not/1», Erlang.erlang.«>/2», Erlang.erlang.«is_integer/1», Erlang.erlang.«>=/2», Erlang.erlang.«=</2», Erlang.erlang.«=:=/2», Erlang.erlang.«and/2»]

theorem exists_P0 (xs : List (Nat × Nat)) (hsum : (xs.map (·.1)).sum ≤ 94) :
    ∃ P0 : Nat, P0 < 2 ^ 94 ∧ packL xs ++ integerBits 0 (94 - (xs.map (·.1)).sum) false = integerBits (P0 : Int) 94 false := by
  have hl : (packL xs ++ integerBits 0 (94 - (xs.map (·.1)).sum) false).length = 94 := by
    simp [packL_len]; omega
  refine ⟨decodeInteger (packL xs ++ integerBits 0 (94 - (xs.map (·.1)).sum) false) false, ?_, ?_⟩
  · have := decodeInteger_lt (packL xs ++ integerBits 0 (94 - (xs.map (·.1)).sum) false)
    rw [hl] at this; exact this
  · have := integerBits_decodeInteger (packL xs ++ integerBits 0 (94 - (xs.map (·.1)).sum) false)
    rw [hl] at this; exact this.symm

open Elixir.AshStrangler.UuidV8 in
theorem round_trip_gen {β : Type} (f : Lynx.Term → Except Lynx.Exception β) (depth : Nat) (x : Nat × Nat) (xs : List (Nat × Nat))
    (hxs : ∀ y ∈ x :: xs, Fit y) (hsum : ((x :: xs).map (·.1)).sum ≤ 94) :
    (do
      let _1 ← «encode/4» (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth)
        (Lynx.Term.integer 0) (Lynx.Term.integer 1) (Lynx.Term.list ((x :: xs).map wT)) (Lynx.Term.list ((x :: xs).map pT))
      let _2 ← «decode/4» (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth)
        (Lynx.Term.integer 0) (Lynx.Term.integer 1) (Lynx.Term.list ((x :: xs).map wT)) _1
      f _2)
      = f (Lynx.Term.tuple #[Lynx.Term.atom "ok", Lynx.Term.list ((x :: xs).map pT)]) := by
  obtain ⟨P0, hP0lt, hP0⟩ := exists_P0 (x :: xs) hsum
  obtain ⟨N, hN⟩ : ∃ N : Nat, N = 2 ^ 100 + P0 / 2 ^ 74 * 2 ^ 80 + 8 * 2 ^ 76 + P0 / 2 ^ 62 % 4096 * 2 ^ 64 + 2 * 2 ^ 62 + P0 % 2 ^ 62 := ⟨_, rfl⟩
  have hN2 : N < 2 ^ 128 := by
    have hP : P0 < 19807040628566084398385987584 := by simpa using hP0lt
    rw [hN]; simp only [Nat.reducePow]; omega
  have he := encode_gen depth x xs hxs hsum P0 N hP0lt hP0 hN
  have hd := decode_gen depth x xs hxs hsum P0 N hP0lt hP0 hN
  have hB : ofBits (integerBits (N : Int) 128 false) = bin (bytesOf N 16) := BR1 N 16
  have hfmt := decode_fmt (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth) (Lynx.Term.integer 0) (Lynx.Term.integer 1) (Lynx.Term.list ((x :: xs).map wT)) N hN2
  rw [he]
  rw [hB] at hd
  have h2 : («format/1» (bin (bytesOf N 16))).bind (fun S => «decode/4» (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth) (Lynx.Term.integer 0) (Lynx.Term.integer 1) (Lynx.Term.list ((x :: xs).map wT)) S)
      = .ok (Lynx.Term.tuple #[Lynx.Term.atom "ok", Lynx.Term.list ((x :: xs).map pT)]) := by
    rw [hfmt, hB]; exact hd
  rw [hB]
  generalize hF : «format/1» (bin (bytesOf N 16)) = F at h2 ⊢
  cases F with
  | error e => simp [Except.bind] at h2
  | ok v =>
    simp only [Except.bind] at h2
    simp only [bind, Except.bind, h2]

theorem andAlso_iff (l r : Except Lynx.Exception Lynx.Term) (b : Bool) :
    Lynx.Except.andAlso l r b = .ok Lynx.Term.true ↔ (l = .ok Lynx.Term.true ∧ r = .ok Lynx.Term.true) := by
  constructor
  · intro h
    cases l with
    | error e => simp [Lynx.Except.andAlso, bind, Except.bind] at h
    | ok v =>
      simp only [Lynx.Except.andAlso, bind, Except.bind] at h
      split at h <;> simp_all [Lynx.Term.true]
  · rintro ⟨hl, hr⟩
    rw [hl]
    simpa [Lynx.Except.andAlso, bind, Except.bind, Lynx.Term.true] using hr

theorem isint_iff (p : Lynx.Term) : Erlang.erlang.«is_integer/1» p = .ok Lynx.Term.true ↔ ∃ n : Int, p = Lynx.Term.integer n := by
  cases p <;> simp [Erlang.erlang.«is_integer/1», Lynx.Term.true, Lynx.Term.false]

theorem ge_iff (n c : Int) : Erlang.erlang.«>=/2» (Lynx.Term.integer n) (Lynx.Term.integer c) = .ok Lynx.Term.true ↔ c ≤ n := by
  simp [Lynx.Term.true, Lynx.Term.false]

theorem le_iff (n c : Int) : Erlang.erlang.«=</2» (Lynx.Term.integer n) (Lynx.Term.integer c) = .ok Lynx.Term.true ↔ n ≤ c := by
  simp [Lynx.Term.true, Lynx.Term.false]

theorem rt_ens (depth : Nat) (x : Nat × Nat) (xs : List (Nat × Nat)) (hxs : ∀ y ∈ x :: xs, Fit y)
    (hsum : ((x :: xs).map (·.1)).sum ≤ 94) (W P : Lynx.Term)
    (hW : W = Lynx.Term.list ((x :: xs).map wT)) (hP : P = Lynx.Term.list ((x :: xs).map pT)) :
    (do
      let _1 ← Elixir.AshStrangler.UuidV8.«encode/4» (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth)
        (Lynx.Term.integer 0) (Lynx.Term.integer 1) W P
      let _2 ← Elixir.AshStrangler.UuidV8.«decode/4» (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth)
        (Lynx.Term.integer 0) (Lynx.Term.integer 1) W _1
      Erlang.erlang.«==/2» _2 (Lynx.Term.tuple #[Lynx.Term.atom "ok", P]))
      = .ok Lynx.Term.true := by
  subst hW hP
  rw [round_trip_gen (fun r => Erlang.erlang.«==/2» r (Lynx.Term.tuple #[Lynx.Term.atom "ok", Lynx.Term.list ((x :: xs).map pT)])) depth x xs hxs hsum]
  simp


/-! The same statements with the estate and kind tag as variables: `e` in 0..0xFFFF and
`t` in 1..0xFFF, exactly the guards of `check_header!/3`. -/

/-- header, 94 payload bits split 20/12/62 and the version and variant bits, as one integer. -/
theorem hLc_net (e t a b c N : Nat) (he : e ≤ 65535) (ht1 : 1 ≤ t) (ht2 : t ≤ 4095) (ha : a < 1048576) (hb : b < 4096) (hc : c < 2 ^ 62)
    (hN : N = e * 2 ^ 112 + t * 2 ^ 100 + a * 2 ^ 80 + 8 * 2 ^ 76 + b * 2 ^ 64 + 2 * 2 ^ 62 + c) :
    integerBits ((e : Nat) : Int) 16 false ++ (integerBits ((t : Nat) : Int) 12 false ++ (integerBits (a : Int) 20 false ++ (integerBits 8 4 false ++ (integerBits (b : Int) 12 false ++ (integerBits 2 2 false ++ integerBits (c : Int) 62 false))))) =
    integerBits (N : Int) 128 false := by
  have hNd := hN
  rw [show (128 : Nat) = 16 + 112 from rfl, integerBits_add, ← Int.natCast_shiftRight]
  congr 1
  · exact hcong e _ 16 (by rw [hNd]; simp only [Nat.shiftRight_eq_div_pow, Nat.reducePow]; omega)
  rw [show (112 : Nat) = 12 + 100 from rfl, integerBits_add, ← Int.natCast_shiftRight]
  congr 1
  · exact hcong t _ 12 (by rw [hNd]; simp only [Nat.shiftRight_eq_div_pow, Nat.reducePow]; omega)
  rw [show (100 : Nat) = 20 + 80 from rfl, integerBits_add, ← Int.natCast_shiftRight]
  congr 1
  · exact hcong a _ 20 (by rw [hNd]; simp only [Nat.shiftRight_eq_div_pow, Nat.reducePow]; omega)
  rw [show (80 : Nat) = 4 + 76 from rfl, integerBits_add, ← Int.natCast_shiftRight]
  congr 1
  · exact hcong 8 _ 4 (by rw [hNd]; simp only [Nat.shiftRight_eq_div_pow, Nat.reducePow]; omega)
  rw [show (76 : Nat) = 12 + 64 from rfl, integerBits_add, ← Int.natCast_shiftRight]
  congr 1
  · exact hcong b _ 12 (by rw [hNd]; simp only [Nat.shiftRight_eq_div_pow, Nat.reducePow]; omega)
  rw [show (64 : Nat) = 2 + 62 from rfl, integerBits_add, ← Int.natCast_shiftRight]
  congr 1
  · exact hcong 2 _ 2 (by rw [hNd]; simp only [Nat.shiftRight_eq_div_pow, Nat.reducePow]; omega)
  · exact hcong c _ 62 (by rw [hNd]; simp only [Nat.reducePow] <;> omega)


open Elixir.AshStrangler.UuidV8 in
theorem split_gen2_net (e t a b c N : Nat)
    (f16 : (N >>> 112) % 2 ^ 16 = e) (f12 : (N >>> 100) % 2 ^ 12 = t)
    (fA : (N >>> 80) % 2 ^ 20 = a) (f4 : (N >>> 76) % 2 ^ 4 = 8)
    (fB : (N >>> 64) % 2 ^ 12 = b) (f2 : (N >>> 62) % 2 ^ 2 = 2)
    (fC : (N >>> 0) % 2 ^ 62 = c) :
    «split_bits/1» (ofBits (integerBits (N : Int) 128 false)) =
      Except.ok (Lynx.Term.tuple #[Lynx.Term.atom "ok", Lynx.Term.tuple #[Lynx.Term.integer ((e : Nat) : Int), Lynx.Term.integer ((t : Nat) : Int), ofBits (integerBits (a : Int) 20 false ++ (integerBits (b : Int) 12 false ++ integerBits (c : Int) 62 false))]]) := by
  have hend : matchEnd (ofBits []) = true := by simp [matchEnd_bits]
  simp only [«split_bits/1»]
  rw [decode_bits_mi1 N]
  simp only [extract_some]
  rw [decode_bits_mi2 N]
  simp only [extract_some]
  rw [decode_bits_mi3 N]
  simp only [extract_some]
  rw [decode_bits_mi4 N]
  simp only [extract_some]
  rw [decode_bits_mi5 N]
  simp only [extract_some]
  rw [decode_bits_mi6 N]
  simp only [extract_some]
  rw [decode_bits_mi7 N]
  simp only [extract_some]
  simp only [f16, f12, fA, f4, fB, f2, fC]
  have hz : integerBits (N : Int) 0 false = [] := List.eq_nil_of_length_eq_zero (by simp)
  have hs7 : integerSegment (Lynx.Term.integer ((0 : Nat) : Int)) (Lynx.Term.integer 62) 1 false = Except.ok (ofBits (integerBits ((0 : Nat) : Int) 62 false)) := integerSegment_bits _ 62
  have hs8 : integerSegment (Lynx.Term.integer (a : Int)) (Lynx.Term.integer 20) 1 false = Except.ok (ofBits (integerBits (a : Int) 20 false)) := integerSegment_bits _ 20
  have hs9 : integerSegment (Lynx.Term.integer (b : Int)) (Lynx.Term.integer 12) 1 false = Except.ok (ofBits (integerBits (b : Int) 12 false)) := integerSegment_bits _ 12
  have hs10 : integerSegment (Lynx.Term.integer (c : Int)) (Lynx.Term.integer 62) 1 false = Except.ok (ofBits (integerBits (c : Int) 62 false)) := integerSegment_bits _ 62
  have e8 : Lynx.Term.integer ((8 : Nat) : Int) = Lynx.Term.integer 8 := by simp
  have e2 : Lynx.Term.integer ((2 : Nat) : Int) = Lynx.Term.integer 2 := by simp
  simp only [e8, e2, hz, hend, Except.bind, ↓Lynx.Except.bindReturned, Lynx.Except.pure_eq_ok, pure_bind, reduceCtorEq, hs7, hs8, hs9, hs10, append_bits]


theorem facts_N_net (e t a b c N : Nat) (he : e ≤ 65535) (ht2 : t ≤ 4095)
    (ha : a < 1048576) (hb : b < 4096) (hc : c < 2 ^ 62)
    (hN : N = e * 2 ^ 112 + t * 2 ^ 100 + a * 2 ^ 80 + 8 * 2 ^ 76 + b * 2 ^ 64 + 2 * 2 ^ 62 + c) :
    (N >>> 112) % 2 ^ 16 = e ∧ (N >>> 100) % 2 ^ 12 = t ∧ (N >>> 80) % 2 ^ 20 = a ∧
      (N >>> 76) % 2 ^ 4 = 8 ∧ (N >>> 64) % 2 ^ 12 = b ∧ (N >>> 62) % 2 ^ 2 = 2 ∧ (N >>> 0) % 2 ^ 62 = c := by
  simp only [Nat.reducePow] at hc
  subst hN
  simp only [Nat.shiftRight_eq_div_pow, Nat.reducePow]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Nat.div_eq_of_lt_le (k := e) (by omega) (by omega)]; omega
  · rw [Nat.div_eq_of_lt_le (k := e * 4096 + t) (by omega) (by omega)]; omega
  · rw [Nat.div_eq_of_lt_le (k := e * 4294967296 + t * 1048576 + a) (by omega) (by omega)]; omega
  · rw [Nat.div_eq_of_lt_le (k := e * 68719476736 + t * 16777216 + a * 16 + 8) (by omega) (by omega)]; omega
  · rw [Nat.div_eq_of_lt_le (k := e * 281474976710656 + t * 68719476736 + a * 65536 + 32768 + b) (by omega) (by omega)]; omega
  · rw [Nat.div_eq_of_lt_le (k := e * 1125899906842624 + t * 274877906944 + a * 262144 + 131072 + b * 4 + 2) (by omega) (by omega)]; omega
  · omega

/-- The header guards of `check_header!/3`, in the shapes the translated code produces. -/
theorem hdr_facts (e t : Nat) (he : e ≤ 65535) (ht1 : 1 ≤ t) (ht2 : t ≤ 4095) :
    (compare ((e : Nat) : Int) 0).isGE = true ∧ (compare ((t : Nat) : Int) 1).isGE = true ∧
    ((e : Nat) : Int) ≤ 65535 ∧ ((t : Nat) : Int) ≤ 4095 ∧ e < 65536 ∧ (0 : Int) ≤ (e : Int) ∧
    (compare ((e : Nat) : Int) 65535).isLE = true ∧ (compare ((t : Nat) : Int) 4095).isLE = true := by
  refine ⟨?_, ?_, by omega, by omega, by omega, by omega, ?_, ?_⟩
  · first
      | simp
      | (have h : ¬ (compare ((e : Nat) : Int) 0 = Ordering.lt) := by rw [Int.compare_eq_lt]; omega
         cases hc : compare ((e : Nat) : Int) 0 <;> simp_all)
  · cases hc : compare ((t : Nat) : Int) 1
    · rw [Int.compare_eq_lt] at hc; omega
    · rfl
    · rfl
  · cases hc : compare ((e : Nat) : Int) 65535
    · rfl
    · rfl
    · rw [Int.compare_eq_gt] at hc; omega
  · cases hc : compare ((t : Nat) : Int) 4095
    · rfl
    · rfl
    · rw [Int.compare_eq_gt] at hc; omega

theorem encode_gen_net (depth : Nat) (e t : Nat) (he : e ≤ 65535) (ht1 : 1 ≤ t) (ht2 : t ≤ 4095) (x : Nat × Nat) (xs : List (Nat × Nat)) (hxs : ∀ y ∈ x :: xs, Fit y)
    (hsum : ((x :: xs).map (·.1)).sum ≤ 94) (P0 N : Nat) (hP0lt : P0 < 2 ^ 94)
    (hP0 : packL (x :: xs) ++ integerBits 0 (94 - ((x :: xs).map (·.1)).sum) false = integerBits (P0 : Int) 94 false)
    (hN : N = e * 2 ^ 112 + t * 2 ^ 100 + P0 / 2 ^ 74 * 2 ^ 80 + 8 * 2 ^ 76 + P0 / 2 ^ 62 % 4096 * 2 ^ 64 + 2 * 2 ^ 62 + P0 % 2 ^ 62) :
    AshStrangler.UuidV8.«encode/4» (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth)
      (Lynx.Term.integer ((e : Nat) : Int)) (Lynx.Term.integer ((t : Nat) : Int)) (Lynx.Term.list ((x :: xs).map wT)) (Lynx.Term.list ((x :: xs).map pT))
      = AshStrangler.UuidV8.«format/1» (ofBits (integerBits (N : Int) 128 false)) := by
  obtain ⟨hG, hG1, hEi, hTi, hE2n, hE1, hLE, hLT⟩ := hdr_facts e t he ht1 ht2
  have hv := vw_gen (x :: xs) hxs
  have hs := sw_gen (x :: xs)
  have ha := any_gen depth (x :: xs)
  have hp := pp_gen (x :: xs) hxs
  have hlW : Erlang.erlang.«length/1» (Lynx.Term.list ((x :: xs).map wT)) = .ok (Lynx.Term.integer ((x :: xs).length : Int)) := by
    rw [Erlang.erlang.«length/1_list», List.length_map]
  have hlP : Erlang.erlang.«length/1» (Lynx.Term.list ((x :: xs).map pT)) = .ok (Lynx.Term.integer ((x :: xs).length : Int)) := by
    rw [Erlang.erlang.«length/1_list», List.length_map]
  have hne : Erlang.erlang.«==/2» (Lynx.Term.list ((x :: xs).map wT)) Lynx.Term.nil = .ok (Lynx.Term.atom "false") := by
    simp [Erlang.erlang.«==/2»]
  have hlenP : (packL (x :: xs)).length = ((x :: xs).map (·.1)).sum := packL_len (x :: xs)
  have hsub : (94 : Int) - ((x :: xs).map (·.1)).sum = ((94 - ((x :: xs).map (·.1)).sum : Nat) : Int) := by omega
  have hc : ¬ (compare ((((x :: xs).map (·.1)).sum : Nat) : Int) 94 = Ordering.gt) := by rw [Int.compare_eq_gt]; omega
  generalize Lynx.Term.list ((x :: xs).map wT) = W at *
  generalize Lynx.Term.list ((x :: xs).map pT) = P at *
  generalize ((x :: xs).map (·.1)).sum = S at *
  generalize hL : packL (x :: xs) = L at *
  generalize (x :: xs).length = n at *
  simp (config := {decide := true}) [he, ht1, ht2, hG, hG1, hEi, hTi, hE2n, hE1, hLE, hLT, AshStrangler.UuidV8.«encode/4», AshStrangler.UuidV8.«check_header!/3», hv, hs, ha, hp, hlW, hlP, hne, Lynx.Except.orElse, Lynx.Except.andAlso, Lynx.Except.guard, Erlang.erlang.«not/1», Erlang.erlang.«>/2», Erlang.erlang.«/=/2», Erlang.erlang.«is_integer/1», Erlang.erlang.«>=/2», Erlang.erlang.«=</2», hc, bsz, hlenP, hsub, binarySegment_bits, integerSegment_bits, append_bits]


  simp only [bind, Except.bind, append_bits]
  rw [hP0]
  have mb1 : matchInteger (ofBits (integerBits (P0 : Int) 94 false)) (Lynx.Term.integer 20) 1 false false
      = some (Lynx.Term.integer (((P0 >>> 74) % 2 ^ 20 : Nat) : Int), ofBits (integerBits (P0 : Int) 74 false)) := matchInteger_big P0 20 74
  have mb2 : matchInteger (ofBits (integerBits (P0 : Int) 74 false)) (Lynx.Term.integer 12) 1 false false
      = some (Lynx.Term.integer (((P0 >>> 62) % 2 ^ 12 : Nat) : Int), ofBits (integerBits (P0 : Int) 62 false)) := matchInteger_big P0 12 62
  have mb3 : matchInteger (ofBits (integerBits (P0 : Int) 62 false)) (Lynx.Term.integer 62) 1 false false
      = some (Lynx.Term.integer (((P0 >>> 0) % 2 ^ 62 : Nat) : Int), ofBits (integerBits (P0 : Int) 0 false)) := matchInteger_big P0 62 0
  have hz : integerBits (P0 : Int) 0 false = [] := List.eq_nil_of_length_eq_zero (by simp)
  have hend : matchEnd (ofBits ([] : List Bool)) = true := by simp [matchEnd_bits]
  simp only [mb1, mb2, mb3, extract_some, hz, hend]
  simp only [sg16, sg12, sg20, sg4, sg2, sg62, append_bits]
  have eA : (P0 >>> 74) % 2 ^ 20 = P0 / 2 ^ 74 := by simp only [Nat.shiftRight_eq_div_pow, Nat.reducePow] <;> omega
  have eB : (P0 >>> 62) % 2 ^ 12 = P0 / 2 ^ 62 % 4096 := by simp only [Nat.shiftRight_eq_div_pow, Nat.reducePow] <;> omega
  have eC : (P0 >>> 0) % 2 ^ 62 = P0 % 2 ^ 62 := by simp only [Nat.shiftRight_zero]
  rw [eA, eB, eC, hLc_net e t (P0 / 2 ^ 74) (P0 / 2 ^ 62 % 4096) (P0 % 2 ^ 62) N he ht1 ht2 (by omega) (by omega) (by omega) hN]


open Elixir.AshStrangler.UuidV8 in
theorem decode_gen_net (depth : Nat) (e t : Nat) (he : e ≤ 65535) (ht1 : 1 ≤ t) (ht2 : t ≤ 4095) (x : Nat × Nat) (xs : List (Nat × Nat)) (hxs : ∀ y ∈ x :: xs, Fit y)
    (hsum : ((x :: xs).map (·.1)).sum ≤ 94) (P0 N : Nat) (hP0lt : P0 < 2 ^ 94)
    (hP0 : packL (x :: xs) ++ integerBits 0 (94 - ((x :: xs).map (·.1)).sum) false = integerBits (P0 : Int) 94 false)
    (hN : N = e * 2 ^ 112 + t * 2 ^ 100 + P0 / 2 ^ 74 * 2 ^ 80 + 8 * 2 ^ 76 + P0 / 2 ^ 62 % 4096 * 2 ^ 64 + 2 * 2 ^ 62 + P0 % 2 ^ 62) :
    «decode_bits/4» (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth)
      (Lynx.Term.integer ((e : Nat) : Int)) (Lynx.Term.integer ((t : Nat) : Int)) (Lynx.Term.list ((x :: xs).map wT)) (ofBits (integerBits (N : Int) 128 false))
      = .ok (Lynx.Term.tuple #[Lynx.Term.atom "ok", Lynx.Term.list ((x :: xs).map pT)]) := by
  obtain ⟨hG, hG1, hEi, hTi, hE2n, hE1, hLE, hLT⟩ := hdr_facts e t he ht1 ht2
  have hv := vw_gen (x :: xs) hxs
  have hs := sw_gen (x :: xs)
  have hu := unpack_gen depth (x :: xs) hxs (94 - ((x :: xs).map (·.1)).sum)
  have hne : Erlang.erlang.«==/2» (Lynx.Term.list ((x :: xs).map wT)) Lynx.Term.nil = .ok (Lynx.Term.atom "false") := by
    simp [Erlang.erlang.«==/2»]
  have hc : ¬ (compare ((((x :: xs).map (·.1)).sum : Nat) : Int) 94 = Ordering.gt) := by rw [Int.compare_eq_gt]; omega
  have hfacts := facts_N_net e t (P0 / 2 ^ 74) (P0 / 2 ^ 62 % 4096) (P0 % 2 ^ 62) N he ht2 (by simp only [Nat.reducePow]; omega) (by omega) (by simp only [Nat.reducePow]; omega) hN
  obtain ⟨f16, f12, fA, f4, fB, f2, fC⟩ := hfacts
  have hsp := split_gen2_net e t (P0 / 2 ^ 74) (P0 / 2 ^ 62 % 4096) (P0 % 2 ^ 62) N f16 f12 fA f4 fB f2 fC
  rw [payload94 P0 hP0lt, ← hP0] at hsp
  obtain ⟨bytesN, validN, hobN⟩ := decode_bits_hob N
  rw [hobN]
  generalize Lynx.Term.list ((x :: xs).map wT) = W at *
  generalize ((x :: xs).map (·.1)).sum = S at *
  rw [hobN] at hsp
  simp (config := {decide := true}) [he, ht1, ht2, hG, hG1, hEi, hTi, hE2n, hE1, hLE, hLT, «decode_bits/4», «check_header!/3», hv, hs, hne, hc, hsp, hu, Lynx.Except.orElse, Lynx.Except.andAlso, Lynx.Except.guard, Erlang.erlang.«not/1», Erlang.erlang.«>/2», Erlang.erlang.«is_integer/1», Erlang.erlang.«>=/2», Erlang.erlang.«=</2», Erlang.erlang.«=:=/2», Erlang.erlang.«and/2»]


open Elixir.AshStrangler.UuidV8 in
theorem round_trip_gen_net {β : Type} (f : Lynx.Term → Except Lynx.Exception β) (depth : Nat) (e t : Nat) (he : e ≤ 65535) (ht1 : 1 ≤ t) (ht2 : t ≤ 4095) (x : Nat × Nat) (xs : List (Nat × Nat))
    (hxs : ∀ y ∈ x :: xs, Fit y) (hsum : ((x :: xs).map (·.1)).sum ≤ 94) :
    (do
      let _1 ← «encode/4» (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth)
        (Lynx.Term.integer ((e : Nat) : Int)) (Lynx.Term.integer ((t : Nat) : Int)) (Lynx.Term.list ((x :: xs).map wT)) (Lynx.Term.list ((x :: xs).map pT))
      let _2 ← «decode/4» (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth)
        (Lynx.Term.integer ((e : Nat) : Int)) (Lynx.Term.integer ((t : Nat) : Int)) (Lynx.Term.list ((x :: xs).map wT)) _1
      f _2)
      = f (Lynx.Term.tuple #[Lynx.Term.atom "ok", Lynx.Term.list ((x :: xs).map pT)]) := by
  obtain ⟨P0, hP0lt, hP0⟩ := exists_P0 (x :: xs) hsum
  obtain ⟨N, hN⟩ : ∃ N : Nat, N = e * 2 ^ 112 + t * 2 ^ 100 + P0 / 2 ^ 74 * 2 ^ 80 + 8 * 2 ^ 76 + P0 / 2 ^ 62 % 4096 * 2 ^ 64 + 2 * 2 ^ 62 + P0 % 2 ^ 62 := ⟨_, rfl⟩
  have hN2 : N < 2 ^ 128 := by
    have hP : P0 < 19807040628566084398385987584 := by simpa using hP0lt
    rw [hN]; simp only [Nat.reducePow]; omega
  have hEnc := encode_gen_net depth e t he ht1 ht2 x xs hxs hsum P0 N hP0lt hP0 hN
  have hd := decode_gen_net depth e t he ht1 ht2 x xs hxs hsum P0 N hP0lt hP0 hN
  have hB : ofBits (integerBits (N : Int) 128 false) = bin (bytesOf N 16) := BR1 N 16
  have hfmt := decode_fmt (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth) (Lynx.Term.integer ((e : Nat) : Int)) (Lynx.Term.integer ((t : Nat) : Int)) (Lynx.Term.list ((x :: xs).map wT)) N hN2
  rw [hEnc]
  rw [hB] at hd
  have h2 : («format/1» (bin (bytesOf N 16))).bind (fun S => «decode/4» (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth) (Lynx.Term.integer ((e : Nat) : Int)) (Lynx.Term.integer ((t : Nat) : Int)) (Lynx.Term.list ((x :: xs).map wT)) S)
      = .ok (Lynx.Term.tuple #[Lynx.Term.atom "ok", Lynx.Term.list ((x :: xs).map pT)]) := by
    rw [hfmt, hB]; exact hd
  rw [hB]
  generalize hF : «format/1» (bin (bytesOf N 16)) = F at h2 ⊢
  cases F with
  | error e => simp [Except.bind] at h2
  | ok v =>
    simp only [Except.bind] at h2
    simp only [bind, Except.bind, h2]


theorem rt_ens_net (depth : Nat) (e t : Nat) (he : e ≤ 65535) (ht1 : 1 ≤ t) (ht2 : t ≤ 4095) (x : Nat × Nat) (xs : List (Nat × Nat)) (hxs : ∀ y ∈ x :: xs, Fit y)
    (hsum : ((x :: xs).map (·.1)).sum ≤ 94) (W P : Lynx.Term)
    (hW : W = Lynx.Term.list ((x :: xs).map wT)) (hP : P = Lynx.Term.list ((x :: xs).map pT)) :
    (do
      let _1 ← Elixir.AshStrangler.UuidV8.«encode/4» (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth)
        (Lynx.Term.integer ((e : Nat) : Int)) (Lynx.Term.integer ((t : Nat) : Int)) W P
      let _2 ← Elixir.AshStrangler.UuidV8.«decode/4» (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth)
        (Lynx.Term.integer ((e : Nat) : Int)) (Lynx.Term.integer ((t : Nat) : Int)) W _1
      Erlang.erlang.«==/2» _2 (Lynx.Term.tuple #[Lynx.Term.atom "ok", P]))
      = .ok Lynx.Term.true := by
  subst hW hP
  rw [round_trip_gen_net (fun r => Erlang.erlang.«==/2» r (Lynx.Term.tuple #[Lynx.Term.atom "ok", Lynx.Term.list ((x :: xs).map pT)])) depth e t he ht1 ht2 x xs hxs hsum]
  simp


end Elixir.AshStrangler.UuidV8.W

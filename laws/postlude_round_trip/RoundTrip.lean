-- SPDX-FileCopyrightText: 2026 Luke Galea
--
-- SPDX-License-Identifier: MIT

module
public import Lynx
public import Elixir.Base
public import Elixir.AshStrangler.UuidV8
public import Erlang.program
@[expose] public section

set_option maxHeartbeats 8000000
set_option maxRecDepth 200000

namespace Elixir.AshStrangler.UuidV8.RT

open Lynx.Term.Bitstring

abbrev bin (bs : List UInt8) : Lynx.Term := .bitstring ⟨bs.toArray⟩ 0 (valid_aligned _)

def hexChar (n : Nat) : Nat := if n < 10 then 48 + n else 87 + n
def pairV (c : Nat) : Nat := hexChar (c / 16) * 256 + hexChar (c % 16)

def tblChk (c : Nat) : Bool :=
  match Erlang.erlang.«element/2» (Lynx.Term.integer ((c + 1 : Nat) : Int)) Elixir.Base.lynx_literal_mlzumwm4 with
  | .ok (Lynx.Term.integer k) => k == ((pairV c : Nat) : Int)
  | _ => false

set_option maxRecDepth 100000 in
theorem tblAll : ∀ c : Fin 256, tblChk c.val = true := by decide +kernel

theorem tbl (c : Nat) (hc : c < 256) :
    Erlang.erlang.«element/2» (Lynx.Term.integer ((c + 1 : Nat) : Int)) Elixir.Base.lynx_literal_mlzumwm4
      = Except.ok (Lynx.Term.integer ((pairV c : Nat) : Int)) := by
  have h := tblAll ⟨c, hc⟩
  simp only [tblChk] at h
  split at h
  · rename_i k hk
    simp at h
    rw [hk, h]
  · contradiction

theorem hcong (a b w : Nat) (h : a % 2 ^ w = b % 2 ^ w) :
    integerBits (a : Int) w false = integerBits (b : Int) w false := by
  have ha := integerBits_decodeInteger (integerBits (a : Int) w false)
  have hb := integerBits_decodeInteger (integerBits (b : Int) w false)
  rw [integerBits_length, decodeInteger_integerBits] at ha hb
  rw [h] at ha
  rw [← ha, hb]

theorem ofBits_byte (x : UInt8) : ofBits (integerBits (x.toNat : Int) 8 false) = bin [x] := by
  have h := integerSegment_byte x
  have h' := integerSegment_bits (x.toNat : Int) 8
  have h2 : (Except.ok (ofBits (integerBits (x.toNat : Int) 8 false)) : Except Lynx.Exception Lynx.Term) = Except.ok (Lynx.Term.bitstring ⟨#[x]⟩ 0 (valid_aligned _)) := h'.symm.trans h
  exact Except.ok.inj h2

theorem integerSegment_16 (v : Nat) :
    integerSegment (Lynx.Term.integer (v : Int)) (Lynx.Term.integer 16) 1 false
      = .ok (bin [UInt8.ofNat (v / 256), UInt8.ofNat v]) := by
  refine (integerSegment_bits (v : Int) 16).trans ?_
  have hs : integerBits (v : Int) 16 false = integerBits ((v >>> 8 : Nat) : Int) 8 false ++ integerBits (v : Int) 8 false := by
    rw [show (16 : Nat) = 8 + 8 from rfl, integerBits_add, ← Int.natCast_shiftRight]
  have h1 : integerBits ((v >>> 8 : Nat) : Int) 8 false = integerBits ((UInt8.ofNat (v / 256)).toNat : Int) 8 false := by
    apply hcong
    simp [Nat.shiftRight_eq_div_pow]
  have h2 : integerBits (v : Int) 8 false = integerBits ((UInt8.ofNat v).toNat : Int) 8 false := by
    apply hcong
    simp
  rw [hs, h1, h2]
  have := append_bits (integerBits ((UInt8.ofNat (v / 256)).toNat : Int) 8 false) (integerBits ((UInt8.ofNat v).toNat : Int) 8 false)
  rw [ofBits_byte, ofBits_byte, append_bytes] at this
  exact congrArg _ (Except.ok.inj this.symm)

def pb (c : UInt8) : List UInt8 := [UInt8.ofNat (pairV c.toNat / 256), UInt8.ofNat (pairV c.toNat)]

theorem tblU (c : UInt8) :
    Erlang.erlang.«element/2» (Lynx.Term.integer ((c.toNat : Int) + 1)) Elixir.Base.lynx_literal_mlzumwm4
      = Except.ok (Lynx.Term.integer ((pairV c.toNat : Nat) : Int)) := by
  have := tbl c.toNat c.toNat_lt
  simpa using this

theorem matchTail_bin (bs : List UInt8) : matchTail (bin bs) (Lynx.Term.atom "all") 8 = true := by
  simp [matchTail, bitSize]
  split <;> omega

theorem bseg (acc : List UInt8) : binarySegment (bin acc) (Lynx.Term.atom "all") 8 = .ok (bin acc) :=
  binarySegment_aligned _

theorem iseg (c : UInt8) :
    integerSegment (Lynx.Term.integer ((pairV c.toNat : Nat) : Int)) (Lynx.Term.integer 16) 1 false = .ok (bin (pb c)) :=
  integerSegment_16 _

theorem enc0 (acc : Lynx.Term) :
    Elixir.Base.«encode16lower/2» (Lynx.Term.bitstring ⟨#[]⟩ 0 (valid_aligned _)) acc = .ok acc := by
  rw [Elixir.Base.«encode16lower/2»]
  simp [matchInteger_byte_nil, matchEnd_byte_nil]

theorem enc4 (b1 b2 b3 b4 : UInt8) (acc : List UInt8) :
    Elixir.Base.«encode16lower/2» (bin [b1, b2, b3, b4]) (bin acc)
      = .ok (bin (acc ++ (pb b1 ++ (pb b2 ++ (pb b3 ++ pb b4))))) := by
  rw [Elixir.Base.«encode16lower/2»]
  simp [matchInteger_byte, matchInteger_byte_nil, matchTail_bin, tblU, bseg, iseg, append_bytes, Except.bind, enc0]

theorem enc2 (b1 b2 : UInt8) (acc : List UInt8) :
    Elixir.Base.«encode16lower/2» (bin [b1, b2]) (bin acc)
      = .ok (bin (acc ++ (pb b1 ++ pb b2))) := by
  rw [Elixir.Base.«encode16lower/2»]
  simp [matchInteger_byte, matchInteger_byte_nil, matchTail_bin, tblU, bseg, iseg, append_bytes, Except.bind, enc0]

theorem enc6 (b1 b2 b3 b4 b5 b6 : UInt8) (acc : List UInt8) :
    Elixir.Base.«encode16lower/2» (bin [b1, b2, b3, b4, b5, b6]) (bin acc)
      = .ok (bin (acc ++ (pb b1 ++ (pb b2 ++ (pb b3 ++ (pb b4 ++ (pb b5 ++ pb b6))))))) := by
  rw [Elixir.Base.«encode16lower/2»]
  simp [matchInteger_byte, matchInteger_byte_nil, matchTail_bin, tblU, bseg, iseg, append_bytes, Except.bind, enc2]

theorem toBits_app (l r : List UInt8) :
    toBits ⟨(l ++ r).toArray⟩ 0 = toBits ⟨l.toArray⟩ 0 ++ toBits ⟨r.toArray⟩ 0 := by
  have h1 := append_eq_bitwise (bin l) (bin r)
  have h2 : append (bin l) (bin r) = .ok (bin (l ++ r)) := append_bytes l r
  rw [h1] at h2
  have h3 : ofBits (toBits ⟨l.toArray⟩ 0 ++ toBits ⟨r.toArray⟩ 0) = Lynx.Term.bitstring ⟨(l ++ r).toArray⟩ 0 (valid_aligned _) := Except.ok.inj h2
  rw [← ofBits_toBits_aligned] at h3
  have h4 := congrArg (fun t => match t with | .bitstring bytes last _ => toBits bytes last | _ => []) h3
  simp only [ofBits, pack_toBits] at h4
  exact h4.symm

theorem matchBinary_bin (l r : List UInt8) :
    matchBinary (bin (l ++ r)) (Lynx.Term.integer (l.length : Int)) 8 = some (bin l, bin r) := by
  rw [matchBinary_eq_bitwise]
  simp only [bin]
  have hl : (toBits ⟨l.toArray⟩ 0).length = l.length * 8 := by
    rw [toBits_length_aligned]; simp [ByteArray.size]
  rw [toBits_app]
  have ht : (toBits ⟨l.toArray⟩ 0 ++ toBits ⟨r.toArray⟩ 0).take (l.length * 8) = toBits ⟨l.toArray⟩ 0 := by
    rw [List.take_append_of_le_length (by omega)]; rw [List.take_of_length_le (by omega)]
  have hd : (toBits ⟨l.toArray⟩ 0 ++ toBits ⟨r.toArray⟩ 0).drop (l.length * 8) = toBits ⟨r.toArray⟩ 0 := by
    rw [← hl, List.drop_left]
  simp [ht, hd, hl, ofBits_toBits_aligned, toBits_length_aligned, ByteArray.size]

theorem matchTail_len (bs : List UInt8) :
    matchTail (bin bs) (Lynx.Term.integer (bs.length : Int)) 8 = true := by
  simp [matchTail, bitSize]
  split
  · rename_i h
    have := congrArg ByteArray.size h
    simp [ByteArray.size] at this
    simp [this]
  · simp [ByteArray.size]

theorem kf : Erlang.lists.«keyfind/3» (Lynx.Term.atom "case") (Lynx.Term.integer 1)
    (Lynx.Term.list [Lynx.Term.tuple #[Lynx.Term.atom "case", Lynx.Term.atom "lower"]])
    = .ok (Lynx.Term.tuple #[Lynx.Term.atom "case", Lynx.Term.atom "lower"]) := by
  first | rfl | decide | simp [Erlang.lists.«keyfind/3»]

theorem ceq : Lynx.Term.compareExact ((Lynx.Term.atom "case").nesting + 1) (Lynx.Term.atom "case") (Lynx.Term.atom "case") = Ordering.eq := by
  decide +kernel

theorem hex_eq (bs : List UInt8) :
    Elixir.AshStrangler.UuidV8.«hex/1» (bin bs) = Elixir.Base.«encode16lower/2» (bin bs) (bin []) := by
  simp [Elixir.AshStrangler.UuidV8.«hex/1», Elixir.Base.«encode16/2», Elixir.Keyword.«get/3»]
  rw [kf]
  simp [Lynx.Term.fuel, ceq]

theorem mb4 (l r : List UInt8) (h : l.length = 4) :
    matchBinary (bin (l ++ r)) (Lynx.Term.integer 4) 8 = some (bin l, bin r) := by
  have := matchBinary_bin l r
  rw [h] at this
  exact this

theorem mb2 (l r : List UInt8) (h : l.length = 2) :
    matchBinary (bin (l ++ r)) (Lynx.Term.integer 2) 8 = some (bin l, bin r) := by
  have := matchBinary_bin l r
  rw [h] at this
  exact this

theorem mb4' (a1 a2 a3 a4 : UInt8) (r : List UInt8) :
    matchBinary (bin (a1 :: a2 :: a3 :: a4 :: r)) (Lynx.Term.integer 4) 8 = some (bin [a1, a2, a3, a4], bin r) :=
  mb4 [a1, a2, a3, a4] r rfl

theorem mb2' (a1 a2 : UInt8) (r : List UInt8) :
    matchBinary (bin (a1 :: a2 :: r)) (Lynx.Term.integer 2) 8 = some (bin [a1, a2], bin r) :=
  mb2 [a1, a2] r rfl

theorem mt6 (l : List UInt8) (h : l.length = 6) :
    matchTail (bin l) (Lynx.Term.integer 6) 8 = true := by
  have := matchTail_len l
  rw [h] at this
  exact this

theorem iseg45 : integerSegment (Lynx.Term.integer 45) (Lynx.Term.integer 8) 1 false = .ok (bin [45]) := by
  simpa using integerSegment_byte 45

theorem fmt (a1 a2 a3 a4 b1 b2 c1 c2 d1 d2 e1 e2 e3 e4 e5 e6 : UInt8) :
    Elixir.AshStrangler.UuidV8.«format/1» (bin [a1, a2, a3, a4, b1, b2, c1, c2, d1, d2, e1, e2, e3, e4, e5, e6])
      = .ok (bin ((pb a1 ++ (pb a2 ++ (pb a3 ++ pb a4))) ++ [45] ++ (pb b1 ++ pb b2) ++ [45] ++ (pb c1 ++ pb c2) ++ [45] ++ (pb d1 ++ pb d2) ++ [45] ++
          (pb e1 ++ (pb e2 ++ (pb e3 ++ (pb e4 ++ (pb e5 ++ pb e6))))))) := by
  simp [Elixir.AshStrangler.UuidV8.«format/1», mb4', mb2', mt6, hex_eq, enc4, enc2, enc6, bseg, iseg45, append_bytes, Except.bind]

def hdChk (n : Nat) : Bool :=
  match Elixir.AshStrangler.UuidV8.«hex_digit/1» (Lynx.Term.integer ((hexChar n : Nat) : Int)) with
  | .ok (Lynx.Term.tuple ⟨[Lynx.Term.atom "ok", Lynx.Term.integer k]⟩) => k == (n : Int)
  | _ => false

set_option maxRecDepth 100000 in
theorem hdAll : ∀ n : Fin 16, hdChk n.val = true := by decide +kernel

theorem hd (n : Nat) (hn : n < 16) :
    Elixir.AshStrangler.UuidV8.«hex_digit/1» (Lynx.Term.integer ((hexChar n : Nat) : Int))
      = .ok (Lynx.Term.tuple ⟨[Lynx.Term.atom "ok", Lynx.Term.integer (n : Int)]⟩) := by
  have h := hdAll ⟨n, hn⟩
  simp only [hdChk] at h
  split at h
  · rename_i k hk
    simp at h
    rw [hk, h]
  · contradiction

theorem hexChar_lt (n : Nat) : hexChar n < 256 ∨ n ≥ 169 := by
  unfold hexChar; split <;> omega

theorem hexChar_ne (n : Nat) (hn : n < 16) : hexChar n ≠ 45 := by
  unfold hexChar; split <;> omega

theorem pv_hi (c : Nat) (hc : c < 256) : (UInt8.ofNat (pairV c / 256)).toNat = hexChar (c / 16) := by
  have h1 : hexChar (c % 16) < 256 := by unfold hexChar; split <;> omega
  have h2 : hexChar (c / 16) < 256 := by unfold hexChar; split <;> omega
  have : (hexChar (c / 16) * 256 + hexChar (c % 16)) / 256 = hexChar (c / 16) := by omega
  simp [pairV, this]
  omega

theorem pv_lo (c : Nat) (hc : c < 256) : (UInt8.ofNat (pairV c)).toNat = hexChar (c % 16) := by
  have h1 : hexChar (c % 16) < 256 := by unfold hexChar; split <;> omega
  simp [pairV]
  omega

theorem hb_byte (d : Lynx.Dispatcher) (c : UInt8) (T : List UInt8) (count acc : Nat) :
    Elixir.AshStrangler.UuidV8.«hex_bytes/3» d (Lynx.Conversions.charList (pb c ++ T)) (Lynx.Term.integer (count : Int)) (Lynx.Term.integer (acc : Int))
      = Elixir.AshStrangler.UuidV8.«hex_bytes/3» d (Lynx.Conversions.charList T) (Lynx.Term.integer ((count + 1 : Nat) : Int)) (Lynx.Term.integer ((acc * 256 + c.toNat : Nat) : Int)) := by
  have hc := c.toNat_lt
  have hh := hexChar_ne (c.toNat / 16) (by omega)
  have hl := hexChar_ne (c.toNat % 16) (by omega)
  simp only [pb, List.cons_append, List.nil_append, Lynx.Conversions.charList, List.map_cons, pv_hi c.toNat hc, pv_lo c.toNat hc, Lynx.Term.list]
  rw [Elixir.AshStrangler.UuidV8.«hex_bytes/3»]
  have hh' : ((hexChar (c.toNat / 16) : Nat) : Int) ≠ 45 := by omega
  have hl' : ((hexChar (c.toNat % 16) : Nat) : Int) ≠ 45 := by omega
  simp [hd (c.toNat / 16) (by omega), hd (c.toNat % 16) (by omega), hh', hl', Erlang.erlang.«+/2», Erlang.erlang.«*/2»]
  · have e : ((c.toNat : Int) / 16 * 16 + (c.toNat : Int) % 16) = (c.toNat : Int) := by omega
    rw [e]
  · intro h
    injection h with h
    omega

def hexList (bs : List UInt8) : List UInt8 := bs.flatMap pb

def stepF (a : Nat) (b : UInt8) : Nat := a * 256 + b.toNat

theorem hb_chunk (d : Lynx.Dispatcher) (bs T : List UInt8) :
    ∀ (count acc : Nat),
    Elixir.AshStrangler.UuidV8.«hex_bytes/3» d (Lynx.Conversions.charList (hexList bs ++ T)) (Lynx.Term.integer (count : Int)) (Lynx.Term.integer (acc : Int))
      = Elixir.AshStrangler.UuidV8.«hex_bytes/3» d (Lynx.Conversions.charList T) (Lynx.Term.integer ((count + bs.length : Nat) : Int)) (Lynx.Term.integer ((bs.foldl stepF acc : Nat) : Int)) := by
  induction bs with
  | nil => intro count acc; simp [hexList]
  | cons c bs ih =>
    intro count acc
    have : hexList (c :: bs) ++ T = pb c ++ (hexList bs ++ T) := by simp [hexList]
    rw [this, hb_byte, ih]
    simp [stepF, Nat.add_assoc, Nat.add_comm 1]

theorem hb_dash (d : Lynx.Dispatcher) (T : List UInt8) (count acc : Nat) :
    Elixir.AshStrangler.UuidV8.«hex_bytes/3» d (Lynx.Conversions.charList (45 :: T)) (Lynx.Term.integer (count : Int)) (Lynx.Term.integer (acc : Int))
      = Elixir.AshStrangler.UuidV8.«hex_bytes/3» d (Lynx.Conversions.charList T) (Lynx.Term.integer (count : Int)) (Lynx.Term.integer (acc : Int)) := by
  rw [show Lynx.Conversions.charList (45 :: T) = Lynx.Term.cons (Lynx.Term.integer 45) (Lynx.Conversions.charList T) from rfl]
  rw [Elixir.AshStrangler.UuidV8.«hex_bytes/3»]

theorem hb_end (d : Lynx.Dispatcher) (acc : Nat) :
    Elixir.AshStrangler.UuidV8.«hex_bytes/3» d (Lynx.Conversions.charList []) (Lynx.Term.integer 16) (Lynx.Term.integer (acc : Int))
      = .ok (Lynx.Term.tuple ⟨[Lynx.Term.atom "ok", ofBits (integerBits (acc : Int) 128 false)]⟩) := by
  simp only [Lynx.Conversions.charList, List.map_nil, Lynx.Term.list]
  rw [Elixir.AshStrangler.UuidV8.«hex_bytes/3»]
  have : integerSegment (Lynx.Term.integer (acc : Int)) (Lynx.Term.integer 128) 1 false = .ok (ofBits (integerBits (acc : Int) 128 false)) :=
    integerSegment_bits (acc : Int) 128
  simp [this]

theorem hex_whole (d : Lynx.Dispatcher) (c1 c2 c3 c4 c5 : List UInt8)
    (h1 : c1.length = 4) (h2 : c2.length = 2) (h3 : c3.length = 2) (h4 : c4.length = 2) (h5 : c5.length = 6) :
    Elixir.AshStrangler.UuidV8.«hex_bytes/3» d
      (Lynx.Conversions.charList (hexList c1 ++ (45 :: (hexList c2 ++ (45 :: (hexList c3 ++ (45 :: (hexList c4 ++ (45 :: hexList c5))))))))) (Lynx.Term.integer 0) (Lynx.Term.integer 0)
      = .ok (Lynx.Term.tuple ⟨[Lynx.Term.atom "ok", ofBits (integerBits (((c1 ++ c2 ++ c3 ++ c4 ++ c5).foldl stepF 0 : Nat) : Int) 128 false)]⟩) := by
  have e0 : (Lynx.Term.integer 0 : Lynx.Term) = Lynx.Term.integer ((0 : Nat) : Int) := rfl
  have e := hb_end d ((c1 ++ c2 ++ c3 ++ c4 ++ c5).foldl stepF 0)
  rw [e0, hb_chunk, hb_dash, hb_chunk, hb_dash, hb_chunk, hb_dash, hb_chunk, hb_dash]
  have : hexList c5 = hexList c5 ++ [] := by simp
  rw [this, hb_chunk]
  simp only [h1, h2, h3, h4, h5, List.foldl_append, Nat.reduceAdd]
  simp only [List.foldl_append] at e
  exact e

theorem bytes_eq (d : Lynx.Dispatcher) (S : List UInt8) :
    Elixir.AshStrangler.UuidV8.«bytes/1» d (bin S)
      = Elixir.AshStrangler.UuidV8.«hex_bytes/3» d (Lynx.Conversions.charList S) (Lynx.Term.integer 0) (Lynx.Term.integer 0) := by
  simp [Elixir.AshStrangler.UuidV8.«bytes/1», Erlang.binary.«bin_to_list/1», Erlang.erlang.«binary_to_list/1»]

def byteAt (N k : Nat) : UInt8 := UInt8.ofNat (N >>> (8 * k))

def bytesOf (N : Nat) : Nat → List UInt8
  | 0 => []
  | k + 1 => byteAt N k :: bytesOf N k

theorem BR1 (N k : Nat) : ofBits (integerBits (N : Int) (8 * k) false) = bin (bytesOf N k) := by
  induction k with
  | zero =>
    simp [bytesOf, integerBits, ofBits, bin, pack]
  | succ k ih =>
    rw [show 8 * (k + 1) = 8 + 8 * k by omega, integerBits_add, ← Int.natCast_shiftRight]
    have h1 : integerBits ((N >>> (8 * k) : Nat) : Int) 8 false = integerBits ((byteAt N k).toNat : Int) 8 false := by
      apply hcong
      simp [byteAt]
    rw [h1]
    have := append_bits (integerBits ((byteAt N k).toNat : Int) 8 false) (integerBits (N : Int) (8 * k) false)
    rw [ofBits_byte, ih, append_bytes] at this
    exact Except.ok.inj this.symm |>.symm.trans (by simp [bytesOf]) |>.symm

theorem fold_bytesOf (N : Nat) : ∀ (k acc : Nat), (bytesOf N k).foldl stepF acc = acc * 256 ^ k + N % 256 ^ k := by
  intro k
  induction k with
  | zero => intro acc; simp [bytesOf, Nat.mod_one]
  | succ k ih =>
    intro acc
    simp only [bytesOf, List.foldl_cons, ih, stepF]
    have hp : (2 : Nat) ^ (8 * k) = 256 ^ k := by rw [Nat.pow_mul]
    have hb : (byteAt N k).toNat = N / 256 ^ k % 256 := by
      simp [byteAt, Nat.shiftRight_eq_div_pow, hp]
    rw [hb, Nat.pow_succ, Nat.mod_mul]
    generalize 256 ^ k = P
    generalize N / P % 256 = x
    generalize N % P = y
    simp only [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm P 256, Nat.mul_comm x P]
    omega

theorem hexlayer (d : Lynx.Dispatcher) (N : Nat) (hN : N < 2 ^ 128) :
    (Elixir.AshStrangler.UuidV8.«format/1» (bin (bytesOf N 16))).bind (fun S => Elixir.AshStrangler.UuidV8.«bytes/1» d S)
      = .ok (Lynx.Term.tuple ⟨[Lynx.Term.atom "ok", ofBits (integerBits (N : Int) 128 false)]⟩) := by
  have hb : bytesOf N 16 = [byteAt N 15, byteAt N 14, byteAt N 13, byteAt N 12, byteAt N 11, byteAt N 10, byteAt N 9, byteAt N 8, byteAt N 7, byteAt N 6, byteAt N 5, byteAt N 4, byteAt N 3, byteAt N 2, byteAt N 1, byteAt N 0] := rfl
  rw [hb, fmt]
  simp only [Except.bind]
  have hS : ((pb (byteAt N 15) ++ (pb (byteAt N 14) ++ (pb (byteAt N 13) ++ pb (byteAt N 12)))) ++ [45] ++ (pb (byteAt N 11) ++ pb (byteAt N 10)) ++ [45] ++ (pb (byteAt N 9) ++ pb (byteAt N 8)) ++ [45] ++ (pb (byteAt N 7) ++ pb (byteAt N 6)) ++ [45] ++
          (pb (byteAt N 5) ++ (pb (byteAt N 4) ++ (pb (byteAt N 3) ++ (pb (byteAt N 2) ++ (pb (byteAt N 1) ++ pb (byteAt N 0))))))) =
      hexList [byteAt N 15, byteAt N 14, byteAt N 13, byteAt N 12] ++ (45 :: (hexList [byteAt N 11, byteAt N 10] ++ (45 :: (hexList [byteAt N 9, byteAt N 8] ++ (45 :: (hexList [byteAt N 7, byteAt N 6] ++ (45 :: hexList [byteAt N 5, byteAt N 4, byteAt N 3, byteAt N 2, byteAt N 1, byteAt N 0]))))))) := by
    simp [hexList]
  rw [hS, bytes_eq, hex_whole d _ _ _ _ _ rfl rfl rfl rfl rfl]
  have hm : N % 256 ^ 16 = N := Nat.mod_eq_of_lt (by simpa using hN)
  have hf : List.foldl stepF 0 (bytesOf N 16) = N := by rw [fold_bytesOf]; simp [hm]
  simp only [List.cons_append, List.nil_append]
  rw [← hb, hf]

theorem hexlayer' (d : Lynx.Dispatcher) (N : Nat) (hN : N < 2 ^ 128) :
    ∃ S : List UInt8, Elixir.AshStrangler.UuidV8.«format/1» (bin (bytesOf N 16)) = .ok (bin S) ∧
      Elixir.AshStrangler.UuidV8.«bytes/1» d (bin S) = .ok (Lynx.Term.tuple ⟨[Lynx.Term.atom "ok", ofBits (integerBits (N : Int) 128 false)]⟩) := by
  have h := hexlayer d N hN
  have hb : bytesOf N 16 = [byteAt N 15, byteAt N 14, byteAt N 13, byteAt N 12, byteAt N 11, byteAt N 10, byteAt N 9, byteAt N 8, byteAt N 7, byteAt N 6, byteAt N 5, byteAt N 4, byteAt N 3, byteAt N 2, byteAt N 1, byteAt N 0] := rfl
  rw [hb] at h ⊢
  rw [fmt] at h ⊢
  exact ⟨_, rfl, h⟩

theorem decode_fmt (d : Lynx.Dispatcher) (e t w : Lynx.Term) (N : Nat) (hN : N < 2 ^ 128) :
    (Elixir.AshStrangler.UuidV8.«format/1» (bin (bytesOf N 16))).bind (fun S => Elixir.AshStrangler.UuidV8.«decode/4» d e t w S)
      = Elixir.AshStrangler.UuidV8.«decode_bits/4» d e t w (ofBits (integerBits (N : Int) 128 false)) := by
  obtain ⟨S, hf, hb⟩ := hexlayer' d N hN
  rw [hf]
  simp only [Except.bind]
  simp [Elixir.AshStrangler.UuidV8.«decode/4», hb]

theorem hL (a b : Nat) (ha : a < 1048576) (hb : b < 4096) :
    integerBits 0 16 false ++ (integerBits 1 12 false ++ (integerBits (a : Int) 20 false ++ (integerBits 8 4 false ++ (integerBits (b : Int) 12 false ++ (integerBits 2 2 false ++ integerBits 0 62 false))))) =
    integerBits (((2 ^ 100 + a * 2 ^ 80 + 8 * 2 ^ 76 + b * 2 ^ 64 + 2 * 2 ^ 62 : Nat)) : Int) 128 false := by
  generalize hN : (2 ^ 100 + a * 2 ^ 80 + 8 * 2 ^ 76 + b * 2 ^ 64 + 2 * 2 ^ 62 : Nat) = N
  have hNd : N = 2 ^ 100 + a * 2 ^ 80 + 8 * 2 ^ 76 + b * 2 ^ 64 + 2 * 2 ^ 62 := hN.symm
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
  · exact hcong 0 _ 62 (by rw [hNd]; simp only [Nat.reducePow]; omega)

/-- 128 bits are a byte-aligned bitstring. -/

theorem bsz (L : List Bool) : Erlang.erlang.«bit_size/1» (ofBits L) = .ok (Lynx.Term.integer (L.length : Int)) := by
  simp [Erlang.erlang.«bit_size/1», ofBits, pack_bitSize]

theorem mp (w : Nat) (a : Int) (T : List Bool) :
    matchInteger (ofBits (integerBits a w false ++ T)) (Lynx.Term.integer (w : Int)) 1 false false
      = some (Lynx.Term.integer (decodeInteger (integerBits a w false) false), ofBits T) := by
  have := matchInteger_prefix (integerBits a w false) T
  rw [integerBits_length] at this
  exact this

theorem mp20 (a : Int) (T : List Bool) :
    matchInteger (ofBits (integerBits a 20 false ++ T)) (Lynx.Term.integer 20) 1 false false
      = some (Lynx.Term.integer (decodeInteger (integerBits a 20 false) false), ofBits T) := mp 20 a T

theorem mp12 (a : Int) (T : List Bool) :
    matchInteger (ofBits (integerBits a 12 false ++ T)) (Lynx.Term.integer 12) 1 false false
      = some (Lynx.Term.integer (decodeInteger (integerBits a 12 false) false), ofBits T) := mp 12 a T

theorem mp62 (a : Int) (T : List Bool) :
    matchInteger (ofBits (integerBits a 62 false ++ T)) (Lynx.Term.integer 62) 1 false false
      = some (Lynx.Term.integer (decodeInteger (integerBits a 62 false) false), ofBits T) := mp 62 a T

theorem hL' (a b N : Nat) (ha : a < 1048576) (hb : b < 4096) (hN : N = 2 ^ 100 + a * 2 ^ 80 + 8 * 2 ^ 76 + b * 2 ^ 64 + 2 * 2 ^ 62) :
    integerBits 0 16 false ++ (integerBits 1 12 false ++ (integerBits (a : Int) 20 false ++ (integerBits 8 4 false ++ (integerBits (b : Int) 12 false ++ (integerBits 2 2 false ++ integerBits 0 62 false))))) =
    integerBits (N : Int) 128 false := by
  subst hN
  exact hL a b ha hb

theorem sg16 (v : Int) : integerSegment (Lynx.Term.integer v) (Lynx.Term.integer 16) 1 false = .ok (ofBits (integerBits v 16 false)) := integerSegment_bits v 16
theorem sg12 (v : Int) : integerSegment (Lynx.Term.integer v) (Lynx.Term.integer 12) 1 false = .ok (ofBits (integerBits v 12 false)) := integerSegment_bits v 12
theorem sg20 (v : Int) : integerSegment (Lynx.Term.integer v) (Lynx.Term.integer 20) 1 false = .ok (ofBits (integerBits v 20 false)) := integerSegment_bits v 20
theorem sg4 (v : Int) : integerSegment (Lynx.Term.integer v) (Lynx.Term.integer 4) 1 false = .ok (ofBits (integerBits v 4 false)) := integerSegment_bits v 4
theorem sg2 (v : Int) : integerSegment (Lynx.Term.integer v) (Lynx.Term.integer 2) 1 false = .ok (ofBits (integerBits v 2 false)) := integerSegment_bits v 2
theorem sg62 (v : Int) : integerSegment (Lynx.Term.integer v) (Lynx.Term.integer 62) 1 false = .ok (ofBits (integerBits v 62 false)) := integerSegment_bits v 62

theorem encode_N (depth m N : Nat) (hm : m < 4294967296) (hN : N = 2 ^ 100 + m / 4096 * 2 ^ 80 + 8 * 2 ^ 76 + m % 4096 * 2 ^ 64 + 2 * 2 ^ 62) :
    Elixir.AshStrangler.UuidV8.«encode/4» (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth)
      (Lynx.Term.integer 0) (Lynx.Term.integer 1) (Lynx.Term.list [Lynx.Term.integer 32])
      (Lynx.Term.list [Lynx.Term.integer ((m : Int) - 2147483648)])
      = Elixir.AshStrangler.UuidV8.«format/1» (ofBits (integerBits (N : Int) 128 false)) := by
  have e1 : ((-1 : Int) <<< 31) = -2147483648 := by decide
  have e2 : ((1 : Int) <<< 31) = 2147483648 := by decide
  have hA : ¬ (compare ((m : Int) - 2147483648) (-2147483648) = Ordering.lt) := by rw [Int.compare_eq_lt]; omega
  have hB : (compare ((m : Int) - 2147483648) 2147483648) = Ordering.lt := by rw [Int.compare_eq_lt]; omega
  simp (config := {decide := true}) [e1, e2, hA, hB, Elixir.AshStrangler.UuidV8.«encode/4», Elixir.AshStrangler.UuidV8.«check_header!/3», Elixir.AshStrangler.UuidV8.«valid_widths?/1», Elixir.AshStrangler.UuidV8.«sum_widths/1», Lynx.Except.orElse, Lynx.Except.andAlso, Lynx.Except.guard, Erlang.erlang.«==/2», Erlang.erlang.«not/1», Erlang.erlang.«>/2», Erlang.erlang.«length/1», Erlang.erlang.«/=/2», Erlang.erlang.«is_integer/1», Elixir.Enum.«any?/2», Elixir.Enum.«predicate_list/3», Erlang.program.«Elixir.AshStrangler.UuidV8:-encode/4-fun-0-/1».pure, Elixir.AshStrangler.UuidV8.«-encode/4-fun-0-/1», Elixir.AshStrangler.UuidV8.«pack_payload/2», Elixir.AshStrangler.UuidV8.«offset!/2», Erlang.erlang.«bsl/2», Erlang.erlang.«-/1», Erlang.erlang.«</2», Erlang.erlang.«>=/2», Erlang.erlang.«+/2_integers», Erlang.erlang.«-/2_integers»]
  have hm12 : m / 4096 < 1048576 := by omega
  have hm4 : m % 4096 < 4096 := by omega
  have hP : integerBits (m : Int) 32 false ++ integerBits 0 62 false
      = integerBits ((m / 4096 : Nat) : Int) 20 false ++ (integerBits ((m % 4096 : Nat) : Int) 12 false ++ integerBits 0 62 false) := by
    rw [show (32 : Nat) = 20 + 12 from rfl, integerBits_add, List.append_assoc]
    congr 1
    · apply hcong
      simp [Nat.shiftRight_eq_div_pow]
    · congr 1
      apply hcong
      simp
  have hs32 : integerSegment (Lynx.Term.integer (m : Int)) (Lynx.Term.integer 32) 1 false = .ok (ofBits (integerBits (m : Int) 32 false)) :=
    integerSegment_bits (m : Int) 32
  have hs62 : integerSegment (Lynx.Term.integer 0) (Lynx.Term.integer 62) 1 false = .ok (ofBits (integerBits 0 62 false)) :=
    integerSegment_bits 0 62
  have hbe : binarySegment (Lynx.Term.bitstring ⟨#[]⟩ 0 (valid_aligned _)) (Lynx.Term.atom "all") 1 = .ok (ofBits []) :=
    binarySegment_bits []
  simp only [Except.bind, hs32, hbe, append_bits, List.append_nil, binarySegment_bits, ofBits_bitSize]
  have hlen32 : (integerBits (m : Int) 32 false).length = 32 := integerBits_length _ _ _
  simp [bsz, hlen32, Erlang.erlang.«-/2_integers», hs62, binarySegment_bits, append_bits]
  have m20 := mp20 ((m / 4096 : Nat) : Int) (integerBits ((m % 4096 : Nat) : Int) 12 false ++ integerBits 0 62 false)
  have m12 := mp12 ((m % 4096 : Nat) : Int) (integerBits 0 62 false)
  have m62 := mp62 0 ([] : List Bool)
  have hd20 : decodeInteger (integerBits ((m / 4096 : Nat) : Int) 20 false) false = ((m / 4096 : Nat) : Int) := by
    have := decodeInteger_integerBits (m / 4096) 20
    rw [this]; simp <;> omega
  have hd12 : decodeInteger (integerBits ((m % 4096 : Nat) : Int) 12 false) false = ((m % 4096 : Nat) : Int) := by
    have := decodeInteger_integerBits (m % 4096) 12
    rw [this]; simp <;> omega
  have hd62 : ((decodeInteger (integerBits 0 62 false) false : Nat) : Int) = 0 := by
    have := decodeInteger_integerBits 0 62
    simpa using this
  rw [hP]
  have m62' : matchInteger (ofBits (integerBits 0 62 false)) (Lynx.Term.integer 62) 1 false false
      = some (Lynx.Term.integer (decodeInteger (integerBits 0 62 false) false), ofBits []) := by simpa using m62
  have hend : matchEnd (ofBits ([] : List Bool)) = true := by simp [matchEnd_bits]
  simp only [m20, m12, m62', hd20, hd12, hd62, extract_some, hend]
  simp only [Except.bind, sg16, sg12, sg20, sg4, sg2, sg62, append_bits]
  rw [hL' (m / 4096) (m % 4096) N hm12 hm4 hN]
  rfl

theorem round_trip_core (depth m N : Nat) (hm : m < 4294967296) (hN : N = 2 ^ 100 + m / 4096 * 2 ^ 80 + 8 * 2 ^ 76 + m % 4096 * 2 ^ 64 + 2 * 2 ^ 62) :
    (Elixir.AshStrangler.UuidV8.«encode/4» (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth)
      (Lynx.Term.integer 0) (Lynx.Term.integer 1) (Lynx.Term.list [Lynx.Term.integer 32])
      (Lynx.Term.list [Lynx.Term.integer ((m : Int) - 2147483648)])).bind
      (fun e => Elixir.AshStrangler.UuidV8.«decode/4» (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth)
        (Lynx.Term.integer 0) (Lynx.Term.integer 1) (Lynx.Term.list [Lynx.Term.integer 32]) e)
      = Elixir.AshStrangler.UuidV8.«decode_bits/4» (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth)
        (Lynx.Term.integer 0) (Lynx.Term.integer 1) (Lynx.Term.list [Lynx.Term.integer 32]) (ofBits (integerBits (N : Int) 128 false)) := by
  have hN2 : N < 2 ^ 128 := by
    have : m / 4096 < 1048576 := by omega
    have : m % 4096 < 4096 := by omega
    omega
  have hB : ofBits (integerBits (N : Int) 128 false) = bin (bytesOf N 16) := BR1 N 16
  rw [encode_N depth m N hm hN]
  refine Eq.trans ?_ (decode_fmt _ _ _ _ N hN2)
  rw [hB]


theorem round_trip_core' {β : Type} (f : Lynx.Term → Except Lynx.Exception β) (depth m N : Nat) (hm : m < 4294967296) (hN : N = 2 ^ 100 + m / 4096 * 2 ^ 80 + 8 * 2 ^ 76 + m % 4096 * 2 ^ 64 + 2 * 2 ^ 62) :
    (do
      let _1 ← Elixir.AshStrangler.UuidV8.«encode/4» (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth)
        (Lynx.Term.integer 0) (Lynx.Term.integer 1) (Lynx.Term.list [Lynx.Term.integer 32])
        (Lynx.Term.list [Lynx.Term.integer ((m : Int) - 2147483648)])
      let _2 ← Elixir.AshStrangler.UuidV8.«decode/4» (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth)
        (Lynx.Term.integer 0) (Lynx.Term.integer 1) (Lynx.Term.list [Lynx.Term.integer 32]) _1
      f _2)
      = (do
      let _2 ← Elixir.AshStrangler.UuidV8.«decode_bits/4» (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth)
        (Lynx.Term.integer 0) (Lynx.Term.integer 1) (Lynx.Term.list [Lynx.Term.integer 32]) (ofBits (integerBits (N : Int) 128 false))
      f _2) := by
  have h := round_trip_core depth m N hm hN
  generalize Elixir.AshStrangler.UuidV8.«encode/4» (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth)
      (Lynx.Term.integer 0) (Lynx.Term.integer 1) (Lynx.Term.list [Lynx.Term.integer 32])
      (Lynx.Term.list [Lynx.Term.integer ((m : Int) - 2147483648)]) = E at h ⊢
  cases E with
  | error e =>
    have h2 : (Except.error e : Except Lynx.Exception Lynx.Term) = Elixir.AshStrangler.UuidV8.«decode_bits/4» (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth)
        (Lynx.Term.integer 0) (Lynx.Term.integer 1) (Lynx.Term.list [Lynx.Term.integer 32]) (ofBits (integerBits (N : Int) 128 false)) := h
    rw [← h2]
    rfl
  | ok v =>
    have h' : Elixir.AshStrangler.UuidV8.«decode/4» (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth)
        (Lynx.Term.integer 0) (Lynx.Term.integer 1) (Lynx.Term.list [Lynx.Term.integer 32]) v
        = Elixir.AshStrangler.UuidV8.«decode_bits/4» (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth)
        (Lynx.Term.integer 0) (Lynx.Term.integer 1) (Lynx.Term.list [Lynx.Term.integer 32]) (ofBits (integerBits (N : Int) 128 false)) := h
    show (Elixir.AshStrangler.UuidV8.«decode/4» _ _ _ _ v >>= f) = _
    rw [h']


/-- The generalized header, as a copy of the decoder's lemma in `DecodeBits.lean`
(this postlude does not import it). -/
theorem hL_net (e t a b : Nat) (he : e ≤ 65535) (ht1 : 1 ≤ t) (ht2 : t ≤ 4095)
    (ha : a < 1048576) (hb : b < 4096) :
    integerBits ((e : Nat) : Int) 16 false ++ (integerBits ((t : Nat) : Int) 12 false ++ (integerBits ((a : Nat) : Int) 20 false ++ (integerBits 8 4 false ++ (integerBits ((b : Nat) : Int) 12 false ++ (integerBits 2 2 false ++ integerBits 0 62 false))))) =
    integerBits ((e * 2 ^ 112 + t * 2 ^ 100 + a * 2 ^ 80 + 8 * 2 ^ 76 + b * 2 ^ 64 + 2 * 2 ^ 62 : Nat) : Int) 128 false := by
  generalize hN : (e * 2 ^ 112 + t * 2 ^ 100 + a * 2 ^ 80 + 8 * 2 ^ 76 + b * 2 ^ 64 + 2 * 2 ^ 62 : Nat) = N
  have hNd : N = e * 2 ^ 112 + t * 2 ^ 100 + a * 2 ^ 80 + 8 * 2 ^ 76 + b * 2 ^ 64 + 2 * 2 ^ 62 := hN.symm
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
  · exact hcong 0 _ 62 (by rw [hNd]; simp only [Nat.reducePow]; omega)

theorem hL'_net (e t a b N : Nat) (he : e ≤ 65535) (ht1 : 1 ≤ t) (ht2 : t ≤ 4095)
    (ha : a < 1048576) (hb : b < 4096)
    (hN : N = e * 2 ^ 112 + t * 2 ^ 100 + a * 2 ^ 80 + 8 * 2 ^ 76 + b * 2 ^ 64 + 2 * 2 ^ 62) :
    integerBits ((e : Nat) : Int) 16 false ++ (integerBits ((t : Nat) : Int) 12 false ++ (integerBits (a : Int) 20 false ++ (integerBits 8 4 false ++ (integerBits (b : Int) 12 false ++ (integerBits 2 2 false ++ integerBits 0 62 false))))) =
    integerBits (N : Int) 128 false := by
  subst hN
  exact hL_net e t a b he ht1 ht2 ha hb

/-- The generalized encode: the header guards discharged by the estate and tag
ranges, the packed integer carrying all three quantified values. -/
theorem encode_net (depth e t m N : Nat) (he : e ≤ 65535) (ht1 : 1 ≤ t) (ht2 : t ≤ 4095)
    (hm : m < 4294967296)
    (hN : N = e * 2 ^ 112 + t * 2 ^ 100 + m / 4096 * 2 ^ 80 + 8 * 2 ^ 76 + m % 4096 * 2 ^ 64 + 2 * 2 ^ 62) :
    Elixir.AshStrangler.UuidV8.«encode/4» (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth)
      (Lynx.Term.integer ((e : Nat) : Int)) (Lynx.Term.integer ((t : Nat) : Int))
      (Lynx.Term.list [Lynx.Term.integer 32])
      (Lynx.Term.list [Lynx.Term.integer ((m : Int) - 2147483648)])
      = Elixir.AshStrangler.UuidV8.«format/1» (ofBits (integerBits (N : Int) 128 false)) := by
  have e1 : ((-1 : Int) <<< 31) = -2147483648 := by decide
  have e2 : ((1 : Int) <<< 31) = 2147483648 := by decide
  have hA : ¬ (compare ((m : Int) - 2147483648) (-2147483648) = Ordering.lt) := by rw [Int.compare_eq_lt]; omega
  have hB : (compare ((m : Int) - 2147483648) 2147483648) = Ordering.lt := by rw [Int.compare_eq_lt]; omega
  have hE2n : e < 65536 := by omega
  have hE1 : (0 : Int) ≤ (e : Int) := by omega
  have hG : (compare ((e : Nat) : Int) 0).isGE = true := by
    first
      | simp
      | (rw [Ordering.isGE_iff_ne_lt?]; simp)
      | (have h : ¬ (compare ((e : Nat) : Int) 0 = Ordering.lt) := by rw [Int.compare_eq_lt]; omega
         cases hc : compare ((e : Nat) : Int) 0 <;> simp_all)
  have hG1 : (compare ((t : Nat) : Int) 1).isGE = true := by
    cases hc : compare ((t : Nat) : Int) 1
    · rw [Int.compare_eq_lt] at hc; omega
    · rfl
    · rfl
  have hEi : (e : Int) ≤ 65535 := by omega
  have hTi : (t : Int) ≤ 4095 := by omega
  have hm12 : m / 4096 < 1048576 := by omega
  have hm4 : m % 4096 < 4096 := by omega
  simp (config := {decide := true}) [e1, e2, hA, hB, he, ht1, ht2, hE2n, hE1, hG, hG1, hEi, hTi,  Elixir.AshStrangler.UuidV8.«encode/4», Elixir.AshStrangler.UuidV8.«check_header!/3», Elixir.AshStrangler.UuidV8.«valid_widths?/1», Elixir.AshStrangler.UuidV8.«sum_widths/1», Lynx.Except.orElse, Lynx.Except.andAlso, Lynx.Except.guard, Erlang.erlang.«==/2», Erlang.erlang.«not/1», Erlang.erlang.«>/2», Erlang.erlang.«length/1», Erlang.erlang.«/=/2», Erlang.erlang.«is_integer/1», Elixir.Enum.«any?/2», Elixir.Enum.«predicate_list/3», Erlang.program.«Elixir.AshStrangler.UuidV8:-encode/4-fun-0-/1».pure, Elixir.AshStrangler.UuidV8.«-encode/4-fun-0-/1», Elixir.AshStrangler.UuidV8.«pack_payload/2», Elixir.AshStrangler.UuidV8.«offset!/2», Erlang.erlang.«bsl/2», Erlang.erlang.«-/1», Erlang.erlang.«</2», Erlang.erlang.«>=/2», Erlang.erlang.«+/2_integers», Erlang.erlang.«-/2_integers»]

  have hP : integerBits (m : Int) 32 false ++ integerBits 0 62 false
      = integerBits ((m / 4096 : Nat) : Int) 20 false ++ (integerBits ((m % 4096 : Nat) : Int) 12 false ++ integerBits 0 62 false) := by
    rw [show (32 : Nat) = 20 + 12 from rfl, integerBits_add, List.append_assoc]
    congr 1
    · apply hcong
      simp [Nat.shiftRight_eq_div_pow]
    · congr 1
      apply hcong
      simp
  have hs32 : integerSegment (Lynx.Term.integer (m : Int)) (Lynx.Term.integer 32) 1 false = .ok (ofBits (integerBits (m : Int) 32 false)) :=
    integerSegment_bits (m : Int) 32
  have hs62 : integerSegment (Lynx.Term.integer 0) (Lynx.Term.integer 62) 1 false = .ok (ofBits (integerBits 0 62 false)) :=
    integerSegment_bits 0 62
  have hbe : binarySegment (Lynx.Term.bitstring ⟨#[]⟩ 0 (valid_aligned _)) (Lynx.Term.atom "all") 1 = .ok (ofBits []) :=
    binarySegment_bits []
  simp only [Except.bind, hs32, hbe, append_bits, List.append_nil, binarySegment_bits, ofBits_bitSize]
  have hlen32 : (integerBits (m : Int) 32 false).length = 32 := integerBits_length _ _ _
  simp [bsz, hlen32, Erlang.erlang.«-/2_integers», hs62, binarySegment_bits, append_bits]
  have m20 := mp20 ((m / 4096 : Nat) : Int) (integerBits ((m % 4096 : Nat) : Int) 12 false ++ integerBits 0 62 false)
  have m12 := mp12 ((m % 4096 : Nat) : Int) (integerBits 0 62 false)
  have m62 := mp62 0 ([] : List Bool)
  have hd20 : decodeInteger (integerBits ((m / 4096 : Nat) : Int) 20 false) false = ((m / 4096 : Nat) : Int) := by
    have := decodeInteger_integerBits (m / 4096) 20
    rw [this]; simp <;> omega
  have hd12 : decodeInteger (integerBits ((m % 4096 : Nat) : Int) 12 false) false = ((m % 4096 : Nat) : Int) := by
    have := decodeInteger_integerBits (m % 4096) 12
    rw [this]; simp <;> omega
  have hd62 : ((decodeInteger (integerBits 0 62 false) false : Nat) : Int) = 0 := by
    have := decodeInteger_integerBits 0 62
    simpa using this
  rw [hP]
  have m62' : matchInteger (ofBits (integerBits 0 62 false)) (Lynx.Term.integer 62) 1 false false
      = some (Lynx.Term.integer (decodeInteger (integerBits 0 62 false) false), ofBits []) := by simpa using m62
  have hend : matchEnd (ofBits ([] : List Bool)) = true := by simp [matchEnd_bits]
  simp only [m20, m12, m62', hd20, hd12, hd62, extract_some, hend]
  simp only [Except.bind, sg16, sg12, sg20, sg4, sg2, sg62, append_bits]
  rw [hL'_net e t (m / 4096) (m % 4096) N he ht1 ht2 hm12 hm4 hN]
  rfl

/-- The header guards of `check_header!/3` hold for every in-range estate and tag at `[32]`. -/
theorem check_header_ok (e t : Nat) (he : e ≤ 65535) (ht1 : 1 ≤ t) (ht2 : t ≤ 4095) :
    Elixir.AshStrangler.UuidV8.«check_header!/3» (Lynx.Term.integer ((e : Nat) : Int))
      (Lynx.Term.integer ((t : Nat) : Int)) (Lynx.Term.list [Lynx.Term.integer 32])
      = .ok (Lynx.Term.atom "ok") := by
  have hE2n : e < 65536 := by omega
  have hE1 : (0 : Int) ≤ (e : Int) := by omega
  have hG : (compare ((e : Nat) : Int) 0).isGE = true := by
    first
      | simp
      | (have h : ¬ (compare ((e : Nat) : Int) 0 = Ordering.lt) := by rw [Int.compare_eq_lt]; omega
         cases hc : compare ((e : Nat) : Int) 0 <;> simp_all)
  have hG1 : (compare ((t : Nat) : Int) 1).isGE = true := by
    cases hc : compare ((t : Nat) : Int) 1
    · rw [Int.compare_eq_lt] at hc; omega
    · rfl
    · rfl
  have hEi : (e : Int) ≤ 65535 := by omega
  have hTi : (t : Int) ≤ 4095 := by omega
  simp (config := {decide := true}) [he, ht1, ht2, hE2n, hE1, hG, hG1, hEi, hTi,  Elixir.AshStrangler.UuidV8.«encode/4», Elixir.AshStrangler.UuidV8.«check_header!/3», Elixir.AshStrangler.UuidV8.«valid_widths?/1», Elixir.AshStrangler.UuidV8.«sum_widths/1», Lynx.Except.orElse, Lynx.Except.andAlso, Lynx.Except.guard, Erlang.erlang.«==/2», Erlang.erlang.«not/1», Erlang.erlang.«>/2», Erlang.erlang.«length/1», Erlang.erlang.«/=/2», Erlang.erlang.«is_integer/1», Elixir.Enum.«any?/2», Elixir.Enum.«predicate_list/3», Erlang.program.«Elixir.AshStrangler.UuidV8:-encode/4-fun-0-/1».pure, Elixir.AshStrangler.UuidV8.«-encode/4-fun-0-/1», Elixir.AshStrangler.UuidV8.«pack_payload/2», Elixir.AshStrangler.UuidV8.«offset!/2», Erlang.erlang.«bsl/2», Erlang.erlang.«-/1», Erlang.erlang.«</2», Erlang.erlang.«>=/2», Erlang.erlang.«+/2_integers», Erlang.erlang.«-/2_integers»]

theorem round_trip_core_net (depth e t m N : Nat) (he : e ≤ 65535) (ht1 : 1 ≤ t) (ht2 : t ≤ 4095)
    (hm : m < 4294967296)
    (hN : N = e * 2 ^ 112 + t * 2 ^ 100 + m / 4096 * 2 ^ 80 + 8 * 2 ^ 76 + m % 4096 * 2 ^ 64 + 2 * 2 ^ 62) :
    (Elixir.AshStrangler.UuidV8.«encode/4» (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth)
      (Lynx.Term.integer ((e : Nat) : Int)) (Lynx.Term.integer ((t : Nat) : Int))
      (Lynx.Term.list [Lynx.Term.integer 32])
      (Lynx.Term.list [Lynx.Term.integer ((m : Int) - 2147483648)])).bind
      (fun x => Elixir.AshStrangler.UuidV8.«decode/4» (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth)
        (Lynx.Term.integer ((e : Nat) : Int)) (Lynx.Term.integer ((t : Nat) : Int))
        (Lynx.Term.list [Lynx.Term.integer 32]) x)
      = Elixir.AshStrangler.UuidV8.«decode_bits/4» (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth)
        (Lynx.Term.integer ((e : Nat) : Int)) (Lynx.Term.integer ((t : Nat) : Int))
        (Lynx.Term.list [Lynx.Term.integer 32]) (ofBits (integerBits (N : Int) 128 false)) := by
  have hN2 : N < 2 ^ 128 := by
    rw [hN]
    simp only [Nat.reducePow]
    omega
  rw [encode_net depth e t m N he ht1 ht2 hm hN]
  refine Eq.trans ?_ (decode_fmt _ _ _ _ N hN2)
  rw [BR1 N 16]

theorem round_trip_core'_net {β : Type} (f : Lynx.Term → Except Lynx.Exception β)
    (depth e t m N : Nat) (he : e ≤ 65535) (ht1 : 1 ≤ t) (ht2 : t ≤ 4095) (hm : m < 4294967296)
    (hN : N = e * 2 ^ 112 + t * 2 ^ 100 + m / 4096 * 2 ^ 80 + 8 * 2 ^ 76 + m % 4096 * 2 ^ 64 + 2 * 2 ^ 62) :
    (do
      let _1 ← Elixir.AshStrangler.UuidV8.«encode/4» (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth)
        (Lynx.Term.integer ((e : Nat) : Int)) (Lynx.Term.integer ((t : Nat) : Int))
        (Lynx.Term.list [Lynx.Term.integer 32])
        (Lynx.Term.list [Lynx.Term.integer ((m : Int) - 2147483648)])
      let _2 ← Elixir.AshStrangler.UuidV8.«decode/4» (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth)
        (Lynx.Term.integer ((e : Nat) : Int)) (Lynx.Term.integer ((t : Nat) : Int))
        (Lynx.Term.list [Lynx.Term.integer 32]) _1
      f _2)
      = (do
      let _2 ← Elixir.AshStrangler.UuidV8.«decode_bits/4» (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth)
        (Lynx.Term.integer ((e : Nat) : Int)) (Lynx.Term.integer ((t : Nat) : Int))
        (Lynx.Term.list [Lynx.Term.integer 32]) (ofBits (integerBits (N : Int) 128 false))
      f _2) := by
  have h := round_trip_core_net depth e t m N he ht1 ht2 hm hN
  generalize Elixir.AshStrangler.UuidV8.«encode/4» (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth)
      (Lynx.Term.integer ((e : Nat) : Int)) (Lynx.Term.integer ((t : Nat) : Int))
      (Lynx.Term.list [Lynx.Term.integer 32])
      (Lynx.Term.list [Lynx.Term.integer ((m : Int) - 2147483648)]) = E at h ⊢
  cases E with
  | error err =>
    have h2 : (Except.error err : Except Lynx.Exception Lynx.Term) = Elixir.AshStrangler.UuidV8.«decode_bits/4» (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth)
        (Lynx.Term.integer ((e : Nat) : Int)) (Lynx.Term.integer ((t : Nat) : Int))
        (Lynx.Term.list [Lynx.Term.integer 32]) (ofBits (integerBits (N : Int) 128 false)) := h
    rw [← h2]
    rfl
  | ok v =>
    have h' : Elixir.AshStrangler.UuidV8.«decode/4» (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth)
        (Lynx.Term.integer ((e : Nat) : Int)) (Lynx.Term.integer ((t : Nat) : Int))
        (Lynx.Term.list [Lynx.Term.integer 32]) v
        = Elixir.AshStrangler.UuidV8.«decode_bits/4» (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth)
        (Lynx.Term.integer ((e : Nat) : Int)) (Lynx.Term.integer ((t : Nat) : Int))
        (Lynx.Term.list [Lynx.Term.integer 32]) (ofBits (integerBits (N : Int) 128 false)) := h
    show (Elixir.AshStrangler.UuidV8.«decode/4» _ _ _ _ v >>= f) = _
    rw [h']

end Elixir.AshStrangler.UuidV8.RT

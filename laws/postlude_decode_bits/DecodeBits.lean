-- SPDX-FileCopyrightText: 2026 Luke Galea
--
-- SPDX-License-Identifier: MIT

module
public import Lynx
public import Elixir.AshStrangler.UuidV8
public import Erlang.program
@[expose] public section

set_option maxHeartbeats 8000000
set_option maxRecDepth 200000

namespace Elixir.AshStrangler.UuidV8

/-- Two fields with equal low bits encode to the same list. -/
theorem decode_bits_hcong (a b w : Nat) (h : a % 2 ^ w = b % 2 ^ w) :
    Lynx.Term.Bitstring.integerBits (a : Int) w false = Lynx.Term.Bitstring.integerBits (b : Int) w false := by
  have ha := Lynx.Term.Bitstring.integerBits_decodeInteger (Lynx.Term.Bitstring.integerBits (a : Int) w false)
  have hb := Lynx.Term.Bitstring.integerBits_decodeInteger (Lynx.Term.Bitstring.integerBits (b : Int) w false)
  rw [Lynx.Term.Bitstring.integerBits_length, Lynx.Term.Bitstring.decodeInteger_integerBits] at ha hb
  rw [h] at ha
  rw [← ha, hb]

/-- The header, the part and the pad as one 128-bit integer. -/
theorem decode_bits_hL (a b : Nat) (ha : a < 1048576) (hb : b < 4096) :
    Lynx.Term.Bitstring.integerBits 0 16 false ++ (Lynx.Term.Bitstring.integerBits 1 12 false ++ (Lynx.Term.Bitstring.integerBits (a : Int) 20 false ++ (Lynx.Term.Bitstring.integerBits 8 4 false ++ (Lynx.Term.Bitstring.integerBits (b : Int) 12 false ++ (Lynx.Term.Bitstring.integerBits 2 2 false ++ Lynx.Term.Bitstring.integerBits 0 62 false))))) =
    Lynx.Term.Bitstring.integerBits (((2 ^ 100 + a * 2 ^ 80 + 8 * 2 ^ 76 + b * 2 ^ 64 + 2 * 2 ^ 62 : Nat)) : Int) 128 false := by
  generalize hN : (2 ^ 100 + a * 2 ^ 80 + 8 * 2 ^ 76 + b * 2 ^ 64 + 2 * 2 ^ 62 : Nat) = N
  have hNd : N = 2 ^ 100 + a * 2 ^ 80 + 8 * 2 ^ 76 + b * 2 ^ 64 + 2 * 2 ^ 62 := hN.symm
  rw [show (128 : Nat) = 16 + 112 from rfl, Lynx.Term.Bitstring.integerBits_add, ← Int.natCast_shiftRight]
  congr 1
  · exact decode_bits_hcong 0 _ 16 (by rw [hNd]; simp only [Nat.shiftRight_eq_div_pow, Nat.reducePow]; omega)
  rw [show (112 : Nat) = 12 + 100 from rfl, Lynx.Term.Bitstring.integerBits_add, ← Int.natCast_shiftRight]
  congr 1
  · exact decode_bits_hcong 1 _ 12 (by rw [hNd]; simp only [Nat.shiftRight_eq_div_pow, Nat.reducePow]; omega)
  rw [show (100 : Nat) = 20 + 80 from rfl, Lynx.Term.Bitstring.integerBits_add, ← Int.natCast_shiftRight]
  congr 1
  · exact decode_bits_hcong a _ 20 (by rw [hNd]; simp only [Nat.shiftRight_eq_div_pow, Nat.reducePow]; omega)
  rw [show (80 : Nat) = 4 + 76 from rfl, Lynx.Term.Bitstring.integerBits_add, ← Int.natCast_shiftRight]
  congr 1
  · exact decode_bits_hcong 8 _ 4 (by rw [hNd]; simp only [Nat.shiftRight_eq_div_pow, Nat.reducePow]; omega)
  rw [show (76 : Nat) = 12 + 64 from rfl, Lynx.Term.Bitstring.integerBits_add, ← Int.natCast_shiftRight]
  congr 1
  · exact decode_bits_hcong b _ 12 (by rw [hNd]; simp only [Nat.shiftRight_eq_div_pow, Nat.reducePow]; omega)
  rw [show (64 : Nat) = 2 + 62 from rfl, Lynx.Term.Bitstring.integerBits_add, ← Int.natCast_shiftRight]
  congr 1
  · exact decode_bits_hcong 2 _ 2 (by rw [hNd]; simp only [Nat.shiftRight_eq_div_pow, Nat.reducePow]; omega)
  · exact decode_bits_hcong 0 _ 62 (by rw [hNd]; simp only [Nat.reducePow]; omega)

/-- 128 bits are a byte-aligned bitstring. -/
theorem decode_bits_hob (N : Nat) :
    ∃ (bytes : ByteArray) (valid : Lynx.Term.Bitstring.Valid bytes 0), Lynx.Term.Bitstring.ofBits (Lynx.Term.Bitstring.integerBits (N : Int) 128 false) = Lynx.Term.bitstring bytes 0 valid := by
  have hl : (Lynx.Term.Bitstring.integerBits (N : Int) 128 false).length % 8 = 0 := by simp
  refine ⟨Lynx.Term.Bitstring.pack (Lynx.Term.Bitstring.integerBits (N : Int) 128 false), by simp, ?_⟩
  unfold Lynx.Term.Bitstring.ofBits
  congr 1
  · exact Fin.ext hl

theorem decode_bits_mi1 (N : Nat) :
    Lynx.Term.Bitstring.matchInteger (Lynx.Term.Bitstring.ofBits (Lynx.Term.Bitstring.integerBits (N : Int) 128 false)) (Lynx.Term.integer 16) 1 false false =
      some (Lynx.Term.integer (((N >>> 112) % 2 ^ 16 : Nat) : Int), Lynx.Term.Bitstring.ofBits (Lynx.Term.Bitstring.integerBits (N : Int) 112 false)) :=
  Lynx.Term.Bitstring.matchInteger_big N 16 112

theorem decode_bits_mi2 (N : Nat) :
    Lynx.Term.Bitstring.matchInteger (Lynx.Term.Bitstring.ofBits (Lynx.Term.Bitstring.integerBits (N : Int) 112 false)) (Lynx.Term.integer 12) 1 false false =
      some (Lynx.Term.integer (((N >>> 100) % 2 ^ 12 : Nat) : Int), Lynx.Term.Bitstring.ofBits (Lynx.Term.Bitstring.integerBits (N : Int) 100 false)) :=
  Lynx.Term.Bitstring.matchInteger_big N 12 100

theorem decode_bits_mi3 (N : Nat) :
    Lynx.Term.Bitstring.matchInteger (Lynx.Term.Bitstring.ofBits (Lynx.Term.Bitstring.integerBits (N : Int) 100 false)) (Lynx.Term.integer 20) 1 false false =
      some (Lynx.Term.integer (((N >>> 80) % 2 ^ 20 : Nat) : Int), Lynx.Term.Bitstring.ofBits (Lynx.Term.Bitstring.integerBits (N : Int) 80 false)) :=
  Lynx.Term.Bitstring.matchInteger_big N 20 80

theorem decode_bits_mi4 (N : Nat) :
    Lynx.Term.Bitstring.matchInteger (Lynx.Term.Bitstring.ofBits (Lynx.Term.Bitstring.integerBits (N : Int) 80 false)) (Lynx.Term.integer 4) 1 false false =
      some (Lynx.Term.integer (((N >>> 76) % 2 ^ 4 : Nat) : Int), Lynx.Term.Bitstring.ofBits (Lynx.Term.Bitstring.integerBits (N : Int) 76 false)) :=
  Lynx.Term.Bitstring.matchInteger_big N 4 76

theorem decode_bits_mi5 (N : Nat) :
    Lynx.Term.Bitstring.matchInteger (Lynx.Term.Bitstring.ofBits (Lynx.Term.Bitstring.integerBits (N : Int) 76 false)) (Lynx.Term.integer 12) 1 false false =
      some (Lynx.Term.integer (((N >>> 64) % 2 ^ 12 : Nat) : Int), Lynx.Term.Bitstring.ofBits (Lynx.Term.Bitstring.integerBits (N : Int) 64 false)) :=
  Lynx.Term.Bitstring.matchInteger_big N 12 64

theorem decode_bits_mi6 (N : Nat) :
    Lynx.Term.Bitstring.matchInteger (Lynx.Term.Bitstring.ofBits (Lynx.Term.Bitstring.integerBits (N : Int) 64 false)) (Lynx.Term.integer 2) 1 false false =
      some (Lynx.Term.integer (((N >>> 62) % 2 ^ 2 : Nat) : Int), Lynx.Term.Bitstring.ofBits (Lynx.Term.Bitstring.integerBits (N : Int) 62 false)) :=
  Lynx.Term.Bitstring.matchInteger_big N 2 62

theorem decode_bits_mi7 (N : Nat) :
    Lynx.Term.Bitstring.matchInteger (Lynx.Term.Bitstring.ofBits (Lynx.Term.Bitstring.integerBits (N : Int) 62 false)) (Lynx.Term.integer 62) 1 false false =
      some (Lynx.Term.integer (((N >>> 0) % 2 ^ 62 : Nat) : Int), Lynx.Term.Bitstring.ofBits (Lynx.Term.Bitstring.integerBits (N : Int) 0 false)) :=
  Lynx.Term.Bitstring.matchInteger_big N 62 0

/-- `split_bits/1` on any 128-bit integer whose fields are the part's: the proof is
independent of how the integer was built. -/
theorem decode_bits_split_gen (m N : Nat)
    (f16 : (N >>> 112) % 2 ^ 16 = 0) (f12 : (N >>> 100) % 2 ^ 12 = 1)
    (fA : (N >>> 80) % 2 ^ 20 = m / 4096) (f4 : (N >>> 76) % 2 ^ 4 = 8)
    (fB : (N >>> 64) % 2 ^ 12 = m % 4096) (f2 : (N >>> 62) % 2 ^ 2 = 2)
    (fC : (N >>> 0) % 2 ^ 62 = 0) :
    «split_bits/1» (Lynx.Term.Bitstring.ofBits (Lynx.Term.Bitstring.integerBits (N : Int) 128 false)) =
      Except.ok (Lynx.Term.tuple #[Lynx.Term.atom "ok", Lynx.Term.tuple #[Lynx.Term.integer 0, Lynx.Term.integer 1, Lynx.Term.Bitstring.ofBits (Lynx.Term.Bitstring.integerBits ((m / 4096 : Nat) : Int) 20 false ++ (Lynx.Term.Bitstring.integerBits ((m % 4096 : Nat) : Int) 12 false ++ Lynx.Term.Bitstring.integerBits 0 62 false))]]) := by
  have hend : Lynx.Term.Bitstring.matchEnd (Lynx.Term.Bitstring.ofBits []) = true := by simp [Lynx.Term.Bitstring.matchEnd_bits]
  simp only [«split_bits/1»]
  rw [decode_bits_mi1 N]
  simp only [Lynx.Term.Bitstring.extract_some]
  rw [decode_bits_mi2 N]
  simp only [Lynx.Term.Bitstring.extract_some]
  rw [decode_bits_mi3 N]
  simp only [Lynx.Term.Bitstring.extract_some]
  rw [decode_bits_mi4 N]
  simp only [Lynx.Term.Bitstring.extract_some]
  rw [decode_bits_mi5 N]
  simp only [Lynx.Term.Bitstring.extract_some]
  rw [decode_bits_mi6 N]
  simp only [Lynx.Term.Bitstring.extract_some]
  rw [decode_bits_mi7 N]
  simp only [Lynx.Term.Bitstring.extract_some]
  simp only [f16, f12, fA, f4, fB, f2, fC]
  have hz : Lynx.Term.Bitstring.integerBits (N : Int) 0 false = [] := List.eq_nil_of_length_eq_zero (by simp)
  have hs7 : Lynx.Term.Bitstring.integerSegment (Lynx.Term.integer 0) (Lynx.Term.integer 62) 1 false = Except.ok (Lynx.Term.Bitstring.ofBits (Lynx.Term.Bitstring.integerBits 0 62 false)) := Lynx.Term.Bitstring.integerSegment_bits 0 62
  have hs8 : Lynx.Term.Bitstring.integerSegment (Lynx.Term.integer ((m / 4096 : Nat) : Int)) (Lynx.Term.integer 20) 1 false = Except.ok (Lynx.Term.Bitstring.ofBits (Lynx.Term.Bitstring.integerBits ((m / 4096 : Nat) : Int) 20 false)) := Lynx.Term.Bitstring.integerSegment_bits _ 20
  have hs9 : Lynx.Term.Bitstring.integerSegment (Lynx.Term.integer ((m % 4096 : Nat) : Int)) (Lynx.Term.integer 12) 1 false = Except.ok (Lynx.Term.Bitstring.ofBits (Lynx.Term.Bitstring.integerBits ((m % 4096 : Nat) : Int) 12 false)) := Lynx.Term.Bitstring.integerSegment_bits _ 12
  have hs10 : Lynx.Term.Bitstring.integerSegment (Lynx.Term.integer ((0 : Nat) : Int)) (Lynx.Term.integer 62) 1 false = Except.ok (Lynx.Term.Bitstring.ofBits (Lynx.Term.Bitstring.integerBits ((0 : Nat) : Int) 62 false)) := Lynx.Term.Bitstring.integerSegment_bits _ 62
  have e8 : Lynx.Term.integer ((8 : Nat) : Int) = Lynx.Term.integer 8 := by simp
  have e2 : Lynx.Term.integer ((2 : Nat) : Int) = Lynx.Term.integer 2 := by simp
  have e1 : Lynx.Term.integer ((1 : Nat) : Int) = Lynx.Term.integer 1 := by simp
  have e0 : Lynx.Term.integer ((0 : Nat) : Int) = Lynx.Term.integer 0 := by simp
  simp only [e8, e2, e1, e0, hz, hend, Except.bind, ↓Lynx.Except.bindReturned, Lynx.Except.pure_eq_ok, pure_bind, reduceCtorEq, hs7, hs8, hs9, hs10, Lynx.Term.Bitstring.append_bits]

/-- `split_bits/1` reads the part's two fields and rebuilds the 94-bit payload. -/
theorem decode_bits_split (m : Nat) (hmlt : m < 4294967296) :
    «split_bits/1» (Lynx.Term.Bitstring.ofBits (Lynx.Term.Bitstring.integerBits ((2 ^ 100 + m / 4096 * 2 ^ 80 + 8 * 2 ^ 76 + m % 4096 * 2 ^ 64 + 2 * 2 ^ 62 : Nat) : Int) 128 false)) =
      Except.ok (Lynx.Term.tuple #[Lynx.Term.atom "ok", Lynx.Term.tuple #[Lynx.Term.integer 0, Lynx.Term.integer 1, Lynx.Term.Bitstring.ofBits (Lynx.Term.Bitstring.integerBits ((m / 4096 : Nat) : Int) 20 false ++ (Lynx.Term.Bitstring.integerBits ((m % 4096 : Nat) : Int) 12 false ++ Lynx.Term.Bitstring.integerBits 0 62 false))]]) := by
  have hma : m / 4096 < 1048576 := by omega
  have hmb : m % 4096 < 4096 := by omega
  have hfacts : ∀ a b : Nat, a < 1048576 → b < 4096 →
      ((2 ^ 100 + a * 2 ^ 80 + 8 * 2 ^ 76 + b * 2 ^ 64 + 2 * 2 ^ 62 : Nat) >>> 112) % 2 ^ 16 = 0 ∧
      ((2 ^ 100 + a * 2 ^ 80 + 8 * 2 ^ 76 + b * 2 ^ 64 + 2 * 2 ^ 62 : Nat) >>> 100) % 2 ^ 12 = 1 ∧
      ((2 ^ 100 + a * 2 ^ 80 + 8 * 2 ^ 76 + b * 2 ^ 64 + 2 * 2 ^ 62 : Nat) >>> 80) % 2 ^ 20 = a ∧
      ((2 ^ 100 + a * 2 ^ 80 + 8 * 2 ^ 76 + b * 2 ^ 64 + 2 * 2 ^ 62 : Nat) >>> 76) % 2 ^ 4 = 8 ∧
      ((2 ^ 100 + a * 2 ^ 80 + 8 * 2 ^ 76 + b * 2 ^ 64 + 2 * 2 ^ 62 : Nat) >>> 64) % 2 ^ 12 = b ∧
      ((2 ^ 100 + a * 2 ^ 80 + 8 * 2 ^ 76 + b * 2 ^ 64 + 2 * 2 ^ 62 : Nat) >>> 62) % 2 ^ 2 = 2 ∧
      ((2 ^ 100 + a * 2 ^ 80 + 8 * 2 ^ 76 + b * 2 ^ 64 + 2 * 2 ^ 62 : Nat) >>> 0) % 2 ^ 62 = 0 := by
    intro a b ha hb
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [Nat.shiftRight_eq_div_pow, Nat.reducePow] <;> omega
  obtain ⟨f16, f12, fA, f4, fB, f2, fC⟩ := hfacts (m / 4096) (m % 4096) hma hmb
  exact decode_bits_split_gen m _ f16 f12 fA f4 fB f2 fC

/-- The part's two fields rebuilt are the 32-bit value. -/
theorem decode_bits_payload (m : Nat) (hmlt : m < 4294967296) :
    Lynx.Term.Bitstring.integerBits ((m : Int) / 4096) 20 false ++ (Lynx.Term.Bitstring.integerBits ((m : Int) % 4096) 12 false ++ Lynx.Term.Bitstring.integerBits 0 62 false) = Lynx.Term.Bitstring.integerBits (m : Int) 32 false ++ Lynx.Term.Bitstring.integerBits 0 62 false := by
  have hA : ((m : Int) >>> 12) = ((m / 4096 : Nat) : Int) := by
    rw [← Int.natCast_shiftRight, Nat.shiftRight_eq_div_pow]
  have e1 : ((m : Int) / 4096) = ((m / 4096 : Nat) : Int) := by omega
  have e2 : ((m : Int) % 4096) = ((m % 4096 : Nat) : Int) := by omega
  rw [e1, e2, ← List.append_assoc]
  congr 1
  rw [show (32 : Nat) = 20 + 12 from rfl, Lynx.Term.Bitstring.integerBits_add, hA]
  congr 1
  exact (decode_bits_hcong m (m % 4096) 12 (by omega)).symm

/-- Reading the 32-bit value off the front of the payload. -/
theorem decode_bits_prefix (m : Nat) (hmlt : m < 4294967296) :
    Lynx.Term.Bitstring.matchInteger (Lynx.Term.Bitstring.ofBits (Lynx.Term.Bitstring.integerBits (m : Int) 32 false ++ Lynx.Term.Bitstring.integerBits 0 62 false)) (Lynx.Term.integer 32) 1 false false = some (Lynx.Term.integer (m : Int), Lynx.Term.Bitstring.ofBits (Lynx.Term.Bitstring.integerBits 0 62 false)) := by
  have h := Lynx.Term.Bitstring.matchInteger_prefix (Lynx.Term.Bitstring.integerBits (m : Int) 32 false) (Lynx.Term.Bitstring.integerBits 0 62 false)
  have hlen : (Lynx.Term.Bitstring.integerBits (m : Int) 32 false).length = 32 := by simp
  rw [hlen] at h
  have hdec : Lynx.Term.Bitstring.decodeInteger (Lynx.Term.Bitstring.integerBits (m : Int) 32 false) false = m := by
    have := Lynx.Term.Bitstring.decodeInteger_integerBits m 32
    rw [this]; omega
  rw [hdec] at h
  exact h


/-- The generalized header: the estate and the kind tag are part of the
128-bit integer. -/
theorem decode_bits_hL_net (e t a b : Nat) (he : e ≤ 65535) (ht1 : 1 ≤ t) (ht2 : t ≤ 4095)
    (ha : a < 1048576) (hb : b < 4096) :
    Lynx.Term.Bitstring.integerBits ((e : Nat) : Int) 16 false ++ (Lynx.Term.Bitstring.integerBits ((t : Nat) : Int) 12 false ++ (Lynx.Term.Bitstring.integerBits ((a : Nat) : Int) 20 false ++ (Lynx.Term.Bitstring.integerBits 8 4 false ++ (Lynx.Term.Bitstring.integerBits ((b : Nat) : Int) 12 false ++ (Lynx.Term.Bitstring.integerBits 2 2 false ++ Lynx.Term.Bitstring.integerBits 0 62 false))))) =
    Lynx.Term.Bitstring.integerBits ((e * 2 ^ 112 + t * 2 ^ 100 + a * 2 ^ 80 + 8 * 2 ^ 76 + b * 2 ^ 64 + 2 * 2 ^ 62 : Nat) : Int) 128 false := by
  generalize hN : (e * 2 ^ 112 + t * 2 ^ 100 + a * 2 ^ 80 + 8 * 2 ^ 76 + b * 2 ^ 64 + 2 * 2 ^ 62 : Nat) = N
  have hNd : N = e * 2 ^ 112 + t * 2 ^ 100 + a * 2 ^ 80 + 8 * 2 ^ 76 + b * 2 ^ 64 + 2 * 2 ^ 62 := hN.symm
  rw [show (128 : Nat) = 16 + 112 from rfl, Lynx.Term.Bitstring.integerBits_add, ← Int.natCast_shiftRight]
  congr 1
  · exact decode_bits_hcong e _ 16 (by rw [hNd]; simp only [Nat.shiftRight_eq_div_pow, Nat.reducePow]; omega)
  rw [show (112 : Nat) = 12 + 100 from rfl, Lynx.Term.Bitstring.integerBits_add, ← Int.natCast_shiftRight]
  congr 1
  · exact decode_bits_hcong t _ 12 (by rw [hNd]; simp only [Nat.shiftRight_eq_div_pow, Nat.reducePow]; omega)
  rw [show (100 : Nat) = 20 + 80 from rfl, Lynx.Term.Bitstring.integerBits_add, ← Int.natCast_shiftRight]
  congr 1
  · exact decode_bits_hcong a _ 20 (by rw [hNd]; simp only [Nat.shiftRight_eq_div_pow, Nat.reducePow]; omega)
  rw [show (80 : Nat) = 4 + 76 from rfl, Lynx.Term.Bitstring.integerBits_add, ← Int.natCast_shiftRight]
  congr 1
  · exact decode_bits_hcong 8 _ 4 (by rw [hNd]; simp only [Nat.shiftRight_eq_div_pow, Nat.reducePow]; omega)
  rw [show (76 : Nat) = 12 + 64 from rfl, Lynx.Term.Bitstring.integerBits_add, ← Int.natCast_shiftRight]
  congr 1
  · exact decode_bits_hcong b _ 12 (by rw [hNd]; simp only [Nat.shiftRight_eq_div_pow, Nat.reducePow]; omega)
  rw [show (64 : Nat) = 2 + 62 from rfl, Lynx.Term.Bitstring.integerBits_add, ← Int.natCast_shiftRight]
  congr 1
  · exact decode_bits_hcong 2 _ 2 (by rw [hNd]; simp only [Nat.shiftRight_eq_div_pow, Nat.reducePow]; omega)
  · exact decode_bits_hcong 0 _ 62 (by rw [hNd]; simp only [Nat.reducePow]; omega)

/-- `split_bits/1` reads the estate, the tag and the part's two fields out of any
128-bit integer whose fields are theirs, and rebuilds the 94-bit payload. -/
theorem decode_bits_split_net (e t m N : Nat)
    (fE : (N >>> 112) % 2 ^ 16 = e) (fT : (N >>> 100) % 2 ^ 12 = t)
    (fA : (N >>> 80) % 2 ^ 20 = m / 4096) (f4 : (N >>> 76) % 2 ^ 4 = 8)
    (fB : (N >>> 64) % 2 ^ 12 = m % 4096) (f2 : (N >>> 62) % 2 ^ 2 = 2)
    (fC : (N >>> 0) % 2 ^ 62 = 0) :
    «split_bits/1» (Lynx.Term.Bitstring.ofBits (Lynx.Term.Bitstring.integerBits (N : Int) 128 false)) =
      Except.ok (Lynx.Term.tuple #[Lynx.Term.atom "ok", Lynx.Term.tuple #[Lynx.Term.integer ((e : Nat) : Int), Lynx.Term.integer ((t : Nat) : Int), Lynx.Term.Bitstring.ofBits (Lynx.Term.Bitstring.integerBits ((m / 4096 : Nat) : Int) 20 false ++ (Lynx.Term.Bitstring.integerBits ((m % 4096 : Nat) : Int) 12 false ++ Lynx.Term.Bitstring.integerBits 0 62 false))]]) := by
  have hend : Lynx.Term.Bitstring.matchEnd (Lynx.Term.Bitstring.ofBits []) = true := by simp [Lynx.Term.Bitstring.matchEnd_bits]
  simp only [«split_bits/1»]
  rw [decode_bits_mi1 N]
  simp only [Lynx.Term.Bitstring.extract_some]
  rw [decode_bits_mi2 N]
  simp only [Lynx.Term.Bitstring.extract_some]
  rw [decode_bits_mi3 N]
  simp only [Lynx.Term.Bitstring.extract_some]
  rw [decode_bits_mi4 N]
  simp only [Lynx.Term.Bitstring.extract_some]
  rw [decode_bits_mi5 N]
  simp only [Lynx.Term.Bitstring.extract_some]
  rw [decode_bits_mi6 N]
  simp only [Lynx.Term.Bitstring.extract_some]
  rw [decode_bits_mi7 N]
  simp only [Lynx.Term.Bitstring.extract_some]
  simp only [fE, fT, fA, f4, fB, f2, fC]
  have hz : Lynx.Term.Bitstring.integerBits (N : Int) 0 false = [] := List.eq_nil_of_length_eq_zero (by simp)
  have hs7 : Lynx.Term.Bitstring.integerSegment (Lynx.Term.integer ((0 : Nat) : Int)) (Lynx.Term.integer 62) 1 false = Except.ok (Lynx.Term.Bitstring.ofBits (Lynx.Term.Bitstring.integerBits 0 62 false)) := Lynx.Term.Bitstring.integerSegment_bits 0 62
  have hs8 : Lynx.Term.Bitstring.integerSegment (Lynx.Term.integer ((m / 4096 : Nat) : Int)) (Lynx.Term.integer 20) 1 false = Except.ok (Lynx.Term.Bitstring.ofBits (Lynx.Term.Bitstring.integerBits ((m / 4096 : Nat) : Int) 20 false)) := Lynx.Term.Bitstring.integerSegment_bits _ 20
  have hs9 : Lynx.Term.Bitstring.integerSegment (Lynx.Term.integer ((m % 4096 : Nat) : Int)) (Lynx.Term.integer 12) 1 false = Except.ok (Lynx.Term.Bitstring.ofBits (Lynx.Term.Bitstring.integerBits ((m % 4096 : Nat) : Int) 12 false)) := Lynx.Term.Bitstring.integerSegment_bits _ 12
  have e8 : Lynx.Term.integer ((8 : Nat) : Int) = Lynx.Term.integer 8 := by simp
  have e2 : Lynx.Term.integer ((2 : Nat) : Int) = Lynx.Term.integer 2 := by simp
  simp only [e8, e2, hz, hend, Except.bind, ↓Lynx.Except.bindReturned, Lynx.Except.pure_eq_ok, pure_bind, reduceCtorEq, hs7, hs8, hs9, Lynx.Term.Bitstring.append_bits]

/-- The seven fields of the packed integer, read back. Each shift is an exact
division (the quotient is pinned between two linear bounds), so no tactic has to
reason about a division of a large sum. -/
theorem net_fields (e t m N : Nat) (he : e ≤ 65535) (ht2 : t ≤ 4095) (hm : m < 4294967296)
    (hN : N = e * 2 ^ 112 + t * 2 ^ 100 + m / 4096 * 2 ^ 80 + 8 * 2 ^ 76 + m % 4096 * 2 ^ 64 + 2 * 2 ^ 62) :
    ((N >>> 112) % 2 ^ 16 = e) ∧ ((N >>> 100) % 2 ^ 12 = t) ∧
    ((N >>> 80) % 2 ^ 20 = m / 4096) ∧ ((N >>> 76) % 2 ^ 4 = 8) ∧
    ((N >>> 64) % 2 ^ 12 = m % 4096) ∧ ((N >>> 62) % 2 ^ 2 = 2) ∧
    ((N >>> 0) % 2 ^ 62 = 0) := by
  have ha : m / 4096 < 1048576 := by omega
  have hb : m % 4096 < 4096 := by omega
  generalize m / 4096 = a at *
  generalize m % 4096 = b at *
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

end Elixir.AshStrangler.UuidV8

-- SPDX-FileCopyrightText: 2026 Luke Galea
--
-- SPDX-License-Identifier: MIT

module
public import Lynx
public import Elixir.Base
public import Elixir.AshStrangler.UuidV8
public import Erlang.program
public import Lynx.Term.Compare
public import DecodeBits
public import RoundTrip
public import Widths
@[expose] public section

set_option maxHeartbeats 8000000
set_option maxRecDepth 200000

open Lynx.Term.Bitstring
open Elixir.AshStrangler.UuidV8.RT
open Elixir.AshStrangler.UuidV8.W

namespace Elixir.AshStrangler.UuidV8.O

/-- The two ASCII hex digits of one byte. -/
def hexDigitByte (n : Nat) : Nat := if n < 10 then 48 + n else 87 + n

/-- The two ASCII hex digits of one byte, as a byte pair. -/
def pb (b : Nat) : List UInt8 :=
  [UInt8.ofNat (hexDigitByte (b / 16)), UInt8.ofNat (hexDigitByte (b % 16))]

theorem hexDigitByte_le {n m : Nat} (hle : n ≤ m) : hexDigitByte n ≤ hexDigitByte m := by
  unfold hexDigitByte; split <;> split <;> omega

theorem hexDigitByte_mono {n m : Nat} (hlt : n < m) (hmb : m ≤ 15) :
    hexDigitByte n < hexDigitByte m := by
  unfold hexDigitByte
  split <;> split <;> omega

theorem hexDigitByte_inj {n m : Nat} (h : hexDigitByte n = hexDigitByte m) : n = m := by
  unfold hexDigitByte at h
  split at h <;> split at h <;> omega

theorem hexDigitByte_lt_256 {n : Nat} (hn : n ≤ 15) : hexDigitByte n < 256 := by
  unfold hexDigitByte; split <;> omega

theorem ofNat_lt_ofNat {n m : Nat} (h : n < m) (hm : m < 256) :
    UInt8.ofNat n < UInt8.ofNat m := by
  rw [UInt8.lt_iff_toNat_lt, UInt8.toNat_ofNat', UInt8.toNat_ofNat',
    Nat.mod_eq_of_lt (Nat.lt_trans h hm), Nat.mod_eq_of_lt hm]
  exact h

theorem compareUInt8_lt {b1 b2 : UInt8} (h : b1.toNat < b2.toNat) :
    (Ord.compare b1 b2) = Ordering.lt :=
  compareOfLessAndEq_eq_lt.mpr h

theorem compareUInt8_eq (b : UInt8) : (Ord.compare b b) = Ordering.eq := by
  show compareOfLessAndEq b b = Ordering.eq
  unfold compareOfLessAndEq
  split
  · rename_i h1; exact absurd h1 (by simp only [UInt8.lt_iff_toNat_lt]; omega)
  · split
    · rfl
    · rename_i h2; exact absurd (rfl : b = b) h2

theorem compareUInt8_gt {b1 b2 : UInt8} (h : b2.toNat < b1.toNat) :
    (Ord.compare b1 b2) = Ordering.gt := by
  show compareOfLessAndEq b1 b2 = Ordering.gt
  unfold compareOfLessAndEq
  split
  · rename_i h1; exact absurd h1 (by simp only [UInt8.lt_iff_toNat_lt]; omega)
  · split
    · rename_i h2; exact absurd h2 (by intro he; subst he; omega)
    · rfl

/-- A hex digit pair orders as its byte, even with tails appended. -/
theorem compareLex_pb_lt {b1 b2 : Nat} (hlt : b1 < b2) (hmb2 : b2 ≤ 255) (X Y : List UInt8) :
    List.compareLex Ord.compare (pb b1 ++ X) (pb b2 ++ Y) = Ordering.lt := by
  by_cases hhi : b1 / 16 = b2 / 16
  · have hlo : b1 % 16 < b2 % 16 := by omega
    have hh2 : UInt8.ofNat (hexDigitByte (b1 % 16)) < UInt8.ofNat (hexDigitByte (b2 % 16)) :=
      ofNat_lt_ofNat (hexDigitByte_mono hlo (by omega))
        (hexDigitByte_lt_256 (by omega : b2 % 16 ≤ 15))
    simp only [pb, List.cons_append, List.nil_append]
    rw [List.compareLex_cons_cons,
      show (hexDigitByte (b2 / 16) = hexDigitByte (b1 / 16)) by rw [hhi],
      compareUInt8_eq (UInt8.ofNat (hexDigitByte (b1 / 16)))]
    show List.compareLex Ord.compare (UInt8.ofNat (hexDigitByte (b1 % 16)) :: X)
        (UInt8.ofNat (hexDigitByte (b2 % 16)) :: Y) = Ordering.lt
    rw [List.compareLex_cons_cons, compareUInt8_lt hh2]
    rfl
  · have hdle : hexDigitByte (b1 / 16) ≤ hexDigitByte (b2 / 16) :=
      hexDigitByte_le (by omega : b1 / 16 ≤ b2 / 16)
    have hne : hexDigitByte (b1 / 16) ≠ hexDigitByte (b2 / 16) :=
      fun hc => hhi (hexDigitByte_inj hc)
    have hh : UInt8.ofNat (hexDigitByte (b1 / 16)) < UInt8.ofNat (hexDigitByte (b2 / 16)) := by
      rcases Nat.lt_trichotomy (hexDigitByte (b1 / 16)) (hexDigitByte (b2 / 16)) with h | h | h
      · exact ofNat_lt_ofNat h (hexDigitByte_lt_256 (by omega : b2 / 16 ≤ 15))
      · exact absurd h hne
      · exact absurd h (by omega)
    simp only [pb, List.cons_append, List.nil_append]
    rw [List.compareLex_cons_cons, compareUInt8_lt hh]
    rfl

/-- Stripping a shared prefix does not change the comparison. -/
theorem compareLex_app_same (p x y : List UInt8) :
    List.compareLex Ord.compare (p ++ x) (p ++ y) = List.compareLex Ord.compare x y := by
  induction p with
  | nil => rfl
  | cons h t ih =>
    rw [List.cons_append, List.cons_append, List.compareLex_cons_cons, ih]
    rw [show (Ord.compare h h) = Ordering.eq from compareUInt8_eq h]
    rfl

/-- The big-endian numeric value of a byte list. -/
def byteVal (l : List UInt8) : Nat :=
  l.foldl (fun acc b => acc * 256 + b.toNat) 0

/-- Folding the big-endian step from an arbitrary accumulator. -/
theorem byteVal_from (a : Nat) (l : List UInt8) :
    l.foldl (fun acc b => acc * 256 + b.toNat) a = a * 256 ^ l.length + byteVal l := by
  induction l generalizing a with
  | nil => simp [byteVal, Nat.pow_zero]
  | cons b r ih =>
    show List.foldl (fun acc b => acc * 256 + b.toNat) (a * 256 + b.toNat) r
        = a * 256 ^ (r.length + 1)
          + List.foldl (fun acc b => acc * 256 + b.toNat) 0 (b :: r)
    rw [ih (a * 256 + b.toNat), Nat.pow_succ, Nat.add_mul, Nat.mul_assoc,
      byteVal, List.foldl_cons, Nat.zero_mul, Nat.zero_add, ih b.toNat,
      Nat.mul_comm (256 ^ r.length) 256, Nat.add_assoc]
    rfl

theorem byteVal_cons (b : UInt8) (r : List UInt8) :
    byteVal (b :: r) = byteVal r + b.toNat * 256 ^ r.length := by
  show List.foldl (fun acc b => acc * 256 + b.toNat) 0 (b :: r)
      = byteVal r + b.toNat * 256 ^ r.length
  rw [List.foldl_cons, byteVal_from (0 * 256 + b.toNat) r, byteVal,
    Nat.zero_mul, Nat.zero_add, Nat.add_comm]

theorem byteVal_lt_bound (l : List UInt8) : byteVal l < 256 ^ l.length := by
  induction l with
  | nil => simp [byteVal]
  | cons b r ih =>
    have hb : b.toNat ≤ 255 :=
      Nat.le_of_lt_succ (Nat.lt_of_lt_of_le b.toNat_lt (Nat.le_of_eq (rfl : (2 ^ 8 : Nat) = 256)))
    rw [byteVal_cons, List.length_cons, Nat.pow_succ, Nat.mul_comm (256 ^ r.length) 256]
    have h2 : b.toNat * 256 ^ r.length ≤ 255 * 256 ^ r.length :=
      Nat.mul_le_mul hb (Nat.le_refl _)
    omega

theorem byteVal_lt_head {b1 b2 : UInt8} {r1 r2 : List UInt8}
    (hlt : b1.toNat < b2.toNat) (hlen : r1.length = r2.length) :
    byteVal (b1 :: r1) < byteVal (b2 :: r2) := by
  rw [byteVal_cons, byteVal_cons, hlen]
  have h1 : byteVal r1 < 256 ^ r2.length := by rw [← hlen]; exact byteVal_lt_bound r1
  calc byteVal r1 + b1.toNat * 256 ^ r2.length
      < 256 ^ r2.length + b1.toNat * 256 ^ r2.length :=
        Nat.add_lt_add_right h1 (b1.toNat * 256 ^ r2.length)
    _ = Nat.succ b1.toNat * 256 ^ r2.length :=
        (Nat.add_comm _ _).trans (Nat.succ_mul _ _).symm
    _ ≤ b2.toNat * 256 ^ r2.length :=
        Nat.mul_le_mul (Nat.succ_le_of_lt hlt) (Nat.le_refl _)
    _ ≤ byteVal r2 + b2.toNat * 256 ^ r2.length := Nat.le_add_left _ _

/-- Big-endian byte lists of equal length order exactly as their values. -/
theorem compareLex_bytes (l1 l2 : List UInt8) (hlen : l1.length = l2.length) :
    (List.compareLex Ord.compare l1 l2 = .lt ↔ byteVal l1 < byteVal l2) := by
  induction l1 generalizing l2 with
  | nil =>
    cases l2 with
    | nil => simp [List.compareLex, byteVal]
    | cons b r => simp [List.length_cons] at hlen
  | cons b1 r1 ih =>
    cases l2 with
    | nil => simp [List.length_cons] at hlen
    | cons b2 r2 =>
      have hlen' : r1.length = r2.length := by
        simp only [List.length_cons] at hlen
        omega
      rw [List.compareLex_cons_cons]
      rcases Nat.lt_trichotomy b1.toNat b2.toNat with hlt | heq | hgt
      · rw [compareUInt8_lt hlt]
        constructor
        · intro _; exact byteVal_lt_head hlt hlen'
        · intro _; rfl
      · have hb : b1 = b2 := UInt8.toNat_inj.mp heq
        subst hb
        rw [compareUInt8_eq _, byteVal_cons, byteVal_cons,
          show ((Ordering.eq : Ordering).then (List.compareLex Ord.compare r1 r2))
              = List.compareLex Ord.compare r1 r2 from rfl, ih r2 hlen', ← hlen']
        constructor <;> omega
      · rw [compareUInt8_gt hgt]
        constructor
        · intro h; exact Ordering.noConfusion h
        · intro h
          have hrev : byteVal (b2 :: r2) < byteVal (b1 :: r1) :=
            byteVal_lt_head hgt hlen'.symm
          omega

/-! ## Bit layer: compareLex over the bits of byte lists -/

/-- The 8 bits of one byte, most significant first. -/
def byteBits (c : UInt8) : List Bool :=
  [(c.toBitVec : BitVec 8).getMsbD 0, (c.toBitVec : BitVec 8).getMsbD 1,
    (c.toBitVec : BitVec 8).getMsbD 2, (c.toBitVec : BitVec 8).getMsbD 3,
    (c.toBitVec : BitVec 8).getMsbD 4, (c.toBitVec : BitVec 8).getMsbD 5,
    (c.toBitVec : BitVec 8).getMsbD 6, (c.toBitVec : BitVec 8).getMsbD 7]

/-- The big-endian bit value of a bool list. -/
def bitsVal (l : List Bool) : Nat :=
  l.foldl (fun acc b => acc * 2 + b.toNat) 0

theorem bitsVal_from (a : Nat) (l : List Bool) :
    l.foldl (fun acc b => acc * 2 + b.toNat) a = a * 2 ^ l.length + bitsVal l := by
  induction l generalizing a with
  | nil => simp [bitsVal, Nat.pow_zero]
  | cons b r ih =>
    show List.foldl (fun acc b => acc * 2 + b.toNat) (a * 2 + b.toNat) r
        = a * 2 ^ (r.length + 1)
          + List.foldl (fun acc b => acc * 2 + b.toNat) 0 (b :: r)
    rw [ih (a * 2 + b.toNat), Nat.pow_succ, Nat.add_mul, Nat.mul_assoc,
      List.foldl_cons, Nat.zero_mul, Nat.zero_add, ih b.toNat,
      Nat.mul_comm (2 ^ r.length) 2, Nat.add_assoc]

theorem bitsVal_cons (b : Bool) (r : List Bool) :
    bitsVal (b :: r) = bitsVal r + b.toNat * 2 ^ r.length := by
  show List.foldl (fun acc b => acc * 2 + b.toNat) 0 (b :: r)
      = bitsVal r + b.toNat * 2 ^ r.length
  rw [List.foldl_cons, bitsVal_from (0 * 2 + b.toNat) r, bitsVal,
    Nat.zero_mul, Nat.zero_add, Nat.add_comm]

theorem bitsVal_lt_bound (l : List Bool) : bitsVal l < 2 ^ l.length := by
  induction l with
  | nil => simp [bitsVal]
  | cons b r ih =>
    have hb : b.toNat ≤ 1 := by cases b <;> simp
    rw [bitsVal_cons, List.length_cons, Nat.pow_succ, Nat.mul_comm (2 ^ r.length) 2]
    have h2 : b.toNat * 2 ^ r.length ≤ 1 * 2 ^ r.length :=
      Nat.mul_le_mul hb (Nat.le_refl _)
    omega

/-- Direct form: the bit list order follows the value order (only the
direction the term bridge needs). -/
theorem compareLex_bits_lt_of_val_lt (l1 l2 : List Bool) (hlen : l1.length = l2.length)
    (hval : bitsVal l1 < bitsVal l2) :
    List.compareLex Ord.compare l1 l2 = Ordering.lt := by
  induction l1 generalizing l2 with
  | nil =>
    cases l2 with
    | nil => exact absurd hval (by simp [bitsVal])
    | cons b r => simp [List.length_cons] at hlen
  | cons b1 r1 ih =>
    cases l2 with
    | nil => simp [List.length_cons] at hlen
    | cons b2 r2 =>
      have hlen' : r1.length = r2.length := by simp only [List.length_cons] at hlen; omega
      have hb1 : bitsVal r1 < 2 ^ r1.length := bitsVal_lt_bound r1
      have hb2 : bitsVal r2 < 2 ^ r2.length := bitsVal_lt_bound r2
      rw [← hlen'] at hb2
      rw [List.compareLex_cons_cons]
      rw [bitsVal_cons, bitsVal_cons] at hval
      rw [show ((r2.length : Nat) = r1.length) from hlen'.symm] at hval
      rcases b1 with _ | _ <;> rcases b2 with _ | _
      · simp only [Bool.toNat_false, Nat.zero_mul, Nat.add_zero] at hval
        exact ih r2 hlen' (by omega)
      · rfl
      · simp only [Bool.toNat_true, Nat.one_mul, Bool.toNat_false, Nat.zero_mul, Nat.add_zero]
          at hval
        exact absurd hval (by omega)
      · simp only [Bool.toNat_true, Nat.one_mul] at hval
        exact ih r2 hlen' (by omega)

theorem bitsVal_ofBoolListBE (l : List Bool) :
    bitsVal l = (BitVec.ofBoolListBE l).toNat := by
  induction l with
  | nil => rfl
  | cons b bs ih =>
    rw [bitsVal_cons, ih]
    show (BitVec.ofBoolListBE bs).toNat + b.toNat * 2 ^ bs.length
        = (BitVec.cons b (BitVec.ofBoolListBE bs)).toNat
    rw [BitVec.toNat_cons', Nat.shiftLeft_eq, Nat.add_comm]

theorem vec_byteBits (c : UInt8) :
    (c.toBitVec : BitVec 8) = BitVec.ofBoolListBE (byteBits c) := by
  apply BitVec.eq_of_getMsbD_eq
  intro i
  simp only [byteBits, List.length_map, List.length_range]
  rw [BitVec.getMsbD_ofBoolListBE]
  by_cases hi : i < 8
  · match i, hi with
    | 0, h => simp [BitVec.getMsbD, BitVec.getLsbD, List.getD, List.getElem?_map,
        List.getElem?_range h]
    | 1, h => simp [BitVec.getMsbD, BitVec.getLsbD, List.getD, List.getElem?_map,
        List.getElem?_range h]
    | 2, h => simp [BitVec.getMsbD, BitVec.getLsbD, List.getD, List.getElem?_map,
        List.getElem?_range h]
    | 3, h => simp [BitVec.getMsbD, BitVec.getLsbD, List.getD, List.getElem?_map,
        List.getElem?_range h]
    | 4, h => simp [BitVec.getMsbD, BitVec.getLsbD, List.getD, List.getElem?_map,
        List.getElem?_range h]
    | 5, h => simp [BitVec.getMsbD, BitVec.getLsbD, List.getD, List.getElem?_map,
        List.getElem?_range h]
    | 6, h => simp [BitVec.getMsbD, BitVec.getLsbD, List.getD, List.getElem?_map,
        List.getElem?_range h]
    | 7, h => simp [BitVec.getMsbD, BitVec.getLsbD, List.getD, List.getElem?_map,
        List.getElem?_range h]
  · simp [BitVec.getMsbD, List.getD, List.getElem?_map, hi]

theorem bitsVal_byteBits (c : UInt8) : bitsVal (byteBits c) = c.toNat := by
  rw [bitsVal_ofBoolListBE (byteBits c), ← vec_byteBits c]
  rfl

theorem compareLex_refl (l : List UInt8) : List.compareLex Ord.compare l l = Ordering.eq := by
  induction l with
  | nil => rfl
  | cons h t ih => rw [List.compareLex_cons_cons, compareUInt8_eq h, ih]; rfl

theorem compareLex_app_eq_len (x y a b : List UInt8) (hlen : x.length = y.length) :
    List.compareLex Ord.compare (x ++ a) (y ++ b)
      = (List.compareLex Ord.compare x y).then (List.compareLex Ord.compare a b) := by
  induction x generalizing y with
  | nil =>
    cases y with
    | nil => rfl
    | cons yh yt => simp [List.length_cons] at hlen
  | cons xh xt ih =>
    cases y with
    | nil => simp [List.length_cons] at hlen
    | cons yh yt =>
      have hlen' : xt.length = yt.length := by
        simp only [List.length_cons] at hlen
        omega
      rw [List.cons_append, List.cons_append, List.compareLex_cons_cons,
        List.compareLex_cons_cons, ih yt hlen']
      cases hc : (Ord.compare xh yh) <;> rfl

/-- One transmitted byte's bits. -/
theorem bitsVal_append (l1 l2 : List Bool) :
    bitsVal (l1 ++ l2) = bitsVal l1 * 2 ^ l2.length + bitsVal l2 := by
  show List.foldl (fun acc b => acc * 2 + b.toNat) 0 (l1 ++ l2)
      = bitsVal l1 * 2 ^ l2.length + bitsVal l2
  rw [List.foldl_append, bitsVal_from]
  rfl

theorem pow_two_8 (n : Nat) : 2 ^ (8 * n) = 256 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, Nat.pow_add, ih, show ((2 : Nat) ^ 8) = 256 from by decide,
      Nat.pow_succ]

theorem length_flatMap_byteBits (B : List UInt8) :
    (B.flatMap byteBits).length = 8 * B.length := by
  induction B with
  | nil => simp [byteBits]
  | cons b r ih => simp [List.flatMap_cons, byteBits, List.length_flatMap, ih, Nat.mul_add]

theorem bitsVal_flatMap_byteBits (B : List UInt8) :
    bitsVal (B.flatMap byteBits) = byteVal B := by
  induction B with
  | nil => simp [bitsVal, byteVal]
  | cons b r ih =>
    rw [List.flatMap_cons, bitsVal_append, bitsVal_byteBits, ih, byteVal_cons,
      length_flatMap_byteBits, ← pow_two_8, Nat.add_comm]

/-- One transmitted byte's bits. -/
theorem toBits_single (c : UInt8) : toBits (⟨#[c]⟩ : ByteArray) 0 = byteBits c := by
  have hr : List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] := by decide
  unfold toBits byteBits
  rw [show (bitSize (⟨#[c]⟩ : ByteArray) 0) = 8 from by
      have hsz : (⟨#[c]⟩ : ByteArray).size = 1 := rfl
      simp [bitSize, hsz, Nat.one_mul],
    hr, List.map_cons, List.map_cons, List.map_cons, List.map_cons, List.map_cons,
    List.map_cons, List.map_cons, List.map_cons, List.map_nil,
    show ((({ data := #[c] } : ByteArray)[0 / 8]!)) = c from rfl,
    ]

theorem toBits_flatMap (B : List UInt8) :
    toBits (⟨B.toArray⟩ : ByteArray) 0 = B.flatMap byteBits := by
  induction B with
  | nil => rfl
  | cons b r ih =>
    rw [show ((⟨(b :: r).toArray⟩ : ByteArray)
        = (⟨([b] ++ r).toArray⟩ : ByteArray)) from rfl,
      toBits_app [b] r, toBits_single, List.flatMap_cons, ih]

theorem compareLex_bits_lt_of_byteVal_lt (B1 B2 : List UInt8)
    (hlen : B1.length = B2.length) (hval : byteVal B1 < byteVal B2) :
    List.compareLex Ord.compare (toBits (⟨B1.toArray⟩ : ByteArray) 0)
      (toBits (⟨B2.toArray⟩ : ByteArray) 0) = Ordering.lt := by
  rw [toBits_flatMap, toBits_flatMap]
  refine compareLex_bits_lt_of_val_lt (B1.flatMap byteBits) (B2.flatMap byteBits) ?_ ?_
  · rw [length_flatMap_byteBits, length_flatMap_byteBits, hlen]
  · rw [bitsVal_flatMap_byteBits, bitsVal_flatMap_byteBits]
    exact hval

theorem compare_bin_bits (B1 B2 : List UInt8) :
    Lynx.Term.compare (Lynx.Term.fuel (bin B1) (bin B2)) (bin B1) (bin B2)
      = List.compareLex Ord.compare (toBits (⟨B1.toArray⟩ : ByteArray) 0) (toBits (⟨B2.toArray⟩ : ByteArray) 0) := by
  rw [Lynx.Term.compare_step (bin B1) (bin B2)]
  simp only [Lynx.Term.Compare.compareStep]

/-- `</2` on two binaries follows their hex-text compareLex order. -/
theorem term_lt_of_hex_compareLex (H1 H2 : List UInt8) (hlen : H1.length = H2.length)
    (hlt : List.compareLex Ord.compare H1 H2 = Ordering.lt) :
    Erlang.erlang.«</2» (bin H1) (bin H2) = .ok Lynx.Term.true := by
  have hv : byteVal H1 < byteVal H2 := (compareLex_bytes H1 H2 hlen).mp hlt
  simp only [Erlang.erlang.«</2»]
  rw [compare_bin_bits, compareLex_bits_lt_of_byteVal_lt H1 H2 hlen hv]
  rfl

theorem term_lt_of_byteVal_lt (B1 B2 : List UInt8) (hlen : B1.length = B2.length)
    (hval : byteVal B1 < byteVal B2) :
    Erlang.erlang.«</2» (bin B1) (bin B2) = .ok Lynx.Term.true := by
  simp only [Erlang.erlang.«</2»]
  rw [compare_bin_bits, compareLex_bits_lt_of_byteVal_lt B1 B2 hlen hval]
  rfl

theorem pairV_parts (c : Nat) (hc : c < 256) :
    RT.pairV c / 256 = hexDigitByte (c / 16) ∧ RT.pairV c % 256 = hexDigitByte (c % 16) := by
  unfold RT.pairV
  rw [show RT.hexChar (c / 16) = hexDigitByte (c / 16) from rfl,
    show RT.hexChar (c % 16) = hexDigitByte (c % 16) from rfl]
  have he : hexDigitByte (c % 16) < 256 := hexDigitByte_lt_256 (by omega)
  constructor <;> omega

theorem pb_eq (b : UInt8) : RT.pb b = pb b.toNat := by
  have hv := pairV_parts b.toNat (by simpa using b.toNat_lt)
  have h2 : UInt8.ofNat (RT.pairV b.toNat)
      = UInt8.ofNat (hexDigitByte (b.toNat % 16)) := by
    rw [UInt8.ofNat_eq_iff_mod_eq_toNat, show ((2 : Nat) ^ 8) = 256 from rfl, hv.2,
      UInt8.toNat_ofNat', Nat.mod_eq_of_lt (hexDigitByte_lt_256 (by omega))]
  simp only [RT.pb, pb, hv.1, h2]

/-! ## Hex text layer: hyphens, order induction, format bridge -/

/-- Hex digits with hyphens inserted after byte positions 3, 5, 7 and 9. -/
def hexSep : Nat → List UInt8 → List UInt8
  | _, [] => []
  | i, b :: r => pb b.toNat ++ (if i = 3 ∨ i = 5 ∨ i = 7 ∨ i = 9 then [45] else []) ++ hexSep (i + 1) r

theorem hexSep_hy (i : Nat) (b : UInt8) (r : List UInt8)
    (h : i = 3 ∨ i = 5 ∨ i = 7 ∨ i = 9) :
    hexSep i (b :: r) = pb b.toNat ++ [45] ++ hexSep (i + 1) r := by
  simp only [hexSep]
  rw [if_pos h, List.append_assoc]

theorem hexSep_nohy (i : Nat) (b : UInt8) (r : List UInt8)
    (h : ¬(i = 3 ∨ i = 5 ∨ i = 7 ∨ i = 9)) :
    hexSep i (b :: r) = pb b.toNat ++ hexSep (i + 1) r := by
  simp only [hexSep, if_neg h, List.append_nil]

theorem order_hex : ∀ (i : Nat) (B1 : List UInt8) (B2 : List UInt8), B1.length = B2.length →
    byteVal B1 < byteVal B2 →
    List.compareLex Ord.compare (hexSep i B1) (hexSep i B2) = Ordering.lt := by
  intro i B1
  induction B1 generalizing i with
  | nil =>
    intro B2 hlen hval
    cases B2 with
    | nil => simp [byteVal] at hval
    | cons b r => simp [List.length_cons] at hlen
  | cons b1 r1 ih =>
    intro B2 hlen hval
    cases B2 with
    | nil => simp [List.length_cons] at hlen
    | cons b2 r2 =>
      have hlen' : r1.length = r2.length := by
        simp only [List.length_cons] at hlen
        omega
      rcases Nat.lt_trichotomy b1.toNat b2.toNat with hlt | heq | hgt
      · have hb2 : b2.toNat ≤ 255 :=
          Nat.le_of_lt_succ (Nat.lt_of_lt_of_le b2.toNat_lt (Nat.le_of_eq (rfl : (2 ^ 8 : Nat) = 256)))
        exact compareLex_pb_lt hlt hb2 _ _
      · have hb : b1 = b2 := UInt8.toNat_inj.mp heq
        subst hb
        have hrv : byteVal r1 < byteVal r2 := by
          rw [byteVal_cons, byteVal_cons] at hval
          have hpow : (256 : Nat) ^ r2.length = 256 ^ r1.length := by rw [← hlen']
          rw [hpow] at hval
          omega
        by_cases hy : i = 3 ∨ i = 5 ∨ i = 7 ∨ i = 9
        · rw [hexSep_hy _ _ _ hy, hexSep_hy _ _ _ hy, compareLex_app_same _]
          exact ih (i + 1) r2 hlen' hrv
        · rw [hexSep_nohy _ _ _ hy, hexSep_nohy _ _ _ hy, compareLex_app_same _]
          exact ih (i + 1) r2 hlen' hrv
      · have hrev : byteVal (b2 :: r2) < byteVal (b1 :: r1) :=
          byteVal_lt_head hgt (by omega)
        omega

theorem order_core (B1 B2 : List UInt8) (hlen : B1.length = B2.length)
    (hval : byteVal B1 < byteVal B2) :
    List.compareLex Ord.compare (hexSep 0 B1) (hexSep 0 B2) = Ordering.lt :=
  order_hex 0 B1 B2 hlen hval

theorem hexSep_fmt (a1 a2 a3 a4 b1 b2 c1 c2 d1 d2 e1 e2 e3 e4 e5 e6 : UInt8) :
    hexSep 0 [a1, a2, a3, a4, b1, b2, c1, c2, d1, d2, e1, e2, e3, e4, e5, e6]
      = (RT.pb a1 ++ (RT.pb a2 ++ (RT.pb a3 ++ RT.pb a4))) ++ [45] ++ (RT.pb b1 ++ RT.pb b2) ++ [45]
        ++ (RT.pb c1 ++ RT.pb c2) ++ [45] ++ (RT.pb d1 ++ RT.pb d2) ++ [45]
        ++ (RT.pb e1 ++ (RT.pb e2 ++ (RT.pb e3 ++ (RT.pb e4 ++ (RT.pb e5 ++ RT.pb e6))))) := by
  simp [hexSep, pb_eq, List.append_assoc, List.cons_append, List.nil_append]

/-- The raw byte value of a UUIDv8's 16 stored bytes is the stored integer. -/
theorem byteVal_bytesOf (N : Nat) : byteVal (bytesOf N 16) = N % 256 ^ 16 := by
  show (bytesOf N 16).foldl RT.stepF 0 = N % 256 ^ 16
  rw [RT.fold_bytesOf N 16 0, Nat.zero_mul, Nat.zero_add]

/-- The transmitted hex text of a UUIDv8 binary, as the `format/1` result. -/
theorem fmt_hexSep (N : Nat) :
    Elixir.AshStrangler.UuidV8.«format/1» (bin (bytesOf N 16))
      = .ok (bin (hexSep 0 (bytesOf N 16))) := by
  have hb : bytesOf N 16 = [byteAt N 15, byteAt N 14, byteAt N 13, byteAt N 12, byteAt N 11,
      byteAt N 10, byteAt N 9, byteAt N 8, byteAt N 7, byteAt N 6, byteAt N 5, byteAt N 4,
      byteAt N 3, byteAt N 2, byteAt N 1, byteAt N 0] := by
    simp [bytesOf]
  rw [hb, RT.fmt, hexSep_fmt]

/-- The raw integer ordering behind `</2` on integer terms. -/
theorem lt_iff_int (a b : Int) :
    Erlang.erlang.«</2» (Lynx.Term.integer a) (Lynx.Term.integer b) = .ok Lynx.Term.true ↔ a < b := by
  simp [Lynx.Term.true, Lynx.Term.false]

theorem lt_of_lt_ok (a b : Int) (h : Erlang.erlang.«</2» (Lynx.Term.integer a)
    (Lynx.Term.integer b) = .ok Lynx.Term.true) : a < b :=
  (lt_iff_int a b).mp h

/-- The stored-integer order is strictly monotone in the unsigned part. -/
theorem hN_lt {m1 m2 N1 N2 : Nat} (hm1 : m1 < 4294967296) (hm2 : m2 < 4294967296)
    (hN1 : N1 = 2 ^ 100 + m1 / 4096 * 2 ^ 80 + 8 * 2 ^ 76 + m1 % 4096 * 2 ^ 64 + 2 * 2 ^ 62)
    (hN2 : N2 = 2 ^ 100 + m2 / 4096 * 2 ^ 80 + 8 * 2 ^ 76 + m2 % 4096 * 2 ^ 64 + 2 * 2 ^ 62)
    (h : m1 < m2) : N1 < N2 := by
  rw [hN1, hN2,
    show ((2 : Nat) ^ 100) = 1267650600228229401496703205376 from by decide,
    show ((2 : Nat) ^ 80) = 1208925819614629174706176 from by decide,
    show ((2 : Nat) ^ 76) = 75557863725914323419136 from by decide,
    show ((2 : Nat) ^ 64) = 18446744073709551616 from by decide,
    show ((2 : Nat) ^ 62) = 4611686018427387904 from by decide]
  omega

/-- The term-level order core: encoding two in-range parts and comparing the
binaries orders them exactly when the stored integers order. -/
theorem order_term_core (depth m1 m2 N1 N2 : Nat) (hm1 : m1 < 4294967296) (hm2 : m2 < 4294967296)
    (hN1 : N1 = 2 ^ 100 + m1 / 4096 * 2 ^ 80 + 8 * 2 ^ 76 + m1 % 4096 * 2 ^ 64 + 2 * 2 ^ 62)
    (hN2 : N2 = 2 ^ 100 + m2 / 4096 * 2 ^ 80 + 8 * 2 ^ 76 + m2 % 4096 * 2 ^ 64 + 2 * 2 ^ 62)
    (hNlt : N1 < N2) :
    (do
      let _3 ← Elixir.AshStrangler.UuidV8.«encode/4» (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth)
        (Lynx.Term.integer 0) (Lynx.Term.integer 1) (Lynx.Term.list [Lynx.Term.integer 32])
        (Lynx.Term.list [Lynx.Term.integer ((m1 : Int) - 2147483648)])
      let _2 ← Elixir.AshStrangler.UuidV8.«encode/4» (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth)
        (Lynx.Term.integer 0) (Lynx.Term.integer 1) (Lynx.Term.list [Lynx.Term.integer 32])
        (Lynx.Term.list [Lynx.Term.integer ((m2 : Int) - 2147483648)])
      Erlang.erlang.«</2» _3 _2) = .ok Lynx.Term.true := by
  rw [RT.encode_N depth m1 N1 hm1 hN1, RT.encode_N depth m2 N2 hm2 hN2, RT.BR1 N1 16,
    RT.BR1 N2 16, fmt_hexSep N1, fmt_hexSep N2]
  simp only [Except.bind, ↓Lynx.Except.bindReturned, pure_bind]
  have hp : (256 : Nat) ^ 16 = 2 ^ 128 := by decide
  have hN12 : N1 < 256 ^ 16 := by
    rw [hp]
    have hN1' := hN1
    rw [show ((2 : Nat) ^ 100) = 1267650600228229401496703205376 from by decide,
        show ((2 : Nat) ^ 80) = 1208925819614629174706176 from by decide,
        show ((2 : Nat) ^ 76) = 75557863725914323419136 from by decide,
        show ((2 : Nat) ^ 64) = 18446744073709551616 from by decide,
        show ((2 : Nat) ^ 62) = 4611686018427387904 from by decide] at hN1'
    rw [show ((2 : Nat) ^ 128) = 340282366920938463463374607431768211456 from by decide]
    omega
  have hN22 : N2 < 256 ^ 16 := by
    rw [hp]
    have hN2' := hN2
    rw [show ((2 : Nat) ^ 100) = 1267650600228229401496703205376 from by decide,
        show ((2 : Nat) ^ 80) = 1208925819614629174706176 from by decide,
        show ((2 : Nat) ^ 76) = 75557863725914323419136 from by decide,
        show ((2 : Nat) ^ 64) = 18446744073709551616 from by decide,
        show ((2 : Nat) ^ 62) = 4611686018427387904 from by decide] at hN2'
    rw [show ((2 : Nat) ^ 128) = 340282366920938463463374607431768211456 from by decide]
    omega
  exact term_lt_of_hex_compareLex _ _ (by simp [bytesOf, hexSep, pb])
    (order_core _ _ (by simp [bytesOf, hexSep, pb])
      (by rw [byteVal_bytesOf, byteVal_bytesOf, Nat.mod_eq_of_lt hN12, Nat.mod_eq_of_lt hN22]; omega))

end Elixir.AshStrangler.UuidV8.O

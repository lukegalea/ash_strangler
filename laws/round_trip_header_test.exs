# SPDX-FileCopyrightText: 2026 Luke Galea
#
# SPDX-License-Identifier: MIT

defmodule AshStrangler.Laws.RoundTripHeaderTest do
  @moduledoc """
  What is proven: the whole text round trip with a quantified estate and kind tag. For every
  integer `e` in 0..0xFFFF, every integer `t` in 1..0xFFF and every integer part in the signed
  range of its width, `decode/4` of `encode/4` with estate `e`, kind tag `t` is `{:ok, parts}`,
  for each of these width lists: `[16]`, `[32]` (`round_trip_estate_tag`), `[64]`, `[32, 32]`,
  `[16, 64]`, `[16, 32, 16]` and `[16, 16, 16, 16, 16]`. The ranges are exactly the guards of
  `check_header!/3`, so each law covers every header the encoder accepts at its widths.

  This is a quantified law: all three of `e`, `t` and `part` are parameters with ranges in
  `requires:`, not literals. `round_trip_test.exs` and `round_trip_widths_test.exs` prove the
  same statements for estate 0 and tag 1.

  The proof leans on the same postludes as the other round-trip laws. The decoder half
  (`postlude_decode_bits/DecodeBits.lean`) reads the estate and tag out of the 128-bit integer
  for any values; the text half (`postlude_round_trip/RoundTrip.lean`) builds the integer with
  all three values in it and carries it through `format/1` and the hex parser unchanged. The
  header fields are independent of the part's fields, so the payload half of the proof does
  not change. For the other width lists, `postlude_widths/Widths.lean` carries `_net` copies of
  its generic theorems (`rt_ens_net` and what it uses) with `e` and `t` as variables; each law
  below states one list, since the law language has no way to name "every list of widths".

  Not proven, and therefore not claimed: width lists outside the seven named (the postlude
  covers every list of 16, 32 and 64 with a sum of at most 94, no law says so), nil parts
  (nil_parts_test.exs), upper-case hex on input, and order for a quantified header.

  What is only measured: the SQL printer, and the string round trip over generated inputs of
  every width, in `uuid_v8_test.exs`, against a real Postgres.
  """

  use ExUnit.Case, async: false
  use Lynx.Case

  @tag timeout: :infinity

  alias AshStrangler.UuidV8

  laws "round trip header",
    options: [maxHeartbeats: 8_000_000, maxRecDepth: 200_000] do
    cutoff_impls(Enumerable, except: [List])
    cutoff(&Elixir.Kernel.inspect/1)
    cutoff(&Elixir.Kernel.inspect/2)
    cutoff(&Elixir.Kernel.struct!/2)
    cutoff(Elixir.String.Chars)
    cutoff(Elixir.Inspect)
    cutoff(&Elixir.ArgumentError.exception/1)
    cutoff(&Elixir.Range.size/1)

    postlude(["postlude_decode_bits", "postlude_round_trip", "postlude_widths"])

    law(round_trip_estate_tag(e, t, part),
      requires:
        is_integer(e) and e >= 0 and e <= 65_535 and
          is_integer(t) and t >= 1 and t <= 4_095 and
          is_integer(part) and part >= -2_147_483_648 and part <= 2_147_483_647,
      ensures:
        UuidV8.decode(e, t, [32], UuidV8.encode(e, t, [32], [part])) == {:ok, [part]},
      proof: ~LEAN"""
      exact ⟨0, fun depth _ => by
        rw [«round_trip_estate_tag:requires/3»] at requires
        simp only [Elixir.AshStrangler.UuidV8.W.andAlso_iff, and_assoc] at requires
        obtain ⟨a1, b1, c1, a2, b2, c2, a3, b3, c3⟩ := requires
        obtain ⟨e0, rfl⟩ := (Elixir.AshStrangler.UuidV8.W.isint_iff _).mp a1
        obtain ⟨t0, rfl⟩ := (Elixir.AshStrangler.UuidV8.W.isint_iff _).mp a2
        obtain ⟨n, rfl⟩ := (Elixir.AshStrangler.UuidV8.W.isint_iff _).mp a3
        rw [Elixir.AshStrangler.UuidV8.W.ge_iff] at b1 b2 b3
        rw [Elixir.AshStrangler.UuidV8.W.le_iff] at c1 c2 c3
        obtain ⟨m, hmi, hmlt⟩ : ∃ m : Nat, n + 2147483648 = (m : Int) ∧ m < 4294967296 :=
          ⟨(n + 2147483648).toNat, by omega, by omega⟩
        obtain ⟨en, hen⟩ : ∃ en : Nat, e0 = (en : Int) := ⟨e0.toNat, by omega⟩
        obtain ⟨tn, htn⟩ : ∃ tn : Nat, t0 = (tn : Int) := ⟨t0.toNat, by omega⟩
        have hX0 : n = (m : Int) - 2147483648 := by omega
        subst hX0 hen htn
        have he : en ≤ 65535 := by omega
        have ht1 : 1 ≤ tn := by omega
        have ht2 : tn ≤ 4095 := by omega
        simp only [«round_trip_estate_tag:ensures/3», Lynx.apply_eq]
        obtain ⟨N, hNdef⟩ : ∃ N : Nat, N = en * 2 ^ 112 + tn * 2 ^ 100 + m / 4096 * 2 ^ 80
            + 8 * 2 ^ 76 + m % 4096 * 2 ^ 64 + 2 * 2 ^ 62 := ⟨_, rfl⟩
        rw [Elixir.AshStrangler.UuidV8.RT.round_trip_core'_net _ depth en tn m N he ht1 ht2 hmlt hNdef]
        have hchk := Elixir.AshStrangler.UuidV8.RT.check_header_ok en tn he ht1 ht2
        simp only [AshStrangler.UuidV8.«decode_bits/4», hchk, Except.bind, ↓Lynx.Except.bindReturned, pure_bind, reduceCtorEq, ↓reduceIte]
        obtain ⟨bytesN, validN, hobN⟩ := Elixir.AshStrangler.UuidV8.decode_bits_hob N
        rw [hobN]
        simp only [Except.bind, ↓Lynx.Except.bindReturned, Lynx.Except.pure_eq_ok, pure_bind, reduceCtorEq]
        rw [← hobN]
        have hfacts := Elixir.AshStrangler.UuidV8.net_fields en tn m N he ht2 hmlt hNdef
        obtain ⟨fE, fT, fA, f4, fB, f2, fC⟩ := hfacts
        have hsplit := Elixir.AshStrangler.UuidV8.decode_bits_split_net en tn m N fE fT fA f4 fB f2 fC
        have hend : Lynx.Term.Bitstring.matchEnd (Lynx.Term.Bitstring.ofBits []) = true := by simp [Lynx.Term.Bitstring.matchEnd_bits]
        simp (config := {decide := true}) [hsplit, Lynx.Except.andAlso, Lynx.Except.orElse, Lynx.Except.guard, Lynx.Term.isMember, Erlang.erlang.«is_integer/1», Erlang.erlang.«>=/2», Erlang.erlang.«=</2», Erlang.erlang.«==/2», Erlang.erlang.«not/1», Erlang.erlang.«>/2», AshStrangler.UuidV8.«unpack/2»]
        have hpay' := Elixir.AshStrangler.UuidV8.decode_bits_payload m hmlt
        have hpre := Elixir.AshStrangler.UuidV8.decode_bits_prefix m hmlt
        rw [hpay']
        simp only [hpre, Except.bind, ↓Lynx.Except.bindReturned, Lynx.Except.pure_eq_ok, pure_bind, reduceCtorEq, ↓reduceIte, Erlang.program.«Elixir.AshStrangler.UuidV8:-unpack/2-fun-0-/2».pure, Elixir.Enum.«map_reduce/3», Elixir.Enum.«-map_reduce/3-fun-0-/3», Elixir.Enum.«-map_reduce/3-anonymous-2-/3», Elixir.Enum.«-map_reduce/3-anonymous-3-/4», Elixir.Enum.«-map_reduce/3-anonymous-4-/3», Elixir.Enum.«-map_reduce/3-lists^foldl/2-/3», Elixir.Enum.«-map_reduce/3-lists^mapfoldl/2-/3», AshStrangler.UuidV8.«-unpack/2-fun-0-/2», AshStrangler.UuidV8.«unpack/2», Lynx.Term.Bitstring.integerBits_length, List.take_length, List.length_map, List.length_range, Lynx.Term.Bitstring.decodeInteger_integerBits (w := 32), Erlang.erlang.«bsl/2», Erlang.erlang.«is_list/1».eq_2, Lynx.Term.Bitstring.extract_some, Lynx.Term.Bitstring.matchTail_bits, Lynx.Term.Bitstring.matchEnd_bits, Lynx.Except.tryWith_ok, Lynx.Except.tryWith_error, Erlang.erlang.«is_function/2», Erlang.erlang.«bit_size/1», Erlang.erlang.«-/2_integers», Int.reduceAdd, Int.reduceSub, Int.reduceMul, Nat.reduceSub, Nat.reduceAdd, ↓decide]
        simp [Erlang.erlang.«=:=/2», Erlang.erlang.«and/2», Lynx.Except.guard, Lynx.Except.tryWith_ok, Lynx.Except.tryWith_error]
        have hpost := Lynx.Term.Bitstring.matchInteger_big 0 62 0
        simp [Lynx.Term.Bitstring.ofBits] at hpost
        have hX : (m : Int) - ((1 : Int) <<< (31 : Nat)) = (m : Int) - 2147483648 := by
          rw [show ((1 : Int) <<< (31 : Nat)) = 2147483648 from by decide]
        have hf : (((6 : Fin 8) : Nat)) = 6 := rfl
        have hz0 : Lynx.Term.Bitstring.integerBits 0 0 false = [] := List.eq_nil_of_length_eq_zero (by simp)
        have hend2 : Lynx.Term.Bitstring.matchEnd (Lynx.Term.bitstring (Lynx.Term.Bitstring.pack []) 0 (Lynx.Term.Bitstring.pack_valid [])) = true := by exact hend
        simp (config := {decide := true}) [hpost, hX, hf, hz0, hend2, Int.natCast_add, Lynx.Term.Bitstring.ofBits, Lynx.Term.Bitstring.pack_bitSize, Lynx.Term.Bitstring.pack_size, Lynx.Term.Bitstring.bitSize, Nat.mod_one, Erlang.erlang.«bit_size/1»]
        ⟩
      """
    )

    law(round_trip_estate_tag_16(e, t, part),
      requires:
        is_integer(e) and e >= 0 and e <= 65_535 and
          is_integer(t) and t >= 1 and t <= 4_095 and
          is_integer(part) and part >= -32_768 and part <= 32_767,
      ensures:
        UuidV8.decode(e, t, [16], UuidV8.encode(e, t, [16], [part])) == {:ok, [part]},
      proof: ~LEAN"""
      exact ⟨0, fun depth _ => by
        rw [«round_trip_estate_tag_16:requires/3»] at requires
        simp only [Elixir.AshStrangler.UuidV8.W.andAlso_iff, and_assoc] at requires
        obtain ⟨a1, b1, c1, a2, b2, c2, a3, b3, c3⟩ := requires
        obtain ⟨e0, rfl⟩ := (Elixir.AshStrangler.UuidV8.W.isint_iff _).mp a1
        rw [Elixir.AshStrangler.UuidV8.W.ge_iff] at b1
        rw [Elixir.AshStrangler.UuidV8.W.le_iff] at c1
        obtain ⟨t0, rfl⟩ := (Elixir.AshStrangler.UuidV8.W.isint_iff _).mp a2
        rw [Elixir.AshStrangler.UuidV8.W.ge_iff] at b2
        rw [Elixir.AshStrangler.UuidV8.W.le_iff] at c2
        obtain ⟨n1, rfl⟩ := (Elixir.AshStrangler.UuidV8.W.isint_iff _).mp a3
        rw [Elixir.AshStrangler.UuidV8.W.ge_iff] at b3
        rw [Elixir.AshStrangler.UuidV8.W.le_iff] at c3
        obtain ⟨en, hen⟩ : ∃ en : Nat, e0 = (en : Int) := ⟨e0.toNat, by omega⟩
        obtain ⟨tn, htn⟩ : ∃ tn : Nat, t0 = (tn : Int) := ⟨t0.toNat, by omega⟩
        subst hen htn
        have he : en ≤ 65535 := by omega
        have ht1 : 1 ≤ tn := by omega
        have ht2 : tn ≤ 4095 := by omega
        simp only [«round_trip_estate_tag_16:ensures/3», Lynx.apply_eq]
        exact Elixir.AshStrangler.UuidV8.W.rt_ens_net depth en tn he ht1 ht2 (16, (n1 + 32768).toNat) [] (by simp [Elixir.AshStrangler.UuidV8.W.Fit] <;> omega) (by simp) _ _ rfl (by simp [Elixir.AshStrangler.UuidV8.W.pT] <;> omega)
        ⟩
      """
    )

    law(round_trip_estate_tag_64(e, t, part),
      requires:
        is_integer(e) and e >= 0 and e <= 65_535 and
          is_integer(t) and t >= 1 and t <= 4_095 and
          is_integer(part) and part >= -9_223_372_036_854_775_808 and part <= 9_223_372_036_854_775_807,
      ensures:
        UuidV8.decode(e, t, [64], UuidV8.encode(e, t, [64], [part])) == {:ok, [part]},
      proof: ~LEAN"""
      exact ⟨0, fun depth _ => by
        rw [«round_trip_estate_tag_64:requires/3»] at requires
        simp only [Elixir.AshStrangler.UuidV8.W.andAlso_iff, and_assoc] at requires
        obtain ⟨a1, b1, c1, a2, b2, c2, a3, b3, c3⟩ := requires
        obtain ⟨e0, rfl⟩ := (Elixir.AshStrangler.UuidV8.W.isint_iff _).mp a1
        rw [Elixir.AshStrangler.UuidV8.W.ge_iff] at b1
        rw [Elixir.AshStrangler.UuidV8.W.le_iff] at c1
        obtain ⟨t0, rfl⟩ := (Elixir.AshStrangler.UuidV8.W.isint_iff _).mp a2
        rw [Elixir.AshStrangler.UuidV8.W.ge_iff] at b2
        rw [Elixir.AshStrangler.UuidV8.W.le_iff] at c2
        obtain ⟨n1, rfl⟩ := (Elixir.AshStrangler.UuidV8.W.isint_iff _).mp a3
        rw [Elixir.AshStrangler.UuidV8.W.ge_iff] at b3
        rw [Elixir.AshStrangler.UuidV8.W.le_iff] at c3
        obtain ⟨en, hen⟩ : ∃ en : Nat, e0 = (en : Int) := ⟨e0.toNat, by omega⟩
        obtain ⟨tn, htn⟩ : ∃ tn : Nat, t0 = (tn : Int) := ⟨t0.toNat, by omega⟩
        subst hen htn
        have he : en ≤ 65535 := by omega
        have ht1 : 1 ≤ tn := by omega
        have ht2 : tn ≤ 4095 := by omega
        simp only [«round_trip_estate_tag_64:ensures/3», Lynx.apply_eq]
        exact Elixir.AshStrangler.UuidV8.W.rt_ens_net depth en tn he ht1 ht2 (64, (n1 + 9223372036854775808).toNat) [] (by simp [Elixir.AshStrangler.UuidV8.W.Fit] <;> omega) (by simp) _ _ rfl (by simp [Elixir.AshStrangler.UuidV8.W.pT] <;> omega)
        ⟩
      """
    )

    law(round_trip_estate_tag_32_32(e, t, p1, p2),
      requires:
        is_integer(e) and e >= 0 and e <= 65_535 and
          is_integer(t) and t >= 1 and t <= 4_095 and
          is_integer(p1) and p1 >= -2_147_483_648 and p1 <= 2_147_483_647 and
          is_integer(p2) and p2 >= -2_147_483_648 and p2 <= 2_147_483_647,
      ensures:
        UuidV8.decode(e, t, [32, 32], UuidV8.encode(e, t, [32, 32], [p1, p2])) == {:ok, [p1, p2]},
      proof: ~LEAN"""
      exact ⟨0, fun depth _ => by
        rw [«round_trip_estate_tag_32_32:requires/4»] at requires
        simp only [Elixir.AshStrangler.UuidV8.W.andAlso_iff, and_assoc] at requires
        obtain ⟨a1, b1, c1, a2, b2, c2, a3, b3, c3, a4, b4, c4⟩ := requires
        obtain ⟨e0, rfl⟩ := (Elixir.AshStrangler.UuidV8.W.isint_iff _).mp a1
        rw [Elixir.AshStrangler.UuidV8.W.ge_iff] at b1
        rw [Elixir.AshStrangler.UuidV8.W.le_iff] at c1
        obtain ⟨t0, rfl⟩ := (Elixir.AshStrangler.UuidV8.W.isint_iff _).mp a2
        rw [Elixir.AshStrangler.UuidV8.W.ge_iff] at b2
        rw [Elixir.AshStrangler.UuidV8.W.le_iff] at c2
        obtain ⟨n1, rfl⟩ := (Elixir.AshStrangler.UuidV8.W.isint_iff _).mp a3
        rw [Elixir.AshStrangler.UuidV8.W.ge_iff] at b3
        rw [Elixir.AshStrangler.UuidV8.W.le_iff] at c3
        obtain ⟨n2, rfl⟩ := (Elixir.AshStrangler.UuidV8.W.isint_iff _).mp a4
        rw [Elixir.AshStrangler.UuidV8.W.ge_iff] at b4
        rw [Elixir.AshStrangler.UuidV8.W.le_iff] at c4
        obtain ⟨en, hen⟩ : ∃ en : Nat, e0 = (en : Int) := ⟨e0.toNat, by omega⟩
        obtain ⟨tn, htn⟩ : ∃ tn : Nat, t0 = (tn : Int) := ⟨t0.toNat, by omega⟩
        subst hen htn
        have he : en ≤ 65535 := by omega
        have ht1 : 1 ≤ tn := by omega
        have ht2 : tn ≤ 4095 := by omega
        simp only [«round_trip_estate_tag_32_32:ensures/4», Lynx.apply_eq]
        exact Elixir.AshStrangler.UuidV8.W.rt_ens_net depth en tn he ht1 ht2 (32, (n1 + 2147483648).toNat) [(32, (n2 + 2147483648).toNat)] (by simp [Elixir.AshStrangler.UuidV8.W.Fit] <;> omega) (by simp) _ _ rfl (by simp [Elixir.AshStrangler.UuidV8.W.pT] <;> omega)
        ⟩
      """
    )

    law(round_trip_estate_tag_16_64(e, t, p1, p2),
      requires:
        is_integer(e) and e >= 0 and e <= 65_535 and
          is_integer(t) and t >= 1 and t <= 4_095 and
          is_integer(p1) and p1 >= -32_768 and p1 <= 32_767 and
          is_integer(p2) and p2 >= -9_223_372_036_854_775_808 and p2 <= 9_223_372_036_854_775_807,
      ensures:
        UuidV8.decode(e, t, [16, 64], UuidV8.encode(e, t, [16, 64], [p1, p2])) == {:ok, [p1, p2]},
      proof: ~LEAN"""
      exact ⟨0, fun depth _ => by
        rw [«round_trip_estate_tag_16_64:requires/4»] at requires
        simp only [Elixir.AshStrangler.UuidV8.W.andAlso_iff, and_assoc] at requires
        obtain ⟨a1, b1, c1, a2, b2, c2, a3, b3, c3, a4, b4, c4⟩ := requires
        obtain ⟨e0, rfl⟩ := (Elixir.AshStrangler.UuidV8.W.isint_iff _).mp a1
        rw [Elixir.AshStrangler.UuidV8.W.ge_iff] at b1
        rw [Elixir.AshStrangler.UuidV8.W.le_iff] at c1
        obtain ⟨t0, rfl⟩ := (Elixir.AshStrangler.UuidV8.W.isint_iff _).mp a2
        rw [Elixir.AshStrangler.UuidV8.W.ge_iff] at b2
        rw [Elixir.AshStrangler.UuidV8.W.le_iff] at c2
        obtain ⟨n1, rfl⟩ := (Elixir.AshStrangler.UuidV8.W.isint_iff _).mp a3
        rw [Elixir.AshStrangler.UuidV8.W.ge_iff] at b3
        rw [Elixir.AshStrangler.UuidV8.W.le_iff] at c3
        obtain ⟨n2, rfl⟩ := (Elixir.AshStrangler.UuidV8.W.isint_iff _).mp a4
        rw [Elixir.AshStrangler.UuidV8.W.ge_iff] at b4
        rw [Elixir.AshStrangler.UuidV8.W.le_iff] at c4
        obtain ⟨en, hen⟩ : ∃ en : Nat, e0 = (en : Int) := ⟨e0.toNat, by omega⟩
        obtain ⟨tn, htn⟩ : ∃ tn : Nat, t0 = (tn : Int) := ⟨t0.toNat, by omega⟩
        subst hen htn
        have he : en ≤ 65535 := by omega
        have ht1 : 1 ≤ tn := by omega
        have ht2 : tn ≤ 4095 := by omega
        simp only [«round_trip_estate_tag_16_64:ensures/4», Lynx.apply_eq]
        exact Elixir.AshStrangler.UuidV8.W.rt_ens_net depth en tn he ht1 ht2 (16, (n1 + 32768).toNat) [(64, (n2 + 9223372036854775808).toNat)] (by simp [Elixir.AshStrangler.UuidV8.W.Fit] <;> omega) (by simp) _ _ rfl (by simp [Elixir.AshStrangler.UuidV8.W.pT] <;> omega)
        ⟩
      """
    )

    law(round_trip_estate_tag_16_32_16(e, t, p1, p2, p3),
      requires:
        is_integer(e) and e >= 0 and e <= 65_535 and
          is_integer(t) and t >= 1 and t <= 4_095 and
          is_integer(p1) and p1 >= -32_768 and p1 <= 32_767 and
          is_integer(p2) and p2 >= -2_147_483_648 and p2 <= 2_147_483_647 and
          is_integer(p3) and p3 >= -32_768 and p3 <= 32_767,
      ensures:
        UuidV8.decode(e, t, [16, 32, 16], UuidV8.encode(e, t, [16, 32, 16], [p1, p2, p3])) == {:ok, [p1, p2, p3]},
      proof: ~LEAN"""
      exact ⟨0, fun depth _ => by
        rw [«round_trip_estate_tag_16_32_16:requires/5»] at requires
        simp only [Elixir.AshStrangler.UuidV8.W.andAlso_iff, and_assoc] at requires
        obtain ⟨a1, b1, c1, a2, b2, c2, a3, b3, c3, a4, b4, c4, a5, b5, c5⟩ := requires
        obtain ⟨e0, rfl⟩ := (Elixir.AshStrangler.UuidV8.W.isint_iff _).mp a1
        rw [Elixir.AshStrangler.UuidV8.W.ge_iff] at b1
        rw [Elixir.AshStrangler.UuidV8.W.le_iff] at c1
        obtain ⟨t0, rfl⟩ := (Elixir.AshStrangler.UuidV8.W.isint_iff _).mp a2
        rw [Elixir.AshStrangler.UuidV8.W.ge_iff] at b2
        rw [Elixir.AshStrangler.UuidV8.W.le_iff] at c2
        obtain ⟨n1, rfl⟩ := (Elixir.AshStrangler.UuidV8.W.isint_iff _).mp a3
        rw [Elixir.AshStrangler.UuidV8.W.ge_iff] at b3
        rw [Elixir.AshStrangler.UuidV8.W.le_iff] at c3
        obtain ⟨n2, rfl⟩ := (Elixir.AshStrangler.UuidV8.W.isint_iff _).mp a4
        rw [Elixir.AshStrangler.UuidV8.W.ge_iff] at b4
        rw [Elixir.AshStrangler.UuidV8.W.le_iff] at c4
        obtain ⟨n3, rfl⟩ := (Elixir.AshStrangler.UuidV8.W.isint_iff _).mp a5
        rw [Elixir.AshStrangler.UuidV8.W.ge_iff] at b5
        rw [Elixir.AshStrangler.UuidV8.W.le_iff] at c5
        obtain ⟨en, hen⟩ : ∃ en : Nat, e0 = (en : Int) := ⟨e0.toNat, by omega⟩
        obtain ⟨tn, htn⟩ : ∃ tn : Nat, t0 = (tn : Int) := ⟨t0.toNat, by omega⟩
        subst hen htn
        have he : en ≤ 65535 := by omega
        have ht1 : 1 ≤ tn := by omega
        have ht2 : tn ≤ 4095 := by omega
        simp only [«round_trip_estate_tag_16_32_16:ensures/5», Lynx.apply_eq]
        exact Elixir.AshStrangler.UuidV8.W.rt_ens_net depth en tn he ht1 ht2 (16, (n1 + 32768).toNat) [(32, (n2 + 2147483648).toNat), (16, (n3 + 32768).toNat)] (by simp [Elixir.AshStrangler.UuidV8.W.Fit] <;> omega) (by simp) _ _ rfl (by simp [Elixir.AshStrangler.UuidV8.W.pT] <;> omega)
        ⟩
      """
    )

    law(round_trip_estate_tag_16_16_16_16_16(e, t, p1, p2, p3, p4, p5),
      requires:
        is_integer(e) and e >= 0 and e <= 65_535 and
          is_integer(t) and t >= 1 and t <= 4_095 and
          is_integer(p1) and p1 >= -32_768 and p1 <= 32_767 and
          is_integer(p2) and p2 >= -32_768 and p2 <= 32_767 and
          is_integer(p3) and p3 >= -32_768 and p3 <= 32_767 and
          is_integer(p4) and p4 >= -32_768 and p4 <= 32_767 and
          is_integer(p5) and p5 >= -32_768 and p5 <= 32_767,
      ensures:
        UuidV8.decode(e, t, [16, 16, 16, 16, 16], UuidV8.encode(e, t, [16, 16, 16, 16, 16], [p1, p2, p3, p4, p5])) == {:ok, [p1, p2, p3, p4, p5]},
      proof: ~LEAN"""
      exact ⟨0, fun depth _ => by
        rw [«round_trip_estate_tag_16_16_16_16_16:requires/7»] at requires
        simp only [Elixir.AshStrangler.UuidV8.W.andAlso_iff, and_assoc] at requires
        obtain ⟨a1, b1, c1, a2, b2, c2, a3, b3, c3, a4, b4, c4, a5, b5, c5, a6, b6, c6, a7, b7, c7⟩ := requires
        obtain ⟨e0, rfl⟩ := (Elixir.AshStrangler.UuidV8.W.isint_iff _).mp a1
        rw [Elixir.AshStrangler.UuidV8.W.ge_iff] at b1
        rw [Elixir.AshStrangler.UuidV8.W.le_iff] at c1
        obtain ⟨t0, rfl⟩ := (Elixir.AshStrangler.UuidV8.W.isint_iff _).mp a2
        rw [Elixir.AshStrangler.UuidV8.W.ge_iff] at b2
        rw [Elixir.AshStrangler.UuidV8.W.le_iff] at c2
        obtain ⟨n1, rfl⟩ := (Elixir.AshStrangler.UuidV8.W.isint_iff _).mp a3
        rw [Elixir.AshStrangler.UuidV8.W.ge_iff] at b3
        rw [Elixir.AshStrangler.UuidV8.W.le_iff] at c3
        obtain ⟨n2, rfl⟩ := (Elixir.AshStrangler.UuidV8.W.isint_iff _).mp a4
        rw [Elixir.AshStrangler.UuidV8.W.ge_iff] at b4
        rw [Elixir.AshStrangler.UuidV8.W.le_iff] at c4
        obtain ⟨n3, rfl⟩ := (Elixir.AshStrangler.UuidV8.W.isint_iff _).mp a5
        rw [Elixir.AshStrangler.UuidV8.W.ge_iff] at b5
        rw [Elixir.AshStrangler.UuidV8.W.le_iff] at c5
        obtain ⟨n4, rfl⟩ := (Elixir.AshStrangler.UuidV8.W.isint_iff _).mp a6
        rw [Elixir.AshStrangler.UuidV8.W.ge_iff] at b6
        rw [Elixir.AshStrangler.UuidV8.W.le_iff] at c6
        obtain ⟨n5, rfl⟩ := (Elixir.AshStrangler.UuidV8.W.isint_iff _).mp a7
        rw [Elixir.AshStrangler.UuidV8.W.ge_iff] at b7
        rw [Elixir.AshStrangler.UuidV8.W.le_iff] at c7
        obtain ⟨en, hen⟩ : ∃ en : Nat, e0 = (en : Int) := ⟨e0.toNat, by omega⟩
        obtain ⟨tn, htn⟩ : ∃ tn : Nat, t0 = (tn : Int) := ⟨t0.toNat, by omega⟩
        subst hen htn
        have he : en ≤ 65535 := by omega
        have ht1 : 1 ≤ tn := by omega
        have ht2 : tn ≤ 4095 := by omega
        simp only [«round_trip_estate_tag_16_16_16_16_16:ensures/7», Lynx.apply_eq]
        exact Elixir.AshStrangler.UuidV8.W.rt_ens_net depth en tn he ht1 ht2 (16, (n1 + 32768).toNat) [(16, (n2 + 32768).toNat), (16, (n3 + 32768).toNat), (16, (n4 + 32768).toNat), (16, (n5 + 32768).toNat)] (by simp [Elixir.AshStrangler.UuidV8.W.Fit] <;> omega) (by simp) _ _ rfl (by simp [Elixir.AshStrangler.UuidV8.W.pT] <;> omega)
        ⟩
      """
    )
  end
end

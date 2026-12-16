# SPDX-FileCopyrightText: 2026 Luke Galea
#
# SPDX-License-Identifier: MIT

defmodule AshStrangler.Laws.RoundTripWidthsTest do
  @moduledoc """
  What is proven: the whole text round trip for several widths and several parts. For estate 0
  and kind tag 1, `decode/4` of `encode/4` is `{:ok, parts}` for every signed integer parts that
  fits its width, for each of these width lists: `[16]`, `[64]`, `[32, 32]`, `[16, 64]`,
  `[16, 32, 16]` and `[16, 16, 16, 16, 16]`. Each law is quantified: its parts are parameters
  with a range in `requires:`, not literals. `round_trip_test.exs` proves `[32]`.

  The proof is one theorem for every list. `postlude_widths/Widths.lean` proves
  `round_trip_gen` for every non-empty list of widths drawn from 16, 32 and 64 whose sum is at
  most 94, with a part in range for each width: `check_header!/3`, `pack_payload/2`,
  `encode/4` and the hex text, `decode_bits/4` and `unpack/2` are each shown for an arbitrary
  such list by induction on it. Each law below states one instance of it; the law language
  has no way to name "every list of widths", so the quantification over widths lives in the
  postlude and not in a law.

  Not proven, and therefore not claimed: width lists outside the six named (the postlude covers
  them, no law says so), round-trip with nil parts (nil-output propagation is covered in nil_parts_test.exs), a quantified estate or tag, upper-case hex on input, and
  order preservation (that sorting the UUIDs sorts the keys).

  What is only measured: the SQL printer, and the string round trip over generated inputs of
  every width, in `uuid_v8_test.exs`, against a real Postgres.
  """

  use ExUnit.Case, async: false
  use Lynx.Case

  @tag timeout: :infinity

  alias AshStrangler.UuidV8

  laws "round trip widths",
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

    law(round_trip_16(part),
      requires: is_integer(part) and part >= -32_768 and part <= 32_767,
      ensures: UuidV8.decode(0, 1, [16], UuidV8.encode(0, 1, [16], [part])) == {:ok, [part]},
      proof: ~LEAN"""
      exact ⟨0, fun depth _ => by
        rw [«round_trip_16:requires/1»] at requires
        simp only [Elixir.AshStrangler.UuidV8.W.andAlso_iff, and_assoc] at requires
        obtain ⟨a1, b1, c1⟩ := requires
        obtain ⟨n1, rfl⟩ := (Elixir.AshStrangler.UuidV8.W.isint_iff _).mp a1
        rw [Elixir.AshStrangler.UuidV8.W.ge_iff] at b1
        rw [Elixir.AshStrangler.UuidV8.W.le_iff] at c1
        simp only [«round_trip_16:ensures/1», Lynx.apply_eq]
        exact Elixir.AshStrangler.UuidV8.W.rt_ens depth (16, (n1 + 32768).toNat) [] (by simp [Elixir.AshStrangler.UuidV8.W.Fit] <;> omega) (by simp) _ _ rfl (by simp [Elixir.AshStrangler.UuidV8.W.pT] <;> omega)
        ⟩
      """
    )

    law(round_trip_64(part),
      requires:
        is_integer(part) and part >= -9_223_372_036_854_775_808 and
          part <= 9_223_372_036_854_775_807,
      ensures: UuidV8.decode(0, 1, [64], UuidV8.encode(0, 1, [64], [part])) == {:ok, [part]},
      proof: ~LEAN"""
      exact ⟨0, fun depth _ => by
        rw [«round_trip_64:requires/1»] at requires
        simp only [Elixir.AshStrangler.UuidV8.W.andAlso_iff, and_assoc] at requires
        obtain ⟨a1, b1, c1⟩ := requires
        obtain ⟨n1, rfl⟩ := (Elixir.AshStrangler.UuidV8.W.isint_iff _).mp a1
        rw [Elixir.AshStrangler.UuidV8.W.ge_iff] at b1
        rw [Elixir.AshStrangler.UuidV8.W.le_iff] at c1
        simp only [«round_trip_64:ensures/1», Lynx.apply_eq]
        exact Elixir.AshStrangler.UuidV8.W.rt_ens depth (64, (n1 + 9223372036854775808).toNat) [] (by simp [Elixir.AshStrangler.UuidV8.W.Fit] <;> omega) (by simp) _ _ rfl (by simp [Elixir.AshStrangler.UuidV8.W.pT] <;> omega)
        ⟩
      """
    )

    law(round_trip_32_32(p1, p2),
      requires:
        is_integer(p1) and p1 >= -2_147_483_648 and p1 <= 2_147_483_647 and is_integer(p2) and
          p2 >= -2_147_483_648 and p2 <= 2_147_483_647,
      ensures:
        UuidV8.decode(0, 1, [32, 32], UuidV8.encode(0, 1, [32, 32], [p1, p2])) == {:ok, [p1, p2]},
      proof: ~LEAN"""
      exact ⟨0, fun depth _ => by
        rw [«round_trip_32_32:requires/2»] at requires
        simp only [Elixir.AshStrangler.UuidV8.W.andAlso_iff, and_assoc] at requires
        obtain ⟨a1, b1, c1, a2, b2, c2⟩ := requires
        obtain ⟨n1, rfl⟩ := (Elixir.AshStrangler.UuidV8.W.isint_iff _).mp a1
        rw [Elixir.AshStrangler.UuidV8.W.ge_iff] at b1
        rw [Elixir.AshStrangler.UuidV8.W.le_iff] at c1
        obtain ⟨n2, rfl⟩ := (Elixir.AshStrangler.UuidV8.W.isint_iff _).mp a2
        rw [Elixir.AshStrangler.UuidV8.W.ge_iff] at b2
        rw [Elixir.AshStrangler.UuidV8.W.le_iff] at c2
        simp only [«round_trip_32_32:ensures/2», Lynx.apply_eq]
        exact Elixir.AshStrangler.UuidV8.W.rt_ens depth (32, (n1 + 2147483648).toNat) [(32, (n2 + 2147483648).toNat)] (by simp [Elixir.AshStrangler.UuidV8.W.Fit] <;> omega) (by simp) _ _ rfl (by simp [Elixir.AshStrangler.UuidV8.W.pT] <;> omega)
        ⟩
      """
    )

    law(round_trip_16_64(p1, p2),
      requires:
        is_integer(p1) and p1 >= -32_768 and p1 <= 32_767 and is_integer(p2) and
          p2 >= -9_223_372_036_854_775_808 and p2 <= 9_223_372_036_854_775_807,
      ensures:
        UuidV8.decode(0, 1, [16, 64], UuidV8.encode(0, 1, [16, 64], [p1, p2])) == {:ok, [p1, p2]},
      proof: ~LEAN"""
      exact ⟨0, fun depth _ => by
        rw [«round_trip_16_64:requires/2»] at requires
        simp only [Elixir.AshStrangler.UuidV8.W.andAlso_iff, and_assoc] at requires
        obtain ⟨a1, b1, c1, a2, b2, c2⟩ := requires
        obtain ⟨n1, rfl⟩ := (Elixir.AshStrangler.UuidV8.W.isint_iff _).mp a1
        rw [Elixir.AshStrangler.UuidV8.W.ge_iff] at b1
        rw [Elixir.AshStrangler.UuidV8.W.le_iff] at c1
        obtain ⟨n2, rfl⟩ := (Elixir.AshStrangler.UuidV8.W.isint_iff _).mp a2
        rw [Elixir.AshStrangler.UuidV8.W.ge_iff] at b2
        rw [Elixir.AshStrangler.UuidV8.W.le_iff] at c2
        simp only [«round_trip_16_64:ensures/2», Lynx.apply_eq]
        exact Elixir.AshStrangler.UuidV8.W.rt_ens depth (16, (n1 + 32768).toNat) [(64, (n2 + 9223372036854775808).toNat)] (by simp [Elixir.AshStrangler.UuidV8.W.Fit] <;> omega) (by simp) _ _ rfl (by simp [Elixir.AshStrangler.UuidV8.W.pT] <;> omega)
        ⟩
      """
    )

    law(round_trip_16_32_16(p1, p2, p3),
      requires:
        is_integer(p1) and p1 >= -32_768 and p1 <= 32_767 and is_integer(p2) and
          p2 >= -2_147_483_648 and p2 <= 2_147_483_647 and is_integer(p3) and p3 >= -32_768 and
          p3 <= 32_767,
      ensures:
        UuidV8.decode(0, 1, [16, 32, 16], UuidV8.encode(0, 1, [16, 32, 16], [p1, p2, p3])) ==
          {:ok, [p1, p2, p3]},
      proof: ~LEAN"""
      exact ⟨0, fun depth _ => by
        rw [«round_trip_16_32_16:requires/3»] at requires
        simp only [Elixir.AshStrangler.UuidV8.W.andAlso_iff, and_assoc] at requires
        obtain ⟨a1, b1, c1, a2, b2, c2, a3, b3, c3⟩ := requires
        obtain ⟨n1, rfl⟩ := (Elixir.AshStrangler.UuidV8.W.isint_iff _).mp a1
        rw [Elixir.AshStrangler.UuidV8.W.ge_iff] at b1
        rw [Elixir.AshStrangler.UuidV8.W.le_iff] at c1
        obtain ⟨n2, rfl⟩ := (Elixir.AshStrangler.UuidV8.W.isint_iff _).mp a2
        rw [Elixir.AshStrangler.UuidV8.W.ge_iff] at b2
        rw [Elixir.AshStrangler.UuidV8.W.le_iff] at c2
        obtain ⟨n3, rfl⟩ := (Elixir.AshStrangler.UuidV8.W.isint_iff _).mp a3
        rw [Elixir.AshStrangler.UuidV8.W.ge_iff] at b3
        rw [Elixir.AshStrangler.UuidV8.W.le_iff] at c3
        simp only [«round_trip_16_32_16:ensures/3», Lynx.apply_eq]
        exact Elixir.AshStrangler.UuidV8.W.rt_ens depth (16, (n1 + 32768).toNat) [(32, (n2 + 2147483648).toNat), (16, (n3 + 32768).toNat)] (by simp [Elixir.AshStrangler.UuidV8.W.Fit] <;> omega) (by simp) _ _ rfl (by simp [Elixir.AshStrangler.UuidV8.W.pT] <;> omega)
        ⟩
      """
    )

    law(round_trip_16_16_16_16_16(p1, p2, p3, p4, p5),
      requires:
        is_integer(p1) and p1 >= -32_768 and p1 <= 32_767 and is_integer(p2) and p2 >= -32_768 and
          p2 <= 32_767 and is_integer(p3) and p3 >= -32_768 and p3 <= 32_767 and is_integer(p4) and
          p4 >= -32_768 and p4 <= 32_767 and is_integer(p5) and p5 >= -32_768 and p5 <= 32_767,
      ensures:
        UuidV8.decode(
          0,
          1,
          [16, 16, 16, 16, 16],
          UuidV8.encode(0, 1, [16, 16, 16, 16, 16], [p1, p2, p3, p4, p5])
        ) == {:ok, [p1, p2, p3, p4, p5]},
      proof: ~LEAN"""
      exact ⟨0, fun depth _ => by
        rw [«round_trip_16_16_16_16_16:requires/5»] at requires
        simp only [Elixir.AshStrangler.UuidV8.W.andAlso_iff, and_assoc] at requires
        obtain ⟨a1, b1, c1, a2, b2, c2, a3, b3, c3, a4, b4, c4, a5, b5, c5⟩ := requires
        obtain ⟨n1, rfl⟩ := (Elixir.AshStrangler.UuidV8.W.isint_iff _).mp a1
        rw [Elixir.AshStrangler.UuidV8.W.ge_iff] at b1
        rw [Elixir.AshStrangler.UuidV8.W.le_iff] at c1
        obtain ⟨n2, rfl⟩ := (Elixir.AshStrangler.UuidV8.W.isint_iff _).mp a2
        rw [Elixir.AshStrangler.UuidV8.W.ge_iff] at b2
        rw [Elixir.AshStrangler.UuidV8.W.le_iff] at c2
        obtain ⟨n3, rfl⟩ := (Elixir.AshStrangler.UuidV8.W.isint_iff _).mp a3
        rw [Elixir.AshStrangler.UuidV8.W.ge_iff] at b3
        rw [Elixir.AshStrangler.UuidV8.W.le_iff] at c3
        obtain ⟨n4, rfl⟩ := (Elixir.AshStrangler.UuidV8.W.isint_iff _).mp a4
        rw [Elixir.AshStrangler.UuidV8.W.ge_iff] at b4
        rw [Elixir.AshStrangler.UuidV8.W.le_iff] at c4
        obtain ⟨n5, rfl⟩ := (Elixir.AshStrangler.UuidV8.W.isint_iff _).mp a5
        rw [Elixir.AshStrangler.UuidV8.W.ge_iff] at b5
        rw [Elixir.AshStrangler.UuidV8.W.le_iff] at c5
        simp only [«round_trip_16_16_16_16_16:ensures/5», Lynx.apply_eq]
        exact Elixir.AshStrangler.UuidV8.W.rt_ens depth (16, (n1 + 32768).toNat) [(16, (n2 + 32768).toNat), (16, (n3 + 32768).toNat), (16, (n4 + 32768).toNat), (16, (n5 + 32768).toNat)] (by simp [Elixir.AshStrangler.UuidV8.W.Fit] <;> omega) (by simp) _ _ rfl (by simp [Elixir.AshStrangler.UuidV8.W.pT] <;> omega)
        ⟩
      """
    )
  end
end

# SPDX-FileCopyrightText: 2026 Luke Galea
#
# SPDX-License-Identifier: MIT

defmodule AshStrangler.Laws.DecodeBitsTest do
  @moduledoc """
  What is proven: the decoder over the packed 128 bits, for every signed 32-bit part. For
  every integer `part` in the signed 32-bit range, `decode_bits/4` of the 128-bit value
  carrying estate 0, kind tag 1, version 8, the RFC variant, the part in offset-binary split
  across the 20- and 12-bit fields, and a zero pad is `{:ok, [part]}`.

  This is a quantified law: `part` is a parameter with a range, not a literal. It covers the
  header match, the 20/12/62 payload split and the offset-binary unpack.

  The proof leans on lemmas in `postlude_decode_bits/DecodeBits.lean`: they state, for a
  general 128-bit integer, what `split_bits/1` extracts, so the law's own proof stays short.

  Not proven here, and therefore not claimed: the hex text layer (`round_trip_test.exs` covers it for
  this width), other widths, several parts, nil parts, a quantified estate or tag, and order preservation.

  Independent checking: Lean's kernel, lean4lean, nanoda and Lean's paranoid checker accept
  this group. `con-leche` and `con-ron` report `fuel exhausted` on
  `decode_bits_split_gen`, which Lynx documents as a bound on those checkers, not a
  rejection, so `lake check --paranoid` exits non-zero on this group while the others pass.

  What is only measured: the SQL printer and the string round trip, in `uuid_v8_test.exs`,
  against a real Postgres.
  """

  use ExUnit.Case, async: false
  use Lynx.Case

  @tag timeout: :infinity

  alias AshStrangler.UuidV8

  laws "decode bits",
    options: [maxHeartbeats: 8_000_000, maxRecDepth: 200_000] do
    cutoff_impls(Enumerable, except: [List])
    cutoff(&Elixir.Kernel.inspect/1)
    cutoff(&Elixir.Kernel.inspect/2)
    cutoff(&Elixir.Kernel.struct!/2)
    cutoff(Elixir.String.Chars)
    cutoff(Elixir.Inspect)
    cutoff(&Elixir.ArgumentError.exception/1)
    cutoff(&Elixir.Range.size/1)

    postlude("postlude_decode_bits")

    law(decode_bits_32(part),
      requires: is_integer(part) and part >= -2_147_483_648 and part <= 2_147_483_647,
      ensures:
        UuidV8.decode_bits(
          0,
          1,
          [32],
          <<0::16, 1::12, Bitwise.bsr(part + 2_147_483_648, 12)::20, 8::4,
            Bitwise.band(part + 2_147_483_648, 4095)::12, 2::2, 0::62>>
        ) == {:ok, [part]},
      proof: ~LEAN"""
      exact ⟨0, fun depth _ => by
        cases part with
        | integer n =>
          rw [«decode_bits_32:requires/1»] at requires
          simp only [Lynx.Except.andAlso, Erlang.erlang.«is_integer/1».eq_1, Erlang.erlang.«>=/2_integers», Erlang.erlang.«=</2_integers», ↓reduceIte, ↓decide] at requires
          have hbnd : -2147483648 ≤ n ∧ n ≤ 2147483647 := by
            by_cases h1 : -2147483648 ≤ n
            · by_cases h2 : n ≤ 2147483647
              · exact ⟨h1, h2⟩
              · rw [if_pos h1, if_neg h2] at requires
                split at requires <;> simp at requires
            · rw [if_neg h1] at requires
              split at requires <;> simp at requires
          simp only [«decode_bits_32:ensures/1», Lynx.apply_eq, Except.bind, ↓Lynx.Except.bindReturned, pure_bind, reduceCtorEq, ↓reduceIte, Erlang.erlang.«+/2_integers», Erlang.erlang.«bsr/2», Erlang.erlang.«band/2», AshStrangler.UuidV8.«decode_bits/4», AshStrangler.UuidV8.«check_header!/3», AshStrangler.UuidV8.«valid_widths?/1», AshStrangler.UuidV8.«sum_widths/1»]
          obtain ⟨m, hm, hmlt⟩ : ∃ m : Nat, n + 2147483648 = (m : Int) ∧ m < 4294967296 := ⟨(n + 2147483648).toNat, by omega, by omega⟩
          have hs1 : Lynx.Term.Bitstring.integerSegment (Lynx.Term.integer 0) (Lynx.Term.integer 16) 1 false = Except.ok (Lynx.Term.Bitstring.ofBits (Lynx.Term.Bitstring.integerBits 0 16 false)) := Lynx.Term.Bitstring.integerSegment_bits 0 16
          have hs2 : Lynx.Term.Bitstring.integerSegment (Lynx.Term.integer 1) (Lynx.Term.integer 12) 1 false = Except.ok (Lynx.Term.Bitstring.ofBits (Lynx.Term.Bitstring.integerBits 1 12 false)) := Lynx.Term.Bitstring.integerSegment_bits 1 12
          have hs4 : Lynx.Term.Bitstring.integerSegment (Lynx.Term.integer 8) (Lynx.Term.integer 4) 1 false = Except.ok (Lynx.Term.Bitstring.ofBits (Lynx.Term.Bitstring.integerBits 8 4 false)) := Lynx.Term.Bitstring.integerSegment_bits 8 4
          have hs6 : Lynx.Term.Bitstring.integerSegment (Lynx.Term.integer 2) (Lynx.Term.integer 2) 1 false = Except.ok (Lynx.Term.Bitstring.ofBits (Lynx.Term.Bitstring.integerBits 2 2 false)) := Lynx.Term.Bitstring.integerSegment_bits 2 2
          have hs7 : Lynx.Term.Bitstring.integerSegment (Lynx.Term.integer 0) (Lynx.Term.integer 62) 1 false = Except.ok (Lynx.Term.Bitstring.ofBits (Lynx.Term.Bitstring.integerBits 0 62 false)) := Lynx.Term.Bitstring.integerSegment_bits 0 62
          have hs3 : Lynx.Term.Bitstring.integerSegment (Lynx.Term.integer ((m : Int) >>> 12)) (Lynx.Term.integer 20) 1 false = Except.ok (Lynx.Term.Bitstring.ofBits (Lynx.Term.Bitstring.integerBits ((m : Int) >>> 12) 20 false)) := Lynx.Term.Bitstring.integerSegment_bits _ 20
          have hs5 : Lynx.Term.Bitstring.integerSegment (Lynx.Term.integer ((m &&& 4095 : Nat) : Int)) (Lynx.Term.integer 12) 1 false = Except.ok (Lynx.Term.Bitstring.ofBits (Lynx.Term.Bitstring.integerBits ((m &&& 4095 : Nat) : Int) 12 false)) := Lynx.Term.Bitstring.integerSegment_bits _ 12
          rw [hm]
          simp only [Int.ofNat_eq_coe]
          simp only [Except.bind, ↓Lynx.Except.bindReturned, Lynx.Except.pure_eq_ok, pure_bind, reduceCtorEq, hs1, hs2, hs3, hs4, hs5, hs6, hs7, Lynx.Term.Bitstring.append_bits]
          have hA : ((m : Int) >>> 12) = ((m / 4096 : Nat) : Int) := by
            rw [← Int.natCast_shiftRight, Nat.shiftRight_eq_div_pow]
          have hB : m &&& 4095 = m % 4096 := by
            have := Nat.and_two_pow_sub_one_eq_mod m 12
            simpa using this
          rw [hA, hB, Elixir.AshStrangler.UuidV8.decode_bits_hL (m / 4096) (m % 4096) (by omega) (by omega)]
          obtain ⟨bytesN, validN, hobN⟩ := Elixir.AshStrangler.UuidV8.decode_bits_hob (2 ^ 100 + m / 4096 * 2 ^ 80 + 8 * 2 ^ 76 + m % 4096 * 2 ^ 64 + 2 * 2 ^ 62)
          rw [hobN]
          simp only [Except.bind, ↓Lynx.Except.bindReturned, Lynx.Except.pure_eq_ok, pure_bind, reduceCtorEq]
          rw [← hobN]
          have hsplit := Elixir.AshStrangler.UuidV8.decode_bits_split m hmlt
          generalize hNdef : (2 ^ 100 + m / 4096 * 2 ^ 80 + 8 * 2 ^ 76 + m % 4096 * 2 ^ 64 + 2 * 2 ^ 62 : Nat) = N at hsplit ⊢
          have hend : Lynx.Term.Bitstring.matchEnd (Lynx.Term.Bitstring.ofBits []) = true := by simp [Lynx.Term.Bitstring.matchEnd_bits]
          simp (config := {decide := true}) [hsplit, Lynx.Except.andAlso, Lynx.Except.orElse, Lynx.Except.guard, Lynx.Term.isMember, Erlang.erlang.«is_integer/1», Erlang.erlang.«>=/2», Erlang.erlang.«=</2», Erlang.erlang.«==/2», Erlang.erlang.«not/1», Erlang.erlang.«>/2», AshStrangler.UuidV8.«unpack/2»]
          have hpay' := Elixir.AshStrangler.UuidV8.decode_bits_payload m hmlt
          have hpre := Elixir.AshStrangler.UuidV8.decode_bits_prefix m hmlt
          rw [hpay']
          simp only [hpre, Except.bind, ↓Lynx.Except.bindReturned, Lynx.Except.pure_eq_ok, pure_bind, reduceCtorEq, ↓reduceIte, Erlang.program.«Elixir.AshStrangler.UuidV8:-unpack/2-fun-0-/2».pure, Elixir.Enum.«map_reduce/3», Elixir.Enum.«-map_reduce/3-fun-0-/3», Elixir.Enum.«-map_reduce/3-anonymous-2-/3», Elixir.Enum.«-map_reduce/3-anonymous-3-/4», Elixir.Enum.«-map_reduce/3-anonymous-4-/3», Elixir.Enum.«-map_reduce/3-lists^foldl/2-/3», Elixir.Enum.«-map_reduce/3-lists^mapfoldl/2-/3», AshStrangler.UuidV8.«-unpack/2-fun-0-/2», AshStrangler.UuidV8.«unpack/2», Lynx.Term.Bitstring.integerBits_length, List.take_length, List.length_map, List.length_range, Lynx.Term.Bitstring.decodeInteger_integerBits (w := 32), Erlang.erlang.«bsl/2», Erlang.erlang.«is_list/1».eq_2, Lynx.Term.Bitstring.extract_some, Lynx.Term.Bitstring.matchTail_bits, Lynx.Term.Bitstring.matchEnd_bits, Lynx.Except.tryWith_ok, Lynx.Except.tryWith_error, Erlang.erlang.«is_function/2», Erlang.erlang.«bit_size/1», Erlang.erlang.«-/2_integers», Int.reduceAdd, Int.reduceSub, Int.reduceMul, Nat.reduceSub, Nat.reduceAdd, ↓decide]
          simp [Erlang.erlang.«=:=/2», Erlang.erlang.«and/2», Lynx.Except.guard, Lynx.Except.tryWith_ok, Lynx.Except.tryWith_error]
          have hpost := Lynx.Term.Bitstring.matchInteger_big 0 62 0
          simp [Lynx.Term.Bitstring.ofBits] at hpost
          have hX : (m : Int) - ((1 : Int) <<< (31 : Nat)) = n := by
            rw [show ((1 : Int) <<< (31 : Nat)) = 2147483648 from by decide]; omega
          have hf : (((6 : Fin 8) : Nat)) = 6 := rfl
          have hz0 : Lynx.Term.Bitstring.integerBits 0 0 false = [] := List.eq_nil_of_length_eq_zero (by simp)
          have hend2 : Lynx.Term.Bitstring.matchEnd (Lynx.Term.bitstring (Lynx.Term.Bitstring.pack []) 0 (Lynx.Term.Bitstring.pack_valid [])) = true := by exact hend
          simp (config := {decide := true}) [hpost, hX, hf, hz0, hend2, Int.natCast_add, Lynx.Term.Bitstring.ofBits, Lynx.Term.Bitstring.pack_bitSize, Lynx.Term.Bitstring.pack_size, Lynx.Term.Bitstring.bitSize, Nat.mod_one, Erlang.erlang.«bit_size/1»]
        | _ => simp [«decode_bits_32:requires/1», Erlang.erlang.«is_integer/1», Lynx.Except.andAlso, Lynx.Except.pure_eq_ok, reduceCtorEq, ↓reduceIte, ↓decide] at requires
        ⟩
      """
    )
  end
end

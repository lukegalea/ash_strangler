# SPDX-FileCopyrightText: 2026 Luke Galea
#
# SPDX-License-Identifier: MIT

defmodule AshStrangler.Laws.RoundTripTest do
  @moduledoc """
  What is proven: the whole text round trip, for every signed 32-bit part. For every integer
  `part` in the signed 32-bit range, `decode/4` of `encode/4` of `[part]` with estate 0, kind
  tag 1 and widths `[32]` is `{:ok, [part]}`. The law runs the real code from the part to the
  hyphenated lower-case hex string and back: the packing, the header, `Base.encode16/2`
  over the 4, 2, 2, 2 and 6 byte slices, the hex parser, and the decoder proved in
  `decode_bits_test.exs`.

  This is a quantified law: `part` is a parameter with a range, not a literal.

  The proof leans on two postludes. `postlude_decode_bits/DecodeBits.lean` is the decoder half
  (the 128-bit integer, the field split, the offset-binary unpack). `postlude_round_trip/RoundTrip.lean`
  is the text half: the 256-entry hex table checked for every byte, `encode16lower/2` on 4, 2 and 6
  byte inputs, `format/1` over sixteen symbolic bytes, `hex_bytes/3` as a fold over those bytes
  that returns the integer they came from, and `encode/4` building the same 128-bit integer
  the decoder starts from.

  Other widths and several parts are in `round_trip_widths_test.exs`. Not proven, and therefore
  not claimed: round-trip with nil parts (nil-output propagation is covered in nil_parts_test.exs), a quantified estate or tag at other widths (`round_trip_header_test.exs` proves one at `[32]`), upper-case hex on input, and order
  preservation beyond the one instance in `round_trip_widths_test.exs` (`order_32`).

  What is only measured: the SQL printer, and the string round trip over generated inputs of
  every width, in `uuid_v8_test.exs`, against a real Postgres.
  """

  use ExUnit.Case, async: false
  use Lynx.Case

  @tag timeout: :infinity

  alias AshStrangler.UuidV8

  laws "round trip",
    options: [maxHeartbeats: 8_000_000, maxRecDepth: 200_000] do
    cutoff_impls(Enumerable, except: [List])
    cutoff(&Elixir.Kernel.inspect/1)
    cutoff(&Elixir.Kernel.inspect/2)
    cutoff(&Elixir.Kernel.struct!/2)
    cutoff(Elixir.String.Chars)
    cutoff(Elixir.Inspect)
    cutoff(&Elixir.ArgumentError.exception/1)
    cutoff(&Elixir.Range.size/1)

    postlude(["postlude_decode_bits", "postlude_round_trip"])

    law(round_trip_32(part),
      requires: is_integer(part) and part >= -2_147_483_648 and part <= 2_147_483_647,
      ensures: UuidV8.decode(0, 1, [32], UuidV8.encode(0, 1, [32], [part])) == {:ok, [part]},
      proof: ~LEAN"""
      exact ⟨0, fun depth _ => by
        cases part with
        | integer n =>
          rw [«round_trip_32:requires/1»] at requires
          simp only [Lynx.Except.andAlso, Erlang.erlang.«is_integer/1».eq_1, Erlang.erlang.«>=/2_integers», Erlang.erlang.«=</2_integers», ↓reduceIte, ↓decide] at requires
          have hbnd : -2147483648 ≤ n ∧ n ≤ 2147483647 := by
            by_cases h1 : -2147483648 ≤ n
            · by_cases h2 : n ≤ 2147483647
              · exact ⟨h1, h2⟩
              · rw [if_pos h1, if_neg h2] at requires
                split at requires <;> simp at requires
            · rw [if_neg h1] at requires
              split at requires <;> simp at requires
          obtain ⟨m, hm, hmlt⟩ : ∃ m : Nat, n + 2147483648 = (m : Int) ∧ m < 4294967296 := ⟨(n + 2147483648).toNat, by omega, by omega⟩
          have hX : n = (m : Int) - 2147483648 := by omega
          subst hX
          simp only [«round_trip_32:ensures/1», Lynx.apply_eq]
          obtain ⟨N, hNdef⟩ : ∃ N : Nat, N = 2 ^ 100 + m / 4096 * 2 ^ 80 + 8 * 2 ^ 76 + m % 4096 * 2 ^ 64 + 2 * 2 ^ 62 := ⟨_, rfl⟩
          rw [Elixir.AshStrangler.UuidV8.RT.round_trip_core' _ depth m N hmlt hNdef]
          simp only [AshStrangler.UuidV8.«decode_bits/4», AshStrangler.UuidV8.«check_header!/3», AshStrangler.UuidV8.«valid_widths?/1», AshStrangler.UuidV8.«sum_widths/1», Except.bind, ↓Lynx.Except.bindReturned, pure_bind, reduceCtorEq, ↓reduceIte]
          obtain ⟨bytesN, validN, hobN⟩ := Elixir.AshStrangler.UuidV8.decode_bits_hob N
          rw [hobN]
          simp only [Except.bind, ↓Lynx.Except.bindReturned, Lynx.Except.pure_eq_ok, pure_bind, reduceCtorEq]
          rw [← hobN]
          have hsplit := Elixir.AshStrangler.UuidV8.decode_bits_split m hmlt
          rw [← hNdef] at hsplit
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
        | _ => simp [«round_trip_32:requires/1», Erlang.erlang.«is_integer/1», Lynx.Except.andAlso, Lynx.Except.pure_eq_ok, reduceCtorEq, ↓reduceIte, ↓decide] at requires
        ⟩
      """
    )
  end
end

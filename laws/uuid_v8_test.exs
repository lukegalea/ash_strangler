defmodule AshStrangler.Laws.UuidV8Test do
  @moduledoc """
  What is proven: the unpacker inverts offset-binary packing for every signed 32-bit
  integer. For every integer `part` in the signed 32-bit range, `unpack/2` of
  `<<(part + 2^31)::32>>` is `{:ok, [part]}` — the offset-binary packing loses nothing
  and moves nothing.

  This is a quantified law: `part` is a parameter with a range, not a literal.

  Not yet claimed: the full `encode/4` -> `decode/4` round trip. Its dispatch resolves
  through Lynx's generated per-entry table lemmas, and the walk reaches the hex
  encoding, but the Base16 tables still need shallow haves against this pin's
  translation. Also not claimed: several parts, nil parts, 16- and 64-bit widths, and
  that within one kind the UUIDs sort exactly as the legacy keys do.

  What is only measured: the SQL printer agrees with these functions over generated
  inputs in `uuid_v8_test.exs`, against a real Postgres; nothing here says so.
  """

  use ExUnit.Case, async: false
  use Lynx.Case

  @tag timeout: :infinity

  alias AshStrangler.UuidV8

  laws "uuid v8 part round trip",
    options: [maxHeartbeats: 4_000_000, maxRecDepth: 40_000] do
    cutoff_impls(Enumerable, except: [List])
    cutoff(&Elixir.Kernel.inspect/1)
    cutoff(&Elixir.Kernel.inspect/2)
    cutoff(&Elixir.Kernel.struct!/2)
    cutoff(Elixir.String.Chars)
    cutoff(Elixir.Inspect)
    cutoff(&Elixir.ArgumentError.exception/1)
    cutoff(&Elixir.Range.size/1)

    law(unpack_offset_32(part),
      requires: is_integer(part) and part >= -2_147_483_648 and part <= 2_147_483_647,
      ensures: UuidV8.unpack(<<part + 2_147_483_648::32>>, [32]) == {:ok, [part]},
      proof: ~LEAN"""
      exact ⟨0, fun depth _ => by
        cases part with
        | integer n =>
          rw [«unpack_offset_32:requires/1»] at requires
          simp only [Lynx.Except.andAlso, Erlang.erlang.«is_integer/1».eq_1, Erlang.erlang.«>=/2_integers», Erlang.erlang.«=</2_integers», ↓reduceIte, ↓decide] at requires
          have hbnd : -2147483648 ≤ n ∧ n ≤ 2147483647 := by
            by_cases h1 : -2147483648 ≤ n
            · by_cases h2 : n ≤ 2147483647
              · exact ⟨h1, h2⟩
              · rw [if_pos h1, if_neg h2] at requires
                split at requires <;> simp at requires
            · rw [if_neg h1] at requires
              split at requires <;> simp at requires
          simp only [«unpack_offset_32:ensures/1», Lynx.apply_eq, Except.bind, ↓Lynx.Except.bindReturned, pure_bind, reduceCtorEq, ↓reduceIte, Erlang.erlang.«+/2_integers»]
          rw [show Lynx.Term.integer 32 = Lynx.Term.integer ((32 : Nat)) from rfl]
          simp only [Lynx.Term.Bitstring.integerSegment_bits]
          simp only [Except.bind, ↓Lynx.Except.bindReturned, Lynx.Except.pure_eq_ok, pure_bind, reduceCtorEq, ↓reduceIte, Erlang.program.«Elixir.AshStrangler.UuidV8:-unpack/2-fun-0-/2».pure, Elixir.Enum.«map_reduce/3», Elixir.Enum.«-map_reduce/3-fun-0-/3», Elixir.Enum.«-map_reduce/3-anonymous-2-/3», Elixir.Enum.«-map_reduce/3-anonymous-3-/4», Elixir.Enum.«-map_reduce/3-anonymous-4-/3», Elixir.Enum.«-map_reduce/3-lists^foldl/2-/3», Elixir.Enum.«-map_reduce/3-lists^mapfoldl/2-/3», AshStrangler.UuidV8.«-unpack/2-fun-0-/2», AshStrangler.UuidV8.«unpack/2», Lynx.Term.Bitstring.integerBits_length, List.take_length, List.length_map, List.length_range, Lynx.Term.Bitstring.decodeInteger_integerBits (w := 32), Erlang.erlang.«bsl/2», Erlang.erlang.«is_list/1».eq_2, Lynx.Term.Bitstring.extract_some, Lynx.Term.Bitstring.matchTail_bits, Erlang.erlang.«-/2_integers», Int.reduceAdd, Int.reduceSub, Int.reduceMul, Nat.reduceSub, Nat.reduceAdd, ↓decide]
          rw [Lynx.Term.Bitstring.matchInteger_take (bits := Lynx.Term.Bitstring.integerBits (n + 2147483648) 32 false) (width := 32) (by simp)]
          first | simp | skip
          first | simp only [Lynx.Term.Bitstring.decodeInteger_integerBits (w := 32)] | skip
          first | simp only [Except.bind, ↓Lynx.Except.bindReturned, Lynx.Except.pure_eq_ok, pure_bind, reduceCtorEq, ↓reduceIte, Erlang.program.«Elixir.AshStrangler.UuidV8:-unpack/2-fun-0-/2».pure, Elixir.Enum.«map_reduce/3», Elixir.Enum.«-map_reduce/3-fun-0-/3», Elixir.Enum.«-map_reduce/3-anonymous-2-/3», Elixir.Enum.«-map_reduce/3-anonymous-3-/4», Elixir.Enum.«-map_reduce/3-anonymous-4-/3», Elixir.Enum.«-map_reduce/3-lists^foldl/2-/3», Elixir.Enum.«-map_reduce/3-lists^mapfoldl/2-/3», AshStrangler.UuidV8.«-unpack/2-fun-0-/2», AshStrangler.UuidV8.«unpack/2», Lynx.Term.Bitstring.integerBits_length, List.take_length, List.length_map, List.length_range, Lynx.Term.Bitstring.decodeInteger_integerBits (w := 32), Erlang.erlang.«bsl/2», Erlang.erlang.«is_list/1».eq_2, Lynx.Term.Bitstring.extract_some, Lynx.Term.Bitstring.matchTail_bits, Erlang.erlang.«-/2_integers», Int.reduceAdd, Int.reduceSub, Int.reduceMul, Nat.reduceSub, Nat.reduceAdd, ↓decide] | skip
          first | simp only [Lynx.Term.equal_iff, Lynx.Term.equal_eq_decide, ↓decide, reduceCtorEq, Bool.and_eq_true, decide_eq_true_eq] | skip
          omega
        | _ => simp [«unpack_offset_32:requires/1», Erlang.erlang.«is_integer/1», Lynx.Except.andAlso, Lynx.Except.pure_eq_ok, reduceCtorEq, ↓reduceIte, ↓decide] at requires
        ⟩
      """
    )
  end
end

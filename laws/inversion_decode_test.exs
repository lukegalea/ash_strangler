# SPDX-FileCopyrightText: 2026 Luke Galea
#
# SPDX-License-Identifier: MIT

defmodule AshStrangler.Laws.InversionDecodeTest do
  @moduledoc """
  What is proven: `AshStrangler.Inversion.arms_of/3`, the pure half of `arms/2`, over plans
  given as data.

  - A branch whose facts do not decode the tenant id contributes nothing: the arm list is
    exactly the owned arm.
  - A branch whose facts DO decode contributes its arm with the decoded parts, before the
    owned arm, and branches that do not decode (a branch with no facts, a branch whose
    facts name another kind) contribute nothing between them. The instance is a real
    32-bit part: the id `00000018-0000-8007-8000-000000000000` under facts `{0, 1, [32]}`
    decodes to the part `7`, through the whole path - the hex decoder, the 128-bit
    construction, the header match and the offset-binary unpacker.

  Concrete instances: a branch's facts are a `Lynx.Term` triple, so only a literal tenant
  id can be tried under them.

  What is only measured: nothing in this group.

  Not proven, and therefore not claimed: the quantified statement (every part of every
  width), and the parts re-pack claim (`decode/4` of `encode/4` of the same parts), which
  needs the encoder's `Base.encode16` path.
  """

  use ExUnit.Case, async: false
  use Lynx.Case

  @moduletag timeout: 300_000

  alias AshStrangler.Inversion

  laws "inversion decode", options: [maxRecDepth: 200_000, maxHeartbeats: 4_000_000] do
    cutoff_impls(Enumerable, except: [List])

    cutoff(&Elixir.Kernel.inspect/1)
    cutoff(&Elixir.Kernel.inspect/2)
    cutoff(Elixir.String.Chars)
    cutoff(Elixir.ArgumentError)
    cutoff(Elixir.Range)

    postlude("postlude_hob")

    law(decode_error_drops_branch,
      requires: true,
      ensures:
        Inversion.arms_of(:native, [{:north, {0, 1, [32]}}], "x") == [{:native, :original}],
      proof: ~LEAN"""
      refine ⟨0, fun depth hdepth => ?_⟩
      simp [«decode_error_drops_branch:ensures/0», AshStrangler.Inversion.«arms_of/3», AshStrangler.Inversion.«arms_of_rest/2», AshStrangler.UuidV8.«decode/4», AshStrangler.UuidV8.«check_header!/3», AshStrangler.UuidV8.«valid_widths?/1», AshStrangler.UuidV8.«sum_widths/1», Erlang.erlang.«not/1», Erlang.binary.«bin_to_list/1», Erlang.erlang.«binary_to_list/1», Lynx.Conversions.charList, Lynx.Term.Bitstring.integerSegment, Lynx.Term.Bitstring.pack, Lynx.Term.Bitstring.pack_size, Lynx.Term.Bitstring.pack_bitSize, Lynx.Term.Bitstring.pack_valid, Lynx.Term.Bitstring.ofBits_bitSize, Lynx.Term.Bitstring.bitSize, Lynx.Term.Bitstring.integerBits, Lynx.Conversions.iodataBytes, Erlang.lists.«reverse/2», Lynx.Term.Bitstring.extract, Lynx.Term.Bitstring.matchTail, Lynx.Term.Bitstring.toBits, Lynx.Term.Bitstring.decodeInteger, Lynx.Term.Bitstring.ofBits, Lynx.Term.Bitstring.pack_toBits, Erlang.erlang.«iolist_to_binary/1», Erlang.lists.«reverse/1», Lynx.Term.Bitstring.matchInteger, Lynx.Term.Bitstring.matchEnd, AshStrangler.UuidV8.«decode_bits/4», AshStrangler.UuidV8.«split_bits/1», AshStrangler.UuidV8.«bytes/1», AshStrangler.UuidV8.«hex_bytes/3», AshStrangler.UuidV8.«hex_digit/1», Erlang.erlang.«==/2», Erlang.erlang.«++/2», Elixir.Enum.«map_reduce/3», Elixir.Enum.«-map_reduce/3-fun-0-/3», Elixir.Enum.«-map_reduce/3-anonymous-2-/3», Elixir.Enum.«-map_reduce/3-anonymous-3-/4», Elixir.Enum.«-map_reduce/3-anonymous-4-/3», Elixir.Enum.«-map_reduce/3-lists^foldl/2-/3», Elixir.Enum.«-map_reduce/3-lists^mapfoldl/2-/3», AshStrangler.UuidV8.«-unpack/2-fun-0-/2», AshStrangler.UuidV8.«unpack/2», Elixir.AshStrangler.UuidV8.«-hex_bytes/3-fun-0-/1», Lynx.Except.bindReturned, Lynx.Except.pure_eq_ok, pure_bind, reduceCtorEq]
      """
    )

    law(branch_order_kept,
      requires: true,
      ensures:
        Inversion.arms_of(
          :native,
          [{:north, {0, 1, [32]}}, {:gap, nil}, {:south, {0, 2, [32]}}],
          "00000018-0000-8007-8000-000000000000"
        ) ==
          [{:north, [7]}, {:native, :original}],
      proof: ~LEAN"""
      refine ⟨0, fun depth hdepth => ?_⟩
      simp [«branch_order_kept:ensures/0», lynx_literal_k532ogjt, AshStrangler.Inversion.«arms_of/3», AshStrangler.Inversion.«arms_of_rest/2», AshStrangler.UuidV8.«decode/4», AshStrangler.UuidV8.«check_header!/3», AshStrangler.UuidV8.«valid_widths?/1», AshStrangler.UuidV8.«sum_widths/1», Erlang.erlang.«not/1», Erlang.binary.«bin_to_list/1», Erlang.erlang.«binary_to_list/1», Lynx.Conversions.charList, AshStrangler.UuidV8.«hex_bytes/3», AshStrangler.UuidV8.«hex_digit/1», AshStrangler.UuidV8.«bytes/1», AshStrangler.UuidV8.«decode_bits/4», AshStrangler.UuidV8.«split_bits/1», AshStrangler.UuidV8.«unpack/2», Lynx.Term.Bitstring.integerSegment, Lynx.Term.Bitstring.integerSegment_bits, Lynx.Term.Bitstring.matchTail, Lynx.Term.Bitstring.matchEnd, Lynx.Term.Bitstring.extract, Lynx.Term.Bitstring.decodeInteger, Erlang.erlang.«==/2», Erlang.erlang.«++/2», Elixir.Enum.«map_reduce/3», Elixir.Enum.«-map_reduce/3-fun-0-/3», Elixir.Enum.«-map_reduce/3-anonymous-2-/3», Elixir.Enum.«-map_reduce/3-anonymous-3-/4», Elixir.Enum.«-map_reduce/3-anonymous-4-/3», Elixir.Enum.«-map_reduce/3-lists^foldl/2-/3», Elixir.Enum.«-map_reduce/3-lists^mapfoldl/2-/3», AshStrangler.UuidV8.«-unpack/2-fun-0-/2»]
      obtain ⟨bytesN, validN, hobN⟩ := Elixir.AshStrangler.UuidV8.decode_bits_hob 1901476504943604490112463798272
      have hobN' : Lynx.Term.Bitstring.ofBits (Lynx.Term.Bitstring.integerBits (1901476504943604490112463798272 : Int) 128 false) = Lynx.Term.bitstring bytesN 0 validN := hobN
      rw [hobN']
      simp only [Except.bind, ↓Lynx.Except.bindReturned, Lynx.Except.pure_eq_ok, pure_bind, reduceCtorEq]
      rw [← hobN']
      rw [show Lynx.Term.Bitstring.matchInteger (Lynx.Term.Bitstring.ofBits (Lynx.Term.Bitstring.integerBits (1901476504943604490112463798272 : Int) 128 false)) (Lynx.Term.integer (16 : Int)) 1 false false = some (_, _) from Lynx.Term.Bitstring.matchInteger_big (1901476504943604490112463798272 : Nat) 16 112]
      dsimp only
      rw [show Lynx.Term.Bitstring.matchInteger (Lynx.Term.Bitstring.ofBits (Lynx.Term.Bitstring.integerBits ((1901476504943604490112463798272 : Nat) : Int) 112 false)) (Lynx.Term.integer (12 : Int)) 1 false false = some (_, _) from Lynx.Term.Bitstring.matchInteger_big (1901476504943604490112463798272 : Nat) 12 100]
      dsimp only
      rw [show Lynx.Term.Bitstring.matchInteger (Lynx.Term.Bitstring.ofBits (Lynx.Term.Bitstring.integerBits ((1901476504943604490112463798272 : Nat) : Int) 100 false)) (Lynx.Term.integer (20 : Int)) 1 false false = some (_, _) from Lynx.Term.Bitstring.matchInteger_big (1901476504943604490112463798272 : Nat) 20 80]
      dsimp only
      rw [show Lynx.Term.Bitstring.matchInteger (Lynx.Term.Bitstring.ofBits (Lynx.Term.Bitstring.integerBits ((1901476504943604490112463798272 : Nat) : Int) 80 false)) (Lynx.Term.integer (4 : Int)) 1 false false = some (_, _) from Lynx.Term.Bitstring.matchInteger_big (1901476504943604490112463798272 : Nat) 4 76]
      dsimp only
      rw [show Lynx.Term.Bitstring.matchInteger (Lynx.Term.Bitstring.ofBits (Lynx.Term.Bitstring.integerBits ((1901476504943604490112463798272 : Nat) : Int) 76 false)) (Lynx.Term.integer (12 : Int)) 1 false false = some (_, _) from Lynx.Term.Bitstring.matchInteger_big (1901476504943604490112463798272 : Nat) 12 64]
      dsimp only
      rw [show Lynx.Term.Bitstring.matchInteger (Lynx.Term.Bitstring.ofBits (Lynx.Term.Bitstring.integerBits ((1901476504943604490112463798272 : Nat) : Int) 64 false)) (Lynx.Term.integer (2 : Int)) 1 false false = some (_, _) from Lynx.Term.Bitstring.matchInteger_big (1901476504943604490112463798272 : Nat) 2 62]
      dsimp only
      rw [show Lynx.Term.Bitstring.matchInteger (Lynx.Term.Bitstring.ofBits (Lynx.Term.Bitstring.integerBits ((1901476504943604490112463798272 : Nat) : Int) 62 false)) (Lynx.Term.integer (62 : Int)) 1 false false = some (_, _) from Lynx.Term.Bitstring.matchInteger_big (1901476504943604490112463798272 : Nat) 62 0]
      dsimp only
      have hz : Lynx.Term.Bitstring.integerBits ((1901476504943604490112463798272 : Nat) : Int) 0 false = [] := rfl
      simp only [hz]
      have hlen : ((Lynx.Term.Bitstring.integerBits (524288 : Int) 20 false) ++ (Lynx.Term.Bitstring.integerBits (7 : Int) 12 false)).length = 32 := by simp
      have hv : Lynx.Term.Bitstring.decodeInteger ((Lynx.Term.Bitstring.integerBits (524288 : Int) 20 false) ++ (Lynx.Term.Bitstring.integerBits (7 : Int) 12 false)) false = 2147483655 := by decide +kernel
      have hpay : Lynx.Term.Bitstring.matchInteger (Lynx.Term.Bitstring.ofBits ((Lynx.Term.Bitstring.integerBits (524288 : Int) 20 false) ++ ((Lynx.Term.Bitstring.integerBits (7 : Int) 12 false) ++ (Lynx.Term.Bitstring.integerBits (0 : Int) 62 false)))) (Lynx.Term.integer 32) 1 false false = some (Lynx.Term.integer 2147483655, Lynx.Term.Bitstring.ofBits (Lynx.Term.Bitstring.integerBits (0 : Int) 62 false)) := by
        rw [← List.append_assoc]
        have h := Lynx.Term.Bitstring.matchInteger_prefix ((Lynx.Term.Bitstring.integerBits (524288 : Int) 20 false) ++ (Lynx.Term.Bitstring.integerBits (7 : Int) 12 false)) (Lynx.Term.Bitstring.integerBits (0 : Int) 62 false)
        rw [hlen, hv] at h
        exact h
      simp [hpay, «branch_order_kept:ensures/0», lynx_literal_k532ogjt, AshStrangler.Inversion.«arms_of/3», AshStrangler.Inversion.«arms_of_rest/2», AshStrangler.UuidV8.«decode/4», AshStrangler.UuidV8.«check_header!/3», AshStrangler.UuidV8.«valid_widths?/1», AshStrangler.UuidV8.«sum_widths/1», Erlang.erlang.«not/1», Erlang.binary.«bin_to_list/1», Erlang.erlang.«binary_to_list/1», Lynx.Conversions.charList, AshStrangler.UuidV8.«hex_bytes/3», AshStrangler.UuidV8.«hex_digit/1», AshStrangler.UuidV8.«bytes/1», AshStrangler.UuidV8.«decode_bits/4», AshStrangler.UuidV8.«split_bits/1», AshStrangler.UuidV8.«unpack/2», Lynx.Term.Bitstring.integerSegment, Lynx.Term.Bitstring.integerSegment_bits, Lynx.Term.Bitstring.append_bits, Lynx.Term.Bitstring.matchInteger_prefix, Lynx.Term.Bitstring.ofBits_bitSize, Lynx.Term.Bitstring.integerBits_length, Lynx.Except.bindReturned, Lynx.Except.pure_eq_ok, pure_bind, reduceCtorEq, Except.bind, Lynx.Term.Bitstring.matchTail, Lynx.Term.Bitstring.matchEnd, Lynx.Term.Bitstring.extract, Lynx.Term.Bitstring.decodeInteger, Erlang.erlang.«==/2», Erlang.erlang.«++/2», Elixir.Enum.«map_reduce/3», Elixir.Enum.«-map_reduce/3-fun-0-/3», Elixir.Enum.«-map_reduce/3-anonymous-2-/3», Elixir.Enum.«-map_reduce/3-anonymous-3-/4», Elixir.Enum.«-map_reduce/3-anonymous-4-/3», Elixir.Enum.«-map_reduce/3-lists^foldl/2-/3», Elixir.Enum.«-map_reduce/3-lists^mapfoldl/2-/3», AshStrangler.UuidV8.«-unpack/2-fun-0-/2»]
      have hf : (((6 : Fin 8) : Nat)) = 6 := rfl
      have h7 : ((2147483655 : Int) - (1 <<< 31)) = 7 := by decide
      have hpay2 := Lynx.Term.Bitstring.matchInteger_big 0 62 0
      simp [Lynx.Term.Bitstring.ofBits] at hpay2
      simp [Lynx.Term.Bitstring.ofBits] at hpay
      simp (config := {decide := true}) [hpay, hpay2, hf, h7, Erlang.erlang.«++/2», Int.natCast_add, Erlang.erlang.«bit_size/1», Erlang.erlang.«bsl/2», Erlang.erlang.«-/2», Erlang.erlang.«is_function/2», Erlang.erlang.«and/2», Erlang.erlang.«=:=/2», Nat.mod_one, Int.emod_one, Lynx.Term.Bitstring.ofBits, Lynx.Term.Bitstring.pack_bitSize, Lynx.Term.Bitstring.pack_size, Lynx.Term.Bitstring.bitSize]
      """
    )
  end
end

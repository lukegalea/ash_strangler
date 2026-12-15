# SPDX-FileCopyrightText: 2026 Luke Galea
#
# SPDX-License-Identifier: MIT

defmodule AshStrangler.Laws.NilPartsTest do
  @moduledoc """
  What is proven: for estate 0 and tag 1, `encode/4` returns nil when a nil occurs first
  in `[16, 32]`, last in `[16, 64]`, or in the middle of `[16, 32, 32]`. Other part terms
  are unrestricted. The encoder checks all parts for nil before packing.

  Because the surrounding terms are unrestricted, these layouts also cover cases with multiple nils. Not yet claimed: nil propagation for other width lists or `decode/4` of the nil result (there is no UUID string to decode).


  What is only measured: the SQL printer's NULL propagation, in `uuid_v8_test.exs`, against
  a real Postgres.
  """

  use ExUnit.Case, async: false
  use Lynx.Case

  @tag timeout: :infinity

  alias AshStrangler.UuidV8

  laws "nil part propagation",
    options: [maxHeartbeats: 8_000_000, maxRecDepth: 200_000] do
    cutoff_impls(Enumerable, except: [List])
    cutoff(&Elixir.Kernel.inspect/1)
    cutoff(&Elixir.Kernel.inspect/2)
    cutoff(&Elixir.Kernel.struct!/2)
    cutoff(Elixir.String.Chars)
    cutoff(Elixir.Inspect)
    cutoff(&Elixir.ArgumentError.exception/1)
    cutoff(&Elixir.Range.size/1)

    law(nil_first_propagates(part),
      ensures: UuidV8.encode(0, 1, [16, 32], [nil, part]) == nil,
      proof: ~LEAN"""
      exact ⟨0, fun depth _ => by
        simp only [«nil_first_propagates:ensures/1», Lynx.apply_eq]
        simp [AshStrangler.UuidV8.«encode/4», AshStrangler.UuidV8.«check_header!/3»,
          AshStrangler.UuidV8.«valid_widths?/1», AshStrangler.UuidV8.«sum_widths/1»,
          Lynx.Except.andAlso, Lynx.Except.orElse, Lynx.Except.guard,
          Erlang.erlang.«==/2», Erlang.erlang.«/=/2», Erlang.erlang.«>/2»,
          Erlang.erlang.«is_integer/1», Erlang.erlang.«>=/2», Erlang.erlang.«=</2»,
          Erlang.erlang.«not/1»,
          Elixir.Enum.«any?/2», Elixir.Enum.«predicate_list/3»,
          Erlang.program.«Elixir.AshStrangler.UuidV8:-encode/4-fun-0-/1».pure,
          AshStrangler.UuidV8.«-encode/4-fun-0-/1», Lynx.Term.equal_eq_decide,
          Lynx.Term.compareExact_self, Lynx.Term.compare_self]
        rfl
        ⟩
      """
    )

    law(nil_last_propagates(part),
      ensures: UuidV8.encode(0, 1, [16, 64], [part, nil]) == nil,
      proof: ~LEAN"""
      exact ⟨0, fun depth _ => by
        simp only [«nil_last_propagates:ensures/1», Lynx.apply_eq]
        cases part <;>
          simp (config := {decide := true}) [AshStrangler.UuidV8.«encode/4», AshStrangler.UuidV8.«check_header!/3»,
            AshStrangler.UuidV8.«valid_widths?/1», AshStrangler.UuidV8.«sum_widths/1»,
            Lynx.Except.andAlso, Lynx.Except.orElse, Lynx.Except.guard,
            Erlang.erlang.«==/2», Erlang.erlang.«/=/2», Erlang.erlang.«>/2»,
            Erlang.erlang.«length/1», Erlang.erlang.«length/1_list»,
            Erlang.erlang.«is_integer/1», Erlang.erlang.«>=/2», Erlang.erlang.«=</2», Erlang.erlang.«not/1»,
            Elixir.Enum.«any?/2», Elixir.Enum.«predicate_list/3»,
            Erlang.program.«Elixir.AshStrangler.UuidV8:-encode/4-fun-0-/1».pure,
            AshStrangler.UuidV8.«-encode/4-fun-0-/1», Lynx.Term.equal_eq_decide,
            Lynx.Term.compareExact_self, Lynx.Term.compare_self] <;> split <;> simp_all <;> rfl
        ⟩
      """
    )

    law(nil_middle_propagates(left, right),
      ensures: UuidV8.encode(0, 1, [16, 32, 32], [left, nil, right]) == nil,
      proof: ~LEAN"""
      exact ⟨0, fun depth _ => by
        simp only [«nil_middle_propagates:ensures/2», Lynx.apply_eq]
        cases left <;> cases right <;>
          simp (config := {decide := true}) [AshStrangler.UuidV8.«encode/4», AshStrangler.UuidV8.«check_header!/3»,
            AshStrangler.UuidV8.«valid_widths?/1», AshStrangler.UuidV8.«sum_widths/1»,
            Lynx.Except.andAlso, Lynx.Except.orElse, Lynx.Except.guard,
            Erlang.erlang.«==/2», Erlang.erlang.«/=/2», Erlang.erlang.«>/2»,
            Erlang.erlang.«length/1», Erlang.erlang.«length/1_list»,
            Erlang.erlang.«is_integer/1», Erlang.erlang.«>=/2», Erlang.erlang.«=</2», Erlang.erlang.«not/1»,
            Elixir.Enum.«any?/2», Elixir.Enum.«predicate_list/3»,
            Erlang.program.«Elixir.AshStrangler.UuidV8:-encode/4-fun-0-/1».pure,
            AshStrangler.UuidV8.«-encode/4-fun-0-/1», Lynx.Term.equal_eq_decide,
            Lynx.Term.compareExact_self, Lynx.Term.compare_self] <;> split <;> simp_all <;> rfl
        ⟩
      """
    )
  end
end

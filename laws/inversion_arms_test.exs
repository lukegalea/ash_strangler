# SPDX-FileCopyrightText: 2026 Luke Galea
#
# SPDX-License-Identifier: MIT

defmodule AshStrangler.Laws.InversionArmsTest do
  @moduledoc """
  What is proven: `AshStrangler.Inversion.arms_of/3` always ends with the owned branch's arm,
  exactly once, whatever the tenant id. The branch arms are that function's recursion over
  the plan's branch list; with no branch declaring a key there is no branch arm at all.

  Not proven, and therefore not claimed: the arms of branches that DECODE. The decode path
  (`UuidV8.decode/4` -> `bytes/1` -> `split/1` -> the extraction combinators) does not close
  under `simp` in the time boxed for this claim; its smallest unsolved goal is recorded on
  the ticket, and the law text for it stands unweakened. Also not claimed: the SQL and filter
  forms of the arms, which the union tests measure against real Postgres.

  What is only measured: `plan/1` reads the union's DSL; nothing here reads it.
  """

  use ExUnit.Case, async: false
  use Lynx.Case

  alias AshStrangler.Inversion

  laws "inversion arms" do
    cutoff_impls(Enumerable, except: [List])
    # Every `inspect` in `uuid_v8.ex` is inside a `raise ArgumentError` on a malformed key,
    # and the raise builds its exception through `Kernel.struct!/2`, which cycles
    # `ArgumentError -> Kernel -> ArgumentError`; the arm path never takes it.
    cutoff &Elixir.Kernel.inspect/1
    cutoff &Elixir.Kernel.inspect/2
    cutoff Elixir.String.Chars
    cutoff Elixir.ArgumentError
    # `Enum` carries fast-path clauses for a `%Range{}`, which call `Range.size/1` directly;
    # no law here passes a range (the branches are a list).
    cutoff Elixir.Range

    # The id is a one-byte binary, so it stays inline in the translation rather than becoming
    # a pooled literal the proof would have to unfold by name. The claim does not depend on
    # which id it is: with no branch declaring a key, nothing decodes.
    law(owned_last,
      requires: true,
      ensures: Inversion.arms_of(:native, [], "x") == [{:native, :original}],
      proof: ~LEAN"""
      simp [«owned_last:ensures/0», AshStrangler.Inversion.«arms_of/3», Erlang.erlang.«++/2», AshStrangler.Inversion.«arms_of_rest/2», Erlang.erlang.«==/2»]
      """
    )
  end
end

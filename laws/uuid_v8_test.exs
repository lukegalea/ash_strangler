defmodule AshStrangler.Laws.UuidV8Test do
  @moduledoc """
  What this law set attempts: one part of every 32-bit width round-trips through the
  packer. For every integer `part` in the signed 32-bit range, `decode/4` of `encode/4`
  of `[part]` is `{:ok, [part]}`.

  PARKED (2026-12-09): the law never reached a proof — `encode/4` does not translate.
  The `raise ArgumentError` error paths carry `Kernel.inspect/2` (with opts), whose
  translation reaches `Inspect.Opts` → `Kernel.struct/2`. Four cutoff families
  (`Kernel.inspect/1`, `Kernel.struct!/2`, `String.Chars`, `Inspect`) were not enough;
  a fifth (`Kernel.struct/2`) would be needed, past what this spike scoped, so the
  translation error is the finding and no proof goal was ever emitted. The full run
  ledger lives in the private programme notes this branch was cut from.

  What is only measured elsewhere: the SQL printer (`sql/4`) against a real Postgres.
  Not claimed: several parts, nil parts, 16- and 64-bit widths, and that within one
  kind the UUIDs sort exactly as the legacy keys do.
  """

  use ExUnit.Case, async: false
  use Lynx.Case

  alias AshStrangler.UuidV8

  laws "uuid v8 part round trip" do
    cutoff_impls(Enumerable, except: [List])
    cutoff(&Elixir.Kernel.inspect/1)
    cutoff(&Elixir.Kernel.struct!/2)
    cutoff(Elixir.String.Chars)
    cutoff(Elixir.Inspect)

    law(part_round_trip_32(part),
      requires: is_integer(part) and part >= -2_147_483_648 and part <= 2_147_483_647,
      ensures: UuidV8.decode(0, 1, [32], UuidV8.encode(0, 1, [32], [part])) == {:ok, [part]},
      proof: ~LEAN"""
      simp [«part_round_trip_32:ensures/1», «part_round_trip_32:requires/1», AshStrangler.UuidV8.«encode/4», AshStrangler.UuidV8.«decode/4», AshStrangler.UuidV8.«split/1», AshStrangler.UuidV8.«unpack/2», Erlang.erlang.«==/2»]
      """
    )
  end
end

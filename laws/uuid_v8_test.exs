defmodule AshStrangler.Laws.UuidV8Test do
  @moduledoc """
  What this law set attempts: one part of every 32-bit width round-trips through the
  packer. For every integer `part` in the signed 32-bit range, `decode/4` of `encode/4`
  of `[part]` is `{:ok, [part]}`.

  STATUS (2026-12-09): the law translates and reaches a real Lean goal; the proof is
  open. `encode/4` needed value-path seams (`pack_payload/2`, `strip_hyphens/1` — the
  stdlib `Enum.zip/2` recurses across modules, which the translator refuses, and
  `String.replace/3` compiles a Regex) and six error-path cutoffs (`Kernel.inspect/1,2`,
  `Kernel.struct!/2`, `String.Chars`, `Inspect`, `ArgumentError.exception/1`) plus
  `Range.size/1` for `Enum.sum/1`'s generic Range clause (unreachable for this law's
  list input). Each cutoff's unreachability is a proof obligation the law still owes.
  What remains is bit-level lemma work in Lynx's Bool-list bit model
  (`Lynx.Term.Bitstring.Construction` has the equations, no simp theory yet).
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

    law(part_round_trip_32(part),
      requires: is_integer(part) and part >= -2_147_483_648 and part <= 2_147_483_647,
      ensures: UuidV8.decode(0, 1, [32], UuidV8.encode(0, 1, [32], [part])) == {:ok, [part]},
      proof: ~LEAN"""
      simp [«part_round_trip_32:ensures/1», «part_round_trip_32:requires/1», AshStrangler.UuidV8.«encode/4», AshStrangler.UuidV8.«decode/4», AshStrangler.UuidV8.«split/1», AshStrangler.UuidV8.«unpack/2», AshStrangler.UuidV8.«check_header!/3», AshStrangler.UuidV8.«pack_payload/2», AshStrangler.UuidV8.«offset!/2», AshStrangler.UuidV8.«format/1», AshStrangler.UuidV8.«strip_hyphens/1», AshStrangler.UuidV8.«bytes/1», Erlang.erlang.«==/2», Erlang.erlang.«length/1», Erlang.erlang.«=/=/2»]
      """
    )
  end
end

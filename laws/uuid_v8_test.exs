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
      simp [«unpack_offset_32:ensures/1», «unpack_offset_32:requires/1», AshStrangler.UuidV8.«unpack/2», Erlang.erlang.«==/2»]
      """
    )
  end
end

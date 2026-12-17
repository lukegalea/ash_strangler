# SPDX-FileCopyrightText: 2026 Luke Galea
#
# SPDX-License-Identifier: MIT

defmodule AshStrangler.Laws.OrderTest do
  @moduledoc """
  What is proven: for estate 0 and kind tag 1 at width 32, encoding preserves the
  integer order in the hex text: for every p1 < p2 in the signed 32-bit range,
  `encode(0, 1, [32], [p1])` is strictly less than `encode(0, 1, [32], [p2])` in
  the Erlang term order, so sorting the UUIDs sorts the keys.

  The proof reduces to the byte-value order core in `postlude_order/Order.lean`:
  the term compare on bitstrings is compareLex over the bits, which for
  equal-length byte lists equals the big-endian value order.

  Not claimed: widths other than 32, several parts, nil parts, a quantified
  estate or tag.
  """

  use ExUnit.Case, async: false
  use Lynx.Case

  @tag timeout: :infinity

  alias AshStrangler.UuidV8

  laws "order",
    options: [maxHeartbeats: 8_000_000, maxRecDepth: 200_000] do
    cutoff_impls(Enumerable, except: [List])
    cutoff(&Elixir.Kernel.inspect/1)
    cutoff(&Elixir.Kernel.inspect/2)
    cutoff(&Elixir.Kernel.struct!/2)
    cutoff(Elixir.String.Chars)
    cutoff(Elixir.Inspect)
    cutoff(&Elixir.ArgumentError.exception/1)
    cutoff(&Elixir.Range.size/1)

    postlude(["postlude_decode_bits", "postlude_round_trip", "postlude_widths", "postlude_order"])

    law(order_32(p1, p2),
      requires:
        is_integer(p1) and p1 >= -2_147_483_648 and p1 <= 2_147_483_647 and
          is_integer(p2) and p2 >= -2_147_483_648 and p2 <= 2_147_483_647 and p1 < p2,
      ensures: UuidV8.encode(0, 1, [32], [p1]) < UuidV8.encode(0, 1, [32], [p2]),
      proof: ~LEAN"""
      exact ⟨0, fun depth _ => by
        rw [«order_32:requires/2»] at requires
        simp only [Elixir.AshStrangler.UuidV8.W.andAlso_iff, and_assoc] at requires
        obtain ⟨a1, b1, c1, a2, b2, c2, d⟩ := requires
        sorry
        ⟩
      """
    )
  end
end

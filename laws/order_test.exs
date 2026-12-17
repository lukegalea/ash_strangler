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

    postlude(["postlude_order"])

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
        obtain ⟨n1, rfl⟩ := (Elixir.AshStrangler.UuidV8.W.isint_iff _).mp a1
        obtain ⟨n2, rfl⟩ := (Elixir.AshStrangler.UuidV8.W.isint_iff _).mp a2
        rw [Elixir.AshStrangler.UuidV8.W.ge_iff] at b1 b2
        rw [Elixir.AshStrangler.UuidV8.W.le_iff] at c1 c2
        have hm1 : (n1 + 2147483648).toNat < 4294967296 := by omega
        have hm2 : (n2 + 2147483648).toNat < 4294967296 := by omega
        -- the strict order from the requires' `p1 < p2`
        have dlt : (n1 : Int) < (n2 : Int) :=
          Elixir.AshStrangler.UuidV8.O.lt_of_lt_ok _ _ d
        obtain ⟨m1, hm1i, hm1lt⟩ : ∃ m : Nat, (n1 : Int) + 2147483648 = (m : Int) ∧ m < 4294967296 :=
          ⟨(n1 + 2147483648).toNat, by omega, by omega⟩
        obtain ⟨m2, hm2i, hm2lt⟩ : ∃ m : Nat, (n2 : Int) + 2147483648 = (m : Int) ∧ m < 4294967296 :=
          ⟨(n2 + 2147483648).toNat, by omega, by omega⟩
        have hm1lt2 : m1 < m2 := by omega
        have hsub1 : (n1 : Int) = (m1 : Int) - 2147483648 := by omega
        have hsub2 : (n2 : Int) = (m2 : Int) - 2147483648 := by omega
        subst hsub1
        subst hsub2
        simp only [«order_32:ensures/2», Lynx.apply_eq]
        obtain ⟨N1, hN1def⟩ : ∃ N : Nat, N = 2 ^ 100 + m1 / 4096 * 2 ^ 80 + 8 * 2 ^ 76
            + m1 % 4096 * 2 ^ 64 + 2 * 2 ^ 62 := ⟨_, rfl⟩
        obtain ⟨N2, hN2def⟩ : ∃ N : Nat, N = 2 ^ 100 + m2 / 4096 * 2 ^ 80 + 8 * 2 ^ 76
            + m2 % 4096 * 2 ^ 64 + 2 * 2 ^ 62 := ⟨_, rfl⟩
        exact Elixir.AshStrangler.UuidV8.O.order_term_core depth m1 m2 N1 N2 hm1lt hm2lt
          hN1def hN2def (Elixir.AshStrangler.UuidV8.O.hN_lt hm1lt hm2lt hN1def hN2def hm1lt2)
      ⟩
      """
    )
  end
end

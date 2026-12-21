# SPDX-FileCopyrightText: 2026 Luke Galea
#
# SPDX-License-Identifier: MIT

defmodule AshStrangler.Laws.EvalChainTest do
  @moduledoc """
  What is proven: what `AshStrangler.Eval.forward/3` computes for an `if` chain of any length, and
  for `is_nil` as a call. A chain is the nested node `if(g1, do: v1, else: if(g2, do: v2, else: ...
  default))` that an Ash `cond` becomes and that `Lens.collapse_lens/2` builds for the guarded
  states of a `collapse`. Each law builds a lens whose forward expression is the chain over
  quantified operands (a literal or a variable: no row is read) and calls
  `Eval.forward(lens, %{}, now: 0)`. `chain/2` and `nil_chain/2` below are this module's own
  builders; the expected value is written by `first_true/2` and `first_nil_arm/2`, recursions of a
  different shape (they pick, the builders nest).

    * `chain_first_true`: for a list of `{guard, value}` arms, each guard `true`, `false` or
      `nil`, each value any term that is not a struct, and a default of the same kind, the chain
      evaluates to the value of the first arm whose guard is `true`, else the default. A `false`
      or `nil` guard skips its arm. The result is `===` to the value it picks. A chain with no
      arms and a `nil` default is excluded: that is a lens with no expression, which
      `forward/3` refuses.
    * `chain_guard_is_nil`: the same with each guard an expression, `is_nil(x)` or
      `not is_nil(x)`, over a value `x` that is not a struct. The arm is taken exactly when `x`
      is (respectively is not) `nil`.
    * `is_nil_call`: `is_nil(x)` is `true` when `x` is `nil` and `false` otherwise, never `nil`,
      and `not is_nil(x)` is its negation, for every `x` that is not a struct.

  How it is proved. `postlude_chain_core/ChainCore.lean` (shared with the `collapse` builder's group)
  proves the chain by induction on the arms:
  one `eval` level unfolds the `if` node, which evaluates the guard and then one branch, and the
  else branch is the chain of the remaining arms one level down. So the depth the proof needs is
  the number of arms plus a constant, and each theorem fixes the arms before it chooses the depth.
  A guard's evaluation is a hypothesis of the induction (a literal truth value, or `is_nil` of a
  literal, proved separately), so the chain lemma does not know what a guard is. `postlude_eval_chain/EvalChain.lean` has the rest. The `requires:`
  is read back into a Lean list of arms by a recursion on the term, and `chain/2`,
  `first_true/2`, `nil_chain/2` and `first_nil_arm/2` are related to the Lean builder and picker
  by induction on the same list.

  Not proven, and therefore not claimed:

    * a guard that is a general expression. A guard from S7's nodes (`and`, `or`, `==`, `in`) has
      its value by `eval_null_test.exs`, and the chain lemma takes any guard whose value is a truth
      value, but no law composes the two.
    * reading a row (a `Ref`), a value that is a struct (`Decimal`, dates, `CiString`), `type`
      casts (they go through `Ash.Type`), `now()` and any clock.
    * that Ash's `cond` produces this node: the claim is about the node, not the macro.
    * `collapse_lens/2`'s forward for plain states: a separate group.
    * that `Eval` means what PostgreSQL means for `CASE` (measured by `eval_test.exs`).
  """

  use ExUnit.Case, async: false
  use Lynx.Case

  @tag timeout: :infinity

  alias AshStrangler.Eval

  laws "eval chain",
    options: [maxHeartbeats: 8_000_000, maxRecDepth: 200_000] do
    cutoff_impls(Enumerable, except: [List])
    cutoff &Elixir.Kernel.inspect/1
    cutoff &Elixir.Kernel.inspect/2
    cutoff &Elixir.Kernel.struct!/2
    cutoff Elixir.String.Chars
    cutoff Elixir.Inspect
    cutoff Elixir.ArgumentError
    cutoff Elixir.Range
    cutoff Elixir.IO
    cutoff Elixir.System
    cutoff Elixir.DateTime
    cutoff Elixir.NaiveDateTime
    cutoff Elixir.Date
    cutoff Elixir.Decimal
    cutoff Elixir.Ash.Type
    cutoff Elixir.Ash.CiString
    cutoff AshStrangler.KeyKinds
    cutoff Elixir.Calendar
    cutoff Elixir.Float
    cutoff Elixir.Integer
    cutoff &Elixir.Enum.at/2
    cutoff &Elixir.Enum.at/3
    cutoff &Elixir.Enum.slice/2
    cutoff &Elixir.Enum.slice/3
    cutoff &Elixir.Enum.take_every/2
    cutoff Elixir.Regex
    cutoff Elixir.String
    cutoff Elixir.Kernel.Utils
    cutoff &:erlang.nif_error/1
    cutoff AshStrangler.Eval.Unsupported
    cutoff Elixir.Enum.EmptyError
    cutoff Elixir.Enum.OutOfBoundsError
    cutoff Elixir.KeyError
    cutoff Elixir.ArithmeticError
    cutoff Elixir.FunctionClauseError
    cutoff Elixir.MatchError
    cutoff Elixir.CaseClauseError
    cutoff Elixir.UndefinedFunctionError
    cutoff Elixir.RuntimeError
    cutoff Elixir.BadMapError
    cutoff Elixir.Protocol.UndefinedError
    cutoff Elixir.WithClauseError
    cutoff Elixir.BadFunctionError
    cutoff Elixir.BadArityError
    cutoff Elixir.Kernel.TypespecError
    cutoff Elixir.ErlangError

    postlude(["postlude_scalar", "postlude_chain_core", "postlude_eval_chain"])

    law(chain_first_true(arms, default),
      requires: arms?(arms) and value?(default) and nonempty_or_value?(arms, default),
      ensures:
        Eval.forward(%AshStrangler.Lens{forward: chain(arms, default), sources: []}, %{}, now: 0) ===
          first_true(arms, default),
      proof: ~LEAN"""
      exact Elixir.AshStrangler.EvalChain.chain_law arms default canonical_arms canonical_default requires
      """
    )

    law(chain_guard_is_nil(arms, default),
      requires: nil_arms?(arms) and value?(default) and nonempty_or_value?(arms, default),
      ensures:
        Eval.forward(%AshStrangler.Lens{forward: nil_chain(arms, default), sources: []}, %{}, now: 0) ===
          first_nil_arm(arms, default),
      proof: ~LEAN"""
      exact Elixir.AshStrangler.EvalChain.chain_nil_law arms default canonical_arms canonical_default requires
      """
    )

    law(is_nil_call(x),
      requires: value?(x),
      ensures:
        Eval.forward(%AshStrangler.Lens{forward: %Ash.Query.Call{name: :is_nil, args: [x]}, sources: []}, %{}, now: 0) ===
          (x === nil) and
          Eval.forward(
            %AshStrangler.Lens{forward: %Ash.Query.Not{expression: %Ash.Query.Call{name: :is_nil, args: [x]}}, sources: []},
            %{},
            now: 0
          ) === (x !== nil),
      proof: ~LEAN"""
      exact Elixir.AshStrangler.EvalChain.is_nil_law x canonical_x requires
      """
    )
  end

  defp value?(v), do: not (is_map(v) and is_map_key(v, :__struct__))

  # A lens with no expression (an empty chain whose default is `nil`) is not a lens `forward/3` reads.
  defp nonempty_or_value?([], default), do: default != nil
  defp nonempty_or_value?(_arms, _default), do: true

  defp guard?(g), do: g == true or g == false or g == nil

  defp arms?([]), do: true
  defp arms?([{g, v} | rest]), do: guard?(g) and value?(v) and arms?(rest)
  defp arms?(_), do: false

  defp chain([], default), do: default

  defp chain([{g, v} | rest], default),
    do: %Ash.Query.Call{name: :if, args: [g, [do: v, else: chain(rest, default)]]}

  defp first_true([], default), do: default
  defp first_true([{true, v} | _rest], _default), do: v
  defp first_true([_arm | rest], default), do: first_true(rest, default)

  defp nil_arms?([]), do: true
  defp nil_arms?([{p, x, v} | rest]), do: (p == :null or p == :present) and value?(x) and value?(v) and nil_arms?(rest)
  defp nil_arms?(_), do: false

  defp guard(:null, x), do: %Ash.Query.Call{name: :is_nil, args: [x]}
  defp guard(:present, x), do: %Ash.Query.Not{expression: %Ash.Query.Call{name: :is_nil, args: [x]}}

  defp nil_chain([], default), do: default

  defp nil_chain([{p, x, v} | rest], default),
    do: %Ash.Query.Call{name: :if, args: [guard(p, x), [do: v, else: nil_chain(rest, default)]]}

  defp holds?(:null, nil), do: true
  defp holds?(:null, _x), do: false
  defp holds?(:present, nil), do: false
  defp holds?(:present, _x), do: true

  defp first_nil_arm([], default), do: default

  defp first_nil_arm([{p, x, v} | rest], default),
    do: if(holds?(p, x), do: v, else: first_nil_arm(rest, default))
end

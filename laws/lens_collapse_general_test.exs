# SPDX-FileCopyrightText: 2026 Luke Galea
#
# SPDX-License-Identifier: MIT

defmodule AshStrangler.Laws.LensCollapseGeneralTest do
  @moduledoc """
  What is proven: the forward expression of a `collapse`, as `Lens.collapse_forward/1` builds it
  from the declared states, for a state list of any length, and what `Eval.forward/3` computes from
  it. The states are plain (no `representation:`, no `set:`); each is `{value, guard, derived}`,
  with a guard that is `true`, `false`, `nil` or `:otherwise`, and `derived` either way, as the
  builder treats a `derived: true` state like a guarded one. `build/1` below makes the state
  structs; `Lens.collapse_forward/1` is public for the laws (`@doc false`) because
  `collapse_lens/2` stores its result as `forward:`.

    * `collapse_forward_first_true`: the builder returns the chain the `cond` law
      (`eval_chain_test.exs`) is about, built by the clauses of `collapse_forward/1` rather than by
      a helper of that module: an `if` whose guard is the first guarded state's, whose `do` is its
      value and whose `else` is the chain of the rest, ending in the fallback. Evaluated, it is
      the value of the first guarded state whose guard is `true`, else the fallback, which is the
      value of the first `:otherwise` state whose value is neither `nil` nor `false`
      (`Enum.find_value/2` skips those two), else `nil`. The result is `===` to the value it
      picks. A `collapse` with no guarded state and no such fallback has forward `nil`, a lens
      `forward/3` refuses, and is excluded.

  How it is proved. `postlude_lens_collapse_general/LensCollapseGeneral.lean` proves, by induction
  on the list, what each part of `collapse_forward/1` returns: the `Enum.flat_map/2` that collects
  the arms (its closure, for one state), the `Enum.find_value/2` that finds the fallback,
  `Enum.reverse/1`, and the `Enum.reduce/3` that nests the arms around the fallback, from the
  innermost out. The nest is the term the `if` chain lemma of `postlude_chain_core/ChainCore.lean`
  evaluates, in the key order `Lens.call/3` builds (an `if` node is read by key, so the order is
  immaterial to `Eval`; the lemma is proved again in that order).

  Not proven, and therefore not claimed:

    * `collapse_lens/2` itself: that it stores `collapse_forward/1`'s result as `forward:` is a
      field assignment in its body, not a theorem. Its `writes` (the `set:` columns and
      `strangler_case` over the attribute), `sources`, and `invertible`.
    * the round trips of a `collapse` (`lens_semi_test.exs` has one instance), `representation:`
      states (an extension state's guard is `strangler_ext_state`, which `Eval` refuses), `touch()`,
      held columns, and a guard that is an expression over columns rather than a truth value.
    * that the DSL accepts the state lists these laws range over, and that the verifiers' checks
      (a missing rule, an unreachable clause) agree with this evaluation.
  """

  use ExUnit.Case, async: false
  use Lynx.Case

  @tag timeout: :infinity

  alias AshStrangler.{Eval, Lens}

  laws "collapse lens, any states",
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
    cutoff AshStrangler.Info
    cutoff AshStrangler.Sql.Printer
    cutoff Elixir.Ash.Resource.Info
    cutoff Elixir.Spark

    postlude(["postlude_scalar", "postlude_chain_core", "postlude_lens_collapse_general"])

    law(collapse_forward_first_true(states),
      requires: states?(states) and defined?(states),
      ensures:
        Eval.forward(
          %AshStrangler.Lens{
            forward: Lens.collapse_forward(%AshStrangler.Collapse{attribute: :s, states: build(states)}),
            sources: []
          },
          %{},
          now: 0
        ) === first_state(states),
      proof: ~LEAN"""
      exact Elixir.AshStrangler.LensCollapseGeneral.collapse_law states canonical_states requires
      """
    )
  end

  defp value?(v), do: not (is_map(v) and is_map_key(v, :__struct__))

  defp guard?(g), do: g == true or g == false or g == nil or g == :otherwise

  defp states?([]), do: true

  defp states?([{v, g, d} | rest]),
    do: value?(v) and guard?(g) and (d == true or d == false) and states?(rest)

  defp states?(_), do: false

  defp build([]), do: []

  defp build([{v, g, d} | rest]),
    do: [%AshStrangler.Collapse.State{value: v, when: g, derived: d} | build(rest)]

  defp has_arm?([]), do: false
  defp has_arm?([{_v, :otherwise, _d} | rest]), do: has_arm?(rest)
  defp has_arm?(_states), do: true

  # `Enum.find_value/2` skips a value that is `nil` or `false`, so the builder's fallback is the
  # first `:otherwise` state whose value is neither.
  defp otherwise_value([]), do: nil

  defp otherwise_value([{v, :otherwise, _d} | rest]),
    do: if(v == nil or v == false, do: otherwise_value(rest), else: v)

  defp otherwise_value([_state | rest]), do: otherwise_value(rest)

  # A lens with no expression (no arm, and no value to fall back on) is not one `forward/3` reads.
  defp defined?(states), do: has_arm?(states) or otherwise_value(states) != nil

  defp first_state(states), do: pick(states, otherwise_value(states))

  defp pick([], default), do: default
  defp pick([{v, true, _d} | _rest], _default), do: v
  defp pick([_state | rest], default), do: pick(rest, default)
end

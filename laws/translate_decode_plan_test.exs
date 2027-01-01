# SPDX-FileCopyrightText: 2026 Luke Galea
#
# SPDX-License-Identifier: MIT

defmodule AshStrangler.Laws.TranslateDecodePlanTest do
  @moduledoc """
  What is proved: the backward rewrite of a decode over a table of any length is
  exact and it plans exactly when it is safe. The domain is a decode table `t`, a
  list of `{legacy, modern}` of any length whose legacy values are integers and
  whose modern values are atoms other than `nil`, `true` and `false`; a literal is
  such an atom, and an `in` list is any list of them, duplicates allowed. The lens
  is `Lens.decode_lens` over a decode of attribute `a` from column `c` with the
  table `t`; `orig(t, op, lit, x)` is forward substitution — the façade comparison
  with the attribute replaced by the lens's forward expression, evaluated on the
  source row `%{c: x}` — and `rewritten(t, op, lit, x)` is the source column
  compared with `Backward.plan/3`'s encoded literal, evaluated on the same row
  (`:no_rewrite` when `plan` declines).

    * `decode_plan_encodes(t, m, ms)`: for a table in the domain, `plan` answers
      `{:ok, :c, enc}` for `==` exactly when both the legacy and the modern values
      of `t` are pairwise distinct and `t` can encode `m`, and then `enc` is `m`'s
      legacy value; likewise for `in` with the list encoded in order; and `!=` is
      always declined. One statement covers every refusal: a many-to-one table, a
      modern value no entry produces, an unencodable literal in an `in` list, and
      a table that sends two legacy values to one modern value.
    * `decode_rewrite_exact(t, m, ms, x)`: when the table is doubly distinct,
      every literal has an encoding, and the row's column holds a table value or
      `NULL`, forward substitution and the rewrite answer the same three-valued
      value, for `==` and for `in`.
    * `decode_rewrite_selects_same_rows(t, m, ms, x)`: for any integer or `NULL`
      column value, forward substitution is `true` exactly when the rewrite is, so
      a filter selects the same rows either way — a row holding a value outside
      the table reads `NULL` through the façade and the rewrite answers `false`
      of it; neither selects it.

  Not proved, and not claimed:

    * Legacy values that are not integers (text, atoms), modern values that are
      integers or booleans, `nil` as a table value.
    * A filter on a decode through `!=` — `plan` never produces one (the first
      law), and `Translate.filter/3` keeps the comparison whole there.
    * `Translate.filter/3`'s walk (`translate_filter_walk_test.exs`) and
      `Ash.Filter.hydrate_refs/2`: these laws are about `Backward.plan/3` and the
      two evaluators, not about where `Translate` offers the rewrite.
    * Non-boolean contexts: a comparison used as an operand of a call or of `==`
      is left to forward substitution, as in `translate_backward_test.exs`.
    * `affine` and `coalesce` — never rewritten (S5's `inexact_never_rewritten`).
    * Floats, `Decimal`, dates, and the SQL or Ash rendering of the evaluators
      (measured by the differential property test, not proved).

  How it is proved. `postlude_translate_decode_plan/TranslateDecodePlan.lean`
  unfolds `plan/3` once per operator (the nodup guards decide inside the answer)
  and evaluates both sides with the scalar machinery: the `strangler_case` chain
  over the table, `Eval.compare/3` proved for integer pairs, for `NULL`, and for
  the non-special atoms, and the `in` evaluation as a membership induction over
  the literal list. The agreement is stated as the equality of the two answers.
  """

  use ExUnit.Case, async: false
  use Lynx.Case

  @tag timeout: :infinity

  alias AshStrangler.{Eval, Lens}
  alias AshStrangler.Translate.Backward

  # --- the domain ------------------------------------------------------------------

  # A modern value: an atom other than `nil`, `true` and `false` (the values the
  # evaluator compares as the atoms they name).
  defp mod?(v), do: is_atom(v) and not (v == nil or v == true or v == false)

  # A legacy value.
  defp leg?(v), do: is_integer(v)

  # A decode table: `{legacy, modern}` pairs in the domain above.
  defp table?([]), do: true
  defp table?([{l, m} | rest]), do: leg?(l) and mod?(m) and table?(rest)
  defp table?(_other), do: false

  # A list of literals, duplicates allowed.
  defp mods?([]), do: true
  defp mods?([m | rest]), do: mod?(m) and mods?(rest)
  defp mods?(_other), do: false

  # The legacy (resp. modern) values of a table, in order.
  defp legs([]), do: []
  defp legs([{l, _m} | rest]), do: [l | legs(rest)]
  defp legs(_other), do: []

  defp mods([]), do: []
  defp mods([{_l, m} | rest]), do: [m | mods(rest)]
  defp mods(_other), do: []

  defp member?(_x, []), do: false
  defp member?(x, [y | rest]), do: x == y or member?(x, rest)

  # Pairwise distinct.
  defp distinct?([]), do: true
  defp distinct?([x | rest]), do: not member?(x, rest) and distinct?(rest)

  # The legacy value of the first entry whose modern value is `m`, else `nil`.
  defp enc([], _m), do: nil
  defp enc([{l, m} | rest], m), do: l
  defp enc([_pair | rest], m), do: enc(rest, m)

  # Every literal of the list encoded, in order; `:error` when one has no encoding.
  defp encs(_t, []), do: []
  defp encs(t, [m | rest]) do
    case enc(t, m) do
      nil ->
        :error

      l ->
        case encs(t, rest) do
          :error -> :error
          ls -> [l | ls]
        end
    end
  end

  defp encs(_t, _other), do: :error

  # --- the lens and the two evaluations --------------------------------------------

  # The decode lens over `t`: attribute `a`, source column `c`.
  defp lens(t), do: Lens.decode_lens(%AshStrangler.Decode{attribute: :a, from: :c, values: t}, t)

  # The comparison `Translate` holds, as the expression the evaluator runs.
  defp cmpx(name, left, right),
    do: %Ash.Query.Call{name: name, args: [left, right], operator?: true, relationship_path: []}

  # Forward substitution: the façade comparison, with the attribute replaced by the
  # lens's forward expression, evaluated on the source row `%{c: x}`.
  defp orig(t, name, literal, x) do
    l = lens(t)
    Eval.forward(%{l | forward: cmpx(name, l.forward, literal)}, %{c: x}, now: 0)
  end

  # The backward rewrite: the source column compared with the encoded literal,
  # evaluated on the same row. `:no_rewrite` when `Backward.plan/3` declines.
  defp rewritten(t, name, literal, x) do
    l = lens(t)

    case Backward.plan(l, name, literal) do
      {:ok, column, encoded} ->
        Eval.forward(
          %{l | forward: cmpx(name, %Ash.Query.Ref{attribute: column, relationship_path: []}, encoded)},
          %{c: x},
          now: 0
        )

      :error ->
        :no_rewrite
    end
  end

  # --- the spec mirrors of `plan/3` --------------------------------------------------

  # SQL's three-valued compare.
  defp cmp(_op, nil, _right), do: nil
  defp cmp(_op, _left, nil), do: nil
  defp cmp(:==, a, b), do: a == b
  defp cmp(:!=, a, b), do: a != b

  defp cmp(:in, _a, []), do: false

  defp cmp(:in, a, [x | rest]) do
    if cmp(:==, a, x) == true, do: true, else: cmp(:in, a, rest)
  end

  # `strangler_case` over the table: the modern value of the first entry whose
  # legacy value equals the subject, else `nil`.
  defp decode([], _v), do: nil
  defp decode([{l, m} | rest], v), do: if(l == v, do: m, else: decode(rest, v))
  defp decode(_other, _v), do: nil

  # The encoded literal (the list, in order, for `in`).
  defp encode_lit(t, :in, ms), do: encs(t, ms)
  defp encode_lit(t, _op, m), do: enc(t, m)

  # What `plan` answers for `==`, computed from the table alone.
  defp plan_eq(t, m) do
    if distinct?(legs(t)) and distinct?(mods(t)) do
      case enc(t, m) do
        nil -> :error
        l -> {:ok, :c, l}
      end
    else
      :error
    end
  end

  # What `plan` answers for `in`, computed from the table alone.
  defp plan_in(t, ms) do
    if distinct?(legs(t)) and distinct?(mods(t)) do
      case encs(t, ms) do
        :error -> :error
        ls -> {:ok, :c, ls}
      end
    else
      :error
    end
  end

  # --- the laws ----------------------------------------------------------------------

  laws "translate decode plan",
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
    cutoff AshStrangler.Expr
    cutoff Elixir.Ash.Resource.Info
    cutoff Elixir.Spark

    postlude(["postlude_lens_common", "postlude_scalar", "postlude_translate_decode_plan"])

    law(decode_plan_encodes(t, m, ms),
      requires: table?(t) and mod?(m) and mods?(ms),
      ensures:
        Backward.plan(lens(t), :==, m) === plan_eq(t, m) and
          Backward.plan(lens(t), :in, ms) === plan_in(t, ms) and
          Backward.plan(lens(t), :!=, m) === :error,
      proof: ~LEAN"""
      exact Elixir.AshStrangler.TranslateDecodePlan.decode_plan_encodes_law t canonical_t
        canonical_m canonical_ms requires
      """
    )

    law(decode_rewrite_exact(t, m, ms, x),
      requires:
        table?(t) and distinct?(legs(t)) and distinct?(mods(t)) and mod?(m) and mods?(ms) and
          enc(t, m) != nil and encs(t, ms) != :error and
          (x === nil or member?(x, legs(t))),
      ensures:
        orig(t, :==, m, x) === rewritten(t, :==, m, x) and
          orig(t, :in, ms, x) === rewritten(t, :in, ms, x),
      proof: ~LEAN"""
      exact Elixir.AshStrangler.TranslateDecodePlan.decode_rewrite_exact_law t canonical_t
        canonical_m canonical_ms canonical_x requires
      """
    )

    law(decode_rewrite_selects_same_rows(t, m, ms, x),
      requires:
        table?(t) and distinct?(legs(t)) and distinct?(mods(t)) and mod?(m) and mods?(ms) and
          enc(t, m) != nil and encs(t, ms) != :error and
          (is_integer(x) or x == nil),
      ensures:
        (orig(t, :==, m, x) === true) === (rewritten(t, :==, m, x) === true) and
          (orig(t, :in, ms, x) === true) === (rewritten(t, :in, ms, x) === true),
      proof: ~LEAN"""
      exact Elixir.AshStrangler.TranslateDecodePlan.decode_rewrite_selects_same_rows_law t
        canonical_t canonical_m canonical_ms canonical_x requires
      """
    )
  end
end

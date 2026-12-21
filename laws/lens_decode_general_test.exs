# SPDX-FileCopyrightText: 2026 Luke Galea
#
# SPDX-License-Identifier: MIT

defmodule AshStrangler.Laws.LensDecodeGeneralTest do
  @moduledoc """
  What is proven: the round trip of a `decode` lens over a table of any length. The lens is
  `Lens.decode_lens/2`, which `Lens.build/3` calls for a `decode` entry, built here from the
  table `pairs`, a list of `{legacy, modern}` pairs, with no database and no DSL. Both laws
  read `pairs` through the helpers below, which are written as this module's own recursions.

  A table is admitted when `table?/1` says so: every legacy value and every modern value is a
  scalar, that is an integer, a binary or an atom other than `nil`, and all the legacy values
  are of one kind, all the modern values of one kind (integer, atom or text). Mixing kinds in a
  column is excluded because the evaluator compares through `normalize/1`, which turns an atom
  into its name, so `:a` and `"a"` are equal in an expression; floats are excluded because `1`
  and `1.0` compare equal there. `nil` is SQL `NULL` and is not a table value.

    * `decode_get_put_any`: if the legacy values are distinct and the modern values are
      distinct, then for every legacy value `x` of the table, and for `nil`, the lens is
      `{:transformation, invertible: :yes}` and writing back what `forward` reads gives
      `{:ok, [c: x]}`.
    * `decode_put_get_any`: if the legacy values are distinct, then for every modern value `v`
      of the table, and for `nil`, `put` returns `{:ok, [c: y]}` and `forward` of `y` is `v`.
      (The modern values need not be distinct: `put` takes the first legacy value that maps to
      `v`, and it maps back to `v`.)

  How it is proved. `postlude_lens_decode_general/LensDecodeGeneral.lean` states what
  `Lens.decode_lens/2` returns for any list of pairs (the two `Enum.map`s over the table, by
  induction on it), and what `Eval.forward/3` and `Eval.put/3` compute through that lens: the
  `strangler_case` clause search is `Enum.find_value/3` over the pairs with the closure
  `-eval/2-fun-7-`, and its result is, by induction on the list, the first pair whose key the
  subject is `==` to. That is the first pair whose key is the subject itself, because inside one
  kind `compare(:==, a, b)` is true exactly when `a = b` (integers, binaries by their bytes,
  atoms through `normalize/1`, an injective map on atom names). Distinct legacy values then
  make "first" the only one, which is the round trip. The `requires:` is read back into the
  list by the same recursions on terms as `decode_obligations_general_test.exs` uses.

  Not proven, and therefore not claimed:

    * that a table `decode_errors?/1` accepts satisfies the `requires:` here. Both modules write
      the helpers (`keys/1`, `mods/1`, `has?/2`, `distinct?/1`) the same way, and
      `decode_obligations_general_test.exs` proves what the checker computes from them, but the
      two proofs are not joined: a group's postlude cannot import another group's
      (josevalim/lynx#92). Read together, `errors_exact` and these laws give the round trip for
      an accepted table; no single theorem says so.
    * columns of mixed kinds, floats, `Decimal`, other values, `nil` as a table value, a
      `default:` (the lens always passes `:none`), or a legacy value outside the table, which
      reads `NULL` and writes back `NULL` by design.
    * the other combinators, the SQL the printer renders from this lens, and the DSL's ordering
      of the pairs: the lens is built here from the pairs as given.
  """

  use ExUnit.Case, async: false
  use Lynx.Case

  @tag timeout: :infinity

  alias AshStrangler.{Eval, Lens}

  laws "decode lens, any table",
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

    postlude(["postlude_lens_common", "postlude_scalar", "postlude_lens_decode_general"])

    law(decode_get_put_any(pairs, x),
      requires:
        table?(pairs) and distinct?(keys(pairs)) and distinct?(mods(pairs)) and
          (has?(keys(pairs), x) or x === nil),
      ensures: case Lens.decode_lens(%AshStrangler.Decode{attribute: :a, from: :c, values: pairs}, pairs) do
        lens ->
          Lens.classify(lens) == {:transformation, invertible: :yes} and
            Eval.put(lens, %{a: Eval.forward(lens, %{c: x}, now: 0)}, now: 0) == {:ok, [c: x]}
      end,
      proof: ~LEAN"""
      exact Elixir.AshStrangler.DG.get_put_law pairs x canonical_pairs canonical_x requires
      """)

    law(decode_put_get_any(pairs, v),
      requires: table?(pairs) and distinct?(keys(pairs)) and (has?(mods(pairs), v) or v === nil),
      ensures: case Lens.decode_lens(%AshStrangler.Decode{attribute: :a, from: :c, values: pairs}, pairs) do
        lens ->
          case Eval.put(lens, %{a: v}, now: 0) do
            {:ok, [c: y]} -> Eval.forward(lens, %{c: y}, now: 0) == v
            _ -> false
          end
      end,
      proof: ~LEAN"""
      exact Elixir.AshStrangler.DG.put_get_law pairs v canonical_pairs canonical_v requires
      """)
  end

  defp scalar?(x) when is_integer(x) or is_binary(x), do: true
  defp scalar?(nil), do: false
  defp scalar?(x), do: is_atom(x)

  defp samek?(a, b) when is_integer(a) and is_integer(b), do: true
  defp samek?(a, b) when is_binary(a) and is_binary(b), do: true
  defp samek?(a, b) when is_atom(a) and is_atom(b), do: true
  defp samek?(_, _), do: false

  defp table?([]), do: true

  defp table?([{l, m} | rest]),
    do: scalar?(l) and scalar?(m) and agrees?(rest, l, m) and table?(rest)

  defp table?(_), do: false

  defp agrees?([], _l, _m), do: true
  defp agrees?([{l2, m2} | rest], l, m), do: samek?(l, l2) and samek?(m, m2) and agrees?(rest, l, m)
  defp agrees?(_, _l, _m), do: false

  defp keys([]), do: []
  defp keys([{legacy, _modern} | rest]), do: [legacy | keys(rest)]

  defp mods([]), do: []
  defp mods([{_legacy, modern} | rest]), do: [modern | mods(rest)]

  defp has?([], _value), do: false
  defp has?([x | rest], value), do: if(x === value, do: true, else: has?(rest, value))

  defp distinct?([]), do: true
  defp distinct?([m | rest]), do: if(has?(rest, m), do: false, else: distinct?(rest))
end

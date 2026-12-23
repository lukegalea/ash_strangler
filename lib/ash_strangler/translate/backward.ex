# SPDX-FileCopyrightText: 2026 Luke Galea
#
# SPDX-License-Identifier: MIT

defmodule AshStrangler.Translate.Backward do
  @moduledoc """
  The pure half of `AshStrangler.Translate`'s backward rewrite: which lenses
  admit it, and what a literal becomes when it is put through the lens.

  `plan/3` takes a lens, the comparison's operator (`:==`, `:!=` or `:in`) and
  the literal (or a list of literals, for `in`) a façade comparison holds, and
  answers `{:ok, column, encoded}` — compare the source `column` with `encoded`
  instead — or `:error` when the comparison must stay whole and forward
  substitution translates it. It reads no Ash filter and no resource:
  `Translate` does the walking, the literal check and the hydration around it.

  A `decode` is refused for `!=`: a source row whose column holds a value outside
  the table reads `NULL` through the façade, so `state != :finished` is not true
  of it, but `status != 'done'` is. It is also refused when its table sends two
  legacy values to one modern value, because the put of that modern value names
  only one of them and the rewrite would miss the rows holding the other.
  """

  alias AshStrangler.{Eval, Lens}

  # The combinators whose reverse is exact for a comparison with a literal: a
  # rename, a decode table and a negation. An `affine` is not (integer division
  # makes `3 * x + 7 == 8` true of `x == 0`), a `cast` is not (a case-insensitive
  # comparison must stay case-insensitive), and a `concat` is not injective.
  @exact [:rename, :decode, :negate]

  @spec plan(Lens.t(), :== | :!= | :in, term()) :: {:ok, atom(), term()} | :error
  def plan(
        %Lens{combinator: combinator, writes: [{column, backward}]} = lens,
        operator,
        literals
      )
      when combinator in @exact and operator in [:==, :!=, :in] do
    if rewritable?(combinator, operator, backward) do
      case literals do
        values when is_list(values) ->
          with {:ok, encoded} <- encode_all(lens, column, values), do: {:ok, column, encoded}

        value ->
          with {:ok, [encoded]} <- encode_all(lens, column, [value]),
               do: {:ok, column, encoded}
      end
    else
      :error
    end
  end

  def plan(_lens, _operator, _literals), do: :error

  # A decode's `!=` is never exact (see the moduledoc), and a decode is exact for the
  # other two only when its modern values are pairwise distinct and its legacy values
  # are too. The pairs, `{modern, legacy}`, are read from the reverse expression, which
  # is the table `encode_all/3` searches.
  defp rewritable?(:decode, :!=, _backward), do: false

  defp rewritable?(:decode, _operator, %{args: [_subject, pairs, _default]}),
    do: distinct_modern?(pairs) and distinct_legacy?(pairs)

  defp rewritable?(_combinator, _operator, _backward), do: true

  defp distinct_modern?([]), do: true

  defp distinct_modern?([{modern, _legacy} | rest]),
    do: not modern_in?(rest, modern) and distinct_modern?(rest)

  defp modern_in?([], _modern), do: false

  defp modern_in?([{other, _legacy} | rest], modern),
    do: other == modern or modern_in?(rest, modern)

  defp distinct_legacy?([]), do: true

  defp distinct_legacy?([{_modern, legacy} | rest]),
    do: not legacy_in?(rest, legacy) and distinct_legacy?(rest)

  defp legacy_in?([], _legacy), do: false

  defp legacy_in?([{_modern, other} | rest], legacy),
    do: other == legacy or legacy_in?(rest, legacy)

  # Each literal is put through the lens; the first that is `nil` or has no source value
  # makes the whole answer `:error`. The write expressions of the exact combinators never
  # read the clock; `now: nil` keeps `put` from asking for it, so the answer depends on
  # the lens and the literal alone.
  defp encode_all(_lens, _column, []), do: {:ok, []}
  defp encode_all(_lens, _column, [nil | _rest]), do: :error

  defp encode_all(lens, column, [value | rest]) do
    case Eval.put(lens, %{lens.attribute => value}, now: nil) do
      {:ok, [{^column, encoded}]} when not is_nil(encoded) ->
        with {:ok, encoded_rest} <- encode_all(lens, column, rest),
             do: {:ok, [encoded | encoded_rest]}

      _ ->
        :error
    end
  end
end

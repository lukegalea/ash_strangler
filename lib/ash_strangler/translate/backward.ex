# SPDX-FileCopyrightText: 2026 Luke Galea
#
# SPDX-License-Identifier: MIT

defmodule AshStrangler.Translate.Backward do
  @moduledoc """
  The pure half of `AshStrangler.Translate`'s backward rewrite: which lenses
  admit it, and what a literal becomes when it is put through the lens.

  `plan/2` takes a lens and the literal (or a list of literals, for `in`) a
  façade comparison holds, and answers `{:ok, column, encoded}` — compare the
  source `column` with `encoded` instead — or `:error` when the comparison must
  stay whole and forward substitution translates it. It reads no Ash filter and
  no resource: `Translate` does the walking, the literal check and the
  hydration around it.
  """

  alias AshStrangler.{Eval, Lens}

  # The combinators whose reverse is exact for a comparison with a literal: a
  # rename, a decode table and a negation. An `affine` is not (integer division
  # makes `3 * x + 7 == 8` true of `x == 0`), a `cast` is not (a case-insensitive
  # comparison must stay case-insensitive), and a `concat` is not injective.
  @exact [:rename, :decode, :negate]

  @spec plan(Lens.t(), term()) :: {:ok, atom(), term()} | :error
  def plan(%Lens{combinator: combinator, writes: [{column, _backward}]} = lens, literals)
      when combinator in @exact do
    case literals do
      values when is_list(values) ->
        with {:ok, encoded} <- encode_all(lens, column, values), do: {:ok, column, encoded}

      value ->
        with {:ok, [encoded]} <- encode_all(lens, column, [value]), do: {:ok, column, encoded}
    end
  end

  def plan(_lens, _literals), do: :error

  defp encode_all(lens, column, values) do
    values
    |> Enum.reduce_while({:ok, []}, fn
      nil, _acc ->
        {:halt, :error}

      value, {:ok, acc} ->
        # The write expressions of the exact combinators never read the clock; `now: nil`
        # keeps `put` from asking for it, so the answer depends on the lens and the
        # literal alone.
        case Eval.put(lens, %{lens.attribute => value}, now: nil) do
          {:ok, [{^column, encoded}]} when not is_nil(encoded) -> {:cont, {:ok, [encoded | acc]}}
          _ -> {:halt, :error}
        end
    end)
    |> case do
      {:ok, acc} -> {:ok, Enum.reverse(acc)}
      :error -> :error
    end
  end
end

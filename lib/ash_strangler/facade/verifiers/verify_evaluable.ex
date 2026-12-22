# SPDX-FileCopyrightText: 2026 Luke Galea
#
# SPDX-License-Identifier: MIT

defmodule AshStrangler.Facade.Verifiers.VerifyEvaluable do
  @moduledoc """
  Every attribute of a facade is one `AshStrangler.Eval` can run.

  A read builds each record by evaluating every attribute's lens over the source row
  (`AshStrangler.Facade.Record.facade_values/3`), and a write returns the record the same way. A
  lens holding a node outside the evaluable set (a `fragment`, an `exists`, a reference through a
  relationship, an extension column) compiles, and then every read that returns a row raises
  `AshStrangler.Eval.Unsupported`. This refuses it at compile time, naming the attribute and the
  node, so a facade that cannot be read cannot be declared.

  A source attribute the facade does not expose (`hide`, `defer`) has no lens, so it is not
  checked. Expose the value a `fragment` or `exists` computes some other way: a calculation or
  aggregate of the source, mapped with `map ..., from: :name`.
  """

  use Spark.Dsl.Verifier

  alias AshStrangler.{Eval, Facade.Info}
  alias Spark.Dsl.Verifier

  @impl true
  def verify(dsl) do
    case safe_lenses(dsl) do
      # VerifySource refuses the lens first.
      :unbuilt ->
        :ok

      lenses ->
        lenses
        |> Enum.sort_by(&elem(&1, 0))
        |> Enum.flat_map(fn {attribute, lens} ->
          Enum.map(Eval.unevaluable(lens), &{attribute, &1})
        end)
        |> case do
          [] ->
            :ok

          [{attribute, node} | _] ->
            {:error,
             Spark.Error.DslError.exception(
               module: Verifier.get_persisted(dsl, :module),
               path: [:facade, attribute],
               message:
                 "facade attribute #{inspect(attribute)} reads #{node}, which " <>
                   "AshStrangler.Eval does not evaluate: every read that returns a row would " <>
                   "raise. Map a calculation or aggregate of the source instead"
             )}
        end
    end
  end

  defp safe_lenses(dsl) do
    Info.lenses(dsl)
  rescue
    ArgumentError -> :unbuilt
  end
end

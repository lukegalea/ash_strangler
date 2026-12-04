# SPDX-FileCopyrightText: 2026 Luke Galea
#
# SPDX-License-Identifier: MIT

defmodule AshStrangler.Facade.Verifiers.VerifyCollapseClauses do
  @moduledoc """
  A facade's `collapse` declares each value once, or as an `{:extension, _}`
  state followed by a legacy-encoded clause, and no `{:extension, _}` state
  below a `when:` guard: the rules
  `AshStrangler.Verifiers.VerifyCollapseRepresentation` holds every collapse
  to across its clauses. A write takes the first clause of a value, so a later
  one would never take effect, and the read tries the clauses in declared
  order.
  """

  use Spark.Dsl.Verifier

  alias AshStrangler.Collapse
  alias AshStrangler.Facade.Info
  alias AshStrangler.Verifiers.VerifyCollapseRepresentation
  alias Spark.Dsl.Verifier

  @impl true
  def verify(dsl) do
    dsl
    |> Info.entries()
    |> Enum.filter(&is_struct(&1, Collapse))
    |> Enum.flat_map(&VerifyCollapseRepresentation.table_errors/1)
    |> case do
      [] ->
        :ok

      [message | _] ->
        {:error,
         Spark.Error.DslError.exception(
           module: Verifier.get_persisted(dsl, :module),
           path: [:facade, :collapse],
           message: message
         )}
    end
  end
end

# SPDX-FileCopyrightText: 2026 Luke Galea
#
# SPDX-License-Identifier: MIT

defmodule AshStrangler.Facade.Verifiers.VerifyPublic do
  @moduledoc """
  A facade attribute is no more public than what its lens reads.

  A public attribute is one a caller may filter and sort on, and one the
  public interfaces show (`Ash.Query.filter_input/2`, `sort_input/2`, the
  API extensions). A facade attribute whose lens reads a private source
  attribute, calculation or aggregate would offer through the facade what the
  source keeps out of those interfaces, so a public facade attribute over a
  private source field is refused, naming both. The other direction is
  allowed: a facade may keep private a field its source shows.

  Only fields of the source itself are compared, as `VerifySensitive` does; a
  field read across a relationship is the related resource's to decide.
  """

  use Spark.Dsl.Verifier

  alias AshStrangler.Facade.Info
  alias Spark.Dsl.Verifier

  @impl true
  def verify(dsl) do
    facade = Verifier.get_persisted(dsl, :module)
    source = Info.source(dsl)

    case safe_lenses(dsl) do
      :unbuilt ->
        # VerifySource refuses the lens first; nothing to add here.
        :ok

      lenses ->
        dsl
        |> Ash.Resource.Info.attributes()
        |> Enum.filter(& &1.public?)
        |> Enum.flat_map(&problems(&1, Map.get(lenses, &1.name), source))
        |> case do
          [] ->
            :ok

          problems ->
            {:error,
             Spark.Error.DslError.exception(
               module: facade,
               path: [:facade],
               message:
                 "A facade attribute is no more public than the source fields it reads.\n\n" <>
                   Enum.map_join(problems, "\n", &"  * #{&1}")
             )}
        end
    end
  end

  defp safe_lenses(dsl) do
    Info.lenses(dsl)
  rescue
    ArgumentError -> :unbuilt
  end

  defp problems(_facade_attribute, nil, _source), do: []

  defp problems(facade_attribute, lens, source) do
    case private_sources(lens, source) do
      [] ->
        []

      private ->
        [
          "#{inspect(facade_attribute.name)} is `public? true` but reads " <>
            "#{Enum.map_join(private, ", ", &inspect/1)}, private on #{inspect(source)}. " <>
            "Declare #{inspect(facade_attribute.name)} `public? false`, or make the source " <>
            "field public there."
        ]
    end
  end

  defp private_sources(lens, source) do
    lens.sources
    |> Enum.filter(&match?({[], _}, &1))
    |> Enum.map(&elem(&1, 1))
    |> Enum.uniq()
    |> Enum.filter(fn name ->
      case Ash.Resource.Info.field(source, name) do
        nil -> false
        field -> !Map.get(field, :public?, false)
      end
    end)
  end
end

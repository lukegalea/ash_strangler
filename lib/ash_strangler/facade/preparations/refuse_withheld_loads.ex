# SPDX-FileCopyrightText: 2026 Luke Galea
#
# SPDX-License-Identifier: MIT

defmodule AshStrangler.Facade.Preparations.RefuseWithheldLoads do
  @moduledoc """
  A calculation or aggregate loaded on a facade read, over a facade attribute
  the caller may not read, is refused, naming both.

  Such a load is computed over the facade record after the read, where the
  withheld value is a `%Ash.ForbiddenField{}`: it would come back `nil`,
  which reads as an answer, where a source that guards the column refuses the
  same question. The check is the one a facade sort makes: an attribute is
  withheld when the caller may not see a source field its lens reads
  (`Ash.can_see_fields?/3` on the source's read action). With `authorize?
  false` nothing is withheld.

  It runs when the read is prepared, and again as a `before_transaction` hook
  for a load added after `Ash.Query.for_read/4`. Installed on every facade by
  `AshStrangler.Facade.Transformers.AddReadAndWrites`, as part of the facade's
  read rather than as a rule of its own: it refuses only what the source's
  field policies already withhold.
  """

  use Ash.Resource.Preparation

  alias Ash.Error.Query.InvalidQuery
  alias AshStrangler.Facade.Info

  # It reads the query and the actor, never the clock.
  @impl true
  def temporal_safe?(_opts), do: true

  @impl true
  def prepare(query, _opts, context) do
    if Map.get(context, :authorize?, false) do
      actor = Map.get(context, :actor)

      case refuse(query, actor) do
        {:error, error} -> Ash.Query.add_error(query, error)
        query -> Ash.Query.before_transaction(query, &refuse(&1, actor))
      end
    else
      query
    end
  end

  @doc false
  @spec refuse(Ash.Query.t(), term()) :: Ash.Query.t() | {:error, term()}
  def refuse(%Ash.Query{resource: facade} = query, actor) do
    source = Info.source(facade)
    lenses = Info.lenses(facade)
    loads = Map.values(query.calculations) ++ Map.values(query.aggregates)

    Enum.find_value(loads, query, fn load ->
      case Enum.find(attributes_read(load, facade), &withheld?(&1, facade, source, lenses, actor)) do
        nil -> nil
        attribute -> {:error, refusal(load, attribute)}
      end
    end)
  end

  defp withheld?(attribute, facade, source, lenses, actor) do
    fields =
      lenses
      |> Map.take([attribute])
      |> Map.values()
      |> Info.source_attributes()
      |> Enum.to_list()

    fields != [] and !Ash.can_see_fields?({source, Info.read_action(facade)}, actor, fields)
  end

  defp refusal(load, attribute) do
    InvalidQuery.exception(
      field: attribute,
      value: load.name,
      message:
        "#{inspect(load.name)} reads #{inspect(attribute)}, which is withheld from the caller: " <>
          "a value computed from it is refused, as the source refuses it."
    )
  end

  # The facade attributes a load reads: the references in an expression
  # (through any calculation it names), and the fields Ash resolved for a
  # module calculation.
  defp attributes_read(load, facade) do
    load
    |> parts()
    |> Enum.flat_map(&references(&1, facade))
    |> Enum.uniq()
  end

  defp parts(%Ash.Query.Calculation{} = calculation) do
    expression =
      if calculation.module == Ash.Resource.Calculation.Expression,
        do: [calculation.opts[:expr]],
        else: []

    expression ++ List.wrap(calculation.select) ++ List.wrap(calculation.required_loads)
  end

  defp parts(%Ash.Query.Aggregate{} = aggregate),
    do: [aggregate.field, aggregate.query && aggregate.query.filter]

  defp references(name, facade) when is_atom(name) and not is_nil(name) do
    case Ash.Resource.Info.field(facade, name) do
      %Ash.Resource.Attribute{} -> [name]
      %Ash.Resource.Calculation{} = calculation -> references(calculation, facade)
      _ -> []
    end
  end

  defp references(%Ash.Query.Ref{relationship_path: [], attribute: attribute}, facade),
    do: references(attribute, facade)

  defp references(%Ash.Query.Ref{}, _facade), do: []

  defp references(%Ash.Resource.Attribute{name: name}, facade), do: references(name, facade)

  defp references(
         %Ash.Resource.Calculation{calculation: {Ash.Resource.Calculation.Expression, opts}},
         facade
       ),
       do: references(opts[:expr], facade)

  defp references(%Ash.Query.Calculation{} = calculation, facade),
    do: calculation |> parts() |> Enum.flat_map(&references(&1, facade))

  defp references(%_{} = struct, facade),
    do: struct |> Map.from_struct() |> Map.values() |> references(facade)

  defp references(list, facade) when is_list(list),
    do: Enum.flat_map(list, &references(&1, facade))

  defp references(tuple, facade) when is_tuple(tuple),
    do: tuple |> Tuple.to_list() |> references(facade)

  defp references(map, facade) when is_map(map),
    do: map |> Map.values() |> references(facade)

  defp references(_other, _facade), do: []
end

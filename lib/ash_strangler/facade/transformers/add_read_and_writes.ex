# SPDX-FileCopyrightText: 2026 Luke Galea
#
# SPDX-License-Identifier: MIT

defmodule AshStrangler.Facade.Transformers.AddReadAndWrites do
  @moduledoc """
  Adds the actions a facade needs and may not write by hand.

  A manual read `:read`, primary, running `AshStrangler.Facade.Read` — the one
  read action a facade is allowed to declare — when the facade declares none.
  And one generic action per `write`, taking the facade primary key plus one
  argument per accepted attribute, returning the facade record; and one per
  `route`, taking the primary key, the routed attribute and every argument its
  writes accept, each optional, since the write the value picks decides which
  it needs. The generic
  actions are declared here rather than left to the user because they are
  derived from the `write` entities, like everything else on a facade: nothing
  is kept in sync by hand.
  """

  use Spark.Dsl.Transformer

  alias Ash.Resource.Actions.{Action, Argument}
  alias Spark.Dsl.Transformer

  @impl true
  def transform(dsl) do
    facade = Transformer.get_persisted(dsl, :module)

    dsl =
      if any_read?(dsl) do
        dsl
      else
        Transformer.add_entity(dsl, [:actions], read_action(), type: :append)
      end

    # Every read refuses a load computed from an attribute the caller may not
    # read (`AshStrangler.Facade.Preparations.RefuseWithheldLoads`).
    dsl =
      Transformer.add_entity(
        dsl,
        [:preparations],
        %Ash.Resource.Preparation{
          preparation: {AshStrangler.Facade.Preparations.RefuseWithheldLoads, []},
          on: [:read],
          where: []
        },
        type: :append
      )

    writes = AshStrangler.Facade.Info.writes(dsl)

    dsl =
      Enum.reduce(writes, dsl, fn write, dsl ->
        Transformer.add_entity(dsl, [:actions], generic_action(write, facade, dsl), type: :append)
      end)

    AshStrangler.Facade.Info.routes(dsl)
    |> Enum.reduce(dsl, fn route, dsl ->
      Transformer.add_entity(dsl, [:actions], route_action(route, writes, facade, dsl),
        type: :append
      )
    end)
    |> then(&{:ok, &1})
  end

  # Any read at all suppresses the generated one; `VerifyOwnShape` refuses a
  # read that is not the facade's manual read, so the only way through is to
  # declare it with `manual AshStrangler.Facade.Read` yourself.
  defp any_read?(dsl) do
    dsl
    |> Transformer.get_entities([:actions])
    |> Enum.any?(&(&1.type == :read))
  end

  # Built through the DSL, so every option the read schema defaults (`get?`,
  # `filter`, `timeout`, ...) holds its default, as on a read written by hand;
  # a bare struct leaves them nil. Pagination is a nested entity, set after.
  defp read_action do
    Ash.Resource.Dsl
    |> Transformer.build_entity!([:actions], :read,
      name: :read,
      primary?: true,
      # A tuple, as the DSL's own `manual` transform normalises to.
      manual: {AshStrangler.Facade.Read, []}
    )
    |> Map.put(
      # Offset pagination only: a manual read hands rows back, and Ash reports
      # no count for one. Keyset cursors are not translated, so they are not
      # offered here either.
      :pagination,
      %Ash.Resource.Actions.Read.Pagination{
        offset?: true,
        keyset?: false,
        countable: false
      }
    )
  end

  defp generic_action(write, facade, dsl) do
    %Action{
      name: write.name,
      returns: Ash.Type.Struct,
      constraints: [instance_of: facade],
      run: {AshStrangler.Facade.Write, []},
      arguments: arguments(write, dsl)
    }
  end

  defp route_action(route, writes, facade, dsl) do
    routed = Enum.filter(writes, &(&1.name in route.writes))

    accepts =
      routed
      |> Enum.flat_map(& &1.accepts)
      |> Enum.uniq()
      # A routed attribute is the route's own argument, never an accepted one.
      |> Enum.reject(&(&1 == route.attribute))

    attributes = attribute_map(dsl)

    %Action{
      name: route.name,
      returns: Ash.Type.Struct,
      constraints: [instance_of: facade],
      run: {AshStrangler.Facade.Write, []},
      arguments:
        id_argument(attributes, primary_key(attributes)) ++
          routed_argument(attributes, route.attribute) ++
          Enum.map(accepts, &argument(Map.fetch!(attributes, &1), true))
    }
  end

  # `VerifyWrites` names a route over an attribute the facade lacks; until it
  # does, the action takes no argument for it.
  defp routed_argument(attributes, name) do
    case Map.fetch(attributes, name) do
      {:ok, attribute} -> [argument(attribute, false)]
      :error -> []
    end
  end

  defp argument(attribute, allow_nil?) do
    %Argument{
      name: attribute.name,
      type: attribute.type,
      constraints: attribute.constraints,
      allow_nil?: allow_nil?,
      sensitive?: attribute.sensitive?
    }
  end

  defp attribute_map(dsl) do
    dsl
    |> Ash.Resource.Info.attributes()
    |> Map.new(&{&1.name, &1})
  end

  defp primary_key(attributes) do
    attributes
    |> Map.values()
    |> Enum.filter(& &1.primary_key?)
    |> Enum.map(& &1.name)
  end

  # The `id` argument is the facade primary key — a facade with a composite key
  # is refused by `VerifyWrites`, so there is exactly one — and one argument per
  # `accepts:` attribute, typed as that attribute is. A facade with no primary
  # key gets no arguments and lets the verifier name the problem, rather than
  # crashing here with an argument the declaration cannot read. Everything is
  # read off the `dsl` state, never off the half-compiled module: the module's
  # config is exactly what this transformer is in the middle of writing.
  defp arguments(write, dsl) do
    attributes =
      dsl
      |> Ash.Resource.Info.attributes()
      |> Map.new(&{&1.name, &1})

    primary_key =
      attributes
      |> Map.values()
      |> Enum.filter(& &1.primary_key?)
      |> Enum.map(& &1.name)

    id_argument(attributes, primary_key) ++
      Enum.map(write.accepts, fn name ->
        attribute = Map.fetch!(attributes, name)

        %Argument{
          name: attribute.name,
          type: attribute.type,
          constraints: attribute.constraints,
          allow_nil?: attribute.allow_nil?,
          sensitive?: attribute.sensitive?
        }
      end)
  end

  defp id_argument(_attributes, []), do: []

  defp id_argument(attributes, [attribute_name]) do
    attribute = Map.fetch!(attributes, attribute_name)

    [%Argument{name: attribute.name, type: attribute.type, allow_nil?: false}]
  end

  # A composite primary key is refused later; taking the first attribute here
  # keeps the transformer total so the refusal is the only error reported.
  defp id_argument(attributes, [attribute_name | _]),
    do: id_argument(attributes, [attribute_name])
end

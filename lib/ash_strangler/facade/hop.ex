# SPDX-FileCopyrightText: 2026 Luke Galea
#
# SPDX-License-Identifier: MIT

defmodule AshStrangler.Facade.Hop do
  @moduledoc """
  One hop of a lineage chain that starts at a facade, a strangled resource or
  an owned resource.

      %Hop{
        kind: :facade,
        resource: MyApp.WorkItem,
        source: MyApp.Task,
        dataset: nil,
        relation: nil,
        mapping_version: "...",
        edges: [...]
      }

  A facade has no storage of its own, so a facade hop carries no dataset: the
  rows live on the source, and the chain continues there. A `:strangled` hop
  carries the dataset of the source's legacy relation; an `:owned` hop, the
  dataset of the resource's own table. Walking the chain reads one hop at a
  time — no hop has to trust the description of the one above it.

  `dataset` reads the repo's configuration, so it holds the host, port and
  database of one deployment. `relation` is
  `%{repo: module, schema: String.t(), table: String.t()}`, read from the
  declarations alone, so it can be written to a file generated from code and
  compared across machines. A facade hop has neither.

  `edges` are `AshStrangler.Lineage.Edge` structs, classified by the same code
  that draws a strangled mapping, so one lens reads the same way in both graphs.
  """

  alias AshStrangler.{Facade.Info, Lineage, MappingVersion}

  defstruct [:kind, :resource, :source, :dataset, :relation, :mapping_version, :edges]

  @type kind :: :facade | :strangled | :owned

  @type dataset :: %{namespace: String.t(), name: String.t()} | nil

  @typedoc """
  The repo module, schema and table a hop's rows live in, as declared. Holds no
  host, port or database: the same code gives the same value on every machine.
  """
  @type relation :: %{repo: module(), schema: String.t(), table: String.t()} | nil

  @type reason ::
          {:not_a_resource, term()}
          | {:no_hop_source, module()}
          | {:incomplete_relation, module(), :repo | :table | :schema}

  @type t :: %__MODULE__{
          kind: kind(),
          resource: Ash.Resource.t(),
          source: Ash.Resource.t() | nil,
          dataset: dataset(),
          relation: relation(),
          mapping_version: String.t() | nil,
          edges: [Lineage.Edge.t()]
        }

  @doc """
  The chain from `resource` down.

  `resource` is a facade, a strangled resource or an owned resource, and the
  chain starts at it:

    * a facade adds a `:facade` hop, then continues at its source;
    * a strangled resource is one `:strangled` hop;
    * an owned resource, one with a Postgres data layer and no strangler
      declaration, is one `:owned` hop.

  The chain of a strangled or owned resource is the tail of the chain of a
  facade over it. Hops read compiled modules: a lens needs the source's fields,
  and a dataset needs the repo's configuration. A `relation` does not: it is
  read from declarations only.

  Anything else returns an error tuple, never a guessed hop and never a raise:

    * `{:error, {:not_a_resource, term}}`
    * `{:error, {:no_hop_source, resource}}` — a resource that is neither a
      facade nor strangled nor Postgres-backed
    * `{:error, {:incomplete_relation, resource, gap}}` — a resource whose
      Postgres declaration lacks its `:repo` or `:table`, or whose declared
      `:schema` is empty (an undeclared schema is `"public"`)

  A facade over a source that does not declare its storage (an ETS resource,
  say) still ends in an `:owned` hop with no dataset and no relation, as it
  always has.
  """
  @spec chain(Ash.Resource.t()) :: [t()] | {:error, reason()}
  def chain(resource) when is_atom(resource) and not is_nil(resource) do
    cond do
      not resource?(resource) -> {:error, {:not_a_resource, resource}}
      Info.source(resource) -> chain_from_facade(resource)
      AshStrangler.Info.strangled?(resource) -> with_hop(strangled_hop(resource))
      postgres_backed?(resource) -> with_hop(owned_hop(resource))
      true -> {:error, {:no_hop_source, resource}}
    end
  end

  def chain(other), do: {:error, {:not_a_resource, other}}

  defp with_hop({:ok, hop}), do: [hop]
  defp with_hop({:error, _} = error), do: error

  defp resource?(module) do
    Code.ensure_loaded?(module) and Ash.Resource.Info.resource?(module)
  end

  defp chain_from_facade(facade) do
    source = Info.source(facade)

    hop = %__MODULE__{
      kind: :facade,
      resource: facade,
      source: source,
      dataset: nil,
      relation: nil,
      mapping_version: Info.mapping_version(facade),
      edges: Info.hop_edges(facade, source, Map.values(Info.lenses(facade)))
    }

    with {:ok, rest} <- continue(source), do: [hop | rest]
  end

  defp continue(source) do
    cond do
      source == nil ->
        {:ok, []}

      Info.source(source) ->
        case chain_from_facade(source) do
          {:error, _} = error -> error
          hops -> {:ok, hops}
        end

      AshStrangler.Info.strangled?(source) ->
        with {:ok, hop} <- strangled_hop(source), do: {:ok, [hop]}

      true ->
        with {:ok, hop} <- owned_hop(source), do: {:ok, [hop]}
    end
  end

  defp strangled_hop(resource) do
    twin = AshStrangler.Info.twin(resource)

    with {:ok, relation} <- hop_relation(twin) do
      {:ok,
       %__MODULE__{
         kind: :strangled,
         resource: resource,
         source: twin,
         dataset: dataset(twin),
         relation: relation,
         mapping_version: MappingVersion.hash(resource),
         edges: edges_of_strangled(resource)
       }}
    end
  end

  # A hop over storage that is not Postgres has no relation, as it has no dataset.
  defp hop_relation(resource) do
    case relation(resource) do
      nil -> {:ok, nil}
      result -> result
    end
  end

  defp owned_hop(resource) do
    with {:ok, relation} <- hop_relation(resource) do
      {:ok,
       %__MODULE__{
         kind: :owned,
         resource: resource,
         source: nil,
         dataset: dataset(resource),
         relation: relation,
         mapping_version: nil,
         edges: []
       }}
    end
  end

  defp edges_of_strangled(resource) do
    {_nodes, edges} = Lineage.for_resource(resource)
    edges
  end

  @doc """
  The relation the rows live in, read from the resource's declarations only:
  `{:ok, %{repo: module, schema: String.t(), table: String.t()}}`.

  Nothing is read from the repo's configuration, so the answer holds no host,
  port or database and is the same on every machine. A schema the resource does
  not declare is `"public"`. `nil` over anything that is not Postgres-backed;
  `{:error, {:incomplete_relation, resource, gap}}` when the declaration lacks
  its `:repo` or `:table`, or declares an empty `:schema`.
  """
  @spec relation(Ash.Resource.t()) ::
          {:ok, relation()} | nil | {:error, {:incomplete_relation, module(), atom()}}
  def relation(resource) do
    if postgres_backed?(resource), do: declared_relation(resource), else: nil
  end

  defp declared_relation(resource) do
    repo = AshPostgres.DataLayer.Info.repo(resource)
    table = AshPostgres.DataLayer.Info.table(resource)
    schema = AshPostgres.DataLayer.Info.schema(resource)

    cond do
      not (is_atom(repo) and not is_nil(repo)) ->
        {:error, {:incomplete_relation, resource, :repo}}

      not (is_binary(table) and table != "") ->
        {:error, {:incomplete_relation, resource, :table}}

      not (is_nil(schema) or (is_binary(schema) and schema != "")) ->
        {:error, {:incomplete_relation, resource, :schema}}

      true ->
        {:ok, %{repo: repo, schema: schema || "public", table: table}}
    end
  end

  @doc "The dataset the rows physically live in, or `nil` over anything else."
  @spec dataset(Ash.Resource.t()) :: dataset()
  def dataset(resource) do
    if postgres_backed?(resource), do: postgres_dataset(resource), else: nil
  end

  defp postgres_backed?(resource) do
    Code.ensure_loaded?(AshPostgres.DataLayer) and
      Ash.Resource.Info.data_layer(resource) == AshPostgres.DataLayer
  end

  defp postgres_dataset(resource) do
    repo = AshPostgres.DataLayer.Info.repo(resource)
    config = repo.config()
    schema = AshPostgres.DataLayer.Info.schema(resource) || config[:schema] || "public"

    %{
      namespace: "postgres://#{config[:hostname]}:#{config[:port]}",
      name: "#{config[:database]}.#{schema}.#{AshPostgres.DataLayer.Info.table(resource)}"
    }
  end
end

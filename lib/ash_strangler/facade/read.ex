# SPDX-FileCopyrightText: 2026 Luke Galea
#
# SPDX-License-Identifier: MIT

defmodule AshStrangler.Facade.Read do
  @moduledoc """
  The manual read behind every facade: it calls the source's read action, as
  the caller.

  ## What travels, and what refuses

  The caller's `actor`, `tenant`, `authorize?` and `as_of` all travel: the
  source's policies and field policies decide, because a facade declares no
  rule about who may see anything. The whole `query.filter` travels too — the
  policy filter included, since Ash calls a manual read even when the policy
  filter is `false` — translated by `AshStrangler.Translate.filter/3`; the
  sort by `Translate.sort/2`; `limit` and `offset` are passed. A translation
  error is returned as an error, never ignored: dropping a filter widens the
  result.

  The filter travels **as the caller's input**: its references are marked
  `input? true` on the source, so the source's own field policies redact it
  the way they redact any caller-supplied filter.

  A filter or a sort on a facade attribute whose lens reads a column the
  caller may not read is refused, with an `Ash.Error.Forbidden.ForbiddenField`
  naming the facade attribute. A filter on a withheld value is a question
  about it: answered, it comes back empty, or (`is_nil/1` over a value
  redacted to nil) with every row, and either reads as an answer. A sort is
  reading an order, and an order the caller cannot see is a leak, not a
  convenience. `Ash.read_one/2` and `Ash.first/3` run the same read, so they
  are refused the same way rather than returning a row or a placeholder.

  ## Two refusals of the read itself

  * **No tenant, no read.** A source with a multitenancy strategy refuses a
    tenant-less call — for a person and for a system actor alike. A `global?
    true` attribute-tenant source would otherwise read every tenant's rows.
  * **`as_of` is read-only where time exists.** Over a temporal source it is
    forwarded, and the rows come back as of that instant. A facade has the
    time of its own source, so a facade over a facade over a temporal source
    forwards it hop by hop (`AshStrangler.Facade.Info.temporal?/1`). Over a
    source with no time, a read that carries `as_of` is refused, never
    dropped: a caller asking for history is asking a question this facade
    cannot answer.

  ## What a read gives back

  Each facade attribute is evaluated with `AshStrangler.Eval.forward/3` over
  the values the source returned. The forward lens is deliberately NOT a
  source calculation: Ash applies no field policy to a column an expression
  reads, so computing there would bypass the source's decisions. A forbidden
  source value becomes a `%Ash.ForbiddenField{}` named for the facade
  attribute — never a value computed from one.

  Ash returns no count for a manual read, and keyset pagination is not
  translated (offset only). The source row's primary key is kept as the
  record's `:source` metadata.
  """

  use Ash.Resource.ManualRead

  alias Ash.Error.Forbidden.ForbiddenField
  alias Ash.Error.Invalid.TenantRequired
  alias Ash.Error.Query.InvalidQuery
  alias AshStrangler.{Facade.Info, Facade.Record, Translate}

  @impl true
  def read(query, _data_layer_query, _opts, context) do
    facade = query.resource
    source = Info.source(facade)
    lenses = Info.lenses(facade)

    with :ok <- tenant_required!(source, query.tenant, facade),
         :ok <- refuse_as_of(source, query.as_of),
         {:ok, filter} <- Translate.filter(lenses, query.filter, source),
         {:ok, sort} <- Translate.sort(lenses, query.sort),
         :ok <- readable!(facade, filtered(query.filter), context),
         :ok <- readable!(facade, sorted(query.sort), context) do
      facade_query = query
      sorted = Enum.zip(query.sort, sort)

      source
      |> Ash.Query.for_read(Info.read_action(facade), %{}, source_opts(context, query.tenant))
      |> apply_filter(filter)
      |> apply_sort(sorted, facade)
      |> apply_window(facade_query)
      |> load_read_fields(lenses, source)
      |> maybe_as_of(source, query.as_of)
      |> Ash.read(source_opts(context, query.tenant))
      |> case do
        {:ok, rows} -> {:ok, Enum.map(rows, &Record.record(&1, facade, lenses, source))}
        {:ok, rows, _extra} -> {:ok, Enum.map(rows, &Record.record(&1, facade, lenses, source))}
        {:error, error} -> {:error, error}
      end
    end
  end

  # The caller's options, mirrored — the same options go to the source query's
  # `for_read/4` and to `Ash.read/2`: passing `actor:` even as nil turns
  # authorization on, and passing neither `actor` nor `authorize?` runs the
  # source read by the authorization the facade's own domain resolved, which
  # `VerifyAuthorization` holds to be at least as strict as the source's
  # domain's.
  defp source_opts(context, tenant) do
    authorize? = context[:authorize?]

    [tenant: tenant] ++
      if(authorize? != nil || context[:actor], do: [actor: context[:actor]], else: []) ++
      if(authorize? != nil, do: [authorize?: authorize?], else: [])
  end

  # A `global? true` attribute-tenant source reads happily with no tenant —
  # that is what `global?` means — so the facade is the one place a
  # tenant-less call can still be caught, before it spans every tenant.
  defp tenant_required!(source, tenant, facade) do
    if Ash.Resource.Info.multitenancy_strategy(source) && is_nil(tenant) do
      {:error, TenantRequired.exception(resource: facade)}
    else
      :ok
    end
  end

  defp refuse_as_of(source, as_of) do
    if as_of && !Info.temporal?(source) do
      {:error,
       InvalidQuery.exception(
         field: :as_of,
         message:
           "#{inspect(source)} has no time to read as of: it is not a temporal resource, " <>
             "so `as_of` is refused rather than ignored."
       )}
    else
      :ok
    end
  end

  defp apply_filter(query, nil), do: query
  defp apply_filter(query, false), do: Ash.Query.do_filter(query, false)
  defp apply_filter(query, filter), do: Ash.Query.do_filter(query, caller_input(filter))

  # The facade's caller wrote this filter; on the source it is user input, so
  # the source's field policies may redact it.
  defp caller_input(filter) do
    Ash.Filter.map(filter, fn
      %Ash.Query.Ref{} = ref -> %{ref | input?: true}
      other -> other
    end)
  end

  # A rename sorts by the source column; any other lens sorts by its forward
  # expression, which cannot go into `Ash.Query.sort` directly — it becomes an
  # expression calculation, typed as the facade attribute it computes, and the
  # sort carries the calculation struct (a name alone would look it up in the
  # source's own fields).
  defp apply_sort(query, sorted, facade) do
    Enum.reduce(sorted, query, fn
      {{_attribute, _direction}, {column, direction}}, query when is_atom(column) ->
        Ash.Query.sort(query, [{column, direction}])

      {{attribute, _direction}, {expression, direction}}, query ->
        facade_attribute = Ash.Resource.Info.attribute(facade, attribute)

        case Ash.Query.Calculation.new(
               :"facade_sort_#{attribute}",
               Ash.Resource.Calculation.Expression,
               [expr: expression],
               facade_attribute.type,
               facade_attribute.constraints
             ) do
          {:ok, calculation} ->
            Ash.Query.sort(query, [{calculation, direction}])

          {:error, error} ->
            Ash.Query.add_error(query, :sort, error)
        end
    end)
  end

  defp apply_window(query, facade_query) do
    query =
      if facade_query.limit do
        Ash.Query.limit(query, facade_query.limit)
      else
        query
      end

    if facade_query.offset && facade_query.offset != 0 do
      Ash.Query.offset(query, facade_query.offset)
    else
      query
    end
  end

  # Attributes come with the read; a calculation or aggregate a lens reads has
  # to be asked for, or the source row has no value to put through the lens.
  defp load_read_fields(query, lenses, source) do
    Enum.reduce(Record.load_fields(lenses, source), query, &Ash.Query.load(&2, &1))
  end

  defp maybe_as_of(query, source, as_of) do
    if as_of && Info.temporal?(source) do
      Ash.Query.as_of(query, as_of)
    else
      query
    end
  end

  # The facade attributes a filter names. Translation has already refused a
  # reference through a relationship, so only the facade's own are left.
  defp filtered(nil), do: []
  defp filtered(%Ash.Filter{expression: expression}), do: filtered(expression)

  defp filtered(expression) do
    expression
    |> Ash.Filter.list_refs()
    |> Enum.filter(&(&1.relationship_path == []))
    |> Enum.map(&field_name(&1.attribute))
    |> Enum.uniq()
  end

  defp sorted(sort), do: Enum.map(sort || [], &field_name(elem(&1, 0)))

  defp field_name(%{name: name}), do: name
  defp field_name(name), do: name

  # A filter or sort over a facade attribute asks a question of the source
  # fields its lens reads; a field the caller may not read is a question they
  # may not ask. Only the caller who asked to be authorized is refused: with
  # `authorize? false` the source hides nothing.
  defp readable!(facade, attributes, context) do
    if context[:authorize?] do
      case Enum.find(attributes, &withheld?(facade, &1, context[:actor])) do
        nil -> :ok
        attribute -> {:error, ForbiddenField.exception(resource: facade, field: attribute)}
      end
    else
      :ok
    end
  end

  @doc false
  # Whether `actor` may not read a source field the lens of the facade
  # `attribute` reads (`Ash.can_see_fields?/3` on the source's read action).
  # An attribute that reads no source field (a constant, a key) withholds
  # nothing.
  @spec withheld?(Ash.Resource.t(), atom(), term()) :: boolean()
  def withheld?(facade, attribute, actor) do
    fields =
      facade
      |> Info.lenses()
      |> Map.take([attribute])
      |> Map.values()
      |> Info.source_attributes()
      |> Enum.to_list()

    fields != [] and
      !Ash.can_see_fields?({Info.source(facade), Info.read_action(facade)}, actor, fields)
  end
end

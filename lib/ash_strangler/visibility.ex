# SPDX-FileCopyrightText: 2026 Luke Galea
#
# SPDX-License-Identifier: MIT

defmodule AshStrangler.Visibility do
  @moduledoc """
  Whether a change one side of the migration made is visible yet to the other,
  read from the phase and, where a change travels, from its observer's receipt.

      defmodule MyApp.Visibility do
        use AshStrangler.Visibility,
          repo: MyApp.Repo,
          kinds: [
            contract: [resource: MyApp.Contract],
            account: [resource: MyApp.Account, observer: MyApp.AccountObserver]
          ]
      end

      MyApp.Visibility.visible(:main, :contract, contract, %{})
      #=> :visible

  The module defines `visible/4`, `kinds/0` and `explain/4`. `visible/4` answers
  `:visible`, `{:pending, stage}` or `{:error, reason}`, the shape of
  `AshJourneys.Probe`, so a host can name the module as a journey module's
  `probe:`. When `AshJourneys.Probe` is loaded the module also declares that
  behaviour. This package does not depend on ash_journeys.

  ## Two paths

    * **Shared rows.** A kind with no `observer:` whose resource is in
      `:read_from_legacy`, `:dual_write` or `:read_from_new` reads the same rows
      the other side writes, through the generated view. Nothing travels, so
      the answer is `:visible` on the first ask, with no query and no wait.
    * **Observed.** A kind with an `observer:` waits for the change to reach
      that observer: the change's ledger event (`legacy_change_events`), its
      observation (`strangler_observations`, for the resource, as
      `AshStrangler.Observation.Processor` writes it), and the observer's `ok`
      receipt (`strangler_receipts`, consumer named as the processor names it).
      The resource must have `ledger? true`.

  ## What it never says

  Missing or failed data is never `:visible`:

  | Situation | Answer |
  |---|---|
  | the kind is not configured | `{:error, {:unknown_kind, kind}}` |
  | no record was given | `{:error, :no_record}` |
  | the phase is absent, `:decommissioned` or anything else | `{:error, {:unknown_phase, phase}}` |
  | observed, but the resource has no ledger | `{:error, :no_ledger}` |
  | observed, a record with no primary key value | `{:error, {:no_key, attribute}}` |
  | observed, no ledger event for the record | `{:pending, :no_change}` |
  | observed, the event is not yet projected | `{:pending, :projecting}` |
  | observed, no receipt, or a receipt in `error` | `{:pending, :awaiting_receipt}` |
  | observed, the receipt is `quarantined` | `{:error, {:quarantined, last_error}}` |
  | observed, a query failed (a table is missing, say) | `{:error, {:query_failed, message}}` |
  | observed, the receipt is `ok` | `:visible` |
  | shared rows | `:visible` |

  A pending answer may change on the next ask; an error will not. A waiting
  caller (`AshJourneys.Probe.await/7`) asks again until its bound and then
  reports a timeout with the last stage, which is an errored step, never a
  pass.

  ## Which change

  The observed path waits for one change, named by its ledger event id. A
  kind's `change:` (a function of the record and the context, returning
  `{:ok, event_id}` or `:none`) names it. Without one, the change is the newest
  event (by `emitted_at`, then id) among the last `lookback` events (default
  500) on the resource's legacy relation whose key derives to the record's
  primary key, with the key derivation the processor uses. The answer is about
  that event only: an older event's `ok` receipt never answers for a newer one.
  Give `change:` when the journey knows the exact event, or when a write could
  still be committing as the probe asks.

  ## Options

    * `repo:` (required): the repo the ledger, observation and receipt tables
      are read through.
    * `kinds:` (required): kind name to options:
      * `resource:` (required): the strangled resource, or an
        `AshStrangler.Union`;
      * `observer:`: the observer module whose receipt makes the change visible.
        Its presence selects the observed path;
      * `phase:`: the phase to use instead of the one the resource declares;
      * `change:`: how to find the change, as above;
      * `lookback:`: how many recent events the default change lookup reads.

  `explain/4` returns what `visible/4` decided and why: `kind`, `app`, `phase`,
  `path` (`:shared` or `:observed`), `change_id`, `stage`, `answer`, and
  `latency_ms`, the time from the event's `emitted_at` to the `ok` receipt's
  `recorded_at` when the change is visible on the observed path (`nil`
  otherwise).
  """

  alias AshStrangler.{Info, KeyDerivation, Observation, Twin}

  @shared_phases [:read_from_legacy, :dual_write, :read_from_new]
  @kind_keys [:resource, :observer, :phase, :change, :lookback]
  @default_lookback 500

  @typedoc "What `visible/5` answers."
  @type answer :: :visible | {:pending, atom()} | {:error, term()}

  @doc false
  defmacro __using__(opts) do
    quote do
      if Code.ensure_loaded?(AshJourneys.Probe), do: @behaviour(AshJourneys.Probe)

      @doc false
      def __visibility__, do: AshStrangler.Visibility.config!(unquote(opts))

      @doc "Whether `record` is visible as `kind` to `app` (see `AshStrangler.Visibility`)."
      def visible(app, kind, record, context),
        do: AshStrangler.Visibility.visible(__visibility__(), app, kind, record, context)

      @doc "The kinds this module answers for."
      def kinds, do: AshStrangler.Visibility.kinds(__visibility__())

      @doc "What `visible/4` decided, and why (see `AshStrangler.Visibility`)."
      def explain(app, kind, record, context),
        do: AshStrangler.Visibility.explain(__visibility__(), app, kind, record, context)
    end
  end

  @doc """
  Checks the options a module gave `use AshStrangler.Visibility` and returns
  them as a map. Raises `ArgumentError` naming what is wrong.
  """
  @spec config!(keyword()) :: %{repo: module(), kinds: %{atom() => map()}}
  def config!(opts) when is_list(opts) do
    unknown = Keyword.keys(opts) -- [:repo, :kinds]
    unless unknown == [], do: raise(ArgumentError, "unknown options #{inspect(unknown)}")

    repo = Keyword.get(opts, :repo) || raise ArgumentError, "repo: is required"
    kinds = Keyword.get(opts, :kinds) || raise ArgumentError, "kinds: is required"

    %{
      repo: repo,
      kinds: Map.new(kinds, fn {kind, kind_opts} -> {kind, kind!(kind, kind_opts)} end)
    }
  end

  defp kind!(kind, opts) when is_atom(kind) and is_list(opts) do
    unknown = Keyword.keys(opts) -- @kind_keys

    unless unknown == [] do
      raise ArgumentError, "kind #{inspect(kind)}: unknown options #{inspect(unknown)}"
    end

    resource =
      Keyword.get(opts, :resource) ||
        raise ArgumentError, "kind #{inspect(kind)}: resource: is required"

    change = Keyword.get(opts, :change)

    unless is_nil(change) or is_function(change, 2) do
      raise ArgumentError, "kind #{inspect(kind)}: change: must be a function of two arguments"
    end

    %{
      resource: resource,
      observer: Keyword.get(opts, :observer),
      phase: Keyword.get(opts, :phase),
      change: change,
      lookback: Keyword.get(opts, :lookback, @default_lookback)
    }
  end

  defp kind!(kind, _opts),
    do: raise(ArgumentError, "kind #{inspect(kind)}: expected a keyword list of options")

  @doc "The kinds a configuration answers for."
  @spec kinds(map()) :: [atom()]
  def kinds(%{kinds: kinds}), do: kinds |> Map.keys() |> Enum.sort()

  @doc "Whether `record` is visible as `kind` to `app`, under `config` (see the moduledoc)."
  @spec visible(map(), atom(), atom(), term(), map()) :: answer()
  def visible(config, app, kind, record, context),
    do: explain(config, app, kind, record, context).answer

  @doc "What `visible/5` decided, and why (see the moduledoc)."
  @spec explain(map(), atom(), atom(), term(), map()) :: map()
  def explain(config, app, kind, record, context) do
    base = %{
      kind: kind,
      app: app,
      phase: nil,
      path: nil,
      change_id: nil,
      stage: nil,
      latency_ms: nil
    }

    case Map.fetch(config.kinds, kind) do
      :error -> answer(base, {:error, {:unknown_kind, kind}})
      {:ok, spec} -> decide(config.repo, spec, record, context, base)
    end
  end

  defp decide(_repo, _spec, nil, _context, base), do: answer(base, {:error, :no_record})

  defp decide(repo, spec, record, context, base) do
    phase = phase(spec)
    path = if spec.observer, do: :observed, else: :shared
    base = %{base | phase: phase, path: path}

    cond do
      phase not in @shared_phases -> answer(base, {:error, {:unknown_phase, phase}})
      path == :shared -> answer(base, :visible)
      true -> observed(repo, spec, record, context, base)
    end
  end

  defp phase(%{phase: phase}) when not is_nil(phase), do: phase

  defp phase(%{resource: resource}) do
    cond do
      AshStrangler.Migration.union?(resource) -> AshStrangler.Union.Info.resource_phase(resource)
      strangled?(resource) -> Info.strangler_phase!(resource)
      true -> nil
    end
  end

  defp strangled?(resource) do
    Code.ensure_loaded?(resource) and function_exported?(resource, :spark_dsl_config, 0) and
      Info.strangled?(resource)
  end

  defp observed(repo, spec, record, context, base) do
    if strangled?(spec.resource) and Info.ledger?(spec.resource) do
      case change(repo, spec, record, context) do
        {:ok, change_id} -> receipt(repo, spec, change_id, %{base | change_id: change_id})
        :none -> answer(base, {:pending, :no_change})
        {:error, reason} -> answer(base, {:error, reason})
      end
    else
      answer(base, {:error, :no_ledger})
    end
  rescue
    error in [Postgrex.Error, DBConnection.ConnectionError] ->
      answer(base, {:error, {:query_failed, Exception.message(error)}})
  end

  defp change(_repo, %{change: change}, record, context) when is_function(change, 2) do
    case change.(record, context) do
      {:ok, id} when is_integer(id) -> {:ok, id}
      :none -> :none
      {:error, reason} -> {:error, reason}
      other -> {:error, {:bad_change, other}}
    end
  end

  defp change(repo, spec, record, _context) do
    resource = spec.resource
    key = Info.key(resource)

    case record_key(record, key) do
      {:ok, record_id} -> newest_change(repo, resource, key, record_id, spec.lookback)
      :error -> {:error, {:no_key, key.attribute}}
    end
  end

  defp record_key(%{} = record, key) do
    case Map.get(record, key.attribute) do
      nil -> :error
      value -> {:ok, to_string(value)}
    end
  end

  defp record_key(value, _key) when is_binary(value) or is_integer(value),
    do: {:ok, to_string(value)}

  defp record_key(_other, _key), do: :error

  # The relation the processor claims from, and the key derivation it projects
  # with, so the event found here is the one its observation will name.
  defp newest_change(repo, resource, key, record_id, lookback) do
    {schema, table} = Twin.schema_and_table(Info.twin(resource))
    key_column = Observation.key_column(resource, key)
    relation = Info.relation(resource)

    %Postgrex.Result{rows: rows} =
      repo.query!(
        """
        SELECT id, primary_key
          FROM legacy_change_events
         WHERE source_schema = $1 AND source_table = $2
         ORDER BY emitted_at DESC, id DESC
         LIMIT $3
        """,
        [schema || "public", table, lookback]
      )

    Enum.find_value(rows, :none, fn [id, primary_key] ->
      if derived(key, relation, primary_key, key_column) == record_id, do: {:ok, id}
    end)
  end

  defp derived(key, relation, primary_key, key_column) do
    primary_key = if is_binary(primary_key), do: Jason.decode!(primary_key), else: primary_key
    KeyDerivation.derive(key, relation, Map.get(primary_key, key_column))
  rescue
    _error -> nil
  end

  defp receipt(repo, spec, change_id, base) do
    %Postgrex.Result{rows: rows} =
      repo.query!(
        """
        SELECT e.emitted_at, o.id IS NOT NULL, r.state, r.last_error, r.recorded_at
          FROM legacy_change_events AS e
          LEFT JOIN "strangler_observations" AS o
            ON o.source_event_id = e.id AND o.resource = $2 AND o.category = 'observation'
          LEFT JOIN "strangler_receipts" AS r
            ON r.observation_id = o.id AND r.consumer = $3
         WHERE e.id = $1
        """,
        [change_id, to_string(spec.resource), to_string(spec.observer)]
      )

    case rows do
      [] ->
        answer(base, {:pending, :no_change})

      [[_emitted, false, _state, _error, _at]] ->
        answer(base, {:pending, :projecting})

      [[emitted, true, state, last_error, recorded]] ->
        case state do
          "ok" -> answer(%{base | latency_ms: latency(emitted, recorded)}, :visible)
          "quarantined" -> answer(base, {:error, {:quarantined, last_error}})
          _none_or_error -> answer(base, {:pending, :awaiting_receipt})
        end
    end
  end

  defp latency(%DateTime{} = emitted, %DateTime{} = recorded),
    do: max(DateTime.diff(recorded, emitted, :millisecond), 0)

  defp latency(%NaiveDateTime{} = emitted, %NaiveDateTime{} = recorded),
    do: max(NaiveDateTime.diff(recorded, emitted, :millisecond), 0)

  defp latency(_emitted, _recorded), do: nil

  defp answer(base, answer) do
    stage =
      case answer do
        :visible -> :visible
        {:pending, stage} -> stage
        {:error, _reason} -> :error
      end

    Map.merge(base, %{answer: answer, stage: stage})
  end
end

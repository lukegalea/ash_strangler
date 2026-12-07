# SPDX-FileCopyrightText: 2026 Luke Galea
#
# SPDX-License-Identifier: MIT

defmodule AshStrangler.Migration do
  @moduledoc """
  Assembles every generated statement for a resource, in dependency order.

  This is the single place that knows the *order* the compatibility layer has
  to be built in — view, then key index, then `INSTEAD OF` triggers, then the
  notify trigger — and it is shared by `mix ash_strangler.gen.migration` and by
  the test harness, so the suite exercises exactly what a migration would run.

  Statements are `%{name: atom, up: String.t(), down: String.t()}` with **one
  SQL command each**. That is not stylistic: Ecto sends a migration's
  `execute/1` string on the extended protocol, which rejects multiple commands
  with `42601 cannot insert multiple commands into a prepared statement`.
  """

  alias AshStrangler.{Observation, Sql}

  @doc """
  Every statement for `resource`, ordered so that running them in sequence
  works from an empty database.

  A watched twin (`twin do watch "channel" end`) gets its watch trigger
  (`AshStrangler.Sql.Watch`). Returns `[]` for anything else.
  """
  @spec statements(Ash.Resource.t()) :: [%{name: atom(), up: String.t(), down: String.t()}]
  def statements(resource) do
    cond do
      union?(resource) -> AshStrangler.Union.Sql.statements(resource)
      derived?(resource) -> AshStrangler.Derived.Sql.statements(resource)
      true -> resource_statements(resource)
    end
  end

  @doc "Whether `module` is an `AshStrangler.Union`."
  @spec union?(term()) :: boolean()
  def union?(module) when is_atom(module) do
    Code.ensure_loaded?(module) and function_exported?(module, :spark_dsl_config, 0) and
      AshStrangler.Union.Dsl in Spark.extensions(module)
  end

  def union?(_other), do: false

  @doc "Whether `module` is an `AshStrangler.Derived`."
  @spec derived?(term()) :: boolean()
  def derived?(module) when is_atom(module) do
    Code.ensure_loaded?(module) and function_exported?(module, :spark_dsl_config, 0) and
      AshStrangler.Derived.Dsl in Spark.extensions(module)
  end

  def derived?(_other), do: false

  defp resource_statements(resource) do
    if AshStrangler.Info.strangled?(resource) do
      case AshStrangler.Info.strangler_phase!(resource) do
        :decommissioned ->
          # Nothing is generated: the compatibility layer is gone and the
          # mapping is vestigial. Removing the resource's `strangler` block
          # entirely is the next edit.
          []

        :read_from_new ->
          # No compatibility notify trigger here, deliberately. `Sql.Notify`
          # attaches an `AFTER ... FOR EACH ROW` trigger to the legacy relation,
          # and in this phase that name is the reverse *view* -- which Postgres
          # rejects outright ("Views cannot have row-level BEFORE or AFTER
          # triggers"), so emitting it would produce a migration that cannot run.
          #
          # The LEDGER trigger is different, and v0.4.0 corrected this: it is a
          # trigger on the OWNED table (the reverse view reads from it), which
          # Postgres accepts. Capture follows the authoritative base storage for
          # as long as any compatibility writer exists -- including legacy
          # writers going through the reverse view, which fire NO Ash notifier.
          # The claim that Ash's own events cover writes past cutover is true
          # only if every writer goes through Ash.
          #
          # The old application's writes go through `Sql.ReverseTriggers`, which
          # is empty where a plain auto-updatable view already carries them. They
          # come right after the view they are attached to, so `down` (reversed)
          # drops them first.
          Sql.ReverseView.reshape(resource) ++
            Sql.ReverseView.build(resource) ++
            Sql.ReverseTriggers.build(resource) ++
            Sql.Ledger.build(resource) ++ Observation.Store.statements()

        phase ->
          %{view: view, reshape: reshape, key_index: key_index} = Sql.View.build(resource)
          triggers = if phase == :dual_write, do: Sql.Triggers.build(resource), else: []

          # The schema comes first, because everything after it is declared
          # inside it. `:read_from_new` is exempt: the reverse view takes the
          # legacy relation's own name, in a schema the legacy application
          # already owns.
          #
          # The extension table comes BEFORE the view, because the view's
          # `FROM` clause `LEFT JOIN`s it — `CREATE VIEW` resolves every
          # referenced relation at creation time. (`Sql.Extension.build/1`
          # returns [] in the phases that cannot have one, so the ordering
          # contract is unconditional.)
          #
          # The ledger comes before the notify statements, and at most one of
          # the two is non-empty: a `ledger?` source's trigger writes the
          # durable event and then notifies `wake:<id>` itself, so
          # `Sql.Notify` stands down for it. See `AshStrangler.Sql.Ledger` --
          # "One trigger, not two".
          (Enum.reject([Sql.View.schema_statement(resource)], &is_nil/1) ++
             List.flatten(Sql.Extension.build(resource)) ++
             Enum.reject([reshape, view, key_index], &is_nil/1)) ++
            triggers ++
            Sql.Ledger.build(resource) ++
            Sql.Notify.build(resource) ++
            Observation.Store.statements()
      end
    else
      if AshStrangler.Twin.twin?(resource), do: Sql.Watch.build(resource), else: []
    end
  end

  @doc """
  Every strangler-mapped resource and every watched twin across the configured
  domains, or across `domains` when given, then the unions listed in
  `config :ash_strangler, unions: [...]`, then the `deriveds: [...]`.
  """
  @spec resources(list(module()) | nil) :: [Ash.Resource.t()]
  def resources(domains \\ nil) do
    ensure_app_config()

    (domains || Ash.Info.domains(Mix.Project.config()[:app]))
    |> Enum.flat_map(&Ash.Domain.Info.resources/1)
    |> Enum.filter(&(AshStrangler.Info.strangled?(&1) or watched?(&1)))
    |> Enum.concat(Application.get_env(:ash_strangler, :unions, []))
    |> Enum.concat(Application.get_env(:ash_strangler, :deriveds, []))
    |> Enum.uniq()
  end

  @doc """
  The members of `resources` named in `names`, a list of module names (`"MyApp.Visits"` or
  `"Elixir.MyApp.Visits"`), in the order of `resources`. Raises `ArgumentError` naming every
  entry that is not one of `resources`, so a typo cannot silently render nothing.
  """
  @spec only([module()], [String.t()]) :: [module()]
  def only(resources, names) do
    wanted = Enum.map(names, &String.replace_prefix(String.trim(&1), "Elixir.", ""))
    known = Map.new(resources, &{inspect(&1), &1})

    case Enum.reject(wanted, &Map.has_key?(known, &1)) do
      [] ->
        Enum.filter(resources, &(inspect(&1) in wanted))

      unknown ->
        raise ArgumentError,
              "not a strangler-mapped resource, union or derived: #{Enum.join(unknown, ", ")}. " <>
                "Known: #{known |> Map.keys() |> Enum.sort() |> Enum.join(", ")}"
    end
  end

  # `mix ash.codegen` runs `compile` but not `app.config`, so the application
  # environment this function reads (`:ash_domains`, `unions:`, `deriveds:`) is
  # not loaded when an extension calls in from there.
  defp ensure_app_config do
    if Code.ensure_loaded?(Mix.Project) and Mix.Project.get(), do: Mix.Task.run("app.config")
    :ok
  end

  defp watched?(resource),
    do: AshStrangler.Twin.twin?(resource) and AshStrangler.Twin.watch(resource) != nil

  @doc """
  Like `render/3` with no options: every covered resource tears its whole
  compatibility layer down in `down`.

  Prefer `render/3` with `:previous` when the resource already has a snapshot.
  """
  @spec render(String.t(), [Ash.Resource.t()]) :: String.t()
  def render(module_name, resources), do: render(module_name, resources, [])

  @doc """
  Renders an Ecto migration module for the given resources.

  ## `down`

  For a resource listed in `opts[:previous]` — a map of resource to its stored
  snapshot statements, `[{name, up}]` as `AshStrangler.Codegen` records them —
  `down` **re-runs the previous layer's statements in forward order** instead of
  reversing `up`. The statements are idempotent (`CREATE OR REPLACE`,
  `IF NOT EXISTS`), so executing the previous render again puts the layer the
  earlier migration built back in force, and nothing is dropped: the migration
  was generated *because* a previous migration already ran against this
  database, so a statement-level reversal would destroy objects the layer
  already owns (a ledger table holding events, for instance) — and where the
  snapshot disagrees with a hand-written earlier migration, a diff-derived drop
  would drop a table that exists and must survive. Objects the newer render
  added beyond the previous one stay put; they are inert once the previous
  layer is restored.

  A resource with no `:previous` entry is a first install: its `down` reverses
  its statements, which tears down the layer it created.

  One exception to "nothing is dropped": a statement can declare
  `reversible_addition?: true`, and then its own `down` is appended to `down`
  when the statement is **not** in the previous snapshot — an addition this
  migration made that the previous layer neither names nor reads. It is how a
  column the package owns (the ledger's `traceparent`) is given back on a
  rollback. A table never declares it: dropping one would destroy the events it
  holds, and an owned table's added column does not, because its `down` is a
  no-op (`AshStrangler.Sql.Additive`).

  The statement order `up` follows — view before the triggers attached to it,
  function before the trigger that executes it — is the dependency order, so
  `down` reverses it; since a trigger cannot outlive the view it is attached to
  and a function cannot be dropped before the trigger that executes it. That is
  a luxury the `custom_statements` path did not have — it runs every `down`
  before every `up`, in list order, which is why those statements had to be
  individually order-independent.
  """
  @spec render(String.t(), [Ash.Resource.t()], keyword()) :: String.t()
  def render(module_name, resources, opts) do
    previous = Keyword.get(opts, :previous, %{})

    # `uniq_by` the SQL rather than the name: resources sharing a schema each
    # emit the same `CREATE SCHEMA IF NOT EXISTS`, and a statement whose text is
    # byte-identical to one already in the list cannot do anything the first did
    # not. Applied before the reversal so `down` stays the exact mirror of `up`
    # where `down` reverses.
    statements =
      resources
      |> Enum.flat_map(&statements/1)
      |> Enum.uniq_by(& &1.up)

    ups = Enum.map_join(statements, "\n", &render_execute(&1.up))

    downs =
      resources
      |> Enum.flat_map(fn resource ->
        case Map.get(previous, resource) do
          nil ->
            # First install for this resource: mirror `up` exactly.
            statements(resource) |> Enum.reverse() |> Enum.map(& &1.down)

          stored ->
            # A previous migration already built this layer: restore it.
            # Forward order, because these are `up` statements, and the
            # renderer's dependency order already builds from scratch.
            Enum.map(stored, fn {_name, up} -> up end) ++
              additions_to_reverse(statements(resource), stored)
        end
      end)
      |> Enum.uniq_by(&String.trim_trailing(&1))
      |> Enum.map_join("\n", &render_execute(&1))

    """
    defmodule #{module_name} do
      @moduledoc \"\"\"
      Strangler compatibility layer, generated by `mix ash_strangler.gen.migration`.

      Covers: #{Enum.map_join(resources, ", ", &inspect/1)}

      Regenerate rather than hand-editing. Re-running statements that have not
      changed is safe (`CREATE OR REPLACE`, `IF NOT EXISTS`), and so is regenerating
      after a column was declared: owned tables gain it with `ADD COLUMN IF NOT
      EXISTS`, and a view whose column list changed shape is dropped (never
      `CASCADE`) and created again with its triggers. A column whose type changed
      is still refused by PostgreSQL; see documentation/topics/phases.md,
      "Changing a view's shape, in any phase".
      \"\"\"

      use Ecto.Migration

      def up do
    #{ups}  end

      def down do
    #{downs}  end
    end
    """
  end

  # A statement can declare `reversible_addition?: true`: its own `down` is the
  # correct inverse of the *addition* it makes, and undoing it loses nothing the
  # previous layer reads. That is a statement-level decision, not a diff
  # heuristic — a table is not one, because dropping it destroys the events it
  # holds, and an owned table's added column is not one when its `down` is a
  # no-op (`AshStrangler.Sql.Additive`).
  #
  # Only a statement the previous snapshot does *not* already contain is this
  # migration's addition to undo. One it contains was installed by an earlier
  # migration, and the previous layer's render is all the restore it needs.
  defp additions_to_reverse(statements, stored) do
    stored_ups = MapSet.new(stored, fn {_name, up} -> String.trim_trailing(up) end)

    for %{up: up} = statement <- statements,
        Map.get(statement, :reversible_addition?, false),
        not MapSet.member?(stored_ups, String.trim_trailing(up)),
        do: statement.down
  end

  @doc """
  Renders an Ecto migration module that moves already-installed unions to their current
  declaration: extension tables (`IF NOT EXISTS`), `CREATE OR REPLACE VIEW` and
  `CREATE OR REPLACE FUNCTION`. No owned table and no trigger is created, and a changed view column
  list is refused (see documentation/topics/phases.md). Forward only: `down` raises.
  """
  @spec render_move(String.t(), [module()]) :: String.t()
  def render_move(module_name, unions) do
    statements =
      unions
      |> Enum.flat_map(fn union ->
        if union?(union),
          do: AshStrangler.Union.Sql.move_statements(union),
          else: raise(ArgumentError, "#{inspect(union)} is not an AshStrangler.Union")
      end)
      |> Enum.uniq_by(& &1.up)

    ups = Enum.map_join(statements, "\n", &render_execute(&1.up))

    """
    defmodule #{module_name} do
      @moduledoc \"\"\"
      Strangler move of installed unions, generated by `AshStrangler.Migration.render_move/2`.

      Covers: #{Enum.map_join(unions, ", ", &inspect/1)}

      Replaces views and trigger functions in place; creates no owned table and no trigger.
      A changed view column list is refused; see documentation/topics/phases.md,
      "Changing a view's shape, in any phase".
      \"\"\"

      use Ecto.Migration

      def up do
    #{ups}  end

      def down do
        raise Ecto.MigrationError, "a strangler move is forward only: restore the previous declaration and move again"
      end
    end
    """
  end

  # Every SQL line carries the closing delimiter's indentation. A heredoc line
  # indented LESS than its closing `\"\"\"` is a compiler warning in Elixir 1.18
  # ("The current heredoc line is indented too little"), and it fired on every
  # statement of every generated migration — which makes the file unusable under
  # `--warnings-as-errors` and trains people to ignore warnings in the ones that
  # matter. Heredoc parsing strips exactly this indentation back off, so the SQL
  # Postgres receives is unchanged.
  defp render_execute(sql) do
    body =
      sql
      |> String.trim_trailing()
      |> String.split("\n")
      |> Enum.map_join("\n", fn
        "" -> ""
        line -> "    " <> line
      end)

    "    execute(\"\"\"\n" <> body <> "\n    \"\"\")\n"
  end
end

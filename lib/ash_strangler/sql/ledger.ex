# SPDX-FileCopyrightText: 2026 Luke Galea
#
# SPDX-License-Identifier: MIT

defmodule AshStrangler.Sql.Ledger do
  @moduledoc """
  Builds the durable change ledger: a `legacy_change_events` table, an
  `AFTER` row trigger on the legacy relation that writes one event per write
  inside the legacy transaction, and the `wake:<event id>` `pg_notify` that
  tells a drain worker to come and get it.

  `notify?` alone is at-most-once: a listener that is down misses every write
  sent while it was down, and there is nothing to recover from. The ledger
  flips the guarantee. The event row commits **with** the legacy write or not
  at all, and the drain re-reads whatever is unprocessed — so the contract
  becomes at-least-once, and the wake becomes a promptness optimisation rather
  than the delivery mechanism. The periodic sweep is the recovery net for the
  wakes that were missed.

  That guarantee is bought with the trade every synchronous audit trigger
  makes: the legacy application's transaction now inserts into this table, so
  the old system's write path depends on the ledger's health. That is a real
  coupling and the reason `ledger?` is opt-in beside `notify?`, not a
  consequence of it.

  ## One trigger, not two

  With `ledger?: true` this module emits the *only* trigger: the same function
  writes the event row and then issues the `pg_notify`, whose payload becomes
  `wake:<event id>` instead of the JSON envelope `AshStrangler.Sql.Notify`
  builds on its own. `AshStrangler.Sql.Notify.build/1` returns `[]` for a
  ledger resource, so a legacy write pays one trigger, not two, and there is
  one place to read to know what a write announces.

  The wake payload replaces the envelope rather than extending it, and that is
  deliberate: the payload stays a fixed handful of bytes (the 7999-byte
  `pg_notify` ceiling aborts the *legacy* transaction when exceeded, so a
  payload that grows with row data is a latent outage in the old system), and
  the consumer of a ledger write is the **drain**, which re-reads the durable
  event and performs ordinary Ash actions — which fire Ash's own notifiers
  downstream. Downstream consumers cannot tell where the change came from
  either way; they just hear about it one hop later, and cannot lose it.

  The wake is sent **after** the insert, from the same function, so it is
  transactional with the event: a rolled-back legacy write announces nothing
  (correct — there is nothing to drain), and a committed one always has a row
  behind its wake.

  ## One ledger table, by construction

  The table is named `legacy_change_events`, once, and every relation's events
  land in it — `source_schema`/`source_table` name where a row came from.
  Nobody names the table per resource: resources mapping the same legacy
  relation share one table and one trigger function because the function and
  trigger names are pure functions of `schema.table`, so two resources over
  one twin emit byte-identical DDL and a migration deduplicates it.

  The table is **infrastructure, not a resource**. This package ships no Ash
  resource over it, on purpose: the drain is host code that owns the
  read-and-act policy, and putting the ledger behind a resource would invite
  querying it as domain data when its only job is to be drained. A host that
  does want to query it can wrap it — the schema is plain and stable.

  ## Which schema: the migrator's, decided when the migration runs

  The table, its index and the trigger function carry **no schema
  qualifier**. They land in the migrating session's `current_schema()` --
  the first existing schema on its `search_path` -- which is where a host
  that owns a non-`public` schema already points its migrations (the same
  schema Ecto's `migration_default_prefix` names). A host on the default
  layout gets `public`, exactly as before.

  A literal schema here would be decided at *generation* time and written into
  the migration, which is the portability bug in miniature: correct on the
  machine that generated it and wrong in every other layout. Resolving at
  migration time is the same rule as `prefix: prefix()` in an Ecto migration.

  The function is created with `SET search_path FROM CURRENT`, which pins the
  migrator's `search_path` onto the function. The trigger fires inside the
  *legacy* application's transaction, whose `search_path` is its own and knows
  nothing of this schema; with the pin, the unqualified `INSERT` resolves to
  the ledger the migration created, whoever's session writes the legacy row.
  The drain and the check task read the table unqualified through the host's
  repo, whose `search_path` leads with the same owned schema.

  One consequence of that derivation deserves stating: the function and
  trigger names come from the *relation*, so two resources sharing a twin must
  also share a `notify_channel`. With two channels, both migrations are
  emitted (their SQL differs), the trigger names collide, and the later
  migration silently wins. One relation, one channel — the wakes carry only an
  event id, so every drain hears them all anyway.

  ## What the trigger fills, and what it leaves

  The trigger fills what only the database knows: `source_schema`,
  `source_table`, `operation`, `primary_key` (the mapped key column, as
  jsonb, under the column's real name -- the one `AshStrangler.Twin.column!/2`
  gives, which is not always the twin attribute's), `old_row`/`new_row` (the row image, below),
  `changed_columns` (per-key jsonb comparison — an UPDATE that writes a column
  back with its current value counts as changed, which is the honest reading:
  PostgreSQL cannot distinguish it from a write, and neither can this), and
  `transaction_id`/`transaction_timestamp`.

  `transaction_id` is `txid_current()`. The package's Postgres floor is 14,
  where both `txid_current()` and `pg_current_xact_id()` exist; `txid_current()`
  returns `bigint` directly, which is the column's type, and needs no
  `::text::bigint` detour. Every event a legacy transaction writes shares one
  id, which is what makes a multi-row legacy transaction reconstructable.

  `source_system`, `source_user`, `source_request_id`,
  `source_correlation_id` and `actor_confidence` are left NULL by the trigger.
  They are attribution slots for the drain and for whatever supplementary
  capture a legacy application can provide; a generic trigger cannot know who
  the old application's user was, and inventing a value would be worse than
  admitting there is none.

  `traceparent` is the W3C trace context of the transaction that wrote the
  row, when it declared one (`AshStrangler.Context`'s `traceparent:`, the
  `ash_strangler.traceparent` setting). It lets a trace run from the write,
  through the ledger, to whatever reads the change next. The trigger keeps only
  a well-formed value (version `00`, a non-zero trace id and parent id) and
  stores NULL otherwise. The column comes from its own statement,
  `strangler_ledger_events_traceparent` (`ALTER TABLE ... ADD COLUMN IF NOT
  EXISTS`), so a ledger created by an earlier version gets it from the next
  generated migration, and readers select it with `to_jsonb(row) ->>
  'traceparent'`, which is NULL on a table that does not have it yet.

  ## The row image is the twin's columns, never the whole row

  `old_row`/`new_row` are `jsonb_build_object` over `image_columns/1`: the
  twin's columns in the legacy phases, the resource's own stored columns in
  `:read_from_new`. Never `to_jsonb(OLD)`. The legacy row can hold what must
  not leave it (a password digest, an invite token), and a twin's `secrets`
  are exactly the columns it does not carry, so an image built from the twin
  cannot copy them into this table. `AshStrangler.Verifiers.VerifyLedger`
  refuses a ledger whose image would name a declared secret anyway.

  A twin must sometimes carry a column a mapping reads, yet the ledger must
  not keep a copy of it for as long as the event row lives. `ledger_omit` names
  those columns, and the image leaves them out **entirely** — no key, not
  `NULL` — on both `OLD` and `NEW`, so nothing downstream can recover the
  value from the ledger at all. `changed_columns` is built from `new_row`, so an
  omitted column cannot surface there either.

  ## A ledger failure never fails the legacy write

  Everything after the trigger's first line runs inside a plpgsql
  `BEGIN ... EXCEPTION` block, which is a savepoint: the row image, the changed
  columns, the insert and the wake. If the ledger table is gone, renamed, full
  or locked out, or a column the image names was renamed or dropped by a legacy
  migration (PL/pgSQL records no dependency on it, so nothing stops that
  migration), the error is caught, logged with `RAISE WARNING` and the legacy write
  commits without its event. The legacy application's availability does not
  depend on this table. The kill switch is therefore safe in both directions:
  drop the trigger to stop capture, or lose the table and keep the legacy
  system running.

  The price is honest and twofold. An event can be missing, so the
  reconciler's sweep, not the ledger, is the completeness guarantee while the
  table is unhealthy. And each savepoint that writes takes a subtransaction
  id: a single legacy transaction writing more than 64 rows overflows the
  backend's subtransaction cache, which slows snapshot visibility checks for
  other sessions until it commits. Bulk legacy writes on a ledgered relation
  are where to look first if that ever shows up.

  ## One SQL command per statement, necessarily

  As everywhere in this package: an Ecto migration's `execute/1` runs on the
  extended protocol, which rejects multiple commands with 42601. The plpgsql
  body's semicolons are inside a dollar-quoted string — one command, as far as
  the parser is concerned.
  """

  alias AshStrangler.{Info, Key, Source, Twin}
  alias AshStrangler.Sql.Printer

  @events_table ~s("legacy_change_events")

  @doc """
  The qualified name of the ledger table every relation's events land in.

  One definition, read by the migration that creates it, the check task that
  counts its backlog and the generated drain worker that empties it — a table
  name spelled twice is a migration that creates one and a drain that empties
  nothing.

  Unqualified on purpose: see "Which schema" in the moduledoc.
  """
  @spec events_table() :: String.t()
  def events_table, do: @events_table

  @doc """
  The columns the ledger's row image carries for `resource_or_dsl`.

  In `:read_from_new` the trigger sits on the resource's own table, so the
  image is its stored attributes' columns; in every other phase it is the
  twin's columns. Either way it is a list taken from a declaration, so a
  secret column, which the twin does not carry, is not in it — and neither is
  a column the source names in `ledger_omit`.
  """
  @spec image_columns(Ash.Resource.t() | Spark.Dsl.t()) :: [String.t()]
  def image_columns(resource_or_dsl) do
    omitted = omitted_columns(resource_or_dsl)
    Enum.reject(declared_image_columns(resource_or_dsl), &(&1 in omitted))
  end

  @doc """
  The image before `ledger_omit` is applied.

  `ledger_omit` is validated against this list: an entry that names nothing here
  is a typo, and a typo omits nothing. `unknown_omissions/1` is the read the
  verifier makes.
  """
  @spec declared_image_columns(Ash.Resource.t() | Spark.Dsl.t()) :: [String.t()]
  def declared_image_columns(resource_or_dsl) do
    if Info.strangler_phase!(resource_or_dsl) == :read_from_new do
      resource_or_dsl
      |> Ash.Resource.Info.attributes()
      |> Enum.map(&to_string(&1.source || &1.name))
    else
      twin = Info.twin(resource_or_dsl)
      Enum.map(Twin.columns(twin), &Twin.column!(twin, &1))
    end
  end

  @doc """
  The row-image columns `ledger_omit` leaves out, as the relation spells them.

  An entry is a legacy column name or a twin attribute name; both resolve to
  the column the trigger reads, the same resolution every other read of a
  legacy column goes through. `[]` when nothing was declared.

  Raises `ArgumentError` for an entry that names no column. A verifier reports
  that at compile time with the module and the DSL path; this is the same
  refusal from the generator, which must never quietly keep a value an author
  asked it to leave out.
  """
  @spec omitted_columns(Ash.Resource.t() | Spark.Dsl.t()) :: [String.t()]
  def omitted_columns(resource_or_dsl) do
    resource_or_dsl
    |> Info.ledger_omit()
    |> Enum.map(fn atom ->
      column_for(resource_or_dsl, atom) ||
        raise ArgumentError,
              "`ledger_omit` names #{inspect(atom)}, which is not a column of " <>
                "#{inspect(Info.twin(resource_or_dsl) || resource_or_dsl)}: " <>
                Enum.join(declared_image_columns(resource_or_dsl), ", ")
    end)
  end

  @doc """
  The `ledger_omit` entries that name no column the relation carries.

  Read by `AshStrangler.Verifiers.VerifyLedger`, which turns it into a DSL
  error at the option's own path rather than at generation time.
  """
  @spec unknown_omissions(Ash.Resource.t() | Spark.Dsl.t()) :: [atom()]
  def unknown_omissions(resource_or_dsl) do
    declared = declared_image_columns(resource_or_dsl)

    resource_or_dsl
    |> Info.ledger_omit()
    |> Enum.reject(&(column_for(resource_or_dsl, &1) in declared))
  end

  # A `ledger_omit` entry, as the column the trigger reads. Either spelling is
  # accepted because both are already vocabulary here: `Twin.column!/2` maps an
  # attribute to its `source:`, and the image is the legacy column names.
  defp column_for(resource_or_dsl, atom) do
    declared = declared_image_columns(resource_or_dsl)
    attribute = attribute_column(resource_or_dsl, atom)

    cond do
      to_string(atom) in declared -> to_string(atom)
      attribute in declared -> attribute
      true -> nil
    end
  end

  defp attribute_column(resource_or_dsl, atom) do
    if Info.strangler_phase!(resource_or_dsl) == :read_from_new do
      stored_column(resource_or_dsl, atom)
    else
      case Info.twin(resource_or_dsl) do
        nil -> nil
        twin -> stored_column(twin, atom)
      end
    end
  end

  defp stored_column(resource, atom) do
    case Ash.Resource.Info.attribute(resource, atom) do
      nil -> nil
      %{source: source, name: name} -> to_string(source || name)
    end
  end

  @doc """
  Builds the ledger table, index, function and trigger for `resource_or_dsl`.

  Returns `[]` unless the source opted in with `ledger? true` — the trigger
  inserts into the legacy application's transaction on every write, so it is
  not imposed by default. When set, the notify statements are *replaced*, not
  joined: see "One trigger, not two" in the moduledoc.
  """
  def build(resource_or_dsl) do
    case AshStrangler.Info.source(resource_or_dsl) do
      %Source{ledger?: true, keys: [%Key{} = key]} ->
        do_build(resource_or_dsl, key)

      _ ->
        []
    end
  end

  # The owned table is always spelled quoted, as it always was; an embedded
  # double quote is doubled so a table or schema named with one still parses.
  defp quoted(name), do: ~s(") <> String.replace(name, ~s("), ~s("")) <> ~s(")

  defp do_build(resource_or_dsl, key) do
    # v0.4.0 correction: in :read_from_new the legacy relation is the reverse
    # VIEW and the OWNED table is the resource's postgres table -- capture
    # follows the authoritative base storage for as long as any compatibility
    # writer exists (legacy writers through the reverse view fire no Ash
    # notifier). Earlier phases write the legacy relation directly.
    {target_relation, target_schema, target_table} =
      if Info.strangler_phase!(resource_or_dsl) == :read_from_new do
        schema = AshPostgres.DataLayer.Info.schema(resource_or_dsl) || "public"
        table = AshPostgres.DataLayer.Info.table(resource_or_dsl)

        {quoted(schema) <> "." <> quoted(table), schema, table}
      else
        # The `ON` clause and the drop guard name the relation, so the relation
        # spells the way SQL does -- a mixed-case name quoted
        # (`Twin.sql_relation/1`), not the logical name PostgreSQL would fold
        # to lowercase. The function and trigger NAMES keep the logical parts.
        twin = Info.twin(resource_or_dsl)
        {schema, table} = Twin.schema_and_table(twin)
        {Twin.sql_relation(twin), schema || "public", table}
      end

    {schema, table} = {target_schema, target_table}
    relation = target_relation
    channel = Info.notify_channel(resource_or_dsl)
    key_column = key_column(resource_or_dsl, key)

    function = ~s("strangler_ledger_#{schema}_#{table}")
    trigger = ~s("strangler_ledger_#{schema}_#{table}")

    [
      %{
        name: :strangler_ledger_events_table,
        up: table_up(),
        down: "DROP TABLE IF EXISTS #{@events_table};"
      },
      %{
        name: :strangler_ledger_events_index,
        up: index_up(),
        down: "DROP INDEX IF EXISTS \"legacy_change_events_unprocessed_idx\";"
      },
      %{
        name: :strangler_ledger_events_traceparent,
        up: traceparent_up(),
        down: "ALTER TABLE IF EXISTS #{@events_table} DROP COLUMN IF EXISTS traceparent;",
        # The column is this statement's whole addition, and the previous
        # render neither names it nor reads it: a migration over an existing
        # snapshot drops it on the way down, so a rollback gives the layer back
        # instead of leaving a column the layer it restored does not have.
        reversible_addition?: true
      },
      %{
        name: :"strangler_ledger_#{schema}_#{table}_function",
        up: function_up(function, channel, key_column, image_columns(resource_or_dsl)),
        # Functions drop CASCADE so a trigger that outlived its function by a
        # rollback cannot block the drop.
        down: "DROP FUNCTION IF EXISTS #{function}() CASCADE;"
      },
      %{
        name: :"strangler_ledger_#{schema}_#{table}_trigger",
        up: trigger_up(relation, trigger, function),
        # Like the notify trigger, this lives on a relation this package does
        # not own and must not assume still exists.
        down: """
        DO $strangler$
        BEGIN
          IF to_regclass('#{relation}') IS NOT NULL THEN
            EXECUTE 'DROP TRIGGER IF EXISTS #{trigger} ON #{relation}';
          END IF;
        END $strangler$;
        """
      }
    ]
  end

  # The legacy column the key lives in, as the table spells it. It is the name
  # the payload carries (`primary_key`'s JSON key) and the column the trigger
  # reads, so `key.from` -- a twin *attribute* -- goes through `Twin.column!/2`
  # like every other read of a legacy column. In `:read_from_new` the trigger sits
  # on the owned table, which no twin describes, and the name is taken as written.
  defp key_column(resource_or_dsl, key) do
    if Info.strangler_phase!(resource_or_dsl) == :read_from_new do
      Atom.to_string(key.from)
    else
      Twin.column!(Info.twin(resource_or_dsl), key.from)
    end
  end

  defp table_up do
    """
    CREATE TABLE IF NOT EXISTS #{@events_table} (
      id bigserial PRIMARY KEY,
      source_system text,
      source_schema text NOT NULL,
      source_table text NOT NULL,
      operation text NOT NULL,
      primary_key jsonb NOT NULL,
      old_row jsonb,
      new_row jsonb,
      changed_columns jsonb,
      transaction_id bigint,
      transaction_timestamp timestamptz,
      source_user text,
      source_request_id text,
      source_correlation_id text,
      actor_confidence text,
      emitted_at timestamptz NOT NULL DEFAULT now(),
      processed_at timestamptz
    )
    """
  end

  # Its own statement, not a line in `table_up/0`: `CREATE TABLE IF NOT
  # EXISTS` does nothing to a table an earlier version created, so a column
  # added there would reach new installs only. The ALTER reaches both, and
  # leaves the table statement's text (and so every installed snapshot of it)
  # as it was.
  defp traceparent_up do
    """
    ALTER TABLE #{@events_table} ADD COLUMN IF NOT EXISTS traceparent text
    """
  end

  # Partial on purpose: the drain's whole world is `WHERE processed_at IS
  # NULL`, and processed rows drop out of the index instead of accumulating in
  # it forever.
  defp index_up do
    """
    CREATE INDEX IF NOT EXISTS legacy_change_events_unprocessed_idx
      ON #{@events_table} (processed_at)
      WHERE processed_at IS NULL
    """
  end

  defp function_up(function, channel, key_column, columns) do
    """
    CREATE OR REPLACE FUNCTION #{function}() RETURNS trigger
    SET search_path FROM CURRENT
    AS $strangler$
    DECLARE
      event_id bigint;
      affected record;
      old_row jsonb;
      new_row jsonb;
      changed jsonb;
      actor_confidence text;
      traceparent text;
    BEGIN
      affected := COALESCE(NEW, OLD);

      -- Everything that reads the row runs inside this block, which is a
      -- savepoint. The image names columns, and PL/pgSQL records no dependency
      -- on them: a legacy migration that renames or drops one goes through,
      -- and from then on reading it raises 42703 on every write. Inside the
      -- block that is a skipped event; outside it, an outage of the legacy
      -- application. A ledger that cannot be written is logged and skipped,
      -- never allowed to abort the legacy write.
      BEGIN
        IF (TG_OP = 'DELETE') THEN
          old_row := #{image("OLD", columns)};
          new_row := NULL;
          changed := NULL;
        ELSIF (TG_OP = 'INSERT') THEN
          old_row := NULL;
          new_row := #{image("NEW", columns)};
          changed := new_row;
        ELSE
          old_row := #{image("OLD", columns)};
          new_row := #{image("NEW", columns)};
          changed := (
            SELECT COALESCE(jsonb_object_agg(pair.key, pair.value), '{}'::jsonb)
              FROM jsonb_each(new_row) AS pair
             WHERE (old_row -> pair.key) IS DISTINCT FROM pair.value
          );
        END IF;

        -- Attribution: whatever the enclosing transaction declared through
        -- AshStrangler.Context (custom GUCs, transaction-local). Absent context
        -- stays absent -- current_setting's `true` yields NULL and the slot
        -- stays empty, which is the honest value. Capture itself is never
        -- suppressed: the context decorates the event, it does not gate it.
        actor_confidence := CASE
          WHEN nullif(current_setting('ash_strangler.origin', true), '') IS NOT NULL
            OR nullif(current_setting('ash_strangler.correlation_id', true), '') IS NOT NULL
            OR nullif(current_setting('ash_strangler.causation_id', true), '') IS NOT NULL
            OR nullif(current_setting('ash_strangler.actor', true), '') IS NOT NULL
          THEN 'asserted' ELSE NULL END;

        -- Trace context: a W3C traceparent the enclosing transaction declared
        -- (AshStrangler.Context's `traceparent:`), kept only when it is well
        -- formed -- version 00, a non-zero trace id and parent id. Anything
        -- else is stored as NULL rather than as a trace id nobody can follow.
        traceparent := nullif(current_setting('ash_strangler.traceparent', true), '');
        IF traceparent IS NOT NULL AND (
             traceparent !~ '^00-[0-9a-f]{32}-[0-9a-f]{16}-[0-9a-f]{2}$'
             OR traceparent ~ '^00-0{32}-'
             OR traceparent ~ '^00-[0-9a-f]{32}-0{16}-') THEN
          traceparent := NULL;
        END IF;

        -- Committed WITH the legacy write or not at all: that is the whole
        -- guarantee the ledger exists for, and it is why this is a synchronous
        -- insert rather than a queue.
        INSERT INTO #{@events_table}
          (source_schema, source_table, operation, primary_key, old_row, new_row,
           changed_columns, transaction_id, transaction_timestamp,
           source_system, source_correlation_id, source_request_id, source_user,
           actor_confidence, traceparent)
        VALUES
          (TG_TABLE_SCHEMA, TG_TABLE_NAME, lower(TG_OP),
           jsonb_build_object(#{Printer.literal(key_column)}, affected.#{Printer.identifier(key_column)}),
           old_row, new_row, changed,
           txid_current(), transaction_timestamp(),
           nullif(current_setting('ash_strangler.origin', true), ''),
           nullif(current_setting('ash_strangler.correlation_id', true), ''),
           nullif(current_setting('ash_strangler.causation_id', true), ''),
           nullif(current_setting('ash_strangler.actor', true), ''),
           actor_confidence, traceparent)
        RETURNING id INTO event_id;

        -- The wake, key-only. The event id is a bigint, so the payload is a
        -- handful of bytes no matter how wide the row is -- the 7999-byte
        -- pg_notify ceiling aborts the LEGACY application's transaction, and a
        -- drain re-reads the durable row anyway.
        PERFORM pg_notify('#{channel}', 'wake:' || event_id);
      EXCEPTION WHEN OTHERS THEN
        RAISE WARNING 'ash_strangler ledger for %.% skipped: % (%)',
          TG_TABLE_SCHEMA, TG_TABLE_NAME, SQLERRM, SQLSTATE;
      END;

      -- The return value of an AFTER row trigger is ignored.
      RETURN NULL;
    END $strangler$ LANGUAGE plpgsql;
    """
  end

  # `jsonb_build_object` takes at most 100 arguments, so a wide row is built
  # 50 columns at a time and concatenated.
  defp image(_record, []), do: "'{}'::jsonb"

  defp image(record, columns) do
    columns
    |> Enum.chunk_every(50)
    |> Enum.map_join(" || ", fn chunk ->
      "jsonb_build_object(" <>
        Enum.map_join(
          chunk,
          ", ",
          &"'#{String.replace(&1, "'", "''")}', #{record}.#{quote_ident(&1)}"
        ) <> ")"
    end)
  end

  defp quote_ident(column), do: ~s("#{String.replace(column, ~s("), ~s(""))}")

  defp trigger_up(relation, trigger, function) do
    """
    CREATE OR REPLACE TRIGGER #{trigger}
      AFTER INSERT OR UPDATE OR DELETE ON #{relation}
      FOR EACH ROW EXECUTE FUNCTION #{function}();
    """
  end
end

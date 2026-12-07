# SPDX-FileCopyrightText: 2026 Luke Galea
#
# SPDX-License-Identifier: MIT

defmodule AshStrangler.Sql.LedgerTestRepo do
  @moduledoc """
  Compile-only Ecto repo for `AshStrangler.Sql.LedgerTest`, on the same terms
  as `AshStrangler.Sql.ViewTestRepo`: the DSL requires a `postgres do repo
  end` to exist, and no test here starts it or touches a database.
  """
  use AshPostgres.Repo, otp_app: :ash_strangler, warn_on_missing_ash_functions?: false

  @impl true
  def min_pg_version, do: %Version{major: 14, minor: 0, patch: 0}
end

defmodule AshStrangler.Sql.LedgerTest.Legacy do
  @moduledoc false
  use Ash.Domain, validate_config_inclusion?: false

  resources do
    resource AshStrangler.Sql.LedgerTest.Legacy.Users
    resource AshStrangler.Sql.LedgerTest.Legacy.Credentials
  end
end

defmodule AshStrangler.Sql.LedgerTest.Legacy.Credentials do
  @moduledoc """
  A twin that carries the credential columns a ledger must not keep: the twin
  needs them because a mapping reads one, which is exactly the case
  `ledger_omit` exists for.

  `salt` and `crypted_password` are not secret here — the fixture is about a
  column the twin *does* carry and the image leaves out anyway.
  """

  use Ash.Resource,
    domain: AshStrangler.Sql.LedgerTest.Legacy,
    data_layer: AshPostgres.DataLayer,
    extensions: [AshStrangler.Twin]

  postgres do
    table "credentials"
    schema "legacy"
    repo AshStrangler.Sql.LedgerTestRepo
    migrate? false
  end

  attributes do
    attribute :id, :integer, primary_key?: true, allow_nil?: false
    attribute :login, :string
    attribute :salt, :string
    attribute :crypted_password, :string
  end

  actions do
    defaults [:read]
  end
end

defmodule AshStrangler.Sql.LedgerTest.Legacy.Users do
  @moduledoc "The twin every fixture in this file maps onto."
  use Ash.Resource,
    domain: AshStrangler.Sql.LedgerTest.Legacy,
    data_layer: AshPostgres.DataLayer,
    extensions: [AshStrangler.Twin]

  postgres do
    table "users"
    schema "legacy"
    repo AshStrangler.Sql.LedgerTestRepo
    migrate? false
  end

  # The legacy table also holds `password_digest`. Declaring it secret keeps it
  # off the twin, and so out of the ledger's row image below.
  twin do
    secrets [:password_digest]
  end

  attributes do
    attribute :id, :integer, primary_key?: true, allow_nil?: false
    attribute :login, :string
    attribute :email, :string
  end

  actions do
    defaults [:read]
  end
end

defmodule AshStrangler.Sql.LedgerTest.LedgeredUser do
  @moduledoc "The golden-SQL fixture: `ledger?` on, with its own wake channel."

  @namespace "6b1e8b2c-6f6d-4a4a-9f1a-5b0e0d3c4a71"

  use Ash.Resource,
    domain: nil,
    validate_domain_inclusion?: false,
    data_layer: AshPostgres.DataLayer,
    extensions: [AshStrangler.Resource]

  postgres do
    table "users"
    schema "strangler"
    repo AshStrangler.Sql.LedgerTestRepo
    migrate? false
  end

  attributes do
    attribute :id, :uuid, primary_key?: true, allow_nil?: false, writable?: false
    attribute :login, :string, public?: true
    attribute :email, :ci_string, public?: true
  end

  strangler do
    phase :read_from_legacy

    source AshStrangler.Sql.LedgerTest.Legacy.Users do
      notify? true
      ledger?(true)
      notify_channel "ledger_test_channel"

      key :id, from: :id, strategy: {:uuid_v5, namespace: @namespace}
      map :login, from: :login
      map :email, from: :email
    end
  end
end

defmodule AshStrangler.Sql.LedgerTest.AlsoLedgeredUser do
  @moduledoc """
  A second resource over the SAME twin -- the case the "one ledger per
  relation" invariant rests on. Its ledger DDL must be byte-identical to the
  first fixture's, because the table, function and trigger names are pure
  functions of `schema.table` and nothing else.
  """

  @namespace "6b1e8b2c-6f6d-4a4a-9f1a-5b0e0d3c4a71"

  use Ash.Resource,
    domain: nil,
    validate_domain_inclusion?: false,
    data_layer: AshPostgres.DataLayer,
    extensions: [AshStrangler.Resource]

  postgres do
    table "also_ledgered"
    schema "strangler"
    repo AshStrangler.Sql.LedgerTestRepo
    migrate? false
  end

  attributes do
    attribute :id, :uuid, primary_key?: true, allow_nil?: false, writable?: false
    attribute :login, :string, public?: true
  end

  strangler do
    phase :read_from_legacy

    source AshStrangler.Sql.LedgerTest.Legacy.Users do
      notify? true
      ledger?(true)
      notify_channel "ledger_test_channel"

      key :id, from: :id, strategy: {:uuid_v5, namespace: @namespace}
      map :login, from: :login
    end
  end
end

defmodule AshStrangler.Sql.LedgerTest.NotifyOnlyUser do
  @moduledoc "Did not opt into the ledger; `Notify` must keep serving it."

  @namespace "6b1e8b2c-6f6d-4a4a-9f1a-5b0e0d3c4a71"

  use Ash.Resource,
    domain: nil,
    validate_domain_inclusion?: false,
    data_layer: AshPostgres.DataLayer,
    extensions: [AshStrangler.Resource]

  postgres do
    table "notify_only"
    schema "strangler"
    repo AshStrangler.Sql.LedgerTestRepo
    migrate? false
  end

  attributes do
    attribute :id, :uuid, primary_key?: true, allow_nil?: false, writable?: false
    attribute :login, :string, public?: true
  end

  strangler do
    phase :read_from_legacy

    source AshStrangler.Sql.LedgerTest.Legacy.Users do
      notify? true

      key :id, from: :id, strategy: {:uuid_v5, namespace: @namespace}
      map :login, from: :login
    end
  end
end

defmodule AshStrangler.Sql.LedgerTest.OmittedUser do
  @moduledoc """
  `ledger?` with `ledger_omit`: the row image leaves the credential columns
  out entirely.

  One entry is a legacy column name and the other a twin attribute, which are
  the same thing here and therefore test both spellings of the same resolution.
  """

  @namespace "6b1e8b2c-6f6d-4a4a-9f1a-5b0e0d3c4a71"

  use Ash.Resource,
    domain: nil,
    validate_domain_inclusion?: false,
    data_layer: AshPostgres.DataLayer,
    extensions: [AshStrangler.Resource]

  postgres do
    table "omitted"
    schema "strangler"
    repo AshStrangler.Sql.LedgerTestRepo
    migrate? false
  end

  attributes do
    attribute :id, :uuid, primary_key?: true, allow_nil?: false, writable?: false
    attribute :login, :string, public?: true
  end

  strangler do
    phase :read_from_legacy

    source AshStrangler.Sql.LedgerTest.Legacy.Credentials do
      notify? true
      ledger?(true)
      ledger_omit([:salt, :crypted_password])
      notify_channel "ledger_omit_test_channel"

      key :id, from: :id, strategy: {:uuid_v5, namespace: @namespace}
      map :login, from: :login
    end
  end
end

defmodule AshStrangler.Sql.LedgerTest do
  @moduledoc """
  Golden-SQL tests for the change ledger -- no database, no live connection,
  the same discipline as `AshStrangler.Sql.ViewTest`: DSL in, SQL out, checked
  as a fixture.

  What these assert that the verifier cannot: that the DDL is what it claims
  to be. The trigger's insert must sit before the wake in the same function;
  the payload must be `wake:<id>` and nothing bigger; the names must derive
  from `schema.table` alone, which is what makes one ledger table per relation
  hold by construction rather than by convention.
  """

  use ExUnit.Case, async: true

  alias AshStrangler.Sql.{Ledger, Notify}

  alias AshStrangler.Sql.LedgerTest.{
    AlsoLedgeredUser,
    LedgeredUser,
    NotifyOnlyUser,
    OmittedUser
  }

  @table ~s("legacy_change_events")

  describe "build/1" do
    test "emits nothing for a resource that did not opt in" do
      # Off by default, like `notify?`: the trigger inserts into the legacy
      # application's transaction on every write, and that cost is a decision
      # for the mapping's author, not a package default.
      assert Ledger.build(NotifyOnlyUser) == []
    end

    test "emits table, index, function and trigger, in dependency order" do
      names = LedgeredUser |> Ledger.build() |> Enum.map(& &1.name)

      assert names == [
               :strangler_ledger_events_table,
               :strangler_ledger_events_index,
               :strangler_ledger_events_traceparent,
               :strangler_ledger_legacy_users_function,
               :strangler_ledger_legacy_users_trigger
             ]
    end

    test "replaces the notify statements rather than joining them" do
      # A second trigger would double every legacy write's pg_notify while
      # announcing the same fact twice. One write, one trigger, one notify.
      assert Notify.build(LedgeredUser) == []

      assert [
               %{name: :strangler_notify_only_notify_function},
               %{name: :strangler_notify_only_notify_trigger}
             ] =
               Notify.build(NotifyOnlyUser)
    end
  end

  describe "the table" do
    setup do
      [_table, _index, _traceparent, _function, trigger] =
        statements = Ledger.build(LedgeredUser)

      {:ok, statements: statements, trigger: trigger}
    end

    test "carries every column the drain and the audit read", %{statements: [table | _]} do
      assert table.up == """
             CREATE TABLE IF NOT EXISTS #{@table} (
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

      assert table.down == "DROP TABLE IF EXISTS #{@table};"
    end

    test "is one SQL command, as the extended protocol demands", %{statements: [table, index | _]} do
      for statement <- [table, index] do
        refute statement.up |> String.trim_trailing() |> String.trim_trailing(";") =~ ";"
      end
    end

    test "the trace context column is its own statement, so an existing ledger gets it", %{
      statements: [table, _index, traceparent | _]
    } do
      # CREATE TABLE IF NOT EXISTS does nothing to a ledger an earlier version
      # created; the ALTER reaches it, and the table statement is unchanged.
      refute table.up =~ "traceparent"

      assert traceparent.name == :strangler_ledger_events_traceparent

      assert traceparent.up ==
               "ALTER TABLE #{@table} ADD COLUMN IF NOT EXISTS traceparent text\n"

      assert traceparent.down ==
               "ALTER TABLE IF EXISTS #{@table} DROP COLUMN IF EXISTS traceparent;"
    end

    test "the index is partial on unprocessed rows", %{statements: [_table, index | _]} do
      # The drain's whole world is `WHERE processed_at IS NULL`, so processed
      # rows drop out of the index instead of accumulating in it forever.
      assert index.up == """
             CREATE INDEX IF NOT EXISTS legacy_change_events_unprocessed_idx
               ON #{@table} (processed_at)
               WHERE processed_at IS NULL
             """

      assert index.down ==
               "DROP INDEX IF EXISTS \"legacy_change_events_unprocessed_idx\";"
    end

    test "the function writes the event and wakes the drain, transactionally", %{
      statements: [_table, _index, _traceparent, function | _]
    } do
      assert function.up == """
             CREATE OR REPLACE FUNCTION "strangler_ledger_legacy_users"() RETURNS trigger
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
                   old_row := jsonb_build_object('id', OLD."id", 'login', OLD."login", 'email', OLD."email");
                   new_row := NULL;
                   changed := NULL;
                 ELSIF (TG_OP = 'INSERT') THEN
                   old_row := NULL;
                   new_row := jsonb_build_object('id', NEW."id", 'login', NEW."login", 'email', NEW."email");
                   changed := new_row;
                 ELSE
                   old_row := jsonb_build_object('id', OLD."id", 'login', OLD."login", 'email', OLD."email");
                   new_row := jsonb_build_object('id', NEW."id", 'login', NEW."login", 'email', NEW."email");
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
                 INSERT INTO #{@table}
                   (source_schema, source_table, operation, primary_key, old_row, new_row,
                    changed_columns, transaction_id, transaction_timestamp,
                    source_system, source_correlation_id, source_request_id, source_user,
                    actor_confidence, traceparent)
                 VALUES
                   (TG_TABLE_SCHEMA, TG_TABLE_NAME, lower(TG_OP),
                    jsonb_build_object('id', affected.id),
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
                 PERFORM pg_notify('ledger_test_channel', 'wake:' || event_id);
               EXCEPTION WHEN OTHERS THEN
                 RAISE WARNING 'ash_strangler ledger for %.% skipped: % (%)',
                   TG_TABLE_SCHEMA, TG_TABLE_NAME, SQLERRM, SQLSTATE;
               END;

               -- The return value of an AFTER row trigger is ignored.
               RETURN NULL;
             END $strangler$ LANGUAGE plpgsql;
             """

      assert function.down ==
               "DROP FUNCTION IF EXISTS \"strangler_ledger_legacy_users\"() CASCADE;"
    end

    test "the trigger attaches to the relation the twin names", %{trigger: trigger} do
      assert trigger.up == """
             CREATE OR REPLACE TRIGGER "strangler_ledger_legacy_users"
               AFTER INSERT OR UPDATE OR DELETE ON legacy.users
               FOR EACH ROW EXECUTE FUNCTION "strangler_ledger_legacy_users"();
             """

      # The legacy table is not ours to assume still exists.
      assert trigger.down =~ "to_regclass('legacy.users')"
      assert trigger.down =~ "DROP TRIGGER IF EXISTS"
    end
  end

  describe "one ledger table per relation, by construction" do
    test "two resources over one twin emit byte-identical ledger DDL" do
      # The verifier cannot check this -- a Spark verifier sees one resource's
      # DSL, and the second resource compiles in a module the first never
      # sees. It holds because the names derive from schema.table alone, and
      # this is the test that says so.
      ours = Ledger.build(LedgeredUser)
      theirs = Ledger.build(AlsoLedgeredUser)

      assert Enum.map(ours, & &1.up) == Enum.map(theirs, & &1.up)
      assert Enum.map(ours, & &1.down) == Enum.map(theirs, & &1.down)
    end

    test "a migration covering both resources emits the ledger DDL once" do
      source =
        AshStrangler.Migration.render("Elixir.LedgerRenderTest", [LedgeredUser, AlsoLedgeredUser])

      # One CREATE TABLE, one index, one function, one trigger -- render
      # deduplicates byte-identical statements, and byte-identical is what the
      # derivation guarantees.
      # One CREATE TABLE for the ledger (the observation store contributes its
      # own two tables, and render deduplicates byte-identical statements
      # across the resources -- which is the "one table per relation" claim:
      # byte-identical is what the derivation guarantees).
      assert source
             |> String.split(~s|CREATE TABLE IF NOT EXISTS "legacy_change_events"|)
             |> length() == 2

      assert source
             |> String.split("CREATE OR REPLACE TRIGGER \"strangler_ledger_legacy_users\"")
             |> length() == 2
    end
  end

  describe "ledger_omit" do
    setup do
      statements = Ledger.build(OmittedUser)

      {:ok,
       statements: statements,
       function:
         Enum.find(statements, &(&1.name == :strangler_ledger_legacy_credentials_function))}
    end

    test "leaves the named columns out of the image, key and all", %{statements: statements} do
      # No key, not `NULL`: `refute =~` over every statement is stronger than
      # checking `jsonb_build_object`, because it also catches a column that
      # crept back in through a second rendering of the image.
      sql = Enum.map_join(statements, "\n", & &1.up)

      refute sql =~ "salt"
      refute sql =~ "crypted_password"

      # The mechanism is the image list, not a rewrite of the SQL: the omitted
      # columns never reach `jsonb_build_object`.
      assert Ledger.image_columns(OmittedUser) == ["id", "login"]
    end

    test "keeps every other column, on OLD and NEW, for all three branches", %{
      function: function
    } do
      up = function.up

      # DELETE: an OLD image. INSERT: a NEW image. UPDATE: both. A column that
      # vanished from one branch would leave `changed_columns` comparing a
      # missing key to nothing.
      assert up =~ ~s|'id', OLD."id"|
      assert up =~ ~s|'login', OLD."login"|
      assert up =~ ~s|'id', NEW."id"|
      assert up =~ ~s|'login', NEW."login"|
    end

    test "the image built from the declaration and the one in the SQL agree", %{
      function: function
    } do
      # One source of truth: `image_columns/1` is what the function renders, so
      # a drift between them is a drift between this assertion and the last.
      for column <- Ledger.image_columns(OmittedUser) do
        assert function.up =~ ~s|'#{column}', OLD."#{column}"|
        assert function.up =~ ~s|'#{column}', NEW."#{column}"|
      end
    end
  end

  describe "Migration.statements/1 composition" do
    test "the ledger statements flow through, and the notify ones do not" do
      names = LedgeredUser |> AshStrangler.Migration.statements() |> Enum.map(& &1.name)

      assert :strangler_ledger_events_table in names
      assert :strangler_ledger_legacy_users_function in names
      refute :strangler_legacy_users_notify_function in names
      refute :strangler_legacy_users_notify_trigger in names
    end

    test "the table statement precedes the trigger that inserts into it" do
      names = LedgeredUser |> AshStrangler.Migration.statements() |> Enum.map(& &1.name)

      assert names |> Enum.find_index(&(&1 == :strangler_ledger_events_table)) <
               names |> Enum.find_index(&(&1 == :strangler_ledger_legacy_users_trigger))
    end
  end
end

# SPDX-FileCopyrightText: 2026 Luke Galea
#
# SPDX-License-Identifier: MIT

defmodule AshStrangler.UnionWriteTest do
  @moduledoc """
  `:dual_write` writes through a union view where the declared columns do not
  line up one to one with the legacy columns: a declared type that differs from
  the legacy type, a column read from the legacy column that forms the key, an
  insert routed into the legacy table with `insert_through`, and columns kept as
  keys of a jsonb column (`json_key`). DDL runs inside the sandbox transaction.
  """

  use AshStrangler.DataCase, async: false

  defp q!(sql, params \\ []), do: TestRepo.query!(sql, params, mode: :savepoint).rows

  defp install!(columns, maps, opts \\ []) do
    n = System.unique_integer([:positive])

    ddl = opts[:table] || "id integer PRIMARY KEY, name text, code integer"
    q!("CREATE TABLE clinic_union.fix#{n} (#{ddl})")

    seed = if Keyword.has_key?(opts, :seed), do: opts[:seed], else: "2, 'ada', 7"
    if seed, do: q!("INSERT INTO clinic_union.fix#{n} VALUES (#{seed})")

    attributes =
      opts[:attributes] ||
        """
        attribute :id, :integer, primary_key?: true, allow_nil?: false, public?: true
        attribute :name, :string, public?: true
        attribute :code, :integer, public?: true
        """

    Code.compile_string("""
    defmodule AshStrangler.UnionWriteTest.Twin#{n} do
      use Ash.Resource,
        domain: AshStrangler.Test.Clinic.Legacy,
        data_layer: AshPostgres.DataLayer,
        extensions: [AshStrangler.Twin]

      postgres do
        table "fix#{n}"
        schema "clinic_union"
        repo AshStrangler.TestRepo
        migrate? false
      end

      attributes do
        #{String.trim(attributes)}
      end

      actions do
        defaults [:read]
      end
    end

    defmodule AshStrangler.UnionWriteTest.Union#{n} do
      use AshStrangler.Union

      union do
        schema "clinic_union"
        view "fixv#{n}"
        #{opts[:union]}
        #{columns}

        legacy :north do
          twin AshStrangler.UnionWriteTest.Twin#{n}
          phase #{inspect(opts[:phase] || :dual_write)}
          refused_because "north writes"
          key :id, strategy: {:uuid_v5, namespace: "6b1e0c1e-7a54-5d8e-9b1a-3f6f1c9d2a10"}
          #{maps}
          #{opts[:branch]}
        end

        owned :native
      end
    end
    """)

    if opts[:ledger?] do
      Code.compile_string("""
      defmodule AshStrangler.UnionWriteTest.Ledger#{n} do
        use Ash.Resource,
          domain: AshStrangler.Test.Clinic.Legacy,
          data_layer: AshPostgres.DataLayer,
          extensions: [AshStrangler.Resource]

        postgres do
          table "ledger_view#{n}"
          schema "clinic_union"
          repo AshStrangler.TestRepo
          migrate? false
        end

        attributes do
          attribute :id, :uuid, primary_key?: true, allow_nil?: false, writable?: false
          attribute :name, :string, public?: true
        end

        actions do
          defaults [:read]
        end

        strangler do
          phase :read_from_legacy

          source AshStrangler.UnionWriteTest.Twin#{n} do
            notify? true
            ledger? true
            notify_channel "union_write_ledger_#{n}"

            key :id, from: :id, strategy: {:uuid_v5, namespace: "6b1e8b2c-6f6d-4a4a-9f1a-5b0e0d3c4a71"}

            map :name, from: :name
          end
        end
      end
      """)

      ledger = Module.concat(AshStrangler.UnionWriteTest, "Ledger#{n}")

      for %{up: up} <- AshStrangler.Sql.Ledger.build(ledger), do: q!(up)
    end

    union = Module.concat(AshStrangler.UnionWriteTest, "Union#{n}")
    for %{up: up} <- AshStrangler.Migration.statements(union), do: q!(up)
    {"clinic_union.fixv#{n}", "clinic_union.fix#{n}", union}
  end

  test "a declared type that differs from the legacy type is cast back on write" do
    {view, table, _union} =
      install!(
        "column :display, :string\ncolumn :code, :string",
        "map :display, from: :name\nmap :code, from: :code"
      )

    q!("UPDATE #{view} SET display = 'Ada L' WHERE display = 'ada'")
    assert [["Ada L", 7]] = q!("SELECT name, code FROM #{table}")

    q!("UPDATE #{view} SET code = '9'")
    assert [["Ada L", 9]] = q!("SELECT name, code FROM #{table}")
  end

  test "a column read from the legacy key column is read-only; the row is not re-keyed" do
    {view, table, _union} =
      install!(
        "column :legacy_no, :integer\ncolumn :display, :string",
        "map :legacy_no, from: :id\nmap :display, from: :name"
      )

    assert_raise Postgrex.Error, ~r/forms the row's key/, fn ->
      q!("UPDATE #{view} SET legacy_no = 50 WHERE legacy_no = 2")
    end

    assert [[2]] = q!("SELECT id FROM #{table}")

    assert [[id, 2, "Ada"]] =
             q!("UPDATE #{view} SET display = 'Ada' RETURNING id, legacy_no, display")

    assert is_binary(id)
  end

  defp refused!(fun) do
    error = assert_raise Postgrex.Error, fun
    "ash_error: " <> json = error.postgres.message
    assert %{"exception" => "Elixir.AshStrangler.Error.BranchWriteRefused"} = Jason.decode!(json)
    Jason.decode!(json)["input"]
  end

  test "a not_written_back column is accepted, dropped, and reads the legacy value" do
    {view, table, _} =
      install!(
        "column :display, :string\ncolumn :code, :string\ncolumn :stamp, :string",
        "map :display, from: :name\nmap :code, from: :code\nmap :stamp, from: :name",
        branch: ~S|not_written_back [:code, :stamp], because: "legacy stamps these"|
      )

    q!("UPDATE #{view} SET display = 'Ada L', code = '99', stamp = 'x'")
    assert [["Ada L", 7]] = q!("SELECT name, code FROM #{table}")
    assert [["Ada L", "7"]] = q!("SELECT display, code FROM #{view}")
  end

  test "an extension column round-trips and the legacy table is not written for it" do
    {view, table, union} =
      install!(
        "column :display, :string\ncolumn :template, :string",
        "map :display, from: :name\nextension [:template]"
      )

    assert [[nil]] = q!("SELECT template FROM #{view}")

    q!("UPDATE #{view} SET template = 'tpl-1'")
    assert [["tpl-1"]] = q!("SELECT template FROM #{view}")

    q!("UPDATE #{view} SET template = 'tpl-2', display = 'Ada L'")
    assert [["tpl-2", "Ada L"]] = q!("SELECT template, display FROM #{view}")
    assert [["Ada L"]] = q!("SELECT name FROM #{table}")

    assert [[1]] =
             q!("SELECT count(*)::int FROM #{AshStrangler.Union.Info.extension_table(union)}")
  end

  test "an update that changes only extension columns issues no write to the legacy table" do
    {view, table, _} = install!("column :template, :string", "extension [:template]")

    [[xmin]] = q!("SELECT xmin::text FROM #{table}")
    q!("UPDATE #{view} SET template = 'tpl-1'")
    assert [["tpl-1"]] = q!("SELECT template FROM #{view}")
    assert [[^xmin]] = q!("SELECT xmin::text FROM #{table}")
  end

  test "an update assigns only the columns it changes, so a concurrent legacy commit survives" do
    {view, table, _} =
      install!(
        "column :display, :string\ncolumn :code, :string\ncolumn :template, :string",
        "map :display, from: :name\nmap :code, from: :code\nextension [:template]"
      )

    # `bump` stands for a legacy commit landing after the statement scanned the view: the trigger's
    # NEW and OLD still carry the old values of the columns this statement does not set.
    q!("""
    WITH bump AS (UPDATE #{table} SET name = 'parsed', code = 99 RETURNING id)
    UPDATE #{view} SET template = 'tpl-1' FROM bump
    """)

    assert [["parsed", 99]] = q!("SELECT name, code FROM #{table}")
    assert [["tpl-1"]] = q!("SELECT template FROM #{view}")
  end

  test "an extension upsert overwrites only the extension columns it changes" do
    {view, _table, union} =
      install!(
        "column :a, :string\ncolumn :b, :string",
        "extension [:a, :b]"
      )

    q!("UPDATE #{view} SET a = 'a1', b = 'b1'")

    # A second writer's `a` lands between this statement's scan and its trigger.
    ext = AshStrangler.Union.Info.extension_table(union)

    q!("""
    WITH bump AS (UPDATE #{ext} SET a = 'a2' RETURNING 1)
    UPDATE #{view} SET b = 'b2' FROM bump
    """)

    assert [["a2", "b2"]] = q!("SELECT a, b FROM #{view}")
  end

  test "a view DELETE under refuse_delete is refused and the legacy row stays" do
    {view, table, _} =
      install!(
        "column :display, :string",
        "map :display, from: :name",
        branch: ~S|refuse_delete because: "legacy archives"|
      )

    input = refused!(fn -> q!("DELETE FROM #{view}") end)
    assert %{"operation" => "delete", "reason" => "legacy archives"} = input
    assert [[1]] = q!("SELECT count(*)::int FROM #{table}")
  end

  test "a role with only view grants can update through a security_definer union" do
    {view, table, _} =
      install!(
        "column :display, :string",
        "map :display, from: :name",
        union: "security_definer true"
      )

    role = "strangler_viewer_#{System.unique_integer([:positive])}"
    q!("CREATE ROLE #{role}")
    q!("GRANT USAGE ON SCHEMA clinic_union TO #{role}")
    q!("GRANT SELECT, UPDATE ON #{view} TO #{role}")

    q!("SET LOCAL ROLE #{role}")
    q!("UPDATE #{view} SET display = 'Ada L'")
    q!("RESET ROLE")
    assert [["Ada L"]] = q!("SELECT name FROM #{table}")
  end

  test "without security_definer the same role cannot update" do
    {view, _table, _} = install!("column :display, :string", "map :display, from: :name")
    role = "strangler_viewer_#{System.unique_integer([:positive])}"
    q!("CREATE ROLE #{role}")
    q!("GRANT USAGE ON SCHEMA clinic_union TO #{role}")
    q!("GRANT SELECT, UPDATE ON #{view} TO #{role}")
    q!("SET LOCAL ROLE #{role}")

    assert_raise Postgrex.Error, ~r/permission denied/, fn ->
      q!("UPDATE #{view} SET display = 'x'")
    end

    q!("RESET ROLE")
  end

  # --- inserts through a legacy branch ------------------------------------------

  @identity_table "id integer PRIMARY KEY GENERATED BY DEFAULT AS IDENTITY, name text"
  @id_name_attributes """
  attribute :id, :integer, primary_key?: true, allow_nil?: false, public?: true
  attribute :name, :string, public?: true
  """

  test "an insert naming the branch lands in the legacy table with the mapped columns and the constants" do
    {view, table, _} =
      install!(
        "column :display, :string\ncolumn :code, :string",
        "map :display, from: :name\nmap :code, from: :code",
        table: @identity_table <> ", code integer, processed boolean, verified boolean",
        seed: nil,
        attributes:
          @id_name_attributes <>
            """
            attribute :code, :integer, public?: true
            attribute :processed, :boolean, public?: true
            attribute :verified, :boolean, public?: true
            """,
        branch:
          ~S|insert_through because: "the legacy system reads what it writes", set: [processed: true, verified: false]|
      )

    # RETURNING is the whole view row: the key, the branch, then the declared columns.
    assert [[id, "north", "ada", "9"]] =
             q!("""
             INSERT INTO #{view} (__branch, display, code) VALUES ('north', 'ada', '9')
             RETURNING *
             """)

    assert is_binary(id) and byte_size(id) == 16

    # The legacy table allocated its own key, and the route set the constants.
    assert [[legacy_id, "ada", 9, true, false]] =
             q!("SELECT id, name, code, processed, verified FROM #{table}")

    assert is_integer(legacy_id)

    # The view derives the key from the allocated legacy key, so the row reads back.
    assert [[^id, "north"]] = q!("SELECT id, __branch FROM #{view}")
  end

  test "an insert naming the branch upserts its extension columns under the new key" do
    {view, table, union} =
      install!(
        "column :display, :string\ncolumn :template, :string",
        "map :display, from: :name\nextension [:template]",
        table: @identity_table,
        seed: nil,
        attributes: @id_name_attributes,
        branch: ~S|insert_through because: "why"|
      )

    assert [[id, "north", "ada", "tpl-1"]] =
             q!("""
             INSERT INTO #{view} (__branch, display, template) VALUES ('north', 'ada', 'tpl-1')
             RETURNING *
             """)

    assert [[^id, "tpl-1"]] =
             q!("SELECT \"id\", template FROM #{AshStrangler.Union.Info.extension_table(union)}")

    assert [["ada"]] = q!("SELECT name FROM #{table}")
  end

  test "the ledger on the legacy table records one insert" do
    {view, table, _} =
      install!(
        "column :display, :string",
        "map :display, from: :name",
        table: @identity_table,
        seed: nil,
        attributes: @id_name_attributes,
        branch: ~S|insert_through because: "why"|,
        ledger?: true
      )

    source_table = String.replace_prefix(table, "clinic_union.", "")
    q!("INSERT INTO #{view} (__branch, display) VALUES ('north', 'ada')")

    assert [[1]] =
             q!(
               "SELECT count(*)::int FROM legacy_change_events WHERE source_table = $1 AND operation = 'insert'",
               [source_table]
             )

    assert [["ada"]] =
             q!(
               "SELECT new_row->>'name' FROM legacy_change_events WHERE source_table = $1 AND operation = 'insert'",
               [source_table]
             )
  end

  test "an insert naming no branch, or the owned branch, still lands in the owned table" do
    {view, table, union} =
      install!(
        "column :display, :string",
        "map :display, from: :name",
        table: @identity_table,
        seed: nil,
        attributes: @id_name_attributes,
        branch: ~S|insert_through because: "why"|
      )

    assert [[id, "ada", "native"]] =
             q!("INSERT INTO #{view} (display) VALUES ('ada') RETURNING id, display, __branch")

    assert [[id2, "bo", "native"]] =
             q!(
               "INSERT INTO #{view} (__branch, display) VALUES ('native', 'bo') RETURNING id, display, __branch"
             )

    assert [[^id, "ada"], [^id2, "bo"]] =
             q!(
               "SELECT id, display FROM #{AshStrangler.Union.Info.owned_table(union)} ORDER BY display"
             )

    assert [] = q!("SELECT 1 FROM #{table} LIMIT 1")
  end

  test "a column the insert cannot write is refused when supplied non-NULL" do
    {view, _table, _} =
      install!(
        "column :display, :string\ncolumn :stamp, :string\ncolumn :frozen, :string",
        """
        map :display, from: :name
        map :stamp, from: expr(name <> "!")
        constant :frozen, "as-is"
        """,
        table: @identity_table,
        seed: nil,
        attributes: @id_name_attributes,
        branch: ~S|insert_through because: "why"|
      )

    input =
      refused!(fn ->
        q!("INSERT INTO #{view} (__branch, display, stamp) VALUES ('north', 'ada', 'x')")
      end)

    assert %{"branch" => "north", "phase" => "dual_write", "operation" => "insert"} = input
    assert input["reason"] =~ "column stamp"
    assert input["reason"] =~ "no legacy column"

    input =
      refused!(fn ->
        q!("INSERT INTO #{view} (__branch, display, frozen) VALUES ('north', 'ada', 'x')")
      end)

    assert input["reason"] =~ "column frozen"

    input =
      refused!(fn ->
        q!(
          "INSERT INTO #{view} (__branch, id, display) VALUES ('north', gen_random_uuid(), 'ada')"
        )
      end)

    assert input["reason"] == "the key column id is allocated by the legacy table"

    # The same insert without them lands: NULL passes, and the lenses answer.
    assert [[_id, "north", "ada", "ada!", "as-is"]] =
             q!("""
             INSERT INTO #{view} (__branch, display) VALUES ('north', 'ada')
             RETURNING id, __branch, display, stamp, frozen
             """)
  end

  test "a not_written_back column is refused on insert, and the constants are still written" do
    {view, table, _} =
      install!(
        "column :display, :string\ncolumn :marked, :string",
        """
        map :display, from: :name
        map :marked, from: :code
        """,
        table: @identity_table <> ", code integer, processed boolean",
        seed: nil,
        attributes:
          @id_name_attributes <>
            """
            attribute :code, :integer, public?: true
            attribute :processed, :boolean, public?: true
            """,
        branch:
          ~S|not_written_back [:marked], because: "the legacy side stamps it"| <>
            "\n" <> ~S|insert_through because: "why", set: [processed: true]|
      )

    input =
      refused!(fn ->
        q!("INSERT INTO #{view} (__branch, display, marked) VALUES ('north', 'ada', 'x')")
      end)

    assert input["reason"] == "column marked is not written back on insert"

    assert [[_id, "north", "ada", nil]] =
             q!("""
             INSERT INTO #{view} (__branch, display) VALUES ('north', 'ada')
             RETURNING id, __branch, display, marked
             """)

    assert [["ada", true]] = q!("SELECT name, processed FROM #{table}")
  end

  test "a column a set constant claims is refused when supplied non-NULL" do
    {view, table, _} =
      install!(
        "column :display, :string\ncolumn :marked, :string",
        """
        map :display, from: :name
        map :marked, from: :code
        """,
        table: @identity_table <> ", code integer",
        seed: nil,
        attributes: @id_name_attributes <> "\nattribute :code, :integer, public?: true",
        branch: ~S|insert_through because: "why", set: [code: 7]|
      )

    input =
      refused!(fn ->
        q!("INSERT INTO #{view} (__branch, display, marked) VALUES ('north', 'ada', 'x')")
      end)

    assert input["reason"] == "column marked is set to a constant on this branch's inserts"

    q!("INSERT INTO #{view} (__branch, display) VALUES ('north', 'ada')")
    assert [[7]] = q!("SELECT code FROM #{table}")
  end

  test "an insert naming a :read_from_legacy branch is still refused with the declared reason" do
    {view, table, _} =
      install!("column :display, :string", "map :display, from: :name", phase: :read_from_legacy)

    input =
      refused!(fn -> q!("INSERT INTO #{view} (__branch, display) VALUES ('north', 'x')") end)

    assert %{"branch" => "north", "phase" => "read_from_legacy", "operation" => "insert"} = input
    assert input["reason"] == "north writes"
    assert [[1]] = q!("SELECT count(*)::int FROM #{table}")
  end

  describe "render_move/2" do
    test "renders the routed insert function, and refuses nothing else" do
      {view, table, union} =
        install!(
          "column :display, :string",
          "map :display, from: :name",
          table: @identity_table,
          seed: nil,
          attributes: @id_name_attributes,
          branch: ~S|insert_through because: "why"|
        )

      move = AshStrangler.Migration.render_move("MoveTest", [union])
      refute move =~ "CREATE TABLE"
      refute move =~ "CREATE TRIGGER"
      assert move =~ "CREATE OR REPLACE VIEW"
      assert move =~ "CREATE OR REPLACE FUNCTION"
      assert move =~ "INSERT INTO #{table}"

      statements = AshStrangler.Union.Sql.move_statements(union)
      for %{up: up} <- statements, do: q!(up)

      assert [[id, "north", "ada"]] =
               q!("""
               INSERT INTO #{view} (__branch, display) VALUES ('north', 'ada')
               RETURNING id, __branch, display
               """)

      assert is_binary(id)
      assert [["ada"]] = q!("SELECT name FROM #{table}")
    end

    test "renders no owned table and no trigger, and moves an installed union" do
      {view, table, union} = install!("column :display, :string", "map :display, from: :name")

      move = AshStrangler.Migration.render_move("MoveTest", [union])
      refute move =~ "CREATE TABLE"
      refute move =~ "CREATE TRIGGER"
      assert move =~ "CREATE OR REPLACE VIEW"
      assert move =~ "CREATE OR REPLACE FUNCTION"

      statements = AshStrangler.Union.Sql.move_statements(union)
      for %{up: up} <- statements, do: q!(up)
      q!("UPDATE #{view} SET display = 'moved'")
      assert [["moved"]] = q!("SELECT name FROM #{table}")
    end

    test "creates the extension table of a union that gained one, without an owned table" do
      {view, _table, union} =
        install!(
          "column :display, :string\ncolumn :template, :string",
          "map :display, from: :name\nextension [:template]"
        )

      q!("DROP TABLE #{AshStrangler.Union.Info.extension_table(union)} CASCADE")
      move = AshStrangler.Migration.render_move("MoveTest", [union])
      assert move =~ "CREATE TABLE IF NOT EXISTS"
      refute move =~ ~r/CREATE TABLE[^(]*_owned/
      refute move =~ "CREATE TRIGGER"
      assert is_binary(view)
    end

    test "refuses a changed column list" do
      {view, _table, union} = install!("column :display, :string", "map :display, from: :name")

      q!("DROP VIEW #{view} CASCADE")

      q!(
        "CREATE VIEW #{view} AS SELECT gen_random_uuid() AS id, 'x'::text AS \"__branch\", 'a'::text AS renamed"
      )

      error =
        assert_raise Postgrex.Error, fn ->
          for %{up: up} <- AshStrangler.Union.Sql.move_statements(union), do: q!(up)
        end

      assert error.postgres.message =~ "documentation/topics/phases.md"

      assert AshStrangler.Migration.render_move("MoveTest", [union]) =~
               "documentation/topics/phases.md"
    end
  end

  # --- columns kept as keys of a jsonb column -------------------------------------

  @keys AshStrangler.Test.Library.Keys

  defp member(n), do: AshStrangler.KeyKinds.encode(@keys, :member, [n])

  defp json_install!(opts) do
    install!(
      """
      column :display, :string
      column :member, :uuid
      column :member_ids, "uuid[]"
      column :label, :string
      column :count, :integer
      column :shout, :string
      """,
      """
      map :display, from: :name
      json_key :member, from: :metadata, key: "memberId", kind: {#{inspect(@keys)}, :member}
      json_key :member_ids, from: :metadata, key: "memberIds", kind: {#{inspect(@keys)}, :member}, list?: true
      json_key :label, from: :metadata, key: "label", type: :text
      json_key :count, from: :metadata, key: "count"
      map :shout, from: expr(name <> "!")
      """,
      Keyword.merge(
        [
          table: @identity_table <> ", metadata jsonb",
          attributes: @id_name_attributes <> "attribute :metadata, :map, public?: true",
          branch: ~S|insert_through because: "the legacy system reads what it writes"|
        ],
        opts
      )
    )
  end

  defp metadata!(table), do: List.flatten(q!("SELECT metadata FROM #{table} ORDER BY id"))

  defp connect! do
    opts = Keyword.take(TestRepo.config(), [:hostname, :port, :username, :password, :database])
    {:ok, conn} = Postgrex.start_link(opts)
    conn
  end

  # Returns once a statement on `relation` waits for a lock; flunks after 5 seconds.
  defp await_lock_wait!(conn, relation, deadline \\ System.monotonic_time(:millisecond) + 5_000) do
    %{rows: [[waiting]]} =
      Postgrex.query!(
        conn,
        "SELECT count(*) FROM pg_stat_activity WHERE wait_event_type = 'Lock' AND query LIKE $1",
        ["%#{relation}%"]
      )

    cond do
      waiting > 0 ->
        :ok

      System.monotonic_time(:millisecond) > deadline ->
        flunk("no statement on #{relation} waited for a lock")

      true ->
        Process.sleep(10)
        await_lock_wait!(conn, relation, deadline)
    end
  end

  describe "json_key" do
    test "reads one key of a jsonb column behind the guards: a value, a packed key, a list of them" do
      {view, table, union} = json_install!(seed: nil)

      q!("""
      INSERT INTO #{table} (id, name, metadata) VALUES
        (1, 'a', '{"memberId": 7, "memberIds": [1, 2.5, "x", 3, 3000000000], "label": "ada", "count": 4}'),
        (2, 'b', '{"memberId": 12.5, "memberIds": 5, "label": 9, "count": 1e10}'),
        (3, 'c', '{"memberId": "7", "label": null}'),
        (4, 'd', NULL)
      """)

      {m7, m1, m3} = {member(7), member(1), member(3)}

      # A fraction or a number past the part's range reads NULL, and is a NULL element in a list;
      # a list drops what is not a number; anything but an array is the empty list.
      assert [
               ["a", ^m7, [^m1, nil, ^m3, nil], "ada", 4],
               ["b", nil, [], nil, nil],
               ["c", nil, [], nil, nil],
               ["d", nil, [], nil, nil]
             ] =
               q!(
                 "SELECT display, member::text, member_ids::text[], label, count FROM #{view} ORDER BY display"
               )

      # For a host verifier, the column is an expression over the twin's columns.
      assert AshStrangler.Union.Info.lens_kinds(union, :north)[:member] == :expression
    end

    test "an insert through the branch writes the supplied keys into the new row's jsonb column" do
      {view, table, _} = json_install!(seed: nil)
      {m7, m1, m2} = {member(7), member(1), member(2)}

      assert [["north", "ada", ^m7, [^m1, ^m2], "x", nil]] =
               q!("""
               INSERT INTO #{view} (__branch, display, member, member_ids, label)
               VALUES ('north', 'ada', '#{m7}', ARRAY['#{m1}', '#{m2}']::uuid[], 'x')
               RETURNING __branch, display, member::text, member_ids::text[], label, count
               """)

      # The NULL column writes no key.
      assert [%{"memberId" => 7, "memberIds" => [1, 2], "label" => "x"} = metadata] =
               metadata!(table)

      refute Map.has_key?(metadata, "count")
    end

    test "an insert through the branch keeps the legacy column's default and its other keys" do
      {view, table, _} =
        json_install!(
          seed: nil,
          table: @identity_table <> ~S|, metadata jsonb NOT NULL DEFAULT '{"schema": 2}'|
        )

      q!(
        "INSERT INTO #{view} (__branch, display, member) VALUES ('north', 'ada', '#{member(7)}')"
      )

      q!("INSERT INTO #{view} (__branch, display) VALUES ('north', 'bo')")

      assert metadata!(table) == [%{"memberId" => 7, "schema" => 2}, %{"schema" => 2}]
    end

    test "an insert through the branch writes the keys in the legacy INSERT itself" do
      {view, table, _} =
        json_install!(seed: nil, table: @identity_table <> ", metadata jsonb NOT NULL")

      q!(
        "INSERT INTO #{view} (__branch, display, member) VALUES ('north', 'ada', '#{member(7)}')"
      )

      assert metadata!(table) == [%{"memberId" => 7}]
    end

    test "an insert through the branch records one ledger event, which carries the keys" do
      {view, table, _} = json_install!(seed: nil, ledger?: true)
      source_table = String.replace_prefix(table, "clinic_union.", "")

      q!(
        "INSERT INTO #{view} (__branch, display, member) VALUES ('north', 'ada', '#{member(7)}')"
      )

      assert [["insert", "7"]] =
               q!(
                 "SELECT operation, new_row->'metadata'->>'memberId' FROM legacy_change_events WHERE source_table = $1",
                 [source_table]
               )
    end

    test "an insert whose key does not decode is refused before the legacy row is inserted" do
      {view, table, _} = json_install!(seed: nil)

      assert_raise Postgrex.Error, ~r/not a key of this kind/, fn ->
        q!(
          "INSERT INTO #{view} (__branch, display, member) VALUES ('north', 'x', gen_random_uuid())"
        )
      end

      # A draw from the identity sequence is not rolled back, so the next row taking id 1 shows
      # the refused insert never reached the legacy INSERT.
      q!("INSERT INTO #{view} (__branch, display) VALUES ('north', 'bo')")
      assert q!("SELECT id FROM #{table}") == [[1]]
    end

    test "a legacy default that is not a JSON object refuses an insert of its keys" do
      {view, table, _} =
        json_install!(seed: nil, table: @identity_table <> ~S|, metadata jsonb DEFAULT '[]'|)

      assert refused!(fn ->
               q!(
                 "INSERT INTO #{view} (__branch, display, member) VALUES ('north', 'ada', '#{member(7)}')"
               )
             end)["reason"] ==
               "the legacy column metadata's default is not a JSON object, so member cannot be written into it"

      # With no key supplied the column keeps its default.
      q!("INSERT INTO #{view} (__branch, display) VALUES ('north', 'bo')")
      assert [[[]]] = q!("SELECT metadata FROM #{table}")
    end

    test "a generated legacy jsonb column refuses every insert through the branch" do
      {view, table, _} =
        json_install!(
          seed: nil,
          table: @identity_table <> ~S|, metadata jsonb GENERATED ALWAYS AS ('{"n": 1}') STORED|
        )

      for insert <- [
            "INSERT INTO #{view} (__branch, display, member) VALUES ('north', 'ada', '#{member(7)}')",
            "INSERT INTO #{view} (__branch, display) VALUES ('north', 'bo')"
          ] do
        assert refused!(fn -> q!(insert) end)["reason"] ==
                 "the legacy column metadata is generated, so no key can be written into it"
      end

      assert q!("SELECT count(*) FROM #{table}") == [[0]]
    end

    test "an update sets only the keys whose column changed, and keeps every other key" do
      {view, table, _} =
        json_install!(seed: ~S|1, 'ada', '{"memberId": 7, "label": "a", "other": "kept"}'|)

      q!("UPDATE #{view} SET member = '#{member(9)}'")
      assert [%{"memberId" => 9, "label" => "a", "other" => "kept"}] = metadata!(table)

      # A legacy commit to another key lands between this statement's scan and its trigger.
      q!("""
      WITH bump AS (UPDATE #{table} SET metadata = metadata || '{"label": "b"}' RETURNING id)
      UPDATE #{view} SET member_ids = ARRAY['#{member(1)}']::uuid[] FROM bump
      """)

      assert [%{"memberId" => 9, "memberIds" => [1], "label" => "b", "other" => "kept"}] =
               metadata!(table)

      # NULL removes the key.
      q!("UPDATE #{view} SET label = NULL, member = NULL")
      assert [%{"memberIds" => [1], "other" => "kept"} = metadata] = metadata!(table)
      refute Map.has_key?(metadata, "label") or Map.has_key?(metadata, "memberId")

      # A NULL column takes the keys as a new object.
      q!("UPDATE #{table} SET metadata = NULL")
      q!("UPDATE #{view} SET member = '#{member(4)}'")
      assert [%{"memberId" => 4} = metadata] = metadata!(table)
      assert map_size(metadata) == 1
    end

    test "a value that does not decode, a NULL element and an undeclared expression are refused" do
      {view, table, _} = json_install!(seed: ~S|100, 'ada', '{"memberId": 7}'|)

      assert_raise Postgrex.Error, ~r/not a key of this kind/, fn ->
        q!("UPDATE #{view} SET member = gen_random_uuid()")
      end

      assert_raise Postgrex.Error, ~r/not a key of this kind/, fn ->
        q!(
          "INSERT INTO #{view} (__branch, display, member) VALUES ('north', 'x', gen_random_uuid())"
        )
      end

      assert [[1]] = q!("SELECT count(*)::int FROM #{table}")

      null_element = "column member_ids has a NULL element, which has no legacy value to write"

      input =
        refused!(fn ->
          q!("UPDATE #{view} SET member_ids = ARRAY['#{member(1)}', NULL]::uuid[]")
        end)

      assert %{"operation" => "update", "reason" => ^null_element} = input

      input =
        refused!(fn ->
          q!(
            "INSERT INTO #{view} (__branch, display, member_ids) VALUES ('north', 'bo', ARRAY[NULL]::uuid[])"
          )
        end)

      assert %{"operation" => "insert", "reason" => ^null_element} = input

      assert refused!(fn -> q!("UPDATE #{view} SET shout = 'x'") end)["reason"] ==
               "column shout has no legacy column to write on this branch"

      assert refused!(fn ->
               q!("INSERT INTO #{view} (__branch, display, shout) VALUES ('north', 'bo', 'x')")
             end)["reason"] == "column shout has no legacy column to write on this branch"

      assert [%{"memberId" => 7}] = metadata!(table)
    end

    test "a stored value that is not a JSON object refuses an update of its keys" do
      {view, table, _} = json_install!(seed: ~S|1, 'ada', '[1]'|)

      assert refused!(fn -> q!("UPDATE #{view} SET member = '#{member(1)}'") end)["reason"] ==
               "the legacy column metadata is not a JSON object, so member cannot be written into it"

      # A write of another column still lands, and the stored value stays.
      q!("UPDATE #{view} SET display = 'Ada'")
      assert [["Ada", [1]]] = q!("SELECT name, metadata FROM #{table}")
    end

    # Outside the sandbox: a second connection must see the tables, and commit while the
    # update waits for its row lock.
    test "a stored value that stops being a JSON object while the update waits is refused" do
      Ecto.Adapters.SQL.Sandbox.unboxed_run(TestRepo, fn ->
        {:ok, {view, table, union}} =
          TestRepo.transaction(fn -> json_install!(seed: ~S|1, 'ada', '{"memberId": 7}'|) end)

        # The test process is gone by on_exit, and with it the linked connection below, so its
        # transaction is rolled back before the DDL, whatever failed.
        on_exit(fn ->
          conn = connect!()

          for %{down: down} <- Enum.reverse(AshStrangler.Migration.statements(union)),
              do: Postgrex.query!(conn, down, [])

          Postgrex.query!(conn, "DROP TABLE #{table}", [])
        end)

        legacy = connect!()
        Postgrex.query!(legacy, "BEGIN", [])
        Postgrex.query!(legacy, "UPDATE #{table} SET metadata = '[1]'", [])

        commit =
          Task.async(fn ->
            await_lock_wait!(connect!(), view)
            Postgrex.query!(legacy, "COMMIT", [])
          end)

        input =
          refused!(fn -> TestRepo.query!("UPDATE #{view} SET member = '#{member(9)}'") end)

        # Longer than the 5 seconds await_lock_wait! polls for.
        Task.await(commit, 15_000)

        assert input["reason"] ==
                 "the legacy column metadata is not a JSON object, so member cannot be written into it"

        assert [[[1]]] = TestRepo.query!("SELECT metadata FROM #{table}").rows
      end)
    end

    test "a stored list the column does not read whole refuses an update of the list" do
      {view, table, _} = json_install!(seed: ~S|1, 'ada', '{"memberIds": [1, 2.5, "x", 3]}'|)

      reason =
        "key memberIds of the legacy column metadata holds a value member_ids does not read, " <>
          "so member_ids cannot be written into it"

      assert refused!(fn ->
               q!("UPDATE #{view} SET member_ids = ARRAY['#{member(1)}', '#{member(3)}']::uuid[]")
             end)["reason"] == reason

      q!(~s|UPDATE #{table} SET metadata = '{"memberIds": 5}'|)

      assert refused!(fn ->
               q!("UPDATE #{view} SET member_ids = ARRAY['#{member(1)}']::uuid[]")
             end)["reason"] == reason

      # A write of another key still lands, and the stored list stays.
      q!("UPDATE #{view} SET member = '#{member(7)}'")
      assert [%{"memberId" => 7, "memberIds" => 5}] = metadata!(table)
    end
  end
end

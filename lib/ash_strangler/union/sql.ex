# SPDX-FileCopyrightText: 2026 Luke Galea
#
# SPDX-License-Identifier: MIT

defmodule AshStrangler.Union.Sql do
  @moduledoc """
  The SQL of an `AshStrangler.Union`: the owned table, a key index per legacy
  branch, the `UNION ALL` view and the `INSTEAD OF` triggers.

  Statements are `%{name:, up:, down:}`, one SQL command each, in dependency
  order (see `AshStrangler.Migration`). Everything a branch reads goes through
  `AshStrangler.Sql.Printer`; nothing is concatenated from user strings except
  through its `literal/1`.

  The view's columns are the key, `__branch` (the name of the row's branch),
  then the declared columns in order. Every branch casts every column to the
  declared type, so branches of different legacy types still union.

  **Writes.** Each trigger function re-reads the stored row through the view
  and returns it, so `RETURNING` carries what was stored. A refusal is raised
  as `ash_error: <json>`, which AshPostgres turns into
  `AshStrangler.Error.BranchWriteRefused`.
  """

  alias AshStrangler.Collapse
  alias AshStrangler.KeyKinds
  alias AshStrangler.Sql.{Additive, Extension, Json, Printer, View}
  alias AshStrangler.Twin
  alias AshStrangler.Union.{Constant, Info, InsertThrough, JsonKey, TenantKey, Unmapped}
  alias AshStrangler.Union.Extension, as: ExtensionEntry
  alias AshStrangler.Union.Map, as: MapEntry

  @error "Elixir.AshStrangler.Error.BranchWriteRefused"

  @doc "Every statement for `union`, in dependency order."
  @spec statements(module() | Spark.Dsl.t()) :: [
          %{name: atom(), up: String.t(), down: String.t()}
        ]
  def statements(union) do
    schema =
      case Info.schema(union) do
        "public" -> []
        schema -> [View.schema_statement_for(schema)]
      end

    schema ++
      [owned_table(union)] ++
      owned_columns(union) ++
      extension_table(union) ++
      extension_columns(union) ++
      Enum.flat_map(Info.live_branches(union), &key_index(union, &1)) ++
      [reshape(union), view_statement(union)] ++
      Enum.flat_map([:insert, :update, :delete], &[function(union, &1), trigger(union, &1)])
  end

  @doc """
  The census behind the estate obligation `key-disjoint:<view>:<a>+<b>`: one row of
  (`collisions`, `total`), where `total` counts the distinct keys `branches` put in the view
  and `collisions` those that more than one of them produces.

  `branches` share a key namespace (`shares_key_with`), so their filters alone keep their ids
  apart. A collision is a key the view returns twice, which a write through the triggers
  cannot address. It reads the view, so it measures the branches still in it.
  """
  @spec key_disjoint_census_sql(module() | Spark.Dsl.t(), [atom()]) :: String.t()
  def key_disjoint_census_sql(union, [_, _ | _] = branches) do
    names = Enum.map_join(branches, ", ", &Printer.literal(to_string(&1)))

    """
    SELECT count(*) FILTER (WHERE "k"."branches" > 1)::bigint AS collisions, count(*)::bigint AS total
    FROM (
      SELECT count(DISTINCT "__branch") AS "branches"
      FROM #{Info.view_name(union)}
      WHERE "__branch" IN (#{names})
      GROUP BY #{q(Info.key(union))}
    ) AS "k"
    """
  end

  @doc """
  The statements that move an already-installed union to its current declaration: the extension
  table (`IF NOT EXISTS`), a guard on the installed view's column list, `CREATE OR REPLACE VIEW`
  and `CREATE OR REPLACE FUNCTION`. No owned table and no trigger: both exist already, and a
  trigger keeps pointing at the replaced function.
  """
  @spec move_statements(module() | Spark.Dsl.t()) :: [
          %{name: atom(), up: String.t(), down: String.t()}
        ]
  def move_statements(union) do
    extension_table(union) ++
      extension_columns(union) ++
      [view_guard(union), view_statement(union)] ++
      Enum.map([:insert, :update, :delete], &function(union, &1))
  end

  # Postgres allows `CREATE OR REPLACE VIEW` to append columns only. A rename, removal or reorder
  # is refused here with a pointer to the procedure, rather than by the bare Postgres error.
  defp view_guard(union) do
    view = Info.view_name(union)

    expected = Enum.map_join(view_columns(union), ", ", &Printer.literal(to_string(&1)))

    message =
      "the column list of #{view} changed: renaming, removing or reordering a view column needs a written " <>
        "DROP VIEW and CREATE VIEW, see documentation/topics/phases.md, \"Changing a view's shape, in any phase\""

    %{
      name: :"strangler_#{Info.view(union)}_view_guard",
      up: """
      DO $strangler$
      DECLARE
        installed text[];
        expected text[] := ARRAY[#{expected}];
      BEGIN
        IF to_regclass(#{Printer.literal(view)}) IS NULL THEN
          RAISE EXCEPTION '%', #{Printer.literal("#{view} is not installed: a move replaces an installed union, render the full migration instead")};
        END IF;
        SELECT array_agg(attname::text ORDER BY attnum) INTO installed
          FROM pg_attribute
          WHERE attrelid = to_regclass(#{Printer.literal(view)}) AND attnum > 0 AND NOT attisdropped;
        IF installed IS DISTINCT FROM expected[1:cardinality(installed)] THEN
          RAISE EXCEPTION '%', #{Printer.literal(message)};
        END IF;
      END $strangler$;
      """,
      down: "SELECT 1;"
    }
  end

  # The view's column names, in view order.
  defp view_columns(union),
    do:
      [Info.key(union), "__branch"] ++
        Enum.map(Info.columns(union), & &1.name) ++ Info.tenant_part_columns(union)

  defp reshape(union),
    do:
      Additive.reshape_view(
        :"strangler_#{Info.view(union)}_view",
        Info.view_name(union),
        view_columns(union)
      )

  # --- tables, indexes, view ----------------------------------------------------

  # `ADD COLUMN IF NOT EXISTS` for every declared column, so a column declared after the table was
  # created reaches it.
  defp owned_columns(union) do
    Additive.add_columns(
      :"strangler_#{Info.view(union)}_owned_table",
      Info.owned_table(union),
      Enum.map(Info.columns(union), fn c ->
        %{
          name: to_string(c.name),
          definition: "#{q(c.name)} #{pg(c)}#{if c.null?, do: "", else: " NOT NULL"}",
          not_null_no_default?: not c.null?
        }
      end)
    )
  end

  defp extension_columns(union) do
    if Info.extension?(union) do
      Additive.add_columns(
        :"strangler_#{Info.view(union)}_extension_table",
        Info.extension_table(union),
        Enum.map(extension_table_columns(union), fn {name, type} ->
          %{
            name: to_string(name),
            definition: Extension.column_definition(name, type),
            not_null_no_default?: false
          }
        end)
      )
    else
      []
    end
  end

  # The extension table's columns, `{name, type}`: each live branch's extension columns, typed as
  # the union declares them, then its collapses' state columns, typed as the collapsed column.
  defp extension_table_columns(union) do
    types = Map.new(Info.columns(union), &{&1.name, &1.type})

    union
    |> Info.live_branches()
    |> Enum.flat_map(fn b ->
      Enum.map(Info.extension_columns(b), &{&1, types[&1]}) ++
        Enum.map(Info.extension_state_columns(b), fn {column, attribute} ->
          {column, types[attribute]}
        end)
    end)
    |> Enum.uniq_by(&elem(&1, 0))
  end

  defp owned_table(union) do
    table = Info.owned_table(union)
    key = q(Info.key(union))

    columns =
      Enum.map_join(Info.columns(union), ",\n", fn c ->
        "  #{q(c.name)} #{pg(c)}#{if c.null?, do: "", else: " NOT NULL"}"
      end)

    %{
      name: :"strangler_#{Info.view(union)}_owned_table",
      up: """
      CREATE TABLE IF NOT EXISTS #{table} (
        #{key} uuid PRIMARY KEY DEFAULT gen_random_uuid(),
      #{columns}
      );
      """,
      # Never drop native rows: the table goes only when it is empty.
      down: """
      DO $strangler$
      BEGIN
        IF to_regclass(#{Printer.literal(table)}) IS NOT NULL THEN
          IF NOT EXISTS (SELECT 1 FROM #{table}) THEN
            EXECUTE #{Printer.literal("DROP TABLE #{table}")};
          END IF;
        END IF;
      END $strangler$;
      """
    }
  end

  @doc false
  # The extension table of a union whose live branches keep columns in it, or `[]`.
  def extension_table(union) do
    if Info.extension?(union) do
      columns =
        Enum.map(extension_table_columns(union), fn {name, type} ->
          Extension.column_definition(name, type)
        end)

      table = Info.extension_table(union)

      [
        %{
          name: :"strangler_#{Info.view(union)}_extension_table",
          up: """
          CREATE TABLE IF NOT EXISTS #{table} (
            #{q(Info.key(union))} uuid PRIMARY KEY,
            #{Enum.join(columns, ",\n  ")}
          );
          """,
          down: "DROP TABLE IF EXISTS #{table};"
        }
      ]
    else
      []
    end
  end

  defp key_index(union, branch) do
    [%{strategy: strategy} = key] = branch.keys

    if strategy == :identity do
      []
    else
      relation = Twin.sql_relation(branch.twin)
      name = "strangler_#{Info.view(union)}_#{branch.name}_key_idx"
      expression = View.key_sql(key, Twin.relation(branch.twin), Printer.bare_frame(branch.twin))

      [
        %{
          name: :"#{name}",
          up: "CREATE INDEX IF NOT EXISTS #{name} ON #{relation} (#{expression});",
          down: "DROP INDEX IF EXISTS #{qualify(branch.twin, name)};"
        }
      ]
    end
  end

  # The index lives in the schema of the relation it indexes. The schema comes
  # from the twin rather than from splitting the spelled relation: a quoted
  # schema or table may itself contain a dot (`"odd.schema"."t"`), and a string
  # split cannot tell that dot from the separator's.
  defp qualify(twin, name) do
    case AshPostgres.DataLayer.Info.schema(twin) do
      nil -> name
      schema -> "#{Printer.identifier(schema)}.#{name}"
    end
  end

  defp view_statement(union) do
    selects =
      Enum.map(Info.live_branches(union), &legacy_select(union, &1)) ++ [owned_select(union)]

    view = Info.view_name(union)

    %{
      name: :"strangler_#{Info.view(union)}_view",
      up: "CREATE OR REPLACE VIEW #{view} AS\n" <> Enum.join(selects, "\nUNION ALL\n") <> ";\n",
      down: "DROP VIEW IF EXISTS #{view};"
    }
  end

  defp owned_select(union) do
    columns = Enum.map_join(Info.columns(union), ", ", &q(&1.name))

    # Untyped NULLs: the union takes each part's type from the legacy branches, so no branch is cast.
    hidden = Enum.map(Info.tenant_part_columns(union), &", NULL AS #{q(&1)}")

    "SELECT #{q(Info.key(union))}, #{Printer.literal(to_string(Info.owned(union).name))}::text AS \"__branch\", #{columns}#{hidden}\n" <>
      "FROM #{Info.owned_table(union)}"
  end

  defp legacy_select(union, branch) do
    extended? =
      Info.extension_columns(branch) != [] or Info.extension_state_columns(branch) != []

    # A joined extension table has a key column of its own: qualify the twin's columns.
    frame =
      if extended?,
        do: Printer.qualified_frame(branch.twin, "strangler_src"),
        else: Printer.bare_frame(branch.twin)

    [key] = branch.keys
    key_sql = View.key_sql(key, Twin.relation(branch.twin), frame)

    columns =
      Enum.map_join(Info.columns(union), ",\n  ", fn c ->
        "CAST(#{read_sql(branch, c.name, frame)} AS #{pg(c)}) AS #{q(c.name)}"
      end)

    join =
      if extended?,
        do:
          " AS strangler_src\nLEFT JOIN #{Info.extension_table(union)} AS strangler_ext ON strangler_ext.#{q(Info.key(union))} = #{key_sql}",
        else: ""

    "SELECT #{key_sql} AS #{q(Info.key(union))},\n  #{Printer.literal(to_string(branch.name))}::text AS \"__branch\",\n  #{columns}#{tenant_parts(union, branch, frame)}\n" <>
      "FROM #{Twin.sql_relation(branch.twin)}#{join}#{where(branch, frame)}"
  end

  defp where(%{filter: nil}, _frame), do: ""
  defp where(%{filter: filter}, frame), do: "\nWHERE " <> Printer.to_sql(filter, ref: frame)

  # The tenant key's integer parts as the legacy columns themselves, uncast: a predicate on them pushes
  # into the branch and meets the legacy table's own index (see `AshStrangler.Inversion`).
  # A chained key (`through:`) has one part, the end of its chain: a computed value, so the
  # predicate meets no legacy index, but it is the same tenant the column packs.
  defp tenant_parts(union, branch, frame) do
    key = Info.tenant_key(branch, Info.tenant(union))
    parts = if key, do: tenant_part_sqls(key, frame), else: []

    Enum.map(Enum.with_index(Info.tenant_part_columns(union)), fn {name, index} ->
      ",\n  #{Enum.at(parts, index) || "NULL"} AS #{q(name)}"
    end)
  end

  defp read_sql(branch, column, frame) do
    Enum.find_value(branch.mappings, "NULL", fn
      %MapEntry{attribute: ^column, from: from} when is_atom(from) ->
        frame.({[], from})

      %MapEntry{attribute: ^column, from: from} ->
        Printer.to_sql(from, ref: frame)

      %Constant{attribute: ^column, value: value} ->
        Printer.literal(value)

      %TenantKey{attribute: ^column} = key ->
        tenant_sql(key, frame)

      %JsonKey{attribute: ^column} = key ->
        json_read_sql(key, frame)

      %Collapse{attribute: ^column} = collapse ->
        collapse_read_sql(collapse, frame)

      %ExtensionEntry{attributes: attributes} ->
        if column in attributes, do: "strangler_ext.#{q(column)}"

      %Unmapped{attributes: attributes} ->
        if column in attributes, do: "NULL"

      _ ->
        nil
    end)
  end

  @doc false
  # The packed key of the tenant column, over the branch's twin columns or the end of its chain.
  def tenant_sql(%TenantKey{kind: {registry, kind}} = key, frame),
    do: AshStrangler.KeyKinds.to_sql(registry, kind, tenant_part_sqls(key, frame))

  @doc false
  # The integer parts the tenant key packs, as SQL.
  def tenant_part_sqls(%TenantKey{} = key, frame) do
    if TenantKey.chained?(key) do
      [from] = TenantKey.columns(key)
      start = frame.({[], from})

      chains =
        key
        |> TenantKey.chains()
        |> Enum.with_index()
        |> Enum.map(fn {chain, c} -> chain_sql(chain, start, c) end)

      [if(match?([_], chains), do: hd(chains), else: "coalesce(#{Enum.join(chains, ", ")})")]
    else
      Enum.map(TenantKey.columns(key), &frame.({[], &1}))
    end
  end

  # Each hop is a scalar subquery over the value so far; the lowest `take` makes a hop that
  # matches several rows deterministic. The start is bound once in a subselect with no FROM of its
  # own, so a bare column of the frame can only name the branch row, never a hop relation's
  # column of the same name; every hop reads through its own numbered alias.
  defp chain_sql(chain, start, c) do
    bound = "strangler_c#{c}"

    hops =
      chain
      |> Enum.with_index()
      |> Enum.reduce("#{bound}.v", fn {%{relation: {schema, table}, match: match, take: take}, h},
                                      value ->
        alias_ = "strangler_t#{c}_#{h}"
        relation = if schema, do: "#{q(schema)}.#{q(table)}", else: q(table)
        take = "#{alias_}.#{Printer.identifier(take)}"

        "(SELECT #{take} FROM #{relation} #{alias_} WHERE #{alias_}.#{Printer.identifier(match)} = #{value} " <>
          "ORDER BY #{take} LIMIT 1)"
      end)

    "(SELECT #{hops} FROM (SELECT #{start} AS v) #{bound})"
  end

  # --- triggers -----------------------------------------------------------------

  defp function_name(union, op),
    do: ~s("#{Info.schema(union)}"."strangler_#{Info.view(union)}_#{op}")

  defp trigger_name(union, op), do: "strangler_#{Info.view(union)}_#{op}"

  defp trigger(union, op) do
    view = Info.view_name(union)
    name = trigger_name(union, op)

    %{
      name: :"#{name}_trigger",
      up: """
      CREATE OR REPLACE TRIGGER #{name} INSTEAD OF #{String.upcase(to_string(op))} ON #{view}
        FOR EACH ROW EXECUTE FUNCTION #{function_name(union, op)}();
      """,
      down: "DROP TRIGGER IF EXISTS #{name} ON #{view};"
    }
  end

  defp function(union, op) do
    %{
      name: :"#{trigger_name(union, op)}_function",
      up: """
      CREATE OR REPLACE FUNCTION #{function_name(union, op)}() RETURNS trigger
      LANGUAGE plpgsql#{definer(union)} AS $strangler$
      #{qualify_functions(union, body(union, op))}
      $strangler$;
      """,
      down: "DROP FUNCTION IF EXISTS #{function_name(union, op)}() CASCADE;"
    }
  end

  # `SET search_path = pg_catalog` leaves no schema to resolve `uuid_generate_v5` in.
  defp definer(union),
    do:
      if(Info.security_definer?(union),
        do: " SECURITY DEFINER SET search_path = pg_catalog",
        else: ""
      )

  defp qualify_functions(union, body) do
    if Info.security_definer?(union) do
      schema = Spark.Dsl.Extension.get_opt(union, [:union], :functions_schema, "public")
      String.replace(body, "uuid_generate_v5(", ~s|"#{schema}".uuid_generate_v5(|)
    else
      body
    end
  end

  defp body(union, :insert) do
    key = q(Info.key(union))
    columns = Info.columns(union)
    names = Enum.map_join([Info.key(union) | Enum.map(columns, & &1.name)], ", ", &q/1)
    values = Enum.map_join(columns, ", ", &"NEW.#{q(&1.name)}")
    owned = Info.owned(union).name

    {declares, refusals} =
      Enum.map_reduce(Info.branches(union), "", fn b, arms ->
        case Info.insert_through(b) do
          %InsertThrough{} = it when b.phase == :dual_write ->
            {[declare_key_vars(b)], arms <> insert_route(union, b, it)}

          _ ->
            reason =
              if b.phase == :read_from_legacy,
                do: b.refused_because,
                else: "inserts land in the owned branch"

            {[], arms <> branch_refusal(b, reason)}
        end
      end)

    """
    DECLARE
      new_id uuid;
    #{Enum.join(declares)}BEGIN
    #{refusals}  IF NEW."__branch" IS NOT NULL AND NEW."__branch" <> #{Printer.literal(to_string(owned))} THEN
        RAISE EXCEPTION 'strangler: unknown branch %', NEW."__branch";
      END IF;
      IF NEW.#{key} IS NOT NULL AND EXISTS (SELECT 1 FROM #{Info.view_name(union)} WHERE #{key} = NEW.#{key}) THEN
        RAISE EXCEPTION 'strangler: key % already exists in #{Info.view(union)}', NEW.#{key} USING ERRCODE = 'unique_violation';
      END IF;
      new_id := coalesce(NEW.#{key}, gen_random_uuid());
      INSERT INTO #{Info.owned_table(union)} (#{names}) VALUES (new_id#{if values == "", do: "", else: ", " <> values});
      SELECT * INTO NEW FROM #{Info.view_name(union)} WHERE #{key} = new_id;
      RETURN NEW;
    END;
    """
  end

  defp body(union, :update) do
    key = q(Info.key(union))
    columns = Info.columns(union)
    owned = Info.owned(union)
    sets = Enum.map_join(columns, ", ", &"#{q(&1.name)} = NEW.#{q(&1.name)}")

    owned_branch =
      "  IF OLD.\"__branch\" = #{Printer.literal(to_string(owned.name))} THEN\n" <>
        if(sets == "",
          do: "    NULL;\n",
          else: "    UPDATE #{Info.owned_table(union)} SET #{sets} WHERE #{key} = OLD.#{key};\n"
        ) <>
        "    IF NOT FOUND THEN RAISE EXCEPTION 'row % no longer exists in #{Info.view(union)}', OLD.#{key}; END IF;\n"

    branches =
      Enum.map_join(Info.live_branches(union), "", fn b ->
        "  ELSIF OLD.\"__branch\" = #{Printer.literal(to_string(b.name))} THEN\n#{update_branch(union, b)}"
      end)

    """
    BEGIN
      IF NEW.#{key} IS DISTINCT FROM OLD.#{key} THEN
        RAISE EXCEPTION 'strangler: the key of a % row cannot change', OLD."__branch";
      END IF;
    #{owned_branch}#{branches}  ELSE
        RAISE EXCEPTION 'strangler: unknown branch %', OLD."__branch";
      END IF;
      SELECT * INTO NEW FROM #{Info.view_name(union)} WHERE #{key} = OLD.#{key};
      IF NOT FOUND THEN RAISE EXCEPTION 'row % is no longer in #{Info.view(union)} after the update', OLD.#{key}; END IF;
      RETURN NEW;
    END;
    """
  end

  defp body(union, :delete) do
    key = q(Info.key(union))
    owned = Info.owned(union)

    branches =
      Enum.map_join(Info.live_branches(union), "", fn b ->
        "  ELSIF OLD.\"__branch\" = #{Printer.literal(to_string(b.name))} THEN\n#{delete_branch(union, b)}"
      end)

    """
    BEGIN
      IF OLD."__branch" = #{Printer.literal(to_string(owned.name))} THEN
        DELETE FROM #{Info.owned_table(union)} WHERE #{key} = OLD.#{key};
        IF NOT FOUND THEN RAISE EXCEPTION 'row % no longer exists in #{Info.view(union)}', OLD.#{key}; END IF;
    #{branches}  ELSE
        RAISE EXCEPTION 'strangler: unknown branch %', OLD."__branch";
      END IF;
      RETURN OLD;
    END;
    """
  end

  # --- the insert route through a legacy branch ---------------------------------

  defp branch_refusal(branch, reason) do
    "  IF NEW.\"__branch\" = #{Printer.literal(to_string(branch.name))} THEN\n    #{refusal(branch, :insert, reason)}\n  END IF;\n"
  end

  # The branch arm that carries an insert into the legacy table. The legacy
  # table allocates its own key, so the trigger inserts the legacy row, reads
  # the allocated key columns back, upserts the extension columns under the
  # key they derive, and re-reads the view row of that key: RETURNING carries
  # the key and every default, with `__branch` naming this branch.
  defp insert_route(union, b, it) do
    frame = Printer.bare_frame(b.twin)
    kinds = Info.lens_kinds(union, b.name)
    [branch_key] = b.keys
    key_columns = AshStrangler.Key.columns(branch_key)
    key_sources = Enum.flat_map(b.keys, &List.wrap(&1.from))
    set_columns = Keyword.keys(it.set)
    extension = Info.extension_columns(b)
    skipped = Info.not_written_back(b)
    canonical_key = Info.key(union)

    # The key expression over the allocated key columns, as the branch's select
    # spells it: identical bytes except that each column is the RETURNING
    # variable that now holds it.
    key_sql =
      View.key_sql(branch_key, Twin.relation(b.twin), fn {[], column} -> key_var(b, column) end)

    writable =
      union
      |> Info.columns()
      |> Enum.reject(&(&1.name in skipped or &1.name in extension))
      |> Enum.filter(fn c ->
        kinds[c.name] == :column and simple?(b, c.name) and
          source_attr(b, c.name) not in key_sources and
          source_attr(b, c.name) not in set_columns and
          (it.columns == [] or c.name in it.columns)
      end)

    # The json keys it writes, on the same terms: their jsonb column is the legacy column.
    json =
      Enum.filter(Info.json_keys(b), fn key ->
        key.attribute not in skipped and key.from not in key_sources and
          key.from not in set_columns and (it.columns == [] or key.attribute in it.columns)
      end)

    # The collapses it writes, on the terms of a plain column. A legacy column a collapse touches
    # takes the written state's `set:`, and a `set:` constant only where that state holds it.
    collapses =
      Enum.filter(Info.collapses(b), fn c ->
        c.attribute not in skipped and (it.columns == [] or c.attribute in it.columns)
      end)

    collapse_writes =
      for c <- collapses,
          column <- Info.collapse_columns(c),
          do: {column, collapse_insert_sql(b, c, column, Keyword.fetch(it.set, column))}

    constants =
      Enum.reject(it.set, fn {column, _} -> List.keymember?(collapse_writes, column, 0) end)

    written =
      Enum.map(writable, & &1.name) ++
        Enum.map(json, & &1.attribute) ++ Enum.map(collapses, & &1.attribute)

    guards =
      "    IF NEW.#{q(canonical_key)} IS NOT NULL THEN\n      " <>
        refusal(b, :insert, "the key column #{canonical_key} is allocated by the legacy table") <>
        "\n    END IF;\n" <>
        Enum.map_join(Info.columns(union), "", fn c ->
          cond do
            c.name in extension or c.name in written -> ""
            c.name in it.read_back -> read_back_guard(b, c)
            true -> insert_guard(b, c, skipped, key_sources, set_columns)
          end
        end) <>
        null_element_guards(b, :insert, json) <>
        Enum.map_join(collapses, "", &collapse_guards(b, :insert, &1))

    json_columns = Enum.map(json_by_column(json), &elem(&1, 0))

    insert_columns =
      Enum.map(writable, &frame.({[], source_attr(b, &1.name)})) ++
        Enum.map(constants, fn {column, _} -> frame.({[], column}) end) ++
        Enum.map(json_columns, &frame.({[], &1})) ++
        Enum.map(collapse_writes, fn {column, _} -> frame.({[], column}) end)

    insert_values =
      Enum.map(writable, &"CAST(NEW.#{q(&1.name)} AS #{legacy_type(b, &1.name)})") ++
        Enum.map(constants, fn {column, value} -> insert_set_sql(b, column, value) end) ++
        Enum.map(json_columns, &json_var(b, &1)) ++
        Enum.map(collapse_writes, fn {_, sql} -> sql end)

    insert =
      if insert_columns == [] do
        "INSERT INTO #{Twin.relation(b.twin)} DEFAULT VALUES"
      else
        "INSERT INTO #{Twin.relation(b.twin)} (#{Enum.join(insert_columns, ", ")})\nVALUES (#{Enum.join(insert_values, ", ")})"
      end

    returning =
      "RETURNING #{Enum.map_join(key_columns, ", ", &frame.({[], &1}))} " <>
        "INTO #{Enum.map_join(key_columns, ", ", &key_var(b, &1))};\n"

    "  IF NEW.\"__branch\" = #{Printer.literal(to_string(b.name))} THEN\n" <>
      guards <>
      json_values_on_insert(b, json) <>
      "    #{insert} #{returning}" <>
      extension_upsert_on_insert(union, extension, collapses, key_sql) <>
      read_back_checks(union, b, it.read_back, key_sql) <>
      "    SELECT * INTO NEW FROM #{Info.view_name(union)} WHERE #{q(canonical_key)} = #{key_sql};\n" <>
      "    IF NOT FOUND THEN RAISE EXCEPTION 'row % is not in #{Info.view(union)} after the insert', #{key_sql}; END IF;\n" <>
      "    RETURN NEW;\n" <>
      "  END IF;\n"
  end

  defp insert_guard(b, c, skipped, key_sources, set_columns) do
    source = write_source(b, c.name)

    reason =
      cond do
        c.name in skipped ->
          "column #{c.name} is not written back on insert"

        source != nil and source in set_columns ->
          "column #{c.name} is set to a constant on this branch's inserts"

        source != nil and source in key_sources ->
          "column #{c.name} is read from a legacy column that forms the row's key"

        true ->
          "column #{c.name} has no legacy column to write on this branch"
      end

    "    IF NEW.#{q(c.name)} IS NOT NULL THEN\n      #{refusal(b, :insert, reason)}\n    END IF;\n"
  end

  # A `read_back` column is accepted when supplied, and required: the insert reads it back.
  defp read_back_guard(b, c) do
    reason = "column #{c.name} must be supplied: the insert reads it back on the new row"
    "    IF NEW.#{q(c.name)} IS NULL THEN\n      #{refusal(b, :insert, reason)}\n    END IF;\n"
  end

  # Each `read_back` column, read on the view row of the new key while `NEW` still holds the
  # supplied value. One the new row does not read back refuses the insert, and with it the
  # legacy row and its extension row.
  defp read_back_checks(union, b, columns, key_sql) do
    key = q(Info.key(union))

    Enum.map_join(columns, "", fn column ->
      reason =
        "column #{column} does not read back on the new row as the value the insert supplied"

      "    IF (SELECT v.#{q(column)} FROM #{Info.view_name(union)} v WHERE v.#{key} = #{key_sql}) " <>
        "IS DISTINCT FROM NEW.#{q(column)} THEN\n      #{refusal(b, :insert, reason)}\n    END IF;\n"
    end)
  end

  # A `set:` value: a constant prints as itself, as it always has; an expression is a
  # backward-side derivation over the incoming row (the trigger frame, as a collapse `set:`
  # prints), cast to the legacy column's type.
  defp insert_set_sql(b, column, value) do
    if InsertThrough.derivation?(value) do
      incoming = fn {_path, attribute} -> "NEW.#{q(attribute)}" end

      "CAST(#{Printer.to_sql(value, ref: incoming)} AS " <>
        "#{Printer.pg_type!(Twin.type!(b.twin, column))})"
    else
      Printer.literal(value)
    end
  end

  # Before the INSERT, the value it writes into each jsonb column: the legacy column's default,
  # evaluated here, with the supplied keys merged in. So the legacy row is written in one
  # statement, and a packed key that does not decode fails before it. A default that is neither
  # NULL nor a JSON object refuses a supplied key, never replaced; with none supplied the column
  # takes its default as it is. A generated column refuses every insert: the INSERT names it, and
  # its generation expression is not a default.
  defp json_values_on_insert(b, json) do
    relation = Printer.literal(Twin.sql_relation(b.twin))

    for {from, keys} <- json_by_column(json), into: "" do
      var = json_var(b, from)
      supplied = Enum.map_join(keys, " OR ", &"NEW.#{q(&1.attribute)} IS NOT NULL")

      lookup =
        "    SELECT a.attgenerated <> '', 'SELECT CAST((' || pg_get_expr(d.adbin, d.adrelid) || ') AS jsonb)'\n" <>
          "      FROM pg_attribute a LEFT JOIN pg_attrdef d\n" <>
          "        ON d.adrelid = a.attrelid AND d.adnum = a.attnum AND a.attgenerated = ''\n" <>
          "      WHERE a.attrelid = #{relation}::regclass AND a.attname = #{Printer.literal(Twin.column!(b.twin, from))}\n" <>
          "      INTO #{var}_generated, #{var}_default;\n"

      refusals =
        Enum.map_join(keys, "", fn key ->
          "        IF NEW.#{q(key.attribute)} IS NOT NULL THEN\n          " <>
            refusal(
              b,
              :insert,
              "the legacy column #{from}'s default is not a JSON object, so #{key.attribute} cannot be written into it"
            ) <> "\n        END IF;\n"
        end)

      object = "CASE WHEN jsonb_typeof(#{var}) = 'object' THEN #{var} ELSE '{}'::jsonb END"

      lookup <>
        "    IF #{var}_generated THEN\n      " <>
        refusal(
          b,
          :insert,
          "the legacy column #{from} is generated, so no key can be written into it"
        ) <>
        "\n    END IF;\n" <>
        "    EXECUTE coalesce(#{var}_default, 'SELECT NULL::jsonb') INTO #{var};\n" <>
        "    IF #{supplied} THEN\n" <>
        "      IF jsonb_typeof(#{var}) NOT IN ('object', 'null') THEN\n" <>
        refusals <>
        "      END IF;\n" <>
        "      #{var} := #{object} || #{json_object(keys, fn _key, value -> value end)};\n" <>
        "    END IF;\n"
    end
  end

  # The plpgsql variable an insert route builds a jsonb column's value in.
  defp json_var(b, from) do
    index =
      b
      |> Info.json_keys()
      |> Enum.map(& &1.from)
      |> Enum.uniq()
      |> Enum.find_index(&(&1 == from))

    "strangler_#{b.name}_json_#{index}"
  end

  # A supplied extension column lands in the extension table under the new key, and so does a
  # collapse's extension state; nothing supplied, no row.
  defp extension_upsert_on_insert(union, extension, collapses, key_sql) do
    states = for c <- collapses, state <- extension_state_writes(c), do: state

    if extension == [] and states == [] do
      ""
    else
      key = q(Info.key(union))

      supplied =
        Enum.map(extension, &"NEW.#{q(&1)} IS NOT NULL") ++
          Enum.map(states, fn {_, sql} -> "(#{sql}) IS NOT NULL" end)

      names = Enum.map(extension, &q/1) ++ Enum.map(states, fn {column, _} -> q(column) end)
      values = Enum.map(extension, &"NEW.#{q(&1)}") ++ Enum.map(states, fn {_, sql} -> sql end)
      sets = Enum.map_join(names, ", ", &"#{&1} = EXCLUDED.#{&1}")

      "    IF #{Enum.join(supplied, " OR ")} THEN\n" <>
        "      INSERT INTO #{Info.extension_table(union)} (#{key}, #{Enum.join(names, ", ")}) VALUES (#{key_sql}, #{Enum.join(values, ", ")})\n" <>
        "        ON CONFLICT (#{key}) DO UPDATE SET #{sets};\n    END IF;\n"
    end
  end

  # The plpgsql variables an insert route reads the allocated key columns into,
  # one per column the branch's key derives from, typed as the twin types them,
  # and per jsonb column its json keys write, its value and its catalog lookup.
  defp declare_key_vars(b) do
    [branch_key] = b.keys

    keys =
      branch_key
      |> AshStrangler.Key.columns()
      |> Enum.map_join("", fn column ->
        "  #{key_var(b, column)} #{Printer.pg_type!(Twin.type!(b.twin, column))};\n"
      end)

    json =
      b
      |> Info.json_keys()
      |> Enum.map(& &1.from)
      |> Enum.uniq()
      |> Enum.map_join("", fn from ->
        var = json_var(b, from)
        "  #{var} jsonb;\n  #{var}_generated boolean;\n  #{var}_default text;\n"
      end)

    keys <> json
  end

  defp key_var(b, column) do
    [branch_key] = b.keys
    index = Enum.find_index(AshStrangler.Key.columns(branch_key), &(&1 == column))
    "strangler_#{b.name}_key_#{index}"
  end

  defp update_branch(_union, %{phase: :read_from_legacy} = b),
    do: "    #{refusal(b, :update, b.refused_because)}\n"

  defp update_branch(union, %{phase: :dual_write} = b) do
    frame = Printer.bare_frame(b.twin)
    kinds = Info.lens_kinds(union, b.name)

    key_sources = Enum.flat_map(b.keys, &List.wrap(&1.from))

    skipped = Info.not_written_back(b)
    extension = Info.extension_columns(b)
    json_names = Enum.map(Info.json_keys(b), & &1.attribute)
    json = Enum.reject(Info.json_keys(b), &(&1.attribute in skipped))
    collapse_names = Enum.map(Info.collapses(b), & &1.attribute)
    collapses = Enum.reject(Info.collapses(b), &(&1.attribute in skipped))

    {writable, read_only} =
      union
      |> Info.columns()
      |> Enum.reject(
        &(&1.name in skipped or &1.name in extension or &1.name in json_names or
            &1.name in collapse_names)
      )
      |> Enum.split_with(fn c ->
        kinds[c.name] == :column and simple?(b, c.name) and
          source_attr(b, c.name) not in key_sources
      end)

    guards =
      Enum.map_join(read_only, "", fn c ->
        reason =
          if kinds[c.name] == :column and source_attr(b, c.name) in key_sources,
            do: "column #{c.name} is read from a legacy column that forms the row's key",
            else: "column #{c.name} has no legacy column to write on this branch"

        "    IF NEW.#{q(c.name)} IS DISTINCT FROM OLD.#{q(c.name)} THEN\n      " <>
          refusal(b, :update, reason) <> "\n    END IF;\n"
      end) <>
        null_element_guards(b, :update, json) <>
        stored_json_guards(union, b, json) <>
        Enum.map_join(collapses, "", &collapse_guards(b, :update, &1))

    sets =
      Enum.map(writable, fn c ->
        column = frame.({[], source_attr(b, c.name)})

        # Only a column this write changed is assigned. The trigger's NEW and OLD are both
        # the view scan, so a column the statement left alone carries a value that may
        # predate a concurrent commit to the legacy row; assigning it back would revert
        # that commit.
        "#{column} = CASE WHEN NEW.#{q(c.name)} IS DISTINCT FROM OLD.#{q(c.name)} " <>
          "THEN CAST(NEW.#{q(c.name)} AS #{legacy_type(b, c.name)}) ELSE #{column} END"
      end) ++
        Enum.map(json_by_column(json), fn {from, keys} -> json_set(frame.({[], from}), keys) end) ++
        for(
          c <- collapses,
          column <- Info.collapse_columns(c),
          sql = collapse_update_sql(b, c, column, frame.({[], column})),
          sql != nil,
          do: sql
        )

    write =
      if sets == [] do
        ""
      else
        "    UPDATE #{Twin.sql_relation(b.twin)} SET #{Enum.join(sets, ", ")} WHERE #{legacy_match(union, b)};\n" <>
          "    IF NOT FOUND THEN RAISE EXCEPTION 'row % no longer exists in #{Twin.relation(b.twin)}', OLD.#{q(Info.key(union))}; END IF;\n"
      end

    guards <> write <> extension_upsert(union, extension, collapses)
  end

  # Changed extension columns are upserted, and so is a collapse's state column when the
  # collapsed column changed; the legacy table is not written for them.
  defp extension_upsert(union, extension, collapses) do
    # Each column, the value an insert of the row stores, and when this write changed it.
    columns =
      Enum.map(extension, &{q(&1), "NEW.#{q(&1)}", changed_sql(&1)}) ++
        for c <- collapses, {column, sql} <- extension_state_writes(c) do
          changed = changed_sql(c.attribute)
          {q(column), "CASE WHEN #{changed} THEN #{sql} END", changed}
        end

    if columns == [] do
      ""
    else
      key = q(Info.key(union))
      table = Info.extension_table(union)
      names = Enum.map_join(columns, ", ", &elem(&1, 0))
      values = Enum.map_join(columns, ", ", &elem(&1, 1))
      # Likewise only a changed extension column is overwritten, so two writers of different
      # extension columns do not revert each other.
      sets =
        Enum.map_join(columns, ", ", fn {name, _, changed} ->
          "#{name} = CASE WHEN #{changed} THEN EXCLUDED.#{name} ELSE #{table}.#{name} END"
        end)

      changed = columns |> Enum.map(&elem(&1, 2)) |> Enum.uniq() |> Enum.join(" OR ")

      "    IF #{changed} THEN\n" <>
        "      INSERT INTO #{table} (#{key}, #{names}) VALUES (OLD.#{key}, #{values})\n" <>
        "        ON CONFLICT (#{key}) DO UPDATE SET #{sets};\n    END IF;\n"
    end
  end

  # --- columns read and written through a collapse -------------------------------

  # The forward CASE, in the order of the shared-row collapse (`AshStrangler.Lens`): the extension
  # states first, because a state written there outranks anything the legacy columns could imply;
  # then the `when:` guards over the twin's columns, `derived:` ones included; then `:otherwise`.
  # A refused or lossy state is never read.
  defp collapse_read_sql(%Collapse{states: states}, frame) do
    arms =
      Enum.flat_map(states, fn
        %{representation: {:extension, column}, value: value} ->
          [
            " WHEN strangler_ext.#{q(column)} = #{state_literal(value)} THEN #{state_literal(value)}"
          ]

        %{representation: nil, when: guard, value: value} when guard not in [nil, :otherwise] ->
          [" WHEN #{Printer.to_sql(guard, ref: frame)} THEN #{state_literal(value)}"]

        _state ->
          []
      end)

    fallback =
      case Enum.find(states, &(&1.when == :otherwise)) do
        nil -> "NULL"
        state -> state_literal(state.value)
      end

    "(CASE#{Enum.join(arms)} ELSE #{fallback} END)"
  end

  # A write is refused before anything is stored when its value is one no clause may write: a
  # `{:refuse, _}` state, with its reason; a `derived:` state; or a value no state answers, which
  # never falls through to the fallback's `set:`. An insert checks a supplied value, an update a
  # changed one, and refuses a change to NULL; on an insert NULL is a value not supplied.
  defp collapse_guards(b, operation, %Collapse{attribute: attribute} = collapse) do
    column = "NEW.#{q(attribute)}"
    checked = if operation == :update, do: changed_sql(attribute), else: "#{column} IS NOT NULL"
    clauses = Info.collapse_clauses(collapse)

    named =
      for state <- clauses, reason = refused_reason(attribute, state), reason != nil, into: "" do
        "    IF #{checked} AND #{column} = #{state_literal(state.value)} THEN\n      " <>
          refusal(b, operation, reason) <> "\n    END IF;\n"
      end

    answered = for state <- clauses, Info.collapse_writes?(state), do: state_literal(state.value)

    unanswered =
      if answered == [], do: "TRUE", else: "#{column} NOT IN (#{Enum.join(answered, ", ")})"

    reason =
      "#{Printer.literal("column #{attribute} has no state ")} || #{column} || " <>
        Printer.literal(" on this branch")

    null =
      if operation == :update,
        do:
          "    IF #{checked} AND #{column} IS NULL THEN\n      " <>
            refusal(b, :update, "column #{attribute} cannot be written as NULL") <>
            "\n    END IF;\n",
        else: ""

    named <>
      null <>
      "    IF #{checked} AND #{unanswered} THEN\n      " <>
      dynamic_refusal(b, operation, reason) <> "\n    END IF;\n"
  end

  defp refused_reason(_attribute, %{representation: {:refuse, reason}}), do: reason

  defp refused_reason(attribute, %{derived: true, value: value}),
    do: "#{attribute} #{value} is derived from the legacy columns, so it cannot be written"

  defp refused_reason(_attribute, _state), do: nil

  # What an insert writes to a legacy column the collapse touches: the clause's `set:` value, or,
  # where the clause holds the column (an extension state holds them all) or no value is
  # supplied, the insert's `set:` value (`constant`, from `Keyword.fetch/2`; a derivation prints
  # over the incoming row, as every insert `set:` does), else the fallback's, as for a new shared
  # row: a row being created has no legacy value to keep. Every arm is cast to the legacy
  # column's type, so the CASE never resolves to `text`.
  defp collapse_insert_sql(b, %Collapse{attribute: attribute} = collapse, column, constant) do
    held =
      case constant do
        {:ok, value} ->
          if InsertThrough.derivation?(value),
            do: insert_set_sql(b, column, value),
            else: set_value_sql(b, column, value)

        :error ->
          set_value_sql(b, column, Info.collapse_fallback(collapse, column))
      end

    arms =
      for state <- Info.collapse_clauses(collapse), Info.collapse_writes?(state), into: "" do
        value =
          case Info.collapse_write(collapse, state, column) do
            {:set, value} -> set_value_sql(b, column, value)
            :hold -> held
          end

        " WHEN #{state_literal(state.value)} THEN #{value}"
      end

    "CASE NEW.#{q(attribute)}#{arms} ELSE #{held} END"
  end

  # What an update writes to a legacy column the collapse touches, only when the collapsed
  # column changed: the clause's `set:` value, or the stored value where the clause holds the
  # column. A column every clause holds is not assigned (`nil`): the branch writes only what a
  # clause sets.
  defp collapse_update_sql(b, %Collapse{attribute: attribute} = collapse, column, stored) do
    writes =
      for state <- Info.collapse_clauses(collapse),
          Info.collapse_writes?(state),
          do: {state.value, Info.collapse_write(collapse, state, column)}

    if Enum.all?(writes, &match?({_, :hold}, &1)) do
      nil
    else
      arms =
        Enum.map_join(writes, "", fn
          {value, :hold} ->
            " WHEN #{state_literal(value)} THEN #{stored}"

          {value, {:set, set}} ->
            " WHEN #{state_literal(value)} THEN #{set_value_sql(b, column, set)}"
        end)

      "#{stored} = CASE WHEN #{changed_sql(attribute)} " <>
        "THEN CASE NEW.#{q(attribute)}#{arms} ELSE #{stored} END ELSE #{stored} END"
    end
  end

  # Each state column of a collapse and what a write stores in it: the value, when the clause
  # that takes it is an extension state kept in that column, and NULL otherwise, so a move to a
  # legacy-encoded state clears it (an extension state is storage, not history).
  defp extension_state_writes(%Collapse{attribute: attribute} = collapse) do
    clauses = Info.collapse_clauses(collapse)

    for column <- Enum.uniq(for %{representation: {:extension, c}} <- collapse.states, do: c) do
      values =
        for %{representation: {:extension, ^column}, value: value} <- clauses,
            do: state_literal(value)

      sql =
        if values == [],
          do: "NULL",
          else:
            "CASE WHEN NEW.#{q(attribute)} IN (#{Enum.join(values, ", ")}) THEN NEW.#{q(attribute)} END"

      {column, sql}
    end
  end

  # A `set:` value in the legacy column's own type: a literal, `nil` or an expression such as
  # `expr(now())`, printed as every write expression is.
  defp set_value_sql(b, column, value) do
    "CAST(#{Printer.to_sql(value, ref: Printer.bare_frame(b.twin))} AS " <>
      "#{Printer.pg_type!(Twin.type!(b.twin, column))})"
  end

  defp state_literal(value), do: Printer.literal(to_string(value))

  # --- columns kept as keys of a jsonb column -----------------------------------

  # The key's value behind the guard of its type (`AshStrangler.Sql.Json`), packed when the key
  # declares a kind. A list keeps the array's order: an element of another JSON type is dropped,
  # one the guard refuses is a NULL element, and anything but an array is the empty array.
  defp json_read_sql(%JsonKey{} = key, frame) do
    value = "((#{frame.({[], key.from})})::jsonb -> #{Printer.literal(key.key)})"

    if key.list? do
      element = ~s("strangler_j"."v")
      json_type = if key.type == :text, do: "string", else: "number"
      empty = "'{}'::#{json_element_type(key)}[]"

      "CASE WHEN jsonb_typeof(#{value}) = 'array' THEN (SELECT coalesce(array_agg(#{json_scalar(key, element)} " <>
        ~s[ORDER BY "strangler_j"."o"), #{empty}) FROM jsonb_array_elements(#{value}) WITH ORDINALITY AS "strangler_j"("v", "o") ] <>
        "WHERE jsonb_typeof(#{element}) = '#{json_type}') ELSE #{empty} END"
    else
      json_scalar(key, value)
    end
  end

  defp json_scalar(%JsonKey{type: :text}, json), do: Json.text(json)
  defp json_scalar(%JsonKey{kind: nil}, json), do: Json.integer(json)

  defp json_scalar(%JsonKey{kind: {registry, kind}}, json) do
    [width] = registry |> KeyKinds.kind!(kind) |> AshStrangler.KeyKind.widths()
    KeyKinds.to_sql(registry, kind, [Json.integer(json, width)])
  end

  defp json_element_type(%JsonKey{kind: {_registry, _kind}}), do: "uuid"
  defp json_element_type(%JsonKey{type: :text}), do: "text"
  defp json_element_type(%JsonKey{}), do: "integer"

  # The keys by jsonb column, each column once, in declaration order.
  defp json_by_column(keys) do
    for from <- Enum.uniq(Enum.map(keys, & &1.from)),
        do: {from, Enum.filter(keys, &(&1.from == from))}
  end

  # The keys as one object, each value passed through `value`; a NULL value writes no key.
  defp json_object(keys, value) do
    pairs =
      Enum.map_join(keys, ", ", fn key ->
        "#{Printer.literal(key.key)}, #{value.(key, json_write_sql(key, "NEW.#{q(key.attribute)}"))}"
      end)

    "jsonb_strip_nulls(jsonb_build_object(#{pairs}))"
  end

  # An update of a jsonb column removes the keys whose column changed, then sets again those
  # with a value, so every other key stays as stored, a concurrent commit to one included. A
  # NULL column, or a JSON null, takes the keys as a new object.
  defp json_set(column, keys) do
    changed = Enum.map_join(keys, " OR ", &changed_sql(&1.attribute))

    removed =
      Enum.map_join(
        keys,
        ", ",
        &"CASE WHEN #{changed_sql(&1.attribute)} THEN #{Printer.literal(&1.key)} END"
      )

    object = "CASE WHEN jsonb_typeof(#{column}) = 'object' THEN #{column} ELSE '{}'::jsonb END"
    added = json_object(keys, &"CASE WHEN #{changed_sql(&1.attribute)} THEN #{&2} END")

    "#{column} = CASE WHEN #{changed} THEN (#{object} - array_remove(ARRAY[#{removed}], NULL)) || #{added} " <>
      "ELSE #{column} END"
  end

  # The column's value as the jsonb its key holds, NULL when the column is NULL. A packed key
  # decodes to its legacy integer; any other uuid fails `not a key of this kind`.
  defp json_write_sql(%JsonKey{list?: true} = key, value) do
    element = ~s("strangler_u"."u")

    "CASE WHEN #{value} IS NOT NULL THEN (SELECT coalesce(jsonb_agg(#{json_element(key, element)} " <>
      ~s|ORDER BY "strangler_u"."o"), '[]'::jsonb) FROM unnest(#{value}) WITH ORDINALITY AS "strangler_u"("u", "o")) END|
  end

  defp json_write_sql(key, value), do: json_element(key, value)

  defp json_element(%JsonKey{kind: {registry, kind}}, value),
    do: "to_jsonb(#{KeyKinds.part_sql(registry, kind, 0, value)})"

  defp json_element(%JsonKey{type: :text}, value), do: "to_jsonb(CAST(#{value} AS text))"
  defp json_element(%JsonKey{}, value), do: "to_jsonb(CAST(#{value} AS integer))"

  # A NULL element has no legacy value: a list holding one is refused, not written as `null`.
  defp null_element_guards(b, operation, keys) do
    for %JsonKey{list?: true, attribute: a} <- keys, into: "" do
      changed = if operation == :update, do: "#{changed_sql(a)} AND ", else: ""

      "    IF #{changed}array_position(NEW.#{q(a)}, NULL) IS NOT NULL THEN\n      " <>
        refusal(
          b,
          operation,
          "column #{a} has a NULL element, which has no legacy value to write"
        ) <>
        "\n    END IF;\n"
    end
  end

  # Keys are written into a JSON object or a NULL column: any other stored value is refused,
  # never replaced. So is a list key whose stored value the column does not read whole (not an
  # array, or an element read as dropped or NULL), so no element the reader never saw is erased.
  # The legacy row is locked first, so these checks and the UPDATE read the same stored value.
  defp stored_json_guards(_union, _b, []), do: ""

  defp stored_json_guards(union, b, keys) do
    frame = Printer.bare_frame(b.twin)
    match = "FROM #{Twin.sql_relation(b.twin)} WHERE #{legacy_match(union, b)}"

    lock =
      "    IF #{Enum.map_join(keys, " OR ", &changed_sql(&1.attribute))} THEN\n" <>
        "      PERFORM 1 #{match} FOR UPDATE;\n    END IF;\n"

    objects =
      for {from, column_keys} <- json_by_column(keys), into: "" do
        column = frame.({[], from})

        refusals =
          Enum.map_join(column_keys, "", fn key ->
            "      IF #{changed_sql(key.attribute)} THEN\n        " <>
              refusal(
                b,
                :update,
                "the legacy column #{from} is not a JSON object, so #{key.attribute} cannot be written into it"
              ) <> "\n      END IF;\n"
          end)

        changed = Enum.map_join(column_keys, " OR ", &changed_sql(&1.attribute))

        "    IF (#{changed}) AND EXISTS (SELECT 1 #{match} AND " <>
          "jsonb_typeof(#{column}) NOT IN ('object', 'null')) THEN\n" <>
          refusals <> "    END IF;\n"
      end

    lists =
      for %JsonKey{list?: true} = key <- keys, into: "" do
        "    IF #{changed_sql(key.attribute)} AND EXISTS (SELECT 1 #{match} AND " <>
          "#{unread_list_sql(key, frame)}) THEN\n      " <>
          refusal(
            b,
            :update,
            "key #{key.key} of the legacy column #{key.from} holds a value #{key.attribute} " <>
              "does not read, so #{key.attribute} cannot be written into it"
          ) <> "\n    END IF;\n"
      end

    lock <> objects <> lists
  end

  # True when the list key's stored value is neither absent nor an array the read keeps whole.
  defp unread_list_sql(key, frame) do
    value = "((#{frame.({[], key.from})})::jsonb -> #{Printer.literal(key.key)})"
    element = ~s("strangler_j"."v")

    "CASE WHEN jsonb_typeof(#{value}) IS NULL OR jsonb_typeof(#{value}) = 'null' THEN false " <>
      "WHEN jsonb_typeof(#{value}) <> 'array' THEN true " <>
      ~s[ELSE EXISTS (SELECT 1 FROM jsonb_array_elements(#{value}) AS "strangler_j"("v") ] <>
      "WHERE (#{json_scalar(key, element)}) IS NULL) END"
  end

  defp changed_sql(attribute), do: "NEW.#{q(attribute)} IS DISTINCT FROM OLD.#{q(attribute)}"

  defp delete_branch(_union, %{phase: :read_from_legacy} = b),
    do: "    #{refusal(b, :delete, b.refused_because)}\n"

  defp delete_branch(union, %{phase: :dual_write} = b) do
    case Info.refuse_delete(b) do
      nil -> delete_legacy_row(union, b)
      because -> "    #{refusal(b, :delete, because)}\n"
    end
  end

  defp delete_legacy_row(union, b) do
    "    DELETE FROM #{Twin.sql_relation(b.twin)} WHERE #{legacy_match(union, b)};\n" <>
      "    IF NOT FOUND THEN RAISE EXCEPTION 'row % no longer exists in #{Twin.relation(b.twin)}', OLD.#{q(Info.key(union))}; END IF;\n"
  end

  defp legacy_match(union, b) do
    [key] = b.keys

    "#{View.key_sql(key, Twin.relation(b.twin), Printer.bare_frame(b.twin))} = OLD.#{q(Info.key(union))}"
  end

  # The legacy column's own type, so the write needs no assignment cast from the declared type.
  defp legacy_type(b, column), do: Printer.pg_type!(Twin.type!(b.twin, source_attr(b, column)))

  # A `map from: :column` is writable; `from: expr(...)` that is a bare reference is too.
  defp simple?(b, column), do: source_attr(b, column) != nil

  # The legacy column a write of `column` lands in: a plain map's, or its json key's jsonb column.
  defp write_source(b, column) do
    source_attr(b, column) ||
      Enum.find_value(Info.json_keys(b), &(&1.attribute == column && &1.from))
  end

  defp source_attr(b, column) do
    Enum.find_value(b.mappings, fn
      %MapEntry{attribute: ^column, from: from} when is_atom(from) ->
        from

      %MapEntry{attribute: ^column, from: from} ->
        case AshStrangler.Expr.simple_reference(from) do
          {:ok, attribute} -> attribute
          :error -> nil
        end

      _ ->
        nil
    end)
  end

  defp refusal(branch, operation, reason) do
    json =
      Jason.encode!(%{
        exception: @error,
        input: %{
          branch: to_string(branch.name),
          phase: to_string(branch.phase),
          operation: to_string(operation),
          reason: reason
        }
      })

    "RAISE EXCEPTION 'ash_error: %', #{Printer.literal(json)};"
  end

  # The same refusal, with a reason the trigger builds: a SQL expression of text, for a reason
  # that quotes the value written.
  defp dynamic_refusal(branch, operation, reason_sql) do
    input =
      "json_build_object('branch', #{Printer.literal(to_string(branch.name))}, " <>
        "'phase', #{Printer.literal(to_string(branch.phase))}, " <>
        "'operation', #{Printer.literal(to_string(operation))}, 'reason', #{reason_sql})"

    "RAISE EXCEPTION 'ash_error: %', " <>
      "json_build_object('exception', #{Printer.literal(@error)}, 'input', #{input})::text;"
  end

  defp pg(%{type: type}), do: Printer.pg_type!(type)
  defp q(name), do: ~s("#{name}")
end

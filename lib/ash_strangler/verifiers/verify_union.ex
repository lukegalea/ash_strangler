# SPDX-FileCopyrightText: 2026 Luke Galea
#
# SPDX-License-Identifier: MIT

defmodule AshStrangler.Verifiers.VerifyUnion do
  @moduledoc """
  Compile-time checks on an `AshStrangler.Union`.

    * one `view`, at least one legacy branch and exactly one owned branch;
    * column, branch and key names are unique, and no column is named like the
      key or `__branch`;
    * a branch's twin is a twin, and everything a branch reads is a column of it;
    * a `json_key` reads a jsonb column of the twin, and the kind it packs a key of has one part;
    * a `collapse` passes the representation rules of a `strangler.source` collapse, with its
      extension states only beside the branch's `extension` block, its guards and `set:` over the
      twin's columns, and its state columns apart from the declared ones;
    * a branch has exactly one `key`, a supported strategy over twin columns,
      and answers every column exactly once (`map`, `constant` or `unmapped`);
    * on a `:dual_write` branch no two columns map from one legacy column, no two `json_key`s
      write one key, no `map` reads a jsonb column whose keys a `json_key` writes, and no legacy
      column a `collapse` writes has another writer;
    * two branches share a key namespace (their ids could collide) only when
      each names the other in `shares_key_with`; a declaration names another
      legacy branch of the union whose key is in the same namespace.

  Every refusal names the branch and the column.
  """

  use Spark.Dsl.Verifier

  alias AshStrangler.{Collapse, Expr, KeyKind, KeyKinds, Twin}
  alias AshStrangler.Sql.Printer
  alias AshStrangler.Verifiers.VerifyCollapseRepresentation

  alias AshStrangler.Union.{
    Constant,
    Extension,
    Info,
    InsertThrough,
    JsonKey,
    NotWrittenBack,
    RefuseDelete,
    TenantKey,
    Unmapped
  }

  alias AshStrangler.Union.Map, as: MapEntry
  alias Spark.Dsl.Verifier

  @impl true
  def verify(dsl) do
    case problems(dsl) do
      [] -> :ok
      [first | _] = all -> {:error, error(dsl, first, all)}
    end
  end

  @doc false
  def problems(dsl) do
    branches = Info.branches(dsl)
    columns = Enum.map(Info.columns(dsl), & &1.name)
    key = Info.key(dsl)

    structure(dsl, branches, columns, key) ++
      Enum.flat_map(branches, &branch_problems(&1, columns, key, Info.security_definer?(dsl))) ++
      key_collisions(branches)
  end

  defp structure(dsl, branches, columns, key) do
    owned =
      Spark.Dsl.Extension.get_entities(dsl, [:union])
      |> Enum.count(&is_struct(&1, AshStrangler.Union.Owned))

    List.flatten([
      if(is_nil(Info.view(dsl)), do: ["declare the canonical `view`"], else: []),
      if(branches == [], do: ["declare at least one `legacy` branch"], else: []),
      if(owned != 1, do: ["declare exactly one `owned` branch (found #{owned})"], else: []),
      dups(columns, "column"),
      dups(Enum.map(branches, & &1.name), "branch"),
      if(key in columns or key == :__branch,
        do: ["the key column #{inspect(key)} is also declared as a column"],
        else: []
      ),
      for(
        %NotWrittenBack{attributes: attributes} <- owned_rules(dsl),
        do:
          "the owned branch takes no `not_written_back` (#{Enum.map_join(attributes, ", ", &inspect/1)}): " <>
            "its columns are all stored"
      ),
      for(
        %InsertThrough{because: because} <- owned_rules(dsl),
        do:
          "the owned branch takes no `insert_through` (because: #{inspect(because)}): " <>
            "an insert naming no branch already lands in its own table"
      ),
      if(:__branch in columns, do: ["`__branch` is reserved for the branch name"], else: []),
      if(
        Enum.any?(branches, &(&1.name == :owned)) and owned == 1 and
          Info.owned(dsl).name == :owned,
        do: ["a legacy branch is named like the owned branch"],
        else: []
      )
    ])
  end

  defp owned_rules(dsl) do
    case Info.owned(dsl) do
      nil -> []
      owned -> owned.write_rules
    end
  end

  defp dups(names, what) do
    for {name, n} <- Enum.frequencies(names),
        n > 1,
        do: "#{what} #{inspect(name)} is declared #{n} times"
  end

  defp branch_problems(branch, columns, key, definer?) do
    at = "branch #{inspect(branch.name)}: "

    if Code.ensure_compiled(branch.twin) == {:module, branch.twin} and Twin.twin?(branch.twin) do
      Enum.map(
        key_problems(branch, key) ++
          mapping_problems(branch, columns) ++
          json_key_problems(branch) ++
          collapse_problems(branch, columns) ++
          write_rule_problems(branch, columns) ++
          insert_through_problems(branch, columns, key) ++
          shared_source_problems(branch) ++ definer_problems(branch, definer?),
        &(at <> &1)
      ) ++
        if(String.trim(branch.refused_because) == "",
          do: [at <> "`refused_because` is empty"],
          else: []
        )
    else
      [at <> "#{inspect(branch.twin)} is not a twin module"]
    end
  end

  defp key_problems(branch, key) do
    case branch.keys do
      [%{from: from, strategy: strategy}] ->
        missing(branch.twin, List.wrap(from), "key") ++ strategy_problems(strategy, key)

      keys ->
        ["declare exactly one `key` (found #{length(keys)})"]
    end
  end

  defp strategy_problems({:uuid_v5, [namespace: ns]}, _key) when is_binary(ns), do: []
  defp strategy_problems({:uuid_v5, namespace: ns}, _key) when is_binary(ns), do: []

  defp strategy_problems({:uuid_v8, registry, kind}, _key)
       when is_atom(registry) and is_atom(kind),
       do: []

  defp strategy_problems(:identity, _key), do: []
  defp strategy_problems(other, _key), do: ["unsupported key strategy #{inspect(other)}"]

  defp mapping_problems(branch, columns) do
    answered =
      Enum.flat_map(branch.mappings, fn
        %MapEntry{attribute: a} -> [a]
        %Constant{attribute: a} -> [a]
        %TenantKey{attribute: a} -> [a]
        %JsonKey{attribute: a} -> [a]
        %Collapse{attribute: a} -> [a]
        %Unmapped{attributes: as} -> as
        %Extension{attributes: as} -> as
      end)

    reads =
      Enum.flat_map(branch.mappings, fn
        %MapEntry{from: from} when is_atom(from) ->
          missing(branch.twin, [from], "map")

        %MapEntry{from: from} ->
          missing(branch.twin, for({[], c} <- Expr.refs(from), do: c), "map")

        %TenantKey{} = key ->
          missing(branch.twin, TenantKey.columns(key), "tenant_of")

        %JsonKey{from: from} ->
          missing(branch.twin, [from], "json_key")

        %Collapse{attribute: a, states: states} ->
          missing(
            branch.twin,
            for(
              %{when: guard} <- states,
              guard not in [nil, :otherwise],
              {[], c} <- Expr.refs(guard),
              uniq: true,
              do: c
            ),
            "collapse #{inspect(a)}"
          )

        _ ->
          []
      end)

    filter =
      case branch.filter do
        nil -> []
        expression -> missing(branch.twin, for({[], c} <- Expr.refs(expression), do: c), "filter")
      end

    List.flatten([
      filter,
      for(a <- answered -- columns, do: "#{inspect(a)} is not a declared column"),
      for(
        c <- columns -- answered,
        do: "column #{inspect(c)} is not answered: `map`, `constant` or `unmapped` it"
      ),
      dups(answered, "mapping for column"),
      reads
    ])
  end

  # A json_key reads a jsonb column of the twin; a kind it names packs one integer part.
  defp json_key_problems(branch) do
    columns = Twin.columns(branch.twin)

    for key <- Info.json_keys(branch),
        at = "json_key #{inspect(key.attribute)}",
        problem <-
          [
            if(key.from in columns and not jsonb?(branch.twin, key.from),
              do: "#{at} reads #{inspect(key.from)}, which is not a jsonb column"
            ),
            kind_problem(at, key)
          ],
        problem != nil,
        do: problem
  end

  # A collapse is checked as a `strangler.source` collapse is, with the branch as the holder of
  # the extension block; it writes only twin columns and never a key column (the legacy table
  # allocates the key, and the trigger finds the row by it), takes no `touch()` (a union write has
  # no timestamp-preserving node), and keeps its extension states in columns of its own.
  defp collapse_problems(branch, columns) do
    declared_extension? = Info.extension_columns(branch) != []
    collapses = Info.collapses(branch)
    attrs = Twin.columns(branch.twin)
    key_sources = Enum.flat_map(branch.keys, &List.wrap(&1.from))

    states_held =
      for {column, attributes} <-
            branch
            |> Info.extension_state_columns()
            |> Enum.group_by(&elem(&1, 0), &elem(&1, 1)),
          problem <- [
            if(column in columns,
              do:
                "collapse #{inspect(hd(attributes))} keeps its extension states in #{inspect(column)}, which is a declared column"
            ),
            if(match?([_, _ | _], attributes),
              do:
                "collapses #{Enum.map_join(attributes, ", ", &inspect/1)} all keep extension states in #{inspect(column)}"
            )
          ],
          problem != nil,
          do: problem

    List.flatten([
      for(
        c <- collapses,
        do: VerifyCollapseRepresentation.collapse_errors(c, declared_extension?, "the branch")
      ),
      for(
        %Collapse{attribute: a, states: states} <- collapses,
        %{set: set, value: value} <- states,
        {column, set_value} <- set || [],
        problem <- [
          if(column not in attrs,
            do:
              "collapse #{inspect(a)} writes #{inspect(column)}, which #{inspect(branch.twin)} does not have"
          ),
          if(column in key_sources,
            do:
              "collapse #{inspect(a)}: state #{inspect(value)} sets #{inspect(column)}, which forms the row's key: the legacy table allocates the key itself"
          ),
          if(AshStrangler.Dsl.Combinators.touch?(set_value),
            do:
              "collapse #{inspect(a)}: state #{inspect(value)} sets #{inspect(column)} to `touch()`, which a union branch does not write"
          )
        ],
        problem != nil,
        uniq: true,
        do: problem
      ),
      Enum.map(collapses, &repeated_values/1),
      unfilled_on_insert(branch, collapses),
      states_held
    ])
  end

  # A write takes the first clause of a value, so a later clause for it never takes effect. The
  # one repeat that does is an extension state followed by a legacy-encoded clause, which reads
  # the legacy rows no write has put in the extension state. Values are compared as text, as the
  # trigger compares them, so `:live` and `"live"` are one value.
  defp repeated_values(%Collapse{attribute: a, states: states}) do
    states
    |> Enum.group_by(&to_string(&1.value))
    |> Enum.flat_map(fn
      {_value, [_]} ->
        []

      {_value, [%{representation: {:extension, _}}, %{representation: nil, derived: false}]} ->
        []

      {_value, [first | later]} ->
        [
          "collapse #{inspect(a)} declares #{inspect(first.value)} as " <>
            Enum.map_join([first | later], ", then ", &clause_kind/1) <>
            ": a write takes the first, so the " <>
            Enum.map_join(later, " and the ", &clause_kind/1) <>
            if(match?([_], later),
              do: " clause never takes effect",
              else: " clauses never take effect"
            ) <>
            ". A value is declared twice only as an extension state followed by a legacy-encoded clause"
        ]
    end)
  end

  defp clause_kind(%{derived: true}), do: "`derived:`"
  defp clause_kind(%{representation: {:extension, _}}), do: "`{:extension, _}`"
  defp clause_kind(%{representation: {:refuse, _}}), do: "`{:refuse, _}`"
  defp clause_kind(%{representation: {:lossy, _, _}}), do: "`{:lossy, _}`"
  defp clause_kind(_state), do: "a legacy-encoded clause"

  # An insert through the branch writes every legacy column a collapse it writes touches; where
  # the written state holds one, the value is `insert_through`'s constant, else the `:otherwise`
  # clause's. With neither, the column would be written NULL over its own default.
  defp unfilled_on_insert(branch, collapses) do
    case Info.insert_through(branch) do
      nil ->
        []

      it ->
        skipped = Info.not_written_back(branch)

        for %Collapse{attribute: a, states: states} = collapse <- collapses,
            a not in skipped,
            it.columns == [] or a in it.columns,
            fallback <- [Enum.find(states, &(&1.when == :otherwise))],
            column <- Info.collapse_columns(collapse),
            not Keyword.has_key?(it.set, column),
            not Keyword.has_key?((fallback && fallback.set) || [], column),
            do:
              "collapse #{inspect(a)}: an insert through the branch writes #{inspect(column)}, and neither " <>
                "`insert_through`'s `set:` nor the `:otherwise` state's `set:` gives it a value: " <>
                "name it in one of them (`#{column}: nil` for NULL)"
    end
  end

  defp kind_problem(_at, %JsonKey{kind: nil}), do: nil

  defp kind_problem(at, %JsonKey{kind: {registry, name}, type: type}) do
    kind = KeyKinds.registry?(registry) && KeyKinds.kind(registry, name)

    cond do
      not KeyKinds.registry?(registry) ->
        "#{at}: #{inspect(registry)} is not a key-kind registry"

      is_nil(kind) ->
        "#{at}: #{inspect(registry)} declares no kind #{inspect(name)}"

      length(KeyKind.widths(kind)) != 1 ->
        "#{at}: kind #{inspect(name)} packs #{length(KeyKind.widths(kind))} parts, and a json_key holds one"

      type == :text ->
        "#{at}: a packed key's part is an integer, so `type: :text` cannot pack it"

      true ->
        nil
    end
  end

  defp jsonb?(twin, column) do
    Printer.pg_type!(Twin.type!(twin, column)) == "jsonb"
  rescue
    _ -> false
  end

  defp write_rule_problems(branch, columns) do
    extension = Info.extension_columns(branch)
    refusals = for %RefuseDelete{} = r <- branch.write_rules, do: r

    List.flatten([
      for(
        %NotWrittenBack{attributes: attributes, because: because} <- branch.write_rules,
        a <- attributes,
        do:
          cond do
            a not in columns ->
              "`not_written_back` names #{inspect(a)}, which is not a declared column"

            a in extension ->
              "`not_written_back` names #{inspect(a)}, which is stored in the extension table"

            String.trim(because) == "" ->
              "`not_written_back` for #{inspect(a)} has an empty `because`"

            true ->
              []
          end
      ),
      for(
        r <- refusals,
        String.trim(r.because) == "",
        do: "`refuse_delete` has an empty `because`"
      ),
      if(length(refusals) > 1, do: ["declare at most one `refuse_delete`"], else: [])
    ])
  end

  defp insert_through_problems(branch, columns, key) do
    case Info.insert_through(branch) do
      nil ->
        []

      it ->
        key_sources = Enum.flat_map(branch.keys, &List.wrap(&1.from))
        extension = Info.extension_columns(branch)
        skipped = Info.not_written_back(branch)
        set_columns = Keyword.keys(it.set)

        # What the insert writes: a column it can write, of the write list if one narrows it.
        writes? = fn a ->
          (it.columns == [] or a in it.columns) and
            insert_column_problem(
              branch,
              columns,
              key,
              a,
              key_sources,
              extension,
              skipped,
              set_columns
            ) == []
        end

        # What a derivation can read on the incoming row: a column the insert writes, stores in
        # the extension table or reads back. Any other is NULL there, or refused when supplied.
        readable? = fn a -> writes?.(a) or a in extension or a in it.read_back end

        List.flatten([
          if(
            branch.phase != :dual_write,
            do: [
              "`insert_through` needs the branch at `:dual_write`, and branch #{inspect(branch.name)} is at #{inspect(branch.phase)}"
            ],
            else: []
          ),
          if(String.trim(it.because) == "",
            do: ["`insert_through` has an empty `because`"],
            else: []
          ),
          dups(it.columns, "insert_through column"),
          for(
            a <- it.columns,
            do:
              insert_column_problem(
                branch,
                columns,
                key,
                a,
                key_sources,
                extension,
                skipped,
                set_columns
              )
          ),
          for(
            {column, value} <- it.set,
            do: set_problem(branch, columns, key, column, value, key_sources, readable?)
          ),
          dups(it.read_back, "insert_through read_back column"),
          for(
            a <- it.read_back,
            do: read_back_problem(branch, it, columns, key, a, key_sources, extension, writes?)
          )
        ])
    end
  end

  # A column of `insert_through`'s write list must be one the insert can write:
  # the same set a `:dual_write` update writes, narrowed by the declaration.
  defp insert_column_problem(
         branch,
         columns,
         key,
         a,
         key_sources,
         extension,
         skipped,
         set_columns
       ) do
    source = mapping_source(branch, a)

    cond do
      a == key ->
        "`insert_through` names #{inspect(a)}, which is the key: the legacy table allocates the key itself"

      a not in columns ->
        "`insert_through` names #{inspect(a)}, which is not a declared column"

      a in extension ->
        "`insert_through` names #{inspect(a)}, which is stored in the extension table"

      a in skipped ->
        "`insert_through` names #{inspect(a)}, which is `not_written_back`"

      source in key_sources ->
        "`insert_through` names #{inspect(a)}, which is read from a legacy column that forms the row's key"

      source in set_columns ->
        "`insert_through` names #{inspect(a)}, which `set:` gives a constant on every insert"

      Enum.any?(Info.collapses(branch), &(&1.attribute == a)) ->
        []

      is_nil(source) ->
        "`insert_through` names #{inspect(a)}, which has no legacy column to write"

      true ->
        []
    end
  end

  # A `read_back` column is one the insert accepts a value for and checks on the new row, so it
  # must be a view column the insert does not write, which the branch reads from its twin.
  defp read_back_problem(branch, it, columns, key, a, key_sources, extension, writes?) do
    source = mapping_source(branch, a)

    cond do
      a == key ->
        "`insert_through` reads back #{inspect(a)}, which is the key: the legacy table allocates the key itself"

      a not in columns ->
        "`insert_through` reads back #{inspect(a)}, which is not a declared column"

      a in extension ->
        "`insert_through` reads back #{inspect(a)}, which is stored in the extension table"

      writes?.(a) ->
        "`insert_through` reads back #{inspect(a)}, which the insert writes"

      Enum.any?(branch.mappings, &(match?(%Unmapped{}, &1) and a in &1.attributes)) ->
        "`insert_through` reads back #{inspect(a)}, which the branch reads as NULL: " <>
          "the new row could never read back the value supplied"

      Enum.any?(branch.mappings, &match?(%Constant{attribute: ^a}, &1)) ->
        "`insert_through` reads back #{inspect(a)}, which the branch reads as a constant: " <>
          "the new row reads it the same whatever the insert writes"

      source in key_sources ->
        "`insert_through` reads back #{inspect(a)}, which the branch reads from a legacy column " <>
          "that forms the row's key: the legacy table allocates the key itself"

      Keyword.has_key?(it.set, source) and not InsertThrough.derivation?(it.set[source]) ->
        "`insert_through` reads back #{inspect(a)}, which `set:` gives a constant on every insert: " <>
          "the new row reads it the same whatever the insert writes"

      true ->
        []
    end
  end

  defp set_problem(branch, columns, key, column, value, key_sources, readable?) do
    twin = branch.twin

    cond do
      column not in Twin.columns(twin) ->
        "`insert_through` sets #{inspect(column)}, which #{inspect(twin)} does not have"

      column in key_sources ->
        "`insert_through` sets #{inspect(column)}, which forms the row's key: the legacy table allocates the key itself"

      InsertThrough.derivation?(value) ->
        derivation_problems(column, value, columns, key, readable?)

      problem = constant_type_problem(twin, column, value) ->
        problem

      true ->
        []
    end
  end

  # A derivation reads the incoming view row: the union's own columns, never a relationship,
  # and only those the row holds when the INSERT runs.
  defp derivation_problems(column, value, columns, key, readable?) do
    for {path, ref} <- Expr.refs(value),
        problem <- List.wrap(derivation_ref_problem(path, ref, columns, key, readable?)) do
      "`insert_through` sets #{inspect(column)} from #{inspect(ref)}, #{problem}"
    end
  end

  defp derivation_ref_problem(path, ref, columns, key, readable?) do
    cond do
      path == [] and ref == key ->
        "which is the key: the legacy table allocates it after the insert"

      path != [] or ref not in columns ->
        "which is not a declared column"

      readable?.(ref) ->
        nil

      true ->
        "which the insert does not write: a derivation reads only a column the insert writes, " <>
          "stores in the extension table or names in `read_back:`"
    end
  end

  # The value a `set:` constant renders must fit the twin column's type, where
  # the check is cheap: a literal's Elixir shape against the primitive the type
  # resolves to. Types this does not resolve are left to PostgreSQL, which sees
  # the literal's own type in the INSERT.
  defp constant_type_problem(twin, column, value) do
    declared = Twin.type!(twin, column)
    kind = literal_kind(declared)

    if kind && value != nil && not kind.(value) do
      "`insert_through` sets #{inspect(column)} to #{inspect(value)}, which the twin types as #{inspect(declared)}"
    else
      nil
    end
  end

  defp literal_kind({:array, inner}) do
    case literal_kind(inner) do
      nil -> &is_list/1
      element -> fn value -> is_list(value) and Enum.all?(value, element) end
    end
  end

  defp literal_kind(type) do
    case Ash.Type.get_type(type) do
      nil -> nil
      resolved -> resolved |> unwrap_subtype() |> kind_of()
    end
  rescue
    _ -> nil
  end

  defp unwrap_subtype(type) do
    if Ash.Type.NewType.new_type?(type),
      do: type |> Ash.Type.NewType.subtype_of() |> unwrap_subtype(),
      else: type
  end

  defp kind_of(Ash.Type.String), do: &is_binary/1
  defp kind_of(Ash.Type.Integer), do: &is_integer/1
  defp kind_of(Ash.Type.Boolean), do: &is_boolean/1
  defp kind_of(Ash.Type.Date), do: &match?(%Date{}, &1)
  defp kind_of(Ash.Type.Time), do: &match?(%Time{}, &1)
  defp kind_of(Ash.Type.DateTime), do: &match?(%DateTime{}, &1)
  defp kind_of(Ash.Type.NaiveDateTime), do: &match?(%NaiveDateTime{}, &1)
  defp kind_of(Ash.Type.Decimal), do: &(is_struct(&1, Decimal) or is_integer(&1) or is_float(&1))
  defp kind_of(Ash.Type.Atom), do: &(is_atom(&1) or is_binary(&1))
  defp kind_of(Ash.Type.CiString), do: &is_binary/1
  defp kind_of(Ash.Type.UUID), do: &is_binary/1
  defp kind_of(_type), do: nil

  # The legacy column behind a plain `map` mapping, or `nil`: an atom `from`,
  # or an expression that is a bare reference.
  defp mapping_source(branch, attribute) do
    Enum.find_value(branch.mappings, fn
      %MapEntry{attribute: ^attribute, from: from} when is_atom(from) ->
        from

      %MapEntry{attribute: ^attribute, from: from} ->
        case Expr.simple_reference(from) do
          {:ok, attribute} -> attribute
          :error -> nil
        end

      %JsonKey{attribute: ^attribute, from: from} ->
        from

      _ ->
        nil
    end)
  end

  # With `security_definer` the trigger functions have an empty search_path: every relation is qualified.
  defp definer_problems(branch, true) do
    if String.contains?(Twin.relation(branch.twin), "."),
      do: [],
      else: ["`security_definer` needs #{inspect(branch.twin)} to declare a schema"]
  end

  defp definer_problems(_branch, false), do: []

  # A dual-write update SETs each legacy column once; two columns mapped from one cannot both be
  # written. A jsonb column a `json_key` writes takes no plain `map` writer, and each of its keys
  # one `json_key`. A legacy column a `collapse` writes has no other writer.
  defp shared_source_problems(%{phase: :dual_write, mappings: mappings} = branch) do
    not_written = Info.not_written_back(branch)

    plain =
      Enum.filter(
        mappings,
        &(is_struct(&1, MapEntry) and is_atom(&1.from) and &1.attribute not in not_written)
      )

    json = Enum.reject(Info.json_keys(branch), &(&1.attribute in not_written))

    shared =
      plain
      |> Enum.group_by(& &1.from, & &1.attribute)
      |> Enum.flat_map(fn
        {from, [_, _ | _] = attributes} ->
          [
            "columns #{Enum.map_join(attributes, ", ", &inspect/1)} are all mapped from #{inspect(from)}, " <>
              "which a :dual_write update cannot set twice: map all but one with `from: expr(#{from})`"
          ]

        _ ->
          []
      end)

    same_key =
      json
      |> Enum.group_by(&{&1.from, &1.key}, & &1.attribute)
      |> Enum.flat_map(fn
        {{from, key}, [_, _ | _] = attributes} ->
          [
            "columns #{Enum.map_join(attributes, ", ", &inspect/1)} all write key #{inspect(key)} of #{inspect(from)}, " <>
              "which a :dual_write write cannot set twice: `not_written_back` all but one"
          ]

        _ ->
          []
      end)

    # Every plain `map` the trigger writes: an atom `from`, or an expression that is a bare reference.
    beside =
      for %MapEntry{attribute: attribute} <- mappings,
          attribute not in not_written,
          from = mapping_source(branch, attribute),
          from != nil,
          writers = for(%JsonKey{from: ^from, attribute: a} <- json, do: a),
          writers != [] do
        "column #{inspect(attribute)} is mapped from #{inspect(from)}, whose keys json_key " <>
          "#{Enum.map_join(writers, ", ", &inspect/1)} #{if match?([_], writers), do: "writes", else: "write"}: " <>
          "a :dual_write update cannot set the column and its keys at once"
      end

    collapse_writers =
      for c <- Info.collapses(branch),
          c.attribute not in not_written,
          column <- Info.collapse_columns(c),
          do: {column, c.attribute}

    collapse_shared =
      for {column, collapse} <- collapse_writers,
          problem <-
            for(
              %MapEntry{attribute: a} <- mappings,
              a not in not_written,
              mapping_source(branch, a) == column,
              do:
                "collapse #{inspect(collapse)} writes #{inspect(column)}, which column #{inspect(a)} is also mapped from"
            ) ++
              for(
                %JsonKey{attribute: a, from: ^column} <- json,
                do:
                  "collapse #{inspect(collapse)} writes #{inspect(column)}, whose keys json_key #{inspect(a)} writes"
              ),
          do: problem

    two_collapses =
      collapse_writers
      |> Enum.group_by(&elem(&1, 0), &elem(&1, 1))
      |> Enum.flat_map(fn
        {column, [_, _ | _] = collapses} ->
          [
            "collapses #{Enum.map_join(collapses, ", ", &inspect/1)} all write #{inspect(column)}, " <>
              "which a :dual_write write cannot set twice"
          ]

        _ ->
          []
      end)

    shared ++ same_key ++ beside ++ collapse_shared ++ two_collapses
  end

  defp shared_source_problems(_branch), do: []

  defp missing(twin, columns, what) do
    attrs = Twin.columns(twin)

    for column <- columns,
        column not in attrs,
        do: "#{what} reads #{inspect(column)}, which #{inspect(twin)} does not have"
  end

  # Two branches may share a key namespace only when each names the other in `shares_key_with`:
  # the sharing is a claim about both branches' filters, so one side alone cannot make it.
  defp key_collisions(branches) do
    by_name = Map.new(branches, &{&1.name, &1})

    sharing_declaration_problems(branches, by_name) ++
      (branches
       |> Enum.filter(&Info.key_space/1)
       |> Enum.group_by(&Info.key_space/1)
       |> Map.values()
       |> Enum.flat_map(&undeclared_pairs/1))
  end

  defp sharing_declaration_problems(branches, by_name) do
    for b <- branches,
        problem <-
          dups(b.shares_key_with, "`shares_key_with` entry") ++
            Enum.flat_map(Enum.uniq(b.shares_key_with), &sharing_target_problem(b, &1, by_name)),
        do: "branch #{inspect(b.name)}: " <> problem
  end

  defp sharing_target_problem(%{name: name}, name, _by_name),
    do: ["`shares_key_with` names the branch itself"]

  defp sharing_target_problem(b, other, by_name) do
    case Map.fetch(by_name, other) do
      :error ->
        ["`shares_key_with` names #{inspect(other)}, which is not a legacy branch of this union"]

      {:ok, target} ->
        cond do
          is_nil(Info.key_space(b)) ->
            [
              "`shares_key_with` needs a `uuid_v5` or `uuid_v8` key: an `:identity` key has no namespace to share"
            ]

          Info.key_space(target) != Info.key_space(b) ->
            [
              "`shares_key_with` names #{inspect(other)}, whose key is in another namespace: " <>
                "the two share nothing, so drop the declaration"
            ]

          true ->
            []
        end
    end
  end

  defp undeclared_pairs(group) do
    sorted = Enum.sort_by(group, & &1.name)

    for {a, i} <- Enum.with_index(sorted),
        b <- Enum.drop(sorted, i + 1),
        problem <- pair_problem(a, b, b.name in a.shares_key_with, a.name in b.shares_key_with),
        do: problem
  end

  defp pair_problem(_a, _b, true, true), do: []

  defp pair_problem(a, b, true, false), do: [one_sided(a.name, b.name)]

  defp pair_problem(a, b, false, true), do: [one_sided(b.name, a.name)]

  defp pair_problem(a, b, false, false),
    do: [
      "branches #{inspect(a.name)}, #{inspect(b.name)} share a key namespace, so their ids can collide: " <>
        "give each its own namespace or kind, or, when their filters keep the same legacy entity " <>
        "in one branch at a time, declare `shares_key_with` on both"
    ]

  defp one_sided(declares, other),
    do:
      "branches #{inspect(declares)} and #{inspect(other)} share a key namespace, but only " <>
        "#{inspect(declares)} declares `shares_key_with: [#{inspect(other)}]`: " <>
        "declare `shares_key_with: [#{inspect(declares)}]` on #{inspect(other)} too, " <>
        "or give the branches their own namespaces"

  defp error(dsl, first, all) do
    Spark.Error.DslError.exception(
      module: Verifier.get_persisted(dsl, :module),
      path: [:union],
      message: """
      #{first}

      All problems:
      #{Enum.map_join(all, "\n", &"  * #{&1}")}
      """
    )
  end
end

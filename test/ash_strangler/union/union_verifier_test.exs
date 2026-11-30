# SPDX-FileCopyrightText: 2026 Luke Galea
#
# SPDX-License-Identifier: MIT

defmodule AshStrangler.UnionVerifierTest do
  @moduledoc """
  Negative compile fixtures for `VerifyUnion`. Verifier failures are printed by
  the parallel checker rather than raised (see `AshStrangler.VerifiersTest`),
  so each case compiles a probe and calls the verifier over its
  `spark_dsl_config/0`.
  """

  # Serial: compiling probes swaps the global :standard_error device.
  use ExUnit.Case, async: false

  import ExUnit.CaptureIO

  alias AshStrangler.Verifiers.VerifyUnion

  @north ~S"""
    legacy :north do
      twin AshStrangler.Test.Clinic.Legacy.NorthVisits
      phase :dual_write
      refused_because "north writes"
      key :id, strategy: {:uuid_v5, namespace: "6b1e0c1e-7a54-5d8e-9b1a-3f6f1c9d2a10"}
      map :patient, from: :patient_name
      map :visited_on, from: :seen_on
      unmapped [:notes], because: "none"
    end
  """

  @south ~S"""
    legacy :south do
      twin AshStrangler.Test.Clinic.Legacy.SouthVisits
      phase :dual_write
      refused_because "south writes"
      key :id, strategy: {:uuid_v5, namespace: "0a1b2c3d-4e5f-5a6b-8c7d-9e0f1a2b3c4d"}
      map :patient, from: :name
      map :visited_on, from: :date
      map :notes, from: :remarks
    end
  """

  @columns "column :patient, :string\n column :visited_on, :date\n column :notes, :string\n"

  defp probe(body) do
    name = "AshStrangler.UnionVerifierTest.Probe#{System.unique_integer([:positive])}"

    {module, io} =
      with_io(:stderr, fn ->
        try do
          """
          defmodule #{name} do
            use AshStrangler.Union

            union do
              schema "clinic_union"
              view "visits"
              #{body}
            end
          end
          """
          |> Code.compile_string()
          |> Enum.map(&elem(&1, 0))
          |> List.last()
        rescue
          error in CompileError -> {:compile_error, Exception.message(error)}
        end
      end)

    if match?({:compile_error, _}, module), do: flunk("probe did not compile: #{io}")
    module
  end

  defp inside(branch, extra), do: String.replace(branch, ~r/end\s*\z/, extra <> "\nend\n")

  defp shares(branch, names), do: inside(branch, "shares_key_with #{inspect(names)}")

  defp rejection(body) do
    module = probe(body)

    case VerifyUnion.verify(module.spark_dsl_config()) do
      {:error, error} -> Exception.message(error)
      other -> flunk("accepted: #{inspect(other)}")
    end
  end

  defp valid(overrides \\ []) do
    Enum.join(
      [
        Keyword.get(overrides, :columns, @columns),
        Keyword.get(overrides, :north, @north),
        Keyword.get(overrides, :south, @south),
        Keyword.get(overrides, :owned, "owned :native")
      ],
      "\n"
    )
  end

  test "the base fixture is accepted" do
    assert :ok = VerifyUnion.verify(probe(valid()).spark_dsl_config())
  end

  test "no owned branch, or two" do
    assert rejection(valid(owned: "")) =~ "exactly one `owned` branch (found 0)"
    assert rejection(valid(owned: "owned :a\nowned :b")) =~ "(found 2)"
  end

  test "no legacy branch" do
    assert rejection(valid(north: "", south: "")) =~ "at least one `legacy` branch"
  end

  test "duplicate columns and branches" do
    assert rejection(valid(columns: @columns <> "column :notes, :string")) =~
             "column :notes is declared 2 times"

    assert rejection(valid(south: String.replace(@south, "legacy :south", "legacy :north"))) =~
             "branch :north is declared 2 times"
  end

  test "a column named like the key" do
    assert rejection(valid(columns: @columns <> "column :id, :uuid")) =~
             "key column :id is also declared as a column"
  end

  test "a twin that is not a twin" do
    assert rejection(
             valid(
               north:
                 String.replace(@north, "AshStrangler.Test.Clinic.Legacy.NorthVisits", "Enum")
             )
           ) =~
             "branch :north: Enum is not a twin module"
  end

  test "a column no mapping answers, a mapping for no column, a column answered twice" do
    assert rejection(
             valid(north: String.replace(@north, "unmapped [:notes], because: \"none\"", ""))
           ) =~
             "branch :north: column :notes is not answered"

    assert rejection(valid(north: inside(@north, "map :ghost, from: :seen_on"))) =~
             ":ghost is not a declared column"

    assert rejection(valid(north: inside(@north, "constant :notes, \"x\""))) =~
             "mapping for column :notes is declared 2 times"
  end

  test "a mapping that reads a column the twin does not have" do
    assert rejection(valid(north: String.replace(@north, "from: :patient_name", "from: :nope"))) =~
             "branch :north: map reads :nope, which AshStrangler.Test.Clinic.Legacy.NorthVisits does not have"

    assert rejection(
             valid(
               north:
                 String.replace(@north, "from: :patient_name", "from: expr(nope <> patient_name)")
             )
           ) =~
             "map reads :nope"
  end

  test "a filter that reads a column the twin does not have" do
    assert rejection(valid(north: inside(@north, "filter expr(ghost == 1)"))) =~
             "branch :north: filter reads :ghost, which AshStrangler.Test.Clinic.Legacy.NorthVisits does not have"

    assert :ok =
             VerifyUnion.verify(
               probe(valid(north: inside(@north, "filter expr(seen_on > ^~D[2026-01-01])"))).spark_dsl_config()
             )
  end

  test "keys: none, two, an unsupported strategy, a key column the twin lacks" do
    key = ~S|key :id, strategy: {:uuid_v5, namespace: "6b1e0c1e-7a54-5d8e-9b1a-3f6f1c9d2a10"}|

    assert rejection(valid(north: String.replace(@north, key, ""))) =~
             "branch :north: declare exactly one `key` (found 0)"

    assert rejection(valid(north: inside(@north, key))) =~ "(found 2)"

    assert rejection(valid(north: String.replace(@north, key, "key :id, strategy: :hash"))) =~
             "unsupported key strategy :hash"

    assert rejection(
             valid(north: String.replace(@north, key, ~S|key :nope, strategy: :identity|))
           ) =~
             "key reads :nope"
  end

  test "two branches sharing a key namespace would collide" do
    shared =
      String.replace(
        @south,
        "0a1b2c3d-4e5f-5a6b-8c7d-9e0f1a2b3c4d",
        "6b1e0c1e-7a54-5d8e-9b1a-3f6f1c9d2a10"
      )

    assert rejection(valid(south: shared)) =~ "share a key namespace"
  end

  describe "shares_key_with" do
    @shared_south String.replace(
                    @south,
                    "0a1b2c3d-4e5f-5a6b-8c7d-9e0f1a2b3c4d",
                    "6b1e0c1e-7a54-5d8e-9b1a-3f6f1c9d2a10"
                  )

    @west @shared_south
          |> String.replace("legacy :south", "legacy :west")
          |> String.replace("south writes", "west writes")

    test "two branches that name each other may share a key namespace" do
      module =
        probe(valid(north: shares(@north, [:south]), south: shares(@shared_south, [:north])))

      assert :ok = VerifyUnion.verify(module.spark_dsl_config())
      assert AshStrangler.Union.Info.key_sharing_groups(module) == [[:north, :south]]
    end

    test "a one-sided declaration is refused, naming both branches" do
      message = rejection(valid(north: shares(@north, [:south]), south: @shared_south))

      assert message =~
               "branches :north and :south share a key namespace, but only :north declares " <>
                 "`shares_key_with: [:south]`"

      assert message =~ "declare `shares_key_with: [:north]` on :south too"

      assert rejection(valid(south: shares(@shared_south, [:north]))) =~
               "branches :south and :north share a key namespace, but only :south declares"
    end

    test "a declaration naming the branch itself, an unknown branch or a duplicate is refused" do
      assert rejection(valid(north: shares(@north, [:north]))) =~
               "branch :north: `shares_key_with` names the branch itself"

      assert rejection(valid(north: shares(@north, [:west]))) =~
               "branch :north: `shares_key_with` names :west, which is not a legacy branch of this union"

      assert rejection(
               valid(
                 north: shares(@north, [:south, :south]),
                 south: shares(@shared_south, [:north])
               )
             ) =~ "branch :north: `shares_key_with` entry :south is declared 2 times"
    end

    test "a declaration naming a branch keyed in another namespace is refused" do
      assert rejection(valid(north: shares(@north, [:south]), south: shares(@south, [:north]))) =~
               "branch :north: `shares_key_with` names :south, whose key is in another namespace"
    end

    test "an :identity key has nothing to share" do
      identity =
        @north
        |> String.replace(
          ~S|key :id, strategy: {:uuid_v5, namespace: "6b1e0c1e-7a54-5d8e-9b1a-3f6f1c9d2a10"}|,
          ~S|key :id, strategy: :identity|
        )
        |> shares([:south])

      assert rejection(valid(north: identity)) =~
               "branch :north: `shares_key_with` needs a `uuid_v5` or `uuid_v8` key"
    end

    test "in a group of three, every branch must name every other" do
      north = shares(@north, [:south, :west])
      south = shares(@shared_south, [:north, :west])

      message = rejection(valid(north: north, south: south <> "\n" <> @west))

      assert message =~
               "branches :north and :west share a key namespace, but only :north declares"

      assert message =~
               "branches :south and :west share a key namespace, but only :south declares"

      refute message =~ "branches :north and :south"

      west = shares(@west, [:north, :south])
      module = probe(valid(north: north, south: south <> "\n" <> west))
      assert :ok = VerifyUnion.verify(module.spark_dsl_config())
      assert AshStrangler.Union.Info.key_sharing_groups(module) == [[:north, :south, :west]]
    end
  end

  test "an empty refusal reason" do
    assert rejection(valid(north: String.replace(@north, ~S|"north writes"|, ~S|" "|))) =~
             "`refused_because` is empty"
  end

  test "two columns mapped from one legacy column on a :dual_write branch" do
    columns = @columns <> "column :alias, :string"
    shared = inside(@south, "map :alias, from: :name")
    north = inside(@north, "unmapped [:alias], because: \"none\"")

    assert rejection(valid(columns: columns, north: north, south: shared)) =~
             "columns :patient, :alias are all mapped from :name"

    read_only = String.replace(shared, "phase :dual_write", "phase :read_from_legacy")

    assert :ok =
             VerifyUnion.verify(
               probe(valid(columns: columns, north: north, south: read_only)).spark_dsl_config()
             )

    expr = inside(@south, "map :alias, from: expr(name)")

    assert :ok =
             VerifyUnion.verify(
               probe(valid(columns: columns, north: north, south: expr)).spark_dsl_config()
             )
  end

  describe "write rules" do
    test "not_written_back on an owned branch, on an unknown column, and in two writers" do
      assert rejection(
               valid(owned: ~S|owned :native do not_written_back [:notes], because: "x" end|)
             ) =~ "owned branch takes no `not_written_back`"

      assert rejection(valid(south: inside(@south, ~S|not_written_back [:ghost], because: "x"|))) =~
               "`not_written_back` names :ghost, which is not a declared column"

      columns = @columns <> "column :alias, :string"
      north = inside(@north, "unmapped [:alias], because: \"none\"")
      shared = inside(@south, "map :alias, from: :name")

      assert rejection(valid(columns: columns, north: north, south: shared)) =~
               "are all mapped from :name"

      assert :ok =
               VerifyUnion.verify(
                 probe(
                   valid(
                     columns: columns,
                     north: north,
                     south: inside(shared, ~S|not_written_back [:alias], because: "x"|)
                   )
                 ).spark_dsl_config()
               )
    end

    test "an extension column is not also not_written_back, and refuse_delete is single" do
      columns = @columns <> "column :tpl, :string"
      north = inside(@north, "unmapped [:tpl], because: \"none\"")
      south = inside(@south, "extension [:tpl]")

      assert :ok =
               VerifyUnion.verify(
                 probe(valid(columns: columns, north: north, south: south)).spark_dsl_config()
               )

      assert rejection(
               valid(
                 columns: columns,
                 north: north,
                 south: inside(south, ~S|not_written_back [:tpl], because: "x"|)
               )
             ) =~ "stored in the extension table"

      twice = inside(@south, ~S|refuse_delete because: "a"| <> "\nrefuse_delete because: \"b\"")
      assert rejection(valid(south: twice)) =~ "at most one `refuse_delete`"
    end
  end

  describe "insert_through" do
    test "a :read_from_legacy branch takes none, and neither does the owned branch" do
      north = String.replace(@north, "phase :dual_write", "phase :read_from_legacy")

      assert rejection(valid(north: inside(north, ~S|insert_through because: "why"|))) =~
               "`insert_through` needs the branch at `:dual_write`, and branch :north is at :read_from_legacy"

      assert rejection(valid(owned: ~S|owned :native do insert_through because: "why" end|)) =~
               "owned branch takes no `insert_through`"
    end

    test "an empty because" do
      assert rejection(valid(north: inside(@north, ~S|insert_through because: " "|))) =~
               "`insert_through` has an empty `because`"
    end

    test "a constant naming a column the twin lacks, and one it types incompatibly" do
      assert rejection(
               valid(north: inside(@north, ~S|insert_through because: "why", set: [nope: true]|))
             ) =~
               "sets :nope, which AshStrangler.Test.Clinic.Legacy.NorthVisits does not have"

      assert rejection(
               valid(
                 north: inside(@north, ~S|insert_through because: "why", set: [site_id: "north"]|)
               )
             ) =~
               ~s|sets :site_id to "north", which the twin types as Ash.Type.Integer|
    end

    test "a set constant on the branch's own key column" do
      assert rejection(
               valid(north: inside(@north, ~S|insert_through because: "why", set: [id: 7]|))
             ) =~
               "sets :id, which forms the row's key"
    end

    test "a write list with a column the insert cannot write, twice, or one it does not declare" do
      assert rejection(valid(north: inside(@north, ~S|insert_through [:notes], because: "why"|))) =~
               "names :notes, which has no legacy column to write"

      assert rejection(valid(north: inside(@north, ~S|insert_through [:ghost], because: "why"|))) =~
               "names :ghost, which is not a declared column"

      assert rejection(valid(north: inside(@north, ~S|insert_through [:id], because: "why"|))) =~
               "names :id, which is the key"

      assert rejection(
               valid(
                 north: inside(@north, "insert_through [:patient, :patient], because: \"why\"")
               )
             ) =~
               "insert_through column :patient is declared 2 times"
    end

    test "a set derivation that reads a column the union does not declare" do
      derivation =
        ~S|insert_through because: "why", set: [clinic_id: expr(fragment("(SELECT 7 WHERE ? IS NOT NULL)", ghost))]|

      assert rejection(valid(north: inside(@north, derivation))) =~
               "sets :clinic_id from :ghost, which is not a declared column"
    end

    test "a set derivation that reads the key, or a column the insert neither writes nor reads back" do
      derive =
        &inside(
          @north,
          ~s|insert_through #{&2}because: "why", set: [clinic_id: expr(fragment("(SELECT 7 WHERE ? IS NOT NULL)", #{&1}))]#{&3}|
        )

      assert rejection(valid(north: derive.("id", "", ""))) =~
               "sets :clinic_id from :id, which is the key"

      assert rejection(valid(north: derive.("notes", "", ""))) =~
               "sets :clinic_id from :notes, which the insert does not write"

      assert rejection(valid(north: derive.("visited_on", "[:patient], ", ""))) =~
               "sets :clinic_id from :visited_on, which the insert does not write"
    end

    test "a set derivation over a column the insert writes, stores in the extension table or reads back is accepted" do
      derive =
        &inside(
          &1,
          ~s|insert_through #{&3}because: "why", set: [clinic_id: expr(fragment("(SELECT 7 WHERE ? IS NOT NULL)", #{&2}))]#{&4}|
        )

      extension =
        String.replace(@north, ~S|unmapped [:notes], because: "none"|, "extension [:notes]")

      for north <- [
            derive.(@north, "patient", "", ""),
            derive.(extension, "notes", "", ""),
            derive.(@north, "visited_on", "[:patient], ", ", read_back: [:visited_on]")
          ] do
        assert :ok = VerifyUnion.verify(probe(valid(north: north)).spark_dsl_config())
      end
    end

    test "a read-back column the union does not declare, the key, an extension column, or one the insert writes" do
      read_back = &inside(&1, ~s|insert_through because: "why", read_back: #{inspect(&2)}|)

      assert rejection(valid(north: read_back.(@north, [:ghost]))) =~
               "reads back :ghost, which is not a declared column"

      assert rejection(valid(north: read_back.(@north, [:id]))) =~
               "reads back :id, which is the key"

      assert rejection(valid(north: read_back.(@north, [:patient]))) =~
               "reads back :patient, which the insert writes"

      extension =
        String.replace(@north, ~S|unmapped [:notes], because: "none"|, "extension [:notes]")

      assert rejection(valid(north: read_back.(extension, [:notes]))) =~
               "reads back :notes, which is stored in the extension table"
    end

    test "a read-back column the branch leaves unmapped or gives a constant" do
      read_back = &inside(&1, ~s|insert_through because: "why", read_back: [:notes]|)

      assert rejection(valid(north: read_back.(@north))) =~
               "reads back :notes, which the branch reads as NULL: the new row could never read back the value supplied"

      constant =
        String.replace(@north, ~S|unmapped [:notes], because: "none"|, ~S|constant :notes, "x"|)

      assert rejection(valid(north: read_back.(constant))) =~
               "reads back :notes, which the branch reads as a constant: the new row reads it the same whatever the insert writes"
    end

    test "a read-back column read from a legacy column that forms the row's key, or that a set: constant fills" do
      keyed =
        valid(
          columns: @columns <> "column :legacy_no, :integer",
          north:
            inside(
              @north,
              ~s|map :legacy_no, from: :id\ninsert_through because: "why", read_back: [:legacy_no]|
            ),
          south: inside(@south, ~S|unmapped [:legacy_no], because: "none"|)
        )

      assert rejection(keyed) =~
               "reads back :legacy_no, which the branch reads from a legacy column that forms the row's key: " <>
                 "the legacy table allocates the key itself"

      set =
        inside(
          @north,
          ~S|insert_through [:patient], because: "why", set: [seen_on: ~D[2020-01-01]], read_back: [:visited_on]|
        )

      assert rejection(valid(north: set)) =~
               "reads back :visited_on, which `set:` gives a constant on every insert: " <>
                 "the new row reads it the same whatever the insert writes"
    end

    test "a read-back column that a narrowed write list leaves out is accepted" do
      assert :ok =
               VerifyUnion.verify(
                 probe(
                   valid(
                     north:
                       inside(
                         @north,
                         ~S|insert_through [:patient], because: "why", read_back: [:visited_on]|
                       )
                   )
                 ).spark_dsl_config()
               )
    end

    test "a declaration the branch can carry is accepted" do
      assert :ok =
               VerifyUnion.verify(
                 probe(
                   valid(
                     north: inside(@north, ~S|insert_through because: "why", set: [clinic_id: 7]|)
                   )
                 ).spark_dsl_config()
               )
    end
  end

  # A branch over a twin with jsonb columns (`metadata`, `details`).
  @visits ~S"""
    legacy :visits do
      twin AshStrangler.Test.ClinicDerived.Legacy.Visits
      phase :dual_write
      refused_because "visits writes"
      key :id, strategy: {:uuid_v5, namespace: "6b1e0c1e-7a54-5d8e-9b1a-3f6f1c9d2a10"}
      map :nurse, from: :lead_nurse
    end
  """

  @member ~S|json_key :member, from: :metadata, key: "memberId", kind: {AshStrangler.Test.Library.Keys, :member}|

  defp json_union(mappings, columns \\ "column :member, :uuid") do
    Enum.join(
      ["column :nurse, :string", columns, inside(@visits, mappings), "owned :native"],
      "\n"
    )
  end

  describe "json_key" do
    test "keys of a jsonb column, read and written back, are accepted" do
      columns = "column :member, :uuid\ncolumn :label, :string"

      mappings =
        @member <> "\n" <> ~S|json_key :label, from: :metadata, key: "label", type: :text|

      assert :ok = VerifyUnion.verify(probe(json_union(mappings, columns)).spark_dsl_config())
    end

    test "a json_key over a column the twin lacks, or over one that is not jsonb" do
      assert rejection(json_union(String.replace(@member, ":metadata", ":ghost"))) =~
               "json_key reads :ghost, which AshStrangler.Test.ClinicDerived.Legacy.Visits does not have"

      assert rejection(json_union(String.replace(@member, ":metadata", ":clinic_id"))) =~
               "json_key :member reads :clinic_id, which is not a jsonb column"
    end

    test "a kind the registry lacks, a kind of two parts, and text packed as a key" do
      assert rejection(json_union(String.replace(@member, ":member}", ":nope}"))) =~
               "json_key :member: AshStrangler.Test.Library.Keys declares no kind :nope"

      assert rejection(json_union(String.replace(@member, ":member}", ":copy}"))) =~
               "json_key :member: kind :copy packs 2 parts, and a json_key holds one"

      assert rejection(json_union(@member <> ", type: :text")) =~
               "json_key :member: a packed key's part is an integer, so `type: :text` cannot pack it"
    end

    test "on a :dual_write branch, one writer per key, and none beside a map of the column" do
      columns = "column :member, :uuid\ncolumn :again, :uuid"
      twice = @member <> "\n" <> String.replace(@member, "json_key :member", "json_key :again")

      assert rejection(json_union(twice, columns)) =~
               ~s|columns :member, :again all write key "memberId" of :metadata|

      beside = @member <> "\nmap :raw, from: :metadata"

      assert rejection(json_union(beside, "column :member, :uuid\ncolumn :raw, :string")) =~
               "column :raw is mapped from :metadata, whose keys json_key :member writes"

      read_only =
        String.replace(json_union(twice, columns), "phase :dual_write", "phase :read_from_legacy")

      assert :ok = VerifyUnion.verify(probe(read_only).spark_dsl_config())
    end

    test "a map whose expression is a bare reference to the jsonb column is a map of it" do
      beside = @member <> "\nmap :raw, from: expr(metadata)"

      assert rejection(json_union(beside, "column :member, :uuid\ncolumn :raw, :string")) =~
               "column :raw is mapped from :metadata, whose keys json_key :member writes"
    end
  end

  @agreements ~S"""
    legacy :agreements do
      twin AshStrangler.Test.Legacy.Contracts
      phase :dual_write
      refused_because "agreements writes"
      key :id, strategy: :identity
      map :title, from: :name
    end
  """

  @stage ~S"""
  collapse :stage do
    state :reviewing, representation: {:extension, :stage_state}
    state :archived, when: expr(not is_nil(archived)), derived: true
    state :live, when: expr(processed == true), set: [verified: true]
    state :drafting, when: :otherwise, set: [processed: false]
  end
  """

  defp collapse_union(mappings, columns \\ "column :stage, :string\ncolumn :note, :string") do
    Enum.join(
      ["column :title, :string", columns, inside(@agreements, mappings), "owned :native"],
      "\n"
    )
  end

  describe "collapse" do
    test "a collapse with an extension state beside the branch's extension block is accepted" do
      union = collapse_union(@stage <> "\nextension [:note]")

      assert :ok = VerifyUnion.verify(probe(union).spark_dsl_config())
    end

    test "an extension state on a branch with no extension block" do
      assert rejection(collapse_union(@stage, "column :stage, :string")) =~
               "collapse :stage: state :reviewing declares {:extension, _} but the branch has no `extension` block"
    end

    test "a guard or a set over a column the twin lacks" do
      guard = String.replace(@stage, "not is_nil(archived)", "not is_nil(ghost)")

      assert rejection(collapse_union(guard <> "\nextension [:note]")) =~
               "collapse :stage reads :ghost, which AshStrangler.Test.Legacy.Contracts does not have"

      set = String.replace(@stage, "set: [verified: true]", "set: [phantom: true]")

      assert rejection(collapse_union(set <> "\nextension [:note]")) =~
               "collapse :stage writes :phantom, which AshStrangler.Test.Legacy.Contracts does not have"
    end

    test "on a :dual_write branch, a set column no other mapping writes" do
      beside = @stage <> "\nextension [:note]\nmap :checked, from: :verified"
      columns = "column :stage, :string\ncolumn :note, :string\ncolumn :checked, :boolean"

      assert rejection(collapse_union(beside, columns)) =~
               "collapse :stage writes :verified, which column :checked is also mapped from"

      read_only =
        String.replace(
          collapse_union(beside, columns),
          "phase :dual_write",
          "phase :read_from_legacy"
        )

      assert :ok = VerifyUnion.verify(probe(read_only).spark_dsl_config())
    end

    test "read_only?, because and hit_policy, which a branch does not act on, are not options of its collapse" do
      assert :ok =
               VerifyUnion.verify(
                 probe(collapse_union(@stage <> "\nextension [:note]")).spark_dsl_config()
               )

      for {option, refused} <- [
            {"read_only? true", "read_only?/1"},
            {~s|because "north writes it"|, "because/1"},
            {"hit_policy :unique", "hit_policy/1"}
          ] do
        stage = String.replace(@stage, "collapse :stage do", "collapse :stage do\n#{option}")

        error =
          assert_raise ExUnit.AssertionError, fn ->
            probe(collapse_union(stage <> "\nextension [:note]"))
          end

        assert error.message =~ "probe did not compile"
        assert error.message =~ "undefined function #{refused}"
        refute error.message =~ "collapse/2"
      end
    end

    test "a map whose expression is a bare reference to a column the collapse sets is another writer of it" do
      beside = @stage <> "\nextension [:note]\nmap :checked, from: expr(verified)"
      columns = "column :stage, :string\ncolumn :note, :string\ncolumn :checked, :boolean"

      assert rejection(collapse_union(beside, columns)) =~
               "collapse :stage writes :verified, which column :checked is also mapped from"
    end

    test "an insert through the branch that gives a column the collapse touches no value" do
      no_value = ~S|insert_through because: "why", set: [processed: true]|

      assert rejection(collapse_union(@stage <> "\nextension [:note]\n" <> no_value)) =~
               "collapse :stage: an insert through the branch writes :verified, and neither " <>
                 "`insert_through`'s `set:` nor the `:otherwise` state's `set:` gives it a value"

      # A declared NULL is a value, the `:otherwise` clause's `set:` gives `processed` one, and a
      # collapse the insert does not write needs none.
      for accepted <- [
            ~S|insert_through because: "why", set: [processed: true, verified: nil]|,
            ~S|insert_through because: "why", set: [verified: false]|,
            ~S|insert_through [:title], because: "why", set: [processed: true]|
          ] do
        union = collapse_union(@stage <> "\nextension [:note]\n" <> accepted)
        assert :ok = VerifyUnion.verify(probe(union).spark_dsl_config())
      end
    end

    test "a value declared twice is refused, except an extension state followed by a legacy-encoded clause" do
      twice = fn after_line, clause ->
        stage = String.replace(@stage, after_line, after_line <> "\n  " <> clause)
        collapse_union(stage <> "\nextension [:note]")
      end

      reviewing = "state :reviewing, representation: {:extension, :stage_state}"
      live = "state :live, when: expr(processed == true), set: [verified: true]"

      for {after_line, clause, kinds} <- [
            {reviewing, ~S|state :reviewing, representation: {:refuse, reason: "no"}|,
             "`{:extension, _}`, then `{:refuse, _}`: a write takes the first, so the `{:refuse, _}` clause never takes effect"},
            {reviewing, "state :reviewing, when: expr(verified == true), derived: true",
             "`{:extension, _}`, then `derived:`: a write takes the first, so the `derived:` clause never takes effect"},
            {reviewing, ~S|state :reviewing, representation: {:lossy, to: :live, loss: "no"}|,
             "`{:extension, _}`, then `{:lossy, _}`: a write takes the first, so the `{:lossy, _}` clause never takes effect"},
            {reviewing, "state :reviewing, representation: {:extension, :stage_state}",
             "`{:extension, _}`, then `{:extension, _}`: a write takes the first, so the `{:extension, _}` clause never takes effect"},
            {live, "state :live, representation: {:extension, :stage_state}",
             "a legacy-encoded clause, then `{:extension, _}`: a write takes the first, so the `{:extension, _}` clause never takes effect"}
          ] do
        value = if after_line == live, do: ":live", else: ":reviewing"

        assert rejection(twice.(after_line, clause)) =~
                 "collapse :stage declares #{value} as #{kinds}"
      end

      pair =
        twice.(reviewing, "state :reviewing, when: expr(verified == true), set: [verified: true]")

      assert :ok = VerifyUnion.verify(probe(pair).spark_dsl_config())
    end

    test "an atom and a string of the same text are one value, as the trigger compares them" do
      stage =
        String.replace(
          @stage,
          "state :reviewing, representation: {:extension, :stage_state}",
          ~s|state :reviewing, representation: {:extension, :stage_state}\n  state "reviewing", representation: {:refuse, reason: "no"}|
        )

      assert rejection(collapse_union(stage <> "\nextension [:note]")) =~
               "collapse :stage declares :reviewing as `{:extension, _}`, then `{:refuse, _}`"
    end

    test "a set column that forms the row's key" do
      stage =
        String.replace(
          @stage,
          "set: [verified: true]",
          ~s|set: [verified: true, id: "0f8e2c5a-1d3b-4c6e-9a7f-2b4d6e8f0a1c"]|
        )

      assert rejection(collapse_union(stage <> "\nextension [:note]")) =~
               "collapse :stage: state :live sets :id, which forms the row's key: the legacy table allocates the key itself"
    end
  end
end

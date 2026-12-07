# SPDX-FileCopyrightText: 2026 Luke Galea
#
# SPDX-License-Identifier: MIT

defmodule AshStrangler.Facade.HopTest do
  @moduledoc """
  A hop chain starts at a facade, a strangled resource or an owned resource,
  and every hop with storage names its relation from declarations alone: the
  repo module, the schema and the table, never a host, a port or a database.
  """

  use ExUnit.Case, async: false

  alias AshStrangler.Facade.Hop
  alias AshStrangler.Test.Facades.{Document, DocumentView, UserContact, WorkItemRow}
  alias AshStrangler.Test.Hops
  alias AshStrangler.Test.LegacyUser

  describe "a chain that starts at a strangled or owned resource" do
    test "a strangled resource's chain is the tail of a facade's chain over it" do
      assert [facade_hop | tail] = Hop.chain(UserContact)
      assert facade_hop.kind == :facade

      assert [strangled] = Hop.chain(LegacyUser)
      assert strangled.kind == :strangled
      assert strangled.resource == LegacyUser
      assert tail == [strangled]
    end

    test "an owned resource's chain is the tail of a facade's chain over it" do
      assert [_facade_hop | tail] = Hop.chain(DocumentView)

      assert [owned] = Hop.chain(Document)
      assert owned.kind == :owned
      assert owned.resource == Document
      assert owned.source == nil
      assert owned.mapping_version == nil
      assert owned.edges == []
      assert tail == [owned]
    end

    test "a facade over a facade ends in the same owned hop" do
      assert [_, _, owned] = Hop.chain(WorkItemRow)
      assert owned.kind == :owned
      assert owned.relation == nil
    end

    test "the facade's own chain is what it was" do
      assert [%Hop{kind: :facade, resource: WorkItemRow, dataset: nil, relation: nil} | _] =
               Hop.chain(WorkItemRow)

      assert AshStrangler.Facade.Info.hops(UserContact) == Hop.chain(UserContact)
    end
  end

  describe "relation" do
    test "an owned hop names its repo, schema and table" do
      assert [%Hop{relation: relation}] = Hop.chain(Document)

      assert relation == %{
               repo: AshStrangler.TestRepo,
               schema: "verified",
               table: "facade_documents"
             }
    end

    test "a strangled hop names the twin's relation" do
      assert [%Hop{relation: relation}] = Hop.chain(LegacyUser)
      assert relation == %{repo: AshStrangler.TestRepo, schema: "legacy", table: "users"}
    end

    test "a facade hop has no relation, as it has no dataset" do
      assert [%Hop{kind: :facade, dataset: nil, relation: nil} | _] = Hop.chain(DocumentView)
    end

    test "a resource that declares no schema is in the default schema" do
      assert Hop.relation(Hops.OwnedDefaultSchema) ==
               {:ok, %{repo: Hops.RaisingRepo, schema: "public", table: "hop_defaults"}}
    end

    test "the repo's configuration is never read" do
      # `config/0` of this repo raises; `dataset/1` is the one that calls it.
      assert Hop.relation(Hops.Owned) ==
               {:ok, %{repo: Hops.RaisingRepo, schema: "hops", table: "hop_things"}}

      assert_raise RuntimeError, ~r/must not read/, fn -> Hop.dataset(Hops.Owned) end
    end

    test "relation is identical under two repo configurations, dataset is not" do
      original = Application.get_env(:ash_strangler, AshStrangler.TestRepo)
      on_exit(fn -> Application.put_env(:ash_strangler, AshStrangler.TestRepo, original) end)

      [owned_before] = Hop.chain(Document)
      [strangled_before] = Hop.chain(LegacyUser)

      Application.put_env(
        :ash_strangler,
        AshStrangler.TestRepo,
        Keyword.merge(original,
          hostname: "db.elsewhere.example",
          port: 6543,
          database: "other_db"
        )
      )

      [owned_after] = Hop.chain(Document)
      [strangled_after] = Hop.chain(LegacyUser)

      assert owned_after.relation == owned_before.relation
      assert strangled_after.relation == strangled_before.relation
      assert owned_after.dataset != owned_before.dataset
      assert owned_after.dataset.namespace == "postgres://db.elsewhere.example:6543"
    end

    test "relation/1 is nil over anything that is not Postgres-backed" do
      assert Hop.relation(AshStrangler.Test.Facades.Task) == nil
    end
  end

  describe "chain/1 over something that has no hop" do
    test "a module that is not a resource" do
      assert Hop.chain(Enum) == {:error, {:not_a_resource, Enum}}
      assert Hop.chain(Elixir.NoSuchModule) == {:error, {:not_a_resource, Elixir.NoSuchModule}}
    end

    test "a value that is not a module" do
      assert Hop.chain(nil) == {:error, {:not_a_resource, nil}}
      assert Hop.chain("users") == {:error, {:not_a_resource, "users"}}
      assert Hop.chain(%{}) == {:error, {:not_a_resource, %{}}}
    end

    test "a resource with no strangler declaration and no Postgres data layer" do
      assert Hop.chain(Hops.Plain) == {:error, {:no_hop_source, Hops.Plain}}

      assert Hop.chain(AshStrangler.Test.Facades.Task) ==
               {:error, {:no_hop_source, AshStrangler.Test.Facades.Task}}
    end

    test "a Postgres resource that names no table" do
      assert Hop.chain(Hops.NoTable) == {:error, {:incomplete_relation, Hops.NoTable, :table}}
      assert Hop.relation(Hops.NoTable) == {:error, {:incomplete_relation, Hops.NoTable, :table}}
    end

    test "a Postgres resource that names no repo" do
      assert Hop.chain(Hops.NoRepo) == {:error, {:incomplete_relation, Hops.NoRepo, :repo}}
    end

    test "a Postgres resource whose declared schema is empty" do
      assert Hop.chain(Hops.EmptySchema) ==
               {:error, {:incomplete_relation, Hops.EmptySchema, :schema}}
    end
  end
end

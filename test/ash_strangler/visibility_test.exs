# SPDX-FileCopyrightText: 2026 Luke Galea
#
# SPDX-License-Identifier: MIT

defmodule AshStrangler.VisibilityTest do
  @moduledoc """
  The visibility probe, against the real ledger, observation store and
  receipts. Missing or failed data first: every case where the probe could
  read an absence as a pass comes before the pass itself.
  """

  use AshStrangler.DataCase, async: false

  alias AshStrangler.Observation.Processor
  alias AshStrangler.Test.{Contract, DualWriteUser, RecordingObserver}

  defmodule Probe do
    use AshStrangler.Visibility,
      repo: AshStrangler.TestRepo,
      kinds: [
        contract: [resource: AshStrangler.Test.Contract],
        observed: [
          resource: AshStrangler.Test.Contract,
          observer: AshStrangler.Test.RecordingObserver
        ],
        exact: [
          resource: AshStrangler.Test.Contract,
          observer: AshStrangler.Test.RecordingObserver,
          change: &AshStrangler.VisibilityTest.change_from_context/2
        ],
        decommissioned: [resource: AshStrangler.Test.Contract, phase: :decommissioned],
        sideways: [resource: AshStrangler.Test.Contract, phase: :sideways],
        unstrangled: [resource: AshStrangler.Test.Legacy.Users],
        unledgered: [
          resource: AshStrangler.Test.DualWriteUser,
          observer: AshStrangler.Test.RecordingObserver
        ]
      ]
  end

  defmodule FailingRepo do
    def query!(_sql, _params),
      do: raise(Postgrex.Error, message: ~s(relation "strangler_receipts" does not exist))
  end

  defmodule BrokenProbe do
    use AshStrangler.Visibility,
      repo: AshStrangler.VisibilityTest.FailingRepo,
      kinds: [
        observed: [
          resource: AshStrangler.Test.Contract,
          observer: AshStrangler.Test.RecordingObserver
        ]
      ]
  end

  def change_from_context(_record, context), do: Map.get(context, :change, :none)

  @valid "00-4bf92f3577b34da6a3ce929d0e0e4736-00f067aa0ba902b7-01"

  setup do
    Application.put_env(:ash_strangler_test, :recording_mode, :ok)
    on_exit(fn -> Application.delete_env(:ash_strangler_test, :recording_mode) end)
    :ok
  end

  defp contract!(name \\ "v0") do
    Ash.create!(Contract, %{
      name: name,
      client_party_id: insert_legacy_party!(organization_id: Ash.UUID.generate()),
      vendor_party_id: insert_legacy_party!(organization_id: Ash.UUID.generate())
    })
  end

  defp rename_in_legacy!(record, name) do
    TestRepo.query!("UPDATE legacy.contracts SET name = $1 WHERE id = $2", [
      name,
      Ecto.UUID.dump!(record.id)
    ])
  end

  defp drain!(observers), do: {:ok, _} = Processor.drain(TestRepo, Contract, observers)

  defp newest_event_id do
    %Postgrex.Result{rows: [[id]]} =
      TestRepo.query!("SELECT max(id) FROM legacy_change_events")

    id
  end

  # The contract of `AshJourneys.Probe.await/7`, replicated so this package
  # need not depend on it: ask until `:visible` or `within` ms pass, on a clock
  # that advances 50 ms per ask. A timeout reports the last pending stage.
  defp await(probe, kind, record, within, context \\ %{}) do
    ask(probe, kind, record, within, context, 0, 1)
  end

  defp ask(probe, kind, record, within, context, waited, attempt) do
    case probe.visible(:other_app, kind, record, context) do
      :visible ->
        {:ok, %{waited_ms: waited, attempts: attempt}}

      {:error, reason} ->
        {:error, reason, %{waited_ms: waited, attempts: attempt}}

      {:pending, stage} when waited + 50 > within ->
        {:timeout, %{waited_ms: waited, attempts: attempt, stalled_at: stage}}

      {:pending, _stage} ->
        ask(probe, kind, record, within, context, waited + 50, attempt + 1)
    end
  end

  describe "what is never visible" do
    test "an unknown phase is an error, never visible, and a wait does not change it" do
      record = contract!()

      assert Probe.visible(:other_app, :decommissioned, record, %{}) ==
               {:error, {:unknown_phase, :decommissioned}}

      assert Probe.visible(:other_app, :sideways, record, %{}) ==
               {:error, {:unknown_phase, :sideways}}

      # A resource the package does not strangle has no phase at all.
      assert Probe.visible(:other_app, :unstrangled, record, %{}) ==
               {:error, {:unknown_phase, nil}}

      assert {:error, {:unknown_phase, :decommissioned}, %{attempts: 1}} =
               await(Probe, :decommissioned, record, 1_000)
    end

    test "a missing receipt is pending, and a bounded wait times out on it" do
      record = contract!()
      # Projected, but delivered to no observer: no receipt exists.
      drain!([])

      assert Probe.visible(:other_app, :observed, record, %{}) ==
               {:pending, :awaiting_receipt}

      assert {:timeout, %{stalled_at: :awaiting_receipt, waited_ms: waited}} =
               await(Probe, :observed, record, 500)

      assert waited <= 500
    end

    test "a change not yet projected is pending, and times out the same way" do
      record = contract!()

      assert Probe.visible(:other_app, :observed, record, %{}) == {:pending, :projecting}

      assert {:timeout, %{stalled_at: :projecting}} = await(Probe, :observed, record, 200)
    end

    test "a receipt in error is still pending: the observer has not taken the change" do
      record = contract!()
      Application.put_env(:ash_strangler_test, :recording_mode, {:error, :boom})

      assert {:error, {:observer_errors, _}} =
               Processor.drain(TestRepo, Contract, [RecordingObserver])

      assert Probe.visible(:other_app, :observed, record, %{}) ==
               {:pending, :awaiting_receipt}
    end

    test "a quarantined receipt is an error" do
      record = contract!()
      Application.put_env(:ash_strangler_test, :recording_mode, :quarantine)
      drain!([RecordingObserver])

      assert {:error, {:quarantined, reason}} =
               Probe.visible(:other_app, :observed, record, %{})

      assert reason =~ "asked_to"
    end

    test "an older change's ok receipt does not make a newer change visible" do
      record = contract!()
      drain!([RecordingObserver])
      assert Probe.visible(:other_app, :observed, record, %{}) == :visible

      # A second write: its own event, not yet projected or received.
      rename_in_legacy!(record, "v1")

      assert Probe.visible(:other_app, :observed, record, %{}) == {:pending, :projecting}
      assert %{change_id: change_id} = Probe.explain(:other_app, :observed, record, %{})
      assert change_id == newest_event_id()

      drain!([])
      assert Probe.visible(:other_app, :observed, record, %{}) == {:pending, :awaiting_receipt}
    end

    test "a record with no change in the ledger is pending on the change" do
      assert Probe.visible(:other_app, :observed, Ash.UUID.generate(), %{}) ==
               {:pending, :no_change}
    end

    test "a named change that does not exist, or none named, is pending on the change" do
      record = contract!()
      drain!([RecordingObserver])

      assert Probe.visible(:other_app, :exact, record, %{}) == {:pending, :no_change}

      assert Probe.visible(:other_app, :exact, record, %{change: {:ok, newest_event_id() + 1}}) ==
               {:pending, :no_change}
    end

    test "no record, an unknown kind and an unledgered resource are errors" do
      assert Probe.visible(:other_app, :observed, nil, %{}) == {:error, :no_record}
      assert Probe.visible(:other_app, :nope, "x", %{}) == {:error, {:unknown_kind, :nope}}
      assert Probe.visible(:other_app, :unledgered, "x", %{}) == {:error, :no_ledger}
      refute AshStrangler.Info.ledger?(DualWriteUser)
    end

    test "a failed query is an error, never visible" do
      assert {:error, {:query_failed, message}} =
               BrokenProbe.visible(:other_app, :observed, Ash.UUID.generate(), %{})

      assert message =~ "strangler_receipts"
    end
  end

  describe "what is visible" do
    test "a shared-row phase is visible on the first ask, with no wait" do
      record = contract!()

      assert Probe.visible(:other_app, :contract, record, %{}) == :visible

      assert {:ok, %{attempts: 1, waited_ms: 0}} = await(Probe, :contract, record, 1_000)

      assert %{path: :shared, phase: :dual_write, change_id: nil, latency_ms: nil} =
               Probe.explain(:other_app, :contract, record, %{})
    end

    test "an observed change is visible once its observer's receipt is ok, with its latency" do
      record = contract!()
      drain!([RecordingObserver])

      assert Probe.visible(:other_app, :observed, record, %{}) == :visible

      assert %{path: :observed, stage: :visible, latency_ms: latency, change_id: id} =
               Probe.explain(:other_app, :observed, record, %{})

      assert is_integer(latency) and latency >= 0
      assert id == newest_event_id()

      # The same change named exactly.
      assert Probe.visible(:other_app, :exact, record, %{change: {:ok, id}}) == :visible
    end

    test "kinds/0 lists what the module answers for" do
      assert :contract in Probe.kinds()
      assert Probe.kinds() == Enum.sort(Probe.kinds())
    end
  end

  describe "configuration" do
    test "an unknown option is refused" do
      assert_raise ArgumentError, ~r/unknown options \[:within\]/, fn ->
        AshStrangler.Visibility.config!(repo: TestRepo, kinds: [], within: 5)
      end

      assert_raise ArgumentError, ~r/kind :c: unknown options \[:observers\]/, fn ->
        AshStrangler.Visibility.config!(
          repo: TestRepo,
          kinds: [c: [resource: Contract, observers: []]]
        )
      end

      assert_raise ArgumentError, ~r/resource: is required/, fn ->
        AshStrangler.Visibility.config!(repo: TestRepo, kinds: [c: []])
      end
    end
  end

  describe "trace context on the ledger" do
    defp newest_traceparent do
      %Postgrex.Result{rows: [[traceparent]]} =
        TestRepo.query!("SELECT traceparent FROM legacy_change_events ORDER BY id DESC LIMIT 1")

      traceparent
    end

    test "a write with no trace context stores NULL" do
      record = contract!()
      rename_in_legacy!(record, "untraced")
      assert newest_traceparent() == nil
    end

    test "a malformed trace context stores NULL" do
      record = contract!()

      for bad <- [
            "garbage",
            String.upcase(@valid),
            "01-4bf92f3577b34da6a3ce929d0e0e4736-00f067aa0ba902b7-01",
            "00-00000000000000000000000000000000-00f067aa0ba902b7-01",
            "00-4bf92f3577b34da6a3ce929d0e0e4736-0000000000000000-01"
          ] do
        AshStrangler.Context.set(TestRepo, [traceparent: bad], fn ->
          rename_in_legacy!(record, "bad")
        end)

        assert newest_traceparent() == nil, "#{bad} was stored"
      end
    end

    test "a well-formed trace context is stored and reaches the observation" do
      record = contract!()
      drain!([RecordingObserver])

      AshStrangler.Context.set(TestRepo, [traceparent: @valid], fn ->
        rename_in_legacy!(record, "traced")
      end)

      assert newest_traceparent() == @valid
      drain!([RecordingObserver])

      %Postgrex.Result{rows: [[source]]} =
        TestRepo.query!(
          "SELECT source FROM strangler_observations WHERE source_event_id = $1",
          [newest_event_id()]
        )

      source = if is_binary(source), do: Jason.decode!(source), else: source
      assert source["traceparent"] == @valid
    end

    test "the trace context is not attribution" do
      assert AshStrangler.Context.statements(traceparent: @valid) ==
               [{"ash_strangler.traceparent", @valid}]

      record = contract!()

      AshStrangler.Context.set(TestRepo, [traceparent: @valid], fn ->
        rename_in_legacy!(record, "traced")
      end)

      %Postgrex.Result{rows: [[confidence]]} =
        TestRepo.query!(
          "SELECT actor_confidence FROM legacy_change_events ORDER BY id DESC LIMIT 1"
        )

      assert confidence == nil
    end

    test "a drain keeps working on a ledger that has no trace context column yet" do
      record = contract!()
      # Rolled back with the test's sandbox transaction.
      TestRepo.query!("ALTER TABLE legacy_change_events DROP COLUMN traceparent")

      drain!([RecordingObserver])

      assert Probe.visible(:other_app, :observed, record, %{}) == :visible

      %Postgrex.Result{rows: [[source]]} =
        TestRepo.query!(
          "SELECT source FROM strangler_observations WHERE source_event_id = $1",
          [newest_event_id()]
        )

      source = if is_binary(source), do: Jason.decode!(source), else: source
      assert Map.has_key?(source, "traceparent")
      assert source["traceparent"] == nil
    end
  end
end

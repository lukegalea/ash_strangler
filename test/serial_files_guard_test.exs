# SPDX-FileCopyrightText: 2026 Luke Galea
#
# SPDX-License-Identifier: MIT

defmodule AshStrangler.SerialFilesGuardTest do
  @moduledoc """
  Stops new serial tests and node-global writes in async tests. A test file that is not
  `async: true` runs alone. The files serial today are the seed list below; it only shrinks. A new
  serial file must say, in a comment within 4 lines above `async: false`, which global resource
  forces it. The checks are `ScopedEnv.Guard`'s. Plain file reads, no database.
  """

  use ExUnit.Case, async: true

  @this_file "test/serial_files_guard_test.exs"

  # Serial test files today. Make one async, then delete its line.
  @serial_seed ~w(
    test/ash_strangler/additive_regeneration_test.exs
    test/ash_strangler/archive_related_cascade_test.exs
    test/ash_strangler/backfill_test.exs
    test/ash_strangler/baseline_test.exs
    test/ash_strangler/check_catalog_test.exs
    test/ash_strangler/check_test.exs
    test/ash_strangler/codegen_test.exs
    test/ash_strangler/contract_test.exs
    test/ash_strangler/derived/derived_test.exs
    test/ash_strangler/derived/derived_verifier_test.exs
    test/ash_strangler/derived/tenancy_test.exs
    test/ash_strangler/dotted_relation_test.exs
    test/ash_strangler/dual_write_test.exs
    test/ash_strangler/estate_obligations_test.exs
    test/ash_strangler/estate_test.exs
    test/ash_strangler/eval_test.exs
    test/ash_strangler/events_bridge_test.exs
    test/ash_strangler/extension_store_test.exs
    test/ash_strangler/facade/explain_test.exs
    test/ash_strangler/facade/facade_info_test.exs
    test/ash_strangler/facade/facade_test.exs
    test/ash_strangler/facade/facade_transaction_test.exs
    test/ash_strangler/facade/facade_verifiers_test.exs
    test/ash_strangler/facade/hop_test.exs
    test/ash_strangler/join_test.exs
    test/ash_strangler/key_allocation_test.exs
    test/ash_strangler/key_derivation_test.exs
    test/ash_strangler/key_verifiers_test.exs
    test/ash_strangler/ledger_read_from_new_test.exs
    test/ash_strangler/listener_test.exs
    test/ash_strangler/mapping_fragment_test.exs
    test/ash_strangler/mapping_version_test.exs
    test/ash_strangler/mechanism_test.exs
    test/ash_strangler/obligations_test.exs
    test/ash_strangler/observation_test.exs
    test/ash_strangler/optimistic_lock_test.exs
    test/ash_strangler/own_source_names_runtime_test.exs
    test/ash_strangler/own_source_names_test.exs
    test/ash_strangler/packed_keys_test.exs
    test/ash_strangler/quoted_relation_test.exs
    test/ash_strangler/reconciler_test.exs
    test/ash_strangler/remodelling_test.exs
    test/ash_strangler/representation_test.exs
    test/ash_strangler/reverse_view_test.exs
    test/ash_strangler/reverse_writes_test.exs
    test/ash_strangler/round_trip_test.exs
    test/ash_strangler/set_expr_test.exs
    test/ash_strangler/snapshot_test.exs
    test/ash_strangler/sql/ledger_schema_test.exs
    test/ash_strangler/sql/printer_test.exs
    test/ash_strangler/state_machine_backed_test.exs
    test/ash_strangler/tenancy_test.exs
    test/ash_strangler/trigger_names_test.exs
    test/ash_strangler/twin_introspection_test.exs
    test/ash_strangler/twin_snapshot_test.exs
    test/ash_strangler/typed_null_test.exs
    test/ash_strangler/union/inversion_test.exs
    test/ash_strangler/union/shared_key_test.exs
    test/ash_strangler/union/union_collapse_test.exs
    test/ash_strangler/union/union_concurrency_test.exs
    test/ash_strangler/union/union_estate_test.exs
    test/ash_strangler/union/union_filter_test.exs
    test/ash_strangler/union/union_test.exs
    test/ash_strangler/union/union_verifier_test.exs
    test/ash_strangler/union/union_write_test.exs
    test/ash_strangler/verifiers_test.exs
    test/ash_strangler/verify_archival_test.exs
    test/ash_strangler/verify_collapse_reads_back_test.exs
    test/ash_strangler/visibility_test.exs
    test/ash_strangler/write_source_names_test.exs
  )

  defp async?(path), do: path |> File.read!() |> ScopedEnv.Guard.async?()

  defp test_files do
    for path <- Path.wildcard("test/**/*_test.exs"), path != @this_file, do: path
  end

  defp serial_files, do: Enum.reject(test_files(), &async?/1)

  test "a serial test file is on the seed list or names the global resource that forces it" do
    undocumented =
      serial_files()
      |> ScopedEnv.Guard.undocumented_serial()
      |> Enum.map(&(&1 |> String.split(":", parts: 2) |> hd()))

    offences =
      for path <- serial_files(),
          path not in @serial_seed,
          not (File.read!(path) =~ "async: false" and path not in undocumented) do
        "#{path}: not `async: true`. Make it async, or write `async: false` with a comment " <>
          "within 4 lines above it naming the global resource"
      end

    assert offences == []
  end

  test "every serial seed entry is still a serial test file, so the list only shrinks" do
    offences =
      for path <- @serial_seed,
          reason = stale(path),
          do: "#{path}: #{reason}; delete it from the seed list"

    assert offences == []
  end

  test "an async test file writes no node-global state" do
    assert ScopedEnv.Guard.global_writes(test_files()) == []
  end

  defp stale(path) do
    cond do
      not File.exists?(path) -> "gone"
      async?(path) -> "now async"
      true -> nil
    end
  end
end

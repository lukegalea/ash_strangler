# SPDX-FileCopyrightText: 2026 Luke Galea
#
# SPDX-License-Identifier: MIT

defmodule AshStrangler.SerialFilesGuardTest do
  # The checks are ScopedEnv.Guard.Case's (plain file reads, no database). Every list only
  # shrinks: make a file async, or move its write to ScopedEnv.Test, then delete its line.
  use ScopedEnv.Guard.Case,
    # Serial test files when the guard went in.
    serial_seed: ~w(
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
end

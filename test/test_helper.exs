# SPDX-FileCopyrightText: 2026 Luke Galea
#
# SPDX-License-Identifier: MIT

alias AshStrangler.Test.LegacySchema
alias AshStrangler.TestRepo

# AshStrangler is a library, so nothing starts the repo for us.
case Ecto.Adapters.Postgres.storage_up(TestRepo.config()) do
  :ok -> :ok
  {:error, :already_up} -> :ok
  {:error, reason} -> raise "could not create the test database: #{inspect(reason)}"
end

{:ok, _pid} = TestRepo.start_link()

# The laws env runs `mix test laws/... --only laws`: pure translation and kernel checks,
# no fixtures, no sandbox. The fixture modules are not even compiled under `:laws`
# (see `elixirc_paths/1` in mix.exs).
if Mix.env() == :test do
  # Installs the legacy fixture schema and the GENERATED view over it, committed,
  # before the sandbox starts intercepting. Tests then run inside a transaction
  # that rolls back, so they share this schema and never rebuild it.
  LegacySchema.install!()
  AshStrangler.Test.Clinic.install!()
  AshStrangler.Test.ClinicDerived.install!()

  Ecto.Adapters.SQL.Sandbox.mode(TestRepo, :manual)
end

ExUnit.start()

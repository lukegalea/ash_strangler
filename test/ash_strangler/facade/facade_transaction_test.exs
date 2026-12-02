# SPDX-FileCopyrightText: 2026 Luke Galea
#
# SPDX-License-Identifier: MIT

defmodule AshStrangler.Facade.TransactionTest do
  @moduledoc """
  A facade write is one transaction over its source's data layer: an error
  after the source update leaves the source row as it was, so a retry writes
  once. The source is on the test repo; its table is created inside the test's
  sandbox transaction and goes with it.
  """

  use AshStrangler.DataCase, async: false

  alias AshStrangler.Test.Facades.{Account, AccountView}

  setup do
    AshStrangler.TestRepo.query!(
      "CREATE TABLE public.facade_accounts (id uuid PRIMARY KEY, balance integer NOT NULL)"
    )

    id = Ash.UUID.generate()

    Account
    |> Ash.Changeset.for_create(:open, %{id: id, balance: 10})
    |> Ash.create!()

    %{id: id}
  end

  test "an error raised after the source update rolls the update back", %{id: id} do
    # The update stores -5, then loading `checked_balance` for the returned
    # record raises: after the source action, inside the facade write.
    result =
      try do
        AccountView
        |> Ash.ActionInput.for_action(:set_balance, %{id: id, balance: -5})
        |> Ash.run_action()
      rescue
        error -> {:raised, error}
      end

    refute match?({:ok, _}, result)
    assert balance(id) == 10
  end

  test "a write that succeeds is committed and returns the record a read returns", %{id: id} do
    assert {:ok, %AccountView{balance: 7, checked: 7}} =
             AccountView
             |> Ash.ActionInput.for_action(:set_balance, %{id: id, balance: 7})
             |> Ash.run_action()

    assert balance(id) == 7
  end

  test "a write the source refuses changes nothing", %{id: id} do
    assert {:error, _} =
             AccountView
             |> Ash.ActionInput.for_action(:set_balance, %{id: id, balance: nil})
             |> Ash.run_action()

    assert balance(id) == 10
  end

  defp balance(id) do
    %Postgrex.Result{rows: [[balance]]} =
      AshStrangler.TestRepo.query!("SELECT balance FROM public.facade_accounts WHERE id = $1", [
        Ecto.UUID.dump!(id)
      ])

    balance
  end
end

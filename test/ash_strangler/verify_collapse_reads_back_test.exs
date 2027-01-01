# SPDX-FileCopyrightText: 2026 Luke Galea
#
# SPDX-License-Identifier: MIT

defmodule AshStrangler.VerifyCollapseReadsBackTest do
  @moduledoc """
  A plain collapse state must read back as itself: the verifier runs each state's write through
  `AshStrangler.Eval` and reads the stored row through the same lens.
  """

  use ExUnit.Case, async: false

  import ExUnit.CaptureIO

  alias AshStrangler.Verifiers.VerifyCollapseReadsBack

  @status ~S|
    attribute :status, :atom do
      public? true
      constraints one_of: [:archived, :active]
    end
  |

  test "accepts a table whose every state reads back as itself" do
    probe =
      define(~S/
        collapse :status do
          hit_policy :first

          state :archived, when: expr(not is_nil(deleted_at)), set: [deleted_at: expr(now())]
          state :active, when: :otherwise, set: [deleted_at: nil]
        end
      /)

    assert VerifyCollapseReadsBack.verify(probe) == :ok
  end

  test "accepts a state that stamps its column with touch()" do
    probe =
      define(~S/
        collapse :status do
          hit_policy :first

          state :archived, when: expr(not is_nil(deleted_at)), set: [deleted_at: touch()]
          state :active, when: :otherwise, set: [deleted_at: nil]
        end
      /)

    assert VerifyCollapseReadsBack.verify(probe) == :ok
  end

  test "has nothing to check on a read-only collapse, whose states are never written" do
    probe =
      define(~S/
        collapse :status do
          hit_policy :first
          read_only? true
          because "the legacy job owns this column"

          state :archived, when: expr(not is_nil(deleted_at)), set: [deleted_at: nil]
          state :active, when: :otherwise, set: [deleted_at: nil]
        end
      /)

    assert VerifyCollapseReadsBack.verify(probe) == :ok
  end

  test "refuses a state whose write fails its own guard" do
    probe =
      define(~S/
        collapse :status do
          hit_policy :first

          state :archived, when: expr(not is_nil(deleted_at)), set: [deleted_at: nil]
          state :active, when: :otherwise, set: [deleted_at: nil]
        end
      /)

    assert {:error, error} = VerifyCollapseReadsBack.verify(probe)
    message = Exception.message(error)
    assert message =~ "state :archived stores [deleted_at: nil]"
    assert message =~ "reads back as :active"
  end

  test "refuses a state whose write is captured by a guard above it" do
    probe =
      define(
        ~S|
        attribute :status, :atom do
          public? true
          constraints one_of: [:archived, :active, :hidden]
        end
      |,
        ~S/
        collapse :status do
          hit_policy :first

          state :archived, when: expr(not is_nil(deleted_at)), set: [deleted_at: expr(now())]
          state :hidden, when: expr(not is_nil(deleted_at)), set: [deleted_at: expr(now())]
          state :active, when: :otherwise, set: [deleted_at: nil]
        end
      /
      )

    assert {:error, error} = VerifyCollapseReadsBack.verify(probe)
    assert Exception.message(error) =~ "state :hidden stores"
    assert Exception.message(error) =~ "reads back as :archived"
  end

  test "still judges the states decided before a call the BEAM cannot run" do
    probe =
      define(
        ~S|
        attribute :status, :atom do
          public? true
          constraints one_of: [:archived, :hidden, :odd, :active]
        end
      |,
        ~S/
        collapse :status do
          hit_policy :first

          state :archived, when: expr(not is_nil(deleted_at)), set: [deleted_at: expr(now())]
          state :hidden, when: expr(not is_nil(deleted_at)), set: [deleted_at: expr(now())]
          state :odd, when: expr(contains(deleted_at, "x")), set: [deleted_at: nil]
          state :active, when: :otherwise, set: [deleted_at: nil]
        end
      /
      )

    assert {:error, error} = VerifyCollapseReadsBack.verify(probe)
    assert Exception.message(error) =~ "state :hidden stores"
  end

  test "does not judge a state whose guard reads a column no state writes" do
    probe =
      define(~S/
        collapse :status do
          hit_policy :first

          state :archived, when: expr(is_nil(salt)), set: [deleted_at: nil]
          state :active, when: :otherwise, set: [deleted_at: nil]
        end
      /)

    assert VerifyCollapseReadsBack.verify(probe) == :ok
  end

  defp define(collapse), do: define(@status, collapse)

  defp define(attrs, collapse) do
    name = "AshStrangler.VerifyCollapseReadsBackTest.Probe#{System.unique_integer([:positive])}"

    {result, _io} =
      with_io(:stderr, fn ->
        Code.eval_string(
          """
          defmodule #{name} do
            use Ash.Resource,
              domain: nil,
              validate_domain_inclusion?: false,
              data_layer: AshPostgres.DataLayer,
              extensions: [AshStrangler.Resource]

            postgres do
              table "reads_back_probe_v"
              schema "verified"
              repo AshStrangler.TestRepo
              migrate? false
            end

            attributes do
              attribute :id, :uuid, primary_key?: true, allow_nil?: false
              attribute :login, :string, public?: true
              #{attrs}
            end

            actions do
              defaults [:read]
            end

            strangler do
              phase :dual_write

              source AshStrangler.Test.Legacy.Users do
                key :id, from: :id, strategy: {:uuid_v5, namespace: "6b1e8b2c-6f6d-4a4a-9f1a-5b0e0d3c4a71"}
                map :login, from: :login

                #{collapse}
              end
            end
          end
          """,
          [],
          file: "probe_reads_back.ex"
        )
      end)

    {{:module, module, _, _}, _binding} = result
    module.spark_dsl_config()
  end
end

# SPDX-FileCopyrightText: 2026 Luke Galea
#
# SPDX-License-Identifier: MIT

defmodule AshStrangler.Facade.VerifiersTest.LaxDomain do
  @moduledoc false
  use Ash.Domain, validate_config_inclusion?: false

  authorization do
    authorize :when_requested
  end

  resources do
    allow_unregistered? true
  end
end

defmodule AshStrangler.Facade.VerifiersTest.StrictDomain do
  @moduledoc false
  use Ash.Domain, validate_config_inclusion?: false

  authorization do
    authorize :always
  end

  resources do
    allow_unregistered? true
  end
end

defmodule AshStrangler.Facade.VerifiersTest do
  @moduledoc """
  Each case is phrased as the mistake being caught: a facade that compiles
  when it should not is a vocabulary that lies about a source it does not
  own. Probes compile against the real Task fixture, then each verifier runs
  over `spark_dsl_config/0` and is named in the assertion — the same harness
  `AshStrangler.VerifiersTest` uses.
  """

  use ExUnit.Case, async: false

  import ExUnit.CaptureIO

  # The probe's baseline: a correct facade over the Task fixture. `secret` is
  # declared only by the sensitive probes.
  @baseline """
  facade do
    source AshStrangler.Test.Facades.Task

    map :id, from: :id
    map :title, from: :name

    decode :state, from: :status,
      values: %{open: :new, done: :finished, cancelled: :cancelled}

    hide :org_id, because: "The probe has no tenants."
    hide :estimate_minutes, because: "The probe does not show effort."
    hide :internal_notes, because: "Not part of this vocabulary."
    defer :legacy_ref
  end
  """

  describe "the source" do
    test "a source with no such read action is refused, naming both" do
      body = """
      facade do
        source AshStrangler.Test.Facades.Task
        read_action :no_such_read

        map :id, from: :id
        map :title, from: :name

        hide :org_id, because: "The probe has no tenants."
        hide :estimate_minutes, because: "The probe does not show effort."
        hide :status, because: "The probe does not show state."
        hide :internal_notes, because: "Not part of this vocabulary."
        defer :legacy_ref
      end
      """

      message = assert_rejected_by(AshStrangler.Facade.Verifiers.VerifySource, body)
      assert message =~ "no_such_read"
      assert message =~ "Task"
    end

    test "a `from:` the source does not have is refused, naming it" do
      body = """
      facade do
        source AshStrangler.Test.Facades.Task

        map :id, from: :id
        map :title, from: :typo_column

        hide :org_id, because: "The probe has no tenants."
        hide :estimate_minutes, because: "The probe does not show effort."
        hide :status, because: "The probe does not show state."
        hide :internal_notes, because: "Not part of this vocabulary."
        defer :legacy_ref
      end
      """

      message = assert_rejected_by(AshStrangler.Facade.Verifiers.VerifySource, body)
      assert message =~ "typo_column"
    end

    test "an entry naming an attribute the facade does not declare is refused" do
      body = """
      facade do
        source AshStrangler.Test.Facades.Task

        map :id, from: :id
        map :title, from: :name
        map :typo, from: :name

        hide :org_id, because: "The probe has no tenants."
        hide :estimate_minutes, because: "The probe does not show effort."
        hide :status, because: "The probe does not show state."
        hide :internal_notes, because: "Not part of this vocabulary."
        defer :legacy_ref
      end
      """

      message = assert_rejected_by(AshStrangler.Facade.Verifiers.VerifySource, body)
      assert message =~ "typo"
    end
  end

  describe "every attribute is one the evaluator runs" do
    defp evaluable_body(title_map) do
      """
      facade do
        source AshStrangler.Test.Facades.Task

        map :id, from: :id
        #{title_map}

        decode :state, from: :status,
          values: %{open: :new, done: :finished, cancelled: :cancelled}

        hide :org_id, because: "The probe has no tenants."
        hide :estimate_minutes, because: "The probe does not show effort."
        hide :internal_notes, because: "Not part of this vocabulary."
        defer :legacy_ref
      end
      """
    end

    test "a `fragment` is refused, naming the attribute and the fragment" do
      body =
        evaluable_body(
          ~S|map :title, from: expr(fragment("upper(?)", name)), read_only?: true, because: "probe"|
        )

      message = assert_rejected_by(AshStrangler.Facade.Verifiers.VerifyEvaluable, body)
      assert message =~ ":title"
      assert message =~ ~s|the fragment "upper(?)"|
    end

    test "an `exists` is refused, naming the attribute" do
      body = """
      facade do
        source AshStrangler.Test.Facades.Parent

        map :id, from: :id
        map :name, from: :name
        map :has_ok, from: expr(exists(children, ok == true)), read_only?: true, because: "probe"
      end
      """

      message = assert_rejected_by(AshStrangler.Facade.Verifiers.VerifyEvaluable, body)
      assert message =~ ":has_ok"
      assert message =~ "exists(...)"
    end

    test "a function the evaluator has no clause for is refused, naming it" do
      body =
        evaluable_body(
          ~S|map :title, from: expr(if(contains(name, "a"), do: name, else: "")), read_only?: true, because: "probe"|
        )

      message = assert_rejected_by(AshStrangler.Facade.Verifiers.VerifyEvaluable, body)
      assert message =~ ":title"
      assert message =~ "the call contains/2"
    end

    test "a rename and a decode compile" do
      verify_compiles(evaluable_body("map :title, from: :name"))
    end
  end

  describe "the facade owns nothing" do
    test "a field policy is refused" do
      body =
        @baseline <>
          """
          field_policies do
            field_policy :title do
              authorize_if always()
            end

            field_policy :* do
              authorize_if always()
            end
          end
          """

      message = assert_rejected_by(AshStrangler.Facade.Verifiers.VerifyOwnShape, body)
      assert message =~ "field_policy"
    end

    test "a policy block is refused" do
      body =
        @baseline <>
          """
          policies do
            policy always() do
              authorize_if always()
            end
          end
          """

      message = assert_rejected_by(AshStrangler.Facade.Verifiers.VerifyOwnShape, body)
      assert message =~ "policy"
    end

    test "a create action of its own is refused" do
      body =
        @baseline <>
          """
          actions do
            create :create do
              accept [:title]
            end
          end
          """

      message = assert_rejected_by(AshStrangler.Facade.Verifiers.VerifyOwnShape, body)
      assert message =~ "create"
    end

    test "an update action of its own is refused" do
      body =
        @baseline <>
          """
          actions do
            update :update do
              accept [:title]
            end
          end
          """

      message = assert_rejected_by(AshStrangler.Facade.Verifiers.VerifyOwnShape, body)
      assert message =~ "update"
    end

    test "a destroy action of its own is refused" do
      body =
        @baseline <>
          """
          actions do
            destroy :destroy do
            end
          end
          """

      message = assert_rejected_by(AshStrangler.Facade.Verifiers.VerifyOwnShape, body)
      assert message =~ "destroy"
    end

    test "a read action that is not the facade manual read is refused" do
      body =
        """
        actions do
          read :read do
            primary? true
          end
        end

        """ <> @baseline

      message = assert_rejected_by(AshStrangler.Facade.Verifiers.VerifyOwnShape, body)
      assert message =~ "manual"
    end

    test "the facade's own manual read is accepted" do
      body =
        """
        actions do
          read :read do
            primary? true
            manual AshStrangler.Facade.Read
          end
        end

        """ <> @baseline

      assert :ok = verify_compiles(body)
    end
  end

  describe "sensitive? is inherited, never set" do
    test "a sensitive attribute over an insensitive source is refused" do
      body = """
      attributes do
        attribute :secret, :string, public?: true, sensitive?: true
      end

      facade do
        source AshStrangler.Test.Facades.Task

        map :id, from: :id
        map :title, from: :name
        map :secret, from: :internal_notes

        decode :state, from: :status,
          values: %{open: :new, done: :finished, cancelled: :cancelled}

        hide :org_id, because: "The probe has no tenants."
        hide :estimate_minutes, because: "The probe does not show effort."
        defer :legacy_ref
      end
      """

      message = assert_rejected_by(AshStrangler.Facade.Verifiers.VerifySensitive, body)
      assert message =~ "secret"
      assert message =~ "Drop the flag"
    end

    test "an insensitive attribute over a sensitive source is refused" do
      # The Credential's `number` is sensitive; the probe's `number` is not.
      body = """
      facade do
        source AshStrangler.Test.Facades.Credential

        map :id, from: :id
        map :title, from: :holder
        map :number, from: :number
        concat :notes, from: [:holder, :number],
          read_only?: true,
          because: "A display string cannot be split back."
      end
      """

      message = assert_rejected_by(AshStrangler.Facade.Verifiers.VerifySensitive, body)
      assert message =~ ":number"
      assert message =~ "sensitive? true"
    end

    test "an attribute sensitive in both directions compiles" do
      body = """
      attributes do
        attribute :secret, :string, public?: true, sensitive?: true
      end

      facade do
        source AshStrangler.Test.Facades.Credential

        map :id, from: :id
        map :title, from: :holder
        map :secret, from: :number
      end
      """

      assert :ok = verify_compiles(body)
    end
  end

  describe "public? is no wider than the source's" do
    test "a public attribute over a private source field is refused, naming both" do
      body = """
      facade do
        source AshStrangler.Test.Facades.Credential

        map :id, from: :id
        map :title, from: :holder
        map :notes, from: :holder_key
        hide :number, because: "The probe does not show the number."
      end
      """

      message = assert_rejected_by(AshStrangler.Facade.Verifiers.VerifyPublic, body)
      assert message =~ ":notes is `public? true` but reads :holder_key"
      assert message =~ "private on AshStrangler.Test.Facades.Credential"
    end

    test "a private attribute over a public source field compiles" do
      body = """
      attributes do
        attribute :key, :string
      end

      facade do
        source AshStrangler.Test.Facades.Credential

        map :id, from: :id
        map :title, from: :holder
        map :key, from: :holder, read_only?: true, because: "The title writes the holder."
        hide :number, because: "The probe does not show the number."
      end
      """

      assert :ok = verify_compiles(body)
    end

    test "a private attribute over a private source field compiles" do
      body = """
      attributes do
        attribute :key, :string
      end

      facade do
        source AshStrangler.Test.Facades.Credential

        map :id, from: :id
        map :title, from: :holder
        map :key, from: :holder_key
        hide :number, because: "The probe does not show the number."
      end
      """

      assert :ok = verify_compiles(body)
    end
  end

  describe "writes" do
    test "`via:` naming a missing source action does not compile, naming source and action" do
      body =
        write_body("write :finish, via: :no_such_action, sets: [state: :finished]")

      message = assert_rejected_by(AshStrangler.Facade.Verifiers.VerifyWrites, body)
      assert message =~ "no_such_action"
      assert message =~ "Task"
    end

    test "`via:` naming a non-update action does not compile" do
      body = write_body("write :finish, via: :create, sets: [state: :finished]")

      message = assert_rejected_by(AshStrangler.Facade.Verifiers.VerifyWrites, body)
      assert message =~ "create action"
    end

    test "a read-only lens write does not compile and names the `because:`" do
      body = """
      facade do
        source AshStrangler.Test.Facades.Task

        map :id, from: :id
        map :title, from: :name

        map :state, from: expr(status),
          read_only?: true,
          because: "This probe reads state, it does not decide it."

        hide :org_id, because: "The probe has no tenants."
        hide :estimate_minutes, because: "The probe does not show effort."
        hide :internal_notes, because: "Not part of this vocabulary."
        defer :legacy_ref

        write :finish, via: :complete, sets: [state: :finished]
      end
      """

      message = assert_rejected_by(AshStrangler.Facade.Verifiers.VerifyWrites, body)
      assert message =~ "This probe reads state, it does not decide it."
    end

    test "a `sets:` value the source action does not set does not compile" do
      body = write_body("write :finish, via: :complete, sets: [state: :cancelled]")

      message = assert_rejected_by(AshStrangler.Facade.Verifiers.VerifyWrites, body)
      assert message =~ "does not set :status to :cancelled"
      assert message =~ "status: :done"
    end

    test "an `accepts:` column the action does not accept does not compile" do
      body = write_body("write :rename, via: :set_estimate, accepts: [:title]")

      message = assert_rejected_by(AshStrangler.Facade.Verifiers.VerifyWrites, body)
      assert message =~ ":name"
      assert message =~ "neither accepts"
    end

    test "an `accepts:` column the action copies from an argument compiles" do
      body = """
      facade do
        source AshStrangler.Test.Facades.Task

        map :id, from: :id
        map :notes, from: :internal_notes

        hide :org_id, because: "The probe has no tenants."
        hide :name, because: "Not part of this vocabulary."
        hide :status, because: "Not part of this vocabulary."
        hide :estimate_minutes, because: "The probe does not show effort."
        defer :legacy_ref

        write :annotate, via: :annotate, accepts: [:notes]
      end
      """

      assert :ok = verify_compiles(body)
    end

    test "a `sets:` value a `transition_state` does not reach does not compile" do
      body = """
      facade do
        source AshStrangler.Test.Facades.Ticket

        map :id, from: :id
        map :title, from: :title
        decode :state, from: :state, values: %{open: :new, closed: :finished}

        write :close, via: :close, sets: [state: :new]
      end
      """

      message = assert_rejected_by(AshStrangler.Facade.Verifiers.VerifyWrites, body)
      assert message =~ "does not set :state to :open"
      assert message =~ "state: :closed"
    end

    test "a `sets:` value only a conditional change sets does not compile, naming the action and the condition" do
      body = write_body("write :finish, via: :complete_if_estimated, sets: [state: :finished]")

      message = assert_rejected_by(AshStrangler.Facade.Verifiers.VerifyWrites, body)
      assert message =~ "`via: :complete_if_estimated` sets :status to :done"
      assert message =~ "only when present(attributes: [:estimate_minutes]"
      assert message =~ "conditional change does not count"
    end

    test "an `accepts:` column only a conditional change copies does not compile, naming the condition" do
      body = """
      facade do
        source AshStrangler.Test.Facades.Task

        map :id, from: :id
        map :notes, from: :internal_notes

        hide :org_id, because: "The probe has no tenants."
        hide :name, because: "Not part of this vocabulary."
        hide :status, because: "Not part of this vocabulary."
        hide :estimate_minutes, because: "The probe does not show effort."
        defer :legacy_ref

        write :annotate, via: :annotate_if_estimated, accepts: [:notes]
      end
      """

      message = assert_rejected_by(AshStrangler.Facade.Verifiers.VerifyWrites, body)
      assert message =~ "`via: :annotate_if_estimated` neither accepts"
      assert message =~ "copies :note only when present(attributes: [:estimate_minutes]"
    end

    test "a write naming no `sets:` and no `accepts:` does not compile" do
      body = write_body("write :finish, via: :complete")

      message = assert_rejected_by(AshStrangler.Facade.Verifiers.VerifyWrites, body)
      assert message =~ "no `sets:` and no `accepts:`"
    end

    test "a correct write compiles" do
      body = write_body("write :finish, via: :complete, sets: [state: :finished]")
      assert :ok = verify_compiles(body)
    end
  end

  describe "routes" do
    @routed """
    write :finish, via: :complete, sets: [state: :finished]
    write :drop, via: :cancel, sets: [state: :cancelled]
    write :annotate, via: :annotate, accepts: [:notes]
    """

    test "a route naming no write of the facade does not compile, naming it" do
      body =
        route_body(
          ~S|route :set_state, attribute: :state, writes: [:finish, :reopen], because: "No."|
        )

      message = assert_rejected_by(AshStrangler.Facade.Verifiers.VerifyWrites, body)
      assert message =~ ":reopen, which is no `write`"
    end

    test "a route naming a write that does not set its attribute by value does not compile" do
      body =
        route_body(
          ~S|route :set_state, attribute: :state, writes: [:finish, :annotate], because: "No."|
        )

      message = assert_rejected_by(AshStrangler.Facade.Verifiers.VerifyWrites, body)
      assert message =~ "`write :annotate`, which does not set :state by value"
    end

    test "a route over an attribute no lens produces does not compile" do
      body =
        route_body(~S|route :set_colour, attribute: :colour, writes: [:finish], because: "No."|)

      message = assert_rejected_by(AshStrangler.Facade.Verifiers.VerifyWrites, body)
      assert message =~ "routes on :colour, which no lens produces"
    end

    test "two writes of a route that set one value do not compile" do
      body =
        route_body(
          ~S|write :close, via: :complete, sets: [state: :finished]| <>
            "\n" <>
            ~S|route :set_state, attribute: :state, writes: [:finish, :close], because: "No."|
        )

      message = assert_rejected_by(AshStrangler.Facade.Verifiers.VerifyWrites, body)
      assert message =~ "all set :state to :finished"
    end

    test "a correct route compiles" do
      body =
        route_body(
          ~S|route :set_state, attribute: :state, writes: [:finish, :drop], because: "No."|
        )

      assert :ok = verify_compiles(body)
    end

    test "a route with no writes compiles: it refuses every value" do
      body = route_body(~S|route :set_state, attribute: :state, because: "No."|)
      assert :ok = verify_compiles(body)
    end

    test "a route without `because:` does not compile" do
      assert_raise Spark.Error.DslError, ~r/because/, fn ->
        define(
          route_body(~S|route :set_state, attribute: :state, writes: [:finish]|),
          AshStrangler.Test.Facades
        )
      end
    end
  end

  defp route_body(route) do
    """
    facade do
      source AshStrangler.Test.Facades.Task

      map :id, from: :id
      map :title, from: :name
      map :notes, from: :internal_notes

      decode :state, from: :status,
        values: %{open: :new, done: :finished, cancelled: :cancelled}

      hide :org_id, because: "The probe has no tenants."
      hide :estimate_minutes, because: "The probe does not show effort."
      defer :legacy_ref

    #{@routed}
      #{route}
    end
    """
  end

  defp write_body(write) do
    """
    facade do
      source AshStrangler.Test.Facades.Task

      map :id, from: :id
      map :title, from: :name

      decode :state, from: :status,
        values: %{open: :new, done: :finished, cancelled: :cancelled}

      hide :org_id, because: "The probe has no tenants."
      hide :estimate_minutes, because: "The probe does not show effort."
      hide :internal_notes, because: "Not part of this vocabulary."
      defer :legacy_ref

      #{write}
    end
    """
  end

  describe "the estate" do
    test "a source attribute neither exposed, hidden nor deferred fails with its name" do
      body = """
      facade do
        source AshStrangler.Test.Facades.Task

        map :id, from: :id
        map :title, from: :name

        decode :state, from: :status,
          values: %{open: :new, done: :finished, cancelled: :cancelled}

        hide :org_id, because: "The probe has no tenants."
        hide :estimate_minutes, because: "The probe does not show effort."
        defer :legacy_ref
      end
      """

      message = assert_rejected_by(AshStrangler.Facade.Verifiers.VerifyEstate, body)
      assert message =~ "internal_notes"
    end

    test "`hide` of a read attribute fails" do
      body = """
      facade do
        source AshStrangler.Test.Facades.Task

        map :id, from: :id
        map :title, from: :name
        map :notes, from: :internal_notes

        decode :state, from: :status,
          values: %{open: :new, done: :finished, cancelled: :cancelled}

        hide :org_id, because: "The probe has no tenants."
        hide :estimate_minutes, because: "The probe does not show effort."
        hide :internal_notes, because: "Not part of this vocabulary."
        defer :legacy_ref
      end
      """

      message = assert_rejected_by(AshStrangler.Facade.Verifiers.VerifyEstate, body)
      assert message =~ "internal_notes is hidden but some lens reads it"
    end

    test "`hide` and `defer` naming a non-existent source attribute fail" do
      body = """
      facade do
        source AshStrangler.Test.Facades.Task

        map :id, from: :id
        map :title, from: :name

        decode :state, from: :status,
          values: %{open: :new, done: :finished, cancelled: :cancelled}

        hide :org_id, because: "The probe has no tenants."
        hide :estimate_minutes, because: "The probe does not show effort."
        hide :internal_notes, because: "Not part of this vocabulary."
        hide :no_such_attribute, because: "A typo is a hole, not a note."
        defer :also_missing
        defer :legacy_ref
      end
      """

      message = assert_rejected_by(AshStrangler.Facade.Verifiers.VerifyEstate, body)
      assert message =~ "no_such_attribute"
      assert message =~ "also_missing"
    end
  end

  describe "obligations" do
    test "a decode that does not cover the source's values fails compilation" do
      body = """
      facade do
        source AshStrangler.Test.Facades.Task

        map :id, from: :id
        map :title, from: :name

        decode :state, from: :status, values: %{open: :new, done: :finished}

        hide :org_id, because: "The probe has no tenants."
        hide :estimate_minutes, because: "The probe does not show effort."
        hide :internal_notes, because: "Not part of this vocabulary."
        defer :legacy_ref
      end
      """

      message = assert_rejected_by(AshStrangler.Facade.Verifiers.VerifyObligations, body)
      assert message =~ "cancelled"
    end
  end

  describe "the domain's authorization" do
    test "a `when_requested` facade over a `by_default` source is refused, naming both domains" do
      message =
        assert_rejected_by(
          AshStrangler.Facade.Verifiers.VerifyAuthorization,
          @baseline,
          AshStrangler.Facade.VerifiersTest.LaxDomain
        )

      assert message =~ "AshStrangler.Facade.VerifiersTest.LaxDomain"
      assert message =~ "AshStrangler.Test.Facades"
      assert message =~ "when_requested"
      assert message =~ "by_default"
    end

    test "equal settings compile" do
      # The probe and its source, the Task fixture, share a domain.
      verify_compiles(@baseline)
    end

    test "a stricter facade compiles" do
      verify_compiles(@baseline, AshStrangler.Facade.VerifiersTest.StrictDomain)
    end
  end

  describe "a collapse" do
    test "a value declared twice is refused, naming the clause that never takes effect" do
      body = """
      facade do
        source AshStrangler.Test.Facades.Task

        map :id, from: :id
        map :title, from: :name

        collapse :state do
          hit_policy :first
          state :finished, when: expr(status == :done), set: [status: :done]
          state :finished, when: expr(status == :cancelled), set: [status: :cancelled]
          state :new, when: :otherwise, set: [status: :open]
        end

        hide :org_id, because: "The probe has no tenants."
        hide :estimate_minutes, because: "The probe does not show effort."
        hide :internal_notes, because: "Not part of this vocabulary."
        defer :legacy_ref
      end
      """

      message = assert_rejected_by(AshStrangler.Facade.Verifiers.VerifyCollapseClauses, body)

      assert message =~
               "collapse :state: state :finished is declared as a legacy-encoded clause, then a legacy-encoded clause: a write takes the first, so the legacy-encoded clause never takes effect"
    end
  end

  # --- harness -----------------------------------------------------------------

  defp define(body, domain) do
    name = "AshStrangler.Facade.VerifiersTest.Probe#{System.unique_integer([:positive])}"

    # The definition succeeds even for an invalid facade; the verifier
    # complaint is emitted by the parallel checker afterwards. Capturing keeps
    # that noise out of the test output.
    {result, _io} =
      with_io(:stderr, fn ->
        Code.eval_string("""
        defmodule #{name} do
          use Ash.Resource,
            domain: #{inspect(domain)},
            validate_domain_inclusion?: false,
            data_layer: Ash.DataLayer.Simple,
            extensions: [AshStrangler.Facade],
            authorizers: [Ash.Policy.Authorizer]

          attributes do
            attribute :id, :uuid, primary_key?: true, allow_nil?: false, public?: true
            attribute :title, :string, public?: true
            attribute :state, :atom, public?: true, constraints: [one_of: [:new, :finished, :cancelled]]
            attribute :number, :string, public?: true
            attribute :notes, :string, public?: true
          end

          #{body}
        end
        """)
      end)

    {{:module, module, _, _}, _binding} = result
    module.spark_dsl_config()
  end

  defp rejections(dsl) do
    for verifier <- AshStrangler.Facade.verifiers(),
        {:error, error} <- [verifier.verify(dsl)],
        do: {verifier, Exception.message(error)}
  end

  defp assert_rejected_by(verifier, body, domain \\ AshStrangler.Test.Facades) do
    dsl = define(body, domain)

    case verifier.verify(dsl) do
      {:error, error} ->
        Exception.message(error)

      other ->
        others = for {v, message} <- rejections(dsl), v != verifier, do: {v, message}

        flunk(
          "expected #{inspect(verifier)} to reject this facade, got #{inspect(other)}; " <>
            "others rejected with: #{inspect(others)}"
        )
    end
  end

  defp verify_compiles(body, domain \\ AshStrangler.Test.Facades) do
    dsl = define(body, domain)

    case rejections(dsl) do
      [] ->
        :ok

      rejections ->
        flunk("expected this facade to compile, but it was rejected: #{inspect(rejections)}")
    end
  end
end

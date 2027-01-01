# SPDX-FileCopyrightText: 2026 Luke Galea
#
# SPDX-License-Identifier: MIT

defmodule AshStrangler.Verifiers.VerifyCollapseReadsBack do
  @moduledoc """
  A legacy-encoded `collapse` state must read back as itself.

  Writing a state stores its `set:` in the legacy columns, a column it leaves out taking the
  `:otherwise` state's value as an insert does. Reading those columns takes the first `when:` guard
  that holds. If that is not the state written, a write of `:a` is read back as `:b`, and the
  mapping is not invertible whatever `Lens` classifies it as:

      state :a, when: expr(p), set: [p: false]      # writes p = false, which `:a`'s own guard rejects
      state :b, when: :otherwise, set: [p: false]

  This verifier runs each state's write through `AshStrangler.Eval` and reads the row it stores
  through the same lens, so it checks what the lens does and agrees with the proofs about it by
  construction. A state whose write does not read back is refused, naming the row and what it
  reads as. Make its `set:` satisfy its own guard and fail every guard above it.

  What it does not check, because the row a write stores or how it reads is not fixed by the
  declaration:

    * a `read_only?: true` collapse, which writes nothing;
    * a collapse with an `{:extension, _}` state, or a guard `AshStrangler.Eval` cannot run (a
      `fragment`, an `exists`, a relationship path). A guard calling a function it cannot run
      (`contains`) leaves out only the states whose evaluation reaches that guard;
    * a collapse whose guards read a column no state's `set:` writes: the read then depends on a
      row the write did not choose;
    * a held column on an update. A state that leaves a column out of `set:` holds the stored
      value, so the row an update stores depends on the row before it. The check uses the insert
      row, where the hold takes the `:otherwise` state's value. Listing every column in every
      `set:` removes the dependence;
    * `representation:` and `derived:` states, which store nothing to read back, and a facade's or
      a union branch's collapse, which have their own write path.
  """

  use Spark.Dsl.Verifier

  alias AshStrangler.{Eval, Lens}
  alias Spark.Dsl.Verifier

  @now ~U[2026-01-01 00:00:00Z]

  @impl true
  def verify(dsl) do
    dsl
    |> Lens.for_resource()
    |> Enum.filter(&(&1.combinator == :collapse))
    |> Enum.flat_map(&problems/1)
    |> case do
      [] ->
        :ok

      [message | _] ->
        {:error,
         Spark.Error.DslError.exception(
           module: Verifier.get_persisted(dsl, :module),
           path: [:strangler, :source, :collapse],
           message: message
         )}
    end
  end

  @doc false
  # The states of one collapse lens whose written row does not read back as the state, each as a
  # message prefixed with the attribute.
  def problems(%Lens{entry: entry} = lens) do
    if checkable?(lens) do
      entry.states
      |> Enum.filter(&plain?/1)
      |> Enum.uniq_by(&to_string(&1.value))
      |> Enum.flat_map(&state_problem(lens, &1))
    else
      []
    end
  end

  defp plain?(state), do: state.representation == nil and not state.derived and state.set != nil

  defp checkable?(%Lens{entry: entry} = lens) do
    columns = Lens.collapse_columns(entry)

    lens.writes != [] and Eval.unevaluable_apart_from_calls(lens) == [] and
      Enum.all?(lens.sources, fn {path, attribute} -> path == [] and attribute in columns end)
  end

  defp state_problem(lens, state) do
    {:ok, row} = Eval.put(lens, %{lens.attribute => state.value}, now: @now)
    read = Eval.forward(lens, Map.new(row), now: @now)

    if read === state.value do
      []
    else
      [
        "collapse #{inspect(lens.attribute)}: state #{inspect(state.value)} stores " <>
          "#{inspect(row)}, which reads back as #{inspect(read)} -- a write of " <>
          "#{inspect(state.value)} would be read as #{inspect(read)}. Make its `set:` satisfy its " <>
          "own `when:` guard and fail the guard of every state above it"
      ]
    end
  rescue
    Eval.Unsupported -> []
  end
end

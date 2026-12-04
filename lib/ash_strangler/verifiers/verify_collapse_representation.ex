# SPDX-FileCopyrightText: 2026 Luke Galea
#
# SPDX-License-Identifier: MIT

defmodule AshStrangler.Verifiers.VerifyCollapseRepresentation do
  @moduledoc """
  The `representation:` grammar on collapse states: every state declares
  exactly one answer to "what does a write to this state do?", and the
  declarations hold together.

    * an ordinary state (no `representation:`, not `derived:`) requires `when:`
      and `set:` — the original contract, unchanged.
    * `{:extension, _}` — no `when:`, no `set:` (there is no legacy encoding to
      guard on or write to), and the resource must actually declare an
      `extension` block, because that is where the implicit column lives.
    * `{:refuse, _}` — no `when:`, no `set:`.
    * `{:lossy, to:, loss:}` — no `when:`, and `to:` must name a state with a
      `set:` (the loss applies that state's write values; pointing it at
      another unrepresentable state would be one loss chasing another).
    * `derived: true` — `when:` required (a derived state IS its guard), and
      `set:` forbidden (nothing was stored, so there is nothing to write back).

  Across the clauses of one table:

    * a value is declared once, or as an `{:extension, _}` state followed by a
      legacy-encoded clause (a `when:` guard or `:otherwise`, with a `set:`).
      A write takes the first clause of a value, so a later one would never
      take effect; that pair reads the extension state for a row a write put
      there, and the legacy clause for the rest. Values compare as text, as
      the trigger compares them, so `:live` and `"live"` are one value.
    * every `{:extension, _}` state comes before every `when:` guard. The read
      tries the clauses in declared order, `:otherwise` last, and a state
      written to the extension table outranks anything the legacy columns
      could imply.

  A union's legacy branch is held to all of it
  (`AshStrangler.Verifiers.VerifyUnion`), and a facade's collapse to the rules
  across clauses (`AshStrangler.Facade.Verifiers.VerifyCollapseClauses`).

  The `derived:` guard may be time-nondeterministic —
  `expr(expiry_date < fragment("CURRENT_DATE"))` — because it renders in the
  view's SELECT, not in a generated column.
  """

  use Spark.Dsl.Verifier

  alias AshStrangler.Collapse
  alias Spark.Dsl.Verifier

  @impl true
  def verify(dsl) do
    case AshStrangler.Info.source(dsl) do
      nil ->
        :ok

      source ->
        module = Verifier.get_persisted(dsl, :module)
        declared_extension? = source.extensions != []

        source.mappings
        |> Enum.filter(&is_struct(&1, Collapse))
        |> Enum.flat_map(&collapse_errors(&1, declared_extension?))
        |> case do
          [] ->
            :ok

          [message | _] ->
            {:error,
             Spark.Error.DslError.exception(
               module: module,
               path: [:strangler, :source, :collapse],
               message: message
             )}
        end
    end
  end

  @doc false
  # One collapse's problems, each prefixed with its attribute: each state's answer, then the
  # table's clauses as a whole. A union's legacy branch runs the same checks
  # (`AshStrangler.Verifiers.VerifyUnion`); `holder` names what must declare the `extension` block
  # an extension state lives in.
  def collapse_errors(entry, declared_extension?, holder \\ "the source") do
    entry.states
    |> Enum.flat_map(&state_errors(entry, &1, declared_extension?, holder))
    |> Enum.map(&prefixed(entry, &1))
    |> Enum.concat(table_errors(entry))
  end

  @doc false
  # The problems of a collapse's clauses as a whole, each prefixed with its attribute: a value
  # declared twice, and an extension state declared below a `when:` guard. A facade's collapse is
  # held to these (`AshStrangler.Facade.Verifiers.VerifyCollapseClauses`).
  def table_errors(entry) do
    entry.states
    |> repeated_values()
    |> Enum.concat(extension_below_guard(entry.states))
    |> Enum.map(&prefixed(entry, &1))
  end

  @doc false
  # The state a `{:lossy, to: value}` write applies: the clause for `value` that has a `set:`,
  # else the first clause for it, which the verifier then refuses. A value may answer twice, as
  # an extension state and as a legacy-encoded one, so a union's write
  # (`AshStrangler.Union.Info.collapse_write/3`) resolves `to:` here too.
  def lossy_target(states, to) do
    Enum.find(states, &(&1.value == to and &1.set not in [nil, []])) ||
      Enum.find(states, &(&1.value == to))
  end

  defp prefixed(entry, message), do: "collapse #{inspect(entry.attribute)}: " <> message

  # A write takes the first clause of a value, so a later clause for it never takes effect. The
  # one repeat that does is an extension state followed by a legacy-encoded clause, which reads
  # the rows no write has put in the extension state. Values are compared as text, as the trigger
  # compares them, so `:live` and `"live"` are one value.
  defp repeated_values(states) do
    states
    |> Enum.group_by(&to_string(&1.value))
    |> Enum.flat_map(fn
      {_value, [_]} ->
        []

      {_value, [%{representation: {:extension, _}}, %{representation: nil, derived: false}]} ->
        []

      {_value, [first | later]} ->
        [
          "state #{inspect(first.value)} is declared as " <>
            Enum.map_join([first | later], ", then ", &clause_kind/1) <>
            ": a write takes the first, so the " <>
            Enum.map_join(later, " and the ", &clause_name/1) <>
            if(match?([_], later),
              do: " clause never takes effect",
              else: " clauses never take effect"
            ) <>
            ". A value is declared twice only as an extension state followed by a legacy-encoded clause"
        ]
    end)
  end

  defp clause_kind(%{representation: nil, derived: false}), do: "a legacy-encoded clause"
  defp clause_kind(state), do: clause_name(state)

  defp clause_name(%{derived: true}), do: "`derived:`"
  defp clause_name(%{representation: {:extension, _}}), do: "`{:extension, _}`"
  defp clause_name(%{representation: {:refuse, _}}), do: "`{:refuse, _}`"
  defp clause_name(%{representation: {:lossy, _, _}}), do: "`{:lossy, _}`"
  defp clause_name(_state), do: "legacy-encoded"

  # The read tries the clauses in declared order (`AshStrangler.Lens`, and a union branch's view),
  # so an extension state below a `when:` guard would be read after it: a row the guard holds for
  # would read the guard's state, whatever state a write put in the extension table.
  defp extension_below_guard(states) do
    {problems, _guard} =
      Enum.reduce(states, {[], nil}, fn
        %{representation: {:extension, _}} = state, {problems, %{} = guard} ->
          {[below_guard(state, guard) | problems], guard}

        %{representation: nil, when: condition} = state, {problems, nil}
        when condition not in [nil, :otherwise] ->
          {problems, state}

        _state, acc ->
          acc
      end)

    Enum.reverse(problems)
  end

  defp below_guard(state, guard) do
    "state #{inspect(state.value)} declares {:extension, _} below the `when:` guard of " <>
      "#{inspect(guard.value)} -- the read tries the clauses in declared order, so a row that " <>
      "guard holds for would read #{inspect(guard.value)} whatever the extension table holds; " <>
      "declare the extension states first"
  end

  defp state_errors(entry, state, declared_extension?, holder) do
    represented? = state.representation != nil
    set_declared? = state.set not in [nil, []]

    cond do
      state.derived and represented? ->
        [
          "state #{inspect(state.value)} declares both `derived: true` and `representation:` -- a derived state needs neither storage nor a declared loss"
        ]

      state.derived ->
        derived_errors(state, set_declared?)

      match?({:extension, _}, state.representation) ->
        missing_extension =
          if declared_extension?,
            do: [],
            else: [
              "state #{inspect(state.value)} declares {:extension, _} but #{holder} has no `extension` block -- there is no table for the implicit column to live in"
            ]

        represented_errors(state) ++ missing_extension

      match?({:refuse, _}, state.representation) ->
        represented_errors(state)

      match?({:lossy, _, _}, state.representation) ->
        represented_errors(state) ++ lossy_errors(entry, state)

      state.when == nil ->
        [
          "state #{inspect(state.value)} has no `when:` and no `representation:` -- every legacy-encoded state is guarded by a `when:` or `:otherwise`"
        ]

      not set_declared? ->
        [
          "state #{inspect(state.value)} has no `set:` -- the backward direction is total because every clause writes every column the table touches"
        ]

      true ->
        []
    end
  end

  defp derived_errors(state, set_declared?) do
    [
      if(state.when in [nil, :otherwise],
        do:
          "derived state #{inspect(state.value)} requires a `when:` -- a derived state IS its guard",
        else: nil
      ),
      if(set_declared?,
        do:
          "derived state #{inspect(state.value)} takes no `set:` -- nothing was stored, so there is nothing to write back",
        else: nil
      )
    ]
    |> Enum.reject(&is_nil/1)
  end

  defp represented_errors(state) do
    when_error =
      if is_nil(state.when) do
        nil
      else
        "state #{inspect(state.value)} declares a `representation:` and takes no `when:` -- there is no legacy encoding to guard on"
      end

    set_error =
      if state.set in [nil, []] do
        nil
      else
        "state #{inspect(state.value)} declares a `representation:` and takes no `set:` -- there is no legacy column to write"
      end

    Enum.reject([when_error, set_error], &is_nil/1)
  end

  defp lossy_errors(entry, state) do
    {:lossy, to, _loss} = state.representation

    case lossy_target(entry.states, to) do
      nil ->
        [
          "state #{inspect(state.value)} collapses to `to: #{inspect(to)}`, which names no state of this table"
        ]

      %{set: to_set} when to_set in [nil, []] ->
        [
          "state #{inspect(state.value)} collapses to `to: #{inspect(to)}`, which has no `set:` -- the loss applies that state's write values"
        ]

      _found ->
        []
    end
  end
end

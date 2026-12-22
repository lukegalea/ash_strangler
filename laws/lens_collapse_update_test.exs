# SPDX-FileCopyrightText: 2026 Luke Galea
#
# SPDX-License-Identifier: MIT

defmodule AshStrangler.Laws.LensCollapseUpdateTest do
  @moduledoc """
  What is proven: what a `collapse` stores when it is written as an UPDATE, that is with the stored
  row as `prior:` (`Facade.Write` passes it), for a list of plain states of any length. The states,
  the domain (`domain?/1`) and the lens are those of `LensCollapseRoundTripTest` (S11): each state
  is `{value, guard, set}` with guards over boolean-or-NULL columns built from `Ref(c)`,
  `is_nil(Ref(c))`, `Ref(c) == true`, `not`, `and`, `or`, and a `set:` of column => `true`, `false` or
  `nil`; the lens is `forward: Lens.collapse_forward/1`, `writes: Lens.collapse_writes/2`,
  `sources: []`. What is new is the column-name function handed to `collapse_writes/2`: it is the
  production one, a binary (`Atom.to_string/1`), because `strangler_hold` compares a prior row's
  column names, as strings, with it. The prior row is `%{attributes: %{}, columns: p}` for a map `p`
  of column atom => `true`, `false` or `nil` (`prior?/1`); a column `p` lacks is "absent".

  A state that does not list a column HOLDS it. The row an update to `v` stores (`upd/3`, written
  without `Eval` or `Lens`, over `Map.to_list(p)`) has, for each column of the table in the order the
  `set:`s first mention them: the `set:` value of the first non-`:otherwise` state whose value is
  `v` if it lists the column, else the prior's value of the column (`nil` when `p` lacks it); and
  for a `v` no such state declares (the `:otherwise` state's own value, or one no state declares),
  the `:otherwise` state's `set:` value, `nil` if it omits the column. So an `:otherwise` state
  never holds: its omitted column is written `nil`, as on an insert.

    * `collapse_update_row`: `Eval.put/3` of `%{s: v}` with that prior is `{:ok, upd(states, v, pl)}`.
    * `collapse_update_then_read`: `Eval.forward/3` of `Map.new(cols)` of that row is
      `read(states, upd(states, v, pl))`, the first guarded state whose guard is `true` under
      three-valued logic, else the `:otherwise` value. No condition: it says what an update reads
      back as, and that is not always `v`. `:a when p, set: [p: true, q: false]`,
      `:b when q, set: [q: true]`, `:c otherwise, set: [p: false, q: false]`, with `p = true`,
      `q = false` stored: an update `:a` to `:b` stores `p: true, q: true` and reads back as `:a`.
    * `collapse_update_idempotent`: putting `v` again over the row just stored (that row as the
      prior) stores that row.
    * `collapse_complete_update_is_insert`: when every `set:` lists every column (`complete?/1`),
      the update row is the insert row, `eff(states, v)`, whatever the prior.

  How it is proved. `postlude_lens_collapse_update/LensCollapseUpdate.lean` starts from the S11
  postlude (the `collapse_forward/1` chain, the `collapse_writes/2` columns, the spec functions) and
  adds the evaluation of a `strangler_hold` node against a prior row: `stored/2` over `Map.to_list`
  finds the first column whose name, as a string, is the held column's.

  Not proven, and therefore not claimed:

    * `touch()` and `strangler_touch` (needs a clock), `representation:` and `derived:` states,
      guards over non-boolean columns, comparisons other than `== true`, `fragment`, and columns
      holding structs, dates or text; prior rows keyed by binaries (`eval_test.exs` measures one).
    * `Facade.Write.prior/3` (which row it passes) and the SQL trigger's rendering of a hold.
    * that an update reads back as `v`: `VerifyCollapseReadsBack` checks the insert row only, and a
      table like the one above passes it (`collapse_update_then_read` is its description).
  """

  use ExUnit.Case, async: false
  use Lynx.Case

  @tag timeout: :infinity

  alias AshStrangler.{Collapse, Eval, Lens}
  alias Ash.Query.{BooleanExpression, Call, Not, Ref}

  laws "collapse update path, any plain states",
    options: [maxHeartbeats: 8_000_000, maxRecDepth: 200_000] do
    cutoff_impls(Enumerable, except: [List])
    cutoff(&Elixir.Kernel.inspect/1)
    cutoff(&Elixir.Kernel.inspect/2)
    cutoff(&Elixir.Kernel.struct!/2)
    cutoff(Elixir.String.Chars)
    cutoff(Elixir.Inspect)
    cutoff(Elixir.ArgumentError)
    cutoff(Elixir.Range)
    cutoff(Elixir.IO)
    cutoff(Elixir.System)
    cutoff(Elixir.DateTime)
    cutoff(Elixir.NaiveDateTime)
    cutoff(Elixir.Date)
    cutoff(Elixir.Decimal)
    cutoff(Elixir.Ash.Type)
    cutoff(Elixir.Ash.CiString)
    cutoff(AshStrangler.KeyKinds)
    cutoff(Elixir.Calendar)
    cutoff(Elixir.Float)
    cutoff(Elixir.Integer)
    cutoff(&Elixir.Enum.at/2)
    cutoff(&Elixir.Enum.at/3)
    cutoff(&Elixir.Enum.slice/2)
    cutoff(&Elixir.Enum.slice/3)
    cutoff(&Elixir.Enum.take_every/2)
    cutoff(Elixir.Regex)
    cutoff(Elixir.String)
    cutoff(Elixir.Kernel.Utils)
    cutoff(&:erlang.nif_error/1)
    cutoff(AshStrangler.Eval.Unsupported)
    cutoff(Elixir.Enum.EmptyError)
    cutoff(Elixir.Enum.OutOfBoundsError)
    cutoff(Elixir.KeyError)
    cutoff(Elixir.ArithmeticError)
    cutoff(Elixir.FunctionClauseError)
    cutoff(Elixir.MatchError)
    cutoff(Elixir.CaseClauseError)
    cutoff(Elixir.UndefinedFunctionError)
    cutoff(Elixir.RuntimeError)
    cutoff(Elixir.BadMapError)
    cutoff(Elixir.Protocol.UndefinedError)
    cutoff(Elixir.WithClauseError)
    cutoff(Elixir.BadFunctionError)
    cutoff(Elixir.BadArityError)
    cutoff(Elixir.Kernel.TypespecError)
    cutoff(Elixir.ErlangError)
    cutoff(AshStrangler.Info)
    cutoff(AshStrangler.Sql.Printer)
    cutoff(Elixir.Ash.Resource.Info)
    cutoff(Elixir.Spark)

    postlude(["postlude_scalar", "postlude_chain_core", "postlude_lens_collapse_update"])

    law(collapse_update_row(states, v, p),
      requires: domain?(states) and val?(v) and prior?(p),
      ensures:
        Eval.put(lens(states), %{s: v}, now: 0, prior: prior(p)) ===
          {:ok, upd(states, v, Map.to_list(p))},
      proof: ~LEAN"""
      exact Elixir.AshStrangler.LensCollapseUpdate.collapse_update_row_law states v p canonical_states canonical_v canonical_p requires
      """
    )

    law(collapse_update_then_read(states, v, p),
      requires: domain?(states) and val?(v) and prior?(p),
      ensures:
        case Eval.put(lens(states), %{s: v}, now: 0, prior: prior(p)) do
          {:ok, cols} ->
            Eval.forward(lens(states), Map.new(cols), now: 0) ===
              read(states, upd(states, v, Map.to_list(p)))

          _ ->
            false
        end,
      proof: ~LEAN"""
      exact Elixir.AshStrangler.LensCollapseUpdate.collapse_update_then_read_law states v p canonical_states canonical_v canonical_p requires
      """
    )

    law(collapse_update_idempotent(states, v, p),
      requires: domain?(states) and val?(v) and prior?(p),
      ensures:
        case Eval.put(lens(states), %{s: v}, now: 0, prior: prior(p)) do
          {:ok, cols} ->
            Eval.put(lens(states), %{s: v}, now: 0, prior: prior(Map.new(cols))) === {:ok, cols}

          _ ->
            false
        end,
      proof: ~LEAN"""
      exact Elixir.AshStrangler.LensCollapseUpdate.collapse_update_idempotent_law states v p canonical_states canonical_v canonical_p requires
      """
    )

    law(collapse_complete_update_is_insert(states, v, p),
      requires: domain?(states) and complete?(states) and val?(v) and prior?(p),
      ensures: Eval.put(lens(states), %{s: v}, now: 0, prior: prior(p)) === {:ok, eff(states, v)},
      proof: ~LEAN"""
      exact Elixir.AshStrangler.LensCollapseUpdate.collapse_complete_update_is_insert_law states v p canonical_states canonical_v canonical_p requires
      """
    )
  end

  # --- the table: `{value, guard, set}` in declared order -------------------------

  # A guard is `:otherwise` or `[:ref, c]`, `[:not, g]`, `[:and, g, h]`, `[:or, g, h]`,
  # `[:is_nil, c]` or `[:eq_true, c]`; `bg/1` builds the Ash expression it stands for.
  defp col?(c), do: is_atom(c) and c != nil and c != true and c != false
  defp lit?(x), do: x == true or x == false or x == nil
  defp val?(v), do: col?(v)

  defp guard?([:ref, c]), do: col?(c)
  defp guard?([:is_nil, c]), do: col?(c)
  defp guard?([:eq_true, c]), do: col?(c)
  defp guard?([:not, g]), do: guard?(g)
  defp guard?([:and, g, h]), do: guard?(g) and guard?(h)
  defp guard?([:or, g, h]), do: guard?(g) and guard?(h)
  defp guard?(_), do: false

  defp set?([]), do: true
  defp set?([{c, x} | rest]), do: col?(c) and lit?(x) and set?(rest)
  defp set?(_), do: false

  defp states?([]), do: true

  defp states?([{v, g, s} | rest]),
    do: val?(v) and (g == :otherwise or guard?(g)) and set?(s) and states?(rest)

  defp states?(_), do: false

  defp otherwise_count([]), do: 0
  defp otherwise_count([{_v, :otherwise, _s} | rest]), do: 1 + otherwise_count(rest)
  defp otherwise_count([_state | rest]), do: otherwise_count(rest)

  defp member?(_x, []), do: false
  defp member?(x, [y | rest]), do: x == y or member?(x, rest)

  defp skeys([]), do: []
  defp skeys([{c, _x} | rest]), do: [c | skeys(rest)]

  defp all_keys([]), do: []
  defp all_keys([{_v, _g, s} | rest]), do: skeys(s) ++ all_keys(rest)

  defp first_seen([], _seen), do: []

  defp first_seen([c | rest], seen),
    do: if(member?(c, seen), do: first_seen(rest, seen), else: [c | first_seen(rest, [c | seen])])

  defp cols(states), do: first_seen(all_keys(states), [])

  defp gcover?([:ref, c], cols), do: member?(c, cols)
  defp gcover?([:is_nil, c], cols), do: member?(c, cols)
  defp gcover?([:eq_true, c], cols), do: member?(c, cols)
  defp gcover?([:not, g], cols), do: gcover?(g, cols)
  defp gcover?([:and, g, h], cols), do: gcover?(g, cols) and gcover?(h, cols)
  defp gcover?([:or, g, h], cols), do: gcover?(g, cols) and gcover?(h, cols)

  defp subset?([], _cols), do: true
  defp subset?([c | rest], cols), do: member?(c, cols) and subset?(rest, cols)

  defp covered?([], _cols), do: true
  defp covered?([{_v, :otherwise, _s} | rest], cols), do: covered?(rest, cols)
  defp covered?([{_v, g, _s} | rest], cols), do: gcover?(g, cols) and covered?(rest, cols)

  defp domain?(states) do
    states?(states) and otherwise_count(states) == 1 and cols(states) != [] and
      covered?(states, cols(states))
  end

  # --- what a write stores, and what a row reads as, written without `Eval` or `Lens` ---

  defp get([], _c), do: nil
  defp get([{k, x} | rest], c), do: if(k == c, do: x, else: get(rest, c))

  defp has?([], _c), do: false
  defp has?([{k, _x} | rest], c), do: k == c or has?(rest, c)

  defp fbcell([], _c), do: nil
  defp fbcell([{_v, :otherwise, s} | _rest], c), do: get(s, c)
  defp fbcell([_state | rest], c), do: fbcell(rest, c)

  defp pick_cell([], _v, _c, fb), do: fb
  defp pick_cell([{_v1, :otherwise, _s} | rest], v, c, fb), do: pick_cell(rest, v, c, fb)

  defp pick_cell([{v1, _g, s} | rest], v, c, fb) do
    if v1 == v do
      if has?(s, c), do: get(s, c), else: fb
    else
      pick_cell(rest, v, c, fb)
    end
  end

  defp cell(states, v, c), do: pick_cell(states, v, c, fbcell(states, c))

  defp eff_row([], _states, _v), do: []
  defp eff_row([c | rest], states, v), do: [{c, cell(states, v, c)} | eff_row(rest, states, v)]

  defp eff(states, v), do: eff_row(cols(states), states, v)

  defp not3(nil), do: nil
  defp not3(x), do: not x

  defp and3(false, _y), do: false
  defp and3(_x, false), do: false
  defp and3(true, true), do: true
  defp and3(_x, _y), do: nil

  defp or3(true, _y), do: true
  defp or3(_x, true), do: true
  defp or3(false, false), do: false
  defp or3(_x, _y), do: nil

  defp tv([:ref, c], row), do: get(row, c)
  defp tv([:is_nil, c], row), do: get(row, c) == nil
  defp tv([:eq_true, c], row), do: if(get(row, c) == nil, do: nil, else: get(row, c) == true)
  defp tv([:not, g], row), do: not3(tv(g, row))
  defp tv([:and, g, h], row), do: and3(tv(g, row), tv(h, row))
  defp tv([:or, g, h], row), do: or3(tv(g, row), tv(h, row))

  defp otherwise_value([{v, :otherwise, _s} | _rest]), do: v
  defp otherwise_value([_state | rest]), do: otherwise_value(rest)

  defp read_arms([], _row, fb), do: fb
  defp read_arms([{_v, :otherwise, _s} | rest], row, fb), do: read_arms(rest, row, fb)

  defp read_arms([{v, g, _s} | rest], row, fb),
    do: if(tv(g, row) == true, do: v, else: read_arms(rest, row, fb))

  defp read(states, row), do: read_arms(states, row, otherwise_value(states))

  defp complete?(states), do: complete?(states, cols(states))
  defp complete?([], _cols), do: true

  defp complete?([{_v, _g, s} | rest], cols),
    do: subset?(cols, skeys(s)) and complete?(rest, cols)

  # --- the update path: a column a state does not list is held ----------------------------

  # `p` is a map of column atom => `true`, `false` or `nil`.
  defp prior?(p), do: is_map(p) and set?(Map.to_list(p))

  defp prior(p), do: %{attributes: %{}, columns: p}

  defp ufb([], _c), do: nil
  defp ufb([{_v, :otherwise, s} | _rest], c), do: get(s, c)
  defp ufb([_state | rest], c), do: ufb(rest, c)

  defp upick([], _v, _c, _pl, fb), do: fb
  defp upick([{_v1, :otherwise, _s} | rest], v, c, pl, fb), do: upick(rest, v, c, pl, fb)

  defp upick([{v1, _g, s} | rest], v, c, pl, fb) do
    if v1 == v do
      if has?(s, c), do: get(s, c), else: get(pl, c)
    else
      upick(rest, v, c, pl, fb)
    end
  end

  defp ucell(states, v, c, pl), do: upick(states, v, c, pl, ufb(states, c))

  defp upd_row([], _states, _v, _pl), do: []

  defp upd_row([c | rest], states, v, pl),
    do: [{c, ucell(states, v, c, pl)} | upd_row(rest, states, v, pl)]

  defp upd(states, v, pl), do: upd_row(cols(states), states, v, pl)

  # --- the lens the laws run, built from the two public pieces of `collapse_lens/2` -----

  defp lens(states) do
    entry = %Collapse{attribute: :s, states: build(states)}

    %AshStrangler.Lens{
      forward: Lens.collapse_forward(entry),
      writes: Lens.collapse_writes(entry, fn c -> Atom.to_string(c) end),
      sources: []
    }
  end

  defp build([]), do: []

  defp build([{v, g, s} | rest]),
    do: [%Collapse.State{value: v, when: bg(g), set: s} | build(rest)]

  defp bg(:otherwise), do: :otherwise
  defp bg([:ref, c]), do: %Ref{attribute: c, relationship_path: []}
  defp bg([:not, g]), do: %Not{expression: bg(g)}
  defp bg([:and, g, h]), do: %BooleanExpression{op: :and, left: bg(g), right: bg(h)}
  defp bg([:or, g, h]), do: %BooleanExpression{op: :or, left: bg(g), right: bg(h)}

  defp bg([:is_nil, c]),
    do: %Call{name: :is_nil, args: [%Ref{attribute: c, relationship_path: []}], operator?: false}

  defp bg([:eq_true, c]),
    do: %Call{name: :==, args: [%Ref{attribute: c, relationship_path: []}, true], operator?: true}
end

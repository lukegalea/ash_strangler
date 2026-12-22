# SPDX-FileCopyrightText: 2026 Luke Galea
#
# SPDX-License-Identifier: MIT

defmodule AshStrangler.Laws.LensCollapseRoundTripTest do
  @moduledoc """
  What is proven: what a `collapse` stores when it is written and what a row reads as, for a list
  of plain states of any length. Each state is `{value, guard, set}`: a value (an atom other than
  `nil`, `true`, `false`), a guard (`:otherwise` or an expression over boolean-or-NULL columns built
  from `Ref(c)`, `is_nil(Ref(c))`, `Ref(c) == true`, `not`, `and`, `or`), and a `set:` keyword list
  of column => `true`, `false` or `nil`. The domain (`domain?/1`) is: the states are of that shape,
  exactly one is `:otherwise`, at least one column is set, and every column a guard reads is one
  some `set:` writes. `build/1` makes the `Collapse.State` structs.

  The lens the laws run is built from the two public pieces of `Lens.collapse_lens/2`:
  `forward: Lens.collapse_forward/1` and `writes: Lens.collapse_writes/2` (given the identity as
  the column-name function), with `sources: []`. The spec functions (`eff/2`, `read/2`, `tv/2`,
  `faithful?/1`, ...) are written independently of `Eval` and `Lens`.

    * `collapse_put_row`: `Eval.put/3` of `%{s: v}` is `{:ok, eff(states, v)}`, the row where each
      column, in the order the `set:`s first mention them, takes `set[c]` of the first state whose
      value is `v` if it lists `c`, else the `:otherwise` state's `set[c]` (`nil` if it omits `c`);
      a value no state declares takes the `:otherwise` row. This is the insert path (no `prior:`).
    * `collapse_write_then_read`: `Eval.forward/3` of `Map.new(cols)` of that row is
      `read(states, eff(states, v))`: the value of the first guarded state whose guard is `true`
      under three-valued logic (`Not` keeps NULL, `and`/`or` are Kleene), else the `:otherwise`
      value. No condition: it says what a write reads back as, whether or not that is `v`.
    * `collapse_all_read_back`: every state reads back as its own value (checked with `put` and
      `forward`) exactly when `faithful?/1` holds (`read(states, eff(states, value)) === value`
      for every state). One `===`, so neither direction is vacuous.
    * `collapse_put_get`: if `faithful?/1` holds, then for every declared `v`, `forward` of the row
      `put` stores for `v` is `v`.
    * `collapse_get_put`: if `faithful?/1` holds, then for every row over exactly the table's
      columns (each `true`, `false` or `nil`), `forward(row)` is a declared value `w`, and `w`
      written and read back is `w`.
    * `collapse_put_put`: when every `set:` lists every column (`complete?/1`), `put` with a
      `prior:` row is `===` to `put` without one: no column is held, so the stored row is not
      read.

  How it is proved. `postlude_lens_collapse_round_trip/LensCollapseRoundTrip.lean` proves, by
  induction on the state list, what each translated function returns: `collapse_forward/1`'s chain
  (with the guard evaluated by `Eval` equal to `tv/2`, a size induction on the guard), the
  `collapse_writes/2` columns (`strangler_case` over the declared values, one arm per guarded
  state, held columns as `strangler_hold` nodes, evaluated with no prior row), and the spec
  functions, then composes them with the evaluation lemmas of `ChainCore.lean` and `Scalar.lean`.

  Not proven, and therefore not claimed:

    * the update path: `put` with a `prior:` row where a column is held (`strangler_hold` reads the
      stored row) is proved in `LensCollapseUpdateTest`. `touch()` (needs a clock),
      `representation:` and `derived:` states, guards over non-boolean columns, comparisons other
      than `== true`, `fragment`, and columns holding structs, dates or text are not.
    * `collapse_lens/2` as a whole: that it stores `collapse_forward/1` as `forward:`, its `sources`
      (the field-forbidden check runs over them) and `invertible`. `invertible: :yes` is not
      what `collapse_all_read_back` says: the library marks every plain collapse invertible, and a
      table that is not `faithful?/1` (for example `:a when p, set: [p: false]` with
      `:b otherwise, set: [p: false]`) reads `:a` back as `:b`. `VerifyCollapseReadsBack` refuses
      such a table at compile time by running `Eval`; that is a check, not a proved claim.
    * that the DSL accepts these state lists, and that the SQL the printer renders from them
      equals what `Eval` computes (`eval_test.exs`).
  """

  use ExUnit.Case, async: false
  use Lynx.Case

  @tag timeout: :infinity

  alias AshStrangler.{Collapse, Eval, Lens}
  alias Ash.Query.{BooleanExpression, Call, Not, Ref}

  laws "collapse round trip, any plain states",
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

    postlude(["postlude_scalar", "postlude_chain_core", "postlude_lens_collapse_round_trip"])

    law(collapse_put_row(states, v),
      requires: domain?(states) and val?(v),
      ensures: Eval.put(lens(states), %{s: v}, now: 0) === {:ok, eff(states, v)},
      proof: ~LEAN"""
      exact Elixir.AshStrangler.LensCollapseRoundTrip.collapse_put_row_law states v canonical_states canonical_v requires
      """
    )

    law(collapse_write_then_read(states, v),
      requires: domain?(states) and val?(v),
      ensures:
        case Eval.put(lens(states), %{s: v}, now: 0) do
          {:ok, cols} ->
            Eval.forward(lens(states), Map.new(cols), now: 0) === read(states, eff(states, v))

          _ ->
            false
        end,
      proof: ~LEAN"""
      exact Elixir.AshStrangler.LensCollapseRoundTrip.collapse_write_then_read_law states v canonical_states canonical_v requires
      """
    )

    law(collapse_all_read_back(states),
      requires: domain?(states),
      ensures: all_back(lens(states), states) === faithful?(states),
      proof: ~LEAN"""
      exact Elixir.AshStrangler.LensCollapseRoundTrip.collapse_all_read_back_law states canonical_states requires
      """
    )

    law(collapse_put_get(states, v),
      requires: domain?(states) and faithful?(states) and declared?(v, states),
      ensures:
        case Eval.put(lens(states), %{s: v}, now: 0) do
          {:ok, cols} -> Eval.forward(lens(states), Map.new(cols), now: 0) === v
          _ -> false
        end,
      proof: ~LEAN"""
      exact Elixir.AshStrangler.LensCollapseRoundTrip.collapse_put_get_law states v canonical_states canonical_v requires
      """
    )

    law(collapse_get_put(states, row),
      requires: domain?(states) and faithful?(states) and row?(states, row),
      ensures:
        written_back?(lens(states), states, Eval.forward(lens(states), Map.new(row), now: 0)),
      proof: ~LEAN"""
      exact Elixir.AshStrangler.LensCollapseRoundTrip.collapse_get_put_law states row canonical_states canonical_row requires
      """
    )

    law(collapse_put_put(states, v, prior),
      requires: domain?(states) and complete?(states) and val?(v),
      ensures:
        Eval.put(lens(states), %{s: v}, now: 0, prior: prior) ===
          Eval.put(lens(states), %{s: v}, now: 0),
      proof: ~LEAN"""
      exact Elixir.AshStrangler.LensCollapseRoundTrip.collapse_put_put_law states v prior canonical_states canonical_v canonical_prior requires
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

  defp declared?(_v, []), do: false
  defp declared?(v, [{v1, _g, _s} | rest]), do: v == v1 or declared?(v, rest)

  defp faithful?(states), do: faithful?(states, states)
  defp faithful?([], _all), do: true

  defp faithful?([{v, _g, _s} | rest], all),
    do: read(all, eff(all, v)) === v and faithful?(rest, all)

  defp complete?(states), do: complete?(states, cols(states))
  defp complete?([], _cols), do: true

  defp complete?([{_v, _g, s} | rest], cols),
    do: subset?(cols, skeys(s)) and complete?(rest, cols)

  defp row?(states, row), do: skeys(row) === cols(states) and set?(row)

  # --- the lens the laws run, built from the two public pieces of `collapse_lens/2` -----

  defp lens(states) do
    entry = %Collapse{attribute: :s, states: build(states)}

    %AshStrangler.Lens{
      forward: Lens.collapse_forward(entry),
      writes: Lens.collapse_writes(entry, fn c -> c end),
      sources: []
    }
  end

  defp all_back(lens, states) do
    case states do
      [] ->
        true

      [{v, _g, _s} | rest] ->
        case Eval.put(lens, %{s: v}, now: 0) do
          {:ok, cols} -> Eval.forward(lens, Map.new(cols), now: 0) === v and all_back(lens, rest)
          _ -> false
        end
    end
  end

  defp written_back?(lens, states, w) do
    declared?(w, states) and
      case Eval.put(lens, %{s: w}, now: 0) do
        {:ok, cols} -> Eval.forward(lens, Map.new(cols), now: 0) === w
        _ -> false
      end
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

# SPDX-FileCopyrightText: 2026 Luke Galea
#
# SPDX-License-Identifier: MIT

defmodule AshStrangler.Laws.EstateWritersTest do
  @moduledoc """
  What is proven: how the estate's one-writer check groups the writes it is given, and which
  columns an `insert_through` writes. `AshStrangler.Estate.Report.writers_by_column/1` takes the
  `{relation, column, resource}` triples every strangled resource and union contributes and
  returns, for each `{relation, column}`, the resources that write it; `contested?/1` is the
  test `writer_problems/1` applies to each column's list (two or more writers). Both are
  public for these laws and for nothing else; `Union.Info.insert_set_columns/1` returns the
  columns an `insert_through` sets, and `Report.branch_writes/1` counts them as writes.

    * `writers_of_column`: for any list of triples and any key `k`, the list
      `writers_by_column(ts)[k]` (`[]` when the key is absent) is the writers of the triples
      whose `{relation, column}` is exactly `k`, in the order they first appear, each once.
      The oracle is `first_seen(writers_for(ts, k), [])`: collect the writers of `k` in input
      order, then walk them once keeping one that is not yet seen. "Is exactly `k`" and "is seen"
      are `===`, which is also how the map's keys and `in` compare, so the law needs no assumption
      about what a relation, column or resource is: they are any terms (in the estate: two
      binaries and an atom).
    * `contested_iff_two_writers`: `contested?/1` of that list is `true` exactly when the triples
      for `k` name two different writers, that is when some writer after the first differs from
      the first (`two_distinct/1`). A column with one writer, however many triples it appears in,
      is never contested.
    * `insert_set_columns_are_the_set_keys`: for any keyword list `kw`, a branch whose rules are
      a `refuse_delete` and an `insert_through` with `set: kw` has `Info.insert_set_columns/1`
      equal to the keys of `kw`, in order.
    * `no_insert_through_sets_no_columns`: a branch whose only rule is a `refuse_delete` (so with no
      `insert_through`) has none. Other rule lists with no `insert_through` are not quantified.

  How it is proved. `postlude_estate_writers/EstateWriters.lean` proves, by induction on the
  list of triples, that after the reduce over a prefix the map's lookup at every key is the
  prefix's first-seen writers (an `Inv` over `Term.mapLookup`, using Lynx's map lemmas for
  `Map.update/4`: a present key is replaced in place, an absent one is put), that `add_writer/2`
  appends exactly when no listed writer is exactly equal, and that appending one writer at a time
  computes the same list as the oracle's walk (`foldl_addW`). `===` is `Term.compareExact` with
  its reflexivity, symmetry and transitivity; no value is inspected. The `insert_through` laws
  evaluate `Enum.find/2` over the rules and `Keyword.keys/1` over `kw`.

  Not proven, and therefore not claimed:

    * that the triples are the right ones: `Lens.for_resource/1`, `Twin.column!/2`,
      `branch_writes/1`'s list of mapped attributes and collapse writes, the `read_only?` filter
      and `phase: :dual_write` selection in `union_claims/2`. They are Ash and Spark structures,
      and `estate_test.exs` and `union_estate_test.exs` measure them against fixtures.
    * that `branch_writes/1` adds `insert_set_columns/1` (it is a `++` in a private function over
      those structures; the same tests cover it).
    * `writer_problems/1`'s message and the order of the problems it reports, and the rest of the
      report (claims, dispositions, references).
    * that the keys of an `insert_through`'s `set:` are twin attributes (by inspection of
      `Union.SQL`), and that a collapse-written column that is also set is counted once
      (`union_claims/2` takes each column once, `uniq: true`).

  The group needs six cutoffs, each a path these inputs never take: protocol implementations other
  than `List` (the triples and rules are lists), and the error paths of `Keyword.keys/1`
  (`requires` makes every element a `{atom, value}` pair).
  """

  use ExUnit.Case, async: false
  use Lynx.Case

  @tag timeout: :infinity

  alias AshStrangler.Estate.Report
  alias AshStrangler.Union.{Info, InsertThrough, Legacy, RefuseDelete}

  laws "estate writers",
    options: [maxHeartbeats: 8_000_000, maxRecDepth: 200_000] do
    cutoff_impls(Enumerable, except: [List])
    cutoff(&Elixir.Kernel.inspect/1)
    cutoff(&Elixir.Kernel.inspect/2)
    cutoff(Elixir.String.Chars)
    cutoff(Elixir.Inspect)
    cutoff(Elixir.ArgumentError)

    postlude(["postlude_estate_writers"])

    law(writers_of_column(ts, k),
      requires: triples?(ts),
      ensures:
        Map.get(Report.writers_by_column(ts), k, []) === first_seen(writers_for(ts, k), []),
      proof: ~LEAN"""
      exact Elixir.AshStrangler.EstateWriters.law1 ts k requires
      """
    )

    law(contested_iff_two_writers(ts, k),
      requires: triples?(ts),
      ensures:
        Report.contested?(Map.get(Report.writers_by_column(ts), k, [])) ===
          two_distinct(writers_for(ts, k)),
      proof: ~LEAN"""
      exact Elixir.AshStrangler.EstateWriters.law2 ts k requires
      """
    )

    law(insert_set_columns_are_the_set_keys(kw),
      requires: keyword?(kw),
      ensures:
        Info.insert_set_columns(%Legacy{
          write_rules: [
            %RefuseDelete{because: "refused"},
            %InsertThrough{because: "lands", set: kw}
          ]
        }) === keys_of(kw),
      proof: ~LEAN"""
      exact Elixir.AshStrangler.EstateWriters.law3 kw requires
      """
    )

    law(no_insert_through_sets_no_columns(because),
      requires: is_binary(because),
      ensures:
        Info.insert_set_columns(%Legacy{write_rules: [%RefuseDelete{because: because}]}) === [],
      proof: ~LEAN"""
      exact Elixir.AshStrangler.EstateWriters.law4 because requires
      """
    )
  end

  defp keyword?([]), do: true
  defp keyword?([{key, _value} | rest]), do: is_atom(key) and keyword?(rest)
  defp keyword?(_), do: false

  defp keys_of([]), do: []
  defp keys_of([{key, _value} | rest]), do: [key | keys_of(rest)]

  defp triples?([]), do: true
  defp triples?([{_r, _c, _w} | rest]), do: triples?(rest)
  defp triples?(_), do: false

  defp writers_for([], _k), do: []

  defp writers_for([{r, c, w} | rest], k),
    do: if({r, c} === k, do: [w | writers_for(rest, k)], else: writers_for(rest, k))

  defp first_seen([], _seen), do: []

  defp first_seen([x | rest], seen),
    do: if(seen?(seen, x), do: first_seen(rest, seen), else: [x | first_seen(rest, [x | seen])])

  defp seen?([], _x), do: false
  defp seen?([y | ys], x), do: y === x or seen?(ys, x)

  defp two_distinct([]), do: false
  defp two_distinct([x | rest]), do: differs?(rest, x)

  defp differs?([], _x), do: false
  defp differs?([y | ys], x), do: y !== x or differs?(ys, x)
end

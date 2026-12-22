# SPDX-FileCopyrightText: 2026 Luke Galea
#
# SPDX-License-Identifier: MIT

defmodule AshStrangler.Laws.TranslateFilterWalkTest do
  @moduledoc """
  What is proved: `Translate.filter/3` never drops a filter it cannot translate. A façade filter
  is rewritten into one over the source, and the source evaluates it, so a node the walk cannot
  translate (a reference through a relationship, an `exists/2`, a `parent/1`, a struct the walk
  does not know) must be refused where it stands, and every façade reference that is accepted
  must have been replaced. The laws are about `Translate.filter_with/4`, the walk `filter/3`
  runs with the two calls into Ash it cannot do itself (hydrating a forward expression, and the
  backward rewrite of a comparison) passed in. Here the lenses are `a` and `b` (renames of
  `col_a` and `col_b`), `d` (no forward expression), `e` (an unmapped lens, whose forward
  expression is `nil`), and no lens for any other name; the hydration wraps what it is given as
  `{:hydrated, expression, :source}` and fails for the column `col_b`.

  A filter is any tree of façade references (`[:ref, a]`), references through a relationship
  (`[:rel, a]`), literals (`[:lit, v]`, atoms, integers, binaries), a plain value struct
  (`[:date]`, a `Date`), a struct the walk does not know (`[:unknown]`, a `URI`), `[:exists, e]`,
  `[:parent, e]`, `[:bool, op, l, r]`, `[:not, e]`, an operator `[:op, m, l, r]` (`m` one of
  `:eq`, `:neq`, `:in`, `:gt`), `[:call, name, [args]]`, a function struct `[:fun, [args]]` whose
  arguments are trees or `[:kv, key, e]` pairs, `[:custom, e, s]` and `[:list, [e]]`, built into
  the Ash structs by `build/1` in this module.

  Notation. `sub(t)` is the walk, written as the first problem met, nodes before their children
  and left to right: a relationship reference is refused as `"a reference through a relationship"`,
  an `exists` as `"Ash.Query.Exists"`, a `parent` as `"Ash.Query.Parent"`, an unknown struct as
  `"a filter node it does not walk"`, each with the node as written; a façade reference to a name
  with no forward lens as `"it has no forward lens"` with the name; `col_b` as `"no such column"`;
  and every other node as itself with its children walked and each façade reference replaced by
  the hydrated forward expression (`[:hydrated, e]`). `top(t)` is the same walk with the backward rewrite offered
  where the code offers it: a comparison (`:eq`, `:neq`, `:in`) of a façade reference with a
  literal (a literal, a plain value struct, or a list of them), reached from the root through
  `and` and `or`, is replaced by the rewrite's answer, here the atom `:asked`.

    * `filter_walk_substitutes`: with a rewrite that declines, `filter_with(build(t))` is
      `build(sub(t))`, or the refusal as `{:error, {:untranslatable, {why, build(node)}}}`.
    * `filter_walk_rewrites_where_selected`: with a rewrite that accepts, `filter_with(build(t))`
      is `build(top(t))` or the refusal. So the rewrite is asked about a comparison only through
      `and` and `or`, never under `not`, in a call's or a function's arguments, or in an operand,
      and only when its right side is a literal.
    * `filter_walk_never_drops`: when some node of `t` is a relationship reference, an `exists`, a
      `parent` or an unknown struct, at any depth, both walks are refused with a reason and a node.
    * `filter_walk_leaves_no_facade_reference`: whatever either walk accepts holds no `Ref` outside
      a hydrated expression.
    * `filter_walk_keeps_the_skeleton`: what the declining walk accepts has the same tree as `t`
      with each façade reference replaced by a hydrated one, and nothing else changed.

  Not proved, and not claimed:

    * `Ash.Filter.hydrate_refs/2` against the source (the hydration here is a stand-in, a
      three-element tuple so it cannot be mistaken for a function's `{key, value}` argument), and
      `rewrite_comparison/4` with `Backward.plan/3`: what the rewrite returns (S5 and S5b prove
      its exactness) and that its source reference is one the source has. The laws hold for any
      rewrite, because the walk asks it only about a comparison whose right side `literal?/1`
      accepts, and a literal holds nothing that could be refused.
    * Filters that hold a `MapSet`, a tuple or a plain map: the walk descends them, and
      `test/ash_strangler/translate_filter_walk_test.exs` compares it with the `Ash.Filter.map/2`
      walk it replaced on generated filters (MapSets included), but the laws range over the nodes
      above. The plain value structs are one membership test; the laws use `Date`.
    * A lens whose forward expression is anything but a reference or `nil`
      (`translate_refusal_test.exs` proves `ash_expression/1`), and more than the four lenses
      above.
    * `Translate.sort/2` (`translate_refusal_test.exs`).

  How it is proved. `postlude_translate_filter_walk/TranslateFilterWalk.lean` states the trees as
  an inductive predicate (`Tr`, with `TrL` and `TrA` for the lists and the arguments) and derives
  it once from `tree?/1`. One induction over it relates the code's `substitute/3`, a partial
  fixpoint over the Ash structs (so a proof is about the calls that return), to the spec's
  `sub/1`: for every tree the code answers with the spec's answer, built. A second relates
  `translate/4` to `top/1`, case by case on where a comparison stands, and shows that
  `literal?/1` is the spec's. The first two laws are those two inductions. `never_drops` is an
  induction on the spec (a bad node makes its answer a refusal with a binary reason), and the last
  two are inductions on the code's own answers, using the shapes the first gave: every accepted
  answer is a tree whose `bare_free?/1` is true and whose `skeleton/1` is the input's.
  """

  use ExUnit.Case, async: false
  use Lynx.Case

  @tag timeout: :infinity

  alias Ash.Query.{BooleanExpression, Call, Exists, Not, Parent, Ref}
  alias Ash.Query.Function.Contains
  alias Ash.Query.Operator.{Eq, GreaterThan, In, NotEq}
  alias AshStrangler.{Lens, Translate}

  # --- the trees ---------------------------------------------------------------

  defp lit?(v), do: is_atom(v) or is_integer(v) or is_binary(v)

  defp tree?([:ref, a]), do: is_atom(a)
  defp tree?([:rel, a]), do: is_atom(a)
  defp tree?([:lit, v]), do: lit?(v)
  defp tree?([:date]), do: true
  defp tree?([:unknown]), do: true
  defp tree?([:exists, e]), do: tree?(e)
  defp tree?([:parent, e]), do: tree?(e)
  defp tree?([:bool, op, l, r]), do: (op == :and or op == :or) and tree?(l) and tree?(r)
  defp tree?([:not, e]), do: tree?(e)
  defp tree?([:op, m, l, r]), do: operator?(m) and tree?(l) and tree?(r)
  defp tree?([:call, n, args]), do: is_atom(n) and trees?(args)
  defp tree?([:fun, args]), do: args?(args)
  defp tree?([:custom, e, s]), do: tree?(e) and tree?(s)
  defp tree?([:list, es]), do: trees?(es)
  defp tree?(_other), do: false

  defp operator?(m), do: m == :eq or m == :neq or m == :in or m == :gt

  defp trees?([]), do: true
  defp trees?([t | rest]), do: tree?(t) and trees?(rest)
  defp trees?(_other), do: false

  defp args?([]), do: true
  defp args?([[:kv, k, t] | rest]), do: is_atom(k) and tree?(t) and args?(rest)
  defp args?([t | rest]), do: tree?(t) and args?(rest)
  defp args?(_other), do: false

  # The Ash structs a compact tree stands for, and the outputs of the walk: a hydrated
  # expression and the rewrite's answer.
  defp build([:ref, a]), do: %Ref{attribute: a, relationship_path: []}
  defp build([:rel, a]), do: %Ref{attribute: a, relationship_path: [:rel]}
  defp build([:lit, v]), do: v
  defp build([:date]), do: ~D[2026-01-01]
  defp build([:unknown]), do: %URI{host: "example.test"}
  defp build([:exists, e]), do: %Exists{path: [:rel], expr: build(e), at_path: []}
  defp build([:parent, e]), do: %Parent{expr: build(e)}
  defp build([:bool, op, l, r]), do: %BooleanExpression{op: op, left: build(l), right: build(r)}
  defp build([:not, e]), do: %Not{expression: build(e)}
  defp build([:op, :eq, l, r]), do: %Eq{left: build(l), right: build(r)}
  defp build([:op, :neq, l, r]), do: %NotEq{left: build(l), right: build(r)}
  defp build([:op, :in, l, r]), do: %In{left: build(l), right: build(r)}
  defp build([:op, :gt, l, r]), do: %GreaterThan{left: build(l), right: build(r)}
  defp build([:call, n, args]), do: %Call{name: n, args: build_all(args), relationship_path: []}
  defp build([:fun, args]), do: %Contains{arguments: build_args(args)}

  defp build([:custom, e, s]),
    do: %Ash.CustomExpression{expression: build(e), simple_expression: build(s)}

  defp build([:list, es]), do: build_all(es)
  defp build([:hydrated, e]), do: {:hydrated, build(e), :source}
  defp build([:asked]), do: :asked

  defp build_all([]), do: []
  defp build_all([t | rest]), do: [build(t) | build_all(rest)]

  defp build_args([]), do: []
  defp build_args([[:kv, k, t] | rest]), do: [{k, build(t)} | build_args(rest)]
  defp build_args([t | rest]), do: [build(t) | build_args(rest)]

  # --- the lenses and the two hooks ------------------------------------------------

  defp lenses do
    %{
      a: %Lens{forward: build([:ref, :col_a]), combinator: :rename},
      b: %Lens{forward: build([:ref, :col_b]), combinator: :rename},
      d: %Lens{forward: nil, combinator: :key},
      e: %Lens{forward: nil, combinator: :unmapped}
    }
  end

  defp hydrate(%Ref{attribute: :col_b} = expression), do: {:error, {"no such column", expression}}
  defp hydrate(expression), do: {:ok, {:hydrated, expression, :source}}

  defp decline(_lenses, _node, _ref), do: :error
  defp accept(_lenses, _node, _ref), do: {:ok, :asked}

  # --- the spec --------------------------------------------------------------------

  # The walk: `{:ok, tree}` or `{:error, {why, node}}`, the first problem in pre-order.
  defp sub([:ref, a]), do: lens_result(a)
  defp sub([:rel, _a] = t), do: {:error, {"a reference through a relationship", t}}
  defp sub([:exists, _e] = t), do: {:error, {"Ash.Query.Exists", t}}
  defp sub([:parent, _e] = t), do: {:error, {"Ash.Query.Parent", t}}
  defp sub([:unknown] = t), do: {:error, {"a filter node it does not walk", t}}
  defp sub([:lit, _v] = t), do: {:ok, t}
  defp sub([:date] = t), do: {:ok, t}

  defp sub([:bool, op, l, r]) do
    with {:ok, l2} <- sub(l), {:ok, r2} <- sub(r), do: {:ok, [:bool, op, l2, r2]}
  end

  defp sub([:not, e]) do
    with {:ok, e2} <- sub(e), do: {:ok, [:not, e2]}
  end

  defp sub([:op, m, l, r]) do
    with {:ok, l2} <- sub(l), {:ok, r2} <- sub(r), do: {:ok, [:op, m, l2, r2]}
  end

  defp sub([:call, n, args]) do
    with {:ok, args2} <- sub_all(args), do: {:ok, [:call, n, args2]}
  end

  defp sub([:fun, args]) do
    with {:ok, args2} <- sub_args(args), do: {:ok, [:fun, args2]}
  end

  defp sub([:custom, e, s]) do
    with {:ok, e2} <- sub(e), {:ok, s2} <- sub(s), do: {:ok, [:custom, e2, s2]}
  end

  defp sub([:list, es]) do
    with {:ok, es2} <- sub_all(es), do: {:ok, [:list, es2]}
  end

  defp sub_all([]), do: {:ok, []}

  defp sub_all([t | rest]) do
    with {:ok, t2} <- sub(t), {:ok, rest2} <- sub_all(rest), do: {:ok, [t2 | rest2]}
  end

  defp sub_args([]), do: {:ok, []}

  defp sub_args([[:kv, k, t] | rest]) do
    with {:ok, t2} <- sub(t), {:ok, rest2} <- sub_args(rest), do: {:ok, [[:kv, k, t2] | rest2]}
  end

  defp sub_args([t | rest]) do
    with {:ok, t2} <- sub(t), {:ok, rest2} <- sub_args(rest), do: {:ok, [t2 | rest2]}
  end

  # A façade reference: its lens's forward expression, hydrated.
  defp lens_result(:a), do: {:ok, [:hydrated, [:ref, :col_a]]}
  defp lens_result(:b), do: {:error, {"no such column", [:ref, :col_b]}}
  defp lens_result(:e), do: {:ok, [:hydrated, [:lit, nil]]}
  defp lens_result(a), do: {:error, {"it has no forward lens", [:lit, a]}}

  # The walk with the backward rewrite offered: `and` and `or` are walked with it, a comparison
  # of a façade reference with a literal is asked about, and everything else is `sub`.
  defp top([:bool, op, l, r]) do
    with {:ok, l2} <- top(l), {:ok, r2} <- top(r), do: {:ok, [:bool, op, l2, r2]}
  end

  defp top([:op, m, [:ref, _a], r] = t) when m == :eq or m == :neq or m == :in do
    if literal?(r), do: {:ok, [:asked]}, else: sub(t)
  end

  defp top(t), do: sub(t)

  defp literal?([:lit, _v]), do: true
  defp literal?([:date]), do: true
  defp literal?([:list, es]), do: literals?(es)
  defp literal?(_other), do: false

  defp literals?([]), do: true
  defp literals?([t | rest]), do: literal?(t) and literals?(rest)

  # What the code returns for a result of the spec.
  defp expected({:ok, out}), do: {:ok, build(out)}

  defp expected({:error, {why, node}}),
    do: {:error, {:untranslatable, {why, build(node)}}}

  # Some node of `t`, at any depth, is one the walk must refuse.
  defp bad?([:rel, _a]), do: true
  defp bad?([:exists, _e]), do: true
  defp bad?([:parent, _e]), do: true
  defp bad?([:unknown]), do: true
  defp bad?([:bool, _op, l, r]), do: bad?(l) or bad?(r)
  defp bad?([:not, e]), do: bad?(e)
  defp bad?([:op, _m, l, r]), do: bad?(l) or bad?(r)
  defp bad?([:call, _n, args]), do: bad_all?(args)
  defp bad?([:fun, args]), do: bad_args?(args)
  defp bad?([:custom, e, s]), do: bad?(e) or bad?(s)
  defp bad?([:list, es]), do: bad_all?(es)
  defp bad?(_leaf), do: false

  defp bad_all?([]), do: false
  defp bad_all?([t | rest]), do: bad?(t) or bad_all?(rest)

  defp bad_args?([]), do: false
  defp bad_args?([[:kv, _k, t] | rest]), do: bad?(t) or bad_args?(rest)
  defp bad_args?([t | rest]), do: bad?(t) or bad_args?(rest)

  defp refused?({:error, {:untranslatable, {why, _node}}}), do: is_binary(why)
  defp refused?(_other), do: false

  # No `Ref` outside a hydrated expression.
  defp bare_free?({:hydrated, _e, :source}), do: true
  defp bare_free?(%Ref{}), do: false
  defp bare_free?(%BooleanExpression{left: l, right: r}), do: bare_free?(l) and bare_free?(r)
  defp bare_free?(%Not{expression: e}), do: bare_free?(e)
  defp bare_free?(%Call{args: args}), do: bare_free_all?(args)
  defp bare_free?(%Contains{arguments: args}), do: bare_free_args?(args)

  defp bare_free?(%Ash.CustomExpression{expression: e, simple_expression: s}),
    do: bare_free?(e) and bare_free?(s)

  defp bare_free?(%{__struct__: Eq, left: l, right: r}), do: bare_free?(l) and bare_free?(r)
  defp bare_free?(%{__struct__: NotEq, left: l, right: r}), do: bare_free?(l) and bare_free?(r)
  defp bare_free?(%{__struct__: In, left: l, right: r}), do: bare_free?(l) and bare_free?(r)

  defp bare_free?(%{__struct__: GreaterThan, left: l, right: r}),
    do: bare_free?(l) and bare_free?(r)

  defp bare_free?(list) when is_list(list), do: bare_free_all?(list)
  defp bare_free?(_leaf), do: true

  defp bare_free_all?([]), do: true
  defp bare_free_all?([t | rest]), do: bare_free?(t) and bare_free_all?(rest)

  defp bare_free_args?([]), do: true
  defp bare_free_args?([{_k, t} | rest]), do: bare_free?(t) and bare_free_args?(rest)
  defp bare_free_args?([t | rest]), do: bare_free?(t) and bare_free_args?(rest)

  defp accepted_bare_free?({:ok, out}), do: bare_free?(out)
  defp accepted_bare_free?(_refused), do: true

  # The shape of a tree: a façade reference and a hydrated expression are the same leaf.
  defp skeleton({:hydrated, _e, :source}), do: :reference
  defp skeleton(%Ref{}), do: :reference

  defp skeleton(%BooleanExpression{op: op, left: l, right: r}),
    do: {:bool, op, skeleton(l), skeleton(r)}

  defp skeleton(%Not{expression: e}), do: {:not, skeleton(e)}
  defp skeleton(%Call{name: n, args: args}), do: {:call, n, skeleton_all(args)}
  defp skeleton(%Contains{arguments: args}), do: {:fun, skeleton_args(args)}

  defp skeleton(%Ash.CustomExpression{expression: e, simple_expression: s}),
    do: {:custom, skeleton(e), skeleton(s)}

  defp skeleton(%{__struct__: Eq, left: l, right: r}), do: {:eq, skeleton(l), skeleton(r)}
  defp skeleton(%{__struct__: NotEq, left: l, right: r}), do: {:neq, skeleton(l), skeleton(r)}
  defp skeleton(%{__struct__: In, left: l, right: r}), do: {:in, skeleton(l), skeleton(r)}

  defp skeleton(%{__struct__: GreaterThan, left: l, right: r}),
    do: {:gt, skeleton(l), skeleton(r)}

  defp skeleton(list) when is_list(list), do: skeleton_all(list)
  defp skeleton(other), do: other

  defp skeleton_all([]), do: []
  defp skeleton_all([t | rest]), do: [skeleton(t) | skeleton_all(rest)]

  defp skeleton_args([]), do: []
  defp skeleton_args([{k, t} | rest]), do: [{k, skeleton(t)} | skeleton_args(rest)]
  defp skeleton_args([t | rest]), do: [skeleton(t) | skeleton_args(rest)]

  defp same_skeleton?({:ok, out}, input), do: skeleton(out) === skeleton(input)
  defp same_skeleton?(_refused, _input), do: true

  laws "translate filter walk, any filter",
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
    cutoff(Elixir.MapSet)

    # The walk and the spec's refusal checks walk a tree of Ash structs, which Lean cannot see
    # shrinking; a call they cannot finish raises, and a proof is about the calls that return.
    termination_suffix(&AshStrangler.Translate.refusal/1, ~LEAN"partial_fixpoint", recur: true)
    termination_suffix(&AshStrangler.Translate.literal?/1, ~LEAN"partial_fixpoint", recur: true)
    termination_suffix(&AshStrangler.Translate.translate/4, ~LEAN"partial_fixpoint", recur: true)
    termination_suffix(&AshStrangler.Translate.substitute/3, ~LEAN"partial_fixpoint", recur: true)

    termination_suffix(&AshStrangler.Translate.substitute_all/3, ~LEAN"partial_fixpoint",
      recur: true
    )

    termination_suffix(&AshStrangler.Translate.substitute_arguments/3, ~LEAN"partial_fixpoint",
      recur: true
    )

    termination_suffix(
      &AshStrangler.Laws.TranslateFilterWalkTest.bare_free?/1,
      ~LEAN"partial_fixpoint",
      recur: true
    )

    termination_suffix(
      &AshStrangler.Laws.TranslateFilterWalkTest.skeleton/1,
      ~LEAN"partial_fixpoint",
      recur: true
    )

    postlude(["postlude_translate_filter_walk"])

    law(filter_walk_substitutes(t),
      requires: tree?(t),
      ensures:
        Translate.filter_with(lenses(), build(t), &hydrate/1, &decline/3) === expected(sub(t)),
      proof: ~LEAN"""
      exact Elixir.AshStrangler.TranslateFilterWalk.filter_walk_substitutes_law t canonical_t requires
      """
    )

    law(filter_walk_rewrites_where_selected(t),
      requires: tree?(t),
      ensures:
        Translate.filter_with(lenses(), build(t), &hydrate/1, &accept/3) === expected(top(t)),
      proof: ~LEAN"""
      exact Elixir.AshStrangler.TranslateFilterWalk.filter_walk_rewrites_where_selected_law t canonical_t requires
      """
    )

    law(filter_walk_never_drops(t),
      requires: tree?(t) and bad?(t),
      ensures:
        refused?(Translate.filter_with(lenses(), build(t), &hydrate/1, &decline/3)) and
          refused?(Translate.filter_with(lenses(), build(t), &hydrate/1, &accept/3)),
      proof: ~LEAN"""
      exact Elixir.AshStrangler.TranslateFilterWalk.filter_walk_never_drops_law t canonical_t requires
      """
    )

    law(filter_walk_leaves_no_facade_reference(t),
      requires: tree?(t),
      ensures:
        accepted_bare_free?(Translate.filter_with(lenses(), build(t), &hydrate/1, &decline/3)) and
          accepted_bare_free?(Translate.filter_with(lenses(), build(t), &hydrate/1, &accept/3)),
      proof: ~LEAN"""
      exact Elixir.AshStrangler.TranslateFilterWalk.filter_walk_leaves_no_facade_reference_law t canonical_t requires
      """
    )

    law(filter_walk_keeps_the_skeleton(t),
      requires: tree?(t),
      ensures:
        same_skeleton?(
          Translate.filter_with(lenses(), build(t), &hydrate/1, &decline/3),
          build(t)
        ),
      proof: ~LEAN"""
      exact Elixir.AshStrangler.TranslateFilterWalk.filter_walk_keeps_the_skeleton_law t canonical_t requires
      """
    )
  end
end

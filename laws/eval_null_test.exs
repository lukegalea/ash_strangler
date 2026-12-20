# SPDX-FileCopyrightText: 2026 Luke Galea
#
# SPDX-License-Identifier: MIT

defmodule AshStrangler.Laws.EvalNullTest do
  @moduledoc """
  What is proven: the three-valued NULL logic of `AshStrangler.Eval.forward/3`, for the
  expression forms below. Each law builds a lens whose forward expression is the operator over
  quantified operands (a literal or a variable: no row is read) and calls
  `Eval.forward(lens, %{}, now: 0)`. The expected value is the SQL definition written out in
  `ensures:`, not a copy of the evaluator's `and3`/`or3`.

    * `and_three_valued`, `or_three_valued`: for every `a`, `b` in `{true, false, nil}`, the
      nine `and` rows and the nine `or` rows. `and` is `false` if either side is `false`, `true`
      if both are `true`, else `nil`; `or` is the dual.
    * `not_three_valued`: the three `not` rows.
    * `comparison_null`: `>`, `>=`, `<`, `<=` with a `nil` operand on either side give `nil`, for
      every value on the other side (see "Values" below).
    * `equality_null_operand`: `==` and `!=` with a computed NULL operand (an expression that
      evaluates to `nil`, not the literal `nil`) give `nil`, on either side, for every value that
      is not `nil` on the other side.
    * `equality_literal_nil`: `x == nil` and `x != nil` with the literal `nil` are `IS NULL` and
      `IS NOT NULL`, two-valued: `is_nil(x)` and its negation, never `nil`, for every value `x`.
      This is Ash's meaning of `== nil`; it is why `equality_null_operand` needs a computed NULL
      and a non-`nil` value.
    * `case_null_takes_else`: `if` takes its `else` branch unless the condition is `true`, so a
      `nil` condition takes `else`, for every integer pair of branches.
    * `in_three_valued`: `x in [v1, v2]` is `nil` when `x` is `nil`, `true` when `x` equals an
      element, `nil` when it equals none and an element is `nil`, else `false`. `x`, `v1` and `v2`
      are each an integer, an atom (`nil`, `true` and `false` included) or a binary, mixed
      freely. "Equals" is the evaluator's: an atom other than `nil`, `true` and `false` compares
      as the string it names (`norm/1` below), so `:a` equals `"a"`, `true` does not equal
      `"true"`, and `1` does not equal `"1"`.
    * `null_coalesce`: `l || r` is `r` when `l` is `nil`, else `l`, for every pair of values;
      the result is `===` to the operand it picks.

  Values. Where a law ranges over "every value", the value is any term that is not a struct:
  an integer, a float, an atom, a binary (text, uuid), a list, a tuple or a plain map (jsonb).
  A struct is excluded because an operand is an expression and the evaluator reads a struct as
  one of its own nodes (`Ref`, `Call`, `Not` and the rest), or as a `Decimal`, `DateTime` or
  `CiString` that it compares by other rules.

  The proofs go through `postlude_eval_null/EvalNull.lean`: `forward/3` reduces to `eval/2` on
  the lens's expression, and `eval/2` is unfolded one dispatcher level per call over concrete
  truth values, or over a symbolic value that is not a struct (such a value is its own result:
  `eval_lit`). For `in_three_valued` the comparison `compare/3` is shown to be `==` on the
  normalised operands (`cmp_eq_sc`, through `order/2`), and the law's `norm/1` to be
  `normalize/1`.

  The group needs about thirty cutoffs. Each names a path these expressions never take, and the
  proof would not close if one were reached: dates, decimals, Ash casts and the key kinds
  (`Eval` handles them in other clauses), `String` and `Regex`, `IO` and `System`, the
  exception modules, `Enum.at` and `Enum.slice`, and the evaluator's own `Unsupported` raise.
  `Map` and `Keyword` are not cut: the context and the keyword options go through them.

  Not proven, and therefore not claimed: `put/3`; arithmetic and string `<>` with NULL;
  `strangler_case` with a NULL subject; the `touch` and `hold` prior-row cases; reading a row
  (a `Ref`), forbidden fields, and every operand that is a struct (`Decimal`, dates and times,
  `CiString`). `in_three_valued` over floats, lists, tuples and maps (`==` of `1` and `1.0` is
  `true`, and `Eval` orders those by other rules). That the
  evaluator's NULL meaning equals PostgreSQL's is not proven either.

  What is only measured: the property test that compares this evaluator with PostgreSQL on the
  SQL the printer renders (`eval_test.exs`), and `mix ash_strangler.check`, against a real
  Postgres.
  """

  use ExUnit.Case, async: false
  use Lynx.Case

  @tag timeout: :infinity

  alias AshStrangler.Eval

  # What `Eval` compares: an atom other than `nil`, `true` and `false` compares as the string it
  # names (`Eval.normalize/1`). Written out here so the `in` law states the comparison itself.
  defp norm(v) when is_atom(v) and v not in [nil, true, false], do: Atom.to_string(v)
  defp norm(v), do: v

  laws "eval null",
    options: [maxHeartbeats: 8_000_000, maxRecDepth: 200_000] do
    cutoff_impls(Enumerable, except: [List])
    cutoff &Elixir.Kernel.inspect/1
    cutoff &Elixir.Kernel.inspect/2
    cutoff &Elixir.Kernel.struct!/2
    cutoff Elixir.String.Chars
    cutoff Elixir.Inspect
    cutoff Elixir.ArgumentError
    cutoff Elixir.Range
    cutoff Elixir.IO
    cutoff Elixir.System
    cutoff Elixir.DateTime
    cutoff Elixir.NaiveDateTime
    cutoff Elixir.Date
    cutoff Elixir.Decimal
    cutoff Elixir.Ash.Type
    cutoff Elixir.Ash.CiString
    cutoff AshStrangler.KeyKinds
    cutoff Elixir.Calendar
    cutoff Elixir.Float
    cutoff Elixir.Integer
    cutoff &Elixir.Enum.at/2
    cutoff &Elixir.Enum.at/3
    cutoff &Elixir.Enum.slice/2
    cutoff &Elixir.Enum.slice/3
    cutoff &Elixir.Enum.take_every/2
    cutoff Elixir.Regex
    cutoff Elixir.String
    cutoff Elixir.Kernel.Utils
    cutoff &:erlang.nif_error/1
    cutoff AshStrangler.Eval.Unsupported
    cutoff Elixir.Enum.EmptyError
    cutoff Elixir.Enum.OutOfBoundsError
    cutoff Elixir.KeyError
    cutoff Elixir.ArithmeticError
    cutoff Elixir.FunctionClauseError
    cutoff Elixir.MatchError
    cutoff Elixir.CaseClauseError
    cutoff Elixir.UndefinedFunctionError
    cutoff Elixir.RuntimeError
    cutoff Elixir.BadMapError
    cutoff Elixir.Protocol.UndefinedError
    cutoff Elixir.WithClauseError
    cutoff Elixir.BadFunctionError
    cutoff Elixir.BadArityError
    cutoff Elixir.Kernel.TypespecError
    cutoff Elixir.ErlangError

    postlude(["postlude_eval_null"])

    law(and_three_valued(a, b),
      requires: (a == true or a == false or a == nil) and (b == true or b == false or b == nil),
      ensures: Eval.forward(%AshStrangler.Lens{forward: %Ash.Query.BooleanExpression{op: :and, left: a, right: b}, sources: []}, %{}, now: 0) ==
          cond do
            a == false or b == false -> false
            a == true and b == true -> true
            true -> nil
          end,
      proof: ~LEAN"""
      exact ⟨3, fun depth hd => by
        obtain ⟨d, rfl⟩ : ∃ d, depth = d + 3 := ⟨depth - 3, by omega⟩
        rw [«and_three_valued:requires/2»] at requires
        obtain ⟨ra, rb⟩ := Elixir.AshStrangler.EvalNull.andAlso_true _ _ requires
        obtain ⟨sa, rfl, hsa⟩ := Elixir.AshStrangler.EvalNull.tri_of _ ra
        obtain ⟨sb, rfl, hsb⟩ := Elixir.AshStrangler.EvalNull.tri_of _ rb
        have core := Elixir.AshStrangler.EvalNull.and_core d sa sb hsa hsb
        simp only [Elixir.AshStrangler.EvalNull.lensT, Elixir.AshStrangler.EvalNull.beT, Elixir.AshStrangler.EvalNull.notT, Elixir.AshStrangler.EvalNull.callT, Elixir.AshStrangler.EvalNull.nullX, Elixir.AshStrangler.EvalNull.optsT] at core
        rcases hsa with rfl | rfl | rfl <;> rcases hsb with rfl | rfl | rfl <;>
          simp [«and_three_valued:ensures/2», core, Elixir.AshStrangler.EvalNull.and3S, Erlang.erlang.«==/2», Erlang.erlang.«/=/2», Erlang.erlang.«not/1», Lynx.Except.andAlso, Lynx.Except.orElse]
        ⟩
      """
    )

    law(or_three_valued(a, b),
      requires: (a == true or a == false or a == nil) and (b == true or b == false or b == nil),
      ensures: Eval.forward(%AshStrangler.Lens{forward: %Ash.Query.BooleanExpression{op: :or, left: a, right: b}, sources: []}, %{}, now: 0) ==
          cond do
            a == true or b == true -> true
            a == false and b == false -> false
            true -> nil
          end,
      proof: ~LEAN"""
      exact ⟨3, fun depth hd => by
        obtain ⟨d, rfl⟩ : ∃ d, depth = d + 3 := ⟨depth - 3, by omega⟩
        rw [«or_three_valued:requires/2»] at requires
        obtain ⟨ra, rb⟩ := Elixir.AshStrangler.EvalNull.andAlso_true _ _ requires
        obtain ⟨sa, rfl, hsa⟩ := Elixir.AshStrangler.EvalNull.tri_of _ ra
        obtain ⟨sb, rfl, hsb⟩ := Elixir.AshStrangler.EvalNull.tri_of _ rb
        have core := Elixir.AshStrangler.EvalNull.or_core d sa sb hsa hsb
        simp only [Elixir.AshStrangler.EvalNull.lensT, Elixir.AshStrangler.EvalNull.beT, Elixir.AshStrangler.EvalNull.notT, Elixir.AshStrangler.EvalNull.callT, Elixir.AshStrangler.EvalNull.nullX, Elixir.AshStrangler.EvalNull.optsT] at core
        rcases hsa with rfl | rfl | rfl <;> rcases hsb with rfl | rfl | rfl <;>
          simp [«or_three_valued:ensures/2», core, Elixir.AshStrangler.EvalNull.or3S, Erlang.erlang.«==/2», Erlang.erlang.«/=/2», Erlang.erlang.«not/1», Lynx.Except.andAlso, Lynx.Except.orElse]
        ⟩
      """
    )

    law(not_three_valued(a),
      requires: (a == true or a == false or a == nil),
      ensures: Eval.forward(%AshStrangler.Lens{forward: %Ash.Query.Not{expression: a}, sources: []}, %{}, now: 0) ==
          cond do
            a == true -> false
            a == false -> true
            true -> nil
          end,
      proof: ~LEAN"""
      exact ⟨2, fun depth hd => by
        obtain ⟨d, rfl⟩ : ∃ d, depth = d + 2 := ⟨depth - 2, by omega⟩
        rw [«not_three_valued:requires/1»] at requires
        obtain ⟨sa, rfl, hsa⟩ := Elixir.AshStrangler.EvalNull.tri_of _ requires
        have core := Elixir.AshStrangler.EvalNull.not_core d sa hsa
        simp only [Elixir.AshStrangler.EvalNull.lensT, Elixir.AshStrangler.EvalNull.beT, Elixir.AshStrangler.EvalNull.notT, Elixir.AshStrangler.EvalNull.callT, Elixir.AshStrangler.EvalNull.nullX, Elixir.AshStrangler.EvalNull.optsT] at core
        rcases hsa with rfl | rfl | rfl <;>
          simp [«not_three_valued:ensures/1», core, Elixir.AshStrangler.EvalNull.not3S, Erlang.erlang.«==/2», Erlang.erlang.«/=/2», Erlang.erlang.«not/1», Lynx.Except.andAlso, Lynx.Except.orElse]
        ⟩
      """
    )

    law(comparison_null(op, x),
      requires: (op == :> or op == :>= or op == :< or op == :<=) and not (is_map(x) and is_map_key(x, :__struct__)),
      ensures: Eval.forward(%AshStrangler.Lens{forward: %Ash.Query.Call{name: op, args: [x, nil]}, sources: []}, %{}, now: 0) == nil and
          Eval.forward(%AshStrangler.Lens{forward: %Ash.Query.Call{name: op, args: [nil, x]}, sources: []}, %{}, now: 0) == nil,
      proof: ~LEAN"""
      exact ⟨3, fun depth hd => by
        obtain ⟨d, rfl⟩ : ∃ d, depth = d + 3 := ⟨depth - 3, by omega⟩
        rw [«comparison_null:requires/2»] at requires
        obtain ⟨r1, r2⟩ := Elixir.AshStrangler.EvalNull.andAlso_true _ _ requires
        obtain ⟨sop, rfl, hop⟩ := Elixir.AshStrangler.EvalNull.op4_of _ r1
        obtain ⟨c1, c2⟩ := Elixir.AshStrangler.EvalNull.cmp_null_gen d sop hop _ (Elixir.AshStrangler.EvalNull.lit_of _ r2)
        simp only [Elixir.AshStrangler.EvalNull.lensT, Elixir.AshStrangler.EvalNull.beT, Elixir.AshStrangler.EvalNull.notT, Elixir.AshStrangler.EvalNull.callT, Elixir.AshStrangler.EvalNull.nullX, Elixir.AshStrangler.EvalNull.optsT] at c1 c2
        simp [«comparison_null:ensures/2», c1, c2, Erlang.erlang.«==/2», Erlang.erlang.«/=/2», Erlang.erlang.«not/1», Lynx.Except.andAlso, Lynx.Except.orElse]
        ⟩
      """
    )

    law(equality_null_operand(op, x),
      requires: (op == :== or op == :!=) and x != nil and not (is_map(x) and is_map_key(x, :__struct__)),
      ensures: Eval.forward(%AshStrangler.Lens{forward: %Ash.Query.Call{name: op, args: [x, %Ash.Query.Call{name: :||, args: [nil, nil]}]}, sources: []}, %{}, now: 0) == nil and
          Eval.forward(%AshStrangler.Lens{forward: %Ash.Query.Call{name: op, args: [%Ash.Query.Call{name: :||, args: [nil, nil]}, x]}, sources: []}, %{}, now: 0) == nil,
      proof: ~LEAN"""
      exact ⟨4, fun depth hd => by
        obtain ⟨d, rfl⟩ : ∃ d, depth = d + 4 := ⟨depth - 4, by omega⟩
        rw [«equality_null_operand:requires/2»] at requires
        obtain ⟨r12, r3⟩ := Elixir.AshStrangler.EvalNull.andAlso_true _ _ requires
        obtain ⟨r1, r2⟩ := Elixir.AshStrangler.EvalNull.andAlso_true _ _ r12
        obtain ⟨sop, rfl, hop⟩ := Elixir.AshStrangler.EvalNull.op2_of _ r1
        obtain ⟨c1, c2⟩ := Elixir.AshStrangler.EvalNull.eq_null_gen d sop hop _ (Elixir.AshStrangler.EvalNull.lit_of _ r3) (Elixir.AshStrangler.EvalNull.ne_nil_of _ r2)
        simp only [Elixir.AshStrangler.EvalNull.lensT, Elixir.AshStrangler.EvalNull.beT, Elixir.AshStrangler.EvalNull.notT, Elixir.AshStrangler.EvalNull.callT, Elixir.AshStrangler.EvalNull.nullX, Elixir.AshStrangler.EvalNull.optsT] at c1 c2
        simp [«equality_null_operand:ensures/2», c1, c2, Erlang.erlang.«==/2», Erlang.erlang.«/=/2», Erlang.erlang.«not/1», Lynx.Except.andAlso, Lynx.Except.orElse]
        ⟩
      """
    )

    law(equality_literal_nil(x),
      requires: not (is_map(x) and is_map_key(x, :__struct__)),
      ensures: Eval.forward(%AshStrangler.Lens{forward: %Ash.Query.Call{name: :==, args: [x, nil]}, sources: []}, %{}, now: 0) == is_nil(x) and
          Eval.forward(%AshStrangler.Lens{forward: %Ash.Query.Call{name: :!=, args: [x, nil]}, sources: []}, %{}, now: 0) == not is_nil(x),
      proof: ~LEAN"""
      exact ⟨3, fun depth hd => by
        obtain ⟨d, rfl⟩ : ∃ d, depth = d + 3 := ⟨depth - 3, by omega⟩
        rw [«equality_literal_nil:requires/1»] at requires
        obtain ⟨c1, c2⟩ := Elixir.AshStrangler.EvalNull.eq_lit_nil_gen d _ (Elixir.AshStrangler.EvalNull.lit_of _ requires)
        simp only [Elixir.AshStrangler.EvalNull.lensT, Elixir.AshStrangler.EvalNull.beT, Elixir.AshStrangler.EvalNull.notT, Elixir.AshStrangler.EvalNull.callT, Elixir.AshStrangler.EvalNull.nullX, Elixir.AshStrangler.EvalNull.optsT] at c1 c2
        by_cases hxn : x = Lynx.Term.atom "nil"
        · subst hxn
          simp [«equality_literal_nil:ensures/1», c1, c2, Erlang.erlang.«==/2», Erlang.erlang.«/=/2», Erlang.erlang.«not/1», Lynx.Except.andAlso, Lynx.Except.orElse]
        · simp [«equality_literal_nil:ensures/1», c1, c2, hxn, Elixir.AshStrangler.EvalNull.eq_nil, Erlang.erlang.«/=/2», Erlang.erlang.«not/1», Lynx.Except.andAlso, Lynx.Except.orElse]
        ⟩
      """
    )

    law(case_null_takes_else(c, d, e),
      requires: (c == true or c == false or c == nil) and is_integer(d) and is_integer(e),
      ensures: Eval.forward(%AshStrangler.Lens{forward: %Ash.Query.Call{name: :if, args: [c, [do: d, else: e]]}, sources: []}, %{}, now: 0) ==
          cond do
            c == true -> d
            true -> e
          end,
      proof: ~LEAN"""
      exact ⟨4, fun depth hd => by
        obtain ⟨d, rfl⟩ : ∃ d, depth = d + 4 := ⟨depth - 4, by omega⟩
        rw [«case_null_takes_else:requires/3»] at requires
        obtain ⟨r12, r3⟩ := Elixir.AshStrangler.EvalNull.andAlso_true _ _ requires
        obtain ⟨r1, r2⟩ := Elixir.AshStrangler.EvalNull.andAlso_true _ _ r12
        obtain ⟨sc, rfl, hsc⟩ := Elixir.AshStrangler.EvalNull.tri_of _ r1
        obtain ⟨n, rfl⟩ := Elixir.AshStrangler.EvalNull.isint_of _ r2
        obtain ⟨m, rfl⟩ := Elixir.AshStrangler.EvalNull.isint_of _ r3
        have core := Elixir.AshStrangler.EvalNull.if_core d sc hsc n m
        simp only [Elixir.AshStrangler.EvalNull.lensT, Elixir.AshStrangler.EvalNull.beT, Elixir.AshStrangler.EvalNull.notT, Elixir.AshStrangler.EvalNull.callT, Elixir.AshStrangler.EvalNull.nullX, Elixir.AshStrangler.EvalNull.optsT] at core
        rcases hsc with rfl | rfl | rfl <;>
          simp [«case_null_takes_else:ensures/3», core, Erlang.erlang.«==/2», Erlang.erlang.«/=/2», Erlang.erlang.«not/1», Lynx.Except.andAlso, Lynx.Except.orElse]
        ⟩
      """
    )

    law(in_three_valued(x, v1, v2),
      requires: (is_integer(x) or is_atom(x) or is_binary(x)) and (is_integer(v1) or is_atom(v1) or is_binary(v1)) and (is_integer(v2) or is_atom(v2) or is_binary(v2)),
      ensures: Eval.forward(%AshStrangler.Lens{forward: %Ash.Query.Call{name: :in, args: [x, [v1, v2]]}, sources: []}, %{}, now: 0) ==
          cond do
            x == nil -> nil
            norm(x) == norm(v1) or norm(x) == norm(v2) -> true
            v1 == nil or v2 == nil -> nil
            true -> false
          end,
      proof: ~LEAN"""
      exact ⟨8, fun depth hd => by
        obtain ⟨d, rfl⟩ : ∃ d, depth = d + 8 := ⟨depth - 8, by omega⟩
        rw [«in_three_valued:requires/3»] at requires
        obtain ⟨a, b, c⟩ := Elixir.AshStrangler.EvalNull.and3_true _ _ _ requires
        have hx := Elixir.AshStrangler.EvalNull.sc_of _ a
        have h1 := Elixir.AshStrangler.EvalNull.sc_of _ b
        have h2 := Elixir.AshStrangler.EvalNull.sc_of _ c
        by_cases hxn : x = Lynx.Term.atom "nil"
        · subst hxn
          have core := Elixir.AshStrangler.EvalNull.in_nil d v1 v2
          simp only [Elixir.AshStrangler.EvalNull.lensT, Elixir.AshStrangler.EvalNull.beT, Elixir.AshStrangler.EvalNull.notT, Elixir.AshStrangler.EvalNull.callT, Elixir.AshStrangler.EvalNull.nullX, Elixir.AshStrangler.EvalNull.optsT] at core
          simp [«in_three_valued:ensures/3», core, Erlang.erlang.«==/2», Erlang.erlang.«/=/2», Erlang.erlang.«not/1», Lynx.Except.andAlso, Lynx.Except.orElse]
        · obtain ⟨nx, hnx, -, -⟩ := Elixir.AshStrangler.EvalNull.normalize_sc x hx
          obtain ⟨n1, hn1, -, -⟩ := Elixir.AshStrangler.EvalNull.normalize_sc v1 h1
          obtain ⟨n2, hn2, -, -⟩ := Elixir.AshStrangler.EvalNull.normalize_sc v2 h2
          obtain ⟨s1, b1, c1, t1, e1, tb1, i1, m1⟩ := Elixir.AshStrangler.EvalNull.cmp_uni x v1 hx hxn h1
          obtain ⟨s2, b2, c2, t2, e2, tb2, i2, m2⟩ := Elixir.AshStrangler.EvalNull.cmp_uni x v2 hx hxn h2
          have core := Elixir.AshStrangler.EvalNull.in_core d x v1 v2 (Elixir.AshStrangler.EvalNull.lit_of_sc hx) (Elixir.AshStrangler.EvalNull.lit_of_sc h1) (Elixir.AshStrangler.EvalNull.lit_of_sc h2) hxn s1 s2 t1 t2 c1 c2
          simp only [Elixir.AshStrangler.EvalNull.lensT, Elixir.AshStrangler.EvalNull.beT, Elixir.AshStrangler.EvalNull.notT, Elixir.AshStrangler.EvalNull.callT, Elixir.AshStrangler.EvalNull.nullX, Elixir.AshStrangler.EvalNull.optsT] at core
          simp only [hnx, hn1, bind, Except.bind] at e1 e2
          simp [«in_three_valued:ensures/3», core, Elixir.AshStrangler.EvalNull.norm_eq _ hx, Elixir.AshStrangler.EvalNull.norm_eq _ h1, Elixir.AshStrangler.EvalNull.norm_eq _ h2, hnx, hn1, hn2, e1, e2,
            hxn, Elixir.AshStrangler.EvalNull.eq_nil, Lynx.Except.andAlso, Lynx.Except.orElse]
          rcases t1 with rfl | rfl | rfl <;> rcases t2 with rfl | rfl | rfl <;> simp_all
        ⟩
      """
    )

    law(null_coalesce(l, r),
      requires: not (is_map(l) and is_map_key(l, :__struct__)) and not (is_map(r) and is_map_key(r, :__struct__)),
      ensures: Eval.forward(%AshStrangler.Lens{forward: %Ash.Query.Call{name: :||, args: [l, r]}, sources: []}, %{}, now: 0) ===
          cond do
            l == nil -> r
            true -> l
          end,
      proof: ~LEAN"""
      exact ⟨4, fun depth hd => by
        obtain ⟨d, rfl⟩ : ∃ d, depth = d + 4 := ⟨depth - 4, by omega⟩
        rw [«null_coalesce:requires/2»] at requires
        obtain ⟨hl, rr⟩ := Elixir.AshStrangler.EvalNull.lit_and_of _ _ requires
        have core := Elixir.AshStrangler.EvalNull.coalesce_gen d _ _ hl (Elixir.AshStrangler.EvalNull.lit_of _ rr)
        simp only [Elixir.AshStrangler.EvalNull.lensT, Elixir.AshStrangler.EvalNull.beT, Elixir.AshStrangler.EvalNull.notT, Elixir.AshStrangler.EvalNull.callT, Elixir.AshStrangler.EvalNull.nullX, Elixir.AshStrangler.EvalNull.optsT] at core
        by_cases hln : l = Lynx.Term.atom "nil"
        · subst hln
          simp [«null_coalesce:ensures/2», core, Erlang.erlang.«=:=/2», Erlang.erlang.«==/2»]
        · simp [«null_coalesce:ensures/2», core, hln, Elixir.AshStrangler.EvalNull.eq_nil, Erlang.erlang.«=:=/2»]
        ⟩
      """
    )
  end
end

# SPDX-FileCopyrightText: 2026 Luke Galea
#
# SPDX-License-Identifier: MIT

defmodule AshStrangler.Laws.TranslateBackwardTest do
  @moduledoc """
  What is proved: the exact half of `Translate`'s backward rewrite, and the rule that decides where
  it may be taken. `Translate.filter/3` rewrites a comparison of a façade attribute with a literal
  (`==`, `!=`, `in`) into a comparison of the source column with the literal put through the lens,
  for a `rename`, a `decode` and a `negate`. The decision and the encoding are
  `Translate.Backward.plan/3`: `{:ok, column, encoded}`, or `:error` when the comparison must stay
  whole. The laws are about `plan/3` and what it says, with the lenses built by the public
  constructors `Lens.rename_lens/1`, `Lens.negate_lens/1`, `Lens.decode_lens/2` (and
  `Lens.affine_lens/1`, `Lens.coalesce_lens/1` for what is refused).

  Notation. `orig` is forward substitution evaluated: the comparison with the attribute replaced
  by the lens's forward expression, run by `Eval.forward/3` on a source row. `rewritten` is the
  backward rewrite evaluated: the source column compared with the encoded literal, run on the
  same row. Both go through the real evaluator, so `NULL` is three-valued.

    * `rename_exact`, `negate_exact`: `plan` encodes the literal (and a two-literal `in` list) as
      the lens's put does, for every operator, the lens is classed `:yes`, and for `==`, `!=` and
      `in` and every row value (for `rename`: an integer, an atom or a binary, or `NULL`; for
      `negate`: `true`, `false` or `NULL`) `orig` and `rewritten` are the same three-valued value.
      So the rewrite is exact in every position. For `rename` the literals are any integer, atom
      or binary that is not `nil`; the evaluator compares an atom as the string it names.
    * `decode_exact`: for a two-entry integer table with distinct modern values, `plan` encodes
      for `==` and `in`, and `orig` and `rewritten` are the same three-valued value when the row's
      column holds a table value or `NULL`. For `!=` it answers `:error`: a decode is never
      rewritten for `!=`.
    * `decode_match_set`: for `==` and `in`, and the column holding any integer or `NULL`, the
      rewritten comparison selects exactly the rows forward substitution selects. This is what
      lets a decode be rewritten where a row is selected by being `true`, even for a column
      holding a value outside the table.
    * `decode_many_to_one_never_rewritten`: a decode whose table sends two legacy values to one
      modern value is never rewritten, for `==`, `!=` and `in`.
    * `decode_unencodable`: a literal the table cannot produce is never rewritten, alone or in
      a list.
    * `nil_never_rewritten`: a `nil` literal is never rewritten, alone or in a list.
    * `inexact_never_rewritten`: `affine` and `coalesce` are never rewritten.
    * `and_or_keep_selection`: for `and` and `or`, replacing an operand by one that is `true`
      exactly when it was `true` leaves the node `true` exactly when it was. A rewritten
      comparison differs from the original only between `false` and `NULL`, so a row is selected
      the same through an and/or chain. `not` has no such law, and it cannot: `not NULL` is
      `NULL` and `not false` is `true`. `Translate.filter/3` therefore takes the rewrite only for a
      comparison reached from the root through `and` and `or`.

  How it is proved. `postlude_translate/Translate.lean` states the lens terms and evaluates both
  sides: `eval/2` is unfolded one dispatcher level per call, and `Eval.compare/3` is proved once
  for integer pairs, for `NULL`, and for the booleans, so no ordering case tree is unfolded. The
  agreement is stated as `exists r, orig = ok r and rewritten = ok r`, so neither side can
  be an error. The facts that need no case analysis on an integer (the refusals, the
  three-valued truth tables of `and` and `or`) are closed by `rfl`, which evaluates the
  translated term.

  Not proved, and not claimed:

    * That `Translate.filter/3` takes the rewrite only where the laws allow: that the walk offers
      it a comparison only through `and` and `or`, never under `not` or in a call, and only for a
      literal right side, is `translate_filter_walk_test.exs`'s (for any rewrite). Not proved
      here: `hydrate_refs/2` and the node rewrite itself, which these laws are about.
    * Non-boolean contexts: the laws say nothing about a comparison used as an operand of a call
      or of `==`, which the walk leaves to forward substitution.
    * Refusal: `exists/2`, `parent/1`, a relationship reference and a struct the walk does not
      know are refused by `Translate.filter/3` wherever they stand, never dropped
      (`translate_filter_walk_test.exs`); `fragment` and the `:strangler_*` calls in a forward
      expression are `translate_refusal_test.exs`'s.
    * That forward substitution's SQL or Ash rendering equals `Eval`'s evaluation: measured by
      the differential property test, not proved. `Translate.sort/2` and the forward-expression refusal are in `translate_refusal_test.exs`.
    * Other table sizes, atom or text values for `decode` and `negate` (a `decode` table over
      atoms or text is not proved; `rename` is), floats, `Decimal`, dates, `in` lists of other
      lengths, duplicate literals.
  """

  use ExUnit.Case, async: false
  use Lynx.Case

  @tag timeout: :infinity

  alias AshStrangler.{Eval, Lens}
  alias AshStrangler.Translate.Backward

  # An integer, an atom or a binary that is not `nil`: the values a literal and a column can hold
  # that `Eval.compare/3` orders.
  defp known?(v), do: (is_integer(v) or is_atom(v) or is_binary(v)) and v != nil

  # The comparison `Translate` holds, as the expression the evaluator runs.
  defp cmp(name, left, right),
    do: %Ash.Query.Call{name: name, args: [left, right], operator?: true, relationship_path: []}

  # Forward substitution: the façade's comparison, with the attribute replaced by its forward
  # expression, evaluated on a source row.
  defp orig(lens, name, literal, row),
    do: Eval.forward(%{lens | forward: cmp(name, lens.forward, literal)}, row, now: 0)

  # The backward rewrite: the source column compared with the encoded literal, evaluated on the
  # same row. `:no_rewrite` when `Backward.plan/3` declines.
  defp rewritten(lens, name, literal, row) do
    case Backward.plan(lens, name, literal) do
      {:ok, column, encoded} ->
        Eval.forward(
          %{
            lens
            | forward:
                cmp(name, %Ash.Query.Ref{attribute: column, relationship_path: []}, encoded)
          },
          row,
          now: 0
        )

      :error ->
        :no_rewrite
    end
  end

  # `left op right` over the truth values `true`, `false` and `NULL`, evaluated by the real
  # evaluator, as a façade filter `and`/`or` node is.
  defp junction(op, left, right) do
    lens = Lens.rename_lens(%AshStrangler.Map{attribute: :a, from: :c})

    Eval.forward(
      %{lens | forward: %Ash.Query.BooleanExpression{op: op, left: left, right: right}},
      %{},
      now: 0
    )
  end

  # The legacy value a decode over `[{l1, m1}, {l2, m2}]` writes for the modern value `v`.
  defp legacy(v, m1, l1, l2), do: if(v === m1, do: l1, else: l2)

  laws "translate backward",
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
    cutoff AshStrangler.Info
    cutoff AshStrangler.Sql.Printer
    cutoff AshStrangler.Expr
    cutoff Elixir.Ash.Resource.Info
    cutoff Elixir.Spark

    postlude(["postlude_lens_common", "postlude_lens_decode", "postlude_scalar", "postlude_lens_round_trip", "postlude_translate"])

    law(rename_exact(v1, v2, x),
      requires: known?(v1) and known?(v2) and (x == nil or known?(x)),
      ensures: case Lens.rename_lens(%AshStrangler.Map{attribute: :a, from: :c}) do
        lens ->
          Lens.classify(lens) == {:identity, invertible: :yes} and
            Backward.plan(lens, :==, v1) === {:ok, :c, v1} and
            Backward.plan(lens, :!=, v1) === {:ok, :c, v1} and
            Backward.plan(lens, :in, [v1, v2]) === {:ok, :c, [v1, v2]} and
            orig(lens, :==, v1, %{c: x}) == rewritten(lens, :==, v1, %{c: x}) and
            orig(lens, :!=, v1, %{c: x}) == rewritten(lens, :!=, v1, %{c: x}) and
            orig(lens, :in, [v1, v2], %{c: x}) == rewritten(lens, :in, [v1, v2], %{c: x})
      end,
      proof: ~LEAN"""
      exact ⟨14, fun depth hd => by
        obtain ⟨d, rfl⟩ : ∃ d, depth = d + 14 := ⟨depth - 14, by omega⟩
        rw [«rename_exact:requires/3»] at requires
        obtain ⟨r12, rx⟩ := Elixir.AshStrangler.Scalar.andAlso_true_b _ _ _ requires
        obtain ⟨rv1, rv2⟩ := Elixir.AshStrangler.Scalar.andAlso_true_b _ _ _ r12
        obtain ⟨h1S, h1n⟩ := Elixir.AshStrangler.TranslateRT.known_of_T _ rv1
        obtain ⟨h2S, h2n⟩ := Elixir.AshStrangler.TranslateRT.known_of_T _ rv2
        have hxS : Elixir.AshStrangler.Scalar.Sc x := by
          rcases Elixir.AshStrangler.LensRT.orElse_true _ _ rx with h | ⟨_, h⟩
          · have hx : x = Lynx.Term.atom "nil" := by
              rw [Elixir.AshStrangler.Scalar.eq_nil x] at h
              refine Classical.byContradiction fun hne => ?_
              simp [hne, Lynx.Term.true] at h
            subst hx
            exact Or.inr (Or.inl ⟨"nil", rfl⟩)
          · exact (Elixir.AshStrangler.TranslateRT.known_of_T _ h).1
        obtain ⟨r1, o1, w1⟩ := Elixir.AshStrangler.TranslateRT.ren_agree_cmp d "==" (Or.inl rfl) x v1 hxS h1S h1n
        obtain ⟨r2, o2, w2⟩ := Elixir.AshStrangler.TranslateRT.ren_agree_cmp d "!=" (Or.inr rfl) x v1 hxS h1S h1n
        obtain ⟨r3, o3, w3⟩ := Elixir.AshStrangler.TranslateRT.ren_agree_in d x v1 v2 hxS h1S h1n h2S h2n
        simp only [Lynx.apply, «rename_exact:ensures/3»]
        simp only [Elixir.AshStrangler.LensRT.ren_lens_eq, bind, Except.bind, pure, Except.pure]
        simp only [Elixir.AshStrangler.TranslateRT.plan_ren2 d v1 v2 h1S h1n h2S h2n]
        simp [Elixir.AshStrangler.LensRT.ren_lens_eq, Elixir.AshStrangler.LensRT.ren_classify, Elixir.AshStrangler.TranslateRT.plan_ren1 d "==" (Or.inl rfl) v1 h1S h1n, Elixir.AshStrangler.TranslateRT.plan_ren1 d "!=" (Or.inr rfl) v1 h1S h1n, o1, w1, o2, w2, o3, w3, Lynx.Except.andAlso]
        ⟩
      """
    )

    law(negate_exact(v1, v2, x),
      requires: is_boolean(v1) and is_boolean(v2) and (is_boolean(x) or x == nil),
      ensures: case Lens.negate_lens(%AshStrangler.Negate{attribute: :a, from: :c}) do
        lens ->
          Lens.classify(lens) == {:transformation, invertible: :yes} and
            Backward.plan(lens, :==, v1) == {:ok, :c, not v1} and
            Backward.plan(lens, :!=, v1) == {:ok, :c, not v1} and
            Backward.plan(lens, :in, [v1, v2]) == {:ok, :c, [not v1, not v2]} and
            orig(lens, :==, v1, %{c: x}) == rewritten(lens, :==, v1, %{c: x}) and
            orig(lens, :!=, v1, %{c: x}) == rewritten(lens, :!=, v1, %{c: x}) and
            orig(lens, :in, [v1, v2], %{c: x}) == rewritten(lens, :in, [v1, v2], %{c: x})
      end,
      proof: ~LEAN"""
      exact ⟨14, fun depth hd => by
        obtain ⟨d, rfl⟩ : ∃ d, depth = d + 14 := ⟨depth - 14, by omega⟩
        rw [«negate_exact:requires/3»] at requires
        obtain ⟨r1, rx⟩ := Elixir.AshStrangler.LensRT.andAlso_true _ _ requires
        obtain ⟨rv1, rv2⟩ := Elixir.AshStrangler.LensRT.andAlso_true _ _ r1
        obtain ⟨s1, hv1, hs1⟩ : ∃ s, v1 = Lynx.Term.atom s ∧ (s = "true" ∨ s = "false") := by rcases Elixir.AshStrangler.TranslateRT.isbool_of _ rv1 with rfl | rfl <;> exact ⟨_, rfl, by simp⟩
        obtain ⟨s2, hv2, hs2⟩ : ∃ s, v2 = Lynx.Term.atom s ∧ (s = "true" ∨ s = "false") := by rcases Elixir.AshStrangler.TranslateRT.isbool_of _ rv2 with rfl | rfl <;> exact ⟨_, rfl, by simp⟩
        obtain ⟨xs, hxx, hxs⟩ := Elixir.AshStrangler.TranslateRT.boolnil_of _ rx
        subst hv1 hv2 hxx
        obtain ⟨r1, o1, w1⟩ := Elixir.AshStrangler.TranslateRT.neg_agree_cmp d "==" (Or.inl rfl) xs s1 hxs hs1
        obtain ⟨r2, o2, w2⟩ := Elixir.AshStrangler.TranslateRT.neg_agree_cmp d "!=" (Or.inr rfl) xs s1 hxs hs1
        obtain ⟨r3, o3, w3⟩ := Elixir.AshStrangler.TranslateRT.neg_agree_in d xs s1 s2 hxs hs1 hs2
        simp only [Lynx.apply, «negate_exact:ensures/3»]
        simp only [Elixir.AshStrangler.LensRT.neg_lens_eq, bind, Except.bind, pure, Except.pure]
        simp only [Elixir.AshStrangler.TranslateRT.plan_neg1 d "==" (Or.inl rfl) s1 hs1, Elixir.AshStrangler.TranslateRT.plan_neg1 d "!=" (Or.inr rfl) s1 hs1, Elixir.AshStrangler.TranslateRT.plan_neg2 d s1 s2 hs1 hs2, Elixir.AshStrangler.TranslateRT.not_atom s1 hs1, Elixir.AshStrangler.TranslateRT.not_atom s2 hs2]
        simp [Elixir.AshStrangler.LensRT.neg_classify, o1, w1, o2, w2, o3, w3, Lynx.Except.andAlso]
        ⟩
      """
    )

    law(decode_exact(l1, l2, m1, m2, v1, v2, x),
      requires: is_integer(l1) and is_integer(l2) and is_integer(m1) and is_integer(m2) and l1 != l2 and m1 != m2 and (v1 === m1 or v1 === m2) and (v2 === m1 or v2 === m2) and (x === l1 or x === l2 or x == nil),
      ensures: case Lens.decode_lens(%AshStrangler.Decode{attribute: :a, from: :c, values: [{l1, m1}, {l2, m2}]}, [{l1, m1}, {l2, m2}]) do
        lens ->
          Lens.classify(lens) == {:transformation, invertible: :yes} and
            Backward.plan(lens, :==, v1) == {:ok, :c, legacy(v1, m1, l1, l2)} and
            Backward.plan(lens, :!=, v1) == :error and
            Backward.plan(lens, :in, [v1, v2]) == {:ok, :c, [legacy(v1, m1, l1, l2), legacy(v2, m1, l1, l2)]} and
            orig(lens, :==, v1, %{c: x}) == rewritten(lens, :==, v1, %{c: x}) and
            orig(lens, :in, [v1, v2], %{c: x}) == rewritten(lens, :in, [v1, v2], %{c: x})
      end,
      proof: ~LEAN"""
      exact ⟨14, fun depth hd => by
        obtain ⟨d, rfl⟩ : ∃ d, depth = d + 14 := ⟨depth - 14, by omega⟩
        rw [«decode_exact:requires/7»] at requires
        obtain ⟨r1, rx⟩ := Elixir.AshStrangler.LensRT.andAlso_true _ _ requires
        obtain ⟨r2, rv2⟩ := Elixir.AshStrangler.LensRT.andAlso_true _ _ r1
        obtain ⟨r3, rv1⟩ := Elixir.AshStrangler.LensRT.andAlso_true _ _ r2
        obtain ⟨r4, rne2⟩ := Elixir.AshStrangler.LensRT.andAlso_true _ _ r3
        obtain ⟨r5, rne1⟩ := Elixir.AshStrangler.LensRT.andAlso_true _ _ r4
        obtain ⟨r6, rm2⟩ := Elixir.AshStrangler.LensRT.andAlso_true _ _ r5
        obtain ⟨r7, rm1⟩ := Elixir.AshStrangler.LensRT.andAlso_true _ _ r6
        obtain ⟨rl1, rl2⟩ := Elixir.AshStrangler.LensRT.andAlso_true _ _ r7
        obtain ⟨l1, rfl⟩ := Elixir.AshStrangler.LensRT.isint_of _ rl1
        obtain ⟨l2, rfl⟩ := Elixir.AshStrangler.LensRT.isint_of _ rl2
        obtain ⟨m1, rfl⟩ := Elixir.AshStrangler.LensRT.isint_of _ rm1
        obtain ⟨m2, rfl⟩ := Elixir.AshStrangler.LensRT.isint_of _ rm2
        have hl := Elixir.AshStrangler.LensRT.ne_of _ _ rne1
        have hm := Elixir.AshStrangler.LensRT.ne_of _ _ rne2
        obtain ⟨a, rfl, ha⟩ := Elixir.AshStrangler.TranslateRT.or2_int_of _ _ _ rv1
        obtain ⟨b, rfl, hb⟩ := Elixir.AshStrangler.TranslateRT.or2_int_of _ _ _ rv2
        have hx := Elixir.AshStrangler.LensRT.dec3_of _ l1 l2 rx
        obtain ⟨r1, o1, w1⟩ := Elixir.AshStrangler.TranslateRT.dec_agree_cmp d l1 l2 m1 m2 hm hl "==" rfl _ hx a ha
        obtain ⟨r3, o3, w3⟩ := Elixir.AshStrangler.TranslateRT.dec_agree_in d l1 l2 m1 m2 hm hl _ hx a b ha hb
        have pa : Elixir.AshStrangler.Translate.Backward.«plan/3» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 14)) (Elixir.AshStrangler.LensRT.decL l1 l2 m1 m2) (Lynx.Term.atom "==") (Lynx.Term.integer a) = .ok (Lynx.Term.tuple #[Lynx.Term.atom "ok", Lynx.Term.atom "c", Lynx.Term.integer (if a = m1 then l1 else l2)]) := by rcases ha with rfl | rfl <;> simp [Elixir.AshStrangler.TranslateRT.plan_dec_m1, Elixir.AshStrangler.TranslateRT.plan_dec_m2, hm, hm.symm, hl, hl.symm]
        simp only [Lynx.apply, «decode_exact:ensures/7»]
        simp only [bind, Except.bind, pure, Except.pure]
        rw [Elixir.AshStrangler.TranslateRT.dec_lens_eq14 d l1 l2 m1 m2]
        simp only [bind, Except.bind, pure, Except.pure]
        simp only [pa, Elixir.AshStrangler.TranslateRT.plan_dec_ne d l1 l2 m1 m2 (Lynx.Term.integer a), Elixir.AshStrangler.TranslateRT.plan_dec_list d l1 l2 m1 m2 a b hm ha hb hl]
        by_cases hA : a = m1 <;> by_cases hB : b = m1 <;> simp_all [«legacy/4», Elixir.AshStrangler.LensRT.dec_classify, Lynx.Except.andAlso]
        ⟩
      """
    )

    law(decode_match_set(l1, l2, m1, m2, v1, v2, x),
      requires: is_integer(l1) and is_integer(l2) and is_integer(m1) and is_integer(m2) and l1 != l2 and m1 != m2 and (v1 === m1 or v1 === m2) and (v2 === m1 or v2 === m2) and (is_integer(x) or x == nil),
      ensures: case Lens.decode_lens(%AshStrangler.Decode{attribute: :a, from: :c, values: [{l1, m1}, {l2, m2}]}, [{l1, m1}, {l2, m2}]) do
        lens ->
          (orig(lens, :==, v1, %{c: x}) == true) == (rewritten(lens, :==, v1, %{c: x}) == true) and
            (orig(lens, :in, [v1, v2], %{c: x}) == true) ==
              (rewritten(lens, :in, [v1, v2], %{c: x}) == true)
      end,
      proof: ~LEAN"""
      exact ⟨14, fun depth hd => by
        obtain ⟨d, rfl⟩ : ∃ d, depth = d + 14 := ⟨depth - 14, by omega⟩
        rw [«decode_match_set:requires/7»] at requires
        obtain ⟨r1, rx⟩ := Elixir.AshStrangler.LensRT.andAlso_true _ _ requires
        obtain ⟨r2, rv2⟩ := Elixir.AshStrangler.LensRT.andAlso_true _ _ r1
        obtain ⟨r3, rv1⟩ := Elixir.AshStrangler.LensRT.andAlso_true _ _ r2
        obtain ⟨r4, rne2⟩ := Elixir.AshStrangler.LensRT.andAlso_true _ _ r3
        obtain ⟨r5, rne1⟩ := Elixir.AshStrangler.LensRT.andAlso_true _ _ r4
        obtain ⟨r6, rm2⟩ := Elixir.AshStrangler.LensRT.andAlso_true _ _ r5
        obtain ⟨r7, rm1⟩ := Elixir.AshStrangler.LensRT.andAlso_true _ _ r6
        obtain ⟨rl1, rl2⟩ := Elixir.AshStrangler.LensRT.andAlso_true _ _ r7
        obtain ⟨l1, rfl⟩ := Elixir.AshStrangler.LensRT.isint_of _ rl1
        obtain ⟨l2, rfl⟩ := Elixir.AshStrangler.LensRT.isint_of _ rl2
        obtain ⟨m1, rfl⟩ := Elixir.AshStrangler.LensRT.isint_of _ rm1
        obtain ⟨m2, rfl⟩ := Elixir.AshStrangler.LensRT.isint_of _ rm2
        have hl := Elixir.AshStrangler.LensRT.ne_of _ _ rne1
        have hm := Elixir.AshStrangler.LensRT.ne_of _ _ rne2
        obtain ⟨a, rfl, ha⟩ := Elixir.AshStrangler.TranslateRT.or2_int_of _ _ _ rv1
        obtain ⟨b, rfl, hb⟩ := Elixir.AshStrangler.TranslateRT.or2_int_of _ _ _ rv2
        have hx := Elixir.AshStrangler.LensRT.intnil_of _ rx
        obtain ⟨p1, q1, i1, j1, k1⟩ := Elixir.AshStrangler.TranslateRT.dec_match_glue_eq d l1 l2 m1 m2 hm hl _ hx a ha
        obtain ⟨p2, q2, i2, j2, k2⟩ := Elixir.AshStrangler.TranslateRT.dec_match_glue_in d l1 l2 m1 m2 hm hl _ hx a b ha hb
        simp only [Lynx.apply, «decode_match_set:ensures/7»]
        simp only [bind, Except.bind, pure, Except.pure]
        rw [Elixir.AshStrangler.TranslateRT.dec_lens_eq14 d l1 l2 m1 m2]
        simp only [bind, Except.bind, pure, Except.pure]
        simp only [i1, j1, i2, j2]
        by_cases c1 : p1 = Lynx.Term.atom "true"
        · have c1' : q1 = Lynx.Term.atom "true" := k1.mp c1
          by_cases c2 : p2 = Lynx.Term.atom "true"
          · have c2' : q2 = Lynx.Term.atom "true" := k2.mp c2
            simp [c1, c1', c2, c2', Lynx.Except.andAlso]
          · have c2' : q2 ≠ Lynx.Term.atom "true" := fun h => c2 (k2.mpr h)
            simp [c1, c1', Elixir.AshStrangler.TranslateRT.eq_true_false _ c2, Elixir.AshStrangler.TranslateRT.eq_true_false _ c2', Lynx.Except.andAlso]
        · have c1' : q1 ≠ Lynx.Term.atom "true" := fun h => c1 (k1.mpr h)
          by_cases c2 : p2 = Lynx.Term.atom "true"
          · have c2' : q2 = Lynx.Term.atom "true" := k2.mp c2
            simp [Elixir.AshStrangler.TranslateRT.eq_true_false _ c1, Elixir.AshStrangler.TranslateRT.eq_true_false _ c1', c2, c2', Lynx.Except.andAlso]
          · have c2' : q2 ≠ Lynx.Term.atom "true" := fun h => c2 (k2.mpr h)
            simp [Elixir.AshStrangler.TranslateRT.eq_true_false _ c1, Elixir.AshStrangler.TranslateRT.eq_true_false _ c1', Elixir.AshStrangler.TranslateRT.eq_true_false _ c2, Elixir.AshStrangler.TranslateRT.eq_true_false _ c2', Lynx.Except.andAlso]
        ⟩
      """
    )

    law(decode_unencodable(l1, l2, m1, m2, v),
      requires: is_integer(l1) and is_integer(l2) and is_integer(m1) and is_integer(m2) and l1 != l2 and m1 != m2 and is_integer(v) and v != m1 and v != m2,
      ensures: case Lens.decode_lens(%AshStrangler.Decode{attribute: :a, from: :c, values: [{l1, m1}, {l2, m2}]}, [{l1, m1}, {l2, m2}]) do
        lens ->
          Backward.plan(lens, :==, v) == :error and Backward.plan(lens, :in, [m1, v]) == :error and
            Backward.plan(lens, :in, [v, m2]) == :error
      end,
      proof: ~LEAN"""
      exact ⟨14, fun depth hd => by
        obtain ⟨d, rfl⟩ : ∃ d, depth = d + 14 := ⟨depth - 14, by omega⟩
        rw [«decode_unencodable:requires/5»] at requires
        obtain ⟨r1, rne4⟩ := Elixir.AshStrangler.LensRT.andAlso_true _ _ requires
        obtain ⟨r2, rne3⟩ := Elixir.AshStrangler.LensRT.andAlso_true _ _ r1
        obtain ⟨r3, rvv⟩ := Elixir.AshStrangler.LensRT.andAlso_true _ _ r2
        obtain ⟨r4, rne2⟩ := Elixir.AshStrangler.LensRT.andAlso_true _ _ r3
        obtain ⟨r5, rne1⟩ := Elixir.AshStrangler.LensRT.andAlso_true _ _ r4
        obtain ⟨r6, rm2⟩ := Elixir.AshStrangler.LensRT.andAlso_true _ _ r5
        obtain ⟨r7, rm1⟩ := Elixir.AshStrangler.LensRT.andAlso_true _ _ r6
        obtain ⟨rl1, rl2⟩ := Elixir.AshStrangler.LensRT.andAlso_true _ _ r7
        obtain ⟨l1, rfl⟩ := Elixir.AshStrangler.LensRT.isint_of _ rl1
        obtain ⟨l2, rfl⟩ := Elixir.AshStrangler.LensRT.isint_of _ rl2
        obtain ⟨m1, rfl⟩ := Elixir.AshStrangler.LensRT.isint_of _ rm1
        obtain ⟨m2, rfl⟩ := Elixir.AshStrangler.LensRT.isint_of _ rm2
        obtain ⟨w, rfl⟩ := Elixir.AshStrangler.LensRT.isint_of _ rvv
        have h1 := Elixir.AshStrangler.LensRT.ne_of _ _ rne3
        have h2 := Elixir.AshStrangler.LensRT.ne_of _ _ rne4
        have hm := Elixir.AshStrangler.LensRT.ne_of _ _ rne2
        have hl := Elixir.AshStrangler.LensRT.ne_of _ _ rne1
        simp only [Lynx.apply, «decode_unencodable:ensures/5»]
        simp only [bind, Except.bind, pure, Except.pure]
        rw [Elixir.AshStrangler.TranslateRT.dec_lens_eq14 d l1 l2 m1 m2]
        simp only [bind, Except.bind, pure, Except.pure]
        simp only [Elixir.AshStrangler.TranslateRT.plan_dec_o d l1 l2 m1 m2 w h1 h2 hm hl, Elixir.AshStrangler.TranslateRT.plan_dec_o_l d l1 l2 m1 m2 w h1 h2 hm hl, Elixir.AshStrangler.TranslateRT.plan_dec_o_r d l1 l2 m1 m2 w h1 h2 hm hl]
        simp [Lynx.Except.andAlso]
        ⟩
      """
    )

    law(decode_many_to_one_never_rewritten(l1, l2, m, v),
      requires: is_integer(l1) and is_integer(l2) and is_integer(m) and l1 != l2 and v === m,
      ensures: case Lens.decode_lens(%AshStrangler.Decode{attribute: :a, from: :c, values: [{l1, m}, {l2, m}]}, [{l1, m}, {l2, m}]) do
        lens ->
          Backward.plan(lens, :==, v) == :error and Backward.plan(lens, :!=, v) == :error and
            Backward.plan(lens, :in, [v, v]) == :error
      end,
      proof: ~LEAN"""
      exact ⟨14, fun depth hd => by
        obtain ⟨d, rfl⟩ : ∃ d, depth = d + 14 := ⟨depth - 14, by omega⟩
        rw [«decode_many_to_one_never_rewritten:requires/4»] at requires
        obtain ⟨r1, rv⟩ := Elixir.AshStrangler.LensRT.andAlso_true _ _ requires
        obtain ⟨r2, rne⟩ := Elixir.AshStrangler.LensRT.andAlso_true _ _ r1
        obtain ⟨r3, rm⟩ := Elixir.AshStrangler.LensRT.andAlso_true _ _ r2
        obtain ⟨rl1, rl2⟩ := Elixir.AshStrangler.LensRT.andAlso_true _ _ r3
        obtain ⟨l1, rfl⟩ := Elixir.AshStrangler.LensRT.isint_of _ rl1
        obtain ⟨l2, rfl⟩ := Elixir.AshStrangler.LensRT.isint_of _ rl2
        obtain ⟨m, rfl⟩ := Elixir.AshStrangler.LensRT.isint_of _ rm
        have hv := Elixir.AshStrangler.LensRT.seq_of _ _ rv
        subst hv
        simp only [Lynx.apply, «decode_many_to_one_never_rewritten:ensures/4»]
        simp only [bind, Except.bind, pure, Except.pure]
        rw [Elixir.AshStrangler.TranslateRT.dec_lens_eq14 d l1 l2 m m]
        simp only [bind, Except.bind, pure, Except.pure]
        simp only [Elixir.AshStrangler.TranslateRT.plan_dec_many d l1 l2 m "==" (Or.inl rfl), Elixir.AshStrangler.TranslateRT.plan_dec_ne d l1 l2 m m, Elixir.AshStrangler.TranslateRT.plan_dec_many d l1 l2 m "in" (Or.inr rfl)]
        simp [Lynx.Except.andAlso]
        ⟩
      """
    )

    law(and_or_keep_selection(a, a2, b, b2),
      requires: (is_boolean(a) or a == nil) and (is_boolean(a2) or a2 == nil) and (is_boolean(b) or b == nil) and (is_boolean(b2) or b2 == nil) and (a == true) == (a2 == true) and (b == true) == (b2 == true),
      ensures: (junction(:and, a, b) == true) == (junction(:and, a2, b2) == true) and
          (junction(:or, a, b) == true) == (junction(:or, a2, b2) == true),
      proof: ~LEAN"""
      exact ⟨14, fun depth hd => by
        obtain ⟨d, rfl⟩ : ∃ d, depth = d + 14 := ⟨depth - 14, by omega⟩
        rw [«and_or_keep_selection:requires/4»] at requires
        obtain ⟨r1, re2⟩ := Elixir.AshStrangler.LensRT.andAlso_true _ _ requires
        obtain ⟨r2, re1⟩ := Elixir.AshStrangler.LensRT.andAlso_true _ _ r1
        obtain ⟨r3, rb2⟩ := Elixir.AshStrangler.LensRT.andAlso_true _ _ r2
        obtain ⟨r4, rb⟩ := Elixir.AshStrangler.LensRT.andAlso_true _ _ r3
        obtain ⟨ra, ra2⟩ := Elixir.AshStrangler.LensRT.andAlso_true _ _ r4
        obtain ⟨xa, rfl, hxa⟩ := Elixir.AshStrangler.TranslateRT.boolnil_of _ ra
        obtain ⟨xa2, rfl, hxa2⟩ := Elixir.AshStrangler.TranslateRT.boolnil_of _ ra2
        obtain ⟨xb, rfl, hxb⟩ := Elixir.AshStrangler.TranslateRT.boolnil_of _ rb
        obtain ⟨xb2, rfl, hxb2⟩ := Elixir.AshStrangler.TranslateRT.boolnil_of _ rb2
        simp only [Lynx.apply, «and_or_keep_selection:ensures/4»]
        simp only [bind, Except.bind, pure, Except.pure]
        rcases hxa with rfl | rfl | rfl <;> rcases hxa2 with rfl | rfl | rfl <;> rcases hxb with rfl | rfl | rfl <;> rcases hxb2 with rfl | rfl | rfl <;>
          simp_all [Erlang.erlang.«==/2», Elixir.AshStrangler.TranslateRT.junction_and d, Elixir.AshStrangler.TranslateRT.junction_or d, Elixir.AshStrangler.TranslateRT.and3S, Elixir.AshStrangler.TranslateRT.or3S, Lynx.Except.andAlso]
        ⟩
      """
    )

    law(nil_never_rewritten(v, b, l1, l2, m1, m2),
      requires: is_integer(v) and is_boolean(b) and is_integer(l1) and is_integer(l2) and is_integer(m1) and is_integer(m2) and l1 != l2 and m1 != m2,
      ensures: case {Lens.rename_lens(%AshStrangler.Map{attribute: :a, from: :c}),
                     Lens.negate_lens(%AshStrangler.Negate{attribute: :a, from: :c}),
                     Lens.decode_lens(%AshStrangler.Decode{attribute: :a, from: :c, values: [{l1, m1}, {l2, m2}]}, [{l1, m1}, {l2, m2}])} do
        {rename, negate, decode} ->
          Backward.plan(rename, :==, nil) == :error and Backward.plan(rename, :in, [v, nil]) == :error and
            Backward.plan(negate, :==, nil) == :error and Backward.plan(negate, :in, [b, nil]) == :error and
            Backward.plan(decode, :==, nil) == :error and Backward.plan(decode, :in, [m1, nil]) == :error
      end,
      proof: ~LEAN"""
      exact ⟨14, fun depth hd => by
        obtain ⟨d, rfl⟩ : ∃ d, depth = d + 14 := ⟨depth - 14, by omega⟩
        rw [«nil_never_rewritten:requires/6»] at requires
        obtain ⟨r1, rne2⟩ := Elixir.AshStrangler.LensRT.andAlso_true _ _ requires
        obtain ⟨r2, rne1⟩ := Elixir.AshStrangler.LensRT.andAlso_true _ _ r1
        obtain ⟨r3, rm2⟩ := Elixir.AshStrangler.LensRT.andAlso_true _ _ r2
        obtain ⟨r4, rm1⟩ := Elixir.AshStrangler.LensRT.andAlso_true _ _ r3
        obtain ⟨r5, rl2⟩ := Elixir.AshStrangler.LensRT.andAlso_true _ _ r4
        obtain ⟨r6, rl1⟩ := Elixir.AshStrangler.LensRT.andAlso_true _ _ r5
        obtain ⟨rv, rb⟩ := Elixir.AshStrangler.LensRT.andAlso_true _ _ r6
        obtain ⟨vv, rfl⟩ := Elixir.AshStrangler.LensRT.isint_of _ rv
        obtain ⟨s, hb, hs⟩ : ∃ s, b = Lynx.Term.atom s ∧ (s = "true" ∨ s = "false") := by rcases Elixir.AshStrangler.TranslateRT.isbool_of _ rb with rfl | rfl <;> exact ⟨_, rfl, by simp⟩
        subst hb
        obtain ⟨l1, rfl⟩ := Elixir.AshStrangler.LensRT.isint_of _ rl1
        obtain ⟨l2, rfl⟩ := Elixir.AshStrangler.LensRT.isint_of _ rl2
        obtain ⟨m1, rfl⟩ := Elixir.AshStrangler.LensRT.isint_of _ rm1
        obtain ⟨m2, rfl⟩ := Elixir.AshStrangler.LensRT.isint_of _ rm2
        obtain ⟨p1, p2, p3⟩ := Elixir.AshStrangler.TranslateRT.plan_nil d
        have hm := Elixir.AshStrangler.LensRT.ne_of _ _ rne2
        have hl := Elixir.AshStrangler.LensRT.ne_of _ _ rne1
        obtain ⟨q1, q2, q3⟩ := Elixir.AshStrangler.TranslateRT.plan_nil_list d vv s hs l1 l2 m1 m2 hm hl
        simp only [Lynx.apply, «nil_never_rewritten:ensures/6»]
        simp only [Elixir.AshStrangler.LensRT.ren_lens_eq, Elixir.AshStrangler.LensRT.neg_lens_eq, bind, Except.bind, pure, Except.pure]
        rw [Elixir.AshStrangler.TranslateRT.dec_lens_eq14 d l1 l2 m1 m2]
        simp only [bind, Except.bind, pure, Except.pure]
        simp only [p1, p2, p3 l1 l2 m1 m2 hm hl, q1, q2, q3]
        simp [Lynx.Except.andAlso]
        ⟩
      """
    )

    law(inexact_never_rewritten(m, k, v, d),
      requires: is_integer(m) and m != 0 and is_integer(k) and is_integer(v) and is_integer(d),
      ensures: case {Lens.affine_lens(%AshStrangler.Affine{attribute: :a, from: :c, multiply: m, add: k}),
                     Lens.coalesce_lens(%AshStrangler.Coalesce{attribute: :a, from: :c, default: d})} do
        {affine, coalesce} ->
          Backward.plan(affine, :==, v) == :error and Backward.plan(affine, :in, [v]) == :error and
            Backward.plan(coalesce, :==, v) == :error and Backward.plan(coalesce, :in, [v]) == :error
      end,
      proof: ~LEAN"""
      exact ⟨14, fun depth hd => by
        obtain ⟨d, rfl⟩ : ∃ d, depth = d + 14 := ⟨depth - 14, by omega⟩
        rw [«inexact_never_rewritten:requires/4»] at requires
        obtain ⟨r1, rd⟩ := Elixir.AshStrangler.LensRT.andAlso_true _ _ requires
        obtain ⟨r2, rv⟩ := Elixir.AshStrangler.LensRT.andAlso_true _ _ r1
        obtain ⟨r3, rk⟩ := Elixir.AshStrangler.LensRT.andAlso_true _ _ r2
        obtain ⟨rm, rm0⟩ := Elixir.AshStrangler.LensRT.andAlso_true _ _ r3
        obtain ⟨mm, rfl⟩ := Elixir.AshStrangler.LensRT.isint_of _ rm
        obtain ⟨kk, rfl⟩ := Elixir.AshStrangler.LensRT.isint_of _ rk
        obtain ⟨vv, rfl⟩ := Elixir.AshStrangler.LensRT.isint_of _ rv
        obtain ⟨dd, rfl⟩ := Elixir.AshStrangler.LensRT.isint_of _ rd
        simp only [Lynx.apply, «inexact_never_rewritten:ensures/4»]
        simp only [Elixir.AshStrangler.LensRT.aff_lens_eq, Elixir.AshStrangler.TranslateRT.coal_lens_eq, bind, Except.bind, pure, Except.pure]
        simp only [Elixir.AshStrangler.TranslateRT.plan_affL, Elixir.AshStrangler.TranslateRT.plan_coalL]
        simp [Lynx.Except.andAlso]
        ⟩
      """
    )
  end
end

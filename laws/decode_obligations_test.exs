# SPDX-FileCopyrightText: 2026 Luke Galea
#
# SPDX-License-Identifier: MIT

defmodule AshStrangler.Laws.DecodeObligationsTest do
  @moduledoc """
  What is proven: the three checks `AshStrangler.Obligations` makes on a `decode` table, and that
  a table the checks accept round-trips. Each law calls `Obligations.decode_verdict/3` (the
  checks over plain data: the table as `{legacy, modern}` pairs and the two domains, each a list
  or `nil`) and `Obligations.decode_errors?/1` (whether a verdict is one the verifiers refuse
  on), for a two-entry integer table `[{l1, m1}, {l2, m2}]` with `l1 != l2` (a map has distinct
  keys) and two-value domains `[d1, d2]` and `[e1, e2]`. Values compare with `===`.

    * `put_get_ok_iff_injective`: `PutGet` holds exactly when `m1 != m2`; otherwise it reports the
      one collision, `{m1, [l1, l2]}`.
    * `get_total_exact`: `GetTotal` holds exactly when every legacy domain value is a key;
      otherwise it lists the values that are not, in domain order.
    * `put_total_exact`: the same for the attribute's domain and the table's modern values.
    * `unbounded_domains`: a `nil` legacy domain is `:unbounded` and not an error (it is
      measured against the data by `mix ash_strangler.check`); a `nil` attribute domain is
      `:unbounded` and an error.
    * `accepted_table_round_trips`: if `decode_errors?` is false for the table and both domains,
      then the lens `Lens.decode_lens/2` builds from the same table is `{:transformation,
      invertible: :yes}`, every legacy domain value survives `put(forward(x))`, and every
      attribute domain value survives `forward(put(v))`. These are the hypotheses
      (`m1 != m2`, the domains) of `lens_round_trip_test.exs`' decode laws, discharged by the
      checker instead of assumed.

  How it is proved. `postlude_decode_obligations/DecodeObligations.lean` states what the checks
  compute on this table shape (`covered/2`, `collisions/1`, `decode_verdict/3` and
  `decode_errors?/1`, for every pair of integer domain values), and each law case-splits on which
  domain values are keys. `postlude_lens_decode/LensDecode.lean` is the decode half of the lens
  round-trip lemmas, shared with `lens_round_trip_test.exs` and `translate_backward_test.exs`.

  Not proven:

    * tables or domains of other sizes, and atom and text values: these laws are for two entries,
      two-value domains and integers. `decode_obligations_general_test.exs` states the checks for
      any table and domains, and `lens_decode_general_test.exs` the round trip for any table.
    * numeric `1` against `1.0`.
    * where the domains come from: `constraint_one_of/1`, `integer_range/2` (and its 256 limit),
      the twin's `one_of`, Ash reflection. Measured by `obligations_test.exs`.
    * `type_agreement`, the other obligations (collapse, coalesce, concat, soft reference,
      linearity, `PutNotNull`), the text of a finding, the SQL assertion, and the wiring from
      `Obligations.errors/1` to a compile error in the verifiers.
  """

  use ExUnit.Case, async: false
  use Lynx.Case

  @tag timeout: :infinity

  alias AshStrangler.{Eval, Lens, Obligations}

  laws "decode obligations",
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

    postlude(["postlude_lens_common", "postlude_lens_decode", "postlude_decode_obligations"])

    law(put_get_ok_iff_injective(l1, l2, m1, m2),
      requires: is_integer(l1) and is_integer(l2) and is_integer(m1) and is_integer(m2) and l1 != l2,
      ensures: case Obligations.decode_verdict([{l1, m1}, {l2, m2}], nil, nil) do
        %{put_get: verdict} ->
          if m1 != m2 do
            verdict == :ok
          else
            verdict == {:collisions, [{m1, [l1, l2]}]}
          end
      end,
      proof: ~LEAN"""
      exact ⟨14, fun depth hd => by
        obtain ⟨d, rfl⟩ : ∃ d, depth = d + 14 := ⟨depth - 14, by omega⟩
        rw [«put_get_ok_iff_injective:requires/4»] at requires
        obtain ⟨r1, rne⟩ := Elixir.AshStrangler.LensRT.andAlso_true _ _ requires
        obtain ⟨r2, rm2⟩ := Elixir.AshStrangler.LensRT.andAlso_true _ _ r1
        obtain ⟨r3, rm1⟩ := Elixir.AshStrangler.LensRT.andAlso_true _ _ r2
        obtain ⟨rl1, rl2⟩ := Elixir.AshStrangler.LensRT.andAlso_true _ _ r3
        obtain ⟨l1, rfl⟩ := Elixir.AshStrangler.LensRT.isint_of _ rl1
        obtain ⟨l2, rfl⟩ := Elixir.AshStrangler.LensRT.isint_of _ rl2
        obtain ⟨m1, rfl⟩ := Elixir.AshStrangler.LensRT.isint_of _ rm1
        obtain ⟨m2, rfl⟩ := Elixir.AshStrangler.LensRT.isint_of _ rm2
        have hl := Elixir.AshStrangler.LensRT.ne_of _ _ rne
        have hv := Elixir.AshStrangler.ObligationsRT.dv_eq d l1 l2 m1 m2 none none
        simp only [Elixir.AshStrangler.ObligationsRT.domT] at hv
        by_cases hc : m1 = m2
        · subst hc
          simp [«put_get_ok_iff_injective:ensures/4», hv, Elixir.AshStrangler.ObligationsRT.collT, Lynx.Term.getMapKeys, Erlang.erlang.«==/2», Erlang.erlang.«/=/2»]

        · simp [«put_get_ok_iff_injective:ensures/4», hv, Elixir.AshStrangler.ObligationsRT.collT, hc, Lynx.Term.getMapKeys, Erlang.erlang.«==/2», Erlang.erlang.«/=/2»]

        ⟩
      """)

    law(get_total_exact(l1, l2, m1, m2, d1, d2),
      requires: is_integer(l1) and is_integer(l2) and is_integer(m1) and is_integer(m2) and is_integer(d1) and is_integer(d2) and l1 != l2,
      ensures: case Obligations.decode_verdict([{l1, m1}, {l2, m2}], [d1, d2], nil) do
        %{get_total: verdict} ->
          d1_in = d1 == l1 or d1 == l2
          d2_in = d2 == l1 or d2 == l2

          cond do
            d1_in and d2_in -> verdict == :ok
            d2_in -> verdict == {:missing, [d1]}
            d1_in -> verdict == {:missing, [d2]}
            true -> verdict == {:missing, [d1, d2]}
          end
      end,
      proof: ~LEAN"""
      exact ⟨14, fun depth hd => by
        obtain ⟨d, rfl⟩ : ∃ d, depth = d + 14 := ⟨depth - 14, by omega⟩
        rw [«get_total_exact:requires/6»] at requires
        obtain ⟨r1, rne⟩ := Elixir.AshStrangler.LensRT.andAlso_true _ _ requires
        obtain ⟨r2, rd2⟩ := Elixir.AshStrangler.LensRT.andAlso_true _ _ r1
        obtain ⟨r3, rd1⟩ := Elixir.AshStrangler.LensRT.andAlso_true _ _ r2
        obtain ⟨r4, rm2⟩ := Elixir.AshStrangler.LensRT.andAlso_true _ _ r3
        obtain ⟨r5, rm1⟩ := Elixir.AshStrangler.LensRT.andAlso_true _ _ r4
        obtain ⟨rl1, rl2⟩ := Elixir.AshStrangler.LensRT.andAlso_true _ _ r5
        obtain ⟨l1, rfl⟩ := Elixir.AshStrangler.LensRT.isint_of _ rl1
        obtain ⟨l2, rfl⟩ := Elixir.AshStrangler.LensRT.isint_of _ rl2
        obtain ⟨m1, rfl⟩ := Elixir.AshStrangler.LensRT.isint_of _ rm1
        obtain ⟨m2, rfl⟩ := Elixir.AshStrangler.LensRT.isint_of _ rm2
        obtain ⟨d1, rfl⟩ := Elixir.AshStrangler.LensRT.isint_of _ rd1
        obtain ⟨d2, rfl⟩ := Elixir.AshStrangler.LensRT.isint_of _ rd2
        have hl := Elixir.AshStrangler.LensRT.ne_of _ _ rne
        clear r1 r2 r3 r4 r5 requires rl1 rl2 rm1 rm2 rd1 rd2 rne canonical_l1 canonical_l2 canonical_m1 canonical_m2 canonical_d1 canonical_d2
        have hv := Elixir.AshStrangler.ObligationsRT.dv_eq d l1 l2 m1 m2 (some (d1, d2)) none
        simp only [Elixir.AshStrangler.ObligationsRT.domT] at hv
        simp only [«get_total_exact:ensures/6», Lynx.apply, hv]
        by_cases a1 : d1 = l1 <;> by_cases a2 : d1 = l2 <;> by_cases b1 : d2 = l1 <;> by_cases b2 : d2 = l2 <;>
          first
          | (exfalso; omega)
          | simp [Elixir.AshStrangler.ObligationsRT.covT, hl, Ne.symm hl, a1, a2, b1, b2, Lynx.Term.getMapKeys, Erlang.erlang.«==/2», Erlang.erlang.«/=/2», Lynx.Except.tryWith, Lynx.Except.orElse, Lynx.Except.andAlso, Lynx.Except.guard]
        ⟩
      """)

    law(put_total_exact(l1, l2, m1, m2, e1, e2),
      requires: is_integer(l1) and is_integer(l2) and is_integer(m1) and is_integer(m2) and is_integer(e1) and is_integer(e2) and l1 != l2,
      ensures: case Obligations.decode_verdict([{l1, m1}, {l2, m2}], nil, [e1, e2]) do
        %{put_total: verdict} ->
          e1_in = e1 == m1 or e1 == m2
          e2_in = e2 == m1 or e2 == m2

          cond do
            e1_in and e2_in -> verdict == :ok
            e2_in -> verdict == {:missing, [e1]}
            e1_in -> verdict == {:missing, [e2]}
            true -> verdict == {:missing, [e1, e2]}
          end
      end,
      proof: ~LEAN"""
      exact ⟨14, fun depth hd => by
        obtain ⟨d, rfl⟩ : ∃ d, depth = d + 14 := ⟨depth - 14, by omega⟩
        rw [«put_total_exact:requires/6»] at requires
        obtain ⟨r1, rne⟩ := Elixir.AshStrangler.LensRT.andAlso_true _ _ requires
        obtain ⟨r2, re2⟩ := Elixir.AshStrangler.LensRT.andAlso_true _ _ r1
        obtain ⟨r3, re1⟩ := Elixir.AshStrangler.LensRT.andAlso_true _ _ r2
        obtain ⟨r4, rm2⟩ := Elixir.AshStrangler.LensRT.andAlso_true _ _ r3
        obtain ⟨r5, rm1⟩ := Elixir.AshStrangler.LensRT.andAlso_true _ _ r4
        obtain ⟨rl1, rl2⟩ := Elixir.AshStrangler.LensRT.andAlso_true _ _ r5
        obtain ⟨l1, rfl⟩ := Elixir.AshStrangler.LensRT.isint_of _ rl1
        obtain ⟨l2, rfl⟩ := Elixir.AshStrangler.LensRT.isint_of _ rl2
        obtain ⟨m1, rfl⟩ := Elixir.AshStrangler.LensRT.isint_of _ rm1
        obtain ⟨m2, rfl⟩ := Elixir.AshStrangler.LensRT.isint_of _ rm2
        obtain ⟨e1, rfl⟩ := Elixir.AshStrangler.LensRT.isint_of _ re1
        obtain ⟨e2, rfl⟩ := Elixir.AshStrangler.LensRT.isint_of _ re2
        have hl := Elixir.AshStrangler.LensRT.ne_of _ _ rne
        clear r1 r2 r3 r4 r5 requires rl1 rl2 rm1 rm2 re1 re2 rne canonical_l1 canonical_l2 canonical_m1 canonical_m2 canonical_e1 canonical_e2
        have hv := Elixir.AshStrangler.ObligationsRT.dv_eq d l1 l2 m1 m2 none (some (e1, e2))
        simp only [Elixir.AshStrangler.ObligationsRT.domT] at hv
        simp only [«put_total_exact:ensures/6», Lynx.apply, hv]
        by_cases hm : m1 = m2
        · subst hm
          by_cases a1 : e1 = m1 <;> by_cases b1 : e2 = m1 <;> simp [Elixir.AshStrangler.ObligationsRT.covT, hl, Ne.symm hl, Lynx.Term.getMapKeys, Erlang.erlang.«==/2», Erlang.erlang.«/=/2», Lynx.Except.tryWith, Lynx.Except.orElse, Lynx.Except.andAlso, Lynx.Except.guard, a1, b1]
        · by_cases a1 : e1 = m1 <;> by_cases a2 : e1 = m2 <;> by_cases b1 : e2 = m1 <;> by_cases b2 : e2 = m2 <;>
            first
            | (exfalso; omega)
            | simp [Elixir.AshStrangler.ObligationsRT.covT, hl, Ne.symm hl, Lynx.Term.getMapKeys, Erlang.erlang.«==/2», Erlang.erlang.«/=/2», Lynx.Except.tryWith, Lynx.Except.orElse, Lynx.Except.andAlso, Lynx.Except.guard, hm, Ne.symm hm, a1, a2, b1, b2]
        ⟩
      """)

    law(unbounded_domains(l1, l2, m1, m2),
      requires: is_integer(l1) and is_integer(l2) and is_integer(m1) and is_integer(m2) and l1 != l2 and m1 != m2,
      ensures: (
        legacy_unbounded = Obligations.decode_verdict([{l1, m1}, {l2, m2}], nil, [m1, m2])
        modern_unbounded = Obligations.decode_verdict([{l1, m1}, {l2, m2}], [l1, l2], nil)

        legacy_unbounded.get_total == :unbounded and not Obligations.decode_errors?(legacy_unbounded) and
          modern_unbounded.put_total == :unbounded and Obligations.decode_errors?(modern_unbounded)
      ),
      proof: ~LEAN"""
      exact ⟨14, fun depth hd => by
        obtain ⟨d, rfl⟩ : ∃ d, depth = d + 14 := ⟨depth - 14, by omega⟩
        rw [«unbounded_domains:requires/4»] at requires
        obtain ⟨r1, rne2⟩ := Elixir.AshStrangler.LensRT.andAlso_true _ _ requires
        obtain ⟨r2, rne1⟩ := Elixir.AshStrangler.LensRT.andAlso_true _ _ r1
        obtain ⟨r3, rm2⟩ := Elixir.AshStrangler.LensRT.andAlso_true _ _ r2
        obtain ⟨r4, rm1⟩ := Elixir.AshStrangler.LensRT.andAlso_true _ _ r3
        obtain ⟨rl1, rl2⟩ := Elixir.AshStrangler.LensRT.andAlso_true _ _ r4
        obtain ⟨l1, rfl⟩ := Elixir.AshStrangler.LensRT.isint_of _ rl1
        obtain ⟨l2, rfl⟩ := Elixir.AshStrangler.LensRT.isint_of _ rl2
        obtain ⟨m1, rfl⟩ := Elixir.AshStrangler.LensRT.isint_of _ rm1
        obtain ⟨m2, rfl⟩ := Elixir.AshStrangler.LensRT.isint_of _ rm2
        have hl := Elixir.AshStrangler.LensRT.ne_of _ _ rne1
        have hm := Elixir.AshStrangler.LensRT.ne_of _ _ rne2
        clear r1 r2 r3 r4 requires rl1 rl2 rm1 rm2 rne1 rne2 canonical_l1 canonical_l2 canonical_m1 canonical_m2
        have hv1 := Elixir.AshStrangler.ObligationsRT.dv_eq d l1 l2 m1 m2 none (some (m1, m2))
        have hv2 := Elixir.AshStrangler.ObligationsRT.dv_eq d l1 l2 m1 m2 (some (l1, l2)) none
        have hd1 := Elixir.AshStrangler.ObligationsRT.derr none (some (m1, m2)) l1 l2 m1 m2
        have hd2 := Elixir.AshStrangler.ObligationsRT.derr (some (l1, l2)) none l1 l2 m1 m2
        simp only [Elixir.AshStrangler.ObligationsRT.domT] at hv1 hv2
        simp only [«unbounded_domains:ensures/4», Lynx.apply, hv1, hv2]
        simp only [pure_bind, Except.pure, bind, Except.bind, hd1, hd2]
        simp [Elixir.AshStrangler.ObligationsRT.covT, Elixir.AshStrangler.ObligationsRT.errB, Elixir.AshStrangler.ObligationsRT.inB, hm, Lynx.Term.getMapKeys, Erlang.erlang.«==/2», Erlang.erlang.«/=/2», Erlang.erlang.«not/1», Lynx.Except.tryWith, Lynx.Except.orElse, Lynx.Except.andAlso, Lynx.Except.guard]
        ⟩
      """)

    law(accepted_table_round_trips(l1, l2, m1, m2, d1, d2, e1, e2),
      requires: is_integer(l1) and is_integer(l2) and is_integer(m1) and is_integer(m2) and is_integer(d1) and is_integer(d2) and is_integer(e1) and is_integer(e2) and l1 != l2 and not Obligations.decode_errors?(Obligations.decode_verdict([{l1, m1}, {l2, m2}], [d1, d2], [e1, e2])),
      ensures: case Lens.decode_lens(%AshStrangler.Decode{attribute: :a, from: :c, values: [{l1, m1}, {l2, m2}]}, [{l1, m1}, {l2, m2}]) do
        lens ->
          Lens.classify(lens) == {:transformation, invertible: :yes} and
            Eval.put(lens, %{a: Eval.forward(lens, %{c: d1}, now: 0)}, now: 0) == {:ok, [c: d1]} and
            Eval.put(lens, %{a: Eval.forward(lens, %{c: d2}, now: 0)}, now: 0) == {:ok, [c: d2]} and
            put_get(lens, e1) and put_get(lens, e2)
      end,
      proof: ~LEAN"""
      obtain ⟨b, hb⟩ := requires
      have h := hb (b + 14) (by omega)
      simp only [«accepted_table_round_trips:requires/8», Lynx.apply] at h
      obtain ⟨r1, rblock⟩ := Elixir.AshStrangler.LensRT.andAlso_true _ _ h
      obtain ⟨r2, rne⟩ := Elixir.AshStrangler.LensRT.andAlso_true _ _ r1
      obtain ⟨r3, re2⟩ := Elixir.AshStrangler.LensRT.andAlso_true _ _ r2
      obtain ⟨r4, re1⟩ := Elixir.AshStrangler.LensRT.andAlso_true _ _ r3
      obtain ⟨r5, rd2⟩ := Elixir.AshStrangler.LensRT.andAlso_true _ _ r4
      obtain ⟨r6, rd1⟩ := Elixir.AshStrangler.LensRT.andAlso_true _ _ r5
      obtain ⟨r7, rm2⟩ := Elixir.AshStrangler.LensRT.andAlso_true _ _ r6
      obtain ⟨r8, rm1⟩ := Elixir.AshStrangler.LensRT.andAlso_true _ _ r7
      obtain ⟨rl1, rl2⟩ := Elixir.AshStrangler.LensRT.andAlso_true _ _ r8
      obtain ⟨l1, rfl⟩ := Elixir.AshStrangler.LensRT.isint_of _ rl1
      obtain ⟨l2, rfl⟩ := Elixir.AshStrangler.LensRT.isint_of _ rl2
      obtain ⟨m1, rfl⟩ := Elixir.AshStrangler.LensRT.isint_of _ rm1
      obtain ⟨m2, rfl⟩ := Elixir.AshStrangler.LensRT.isint_of _ rm2
      obtain ⟨d1, rfl⟩ := Elixir.AshStrangler.LensRT.isint_of _ rd1
      obtain ⟨d2, rfl⟩ := Elixir.AshStrangler.LensRT.isint_of _ rd2
      obtain ⟨e1, rfl⟩ := Elixir.AshStrangler.LensRT.isint_of _ re1
      obtain ⟨e2, rfl⟩ := Elixir.AshStrangler.LensRT.isint_of _ re2
      have hl := Elixir.AshStrangler.LensRT.ne_of _ _ rne
      have hv := Elixir.AshStrangler.ObligationsRT.dv_eq b l1 l2 m1 m2 (some (d1, d2)) (some (e1, e2))
      have hd := Elixir.AshStrangler.ObligationsRT.derr (some (d1, d2)) (some (e1, e2)) l1 l2 m1 m2
      simp only [Elixir.AshStrangler.ObligationsRT.domT] at hv
      simp only [hv, pure_bind, Except.pure, bind, Except.bind, hd] at rblock
      have he : Elixir.AshStrangler.ObligationsRT.errB (some (d1, d2)) (some (e1, e2)) l1 l2 m1 m2 = Bool.false := by
        cases hb : Elixir.AshStrangler.ObligationsRT.errB (some (d1, d2)) (some (e1, e2)) l1 l2 m1 m2 <;> simp [hb, Erlang.erlang.«not/1»] at rblock ⊢
      simp [Elixir.AshStrangler.ObligationsRT.errB, Elixir.AshStrangler.ObligationsRT.inB] at he
      obtain ⟨⟨⟨hd1, hd2⟩, he1, he2⟩, hm⟩ := he
      have hd1 : d1 = l1 ∨ d1 = l2 := by by_cases h : d1 = l1 <;> simp_all
      have hd2 : d2 = l1 ∨ d2 = l2 := by by_cases h : d2 = l1 <;> simp_all
      have he1 : e1 = m1 ∨ e1 = m2 := by by_cases h : e1 = m1 <;> simp_all
      have he2 : e2 = m1 ∨ e2 = m2 := by by_cases h : e2 = m1 <;> simp_all
      clear h r1 r2 r3 r4 r5 r6 r7 r8 rl1 rl2 rm1 rm2 rd1 rd2 re1 re2 rne rblock hv hd hb
      exact ⟨14, fun depth hdepth => by
        obtain ⟨d, rfl⟩ : ∃ d, depth = d + 2 + 12 := ⟨depth - 14, by omega⟩
        rcases hd1 with h1 | h1 <;> rcases hd2 with h2 | h2 <;> rcases he1 with h3 | h3 <;> rcases he2 with h4 | h4 <;>
          subst d1 d2 e1 e2 <;>
          simp [«accepted_table_round_trips:ensures/8», «put_get/2», Elixir.AshStrangler.LensRT.dec_lens_eq (d + 2), Elixir.AshStrangler.LensRT.dec_classify, Elixir.AshStrangler.LensRT.dec_fwd_l10 (d + 2), Elixir.AshStrangler.LensRT.dec_fwd_l20 (d + 2) l1 l2 m1 m2 hl, Elixir.AshStrangler.LensRT.dec_put_m10 (d + 2), Elixir.AshStrangler.LensRT.dec_put_m20 (d + 2) l1 l2 m1 m2 hm, Lynx.Except.andAlso]
        ⟩
      """)
  end

  defp put_get(lens, v) do
    case Eval.put(lens, %{a: v}, now: 0) do
      {:ok, [c: y]} -> Eval.forward(lens, %{c: y}, now: 0) == v
      _ -> false
    end
  end
end

# SPDX-FileCopyrightText: 2026 Luke Galea
#
# SPDX-License-Identifier: MIT

defmodule AshStrangler.Laws.LensSemiTest do
  @moduledoc """
  What is proven: the round-trip laws of two `invertible: :semi` combinators, with each declared
  loss stated exactly rather than described. Each law builds the lens with the public constructor
  `Lens.coalesce_lens/1` or `Lens.collapse_lens/2` (the constructors `Lens.of/3` runs for those
  entities) and evaluates it with `Eval.forward/3` (get) and `Eval.put/3` (put), for every value
  in the stated domain. `nil` is SQL `NULL`.

  `coalesce` (`%Coalesce{attribute: :a, from: :c, default: d}`, `d` an integer, an atom or a
  binary that is not `nil`; forward `c || d`, write `NULLIF(a, d)`). Values are compared as the
  evaluator compares them: an atom other than `nil`, `true` and `false` compares as the string it
  names (`norm/1` below), so `:a` and `"a"` are the same value to `NULLIF`. `lens.invertible` is
  `:semi`, and:

    * `coalesce_get_put`: a stored value that is `NULL` or that the evaluator does not equate with
      `d` is written back unchanged.
    * `coalesce_get_put_default`: the first declared loss. A stored `d` reads as `d` and is
      written back as `NULL`.
    * `coalesce_put_get`: every non-`NULL` attribute value survives a write followed by a read,
      `d` included, provided it is either identical (`===`) to `d` or not equated with it. A value
      the evaluator equates with `d` without being identical to it (`:a` for a default `"a"`) is
      written as `NULL` and reads back as `d`: a third loss, which the law's `requires:` states.
    * `coalesce_put_null`: the second declared loss. A `NULL` attribute is written as `NULL` and
      reads back as `d`.
    * `coalesce_put_put`: `put` reads only the incoming attributes. Supplying the stored row, as an
      update does, changes nothing, whatever the stored row holds.

  `collapse`, at one concrete instance: attribute `s` over two nullable boolean columns
  `processed` and `verified`, with `:active` when `processed and verified` (sets both true),
  `:terminated` when `processed and not verified` (sets true and false) and `:draft` otherwise
  (sets both false). No `touch()`, `representation:` or `derived:` state. `lens.invertible` is
  `:yes`, and:

    * `collapse_put_get`: every declared state survives a write followed by a read.
    * `collapse_get_put`: the legacy-side direction, stated for all nine combinations of `true`,
      `false` and `NULL`. A row reads as the state it encodes and is written back as that state's
      canonical encoding: `(true, true)` and `(true, false)` are fixed, and every other row,
      such as `(false, true)` or any row holding a `NULL`, is written back as `(false, false)`.
      So `:yes` here means "every declared state survives", not "every legacy row survives"; the
      generated trigger only writes the columns when the attribute is itself written
      (`sql/triggers.ex`), so an unrelated update does not normalise a legacy row.
    * `collapse_put_put`: as for `coalesce`; this instance has no held column, so `put` ignores
      the stored row.

  How it is proved. `postlude_lens_semi/LensSemi.lean` states, for each lens, the term the
  constructor returns, so a change to a constructor's output, or to the evaluator's meaning of any
  node these lenses use, fails this group until the statement is redone. Then `eval/2` is unfolded
  one dispatcher level per call. Two points are specific to this file. The `collapse` lens
  computes its `sources` with `Expr.refs/1`, so `AshStrangler.Expr` is not cut off here (`lens_round_trip_test.exs`
  cuts it). And the state values are atoms, which `Eval.compare/3` turns into
  binaries with `atom_to_binary`; the postlude proves `cmp_atom_eq` and `cmp_atom_ne` once, over
  arbitrary atom names, so the proofs never expand a name into its bytes.

  Not proven, and therefore not claimed:

    * `concat`. Its reverse is `split_part` over arbitrary strings, which needs a model of string
      splitting that this group does not have. A fixed example would only exercise the evaluator
      at one value, which `eval_test.exs` already does.
    * `collapse` with `touch()` (it needs a clock and the stored row), with `representation:`
      (extension, lossy or refused states) or `derived:` states, and the held columns of an
      update. Also `collapse` tables other than the one above, and guards over anything but
      boolean columns. A state list is data, so this file proves one instance, not every table.
    * `coalesce` with a default or a value that is a float, a list, a tuple, a map or a struct
      (`Decimal`, dates), and with the default `nil`.
    * `Lens.of/3` (a DSL entry becoming a lens), `put/3`'s read-only branch, forbidden fields.
    * that `Eval` means what PostgreSQL means (measured by `eval_test.exs`), and that the SQL the
      printer renders from these lenses equals what `Eval` computes.
  """

  use ExUnit.Case, async: false
  use Lynx.Case

  @tag timeout: :infinity

  alias AshStrangler.{Eval, Lens}

  # What `Eval` compares: an atom other than `nil`, `true` and `false` compares as the string it
  # names (`Eval.normalize/1`), so `NULLIF(a, d)` sends `:a` to `NULL` when `d` is `"a"`.
  defp norm(v) when is_atom(v) and v not in [nil, true, false], do: Atom.to_string(v)
  defp norm(v), do: v

  # An integer, an atom or a binary that is not `nil`: the values the `NULLIF` comparison orders.
  defp known?(v), do: (is_integer(v) or is_atom(v) or is_binary(v)) and v != nil

  # The evaluator does not equate the two.
  defp apart?(a, b), do: norm(a) != norm(b)

  laws "lens semi",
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
    cutoff Elixir.Ash.Resource.Info
    cutoff Elixir.Spark

    postlude(["postlude_lens_common", "postlude_scalar", "postlude_lens_semi"])

    law(coalesce_get_put(x, d),
      requires: known?(d) and (x == nil or (known?(x) and apart?(x, d))),
      ensures: case Lens.coalesce_lens(%AshStrangler.Coalesce{attribute: :a, from: :c, default: d}) do
        lens ->
          Lens.classify(lens) == {:transformation, invertible: :semi} and
            Eval.put(lens, %{a: Eval.forward(lens, %{c: x}, now: 0)}, now: 0) === {:ok, [c: x]}
      end,
      proof: ~LEAN"""
      exact ⟨12, fun depth hd => by
        obtain ⟨k, rfl⟩ : ∃ k, depth = k + 12 := ⟨depth - 12, by omega⟩
        rw [«coalesce_get_put:requires/2»] at requires
        obtain ⟨r1, r2⟩ := Elixir.AshStrangler.Scalar.andAlso_true_b _ _ _ requires
        obtain ⟨hdS, hdn⟩ := Elixir.AshStrangler.LensSemi.known_of _ r1
        rcases Elixir.AshStrangler.LensRT.orElse_true _ _ r2 with h | ⟨_, h⟩
        · have hx : x = Lynx.Term.atom "nil" := by
            rw [Elixir.AshStrangler.Scalar.eq_nil x] at h
            refine Classical.byContradiction fun hne => ?_
            simp [hne, Lynx.Term.true] at h
          subst hx
          have f := Elixir.AshStrangler.LensSemi.coal_fwdG0 k d (Lynx.Term.atom "nil") hdS (Or.inr (Or.inl ⟨"nil", rfl⟩))
          have c := Elixir.AshStrangler.LensSemi.cmp_self d hdS hdn
          have p := Elixir.AshStrangler.LensSemi.coal_putG0 k d d hdS hdn hdS "true" (Or.inl rfl) c
          simp [«coalesce_get_put:ensures/2», Elixir.AshStrangler.LensSemi.coal_lens_eqG, Elixir.AshStrangler.LensSemi.coal_classifyG, Lynx.Except.andAlso, f, p]
        · obtain ⟨r3, r4⟩ := Elixir.AshStrangler.Scalar.andAlso_true_b _ _ _ h
          obtain ⟨hxS, hxn⟩ := Elixir.AshStrangler.LensSemi.known_of _ r3
          have f := Elixir.AshStrangler.LensSemi.coal_fwdG0 k d x hdS hxS
          have c := Elixir.AshStrangler.LensSemi.cmp_false x d hxS hxn hdS hdn r4
          have p := Elixir.AshStrangler.LensSemi.coal_putG0 k d x hdS hdn hxS "false" (Or.inr (Or.inl rfl)) c
          simp [«coalesce_get_put:ensures/2», Elixir.AshStrangler.LensSemi.coal_lens_eqG, Elixir.AshStrangler.LensSemi.coal_classifyG, Lynx.Except.andAlso, f, p, hxn]
      ⟩
      """)

    law(coalesce_get_put_default(d),
      requires: known?(d),
      ensures: case Lens.coalesce_lens(%AshStrangler.Coalesce{attribute: :a, from: :c, default: d}) do
        lens ->
          Eval.put(lens, %{a: Eval.forward(lens, %{c: d}, now: 0)}, now: 0) === {:ok, [c: nil]}
      end,
      proof: ~LEAN"""
      exact ⟨12, fun depth hd => by
        obtain ⟨k, rfl⟩ : ∃ k, depth = k + 12 := ⟨depth - 12, by omega⟩
        rw [«coalesce_get_put_default:requires/1»] at requires
        obtain ⟨hdS, hdn⟩ := Elixir.AshStrangler.LensSemi.known_of _ requires
        have f := Elixir.AshStrangler.LensSemi.coal_fwdG0 k d d hdS hdS
        have c := Elixir.AshStrangler.LensSemi.cmp_self d hdS hdn
        have p := Elixir.AshStrangler.LensSemi.coal_putG0 k d d hdS hdn hdS "true" (Or.inl rfl) c
        simp [«coalesce_get_put_default:ensures/1», Elixir.AshStrangler.LensSemi.coal_lens_eqG, Lynx.Except.andAlso, f, p]
      ⟩
      """)

    law(coalesce_put_get(v, d),
      requires: known?(d) and known?(v) and (v === d or apart?(v, d)),
      ensures: case Lens.coalesce_lens(%AshStrangler.Coalesce{attribute: :a, from: :c, default: d}) do
        lens ->
          case Eval.put(lens, %{a: v}, now: 0) do
            {:ok, [c: y]} -> Eval.forward(lens, %{c: y}, now: 0) === v
            _ -> false
          end
      end,
      proof: ~LEAN"""
      exact ⟨12, fun depth hd => by
        obtain ⟨k, rfl⟩ : ∃ k, depth = k + 12 := ⟨depth - 12, by omega⟩
        rw [«coalesce_put_get:requires/2»] at requires
        obtain ⟨r12, r3⟩ := Elixir.AshStrangler.Scalar.andAlso_true_b _ _ _ requires
        obtain ⟨r1, r2⟩ := Elixir.AshStrangler.Scalar.andAlso_true_b _ _ _ r12
        obtain ⟨hdS, hdn⟩ := Elixir.AshStrangler.LensSemi.known_of _ r1
        obtain ⟨hvS, hvn⟩ := Elixir.AshStrangler.LensSemi.known_of _ r2
        obtain ⟨s, b, hc, ht, e, hb, hsb, hs'⟩ := Elixir.AshStrangler.Scalar.cmp_uni v d hvS hvn hdS
        have hsn : s ≠ "nil" := fun hh => hdn (hs'.mp hh)
        by_cases hst : s = "true"
        · subst hst
          have hid : Erlang.erlang.«=:=/2» v d = .ok Lynx.Term.true := by
            rcases Elixir.AshStrangler.LensRT.orElse_true _ _ r3 with h | ⟨_, h⟩
            · exact h
            · have := Elixir.AshStrangler.LensSemi.cmp_false v d hvS hvn hdS hdn h
              rw [hc] at this
              simp at this
          have f := Elixir.AshStrangler.LensSemi.coal_fwdG0 k d (Lynx.Term.atom "nil") hdS (Or.inr (Or.inl ⟨"nil", rfl⟩))
          have p := Elixir.AshStrangler.LensSemi.coal_putG0 k d v hdS hdn hvS "true" (Or.inl rfl) hc
          simp [«coalesce_put_get:ensures/2», Elixir.AshStrangler.LensSemi.coal_lens_eqG, Elixir.AshStrangler.LensSemi.coal_classifyG, Lynx.Except.andAlso, f, p, Erlang.erlang.«=:=/2_comm» d v, hid]
        · have hsf : s = "false" := by
            rcases ht with h | h | h
            · exact absurd h hst
            · exact h
            · exact absurd h hsn
          subst hsf
          have f := Elixir.AshStrangler.LensSemi.coal_fwdG0 k d v hdS hvS
          have p := Elixir.AshStrangler.LensSemi.coal_putG0 k d v hdS hdn hvS "false" (Or.inr (Or.inl rfl)) hc
          simp [«coalesce_put_get:ensures/2», Elixir.AshStrangler.LensSemi.coal_lens_eqG, Elixir.AshStrangler.LensSemi.coal_classifyG, Lynx.Except.andAlso, f, p, hvn]
      ⟩
      """)

    law(coalesce_put_null(d),
      requires: known?(d),
      ensures: case Lens.coalesce_lens(%AshStrangler.Coalesce{attribute: :a, from: :c, default: d}) do
        lens ->
          Eval.put(lens, %{a: nil}, now: 0) === {:ok, [c: nil]} and
            Eval.forward(lens, %{c: nil}, now: 0) === d
      end,
      proof: ~LEAN"""
      exact ⟨12, fun depth hd => by
        obtain ⟨k, rfl⟩ : ∃ k, depth = k + 12 := ⟨depth - 12, by omega⟩
        rw [«coalesce_put_null:requires/1»] at requires
        obtain ⟨hdS, hdn⟩ := Elixir.AshStrangler.LensSemi.known_of _ requires
        have f := Elixir.AshStrangler.LensSemi.coal_fwdG0 k d (Lynx.Term.atom "nil") hdS (Or.inr (Or.inl ⟨"nil", rfl⟩))
        have p := Elixir.AshStrangler.LensSemi.coal_putG0 k d (Lynx.Term.atom "nil") hdS hdn (Or.inr (Or.inl ⟨"nil", rfl⟩)) "nil" (Or.inr (Or.inr rfl)) (Elixir.AshStrangler.LensSemi.cmp_nil_left d)
        simp [«coalesce_put_null:ensures/1», Elixir.AshStrangler.LensSemi.coal_lens_eqG, Lynx.Except.andAlso, f, p]
      ⟩
      """)

    law(coalesce_put_put(v1, v2, d, c1),
      requires: known?(d) and (v2 == nil or known?(v2)),
      ensures: case Lens.coalesce_lens(%AshStrangler.Coalesce{attribute: :a, from: :c, default: d}) do
        lens ->
          Eval.put(lens, %{a: v2}, now: 0, prior: %{attributes: %{a: v1}, columns: %{c: c1}}) ===
            Eval.put(lens, %{a: v2}, now: 0)
      end,
      proof: ~LEAN"""
      exact ⟨12, fun depth hd => by
        obtain ⟨k, rfl⟩ : ∃ k, depth = k + 12 := ⟨depth - 12, by omega⟩
        rw [«coalesce_put_put:requires/4»] at requires
        obtain ⟨r1, r2⟩ := Elixir.AshStrangler.Scalar.andAlso_true_b _ _ _ requires
        obtain ⟨hdS, hdn⟩ := Elixir.AshStrangler.LensSemi.known_of _ r1
        rcases Elixir.AshStrangler.LensRT.orElse_true _ _ r2 with h | ⟨_, h⟩
        · have hx : v2 = Lynx.Term.atom "nil" := by
            rw [Elixir.AshStrangler.Scalar.eq_nil v2] at h
            refine Classical.byContradiction fun hne => ?_
            simp [hne, Lynx.Term.true] at h
          subst hx
          have p := Elixir.AshStrangler.LensSemi.coal_putG0 k d (Lynx.Term.atom "nil") hdS hdn (Or.inr (Or.inl ⟨"nil", rfl⟩)) "nil" (Or.inr (Or.inr rfl)) (Elixir.AshStrangler.LensSemi.cmp_nil_left d)
          have q := fun P => Elixir.AshStrangler.LensSemi.coal_putGP k d (Lynx.Term.atom "nil") hdS hdn (Or.inr (Or.inl ⟨"nil", rfl⟩)) "nil" (Or.inr (Or.inr rfl)) (Elixir.AshStrangler.LensSemi.cmp_nil_left d) P
          simp [«coalesce_put_put:ensures/4», Elixir.AshStrangler.LensSemi.coal_lens_eqG, Lynx.Except.andAlso, p, q]
        · obtain ⟨hvS, hvn⟩ := Elixir.AshStrangler.LensSemi.known_of _ h
          obtain ⟨s, b, hc, ht, e, hb, hsb, hs'⟩ := Elixir.AshStrangler.Scalar.cmp_uni v2 d hvS hvn hdS
          have p := Elixir.AshStrangler.LensSemi.coal_putG0 k d v2 hdS hdn hvS s ht hc
          have q := fun P => Elixir.AshStrangler.LensSemi.coal_putGP k d v2 hdS hdn hvS s ht hc P
          simp [«coalesce_put_put:ensures/4», Elixir.AshStrangler.LensSemi.coal_lens_eqG, Lynx.Except.andAlso, p, q]
      ⟩
      """)

    law(collapse_put_get(s),
      requires: (s == :active or s == :terminated or s == :draft),
      ensures: case Lens.collapse_lens(%AshStrangler.Collapse{attribute: :s, states: [ %AshStrangler.Collapse.State{value: :active, when: %Ash.Query.BooleanExpression{op: :and, left: %Ash.Query.Ref{attribute: :processed, relationship_path: []}, right: %Ash.Query.Ref{attribute: :verified, relationship_path: []}}, set: [processed: true, verified: true]}, %AshStrangler.Collapse.State{value: :terminated, when: %Ash.Query.BooleanExpression{op: :and, left: %Ash.Query.Ref{attribute: :processed, relationship_path: []}, right: %Ash.Query.Not{expression: %Ash.Query.Ref{attribute: :verified, relationship_path: []}}}, set: [processed: true, verified: false]}, %AshStrangler.Collapse.State{value: :draft, when: :otherwise, set: [processed: false, verified: false]}]}, %{}) do
        lens ->
          Lens.classify(lens) == {:transformation, invertible: :yes} and
            case Eval.put(lens, %{s: s}, now: 0) do
              {:ok, [processed: p, verified: v]} ->
                Eval.forward(lens, %{processed: p, verified: v}, now: 0) == s
              _ -> false
            end
      end,
      proof: ~LEAN"""
      exact ⟨12, fun depth hd => by
        obtain ⟨k, rfl⟩ : ∃ k, depth = k + 12 := ⟨depth - 12, by omega⟩
        simp only [Lynx.apply, «collapse_put_get:ensures/1»]
        rw [Elixir.AshStrangler.LensSemi.col_lens_eq k]
        case hE => rfl
        rw [«collapse_put_get:requires/1»] at requires
        rcases Elixir.AshStrangler.LensSemi.state3_of _ requires with rfl | rfl | rfl <;>
          simp [Elixir.AshStrangler.LensSemi.col_put0 k, Elixir.AshStrangler.LensSemi.col_fwd0 k, Elixir.AshStrangler.LensSemi.col_classify, Elixir.AshStrangler.LensSemi.colP, Elixir.AshStrangler.LensSemi.colV, Elixir.AshStrangler.LensSemi.colState, Lynx.Except.andAlso]
      ⟩
      """)

    law(collapse_get_put(p, v),
      requires: (p == true or p == false or p == nil) and (v == true or v == false or v == nil),
      ensures: case Lens.collapse_lens(%AshStrangler.Collapse{attribute: :s, states: [ %AshStrangler.Collapse.State{value: :active, when: %Ash.Query.BooleanExpression{op: :and, left: %Ash.Query.Ref{attribute: :processed, relationship_path: []}, right: %Ash.Query.Ref{attribute: :verified, relationship_path: []}}, set: [processed: true, verified: true]}, %AshStrangler.Collapse.State{value: :terminated, when: %Ash.Query.BooleanExpression{op: :and, left: %Ash.Query.Ref{attribute: :processed, relationship_path: []}, right: %Ash.Query.Not{expression: %Ash.Query.Ref{attribute: :verified, relationship_path: []}}}, set: [processed: true, verified: false]}, %AshStrangler.Collapse.State{value: :draft, when: :otherwise, set: [processed: false, verified: false]}]}, %{}) do
        lens ->
          Eval.put(lens, %{s: Eval.forward(lens, %{processed: p, verified: v}, now: 0)}, now: 0) ==
            case {p, v} do
              {true, true} -> {:ok, [processed: true, verified: true]}
              {true, false} -> {:ok, [processed: true, verified: false]}
              _ -> {:ok, [processed: false, verified: false]}
            end
      end,
      proof: ~LEAN"""
      exact ⟨12, fun depth hd => by
        obtain ⟨k, rfl⟩ : ∃ k, depth = k + 12 := ⟨depth - 12, by omega⟩
        simp only [Lynx.apply, «collapse_get_put:ensures/2»]
        rw [Elixir.AshStrangler.LensSemi.col_lens_eq k]
        case hE => rfl
        rw [«collapse_get_put:requires/2»] at requires
        obtain ⟨r1, r2⟩ := Elixir.AshStrangler.LensRT.andAlso_true _ _ requires
        rcases Elixir.AshStrangler.LensSemi.bool3_of _ r1 with rfl | rfl | rfl <;> rcases Elixir.AshStrangler.LensSemi.bool3_of _ r2 with rfl | rfl | rfl <;>
          simp [Elixir.AshStrangler.LensSemi.col_put0 k, Elixir.AshStrangler.LensSemi.col_fwd0 k, Elixir.AshStrangler.LensSemi.col_classify, Elixir.AshStrangler.LensSemi.colP, Elixir.AshStrangler.LensSemi.colV, Elixir.AshStrangler.LensSemi.colState, Lynx.Except.andAlso]
      ⟩
      """)

    law(collapse_put_put(s, s0, p0, v0),
      requires: (s == :active or s == :terminated or s == :draft) and (s0 == :active or s0 == :terminated or s0 == :draft) and (p0 == true or p0 == false or p0 == nil) and (v0 == true or v0 == false or v0 == nil),
      ensures: case Lens.collapse_lens(%AshStrangler.Collapse{attribute: :s, states: [ %AshStrangler.Collapse.State{value: :active, when: %Ash.Query.BooleanExpression{op: :and, left: %Ash.Query.Ref{attribute: :processed, relationship_path: []}, right: %Ash.Query.Ref{attribute: :verified, relationship_path: []}}, set: [processed: true, verified: true]}, %AshStrangler.Collapse.State{value: :terminated, when: %Ash.Query.BooleanExpression{op: :and, left: %Ash.Query.Ref{attribute: :processed, relationship_path: []}, right: %Ash.Query.Not{expression: %Ash.Query.Ref{attribute: :verified, relationship_path: []}}}, set: [processed: true, verified: false]}, %AshStrangler.Collapse.State{value: :draft, when: :otherwise, set: [processed: false, verified: false]}]}, %{}) do
        lens ->
          Eval.put(lens, %{s: s}, now: 0, prior: %{attributes: %{s: s0}, columns: %{processed: p0, verified: v0}}) ==
            Eval.put(lens, %{s: s}, now: 0)
      end,
      proof: ~LEAN"""
      exact ⟨12, fun depth hd => by
        obtain ⟨k, rfl⟩ : ∃ k, depth = k + 12 := ⟨depth - 12, by omega⟩
        simp only [Lynx.apply, «collapse_put_put:ensures/4»]
        rw [Elixir.AshStrangler.LensSemi.col_lens_eq k]
        case hE => rfl
        rw [«collapse_put_put:requires/4»] at requires
        obtain ⟨A, _, _⟩ := Elixir.AshStrangler.LensRT.chain3_of _ _ _ requires
        obtain ⟨a1, _⟩ := Elixir.AshStrangler.LensRT.andAlso_true _ _ A
        rcases Elixir.AshStrangler.LensSemi.state3_of _ a1 with rfl | rfl | rfl <;>
          simp [Elixir.AshStrangler.LensSemi.col_put0 k, Elixir.AshStrangler.LensSemi.col_putP k, Elixir.AshStrangler.LensSemi.col_classify, Elixir.AshStrangler.LensSemi.colP, Elixir.AshStrangler.LensSemi.colV, Elixir.AshStrangler.LensSemi.colState, Lynx.Except.andAlso]
      ⟩
      """)
  end
end

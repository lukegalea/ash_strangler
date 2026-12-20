# SPDX-FileCopyrightText: 2026 Luke Galea
#
# SPDX-License-Identifier: MIT

defmodule AshStrangler.Laws.LensRoundTripTest do
  @moduledoc """
  What is proven: the lens round-trip laws for the four `invertible: :yes` combinators that need no
  database and no DSL: `rename`, `negate`, `affine` and `decode`. Each law builds the lens with
  the public constructor `Lens.rename_lens/1`, `Lens.negate_lens/1`, `Lens.affine_lens/1` or
  `Lens.decode_lens/2` (the constructors `Lens.of/3` runs for those entities; `rename_lens/1` states
  the lens's `sources` as the one column where `of/3` derives it with `Expr.refs/1`, the same value) and evaluates it with
  `Eval.forward/3` (get) and `Eval.put/3` (put), for every value in the stated domain. For each
  combinator `X`, with `L` the lens:

    * `X_get_put`: `put(forward(x))` writes `x` back to the column, and `Lens.classify(L)` is the
      claimed class (`{:identity, invertible: :yes}` for `rename`, `{:transformation,
      invertible: :yes}` for the others). The class is in the same `ensures:` so the law is tied
      to the "yes" claim, not only to the arithmetic.
    * `X_put_get`: `forward(put(v))` gives `v` back.
    * `X_put_put`: `put` reads only the incoming attributes. Supplying the stored row, as an
      update does (`prior: %{attributes: ..., columns: ...}`), changes nothing. This is the exact
      meaning of `eval.ex`'s "it reads only the incoming attributes", and the reason these lenses
      are stateless: the one exception, `touch()` and a held column, is not among these four.

  Domains. `rename`: any integer or `nil`. `negate`: `true`, `false` or `nil`. `affine`
  (`multiply: m`, `add: k`): integers with `m != 0`; `get_put` over any integer or `nil`,
  `put_get` over `nil` or an integer `v` with `rem(v - k, m) == 0` (a value the forward map can
  produce). `decode` over a two-entry integer table `[{l1, m1}, {l2, m2}]` with `l1 != l2` and
  `m1 != m2`; `get_put` over `l1`, `l2` and `nil`, `put_get` over `m1`, `m2` and `nil`. The
  decode domains are written with `===`, so a float that is `==` to an entry is not in them.
  `nil` is SQL `NULL` and passes through every combinator.

  How it is proved. `postlude_lens_round_trip/LensRoundTrip.lean` (and
  `postlude_lens_decode/LensDecode.lean` for `decode`) states, for each combinator, the lens term
  the constructor returns (so a change to a constructor's output, or to the evaluator's meaning
  of any node these lenses use, fails this group until the statement is redone), and proves `forward` and `put` over that term: `eval/2` is unfolded one dispatcher
  level per call; `affine` uses truncating integer division, as `eval.ex` does, so
  `(n*m + k - k) / m == n` by `Int.mul_tdiv_cancel` and the other direction by
  `Int.tdiv_mul_cancel`. The `requires:` of each law is read back into the terms it admits.

  Cutoffs. The group cuts the paths these lenses never take: dates, decimals, Ash casts and the
  key kinds, `String` and `Regex`, `IO` and `System`, the exception modules, and, for the
  constructors' module, `AshStrangler.Info`, `AshStrangler.Sql.Printer`, `AshStrangler.Expr`,
  `Ash.Resource.Info` and `Spark`, which only `Lens.of/3` and the other combinators reach.

  Not proven, and therefore not claimed:

    * `reference`: its forward and reverse go through `KeyKinds.encode/decode`, which read the
      estate registry from the DSL. A registry-as-data seam would be a separate claim.
    * `map` with `zone:` or a derived cast; `constant`, `unmapped`, `key`. The `:semi`
      combinators are in `lens_semi_test.exs` (`coalesce`, `collapse` at one instance); `concat`
      is not claimed.
    * `affine` over floats or `Decimal`: rounding breaks `(x*m + k - k)/m == x`, so the `:yes`
      claim for `affine` holds over integers only (the lens docs now say so).
    * decode tables of other sizes or non-integer values. A legacy value outside the table reads
      as `NULL` and writes back as `NULL` by design, so the round trip does not hold there.
    * `Lens.of/3` (a DSL entry becoming a lens), `put/3`'s read-only branch, forbidden fields, and
      reading a row with a missing key.
    * that `Eval` means what PostgreSQL means (measured by `eval_test.exs`), and that the SQL
      the printer renders from these lenses equals what `Eval` computes.

  The constructors are `@doc false` public functions on `AshStrangler.Lens`; `build/3` delegates
  to them, so the generated trigger and view read the same lenses these laws are about.
  """

  use ExUnit.Case, async: false
  use Lynx.Case

  @tag timeout: :infinity

  alias AshStrangler.{Eval, Lens}

  laws "lens round trip",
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

    postlude(["postlude_lens_common", "postlude_lens_decode", "postlude_lens_round_trip"])

    law(rename_get_put(x),
      requires: (is_integer(x) or x == nil),
      ensures: case Lens.rename_lens(%AshStrangler.Map{attribute: :a, from: :c}) do
        lens ->
          Lens.classify(lens) == {:identity, invertible: :yes} and
            Eval.put(lens, %{a: Eval.forward(lens, %{c: x}, now: 0)}, now: 0) == {:ok, [c: x]}
      end,
      proof: ~LEAN"""
      exact ⟨12, fun depth hd => by
        obtain ⟨d, rfl⟩ : ∃ d, depth = d + 12 := ⟨depth - 12, by omega⟩
        rw [«rename_get_put:requires/1»] at requires
        rcases Elixir.AshStrangler.LensRT.intnil_of _ requires with ⟨n, rfl⟩ | rfl
        · have f := Elixir.AshStrangler.LensRT.ren_fwd0 d (Lynx.Term.integer n) (Or.inl ⟨n, rfl⟩)
          have p := Elixir.AshStrangler.LensRT.ren_put0 d (Lynx.Term.integer n) (Or.inl ⟨n, rfl⟩)
          simp [«rename_get_put:ensures/1», Elixir.AshStrangler.LensRT.ren_lens_eq, Elixir.AshStrangler.LensRT.ren_classify, f, p, Lynx.Except.andAlso]
        · have f := Elixir.AshStrangler.LensRT.ren_fwd0 d (Lynx.Term.atom "nil") (Or.inr rfl)
          have p := Elixir.AshStrangler.LensRT.ren_put0 d (Lynx.Term.atom "nil") (Or.inr rfl)
          simp [«rename_get_put:ensures/1», Elixir.AshStrangler.LensRT.ren_lens_eq, Elixir.AshStrangler.LensRT.ren_classify, f, p, Lynx.Except.andAlso]
        ⟩
      """)

    law(rename_put_get(v),
      requires: (is_integer(v) or v == nil),
      ensures: case Lens.rename_lens(%AshStrangler.Map{attribute: :a, from: :c}) do
        lens ->
          case Eval.put(lens, %{a: v}, now: 0) do
            {:ok, [c: y]} -> Eval.forward(lens, %{c: y}, now: 0) == v
            _ -> false
          end
      end,
      proof: ~LEAN"""
      exact ⟨12, fun depth hd => by
        obtain ⟨d, rfl⟩ : ∃ d, depth = d + 12 := ⟨depth - 12, by omega⟩
        rw [«rename_put_get:requires/1»] at requires
        rcases Elixir.AshStrangler.LensRT.intnil_of _ requires with ⟨n, rfl⟩ | rfl
        · have f := Elixir.AshStrangler.LensRT.ren_fwd0 d (Lynx.Term.integer n) (Or.inl ⟨n, rfl⟩)
          have p := Elixir.AshStrangler.LensRT.ren_put0 d (Lynx.Term.integer n) (Or.inl ⟨n, rfl⟩)
          simp [«rename_put_get:ensures/1», Elixir.AshStrangler.LensRT.ren_lens_eq, f, p]
        · have f := Elixir.AshStrangler.LensRT.ren_fwd0 d (Lynx.Term.atom "nil") (Or.inr rfl)
          have p := Elixir.AshStrangler.LensRT.ren_put0 d (Lynx.Term.atom "nil") (Or.inr rfl)
          simp [«rename_put_get:ensures/1», Elixir.AshStrangler.LensRT.ren_lens_eq, f, p]
        ⟩
      """)

    law(rename_put_put(v1, v2, c1),
      requires: (is_integer(v1) or v1 == nil) and (is_integer(v2) or v2 == nil) and (is_integer(c1) or c1 == nil),
      ensures: case Lens.rename_lens(%AshStrangler.Map{attribute: :a, from: :c}) do
        lens ->
          Eval.put(lens, %{a: v2}, now: 0, prior: %{attributes: %{a: v1}, columns: %{c: c1}}) ==
            Eval.put(lens, %{a: v2}, now: 0)
      end,
      proof: ~LEAN"""
      exact ⟨12, fun depth hd => by
        obtain ⟨d, rfl⟩ : ∃ d, depth = d + 12 := ⟨depth - 12, by omega⟩
        rw [«rename_put_put:requires/3»] at requires
        obtain ⟨r12, r3⟩ := Elixir.AshStrangler.LensRT.andAlso_true _ _ requires
        obtain ⟨r1, r2⟩ := Elixir.AshStrangler.LensRT.andAlso_true _ _ r12
        rcases Elixir.AshStrangler.LensRT.intnil_of _ r2 with ⟨n, rfl⟩ | rfl
        · have p := Elixir.AshStrangler.LensRT.ren_put0 d (Lynx.Term.integer n) (Or.inl ⟨n, rfl⟩)
          have q := fun P => Elixir.AshStrangler.LensRT.ren_putP d (Lynx.Term.integer n) (Or.inl ⟨n, rfl⟩) P
          simp [«rename_put_put:ensures/3», Elixir.AshStrangler.LensRT.ren_lens_eq, p, q]
        · have p := Elixir.AshStrangler.LensRT.ren_put0 d (Lynx.Term.atom "nil") (Or.inr rfl)
          have q := fun P => Elixir.AshStrangler.LensRT.ren_putP d (Lynx.Term.atom "nil") (Or.inr rfl) P
          simp [«rename_put_put:ensures/3», Elixir.AshStrangler.LensRT.ren_lens_eq, p, q]
        ⟩
      """)

    law(negate_get_put(x),
      requires: (x == true or x == false or x == nil),
      ensures: case Lens.negate_lens(%AshStrangler.Negate{attribute: :a, from: :c}) do
        lens ->
          Lens.classify(lens) == {:transformation, invertible: :yes} and
            Eval.put(lens, %{a: Eval.forward(lens, %{c: x}, now: 0)}, now: 0) == {:ok, [c: x]}
      end,
      proof: ~LEAN"""
      exact ⟨12, fun depth hd => by
        obtain ⟨d, rfl⟩ : ∃ d, depth = d + 12 := ⟨depth - 12, by omega⟩
        rw [«negate_get_put:requires/1»] at requires
        obtain ⟨s, rfl, hs⟩ := Elixir.AshStrangler.LensRT.tri_of _ requires
        have f := Elixir.AshStrangler.LensRT.neg_fwd0 d s hs
        have p := fun v hv => Elixir.AshStrangler.LensRT.neg_put0 d v hv
        rcases hs with rfl | rfl | rfl <;>
          simp [«negate_get_put:ensures/1», Elixir.AshStrangler.LensRT.neg_lens_eq, Elixir.AshStrangler.LensRT.neg_classify, f, Elixir.AshStrangler.LensRT.neg_put0 d, Elixir.AshStrangler.LensRT.not3S, Lynx.Except.andAlso]
        ⟩
      """)

    law(negate_put_get(v),
      requires: (v == true or v == false or v == nil),
      ensures: case Lens.negate_lens(%AshStrangler.Negate{attribute: :a, from: :c}) do
        lens ->
          case Eval.put(lens, %{a: v}, now: 0) do
            {:ok, [c: y]} -> Eval.forward(lens, %{c: y}, now: 0) == v
            _ -> false
          end
      end,
      proof: ~LEAN"""
      exact ⟨12, fun depth hd => by
        obtain ⟨d, rfl⟩ : ∃ d, depth = d + 12 := ⟨depth - 12, by omega⟩
        rw [«negate_put_get:requires/1»] at requires
        obtain ⟨s, rfl, hs⟩ := Elixir.AshStrangler.LensRT.tri_of _ requires
        rcases hs with rfl | rfl | rfl <;>
          simp [«negate_put_get:ensures/1», Elixir.AshStrangler.LensRT.neg_lens_eq, Elixir.AshStrangler.LensRT.neg_put0 d, Elixir.AshStrangler.LensRT.neg_fwd0 d, Elixir.AshStrangler.LensRT.not3S]
        ⟩
      """)

    law(negate_put_put(v1, v2, c1),
      requires: (v1 == true or v1 == false or v1 == nil) and (v2 == true or v2 == false or v2 == nil) and (c1 == true or c1 == false or c1 == nil),
      ensures: case Lens.negate_lens(%AshStrangler.Negate{attribute: :a, from: :c}) do
        lens ->
          Eval.put(lens, %{a: v2}, now: 0, prior: %{attributes: %{a: v1}, columns: %{c: c1}}) ==
            Eval.put(lens, %{a: v2}, now: 0)
      end,
      proof: ~LEAN"""
      exact ⟨12, fun depth hd => by
        obtain ⟨d, rfl⟩ : ∃ d, depth = d + 12 := ⟨depth - 12, by omega⟩
        rw [«negate_put_put:requires/3»] at requires
        obtain ⟨r12, r3⟩ := Elixir.AshStrangler.LensRT.chain2_of _ _ requires
        obtain ⟨r1, r2⟩ := Elixir.AshStrangler.LensRT.andAlso_true _ _ r12
        obtain ⟨s, rfl, hs⟩ := Elixir.AshStrangler.LensRT.tri_of _ r2
        rcases hs with rfl | rfl | rfl <;>
          simp [«negate_put_put:ensures/3», Elixir.AshStrangler.LensRT.neg_lens_eq, Elixir.AshStrangler.LensRT.neg_put0 d, Elixir.AshStrangler.LensRT.neg_putP d]
        ⟩
      """)

    law(affine_get_put(m, k, x),
      requires: is_integer(m) and is_integer(k) and m != 0 and (is_integer(x) or x == nil),
      ensures: case Lens.affine_lens(%AshStrangler.Affine{attribute: :a, from: :c, multiply: m, add: k}) do
        lens ->
          Lens.classify(lens) == {:transformation, invertible: :yes} and
            Eval.put(lens, %{a: Eval.forward(lens, %{c: x}, now: 0)}, now: 0) == {:ok, [c: x]}
      end,
      proof: ~LEAN"""
      exact ⟨12, fun depth hd => by
        obtain ⟨d, rfl⟩ : ∃ d, depth = d + 12 := ⟨depth - 12, by omega⟩
        rw [«affine_get_put:requires/3»] at requires
        obtain ⟨r1, r2⟩ := Elixir.AshStrangler.LensRT.andAlso_true _ _ requires
        obtain ⟨r3, r4⟩ := Elixir.AshStrangler.LensRT.andAlso_true _ _ r1
        obtain ⟨hm, hk⟩ := Elixir.AshStrangler.LensRT.andAlso_true _ _ r3
        obtain ⟨m0, rfl⟩ := Elixir.AshStrangler.LensRT.isint_of _ hm
        obtain ⟨k0, rfl⟩ := Elixir.AshStrangler.LensRT.isint_of _ hk
        have hm0 := Elixir.AshStrangler.LensRT.ne_of _ _ r4
        rcases Elixir.AshStrangler.LensRT.intnil_of _ r2 with ⟨n, rfl⟩ | rfl
        · have f := Elixir.AshStrangler.LensRT.aff_fwd0 d m0 k0 (Lynx.Term.integer n) (Or.inl ⟨n, rfl⟩)
          have p := Elixir.AshStrangler.LensRT.aff_put0 d m0 k0 hm0 (Lynx.Term.integer (n * m0 + k0)) (Or.inl ⟨_, rfl⟩)
          simp [«affine_get_put:ensures/3», Elixir.AshStrangler.LensRT.aff_lens_eq, Elixir.AshStrangler.LensRT.aff_classify, f, p, Lynx.Except.andAlso, hm0]
        · have f := Elixir.AshStrangler.LensRT.aff_fwd0 d m0 k0 (Lynx.Term.atom "nil") (Or.inr rfl)
          have p := Elixir.AshStrangler.LensRT.aff_put0 d m0 k0 hm0 (Lynx.Term.atom "nil") (Or.inr rfl)
          simp [«affine_get_put:ensures/3», Elixir.AshStrangler.LensRT.aff_lens_eq, Elixir.AshStrangler.LensRT.aff_classify, f, p, Lynx.Except.andAlso, hm0]
        ⟩
      """)

    law(affine_put_get(m, k, v),
      requires: is_integer(m) and is_integer(k) and m != 0 and (v == nil or (is_integer(v) and rem(v - k, m) == 0)),
      ensures: case Lens.affine_lens(%AshStrangler.Affine{attribute: :a, from: :c, multiply: m, add: k}) do
        lens ->
          case Eval.put(lens, %{a: v}, now: 0) do
            {:ok, [c: y]} -> Eval.forward(lens, %{c: y}, now: 0) == v
            _ -> false
          end
      end,
      proof: ~LEAN"""
      exact ⟨12, fun depth hd => by
        obtain ⟨d, rfl⟩ : ∃ d, depth = d + 12 := ⟨depth - 12, by omega⟩
        rw [«affine_put_get:requires/3»] at requires
        obtain ⟨r1, r2⟩ := Elixir.AshStrangler.LensRT.andAlso_true _ _ requires
        obtain ⟨r3, r4⟩ := Elixir.AshStrangler.LensRT.andAlso_true _ _ r1
        obtain ⟨hm, hk⟩ := Elixir.AshStrangler.LensRT.andAlso_true _ _ r3
        obtain ⟨m0, rfl⟩ := Elixir.AshStrangler.LensRT.isint_of _ hm
        obtain ⟨k0, rfl⟩ := Elixir.AshStrangler.LensRT.isint_of _ hk
        have hm0 := Elixir.AshStrangler.LensRT.ne_of _ _ r4
        rcases Elixir.AshStrangler.LensRT.aff_v_of _ k0 m0 r2 with rfl | ⟨n, rfl, hdvd⟩
        · have p := Elixir.AshStrangler.LensRT.aff_put0 d m0 k0 hm0 (Lynx.Term.atom "nil") (Or.inr rfl)
          have f := Elixir.AshStrangler.LensRT.aff_fwd0 d m0 k0 (Lynx.Term.atom "nil") (Or.inr rfl)
          simp [«affine_put_get:ensures/3», Elixir.AshStrangler.LensRT.aff_lens_eq, f, p, hm0]
        · have p := Elixir.AshStrangler.LensRT.aff_put0 d m0 k0 hm0 (Lynx.Term.integer n) (Or.inl ⟨n, rfl⟩)
          have f := Elixir.AshStrangler.LensRT.aff_fwd0 d m0 k0 (Lynx.Term.integer ((n - k0).tdiv m0)) (Or.inl ⟨_, rfl⟩)
          simp [«affine_put_get:ensures/3», Elixir.AshStrangler.LensRT.aff_lens_eq, f, p, hm0, Int.tdiv_mul_cancel hdvd]
        ⟩
      """)

    law(affine_put_put(m, k, v1, v2, c1),
      requires: is_integer(m) and is_integer(k) and m != 0 and (is_integer(v1) or v1 == nil) and (is_integer(v2) or v2 == nil) and (is_integer(c1) or c1 == nil),
      ensures: case Lens.affine_lens(%AshStrangler.Affine{attribute: :a, from: :c, multiply: m, add: k}) do
        lens ->
          Eval.put(lens, %{a: v2}, now: 0, prior: %{attributes: %{a: v1}, columns: %{c: c1}}) ==
            Eval.put(lens, %{a: v2}, now: 0)
      end,
      proof: ~LEAN"""
      exact ⟨12, fun depth hd => by
        obtain ⟨d, rfl⟩ : ∃ d, depth = d + 12 := ⟨depth - 12, by omega⟩
        rw [«affine_put_put:requires/5»] at requires
        obtain ⟨r1, r5⟩ := Elixir.AshStrangler.LensRT.andAlso_true _ _ requires
        obtain ⟨r2, r4⟩ := Elixir.AshStrangler.LensRT.andAlso_true _ _ r1
        obtain ⟨r3, r3'⟩ := Elixir.AshStrangler.LensRT.andAlso_true _ _ r2
        obtain ⟨r6, r7⟩ := Elixir.AshStrangler.LensRT.andAlso_true _ _ r3
        obtain ⟨hm, hk⟩ := Elixir.AshStrangler.LensRT.andAlso_true _ _ r6
        obtain ⟨m0, rfl⟩ := Elixir.AshStrangler.LensRT.isint_of _ hm
        obtain ⟨k0, rfl⟩ := Elixir.AshStrangler.LensRT.isint_of _ hk
        have hm0 := Elixir.AshStrangler.LensRT.ne_of _ _ r7
        rcases Elixir.AshStrangler.LensRT.intnil_of _ r4 with ⟨n, rfl⟩ | rfl
        · have p := Elixir.AshStrangler.LensRT.aff_put0 d m0 k0 hm0 (Lynx.Term.integer n) (Or.inl ⟨n, rfl⟩)
          have q := fun P => Elixir.AshStrangler.LensRT.aff_putP d m0 k0 hm0 (Lynx.Term.integer n) (Or.inl ⟨n, rfl⟩) P
          simp [«affine_put_put:ensures/5», Elixir.AshStrangler.LensRT.aff_lens_eq, p, q]
        · have p := Elixir.AshStrangler.LensRT.aff_put0 d m0 k0 hm0 (Lynx.Term.atom "nil") (Or.inr rfl)
          have q := fun P => Elixir.AshStrangler.LensRT.aff_putP d m0 k0 hm0 (Lynx.Term.atom "nil") (Or.inr rfl) P
          simp [«affine_put_put:ensures/5», Elixir.AshStrangler.LensRT.aff_lens_eq, p, q]
        ⟩
      """)

    law(decode_get_put(l1, l2, m1, m2, x),
      requires: is_integer(l1) and is_integer(l2) and is_integer(m1) and is_integer(m2) and l1 != l2 and m1 != m2 and (x === l1 or x === l2 or x == nil),
      ensures: case Lens.decode_lens(%AshStrangler.Decode{attribute: :a, from: :c, values: [{l1, m1}, {l2, m2}]}, [{l1, m1}, {l2, m2}]) do
        lens ->
          Lens.classify(lens) == {:transformation, invertible: :yes} and
            Eval.put(lens, %{a: Eval.forward(lens, %{c: x}, now: 0)}, now: 0) == {:ok, [c: x]}
      end,
      proof: ~LEAN"""
      exact ⟨12, fun depth hd => by
        obtain ⟨d, rfl⟩ : ∃ d, depth = d + 12 := ⟨depth - 12, by omega⟩
        rw [«decode_get_put:requires/5»] at requires
        obtain ⟨r1, rx⟩ := Elixir.AshStrangler.LensRT.andAlso_true _ _ requires
        obtain ⟨r2, rne2⟩ := Elixir.AshStrangler.LensRT.andAlso_true _ _ r1
        obtain ⟨r3, rne1⟩ := Elixir.AshStrangler.LensRT.andAlso_true _ _ r2
        obtain ⟨r4, rm2⟩ := Elixir.AshStrangler.LensRT.andAlso_true _ _ r3
        obtain ⟨r5, rm1⟩ := Elixir.AshStrangler.LensRT.andAlso_true _ _ r4
        obtain ⟨rl1, rl2⟩ := Elixir.AshStrangler.LensRT.andAlso_true _ _ r5
        obtain ⟨l1, rfl⟩ := Elixir.AshStrangler.LensRT.isint_of _ rl1
        obtain ⟨l2, rfl⟩ := Elixir.AshStrangler.LensRT.isint_of _ rl2
        obtain ⟨m1, rfl⟩ := Elixir.AshStrangler.LensRT.isint_of _ rm1
        obtain ⟨m2, rfl⟩ := Elixir.AshStrangler.LensRT.isint_of _ rm2
        have hl := Elixir.AshStrangler.LensRT.ne_of _ _ rne1
        have hm := Elixir.AshStrangler.LensRT.ne_of _ _ rne2
        rcases Elixir.AshStrangler.LensRT.dec3_of _ l1 l2 rx with rfl | rfl | rfl
        · simp [«decode_get_put:ensures/5», Elixir.AshStrangler.LensRT.dec_lens_eq d, Elixir.AshStrangler.LensRT.dec_classify, Elixir.AshStrangler.LensRT.dec_fwd_l10 d, Elixir.AshStrangler.LensRT.dec_put_m10 d, Lynx.Except.andAlso]
        · simp [«decode_get_put:ensures/5», Elixir.AshStrangler.LensRT.dec_lens_eq d, Elixir.AshStrangler.LensRT.dec_classify, Elixir.AshStrangler.LensRT.dec_fwd_l20 d l1 l2 m1 m2 hl, Elixir.AshStrangler.LensRT.dec_put_m20 d l1 l2 m1 m2 hm, Lynx.Except.andAlso]
        · simp [«decode_get_put:ensures/5», Elixir.AshStrangler.LensRT.dec_lens_eq d, Elixir.AshStrangler.LensRT.dec_classify, Elixir.AshStrangler.LensRT.dec_fwd_nil0 d, Elixir.AshStrangler.LensRT.dec_put_nil0 d, Lynx.Except.andAlso]
        ⟩
      """)

    law(decode_put_get(l1, l2, m1, m2, v),
      requires: is_integer(l1) and is_integer(l2) and is_integer(m1) and is_integer(m2) and l1 != l2 and m1 != m2 and (v === m1 or v === m2 or v == nil),
      ensures: case Lens.decode_lens(%AshStrangler.Decode{attribute: :a, from: :c, values: [{l1, m1}, {l2, m2}]}, [{l1, m1}, {l2, m2}]) do
        lens ->
          case Eval.put(lens, %{a: v}, now: 0) do
            {:ok, [c: y]} -> Eval.forward(lens, %{c: y}, now: 0) == v
            _ -> false
          end
      end,
      proof: ~LEAN"""
      exact ⟨12, fun depth hd => by
        obtain ⟨d, rfl⟩ : ∃ d, depth = d + 12 := ⟨depth - 12, by omega⟩
        rw [«decode_put_get:requires/5»] at requires
        obtain ⟨r1, rx⟩ := Elixir.AshStrangler.LensRT.andAlso_true _ _ requires
        obtain ⟨r2, rne2⟩ := Elixir.AshStrangler.LensRT.andAlso_true _ _ r1
        obtain ⟨r3, rne1⟩ := Elixir.AshStrangler.LensRT.andAlso_true _ _ r2
        obtain ⟨r4, rm2⟩ := Elixir.AshStrangler.LensRT.andAlso_true _ _ r3
        obtain ⟨r5, rm1⟩ := Elixir.AshStrangler.LensRT.andAlso_true _ _ r4
        obtain ⟨rl1, rl2⟩ := Elixir.AshStrangler.LensRT.andAlso_true _ _ r5
        obtain ⟨l1, rfl⟩ := Elixir.AshStrangler.LensRT.isint_of _ rl1
        obtain ⟨l2, rfl⟩ := Elixir.AshStrangler.LensRT.isint_of _ rl2
        obtain ⟨m1, rfl⟩ := Elixir.AshStrangler.LensRT.isint_of _ rm1
        obtain ⟨m2, rfl⟩ := Elixir.AshStrangler.LensRT.isint_of _ rm2
        have hl := Elixir.AshStrangler.LensRT.ne_of _ _ rne1
        have hm := Elixir.AshStrangler.LensRT.ne_of _ _ rne2
        rcases Elixir.AshStrangler.LensRT.dec3_of _ m1 m2 rx with rfl | rfl | rfl
        · simp [«decode_put_get:ensures/5», Elixir.AshStrangler.LensRT.dec_lens_eq d, Elixir.AshStrangler.LensRT.dec_fwd_l10 d, Elixir.AshStrangler.LensRT.dec_put_m10 d]
        · simp [«decode_put_get:ensures/5», Elixir.AshStrangler.LensRT.dec_lens_eq d, Elixir.AshStrangler.LensRT.dec_fwd_l20 d l1 l2 m1 m2 hl, Elixir.AshStrangler.LensRT.dec_put_m20 d l1 l2 m1 m2 hm]
        · simp [«decode_put_get:ensures/5», Elixir.AshStrangler.LensRT.dec_lens_eq d, Elixir.AshStrangler.LensRT.dec_fwd_nil0 d, Elixir.AshStrangler.LensRT.dec_put_nil0 d]
        ⟩
      """)

    law(decode_put_put(l1, l2, m1, m2, v1, v2, c1),
      requires: is_integer(l1) and is_integer(l2) and is_integer(m1) and is_integer(m2) and l1 != l2 and m1 != m2 and (v1 === m1 or v1 === m2 or v1 == nil) and (v2 === m1 or v2 === m2 or v2 == nil) and (c1 === l1 or c1 === l2 or c1 == nil),
      ensures: case Lens.decode_lens(%AshStrangler.Decode{attribute: :a, from: :c, values: [{l1, m1}, {l2, m2}]}, [{l1, m1}, {l2, m2}]) do
        lens ->
          Eval.put(lens, %{a: v2}, now: 0, prior: %{attributes: %{a: v1}, columns: %{c: c1}}) ==
            Eval.put(lens, %{a: v2}, now: 0)
      end,
      proof: ~LEAN"""
      exact ⟨12, fun depth hd => by
        obtain ⟨d, rfl⟩ : ∃ d, depth = d + 12 := ⟨depth - 12, by omega⟩
        rw [«decode_put_put:requires/7»] at requires
        obtain ⟨A, B, C⟩ := Elixir.AshStrangler.LensRT.chain3_of _ _ _ requires
        obtain ⟨r1, rv1⟩ := Elixir.AshStrangler.LensRT.andAlso_true _ _ A
        obtain ⟨r2, rne2⟩ := Elixir.AshStrangler.LensRT.andAlso_true _ _ r1
        obtain ⟨r3, rne1⟩ := Elixir.AshStrangler.LensRT.andAlso_true _ _ r2
        obtain ⟨r4, rm2⟩ := Elixir.AshStrangler.LensRT.andAlso_true _ _ r3
        obtain ⟨r5, rm1⟩ := Elixir.AshStrangler.LensRT.andAlso_true _ _ r4
        obtain ⟨rl1, rl2⟩ := Elixir.AshStrangler.LensRT.andAlso_true _ _ r5
        obtain ⟨l1, rfl⟩ := Elixir.AshStrangler.LensRT.isint_of _ rl1
        obtain ⟨l2, rfl⟩ := Elixir.AshStrangler.LensRT.isint_of _ rl2
        obtain ⟨m1, rfl⟩ := Elixir.AshStrangler.LensRT.isint_of _ rm1
        obtain ⟨m2, rfl⟩ := Elixir.AshStrangler.LensRT.isint_of _ rm2
        have hl := Elixir.AshStrangler.LensRT.ne_of _ _ rne1
        have hm := Elixir.AshStrangler.LensRT.ne_of _ _ rne2
        rcases Elixir.AshStrangler.LensRT.dec3_of _ m1 m2 B with rfl | rfl | rfl
        · simp [«decode_put_put:ensures/7», Elixir.AshStrangler.LensRT.dec_lens_eq d, Elixir.AshStrangler.LensRT.dec_put_m10 d, Elixir.AshStrangler.LensRT.dec_put_m1P d]
        · simp [«decode_put_put:ensures/7», Elixir.AshStrangler.LensRT.dec_lens_eq d, Elixir.AshStrangler.LensRT.dec_put_m20 d l1 l2 m1 m2 hm, Elixir.AshStrangler.LensRT.dec_put_m2P d l1 l2 m1 m2 hm]
        · simp [«decode_put_put:ensures/7», Elixir.AshStrangler.LensRT.dec_lens_eq d, Elixir.AshStrangler.LensRT.dec_put_nil0 d, Elixir.AshStrangler.LensRT.dec_put_nilP d]
        ⟩
      """)
  end
end

# SPDX-FileCopyrightText: 2026 Luke Galea
#
# SPDX-License-Identifier: MIT

defmodule AshStrangler.Laws.TranslateRefusalTest do
  @moduledoc """
  What is proved: which forward expressions `Translate` refuses, and what it hands the source for
  the rest. A façade filter or sort is rewritten into one over the source, and the source's data
  layer evaluates it, so an expression the source has no spelling for must be refused with the
  node named, never passed on. The laws are about `Translate.ash_expression/1` (the one place the
  refusal is decided; `sort/2` and the filter's forward substitution both call it) and about
  `Translate.sort/2` over a hand-built `%Lens{forward: e}`.

  A forward expression is any tree of `Ref`, literals (atoms, integers, binaries), `Call`
  (operator or not), `BooleanExpression`, `Not`, `Exists`, `Ash.CustomExpression`, lists, an `if`
  with its `do:`/`else:` keywords, and `strangler_case` (what `Lens.decode_lens/2` builds: a
  subject expression, literal `{legacy, modern}` pairs and a literal default). The trees are
  written compactly (`[:call, name, [args]]`, `[:op, name, [args]]`, `[:ref, a]`, `[:lit, v]`,
  `[:bool, op, l, r]`, `[:not, e]`, `[:list, [e]]`, `[:if, c, a, b]`, `[:exists, e]`,
  `[:custom, e]`, `[:cast, e, type]`, `[:case, subject, [[m, r]], default]`) and built into the Ash structs by `build/1`
  in this module.

  Notation. A call has no Ash spelling when it is one of `:strangler_ext`, `:strangler_ext_state`,
  `:strangler_hold`, `:strangler_touch`, `:strangler_v8`, `:strangler_v8_part`, `:at_zone`,
  `:fragment`, or a `[:cast, e, type]` whose `type` is a binary (a cast to a Postgres type, the call `type(e, "numeric(10,2)")`). `refusal(t)`
  is the first such call met children before their parent, arguments left to right. `lower(t)` is
  `t` with each `strangler_case` replaced by its `if` chain: `if subject == m1 do r1 else ... else
  default end`, the default `nil` for `:none`.

    * `ash_expression_refuses`: when `refusal(t)` is a call `n`, `ash_expression(build(t))` is
      `{:error, {why, build(n)}}`, with `why` the message `" has no Ash expression"` after the
      call's name, or `"a cast to the Postgres type \"T\""`. The node is the call as written, the
      first in that order, however deep it sits (below a call's arguments, a boolean, `not`,
      `exists`, a custom expression, a list, the branches or the condition of an `if`, the subject of
      a `strangler_case`).
    * `ash_expression_rewrites`: when there is no such call, `ash_expression(build(t))` is
      `{:ok, build(lower(t))}`, and `lower(t)` has no `strangler_case` and no call that has no Ash
      spelling. So a successful translation never hands the source a node it cannot evaluate, and
      changes nothing but the `strangler_case` nodes.
    * `sort_simple_reference`: a lens whose forward expression is a bare reference sorts by that
      column, in the direction asked, for every direction.
    * `sort_forward_expression`: any other forward expression sorts by `build(lower(t))`, or is
      refused as `{:error, {:untranslatable, {why, build(n)}}}` by the first law's rule. The literal
      `nil` is not one of them: a lens whose forward expression is `nil` has no forward lens and is
      refused as such.
    * `sort_unknown_field`: a field with no lens is refused as `"it has no forward lens"`.

  Not proved, and not claimed:

    * `hydrate_refs/2` against the source. The walk of `Translate.filter/3` (its refusal of
      `exists/2`, `parent/1` and a reference through a relationship) is
      `translate_filter_walk_test.exs`'s; only the forward expression's refusal is shared with it,
      and that is proved here.
    * That Ash's own rendering of the `if` chain agrees with `Eval`'s `strangler_case`.
    * `Exists` and `Ash.CustomExpression` are traversed, not refused: an `Exists` in a forward
      expression reaches the source's filter and sort (valid Ash against the source's own
      relationships; `Eval` and the SQL printer refuse it, so the facade cannot read the rows).
      This is filed separately.
    * `Expr.map/2` descends into a `{key, value}` pair only when `key` is an atom, so a
      `strangler_case` pair with an integer or binary key (every legacy value of an integer or text
      column) is not walked: an expression in its result would be neither checked nor rewritten.
      `Lens.decode_lens/2` puts literals there, and so do these laws.
    * More than one sort entry, and a lens with no forward expression
      (`test/ash_strangler/translate_refusal_test.exs` measures both).
    * A `:call` named `:type` that is not a `[:cast, e, type]` (any other argument list), and a
      `strangler_case` whose results are expressions (`Lens.decode_lens/2` builds literals).

  How it is proved. `postlude_translate_refusal/TranslateRefusal.lean` states the trees as an
  inductive predicate (`Tr`, with `TrL` for argument lists and `PL` for the pairs of a case) and
  derives it once from `tree?/1`. One induction relates the spec's `refusal` to the code's
  (`Translate.refusal/1`, a partial fixpoint over the Ash structs, so a proof is about the calls
  that return): either both find nothing, or both find the same call, and the message and the node
  are the ones `why/1` and `build/1` give. A second induction relates `lower/1` to the code's
  `Expr.map/2` with `ash_node/1`: for every depth from a bound on, the mapped tree is the built
  lowered tree, and the `if` chain is the fold the code runs over the reversed pairs. The sort laws
  then follow from `sort_entry/2` and the two results of `ash_expression/1`.
  """

  use ExUnit.Case, async: false
  use Lynx.Case

  @tag timeout: :infinity

  alias Ash.Query.{BooleanExpression, Call, Exists, Not, Ref}
  alias AshStrangler.{Lens, Translate}

  @no_spelling [
    :strangler_ext,
    :strangler_ext_state,
    :strangler_hold,
    :strangler_touch,
    :strangler_v8,
    :strangler_v8_part,
    :at_zone,
    :fragment
  ]

  # --- the trees ---------------------------------------------------------------

  defp lit?(v), do: is_atom(v) or is_integer(v) or is_binary(v)

  # A well-formed compact tree. A `:call` is never named `:strangler_case` (that is `:case`) or
  # `:type` (that is `:cast`).
  defp tree?([:ref, a]), do: is_atom(a)
  defp tree?([:lit, v]), do: lit?(v)
  defp tree?([:call, n, args]), do: plain?(n) and trees?(args)
  defp tree?([:op, n, args]), do: plain?(n) and trees?(args)
  defp tree?([:cast, e, type]), do: tree?(e) and lit?(type)
  defp tree?([:bool, op, l, r]), do: (op == :and or op == :or) and tree?(l) and tree?(r)
  defp tree?([:not, e]), do: tree?(e)
  defp tree?([:list, es]), do: trees?(es)
  defp tree?([:if, c, a, b]), do: tree?(c) and tree?(a) and tree?(b)
  defp tree?([:exists, e]), do: tree?(e)
  defp tree?([:custom, e]), do: tree?(e)
  defp tree?([:case, s, pairs, d]), do: tree?(s) and pairs?(pairs) and lit?(d)
  defp tree?(_other), do: false

  defp plain?(n), do: is_atom(n) and n != :strangler_case and n != :type

  defp trees?([]), do: true
  defp trees?([t | rest]), do: tree?(t) and trees?(rest)
  defp trees?(_other), do: false

  defp pairs?([]), do: true
  defp pairs?([[m, r] | rest]), do: lit?(m) and lit?(r) and pairs?(rest)
  defp pairs?(_other), do: false

  defp call(name, args, operator?),
    do: %Call{name: name, args: args, operator?: operator?, relationship_path: []}

  # The Ash expression a compact tree stands for.
  defp build([:ref, a]), do: %Ref{attribute: a, relationship_path: []}
  defp build([:lit, v]), do: v
  defp build([:call, n, args]), do: call(n, build_all(args), false)
  defp build([:op, n, args]), do: call(n, build_all(args), true)
  defp build([:bool, op, l, r]), do: %BooleanExpression{op: op, left: build(l), right: build(r)}
  defp build([:cast, e, type]), do: call(:type, [build(e), type], false)
  defp build([:not, e]), do: %Not{expression: build(e)}
  defp build([:list, es]), do: build_all(es)

  defp build([:if, c, a, b]),
    do: call(:if, [build(c), [do: build(a), else: build(b)]], false)

  defp build([:exists, e]), do: %Exists{path: [:rel], expr: build(e), at_path: []}
  defp build([:custom, e]), do: %Ash.CustomExpression{expression: build(e)}

  defp build([:case, s, pairs, d]),
    do: call(:strangler_case, [build(s), build_pairs(pairs), d], false)

  defp build_all([]), do: []
  defp build_all([t | rest]), do: [build(t) | build_all(rest)]

  defp build_pairs([]), do: []
  defp build_pairs([[m, r] | rest]), do: [{m, r} | build_pairs(rest)]

  # --- the spec ----------------------------------------------------------------

  # The first call with no Ash spelling, children before their parent, arguments left to right.
  defp refusal([:call, n, args] = t), do: refusal_all(args) || own(n, t)
  defp refusal([:op, n, args] = t), do: refusal_all(args) || own(n, t)
  defp refusal([:cast, e, type] = t), do: refusal(e) || if(is_binary(type), do: t, else: nil)
  defp refusal([:bool, _op, l, r]), do: refusal(l) || refusal(r)
  defp refusal([:not, e]), do: refusal(e)
  defp refusal([:list, es]), do: refusal_all(es)
  defp refusal([:if, c, a, b]), do: refusal(c) || refusal(a) || refusal(b)
  defp refusal([:exists, e]), do: refusal(e)
  defp refusal([:custom, e]), do: refusal(e)
  defp refusal([:case, s, _pairs, _default]), do: refusal(s)
  defp refusal(_leaf), do: nil

  defp refusal_all([]), do: nil
  defp refusal_all([t | rest]), do: refusal(t) || refusal_all(rest)

  defp own(n, t), do: if(n in @no_spelling, do: t, else: nil)

  # The reason a refused call gives.
  defp why([:call, n, _args]), do: Atom.to_string(n) <> " has no Ash expression"
  defp why([:op, n, _args]), do: Atom.to_string(n) <> " has no Ash expression"
  defp why([:cast, _e, type]), do: "a cast to the Postgres type \"" <> type <> "\""

  # `t` with every `strangler_case` replaced by its `if` chain.
  defp lower([:call, n, args]), do: [:call, n, lower_all(args)]
  defp lower([:op, n, args]), do: [:op, n, lower_all(args)]
  defp lower([:bool, op, l, r]), do: [:bool, op, lower(l), lower(r)]
  defp lower([:cast, e, type]), do: [:cast, lower(e), type]
  defp lower([:not, e]), do: [:not, lower(e)]
  defp lower([:list, es]), do: [:list, lower_all(es)]
  defp lower([:if, c, a, b]), do: [:if, lower(c), lower(a), lower(b)]
  defp lower([:exists, e]), do: [:exists, lower(e)]
  defp lower([:custom, e]), do: [:custom, lower(e)]

  defp lower([:case, s, pairs, d]),
    do: chain(lower(s), pairs, if(d == :none, do: nil, else: d))

  defp lower(leaf), do: leaf

  defp lower_all([]), do: []
  defp lower_all([t | rest]), do: [lower(t) | lower_all(rest)]

  defp chain(_subject, [], otherwise), do: [:lit, otherwise]

  defp chain(subject, [[m, r] | rest], otherwise),
    do: [:if, [:op, :==, [subject, [:lit, m]]], [:lit, r], chain(subject, rest, otherwise)]

  # No `strangler_case`, and no call with no Ash spelling.
  defp clean?(t), do: refusal(t) == nil and no_case?(t)

  defp no_case?([:case | _]), do: false
  defp no_case?([:call, _n, args]), do: no_case_all?(args)
  defp no_case?([:op, _n, args]), do: no_case_all?(args)
  defp no_case?([:bool, _op, l, r]), do: no_case?(l) and no_case?(r)
  defp no_case?([:cast, e, _type]), do: no_case?(e)
  defp no_case?([:not, e]), do: no_case?(e)
  defp no_case?([:list, es]), do: no_case_all?(es)
  defp no_case?([:if, c, a, b]), do: no_case?(c) and no_case?(a) and no_case?(b)
  defp no_case?([:exists, e]), do: no_case?(e)
  defp no_case?([:custom, e]), do: no_case?(e)
  defp no_case?(_leaf), do: true

  defp no_case_all?([]), do: true
  defp no_case_all?([t | rest]), do: no_case?(t) and no_case_all?(rest)

  defp bare_ref?([:ref, _a]), do: true
  defp bare_ref?(_other), do: false

  # A lens whose forward expression is `nil` has none (`Translate.sort/2` refuses it).
  defp nil_lit?([:lit, nil]), do: true
  defp nil_lit?(_other), do: false

  defp lens(forward), do: %Lens{forward: forward, combinator: :rename}

  laws "translate refusal, any forward expression",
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

    # `refusal/1` walks a tree of Ash structs, which Lean cannot see shrinking; a call it cannot
    # finish raises, and a proof is about the calls that return.
    termination_suffix(&AshStrangler.Translate.refusal/1, ~LEAN"partial_fixpoint", recur: true)

    postlude(["postlude_translate_refusal"])

    law(ash_expression_refuses(t),
      requires: tree?(t) and refusal(t) != nil,
      ensures:
        Translate.ash_expression(build(t)) === {:error, {why(refusal(t)), build(refusal(t))}},
      proof: ~LEAN"""
      exact Elixir.AshStrangler.TranslateRefusal.ash_expression_refuses_law t canonical_t requires
      """
    )

    law(ash_expression_rewrites(t),
      requires: tree?(t) and refusal(t) == nil,
      ensures: Translate.ash_expression(build(t)) === {:ok, build(lower(t))} and clean?(lower(t)),
      proof: ~LEAN"""
      exact Elixir.AshStrangler.TranslateRefusal.ash_expression_rewrites_law t canonical_t requires
      """
    )

    law(sort_simple_reference(a, column, direction),
      requires: is_atom(a) and is_atom(column) and is_atom(direction),
      ensures:
        Translate.sort(%{a => lens(%Ref{attribute: column, relationship_path: []})}, [
          {a, direction}
        ]) === {:ok, [{column, direction}]},
      proof: ~LEAN"""
      exact Elixir.AshStrangler.TranslateRefusal.sort_simple_reference_law a column direction canonical_a canonical_column canonical_direction requires
      """
    )

    law(sort_forward_expression(a, t, direction),
      requires:
        is_atom(a) and tree?(t) and not bare_ref?(t) and not nil_lit?(t) and is_atom(direction),
      ensures:
        Translate.sort(%{a => lens(build(t))}, [{a, direction}]) ===
          if(refusal(t) == nil,
            do: {:ok, [{build(lower(t)), direction}]},
            else: {:error, {:untranslatable, {why(refusal(t)), build(refusal(t))}}}
          ),
      proof: ~LEAN"""
      exact Elixir.AshStrangler.TranslateRefusal.sort_forward_expression_law a t direction canonical_a canonical_t canonical_direction requires
      """
    )

    law(sort_unknown_field(a, b, t, direction),
      requires: is_atom(a) and is_atom(b) and a != b and tree?(t) and is_atom(direction),
      ensures:
        Translate.sort(%{a => lens(build(t))}, [{b, direction}]) ===
          {:error, {:untranslatable, {"it has no forward lens", b}}},
      proof: ~LEAN"""
      exact Elixir.AshStrangler.TranslateRefusal.sort_unknown_field_law a b t direction canonical_a canonical_b canonical_t canonical_direction requires
      """
    )
  end
end

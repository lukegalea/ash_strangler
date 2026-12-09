defmodule AshStrangler.Laws.UuidV8Test do
  @moduledoc """
  What this law set attempts: one part of every 32-bit width round-trips through the
  packer. For every integer `part` in the signed 32-bit range, `decode/4` of `encode/4`
  of `[part]` is `{:ok, [part]}`.

  STATUS (2026-12-09): the law translates and reaches a real Lean goal; the proof is
  open. `encode/4` needed value-path seams (`pack_payload/2`, `strip_hyphens/1` — the
  stdlib `Enum.zip/2` recurses across modules, which the translator refuses, and
  `String.replace/3` compiles a Regex) and six error-path cutoffs (`Kernel.inspect/1,2`,
  `Kernel.struct!/2`, `String.Chars`, `Inspect`, `ArgumentError.exception/1`) plus
  `Range.size/1` for `Enum.sum/1`'s generic Range clause (unreachable for this law's
  list input). Each cutoff's unreachability is a proof obligation the law still owes.
  What remains is bit-level lemma work in Lynx's Bool-list bit model
  (`Lynx.Term.Bitstring.Construction` has the equations, no simp theory yet).
  """

  use ExUnit.Case, async: false
  use Lynx.Case

  @tag timeout: :infinity

  alias AshStrangler.UuidV8

  laws "uuid v8 part round trip",
    options: [maxHeartbeats: 4_000_000, maxRecDepth: 40_000] do
    cutoff_impls(Enumerable, except: [List])
    cutoff(&Elixir.Kernel.inspect/1)
    cutoff(&Elixir.Kernel.inspect/2)
    cutoff(&Elixir.Kernel.struct!/2)
    cutoff(Elixir.String.Chars)
    cutoff(Elixir.Inspect)
    cutoff(&Elixir.ArgumentError.exception/1)
    cutoff(&Elixir.Range.size/1)

    law(part_round_trip_32(part),
      requires: is_integer(part) and part >= -2_147_483_648 and part <= 2_147_483_647,
      ensures: UuidV8.decode(0, 1, [32], UuidV8.encode(0, 1, [32], [part])) == {:ok, [part]},
      proof: ~LEAN"""
      exact ⟨0, fun _ _ => by
        cases part with
        | integer n =>
          have hfn : Erlang.erlang.«/=/2» (Lynx.Term.atom "false") (Lynx.Term.atom "nil") = Except.ok (Lynx.Term.atom "true") := by
            simp [Erlang.erlang.«/=/2», Lynx.Term.compare_atoms]
          have hff : Erlang.erlang.«/=/2» (Lynx.Term.atom "false") (Lynx.Term.atom "false") = Except.ok (Lynx.Term.atom "false") := by
            simp [Erlang.erlang.«/=/2», Lynx.Term.compare_atoms]
          simp only [hfn, hff, Lynx.apply_eq, «part_round_trip_32:ensures/1», AshStrangler.UuidV8.«encode/4», AshStrangler.UuidV8.«check_header!/3», Lynx.Except.andAlso, Erlang.erlang.«is_integer/1».eq_1, Lynx.Term.true, ↓Lynx.Except.bindReturned, Erlang.erlang.«>=/2_integers», Std.le_refl, ↓reduceIte, Erlang.erlang.«=</2_integers», Int.zero_le_ofNat, Int.reduceLE, Erlang.erlang.«==/2», Lynx.Term.equal_eq_decide, Lynx.Term.compare_eq_nil, reduceCtorEq, decide_false, Bool.false_eq_true, Lynx.Term.false, Lynx.Except.pure_eq_ok, Elixir.Enum.«any?/2», Erlang.erlang.«is_list/1».eq_2, ↓Lynx.Except.guardReturned, Elixir.Enum.«predicate_list/3», Erlang.program.«Elixir.AshStrangler.UuidV8:-check_header!/3-fun-0-/1».pure, AshStrangler.UuidV8.«-check_header!/3-fun-0-/1», Erlang.erlang.«=:=/2_integers», Int.reduceEq, Erlang.erlang.«=:=/2_self», Lynx.Term.isMember_cons, Lynx.Term.compareExact_self, Lynx.Term.compare_self, decide_true, Lynx.Except.orElse_false, Elixir.Enum.«sum/1», Elixir.Enum.«-sum/1-lists^foldl/2-/2», Lynx.Term.compare_integers, Erlang.erlang.«bsl/2», Lynx.Term.getMapKeys, Erlang.erlang.«>/2», Ordering.isGT_iff_eq_gt, Fin.isValue, bind_assoc, Lynx.Except.guard_eq, Lynx.Except.tryWith, Erlang.erlang.«length/1», Int.zero_add, Erlang.erlang.«/=/2_integers», Erlang.program.«Elixir.AshStrangler.UuidV8:-encode/4-fun-0-/1».pure, AshStrangler.UuidV8.«-encode/4-fun-0-/1», Lynx.Term.compare_eq_atom, AshStrangler.UuidV8.«pack_payload/2», AshStrangler.UuidV8.«offset!/2», ↓Erlang.erlang.«-/2_integers», Int.reduceSub, Erlang.erlang.«+/2», Lynx.Except.throw_eq_error, Option.bind_eq_bind, Erlang.erlang.«bit_size/1», Erlang.erlang.«-/2», AshStrangler.UuidV8.«format/1», decide_eq_true_eq]
        | _ => simp [«part_round_trip_32:requires/1»] at requires⟩
      """
    )
  end
end

-- SPDX-FileCopyrightText: 2026 Luke Galea
--
-- SPDX-License-Identifier: MIT

module
public import Lynx
public import Elixir.AshStrangler.Eval
public import Elixir.AshStrangler.Lens
public import Erlang.program
public import LensCommon
public import Scalar
@[expose] public section

set_option maxHeartbeats 8000000
set_option maxRecDepth 200000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Elixir.AshStrangler.LensSemi

open Lynx Lynx.Term
open Elixir.AshStrangler.LensRT

theorem collect_succ (d : Nat) (E p a : Term) :
    Elixir.AshStrangler.Expr.«collect_refs/3» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 1)) E p a
      = Elixir.AshStrangler.Expr.«collect_refs/3» (Lynx.Dispatcher.step Erlang.program.fun_table
          (some (Lynx.Dispatcher.ofTable Erlang.program.fun_table d))) E p a := rfl

syntax "lsimp" "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| lsimp [$ls,*]) => `(tactic| simp (config := {maxSteps := 600000, decide := true}) [$ls,*, Elixir.AshStrangler.Eval.«and3/2», Elixir.AshStrangler.Eval.«or3/2», Elixir.AshStrangler.Eval.«-eval/2-fun-0-/2», Elixir.AshStrangler.Eval.«-eval/2-fun-1-/2», collect_succ, Elixir.AshStrangler.Dsl.Combinators.«touch?/1», Erlang.erlang.«++/2», Elixir.AshStrangler.Lens.«coalesce_lens/1», Elixir.AshStrangler.Lens.«collapse_lens/2», Elixir.AshStrangler.Lens.«collapse_forward/1», Elixir.AshStrangler.Lens.«collapse_write/3», Elixir.AshStrangler.Lens.«collapse_value/4», Elixir.AshStrangler.Lens.«set_or_hold/5», Elixir.AshStrangler.Lens.«hold/3», Elixir.AshStrangler.Lens.«touches?/1», Elixir.AshStrangler.Lens.«guard_refs/1», Elixir.AshStrangler.Lens.«column_ref/1», Elixir.AshStrangler.Lens.«attr_ref/1», Elixir.AshStrangler.Lens.«call/3», Elixir.AshStrangler.Lens.«call/2», Elixir.AshStrangler.Lens.«-collapse_columns/1-fun-0-/1», Elixir.AshStrangler.Lens.«collapse_columns/1», Elixir.AshStrangler.Lens.«collapse_writes/2», Elixir.AshStrangler.Lens.«-collapse_writes/2-fun-0-/3», Elixir.AshStrangler.Lens.«-collapse_lens/2-fun-0-/2», Elixir.AshStrangler.Lens.«-collapse_lens/2-fun-1-/1», Elixir.AshStrangler.Lens.«-collapse_forward/1-fun-0-/1», Elixir.AshStrangler.Lens.«-collapse_forward/1-fun-1-/1», Elixir.AshStrangler.Lens.«-collapse_forward/1-fun-2-/2», Elixir.AshStrangler.Lens.«-collapse_write/3-fun-0-/1», Elixir.AshStrangler.Lens.«-collapse_write/3-fun-1-/2», Elixir.AshStrangler.Lens.«-collapse_write/3-fun-2-/5», Elixir.AshStrangler.Lens.«-touches?/1-fun-0-/1», Elixir.AshStrangler.Lens.«-touches?/1-fun-1-/1», Elixir.AshStrangler.Expr.«refs/1», Elixir.AshStrangler.Lens.«classify/1», Lynx.Term.getMapKeys, Elixir.AshStrangler.Eval.«forward/3», Elixir.AshStrangler.Eval.«put/3», Elixir.Enum.«find_value/2», Elixir.Enum.«find_value/3», Elixir.Keyword.«get_lazy/3», Elixir.Enum.«find_value_list/3», Elixir.AshStrangler.Eval.«context/2», Erlang.erlang.«is_function/2», Erlang.erlang.«is_atom/1», Erlang.erlang.«is_list/1», Erlang.erlang.«=:=/2», Erlang.lists.«keyfind/3», Lynx.Except.andAlso, Lynx.Except.orElse, eval_succ, Elixir.AshStrangler.Eval.«eval/2», Lynx.Dispatcher.step, Elixir.AshStrangler.Eval.«not3/1», Erlang.erlang.«not/1», Elixir.AshStrangler.Eval.«-forward/3-fun-0-/2», Elixir.AshStrangler.Eval.«-forward/3-fun-1-/2», Elixir.AshStrangler.Eval.«-put/3-fun-0-/2», Elixir.AshStrangler.Eval.«-put/3-fun-1-/2», Elixir.AshStrangler.Eval.«forbidden/2», Elixir.AshStrangler.Eval.«fetch!/2», Elixir.Keyword.«get/2», Elixir.Keyword.«get/3», Elixir.Enum.«map/2», Elixir.Enum.«-map/2-lists^map/1-/2», Lynx.Term.mapLookup, Lynx.Term.mapPut, Lynx.Except.tryWith_ok, Lynx.Except.tryWith_error, Erlang.maps.«find/2», Erlang.maps.«put/3», Elixir.Map.«get/2», Elixir.Map.«get/3», Erlang.erlang.«==/2», Erlang.erlang.«/=/2», arith_mul, arith_add, arith_sub, Elixir.AshStrangler.Eval.«-eval/2-fun-7-/3», Elixir.AshStrangler.Eval.«-eval/2-fun-8-/2», Elixir.AshStrangler.Eval.«-eval/2-fun-9-/2», Elixir.AshStrangler.Eval.«-eval/2-fun-4-/3», Elixir.AshStrangler.Eval.«compare/3», Elixir.AshStrangler.Eval.«normalize/1», Elixir.AshStrangler.Eval.«order/2», Lynx.Term.list, arith_nl, scT, refT, notT, callT, optsT, optsP, Elixir.Enum.«-flat_map/2-lists^foldl/2-/3», Elixir.Enum.«-join/2-lists^foldl/2-/3», Elixir.Enum.«-map/2-lists^foldl/2-/3», Elixir.Enum.«-map_intersperse/3-lists^foldl/2-/3», Elixir.Enum.«-reduce/2-lists^foldl/2-/3», Elixir.Enum.«-reduce/3-lists^foldl/2-/3», Elixir.Enum.«-reject/2-lists^foldl/2-/3», Elixir.Enum.«-reverse/1-lists^foldl/2-/3», Elixir.Enum.«-sort/2-lists^foldl/2-/3», Elixir.Enum.«-split_with/2-lists^foldl/2-/3», Elixir.Enum.«-uniq_by/2-lists^foldl/2-/3», Elixir.Enum.«-any?/2-fun-0-/3», Elixir.Enum.«-find/3-fun-0-/3», Elixir.Enum.«-find_value/3-fun-0-/3», Elixir.Enum.«flat_reverse/2», Elixir.Enum.«-join/2-fun-0-/3», Elixir.Enum.«-map/2-fun-0-/3», Elixir.Enum.«-map_intersperse/3-fun-0-/4», Elixir.Enum.«-map_join/3-fun-0-/2», Elixir.Enum.«-split_with/2-fun-0-/3», Elixir.Enum.«-reduce/2-fun-0-/3», Elixir.Enum.«-flat_map/2-anonymous-2-/4», Elixir.Enum.«-join/2-anonymous-2-/4», Elixir.Enum.«-map/2-anonymous-3-/4», Elixir.Enum.«-map_intersperse/3-anonymous-2-/4», Elixir.Enum.«-reduce/2-anonymous-2-/4», Elixir.Enum.«-reduce/3-fun-0-/4», Elixir.Enum.«-reject/2-anonymous-2-/4», Elixir.Enum.«-reverse/1-anonymous-2-/4», Elixir.Enum.«-sort/2-anonymous-2-/4», Elixir.Enum.«-split_with/2-anonymous-2-/4», Elixir.Enum.«-uniq_by/2-anonymous-2-/4», Elixir.Enum.«-reject/2-fun-0-/3», Elixir.Enum.«-reverse/1-fun-0-/2», Elixir.Enum.«erlang:=</2», Elixir.Enum.«to_sort_fun/1», Elixir.Enum.«erlang:>=/2», Elixir.Enum.«-to_sort_fun/1-fun-0-/3», Elixir.Enum.«-to_sort_fun/1-fun-1-/3», Elixir.Enum.«-to_sort_fun/1-fun-2-/3», Elixir.Enum.«-uniq/1-fun-0-/1», Elixir.Enum.«-uniq_by/2-fun-0-/3», Elixir.Enum.«entry_to_string/1», Elixir.Enum.«predicate_list/3», Elixir.Enum.«predicate_range/5», Elixir.Enum.«find_list/3», Elixir.Enum.«join_non_empty_list/3», Elixir.Enum.«map_range/4», Elixir.Enum.«map_intersperse_list/3», Elixir.Enum.«reduce_range/5», Elixir.Enum.«-flat_map/2-anonymous-1-/3», Elixir.Enum.«-flat_map/2-anonymous-3-/3», Elixir.Enum.«-join/2-anonymous-1-/3», Elixir.Enum.«-join/2-anonymous-3-/3», Elixir.Enum.«-map/2-anonymous-2-/3», Elixir.Enum.«-map/2-anonymous-4-/3», Elixir.Enum.«-map_intersperse/3-anonymous-1-/3», Elixir.Enum.«-map_intersperse/3-anonymous-3-/3», Elixir.Enum.«-reduce/2-anonymous-1-/3», Elixir.Enum.«-reduce/2-anonymous-3-/3», Elixir.Enum.«-reduce/3-anonymous-1-/3», Elixir.Enum.«-reduce/3-anonymous-2-/3», Elixir.Enum.«-reject/2-anonymous-1-/3», Elixir.Enum.«-reject/2-anonymous-3-/3», Elixir.Enum.«-reverse/1-anonymous-1-/3», Elixir.Enum.«-reverse/1-anonymous-3-/3», Elixir.Enum.«-sort/2-anonymous-1-/3», Elixir.Enum.«-sort/2-anonymous-3-/3», Elixir.Enum.«-split_with/2-anonymous-1-/3», Elixir.Enum.«-split_with/2-anonymous-3-/3», Elixir.Enum.«-uniq_by/2-anonymous-1-/3», Elixir.Enum.«-uniq_by/2-anonymous-3-/3», Elixir.Enum.«reject_list/2», Elixir.Enum.«sort_reducer/3», Elixir.Enum.«uniq_list/3», Elixir.Enum.«any?/2», Elixir.Enum.«find/3», Elixir.Enum.«map_intersperse/3», Elixir.Enum.«split_with/2», Elixir.Enum.«reduce/2», Elixir.Enum.«reduce/3», Elixir.Enum.«reject/2», Elixir.Enum.«reverse/1», Elixir.Enum.«-sort/2-fun-0-/3», Elixir.Enum.«uniq_by/2», Elixir.Enum.«join_list/2», Elixir.Enum.«find/2», Elixir.Enum.«join/2», Elixir.Enum.«map_join/3», Elixir.Enum.«to_list/1», Elixir.Enum.«uniq/1», Elixir.Enum.«sort_merge/3», Elixir.Enum.«-flat_map/2-fun-0-/3», Elixir.Enum.«flat_map_list/2», Elixir.Enum.«sort_terminator/2», Elixir.Enum.«flat_map/2», Elixir.Enum.«sort/2», Elixir.Enum.«sort/1», Elixir.Keyword.«-keys/1-lists^map/1-/2», Elixir.Keyword.«fetch/2», Elixir.Keyword.«-keys/1-fun-0-/1», Elixir.Keyword.«keys/1», Erlang.lists.«reverse/1», Erlang.lists.«sort/2», Elixir.AshStrangler.Expr.«collect_refs/3», Elixir.AshStrangler.Expr.«-collect_refs/3-fun-0-/3», Elixir.AshStrangler.Expr.«-collect_refs/3-fun-1-/3», Elixir.AshStrangler.Twin.«columns/1», Elixir.AshStrangler.Twin.«-columns/1-fun-0-/1», Elixir.AshStrangler.Twin.«Elixir.Kernel:inspect/1», Elixir.AshStrangler.Twin.«unknown_attribute_message/2», Elixir.AshStrangler.Twin.«column!/2»])

theorem cmp_atom_eq (a : String) (h1 : a ≠ "nil") (h2 : a ≠ "true") (h3 : a ≠ "false") :
    Elixir.AshStrangler.Eval.«compare/3» (Term.atom "==") (Term.atom a) (Term.atom a) = .ok (Term.atom "true") := by
  simp [Elixir.AshStrangler.Eval.«compare/3», Elixir.AshStrangler.Eval.«normalize/1», Elixir.AshStrangler.Eval.«order/2», Erlang.erlang.«is_atom/1», Erlang.erlang.«=:=/2», Erlang.erlang.«=/=/2», Erlang.erlang.«atom_to_binary/1», Erlang.erlang.«atom_to_binary/2», Erlang.erlang.«==/2», Lynx.Except.guard, Lynx.Except.andAlso, Lynx.Term.getMapKeys, h1, h2, h3]

theorem cmp_atom_ne (a b : String) (h : a ≠ b) (h1 : a ≠ "nil") (h2 : a ≠ "true") (h3 : a ≠ "false") (g1 : b ≠ "nil") (g2 : b ≠ "true") (g3 : b ≠ "false") :
    Elixir.AshStrangler.Eval.«compare/3» (Term.atom "==") (Term.atom a) (Term.atom b) = .ok (Term.atom "false") := by
  simp [Elixir.AshStrangler.Eval.«compare/3», Elixir.AshStrangler.Eval.«normalize/1», Elixir.AshStrangler.Eval.«order/2», Erlang.erlang.«is_atom/1», Erlang.erlang.«=:=/2», Erlang.erlang.«=/=/2», Erlang.erlang.«atom_to_binary/1», Erlang.erlang.«atom_to_binary/2», Erlang.erlang.«==/2», Erlang.erlang.«</2», Lynx.Except.guard, Lynx.Except.andAlso, Lynx.Term.getMapKeys, Lynx.Term.binary_compare_eq, String.toByteArray_inj, h, h1, h2, h3, g1, g2, g3]
  split <;> simp

syntax "csimp" "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| csimp [$ls,*]) => `(tactic| simp (config := {maxSteps := 600000}) [$ls,*, cmp_atom_eq, cmp_atom_ne, Elixir.AshStrangler.Eval.«and3/2», Elixir.AshStrangler.Eval.«or3/2», Elixir.AshStrangler.Eval.«-eval/2-fun-0-/2», Elixir.AshStrangler.Eval.«-eval/2-fun-1-/2», collect_succ, Elixir.AshStrangler.Dsl.Combinators.«touch?/1», Erlang.erlang.«++/2», Elixir.AshStrangler.Lens.«coalesce_lens/1», Elixir.AshStrangler.Lens.«collapse_lens/2», Elixir.AshStrangler.Lens.«collapse_forward/1», Elixir.AshStrangler.Lens.«collapse_write/3», Elixir.AshStrangler.Lens.«collapse_value/4», Elixir.AshStrangler.Lens.«set_or_hold/5», Elixir.AshStrangler.Lens.«hold/3», Elixir.AshStrangler.Lens.«touches?/1», Elixir.AshStrangler.Lens.«guard_refs/1», Elixir.AshStrangler.Lens.«column_ref/1», Elixir.AshStrangler.Lens.«attr_ref/1», Elixir.AshStrangler.Lens.«call/3», Elixir.AshStrangler.Lens.«call/2», Elixir.AshStrangler.Lens.«-collapse_columns/1-fun-0-/1», Elixir.AshStrangler.Lens.«collapse_columns/1», Elixir.AshStrangler.Lens.«collapse_writes/2», Elixir.AshStrangler.Lens.«-collapse_writes/2-fun-0-/3», Elixir.AshStrangler.Lens.«-collapse_lens/2-fun-0-/2», Elixir.AshStrangler.Lens.«-collapse_lens/2-fun-1-/1», Elixir.AshStrangler.Lens.«-collapse_forward/1-fun-0-/1», Elixir.AshStrangler.Lens.«-collapse_forward/1-fun-1-/1», Elixir.AshStrangler.Lens.«-collapse_forward/1-fun-2-/2», Elixir.AshStrangler.Lens.«-collapse_write/3-fun-0-/1», Elixir.AshStrangler.Lens.«-collapse_write/3-fun-1-/2», Elixir.AshStrangler.Lens.«-collapse_write/3-fun-2-/5», Elixir.AshStrangler.Lens.«-touches?/1-fun-0-/1», Elixir.AshStrangler.Lens.«-touches?/1-fun-1-/1», Elixir.AshStrangler.Expr.«refs/1», Elixir.AshStrangler.Lens.«classify/1», Lynx.Term.getMapKeys, Elixir.AshStrangler.Eval.«forward/3», Elixir.AshStrangler.Eval.«put/3», Elixir.Enum.«find_value/2», Elixir.Enum.«find_value/3», Elixir.Keyword.«get_lazy/3», Elixir.Enum.«find_value_list/3», Elixir.AshStrangler.Eval.«context/2», Erlang.erlang.«is_function/2», Erlang.erlang.«is_atom/1», Erlang.erlang.«is_list/1», Erlang.erlang.«=:=/2», Erlang.lists.«keyfind/3», Lynx.Except.andAlso, Lynx.Except.orElse, eval_succ, Elixir.AshStrangler.Eval.«eval/2», Lynx.Dispatcher.step, Elixir.AshStrangler.Eval.«not3/1», Erlang.erlang.«not/1», Elixir.AshStrangler.Eval.«-forward/3-fun-0-/2», Elixir.AshStrangler.Eval.«-forward/3-fun-1-/2», Elixir.AshStrangler.Eval.«-put/3-fun-0-/2», Elixir.AshStrangler.Eval.«-put/3-fun-1-/2», Elixir.AshStrangler.Eval.«forbidden/2», Elixir.AshStrangler.Eval.«fetch!/2», Elixir.Keyword.«get/2», Elixir.Keyword.«get/3», Elixir.Enum.«map/2», Elixir.Enum.«-map/2-lists^map/1-/2», Lynx.Term.mapLookup, Lynx.Term.mapPut, Lynx.Except.tryWith_ok, Lynx.Except.tryWith_error, Erlang.maps.«find/2», Erlang.maps.«put/3», Elixir.Map.«get/2», Elixir.Map.«get/3», Erlang.erlang.«==/2», Erlang.erlang.«/=/2», arith_mul, arith_add, arith_sub, Elixir.AshStrangler.Eval.«-eval/2-fun-7-/3», Elixir.AshStrangler.Eval.«-eval/2-fun-8-/2», Elixir.AshStrangler.Eval.«-eval/2-fun-9-/2», Elixir.AshStrangler.Eval.«-eval/2-fun-4-/3», Lynx.Term.list, arith_nl, scT, refT, notT, callT, optsT, optsP, Elixir.Enum.«-flat_map/2-lists^foldl/2-/3», Elixir.Enum.«-join/2-lists^foldl/2-/3», Elixir.Enum.«-map/2-lists^foldl/2-/3», Elixir.Enum.«-map_intersperse/3-lists^foldl/2-/3», Elixir.Enum.«-reduce/2-lists^foldl/2-/3», Elixir.Enum.«-reduce/3-lists^foldl/2-/3», Elixir.Enum.«-reject/2-lists^foldl/2-/3», Elixir.Enum.«-reverse/1-lists^foldl/2-/3», Elixir.Enum.«-sort/2-lists^foldl/2-/3», Elixir.Enum.«-split_with/2-lists^foldl/2-/3», Elixir.Enum.«-uniq_by/2-lists^foldl/2-/3», Elixir.Enum.«-any?/2-fun-0-/3», Elixir.Enum.«-find/3-fun-0-/3», Elixir.Enum.«-find_value/3-fun-0-/3», Elixir.Enum.«flat_reverse/2», Elixir.Enum.«-join/2-fun-0-/3», Elixir.Enum.«-map/2-fun-0-/3», Elixir.Enum.«-map_intersperse/3-fun-0-/4», Elixir.Enum.«-map_join/3-fun-0-/2», Elixir.Enum.«-split_with/2-fun-0-/3», Elixir.Enum.«-reduce/2-fun-0-/3», Elixir.Enum.«-flat_map/2-anonymous-2-/4», Elixir.Enum.«-join/2-anonymous-2-/4», Elixir.Enum.«-map/2-anonymous-3-/4», Elixir.Enum.«-map_intersperse/3-anonymous-2-/4», Elixir.Enum.«-reduce/2-anonymous-2-/4», Elixir.Enum.«-reduce/3-fun-0-/4», Elixir.Enum.«-reject/2-anonymous-2-/4», Elixir.Enum.«-reverse/1-anonymous-2-/4», Elixir.Enum.«-sort/2-anonymous-2-/4», Elixir.Enum.«-split_with/2-anonymous-2-/4», Elixir.Enum.«-uniq_by/2-anonymous-2-/4», Elixir.Enum.«-reject/2-fun-0-/3», Elixir.Enum.«-reverse/1-fun-0-/2», Elixir.Enum.«erlang:=</2», Elixir.Enum.«to_sort_fun/1», Elixir.Enum.«erlang:>=/2», Elixir.Enum.«-to_sort_fun/1-fun-0-/3», Elixir.Enum.«-to_sort_fun/1-fun-1-/3», Elixir.Enum.«-to_sort_fun/1-fun-2-/3», Elixir.Enum.«-uniq/1-fun-0-/1», Elixir.Enum.«-uniq_by/2-fun-0-/3», Elixir.Enum.«entry_to_string/1», Elixir.Enum.«predicate_list/3», Elixir.Enum.«predicate_range/5», Elixir.Enum.«find_list/3», Elixir.Enum.«join_non_empty_list/3», Elixir.Enum.«map_range/4», Elixir.Enum.«map_intersperse_list/3», Elixir.Enum.«reduce_range/5», Elixir.Enum.«-flat_map/2-anonymous-1-/3», Elixir.Enum.«-flat_map/2-anonymous-3-/3», Elixir.Enum.«-join/2-anonymous-1-/3», Elixir.Enum.«-join/2-anonymous-3-/3», Elixir.Enum.«-map/2-anonymous-2-/3», Elixir.Enum.«-map/2-anonymous-4-/3», Elixir.Enum.«-map_intersperse/3-anonymous-1-/3», Elixir.Enum.«-map_intersperse/3-anonymous-3-/3», Elixir.Enum.«-reduce/2-anonymous-1-/3», Elixir.Enum.«-reduce/2-anonymous-3-/3», Elixir.Enum.«-reduce/3-anonymous-1-/3», Elixir.Enum.«-reduce/3-anonymous-2-/3», Elixir.Enum.«-reject/2-anonymous-1-/3», Elixir.Enum.«-reject/2-anonymous-3-/3», Elixir.Enum.«-reverse/1-anonymous-1-/3», Elixir.Enum.«-reverse/1-anonymous-3-/3», Elixir.Enum.«-sort/2-anonymous-1-/3», Elixir.Enum.«-sort/2-anonymous-3-/3», Elixir.Enum.«-split_with/2-anonymous-1-/3», Elixir.Enum.«-split_with/2-anonymous-3-/3», Elixir.Enum.«-uniq_by/2-anonymous-1-/3», Elixir.Enum.«-uniq_by/2-anonymous-3-/3», Elixir.Enum.«reject_list/2», Elixir.Enum.«sort_reducer/3», Elixir.Enum.«uniq_list/3», Elixir.Enum.«any?/2», Elixir.Enum.«find/3», Elixir.Enum.«map_intersperse/3», Elixir.Enum.«split_with/2», Elixir.Enum.«reduce/2», Elixir.Enum.«reduce/3», Elixir.Enum.«reject/2», Elixir.Enum.«reverse/1», Elixir.Enum.«-sort/2-fun-0-/3», Elixir.Enum.«uniq_by/2», Elixir.Enum.«join_list/2», Elixir.Enum.«find/2», Elixir.Enum.«join/2», Elixir.Enum.«map_join/3», Elixir.Enum.«to_list/1», Elixir.Enum.«uniq/1», Elixir.Enum.«sort_merge/3», Elixir.Enum.«-flat_map/2-fun-0-/3», Elixir.Enum.«flat_map_list/2», Elixir.Enum.«sort_terminator/2», Elixir.Enum.«flat_map/2», Elixir.Enum.«sort/2», Elixir.Enum.«sort/1», Elixir.Keyword.«-keys/1-lists^map/1-/2», Elixir.Keyword.«fetch/2», Elixir.Keyword.«-keys/1-fun-0-/1», Elixir.Keyword.«keys/1», Erlang.lists.«reverse/1», Erlang.lists.«sort/2», Elixir.AshStrangler.Expr.«collect_refs/3», Elixir.AshStrangler.Expr.«-collect_refs/3-fun-0-/3», Elixir.AshStrangler.Expr.«-collect_refs/3-fun-1-/3», Elixir.AshStrangler.Twin.«columns/1», Elixir.AshStrangler.Twin.«-columns/1-fun-0-/1», Elixir.AshStrangler.Twin.«Elixir.Kernel:inspect/1», Elixir.AshStrangler.Twin.«unknown_attribute_message/2», Elixir.AshStrangler.Twin.«column!/2»])

def colEntry : Term :=
  Lynx.Term.map
    [(Lynx.Term.atom "__spark_metadata__", Lynx.Term.atom "nil"),
      (Lynx.Term.atom "__struct__", Lynx.Term.atom "Elixir.AshStrangler.Collapse"),
      (Lynx.Term.atom "attribute", Lynx.Term.atom "s"),
      (Lynx.Term.atom "because", Lynx.Term.atom "nil"),
      (Lynx.Term.atom "hit_policy", Lynx.Term.atom "first"),
      (Lynx.Term.atom "read_only?", Lynx.Term.atom "false"),
      (Lynx.Term.atom "states",
        Lynx.Term.list
          [Lynx.Term.map
              [(Lynx.Term.atom "__spark_metadata__", Lynx.Term.atom "nil"),
                (Lynx.Term.atom "__struct__", Lynx.Term.atom "Elixir.AshStrangler.Collapse.State"),
                (Lynx.Term.atom "derived", Lynx.Term.atom "false"),
                (Lynx.Term.atom "representation", Lynx.Term.atom "nil"),
                (Lynx.Term.atom "set",
                  Lynx.Term.list
                    [Lynx.Term.tuple #[Lynx.Term.atom "processed", Lynx.Term.atom "true"],
                      Lynx.Term.tuple #[Lynx.Term.atom "verified", Lynx.Term.atom "true"]]),
                (Lynx.Term.atom "value", Lynx.Term.atom "active"),
                (Lynx.Term.atom "when",
                  Lynx.Term.map
                    [(Lynx.Term.atom "__struct__",
                        Lynx.Term.atom "Elixir.Ash.Query.BooleanExpression"),
                      (Lynx.Term.atom "left",
                        Lynx.Term.map
                          [(Lynx.Term.atom "__struct__", Lynx.Term.atom "Elixir.Ash.Query.Ref"),
                            (Lynx.Term.atom "attribute", Lynx.Term.atom "processed"),
                            (Lynx.Term.atom "bare?", Lynx.Term.atom "nil"),
                            (Lynx.Term.atom "combinations?", Lynx.Term.atom "false"),
                            (Lynx.Term.atom "input?", Lynx.Term.atom "nil"),
                            (Lynx.Term.atom "relationship_path", Lynx.Term.nil),
                            (Lynx.Term.atom "resource", Lynx.Term.atom "nil"),
                            (Lynx.Term.atom "simple_equality?", Lynx.Term.atom "nil")]),
                      (Lynx.Term.atom "op", Lynx.Term.atom "and"),
                      (Lynx.Term.atom "right",
                        Lynx.Term.map
                          [(Lynx.Term.atom "__struct__", Lynx.Term.atom "Elixir.Ash.Query.Ref"),
                            (Lynx.Term.atom "attribute", Lynx.Term.atom "verified"),
                            (Lynx.Term.atom "bare?", Lynx.Term.atom "nil"),
                            (Lynx.Term.atom "combinations?", Lynx.Term.atom "false"),
                            (Lynx.Term.atom "input?", Lynx.Term.atom "nil"),
                            (Lynx.Term.atom "relationship_path", Lynx.Term.nil),
                            (Lynx.Term.atom "resource", Lynx.Term.atom "nil"),
                            (Lynx.Term.atom "simple_equality?", Lynx.Term.atom "nil")])])],
            Lynx.Term.map
              [(Lynx.Term.atom "__spark_metadata__", Lynx.Term.atom "nil"),
                (Lynx.Term.atom "__struct__", Lynx.Term.atom "Elixir.AshStrangler.Collapse.State"),
                (Lynx.Term.atom "derived", Lynx.Term.atom "false"),
                (Lynx.Term.atom "representation", Lynx.Term.atom "nil"),
                (Lynx.Term.atom "set",
                  Lynx.Term.list
                    [Lynx.Term.tuple #[Lynx.Term.atom "processed", Lynx.Term.atom "true"],
                      Lynx.Term.tuple #[Lynx.Term.atom "verified", Lynx.Term.atom "false"]]),
                (Lynx.Term.atom "value", Lynx.Term.atom "terminated"),
                (Lynx.Term.atom "when",
                  Lynx.Term.map
                    [(Lynx.Term.atom "__struct__",
                        Lynx.Term.atom "Elixir.Ash.Query.BooleanExpression"),
                      (Lynx.Term.atom "left",
                        Lynx.Term.map
                          [(Lynx.Term.atom "__struct__", Lynx.Term.atom "Elixir.Ash.Query.Ref"),
                            (Lynx.Term.atom "attribute", Lynx.Term.atom "processed"),
                            (Lynx.Term.atom "bare?", Lynx.Term.atom "nil"),
                            (Lynx.Term.atom "combinations?", Lynx.Term.atom "false"),
                            (Lynx.Term.atom "input?", Lynx.Term.atom "nil"),
                            (Lynx.Term.atom "relationship_path", Lynx.Term.nil),
                            (Lynx.Term.atom "resource", Lynx.Term.atom "nil"),
                            (Lynx.Term.atom "simple_equality?", Lynx.Term.atom "nil")]),
                      (Lynx.Term.atom "op", Lynx.Term.atom "and"),
                      (Lynx.Term.atom "right",
                        Lynx.Term.map
                          [(Lynx.Term.atom "__struct__", Lynx.Term.atom "Elixir.Ash.Query.Not"),
                            (Lynx.Term.atom "expression",
                              Lynx.Term.map
                                [(Lynx.Term.atom "__struct__",
                                    Lynx.Term.atom "Elixir.Ash.Query.Ref"),
                                  (Lynx.Term.atom "attribute", Lynx.Term.atom "verified"),
                                  (Lynx.Term.atom "bare?", Lynx.Term.atom "nil"),
                                  (Lynx.Term.atom "combinations?", Lynx.Term.atom "false"),
                                  (Lynx.Term.atom "input?", Lynx.Term.atom "nil"),
                                  (Lynx.Term.atom "relationship_path", Lynx.Term.nil),
                                  (Lynx.Term.atom "resource", Lynx.Term.atom "nil"),
                                  (Lynx.Term.atom "simple_equality?", Lynx.Term.atom "nil")])])])],
            Lynx.Term.map
              [(Lynx.Term.atom "__spark_metadata__", Lynx.Term.atom "nil"),
                (Lynx.Term.atom "__struct__", Lynx.Term.atom "Elixir.AshStrangler.Collapse.State"),
                (Lynx.Term.atom "derived", Lynx.Term.atom "false"),
                (Lynx.Term.atom "representation", Lynx.Term.atom "nil"),
                (Lynx.Term.atom "set",
                  Lynx.Term.list
                    [Lynx.Term.tuple #[Lynx.Term.atom "processed", Lynx.Term.atom "false"],
                      Lynx.Term.tuple #[Lynx.Term.atom "verified", Lynx.Term.atom "false"]]),
                (Lynx.Term.atom "value", Lynx.Term.atom "draft"),
                (Lynx.Term.atom "when", Lynx.Term.atom "otherwise")]])]

def colL : Term :=
Lynx.Term.map
  [(Lynx.Term.atom "__struct__", Lynx.Term.atom "Elixir.AshStrangler.Lens"),
   (Lynx.Term.atom "opaque?", Lynx.Term.atom "false"),
   (Lynx.Term.atom "read_only?", Lynx.Term.atom "false"),
   (Lynx.Term.atom "attribute", Lynx.Term.atom "s"),
   (Lynx.Term.atom "entry",
    Lynx.Term.map
      [(Lynx.Term.atom "__spark_metadata__", Lynx.Term.atom "nil"),
       (Lynx.Term.atom "__struct__", Lynx.Term.atom "Elixir.AshStrangler.Collapse"),
       (Lynx.Term.atom "attribute", Lynx.Term.atom "s"),
       (Lynx.Term.atom "because", Lynx.Term.atom "nil"),
       (Lynx.Term.atom "hit_policy", Lynx.Term.atom "first"),
       (Lynx.Term.atom "read_only?", Lynx.Term.atom "false"),
       (Lynx.Term.atom "states",
        Lynx.Term.cons
          (Lynx.Term.map
            [(Lynx.Term.atom "__spark_metadata__", Lynx.Term.atom "nil"),
             (Lynx.Term.atom "__struct__", Lynx.Term.atom "Elixir.AshStrangler.Collapse.State"),
             (Lynx.Term.atom "derived", Lynx.Term.atom "false"),
             (Lynx.Term.atom "representation", Lynx.Term.atom "nil"),
             (Lynx.Term.atom "set",
              Lynx.Term.cons
                (Lynx.Term.tuple #[Lynx.Term.atom "processed", Lynx.Term.atom "true"])
                (Lynx.Term.cons (Lynx.Term.tuple #[Lynx.Term.atom "verified", Lynx.Term.atom "true"]) (Lynx.Term.nil))),
             (Lynx.Term.atom "value", Lynx.Term.atom "active"),
             (Lynx.Term.atom "when",
              Lynx.Term.map
                [(Lynx.Term.atom "__struct__", Lynx.Term.atom "Elixir.Ash.Query.BooleanExpression"),
                 (Lynx.Term.atom "left",
                  Lynx.Term.map
                    [(Lynx.Term.atom "__struct__", Lynx.Term.atom "Elixir.Ash.Query.Ref"),
                     (Lynx.Term.atom "attribute", Lynx.Term.atom "processed"),
                     (Lynx.Term.atom "bare?", Lynx.Term.atom "nil"),
                     (Lynx.Term.atom "combinations?", Lynx.Term.atom "false"),
                     (Lynx.Term.atom "input?", Lynx.Term.atom "nil"),
                     (Lynx.Term.atom "relationship_path", Lynx.Term.nil),
                     (Lynx.Term.atom "resource", Lynx.Term.atom "nil"),
                     (Lynx.Term.atom "simple_equality?", Lynx.Term.atom "nil")]),
                 (Lynx.Term.atom "op", Lynx.Term.atom "and"),
                 (Lynx.Term.atom "right",
                  Lynx.Term.map
                    [(Lynx.Term.atom "__struct__", Lynx.Term.atom "Elixir.Ash.Query.Ref"),
                     (Lynx.Term.atom "attribute", Lynx.Term.atom "verified"),
                     (Lynx.Term.atom "bare?", Lynx.Term.atom "nil"),
                     (Lynx.Term.atom "combinations?", Lynx.Term.atom "false"),
                     (Lynx.Term.atom "input?", Lynx.Term.atom "nil"),
                     (Lynx.Term.atom "relationship_path", Lynx.Term.nil),
                     (Lynx.Term.atom "resource", Lynx.Term.atom "nil"),
                     (Lynx.Term.atom "simple_equality?", Lynx.Term.atom "nil")])])])
          (Lynx.Term.cons
            (Lynx.Term.map
              [(Lynx.Term.atom "__spark_metadata__", Lynx.Term.atom "nil"),
               (Lynx.Term.atom "__struct__", Lynx.Term.atom "Elixir.AshStrangler.Collapse.State"),
               (Lynx.Term.atom "derived", Lynx.Term.atom "false"),
               (Lynx.Term.atom "representation", Lynx.Term.atom "nil"),
               (Lynx.Term.atom "set",
                Lynx.Term.cons
                  (Lynx.Term.tuple #[Lynx.Term.atom "processed", Lynx.Term.atom "true"])
                  (Lynx.Term.cons
                    (Lynx.Term.tuple #[Lynx.Term.atom "verified", Lynx.Term.atom "false"])
                    (Lynx.Term.nil))),
               (Lynx.Term.atom "value", Lynx.Term.atom "terminated"),
               (Lynx.Term.atom "when",
                Lynx.Term.map
                  [(Lynx.Term.atom "__struct__", Lynx.Term.atom "Elixir.Ash.Query.BooleanExpression"),
                   (Lynx.Term.atom "left",
                    Lynx.Term.map
                      [(Lynx.Term.atom "__struct__", Lynx.Term.atom "Elixir.Ash.Query.Ref"),
                       (Lynx.Term.atom "attribute", Lynx.Term.atom "processed"),
                       (Lynx.Term.atom "bare?", Lynx.Term.atom "nil"),
                       (Lynx.Term.atom "combinations?", Lynx.Term.atom "false"),
                       (Lynx.Term.atom "input?", Lynx.Term.atom "nil"),
                       (Lynx.Term.atom "relationship_path", Lynx.Term.nil),
                       (Lynx.Term.atom "resource", Lynx.Term.atom "nil"),
                       (Lynx.Term.atom "simple_equality?", Lynx.Term.atom "nil")]),
                   (Lynx.Term.atom "op", Lynx.Term.atom "and"),
                   (Lynx.Term.atom "right",
                    Lynx.Term.map
                      [(Lynx.Term.atom "__struct__", Lynx.Term.atom "Elixir.Ash.Query.Not"),
                       (Lynx.Term.atom "expression",
                        Lynx.Term.map
                          [(Lynx.Term.atom "__struct__", Lynx.Term.atom "Elixir.Ash.Query.Ref"),
                           (Lynx.Term.atom "attribute", Lynx.Term.atom "verified"),
                           (Lynx.Term.atom "bare?", Lynx.Term.atom "nil"),
                           (Lynx.Term.atom "combinations?", Lynx.Term.atom "false"),
                           (Lynx.Term.atom "input?", Lynx.Term.atom "nil"),
                           (Lynx.Term.atom "relationship_path", Lynx.Term.nil),
                           (Lynx.Term.atom "resource", Lynx.Term.atom "nil"),
                           (Lynx.Term.atom "simple_equality?", Lynx.Term.atom "nil")])])])])
            (Lynx.Term.cons
              (Lynx.Term.map
                [(Lynx.Term.atom "__spark_metadata__", Lynx.Term.atom "nil"),
                 (Lynx.Term.atom "__struct__", Lynx.Term.atom "Elixir.AshStrangler.Collapse.State"),
                 (Lynx.Term.atom "derived", Lynx.Term.atom "false"),
                 (Lynx.Term.atom "representation", Lynx.Term.atom "nil"),
                 (Lynx.Term.atom "set",
                  Lynx.Term.cons
                    (Lynx.Term.tuple #[Lynx.Term.atom "processed", Lynx.Term.atom "false"])
                    (Lynx.Term.cons
                      (Lynx.Term.tuple #[Lynx.Term.atom "verified", Lynx.Term.atom "false"])
                      (Lynx.Term.nil))),
                 (Lynx.Term.atom "value", Lynx.Term.atom "draft"),
                 (Lynx.Term.atom "when", Lynx.Term.atom "otherwise")])
              (Lynx.Term.nil))))]),
   (Lynx.Term.atom "combinator", Lynx.Term.atom "collapse"),
   (Lynx.Term.atom "forward",
    Lynx.Term.map
      [(Lynx.Term.atom "__struct__", Lynx.Term.atom "Elixir.Ash.Query.Call"),
       (Lynx.Term.atom "name", Lynx.Term.atom "if"),
       (Lynx.Term.atom "args",
        Lynx.Term.cons
          (Lynx.Term.map
            [(Lynx.Term.atom "__struct__", Lynx.Term.atom "Elixir.Ash.Query.BooleanExpression"),
             (Lynx.Term.atom "left",
              Lynx.Term.map
                [(Lynx.Term.atom "__struct__", Lynx.Term.atom "Elixir.Ash.Query.Ref"),
                 (Lynx.Term.atom "attribute", Lynx.Term.atom "processed"),
                 (Lynx.Term.atom "bare?", Lynx.Term.atom "nil"),
                 (Lynx.Term.atom "combinations?", Lynx.Term.atom "false"),
                 (Lynx.Term.atom "input?", Lynx.Term.atom "nil"),
                 (Lynx.Term.atom "relationship_path", Lynx.Term.nil),
                 (Lynx.Term.atom "resource", Lynx.Term.atom "nil"),
                 (Lynx.Term.atom "simple_equality?", Lynx.Term.atom "nil")]),
             (Lynx.Term.atom "op", Lynx.Term.atom "and"),
             (Lynx.Term.atom "right",
              Lynx.Term.map
                [(Lynx.Term.atom "__struct__", Lynx.Term.atom "Elixir.Ash.Query.Ref"),
                 (Lynx.Term.atom "attribute", Lynx.Term.atom "verified"),
                 (Lynx.Term.atom "bare?", Lynx.Term.atom "nil"),
                 (Lynx.Term.atom "combinations?", Lynx.Term.atom "false"),
                 (Lynx.Term.atom "input?", Lynx.Term.atom "nil"),
                 (Lynx.Term.atom "relationship_path", Lynx.Term.nil),
                 (Lynx.Term.atom "resource", Lynx.Term.atom "nil"),
                 (Lynx.Term.atom "simple_equality?", Lynx.Term.atom "nil")])])
          (Lynx.Term.cons
            (Lynx.Term.cons
              (Lynx.Term.tuple #[Lynx.Term.atom "do", Lynx.Term.atom "active"])
              (Lynx.Term.cons
                (Lynx.Term.tuple
                  #[Lynx.Term.atom "else",
                    Lynx.Term.map
                      [(Lynx.Term.atom "__struct__", Lynx.Term.atom "Elixir.Ash.Query.Call"),
                       (Lynx.Term.atom "name", Lynx.Term.atom "if"),
                       (Lynx.Term.atom "args",
                        Lynx.Term.cons
                          (Lynx.Term.map
                            [(Lynx.Term.atom "__struct__", Lynx.Term.atom "Elixir.Ash.Query.BooleanExpression"),
                             (Lynx.Term.atom "left",
                              Lynx.Term.map
                                [(Lynx.Term.atom "__struct__", Lynx.Term.atom "Elixir.Ash.Query.Ref"),
                                 (Lynx.Term.atom "attribute", Lynx.Term.atom "processed"),
                                 (Lynx.Term.atom "bare?", Lynx.Term.atom "nil"),
                                 (Lynx.Term.atom "combinations?", Lynx.Term.atom "false"),
                                 (Lynx.Term.atom "input?", Lynx.Term.atom "nil"),
                                 (Lynx.Term.atom "relationship_path", Lynx.Term.nil),
                                 (Lynx.Term.atom "resource", Lynx.Term.atom "nil"),
                                 (Lynx.Term.atom "simple_equality?", Lynx.Term.atom "nil")]),
                             (Lynx.Term.atom "op", Lynx.Term.atom "and"),
                             (Lynx.Term.atom "right",
                              Lynx.Term.map
                                [(Lynx.Term.atom "__struct__", Lynx.Term.atom "Elixir.Ash.Query.Not"),
                                 (Lynx.Term.atom "expression",
                                  Lynx.Term.map
                                    [(Lynx.Term.atom "__struct__", Lynx.Term.atom "Elixir.Ash.Query.Ref"),
                                     (Lynx.Term.atom "attribute", Lynx.Term.atom "verified"),
                                     (Lynx.Term.atom "bare?", Lynx.Term.atom "nil"),
                                     (Lynx.Term.atom "combinations?", Lynx.Term.atom "false"),
                                     (Lynx.Term.atom "input?", Lynx.Term.atom "nil"),
                                     (Lynx.Term.atom "relationship_path", Lynx.Term.nil),
                                     (Lynx.Term.atom "resource", Lynx.Term.atom "nil"),
                                     (Lynx.Term.atom "simple_equality?", Lynx.Term.atom "nil")])])])
                          (Lynx.Term.cons
                            (Lynx.Term.cons
                              (Lynx.Term.tuple #[Lynx.Term.atom "do", Lynx.Term.atom "terminated"])
                              (Lynx.Term.cons
                                (Lynx.Term.tuple #[Lynx.Term.atom "else", Lynx.Term.atom "draft"])
                                (Lynx.Term.nil)))
                            (Lynx.Term.nil))),
                       (Lynx.Term.atom "operator?", Lynx.Term.atom "false"),
                       (Lynx.Term.atom "relationship_path", Lynx.Term.nil)]])
                (Lynx.Term.nil)))
            (Lynx.Term.nil))),
       (Lynx.Term.atom "operator?", Lynx.Term.atom "false"),
       (Lynx.Term.atom "relationship_path", Lynx.Term.nil)]),
   (Lynx.Term.atom "writes",
    Lynx.Term.cons
      (Lynx.Term.tuple
        #[Lynx.Term.atom "processed",
          Lynx.Term.map
            [(Lynx.Term.atom "__struct__", Lynx.Term.atom "Elixir.Ash.Query.Call"),
             (Lynx.Term.atom "name", Lynx.Term.atom "strangler_case"),
             (Lynx.Term.atom "args",
              Lynx.Term.cons
                (Lynx.Term.map
                  [(Lynx.Term.atom "__struct__", Lynx.Term.atom "Elixir.Ash.Query.Ref"),
                   (Lynx.Term.atom "bare?", Lynx.Term.atom "nil"),
                   (Lynx.Term.atom "combinations?", Lynx.Term.atom "false"),
                   (Lynx.Term.atom "input?", Lynx.Term.atom "nil"),
                   (Lynx.Term.atom "simple_equality?", Lynx.Term.atom "nil"),
                   (Lynx.Term.atom "attribute", Lynx.Term.atom "s"),
                   (Lynx.Term.atom "relationship_path", Lynx.Term.nil),
                   (Lynx.Term.atom "resource", Lynx.Term.atom "nil")])
                (Lynx.Term.cons
                  (Lynx.Term.cons
                    (Lynx.Term.tuple #[Lynx.Term.atom "active", Lynx.Term.atom "true"])
                    (Lynx.Term.cons
                      (Lynx.Term.tuple #[Lynx.Term.atom "terminated", Lynx.Term.atom "true"])
                      (Lynx.Term.nil)))
                  (Lynx.Term.cons (Lynx.Term.atom "false") (Lynx.Term.nil)))),
             (Lynx.Term.atom "operator?", Lynx.Term.atom "false"),
             (Lynx.Term.atom "relationship_path", Lynx.Term.nil)]])
      (Lynx.Term.cons
        (Lynx.Term.tuple
          #[Lynx.Term.atom "verified",
            Lynx.Term.map
              [(Lynx.Term.atom "__struct__", Lynx.Term.atom "Elixir.Ash.Query.Call"),
               (Lynx.Term.atom "name", Lynx.Term.atom "strangler_case"),
               (Lynx.Term.atom "args",
                Lynx.Term.cons
                  (Lynx.Term.map
                    [(Lynx.Term.atom "__struct__", Lynx.Term.atom "Elixir.Ash.Query.Ref"),
                     (Lynx.Term.atom "bare?", Lynx.Term.atom "nil"),
                     (Lynx.Term.atom "combinations?", Lynx.Term.atom "false"),
                     (Lynx.Term.atom "input?", Lynx.Term.atom "nil"),
                     (Lynx.Term.atom "simple_equality?", Lynx.Term.atom "nil"),
                     (Lynx.Term.atom "attribute", Lynx.Term.atom "s"),
                     (Lynx.Term.atom "relationship_path", Lynx.Term.nil),
                     (Lynx.Term.atom "resource", Lynx.Term.atom "nil")])
                  (Lynx.Term.cons
                    (Lynx.Term.cons
                      (Lynx.Term.tuple #[Lynx.Term.atom "active", Lynx.Term.atom "true"])
                      (Lynx.Term.cons
                        (Lynx.Term.tuple #[Lynx.Term.atom "terminated", Lynx.Term.atom "false"])
                        (Lynx.Term.nil)))
                    (Lynx.Term.cons (Lynx.Term.atom "false") (Lynx.Term.nil)))),
               (Lynx.Term.atom "operator?", Lynx.Term.atom "false"),
               (Lynx.Term.atom "relationship_path", Lynx.Term.nil)]])
        (Lynx.Term.nil))),
   (Lynx.Term.atom "invertible", Lynx.Term.atom "yes"),
   (Lynx.Term.atom "type", Lynx.Term.atom "transformation"),
   (Lynx.Term.atom "subtypes", Lynx.Term.cons (Lynx.Term.atom "conditional") (Lynx.Term.nil)),
   (Lynx.Term.atom "because", Lynx.Term.atom "nil"),
   (Lynx.Term.atom "sources",
    Lynx.Term.cons
      (Lynx.Term.tuple #[Lynx.Term.nil, Lynx.Term.atom "processed"])
      (Lynx.Term.cons
        (Lynx.Term.tuple #[Lynx.Term.nil, Lynx.Term.atom "verified"])
        (Lynx.Term.cons
          (Lynx.Term.tuple #[Lynx.Term.nil, Lynx.Term.atom "processed"])
          (Lynx.Term.cons (Lynx.Term.tuple #[Lynx.Term.nil, Lynx.Term.atom "verified"]) (Lynx.Term.nil)))))]

theorem col_lens_eq (d : Nat) (E : Term) (hE : E = colEntry) :
    Elixir.AshStrangler.Lens.«collapse_lens/2» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 12)) E (Term.map []) = .ok colL := by
  subst hE
  simp (config := {maxSteps := 600000, decide := true}) [colEntry, colL, Elixir.AshStrangler.Eval.«and3/2», Elixir.AshStrangler.Eval.«or3/2», Elixir.AshStrangler.Eval.«-eval/2-fun-0-/2», Elixir.AshStrangler.Eval.«-eval/2-fun-1-/2», collect_succ, Elixir.AshStrangler.Dsl.Combinators.«touch?/1», Erlang.erlang.«++/2», Elixir.AshStrangler.Lens.«coalesce_lens/1», Elixir.AshStrangler.Lens.«collapse_lens/2», Elixir.AshStrangler.Lens.«collapse_forward/1», Elixir.AshStrangler.Lens.«collapse_write/3», Elixir.AshStrangler.Lens.«collapse_value/4», Elixir.AshStrangler.Lens.«set_or_hold/5», Elixir.AshStrangler.Lens.«hold/3», Elixir.AshStrangler.Lens.«touches?/1», Elixir.AshStrangler.Lens.«guard_refs/1», Elixir.AshStrangler.Lens.«column_ref/1», Elixir.AshStrangler.Lens.«attr_ref/1», Elixir.AshStrangler.Lens.«call/3», Elixir.AshStrangler.Lens.«call/2», Elixir.AshStrangler.Lens.«-collapse_columns/1-fun-0-/1», Elixir.AshStrangler.Lens.«collapse_columns/1», Elixir.AshStrangler.Lens.«collapse_writes/2», Elixir.AshStrangler.Lens.«-collapse_writes/2-fun-0-/3», Elixir.AshStrangler.Lens.«-collapse_lens/2-fun-0-/2», Elixir.AshStrangler.Lens.«-collapse_lens/2-fun-1-/1», Elixir.AshStrangler.Lens.«-collapse_forward/1-fun-0-/1», Elixir.AshStrangler.Lens.«-collapse_forward/1-fun-1-/1», Elixir.AshStrangler.Lens.«-collapse_forward/1-fun-2-/2», Elixir.AshStrangler.Lens.«-collapse_write/3-fun-0-/1», Elixir.AshStrangler.Lens.«-collapse_write/3-fun-1-/2», Elixir.AshStrangler.Lens.«-collapse_write/3-fun-2-/5», Elixir.AshStrangler.Lens.«-touches?/1-fun-0-/1», Elixir.AshStrangler.Lens.«-touches?/1-fun-1-/1», Elixir.AshStrangler.Expr.«refs/1», Elixir.AshStrangler.Lens.«classify/1», Lynx.Term.getMapKeys, Elixir.AshStrangler.Eval.«forward/3», Elixir.AshStrangler.Eval.«put/3», Elixir.Enum.«find_value/2», Elixir.Enum.«find_value/3», Elixir.Keyword.«get_lazy/3», Elixir.Enum.«find_value_list/3», Elixir.AshStrangler.Eval.«context/2», Erlang.erlang.«is_function/2», Erlang.erlang.«is_atom/1», Erlang.erlang.«is_list/1», Erlang.erlang.«=:=/2», Erlang.lists.«keyfind/3», Lynx.Except.andAlso, Lynx.Except.orElse, eval_succ, Elixir.AshStrangler.Eval.«eval/2», Lynx.Dispatcher.step, Elixir.AshStrangler.Eval.«not3/1», Erlang.erlang.«not/1», Elixir.AshStrangler.Eval.«-forward/3-fun-0-/2», Elixir.AshStrangler.Eval.«-forward/3-fun-1-/2», Elixir.AshStrangler.Eval.«-put/3-fun-0-/2», Elixir.AshStrangler.Eval.«-put/3-fun-1-/2», Elixir.AshStrangler.Eval.«forbidden/2», Elixir.AshStrangler.Eval.«fetch!/2», Elixir.Keyword.«get/2», Elixir.Keyword.«get/3», Elixir.Enum.«map/2», Elixir.Enum.«-map/2-lists^map/1-/2», Lynx.Term.mapLookup, Lynx.Term.mapPut, Lynx.Except.tryWith_ok, Lynx.Except.tryWith_error, Erlang.maps.«find/2», Erlang.maps.«put/3», Elixir.Map.«get/2», Elixir.Map.«get/3», Erlang.erlang.«==/2», Erlang.erlang.«/=/2», arith_mul, arith_add, arith_sub, Elixir.AshStrangler.Eval.«-eval/2-fun-7-/3», Elixir.AshStrangler.Eval.«-eval/2-fun-8-/2», Elixir.AshStrangler.Eval.«-eval/2-fun-9-/2», Elixir.AshStrangler.Eval.«-eval/2-fun-4-/3», Elixir.AshStrangler.Eval.«compare/3», Elixir.AshStrangler.Eval.«normalize/1», Elixir.AshStrangler.Eval.«order/2», Lynx.Term.list, arith_nl, scT, refT, notT, callT, optsT, optsP, Elixir.Enum.«-flat_map/2-lists^foldl/2-/3», Elixir.Enum.«-join/2-lists^foldl/2-/3», Elixir.Enum.«-map/2-lists^foldl/2-/3», Elixir.Enum.«-map_intersperse/3-lists^foldl/2-/3», Elixir.Enum.«-reduce/2-lists^foldl/2-/3», Elixir.Enum.«-reduce/3-lists^foldl/2-/3», Elixir.Enum.«-reject/2-lists^foldl/2-/3», Elixir.Enum.«-reverse/1-lists^foldl/2-/3», Elixir.Enum.«-sort/2-lists^foldl/2-/3», Elixir.Enum.«-split_with/2-lists^foldl/2-/3», Elixir.Enum.«-uniq_by/2-lists^foldl/2-/3», Elixir.Enum.«-any?/2-fun-0-/3», Elixir.Enum.«-find/3-fun-0-/3», Elixir.Enum.«-find_value/3-fun-0-/3», Elixir.Enum.«flat_reverse/2», Elixir.Enum.«-join/2-fun-0-/3», Elixir.Enum.«-map/2-fun-0-/3», Elixir.Enum.«-map_intersperse/3-fun-0-/4», Elixir.Enum.«-map_join/3-fun-0-/2», Elixir.Enum.«-split_with/2-fun-0-/3», Elixir.Enum.«-reduce/2-fun-0-/3», Elixir.Enum.«-flat_map/2-anonymous-2-/4», Elixir.Enum.«-join/2-anonymous-2-/4», Elixir.Enum.«-map/2-anonymous-3-/4», Elixir.Enum.«-map_intersperse/3-anonymous-2-/4», Elixir.Enum.«-reduce/2-anonymous-2-/4», Elixir.Enum.«-reduce/3-fun-0-/4», Elixir.Enum.«-reject/2-anonymous-2-/4», Elixir.Enum.«-reverse/1-anonymous-2-/4», Elixir.Enum.«-sort/2-anonymous-2-/4», Elixir.Enum.«-split_with/2-anonymous-2-/4», Elixir.Enum.«-uniq_by/2-anonymous-2-/4», Elixir.Enum.«-reject/2-fun-0-/3», Elixir.Enum.«-reverse/1-fun-0-/2», Elixir.Enum.«erlang:=</2», Elixir.Enum.«to_sort_fun/1», Elixir.Enum.«erlang:>=/2», Elixir.Enum.«-to_sort_fun/1-fun-0-/3», Elixir.Enum.«-to_sort_fun/1-fun-1-/3», Elixir.Enum.«-to_sort_fun/1-fun-2-/3», Elixir.Enum.«-uniq/1-fun-0-/1», Elixir.Enum.«-uniq_by/2-fun-0-/3», Elixir.Enum.«entry_to_string/1», Elixir.Enum.«predicate_list/3», Elixir.Enum.«predicate_range/5», Elixir.Enum.«find_list/3», Elixir.Enum.«join_non_empty_list/3», Elixir.Enum.«map_range/4», Elixir.Enum.«map_intersperse_list/3», Elixir.Enum.«reduce_range/5», Elixir.Enum.«-flat_map/2-anonymous-1-/3», Elixir.Enum.«-flat_map/2-anonymous-3-/3», Elixir.Enum.«-join/2-anonymous-1-/3», Elixir.Enum.«-join/2-anonymous-3-/3», Elixir.Enum.«-map/2-anonymous-2-/3», Elixir.Enum.«-map/2-anonymous-4-/3», Elixir.Enum.«-map_intersperse/3-anonymous-1-/3», Elixir.Enum.«-map_intersperse/3-anonymous-3-/3», Elixir.Enum.«-reduce/2-anonymous-1-/3», Elixir.Enum.«-reduce/2-anonymous-3-/3», Elixir.Enum.«-reduce/3-anonymous-1-/3», Elixir.Enum.«-reduce/3-anonymous-2-/3», Elixir.Enum.«-reject/2-anonymous-1-/3», Elixir.Enum.«-reject/2-anonymous-3-/3», Elixir.Enum.«-reverse/1-anonymous-1-/3», Elixir.Enum.«-reverse/1-anonymous-3-/3», Elixir.Enum.«-sort/2-anonymous-1-/3», Elixir.Enum.«-sort/2-anonymous-3-/3», Elixir.Enum.«-split_with/2-anonymous-1-/3», Elixir.Enum.«-split_with/2-anonymous-3-/3», Elixir.Enum.«-uniq_by/2-anonymous-1-/3», Elixir.Enum.«-uniq_by/2-anonymous-3-/3», Elixir.Enum.«reject_list/2», Elixir.Enum.«sort_reducer/3», Elixir.Enum.«uniq_list/3», Elixir.Enum.«any?/2», Elixir.Enum.«find/3», Elixir.Enum.«map_intersperse/3», Elixir.Enum.«split_with/2», Elixir.Enum.«reduce/2», Elixir.Enum.«reduce/3», Elixir.Enum.«reject/2», Elixir.Enum.«reverse/1», Elixir.Enum.«-sort/2-fun-0-/3», Elixir.Enum.«uniq_by/2», Elixir.Enum.«join_list/2», Elixir.Enum.«find/2», Elixir.Enum.«join/2», Elixir.Enum.«map_join/3», Elixir.Enum.«to_list/1», Elixir.Enum.«uniq/1», Elixir.Enum.«sort_merge/3», Elixir.Enum.«-flat_map/2-fun-0-/3», Elixir.Enum.«flat_map_list/2», Elixir.Enum.«sort_terminator/2», Elixir.Enum.«flat_map/2», Elixir.Enum.«sort/2», Elixir.Enum.«sort/1», Elixir.Keyword.«-keys/1-lists^map/1-/2», Elixir.Keyword.«fetch/2», Elixir.Keyword.«-keys/1-fun-0-/1», Elixir.Keyword.«keys/1», Erlang.lists.«reverse/1», Erlang.lists.«sort/2», Elixir.AshStrangler.Expr.«collect_refs/3», Elixir.AshStrangler.Expr.«-collect_refs/3-fun-0-/3», Elixir.AshStrangler.Expr.«-collect_refs/3-fun-1-/3», Elixir.AshStrangler.Twin.«columns/1», Elixir.AshStrangler.Twin.«-columns/1-fun-0-/1», Elixir.AshStrangler.Twin.«Elixir.Kernel:inspect/1», Elixir.AshStrangler.Twin.«unknown_attribute_message/2», Elixir.AshStrangler.Twin.«column!/2»]

theorem col_classify : Elixir.AshStrangler.Lens.«classify/1» colL = .ok (Term.tuple #[Term.atom "transformation", Term.list [Term.tuple #[Term.atom "invertible", Term.atom "yes"]]]) := by
  simp [Elixir.AshStrangler.Lens.«classify/1», colL, Lynx.Term.getMapKeys, Lynx.Term.list]

def colState (p v : String) : String :=
  if p = "true" ∧ v = "true" then "active" else if p = "true" ∧ v = "false" then "terminated" else "draft"

def colP (s : String) : String := if s = "draft" then "false" else "true"
def colV (s : String) : String := if s = "active" then "true" else "false"

theorem col_fwd (d : Nat) (p v : String) (hp : p = "true" ∨ p = "false" ∨ p = "nil") (hv : v = "true" ∨ v = "false" ∨ v = "nil") :
    Elixir.AshStrangler.Eval.«forward/3» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 12)) colL (Term.map [(Term.atom "processed", Term.atom p), (Term.atom "verified", Term.atom v)]) optsT = .ok (Term.atom (colState p v)) := by
  rcases hp with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;> lsimp [colL, colState]

theorem col_put (d : Nat) (s : String) (hs : s = "active" ∨ s = "terminated" ∨ s = "draft") (opts : Term) (ho : opts = optsT ∨ ∃ P, opts = optsP P) :
    Elixir.AshStrangler.Eval.«put/3» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 12)) colL (Term.map [(Term.atom "s", Term.atom s)]) opts = .ok (Term.tuple #[Term.atom "ok", Term.list [Term.tuple #[Term.atom "processed", Term.atom (colP s)], Term.tuple #[Term.atom "verified", Term.atom (colV s)]]]) := by
  rcases ho with rfl | ⟨P, rfl⟩ <;> rcases hs with rfl | rfl | rfl <;> csimp [colL, colP, colV, optsT, optsP]



theorem col_fwd0 (k : Nat) (p v : String) (hp : p = "true" ∨ p = "false" ∨ p = "nil") (hv : v = "true" ∨ v = "false" ∨ v = "nil") :
    Elixir.AshStrangler.Eval.«forward/3» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (k + 12)) colL (Term.map [(Term.atom "processed", Term.atom p), (Term.atom "verified", Term.atom v)]) (Term.list [Term.tuple #[Term.atom "now", Term.integer 0]]) = .ok (Term.atom (colState p v)) :=
  col_fwd k p v hp hv

theorem col_put0 (k : Nat) (s : String) (hs : s = "active" ∨ s = "terminated" ∨ s = "draft") :
    Elixir.AshStrangler.Eval.«put/3» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (k + 12)) colL (Term.map [(Term.atom "s", Term.atom s)]) (Term.list [Term.tuple #[Term.atom "now", Term.integer 0]]) = .ok (Term.tuple #[Term.atom "ok", Term.list [Term.tuple #[Term.atom "processed", Term.atom (colP s)], Term.tuple #[Term.atom "verified", Term.atom (colV s)]]]) :=
  col_put k s hs _ (Or.inl rfl)

theorem col_putP (k : Nat) (s : String) (hs : s = "active" ∨ s = "terminated" ∨ s = "draft") (P : Term) :
    Elixir.AshStrangler.Eval.«put/3» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (k + 12)) colL (Term.map [(Term.atom "s", Term.atom s)]) (Term.list [Term.tuple #[Term.atom "now", Term.integer 0], Term.tuple #[Term.atom "prior", P]]) = .ok (Term.tuple #[Term.atom "ok", Term.list [Term.tuple #[Term.atom "processed", Term.atom (colP s)], Term.tuple #[Term.atom "verified", Term.atom (colV s)]]]) :=
  col_put k s hs _ (Or.inr ⟨P, rfl⟩)

theorem bool3_of (x : Term)
    (h : Lynx.Except.orElse (Except.ok (Lynx.Term.isMember x [Lynx.Term.atom "true", Lynx.Term.atom "false"])) (Erlang.erlang.«==/2» x (Lynx.Term.atom "nil")) = .ok Lynx.Term.true) :
    x = Term.atom "true" ∨ x = Term.atom "false" ∨ x = Term.atom "nil" := by
  rcases orElse_true _ _ h with h1 | ⟨_, h2⟩
  · simp [Lynx.Term.isMember, Lynx.Term.true] at h1
    by_cases hc : x = Term.atom "true"
    · exact Or.inl hc
    · exact Or.inr (Or.inl (h1 hc))
  · right; right
    cases x <;> simp [Erlang.erlang.«==/2», Lynx.Term.true] at h2 ⊢ <;> first | (refine Classical.byContradiction fun hc => ?_; simp_all; done) | (simp_all; done) | skip

theorem state3_of (x : Term)
    (h : Lynx.Except.orElse (Except.ok (Lynx.Term.isMember x [Lynx.Term.atom "active", Lynx.Term.atom "terminated"])) (Erlang.erlang.«==/2» x (Lynx.Term.atom "draft")) = .ok Lynx.Term.true) :
    x = Term.atom "active" ∨ x = Term.atom "terminated" ∨ x = Term.atom "draft" := by
  rcases orElse_true _ _ h with h1 | ⟨_, h2⟩
  · simp [Lynx.Term.isMember, Lynx.Term.true] at h1
    by_cases hc : x = Term.atom "active"
    · exact Or.inl hc
    · exact Or.inr (Or.inl (h1 hc))
  · right; right
    cases x <;> simp [Erlang.erlang.«==/2», Lynx.Term.true] at h2 ⊢ <;> first | (refine Classical.byContradiction fun hc => ?_; simp_all; done) | (simp_all; done) | skip


def coalLG (D : Term) : Term :=
Lynx.Term.map
  [(Lynx.Term.atom "__struct__", Lynx.Term.atom "Elixir.AshStrangler.Lens"),
   (Lynx.Term.atom "opaque?", Lynx.Term.atom "false"),
   (Lynx.Term.atom "read_only?", Lynx.Term.atom "false"),
   (Lynx.Term.atom "subtypes", Lynx.Term.nil),
   (Lynx.Term.atom "attribute", Lynx.Term.atom "a"),
   (Lynx.Term.atom "entry",
    Lynx.Term.map
      [(Lynx.Term.atom "__struct__", Lynx.Term.atom "Elixir.AshStrangler.Coalesce"),
       (Lynx.Term.atom "__spark_metadata__", Lynx.Term.atom "nil"),
       (Lynx.Term.atom "because", Lynx.Term.atom "nil"),
       (Lynx.Term.atom "read_only?", Lynx.Term.atom "false"),
       (Lynx.Term.atom "attribute", Lynx.Term.atom "a"),
       (Lynx.Term.atom "from", Lynx.Term.atom "c"),
       (Lynx.Term.atom "default", D)]),
   (Lynx.Term.atom "combinator", Lynx.Term.atom "coalesce"),
   (Lynx.Term.atom "forward",
    Lynx.Term.map
      [(Lynx.Term.atom "__struct__", Lynx.Term.atom "Elixir.Ash.Query.Call"),
       (Lynx.Term.atom "name", Lynx.Term.atom "||"),
       (Lynx.Term.atom "args",
        Lynx.Term.cons
          (Lynx.Term.map
            [(Lynx.Term.atom "__struct__", Lynx.Term.atom "Elixir.Ash.Query.Ref"),
             (Lynx.Term.atom "bare?", Lynx.Term.atom "nil"),
             (Lynx.Term.atom "combinations?", Lynx.Term.atom "false"),
             (Lynx.Term.atom "input?", Lynx.Term.atom "nil"),
             (Lynx.Term.atom "simple_equality?", Lynx.Term.atom "nil"),
             (Lynx.Term.atom "attribute", Lynx.Term.atom "c"),
             (Lynx.Term.atom "relationship_path", Lynx.Term.nil),
             (Lynx.Term.atom "resource", Lynx.Term.atom "nil")])
          (Lynx.Term.cons (D) (Lynx.Term.nil))),
       (Lynx.Term.atom "operator?", Lynx.Term.atom "true"),
       (Lynx.Term.atom "relationship_path", Lynx.Term.nil)]),
   (Lynx.Term.atom "writes",
    Lynx.Term.cons
      (Lynx.Term.tuple
        #[Lynx.Term.atom "c",
          Lynx.Term.map
            [(Lynx.Term.atom "__struct__", Lynx.Term.atom "Elixir.Ash.Query.Call"),
             (Lynx.Term.atom "name", Lynx.Term.atom "if"),
             (Lynx.Term.atom "args",
              Lynx.Term.cons
                (Lynx.Term.map
                  [(Lynx.Term.atom "__struct__", Lynx.Term.atom "Elixir.Ash.Query.Call"),
                   (Lynx.Term.atom "name", Lynx.Term.atom "=="),
                   (Lynx.Term.atom "args",
                    Lynx.Term.cons
                      (Lynx.Term.map
                        [(Lynx.Term.atom "__struct__", Lynx.Term.atom "Elixir.Ash.Query.Ref"),
                         (Lynx.Term.atom "bare?", Lynx.Term.atom "nil"),
                         (Lynx.Term.atom "combinations?", Lynx.Term.atom "false"),
                         (Lynx.Term.atom "input?", Lynx.Term.atom "nil"),
                         (Lynx.Term.atom "simple_equality?", Lynx.Term.atom "nil"),
                         (Lynx.Term.atom "attribute", Lynx.Term.atom "a"),
                         (Lynx.Term.atom "relationship_path", Lynx.Term.nil),
                         (Lynx.Term.atom "resource", Lynx.Term.atom "nil")])
                      (Lynx.Term.cons (D) (Lynx.Term.nil))),
                   (Lynx.Term.atom "operator?", Lynx.Term.atom "true"),
                   (Lynx.Term.atom "relationship_path", Lynx.Term.nil)])
                (Lynx.Term.cons
                  (Lynx.Term.cons
                    (Lynx.Term.tuple #[Lynx.Term.atom "do", Lynx.Term.atom "nil"])
                    (Lynx.Term.cons
                      (Lynx.Term.tuple
                        #[Lynx.Term.atom "else",
                          Lynx.Term.map
                            [(Lynx.Term.atom "__struct__", Lynx.Term.atom "Elixir.Ash.Query.Ref"),
                             (Lynx.Term.atom "bare?", Lynx.Term.atom "nil"),
                             (Lynx.Term.atom "combinations?", Lynx.Term.atom "false"),
                             (Lynx.Term.atom "input?", Lynx.Term.atom "nil"),
                             (Lynx.Term.atom "simple_equality?", Lynx.Term.atom "nil"),
                             (Lynx.Term.atom "attribute", Lynx.Term.atom "a"),
                             (Lynx.Term.atom "relationship_path", Lynx.Term.nil),
                             (Lynx.Term.atom "resource", Lynx.Term.atom "nil")]])
                      (Lynx.Term.nil)))
                  (Lynx.Term.nil))),
             (Lynx.Term.atom "operator?", Lynx.Term.atom "false"),
             (Lynx.Term.atom "relationship_path", Lynx.Term.nil)]])
      (Lynx.Term.nil)),
   (Lynx.Term.atom "invertible", Lynx.Term.atom "semi"),
   (Lynx.Term.atom "type", Lynx.Term.atom "transformation"),
   (Lynx.Term.atom "because", Lynx.Term.atom "nil"),
   (Lynx.Term.atom "sources", Lynx.Term.cons (Lynx.Term.tuple #[Lynx.Term.nil, Lynx.Term.atom "c"]) (Lynx.Term.nil))]


theorem coal_lens_eqG (D : Term) :
    Elixir.AshStrangler.Lens.«coalesce_lens/1» (Term.map [(Term.atom "__struct__", Term.atom "Elixir.AshStrangler.Coalesce"), (Term.atom "__spark_metadata__", Term.atom "nil"), (Term.atom "because", Term.atom "nil"), (Term.atom "read_only?", Term.atom "false"), (Term.atom "attribute", Term.atom "a"), (Term.atom "from", Term.atom "c"), (Term.atom "default", D)]) = .ok (coalLG D) := by
  simp (config := {maxSteps := 600000}) [coalLG, Elixir.AshStrangler.Eval.«and3/2», Elixir.AshStrangler.Eval.«or3/2», Elixir.AshStrangler.Eval.«-eval/2-fun-0-/2», Elixir.AshStrangler.Eval.«-eval/2-fun-1-/2», collect_succ, Elixir.AshStrangler.Dsl.Combinators.«touch?/1», Erlang.erlang.«++/2», Elixir.AshStrangler.Lens.«coalesce_lens/1», Elixir.AshStrangler.Lens.«collapse_lens/2», Elixir.AshStrangler.Lens.«collapse_forward/1», Elixir.AshStrangler.Lens.«collapse_write/3», Elixir.AshStrangler.Lens.«collapse_value/4», Elixir.AshStrangler.Lens.«set_or_hold/5», Elixir.AshStrangler.Lens.«hold/3», Elixir.AshStrangler.Lens.«touches?/1», Elixir.AshStrangler.Lens.«guard_refs/1», Elixir.AshStrangler.Lens.«column_ref/1», Elixir.AshStrangler.Lens.«attr_ref/1», Elixir.AshStrangler.Lens.«call/3», Elixir.AshStrangler.Lens.«call/2», Elixir.AshStrangler.Lens.«-collapse_columns/1-fun-0-/1», Elixir.AshStrangler.Lens.«collapse_columns/1», Elixir.AshStrangler.Lens.«collapse_writes/2», Elixir.AshStrangler.Lens.«-collapse_writes/2-fun-0-/3», Elixir.AshStrangler.Lens.«-collapse_lens/2-fun-0-/2», Elixir.AshStrangler.Lens.«-collapse_lens/2-fun-1-/1», Elixir.AshStrangler.Lens.«-collapse_forward/1-fun-0-/1», Elixir.AshStrangler.Lens.«-collapse_forward/1-fun-1-/1», Elixir.AshStrangler.Lens.«-collapse_forward/1-fun-2-/2», Elixir.AshStrangler.Lens.«-collapse_write/3-fun-0-/1», Elixir.AshStrangler.Lens.«-collapse_write/3-fun-1-/2», Elixir.AshStrangler.Lens.«-collapse_write/3-fun-2-/5», Elixir.AshStrangler.Lens.«-touches?/1-fun-0-/1», Elixir.AshStrangler.Lens.«-touches?/1-fun-1-/1», Elixir.AshStrangler.Expr.«refs/1», Elixir.AshStrangler.Lens.«classify/1», Lynx.Term.getMapKeys, Elixir.AshStrangler.Eval.«forward/3», Elixir.AshStrangler.Eval.«put/3», Elixir.Enum.«find_value/2», Elixir.Enum.«find_value/3», Elixir.Keyword.«get_lazy/3», Elixir.Enum.«find_value_list/3», Elixir.AshStrangler.Eval.«context/2», Erlang.erlang.«is_function/2», Erlang.erlang.«is_atom/1», Erlang.erlang.«is_list/1», Erlang.erlang.«=:=/2», Erlang.lists.«keyfind/3», Lynx.Except.andAlso, Lynx.Except.orElse, eval_succ, Elixir.AshStrangler.Eval.«eval/2», Lynx.Dispatcher.step, Elixir.AshStrangler.Eval.«not3/1», Erlang.erlang.«not/1», Elixir.AshStrangler.Eval.«-forward/3-fun-0-/2», Elixir.AshStrangler.Eval.«-forward/3-fun-1-/2», Elixir.AshStrangler.Eval.«-put/3-fun-0-/2», Elixir.AshStrangler.Eval.«-put/3-fun-1-/2», Elixir.AshStrangler.Eval.«forbidden/2», Elixir.AshStrangler.Eval.«fetch!/2», Elixir.Keyword.«get/2», Elixir.Keyword.«get/3», Elixir.Enum.«map/2», Elixir.Enum.«-map/2-lists^map/1-/2», Lynx.Term.mapLookup, Lynx.Term.mapPut, Lynx.Except.tryWith_ok, Lynx.Except.tryWith_error, Erlang.maps.«find/2», Erlang.maps.«put/3», Elixir.Map.«get/2», Elixir.Map.«get/3», Erlang.erlang.«==/2», Erlang.erlang.«/=/2», arith_mul, arith_add, arith_sub, Elixir.AshStrangler.Eval.«-eval/2-fun-7-/3», Elixir.AshStrangler.Eval.«-eval/2-fun-8-/2», Elixir.AshStrangler.Eval.«-eval/2-fun-9-/2», Elixir.AshStrangler.Eval.«-eval/2-fun-4-/3», Elixir.AshStrangler.Eval.«compare/3», Elixir.AshStrangler.Eval.«normalize/1», Elixir.AshStrangler.Eval.«order/2», Lynx.Term.list, arith_nl, scT, refT, notT, callT, optsT, optsP, Elixir.Enum.«-flat_map/2-lists^foldl/2-/3», Elixir.Enum.«-join/2-lists^foldl/2-/3», Elixir.Enum.«-map/2-lists^foldl/2-/3», Elixir.Enum.«-map_intersperse/3-lists^foldl/2-/3», Elixir.Enum.«-reduce/2-lists^foldl/2-/3», Elixir.Enum.«-reduce/3-lists^foldl/2-/3», Elixir.Enum.«-reject/2-lists^foldl/2-/3», Elixir.Enum.«-reverse/1-lists^foldl/2-/3», Elixir.Enum.«-sort/2-lists^foldl/2-/3», Elixir.Enum.«-split_with/2-lists^foldl/2-/3», Elixir.Enum.«-uniq_by/2-lists^foldl/2-/3», Elixir.Enum.«-any?/2-fun-0-/3», Elixir.Enum.«-find/3-fun-0-/3», Elixir.Enum.«-find_value/3-fun-0-/3», Elixir.Enum.«flat_reverse/2», Elixir.Enum.«-join/2-fun-0-/3», Elixir.Enum.«-map/2-fun-0-/3», Elixir.Enum.«-map_intersperse/3-fun-0-/4», Elixir.Enum.«-map_join/3-fun-0-/2», Elixir.Enum.«-split_with/2-fun-0-/3», Elixir.Enum.«-reduce/2-fun-0-/3», Elixir.Enum.«-flat_map/2-anonymous-2-/4», Elixir.Enum.«-join/2-anonymous-2-/4», Elixir.Enum.«-map/2-anonymous-3-/4», Elixir.Enum.«-map_intersperse/3-anonymous-2-/4», Elixir.Enum.«-reduce/2-anonymous-2-/4», Elixir.Enum.«-reduce/3-fun-0-/4», Elixir.Enum.«-reject/2-anonymous-2-/4», Elixir.Enum.«-reverse/1-anonymous-2-/4», Elixir.Enum.«-sort/2-anonymous-2-/4», Elixir.Enum.«-split_with/2-anonymous-2-/4», Elixir.Enum.«-uniq_by/2-anonymous-2-/4», Elixir.Enum.«-reject/2-fun-0-/3», Elixir.Enum.«-reverse/1-fun-0-/2», Elixir.Enum.«erlang:=</2», Elixir.Enum.«to_sort_fun/1», Elixir.Enum.«erlang:>=/2», Elixir.Enum.«-to_sort_fun/1-fun-0-/3», Elixir.Enum.«-to_sort_fun/1-fun-1-/3», Elixir.Enum.«-to_sort_fun/1-fun-2-/3», Elixir.Enum.«-uniq/1-fun-0-/1», Elixir.Enum.«-uniq_by/2-fun-0-/3», Elixir.Enum.«entry_to_string/1», Elixir.Enum.«predicate_list/3», Elixir.Enum.«predicate_range/5», Elixir.Enum.«find_list/3», Elixir.Enum.«join_non_empty_list/3», Elixir.Enum.«map_range/4», Elixir.Enum.«map_intersperse_list/3», Elixir.Enum.«reduce_range/5», Elixir.Enum.«-flat_map/2-anonymous-1-/3», Elixir.Enum.«-flat_map/2-anonymous-3-/3», Elixir.Enum.«-join/2-anonymous-1-/3», Elixir.Enum.«-join/2-anonymous-3-/3», Elixir.Enum.«-map/2-anonymous-2-/3», Elixir.Enum.«-map/2-anonymous-4-/3», Elixir.Enum.«-map_intersperse/3-anonymous-1-/3», Elixir.Enum.«-map_intersperse/3-anonymous-3-/3», Elixir.Enum.«-reduce/2-anonymous-1-/3», Elixir.Enum.«-reduce/2-anonymous-3-/3», Elixir.Enum.«-reduce/3-anonymous-1-/3», Elixir.Enum.«-reduce/3-anonymous-2-/3», Elixir.Enum.«-reject/2-anonymous-1-/3», Elixir.Enum.«-reject/2-anonymous-3-/3», Elixir.Enum.«-reverse/1-anonymous-1-/3», Elixir.Enum.«-reverse/1-anonymous-3-/3», Elixir.Enum.«-sort/2-anonymous-1-/3», Elixir.Enum.«-sort/2-anonymous-3-/3», Elixir.Enum.«-split_with/2-anonymous-1-/3», Elixir.Enum.«-split_with/2-anonymous-3-/3», Elixir.Enum.«-uniq_by/2-anonymous-1-/3», Elixir.Enum.«-uniq_by/2-anonymous-3-/3», Elixir.Enum.«reject_list/2», Elixir.Enum.«sort_reducer/3», Elixir.Enum.«uniq_list/3», Elixir.Enum.«any?/2», Elixir.Enum.«find/3», Elixir.Enum.«map_intersperse/3», Elixir.Enum.«split_with/2», Elixir.Enum.«reduce/2», Elixir.Enum.«reduce/3», Elixir.Enum.«reject/2», Elixir.Enum.«reverse/1», Elixir.Enum.«-sort/2-fun-0-/3», Elixir.Enum.«uniq_by/2», Elixir.Enum.«join_list/2», Elixir.Enum.«find/2», Elixir.Enum.«join/2», Elixir.Enum.«map_join/3», Elixir.Enum.«to_list/1», Elixir.Enum.«uniq/1», Elixir.Enum.«sort_merge/3», Elixir.Enum.«-flat_map/2-fun-0-/3», Elixir.Enum.«flat_map_list/2», Elixir.Enum.«sort_terminator/2», Elixir.Enum.«flat_map/2», Elixir.Enum.«sort/2», Elixir.Enum.«sort/1», Elixir.Keyword.«-keys/1-lists^map/1-/2», Elixir.Keyword.«fetch/2», Elixir.Keyword.«-keys/1-fun-0-/1», Elixir.Keyword.«keys/1», Erlang.lists.«reverse/1», Erlang.lists.«sort/2», Elixir.AshStrangler.Expr.«collect_refs/3», Elixir.AshStrangler.Expr.«-collect_refs/3-fun-0-/3», Elixir.AshStrangler.Expr.«-collect_refs/3-fun-1-/3», Elixir.AshStrangler.Twin.«columns/1», Elixir.AshStrangler.Twin.«-columns/1-fun-0-/1», Elixir.AshStrangler.Twin.«Elixir.Kernel:inspect/1», Elixir.AshStrangler.Twin.«unknown_attribute_message/2», Elixir.AshStrangler.Twin.«column!/2»]





open Classical in
theorem coal_fwdG (k : Nat) (D x : Term) (hD : Elixir.AshStrangler.Scalar.Sc D) (hx : Elixir.AshStrangler.Scalar.Sc x) :
    Elixir.AshStrangler.Eval.«forward/3» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (k + 12)) (coalLG D) (Term.map [(Term.atom "c", x)]) optsT
      = .ok (if x = Term.atom "nil" then D else x) := by
  rcases hD with ⟨m, rfl⟩ | ⟨t, rfl⟩ | ⟨b, v, rfl⟩ <;> rcases hx with ⟨n, rfl⟩ | ⟨s, rfl⟩ | ⟨c, w, rfl⟩ <;> lsimp [coalLG] <;> (by_cases hs : s = "nil" <;> simp [hs])



syntax "gsimp" "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| gsimp [$ls,*]) => `(tactic| simp (config := {maxSteps := 600000, decide := true}) [$ls,*,  Elixir.AshStrangler.Eval.«and3/2», Elixir.AshStrangler.Eval.«or3/2», Elixir.AshStrangler.Eval.«-eval/2-fun-0-/2», Elixir.AshStrangler.Eval.«-eval/2-fun-1-/2», collect_succ, Elixir.AshStrangler.Dsl.Combinators.«touch?/1», Erlang.erlang.«++/2», Elixir.AshStrangler.Lens.«coalesce_lens/1», Elixir.AshStrangler.Lens.«collapse_lens/2», Elixir.AshStrangler.Lens.«collapse_forward/1», Elixir.AshStrangler.Lens.«collapse_write/3», Elixir.AshStrangler.Lens.«collapse_value/4», Elixir.AshStrangler.Lens.«set_or_hold/5», Elixir.AshStrangler.Lens.«hold/3», Elixir.AshStrangler.Lens.«touches?/1», Elixir.AshStrangler.Lens.«guard_refs/1», Elixir.AshStrangler.Lens.«column_ref/1», Elixir.AshStrangler.Lens.«attr_ref/1», Elixir.AshStrangler.Lens.«call/3», Elixir.AshStrangler.Lens.«call/2», Elixir.AshStrangler.Lens.«-collapse_columns/1-fun-0-/1», Elixir.AshStrangler.Lens.«collapse_columns/1», Elixir.AshStrangler.Lens.«collapse_writes/2», Elixir.AshStrangler.Lens.«-collapse_writes/2-fun-0-/3», Elixir.AshStrangler.Lens.«-collapse_lens/2-fun-0-/2», Elixir.AshStrangler.Lens.«-collapse_lens/2-fun-1-/1», Elixir.AshStrangler.Lens.«-collapse_forward/1-fun-0-/1», Elixir.AshStrangler.Lens.«-collapse_forward/1-fun-1-/1», Elixir.AshStrangler.Lens.«-collapse_forward/1-fun-2-/2», Elixir.AshStrangler.Lens.«-collapse_write/3-fun-0-/1», Elixir.AshStrangler.Lens.«-collapse_write/3-fun-1-/2», Elixir.AshStrangler.Lens.«-collapse_write/3-fun-2-/5», Elixir.AshStrangler.Lens.«-touches?/1-fun-0-/1», Elixir.AshStrangler.Lens.«-touches?/1-fun-1-/1», Elixir.AshStrangler.Expr.«refs/1», Elixir.AshStrangler.Lens.«classify/1», Lynx.Term.getMapKeys, Elixir.AshStrangler.Eval.«forward/3», Elixir.AshStrangler.Eval.«put/3», Elixir.Enum.«find_value/2», Elixir.Enum.«find_value/3», Elixir.Keyword.«get_lazy/3», Elixir.Enum.«find_value_list/3», Elixir.AshStrangler.Eval.«context/2», Erlang.erlang.«is_function/2», Erlang.erlang.«is_atom/1», Erlang.erlang.«is_list/1», Erlang.erlang.«=:=/2», Erlang.lists.«keyfind/3», Lynx.Except.andAlso, Lynx.Except.orElse, eval_succ, Elixir.AshStrangler.Eval.«eval/2», Lynx.Dispatcher.step, Elixir.AshStrangler.Eval.«not3/1», Erlang.erlang.«not/1», Elixir.AshStrangler.Eval.«-forward/3-fun-0-/2», Elixir.AshStrangler.Eval.«-forward/3-fun-1-/2», Elixir.AshStrangler.Eval.«-put/3-fun-0-/2», Elixir.AshStrangler.Eval.«-put/3-fun-1-/2», Elixir.Keyword.«get/2», Elixir.Keyword.«get/3», Elixir.Enum.«map/2», Elixir.Enum.«-map/2-lists^map/1-/2», Lynx.Term.mapLookup, Lynx.Term.mapPut, Lynx.Except.tryWith_ok, Lynx.Except.tryWith_error, Erlang.maps.«find/2», Erlang.maps.«put/3», Elixir.Map.«get/2», Elixir.Map.«get/3», Erlang.erlang.«==/2», Erlang.erlang.«/=/2», arith_mul, arith_add, arith_sub, Elixir.AshStrangler.Eval.«-eval/2-fun-7-/3», Elixir.AshStrangler.Eval.«-eval/2-fun-8-/2», Elixir.AshStrangler.Eval.«-eval/2-fun-9-/2», Elixir.AshStrangler.Eval.«-eval/2-fun-4-/3», Lynx.Term.list, arith_nl, scT, refT, notT, callT, optsT, optsP, Elixir.Enum.«-flat_map/2-lists^foldl/2-/3», Elixir.Enum.«-join/2-lists^foldl/2-/3», Elixir.Enum.«-map/2-lists^foldl/2-/3», Elixir.Enum.«-map_intersperse/3-lists^foldl/2-/3», Elixir.Enum.«-reduce/2-lists^foldl/2-/3», Elixir.Enum.«-reduce/3-lists^foldl/2-/3», Elixir.Enum.«-reject/2-lists^foldl/2-/3», Elixir.Enum.«-reverse/1-lists^foldl/2-/3», Elixir.Enum.«-sort/2-lists^foldl/2-/3», Elixir.Enum.«-split_with/2-lists^foldl/2-/3», Elixir.Enum.«-uniq_by/2-lists^foldl/2-/3», Elixir.Enum.«-any?/2-fun-0-/3», Elixir.Enum.«-find/3-fun-0-/3», Elixir.Enum.«-find_value/3-fun-0-/3», Elixir.Enum.«flat_reverse/2», Elixir.Enum.«-join/2-fun-0-/3», Elixir.Enum.«-map/2-fun-0-/3», Elixir.Enum.«-map_intersperse/3-fun-0-/4», Elixir.Enum.«-map_join/3-fun-0-/2», Elixir.Enum.«-split_with/2-fun-0-/3», Elixir.Enum.«-reduce/2-fun-0-/3», Elixir.Enum.«-flat_map/2-anonymous-2-/4», Elixir.Enum.«-join/2-anonymous-2-/4», Elixir.Enum.«-map/2-anonymous-3-/4», Elixir.Enum.«-map_intersperse/3-anonymous-2-/4», Elixir.Enum.«-reduce/2-anonymous-2-/4», Elixir.Enum.«-reduce/3-fun-0-/4», Elixir.Enum.«-reject/2-anonymous-2-/4», Elixir.Enum.«-reverse/1-anonymous-2-/4», Elixir.Enum.«-sort/2-anonymous-2-/4», Elixir.Enum.«-split_with/2-anonymous-2-/4», Elixir.Enum.«-uniq_by/2-anonymous-2-/4», Elixir.Enum.«-reject/2-fun-0-/3», Elixir.Enum.«-reverse/1-fun-0-/2», Elixir.Enum.«erlang:=</2», Elixir.Enum.«to_sort_fun/1», Elixir.Enum.«erlang:>=/2», Elixir.Enum.«-to_sort_fun/1-fun-0-/3», Elixir.Enum.«-to_sort_fun/1-fun-1-/3», Elixir.Enum.«-to_sort_fun/1-fun-2-/3», Elixir.Enum.«-uniq/1-fun-0-/1», Elixir.Enum.«-uniq_by/2-fun-0-/3», Elixir.Enum.«entry_to_string/1», Elixir.Enum.«predicate_list/3», Elixir.Enum.«predicate_range/5», Elixir.Enum.«find_list/3», Elixir.Enum.«join_non_empty_list/3», Elixir.Enum.«map_range/4», Elixir.Enum.«map_intersperse_list/3», Elixir.Enum.«reduce_range/5», Elixir.Enum.«-flat_map/2-anonymous-1-/3», Elixir.Enum.«-flat_map/2-anonymous-3-/3», Elixir.Enum.«-join/2-anonymous-1-/3», Elixir.Enum.«-join/2-anonymous-3-/3», Elixir.Enum.«-map/2-anonymous-2-/3», Elixir.Enum.«-map/2-anonymous-4-/3», Elixir.Enum.«-map_intersperse/3-anonymous-1-/3», Elixir.Enum.«-map_intersperse/3-anonymous-3-/3», Elixir.Enum.«-reduce/2-anonymous-1-/3», Elixir.Enum.«-reduce/2-anonymous-3-/3», Elixir.Enum.«-reduce/3-anonymous-1-/3», Elixir.Enum.«-reduce/3-anonymous-2-/3», Elixir.Enum.«-reject/2-anonymous-1-/3», Elixir.Enum.«-reject/2-anonymous-3-/3», Elixir.Enum.«-reverse/1-anonymous-1-/3», Elixir.Enum.«-reverse/1-anonymous-3-/3», Elixir.Enum.«-sort/2-anonymous-1-/3», Elixir.Enum.«-sort/2-anonymous-3-/3», Elixir.Enum.«-split_with/2-anonymous-1-/3», Elixir.Enum.«-split_with/2-anonymous-3-/3», Elixir.Enum.«-uniq_by/2-anonymous-1-/3», Elixir.Enum.«-uniq_by/2-anonymous-3-/3», Elixir.Enum.«reject_list/2», Elixir.Enum.«sort_reducer/3», Elixir.Enum.«uniq_list/3», Elixir.Enum.«any?/2», Elixir.Enum.«find/3», Elixir.Enum.«map_intersperse/3», Elixir.Enum.«split_with/2», Elixir.Enum.«reduce/2», Elixir.Enum.«reduce/3», Elixir.Enum.«reject/2», Elixir.Enum.«reverse/1», Elixir.Enum.«-sort/2-fun-0-/3», Elixir.Enum.«uniq_by/2», Elixir.Enum.«join_list/2», Elixir.Enum.«find/2», Elixir.Enum.«join/2», Elixir.Enum.«map_join/3», Elixir.Enum.«to_list/1», Elixir.Enum.«uniq/1», Elixir.Enum.«sort_merge/3», Elixir.Enum.«-flat_map/2-fun-0-/3», Elixir.Enum.«flat_map_list/2», Elixir.Enum.«sort_terminator/2», Elixir.Enum.«flat_map/2», Elixir.Enum.«sort/2», Elixir.Enum.«sort/1», Elixir.Keyword.«-keys/1-lists^map/1-/2», Elixir.Keyword.«fetch/2», Elixir.Keyword.«-keys/1-fun-0-/1», Elixir.Keyword.«keys/1», Erlang.lists.«reverse/1», Erlang.lists.«sort/2», Elixir.AshStrangler.Expr.«collect_refs/3», Elixir.AshStrangler.Expr.«-collect_refs/3-fun-0-/3», Elixir.AshStrangler.Expr.«-collect_refs/3-fun-1-/3», Elixir.AshStrangler.Twin.«columns/1», Elixir.AshStrangler.Twin.«-columns/1-fun-0-/1», Elixir.AshStrangler.Twin.«Elixir.Kernel:inspect/1», Elixir.AshStrangler.Twin.«unknown_attribute_message/2», Elixir.AshStrangler.Twin.«column!/2»])


open Classical in
theorem coal_putG (k : Nat) (D v : Term) (hD : Elixir.AshStrangler.Scalar.Sc D) (hDn : D ≠ Term.atom "nil")
    (hv : Elixir.AshStrangler.Scalar.Sc v) (s : String) (ht : s = "true" ∨ s = "false" ∨ s = "nil")
    (hc : Elixir.AshStrangler.Eval.«compare/3» (Term.atom "==") v D = .ok (Term.atom s)) (opts : Term) (ho : opts = optsT ∨ ∃ P, opts = optsP P) :
    Elixir.AshStrangler.Eval.«put/3» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (k + 12)) (coalLG D) (Term.map [(Term.atom "a", v)]) opts
      = .ok (Term.tuple #[Term.atom "ok", Term.list [Term.tuple #[Term.atom "c", if s = "true" then Term.atom "nil" else v]]]) := by
  have hl := Elixir.AshStrangler.Scalar.lit_of_sc hD
  have hp := Elixir.AshStrangler.Scalar.plain_of_sc hv
  rcases ho with rfl | ⟨P, rfl⟩ <;> rcases ht with rfl | rfl | rfl <;>
    gsimp [coalLG, optsT, optsP, hc, hDn, Elixir.AshStrangler.Scalar.eval_lit _ _ _ hl, Elixir.AshStrangler.Scalar.fetch_plain _ _ _ hp]


theorem known_of (x : Term) (h : Elixir.AshStrangler.Laws.LensSemiTest.«known?/1» x = .ok Lynx.Term.true) :
    Elixir.AshStrangler.Scalar.Sc x ∧ x ≠ Term.atom "nil" := by
  unfold Elixir.AshStrangler.Laws.LensSemiTest.«known?/1» at h
  obtain ⟨h1, h2⟩ := Elixir.AshStrangler.LensRT.andAlso_true _ _ h
  exact ⟨Elixir.AshStrangler.Scalar.sc_of _ h1, Elixir.AshStrangler.Scalar.ne_nil_of _ h2⟩

theorem ne_of_ne (a b : Term) (h : Erlang.erlang.«/=/2» a b = .ok Lynx.Term.true) :
    Erlang.erlang.«==/2» a b = .ok (Term.atom "false") := by
  unfold Erlang.erlang.«/=/2» at h
  unfold Erlang.erlang.«==/2»
  split at h <;> simp_all [Lynx.Term.true, Lynx.Term.false]

theorem norm_eq (t : Term) (ht : Elixir.AshStrangler.Scalar.Sc t) :
    Elixir.AshStrangler.Laws.LensSemiTest.«norm/1» t = Elixir.AshStrangler.Eval.«normalize/1» t := by
  rcases ht with ⟨n, rfl⟩ | ⟨s, rfl⟩ | ⟨b, w, rfl⟩ <;>
  first | rfl | simp [Elixir.AshStrangler.Laws.LensSemiTest.«norm/1», Elixir.AshStrangler.Eval.«normalize/1», Lynx.Term.getMapKeys,
    Erlang.erlang.«is_atom/1», Lynx.Except.guard, Lynx.Except.andAlso]

theorem cmp_false (x D : Term) (hx : Elixir.AshStrangler.Scalar.Sc x) (hxn : x ≠ Term.atom "nil")
    (hD : Elixir.AshStrangler.Scalar.Sc D) (hDn : D ≠ Term.atom "nil")
    (h : Elixir.AshStrangler.Laws.LensSemiTest.«apart?/2» x D = .ok Lynx.Term.true) :
    Elixir.AshStrangler.Eval.«compare/3» (Term.atom "==") x D = .ok (Term.atom "false") := by
  obtain ⟨s, b, hc, ht, e, hb, hsb, hs'⟩ := Elixir.AshStrangler.Scalar.cmp_uni x D hx hxn hD
  obtain ⟨nx, hnx, -, -⟩ := Elixir.AshStrangler.Scalar.normalize_sc x hx
  obtain ⟨nD, hnD, -, -⟩ := Elixir.AshStrangler.Scalar.normalize_sc D hD
  unfold Elixir.AshStrangler.Laws.LensSemiTest.«apart?/2» at h
  rw [norm_eq x hx, norm_eq D hD] at h
  simp only [hnx, hnD, bind, Except.bind] at h e
  have h2 := ne_of_ne _ _ h
  rw [h2] at e
  have hb' : b = "false" := by simpa using e.symm
  have hs2 : s ≠ "nil" := fun hh => hDn (hs'.mp hh)
  have hs3 : s ≠ "true" := fun hh => by have := hsb.mp hh; simp_all
  rcases ht with h' | h' | h'
  · exact absurd h' hs3
  · simpa [h'] using hc
  · exact absurd h' hs2

theorem cmp_self (D : Term) (hD : Elixir.AshStrangler.Scalar.Sc D) (hDn : D ≠ Term.atom "nil") :
    Elixir.AshStrangler.Eval.«compare/3» (Term.atom "==") D D = .ok (Term.atom "true") := by
  obtain ⟨s, b, hc, ht, e, hb, hsb, hs'⟩ := Elixir.AshStrangler.Scalar.cmp_uni D D hD hDn hD
  obtain ⟨nD, hnD, -, -⟩ := Elixir.AshStrangler.Scalar.normalize_sc D hD
  simp only [hnD, bind, Except.bind] at e
  have hb' : b = "true" := by
    have : Erlang.erlang.«==/2» nD nD = .ok (Term.atom "true") := by simp [Erlang.erlang.«==/2»]
    rw [this] at e; simpa using e.symm
  have : s = "true" := hsb.mpr hb'
  simpa [this] using hc

theorem cmp_nil_left (D : Term) :
    Elixir.AshStrangler.Eval.«compare/3» (Term.atom "==") (Term.atom "nil") D = .ok (Term.atom "nil") := by
  simp [Elixir.AshStrangler.Eval.«compare/3»]

theorem coal_classifyG (D : Term) : Elixir.AshStrangler.Lens.«classify/1» (coalLG D) = .ok (Term.tuple #[Term.atom "transformation", Term.list [Term.tuple #[Term.atom "invertible", Term.atom "semi"]]]) := by
  simp [Elixir.AshStrangler.Lens.«classify/1», coalLG, Lynx.Term.getMapKeys, Lynx.Term.list]


open Classical in
theorem coal_fwdG0 (k : Nat) (D x : Term) (hD : Elixir.AshStrangler.Scalar.Sc D) (hx : Elixir.AshStrangler.Scalar.Sc x) :
    Elixir.AshStrangler.Eval.«forward/3» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (k + 12)) (coalLG D) (Term.map [(Term.atom "c", x)]) (Term.list [Term.tuple #[Term.atom "now", Term.integer 0]])
      = .ok (if x = Term.atom "nil" then D else x) :=
  coal_fwdG k D x hD hx

open Classical in
theorem coal_putG0 (k : Nat) (D v : Term) (hD : Elixir.AshStrangler.Scalar.Sc D) (hDn : D ≠ Term.atom "nil")
    (hv : Elixir.AshStrangler.Scalar.Sc v) (s : String) (ht : s = "true" ∨ s = "false" ∨ s = "nil")
    (hc : Elixir.AshStrangler.Eval.«compare/3» (Term.atom "==") v D = .ok (Term.atom s)) :
    Elixir.AshStrangler.Eval.«put/3» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (k + 12)) (coalLG D) (Term.map [(Term.atom "a", v)]) (Term.list [Term.tuple #[Term.atom "now", Term.integer 0]])
      = .ok (Term.tuple #[Term.atom "ok", Term.list [Term.tuple #[Term.atom "c", if s = "true" then Term.atom "nil" else v]]]) :=
  coal_putG k D v hD hDn hv s ht hc _ (Or.inl rfl)

open Classical in
theorem coal_putGP (k : Nat) (D v : Term) (hD : Elixir.AshStrangler.Scalar.Sc D) (hDn : D ≠ Term.atom "nil")
    (hv : Elixir.AshStrangler.Scalar.Sc v) (s : String) (ht : s = "true" ∨ s = "false" ∨ s = "nil")
    (hc : Elixir.AshStrangler.Eval.«compare/3» (Term.atom "==") v D = .ok (Term.atom s)) (P : Term) :
    Elixir.AshStrangler.Eval.«put/3» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (k + 12)) (coalLG D) (Term.map [(Term.atom "a", v)]) (Term.list [Term.tuple #[Term.atom "now", Term.integer 0], Term.tuple #[Term.atom "prior", P]])
      = .ok (Term.tuple #[Term.atom "ok", Term.list [Term.tuple #[Term.atom "c", if s = "true" then Term.atom "nil" else v]]]) :=
  coal_putG k D v hD hDn hv s ht hc _ (Or.inr ⟨P, rfl⟩)

end Elixir.AshStrangler.LensSemi

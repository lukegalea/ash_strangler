-- SPDX-FileCopyrightText: 2026 Luke Galea
--
-- SPDX-License-Identifier: MIT

module
public import Lynx
public import Elixir.AshStrangler.Eval
public import Elixir.AshStrangler.Lens
public import Erlang.program
public import LensCommon
@[expose] public section

set_option maxHeartbeats 8000000
set_option maxRecDepth 200000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Elixir.AshStrangler.LensRT

open Lynx Lynx.Term
def decEntry (l1 l2 m1 m2 : Int) : Term := Term.map [(Term.atom "__struct__", Term.atom "Elixir.AshStrangler.Decode"), (Term.atom "__spark_metadata__", Term.atom "nil"), (Term.atom "because", Term.atom "nil"), (Term.atom "read_only?", Term.atom "false"), (Term.atom "attribute", Term.atom "a"), (Term.atom "from", Term.atom "c"), (Term.atom "values", Term.list [Term.tuple #[Term.integer l1, Term.integer m1], Term.tuple #[Term.integer l2, Term.integer m2]])]
def decL (l1 l2 m1 m2 : Int) : Term := Term.map [(Term.atom "__struct__", Term.atom "Elixir.AshStrangler.Lens"), (Term.atom "opaque?", Term.atom "false"), (Term.atom "read_only?", Term.atom "false"), (Term.atom "attribute", Term.atom "a"), (Term.atom "entry", decEntry l1 l2 m1 m2), (Term.atom "combinator", Term.atom "decode"), (Term.atom "forward", scT "c" (integer l1, integer m1) (integer l2, integer m2)), (Term.atom "writes", Term.cons (Term.tuple #[atom "c", scT "a" (integer m1, integer l1) (integer m2, integer l2)]) Term.nil), (Term.atom "invertible", Term.atom "yes"), (Term.atom "type", Term.atom "transformation"), (Term.atom "subtypes", Term.cons (atom "conditional") Term.nil), (Term.atom "because", Term.atom "nil"), (Term.atom "sources", Term.cons (Term.tuple #[Term.nil, atom "c"]) Term.nil)]

theorem dec_lens_eq (d : Nat) (l1 l2 m1 m2 : Int) :
    Elixir.AshStrangler.Lens.«decode_lens/2» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 12)) (Term.map [(Term.atom "__struct__", Term.atom "Elixir.AshStrangler.Decode"), (Term.atom "__spark_metadata__", Term.atom "nil"), (Term.atom "because", Term.atom "nil"), (Term.atom "read_only?", Term.atom "false"), (Term.atom "attribute", Term.atom "a"), (Term.atom "from", Term.atom "c"), (Term.atom "values", Term.list [Term.tuple #[Term.integer l1, Term.integer m1], Term.tuple #[Term.integer l2, Term.integer m2]])]) (Term.list [Term.tuple #[Term.integer l1, Term.integer m1], Term.tuple #[Term.integer l2, Term.integer m2]]) = .ok (decL l1 l2 m1 m2) := by
  simp (config := {maxSteps := 600000}) [Elixir.AshStrangler.Lens.«decode_lens/2», Elixir.AshStrangler.Lens.«classify/1», Elixir.AshStrangler.Lens.«call/3», Elixir.AshStrangler.Lens.«column_ref/1», Elixir.AshStrangler.Lens.«attr_ref/1», Lynx.Term.getMapKeys, Lynx.Term.list, decEntry, decL, scT, refT, notT, callT, Elixir.Enum.«map/2», Elixir.Enum.«-map/2-lists^map/1-/2», Elixir.AshStrangler.Lens.«-decode_lens/2-fun-0-/1», Elixir.AshStrangler.Lens.«-decode_lens/2-fun-1-/1», Elixir.AshStrangler.Lens.«call/2», Erlang.erlang.«is_function/2», Lynx.Except.tryWith_ok]

theorem dec_fwd_l1 (d : Nat) (l1 l2 m1 m2 : Int)   :
    Elixir.AshStrangler.Eval.«forward/3» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 12)) (decL l1 l2 m1 m2) (Term.map [(Term.atom "c", Term.integer l1)]) optsT = .ok (Term.integer m1) := by
  simp (config := {maxSteps := 600000}) [decL, decEntry, Elixir.AshStrangler.Lens.«decode_lens/2», Elixir.AshStrangler.Lens.«classify/1», Elixir.AshStrangler.Lens.«call/3», Elixir.AshStrangler.Lens.«column_ref/1», Elixir.AshStrangler.Lens.«attr_ref/1», Lynx.Term.getMapKeys,
    Elixir.AshStrangler.Eval.«forward/3», Elixir.AshStrangler.Eval.«put/3», Elixir.Enum.«find_value/2», Elixir.Enum.«find_value/3», Elixir.Keyword.«get_lazy/3», Elixir.Enum.«find_value_list/3», Elixir.AshStrangler.Eval.«context/2», Erlang.erlang.«is_function/2», Erlang.erlang.«is_atom/1», Erlang.erlang.«is_list/1», Erlang.erlang.«=:=/2», Erlang.lists.«keyfind/3», Lynx.Except.andAlso, Lynx.Except.orElse,
    eval_succ, Elixir.AshStrangler.Eval.«eval/2», Lynx.Dispatcher.step, Elixir.AshStrangler.Eval.«not3/1», Erlang.erlang.«not/1»,
    Elixir.AshStrangler.Eval.«-forward/3-fun-0-/2», Elixir.AshStrangler.Eval.«-forward/3-fun-1-/2», Elixir.AshStrangler.Eval.«-put/3-fun-0-/2», Elixir.AshStrangler.Eval.«-put/3-fun-1-/2», Elixir.AshStrangler.Eval.«forbidden/2», Elixir.AshStrangler.Eval.«fetch!/2», Elixir.Keyword.«get/2», Elixir.Keyword.«get/3», Elixir.Enum.«map/2», Elixir.Enum.«-map/2-lists^map/1-/2», Lynx.Term.mapLookup, Lynx.Term.mapPut, Lynx.Except.tryWith_ok, Lynx.Except.tryWith_error, Erlang.maps.«find/2», Erlang.maps.«put/3», Elixir.Map.«get/2», Elixir.Map.«get/3», Erlang.erlang.«==/2», Erlang.erlang.«/=/2», arith_mul, arith_add, arith_sub, Elixir.AshStrangler.Eval.«-eval/2-fun-7-/3», Elixir.AshStrangler.Eval.«-eval/2-fun-8-/2», Elixir.AshStrangler.Eval.«-eval/2-fun-9-/2», Elixir.AshStrangler.Eval.«-eval/2-fun-4-/3», Elixir.AshStrangler.Eval.«compare/3», Elixir.AshStrangler.Eval.«normalize/1», Elixir.AshStrangler.Eval.«order/2», Elixir.Enum.«find_value/3», Elixir.Enum.«find_value_list/3», Lynx.Term.list, arith_mul, arith_add, arith_sub, arith_nl, Lynx.Term.list, scT, refT, notT, callT, optsT, optsP]

theorem dec_fwd_l2 (d : Nat) (l1 l2 m1 m2 : Int) (h1 : l1 ≠ l2)  :
    Elixir.AshStrangler.Eval.«forward/3» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 12)) (decL l1 l2 m1 m2) (Term.map [(Term.atom "c", Term.integer l2)]) optsT = .ok (Term.integer m2) := by
  (rcases Int.lt_or_gt_of_ne h1 with hlt | hlt <;> have a1 := Int.ne_of_lt hlt <;> have a2 := (Int.ne_of_lt hlt).symm <;> have a3 := Int.lt_asymm hlt <;> simp (config := {maxSteps := 600000}) [hlt, a1, a2, a3, decL, decEntry, Elixir.AshStrangler.Lens.«decode_lens/2», Elixir.AshStrangler.Lens.«classify/1», Elixir.AshStrangler.Lens.«call/3», Elixir.AshStrangler.Lens.«column_ref/1», Elixir.AshStrangler.Lens.«attr_ref/1», Lynx.Term.getMapKeys,
    Elixir.AshStrangler.Eval.«forward/3», Elixir.AshStrangler.Eval.«put/3», Elixir.Enum.«find_value/2», Elixir.Enum.«find_value/3», Elixir.Keyword.«get_lazy/3», Elixir.Enum.«find_value_list/3», Elixir.AshStrangler.Eval.«context/2», Erlang.erlang.«is_function/2», Erlang.erlang.«is_atom/1», Erlang.erlang.«is_list/1», Erlang.erlang.«=:=/2», Erlang.lists.«keyfind/3», Lynx.Except.andAlso, Lynx.Except.orElse,
    eval_succ, Elixir.AshStrangler.Eval.«eval/2», Lynx.Dispatcher.step, Elixir.AshStrangler.Eval.«not3/1», Erlang.erlang.«not/1»,
    Elixir.AshStrangler.Eval.«-forward/3-fun-0-/2», Elixir.AshStrangler.Eval.«-forward/3-fun-1-/2», Elixir.AshStrangler.Eval.«-put/3-fun-0-/2», Elixir.AshStrangler.Eval.«-put/3-fun-1-/2», Elixir.AshStrangler.Eval.«forbidden/2», Elixir.AshStrangler.Eval.«fetch!/2», Elixir.Keyword.«get/2», Elixir.Keyword.«get/3», Elixir.Enum.«map/2», Elixir.Enum.«-map/2-lists^map/1-/2», Lynx.Term.mapLookup, Lynx.Term.mapPut, Lynx.Except.tryWith_ok, Lynx.Except.tryWith_error, Erlang.maps.«find/2», Erlang.maps.«put/3», Elixir.Map.«get/2», Elixir.Map.«get/3», Erlang.erlang.«==/2», Erlang.erlang.«/=/2», arith_mul, arith_add, arith_sub, Elixir.AshStrangler.Eval.«-eval/2-fun-7-/3», Elixir.AshStrangler.Eval.«-eval/2-fun-8-/2», Elixir.AshStrangler.Eval.«-eval/2-fun-9-/2», Elixir.AshStrangler.Eval.«-eval/2-fun-4-/3», Elixir.AshStrangler.Eval.«compare/3», Elixir.AshStrangler.Eval.«normalize/1», Elixir.AshStrangler.Eval.«order/2», Elixir.Enum.«find_value/3», Elixir.Enum.«find_value_list/3», Lynx.Term.list, arith_mul, arith_add, arith_sub, arith_nl, Lynx.Term.list, scT, refT, notT, callT, optsT, optsP, h1, h1.symm])

theorem dec_fwd_nil (d : Nat) (l1 l2 m1 m2 : Int)   :
    Elixir.AshStrangler.Eval.«forward/3» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 12)) (decL l1 l2 m1 m2) (Term.map [(Term.atom "c", Term.atom "nil")]) optsT = .ok (Term.atom "nil") := by
  simp (config := {maxSteps := 600000}) [decL, decEntry, Elixir.AshStrangler.Lens.«decode_lens/2», Elixir.AshStrangler.Lens.«classify/1», Elixir.AshStrangler.Lens.«call/3», Elixir.AshStrangler.Lens.«column_ref/1», Elixir.AshStrangler.Lens.«attr_ref/1», Lynx.Term.getMapKeys,
    Elixir.AshStrangler.Eval.«forward/3», Elixir.AshStrangler.Eval.«put/3», Elixir.Enum.«find_value/2», Elixir.Enum.«find_value/3», Elixir.Keyword.«get_lazy/3», Elixir.Enum.«find_value_list/3», Elixir.AshStrangler.Eval.«context/2», Erlang.erlang.«is_function/2», Erlang.erlang.«is_atom/1», Erlang.erlang.«is_list/1», Erlang.erlang.«=:=/2», Erlang.lists.«keyfind/3», Lynx.Except.andAlso, Lynx.Except.orElse,
    eval_succ, Elixir.AshStrangler.Eval.«eval/2», Lynx.Dispatcher.step, Elixir.AshStrangler.Eval.«not3/1», Erlang.erlang.«not/1»,
    Elixir.AshStrangler.Eval.«-forward/3-fun-0-/2», Elixir.AshStrangler.Eval.«-forward/3-fun-1-/2», Elixir.AshStrangler.Eval.«-put/3-fun-0-/2», Elixir.AshStrangler.Eval.«-put/3-fun-1-/2», Elixir.AshStrangler.Eval.«forbidden/2», Elixir.AshStrangler.Eval.«fetch!/2», Elixir.Keyword.«get/2», Elixir.Keyword.«get/3», Elixir.Enum.«map/2», Elixir.Enum.«-map/2-lists^map/1-/2», Lynx.Term.mapLookup, Lynx.Term.mapPut, Lynx.Except.tryWith_ok, Lynx.Except.tryWith_error, Erlang.maps.«find/2», Erlang.maps.«put/3», Elixir.Map.«get/2», Elixir.Map.«get/3», Erlang.erlang.«==/2», Erlang.erlang.«/=/2», arith_mul, arith_add, arith_sub, Elixir.AshStrangler.Eval.«-eval/2-fun-7-/3», Elixir.AshStrangler.Eval.«-eval/2-fun-8-/2», Elixir.AshStrangler.Eval.«-eval/2-fun-9-/2», Elixir.AshStrangler.Eval.«-eval/2-fun-4-/3», Elixir.AshStrangler.Eval.«compare/3», Elixir.AshStrangler.Eval.«normalize/1», Elixir.AshStrangler.Eval.«order/2», Elixir.Enum.«find_value/3», Elixir.Enum.«find_value_list/3», Lynx.Term.list, arith_mul, arith_add, arith_sub, arith_nl, Lynx.Term.list, scT, refT, notT, callT, optsT, optsP]

theorem dec_put_m1 (d : Nat) (l1 l2 m1 m2 : Int)  (opts : Term) (ho : opts = optsT ∨ ∃ P, opts = optsP P) :
    Elixir.AshStrangler.Eval.«put/3» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 12)) (decL l1 l2 m1 m2) (Term.map [(Term.atom "a", Term.integer m1)]) opts = .ok (Term.tuple #[Term.atom "ok", Term.list [Term.tuple #[Term.atom "c", Term.integer l1]]]) := by
  rcases ho with rfl | ⟨P, rfl⟩ <;> simp (config := {maxSteps := 600000}) [decL, decEntry, Elixir.AshStrangler.Lens.«decode_lens/2», Elixir.AshStrangler.Lens.«classify/1», Elixir.AshStrangler.Lens.«call/3», Elixir.AshStrangler.Lens.«column_ref/1», Elixir.AshStrangler.Lens.«attr_ref/1», Lynx.Term.getMapKeys,
    Elixir.AshStrangler.Eval.«forward/3», Elixir.AshStrangler.Eval.«put/3», Elixir.Enum.«find_value/2», Elixir.Enum.«find_value/3», Elixir.Keyword.«get_lazy/3», Elixir.Enum.«find_value_list/3», Elixir.AshStrangler.Eval.«context/2», Erlang.erlang.«is_function/2», Erlang.erlang.«is_atom/1», Erlang.erlang.«is_list/1», Erlang.erlang.«=:=/2», Erlang.lists.«keyfind/3», Lynx.Except.andAlso, Lynx.Except.orElse,
    eval_succ, Elixir.AshStrangler.Eval.«eval/2», Lynx.Dispatcher.step, Elixir.AshStrangler.Eval.«not3/1», Erlang.erlang.«not/1»,
    Elixir.AshStrangler.Eval.«-forward/3-fun-0-/2», Elixir.AshStrangler.Eval.«-forward/3-fun-1-/2», Elixir.AshStrangler.Eval.«-put/3-fun-0-/2», Elixir.AshStrangler.Eval.«-put/3-fun-1-/2», Elixir.AshStrangler.Eval.«forbidden/2», Elixir.AshStrangler.Eval.«fetch!/2», Elixir.Keyword.«get/2», Elixir.Keyword.«get/3», Elixir.Enum.«map/2», Elixir.Enum.«-map/2-lists^map/1-/2», Lynx.Term.mapLookup, Lynx.Term.mapPut, Lynx.Except.tryWith_ok, Lynx.Except.tryWith_error, Erlang.maps.«find/2», Erlang.maps.«put/3», Elixir.Map.«get/2», Elixir.Map.«get/3», Erlang.erlang.«==/2», Erlang.erlang.«/=/2», arith_mul, arith_add, arith_sub, Elixir.AshStrangler.Eval.«-eval/2-fun-7-/3», Elixir.AshStrangler.Eval.«-eval/2-fun-8-/2», Elixir.AshStrangler.Eval.«-eval/2-fun-9-/2», Elixir.AshStrangler.Eval.«-eval/2-fun-4-/3», Elixir.AshStrangler.Eval.«compare/3», Elixir.AshStrangler.Eval.«normalize/1», Elixir.AshStrangler.Eval.«order/2», Elixir.Enum.«find_value/3», Elixir.Enum.«find_value_list/3», Lynx.Term.list, arith_mul, arith_add, arith_sub, arith_nl, Lynx.Term.list, scT, refT, notT, callT, optsT, optsP]

theorem dec_put_m2 (d : Nat) (l1 l2 m1 m2 : Int) (h2 : m1 ≠ m2) (opts : Term) (ho : opts = optsT ∨ ∃ P, opts = optsP P) :
    Elixir.AshStrangler.Eval.«put/3» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 12)) (decL l1 l2 m1 m2) (Term.map [(Term.atom "a", Term.integer m2)]) opts = .ok (Term.tuple #[Term.atom "ok", Term.list [Term.tuple #[Term.atom "c", Term.integer l2]]]) := by
  rcases ho with rfl | ⟨P, rfl⟩ <;> (rcases Int.lt_or_gt_of_ne h2 with hlt | hlt <;> have a1 := Int.ne_of_lt hlt <;> have a2 := (Int.ne_of_lt hlt).symm <;> have a3 := Int.lt_asymm hlt <;> simp (config := {maxSteps := 600000}) [hlt, a1, a2, a3, decL, decEntry, Elixir.AshStrangler.Lens.«decode_lens/2», Elixir.AshStrangler.Lens.«classify/1», Elixir.AshStrangler.Lens.«call/3», Elixir.AshStrangler.Lens.«column_ref/1», Elixir.AshStrangler.Lens.«attr_ref/1», Lynx.Term.getMapKeys,
    Elixir.AshStrangler.Eval.«forward/3», Elixir.AshStrangler.Eval.«put/3», Elixir.Enum.«find_value/2», Elixir.Enum.«find_value/3», Elixir.Keyword.«get_lazy/3», Elixir.Enum.«find_value_list/3», Elixir.AshStrangler.Eval.«context/2», Erlang.erlang.«is_function/2», Erlang.erlang.«is_atom/1», Erlang.erlang.«is_list/1», Erlang.erlang.«=:=/2», Erlang.lists.«keyfind/3», Lynx.Except.andAlso, Lynx.Except.orElse,
    eval_succ, Elixir.AshStrangler.Eval.«eval/2», Lynx.Dispatcher.step, Elixir.AshStrangler.Eval.«not3/1», Erlang.erlang.«not/1»,
    Elixir.AshStrangler.Eval.«-forward/3-fun-0-/2», Elixir.AshStrangler.Eval.«-forward/3-fun-1-/2», Elixir.AshStrangler.Eval.«-put/3-fun-0-/2», Elixir.AshStrangler.Eval.«-put/3-fun-1-/2», Elixir.AshStrangler.Eval.«forbidden/2», Elixir.AshStrangler.Eval.«fetch!/2», Elixir.Keyword.«get/2», Elixir.Keyword.«get/3», Elixir.Enum.«map/2», Elixir.Enum.«-map/2-lists^map/1-/2», Lynx.Term.mapLookup, Lynx.Term.mapPut, Lynx.Except.tryWith_ok, Lynx.Except.tryWith_error, Erlang.maps.«find/2», Erlang.maps.«put/3», Elixir.Map.«get/2», Elixir.Map.«get/3», Erlang.erlang.«==/2», Erlang.erlang.«/=/2», arith_mul, arith_add, arith_sub, Elixir.AshStrangler.Eval.«-eval/2-fun-7-/3», Elixir.AshStrangler.Eval.«-eval/2-fun-8-/2», Elixir.AshStrangler.Eval.«-eval/2-fun-9-/2», Elixir.AshStrangler.Eval.«-eval/2-fun-4-/3», Elixir.AshStrangler.Eval.«compare/3», Elixir.AshStrangler.Eval.«normalize/1», Elixir.AshStrangler.Eval.«order/2», Elixir.Enum.«find_value/3», Elixir.Enum.«find_value_list/3», Lynx.Term.list, arith_mul, arith_add, arith_sub, arith_nl, Lynx.Term.list, scT, refT, notT, callT, optsT, optsP, h2, h2.symm])

theorem dec_put_nil (d : Nat) (l1 l2 m1 m2 : Int)  (opts : Term) (ho : opts = optsT ∨ ∃ P, opts = optsP P) :
    Elixir.AshStrangler.Eval.«put/3» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 12)) (decL l1 l2 m1 m2) (Term.map [(Term.atom "a", Term.atom "nil")]) opts = .ok (Term.tuple #[Term.atom "ok", Term.list [Term.tuple #[Term.atom "c", Term.atom "nil"]]]) := by
  rcases ho with rfl | ⟨P, rfl⟩ <;> simp (config := {maxSteps := 600000}) [decL, decEntry, Elixir.AshStrangler.Lens.«decode_lens/2», Elixir.AshStrangler.Lens.«classify/1», Elixir.AshStrangler.Lens.«call/3», Elixir.AshStrangler.Lens.«column_ref/1», Elixir.AshStrangler.Lens.«attr_ref/1», Lynx.Term.getMapKeys,
    Elixir.AshStrangler.Eval.«forward/3», Elixir.AshStrangler.Eval.«put/3», Elixir.Enum.«find_value/2», Elixir.Enum.«find_value/3», Elixir.Keyword.«get_lazy/3», Elixir.Enum.«find_value_list/3», Elixir.AshStrangler.Eval.«context/2», Erlang.erlang.«is_function/2», Erlang.erlang.«is_atom/1», Erlang.erlang.«is_list/1», Erlang.erlang.«=:=/2», Erlang.lists.«keyfind/3», Lynx.Except.andAlso, Lynx.Except.orElse,
    eval_succ, Elixir.AshStrangler.Eval.«eval/2», Lynx.Dispatcher.step, Elixir.AshStrangler.Eval.«not3/1», Erlang.erlang.«not/1»,
    Elixir.AshStrangler.Eval.«-forward/3-fun-0-/2», Elixir.AshStrangler.Eval.«-forward/3-fun-1-/2», Elixir.AshStrangler.Eval.«-put/3-fun-0-/2», Elixir.AshStrangler.Eval.«-put/3-fun-1-/2», Elixir.AshStrangler.Eval.«forbidden/2», Elixir.AshStrangler.Eval.«fetch!/2», Elixir.Keyword.«get/2», Elixir.Keyword.«get/3», Elixir.Enum.«map/2», Elixir.Enum.«-map/2-lists^map/1-/2», Lynx.Term.mapLookup, Lynx.Term.mapPut, Lynx.Except.tryWith_ok, Lynx.Except.tryWith_error, Erlang.maps.«find/2», Erlang.maps.«put/3», Elixir.Map.«get/2», Elixir.Map.«get/3», Erlang.erlang.«==/2», Erlang.erlang.«/=/2», arith_mul, arith_add, arith_sub, Elixir.AshStrangler.Eval.«-eval/2-fun-7-/3», Elixir.AshStrangler.Eval.«-eval/2-fun-8-/2», Elixir.AshStrangler.Eval.«-eval/2-fun-9-/2», Elixir.AshStrangler.Eval.«-eval/2-fun-4-/3», Elixir.AshStrangler.Eval.«compare/3», Elixir.AshStrangler.Eval.«normalize/1», Elixir.AshStrangler.Eval.«order/2», Elixir.Enum.«find_value/3», Elixir.Enum.«find_value_list/3», Lynx.Term.list, arith_mul, arith_add, arith_sub, arith_nl, Lynx.Term.list, scT, refT, notT, callT, optsT, optsP]

theorem dec_classify (l1 l2 m1 m2 : Int) : Elixir.AshStrangler.Lens.«classify/1» (decL l1 l2 m1 m2) = .ok (Term.tuple #[Term.atom "transformation", Term.list [Term.tuple #[Term.atom "invertible", Term.atom "yes"]]]) := by
  simp [Elixir.AshStrangler.Lens.«classify/1», decL, Lynx.Term.getMapKeys, Lynx.Term.list]

theorem dec_put_m10 (d : Nat) (l1 l2 m1 m2 : Int) :
    Elixir.AshStrangler.Eval.«put/3» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 12)) (decL l1 l2 m1 m2) (Term.map [(Term.atom "a", Term.integer m1)]) (Term.list [Term.tuple #[Term.atom "now", Term.integer 0]]) = .ok (Term.tuple #[Term.atom "ok", Term.list [Term.tuple #[Term.atom "c", Term.integer l1]]]) :=
  dec_put_m1 d l1 l2 m1 m2 _ (Or.inl rfl)

theorem dec_put_m1P (d : Nat) (l1 l2 m1 m2 : Int) (P : Term) :
    Elixir.AshStrangler.Eval.«put/3» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 12)) (decL l1 l2 m1 m2) (Term.map [(Term.atom "a", Term.integer m1)]) (Term.list [Term.tuple #[Term.atom "now", Term.integer 0], Term.tuple #[Term.atom "prior", P]]) = .ok (Term.tuple #[Term.atom "ok", Term.list [Term.tuple #[Term.atom "c", Term.integer l1]]]) :=
  dec_put_m1 d l1 l2 m1 m2 _ (Or.inr ⟨P, rfl⟩)

theorem dec_put_m20 (d : Nat) (l1 l2 m1 m2 : Int) (h2 : m1 ≠ m2) :
    Elixir.AshStrangler.Eval.«put/3» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 12)) (decL l1 l2 m1 m2) (Term.map [(Term.atom "a", Term.integer m2)]) (Term.list [Term.tuple #[Term.atom "now", Term.integer 0]]) = .ok (Term.tuple #[Term.atom "ok", Term.list [Term.tuple #[Term.atom "c", Term.integer l2]]]) :=
  dec_put_m2 d l1 l2 m1 m2 h2 _ (Or.inl rfl)

theorem dec_put_m2P (d : Nat) (l1 l2 m1 m2 : Int) (h2 : m1 ≠ m2) (P : Term) :
    Elixir.AshStrangler.Eval.«put/3» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 12)) (decL l1 l2 m1 m2) (Term.map [(Term.atom "a", Term.integer m2)]) (Term.list [Term.tuple #[Term.atom "now", Term.integer 0], Term.tuple #[Term.atom "prior", P]]) = .ok (Term.tuple #[Term.atom "ok", Term.list [Term.tuple #[Term.atom "c", Term.integer l2]]]) :=
  dec_put_m2 d l1 l2 m1 m2 h2 _ (Or.inr ⟨P, rfl⟩)

theorem dec_put_nil0 (d : Nat) (l1 l2 m1 m2 : Int) :
    Elixir.AshStrangler.Eval.«put/3» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 12)) (decL l1 l2 m1 m2) (Term.map [(Term.atom "a", Term.atom "nil")]) (Term.list [Term.tuple #[Term.atom "now", Term.integer 0]]) = .ok (Term.tuple #[Term.atom "ok", Term.list [Term.tuple #[Term.atom "c", Term.atom "nil"]]]) :=
  dec_put_nil d l1 l2 m1 m2 _ (Or.inl rfl)

theorem dec_put_nilP (d : Nat) (l1 l2 m1 m2 : Int) (P : Term) :
    Elixir.AshStrangler.Eval.«put/3» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 12)) (decL l1 l2 m1 m2) (Term.map [(Term.atom "a", Term.atom "nil")]) (Term.list [Term.tuple #[Term.atom "now", Term.integer 0], Term.tuple #[Term.atom "prior", P]]) = .ok (Term.tuple #[Term.atom "ok", Term.list [Term.tuple #[Term.atom "c", Term.atom "nil"]]]) :=
  dec_put_nil d l1 l2 m1 m2 _ (Or.inr ⟨P, rfl⟩)

theorem dec_fwd_l10 (d : Nat) (l1 l2 m1 m2 : Int) :
    Elixir.AshStrangler.Eval.«forward/3» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 12)) (decL l1 l2 m1 m2) (Term.map [(Term.atom "c", Term.integer l1)]) (Term.list [Term.tuple #[Term.atom "now", Term.integer 0]]) = .ok (Term.integer m1) :=
  dec_fwd_l1 d l1 l2 m1 m2

theorem dec_fwd_l20 (d : Nat) (l1 l2 m1 m2 : Int) (h1 : l1 ≠ l2) :
    Elixir.AshStrangler.Eval.«forward/3» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 12)) (decL l1 l2 m1 m2) (Term.map [(Term.atom "c", Term.integer l2)]) (Term.list [Term.tuple #[Term.atom "now", Term.integer 0]]) = .ok (Term.integer m2) :=
  dec_fwd_l2 d l1 l2 m1 m2 h1

theorem dec_fwd_nil0 (d : Nat) (l1 l2 m1 m2 : Int) :
    Elixir.AshStrangler.Eval.«forward/3» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 12)) (decL l1 l2 m1 m2) (Term.map [(Term.atom "c", Term.atom "nil")]) (Term.list [Term.tuple #[Term.atom "now", Term.integer 0]]) = .ok (Term.atom "nil") :=
  dec_fwd_nil d l1 l2 m1 m2

end Elixir.AshStrangler.LensRT

-- SPDX-FileCopyrightText: 2026 Luke Galea
--
-- SPDX-License-Identifier: MIT

module
public import Lynx
public import Elixir.AshStrangler.Eval
public import Elixir.AshStrangler.Lens
public import Elixir.AshStrangler.Translate.Backward
public import Erlang.program
public import LensCommon
public import LensDecode
public import LensRoundTrip
public import Scalar
@[expose] public section

set_option maxHeartbeats 8000000
set_option maxRecDepth 200000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Elixir.AshStrangler.TranslateRT

open Lynx Lynx.Term Elixir.AshStrangler.LensRT

abbrev optsN : Term := Term.cons (Term.tuple #[Term.atom "now", Term.atom "nil"]) Term.nil
theorem ren_putN (d : Nat) (v : Term) (hv : (∃ n : Int, v = Term.integer n) ∨ v = Term.atom "nil") :
    Elixir.AshStrangler.Eval.«put/3» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 12)) renL (Term.map [(Term.atom "a", v)]) optsN = .ok (Term.tuple #[Term.atom "ok", Term.list [Term.tuple #[Term.atom "c", v]]]) := by
  rcases hv with ⟨n, rfl⟩ | rfl <;> simp (config := {maxSteps := 600000}) [renL, Elixir.AshStrangler.Lens.«negate_lens/1», Elixir.AshStrangler.Lens.«rename_lens/1», Elixir.AshStrangler.Lens.«affine_lens/1», Elixir.AshStrangler.Lens.«decode_lens/2», Elixir.AshStrangler.Lens.«map_lens_struct/7», Elixir.AshStrangler.Lens.«classify/1», Elixir.AshStrangler.Lens.«not_expr/1», Elixir.AshStrangler.Lens.«call/3», Elixir.AshStrangler.Lens.«column_ref/1», Elixir.AshStrangler.Lens.«attr_ref/1», Lynx.Term.getMapKeys,
    Elixir.AshStrangler.Eval.«forward/3», Elixir.AshStrangler.Eval.«put/3», Elixir.Enum.«find_value/2», Elixir.Enum.«find_value/3», Elixir.Keyword.«get_lazy/3», Elixir.Enum.«find_value_list/3», Elixir.AshStrangler.Eval.«context/2», Erlang.erlang.«is_function/2», Erlang.erlang.«is_atom/1», Erlang.erlang.«is_list/1», Erlang.erlang.«=:=/2», Erlang.lists.«keyfind/3», Lynx.Except.andAlso, Lynx.Except.orElse,
    eval_succ, Elixir.AshStrangler.Eval.«eval/2», Lynx.Dispatcher.step, Elixir.AshStrangler.Eval.«not3/1», Erlang.erlang.«not/1»,
    Elixir.AshStrangler.Eval.«-forward/3-fun-0-/2», Elixir.AshStrangler.Eval.«-forward/3-fun-1-/2», Elixir.AshStrangler.Eval.«-put/3-fun-0-/2», Elixir.AshStrangler.Eval.«-put/3-fun-1-/2», Elixir.AshStrangler.Eval.«forbidden/2», Elixir.AshStrangler.Eval.«fetch!/2», Elixir.Keyword.«get/2», Elixir.Keyword.«get/3», Elixir.Enum.«map/2», Elixir.Enum.«-map/2-lists^map/1-/2», Lynx.Term.mapLookup, Lynx.Term.mapPut, Lynx.Except.tryWith_ok, Lynx.Except.tryWith_error, Erlang.maps.«find/2», Erlang.maps.«put/3», Elixir.Map.«get/2», Elixir.Map.«get/3», Erlang.erlang.«==/2», Erlang.erlang.«/=/2», arith_mul, arith_add, arith_sub, Elixir.AshStrangler.Eval.«-eval/2-fun-7-/3», Elixir.AshStrangler.Eval.«-eval/2-fun-8-/2», Elixir.AshStrangler.Eval.«-eval/2-fun-9-/2», Elixir.AshStrangler.Eval.«-eval/2-fun-4-/3», Elixir.AshStrangler.Eval.«compare/3», Elixir.AshStrangler.Eval.«normalize/1», Elixir.AshStrangler.Eval.«order/2», Elixir.Enum.«find_value/3», Elixir.Enum.«find_value_list/3», Lynx.Term.list, arith_mul, arith_add, arith_sub, arith_nl, Lynx.Term.list, scT, refT, notT, callT, optsN, optsP]

theorem neg_putN (d : Nat) (v : String) (hv : v = "true" ∨ v = "false" ∨ v = "nil") :
    Elixir.AshStrangler.Eval.«put/3» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 12)) negL (Term.map [(Term.atom "a", Term.atom v)]) optsN = .ok (Term.tuple #[Term.atom "ok", Term.list [Term.tuple #[Term.atom "c", Term.atom (not3S v)]]]) := by
  rcases hv with rfl | rfl | rfl <;> simp (config := {maxSteps := 600000}) [negL, not3S, Elixir.AshStrangler.Lens.«negate_lens/1», Elixir.AshStrangler.Lens.«rename_lens/1», Elixir.AshStrangler.Lens.«affine_lens/1», Elixir.AshStrangler.Lens.«decode_lens/2», Elixir.AshStrangler.Lens.«map_lens_struct/7», Elixir.AshStrangler.Lens.«classify/1», Elixir.AshStrangler.Lens.«not_expr/1», Elixir.AshStrangler.Lens.«call/3», Elixir.AshStrangler.Lens.«column_ref/1», Elixir.AshStrangler.Lens.«attr_ref/1», Lynx.Term.getMapKeys,
    Elixir.AshStrangler.Eval.«forward/3», Elixir.AshStrangler.Eval.«put/3», Elixir.Enum.«find_value/2», Elixir.Enum.«find_value/3», Elixir.Keyword.«get_lazy/3», Elixir.Enum.«find_value_list/3», Elixir.AshStrangler.Eval.«context/2», Erlang.erlang.«is_function/2», Erlang.erlang.«is_atom/1», Erlang.erlang.«is_list/1», Erlang.erlang.«=:=/2», Erlang.lists.«keyfind/3», Lynx.Except.andAlso, Lynx.Except.orElse,
    eval_succ, Elixir.AshStrangler.Eval.«eval/2», Lynx.Dispatcher.step, Elixir.AshStrangler.Eval.«not3/1», Erlang.erlang.«not/1»,
    Elixir.AshStrangler.Eval.«-forward/3-fun-0-/2», Elixir.AshStrangler.Eval.«-forward/3-fun-1-/2», Elixir.AshStrangler.Eval.«-put/3-fun-0-/2», Elixir.AshStrangler.Eval.«-put/3-fun-1-/2», Elixir.AshStrangler.Eval.«forbidden/2», Elixir.AshStrangler.Eval.«fetch!/2», Elixir.Keyword.«get/2», Elixir.Keyword.«get/3», Elixir.Enum.«map/2», Elixir.Enum.«-map/2-lists^map/1-/2», Lynx.Term.mapLookup, Lynx.Term.mapPut, Lynx.Except.tryWith_ok, Lynx.Except.tryWith_error, Erlang.maps.«find/2», Erlang.maps.«put/3», Elixir.Map.«get/2», Elixir.Map.«get/3», Erlang.erlang.«==/2», Erlang.erlang.«/=/2», arith_mul, arith_add, arith_sub, Elixir.AshStrangler.Eval.«-eval/2-fun-7-/3», Elixir.AshStrangler.Eval.«-eval/2-fun-8-/2», Elixir.AshStrangler.Eval.«-eval/2-fun-9-/2», Elixir.AshStrangler.Eval.«-eval/2-fun-4-/3», Elixir.AshStrangler.Eval.«compare/3», Elixir.AshStrangler.Eval.«normalize/1», Elixir.AshStrangler.Eval.«order/2», Elixir.Enum.«find_value/3», Elixir.Enum.«find_value_list/3», Lynx.Term.list, arith_mul, arith_add, arith_sub, arith_nl, Lynx.Term.list, scT, refT, notT, callT, optsN, optsP]

theorem dec_put_m1N (d : Nat) (l1 l2 m1 m2 : Int) :
    Elixir.AshStrangler.Eval.«put/3» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 12)) (decL l1 l2 m1 m2) (Term.map [(Term.atom "a", Term.integer m1)]) optsN = .ok (Term.tuple #[Term.atom "ok", Term.list [Term.tuple #[Term.atom "c", Term.integer l1]]]) := by
  simp (config := {maxSteps := 600000}) [decL, decEntry, Elixir.AshStrangler.Lens.«negate_lens/1», Elixir.AshStrangler.Lens.«rename_lens/1», Elixir.AshStrangler.Lens.«affine_lens/1», Elixir.AshStrangler.Lens.«decode_lens/2», Elixir.AshStrangler.Lens.«map_lens_struct/7», Elixir.AshStrangler.Lens.«classify/1», Elixir.AshStrangler.Lens.«not_expr/1», Elixir.AshStrangler.Lens.«call/3», Elixir.AshStrangler.Lens.«column_ref/1», Elixir.AshStrangler.Lens.«attr_ref/1», Lynx.Term.getMapKeys,
    Elixir.AshStrangler.Eval.«forward/3», Elixir.AshStrangler.Eval.«put/3», Elixir.Enum.«find_value/2», Elixir.Enum.«find_value/3», Elixir.Keyword.«get_lazy/3», Elixir.Enum.«find_value_list/3», Elixir.AshStrangler.Eval.«context/2», Erlang.erlang.«is_function/2», Erlang.erlang.«is_atom/1», Erlang.erlang.«is_list/1», Erlang.erlang.«=:=/2», Erlang.lists.«keyfind/3», Lynx.Except.andAlso, Lynx.Except.orElse,
    eval_succ, Elixir.AshStrangler.Eval.«eval/2», Lynx.Dispatcher.step, Elixir.AshStrangler.Eval.«not3/1», Erlang.erlang.«not/1»,
    Elixir.AshStrangler.Eval.«-forward/3-fun-0-/2», Elixir.AshStrangler.Eval.«-forward/3-fun-1-/2», Elixir.AshStrangler.Eval.«-put/3-fun-0-/2», Elixir.AshStrangler.Eval.«-put/3-fun-1-/2», Elixir.AshStrangler.Eval.«forbidden/2», Elixir.AshStrangler.Eval.«fetch!/2», Elixir.Keyword.«get/2», Elixir.Keyword.«get/3», Elixir.Enum.«map/2», Elixir.Enum.«-map/2-lists^map/1-/2», Lynx.Term.mapLookup, Lynx.Term.mapPut, Lynx.Except.tryWith_ok, Lynx.Except.tryWith_error, Erlang.maps.«find/2», Erlang.maps.«put/3», Elixir.Map.«get/2», Elixir.Map.«get/3», Erlang.erlang.«==/2», Erlang.erlang.«/=/2», arith_mul, arith_add, arith_sub, Elixir.AshStrangler.Eval.«-eval/2-fun-7-/3», Elixir.AshStrangler.Eval.«-eval/2-fun-8-/2», Elixir.AshStrangler.Eval.«-eval/2-fun-9-/2», Elixir.AshStrangler.Eval.«-eval/2-fun-4-/3», Elixir.AshStrangler.Eval.«compare/3», Elixir.AshStrangler.Eval.«normalize/1», Elixir.AshStrangler.Eval.«order/2», Elixir.Enum.«find_value/3», Elixir.Enum.«find_value_list/3», Lynx.Term.list, arith_mul, arith_add, arith_sub, arith_nl, Lynx.Term.list, scT, refT, notT, callT, optsN, optsP]

theorem dec_put_m2N (d : Nat) (l1 l2 m1 m2 : Int) (h2 : m1 ≠ m2) :
    Elixir.AshStrangler.Eval.«put/3» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 12)) (decL l1 l2 m1 m2) (Term.map [(Term.atom "a", Term.integer m2)]) optsN = .ok (Term.tuple #[Term.atom "ok", Term.list [Term.tuple #[Term.atom "c", Term.integer l2]]]) := by
  (rcases Int.lt_or_gt_of_ne h2 with hlt | hlt <;> have a1 := Int.ne_of_lt hlt <;> have a2 := (Int.ne_of_lt hlt).symm <;> have a3 := Int.lt_asymm hlt <;> simp (config := {maxSteps := 600000}) [hlt, a1, a2, a3, decL, decEntry, Elixir.AshStrangler.Lens.«negate_lens/1», Elixir.AshStrangler.Lens.«rename_lens/1», Elixir.AshStrangler.Lens.«affine_lens/1», Elixir.AshStrangler.Lens.«decode_lens/2», Elixir.AshStrangler.Lens.«map_lens_struct/7», Elixir.AshStrangler.Lens.«classify/1», Elixir.AshStrangler.Lens.«not_expr/1», Elixir.AshStrangler.Lens.«call/3», Elixir.AshStrangler.Lens.«column_ref/1», Elixir.AshStrangler.Lens.«attr_ref/1», Lynx.Term.getMapKeys,
    Elixir.AshStrangler.Eval.«forward/3», Elixir.AshStrangler.Eval.«put/3», Elixir.Enum.«find_value/2», Elixir.Enum.«find_value/3», Elixir.Keyword.«get_lazy/3», Elixir.Enum.«find_value_list/3», Elixir.AshStrangler.Eval.«context/2», Erlang.erlang.«is_function/2», Erlang.erlang.«is_atom/1», Erlang.erlang.«is_list/1», Erlang.erlang.«=:=/2», Erlang.lists.«keyfind/3», Lynx.Except.andAlso, Lynx.Except.orElse,
    eval_succ, Elixir.AshStrangler.Eval.«eval/2», Lynx.Dispatcher.step, Elixir.AshStrangler.Eval.«not3/1», Erlang.erlang.«not/1»,
    Elixir.AshStrangler.Eval.«-forward/3-fun-0-/2», Elixir.AshStrangler.Eval.«-forward/3-fun-1-/2», Elixir.AshStrangler.Eval.«-put/3-fun-0-/2», Elixir.AshStrangler.Eval.«-put/3-fun-1-/2», Elixir.AshStrangler.Eval.«forbidden/2», Elixir.AshStrangler.Eval.«fetch!/2», Elixir.Keyword.«get/2», Elixir.Keyword.«get/3», Elixir.Enum.«map/2», Elixir.Enum.«-map/2-lists^map/1-/2», Lynx.Term.mapLookup, Lynx.Term.mapPut, Lynx.Except.tryWith_ok, Lynx.Except.tryWith_error, Erlang.maps.«find/2», Erlang.maps.«put/3», Elixir.Map.«get/2», Elixir.Map.«get/3», Erlang.erlang.«==/2», Erlang.erlang.«/=/2», arith_mul, arith_add, arith_sub, Elixir.AshStrangler.Eval.«-eval/2-fun-7-/3», Elixir.AshStrangler.Eval.«-eval/2-fun-8-/2», Elixir.AshStrangler.Eval.«-eval/2-fun-9-/2», Elixir.AshStrangler.Eval.«-eval/2-fun-4-/3», Elixir.AshStrangler.Eval.«compare/3», Elixir.AshStrangler.Eval.«normalize/1», Elixir.AshStrangler.Eval.«order/2», Elixir.Enum.«find_value/3», Elixir.Enum.«find_value_list/3», Lynx.Term.list, arith_mul, arith_add, arith_sub, arith_nl, Lynx.Term.list, scT, refT, notT, callT, optsN, optsP, h2, h2.symm])

theorem ren_keys : Lynx.Term.getMapKeys [Term.atom "__struct__", Term.atom "combinator", Term.atom "writes"] renL
    = [Term.atom "Elixir.AshStrangler.Lens", Term.atom "rename", Term.cons (Term.tuple #[Term.atom "c", refT "a"]) Term.nil] := by
  simp [renL, Lynx.Term.getMapKeys]

theorem ren_attr : Lynx.Term.getMapKeys [Term.atom "attribute"] renL = [Term.atom "a"] := by
  simp [renL, Lynx.Term.getMapKeys]

theorem eqeq_int_self (m : Int) : Erlang.erlang.«==/2» (Term.integer m) (Term.integer m) = .ok (Term.atom "true") := by
  simp [Erlang.erlang.«==/2»]

theorem sc_args (n : String) (p q : Term × Term) : Lynx.Term.getMapKeys [Term.atom "args"] (scT n p q)
    = [Term.cons (refT n) (Term.cons (Term.cons (Term.tuple #[p.1, p.2]) (Term.cons (Term.tuple #[q.1, q.2]) Term.nil)) (Term.cons (Term.atom "none") Term.nil))] := by
  simp [scT, Lynx.Term.getMapKeys]

theorem neg_keys : Lynx.Term.getMapKeys [Term.atom "__struct__", Term.atom "combinator", Term.atom "writes"] negL
    = [Term.atom "Elixir.AshStrangler.Lens", Term.atom "negate", Term.cons (Term.tuple #[Term.atom "c", notT (refT "a")]) Term.nil] := by
  simp [negL, Lynx.Term.getMapKeys]

theorem neg_attr : Lynx.Term.getMapKeys [Term.atom "attribute"] negL = [Term.atom "a"] := by
  simp [negL, Lynx.Term.getMapKeys]

theorem plan_neg1 (d : Nat) (op : String) (hop : op = "==" ∨ op = "!=") (v : String) (hv : v = "true" ∨ v = "false") :
    Elixir.AshStrangler.Translate.Backward.«plan/3» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 14)) negL (Term.atom op) (Term.atom v)
      = .ok (Term.tuple #[Term.atom "ok", Term.atom "c", Term.atom (not3S v)]) := by
  rcases hv with rfl | rfl <;> rcases hop with rfl | rfl <;> rfl

theorem plan_neg2 (d : Nat) (a b : String) (ha : a = "true" ∨ a = "false") (hb : b = "true" ∨ b = "false") :
    Elixir.AshStrangler.Translate.Backward.«plan/3» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 14)) negL (Term.atom "in") (Term.list [Term.atom a, Term.atom b])
      = .ok (Term.tuple #[Term.atom "ok", Term.atom "c", Term.list [Term.atom (not3S a), Term.atom (not3S b)]]) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rfl

theorem dec_put_oN (d : Nat) (l1 l2 m1 m2 : Int) (v : Int) (h1 : v ≠ m1) (h2 : v ≠ m2) :
    Elixir.AshStrangler.Eval.«put/3» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 12)) (decL l1 l2 m1 m2) (Term.map [(Term.atom "a", Term.integer v)]) optsN = .ok (Term.tuple #[Term.atom "ok", Term.list [Term.tuple #[Term.atom "c", Term.atom "nil"]]]) := by
  (rcases Int.lt_or_gt_of_ne h1 with hlt | hlt <;> rcases Int.lt_or_gt_of_ne h2 with hlt2 | hlt2 <;> have a1 := Int.ne_of_lt hlt <;> have a2 := (Int.ne_of_lt hlt).symm <;> have a3 := Int.lt_asymm hlt <;> have b1 := Int.ne_of_lt hlt2 <;> have b2 := (Int.ne_of_lt hlt2).symm <;> have b3 := Int.lt_asymm hlt2 <;> simp (config := {maxSteps := 600000}) [hlt, hlt2, a1, a2, a3, b1, b2, b3, decL, decEntry, Elixir.AshStrangler.Lens.«negate_lens/1», Elixir.AshStrangler.Lens.«rename_lens/1», Elixir.AshStrangler.Lens.«affine_lens/1», Elixir.AshStrangler.Lens.«decode_lens/2», Elixir.AshStrangler.Lens.«map_lens_struct/7», Elixir.AshStrangler.Lens.«classify/1», Elixir.AshStrangler.Lens.«not_expr/1», Elixir.AshStrangler.Lens.«call/3», Elixir.AshStrangler.Lens.«column_ref/1», Elixir.AshStrangler.Lens.«attr_ref/1», Lynx.Term.getMapKeys,
    Elixir.AshStrangler.Eval.«forward/3», Elixir.AshStrangler.Eval.«put/3», Elixir.Enum.«find_value/2», Elixir.Enum.«find_value/3», Elixir.Keyword.«get_lazy/3», Elixir.Enum.«find_value_list/3», Elixir.AshStrangler.Eval.«context/2», Erlang.erlang.«is_function/2», Erlang.erlang.«is_atom/1», Erlang.erlang.«is_list/1», Erlang.erlang.«=:=/2», Erlang.lists.«keyfind/3», Lynx.Except.andAlso, Lynx.Except.orElse,
    eval_succ, Elixir.AshStrangler.Eval.«eval/2», Lynx.Dispatcher.step, Elixir.AshStrangler.Eval.«not3/1», Erlang.erlang.«not/1»,
    Elixir.AshStrangler.Eval.«-forward/3-fun-0-/2», Elixir.AshStrangler.Eval.«-forward/3-fun-1-/2», Elixir.AshStrangler.Eval.«-put/3-fun-0-/2», Elixir.AshStrangler.Eval.«-put/3-fun-1-/2», Elixir.AshStrangler.Eval.«forbidden/2», Elixir.AshStrangler.Eval.«fetch!/2», Elixir.Keyword.«get/2», Elixir.Keyword.«get/3», Elixir.Enum.«map/2», Elixir.Enum.«-map/2-lists^map/1-/2», Lynx.Term.mapLookup, Lynx.Term.mapPut, Lynx.Except.tryWith_ok, Lynx.Except.tryWith_error, Erlang.maps.«find/2», Erlang.maps.«put/3», Elixir.Map.«get/2», Elixir.Map.«get/3», Erlang.erlang.«==/2», Erlang.erlang.«/=/2», arith_mul, arith_add, arith_sub, Elixir.AshStrangler.Eval.«-eval/2-fun-7-/3», Elixir.AshStrangler.Eval.«-eval/2-fun-8-/2», Elixir.AshStrangler.Eval.«-eval/2-fun-9-/2», Elixir.AshStrangler.Eval.«-eval/2-fun-4-/3», Elixir.AshStrangler.Eval.«compare/3», Elixir.AshStrangler.Eval.«normalize/1», Elixir.AshStrangler.Eval.«order/2», Elixir.Enum.«find_value/3», Elixir.Enum.«find_value_list/3», Lynx.Term.list, arith_mul, arith_add, arith_sub, arith_nl, Lynx.Term.list, scT, refT, notT, callT, optsN, optsP, h2, h2.symm])



theorem dec_keys (l1 l2 m1 m2 : Int) : Lynx.Term.getMapKeys [Term.atom "__struct__", Term.atom "combinator", Term.atom "writes"] (decL l1 l2 m1 m2)
    = [Term.atom "Elixir.AshStrangler.Lens", Term.atom "decode", Term.cons (Term.tuple #[Term.atom "c", scT "a" (integer m1, integer l1) (integer m2, integer l2)]) Term.nil] := by
  simp [decL, Lynx.Term.getMapKeys]

theorem dec_attr (l1 l2 m1 m2 : Int) : Lynx.Term.getMapKeys [Term.atom "attribute"] (decL l1 l2 m1 m2) = [Term.atom "a"] := by
  simp [decL, Lynx.Term.getMapKeys]

theorem plan_dec_m1 (d : Nat) (l1 l2 m1 m2 : Int) (h : m1 ≠ m2) :
    Elixir.AshStrangler.Translate.Backward.«plan/3» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 14)) (decL l1 l2 m1 m2) (Term.atom "==") (Term.integer m1)
      = .ok (Term.tuple #[Term.atom "ok", Term.atom "c", Term.integer l1]) := by
  simp (config := {maxSteps := 600000}) [h, h.symm, dec_attr, dec_keys, dec_put_m1N, Elixir.AshStrangler.Translate.Backward.«plan/3», Elixir.AshStrangler.Translate.Backward.«rewritable?/3», Elixir.AshStrangler.Translate.Backward.«distinct_modern?/1», Elixir.AshStrangler.Translate.Backward.«modern_in?/2», Lynx.Except.guard, Erlang.erlang.«==/2», sc_args, eqeq_int_self, Elixir.AshStrangler.Translate.Backward.«encode_all/3», Lynx.Term.isMember, Elixir.Enum.«reduce_while/3», Elixir.Enumerable.«reduce/3», Elixir.Enumerable.«impl_for!/1», Elixir.Enumerable.«impl_for/1», Elixir.Enumerable.List.«reduce/3», Elixir.Enum.«reverse/1», Erlang.program.«Elixir.AshStrangler.Translate.Backward:-encode_all/3-fun-0-/2».pure, Elixir.AshStrangler.Translate.Backward.«-encode_all/3-fun-0-/4», Lynx.Term.list, Erlang.erlang.«=:=/2», Erlang.erlang.«/=/2», Erlang.erlang.«element/2», Lynx.Term.mapPutAll, Lynx.Term.mapPut, Lynx.Term.mapLookup, Erlang.erlang.«and/2», Erlang.erlang.«is_list/1», Lynx.Except.tryWith_ok, Lynx.Except.tryWith_error]

theorem plan_dec_m2 (d : Nat) (l1 l2 m1 m2 : Int) (h : m1 ≠ m2) :
    Elixir.AshStrangler.Translate.Backward.«plan/3» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 14)) (decL l1 l2 m1 m2) (Term.atom "==") (Term.integer m2)
      = .ok (Term.tuple #[Term.atom "ok", Term.atom "c", Term.integer l2]) := by
  simp (config := {maxSteps := 600000}) [h, h.symm, dec_attr, dec_keys, dec_put_m2N, h, Elixir.AshStrangler.Translate.Backward.«plan/3», Elixir.AshStrangler.Translate.Backward.«rewritable?/3», Elixir.AshStrangler.Translate.Backward.«distinct_modern?/1», Elixir.AshStrangler.Translate.Backward.«modern_in?/2», Lynx.Except.guard, Erlang.erlang.«==/2», sc_args, eqeq_int_self, Elixir.AshStrangler.Translate.Backward.«encode_all/3», Lynx.Term.isMember, Elixir.Enum.«reduce_while/3», Elixir.Enumerable.«reduce/3», Elixir.Enumerable.«impl_for!/1», Elixir.Enumerable.«impl_for/1», Elixir.Enumerable.List.«reduce/3», Elixir.Enum.«reverse/1», Erlang.program.«Elixir.AshStrangler.Translate.Backward:-encode_all/3-fun-0-/2».pure, Elixir.AshStrangler.Translate.Backward.«-encode_all/3-fun-0-/4», Lynx.Term.list, Erlang.erlang.«=:=/2», Erlang.erlang.«/=/2», Erlang.erlang.«element/2», Lynx.Term.mapPutAll, Lynx.Term.mapPut, Lynx.Term.mapLookup, Erlang.erlang.«and/2», Erlang.erlang.«is_list/1», Lynx.Except.tryWith_ok, Lynx.Except.tryWith_error]

theorem plan_dec_o (d : Nat) (l1 l2 m1 m2 v : Int) (h1 : v ≠ m1) (h2 : v ≠ m2) (hm : m1 ≠ m2) :
    Elixir.AshStrangler.Translate.Backward.«plan/3» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 14)) (decL l1 l2 m1 m2) (Term.atom "==") (Term.integer v) = .ok (Term.atom "error") := by
  simp (config := {maxSteps := 600000}) [hm, hm.symm, dec_attr, dec_keys, dec_put_oN, h1, h2, Elixir.AshStrangler.Translate.Backward.«plan/3», Elixir.AshStrangler.Translate.Backward.«rewritable?/3», Elixir.AshStrangler.Translate.Backward.«distinct_modern?/1», Elixir.AshStrangler.Translate.Backward.«modern_in?/2», Lynx.Except.guard, Erlang.erlang.«==/2», sc_args, eqeq_int_self, Elixir.AshStrangler.Translate.Backward.«encode_all/3», Lynx.Term.isMember, Elixir.Enum.«reduce_while/3», Elixir.Enumerable.«reduce/3», Elixir.Enumerable.«impl_for!/1», Elixir.Enumerable.«impl_for/1», Elixir.Enumerable.List.«reduce/3», Elixir.Enum.«reverse/1», Erlang.program.«Elixir.AshStrangler.Translate.Backward:-encode_all/3-fun-0-/2».pure, Elixir.AshStrangler.Translate.Backward.«-encode_all/3-fun-0-/4», Lynx.Term.list, Erlang.erlang.«=:=/2», Erlang.erlang.«/=/2», Erlang.erlang.«element/2», Lynx.Term.mapPutAll, Lynx.Term.mapPut, Lynx.Term.mapLookup, Erlang.erlang.«and/2», Erlang.erlang.«is_list/1», Lynx.Except.tryWith_ok, Lynx.Except.tryWith_error]

theorem plan_dec_o_l (d : Nat) (l1 l2 m1 m2 v : Int) (h1 : v ≠ m1) (h2 : v ≠ m2) (hm : m1 ≠ m2) :
    Elixir.AshStrangler.Translate.Backward.«plan/3» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 14)) (decL l1 l2 m1 m2) (Term.atom "in") (Term.list [Term.integer m1, Term.integer v]) = .ok (Term.atom "error") := by
  simp (config := {maxSteps := 600000}) [hm, hm.symm, dec_attr, dec_keys, dec_put_m1N, dec_put_oN, h1, h2, Elixir.AshStrangler.Translate.Backward.«plan/3», Elixir.AshStrangler.Translate.Backward.«rewritable?/3», Elixir.AshStrangler.Translate.Backward.«distinct_modern?/1», Elixir.AshStrangler.Translate.Backward.«modern_in?/2», Lynx.Except.guard, Erlang.erlang.«==/2», sc_args, eqeq_int_self, Elixir.AshStrangler.Translate.Backward.«encode_all/3», Lynx.Term.isMember, Elixir.Enum.«reduce_while/3», Elixir.Enumerable.«reduce/3», Elixir.Enumerable.«impl_for!/1», Elixir.Enumerable.«impl_for/1», Elixir.Enumerable.List.«reduce/3», Elixir.Enum.«reverse/1», Erlang.program.«Elixir.AshStrangler.Translate.Backward:-encode_all/3-fun-0-/2».pure, Elixir.AshStrangler.Translate.Backward.«-encode_all/3-fun-0-/4», Lynx.Term.list, Erlang.erlang.«=:=/2», Erlang.erlang.«/=/2», Erlang.erlang.«element/2», Lynx.Term.mapPutAll, Lynx.Term.mapPut, Lynx.Term.mapLookup, Erlang.erlang.«and/2», Erlang.erlang.«is_list/1», Lynx.Except.tryWith_ok, Lynx.Except.tryWith_error]

theorem plan_dec_o_r (d : Nat) (l1 l2 m1 m2 v : Int) (h1 : v ≠ m1) (h2 : v ≠ m2) (hm : m1 ≠ m2) :
    Elixir.AshStrangler.Translate.Backward.«plan/3» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 14)) (decL l1 l2 m1 m2) (Term.atom "in") (Term.list [Term.integer v, Term.integer m2]) = .ok (Term.atom "error") := by
  simp (config := {maxSteps := 600000}) [hm, hm.symm, dec_attr, dec_keys, dec_put_oN, h1, h2, Elixir.AshStrangler.Translate.Backward.«plan/3», Elixir.AshStrangler.Translate.Backward.«rewritable?/3», Elixir.AshStrangler.Translate.Backward.«distinct_modern?/1», Elixir.AshStrangler.Translate.Backward.«modern_in?/2», Lynx.Except.guard, Erlang.erlang.«==/2», sc_args, eqeq_int_self, Elixir.AshStrangler.Translate.Backward.«encode_all/3», Lynx.Term.isMember, Elixir.Enum.«reduce_while/3», Elixir.Enumerable.«reduce/3», Elixir.Enumerable.«impl_for!/1», Elixir.Enumerable.«impl_for/1», Elixir.Enumerable.List.«reduce/3», Elixir.Enum.«reverse/1», Erlang.program.«Elixir.AshStrangler.Translate.Backward:-encode_all/3-fun-0-/2».pure, Elixir.AshStrangler.Translate.Backward.«-encode_all/3-fun-0-/4», Lynx.Term.list, Erlang.erlang.«=:=/2», Erlang.erlang.«/=/2», Erlang.erlang.«element/2», Lynx.Term.mapPutAll, Lynx.Term.mapPut, Lynx.Term.mapLookup, Erlang.erlang.«and/2», Erlang.erlang.«is_list/1», Lynx.Except.tryWith_ok, Lynx.Except.tryWith_error]

theorem plan_dec_list (d : Nat) (l1 l2 m1 m2 a b : Int) (h : m1 ≠ m2) (ha : a = m1 ∨ a = m2) (hb : b = m1 ∨ b = m2) :
    Elixir.AshStrangler.Translate.Backward.«plan/3» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 14)) (decL l1 l2 m1 m2) (Term.atom "in") (Term.list [Term.integer a, Term.integer b])
      = .ok (Term.tuple #[Term.atom "ok", Term.atom "c", Term.list [Term.integer (if a = m1 then l1 else l2), Term.integer (if b = m1 then l1 else l2)]]) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    simp (config := {maxSteps := 600000}) [h, h.symm, dec_attr, dec_keys, dec_put_m1N, dec_put_m2N, Elixir.AshStrangler.Translate.Backward.«plan/3», Elixir.AshStrangler.Translate.Backward.«rewritable?/3», Elixir.AshStrangler.Translate.Backward.«distinct_modern?/1», Elixir.AshStrangler.Translate.Backward.«modern_in?/2», Lynx.Except.guard, Erlang.erlang.«==/2», sc_args, eqeq_int_self, Elixir.AshStrangler.Translate.Backward.«encode_all/3», Lynx.Term.isMember, Elixir.Enum.«reduce_while/3», Elixir.Enumerable.«reduce/3», Elixir.Enumerable.«impl_for!/1», Elixir.Enumerable.«impl_for/1», Elixir.Enumerable.List.«reduce/3», Elixir.Enum.«reverse/1», Erlang.program.«Elixir.AshStrangler.Translate.Backward:-encode_all/3-fun-0-/2».pure, Elixir.AshStrangler.Translate.Backward.«-encode_all/3-fun-0-/4», Lynx.Term.list, Erlang.erlang.«=:=/2», Erlang.erlang.«/=/2», Erlang.erlang.«element/2», Lynx.Term.mapPutAll, Lynx.Term.mapPut, Lynx.Term.mapLookup, Erlang.erlang.«and/2», Erlang.erlang.«is_list/1», Lynx.Except.tryWith_ok, Lynx.Except.tryWith_error]

theorem plan_dec_ne (d : Nat) (l1 l2 m1 m2 : Int) (v : Term) :
    Elixir.AshStrangler.Translate.Backward.«plan/3» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 14)) (decL l1 l2 m1 m2) (Term.atom "!=") v = .ok (Term.atom "error") := by
  rfl

theorem plan_dec_many (d : Nat) (l1 l2 m : Int) (op : String) (hop : op = "==" ∨ op = "in") (v : Term) :
    Elixir.AshStrangler.Translate.Backward.«plan/3» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 14)) (decL l1 l2 m m) (Term.atom op) v = .ok (Term.atom "error") := by
  rcases hop with rfl | rfl <;>
  simp [dec_attr, dec_keys, sc_args, eqeq_int_self, Elixir.AshStrangler.Translate.Backward.«plan/3», Elixir.AshStrangler.Translate.Backward.«rewritable?/3», Elixir.AshStrangler.Translate.Backward.«distinct_modern?/1», Elixir.AshStrangler.Translate.Backward.«modern_in?/2», Lynx.Term.isMember, Lynx.Except.guard, Lynx.Except.andAlso, Erlang.erlang.«=:=/2»]

theorem plan_nil (d : Nat) :
    Elixir.AshStrangler.Translate.Backward.«plan/3» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 14)) renL (Term.atom "==") (Term.atom "nil") = .ok (Term.atom "error") ∧
    Elixir.AshStrangler.Translate.Backward.«plan/3» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 14)) negL (Term.atom "==") (Term.atom "nil") = .ok (Term.atom "error") ∧
    (∀ l1 l2 m1 m2 : Int, m1 ≠ m2 → Elixir.AshStrangler.Translate.Backward.«plan/3» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 14)) (decL l1 l2 m1 m2) (Term.atom "==") (Term.atom "nil") = .ok (Term.atom "error")) := by
  refine ⟨?_, ?_, ?_⟩
  · simp (config := {maxSteps := 600000}) [ren_attr, ren_keys, Elixir.AshStrangler.Translate.Backward.«plan/3», Elixir.AshStrangler.Translate.Backward.«rewritable?/3», Elixir.AshStrangler.Translate.Backward.«distinct_modern?/1», Elixir.AshStrangler.Translate.Backward.«modern_in?/2», Lynx.Except.guard, Erlang.erlang.«==/2», sc_args, eqeq_int_self, Elixir.AshStrangler.Translate.Backward.«encode_all/3», Lynx.Term.isMember, Elixir.Enum.«reduce_while/3», Elixir.Enumerable.«reduce/3», Elixir.Enumerable.«impl_for!/1», Elixir.Enumerable.«impl_for/1», Elixir.Enumerable.List.«reduce/3», Elixir.Enum.«reverse/1», Erlang.program.«Elixir.AshStrangler.Translate.Backward:-encode_all/3-fun-0-/2».pure, Elixir.AshStrangler.Translate.Backward.«-encode_all/3-fun-0-/4», Lynx.Term.list, Erlang.erlang.«=:=/2», Erlang.erlang.«/=/2», Erlang.erlang.«element/2», Lynx.Term.mapPutAll, Lynx.Term.mapPut, Lynx.Term.mapLookup, Erlang.erlang.«and/2», Erlang.erlang.«is_list/1», Lynx.Except.tryWith_ok, Lynx.Except.tryWith_error]
  · simp (config := {maxSteps := 600000}) [neg_attr, neg_keys, Elixir.AshStrangler.Translate.Backward.«plan/3», Elixir.AshStrangler.Translate.Backward.«rewritable?/3», Elixir.AshStrangler.Translate.Backward.«distinct_modern?/1», Elixir.AshStrangler.Translate.Backward.«modern_in?/2», Lynx.Except.guard, Erlang.erlang.«==/2», sc_args, eqeq_int_self, Elixir.AshStrangler.Translate.Backward.«encode_all/3», Lynx.Term.isMember, Elixir.Enum.«reduce_while/3», Elixir.Enumerable.«reduce/3», Elixir.Enumerable.«impl_for!/1», Elixir.Enumerable.«impl_for/1», Elixir.Enumerable.List.«reduce/3», Elixir.Enum.«reverse/1», Erlang.program.«Elixir.AshStrangler.Translate.Backward:-encode_all/3-fun-0-/2».pure, Elixir.AshStrangler.Translate.Backward.«-encode_all/3-fun-0-/4», Lynx.Term.list, Erlang.erlang.«=:=/2», Erlang.erlang.«/=/2», Erlang.erlang.«element/2», Lynx.Term.mapPutAll, Lynx.Term.mapPut, Lynx.Term.mapLookup, Erlang.erlang.«and/2», Erlang.erlang.«is_list/1», Lynx.Except.tryWith_ok, Lynx.Except.tryWith_error]
  · intro l1 l2 m1 m2 hm; simp (config := {maxSteps := 600000}) [hm, hm.symm, dec_attr, dec_keys, Elixir.AshStrangler.Translate.Backward.«plan/3», Elixir.AshStrangler.Translate.Backward.«rewritable?/3», Elixir.AshStrangler.Translate.Backward.«distinct_modern?/1», Elixir.AshStrangler.Translate.Backward.«modern_in?/2», Lynx.Except.guard, Erlang.erlang.«==/2», sc_args, eqeq_int_self, Elixir.AshStrangler.Translate.Backward.«encode_all/3», Lynx.Term.isMember, Elixir.Enum.«reduce_while/3», Elixir.Enumerable.«reduce/3», Elixir.Enumerable.«impl_for!/1», Elixir.Enumerable.«impl_for/1», Elixir.Enumerable.List.«reduce/3», Elixir.Enum.«reverse/1», Erlang.program.«Elixir.AshStrangler.Translate.Backward:-encode_all/3-fun-0-/2».pure, Elixir.AshStrangler.Translate.Backward.«-encode_all/3-fun-0-/4», Lynx.Term.list, Erlang.erlang.«=:=/2», Erlang.erlang.«/=/2», Erlang.erlang.«element/2», Lynx.Term.mapPutAll, Lynx.Term.mapPut, Lynx.Term.mapLookup, Erlang.erlang.«and/2», Erlang.erlang.«is_list/1», Lynx.Except.tryWith_ok, Lynx.Except.tryWith_error]

theorem plan_nil_list (d : Nat) (a : Int) (b : String) (hb : b = "true" ∨ b = "false") (l1 l2 m1 m2 : Int) (hm : m1 ≠ m2) :
    Elixir.AshStrangler.Translate.Backward.«plan/3» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 14)) renL (Term.atom "in") (Term.list [Term.integer a, Term.atom "nil"]) = .ok (Term.atom "error") ∧
    Elixir.AshStrangler.Translate.Backward.«plan/3» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 14)) negL (Term.atom "in") (Term.list [Term.atom b, Term.atom "nil"]) = .ok (Term.atom "error") ∧
    Elixir.AshStrangler.Translate.Backward.«plan/3» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 14)) (decL l1 l2 m1 m2) (Term.atom "in") (Term.list [Term.integer m1, Term.atom "nil"]) = .ok (Term.atom "error") := by
  refine ⟨?_, ?_, ?_⟩
  · simp (config := {maxSteps := 600000}) [hm, hm.symm, ren_attr, ren_keys, ren_putN, Elixir.AshStrangler.Translate.Backward.«plan/3», Elixir.AshStrangler.Translate.Backward.«rewritable?/3», Elixir.AshStrangler.Translate.Backward.«distinct_modern?/1», Elixir.AshStrangler.Translate.Backward.«modern_in?/2», Lynx.Except.guard, Erlang.erlang.«==/2», sc_args, eqeq_int_self, Elixir.AshStrangler.Translate.Backward.«encode_all/3», Lynx.Term.isMember, Elixir.Enum.«reduce_while/3», Elixir.Enumerable.«reduce/3», Elixir.Enumerable.«impl_for!/1», Elixir.Enumerable.«impl_for/1», Elixir.Enumerable.List.«reduce/3», Elixir.Enum.«reverse/1», Erlang.program.«Elixir.AshStrangler.Translate.Backward:-encode_all/3-fun-0-/2».pure, Elixir.AshStrangler.Translate.Backward.«-encode_all/3-fun-0-/4», Lynx.Term.list, Erlang.erlang.«=:=/2», Erlang.erlang.«/=/2», Erlang.erlang.«element/2», Lynx.Term.mapPutAll, Lynx.Term.mapPut, Lynx.Term.mapLookup, Erlang.erlang.«and/2», Erlang.erlang.«is_list/1», Lynx.Except.tryWith_ok, Lynx.Except.tryWith_error]
  · rcases hb with rfl | rfl <;> simp (config := {maxSteps := 600000}) [hm, hm.symm, neg_attr, neg_keys, neg_putN, not3S, Elixir.AshStrangler.Translate.Backward.«plan/3», Elixir.AshStrangler.Translate.Backward.«rewritable?/3», Elixir.AshStrangler.Translate.Backward.«distinct_modern?/1», Elixir.AshStrangler.Translate.Backward.«modern_in?/2», Lynx.Except.guard, Erlang.erlang.«==/2», sc_args, eqeq_int_self, Elixir.AshStrangler.Translate.Backward.«encode_all/3», Lynx.Term.isMember, Elixir.Enum.«reduce_while/3», Elixir.Enumerable.«reduce/3», Elixir.Enumerable.«impl_for!/1», Elixir.Enumerable.«impl_for/1», Elixir.Enumerable.List.«reduce/3», Elixir.Enum.«reverse/1», Erlang.program.«Elixir.AshStrangler.Translate.Backward:-encode_all/3-fun-0-/2».pure, Elixir.AshStrangler.Translate.Backward.«-encode_all/3-fun-0-/4», Lynx.Term.list, Erlang.erlang.«=:=/2», Erlang.erlang.«/=/2», Erlang.erlang.«element/2», Lynx.Term.mapPutAll, Lynx.Term.mapPut, Lynx.Term.mapLookup, Erlang.erlang.«and/2», Erlang.erlang.«is_list/1», Lynx.Except.tryWith_ok, Lynx.Except.tryWith_error]
  · simp (config := {maxSteps := 600000}) [hm, hm.symm, dec_attr, dec_keys, dec_put_m1N, Elixir.AshStrangler.Translate.Backward.«plan/3», Elixir.AshStrangler.Translate.Backward.«rewritable?/3», Elixir.AshStrangler.Translate.Backward.«distinct_modern?/1», Elixir.AshStrangler.Translate.Backward.«modern_in?/2», Lynx.Except.guard, Erlang.erlang.«==/2», sc_args, eqeq_int_self, Elixir.AshStrangler.Translate.Backward.«encode_all/3», Lynx.Term.isMember, Elixir.Enum.«reduce_while/3», Elixir.Enumerable.«reduce/3», Elixir.Enumerable.«impl_for!/1», Elixir.Enumerable.«impl_for/1», Elixir.Enumerable.List.«reduce/3», Elixir.Enum.«reverse/1», Erlang.program.«Elixir.AshStrangler.Translate.Backward:-encode_all/3-fun-0-/2».pure, Elixir.AshStrangler.Translate.Backward.«-encode_all/3-fun-0-/4», Lynx.Term.list, Erlang.erlang.«=:=/2», Erlang.erlang.«/=/2», Erlang.erlang.«element/2», Lynx.Term.mapPutAll, Lynx.Term.mapPut, Lynx.Term.mapLookup, Erlang.erlang.«and/2», Erlang.erlang.«is_list/1», Lynx.Except.tryWith_ok, Lynx.Except.tryWith_error]

abbrev cmpC (op : String) (l r : Term) : Term := Term.map
  [(Term.atom "__struct__", Term.atom "Elixir.Ash.Query.Call"), (Term.atom "name", Term.atom op),
   (Term.atom "args", Term.list [l, r]), (Term.atom "operator?", Term.atom "true"), (Term.atom "relationship_path", Term.nil)]

def renLf (X : Term) : Term := Term.map [(Term.atom "__struct__", Term.atom "Elixir.AshStrangler.Lens"), (Term.atom "opaque?", Term.atom "false"), (Term.atom "read_only?", Term.atom "false"), (Term.atom "subtypes", Term.nil), (Term.atom "attribute", Term.atom "a"), (Term.atom "entry", renEntry), (Term.atom "combinator", Term.atom "rename"), (Term.atom "forward", X), (Term.atom "writes", Term.cons (Term.tuple #[atom "c", (refT "a")]) Term.nil), (Term.atom "invertible", Term.atom "yes"), (Term.atom "type", Term.atom "identity"), (Term.atom "because", Term.atom "nil"), (Term.atom "sources", Term.cons (Term.tuple #[Term.nil, atom "c"]) Term.nil)]

theorem ren_fwdkey : Lynx.Term.getMapKeys [Term.atom "forward"] renL = [refT "c"] := by
  simp [renL, Lynx.Term.getMapKeys]

theorem ren_update (X : Term) : Erlang.maps.«update/3» (Term.atom "forward") X renL = .ok (renLf X) := by
  simp [renL, renLf, Erlang.maps.«update/3», Lynx.Term.mapLookup, Lynx.Term.mapPut]


theorem ren_is_map : Erlang.erlang.«is_map/1» renL = .ok (Term.atom "true") := by
  simp [renL, Erlang.erlang.«is_map/1»]

syntax "eval_in_simp" "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| eval_in_simp [$ts,*]) => `(tactic| simp (config := {maxSteps := 600000}) [$ts,*, Elixir.Enum.«map/2», Elixir.Enum.«any?/2», Elixir.Enum.«-map/2-lists^map/1-/2», Elixir.Enum.«predicate_list/3», Lynx.Except.tryWith_ok, Lynx.Except.tryWith_error, Lynx.Except.andAlso, Erlang.erlang.«/=/2», Erlang.erlang.«==/2», Elixir.AshStrangler.Eval.«-eval/2-fun-5-/1», Elixir.AshStrangler.Eval.«-eval/2-fun-6-/1», Elixir.AshStrangler.Eval.«-eval/2-fun-4-/3», Erlang.erlang.«is_function/2», Erlang.erlang.«is_atom/1», Elixir.AshStrangler.Lens.«negate_lens/1», Elixir.AshStrangler.Lens.«rename_lens/1», Elixir.AshStrangler.Lens.«affine_lens/1», Elixir.AshStrangler.Lens.«decode_lens/2», Elixir.AshStrangler.Lens.«map_lens_struct/7», Elixir.AshStrangler.Lens.«classify/1», Elixir.AshStrangler.Lens.«not_expr/1», Elixir.AshStrangler.Lens.«call/3», Elixir.AshStrangler.Lens.«column_ref/1», Elixir.AshStrangler.Lens.«attr_ref/1», Lynx.Term.getMapKeys,
    Elixir.AshStrangler.Eval.«forward/3», Elixir.AshStrangler.Eval.«put/3», Elixir.Enum.«find_value/2», Elixir.Enum.«find_value/3», Elixir.Keyword.«get_lazy/3», Elixir.Enum.«find_value_list/3», Elixir.AshStrangler.Eval.«context/2», Erlang.erlang.«is_function/2», Erlang.erlang.«is_atom/1», Erlang.erlang.«is_list/1», Erlang.erlang.«=:=/2», Erlang.lists.«keyfind/3», Lynx.Except.andAlso, Lynx.Except.orElse,
    eval_succ, Elixir.AshStrangler.Eval.«eval/2», Lynx.Dispatcher.step, Elixir.AshStrangler.Eval.«not3/1», Erlang.erlang.«not/1»,
    Elixir.AshStrangler.Eval.«-forward/3-fun-0-/2», Elixir.AshStrangler.Eval.«-forward/3-fun-1-/2», Elixir.AshStrangler.Eval.«-put/3-fun-0-/2», Elixir.AshStrangler.Eval.«-put/3-fun-1-/2», Elixir.AshStrangler.Eval.«forbidden/2», Elixir.AshStrangler.Eval.«fetch!/2», Elixir.Keyword.«get/2», Elixir.Keyword.«get/3», Elixir.Enum.«map/2», Elixir.Enum.«-map/2-lists^map/1-/2», Lynx.Term.mapLookup, Lynx.Term.mapPut, Lynx.Except.tryWith_ok, Lynx.Except.tryWith_error, Erlang.maps.«find/2», Erlang.maps.«put/3», Elixir.Map.«get/2», Elixir.Map.«get/3», Erlang.erlang.«==/2», Erlang.erlang.«/=/2», arith_mul, arith_add, arith_sub, Elixir.AshStrangler.Eval.«-eval/2-fun-7-/3», Elixir.AshStrangler.Eval.«-eval/2-fun-8-/2», Elixir.AshStrangler.Eval.«-eval/2-fun-9-/2», Elixir.AshStrangler.Eval.«-eval/2-fun-4-/3», Elixir.AshStrangler.Eval.«compare/3», Elixir.AshStrangler.Eval.«normalize/1», Elixir.AshStrangler.Eval.«order/2», Elixir.Enum.«find_value/3», Elixir.Enum.«find_value_list/3», Lynx.Term.list, arith_mul, arith_add, arith_sub, arith_nl, Lynx.Term.list, scT, refT, notT, callT, optsN, optsP])

syntax "eval_simp" "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| eval_simp [$ts,*]) => `(tactic| simp (config := {maxSteps := 600000}) [$ts,*, Elixir.AshStrangler.Lens.«negate_lens/1», Elixir.AshStrangler.Lens.«rename_lens/1», Elixir.AshStrangler.Lens.«affine_lens/1», Elixir.AshStrangler.Lens.«decode_lens/2», Elixir.AshStrangler.Lens.«map_lens_struct/7», Elixir.AshStrangler.Lens.«classify/1», Elixir.AshStrangler.Lens.«not_expr/1», Elixir.AshStrangler.Lens.«call/3», Elixir.AshStrangler.Lens.«column_ref/1», Elixir.AshStrangler.Lens.«attr_ref/1», Lynx.Term.getMapKeys,
    Elixir.AshStrangler.Eval.«forward/3», Elixir.AshStrangler.Eval.«put/3», Elixir.Enum.«find_value/2», Elixir.Enum.«find_value/3», Elixir.Keyword.«get_lazy/3», Elixir.Enum.«find_value_list/3», Elixir.AshStrangler.Eval.«context/2», Erlang.erlang.«is_function/2», Erlang.erlang.«is_atom/1», Erlang.erlang.«is_list/1», Erlang.erlang.«=:=/2», Erlang.lists.«keyfind/3», Lynx.Except.andAlso, Lynx.Except.orElse,
    eval_succ, Elixir.AshStrangler.Eval.«eval/2», Lynx.Dispatcher.step, Elixir.AshStrangler.Eval.«not3/1», Erlang.erlang.«not/1»,
    Elixir.AshStrangler.Eval.«-forward/3-fun-0-/2», Elixir.AshStrangler.Eval.«-forward/3-fun-1-/2», Elixir.AshStrangler.Eval.«-put/3-fun-0-/2», Elixir.AshStrangler.Eval.«-put/3-fun-1-/2», Elixir.AshStrangler.Eval.«forbidden/2», Elixir.AshStrangler.Eval.«fetch!/2», Elixir.Keyword.«get/2», Elixir.Keyword.«get/3», Elixir.Enum.«map/2», Elixir.Enum.«-map/2-lists^map/1-/2», Lynx.Term.mapLookup, Lynx.Term.mapPut, Lynx.Except.tryWith_ok, Lynx.Except.tryWith_error, Erlang.maps.«find/2», Erlang.maps.«put/3», Elixir.Map.«get/2», Elixir.Map.«get/3», Erlang.erlang.«==/2», Erlang.erlang.«/=/2», arith_mul, arith_add, arith_sub, Elixir.AshStrangler.Eval.«-eval/2-fun-7-/3», Elixir.AshStrangler.Eval.«-eval/2-fun-8-/2», Elixir.AshStrangler.Eval.«-eval/2-fun-9-/2», Elixir.AshStrangler.Eval.«-eval/2-fun-4-/3», Elixir.AshStrangler.Eval.«compare/3», Elixir.AshStrangler.Eval.«normalize/1», Elixir.AshStrangler.Eval.«order/2», Elixir.Enum.«find_value/3», Elixir.Enum.«find_value_list/3», Lynx.Term.list, arith_mul, arith_add, arith_sub, arith_nl, Lynx.Term.list, scT, refT, notT, callT, optsN, optsP, optsT])



abbrev refR (n : String) : Term := Term.map [(Term.atom "__struct__", Term.atom "Elixir.Ash.Query.Ref"), (Term.atom "bare?", Term.atom "nil"), (Term.atom "combinations?", Term.atom "false"), (Term.atom "input?", Term.atom "nil"), (Term.atom "resource", Term.atom "nil"), (Term.atom "simple_equality?", Term.atom "nil"), (Term.atom "attribute", Term.atom n), (Term.atom "relationship_path", Term.nil)]

def negLf (X : Term) : Term := Term.map [(Term.atom "__struct__", Term.atom "Elixir.AshStrangler.Lens"), (Term.atom "opaque?", Term.atom "false"), (Term.atom "read_only?", Term.atom "false"), (Term.atom "subtypes", Term.nil), (Term.atom "attribute", Term.atom "a"), (Term.atom "entry", negEntry), (Term.atom "combinator", Term.atom "negate"), (Term.atom "forward", X), (Term.atom "writes", Term.cons (Term.tuple #[atom "c", notT (refT "a")]) Term.nil), (Term.atom "invertible", Term.atom "yes"), (Term.atom "type", Term.atom "transformation"), (Term.atom "because", Term.atom "nil"), (Term.atom "sources", Term.cons (Term.tuple #[Term.nil, atom "c"]) Term.nil)]
def decLf (l1 l2 m1 m2 : Int) (X : Term) : Term := Term.map [(Term.atom "__struct__", Term.atom "Elixir.AshStrangler.Lens"), (Term.atom "opaque?", Term.atom "false"), (Term.atom "read_only?", Term.atom "false"), (Term.atom "attribute", Term.atom "a"), (Term.atom "entry", decEntry l1 l2 m1 m2), (Term.atom "combinator", Term.atom "decode"), (Term.atom "forward", X), (Term.atom "writes", Term.cons (Term.tuple #[atom "c", scT "a" (integer m1, integer l1) (integer m2, integer l2)]) Term.nil), (Term.atom "invertible", Term.atom "yes"), (Term.atom "type", Term.atom "transformation"), (Term.atom "subtypes", Term.cons (atom "conditional") Term.nil), (Term.atom "because", Term.atom "nil"), (Term.atom "sources", Term.cons (Term.tuple #[Term.nil, atom "c"]) Term.nil)]

theorem neg_fwdkey : Lynx.Term.getMapKeys [Term.atom "forward"] negL = [notT (refT "c")] := by
  simp [negL, Lynx.Term.getMapKeys]

theorem neg_update (X : Term) : Erlang.maps.«update/3» (Term.atom "forward") X negL = .ok (negLf X) := by
  simp [negL, negLf, Erlang.maps.«update/3», Lynx.Term.mapPut]

theorem neg_is_map : Erlang.erlang.«is_map/1» negL = .ok (Term.atom "true") := by
  simp [negL, Erlang.erlang.«is_map/1»]

theorem dec_fwdkey (l1 l2 m1 m2 : Int) : Lynx.Term.getMapKeys [Term.atom "forward"] (decL l1 l2 m1 m2) = [scT "c" (integer l1, integer m1) (integer l2, integer m2)] := by
  simp [decL, Lynx.Term.getMapKeys]

theorem dec_update (l1 l2 m1 m2 : Int) (X : Term) : Erlang.maps.«update/3» (Term.atom "forward") X (decL l1 l2 m1 m2) = .ok (decLf l1 l2 m1 m2 X) := by
  simp [decL, decLf, Erlang.maps.«update/3», Lynx.Term.mapPut]

theorem dec_is_map (l1 l2 m1 m2 : Int) : Erlang.erlang.«is_map/1» (decL l1 l2 m1 m2) = .ok (Term.atom "true") := by
  simp [decL, Erlang.erlang.«is_map/1»]


theorem cmp_ii_eq (a b : Int) : Elixir.AshStrangler.Eval.«compare/3» (Term.atom "==") (Term.integer a) (Term.integer b) = .ok (Term.atom (if a = b then "true" else "false")) := by
  by_cases h1 : a = b <;> by_cases h2 : a < b <;> simp [h1, h2, Int.compare_eq_lt, Lynx.Term.getMapKeys, Elixir.AshStrangler.Eval.«compare/3», Elixir.AshStrangler.Eval.«normalize/1», Elixir.AshStrangler.Eval.«order/2», Erlang.erlang.«is_atom/1», Erlang.erlang.«=/=/2», Erlang.erlang.«is_map/1», Erlang.erlang.«==/2», Erlang.erlang.«</2», Erlang.erlang.«/=/2»]

theorem cmp_ii_ne (a b : Int) : Elixir.AshStrangler.Eval.«compare/3» (Term.atom "!=") (Term.integer a) (Term.integer b) = .ok (Term.atom (if a = b then "false" else "true")) := by
  by_cases h1 : a = b <;> by_cases h2 : a < b <;> simp [h1, h2, Int.compare_eq_lt, Lynx.Term.getMapKeys, Elixir.AshStrangler.Eval.«compare/3», Elixir.AshStrangler.Eval.«normalize/1», Elixir.AshStrangler.Eval.«order/2», Erlang.erlang.«is_atom/1», Erlang.erlang.«=/=/2», Erlang.erlang.«is_map/1», Erlang.erlang.«==/2», Erlang.erlang.«</2», Erlang.erlang.«/=/2»]

theorem cmp_nil_l (op r : Term) : Elixir.AshStrangler.Eval.«compare/3» op (Term.atom "nil") r = .ok (Term.atom "nil") := by
  simp [Elixir.AshStrangler.Eval.«compare/3»]

theorem cmp_nil_r (op l : Term) : Elixir.AshStrangler.Eval.«compare/3» op l (Term.atom "nil") = .ok (Term.atom "nil") := by
  cases l <;> first | (simp [Elixir.AshStrangler.Eval.«compare/3»]; done) | (rename_i s; by_cases h : s = "nil" <;> simp [h, Elixir.AshStrangler.Eval.«compare/3»])

syntax "eval2_simp" "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| eval2_simp [$ts,*]) => `(tactic| simp (config := {maxSteps := 600000}) [$ts,*, cmp_ii_eq, cmp_ii_ne, cmp_nil_l, cmp_nil_r, Elixir.AshStrangler.Lens.«negate_lens/1», Elixir.AshStrangler.Lens.«rename_lens/1», Elixir.AshStrangler.Lens.«affine_lens/1», Elixir.AshStrangler.Lens.«decode_lens/2», Elixir.AshStrangler.Lens.«map_lens_struct/7», Elixir.AshStrangler.Lens.«classify/1», Elixir.AshStrangler.Lens.«not_expr/1», Elixir.AshStrangler.Lens.«call/3», Elixir.AshStrangler.Lens.«column_ref/1», Elixir.AshStrangler.Lens.«attr_ref/1», Lynx.Term.getMapKeys,
    Elixir.AshStrangler.Eval.«forward/3», Elixir.AshStrangler.Eval.«put/3», Elixir.Enum.«find_value/2», Elixir.Enum.«find_value/3», Elixir.Keyword.«get_lazy/3», Elixir.Enum.«find_value_list/3», Elixir.AshStrangler.Eval.«context/2», Erlang.erlang.«is_function/2», Erlang.erlang.«is_atom/1», Erlang.erlang.«is_list/1», Erlang.erlang.«=:=/2», Erlang.lists.«keyfind/3», Lynx.Except.andAlso, Lynx.Except.orElse,
    eval_succ, Elixir.AshStrangler.Eval.«eval/2», Lynx.Dispatcher.step, Elixir.AshStrangler.Eval.«not3/1», Erlang.erlang.«not/1»,
    Elixir.AshStrangler.Eval.«-forward/3-fun-0-/2», Elixir.AshStrangler.Eval.«-forward/3-fun-1-/2», Elixir.AshStrangler.Eval.«-put/3-fun-0-/2», Elixir.AshStrangler.Eval.«-put/3-fun-1-/2», Elixir.AshStrangler.Eval.«forbidden/2», Elixir.AshStrangler.Eval.«fetch!/2», Elixir.Keyword.«get/2», Elixir.Keyword.«get/3», Elixir.Enum.«map/2», Elixir.Enum.«-map/2-lists^map/1-/2», Lynx.Term.mapLookup, Lynx.Term.mapPut, Lynx.Except.tryWith_ok, Lynx.Except.tryWith_error, Erlang.maps.«find/2», Erlang.maps.«put/3», Elixir.Map.«get/2», Elixir.Map.«get/3», Erlang.erlang.«==/2», Erlang.erlang.«/=/2», arith_mul, arith_add, arith_sub, Elixir.AshStrangler.Eval.«-eval/2-fun-7-/3», Elixir.AshStrangler.Eval.«-eval/2-fun-8-/2», Elixir.AshStrangler.Eval.«-eval/2-fun-9-/2», Elixir.AshStrangler.Eval.«-eval/2-fun-4-/3», Elixir.Enum.«find_value/3», Elixir.Enum.«find_value_list/3», Lynx.Term.list, arith_mul, arith_add, arith_sub, arith_nl, Lynx.Term.list, scT, refT, notT, callT, optsN, optsP])


syntax "eval2_in_simp" "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| eval2_in_simp [$ts,*]) => `(tactic| simp (config := {maxSteps := 600000}) [$ts,*, cmp_ii_eq, cmp_ii_ne, cmp_nil_l, cmp_nil_r, Elixir.Enum.«map/2», Elixir.Enum.«any?/2», Elixir.Enum.«-map/2-lists^map/1-/2», Elixir.Enum.«predicate_list/3», Lynx.Except.tryWith_ok, Lynx.Except.tryWith_error, Lynx.Except.andAlso, Erlang.erlang.«/=/2», Erlang.erlang.«==/2», Elixir.AshStrangler.Eval.«-eval/2-fun-5-/1», Elixir.AshStrangler.Eval.«-eval/2-fun-6-/1», Elixir.AshStrangler.Eval.«-eval/2-fun-4-/3», Erlang.erlang.«is_function/2», Erlang.erlang.«is_atom/1», Elixir.AshStrangler.Lens.«negate_lens/1», Elixir.AshStrangler.Lens.«rename_lens/1», Elixir.AshStrangler.Lens.«affine_lens/1», Elixir.AshStrangler.Lens.«decode_lens/2», Elixir.AshStrangler.Lens.«map_lens_struct/7», Elixir.AshStrangler.Lens.«classify/1», Elixir.AshStrangler.Lens.«not_expr/1», Elixir.AshStrangler.Lens.«call/3», Elixir.AshStrangler.Lens.«column_ref/1», Elixir.AshStrangler.Lens.«attr_ref/1», Lynx.Term.getMapKeys,
    Elixir.AshStrangler.Eval.«forward/3», Elixir.AshStrangler.Eval.«put/3», Elixir.Enum.«find_value/2», Elixir.Enum.«find_value/3», Elixir.Keyword.«get_lazy/3», Elixir.Enum.«find_value_list/3», Elixir.AshStrangler.Eval.«context/2», Erlang.erlang.«is_function/2», Erlang.erlang.«is_atom/1», Erlang.erlang.«is_list/1», Erlang.erlang.«=:=/2», Erlang.lists.«keyfind/3», Lynx.Except.andAlso, Lynx.Except.orElse,
    eval_succ, Elixir.AshStrangler.Eval.«eval/2», Lynx.Dispatcher.step, Elixir.AshStrangler.Eval.«not3/1», Erlang.erlang.«not/1»,
    Elixir.AshStrangler.Eval.«-forward/3-fun-0-/2», Elixir.AshStrangler.Eval.«-forward/3-fun-1-/2», Elixir.AshStrangler.Eval.«-put/3-fun-0-/2», Elixir.AshStrangler.Eval.«-put/3-fun-1-/2», Elixir.AshStrangler.Eval.«forbidden/2», Elixir.AshStrangler.Eval.«fetch!/2», Elixir.Keyword.«get/2», Elixir.Keyword.«get/3», Elixir.Enum.«map/2», Elixir.Enum.«-map/2-lists^map/1-/2», Lynx.Term.mapLookup, Lynx.Term.mapPut, Lynx.Except.tryWith_ok, Lynx.Except.tryWith_error, Erlang.maps.«find/2», Erlang.maps.«put/3», Elixir.Map.«get/2», Elixir.Map.«get/3», Erlang.erlang.«==/2», Erlang.erlang.«/=/2», arith_mul, arith_add, arith_sub, Elixir.AshStrangler.Eval.«-eval/2-fun-7-/3», Elixir.AshStrangler.Eval.«-eval/2-fun-8-/2», Elixir.AshStrangler.Eval.«-eval/2-fun-9-/2», Elixir.AshStrangler.Eval.«-eval/2-fun-4-/3», Elixir.Enum.«find_value/3», Elixir.Enum.«find_value_list/3», Lynx.Term.list, arith_mul, arith_add, arith_sub, arith_nl, Lynx.Term.list, scT, refT, notT, callT, optsN, optsP])

theorem dec_fwd_agree_cmp (d : Nat) (l1 l2 m1 m2 : Int) (h : m1 ≠ m2) (h' : l1 ≠ l2) (op : String) (hop : op = "==" ∨ op = "!=") (x : Term) (hx : x = Term.integer l1 ∨ x = Term.integer l2 ∨ x = Term.atom "nil") (v : Int) (hv : v = m1 ∨ v = m2) :
    ∃ r, Elixir.AshStrangler.Eval.«forward/3» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 14)) (decLf l1 l2 m1 m2 (cmpC op (scT "c" (integer l1, integer m1) (integer l2, integer m2)) (Term.integer v))) (Term.map [(Term.atom "c", x)]) (Term.list [Term.tuple #[Term.atom "now", Term.integer 0]]) = .ok r ∧
      Elixir.AshStrangler.Eval.«forward/3» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 14)) (decLf l1 l2 m1 m2 (cmpC op (refR "c") (Term.integer (if v = m1 then l1 else l2)))) (Term.map [(Term.atom "c", x)]) (Term.list [Term.tuple #[Term.atom "now", Term.integer 0]]) = .ok r := by
  rcases hop with rfl | rfl <;> rcases hx with rfl | rfl | rfl <;> rcases hv with rfl | rfl <;>
    eval2_simp [decLf, cmpC, decEntry, refR, h, h.symm, h', h'.symm]

theorem dec_fwd_agree_in (d : Nat) (l1 l2 m1 m2 : Int) (h : m1 ≠ m2) (h' : l1 ≠ l2) (x : Term) (hx : x = Term.integer l1 ∨ x = Term.integer l2 ∨ x = Term.atom "nil") (a b : Int) (ha : a = m1 ∨ a = m2) (hb : b = m1 ∨ b = m2) :
    ∃ r, Elixir.AshStrangler.Eval.«forward/3» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 14)) (decLf l1 l2 m1 m2 (cmpC "in" (scT "c" (integer l1, integer m1) (integer l2, integer m2)) (Term.list [Term.integer a, Term.integer b]))) (Term.map [(Term.atom "c", x)]) (Term.list [Term.tuple #[Term.atom "now", Term.integer 0]]) = .ok r ∧
      Elixir.AshStrangler.Eval.«forward/3» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 14)) (decLf l1 l2 m1 m2 (cmpC "in" (refR "c") (Term.list [Term.integer (if a = m1 then l1 else l2), Term.integer (if b = m1 then l1 else l2)]))) (Term.map [(Term.atom "c", x)]) (Term.list [Term.tuple #[Term.atom "now", Term.integer 0]]) = .ok r := by
  rcases hx with rfl | rfl | rfl <;> rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    eval2_in_simp [decLf, cmpC, decEntry, refR, h, h.symm, h', h'.symm]

theorem dec_match_eq (d : Nat) (l1 l2 m1 m2 : Int) (h : m1 ≠ m2) (h' : l1 ≠ l2) (x : Term) (hx : (∃ n : Int, x = Term.integer n) ∨ x = Term.atom "nil") (v : Int) (hv : v = m1 ∨ v = m2) :
    ∃ r1 r2, Elixir.AshStrangler.Eval.«forward/3» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 14)) (decLf l1 l2 m1 m2 (cmpC "==" (scT "c" (integer l1, integer m1) (integer l2, integer m2)) (Term.integer v))) (Term.map [(Term.atom "c", x)]) (Term.list [Term.tuple #[Term.atom "now", Term.integer 0]]) = .ok r1 ∧
      Elixir.AshStrangler.Eval.«forward/3» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 14)) (decLf l1 l2 m1 m2 (cmpC "==" (refR "c") (Term.integer (if v = m1 then l1 else l2)))) (Term.map [(Term.atom "c", x)]) (Term.list [Term.tuple #[Term.atom "now", Term.integer 0]]) = .ok r2 ∧
      (r1 = Term.atom "true" ↔ r2 = Term.atom "true") := by
  rcases hx with ⟨n, rfl⟩ | rfl <;> rcases hv with rfl | rfl
  · by_cases h1 : n = l1 <;> by_cases h2 : n = l2 <;> eval2_simp [decLf, cmpC, decEntry, refR, h, h.symm, h', h'.symm, h1, h2]
  · by_cases h1 : n = l1 <;> by_cases h2 : n = l2 <;> eval2_simp [decLf, cmpC, decEntry, refR, h, h.symm, h', h'.symm, h1, h2]
  · eval2_simp [decLf, cmpC, decEntry, refR, h, h.symm, h', h'.symm]
  · eval2_simp [decLf, cmpC, decEntry, refR, h, h.symm, h', h'.symm]

theorem cmp_ft : Term.compare ((atom "false").fuel (atom "true")) (atom "false") (atom "true") = Ordering.lt := by decide
theorem cmp_tf : Term.compare ((atom "true").fuel (atom "false")) (atom "true") (atom "false") = Ordering.gt := by decide

theorem neg_fwd_agree_cmp (d : Nat) (op : String) (hop : op = "==" ∨ op = "!=") (x v : String) (hx : x = "true" ∨ x = "false" ∨ x = "nil") (hv : v = "true" ∨ v = "false") :
    ∃ r, Elixir.AshStrangler.Eval.«forward/3» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 14)) (negLf (cmpC op (notT (refT "c")) (Term.atom v))) (Term.map [(Term.atom "c", Term.atom x)]) (Term.list [Term.tuple #[Term.atom "now", Term.integer 0]]) = .ok r ∧
      Elixir.AshStrangler.Eval.«forward/3» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 14)) (negLf (cmpC op (refR "c") (Term.atom (not3S v)))) (Term.map [(Term.atom "c", Term.atom x)]) (Term.list [Term.tuple #[Term.atom "now", Term.integer 0]]) = .ok r := by
  rcases hop with rfl | rfl <;> rcases hx with rfl | rfl | rfl <;> rcases hv with rfl | rfl <;> eval_simp [negLf, cmpC, negEntry, refR, notT, not3S, Erlang.erlang.«=/=/2», Erlang.erlang.«</2», cmp_ft, cmp_tf]

theorem neg_fwd_agree_in (d : Nat) (x a b : String) (hx : x = "true" ∨ x = "false" ∨ x = "nil") (ha : a = "true" ∨ a = "false") (hb : b = "true" ∨ b = "false") :
    ∃ r, Elixir.AshStrangler.Eval.«forward/3» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 14)) (negLf (cmpC "in" (notT (refT "c")) (Term.list [Term.atom a, Term.atom b]))) (Term.map [(Term.atom "c", Term.atom x)]) (Term.list [Term.tuple #[Term.atom "now", Term.integer 0]]) = .ok r ∧
      Elixir.AshStrangler.Eval.«forward/3» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 14)) (negLf (cmpC "in" (refR "c") (Term.list [Term.atom (not3S a), Term.atom (not3S b)]))) (Term.map [(Term.atom "c", Term.atom x)]) (Term.list [Term.tuple #[Term.atom "now", Term.integer 0]]) = .ok r := by
  rcases hx with rfl | rfl | rfl <;> rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> eval_in_simp [negLf, cmpC, negEntry, refR, notT, not3S, Erlang.erlang.«=/=/2», Erlang.erlang.«</2», cmp_ft, cmp_tf]

theorem neg_agree_cmp (d : Nat) (op : String) (hop : op = "==" ∨ op = "!=") (x v : String) (hx : x = "true" ∨ x = "false" ∨ x = "nil") (hv : v = "true" ∨ v = "false") :
    ∃ r, Elixir.AshStrangler.Laws.TranslateBackwardTest.«orig/4» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 14)) negL (Term.atom op) (Term.atom v) (Term.map [(Term.atom "c", Term.atom x)]) = .ok r ∧
      Elixir.AshStrangler.Laws.TranslateBackwardTest.«rewritten/4» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 14)) negL (Term.atom op) (Term.atom v) (Term.map [(Term.atom "c", Term.atom x)]) = .ok r := by
  simp [Elixir.AshStrangler.Laws.TranslateBackwardTest.«orig/4», Elixir.AshStrangler.Laws.TranslateBackwardTest.«rewritten/4», Elixir.AshStrangler.Laws.TranslateBackwardTest.«cmp/3», Lynx.Except.tryWith_ok, neg_fwdkey, neg_update, neg_is_map, plan_neg1 d op hop v hv]
  simpa using neg_fwd_agree_cmp d op hop x v hx hv

theorem neg_agree_in (d : Nat) (x a b : String) (hx : x = "true" ∨ x = "false" ∨ x = "nil") (ha : a = "true" ∨ a = "false") (hb : b = "true" ∨ b = "false") :
    ∃ r, Elixir.AshStrangler.Laws.TranslateBackwardTest.«orig/4» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 14)) negL (Term.atom "in") (Term.list [Term.atom a, Term.atom b]) (Term.map [(Term.atom "c", Term.atom x)]) = .ok r ∧
      Elixir.AshStrangler.Laws.TranslateBackwardTest.«rewritten/4» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 14)) negL (Term.atom "in") (Term.list [Term.atom a, Term.atom b]) (Term.map [(Term.atom "c", Term.atom x)]) = .ok r := by
  simp only [Elixir.AshStrangler.Laws.TranslateBackwardTest.«orig/4», Elixir.AshStrangler.Laws.TranslateBackwardTest.«rewritten/4»]
  simp only [plan_neg2 d a b ha hb]
  simp [Elixir.AshStrangler.Laws.TranslateBackwardTest.«cmp/3», neg_fwdkey, neg_update, neg_is_map, Lynx.Except.tryWith_ok]
  simpa using neg_fwd_agree_in d x a b hx ha hb

theorem dec_match_in (d : Nat) (l1 l2 m1 m2 : Int) (h : m1 ≠ m2) (h' : l1 ≠ l2) (x : Term) (hx : (∃ n : Int, x = Term.integer n) ∨ x = Term.atom "nil") (a b : Int) (ha : a = m1 ∨ a = m2) (hb : b = m1 ∨ b = m2) :
    ∃ r1 r2, Elixir.AshStrangler.Eval.«forward/3» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 14)) (decLf l1 l2 m1 m2 (cmpC "in" (scT "c" (integer l1, integer m1) (integer l2, integer m2)) (Term.list [Term.integer a, Term.integer b]))) (Term.map [(Term.atom "c", x)]) (Term.list [Term.tuple #[Term.atom "now", Term.integer 0]]) = .ok r1 ∧
      Elixir.AshStrangler.Eval.«forward/3» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 14)) (decLf l1 l2 m1 m2 (cmpC "in" (refR "c") (Term.list [Term.integer (if a = m1 then l1 else l2), Term.integer (if b = m1 then l1 else l2)]))) (Term.map [(Term.atom "c", x)]) (Term.list [Term.tuple #[Term.atom "now", Term.integer 0]]) = .ok r2 ∧
      (r1 = Term.atom "true" ↔ r2 = Term.atom "true") := by
  rcases hx with ⟨n, rfl⟩ | rfl <;> rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  all_goals first
    | (by_cases h1 : n = l1 <;> by_cases h2 : n = l2 <;> eval2_in_simp [decLf, cmpC, decEntry, refR, h, h.symm, h', h'.symm, h1, h2]; done)
    | eval2_in_simp [decLf, cmpC, decEntry, refR, h, h.symm, h', h'.symm]

theorem dec_agree_cmp (d : Nat) (l1 l2 m1 m2 : Int) (h : m1 ≠ m2) (h' : l1 ≠ l2) (op : String) (hop : op = "==") (x : Term) (hx : x = Term.integer l1 ∨ x = Term.integer l2 ∨ x = Term.atom "nil") (v : Int) (hv : v = m1 ∨ v = m2) :
    ∃ r, Elixir.AshStrangler.Laws.TranslateBackwardTest.«orig/4» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 14)) (decL l1 l2 m1 m2) (Term.atom op) (Term.integer v) (Term.map [(Term.atom "c", x)]) = .ok r ∧
      Elixir.AshStrangler.Laws.TranslateBackwardTest.«rewritten/4» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 14)) (decL l1 l2 m1 m2) (Term.atom op) (Term.integer v) (Term.map [(Term.atom "c", x)]) = .ok r := by
  subst hop
  have key := dec_fwd_agree_cmp d l1 l2 m1 m2 h h' "==" (Or.inl rfl) x hx v hv
  rcases hv with rfl | rfl
  · simp [Elixir.AshStrangler.Laws.TranslateBackwardTest.«orig/4», Elixir.AshStrangler.Laws.TranslateBackwardTest.«rewritten/4», Elixir.AshStrangler.Laws.TranslateBackwardTest.«cmp/3», dec_fwdkey, dec_update, dec_is_map, plan_dec_m1, h]
    simpa using key
  · simp [Elixir.AshStrangler.Laws.TranslateBackwardTest.«orig/4», Elixir.AshStrangler.Laws.TranslateBackwardTest.«rewritten/4», Elixir.AshStrangler.Laws.TranslateBackwardTest.«cmp/3», dec_fwdkey, dec_update, dec_is_map, plan_dec_m2, h]
    simpa [h.symm] using key

theorem dec_agree_in (d : Nat) (l1 l2 m1 m2 : Int) (h : m1 ≠ m2) (h' : l1 ≠ l2) (x : Term) (hx : x = Term.integer l1 ∨ x = Term.integer l2 ∨ x = Term.atom "nil") (a b : Int) (ha : a = m1 ∨ a = m2) (hb : b = m1 ∨ b = m2) :
    ∃ r, Elixir.AshStrangler.Laws.TranslateBackwardTest.«orig/4» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 14)) (decL l1 l2 m1 m2) (Term.atom "in") (Term.list [Term.integer a, Term.integer b]) (Term.map [(Term.atom "c", x)]) = .ok r ∧
      Elixir.AshStrangler.Laws.TranslateBackwardTest.«rewritten/4» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 14)) (decL l1 l2 m1 m2) (Term.atom "in") (Term.list [Term.integer a, Term.integer b]) (Term.map [(Term.atom "c", x)]) = .ok r := by
  have key := dec_fwd_agree_in d l1 l2 m1 m2 h h' x hx a b ha hb
  simp only [Elixir.AshStrangler.Laws.TranslateBackwardTest.«orig/4», Elixir.AshStrangler.Laws.TranslateBackwardTest.«rewritten/4»]
  simp only [plan_dec_list d l1 l2 m1 m2 a b h ha hb]
  simp [Elixir.AshStrangler.Laws.TranslateBackwardTest.«cmp/3», dec_fwdkey, dec_update, dec_is_map, Lynx.Except.tryWith_ok]
  simpa using key

theorem dec_match_glue_eq (d : Nat) (l1 l2 m1 m2 : Int) (h : m1 ≠ m2) (h' : l1 ≠ l2) (x : Term) (hx : (∃ n : Int, x = Term.integer n) ∨ x = Term.atom "nil") (v : Int) (hv : v = m1 ∨ v = m2) :
    ∃ r1 r2, Elixir.AshStrangler.Laws.TranslateBackwardTest.«orig/4» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 14)) (decL l1 l2 m1 m2) (Term.atom "==") (Term.integer v) (Term.map [(Term.atom "c", x)]) = .ok r1 ∧
      Elixir.AshStrangler.Laws.TranslateBackwardTest.«rewritten/4» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 14)) (decL l1 l2 m1 m2) (Term.atom "==") (Term.integer v) (Term.map [(Term.atom "c", x)]) = .ok r2 ∧ (r1 = Term.atom "true" ↔ r2 = Term.atom "true") := by
  have key := dec_match_eq d l1 l2 m1 m2 h h' x hx v hv
  rcases hv with rfl | rfl
  · simp [Elixir.AshStrangler.Laws.TranslateBackwardTest.«orig/4», Elixir.AshStrangler.Laws.TranslateBackwardTest.«rewritten/4», Elixir.AshStrangler.Laws.TranslateBackwardTest.«cmp/3», dec_fwdkey, dec_update, dec_is_map, plan_dec_m1, h]
    simpa using key
  · simp [Elixir.AshStrangler.Laws.TranslateBackwardTest.«orig/4», Elixir.AshStrangler.Laws.TranslateBackwardTest.«rewritten/4», Elixir.AshStrangler.Laws.TranslateBackwardTest.«cmp/3», dec_fwdkey, dec_update, dec_is_map, plan_dec_m2, h]
    simpa [h.symm] using key

theorem dec_match_glue_in (d : Nat) (l1 l2 m1 m2 : Int) (h : m1 ≠ m2) (h' : l1 ≠ l2) (x : Term) (hx : (∃ n : Int, x = Term.integer n) ∨ x = Term.atom "nil") (a b : Int) (ha : a = m1 ∨ a = m2) (hb : b = m1 ∨ b = m2) :
    ∃ r1 r2, Elixir.AshStrangler.Laws.TranslateBackwardTest.«orig/4» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 14)) (decL l1 l2 m1 m2) (Term.atom "in") (Term.list [Term.integer a, Term.integer b]) (Term.map [(Term.atom "c", x)]) = .ok r1 ∧
      Elixir.AshStrangler.Laws.TranslateBackwardTest.«rewritten/4» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 14)) (decL l1 l2 m1 m2) (Term.atom "in") (Term.list [Term.integer a, Term.integer b]) (Term.map [(Term.atom "c", x)]) = .ok r2 ∧ (r1 = Term.atom "true" ↔ r2 = Term.atom "true") := by
  have key := dec_match_in d l1 l2 m1 m2 h h' x hx a b ha hb
  simp only [Elixir.AshStrangler.Laws.TranslateBackwardTest.«orig/4», Elixir.AshStrangler.Laws.TranslateBackwardTest.«rewritten/4»]
  simp only [plan_dec_list d l1 l2 m1 m2 a b h ha hb]
  simp [Elixir.AshStrangler.Laws.TranslateBackwardTest.«cmp/3», dec_fwdkey, dec_update, dec_is_map, Lynx.Except.tryWith_ok]
  simpa using key

theorem plan_coal (d : Nat) (op : Term) (dd : Int) (v : Term) :
    (do
      let L ← Elixir.AshStrangler.Lens.«coalesce_lens/1» (Term.map [(Term.atom "__struct__", Term.atom "Elixir.AshStrangler.Coalesce"), (Term.atom "__spark_metadata__", Term.atom "nil"), (Term.atom "because", Term.atom "nil"), (Term.atom "read_only?", Term.atom "false"), (Term.atom "attribute", Term.atom "a"), (Term.atom "from", Term.atom "c"), (Term.atom "default", Term.integer dd)])
      Elixir.AshStrangler.Translate.Backward.«plan/3» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 14)) L op v) = .ok (Term.atom "error") := by
  rfl

theorem plan_aff (d : Nat) (op : Term) (m k : Int) (v : Term) :
    (do
      let L ← Elixir.AshStrangler.Lens.«affine_lens/1» (Term.map [(Term.atom "__struct__", Term.atom "Elixir.AshStrangler.Affine"), (Term.atom "__spark_metadata__", Term.atom "nil"), (Term.atom "because", Term.atom "nil"), (Term.atom "read_only?", Term.atom "false"), (Term.atom "attribute", Term.atom "a"), (Term.atom "from", Term.atom "c"), (Term.atom "multiply", Term.integer m), (Term.atom "add", Term.integer k)])
      Elixir.AshStrangler.Translate.Backward.«plan/3» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 14)) L op v) = .ok (Term.atom "error") := by
  rfl

theorem isbool_of (x : Term) (h : Erlang.erlang.«is_boolean/1» x = .ok Lynx.Term.true) :
    x = Term.atom "true" ∨ x = Term.atom "false" := by
  cases x <;> simp [Erlang.erlang.«is_boolean/1», Lynx.Term.true, Lynx.Term.false] at h ⊢
  all_goals (rename_i s; by_cases h1 : s = "true" <;> by_cases h2 : s = "false" <;> simp_all)

theorem or2_int_of (x : Term) (a b : Int)
    (h : Lynx.Except.orElse (Erlang.erlang.«=:=/2» x (Term.integer a)) (Erlang.erlang.«=:=/2» x (Term.integer b)) = .ok Lynx.Term.true) :
    ∃ n : Int, x = Term.integer n ∧ (n = a ∨ n = b) := by
  rcases orElse_true _ _ h with h1 | ⟨_, h2⟩
  · have := seq_of x a h1; subst this; exact ⟨a, rfl, Or.inl rfl⟩
  · have := seq_of x b h2; subst this; exact ⟨b, rfl, Or.inr rfl⟩

theorem boolnil_of (x : Term)
    (h : Lynx.Except.orElse (Erlang.erlang.«is_boolean/1» x) (Erlang.erlang.«==/2» x (Term.atom "nil")) = .ok Lynx.Term.true) :
    ∃ s : String, x = Term.atom s ∧ (s = "true" ∨ s = "false" ∨ s = "nil") := by
  rcases orElse_true _ _ h with h1 | ⟨_, h2⟩
  · rcases isbool_of x h1 with rfl | rfl
    · exact ⟨"true", rfl, by simp⟩
    · exact ⟨"false", rfl, by simp⟩
  · cases x <;> simp [Erlang.erlang.«==/2», Lynx.Term.true] at h2 ⊢ <;> first | (simp_all; done) | skip

def coalL (d : Int) : Term :=
Term.map
  [(Term.atom "__struct__", Term.atom "Elixir.AshStrangler.Lens"),
   (Term.atom "opaque?", Term.atom "false"),
   (Term.atom "read_only?", Term.atom "false"),
   (Term.atom "subtypes", Term.nil),
   (Term.atom "attribute", Term.atom "a"),
   (Term.atom "entry",
    Term.map
      [(Term.atom "__struct__", Term.atom "Elixir.AshStrangler.Coalesce"),
       (Term.atom "__spark_metadata__", Term.atom "nil"),
       (Term.atom "because", Term.atom "nil"),
       (Term.atom "read_only?", Term.atom "false"),
       (Term.atom "attribute", Term.atom "a"),
       (Term.atom "from", Term.atom "c"),
       (Term.atom "default", Term.integer d)]),
   (Term.atom "combinator", Term.atom "coalesce"),
   (Term.atom "forward",
    Term.map
      [(Term.atom "__struct__", Term.atom "Elixir.Ash.Query.Call"),
       (Term.atom "name", Term.atom "||"),
       (Term.atom "args",
        Term.cons
          (Term.map
            [(Term.atom "__struct__", Term.atom "Elixir.Ash.Query.Ref"),
             (Term.atom "bare?", Term.atom "nil"),
             (Term.atom "combinations?", Term.atom "false"),
             (Term.atom "input?", Term.atom "nil"),
             (Term.atom "simple_equality?", Term.atom "nil"),
             (Term.atom "attribute", Term.atom "c"),
             (Term.atom "relationship_path", Term.nil),
             (Term.atom "resource", Term.atom "nil")])
          (Term.cons (Term.integer d) (Term.nil))),
       (Term.atom "operator?", Term.atom "true"),
       (Term.atom "relationship_path", Term.nil)]),
   (Term.atom "writes",
    Term.cons
      (Term.tuple
        #[Term.atom "c",
          Term.map
            [(Term.atom "__struct__", Term.atom "Elixir.Ash.Query.Call"),
             (Term.atom "name", Term.atom "if"),
             (Term.atom "args",
              Term.cons
                (Term.map
                  [(Term.atom "__struct__", Term.atom "Elixir.Ash.Query.Call"),
                   (Term.atom "name", Term.atom "=="),
                   (Term.atom "args",
                    Term.cons
                      (Term.map
                        [(Term.atom "__struct__", Term.atom "Elixir.Ash.Query.Ref"),
                         (Term.atom "bare?", Term.atom "nil"),
                         (Term.atom "combinations?", Term.atom "false"),
                         (Term.atom "input?", Term.atom "nil"),
                         (Term.atom "simple_equality?", Term.atom "nil"),
                         (Term.atom "attribute", Term.atom "a"),
                         (Term.atom "relationship_path", Term.nil),
                         (Term.atom "resource", Term.atom "nil")])
                      (Term.cons (Term.integer d) (Term.nil))),
                   (Term.atom "operator?", Term.atom "true"),
                   (Term.atom "relationship_path", Term.nil)])
                (Term.cons
                  (Term.cons
                    (Term.tuple #[Term.atom "do", Term.atom "nil"])
                    (Term.cons
                      (Term.tuple
                        #[Term.atom "else",
                          Term.map
                            [(Term.atom "__struct__", Term.atom "Elixir.Ash.Query.Ref"),
                             (Term.atom "bare?", Term.atom "nil"),
                             (Term.atom "combinations?", Term.atom "false"),
                             (Term.atom "input?", Term.atom "nil"),
                             (Term.atom "simple_equality?", Term.atom "nil"),
                             (Term.atom "attribute", Term.atom "a"),
                             (Term.atom "relationship_path", Term.nil),
                             (Term.atom "resource", Term.atom "nil")]])
                      (Term.nil)))
                  (Term.nil))),
             (Term.atom "operator?", Term.atom "false"),
             (Term.atom "relationship_path", Term.nil)]])
      (Term.nil)),
   (Term.atom "invertible", Term.atom "semi"),
   (Term.atom "type", Term.atom "transformation"),
   (Term.atom "because", Term.atom "nil"),
   (Term.atom "sources", Term.cons (Term.tuple #[Term.nil, Term.atom "c"]) (Term.nil))]

theorem coal_lens_eq (d : Int) :
    Elixir.AshStrangler.Lens.«coalesce_lens/1» (Term.map [(Term.atom "__struct__", Term.atom "Elixir.AshStrangler.Coalesce"), (Term.atom "__spark_metadata__", Term.atom "nil"), (Term.atom "because", Term.atom "nil"), (Term.atom "read_only?", Term.atom "false"), (Term.atom "attribute", Term.atom "a"), (Term.atom "from", Term.atom "c"), (Term.atom "default", Term.integer d)]) = .ok (coalL d) := by
  simp (config := {maxSteps := 600000}) [Elixir.AshStrangler.Lens.«negate_lens/1», Elixir.AshStrangler.Lens.«rename_lens/1», Elixir.AshStrangler.Lens.«affine_lens/1», Elixir.AshStrangler.Lens.«decode_lens/2», Elixir.AshStrangler.Lens.«map_lens_struct/7», Elixir.AshStrangler.Lens.«classify/1», Elixir.AshStrangler.Lens.«not_expr/1», Elixir.AshStrangler.Lens.«call/3», Elixir.AshStrangler.Lens.«column_ref/1», Elixir.AshStrangler.Lens.«attr_ref/1», Lynx.Term.getMapKeys, Lynx.Term.list, renEntry, renL, negEntry, negL, affEntry, affL, decEntry, decL, scT, refT, notT, callT, Elixir.Enum.«map/2», Elixir.Enum.«-map/2-lists^map/1-/2», Elixir.AshStrangler.Lens.«-decode_lens/2-fun-0-/1», Elixir.AshStrangler.Lens.«-decode_lens/2-fun-1-/1», Elixir.AshStrangler.Lens.«call/2», Erlang.erlang.«is_function/2», Lynx.Except.tryWith_ok, Elixir.AshStrangler.Lens.«coalesce_lens/1», coalL]

theorem plan_coalL (d : Nat) (op : Term) (dd : Int) (v : Term) :
    Elixir.AshStrangler.Translate.Backward.«plan/3» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 14)) (coalL dd) op v = .ok (Term.atom "error") := by
  rfl

theorem plan_affL (d : Nat) (op : Term) (m k : Int) (v : Term) :
    Elixir.AshStrangler.Translate.Backward.«plan/3» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 14)) (affL m k) op v = .ok (Term.atom "error") := by
  rfl

theorem not_atom (s : String) (h : s = "true" ∨ s = "false") :
    Erlang.erlang.«not/1» (Term.atom s) = .ok (Term.atom (not3S s)) := by
  rcases h with rfl | rfl <;> simp [Erlang.erlang.«not/1», not3S]

theorem eq_true_false (r : Term) (h : r ≠ Term.atom "true") :
    Erlang.erlang.«==/2» r (Term.atom "true") = .ok (Term.atom "false") := by
  simp [Erlang.erlang.«==/2», h]

theorem dec_lens_eq14 (d : Nat) (l1 l2 m1 m2 : Int) :
    Elixir.AshStrangler.Lens.«decode_lens/2» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 14)) (Term.map [(Term.atom "__struct__", Term.atom "Elixir.AshStrangler.Decode"), (Term.atom "__spark_metadata__", Term.atom "nil"), (Term.atom "because", Term.atom "nil"), (Term.atom "read_only?", Term.atom "false"), (Term.atom "attribute", Term.atom "a"), (Term.atom "from", Term.atom "c"), (Term.atom "values", Term.list [Term.tuple #[Term.integer l1, Term.integer m1], Term.tuple #[Term.integer l2, Term.integer m2]])]) (Term.list [Term.tuple #[Term.integer l1, Term.integer m1], Term.tuple #[Term.integer l2, Term.integer m2]]) = .ok (decL l1 l2 m1 m2) := by
  have h := dec_lens_eq (d + 2) l1 l2 m1 m2
  simpa [Nat.add_assoc] using h

abbrev bexC (op : String) (l r : Term) : Term := Term.map
  [(Term.atom "__struct__", Term.atom "Elixir.Ash.Query.BooleanExpression"), (Term.atom "op", Term.atom op),
   (Term.atom "left", l), (Term.atom "right", r)]

def and3S (x y : String) : String := if x = "false" ∨ y = "false" then "false" else if x = "true" ∧ y = "true" then "true" else "nil"
def or3S (x y : String) : String := if x = "true" ∨ y = "true" then "true" else if x = "false" ∧ y = "false" then "false" else "nil"

theorem junction_and (d : Nat) (x y : String) (hx : x = "true" ∨ x = "false" ∨ x = "nil") (hy : y = "true" ∨ y = "false" ∨ y = "nil") :
    Elixir.AshStrangler.Laws.TranslateBackwardTest.«junction/3» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 14)) (Term.atom "and") (Term.atom x) (Term.atom y) = .ok (Term.atom (and3S x y)) := by
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> rfl

theorem junction_or (d : Nat) (x y : String) (hx : x = "true" ∨ x = "false" ∨ x = "nil") (hy : y = "true" ∨ y = "false" ∨ y = "nil") :
    Elixir.AshStrangler.Laws.TranslateBackwardTest.«junction/3» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 14)) (Term.atom "or") (Term.atom x) (Term.atom y) = .ok (Term.atom (or3S x y)) := by
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> rfl


theorem ren_putNG (d : Nat) (v : Term) (hv : Elixir.AshStrangler.Scalar.Plain v) :
    Elixir.AshStrangler.Eval.«put/3» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 12)) renL (Term.map [(Term.atom "a", v)]) optsN = .ok (Term.tuple #[Term.atom "ok", Term.list [Term.tuple #[Term.atom "c", v]]]) := by
  simp (config := {maxSteps := 600000}) [renL, Elixir.AshStrangler.Lens.«negate_lens/1», Elixir.AshStrangler.Lens.«rename_lens/1», Elixir.AshStrangler.Lens.«affine_lens/1», Elixir.AshStrangler.Lens.«decode_lens/2», Elixir.AshStrangler.Lens.«map_lens_struct/7», Elixir.AshStrangler.Lens.«classify/1», Elixir.AshStrangler.Lens.«not_expr/1», Elixir.AshStrangler.Lens.«call/3», Elixir.AshStrangler.Lens.«column_ref/1», Elixir.AshStrangler.Lens.«attr_ref/1», Lynx.Term.getMapKeys,
    Elixir.AshStrangler.Eval.«forward/3», Elixir.AshStrangler.Eval.«put/3», Elixir.Enum.«find_value/2», Elixir.Enum.«find_value/3», Elixir.Keyword.«get_lazy/3», Elixir.Enum.«find_value_list/3», Elixir.AshStrangler.Eval.«context/2», Erlang.erlang.«is_function/2», Erlang.erlang.«is_atom/1», Erlang.erlang.«is_list/1», Erlang.erlang.«=:=/2», Erlang.lists.«keyfind/3», Lynx.Except.andAlso, Lynx.Except.orElse,
    eval_succ, Elixir.AshStrangler.Eval.«eval/2», Lynx.Dispatcher.step, Elixir.AshStrangler.Eval.«not3/1», Erlang.erlang.«not/1»,
    Elixir.AshStrangler.Eval.«-forward/3-fun-0-/2», Elixir.AshStrangler.Eval.«-forward/3-fun-1-/2», Elixir.AshStrangler.Eval.«-put/3-fun-0-/2», Elixir.AshStrangler.Eval.«-put/3-fun-1-/2», Elixir.AshStrangler.Scalar.fetch_plain _ _ _ hv, Elixir.Keyword.«get/2», Elixir.Keyword.«get/3», Elixir.Enum.«map/2», Elixir.Enum.«-map/2-lists^map/1-/2», Lynx.Term.mapLookup, Lynx.Term.mapPut, Lynx.Except.tryWith_ok, Lynx.Except.tryWith_error, Erlang.maps.«find/2», Erlang.maps.«put/3», Elixir.Map.«get/2», Elixir.Map.«get/3», Erlang.erlang.«==/2», Erlang.erlang.«/=/2», arith_mul, arith_add, arith_sub, Elixir.AshStrangler.Eval.«-eval/2-fun-7-/3», Elixir.AshStrangler.Eval.«-eval/2-fun-8-/2», Elixir.AshStrangler.Eval.«-eval/2-fun-9-/2», Elixir.AshStrangler.Eval.«-eval/2-fun-4-/3», Elixir.AshStrangler.Eval.«compare/3», Elixir.AshStrangler.Eval.«normalize/1», Elixir.AshStrangler.Eval.«order/2», Elixir.Enum.«find_value/3», Elixir.Enum.«find_value_list/3», Lynx.Term.list, arith_mul, arith_add, arith_sub, arith_nl, Lynx.Term.list, scT, refT, notT, callT, optsN, optsP]


theorem plan_ren1 (d : Nat) (op : String) (hop : op = "==" ∨ op = "!=") (v : Term) (hv : Elixir.AshStrangler.Scalar.Sc v) (hvn : v ≠ Term.atom "nil") :
    Elixir.AshStrangler.Translate.Backward.«plan/3» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 14)) renL (Term.atom op) v
      = .ok (Term.tuple #[Term.atom "ok", Term.atom "c", v]) := by
  have hp := Elixir.AshStrangler.Scalar.plain_of_sc hv
  rcases hop with rfl | rfl <;> rcases hv with ⟨n, rfl⟩ | ⟨s, rfl⟩ | ⟨b, w, rfl⟩ <;> simp (config := {maxSteps := 600000}) [ren_attr, ren_keys, ren_putNG _ _ hp, hvn, Elixir.AshStrangler.Translate.Backward.«plan/3», Elixir.AshStrangler.Translate.Backward.«rewritable?/3», Elixir.AshStrangler.Translate.Backward.«distinct_modern?/1», Elixir.AshStrangler.Translate.Backward.«modern_in?/2», Lynx.Except.guard, Erlang.erlang.«==/2», sc_args, eqeq_int_self, Elixir.AshStrangler.Translate.Backward.«encode_all/3», Lynx.Term.isMember, Elixir.Enum.«reduce_while/3», Elixir.Enumerable.«reduce/3», Elixir.Enumerable.«impl_for!/1», Elixir.Enumerable.«impl_for/1», Elixir.Enumerable.List.«reduce/3», Elixir.Enum.«reverse/1», Erlang.program.«Elixir.AshStrangler.Translate.Backward:-encode_all/3-fun-0-/2».pure, Elixir.AshStrangler.Translate.Backward.«-encode_all/3-fun-0-/4», Lynx.Term.list, Erlang.erlang.«=:=/2», Erlang.erlang.«/=/2», Erlang.erlang.«element/2», Lynx.Term.mapPutAll, Lynx.Term.mapPut, Lynx.Term.mapLookup, Erlang.erlang.«and/2», Erlang.erlang.«is_list/1», Lynx.Except.tryWith_ok, Lynx.Except.tryWith_error]



theorem cmp_ok (op : String) (hop : op = "==" ∨ op = "!=") (x m : Term) (hx : Elixir.AshStrangler.Scalar.Sc x)
    (hm : Elixir.AshStrangler.Scalar.Sc m) (hmn : m ≠ Term.atom "nil") :
    ∃ r, Elixir.AshStrangler.Eval.«compare/3» (Term.atom op) x m = .ok r := by
  by_cases hxn : x = Term.atom "nil"
  · exact ⟨Term.atom "nil", by simp [hxn, Elixir.AshStrangler.Eval.«compare/3»]⟩
  · obtain ⟨nx, hnx, hsx, -⟩ := Elixir.AshStrangler.Scalar.normalize_sc x hx
    obtain ⟨nm, hnm, hsm, -⟩ := Elixir.AshStrangler.Scalar.normalize_sc m hm
    obtain ⟨so, ho, -⟩ := Elixir.AshStrangler.Scalar.order_nm nx nm (Elixir.AshStrangler.Scalar.sc_nm hsx) (Elixir.AshStrangler.Scalar.sc_nm hsm)
    rcases hop with rfl | rfl <;>
    · simp [Elixir.AshStrangler.Eval.«compare/3», hxn, hmn, hnx, hnm, ho, Erlang.erlang.«==/2»]
      first | exact ⟨_, rfl⟩ | skip



theorem plan_ren2 (d : Nat) (a b : Term) (ha : Elixir.AshStrangler.Scalar.Sc a) (han : a ≠ Term.atom "nil")
    (hb : Elixir.AshStrangler.Scalar.Sc b) (hbn : b ≠ Term.atom "nil") :
    Elixir.AshStrangler.Translate.Backward.«plan/3» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 14)) renL (Term.atom "in") (Term.list [a, b])
      = .ok (Term.tuple #[Term.atom "ok", Term.atom "c", Term.list [a, b]]) := by
  have hpa := Elixir.AshStrangler.Scalar.plain_of_sc ha
  have hpb := Elixir.AshStrangler.Scalar.plain_of_sc hb
  simp (config := {maxSteps := 600000}) [ren_attr, ren_keys, ren_putNG _ a hpa, ren_putNG _ b hpb, han, hbn, Elixir.AshStrangler.Translate.Backward.«plan/3», Elixir.AshStrangler.Translate.Backward.«rewritable?/3», Elixir.AshStrangler.Translate.Backward.«distinct_modern?/1», Elixir.AshStrangler.Translate.Backward.«modern_in?/2», Lynx.Except.guard, Erlang.erlang.«==/2», sc_args, eqeq_int_self, Elixir.AshStrangler.Translate.Backward.«encode_all/3», Lynx.Term.isMember, Elixir.Enum.«reduce_while/3», Elixir.Enumerable.«reduce/3», Elixir.Enumerable.«impl_for!/1», Elixir.Enumerable.«impl_for/1», Elixir.Enumerable.List.«reduce/3», Elixir.Enum.«reverse/1», Erlang.program.«Elixir.AshStrangler.Translate.Backward:-encode_all/3-fun-0-/2».pure, Elixir.AshStrangler.Translate.Backward.«-encode_all/3-fun-0-/4», Lynx.Term.list, Erlang.erlang.«=:=/2», Erlang.erlang.«/=/2», Erlang.erlang.«element/2», Lynx.Term.mapPutAll, Lynx.Term.mapPut, Lynx.Term.mapLookup, Erlang.erlang.«and/2», Erlang.erlang.«is_list/1», Lynx.Except.tryWith_ok, Lynx.Except.tryWith_error]



def ctxR (x : Term) : Term := Term.map
  [(atom "ref", Term.function Bool.false "Elixir.AshStrangler.Eval" "-forward/3-fun-1-" 1 #[Term.map [(atom "c", x)]]),
   (atom "now", integer 0), (atom "prior", atom "nil")]

theorem ren_fwd_eval (d : Nat) (X x : Term) (hX : X ≠ Term.atom "nil") (hx : Elixir.AshStrangler.Scalar.Plain x) :
    Elixir.AshStrangler.Eval.«forward/3» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 14)) (renLf X) (Term.map [(Term.atom "c", x)]) (Term.list [Term.tuple #[Term.atom "now", Term.integer 0]])
      = Elixir.AshStrangler.Eval.«eval/2» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 14)) X (ctxR x) := by
  simp [Elixir.AshStrangler.Eval.«forward/3», Lynx.Term.getMapKeys, renLf, renEntry, Elixir.Enum.«find_value/2», Elixir.Enum.«find_value/3», Elixir.Keyword.«get_lazy/3», Elixir.Enum.«find_value_list/3», Elixir.AshStrangler.Eval.«context/2», Erlang.erlang.«is_function/2», Erlang.erlang.«is_atom/1», Erlang.erlang.«is_list/1», Erlang.erlang.«=:=/2», Erlang.lists.«keyfind/3», Lynx.Except.andAlso, Elixir.AshStrangler.Eval.«-forward/3-fun-0-/2», Elixir.AshStrangler.Scalar.forbidden_plain _ _ hx, hX, ctxR]


theorem ref_eval_T (d : Nat) (x : Term) (hx : Elixir.AshStrangler.Scalar.Plain x) :
    Elixir.AshStrangler.Eval.«eval/2» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 13)) (refT "c") (ctxR x) = .ok x := by
  simp [Elixir.AshStrangler.Scalar.eval_succ_s, Elixir.AshStrangler.Eval.«eval/2», Lynx.Dispatcher.step, Lynx.Term.getMapKeys, refT, ctxR,
    Elixir.AshStrangler.Eval.«-forward/3-fun-1-/2», Elixir.AshStrangler.Scalar.fetch_plain _ _ _ hx]

theorem ref_eval_R (d : Nat) (x : Term) (hx : Elixir.AshStrangler.Scalar.Plain x) :
    Elixir.AshStrangler.Eval.«eval/2» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 13)) (refR "c") (ctxR x) = .ok x := by
  simp [Elixir.AshStrangler.Scalar.eval_succ_s, Elixir.AshStrangler.Eval.«eval/2», Lynx.Dispatcher.step, Lynx.Term.getMapKeys, refR, ctxR,
    Elixir.AshStrangler.Eval.«-forward/3-fun-1-/2», Elixir.AshStrangler.Scalar.fetch_plain _ _ _ hx]


theorem eval_cmp (d : Nat) (op : String) (hop : op = "==" ∨ op = "!=") (L R ctx l r : Term)
    (hL : L ≠ Term.atom "nil") (hR : R ≠ Term.atom "nil")
    (el : Elixir.AshStrangler.Eval.«eval/2» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 13)) L ctx = .ok l)
    (er : Elixir.AshStrangler.Eval.«eval/2» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 13)) R ctx = .ok r) :
    Elixir.AshStrangler.Eval.«eval/2» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 14)) (cmpC op L R) ctx
      = Elixir.AshStrangler.Eval.«compare/3» (Term.atom op) l r := by
  rcases hop with rfl | rfl <;>
  simp [Elixir.AshStrangler.Scalar.eval_succ_s, Elixir.AshStrangler.Eval.«eval/2», Lynx.Dispatcher.step, Lynx.Term.getMapKeys, cmpC, el, er, hL, hR]


theorem ren_fwd_agree_cmp (d : Nat) (op : String) (hop : op = "==" ∨ op = "!=") (x m : Term)
    (hx : Elixir.AshStrangler.Scalar.Sc x) (hm : Elixir.AshStrangler.Scalar.Sc m) (hmn : m ≠ Term.atom "nil") :
    ∃ r, Elixir.AshStrangler.Eval.«forward/3» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 14)) (renLf (cmpC op (refT "c") m)) (Term.map [(Term.atom "c", x)]) (Term.list [Term.tuple #[Term.atom "now", Term.integer 0]]) = .ok r ∧
      Elixir.AshStrangler.Eval.«forward/3» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 14)) (renLf (cmpC op (refR "c") m)) (Term.map [(Term.atom "c", x)]) (Term.list [Term.tuple #[Term.atom "now", Term.integer 0]]) = .ok r := by
  obtain ⟨r, hr⟩ := cmp_ok op hop x m hx hm hmn
  have hp := Elixir.AshStrangler.Scalar.plain_of_sc hx
  have hl := Elixir.AshStrangler.Scalar.lit_of_sc hm
  have hml : Elixir.AshStrangler.Eval.«eval/2» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 13)) m (ctxR x) = .ok m :=
    Elixir.AshStrangler.Scalar.eval_lit (d + 12) m _ hl
  refine ⟨r, ?_, ?_⟩
  · rw [ren_fwd_eval d _ x (by simp [cmpC]) hp, eval_cmp d op hop _ _ _ x m (by simp [refT]) hmn (ref_eval_T d x hp) hml, hr]
  · rw [ren_fwd_eval d _ x (by simp [cmpC]) hp, eval_cmp d op hop _ _ _ x m (by simp [refR]) hmn (ref_eval_R d x hp) hml, hr]


theorem eval_in_core (d : Nat) (L m1 m2 ctx l : Term) (hL : L ≠ Term.atom "nil") (hln : l ≠ Term.atom "nil")
    (el : Elixir.AshStrangler.Eval.«eval/2» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 13)) L ctx = .ok l)
    (h1l : Elixir.AshStrangler.Scalar.Lit m1) (h2l : Elixir.AshStrangler.Scalar.Lit m2)
    (s1 s2 : String) (t1 : s1 = "true" ∨ s1 = "false" ∨ s1 = "nil") (t2 : s2 = "true" ∨ s2 = "false" ∨ s2 = "nil")
    (c1 : Elixir.AshStrangler.Eval.«compare/3» (Term.atom "==") l m1 = .ok (Term.atom s1))
    (c2 : Elixir.AshStrangler.Eval.«compare/3» (Term.atom "==") l m2 = .ok (Term.atom s2)) :
    Elixir.AshStrangler.Eval.«eval/2» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 14)) (cmpC "in" L (Term.list [m1, m2])) ctx
      = .ok (Term.atom (if s1 = "true" ∨ s2 = "true" then "true" else if s1 = "nil" ∨ s2 = "nil" then "nil" else "false")) := by
  rcases t1 with rfl | rfl | rfl <;> rcases t2 with rfl | rfl | rfl <;>
  simp [Elixir.AshStrangler.Scalar.eval_succ_s, Elixir.AshStrangler.Eval.«eval/2», Lynx.Dispatcher.step, Lynx.Term.getMapKeys, cmpC,
    Elixir.Enum.«map/2», Elixir.Enum.«any?/2», Elixir.Enum.«-map/2-lists^map/1-/2», Elixir.Enum.«predicate_list/3»,
    Lynx.Except.tryWith_ok, Lynx.Except.tryWith_error, Lynx.Except.andAlso, Erlang.erlang.«/=/2», Erlang.erlang.«==/2»,
    Elixir.AshStrangler.Eval.«-eval/2-fun-5-/1», Elixir.AshStrangler.Eval.«-eval/2-fun-6-/1»,
    Elixir.AshStrangler.Eval.«-eval/2-fun-4-/3», Elixir.AshStrangler.Scalar.eval_lit _ _ _ h1l, Elixir.AshStrangler.Scalar.eval_lit _ _ _ h2l,
    hL, hln, el, c1, c2, Erlang.erlang.«is_function/2», Erlang.erlang.«not/1»]

theorem eval_in_nil (d : Nat) (L m1 m2 ctx : Term) (hL : L ≠ Term.atom "nil")
    (el : Elixir.AshStrangler.Eval.«eval/2» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 13)) L ctx = .ok (Term.atom "nil")) :
    Elixir.AshStrangler.Eval.«eval/2» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 14)) (cmpC "in" L (Term.list [m1, m2])) ctx = .ok (Term.atom "nil") := by
  simp [Elixir.AshStrangler.Scalar.eval_succ_s, Elixir.AshStrangler.Eval.«eval/2», Lynx.Dispatcher.step, Lynx.Term.getMapKeys, cmpC, hL, el]


theorem ren_fwd_agree_in (d : Nat) (x m1 m2 : Term) (hx : Elixir.AshStrangler.Scalar.Sc x)
    (hm1 : Elixir.AshStrangler.Scalar.Sc m1) (hm1n : m1 ≠ Term.atom "nil")
    (hm2 : Elixir.AshStrangler.Scalar.Sc m2) (hm2n : m2 ≠ Term.atom "nil") :
    ∃ r, Elixir.AshStrangler.Eval.«forward/3» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 14)) (renLf (cmpC "in" (refT "c") (Term.list [m1, m2]))) (Term.map [(Term.atom "c", x)]) (Term.list [Term.tuple #[Term.atom "now", Term.integer 0]]) = .ok r ∧
      Elixir.AshStrangler.Eval.«forward/3» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 14)) (renLf (cmpC "in" (refR "c") (Term.list [m1, m2]))) (Term.map [(Term.atom "c", x)]) (Term.list [Term.tuple #[Term.atom "now", Term.integer 0]]) = .ok r := by
  have hp := Elixir.AshStrangler.Scalar.plain_of_sc hx
  have hl1 := Elixir.AshStrangler.Scalar.lit_of_sc hm1
  have hl2 := Elixir.AshStrangler.Scalar.lit_of_sc hm2
  by_cases hxn : x = Term.atom "nil"
  · subst hxn
    refine ⟨Term.atom "nil", ?_, ?_⟩
    · rw [ren_fwd_eval d _ _ (by simp [cmpC]) hp, eval_in_nil d _ m1 m2 _ (by simp [refT]) (ref_eval_T d _ hp)]
    · rw [ren_fwd_eval d _ _ (by simp [cmpC]) hp, eval_in_nil d _ m1 m2 _ (by simp [refR]) (ref_eval_R d _ hp)]
  · obtain ⟨s1, b1, c1, t1, -, -, -, -⟩ := Elixir.AshStrangler.Scalar.cmp_uni x m1 hx hxn hm1
    obtain ⟨s2, b2, c2, t2, -, -, -, -⟩ := Elixir.AshStrangler.Scalar.cmp_uni x m2 hx hxn hm2
    refine ⟨Term.atom (if s1 = "true" ∨ s2 = "true" then "true" else if s1 = "nil" ∨ s2 = "nil" then "nil" else "false"), ?_, ?_⟩
    · rw [ren_fwd_eval d _ _ (by simp [cmpC]) hp, eval_in_core d _ m1 m2 _ x (by simp [refT]) hxn (ref_eval_T d x hp) hl1 hl2 s1 s2 t1 t2 c1 c2]
    · rw [ren_fwd_eval d _ _ (by simp [cmpC]) hp, eval_in_core d _ m1 m2 _ x (by simp [refR]) hxn (ref_eval_R d x hp) hl1 hl2 s1 s2 t1 t2 c1 c2]


theorem ren_agree_cmp (d : Nat) (op : String) (hop : op = "==" ∨ op = "!=") (x m : Term)
    (hx : Elixir.AshStrangler.Scalar.Sc x) (hm : Elixir.AshStrangler.Scalar.Sc m) (hmn : m ≠ Term.atom "nil") :
    ∃ r, Elixir.AshStrangler.Laws.TranslateBackwardTest.«orig/4» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 14)) renL (Term.atom op) m (Term.map [(Term.atom "c", x)]) = .ok r ∧
      Elixir.AshStrangler.Laws.TranslateBackwardTest.«rewritten/4» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 14)) renL (Term.atom op) m (Term.map [(Term.atom "c", x)]) = .ok r := by
  simp [Elixir.AshStrangler.Laws.TranslateBackwardTest.«orig/4», Elixir.AshStrangler.Laws.TranslateBackwardTest.«rewritten/4», Elixir.AshStrangler.Laws.TranslateBackwardTest.«cmp/3», Lynx.Except.tryWith_ok, ren_fwdkey, ren_update, ren_is_map, plan_ren1 d op hop m hm hmn]
  simpa using ren_fwd_agree_cmp d op hop x m hx hm hmn

theorem ren_agree_in (d : Nat) (x m1 m2 : Term) (hx : Elixir.AshStrangler.Scalar.Sc x)
    (hm1 : Elixir.AshStrangler.Scalar.Sc m1) (hm1n : m1 ≠ Term.atom "nil")
    (hm2 : Elixir.AshStrangler.Scalar.Sc m2) (hm2n : m2 ≠ Term.atom "nil") :
    ∃ r, Elixir.AshStrangler.Laws.TranslateBackwardTest.«orig/4» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 14)) renL (Term.atom "in") (Term.list [m1, m2]) (Term.map [(Term.atom "c", x)]) = .ok r ∧
      Elixir.AshStrangler.Laws.TranslateBackwardTest.«rewritten/4» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 14)) renL (Term.atom "in") (Term.list [m1, m2]) (Term.map [(Term.atom "c", x)]) = .ok r := by
  simp only [Elixir.AshStrangler.Laws.TranslateBackwardTest.«orig/4», Elixir.AshStrangler.Laws.TranslateBackwardTest.«rewritten/4»]
  simp only [plan_ren2 d m1 m2 hm1 hm1n hm2 hm2n]
  simp [Elixir.AshStrangler.Laws.TranslateBackwardTest.«cmp/3», ren_fwdkey, ren_update, ren_is_map, Lynx.Except.tryWith_ok]
  simpa using ren_fwd_agree_in d x m1 m2 hx hm1 hm1n hm2 hm2n


theorem known_of_T (x : Term) (h : Elixir.AshStrangler.Laws.TranslateBackwardTest.«known?/1» x = .ok Lynx.Term.true) :
    Elixir.AshStrangler.Scalar.Sc x ∧ x ≠ Term.atom "nil" := by
  unfold Elixir.AshStrangler.Laws.TranslateBackwardTest.«known?/1» at h
  obtain ⟨h1, h2⟩ := Elixir.AshStrangler.LensRT.andAlso_true _ _ h
  exact ⟨Elixir.AshStrangler.Scalar.sc_of _ h1, Elixir.AshStrangler.Scalar.ne_nil_of _ h2⟩

end Elixir.AshStrangler.TranslateRT

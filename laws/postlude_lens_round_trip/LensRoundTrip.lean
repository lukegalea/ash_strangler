-- SPDX-FileCopyrightText: 2026 Luke Galea
--
-- SPDX-License-Identifier: MIT

module
public import Lynx
public import Elixir.AshStrangler.Eval
public import Elixir.AshStrangler.Lens
public import Erlang.program
@[expose] public section

set_option maxHeartbeats 8000000
set_option maxRecDepth 200000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Elixir.AshStrangler.LensRT

open Lynx Lynx.Term

theorem eval_succ (d : Nat) (E ctx : Term) :
    Elixir.AshStrangler.Eval.«eval/2» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 1)) E ctx
      = Elixir.AshStrangler.Eval.«eval/2» (Lynx.Dispatcher.step Erlang.program.fun_table
          (some (Lynx.Dispatcher.ofTable Erlang.program.fun_table d))) E ctx := rfl

theorem arith_mul (a b : Int) : Elixir.AshStrangler.Eval.«arithmetic/3» (Term.atom "*") (Term.integer a) (Term.integer b) = .ok (Term.integer (a * b)) := by
  simp [Elixir.AshStrangler.Eval.«arithmetic/3», Erlang.erlang.«is_map/1», Erlang.erlang.«is_integer/1», Erlang.erlang.«*/2», Lynx.Except.guard, Lynx.Except.andAlso, Lynx.Except.orElse, Lynx.Except.tryWith_ok, Erlang.erlang.«=:=/2»]

theorem arith_add (a b : Int) : Elixir.AshStrangler.Eval.«arithmetic/3» (Term.atom "+") (Term.integer a) (Term.integer b) = .ok (Term.integer (a + b)) := by
  simp [Elixir.AshStrangler.Eval.«arithmetic/3», Erlang.erlang.«is_map/1», Erlang.erlang.«is_integer/1», Erlang.erlang.«+/2», Lynx.Except.guard, Lynx.Except.andAlso, Lynx.Except.orElse, Lynx.Except.tryWith_ok, Erlang.erlang.«=:=/2»]

theorem arith_sub (a b : Int) : Elixir.AshStrangler.Eval.«arithmetic/3» (Term.atom "-") (Term.integer a) (Term.integer b) = .ok (Term.integer (a - b)) := by
  simp [Elixir.AshStrangler.Eval.«arithmetic/3», Erlang.erlang.«is_map/1», Erlang.erlang.«is_integer/1», Erlang.erlang.«-/2», Lynx.Except.guard, Lynx.Except.andAlso, Lynx.Except.orElse, Lynx.Except.tryWith_ok, Erlang.erlang.«=:=/2»]

theorem arith_div (a b : Int) (hb : b ≠ 0) : Elixir.AshStrangler.Eval.«arithmetic/3» (Term.atom "/") (Term.integer a) (Term.integer b) = .ok (Term.integer (a.tdiv b)) := by
  simp [Elixir.AshStrangler.Eval.«arithmetic/3», Erlang.erlang.«is_map/1», Erlang.erlang.«is_integer/1», hb, Lynx.Except.guard, Lynx.Except.andAlso, Lynx.Except.orElse, Lynx.Except.tryWith_ok, Erlang.erlang.«=:=/2»]

theorem arith_nl (op b : Term) : Elixir.AshStrangler.Eval.«arithmetic/3» op (Term.atom "nil") b = .ok (Term.atom "nil") := by
  simp [Elixir.AshStrangler.Eval.«arithmetic/3»]

def optsT : Term := list [tuple #[atom "now", integer 0]]
def optsP (P : Term) : Term := list [tuple #[atom "now", integer 0], tuple #[atom "prior", P]]

def refT (n : String) : Term := Term.map
  [(atom "__struct__", atom "Elixir.Ash.Query.Ref"), (atom "bare?", atom "nil"),
   (atom "combinations?", atom "false"), (atom "input?", atom "nil"),
   (atom "simple_equality?", atom "nil"), (atom "attribute", atom n),
   (atom "relationship_path", Term.nil), (atom "resource", atom "nil")]

def notT (e : Term) : Term := Term.map
  [(atom "__struct__", atom "Elixir.Ash.Query.Not"), (atom "expression", e)]

def callT (name : String) (args : Term) (op : String) : Term := Term.map
  [(atom "__struct__", atom "Elixir.Ash.Query.Call"), (atom "name", atom name), (atom "args", args),
   (atom "operator?", atom op), (atom "relationship_path", Term.nil)]

def renEntry : Term := Term.map [(Term.atom "__spark_metadata__", Term.atom "nil"), (Term.atom "__struct__", Term.atom "Elixir.AshStrangler.Map"), (Term.atom "attribute", Term.atom "a"), (Term.atom "because", Term.atom "nil"), (Term.atom "from", Term.atom "c"), (Term.atom "read_only?", Term.atom "false"), (Term.atom "zone", Term.atom "nil")]
def renL : Term := Term.map [(Term.atom "__struct__", Term.atom "Elixir.AshStrangler.Lens"), (Term.atom "opaque?", Term.atom "false"), (Term.atom "read_only?", Term.atom "false"), (Term.atom "subtypes", Term.nil), (Term.atom "attribute", Term.atom "a"), (Term.atom "entry", renEntry), (Term.atom "combinator", Term.atom "rename"), (Term.atom "forward", (refT "c")), (Term.atom "writes", Term.cons (Term.tuple #[atom "c", (refT "a")]) Term.nil), (Term.atom "invertible", Term.atom "yes"), (Term.atom "type", Term.atom "identity"), (Term.atom "because", Term.atom "nil"), (Term.atom "sources", Term.cons (Term.tuple #[Term.nil, atom "c"]) Term.nil)]
def negEntry : Term := Term.map [(Term.atom "__spark_metadata__", Term.atom "nil"), (Term.atom "__struct__", Term.atom "Elixir.AshStrangler.Negate"), (Term.atom "attribute", Term.atom "a"), (Term.atom "because", Term.atom "nil"), (Term.atom "from", Term.atom "c"), (Term.atom "read_only?", Term.atom "false")]
def negL : Term := Term.map [(Term.atom "__struct__", Term.atom "Elixir.AshStrangler.Lens"), (Term.atom "opaque?", Term.atom "false"), (Term.atom "read_only?", Term.atom "false"), (Term.atom "subtypes", Term.nil), (Term.atom "attribute", Term.atom "a"), (Term.atom "entry", negEntry), (Term.atom "combinator", Term.atom "negate"), (Term.atom "forward", notT (refT "c")), (Term.atom "writes", Term.cons (Term.tuple #[atom "c", notT (refT "a")]) Term.nil), (Term.atom "invertible", Term.atom "yes"), (Term.atom "type", Term.atom "transformation"), (Term.atom "because", Term.atom "nil"), (Term.atom "sources", Term.cons (Term.tuple #[Term.nil, atom "c"]) Term.nil)]
def affEntry (m k : Int) : Term := Term.map [(Term.atom "__struct__", Term.atom "Elixir.AshStrangler.Affine"), (Term.atom "__spark_metadata__", Term.atom "nil"), (Term.atom "because", Term.atom "nil"), (Term.atom "read_only?", Term.atom "false"), (Term.atom "attribute", Term.atom "a"), (Term.atom "from", Term.atom "c"), (Term.atom "multiply", Term.integer m), (Term.atom "add", Term.integer k)]
def affL (m k : Int) : Term := Term.map [(Term.atom "__struct__", Term.atom "Elixir.AshStrangler.Lens"), (Term.atom "opaque?", Term.atom "false"), (Term.atom "read_only?", Term.atom "false"), (Term.atom "subtypes", Term.nil), (Term.atom "attribute", Term.atom "a"), (Term.atom "entry", affEntry m k), (Term.atom "combinator", Term.atom "affine"), (Term.atom "forward", callT "+" (Term.list [callT "*" (Term.list [refT "c", Term.integer m]) "true", Term.integer k]) "true"), (Term.atom "writes", Term.cons (Term.tuple #[atom "c", callT "/" (Term.list [callT "-" (Term.list [refT "a", Term.integer k]) "true", Term.integer m]) "true"]) Term.nil), (Term.atom "invertible", Term.atom "yes"), (Term.atom "type", Term.atom "transformation"), (Term.atom "because", Term.atom "nil"), (Term.atom "sources", Term.cons (Term.tuple #[Term.nil, atom "c"]) Term.nil)]
def scT (n : String) (p1 p2 : Term × Term) : Term := Term.map
  [(atom "__struct__", atom "Elixir.Ash.Query.Call"), (atom "name", atom "strangler_case"),
   (atom "args", Term.cons (refT n) (Term.cons (Term.cons (Term.tuple #[p1.1, p1.2]) (Term.cons (Term.tuple #[p2.1, p2.2]) Term.nil)) (Term.cons (atom "none") Term.nil))),
   (atom "operator?", atom "false"), (atom "relationship_path", Term.nil)]
def decEntry (l1 l2 m1 m2 : Int) : Term := Term.map [(Term.atom "__struct__", Term.atom "Elixir.AshStrangler.Decode"), (Term.atom "__spark_metadata__", Term.atom "nil"), (Term.atom "because", Term.atom "nil"), (Term.atom "read_only?", Term.atom "false"), (Term.atom "attribute", Term.atom "a"), (Term.atom "from", Term.atom "c"), (Term.atom "values", Term.list [Term.tuple #[Term.integer l1, Term.integer m1], Term.tuple #[Term.integer l2, Term.integer m2]])]
def decL (l1 l2 m1 m2 : Int) : Term := Term.map [(Term.atom "__struct__", Term.atom "Elixir.AshStrangler.Lens"), (Term.atom "opaque?", Term.atom "false"), (Term.atom "read_only?", Term.atom "false"), (Term.atom "attribute", Term.atom "a"), (Term.atom "entry", decEntry l1 l2 m1 m2), (Term.atom "combinator", Term.atom "decode"), (Term.atom "forward", scT "c" (integer l1, integer m1) (integer l2, integer m2)), (Term.atom "writes", Term.cons (Term.tuple #[atom "c", scT "a" (integer m1, integer l1) (integer m2, integer l2)]) Term.nil), (Term.atom "invertible", Term.atom "yes"), (Term.atom "type", Term.atom "transformation"), (Term.atom "subtypes", Term.cons (atom "conditional") Term.nil), (Term.atom "because", Term.atom "nil"), (Term.atom "sources", Term.cons (Term.tuple #[Term.nil, atom "c"]) Term.nil)]

theorem ren_lens_eq :
    Elixir.AshStrangler.Lens.«rename_lens/1» (Term.map [(Term.atom "__spark_metadata__", Term.atom "nil"), (Term.atom "__struct__", Term.atom "Elixir.AshStrangler.Map"), (Term.atom "attribute", Term.atom "a"), (Term.atom "because", Term.atom "nil"), (Term.atom "from", Term.atom "c"), (Term.atom "read_only?", Term.atom "false"), (Term.atom "zone", Term.atom "nil")]) = .ok renL := by
  simp (config := {maxSteps := 600000}) [Elixir.AshStrangler.Lens.«negate_lens/1», Elixir.AshStrangler.Lens.«rename_lens/1», Elixir.AshStrangler.Lens.«affine_lens/1», Elixir.AshStrangler.Lens.«decode_lens/2», Elixir.AshStrangler.Lens.«map_lens_struct/7», Elixir.AshStrangler.Lens.«classify/1», Elixir.AshStrangler.Lens.«not_expr/1», Elixir.AshStrangler.Lens.«call/3», Elixir.AshStrangler.Lens.«column_ref/1», Elixir.AshStrangler.Lens.«attr_ref/1», Lynx.Term.getMapKeys, Lynx.Term.list, renEntry, renL, negEntry, negL, affEntry, affL, decEntry, decL, scT, refT, notT, callT, Elixir.Enum.«map/2», Elixir.Enum.«-map/2-lists^map/1-/2», Elixir.AshStrangler.Lens.«-decode_lens/2-fun-0-/1», Elixir.AshStrangler.Lens.«-decode_lens/2-fun-1-/1», Elixir.AshStrangler.Lens.«call/2», Erlang.erlang.«is_function/2», Lynx.Except.tryWith_ok]

theorem neg_lens_eq :
    Elixir.AshStrangler.Lens.«negate_lens/1» (Term.map [(Term.atom "__spark_metadata__", Term.atom "nil"), (Term.atom "__struct__", Term.atom "Elixir.AshStrangler.Negate"), (Term.atom "attribute", Term.atom "a"), (Term.atom "because", Term.atom "nil"), (Term.atom "from", Term.atom "c"), (Term.atom "read_only?", Term.atom "false")]) = .ok negL := by
  simp (config := {maxSteps := 600000}) [Elixir.AshStrangler.Lens.«negate_lens/1», Elixir.AshStrangler.Lens.«rename_lens/1», Elixir.AshStrangler.Lens.«affine_lens/1», Elixir.AshStrangler.Lens.«decode_lens/2», Elixir.AshStrangler.Lens.«map_lens_struct/7», Elixir.AshStrangler.Lens.«classify/1», Elixir.AshStrangler.Lens.«not_expr/1», Elixir.AshStrangler.Lens.«call/3», Elixir.AshStrangler.Lens.«column_ref/1», Elixir.AshStrangler.Lens.«attr_ref/1», Lynx.Term.getMapKeys, Lynx.Term.list, renEntry, renL, negEntry, negL, affEntry, affL, decEntry, decL, scT, refT, notT, callT, Elixir.Enum.«map/2», Elixir.Enum.«-map/2-lists^map/1-/2», Elixir.AshStrangler.Lens.«-decode_lens/2-fun-0-/1», Elixir.AshStrangler.Lens.«-decode_lens/2-fun-1-/1», Elixir.AshStrangler.Lens.«call/2», Erlang.erlang.«is_function/2», Lynx.Except.tryWith_ok]

theorem aff_lens_eq (m k : Int) :
    Elixir.AshStrangler.Lens.«affine_lens/1» (Term.map [(Term.atom "__struct__", Term.atom "Elixir.AshStrangler.Affine"), (Term.atom "__spark_metadata__", Term.atom "nil"), (Term.atom "because", Term.atom "nil"), (Term.atom "read_only?", Term.atom "false"), (Term.atom "attribute", Term.atom "a"), (Term.atom "from", Term.atom "c"), (Term.atom "multiply", Term.integer m), (Term.atom "add", Term.integer k)]) = .ok (affL m k) := by
  simp (config := {maxSteps := 600000}) [Elixir.AshStrangler.Lens.«negate_lens/1», Elixir.AshStrangler.Lens.«rename_lens/1», Elixir.AshStrangler.Lens.«affine_lens/1», Elixir.AshStrangler.Lens.«decode_lens/2», Elixir.AshStrangler.Lens.«map_lens_struct/7», Elixir.AshStrangler.Lens.«classify/1», Elixir.AshStrangler.Lens.«not_expr/1», Elixir.AshStrangler.Lens.«call/3», Elixir.AshStrangler.Lens.«column_ref/1», Elixir.AshStrangler.Lens.«attr_ref/1», Lynx.Term.getMapKeys, Lynx.Term.list, renEntry, renL, negEntry, negL, affEntry, affL, decEntry, decL, scT, refT, notT, callT, Elixir.Enum.«map/2», Elixir.Enum.«-map/2-lists^map/1-/2», Elixir.AshStrangler.Lens.«-decode_lens/2-fun-0-/1», Elixir.AshStrangler.Lens.«-decode_lens/2-fun-1-/1», Elixir.AshStrangler.Lens.«call/2», Erlang.erlang.«is_function/2», Lynx.Except.tryWith_ok]

theorem dec_lens_eq (d : Nat) (l1 l2 m1 m2 : Int) :
    Elixir.AshStrangler.Lens.«decode_lens/2» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 12)) (Term.map [(Term.atom "__struct__", Term.atom "Elixir.AshStrangler.Decode"), (Term.atom "__spark_metadata__", Term.atom "nil"), (Term.atom "because", Term.atom "nil"), (Term.atom "read_only?", Term.atom "false"), (Term.atom "attribute", Term.atom "a"), (Term.atom "from", Term.atom "c"), (Term.atom "values", Term.list [Term.tuple #[Term.integer l1, Term.integer m1], Term.tuple #[Term.integer l2, Term.integer m2]])]) (Term.list [Term.tuple #[Term.integer l1, Term.integer m1], Term.tuple #[Term.integer l2, Term.integer m2]]) = .ok (decL l1 l2 m1 m2) := by
  simp (config := {maxSteps := 600000}) [Elixir.AshStrangler.Lens.«negate_lens/1», Elixir.AshStrangler.Lens.«rename_lens/1», Elixir.AshStrangler.Lens.«affine_lens/1», Elixir.AshStrangler.Lens.«decode_lens/2», Elixir.AshStrangler.Lens.«map_lens_struct/7», Elixir.AshStrangler.Lens.«classify/1», Elixir.AshStrangler.Lens.«not_expr/1», Elixir.AshStrangler.Lens.«call/3», Elixir.AshStrangler.Lens.«column_ref/1», Elixir.AshStrangler.Lens.«attr_ref/1», Lynx.Term.getMapKeys, Lynx.Term.list, renEntry, renL, negEntry, negL, affEntry, affL, decEntry, decL, scT, refT, notT, callT, Elixir.Enum.«map/2», Elixir.Enum.«-map/2-lists^map/1-/2», Elixir.AshStrangler.Lens.«-decode_lens/2-fun-0-/1», Elixir.AshStrangler.Lens.«-decode_lens/2-fun-1-/1», Elixir.AshStrangler.Lens.«call/2», Erlang.erlang.«is_function/2», Lynx.Except.tryWith_ok]

theorem ren_fwd (d : Nat) (x : Term) (hx : (∃ n : Int, x = Term.integer n) ∨ x = Term.atom "nil") :
    Elixir.AshStrangler.Eval.«forward/3» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 12)) renL (Term.map [(Term.atom "c", x)]) optsT = .ok x := by
  rcases hx with ⟨n, rfl⟩ | rfl <;> simp (config := {maxSteps := 600000}) [renL, Elixir.AshStrangler.Lens.«negate_lens/1», Elixir.AshStrangler.Lens.«rename_lens/1», Elixir.AshStrangler.Lens.«affine_lens/1», Elixir.AshStrangler.Lens.«decode_lens/2», Elixir.AshStrangler.Lens.«map_lens_struct/7», Elixir.AshStrangler.Lens.«classify/1», Elixir.AshStrangler.Lens.«not_expr/1», Elixir.AshStrangler.Lens.«call/3», Elixir.AshStrangler.Lens.«column_ref/1», Elixir.AshStrangler.Lens.«attr_ref/1», Lynx.Term.getMapKeys,
    Elixir.AshStrangler.Eval.«forward/3», Elixir.AshStrangler.Eval.«put/3», Elixir.Enum.«find_value/2», Elixir.Enum.«find_value/3», Elixir.Keyword.«get_lazy/3», Elixir.Enum.«find_value_list/3», Elixir.AshStrangler.Eval.«context/2», Erlang.erlang.«is_function/2», Erlang.erlang.«is_atom/1», Erlang.erlang.«is_list/1», Erlang.erlang.«=:=/2», Erlang.lists.«keyfind/3», Lynx.Except.andAlso, Lynx.Except.orElse,
    eval_succ, Elixir.AshStrangler.Eval.«eval/2», Lynx.Dispatcher.step, Elixir.AshStrangler.Eval.«not3/1», Erlang.erlang.«not/1»,
    Elixir.AshStrangler.Eval.«-forward/3-fun-0-/2», Elixir.AshStrangler.Eval.«-forward/3-fun-1-/2», Elixir.AshStrangler.Eval.«-put/3-fun-0-/2», Elixir.AshStrangler.Eval.«-put/3-fun-1-/2», Elixir.AshStrangler.Eval.«forbidden/2», Elixir.AshStrangler.Eval.«fetch!/2», Elixir.Keyword.«get/2», Elixir.Keyword.«get/3», Elixir.Enum.«map/2», Elixir.Enum.«-map/2-lists^map/1-/2», Lynx.Term.mapLookup, Lynx.Term.mapPut, Lynx.Except.tryWith_ok, Lynx.Except.tryWith_error, Erlang.maps.«find/2», Erlang.maps.«put/3», Elixir.Map.«get/2», Elixir.Map.«get/3», Erlang.erlang.«==/2», Erlang.erlang.«/=/2», arith_mul, arith_add, arith_sub, Elixir.AshStrangler.Eval.«-eval/2-fun-7-/3», Elixir.AshStrangler.Eval.«-eval/2-fun-8-/2», Elixir.AshStrangler.Eval.«-eval/2-fun-9-/2», Elixir.AshStrangler.Eval.«-eval/2-fun-4-/3», Elixir.AshStrangler.Eval.«compare/3», Elixir.AshStrangler.Eval.«normalize/1», Elixir.AshStrangler.Eval.«order/2», Elixir.Enum.«find_value/3», Elixir.Enum.«find_value_list/3», Lynx.Term.list, arith_mul, arith_add, arith_sub, arith_nl, Lynx.Term.list, scT, refT, notT, callT, optsT, optsP]

theorem ren_put (d : Nat) (opts v : Term) (hv : (∃ n : Int, v = Term.integer n) ∨ v = Term.atom "nil") (ho : opts = optsT ∨ ∃ P, opts = optsP P) :
    Elixir.AshStrangler.Eval.«put/3» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 12)) renL (Term.map [(Term.atom "a", v)]) opts = .ok (Term.tuple #[Term.atom "ok", Term.list [Term.tuple #[Term.atom "c", v]]]) := by
  rcases ho with rfl | ⟨P, rfl⟩ <;> rcases hv with ⟨n, rfl⟩ | rfl <;> simp (config := {maxSteps := 600000}) [renL, Elixir.AshStrangler.Lens.«negate_lens/1», Elixir.AshStrangler.Lens.«rename_lens/1», Elixir.AshStrangler.Lens.«affine_lens/1», Elixir.AshStrangler.Lens.«decode_lens/2», Elixir.AshStrangler.Lens.«map_lens_struct/7», Elixir.AshStrangler.Lens.«classify/1», Elixir.AshStrangler.Lens.«not_expr/1», Elixir.AshStrangler.Lens.«call/3», Elixir.AshStrangler.Lens.«column_ref/1», Elixir.AshStrangler.Lens.«attr_ref/1», Lynx.Term.getMapKeys,
    Elixir.AshStrangler.Eval.«forward/3», Elixir.AshStrangler.Eval.«put/3», Elixir.Enum.«find_value/2», Elixir.Enum.«find_value/3», Elixir.Keyword.«get_lazy/3», Elixir.Enum.«find_value_list/3», Elixir.AshStrangler.Eval.«context/2», Erlang.erlang.«is_function/2», Erlang.erlang.«is_atom/1», Erlang.erlang.«is_list/1», Erlang.erlang.«=:=/2», Erlang.lists.«keyfind/3», Lynx.Except.andAlso, Lynx.Except.orElse,
    eval_succ, Elixir.AshStrangler.Eval.«eval/2», Lynx.Dispatcher.step, Elixir.AshStrangler.Eval.«not3/1», Erlang.erlang.«not/1»,
    Elixir.AshStrangler.Eval.«-forward/3-fun-0-/2», Elixir.AshStrangler.Eval.«-forward/3-fun-1-/2», Elixir.AshStrangler.Eval.«-put/3-fun-0-/2», Elixir.AshStrangler.Eval.«-put/3-fun-1-/2», Elixir.AshStrangler.Eval.«forbidden/2», Elixir.AshStrangler.Eval.«fetch!/2», Elixir.Keyword.«get/2», Elixir.Keyword.«get/3», Elixir.Enum.«map/2», Elixir.Enum.«-map/2-lists^map/1-/2», Lynx.Term.mapLookup, Lynx.Term.mapPut, Lynx.Except.tryWith_ok, Lynx.Except.tryWith_error, Erlang.maps.«find/2», Erlang.maps.«put/3», Elixir.Map.«get/2», Elixir.Map.«get/3», Erlang.erlang.«==/2», Erlang.erlang.«/=/2», arith_mul, arith_add, arith_sub, Elixir.AshStrangler.Eval.«-eval/2-fun-7-/3», Elixir.AshStrangler.Eval.«-eval/2-fun-8-/2», Elixir.AshStrangler.Eval.«-eval/2-fun-9-/2», Elixir.AshStrangler.Eval.«-eval/2-fun-4-/3», Elixir.AshStrangler.Eval.«compare/3», Elixir.AshStrangler.Eval.«normalize/1», Elixir.AshStrangler.Eval.«order/2», Elixir.Enum.«find_value/3», Elixir.Enum.«find_value_list/3», Lynx.Term.list, arith_mul, arith_add, arith_sub, arith_nl, Lynx.Term.list, scT, refT, notT, callT, optsT, optsP]

def not3S (a : String) : String :=
  if a = "true" then "false" else if a = "false" then "true" else "nil"

theorem neg_fwd (d : Nat) (x : String) (hx : x = "true" ∨ x = "false" ∨ x = "nil") :
    Elixir.AshStrangler.Eval.«forward/3» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 12)) negL (Term.map [(Term.atom "c", Term.atom x)]) optsT = .ok (Term.atom (not3S x)) := by
  rcases hx with rfl | rfl | rfl <;> simp (config := {maxSteps := 600000}) [negL, not3S, Elixir.AshStrangler.Lens.«negate_lens/1», Elixir.AshStrangler.Lens.«rename_lens/1», Elixir.AshStrangler.Lens.«affine_lens/1», Elixir.AshStrangler.Lens.«decode_lens/2», Elixir.AshStrangler.Lens.«map_lens_struct/7», Elixir.AshStrangler.Lens.«classify/1», Elixir.AshStrangler.Lens.«not_expr/1», Elixir.AshStrangler.Lens.«call/3», Elixir.AshStrangler.Lens.«column_ref/1», Elixir.AshStrangler.Lens.«attr_ref/1», Lynx.Term.getMapKeys,
    Elixir.AshStrangler.Eval.«forward/3», Elixir.AshStrangler.Eval.«put/3», Elixir.Enum.«find_value/2», Elixir.Enum.«find_value/3», Elixir.Keyword.«get_lazy/3», Elixir.Enum.«find_value_list/3», Elixir.AshStrangler.Eval.«context/2», Erlang.erlang.«is_function/2», Erlang.erlang.«is_atom/1», Erlang.erlang.«is_list/1», Erlang.erlang.«=:=/2», Erlang.lists.«keyfind/3», Lynx.Except.andAlso, Lynx.Except.orElse,
    eval_succ, Elixir.AshStrangler.Eval.«eval/2», Lynx.Dispatcher.step, Elixir.AshStrangler.Eval.«not3/1», Erlang.erlang.«not/1»,
    Elixir.AshStrangler.Eval.«-forward/3-fun-0-/2», Elixir.AshStrangler.Eval.«-forward/3-fun-1-/2», Elixir.AshStrangler.Eval.«-put/3-fun-0-/2», Elixir.AshStrangler.Eval.«-put/3-fun-1-/2», Elixir.AshStrangler.Eval.«forbidden/2», Elixir.AshStrangler.Eval.«fetch!/2», Elixir.Keyword.«get/2», Elixir.Keyword.«get/3», Elixir.Enum.«map/2», Elixir.Enum.«-map/2-lists^map/1-/2», Lynx.Term.mapLookup, Lynx.Term.mapPut, Lynx.Except.tryWith_ok, Lynx.Except.tryWith_error, Erlang.maps.«find/2», Erlang.maps.«put/3», Elixir.Map.«get/2», Elixir.Map.«get/3», Erlang.erlang.«==/2», Erlang.erlang.«/=/2», arith_mul, arith_add, arith_sub, Elixir.AshStrangler.Eval.«-eval/2-fun-7-/3», Elixir.AshStrangler.Eval.«-eval/2-fun-8-/2», Elixir.AshStrangler.Eval.«-eval/2-fun-9-/2», Elixir.AshStrangler.Eval.«-eval/2-fun-4-/3», Elixir.AshStrangler.Eval.«compare/3», Elixir.AshStrangler.Eval.«normalize/1», Elixir.AshStrangler.Eval.«order/2», Elixir.Enum.«find_value/3», Elixir.Enum.«find_value_list/3», Lynx.Term.list, arith_mul, arith_add, arith_sub, arith_nl, Lynx.Term.list, scT, refT, notT, callT, optsT, optsP]

theorem neg_put (d : Nat) (opts : Term) (v : String) (hv : v = "true" ∨ v = "false" ∨ v = "nil") (ho : opts = optsT ∨ ∃ P, opts = optsP P) :
    Elixir.AshStrangler.Eval.«put/3» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 12)) negL (Term.map [(Term.atom "a", Term.atom v)]) opts = .ok (Term.tuple #[Term.atom "ok", Term.list [Term.tuple #[Term.atom "c", Term.atom (not3S v)]]]) := by
  rcases ho with rfl | ⟨P, rfl⟩ <;> rcases hv with rfl | rfl | rfl <;> simp (config := {maxSteps := 600000}) [negL, not3S, Elixir.AshStrangler.Lens.«negate_lens/1», Elixir.AshStrangler.Lens.«rename_lens/1», Elixir.AshStrangler.Lens.«affine_lens/1», Elixir.AshStrangler.Lens.«decode_lens/2», Elixir.AshStrangler.Lens.«map_lens_struct/7», Elixir.AshStrangler.Lens.«classify/1», Elixir.AshStrangler.Lens.«not_expr/1», Elixir.AshStrangler.Lens.«call/3», Elixir.AshStrangler.Lens.«column_ref/1», Elixir.AshStrangler.Lens.«attr_ref/1», Lynx.Term.getMapKeys,
    Elixir.AshStrangler.Eval.«forward/3», Elixir.AshStrangler.Eval.«put/3», Elixir.Enum.«find_value/2», Elixir.Enum.«find_value/3», Elixir.Keyword.«get_lazy/3», Elixir.Enum.«find_value_list/3», Elixir.AshStrangler.Eval.«context/2», Erlang.erlang.«is_function/2», Erlang.erlang.«is_atom/1», Erlang.erlang.«is_list/1», Erlang.erlang.«=:=/2», Erlang.lists.«keyfind/3», Lynx.Except.andAlso, Lynx.Except.orElse,
    eval_succ, Elixir.AshStrangler.Eval.«eval/2», Lynx.Dispatcher.step, Elixir.AshStrangler.Eval.«not3/1», Erlang.erlang.«not/1»,
    Elixir.AshStrangler.Eval.«-forward/3-fun-0-/2», Elixir.AshStrangler.Eval.«-forward/3-fun-1-/2», Elixir.AshStrangler.Eval.«-put/3-fun-0-/2», Elixir.AshStrangler.Eval.«-put/3-fun-1-/2», Elixir.AshStrangler.Eval.«forbidden/2», Elixir.AshStrangler.Eval.«fetch!/2», Elixir.Keyword.«get/2», Elixir.Keyword.«get/3», Elixir.Enum.«map/2», Elixir.Enum.«-map/2-lists^map/1-/2», Lynx.Term.mapLookup, Lynx.Term.mapPut, Lynx.Except.tryWith_ok, Lynx.Except.tryWith_error, Erlang.maps.«find/2», Erlang.maps.«put/3», Elixir.Map.«get/2», Elixir.Map.«get/3», Erlang.erlang.«==/2», Erlang.erlang.«/=/2», arith_mul, arith_add, arith_sub, Elixir.AshStrangler.Eval.«-eval/2-fun-7-/3», Elixir.AshStrangler.Eval.«-eval/2-fun-8-/2», Elixir.AshStrangler.Eval.«-eval/2-fun-9-/2», Elixir.AshStrangler.Eval.«-eval/2-fun-4-/3», Elixir.AshStrangler.Eval.«compare/3», Elixir.AshStrangler.Eval.«normalize/1», Elixir.AshStrangler.Eval.«order/2», Elixir.Enum.«find_value/3», Elixir.Enum.«find_value_list/3», Lynx.Term.list, arith_mul, arith_add, arith_sub, arith_nl, Lynx.Term.list, scT, refT, notT, callT, optsT, optsP]

theorem aff_fwd (d : Nat) (m k : Int) (x : Term) (hx : (∃ n : Int, x = Term.integer n) ∨ x = Term.atom "nil") :
    Elixir.AshStrangler.Eval.«forward/3» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 12)) (affL m k) (Term.map [(Term.atom "c", x)]) optsT
      = .ok (match x with | Term.integer n => Term.integer (n * m + k) | _ => Term.atom "nil") := by
  rcases hx with ⟨n, rfl⟩ | rfl <;> simp (config := {maxSteps := 600000}) [affL, Elixir.AshStrangler.Lens.«negate_lens/1», Elixir.AshStrangler.Lens.«rename_lens/1», Elixir.AshStrangler.Lens.«affine_lens/1», Elixir.AshStrangler.Lens.«decode_lens/2», Elixir.AshStrangler.Lens.«map_lens_struct/7», Elixir.AshStrangler.Lens.«classify/1», Elixir.AshStrangler.Lens.«not_expr/1», Elixir.AshStrangler.Lens.«call/3», Elixir.AshStrangler.Lens.«column_ref/1», Elixir.AshStrangler.Lens.«attr_ref/1», Lynx.Term.getMapKeys,
    Elixir.AshStrangler.Eval.«forward/3», Elixir.AshStrangler.Eval.«put/3», Elixir.Enum.«find_value/2», Elixir.Enum.«find_value/3», Elixir.Keyword.«get_lazy/3», Elixir.Enum.«find_value_list/3», Elixir.AshStrangler.Eval.«context/2», Erlang.erlang.«is_function/2», Erlang.erlang.«is_atom/1», Erlang.erlang.«is_list/1», Erlang.erlang.«=:=/2», Erlang.lists.«keyfind/3», Lynx.Except.andAlso, Lynx.Except.orElse,
    eval_succ, Elixir.AshStrangler.Eval.«eval/2», Lynx.Dispatcher.step, Elixir.AshStrangler.Eval.«not3/1», Erlang.erlang.«not/1»,
    Elixir.AshStrangler.Eval.«-forward/3-fun-0-/2», Elixir.AshStrangler.Eval.«-forward/3-fun-1-/2», Elixir.AshStrangler.Eval.«-put/3-fun-0-/2», Elixir.AshStrangler.Eval.«-put/3-fun-1-/2», Elixir.AshStrangler.Eval.«forbidden/2», Elixir.AshStrangler.Eval.«fetch!/2», Elixir.Keyword.«get/2», Elixir.Keyword.«get/3», Elixir.Enum.«map/2», Elixir.Enum.«-map/2-lists^map/1-/2», Lynx.Term.mapLookup, Lynx.Term.mapPut, Lynx.Except.tryWith_ok, Lynx.Except.tryWith_error, Erlang.maps.«find/2», Erlang.maps.«put/3», Elixir.Map.«get/2», Elixir.Map.«get/3», Erlang.erlang.«==/2», Erlang.erlang.«/=/2», arith_mul, arith_add, arith_sub, Elixir.AshStrangler.Eval.«-eval/2-fun-7-/3», Elixir.AshStrangler.Eval.«-eval/2-fun-8-/2», Elixir.AshStrangler.Eval.«-eval/2-fun-9-/2», Elixir.AshStrangler.Eval.«-eval/2-fun-4-/3», Elixir.AshStrangler.Eval.«compare/3», Elixir.AshStrangler.Eval.«normalize/1», Elixir.AshStrangler.Eval.«order/2», Elixir.Enum.«find_value/3», Elixir.Enum.«find_value_list/3», Lynx.Term.list, arith_mul, arith_add, arith_sub, arith_nl, Lynx.Term.list, scT, refT, notT, callT, optsT, optsP]

theorem aff_put (d : Nat) (m k : Int) (hm : m ≠ 0) (opts v : Term) (hv : (∃ n : Int, v = Term.integer n) ∨ v = Term.atom "nil") (ho : opts = optsT ∨ ∃ P, opts = optsP P) :
    Elixir.AshStrangler.Eval.«put/3» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 12)) (affL m k) (Term.map [(Term.atom "a", v)]) opts
      = .ok (Term.tuple #[Term.atom "ok", Term.list [Term.tuple #[Term.atom "c", (match v with | Term.integer n => Term.integer ((n - k).tdiv m) | _ => Term.atom "nil")]]]) := by
  rcases ho with rfl | ⟨P, rfl⟩ <;> rcases hv with ⟨n, rfl⟩ | rfl <;> simp (config := {maxSteps := 600000}) [affL, Elixir.AshStrangler.Lens.«negate_lens/1», Elixir.AshStrangler.Lens.«rename_lens/1», Elixir.AshStrangler.Lens.«affine_lens/1», Elixir.AshStrangler.Lens.«decode_lens/2», Elixir.AshStrangler.Lens.«map_lens_struct/7», Elixir.AshStrangler.Lens.«classify/1», Elixir.AshStrangler.Lens.«not_expr/1», Elixir.AshStrangler.Lens.«call/3», Elixir.AshStrangler.Lens.«column_ref/1», Elixir.AshStrangler.Lens.«attr_ref/1», Lynx.Term.getMapKeys,
    Elixir.AshStrangler.Eval.«forward/3», Elixir.AshStrangler.Eval.«put/3», Elixir.Enum.«find_value/2», Elixir.Enum.«find_value/3», Elixir.Keyword.«get_lazy/3», Elixir.Enum.«find_value_list/3», Elixir.AshStrangler.Eval.«context/2», Erlang.erlang.«is_function/2», Erlang.erlang.«is_atom/1», Erlang.erlang.«is_list/1», Erlang.erlang.«=:=/2», Erlang.lists.«keyfind/3», Lynx.Except.andAlso, Lynx.Except.orElse,
    eval_succ, Elixir.AshStrangler.Eval.«eval/2», Lynx.Dispatcher.step, Elixir.AshStrangler.Eval.«not3/1», Erlang.erlang.«not/1»,
    Elixir.AshStrangler.Eval.«-forward/3-fun-0-/2», Elixir.AshStrangler.Eval.«-forward/3-fun-1-/2», Elixir.AshStrangler.Eval.«-put/3-fun-0-/2», Elixir.AshStrangler.Eval.«-put/3-fun-1-/2», Elixir.AshStrangler.Eval.«forbidden/2», Elixir.AshStrangler.Eval.«fetch!/2», Elixir.Keyword.«get/2», Elixir.Keyword.«get/3», Elixir.Enum.«map/2», Elixir.Enum.«-map/2-lists^map/1-/2», Lynx.Term.mapLookup, Lynx.Term.mapPut, Lynx.Except.tryWith_ok, Lynx.Except.tryWith_error, Erlang.maps.«find/2», Erlang.maps.«put/3», Elixir.Map.«get/2», Elixir.Map.«get/3», Erlang.erlang.«==/2», Erlang.erlang.«/=/2», arith_mul, arith_add, arith_sub, Elixir.AshStrangler.Eval.«-eval/2-fun-7-/3», Elixir.AshStrangler.Eval.«-eval/2-fun-8-/2», Elixir.AshStrangler.Eval.«-eval/2-fun-9-/2», Elixir.AshStrangler.Eval.«-eval/2-fun-4-/3», Elixir.AshStrangler.Eval.«compare/3», Elixir.AshStrangler.Eval.«normalize/1», Elixir.AshStrangler.Eval.«order/2», Elixir.Enum.«find_value/3», Elixir.Enum.«find_value_list/3», Lynx.Term.list, arith_mul, arith_add, arith_sub, arith_nl, Lynx.Term.list, scT, refT, notT, callT, optsT, optsP, arith_div _ _ hm]

theorem dec_fwd_l1 (d : Nat) (l1 l2 m1 m2 : Int)   :
    Elixir.AshStrangler.Eval.«forward/3» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 12)) (decL l1 l2 m1 m2) (Term.map [(Term.atom "c", Term.integer l1)]) optsT = .ok (Term.integer m1) := by
  simp (config := {maxSteps := 600000}) [decL, decEntry, Elixir.AshStrangler.Lens.«negate_lens/1», Elixir.AshStrangler.Lens.«rename_lens/1», Elixir.AshStrangler.Lens.«affine_lens/1», Elixir.AshStrangler.Lens.«decode_lens/2», Elixir.AshStrangler.Lens.«map_lens_struct/7», Elixir.AshStrangler.Lens.«classify/1», Elixir.AshStrangler.Lens.«not_expr/1», Elixir.AshStrangler.Lens.«call/3», Elixir.AshStrangler.Lens.«column_ref/1», Elixir.AshStrangler.Lens.«attr_ref/1», Lynx.Term.getMapKeys,
    Elixir.AshStrangler.Eval.«forward/3», Elixir.AshStrangler.Eval.«put/3», Elixir.Enum.«find_value/2», Elixir.Enum.«find_value/3», Elixir.Keyword.«get_lazy/3», Elixir.Enum.«find_value_list/3», Elixir.AshStrangler.Eval.«context/2», Erlang.erlang.«is_function/2», Erlang.erlang.«is_atom/1», Erlang.erlang.«is_list/1», Erlang.erlang.«=:=/2», Erlang.lists.«keyfind/3», Lynx.Except.andAlso, Lynx.Except.orElse,
    eval_succ, Elixir.AshStrangler.Eval.«eval/2», Lynx.Dispatcher.step, Elixir.AshStrangler.Eval.«not3/1», Erlang.erlang.«not/1»,
    Elixir.AshStrangler.Eval.«-forward/3-fun-0-/2», Elixir.AshStrangler.Eval.«-forward/3-fun-1-/2», Elixir.AshStrangler.Eval.«-put/3-fun-0-/2», Elixir.AshStrangler.Eval.«-put/3-fun-1-/2», Elixir.AshStrangler.Eval.«forbidden/2», Elixir.AshStrangler.Eval.«fetch!/2», Elixir.Keyword.«get/2», Elixir.Keyword.«get/3», Elixir.Enum.«map/2», Elixir.Enum.«-map/2-lists^map/1-/2», Lynx.Term.mapLookup, Lynx.Term.mapPut, Lynx.Except.tryWith_ok, Lynx.Except.tryWith_error, Erlang.maps.«find/2», Erlang.maps.«put/3», Elixir.Map.«get/2», Elixir.Map.«get/3», Erlang.erlang.«==/2», Erlang.erlang.«/=/2», arith_mul, arith_add, arith_sub, Elixir.AshStrangler.Eval.«-eval/2-fun-7-/3», Elixir.AshStrangler.Eval.«-eval/2-fun-8-/2», Elixir.AshStrangler.Eval.«-eval/2-fun-9-/2», Elixir.AshStrangler.Eval.«-eval/2-fun-4-/3», Elixir.AshStrangler.Eval.«compare/3», Elixir.AshStrangler.Eval.«normalize/1», Elixir.AshStrangler.Eval.«order/2», Elixir.Enum.«find_value/3», Elixir.Enum.«find_value_list/3», Lynx.Term.list, arith_mul, arith_add, arith_sub, arith_nl, Lynx.Term.list, scT, refT, notT, callT, optsT, optsP]

theorem dec_fwd_l2 (d : Nat) (l1 l2 m1 m2 : Int) (h1 : l1 ≠ l2)  :
    Elixir.AshStrangler.Eval.«forward/3» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 12)) (decL l1 l2 m1 m2) (Term.map [(Term.atom "c", Term.integer l2)]) optsT = .ok (Term.integer m2) := by
  (rcases Int.lt_or_gt_of_ne h1 with hlt | hlt <;> have a1 := Int.ne_of_lt hlt <;> have a2 := (Int.ne_of_lt hlt).symm <;> have a3 := Int.lt_asymm hlt <;> simp (config := {maxSteps := 600000}) [hlt, a1, a2, a3, decL, decEntry, Elixir.AshStrangler.Lens.«negate_lens/1», Elixir.AshStrangler.Lens.«rename_lens/1», Elixir.AshStrangler.Lens.«affine_lens/1», Elixir.AshStrangler.Lens.«decode_lens/2», Elixir.AshStrangler.Lens.«map_lens_struct/7», Elixir.AshStrangler.Lens.«classify/1», Elixir.AshStrangler.Lens.«not_expr/1», Elixir.AshStrangler.Lens.«call/3», Elixir.AshStrangler.Lens.«column_ref/1», Elixir.AshStrangler.Lens.«attr_ref/1», Lynx.Term.getMapKeys,
    Elixir.AshStrangler.Eval.«forward/3», Elixir.AshStrangler.Eval.«put/3», Elixir.Enum.«find_value/2», Elixir.Enum.«find_value/3», Elixir.Keyword.«get_lazy/3», Elixir.Enum.«find_value_list/3», Elixir.AshStrangler.Eval.«context/2», Erlang.erlang.«is_function/2», Erlang.erlang.«is_atom/1», Erlang.erlang.«is_list/1», Erlang.erlang.«=:=/2», Erlang.lists.«keyfind/3», Lynx.Except.andAlso, Lynx.Except.orElse,
    eval_succ, Elixir.AshStrangler.Eval.«eval/2», Lynx.Dispatcher.step, Elixir.AshStrangler.Eval.«not3/1», Erlang.erlang.«not/1»,
    Elixir.AshStrangler.Eval.«-forward/3-fun-0-/2», Elixir.AshStrangler.Eval.«-forward/3-fun-1-/2», Elixir.AshStrangler.Eval.«-put/3-fun-0-/2», Elixir.AshStrangler.Eval.«-put/3-fun-1-/2», Elixir.AshStrangler.Eval.«forbidden/2», Elixir.AshStrangler.Eval.«fetch!/2», Elixir.Keyword.«get/2», Elixir.Keyword.«get/3», Elixir.Enum.«map/2», Elixir.Enum.«-map/2-lists^map/1-/2», Lynx.Term.mapLookup, Lynx.Term.mapPut, Lynx.Except.tryWith_ok, Lynx.Except.tryWith_error, Erlang.maps.«find/2», Erlang.maps.«put/3», Elixir.Map.«get/2», Elixir.Map.«get/3», Erlang.erlang.«==/2», Erlang.erlang.«/=/2», arith_mul, arith_add, arith_sub, Elixir.AshStrangler.Eval.«-eval/2-fun-7-/3», Elixir.AshStrangler.Eval.«-eval/2-fun-8-/2», Elixir.AshStrangler.Eval.«-eval/2-fun-9-/2», Elixir.AshStrangler.Eval.«-eval/2-fun-4-/3», Elixir.AshStrangler.Eval.«compare/3», Elixir.AshStrangler.Eval.«normalize/1», Elixir.AshStrangler.Eval.«order/2», Elixir.Enum.«find_value/3», Elixir.Enum.«find_value_list/3», Lynx.Term.list, arith_mul, arith_add, arith_sub, arith_nl, Lynx.Term.list, scT, refT, notT, callT, optsT, optsP, h1, h1.symm])

theorem dec_fwd_nil (d : Nat) (l1 l2 m1 m2 : Int)   :
    Elixir.AshStrangler.Eval.«forward/3» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 12)) (decL l1 l2 m1 m2) (Term.map [(Term.atom "c", Term.atom "nil")]) optsT = .ok (Term.atom "nil") := by
  simp (config := {maxSteps := 600000}) [decL, decEntry, Elixir.AshStrangler.Lens.«negate_lens/1», Elixir.AshStrangler.Lens.«rename_lens/1», Elixir.AshStrangler.Lens.«affine_lens/1», Elixir.AshStrangler.Lens.«decode_lens/2», Elixir.AshStrangler.Lens.«map_lens_struct/7», Elixir.AshStrangler.Lens.«classify/1», Elixir.AshStrangler.Lens.«not_expr/1», Elixir.AshStrangler.Lens.«call/3», Elixir.AshStrangler.Lens.«column_ref/1», Elixir.AshStrangler.Lens.«attr_ref/1», Lynx.Term.getMapKeys,
    Elixir.AshStrangler.Eval.«forward/3», Elixir.AshStrangler.Eval.«put/3», Elixir.Enum.«find_value/2», Elixir.Enum.«find_value/3», Elixir.Keyword.«get_lazy/3», Elixir.Enum.«find_value_list/3», Elixir.AshStrangler.Eval.«context/2», Erlang.erlang.«is_function/2», Erlang.erlang.«is_atom/1», Erlang.erlang.«is_list/1», Erlang.erlang.«=:=/2», Erlang.lists.«keyfind/3», Lynx.Except.andAlso, Lynx.Except.orElse,
    eval_succ, Elixir.AshStrangler.Eval.«eval/2», Lynx.Dispatcher.step, Elixir.AshStrangler.Eval.«not3/1», Erlang.erlang.«not/1»,
    Elixir.AshStrangler.Eval.«-forward/3-fun-0-/2», Elixir.AshStrangler.Eval.«-forward/3-fun-1-/2», Elixir.AshStrangler.Eval.«-put/3-fun-0-/2», Elixir.AshStrangler.Eval.«-put/3-fun-1-/2», Elixir.AshStrangler.Eval.«forbidden/2», Elixir.AshStrangler.Eval.«fetch!/2», Elixir.Keyword.«get/2», Elixir.Keyword.«get/3», Elixir.Enum.«map/2», Elixir.Enum.«-map/2-lists^map/1-/2», Lynx.Term.mapLookup, Lynx.Term.mapPut, Lynx.Except.tryWith_ok, Lynx.Except.tryWith_error, Erlang.maps.«find/2», Erlang.maps.«put/3», Elixir.Map.«get/2», Elixir.Map.«get/3», Erlang.erlang.«==/2», Erlang.erlang.«/=/2», arith_mul, arith_add, arith_sub, Elixir.AshStrangler.Eval.«-eval/2-fun-7-/3», Elixir.AshStrangler.Eval.«-eval/2-fun-8-/2», Elixir.AshStrangler.Eval.«-eval/2-fun-9-/2», Elixir.AshStrangler.Eval.«-eval/2-fun-4-/3», Elixir.AshStrangler.Eval.«compare/3», Elixir.AshStrangler.Eval.«normalize/1», Elixir.AshStrangler.Eval.«order/2», Elixir.Enum.«find_value/3», Elixir.Enum.«find_value_list/3», Lynx.Term.list, arith_mul, arith_add, arith_sub, arith_nl, Lynx.Term.list, scT, refT, notT, callT, optsT, optsP]

theorem dec_put_m1 (d : Nat) (l1 l2 m1 m2 : Int)  (opts : Term) (ho : opts = optsT ∨ ∃ P, opts = optsP P) :
    Elixir.AshStrangler.Eval.«put/3» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 12)) (decL l1 l2 m1 m2) (Term.map [(Term.atom "a", Term.integer m1)]) opts = .ok (Term.tuple #[Term.atom "ok", Term.list [Term.tuple #[Term.atom "c", Term.integer l1]]]) := by
  rcases ho with rfl | ⟨P, rfl⟩ <;> simp (config := {maxSteps := 600000}) [decL, decEntry, Elixir.AshStrangler.Lens.«negate_lens/1», Elixir.AshStrangler.Lens.«rename_lens/1», Elixir.AshStrangler.Lens.«affine_lens/1», Elixir.AshStrangler.Lens.«decode_lens/2», Elixir.AshStrangler.Lens.«map_lens_struct/7», Elixir.AshStrangler.Lens.«classify/1», Elixir.AshStrangler.Lens.«not_expr/1», Elixir.AshStrangler.Lens.«call/3», Elixir.AshStrangler.Lens.«column_ref/1», Elixir.AshStrangler.Lens.«attr_ref/1», Lynx.Term.getMapKeys,
    Elixir.AshStrangler.Eval.«forward/3», Elixir.AshStrangler.Eval.«put/3», Elixir.Enum.«find_value/2», Elixir.Enum.«find_value/3», Elixir.Keyword.«get_lazy/3», Elixir.Enum.«find_value_list/3», Elixir.AshStrangler.Eval.«context/2», Erlang.erlang.«is_function/2», Erlang.erlang.«is_atom/1», Erlang.erlang.«is_list/1», Erlang.erlang.«=:=/2», Erlang.lists.«keyfind/3», Lynx.Except.andAlso, Lynx.Except.orElse,
    eval_succ, Elixir.AshStrangler.Eval.«eval/2», Lynx.Dispatcher.step, Elixir.AshStrangler.Eval.«not3/1», Erlang.erlang.«not/1»,
    Elixir.AshStrangler.Eval.«-forward/3-fun-0-/2», Elixir.AshStrangler.Eval.«-forward/3-fun-1-/2», Elixir.AshStrangler.Eval.«-put/3-fun-0-/2», Elixir.AshStrangler.Eval.«-put/3-fun-1-/2», Elixir.AshStrangler.Eval.«forbidden/2», Elixir.AshStrangler.Eval.«fetch!/2», Elixir.Keyword.«get/2», Elixir.Keyword.«get/3», Elixir.Enum.«map/2», Elixir.Enum.«-map/2-lists^map/1-/2», Lynx.Term.mapLookup, Lynx.Term.mapPut, Lynx.Except.tryWith_ok, Lynx.Except.tryWith_error, Erlang.maps.«find/2», Erlang.maps.«put/3», Elixir.Map.«get/2», Elixir.Map.«get/3», Erlang.erlang.«==/2», Erlang.erlang.«/=/2», arith_mul, arith_add, arith_sub, Elixir.AshStrangler.Eval.«-eval/2-fun-7-/3», Elixir.AshStrangler.Eval.«-eval/2-fun-8-/2», Elixir.AshStrangler.Eval.«-eval/2-fun-9-/2», Elixir.AshStrangler.Eval.«-eval/2-fun-4-/3», Elixir.AshStrangler.Eval.«compare/3», Elixir.AshStrangler.Eval.«normalize/1», Elixir.AshStrangler.Eval.«order/2», Elixir.Enum.«find_value/3», Elixir.Enum.«find_value_list/3», Lynx.Term.list, arith_mul, arith_add, arith_sub, arith_nl, Lynx.Term.list, scT, refT, notT, callT, optsT, optsP]

theorem dec_put_m2 (d : Nat) (l1 l2 m1 m2 : Int) (h2 : m1 ≠ m2) (opts : Term) (ho : opts = optsT ∨ ∃ P, opts = optsP P) :
    Elixir.AshStrangler.Eval.«put/3» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 12)) (decL l1 l2 m1 m2) (Term.map [(Term.atom "a", Term.integer m2)]) opts = .ok (Term.tuple #[Term.atom "ok", Term.list [Term.tuple #[Term.atom "c", Term.integer l2]]]) := by
  rcases ho with rfl | ⟨P, rfl⟩ <;> (rcases Int.lt_or_gt_of_ne h2 with hlt | hlt <;> have a1 := Int.ne_of_lt hlt <;> have a2 := (Int.ne_of_lt hlt).symm <;> have a3 := Int.lt_asymm hlt <;> simp (config := {maxSteps := 600000}) [hlt, a1, a2, a3, decL, decEntry, Elixir.AshStrangler.Lens.«negate_lens/1», Elixir.AshStrangler.Lens.«rename_lens/1», Elixir.AshStrangler.Lens.«affine_lens/1», Elixir.AshStrangler.Lens.«decode_lens/2», Elixir.AshStrangler.Lens.«map_lens_struct/7», Elixir.AshStrangler.Lens.«classify/1», Elixir.AshStrangler.Lens.«not_expr/1», Elixir.AshStrangler.Lens.«call/3», Elixir.AshStrangler.Lens.«column_ref/1», Elixir.AshStrangler.Lens.«attr_ref/1», Lynx.Term.getMapKeys,
    Elixir.AshStrangler.Eval.«forward/3», Elixir.AshStrangler.Eval.«put/3», Elixir.Enum.«find_value/2», Elixir.Enum.«find_value/3», Elixir.Keyword.«get_lazy/3», Elixir.Enum.«find_value_list/3», Elixir.AshStrangler.Eval.«context/2», Erlang.erlang.«is_function/2», Erlang.erlang.«is_atom/1», Erlang.erlang.«is_list/1», Erlang.erlang.«=:=/2», Erlang.lists.«keyfind/3», Lynx.Except.andAlso, Lynx.Except.orElse,
    eval_succ, Elixir.AshStrangler.Eval.«eval/2», Lynx.Dispatcher.step, Elixir.AshStrangler.Eval.«not3/1», Erlang.erlang.«not/1»,
    Elixir.AshStrangler.Eval.«-forward/3-fun-0-/2», Elixir.AshStrangler.Eval.«-forward/3-fun-1-/2», Elixir.AshStrangler.Eval.«-put/3-fun-0-/2», Elixir.AshStrangler.Eval.«-put/3-fun-1-/2», Elixir.AshStrangler.Eval.«forbidden/2», Elixir.AshStrangler.Eval.«fetch!/2», Elixir.Keyword.«get/2», Elixir.Keyword.«get/3», Elixir.Enum.«map/2», Elixir.Enum.«-map/2-lists^map/1-/2», Lynx.Term.mapLookup, Lynx.Term.mapPut, Lynx.Except.tryWith_ok, Lynx.Except.tryWith_error, Erlang.maps.«find/2», Erlang.maps.«put/3», Elixir.Map.«get/2», Elixir.Map.«get/3», Erlang.erlang.«==/2», Erlang.erlang.«/=/2», arith_mul, arith_add, arith_sub, Elixir.AshStrangler.Eval.«-eval/2-fun-7-/3», Elixir.AshStrangler.Eval.«-eval/2-fun-8-/2», Elixir.AshStrangler.Eval.«-eval/2-fun-9-/2», Elixir.AshStrangler.Eval.«-eval/2-fun-4-/3», Elixir.AshStrangler.Eval.«compare/3», Elixir.AshStrangler.Eval.«normalize/1», Elixir.AshStrangler.Eval.«order/2», Elixir.Enum.«find_value/3», Elixir.Enum.«find_value_list/3», Lynx.Term.list, arith_mul, arith_add, arith_sub, arith_nl, Lynx.Term.list, scT, refT, notT, callT, optsT, optsP, h2, h2.symm])

theorem dec_put_nil (d : Nat) (l1 l2 m1 m2 : Int)  (opts : Term) (ho : opts = optsT ∨ ∃ P, opts = optsP P) :
    Elixir.AshStrangler.Eval.«put/3» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 12)) (decL l1 l2 m1 m2) (Term.map [(Term.atom "a", Term.atom "nil")]) opts = .ok (Term.tuple #[Term.atom "ok", Term.list [Term.tuple #[Term.atom "c", Term.atom "nil"]]]) := by
  rcases ho with rfl | ⟨P, rfl⟩ <;> simp (config := {maxSteps := 600000}) [decL, decEntry, Elixir.AshStrangler.Lens.«negate_lens/1», Elixir.AshStrangler.Lens.«rename_lens/1», Elixir.AshStrangler.Lens.«affine_lens/1», Elixir.AshStrangler.Lens.«decode_lens/2», Elixir.AshStrangler.Lens.«map_lens_struct/7», Elixir.AshStrangler.Lens.«classify/1», Elixir.AshStrangler.Lens.«not_expr/1», Elixir.AshStrangler.Lens.«call/3», Elixir.AshStrangler.Lens.«column_ref/1», Elixir.AshStrangler.Lens.«attr_ref/1», Lynx.Term.getMapKeys,
    Elixir.AshStrangler.Eval.«forward/3», Elixir.AshStrangler.Eval.«put/3», Elixir.Enum.«find_value/2», Elixir.Enum.«find_value/3», Elixir.Keyword.«get_lazy/3», Elixir.Enum.«find_value_list/3», Elixir.AshStrangler.Eval.«context/2», Erlang.erlang.«is_function/2», Erlang.erlang.«is_atom/1», Erlang.erlang.«is_list/1», Erlang.erlang.«=:=/2», Erlang.lists.«keyfind/3», Lynx.Except.andAlso, Lynx.Except.orElse,
    eval_succ, Elixir.AshStrangler.Eval.«eval/2», Lynx.Dispatcher.step, Elixir.AshStrangler.Eval.«not3/1», Erlang.erlang.«not/1»,
    Elixir.AshStrangler.Eval.«-forward/3-fun-0-/2», Elixir.AshStrangler.Eval.«-forward/3-fun-1-/2», Elixir.AshStrangler.Eval.«-put/3-fun-0-/2», Elixir.AshStrangler.Eval.«-put/3-fun-1-/2», Elixir.AshStrangler.Eval.«forbidden/2», Elixir.AshStrangler.Eval.«fetch!/2», Elixir.Keyword.«get/2», Elixir.Keyword.«get/3», Elixir.Enum.«map/2», Elixir.Enum.«-map/2-lists^map/1-/2», Lynx.Term.mapLookup, Lynx.Term.mapPut, Lynx.Except.tryWith_ok, Lynx.Except.tryWith_error, Erlang.maps.«find/2», Erlang.maps.«put/3», Elixir.Map.«get/2», Elixir.Map.«get/3», Erlang.erlang.«==/2», Erlang.erlang.«/=/2», arith_mul, arith_add, arith_sub, Elixir.AshStrangler.Eval.«-eval/2-fun-7-/3», Elixir.AshStrangler.Eval.«-eval/2-fun-8-/2», Elixir.AshStrangler.Eval.«-eval/2-fun-9-/2», Elixir.AshStrangler.Eval.«-eval/2-fun-4-/3», Elixir.AshStrangler.Eval.«compare/3», Elixir.AshStrangler.Eval.«normalize/1», Elixir.AshStrangler.Eval.«order/2», Elixir.Enum.«find_value/3», Elixir.Enum.«find_value_list/3», Lynx.Term.list, arith_mul, arith_add, arith_sub, arith_nl, Lynx.Term.list, scT, refT, notT, callT, optsT, optsP]

theorem andAlso_true (l r : Except Lynx.Exception Lynx.Term)
    (h : Lynx.Except.andAlso l r = .ok Lynx.Term.true) : l = .ok Lynx.Term.true ∧ r = .ok Lynx.Term.true := by
  cases l with
  | error e => simp [Lynx.Except.andAlso, bind, Except.bind] at h
  | ok v =>
    simp only [Lynx.Except.andAlso, bind, Except.bind] at h
    split at h <;> simp_all [Lynx.Term.true]

theorem orElse_true (l r : Except Lynx.Exception Lynx.Term)
    (h : Lynx.Except.orElse l r = .ok Lynx.Term.true) :
    l = .ok Lynx.Term.true ∨ (l = .ok Lynx.Term.false ∧ r = .ok Lynx.Term.true) := by
  cases l with
  | error e => simp [Lynx.Except.orElse, bind, Except.bind] at h
  | ok v =>
    simp only [Lynx.Except.orElse, bind, Except.bind] at h
    split at h <;> simp_all [Lynx.Term.true, Lynx.Term.false]

theorem isint_of (x : Term) (h : Erlang.erlang.«is_integer/1» x = .ok Lynx.Term.true) :
    ∃ n : Int, x = Term.integer n := by
  cases x <;> simp [Erlang.erlang.«is_integer/1», Lynx.Term.true, Lynx.Term.false] at h ⊢

theorem intnil_of (x : Term)
    (h : Lynx.Except.orElse (Erlang.erlang.«is_integer/1» x) (Erlang.erlang.«==/2» x (Term.atom "nil"))
      = .ok Lynx.Term.true) :
    (∃ n : Int, x = Term.integer n) ∨ x = Term.atom "nil" := by
  rcases orElse_true _ _ h with h1 | ⟨_, h2⟩
  · exact Or.inl (isint_of x h1)
  · right
    cases x <;> simp [Erlang.erlang.«==/2», Lynx.Term.true] at h2 ⊢ <;> first | (refine Classical.byContradiction fun hc => ?_; simp_all; done) | (simp_all; done) | skip

theorem tri_of (x : Term)
    (h : Lynx.Except.orElse (Except.ok (Lynx.Term.isMember x [Term.atom "true", Term.atom "false"]))
      (Erlang.erlang.«==/2» x (Term.atom "nil")) = .ok Lynx.Term.true) :
    ∃ s : String, x = Term.atom s ∧ (s = "true" ∨ s = "false" ∨ s = "nil") := by
  rcases orElse_true _ _ h with h1 | ⟨_, h2⟩
  · cases x <;> simp [Lynx.Term.isMember, Lynx.Term.true] at h1 ⊢ <;> first | (refine Classical.byContradiction fun hc => ?_; simp_all; done) | (simp_all; done) | skip
  · cases x <;> simp [Erlang.erlang.«==/2», Lynx.Term.true] at h2 ⊢ <;> first | (simp_all; done) | skip

theorem ne_of (a b : Int) (h : Erlang.erlang.«/=/2» (Term.integer a) (Term.integer b) = .ok Lynx.Term.true) : a ≠ b := by
  intro hab
  subst hab
  simp [Erlang.erlang.«/=/2», Lynx.Term.true] at h

theorem seq_of (x : Term) (a : Int) (h : Erlang.erlang.«=:=/2» x (Term.integer a) = .ok Lynx.Term.true) :
    x = Term.integer a := by
  cases x <;> simp [Erlang.erlang.«=:=/2», Lynx.Term.true] at h ⊢ <;> first | (refine Classical.byContradiction fun hc => ?_; simp_all; done) | (simp_all; done) | skip

theorem dec3_of (x : Term) (a b : Int)
    (h : Lynx.Except.orElse (Lynx.Except.orElse (Erlang.erlang.«=:=/2» x (Term.integer a))
        (Erlang.erlang.«=:=/2» x (Term.integer b))) (Erlang.erlang.«==/2» x (Term.atom "nil")) = .ok Lynx.Term.true) :
    x = Term.integer a ∨ x = Term.integer b ∨ x = Term.atom "nil" := by
  rcases orElse_true _ _ h with h1 | ⟨_, h2⟩
  · rcases orElse_true _ _ h1 with h3 | ⟨_, h4⟩
    · exact Or.inl (seq_of x a h3)
    · exact Or.inr (Or.inl (seq_of x b h4))
  · right; right
    cases x <;> simp [Erlang.erlang.«==/2», Lynx.Term.true] at h2 ⊢ <;> first | (refine Classical.byContradiction fun hc => ?_; simp_all; done) | (simp_all; done) | skip

theorem aff_v_of (v : Term) (k m : Int)
    (h : Lynx.Except.orElse (Erlang.erlang.«==/2» v (Term.atom "nil"))
      (Lynx.Except.andAlso (Erlang.erlang.«is_integer/1» v) (do
        let _7 ← Erlang.erlang.«-/2» v (Term.integer k)
        let _8 ← Erlang.erlang.«rem/2» _7 (Term.integer m)
        Erlang.erlang.«==/2» _8 (Term.integer 0))) = .ok Lynx.Term.true) :
    v = Term.atom "nil" ∨ ∃ n : Int, v = Term.integer n ∧ m ∣ n - k := by
  rcases orElse_true _ _ h with h1 | ⟨_, h2⟩
  · left
    cases v <;> simp [Erlang.erlang.«==/2», Lynx.Term.true] at h1 ⊢ <;> first | (refine Classical.byContradiction fun hc => ?_; simp_all; done) | (simp_all; done) | skip
  · obtain ⟨hi, hr⟩ := andAlso_true _ _ h2
    obtain ⟨n, rfl⟩ := isint_of _ hi
    right
    refine ⟨n, rfl, ?_⟩
    by_cases hm : m = 0
    · subst hm
      simp [Erlang.erlang.«-/2», Erlang.erlang.«rem/2»] at hr
    · simp [Erlang.erlang.«-/2», Erlang.erlang.«rem/2», hm, Erlang.erlang.«==/2», Lynx.Term.true] at hr
      all_goals first | exact Int.dvd_of_tmod_eq_zero (by simpa using hr) | skip

theorem chain3_of (A B C : Except Lynx.Exception Lynx.Term)
    (h : (do
      let a ← A
      let b ← (match a with
        | Lynx.Term.atom "false" => pure (Lynx.Term.atom "false")
        | Lynx.Term.atom "true" => B
        | c => Except.error (Lynx.Exception.error (Lynx.Term.tuple #[Lynx.Term.atom "case_clause", c])))
      (match b with
        | Lynx.Term.atom "false" => pure (Lynx.Term.atom "false")
        | Lynx.Term.atom "true" => C
        | c => Except.error (Lynx.Exception.error (Lynx.Term.tuple #[Lynx.Term.atom "case_clause", c]))) : Except Lynx.Exception Lynx.Term)
      = .ok Lynx.Term.true) : A = .ok Lynx.Term.true ∧ B = .ok Lynx.Term.true ∧ C = .ok Lynx.Term.true := by
  cases A with
  | error e => simp [bind, Except.bind] at h
  | ok a =>
    cases a <;> try (simp [bind, Except.bind] at h; done)
    rename_i s
    by_cases h1 : s = "true"
    · subst h1
      simp only [bind, Except.bind] at h
      cases B with
      | error e => simp at h
      | ok b =>
        cases b <;> try (simp at h; done)
        rename_i t
        by_cases h2 : t = "true"
        · subst h2
          simp at h
          simp [Lynx.Term.true, h]
        · by_cases h3 : t = "false"
          · subst h3; simp at h
          · simp [h2, h3] at h
    · by_cases h3 : s = "false"
      · subst h3; simp at h
      · simp [h1, h3] at h

theorem ren_classify : Elixir.AshStrangler.Lens.«classify/1» renL = .ok (Term.tuple #[Term.atom "identity", Term.list [Term.tuple #[Term.atom "invertible", Term.atom "yes"]]]) := by
  simp [Elixir.AshStrangler.Lens.«classify/1», renL, Lynx.Term.getMapKeys, Lynx.Term.list]

theorem neg_classify : Elixir.AshStrangler.Lens.«classify/1» negL = .ok (Term.tuple #[Term.atom "transformation", Term.list [Term.tuple #[Term.atom "invertible", Term.atom "yes"]]]) := by
  simp [Elixir.AshStrangler.Lens.«classify/1», negL, Lynx.Term.getMapKeys, Lynx.Term.list]

theorem aff_classify (m k : Int) : Elixir.AshStrangler.Lens.«classify/1» (affL m k) = .ok (Term.tuple #[Term.atom "transformation", Term.list [Term.tuple #[Term.atom "invertible", Term.atom "yes"]]]) := by
  simp [Elixir.AshStrangler.Lens.«classify/1», affL, Lynx.Term.getMapKeys, Lynx.Term.list]

theorem dec_classify (l1 l2 m1 m2 : Int) : Elixir.AshStrangler.Lens.«classify/1» (decL l1 l2 m1 m2) = .ok (Term.tuple #[Term.atom "transformation", Term.list [Term.tuple #[Term.atom "invertible", Term.atom "yes"]]]) := by
  simp [Elixir.AshStrangler.Lens.«classify/1», decL, Lynx.Term.getMapKeys, Lynx.Term.list]

theorem ren_put0 (d : Nat) (v : Term) (hv : (∃ n : Int, v = Term.integer n) ∨ v = Term.atom "nil") :
    Elixir.AshStrangler.Eval.«put/3» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 12)) renL (Term.map [(Term.atom "a", v)]) (Term.list [Term.tuple #[Term.atom "now", Term.integer 0]]) = .ok (Term.tuple #[Term.atom "ok", Term.list [Term.tuple #[Term.atom "c", v]]]) :=
  ren_put d _ v hv (Or.inl rfl)

theorem ren_putP (d : Nat) (v : Term) (hv : (∃ n : Int, v = Term.integer n) ∨ v = Term.atom "nil") (P : Term) :
    Elixir.AshStrangler.Eval.«put/3» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 12)) renL (Term.map [(Term.atom "a", v)]) (Term.list [Term.tuple #[Term.atom "now", Term.integer 0], Term.tuple #[Term.atom "prior", P]]) = .ok (Term.tuple #[Term.atom "ok", Term.list [Term.tuple #[Term.atom "c", v]]]) :=
  ren_put d _ v hv (Or.inr ⟨P, rfl⟩)

theorem neg_put0 (d : Nat) (v : String) (hv : v = "true" ∨ v = "false" ∨ v = "nil") :
    Elixir.AshStrangler.Eval.«put/3» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 12)) negL (Term.map [(Term.atom "a", Term.atom v)]) (Term.list [Term.tuple #[Term.atom "now", Term.integer 0]]) = .ok (Term.tuple #[Term.atom "ok", Term.list [Term.tuple #[Term.atom "c", Term.atom (not3S v)]]]) :=
  neg_put d _ v hv (Or.inl rfl)

theorem neg_putP (d : Nat) (v : String) (hv : v = "true" ∨ v = "false" ∨ v = "nil") (P : Term) :
    Elixir.AshStrangler.Eval.«put/3» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 12)) negL (Term.map [(Term.atom "a", Term.atom v)]) (Term.list [Term.tuple #[Term.atom "now", Term.integer 0], Term.tuple #[Term.atom "prior", P]]) = .ok (Term.tuple #[Term.atom "ok", Term.list [Term.tuple #[Term.atom "c", Term.atom (not3S v)]]]) :=
  neg_put d _ v hv (Or.inr ⟨P, rfl⟩)

theorem aff_put0 (d : Nat) (m k : Int) (hm : m ≠ 0) (v : Term) (hv : (∃ n : Int, v = Term.integer n) ∨ v = Term.atom "nil") :
    Elixir.AshStrangler.Eval.«put/3» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 12)) (affL m k) (Term.map [(Term.atom "a", v)]) (Term.list [Term.tuple #[Term.atom "now", Term.integer 0]]) = .ok (Term.tuple #[Term.atom "ok", Term.list [Term.tuple #[Term.atom "c", (match v with | Term.integer n => Term.integer ((n - k).tdiv m) | _ => Term.atom "nil")]]]) :=
  aff_put d m k hm _ v hv (Or.inl rfl)

theorem aff_putP (d : Nat) (m k : Int) (hm : m ≠ 0) (v : Term) (hv : (∃ n : Int, v = Term.integer n) ∨ v = Term.atom "nil") (P : Term) :
    Elixir.AshStrangler.Eval.«put/3» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 12)) (affL m k) (Term.map [(Term.atom "a", v)]) (Term.list [Term.tuple #[Term.atom "now", Term.integer 0], Term.tuple #[Term.atom "prior", P]]) = .ok (Term.tuple #[Term.atom "ok", Term.list [Term.tuple #[Term.atom "c", (match v with | Term.integer n => Term.integer ((n - k).tdiv m) | _ => Term.atom "nil")]]]) :=
  aff_put d m k hm _ v hv (Or.inr ⟨P, rfl⟩)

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

theorem ren_fwd0 (d : Nat) (x : Term) (hx : (∃ n : Int, x = Term.integer n) ∨ x = Term.atom "nil") :
    Elixir.AshStrangler.Eval.«forward/3» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 12)) renL (Term.map [(Term.atom "c", x)]) (Term.list [Term.tuple #[Term.atom "now", Term.integer 0]]) = .ok x :=
  ren_fwd d x hx

theorem neg_fwd0 (d : Nat) (x : String) (hx : x = "true" ∨ x = "false" ∨ x = "nil") :
    Elixir.AshStrangler.Eval.«forward/3» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 12)) negL (Term.map [(Term.atom "c", Term.atom x)]) (Term.list [Term.tuple #[Term.atom "now", Term.integer 0]]) = .ok (Term.atom (not3S x)) :=
  neg_fwd d x hx

theorem aff_fwd0 (d : Nat) (m k : Int) (x : Term) (hx : (∃ n : Int, x = Term.integer n) ∨ x = Term.atom "nil") :
    Elixir.AshStrangler.Eval.«forward/3» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 12)) (affL m k) (Term.map [(Term.atom "c", x)]) (Term.list [Term.tuple #[Term.atom "now", Term.integer 0]]) = .ok (match x with | Term.integer n => Term.integer (n * m + k) | _ => Term.atom "nil") :=
  aff_fwd d m k x hx

theorem dec_fwd_l10 (d : Nat) (l1 l2 m1 m2 : Int) :
    Elixir.AshStrangler.Eval.«forward/3» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 12)) (decL l1 l2 m1 m2) (Term.map [(Term.atom "c", Term.integer l1)]) (Term.list [Term.tuple #[Term.atom "now", Term.integer 0]]) = .ok (Term.integer m1) :=
  dec_fwd_l1 d l1 l2 m1 m2

theorem dec_fwd_l20 (d : Nat) (l1 l2 m1 m2 : Int) (h1 : l1 ≠ l2) :
    Elixir.AshStrangler.Eval.«forward/3» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 12)) (decL l1 l2 m1 m2) (Term.map [(Term.atom "c", Term.integer l2)]) (Term.list [Term.tuple #[Term.atom "now", Term.integer 0]]) = .ok (Term.integer m2) :=
  dec_fwd_l2 d l1 l2 m1 m2 h1

theorem dec_fwd_nil0 (d : Nat) (l1 l2 m1 m2 : Int) :
    Elixir.AshStrangler.Eval.«forward/3» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 12)) (decL l1 l2 m1 m2) (Term.map [(Term.atom "c", Term.atom "nil")]) (Term.list [Term.tuple #[Term.atom "now", Term.integer 0]]) = .ok (Term.atom "nil") :=
  dec_fwd_nil d l1 l2 m1 m2

theorem chain2_of (A C : Except Lynx.Exception Lynx.Term)
    (h : (do
      let a ← A
      (match a with
        | Lynx.Term.atom "false" => pure (Lynx.Term.atom "false")
        | Lynx.Term.atom "true" => C
        | c => Except.error (Lynx.Exception.error (Lynx.Term.tuple #[Lynx.Term.atom "case_clause", c]))) : Except Lynx.Exception Lynx.Term)
      = .ok Lynx.Term.true) : A = .ok Lynx.Term.true ∧ C = .ok Lynx.Term.true := by
  cases A with
  | error e => simp [bind, Except.bind] at h
  | ok a =>
    cases a <;> try (simp [bind, Except.bind] at h; done)
    rename_i s
    by_cases h1 : s = "true"
    · subst h1
      simp [bind, Except.bind, Lynx.Term.true] at h
      simp [Lynx.Term.true, h]
    · by_cases h3 : s = "false"
      · subst h3; simp [bind, Except.bind] at h
      · simp [bind, Except.bind, h1, h3] at h

end Elixir.AshStrangler.LensRT

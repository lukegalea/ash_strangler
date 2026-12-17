-- SPDX-FileCopyrightText: 2026 Luke Galea
--
-- SPDX-License-Identifier: MIT

module
public import Lynx
public import Elixir.AshStrangler.Eval
public import Erlang.program
@[expose] public section

set_option maxHeartbeats 8000000
set_option maxRecDepth 200000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Elixir.AshStrangler.EvalNull

open Lynx Lynx.Term


def lensT (E : Term) : Term := Term.map
  [(atom "__struct__", atom "Elixir.AshStrangler.Lens"), (atom "attribute", atom "nil"),
   (atom "because", atom "nil"), (atom "combinator", atom "nil"), (atom "entry", atom "nil"),
   (atom "invertible", atom "nil"), (atom "opaque?", atom "false"), (atom "read_only?", atom "false"),
   (atom "subtypes", Term.nil), (atom "type", atom "nil"), (atom "writes", atom "nil"),
   (atom "forward", E), (atom "sources", Term.nil)]

def optsT : Term := list [tuple #[atom "now", integer 0]]


def ctx0 : Term := Term.map
  [(atom "ref", Term.function Bool.false "Elixir.AshStrangler.Eval" "-forward/3-fun-1-" 1 #[Term.map []]),
   (atom "now", integer 0), (atom "prior", atom "nil")]

theorem fwd_eval (D : Lynx.Dispatcher) (E : Term) (hE : E ≠ Term.atom "nil") :
    Elixir.AshStrangler.Eval.«forward/3» D (lensT E) (Term.map []) optsT
      = Elixir.AshStrangler.Eval.«eval/2» D E ctx0 := by
  cases E <;> simp_all [Elixir.AshStrangler.Eval.«forward/3», Lynx.Term.getMapKeys, lensT, optsT, Elixir.Enum.«find_value/2», Elixir.Enum.«find_value/3», Elixir.Keyword.«get_lazy/3», Elixir.Enum.«find_value_list/3», Elixir.AshStrangler.Eval.«context/2», Erlang.erlang.«is_function/2», Erlang.erlang.«is_atom/1», Erlang.erlang.«is_list/1», Erlang.erlang.«=:=/2», Erlang.lists.«keyfind/3», Lynx.Except.andAlso, ctx0]


theorem eval_succ (d : Nat) (E ctx : Term) :
    Elixir.AshStrangler.Eval.«eval/2» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 1)) E ctx
      = Elixir.AshStrangler.Eval.«eval/2» (Lynx.Dispatcher.step Erlang.program.fun_table
          (some (Lynx.Dispatcher.ofTable Erlang.program.fun_table d))) E ctx := rfl

def beT (op : String) (l r : Term) : Term := Term.map
  [(atom "__struct__", atom "Elixir.Ash.Query.BooleanExpression"), (atom "op", atom op),
   (atom "left", l), (atom "right", r)]

def notT (e : Term) : Term := Term.map
  [(atom "__struct__", atom "Elixir.Ash.Query.Not"), (atom "expression", e)]

def and3S (a b : String) : String :=
  if a = "false" ∨ b = "false" then "false" else if a = "true" ∧ b = "true" then "true" else "nil"
def or3S (a b : String) : String :=
  if a = "true" ∨ b = "true" then "true" else if a = "false" ∧ b = "false" then "false" else "nil"
def not3S (a : String) : String :=
  if a = "true" then "false" else if a = "false" then "true" else "nil"

def Tri (a : String) : Prop := a = "true" ∨ a = "false" ∨ a = "nil"

theorem and_core (d : Nat) (a b : String) (ha : Tri a) (hb : Tri b) :
    Elixir.AshStrangler.Eval.«forward/3» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 3))
      (lensT (beT "and" (Term.atom a) (Term.atom b))) (Term.map []) optsT
      = .ok (Term.atom (and3S a b)) := by
  rw [fwd_eval _ _ (by simp [beT])]
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
  simp [eval_succ, Elixir.AshStrangler.Eval.«eval/2», Lynx.Dispatcher.step, Lynx.Term.getMapKeys, beT, ctx0,
    Elixir.AshStrangler.Eval.«and3/2», Elixir.AshStrangler.Eval.«-eval/2-fun-0-/2», and3S]

theorem or_core (d : Nat) (a b : String) (ha : Tri a) (hb : Tri b) :
    Elixir.AshStrangler.Eval.«forward/3» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 3))
      (lensT (beT "or" (Term.atom a) (Term.atom b))) (Term.map []) optsT
      = .ok (Term.atom (or3S a b)) := by
  rw [fwd_eval _ _ (by simp [beT])]
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
  simp [eval_succ, Elixir.AshStrangler.Eval.«eval/2», Lynx.Dispatcher.step, Lynx.Term.getMapKeys, beT, ctx0,
    Elixir.AshStrangler.Eval.«or3/2», Elixir.AshStrangler.Eval.«-eval/2-fun-1-/2», or3S]

theorem not_core (d : Nat) (a : String) (ha : Tri a) :
    Elixir.AshStrangler.Eval.«forward/3» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 2))
      (lensT (notT (Term.atom a))) (Term.map []) optsT
      = .ok (Term.atom (not3S a)) := by
  rw [fwd_eval _ _ (by simp [notT])]
  rcases ha with rfl | rfl | rfl <;>
  simp [eval_succ, Elixir.AshStrangler.Eval.«eval/2», Lynx.Dispatcher.step, Lynx.Term.getMapKeys, notT, ctx0,
    Elixir.AshStrangler.Eval.«not3/1», Erlang.erlang.«not/1», not3S]

def callT (name : String) (args : Term) : Term := Term.map
  [(atom "__struct__", atom "Elixir.Ash.Query.Call"), (atom "operator?", atom "false"),
   (atom "relationship_path", Term.nil), (atom "name", atom name), (atom "args", args)]

/-- The computed NULL operand, as the law's literal builds it: a constant struct, so its keys are sorted. -/
def nullX : Term := Term.map
  [(atom "__struct__", atom "Elixir.Ash.Query.Call"), (atom "args", Term.list [atom "nil", atom "nil"]),
   (atom "name", atom "||"), (atom "operator?", atom "false"), (atom "relationship_path", Term.nil)]


theorem cmp_null_core (d : Nat) (op : String) (hop : op = ">" ∨ op = ">=" ∨ op = "<" ∨ op = "<=") (n : Int) :
    Elixir.AshStrangler.Eval.«forward/3» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 3))
      (lensT (callT op (Term.list [Term.integer n, Term.atom "nil"]))) (Term.map []) optsT
      = .ok (Term.atom "nil") ∧
    Elixir.AshStrangler.Eval.«forward/3» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 3))
      (lensT (callT op (Term.list [Term.atom "nil", Term.integer n]))) (Term.map []) optsT
      = .ok (Term.atom "nil") := by
  rcases hop with rfl | rfl | rfl | rfl <;>
  refine ⟨?_, ?_⟩ <;>
  · rw [fwd_eval _ _ (by simp [callT])]
    simp [eval_succ, Elixir.AshStrangler.Eval.«eval/2», Lynx.Dispatcher.step, Lynx.Term.getMapKeys, callT, ctx0,
      Elixir.AshStrangler.Eval.«compare/3»]

theorem eq_null_core (d : Nat) (op : String) (hop : op = "==" ∨ op = "!=") (n : Int) :
    Elixir.AshStrangler.Eval.«forward/3» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 4))
      (lensT (callT op (Term.list [Term.integer n, nullX]))) (Term.map []) optsT
      = .ok (Term.atom "nil") ∧
    Elixir.AshStrangler.Eval.«forward/3» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 4))
      (lensT (callT op (Term.list [nullX, Term.integer n]))) (Term.map []) optsT
      = .ok (Term.atom "nil") := by
  rcases hop with rfl | rfl <;>
  refine ⟨?_, ?_⟩ <;>
  · rw [fwd_eval _ _ (by simp [callT])]
    simp [eval_succ, Elixir.AshStrangler.Eval.«eval/2», Lynx.Dispatcher.step, Lynx.Term.getMapKeys, callT, nullX, ctx0,
      Elixir.AshStrangler.Eval.«compare/3»]

theorem eq_lit_nil_int (d : Nat) (n : Int) :
    Elixir.AshStrangler.Eval.«forward/3» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 3))
      (lensT (callT "==" (Term.list [Term.integer n, Term.atom "nil"]))) (Term.map []) optsT
      = .ok (Term.atom "false") ∧
    Elixir.AshStrangler.Eval.«forward/3» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 3))
      (lensT (callT "!=" (Term.list [Term.integer n, Term.atom "nil"]))) (Term.map []) optsT
      = .ok (Term.atom "true") := by
  refine ⟨?_, ?_⟩ <;>
  · rw [fwd_eval _ _ (by simp [callT])]
    simp [eval_succ, Elixir.AshStrangler.Eval.«eval/2», Lynx.Dispatcher.step, Lynx.Term.getMapKeys, callT, ctx0,
      Erlang.erlang.«==/2», Erlang.erlang.«/=/2»]

theorem eq_lit_nil_nil (d : Nat) :
    Elixir.AshStrangler.Eval.«forward/3» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 3))
      (lensT (callT "==" (Term.list [Term.atom "nil", Term.atom "nil"]))) (Term.map []) optsT
      = .ok (Term.atom "true") ∧
    Elixir.AshStrangler.Eval.«forward/3» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 3))
      (lensT (callT "!=" (Term.list [Term.atom "nil", Term.atom "nil"]))) (Term.map []) optsT
      = .ok (Term.atom "false") := by
  refine ⟨?_, ?_⟩ <;>
  · rw [fwd_eval _ _ (by simp [callT])]
    simp [eval_succ, Elixir.AshStrangler.Eval.«eval/2», Lynx.Dispatcher.step, Lynx.Term.getMapKeys, callT, ctx0,
      Erlang.erlang.«==/2», Erlang.erlang.«/=/2»]

theorem coalesce_int (d : Nat) (n : Int) (r : Term)
    (hr : (∃ m : Int, r = Term.integer m) ∨ r = Term.atom "nil") :
    Elixir.AshStrangler.Eval.«forward/3» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 4))
      (lensT (callT "||" (Term.list [Term.integer n, r]))) (Term.map []) optsT
      = .ok (Term.integer n) := by
  rcases hr with ⟨m, rfl⟩ | rfl <;>
  · rw [fwd_eval _ _ (by simp [callT])]
    simp [eval_succ, Elixir.AshStrangler.Eval.«eval/2», Lynx.Dispatcher.step, Lynx.Term.getMapKeys, callT, ctx0,
    Elixir.Enum.«map/2», Elixir.Enum.«any?/2», Elixir.Enum.«-map/2-lists^map/1-/2», Elixir.Enum.«predicate_list/3»,
    Lynx.Except.tryWith_ok, Lynx.Except.tryWith_error, Lynx.Except.andAlso, Erlang.erlang.«/=/2», Erlang.erlang.«==/2»,
    Elixir.AshStrangler.Eval.«-eval/2-fun-5-/1», Elixir.AshStrangler.Eval.«-eval/2-fun-6-/1»]

theorem coalesce_nil (d : Nat) (r : Term)
    (hr : (∃ m : Int, r = Term.integer m) ∨ r = Term.atom "nil") :
    Elixir.AshStrangler.Eval.«forward/3» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 4))
      (lensT (callT "||" (Term.list [Term.atom "nil", r]))) (Term.map []) optsT
      = .ok r := by
  rcases hr with ⟨m, rfl⟩ | rfl <;>
  · rw [fwd_eval _ _ (by simp [callT])]
    simp [eval_succ, Elixir.AshStrangler.Eval.«eval/2», Lynx.Dispatcher.step, Lynx.Term.getMapKeys, callT, ctx0,
    Elixir.Enum.«map/2», Elixir.Enum.«any?/2», Elixir.Enum.«-map/2-lists^map/1-/2», Elixir.Enum.«predicate_list/3»,
    Lynx.Except.tryWith_ok, Lynx.Except.tryWith_error, Lynx.Except.andAlso, Erlang.erlang.«/=/2», Erlang.erlang.«==/2»,
    Elixir.AshStrangler.Eval.«-eval/2-fun-5-/1», Elixir.AshStrangler.Eval.«-eval/2-fun-6-/1»]

theorem if_core (d : Nat) (c : String) (hc : Tri c) (n m : Int) :
    Elixir.AshStrangler.Eval.«forward/3» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 4))
      (lensT (callT "if" (Term.list [Term.atom c, Term.list [Term.tuple #[Term.atom "do", Term.integer n],
        Term.tuple #[Term.atom "else", Term.integer m]]]))) (Term.map []) optsT
      = .ok (Term.integer (if c = "true" then n else m)) := by
  rcases hc with rfl | rfl | rfl <;>
  · rw [fwd_eval _ _ (by simp [callT])]
    simp [eval_succ, Elixir.AshStrangler.Eval.«eval/2», Lynx.Dispatcher.step, Lynx.Term.getMapKeys, callT, ctx0,
      Elixir.Keyword.«get/2», Elixir.Keyword.«get/3», Erlang.lists.«keyfind/3», Erlang.erlang.«==/2»]

theorem in_ii (d : Nat) (n m1 m2 : Int) :
    Elixir.AshStrangler.Eval.«forward/3» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 8))
      (lensT (callT "in" (Term.list [Term.integer n, Term.list [Term.integer m1, Term.integer m2]]))) (Term.map []) optsT
      = .ok (Term.atom (if n = m1 ∨ n = m2 then "true" else "false")) := by
  rw [fwd_eval _ _ (by simp [callT])]
  simp [eval_succ, Elixir.AshStrangler.Eval.«eval/2», Lynx.Dispatcher.step, Lynx.Term.getMapKeys, callT, ctx0,
    Elixir.Enum.«map/2», Elixir.Enum.«any?/2», Elixir.Enum.«-map/2-lists^map/1-/2», Elixir.Enum.«predicate_list/3»,
    Lynx.Except.tryWith_ok, Lynx.Except.tryWith_error, Lynx.Except.andAlso, Erlang.erlang.«/=/2», Erlang.erlang.«==/2»,
    Elixir.AshStrangler.Eval.«-eval/2-fun-5-/1», Elixir.AshStrangler.Eval.«-eval/2-fun-6-/1»,
    Elixir.AshStrangler.Eval.«-eval/2-fun-4-/3», Elixir.AshStrangler.Eval.«compare/3», Elixir.AshStrangler.Eval.«normalize/1»,
    Elixir.AshStrangler.Eval.«order/2», Erlang.erlang.«is_function/2», Erlang.erlang.«is_atom/1»]
  by_cases h1 : n = m1 <;> by_cases h2 : n = m2 <;> by_cases h3 : n < m1 <;> by_cases h4 : n < m2 <;>
    simp_all [Erlang.erlang.«not/1», Erlang.erlang.«/=/2», Erlang.erlang.«==/2»]

theorem in_nil (d : Nat) (v1 v2 : Term) :
    Elixir.AshStrangler.Eval.«forward/3» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 8))
      (lensT (callT "in" (Term.list [Term.atom "nil", Term.list [v1, v2]]))) (Term.map []) optsT
      = .ok (Term.atom "nil") := by
  rw [fwd_eval _ _ (by simp [callT])]
  simp [eval_succ, Elixir.AshStrangler.Eval.«eval/2», Lynx.Dispatcher.step, Lynx.Term.getMapKeys, callT, ctx0,
    Elixir.Enum.«map/2», Elixir.Enum.«any?/2», Elixir.Enum.«-map/2-lists^map/1-/2», Elixir.Enum.«predicate_list/3»,
    Lynx.Except.tryWith_ok, Lynx.Except.tryWith_error, Lynx.Except.andAlso, Erlang.erlang.«/=/2», Erlang.erlang.«==/2»,
    Elixir.AshStrangler.Eval.«-eval/2-fun-5-/1», Elixir.AshStrangler.Eval.«-eval/2-fun-6-/1»,
    Elixir.AshStrangler.Eval.«-eval/2-fun-4-/3», Elixir.AshStrangler.Eval.«compare/3», Elixir.AshStrangler.Eval.«normalize/1»,
    Elixir.AshStrangler.Eval.«order/2», Erlang.erlang.«is_function/2», Erlang.erlang.«is_atom/1»]

theorem in_in (d : Nat) (n m1 : Int) :
    Elixir.AshStrangler.Eval.«forward/3» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 8))
      (lensT (callT "in" (Term.list [Term.integer n, Term.list [Term.integer m1, Term.atom "nil"]]))) (Term.map []) optsT
      = .ok (Term.atom (if n = m1 then "true" else "nil")) := by
  rw [fwd_eval _ _ (by simp [callT])]
  simp [eval_succ, Elixir.AshStrangler.Eval.«eval/2», Lynx.Dispatcher.step, Lynx.Term.getMapKeys, callT, ctx0,
    Elixir.Enum.«map/2», Elixir.Enum.«any?/2», Elixir.Enum.«-map/2-lists^map/1-/2», Elixir.Enum.«predicate_list/3»,
    Lynx.Except.tryWith_ok, Lynx.Except.tryWith_error, Lynx.Except.andAlso, Erlang.erlang.«/=/2», Erlang.erlang.«==/2»,
    Elixir.AshStrangler.Eval.«-eval/2-fun-5-/1», Elixir.AshStrangler.Eval.«-eval/2-fun-6-/1»,
    Elixir.AshStrangler.Eval.«-eval/2-fun-4-/3», Elixir.AshStrangler.Eval.«compare/3», Elixir.AshStrangler.Eval.«normalize/1»,
    Elixir.AshStrangler.Eval.«order/2», Erlang.erlang.«is_function/2», Erlang.erlang.«is_atom/1»]
  by_cases h1 : n = m1 <;> by_cases h3 : n < m1 <;> simp_all [Erlang.erlang.«not/1», Erlang.erlang.«/=/2», Erlang.erlang.«==/2»]

theorem in_ni (d : Nat) (n m2 : Int) :
    Elixir.AshStrangler.Eval.«forward/3» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 8))
      (lensT (callT "in" (Term.list [Term.integer n, Term.list [Term.atom "nil", Term.integer m2]]))) (Term.map []) optsT
      = .ok (Term.atom (if n = m2 then "true" else "nil")) := by
  rw [fwd_eval _ _ (by simp [callT])]
  simp [eval_succ, Elixir.AshStrangler.Eval.«eval/2», Lynx.Dispatcher.step, Lynx.Term.getMapKeys, callT, ctx0,
    Elixir.Enum.«map/2», Elixir.Enum.«any?/2», Elixir.Enum.«-map/2-lists^map/1-/2», Elixir.Enum.«predicate_list/3»,
    Lynx.Except.tryWith_ok, Lynx.Except.tryWith_error, Lynx.Except.andAlso, Erlang.erlang.«/=/2», Erlang.erlang.«==/2»,
    Elixir.AshStrangler.Eval.«-eval/2-fun-5-/1», Elixir.AshStrangler.Eval.«-eval/2-fun-6-/1»,
    Elixir.AshStrangler.Eval.«-eval/2-fun-4-/3», Elixir.AshStrangler.Eval.«compare/3», Elixir.AshStrangler.Eval.«normalize/1»,
    Elixir.AshStrangler.Eval.«order/2», Erlang.erlang.«is_function/2», Erlang.erlang.«is_atom/1»]
  by_cases h1 : n = m2 <;> by_cases h3 : n < m2 <;> simp_all [Erlang.erlang.«not/1», Erlang.erlang.«/=/2», Erlang.erlang.«==/2»]

theorem in_nn (d : Nat) (n : Int) :
    Elixir.AshStrangler.Eval.«forward/3» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 8))
      (lensT (callT "in" (Term.list [Term.integer n, Term.list [Term.atom "nil", Term.atom "nil"]]))) (Term.map []) optsT
      = .ok (Term.atom "nil") := by
  rw [fwd_eval _ _ (by simp [callT])]
  simp [eval_succ, Elixir.AshStrangler.Eval.«eval/2», Lynx.Dispatcher.step, Lynx.Term.getMapKeys, callT, ctx0,
    Elixir.Enum.«map/2», Elixir.Enum.«any?/2», Elixir.Enum.«-map/2-lists^map/1-/2», Elixir.Enum.«predicate_list/3»,
    Lynx.Except.tryWith_ok, Lynx.Except.tryWith_error, Lynx.Except.andAlso, Erlang.erlang.«/=/2», Erlang.erlang.«==/2»,
    Elixir.AshStrangler.Eval.«-eval/2-fun-5-/1», Elixir.AshStrangler.Eval.«-eval/2-fun-6-/1»,
    Elixir.AshStrangler.Eval.«-eval/2-fun-4-/3», Elixir.AshStrangler.Eval.«compare/3», Elixir.AshStrangler.Eval.«normalize/1»,
    Elixir.AshStrangler.Eval.«order/2», Erlang.erlang.«is_function/2», Erlang.erlang.«is_atom/1»]
  simp [Erlang.erlang.«not/1», Erlang.erlang.«/=/2», Erlang.erlang.«==/2»]

/-! Reading the laws' `requires:` back into the terms they admit. -/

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

theorem tri_of (a : Term)
    (h : Lynx.Except.orElse (Except.ok (Lynx.Term.isMember a [Term.atom "true", Term.atom "false"]))
      (Erlang.erlang.«==/2» a (Term.atom "nil")) = .ok Lynx.Term.true) :
    ∃ s : String, a = Term.atom s ∧ Tri s := by
  rcases orElse_true _ _ h with h1 | ⟨_, h2⟩
  · cases a <;> simp [Lynx.Term.isMember, Tri, Lynx.Term.true] at h1 ⊢ <;> first | (refine Classical.byContradiction fun hc => ?_; simp_all; done) | (simp_all; done) | skip
  · cases a <;> simp [Erlang.erlang.«==/2», Tri, Lynx.Term.true] at h2 ⊢ <;> first | (simp_all; done) | skip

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

theorem op2_of (op : Term)
    (h : Except.ok (Lynx.Term.isMember op [Term.atom "==", Term.atom "!="]) = (Except.ok Lynx.Term.true : Except Lynx.Exception Term)) :
    ∃ s : String, op = Term.atom s ∧ (s = "==" ∨ s = "!=") := by
  cases op <;> simp [Lynx.Term.isMember, Lynx.Term.true] at h ⊢ <;> first | (refine Classical.byContradiction fun hc => ?_; simp_all; done) | (simp_all; done) | skip

theorem op4_of (op : Term)
    (h : Lynx.Except.orElse (Lynx.Except.orElse
        (Except.ok (Lynx.Term.isMember op [Term.atom ">", Term.atom ">="]))
        (Erlang.erlang.«==/2» op (Term.atom "<"))) (Erlang.erlang.«==/2» op (Term.atom "<="))
      = .ok Lynx.Term.true) :
    ∃ s : String, op = Term.atom s ∧ (s = ">" ∨ s = ">=" ∨ s = "<" ∨ s = "<=") := by
  rcases orElse_true _ _ h with h1 | ⟨_, h2⟩
  · rcases orElse_true _ _ h1 with h3 | ⟨_, h4⟩
    · cases op <;> simp [Lynx.Term.isMember, Lynx.Term.true] at h3 ⊢ <;> first | (refine Classical.byContradiction fun hc => ?_; simp_all; done) | (simp_all; done) | skip
    · cases op <;> simp [Erlang.erlang.«==/2», Lynx.Term.true] at h4 ⊢ <;> first | (refine Classical.byContradiction fun hc => ?_; simp_all; done) | (simp_all; done) | skip
  · cases op <;> simp [Erlang.erlang.«==/2», Lynx.Term.true] at h2 ⊢ <;> first | (refine Classical.byContradiction fun hc => ?_; simp_all; done) | (simp_all; done) | skip

end Elixir.AshStrangler.EvalNull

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


theorem if_core (d : Nat) (c : String) (hc : Tri c) (n m : Int) :
    Elixir.AshStrangler.Eval.«forward/3» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 4))
      (lensT (callT "if" (Term.list [Term.atom c, Term.list [Term.tuple #[Term.atom "do", Term.integer n],
        Term.tuple #[Term.atom "else", Term.integer m]]]))) (Term.map []) optsT
      = .ok (Term.integer (if c = "true" then n else m)) := by
  rcases hc with rfl | rfl | rfl <;>
  · rw [fwd_eval _ _ (by simp [callT])]
    simp [eval_succ, Elixir.AshStrangler.Eval.«eval/2», Lynx.Dispatcher.step, Lynx.Term.getMapKeys, callT, ctx0,
      Elixir.Keyword.«get/2», Elixir.Keyword.«get/3», Erlang.lists.«keyfind/3», Erlang.erlang.«==/2»]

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


/-! A operand that is a value: not one of the evaluator's node structs (a map with a `__struct__` key). -/

def Lit (x : Term) : Prop := ∀ es, x = Term.map es → Lynx.Term.mapLookup es (Term.atom "__struct__") = none

theorem eval_lit (d : Nat) (x ctx : Term) (h : Lit x) :
    Elixir.AshStrangler.Eval.«eval/2» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 1)) x ctx = .ok x := by
  cases x with
  | map es =>
    have hn := h es rfl
    simp [eval_succ, Elixir.AshStrangler.Eval.«eval/2», Lynx.Dispatcher.step, Lynx.Term.getMapKeys_map, hn]
  | _ =>
    simp [eval_succ, Elixir.AshStrangler.Eval.«eval/2», Lynx.Dispatcher.step, Lynx.Term.getMapKeys]

theorem cmp_null_gen (d : Nat) (op : String) (hop : op = ">" ∨ op = ">=" ∨ op = "<" ∨ op = "<=") (x : Term) (hx : Lit x) :
    Elixir.AshStrangler.Eval.«forward/3» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 3))
      (lensT (callT op (Term.list [x, Term.atom "nil"]))) (Term.map []) optsT
      = .ok (Term.atom "nil") ∧
    Elixir.AshStrangler.Eval.«forward/3» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 3))
      (lensT (callT op (Term.list [Term.atom "nil", x]))) (Term.map []) optsT
      = .ok (Term.atom "nil") := by
  rcases hop with rfl | rfl | rfl | rfl <;>
  refine ⟨?_, ?_⟩ <;>
  · rw [fwd_eval _ _ (by simp [callT])]
    simp [eval_succ, Elixir.AshStrangler.Eval.«eval/2», Lynx.Dispatcher.step, Lynx.Term.getMapKeys, callT, ctx0,
      Elixir.AshStrangler.Eval.«compare/3», eval_lit _ _ _ hx] <;>
    (by_cases hxn : x = Term.atom "nil" <;> simp [hxn])

theorem eq_null_gen (d : Nat) (op : String) (hop : op = "==" ∨ op = "!=") (x : Term) (hx : Lit x) (hxn : x ≠ Term.atom "nil") :
    Elixir.AshStrangler.Eval.«forward/3» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 4))
      (lensT (callT op (Term.list [x, nullX]))) (Term.map []) optsT
      = .ok (Term.atom "nil") ∧
    Elixir.AshStrangler.Eval.«forward/3» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 4))
      (lensT (callT op (Term.list [nullX, x]))) (Term.map []) optsT
      = .ok (Term.atom "nil") := by
  rcases hop with rfl | rfl <;>
  refine ⟨?_, ?_⟩ <;>
  · rw [fwd_eval _ _ (by simp [callT])]
    simp [eval_succ, Elixir.AshStrangler.Eval.«eval/2», Lynx.Dispatcher.step, Lynx.Term.getMapKeys, callT, nullX, ctx0,
      Elixir.AshStrangler.Eval.«compare/3», eval_lit _ _ _ hx, hxn]

open Classical in
theorem eq_lit_nil_gen (d : Nat) (x : Term) (hx : Lit x) :
    Elixir.AshStrangler.Eval.«forward/3» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 3))
      (lensT (callT "==" (Term.list [x, Term.atom "nil"]))) (Term.map []) optsT
      = .ok (Term.atom (if x = Term.atom "nil" then "true" else "false")) ∧
    Elixir.AshStrangler.Eval.«forward/3» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 3))
      (lensT (callT "!=" (Term.list [x, Term.atom "nil"]))) (Term.map []) optsT
      = .ok (Term.atom (if x = Term.atom "nil" then "false" else "true")) := by
  refine ⟨?_, ?_⟩ <;>
  · rw [fwd_eval _ _ (by simp [callT])]
    by_cases hxn : x = Term.atom "nil"
    · subst hxn
      simp [eval_succ, Elixir.AshStrangler.Eval.«eval/2», Lynx.Dispatcher.step, Lynx.Term.getMapKeys, callT, ctx0,
        Erlang.erlang.«==/2», Erlang.erlang.«/=/2»]
    · simp [eval_succ, Elixir.AshStrangler.Eval.«eval/2», Lynx.Dispatcher.step, Lynx.Term.getMapKeys, callT, ctx0,
        Erlang.erlang.«==/2», Erlang.erlang.«/=/2», eval_lit _ _ _ hx, hxn]

open Classical in
theorem coalesce_gen (d : Nat) (l r : Term) (hl : Lit l) (hr : Lit r) :
    Elixir.AshStrangler.Eval.«forward/3» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 4))
      (lensT (callT "||" (Term.list [l, r]))) (Term.map []) optsT
      = .ok (if l = Term.atom "nil" then r else l) := by
  rw [fwd_eval _ _ (by simp [callT])]
  by_cases hln : l = Term.atom "nil"
  · subst hln
    simp [eval_succ, Elixir.AshStrangler.Eval.«eval/2», Lynx.Dispatcher.step, Lynx.Term.getMapKeys, callT, ctx0, eval_lit _ _ _ hr]
  · simp [eval_succ, Elixir.AshStrangler.Eval.«eval/2», Lynx.Dispatcher.step, Lynx.Term.getMapKeys, callT, ctx0, eval_lit _ _ _ hl, hln]

theorem lit_of (x : Term)
    (h : (do
      let g ← Erlang.erlang.«is_map/1» x
      (match g with
        | Lynx.Term.atom "false" => pure (Lynx.Term.atom "true")
        | Lynx.Term.atom "true" => do
          let k ← Erlang.erlang.«is_map_key/2» (Lynx.Term.atom "__struct__") x
          Erlang.erlang.«not/1» k
        | u => Except.error (Lynx.Exception.error (Lynx.Term.tuple #[Lynx.Term.atom "case_clause", u]))) : Except Lynx.Exception Term)
      = .ok Lynx.Term.true) : Lit x := by
  intro es hx
  subst hx
  simp [Erlang.erlang.«is_map/1», Erlang.erlang.«is_map_key/2», Erlang.erlang.«not/1», Lynx.Term.true, Lynx.Term.false] at h
  revert h
  cases hl : Lynx.Term.mapLookup es (Term.atom "__struct__") <;> simp


/-! Scalars: an integer, an atom or a binary, compared the way `Eval.compare/3` compares them. -/

def NM (x : Term) : Prop := ∀ es, x ≠ Term.map es
def Sc (x : Term) : Prop := (∃ n : Int, x = .integer n) ∨ (∃ s : String, x = .atom s) ∨ (∃ b v, x = .bitstring b 0 v)

theorem sc_nm {x : Term} (h : Sc x) : NM x := by
  intro es hx; subst hx; rcases h with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ <;> cases h

theorem getMapKeys_nm (keys : List Term) {x : Term} (h : NM x) : Lynx.Term.getMapKeys keys x = [] := by
  cases x with
  | map es => exact absurd rfl (h es)
  | _ => rfl

theorem sc_of (x : Term)
    (h : Lynx.Except.orElse (Lynx.Except.orElse (Erlang.erlang.«is_integer/1» x) (Erlang.erlang.«is_atom/1» x))
      (Erlang.erlang.«is_binary/1» x) = .ok Lynx.Term.true) : Sc x := by
  cases x <;> simp [Lynx.Except.orElse, Erlang.erlang.«is_integer/1», Erlang.erlang.«is_atom/1», Erlang.erlang.«is_binary/1», Lynx.Term.true, Lynx.Term.false, Sc, bind, Except.bind] at h ⊢
  all_goals first | exact ⟨_, rfl⟩ | skip
  all_goals (refine Classical.byContradiction fun hl => ?_; revert h; split <;> simp_all)


theorem eq2_bool (a b : Term) : ∃ s : String, Erlang.erlang.«==/2» a b = .ok (Term.atom s) ∧ (s = "true" ∨ s = "false") := by
  unfold Erlang.erlang.«==/2»
  split
  · exact ⟨"true", rfl, Or.inl rfl⟩
  · exact ⟨"false", rfl, Or.inr rfl⟩

theorem lt2_bool (a b : Term) : ∃ s : String, Erlang.erlang.«</2» a b = .ok (Term.atom s) ∧ (s = "true" ∨ s = "false") := by
  unfold Erlang.erlang.«</2»
  split
  · exact ⟨"true", rfl, Or.inl rfl⟩
  · exact ⟨"false", rfl, Or.inr rfl⟩

theorem order_nm (l r : Term) (hl : NM l) (hr : NM r) :
    ∃ s : String, Elixir.AshStrangler.Eval.«order/2» l r = .ok (Term.atom s) ∧
      (s = "eq" ↔ Erlang.erlang.«==/2» l r = .ok Lynx.Term.true) := by
  simp only [Elixir.AshStrangler.Eval.«order/2», getMapKeys_nm _ hl, getMapKeys_nm _ hr]
  obtain ⟨b1, h1, hb1⟩ := eq2_bool l r
  obtain ⟨b2, h2, hb2⟩ := lt2_bool l r
  rcases hb1 with rfl | rfl <;> rcases hb2 with rfl | rfl
  · exact ⟨"eq", by simp [h1, Lynx.Except.guard, Except.tryWith], by simp [h1, Lynx.Term.true]⟩
  · exact ⟨"eq", by simp [h1, Lynx.Except.guard, Except.tryWith], by simp [h1, Lynx.Term.true]⟩
  · exact ⟨"lt", by simp [h1, h2, Lynx.Except.guard, Except.tryWith], by simp [h1, Lynx.Term.true]⟩
  · exact ⟨"gt", by simp [h1, h2, Lynx.Except.guard, Except.tryWith], by simp [h1, Lynx.Term.true]⟩


theorem normalize_sc (a : Term) (ha : Sc a) :
    ∃ na, Elixir.AshStrangler.Eval.«normalize/1» a = .ok na ∧ Sc na ∧ (a ≠ Term.atom "nil" → na ≠ Term.atom "nil") := by
  rcases ha with ⟨n, rfl⟩ | ⟨s, rfl⟩ | ⟨b, v, rfl⟩
  · refine ⟨Term.integer n, ?_, ?_, ?_⟩ <;>
    simp [Elixir.AshStrangler.Eval.«normalize/1», Lynx.Term.getMapKeys, Erlang.erlang.«is_atom/1», Lynx.Except.guard, Lynx.Except.andAlso, Sc]
  · by_cases h1 : s = "nil" ∨ s = "true" ∨ s = "false"
    · refine ⟨Term.atom s, ?_, ?_, ?_⟩
      · rcases h1 with rfl | rfl | rfl <;>
        simp [Elixir.AshStrangler.Eval.«normalize/1», Lynx.Term.getMapKeys, Erlang.erlang.«is_atom/1», Lynx.Except.guard, Lynx.Except.andAlso,
          Erlang.erlang.«=:=/2», Erlang.erlang.«=/=/2»]
      · exact Or.inr (Or.inl ⟨s, rfl⟩)
      · simp
    · refine ⟨Term.bitstring s.toUTF8 0 (Term.Bitstring.valid_aligned _), ?_, ?_, ?_⟩
      · simp only [not_or] at h1
        obtain ⟨h1, h2, h3⟩ := h1
        simp [Elixir.AshStrangler.Eval.«normalize/1», Lynx.Term.getMapKeys, Erlang.erlang.«is_atom/1», Lynx.Except.guard, Lynx.Except.andAlso,
          Erlang.erlang.«=:=/2», Erlang.erlang.«=/=/2», h1, h2, h3, Erlang.erlang.«atom_to_binary/1», Erlang.erlang.«atom_to_binary/2»]
      · exact Or.inr (Or.inr ⟨_, _, rfl⟩)
      · simp
  · refine ⟨Term.bitstring b 0 v, ?_, ?_, ?_⟩ <;>
    simp [Elixir.AshStrangler.Eval.«normalize/1», Lynx.Term.getMapKeys, Erlang.erlang.«is_atom/1», Lynx.Except.guard, Lynx.Except.andAlso, Sc]


theorem cmp_eq_sc (a b : Term) (ha : Sc a) (hb : Sc b) (hna : a ≠ Term.atom "nil") (hnb : b ≠ Term.atom "nil") :
    ∃ s : String, Elixir.AshStrangler.Eval.«compare/3» (Term.atom "==") a b = .ok (Term.atom s) ∧ (s = "true" ∨ s = "false") ∧
      (do let na ← Elixir.AshStrangler.Eval.«normalize/1» a
          let nb ← Elixir.AshStrangler.Eval.«normalize/1» b
          Erlang.erlang.«==/2» na nb : Except Lynx.Exception Term) = .ok (Term.atom s) := by
  obtain ⟨na, hna', nm1, -⟩ := normalize_sc a ha
  obtain ⟨nb, hnb', nm2, -⟩ := normalize_sc b hb
  obtain ⟨so, hso, hiff⟩ := order_nm na nb (sc_nm nm1) (sc_nm nm2)
  obtain ⟨se, hse, hse'⟩ := eq2_bool na nb
  have hs : (so = "eq") ↔ (se = "true") := by
    rw [hiff, hse]; simp [Lynx.Term.true]
  refine ⟨se, ?_, hse', ?_⟩
  · simp [Elixir.AshStrangler.Eval.«compare/3», hna, hnb, hna', hnb', hso, Erlang.erlang.«==/2»]
    by_cases h : so = "eq"
    · have h2 := hs.mp h
      subst h2
      simp [h]
    · have h2 : se ≠ "true" := fun e => h (hs.mpr e)
      rcases hse' with e | e
      · exact absurd e h2
      · subst e; simp [h]
  · simp [hna', hnb', hse]


theorem in_core (d : Nat) (x v1 v2 : Term) (hx : Lit x) (h1l : Lit v1) (h2l : Lit v2) (hxn : x ≠ Term.atom "nil")
    (s1 s2 : String) (t1 : s1 = "true" ∨ s1 = "false" ∨ s1 = "nil") (t2 : s2 = "true" ∨ s2 = "false" ∨ s2 = "nil")
    (c1 : Elixir.AshStrangler.Eval.«compare/3» (Term.atom "==") x v1 = .ok (Term.atom s1))
    (c2 : Elixir.AshStrangler.Eval.«compare/3» (Term.atom "==") x v2 = .ok (Term.atom s2)) :
    Elixir.AshStrangler.Eval.«forward/3» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 8))
      (lensT (callT "in" (Term.list [x, Term.list [v1, v2]]))) (Term.map []) optsT
      = .ok (Term.atom (if s1 = "true" ∨ s2 = "true" then "true" else if s1 = "nil" ∨ s2 = "nil" then "nil" else "false")) := by
  rw [fwd_eval _ _ (by simp [callT])]
  rcases t1 with rfl | rfl | rfl <;> rcases t2 with rfl | rfl | rfl <;>
  simp [eval_succ, Elixir.AshStrangler.Eval.«eval/2», Lynx.Dispatcher.step, Lynx.Term.getMapKeys, callT, ctx0,
    Elixir.Enum.«map/2», Elixir.Enum.«any?/2», Elixir.Enum.«-map/2-lists^map/1-/2», Elixir.Enum.«predicate_list/3»,
    Lynx.Except.tryWith_ok, Lynx.Except.tryWith_error, Lynx.Except.andAlso, Erlang.erlang.«/=/2», Erlang.erlang.«==/2»,
    Elixir.AshStrangler.Eval.«-eval/2-fun-5-/1», Elixir.AshStrangler.Eval.«-eval/2-fun-6-/1»,
    Elixir.AshStrangler.Eval.«-eval/2-fun-4-/3», eval_lit _ _ _ hx, eval_lit _ _ _ h1l, eval_lit _ _ _ h2l, hxn, c1, c2,
    Erlang.erlang.«is_function/2», Erlang.erlang.«is_atom/1», Erlang.erlang.«not/1»]


theorem and3_true (A B C : Except Lynx.Exception Lynx.Term)
    (h : (do
      let k ← Lynx.Except.andAlso A B
      (match k with
        | Lynx.Term.atom "false" => pure (Lynx.Term.atom "false")
        | Lynx.Term.atom "true" => C
        | u => Except.error (Lynx.Exception.error (Lynx.Term.tuple #[Lynx.Term.atom "case_clause", u]))) :
        Except Lynx.Exception Lynx.Term) = .ok Lynx.Term.true) :
    A = .ok Lynx.Term.true ∧ B = .ok Lynx.Term.true ∧ C = .ok Lynx.Term.true := by
  cases hk : Lynx.Except.andAlso A B with
  | error e => simp [hk, bind, Except.bind] at h
  | ok k =>
    simp only [hk, bind, Except.bind] at h
    split at h
    · simp at h
    · obtain ⟨a, b⟩ := andAlso_true A B hk
      exact ⟨a, b, h⟩
    · simp at h

/-- `not (is_map(l) and is_map_key(:__struct__, l)) and <r>`, as the translation spells it. -/
theorem lit_and_of (l : Term) (R : Except Lynx.Exception Lynx.Term)
    (h : (do
      let k ← Lynx.Except.andAlso (Erlang.erlang.«is_map/1» l) (Erlang.erlang.«is_map_key/2» (Lynx.Term.atom "__struct__") l)
      (match k with
        | Lynx.Term.atom "true" => pure (Lynx.Term.atom "false")
        | Lynx.Term.atom "false" => R
        | _ => Except.error (Lynx.Exception.error (Lynx.Term.atom "badarg"))) :
        Except Lynx.Exception Lynx.Term) = .ok Lynx.Term.true) :
    Lit l ∧ R = .ok Lynx.Term.true := by
  cases hk : Lynx.Except.andAlso (Erlang.erlang.«is_map/1» l) (Erlang.erlang.«is_map_key/2» (Lynx.Term.atom "__struct__") l) with
  | error e => simp [hk, bind, Except.bind] at h
  | ok k =>
    simp only [hk, bind, Except.bind] at h
    split at h
    · simp at h
    · refine ⟨?_, h⟩
      intro es hx
      subst hx
      simp [Lynx.Except.andAlso, Erlang.erlang.«is_map/1», Erlang.erlang.«is_map_key/2», Lynx.Term.true, Lynx.Term.false] at hk
      cases hl : Lynx.Term.mapLookup es (Term.atom "__struct__") <;> simp_all
    · simp at h


theorem lit_of_sc {x : Term} (h : Sc x) : Lit x := fun es hx => absurd hx (sc_nm h es)

theorem ne_nil_of (x : Term) (h : Erlang.erlang.«/=/2» x (Term.atom "nil") = .ok Lynx.Term.true) : x ≠ Term.atom "nil" := by
  intro hx; subst hx; simp [Erlang.erlang.«/=/2», Lynx.Term.true, Lynx.Term.false] at h

open Classical in
theorem eq_nil (v : Term) :
    Erlang.erlang.«==/2» v (Term.atom "nil") = .ok (Term.atom (if v = Term.atom "nil" then "true" else "false")) := by
  cases v <;> simp [Erlang.erlang.«==/2»] <;> first | (split <;> simp_all) | skip

theorem norm_eq (t : Term) (ht : Sc t) :
    Elixir.AshStrangler.Laws.EvalNullTest.«norm/1» t = Elixir.AshStrangler.Eval.«normalize/1» t := by
  rcases ht with ⟨n, rfl⟩ | ⟨s, rfl⟩ | ⟨b, w, rfl⟩ <;>
  first | rfl | simp [Elixir.AshStrangler.Laws.EvalNullTest.«norm/1», Elixir.AshStrangler.Eval.«normalize/1», Lynx.Term.getMapKeys,
    Erlang.erlang.«is_atom/1», Lynx.Except.guard, Lynx.Except.andAlso]


theorem cmp_uni (x v : Term) (hx : Sc x) (hxn : x ≠ Term.atom "nil") (hv : Sc v) :
    ∃ s b : String, Elixir.AshStrangler.Eval.«compare/3» (Term.atom "==") x v = .ok (Term.atom s) ∧
      (s = "true" ∨ s = "false" ∨ s = "nil") ∧
      (do let nx ← Elixir.AshStrangler.Eval.«normalize/1» x
          let nv ← Elixir.AshStrangler.Eval.«normalize/1» v
          Erlang.erlang.«==/2» nx nv : Except Lynx.Exception Term) = .ok (Term.atom b) ∧
      (b = "true" ∨ b = "false") ∧ (s = "true" ↔ b = "true") ∧ (s = "nil" ↔ v = Term.atom "nil") := by
  by_cases hvn : v = Term.atom "nil"
  · subst hvn
    obtain ⟨nx, hnx, hscx, hnx'⟩ := normalize_sc x hx
    have e := eq_nil nx
    have hne : nx ≠ Term.atom "nil" := hnx' hxn
    refine ⟨"nil", "false", ?_, Or.inr (Or.inr rfl), ?_, Or.inr rfl, by simp, by simp⟩
    · simp [Elixir.AshStrangler.Eval.«compare/3», hxn]
    · have hnn : Elixir.AshStrangler.Eval.«normalize/1» (Term.atom "nil") = .ok (Term.atom "nil") := by
        simp [Elixir.AshStrangler.Eval.«normalize/1», Erlang.erlang.«is_atom/1», Lynx.Except.guard, Lynx.Except.andAlso,
          Erlang.erlang.«=:=/2», Erlang.erlang.«=/=/2», Lynx.Term.getMapKeys]
      simp [hnx, hnn, e, hne]
  · obtain ⟨s, c, t, e⟩ := cmp_eq_sc x v hx hv hxn hvn
    refine ⟨s, s, c, Or.elim t Or.inl (fun h => Or.inr (Or.inl h)), e, t, Iff.rfl, ?_⟩
    constructor
    · intro h; rcases t with h' | h' <;> simp_all
    · intro h; exact absurd h hvn

end Elixir.AshStrangler.EvalNull

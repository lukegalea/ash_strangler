-- SPDX-FileCopyrightText: 2026 Luke Galea
--
-- SPDX-License-Identifier: MIT

module
public import Lynx
import Lynx.Runner.Elab
public import Elixir.AshStrangler.Eval
public import Erlang.program
public import Scalar
@[expose] public section

set_option maxHeartbeats 8000000
set_option maxRecDepth 200000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Elixir.AshStrangler.ChainCore

open Lynx Lynx.Term Elixir.AshStrangler.Scalar
open Classical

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

def callT (name : String) (args : Term) : Term := Term.map
  [(atom "__struct__", atom "Elixir.Ash.Query.Call"), (atom "operator?", atom "false"),
   (atom "relationship_path", Term.nil), (atom "name", atom name), (atom "args", args)]

def notT (e : Term) : Term := Term.map
  [(atom "__struct__", atom "Elixir.Ash.Query.Not"), (atom "expression", e)]

/-- An arm: the guard's expression, what it evaluates to, the value. -/
abbrev Arm := Term × String × Term

def chainE : List Arm → Term → Term
  | [], d => d
  | a :: rest, d => callT "if" (Term.list [a.1, Term.list [Term.tuple #[atom "do", a.2.2], Term.tuple #[atom "else", chainE rest d]]])

def pick : List Arm → Term → Term
  | [], d => d
  | a :: rest, d => if a.2.1 = "true" then a.2.2 else pick rest d

theorem chain_gen (d : Nat) (arms : List Arm) (default : Term) (hd : Lit default)
    (hv : ∀ a ∈ arms, Lit a.2.2)
    (hg : ∀ a ∈ arms, (a.2.1 = "true" ∨ a.2.1 = "false" ∨ a.2.1 = "nil") ∧
      ∀ e, Elixir.AshStrangler.Eval.«eval/2» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (e + 3)) a.1 ctx0 = .ok (Term.atom a.2.1)) :
    Elixir.AshStrangler.Eval.«eval/2» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + arms.length + 4)) (chainE arms default) ctx0
      = .ok (pick arms default) := by
  induction arms with
  | nil => simpa [chainE, pick] using eval_lit (d + 3) default ctx0 hd
  | cons a rest ih =>
    obtain ⟨hs, hge⟩ := hg a (by simp)
    have ih' := ih (fun b hb => hv b (by simp [hb])) (fun b hb => hg b (by simp [hb]))
    have hge' := hge (d + rest.length + 1)
    have hva := eval_lit (d + rest.length + 3) a.2.2 ctx0 (hv a (by simp))
    simp only [List.length_cons]
    rw [show d + (rest.length + 1) + 4 = (d + rest.length + 4) + 1 from rfl, eval_succ_s]
    simp only [show d + rest.length + 1 + 3 = d + rest.length + 4 from rfl] at hge'
    simp only [show d + rest.length + 3 + 1 = d + rest.length + 4 from rfl] at hva
    rcases hs with hs | hs | hs
    · simp [chainE, pick, callT, Elixir.AshStrangler.Eval.«eval/2», Lynx.Dispatcher.step, Lynx.Term.getMapKeys, hs, hge', hva,
        Elixir.Keyword.«get/2», Elixir.Keyword.«get/3», Erlang.lists.«keyfind/3», Erlang.erlang.«==/2»]
    · simp [chainE, pick, callT, Elixir.AshStrangler.Eval.«eval/2», Lynx.Dispatcher.step, Lynx.Term.getMapKeys, hs, hge', ih',
        Elixir.Keyword.«get/2», Elixir.Keyword.«get/3», Erlang.lists.«keyfind/3», Erlang.erlang.«==/2»]
    · simp [chainE, pick, callT, Elixir.AshStrangler.Eval.«eval/2», Lynx.Dispatcher.step, Lynx.Term.getMapKeys, hs, hge', ih',
        Elixir.Keyword.«get/2», Elixir.Keyword.«get/3», Erlang.lists.«keyfind/3», Erlang.erlang.«==/2»]

theorem orElse_true (l r : Except Lynx.Exception Lynx.Term)
    (h : Lynx.Except.orElse l r = .ok Lynx.Term.true) :
    l = .ok Lynx.Term.true ∨ (l = .ok Lynx.Term.false ∧ r = .ok Lynx.Term.true) := by
  cases l with
  | error e => simp [Lynx.Except.orElse, bind, Except.bind] at h
  | ok v =>
    simp only [Lynx.Except.orElse, bind, Except.bind] at h
    split at h <;> simp_all [Lynx.Term.true, Lynx.Term.false]

def Tri (a : String) : Prop := a = "true" ∨ a = "false" ∨ a = "nil"

theorem tri_of (a : Term)
    (h : Lynx.Except.orElse (Except.ok (Lynx.Term.isMember a [Term.atom "true", Term.atom "false"]))
      (Erlang.erlang.«==/2» a (Term.atom "nil")) = .ok Lynx.Term.true) :
    ∃ s : String, a = Term.atom s ∧ Tri s := by
  rcases orElse_true _ _ h with h1 | ⟨_, h2⟩
  · cases a <;> simp [Lynx.Term.isMember, Tri, Lynx.Term.true] at h1 ⊢ <;> first | (refine Classical.byContradiction fun hc => ?_; simp_all; done) | (simp_all; done) | skip
  · cases a <;> simp [Erlang.erlang.«==/2», Tri, Lynx.Term.true] at h2 ⊢ <;> first | (simp_all; done) | skip

theorem atom_guard (g : String) (hg : Tri g) (e : Nat) :
    Elixir.AshStrangler.Eval.«eval/2» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (e + 3)) (Term.atom g) ctx0 = .ok (Term.atom g) :=
  eval_lit (e + 2) (Term.atom g) ctx0 (lit_of_sc (Or.inr (Or.inl ⟨g, rfl⟩)))

theorem ceq {a b : Term} (ha : Canonical a) (hb : Canonical b) :
    Erlang.erlang.«=:=/2» a b = .ok (if a = b then Term.true else Term.false) := by
  simp only [Erlang.erlang.«=:=/2»]
  by_cases h : a = b
  · subst h; simp [compareExact_self, Term.true, Lynx.Term.equalExact_eq_decide]
  · have : ¬ compareExact (fuel a b) a b = .eq := fun e => h (eq_of_canonical ha hb e)
    simp [h, this, Lynx.Term.equalExact_eq_decide]

theorem ceqn {a b : Term} (ha : Canonical a) (hb : Canonical b) :
    Erlang.erlang.«=/=/2» a b = .ok (if a = b then Term.false else Term.true) := by
  simp only [Erlang.erlang.«=/=/2»]
  by_cases h : a = b
  · subst h; simp [compareExact_self, Term.true, Term.false, Lynx.Term.equalExact_eq_decide]
  · have : ¬ compareExact (fuel a b) a b = .eq := fun e => h (eq_of_canonical ha hb e)
    simp [h, this, Lynx.Term.equalExact_eq_decide]

theorem andAlso_true (l r : Except Lynx.Exception Lynx.Term)
    (h : Lynx.Except.andAlso l r = .ok Lynx.Term.true) : l = .ok Lynx.Term.true ∧ r = .ok Lynx.Term.true := by
  cases l with
  | error e => simp [Lynx.Except.andAlso, bind, Except.bind] at h
  | ok v =>
    simp only [Lynx.Except.andAlso, bind, Except.bind] at h
    split at h <;> simp_all [Lynx.Term.true]

end Elixir.AshStrangler.ChainCore

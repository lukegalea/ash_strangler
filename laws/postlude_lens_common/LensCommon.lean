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

def scT (n : String) (p1 p2 : Term × Term) : Term := Term.map
  [(atom "__struct__", atom "Elixir.Ash.Query.Call"), (atom "name", atom "strangler_case"),
   (atom "args", Term.cons (refT n) (Term.cons (Term.cons (Term.tuple #[p1.1, p1.2]) (Term.cons (Term.tuple #[p2.1, p2.2]) Term.nil)) (Term.cons (atom "none") Term.nil))),
   (atom "operator?", atom "false"), (atom "relationship_path", Term.nil)]
def not3S (a : String) : String :=
  if a = "true" then "false" else if a = "false" then "true" else "nil"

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

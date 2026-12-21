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

namespace Elixir.AshStrangler.Scalar

open Lynx Lynx.Term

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

open Classical in
theorem eq_nil (v : Term) :
    Erlang.erlang.«==/2» v (Term.atom "nil") = .ok (Term.atom (if v = Term.atom "nil" then "true" else "false")) := by
  cases v <;> simp [Erlang.erlang.«==/2»] <;> first | (split <;> simp_all) | skip

theorem ne_nil_of (x : Term) (h : Erlang.erlang.«/=/2» x (Term.atom "nil") = .ok Lynx.Term.true) : x ≠ Term.atom "nil" := by
  intro hx; subst hx; simp [Erlang.erlang.«/=/2», Lynx.Term.true, Lynx.Term.false] at h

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


def Lit (x : Term) : Prop := ∀ es, x = Term.map es → Lynx.Term.mapLookup es (Term.atom "__struct__") = none

theorem eval_succ_s (d : Nat) (E ctx : Term) :
    Elixir.AshStrangler.Eval.«eval/2» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 1)) E ctx
      = Elixir.AshStrangler.Eval.«eval/2» (Lynx.Dispatcher.step Erlang.program.fun_table
          (some (Lynx.Dispatcher.ofTable Erlang.program.fun_table d))) E ctx := rfl

theorem eval_lit (d : Nat) (x ctx : Term) (h : Lit x) :
    Elixir.AshStrangler.Eval.«eval/2» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 1)) x ctx = .ok x := by
  cases x with
  | map es =>
    have hn := h es rfl
    simp [Elixir.AshStrangler.Scalar.eval_succ_s, Elixir.AshStrangler.Eval.«eval/2», Lynx.Dispatcher.step, Lynx.Term.getMapKeys_map, hn]
  | _ =>
    simp [Elixir.AshStrangler.Scalar.eval_succ_s, Elixir.AshStrangler.Eval.«eval/2», Lynx.Dispatcher.step, Lynx.Term.getMapKeys]

def Plain (x : Term) : Prop :=
  Lynx.Term.getMapKeys [Term.atom "__struct__"] x ≠ [Term.atom "Elixir.Ash.NotLoaded"] ∧
  Lynx.Term.getMapKeys [Term.atom "__struct__"] x ≠ [Term.atom "Elixir.Ash.ForbiddenField"]

theorem fetch_plain (D : Lynx.Dispatcher) (name : String) (x : Term) (hx : Plain x) :
    Elixir.AshStrangler.Eval.«fetch!/2» D (Term.map [(Term.atom name, x)]) (Term.tuple #[Term.nil, Term.atom name]) = .ok x := by
  obtain ⟨h1, h2⟩ := hx
  simp [Elixir.AshStrangler.Eval.«fetch!/2», Erlang.maps.«find/2», Lynx.Term.mapLookup]

theorem forbidden_plain (name : String) (x : Term) (hx : Plain x) :
    Elixir.AshStrangler.Eval.«forbidden/2» (Term.map [(Term.atom name, x)]) (Term.tuple #[Term.nil, Term.atom name]) = .ok (Term.atom "nil") := by
  obtain ⟨h1, h2⟩ := hx
  simp [Elixir.AshStrangler.Eval.«forbidden/2», Elixir.Map.«get/2», Elixir.Map.«get/3», Erlang.maps.«find/2», Lynx.Term.mapLookup, Lynx.Term.getMapKeys_single]

theorem lit_of_sc {x : Term} (h : Sc x) : Lit x := fun es hx => absurd hx (sc_nm h es)

theorem plain_of_sc {x : Term} (h : Sc x) : Plain x := by
  have := getMapKeys_nm [Term.atom "__struct__"] (sc_nm h)
  unfold Plain; simp [this]

theorem andAlso_true_b (b : Bool) (l r : Except Lynx.Exception Lynx.Term)
    (h : Lynx.Except.andAlso l r b = .ok Lynx.Term.true) : l = .ok Lynx.Term.true ∧ r = .ok Lynx.Term.true := by
  cases l with
  | error e => simp [Lynx.Except.andAlso, bind, Except.bind] at h
  | ok v =>
    simp only [Lynx.Except.andAlso, bind, Except.bind] at h
    split at h <;> simp_all [Lynx.Term.true]

end Elixir.AshStrangler.Scalar

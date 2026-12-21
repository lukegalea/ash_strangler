-- SPDX-FileCopyrightText: 2026 Luke Galea
--
-- SPDX-License-Identifier: MIT

module
public import Lynx
import Lynx.Runner.Elab
public import Elixir.AshStrangler.Eval
public import Elixir.AshStrangler.Laws.EvalChainTest
public import Erlang.program
public import Scalar
public import ChainCore
@[expose] public section

set_option maxHeartbeats 8000000
set_option maxRecDepth 200000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Elixir.AshStrangler.EvalChain

open Lynx Lynx.Term Elixir.AshStrangler.Scalar
open Elixir.AshStrangler.Laws.EvalChainTest
open Classical
open Elixir.AshStrangler.ChainCore

def encA (as : List (String × Term)) : Term := Term.list (as.map fun a => Term.tuple #[Term.atom a.1, a.2])
def toArms (as : List (String × Term)) : List Arm := as.map fun a => (Term.atom a.1, a.1, a.2)

theorem chain_tr (as : List (String × Term)) (default : Term) :
    «chain/2» (encA as) default = .ok (chainE (toArms as) default) := by
  induction as with
  | nil => simp [encA, toArms, «chain/2», chainE]
  | cons a as ih =>
    simp only [encA, toArms, List.map_cons, Term.list_cons] at ih ⊢
    simp [«chain/2», chainE, ih, callT]

theorem ft_tr (as : List (String × Term)) (default : Term) :
    «first_true/2» (encA as) default = .ok (pick (toArms as) default) := by
  induction as with
  | nil => simp [encA, toArms, «first_true/2», pick]
  | cons a as ih =>
    simp only [encA, toArms, List.map_cons, Term.list_cons] at ih ⊢
    by_cases h : a.1 = "true"
    · simp [«first_true/2», pick, h]
    · simp [«first_true/2», pick, h, ih]

theorem value_of (x : Term) (h : «value?/1» x = .ok Lynx.Term.true) : Lit x := by
  intro es hx
  subst hx
  simp [«value?/1», Erlang.erlang.«is_map/1», Erlang.erlang.«is_map_key/2», Erlang.erlang.«not/1», Lynx.Term.true, Lynx.Term.false] at h
  revert h
  cases hl : Lynx.Term.mapLookup es (Term.atom "__struct__") <;> simp

theorem arms_of : ∀ (t : Term), «arms?/1» t = .ok Term.true →
    ∃ as : List (String × Term), t = encA as ∧ ∀ a ∈ as, Tri a.1 ∧ Lit a.2
  | .nil, _ => ⟨[], rfl, by simp⟩
  | .cons x rest, h => by
    cases x with
    | tuple arr =>
      rcases arr with ⟨_ | ⟨a, _ | ⟨b, _ | ⟨c, cs⟩⟩⟩⟩
      · simp [«arms?/1»] at h
      · simp [«arms?/1»] at h
      · simp only [«arms?/1»] at h
        obtain ⟨h12, h3⟩ := andAlso_true_b true _ _ h
        obtain ⟨h1, h2⟩ := andAlso_true_b true _ _ h12
        obtain ⟨g, rfl, hg⟩ := tri_of a (by simpa [«guard?/1»] using h1)
        obtain ⟨as, rfl, has⟩ := arms_of rest h3
        refine ⟨(g, b) :: as, by simp [encA], ?_⟩
        intro q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · exact ⟨hg, value_of b h2⟩
        · exact has q hq
      · simp [«arms?/1»] at h
    | _ => simp [«arms?/1»] at h
  | .integer _, h | .float _, h | .atom _, h | .reference _, h | .function .., h | .pid _, h | .map _, h | .bitstring .., h
  | .tuple _, h => by simp [«arms?/1»] at h

theorem chain_law (arms default : Term) (ca : Canonical arms) (cd : Canonical default)
    (requires : «chain_first_true:requires/2» arms default = Except.ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «chain_first_true:ensures/2» Erlang.program.fun_table depth arms default = Except.ok Term.true := by
  simp only [«chain_first_true:requires/2»] at requires
  obtain ⟨r12, r3⟩ := andAlso_true_b true _ _ requires
  obtain ⟨r1, r2⟩ := andAlso_true_b true _ _ r12
  obtain ⟨as, rfl, has⟩ := arms_of arms r1
  have hd := value_of default r2
  have hne : chainE (toArms as) default ≠ Term.atom "nil" := by
    cases as with
    | nil =>
      intro e
      simp [chainE, toArms] at e
      subst e
      simp [encA, «nonempty_or_value?/2», Erlang.erlang.«/=/2», Lynx.Term.true, Lynx.Term.false] at r3
    | cons a as => simp [chainE, callT, toArms]
  have hv : ∀ a ∈ toArms as, Lit a.2.2 := by
    intro a ha
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ha
    exact (has q hq).2
  have hg : ∀ a ∈ toArms as, (a.2.1 = "true" ∨ a.2.1 = "false" ∨ a.2.1 = "nil") ∧
      ∀ e, Elixir.AshStrangler.Eval.«eval/2» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (e + 3)) a.1 ctx0 = .ok (Term.atom a.2.1) := by
    intro a ha
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ha
    exact ⟨(has q hq).1, atom_guard q.1 (has q hq).1⟩
  refine ⟨as.length + 4, fun depth hdepth => ?_⟩
  obtain ⟨d, rfl⟩ : ∃ d, depth = d + as.length + 4 := ⟨depth - (as.length + 4), by omega⟩
  have hch := chain_gen d (toArms as) default hd hv hg
  have hlen : (toArms as).length = as.length := by simp [toArms]
  rw [hlen] at hch
  have hf := fwd_eval (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + as.length + 4)) (chainE (toArms as) default) hne
  simp only [lensT, optsT] at hf
  simp only [«chain_first_true:ensures/2», Lynx.apply, chain_tr, ft_tr]
  simp [hf, hch, Erlang.erlang.«=:=/2», Lynx.Term.true]

theorem is_nil_core (d : Nat) (x : Term) (hx : Lit x) :
    Elixir.AshStrangler.Eval.«forward/3» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 4))
      (lensT (callT "is_nil" (Term.list [x]))) (Term.map []) optsT
      = .ok (Term.atom (if x = Term.atom "nil" then "true" else "false")) ∧
    Elixir.AshStrangler.Eval.«forward/3» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 4))
      (lensT (notT (callT "is_nil" (Term.list [x])))) (Term.map []) optsT
      = .ok (Term.atom (if x = Term.atom "nil" then "false" else "true")) := by
  refine ⟨?_, ?_⟩
  · rw [fwd_eval _ _ (by simp [callT])]
    by_cases hxn : x = Term.atom "nil"
    · subst hxn
      simp [eval_succ_s, Elixir.AshStrangler.Eval.«eval/2», Lynx.Dispatcher.step, Lynx.Term.getMapKeys, callT, ctx0]
    · simp [eval_succ_s, Elixir.AshStrangler.Eval.«eval/2», Lynx.Dispatcher.step, Lynx.Term.getMapKeys, callT, ctx0, eval_lit _ _ _ hx, hxn, Elixir.AshStrangler.Scalar.eq_nil]
  · rw [fwd_eval _ _ (by simp [notT])]
    by_cases hxn : x = Term.atom "nil"
    · subst hxn
      simp [eval_succ_s, Elixir.AshStrangler.Eval.«eval/2», Lynx.Dispatcher.step, Lynx.Term.getMapKeys, callT, notT, ctx0,
        Elixir.AshStrangler.Eval.«not3/1», Erlang.erlang.«not/1»]
    · simp [eval_succ_s, Elixir.AshStrangler.Eval.«eval/2», Lynx.Dispatcher.step, Lynx.Term.getMapKeys, callT, notT, ctx0, eval_lit _ _ _ hx, hxn, Elixir.AshStrangler.Scalar.eq_nil,
        Elixir.AshStrangler.Eval.«not3/1», Erlang.erlang.«not/1»]

theorem is_nil_law (x : Term) (cx : Canonical x)
    (requires : «is_nil_call:requires/1» x = Except.ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «is_nil_call:ensures/1» Erlang.program.fun_table depth x = Except.ok Term.true := by
  have hx : Lit x := value_of x (by simpa [«is_nil_call:requires/1»] using requires)
  refine ⟨4, fun depth hdepth => ?_⟩
  obtain ⟨d, rfl⟩ : ∃ d, depth = d + 4 := ⟨depth - 4, by omega⟩
  obtain ⟨h1, h2⟩ := is_nil_core d x hx
  simp only [lensT, optsT] at h1 h2
  simp only [«is_nil_call:ensures/1», Lynx.apply]
  simp only [callT, notT] at h1 h2
  have e1 := ceq cx (Canonical.atom "nil")
  have e2 := ceqn cx (Canonical.atom "nil")
  by_cases hxn : x = Term.atom "nil"
  · subst hxn
    simp [h1, h2, e1, e2, callT, notT, Erlang.erlang.«=:=/2», Lynx.Except.andAlso, Lynx.Term.true, Lynx.Term.false]
  · simp [h1, h2, e1, e2, hxn, callT, notT, Erlang.erlang.«=:=/2», Lynx.Except.andAlso, Lynx.Term.true, Lynx.Term.false]

def Pol (p : String) : Prop := p = "null" ∨ p = "present"

def guardE (p : String) (x : Term) : Term :=
  if p = "null" then callT "is_nil" (Term.list [x]) else notT (callT "is_nil" (Term.list [x]))

noncomputable def truthN (p : String) (x : Term) : String :=
  if p = "null" then (if x = Term.atom "nil" then "true" else "false") else (if x = Term.atom "nil" then "false" else "true")

def encN (as : List (String × Term × Term)) : Term :=
  Term.list (as.map fun a => Term.tuple #[Term.atom a.1, a.2.1, a.2.2])

noncomputable def toArmsN (as : List (String × Term × Term)) : List Arm :=
  as.map fun a => (guardE a.1 a.2.1, truthN a.1 a.2.1, a.2.2)

theorem guard_tr (p : String) (hp : Pol p) (x : Term) : «guard/2» (Term.atom p) x = .ok (guardE p x) := by
  rcases hp with rfl | rfl <;> simp [«guard/2», guardE, callT, notT]

theorem holds_tr (p : String) (hp : Pol p) (x : Term) : «holds?/2» (Term.atom p) x = .ok (Term.atom (truthN p x)) := by
  rcases hp with rfl | rfl <;> by_cases hx : x = Term.atom "nil" <;> simp [«holds?/2», truthN, hx] <;> (cases x <;> simp_all [«holds?/2»])

theorem nil_chain_tr (as : List (String × Term × Term)) (default : Term) (h : ∀ a ∈ as, Pol a.1) :
    «nil_chain/2» (encN as) default = .ok (chainE (toArmsN as) default) := by
  induction as with
  | nil => simp [encN, toArmsN, «nil_chain/2», chainE]
  | cons a as ih =>
    have ih' := ih (fun b hb => h b (by simp [hb]))
    simp only [encN, toArmsN, List.map_cons, Term.list_cons] at ih' ⊢
    simp [«nil_chain/2», chainE, ih', guard_tr a.1 (h a (by simp)) a.2.1, callT]

theorem fnil_tr (as : List (String × Term × Term)) (default : Term) (h : ∀ a ∈ as, Pol a.1) :
    «first_nil_arm/2» (encN as) default = .ok (pick (toArmsN as) default) := by
  induction as with
  | nil => simp [encN, toArmsN, «first_nil_arm/2», pick]
  | cons a as ih =>
    have ih' := ih (fun b hb => h b (by simp [hb]))
    simp only [encN, toArmsN, List.map_cons, Term.list_cons] at ih' ⊢
    have ht := holds_tr a.1 (h a (by simp)) a.2.1
    have hs : truthN a.1 a.2.1 = "true" ∨ truthN a.1 a.2.1 = "false" := by
      rcases h a (by simp) with e | e <;> simp [truthN, e] <;> by_cases hx : a.2.1 = Term.atom "nil" <;> simp [hx]
    by_cases ht' : truthN a.1 a.2.1 = "true"
    · simp [«first_nil_arm/2», pick, ht, ht', Lynx.Term.isMember]
    · simp [«first_nil_arm/2», pick, ht, ht', ih', Lynx.Term.isMember]
      rcases hs with e | e
      · exact absurd e ht'
      · simp [e]

theorem guard_eval (e : Nat) (p : String) (hp : Pol p) (x : Term) (hx : Lit x) :
    Elixir.AshStrangler.Eval.«eval/2» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (e + 3)) (guardE p x) ctx0
      = .ok (Term.atom (truthN p x)) := by
  rcases hp with rfl | rfl <;> by_cases hxn : x = Term.atom "nil"
  all_goals simp [guardE, truthN, hxn, eval_succ_s, Elixir.AshStrangler.Eval.«eval/2», Lynx.Dispatcher.step, Lynx.Term.getMapKeys, callT, notT, ctx0,
    eval_lit _ _ _ hx, Elixir.AshStrangler.Scalar.eq_nil, Elixir.AshStrangler.Eval.«not3/1», Erlang.erlang.«not/1»]

theorem pol_of (a : Term)
    (h : Except.ok (Lynx.Term.isMember a [Term.atom "null", Term.atom "present"]) = (Except.ok Lynx.Term.true : Except Lynx.Exception Term)) :
    ∃ s : String, a = Term.atom s ∧ Pol s := by
  cases a <;> simp [Lynx.Term.isMember, Lynx.Term.true, Pol] at h ⊢ <;> first | (refine Classical.byContradiction fun hc => ?_; simp_all; done) | (simp_all; done) | skip

theorem nil_arms_of : ∀ (t : Term), «nil_arms?/1» t = .ok Term.true →
    ∃ as : List (String × Term × Term), t = encN as ∧ ∀ a ∈ as, Pol a.1 ∧ Lit a.2.1 ∧ Lit a.2.2
  | .nil, _ => ⟨[], rfl, by simp⟩
  | .cons x rest, h => by
    cases x with
    | tuple arr =>
      rcases arr with ⟨_ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, cs⟩⟩⟩⟩⟩
      · simp [«nil_arms?/1»] at h
      · simp [«nil_arms?/1»] at h
      · simp [«nil_arms?/1»] at h
      · simp only [«nil_arms?/1»] at h
        obtain ⟨h123, h4⟩ := andAlso_true_b true _ _ h
        obtain ⟨h12, h3⟩ := andAlso_true_b true _ _ h123
        obtain ⟨h1, h2⟩ := andAlso_true _ _ h12
        obtain ⟨p, rfl, hp⟩ := pol_of a h1
        obtain ⟨as, rfl, has⟩ := nil_arms_of rest h4
        refine ⟨(p, b, c) :: as, by simp [encN], ?_⟩
        intro q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · exact ⟨hp, value_of b h2, value_of c h3⟩
        · exact has q hq
      · simp [«nil_arms?/1»] at h
    | _ => simp [«nil_arms?/1»] at h
  | .integer _, h | .float _, h | .atom _, h | .reference _, h | .function .., h | .pid _, h | .map _, h | .bitstring .., h
  | .tuple _, h => by simp [«nil_arms?/1»] at h

theorem chain_nil_law (arms default : Term) (ca : Canonical arms) (cd : Canonical default)
    (requires : «chain_guard_is_nil:requires/2» arms default = Except.ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «chain_guard_is_nil:ensures/2» Erlang.program.fun_table depth arms default = Except.ok Term.true := by
  simp only [«chain_guard_is_nil:requires/2»] at requires
  obtain ⟨r12, r3⟩ := andAlso_true_b true _ _ requires
  obtain ⟨r1, r2⟩ := andAlso_true_b true _ _ r12
  obtain ⟨as, rfl, has⟩ := nil_arms_of arms r1
  have hd := value_of default r2
  have hne : chainE (toArmsN as) default ≠ Term.atom "nil" := by
    cases as with
    | nil =>
      intro e
      simp [chainE, toArmsN] at e
      subst e
      simp [encN, «nonempty_or_value?/2», Erlang.erlang.«/=/2», Lynx.Term.true, Lynx.Term.false] at r3
    | cons a as => simp [chainE, callT, toArmsN]
  have hpol : ∀ a ∈ as, Pol a.1 := fun a ha => (has a ha).1
  have hv : ∀ a ∈ toArmsN as, Lit a.2.2 := by
    intro a ha
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ha
    exact (has q hq).2.2
  have hg : ∀ a ∈ toArmsN as, (a.2.1 = "true" ∨ a.2.1 = "false" ∨ a.2.1 = "nil") ∧
      ∀ e, Elixir.AshStrangler.Eval.«eval/2» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (e + 3)) a.1 ctx0 = .ok (Term.atom a.2.1) := by
    intro a ha
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ha
    refine ⟨?_, fun e => guard_eval e q.1 (has q hq).1 q.2.1 (has q hq).2.1⟩
    rcases (has q hq).1 with e | e <;> by_cases hx : q.2.1 = Term.atom "nil" <;> simp [truthN, e, hx]
  refine ⟨as.length + 4, fun depth hdepth => ?_⟩
  obtain ⟨d, rfl⟩ : ∃ d, depth = d + as.length + 4 := ⟨depth - (as.length + 4), by omega⟩
  have hch := chain_gen d (toArmsN as) default hd hv hg
  have hlen : (toArmsN as).length = as.length := by simp [toArmsN]
  rw [hlen] at hch
  have hf := fwd_eval (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + as.length + 4)) (chainE (toArmsN as) default) hne
  simp only [lensT, optsT] at hf
  simp only [«chain_guard_is_nil:ensures/2», Lynx.apply, nil_chain_tr as default hpol, fnil_tr as default hpol]
  simp [hf, hch, Erlang.erlang.«=:=/2», Lynx.Term.true]

end Elixir.AshStrangler.EvalChain

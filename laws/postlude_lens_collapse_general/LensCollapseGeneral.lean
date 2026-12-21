-- SPDX-FileCopyrightText: 2026 Luke Galea
--
-- SPDX-License-Identifier: MIT

module
public import Lynx
import Lynx.Runner.Elab
public import Elixir.AshStrangler.Eval
public import Elixir.AshStrangler.Lens
public import Elixir.AshStrangler.Laws.LensCollapseGeneralTest
public import Erlang.program
public import Scalar
public import ChainCore
@[expose] public section

set_option maxHeartbeats 8000000
set_option maxRecDepth 200000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Elixir.AshStrangler.LensCollapseGeneral

open Lynx Lynx.Term Elixir.AshStrangler.Scalar
open Elixir.AshStrangler.Laws.LensCollapseGeneralTest
open Elixir.AshStrangler.ChainCore
open Classical

abbrev S := Term × Term × Term

def stateT (s : S) : Term := Term.map
  [(atom "__struct__", atom "Elixir.AshStrangler.Collapse.State"), (atom "__spark_metadata__", atom "nil"),
   (atom "representation", atom "nil"), (atom "set", atom "nil"), (atom "value", s.1), (atom "when", s.2.1), (atom "derived", s.2.2)]

def encS (ss : List S) : Term := Term.list (ss.map fun s => Term.tuple #[s.1, s.2.1, s.2.2])

noncomputable def armL (s : S) : List Term := if s.2.1 = Term.atom "otherwise" then [] else [Term.tuple #[s.2.1, s.1]]

noncomputable def armsOf (ss : List S) : List Term := ss.flatMap armL

theorem build_tr (ss : List S) : «build/1» (encS ss) = .ok (Term.list (ss.map stateT)) := by
  induction ss with
  | nil => simp [encS, «build/1»]
  | cons s ss ih =>
    simp only [encS, List.map_cons, Term.list_cons] at ih ⊢
    simp [«build/1», ih, stateT]

theorem fun0_gen (s : S) (hd : s.2.2 = Term.atom "true" ∨ s.2.2 = Term.atom "false") :
    Elixir.AshStrangler.Lens.«-collapse_forward/1-fun-0-/1» (stateT s) = .ok (Term.list (armL s)) := by
  obtain ⟨v, g, d⟩ := s
  simp only at hd
  by_cases hg : g = Term.atom "otherwise"
  · subst hg
    rcases hd with rfl | rfl <;>
      simp [Elixir.AshStrangler.Lens.«-collapse_forward/1-fun-0-/1», stateT, armL, Lynx.Term.getMapKeys, Erlang.erlang.«/=/2»]
  · rcases hd with rfl | rfl <;>
      simp [Elixir.AshStrangler.Lens.«-collapse_forward/1-fun-0-/1», stateT, armL, hg, Lynx.Term.getMapKeys, Erlang.erlang.«/=/2», Lynx.Except.guard,
        Erlang.elixir_erl_pass.«no_parens_remote/2»]

abbrev fun0 : Term := Term.function Bool.false "Elixir.AshStrangler.Lens" "-collapse_forward/1-fun-0-" 1 #[]
abbrev fun1 : Term := Term.function Bool.false "Elixir.AshStrangler.Lens" "-collapse_forward/1-fun-1-" 1 #[]
abbrev fun2 : Term := Term.function Bool.false "Elixir.AshStrangler.Lens" "-collapse_forward/1-fun-2-" 2 #[]

theorem flat_list (d : Nat) (ss : List S) (hd : ∀ s ∈ ss, s.2.2 = Term.atom "true" ∨ s.2.2 = Term.atom "false") :
    Elixir.Enum.«flat_map_list/2» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 1)) (Term.list (ss.map stateT)) fun0
      = .ok (Term.list (armsOf ss)) := by
  induction ss with
  | nil => simp [armsOf, Elixir.Enum.«flat_map_list/2»]
  | cons s ss ih =>
    have ih' := ih (fun t ht => hd t (by simp [ht]))
    have h0 := fun0_gen s (hd s (by simp))
    simp only [List.map_cons, Term.list_cons] at ih' ⊢
    by_cases hg : s.2.1 = Term.atom "otherwise"
    · simp [Elixir.Enum.«flat_map_list/2», Lynx.Dispatcher.step, Lynx.Dispatcher.lookup, Lynx.Dispatcher.find, h0, armL, hg, ih', armsOf]
    · simp [Elixir.Enum.«flat_map_list/2», Lynx.Dispatcher.step, Lynx.Dispatcher.lookup, Lynx.Dispatcher.find, h0, armL, hg, ih', armsOf]

theorem is_list_S (ss : List S) : Erlang.erlang.«is_list/1» (Term.list (ss.map stateT)) = .ok Lynx.Term.true := by
  induction ss with
  | nil => simp [Erlang.erlang.«is_list/1»]
  | cons s ss ih =>
    simp only [List.map_cons, Term.list_cons] at ih ⊢
    simp [Erlang.erlang.«is_list/1»] at ih ⊢

theorem flat_gen (d : Nat) (ss : List S) (hd : ∀ s ∈ ss, s.2.2 = Term.atom "true" ∨ s.2.2 = Term.atom "false") :
    Elixir.Enum.«flat_map/2» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 1)) (Term.list (ss.map stateT)) fun0
      = .ok (Term.list (armsOf ss)) := by
  simp [Elixir.Enum.«flat_map/2», is_list_S, flat_list d ss hd, Lynx.Except.guard]

/-- The `:otherwise` fallback: the first such state whose value `find_value` does not skip. -/
noncomputable def fb : List S → Term
  | [] => Term.atom "nil"
  | s :: rest => if s.2.1 = Term.atom "otherwise" ∧ s.1 ≠ Term.atom "nil" ∧ s.1 ≠ Term.atom "false" then s.1 else fb rest

theorem fun1_gen (s : S) :
    Elixir.AshStrangler.Lens.«-collapse_forward/1-fun-1-/1» (stateT s) = .ok (if s.2.1 = Term.atom "otherwise" then s.1 else Term.atom "nil") := by
  obtain ⟨v, g, d⟩ := s
  by_cases hg : g = Term.atom "otherwise"
  · subst hg
    simp [Elixir.AshStrangler.Lens.«-collapse_forward/1-fun-1-/1», stateT, Lynx.Term.getMapKeys, Lynx.Except.guard, Erlang.elixir_erl_pass.«no_parens_remote/2»]
  · simp [Elixir.AshStrangler.Lens.«-collapse_forward/1-fun-1-/1», stateT, hg, Lynx.Term.getMapKeys]

theorem find_gen (d : Nat) (ss : List S) :
    Elixir.Enum.«find_value_list/3» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 1)) (Term.list (ss.map stateT)) (Term.atom "nil") fun1
      = .ok (fb ss) := by
  induction ss with
  | nil => simp [Elixir.Enum.«find_value_list/3», fb]
  | cons s ss ih =>
    simp only [List.map_cons, Term.list_cons] at ih ⊢
    by_cases hg : s.2.1 = Term.atom "otherwise"
    · by_cases hn : s.1 = Term.atom "nil"
      · simp [Elixir.Enum.«find_value_list/3», Lynx.Dispatcher.step, Lynx.Dispatcher.lookup, Lynx.Dispatcher.find, fun1_gen, hg, hn, Lynx.Except.guard, Lynx.Term.isMember, ih, fb]
      · by_cases hf : s.1 = Term.atom "false"
        · simp [Elixir.Enum.«find_value_list/3», Lynx.Dispatcher.step, Lynx.Dispatcher.lookup, Lynx.Dispatcher.find, fun1_gen, hg, hf, Lynx.Except.guard, Lynx.Term.isMember, ih, fb]
        · simp [Elixir.Enum.«find_value_list/3», Lynx.Dispatcher.step, Lynx.Dispatcher.lookup, Lynx.Dispatcher.find, fun1_gen, hg, hn, hf, Lynx.Except.guard, Lynx.Term.isMember, fb]
    · simp [Elixir.Enum.«find_value_list/3», Lynx.Dispatcher.step, Lynx.Dispatcher.lookup, Lynx.Dispatcher.find, fun1_gen, hg, Lynx.Except.guard, Lynx.Term.isMember, ih, fb]

def callB (name : String) (args : Term) : Term := Term.map
  [(atom "__struct__", atom "Elixir.Ash.Query.Call"), (atom "name", atom name), (atom "args", args),
   (atom "operator?", atom "false"), (atom "relationship_path", Term.nil)]

def ifB (g v e : Term) : Term := callB "if" (Term.list [g, Term.list [Term.tuple #[atom "do", v], Term.tuple #[atom "else", e]]])
def ifT (g v e : Term) : Term := callT "if" (Term.list [g, Term.list [Term.tuple #[atom "do", v], Term.tuple #[atom "else", e]]])

theorem eval_perm (n : Nat) (g v e ctx : Term) :
    Elixir.AshStrangler.Eval.«eval/2» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (n + 1)) (ifB g v e) ctx
      = Elixir.AshStrangler.Eval.«eval/2» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (n + 1)) (ifT g v e) ctx := by
  simp [eval_succ_s, Elixir.AshStrangler.Eval.«eval/2», Lynx.Dispatcher.step, Lynx.Term.getMapKeys, ifB, ifT, callB, callT]

def chainB : List Arm → Term → Term
  | [], d => d
  | a :: rest, d => ifB a.1 a.2.2 (chainB rest d)

theorem chainB_gen (d : Nat) (arms : List Arm) (default : Term) (hd : Lit default)
    (hv : ∀ a ∈ arms, Lit a.2.2)
    (hg : ∀ a ∈ arms, (a.2.1 = "true" ∨ a.2.1 = "false" ∨ a.2.1 = "nil") ∧
      ∀ e, Elixir.AshStrangler.Eval.«eval/2» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (e + 3)) a.1 ctx0 = .ok (Term.atom a.2.1)) :
    Elixir.AshStrangler.Eval.«eval/2» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + arms.length + 4)) (chainB arms default) ctx0
      = .ok (pick arms default) := by
  induction arms with
  | nil => simpa [chainB, pick] using eval_lit (d + 3) default ctx0 hd
  | cons a rest ih =>
    obtain ⟨hs, hge⟩ := hg a (by simp)
    have ih' := ih (fun b hb => hv b (by simp [hb])) (fun b hb => hg b (by simp [hb]))
    have hge' := hge (d + rest.length + 1)
    have hva := eval_lit (d + rest.length + 3) a.2.2 ctx0 (hv a (by simp))
    simp only [List.length_cons]
    rw [show d + (rest.length + 1) + 4 = (d + rest.length + 4) + 1 from rfl, chainB, eval_perm]
    simp only [show d + rest.length + 1 + 3 = d + rest.length + 4 from rfl] at hge'
    simp only [show d + rest.length + 3 + 1 = d + rest.length + 4 from rfl] at hva
    rcases hs with hs | hs | hs
    · simp [ifT, pick, callT, eval_succ_s, Elixir.AshStrangler.Eval.«eval/2», Lynx.Dispatcher.step, Lynx.Term.getMapKeys, hs, hge', hva,
        Elixir.Keyword.«get/2», Elixir.Keyword.«get/3», Erlang.lists.«keyfind/3», Erlang.erlang.«==/2»]
    · simp [ifT, pick, callT, eval_succ_s, Elixir.AshStrangler.Eval.«eval/2», Lynx.Dispatcher.step, Lynx.Term.getMapKeys, hs, hge', ih',
        Elixir.Keyword.«get/2», Elixir.Keyword.«get/3», Erlang.lists.«keyfind/3», Erlang.erlang.«==/2»]
    · simp [ifT, pick, callT, eval_succ_s, Elixir.AshStrangler.Eval.«eval/2», Lynx.Dispatcher.step, Lynx.Term.getMapKeys, hs, hge', ih',
        Elixir.Keyword.«get/2», Elixir.Keyword.«get/3», Erlang.lists.«keyfind/3», Erlang.erlang.«==/2»]

abbrev P := Term × Term

def armT (a : P) : Term := Term.tuple #[a.1, a.2]

noncomputable def armP (s : S) : List P := if s.2.1 = Term.atom "otherwise" then [] else [(s.2.1, s.1)]
noncomputable def arms2 (ss : List S) : List P := ss.flatMap armP

theorem armL_eq (s : S) : armL s = (armP s).map armT := by
  unfold armL armP; split <;> simp [armT]

theorem armsOf_eq (ss : List S) : armsOf ss = (arms2 ss).map armT := by
  induction ss with
  | nil => simp [armsOf, arms2]
  | cons s ss ih => simp [armsOf, arms2, List.flatMap_cons, armL_eq] at ih ⊢; exact ih

theorem reverse_gen (d : Nat) (l : List Term) :
    Elixir.Enum.«reverse/1» (Lynx.Dispatcher.ofTable Erlang.program.fun_table d) (Term.list l) = .ok (Term.list l.reverse) := by
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
  · simp [Elixir.Enum.«reverse/1»]
  · simp [Elixir.Enum.«reverse/1»]
  · simp [Elixir.Enum.«reverse/1»]
  · simp [Elixir.Enum.«reverse/1», Term.list_cons]
    rw [Erlang.lists.«reverse/2_lists»]
    simp

theorem fun2_gen (a : P) (acc : Term) :
    Elixir.AshStrangler.Lens.«-collapse_forward/1-fun-2-/2» (armT a) acc = .ok (ifB a.1 a.2 acc) := by
  simp [Elixir.AshStrangler.Lens.«-collapse_forward/1-fun-2-/2», armT, ifB, callB, Elixir.AshStrangler.Lens.«call/2», Elixir.AshStrangler.Lens.«call/3»]

theorem fold_list (d : Nat) (l : List P) (acc : Term) :
    Elixir.Enum.«-reduce/3-lists^foldl/2-/3» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 1)) (Term.list (l.map armT)) acc fun2
      = .ok (l.foldl (fun acc a => ifB a.1 a.2 acc) acc) := by
  induction l generalizing acc with
  | nil => simp [Elixir.Enum.«-reduce/3-lists^foldl/2-/3», Erlang.erlang.«is_function/2», Lynx.Except.guard]
  | cons a l ih =>
    simp only [List.map_cons, Term.list_cons]
    simp [Elixir.Enum.«-reduce/3-lists^foldl/2-/3», Lynx.Dispatcher.step, Lynx.Dispatcher.lookup, Lynx.Dispatcher.find, fun2_gen, armT] at ih ⊢
    exact ih _

theorem is_list_arms (l : List P) : Erlang.erlang.«is_list/1» (Term.list (l.map armT)) = .ok Lynx.Term.true := by
  induction l with
  | nil => simp [Erlang.erlang.«is_list/1»]
  | cons a l ih =>
    simp only [List.map_cons, Term.list_cons] at ih ⊢
    simp [Erlang.erlang.«is_list/1»] at ih ⊢

theorem reduce_gen (d : Nat) (l : List P) (acc : Term) :
    Elixir.Enum.«reduce/3» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 1)) (Term.list (l.map armT)) acc fun2
      = .ok (l.foldl (fun acc a => ifB a.1 a.2 acc) acc) := by
  simp [Elixir.Enum.«reduce/3», is_list_arms, fold_list, Lynx.Except.guard]

def chainP : List P → Term → Term
  | [], d => d
  | a :: rest, d => ifB a.1 a.2 (chainP rest d)

theorem foldl_chainP (l : List P) (d : Term) : l.reverse.foldl (fun acc a => ifB a.1 a.2 acc) d = chainP l d := by
  induction l generalizing d with
  | nil => simp [chainP]
  | cons a l ih => simp [List.foldl_append, chainP, ← ih]

def entryT (ss : List S) : Term := Term.map
  [(atom "__struct__", atom "Elixir.AshStrangler.Collapse"), (atom "__spark_metadata__", atom "nil"),
   (atom "because", atom "nil"), (atom "hit_policy", atom "first"), (atom "read_only?", atom "false"),
   (atom "attribute", atom "s"), (atom "states", Term.list (ss.map stateT))]

theorem cf_gen (d : Nat) (ss : List S) (hd : ∀ s ∈ ss, s.2.2 = Term.atom "true" ∨ s.2.2 = Term.atom "false") :
    Elixir.AshStrangler.Lens.«collapse_forward/1» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 1)) (entryT ss)
      = .ok (chainP (arms2 ss) (fb ss)) := by
  have h1 := flat_gen d ss hd
  rw [armsOf_eq] at h1
  have h2 : Elixir.Enum.«find_value/2» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 1)) (Term.list (ss.map stateT)) fun1 = .ok (fb ss) := by
    simp [Elixir.Enum.«find_value/2», Elixir.Enum.«find_value/3», is_list_S, find_gen, Lynx.Except.guard]
  have h3 := reduce_gen d (arms2 ss).reverse (fb ss)
  simp only [List.map_reverse, foldl_chainP] at h3
  simp [Elixir.AshStrangler.Lens.«collapse_forward/1», entryT, Lynx.Term.getMapKeys, h1, h2, reverse_gen, h3, Erlang.elixir_erl_pass.«no_parens_remote/2»]

noncomputable def pickS : List S → Term → Term
  | [], d => d
  | s :: rest, d => if s.2.1 = Term.atom "true" then s.1 else pickS rest d

def nm : Term → String
  | Term.atom n => n
  | _ => ""

noncomputable def arms3 (ss : List S) : List Arm := (arms2 ss).map fun p => (p.1, nm p.1, p.2)

theorem chainB_arms3 (ss : List S) (d : Term) : chainB (arms3 ss) d = chainP (arms2 ss) d := by
  unfold arms3
  generalize arms2 ss = l
  induction l with
  | nil => simp [chainB, chainP]
  | cons a l ih => simp [chainB, chainP, ih]

theorem pick_arms3 (ss : List S) (d : Term) (hg : ∀ s ∈ ss, s.2.1 = Term.atom "true" ∨ s.2.1 = Term.atom "false" ∨ s.2.1 = Term.atom "nil" ∨ s.2.1 = Term.atom "otherwise") :
    pick (arms3 ss) d = pickS ss d := by
  induction ss with
  | nil => simp [arms3, arms2, pick, pickS]
  | cons s ss ih =>
    have ih' := ih (fun t ht => hg t (by simp [ht]))
    simp only [arms3, arms2, List.flatMap_cons] at ih' ⊢
    by_cases ho : s.2.1 = Term.atom "otherwise"
    · simp [armP, ho, pickS, ih']
    · have hs := hg s (by simp)
      simp only [armP, ho, ite_false, List.map_cons, List.nil_append, List.map_nil, pick, pickS]
      rcases hs with h | h | h | h
      · simp [h, pick, pickS, nm] at ih' ⊢ <;> simp [ih']
      · simp [h, pick, pickS, nm] at ih' ⊢ <;> simp [ih']
      · simp [h, pick, pickS, nm] at ih' ⊢ <;> simp [ih']
      · exact absurd h ho

theorem pick_tr (ss : List S) (default : Term) : «pick/2» (encS ss) default = .ok (pickS ss default) := by
  induction ss with
  | nil => simp [encS, «pick/2», pickS]
  | cons s ss ih =>
    simp only [encS, List.map_cons, Term.list_cons] at ih ⊢
    by_cases h : s.2.1 = Term.atom "true"
    · simp [«pick/2», pickS, h]
    · simp [«pick/2», pickS, h, ih]

theorem ov_tr (ss : List S) : «otherwise_value/1» (encS ss) = .ok (fb ss) := by
  induction ss with
  | nil => simp [encS, «otherwise_value/1», fb]
  | cons s ss ih =>
    simp only [encS, List.map_cons, Term.list_cons] at ih ⊢
    by_cases ho : s.2.1 = Term.atom "otherwise"
    · by_cases hn : s.1 = Term.atom "nil"
      · simp [«otherwise_value/1», fb, ho, hn, Lynx.Term.isMember, ih]
      · by_cases hf : s.1 = Term.atom "false"
        · simp [«otherwise_value/1», fb, ho, hf, Lynx.Term.isMember, ih]
        · simp [«otherwise_value/1», fb, ho, hn, hf, Lynx.Term.isMember]
    · simp [«otherwise_value/1», fb, ho, ih]

theorem has_tr (ss : List S) : «has_arm?/1» (encS ss) = .ok (Term.atom (if arms2 ss = [] then "false" else "true")) := by
  induction ss with
  | nil => simp [encS, «has_arm?/1», arms2]
  | cons s ss ih =>
    simp only [encS, List.map_cons, Term.list_cons] at ih ⊢
    by_cases ho : s.2.1 = Term.atom "otherwise"
    · simp [«has_arm?/1», arms2, armP, ho, List.flatMap_cons] at ih ⊢
      simpa [«has_arm?/1», arms2] using ih
    · simp [«has_arm?/1», arms2, armP, ho, List.flatMap_cons]

theorem value_of (x : Term) (h : «value?/1» x = .ok Lynx.Term.true) : Lit x := by
  intro es hx
  subst hx
  simp [«value?/1», Erlang.erlang.«is_map/1», Erlang.erlang.«is_map_key/2», Erlang.erlang.«not/1», Lynx.Term.true, Lynx.Term.false] at h
  revert h
  cases hl : Lynx.Term.mapLookup es (Term.atom "__struct__") <;> simp

def Gd (g : Term) : Prop := g = Term.atom "true" ∨ g = Term.atom "false" ∨ g = Term.atom "nil" ∨ g = Term.atom "otherwise"

theorem guard_of (g : Term) (h : «guard?/1» g = .ok Lynx.Term.true) : Gd g := by
  simp only [«guard?/1»] at h
  rcases orElse_true _ _ h with h1 | ⟨_, h2⟩
  · rcases orElse_true _ _ h1 with h3 | ⟨_, h4⟩
    · cases g <;> simp [Lynx.Term.isMember, Gd, Lynx.Term.true] at h3 ⊢ <;> first | (refine Classical.byContradiction fun hc => ?_; simp_all; done) | (simp_all; done) | skip
    · cases g <;> simp [Erlang.erlang.«==/2», Gd, Lynx.Term.true] at h4 ⊢ <;> first | (simp_all; done) | skip
  · cases g <;> simp [Erlang.erlang.«==/2», Gd, Lynx.Term.true] at h2 ⊢ <;> first | (simp_all; done) | skip

theorem d2_of (d : Term)
    (h : Except.ok (Lynx.Term.isMember d [Term.atom "true", Term.atom "false"]) = (Except.ok Lynx.Term.true : Except Lynx.Exception Term)) :
    d = Term.atom "true" ∨ d = Term.atom "false" := by
  cases d <;> simp [Lynx.Term.isMember, Lynx.Term.true] at h ⊢ <;> first | (refine Classical.byContradiction fun hc => ?_; simp_all; done) | (simp_all; done) | skip

theorem andAlso_true (l r : Except Lynx.Exception Lynx.Term)
    (h : Lynx.Except.andAlso l r = .ok Lynx.Term.true) : l = .ok Lynx.Term.true ∧ r = .ok Lynx.Term.true := by
  cases l with
  | error e => simp [Lynx.Except.andAlso, bind, Except.bind] at h
  | ok v =>
    simp only [Lynx.Except.andAlso, bind, Except.bind] at h
    split at h <;> simp_all [Lynx.Term.true]

theorem states_of : ∀ (t : Term), «states?/1» t = .ok Term.true →
    ∃ ss : List S, t = encS ss ∧ ∀ s ∈ ss, Lit s.1 ∧ Gd s.2.1 ∧ (s.2.2 = Term.atom "true" ∨ s.2.2 = Term.atom "false")
  | .nil, _ => ⟨[], rfl, by simp⟩
  | .cons x rest, h => by
    cases x with
    | tuple arr =>
      rcases arr with ⟨_ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, cs⟩⟩⟩⟩⟩
      · simp [«states?/1»] at h
      · simp [«states?/1»] at h
      · simp [«states?/1»] at h
      · simp only [«states?/1»] at h
        obtain ⟨h123, h4⟩ := andAlso_true_b true _ _ h
        obtain ⟨h12, h3⟩ := andAlso_true_b true _ _ h123
        obtain ⟨h1, h2⟩ := andAlso_true_b true _ _ h12
        obtain ⟨ss, rfl, hss⟩ := states_of rest h4
        refine ⟨(a, b, c) :: ss, by simp [encS], ?_⟩
        intro q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · exact ⟨value_of a h1, guard_of b h2, d2_of c h3⟩
        · exact hss q hq
      · simp [«states?/1»] at h
    | _ => simp [«states?/1»] at h
  | .integer _, h | .float _, h | .atom _, h | .reference _, h | .function .., h | .pid _, h | .map _, h | .bitstring .., h
  | .tuple _, h => by simp [«states?/1»] at h

theorem mem_arms2 (ss : List S) (p : P) (hp : p ∈ arms2 ss) : ∃ s ∈ ss, s.2.1 ≠ Term.atom "otherwise" ∧ p = (s.2.1, s.1) := by
  induction ss with
  | nil => simp [arms2] at hp
  | cons s ss ih =>
    simp only [arms2, List.flatMap_cons, List.mem_append] at hp
    rcases hp with hp | hp
    · by_cases ho : s.2.1 = Term.atom "otherwise"
      · simp [armP, ho] at hp
      · simp [armP, ho] at hp
        exact ⟨s, by simp, ho, hp⟩
    · obtain ⟨t, ht, h1, h2⟩ := ih hp
      exact ⟨t, by simp [ht], h1, h2⟩

theorem fb_lit (ss : List S) (h : ∀ s ∈ ss, Lit s.1) : Lit (fb ss) := by
  induction ss with
  | nil => intro es hx; simp [fb] at hx
  | cons s ss ih =>
    have ih' := ih (fun t ht => h t (by simp [ht]))
    unfold fb
    split
    · exact h s (by simp)
    · exact ih'

theorem first_tr (ss : List S) : «first_state/1» (encS ss) = .ok (pickS ss (fb ss)) := by
  simp [«first_state/1», ov_tr, pick_tr]

theorem collapse_law (states : Term) (cs : Canonical states)
    (requires : «collapse_forward_first_true:requires/1» states = Except.ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «collapse_forward_first_true:ensures/1» Erlang.program.fun_table depth states = Except.ok Term.true := by
  simp only [«collapse_forward_first_true:requires/1»] at requires
  obtain ⟨r1, r2⟩ := andAlso_true_b true _ _ requires
  obtain ⟨ss, rfl, hss⟩ := states_of states r1
  have hne : chainP (arms2 ss) (fb ss) ≠ Term.atom "nil" := by
    simp only [«defined?/1», has_tr, ov_tr] at r2
    cases harm : arms2 ss with
    | cons a rest => simp [chainP, ifB, callB]
    | nil =>
      simp [harm, Lynx.Except.orElse, Erlang.erlang.«/=/2», Lynx.Term.true, Lynx.Term.false, bind, Except.bind] at r2
      simp [chainP]
      intro e
      simp [e] at r2
  have hdr : ∀ s ∈ ss, s.2.2 = Term.atom "true" ∨ s.2.2 = Term.atom "false" := fun s hs => (hss s hs).2.2
  have hv : ∀ a ∈ arms3 ss, Lit a.2.2 := by
    intro a ha
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
    obtain ⟨s, hs, -, rfl⟩ := mem_arms2 ss p hp
    exact (hss s hs).1
  have hfb : Lit (fb ss) := fb_lit ss (fun s hs => (hss s hs).1)
  have hg : ∀ a ∈ arms3 ss, (a.2.1 = "true" ∨ a.2.1 = "false" ∨ a.2.1 = "nil") ∧
      ∀ e, Elixir.AshStrangler.Eval.«eval/2» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (e + 3)) a.1 ctx0 = .ok (Term.atom a.2.1) := by
    intro a ha
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
    obtain ⟨s, hs, ho, rfl⟩ := mem_arms2 ss p hp
    obtain ⟨-, hgd, -⟩ := hss s hs
    rcases hgd with h | h | h | h
    · have hn : nm s.2.1 = "true" := by rw [h]; rfl
      refine ⟨Or.inl hn, fun e => ?_⟩
      show Elixir.AshStrangler.Eval.«eval/2» _ s.2.1 ctx0 = .ok (Term.atom (nm s.2.1))
      rw [hn, h]
      exact atom_guard "true" (Or.inl rfl) e
    · have hn : nm s.2.1 = "false" := by rw [h]; rfl
      refine ⟨Or.inr (Or.inl hn), fun e => ?_⟩
      show Elixir.AshStrangler.Eval.«eval/2» _ s.2.1 ctx0 = .ok (Term.atom (nm s.2.1))
      rw [hn, h]
      exact atom_guard "false" (Or.inr (Or.inl rfl)) e
    · have hn : nm s.2.1 = "nil" := by rw [h]; rfl
      refine ⟨Or.inr (Or.inr hn), fun e => ?_⟩
      show Elixir.AshStrangler.Eval.«eval/2» _ s.2.1 ctx0 = .ok (Term.atom (nm s.2.1))
      rw [hn, h]
      exact atom_guard "nil" (Or.inr (Or.inr rfl)) e
    · exact absurd h ho
  have hlen : (arms3 ss).length = (arms2 ss).length := by simp [arms3]
  refine ⟨(arms2 ss).length + 4, fun depth hdepth => ?_⟩
  obtain ⟨d, rfl⟩ : ∃ d, depth = d + (arms2 ss).length + 4 := ⟨depth - ((arms2 ss).length + 4), by omega⟩
  have hch := chainB_gen d (arms3 ss) (fb ss) hfb hv hg
  rw [hlen, chainB_arms3, pick_arms3 ss _ (fun s hs => by have := (hss s hs).2.1; exact this)] at hch
  have hf := fwd_eval (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + (arms2 ss).length + 4)) (chainP (arms2 ss) (fb ss)) hne
  simp only [lensT, optsT] at hf
  have hcf := cf_gen (d + (arms2 ss).length + 3) ss hdr
  simp only [show d + (arms2 ss).length + 3 + 1 = d + (arms2 ss).length + 4 from rfl, entryT] at hcf
  simp only [«collapse_forward_first_true:ensures/1», Lynx.apply, build_tr, entryT, first_tr]
  simp [hcf, hf, hch, Erlang.erlang.«=:=/2», Lynx.Term.true]

end Elixir.AshStrangler.LensCollapseGeneral

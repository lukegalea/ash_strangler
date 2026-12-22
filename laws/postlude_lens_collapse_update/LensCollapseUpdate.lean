-- SPDX-FileCopyrightText: 2026 Luke Galea
--
-- SPDX-License-Identifier: MIT

module
public import Lynx
import Lynx.Runner.Elab
public import Elixir.AshStrangler.Eval
public import Elixir.AshStrangler.Lens
public import Elixir.AshStrangler.Laws.LensCollapseUpdateTest
public import Erlang.program
public import Scalar
public import ChainCore
@[expose] public section

set_option maxHeartbeats 8000000
set_option maxRecDepth 200000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Elixir.AshStrangler.LensCollapseUpdate

open Lynx Lynx.Term Elixir.AshStrangler.Scalar
open Elixir.AshStrangler.Laws.LensCollapseUpdateTest
open Elixir.AshStrangler.ChainCore
open Classical

abbrev T := Term.list
def kvT (p : Term × Term) : Term := Term.tuple #[p.1, p.2]
abbrev encKV (kv : List (Term × Term)) : Term := T (kv.map kvT)

theorem encKV_nil : encKV [] = Term.nil := rfl
theorem encKV_cons (p : Term × Term) (kv : List (Term × Term)) : encKV (p :: kv) = Term.cons (kvT p) (encKV kv) := rfl

def IsAtom (x : Term) : Prop := ∃ s : String, x = Term.atom s

theorem eq2_atom (a b : Term) (ha : IsAtom a) (hb : IsAtom b) :
    Erlang.erlang.«==/2» a b = .ok (if a = b then Term.true else Term.false) := by
  obtain ⟨s, rfl⟩ := ha; obtain ⟨t, rfl⟩ := hb
  simp [Erlang.erlang.«==/2», Term.equal_eq_decide, Lynx.Term.true, Lynx.Term.false]

noncomputable def getL (kv : List (Term × Term)) (c : Term) : Term :=
  match kv.find? (fun p => decide (p.1 = c)) with
  | some p => p.2
  | none => Term.atom "nil"

noncomputable def hasL (kv : List (Term × Term)) (c : Term) : Bool := kv.any (fun p => decide (p.1 = c))

theorem get_tr (kv : List (Term × Term)) (c : Term) (hk : ∀ p ∈ kv, IsAtom p.1) (hc : IsAtom c) :
    «get/2» (encKV kv) c = .ok (getL kv c) := by
  induction kv with
  | nil => simp [encKV, T, «get/2», getL]
  | cons p kv ih =>
    have ih' := ih (fun q hq => hk q (by simp [hq]))
    have h1 := hk p (by simp)
    simp only [encKV, List.map_cons, T, Term.list_cons] at ih' ⊢
    by_cases h : p.1 = c
    · simp [«get/2», kvT, eq2_atom _ _ h1 hc, h, getL]
    · simp [«get/2», kvT, eq2_atom _ _ h1 hc, h, ih', getL, List.find?_cons]

theorem has_tr (kv : List (Term × Term)) (c : Term) (hk : ∀ p ∈ kv, IsAtom p.1) (hc : IsAtom c) :
    «has?/2» (encKV kv) c = .ok (Term.atom (if hasL kv c then "true" else "false")) := by
  induction kv with
  | nil => simp [encKV, T, «has?/2», hasL]
  | cons p kv ih =>
    have ih' := ih (fun q hq => hk q (by simp [hq]))
    have h1 := hk p (by simp)
    simp only [encKV, List.map_cons, T, Term.list_cons] at ih' ⊢
    by_cases h : p.1 = c
    · simp [«has?/2», kvT, eq2_atom _ _ h1 hc, h, hasL, Lynx.Except.orElse, Lynx.Term.true]
    · simp [«has?/2», kvT, eq2_atom _ _ h1 hc, h, ih', hasL, Lynx.Except.orElse, Lynx.Term.false] at ih' ⊢


def TriT (x : Term) : Prop := x = Term.atom "true" ∨ x = Term.atom "false" ∨ x = Term.atom "nil"

abbrev DT (d : Nat) : Lynx.Dispatcher := Lynx.Dispatcher.ofTable Erlang.program.fun_table d

def ctxR (es : List (Term × Term)) : Term := Term.map
  [(Term.atom "ref", Term.function Bool.false "Elixir.AshStrangler.Eval" "-forward/3-fun-1-" 1 #[Term.map es]),
   (Term.atom "now", Term.integer 0), (Term.atom "prior", Term.atom "nil")]

theorem ceqA (a b : Term) (ha : IsAtom a) (hb : IsAtom b) :
    compareExact (fuel a b) a b = Ordering.eq ↔ a = b := by
  obtain ⟨s, rfl⟩ := ha; obtain ⟨t, rfl⟩ := hb
  constructor
  · intro h; exact eq_of_canonical (Canonical.atom s) (Canonical.atom t) h
  · intro h; injection h with h; subst h; exact compareExact_self _

def AtomK (kv : List (Term × Term)) : Prop := ∀ p ∈ kv, IsAtom p.1

theorem mapLookup_cons' (p : Term × Term) (l : List (Term × Term)) (c : Term) (hp : IsAtom p.1) (hc : IsAtom c) :
    Lynx.Term.mapLookup (p :: l) c = if p.1 = c then some p.2 else Lynx.Term.mapLookup l c := by
  simp only [Lynx.Term.mapLookup, List.find?_cons, Lynx.Term.equalExact_eq_decide]
  have e := ceqA c p.1 hc hp
  by_cases h : p.1 = c
  · have h' : c = p.1 := h.symm
    simp [h, e.mpr h']
  · have h' : ¬ c = p.1 := fun e => h e.symm
    have hne : ¬ compareExact (fuel c p.1) c p.1 = Ordering.eq := fun x => h' (e.mp x)
    simp [h, hne]

theorem mapLookup_nil' (c : Term) : Lynx.Term.mapLookup [] c = none := by simp [Lynx.Term.mapLookup]

theorem mapLookup_none (kv : List (Term × Term)) (hk : AtomK kv) (c : Term) (hc : IsAtom c) (h : c ∉ kv.map Prod.fst) :
    Lynx.Term.mapLookup kv c = none := by
  induction kv with
  | nil => exact mapLookup_nil' c
  | cons q kv ih =>
    rw [mapLookup_cons' _ _ _ (hk q (by simp)) hc]
    have h1 : q.1 ≠ c := fun e => h (by simp [e])
    have h2 : c ∉ kv.map Prod.fst := fun e => h (by simp [e])
    simp [h1, ih (fun p hp => hk p (by simp [hp])) h2]

theorem mapLookup_append' (kv : List (Term × Term)) (hk : AtomK kv) (c : Term) (hc : IsAtom c) (p : Term × Term) (hp : IsAtom p.1) :
    Lynx.Term.mapLookup (kv ++ [p]) c = (Lynx.Term.mapLookup kv c).or (if p.1 = c then some p.2 else none) := by
  rw [Lynx.Term.mapLookup_append, mapLookup_cons' _ _ _ hp hc, mapLookup_nil']

theorem mapLookup_rev (kv : List (Term × Term)) (hk : AtomK kv) (hnd : (kv.map Prod.fst).Nodup) (c : Term) (hc : IsAtom c) :
    Lynx.Term.mapLookup kv.reverse c = Lynx.Term.mapLookup kv c := by
  induction kv with
  | nil => simp [mapLookup_nil']
  | cons p kv ih =>
    have hnd' : (kv.map Prod.fst).Nodup := (List.nodup_cons.mp (by simpa using hnd)).2
    have hp : p.1 ∉ kv.map Prod.fst := (List.nodup_cons.mp (by simpa using hnd)).1
    have hk' : AtomK kv := fun q hq => hk q (by simp [hq])
    have hp1 : IsAtom p.1 := hk p (by simp)
    have hrk : AtomK kv.reverse := fun q hq => hk' q (by simpa using hq)
    rw [List.reverse_cons, mapLookup_append' _ hrk c hc p hp1, ih hk' hnd', mapLookup_cons' _ _ _ hp1 hc]
    by_cases h : p.1 = c
    · subst h
      simp [mapLookup_none kv hk' p.1 hp1 hp]
    · simp [h]

theorem lookup_row (kv : List (Term × Term)) (hk : AtomK kv) (hnd : (kv.map Prod.fst).Nodup) (c : Term) (hc : IsAtom c) :
    Lynx.Term.mapLookup (Lynx.Term.mapPutAll [] kv) c = if hasL kv c then some (getL kv c) else none := by
  rw [Lynx.Term.mapLookup_mapPutAll, mapLookup_rev kv hk hnd c hc, mapLookup_nil']
  induction kv with
  | nil => simp [hasL, getL, mapLookup_nil']
  | cons p kv ih =>
    have hnd' : (kv.map Prod.fst).Nodup := (List.nodup_cons.mp (by simpa using hnd)).2
    have hk' : AtomK kv := fun q hq => hk q (by simp [hq])
    have hp1 : IsAtom p.1 := hk p (by simp)
    rw [mapLookup_cons' _ _ _ hp1 hc]
    by_cases h : p.1 = c
    · simp [hasL, getL, h]
    · have := ih hk' hnd'
      simp [hasL, getL, h, List.find?_cons] at this ⊢
      simpa [hasL, getL] using this

theorem cmp_true (a : String) (ha : a = "true" ∨ a = "false") :
    Elixir.AshStrangler.Eval.«compare/3» (Term.atom "==") (Term.atom a) (Term.atom "true")
      = .ok (Term.atom (if a = "true" then "true" else "false")) := by
  have hna : Term.atom a ≠ Term.atom "nil" := by rcases ha with rfl | rfl <;> simp
  obtain ⟨s, hs, hs2, he⟩ := cmp_eq_sc (Term.atom a) (Term.atom "true") (Or.inr (Or.inl ⟨a, rfl⟩)) (Or.inr (Or.inl ⟨"true", rfl⟩)) hna (by simp)
  rw [hs]
  have hn : ∀ b : String, (b = "true" ∨ b = "false") → Elixir.AshStrangler.Eval.«normalize/1» (Term.atom b) = .ok (Term.atom b) := by
    intro b hb; rcases hb with rfl | rfl <;>
    simp [Elixir.AshStrangler.Eval.«normalize/1», Lynx.Term.getMapKeys, Erlang.erlang.«is_atom/1», Lynx.Except.guard, Lynx.Except.andAlso, Erlang.erlang.«=:=/2», Erlang.erlang.«=/=/2»]
  rw [hn a ha, hn "true" (Or.inl rfl)] at he
  simp only [bind, Except.bind] at he
  rw [eq2_atom _ _ ⟨a, rfl⟩ ⟨"true", rfl⟩] at he
  rcases ha with rfl | rfl <;> simp [Lynx.Term.true, Lynx.Term.false] at he ⊢ <;> simp [← he]


def refS (c : Term) : Term := Term.map
  [(Term.atom "__struct__", Term.atom "Elixir.Ash.Query.Ref"),
   (Term.atom "bare?", Term.atom "nil"), (Term.atom "combinations?", Term.atom "false"),
   (Term.atom "input?", Term.atom "nil"), (Term.atom "resource", Term.atom "nil"),
   (Term.atom "simple_equality?", Term.atom "nil"), (Term.atom "attribute", c),
   (Term.atom "relationship_path", Term.nil)]

theorem fetch_gen (D : Lynx.Dispatcher) (es : List (Term × Term)) (c x : Term)
    (hl : Lynx.Term.mapLookup es c = some x) (hx : Plain x) :
    Elixir.AshStrangler.Eval.«fetch!/2» D (Term.map es) (Term.tuple #[Term.nil, c]) = .ok x := by
  obtain ⟨h1, h2⟩ := hx
  simp [Elixir.AshStrangler.Eval.«fetch!/2», Erlang.maps.«find/2», hl, h1]

theorem ref_eval (d : Nat) (es : List (Term × Term)) (c x : Term) (ha : IsAtom c)
    (hl : Lynx.Term.mapLookup es c = some x) (hx : Plain x) :
    Elixir.AshStrangler.Eval.«eval/2» (DT (d + 2)) (refS c) (ctxR es) = .ok x := by
  obtain ⟨s, rfl⟩ := ha
  rw [show d + 2 = (d + 1) + 1 from rfl, eval_succ_s]
  simp [Elixir.AshStrangler.Eval.«eval/2», Lynx.Dispatcher.step, Lynx.Term.getMapKeys, refS, ctxR,
    Elixir.AshStrangler.Eval.«-forward/3-fun-1-/2», Lynx.Dispatcher.lookup, Lynx.Dispatcher.find,
    fetch_gen _ es (Term.atom s) x hl hx]


def Ev (E ctx res : Term) (k : Nat) : Prop :=
  ∀ n, k ≤ n → Elixir.AshStrangler.Eval.«eval/2» (DT n) E ctx = .ok res

def beS (op : String) (l r : Term) : Term := Term.map
  [(Term.atom "__struct__", Term.atom "Elixir.Ash.Query.BooleanExpression"), (Term.atom "op", Term.atom op),
   (Term.atom "left", l), (Term.atom "right", r)]

def notS (e : Term) : Term := Term.map
  [(Term.atom "__struct__", Term.atom "Elixir.Ash.Query.Not"), (Term.atom "expression", e)]

def and3S (a b : String) : String :=
  if a = "false" ∨ b = "false" then "false" else if a = "true" ∧ b = "true" then "true" else "nil"
def or3S (a b : String) : String :=
  if a = "true" ∨ b = "true" then "true" else if a = "false" ∧ b = "false" then "false" else "nil"
def not3S (a : String) : String :=
  if a = "true" then "false" else if a = "false" then "true" else "nil"

def TriS (a : String) : Prop := a = "true" ∨ a = "false" ∨ a = "nil"

theorem ev_not (E ctx : Term) (a : String) (k : Nat) (ha : TriS a) (h : Ev E ctx (Term.atom a) k) :
    Ev (notS E) ctx (Term.atom (not3S a)) (k + 1) := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [eval_succ_s]
  have hm := h m (by omega)
  rcases ha with rfl | rfl | rfl <;>
  simp [Elixir.AshStrangler.Eval.«eval/2», Lynx.Dispatcher.step, Lynx.Term.getMapKeys, notS, hm, not3S,
    Elixir.AshStrangler.Eval.«not3/1», Erlang.erlang.«not/1»]

theorem ev_and (L R ctx : Term) (a b : String) (k1 k2 : Nat) (ha : TriS a) (hb : TriS b)
    (hl : Ev L ctx (Term.atom a) k1) (hr : Ev R ctx (Term.atom b) k2) :
    Ev (beS "and" L R) ctx (Term.atom (and3S a b)) (max k1 k2 + 3) := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have h1 := hl (m + 2) (by omega)
  have h2 := hr (m + 1) (by omega)
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
  simp [eval_succ_s, Elixir.AshStrangler.Eval.«eval/2», Lynx.Dispatcher.step, Lynx.Term.getMapKeys, beS, h1, h2,
    Elixir.AshStrangler.Eval.«and3/2», Elixir.AshStrangler.Eval.«-eval/2-fun-0-/2», and3S]

theorem ev_or (L R ctx : Term) (a b : String) (k1 k2 : Nat) (ha : TriS a) (hb : TriS b)
    (hl : Ev L ctx (Term.atom a) k1) (hr : Ev R ctx (Term.atom b) k2) :
    Ev (beS "or" L R) ctx (Term.atom (or3S a b)) (max k1 k2 + 3) := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have h1 := hl (m + 2) (by omega)
  have h2 := hr (m + 1) (by omega)
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
  simp [eval_succ_s, Elixir.AshStrangler.Eval.«eval/2», Lynx.Dispatcher.step, Lynx.Term.getMapKeys, beS, h1, h2,
    Elixir.AshStrangler.Eval.«or3/2», Elixir.AshStrangler.Eval.«-eval/2-fun-1-/2», or3S]


def isNilS (c : Term) : Term := Term.map
  [(Term.atom "__struct__", Term.atom "Elixir.Ash.Query.Call"), (Term.atom "relationship_path", Term.nil),
   (Term.atom "name", Term.atom "is_nil"), (Term.atom "args", Term.cons (refS c) Term.nil),
   (Term.atom "operator?", Term.atom "false")]

def eqTrueS (c : Term) : Term := Term.map
  [(Term.atom "__struct__", Term.atom "Elixir.Ash.Query.Call"), (Term.atom "relationship_path", Term.nil),
   (Term.atom "name", Term.atom "=="), (Term.atom "args", Term.cons (refS c) (Term.cons (Term.atom "true") Term.nil)),
   (Term.atom "operator?", Term.atom "true")]

theorem ev_ref (es : List (Term × Term)) (c x : Term) (ha : IsAtom c)
    (hl : Lynx.Term.mapLookup es c = some x) (hx : Plain x) :
    Ev (refS c) (ctxR es) x 2 := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  exact ref_eval m es c x ha hl hx

theorem ev_isnil (c ctx : Term) (a : String) (k : Nat) (ha : TriS a)
    (h : Ev (refS c) ctx (Term.atom a) k) :
    Ev (isNilS c) ctx (Term.atom (if a = "nil" then "true" else "false")) (k + 1) := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [eval_succ_s]
  have hm := h m (by omega)
  rcases ha with rfl | rfl | rfl <;>
  simp [Elixir.AshStrangler.Eval.«eval/2», Lynx.Dispatcher.step, Lynx.Term.getMapKeys, isNilS, hm,
    eq_nil]

def eqCall (l r : Term) : Term := Term.map
  [(Term.atom "__struct__", Term.atom "Elixir.Ash.Query.Call"), (Term.atom "relationship_path", Term.nil),
   (Term.atom "name", Term.atom "=="), (Term.atom "args", Term.cons l (Term.cons r Term.nil)),
   (Term.atom "operator?", Term.atom "true")]

theorem eval_eq_call (m : Nat) (l r ctx : Term) (hl : l ≠ Term.atom "nil") (hr : r ≠ Term.atom "nil") :
    Elixir.AshStrangler.Eval.«eval/2» (DT (m + 1)) (eqCall l r) ctx =
      (do let a ← Elixir.AshStrangler.Eval.«eval/2» (DT m) l ctx
          let b ← Elixir.AshStrangler.Eval.«eval/2» (DT m) r ctx
          Elixir.AshStrangler.Eval.«compare/3» (Term.atom "==") a b) := by
  rw [eval_succ_s]
  simp (config := {maxSteps := 4000000}) [Elixir.AshStrangler.Eval.«eval/2», Lynx.Dispatcher.step, Lynx.Term.getMapKeys, eqCall]
  iterate 4 (split; all_goals first | (exfalso; simp_all; done) | skip)
  simp_all

theorem ev_eqtrue_t (c ctx : Term) (k : Nat) (h : Ev (refS c) ctx (Term.atom "true") k) :
    Ev (eqTrueS c) ctx (Term.atom "true") (k + 2) := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hm := h (m + 1) (by omega)
  have hlit : Elixir.AshStrangler.Eval.«eval/2» (DT (m + 1)) (Term.atom "true") ctx = .ok (Term.atom "true") :=
    eval_lit m (Term.atom "true") ctx (lit_of_sc (Or.inr (Or.inl ⟨"true", rfl⟩)))
  have e : eqTrueS c = eqCall (refS c) (Term.atom "true") := rfl
  rw [e, eval_eq_call (m + 1) _ _ _ (by simp [refS]) (by simp), hm, hlit]
  simp [cmp_true "true" (Or.inl rfl)]

theorem ev_eqtrue_f (c ctx : Term) (k : Nat) (h : Ev (refS c) ctx (Term.atom "false") k) :
    Ev (eqTrueS c) ctx (Term.atom "false") (k + 2) := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hm := h (m + 1) (by omega)
  have hlit : Elixir.AshStrangler.Eval.«eval/2» (DT (m + 1)) (Term.atom "true") ctx = .ok (Term.atom "true") :=
    eval_lit m (Term.atom "true") ctx (lit_of_sc (Or.inr (Or.inl ⟨"true", rfl⟩)))
  have e : eqTrueS c = eqCall (refS c) (Term.atom "true") := rfl
  rw [e, eval_eq_call (m + 1) _ _ _ (by simp [refS]) (by simp), hm, hlit]
  simp [cmp_true "false" (Or.inr rfl)]

theorem ev_eqtrue_n (c ctx : Term) (k : Nat) (h : Ev (refS c) ctx (Term.atom "nil") k) :
    Ev (eqTrueS c) ctx (Term.atom "nil") (k + 2) := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hm := h (m + 1) (by omega)
  have hlit : Elixir.AshStrangler.Eval.«eval/2» (DT (m + 1)) (Term.atom "true") ctx = .ok (Term.atom "true") :=
    eval_lit m (Term.atom "true") ctx (lit_of_sc (Or.inr (Or.inl ⟨"true", rfl⟩)))
  have e : eqTrueS c = eqCall (refS c) (Term.atom "true") := rfl
  rw [e, eval_eq_call (m + 1) _ _ _ (by simp [refS]) (by simp), hm, hlit]
  simp [Elixir.AshStrangler.Eval.«compare/3»]

theorem ev_eqtrue (c ctx : Term) (a : String) (k : Nat) (ha : TriS a)
    (h : Ev (refS c) ctx (Term.atom a) k) :
    Ev (eqTrueS c) ctx (Term.atom (if a = "true" then "true" else if a = "false" then "false" else "nil")) (k + 2) := by
  rcases ha with rfl | rfl | rfl
  · simpa using ev_eqtrue_t c ctx k h
  · simpa using ev_eqtrue_f c ctx k h
  · simpa using ev_eqtrue_n c ctx k h


theorem col_of (c : Term) (h : «col?/1» c = .ok Term.true) :
    IsAtom c ∧ c ≠ Term.atom "nil" ∧ c ≠ Term.atom "true" ∧ c ≠ Term.atom "false" := by
  simp only [«col?/1»] at h
  obtain ⟨h123, h4⟩ := andAlso_true _ _ h
  obtain ⟨h12, h3⟩ := andAlso_true _ _ h123
  obtain ⟨h1, h2⟩ := andAlso_true _ _ h12
  refine ⟨?_, ?_, ?_, ?_⟩
  · cases c <;> simp [Erlang.erlang.«is_atom/1», IsAtom, Lynx.Term.true, Lynx.Term.false] at h1 ⊢
  · intro e; subst e; simp [Erlang.erlang.«/=/2», Lynx.Term.true, Lynx.Term.false] at h2
  · intro e; subst e; simp [Erlang.erlang.«/=/2», Lynx.Term.true, Lynx.Term.false] at h3
  · intro e; subst e; simp [Erlang.erlang.«/=/2», Lynx.Term.true, Lynx.Term.false] at h4

theorem member_tr (c : Term) (ks : List Term) (hc : IsAtom c) (hk : ∀ k ∈ ks, IsAtom k) :
    «member?/2» c (T ks) = .ok (Term.atom (if c ∈ ks then "true" else "false")) := by
  induction ks with
  | nil => simp [T, «member?/2»]
  | cons k ks ih =>
    have ih' := ih (fun q hq => hk q (by simp [hq]))
    have h1 := hk k (by simp)
    simp only [T, Term.list_cons] at ih' ⊢
    by_cases h : c = k
    · subst h; simp [«member?/2», eq2_atom _ _ hc h1, Lynx.Except.orElse, Lynx.Term.true]
    · have h' : ¬ k = c := fun e => h e.symm
      simp [«member?/2», eq2_atom _ _ hc h1, h, Lynx.Except.orElse, Lynx.Term.false, ih']

def RowOK (kv : List (Term × Term)) : Prop :=
  (kv.map Prod.fst).Nodup ∧ (∀ p ∈ kv, IsAtom p.1) ∧ ∀ p ∈ kv, TriT p.2

theorem getL_tri (kv : List (Term × Term)) (hr : ∀ p ∈ kv, TriT p.2) (c : Term) : TriT (getL kv c) := by
  unfold getL
  cases h : kv.find? (fun p => decide (p.1 = c)) with
  | none => simp [TriT]
  | some p => exact hr p (List.mem_of_find?_eq_some h)

theorem getL_mem (kv : List (Term × Term)) (c : Term) (h : hasL kv c = Bool.true) : c ∈ kv.map Prod.fst := by
  simp [hasL] at h
  obtain ⟨x, hm⟩ := h
  exact List.mem_map.mpr ⟨(c, x), hm, rfl⟩

def tn : Term → String
  | Term.atom s => s
  | _ => ""

theorem tn_of (x : Term) (h : TriT x) : x = Term.atom (tn x) ∧ TriS (tn x) := by
  rcases h with rfl | rfl | rfl <;> simp [tn, TriS]


theorem hasL_of_mem (kv : List (Term × Term)) (c : Term) (h : c ∈ kv.map Prod.fst) : hasL kv c = Bool.true := by
  simp [hasL]
  obtain ⟨p, hp, e⟩ := List.mem_map.mp h
  obtain ⟨a, b⟩ := p
  simp at e; subst e
  exact ⟨b, by simpa using hp⟩

theorem not3_tr (a : String) (ha : TriS a) : «not3/1» (Term.atom a) = .ok (Term.atom (not3S a)) := by
  rcases ha with rfl | rfl | rfl <;> simp [«not3/1», not3S, Erlang.erlang.«not/1»]

theorem and3_tr (a b : String) (ha : TriS a) (hb : TriS b) : «and3/2» (Term.atom a) (Term.atom b) = .ok (Term.atom (and3S a b)) := by
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> simp [«and3/2», and3S]

theorem or3_tr (a b : String) (ha : TriS a) (hb : TriS b) : «or3/2» (Term.atom a) (Term.atom b) = .ok (Term.atom (or3S a b)) := by
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> simp [«or3/2», or3S]

theorem leaf_facts (kv : List (Term × Term)) (hr : RowOK kv) (c : Term) (hg : «col?/1» c = .ok Term.true)
    (hc : «member?/2» c (T (kv.map Prod.fst)) = .ok Term.true) :
    IsAtom c ∧ AtomK kv ∧ hasL kv c = Bool.true ∧ TriT (getL kv c) ∧
      Lynx.Term.mapLookup (Lynx.Term.mapPutAll [] kv) c = some (getL kv c) ∧ «get/2» (encKV kv) c = .ok (getL kv c) := by
  obtain ⟨hca, -, -, -⟩ := col_of c hg
  obtain ⟨hnd, hk, htri⟩ := hr
  have hk' : ∀ k ∈ kv.map Prod.fst, IsAtom k := fun k hk0 => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hk0; exact hk p hp
  rw [member_tr c _ hca hk'] at hc
  have hmem : c ∈ kv.map Prod.fst := by
    refine Classical.byContradiction fun hh => ?_
    simp [hh, Lynx.Term.true] at hc
  have hhas := hasL_of_mem kv c hmem
  refine ⟨hca, hk, hhas, getL_tri kv (fun p hp => htri p hp) c, ?_, get_tr kv c hk hca⟩
  rw [lookup_row kv hk hnd c hca, if_pos hhas]

theorem plain_tri (x : Term) (h : TriT x) : Plain x := by
  obtain ⟨hx, -⟩ := tn_of x h
  exact plain_of_sc (Or.inr (Or.inl ⟨tn x, hx⟩))

theorem not3S_tri (a : String) (ha : TriS a) : TriS (not3S a) := by
  rcases ha with rfl | rfl | rfl <;> simp [not3S, TriS]
theorem and3S_tri (a b : String) (ha : TriS a) (hb : TriS b) : TriS (and3S a b) := by
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> simp [and3S, TriS]
theorem or3S_tri (a b : String) (ha : TriS a) (hb : TriS b) : TriS (or3S a b) := by
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> simp [or3S, TriS]

theorem eval_guard (n : Nat) : ∀ (g : Term), sizeOf g ≤ n → ∀ (kv : List (Term × Term)), RowOK kv →
    «guard?/1» g = .ok Term.true → «gcover?/2» g (T (kv.map Prod.fst)) = .ok Term.true →
    ∃ (G : Term) (k : Nat) (s : String), TriS s ∧ «bg/1» g = .ok G ∧
      «tv/2» g (encKV kv) = .ok (Term.atom s) ∧ Ev G (ctxR (Lynx.Term.mapPutAll [] kv)) (Term.atom s) k := by
  induction n with
  | zero => intro g hg; cases g <;> simp at hg
  | succ n ih =>
    intro g hsz kv hr hg hc
    unfold «guard?/1» at hg
    split at hg
    · rename_i _ c
      simp only [«gcover?/2»] at hc
      obtain ⟨hca, hk, hhas, htri, hlk, hget⟩ := leaf_facts kv hr c hg hc
      generalize getL kv c = x at htri hlk hget
      obtain ⟨hxa, hxs⟩ := tn_of _ htri
      refine ⟨refS c, 2, tn x, hxs, ?_, ?_, ?_⟩
      · simp [«bg/1», refS]
      · simp only [«tv/2»]; rw [hget]; exact congrArg _ hxa
      · have := ev_ref (Lynx.Term.mapPutAll [] kv) c x hca hlk (plain_tri _ htri)
        rw [hxa] at this ⊢
        simpa [tn] using this
    · rename_i _ c
      simp only [«gcover?/2»] at hc
      obtain ⟨hca, hk, hhas, htri, hlk, hget⟩ := leaf_facts kv hr c hg hc
      generalize getL kv c = x at htri hlk hget
      obtain ⟨hxa, hxs⟩ := tn_of _ htri
      have hev := ev_ref _ c x hca hlk (plain_tri _ htri)
      rw [hxa] at hev
      have hin := ev_isnil c (ctxR (Lynx.Term.mapPutAll [] kv)) (tn x) 2 hxs hev
      refine ⟨isNilS c, 3, if tn x = "nil" then "true" else "false", ?_, ?_, ?_, hin⟩
      · split <;> simp [TriS]
      · simp [«bg/1», isNilS, refS]
      · simp only [«tv/2»]
        rcases htri with h | h | h <;> subst h <;> simp [hget, tn, eq_nil, bind, Except.bind]
    · rename_i _ c
      simp only [«gcover?/2»] at hc
      obtain ⟨hca, hk, hhas, htri, hlk, hget⟩ := leaf_facts kv hr c hg hc
      generalize getL kv c = x at htri hlk hget
      obtain ⟨hxa, hxs⟩ := tn_of _ htri
      have hev := ev_ref _ c x hca hlk (plain_tri _ htri)
      rw [hxa] at hev
      have hin := ev_eqtrue c (ctxR (Lynx.Term.mapPutAll [] kv)) (tn x) 2 hxs hev
      refine ⟨eqTrueS c, 4, if tn x = "true" then "true" else if tn x = "false" then "false" else "nil", ?_, ?_, ?_, hin⟩
      · by_cases h1 : tn x = "true" <;> by_cases h2 : tn x = "false" <;> simp [h1, h2, TriS]
      · simp [«bg/1», eqTrueS, refS]
      · simp only [«tv/2»]
        rcases htri with h | h | h <;> subst h <;> simp [hget, tn, eq_nil, bind, Except.bind, Erlang.erlang.«==/2», Lynx.Term.equal_eq_decide, Lynx.Term.true, Lynx.Term.false]
    · rename_i _ g1
      simp only [«gcover?/2»] at hc
      have hs1 : sizeOf g1 ≤ n := by simp at hsz; omega
      obtain ⟨G, k, s, hs, hbg, htv, hev⟩ := ih g1 hs1 kv hr hg hc
      refine ⟨notS G, k + 1, not3S s, not3S_tri s hs, ?_, ?_, ev_not G _ s k hs hev⟩
      · simp [«bg/1», hbg, notS]
      · simp only [«tv/2»]; rw [htv]; simp only [bind, Except.bind]; exact not3_tr s hs
    · rename_i _ g1 g2
      obtain ⟨hg1, hg2⟩ := andAlso_true_b true _ _ hg
      simp only [«gcover?/2»] at hc
      obtain ⟨hc1, hc2⟩ := andAlso_true_b true _ _ hc
      have hs1 : sizeOf g1 ≤ n := by simp at hsz; omega
      have hs2 : sizeOf g2 ≤ n := by simp at hsz; omega
      obtain ⟨G1, k1, s1, hsa, hbg1, htv1, hev1⟩ := ih g1 hs1 kv hr hg1 hc1
      obtain ⟨G2, k2, s2, hsb, hbg2, htv2, hev2⟩ := ih g2 hs2 kv hr hg2 hc2
      refine ⟨beS "and" G1 G2, max k1 k2 + 3, and3S s1 s2, and3S_tri s1 s2 hsa hsb, ?_, ?_, ev_and G1 G2 _ s1 s2 k1 k2 hsa hsb hev1 hev2⟩
      · simp [«bg/1», hbg1, hbg2, beS]
      · simp only [«tv/2»]; rw [htv1, htv2]; simp only [bind, Except.bind]; exact and3_tr s1 s2 hsa hsb
    · rename_i _ g1 g2
      obtain ⟨hg1, hg2⟩ := andAlso_true_b true _ _ hg
      simp only [«gcover?/2»] at hc
      obtain ⟨hc1, hc2⟩ := andAlso_true_b true _ _ hc
      have hs1 : sizeOf g1 ≤ n := by simp at hsz; omega
      have hs2 : sizeOf g2 ≤ n := by simp at hsz; omega
      obtain ⟨G1, k1, s1, hsa, hbg1, htv1, hev1⟩ := ih g1 hs1 kv hr hg1 hc1
      obtain ⟨G2, k2, s2, hsb, hbg2, htv2, hev2⟩ := ih g2 hs2 kv hr hg2 hc2
      refine ⟨beS "or" G1 G2, max k1 k2 + 3, or3S s1 s2, or3S_tri s1 s2 hsa hsb, ?_, ?_, ev_or G1 G2 _ s1 s2 k1 k2 hsa hsb hev1 hev2⟩
      · simp [«bg/1», hbg1, hbg2, beS]
      · simp only [«tv/2»]; rw [htv1, htv2]; simp only [bind, Except.bind]; exact or3_tr s1 s2 hsa hsb
    · simp at hg


abbrev S := Term × Term × List (Term × Term)

def stateT (s : S) : Term := Term.map
  [(Term.atom "__struct__", Term.atom "Elixir.AshStrangler.Collapse.State"), (Term.atom "__spark_metadata__", Term.atom "nil"),
   (Term.atom "derived", Term.atom "false"), (Term.atom "representation", Term.atom "nil"),
   (Term.atom "value", s.1), (Term.atom "when", s.2.1), (Term.atom "set", encKV s.2.2)]

noncomputable def armL (s : S) : List Term := if s.2.1 = Term.atom "otherwise" then [] else [Term.tuple #[s.2.1, s.1]]

noncomputable def armsOf (ss : List S) : List Term := ss.flatMap armL

theorem fun0_gen (s : S) :
    Elixir.AshStrangler.Lens.«-collapse_forward/1-fun-0-/1» (stateT s) = .ok (Term.list (armL s)) := by
  obtain ⟨v, g, d⟩ := s
  by_cases hg : g = Term.atom "otherwise"
  · subst hg
    simp [Elixir.AshStrangler.Lens.«-collapse_forward/1-fun-0-/1», stateT, armL, Lynx.Term.getMapKeys, Erlang.erlang.«/=/2»]
  · simp [Elixir.AshStrangler.Lens.«-collapse_forward/1-fun-0-/1», stateT, armL, hg, Lynx.Term.getMapKeys, Erlang.erlang.«/=/2», Lynx.Except.guard,
      Erlang.elixir_erl_pass.«no_parens_remote/2»]

abbrev fun0 : Term := Term.function Bool.false "Elixir.AshStrangler.Lens" "-collapse_forward/1-fun-0-" 1 #[]
abbrev fun1 : Term := Term.function Bool.false "Elixir.AshStrangler.Lens" "-collapse_forward/1-fun-1-" 1 #[]
abbrev fun2 : Term := Term.function Bool.false "Elixir.AshStrangler.Lens" "-collapse_forward/1-fun-2-" 2 #[]

theorem flat_list (d : Nat) (ss : List S) :
    Elixir.Enum.«flat_map_list/2» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 1)) (Term.list (ss.map stateT)) fun0
      = .ok (Term.list (armsOf ss)) := by
  induction ss with
  | nil => simp [armsOf, Elixir.Enum.«flat_map_list/2»]
  | cons s ss ih =>
    have ih' := ih
    have h0 := fun0_gen s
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

theorem flat_gen (d : Nat) (ss : List S) :
    Elixir.Enum.«flat_map/2» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 1)) (Term.list (ss.map stateT)) fun0
      = .ok (Term.list (armsOf ss)) := by
  simp [Elixir.Enum.«flat_map/2», is_list_S, flat_list d ss, Lynx.Except.guard]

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

def Arm4 := Term × String × Term × Nat

def chainB : List Arm4 → Term → Term
  | [], d => d
  | a :: rest, d => ifB a.1 a.2.2.1 (chainB rest d)

def pick4 : List Arm4 → Term → Term
  | [], d => d
  | a :: rest, d => if a.2.1 = "true" then a.2.2.1 else pick4 rest d

theorem chainB_ev (ctx default : Term) (hd : Lit default) : ∀ (arms : List Arm4),
    (∀ a ∈ arms, Lit a.2.2.1) → (∀ a ∈ arms, TriS a.2.1 ∧ Ev a.1 ctx (Term.atom a.2.1) a.2.2.2) →
    ∃ K, Ev (chainB arms default) ctx (pick4 arms default) K := by
  intro arms
  induction arms with
  | nil =>
    intro _ _
    refine ⟨1, fun n hn => ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simpa [chainB, pick4] using eval_lit m default ctx hd
  | cons a rest ih =>
    intro hv hg
    obtain ⟨hs, hge⟩ := hg a (by simp)
    obtain ⟨K, hK⟩ := ih (fun b hb => hv b (by simp [hb])) (fun b hb => hg b (by simp [hb]))
    have hva := hv a (by simp)
    refine ⟨max a.2.2.2 K + 3, fun n hn => ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    have h1 := hge (m + 2) (by omega)
    have h2 := hK (m + 2) (by omega)
    have h3 := eval_lit (m + 1) a.2.2.1 ctx hva
    rw [chainB, show m + 3 = (m + 2) + 1 from rfl, eval_perm]
    rcases hs with hs | hs | hs
    · simp [ifT, pick4, callT, eval_succ_s, Elixir.AshStrangler.Eval.«eval/2», Lynx.Dispatcher.step, Lynx.Term.getMapKeys, hs, h1, h3,
        Elixir.Keyword.«get/2», Elixir.Keyword.«get/3», Erlang.lists.«keyfind/3», Erlang.erlang.«==/2»]
    · simp [ifT, pick4, callT, eval_succ_s, Elixir.AshStrangler.Eval.«eval/2», Lynx.Dispatcher.step, Lynx.Term.getMapKeys, hs, h1, h2,
        Elixir.Keyword.«get/2», Elixir.Keyword.«get/3», Erlang.lists.«keyfind/3», Erlang.erlang.«==/2»]
    · simp [ifT, pick4, callT, eval_succ_s, Elixir.AshStrangler.Eval.«eval/2», Lynx.Dispatcher.step, Lynx.Term.getMapKeys, hs, h1, h2,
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

theorem cf_gen (d : Nat) (ss : List S) :
    Elixir.AshStrangler.Lens.«collapse_forward/1» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 1)) (entryT ss)
      = .ok (chainP (arms2 ss) (fb ss)) := by
  have h1 := flat_gen d ss
  rw [armsOf_eq] at h1
  have h2 : Elixir.Enum.«find_value/2» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 1)) (Term.list (ss.map stateT)) fun1 = .ok (fb ss) := by
    simp [Elixir.Enum.«find_value/2», Elixir.Enum.«find_value/3», is_list_S, find_gen, Lynx.Except.guard]
  have h3 := reduce_gen d (arms2 ss).reverse (fb ss)
  simp only [List.map_reverse, foldl_chainP] at h3
  simp [Elixir.AshStrangler.Lens.«collapse_forward/1», entryT, Lynx.Term.getMapKeys, h1, h2, reverse_gen, h3, Erlang.elixir_erl_pass.«no_parens_remote/2»]



abbrev C := Term × Term × List (Term × Term)

def encC (cs : List C) : Term := T (cs.map fun s => Term.tuple #[s.1, s.2.1, encKV s.2.2])

def bgOf (g : Term) : Term := match «bg/1» g with | .ok G => G | .error _ => Term.atom "nil"

def toS (c : C) : S := (c.1, bgOf c.2.1, c.2.2)

theorem lit_of (x : Term) (h : «lit?/1» x = .ok Term.true) : TriT x := by
  simp only [«lit?/1»] at h
  rcases orElse_true _ _ h with h1 | ⟨_, h2⟩
  · cases x <;> simp [Lynx.Term.isMember, TriT, Lynx.Term.true] at h1 ⊢ <;>
      first | (refine Classical.byContradiction fun hc => ?_; simp_all; done) | (simp_all; done) | skip
  · cases x <;> simp [Erlang.erlang.«==/2», TriT, Lynx.Term.true] at h2 ⊢ <;> first | (simp_all; done) | skip

theorem set_of : ∀ (t : Term), «set?/1» t = .ok Term.true →
    ∃ kv : List (Term × Term), t = encKV kv ∧ ∀ p ∈ kv, «col?/1» p.1 = .ok Term.true ∧ «lit?/1» p.2 = .ok Term.true
  | .nil, _ => ⟨[], rfl, by simp⟩
  | .cons x rest, h => by
    cases x with
    | tuple arr =>
      rcases arr with ⟨_ | ⟨a, _ | ⟨b, _ | ⟨c, cs⟩⟩⟩⟩
      · simp [«set?/1»] at h
      · simp [«set?/1»] at h
      · simp only [«set?/1»] at h
        obtain ⟨h12, h3⟩ := andAlso_true_b true _ _ h
        obtain ⟨h1, h2⟩ := andAlso_true_b true _ _ h12
        obtain ⟨kv, rfl, hkv⟩ := set_of rest h3
        refine ⟨(a, b) :: kv, by simp [encKV, kvT, T], ?_⟩
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · exact ⟨h1, h2⟩
        · exact hkv p hp
      · simp [«set?/1»] at h
    | _ => simp [«set?/1»] at h
  | .integer _, h | .float _, h | .atom _, h | .reference _, h | .function .., h | .pid _, h | .map _, h | .bitstring .., h
  | .tuple _, h => by simp [«set?/1»] at h

theorem states_of : ∀ (t : Term), «states?/1» t = .ok Term.true →
    ∃ cs : List C, t = encC cs ∧ ∀ c ∈ cs, «val?/1» c.1 = .ok Term.true ∧
      (c.2.1 = Term.atom "otherwise" ∨ «guard?/1» c.2.1 = .ok Term.true) ∧
      ∀ p ∈ c.2.2, «col?/1» p.1 = .ok Term.true ∧ «lit?/1» p.2 = .ok Term.true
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
        obtain ⟨kv, rfl, hkv⟩ := set_of c h3
        refine ⟨(a, b, kv) :: ss, by simp [encC, kvT, T], ?_⟩
        intro q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · refine ⟨h1, ?_, hkv⟩
          rcases orElse_true _ _ h2 with h2a | ⟨_, h2b⟩
          · left; cases b <;> simp [Erlang.erlang.«==/2», Lynx.Term.true] at h2a ⊢ <;> first | (simp_all; done) | skip
          · right; exact h2b
        · exact hss q hq
      · simp [«states?/1»] at h
    | _ => simp [«states?/1»] at h
  | .integer _, h | .float _, h | .atom _, h | .reference _, h | .function .., h | .pid _, h | .map _, h | .bitstring .., h
  | .tuple _, h => by simp [«states?/1»] at h


def keysL (cs : List C) : List Term := cs.flatMap fun c => c.2.2.map Prod.fst

noncomputable def fsL : List Term → List Term → List Term
  | [], _ => []
  | c :: rest, seen => if c ∈ seen then fsL rest seen else c :: fsL rest (c :: seen)

theorem fsL_mem (l seen : List Term) (x : Term) : x ∈ fsL l seen ↔ x ∈ l ∧ x ∉ seen := by
  induction l generalizing seen with
  | nil => simp [fsL]
  | cons c rest ih =>
    by_cases h : c ∈ seen
    · simp only [fsL, h, if_true, ih, List.mem_cons]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨Or.inr h1, h2⟩
      · rintro ⟨h1 | h1, h2⟩
        · exact absurd (h1 ▸ h) h2
        · exact ⟨h1, h2⟩
    · simp only [fsL, h, if_false, List.mem_cons, ih]
      by_cases hx : x = c
      · subst hx; simp [h]
      · simp [hx]

theorem skeys_tr (kv : List (Term × Term)) : «skeys/1» (encKV kv) = .ok (T (kv.map Prod.fst)) := by
  induction kv with
  | nil => simp [encKV, T, «skeys/1»]
  | cons p kv ih =>
    simp only [encKV, List.map_cons, T, Term.list_cons] at ih ⊢
    simp [«skeys/1», kvT, ih]

theorem keys_of_tr (kv : List (Term × Term)) :
    Elixir.AshStrangler.Lens.«keys_of/1» (encKV kv) = .ok (T (kv.map Prod.fst)) := by
  induction kv with
  | nil => simp [encKV, T, Elixir.AshStrangler.Lens.«keys_of/1»]
  | cons p kv ih =>
    simp only [encKV, List.map_cons, T, Term.list_cons] at ih ⊢
    simp [Elixir.AshStrangler.Lens.«keys_of/1», kvT, ih]

theorem all_keys_tr (cs : List C) : «all_keys/1» (encC cs) = .ok (T (keysL cs)) := by
  induction cs with
  | nil => simp [encC, T, «all_keys/1», keysL]
  | cons c cs ih =>
    simp only [encC, List.map_cons, T, Term.list_cons] at ih ⊢
    simp [«all_keys/1», skeys_tr, ih, keysL]

theorem set_keys_tr (cs : List C) :
    Elixir.AshStrangler.Lens.«set_keys/1» (T ((cs.map toS).map stateT)) = .ok (T (keysL cs)) := by
  induction cs with
  | nil => simp [T, Elixir.AshStrangler.Lens.«set_keys/1», keysL]
  | cons c cs ih =>
    simp only [List.map_cons, T, Term.list_cons] at ih ⊢
    have ih' : Elixir.AshStrangler.Lens.«set_keys/1» (T (cs.map (stateT ∘ toS))) = .ok (T (keysL cs)) := by
      simpa [List.map_map] using ih
    obtain ⟨v, g, kv⟩ := c
    cases kv with
    | nil => simp [Elixir.AshStrangler.Lens.«set_keys/1», stateT, toS, Lynx.Term.getMapKeys, keys_of_tr, ih', keysL, T, Erlang.erlang.«++/2», encKV_nil, Elixir.AshStrangler.Lens.«keys_of/1»]
    | cons p kv =>
      have hk := keys_of_tr (p :: kv)
      rw [encKV_cons] at hk
      simp [Elixir.AshStrangler.Lens.«set_keys/1», stateT, toS, Lynx.Term.getMapKeys, hk, ih', keysL, T, encKV_cons]
      rw [Erlang.erlang.«++/2_lists»]
      simp


def AtomL (l : List Term) : Prop := ∀ x ∈ l, IsAtom x

theorem lmember_tr (c : Term) (l : List Term) (hc : IsAtom c) (hl : AtomL l) :
    Erlang.lists.«member/2» c (T l) = .ok (Term.atom (if c ∈ l then "true" else "false")) := by
  have : (∃ x ∈ l, compareExact (fuel x c) x c = Ordering.eq) ↔ c ∈ l := by
    constructor
    · rintro ⟨x, hx, h⟩; have := (ceqA x c (hl x hx) hc).mp h; subst this; exact hx
    · intro h; exact ⟨c, h, compareExact_self _⟩
  simp only [T, Erlang.lists.«member/2_list», this]
  by_cases h : c ∈ l <;> simp [h, Lynx.Term.true, Lynx.Term.false]

theorem lens_fs_tr (l seen : List Term) (hl : AtomL l) (hs : AtomL seen) :
    Elixir.AshStrangler.Lens.«first_seen/2» (T l) (T seen) = .ok (T (fsL l seen)) := by
  induction l generalizing seen with
  | nil => simp [T, Elixir.AshStrangler.Lens.«first_seen/2», fsL]
  | cons c rest ih =>
    have hc : IsAtom c := hl c (by simp)
    have hr : AtomL rest := fun x hx => hl x (by simp [hx])
    simp only [T, Term.list_cons] at ih ⊢
    by_cases h : c ∈ seen
    · simp [Elixir.AshStrangler.Lens.«first_seen/2», lmember_tr c seen hc hs, h, fsL, ih seen hr hs]
    · have hs' : AtomL (c :: seen) := fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hc
        · exact hs x hx
      simp [Elixir.AshStrangler.Lens.«first_seen/2», lmember_tr c seen hc hs, h, fsL, ih (c :: seen) hr hs', T]

theorem spec_fs_tr (l seen : List Term) (hl : AtomL l) (hs : AtomL seen) :
    «first_seen/2» (T l) (T seen) = .ok (T (fsL l seen)) := by
  induction l generalizing seen with
  | nil => simp [T, «first_seen/2», fsL]
  | cons c rest ih =>
    have hc : IsAtom c := hl c (by simp)
    have hr : AtomL rest := fun x hx => hl x (by simp [hx])
    simp only [T, Term.list_cons] at ih ⊢
    by_cases h : c ∈ seen
    · simp [«first_seen/2», member_tr c seen hc hs, h, fsL, ih seen hr hs, Lynx.Except.guard]
    · have hs' : AtomL (c :: seen) := fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hc
        · exact hs x hx
      simp [«first_seen/2», member_tr c seen hc hs, h, fsL, ih (c :: seen) hr hs', T, Lynx.Except.guard]


theorem kwfind_tr (kv : List (Term × Term)) (c : Term) (hk : AtomK kv) (hc : IsAtom c) :
    Erlang.lists.«keyfind/3» c (Term.integer 1) (encKV kv) =
      .ok (if hasL kv c = Bool.true then Term.tuple #[c, getL kv c] else Term.atom "false") := by
  induction kv with
  | nil => simp [encKV, T, Erlang.lists.«keyfind/3», hasL, Term.false]
  | cons p kv ih =>
    have hk' : AtomK kv := fun q hq => hk q (by simp [hq])
    have hp1 : IsAtom p.1 := hk p (by simp)
    have ih' := ih hk'
    obtain ⟨a, b⟩ := p
    obtain ⟨s, rfl⟩ := hp1
    obtain ⟨t, rfl⟩ := hc
    rw [encKV_cons]
    by_cases h : s = t
    · subst h
      simp [Erlang.lists.«keyfind/3», kvT, hasL, getL, Term.equal_eq_decide]
    · have h1 : ¬ (Term.atom s = Term.atom t) := by simpa using h
      simp [Erlang.lists.«keyfind/3», kvT, h, Term.equal_eq_decide] at ih' ⊢
      simpa [hasL, getL, h] using ih'

theorem is_list_T (l : List Term) : Erlang.erlang.«is_list/1» (T l) = .ok Term.true := by
  induction l with
  | nil => simp [T, Erlang.erlang.«is_list/1»]
  | cons a l ih =>
    simp only [T, Term.list_cons] at ih ⊢
    simp [Erlang.erlang.«is_list/1»] at ih ⊢

theorem kwget_tr (kv : List (Term × Term)) (c : Term) (hk : AtomK kv) (hc : IsAtom c) :
    Elixir.Keyword.«get/2» (encKV kv) c = .ok (getL kv c) := by
  obtain ⟨t, rfl⟩ := hc
  by_cases h : hasL kv (Term.atom t) = Bool.true
  · simp [Elixir.Keyword.«get/2», Elixir.Keyword.«get/3», Erlang.erlang.«is_atom/1», Lynx.Except.guard,
      Lynx.Except.andAlso, kwfind_tr kv _ hk ⟨t, rfl⟩, h, Erlang.erlang.«=:=/2», is_list_T]
  · have h' : hasL kv (Term.atom t) = Bool.false := by simpa using h
    have hg : getL kv (Term.atom t) = Term.atom "nil" := by
      unfold getL
      cases hh : kv.find? (fun p => decide (p.1 = Term.atom t)) with
      | none => rfl
      | some p =>
        exfalso
        have := List.find?_some hh
        have hm := List.mem_of_find?_eq_some hh
        simp [hasL] at h'
        exact h' p.1 p.2 (by simpa using hm) (by simpa using this)
    simp [Elixir.Keyword.«get/2», Elixir.Keyword.«get/3», Erlang.erlang.«is_atom/1», Lynx.Except.guard,
      Lynx.Except.andAlso, kwfind_tr kv _ hk ⟨t, rfl⟩, h', hg, is_list_T]

theorem kwfetch_tr (kv : List (Term × Term)) (c : Term) (hk : AtomK kv) (hc : IsAtom c) :
    Elixir.Keyword.«fetch/2» (encKV kv) c =
      .ok (if hasL kv c = Bool.true then Term.tuple #[Term.atom "ok", getL kv c] else Term.atom "error") := by
  obtain ⟨t, rfl⟩ := hc
  by_cases h : hasL kv (Term.atom t) = Bool.true
  · simp [Elixir.Keyword.«fetch/2», Erlang.erlang.«is_atom/1», Lynx.Except.guard,
      Lynx.Except.andAlso, kwfind_tr kv _ hk ⟨t, rfl⟩, h, Erlang.erlang.«=:=/2», is_list_T]
  · have h' : hasL kv (Term.atom t) = Bool.false := by simpa using h
    simp [Elixir.Keyword.«fetch/2», Erlang.erlang.«is_atom/1», Lynx.Except.guard,
      Lynx.Except.andAlso, kwfind_tr kv _ hk ⟨t, rfl⟩, h', is_list_T]


abbrev nameFn : Term :=
  Term.function Bool.false "Elixir.AshStrangler.Laws.LensCollapseUpdateTest" "-lens/1-fun-0-" 1 #[]

def nmT : Term → Term
  | .atom a => Term.bitstring a.toUTF8 0 (Term.Bitstring.valid_aligned _)
  | t => t

theorem name_tr (d : Nat) (c : Term) (hc : IsAtom c) : Lynx.Dispatcher.pure (DT (d + 1)) nameFn #[c] = .ok (nmT c) := by
  obtain ⟨a, rfl⟩ := hc
  simp [Lynx.Dispatcher.pure, Lynx.Dispatcher.step, Lynx.Dispatcher.lookup, Lynx.Dispatcher.find,
    Elixir.AshStrangler.Laws.LensCollapseUpdateTest.«-lens/1-fun-0-/1», Erlang.erlang.«atom_to_binary/1»,
    Erlang.erlang.«atom_to_binary/2», nmT]

def holdN (c fbv : Term) : Term := callB "strangler_hold" (T [nmT c, fbv])

noncomputable def cellExpr (kv : List (Term × Term)) (c fbv : Term) : Term :=
  if hasL kv c = Bool.true then getL kv c else holdN c fbv

theorem touch_tr (x : Term) (h : TriT x) : Elixir.AshStrangler.Dsl.Combinators.«touch?/1» x = .ok (Term.atom "false") := by
  rcases h with rfl | rfl | rfl <;> simp [Elixir.AshStrangler.Dsl.Combinators.«touch?/1», Erlang.erlang.«==/2», Term.equal_eq_decide, Lynx.Term.compare_step, Lynx.Term.Compare.compareStep]

theorem cvalue_tr (d : Nat) (entry nm x c : Term) (h : TriT x) :
    Elixir.AshStrangler.Lens.«collapse_value/4» (DT d) entry nm x c = .ok x := by
  simp [Elixir.AshStrangler.Lens.«collapse_value/4», touch_tr x h, Lynx.Except.guard, Lynx.Term.isMember]

theorem hold_tr (d : Nat) (c fbv : Term) (hc : IsAtom c) :
    Elixir.AshStrangler.Lens.«hold/3» (DT (d + 1)) nameFn c fbv = .ok (holdN c fbv) := by
  simp [Elixir.AshStrangler.Lens.«hold/3», name_tr d c hc, holdN, callB, T, Elixir.AshStrangler.Lens.«call/2», Elixir.AshStrangler.Lens.«call/3», Elixir.AshStrangler.Laws.LensCollapseUpdateTest.«-lens/1-fun-0-/1»]


theorem soh_tr (d : Nat) (entry c fbv : Term) (kv : List (Term × Term)) (hk : AtomK kv) (hc : IsAtom c)
    (hv : ∀ p ∈ kv, TriT p.2) :
    Elixir.AshStrangler.Lens.«set_or_hold/5» (DT (d + 1)) entry nameFn (encKV kv) c fbv = .ok (cellExpr kv c fbv) := by
  by_cases h : hasL kv c = Bool.true
  · have hx := getL_tri kv hv c
    simp [Elixir.AshStrangler.Lens.«set_or_hold/5», kwfetch_tr kv c hk hc, h, cellExpr, cvalue_tr (d + 1) entry nameFn _ c hx]
  · have h' : hasL kv c = Bool.false := by simpa using h
    simp [Elixir.AshStrangler.Lens.«set_or_hold/5», kwfetch_tr kv c hk hc, h, h', cellExpr, hold_tr _ _ _ hc]

theorem encKV_ne (kv : List (Term × Term)) : encKV kv ≠ Term.atom "false" ∧ encKV kv ≠ Term.atom "nil" := by
  cases kv <;> simp [encKV_nil, encKV_cons]

theorem pair_tr (d : Nat) (s : S) (entry c fbv : Term) (hk : AtomK s.2.2) (hc : IsAtom c)
    (hv : ∀ p ∈ s.2.2, TriT p.2) :
    Elixir.AshStrangler.Lens.«collapse_pair/5» (DT (d + 1)) (stateT s) entry nameFn c fbv =
      .ok (T (if s.2.1 = Term.atom "otherwise" then [] else [Term.tuple #[s.1, cellExpr s.2.2 c fbv]])) := by
  obtain ⟨v, g, kv⟩ := s
  by_cases hg : g = Term.atom "otherwise"
  · subst hg
    simp [Elixir.AshStrangler.Lens.«collapse_pair/5», stateT, Lynx.Term.getMapKeys, Erlang.erlang.«/=/2», T]
  · obtain ⟨n1, n2⟩ := encKV_ne kv
    simp [Elixir.AshStrangler.Lens.«collapse_pair/5», stateT, Lynx.Term.getMapKeys, Erlang.erlang.«/=/2», hg, Lynx.Except.guard,
      soh_tr d entry c fbv kv hk hc hv, T, Erlang.elixir_erl_pass.«no_parens_remote/2», n1, n2]

noncomputable def pairsL (ss : List S) (c fbv : Term) : List Term :=
  ss.flatMap fun s => if s.2.1 = Term.atom "otherwise" then [] else [Term.tuple #[s.1, cellExpr s.2.2 c fbv]]

theorem pairs_tr (d : Nat) (ss : List S) (entry c fbv : Term) (hk : ∀ s ∈ ss, AtomK s.2.2) (hc : IsAtom c)
    (hv : ∀ s ∈ ss, ∀ p ∈ s.2.2, TriT p.2) :
    Elixir.AshStrangler.Lens.«collapse_pairs/5» (DT (d + 1)) (T (ss.map stateT)) entry nameFn c fbv = .ok (T (pairsL ss c fbv)) := by
  induction ss with
  | nil => simp [T, Elixir.AshStrangler.Lens.«collapse_pairs/5», pairsL]
  | cons s ss ih =>
    have ih' := ih (fun t ht => hk t (by simp [ht])) (fun t ht => hv t (by simp [ht]))
    have hp := pair_tr d s entry c fbv (hk s (by simp)) hc (hv s (by simp))
    simp only [T, List.map_cons, Term.list_cons] at ih' ⊢
    by_cases hg : s.2.1 = Term.atom "otherwise"
    · simp [Elixir.AshStrangler.Lens.«collapse_pairs/5», hp, hg, ih', pairsL, T, Erlang.erlang.«++/2»]
    · simp [Elixir.AshStrangler.Lens.«collapse_pairs/5», hp, hg, ih', pairsL, T, Erlang.erlang.«++/2»]


theorem otherwise_states_tr (ss : List S) :
    Elixir.AshStrangler.Lens.«otherwise_states/1» (T (ss.map stateT)) =
      .ok (T ((ss.filter fun s => decide (s.2.1 = Term.atom "otherwise")).map stateT)) := by
  induction ss with
  | nil => simp [T, Elixir.AshStrangler.Lens.«otherwise_states/1»]
  | cons s ss ih =>
    simp only [T, List.map_cons, Term.list_cons] at ih ⊢
    obtain ⟨v, g, kv⟩ := s
    by_cases hg : g = Term.atom "otherwise"
    · simp [Elixir.AshStrangler.Lens.«otherwise_states/1», stateT, Lynx.Term.getMapKeys, hg, List.filter_cons, ih]
    · simp [Elixir.AshStrangler.Lens.«otherwise_states/1», stateT, Lynx.Term.getMapKeys, hg, List.filter_cons, ih]

def refA (c : Term) : Term := Term.map
  [(Term.atom "__struct__", Term.atom "Elixir.Ash.Query.Ref"), (Term.atom "bare?", Term.atom "nil"),
   (Term.atom "combinations?", Term.atom "false"), (Term.atom "input?", Term.atom "nil"),
   (Term.atom "simple_equality?", Term.atom "nil"), (Term.atom "attribute", c),
   (Term.atom "relationship_path", Term.nil), (Term.atom "resource", Term.atom "nil")]

def scNode (pairs : List Term) (fbv : Term) : Term := callB "strangler_case" (T [refA (Term.atom "s"), T pairs, fbv])

theorem cw_tr (d : Nat) (ss : List S) (o : S) (ho : ss.filter (fun s => decide (s.2.1 = Term.atom "otherwise")) = [o])
    (hk : ∀ s ∈ ss, AtomK s.2.2) (hv : ∀ s ∈ ss, ∀ p ∈ s.2.2, TriT p.2) (c : Term) (hc : IsAtom c) :
    Elixir.AshStrangler.Lens.«collapse_write/3» (DT (d + 1)) (entryT ss) nameFn c =
      .ok (scNode (pairsL ss c (getL o.2.2 c)) (getL o.2.2 c)) := by
  have hoss : o ∈ ss := (List.mem_filter.mp (show o ∈ ss.filter (fun s => decide (s.2.1 = Term.atom "otherwise")) by simp [ho])).1
  have hot : o.2.1 = Term.atom "otherwise" := by
    have : o ∈ ss.filter (fun s => decide (s.2.1 = Term.atom "otherwise")) := by simp [ho]
    simpa using (List.mem_filter.mp this).2
  obtain ⟨n1, n2⟩ := encKV_ne o.2.2
  have hx := getL_tri o.2.2 (fun p hp => hv o hoss p hp) c
  obtain ⟨ov, og, okv⟩ := o
  simp only at hot
  subst hot
  simp [Elixir.AshStrangler.Lens.«collapse_write/3», entryT, Lynx.Term.getMapKeys, otherwise_states_tr, ho, T, stateT,
    Erlang.elixir_erl_pass.«no_parens_remote/2», n1, n2, kwget_tr okv c (hk _ hoss) hc, cvalue_tr (d + 1) _ _ _ c hx,
    pairs_tr d ss _ c (getL okv c) hk hc hv, scNode, callB, Elixir.AshStrangler.Lens.«attr_ref/1», refA,
    Elixir.AshStrangler.Lens.«call/2», Elixir.AshStrangler.Lens.«call/3», Erlang.erlang.«==/2»]


noncomputable def writesL (ss : List S) (o : S) (cols : List Term) : List Term :=
  cols.map fun c => Term.tuple #[c, scNode (pairsL ss c (getL o.2.2 c)) (getL o.2.2 c)]

theorem cwr_tr (d : Nat) (ss : List S) (o : S) (ho : ss.filter (fun s => decide (s.2.1 = Term.atom "otherwise")) = [o])
    (hk : ∀ s ∈ ss, AtomK s.2.2) (hv : ∀ s ∈ ss, ∀ p ∈ s.2.2, TriT p.2) (cols : List Term) (hcols : AtomL cols) :
    Elixir.AshStrangler.Lens.«column_writes/3» (DT (d + 1)) (T cols) (entryT ss) nameFn = .ok (T (writesL ss o cols)) := by
  induction cols with
  | nil => simp [T, Elixir.AshStrangler.Lens.«column_writes/3», writesL]
  | cons c cols ih =>
    have ih' := ih (fun x hx => hcols x (by simp [hx]))
    have hc := hcols c (by simp)
    simp only [T, List.map_cons, Term.list_cons] at ih' ⊢
    simp [Elixir.AshStrangler.Lens.«column_writes/3», cw_tr d ss o ho hk hv c hc, ih', writesL, T]

theorem set_keys_tr' (cs : List C) :
    Elixir.AshStrangler.Lens.«set_keys/1» (T (cs.map (stateT ∘ toS))) = .ok (T (keysL cs)) := by
  simpa [List.map_map] using set_keys_tr cs

theorem lens_fs_tr0 (l : List Term) (hl : AtomL l) :
    Elixir.AshStrangler.Lens.«first_seen/2» (T l) Term.nil = .ok (T (fsL l [])) :=
  lens_fs_tr l [] hl (fun x hx => by simp at hx)

theorem cc_tr (cs : List C) (hat : AtomL (keysL cs)) :
    Elixir.AshStrangler.Lens.«collapse_columns/1» (entryT (cs.map toS)) = .ok (T (fsL (keysL cs) [])) := by
  simp [Elixir.AshStrangler.Lens.«collapse_columns/1», entryT, Lynx.Term.getMapKeys, set_keys_tr', lens_fs_tr0 _ hat, T]

theorem cws_tr (d : Nat) (cs : List C) (o : S) (ho : (cs.map toS).filter (fun s => decide (s.2.1 = Term.atom "otherwise")) = [o])
    (hat : AtomL (keysL cs)) (hk : ∀ s ∈ cs.map toS, AtomK s.2.2) (hv : ∀ s ∈ cs.map toS, ∀ p ∈ s.2.2, TriT p.2) :
    Elixir.AshStrangler.Lens.«collapse_writes/2» (DT (d + 1)) (entryT (cs.map toS)) nameFn =
      .ok (T (writesL (cs.map toS) o (fsL (keysL cs) []))) := by
  have hcols : AtomL (fsL (keysL cs) []) := fun x hx => hat x ((fsL_mem _ _ _).mp hx).1
  simp [Elixir.AshStrangler.Lens.«collapse_writes/2», cc_tr cs hat, cwr_tr d (cs.map toS) o ho hk hv _ hcols, T]


def WF (cs : List C) : Prop := ∀ c ∈ cs, «val?/1» c.1 = .ok Term.true ∧
  (c.2.1 = Term.atom "otherwise" ∨ «guard?/1» c.2.1 = .ok Term.true) ∧
  ∀ p ∈ c.2.2, «col?/1» p.1 = .ok Term.true ∧ «lit?/1» p.2 = .ok Term.true

theorem bg_ok (n : Nat) : ∀ (g : Term), sizeOf g ≤ n → «guard?/1» g = .ok Term.true → ∃ es, «bg/1» g = .ok (Term.map es) := by
  induction n with
  | zero => intro g hg; cases g <;> simp at hg
  | succ n ih =>
    intro g hsz hg
    unfold «guard?/1» at hg
    split at hg
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
    · rename_i _ g1
      have hs1 : sizeOf g1 ≤ n := by simp at hsz; omega
      obtain ⟨es, hes⟩ := ih g1 hs1 hg
      exact ⟨[(Term.atom "__struct__", Term.atom "Elixir.Ash.Query.Not"), (Term.atom "expression", Term.map es)], by simp [«bg/1», hes]⟩
    · rename_i _ g1 g2
      obtain ⟨hg1, hg2⟩ := andAlso_true_b true _ _ hg
      have hs1 : sizeOf g1 ≤ n := by simp at hsz; omega
      have hs2 : sizeOf g2 ≤ n := by simp at hsz; omega
      obtain ⟨e1, h1⟩ := ih g1 hs1 hg1
      obtain ⟨e2, h2⟩ := ih g2 hs2 hg2
      exact ⟨[(Term.atom "__struct__", Term.atom "Elixir.Ash.Query.BooleanExpression"), (Term.atom "op", Term.atom "and"),
        (Term.atom "left", Term.map e1), (Term.atom "right", Term.map e2)], by simp [«bg/1», h1, h2]⟩
    · rename_i _ g1 g2
      obtain ⟨hg1, hg2⟩ := andAlso_true_b true _ _ hg
      have hs1 : sizeOf g1 ≤ n := by simp at hsz; omega
      have hs2 : sizeOf g2 ≤ n := by simp at hsz; omega
      obtain ⟨e1, h1⟩ := ih g1 hs1 hg1
      obtain ⟨e2, h2⟩ := ih g2 hs2 hg2
      exact ⟨[(Term.atom "__struct__", Term.atom "Elixir.Ash.Query.BooleanExpression"), (Term.atom "op", Term.atom "or"),
        (Term.atom "left", Term.map e1), (Term.atom "right", Term.map e2)], by simp [«bg/1», h1, h2]⟩
    · simp at hg

theorem bgOf_facts (g : Term) (h : g = Term.atom "otherwise" ∨ «guard?/1» g = .ok Term.true) :
    «bg/1» g = .ok (bgOf g) ∧ (bgOf g = Term.atom "otherwise" ↔ g = Term.atom "otherwise") := by
  rcases h with rfl | h
  · simp [«bg/1», bgOf]
  · obtain ⟨es, hes⟩ := bg_ok _ g (Nat.le_refl _) h
    have hg : g ≠ Term.atom "otherwise" := by intro e; subst e; simp [«guard?/1»] at h
    simp [bgOf, hes, hg]

theorem build_tr (cs : List C) (h : WF cs) :
    «build/1» (encC cs) = .ok (T ((cs.map toS).map stateT)) := by
  induction cs with
  | nil => simp [encC, T, «build/1»]
  | cons c cs ih =>
    have ih' := ih (fun x hx => h x (by simp [hx]))
    obtain ⟨-, hg, -⟩ := h c (by simp)
    obtain ⟨hb, -⟩ := bgOf_facts _ hg
    simp only [encC, List.map_cons, T, Term.list_cons] at ih' ⊢
    simp [«build/1», hb, ih', toS, stateT]

noncomputable def ocL (cs : List C) : Nat := (cs.filter fun c => decide (c.2.1 = Term.atom "otherwise")).length

theorem oc_tr (cs : List C) : «otherwise_count/1» (encC cs) = .ok (Term.integer (ocL cs)) := by
  induction cs with
  | nil => simp [encC, T, «otherwise_count/1», ocL]
  | cons c cs ih =>
    simp only [encC, List.map_cons, T, Term.list_cons] at ih ⊢
    obtain ⟨v, g, kv⟩ := c
    by_cases hg : g = Term.atom "otherwise"
    · subst hg
      simp [«otherwise_count/1», ih, ocL, List.filter_cons, Erlang.erlang.«+/2», kvT]
      omega
    · simp [«otherwise_count/1», ih, ocL, List.filter_cons, hg, kvT]


abbrev Tr := Term × Term × Term

def encP3 (ps : List Tr) : Term := T (ps.map fun t => Term.tuple #[t.1, t.2.1])

abbrev caseClos (ctx subj : Term) : Term :=
  Term.function Bool.false "Elixir.AshStrangler.Eval" "-eval/2-fun-7-" 1 #[ctx, subj]

theorem case_fun (d : Nat) (ctx subj m r : Term) (hl : Lit m)
    (s : String) (hs : Elixir.AshStrangler.Eval.«compare/3» (Term.atom "==") subj m = .ok (Term.atom s))
    (hs3 : s = "true" ∨ s = "false" ∨ s = "nil") :
    Elixir.AshStrangler.Eval.«-eval/2-fun-7-/3» (DT (d + 1)) ctx subj (Term.tuple #[m, r]) =
      .ok (if s = "true" then Term.tuple #[Term.atom "match", r] else Term.atom "nil") := by
  have he := eval_lit d m ctx hl
  rcases hs3 with rfl | rfl | rfl <;>
  simp [Elixir.AshStrangler.Eval.«-eval/2-fun-7-/3», he, hs, Erlang.erlang.«==/2»]

noncomputable def hit3 (subj : Term) (ps : List Tr) : Option Tr := ps.find? (fun p => decide (subj = p.1))

noncomputable def hit3T (subj : Term) (ps : List Tr) : Term :=
  match hit3 subj ps with
  | some p => Term.tuple #[Term.atom "match", p.2.1]
  | none => Term.atom "no_match"

theorem fv3 (d : Nat) (ctx subj : Term) (ps : List Tr)
    (hl : ∀ p ∈ ps, Lit p.1)
    (hc : ∀ p ∈ ps, ∃ s : String, Elixir.AshStrangler.Eval.«compare/3» (Term.atom "==") subj p.1 = .ok (Term.atom s) ∧
        (s = "true" ∨ s = "false" ∨ s = "nil") ∧ (s = "true" ↔ subj = p.1)) :
    Elixir.Enum.«find_value_list/3» (DT (d + 2)) (encP3 ps) (Term.atom "no_match") (caseClos ctx subj)
      = .ok (hit3T subj ps) := by
  induction ps with
  | nil => simp [encP3, T, Elixir.Enum.«find_value_list/3», hit3T, hit3]
  | cons p ps ih =>
    obtain ⟨m, r, w⟩ := p
    obtain ⟨s, hs, hs3, hiff⟩ := hc (m, r, w) (by simp)
    have hcase := case_fun d ctx subj m r (hl (m, r, w) (by simp)) s hs hs3
    have ih' := ih (fun q hq => hl q (by simp [hq])) (fun q hq => hc q (by simp [hq]))
    simp only [encP3, List.map_cons, T, Term.list_cons] at ih' ⊢
    simp [Term.list_cons, Elixir.Enum.«find_value_list/3», Lynx.Dispatcher.step, Lynx.Dispatcher.lookup, Lynx.Dispatcher.find]
    simp only [hcase]
    by_cases ht : s = "true"
    · have hm : subj = m := hiff.mp ht
      simp [ht, hit3T, hit3, List.find?_cons, hm]
    · have hm : ¬ subj = m := fun h => ht (hiff.mpr h)
      have ih2 := ih'
      simp [ht, hm, hit3T, hit3, List.find?_cons] at ih2 ⊢
      simp [ih2]

theorem is_list_encP3 (ps : List Tr) : Erlang.erlang.«is_list/1» (encP3 ps) = .ok Term.true := is_list_T _

noncomputable def sc3Val (subj : Term) (ps : List Tr) (fbv : Term) : Term :=
  match hit3 subj ps with
  | some p => p.2.2
  | none => fbv

def scNode3 (ps : List Tr) (fbv : Term) : Term := scNode (ps.map fun t => Term.tuple #[t.1, t.2.1]) fbv

theorem refA_ev (d : Nat) (v P : Term) (hv : Plain v) :
    Elixir.AshStrangler.Eval.«eval/2» (DT (d + 2)) (refA (Term.atom "s"))
      (Term.map [(Term.atom "ref", Term.function Bool.false "Elixir.AshStrangler.Eval" "-put/3-fun-0-" 1 #[Term.map [(Term.atom "s", v)]]),
        (Term.atom "now", Term.integer 0), (Term.atom "prior", P)]) = .ok v := by
  rw [show d + 2 = (d + 1) + 1 from rfl, eval_succ_s]
  simp [Elixir.AshStrangler.Eval.«eval/2», Lynx.Dispatcher.step, Lynx.Term.getMapKeys, refA,
    Elixir.AshStrangler.Eval.«-put/3-fun-0-/2», Lynx.Dispatcher.lookup, Lynx.Dispatcher.find,
    fetch_plain _ "s" v hv, Lynx.Term.mapLookup]


theorem eval_case3 (K : Nat) (ps : List Tr) (fbv ctx subj : Term) (hfb : Lit fbv) (hfn : fbv ≠ Term.atom "none")
    (hsub : ∀ m, Elixir.AshStrangler.Eval.«eval/2» (DT (m + 2)) (refA (Term.atom "s")) ctx = .ok subj)
    (hl : ∀ p ∈ ps, Lit p.1)
    (hc : ∀ p ∈ ps, ∃ s : String, Elixir.AshStrangler.Eval.«compare/3» (Term.atom "==") subj p.1 = .ok (Term.atom s) ∧
        (s = "true" ∨ s = "false" ∨ s = "nil") ∧ (s = "true" ↔ subj = p.1))
    (hr : ∀ p ∈ ps, Ev p.2.1 ctx p.2.2 K) :
    Ev (scNode3 ps fbv) ctx (sc3Val subj ps fbv) (K + 3) := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have hfv : Elixir.Enum.«find_value_list/3» (DT (m + 2)) (T (ps.map fun t => Term.tuple #[t.1, t.2.1])) (Term.atom "no_match") (caseClos ctx subj) = .ok (hit3T subj ps) := fv3 m ctx subj ps hl hc
  rw [eval_succ_s]
  simp only [scNode3, scNode, callB, T]
  simp [Term.list_cons, Elixir.AshStrangler.Eval.«eval/2», Lynx.Dispatcher.step, Lynx.Term.getMapKeys, hsub m,
    Elixir.Enum.«find_value/3», is_list_T, hfv, Lynx.Except.guard]
  cases hh : hit3 subj ps with
  | none => simp [hit3T, hh, sc3Val, eval_lit (m + 1) fbv ctx hfb, Erlang.erlang.«==/2», hfn]
  | some p =>
    have hmem : p ∈ ps := List.mem_of_find?_eq_some (show ps.find? (fun q => decide (subj = q.1)) = some p from hh)
    have := hr p hmem (m + 2) (by omega)
    simp [hit3T, hh, sc3Val, this]


def lensM (F W : Term) : Term := Term.map
  [(Term.atom "__struct__", Term.atom "Elixir.AshStrangler.Lens"), (Term.atom "attribute", Term.atom "nil"),
   (Term.atom "because", Term.atom "nil"), (Term.atom "combinator", Term.atom "nil"),
   (Term.atom "entry", Term.atom "nil"), (Term.atom "invertible", Term.atom "nil"),
   (Term.atom "opaque?", Term.atom "false"), (Term.atom "read_only?", Term.atom "false"),
   (Term.atom "subtypes", Term.nil), (Term.atom "type", Term.atom "nil"),
   (Term.atom "forward", F), (Term.atom "writes", W), (Term.atom "sources", Term.nil)]

abbrev putClos (ctx : Term) : Term := Term.function Bool.false "Elixir.AshStrangler.Eval" "-put/3-fun-1-" 1 #[ctx]

theorem put_map (d K : Nat) (ctx : Term) (ws : List Tr) (hr : ∀ w ∈ ws, Ev w.2.1 ctx w.2.2 K) (hd : K ≤ d) :
    Elixir.Enum.«-map/2-lists^map/1-/2» (DT (d + 1)) (T (ws.map fun w => Term.tuple #[w.1, w.2.1])) (putClos ctx)
      = .ok (T (ws.map fun w => Term.tuple #[w.1, w.2.2])) := by
  induction ws with
  | nil => simp [T, Elixir.Enum.«-map/2-lists^map/1-/2», Erlang.erlang.«is_function/2», Lynx.Except.guard]
  | cons w ws ih =>
    have ih' := ih (fun x hx => hr x (by simp [hx]))
    have hw := hr w (by simp) d hd
    simp only [T, List.map_cons, Term.list_cons] at ih' ⊢
    simp [Elixir.Enum.«-map/2-lists^map/1-/2», Lynx.Dispatcher.step, Lynx.Dispatcher.lookup, Lynx.Dispatcher.find,
      Elixir.AshStrangler.Eval.«-put/3-fun-1-/2», hw, ih']

def optsN : Term := Term.list [Term.tuple #[Term.atom "now", Term.integer 0]]
def optsPr (P : Term) : Term := Term.list [Term.tuple #[Term.atom "now", Term.integer 0], Term.tuple #[Term.atom "prior", P]]

def ctxPut (v P : Term) : Term := Term.map
  [(Term.atom "ref", Term.function Bool.false "Elixir.AshStrangler.Eval" "-put/3-fun-0-" 1 #[Term.map [(Term.atom "s", v)]]),
   (Term.atom "now", Term.integer 0), (Term.atom "prior", P)]

theorem put_tr_N (d K : Nat) (F : Term) (ws : List Tr) (hne : ws ≠ []) (v : Term)
    (hr : ∀ w ∈ ws, Ev w.2.1 (ctxPut v (Term.atom "nil")) w.2.2 K) (hd : K ≤ d) :
    Elixir.AshStrangler.Eval.«put/3» (DT (d + 2)) (lensM F (T (ws.map fun w => Term.tuple #[w.1, w.2.1])))
      (Term.map [(Term.atom "s", v)]) optsN
      = .ok (Term.tuple #[Term.atom "ok", T (ws.map fun w => Term.tuple #[w.1, w.2.2])]) := by
  have hm : Elixir.Enum.«-map/2-lists^map/1-/2» (DT (d + 2)) (T (ws.map fun w => Term.tuple #[w.1, w.2.1])) (putClos (ctxPut v (Term.atom "nil")))
      = .ok (T (ws.map fun w => Term.tuple #[w.1, w.2.2])) := put_map (d + 1) K _ ws hr (by omega)
  obtain ⟨w0, ws0, rfl⟩ := List.exists_cons_of_ne_nil hne
  simp only [T, List.map_cons, Term.list_cons] at hm ⊢
  simp [Elixir.AshStrangler.Eval.«put/3», lensM, optsN, T, Lynx.Term.getMapKeys, Elixir.Keyword.«get_lazy/3»,
    Elixir.AshStrangler.Eval.«context/2», Elixir.Keyword.«get/2», Elixir.Keyword.«get/3», Erlang.lists.«keyfind/3»,
    Erlang.erlang.«is_function/2», Erlang.erlang.«is_list/1», Erlang.erlang.«is_atom/1», Lynx.Except.guard,
    Lynx.Except.andAlso, Lynx.Except.tryWith_ok, Erlang.maps.«put/3», Lynx.Term.mapPut, Lynx.Dispatcher.step,
    Elixir.Enum.«map/2»]
  simp only [putClos, ctxPut] at hm
  simp [hm]


theorem fwd_tr (D : Lynx.Dispatcher) (F W : Term) (hF : F ≠ Term.atom "nil") (es : List (Term × Term)) :
    Elixir.AshStrangler.Eval.«forward/3» D (lensM F W) (Term.map es) optsN
      = Elixir.AshStrangler.Eval.«eval/2» D F (ctxR es) := by
  cases F <;> simp_all [Elixir.AshStrangler.Eval.«forward/3», Lynx.Term.getMapKeys, lensM, optsN, Elixir.Enum.«find_value/2»,
    Elixir.Enum.«find_value/3», Elixir.Keyword.«get_lazy/3», Elixir.Enum.«find_value_list/3»,
    Elixir.AshStrangler.Eval.«context/2», Erlang.erlang.«is_function/2», Erlang.erlang.«is_atom/1», Erlang.erlang.«is_list/1»,
    Erlang.erlang.«=:=/2», Erlang.lists.«keyfind/3», Lynx.Except.andAlso, ctxR]


theorem bgOf_oth : bgOf (Term.atom "otherwise") = Term.atom "otherwise" := by simp [bgOf, «bg/1»]

theorem toS_otherwise (c : C) (h : c.2.1 = Term.atom "otherwise" ∨ «guard?/1» c.2.1 = .ok Term.true) :
    (toS c).2.1 = Term.atom "otherwise" ↔ c.2.1 = Term.atom "otherwise" := (bgOf_facts _ h).2

theorem forward_arms (kv : List (Term × Term)) (hr : RowOK kv) (fbT : Term) (hfb : Lit fbT) (hfa : IsAtom fbT) : ∀ (cs : List C), WF cs →
    (∀ c ∈ cs, c.2.1 ≠ Term.atom "otherwise" → «gcover?/2» c.2.1 (T (kv.map Prod.fst)) = .ok Term.true) →
    ∃ K R, IsAtom R ∧ (R = fbT ∨ ∃ x ∈ cs, x.1 = R) ∧ «read_arms/3» (encC cs) (encKV kv) fbT = .ok R ∧
      Ev (chainP (arms2 (cs.map toS)) fbT) (ctxR (Lynx.Term.mapPutAll [] kv)) R K := by
  intro cs
  induction cs with
  | nil =>
    intro _ _
    refine ⟨1, fbT, hfa, Or.inl rfl, by simp [encC, T, «read_arms/3»], fun n hn => ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simpa [arms2, chainP] using eval_lit m fbT _ hfb
  | cons c cs ih =>
    intro hwf hcov
    obtain ⟨K0, R0, hRa0, hRd0, hr0, hev0⟩ := ih (fun x hx => hwf x (by simp [hx])) (fun x hx => hcov x (by simp [hx]))
    obtain ⟨hval, hg, -⟩ := hwf c (by simp)
    obtain ⟨hbo, hiff⟩ := bgOf_facts _ hg
    simp only [encC, List.map_cons, T, Term.list_cons] at hr0 ⊢
    obtain ⟨v, g, kvs⟩ := c
    by_cases hgo : g = Term.atom "otherwise"
    · subst hgo
      refine ⟨K0, R0, hRa0, ?_, ?_, ?_⟩
      · rcases hRd0 with h | ⟨y, hy, e⟩
        · exact Or.inl h
        · exact Or.inr ⟨y, by simp [hy], e⟩
      · simp [«read_arms/3», hr0, kvT]
      · simpa [arms2, armP, toS, List.flatMap_cons, bgOf_oth] using hev0
    · have hgg : «guard?/1» g = .ok Term.true := hg.resolve_left hgo
      have hcv := hcov (v, g, kvs) (by simp) hgo
      obtain ⟨G, k, s, hs, hbg, htv, hevG⟩ := eval_guard _ g (Nat.le_refl _) kv hr hgg hcv
      have hGe : bgOf g = G := by simp [bgOf, hbg]
      obtain ⟨hva, -, -, -⟩ := col_of v hval
      have hvl : Lit v := lit_of_sc (by obtain ⟨t, rfl⟩ := hva; exact Or.inr (Or.inl ⟨t, rfl⟩))
      have hnil : s = "true" ∨ s = "false" ∨ s = "nil" := hs
      refine ⟨max k K0 + 3, if s = "true" then v else R0, by split <;> assumption, ?_, ?_, ?_⟩
      · by_cases hst : s = "true"
        · exact Or.inr ⟨(v, g, kvs), by simp, by simp [hst]⟩
        · rcases hRd0 with h | ⟨y, hy, e⟩
          · exact Or.inl (by simp [hst, h])
          · exact Or.inr ⟨y, by simp [hy], by simp [hst, e]⟩
      · simp [«read_arms/3», htv, hr0, Erlang.erlang.«==/2», hnil]
        rcases hnil with rfl | rfl | rfl <;> simp
      · intro n hn
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
        have h1 := hevG (m + 2) (by omega)
        have h2 := hev0 (m + 2) (by omega)
        have h3 := eval_lit (m + 1) v (ctxR (Lynx.Term.mapPutAll [] kv)) hvl
        have hne : G ≠ Term.atom "otherwise" := by
          rw [← hGe]; intro e; exact hgo (hiff.mp e)
        have harm : arms2 (toS (v, g, kvs) :: cs.map toS) = (G, v) :: arms2 (cs.map toS) := by
          simp [arms2, armP, toS, List.flatMap_cons, hGe, hne]
        rw [harm, chainP, show m + 3 = (m + 2) + 1 from rfl, eval_perm]
        rcases hnil with hs | hs | hs <;> subst hs <;>
        simp [ifT, callT, eval_succ_s, Elixir.AshStrangler.Eval.«eval/2», Lynx.Dispatcher.step, Lynx.Term.getMapKeys, h1, h2, h3,
          Elixir.Keyword.«get/2», Elixir.Keyword.«get/3», Erlang.lists.«keyfind/3», Erlang.erlang.«==/2»]


theorem ov_tr : ∀ (cs : List C), WF cs → (∃ c ∈ cs, c.2.1 = Term.atom "otherwise") →
    ∃ o, «otherwise_value/1» (encC cs) = .ok o ∧ fb (cs.map toS) = o ∧ IsAtom o ∧
      o ≠ Term.atom "nil" ∧ o ≠ Term.atom "false" ∧ o ≠ Term.atom "true" ∧ ∃ c ∈ cs, c.1 = o := by
  intro cs
  induction cs with
  | nil => intro _ ⟨c, hc, _⟩; simp at hc
  | cons c cs ih =>
    intro hwf hex
    obtain ⟨hval, hg, -⟩ := hwf c (by simp)
    obtain ⟨hva, hn1, hn2, hn3⟩ := col_of c.1 hval
    by_cases hgo : c.2.1 = Term.atom "otherwise"
    · refine ⟨c.1, ?_, ?_, hva, hn1, hn3, hn2, c, by simp, rfl⟩
      · obtain ⟨v, g, kv⟩ := c
        simp only at hgo; subst hgo
        simp [encC, T, «otherwise_value/1», kvT]
      · simp [fb, toS, bgOf_oth, hgo, hn1, hn3]
    · have hex' : ∃ c' ∈ cs, c'.2.1 = Term.atom "otherwise" := by
        obtain ⟨c', hc', he⟩ := hex
        rcases List.mem_cons.mp hc' with rfl | h
        · exact absurd he hgo
        · exact ⟨c', h, he⟩
      obtain ⟨o, h1, h2, h3, h4, h5, h6, c', hc', he'⟩ := ih (fun x hx => hwf x (by simp [hx])) hex'
      refine ⟨o, ?_, ?_, h3, h4, h5, h6, c', by simp [hc'], he'⟩
      · obtain ⟨v, g, kv⟩ := c
        simp only at hgo
        simp only [encC, List.map_cons, T, Term.list_cons] at h1 ⊢
        simp [«otherwise_value/1», hgo, h1, kvT]
      · have hne : bgOf c.2.1 ≠ Term.atom "otherwise" := fun e => hgo ((bgOf_facts _ hg).2.mp e)
        simp [fb, toS, hne, h2]


theorem chainP_ne_nil (l : List P) (d : Term) (hd : d ≠ Term.atom "nil") : chainP l d ≠ Term.atom "nil" := by
  cases l with
  | nil => simpa [chainP] using hd
  | cons a l => simp [chainP, ifB, callB]

theorem fwd_main (cs : List C) (hwf : WF cs) (hex : ∃ c ∈ cs, c.2.1 = Term.atom "otherwise") (kv : List (Term × Term))
    (hr : RowOK kv)
    (hcov : ∀ c ∈ cs, c.2.1 ≠ Term.atom "otherwise" → «gcover?/2» c.2.1 (T (kv.map Prod.fst)) = .ok Term.true) (W : Term) :
    ∃ K R, IsAtom R ∧ (∃ x ∈ cs, x.1 = R) ∧ «read/2» (encC cs) (encKV kv) = .ok R ∧ ∀ n, K ≤ n →
      Elixir.AshStrangler.Eval.«forward/3» (DT n) (lensM (chainP (arms2 (cs.map toS)) (fb (cs.map toS))) W)
        (Term.map (Lynx.Term.mapPutAll [] kv)) optsN = .ok R := by
  obtain ⟨o, hov, hfb, hoa, hn1, hn2, hn3, hoc⟩ := ov_tr cs hwf hex
  have hlit : Lit o := lit_of_sc (by obtain ⟨t, rfl⟩ := hoa; exact Or.inr (Or.inl ⟨t, rfl⟩))
  obtain ⟨K, R, hRa, hRd, hrd, hev⟩ := forward_arms kv hr o hlit hoa cs hwf hcov
  refine ⟨K, R, hRa, hRd.elim (fun h => h ▸ hoc) id, by simp [«read/2», hov, hrd], fun n hn => ?_⟩
  rw [hfb, fwd_tr _ _ _ (chainP_ne_nil _ _ hn1)]
  exact hev n hn


theorem cmp_atom_eq (a : String) (h1 : a ≠ "nil") (h2 : a ≠ "true") (h3 : a ≠ "false") :
    Elixir.AshStrangler.Eval.«compare/3» (Term.atom "==") (Term.atom a) (Term.atom a) = .ok (Term.atom "true") := by
  simp [Elixir.AshStrangler.Eval.«compare/3», Elixir.AshStrangler.Eval.«normalize/1», Elixir.AshStrangler.Eval.«order/2», Erlang.erlang.«is_atom/1», Erlang.erlang.«=:=/2», Erlang.erlang.«=/=/2», Erlang.erlang.«atom_to_binary/1», Erlang.erlang.«atom_to_binary/2», Erlang.erlang.«==/2», Lynx.Except.guard, Lynx.Except.andAlso, Lynx.Term.getMapKeys, h1, h2, h3]

theorem cmp_atom_ne (a b : String) (h : a ≠ b) (h1 : a ≠ "nil") (h2 : a ≠ "true") (h3 : a ≠ "false") (g1 : b ≠ "nil") (g2 : b ≠ "true") (g3 : b ≠ "false") :
    Elixir.AshStrangler.Eval.«compare/3» (Term.atom "==") (Term.atom a) (Term.atom b) = .ok (Term.atom "false") := by
  simp [Elixir.AshStrangler.Eval.«compare/3», Elixir.AshStrangler.Eval.«normalize/1», Elixir.AshStrangler.Eval.«order/2», Erlang.erlang.«is_atom/1», Erlang.erlang.«=:=/2», Erlang.erlang.«=/=/2», Erlang.erlang.«atom_to_binary/1», Erlang.erlang.«atom_to_binary/2», Erlang.erlang.«==/2», Erlang.erlang.«</2», Lynx.Except.guard, Lynx.Except.andAlso, Lynx.Term.getMapKeys, Lynx.Term.binary_compare_eq, String.toByteArray_inj, h, h1, h2, h3, g1, g2, g3]
  split <;> simp

theorem cmp_atoms (x y : Term) (hx : IsAtom x) (hy : IsAtom y) (hx1 : x ≠ Term.atom "nil") (hx2 : x ≠ Term.atom "true")
    (hx3 : x ≠ Term.atom "false") (hy1 : y ≠ Term.atom "nil") (hy2 : y ≠ Term.atom "true") (hy3 : y ≠ Term.atom "false") :
    ∃ s : String, Elixir.AshStrangler.Eval.«compare/3» (Term.atom "==") x y = .ok (Term.atom s) ∧
      (s = "true" ∨ s = "false" ∨ s = "nil") ∧ (s = "true" ↔ x = y) := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  have ha1 : a ≠ "nil" := fun e => hx1 (by simp [e]); have ha2 : a ≠ "true" := fun e => hx2 (by simp [e])
  have ha3 : a ≠ "false" := fun e => hx3 (by simp [e]); have hb1 : b ≠ "nil" := fun e => hy1 (by simp [e])
  have hb2 : b ≠ "true" := fun e => hy2 (by simp [e]); have hb3 : b ≠ "false" := fun e => hy3 (by simp [e])
  by_cases h : a = b
  · subst h; exact ⟨"true", cmp_atom_eq a ha1 ha2 ha3, Or.inl rfl, by simp⟩
  · exact ⟨"false", cmp_atom_ne a b h ha1 ha2 ha3 hb1 hb2 hb3, Or.inr (Or.inl rfl), by simp [h]⟩

theorem ev_hold (c fbv v : Term) (hf : Lit fbv) : Ev (holdN c fbv) (ctxPut v (Term.atom "nil")) fbv 2 := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [show m + 2 = (m + 1) + 1 from rfl, eval_succ_s]
  simp [Elixir.AshStrangler.Eval.«eval/2», Lynx.Dispatcher.step, Lynx.Term.getMapKeys, holdN, callB, T, ctxPut, eval_lit m fbv _ hf]


noncomputable def cellVal (kv : List (Term × Term)) (c fbv : Term) : Term := if hasL kv c = Bool.true then getL kv c else fbv

noncomputable def triples (ss : List S) (c fbv : Term) : List Tr :=
  (ss.filter fun s => decide (s.2.1 ≠ Term.atom "otherwise")).map fun s => (s.1, cellExpr s.2.2 c fbv, cellVal s.2.2 c fbv)

theorem pairsL_eq (ss : List S) (c fbv : Term) :
    pairsL ss c fbv = (triples ss c fbv).map (fun t => Term.tuple #[t.1, t.2.1]) := by
  induction ss with
  | nil => simp [pairsL, triples]
  | cons s ss ih =>
    by_cases h : s.2.1 = Term.atom "otherwise"
    · simp [pairsL, triples, List.flatMap_cons, List.filter_cons, h] at ih ⊢; exact ih
    · simp [pairsL, triples, List.flatMap_cons, List.filter_cons, h] at ih ⊢; exact ih

theorem ev_cell (kv : List (Term × Term)) (c fbv v : Term) (hv : ∀ p ∈ kv, TriT p.2) (hf : TriT fbv) :
    Ev (cellExpr kv c fbv) (ctxPut v (Term.atom "nil")) (cellVal kv c fbv) 2 := by
  by_cases h : hasL kv c = Bool.true
  · have hx := getL_tri kv hv c
    simp only [cellExpr, cellVal, h, if_true]
    intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    exact eval_lit (m + 1) _ _ (lit_of_sc (by rcases hx with e | e | e <;> rw [e] <;> exact Or.inr (Or.inl ⟨_, rfl⟩)))
  · have h' : ¬ hasL kv c = Bool.true := h
    simp only [cellExpr, cellVal, h', if_false]
    exact ev_hold c fbv v (lit_of_sc (by rcases hf with e | e | e <;> rw [e] <;> exact Or.inr (Or.inl ⟨_, rfl⟩)))


theorem sc3Val_cons (v : Term) (t : Tr) (ps : List Tr) (fb : Term) :
    sc3Val v (t :: ps) fb = if v = t.1 then t.2.2 else sc3Val v ps fb := by
  by_cases h : v = t.1 <;> simp [sc3Val, hit3, List.find?_cons, h]

theorem pick_tr (v c fb : Term) (hv : IsAtom v) (hc : IsAtom c) : ∀ (cs : List C), WF cs →
    «pick_cell/4» (encC cs) v c fb = .ok (sc3Val v (triples (cs.map toS) c fb) fb) := by
  intro cs
  induction cs with
  | nil => intro _; simp [encC, T, «pick_cell/4», sc3Val, hit3, triples]
  | cons s cs ih =>
    intro hwf
    have ih' := ih (fun x hx => hwf x (by simp [hx]))
    obtain ⟨hval, hg, hset⟩ := hwf s (by simp)
    obtain ⟨hva, -, -, -⟩ := col_of s.1 hval
    have hk : AtomK s.2.2 := fun p hp => (col_of p.1 (hset p hp).1).1
    simp only [encC, List.map_cons, T, Term.list_cons] at ih' ⊢
    obtain ⟨v1, g, kv⟩ := s
    by_cases hgo : g = Term.atom "otherwise"
    · subst hgo
      simp [«pick_cell/4», ih', triples, toS, bgOf_oth, List.filter_cons, kvT]
    · have hne : bgOf g ≠ Term.atom "otherwise" := fun e => hgo ((bgOf_facts _ hg).2.mp e)
      by_cases he : v1 = v
      · subst he
        simp [«pick_cell/4», triples, toS, hne, List.filter_cons, kvT, eq2_atom _ _ hva hv, sc3Val, hit3, has_tr kv c hk hc, cellVal, hgo, sc3Val_cons, get_tr kv c hk hc]
        by_cases hh : hasL kv c = Bool.true <;> simp [hh]
      · have he' : ¬ v = v1 := fun e => he e.symm
        simp [«pick_cell/4», triples, toS, hne, List.filter_cons, kvT, eq2_atom _ _ hva hv, he, he', hgo, sc3Val_cons] at ih' ⊢
        exact ih'


theorem mem_triples (ss : List S) (c fb : Term) (t : Tr) (h : t ∈ triples ss c fb) :
    ∃ s ∈ ss, t = (s.1, cellExpr s.2.2 c fb, cellVal s.2.2 c fb) := by
  simp only [triples, List.mem_map, List.mem_filter] at h
  obtain ⟨s, ⟨hs, -⟩, e⟩ := h
  exact ⟨s, hs, e.symm⟩

theorem ev_write_col (ss : List S) (o : S) (hoss : o ∈ ss)
    (hk : ∀ s ∈ ss, AtomK s.2.2) (hv : ∀ s ∈ ss, ∀ p ∈ s.2.2, TriT p.2)
    (hvals : ∀ s ∈ ss, IsAtom s.1 ∧ s.1 ≠ Term.atom "nil" ∧ s.1 ≠ Term.atom "true" ∧ s.1 ≠ Term.atom "false")
    (v c : Term) (hva : IsAtom v) (hv1 : v ≠ Term.atom "nil") (hv2 : v ≠ Term.atom "true") (hv3 : v ≠ Term.atom "false") :
    Ev (scNode (pairsL ss c (getL o.2.2 c)) (getL o.2.2 c)) (ctxPut v (Term.atom "nil"))
      (sc3Val v (triples ss c (getL o.2.2 c)) (getL o.2.2 c)) (2 + 3) := by
  have hfbT := getL_tri o.2.2 (fun p hp => hv o hoss p hp) c
  have hfbL : Lit (getL o.2.2 c) := lit_of_sc (by rcases hfbT with e | e | e <;> rw [e] <;> exact Or.inr (Or.inl ⟨_, rfl⟩))
  have hfn : getL o.2.2 c ≠ Term.atom "none" := by rcases hfbT with e | e | e <;> rw [e] <;> simp
  have key := eval_case3 2 (triples ss c (getL o.2.2 c)) (getL o.2.2 c) (ctxPut v (Term.atom "nil")) v hfbL hfn
    (fun m => by
      have := refA_ev m v (Term.atom "nil") (plain_of_sc (Or.inr (Or.inl ⟨tn v, by obtain ⟨t, rfl⟩ := hva; rfl⟩)))
      simpa [ctxPut] using this)
    (fun t ht => by
      obtain ⟨s, hs, rfl⟩ := mem_triples _ _ _ t ht
      exact lit_of_sc (by obtain ⟨a, ha⟩ := (hvals s hs).1; exact Or.inr (Or.inl ⟨a, ha⟩)))
    (fun t ht => by
      obtain ⟨s, hs, rfl⟩ := mem_triples _ _ _ t ht
      obtain ⟨ha, h1, h2, h3⟩ := hvals s hs
      exact cmp_atoms v s.1 hva ha hv1 hv2 hv3 h1 h2 h3)
    (fun t ht => by
      obtain ⟨s, hs, rfl⟩ := mem_triples _ _ _ t ht
      exact ev_cell s.2.2 c _ v (hv s hs) hfbT)
  simpa [scNode3, pairsL_eq] using key


theorem filter_toS (cs : List C) (hwf : WF cs) :
    (cs.map toS).filter (fun s => decide (s.2.1 = Term.atom "otherwise")) = (cs.filter (fun c => decide (c.2.1 = Term.atom "otherwise"))).map toS := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    have ih' := ih (fun x hx => hwf x (by simp [hx]))
    obtain ⟨-, hg, -⟩ := hwf c (by simp)
    have hiff := toS_otherwise c hg
    by_cases h : c.2.1 = Term.atom "otherwise"
    · simp [List.filter_cons, h, ih', hiff.mpr h]
    · have : (toS c).2.1 ≠ Term.atom "otherwise" := fun e => h (hiff.mp e)
      simp [List.filter_cons, h, ih', this]

theorem filter_one (cs : List C) (h : ocL cs = 1) : ∃ co, cs.filter (fun c => decide (c.2.1 = Term.atom "otherwise")) = [co] := by
  unfold ocL at h
  exact List.length_eq_one_iff.mp h

theorem lens_tr (d : Nat) (cs : List C) (hwf : WF cs) (co : C)
    (hco : cs.filter (fun c => decide (c.2.1 = Term.atom "otherwise")) = [co]) :
    «lens/1» (DT (d + 1)) (encC cs) =
      .ok (lensM (chainP (arms2 (cs.map toS)) (fb (cs.map toS))) (T (writesL (cs.map toS) (toS co) (fsL (keysL cs) [])))) := by
  have hbuild := build_tr cs hwf
  have hat : AtomL (keysL cs) := by
    intro x hx
    simp only [keysL, List.mem_flatMap, List.mem_map] at hx
    obtain ⟨c, hc, p, hp, rfl⟩ := hx
    exact (col_of p.1 ((hwf c hc).2.2 p hp).1).1
  have hk : ∀ s ∈ cs.map toS, AtomK s.2.2 := by
    intro s hs p hp
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hs
    exact (col_of p.1 ((hwf c hc).2.2 p hp).1).1
  have hv : ∀ s ∈ cs.map toS, ∀ p ∈ s.2.2, TriT p.2 := by
    intro s hs p hp
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hs
    exact lit_of p.2 ((hwf c hc).2.2 p hp).2
  have ho : (cs.map toS).filter (fun s => decide (s.2.1 = Term.atom "otherwise")) = [toS co] := by
    rw [filter_toS cs hwf, hco]; rfl
  have hF := cf_gen d (cs.map toS)
  have hW := cws_tr d cs (toS co) ho hat hk hv
  simp only [entryT, List.map_map] at hF hW
  simp [«lens/1», hbuild, entryT, hF, hW, lensM, T]


theorem fbcell_tr (c : Term) (hc : IsAtom c) : ∀ (cs : List C), WF cs → ∀ co : C,
    cs.filter (fun x => decide (x.2.1 = Term.atom "otherwise")) = [co] →
    «fbcell/2» (encC cs) c = .ok (getL co.2.2 c) := by
  intro cs
  induction cs with
  | nil => intro _ co h; simp at h
  | cons x cs ih =>
    intro hwf co h
    obtain ⟨-, -, hset⟩ := hwf x (by simp)
    have hk : AtomK x.2.2 := fun p hp => (col_of p.1 (hset p hp).1).1
    obtain ⟨v, g, kv⟩ := x
    simp only [encC, List.map_cons, T, Term.list_cons]
    by_cases hg : g = Term.atom "otherwise"
    · subst hg
      simp [List.filter_cons] at h
      obtain ⟨rfl, -⟩ := h
      simp [«fbcell/2», get_tr kv c hk hc, kvT]
    · simp [List.filter_cons, hg] at h
      have := ih (fun y hy => hwf y (by simp [hy])) co (by simpa using h)
      simp only [encC] at this
      simp [«fbcell/2», hg, this, kvT]

theorem cell_tr (v c : Term) (hv : IsAtom v) (hc : IsAtom c) (cs : List C) (hwf : WF cs) (co : C)
    (hco : cs.filter (fun x => decide (x.2.1 = Term.atom "otherwise")) = [co]) :
    «cell/3» (encC cs) v c = .ok (sc3Val v (triples (cs.map toS) c (getL (toS co).2.2 c)) (getL (toS co).2.2 c)) := by
  simp [«cell/3», fbcell_tr c hc cs hwf co hco, pick_tr v c _ hv hc cs hwf, toS]

noncomputable def effL (ss : List S) (o : S) (v : Term) (cols : List Term) : List Term :=
  cols.map fun c => Term.tuple #[c, sc3Val v (triples ss c (getL o.2.2 c)) (getL o.2.2 c)]

theorem eff_row_tr (v : Term) (hv : IsAtom v) (cs : List C) (hwf : WF cs) (co : C)
    (hco : cs.filter (fun x => decide (x.2.1 = Term.atom "otherwise")) = [co]) (cols : List Term) (hcols : AtomL cols) :
    «eff_row/3» (T cols) (encC cs) v = .ok (T (effL (cs.map toS) (toS co) v cols)) := by
  induction cols with
  | nil => simp [T, «eff_row/3», effL]
  | cons c cols ih =>
    have ih' := ih (fun x hx => hcols x (by simp [hx]))
    simp only [T, List.map_cons, Term.list_cons] at ih' ⊢
    simp [«eff_row/3», cell_tr v c hv (hcols c (by simp)) cs hwf co hco, ih', effL, T]


theorem wf_facts (cs : List C) (hwf : WF cs) :
    (∀ s ∈ cs.map toS, AtomK s.2.2) ∧ (∀ s ∈ cs.map toS, ∀ p ∈ s.2.2, TriT p.2) ∧
    (∀ s ∈ cs.map toS, IsAtom s.1 ∧ s.1 ≠ Term.atom "nil" ∧ s.1 ≠ Term.atom "true" ∧ s.1 ≠ Term.atom "false") ∧
    AtomL (keysL cs) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s hs p hp
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hs
    exact (col_of p.1 ((hwf c hc).2.2 p hp).1).1
  · intro s hs p hp
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hs
    exact lit_of p.2 ((hwf c hc).2.2 p hp).2
  · intro s hs
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hs
    obtain ⟨h1, h2, h3, h4⟩ := col_of c.1 (hwf c hc).1
    exact ⟨h1, h2, h3, h4⟩
  · intro x hx
    simp only [keysL, List.mem_flatMap, List.mem_map] at hx
    obtain ⟨c, hc, p, hp, rfl⟩ := hx
    exact (col_of p.1 ((hwf c hc).2.2 p hp).1).1

theorem put_main (cs : List C) (hwf : WF cs) (co : C)
    (hco : cs.filter (fun x => decide (x.2.1 = Term.atom "otherwise")) = [co])
    (hcols : fsL (keysL cs) [] ≠ []) (v : Term) (hva : IsAtom v) (hv1 : v ≠ Term.atom "nil") (hv2 : v ≠ Term.atom "true")
    (hv3 : v ≠ Term.atom "false") (n : Nat) (hn : 5 ≤ n) :
    Elixir.AshStrangler.Eval.«put/3» (DT (n + 2))
      (lensM (chainP (arms2 (cs.map toS)) (fb (cs.map toS))) (T (writesL (cs.map toS) (toS co) (fsL (keysL cs) []))))
      (Term.map [(Term.atom "s", v)]) optsN
      = .ok (Term.tuple #[Term.atom "ok", T (effL (cs.map toS) (toS co) v (fsL (keysL cs) []))]) := by
  obtain ⟨hk, hv, hvals, hat⟩ := wf_facts cs hwf
  have hoss : toS co ∈ cs.map toS := by
    have : co ∈ cs.filter (fun x => decide (x.2.1 = Term.atom "otherwise")) := by simp [hco]
    exact List.mem_map.mpr ⟨co, (List.mem_filter.mp this).1, rfl⟩
  let ss := cs.map toS
  let o := toS co
  let cols := fsL (keysL cs) []
  let ws : List Tr := cols.map fun c => (c, scNode (pairsL ss c (getL o.2.2 c)) (getL o.2.2 c), sc3Val v (triples ss c (getL o.2.2 c)) (getL o.2.2 c))
  have hne : ws ≠ [] := by
    intro h; apply hcols; simpa [ws] using h
  have hr : ∀ w ∈ ws, Ev w.2.1 (ctxPut v (Term.atom "nil")) w.2.2 5 := by
    intro w hw
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hw
    exact ev_write_col ss o hoss hk hv hvals v c hva hv1 hv2 hv3
  have key := put_tr_N n 5 (chainP (arms2 ss) (fb ss)) ws hne v hr hn
  have e1 : (ws.map fun w => Term.tuple #[w.1, w.2.1]) = writesL ss o cols := by
    simp [ws, writesL, List.map_map, Function.comp_def]
  have e2 : (ws.map fun w => Term.tuple #[w.1, w.2.2]) = effL ss o v cols := by
    simp [ws, effL, List.map_map, Function.comp_def]
  rw [e1, e2] at key
  exact key


theorem covered_of (colsT : Term) : ∀ (cs : List C), «covered?/2» (encC cs) colsT = .ok Term.true →
    ∀ c ∈ cs, c.2.1 ≠ Term.atom "otherwise" → «gcover?/2» c.2.1 colsT = .ok Term.true := by
  intro cs
  induction cs with
  | nil => intro _ c hc; simp at hc
  | cons x cs ih =>
    intro h c hc hne
    obtain ⟨v, g, kv⟩ := x
    simp only [encC, List.map_cons, T, Term.list_cons] at h
    by_cases hg : g = Term.atom "otherwise"
    · subst hg
      simp [«covered?/2», kvT] at h
      have ih' := ih (by simpa [encC, T] using h)
      rcases List.mem_cons.mp hc with rfl | hc
      · exact absurd rfl hne
      · exact ih' c hc hne
    · simp [«covered?/2», hg, kvT] at h
      rcases List.mem_cons.mp hc with rfl | hc
      · exact h.1
      · exact ih (by simpa [encC, T] using h.2) c hc hne

theorem cols_tr (cs : List C) (hwf : WF cs) : «cols/1» (encC cs) = .ok (T (fsL (keysL cs) [])) := by
  obtain ⟨-, -, -, hat⟩ := wf_facts cs hwf
  simp [«cols/1», all_keys_tr, spec_fs_tr (keysL cs) [] hat (by intro x hx; simp at hx), T]

theorem domain_of (t : Term) (h : «domain?/1» t = .ok Term.true) :
    ∃ cs : List C, t = encC cs ∧ WF cs ∧ ocL cs = 1 ∧ fsL (keysL cs) [] ≠ [] ∧
      ∀ c ∈ cs, c.2.1 ≠ Term.atom "otherwise" → «gcover?/2» c.2.1 (T (fsL (keysL cs) [])) = .ok Term.true := by
  simp only [«domain?/1»] at h
  obtain ⟨h123, h4⟩ := andAlso_true_b true _ _ h
  obtain ⟨h12, h3⟩ := andAlso_true_b true _ _ h123
  obtain ⟨h1, h2⟩ := andAlso_true_b true _ _ h12
  obtain ⟨cs, rfl, hwf⟩ := states_of t h1
  refine ⟨cs, rfl, hwf, ?_, ?_, ?_⟩
  · simp [oc_tr, Erlang.erlang.«==/2»] at h2
    unfold ocL; exact_mod_cast h2
  · simp only [cols_tr cs hwf] at h3
    intro hnil
    rw [hnil] at h3
    simp [T, Erlang.erlang.«/=/2»] at h3
  · simp only [cols_tr cs hwf] at h4
    exact covered_of _ cs h4


theorem eqeq_self (a : Term) : Erlang.erlang.«=:=/2» a a = .ok Term.true := by
  simp [compareExact_self, Term.true, Lynx.Term.equalExact_eq_decide]

theorem cols_atoms (cs : List C) (hwf : WF cs) : AtomL (fsL (keysL cs) []) := by
  obtain ⟨-, -, -, hat⟩ := wf_facts cs hwf
  intro x hx
  exact hat x ((fsL_mem _ _ x).mp hx).1

theorem eff_tr (cs : List C) (hwf : WF cs) (co : C)
    (hco : cs.filter (fun x => decide (x.2.1 = Term.atom "otherwise")) = [co]) (v : Term) (hv : IsAtom v) :
    «eff/2» (encC cs) v = .ok (T (effL (cs.map toS) (toS co) v (fsL (keysL cs) []))) := by
  simp [«eff/2», cols_tr cs hwf, eff_row_tr v hv cs hwf co hco _ (cols_atoms cs hwf)]

theorem map_new_tr (D : Lynx.Dispatcher) (kv : List (Term × Term)) :
    Elixir.Map.«new/1» D (encKV kv) = .ok (Term.map (Lynx.Term.mapPutAll [] kv)) := by
  have h : (Term.list (List.map kvT kv)).pairList? = some kv := Lynx.Term.pairList?_list kv
  simp [Elixir.Map.«new/1», Erlang.maps.«from_list/1», is_list_T, encKV, T, Lynx.Except.guard, h]


theorem fsL_nodup (l seen : List Term) : (fsL l seen).Nodup := by
  induction l generalizing seen with
  | nil => simp [fsL]
  | cons c rest ih =>
    by_cases h : c ∈ seen
    · simp [fsL, h, ih]
    · simp only [fsL, h, if_false]
      refine List.nodup_cons.mpr ⟨fun hm => ?_, ih _⟩
      exact ((fsL_mem _ _ c).mp hm).2 (by simp)

theorem sc3Val_tri (v : Term) (fb : Term) (hfb : TriT fb) : ∀ (ts : List Tr), (∀ t ∈ ts, TriT t.2.2) → TriT (sc3Val v ts fb) := by
  intro ts
  induction ts with
  | nil => intro _; simpa [sc3Val, hit3] using hfb
  | cons t ts ih =>
    intro h
    rw [sc3Val_cons]
    split
    · exact h t (by simp)
    · exact ih (fun x hx => h x (by simp [hx]))

noncomputable def effKV (ss : List S) (o : S) (v : Term) (cols : List Term) : List (Term × Term) :=
  cols.map fun c => (c, sc3Val v (triples ss c (getL o.2.2 c)) (getL o.2.2 c))

theorem effL_enc (ss : List S) (o : S) (v : Term) (cols : List Term) : T (effL ss o v cols) = encKV (effKV ss o v cols) := by
  simp [effL, effKV, encKV, kvT, List.map_map, Function.comp_def]

theorem effKV_ok (cs : List C) (hwf : WF cs) (co : C)
    (hco : cs.filter (fun x => decide (x.2.1 = Term.atom "otherwise")) = [co]) (v : Term) :
    RowOK (effKV (cs.map toS) (toS co) v (fsL (keysL cs) [])) := by
  obtain ⟨hk, hv, hvals, hat⟩ := wf_facts cs hwf
  have hoss : toS co ∈ cs.map toS := by
    have : co ∈ cs.filter (fun x => decide (x.2.1 = Term.atom "otherwise")) := by simp [hco]
    exact List.mem_map.mpr ⟨co, (List.mem_filter.mp this).1, rfl⟩
  refine ⟨by simpa [effKV, List.map_map, Function.comp_def] using fsL_nodup (keysL cs) [], ?_, ?_⟩
  · intro p hp
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hp
    exact cols_atoms cs hwf c hc
  · intro p hp
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hp
    have hfb := getL_tri (toS co).2.2 (fun p hp => hv _ hoss p hp) c
    refine sc3Val_tri v _ hfb _ (fun t ht => ?_)
    obtain ⟨s, hs, rfl⟩ := mem_triples _ _ _ t ht
    simp only [cellVal]
    split
    · exact getL_tri s.2.2 (fun p hp => hv s hs p hp) c
    · exact hfb

theorem eff_fwd (cs : List C) (hwf : WF cs) (co : C)
    (hco : cs.filter (fun x => decide (x.2.1 = Term.atom "otherwise")) = [co])
    (hhave : ∃ c ∈ cs, c.2.1 = Term.atom "otherwise")
    (hcov : ∀ c ∈ cs, c.2.1 ≠ Term.atom "otherwise" → «gcover?/2» c.2.1 (T (fsL (keysL cs) [])) = .ok Term.true)
    (v : Term) (W : Term) :
    ∃ K R, IsAtom R ∧ (∃ x ∈ cs, x.1 = R) ∧ «read/2» (encC cs) (T (effL (cs.map toS) (toS co) v (fsL (keysL cs) []))) = .ok R ∧ ∀ n, K ≤ n →
      Elixir.AshStrangler.Eval.«forward/3» (DT n) (lensM (chainP (arms2 (cs.map toS)) (fb (cs.map toS))) W)
        (Term.map (Lynx.Term.mapPutAll [] (effKV (cs.map toS) (toS co) v (fsL (keysL cs) [])))) optsN = .ok R := by
  have := fwd_main cs hwf hhave (effKV (cs.map toS) (toS co) v (fsL (keysL cs) [])) (effKV_ok cs hwf co hco v)
    (by simpa [effKV, List.map_map, Function.comp_def] using hcov) W
  rw [effL_enc]
  exact this

theorem put_tr_P (P : Term) (d K : Nat) (F : Term) (ws : List Tr) (hne : ws ≠ []) (v : Term)
    (hr : ∀ w ∈ ws, Ev w.2.1 (ctxPut v P) w.2.2 K) (hd : K ≤ d) :
    Elixir.AshStrangler.Eval.«put/3» (DT (d + 2)) (lensM F (T (ws.map fun w => Term.tuple #[w.1, w.2.1])))
      (Term.map [(Term.atom "s", v)]) (optsPr P)
      = .ok (Term.tuple #[Term.atom "ok", T (ws.map fun w => Term.tuple #[w.1, w.2.2])]) := by
  have hm : Elixir.Enum.«-map/2-lists^map/1-/2» (DT (d + 2)) (T (ws.map fun w => Term.tuple #[w.1, w.2.1])) (putClos (ctxPut v P))
      = .ok (T (ws.map fun w => Term.tuple #[w.1, w.2.2])) := put_map (d + 1) K _ ws hr (by omega)
  obtain ⟨w0, ws0, rfl⟩ := List.exists_cons_of_ne_nil hne
  simp only [T, List.map_cons, Term.list_cons] at hm ⊢
  simp [Elixir.AshStrangler.Eval.«put/3», lensM, optsPr, T, Lynx.Term.getMapKeys, Elixir.Keyword.«get_lazy/3»,
    Elixir.AshStrangler.Eval.«context/2», Elixir.Keyword.«get/2», Elixir.Keyword.«get/3», Erlang.lists.«keyfind/3»,
    Erlang.erlang.«is_function/2», Erlang.erlang.«is_list/1», Erlang.erlang.«is_atom/1», Lynx.Except.guard,
    Lynx.Except.andAlso, Lynx.Except.tryWith_ok, Erlang.maps.«put/3», Lynx.Term.mapPut, Lynx.Dispatcher.step,
    Elixir.Enum.«map/2»]
  simp only [putClos, ctxPut] at hm
  simp [hm]


theorem ev_cell_h (kv : List (Term × Term)) (c fbv v P : Term) (hv : ∀ p ∈ kv, TriT p.2) (h : hasL kv c = Bool.true) :
    Ev (cellExpr kv c fbv) (ctxPut v P) (cellVal kv c fbv) 2 := by
  have hx := getL_tri kv hv c
  simp only [cellExpr, cellVal, h, if_true]
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  exact eval_lit (m + 1) _ _ (lit_of_sc (by rcases hx with e | e | e <;> rw [e] <;> exact Or.inr (Or.inl ⟨_, rfl⟩)))

theorem ev_write_col_P (ss : List S) (o : S) (hoss : o ∈ ss)
    (hk : ∀ s ∈ ss, AtomK s.2.2) (hv : ∀ s ∈ ss, ∀ p ∈ s.2.2, TriT p.2)
    (hvals : ∀ s ∈ ss, IsAtom s.1 ∧ s.1 ≠ Term.atom "nil" ∧ s.1 ≠ Term.atom "true" ∧ s.1 ≠ Term.atom "false")
    (v c P : Term) (hh : ∀ s ∈ ss, hasL s.2.2 c = Bool.true) (hva : IsAtom v) (hv1 : v ≠ Term.atom "nil") (hv2 : v ≠ Term.atom "true") (hv3 : v ≠ Term.atom "false") :
    Ev (scNode (pairsL ss c (getL o.2.2 c)) (getL o.2.2 c)) (ctxPut v P)
      (sc3Val v (triples ss c (getL o.2.2 c)) (getL o.2.2 c)) (2 + 3) := by
  have hfbT := getL_tri o.2.2 (fun p hp => hv o hoss p hp) c
  have hfbL : Lit (getL o.2.2 c) := lit_of_sc (by rcases hfbT with e | e | e <;> rw [e] <;> exact Or.inr (Or.inl ⟨_, rfl⟩))
  have hfn : getL o.2.2 c ≠ Term.atom "none" := by rcases hfbT with e | e | e <;> rw [e] <;> simp
  have key := eval_case3 2 (triples ss c (getL o.2.2 c)) (getL o.2.2 c) (ctxPut v P) v hfbL hfn
    (fun m => by
      have := refA_ev m v P (plain_of_sc (Or.inr (Or.inl ⟨tn v, by obtain ⟨t, rfl⟩ := hva; rfl⟩)))
      simpa [ctxPut] using this)
    (fun t ht => by
      obtain ⟨s, hs, rfl⟩ := mem_triples _ _ _ t ht
      exact lit_of_sc (by obtain ⟨a, ha⟩ := (hvals s hs).1; exact Or.inr (Or.inl ⟨a, ha⟩)))
    (fun t ht => by
      obtain ⟨s, hs, rfl⟩ := mem_triples _ _ _ t ht
      obtain ⟨ha, h1, h2, h3⟩ := hvals s hs
      exact cmp_atoms v s.1 hva ha hv1 hv2 hv3 h1 h2 h3)
    (fun t ht => by
      obtain ⟨s, hs, rfl⟩ := mem_triples _ _ _ t ht
      exact ev_cell_h s.2.2 c _ v P (hv s hs) (hh s hs))
  simpa [scNode3, pairsL_eq] using key



theorem put_main_P (P : Term) (cs : List C) (hwf : WF cs) (co : C)
    (hco : cs.filter (fun x => decide (x.2.1 = Term.atom "otherwise")) = [co])
    (hcols : fsL (keysL cs) [] ≠ [])
    (hcomp : ∀ s ∈ cs.map toS, ∀ c ∈ fsL (keysL cs) [], hasL s.2.2 c = Bool.true)
    (v : Term) (hva : IsAtom v) (hv1 : v ≠ Term.atom "nil") (hv2 : v ≠ Term.atom "true")
    (hv3 : v ≠ Term.atom "false") (n : Nat) (hn : 5 ≤ n) :
    Elixir.AshStrangler.Eval.«put/3» (DT (n + 2))
      (lensM (chainP (arms2 (cs.map toS)) (fb (cs.map toS))) (T (writesL (cs.map toS) (toS co) (fsL (keysL cs) []))))
      (Term.map [(Term.atom "s", v)]) (optsPr P)
      = .ok (Term.tuple #[Term.atom "ok", T (effL (cs.map toS) (toS co) v (fsL (keysL cs) []))]) := by
  obtain ⟨hk, hv, hvals, hat⟩ := wf_facts cs hwf
  have hoss : toS co ∈ cs.map toS := by
    have : co ∈ cs.filter (fun x => decide (x.2.1 = Term.atom "otherwise")) := by simp [hco]
    exact List.mem_map.mpr ⟨co, (List.mem_filter.mp this).1, rfl⟩
  let ss := cs.map toS
  let o := toS co
  let cols := fsL (keysL cs) []
  let ws : List Tr := cols.map fun c => (c, scNode (pairsL ss c (getL o.2.2 c)) (getL o.2.2 c), sc3Val v (triples ss c (getL o.2.2 c)) (getL o.2.2 c))
  have hne : ws ≠ [] := by
    intro h; apply hcols; simpa [ws] using h
  have hr : ∀ w ∈ ws, Ev w.2.1 (ctxPut v P) w.2.2 5 := by
    intro w hw
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hw
    exact ev_write_col_P ss o hoss hk hv hvals v c P (fun s hs => hcomp s hs c hc) hva hv1 hv2 hv3
  have key := put_tr_P P n 5 (chainP (arms2 ss) (fb ss)) ws hne v hr hn
  have e1 : (ws.map fun w => Term.tuple #[w.1, w.2.1]) = writesL ss o cols := by
    simp [ws, writesL, List.map_map, Function.comp_def]
  have e2 : (ws.map fun w => Term.tuple #[w.1, w.2.2]) = effL ss o v cols := by
    simp [ws, effL, List.map_map, Function.comp_def]
  rw [e1, e2] at key
  exact key


theorem subset_of (l' : List Term) (hl' : AtomL l') : ∀ (l : List Term), AtomL l →
    «subset?/2» (T l) (T l') = .ok Term.true → ∀ x ∈ l, x ∈ l' := by
  intro l
  induction l with
  | nil => intro _ _ x hx; simp at hx
  | cons c l ih =>
    intro hl h x hx
    have hc : IsAtom c := hl c (by simp)
    simp only [T, Term.list_cons] at h
    simp only [«subset?/2», member_tr c l' hc hl'] at h
    obtain ⟨h1, h2⟩ := andAlso_true_b true _ _ h
    have hcm : c ∈ l' := by
      by_cases hm : c ∈ l'
      · exact hm
      · simp [hm, Term.true] at h1
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hcm
    · exact ih (fun y hy => hl y (by simp [hy])) (by simpa [T] using h2) x hx

theorem complete_of (cs : List C) (hwf : WF cs) (h : «complete?/1» (encC cs) = .ok Term.true) :
    ∀ s ∈ cs.map toS, ∀ c ∈ fsL (keysL cs) [], hasL s.2.2 c = Bool.true := by
  simp only [«complete?/1», cols_tr cs hwf, bind, Except.bind] at h
  have key : ∀ (cs' : List C), (∀ x ∈ cs', x ∈ cs) → «complete?/2» (encC cs') (T (fsL (keysL cs) [])) = .ok Term.true →
      ∀ s ∈ cs'.map toS, ∀ c ∈ fsL (keysL cs) [], hasL s.2.2 c = Bool.true := by
    intro cs'
    induction cs' with
    | nil => intro _ _ s hs; simp at hs
    | cons x cs' ih =>
      intro hsub h s hs c hc
      obtain ⟨-, -, hset⟩ := hwf x (hsub x (by simp))
      have hk : AtomK x.2.2 := fun p hp => (col_of p.1 (hset p hp).1).1
      obtain ⟨v, g, kv⟩ := x
      simp only [encC, List.map_cons, T, Term.list_cons] at h
      simp only [«complete?/2», skeys_tr, bind, Except.bind] at h
      obtain ⟨h1, h2⟩ := andAlso_true_b true _ _ h
      rcases List.mem_cons.mp hs with rfl | hs'
      · exact hasL_of_mem _ _ (subset_of _ (fun y hy => by
            obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy; exact hk p hp) _ (cols_atoms cs hwf) h1 c hc)
      · exact ih (fun z hz => hsub z (by simp [hz])) (by simpa [encC, T] using h2) s (by simpa using hs') c hc
  exact key cs (fun x hx => hx) h



-- ===================== the update path: a hold against a prior row =====================

theorem eqeq_nm (a b : String) :
    Erlang.erlang.«==/2» (nmT (Term.atom a)) (nmT (Term.atom b)) = .ok (if a = b then Term.true else Term.false) := by
  simp [Erlang.erlang.«==/2», nmT, Term.equal_eq_decide, Lynx.Term.binary_compare_eq, String.toByteArray_inj]

theorem colname_tr (a : String) : Elixir.AshStrangler.Eval.«column_name/1» (Term.atom a) = .ok (nmT (Term.atom a)) := by
  simp [Elixir.AshStrangler.Eval.«column_name/1», Erlang.erlang.«atom_to_binary/1», Erlang.erlang.«atom_to_binary/2», nmT]

theorem stored_in_tr (c : Term) (hc : IsAtom c) : ∀ (kv : List (Term × Term)), AtomK kv →
    Elixir.AshStrangler.Eval.«stored_in/2» (encKV kv) (nmT c) = .ok (getL kv c) := by
  obtain ⟨a, rfl⟩ := hc
  intro kv
  induction kv with
  | nil => intro _; simp [encKV, T, Elixir.AshStrangler.Eval.«stored_in/2», getL]
  | cons p kv ih =>
    intro hk
    obtain ⟨k, x⟩ := p
    obtain ⟨b, rfl⟩ := hk (k, x) (by simp)
    have ih' := ih (fun q hq => hk q (by simp [hq]))
    by_cases h : b = a
    · subst h
      simp [encKV, T, kvT, Elixir.AshStrangler.Eval.«stored_in/2», colname_tr, eqeq_nm, getL, Term.true]
    · have h' : ¬ Term.atom b = Term.atom a := fun e => h (by simpa using e)
      simp only [encKV, T, List.map_cons, Term.list_cons] at ih' ⊢
      simp [Elixir.AshStrangler.Eval.«stored_in/2», kvT, colname_tr, eqeq_nm, h, h', ih', getL, List.find?_cons, Term.false] at ih' ⊢


def priorT (es : List (Term × Term)) : Term :=
  Term.map [(Term.atom "attributes", Term.map []), (Term.atom "columns", Term.map es)]

theorem stored_tr (es : List (Term × Term)) (hk : AtomK (Lynx.Term.mapEntries es)) (c : Term) (hc : IsAtom c) :
    Elixir.AshStrangler.Eval.«stored/2» (Term.map es) (nmT c) = .ok (getL (Lynx.Term.mapEntries es) c) := by
  have h := stored_in_tr c hc _ hk
  simp [Elixir.AshStrangler.Eval.«stored/2», Erlang.maps.«to_list/1»]
  exact h

theorem ev_hold_P (c fbv v : Term) (es : List (Term × Term)) (hk : AtomK (Lynx.Term.mapEntries es)) (hc : IsAtom c) (hf : Lit fbv) :
    Ev (holdN c fbv) (ctxPut v (priorT es)) (getL (Lynx.Term.mapEntries es) c) 2 := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [show m + 2 = (m + 1) + 1 from rfl, eval_succ_s]
  simp [Elixir.AshStrangler.Eval.«eval/2», Lynx.Dispatcher.step, Lynx.Term.getMapKeys, holdN, callB, T, ctxPut, priorT, stored_tr es hk c hc]


noncomputable def cellValU (kv : List (Term × Term)) (c : Term) (kvP : List (Term × Term)) : Term :=
  if hasL kv c = Bool.true then getL kv c else getL kvP c

noncomputable def triplesU (ss : List S) (c fbv : Term) (kvP : List (Term × Term)) : List Tr :=
  (ss.filter fun s => decide (s.2.1 ≠ Term.atom "otherwise")).map fun s => (s.1, cellExpr s.2.2 c fbv, cellValU s.2.2 c kvP)

theorem pairsL_eqU (ss : List S) (c fbv : Term) (kvP : List (Term × Term)) :
    pairsL ss c fbv = (triplesU ss c fbv kvP).map (fun t => Term.tuple #[t.1, t.2.1]) := by
  induction ss with
  | nil => simp [pairsL, triplesU]
  | cons s ss ih =>
    by_cases h : s.2.1 = Term.atom "otherwise"
    · simp [pairsL, triplesU, List.flatMap_cons, List.filter_cons, h] at ih ⊢; exact ih
    · simp [pairsL, triplesU, List.flatMap_cons, List.filter_cons, h] at ih ⊢; exact ih

theorem mem_triplesU (ss : List S) (c fb : Term) (kvP : List (Term × Term)) (t : Tr) (h : t ∈ triplesU ss c fb kvP) :
    ∃ s ∈ ss, t = (s.1, cellExpr s.2.2 c fb, cellValU s.2.2 c kvP) := by
  simp only [triplesU, List.mem_map, List.mem_filter] at h
  obtain ⟨s, ⟨hs, -⟩, e⟩ := h
  exact ⟨s, hs, e.symm⟩

theorem ev_cellU (kv : List (Term × Term)) (c fbv v : Term) (es : List (Term × Term)) (hv : ∀ p ∈ kv, TriT p.2) (hf : TriT fbv)
    (hk : AtomK (Lynx.Term.mapEntries es)) (hc : IsAtom c) :
    Ev (cellExpr kv c fbv) (ctxPut v (priorT es)) (cellValU kv c (Lynx.Term.mapEntries es)) 2 := by
  by_cases h : hasL kv c = Bool.true
  · have := ev_cell_h kv c fbv v (priorT es) hv h
    simpa [cellValU, cellVal, h] using this
  · have h' : ¬ hasL kv c = Bool.true := h
    simp only [cellExpr, cellValU, h', if_false]
    exact ev_hold_P c fbv v es hk hc (lit_of_sc (by rcases hf with e | e | e <;> rw [e] <;> exact Or.inr (Or.inl ⟨_, rfl⟩)))

theorem ev_write_colU (ss : List S) (o : S) (hoss : o ∈ ss)
    (hk : ∀ s ∈ ss, AtomK s.2.2) (hv : ∀ s ∈ ss, ∀ p ∈ s.2.2, TriT p.2)
    (hvals : ∀ s ∈ ss, IsAtom s.1 ∧ s.1 ≠ Term.atom "nil" ∧ s.1 ≠ Term.atom "true" ∧ s.1 ≠ Term.atom "false")
    (v c : Term) (es : List (Term × Term)) (hkP : AtomK (Lynx.Term.mapEntries es)) (hc : IsAtom c)
    (hva : IsAtom v) (hv1 : v ≠ Term.atom "nil") (hv2 : v ≠ Term.atom "true") (hv3 : v ≠ Term.atom "false") :
    Ev (scNode (pairsL ss c (getL o.2.2 c)) (getL o.2.2 c)) (ctxPut v (priorT es))
      (sc3Val v (triplesU ss c (getL o.2.2 c) (Lynx.Term.mapEntries es)) (getL o.2.2 c)) (2 + 3) := by
  have hfbT := getL_tri o.2.2 (fun p hp => hv o hoss p hp) c
  have hfbL : Lit (getL o.2.2 c) := lit_of_sc (by rcases hfbT with e | e | e <;> rw [e] <;> exact Or.inr (Or.inl ⟨_, rfl⟩))
  have hfn : getL o.2.2 c ≠ Term.atom "none" := by rcases hfbT with e | e | e <;> rw [e] <;> simp
  have key := eval_case3 2 (triplesU ss c (getL o.2.2 c) (Lynx.Term.mapEntries es)) (getL o.2.2 c) (ctxPut v (priorT es)) v hfbL hfn
    (fun m => by
      have := refA_ev m v (priorT es) (plain_of_sc (Or.inr (Or.inl ⟨tn v, by obtain ⟨t, rfl⟩ := hva; rfl⟩)))
      simpa [ctxPut] using this)
    (fun t ht => by
      obtain ⟨s, hs, rfl⟩ := mem_triplesU _ _ _ _ t ht
      exact lit_of_sc (by obtain ⟨a, ha⟩ := (hvals s hs).1; exact Or.inr (Or.inl ⟨a, ha⟩)))
    (fun t ht => by
      obtain ⟨s, hs, rfl⟩ := mem_triplesU _ _ _ _ t ht
      obtain ⟨ha, h1, h2, h3⟩ := hvals s hs
      exact cmp_atoms v s.1 hva ha hv1 hv2 hv3 h1 h2 h3)
    (fun t ht => by
      obtain ⟨s, hs, rfl⟩ := mem_triplesU _ _ _ _ t ht
      exact ev_cellU s.2.2 c _ v es (hv s hs) hfbT hkP hc)
  simpa [scNode3, pairsL_eqU ss c (getL o.2.2 c) (Lynx.Term.mapEntries es)] using key

noncomputable def updKV (ss : List S) (o : S) (v : Term) (cols : List Term) (kvP : List (Term × Term)) : List (Term × Term) :=
  cols.map fun c => (c, sc3Val v (triplesU ss c (getL o.2.2 c) kvP) (getL o.2.2 c))

theorem put_main_U (es : List (Term × Term)) (hkP : AtomK (Lynx.Term.mapEntries es)) (cs : List C) (hwf : WF cs) (co : C)
    (hco : cs.filter (fun x => decide (x.2.1 = Term.atom "otherwise")) = [co])
    (hcols : fsL (keysL cs) [] ≠ [])
    (v : Term) (hva : IsAtom v) (hv1 : v ≠ Term.atom "nil") (hv2 : v ≠ Term.atom "true")
    (hv3 : v ≠ Term.atom "false") (n : Nat) (hn : 5 ≤ n) :
    Elixir.AshStrangler.Eval.«put/3» (DT (n + 2))
      (lensM (chainP (arms2 (cs.map toS)) (fb (cs.map toS))) (T (writesL (cs.map toS) (toS co) (fsL (keysL cs) []))))
      (Term.map [(Term.atom "s", v)]) (optsPr (priorT es))
      = .ok (Term.tuple #[Term.atom "ok", encKV (updKV (cs.map toS) (toS co) v (fsL (keysL cs) []) (Lynx.Term.mapEntries es))]) := by
  obtain ⟨hk, hv, hvals, hat⟩ := wf_facts cs hwf
  have hoss : toS co ∈ cs.map toS := by
    have : co ∈ cs.filter (fun x => decide (x.2.1 = Term.atom "otherwise")) := by simp [hco]
    exact List.mem_map.mpr ⟨co, (List.mem_filter.mp this).1, rfl⟩
  let ss := cs.map toS
  let o := toS co
  let cols := fsL (keysL cs) []
  let ws : List Tr := cols.map fun c => (c, scNode (pairsL ss c (getL o.2.2 c)) (getL o.2.2 c), sc3Val v (triplesU ss c (getL o.2.2 c) (Lynx.Term.mapEntries es)) (getL o.2.2 c))
  have hne : ws ≠ [] := by
    intro h; apply hcols; simpa [ws] using h
  have hr : ∀ w ∈ ws, Ev w.2.1 (ctxPut v (priorT es)) w.2.2 5 := by
    intro w hw
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hw
    exact ev_write_colU ss o hoss hk hv hvals v c es hkP (cols_atoms cs hwf c hc) hva hv1 hv2 hv3
  have key := put_tr_P (priorT es) n 5 (chainP (arms2 ss) (fb ss)) ws hne v hr hn
  have e1 : (ws.map fun w => Term.tuple #[w.1, w.2.1]) = writesL ss o cols := by
    simp [ws, writesL, List.map_map, Function.comp_def]
  have e2 : (ws.map fun w => Term.tuple #[w.1, w.2.2]) = (updKV ss o v cols (Lynx.Term.mapEntries es)).map kvT := by
    simp [ws, updKV, List.map_map, Function.comp_def, kvT]
  rw [e1] at key
  simpa [T, encKV, e2] using key


theorem ufb_tr (c : Term) (hc : IsAtom c) : ∀ (cs : List C), WF cs → ∀ co : C,
    cs.filter (fun x => decide (x.2.1 = Term.atom "otherwise")) = [co] →
    «ufb/2» (encC cs) c = .ok (getL co.2.2 c) := by
  intro cs
  induction cs with
  | nil => intro _ co h; simp at h
  | cons x cs ih =>
    intro hwf co h
    obtain ⟨-, -, hset⟩ := hwf x (by simp)
    have hk : AtomK x.2.2 := fun p hp => (col_of p.1 (hset p hp).1).1
    obtain ⟨v, g, kv⟩ := x
    simp only [encC, List.map_cons, T, Term.list_cons]
    by_cases hg : g = Term.atom "otherwise"
    · subst hg
      simp [List.filter_cons] at h
      obtain ⟨rfl, -⟩ := h
      simp [«ufb/2», get_tr kv c hk hc, kvT]
    · simp [List.filter_cons, hg] at h
      have := ih (fun y hy => hwf y (by simp [hy])) co (by simpa using h)
      simp only [encC] at this
      simp [«ufb/2», hg, this, kvT]

theorem upick_tr (v c fb : Term) (kvP : List (Term × Term)) (hkP : AtomK kvP) (hv : IsAtom v) (hc : IsAtom c) : ∀ (cs : List C), WF cs →
    «upick/5» (encC cs) v c (encKV kvP) fb = .ok (sc3Val v (triplesU (cs.map toS) c fb kvP) fb) := by
  intro cs
  induction cs with
  | nil => intro _; simp [encC, T, «upick/5», sc3Val, hit3, triplesU]
  | cons s cs ih =>
    intro hwf
    have ih' := ih (fun x hx => hwf x (by simp [hx]))
    obtain ⟨hval, hg, hset⟩ := hwf s (by simp)
    obtain ⟨hva, -, -, -⟩ := col_of s.1 hval
    have hk : AtomK s.2.2 := fun p hp => (col_of p.1 (hset p hp).1).1
    simp only [encC, List.map_cons, T, Term.list_cons] at ih' ⊢
    obtain ⟨v1, g, kv⟩ := s
    by_cases hgo : g = Term.atom "otherwise"
    · subst hgo
      simp [«upick/5», ih', triplesU, toS, bgOf_oth, List.filter_cons, kvT]
    · have hne : bgOf g ≠ Term.atom "otherwise" := fun e => hgo ((bgOf_facts _ hg).2.mp e)
      by_cases he : v1 = v
      · subst he
        simp [«upick/5», triplesU, toS, hne, List.filter_cons, kvT, eq2_atom _ _ hva hv, sc3Val, hit3, has_tr kv c hk hc, cellValU, hgo, sc3Val_cons, get_tr kv c hk hc, get_tr kvP c hkP hc]
        by_cases hh : hasL kv c = Bool.true <;> simp [hh]
      · have he' : ¬ v = v1 := fun e => he e.symm
        simp [«upick/5», triplesU, toS, hne, List.filter_cons, kvT, eq2_atom _ _ hva hv, he, he', hgo, sc3Val_cons] at ih' ⊢
        exact ih'

theorem ucell_tr (v c : Term) (kvP : List (Term × Term)) (hkP : AtomK kvP) (hv : IsAtom v) (hc : IsAtom c) (cs : List C) (hwf : WF cs) (co : C)
    (hco : cs.filter (fun x => decide (x.2.1 = Term.atom "otherwise")) = [co]) :
    «ucell/4» (encC cs) v c (encKV kvP) = .ok (sc3Val v (triplesU (cs.map toS) c (getL (toS co).2.2 c) kvP) (getL (toS co).2.2 c)) := by
  simp [«ucell/4», ufb_tr c hc cs hwf co hco, upick_tr v c _ kvP hkP hv hc cs hwf, toS]

noncomputable def updL (ss : List S) (o : S) (v : Term) (cols : List Term) (kvP : List (Term × Term)) : List Term :=
  cols.map fun c => Term.tuple #[c, sc3Val v (triplesU ss c (getL o.2.2 c) kvP) (getL o.2.2 c)]

theorem upd_row_tr (v : Term) (hv : IsAtom v) (kvP : List (Term × Term)) (hkP : AtomK kvP) (cs : List C) (hwf : WF cs) (co : C)
    (hco : cs.filter (fun x => decide (x.2.1 = Term.atom "otherwise")) = [co]) (cols : List Term) (hcols : AtomL cols) :
    «upd_row/4» (T cols) (encC cs) v (encKV kvP) = .ok (T (updL (cs.map toS) (toS co) v cols kvP)) := by
  induction cols with
  | nil => simp [T, «upd_row/4», updL]
  | cons c cols ih =>
    have ih' := ih (fun x hx => hcols x (by simp [hx]))
    simp only [T, List.map_cons, Term.list_cons] at ih' ⊢
    simp [«upd_row/4», ucell_tr v c kvP hkP hv (hcols c (by simp)) cs hwf co hco, ih', updL, T]

theorem upd_tr (kvP : List (Term × Term)) (hkP : AtomK kvP) (cs : List C) (hwf : WF cs) (co : C)
    (hco : cs.filter (fun x => decide (x.2.1 = Term.atom "otherwise")) = [co]) (v : Term) (hv : IsAtom v) :
    «upd/3» (encC cs) v (encKV kvP) = .ok (T (updL (cs.map toS) (toS co) v (fsL (keysL cs) []) kvP)) := by
  simp [«upd/3», cols_tr cs hwf, upd_row_tr v hv kvP hkP cs hwf co hco _ (cols_atoms cs hwf)]

theorem updL_enc (ss : List S) (o : S) (v : Term) (cols : List Term) (kvP : List (Term × Term)) :
    T (updL ss o v cols kvP) = encKV (updKV ss o v cols kvP) := by
  simp [updL, updKV, encKV, kvT, List.map_map, Function.comp_def]


theorem set_enc : ∀ (kv : List (Term × Term)), «set?/1» (encKV kv) = .ok Term.true →
    ∀ p ∈ kv, «col?/1» p.1 = .ok Term.true ∧ «lit?/1» p.2 = .ok Term.true := by
  intro kv
  induction kv with
  | nil => intro _ p hp; simp at hp
  | cons q kv ih =>
    intro h p hp
    simp only [encKV, T, List.map_cons, Term.list_cons, kvT, «set?/1»] at h
    obtain ⟨h12, h3⟩ := andAlso_true_b true _ _ h
    obtain ⟨h1, h2⟩ := andAlso_true_b true _ _ h12
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨h1, h2⟩
    · exact ih (by simpa [encKV, T] using h3) p hp

theorem prior_of (p : Term) (h : «prior?/1» p = .ok Term.true) :
    ∃ es, p = Term.map es ∧ AtomK (Lynx.Term.mapEntries es) ∧ ∀ q ∈ Lynx.Term.mapEntries es, TriT q.2 := by
  cases p with
  | map es =>
    simp [«prior?/1», Erlang.erlang.«is_map/1», Lynx.Except.andAlso, Erlang.maps.«to_list/1»] at h
    have hs := set_enc (Lynx.Term.mapEntries es) h
    exact ⟨es, rfl, fun q hq => (col_of q.1 (hs q hq).1).1, fun q hq => lit_of q.2 (hs q hq).2⟩
  | _ => simp [«prior?/1», Erlang.erlang.«is_map/1», Lynx.Except.andAlso] at h

theorem to_list_enc (es : List (Term × Term)) :
    Erlang.maps.«to_list/1» (Term.map es) = .ok (encKV (Lynx.Term.mapEntries es)) := by
  simp [Erlang.maps.«to_list/1»]; rfl

theorem prior_enc (es : List (Term × Term)) : «prior/1» (Term.map es) = .ok (priorT es) := by
  simp [«prior/1», priorT]

theorem collapse_update_row_law (states v p : Term) (canonical_states : Canonical states) (canonical_v : Canonical v)
    (canonical_p : Canonical p)
    (requires : «collapse_update_row:requires/3» states v p = Except.ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «collapse_update_row:ensures/3» Erlang.program.fun_table depth states v p = Except.ok Term.true := by
  simp only [«collapse_update_row:requires/3»] at requires
  obtain ⟨r12, r3⟩ := andAlso_true_b true _ _ requires
  obtain ⟨r1, r2⟩ := andAlso_true_b true _ _ r12
  obtain ⟨cs, rfl, hwf, hoc, hcols, -⟩ := domain_of states r1
  obtain ⟨hva, hv1, hv2, hv3⟩ := col_of v r2
  obtain ⟨es, rfl, hkP, hvP⟩ := prior_of p r3
  obtain ⟨co, hco⟩ := filter_one cs hoc
  refine ⟨7, fun depth hdepth => ?_⟩
  obtain ⟨d, rfl⟩ : ∃ d, depth = d + 7 := ⟨depth - 7, by omega⟩
  have hl := lens_tr (d + 6) cs hwf co hco
  have hp := put_main_U es hkP cs hwf co hco hcols v hva hv1 hv2 hv3 (d + 5) (by omega)
  have hu := upd_tr (Lynx.Term.mapEntries es) hkP cs hwf co hco v hva
  rw [updL_enc] at hu
  rw [show d + 5 + 2 = d + 6 + 1 from rfl] at hp
  simp only [«collapse_update_row:ensures/3», Lynx.apply]
  simp [hl, hp, hu, prior_enc, to_list_enc, optsPr, T, eqeq_self] at *


theorem getL_eq_lookup (kv : List (Term × Term)) (hk : AtomK kv) (c : Term) (hc : IsAtom c) :
    getL kv c = (Lynx.Term.mapLookup kv c).getD (Term.atom "nil") := by
  induction kv with
  | nil => simp [getL, mapLookup_nil']
  | cons p kv ih =>
    have hp : IsAtom p.1 := hk p (by simp)
    have ih' := ih (fun q hq => hk q (by simp [hq]))
    rw [mapLookup_cons' p kv c hp hc]
    by_cases h : p.1 = c
    · simp [getL, List.find?_cons, h]
    · simpa [getL, List.find?_cons, h] using ih'

theorem mem_mapPut_fst {entry : Term × Term} {key value : Term} (hkey : IsAtom key) {entries : List (Term × Term)}
    (member : entry ∈ Lynx.Term.mapPut key value entries) : entry.1 = key ∨ entry ∈ entries := by
  obtain ⟨k, rfl⟩ := hkey
  induction entries with
  | nil =>
    simp only [Lynx.Term.mapPut, List.mem_singleton] at member
    exact .inl (by rw [member])
  | cons head rest ih =>
    simp only [Lynx.Term.mapPut] at member
    split at member
    · rename_i hq
      simp only [List.mem_cons] at member
      rcases member with same | member
      · left; rw [same]
        simp only [Lynx.Term.equalExact_eq_decide, decide_eq_true_eq] at hq
        exact (Lynx.Term.compareExact_eq_atom head.1 k).mp (Lynx.Term.compareExact_eq_symm hq)
      · exact .inr (List.mem_cons_of_mem _ member)
    · simp only [List.mem_cons] at member
      rcases member with same | member
      · exact .inr (same ▸ List.mem_cons_self)
      · rcases ih member with same | member
        · exact .inl same
        · exact .inr (List.mem_cons_of_mem _ member)

theorem mem_mapPutAll_fst {entry : Term × Term} {entries pairs : List (Term × Term)} (hp : AtomK pairs)
    (member : entry ∈ Lynx.Term.mapPutAll entries pairs) : entry ∈ entries ∨ ∃ pair ∈ pairs, entry.1 = pair.1 := by
  induction pairs generalizing entries with
  | nil => exact .inl member
  | cons pair rest ih =>
    rcases ih (fun q hq => hp q (by simp [hq])) member with old | ⟨added, mem, same⟩
    · rcases mem_mapPut_fst (hp pair (by simp)) old with same | old
      · exact .inr ⟨pair, List.mem_cons_self, same⟩
      · exact .inl old
    · exact .inr ⟨added, List.mem_cons_of_mem _ mem, same⟩

theorem getL_map_self (cols : List Term) (g : Term → Term) (c : Term) (h : c ∈ cols) :
    getL (cols.map fun x => (x, g x)) c = g c := by
  induction cols with
  | nil => simp at h
  | cons x cols ih =>
    by_cases hx : x = c
    · subst hx; simp [getL, List.find?_cons]
    · have : c ∈ cols := by
        rcases List.mem_cons.mp h with e | e
        · exact absurd e.symm hx
        · exact e
      have h2 := ih this
      have hx' : (decide (((x, g x) : Term × Term).1 = c)) = Bool.false := by simp [hx]
      simp only [getL, List.map_cons, List.find?_cons, hx'] at h2 ⊢
      exact h2

theorem sc3_first (v c fb : Term) (kvP : List (Term × Term)) : ∀ ss : List S,
    sc3Val v (triplesU ss c fb kvP) fb =
      match ss.find? (fun s => decide (s.2.1 ≠ Term.atom "otherwise" ∧ v = s.1)) with
      | some s => cellValU s.2.2 c kvP
      | none => fb := by
  intro ss
  induction ss with
  | nil => simp [triplesU, sc3Val, hit3]
  | cons s ss ih =>
    by_cases hg : s.2.1 = Term.atom "otherwise"
    · simp [triplesU, List.filter_cons, hg, List.find?_cons] at ih ⊢; exact ih
    · by_cases hv : v = s.1
      · simp [triplesU, List.filter_cons, hg, List.find?_cons, sc3Val_cons, hv]
      · simp [triplesU, List.filter_cons, hg, List.find?_cons, sc3Val_cons, hv] at ih ⊢; exact ih


theorem upd_idem (ss : List S) (o : S) (v : Term) (cols : List Term) (kvP kvP' : List (Term × Term))
    (h : ∀ c ∈ cols, getL kvP' c = getL (updKV ss o v cols kvP) c) :
    updKV ss o v cols kvP' = updKV ss o v cols kvP := by
  simp only [updKV]
  apply List.map_congr_left
  intro c hc
  have hg := h c hc
  simp only [updKV] at hg
  rw [getL_map_self cols (fun c => sc3Val v (triplesU ss c (getL o.2.2 c) kvP) (getL o.2.2 c)) c hc] at hg
  rw [sc3_first v c _ kvP, sc3_first v c _ kvP'] at *
  cases hf : ss.find? (fun s => decide (s.2.1 ≠ Term.atom "otherwise" ∧ v = s.1)) with
  | none => rfl
  | some s =>
    simp only [hf, cellValU] at hg ⊢
    by_cases hh : hasL s.2.2 c = Bool.true
    · simp [hh]
    · simp [hh] at hg ⊢
      rw [hg]

theorem updKV_ok (kvP : List (Term × Term)) (hvP : ∀ q ∈ kvP, TriT q.2) (cs : List C) (hwf : WF cs) (co : C)
    (hco : cs.filter (fun x => decide (x.2.1 = Term.atom "otherwise")) = [co]) (v : Term) :
    RowOK (updKV (cs.map toS) (toS co) v (fsL (keysL cs) []) kvP) := by
  obtain ⟨hk, hv, hvals, hat⟩ := wf_facts cs hwf
  have hoss : toS co ∈ cs.map toS := by
    have : co ∈ cs.filter (fun x => decide (x.2.1 = Term.atom "otherwise")) := by simp [hco]
    exact List.mem_map.mpr ⟨co, (List.mem_filter.mp this).1, rfl⟩
  refine ⟨by simpa [updKV, List.map_map, Function.comp_def] using fsL_nodup (keysL cs) [], ?_, ?_⟩
  · intro p hp
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hp
    exact cols_atoms cs hwf c hc
  · intro p hp
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hp
    have hfb := getL_tri (toS co).2.2 (fun p hp => hv _ hoss p hp) c
    refine sc3Val_tri v _ hfb _ (fun t ht => ?_)
    obtain ⟨s, hs, rfl⟩ := mem_triplesU _ _ _ _ t ht
    simp only [cellValU]
    split
    · exact getL_tri s.2.2 (fun p hp => hv s hs p hp) c
    · exact getL_tri kvP hvP c

theorem upd_fwd (kvP : List (Term × Term)) (hvP : ∀ q ∈ kvP, TriT q.2) (cs : List C) (hwf : WF cs) (co : C)
    (hco : cs.filter (fun x => decide (x.2.1 = Term.atom "otherwise")) = [co])
    (hhave : ∃ c ∈ cs, c.2.1 = Term.atom "otherwise")
    (hcov : ∀ c ∈ cs, c.2.1 ≠ Term.atom "otherwise" → «gcover?/2» c.2.1 (T (fsL (keysL cs) [])) = .ok Term.true)
    (v : Term) (W : Term) :
    ∃ K R, IsAtom R ∧ (∃ x ∈ cs, x.1 = R) ∧ «read/2» (encC cs) (encKV (updKV (cs.map toS) (toS co) v (fsL (keysL cs) []) kvP)) = .ok R ∧ ∀ n, K ≤ n →
      Elixir.AshStrangler.Eval.«forward/3» (DT n) (lensM (chainP (arms2 (cs.map toS)) (fb (cs.map toS))) W)
        (Term.map (Lynx.Term.mapPutAll [] (updKV (cs.map toS) (toS co) v (fsL (keysL cs) []) kvP))) optsN = .ok R :=
  fwd_main cs hwf hhave (updKV (cs.map toS) (toS co) v (fsL (keysL cs) []) kvP) (updKV_ok kvP hvP cs hwf co hco v)
    (by simpa [updKV, List.map_map, Function.comp_def] using hcov) W

theorem collapse_update_then_read_law (states v p : Term) (canonical_states : Canonical states) (canonical_v : Canonical v)
    (canonical_p : Canonical p)
    (requires : «collapse_update_then_read:requires/3» states v p = Except.ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «collapse_update_then_read:ensures/3» Erlang.program.fun_table depth states v p = Except.ok Term.true := by
  simp only [«collapse_update_then_read:requires/3»] at requires
  obtain ⟨r12, r3⟩ := andAlso_true_b true _ _ requires
  obtain ⟨r1, r2⟩ := andAlso_true_b true _ _ r12
  obtain ⟨cs, rfl, hwf, hoc, hcols, hcov⟩ := domain_of states r1
  obtain ⟨hva, hv1, hv2, hv3⟩ := col_of v r2
  obtain ⟨es, rfl, hkP, hvP⟩ := prior_of p r3
  obtain ⟨co, hco⟩ := filter_one cs hoc
  have hhave : ∃ c ∈ cs, c.2.1 = Term.atom "otherwise" := ⟨co, by
    have : co ∈ cs.filter (fun x => decide (x.2.1 = Term.atom "otherwise")) := by simp [hco]
    have := List.mem_filter.mp this
    exact ⟨this.1, by simpa using this.2⟩⟩
  obtain ⟨K, R, -, -, hrd, hfw⟩ := upd_fwd (Lynx.Term.mapEntries es) hvP cs hwf co hco hhave hcov v (T (writesL (cs.map toS) (toS co) (fsL (keysL cs) [])))
  refine ⟨K + 7, fun depth hdepth => ?_⟩
  obtain ⟨d, rfl⟩ : ∃ d, depth = d + (K + 7) := ⟨depth - (K + 7), by omega⟩
  have hl := lens_tr (d + K + 6) cs hwf co hco
  have hp := put_main_U es hkP cs hwf co hco hcols v hva hv1 hv2 hv3 (d + K + 5) (by omega)
  have hu := upd_tr (Lynx.Term.mapEntries es) hkP cs hwf co hco v hva
  have hf := hfw (d + K + 7) (by omega)
  have hm := map_new_tr (DT (d + (K + 7))) (updKV (cs.map toS) (toS co) v (fsL (keysL cs) []) (Lynx.Term.mapEntries es))
  rw [updL_enc] at hu
  simp only [«collapse_update_then_read:ensures/3», Lynx.apply]
  rw [show d + (K + 7) = d + K + 6 + 1 by omega] at hm ⊢
  rw [show d + K + 5 + 2 = d + K + 6 + 1 from rfl] at hp
  rw [show d + K + 7 = d + K + 6 + 1 from rfl] at hf
  simp only [T, optsN, optsPr] at hl hp hu hrd hf hm
  simp [hl, hp, hu, hrd, hf, hm, prior_enc, to_list_enc, eqeq_self]

theorem updKV_atoms (ss : List S) (o : S) (v : Term) (cols : List Term) (hc : AtomL cols) (kvP : List (Term × Term)) :
    AtomK (updKV ss o v cols kvP) := by
  intro p hp
  obtain ⟨c, hcm, rfl⟩ := List.mem_map.mp hp
  exact hc c hcm

theorem collapse_update_idempotent_law (states v p : Term) (canonical_states : Canonical states) (canonical_v : Canonical v)
    (canonical_p : Canonical p)
    (requires : «collapse_update_idempotent:requires/3» states v p = Except.ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «collapse_update_idempotent:ensures/3» Erlang.program.fun_table depth states v p = Except.ok Term.true := by
  simp only [«collapse_update_idempotent:requires/3»] at requires
  obtain ⟨r12, r3⟩ := andAlso_true_b true _ _ requires
  obtain ⟨r1, r2⟩ := andAlso_true_b true _ _ r12
  obtain ⟨cs, rfl, hwf, hoc, hcols, -⟩ := domain_of states r1
  obtain ⟨hva, hv1, hv2, hv3⟩ := col_of v r2
  obtain ⟨es, rfl, hkP, hvP⟩ := prior_of p r3
  obtain ⟨co, hco⟩ := filter_one cs hoc
  refine ⟨7, fun depth hdepth => ?_⟩
  obtain ⟨d, rfl⟩ : ∃ d, depth = d + 7 := ⟨depth - 7, by omega⟩
  obtain ⟨U, hU⟩ : ∃ U, U = updKV (cs.map toS) (toS co) v (fsL (keysL cs) []) (Lynx.Term.mapEntries es) := ⟨_, rfl⟩
  have hUa : AtomK U := by rw [hU]; exact updKV_atoms _ _ _ _ (cols_atoms cs hwf) _
  have hUm : U.map Prod.fst = fsL (keysL cs) [] := by
    simp [hU, updKV, List.map_map, Function.comp_def]
  have hUnd : (U.map Prod.fst).Nodup := by rw [hUm]; exact fsL_nodup (keysL cs) []
  have hkP' : AtomK (Lynx.Term.mapEntries (Lynx.Term.mapPutAll [] U)) := by
    intro q hq
    have hm := Lynx.Term.mem_of_mem_mapEntries hq
    rcases mem_mapPutAll_fst hUa hm with h | ⟨pair, hpair, e⟩
    · simp at h
    · rw [e]; exact hUa pair hpair
  have hcond : ∀ c ∈ fsL (keysL cs) [], getL (Lynx.Term.mapEntries (Lynx.Term.mapPutAll [] U)) c =
      getL (updKV (cs.map toS) (toS co) v (fsL (keysL cs) []) (Lynx.Term.mapEntries es)) c := by
    intro c hc
    rw [← hU]
    have hca := cols_atoms cs hwf c hc
    rw [getL_eq_lookup _ hkP' c hca, Lynx.Term.mapLookup_mapEntries, lookup_row U hUa hUnd c hca]
    have : hasL U c = Bool.true := hasL_of_mem U c (by rw [hUm]; exact hc)
    simp [this]
  have hidem := upd_idem (cs.map toS) (toS co) v (fsL (keysL cs) []) (Lynx.Term.mapEntries es)
    (Lynx.Term.mapEntries (Lynx.Term.mapPutAll [] U)) hcond
  have hl := lens_tr (d + 6) cs hwf co hco
  have hp := put_main_U es hkP cs hwf co hco hcols v hva hv1 hv2 hv3 (d + 5) (by omega)
  have hq := put_main_U (Lynx.Term.mapPutAll [] U) hkP' cs hwf co hco hcols v hva hv1 hv2 hv3 (d + 5) (by omega)
  have hm := map_new_tr (DT (d + 7)) U
  rw [hidem, ← hU] at hq
  rw [← hU] at hp
  rw [show d + 5 + 2 = d + 6 + 1 from rfl] at hp hq
  simp only [«collapse_update_idempotent:ensures/3», Lynx.apply]
  rw [show d + 7 = d + 6 + 1 from rfl] at hm ⊢
  simp only [T, optsN, optsPr] at hl hp hq hm
  simp [hl, hp, hq, hm, prior_enc, eqeq_self]

theorem collapse_complete_update_is_insert_law (states v p : Term) (canonical_states : Canonical states) (canonical_v : Canonical v)
    (canonical_p : Canonical p)
    (requires : «collapse_complete_update_is_insert:requires/3» states v p = Except.ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «collapse_complete_update_is_insert:ensures/3» Erlang.program.fun_table depth states v p = Except.ok Term.true := by
  simp only [«collapse_complete_update_is_insert:requires/3»] at requires
  obtain ⟨r123, r4⟩ := andAlso_true_b true _ _ requires
  obtain ⟨r12, r3⟩ := andAlso_true_b true _ _ r123
  obtain ⟨r1, r2⟩ := andAlso_true_b true _ _ r12
  obtain ⟨cs, rfl, hwf, hoc, hcols, -⟩ := domain_of states r1
  have hcomp := complete_of cs hwf r2
  obtain ⟨hva, hv1, hv2, hv3⟩ := col_of v r3
  obtain ⟨es, rfl, hkP, hvP⟩ := prior_of p r4
  obtain ⟨co, hco⟩ := filter_one cs hoc
  refine ⟨7, fun depth hdepth => ?_⟩
  obtain ⟨d, rfl⟩ : ∃ d, depth = d + 7 := ⟨depth - 7, by omega⟩
  have hl := lens_tr (d + 6) cs hwf co hco
  have hq := put_main_P (priorT es) cs hwf co hco hcols hcomp v hva hv1 hv2 hv3 (d + 5) (by omega)
  have he := eff_tr cs hwf co hco v hva
  rw [show d + 5 + 2 = d + 6 + 1 from rfl] at hq
  simp only [«collapse_complete_update_is_insert:ensures/3», Lynx.apply]
  simp only [T, optsN, optsPr] at hl hq he
  simp [hl, hq, he, prior_enc, eqeq_self]

end Elixir.AshStrangler.LensCollapseUpdate

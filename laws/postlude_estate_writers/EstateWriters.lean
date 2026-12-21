-- SPDX-FileCopyrightText: 2026 Luke Galea
--
-- SPDX-License-Identifier: MIT

module
public import Lynx
import Lynx.Runner.Elab
public import Elixir.AshStrangler.Estate.Report
public import Elixir.AshStrangler.Laws.EstateWritersTest
public import Erlang.program
@[expose] public section

set_option maxHeartbeats 8000000
set_option maxRecDepth 200000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Elixir.AshStrangler.EstateWriters

open Lynx Lynx.Term Classical

def Ex (a b : Term) : Prop := compareExact (fuel a b) a b = .eq

theorem ex_refl (a : Term) : Ex a a := compareExact_self a
theorem ex_symm {a b : Term} (h : Ex a b) : Ex b a := compareExact_eq_symm h
theorem ex_trans {a b c : Term} (h1 : Ex a b) (h2 : Ex b c) : Ex a c := compareExact_eq_trans h1 h2

abbrev T3 := Term × Term × Term

def keyT (t : T3) : Term := Term.tuple #[t.1, t.2.1]
def tripT (t : T3) : Term := Term.tuple #[t.1, t.2.1, t.2.2]

noncomputable def wf : List T3 → Term → List Term
  | [], _ => []
  | t :: rest, k => if Ex (keyT t) k then t.2.2 :: wf rest k else wf rest k

noncomputable def addW (acc : List Term) (w : Term) : List Term :=
  if ∃ y ∈ acc, Ex y w then acc else acc ++ [w]

noncomputable def F (ws : List Term) : List Term := ws.foldl addW []

noncomputable def nubSeen (seen : List Term) : List Term → List Term
  | [] => []
  | x :: rest => if ∃ y ∈ seen, Ex y x then nubSeen seen rest else x :: nubSeen (x :: seen) rest

theorem foldl_addW (ws : List Term) : ∀ (acc seen : List Term),
    (∀ y, (∃ z ∈ acc, Ex z y) ↔ (∃ z ∈ seen, Ex z y)) → ws.foldl addW acc = acc ++ nubSeen seen ws := by
  induction ws with
  | nil => intro acc seen _; simp [nubSeen]
  | cons x rest ih =>
    intro acc seen hm
    by_cases hx : ∃ y ∈ acc, Ex y x
    · have hx' : ∃ y ∈ seen, Ex y x := (hm x).mp hx
      simp only [List.foldl_cons, addW, nubSeen, hx, hx', ↓reduceIte]
      exact ih acc seen hm
    · have hx' : ¬ ∃ y ∈ seen, Ex y x := fun h => hx ((hm x).mpr h)
      simp only [List.foldl_cons, addW, nubSeen, hx, hx', ↓reduceIte]
      have := ih (acc ++ [x]) (x :: seen) (by
        intro y
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
        constructor
        · rintro ⟨z, hz | hz, hzy⟩
          · obtain ⟨w, hw, hwy⟩ := (hm y).mp ⟨z, hz, hzy⟩
            exact ⟨w, Or.inr hw, hwy⟩
          · subst hz; exact ⟨z, Or.inl rfl, hzy⟩
        · rintro ⟨z, hz | hz, hzy⟩
          · subst hz; exact ⟨z, Or.inr rfl, hzy⟩
          · obtain ⟨w, hw, hwy⟩ := (hm y).mpr ⟨z, hz, hzy⟩
            exact ⟨w, Or.inl hw, hwy⟩)
      rw [this]; simp

theorem F_eq (ws : List Term) : F ws = nubSeen [] ws := by
  have := foldl_addW ws [] [] (by simp)
  simpa [F] using this

theorem wf_snoc (p : List T3) (t : T3) (k : Term) :
    wf (p ++ [t]) k = wf p k ++ (if Ex (keyT t) k then [t.2.2] else []) := by
  induction p with
  | nil => by_cases h : Ex (keyT t) k <;> simp [wf, h]
  | cons s p ih =>
    by_cases h : Ex (keyT s) k <;> simp [wf, h, ih]

theorem F_snoc (ws : List Term) (w : Term) : F (ws ++ [w]) = addW (F ws) w := by
  simp [F, List.foldl_append]

theorem F_ne_nil {ws : List Term} (h : ws ≠ []) : F ws ≠ [] := by
  rw [F_eq]
  cases ws with
  | nil => exact absurd rfl h
  | cons x rest => simp [nubSeen]


theorem getMapKeys_single (key : Term) (es : List (Term × Term)) :
    Term.getMapKeys [key] (.map es) = (match Term.mapLookup es key with | some v => [v] | none => []) := by
  simp only [Term.getMapKeys, Term.mapLookup, List.mapM_cons, List.mapM_nil]
  cases es.find? (fun entry => equalExact (fuel key entry.1) key entry.1) <;> simp

theorem add_writer_gen (d : Dispatcher) (acc : List Term) (w : Term) :
    Elixir.AshStrangler.Estate.Report.«add_writer/2» d (Term.list acc) w = .ok (Term.list (addW acc w)) := by
  cases acc with
  | nil =>
    simp [Elixir.AshStrangler.Estate.Report.«add_writer/2», Elixir.Enum.«__in__/2», Erlang.erlang.«is_list/1», Lynx.Except.guard, addW, Ex, Erlang.lists.«member/2»]
    simpa using Erlang.erlang.«++/2_lists» [] [w]
  | cons a l =>
    simp [Elixir.AshStrangler.Estate.Report.«add_writer/2», Elixir.Enum.«__in__/2», Erlang.erlang.«is_list/1», Lynx.Except.guard, addW, Ex, Erlang.lists.«member/2», Term.list_cons]
    have hs : compareExact (w.fuel a) w a = Ordering.eq ↔ compareExact (a.fuel w) a w = Ordering.eq :=
      ⟨fun h => compareExact_eq_symm h, fun h => compareExact_eq_symm h⟩
    by_cases h1 : compareExact (a.fuel w) a w = Ordering.eq
    · simp [h1, hs.mpr h1]
    · have h1' : ¬ compareExact (w.fuel a) w a = Ordering.eq := fun h => h1 (hs.mp h)
      by_cases h2 : ∃ x, x ∈ l ∧ compareExact (x.fuel w) x w = Ordering.eq
      · simp [h1, h1', h2]
      · simp [h1, h1', h2]
        simpa using Erlang.erlang.«++/2_lists» (a :: l) [w]


theorem update3_of_lookup (key v found : Term) (es : List (Term × Term)) (h : mapLookup es key = some found) :
    Erlang.maps.«update/3» key v (.map es) = .ok (.map (mapPut key v es)) := by
  apply Erlang.maps.update_of_getMapKeys (found := found)
  rw [getMapKeys_single, h]

theorem put3_gen (key v : Term) (es : List (Term × Term)) :
    Erlang.maps.«put/3» key v (.map es) = .ok (.map (mapPut key v es)) := rfl

theorem fun1_present (n : Nat) (t : T3) (es : List (Term × Term)) (acc : List Term)
    (h : mapLookup es (keyT t) = some (Term.list acc)) :
    Elixir.AshStrangler.Estate.Report.«-writers_by_column/1-fun-1-/2» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (n + 1)) (tripT t) (.map es)
      = .ok (.map (mapPut (keyT t) (Term.list (addW acc t.2.2)) es)) := by
  have h' : mapLookup es (tuple #[t.1, t.2.1]) = some (Term.list acc) := h
  simp [Elixir.AshStrangler.Estate.Report.«-writers_by_column/1-fun-1-/2», tripT, keyT, Elixir.Map.«update/4», getMapKeys_single, h', Lynx.Dispatcher.pure, Lynx.Dispatcher.step, Lynx.Dispatcher.lookup, Lynx.Dispatcher.find,
    Erlang.erlang.«is_function/2», Lynx.Except.guard, Elixir.AshStrangler.Estate.Report.«-writers_by_column/1-fun-0-/2», add_writer_gen, update3_of_lookup _ _ _ _ h']

theorem fun1_absent (n : Nat) (t : T3) (es : List (Term × Term))
    (h : mapLookup es (keyT t) = none) :
    Elixir.AshStrangler.Estate.Report.«-writers_by_column/1-fun-1-/2» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (n + 1)) (tripT t) (.map es)
      = .ok (.map (mapPut (keyT t) (Term.list [t.2.2]) es)) := by
  have h' : mapLookup es (tuple #[t.1, t.2.1]) = none := h
  simp [Elixir.AshStrangler.Estate.Report.«-writers_by_column/1-fun-1-/2», tripT, keyT, Elixir.Map.«update/4», getMapKeys_single, h', Lynx.Dispatcher.pure, Lynx.Dispatcher.step, Lynx.Dispatcher.lookup, Lynx.Dispatcher.find,
    Erlang.erlang.«is_function/2», Lynx.Except.guard, put3_gen]

noncomputable def wrap (ws : List Term) : Option Term := if ws = [] then none else some (Term.list ws)

def Inv (p : List T3) (es : List (Term × Term)) : Prop := ∀ k, mapLookup es k = wrap (F (wf p k))

theorem list_inj : ∀ (a b : List Term), Term.list a = Term.list b → a = b
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [Term.list_cons] at h
  | _ :: _, [], h => by simp [Term.list_cons] at h
  | x :: xs, y :: ys, h => by
    simp only [Term.list_cons, Term.cons.injEq] at h
    rw [h.1, list_inj xs ys h.2]

theorem wf_congr (p : List T3) {a b : Term} (h : Ex a b) : wf p a = wf p b := by
  induction p with
  | nil => rfl
  | cons s p ih =>
    have : Ex (keyT s) a ↔ Ex (keyT s) b := ⟨fun h1 => ex_trans h1 h, fun h1 => ex_trans h1 (ex_symm h)⟩
    by_cases h1 : Ex (keyT s) a
    · simp [wf, h1, this.mp h1, ih]
    · simp [wf, h1, mt this.mpr h1, ih]

theorem addW_ne_nil (ws : List Term) (w : Term) : addW ws w ≠ [] := by
  unfold addW
  split
  · rename_i h
    obtain ⟨y, hy, _⟩ := h
    intro e; rw [e] at hy; simp at hy
  · simp

theorem inv_step (p : List T3) (t : T3) (es : List (Term × Term)) (hi : Inv p es) :
    (∀ acc, mapLookup es (keyT t) = some (Term.list acc) → Inv (p ++ [t]) (mapPut (keyT t) (Term.list (addW acc t.2.2)) es)) ∧
    (mapLookup es (keyT t) = none → Inv (p ++ [t]) (mapPut (keyT t) (Term.list [t.2.2]) es)) := by
  have key : ∀ V, (∀ k, Ex k (keyT t) → wrap (F (wf (p ++ [t]) k)) = some V) →
      Inv (p ++ [t]) (mapPut (keyT t) V es) := by
    intro V hV k
    rw [mapLookup_mapPut]
    by_cases c : compareExact (fuel k (keyT t)) k (keyT t) = .eq
    · simp only [c, ↓reduceIte]; exact (hV k c).symm
    · simp only [c, ↓reduceIte]; rw [hi k]
      have hn : ¬ Ex (keyT t) k := fun h => c (ex_symm h)
      simp [wf_snoc, hn]
  constructor
  · intro acc hacc
    apply key
    intro k hk
    have e1 := hi (keyT t)
    rw [hacc] at e1
    have hkt : Ex (keyT t) k := ex_symm hk
    have e2 : wf p k = wf p (keyT t) := wf_congr p hk
    have hne : F (wf p (keyT t)) ≠ [] := by
      intro e; rw [e] at e1; simp [wrap] at e1
    have hacc' : acc = F (wf p (keyT t)) := by
      simp [wrap, hne] at e1; exact list_inj _ _ e1
    simp only [wf_snoc, hkt, ↓reduceIte, F_snoc, e2, ← hacc']
    simp [wrap, addW_ne_nil]
  · intro hnone
    apply key
    intro k hk
    have e1 := hi (keyT t)
    rw [hnone] at e1
    have hkt : Ex (keyT t) k := ex_symm hk
    have e2 : wf p k = wf p (keyT t) := wf_congr p hk
    have hF : F (wf p (keyT t)) = [] := by
      refine Classical.byContradiction fun hne => ?_
      simp [wrap, hne] at e1
    simp only [wf_snoc, hkt, ↓reduceIte, F_snoc, e2, hF]
    simp [wrap, addW]


def fun1T : Term :=
  Term.function Bool.false "Elixir.AshStrangler.Estate.Report" "-writers_by_column/1-fun-1-" 2 #[]

theorem step_gen (n : Nat) (t : T3) (done : List T3) (es : List (Term × Term)) (hi : Inv done es) :
    ∃ es', Elixir.AshStrangler.Estate.Report.«-writers_by_column/1-fun-1-/2» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (n + 1)) (tripT t) (.map es)
      = .ok (.map es') ∧ Inv (done ++ [t]) es' := by
  have e1 := hi (keyT t)
  by_cases hF : F (wf done (keyT t)) = []
  · have hn : mapLookup es (keyT t) = none := by rw [e1]; simp [wrap, hF]
    exact ⟨_, fun1_absent n t es hn, (inv_step done t es hi).2 hn⟩
  · have hs : mapLookup es (keyT t) = some (Term.list (F (wf done (keyT t)))) := by rw [e1]; simp [wrap, hF]
    exact ⟨_, fun1_present n t es _ hs, (inv_step done t es hi).1 _ hs⟩

theorem fold_list (d : Nat) (r : List T3) : ∀ (done : List T3) (es : List (Term × Term)), Inv done es →
    ∃ es', Elixir.Enum.«-reduce/3-lists^foldl/2-/3» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 2)) (Term.list (r.map tripT)) (.map es) fun1T
      = .ok (.map es') ∧ Inv (done ++ r) es' := by
  induction r with
  | nil => intro done es hi; exact ⟨es, by simp [Elixir.Enum.«-reduce/3-lists^foldl/2-/3», Erlang.erlang.«is_function/2», Lynx.Except.guard, fun1T], by simpa using hi⟩
  | cons t r ih =>
    intro done es hi
    obtain ⟨es1, h1, hi1⟩ := step_gen d t done es hi
    obtain ⟨es2, h2, hi2⟩ := ih (done ++ [t]) es1 hi1
    refine ⟨es2, ?_, by simpa using hi2⟩
    simp only [List.map_cons, Term.list_cons]
    have h1' : Elixir.AshStrangler.Estate.Report.«-writers_by_column/1-fun-1-/2» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 1)) (tuple #[t.1, t.2.1, t.2.2]) (.map es) = .ok (.map es1) := h1
    have h2' := h2
    simp only [fun1T] at h2'
    simp [Elixir.Enum.«-reduce/3-lists^foldl/2-/3», Lynx.Dispatcher.step, Lynx.Dispatcher.lookup, Lynx.Dispatcher.find, fun1T, tripT, h1', h2']


theorem is_list_gen (l : List Term) : Erlang.erlang.«is_list/1» (Term.list l) = .ok Lynx.Term.true := by
  induction l with
  | nil => simp [Erlang.erlang.«is_list/1»]
  | cons a l ih =>
    simp [Erlang.erlang.«is_list/1», Term.list_cons] at ih ⊢

theorem wbc_gen (d : Nat) (ts : List T3) :
    ∃ es, Elixir.AshStrangler.Estate.Report.«writers_by_column/1» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 2)) (Term.list (ts.map tripT)) = .ok (.map es) ∧ Inv ts es := by
  obtain ⟨es, h, hi⟩ := fold_list d ts [] [] (by intro k; simp [wf, F, wrap, Term.mapLookup])
  refine ⟨es, ?_, by simpa using hi⟩
  simp [Elixir.AshStrangler.Estate.Report.«writers_by_column/1», Elixir.Enum.«reduce/3», is_list_gen, Lynx.Except.guard]
  simpa [fun1T] using h

theorem mapget_gen (es : List (Term × Term)) (k : Term) :
    Elixir.Map.«get/3» (.map es) k Lynx.Term.nil = .ok (match mapLookup es k with | some v => v | none => Lynx.Term.nil) := by
  simp [Elixir.Map.«get/3», getMapKeys_single]
  cases mapLookup es k <;> simp

theorem get_gen (d : Nat) (ts : List T3) (k : Term) :
    (do let m ← Elixir.AshStrangler.Estate.Report.«writers_by_column/1» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 2)) (Term.list (ts.map tripT))
        Elixir.Map.«get/3» m k Lynx.Term.nil) = .ok (Term.list (F (wf ts k))) := by
  obtain ⟨es, h, hi⟩ := wbc_gen d ts
  rw [h]; simp only [Except.ok_bind]
  rw [mapget_gen, hi k]
  by_cases hF : F (wf ts k) = []
  · simp [wrap, hF]
  · simp [wrap, hF]


open Elixir.AshStrangler.Laws.EstateWritersTest

theorem eqx (a b : Term) : Erlang.erlang.«=:=/2» a b = .ok (if Ex a b then Term.true else Term.false) := by
  by_cases h : Ex a b <;> simp [Erlang.erlang.«=:=/2», h] <;> simpa [Ex] using h

theorem nex (a b : Term) : Erlang.erlang.«=/=/2» a b = .ok (if Ex a b then Term.false else Term.true) := by
  by_cases h : Ex a b <;> simp [Erlang.erlang.«=/=/2», h] <;> simpa [Ex] using h

theorem writers_for_gen (ts : List T3) (k : Term) :
    «writers_for/2» (Term.list (ts.map tripT)) k = .ok (Term.list (wf ts k)) := by
  induction ts with
  | nil => simp [«writers_for/2», wf]
  | cons t ts ih =>
    simp only [List.map_cons, Term.list_cons]
    by_cases h : Ex (keyT t) k
    · have h' : Ex (tuple #[t.1, t.2.1]) k := h
      simp [«writers_for/2», wf, tripT, keyT, h', eqx, ih, Term.list_cons, Lynx.Term.true]
    · have h' : ¬ Ex (tuple #[t.1, t.2.1]) k := h
      simp [«writers_for/2», wf, tripT, keyT, h', eqx, ih, Term.list_cons, Lynx.Term.false]

theorem seen_gen (seen : List Term) (x : Term) :
    «seen?/2» (Term.list seen) x = .ok (if ∃ y ∈ seen, Ex y x then Term.true else Term.false) := by
  induction seen with
  | nil => simp [«seen?/2»]
  | cons y ys ih =>
    by_cases h : Ex y x
    · simp [«seen?/2», eqx, h, Lynx.Term.true, Term.list_cons]
    · simp [«seen?/2», eqx, h, ih, Lynx.Term.false, Term.list_cons]

theorem first_seen_gen (ws : List Term) : ∀ seen : List Term,
    «first_seen/2» (Term.list ws) (Term.list seen) = .ok (Term.list (nubSeen seen ws)) := by
  induction ws with
  | nil => intro seen; simp [«first_seen/2», nubSeen]
  | cons x rest ih =>
    intro seen
    by_cases h : ∃ y ∈ seen, Ex y x
    · simp [«first_seen/2», seen_gen, h, nubSeen, Lynx.Term.true, Lynx.Term.false, Lynx.Except.guard, Lynx.Term.isMember, ← Term.list_cons, ih] 
    · simp [«first_seen/2», seen_gen, h, nubSeen, Lynx.Term.true, Lynx.Term.false, Lynx.Except.guard, Lynx.Term.isMember, ← Term.list_cons, ih]


theorem triples_of : ∀ (t : Term), «triples?/1» t = .ok Term.true →
    ∃ tl : List T3, t = Term.list (tl.map tripT)
  | .nil, _ => ⟨[], rfl⟩
  | .cons x rest, h => by
    cases x with
    | tuple arr =>
      rcases arr with ⟨_ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, cs⟩⟩⟩⟩⟩
      · simp [«triples?/1»] at h
      · simp [«triples?/1»] at h
      · simp [«triples?/1»] at h
      · simp only [«triples?/1»] at h
        obtain ⟨tl, rfl⟩ := triples_of rest h
        exact ⟨(a, b, c) :: tl, by simp [tripT, Term.list_cons]⟩
      · simp [«triples?/1»] at h
    | _ => simp [«triples?/1»] at h
  | .integer _, h | .float _, h | .atom _, h | .reference _, h | .function .., h | .pid _, h | .map _, h | .bitstring .., h
  | .tuple _, h => by simp [«triples?/1»] at h

theorem lookup_val (d : Nat) (ts : List T3) (k : Term) (es : List (Term × Term)) (hi : Inv ts es) :
    (match mapLookup es k with | some v => v | none => Lynx.Term.nil) = Term.list (F (wf ts k)) := by
  rw [hi k]
  by_cases hF : F (wf ts k) = []
  · simp [wrap, hF]
  · simp [wrap, hF]

theorem first_seen_nil (ws : List Term) :
    «first_seen/2» (Term.list ws) Lynx.Term.nil = .ok (Term.list (nubSeen [] ws)) := by
  simpa using first_seen_gen ws []

theorem law1 (ts k : Term)
    (requires : «writers_of_column:requires/2» ts k = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «writers_of_column:ensures/2» Erlang.program.fun_table depth ts k = .ok Term.true := by
  simp only [«writers_of_column:requires/2»] at requires
  obtain ⟨tl, rfl⟩ := triples_of ts requires
  refine ⟨2, fun depth hdepth => ?_⟩
  obtain ⟨d, rfl⟩ : ∃ d, depth = d + 2 := ⟨depth - 2, by omega⟩
  obtain ⟨es, h, hi⟩ := wbc_gen d tl
  simp only [«writers_of_column:ensures/2», Lynx.apply]
  rw [h]
  simp only [Except.ok_bind, mapget_gen, lookup_val d tl k es hi, writers_for_gen, first_seen_nil]
  simp [F_eq, eqx, ex_refl, Lynx.Term.true]


theorem contested_gen (l : List Term) :
    Elixir.AshStrangler.Estate.Report.«contested?/1» (Term.list l) = .ok (if 2 ≤ l.length then Term.true else Term.false) := by
  rcases l with _ | ⟨a, _ | ⟨b, c⟩⟩ <;> simp [Elixir.AshStrangler.Estate.Report.«contested?/1», Term.list_cons, Lynx.Term.true, Lynx.Term.false]

theorem differs_gen (ys : List Term) (x : Term) :
    «differs?/2» (Term.list ys) x = .ok (if ∃ y ∈ ys, ¬ Ex y x then Term.true else Term.false) := by
  induction ys with
  | nil => simp [«differs?/2»]
  | cons y ys ih =>
    by_cases h : Ex y x
    · simp [«differs?/2», nex, h, ih, Term.list_cons, Lynx.Term.true, Lynx.Term.false]
    · simp [«differs?/2», nex, h, ih, Term.list_cons, Lynx.Term.true, Lynx.Term.false]

noncomputable def Two : List Term → Prop
  | [] => False
  | x :: rest => ∃ y ∈ rest, ¬ Ex y x

theorem two_gen (ws : List Term) :
    «two_distinct/1» (Term.list ws) = .ok (if Two ws then Term.true else Term.false) := by
  cases ws with
  | nil => simp [«two_distinct/1», Two, Lynx.Term.false]
  | cons x rest =>
    by_cases h : ∃ y ∈ rest, ¬ Ex y x
    · simp [«two_distinct/1», Two, differs_gen, Term.list_cons, h]
    · simp [«two_distinct/1», Two, differs_gen, Term.list_cons, h]

theorem nub_nil_iff (rest : List Term) : ∀ seen : List Term,
    nubSeen seen rest = [] ↔ ∀ y ∈ rest, ∃ z ∈ seen, Ex z y := by
  induction rest with
  | nil => intro seen; simp [nubSeen]
  | cons y ys ih =>
    intro seen
    by_cases h : ∃ z ∈ seen, Ex z y
    · simp [nubSeen, h, ih]
    · simp [nubSeen, h]

theorem len_two_iff (ws : List Term) : 2 ≤ (F ws).length ↔ Two ws := by
  rw [F_eq]
  cases ws with
  | nil => simp [nubSeen, Two]
  | cons x rest =>
    have h := nub_nil_iff rest [x]
    have hne : ∀ N : List Term, 2 ≤ (x :: N).length ↔ N ≠ [] := by
      intro N; cases N <;> simp
    have hs : ∀ y, (∃ z ∈ [x], Ex z y) ↔ Ex x y := by intro y; simp
    simp only [nubSeen, Two]
    simp only [List.not_mem_nil, false_and, exists_false, ↓reduceIte]
    rw [hne, ne_eq, h]
    constructor
    · intro hn
      refine Classical.byContradiction fun hc => hn ?_
      intro y hy
      rw [hs]
      refine Classical.byContradiction fun hc2 => hc ⟨y, hy, fun hh => hc2 (ex_symm hh)⟩
    · rintro ⟨y, hy, hn⟩ hall
      exact hn (ex_symm ((hs y).mp (hall y hy)))


theorem law2 (ts k : Term)
    (requires : «contested_iff_two_writers:requires/2» ts k = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «contested_iff_two_writers:ensures/2» Erlang.program.fun_table depth ts k = .ok Term.true := by
  simp only [«contested_iff_two_writers:requires/2»] at requires
  obtain ⟨tl, rfl⟩ := triples_of ts requires
  refine ⟨2, fun depth hdepth => ?_⟩
  obtain ⟨d, rfl⟩ : ∃ d, depth = d + 2 := ⟨depth - 2, by omega⟩
  obtain ⟨es, h, hi⟩ := wbc_gen d tl
  simp only [«contested_iff_two_writers:ensures/2», Lynx.apply]
  rw [h]
  simp only [Except.ok_bind, mapget_gen, lookup_val d tl k es hi, writers_for_gen, contested_gen, two_gen]
  by_cases hT : Two (wf tl k)
  · have := (len_two_iff (wf tl k)).mpr hT
    simp [eqx, hT, this, ex_refl, Lynx.Term.true]
  · have : ¬ 2 ≤ (F (wf tl k)).length := fun hh => hT ((len_two_iff _).mp hh)
    simp [eqx, hT, this, ex_refl, Lynx.Term.true]


abbrev KV := String × Term

def pairT (p : KV) : Term := Term.tuple #[Term.atom p.1, p.2]

theorem andAlso_true (l r : Except Lynx.Exception Term)
    (h : Lynx.Except.andAlso l r = .ok Lynx.Term.true) : l = .ok Lynx.Term.true ∧ r = .ok Lynx.Term.true := by
  cases l with
  | error e => simp [Lynx.Except.andAlso, bind, Except.bind] at h
  | ok v =>
    simp only [Lynx.Except.andAlso, bind, Except.bind] at h
    split at h <;> simp_all [Lynx.Term.true]

theorem kw_of : ∀ (t : Term), «keyword?/1» t = .ok Term.true →
    ∃ kw : List KV, t = Term.list (kw.map pairT)
  | .nil, _ => ⟨[], rfl⟩
  | .cons x rest, h => by
    cases x with
    | tuple arr =>
      rcases arr with ⟨_ | ⟨a, _ | ⟨b, _ | ⟨c, cs⟩⟩⟩⟩
      · simp [«keyword?/1»] at h
      · simp [«keyword?/1»] at h
      · simp only [«keyword?/1»] at h
        obtain ⟨h1, h2⟩ := andAlso_true _ _ h
        obtain ⟨kw, rfl⟩ := kw_of rest h2
        cases a with
        | atom s => exact ⟨(s, b) :: kw, by simp [pairT, Term.list_cons]⟩
        | _ => simp [Erlang.erlang.«is_atom/1», Lynx.Term.true, Lynx.Term.false] at h1
      · simp [«keyword?/1»] at h
    | _ => simp [«keyword?/1»] at h
  | .integer _, h | .float _, h | .atom _, h | .reference _, h | .function .., h | .pid _, h | .map _, h | .bitstring .., h
  | .tuple _, h => by simp [«keyword?/1»] at h

theorem keys_of_gen (kw : List KV) :
    «keys_of/1» (Term.list (kw.map pairT)) = .ok (Term.list (kw.map fun p => Term.atom p.1)) := by
  induction kw with
  | nil => simp [«keys_of/1»]
  | cons p kw ih => simp [«keys_of/1», pairT, Term.list_cons, ih]

theorem keys_fun0 (p : KV) :
    Elixir.Keyword.«-keys/1-fun-0-/1» (pairT p) = .ok (Term.atom p.1) := by
  simp [Elixir.Keyword.«-keys/1-fun-0-/1», pairT]

theorem keys_map_gen (d : Nat) (kw : List KV) :
    Elixir.Keyword.«-keys/1-lists^map/1-/2» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 1)) (Term.list (kw.map pairT))
      (Term.function Bool.false "Elixir.Keyword" "-keys/1-fun-0-" 1 #[])
      = .ok (Term.list (kw.map fun p => Term.atom p.1)) := by
  induction kw with
  | nil => simp [Elixir.Keyword.«-keys/1-lists^map/1-/2», Erlang.erlang.«is_function/2», Lynx.Except.guard]
  | cons p kw ih =>
    simp only [List.map_cons, Term.list_cons] at ih ⊢
    simp [Elixir.Keyword.«-keys/1-lists^map/1-/2», Lynx.Dispatcher.pure, Lynx.Dispatcher.step, Lynx.Dispatcher.lookup, Lynx.Dispatcher.find, Elixir.Keyword.«-keys/1-fun-0-/1», pairT, Term.list_cons, ih]

theorem keys_gen (d : Nat) (kw : List KV) :
    Elixir.Keyword.«keys/1» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 1)) (Term.list (kw.map pairT))
      = .ok (Term.list (kw.map fun p => Term.atom p.1)) := by
  simp [Elixir.Keyword.«keys/1», is_list_gen, Lynx.Except.guard, Lynx.Except.tryWith, keys_map_gen]


theorem find_gen2 (d : Nat) (a b : Term)
    (ha : Elixir.AshStrangler.Union.Info.«-insert_through/1-fun-0-/1» a = .ok (Term.atom "false"))
    (hb : Elixir.AshStrangler.Union.Info.«-insert_through/1-fun-0-/1» b = .ok (Term.atom "true")) :
    Elixir.Enum.«find/2» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 1)) (Term.list [a, b])
      (Term.function Bool.false "Elixir.AshStrangler.Union.Info" "-insert_through/1-fun-0-" 1 #[]) = .ok b := by
  simp [Elixir.Enum.«find/2», Elixir.Enum.«find/3», is_list_gen, Lynx.Except.guard, Elixir.Enum.«find_list/3», Lynx.Dispatcher.pure, Lynx.Dispatcher.step, Lynx.Dispatcher.lookup, Lynx.Dispatcher.find, ha, hb, Lynx.Term.isMember, Term.list_cons]

theorem law3 (kw : Term)
    (requires : «insert_set_columns_are_the_set_keys:requires/1» kw = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «insert_set_columns_are_the_set_keys:ensures/1» Erlang.program.fun_table depth kw = .ok Term.true := by
  simp only [«insert_set_columns_are_the_set_keys:requires/1»] at requires
  obtain ⟨l, rfl⟩ := kw_of kw requires
  refine ⟨1, fun depth hdepth => ?_⟩
  obtain ⟨d, rfl⟩ : ∃ d, depth = d + 1 := ⟨depth - 1, by omega⟩
  simp only [«insert_set_columns_are_the_set_keys:ensures/1», Lynx.apply]
  simp [Elixir.AshStrangler.Union.Info.«insert_set_columns/1», Elixir.AshStrangler.Union.Info.«insert_through/1», Lynx.Term.getMapKeys, Term.mapLookup, keys_of_gen,
    find_gen2 d, Elixir.AshStrangler.Union.Info.«-insert_through/1-fun-0-/1», keys_gen d, Term.list_cons, eqx, ex_refl, Lynx.Term.true]


theorem find_gen1 (d : Nat) (a : Term)
    (ha : Elixir.AshStrangler.Union.Info.«-insert_through/1-fun-0-/1» a = .ok (Term.atom "false")) :
    Elixir.Enum.«find/2» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 1)) (Term.list [a])
      (Term.function Bool.false "Elixir.AshStrangler.Union.Info" "-insert_through/1-fun-0-" 1 #[]) = .ok (Term.atom "nil") := by
  simp [Elixir.Enum.«find/2», Elixir.Enum.«find/3», is_list_gen, Lynx.Except.guard, Elixir.Enum.«find_list/3», Lynx.Dispatcher.pure, Lynx.Dispatcher.step, Lynx.Dispatcher.lookup, Lynx.Dispatcher.find, ha, Lynx.Term.isMember, Term.list_cons]

theorem law4 (b : Term)
    (requires : «no_insert_through_sets_no_columns:requires/1» b = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «no_insert_through_sets_no_columns:ensures/1» Erlang.program.fun_table depth b = .ok Term.true := by
  refine ⟨1, fun depth hdepth => ?_⟩
  obtain ⟨d, rfl⟩ : ∃ d, depth = d + 1 := ⟨depth - 1, by omega⟩
  simp only [«no_insert_through_sets_no_columns:ensures/1», Lynx.apply]
  simp [Elixir.AshStrangler.Union.Info.«insert_set_columns/1», Elixir.AshStrangler.Union.Info.«insert_through/1», Lynx.Term.getMapKeys, Term.mapLookup,
    find_gen1 d, Elixir.AshStrangler.Union.Info.«-insert_through/1-fun-0-/1», Term.list_cons, eqx, ex_refl, Lynx.Term.true]

end Elixir.AshStrangler.EstateWriters

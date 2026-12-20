-- SPDX-FileCopyrightText: 2026 Luke Galea
--
-- SPDX-License-Identifier: MIT

module
public import Lynx
public import Elixir.AshStrangler.Obligations
public import Elixir.AshStrangler.Laws.DecodeObligationsGeneralTest
public import Erlang.program
import Lynx.Runner.Elab
@[expose] public section

set_option maxHeartbeats 8000000
set_option maxRecDepth 200000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace Elixir.AshStrangler.ObligationsGen
open Lynx Lynx.Term
open Classical
open Elixir.AshStrangler.Laws.DecodeObligationsGeneralTest

theorem canon_mem {xs : List Term} (h : Canonical (Term.list xs)) : ∀ y ∈ xs, Canonical y := by
  induction xs with
  | nil => intro y hy; simp at hy
  | cons x xs ih =>
    intro y hy
    change Canonical (Term.cons x (Term.list xs)) at h
    cases h with
    | cons _ _ cx cxs =>
      rcases List.mem_cons.mp hy with rfl | hy
      · exact cx
      · exact ih cxs y hy

theorem ceq {a b : Term} (ha : Canonical a) (hb : Canonical b) :
    Erlang.erlang.«=:=/2» a b = .ok (if a = b then Term.true else Term.false) := by
  simp only [Erlang.erlang.«=:=/2»]
  by_cases h : a = b
  · subst h; simp [compareExact_self, Term.true, Lynx.Term.equalExact_eq_decide]
  · have : ¬ compareExact (fuel a b) a b = .eq := fun e => h (eq_of_canonical ha hb e)
    simp [h, this, Lynx.Term.equalExact_eq_decide]

def boolT (b : Bool) : Term := if b then Term.true else Term.false

theorem cov_fun (d : Nat) (vals : List Term) (x : Term) (cv : Canonical (Term.list vals)) (cx : Canonical x) :
    Elixir.AshStrangler.Obligations.«-covered/2-fun-0-/2» (Lynx.Dispatcher.ofTable Erlang.program.fun_table d) (Term.list vals) x =
    .ok (boolT (decide (x ∈ vals))) := by
  simp [Elixir.AshStrangler.Obligations.«-covered/2-fun-0-/2», Elixir.Enum.«__in__/2»]
  have key : (∃ y, y ∈ vals ∧ compareExact (fuel y x) y x = Ordering.eq) ↔ x ∈ vals := by
    constructor
    · rintro ⟨y, hy, e⟩
      have := eq_of_canonical (canon_mem cv y hy) cx e
      exact this ▸ hy
    · intro hx
      exact ⟨x, hx, compareExact_self x⟩
  by_cases h : x ∈ vals <;> simp [key, h, boolT, Term.true, Term.false]

abbrev T := Lynx.Term.list

noncomputable def uncL (dom vals : List Term) : List Term := dom.filter (fun x => decide (x ∉ vals))

abbrev covClos (vals : List Term) : Term :=
  Term.function Bool.false "Elixir.AshStrangler.Obligations" "-covered/2-fun-0-" 1 #[T vals]

theorem reject_list_gen (d : Nat) (dom vals : List Term) (cv : Canonical (T vals)) (cd : Canonical (T dom)) :
    Elixir.Enum.«reject_list/2» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 1)) (T dom) (covClos vals) =
    .ok (T (uncL dom vals)) := by
  induction dom with
  | nil => simp [Elixir.Enum.«reject_list/2», uncL]
  | cons x xs ih =>
    have cx := canon_mem cd x (by simp)
    have cxs : Canonical (T xs) := by
      change Canonical (Term.cons x (T xs)) at cd
      cases cd with | cons _ _ _ h => exact h
    simp only [T, Term.list_cons]
    simp [Elixir.Enum.«reject_list/2», cov_fun _ vals x cv cx]
    by_cases hx : x ∈ vals <;> simp [hx, boolT, Term.true, Term.false, uncL, ih cxs]

def encD : Option (List Term) → Term
  | none => Term.atom "nil"
  | some l => T l

noncomputable def covR (dom : Option (List Term)) (vals : List Term) : Term :=
  match dom with
  | none => Term.atom "unbounded"
  | some dom => if uncL dom vals = [] then Term.atom "ok" else Term.tuple #[Term.atom "missing", T (uncL dom vals)]

theorem covered_gen (d : Nat) (dom : Option (List Term)) (vals : List Term) (cv : Canonical (T vals))
    (cd : ∀ l, dom = some l → Canonical (T l)) :
    Elixir.AshStrangler.Obligations.«covered/2» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 1)) (encD dom) (T vals) =
    .ok (covR dom vals) := by
  rcases dom with _ | l
  · simp [encD, covR, Elixir.AshStrangler.Obligations.«covered/2»]
  · have cl := cd l rfl
    have key := reject_list_gen d l vals cv cl
    rcases l with _ | ⟨x, xs⟩
    · simp [encD, covR, Elixir.AshStrangler.Obligations.«covered/2», Elixir.Enum.«reject/2», Elixir.Enum.«reject_list/2», uncL]
    · simp only [T, Term.list_cons] at key
      simp [encD, covR, Elixir.AshStrangler.Obligations.«covered/2», Elixir.Enum.«reject/2», key, T]
      rcases hu : uncL (x :: xs) vals with _ | ⟨u, us⟩ <;> simp [hu]

def encP (ps : List (Term × Term)) : Term := T (ps.map fun p => Term.tuple #[p.1, p.2])
def encG (gs : List (Term × List Term)) : Term := T (gs.map fun g => Term.tuple #[g.1, T g.2])

noncomputable def addL : List (Term × List Term) → Term → Term → List (Term × List Term)
  | [], m, l => [(m, [l])]
  | g :: gs, m, l => if m = g.1 then (g.1, g.2 ++ [l]) :: gs else g :: addL gs m l

noncomputable def grpL : List (Term × Term) → List (Term × List Term) → List (Term × List Term)
  | [], acc => acc
  | p :: rest, acc => grpL rest (addL acc p.2 p.1)

theorem app_list (xs ys : List Term) : xs.foldr Term.cons (T ys) = T (xs ++ ys) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [T, ih]

theorem canon_tl {x : Term} {xs : List Term} (h : Canonical (T (x :: xs))) : Canonical (T xs) := by
  change Canonical (Term.cons x (T xs)) at h
  cases h with | cons _ _ _ h => exact h

theorem canon_pair {a b : Term} (h : Canonical (Term.tuple #[a, b])) : Canonical a ∧ Canonical b := by
  cases h with
  | tuple _ h => exact ⟨h a (by simp), h b (by simp)⟩

theorem addL_keys (gs : List (Term × List Term)) (m l : Term) (cm : Canonical m)
    (cg : ∀ g ∈ gs, Canonical g.1) : ∀ g ∈ addL gs m l, Canonical g.1 := by
  induction gs with
  | nil => intro g hg; simp [addL] at hg; subst hg; exact cm
  | cons g gs ih =>
    intro h hh
    by_cases e : m = g.1
    · simp [addL, e] at hh
      rcases hh with rfl | hh
      · exact cg g (by simp)
      · exact cg h (by simp [hh])
    · simp [addL, e] at hh
      rcases hh with rfl | hh
      · exact cg _ (by simp)
      · exact ih (fun x hx => cg x (by simp [hx])) h hh

theorem add_legacy_gen (gs : List (Term × List Term)) (m l : Term) (cm : Canonical m)
    (cg : ∀ g ∈ gs, Canonical g.1) :
    Elixir.AshStrangler.Obligations.«add_legacy/3» (encG gs) m l = .ok (encG (addL gs m l)) := by
  induction gs with
  | nil => simp [Elixir.AshStrangler.Obligations.«add_legacy/3», encG, addL, T]
  | cons g gs ih =>
    have cg1 : Canonical g.1 := cg g (by simp)
    have ih' := ih (fun x hx => cg x (by simp [hx]))
    by_cases e : m = g.1
    · subst e
      simp [Elixir.AshStrangler.Obligations.«add_legacy/3», encG, addL, ceq cm cm, T, Erlang.erlang.«++/2_list», app_list]
      exact app_list _ _
    · simp [Elixir.AshStrangler.Obligations.«add_legacy/3», encG, addL, e, ceq cm cg1, T]
      simp only [encG, T] at ih'
      rw [ih']
      simp

theorem grp_gen (ps : List (Term × Term)) (acc : List (Term × List Term))
    (cp : ∀ p ∈ ps, Canonical p.2) (cg : ∀ g ∈ acc, Canonical g.1) :
    Elixir.AshStrangler.Obligations.«group_by_modern/2» (encP ps) (encG acc) = .ok (encG (grpL ps acc)) := by
  induction ps generalizing acc with
  | nil => simp [Elixir.AshStrangler.Obligations.«group_by_modern/2», encP, grpL, T]
  | cons p ps ih =>
    have h1 := add_legacy_gen acc p.2 p.1 (cp p (by simp)) cg
    simp only [encP, T, List.map_cons, Term.list_cons] at h1 ⊢
    simp [Elixir.AshStrangler.Obligations.«group_by_modern/2», grpL]
    have h1 := add_legacy_gen acc p.2 p.1 (cp p (by simp)) cg
    have := ih (addL acc p.2 p.1) (fun q hq => cp q (by simp [hq])) (addL_keys acc p.2 p.1 (cp p (by simp)) cg)
    simp only [encP, T] at this
    rw [h1]
    simpa using this

theorem clos_gen (m : Term) (ls : List Term) :
    Elixir.AshStrangler.Obligations.«-collisions/1-fun-0-/1» (Term.tuple #[m, T ls]) = .ok (boolT (decide (1 < ls.length))) := by
  simp [Elixir.AshStrangler.Obligations.«-collisions/1-fun-0-/1», Erlang.erlang.«>/2»]
  have : (Ord.compare (ls.length : Int) 1 = Ordering.gt) ↔ 1 < ls.length := by
    rw [Int.compare_eq_gt]; omega
  by_cases h : 1 < ls.length <;> simp [h, this, boolT, Term.true, Term.false]

noncomputable def multi (gs : List (Term × List Term)) : List (Term × List Term) :=
  gs.filter (fun g => decide (1 < g.2.length))

abbrev colClos : Term := Term.function Bool.false "Elixir.AshStrangler.Obligations" "-collisions/1-fun-0-" 1 #[]

theorem filter_list_gen (d : Nat) (gs : List (Term × List Term)) :
    Elixir.Enum.«filter_list/2» (Lynx.Dispatcher.ofTable Erlang.program.fun_table d) (encG gs) colClos =
    .ok (encG (multi gs)) := by
  induction gs with
  | nil => simp [Elixir.Enum.«filter_list/2», encG, multi, T]
  | cons g gs ih =>
    simp only [encG, T, List.map_cons, Term.list_cons] at ih ⊢
    simp [Elixir.Enum.«filter_list/2», clos_gen]
    by_cases h : 1 < g.2.length <;> simp [h, boolT, Term.true, Term.false, ih, multi, List.filter_cons]

theorem is_list_encG (gs : List (Term × List Term)) : Erlang.erlang.«is_list/1» (encG gs) = .ok Term.true := by
  simp [encG]

noncomputable def collR (ps : List (Term × Term)) : Term :=
  if multi (grpL ps []) = [] then Term.atom "ok" else Term.tuple #[Term.atom "collisions", encG (multi (grpL ps []))]

theorem collisions_gen (d : Nat) (ps : List (Term × Term)) (cp : ∀ p ∈ ps, Canonical p.2) :
    Elixir.AshStrangler.Obligations.«collisions/1» (Lynx.Dispatcher.ofTable Erlang.program.fun_table d) (encP ps) =
    .ok (collR ps) := by
  have h := grp_gen ps [] cp (by simp)
  simp only [Elixir.AshStrangler.Obligations.«collisions/1»]
  rw [show (Lynx.Term.nil : Term) = encG [] from rfl, h]
  simp [Elixir.Enum.«filter/2», filter_list_gen, is_list_encG]
  rcases hm : multi (grpL ps []) with _ | ⟨u, us⟩ <;> simp [collR, hm, encG, T]

theorem has_gen (vs : List Term) (v : Term) (cv : Canonical (T vs)) (cx : Canonical v) :
    «has?/2» (T vs) v = .ok (boolT (decide (v ∈ vs))) := by
  induction vs with
  | nil => simp [«has?/2», boolT, Term.false]
  | cons x xs ih =>
    have c1 := canon_mem cv x (by simp)
    have ih' := ih (canon_tl cv)
    simp only [T, Term.list_cons] at ih' ⊢
    simp [«has?/2», ceq c1 cx, ih']
    by_cases h : x = v
    · subst h; simp [boolT, Term.true]
    · have h' : ¬ v = x := fun e => h e.symm
      simp [h, h', boolT]

theorem canon_encP {ps : List (Term × Term)} (h : Canonical (encP ps)) : ∀ p ∈ ps, Canonical p.1 ∧ Canonical p.2 := by
  intro p hp
  have := canon_mem h _ (List.mem_map_of_mem (f := fun p : Term × Term => Term.tuple #[p.1, p.2]) hp)
  exact canon_pair this

def keysL (ps : List (Term × Term)) : List Term := ps.map (·.1)
def modsL (ps : List (Term × Term)) : List Term := ps.map (·.2)

theorem keys_gen (ps : List (Term × Term)) : «keys/1» (encP ps) = .ok (T (keysL ps)) := by
  induction ps with
  | nil => simp [«keys/1», encP, keysL, T]
  | cons p ps ih =>
    simp only [encP, keysL, T, List.map_cons, Term.list_cons] at ih ⊢
    simp [«keys/1», ih]

theorem mods_gen (ps : List (Term × Term)) : «mods/1» (encP ps) = .ok (T (modsL ps)) := by
  induction ps with
  | nil => simp [«mods/1», encP, modsL, T]
  | cons p ps ih =>
    simp only [encP, modsL, T, List.map_cons, Term.list_cons] at ih ⊢
    simp [«mods/1», ih]

theorem uncovered_gen (dom vals : List Term) (cv : Canonical (T vals)) (cd : Canonical (T dom)) :
    «uncovered/2» (T dom) (T vals) = .ok (T (uncL dom vals)) := by
  induction dom with
  | nil => simp [«uncovered/2», uncL]
  | cons x xs ih =>
    have cx := canon_mem cd x (by simp)
    have ih' := ih (canon_tl cd)
    simp only [T, Term.list_cons] at ih'
    simp only [T, Term.list_cons]
    simp [«uncovered/2», has_gen vals x cv cx]
    by_cases hx : x ∈ vals <;> simp [hx, boolT, Term.true, Term.false, uncL, ih']

theorem distinct_gen (ms : List Term) (cm : Canonical (T ms)) :
    «distinct?/1» (T ms) = .ok (boolT (decide ms.Nodup)) := by
  induction ms with
  | nil => simp [«distinct?/1», boolT, Term.true]
  | cons x xs ih =>
    have cx := canon_mem cm x (by simp)
    have ih' := ih (canon_tl cm)
    have cxs := canon_tl cm
    simp only [T, Term.list_cons] at ih' cxs ⊢
    simp [«distinct?/1», has_gen xs x cxs cx]
    by_cases hx : x ∈ xs <;> simp [hx, boolT, Term.true, Term.false, ih', List.nodup_cons]

noncomputable def firstsL : List Term → List Term → List Term
  | [], _ => []
  | m :: r, seen => if m ∈ seen then firstsL r seen else m :: firstsL r (m :: seen)

theorem firsts_gen (ms seen : List Term) (cm : Canonical (T ms)) (cs : Canonical (T seen)) :
    «firsts/2» (T ms) (T seen) = .ok (T (firstsL ms seen)) := by
  induction ms generalizing seen with
  | nil => simp [«firsts/2», firstsL]
  | cons x xs ih =>
    have cx := canon_mem cm x (by simp)
    have cxs := canon_tl cm
    by_cases hx : x ∈ seen
    · have := ih seen cxs cs
      simp only [T, Term.list_cons] at this ⊢
      simp [«firsts/2», has_gen seen x cs cx, hx, firstsL, this, boolT, Term.true]
    · have c2 : Canonical (T (x :: seen)) := by
        change Canonical (Term.cons x (T seen))
        exact Canonical.cons _ _ cx cs
      have := ih (x :: seen) cxs c2
      simp only [T, Term.list_cons] at this ⊢
      simp [«firsts/2», has_gen seen x cs cx, hx, firstsL, this, boolT, Term.false]

noncomputable def legsL : List (Term × Term) → Term → List Term
  | [], _ => []
  | p :: r, m => if p.2 = m then p.1 :: legsL r m else legsL r m

theorem legacies_gen (ps : List (Term × Term)) (m : Term) (cp : Canonical (encP ps)) (cm : Canonical m) :
    «legacies/2» (encP ps) m = .ok (T (legsL ps m)) := by
  induction ps with
  | nil => simp [«legacies/2», encP, legsL, T]
  | cons p ps ih =>
    have c1 := canon_encP cp p (by simp)
    have cps : Canonical (encP ps) := by
      change Canonical (Term.cons _ (T _)) at cp
      cases cp with | cons _ _ _ h => exact h
    have ih' := ih cps
    simp only [encP, T, List.map_cons, Term.list_cons] at ih' ⊢
    simp [«legacies/2», ceq c1.2 cm]
    by_cases h : p.2 = m <;> simp [h, legsL, ih']

noncomputable def groupsForL : List Term → List (Term × Term) → List (Term × List Term)
  | [], _ => []
  | m :: ms, ps => match legsL ps m with | [_] => groupsForL ms ps | g => (m, g) :: groupsForL ms ps

theorem groups_for_gen (ms : List Term) (ps : List (Term × Term)) (cm : Canonical (T ms)) (cp : Canonical (encP ps)) :
    «groups_for/2» (T ms) (encP ps) = .ok (encG (groupsForL ms ps)) := by
  induction ms with
  | nil => simp [«groups_for/2», groupsForL, encG, T]
  | cons x xs ih =>
    have cx := canon_mem cm x (by simp)
    have ih' := ih (canon_tl cm)
    simp only [T, Term.list_cons] at ih'
    simp only [T, Term.list_cons]
    simp [«groups_for/2», legacies_gen ps x cp cx]
    rcases hl : legsL ps x with _ | ⟨u, _ | ⟨v, us⟩⟩
    · simp [groupsForL, hl, encG, T, ih']
    · simp [groupsForL, hl, ih']
    · simp [groupsForL, hl, encG, T, ih']

theorem firstsL_spec (ms seen : List Term) :
    (firstsL ms seen).Nodup ∧ ∀ x, x ∈ firstsL ms seen ↔ (x ∈ ms ∧ x ∉ seen) := by
  induction ms generalizing seen with
  | nil => simp [firstsL]
  | cons m r ih =>
    by_cases hm : m ∈ seen
    · obtain ⟨n, h⟩ := ih seen
      refine ⟨by simpa [firstsL, hm] using n, fun x => ?_⟩
      simp only [firstsL, hm, ite_true, h]
      constructor
      · rintro ⟨a, b⟩; exact ⟨List.mem_cons_of_mem _ a, b⟩
      · rintro ⟨a, b⟩
        rcases List.mem_cons.mp a with rfl | a
        · exact absurd hm b
        · exact ⟨a, b⟩
    · obtain ⟨n, h⟩ := ih (m :: seen)
      simp only [firstsL, hm, ite_false]
      refine ⟨List.nodup_cons.mpr ⟨?_, n⟩, fun x => ?_⟩
      · intro hmem
        have := (h m).mp hmem
        simp at this
      · rw [List.mem_cons, h]
        by_cases hx : x = m
        · subst hx; simp [hm]
        · simp [hx]

theorem firstsL_snoc (ms seen : List Term) (m : Term) :
    firstsL (ms ++ [m]) seen = firstsL ms seen ++ (if m ∈ ms ∨ m ∈ seen then [] else [m]) := by
  induction ms generalizing seen with
  | nil => by_cases h : m ∈ seen <;> simp [firstsL, h]
  | cons x xs ih =>
    by_cases hx : x ∈ seen
    · simp only [List.cons_append, firstsL, hx, ite_true, ih]
      by_cases h : m = x
      · subst h; simp [hx]
      · simp [h]
    · simp only [List.cons_append, firstsL, hx, ite_false, ih, List.cons_append]
      by_cases h : m = x
      · subst h; simp
      · simp [h]

theorem legsL_append (P Q : List (Term × Term)) (x : Term) : legsL (P ++ Q) x = legsL P x ++ legsL Q x := by
  induction P with
  | nil => simp [legsL]
  | cons p P ih => by_cases h : p.2 = x <;> simp [legsL, h, ih]

theorem legsL_not_mem (P : List (Term × Term)) (m : Term) (h : m ∉ modsL P) : legsL P m = [] := by
  induction P with
  | nil => simp [legsL]
  | cons p P ih =>
    simp only [modsL, List.map_cons, List.mem_cons, not_or] at h
    have h1 : ¬ p.2 = m := fun e => h.1 e.symm
    simp [legsL, h1]
    exact ih (by simpa [modsL] using h.2)

noncomputable def seenG (P : List (Term × Term)) : List (Term × List Term) :=
  (firstsL (modsL P) []).map (fun m => (m, legsL P m))

theorem addL_map_not_mem (F : List Term) (f : Term → List Term) (m l : Term) (h : m ∉ F) :
    addL (F.map (fun x => (x, f x))) m l = F.map (fun x => (x, f x)) ++ [(m, [l])] := by
  induction F with
  | nil => simp [addL]
  | cons x F ih =>
    simp only [List.mem_cons, not_or] at h
    simp [addL, h.1, ih h.2]

theorem addL_map_mem (F : List Term) (f : Term → List Term) (m l : Term) (hn : F.Nodup) (h : m ∈ F) :
    addL (F.map (fun x => (x, f x))) m l = F.map (fun x => (x, if x = m then f x ++ [l] else f x)) := by
  induction F with
  | nil => simp at h
  | cons x F ih =>
    have hn' := List.nodup_cons.mp hn
    by_cases e : m = x
    · subst e
      simp only [List.map_cons, addL, ite_true]
      congr 1
      rw [List.map_congr_left]
      intro y hy
      have : ¬ y = m := fun e => hn'.1 (e ▸ hy)
      simp [this]
    · have e' : ¬ x = m := fun h => e h.symm
      have hm : m ∈ F := by simpa [e] using h
      simp [addL, e, e', ih hn'.2 hm]

theorem addL_seen (P : List (Term × Term)) (m l : Term) :
    addL (seenG P) m l = seenG (P ++ [(l, m)]) := by
  obtain ⟨nd, mem⟩ := firstsL_spec (modsL P) []
  have hmods : modsL (P ++ [(l, m)]) = modsL P ++ [m] := by simp [modsL]
  unfold seenG
  rw [hmods, firstsL_snoc]
  by_cases hm : m ∈ modsL P
  · have hF : m ∈ firstsL (modsL P) [] := (mem m).mpr ⟨hm, by simp⟩
    rw [addL_map_mem _ _ m l nd hF]
    simp only [hm, true_or, ite_true, List.append_nil, List.map_map]
    apply List.map_congr_left
    intro x hx
    simp only [Function.comp, legsL_append, legsL]
    by_cases hxm : x = m
    · subst hxm; simp
    · have : ¬ m = x := fun e => hxm e.symm
      simp [hxm, this]
  · have hF : m ∉ firstsL (modsL P) [] := fun h => hm ((mem m).mp h).1
    rw [addL_map_not_mem _ _ m l hF]
    simp only [hm, false_or, List.not_mem_nil, ite_false, List.map_append, List.map_cons, List.map_nil]
    congr 1
    · apply List.map_congr_left
      intro x hx
      have hxm : ¬ m = x := fun e => hF (e ▸ hx)
      simp [legsL_append, legsL, hxm]
    · simp [legsL_append, legsL, legsL_not_mem P m hm]

theorem grpL_seen (xs P : List (Term × Term)) : grpL xs (seenG P) = seenG (P ++ xs) := by
  induction xs generalizing P with
  | nil => simp [grpL]
  | cons p xs ih => simp [grpL, addL_seen, ih]

abbrev clos0 : Term := Term.function Bool.false "Elixir.AshStrangler.Obligations" "-decode_verdict/3-fun-0-" 1 #[]
abbrev clos1 : Term := Term.function Bool.false "Elixir.AshStrangler.Obligations" "-decode_verdict/3-fun-1-" 1 #[]

theorem map_list_gen0 (d : Nat) (ps : List (Term × Term)) :
    Elixir.Enum.«-map/2-lists^map/1-/2» (Lynx.Dispatcher.ofTable Erlang.program.fun_table d) (encP ps) clos0 = .ok (T (keysL ps)) := by
  induction ps with
  | nil => simp [Elixir.Enum.«-map/2-lists^map/1-/2», encP, keysL, T, Erlang.erlang.«is_function/2»]
  | cons p ps ih =>
    simp only [encP, keysL, T, List.map_cons, Term.list_cons] at ih ⊢
    simp [Elixir.Enum.«-map/2-lists^map/1-/2», ih, Elixir.AshStrangler.Obligations.«-decode_verdict/3-fun-0-/1», Erlang.erlang.«element/2»]

theorem canon_T_of {xs : List Term} (h : ∀ x ∈ xs, Canonical x) : Canonical (T xs) := by
  induction xs with
  | nil => exact Canonical.nil
  | cons x xs ih => exact Canonical.cons _ _ (h x (by simp)) (ih (fun y hy => h y (by simp [hy])))

theorem map_list_gen1 (d : Nat) (ps : List (Term × Term)) :
    Elixir.Enum.«-map/2-lists^map/1-/2» (Lynx.Dispatcher.ofTable Erlang.program.fun_table d) (encP ps) clos1 = .ok (T (modsL ps)) := by
  induction ps with
  | nil => simp [Elixir.Enum.«-map/2-lists^map/1-/2», encP, modsL, T, Erlang.erlang.«is_function/2»]
  | cons p ps ih =>
    simp only [encP, modsL, T, List.map_cons, Term.list_cons] at ih ⊢
    simp [Elixir.Enum.«-map/2-lists^map/1-/2», ih, Elixir.AshStrangler.Obligations.«-decode_verdict/3-fun-1-/1», Erlang.erlang.«element/2»]

theorem is_list_encP (ps : List (Term × Term)) : Erlang.erlang.«is_list/1» (encP ps) = .ok Term.true := by
  simp [encP]

theorem map0_gen (d : Nat) (ps : List (Term × Term)) :
    Elixir.Enum.«map/2» (Lynx.Dispatcher.ofTable Erlang.program.fun_table d) (encP ps) clos0 = .ok (T (keysL ps)) := by
  simp [Elixir.Enum.«map/2», is_list_encP, map_list_gen0]

theorem map1_gen (d : Nat) (ps : List (Term × Term)) :
    Elixir.Enum.«map/2» (Lynx.Dispatcher.ofTable Erlang.program.fun_table d) (encP ps) clos1 = .ok (T (modsL ps)) := by
  simp [Elixir.Enum.«map/2», is_list_encP, map_list_gen1]

noncomputable def verdictT (ps : List (Term × Term)) (dl dm : Option (List Term)) : Term :=
  Term.map [(Term.atom "get_total", covR dl (keysL ps)), (Term.atom "put_total", covR dm (modsL ps)), (Term.atom "put_get", collR ps)]

theorem verdict_gen (d : Nat) (ps : List (Term × Term)) (dl dm : Option (List Term))
    (cp : Canonical (encP ps)) (cl : ∀ l, dl = some l → Canonical (T l)) (cm : ∀ l, dm = some l → Canonical (T l)) :
    Elixir.AshStrangler.Obligations.«decode_verdict/3» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 14)) (encP ps) (encD dl) (encD dm) =
    .ok (verdictT ps dl dm) := by
  have ck : Canonical (T (keysL ps)) := canon_T_of (by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    exact (canon_encP cp p hp).1)
  have cmo : Canonical (T (modsL ps)) := canon_T_of (by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    exact (canon_encP cp p hp).2)
  have cq : ∀ p ∈ ps, Canonical p.2 := fun p hp => (canon_encP cp p hp).2
  simp [Elixir.AshStrangler.Obligations.«decode_verdict/3», map0_gen, map1_gen]
  rw [show d + 14 = (d + 13) + 1 from rfl, covered_gen (d + 13) dl (keysL ps) ck cl, covered_gen (d + 13) dm (modsL ps) cmo cm, collisions_gen _ ps cq]
  rfl

theorem legsL_ne_nil (P : List (Term × Term)) (m : Term) (h : m ∈ modsL P) : legsL P m ≠ [] := by
  induction P with
  | nil => simp [modsL] at h
  | cons p P ih =>
    by_cases e : p.2 = m
    · simp [legsL, e]
    · have h' : m ∈ modsL P := by
        simp only [modsL, List.map_cons, List.mem_cons] at h ⊢
        rcases h with h | h
        · exact absurd h.symm e
        · exact h
      simpa [legsL, e] using ih h'

theorem nodup_iff_legs (P : List (Term × Term)) : (modsL P).Nodup ↔ ∀ m, (legsL P m).length ≤ 1 := by
  induction P with
  | nil => simp [modsL, legsL]
  | cons p P ih =>
    have hm : modsL (p :: P) = p.2 :: modsL P := rfl
    rw [hm, List.nodup_cons, ih]
    constructor
    · rintro ⟨hn, hall⟩ m
      by_cases e : p.2 = m
      · subst e; simp [legsL, legsL_not_mem P p.2 hn]
      · simpa [legsL, e] using hall m
    · intro h
      refine ⟨fun hmem => ?_, fun m => ?_⟩
      · have h1 := h p.2
        have hne := legsL_ne_nil P p.2 hmem
        have h3 : 0 < (legsL P p.2).length := List.length_pos_iff.mpr hne
        have h2 : (legsL (p :: P) p.2).length = (legsL P p.2).length + 1 := by simp [legsL]
        omega
      · have h1 := h m
        have h2 : (legsL P m).length ≤ (legsL (p :: P) m).length := by
          by_cases e : p.2 = m <;> simp [legsL, e]
        omega

theorem multi_map (ms : List Term) (ps : List (Term × Term)) (h : ∀ m ∈ ms, legsL ps m ≠ []) :
    multi (ms.map (fun m => (m, legsL ps m))) = groupsForL ms ps := by
  induction ms with
  | nil => simp [multi, groupsForL]
  | cons m ms ih =>
    have ih' := ih (fun x hx => h x (by simp [hx]))
    have hm := h m (by simp)
    unfold multi at ih' ⊢
    rcases hl : legsL ps m with _ | ⟨u, _ | ⟨v, us⟩⟩
    · exact absurd hl hm
    · simp [groupsForL, hl, ih']
    · simp [groupsForL, hl, ih', List.filter_cons]

theorem multi_eq (ps : List (Term × Term)) : multi (grpL ps []) = groupsForL (firstsL (modsL ps) []) ps := by
  have e : ([] : List (Term × List Term)) = seenG [] := by simp [seenG, modsL, firstsL]
  rw [e, grpL_seen, List.nil_append]
  unfold seenG
  apply multi_map
  intro m hm
  exact legsL_ne_nil ps m (((firstsL_spec (modsL ps) []).2 m).mp hm).1

theorem groups_nil_iff (ps : List (Term × Term)) : groupsForL (firstsL (modsL ps) []) ps = [] ↔ (modsL ps).Nodup := by
  rw [nodup_iff_legs]
  have key : ∀ ms : List Term, (∀ m ∈ ms, legsL ps m ≠ []) → (groupsForL ms ps = [] ↔ ∀ m ∈ ms, (legsL ps m).length ≤ 1) := by
    intro ms
    induction ms with
    | nil => intro _; simp [groupsForL]
    | cons m ms ih =>
      intro h
      have ih' := ih (fun x hx => h x (by simp [hx]))
      have hm := h m (by simp)
      rcases hl : legsL ps m with _ | ⟨u, _ | ⟨v, us⟩⟩
      · exact absurd hl hm
      · simp [groupsForL, hl, ih']
      · simp [groupsForL, hl]
  have hF : ∀ m ∈ firstsL (modsL ps) [], legsL ps m ≠ [] := fun m hm =>
    legsL_ne_nil ps m (((firstsL_spec (modsL ps) []).2 m).mp hm).1
  rw [key _ hF]
  constructor
  · intro h m
    by_cases hmem : m ∈ modsL ps
    · exact h m (((firstsL_spec (modsL ps) []).2 m).mpr ⟨hmem, by simp⟩)
    · simp [legsL_not_mem ps m hmem]
  · intro h m _
    exact h m

theorem collR_eq (ps : List (Term × Term)) :
    collR ps = if (modsL ps).Nodup then Term.atom "ok" else Term.tuple #[Term.atom "collisions", encG (groupsForL (firstsL (modsL ps) []) ps)] := by
  unfold collR
  rw [multi_eq]
  by_cases h : (modsL ps).Nodup
  · have := (groups_nil_iff ps).mpr h
    simp [h, this]
  · have : ¬ groupsForL (firstsL (modsL ps) []) ps = [] := fun e => h ((groups_nil_iff ps).mp e)
    simp [h, this]

theorem eq_tuple_atom (a : Array Term) (s : String) :
    Lynx.Term.equal ((Term.tuple a).fuel (Term.atom s)) (Term.tuple a) (Term.atom s) = Bool.false := by
  simp [Lynx.Term.equal_eq_decide]

noncomputable def lgap (dl : Option (List Term)) (ps : List (Term × Term)) : Bool :=
  match dl with | none => false | some l => decide (uncL l (keysL ps) ≠ [])
noncomputable def mgap (dm : Option (List Term)) (ps : List (Term × Term)) : Bool :=
  match dm with | none => true | some l => decide (uncL l (modsL ps) ≠ [])

noncomputable def errL (dl dm : Option (List Term)) (ps : List (Term × Term)) : Bool :=
  if lgap dl ps then true else if mgap dm ps then true else !decide (modsL ps).Nodup

theorem derr_gen (ps : List (Term × Term)) (dl dm : Option (List Term)) :
    Elixir.AshStrangler.Obligations.«decode_errors?/1» (verdictT ps dl dm) = .ok (boolT (errL dl dm ps)) := by
  rcases dl with _ | l <;> rcases dm with _ | m <;>
  by_cases hn : (modsL ps).Nodup <;>
  (try by_cases h1 : uncL l (keysL ps) = []) <;> (try by_cases h2 : uncL m (modsL ps) = []) <;>
  simp [verdictT, covR, collR_eq, errL, lgap, mgap, Elixir.AshStrangler.Obligations.«decode_errors?/1», Lynx.Term.getMapKeys, Erlang.erlang.«/=/2», eq_tuple_atom, boolT, Term.true, Term.false, *]

theorem andAlso_true (l r : Except Lynx.Exception Lynx.Term) (b : Bool)
    (h : Lynx.Except.andAlso l r b = .ok Lynx.Term.true) : l = .ok Lynx.Term.true ∧ r = .ok Lynx.Term.true := by
  cases l with
  | error e => simp [Lynx.Except.andAlso, bind, Except.bind] at h
  | ok v =>
    simp only [Lynx.Except.andAlso, bind, Except.bind] at h
    split at h <;> simp_all [Lynx.Term.true]

theorem pairs_of : ∀ (t : Term), «pairs?/1» t = .ok Term.true → ∃ ps, t = encP ps
  | .nil, _ => ⟨[], rfl⟩
  | .cons x rest, h => by
    cases x with
    | tuple arr =>
      rcases arr with ⟨_ | ⟨a, _ | ⟨b, _ | ⟨c, cs⟩⟩⟩⟩
      · simp [«pairs?/1»] at h
      · simp [«pairs?/1»] at h
      · simp [«pairs?/1»] at h
        obtain ⟨ps, rfl⟩ := pairs_of rest h
        exact ⟨(a, b) :: ps, by simp [encP, T]⟩
      · simp [«pairs?/1»] at h
    | _ => simp [«pairs?/1»] at h
  | .integer _, h | .float _, h | .atom _, h | .reference _, h | .function .., h | .pid _, h | .map _, h | .bitstring .., h
  | .tuple _, h => by simp [«pairs?/1»] at h

theorem list_of : ∀ (t : Term), «list?/1» t = .ok Term.true → ∃ l, t = T l
  | .nil, _ => ⟨[], rfl⟩
  | .cons x rest, h => by
    simp [«list?/1»] at h
    obtain ⟨l, rfl⟩ := list_of rest h
    exact ⟨x :: l, rfl⟩
  | .integer _, h | .float _, h | .atom _, h | .reference _, h | .function .., h | .pid _, h | .map _, h | .bitstring .., h
  | .tuple _, h => by simp [«list?/1»] at h

theorem domain_of (t : Term) (h : «domain?/1» t = .ok Term.true) : ∃ dl, t = encD dl := by
  by_cases e : t = Term.atom "nil"
  · exact ⟨none, e⟩
  · have : «domain?/1» t = «list?/1» t := by
      cases t <;> first | rfl | (simp at e) | skip
      all_goals simp [«domain?/1»]
      all_goals split <;> simp_all
    rw [this] at h
    obtain ⟨l, rfl⟩ := list_of t h
    exact ⟨some l, rfl⟩

theorem canon_keys {ps : List (Term × Term)} (cp : Canonical (encP ps)) : Canonical (T (keysL ps)) :=
  canon_T_of (by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    exact (canon_encP cp p hp).1)

theorem canon_mods {ps : List (Term × Term)} (cp : Canonical (encP ps)) : Canonical (T (modsL ps)) :=
  canon_T_of (by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    exact (canon_encP cp p hp).2)

theorem collspec_gen (ps : List (Term × Term)) (cp : Canonical (encP ps)) :
    «collision_spec/1» (encP ps) = .ok (encG (groupsForL (firstsL (modsL ps) []) ps)) := by
  have h1 := firsts_gen (modsL ps) [] (canon_mods cp) Canonical.nil
  simp only [T, Term.list_cons, firstsL] at h1
  simp only [«collision_spec/1», mods_gen, bind, Except.bind]
  simp only [T] at h1 ⊢
  rw [h1]
  simp only [bind, Except.bind]
  have := groups_for_gen (firstsL (modsL ps) []) ps (canon_T_of (fun x hx => canon_mem (canon_mods cp) x (((firstsL_spec (modsL ps) []).2 x |>.mp hx).1))) cp
  simpa [T] using this

theorem legacy_gap_gen (ps : List (Term × Term)) (dl : Option (List Term)) (cp : Canonical (encP ps))
    (cl : ∀ l, dl = some l → Canonical (T l)) :
    «legacy_gap?/2» (encP ps) (encD dl) = .ok (boolT (lgap dl ps)) := by
  rcases dl with _ | l
  · simp [«legacy_gap?/2», encD, lgap, boolT, Term.false]
  · have hu := uncovered_gen l (keysL ps) (canon_keys cp) (cl l rfl)
    rcases l with _ | ⟨x, xs⟩ <;>
    · generalize hg : uncL _ (keysL ps) = g at hu
      rcases g with _ | ⟨u, us⟩ <;> simp [«legacy_gap?/2», encD, lgap, keys_gen, hu, hg, boolT, T, Term.true, Term.false]

theorem modern_gap_gen (ps : List (Term × Term)) (dm : Option (List Term)) (cp : Canonical (encP ps))
    (cm : ∀ l, dm = some l → Canonical (T l)) :
    «modern_gap?/2» (encP ps) (encD dm) = .ok (boolT (mgap dm ps)) := by
  rcases dm with _ | l
  · simp [«modern_gap?/2», encD, mgap, boolT, Term.true]
  · have hu := uncovered_gen l (modsL ps) (canon_mods cp) (cm l rfl)
    rcases l with _ | ⟨x, xs⟩ <;>
    · generalize hg : uncL _ (modsL ps) = g at hu
      rcases g with _ | ⟨u, us⟩ <;> simp [«modern_gap?/2», encD, mgap, mods_gen, hu, hg, boolT, T, Term.true, Term.false]

theorem errors_spec_gen (ps : List (Term × Term)) (dl dm : Option (List Term)) (cp : Canonical (encP ps))
    (cl : ∀ l, dl = some l → Canonical (T l)) (cm : ∀ l, dm = some l → Canonical (T l)) :
    «errors_spec/3» (encP ps) (encD dl) (encD dm) = .ok (boolT (errL dl dm ps)) := by
  have hd := distinct_gen (modsL ps) (canon_mods cp)
  by_cases h1 : lgap dl ps = Bool.true
  · simp [«errors_spec/3», legacy_gap_gen ps dl cp cl, h1, errL, boolT, Term.true]
  · by_cases h2 : mgap dm ps = Bool.true
    · simp [«errors_spec/3», legacy_gap_gen ps dl cp cl, modern_gap_gen ps dm cp cm, h1, h2, errL, boolT, Term.true, Term.false]
    · simp [«errors_spec/3», legacy_gap_gen ps dl cp cl, modern_gap_gen ps dm cp cm, h1, h2, errL, boolT, Term.true, Term.false, mods_gen, hd]
      by_cases hn : (modsL ps).Nodup <;> simp [hn, Erlang.erlang.«not/1», Term.true, Term.false]

theorem put_get_law (pairs : Term) (cp : Canonical pairs)
    (requires : «put_get_exact:requires/1» pairs = Except.ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «put_get_exact:ensures/1» Erlang.program.fun_table depth pairs = Except.ok Term.true := by
  obtain ⟨ps, rfl⟩ := pairs_of pairs (by simpa [«put_get_exact:requires/1»] using requires)
  refine ⟨14, fun depth hd => ?_⟩
  obtain ⟨d, rfl⟩ : ∃ d, depth = d + 14 := ⟨depth - 14, by omega⟩
  have hv := verdict_gen d ps none none cp (by simp) (by simp)
  simp only [encD] at hv
  simp only [«put_get_exact:ensures/1», Lynx.apply, hv]
  by_cases hn : (modsL ps).Nodup
  · simp [verdictT, Lynx.Term.getMapKeys, mods_gen, distinct_gen (modsL ps) (canon_mods cp), collR_eq, hn, boolT, Erlang.erlang.«=:=/2»]

  · simp [verdictT, Lynx.Term.getMapKeys, mods_gen, distinct_gen (modsL ps) (canon_mods cp), collR_eq, hn, boolT, collspec_gen ps cp, Erlang.erlang.«=:=/2»]

theorem get_total_law (pairs domain : Term) (cp : Canonical pairs) (cd : Canonical domain)
    (requires : «get_total_exact:requires/2» pairs domain = Except.ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «get_total_exact:ensures/2» Erlang.program.fun_table depth pairs domain = Except.ok Term.true := by
  obtain ⟨r1, r2⟩ := andAlso_true _ _ true (by simpa [«get_total_exact:requires/2»] using requires)
  obtain ⟨ps, rfl⟩ := pairs_of pairs r1
  obtain ⟨dom, rfl⟩ := list_of domain r2
  refine ⟨14, fun depth hd => ?_⟩
  obtain ⟨d, rfl⟩ : ∃ d, depth = d + 14 := ⟨depth - 14, by omega⟩
  have hv := verdict_gen d ps (some dom) none cp (fun l h => by cases h; exact cd) (by simp)
  simp only [encD] at hv
  simp only [«get_total_exact:ensures/2», Lynx.apply, hv]
  simp [verdictT, Lynx.Term.getMapKeys, keys_gen, uncovered_gen dom (keysL ps) (canon_keys cp) cd, covR, Erlang.erlang.«=:=/2»]
  rcases hu : uncL dom (keysL ps) with _ | ⟨u, us⟩ <;> simp [hu, T]

theorem put_total_law (pairs domain : Term) (cp : Canonical pairs) (cd : Canonical domain)
    (requires : «put_total_exact:requires/2» pairs domain = Except.ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «put_total_exact:ensures/2» Erlang.program.fun_table depth pairs domain = Except.ok Term.true := by
  obtain ⟨r1, r2⟩ := andAlso_true _ _ true (by simpa [«put_total_exact:requires/2»] using requires)
  obtain ⟨ps, rfl⟩ := pairs_of pairs r1
  obtain ⟨dom, rfl⟩ := list_of domain r2
  refine ⟨14, fun depth hd => ?_⟩
  obtain ⟨d, rfl⟩ : ∃ d, depth = d + 14 := ⟨depth - 14, by omega⟩
  have hv := verdict_gen d ps none (some dom) cp (by simp) (fun l h => by cases h; exact cd)
  simp only [encD] at hv
  simp only [«put_total_exact:ensures/2», Lynx.apply, hv]
  simp [verdictT, Lynx.Term.getMapKeys, mods_gen, uncovered_gen dom (modsL ps) (canon_mods cp) cd, covR, Erlang.erlang.«=:=/2»]
  rcases hu : uncL dom (modsL ps) with _ | ⟨u, us⟩ <;> simp [hu, T]

theorem errors_law (pairs legacy_domain modern_domain : Term) (cp : Canonical pairs) (cl : Canonical legacy_domain)
    (cm : Canonical modern_domain)
    (requires : «errors_exact:requires/3» pairs legacy_domain modern_domain = Except.ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «errors_exact:ensures/3» Erlang.program.fun_table depth pairs legacy_domain modern_domain = Except.ok Term.true := by
  unfold «errors_exact:requires/3» at requires
  obtain ⟨r12, r3⟩ := andAlso_true _ _ true requires
  obtain ⟨r1, r2⟩ := andAlso_true _ _ true r12
  obtain ⟨ps, rfl⟩ := pairs_of pairs r1
  obtain ⟨dl, rfl⟩ := domain_of legacy_domain r2
  obtain ⟨dm, rfl⟩ := domain_of modern_domain r3
  have cl' : ∀ l, dl = some l → Canonical (T l) := by intro l h; subst h; exact cl
  have cm' : ∀ l, dm = some l → Canonical (T l) := by intro l h; subst h; exact cm
  refine ⟨14, fun depth hd => ?_⟩
  obtain ⟨d, rfl⟩ : ∃ d, depth = d + 14 := ⟨depth - 14, by omega⟩
  have hv := verdict_gen d ps dl dm cp cl' cm'
  simp [«errors_exact:ensures/3», Lynx.apply, hv, derr_gen, errors_spec_gen ps dl dm cp cl' cm', Erlang.erlang.«=:=/2»]

theorem uncL_self (l : List Term) : uncL l l = [] := by
  simp [uncL]

theorem unbounded_law (pairs : Term) (cp : Canonical pairs)
    (requires : «unbounded_domains:requires/1» pairs = Except.ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «unbounded_domains:ensures/1» Erlang.program.fun_table depth pairs = Except.ok Term.true := by
  unfold «unbounded_domains:requires/1» at requires
  obtain ⟨r1, r2⟩ := andAlso_true _ _ true requires
  obtain ⟨ps, rfl⟩ := pairs_of pairs r1
  simp only [mods_gen, bind, Except.bind, distinct_gen _ (canon_mods cp)] at r2
  have hn : (modsL ps).Nodup := by
    by_cases h : (modsL ps).Nodup <;> simp [h, boolT, Term.true, Term.false] at r2 ⊢
  refine ⟨14, fun depth hd => ?_⟩
  obtain ⟨d, rfl⟩ : ∃ d, depth = d + 14 := ⟨depth - 14, by omega⟩
  have hv1 := verdict_gen d ps none (some (modsL ps)) cp (by simp) (fun l h => by cases h; exact canon_mods cp)
  have hv2 := verdict_gen d ps (some (keysL ps)) none cp (fun l h => by cases h; exact canon_keys cp) (by simp)
  simp only [encD] at hv1 hv2
  simp only [«unbounded_domains:ensures/1», Lynx.apply, mods_gen, keys_gen, hv1, hv2, derr_gen, bind, Except.bind, pure, Except.pure]
  simp [verdictT, covR, Lynx.Term.getMapKeys, errL, lgap, mgap, uncL_self, hn, boolT, Erlang.erlang.«=:=/2», Erlang.erlang.«not/1»]

end Elixir.AshStrangler.ObligationsGen

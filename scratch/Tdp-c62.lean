-- SPDX-FileCopyrightText: 2026 Luke Galea
--
-- SPDX-License-Identifier: MIT
module
public import Lynx
import Lynx.Runner.Elab
public import Elixir.AshStrangler.Eval
public import Elixir.AshStrangler.Lens
public import Elixir.AshStrangler.Translate.Backward
public import Elixir.AshStrangler.Laws.TranslateDecodePlanTest
public import Erlang.program
@[expose] public section
set_option maxHeartbeats 8000000
set_option maxRecDepth 200000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace Elixir.AshStrangler.TranslateDecodePlan
open Lynx Lynx.Term
open Elixir.AshStrangler
open Elixir.AshStrangler.Laws.TranslateDecodePlanTest
open Classical
abbrev DT (d : Nat) : Lynx.Dispatcher := Lynx.Dispatcher.ofTable Erlang.program.fun_table d
abbrev T := Lynx.Term.list
-- SCRATCH-SHIMS: stand-ins for `LensCommon` (namespace LensRT) and `Scalar`; deleted at
-- landing, where the postlude imports the modules and the pipeline builds them.
def optsT : Term := list [tuple #[atom "now", integer 0]]
def refT (n : String) : Term := Term.map
  [(Term.atom "__struct__", Term.atom "Elixir.Ash.Query.Ref"),
   (Term.atom "bare?", Term.atom "nil"), (Term.atom "combinations?", Term.atom "false"),
   (Term.atom "input?", Term.atom "nil"), (Term.atom "simple_equality?", Term.atom "nil"),
   (Term.atom "attribute", Term.atom n), (Term.atom "relationship_path", Term.nil),
   (Term.atom "resource", Term.atom "nil")]
theorem andAlso_true_b (b : Bool) (l r : Except Lynx.Exception Lynx.Term)
    (h : Lynx.Except.andAlso l r b = .ok Lynx.Term.true) : l = .ok Lynx.Term.true ∧ r = .ok Lynx.Term.true := by
  cases l with
  | error e => simp [Lynx.Except.andAlso, bind, Except.bind] at h
  | ok v =>
    simp only [Lynx.Except.andAlso, bind, Except.bind] at h
    split at h <;> simp_all [Lynx.Term.true]
theorem isint_of (x : Term) (h : Erlang.erlang.«is_integer/1» x = .ok Lynx.Term.true) :
    ∃ n : Int, x = Term.integer n := by
  cases x with
  | integer n => exact ⟨n, rfl⟩
  | _ => simp [Erlang.erlang.«is_integer/1», Term.false] at h
def encP (ps : List (Term × Term)) : Term := T (ps.map fun p => Term.tuple #[p.1, p.2])
def keysL (ps : List (Term × Term)) : List Term := ps.map (·.1)
def modsL (ps : List (Term × Term)) : List Term := ps.map (·.2)
def swapP (ps : List (Term × Term)) : List (Term × Term) := ps.map fun p => (p.2, p.1)
/-- The decode domain: legacy values are integers, modern values are atoms other
than `nil`, `true` and `false`. -/
def Dom (ps : List (Term × Term)) : Prop :=
  ∀ p ∈ ps, (∃ n : Int, p.1 = Term.integer n) ∧
    (∃ s : String, p.2 = Term.atom s ∧ s ≠ "nil" ∧ s ≠ "true" ∧ s ≠ "false")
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
theorem canon_tl {x : Term} {xs : List Term} (h : Canonical (T (x :: xs))) : Canonical (T xs) := by
  change Canonical (Term.cons x (T xs)) at h
  cases h with | cons _ _ _ h => exact h
theorem canon_pair {a b : Term} (h : Canonical (Term.tuple #[a, b])) : Canonical a ∧ Canonical b := by
  cases h with
  | tuple _ h => exact ⟨h a (by simp), h b (by simp)⟩
theorem canon_T_of {xs : List Term} (h : ∀ x ∈ xs, Canonical x) : Canonical (T xs) := by
  induction xs with
  | nil => exact Canonical.nil
  | cons x xs ih => exact Canonical.cons _ _ (h x (by simp)) (ih (fun y hy => h y (by simp [hy])))
def boolT (b : Bool) : Term := if b then Term.true else Term.false
theorem ceq {a b : Term} (ha : Canonical a) (hb : Canonical b) :
    Erlang.erlang.«=:=/2» a b = .ok (if a = b then Term.true else Term.false) := by
  simp only [Erlang.erlang.«=:=/2»]
  by_cases h : a = b
  · subst h; simp [compareExact_self, Term.true, Lynx.Term.equalExact_eq_decide]
  · have : ¬ compareExact (fuel a b) a b = .eq := fun e => h (eq_of_canonical ha hb e)
    simp [h, this, Lynx.Term.equalExact_eq_decide]
theorem eq2_ints (n m : Int) :
    Erlang.erlang.«==/2» (Term.integer n) (Term.integer m) = .ok (if n = m then Term.true else Term.false) := by
  simp
theorem eq2_atoms (s t : String) :
    Erlang.erlang.«==/2» (Term.atom s) (Term.atom t) = .ok (if s = t then Term.true else Term.false) := by
  simp [Erlang.erlang.«==/2», Term.equal_eq_decide]
theorem eq2_bins (x y : ByteArray) :
    Erlang.erlang.«==/2» (Term.bitstring x 0 (Term.Bitstring.valid_aligned _))
        (Term.bitstring y 0 (Term.Bitstring.valid_aligned _)) =
      .ok (if x = y then Term.true else Term.false) := by
  simp [Erlang.erlang.«==/2», Term.equal_eq_decide, Term.binary_compare_eq]
theorem eq2_int_atom (n : Int) (s : String) :
    Erlang.erlang.«==/2» (Term.integer n) (Term.atom s) = .ok Term.false := by
  simp [Erlang.erlang.«==/2», Term.equal_eq_decide, Term.Compare.compareStep]
theorem eq2_atom_int (s : String) (n : Int) :
    Erlang.erlang.«==/2» (Term.atom s) (Term.integer n) = .ok Term.false := by
  simp [Erlang.erlang.«==/2», Term.equal_eq_decide, Term.compare, Term.compare_step,
    Term.Compare.compareStep]
theorem eq2_int_bin (n : Int) (y : ByteArray) :
    Erlang.erlang.«==/2» (Term.integer n)
        (Term.bitstring y 0 (Term.Bitstring.valid_aligned _)) = .ok Term.false := by
  simp [Erlang.erlang.«==/2», Term.equal_eq_decide]
  rw [Term.compare_step]
  simp [Term.Compare.compareStep]
theorem eq2_atom_bin (s : String) (y : ByteArray) :
    Erlang.erlang.«==/2» (Term.atom s)
        (Term.bitstring y 0 (Term.Bitstring.valid_aligned _)) = .ok Term.false := by
  simp [Erlang.erlang.«==/2», Term.equal_eq_decide]
  rw [Term.compare_step]
  simp [Term.Compare.compareStep]
theorem eq2_bin_int (y : ByteArray) (n : Int) :
    Erlang.erlang.«==/2» (Term.bitstring y 0 (Term.Bitstring.valid_aligned _))
        (Term.integer n) = .ok Term.false := by
  simp [Erlang.erlang.«==/2», Term.equal_eq_decide]
  rw [Term.compare_step]
  simp [Term.Compare.compareStep]
theorem eq2_bin_atom (s : String) (y : ByteArray) :
    Erlang.erlang.«==/2» (Term.bitstring y 0 (Term.Bitstring.valid_aligned _))
        (Term.atom s) = .ok Term.false := by
  simp [Erlang.erlang.«==/2», Term.equal_eq_decide, Term.binary_compare_eq]
def Sc (x : Term) : Prop :=
  (∃ n : Int, x = .integer n) ∨ (∃ s : String, x = .atom s) ∨
    (∃ b v, x = .bitstring b 0 v)
theorem eq2_sc {a b : Term} (ha : Sc a) (hb : Sc b) :
    Erlang.erlang.«==/2» a b = .ok (boolT (decide (a = b))) := by
  rcases ha with ⟨n, rfl⟩ | ⟨s, rfl⟩ | ⟨x, v, rfl⟩ <;>
  rcases hb with ⟨m, rfl⟩ | ⟨t, rfl⟩ | ⟨y, w, rfl⟩ <;>
  simp [eq2_ints, eq2_atoms, eq2_bins, eq2_int_atom, eq2_int_bin, eq2_atom_bin, eq2_bin_int,
    eq2_bin_atom, eq2_atom_int, boolT, Term.true, Term.false]
theorem canon_encP {ps : List (Term × Term)} (h : Canonical (encP ps)) :
    ∀ p ∈ ps, Canonical p.1 ∧ Canonical p.2 := by
  intro p hp
  have := canon_mem h _
    (List.mem_map_of_mem (f := fun p : Term × Term => Term.tuple #[p.1, p.2]) hp)
  exact canon_pair this
theorem encP_canon (ps : List (Term × Term)) (h : ∀ p ∈ ps, Canonical p.1 ∧ Canonical p.2) :
    Canonical (encP ps) :=
  canon_T_of (fun x hx => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    refine Canonical.tuple _ (fun y hy => ?_)
    rcases (by have hy' := hy; simp at hy'; exact hy' : y = p.1 ∨ y = p.2) with rfl | rfl
    · exact (h p hp).1
    · exact (h p hp).2)
theorem mod_atom {x : Term} (h : «mod?/1» x = .ok Term.true) :
    ∃ s : String, x = Term.atom s ∧ s ≠ "nil" ∧ s ≠ "true" ∧ s ≠ "false" := by
  cases x with
  | atom s =>
    simp only [«mod?/1», Lynx.Except.andAlso, bind, Except.bind, Erlang.erlang.«is_atom/1»,
      Term.true, Except.ok] at h
    by_cases h1 : s = "nil" ∨ s = "true"
    · have hm : Term.isMember (Term.atom s) [Term.atom "nil", Term.atom "true"] = Term.atom "true" := by
        rcases h1 with e | e <;> simp [e, Term.isMember, Term.equalExact_eq_decide]
      simp [hm] at h
    · have h0 : ¬ (s = "nil") := fun e => h1 (Or.inl e)
      have h2 : ¬ (s = "true") := fun e => h1 (Or.inr e)
      have hm : Term.isMember (Term.atom s) [Term.atom "nil", Term.atom "true"] = Term.atom "false" := by
        simp [Term.isMember_cons, Term.isMember_nil, Term.equalExact_eq_decide, Term.equal_eq_decide, h0, h2]
      simp only [hm, Except.ok] at h
      simp only [Erlang.erlang.«/=/2», Erlang.erlang.«=/=/2», Term.equal_eq_decide] at h
      split at h
      · exact absurd h (by simp [Term.false])
      · rename_i hne
        refine ⟨s, rfl, ?_, ?_, ?_⟩
        · intro e; exact h1 (Or.inl e)
        · intro e; exact h1 (Or.inr e)
        · intro e; exact hne (by simp [e])
  | _ => simp [«mod?/1», Erlang.erlang.«is_atom/1», Term.false, Lynx.Except.andAlso] at h
theorem leg_integer {x : Term} (h : «leg?/1» x = .ok Term.true) : ∃ n : Int, x = Term.integer n := by
  cases x with
  | integer n => exact ⟨n, rfl⟩
  | _ => simp [«leg?/1», Erlang.erlang.«is_integer/1», Term.false] at h
theorem table_of_dom : ∀ (t : Term), «table?/1» t = .ok Term.true → ∃ ps, t = encP ps ∧ Dom ps
  | .nil, _ => ⟨[], rfl, by intro p hp; simp at hp⟩
  | .cons x rest, h => by
    cases x with
    | tuple arr =>
      rcases arr with ⟨_ | ⟨a, _ | ⟨b, _ | ⟨c, cs⟩⟩⟩⟩
      · simp [«table?/1»] at h
      · simp [«table?/1»] at h
      · simp only [«table?/1», bind, Except.bind] at h
        obtain ⟨h123, hrest⟩ := andAlso_true_b _ _ _ h
        obtain ⟨hleg, hmod⟩ := andAlso_true_b _ _ _ h123
        obtain ⟨n, hn⟩ := leg_integer hleg
        obtain ⟨s, hs, h1, h2, h3⟩ := mod_atom hmod
        obtain ⟨ps, rfl, hd⟩ := table_of_dom rest hrest
        refine ⟨(a, b) :: ps, by simp [encP, T], ?_⟩
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · exact ⟨⟨n, hn⟩, ⟨s, hs, h1, h2, h3⟩⟩
        · exact hd p hp
      · simp [«table?/1»] at h
    | _ => simp [«table?/1»] at h
  | .integer _, h | .float _, h | .atom _, h | .reference _, h | .function .., h | .pid _, h
  | .map _, h | .bitstring .., h | .tuple _, h => by simp [«table?/1»] at h
theorem mods_of_dom : ∀ (t : Term), «mods?/1» t = .ok Term.true → ∃ ls, t = T ls ∧ ∀ l ∈ ls,
    ∃ s : String, l = Term.atom s ∧ s ≠ "nil" ∧ s ≠ "true" ∧ s ≠ "false"
  | .nil, _ => ⟨[], rfl, by intro l hl; simp at hl⟩
  | .cons x rest, h => by
    obtain ⟨hx, hrest⟩ := andAlso_true_b _ _ _ h
    obtain ⟨s, hs, h1, h2, h3⟩ := mod_atom hx
    subst hs
    obtain ⟨ls, rfl, hd⟩ := mods_of_dom rest hrest
    exact ⟨Term.atom s :: ls, by simp [T], by
      intro l hl
      rcases List.mem_cons.mp hl with rfl | hl
      · exact ⟨s, rfl, h1, h2, h3⟩
      · exact hd l hl⟩
  | .integer _, h | .float _, h | .atom _, h | .reference _, h | .function .., h | .pid _, h
  | .map _, h | .bitstring .., h | .tuple _, h => by simp [«mods?/1»] at h
theorem dom_mods_sc {ps : List (Term × Term)} (hd : Dom ps) :
    ∀ m ∈ modsL ps, ∃ s : String, m = Term.atom s ∧ s ≠ "nil" ∧ s ≠ "true" ∧ s ≠ "false" := by
  intro m hm
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm
  exact hd _ hp |>.2
theorem dom_keys_int {ps : List (Term × Term)} (hd : Dom ps) :
    ∀ k ∈ keysL ps, ∃ n : Int, k = Term.integer n := by
  intro k hk
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hk
  exact hd _ hp |>.1
-- SCRATCH-SHIMS (Scalar): ported pieces of `postlude_scalar/Scalar.lean` for the scratch
-- loop; deleted at landing where `public import Scalar` replaces them.
def NM (x : Term) : Prop := ∀ es, x ≠ Term.map es
theorem sc_nm {x : Term} (h : Sc x) : NM x := by
  intro es hx; subst hx; rcases h with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ <;> cases h
theorem getMapKeys_nm (keys : List Term) {x : Term} (h : NM x) : Lynx.Term.getMapKeys keys x = [] := by
  cases x with
  | map es => exact absurd rfl (h es)
  | _ => rfl
def Lit (x : Term) : Prop := ∀ es, x = Term.map es → Lynx.Term.mapLookup es (Term.atom "__struct__") = none
theorem lit_of_sc {x : Term} (h : Sc x) : Lit x := fun es hx => absurd hx (sc_nm h es)
def Plain (x : Term) : Prop :=
  Lynx.Term.getMapKeys [Term.atom "__struct__"] x ≠ [Term.atom "Elixir.Ash.NotLoaded"] ∧
  Lynx.Term.getMapKeys [Term.atom "__struct__"] x ≠ [Term.atom "Elixir.Ash.ForbiddenField"]
theorem plain_of_sc {x : Term} (h : Sc x) : Plain x := by
  have := getMapKeys_nm [Term.atom "__struct__"] (sc_nm h)
  unfold Plain; simp [this]
theorem fetch_plain (D : Lynx.Dispatcher) (name : String) (x : Term) (hx : Plain x) :
    Elixir.AshStrangler.Eval.«fetch!/2» D (Term.map [(Term.atom name, x)]) (Term.tuple #[Term.nil, Term.atom name]) = .ok x := by
  obtain ⟨h1, h2⟩ := hx
  simp [Elixir.AshStrangler.Eval.«fetch!/2», Erlang.maps.«find/2», Lynx.Term.mapLookup]
theorem forbidden_plain (name : String) (x : Term) (hx : Plain x) :
    Elixir.AshStrangler.Eval.«forbidden/2» (Term.map [(Term.atom name, x)]) (Term.tuple #[Term.nil, Term.atom name]) = .ok (Term.atom "nil") := by
  obtain ⟨h1, h2⟩ := hx
  simp [Elixir.AshStrangler.Eval.«forbidden/2», Elixir.Map.«get/2», Elixir.Map.«get/3», Erlang.maps.«find/2», Lynx.Term.mapLookup, Lynx.Term.getMapKeys_single]
theorem eval_succ_s (d : Nat) (E ctx : Term) :
    Elixir.AshStrangler.Eval.«eval/2» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 1)) E ctx
      = Elixir.AshStrangler.Eval.«eval/2» (Lynx.Dispatcher.step Erlang.program.fun_table
          (some (Lynx.Dispatcher.ofTable Erlang.program.fun_table d))) E ctx := rfl
theorem eval_lit (d : Nat) (x ctx : Term) (h : Lit x) :
    Elixir.AshStrangler.Eval.«eval/2» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 1)) x ctx = .ok x := by
  cases x with
  | map es =>
    have hn := h es rfl
    simp [eval_succ_s, Elixir.AshStrangler.Eval.«eval/2», Lynx.Dispatcher.step, Lynx.Term.getMapKeys_map, hn]
  | _ =>
    simp [eval_succ_s, Elixir.AshStrangler.Eval.«eval/2», Lynx.Dispatcher.step, Lynx.Term.getMapKeys]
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
theorem order_nm (l r : Term) (hl : NM l) (hr : NM r) :
    ∃ s : String, Elixir.AshStrangler.Eval.«order/2» l r = .ok (Term.atom s) ∧
      (s = "eq" ↔ Erlang.erlang.«==/2» l r = .ok Lynx.Term.true) := by
  simp only [Elixir.AshStrangler.Eval.«order/2», getMapKeys_nm _ hl, getMapKeys_nm _ hr]
  obtain ⟨b1, h1, hb1⟩ := eq2_bool l r
  obtain ⟨b2, h2, hb2⟩ := lt2_bool l r
  rcases hb1 with rfl | rfl <;> rcases hb2 with rfl | rfl
  · exact ⟨"eq", by simp [h1, Lynx.Except.guard, Except.tryWith], by simp [h1, Lynx.Term.true]⟩
  · exact ⟨"eq", by simp [h1, Lynx.Except.guard, Except.tryWith], by simp [h1, Lynx.Term.true]⟩
  · exact ⟨"lt", by simp [h1, h2, Lynx.Except.guard, Except.tryWith], by simp [h1, Lynx.Term.false, Lynx.Term.true]⟩
  · exact ⟨"gt", by simp [h1, h2, Lynx.Except.guard, Except.tryWith], by simp [h1, Lynx.Term.false, Lynx.Term.true]⟩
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
theorem eq_nil (v : Term) :
    Erlang.erlang.«==/2» v (Term.atom "nil") = .ok (Term.atom (if v = Term.atom "nil" then "true" else "false")) := by
  cases v <;> simp [Erlang.erlang.«==/2»] <;> first | (split <;> simp_all) | skip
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
-- END SCRATCH-SHIMS (Scalar)
def SameK (a b : Term) : Prop :=
  (∃ n m : Int, a = .integer n ∧ b = .integer m) ∨ (∃ s t : String, a = .atom s ∧ b = .atom t) ∨
    (∃ x y v w, a = .bitstring x 0 v ∧ b = .bitstring y 0 w)
theorem sc_nil : Sc (Term.atom "nil") := Or.inr (Or.inl ⟨"nil", rfl⟩)
theorem norm_int (n : Int) : Elixir.AshStrangler.Eval.«normalize/1» (Term.integer n) = .ok (Term.integer n) := by
  simp [Elixir.AshStrangler.Eval.«normalize/1», Lynx.Term.getMapKeys, Erlang.erlang.«is_atom/1», Lynx.Except.guard, Lynx.Except.andAlso]
theorem norm_bin (b : ByteArray) (v : Term.Bitstring.Valid b 0) :
    Elixir.AshStrangler.Eval.«normalize/1» (Term.bitstring b 0 v) = .ok (Term.bitstring b 0 v) := by
  simp [Elixir.AshStrangler.Eval.«normalize/1», Lynx.Term.getMapKeys, Erlang.erlang.«is_atom/1», Lynx.Except.guard, Lynx.Except.andAlso]
theorem norm_atom_sp (s : String) (h : s = "true" ∨ s = "false") :
    Elixir.AshStrangler.Eval.«normalize/1» (Term.atom s) = .ok (Term.atom s) := by
  rcases h with rfl | rfl <;>
  simp [Elixir.AshStrangler.Eval.«normalize/1», Lynx.Term.getMapKeys, Erlang.erlang.«is_atom/1», Lynx.Except.guard, Lynx.Except.andAlso,
    Erlang.erlang.«=:=/2», Erlang.erlang.«=/=/2»]
theorem norm_atom_str (s : String) (h1 : s ≠ "nil") (h2 : s ≠ "true") (h3 : s ≠ "false") :
    Elixir.AshStrangler.Eval.«normalize/1» (Term.atom s) = .ok (Term.bitstring s.toUTF8 0 (Term.Bitstring.valid_aligned _)) := by
  simp [Elixir.AshStrangler.Eval.«normalize/1», Lynx.Term.getMapKeys, Erlang.erlang.«is_atom/1», Lynx.Except.guard, Lynx.Except.andAlso,
    Erlang.erlang.«=:=/2», Erlang.erlang.«=/=/2», h1, h2, h3, Erlang.erlang.«atom_to_binary/1», Erlang.erlang.«atom_to_binary/2»]
theorem kind_eq_iff (x v : Term) (hk : SameK x v) (hxn : x ≠ Term.atom "nil") (hvn : v ≠ Term.atom "nil") (b : String)
    (hb : (do let nx ← Elixir.AshStrangler.Eval.«normalize/1» x
              let nv ← Elixir.AshStrangler.Eval.«normalize/1» v
              Erlang.erlang.«==/2» nx nv : Except Lynx.Exception Term) = .ok (Term.atom b))
    (hb2 : b = "true" ∨ b = "false") : b = "true" ↔ x = v := by
  rcases hk with ⟨n, m, rfl, rfl⟩ | ⟨s, t, rfl, rfl⟩ | ⟨x, y, p, q, rfl, rfl⟩
  · by_cases h : n = m
    · subst h; simp [norm_int, eq2_ints, Term.true] at hb ⊢; exact hb.symm
    · simp [norm_int, eq2_ints, h, Term.false] at hb ⊢; intro e; subst e; simp_all
  · have hs1 : s ≠ "nil" := fun h => hxn (by rw [h])
    have ht1 : t ≠ "nil" := fun h => hvn (by rw [h])
    by_cases hs : s = "true" ∨ s = "false"
    · by_cases ht : t = "true" ∨ t = "false"
      · by_cases h : s = t
        · subst h; simp [norm_atom_sp _ hs, eq2_atoms, Term.true] at hb ⊢; exact hb.symm
        · simp [norm_atom_sp _ hs, norm_atom_sp _ ht, eq2_atoms, h, Term.false] at hb ⊢; intro e; subst e; simp_all
      · simp only [not_or] at ht
        simp [norm_atom_sp _ hs, norm_atom_str t ht1 ht.1 ht.2, eq2_atom_bin, Term.false] at hb ⊢
        subst hb; simp; intro e; subst e; simp_all
    · simp only [not_or] at hs
      by_cases ht : t = "true" ∨ t = "false"
      · simp [norm_atom_sp _ ht, norm_atom_str s hs1 hs.1 hs.2, eq2_bin_atom, Term.false] at hb ⊢
        subst hb; simp; intro e; subst e; simp_all
      · simp only [not_or] at ht
        by_cases h : s = t
        · subst h; simp [norm_atom_str s hs1 hs.1 hs.2, eq2_bins, Term.true] at hb ⊢; exact hb.symm
        · simp [norm_atom_str s hs1 hs.1 hs.2, norm_atom_str t ht1 ht.1 ht.2, eq2_bins, h, Term.false] at hb ⊢
          intro e; subst e; simp_all
          exact h (String.toByteArray_inj.mp hb)
  · by_cases h : x = y
    · subst h; simp [norm_bin, eq2_bins, Term.true] at hb ⊢; exact hb.symm
    · simp [norm_bin, eq2_bins, h, Term.false] at hb ⊢
      intro e; subst e; simp_all
theorem cmp_gen (x k : Term) (hx : Sc x) (hk : Sc k) (hkn : k ≠ Term.atom "nil")
    (hs : x = Term.atom "nil" ∨ (x ≠ Term.atom "nil" ∧ SameK x k)) :
    ∃ s : String, Elixir.AshStrangler.Eval.«compare/3» (Term.atom "==") x k = .ok (Term.atom s) ∧
      (s = "true" ∨ s = "false" ∨ s = "nil") ∧ (s = "true" ↔ x = k) := by
  rcases hs with rfl | ⟨hxn, hsame⟩
  · refine ⟨"nil", by simp [Elixir.AshStrangler.Eval.«compare/3»], Or.inr (Or.inr rfl), ?_⟩
    simp; exact fun h => hkn h.symm
  · obtain ⟨s, b, hc, h3, hb, hb2, hsb, hsn⟩ := cmp_uni x k hx hxn hk
    exact ⟨s, hc, h3, hsb.trans (kind_eq_iff x k hsame hxn hkn b hb hb2)⟩
abbrev caseClos (ctx subj : Term) : Term :=
  Term.function Bool.false "Elixir.AshStrangler.Eval" "-eval/2-fun-7-" 1 #[ctx, subj]
theorem case_fun (d : Nat) (ctx subj m r : Term) (hl : Lit m)
    (s : String) (hs : Elixir.AshStrangler.Eval.«compare/3» (Term.atom "==") subj m = .ok (Term.atom s))
    (hs3 : s = "true" ∨ s = "false" ∨ s = "nil") :
    Elixir.AshStrangler.Eval.«-eval/2-fun-7-/3» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 1)) ctx subj (Term.tuple #[m, r]) =
      .ok (if s = "true" then Term.tuple #[Term.atom "match", r] else Term.atom "nil") := by
  have he := eval_lit d m ctx hl
  rcases hs3 with rfl | rfl | rfl <;>
  simp [Elixir.AshStrangler.Eval.«-eval/2-fun-7-/3», he, hs, Erlang.erlang.«==/2»]
noncomputable def hit (subj : Term) (ps : List (Term × Term)) : Option (Term × Term) := ps.find? (fun p => decide (subj = p.1))
noncomputable def hitT (subj : Term) (ps : List (Term × Term)) : Term :=
  match hit subj ps with
  | some p => Term.tuple #[Term.atom "match", p.2]
  | none => Term.atom "no_match"
theorem fv_gen (d : Nat) (ctx subj : Term) (ps : List (Term × Term))
    (hl : ∀ p ∈ ps, Lit p.1)
    (hc : ∀ p ∈ ps, ∃ s : String, Elixir.AshStrangler.Eval.«compare/3» (Term.atom "==") subj p.1 = .ok (Term.atom s) ∧
        (s = "true" ∨ s = "false" ∨ s = "nil") ∧ (s = "true" ↔ subj = p.1)) :
    Elixir.Enum.«find_value_list/3» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 2)) (encP ps) (Term.atom "no_match") (caseClos ctx subj)
      = .ok (hitT subj ps) := by
  induction ps with
  | nil => simp [encP, T, Elixir.Enum.«find_value_list/3», hitT, hit]
  | cons p ps ih =>
    obtain ⟨m, r⟩ := p
    obtain ⟨s, hs, hs3, hiff⟩ := hc (m, r) (by simp)
    have hcase := case_fun d ctx subj m r (hl (m, r) (by simp)) s hs hs3
    have ih' := ih (fun q hq => hl q (by simp [hq])) (fun q hq => hc q (by simp [hq]))
    simp only [encP, List.map_cons, T, Term.list_cons] at ih' ⊢
    simp [Term.list_cons, Elixir.Enum.«find_value_list/3», Lynx.Dispatcher.step, Lynx.Dispatcher.lookup, Lynx.Dispatcher.find]
    simp only [hcase]
    have hsub : s = "true" ↔ subj = m := hiff
    by_cases ht : s = "true"
    · have hm : subj = m := hsub.mp ht
      simp [ht, hitT, hit, List.find?_cons, hm]
    · have hm : ¬ subj = m := fun h => ht (hsub.mpr h)
      have ih2 := ih'
      simp [ht, hm, hitT, hit, List.find?_cons] at ih2 ⊢
      simp [ih2]
def scG (n : String) (ps : List (Term × Term)) : Term := Term.map
  [(Term.atom "__struct__", Term.atom "Elixir.Ash.Query.Call"), (Term.atom "name", Term.atom "strangler_case"),
   (Term.atom "args", Term.cons (refT n) (Term.cons (encP ps) (Term.cons (Term.atom "none") Term.nil))),
   (Term.atom "operator?", Term.atom "false"), (Term.atom "relationship_path", Term.nil)]
theorem is_list_encP (ps : List (Term × Term)) : Erlang.erlang.«is_list/1» (encP ps) = .ok Lynx.Term.true := by
  induction ps with
  | nil => simp [encP, T, Erlang.erlang.«is_list/1»]
  | cons p ps ih =>
    simp only [encP, List.map_cons, T, Term.list_cons] at ih ⊢
    simp [Erlang.erlang.«is_list/1»] at ih ⊢
theorem eval_case_gen (d : Nat) (n : String) (ps : List (Term × Term)) (ctx x : Term)
    (hsub : Elixir.AshStrangler.Eval.«eval/2» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 2)) (refT n) ctx = .ok x)
    (hl : ∀ p ∈ ps, Lit p.1)
    (hr : ∀ p ∈ ps, Lit p.2)
    (hc : ∀ p ∈ ps, ∃ s : String, Elixir.AshStrangler.Eval.«compare/3» (Term.atom "==") x p.1 = .ok (Term.atom s) ∧
        (s = "true" ∨ s = "false" ∨ s = "nil") ∧ (s = "true" ↔ x = p.1)) :
    Elixir.AshStrangler.Eval.«eval/2» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 3)) (scG n ps) ctx
      = .ok (match hit x ps with | some p => p.2 | none => Term.atom "nil") := by
  have hfv := fv_gen d ctx x ps hl hc
  rw [show d + 3 = (d + 2) + 1 from rfl, eval_succ_s]
  simp only [caseClos] at hfv
  simp [scG, Elixir.AshStrangler.Eval.«eval/2», Lynx.Dispatcher.step, Lynx.Term.getMapKeys, hsub, Elixir.Enum.«find_value/3», is_list_encP, hfv]
  cases hh : hit x ps with
  | none => simp [hitT, hh]
  | some p =>
    have hmem : p ∈ ps := by
      have := List.mem_of_find?_eq_some (show ps.find? (fun q => decide (x = q.1)) = some p from hh)
      exact this
    simp [hitT, hh, eval_lit (d + 1) p.2 ctx (hr p hmem)]
abbrev fun0 : Term := Term.function Bool.false "Elixir.AshStrangler.Lens" "-decode_lens/2-fun-0-" 1 #[]
abbrev fun1 : Term := Term.function Bool.false "Elixir.AshStrangler.Lens" "-decode_lens/2-fun-1-" 1 #[]
theorem map0_gen (d : Nat) (ps : List (Term × Term)) :
    Elixir.Enum.«-map/2-lists^map/1-/2» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 1)) (encP ps) fun0 = .ok (encP ps) := by
  induction ps with
  | nil => simp [encP, T, Elixir.Enum.«-map/2-lists^map/1-/2», Erlang.erlang.«is_function/2», Lynx.Except.guard]
  | cons p ps ih =>
    simp only [encP, List.map_cons, T, Term.list_cons] at ih ⊢
    simp [Elixir.Enum.«-map/2-lists^map/1-/2», Lynx.Dispatcher.step, Lynx.Dispatcher.lookup, Lynx.Dispatcher.find,
      Elixir.AshStrangler.Lens.«-decode_lens/2-fun-0-/1», ih]
theorem map1_gen (d : Nat) (ps : List (Term × Term)) :
    Elixir.Enum.«-map/2-lists^map/1-/2» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 1)) (encP ps) fun1 = .ok (encP (swapP ps)) := by
  induction ps with
  | nil => simp [swapP, encP, T, Elixir.Enum.«-map/2-lists^map/1-/2», Erlang.erlang.«is_function/2», Lynx.Except.guard]
  | cons p ps ih =>
    simp only [swapP, encP, List.map_cons, T, Term.list_cons] at ih ⊢
    simp [Elixir.Enum.«-map/2-lists^map/1-/2», Lynx.Dispatcher.step, Lynx.Dispatcher.lookup, Lynx.Dispatcher.find,
      Elixir.AshStrangler.Lens.«-decode_lens/2-fun-1-/1», ih]
def decEntryG (ps : List (Term × Term)) : Term := Term.map [(Term.atom "__struct__", Term.atom "Elixir.AshStrangler.Decode"), (Term.atom "__spark_metadata__", Term.atom "nil"), (Term.atom "because", Term.atom "nil"), (Term.atom "read_only?", Term.atom "false"), (Term.atom "attribute", Term.atom "a"), (Term.atom "from", Term.atom "c"), (Term.atom "values", encP ps)]
def decLG (ps : List (Term × Term)) : Term := Term.map [(Term.atom "__struct__", Term.atom "Elixir.AshStrangler.Lens"), (Term.atom "opaque?", Term.atom "false"), (Term.atom "read_only?", Term.atom "false"), (Term.atom "attribute", Term.atom "a"), (Term.atom "entry", decEntryG ps), (Term.atom "combinator", Term.atom "decode"), (Term.atom "forward", scG "c" ps), (Term.atom "writes", Term.cons (Term.tuple #[Term.atom "c", scG "a" (swapP ps)]) Term.nil), (Term.atom "invertible", Term.atom "yes"), (Term.atom "type", Term.atom "transformation"), (Term.atom "subtypes", Term.cons (Term.atom "conditional") Term.nil), (Term.atom "because", Term.atom "nil"), (Term.atom "sources", Term.cons (Term.tuple #[Term.nil, Term.atom "c"]) Term.nil)]
theorem lens_bridge (d : Nat) (ps : List (Term × Term)) :
    Elixir.AshStrangler.Lens.«decode_lens/2» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 12)) (decEntryG ps) (encP ps) = .ok (decLG ps) := by
  simp (config := {maxSteps := 600000}) [Elixir.AshStrangler.Lens.«decode_lens/2», Elixir.AshStrangler.Lens.«call/3», Elixir.AshStrangler.Lens.«column_ref/1», Elixir.AshStrangler.Lens.«attr_ref/1», Lynx.Term.getMapKeys, Lynx.Term.list, decEntryG, decLG, scG, refT, Elixir.Enum.«map/2», is_list_encP, map0_gen, map1_gen, Elixir.AshStrangler.Lens.«call/2», Erlang.erlang.«is_function/2», Lynx.Except.tryWith_ok, Erlang.elixir_erl_pass.«no_parens_remote/2»]
abbrev ctxF (x : Term) : Term := Term.map
  [(Term.atom "ref", Term.function Bool.false "Elixir.AshStrangler.Eval" "-forward/3-fun-1-" 1 #[Term.map [(Term.atom "c", x)]]),
   (Term.atom "now", Term.integer 0), (Term.atom "prior", Term.atom "nil")]
theorem ref_c (d : Nat) (x : Term) (hx : Plain x) :
    Elixir.AshStrangler.Eval.«eval/2» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 2)) (refT "c") (ctxF x) = .ok x := by
  rw [show d + 2 = (d + 1) + 1 from rfl, eval_succ_s]
  simp [Elixir.AshStrangler.Eval.«eval/2», Lynx.Dispatcher.step, Lynx.Term.getMapKeys, refT, Elixir.AshStrangler.Eval.«-forward/3-fun-1-/2», Lynx.Dispatcher.lookup, Lynx.Dispatcher.find,
    fetch_plain _ "c" x hx, Lynx.Term.mapLookup]
theorem fwd_gen (d : Nat) (ps : List (Term × Term)) (x : Term) (hx : Sc x)
    (hl : ∀ p ∈ ps, Lit p.1)
    (hr : ∀ p ∈ ps, Lit p.2)
    (hc : ∀ p ∈ ps, ∃ s : String, Elixir.AshStrangler.Eval.«compare/3» (Term.atom "==") x p.1 = .ok (Term.atom s) ∧
        (s = "true" ∨ s = "false" ∨ s = "nil") ∧ (s = "true" ↔ x = p.1)) :
    Elixir.AshStrangler.Eval.«forward/3» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 14)) (decLG ps) (Term.map [(Term.atom "c", x)]) optsT
      = .ok (match hit x ps with | some p => p.2 | none => Term.atom "nil") := by
  have hp := plain_of_sc hx
  have hcase := eval_case_gen (d + 11) "c" ps (ctxF x) x (ref_c (d + 11) x hp) hl hr hc
  simp (config := {maxSteps := 600000}) [decLG, Elixir.AshStrangler.Eval.«forward/3», Elixir.Enum.«find_value/2», Elixir.Enum.«find_value/3», Elixir.Keyword.«get_lazy/3», Elixir.Enum.«find_value_list/3», Elixir.AshStrangler.Eval.«context/2», Lynx.Except.andAlso, Lynx.Except.orElse, Elixir.AshStrangler.Eval.«-forward/3-fun-0-/2», Elixir.AshStrangler.Eval.«-forward/3-fun-1-/2», forbidden_plain "c" x hp, Elixir.Keyword.«get/2», Elixir.Keyword.«get/3», Lynx.Term.mapLookup, Lynx.Term.getMapKeys, Lynx.Dispatcher.step, optsT, Erlang.erlang.«is_function/2», Erlang.erlang.«is_list/1», Erlang.lists.«keyfind/3», Lynx.Except.tryWith_ok]
  have hne : scG "c" ps ≠ Term.atom "nil" := by simp [scG]
  simp [hne]
  exact hcase
theorem hit_spec (ps : List (Term × Term)) (x : Term) (p : Term × Term) (h : hit x ps = some p) : p ∈ ps ∧ x = p.1 := by
  unfold hit at h
  have h1 := List.mem_of_find?_eq_some h
  have h2 := List.find?_some h
  exact ⟨h1, by simpa using h2⟩
theorem swap_mem (ps : List (Term × Term)) (p : Term × Term) : p ∈ ps → (p.2, p.1) ∈ swapP ps := by
  intro h; exact List.mem_map.mpr ⟨p, h, rfl⟩
theorem swap_mem' (ps : List (Term × Term)) (q : Term × Term) : q ∈ swapP ps → (q.2, q.1) ∈ ps := by
  intro h
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
  simpa using hp
theorem hit_of_mem (ps : List (Term × Term)) (hnd : (ps.map Prod.fst).Nodup) (p : Term × Term) (hp : p ∈ ps) :
    hit p.1 ps = some p := by
  induction ps with
  | nil => simp at hp
  | cons q ps ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    by_cases hq : q = p
    · subst hq; simp [hit, List.find?_cons]
    · have hp' : p ∈ ps := by simpa [Ne.symm hq] using hp
      have hne : ¬ p.1 = q.1 := fun e => hnd.1 (e ▸ List.mem_map_of_mem (f := Prod.fst) hp')
      have := ih hnd.2 hp'
      simp [hit, List.find?_cons, hne] at this ⊢
      exact this
theorem hit_none (ps : List (Term × Term)) (x : Term) (h : ∀ p ∈ ps, x ≠ p.1) : hit x ps = none := by
  induction ps with
  | nil => simp [hit]
  | cons q ps ih =>
    have := ih (fun p hp => h p (by simp [hp]))
    simp [hit, List.find?_cons, h q (by simp)] at this ⊢
    exact this
theorem hit_some (ps : List (Term × Term)) (x : Term) (h : ∃ p ∈ ps, x = p.1) : ∃ p, hit x ps = some p := by
  unfold hit
  cases hh : ps.find? (fun p => decide (x = p.1)) with
  | some p => exact ⟨p, rfl⟩
  | none =>
    exfalso
    obtain ⟨p, hp, e⟩ := h
    have := List.find?_eq_none.mp hh p hp
    simp [e] at this
/-- The compare-agreement supply, from `Dom` and the row value: `NULL` or an integer. -/
theorem dom_hc {ps : List (Term × Term)} (hd : Dom ps) {x : Term}
    (hx : x = Term.atom "nil" ∨ ∃ n : Int, x = Term.integer n) :
    ∀ p ∈ ps, ∃ s : String, Elixir.AshStrangler.Eval.«compare/3» (Term.atom "==") x p.1 = .ok (Term.atom s) ∧
      (s = "true" ∨ s = "false" ∨ s = "nil") ∧ (s = "true" ↔ x = p.1) := by
  intro p hp
  have hk : Sc p.1 := by
    obtain ⟨n, hn⟩ := hd p hp |>.1
    exact Or.inl ⟨n, hn⟩
  have hkn : p.1 ≠ Term.atom "nil" := by
    obtain ⟨n, hn⟩ := hd p hp |>.1
    exact fun e => by simp [hn, e] at e
  have hs : x = Term.atom "nil" ∨ (x ≠ Term.atom "nil" ∧ SameK x p.1) := by
    rcases hx with rfl | ⟨k, rfl⟩
    · exact Or.inl rfl
    · obtain ⟨m, hm⟩ := hd p hp |>.1
      exact Or.inr ⟨by simp, Or.inl ⟨k, m, rfl, hm⟩⟩
  have hxsc : Sc x := by
    rcases hx with rfl | ⟨k, rfl⟩
    · exact Or.inr (Or.inl ⟨"nil", rfl⟩)
    · exact Or.inl ⟨k, rfl⟩
  exact cmp_gen x p.1 hxsc hk hkn hs
theorem dom_lits {ps : List (Term × Term)} (hd : Dom ps) :
    (∀ p ∈ ps, Lit p.1) ∧ (∀ p ∈ ps, Lit p.2) := by
  constructor
  · intro p hp; exact lit_of_sc (by
      obtain ⟨n, hn⟩ := hd p hp |>.1
      exact Or.inl ⟨n, hn⟩)
  · intro p hp; exact lit_of_sc (by
      obtain ⟨s, hs, -, -, -⟩ := hd p hp |>.2
      exact Or.inr (Or.inl ⟨s, hs⟩))
theorem nodup_inj {α β : Type} (f : α → β) (ps : List α) (h : (ps.map f).Nodup) {p q : α}
    (hp : p ∈ ps) (hq : q ∈ ps) (e : f p = f q) : p = q := by
  induction ps with
  | nil => simp at hp
  | cons a ps ih =>
    rw [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.mp hp with rfl | hp' <;> rcases List.mem_cons.mp hq with rfl | hq'
    · rfl
    · exact absurd (e ▸ List.mem_map_of_mem (f := f) hq') h.1
    · exact absurd (e.symm ▸ List.mem_map_of_mem (f := f) hp') h.1
    · exact ih h.2 hp' hq'
theorem legs_bridge (ps : List (Term × Term)) : «legs/1» (encP ps) = .ok (T (keysL ps)) := by
  induction ps with
  | nil => simp [«legs/1», encP, keysL, T]
  | cons p ps ih =>
    simp only [encP, keysL, T, List.map_cons, Term.list_cons] at ih ⊢
    simp [«legs/1», ih]
theorem mods_bridge (ps : List (Term × Term)) : «mods/1» (encP ps) = .ok (T (modsL ps)) := by
  induction ps with
  | nil => simp [«mods/1», encP, modsL, T]
  | cons p ps ih =>
    simp only [encP, modsL, T, List.map_cons, Term.list_cons] at ih ⊢
    simp [«mods/1», ih]
theorem member_gen {x : Term} (hx : Sc x) {ms : List Term} (hs : ∀ m ∈ ms, Sc m) :
    «member?/2» x (T ms) = .ok (boolT (decide (x ∈ ms))) := by
  induction ms with
  | nil => simp [«member?/2», boolT, Term.false]
  | cons y ys ih =>
    have ih' := ih (fun m hm => hs m (by simp [hm]))
    simp only [T, Term.list_cons] at ih' ⊢
    simp only [«member?/2», eq2_sc hx (hs y (by simp)), ih', Lynx.Except.orElse, bind,
      Except.bind, Except.ok]
    by_cases h : x = y
    · subst h; simp [boolT, Term.true, Lynx.Except.orElse, bind, Except.bind, ih']
    · simp [h, boolT, Term.false, Lynx.Except.orElse, bind, Except.bind, ih']
theorem distinct_gen {ms : List Term} (hs : ∀ m ∈ ms, Sc m) :
    «distinct?/1» (T ms) = .ok (boolT (decide ms.Nodup)) := by
  induction ms with
  | nil => simp [«distinct?/1», boolT, Term.true]
  | cons x xs ih =>
    have ih' := ih (fun m hm => hs m (List.mem_cons_of_mem _ hm))
    have hm0 := member_gen (hs x (by simp)) (fun m hm => hs m (List.mem_cons_of_mem _ hm))
    simp only [T, Term.list_cons] at hm0 ⊢
    by_cases hx : x ∈ xs
    · rw [show boolT (decide (x ∈ xs)) = Term.atom "true" from by simp [hx, boolT]] at hm0
      simp [«distinct?/1», hm0, hx, ih', boolT, Term.true, Term.false, List.nodup_cons]
    · rw [show boolT (decide (x ∈ xs)) = Term.atom "false" from by simp [hx, boolT]] at hm0
      simp [«distinct?/1», hm0, hx, ih', boolT, Term.true, Term.false, List.nodup_cons]
theorem modern_in_gen (P : List (Term × Term)) (m : Term) (hm : Sc m)
    (cp : ∀ p ∈ P, Sc p.1) :
    Elixir.AshStrangler.Translate.Backward.«modern_in?/2» (encP P) m
      = .ok (boolT (decide (m ∈ P.map Prod.fst))) := by
  induction P with
  | nil => simp [Elixir.AshStrangler.Translate.Backward.«modern_in?/2», encP, boolT, Term.false, T]
  | cons p P ih =>
    have hin := ih (fun q hq => cp q (List.mem_cons_of_mem _ hq))
    simp only [encP, T, Term.list_cons, List.map_cons,
      Elixir.AshStrangler.Translate.Backward.«modern_in?/2», eq2_sc (cp p (by simp)) hm,
      Lynx.Except.orElse, bind, Except.bind, Except.ok]
    simp only [encP, T, Term.list_cons, List.map_cons] at hin
    by_cases h : p.1 = m
    · subst h; simp [boolT, Term.true]
    · rw [hin]
      simp [h, Ne.symm h, boolT, Term.false, List.mem_cons]
theorem legacy_in_gen (P : List (Term × Term)) (l : Term) (hl : Sc l)
    (cp : ∀ p ∈ P, Sc p.2) :
    Elixir.AshStrangler.Translate.Backward.«legacy_in?/2» (encP P) l
      = .ok (boolT (decide (l ∈ P.map Prod.snd))) := by
  induction P with
  | nil => simp [Elixir.AshStrangler.Translate.Backward.«legacy_in?/2», encP, boolT, Term.false, T]
  | cons p P ih =>
    have hin := ih (fun q hq => cp q (List.mem_cons_of_mem _ hq))
    simp only [encP, T, Term.list_cons, List.map_cons,
      Elixir.AshStrangler.Translate.Backward.«legacy_in?/2», eq2_sc (cp p (by simp)) hl,
      Lynx.Except.orElse, bind, Except.bind, Except.ok]
    simp only [encP, T, Term.list_cons, List.map_cons] at hin
    by_cases h : p.2 = l
    · subst h; simp [boolT, Term.true]
    · rw [hin]
      simp [h, Ne.symm h, boolT, Term.false, List.mem_cons]
noncomputable def encT (ps : List (Term × Term)) (m : Term) : Term :=
  match hit m (swapP ps) with
  | some p => p.2
  | none => Term.atom "nil"
theorem encT_ne_true (ps : List (Term × Term)) (m : Term)
    (hd : Dom ps) (hsc : ∃ s : String, m = Term.atom s ∧ s ≠ "nil" ∧ s ≠ "true" ∧ s ≠ "false") :
    encT ps m ≠ Term.atom "true" := by
  unfold encT
  cases hhit : hit m (swapP ps) with
  | none =>
    intro hc
    simp [Term.atom.injEq] at hc
  | some p =>
    intro hc
    simp at hc
    have hmem : p ∈ swapP ps := List.mem_of_find?_eq_some (by simpa [hit] using hhit)
    obtain ⟨r, hr, heq⟩ := List.mem_map.mp hmem
    obtain ⟨n, hn⟩ := (hd r hr).1
    rw [← heq] at hc
    simp only at hc
    rw [hc] at hn
    simp at hn

theorem encT_dom (ps : List (Term × Term)) (m : Term) (hd : Dom ps) :
    encT ps m = Term.atom "nil" ∨ ∃ n : Int, encT ps m = Term.integer n := by
  unfold encT
  cases hhit : hit m (swapP ps) with
  | none => exact Or.inl (by simp [hhit])
  | some p =>
    right
    have hmem : p ∈ swapP ps := List.mem_of_find?_eq_some (by simpa [hit] using hhit)
    obtain ⟨r, hr, heq⟩ := List.mem_map.mp hmem
    obtain ⟨n, hn⟩ := (hd r hr).1
    exact ⟨n, by simp [hhit, ← heq, hn]⟩

theorem list_error_match (xs : List Term) :
    (match Term.list xs with
      | Term.atom "error" => (Except.ok (Term.atom "error") : Except Exception Term)
      | v => (Except.ok (Term.tuple #[Term.atom "ok", Term.atom "c", v]) : Except Exception Term))
      = (Except.ok (Term.tuple #[Term.atom "ok", Term.atom "c", Term.list xs]) : Except Exception Term) := by
  cases xs with
  | nil => simp [Term.list]
  | cons h t => simp [Term.list]

theorem enc_gen (ps : List (Term × Term)) (m : Term) (cm : Canonical m)
    (cm' : ∀ p ∈ ps, Canonical p.2) :
    «enc/2» (encP ps) m = .ok (encT ps m) := by
  induction ps with
  | nil => simp [«enc/2», encP, T, encT, hit, swapP]
  | cons p ps ih =>
    have cp2 := cm' p (by simp)
    have ih' := ih (fun q hq => cm' q (List.mem_cons_of_mem _ hq))
    simp only [encP, T, Term.list_cons, List.map_cons] at ih'
    simp only [encP, T, Term.list_cons, List.map_cons, «enc/2»]
    by_cases h : m = p.2
    · subst h
      rw [show Erlang.erlang.«=:=/2» p.2 p.2 = Except.ok Term.true from by simpa using ceq cm cp2]
      simp [Lynx.Except.guard, hit, swapP, List.find?_cons, encT, Term.true]
    · rw [show Erlang.erlang.«=:=/2» m p.2 = Except.ok Term.false from by
        simpa [h] using ceq cm cp2]
      have hh : hit m (swapP (p :: ps)) = hit m (swapP ps) := by
        simp [hit, swapP, List.find?_cons, h]
      simp [Lynx.Except.guard, hh, encT, ih', Term.false]
noncomputable def encsL (ps : List (Term × Term)) : List Term → Option (List Term)
  | [] => some []
  | m :: ms =>
    match hit m (swapP ps) with
    | none => none
    | some p => (encsL ps ms).map (fun ls => p.2 :: ls)
theorem encs_bridge (ps : List (Term × Term)) (ms : List Term) (hd : Dom ps)
    (cms : ∀ m ∈ ms, Canonical m) :
    «encs/2» (encP ps) (T ms)
      = .ok (match encsL ps ms with
        | some ls => T ls
        | none => Term.atom "error") := by
  induction ms with
  | nil => simp [«encs/2», encP, T, encsL]
  | cons m ms ih =>
    have ih' := ih (fun q hq => cms q (List.mem_cons_of_mem _ hq))
    have cm'ps : ∀ q ∈ ps, Canonical q.2 := fun q hq => by
      obtain ⟨s, hs, -, -, -⟩ := hd q hq |>.2
      rw [hs]
      exact Canonical.atom s
    have hc := enc_gen ps m (cms m (by simp)) cm'ps
    simp only [encP, T, Term.list_cons, List.map_cons] at hc
    simp only [encP, T, Term.list_cons, «encs/2»]
    cases hh : hit m (swapP ps) with
    | none =>
      have e1 : encT ps m = Term.atom "nil" := by rw [encT, hh]
      rw [e1] at hc
      rw [show encsL ps (m :: ms) = none from by simp [encsL, hh]]
      simp [hc, e1]
    | some p =>
      have e1 : encT ps m = p.2 := by rw [encT, hh]
      rw [e1] at hc
      have hp2 : p.2 ≠ Term.atom "nil" := by
        obtain ⟨r, hr', heq⟩ := List.mem_map.mp (hit_spec (swapP ps) m p hh).1
        obtain ⟨n, hn⟩ := hd r hr' |>.1
        have hn2 : p.snd = Term.integer n := by rw [← heq]; exact hn
        exact fun e => by rw [hn2] at e; simp at e
      rw [show encsL ps (m :: ms) = Option.map (fun ls => p.2 :: ls) (encsL ps ms) from by
        simp [encsL, hh]]
      rw [hc]
      cases hL : encsL ps ms with
      | none =>
        simp only [hL, encP, T, Term.list_cons, List.map_cons] at ih'
        simp [ih', hp2]
      | some ls =>
        simp only [hL, encP, T, Term.list_cons, List.map_cons] at ih'
        rw [ih']
        cases ls with
        | nil => simp [Lynx.Term.list]
        | cons a as => simp [Lynx.Term.list]
theorem dec_attr_g (ps : List (Term × Term)) :
    Lynx.Term.getMapKeys [Term.atom "attribute"] (decLG ps) = [Term.atom "a"] := by
  simp [decLG, Lynx.Term.getMapKeys]
theorem dec_keys_g (ps : List (Term × Term)) :
    Lynx.Term.getMapKeys [Term.atom "__struct__", Term.atom "combinator", Term.atom "writes"] (decLG ps)
      = [Term.atom "Elixir.AshStrangler.Lens", Term.atom "decode",
         Term.cons (Term.tuple #[Term.atom "c", scG "a" (swapP ps)]) Term.nil] := by
  simp [decLG, Lynx.Term.getMapKeys]
theorem cmp_nil_l (op : String) (v : Term) :
    Elixir.AshStrangler.Eval.«compare/3» (Term.atom op) (Term.atom "nil") v
      = .ok (Term.atom "nil") := by
  simp [Elixir.AshStrangler.Eval.«compare/3»]
theorem cmp_nil_r (op : String) (v : Term) :
    Elixir.AshStrangler.Eval.«compare/3» (Term.atom op) v (Term.atom "nil")
      = .ok (Term.atom "nil") := by
  cases v with
  | atom s =>
    by_cases h : s = "nil"
    · simp only [Elixir.AshStrangler.Eval.«compare/3»]
      split <;> simp_all [h, reduceCtorEq]
    · simp only [Elixir.AshStrangler.Eval.«compare/3»]
      split <;> simp_all [h, reduceCtorEq]
  | _ => simp [Elixir.AshStrangler.Eval.«compare/3»]
theorem order_ii (k l : Int) :
    Elixir.AshStrangler.Eval.«order/2» (Term.integer k) (Term.integer l)
      = .ok (Term.atom (if k = l then "eq" else if k < l then "lt" else "gt")) := by
  simp [Elixir.AshStrangler.Eval.«order/2»,
    getMapKeys_nm _ (sc_nm (Or.inl ⟨k, rfl⟩)), getMapKeys_nm _ (sc_nm (Or.inl ⟨l, rfl⟩)),
    Erlang.erlang.«==/2_integers», Erlang.erlang.«</2_integers», Lynx.Except.guard,
    Except.tryWith, bind, Except.bind, Lynx.Except.andAlso, list_error_match, Term.true, Term.false]
  split
  · simp_all [Term.true, Term.false]
  · by_cases hlt : k < l
    · rw [if_pos hlt]
      simp_all [Lynx.Except.guard, Term.true]
    · rw [if_neg hlt]
      simp_all [Lynx.Except.guard, Term.false]
theorem cmp_ii_eq (k l : Int) :
    Elixir.AshStrangler.Eval.«compare/3» (Term.atom "==") (Term.integer k) (Term.integer l)
      = .ok (Term.atom (if k = l then "true" else "false")) := by
  have hk : Sc (Term.integer k) := Or.inl ⟨k, rfl⟩
  have hl : Sc (Term.integer l) := Or.inl ⟨l, rfl⟩
  obtain ⟨s, hs, hiff⟩ := order_nm (Term.integer k) (Term.integer l) (sc_nm hk) (sc_nm hl)
  have hiff2 : (s = "eq") ↔ (k = l) := by
    rw [hiff]
    simp [Erlang.erlang.«==/2_integers», Term.true]
  simp only [Elixir.AshStrangler.Eval.«compare/3», norm_int, bind, Except.bind]
  rw [hs]
  split
  · rename_i err heq
    exact absurd heq (by simp)
  · rename_i v heq
    by_cases h : k = l
    · have hvi : Term.atom s = v := by injection heq
      rw [← hvi]
      simp [h, hiff2.mpr h, Erlang.erlang.«==/2», eq2_atoms, Term.true]
    · have hvi : Term.atom s = v := by injection heq
      rw [← hvi]
      simp [hiff2, h, Erlang.erlang.«==/2», eq2_atoms, Term.false]
theorem cmp_aa_eq (s t : String) (h1 : s ≠ "nil") (h2 : s ≠ "true") (h3 : s ≠ "false")
    (ht1 : t ≠ "nil") (ht2 : t ≠ "true") (ht3 : t ≠ "false") :
    Elixir.AshStrangler.Eval.«compare/3» (Term.atom "==") (Term.atom s) (Term.atom t)
      = .ok (Term.atom (if s = t then "true" else "false")) := by
  have hns := norm_atom_str s h1 h2 h3
  have hnt := norm_atom_str t ht1 ht2 ht3
  have hsb1 : Sc (bitstring s.toUTF8 0 (Term.Bitstring.valid_aligned _)) :=
    Or.inr (Or.inr ⟨_, _, rfl⟩)
  have hsb2 : Sc (bitstring t.toUTF8 0 (Term.Bitstring.valid_aligned _)) :=
    Or.inr (Or.inr ⟨_, _, rfl⟩)
  obtain ⟨so, hso, hiff⟩ := order_nm _ _ (sc_nm hsb1) (sc_nm hsb2)
  have hb' : Erlang.erlang.«==/2» (bitstring s.toUTF8 0 (Term.Bitstring.valid_aligned _))
      (bitstring t.toUTF8 0 (Term.Bitstring.valid_aligned _))
      = .ok (Term.atom (if s.toUTF8 = t.toUTF8 then "true" else "false")) := by
    rw [eq2_bins s.toUTF8 t.toUTF8]
    split <;> rfl
  simp only [Elixir.AshStrangler.Eval.«compare/3», hns, hnt, bind, Except.bind]
  split
  · simp_all [reduceCtorEq, Term.true]
  · simp_all [reduceCtorEq, Term.false]
  · by_cases h : s = t
    · rw [if_pos h, hns, hnt]
      simp only [bind, Except.bind]
      rw [hso]
      split
      · simp_all [reduceCtorEq]
      · rename_i v heq
        injection heq with hv
        have hbeq : Erlang.erlang.«==/2» (bitstring s.toUTF8 0 (Term.Bitstring.valid_aligned _))
            (bitstring t.toUTF8 0 (Term.Bitstring.valid_aligned _)) = .ok Term.true := by
          rw [hb', if_pos (by rw [h] : s.toUTF8 = t.toUTF8)]
          rfl
        have hso2 : so = "eq" := hiff.mpr hbeq
        rw [← hv]
        simp [hso2, Erlang.erlang.«==/2», eq2_atoms, Term.true]
    · have hne : ¬ (s.toUTF8 = t.toUTF8) := fun hc => h (String.toByteArray_inj.mp hc)
      rw [if_neg h, hns, hnt]
      simp only [bind, Except.bind]
      rw [hso]
      split
      · simp_all [reduceCtorEq]
      · rename_i v heq
        injection heq with hv
        have hso2 : ¬ (so = "eq") := by
          have h2 := hb'
          rw [if_neg hne] at h2
          intro hc
          rw [hiff.mp hc] at h2
          exact absurd h2 (by simp [Term.false])
        rw [← hv]
        simp [hso2, Erlang.erlang.«==/2», eq2_atoms, Term.false]
theorem distinct_modern_gen (P : List (Term × Term)) (hp : ∀ p ∈ P, Sc p.1) :
    Elixir.AshStrangler.Translate.Backward.«distinct_modern?/1» (encP P)
      = .ok (boolT (decide (P.map Prod.fst).Nodup)) := by
  induction P with
  | nil => simp [Elixir.AshStrangler.Translate.Backward.«distinct_modern?/1», encP,
      boolT, Term.true, T]
  | cons p P ih =>
    have hin : Elixir.AshStrangler.Translate.Backward.«distinct_modern?/1»
        (Term.list (List.map (fun q => Term.tuple #[q.fst, q.snd]) P))
        = .ok (boolT (decide (P.map Prod.fst).Nodup)) :=
      ih (fun q hq => hp q (List.mem_cons_of_mem _ hq))
    have hmi : Elixir.AshStrangler.Translate.Backward.«modern_in?/2»
        (Term.list (List.map (fun q => Term.tuple #[q.fst, q.snd]) P)) p.1
        = .ok (boolT (decide (p.1 ∈ P.map Prod.fst))) :=
      modern_in_gen P p.1 (hp p (by simp)) (fun q hq => hp q (by simp [hq]))
    simp only [Elixir.AshStrangler.Translate.Backward.«distinct_modern?/1»,
      hmi, hin, encP, List.map_cons, T, Term.list_cons, bind, Except.bind, Except.ok]
    by_cases h : p.1 ∈ P.map Prod.fst
    · simp [h, boolT, Term.true, Term.false, List.nodup_cons]
    · simp [h, boolT, Term.true, Term.false, List.nodup_cons]
theorem distinct_legacy_gen (P : List (Term × Term)) (hp : ∀ p ∈ P, Sc p.2) :
    Elixir.AshStrangler.Translate.Backward.«distinct_legacy?/1» (encP P)
      = .ok (boolT (decide (P.map Prod.snd).Nodup)) := by
  induction P with
  | nil => simp [Elixir.AshStrangler.Translate.Backward.«distinct_legacy?/1», encP,
      boolT, Term.true, T]
  | cons p P ih =>
    have hin : Elixir.AshStrangler.Translate.Backward.«distinct_legacy?/1»
        (Term.list (List.map (fun q => Term.tuple #[q.fst, q.snd]) P))
        = .ok (boolT (decide (P.map Prod.snd).Nodup)) :=
      ih (fun q hq => hp q (List.mem_cons_of_mem _ hq))
    have hli : Elixir.AshStrangler.Translate.Backward.«legacy_in?/2»
        (Term.list (List.map (fun q => Term.tuple #[q.fst, q.snd]) P)) p.2
        = .ok (boolT (decide (p.2 ∈ P.map Prod.snd))) :=
      legacy_in_gen P p.2 (hp p (by simp)) (fun q hq => hp q (by simp [hq]))
    simp only [Elixir.AshStrangler.Translate.Backward.«distinct_legacy?/1»,
      hli, hin, encP, List.map_cons, T, Term.list_cons, bind, Except.bind, Except.ok]
    by_cases h : p.2 ∈ P.map Prod.snd
    · simp [h, boolT, Term.true, Term.false, List.nodup_cons]
    · simp [h, boolT, Term.true, Term.false, List.nodup_cons]
theorem scG_args_keys (n : String) (ps : List (Term × Term)) :
    Lynx.Term.getMapKeys [Term.atom "args"] (scG n ps)
      = [Term.cons (refT n) (Term.cons (encP ps)
          (Term.cons (Term.atom "none") Term.nil))] := by
  simp [scG, Lynx.Term.getMapKeys, refT]
abbrev ctxN (v : Term) : Term := Term.map
  [(Term.atom "ref", Term.function Bool.false "Elixir.AshStrangler.Eval" "-put/3-fun-0-" 1 #[Term.map [(Term.atom "a", v)]]),
   (Term.atom "now", Term.atom "nil"), (Term.atom "prior", Term.atom "nil")]
theorem ref_aN (d : Nat) (v : Term) (hv : Plain v) :
    Elixir.AshStrangler.Eval.«eval/2» (DT (d + 2)) (refT "a") (ctxN v) = .ok v := by
  rw [show d + 2 = (d + 1) + 1 from rfl, eval_succ_s]
  simp [Elixir.AshStrangler.Eval.«eval/2», Lynx.Dispatcher.step, Lynx.Term.getMapKeys, refT, Elixir.AshStrangler.Eval.«-put/3-fun-0-/2», Lynx.Dispatcher.lookup, Lynx.Dispatcher.find,
    fetch_plain _ "a" v hv, Lynx.Term.mapLookup]
theorem put_nil_gen (d : Nat) (ps : List (Term × Term)) (v : Term) (hv : Sc v)
    (hl : ∀ p ∈ swapP ps, Lit p.1)
    (hr : ∀ p ∈ swapP ps, Lit p.2)
    (hc : ∀ p ∈ swapP ps, ∃ s : String, Elixir.AshStrangler.Eval.«compare/3» (Term.atom "==") v p.1 = .ok (Term.atom s) ∧
        (s = "true" ∨ s = "false" ∨ s = "nil") ∧ (s = "true" ↔ v = p.1)) :
    Elixir.AshStrangler.Eval.«put/3» (DT (d + 14)) (decLG ps) (Term.map [(Term.atom "a", v)])
        (Term.list [Term.tuple #[Term.atom "now", Term.atom "nil"]])
      = .ok (Term.tuple #[Term.atom "ok", Term.list [Term.tuple #[Term.atom "c",
          match hit v (swapP ps) with | some p => p.2 | none => Term.atom "nil"]]]) := by
  have hp := plain_of_sc hv
  have hcase := eval_case_gen (d + 10) "a" (swapP ps) (ctxN v) v (ref_aN (d + 10) v hp) hl hr hc
  simp (config := {maxSteps := 600000}) [decLG, Elixir.AshStrangler.Eval.«put/3», Elixir.Keyword.«get_lazy/3», Elixir.AshStrangler.Eval.«context/2», Elixir.AshStrangler.Eval.«-put/3-fun-0-/2», Elixir.AshStrangler.Eval.«-put/3-fun-1-/2», Elixir.Keyword.«get/2», Elixir.Keyword.«get/3», Lynx.Term.mapLookup, Lynx.Term.mapPut, Lynx.Term.getMapKeys, Lynx.Dispatcher.step, Lynx.Dispatcher.lookup, Lynx.Dispatcher.find, Erlang.erlang.«is_function/2», Erlang.erlang.«is_list/1», Erlang.lists.«keyfind/3», Lynx.Except.tryWith_ok, Elixir.Enum.«map/2», Elixir.Enum.«-map/2-lists^map/1-/2», Erlang.maps.«put/3»]
  rw [show d + 13 = d + 10 + 3 from rfl, hcase]
  simp [Term.list]
theorem encode_all_enc (d : Nat) (ps : List (Term × Term)) (ms : List Term)
    (hd : Dom ps) (hsc : ∀ m ∈ ms, ∃ s : String, m = Term.atom s ∧ s ≠ "nil" ∧ s ≠ "true" ∧ s ≠ "false") :
    Elixir.AshStrangler.Translate.Backward.«encode_all/3» (DT (d + 14)) (decLG ps) (Term.atom "c") (T ms)
      = .ok (match encsL ps ms with
        | some ls => Term.tuple #[Term.atom "ok", T ls]
        | none => Term.atom "error") := by
  have hl : ∀ q ∈ swapP ps, Lit q.1 := by
    intro q hq
    obtain ⟨r, hr', heq⟩ := List.mem_map.mp hq
    obtain ⟨s, hs, -, -, -⟩ := hd r hr' |>.2
    refine lit_of_sc (Or.inr (Or.inl ⟨s, ?_⟩))
    have h1 : q.1 = r.2 := heq.symm ▸ rfl
    rw [h1]
    exact hs
  have hr : ∀ q ∈ swapP ps, Lit q.2 := by
    intro q hq
    obtain ⟨r, hr', heq⟩ := List.mem_map.mp hq
    obtain ⟨n, hn⟩ := hd r hr' |>.1
    refine lit_of_sc (Or.inl ⟨n, ?_⟩)
    have h1 : q.2 = r.1 := heq.symm ▸ rfl
    rw [h1]
    exact hn
  induction ms with
  | nil => simp [Elixir.AshStrangler.Translate.Backward.«encode_all/3», encsL, T]
  | cons m ms ih =>
    have hvm : Sc m := by
      obtain ⟨t, ht, -, -, -⟩ := hsc m (by simp)
      exact Or.inr (Or.inl ⟨t, ht⟩)
    have hmnil : m ≠ Term.atom "nil" := by
      obtain ⟨t, ht, h1, -, -⟩ := hsc m (by simp)
      intro e
      have h2 : Term.atom t = Term.atom "nil" := ht.symm.trans e
      simp at h2
      exact h1 h2
    have hcq : ∀ q ∈ swapP ps, ∃ s : String, Elixir.AshStrangler.Eval.«compare/3» (Term.atom "==") m q.1 = .ok (Term.atom s) ∧
        (s = "true" ∨ s = "false" ∨ s = "nil") ∧ (s = "true" ↔ m = q.1) := by
      intro q hq
      obtain ⟨r, hr', heq⟩ := List.mem_map.mp hq
      obtain ⟨s, hs, hsnil, -, -⟩ := hd r hr' |>.2
      obtain ⟨t, ht, -, -, -⟩ := hsc m (by simp)
      have hq1 : q.fst = r.snd := heq ▸ rfl
      have hx : Sc m := Or.inr (Or.inl ⟨t, ht⟩)
      have hk : Sc r.snd := Or.inr (Or.inl ⟨s, hs⟩)
      have hkn : r.snd ≠ Term.atom "nil" := by
        intro h
        rw [hs] at h
        exact hsnil (Term.atom.inj h)
      obtain ⟨s0, h0, h1c, h2c⟩ := cmp_gen m r.snd hx hk hkn
        (Or.inr ⟨hmnil, Or.inr (Or.inl ⟨t, s, ht, hs⟩)⟩)
      refine ⟨s0, ?_, h1c, ?_⟩
      · rw [hq1]; exact h0
      · rw [hq1]; exact h2c
    have ih' := ih (fun q hq => hsc q (List.mem_cons_of_mem _ hq))
    have hp := put_nil_gen d ps m hvm hl hr hcq
    cases hh : hit m (swapP ps) with
    | none =>
      rw [hh] at hp
      simp at hp
      rw [show encsL ps (m :: ms) = none from by simp [encsL, hh]]
      simp (config := {maxSteps := 600000}) [Elixir.AshStrangler.Translate.Backward.«encode_all/3»,
        Elixir.AshStrangler.Translate.Backward.«rewritable?/3»,
        Elixir.AshStrangler.Translate.Backward.«distinct_modern?/1»,
        Elixir.AshStrangler.Translate.Backward.«modern_in?/2»,
        Elixir.AshStrangler.Translate.Backward.«distinct_legacy?/1»,
        Elixir.AshStrangler.Translate.Backward.«legacy_in?/2»,
        dec_attr_g, dec_keys_g, put_nil_gen, ih', hp, hmnil, T,
        Lynx.Except.guard, Erlang.erlang.«==/2», Lynx.Term.isMember, Lynx.Term.list,
        Erlang.erlang.«=:=/2», Erlang.erlang.«/=/2», Erlang.erlang.«=/=/2», Lynx.Term.mapPutAll, Lynx.Term.mapPut,
        Lynx.Term.mapLookup, Erlang.erlang.«and/2»,
        ceq (Canonical.atom "c") (Canonical.atom "c"), Term.true, Term.false]
    | some q =>
      rw [hh] at hp
      simp at hp
      have hq2 : q.2 ≠ Term.atom "nil" := by
        obtain ⟨r, hr', heq⟩ := List.mem_map.mp (hit_spec (swapP ps) m q hh).1
        obtain ⟨n, hn⟩ := hd r hr' |>.1
        have hn2 : q.snd = Term.integer n := by rw [← heq]; exact hn
        exact fun e => by rw [hn2] at e; simp at e
      rw [show encsL ps (m :: ms) = Option.map (fun ls => q.2 :: ls) (encsL ps ms) from by
        simp [encsL, hh]]
      cases hL : encsL ps ms with
      | none =>
        rw [hL] at ih'
        simp (config := {maxSteps := 600000}) [Elixir.AshStrangler.Translate.Backward.«encode_all/3»,
          Elixir.AshStrangler.Translate.Backward.«rewritable?/3»,
          Elixir.AshStrangler.Translate.Backward.«distinct_modern?/1»,
          Elixir.AshStrangler.Translate.Backward.«modern_in?/2»,
          Elixir.AshStrangler.Translate.Backward.«distinct_legacy?/1»,
          Elixir.AshStrangler.Translate.Backward.«legacy_in?/2»,
          dec_attr_g, dec_keys_g, put_nil_gen, ih', hp, hmnil, hq2, T,
          Lynx.Except.guard, Erlang.erlang.«==/2», Lynx.Term.isMember, Lynx.Term.list,
          Erlang.erlang.«=:=/2», Erlang.erlang.«/=/2», Erlang.erlang.«=/=/2», Lynx.Term.mapPutAll, Lynx.Term.mapPut,
          Lynx.Term.mapLookup, Erlang.erlang.«and/2»,
          ceq (Canonical.atom "c") (Canonical.atom "c"), Term.true, Term.false]
      | some ls =>
        rw [hL] at ih'
        simp (config := {maxSteps := 600000}) [Elixir.AshStrangler.Translate.Backward.«encode_all/3»,
          Elixir.AshStrangler.Translate.Backward.«rewritable?/3»,
          Elixir.AshStrangler.Translate.Backward.«distinct_modern?/1»,
          Elixir.AshStrangler.Translate.Backward.«modern_in?/2»,
          Elixir.AshStrangler.Translate.Backward.«distinct_legacy?/1»,
          Elixir.AshStrangler.Translate.Backward.«legacy_in?/2»,
          dec_attr_g, dec_keys_g, put_nil_gen, ih', hp, hmnil, hq2, T,
          Lynx.Except.guard, Erlang.erlang.«==/2», Lynx.Term.isMember, Lynx.Term.list,
          Erlang.erlang.«=:=/2», Erlang.erlang.«/=/2», Erlang.erlang.«=/=/2», Lynx.Term.mapPutAll, Lynx.Term.mapPut,
          Lynx.Term.mapLookup, Erlang.erlang.«and/2», Lynx.Term.list]

theorem plan_ne_gen (d : Nat) (ps : List (Term × Term)) (m : Term)
    (hd : Dom ps)
    (hsc : ∃ s : String, m = Term.atom s ∧ s ≠ "nil" ∧ s ≠ "true" ∧ s ≠ "false")
    (hnl : Erlang.erlang.«is_list/1» m = .ok (Term.atom "false"))
    (cp : ∀ p ∈ ps, Canonical p.2)
    (cs1 : ∀ p ∈ ps, Sc p.1) (cs2 : ∀ p ∈ ps, Sc p.2) :
    Elixir.AshStrangler.Translate.Backward.«plan/3»
        (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 14)) (decLG ps)
        (Term.atom "!=") m
      = .ok (Term.atom "error") := by
  simp (config := {maxSteps := 600000}) [Elixir.AshStrangler.Translate.Backward.«plan/3»,
    dec_keys_g, dec_attr_g,
    Elixir.AshStrangler.Translate.Backward.«rewritable?/3»,
    encP, T, Term.list_cons, List.map_cons, bind, Except.bind, Except.ok,
    Lynx.Except.guard, Lynx.Except.tryWith_ok, Erlang.erlang.«and/2»,
    andAlso_true_b, eq2_atoms, boolT, Term.true, Term.false,
    Lynx.Term.isMember, Lynx.Term.equalExact, scG_args_keys]

theorem is_list_T (ms : List Term) :
    Erlang.erlang.«is_list/1» (Term.list ms) = .ok (Term.atom "true") := by
  cases ms with
  | nil => simp [Erlang.erlang.«is_list/1»]
  | cons m ms' => simp [Erlang.erlang.«is_list/1»]

theorem plan_in_list (d : Nat) (ps : List (Term × Term)) (ms : List Term)
    (hd : Dom ps)
    (hsc : ∀ m ∈ ms, ∃ s : String, m = Term.atom s ∧ s ≠ "nil" ∧ s ≠ "true" ∧ s ≠ "false")
    (cs1 : ∀ p ∈ ps, Sc p.1) (cs2 : ∀ p ∈ ps, Sc p.2) :
    Elixir.AshStrangler.Translate.Backward.«plan/3»
        (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 14)) (decLG ps)
        (Term.atom "in") (T ms)
      = .ok (if (ps.map Prod.snd).Nodup ∧ (ps.map Prod.fst).Nodup then
          match encsL ps ms with
          | some ls => Term.tuple #[Term.atom "ok", Term.atom "c", T ls]
          | none => Term.atom "error"
        else Term.atom "error") := by
  have hdm : Elixir.AshStrangler.Translate.Backward.«distinct_modern?/1»
      (encP (swapP ps)) = .ok (boolT (decide (ps.map Prod.snd).Nodup)) := by
    rw [distinct_modern_gen (swapP ps) (fun q hq => by
      simp only [swapP, List.mem_map] at hq
      obtain ⟨p, hp, rfl⟩ := hq
      exact cs2 p hp)]
    simp [swapP, List.map_map, Function.comp_apply]
    exact rfl
  have hdl : Elixir.AshStrangler.Translate.Backward.«distinct_legacy?/1»
      (encP (swapP ps)) = .ok (boolT (decide (ps.map Prod.fst).Nodup)) := by
    rw [distinct_legacy_gen (swapP ps) (fun q hq => by
      simp only [swapP, List.mem_map] at hq
      obtain ⟨p, hp, rfl⟩ := hq
      exact cs1 p hp)]
    simp [swapP, List.map_map, Function.comp_apply]
    exact rfl
  simp only [encP, T] at hdm hdl
  simp (config := {maxSteps := 600000}) [Elixir.AshStrangler.Translate.Backward.«plan/3»,
    dec_keys_g, dec_attr_g,
    Elixir.AshStrangler.Translate.Backward.«rewritable?/3», hdm, hdl,
    encP, T, Term.list_cons, List.map_cons, bind, Except.bind, Except.ok,
    Lynx.Except.guard, Lynx.Except.tryWith_ok, Erlang.erlang.«and/2»,
    andAlso_true_b, eq2_atoms, boolT, Term.true, Term.false,
    Lynx.Term.isMember, Lynx.Term.equalExact, scG_args_keys]
  by_cases h1 : (ps.map Prod.snd).Nodup
  · by_cases h2 : (ps.map Prod.fst).Nodup
    · have hea : Elixir.AshStrangler.Translate.Backward.«encode_all/3»
          (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 14)) (decLG ps)
          (Term.atom "c") (Term.list ms)
        = .ok (match encsL ps ms with
          | some ls => Term.tuple #[Term.atom "ok", T ls]
          | none => Term.atom "error") :=
        encode_all_enc d ps ms hd hsc
      rw [hea]
      simp [T, h1, h2, Term.true, Term.false]
      cases h : encsL ps ms with
      | none => simp [h, T, h1, h2, Term.true, Term.false]
      | some ls => simp [h, T, h1, h2, Term.true, Term.false]
    · simp [h1, h2, Term.true, Term.false]
  · simp [h1, Term.true, Term.false]

theorem plan_eq_gen (d : Nat) (ps : List (Term × Term)) (m : Term)
    (hd : Dom ps)
    (hsc : ∃ s : String, m = Term.atom s ∧ s ≠ "nil" ∧ s ≠ "true" ∧ s ≠ "false")
    (hnl : Erlang.erlang.«is_list/1» m = .ok (Term.atom "false"))
    (cp : ∀ p ∈ ps, Canonical p.2)
    (cs1 : ∀ p ∈ ps, Sc p.1) (cs2 : ∀ p ∈ ps, Sc p.2) :
    Elixir.AshStrangler.Translate.Backward.«plan/3»
        (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 14)) (decLG ps)
        (Term.atom "==") m
      = .ok (if (ps.map Prod.snd).Nodup ∧ (ps.map Prod.fst).Nodup then
          if encT ps m = Term.atom "nil" then Term.atom "error"
          else Term.tuple #[Term.atom "ok", Term.atom "c", encT ps m]
        else Term.atom "error") := by
  have hdm : Elixir.AshStrangler.Translate.Backward.«distinct_modern?/1»
      (encP (swapP ps)) = .ok (boolT (decide (ps.map Prod.snd).Nodup)) := by
    rw [distinct_modern_gen (swapP ps) (fun q hq => by
      simp only [swapP, List.mem_map] at hq
      obtain ⟨p, hp, rfl⟩ := hq
      exact cs2 p hp)]
    simp only [swapP, List.map_map, Function.comp_apply]
    exact rfl
  have hdl : Elixir.AshStrangler.Translate.Backward.«distinct_legacy?/1»
      (encP (swapP ps)) = .ok (boolT (decide (ps.map Prod.fst).Nodup)) := by
    rw [distinct_legacy_gen (swapP ps) (fun q hq => by
      simp only [swapP, List.mem_map] at hq
      obtain ⟨p, hp, rfl⟩ := hq
      exact cs1 p hp)]
    simp only [swapP, List.map_map, Function.comp_apply]
    exact rfl
  simp only [encP, T] at hdm hdl
  simp (config := {maxSteps := 600000}) [Elixir.AshStrangler.Translate.Backward.«plan/3»,
    dec_keys_g, dec_attr_g,
    Elixir.AshStrangler.Translate.Backward.«rewritable?/3», hdm, hdl,
    encP, T, Term.list_cons, List.map_cons, bind, Except.bind, Except.ok,
    Lynx.Except.guard, Lynx.Except.tryWith_ok, Erlang.erlang.«and/2»,
    andAlso_true_b, eq2_atoms, boolT, Term.true, Term.false,
    Lynx.Term.isMember, Lynx.Term.equalExact, scG_args_keys]
  simp only [hnl, Lynx.Except.tryWith_ok, Except.ok, bind, Except.bind]
  by_cases h1 : (ps.map Prod.snd).Nodup
  · by_cases h2 : (ps.map Prod.fst).Nodup
    · have hea : Elixir.AshStrangler.Translate.Backward.«encode_all/3»
          (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 14)) (decLG ps)
          (Term.atom "c") (Term.list [m])
        = .ok (match encsL ps [m] with
          | some ls => Term.tuple #[Term.atom "ok", T ls]
          | none => Term.atom "error") :=
        encode_all_enc d ps [m] hd (by
          intro q hq
          have hq' : q = m := by simpa using hq
          subst hq'
          simpa using hsc)
      rw [hea]
      cases hh : hit m (swapP ps) with
      | none => simp [encT, encsL, hh, T, Term.true, Term.false, h1, h2]
      | some q =>
        have hq2 : q.2 ≠ Term.atom "nil" := by
          have hmem : q ∈ swapP ps :=
            List.mem_of_find?_eq_some (by simpa [hit] using hh)
          obtain ⟨r, hr, heq⟩ := List.mem_map.mp hmem
          obtain ⟨n, hn⟩ := hd r hr |>.1
          intro hnil
          have hi : q.2 = Term.integer n := by rw [← heq]; exact hn
          rw [hnil] at hi
          simp at hi
        simp [encT, encsL, hh, T, Term.true, Term.false, h1, h2, hq2]
    · simp [h1, h2, Term.true, Term.false]
  · simp [h1, Term.true, Term.false]




theorem pure_ok (x : Term) :
    ((pure x : Except Lynx.Exception Term) : Except Lynx.Exception Term) = Except.ok x := rfl

theorem bind_ok {f : Term → Except Lynx.Exception Term} (x : Term) :
    (do let v ← (pure x : Except Lynx.Exception Term); f v) = f x := rfl

theorem eqeq_self (a : Term) : Erlang.erlang.«=:=/2» a a = .ok Term.true := by
  simp [Erlang.erlang.«=:=/2», Lynx.Term.equalExact_eq_decide, Term.equal_eq_decide, Term.true]

set_option pp.fullNames true in
theorem atom_arm_helper (a : String) (hne : a ≠ "true") :
    ((match Term.atom a with
     | Lynx.Term.atom "true" => Except.ok (Lynx.Term.atom "error")
     | x => Except.ok x) : Except Lynx.Exception Lynx.Term) = Except.ok (Term.atom a) := by
  split
  · next hae =>
    simp [Term.atom.injEq] at hae
    exact absurd hae hne
  · rfl

theorem plan_eq_spec (ps : List (Term × Term)) (m : Term)
    (hd : Dom ps)
    (hsc : ∃ s : String, m = Term.atom s ∧ s ≠ "nil" ∧ s ≠ "true" ∧ s ≠ "false")
    (cs1 : ∀ p ∈ ps, Sc p.1) (cs2 : ∀ p ∈ ps, Sc p.2) :
    «plan_eq/2» (encP ps) m
      = .ok (if (List.map Prod.snd ps).Nodup ∧ (List.map Prod.fst ps).Nodup then
          if encT ps m = Term.atom "nil" then Term.atom "error"
          else Term.tuple #[Term.atom "ok", Term.atom "c", encT ps m]
        else Term.atom "error") := by
  have hcm : Canonical m := by
    obtain ⟨s, hs, -, -, -⟩ := hsc
    rw [hs]
    exact Canonical.atom s
  have hd1 : «distinct?/1» (T (keysL ps)) = .ok (boolT (decide (keysL ps).Nodup)) :=
    distinct_gen (fun x hx => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
      exact cs1 p hp)
  have hd2 : «distinct?/1» (T (modsL ps)) = .ok (boolT (decide (modsL ps).Nodup)) :=
    distinct_gen (fun x hx => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
      exact cs2 p hp)
  have hcp : ∀ p ∈ ps, Canonical p.2 := fun p hp => by
    obtain ⟨s', hs', -, -, -⟩ := (hd p hp).2
    rw [hs']
    exact Canonical.atom s'
  have henc : «enc/2» (encP ps) m = .ok (encT ps m) := enc_gen ps m hcm hcp
  by_cases h1 : (List.map Prod.snd ps).Nodup
  · by_cases h2 : (List.map Prod.fst ps).Nodup
    · have hd1c : «distinct?/1» (T (keysL ps)) = .ok (Term.atom "true") := by
        rw [hd1]; simp [h2, keysL, boolT]
      have hd2c : «distinct?/1» (T (modsL ps)) = .ok (Term.atom "true") := by
        rw [hd2]; simp [h1, modsL, boolT]
      simp (config := {maxSteps := 600000}) [«plan_eq/2», legs_bridge, mods_bridge, hd1c, hd2c,
        keysL, modsL, henc, Lynx.Except.guard, Lynx.Term.isMember, eq2_atoms,
        bind_ok, bind, Except.bind, Lynx.Except.andAlso, list_error_match, Term.true, Term.false]
      cases hx : encT ps m <;> split <;>
        simp_all [hx, keysL, modsL, henc, eq2_atoms, bind_ok, bind, Except.bind,
          Term.true, Term.false]
      all_goals
        (subst_vars;
          simp [eq2_atoms, bind_ok, bind, Except.bind, Term.true, Term.false])
      split <;> split <;> simp_all [eq2_atoms, bind_ok, bind, Except.bind, Term.true, Term.false]
    · have hd1c : «distinct?/1» (T (keysL ps)) = .ok (Term.atom "false") := by
        rw [hd1]; simp [h2, keysL, boolT]
      have hd2c : «distinct?/1» (T (modsL ps)) = .ok (Term.atom "true") := by
        rw [hd2]; simp [h1, modsL, boolT]
      simp (config := {maxSteps := 600000}) [«plan_eq/2», legs_bridge, mods_bridge, hd1c, hd2c,
        keysL, modsL, henc, Lynx.Except.guard, Lynx.Term.isMember, eq2_atoms,
        bind_ok, bind, Except.bind, Lynx.Except.andAlso, list_error_match, Term.true, Term.false]
      cases hx : encT ps m <;> split <;>
        simp_all [hx, keysL, modsL, henc, eq2_atoms, bind_ok, bind, Except.bind,
          Term.true, Term.false]
  · by_cases h2' : (List.map (fun x => x.fst) ps).Nodup
    · have hd2c : «distinct?/1» (T (List.map (fun x => x.snd) ps)) = .ok (Term.atom "false") := by
        rw [show «distinct?/1» (T (List.map (fun x => x.snd) ps)) = «distinct?/1» (T (modsL ps)) from rfl,
          hd2]
        have h1'' : (modsL ps).Nodup = False := propext ⟨fun h => h1 h, fun hf => False.elim hf⟩
        simp [h1'', boolT]
      have hd2c' : «distinct?/1» (T (modsL ps)) = .ok (Term.atom "false") := hd2c
      have hd1c : «distinct?/1» (T (List.map (fun x => x.fst) ps)) = .ok (Term.atom "true") := by
        rw [show «distinct?/1» (T (List.map (fun x => x.fst) ps)) = «distinct?/1» (T (keysL ps)) from rfl,
          hd1]
        have h2'' : (keysL ps).Nodup = True := propext ⟨fun _ => trivial, fun _ => h2'⟩
        simp [h2'', boolT]
      simp (config := {maxSteps := 600000}) [«plan_eq/2», legs_bridge, mods_bridge, hd1c, hd2c,
        hd2c', keysL, modsL, henc, Lynx.Except.guard, Lynx.Term.isMember, eq2_atoms, bind_ok, bind,
        Except.bind, Lynx.Except.andAlso, list_error_match, Term.true, Term.false]
      exact fun ha _ => absurd ha h1
    · have hd2c : «distinct?/1» (T (List.map (fun x => x.snd) ps)) = .ok (Term.atom "false") := by
        rw [show «distinct?/1» (T (List.map (fun x => x.snd) ps)) = «distinct?/1» (T (modsL ps)) from rfl,
          hd2]
        have h1'' : (modsL ps).Nodup = False := propext ⟨fun h => h1 h, fun hf => False.elim hf⟩
        simp [h1'', boolT]
      have hd2c' : «distinct?/1» (T (modsL ps)) = .ok (Term.atom "false") := hd2c
      have hd1c : «distinct?/1» (T (List.map (fun x => x.fst) ps)) = .ok (Term.atom "false") := by
        rw [show «distinct?/1» (T (List.map (fun x => x.fst) ps)) = «distinct?/1» (T (keysL ps)) from rfl,
          hd1]
        have h2'' : (keysL ps).Nodup = False := propext ⟨fun h => h2' h, fun hf => False.elim hf⟩
        simp [h2'', boolT]
      simp (config := {maxSteps := 600000}) [«plan_eq/2», legs_bridge, mods_bridge, hd1c, hd2c,
        hd2c', keysL, modsL, henc, Lynx.Except.guard, Lynx.Term.isMember, eq2_atoms, bind_ok, bind,
        Except.bind, Lynx.Except.andAlso, list_error_match, Term.true, Term.false]
      exact fun ha _ => absurd ha h1

theorem decode_plan_encodes_law (t m ms : Term)
    (requires : «decode_plan_encodes:requires/3» t m ms = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «decode_plan_encodes:ensures/3» Erlang.program.fun_table depth t m ms
        = .ok Term.true := by
  rw [show «decode_plan_encodes:requires/3» t m ms
      = Lynx.Except.andAlso (Lynx.Except.andAlso («table?/1» t) («mod?/1» m) Bool.true)
        («mods?/1» ms) Bool.true from rfl] at requires
  obtain ⟨h12, hmods⟩ := andAlso_true_b Bool.true
    (Lynx.Except.andAlso («table?/1» t) («mod?/1» m) Bool.true) («mods?/1» ms) requires
  obtain ⟨htable, hmod⟩ := andAlso_true_b Bool.true («table?/1» t) («mod?/1» m) h12
  obtain ⟨ps, rfl, hdom⟩ := table_of_dom t htable
  obtain ⟨s, hsm, hs1, hs2, hs3⟩ := mod_atom (x := m) hmod
  obtain ⟨ls, rfl, hls⟩ := mods_of_dom ms hmods
  refine ⟨14, fun depth hd14 => ?_⟩
  obtain ⟨dm, rfl⟩ : ∃ dm, depth = dm + 14 := ⟨depth - 14, by omega⟩
  have hcs1 : ∀ p ∈ ps, Sc p.1 := fun p hp => by
    obtain ⟨n, hn⟩ := hdom p hp |>.1
    exact Or.inl ⟨n, hn⟩
  have hcs2 : ∀ p ∈ ps, Sc p.2 := fun p hp => by
    obtain ⟨s', hs', -, -, -⟩ := hdom p hp |>.2
    exact Or.inr (Or.inl ⟨s', hs'⟩)
  have hcp : ∀ p ∈ ps, Canonical p.2 := fun p hp => by
    obtain ⟨s', hs', -, -, -⟩ := hdom p hp |>.2
    rw [hs']
    exact Canonical.atom s'
  have hsc : ∃ s' : String, m = Term.atom s' ∧ s' ≠ "nil" ∧ s' ≠ "true" ∧ s' ≠ "false" :=
    ⟨s, hsm, hs1, hs2, hs3⟩
  have hhsc : ∀ q ∈ ls, ∃ s' : String, q = Term.atom s' ∧ s' ≠ "nil" ∧ s' ≠ "true" ∧
      s' ≠ "false" := hls
  have hnl : Erlang.erlang.«is_list/1» m = .ok (Term.atom "false") := by
    rw [hsm]
    simp [Erlang.erlang.«is_list/1»]
  have hlens : Lens.«decode_lens/2» (DT (dm + 14))
      (Term.map [(Term.atom "__struct__", Term.atom "Elixir.AshStrangler.Decode"),
        (Term.atom "__spark_metadata__", Term.atom "nil"), (Term.atom "because", Term.atom "nil"),
        (Term.atom "read_only?", Term.atom "false"), (Term.atom "attribute", Term.atom "a"),
        (Term.atom "from", Term.atom "c"), (Term.atom "values", encP ps)])
      (encP ps) = .ok (decLG ps) := lens_bridge (dm + 2) ps
  simp only [Lynx.apply, «decode_plan_encodes:ensures/3», «lens/1», decEntryG,
    pure_ok, bind_ok, bind, Except.bind]
  rw [hlens] <;> simp only [bind_ok, bind, Except.bind]
  have hcm : Canonical m := by
    rw [hsm]
    exact Canonical.atom s
  have hd1 : «distinct?/1» (T (List.map (fun x => x.fst) ps))
      = .ok (boolT (decide (List.map (fun x => x.fst) ps).Nodup)) :=
    distinct_gen (fun x hx => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
      exact hcs1 p hp)
  have hd2 : «distinct?/1» (T (List.map (fun x => x.snd) ps))
      = .ok (boolT (decide (List.map (fun x => x.snd) ps).Nodup)) :=
    distinct_gen (fun x hx => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
      exact hcs2 p hp)
  have henc : «enc/2» (encP ps) m = .ok (encT ps m) := enc_gen ps m hcm hcp
  have hcms : ∀ q ∈ ls, Canonical q := fun q hq => by
    obtain ⟨s', hs', -, -, -⟩ := hls q hq
    rw [hs']
    exact Canonical.atom s'
  have hxT : encT ps m = Term.atom "nil" ∨ ∃ n : Int, encT ps m = Term.integer n :=
    encT_dom ps m hdom
  by_cases h1 : (List.map Prod.snd ps).Nodup
  · by_cases h2 : (List.map Prod.fst ps).Nodup
    · simp (config := {maxSteps := 600000}) [h1, h2,
        plan_eq_gen dm ps m hdom hsc hnl hcp hcs1 hcs2,
        plan_ne_gen dm ps m hdom hsc hnl hcp hcs1 hcs2,
        plan_in_list dm ps ls hdom hhsc hcs1 hcs2,
        «plan_eq/2», «plan_in/2», legs_bridge, mods_bridge, encs_bridge, keysL, modsL, hd1, hd2, henc,
        boolT, eq2_atoms, eqeq_self, bind_ok, pure_ok, bind, Except.bind, Lynx.Except.andAlso,
        Term.true, Term.false]
      cases hx2 : encsL ps ls with
      | none =>
        simp [hx2, h1, h2, encs_bridge ps ls hdom hcms, T, boolT, eq2_atoms, eqeq_self,
          bind_ok, bind, Except.bind, Term.true, Term.false]
        cases hx : encT ps m <;>
          simp [hx, hx2, h1, h2, encs_bridge ps ls hdom hcms, boolT, eq2_atoms,
            eqeq_self, bind_ok, bind, Except.bind, Lynx.Except.andAlso, list_error_match, Term.true, Term.false] <;>
          split <;>
            simp_all [hx, hx2, h1, h2, encs_bridge ps ls hdom hcms, boolT, eq2_atoms,
              eqeq_self, bind_ok, bind, Except.bind, Lynx.Except.andAlso, list_error_match, Term.true, Term.false] <;>
          (try (split <;>
            simp_all [hx, hx2, h1, h2, encs_bridge ps ls hdom hcms, boolT, eq2_atoms,
              eqeq_self, bind_ok, bind, Except.bind, Lynx.Except.andAlso, list_error_match, Term.true, Term.false]))
      | some val =>
        cases val with
        | nil =>
          simp [hx2, h1, h2, encs_bridge ps ls hdom hcms, T, boolT, eq2_atoms, eqeq_self,
          bind_ok, bind, Except.bind, Term.true, Term.false]
          cases hx : encT ps m <;>
          simp [hx, hx2, h1, h2, encs_bridge ps ls hdom hcms, boolT, eq2_atoms,
            eqeq_self, bind_ok, bind, Except.bind, Lynx.Except.andAlso, list_error_match, Term.true, Term.false] <;>
          split <;>
            simp_all [hx, hx2, h1, h2, encs_bridge ps ls hdom hcms, boolT, eq2_atoms,
              eqeq_self, bind_ok, bind, Except.bind, Lynx.Except.andAlso, list_error_match, Term.true, Term.false] <;>
          (try (split <;>
            simp_all [hx, hx2, h1, h2, encs_bridge ps ls hdom hcms, boolT, eq2_atoms,
              eqeq_self, bind_ok, bind, Except.bind, Lynx.Except.andAlso, list_error_match, Term.true, Term.false]))
        | cons hd tl =>
          simp [hx2, h1, h2, encs_bridge ps ls hdom hcms, T, boolT, eq2_atoms, eqeq_self,
          bind_ok, bind, Except.bind, Term.true, Term.false]
          cases hx : encT ps m <;>
          simp [hx, hx2, h1, h2, encs_bridge ps ls hdom hcms, boolT, eq2_atoms,
            eqeq_self, bind_ok, bind, Except.bind, Lynx.Except.andAlso, list_error_match, Term.true, Term.false] <;>
          split <;>
            simp_all [hx, hx2, h1, h2, encs_bridge ps ls hdom hcms, boolT, eq2_atoms,
              eqeq_self, bind_ok, bind, Except.bind, Lynx.Except.andAlso, list_error_match, Term.true, Term.false] <;>
          (try (split <;>
            simp_all [hx, hx2, h1, h2, encs_bridge ps ls hdom hcms, boolT, eq2_atoms,
              eqeq_self, bind_ok, bind, Except.bind, Lynx.Except.andAlso, list_error_match, Term.true, Term.false]))
      all_goals (try (subst_vars; simp [eq2_atoms, bind_ok, bind, Except.bind, Term.atom.injEq, hs1, hs2, hs3, Term.true, Term.false]))
    · simp (config := {maxSteps := 600000}) [h1, h2,
        plan_eq_gen dm ps m hdom hsc hnl hcp hcs1 hcs2,
        plan_ne_gen dm ps m hdom hsc hnl hcp hcs1 hcs2,
        plan_in_list dm ps ls hdom hhsc hcs1 hcs2,
        «plan_eq/2», «plan_in/2», legs_bridge, mods_bridge, encs_bridge, keysL, modsL, hd1, hd2, henc,
        boolT, eq2_atoms, eqeq_self, bind_ok, pure_ok, bind, Except.bind, Lynx.Except.andAlso,
        Term.true, Term.false]
  · by_cases h2 : (List.map Prod.fst ps).Nodup
    · simp (config := {maxSteps := 600000}) [h1, h2,
        plan_eq_gen dm ps m hdom hsc hnl hcp hcs1 hcs2,
        plan_ne_gen dm ps m hdom hsc hnl hcp hcs1 hcs2,
        plan_in_list dm ps ls hdom hhsc hcs1 hcs2,
        «plan_eq/2», «plan_in/2», legs_bridge, mods_bridge, encs_bridge, keysL, modsL, hd1, hd2, henc,
        boolT, eq2_atoms, eqeq_self, bind_ok, pure_ok, bind, Except.bind, Lynx.Except.andAlso,
        Term.true, Term.false]
    · simp (config := {maxSteps := 600000}) [h1, h2,
        plan_eq_gen dm ps m hdom hsc hnl hcp hcs1 hcs2,
        plan_ne_gen dm ps m hdom hsc hnl hcp hcs1 hcs2,
        plan_in_list dm ps ls hdom hhsc hcs1 hcs2,
        «plan_eq/2», «plan_in/2», legs_bridge, mods_bridge, encs_bridge, keysL, modsL, hd1, hd2, henc,
        boolT, eq2_atoms, eqeq_self, bind_ok, pure_ok, bind, Except.bind, Lynx.Except.andAlso,
        Term.true, Term.false]

abbrev fun5 : Term := Term.function Bool.false "Elixir.AshStrangler.Eval" "-eval/2-fun-5-" 1 #[]
theorem any?_list_gen (d : Nat) (rs : List Term) :
    Elixir.Enum.«any?/2» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 1)) (T rs) fun5
      = .ok (if rs.any (fun r => decide (r = Term.atom "true")) then Term.atom "true" else Term.atom "false") := by
  induction rs with
  | nil =>
    simp [T, List.any, Elixir.Enum.«any?/2», Elixir.Enum.«predicate_list/3»,
      Erlang.erlang.«is_list/1», Lynx.Except.guard]
  | cons x xs ih =>
    simp only [T, Term.list_cons] at ih ⊢
    by_cases hx : x = Term.atom "true"
    · simp [List.any_cons, hx, Elixir.Enum.«any?/2», Elixir.Enum.«predicate_list/3»,
        Erlang.erlang.«is_list/1», Lynx.Except.guard, Lynx.Dispatcher.pure,
        Elixir.AshStrangler.Eval.«-eval/2-fun-5-/1», Erlang.erlang.«==/2», Erlang.erlang.«not/1»,
        fun5, ih]
    · have hl : Erlang.erlang.«is_list/1» (Term.list xs) = .ok Lynx.Term.true := by
        simpa [T] using is_list_T xs
      simp only [Elixir.Enum.«any?/2», Lynx.Except.guard, Lynx.Except.tryWith_ok, hl, Term.true] at ih
      simp [ih, Elixir.Enum.«any?/2», Elixir.Enum.«predicate_list/3», Erlang.erlang.«is_list/1»,
        Lynx.Except.guard, Lynx.Except.tryWith_ok, hl, Term.true, List.any_cons, hx, List.mem_cons,
        List.any_eq_true, Elixir.AshStrangler.Eval.«-eval/2-fun-5-/1», fun5, Erlang.erlang.«==/2»,
        Erlang.erlang.«not/1»]


abbrev fun4C (ctx lv : Term) : Term :=
  Term.function Bool.false "Elixir.AshStrangler.Eval" "-eval/2-fun-4-" 1 #[ctx, lv]
noncomputable def cmpT (lv x : Term) : Term :=
  match Elixir.AshStrangler.Eval.«compare/3» (Term.atom "==") lv x with
  | .ok r => r
  | _ => Term.atom "nil"
theorem cmpT_eq (lv x r : Term)
    (h : Elixir.AshStrangler.Eval.«compare/3» (Term.atom "==") lv x = .ok r) : cmpT lv x = r := by
  simp [cmpT, h]
theorem fun4_fun (d : Nat) (ctx lv x r : Term) (hl : Lit x)
    (hc : Elixir.AshStrangler.Eval.«compare/3» (Term.atom "==") lv x = .ok r) :
    Elixir.AshStrangler.Eval.«-eval/2-fun-4-/3» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 1)) ctx lv x = .ok r := by
  have he := eval_lit d x ctx hl
  simp [Elixir.AshStrangler.Eval.«-eval/2-fun-4-/3», he, hc]
theorem map_list_gen (d : Nat) (xs : List Term) (ctx lv : Term)
    (hl : ∀ x ∈ xs, Lit x)
    (hc : ∀ x ∈ xs, ∃ r : Term, Elixir.AshStrangler.Eval.«compare/3» (Term.atom "==") lv x = .ok r) :
    Elixir.Enum.«-map/2-lists^map/1-/2» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 2)) (T xs) (fun4C ctx lv)
      = .ok (T (xs.map (fun x => cmpT lv x))) := by
  induction xs with
  | nil =>
    simp [T, Elixir.Enum.«-map/2-lists^map/1-/2», Erlang.erlang.«is_function/2», Lynx.Except.guard,
      fun4C]
  | cons x xs ih =>
    obtain ⟨r, hr⟩ := hc x (by simp)
    have hx := fun4_fun d ctx lv x r (hl x (by simp)) hr
    have hcT : cmpT lv x = r := cmpT_eq lv x r hr
    have ih' := ih (fun y hy => hl y (by simp [hy])) (fun y hy => hc y (by simp [hy]))
    simp only [T, Term.list_cons] at ih' ⊢
    simp [Elixir.Enum.«-map/2-lists^map/1-/2», List.map_cons, Term.list_cons, Lynx.Dispatcher.step, Lynx.Dispatcher.lookup,
      Lynx.Dispatcher.find, hx, ih', hcT]


abbrev fun6 : Term := Term.function Bool.false "Elixir.AshStrangler.Eval" "-eval/2-fun-6-" 1 #[]
theorem any?_nil_list_gen (d : Nat) (rs : List Term) :
    Elixir.Enum.«any?/2» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 1)) (T rs) fun6
      = .ok (if rs.any (fun r => decide (r = Term.atom "nil")) then Term.atom "true" else Term.atom "false") := by
  induction rs with
  | nil =>
    simp [T, List.any, Elixir.Enum.«any?/2», Elixir.Enum.«predicate_list/3»,
      Erlang.erlang.«is_list/1», Lynx.Except.guard]
  | cons x xs ih =>
    simp only [T, Term.list_cons] at ih ⊢
    by_cases hx : x = Term.atom "nil"
    · simp [List.any_cons, hx, Elixir.Enum.«any?/2», Elixir.Enum.«predicate_list/3»,
        Erlang.erlang.«is_list/1», Lynx.Except.guard, Lynx.Dispatcher.pure,
        Elixir.AshStrangler.Eval.«-eval/2-fun-6-/1», Erlang.erlang.«==/2», Erlang.erlang.«not/1»,
        fun6, ih]
    · have hl : Erlang.erlang.«is_list/1» (Term.list xs) = .ok Lynx.Term.true := by
        simpa [T] using is_list_T xs
      simp only [Elixir.Enum.«any?/2», Lynx.Except.guard, Lynx.Except.tryWith_ok, hl, Term.true] at ih
      simp [ih, Elixir.Enum.«any?/2», Elixir.Enum.«predicate_list/3», Erlang.erlang.«is_list/1»,
        Lynx.Except.guard, Lynx.Except.tryWith_ok, hl, Term.true, List.any_cons, hx, List.mem_cons,
        List.any_eq_true, Elixir.AshStrangler.Eval.«-eval/2-fun-6-/1», fun6, Erlang.erlang.«==/2»,
        Erlang.erlang.«not/1»]
noncomputable def inV (lv : Term) (rs : List Term) : Term :=
  if lv = Term.atom "nil" then Term.atom "nil"
  else if rs.any (fun r => decide (r = Term.atom "true")) then Term.atom "true"
  else if rs.any (fun r => decide (r = Term.atom "nil")) then Term.atom "nil"
  else Term.atom "false"
def inCall (left arg : Term) : Term :=
  Term.map [(Term.atom "__struct__", Term.atom "Elixir.Ash.Query.Call"),
    (Term.atom "name", Term.atom "in"),
    (Term.atom "args", Term.cons left (Term.cons arg Term.nil)),
    (Term.atom "operator?", Term.atom "true"),
    (Term.atom "relationship_path", Term.nil)]
theorem eval_in_gen (d : Nat) (ctx left lv : Term) (xs : List Term)
    (hleft : Elixir.AshStrangler.Eval.«eval/2» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 2)) left ctx = .ok lv)
    (hl : ∀ x ∈ xs, Lit x)
    (hc : ∀ x ∈ xs, ∃ r, Elixir.AshStrangler.Eval.«compare/3» (Term.atom "==") lv x = .ok r) :
    Elixir.AshStrangler.Eval.«eval/2» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 3)) (inCall left (T xs)) ctx
      = .ok (inV lv (xs.map (fun x => cmpT lv x))) := by
  have hmap := map_list_gen d xs ctx lv hl hc
  have hany := any?_list_gen (d + 1) (xs.map (fun x => cmpT lv x))
  have hany6 := any?_nil_list_gen (d + 1) (xs.map (fun x => cmpT lv x))
  have hlT : Erlang.erlang.«is_list/1» (T xs) = .ok Lynx.Term.true := is_list_T xs
  rw [show d + 3 = (d + 2) + 1 from rfl, eval_succ_s]
  simp [inCall, Elixir.AshStrangler.Eval.«eval/2», Lynx.Dispatcher.step, Lynx.Term.getMapKeys,
    Lynx.Term.getMapKeys_map, Lynx.Except.guard, Lynx.Except.tryWith_ok, Term.true, inV, hlT, hleft, hmap, hany, hany6]
  by_cases hnil : lv = Term.atom "nil"
  · simp [hnil]
  · simp [hnil, hlT, Elixir.Enum.«map/2», Lynx.Except.guard, Lynx.Except.tryWith_ok, Term.true, hmap, hany, hany6]
    by_cases hp : ∃ x, x ∈ xs ∧ cmpT lv x = atom "true"
    · simp [hp, Erlang.erlang.«/=/2», Erlang.erlang.«=/=/2», Lynx.Except.andAlso, Lynx.Except.tryWith_ok, Term.true]
    · by_cases hq : ∃ x, x ∈ xs ∧ cmpT lv x = atom "nil"
      · simp [hp, hq, Erlang.erlang.«/=/2», Erlang.erlang.«=/=/2», Lynx.Except.andAlso, Lynx.Except.tryWith_ok, Term.true]
      · simp [hp, hq, Erlang.erlang.«/=/2», Erlang.erlang.«=/=/2», Lynx.Except.andAlso, Lynx.Except.tryWith_ok, Term.true]


def cmpCall (op l r : Term) : Term :=
  Term.map [(Term.atom "__struct__", Term.atom "Elixir.Ash.Query.Call"),
    (Term.atom "name", op),
    (Term.atom "args", Term.cons l (Term.cons r Term.nil)),
    (Term.atom "operator?", Term.atom "true"),
    (Term.atom "relationship_path", Term.nil)]
theorem eval_cmp_eq_gen (d : Nat) (ctx l r lv rv res : Term)
    (hln : l ≠ Term.atom "nil") (hrn : r ≠ Term.atom "nil")
    (hl : Elixir.AshStrangler.Eval.«eval/2» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 2)) l ctx = .ok lv)
    (hr : Elixir.AshStrangler.Eval.«eval/2» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 2)) r ctx = .ok rv)
    (hc : Elixir.AshStrangler.Eval.«compare/3» (Term.atom "==") lv rv = .ok res) :
    Elixir.AshStrangler.Eval.«eval/2» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 3))
      (cmpCall (Term.atom "==") l r) ctx = .ok res := by
  have hmem : Lynx.Term.isMember (Term.atom "==")
      [Term.atom "==", Term.atom "!=", Term.atom ">", Term.atom ">=", Term.atom "<", Term.atom "<="]
      = Term.atom "true" := by
    simp [Term.isMember, Term.equalExact_eq_decide]
  rw [show d + 3 = (d + 2) + 1 from rfl, eval_succ_s]
  simp [cmpCall, Elixir.AshStrangler.Eval.«eval/2», Lynx.Dispatcher.step, Lynx.Term.getMapKeys,
    Lynx.Term.getMapKeys_map, Lynx.Except.guard, Lynx.Except.tryWith_ok, hmem, Term.true, hln, hrn, hl, hr, hc]


def decLGC (ps : List (Term × Term)) (fd : Term) : Term := Term.map [(Term.atom "__struct__", Term.atom "Elixir.AshStrangler.Lens"), (Term.atom "opaque?", Term.atom "false"), (Term.atom "read_only?", Term.atom "false"), (Term.atom "attribute", Term.atom "a"), (Term.atom "entry", decEntryG ps), (Term.atom "combinator", Term.atom "decode"), (Term.atom "forward", fd), (Term.atom "writes", Term.cons (Term.tuple #[Term.atom "c", scG "a" (swapP ps)]) Term.nil), (Term.atom "invertible", Term.atom "yes"), (Term.atom "type", Term.atom "transformation"), (Term.atom "subtypes", Term.cons (Term.atom "conditional") Term.nil), (Term.atom "because", Term.atom "nil"), (Term.atom "sources", Term.cons (Term.tuple #[Term.nil, Term.atom "c"]) Term.nil)]
theorem fwd_cmp_gen (d : Nat) (ps : List (Term × Term)) (x lit res : Term) (hx : Sc x)
    (hl : ∀ p ∈ ps, Lit p.1)
    (hr : ∀ p ∈ ps, Lit p.2)
    (hc : ∀ p ∈ ps, ∃ s : String, Elixir.AshStrangler.Eval.«compare/3» (Term.atom "==") x p.1 = .ok (Term.atom s) ∧
        (s = "true" ∨ s = "false" ∨ s = "nil") ∧ (s = "true" ↔ x = p.1))
    (hlt : Lit lit) (hltne : lit ≠ Term.atom "nil")
    (hcmp : Elixir.AshStrangler.Eval.«compare/3» (Term.atom "==")
        (match hit x ps with | some p => p.2 | none => Term.atom "nil") lit = .ok res) :
    Elixir.AshStrangler.Eval.«forward/3» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 14))
      (decLGC ps (cmpCall (Term.atom "==") (scG "c" ps) lit)) (Term.map [(Term.atom "c", x)]) optsT
      = .ok res := by
  have hp := plain_of_sc hx
  have hcase := eval_case_gen (d + 10) "c" ps (ctxF x) x (ref_c (d + 10) x hp) hl hr hc
  simp (config := {maxSteps := 600000}) [decLGC, Elixir.AshStrangler.Eval.«forward/3», Elixir.Enum.«find_value/2», Elixir.Enum.«find_value/3», Elixir.Keyword.«get_lazy/3», Elixir.Enum.«find_value_list/3», Elixir.AshStrangler.Eval.«context/2», Lynx.Except.andAlso, Lynx.Except.orElse, Elixir.AshStrangler.Eval.«-forward/3-fun-0-/2», Elixir.AshStrangler.Eval.«-forward/3-fun-1-/2», forbidden_plain "c" x hp, Elixir.Keyword.«get/2», Elixir.Keyword.«get/3», Lynx.Term.mapLookup, Lynx.Term.getMapKeys, Lynx.Dispatcher.step, optsT, Erlang.erlang.«is_function/2», Erlang.erlang.«is_list/1», Erlang.lists.«keyfind/3», Lynx.Except.tryWith_ok]
  have hne : cmpCall (Term.atom "==") (scG "c" ps) lit ≠ Term.atom "nil" := by simp [cmpCall]
  have hscg : scG "c" ps ≠ Term.atom "nil" := by simp [scG]
  have hlit : Elixir.AshStrangler.Eval.«eval/2» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 13)) lit (ctxF x) = .ok lit :=
    eval_lit (d + 12) lit (ctxF x) hlt
  simp [hne, hcmp]
  exact eval_cmp_eq_gen (d + 11) (ctxF x) (scG "c" ps) lit
    (match hit x ps with | some p => p.2 | none => Term.atom "nil") lit res hscg hltne hcase hlit hcmp


theorem orig_cmp_gen (d : Nat) (ps : List (Term × Term)) (x lit res : Term) (hx : Sc x)
    (hl : ∀ p ∈ ps, Lit p.1)
    (hr : ∀ p ∈ ps, Lit p.2)
    (hc : ∀ p ∈ ps, ∃ s : String, Elixir.AshStrangler.Eval.«compare/3» (Term.atom "==") x p.1 = .ok (Term.atom s) ∧
        (s = "true" ∨ s = "false" ∨ s = "nil") ∧ (s = "true" ↔ x = p.1))
    (hlt : Lit lit) (hltne : lit ≠ Term.atom "nil")
    (hcmp : Elixir.AshStrangler.Eval.«compare/3» (Term.atom "==")
        (match hit x ps with | some p => p.2 | none => Term.atom "nil") lit = .ok res) :
    Elixir.AshStrangler.Laws.TranslateDecodePlanTest.«orig/4» (DT (d + 14)) (encP ps)
      (Term.atom "==") lit x = .ok res := by
  have hlens : Elixir.AshStrangler.Lens.«decode_lens/2» (DT (d + 14))
      (Term.map [(Term.atom "__struct__", Term.atom "Elixir.AshStrangler.Decode"),
        (Term.atom "__spark_metadata__", Term.atom "nil"), (Term.atom "because", Term.atom "nil"),
        (Term.atom "read_only?", Term.atom "false"), (Term.atom "attribute", Term.atom "a"),
        (Term.atom "from", Term.atom "c"), (Term.atom "values", encP ps)])
      (encP ps) = .ok (decLG ps) := lens_bridge (d + 2) ps
  simp only [Elixir.AshStrangler.Laws.TranslateDecodePlanTest.«orig/4», Elixir.AshStrangler.Laws.TranslateDecodePlanTest.«lens/1»,
    decEntryG, pure_ok, bind_ok, bind, Except.bind]
  rw [hlens] <;> simp only [bind_ok, bind, Except.bind]
  simp [decLG, decLGC, Lynx.Term.getMapKeys, Elixir.AshStrangler.Laws.TranslateDecodePlanTest.«cmpx/3», cmpCall,
    Erlang.erlang.«is_map/1», Lynx.Except.guard, Lynx.Except.tryWith_ok, Erlang.maps.«update/3»,
    Term.mapPut, Term.mapLookup, Term.equalExact, Lynx.Term.equalExact_eq_decide]
  exact fwd_cmp_gen d ps x lit res hx hl hr hc hlt hltne hcmp


def refW (n : String) : Term := Term.map
  [(Term.atom "__struct__", Term.atom "Elixir.Ash.Query.Ref"),
   (Term.atom "bare?", Term.atom "nil"), (Term.atom "combinations?", Term.atom "false"),
   (Term.atom "input?", Term.atom "nil"), (Term.atom "resource", Term.atom "nil"),
   (Term.atom "simple_equality?", Term.atom "nil"), (Term.atom "attribute", Term.atom n),
   (Term.atom "relationship_path", Term.nil)]
theorem refW_c (d : Nat) (x : Term) (hx : Plain x) :
    Elixir.AshStrangler.Eval.«eval/2» (DT (d + 2)) (refW "c") (ctxF x) = .ok x := by
  rw [show d + 2 = (d + 1) + 1 from rfl, eval_succ_s]
  simp [Elixir.AshStrangler.Eval.«eval/2», Lynx.Dispatcher.step, Lynx.Term.getMapKeys, refW,
    Elixir.AshStrangler.Eval.«-forward/3-fun-1-/2», Lynx.Dispatcher.lookup, Lynx.Dispatcher.find,
    fetch_plain _ "c" x hx, Lynx.Term.mapLookup]
theorem fwd_cmp_ref_gen (d : Nat) (ps : List (Term × Term)) (x lit res l : Term) (hp : Plain x)
    (hlt : Lit lit) (hltne : lit ≠ Term.atom "nil")
    (hlne : l ≠ Term.atom "nil")
    (href : Elixir.AshStrangler.Eval.«eval/2» (DT (d + 13)) l (ctxF x) = .ok x)
    (hcmp : Elixir.AshStrangler.Eval.«compare/3» (Term.atom "==") x lit = .ok res) :
    Elixir.AshStrangler.Eval.«forward/3» (DT (d + 14))
      (decLGC ps (cmpCall (Term.atom "==") l lit)) (Term.map [(Term.atom "c", x)]) optsT
      = .ok res := by
  simp (config := {maxSteps := 600000}) [decLGC, Elixir.AshStrangler.Eval.«forward/3», Elixir.Enum.«find_value/2», Elixir.Enum.«find_value/3», Elixir.Keyword.«get_lazy/3», Elixir.Enum.«find_value_list/3», Elixir.AshStrangler.Eval.«context/2», Lynx.Except.andAlso, Lynx.Except.orElse, Elixir.AshStrangler.Eval.«-forward/3-fun-0-/2», Elixir.AshStrangler.Eval.«-forward/3-fun-1-/2», forbidden_plain "c" x hp, Elixir.Keyword.«get/2», Elixir.Keyword.«get/3», Lynx.Term.mapLookup, Lynx.Term.getMapKeys, Lynx.Dispatcher.step, optsT, Erlang.erlang.«is_function/2», Erlang.erlang.«is_list/1», Erlang.lists.«keyfind/3», Lynx.Except.tryWith_ok]
  have hne : cmpCall (Term.atom "==") l lit ≠ Term.atom "nil" := by simp [cmpCall]
  have hlit : Elixir.AshStrangler.Eval.«eval/2» (DT (d + 13)) lit (ctxF x) = .ok lit :=
    eval_lit (d + 12) lit (ctxF x) hlt
  simp [hne, hcmp]
  exact eval_cmp_eq_gen (d + 11) (ctxF x) l lit x lit res hlne hltne href hlit hcmp


theorem fwd_in_gen (d : Nat) (ps : List (Term × Term)) (x : Term) (ls : List Term) (hx : Sc x)
    (hl : ∀ p ∈ ps, Lit p.1)
    (hr : ∀ p ∈ ps, Lit p.2)
    (hc : ∀ p ∈ ps, ∃ s : String, Elixir.AshStrangler.Eval.«compare/3» (Term.atom "==") x p.1 = .ok (Term.atom s) ∧
        (s = "true" ∨ s = "false" ∨ s = "nil") ∧ (s = "true" ↔ x = p.1))
    (hls : ∀ y ∈ ls, Lit y)
    (hcl : ∀ y ∈ ls, ∃ r, Elixir.AshStrangler.Eval.«compare/3» (Term.atom "==")
        (match hit x ps with | some p => p.2 | none => Term.atom "nil") y = .ok r) :
    Elixir.AshStrangler.Eval.«forward/3» (DT (d + 14))
      (decLGC ps (inCall (scG "c" ps) (T ls))) (Term.map [(Term.atom "c", x)]) optsT
      = .ok (inV (match hit x ps with | some p => p.2 | none => Term.atom "nil")
          (ls.map (fun y => cmpT (match hit x ps with | some p => p.2 | none => Term.atom "nil") y))) := by
  have hp := plain_of_sc hx
  have hcase := eval_case_gen (d + 10) "c" ps (ctxF x) x (ref_c (d + 10) x hp) hl hr hc
  simp (config := {maxSteps := 600000}) [decLGC, Elixir.AshStrangler.Eval.«forward/3», Elixir.Enum.«find_value/2», Elixir.Enum.«find_value/3», Elixir.Keyword.«get_lazy/3», Elixir.Enum.«find_value_list/3», Elixir.AshStrangler.Eval.«context/2», Lynx.Except.andAlso, Lynx.Except.orElse, Elixir.AshStrangler.Eval.«-forward/3-fun-0-/2», Elixir.AshStrangler.Eval.«-forward/3-fun-1-/2», forbidden_plain "c" x hp, Elixir.Keyword.«get/2», Elixir.Keyword.«get/3», Lynx.Term.mapLookup, Lynx.Term.getMapKeys, Lynx.Dispatcher.step, optsT, Erlang.erlang.«is_function/2», Erlang.erlang.«is_list/1», Erlang.lists.«keyfind/3», Lynx.Except.tryWith_ok]
  have hne : inCall (scG "c" ps) (T ls) ≠ Term.atom "nil" := by simp [inCall]
  simp [hne]
  exact eval_in_gen (d + 11) (ctxF x) (scG "c" ps)
    (match hit x ps with | some p => p.2 | none => Term.atom "nil") ls hcase hls hcl


theorem fwd_in_ref_gen (d : Nat) (ps : List (Term × Term)) (x : Term) (ls : List Term) (l : Term) (hp : Plain x)
    (hls : ∀ y ∈ ls, Lit y)
    (hcl : ∀ y ∈ ls, ∃ r, Elixir.AshStrangler.Eval.«compare/3» (Term.atom "==") x y = .ok r)
    (hlne : l ≠ Term.atom "nil")
    (href : Elixir.AshStrangler.Eval.«eval/2» (DT (d + 13)) l (ctxF x) = .ok x) :
    Elixir.AshStrangler.Eval.«forward/3» (DT (d + 14))
      (decLGC ps (inCall l (T ls))) (Term.map [(Term.atom "c", x)]) optsT
      = .ok (inV x (ls.map (fun y => cmpT x y))) := by
  simp (config := {maxSteps := 600000}) [decLGC, Elixir.AshStrangler.Eval.«forward/3», Elixir.Enum.«find_value/2», Elixir.Enum.«find_value/3», Elixir.Keyword.«get_lazy/3», Elixir.Enum.«find_value_list/3», Elixir.AshStrangler.Eval.«context/2», Lynx.Except.andAlso, Lynx.Except.orElse, Elixir.AshStrangler.Eval.«-forward/3-fun-0-/2», Elixir.AshStrangler.Eval.«-forward/3-fun-1-/2», forbidden_plain "c" x hp, Elixir.Keyword.«get/2», Elixir.Keyword.«get/3», Lynx.Term.mapLookup, Lynx.Term.getMapKeys, Lynx.Dispatcher.step, optsT, Erlang.erlang.«is_function/2», Erlang.erlang.«is_list/1», Erlang.lists.«keyfind/3», Lynx.Except.tryWith_ok]
  have hne : inCall l (T ls) ≠ Term.atom "nil" := by simp [inCall]
  simp [hne]
  exact eval_in_gen (d + 11) (ctxF x) l x ls href hls hcl


theorem rewritten_cmp_gen (d : Nat) (ps : List (Term × Term)) (x m res : Term) (hdom : Dom ps)
    (hsc : ∃ s : String, m = Term.atom s ∧ s ≠ "nil" ∧ s ≠ "true" ∧ s ≠ "false")
    (hnl : Erlang.erlang.«is_list/1» m = .ok (Term.atom "false"))
    (cp : ∀ p ∈ ps, Canonical p.2)
    (cs1 : ∀ p ∈ ps, Sc p.1) (cs2 : ∀ p ∈ ps, Sc p.2)
    (hnd2 : (ps.map Prod.snd).Nodup) (hnd1 : (ps.map Prod.fst).Nodup)
    (henc : encT ps m ≠ Term.atom "nil")
    (hp : Plain x)
    (hlt : Lit (encT ps m)) (hltne : encT ps m ≠ Term.atom "nil")
    (hcmp : Elixir.AshStrangler.Eval.«compare/3» (Term.atom "==") x (encT ps m) = .ok res) :
    Elixir.AshStrangler.Laws.TranslateDecodePlanTest.«rewritten/4» (DT (d + 14)) (encP ps)
      (Term.atom "==") m x = .ok res := by
  have hlens : Elixir.AshStrangler.Lens.«decode_lens/2» (DT (d + 14))
      (Term.map [(Term.atom "__struct__", Term.atom "Elixir.AshStrangler.Decode"),
        (Term.atom "__spark_metadata__", Term.atom "nil"), (Term.atom "because", Term.atom "nil"),
        (Term.atom "read_only?", Term.atom "false"), (Term.atom "attribute", Term.atom "a"),
        (Term.atom "from", Term.atom "c"), (Term.atom "values", encP ps)])
      (encP ps) = .ok (decLG ps) := lens_bridge (d + 2) ps
  have hplan := plan_eq_gen d ps m hdom hsc hnl cp cs1 cs2
  have hplan' : Elixir.AshStrangler.Translate.Backward.«plan/3» (DT (d + 14)) (decLG ps) (Term.atom "==") m
      = .ok (Term.tuple #[Term.atom "ok", Term.atom "c", encT ps m]) := by
    rw [hplan]; simp [hnd2, hnd1, henc]
  simp only [Elixir.AshStrangler.Laws.TranslateDecodePlanTest.«rewritten/4», Elixir.AshStrangler.Laws.TranslateDecodePlanTest.«lens/1»,
    decEntryG, pure_ok, bind_ok, bind, Except.bind]
  rw [hlens] <;> simp only [bind_ok, bind, Except.bind]
  rw [hplan'] <;> simp only [bind_ok, bind, Except.bind]
  have hWne : refW "c" ≠ Term.atom "nil" := by simp [refW]
  have hW : Elixir.AshStrangler.Eval.«eval/2» (DT (d + 13)) (refW "c") (ctxF x) = .ok x :=
    refW_c (d + 11) x hp
  simp [decLG, decLGC, refW, Lynx.Term.getMapKeys, Elixir.AshStrangler.Laws.TranslateDecodePlanTest.«cmpx/3», cmpCall,
    Erlang.erlang.«is_map/1», Lynx.Except.guard, Lynx.Except.tryWith_ok, Erlang.maps.«update/3»,
    Term.mapPut, Term.mapLookup, Term.equalExact, Lynx.Term.equalExact_eq_decide]
  simpa [decLGC, decLG, cmpCall, refW, optsT, Term.list] using
    fwd_cmp_ref_gen d ps x (encT ps m) res (refW "c") hp hlt hltne hWne hW hcmp


theorem rewritten_in_gen (d : Nat) (ps : List (Term × Term)) (x : Term) (ms : List Term) (ls : List Term)
    (hdom : Dom ps)
    (hsc : ∀ m ∈ ms, ∃ s : String, m = Term.atom s ∧ s ≠ "nil" ∧ s ≠ "true" ∧ s ≠ "false")
    (cs1 : ∀ p ∈ ps, Sc p.1) (cs2 : ∀ p ∈ ps, Sc p.2)
    (hnd2 : (ps.map Prod.snd).Nodup) (hnd1 : (ps.map Prod.fst).Nodup)
    (henc : encsL ps ms = some ls)
    (hp : Plain x)
    (hls : ∀ y ∈ ls, Lit y)
    (hcl : ∀ y ∈ ls, ∃ r, Elixir.AshStrangler.Eval.«compare/3» (Term.atom "==") x y = .ok r) :
    Elixir.AshStrangler.Laws.TranslateDecodePlanTest.«rewritten/4» (DT (d + 14)) (encP ps)
      (Term.atom "in") (T ms) x = .ok (inV x (ls.map (fun y => cmpT x y))) := by
  have hlens : Elixir.AshStrangler.Lens.«decode_lens/2» (DT (d + 14))
      (Term.map [(Term.atom "__struct__", Term.atom "Elixir.AshStrangler.Decode"),
        (Term.atom "__spark_metadata__", Term.atom "nil"), (Term.atom "because", Term.atom "nil"),
        (Term.atom "read_only?", Term.atom "false"), (Term.atom "attribute", Term.atom "a"),
        (Term.atom "from", Term.atom "c"), (Term.atom "values", encP ps)])
      (encP ps) = .ok (decLG ps) := lens_bridge (d + 2) ps
  have hplan := plan_in_list d ps ms hdom hsc cs1 cs2
  have hplan' : Elixir.AshStrangler.Translate.Backward.«plan/3» (DT (d + 14)) (decLG ps) (Term.atom "in") (T ms)
      = .ok (Term.tuple #[Term.atom "ok", Term.atom "c", T ls]) := by
    rw [hplan]; simp [hnd2, hnd1, henc]
  simp only [Elixir.AshStrangler.Laws.TranslateDecodePlanTest.«rewritten/4», Elixir.AshStrangler.Laws.TranslateDecodePlanTest.«lens/1»,
    decEntryG, pure_ok, bind_ok, bind, Except.bind]
  rw [hlens] <;> simp only [bind_ok, bind, Except.bind]
  rw [hplan'] <;> simp only [bind_ok, bind, Except.bind]
  have hWne : refW "c" ≠ Term.atom "nil" := by simp [refW]
  have hW : Elixir.AshStrangler.Eval.«eval/2» (DT (d + 13)) (refW "c") (ctxF x) = .ok x :=
    refW_c (d + 11) x hp
  simp [decLG, decLGC, refW, inCall, Lynx.Term.getMapKeys, Elixir.AshStrangler.Laws.TranslateDecodePlanTest.«cmpx/3», cmpCall,
    Erlang.erlang.«is_map/1», Lynx.Except.guard, Lynx.Except.tryWith_ok, Erlang.maps.«update/3»,
    Term.mapPut, Term.mapLookup, Term.equalExact, Lynx.Term.equalExact_eq_decide]
  simpa [decLGC, decLG, inCall, cmpCall, refW, T, Term.list, optsT] using
    fwd_in_ref_gen d ps x ls (refW "c") hp hls hcl hWne hW


theorem orig_in_gen (d : Nat) (ps : List (Term × Term)) (x : Term) (ls : List Term) (hx : Sc x)
    (hl : ∀ p ∈ ps, Lit p.1)
    (hr : ∀ p ∈ ps, Lit p.2)
    (hc : ∀ p ∈ ps, ∃ s : String, Elixir.AshStrangler.Eval.«compare/3» (Term.atom "==") x p.1 = .ok (Term.atom s) ∧
        (s = "true" ∨ s = "false" ∨ s = "nil") ∧ (s = "true" ↔ x = p.1))
    (hls : ∀ y ∈ ls, Lit y)
    (hcl : ∀ y ∈ ls, ∃ r, Elixir.AshStrangler.Eval.«compare/3» (Term.atom "==")
        (match hit x ps with | some p => p.2 | none => Term.atom "nil") y = .ok r) :
    Elixir.AshStrangler.Laws.TranslateDecodePlanTest.«orig/4» (DT (d + 14)) (encP ps)
      (Term.atom "in") (T ls) x = .ok (inV (match hit x ps with | some p => p.2 | none => Term.atom "nil")
          (ls.map (fun y => cmpT (match hit x ps with | some p => p.2 | none => Term.atom "nil") y))) := by
  have hlens : Elixir.AshStrangler.Lens.«decode_lens/2» (DT (d + 14))
      (Term.map [(Term.atom "__struct__", Term.atom "Elixir.AshStrangler.Decode"),
        (Term.atom "__spark_metadata__", Term.atom "nil"), (Term.atom "because", Term.atom "nil"),
        (Term.atom "read_only?", Term.atom "false"), (Term.atom "attribute", Term.atom "a"),
        (Term.atom "from", Term.atom "c"), (Term.atom "values", encP ps)])
      (encP ps) = .ok (decLG ps) := lens_bridge (d + 2) ps
  simp only [Elixir.AshStrangler.Laws.TranslateDecodePlanTest.«orig/4», Elixir.AshStrangler.Laws.TranslateDecodePlanTest.«lens/1»,
    decEntryG, pure_ok, bind_ok, bind, Except.bind]
  rw [hlens] <;> simp only [bind_ok, bind, Except.bind]
  simp [decLG, decLGC, Lynx.Term.getMapKeys, Elixir.AshStrangler.Laws.TranslateDecodePlanTest.«cmpx/3», cmpCall, inCall,
    Erlang.erlang.«is_map/1», Lynx.Except.guard, Lynx.Except.tryWith_ok, Erlang.maps.«update/3»,
    Term.mapPut, Term.mapLookup, Term.equalExact, Lynx.Term.equalExact_eq_decide]
  exact fwd_in_gen d ps x ls hx hl hr hc hls hcl


theorem hit_unique (ps : List (Term × Term)) (hnd : (ps.map Prod.fst).Nodup)
    (x : Term) (p : Term × Term) (hp : p ∈ ps) (hx : x = p.1) : hit x ps = some p := by
  induction ps with
  | nil => cases hp
  | cons q qs ih =>
    have hmc := hnd
    rw [List.map_cons] at hmc
    have hnd1 : Prod.fst q ∉ qs.map Prod.fst := (List.nodup_cons.mp hmc).1
    have hnd2 : (qs.map Prod.fst).Nodup := (List.nodup_cons.mp hmc).2
    by_cases hpq : p = q
    · subst hpq
      simp [hit, List.find?, hx]
    · have hp' : p ∈ qs := by
        rcases List.mem_cons.mp hp with h | h
        · exact absurd h hpq
        · exact h
      have hxq : x ≠ q.1 := by
        intro e
        have hmem : p.1 ∈ qs.map Prod.fst := List.mem_map.mpr ⟨p, hp', rfl⟩
        have hq : q.1 = p.1 := e.symm.trans hx
        rw [← hq] at hmem
        exact hnd1 hmem
      rw [show hit x (q :: qs) = hit x qs from by simp [hit, List.find?, hxq]]
      exact ih hnd2 hp'
theorem encT_of_mod (ps : List (Term × Term)) (hndm : (ps.map Prod.snd).Nodup)
    (m : Term) (q : Term × Term) (hq : q ∈ ps) (hm : m = q.2) : encT ps m = q.1 := by
  have heq : (swapP ps).map Prod.fst = ps.map Prod.snd := by
    simp [swapP, List.map_map, Function.comp_def]
  have hnd' : ((swapP ps).map Prod.fst).Nodup := by rw [heq]; exact hndm
  have hq' : (q.2, q.1) ∈ swapP ps := List.mem_map.mpr ⟨q, hq, rfl⟩
  have h := hit_unique (swapP ps) hnd' m (q.2, q.1) hq' hm
  simp [encT, h]


theorem nodup_fst_eq (ps : List (Term × Term)) (hnd : (ps.map Prod.fst).Nodup)
    (p q : Term × Term) (hp : p ∈ ps) (hq : q ∈ ps) (h : p.1 = q.1) : p = q := by
  induction ps with
  | nil => cases hp
  | cons r rs ih =>
    have hmc := hnd
    rw [List.map_cons] at hmc
    have h1 := (List.nodup_cons.mp hmc).1
    have h2 := (List.nodup_cons.mp hmc).2
    rcases List.mem_cons.mp hp with rfl | hp'
    · rcases List.mem_cons.mp hq with rfl | hq'
      · rfl
      · exfalso
        have hmem : Prod.fst p ∈ rs.map Prod.fst := List.mem_map.mpr ⟨q, hq', h.symm⟩
        exact h1 hmem
    · rcases List.mem_cons.mp hq with rfl | hq'
      · exfalso
        have hmem : Prod.fst q ∈ rs.map Prod.fst := List.mem_map.mpr ⟨p, hp', h⟩
        exact h1 hmem
      · exact ih h2 hp' hq'
theorem nodup_snd_eq (ps : List (Term × Term)) (hnd : (ps.map Prod.snd).Nodup)
    (p q : Term × Term) (hp : p ∈ ps) (hq : q ∈ ps) (h : p.2 = q.2) : p = q := by
  induction ps with
  | nil => cases hp
  | cons r rs ih =>
    have hmc := hnd
    rw [List.map_cons] at hmc
    have h1 := (List.nodup_cons.mp hmc).1
    have h2 := (List.nodup_cons.mp hmc).2
    rcases List.mem_cons.mp hp with rfl | hp'
    · rcases List.mem_cons.mp hq with rfl | hq'
      · rfl
      · exfalso
        have hmem : Prod.snd p ∈ rs.map Prod.snd := List.mem_map.mpr ⟨q, hq', h.symm⟩
        exact h1 hmem
    · rcases List.mem_cons.mp hq with rfl | hq'
      · exfalso
        have hmem : Prod.snd q ∈ rs.map Prod.snd := List.mem_map.mpr ⟨p, hp', h⟩
        exact h1 hmem
      · exact ih h2 hp' hq'


theorem cmp_hit_enc (ps : List (Term × Term)) (x m : Term) (hdom : Dom ps)
    (hnd1 : (ps.map Prod.fst).Nodup) (hndm : (ps.map Prod.snd).Nodup)
    (hm : ∃ s : String, m = Term.atom s ∧ s ≠ "nil" ∧ s ≠ "true" ∧ s ≠ "false")
    (henc : encT ps m ≠ Term.atom "nil")
    (hx : x = Term.atom "nil" ∨ x ∈ ps.map Prod.fst) :
    Elixir.AshStrangler.Eval.«compare/3» (Term.atom "==")
        (match hit x ps with | some p => p.2 | none => Term.atom "nil") m
      = Elixir.AshStrangler.Eval.«compare/3» (Term.atom "==") x (encT ps m) := by
  obtain ⟨s, rfl, hs1, hs2, hs3⟩ := hm
  rcases hx with rfl | hmem
  · have hnone : hit (Term.atom "nil") ps = none := by
      cases h : hit (Term.atom "nil") ps with
      | none => rfl
      | some p =>
        exfalso
        obtain ⟨hp, hp1⟩ := hit_spec ps (Term.atom "nil") p h
        obtain ⟨n, hn⟩ := (hdom p hp).1
        have hcontra : (Term.atom "nil" : Term) = Term.integer n := hp1.trans hn
        simp at hcontra
    rw [hnone]
    rw [Elixir.AshStrangler.Eval.«compare/3»]
    simp [Elixir.AshStrangler.Eval.«compare/3», cmp_nil_l]
  · obtain ⟨p, hp, hxp⟩ := List.mem_map.mp hmem
    have hhit : hit x ps = some p := hit_unique ps hnd1 x p hp hxp.symm
    obtain ⟨q, hq, hq2, hqenc⟩ : ∃ q : Term × Term, q ∈ ps ∧ q.2 = Term.atom s ∧ encT ps (Term.atom s) = q.1 := by
      unfold encT at henc ⊢
      cases h : hit (Term.atom s) (swapP ps) with
      | none => simp [h] at henc
      | some q' =>
        obtain ⟨hmem', hq'1⟩ := hit_spec (swapP ps) (Term.atom s) q' h
        obtain ⟨q, hq, hqq⟩ := List.mem_map.mp hmem'
        have hq'eq : q' = (q.2, q.1) := hqq.symm
        have hm2 : (Term.atom s : Term) = q.2 := by rw [hq'1, hq'eq]
        refine ⟨q, hq, hm2.symm, ?_⟩
        simp [h, hq'eq]
    obtain ⟨s', hp2, hs'1, hs'2, hs'3⟩ := (hdom p hp).2
    obtain ⟨k, hp1⟩ := (hdom p hp).1
    obtain ⟨l, hq1⟩ := (hdom q hq).1
    have hiff : (s' = s) ↔ (k = l) := by
      have e1 : (s' = s) ↔ p.2 = q.2 := by rw [hp2, hq2]; simp
      have e2 : p.2 = q.2 ↔ p = q := by
        constructor
        · intro h; exact nodup_snd_eq ps hndm p q hp hq h
        · intro h; rw [h]
      have e3 : p = q ↔ p.1 = q.1 := by
        constructor
        · intro h; rw [h]
        · intro h; exact nodup_fst_eq ps hnd1 p q hp hq h
      have e4 : p.1 = q.1 ↔ k = l := by rw [hp1, hq1]; simp
      exact e1.trans (e2.trans (e3.trans e4))
    rw [hhit, hxp.symm, hp1, hqenc, hq1]
    dsimp only
    rw [hp2]
    rw [cmp_aa_eq s' s hs'1 hs'2 hs'3 hs1 hs2 hs3, cmp_ii_eq k l]
    by_cases hc : s' = s
    · have hkl : k = l := hiff.mp hc
      simp [hc, hkl]
    · have hkl : ¬ k = l := fun hh => hc (hiff.mpr hh)
      simp [hc, hkl]


theorem encsL_mem (ps : List (Term × Term)) (ms ls : List Term)
    (hndm : (ps.map Prod.snd).Nodup)
    (h : encsL ps ms = some ls) :
    ∀ y, y ∈ ls ↔ ∃ q ∈ ps, q.2 ∈ ms ∧ q.1 = y := by
  induction ms generalizing ls with
  | nil =>
    simp only [encsL] at h
    injection h with hls
    subst hls
    intro y
    simp
  | cons m ms ih =>
    unfold encsL at h
    cases hh : hit m (swapP ps) with
    | none => simp [hh] at h
    | some p =>
      simp only [hh, Option.map] at h
      cases hle : encsL ps ms with
      | none => simp [hle] at h
      | some ls' =>
        simp only [hle, Option.map] at h
        injection h with hls
        obtain ⟨hmem, hm1⟩ := hit_spec (swapP ps) m p hh
        obtain ⟨q, hq, hqp⟩ := List.mem_map.mp hmem
        have hp2 : p.2 = q.1 := by rw [← hqp]
        have hmq : m = q.2 := by rw [hm1, ← hqp]
        intro y
        rw [← hls, List.mem_cons, ih ls' hle]
        constructor
        · intro hy
          rcases hy with hy1 | hy'
          · refine ⟨q, hq, ?_, ?_⟩
            · rw [hmq]; simp
            · rw [← hp2, hy1]
          · rcases hy' with ⟨q', hq', hq'2, hq'1⟩
            exact ⟨q', hq', List.mem_cons_of_mem m hq'2, hq'1⟩
        · rintro ⟨q', hq', hq'2, hq'1⟩
          rcases List.mem_cons.mp hq'2 with hqm | hq'm
          · left
            have hq'2 : q'.2 = q.2 := by rw [hqm, hmq]
            have hq'q : q' = q := nodup_snd_eq ps hndm q' q hq' hq hq'2
            rw [← hq'1, hq'q]
            exact hp2.symm
          · exact Or.inr ⟨q', hq', hq'm, hq'1⟩


theorem cmpT_atom (s t : String) (h1 : s ≠ "nil") (h2 : s ≠ "true") (h3 : s ≠ "false")
    (ht1 : t ≠ "nil") (ht2 : t ≠ "true") (ht3 : t ≠ "false") :
    cmpT (Term.atom s) (Term.atom t) = Term.atom (if s = t then "true" else "false") := by
  simp [cmpT, cmp_aa_eq s t h1 h2 h3 ht1 ht2 ht3]
theorem cmpT_int (k l : Int) :
    cmpT (Term.integer k) (Term.integer l) = Term.atom (if k = l then "true" else "false") := by
  simp [cmpT, cmp_ii_eq k l]


theorem any_cmpT_atom (s' : String) (hs'1 : s' ≠ "nil") (hs'2 : s' ≠ "true") (hs'3 : s' ≠ "false")
    (ms : List Term)
    (hms : ∀ m ∈ ms, ∃ s : String, m = Term.atom s ∧ s ≠ "nil" ∧ s ≠ "true" ∧ s ≠ "false") :
    (ms.map (fun m => cmpT (Term.atom s') m)).any (fun r => decide (r = Term.atom "true"))
      = decide (∃ m ∈ ms, m = Term.atom s') := by
  induction ms with
  | nil => simp
  | cons m ms ih =>
    obtain ⟨s, rfl, hs1, hs2, hs3⟩ := hms m (by simp)
    have hih := ih (fun m' hmem => hms m' (by simp [hmem]))
    rw [List.map_cons, List.any_cons, cmpT_atom s' s hs'1 hs'2 hs'3 hs1 hs2 hs3, hih]
    by_cases h : s' = s
    · simp [h]
    · have h' : s ≠ s' := fun e => h e.symm
      simp [h, h']
theorem any_cmpT_int (k : Int) (ls : List Term)
    (hls : ∀ y ∈ ls, ∃ l : Int, y = Term.integer l) :
    (ls.map (fun y => cmpT (Term.integer k) y)).any (fun r => decide (r = Term.atom "true"))
      = decide (∃ y ∈ ls, y = Term.integer k) := by
  induction ls with
  | nil => simp
  | cons y ys ih =>
    obtain ⟨l, rfl⟩ := hls y (by simp)
    have hih := ih (fun y' hmem => hls y' (by simp [hmem]))
    rw [List.map_cons, List.any_cons, cmpT_int k l, hih]
    by_cases h : k = l
    · simp [h]
    · have h' : l ≠ k := fun e => h e.symm
      simp [h, h']


theorem any_cmpT_atom_nil (s' : String) (hs'1 : s' ≠ "nil") (hs'2 : s' ≠ "true") (hs'3 : s' ≠ "false")
    (ms : List Term)
    (hms : ∀ m ∈ ms, ∃ s : String, m = Term.atom s ∧ s ≠ "nil" ∧ s ≠ "true" ∧ s ≠ "false") :
    (ms.map (fun m => cmpT (Term.atom s') m)).any (fun r => decide (r = Term.atom "nil")) = Bool.false := by
  induction ms with
  | nil => simp
  | cons m ms ih =>
    obtain ⟨s, rfl, hs1, hs2, hs3⟩ := hms m (by simp)
    have hih := ih (fun m' hmem => hms m' (by simp [hmem]))
    rw [List.map_cons, List.any_cons, cmpT_atom s' s hs'1 hs'2 hs'3 hs1 hs2 hs3, hih]
    by_cases h : s' = s <;> simp [h]
theorem any_cmpT_int_nil (k : Int) (ls : List Term)
    (hls : ∀ y ∈ ls, ∃ l : Int, y = Term.integer l) :
    (ls.map (fun y => cmpT (Term.integer k) y)).any (fun r => decide (r = Term.atom "nil")) = Bool.false := by
  induction ls with
  | nil => simp
  | cons y ys ih =>
    obtain ⟨l, rfl⟩ := hls y (by simp)
    have hih := ih (fun y' hmem => hls y' (by simp [hmem]))
    rw [List.map_cons, List.any_cons, cmpT_int k l, hih]
    by_cases h : k = l <;> simp [h]
theorem inV_atom_ms (s' : String) (hs'1 : s' ≠ "nil") (hs'2 : s' ≠ "true") (hs'3 : s' ≠ "false")
    (ms : List Term)
    (hms : ∀ m ∈ ms, ∃ s : String, m = Term.atom s ∧ s ≠ "nil" ∧ s ≠ "true" ∧ s ≠ "false") :
    inV (Term.atom s') (ms.map (fun m => cmpT (Term.atom s') m))
      = if (∃ m ∈ ms, m = Term.atom s') then Term.atom "true" else Term.atom "false" := by
  unfold inV
  rw [if_neg (by simp [hs'1])]
  rw [any_cmpT_atom s' hs'1 hs'2 hs'3 ms hms]
  rw [any_cmpT_atom_nil s' hs'1 hs'2 hs'3 ms hms]
  by_cases h : ∃ m ∈ ms, m = Term.atom s' <;> simp [h]
theorem inV_int_ls (k : Int) (ls : List Term)
    (hls : ∀ y ∈ ls, ∃ l : Int, y = Term.integer l) :
    inV (Term.integer k) (ls.map (fun y => cmpT (Term.integer k) y))
      = if (∃ y ∈ ls, y = Term.integer k) then Term.atom "true" else Term.atom "false" := by
  unfold inV
  rw [if_neg (by simp)]
  rw [any_cmpT_int k ls hls]
  rw [any_cmpT_int_nil k ls hls]
  by_cases h : ∃ y ∈ ls, y = Term.integer k <;> simp [h]


theorem inV_hit_enc (ps : List (Term × Term)) (x : Term) (ms ls : List Term)
    (hdom : Dom ps) (hnd1 : (ps.map Prod.fst).Nodup) (hndm : (ps.map Prod.snd).Nodup)
    (hms : ∀ m ∈ ms, ∃ s : String, m = Term.atom s ∧ s ≠ "nil" ∧ s ≠ "true" ∧ s ≠ "false")
    (hls : encsL ps ms = some ls)
    (hx : x = Term.atom "nil" ∨ x ∈ ps.map Prod.fst) :
    inV (match hit x ps with | some p => p.2 | none => Term.atom "nil")
        (ms.map (fun y => cmpT (match hit x ps with | some p => p.2 | none => Term.atom "nil") y))
      = inV x (ls.map (fun y => cmpT x y)) := by
  have hlsint : ∀ y ∈ ls, ∃ l : Int, y = Term.integer l := by
    intro y hy
    obtain ⟨q, hq, -, hq1⟩ := (encsL_mem ps ms ls hndm hls y).mp hy
    obtain ⟨l, hl⟩ := (hdom q hq).1
    exact ⟨l, by rw [← hq1, hl]⟩
  rcases hx with rfl | hmem
  · have hnone : hit (Term.atom "nil") ps = none := by
      cases h : hit (Term.atom "nil") ps with
      | none => rfl
      | some p =>
        exfalso
        obtain ⟨hp, hp1⟩ := hit_spec ps (Term.atom "nil") p h
        obtain ⟨n, hn⟩ := (hdom p hp).1
        have hcontra : (Term.atom "nil" : Term) = Term.integer n := hp1.trans hn
        simp at hcontra
    rw [hnone]
    simp [inV]
  · obtain ⟨p, hp, hxp⟩ := List.mem_map.mp hmem
    obtain ⟨s', hp2, hs'1, hs'2, hs'3⟩ := (hdom p hp).2
    obtain ⟨k, hp1⟩ := (hdom p hp).1
    have hhit : hit x ps = some p := hit_unique ps hnd1 x p hp hxp.symm
    rw [hhit]
    dsimp only
    rw [hp2]
    rw [show x = Term.integer k from by rw [← hxp, hp1]]
    rw [inV_atom_ms s' hs'1 hs'2 hs'3 ms hms, inV_int_ls k ls hlsint]
    by_cases h : ∃ m ∈ ms, m = Term.atom s'
    · have hy : ∃ y ∈ ls, y = Term.integer k := by
        rcases h with ⟨m, hmm, hme⟩
        refine ⟨p.1, ?_, hp1⟩
        have hp2in : p.2 ∈ ms := by rw [hp2, ← hme]; exact hmm
        exact (encsL_mem ps ms ls hndm hls p.1).mpr ⟨p, hp, hp2in, rfl⟩
      simp [h, hy]
    · have hy : ¬ ∃ y ∈ ls, y = Term.integer k := by
        intro hh
        apply h
        obtain ⟨y, hyy, hyk⟩ := hh
        obtain ⟨q, hq, hqms, hq1⟩ := (encsL_mem ps ms ls hndm hls y).mp hyy
        have hqp : q = p := nodup_fst_eq ps hnd1 q p hq hp (by rw [hq1, hyk]; exact hp1.symm)
        refine ⟨q.2, hqms, ?_⟩
        rw [hqp, hp2]
      simp [h, hy]


theorem orElse_true_cases {l r : Except Exception Term}
    (h : Lynx.Except.orElse l r = .ok (Term.atom "true")) :
    l = .ok (Term.atom "true") ∨ (l = .ok (Term.atom "false") ∧ r = .ok (Term.atom "true")) := by
  unfold Lynx.Except.orElse at h
  cases l with
  | error e => simp [Except.bind] at h
  | ok v =>
    cases v with
    | atom s =>
      by_cases h1 : s = "true"
      · left; rw [h1]
      · by_cases h2 : s = "false"
        · right
          rw [h2] at h ⊢
          simp at h
          exact ⟨rfl, h⟩
        · simp [h1, h2] at h
    | integer _ => simp at h
    | float _ => simp at h
    | reference _ => simp at h
    | function _ _ _ _ _ => simp at h
    | pid _ => simp at h
    | tuple _ => simp at h
    | map _ => simp at h
    | nil => simp at h
    | cons _ _ => simp at h
    | bitstring _ _ _ => simp at h


theorem eqeq_nil_true {x : Term}
    (h : Erlang.erlang.«=:=/2» x (Term.atom "nil") = .ok (Term.atom "true")) : x = Term.atom "nil" := by
  unfold Erlang.erlang.«=:=/2» at h
  injection h with he
  have hq : Term.equalExact (Term.fuel x (Term.atom "nil")) x (Term.atom "nil") = Bool.true := by
    by_cases hne : Term.equalExact (Term.fuel x (Term.atom "nil")) x (Term.atom "nil") = Bool.true
    · exact hne
    · rw [if_neg hne] at he
      exact absurd he (by simp [Term.false])
  rw [Term.equalExact_eq_decide] at hq
  exact (Term.compareExact_eq_atom x "nil").mp (of_decide_eq_true hq)


theorem eq2_int_true_cases {x : Term} {n : Int}
    (h : Erlang.erlang.«==/2» x (Term.integer n) = .ok (Term.atom "true")) :
    x = Term.integer n ∨ ∃ f : Lynx.Term.FiniteFloat, x = Term.float f ∧ f.toRat = (n : Rat) := by
  unfold Erlang.erlang.«==/2» at h
  injection h with he
  have hq : Term.equal (Term.fuel x (Term.integer n)) x (Term.integer n) = Bool.true := by
    by_cases hne : Term.equal (Term.fuel x (Term.integer n)) x (Term.integer n) = Bool.true
    · exact hne
    · rw [if_neg hne] at he
      exact absurd he (by simp [Term.false])
  rw [Term.equal_eq_decide] at hq
  have hc : Term.compare (Term.fuel x (Term.integer n)) x (Term.integer n) = .eq := of_decide_eq_true hq
  cases x with
  | integer m =>
    left
    simp only [Term.integer_compare_integer_eq] at hc
    rw [hc]
  | float f =>
    right
    refine ⟨f, rfl, ?_⟩
    simpa using hc
  | atom s => rw [compare_step] at hc; simp [Compare.compareStep] at hc
  | bitstring b l v => rw [compare_step] at hc; simp [Compare.compareStep] at hc
  | nil => rw [compare_step] at hc; simp [Compare.compareStep] at hc
  | cons a b => rw [compare_step] at hc; simp [Compare.compareStep] at hc
  | tuple a => rw [compare_step] at hc; simp [Compare.compareStep] at hc
  | map a => rw [compare_step] at hc; simp [Compare.compareStep] at hc
  | reference r => rw [compare_step] at hc; simp [Compare.compareStep] at hc
  | function a b c d e => rw [compare_step] at hc; simp [Compare.compareStep] at hc
  | pid p => rw [compare_step] at hc; simp [Compare.compareStep] at hc


theorem member_true_cases {x : Term} (ms : List Term)
    (h : «member?/2» x (T ms) = .ok (Term.atom "true")) :
    ∃ y ∈ ms, Erlang.erlang.«==/2» x y = .ok (Term.atom "true") := by
  induction ms with
  | nil => simp [«member?/2»] at h
  | cons y ys ih =>
    have h' := h
    simp only [T, Term.list_cons, «member?/2»] at h'
    rcases orElse_true_cases h' with h1 | ⟨h1, h2⟩
    · exact ⟨y, by simp, h1⟩
    · obtain ⟨y', hy', hh⟩ := ih (by simpa [T] using h2)
      exact ⟨y', by simp [hy'], hh⟩


noncomputable def hitN (subj : Term) (ps : List (Term × Term)) : Option (Term × Term) :=
  ps.find? (fun p => decide (Elixir.AshStrangler.Eval.«compare/3» (Term.atom "==") subj p.1 = .ok (Term.atom "true")))
noncomputable def hitTN (subj : Term) (ps : List (Term × Term)) : Term :=
  match hitN subj ps with
  | some p => Term.tuple #[Term.atom "match", p.2]
  | none => Term.atom "no_match"
theorem fvN_gen (d : Nat) (ctx subj : Term) (ps : List (Term × Term))
    (hl : ∀ p ∈ ps, Lit p.1)
    (hc : ∀ p ∈ ps, ∃ s : String, Elixir.AshStrangler.Eval.«compare/3» (Term.atom "==") subj p.1 = .ok (Term.atom s) ∧
        (s = "true" ∨ s = "false" ∨ s = "nil")) :
    Elixir.Enum.«find_value_list/3» (DT (d + 2)) (encP ps) (Term.atom "no_match") (caseClos ctx subj)
      = .ok (hitTN subj ps) := by
  induction ps with
  | nil => simp [encP, T, Elixir.Enum.«find_value_list/3», hitTN, hitN]
  | cons p ps ih =>
    obtain ⟨m, r⟩ := p
    obtain ⟨s, hs, hs3⟩ := hc (m, r) (by simp)
    have hcase := case_fun d ctx subj m r (hl (m, r) (by simp)) s hs hs3
    have ih' := ih (fun q hq => hl q (by simp [hq])) (fun q hq => hc q (by simp [hq]))
    simp only [encP, List.map_cons, T, Term.list_cons] at ih' ⊢
    simp [Term.list_cons, Elixir.Enum.«find_value_list/3», Lynx.Dispatcher.step, Lynx.Dispatcher.lookup, Lynx.Dispatcher.find]
    simp only [hcase]
    by_cases ht : s = "true"
    · simp [ht, hitTN, hitN, List.find?_cons, hs]
    · have hnt : ¬ Elixir.AshStrangler.Eval.«compare/3» (Term.atom "==") subj m = .ok (Term.atom "true") := by
        intro h
        rw [hs] at h
        injection h with h'
        exact ht (by simpa using h')
      simp [ht, hnt, hitTN, hitN, List.find?_cons] at ih' ⊢
      simp [ih']
theorem eval_caseN_gen (d : Nat) (n : String) (ps : List (Term × Term)) (ctx x : Term)
    (hsub : Elixir.AshStrangler.Eval.«eval/2» (DT (d + 2)) (refT n) ctx = .ok x)
    (hl : ∀ p ∈ ps, Lit p.1)
    (hr : ∀ p ∈ ps, Lit p.2)
    (hc : ∀ p ∈ ps, ∃ s : String, Elixir.AshStrangler.Eval.«compare/3» (Term.atom "==") x p.1 = .ok (Term.atom s) ∧
        (s = "true" ∨ s = "false" ∨ s = "nil")) :
    Elixir.AshStrangler.Eval.«eval/2» (DT (d + 3)) (scG n ps) ctx
      = .ok (match hitN x ps with | some p => p.2 | none => Term.atom "nil") := by
  have hfv := fvN_gen d ctx x ps hl hc
  rw [show d + 3 = (d + 2) + 1 from rfl, eval_succ_s]
  simp only [caseClos] at hfv
  simp [scG, Elixir.AshStrangler.Eval.«eval/2», Lynx.Dispatcher.step, Lynx.Term.getMapKeys, hsub, Elixir.Enum.«find_value/3», is_list_encP, hfv]
  cases hh : hitN x ps with
  | none => simp [hitTN, hh]
  | some p =>
    have hmem : p ∈ ps := by
      have := List.mem_of_find?_eq_some (show ps.find? (fun q => decide (Elixir.AshStrangler.Eval.«compare/3» (Term.atom "==") x q.1 = .ok (Term.atom "true"))) = some p from hh)
      exact this
    simp [hitTN, hh, eval_lit (d + 1) p.2 ctx (hr p hmem)]


theorem norm_float (f : Lynx.Term.FiniteFloat) :
    Elixir.AshStrangler.Eval.«normalize/1» (Term.float f) = .ok (Term.float f) := by
  simp [Elixir.AshStrangler.Eval.«normalize/1», Lynx.Term.getMapKeys, Erlang.erlang.«is_atom/1», Lynx.Except.guard, Lynx.Except.andAlso]
theorem cmp_float_int (f : Lynx.Term.FiniteFloat) (n : Int) :
    Elixir.AshStrangler.Eval.«compare/3» (Term.atom "==") (Term.float f) (Term.integer n)
      = .ok (Term.atom (if f.toRat = (n : Rat) then "true" else "false")) := by
  have hfl : NM (Term.float f) := by intro es h; cases h
  have hni : NM (Term.integer n) := by intro es h; cases h
  obtain ⟨s, hs, hiff⟩ := order_nm (Term.float f) (Term.integer n) hfl hni
  have hiff2 : (s = "eq") ↔ (f.toRat = (n : Rat)) := by
    rw [hiff]
    simp [Erlang.erlang.«==/2», Term.equal_eq_decide, Term.float_compare_integer_eq]
  simp only [Elixir.AshStrangler.Eval.«compare/3», norm_float, norm_int, bind, Except.bind]
  rw [hs]
  split
  · rename_i err heq
    exact absurd heq (by simp)
  · rename_i v heq
    by_cases h : f.toRat = (n : Rat)
    · have hvi : Term.atom s = v := by injection heq
      rw [← hvi]
      simp [h, hiff2.mpr h, Erlang.erlang.«==/2», eq2_atoms, Term.true]
    · have hvi : Term.atom s = v := by injection heq
      rw [← hvi]
      have hns : ¬ s = "eq" := fun e => h (hiff2.mp e)
      simp [h, hns, Erlang.erlang.«==/2», eq2_atoms, Term.false]


theorem norm_atom (s : String) :
    ∃ v : Term, Elixir.AshStrangler.Eval.«normalize/1» (Term.atom s) = .ok v ∧
      (v = Term.atom "nil" ∨ v = Term.atom "true" ∨ v = Term.atom "false" ∨
        ∃ b o h, v = Term.bitstring b o h) := by
  by_cases h1 : s = "nil"
  · subst h1
    refine ⟨Term.atom "nil", ?_, Or.inl rfl⟩
    simp [Elixir.AshStrangler.Eval.«normalize/1», Lynx.Except.guard, Lynx.Except.andAlso,
      Erlang.erlang.«is_atom/1», Erlang.erlang.«=:=/2», Erlang.erlang.«/=/2», Erlang.erlang.«=/=/2», Term.equalExact_eq_decide, Term.equal_eq_decide,
      Term.compareExact_eq_atom, Lynx.Term.getMapKeys]
  · by_cases h2 : s = "true"
    · subst h2
      refine ⟨Term.atom "true", ?_, Or.inr (Or.inl rfl)⟩
      simp [Elixir.AshStrangler.Eval.«normalize/1», Lynx.Except.guard, Lynx.Except.andAlso,
        Erlang.erlang.«is_atom/1», Erlang.erlang.«=:=/2», Erlang.erlang.«/=/2», Erlang.erlang.«=/=/2», Term.equalExact_eq_decide, Term.equal_eq_decide,
        Term.compareExact_eq_atom, Lynx.Term.getMapKeys, h1]
    · by_cases h3 : s = "false"
      · subst h3
        refine ⟨Term.atom "false", ?_, Or.inr (Or.inr (Or.inl rfl))⟩
        simp [Elixir.AshStrangler.Eval.«normalize/1», Lynx.Except.guard, Lynx.Except.andAlso,
          Erlang.erlang.«is_atom/1», Erlang.erlang.«=:=/2», Erlang.erlang.«/=/2», Erlang.erlang.«=/=/2», Term.equalExact_eq_decide, Term.equal_eq_decide,
          Term.compareExact_eq_atom, Lynx.Term.getMapKeys, h1, h2]
      · refine ⟨Term.bitstring s.toUTF8 0 (Term.Bitstring.valid_aligned s.toUTF8), ?_, Or.inr (Or.inr (Or.inr ⟨s.toUTF8, 0, Term.Bitstring.valid_aligned s.toUTF8, rfl⟩))⟩
        simp [Elixir.AshStrangler.Eval.«normalize/1», Lynx.Except.guard, Lynx.Except.andAlso,
          Erlang.erlang.«is_atom/1», Erlang.erlang.«=:=/2», Erlang.erlang.«/=/2», Erlang.erlang.«=/=/2»,
          Erlang.erlang.«atom_to_binary/1», Erlang.erlang.«atom_to_binary/2», Term.equalExact_eq_decide, Term.equal_eq_decide,
          Term.compareExact_eq_atom, Lynx.Term.getMapKeys, h1, h2, h3]


theorem eq2_bin_int_any {b : ByteArray} {l : Fin 8} {v : Lynx.Term.Bitstring.Valid b l} (n : Int) :
    Erlang.erlang.«==/2» (Term.bitstring b l v) (Term.integer n) = .ok Term.false := by
  simp [Erlang.erlang.«==/2», Term.equal_eq_decide]
  rw [Term.compare_step]
  simp [Term.Compare.compareStep]
theorem eq2_cons_int (a c : Term) (n : Int) :
    Erlang.erlang.«==/2» (Term.cons a c) (Term.integer n) = .ok Term.false := by
  simp [Erlang.erlang.«==/2», Term.equal_eq_decide]
  rw [Term.compare_step]
  simp [Term.Compare.compareStep]
theorem eq2_nil_int (n : Int) :
    Erlang.erlang.«==/2» Term.nil (Term.integer n) = .ok Term.false := by
  simp [Erlang.erlang.«==/2», Term.equal_eq_decide]
theorem eq2_tuple_int (a : Array Term) (n : Int) :
    Erlang.erlang.«==/2» (Term.tuple a) (Term.integer n) = .ok Term.false := by
  simp [Erlang.erlang.«==/2», Term.equal_eq_decide]
  rw [Term.compare_step]
  simp [Term.Compare.compareStep]
theorem eq2_map_int (a : List (Term × Term)) (n : Int) :
    Erlang.erlang.«==/2» (Term.map a) (Term.integer n) = .ok Term.false := by
  simp [Erlang.erlang.«==/2», Term.equal_eq_decide]
  rw [Term.compare_step]
  simp [Term.Compare.compareStep]


theorem eq2_reference_int (l : List Nat) (n : Int) :
    Erlang.erlang.«==/2» (Term.reference l) (Term.integer n) = .ok Term.false := by
  simp [Erlang.erlang.«==/2», Term.equal_eq_decide]
  rw [Term.compare_step]
  simp [Term.Compare.compareStep]
theorem eq2_function_int (ex : Bool) (md nm : String) (ar : Nat) (cap : Array Term) (n : Int) :
    Erlang.erlang.«==/2» (Term.function ex md nm ar cap) (Term.integer n) = .ok Term.false := by
  simp [Erlang.erlang.«==/2», Term.equal_eq_decide]
  rw [Term.compare_step]
  simp [Term.Compare.compareStep]
theorem eq2_pid_int (p : Lynx.PID) (n : Int) :
    Erlang.erlang.«==/2» (Term.pid p) (Term.integer n) = .ok Term.false := by
  simp [Erlang.erlang.«==/2», Term.equal_eq_decide]
  rw [Term.compare_step]
  simp [Term.Compare.compareStep]


theorem normalize_nil : Elixir.AshStrangler.Eval.«normalize/1» Term.nil = .ok Term.nil := by
  simp [Elixir.AshStrangler.Eval.«normalize/1», Lynx.Except.guard, Lynx.Except.andAlso,
    Erlang.erlang.«is_atom/1», Lynx.Term.getMapKeys]
theorem normalize_cons (a c : Term) :
    Elixir.AshStrangler.Eval.«normalize/1» (Term.cons a c) = .ok (Term.cons a c) := by
  simp [Elixir.AshStrangler.Eval.«normalize/1», Lynx.Except.guard, Lynx.Except.andAlso,
    Erlang.erlang.«is_atom/1», Lynx.Term.getMapKeys]
theorem normalize_tuple (a : Array Term) :
    Elixir.AshStrangler.Eval.«normalize/1» (Term.tuple a) = .ok (Term.tuple a) := by
  simp [Elixir.AshStrangler.Eval.«normalize/1», Lynx.Except.guard, Lynx.Except.andAlso,
    Erlang.erlang.«is_atom/1», Lynx.Term.getMapKeys]
theorem normalize_bits (b : ByteArray) (l : Fin 8) (v : Lynx.Term.Bitstring.Valid b l) :
    Elixir.AshStrangler.Eval.«normalize/1» (Term.bitstring b l v) = .ok (Term.bitstring b l v) := by
  simp [Elixir.AshStrangler.Eval.«normalize/1», Lynx.Except.guard, Lynx.Except.andAlso,
    Erlang.erlang.«is_atom/1», Lynx.Term.getMapKeys]
theorem normalize_function (ex : Bool) (md nm : String) (ar : Nat) (cap : Array Term) :
    Elixir.AshStrangler.Eval.«normalize/1» (Term.function ex md nm ar cap) = .ok (Term.function ex md nm ar cap) := by
  simp [Elixir.AshStrangler.Eval.«normalize/1», Lynx.Except.guard, Lynx.Except.andAlso,
    Erlang.erlang.«is_atom/1», Lynx.Term.getMapKeys]
theorem normalize_pid (p : Lynx.PID) :
    Elixir.AshStrangler.Eval.«normalize/1» (Term.pid p) = .ok (Term.pid p) := by
  simp [Elixir.AshStrangler.Eval.«normalize/1», Lynx.Except.guard, Lynx.Except.andAlso,
    Erlang.erlang.«is_atom/1», Lynx.Term.getMapKeys]
theorem normalize_reference (l : List Nat) :
    Elixir.AshStrangler.Eval.«normalize/1» (Term.reference l) = .ok (Term.reference l) := by
  simp [Elixir.AshStrangler.Eval.«normalize/1», Lynx.Except.guard, Lynx.Except.andAlso,
    Erlang.erlang.«is_atom/1», Lynx.Term.getMapKeys]


theorem hitN_nil_none (ps : List (Term × Term)) : hitN (Term.atom "nil") ps = none := by
  induction ps with
  | nil => simp [hitN]
  | cons p ps ih =>
    have hne : ¬ (Elixir.AshStrangler.Eval.«compare/3» (Term.atom "==") (Term.atom "nil") p.1 = .ok (Term.atom "true")) := by
      rw [cmp_nil_l]; simp
    have hall : ∀ (a b : Term), (a, b) ∈ ps → ¬ (Elixir.AshStrangler.Eval.«compare/3» (Term.atom "==") (Term.atom "nil") a = .ok (Term.atom "true")) := by
      intro a b h; rw [cmp_nil_l]; simp
    simp [hitN, hne, ih]
    exact hall
theorem hitN_int_eq (ps : List (Term × Term)) (hall : ∀ q ∈ ps, ∃ m : Int, q.1 = Term.integer m)
    (hnd : (ps.map Prod.fst).Nodup) (n : Int) (p : Term × Term) (hp : p ∈ ps) (hp1 : p.1 = Term.integer n) :
    hitN (Term.integer n) ps = some p := by
  induction ps with
  | nil => cases hp
  | cons q qs ih =>
    have hmc := hnd
    rw [List.map_cons] at hmc
    have hnd1 : Prod.fst q ∉ qs.map Prod.fst := (List.nodup_cons.mp hmc).1
    have hnd2 : (qs.map Prod.fst).Nodup := (List.nodup_cons.mp hmc).2
    by_cases hpq : p = q
    · have hp1q : q.1 = Term.integer n := by rw [← hpq]; exact hp1
      have hdec : decide (Elixir.AshStrangler.Eval.«compare/3» (Term.atom "==") (Term.integer n) q.1 = .ok (Term.atom "true")) = Bool.true := by
        rw [hp1q, cmp_ii_eq n n]
        simp
      simp [hitN, hdec]
      rw [hpq]
    · have hp' : p ∈ qs := by
        rcases List.mem_cons.mp hp with h | h
        · exact absurd h hpq
        · exact h
      obtain ⟨m, hm⟩ := hall q (by simp)
      have hnm : n ≠ m := by
        intro e
        have hmem : Prod.fst p ∈ qs.map Prod.fst := List.mem_map.mpr ⟨p, hp', rfl⟩
        have hq1 : Prod.fst q = Prod.fst p := by rw [hm, ← e, ← hp1]
        rw [← hq1] at hmem
        exact hnd1 hmem
      have hdec : decide (Elixir.AshStrangler.Eval.«compare/3» (Term.atom "==") (Term.integer n) q.1 = .ok (Term.atom "true")) = Bool.false := by
        rw [hm, cmp_ii_eq n m]
        simp [hnm]
      simp only [hitN, List.find?] at ⊢
      simp [hdec]
      exact ih (fun r hr => hall r (by simp [hr])) hnd2 hp'


theorem hitN_float_eq (ps : List (Term × Term)) (hall : ∀ q ∈ ps, ∃ m : Int, q.1 = Term.integer m)
    (hnd : (ps.map Prod.fst).Nodup) (f : Lynx.Term.FiniteFloat) (n : Int) (p : Term × Term)
    (hp : p ∈ ps) (hp1 : p.1 = Term.integer n) (hf : f.toRat = (n : Rat)) :
    hitN (Term.float f) ps = some p := by
  induction ps with
  | nil => cases hp
  | cons q qs ih =>
    have hmc := hnd
    rw [List.map_cons] at hmc
    have hnd1 : Prod.fst q ∉ qs.map Prod.fst := (List.nodup_cons.mp hmc).1
    have hnd2 : (qs.map Prod.fst).Nodup := (List.nodup_cons.mp hmc).2
    by_cases hpq : p = q
    · have hq1 : q.1 = Term.integer n := by rw [← hpq]; exact hp1
      have hdec : decide (Elixir.AshStrangler.Eval.«compare/3» (Term.atom "==") (Term.float f) q.1 = .ok (Term.atom "true")) = Bool.true := by
        rw [hq1, cmp_float_int f n]
        simp [hf]
      simp [hitN, hdec]
      rw [hpq]
    · have hp' : p ∈ qs := by
        rcases List.mem_cons.mp hp with h | h
        · exact absurd h hpq
        · exact h
      obtain ⟨m, hm⟩ := hall q (by simp)
      have hnm : n ≠ m := by
        intro e
        have hmem : Prod.fst p ∈ qs.map Prod.fst := List.mem_map.mpr ⟨p, hp', rfl⟩
        have hq1 : Prod.fst q = Prod.fst p := by rw [hm, ← e, ← hp1]
        rw [← hq1] at hmem
        exact hnd1 hmem
      have hfm : f.toRat ≠ (m : Rat) := by
        intro e
        apply hnm
        rw [hf] at e
        exact_mod_cast e
      have hdec : decide (Elixir.AshStrangler.Eval.«compare/3» (Term.atom "==") (Term.float f) q.1 = .ok (Term.atom "true")) = Bool.false := by
        rw [hm, cmp_float_int f m]
        simp [hfm]
      simp only [hitN, List.find?] at ⊢
      simp [hdec]
      exact ih (fun r hr => hall r (by simp [hr])) hnd2 hp'


theorem cmp_hitN_enc_int (ps : List (Term × Term)) (m : Term) (n : Int) (p : Term × Term)
    (hdom : Dom ps) (hnd1 : (ps.map Prod.fst).Nodup) (hndm : (ps.map Prod.snd).Nodup)
    (hm : ∃ s : String, m = Term.atom s ∧ s ≠ "nil" ∧ s ≠ "true" ∧ s ≠ "false")
    (henc : encT ps m ≠ Term.atom "nil")
    (hp : p ∈ ps) (hp1 : p.1 = Term.integer n) :
    Elixir.AshStrangler.Eval.«compare/3» (Term.atom "==")
        (match hitN (Term.integer n) ps with | some q => q.2 | none => Term.atom "nil") m
      = Elixir.AshStrangler.Eval.«compare/3» (Term.atom "==") (Term.integer n) (encT ps m) := by
  obtain ⟨s, rfl, hs1, hs2, hs3⟩ := hm
  have hall : ∀ q ∈ ps, ∃ k : Int, q.1 = Term.integer k := fun q hq => (hdom q hq).1
  have hhit : hitN (Term.integer n) ps = some p := hitN_int_eq ps hall hnd1 n p hp hp1
  obtain ⟨q, hq, hq2, hqenc⟩ : ∃ q : Term × Term, q ∈ ps ∧ q.2 = Term.atom s ∧ encT ps (Term.atom s) = q.1 := by
    unfold encT at henc ⊢
    cases h : hit (Term.atom s) (swapP ps) with
    | none => simp [h] at henc
    | some q' =>
      obtain ⟨hmem', hq'1⟩ := hit_spec (swapP ps) (Term.atom s) q' h
      obtain ⟨q, hq, hqq⟩ := List.mem_map.mp hmem'
      have hq'eq : q' = (q.2, q.1) := hqq.symm
      have hm2 : (Term.atom s : Term) = q.2 := by rw [hq'1, hq'eq]
      refine ⟨q, hq, hm2.symm, ?_⟩
      simp [h, hq'eq]
  obtain ⟨s', hp2, hs'1, hs'2, hs'3⟩ := (hdom p hp).2
  obtain ⟨l, hq1⟩ := (hdom q hq).1
  have hiff : (s' = s) ↔ (n = l) := by
    have e1 : (s' = s) ↔ p.2 = q.2 := by rw [hp2, hq2]; simp
    have e2 : p.2 = q.2 ↔ p = q := by
      constructor
      · intro h; exact nodup_snd_eq ps hndm p q hp hq h
      · intro h; rw [h]
    have e3 : p = q ↔ p.1 = q.1 := by
      constructor
      · intro h; rw [h]
      · intro h; exact nodup_fst_eq ps hnd1 p q hp hq h
    have e4 : p.1 = q.1 ↔ n = l := by rw [hp1, hq1]; simp
    exact e1.trans (e2.trans (e3.trans e4))
  rw [hhit]
  dsimp only
  rw [hp2, hqenc, hq1]
  rw [cmp_aa_eq s' s hs'1 hs'2 hs'3 hs1 hs2 hs3, cmp_ii_eq n l]
  by_cases hc : s' = s
  · have hnl : n = l := hiff.mp hc
    simp [hc, hnl]
  · have hnl : ¬ n = l := fun hh => hc (hiff.mpr hh)
    simp [hc, hnl]

theorem cmp_hitN_enc_float (ps : List (Term × Term)) (m : Term) (f : Lynx.Term.FiniteFloat) (n : Int) (p : Term × Term)
    (hdom : Dom ps) (hnd1 : (ps.map Prod.fst).Nodup) (hndm : (ps.map Prod.snd).Nodup)
    (hm : ∃ s : String, m = Term.atom s ∧ s ≠ "nil" ∧ s ≠ "true" ∧ s ≠ "false")
    (henc : encT ps m ≠ Term.atom "nil")
    (hp : p ∈ ps) (hp1 : p.1 = Term.integer n) (hf : f.toRat = (n : Rat)) :
    Elixir.AshStrangler.Eval.«compare/3» (Term.atom "==")
        (match hitN (Term.float f) ps with | some q => q.2 | none => Term.atom "nil") m
      = Elixir.AshStrangler.Eval.«compare/3» (Term.atom "==") (Term.float f) (encT ps m) := by
  obtain ⟨s, rfl, hs1, hs2, hs3⟩ := hm
  have hall : ∀ q ∈ ps, ∃ k : Int, q.1 = Term.integer k := fun q hq => (hdom q hq).1
  have hhit : hitN (Term.float f) ps = some p := hitN_float_eq ps hall hnd1 f n p hp hp1 hf
  obtain ⟨q, hq, hq2, hqenc⟩ : ∃ q : Term × Term, q ∈ ps ∧ q.2 = Term.atom s ∧ encT ps (Term.atom s) = q.1 := by
    unfold encT at henc ⊢
    cases h : hit (Term.atom s) (swapP ps) with
    | none => simp [h] at henc
    | some q' =>
      obtain ⟨hmem', hq'1⟩ := hit_spec (swapP ps) (Term.atom s) q' h
      obtain ⟨q, hq, hqq⟩ := List.mem_map.mp hmem'
      have hq'eq : q' = (q.2, q.1) := hqq.symm
      have hm2 : (Term.atom s : Term) = q.2 := by rw [hq'1, hq'eq]
      refine ⟨q, hq, hm2.symm, ?_⟩
      simp [h, hq'eq]
  obtain ⟨s', hp2, hs'1, hs'2, hs'3⟩ := (hdom p hp).2
  obtain ⟨l, hq1⟩ := (hdom q hq).1
  have hiff : (s' = s) ↔ (n = l) := by
    have e1 : (s' = s) ↔ p.2 = q.2 := by rw [hp2, hq2]; simp
    have e2 : p.2 = q.2 ↔ p = q := by
      constructor
      · intro h; exact nodup_snd_eq ps hndm p q hp hq h
      · intro h; rw [h]
    have e3 : p = q ↔ p.1 = q.1 := by
      constructor
      · intro h; rw [h]
      · intro h; exact nodup_fst_eq ps hnd1 p q hp hq h
    have e4 : p.1 = q.1 ↔ n = l := by rw [hp1, hq1]; simp
    exact e1.trans (e2.trans (e3.trans e4))
  rw [hhit]
  dsimp only
  rw [hp2, hqenc, hq1]
  rw [cmp_aa_eq s' s hs'1 hs'2 hs'3 hs1 hs2 hs3, cmp_float_int f l]
  by_cases hc : s' = s
  · have hnl : n = l := hiff.mp hc
    have hr : f.toRat = (l : Rat) := by rw [hf, hnl]
    simp [hc, hr]
  · have hnl : ¬ n = l := fun hh => hc (hiff.mpr hh)
    have hr : f.toRat ≠ (l : Rat) := by
      intro e
      apply hnl
      rw [hf] at e
      exact_mod_cast e
    simp [hc, hr]


theorem cmpT_float (f : Lynx.Term.FiniteFloat) (l : Int) :
    cmpT (Term.float f) (Term.integer l) = Term.atom (if f.toRat = (l : Rat) then "true" else "false") := by
  simp [cmpT, cmp_float_int f l]

theorem any_cmpT_float (f : Lynx.Term.FiniteFloat) (ls : List Term)
    (hls : ∀ y ∈ ls, ∃ l : Int, y = Term.integer l) :
    (ls.map (fun y => cmpT (Term.float f) y)).any (fun r => decide (r = Term.atom "true"))
      = decide (∃ y ∈ ls, Elixir.AshStrangler.Eval.«compare/3» (Term.atom "==") (Term.float f) y = .ok (Term.atom "true")) := by
  induction ls with
  | nil => simp
  | cons y ys ih =>
    obtain ⟨l, rfl⟩ := hls y (by simp)
    have hih := ih (fun y' hmem => hls y' (by simp [hmem]))
    rw [List.map_cons, List.any_cons, cmpT_float f l, hih]
    by_cases h : f.toRat = (l : Rat)
    · have hc : Elixir.AshStrangler.Eval.«compare/3» (Term.atom "==") (Term.float f) (Term.integer l) = .ok (Term.atom "true") := by
        rw [cmp_float_int f l]; simp [h]
      simp [h, hc]
    · have hc : Elixir.AshStrangler.Eval.«compare/3» (Term.atom "==") (Term.float f) (Term.integer l) ≠ .ok (Term.atom "true") := by
        rw [cmp_float_int f l]; simp [h]
      simp [h, hc]

theorem any_cmpT_float_nil (f : Lynx.Term.FiniteFloat) (ls : List Term)
    (hls : ∀ y ∈ ls, ∃ l : Int, y = Term.integer l) :
    (ls.map (fun y => cmpT (Term.float f) y)).any (fun r => decide (r = Term.atom "nil")) = Bool.false := by
  induction ls with
  | nil => simp
  | cons y ys ih =>
    obtain ⟨l, rfl⟩ := hls y (by simp)
    have hih := ih (fun y' hmem => hls y' (by simp [hmem]))
    rw [List.map_cons, List.any_cons, cmpT_float f l, hih]
    by_cases h : f.toRat = (l : Rat) <;> simp [h]

theorem inV_float_ls (f : Lynx.Term.FiniteFloat) (ls : List Term)
    (hls : ∀ y ∈ ls, ∃ l : Int, y = Term.integer l) :
    inV (Term.float f) (ls.map (fun y => cmpT (Term.float f) y))
      = if (∃ y ∈ ls, Elixir.AshStrangler.Eval.«compare/3» (Term.atom "==") (Term.float f) y = .ok (Term.atom "true"))
        then Term.atom "true" else Term.atom "false" := by
  unfold inV
  rw [if_neg (by simp)]
  rw [any_cmpT_float f ls hls]
  rw [any_cmpT_float_nil f ls hls]
  by_cases h : ∃ y ∈ ls, Elixir.AshStrangler.Eval.«compare/3» (Term.atom "==") (Term.float f) y = .ok (Term.atom "true") <;> simp [h]

theorem inV_hitN_enc_int (ps : List (Term × Term)) (n : Int) (p : Term × Term) (ms ls : List Term)
    (hdom : Dom ps) (hnd1 : (ps.map Prod.fst).Nodup) (hndm : (ps.map Prod.snd).Nodup)
    (hms : ∀ m ∈ ms, ∃ s : String, m = Term.atom s ∧ s ≠ "nil" ∧ s ≠ "true" ∧ s ≠ "false")
    (hls : encsL ps ms = some ls)
    (hp : p ∈ ps) (hp1 : p.1 = Term.integer n) :
    inV (match hitN (Term.integer n) ps with | some q => q.2 | none => Term.atom "nil")
        (ms.map (fun y => cmpT (match hitN (Term.integer n) ps with | some q => q.2 | none => Term.atom "nil") y))
      = inV (Term.integer n) (ls.map (fun y => cmpT (Term.integer n) y)) := by
  have hall : ∀ q ∈ ps, ∃ k : Int, q.1 = Term.integer k := fun q hq => (hdom q hq).1
  have hlsint : ∀ y ∈ ls, ∃ l : Int, y = Term.integer l := by
    intro y hy
    obtain ⟨q, hq, -, hq1⟩ := (encsL_mem ps ms ls hndm hls y).mp hy
    obtain ⟨l, hl⟩ := (hdom q hq).1
    exact ⟨l, by rw [← hq1, hl]⟩
  obtain ⟨s', hp2, hs'1, hs'2, hs'3⟩ := (hdom p hp).2
  have hhit : hitN (Term.integer n) ps = some p := hitN_int_eq ps hall hnd1 n p hp hp1
  rw [hhit]
  dsimp only
  rw [hp2]
  rw [inV_atom_ms s' hs'1 hs'2 hs'3 ms hms, inV_int_ls n ls hlsint]
  by_cases h : ∃ m ∈ ms, m = Term.atom s'
  · have hy : ∃ y ∈ ls, y = Term.integer n := by
      rcases h with ⟨m, hmm, hme⟩
      refine ⟨p.1, ?_, hp1⟩
      have hp2in : p.2 ∈ ms := by rw [hp2, ← hme]; exact hmm
      exact (encsL_mem ps ms ls hndm hls p.1).mpr ⟨p, hp, hp2in, rfl⟩
    simp [h, hy]
  · have hy : ¬ ∃ y ∈ ls, y = Term.integer n := by
      intro hh
      apply h
      obtain ⟨y, hyy, hyn⟩ := hh
      obtain ⟨q, hq, hqms, hq1⟩ := (encsL_mem ps ms ls hndm hls y).mp hyy
      have hqp : q = p := nodup_fst_eq ps hnd1 q p hq hp (by rw [hq1, hyn]; exact hp1.symm)
      refine ⟨q.2, hqms, ?_⟩
      rw [hqp, hp2]
    simp [h, hy]

theorem inV_hitN_enc_float (ps : List (Term × Term)) (f : Lynx.Term.FiniteFloat) (n : Int) (p : Term × Term) (ms ls : List Term)
    (hdom : Dom ps) (hnd1 : (ps.map Prod.fst).Nodup) (hndm : (ps.map Prod.snd).Nodup)
    (hms : ∀ m ∈ ms, ∃ s : String, m = Term.atom s ∧ s ≠ "nil" ∧ s ≠ "true" ∧ s ≠ "false")
    (hls : encsL ps ms = some ls)
    (hp : p ∈ ps) (hp1 : p.1 = Term.integer n) (hf : f.toRat = (n : Rat)) :
    inV (match hitN (Term.float f) ps with | some q => q.2 | none => Term.atom "nil")
        (ms.map (fun y => cmpT (match hitN (Term.float f) ps with | some q => q.2 | none => Term.atom "nil") y))
      = inV (Term.float f) (ls.map (fun y => cmpT (Term.float f) y)) := by
  have hall : ∀ q ∈ ps, ∃ k : Int, q.1 = Term.integer k := fun q hq => (hdom q hq).1
  have hlsint : ∀ y ∈ ls, ∃ l : Int, y = Term.integer l := by
    intro y hy
    obtain ⟨q, hq, -, hq1⟩ := (encsL_mem ps ms ls hndm hls y).mp hy
    obtain ⟨l, hl⟩ := (hdom q hq).1
    exact ⟨l, by rw [← hq1, hl]⟩
  obtain ⟨s', hp2, hs'1, hs'2, hs'3⟩ := (hdom p hp).2
  have hhit : hitN (Term.float f) ps = some p := hitN_float_eq ps hall hnd1 f n p hp hp1 hf
  rw [hhit]
  dsimp only
  rw [hp2]
  rw [inV_atom_ms s' hs'1 hs'2 hs'3 ms hms, inV_float_ls f ls hlsint]
  have hiff : (∃ m ∈ ms, m = Term.atom s')
      ↔ (∃ y ∈ ls, Elixir.AshStrangler.Eval.«compare/3» (Term.atom "==") (Term.float f) y = .ok (Term.atom "true")) := by
    constructor
    · rintro ⟨m, hmm, hme⟩
      have hp2in : p.2 ∈ ms := by rw [hp2, ← hme]; exact hmm
      have hmem : p.1 ∈ ls := (encsL_mem ps ms ls hndm hls p.1).mpr ⟨p, hp, hp2in, rfl⟩
      refine ⟨p.1, hmem, ?_⟩
      rw [hp1, cmp_float_int f n]; simp [hf]
    · rintro ⟨y, hyy, hyc⟩
      obtain ⟨q, hq, hqms, hq1⟩ := (encsL_mem ps ms ls hndm hls y).mp hyy
      obtain ⟨l, hl⟩ := (hdom q hq).1
      have hyl : y = Term.integer l := by rw [← hq1, hl]
      have hc : Elixir.AshStrangler.Eval.«compare/3» (Term.atom "==") (Term.float f) y = .ok (Term.atom "true") := hyc
      rw [hyl, cmp_float_int f l] at hc
      have hfl : f.toRat = (l : Rat) := by
        by_cases h : f.toRat = (l : Rat)
        · exact h
        · exfalso
          simp [h] at hc
      have hnl : n = l := by
        have : (n : Rat) = (l : Rat) := by rw [← hf, hfl]
        exact_mod_cast this
      have hqp : q = p := nodup_fst_eq ps hnd1 q p hq hp (by rw [hl, ← hnl]; exact hp1.symm)
      exact ⟨q.2, hqms, by rw [hqp, hp2]⟩
  by_cases h : ∃ m ∈ ms, m = Term.atom s'
  · have hy : ∃ y ∈ ls, Elixir.AshStrangler.Eval.«compare/3» (Term.atom "==") (Term.float f) y = .ok (Term.atom "true") := hiff.mp h
    rw [if_pos h, if_pos hy]
  · have hy : ¬ ∃ y ∈ ls, Elixir.AshStrangler.Eval.«compare/3» (Term.atom "==") (Term.float f) y = .ok (Term.atom "true") := fun hh => h (hiff.mpr hh)
    rw [if_neg h, if_neg hy]


theorem fwd_cmp_genN (d : Nat) (ps : List (Term × Term)) (x lit res : Term) (hp : Plain x)
    (hl : ∀ p ∈ ps, Lit p.1)
    (hr : ∀ p ∈ ps, Lit p.2)
    (hc : ∀ p ∈ ps, ∃ s : String, Elixir.AshStrangler.Eval.«compare/3» (Term.atom "==") x p.1 = .ok (Term.atom s) ∧
        (s = "true" ∨ s = "false" ∨ s = "nil"))
    (hlt : Lit lit) (hltne : lit ≠ Term.atom "nil")
    (hcmp : Elixir.AshStrangler.Eval.«compare/3» (Term.atom "==")
        (match hitN x ps with | some p => p.2 | none => Term.atom "nil") lit = .ok res) :
    Elixir.AshStrangler.Eval.«forward/3» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 14))
      (decLGC ps (cmpCall (Term.atom "==") (scG "c" ps) lit)) (Term.map [(Term.atom "c", x)]) optsT
      = .ok res := by
  have hcase := eval_caseN_gen (d + 10) "c" ps (ctxF x) x (ref_c (d + 10) x hp) hl hr hc
  simp (config := {maxSteps := 600000}) [decLGC, Elixir.AshStrangler.Eval.«forward/3», Elixir.Enum.«find_value/2», Elixir.Enum.«find_value/3», Elixir.Keyword.«get_lazy/3», Elixir.Enum.«find_value_list/3», Elixir.AshStrangler.Eval.«context/2», Lynx.Except.andAlso, Lynx.Except.orElse, Elixir.AshStrangler.Eval.«-forward/3-fun-0-/2», Elixir.AshStrangler.Eval.«-forward/3-fun-1-/2», forbidden_plain "c" x hp, Elixir.Keyword.«get/2», Elixir.Keyword.«get/3», Lynx.Term.mapLookup, Lynx.Term.getMapKeys, Lynx.Dispatcher.step, optsT, Erlang.erlang.«is_function/2», Erlang.erlang.«is_list/1», Erlang.lists.«keyfind/3», Lynx.Except.tryWith_ok]
  have hne : cmpCall (Term.atom "==") (scG "c" ps) lit ≠ Term.atom "nil" := by simp [cmpCall]
  have hscg : scG "c" ps ≠ Term.atom "nil" := by simp [scG]
  have hlit : Elixir.AshStrangler.Eval.«eval/2» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 13)) lit (ctxF x) = .ok lit :=
    eval_lit (d + 12) lit (ctxF x) hlt
  simp [hne, hcmp]
  exact eval_cmp_eq_gen (d + 11) (ctxF x) (scG "c" ps) lit
    (match hitN x ps with | some p => p.2 | none => Term.atom "nil") lit res hscg hltne hcase hlit hcmp

theorem orig_cmp_genN (d : Nat) (ps : List (Term × Term)) (x lit res : Term) (hp : Plain x)
    (hl : ∀ p ∈ ps, Lit p.1)
    (hr : ∀ p ∈ ps, Lit p.2)
    (hc : ∀ p ∈ ps, ∃ s : String, Elixir.AshStrangler.Eval.«compare/3» (Term.atom "==") x p.1 = .ok (Term.atom s) ∧
        (s = "true" ∨ s = "false" ∨ s = "nil"))
    (hlt : Lit lit) (hltne : lit ≠ Term.atom "nil")
    (hcmp : Elixir.AshStrangler.Eval.«compare/3» (Term.atom "==")
        (match hitN x ps with | some p => p.2 | none => Term.atom "nil") lit = .ok res) :
    Elixir.AshStrangler.Laws.TranslateDecodePlanTest.«orig/4» (DT (d + 14)) (encP ps)
      (Term.atom "==") lit x = .ok res := by
  have hlens : Elixir.AshStrangler.Lens.«decode_lens/2» (DT (d + 14))
      (Term.map [(Term.atom "__struct__", Term.atom "Elixir.AshStrangler.Decode"),
        (Term.atom "__spark_metadata__", Term.atom "nil"), (Term.atom "because", Term.atom "nil"),
        (Term.atom "read_only?", Term.atom "false"), (Term.atom "attribute", Term.atom "a"),
        (Term.atom "from", Term.atom "c"), (Term.atom "values", encP ps)])
      (encP ps) = .ok (decLG ps) := lens_bridge (d + 2) ps
  simp only [Elixir.AshStrangler.Laws.TranslateDecodePlanTest.«orig/4», Elixir.AshStrangler.Laws.TranslateDecodePlanTest.«lens/1»,
    decEntryG, pure_ok, bind_ok, bind, Except.bind]
  rw [hlens] <;> simp only [bind_ok, bind, Except.bind]
  simp [decLG, decLGC, Lynx.Term.getMapKeys, Elixir.AshStrangler.Laws.TranslateDecodePlanTest.«cmpx/3», cmpCall,
    Erlang.erlang.«is_map/1», Lynx.Except.guard, Lynx.Except.tryWith_ok, Erlang.maps.«update/3»,
    Term.mapPut, Term.mapLookup, Term.equalExact, Lynx.Term.equalExact_eq_decide]
  exact fwd_cmp_genN d ps x lit res hp hl hr hc hlt hltne hcmp

theorem fwd_in_genN (d : Nat) (ps : List (Term × Term)) (x : Term) (ls : List Term) (hp : Plain x)
    (hl : ∀ p ∈ ps, Lit p.1)
    (hr : ∀ p ∈ ps, Lit p.2)
    (hc : ∀ p ∈ ps, ∃ s : String, Elixir.AshStrangler.Eval.«compare/3» (Term.atom "==") x p.1 = .ok (Term.atom s) ∧
        (s = "true" ∨ s = "false" ∨ s = "nil"))
    (hls : ∀ y ∈ ls, Lit y)
    (hcl : ∀ y ∈ ls, ∃ r, Elixir.AshStrangler.Eval.«compare/3» (Term.atom "==")
        (match hitN x ps with | some p => p.2 | none => Term.atom "nil") y = .ok r) :
    Elixir.AshStrangler.Eval.«forward/3» (DT (d + 14))
      (decLGC ps (inCall (scG "c" ps) (T ls))) (Term.map [(Term.atom "c", x)]) optsT
      = .ok (inV (match hitN x ps with | some p => p.2 | none => Term.atom "nil")
          (ls.map (fun y => cmpT (match hitN x ps with | some p => p.2 | none => Term.atom "nil") y))) := by
  have hcase := eval_caseN_gen (d + 10) "c" ps (ctxF x) x (ref_c (d + 10) x hp) hl hr hc
  simp (config := {maxSteps := 600000}) [decLGC, Elixir.AshStrangler.Eval.«forward/3», Elixir.Enum.«find_value/2», Elixir.Enum.«find_value/3», Elixir.Keyword.«get_lazy/3», Elixir.Enum.«find_value_list/3», Elixir.AshStrangler.Eval.«context/2», Lynx.Except.andAlso, Lynx.Except.orElse, Elixir.AshStrangler.Eval.«-forward/3-fun-0-/2», Elixir.AshStrangler.Eval.«-forward/3-fun-1-/2», forbidden_plain "c" x hp, Elixir.Keyword.«get/2», Elixir.Keyword.«get/3», Lynx.Term.mapLookup, Lynx.Term.getMapKeys, Lynx.Dispatcher.step, optsT, Erlang.erlang.«is_function/2», Erlang.erlang.«is_list/1», Erlang.lists.«keyfind/3», Lynx.Except.tryWith_ok]
  have hne : inCall (scG "c" ps) (T ls) ≠ Term.atom "nil" := by simp [inCall]
  simp [hne]
  exact eval_in_gen (d + 11) (ctxF x) (scG "c" ps)
    (match hitN x ps with | some p => p.2 | none => Term.atom "nil") ls hcase hls hcl

theorem orig_in_genN (d : Nat) (ps : List (Term × Term)) (x : Term) (ls : List Term) (hp : Plain x)
    (hl : ∀ p ∈ ps, Lit p.1)
    (hr : ∀ p ∈ ps, Lit p.2)
    (hc : ∀ p ∈ ps, ∃ s : String, Elixir.AshStrangler.Eval.«compare/3» (Term.atom "==") x p.1 = .ok (Term.atom s) ∧
        (s = "true" ∨ s = "false" ∨ s = "nil"))
    (hls : ∀ y ∈ ls, Lit y)
    (hcl : ∀ y ∈ ls, ∃ r, Elixir.AshStrangler.Eval.«compare/3» (Term.atom "==")
        (match hitN x ps with | some p => p.2 | none => Term.atom "nil") y = .ok r) :
    Elixir.AshStrangler.Laws.TranslateDecodePlanTest.«orig/4» (DT (d + 14)) (encP ps)
      (Term.atom "in") (T ls) x = .ok (inV (match hitN x ps with | some p => p.2 | none => Term.atom "nil")
          (ls.map (fun y => cmpT (match hitN x ps with | some p => p.2 | none => Term.atom "nil") y))) := by
  have hlens : Elixir.AshStrangler.Lens.«decode_lens/2» (DT (d + 14))
      (Term.map [(Term.atom "__struct__", Term.atom "Elixir.AshStrangler.Decode"),
        (Term.atom "__spark_metadata__", Term.atom "nil"), (Term.atom "because", Term.atom "nil"),
        (Term.atom "read_only?", Term.atom "false"), (Term.atom "attribute", Term.atom "a"),
        (Term.atom "from", Term.atom "c"), (Term.atom "values", encP ps)])
      (encP ps) = .ok (decLG ps) := lens_bridge (d + 2) ps
  simp only [Elixir.AshStrangler.Laws.TranslateDecodePlanTest.«orig/4», Elixir.AshStrangler.Laws.TranslateDecodePlanTest.«lens/1»,
    decEntryG, pure_ok, bind_ok, bind, Except.bind]
  rw [hlens] <;> simp only [bind_ok, bind, Except.bind]
  simp [decLG, decLGC, Lynx.Term.getMapKeys, Elixir.AshStrangler.Laws.TranslateDecodePlanTest.«cmpx/3», cmpCall, inCall,
    Erlang.erlang.«is_map/1», Lynx.Except.guard, Lynx.Except.tryWith_ok, Erlang.maps.«update/3»,
    Term.mapPut, Term.mapLookup, Term.equalExact, Lynx.Term.equalExact_eq_decide]
  exact fwd_in_genN d ps x ls hp hl hr hc hls hcl


theorem do_true {f : Except Lynx.Exception Lynx.Term} {g : Term → Except Lynx.Exception Lynx.Term}
    (h : (do let v ← f; g v) = .ok Term.true) : ∃ v, f = .ok v ∧ g v = .ok Term.true := by
  cases f with
  | error e => simp [bind, Except.bind] at h
  | ok v => exact ⟨v, rfl, h⟩

theorem decode_rewrite_exact_req (t m ms x : Term)
    (requires : «decode_rewrite_exact:requires/4» t m ms x = .ok Term.true) :
    ∃ (ps : List (Term × Term)) (ls : List Term),
      t = encP ps ∧ ms = T ls ∧ Dom ps
      ∧ (∃ s : String, m = Term.atom s ∧ s ≠ "nil" ∧ s ≠ "true" ∧ s ≠ "false")
      ∧ (∀ l ∈ ls, ∃ s : String, l = Term.atom s ∧ s ≠ "nil" ∧ s ≠ "true" ∧ s ≠ "false")
      ∧ (keysL ps).Nodup ∧ (modsL ps).Nodup
      ∧ encT ps m ≠ Term.atom "nil"
      ∧ encsL ps ls ≠ none
      ∧ (x = Term.atom "nil" ∨ ∃ y ∈ keysL ps, Erlang.erlang.«==/2» x y = .ok (Term.atom "true")) := by
  rw [show «decode_rewrite_exact:requires/4» t m ms x
      = Lynx.Except.andAlso
        (Lynx.Except.andAlso
          (Lynx.Except.andAlso
            (Lynx.Except.andAlso
              (Lynx.Except.andAlso
                (Lynx.Except.andAlso
                  (Lynx.Except.andAlso («table?/1» t)
                    (do
                      let _4 ← «legs/1» t
                      «distinct?/1» _4)
                    Bool.true)
                  (do
                    let _7 ← «mods/1» t
                    «distinct?/1» _7)
                  Bool.true)
                («mod?/1» m) Bool.true)
              («mods?/1» ms) Bool.true)
            (do
              let _14 ← «enc/2» t m
              Erlang.erlang.«/=/2» _14 (Lynx.Term.atom "nil"))
            Bool.true)
          (do
            let _17 ← «encs/2» t ms
            Erlang.erlang.«/=/2» _17 (Lynx.Term.atom "error"))
          Bool.true)
        (Lynx.Except.orElse (Erlang.erlang.«=:=/2» x (Lynx.Term.atom "nil")) do
          let _20 ← «legs/1» t
          «member?/2» x _20)
        Bool.true from rfl] at requires
  obtain ⟨h6, hor⟩ := andAlso_true_b Bool.true _ _ requires
  obtain ⟨h5, hencs⟩ := andAlso_true_b Bool.true _ _ h6
  obtain ⟨h4, henc⟩ := andAlso_true_b Bool.true _ _ h5
  obtain ⟨h3, hmodsT⟩ := andAlso_true_b Bool.true _ _ h4
  obtain ⟨h2, hmodT⟩ := andAlso_true_b Bool.true _ _ h3
  obtain ⟨h1, hmodsd⟩ := andAlso_true_b Bool.true _ _ h2
  obtain ⟨htable, hlegsd⟩ := andAlso_true_b Bool.true _ _ h1
  obtain ⟨ps, rfl, hdom⟩ := table_of_dom t htable
  obtain ⟨s, hsm, hs1, hs2, hs3⟩ := mod_atom (x := m) hmodT
  obtain ⟨ls, rfl, hls⟩ := mods_of_dom ms hmodsT
  have hcm : Canonical m := by rw [hsm]; exact Canonical.atom s
  have hcms : ∀ l ∈ ls, Canonical l := fun l hl => by
    obtain ⟨s', hs', -, -, -⟩ := hls l hl
    rw [hs']; exact Canonical.atom s'
  have hcp : ∀ p ∈ ps, Canonical p.2 := fun p hp => by
    obtain ⟨s', hs', -, -, -⟩ := (hdom p hp).2
    rw [hs']; exact Canonical.atom s'
  have hsc1 : ∀ y ∈ keysL ps, Sc y := fun y hy => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy
    obtain ⟨n, hn⟩ := (hdom p hp).1
    exact Or.inl ⟨n, hn⟩
  have hsc2 : ∀ z ∈ modsL ps, Sc z := fun z hz => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hz
    obtain ⟨s', hs', -, -, -⟩ := (hdom p hp).2
    exact Or.inr (Or.inl ⟨s', hs'⟩)
  have hnd1 : (keysL ps).Nodup := by
    obtain ⟨v, hv, hd⟩ := do_true hlegsd
    rw [legs_bridge ps] at hv
    injection hv with hv'
    rw [← hv'] at hd
    by_cases h : (keysL ps).Nodup
    · exact h
    · exfalso
      rw [distinct_gen hsc1] at hd
      injection hd with hb
      simp [boolT, h] at hb
  have hnd2 : (modsL ps).Nodup := by
    obtain ⟨v, hv, hd⟩ := do_true hmodsd
    rw [mods_bridge ps] at hv
    injection hv with hv'
    rw [← hv'] at hd
    by_cases h : (modsL ps).Nodup
    · exact h
    · exfalso
      rw [distinct_gen hsc2] at hd
      injection hd with hb
      simp [boolT, h] at hb
  have hne' : encT ps m ≠ Term.atom "nil" := by
    obtain ⟨v, hv, hne⟩ := do_true henc
    rw [enc_gen ps m hcm hcp] at hv
    injection hv with hv'
    rw [← hv'] at hne
    intro h
    rw [h] at hne
    simp [Erlang.erlang.«/=/2», Term.equal_eq_decide] at hne
  have hsome : encsL ps ls ≠ none := by
    obtain ⟨v, hv, hne2⟩ := do_true hencs
    rw [encs_bridge ps ls hdom hcms] at hv
    injection hv with hv'
    have hne2' : v ≠ Term.atom "error" := by
      intro h
      rw [h] at hne2
      simp [Erlang.erlang.«/=/2», Term.equal_eq_decide] at hne2
    intro h
    rw [h] at hv'
    simp at hv'
    exact hne2' hv'.symm
  have hxcase : x = Term.atom "nil" ∨
      ∃ y ∈ keysL ps, Erlang.erlang.«==/2» x y = .ok (Term.atom "true") := by
    rcases orElse_true_cases hor with h1 | ⟨-, h2⟩
    · left; exact eqeq_nil_true h1
    · right
      obtain ⟨v, hv, hm⟩ := do_true h2
      rw [legs_bridge ps] at hv
      injection hv with hv'
      rw [← hv'] at hm
      exact member_true_cases (keysL ps) hm
  exact ⟨ps, ls, rfl, rfl, hdom, ⟨s, hsm, hs1, hs2, hs3⟩, hls, hnd1, hnd2, hne', hsome, hxcase⟩


theorem plain_float (f : Lynx.Term.FiniteFloat) : Plain (Term.float f) := by
  unfold Plain
  simp [Lynx.Term.getMapKeys]

theorem decode_rewrite_exact_nil (ps : List (Term × Term)) (ls ls' : List Term) (m : Term)
    (hdom : Dom ps) (hmod : ∃ s : String, m = Term.atom s ∧ s ≠ "nil" ∧ s ≠ "true" ∧ s ≠ "false")
    (hlsA : ∀ l ∈ ls, ∃ s : String, l = Term.atom s ∧ s ≠ "nil" ∧ s ≠ "true" ∧ s ≠ "false")
    (hnd1 : (ps.map Prod.fst).Nodup) (hnd2 : (ps.map Prod.snd).Nodup)
    (hne : encT ps m ≠ Term.atom "nil") (hls' : encsL ps ls = some ls')
    (dm : Nat) :
    Lynx.apply «decode_rewrite_exact:ensures/4» Erlang.program.fun_table (dm + 14) (encP ps) m (T ls) (Term.atom "nil")
      = .ok Term.true := by
  obtain ⟨s, hsm, hs1, hs2, hs3⟩ := hmod
  have hscm : Sc m := by rw [hsm]; exact Or.inr (Or.inl ⟨s, rfl⟩)
  have hmlit_m : Lit m := lit_of_sc hscm
  have hmne : m ≠ Term.atom "nil" := by
    intro h; rw [hsm] at h; exact hs1 (by injection h)
  have hmnotlist : Erlang.erlang.«is_list/1» m = .ok (Term.atom "false") := by
    rw [hsm]; simp [Erlang.erlang.«is_list/1»]
  have hscm_ex : ∃ s : String, m = Term.atom s ∧ s ≠ "nil" ∧ s ≠ "true" ∧ s ≠ "false" := ⟨s, hsm, hs1, hs2, hs3⟩
  have hcp : ∀ p ∈ ps, Canonical p.2 := fun p hp => by
    obtain ⟨s', hs', -, -, -⟩ := (hdom p hp).2
    rw [hs']; exact Canonical.atom s'
  have hcs1 : ∀ p ∈ ps, Sc p.1 := fun p hp => by
    obtain ⟨n, hn⟩ := (hdom p hp).1
    exact Or.inl ⟨n, hn⟩
  have hcs2 : ∀ p ∈ ps, Sc p.2 := fun p hp => by
    obtain ⟨s', hs', -, -, -⟩ := (hdom p hp).2
    exact Or.inr (Or.inl ⟨s', hs'⟩)
  have hlit1 : ∀ p ∈ ps, Lit p.1 := fun p hp => lit_of_sc (hcs1 p hp)
  have hlit2 : ∀ p ∈ ps, Lit p.2 := fun p hp => lit_of_sc (hcs2 p hp)
  have hmlit : ∀ l ∈ ls, Lit l := fun l hl => lit_of_sc (by
    obtain ⟨s', hs', -, -, -⟩ := hlsA l hl
    exact Or.inr (Or.inl ⟨s', hs'⟩))
  have hcharge : ∀ p ∈ ps, ∃ s' : String,
      Elixir.AshStrangler.Eval.«compare/3» (Term.atom "==") (Term.atom "nil") p.1 = .ok (Term.atom s') ∧
        (s' = "true" ∨ s' = "false" ∨ s' = "nil") := by
    intro p hp
    obtain ⟨n, hn⟩ := (hdom p hp).1
    refine ⟨"nil", ?_, Or.inr (Or.inr rfl)⟩
    rw [hn]; exact cmp_nil_l "==" (Term.integer n)
  have hcmp1 : Elixir.AshStrangler.Eval.«compare/3» (Term.atom "==")
      (match hitN (Term.atom "nil") ps with | some q => q.2 | none => Term.atom "nil") m = .ok (Term.atom "nil") := by
    rw [hitN_nil_none]; dsimp only
    exact cmp_nil_l "==" m
  have h1 : Elixir.AshStrangler.Laws.TranslateDecodePlanTest.«orig/4» (DT (dm + 14)) (encP ps)
      (Term.atom "==") m (Term.atom "nil") = .ok (Term.atom "nil") :=
    orig_cmp_genN dm ps (Term.atom "nil") m (Term.atom "nil") (plain_of_sc sc_nil) hlit1 hlit2 hcharge hmlit_m hmne hcmp1
  have hlt_enc : Lit (encT ps m) := by
    rcases encT_dom ps m hdom with h | ⟨n, hn⟩
    · rw [h]; exact lit_of_sc sc_nil
    · rw [hn]; exact lit_of_sc (Or.inl ⟨n, rfl⟩)
  have hcmp2 : Elixir.AshStrangler.Eval.«compare/3» (Term.atom "==") (Term.atom "nil") (encT ps m) = .ok (Term.atom "nil") :=
    cmp_nil_l "==" (encT ps m)
  have h2 : Elixir.AshStrangler.Laws.TranslateDecodePlanTest.«rewritten/4» (DT (dm + 14)) (encP ps)
      (Term.atom "==") m (Term.atom "nil") = .ok (Term.atom "nil") :=
    rewritten_cmp_gen dm ps (Term.atom "nil") m (Term.atom "nil") hdom hscm_ex hmnotlist hcp hcs1 hcs2 hnd2 hnd1 hne (plain_of_sc sc_nil) hlt_enc hne hcmp2
  have hcl1 : ∀ y ∈ ls, ∃ r, Elixir.AshStrangler.Eval.«compare/3» (Term.atom "==")
      (match hitN (Term.atom "nil") ps with | some q => q.2 | none => Term.atom "nil") y = .ok r := by
    intro y hy
    rw [hitN_nil_none]; dsimp only
    exact ⟨_, cmp_nil_l "==" y⟩
  have h3 : Elixir.AshStrangler.Laws.TranslateDecodePlanTest.«orig/4» (DT (dm + 14)) (encP ps)
      (Term.atom "in") (T ls) (Term.atom "nil")
      = .ok (inV (match hitN (Term.atom "nil") ps with | some q => q.2 | none => Term.atom "nil")
          (ls.map (fun y => cmpT (match hitN (Term.atom "nil") ps with | some q => q.2 | none => Term.atom "nil") y))) :=
    orig_in_genN dm ps (Term.atom "nil") ls (plain_of_sc sc_nil) hlit1 hlit2 hcharge hmlit hcl1
  have hmls' : ∀ y ∈ ls', Lit y := fun y hy => by
    obtain ⟨q, hq, -, hq1⟩ := (encsL_mem ps ls ls' hnd2 hls' y).mp hy
    obtain ⟨l, hl⟩ := (hdom q hq).1
    rw [← hq1, hl]
    exact lit_of_sc (Or.inl ⟨l, rfl⟩)
  have hcl2 : ∀ y ∈ ls', ∃ r, Elixir.AshStrangler.Eval.«compare/3» (Term.atom "==") (Term.atom "nil") y = .ok r := by
    intro y hy
    exact ⟨_, cmp_nil_l "==" y⟩
  have h4 : Elixir.AshStrangler.Laws.TranslateDecodePlanTest.«rewritten/4» (DT (dm + 14)) (encP ps)
      (Term.atom "in") (T ls) (Term.atom "nil")
      = .ok (inV (Term.atom "nil") (ls'.map (fun y => cmpT (Term.atom "nil") y))) :=
    rewritten_in_gen dm ps (Term.atom "nil") ls ls' hdom hlsA hcs1 hcs2 hnd2 hnd1 hls' (plain_of_sc sc_nil) hmls' hcl2
  simp only [Lynx.apply, «decode_rewrite_exact:ensures/4»]
  rw [h1, h2, h3, h4]
  simp [hitN_nil_none, inV, eqeq_self, Lynx.Except.andAlso, bind, Except.bind]


theorem decode_rewrite_exact_int (ps : List (Term × Term)) (ls ls' : List Term) (m : Term) (n : Int) (p : Term × Term)
    (hdom : Dom ps) (hmod : ∃ s : String, m = Term.atom s ∧ s ≠ "nil" ∧ s ≠ "true" ∧ s ≠ "false")
    (hlsA : ∀ l ∈ ls, ∃ s : String, l = Term.atom s ∧ s ≠ "nil" ∧ s ≠ "true" ∧ s ≠ "false")
    (hnd1 : (ps.map Prod.fst).Nodup) (hnd2 : (ps.map Prod.snd).Nodup)
    (hne : encT ps m ≠ Term.atom "nil") (hls' : encsL ps ls = some ls')
    (hp : p ∈ ps) (hp1 : p.1 = Term.integer n) (dm : Nat) :
    Lynx.apply «decode_rewrite_exact:ensures/4» Erlang.program.fun_table (dm + 14) (encP ps) m (T ls) (Term.integer n)
      = .ok Term.true := by
  obtain ⟨s, hsm, hs1, hs2, hs3⟩ := hmod
  have hscm : Sc m := by rw [hsm]; exact Or.inr (Or.inl ⟨s, rfl⟩)
  have hmlit_m : Lit m := lit_of_sc hscm
  have hmne : m ≠ Term.atom "nil" := by
    intro h; rw [hsm] at h; exact hs1 (by injection h)
  have hmnotlist : Erlang.erlang.«is_list/1» m = .ok (Term.atom "false") := by
    rw [hsm]; simp [Erlang.erlang.«is_list/1»]
  have hscm_ex : ∃ s : String, m = Term.atom s ∧ s ≠ "nil" ∧ s ≠ "true" ∧ s ≠ "false" := ⟨s, hsm, hs1, hs2, hs3⟩
  have hcp : ∀ q ∈ ps, Canonical q.2 := fun q hq => by
    obtain ⟨s', hs', -, -, -⟩ := (hdom q hq).2
    rw [hs']; exact Canonical.atom s'
  have hcs1 : ∀ q ∈ ps, Sc q.1 := fun q hq => by
    obtain ⟨n', hn'⟩ := (hdom q hq).1
    exact Or.inl ⟨n', hn'⟩
  have hcs2 : ∀ q ∈ ps, Sc q.2 := fun q hq => by
    obtain ⟨s', hs', -, -, -⟩ := (hdom q hq).2
    exact Or.inr (Or.inl ⟨s', hs'⟩)
  have hlit1 : ∀ q ∈ ps, Lit q.1 := fun q hq => lit_of_sc (hcs1 q hq)
  have hlit2 : ∀ q ∈ ps, Lit q.2 := fun q hq => lit_of_sc (hcs2 q hq)
  have hmlit : ∀ l ∈ ls, Lit l := fun l hl => lit_of_sc (by
    obtain ⟨s', hs', -, -, -⟩ := hlsA l hl
    exact Or.inr (Or.inl ⟨s', hs'⟩))
  have hxsc : Sc (Term.integer n) := Or.inl ⟨n, rfl⟩
  have hhall : ∀ q ∈ ps, ∃ k : Int, q.1 = Term.integer k := fun q hq => (hdom q hq).1
  have hhit : hitN (Term.integer n) ps = some p := hitN_int_eq ps hhall hnd1 n p hp hp1
  have hcharge : ∀ q ∈ ps, ∃ s' : String,
      Elixir.AshStrangler.Eval.«compare/3» (Term.atom "==") (Term.integer n) q.1 = .ok (Term.atom s') ∧
        (s' = "true" ∨ s' = "false" ∨ s' = "nil") := by
    intro q hq
    obtain ⟨k, hk⟩ := (hdom q hq).1
    refine ⟨if n = k then "true" else "false", ?_, ?_⟩
    · rw [hk, cmp_ii_eq n k]
    · by_cases h : n = k <;> simp [h]
  rcases encT_dom ps m hdom with hnil | ⟨l, hl⟩
  · exact absurd hnil hne
  · have hcmp1 : Elixir.AshStrangler.Eval.«compare/3» (Term.atom "==")
        (match hitN (Term.integer n) ps with | some q => q.2 | none => Term.atom "nil") m
        = .ok (Term.atom (if n = l then "true" else "false")) := by
      rw [cmp_hitN_enc_int ps m n p hdom hnd1 hnd2 hscm_ex hne hp hp1, hl, cmp_ii_eq n l]
    have h1 : Elixir.AshStrangler.Laws.TranslateDecodePlanTest.«orig/4» (DT (dm + 14)) (encP ps)
        (Term.atom "==") m (Term.integer n) = .ok (Term.atom (if n = l then "true" else "false")) :=
      orig_cmp_genN dm ps (Term.integer n) m _ (plain_of_sc hxsc) hlit1 hlit2 hcharge hmlit_m hmne hcmp1
    have hlt_enc : Lit (encT ps m) := by rw [hl]; exact lit_of_sc (Or.inl ⟨l, rfl⟩)
    have hcmp2 : Elixir.AshStrangler.Eval.«compare/3» (Term.atom "==") (Term.integer n) (encT ps m)
        = .ok (Term.atom (if n = l then "true" else "false")) := by
      rw [hl, cmp_ii_eq n l]
    have h2 : Elixir.AshStrangler.Laws.TranslateDecodePlanTest.«rewritten/4» (DT (dm + 14)) (encP ps)
        (Term.atom "==") m (Term.integer n) = .ok (Term.atom (if n = l then "true" else "false")) :=
      rewritten_cmp_gen dm ps (Term.integer n) m _ hdom hscm_ex hmnotlist hcp hcs1 hcs2 hnd2 hnd1 hne (plain_of_sc hxsc) hlt_enc hne hcmp2
    obtain ⟨s', hp2, hs'1, hs'2, hs'3⟩ := (hdom p hp).2
    have hcl1 : ∀ y ∈ ls, ∃ r, Elixir.AshStrangler.Eval.«compare/3» (Term.atom "==")
        (match hitN (Term.integer n) ps with | some q => q.2 | none => Term.atom "nil") y = .ok r := by
      intro y hy
      rw [hhit]; dsimp only; rw [hp2]
      obtain ⟨sy, ysy, hy1, hy2, hy3⟩ := hlsA y hy
      exact ⟨Term.atom (if s' = sy then "true" else "false"), by
        rw [ysy, cmp_aa_eq s' sy hs'1 hs'2 hs'3 hy1 hy2 hy3]⟩
    have h3 : Elixir.AshStrangler.Laws.TranslateDecodePlanTest.«orig/4» (DT (dm + 14)) (encP ps)
        (Term.atom "in") (T ls) (Term.integer n)
        = .ok (inV (match hitN (Term.integer n) ps with | some q => q.2 | none => Term.atom "nil")
            (ls.map (fun y => cmpT (match hitN (Term.integer n) ps with | some q => q.2 | none => Term.atom "nil") y))) :=
      orig_in_genN dm ps (Term.integer n) ls (plain_of_sc hxsc) hlit1 hlit2 hcharge hmlit hcl1
    have hmls' : ∀ y ∈ ls', Lit y := fun y hy => by
      obtain ⟨q, hq, -, hq1⟩ := (encsL_mem ps ls ls' hnd2 hls' y).mp hy
      obtain ⟨l2, hl2⟩ := (hdom q hq).1
      rw [← hq1, hl2]
      exact lit_of_sc (Or.inl ⟨l2, rfl⟩)
    have hcl2 : ∀ y ∈ ls', ∃ r, Elixir.AshStrangler.Eval.«compare/3» (Term.atom "==") (Term.integer n) y = .ok r := by
      intro y hy
      obtain ⟨q, hq, -, hq1⟩ := (encsL_mem ps ls ls' hnd2 hls' y).mp hy
      obtain ⟨l2, hl2⟩ := (hdom q hq).1
      refine ⟨Term.atom (if n = l2 then "true" else "false"), ?_⟩
      rw [← hq1, hl2, cmp_ii_eq n l2]
    have h4 : Elixir.AshStrangler.Laws.TranslateDecodePlanTest.«rewritten/4» (DT (dm + 14)) (encP ps)
        (Term.atom "in") (T ls) (Term.integer n)
        = .ok (inV (Term.integer n) (ls'.map (fun y => cmpT (Term.integer n) y))) :=
      rewritten_in_gen dm ps (Term.integer n) ls ls' hdom hlsA hcs1 hcs2 hnd2 hnd1 hls' (plain_of_sc hxsc) hmls' hcl2
    simp only [Lynx.apply, «decode_rewrite_exact:ensures/4»]
    rw [h1, h2, h3, h4]
    rw [inV_hitN_enc_int ps n p ls ls' hdom hnd1 hnd2 hlsA hls' hp hp1]
    simp [eqeq_self, Lynx.Except.andAlso, bind, Except.bind]


theorem decode_rewrite_exact_float (ps : List (Term × Term)) (ls ls' : List Term) (m : Term)
    (f : Lynx.Term.FiniteFloat) (n : Int) (p : Term × Term)
    (hdom : Dom ps) (hmod : ∃ s : String, m = Term.atom s ∧ s ≠ "nil" ∧ s ≠ "true" ∧ s ≠ "false")
    (hlsA : ∀ l ∈ ls, ∃ s : String, l = Term.atom s ∧ s ≠ "nil" ∧ s ≠ "true" ∧ s ≠ "false")
    (hnd1 : (ps.map Prod.fst).Nodup) (hnd2 : (ps.map Prod.snd).Nodup)
    (hne : encT ps m ≠ Term.atom "nil") (hls' : encsL ps ls = some ls')
    (hp : p ∈ ps) (hp1 : p.1 = Term.integer n) (hf : f.toRat = (n : Rat)) (dm : Nat) :
    Lynx.apply «decode_rewrite_exact:ensures/4» Erlang.program.fun_table (dm + 14) (encP ps) m (T ls) (Term.float f)
      = .ok Term.true := by
  obtain ⟨s, hsm, hs1, hs2, hs3⟩ := hmod
  have hscm : Sc m := by rw [hsm]; exact Or.inr (Or.inl ⟨s, rfl⟩)
  have hmlit_m : Lit m := lit_of_sc hscm
  have hmne : m ≠ Term.atom "nil" := by
    intro h; rw [hsm] at h; exact hs1 (by injection h)
  have hmnotlist : Erlang.erlang.«is_list/1» m = .ok (Term.atom "false") := by
    rw [hsm]; simp [Erlang.erlang.«is_list/1»]
  have hscm_ex : ∃ s : String, m = Term.atom s ∧ s ≠ "nil" ∧ s ≠ "true" ∧ s ≠ "false" := ⟨s, hsm, hs1, hs2, hs3⟩
  have hcp : ∀ q ∈ ps, Canonical q.2 := fun q hq => by
    obtain ⟨s', hs', -, -, -⟩ := (hdom q hq).2
    rw [hs']; exact Canonical.atom s'
  have hcs1 : ∀ q ∈ ps, Sc q.1 := fun q hq => by
    obtain ⟨n', hn'⟩ := (hdom q hq).1
    exact Or.inl ⟨n', hn'⟩
  have hcs2 : ∀ q ∈ ps, Sc q.2 := fun q hq => by
    obtain ⟨s', hs', -, -, -⟩ := (hdom q hq).2
    exact Or.inr (Or.inl ⟨s', hs'⟩)
  have hlit1 : ∀ q ∈ ps, Lit q.1 := fun q hq => lit_of_sc (hcs1 q hq)
  have hlit2 : ∀ q ∈ ps, Lit q.2 := fun q hq => lit_of_sc (hcs2 q hq)
  have hmlit : ∀ l ∈ ls, Lit l := fun l hl => lit_of_sc (by
    obtain ⟨s', hs', -, -, -⟩ := hlsA l hl
    exact Or.inr (Or.inl ⟨s', hs'⟩))
  have hp_float : Plain (Term.float f) := plain_float f
  have hhall : ∀ q ∈ ps, ∃ k : Int, q.1 = Term.integer k := fun q hq => (hdom q hq).1
  have hhit : hitN (Term.float f) ps = some p := hitN_float_eq ps hhall hnd1 f n p hp hp1 hf
  have hcharge : ∀ q ∈ ps, ∃ s' : String,
      Elixir.AshStrangler.Eval.«compare/3» (Term.atom "==") (Term.float f) q.1 = .ok (Term.atom s') ∧
        (s' = "true" ∨ s' = "false" ∨ s' = "nil") := by
    intro q hq
    obtain ⟨k, hk⟩ := (hdom q hq).1
    refine ⟨if f.toRat = (k : Rat) then "true" else "false", ?_, ?_⟩
    · rw [hk, cmp_float_int f k]
    · by_cases h : f.toRat = (k : Rat) <;> simp [h]
  rcases encT_dom ps m hdom with hnil | ⟨l, hl⟩
  · exact absurd hnil hne
  · have hcmp1 : Elixir.AshStrangler.Eval.«compare/3» (Term.atom "==")
        (match hitN (Term.float f) ps with | some q => q.2 | none => Term.atom "nil") m
        = .ok (Term.atom (if f.toRat = (l : Rat) then "true" else "false")) := by
      rw [cmp_hitN_enc_float ps m f n p hdom hnd1 hnd2 hscm_ex hne hp hp1 hf, hl, cmp_float_int f l]
    have h1 : Elixir.AshStrangler.Laws.TranslateDecodePlanTest.«orig/4» (DT (dm + 14)) (encP ps)
        (Term.atom "==") m (Term.float f) = .ok (Term.atom (if f.toRat = (l : Rat) then "true" else "false")) :=
      orig_cmp_genN dm ps (Term.float f) m _ hp_float hlit1 hlit2 hcharge hmlit_m hmne hcmp1
    have hlt_enc : Lit (encT ps m) := by rw [hl]; exact lit_of_sc (Or.inl ⟨l, rfl⟩)
    have hcmp2 : Elixir.AshStrangler.Eval.«compare/3» (Term.atom "==") (Term.float f) (encT ps m)
        = .ok (Term.atom (if f.toRat = (l : Rat) then "true" else "false")) := by
      rw [hl, cmp_float_int f l]
    have h2 : Elixir.AshStrangler.Laws.TranslateDecodePlanTest.«rewritten/4» (DT (dm + 14)) (encP ps)
        (Term.atom "==") m (Term.float f) = .ok (Term.atom (if f.toRat = (l : Rat) then "true" else "false")) :=
      rewritten_cmp_gen dm ps (Term.float f) m _ hdom hscm_ex hmnotlist hcp hcs1 hcs2 hnd2 hnd1 hne hp_float hlt_enc hne hcmp2
    obtain ⟨s', hp2, hs'1, hs'2, hs'3⟩ := (hdom p hp).2
    have hcl1 : ∀ y ∈ ls, ∃ r, Elixir.AshStrangler.Eval.«compare/3» (Term.atom "==")
        (match hitN (Term.float f) ps with | some q => q.2 | none => Term.atom "nil") y = .ok r := by
      intro y hy
      rw [hhit]; dsimp only; rw [hp2]
      obtain ⟨sy, ysy, hy1, hy2, hy3⟩ := hlsA y hy
      exact ⟨Term.atom (if s' = sy then "true" else "false"), by
        rw [ysy, cmp_aa_eq s' sy hs'1 hs'2 hs'3 hy1 hy2 hy3]⟩
    have h3 : Elixir.AshStrangler.Laws.TranslateDecodePlanTest.«orig/4» (DT (dm + 14)) (encP ps)
        (Term.atom "in") (T ls) (Term.float f)
        = .ok (inV (match hitN (Term.float f) ps with | some q => q.2 | none => Term.atom "nil")
            (ls.map (fun y => cmpT (match hitN (Term.float f) ps with | some q => q.2 | none => Term.atom "nil") y))) :=
      orig_in_genN dm ps (Term.float f) ls hp_float hlit1 hlit2 hcharge hmlit hcl1
    have hmls' : ∀ y ∈ ls', Lit y := fun y hy => by
      obtain ⟨q, hq, -, hq1⟩ := (encsL_mem ps ls ls' hnd2 hls' y).mp hy
      obtain ⟨l2, hl2⟩ := (hdom q hq).1
      rw [← hq1, hl2]
      exact lit_of_sc (Or.inl ⟨l2, rfl⟩)
    have hcl2 : ∀ y ∈ ls', ∃ r, Elixir.AshStrangler.Eval.«compare/3» (Term.atom "==") (Term.float f) y = .ok r := by
      intro y hy
      obtain ⟨q, hq, -, hq1⟩ := (encsL_mem ps ls ls' hnd2 hls' y).mp hy
      obtain ⟨l2, hl2⟩ := (hdom q hq).1
      refine ⟨Term.atom (if f.toRat = (l2 : Rat) then "true" else "false"), ?_⟩
      rw [← hq1, hl2, cmp_float_int f l2]
    have h4 : Elixir.AshStrangler.Laws.TranslateDecodePlanTest.«rewritten/4» (DT (dm + 14)) (encP ps)
        (Term.atom "in") (T ls) (Term.float f)
        = .ok (inV (Term.float f) (ls'.map (fun y => cmpT (Term.float f) y))) :=
      rewritten_in_gen dm ps (Term.float f) ls ls' hdom hlsA hcs1 hcs2 hnd2 hnd1 hls' hp_float hmls' hcl2
    simp only [Lynx.apply, «decode_rewrite_exact:ensures/4»]
    rw [h1, h2, h3, h4]
    rw [inV_hitN_enc_float ps f n p ls ls' hdom hnd1 hnd2 hlsA hls' hp hp1 hf]
    simp [eqeq_self, Lynx.Except.andAlso, bind, Except.bind]


theorem decode_rewrite_exact_law (t m ms x : Term)
    (requires : «decode_rewrite_exact:requires/4» t m ms x = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «decode_rewrite_exact:ensures/4» Erlang.program.fun_table depth t m ms x
        = .ok Term.true := by
  obtain ⟨ps, ls, rfl, rfl, hdom, hmod, hlsA, hnd1, hnd2, hne, hsome, hxcase⟩ :=
    decode_rewrite_exact_req t m ms x requires
  obtain ⟨ls', hls'⟩ : ∃ ls', encsL ps ls = some ls' := by
    cases h : encsL ps ls with
    | none => exact absurd h hsome
    | some l => exact ⟨l, rfl⟩
  refine ⟨14, fun depth hd14 => ?_⟩
  obtain ⟨dm, rfl⟩ : ∃ dm, depth = dm + 14 := ⟨depth - 14, by omega⟩
  rcases hxcase with hnil | ⟨y, hy, hxy⟩
  · rw [hnil]
    exact decode_rewrite_exact_nil ps ls ls' m hdom hmod hlsA hnd1 hnd2 hne hls' dm
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy
    obtain ⟨n, hn⟩ := (hdom p hp).1
    have hxy' : Erlang.erlang.«==/2» x (Term.integer n) = .ok (Term.atom "true") := by
      rw [← hn]; exact hxy
    rcases eq2_int_true_cases hxy' with hxint | ⟨f, hxf, hf⟩
    · rw [hxint]
      exact decode_rewrite_exact_int ps ls ls' m n p hdom hmod hlsA hnd1 hnd2 hne hls' hp hn dm
    · rw [hxf]
      exact decode_rewrite_exact_float ps ls ls' m f n p hdom hmod hlsA hnd1 hnd2 hne hls' hp hn hf dm


theorem eq2_nil_true {x : Term}
    (h : Erlang.erlang.«==/2» x (Term.atom "nil") = .ok (Term.atom "true")) : x = Term.atom "nil" := by
  unfold Erlang.erlang.«==/2» at h
  injection h with he
  have hq : Term.equal (Term.fuel x (Term.atom "nil")) x (Term.atom "nil") = Bool.true := by
    by_cases hne : Term.equal (Term.fuel x (Term.atom "nil")) x (Term.atom "nil") = Bool.true
    · exact hne
    · rw [if_neg hne] at he
      exact absurd he (by simp [Term.false])
  rw [Term.equal_eq_decide] at hq
  exact (Term.compare_eq_atom x "nil").mp (of_decide_eq_true hq)

theorem hitN_none_of_not_mem (ps : List (Term × Term)) (n : Int) (hdom : Dom ps)
    (hn : ∀ p ∈ ps, p.1 ≠ Term.integer n) : hitN (Term.integer n) ps = none := by
  induction ps with
  | nil => simp [hitN]
  | cons p ps ih =>
    obtain ⟨k, hk⟩ := (hdom p (by simp)).1
    have hne : n ≠ k := by
      intro h
      exact hn p (by simp) (by rw [hk, h])
    have hdec : decide (Elixir.AshStrangler.Eval.«compare/3» (Term.atom "==") (Term.integer n) p.1 = .ok (Term.atom "true")) = Bool.false := by
      rw [hk, cmp_ii_eq n k]
      simp [hne]
    have ih' : hitN (Term.integer n) ps = none :=
      ih (fun q hq => hdom q (by simp [hq])) (fun q hq h => hn q (by simp [hq]) h)
    have hall' : ∀ (a b : Term), (a, b) ∈ ps → ¬ Elixir.AshStrangler.Eval.«compare/3» (Term.atom "==") (Term.integer n) a = .ok (Term.atom "true") := by
      intro a b hab
      obtain ⟨kb, hkb⟩ := (hdom (a, b) (by simp [hab])).1
      have hkb' : a = Term.integer kb := hkb
      have hneb : n ≠ kb := by
        intro h
        have h1 : (a, b).fst = Term.integer n := by rw [hkb, ← h]
        exact hn (a, b) (by simp [hab]) h1
      rw [hkb', cmp_ii_eq n kb]
      simp [hneb]
    simp [hitN, hdec, ih']
    exact hall'


theorem decode_rewrite_selects_req (t m ms x : Term)
    (requires : «decode_rewrite_selects_same_rows:requires/4» t m ms x = .ok Term.true) :
    ∃ (ps : List (Term × Term)) (ls : List Term),
      t = encP ps ∧ ms = T ls ∧ Dom ps
      ∧ (∃ s : String, m = Term.atom s ∧ s ≠ "nil" ∧ s ≠ "true" ∧ s ≠ "false")
      ∧ (∀ l ∈ ls, ∃ s : String, l = Term.atom s ∧ s ≠ "nil" ∧ s ≠ "true" ∧ s ≠ "false")
      ∧ (keysL ps).Nodup ∧ (modsL ps).Nodup
      ∧ encT ps m ≠ Term.atom "nil"
      ∧ encsL ps ls ≠ none
      ∧ (x = Term.atom "nil" ∨ ∃ n : Int, x = Term.integer n) := by
  rw [show «decode_rewrite_selects_same_rows:requires/4» t m ms x
      = Lynx.Except.andAlso
        (Lynx.Except.andAlso
          (Lynx.Except.andAlso
            (Lynx.Except.andAlso
              (Lynx.Except.andAlso
                (Lynx.Except.andAlso
                  (Lynx.Except.andAlso («table?/1» t)
                    (do
                      let _4 ← «legs/1» t
                      «distinct?/1» _4)
                    Bool.true)
                  (do
                    let _7 ← «mods/1» t
                    «distinct?/1» _7)
                  Bool.true)
                («mod?/1» m) Bool.true)
              («mods?/1» ms) Bool.true)
            (do
              let _14 ← «enc/2» t m
              Erlang.erlang.«/=/2» _14 (Lynx.Term.atom "nil"))
            Bool.true)
          (do
            let _17 ← «encs/2» t ms
            Erlang.erlang.«/=/2» _17 (Lynx.Term.atom "error"))
          Bool.true)
        (Lynx.Except.orElse (Erlang.erlang.«is_integer/1» x)
          (Erlang.erlang.«==/2» x (Lynx.Term.atom "nil")))
        Bool.true from rfl] at requires
  obtain ⟨h6, hor⟩ := andAlso_true_b Bool.true _ _ requires
  obtain ⟨h5, hencs⟩ := andAlso_true_b Bool.true _ _ h6
  obtain ⟨h4, henc⟩ := andAlso_true_b Bool.true _ _ h5
  obtain ⟨h3, hmodsT⟩ := andAlso_true_b Bool.true _ _ h4
  obtain ⟨h2, hmodT⟩ := andAlso_true_b Bool.true _ _ h3
  obtain ⟨h1, hmodsd⟩ := andAlso_true_b Bool.true _ _ h2
  obtain ⟨htable, hlegsd⟩ := andAlso_true_b Bool.true _ _ h1
  obtain ⟨ps, rfl, hdom⟩ := table_of_dom t htable
  obtain ⟨s, hsm, hs1, hs2, hs3⟩ := mod_atom (x := m) hmodT
  obtain ⟨ls, rfl, hlsA⟩ := mods_of_dom ms hmodsT
  have hcm : Canonical m := by rw [hsm]; exact Canonical.atom s
  have hcms : ∀ l ∈ ls, Canonical l := fun l hl => by
    obtain ⟨s', hs', -, -, -⟩ := hlsA l hl
    rw [hs']; exact Canonical.atom s'
  have hcp : ∀ p ∈ ps, Canonical p.2 := fun p hp => by
    obtain ⟨s', hs', -, -, -⟩ := (hdom p hp).2
    rw [hs']; exact Canonical.atom s'
  have hsc1 : ∀ y ∈ keysL ps, Sc y := fun y hy => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy
    obtain ⟨n, hn⟩ := (hdom p hp).1
    exact Or.inl ⟨n, hn⟩
  have hsc2 : ∀ z ∈ modsL ps, Sc z := fun z hz => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hz
    obtain ⟨s', hs', -, -, -⟩ := (hdom p hp).2
    exact Or.inr (Or.inl ⟨s', hs'⟩)
  have hnd1 : (keysL ps).Nodup := by
    obtain ⟨v, hv, hd⟩ := do_true hlegsd
    rw [legs_bridge ps] at hv
    injection hv with hv'
    rw [← hv'] at hd
    by_cases h : (keysL ps).Nodup
    · exact h
    · exfalso
      rw [distinct_gen hsc1] at hd
      injection hd with hb
      simp [boolT, h] at hb
  have hnd2 : (modsL ps).Nodup := by
    obtain ⟨v, hv, hd⟩ := do_true hmodsd
    rw [mods_bridge ps] at hv
    injection hv with hv'
    rw [← hv'] at hd
    by_cases h : (modsL ps).Nodup
    · exact h
    · exfalso
      rw [distinct_gen hsc2] at hd
      injection hd with hb
      simp [boolT, h] at hb
  have hne' : encT ps m ≠ Term.atom "nil" := by
    obtain ⟨v, hv, hne2⟩ := do_true henc
    rw [enc_gen ps m hcm hcp] at hv
    injection hv with hv'
    rw [← hv'] at hne2
    intro h
    rw [h] at hne2
    simp [Erlang.erlang.«/=/2», Term.equal_eq_decide] at hne2
  have hsome : encsL ps ls ≠ none := by
    obtain ⟨v, hv, hne2⟩ := do_true hencs
    rw [encs_bridge ps ls hdom hcms] at hv
    injection hv with hv'
    have hne2' : v ≠ Term.atom "error" := by
      intro h
      rw [h] at hne2
      simp [Erlang.erlang.«/=/2», Term.equal_eq_decide] at hne2
    intro h
    rw [h] at hv'
    simp at hv'
    exact hne2' hv'.symm
  have hxcase : x = Term.atom "nil" ∨ ∃ n : Int, x = Term.integer n := by
    rcases orElse_true_cases hor with h1 | ⟨-, h2⟩
    · obtain ⟨n, hn⟩ := isint_of x h1
      exact Or.inr ⟨n, hn⟩
    · left; exact eq2_nil_true h2
  exact ⟨ps, ls, rfl, rfl, hdom, ⟨s, hsm, hs1, hs2, hs3⟩, hlsA, hnd1, hnd2, hne', hsome, hxcase⟩


theorem decode_rewrite_selects_same_rows_law (t m ms x : Term)
    (requires : «decode_rewrite_selects_same_rows:requires/4» t m ms x = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «decode_rewrite_selects_same_rows:ensures/4» Erlang.program.fun_table depth t m ms x
        = .ok Term.true := by
  obtain ⟨ps, ls, rfl, rfl, hdom, hmod, hlsA, hnd1, hnd2, hne, hsome, hxcase⟩ :=
    decode_rewrite_selects_req t m ms x requires
  obtain ⟨ls', hls'⟩ : ∃ ls', encsL ps ls = some ls' := by
    cases h : encsL ps ls with
    | none => exact absurd h hsome
    | some l => exact ⟨l, rfl⟩
  obtain ⟨s, hsm, hs1, hs2, hs3⟩ := hmod
  have hscm : Sc m := by rw [hsm]; exact Or.inr (Or.inl ⟨s, rfl⟩)
  have hmlit_m : Lit m := lit_of_sc hscm
  have hmne : m ≠ Term.atom "nil" := by
    intro h; rw [hsm] at h; exact hs1 (by injection h)
  have hmnotlist : Erlang.erlang.«is_list/1» m = .ok (Term.atom "false") := by
    rw [hsm]; simp [Erlang.erlang.«is_list/1»]
  have hscm_ex : ∃ s : String, m = Term.atom s ∧ s ≠ "nil" ∧ s ≠ "true" ∧ s ≠ "false" := ⟨s, hsm, hs1, hs2, hs3⟩
  have hcp : ∀ q ∈ ps, Canonical q.2 := fun q hq => by
    obtain ⟨s', hs', -, -, -⟩ := (hdom q hq).2
    rw [hs']; exact Canonical.atom s'
  have hcs1 : ∀ q ∈ ps, Sc q.1 := fun q hq => by
    obtain ⟨n', hn'⟩ := (hdom q hq).1
    exact Or.inl ⟨n', hn'⟩
  have hcs2 : ∀ q ∈ ps, Sc q.2 := fun q hq => by
    obtain ⟨s', hs', -, -, -⟩ := (hdom q hq).2
    exact Or.inr (Or.inl ⟨s', hs'⟩)
  have hlit1 : ∀ q ∈ ps, Lit q.1 := fun q hq => lit_of_sc (hcs1 q hq)
  have hlit2 : ∀ q ∈ ps, Lit q.2 := fun q hq => lit_of_sc (hcs2 q hq)
  have hmlit : ∀ l ∈ ls, Lit l := fun l hl => lit_of_sc (by
    obtain ⟨s', hs', -, -, -⟩ := hlsA l hl
    exact Or.inr (Or.inl ⟨s', hs'⟩))
  have hlsint : ∀ y ∈ ls', ∃ l2 : Int, y = Term.integer l2 := by
    intro y hy
    obtain ⟨q, hq, -, hq1⟩ := (encsL_mem ps ls ls' hnd2 hls' y).mp hy
    obtain ⟨l2, hl2⟩ := (hdom q hq).1
    exact ⟨l2, by rw [← hq1, hl2]⟩
  have hmls' : ∀ y ∈ ls', Lit y := fun y hy => by
    obtain ⟨l2, hl2⟩ := hlsint y hy
    rw [hl2]
    exact lit_of_sc (Or.inl ⟨l2, rfl⟩)
  refine ⟨14, fun depth hd14 => ?_⟩
  obtain ⟨dm, rfl⟩ : ∃ dm, depth = dm + 14 := ⟨depth - 14, by omega⟩
  have hxval : ∀ z : Term,
      (match Erlang.erlang.«=:=/2» z (Term.atom "true") with
        | Except.error e => Except.error e
        | Except.ok v =>
          match Erlang.erlang.«=:=/2» z (Term.atom "true") with
          | Except.error e => Except.error e
          | Except.ok v_1 => Erlang.erlang.«=:=/2» v v_1) = .ok Term.true := by
    intro z
    cases hh : Erlang.erlang.«=:=/2» z (Term.atom "true") with
    | error e => simp [Erlang.erlang.«=:=/2»] at hh
    | ok v => simp [hh, eqeq_self]
  rcases hxcase with hnil | ⟨n, hxn⟩
  · rw [hnil]
    have hcharge : ∀ p ∈ ps, ∃ s' : String,
        Elixir.AshStrangler.Eval.«compare/3» (Term.atom "==") (Term.atom "nil") p.1 = .ok (Term.atom s') ∧
          (s' = "true" ∨ s' = "false" ∨ s' = "nil") := by
      intro p hp
      obtain ⟨n', hn'⟩ := (hdom p hp).1
      refine ⟨"nil", ?_, Or.inr (Or.inr rfl)⟩
      rw [hn']; exact cmp_nil_l "==" (Term.integer n')
    have hcmp1 : Elixir.AshStrangler.Eval.«compare/3» (Term.atom "==")
        (match hitN (Term.atom "nil") ps with | some q => q.2 | none => Term.atom "nil") m = .ok (Term.atom "nil") := by
      rw [hitN_nil_none]; dsimp only
      exact cmp_nil_l "==" m
    have h1 : Elixir.AshStrangler.Laws.TranslateDecodePlanTest.«orig/4» (DT (dm + 14)) (encP ps)
        (Term.atom "==") m (Term.atom "nil") = .ok (Term.atom "nil") :=
      orig_cmp_genN dm ps (Term.atom "nil") m (Term.atom "nil") (plain_of_sc sc_nil) hlit1 hlit2 hcharge hmlit_m hmne hcmp1
    have hlt_enc : Lit (encT ps m) := by
      rcases encT_dom ps m hdom with h | ⟨l, hl⟩
      · rw [h]; exact lit_of_sc sc_nil
      · rw [hl]; exact lit_of_sc (Or.inl ⟨l, rfl⟩)
    have hcmp2 : Elixir.AshStrangler.Eval.«compare/3» (Term.atom "==") (Term.atom "nil") (encT ps m) = .ok (Term.atom "nil") :=
      cmp_nil_l "==" (encT ps m)
    have h2 : Elixir.AshStrangler.Laws.TranslateDecodePlanTest.«rewritten/4» (DT (dm + 14)) (encP ps)
        (Term.atom "==") m (Term.atom "nil") = .ok (Term.atom "nil") :=
      rewritten_cmp_gen dm ps (Term.atom "nil") m (Term.atom "nil") hdom hscm_ex hmnotlist hcp hcs1 hcs2 hnd2 hnd1 hne (plain_of_sc sc_nil) hlt_enc hne hcmp2
    have hcl1 : ∀ y ∈ ls, ∃ r, Elixir.AshStrangler.Eval.«compare/3» (Term.atom "==")
        (match hitN (Term.atom "nil") ps with | some q => q.2 | none => Term.atom "nil") y = .ok r := by
      intro y hy
      rw [hitN_nil_none]; dsimp only
      exact ⟨_, cmp_nil_l "==" y⟩
    have h3 : Elixir.AshStrangler.Laws.TranslateDecodePlanTest.«orig/4» (DT (dm + 14)) (encP ps)
        (Term.atom "in") (T ls) (Term.atom "nil")
        = .ok (inV (match hitN (Term.atom "nil") ps with | some q => q.2 | none => Term.atom "nil")
            (ls.map (fun y => cmpT (match hitN (Term.atom "nil") ps with | some q => q.2 | none => Term.atom "nil") y))) :=
      orig_in_genN dm ps (Term.atom "nil") ls (plain_of_sc sc_nil) hlit1 hlit2 hcharge hmlit hcl1
    have hcl2 : ∀ y ∈ ls', ∃ r, Elixir.AshStrangler.Eval.«compare/3» (Term.atom "==") (Term.atom "nil") y = .ok r := by
      intro y hy
      exact ⟨_, cmp_nil_l "==" y⟩
    have h4 : Elixir.AshStrangler.Laws.TranslateDecodePlanTest.«rewritten/4» (DT (dm + 14)) (encP ps)
        (Term.atom "in") (T ls) (Term.atom "nil")
        = .ok (inV (Term.atom "nil") (ls'.map (fun y => cmpT (Term.atom "nil") y))) :=
      rewritten_in_gen dm ps (Term.atom "nil") ls ls' hdom hlsA hcs1 hcs2 hnd2 hnd1 hls' (plain_of_sc sc_nil) hmls' hcl2
    have hnn : Erlang.erlang.«=:=/2» (Term.atom "nil") (Term.atom "true") = .ok Term.false := by
      rw [ceq (Canonical.atom "nil") (Canonical.atom "true")]; simp
    simp only [Lynx.apply, «decode_rewrite_selects_same_rows:ensures/4»]
    rw [h1, h2, h3, h4]
    simp [hitN_nil_none, inV, hnn, eqeq_self, Lynx.Except.andAlso, bind, Except.bind]
  · rw [hxn]
    have hxsc : Sc (Term.integer n) := Or.inl ⟨n, rfl⟩
    have hcharge : ∀ q ∈ ps, ∃ s' : String,
        Elixir.AshStrangler.Eval.«compare/3» (Term.atom "==") (Term.integer n) q.1 = .ok (Term.atom s') ∧
          (s' = "true" ∨ s' = "false" ∨ s' = "nil") := by
      intro q hq
      obtain ⟨k, hk⟩ := (hdom q hq).1
      refine ⟨if n = k then "true" else "false", ?_, ?_⟩
      · rw [hk, cmp_ii_eq n k]
      · by_cases h : n = k <;> simp [h]
    by_cases hmem : ∃ p ∈ ps, p.1 = Term.integer n
    · obtain ⟨p, hp, hp1⟩ := hmem
      have hhall : ∀ q ∈ ps, ∃ k : Int, q.1 = Term.integer k := fun q hq => (hdom q hq).1
      have hhit : hitN (Term.integer n) ps = some p := hitN_int_eq ps hhall hnd1 n p hp hp1
      rcases encT_dom ps m hdom with hnil2 | ⟨l, hl⟩
      · exact absurd hnil2 hne
      · have hcmp1 : Elixir.AshStrangler.Eval.«compare/3» (Term.atom "==")
            (match hitN (Term.integer n) ps with | some q => q.2 | none => Term.atom "nil") m
            = .ok (Term.atom (if n = l then "true" else "false")) := by
          rw [cmp_hitN_enc_int ps m n p hdom hnd1 hnd2 hscm_ex hne hp hp1, hl, cmp_ii_eq n l]
        have h1 : Elixir.AshStrangler.Laws.TranslateDecodePlanTest.«orig/4» (DT (dm + 14)) (encP ps)
            (Term.atom "==") m (Term.integer n) = .ok (Term.atom (if n = l then "true" else "false")) :=
          orig_cmp_genN dm ps (Term.integer n) m _ (plain_of_sc hxsc) hlit1 hlit2 hcharge hmlit_m hmne hcmp1
        have hlt_enc : Lit (encT ps m) := by rw [hl]; exact lit_of_sc (Or.inl ⟨l, rfl⟩)
        have hcmp2 : Elixir.AshStrangler.Eval.«compare/3» (Term.atom "==") (Term.integer n) (encT ps m)
            = .ok (Term.atom (if n = l then "true" else "false")) := by
          rw [hl, cmp_ii_eq n l]
        have h2 : Elixir.AshStrangler.Laws.TranslateDecodePlanTest.«rewritten/4» (DT (dm + 14)) (encP ps)
            (Term.atom "==") m (Term.integer n) = .ok (Term.atom (if n = l then "true" else "false")) :=
          rewritten_cmp_gen dm ps (Term.integer n) m _ hdom hscm_ex hmnotlist hcp hcs1 hcs2 hnd2 hnd1 hne (plain_of_sc hxsc) hlt_enc hne hcmp2
        obtain ⟨s', hp2, hs'1, hs'2, hs'3⟩ := (hdom p hp).2
        have hcl1 : ∀ y ∈ ls, ∃ r, Elixir.AshStrangler.Eval.«compare/3» (Term.atom "==")
            (match hitN (Term.integer n) ps with | some q => q.2 | none => Term.atom "nil") y = .ok r := by
          intro y hy
          rw [hhit]; dsimp only; rw [hp2]
          obtain ⟨sy, ysy, hy1, hy2, hy3⟩ := hlsA y hy
          exact ⟨Term.atom (if s' = sy then "true" else "false"), by
            rw [ysy, cmp_aa_eq s' sy hs'1 hs'2 hs'3 hy1 hy2 hy3]⟩
        have h3 : Elixir.AshStrangler.Laws.TranslateDecodePlanTest.«orig/4» (DT (dm + 14)) (encP ps)
            (Term.atom "in") (T ls) (Term.integer n)
            = .ok (inV (match hitN (Term.integer n) ps with | some q => q.2 | none => Term.atom "nil")
                (ls.map (fun y => cmpT (match hitN (Term.integer n) ps with | some q => q.2 | none => Term.atom "nil") y))) :=
          orig_in_genN dm ps (Term.integer n) ls (plain_of_sc hxsc) hlit1 hlit2 hcharge hmlit hcl1
        have hcl2 : ∀ y ∈ ls', ∃ r, Elixir.AshStrangler.Eval.«compare/3» (Term.atom "==") (Term.integer n) y = .ok r := by
          intro y hy
          obtain ⟨l2, hl2⟩ := hlsint y hy
          refine ⟨Term.atom (if n = l2 then "true" else "false"), ?_⟩
          rw [hl2, cmp_ii_eq n l2]
        have h4 : Elixir.AshStrangler.Laws.TranslateDecodePlanTest.«rewritten/4» (DT (dm + 14)) (encP ps)
            (Term.atom "in") (T ls) (Term.integer n)
            = .ok (inV (Term.integer n) (ls'.map (fun y => cmpT (Term.integer n) y))) :=
          rewritten_in_gen dm ps (Term.integer n) ls ls' hdom hlsA hcs1 hcs2 hnd2 hnd1 hls' (plain_of_sc hxsc) hmls' hcl2
        have hval : Erlang.erlang.«=:=/2» (Term.atom (if n = l then "true" else "false")) (Term.atom "true")
            = .ok (if n = l then Term.true else Term.false) := by
          rw [ceq (Canonical.atom (if n = l then "true" else "false")) (Canonical.atom "true")]
          by_cases h : n = l <;> simp [h]
        simp only [Lynx.apply, «decode_rewrite_selects_same_rows:ensures/4»]
        rw [h1, h2, h3, h4]
        rw [inV_hitN_enc_int ps n p ls ls' hdom hnd1 hnd2 hlsA hls' hp hp1]
        by_cases h : n = l
        · simp [bind, Except.bind, hval, h, eqeq_self, Lynx.Except.andAlso]
          exact hxval _
        · simp [bind, Except.bind, hval, h, eqeq_self, Lynx.Except.andAlso]
          exact hxval _
    · have hn : ∀ q ∈ ps, q.1 ≠ Term.integer n := fun q hq h => hmem ⟨q, hq, h⟩
      have hhit : hitN (Term.integer n) ps = none := hitN_none_of_not_mem ps n hdom hn
      have hcmp1 : Elixir.AshStrangler.Eval.«compare/3» (Term.atom "==")
          (match hitN (Term.integer n) ps with | some q => q.2 | none => Term.atom "nil") m = .ok (Term.atom "nil") := by
        rw [hhit]; dsimp only
        exact cmp_nil_l "==" m
      have h1 : Elixir.AshStrangler.Laws.TranslateDecodePlanTest.«orig/4» (DT (dm + 14)) (encP ps)
          (Term.atom "==") m (Term.integer n) = .ok (Term.atom "nil") :=
        orig_cmp_genN dm ps (Term.integer n) m (Term.atom "nil") (plain_of_sc hxsc) hlit1 hlit2 hcharge hmlit_m hmne hcmp1
      have hleg : ∃ q ∈ ps, encT ps m = q.1 := by
        unfold encT at hne ⊢
        cases h : hit m (swapP ps) with
        | none => simp [h] at hne
        | some q' =>
          obtain ⟨hmem', hq'1⟩ := hit_spec (swapP ps) m q' h
          obtain ⟨q, hq, hqq⟩ := List.mem_map.mp hmem'
          have hq'eq : q' = (q.2, q.1) := hqq.symm
          exact ⟨q, hq, by simp [h, hq'eq]⟩
      obtain ⟨q, hq, hqeq⟩ := hleg
      rcases encT_dom ps m hdom with hnil2 | ⟨l, hl⟩
      · exact absurd hnil2 hne
      · have hnl : n ≠ l := by
          intro h
          apply hn q hq
          rw [← hqeq, hl, h]
        have hlt_enc : Lit (encT ps m) := by rw [hl]; exact lit_of_sc (Or.inl ⟨l, rfl⟩)
        have hcmp2 : Elixir.AshStrangler.Eval.«compare/3» (Term.atom "==") (Term.integer n) (encT ps m)
            = .ok (Term.atom "false") := by
          rw [hl, cmp_ii_eq n l]; simp [hnl]
        have h2 : Elixir.AshStrangler.Laws.TranslateDecodePlanTest.«rewritten/4» (DT (dm + 14)) (encP ps)
            (Term.atom "==") m (Term.integer n) = .ok (Term.atom "false") :=
          rewritten_cmp_gen dm ps (Term.integer n) m (Term.atom "false") hdom hscm_ex hmnotlist hcp hcs1 hcs2 hnd2 hnd1 hne (plain_of_sc hxsc) hlt_enc hne hcmp2
        have hcl1 : ∀ y ∈ ls, ∃ r, Elixir.AshStrangler.Eval.«compare/3» (Term.atom "==")
            (match hitN (Term.integer n) ps with | some q => q.2 | none => Term.atom "nil") y = .ok r := by
          intro y hy
          rw [hhit]; dsimp only
          exact ⟨_, cmp_nil_l "==" y⟩
        have h3 : Elixir.AshStrangler.Laws.TranslateDecodePlanTest.«orig/4» (DT (dm + 14)) (encP ps)
            (Term.atom "in") (T ls) (Term.integer n)
            = .ok (inV (match hitN (Term.integer n) ps with | some q => q.2 | none => Term.atom "nil")
                (ls.map (fun y => cmpT (match hitN (Term.integer n) ps with | some q => q.2 | none => Term.atom "nil") y))) :=
          orig_in_genN dm ps (Term.integer n) ls (plain_of_sc hxsc) hlit1 hlit2 hcharge hmlit hcl1
        have hcl2 : ∀ y ∈ ls', ∃ r, Elixir.AshStrangler.Eval.«compare/3» (Term.atom "==") (Term.integer n) y = .ok r := by
          intro y hy
          obtain ⟨l2, hl2⟩ := hlsint y hy
          refine ⟨Term.atom (if n = l2 then "true" else "false"), ?_⟩
          rw [hl2, cmp_ii_eq n l2]
        have h4 : Elixir.AshStrangler.Laws.TranslateDecodePlanTest.«rewritten/4» (DT (dm + 14)) (encP ps)
            (Term.atom "in") (T ls) (Term.integer n)
            = .ok (inV (Term.integer n) (ls'.map (fun y => cmpT (Term.integer n) y))) :=
          rewritten_in_gen dm ps (Term.integer n) ls ls' hdom hlsA hcs1 hcs2 hnd2 hnd1 hls' (plain_of_sc hxsc) hmls' hcl2
        have hno : ¬ ∃ y ∈ ls', y = Term.integer n := by
          rintro ⟨y, hy, hyn⟩
          obtain ⟨q, hq, -, hq1⟩ := (encsL_mem ps ls ls' hnd2 hls' y).mp hy
          exact hn q hq (by rw [hq1, hyn])
        have hinv : inV (Term.integer n) (ls'.map (fun y => cmpT (Term.integer n) y)) = Term.atom "false" := by
          rw [inV_int_ls n ls' hlsint]; simp [hno]
        have hnn : Erlang.erlang.«=:=/2» (Term.atom "nil") (Term.atom "true") = .ok Term.false := by
          rw [ceq (Canonical.atom "nil") (Canonical.atom "true")]; simp
        have hfn : Erlang.erlang.«=:=/2» (Term.atom "false") (Term.atom "true") = .ok Term.false := by
          rw [ceq (Canonical.atom "false") (Canonical.atom "true")]; simp
        simp only [Lynx.apply, «decode_rewrite_selects_same_rows:ensures/4»]
        rw [h1, h2, h3, h4]
        simp only [bind, Except.bind]
        rw [hinv, hhit]
        simp only [inV]
        rw [hnn, hfn]
        simp [eqeq_self, Lynx.Except.andAlso, bind, Except.bind]
        exact hxval _


end Elixir.AshStrangler.TranslateDecodePlan















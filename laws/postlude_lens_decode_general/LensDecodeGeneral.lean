-- SPDX-FileCopyrightText: 2026 Luke Galea
--
-- SPDX-License-Identifier: MIT

module
public import Lynx
import Lynx.Runner.Elab
public import Elixir.AshStrangler.Eval
public import Elixir.AshStrangler.Lens
public import Elixir.AshStrangler.Laws.LensDecodeGeneralTest
public import Erlang.program
public import LensCommon
public import Scalar
@[expose] public section

set_option maxHeartbeats 8000000
set_option maxRecDepth 200000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Elixir.AshStrangler.DG
open Lynx Lynx.Term
open Classical
open Elixir.AshStrangler.Laws.LensDecodeGeneralTest


abbrev T := Lynx.Term.list
def encP (ps : List (Term × Term)) : Term := T (ps.map fun p => Term.tuple #[p.1, p.2])
abbrev caseClos (ctx subj : Term) : Term :=
  Term.function Bool.false "Elixir.AshStrangler.Eval" "-eval/2-fun-7-" 1 #[ctx, subj]

theorem case_fun (d : Nat) (ctx subj m r : Term) (hl : Elixir.AshStrangler.Scalar.Lit m)
    (s : String) (hs : Elixir.AshStrangler.Eval.«compare/3» (Term.atom "==") subj m = .ok (Term.atom s))
    (hs3 : s = "true" ∨ s = "false" ∨ s = "nil") :
    Elixir.AshStrangler.Eval.«-eval/2-fun-7-/3» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 1)) ctx subj (Term.tuple #[m, r]) =
      .ok (if s = "true" then Term.tuple #[Term.atom "match", r] else Term.atom "nil") := by
  have he := Elixir.AshStrangler.Scalar.eval_lit d m ctx hl
  rcases hs3 with rfl | rfl | rfl <;>
  simp [Elixir.AshStrangler.Eval.«-eval/2-fun-7-/3», he, hs, Erlang.erlang.«==/2»]

noncomputable def hit (subj : Term) (ps : List (Term × Term)) : Option (Term × Term) := ps.find? (fun p => decide (subj = p.1))

noncomputable def hitT (subj : Term) (ps : List (Term × Term)) : Term :=
  match hit subj ps with
  | some p => Term.tuple #[Term.atom "match", p.2]
  | none => Term.atom "no_match"

theorem fv_gen (d : Nat) (ctx subj : Term) (ps : List (Term × Term))
    (hl : ∀ p ∈ ps, Elixir.AshStrangler.Scalar.Lit p.1)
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
   (Term.atom "args", Term.cons (Elixir.AshStrangler.LensRT.refT n) (Term.cons (encP ps) (Term.cons (Term.atom "none") Term.nil))),
   (Term.atom "operator?", Term.atom "false"), (Term.atom "relationship_path", Term.nil)]

theorem is_list_encP (ps : List (Term × Term)) : Erlang.erlang.«is_list/1» (encP ps) = .ok Lynx.Term.true := by
  induction ps with
  | nil => simp [encP, T, Erlang.erlang.«is_list/1»]
  | cons p ps ih =>
    simp only [encP, List.map_cons, T, Term.list_cons] at ih ⊢
    simp [Erlang.erlang.«is_list/1»] at ih ⊢

theorem eval_case_gen (d : Nat) (n : String) (ps : List (Term × Term)) (ctx x : Term)
    (hsub : Elixir.AshStrangler.Eval.«eval/2» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 2)) (Elixir.AshStrangler.LensRT.refT n) ctx = .ok x)
    (hl : ∀ p ∈ ps, Elixir.AshStrangler.Scalar.Lit p.1)
    (hr : ∀ p ∈ ps, Elixir.AshStrangler.Scalar.Lit p.2)
    (hc : ∀ p ∈ ps, ∃ s : String, Elixir.AshStrangler.Eval.«compare/3» (Term.atom "==") x p.1 = .ok (Term.atom s) ∧
        (s = "true" ∨ s = "false" ∨ s = "nil") ∧ (s = "true" ↔ x = p.1)) :
    Elixir.AshStrangler.Eval.«eval/2» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 3)) (scG n ps) ctx
      = .ok (match hit x ps with | some p => p.2 | none => Term.atom "nil") := by
  have hfv := fv_gen d ctx x ps hl hc
  rw [show d + 3 = (d + 2) + 1 from rfl, Elixir.AshStrangler.LensRT.eval_succ]
  simp only [caseClos] at hfv
  simp [scG, Elixir.AshStrangler.Eval.«eval/2», Lynx.Dispatcher.step, Lynx.Term.getMapKeys, hsub, Elixir.Enum.«find_value/3», is_list_encP, hfv]
  cases hh : hit x ps with
  | none => simp [hitT, hh]
  | some p =>
    have hmem : p ∈ ps := by
      have := List.mem_of_find?_eq_some (show ps.find? (fun q => decide (x = q.1)) = some p from hh)
      exact this
    simp [hitT, hh, Elixir.AshStrangler.Scalar.eval_lit (d + 1) p.2 ctx (hr p hmem)]

abbrev fun0 : Term := Term.function Bool.false "Elixir.AshStrangler.Lens" "-decode_lens/2-fun-0-" 1 #[]
abbrev fun1 : Term := Term.function Bool.false "Elixir.AshStrangler.Lens" "-decode_lens/2-fun-1-" 1 #[]

def swapP (ps : List (Term × Term)) : List (Term × Term) := ps.map fun p => (p.2, p.1)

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

theorem dec_lens_gen (d : Nat) (ps : List (Term × Term)) :
    Elixir.AshStrangler.Lens.«decode_lens/2» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 12)) (decEntryG ps) (encP ps) = .ok (decLG ps) := by
  simp (config := {maxSteps := 600000}) [Elixir.AshStrangler.Lens.«decode_lens/2», Elixir.AshStrangler.Lens.«classify/1», Elixir.AshStrangler.Lens.«call/3», Elixir.AshStrangler.Lens.«column_ref/1», Elixir.AshStrangler.Lens.«attr_ref/1», Lynx.Term.getMapKeys, Lynx.Term.list, decEntryG, decLG, scG, Elixir.AshStrangler.LensRT.refT, Elixir.AshStrangler.LensRT.notT, Elixir.AshStrangler.LensRT.callT, Elixir.Enum.«map/2», is_list_encP, map0_gen, map1_gen, Elixir.AshStrangler.Lens.«call/2», Erlang.erlang.«is_function/2», Lynx.Except.tryWith_ok]

abbrev ctxF (x : Term) : Term := Term.map
  [(Term.atom "ref", Term.function Bool.false "Elixir.AshStrangler.Eval" "-forward/3-fun-1-" 1 #[Term.map [(Term.atom "c", x)]]),
   (Term.atom "now", Term.integer 0), (Term.atom "prior", Term.atom "nil")]

theorem ref_c (d : Nat) (x : Term) (hx : Elixir.AshStrangler.Scalar.Plain x) :
    Elixir.AshStrangler.Eval.«eval/2» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 2)) (Elixir.AshStrangler.LensRT.refT "c") (ctxF x) = .ok x := by
  rw [show d + 2 = (d + 1) + 1 from rfl, Elixir.AshStrangler.LensRT.eval_succ]
  simp [Elixir.AshStrangler.Eval.«eval/2», Lynx.Dispatcher.step, Lynx.Term.getMapKeys, Elixir.AshStrangler.LensRT.refT, Elixir.AshStrangler.Eval.«-forward/3-fun-1-/2», Lynx.Dispatcher.lookup, Lynx.Dispatcher.find,
    Elixir.AshStrangler.Scalar.fetch_plain _ "c" x hx, Lynx.Term.mapLookup]

theorem fwd_gen (d : Nat) (ps : List (Term × Term)) (x : Term) (hx : Elixir.AshStrangler.Scalar.Sc x)
    (hl : ∀ p ∈ ps, Elixir.AshStrangler.Scalar.Lit p.1)
    (hr : ∀ p ∈ ps, Elixir.AshStrangler.Scalar.Lit p.2)
    (hc : ∀ p ∈ ps, ∃ s : String, Elixir.AshStrangler.Eval.«compare/3» (Term.atom "==") x p.1 = .ok (Term.atom s) ∧
        (s = "true" ∨ s = "false" ∨ s = "nil") ∧ (s = "true" ↔ x = p.1)) :
    Elixir.AshStrangler.Eval.«forward/3» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 14)) (decLG ps) (Term.map [(Term.atom "c", x)]) Elixir.AshStrangler.LensRT.optsT
      = .ok (match hit x ps with | some p => p.2 | none => Term.atom "nil") := by
  have hp := Elixir.AshStrangler.Scalar.plain_of_sc hx
  have hcase := eval_case_gen (d + 11) "c" ps (ctxF x) x (ref_c (d + 11) x hp) hl hr hc
  simp (config := {maxSteps := 600000}) [decLG, Elixir.AshStrangler.Eval.«forward/3», Elixir.Enum.«find_value/2», Elixir.Enum.«find_value/3», Elixir.Keyword.«get_lazy/3», Elixir.Enum.«find_value_list/3», Elixir.AshStrangler.Eval.«context/2», Lynx.Except.andAlso, Lynx.Except.orElse, Elixir.AshStrangler.Eval.«-forward/3-fun-0-/2», Elixir.AshStrangler.Eval.«-forward/3-fun-1-/2», Elixir.AshStrangler.Scalar.forbidden_plain "c" x hp, Elixir.Keyword.«get/2», Elixir.Keyword.«get/3», Lynx.Term.mapLookup, Lynx.Term.getMapKeys, Lynx.Dispatcher.step, Elixir.AshStrangler.LensRT.optsT, Erlang.erlang.«is_function/2», Erlang.erlang.«is_list/1», Erlang.lists.«keyfind/3», Lynx.Except.tryWith_ok]
  have hne : scG "c" ps ≠ Term.atom "nil" := by simp [scG]
  simp [hne]
  exact hcase

abbrev ctxP (v : Term) : Term := Term.map
  [(Term.atom "ref", Term.function Bool.false "Elixir.AshStrangler.Eval" "-put/3-fun-0-" 1 #[Term.map [(Term.atom "a", v)]]),
   (Term.atom "now", Term.integer 0), (Term.atom "prior", Term.atom "nil")]

theorem ref_a (d : Nat) (v : Term) (hv : Elixir.AshStrangler.Scalar.Plain v) :
    Elixir.AshStrangler.Eval.«eval/2» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 2)) (Elixir.AshStrangler.LensRT.refT "a") (ctxP v) = .ok v := by
  rw [show d + 2 = (d + 1) + 1 from rfl, Elixir.AshStrangler.LensRT.eval_succ]
  simp [Elixir.AshStrangler.Eval.«eval/2», Lynx.Dispatcher.step, Lynx.Term.getMapKeys, Elixir.AshStrangler.LensRT.refT, Elixir.AshStrangler.Eval.«-put/3-fun-0-/2», Lynx.Dispatcher.lookup, Lynx.Dispatcher.find,
    Elixir.AshStrangler.Scalar.fetch_plain _ "a" v hv, Lynx.Term.mapLookup]

theorem put_gen (d : Nat) (ps : List (Term × Term)) (v : Term) (hv : Elixir.AshStrangler.Scalar.Sc v)
    (hl : ∀ p ∈ swapP ps, Elixir.AshStrangler.Scalar.Lit p.1)
    (hr : ∀ p ∈ swapP ps, Elixir.AshStrangler.Scalar.Lit p.2)
    (hc : ∀ p ∈ swapP ps, ∃ s : String, Elixir.AshStrangler.Eval.«compare/3» (Term.atom "==") v p.1 = .ok (Term.atom s) ∧
        (s = "true" ∨ s = "false" ∨ s = "nil") ∧ (s = "true" ↔ v = p.1)) :
    Elixir.AshStrangler.Eval.«put/3» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 14)) (decLG ps) (Term.map [(Term.atom "a", v)]) Elixir.AshStrangler.LensRT.optsT
      = .ok (Term.tuple #[Term.atom "ok", Term.list [Term.tuple #[Term.atom "c", match hit v (swapP ps) with | some p => p.2 | none => Term.atom "nil"]]]) := by
  have hp := Elixir.AshStrangler.Scalar.plain_of_sc hv
  have hcase := eval_case_gen (d + 10) "a" (swapP ps) (ctxP v) v (ref_a (d + 10) v hp) hl hr hc
  simp (config := {maxSteps := 600000}) [decLG, Elixir.AshStrangler.Eval.«put/3», Elixir.Keyword.«get_lazy/3», Elixir.AshStrangler.Eval.«context/2», Elixir.AshStrangler.Eval.«-put/3-fun-0-/2», Elixir.AshStrangler.Eval.«-put/3-fun-1-/2», Elixir.Keyword.«get/2», Elixir.Keyword.«get/3», Lynx.Term.mapLookup, Lynx.Term.mapPut, Lynx.Term.getMapKeys, Lynx.Dispatcher.step, Lynx.Dispatcher.lookup, Lynx.Dispatcher.find, Elixir.AshStrangler.LensRT.optsT, Erlang.erlang.«is_function/2», Erlang.erlang.«is_list/1», Erlang.lists.«keyfind/3», Lynx.Except.tryWith_ok, Elixir.Enum.«map/2», Elixir.Enum.«-map/2-lists^map/1-/2», Erlang.maps.«put/3»]
  rw [show d + 13 = d + 10 + 3 from rfl, hcase]
  simp [Term.list]


def SameK (a b : Term) : Prop :=
  (∃ n m : Int, a = .integer n ∧ b = .integer m) ∨ (∃ s t : String, a = .atom s ∧ b = .atom t) ∨
  (∃ x y v w, a = .bitstring x 0 v ∧ b = .bitstring y 0 w)

theorem eq2_atoms (s t : String) : Erlang.erlang.«==/2» (Term.atom s) (Term.atom t) = .ok (if s = t then Term.true else Term.false) := by
  simp [Erlang.erlang.«==/2», Term.equal_eq_decide]

theorem eq2_bins (x y : ByteArray) : Erlang.erlang.«==/2» (Term.bitstring x 0 (Term.Bitstring.valid_aligned _)) (Term.bitstring y 0 (Term.Bitstring.valid_aligned _)) = .ok (if x = y then Term.true else Term.false) := by
  simp [Erlang.erlang.«==/2», Term.equal_eq_decide, Term.binary_compare_eq]

theorem eq2_atom_bin (s : String) (y : ByteArray) : Erlang.erlang.«==/2» (Term.atom s) (Term.bitstring y 0 (Term.Bitstring.valid_aligned _)) = .ok Term.false := by
  simp [Erlang.erlang.«==/2», Term.equal_eq_decide]
  rw [Term.compare_step]
  simp [Term.Compare.compareStep]

theorem eq2_bin_atom (s : String) (y : ByteArray) : Erlang.erlang.«==/2» (Term.bitstring y 0 (Term.Bitstring.valid_aligned _)) (Term.atom s) = .ok Term.false := by
  simp [Erlang.erlang.«==/2», Term.equal_eq_decide]

theorem eq2_ints (n m : Int) : Erlang.erlang.«==/2» (Term.integer n) (Term.integer m) = .ok (if n = m then Term.true else Term.false) := by
  simp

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

theorem cmp_gen (x k : Term) (hx : Elixir.AshStrangler.Scalar.Sc x) (hk : Elixir.AshStrangler.Scalar.Sc k) (hkn : k ≠ Term.atom "nil")
    (hs : x = Term.atom "nil" ∨ (x ≠ Term.atom "nil" ∧ SameK x k)) :
    ∃ s : String, Elixir.AshStrangler.Eval.«compare/3» (Term.atom "==") x k = .ok (Term.atom s) ∧
      (s = "true" ∨ s = "false" ∨ s = "nil") ∧ (s = "true" ↔ x = k) := by
  rcases hs with rfl | ⟨hxn, hsame⟩
  · refine ⟨"nil", by simp [Elixir.AshStrangler.Eval.«compare/3»], Or.inr (Or.inr rfl), ?_⟩
    simp; exact fun h => hkn h.symm
  · obtain ⟨s, b, hc, h3, hb, hb2, hsb, hsn⟩ := Elixir.AshStrangler.Scalar.cmp_uni x k hx hxn hk
    exact ⟨s, hc, h3, hsb.trans (kind_eq_iff x k hsame hxn hkn b hb hb2)⟩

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

def keysL (ps : List (Term × Term)) : List Term := ps.map (·.1)
def modsL (ps : List (Term × Term)) : List Term := ps.map (·.2)

structure TOK (ps : List (Term × Term)) : Prop where
  sc : ∀ p ∈ ps, Elixir.AshStrangler.Scalar.Sc p.1 ∧ p.1 ≠ Term.atom "nil" ∧ Elixir.AshStrangler.Scalar.Sc p.2 ∧ p.2 ≠ Term.atom "nil"
  agree : ∀ p ∈ ps, ∀ q ∈ ps, SameK p.1 q.1 ∧ SameK p.2 q.2

theorem sc_nil : Elixir.AshStrangler.Scalar.Sc (Term.atom "nil") := Or.inr (Or.inl ⟨"nil", rfl⟩)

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

theorem fwd_key (d : Nat) (ps : List (Term × Term)) (ok : TOK ps) (nk : (keysL ps).Nodup) (x : Term)
    (hx : x ∈ keysL ps ∨ x = Term.atom "nil") :
    ∃ r, (x ∈ keysL ps → ∃ m, (x, m) ∈ ps ∧ r = m) ∧ (x = Term.atom "nil" → r = Term.atom "nil") ∧ Elixir.AshStrangler.Scalar.Sc r ∧
    Elixir.AshStrangler.Eval.«forward/3» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 14)) (decLG ps) (Term.map [(Term.atom "c", x)]) Elixir.AshStrangler.LensRT.optsT = .ok r := by
  have hxs : Elixir.AshStrangler.Scalar.Sc x := by
    rcases hx with h | rfl
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
      exact (ok.sc p hp).1
    · exact sc_nil
  have hc : ∀ p ∈ ps, ∃ s : String, Elixir.AshStrangler.Eval.«compare/3» (Term.atom "==") x p.1 = .ok (Term.atom s) ∧
      (s = "true" ∨ s = "false" ∨ s = "nil") ∧ (s = "true" ↔ x = p.1) := by
    intro p hp
    refine cmp_gen x p.1 hxs (ok.sc p hp).1 (ok.sc p hp).2.1 ?_
    rcases hx with h | rfl
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h
      exact Or.inr ⟨(ok.sc q hq).2.1, (ok.agree q hq p hp).1⟩
    · exact Or.inl rfl
  have hfw := fwd_gen d ps x hxs (fun p hp => Elixir.AshStrangler.Scalar.lit_of_sc (ok.sc p hp).1)
    (fun p hp => Elixir.AshStrangler.Scalar.lit_of_sc (ok.sc p hp).2.2.1) hc
  rcases hx with h | rfl
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
    have hh : hit p.1 ps = some p := hit_of_mem ps nk p hp
    rw [hh] at hfw
    refine ⟨p.2, fun _ => ⟨p.2, by simpa using hp, rfl⟩, ?_, (ok.sc p hp).2.2.1, hfw⟩
    intro e; exact absurd e (ok.sc p hp).2.1
  · have hh : hit (Term.atom "nil") ps = none := hit_none ps _ (fun p hp e => (ok.sc p hp).2.1 e.symm)
    rw [hh] at hfw
    exact ⟨Term.atom "nil", fun h => absurd h (fun h' => by obtain ⟨p, hp, e⟩ := List.mem_map.mp h'; exact (ok.sc p hp).2.1 e), fun _ => rfl, sc_nil, hfw⟩

theorem hit_some (ps : List (Term × Term)) (x : Term) (h : ∃ p ∈ ps, x = p.1) : ∃ p, hit x ps = some p := by
  unfold hit
  cases hh : ps.find? (fun p => decide (x = p.1)) with
  | some p => exact ⟨p, rfl⟩
  | none =>
    exfalso
    obtain ⟨p, hp, e⟩ := h
    have := List.find?_eq_none.mp hh p hp
    simp [e] at this

theorem put_val (d : Nat) (ps : List (Term × Term)) (ok : TOK ps) (v : Term)
    (hv : v ∈ modsL ps ∨ v = Term.atom "nil") :
    ∃ r, (v ∈ modsL ps → ∃ l, (l, v) ∈ ps ∧ r = l ∧ Elixir.AshStrangler.Scalar.Sc r ∧ r ≠ Term.atom "nil") ∧ (v = Term.atom "nil" → r = Term.atom "nil") ∧
    Elixir.AshStrangler.Eval.«put/3» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 14)) (decLG ps) (Term.map [(Term.atom "a", v)]) Elixir.AshStrangler.LensRT.optsT
      = .ok (Term.tuple #[Term.atom "ok", Term.list [Term.tuple #[Term.atom "c", r]]]) := by
  have hvs : Elixir.AshStrangler.Scalar.Sc v := by
    rcases hv with h | rfl
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
      exact (ok.sc p hp).2.2.1
    · exact sc_nil
  have hc : ∀ p ∈ swapP ps, ∃ s : String, Elixir.AshStrangler.Eval.«compare/3» (Term.atom "==") v p.1 = .ok (Term.atom s) ∧
      (s = "true" ∨ s = "false" ∨ s = "nil") ∧ (s = "true" ↔ v = p.1) := by
    intro p hp
    have hp' := swap_mem' ps p hp
    refine cmp_gen v p.1 hvs (ok.sc _ hp').2.2.1 (ok.sc _ hp').2.2.2 ?_
    rcases hv with h | rfl
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h
      exact Or.inr ⟨(ok.sc q hq).2.2.2, (ok.agree q hq _ hp').2⟩
    · exact Or.inl rfl
  have hpg := put_gen d ps v hvs
    (fun p hp => Elixir.AshStrangler.Scalar.lit_of_sc (ok.sc _ (swap_mem' ps p hp)).2.2.1)
    (fun p hp => Elixir.AshStrangler.Scalar.lit_of_sc (ok.sc _ (swap_mem' ps p hp)).1) hc
  rcases hv with h | rfl
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h
    have hmem : (q.2, q.1) ∈ swapP ps := swap_mem ps q hq
    obtain ⟨p, hh⟩ : ∃ p, hit q.2 (swapP ps) = some p := hit_some _ _ ⟨_, hmem, rfl⟩
    obtain ⟨hpm, hpe⟩ := hit_spec _ _ _ hh
    have hp' := swap_mem' ps p hpm
    rw [hh] at hpg
    refine ⟨p.2, fun _ => ⟨p.2, ?_, rfl, (ok.sc _ hp').1, (ok.sc _ hp').2.1⟩, fun e => absurd e (ok.sc q hq).2.2.2, hpg⟩
    have : (p.2, p.1) ∈ ps := hp'
    rw [← hpe] at this
    exact this
  · have hh : hit (Term.atom "nil") (swapP ps) = none :=
      hit_none _ _ (fun p hp e => (ok.sc _ (swap_mem' ps p hp)).2.2.2 e.symm)
    rw [hh] at hpg
    refine ⟨Term.atom "nil", fun h => ?_, fun _ => rfl, hpg⟩
    obtain ⟨p, hp, e⟩ := List.mem_map.mp h
    exact absurd e (ok.sc p hp).2.2.2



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

theorem canon_encP {ps : List (Term × Term)} (h : Canonical (encP ps)) : ∀ p ∈ ps, Canonical p.1 ∧ Canonical p.2 := by
  intro p hp
  have := canon_mem h _ (List.mem_map_of_mem (f := fun p : Term × Term => Term.tuple #[p.1, p.2]) hp)
  exact canon_pair this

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

theorem scalar_of (t : Term) (h : «scalar?/1» t = .ok Term.true) : Elixir.AshStrangler.Scalar.Sc t ∧ t ≠ Term.atom "nil" := by
  cases t <;> simp [«scalar?/1», Lynx.Except.guard, Lynx.Except.orElse, Lynx.Except.andAlso, Erlang.erlang.«is_integer/1», Erlang.erlang.«is_atom/1», Erlang.erlang.«is_binary/1», Lynx.Term.true, Lynx.Term.false, Elixir.AshStrangler.Scalar.Sc] at h ⊢
  · rename_i s
    by_cases hs : s = "nil"
    · subst hs; simp at h
    · exact hs
  · refine Classical.byContradiction fun hl => ?_
    revert h; split <;> simp_all

theorem samek_of (a b : Term) (h : «samek?/2» a b = .ok Term.true) : SameK a b := by
  cases a <;> cases b <;> simp [«samek?/2», Lynx.Except.guard, Lynx.Except.orElse, Lynx.Except.andAlso, Erlang.erlang.«is_integer/1», Erlang.erlang.«is_atom/1», Erlang.erlang.«is_binary/1», Lynx.Term.true, Lynx.Term.false, SameK] at h ⊢
  all_goals (try (revert h; split <;> simp_all))
  all_goals (intro h2; refine Classical.byContradiction fun hl => ?_; revert h2; split <;> simp_all)

theorem SameK_symm {a b : Term} (h : SameK a b) : SameK b a := by
  rcases h with ⟨n, m, rfl, rfl⟩ | ⟨s, t, rfl, rfl⟩ | ⟨x, y, v, w, rfl, rfl⟩
  · exact Or.inl ⟨m, n, rfl, rfl⟩
  · exact Or.inr (Or.inl ⟨t, s, rfl, rfl⟩)
  · exact Or.inr (Or.inr ⟨y, x, w, v, rfl, rfl⟩)

theorem SameK_refl {a : Term} (h : Elixir.AshStrangler.Scalar.Sc a) : SameK a a := by
  rcases h with ⟨n, rfl⟩ | ⟨s, rfl⟩ | ⟨x, v, rfl⟩
  · exact Or.inl ⟨n, n, rfl, rfl⟩
  · exact Or.inr (Or.inl ⟨s, s, rfl, rfl⟩)
  · exact Or.inr (Or.inr ⟨x, x, v, v, rfl, rfl⟩)

theorem agrees_of (l m : Term) : ∀ (t : Term), «agrees?/3» t l m = .ok Term.true →
    ∃ qs, t = encP qs ∧ ∀ q ∈ qs, SameK l q.1 ∧ SameK m q.2
  | .nil, _ => ⟨[], rfl, by simp⟩
  | .cons x rest, h => by
    cases x with
    | tuple arr =>
      rcases arr with ⟨_ | ⟨a, _ | ⟨b, _ | ⟨c, cs⟩⟩⟩⟩
      · simp [«agrees?/3»] at h
      · simp [«agrees?/3»] at h
      · simp only [«agrees?/3»] at h
        obtain ⟨h12, h3⟩ := Elixir.AshStrangler.Scalar.andAlso_true_b true _ _ h
        obtain ⟨h1, h2⟩ := Elixir.AshStrangler.Scalar.andAlso_true_b true _ _ h12
        obtain ⟨qs, rfl, hq⟩ := agrees_of l m rest h3
        refine ⟨(a, b) :: qs, by simp [encP, T], ?_⟩
        intro q hq'
        rcases List.mem_cons.mp hq' with rfl | hq'
        · exact ⟨samek_of _ _ h1, samek_of _ _ h2⟩
        · exact hq q hq'
      · simp [«agrees?/3»] at h
    | _ => simp [«agrees?/3»] at h
  | .integer _, h | .float _, h | .atom _, h | .reference _, h | .function .., h | .pid _, h | .map _, h | .bitstring .., h
  | .tuple _, h => by simp [«agrees?/3»] at h

theorem encP_inj : ∀ (qs ps : List (Term × Term)), encP qs = encP ps → qs = ps
  | [], [], _ => rfl
  | [], p :: ps, h => by simp [encP, T] at h
  | q :: qs, [], h => by simp [encP, T] at h
  | (a, b) :: qs, (c, e) :: ps, h => by
    simp only [encP, T, List.map_cons, Term.list_cons] at h
    have h1 : Term.tuple #[a, b] = Term.tuple #[c, e] := by injection h
    have h2 : encP qs = encP ps := by
      have : T (qs.map fun p => Term.tuple #[p.1, p.2]) = T (ps.map fun p => Term.tuple #[p.1, p.2]) := by injection h
      exact this
    have h3 := encP_inj qs ps h2
    have h4 : (#[a, b] : Array Term) = #[c, e] := by injection h1
    have h5 : a = c ∧ b = e := by simpa using h4
    rw [h5.1, h5.2, h3]

theorem tok_nil : TOK [] := ⟨by simp, by simp⟩

theorem tok_cons (a b : Term) (rest : List (Term × Term)) (ha : Elixir.AshStrangler.Scalar.Sc a ∧ a ≠ Term.atom "nil")
    (hb : Elixir.AshStrangler.Scalar.Sc b ∧ b ≠ Term.atom "nil") (hag : ∀ q ∈ rest, SameK a q.1 ∧ SameK b q.2) (hr : TOK rest) :
    TOK ((a, b) :: rest) := by
  refine ⟨?_, ?_⟩
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨ha.1, ha.2, hb.1, hb.2⟩
    · exact hr.sc p hp
  · intro p hp q hq
    rcases List.mem_cons.mp hp with rfl | hp <;> rcases List.mem_cons.mp hq with rfl | hq
    · exact ⟨SameK_refl ha.1, SameK_refl hb.1⟩
    · exact hag q hq
    · exact ⟨SameK_symm (hag p hp).1, SameK_symm (hag p hp).2⟩
    · exact hr.agree p hp q hq

theorem table_of : ∀ (t : Term), «table?/1» t = .ok Term.true → ∃ ps, t = encP ps ∧ TOK ps
  | .nil, _ => ⟨[], rfl, tok_nil⟩
  | .cons x rest, h => by
    cases x with
    | tuple arr =>
      rcases arr with ⟨_ | ⟨a, _ | ⟨b, _ | ⟨c, cs⟩⟩⟩⟩
      · simp [«table?/1»] at h
      · simp [«table?/1»] at h
      · simp only [«table?/1»] at h
        obtain ⟨h123, h4⟩ := Elixir.AshStrangler.Scalar.andAlso_true_b true _ _ h
        obtain ⟨h12, h3⟩ := Elixir.AshStrangler.Scalar.andAlso_true_b true _ _ h123
        obtain ⟨h1, h2⟩ := Elixir.AshStrangler.Scalar.andAlso_true_b true _ _ h12
        obtain ⟨qs, rfl, hq⟩ := agrees_of a b rest h3
        obtain ⟨ps, hps, hr⟩ := table_of _ h4
        have : qs = ps := encP_inj qs ps hps
        subst this
        exact ⟨(a, b) :: qs, by simp [encP, T], tok_cons a b qs (scalar_of _ h1) (scalar_of _ h2) hq hr⟩
      · simp [«table?/1»] at h
    | _ => simp [«table?/1»] at h
  | .integer _, h | .float _, h | .atom _, h | .reference _, h | .function .., h | .pid _, h | .map _, h | .bitstring .., h
  | .tuple _, h => by simp [«table?/1»] at h

theorem req_get_put (pairs x : Term) (cp : Canonical pairs) (cx : Canonical x)
    (requires : «decode_get_put_any:requires/2» pairs x = Except.ok Term.true) :
    ∃ ps, pairs = encP ps ∧ TOK ps ∧ (keysL ps).Nodup ∧ (modsL ps).Nodup ∧ (x ∈ keysL ps ∨ x = Term.atom "nil") := by
  simp only [«decode_get_put_any:requires/2»] at requires
  obtain ⟨r123, r4⟩ := Elixir.AshStrangler.Scalar.andAlso_true_b true _ _ requires
  obtain ⟨r12, r3⟩ := Elixir.AshStrangler.Scalar.andAlso_true_b true _ _ r123
  obtain ⟨r1, r2⟩ := Elixir.AshStrangler.Scalar.andAlso_true_b true _ _ r12
  obtain ⟨ps, rfl, ok⟩ := table_of pairs r1
  have ck := canon_keys cp
  have cm := canon_mods cp
  simp only [keys_gen, mods_gen, bind, Except.bind, distinct_gen _ ck, distinct_gen _ cm] at r2 r3
  simp only [keys_gen, bind, Except.bind] at r4
  refine ⟨ps, rfl, ok, ?_, ?_, ?_⟩
  · simpa [boolT, Term.true, Term.false] using r2
  · simpa [boolT, Term.true, Term.false] using r3
  · rw [has_gen _ x ck cx, ceq cx (Canonical.atom "nil")] at r4
    by_cases h : x ∈ keysL ps
    · exact Or.inl h
    · right
      by_cases hne : x = Term.atom "nil"
      · exact hne
      · exfalso
        simp [Lynx.Except.orElse, boolT, h, hne, Term.false, Term.true] at r4

theorem nodup_inj {α β : Type} (f : α → β) (ps : List α) (h : (ps.map f).Nodup) {p q : α} (hp : p ∈ ps) (hq : q ∈ ps)
    (e : f p = f q) : p = q := by
  induction ps with
  | nil => simp at hp
  | cons a ps ih =>
    rw [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.mp hp with rfl | hp' <;> rcases List.mem_cons.mp hq with rfl | hq'
    · rfl
    · exact absurd (e ▸ List.mem_map_of_mem (f := f) hq') h.1
    · exact absurd (e.symm ▸ List.mem_map_of_mem (f := f) hp') h.1
    · exact ih h.2 hp' hq'

theorem dec_classify_gen (ps : List (Term × Term)) : Elixir.AshStrangler.Lens.«classify/1» (decLG ps) =
    .ok (Term.tuple #[Term.atom "transformation", Term.list [Term.tuple #[Term.atom "invertible", Term.atom "yes"]]]) := by
  simp [Elixir.AshStrangler.Lens.«classify/1», decLG, Lynx.Term.getMapKeys, Lynx.Term.list]

theorem get_put_law (pairs x : Term) (cp : Canonical pairs) (cx : Canonical x)
    (requires : «decode_get_put_any:requires/2» pairs x = Except.ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «decode_get_put_any:ensures/2» Erlang.program.fun_table depth pairs x = Except.ok Term.true := by
  obtain ⟨ps, rfl, ok, nk, nm, hx⟩ := req_get_put pairs x cp cx requires
  refine ⟨14, fun depth hd => ?_⟩
  obtain ⟨d, rfl⟩ : ∃ d, depth = d + 14 := ⟨depth - 14, by omega⟩
  obtain ⟨r, hr1, hr2, hrs, hf⟩ := fwd_key d ps ok nk x hx
  have hl := dec_lens_gen (d + 2) ps
  simp only [show d + 2 + 12 = d + 14 from rfl] at hl
  simp only [«decode_get_put_any:ensures/2», Lynx.apply, decEntryG] at hl ⊢
  simp only [Elixir.AshStrangler.LensRT.optsT] at hf
  have hrm : r ∈ modsL ps ∨ r = Term.atom "nil" := by
    by_cases h : x ∈ keysL ps
    · obtain ⟨m, hm, e⟩ := hr1 h
      subst e
      exact Or.inl (List.mem_map.mpr ⟨(x, r), hm, rfl⟩)
    · exact Or.inr (hr2 (hx.resolve_left h))
  obtain ⟨r', h1, h2, hp⟩ := put_val d ps ok r hrm
  simp only [Elixir.AshStrangler.LensRT.optsT] at hp
  have hr' : r' = x := by
    by_cases h : x ∈ keysL ps
    · obtain ⟨m, hm, e⟩ := hr1 h
      subst e
      obtain ⟨l, hl', e2, -⟩ := h1 (List.mem_map.mpr ⟨(x, r), hm, rfl⟩)
      have := nodup_inj Prod.snd ps nm hl' hm rfl
      rw [e2]
      simpa using congrArg Prod.fst this
    · have hxn := hx.resolve_left h
      subst hxn
      exact h2 (hr2 rfl)
  subst hr'
  simp [hl, dec_classify_gen, hf, hp, Erlang.erlang.«==/2», Term.equal_eq_decide]

theorem req_put_get (pairs v : Term) (cp : Canonical pairs) (cv : Canonical v)
    (requires : «decode_put_get_any:requires/2» pairs v = Except.ok Term.true) :
    ∃ ps, pairs = encP ps ∧ TOK ps ∧ (keysL ps).Nodup ∧ (v ∈ modsL ps ∨ v = Term.atom "nil") := by
  simp only [«decode_put_get_any:requires/2»] at requires
  obtain ⟨r12, r3⟩ := Elixir.AshStrangler.Scalar.andAlso_true_b true _ _ requires
  obtain ⟨r1, r2⟩ := Elixir.AshStrangler.Scalar.andAlso_true_b true _ _ r12
  obtain ⟨ps, rfl, ok⟩ := table_of pairs r1
  have ck := canon_keys cp
  have cm := canon_mods cp
  simp only [keys_gen, mods_gen, bind, Except.bind, distinct_gen _ ck] at r2 r3
  refine ⟨ps, rfl, ok, ?_, ?_⟩
  · simpa [boolT, Term.true, Term.false] using r2
  · rw [has_gen _ v cm cv, ceq cv (Canonical.atom "nil")] at r3
    by_cases h : v ∈ modsL ps
    · exact Or.inl h
    · right
      by_cases hne : v = Term.atom "nil"
      · exact hne
      · exfalso
        simp [Lynx.Except.orElse, boolT, h, hne, Term.false, Term.true] at r3

theorem put_get_law (pairs v : Term) (cp : Canonical pairs) (cv : Canonical v)
    (requires : «decode_put_get_any:requires/2» pairs v = Except.ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «decode_put_get_any:ensures/2» Erlang.program.fun_table depth pairs v = Except.ok Term.true := by
  obtain ⟨ps, rfl, ok, nk, hv⟩ := req_put_get pairs v cp cv requires
  refine ⟨14, fun depth hd => ?_⟩
  obtain ⟨d, rfl⟩ : ∃ d, depth = d + 14 := ⟨depth - 14, by omega⟩
  obtain ⟨r, h1, h2, hp⟩ := put_val d ps ok v hv
  have hl := dec_lens_gen (d + 2) ps
  simp only [show d + 2 + 12 = d + 14 from rfl] at hl
  simp only [«decode_put_get_any:ensures/2», Lynx.apply, decEntryG] at hl ⊢
  simp only [Elixir.AshStrangler.LensRT.optsT] at hp
  have hrk : r ∈ keysL ps ∨ r = Term.atom "nil" := by
    by_cases h : v ∈ modsL ps
    · obtain ⟨l, hl', e, -⟩ := h1 h
      exact Or.inl (e ▸ List.mem_map.mpr ⟨(l, v), hl', rfl⟩)
    · exact Or.inr (h2 (hv.resolve_left h))
  obtain ⟨rr, g1, g2, gs, hf⟩ := fwd_key d ps ok nk r hrk
  simp only [Elixir.AshStrangler.LensRT.optsT] at hf
  have hrr : rr = v := by
    by_cases h : v ∈ modsL ps
    · obtain ⟨l, hl', e, -⟩ := h1 h
      subst e
      obtain ⟨m, hm, e2⟩ := g1 (List.mem_map.mpr ⟨(r, v), hl', rfl⟩)
      have := nodup_inj Prod.fst ps nk hm hl' rfl
      rw [e2]
      simpa using congrArg Prod.snd this
    · have hvn := hv.resolve_left h
      subst hvn
      exact (g2 (h2 rfl)).trans rfl
  subst hrr
  simp [hl, hp, hf, Erlang.erlang.«==/2», Term.equal_eq_decide]


end Elixir.AshStrangler.DG

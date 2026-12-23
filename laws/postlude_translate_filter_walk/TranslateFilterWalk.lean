-- SPDX-FileCopyrightText: 2026 Luke Galea
--
-- SPDX-License-Identifier: MIT

module

public import Lynx
import Lynx.Runner.Elab
public import Elixir.AshStrangler.Expr
public import Elixir.AshStrangler.Translate
public import Elixir.AshStrangler.Laws.TranslateFilterWalkTest
public import Erlang.program
@[expose] public section

set_option maxHeartbeats 8000000
set_option maxRecDepth 200000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Elixir.AshStrangler.TranslateFilterWalk

open Lynx Lynx.Term
open Elixir.AshStrangler
open Elixir.AshStrangler.Laws.TranslateFilterWalkTest
open Classical

abbrev DT (d : Nat) : Lynx.Dispatcher := Lynx.Dispatcher.ofTable Erlang.program.fun_table d

def IsAtom (x : Term) : Prop := ∃ s : String, x = Term.atom s
def IsLitT (v : Term) : Prop :=
  IsAtom v ∨ (∃ i : Int, v = Term.integer i) ∨ (∃ b pf, v = Term.bitstring b 0 pf)

theorem andAlso_true (l r : Except Lynx.Exception Lynx.Term)
    (h : Lynx.Except.andAlso l r = .ok Lynx.Term.true) : l = .ok Lynx.Term.true ∧ r = .ok Lynx.Term.true := by
  cases l with
  | error e => simp [Lynx.Except.andAlso, bind, Except.bind] at h
  | ok v =>
    simp only [Lynx.Except.andAlso, bind, Except.bind] at h
    split at h <;> simp_all [Lynx.Term.true]

theorem andAlso_true_b (b : Bool) (l r : Except Lynx.Exception Lynx.Term)
    (h : Lynx.Except.andAlso l r b = .ok Lynx.Term.true) : l = .ok Lynx.Term.true ∧ r = .ok Lynx.Term.true := by
  cases l with
  | error e => simp [Lynx.Except.andAlso, bind, Except.bind] at h
  | ok v =>
    simp only [Lynx.Except.andAlso, bind, Except.bind] at h
    split at h <;> simp_all [Lynx.Term.true]

abbrev kvT (k t : Term) : Term := Term.cons (Term.atom "kv") (Term.cons k (Term.cons t Term.nil))

-- The compact filters the laws quantify over, with the Term shapes the law module writes.
mutual
inductive Tr : Term → Prop
  | ref (a : Term) : IsAtom a → Tr (Term.cons (Term.atom "ref") (Term.cons a Term.nil))
  | rel (a : Term) : IsAtom a → Tr (Term.cons (Term.atom "rel") (Term.cons a Term.nil))
  | lit (v : Term) : IsLitT v → Tr (Term.cons (Term.atom "lit") (Term.cons v Term.nil))
  | date : Tr (Term.cons (Term.atom "date") Term.nil)
  | unk : Tr (Term.cons (Term.atom "unknown") Term.nil)
  | exi (e : Term) : Tr e → Tr (Term.cons (Term.atom "exists") (Term.cons e Term.nil))
  | par (e : Term) : Tr e → Tr (Term.cons (Term.atom "parent") (Term.cons e Term.nil))
  | bool (o l r : Term) : (o = Term.atom "and" ∨ o = Term.atom "or") → Tr l → Tr r →
      Tr (Term.cons (Term.atom "bool") (Term.cons o (Term.cons l (Term.cons r Term.nil))))
  | neg (e : Term) : Tr e → Tr (Term.cons (Term.atom "not") (Term.cons e Term.nil))
  | op (m l r : Term) : (m = Term.atom "eq" ∨ m = Term.atom "neq" ∨ m = Term.atom "in" ∨ m = Term.atom "gt") →
      Tr l → Tr r →
      Tr (Term.cons (Term.atom "op") (Term.cons m (Term.cons l (Term.cons r Term.nil))))
  | call (n args : Term) : IsAtom n → TrL args →
      Tr (Term.cons (Term.atom "call") (Term.cons n (Term.cons args Term.nil)))
  | fn (args : Term) : TrA args → Tr (Term.cons (Term.atom "fun") (Term.cons args Term.nil))
  | cus (e s : Term) : Tr e → Tr s →
      Tr (Term.cons (Term.atom "custom") (Term.cons e (Term.cons s Term.nil)))
  | lst (es : Term) : TrL es → Tr (Term.cons (Term.atom "list") (Term.cons es Term.nil))
inductive TrL : Term → Prop
  | nil : TrL Term.nil
  | cons (t rest : Term) : Tr t → TrL rest → TrL (Term.cons t rest)
inductive TrA : Term → Prop
  | nil : TrA Term.nil
  | kv (k t rest : Term) : IsAtom k → Tr t → TrA rest → TrA (Term.cons (kvT k t) rest)
  | plain (t rest : Term) : Tr t → TrA rest → TrA (Term.cons t rest)
end

theorem lit_of (v : Term) (h : «lit?/1» v = .ok Term.true) : IsLitT v := by
  cases v <;> simp_all [«lit?/1», Lynx.Except.orElse, Erlang.erlang.«is_atom/1», Erlang.erlang.«is_integer/1»,
    Erlang.erlang.«is_binary/1», IsLitT, IsAtom, Term.true, Term.false]
  rename_i bytes lastBits valid
  obtain ⟨k, hk⟩ := lastBits
  cases k with
  | zero => rfl
  | succ k => exfalso; simp_all [Term.true, Term.false]

theorem atom_of (x : Term) (h : Erlang.erlang.«is_atom/1» x = .ok Term.true) : IsAtom x := by
  cases x <;> simp_all [Erlang.erlang.«is_atom/1», IsAtom, Term.true, Term.false]

theorem mem_of (o : Term) (h : Except.ok (o.isMember [Term.atom "and", Term.atom "or"]) = (Except.ok Term.true : Except Lynx.Exception Term)) :
    o = Term.atom "and" ∨ o = Term.atom "or" := by
  simp [Lynx.Term.isMember, Term.true] at h
  by_cases h1 : o = Term.atom "and"
  · exact Or.inl h1
  · exact Or.inr (h h1)

theorem operator_of (m : Term) (h : «operator?/1» m = .ok Term.true) :
    m = Term.atom "eq" ∨ m = Term.atom "neq" ∨ m = Term.atom "in" ∨ m = Term.atom "gt" := by
  unfold «operator?/1» at h
  simp only [Lynx.Except.orElse] at h
  by_cases h1 : m = Term.atom "eq"
  · exact Or.inl h1
  by_cases h2 : m = Term.atom "neq"
  · exact Or.inr (Or.inl h2)
  by_cases h3 : m = Term.atom "in"
  · exact Or.inr (Or.inr (Or.inl h3))
  by_cases h4 : m = Term.atom "gt"
  · exact Or.inr (Or.inr (Or.inr h4))
  exfalso
  simp [Lynx.Term.isMember, Term.true, Term.false, Erlang.erlang.«==/2», h1, h2, h3, h4] at h


theorem tree_of_aux : ∀ (n : Nat) (t : Term), sizeOf t ≤ n →
    («tree?/1» t = .ok Term.true → Tr t) ∧ («trees?/1» t = .ok Term.true → TrL t) ∧
    («args?/1» t = .ok Term.true → TrA t) := by
  intro n
  induction n with
  | zero =>
    intro t ht
    have : 0 < sizeOf t := by cases t <;> simp <;> omega
    omega
  | succ n ih =>
    intro t ht
    refine ⟨?_, ?_, ?_⟩
    · intro h
      unfold «tree?/1» at h
      split at h
      all_goals first | (exfalso; simp_all [Term.true, Term.false]; done) | skip
      · rename_i _ a
        exact Tr.ref _ (atom_of _ h)
      · rename_i _ a
        exact Tr.rel _ (atom_of _ h)
      · rename_i _ v
        exact Tr.lit _ (lit_of _ h)
      · exact Tr.date
      · exact Tr.unk
      · rename_i _ e
        have hs : sizeOf e ≤ n := by simp at ht; omega
        exact Tr.exi _ ((ih e hs).1 h)
      · rename_i _ e
        have hs : sizeOf e ≤ n := by simp at ht; omega
        exact Tr.par _ ((ih e hs).1 h)
      · rename_i _ o l r
        obtain ⟨h1, h2⟩ := andAlso_true_b _ _ _ h
        obtain ⟨h11, h12⟩ := andAlso_true _ _ h1
        have hl : sizeOf l ≤ n := by simp at ht; omega
        have hr : sizeOf r ≤ n := by simp at ht; omega
        exact Tr.bool _ _ _ (mem_of _ h11) ((ih l hl).1 h12) ((ih r hr).1 h2)
      · rename_i _ e
        have hs : sizeOf e ≤ n := by simp at ht; omega
        exact Tr.neg _ ((ih e hs).1 h)
      · rename_i _ m l r
        obtain ⟨h1, h2⟩ := andAlso_true_b _ _ _ h
        obtain ⟨h11, h12⟩ := andAlso_true_b _ _ _ h1
        have hl : sizeOf l ≤ n := by simp at ht; omega
        have hr : sizeOf r ≤ n := by simp at ht; omega
        exact Tr.op _ _ _ (operator_of _ h11) ((ih l hl).1 h12) ((ih r hr).1 h2)
      · rename_i _ m args
        obtain ⟨h1, h2⟩ := andAlso_true _ _ h
        have hs : sizeOf args ≤ n := by simp at ht; omega
        exact Tr.call _ _ (atom_of _ h1) ((ih args hs).2.1 h2)
      · rename_i _ args
        have hs : sizeOf args ≤ n := by simp at ht; omega
        exact Tr.fn _ ((ih args hs).2.2 h)
      · rename_i _ e s
        obtain ⟨h1, h2⟩ := andAlso_true_b _ _ _ h
        have hl : sizeOf e ≤ n := by simp at ht; omega
        have hr : sizeOf s ≤ n := by simp at ht; omega
        exact Tr.cus _ _ ((ih e hl).1 h1) ((ih s hr).1 h2)
      · rename_i _ es
        have hs : sizeOf es ≤ n := by simp at ht; omega
        exact Tr.lst _ ((ih es hs).2.1 h)
    · intro h
      unfold «trees?/1» at h
      split at h
      all_goals first | (exfalso; simp_all [Term.true, Term.false]; done) | skip
      · exact TrL.nil
      · rename_i _ t rest
        obtain ⟨h1, h2⟩ := andAlso_true_b _ _ _ h
        have ht1 : sizeOf t ≤ n := by simp at ht; omega
        have ht2 : sizeOf rest ≤ n := by simp at ht; omega
        exact TrL.cons _ _ ((ih t ht1).1 h1) ((ih rest ht2).2.1 h2)
    · intro h
      unfold «args?/1» at h
      split at h
      all_goals first | (exfalso; simp_all [Term.true, Term.false]; done) | skip
      · exact TrA.nil
      · rename_i _ k t rest
        obtain ⟨h1, h2⟩ := andAlso_true_b _ _ _ h
        obtain ⟨h11, h12⟩ := andAlso_true_b _ _ _ h1
        have ht1 : sizeOf t ≤ n := by simp at ht; omega
        have ht2 : sizeOf rest ≤ n := by simp at ht; omega
        exact TrA.kv _ _ _ (atom_of _ h11) ((ih t ht1).1 h12) ((ih rest ht2).2.2 h2)
      · rename_i _ t rest _
        obtain ⟨h1, h2⟩ := andAlso_true_b _ _ _ h
        have ht1 : sizeOf t ≤ n := by simp at ht; omega
        have ht2 : sizeOf rest ≤ n := by simp at ht; omega
        exact TrA.plain _ _ ((ih t ht1).1 h1) ((ih rest ht2).2.2 h2)

theorem tree_of (t : Term) (h : «tree?/1» t = .ok Term.true) : Tr t := (tree_of_aux _ t (Nat.le_refl _)).1 h


abbrev A (s : String) : Term := Term.atom s
abbrev NilT : Term := Term.atom "nil"
abbrev relPath : Term := Term.cons (A "rel") Term.nil

def refT (a p : Term) : Term := Term.map
  [(A "__struct__", A "Elixir.Ash.Query.Ref"), (A "bare?", NilT), (A "combinations?", A "false"),
   (A "input?", NilT), (A "resource", NilT), (A "simple_equality?", NilT), (A "attribute", a),
   (A "relationship_path", p)]

def dateT : Term := Term.map
  [(A "__struct__", A "Elixir.Date"), (A "calendar", A "Elixir.Calendar.ISO"), (A "day", Term.integer 1),
   (A "month", Term.integer 1), (A "year", Term.integer 2026)]

def uriT : Term := Term.map
  [(A "__struct__", A "Elixir.URI"), (A "authority", NilT), (A "fragment", NilT),
   (A "host", Term.bitstring ⟨#[101, 120, 97, 109, 112, 108, 101, 46, 116, 101, 115, 116]⟩ 0 (Lynx.Term.Bitstring.valid_aligned _)),
   (A "path", NilT), (A "port", NilT), (A "query", NilT), (A "scheme", NilT), (A "userinfo", NilT)]

def existsT (e : Term) : Term := Term.map
  [(A "__struct__", A "Elixir.Ash.Query.Exists"), (A "input?", A "false"), (A "related?", A "true"),
   (A "resource", NilT), (A "path", relPath), (A "expr", e), (A "at_path", Term.nil)]

def parentT (e : Term) : Term := Term.map [(A "__struct__", A "Elixir.Ash.Query.Parent"), (A "expr", e)]

def boolT (o l r : Term) : Term := Term.map
  [(A "__struct__", A "Elixir.Ash.Query.BooleanExpression"), (A "op", o), (A "left", l), (A "right", r)]

def notT (e : Term) : Term := Term.map [(A "__struct__", A "Elixir.Ash.Query.Not"), (A "expression", e)]

def opT (m sym : String) (l r : Term) : Term := Term.map
  [(A "__struct__", A m), (A "__operator__?", A "true"), (A "__predicate__?", A "true"),
   (A "embedded?", A "false"), (A "operator", A sym), (A "left", l), (A "right", r)]

def callT (n args : Term) : Term := Term.map
  [(A "__struct__", A "Elixir.Ash.Query.Call"), (A "operator?", A "false"), (A "name", n),
   (A "args", args), (A "relationship_path", Term.nil)]

def containsT (args : Term) : Term := Term.map
  [(A "__struct__", A "Elixir.Ash.Query.Function.Contains"), (A "__function__?", A "true"),
   (A "__predicate__?", A "true"), (A "embedded?", A "false"), (A "extra", Term.map []),
   (A "name", A "contains"), (A "arguments", args)]

def customT (e s : Term) : Term := Term.map
  [(A "__struct__", A "Elixir.Ash.CustomExpression"), (A "arguments", NilT), (A "module", NilT),
   (A "expression", e), (A "simple_expression", s)]

def hydT (e : Term) : Term := Term.tuple #[A "hydrated", e, A "source"]

abbrev EqM : String := "Elixir.Ash.Query.Operator.Eq"
abbrev NeqM : String := "Elixir.Ash.Query.Operator.NotEq"
abbrev InM : String := "Elixir.Ash.Query.Operator.In"
abbrev GtM : String := "Elixir.Ash.Query.Operator.GreaterThan"

-- the struct and symbol the operator tag stands for
noncomputable def opMod (m : Term) : String :=
  if m = A "eq" then EqM else if m = A "neq" then NeqM else if m = A "in" then InM else GtM
noncomputable def opSym (m : Term) : String :=
  if m = A "eq" then "==" else if m = A "neq" then "!=" else if m = A "in" then "in" else ">"

theorem tr_not_kv {t : Term} (ht : Tr t) (k x : Term) : t ≠ kvT k x := by
  intro h
  cases ht <;> simp [kvT] at h

mutual
theorem build_ex : ∀ {t : Term}, Tr t → ∃ b, «build/1» t = .ok b
  | _, .ref a _ => by simp [«build/1»]
  | _, .rel a _ => by simp [«build/1»]
  | _, .lit v _ => by simp [«build/1»]
  | _, .date => by simp [«build/1»]
  | _, .unk => by simp [«build/1»]
  | _, .exi e he => by
    obtain ⟨be, hbe⟩ := build_ex he
    simp [«build/1», hbe]
  | _, .par e he => by
    obtain ⟨be, hbe⟩ := build_ex he
    simp [«build/1», hbe]
  | _, .bool o l r _ hl hr => by
    obtain ⟨bl, hbl⟩ := build_ex hl
    obtain ⟨br, hbr⟩ := build_ex hr
    simp [«build/1», hbl, hbr]
  | _, .neg e he => by
    obtain ⟨be, hbe⟩ := build_ex he
    simp [«build/1», hbe]
  | _, .op m l r hm hl hr => by
    obtain ⟨bl, hbl⟩ := build_ex hl
    obtain ⟨br, hbr⟩ := build_ex hr
    rcases hm with rfl | rfl | rfl | rfl <;> simp [«build/1», hbl, hbr]
  | _, .call n args _ hargs => by
    obtain ⟨bs, hbs⟩ := build_all_ex hargs
    simp [«build/1», hbs]
  | _, .fn args hargs => by
    obtain ⟨bs, hbs⟩ := build_args_ex hargs
    simp [«build/1», hbs]
  | _, .cus e s he hs => by
    obtain ⟨be, hbe⟩ := build_ex he
    obtain ⟨bs, hbs⟩ := build_ex hs
    simp [«build/1», hbe, hbs]
  | _, .lst es hes => by
    obtain ⟨bs, hbs⟩ := build_all_ex hes
    simp [«build/1», hbs]
theorem build_all_ex : ∀ {l : Term}, TrL l → ∃ bs, «build_all/1» l = .ok bs
  | _, .nil => by simp [«build_all/1»]
  | _, .cons t rest ht hrest => by
    obtain ⟨b, hb⟩ := build_ex ht
    obtain ⟨bs, hbs⟩ := build_all_ex hrest
    simp [«build_all/1», hb, hbs]
theorem build_args_ex : ∀ {l : Term}, TrA l → ∃ bs, «build_args/1» l = .ok bs
  | _, .nil => by simp [«build_args/1»]
  | _, .kv k t rest _ ht hrest => by
    obtain ⟨b, hb⟩ := build_ex ht
    obtain ⟨bs, hbs⟩ := build_args_ex hrest
    simp [«build_args/1», hb, hbs]
  | _, .plain t rest ht hrest => by
    obtain ⟨b, hb⟩ := build_ex ht
    obtain ⟨bs, hbs⟩ := build_args_ex hrest
    have hn := tr_not_kv ht
    cases ht <;> simp [«build_args/1», hb, hbs] at hb ⊢
end
abbrev okT (x : Term) : Term := Term.tuple #[A "ok", x]
abbrev errT (w n : Term) : Term := Term.tuple #[A "error", Term.tuple #[w, n]]

theorem build_ref_eq (a : Term) : «build/1» (Term.cons (A "ref") (Term.cons a Term.nil)) = .ok (refT a Term.nil) := by
  simp [«build/1», refT]
theorem build_rel_eq (a : Term) : «build/1» (Term.cons (A "rel") (Term.cons a Term.nil)) = .ok (refT a relPath) := by
  simp [«build/1», refT, relPath]

theorem sb_rel (D : Lynx.Dispatcher) (L a H : Term) :
    Translate.«substitute/3» D L (refT a relPath) H = .ok (errT Translate.lynx_literal_moeuduak (refT a relPath)) := by
  rw [Translate.«substitute/3».eq_def]
  simp [refT, relPath, Lynx.Term.getMapKeys, Lynx.Term.equalExact_eq_decide, Lynx.Except.guard]

theorem sb_exists (D : Lynx.Dispatcher) (L e H : Term) :
    Translate.«substitute/3» D L (existsT e) H = .ok (errT (Term.bitstring ⟨#[65, 115, 104, 46, 81, 117, 101, 114, 121, 46, 69, 120, 105, 115, 116, 115]⟩ 0 (Lynx.Term.Bitstring.valid_aligned _)) (existsT e)) := by
  rw [Translate.«substitute/3».eq_def]
  simp [existsT, relPath, Lynx.Term.getMapKeys, Lynx.Term.equalExact_eq_decide, Lynx.Except.guard]

abbrev WhyExists : Term := Term.bitstring ⟨#[65, 115, 104, 46, 81, 117, 101, 114, 121, 46, 69, 120, 105, 115, 116, 115]⟩ 0 (Lynx.Term.Bitstring.valid_aligned _)
abbrev WhyUnk : Term := Term.bitstring ⟨#[97, 32, 102, 105, 108, 116, 101, 114, 32, 110, 111, 100, 101, 32, 105, 116, 32, 100, 111, 101, 115, 32, 110, 111, 116, 32, 119, 97, 108, 107]⟩ 0 (Lynx.Term.Bitstring.valid_aligned _)
abbrev WhyParent : Term := Term.bitstring ⟨#[65, 115, 104, 46, 81, 117, 101, 114, 121, 46, 80, 97, 114, 101, 110, 116]⟩ 0 (Lynx.Term.Bitstring.valid_aligned _)

theorem sb_parent (D : Lynx.Dispatcher) (L e H : Term) :
    Translate.«substitute/3» D L (parentT e) H = .ok (errT WhyParent (parentT e)) := by
  rw [Translate.«substitute/3».eq_def]
  simp [parentT, Lynx.Term.getMapKeys, Lynx.Term.equalExact_eq_decide, Lynx.Except.guard]

theorem sb_bool_ok (D : Lynx.Dispatcher) (L o l r x y H : Term)
    (hl : Translate.«substitute/3» D L l H = .ok (okT x)) (hr : Translate.«substitute/3» D L r H = .ok (okT y)) :
    Translate.«substitute/3» D L (boolT o l r) H = .ok (okT (boolT o x y)) := by
  rw [Translate.«substitute/3».eq_def]
  simp [boolT, Lynx.Term.getMapKeys, Lynx.Term.equalExact_eq_decide, Lynx.Except.guard, hl, hr,
    Erlang.erlang.«is_map/1», Erlang.maps.«update/3», Lynx.Term.mapPut]

theorem sb_bool_e1 (D : Lynx.Dispatcher) (L o l r w n H : Term)
    (hl : Translate.«substitute/3» D L l H = .ok (errT w n)) :
    Translate.«substitute/3» D L (boolT o l r) H = .ok (errT w n) := by
  rw [Translate.«substitute/3».eq_def]
  simp [boolT, Lynx.Term.getMapKeys, Lynx.Term.equalExact_eq_decide, Lynx.Except.guard, hl]

theorem sb_bool_e2 (D : Lynx.Dispatcher) (L o l r x w n H : Term)
    (hl : Translate.«substitute/3» D L l H = .ok (okT x)) (hr : Translate.«substitute/3» D L r H = .ok (errT w n)) :
    Translate.«substitute/3» D L (boolT o l r) H = .ok (errT w n) := by
  rw [Translate.«substitute/3».eq_def]
  simp [boolT, Lynx.Term.getMapKeys, Lynx.Term.equalExact_eq_decide, Lynx.Except.guard, hl, hr]

theorem sb_not_ok (D : Lynx.Dispatcher) (L e x H : Term)
    (he : Translate.«substitute/3» D L e H = .ok (okT x)) :
    Translate.«substitute/3» D L (notT e) H = .ok (okT (notT x)) := by
  rw [Translate.«substitute/3».eq_def]
  simp [notT, Lynx.Term.getMapKeys, Lynx.Term.equalExact_eq_decide, Lynx.Except.guard, he,
    Erlang.erlang.«is_map/1», Erlang.maps.«update/3», Lynx.Term.mapPut]

theorem sb_not_e (D : Lynx.Dispatcher) (L e w n H : Term)
    (he : Translate.«substitute/3» D L e H = .ok (errT w n)) :
    Translate.«substitute/3» D L (notT e) H = .ok (errT w n) := by
  rw [Translate.«substitute/3».eq_def]
  simp [notT, Lynx.Term.getMapKeys, Lynx.Term.equalExact_eq_decide, Lynx.Except.guard, he]

def IsOpM (md : String) : Prop := md = EqM ∨ md = NeqM ∨ md = InM ∨ md = GtM

theorem sb_op_ok (D : Lynx.Dispatcher) (L l r x y H : Term) (md sy : String) (hm : IsOpM md)
    (hl : Translate.«substitute/3» D L l H = .ok (okT x)) (hr : Translate.«substitute/3» D L r H = .ok (okT y)) :
    Translate.«substitute/3» D L (opT md sy l r) H = .ok (okT (opT md sy x y)) := by
  rw [Translate.«substitute/3».eq_def]
  rcases hm with rfl | rfl | rfl | rfl <;>
  simp [opT, EqM, NeqM, InM, GtM, Lynx.Term.getMapKeys, Lynx.Term.equalExact_eq_decide, Lynx.Except.guard, hl, hr,
    Erlang.erlang.«is_map/1», Erlang.maps.«update/3», Lynx.Term.mapPut]

theorem sb_op_e1 (D : Lynx.Dispatcher) (L l r w n H : Term) (md sy : String) (hm : IsOpM md)
    (hl : Translate.«substitute/3» D L l H = .ok (errT w n)) :
    Translate.«substitute/3» D L (opT md sy l r) H = .ok (errT w n) := by
  rw [Translate.«substitute/3».eq_def]
  rcases hm with rfl | rfl | rfl | rfl <;>
  simp [opT, EqM, NeqM, InM, GtM, Lynx.Term.getMapKeys, Lynx.Term.equalExact_eq_decide, Lynx.Except.guard, hl]

theorem sb_op_e2 (D : Lynx.Dispatcher) (L l r x w n H : Term) (md sy : String) (hm : IsOpM md)
    (hl : Translate.«substitute/3» D L l H = .ok (okT x)) (hr : Translate.«substitute/3» D L r H = .ok (errT w n)) :
    Translate.«substitute/3» D L (opT md sy l r) H = .ok (errT w n) := by
  rw [Translate.«substitute/3».eq_def]
  rcases hm with rfl | rfl | rfl | rfl <;>
  simp [opT, EqM, NeqM, InM, GtM, Lynx.Term.getMapKeys, Lynx.Term.equalExact_eq_decide, Lynx.Except.guard, hl, hr]

theorem sb_custom_ok (D : Lynx.Dispatcher) (L e s x y H : Term)
    (he : Translate.«substitute/3» D L e H = .ok (okT x)) (hs : Translate.«substitute/3» D L s H = .ok (okT y)) :
    Translate.«substitute/3» D L (customT e s) H = .ok (okT (customT x y)) := by
  rw [Translate.«substitute/3».eq_def]
  simp [customT, Lynx.Term.getMapKeys, Lynx.Term.equalExact_eq_decide, Lynx.Except.guard, he, hs,
    Erlang.erlang.«is_map/1», Erlang.maps.«update/3», Lynx.Term.mapPut]

theorem sb_custom_e1 (D : Lynx.Dispatcher) (L e s w n H : Term)
    (he : Translate.«substitute/3» D L e H = .ok (errT w n)) :
    Translate.«substitute/3» D L (customT e s) H = .ok (errT w n) := by
  rw [Translate.«substitute/3».eq_def]
  simp [customT, Lynx.Term.getMapKeys, Lynx.Term.equalExact_eq_decide, Lynx.Except.guard, he]

theorem sb_custom_e2 (D : Lynx.Dispatcher) (L e s x w n H : Term)
    (he : Translate.«substitute/3» D L e H = .ok (okT x)) (hs : Translate.«substitute/3» D L s H = .ok (errT w n)) :
    Translate.«substitute/3» D L (customT e s) H = .ok (errT w n) := by
  rw [Translate.«substitute/3».eq_def]
  simp [customT, Lynx.Term.getMapKeys, Lynx.Term.equalExact_eq_decide, Lynx.Except.guard, he, hs]

theorem sb_call_ok (D : Lynx.Dispatcher) (L n args x H : Term)
    (ha : Translate.«substitute_all/3» D L args H = .ok (okT x)) :
    Translate.«substitute/3» D L (callT n args) H = .ok (okT (callT n x)) := by
  rw [Translate.«substitute/3».eq_def]
  simp [callT, Lynx.Term.getMapKeys, Lynx.Term.equalExact_eq_decide, Lynx.Except.guard, ha,
    Erlang.erlang.«is_map/1», Erlang.maps.«update/3», Lynx.Term.mapPut]

theorem sb_call_e (D : Lynx.Dispatcher) (L n args w nd H : Term)
    (ha : Translate.«substitute_all/3» D L args H = .ok (errT w nd)) :
    Translate.«substitute/3» D L (callT n args) H = .ok (errT w nd) := by
  rw [Translate.«substitute/3».eq_def]
  simp [callT, Lynx.Term.getMapKeys, Lynx.Term.equalExact_eq_decide, Lynx.Except.guard, ha]

theorem sb_fun_ok (D : Lynx.Dispatcher) (L args x H : Term)
    (ha : Translate.«substitute_arguments/3» D L args H = .ok (okT x)) :
    Translate.«substitute/3» D L (containsT args) H = .ok (okT (containsT x)) := by
  rw [Translate.«substitute/3».eq_def]
  simp [containsT, Lynx.Term.getMapKeys, Lynx.Term.equalExact_eq_decide, Lynx.Except.guard, ha,
    Erlang.erlang.«is_map/1», Erlang.maps.«update/3», Lynx.Term.mapPut]

theorem sb_fun_e (D : Lynx.Dispatcher) (L args w nd H : Term)
    (ha : Translate.«substitute_arguments/3» D L args H = .ok (errT w nd)) :
    Translate.«substitute/3» D L (containsT args) H = .ok (errT w nd) := by
  rw [Translate.«substitute/3».eq_def]
  simp [containsT, Lynx.Term.getMapKeys, Lynx.Term.equalExact_eq_decide, Lynx.Except.guard, ha]

theorem sb_date (D : Lynx.Dispatcher) (L H : Term) :
    Translate.«substitute/3» D L dateT H = .ok (okT dateT) := by
  rw [Translate.«substitute/3».eq_def]
  simp [dateT, Lynx.Term.getMapKeys, Lynx.Term.equalExact_eq_decide, Lynx.Except.guard, Lynx.Term.isMember]

theorem sb_unk (D : Lynx.Dispatcher) (L H : Term) :
    Translate.«substitute/3» D L uriT H = .ok (errT WhyUnk uriT) := by
  rw [Translate.«substitute/3».eq_def]
  simp [uriT, Lynx.Term.getMapKeys, Lynx.Term.equalExact_eq_decide, Lynx.Except.guard, Lynx.Term.isMember]

theorem sb_lit (D : Lynx.Dispatcher) (L v H : Term) (hv : IsLitT v) :
    Translate.«substitute/3» D L v H = .ok (okT v) := by
  rw [Translate.«substitute/3».eq_def]
  rcases hv with ⟨s, rfl⟩ | ⟨i, rfl⟩ | ⟨b, pf, rfl⟩ <;>
  simp [Lynx.Term.getMapKeys, Lynx.Term.equalExact_eq_decide, Lynx.Except.guard, Lynx.Term.isMember,
    Erlang.erlang.«is_list/1», Erlang.erlang.«is_tuple/1», Erlang.erlang.«is_map/1»]

theorem sa_nil (D : Lynx.Dispatcher) (L H : Term) :
    Translate.«substitute_all/3» D L Term.nil H = .ok (okT Term.nil) := by
  rw [Translate.«substitute_all/3».eq_def]; simp

theorem sa_ok (D : Lynx.Dispatcher) (L x rest x' r' H : Term)
    (hx : Translate.«substitute/3» D L x H = .ok (okT x'))
    (hr : Translate.«substitute_all/3» D L rest H = .ok (okT r')) :
    Translate.«substitute_all/3» D L (Term.cons x rest) H = .ok (okT (Term.cons x' r')) := by
  rw [Translate.«substitute_all/3».eq_def]; simp [hx, hr]

theorem sa_e1 (D : Lynx.Dispatcher) (L x rest w n H : Term)
    (hx : Translate.«substitute/3» D L x H = .ok (errT w n)) :
    Translate.«substitute_all/3» D L (Term.cons x rest) H = .ok (errT w n) := by
  rw [Translate.«substitute_all/3».eq_def]; simp [hx]

theorem sa_e2 (D : Lynx.Dispatcher) (L x rest x' w n H : Term)
    (hx : Translate.«substitute/3» D L x H = .ok (okT x'))
    (hr : Translate.«substitute_all/3» D L rest H = .ok (errT w n)) :
    Translate.«substitute_all/3» D L (Term.cons x rest) H = .ok (errT w n) := by
  rw [Translate.«substitute_all/3».eq_def]; simp [hx, hr]

theorem sg_nil (D : Lynx.Dispatcher) (L H : Term) :
    Translate.«substitute_arguments/3» D L Term.nil H = .ok (okT Term.nil) := by
  rw [Translate.«substitute_arguments/3».eq_def]; simp

theorem sg_kv_ok (D : Lynx.Dispatcher) (L k t rest t' r' H : Term) (hk : IsAtom k)
    (ht : Translate.«substitute/3» D L t H = .ok (okT t'))
    (hr : Translate.«substitute_arguments/3» D L rest H = .ok (okT r')) :
    Translate.«substitute_arguments/3» D L (Term.cons (Term.tuple #[k, t]) rest) H =
      .ok (okT (Term.cons (Term.tuple #[k, t']) r')) := by
  obtain ⟨s, rfl⟩ := hk
  rw [Translate.«substitute_arguments/3».eq_def]; simp [ht, hr]

theorem sg_kv_e1 (D : Lynx.Dispatcher) (L k t rest w n H : Term) (hk : IsAtom k)
    (ht : Translate.«substitute/3» D L t H = .ok (errT w n)) :
    Translate.«substitute_arguments/3» D L (Term.cons (Term.tuple #[k, t]) rest) H = .ok (errT w n) := by
  obtain ⟨s, rfl⟩ := hk
  rw [Translate.«substitute_arguments/3».eq_def]; simp [ht]

theorem sg_kv_e2 (D : Lynx.Dispatcher) (L k t rest t' w n H : Term) (hk : IsAtom k)
    (ht : Translate.«substitute/3» D L t H = .ok (okT t'))
    (hr : Translate.«substitute_arguments/3» D L rest H = .ok (errT w n)) :
    Translate.«substitute_arguments/3» D L (Term.cons (Term.tuple #[k, t]) rest) H = .ok (errT w n) := by
  obtain ⟨s, rfl⟩ := hk
  rw [Translate.«substitute_arguments/3».eq_def]; simp [ht, hr]

-- an argument that is not an `{atom, value}` pair
def NotKv (t : Term) : Prop := ∀ k v, t ≠ Term.tuple #[k, v]

theorem sg_plain_ok (D : Lynx.Dispatcher) (L t rest t' r' H : Term) (hn : NotKv t)
    (ht : Translate.«substitute/3» D L t H = .ok (okT t'))
    (hr : Translate.«substitute_arguments/3» D L rest H = .ok (okT r')) :
    Translate.«substitute_arguments/3» D L (Term.cons t rest) H = .ok (okT (Term.cons t' r')) := by
  rw [Translate.«substitute_arguments/3».eq_def]
  split
  all_goals first
    | (simp_all; done)
    | (exfalso; rename_i k v rest' heq; simp at heq; exact hn _ _ heq.1)
    | (simp at *; rename_i hh; obtain ⟨h1, h2⟩ := hh; subst h1; subst h2; simp [ht, hr])

theorem sg_plain_e1 (D : Lynx.Dispatcher) (L t rest w n H : Term) (hn : NotKv t)
    (ht : Translate.«substitute/3» D L t H = .ok (errT w n)) :
    Translate.«substitute_arguments/3» D L (Term.cons t rest) H = .ok (errT w n) := by
  rw [Translate.«substitute_arguments/3».eq_def]
  split
  all_goals first
    | (simp_all; done)
    | (exfalso; rename_i k v rest' heq; simp at heq; exact hn _ _ heq.1)
    | (simp at *; rename_i hh; obtain ⟨h1, h2⟩ := hh; subst h1; subst h2; simp [ht])

theorem sg_plain_e2 (D : Lynx.Dispatcher) (L t rest t' w n H : Term) (hn : NotKv t)
    (ht : Translate.«substitute/3» D L t H = .ok (okT t'))
    (hr : Translate.«substitute_arguments/3» D L rest H = .ok (errT w n)) :
    Translate.«substitute_arguments/3» D L (Term.cons t rest) H = .ok (errT w n) := by
  rw [Translate.«substitute_arguments/3».eq_def]
  split
  all_goals first
    | (simp_all; done)
    | (exfalso; rename_i k v rest' heq; simp at heq; exact hn _ _ heq.1)
    | (simp at *; rename_i hh; obtain ⟨h1, h2⟩ := hh; subst h1; subst h2; simp [ht, hr])

theorem sb_nil (D : Lynx.Dispatcher) (L H : Term) :
    Translate.«substitute/3» D L Term.nil H = Translate.«substitute_all/3» D L Term.nil H := by
  rw [Translate.«substitute/3».eq_def]
  simp [Lynx.Term.getMapKeys, Lynx.Term.equalExact_eq_decide, Lynx.Except.guard, Lynx.Term.isMember,
    Erlang.erlang.«is_list/1»]

theorem sb_cons (D : Lynx.Dispatcher) (L x y H : Term) :
    Translate.«substitute/3» D L (Term.cons x y) H = Translate.«substitute_all/3» D L (Term.cons x y) H := by
  rw [Translate.«substitute/3».eq_def]
  simp [Lynx.Term.getMapKeys, Lynx.Term.equalExact_eq_decide, Lynx.Except.guard, Lynx.Term.isMember,
    Erlang.erlang.«is_list/1»]

-- --- a façade reference: the lens table ---------------------------------------------------------

theorem imp_ref (a : Term) : Translate.«refusal/1» (refT a Term.nil) = .ok NilT := by
  rw [Translate.«refusal/1».eq_def]
  simp [refT, Lynx.Term.getMapKeys, Lynx.Term.equalExact_eq_decide, Lynx.Except.guard, Lynx.Term.isMember,
    Erlang.erlang.«is_list/1»]

theorem imp_leaf (v : Term) (h : IsLitT v) : Translate.«refusal/1» v = .ok NilT := by
  rw [Translate.«refusal/1».eq_def]
  rcases h with ⟨s, rfl⟩ | ⟨i, rfl⟩ | ⟨b, pf, rfl⟩ <;>
    simp [Lynx.Term.getMapKeys, Lynx.Except.guard, Erlang.erlang.«is_list/1»]

abbrev ashF : Term := Term.function Bool.false "Elixir.AshStrangler.Translate" "ash_node" 1 #[]

theorem DT_succ (m : Nat) : DT (m + 1) = Lynx.Dispatcher.step Erlang.program.fun_table (some (DT m)) := rfl

theorem ash_node_leaf (D : Lynx.Dispatcher) (v : Term) (h : IsLitT v) : Translate.«ash_node/1» D v = .ok v := by
  rcases h with ⟨s, rfl⟩ | ⟨i, rfl⟩ | ⟨b, pf, rfl⟩ <;>
    simp [Translate.«ash_node/1», Lynx.Term.getMapKeys]

theorem map_leaf (m : Nat) (v : Term) (h : IsLitT v) : Elixir.AshStrangler.Expr.«map/2» (DT (m + 2)) v ashF = .ok v := by
  have hl := ash_node_leaf (DT m) v h
  rw [DT_succ]
  rcases h with ⟨s, rfl⟩ | ⟨i, rfl⟩ | ⟨b, pf, rfl⟩ <;>
  simp [Elixir.AshStrangler.Expr.«map/2», Lynx.Dispatcher.step, Lynx.Term.getMapKeys, Lynx.Except.guard, Erlang.erlang.«is_list/1», DT] at hl ⊢ <;>
  exact hl

theorem ash_node_ref (D : Lynx.Dispatcher) (a : Term) : Translate.«ash_node/1» D (refT a Term.nil) = .ok (refT a Term.nil) := by
  simp [Translate.«ash_node/1», refT, Lynx.Term.getMapKeys, Lynx.Term.equalExact_eq_decide]

theorem map_ref (m : Nat) (a : Term) : Elixir.AshStrangler.Expr.«map/2» (DT (m + 2)) (refT a Term.nil) ashF = .ok (refT a Term.nil) := by
  have hl := ash_node_ref (DT m) a
  rw [DT_succ]
  simp [Elixir.AshStrangler.Expr.«map/2», Lynx.Dispatcher.step, refT, Lynx.Term.getMapKeys, Lynx.Term.equalExact_eq_decide,
    Lynx.Except.guard, Erlang.erlang.«is_list/1», DT] at hl ⊢
  exact hl

theorem ash_ref (m : Nat) (a : Term) :
    Translate.«ash_expression/1» (DT (m + 2)) (refT a Term.nil) = .ok (okT (refT a Term.nil)) := by
  simp [Translate.«ash_expression/1», imp_ref, map_ref]

theorem ash_nilT (m : Nat) :
    Translate.«ash_expression/1» (DT (m + 2)) NilT = .ok (okT NilT) := by
  have h := imp_leaf NilT (Or.inl ⟨"nil", rfl⟩)
  have h2 := map_leaf m NilT (Or.inl ⟨"nil", rfl⟩)
  simp [Translate.«ash_expression/1», h, h2]

abbrev HF : Term := Term.function Bool.false "Elixir.AshStrangler.Laws.TranslateFilterWalkTest" "hydrate" 1 #[]

theorem pure_hyd (m : Nat) (x : Term) :
    Lynx.Dispatcher.pure (DT (m + 1)) HF #[x] = «hydrate/1» x := by
  simp [DT]

def LensT (fw comb : Term) : Term := Term.map
  [(A "__struct__", A "Elixir.AshStrangler.Lens"), (A "attribute", NilT), (A "because", NilT),
   (A "entry", NilT), (A "invertible", NilT), (A "opaque?", A "false"), (A "read_only?", A "false"),
   (A "sources", NilT), (A "subtypes", Term.nil), (A "type", NilT), (A "writes", NilT),
   (A "forward", fw), (A "combinator", comb)]

def LensD (comb : Term) : Term := Term.map
  [(A "__struct__", A "Elixir.AshStrangler.Lens"), (A "attribute", NilT), (A "because", NilT),
   (A "combinator", comb), (A "entry", NilT), (A "forward", NilT), (A "invertible", NilT),
   (A "opaque?", A "false"), (A "read_only?", A "false"), (A "sources", NilT), (A "subtypes", Term.nil),
   (A "type", NilT), (A "writes", NilT)]

def Lall : Term := Term.map
  [(A "a", LensT (refT (A "col_a") Term.nil) (A "rename")), (A "b", LensT (refT (A "col_b") Term.nil) (A "rename")),
   (A "d", LensD (A "key")), (A "e", LensD (A "unmapped"))]

theorem lenses_eq : «lenses/0» = .ok Lall := by
  simp [«lenses/0», build_ref_eq, Lall, LensT, LensD, build_ref_eq]

abbrev RefSimp := 0

theorem hyd_col_a : «hydrate/1» (refT (A "col_a") Term.nil) = .ok (okT (hydT (refT (A "col_a") Term.nil))) := by
  simp [«hydrate/1», refT, Lynx.Term.getMapKeys, Lynx.Term.equalExact_eq_decide, hydT]

theorem sb_ref_a (m : Nat) :
    Translate.«substitute/3» (DT (m + 3)) Lall (refT (A "a") Term.nil) HF = .ok (okT (hydT (refT (A "col_a") Term.nil))) := by
  have h := ash_ref (m + 1) (A "col_a")
  rw [Translate.«substitute/3».eq_def]
  simp [refT, Lall, LensT, LensD, Lynx.Term.getMapKeys, Lynx.Term.equalExact_eq_decide, Lynx.Except.guard,
    Translate.«field_name/1», Translate.«fetch_lens/2», Elixir.Map.«get/2», Elixir.Map.«get/3»,
    Erlang.erlang.«==/2», Erlang.erlang.«not/1», Erlang.erlang.«map_get/2», Erlang.erlang.«=:=/2»,
    Lynx.Except.tryWith, Lynx.Except.orElse, Lynx.Term.equalExact_eq_decide]
  have hy := hyd_col_a
  simp only [refT] at h hy
  rw [show m + 3 = m + 1 + 2 from rfl, h]
  simp [hy]
abbrev WhyNoFwd : Term := Term.bitstring ⟨#[105, 116, 32, 104, 97, 115, 32, 110, 111, 32, 102, 111, 114, 119, 97, 114, 100, 32, 108, 101, 110, 115]⟩ 0 (Lynx.Term.Bitstring.valid_aligned _)
abbrev WhyNoCol : Term := Term.bitstring ⟨#[110, 111, 32, 115, 117, 99, 104, 32, 99, 111, 108, 117, 109, 110]⟩ 0 (Lynx.Term.Bitstring.valid_aligned _)

theorem hyd_col_b : «hydrate/1» (refT (A "col_b") Term.nil) = .ok (errT WhyNoCol (refT (A "col_b") Term.nil)) := by
  simp [«hydrate/1», refT, Lynx.Term.getMapKeys, Lynx.Term.equalExact_eq_decide]

theorem hyd_nil : «hydrate/1» NilT = .ok (okT (hydT NilT)) := by
  simp [«hydrate/1», Lynx.Term.getMapKeys, hydT]

theorem sb_ref_b (m : Nat) :
    Translate.«substitute/3» (DT (m + 3)) Lall (refT (A "b") Term.nil) HF = .ok (errT WhyNoCol (refT (A "col_b") Term.nil)) := by
  have h := ash_ref (m + 1) (A "col_b")
  rw [Translate.«substitute/3».eq_def]
  simp [refT, Lall, LensT, LensD, Lynx.Term.getMapKeys, Lynx.Term.equalExact_eq_decide, Lynx.Except.guard,
    Translate.«field_name/1», Translate.«fetch_lens/2», Elixir.Map.«get/2», Elixir.Map.«get/3»,
    Erlang.erlang.«==/2», Erlang.erlang.«not/1», Erlang.erlang.«map_get/2», Erlang.erlang.«=:=/2»,
    Lynx.Except.tryWith, Lynx.Except.orElse, Lynx.Term.equalExact_eq_decide]
  have hy := hyd_col_b
  simp only [refT] at h hy
  rw [show m + 3 = m + 1 + 2 from rfl, h]
  simp [hy]

theorem sb_ref_e (m : Nat) :
    Translate.«substitute/3» (DT (m + 3)) Lall (refT (A "e") Term.nil) HF = .ok (okT (hydT NilT)) := by
  have h := ash_nilT (m + 1)
  rw [Translate.«substitute/3».eq_def]
  simp [refT, Lall, LensT, LensD, Lynx.Term.getMapKeys, Lynx.Term.equalExact_eq_decide, Lynx.Except.guard,
    Translate.«field_name/1», Translate.«fetch_lens/2», Elixir.Map.«get/2», Elixir.Map.«get/3»,
    Erlang.erlang.«==/2», Erlang.erlang.«not/1», Erlang.erlang.«map_get/2», Erlang.erlang.«=:=/2»,
    Lynx.Except.tryWith, Lynx.Except.orElse, Lynx.Term.equalExact_eq_decide, mapLookup]
  rw [show m + 3 = m + 1 + 2 from rfl, h]
  simp [hyd_nil]

theorem sb_ref_d (D : Lynx.Dispatcher) (H : Term) :
    Translate.«substitute/3» D Lall (refT (A "d") Term.nil) H = .ok (errT WhyNoFwd (A "d")) := by
  rw [Translate.«substitute/3».eq_def]
  simp [refT, Lall, LensT, LensD, Lynx.Term.getMapKeys, Lynx.Term.equalExact_eq_decide, Lynx.Except.guard,
    Translate.«field_name/1», Translate.«fetch_lens/2», Elixir.Map.«get/2», Elixir.Map.«get/3»,
    Erlang.erlang.«==/2», Erlang.erlang.«not/1», Erlang.erlang.«map_get/2», Erlang.erlang.«=:=/2»,
    Lynx.Except.tryWith, Lynx.Except.orElse, Lynx.Term.equalExact_eq_decide, mapLookup]

theorem sb_ref_x (D : Lynx.Dispatcher) (H : Term) (s : String) (h1 : s ≠ "a") (h2 : s ≠ "b") (h3 : s ≠ "d") (h4 : s ≠ "e") :
    Translate.«substitute/3» D Lall (refT (A s) Term.nil) H = .ok (errT WhyNoFwd (A s)) := by
  rw [Translate.«substitute/3».eq_def]
  simp [refT, Lall, LensT, LensD, Lynx.Term.getMapKeys, Lynx.Term.equalExact_eq_decide, Lynx.Except.guard,
    Translate.«field_name/1», Translate.«fetch_lens/2», Elixir.Map.«get/2», Elixir.Map.«get/3»,
    Erlang.erlang.«==/2», Erlang.erlang.«not/1», Erlang.erlang.«map_get/2», Erlang.erlang.«=:=/2»,
    Lynx.Except.tryWith, Lynx.Except.orElse, Lynx.Term.equalExact_eq_decide, mapLookup, h1, h2, h3, h4]


-- --- the spec and the walk agree ---------------------------------------------------------------

abbrev HydrOf (e : Term) : Term := Term.cons (A "hydrated") (Term.cons e Term.nil)

theorem build_hyd_eq (e be : Term) (h : «build/1» e = .ok be) :
    «build/1» (HydrOf e) = .ok (hydT be) := by
  simp [«build/1», h, hydT]

theorem build_lit_eq (v : Term) : «build/1» (Term.cons (A "lit") (Term.cons v Term.nil)) = .ok v := by
  simp [«build/1»]

theorem build_date_eq : «build/1» (Term.cons (A "date") Term.nil) = .ok dateT := by
  simp [«build/1», dateT]

theorem build_unk_eq : «build/1» (Term.cons (A "unknown") Term.nil) = .ok uriT := by
  simp [«build/1», uriT]

theorem build_exists_eq (e be : Term) (h : «build/1» e = .ok be) :
    «build/1» (Term.cons (A "exists") (Term.cons e Term.nil)) = .ok (existsT be) := by
  simp [«build/1», h, existsT, relPath]

theorem build_parent_eq (e be : Term) (h : «build/1» e = .ok be) :
    «build/1» (Term.cons (A "parent") (Term.cons e Term.nil)) = .ok (parentT be) := by
  simp [«build/1», h, parentT]

theorem build_bool_eq (o l r bl br : Term) (hl : «build/1» l = .ok bl) (hr : «build/1» r = .ok br) :
    «build/1» (Term.cons (A "bool") (Term.cons o (Term.cons l (Term.cons r Term.nil)))) = .ok (boolT o bl br) := by
  simp [«build/1», hl, hr, boolT]

theorem build_not_eq (e be : Term) (h : «build/1» e = .ok be) :
    «build/1» (Term.cons (A "not") (Term.cons e Term.nil)) = .ok (notT be) := by
  simp [«build/1», h, notT]

theorem build_op_eq (m l r bl br : Term) (hm : m = A "eq" ∨ m = A "neq" ∨ m = A "in" ∨ m = A "gt")
    (hl : «build/1» l = .ok bl) (hr : «build/1» r = .ok br) :
    «build/1» (Term.cons (A "op") (Term.cons m (Term.cons l (Term.cons r Term.nil)))) =
      .ok (opT (opMod m) (opSym m) bl br) := by
  rcases hm with rfl | rfl | rfl | rfl <;> simp [«build/1», hl, hr, opT, opMod, opSym, EqM, NeqM, InM, GtM]

theorem build_call_eq (n args bs : Term) (h : «build_all/1» args = .ok bs) :
    «build/1» (Term.cons (A "call") (Term.cons n (Term.cons args Term.nil))) = .ok (callT n bs) := by
  simp [«build/1», h, callT]

theorem build_fun_eq (args bs : Term) (h : «build_args/1» args = .ok bs) :
    «build/1» (Term.cons (A "fun") (Term.cons args Term.nil)) = .ok (containsT bs) := by
  simp [«build/1», h, containsT]

theorem build_custom_eq (e s be bs : Term) (he : «build/1» e = .ok be) (hs : «build/1» s = .ok bs) :
    «build/1» (Term.cons (A "custom") (Term.cons e (Term.cons s Term.nil))) = .ok (customT be bs) := by
  simp [«build/1», he, hs, customT]

theorem build_list_eq (es bs : Term) (h : «build_all/1» es = .ok bs) :
    «build/1» (Term.cons (A "list") (Term.cons es Term.nil)) = .ok bs := by
  simp [«build/1», h]

theorem build_all_nil : «build_all/1» Term.nil = .ok Term.nil := by simp [«build_all/1»]
theorem build_all_cons (t rest b bs : Term) (hb : «build/1» t = .ok b) (hbs : «build_all/1» rest = .ok bs) :
    «build_all/1» (Term.cons t rest) = .ok (Term.cons b bs) := by simp [«build_all/1», hb, hbs]

theorem build_args_nil : «build_args/1» Term.nil = .ok Term.nil := by simp [«build_args/1»]
theorem build_args_kv (k t rest b bs : Term) (hb : «build/1» t = .ok b) (hbs : «build_args/1» rest = .ok bs) :
    «build_args/1» (Term.cons (kvT k t) rest) = .ok (Term.cons (Term.tuple #[k, b]) bs) := by
  simp [«build_args/1», kvT, hb, hbs]
theorem build_args_plain (t rest b bs : Term) (hn : ∀ k x, t ≠ kvT k x) (hb : «build/1» t = .ok b)
    (hbs : «build_args/1» rest = .ok bs) :
    «build_args/1» (Term.cons t rest) = .ok (Term.cons b bs) := by
  rw [«build_args/1».eq_3 _ _ (fun k t' h => hn k t' h)]
  simp [hb, hbs]

def NotKvT (t : Term) : Prop := ∀ k x, t ≠ kvT k x

def Good (spec : Except Lynx.Exception Term) (R : Term) : Prop :=
  ∃ r, spec = .ok r ∧
    ((∃ out bo, r = okT out ∧ NotKvT out ∧ «build/1» out = .ok bo ∧ R = okT bo) ∨
     (∃ w n bn, r = errT w n ∧ «build/1» n = .ok bn ∧ R = errT w bn))

def GoodL (spec : Except Lynx.Exception Term) (R : Term) : Prop :=
  ∃ r, spec = .ok r ∧
    ((∃ out bo, r = okT out ∧ «build_all/1» out = .ok bo ∧ R = okT bo) ∨
     (∃ w n bn, r = errT w n ∧ «build/1» n = .ok bn ∧ R = errT w bn))

def GoodA (spec : Except Lynx.Exception Term) (R : Term) : Prop :=
  ∃ r, spec = .ok r ∧
    ((∃ out bo, r = okT out ∧ «build_args/1» out = .ok bo ∧ R = okT bo) ∨
     (∃ w n bn, r = errT w n ∧ «build/1» n = .ok bn ∧ R = errT w bn))

theorem why_rel : lynx_literal_moeuduak = Translate.lynx_literal_moeuduak := rfl

theorem sub_rel (a : Term) : «sub/1» (Term.cons (A "rel") (Term.cons a Term.nil)) =
    .ok (errT lynx_literal_moeuduak (Term.cons (A "rel") (Term.cons a Term.nil))) := by
  simp [«sub/1»]

theorem sub_ref_a : «sub/1» (Term.cons (A "ref") (Term.cons (A "a") Term.nil)) =
    .ok (okT (HydrOf (Term.cons (A "ref") (Term.cons (A "col_a") Term.nil)))) := by
  simp [«sub/1», «lens_result/1»]


theorem ok_inj {α : Type} {x y : α} (h : (Except.ok x : Except Lynx.Exception α) = .ok y) : x = y := by
  cases h; rfl

theorem opMod_ok (m : Term) (hm : m = A "eq" ∨ m = A "neq" ∨ m = A "in" ∨ m = A "gt") : IsOpM (opMod m) := by
  rcases hm with rfl | rfl | rfl | rfl <;> simp [opMod, IsOpM, EqM, NeqM, InM, GtM]

theorem ref_good (m : Nat) (s : String) :
    ∃ R, Translate.«substitute/3» (DT (m + 3)) Lall (refT (A s) Term.nil) HF = .ok R ∧
      Good («sub/1» (Term.cons (A "ref") (Term.cons (A s) Term.nil))) R := by
  by_cases h1 : s = "a"
  · subst h1
    refine ⟨_, sb_ref_a m, _, sub_ref_a, Or.inl ⟨_, _, rfl, by simp [NotKvT, kvT], build_hyd_eq _ _ (build_ref_eq _), rfl⟩⟩
  by_cases h2 : s = "b"
  · subst h2
    refine ⟨_, sb_ref_b m, _, ?_, Or.inr ⟨_, _, _, rfl, build_ref_eq _, rfl⟩⟩
    simp [«sub/1», «lens_result/1»]
  by_cases h3 : s = "d"
  · subst h3
    refine ⟨_, sb_ref_d _ _, _, ?_, Or.inr ⟨_, _, _, rfl, build_lit_eq _, rfl⟩⟩
    simp [«sub/1», «lens_result/1»]
  by_cases h4 : s = "e"
  · subst h4
    refine ⟨_, sb_ref_e m, _, ?_, Or.inl ⟨_, _, rfl, by simp [NotKvT, kvT], build_hyd_eq _ _ (build_lit_eq NilT), rfl⟩⟩
    simp [«sub/1», «lens_result/1»]
  · refine ⟨_, sb_ref_x _ _ s h1 h2 h3 h4, _, ?_, Or.inr ⟨_, _, _, rfl, build_lit_eq _, rfl⟩⟩
    simp [«sub/1», «lens_result/1», h1, h2, h3, h4]


theorem build_all_shape {es : Term} (h : TrL es) {bs : Term} (hb : «build_all/1» es = .ok bs) :
    bs = Term.nil ∨ ∃ x y, bs = Term.cons x y := by
  cases h with
  | nil => simp [«build_all/1»] at hb; exact Or.inl hb.symm
  | cons t rest ht hr =>
    obtain ⟨b, hb1⟩ := build_ex ht
    obtain ⟨bs', hb2⟩ := build_all_ex hr
    simp [«build_all/1», hb1, hb2] at hb
    exact Or.inr ⟨_, _, hb.symm⟩

theorem build_not_tuple {t : Term} (h : Tr t) {b : Term} (hb : «build/1» t = .ok b) : NotKv b := by
  intro k0 x0 e
  subst e
  cases h with
  | lit v hv =>
    rw [build_lit_eq] at hb
    have := ok_inj hb
    rcases hv with ⟨s, rfl⟩ | ⟨i, rfl⟩ | ⟨bb, pf, rfl⟩ <;> simp at this
  | lst es hes =>
    obtain ⟨bs, hb1⟩ := build_all_ex hes
    rw [build_list_eq _ _ hb1] at hb
    have := ok_inj hb
    rcases build_all_shape hes hb1 with h1 | ⟨x, y, h1⟩ <;> simp_all
  | ref a ha => rw [build_ref_eq] at hb; have := ok_inj hb; simp [refT] at this
  | rel a ha => rw [build_rel_eq] at hb; have := ok_inj hb; simp [refT] at this
  | date => rw [build_date_eq] at hb; have := ok_inj hb; simp [dateT] at this
  | unk => rw [build_unk_eq] at hb; have := ok_inj hb; simp [uriT] at this
  | exi e he =>
    obtain ⟨be, hbe⟩ := build_ex he; rw [build_exists_eq _ _ hbe] at hb; have := ok_inj hb; simp [existsT] at this
  | par e he =>
    obtain ⟨be, hbe⟩ := build_ex he; rw [build_parent_eq _ _ hbe] at hb; have := ok_inj hb; simp [parentT] at this
  | bool o l r ho hl hr =>
    obtain ⟨bl, hbl⟩ := build_ex hl; obtain ⟨br, hbr⟩ := build_ex hr
    rw [build_bool_eq _ _ _ _ _ hbl hbr] at hb; have := ok_inj hb; simp [boolT] at this
  | neg e he =>
    obtain ⟨be, hbe⟩ := build_ex he; rw [build_not_eq _ _ hbe] at hb; have := ok_inj hb; simp [notT] at this
  | op mm l r hm hl hr =>
    obtain ⟨bl, hbl⟩ := build_ex hl; obtain ⟨br, hbr⟩ := build_ex hr
    rw [build_op_eq _ _ _ _ _ hm hbl hbr] at hb; have := ok_inj hb; simp [opT] at this
  | call n args hn hargs =>
    obtain ⟨bs, hbs⟩ := build_all_ex hargs; rw [build_call_eq _ _ _ hbs] at hb; have := ok_inj hb; simp [callT] at this
  | fn args hargs =>
    obtain ⟨bs, hbs⟩ := build_args_ex hargs; rw [build_fun_eq _ _ hbs] at hb; have := ok_inj hb; simp [containsT] at this
  | cus e s he hs =>
    obtain ⟨be, hbe⟩ := build_ex he; obtain ⟨bs, hbs⟩ := build_ex hs
    rw [build_custom_eq _ _ _ _ hbe hbs] at hb; have := ok_inj hb; simp [customT] at this

mutual
theorem sub_good (m : Nat) : ∀ {t : Term}, Tr t → ∀ bt, «build/1» t = .ok bt →
    ∃ R, Translate.«substitute/3» (DT (m + 3)) Lall bt HF = .ok R ∧ Good («sub/1» t) R
  | _, .ref a ha, bt, hb => by
    obtain ⟨s, rfl⟩ := ha
    rw [build_ref_eq] at hb; cases hb
    exact ref_good m s
  | _, .rel a ha, bt, hb => by
    rw [build_rel_eq] at hb; cases hb
    exact ⟨_, sb_rel _ _ _ _, _, sub_rel _, Or.inr ⟨_, _, _, rfl, build_rel_eq _, rfl⟩⟩
  | _, .lit v hv, bt, hb => by
    rw [build_lit_eq] at hb; cases hb
    exact ⟨_, sb_lit _ _ _ _ hv, _, by simp [«sub/1»], Or.inl ⟨_, _, rfl, by simp [NotKvT, kvT], build_lit_eq _, rfl⟩⟩
  | _, .date, bt, hb => by
    rw [build_date_eq] at hb; cases hb
    exact ⟨_, sb_date _ _ _, _, by simp [«sub/1»], Or.inl ⟨_, _, rfl, by simp [NotKvT, kvT], build_date_eq, rfl⟩⟩
  | _, .unk, bt, hb => by
    rw [build_unk_eq] at hb; cases hb
    exact ⟨_, sb_unk _ _ _, _, by simp [«sub/1»], Or.inr ⟨_, _, _, rfl, build_unk_eq, rfl⟩⟩
  | _, .exi e he, bt, hb => by
    obtain ⟨be, hbe⟩ := build_ex he
    rw [build_exists_eq _ _ hbe] at hb; cases hb
    exact ⟨_, sb_exists _ _ _ _, _, by simp [«sub/1»], Or.inr ⟨_, _, _, rfl, build_exists_eq _ _ hbe, rfl⟩⟩
  | _, .par e he, bt, hb => by
    obtain ⟨be, hbe⟩ := build_ex he
    rw [build_parent_eq _ _ hbe] at hb; cases hb
    exact ⟨_, sb_parent _ _ _ _, _, by simp [«sub/1»], Or.inr ⟨_, _, _, rfl, build_parent_eq _ _ hbe, rfl⟩⟩
  | _, .bool o l r ho hl hr, bt, hb => by
    obtain ⟨bl, hbl⟩ := build_ex hl
    obtain ⟨br, hbr⟩ := build_ex hr
    rw [build_bool_eq _ _ _ _ _ hbl hbr] at hb; cases hb
    obtain ⟨Rl, hRl, rl, hsl, gl⟩ := sub_good m hl bl hbl
    obtain ⟨Rr, hRr, rr, hsr, gr⟩ := sub_good m hr br hbr
    rcases gl with ⟨ol, bol, rfl, hnl, hbol, rfl⟩ | ⟨w, n, bn, rfl, hbn, rfl⟩
    · rcases gr with ⟨or_, bor, rfl, hnr, hbor, rfl⟩ | ⟨w, n, bn, rfl, hbn, rfl⟩
      · exact ⟨_, sb_bool_ok _ _ _ _ _ _ _ _ hRl hRr, _, by simp [«sub/1», hsl, hsr],
          Or.inl ⟨_, _, rfl, by simp [NotKvT, kvT], build_bool_eq _ _ _ _ _ hbol hbor, rfl⟩⟩
      · exact ⟨_, sb_bool_e2 _ _ _ _ _ _ _ _ _ hRl hRr, _, by simp [«sub/1», hsl, hsr],
          Or.inr ⟨_, _, _, rfl, hbn, rfl⟩⟩
    · exact ⟨_, sb_bool_e1 _ _ _ _ _ _ _ _ hRl, _, by simp [«sub/1», hsl], Or.inr ⟨_, _, _, rfl, hbn, rfl⟩⟩
  | _, .neg e he, bt, hb => by
    obtain ⟨be, hbe⟩ := build_ex he
    rw [build_not_eq _ _ hbe] at hb; cases hb
    obtain ⟨Re, hRe, re, hse, ge⟩ := sub_good m he be hbe
    rcases ge with ⟨oe, boe, rfl, hne, hboe, rfl⟩ | ⟨w, n, bn, rfl, hbn, rfl⟩
    · exact ⟨_, sb_not_ok _ _ _ _ _ hRe, _, by simp [«sub/1», hse],
        Or.inl ⟨_, _, rfl, by simp [NotKvT, kvT], build_not_eq _ _ hboe, rfl⟩⟩
    · exact ⟨_, sb_not_e _ _ _ _ _ _ hRe, _, by simp [«sub/1», hse], Or.inr ⟨_, _, _, rfl, hbn, rfl⟩⟩
  | _, .op mm l r hm hl hr, bt, hb => by
    obtain ⟨bl, hbl⟩ := build_ex hl
    obtain ⟨br, hbr⟩ := build_ex hr
    rw [build_op_eq _ _ _ _ _ hm hbl hbr] at hb; cases hb
    obtain ⟨Rl, hRl, rl, hsl, gl⟩ := sub_good m hl bl hbl
    obtain ⟨Rr, hRr, rr, hsr, gr⟩ := sub_good m hr br hbr
    have hmod := opMod_ok _ hm
    rcases gl with ⟨ol, bol, rfl, hnl, hbol, rfl⟩ | ⟨w, n, bn, rfl, hbn, rfl⟩
    · rcases gr with ⟨or_, bor, rfl, hnr, hbor, rfl⟩ | ⟨w, n, bn, rfl, hbn, rfl⟩
      · exact ⟨_, sb_op_ok _ _ _ _ _ _ _ _ _ hmod hRl hRr, _, by simp [«sub/1», hsl, hsr],
          Or.inl ⟨_, _, rfl, by simp [NotKvT, kvT], build_op_eq _ _ _ _ _ hm hbol hbor, rfl⟩⟩
      · exact ⟨_, sb_op_e2 _ _ _ _ _ _ _ _ _ _ hmod hRl hRr, _, by simp [«sub/1», hsl, hsr],
          Or.inr ⟨_, _, _, rfl, hbn, rfl⟩⟩
    · exact ⟨_, sb_op_e1 _ _ _ _ _ _ _ _ _ hmod hRl, _, by simp [«sub/1», hsl], Or.inr ⟨_, _, _, rfl, hbn, rfl⟩⟩
  | _, .cus e s he hs, bt, hb => by
    obtain ⟨be, hbe⟩ := build_ex he
    obtain ⟨bs, hbs⟩ := build_ex hs
    rw [build_custom_eq _ _ _ _ hbe hbs] at hb; cases hb
    obtain ⟨Re, hRe, re, hse, ge⟩ := sub_good m he be hbe
    obtain ⟨Rs, hRs, rs, hss, gs⟩ := sub_good m hs bs hbs
    rcases ge with ⟨oe, boe, rfl, hne, hboe, rfl⟩ | ⟨w, n, bn, rfl, hbn, rfl⟩
    · rcases gs with ⟨os, bos, rfl, hns, hbos, rfl⟩ | ⟨w, n, bn, rfl, hbn, rfl⟩
      · exact ⟨_, sb_custom_ok _ _ _ _ _ _ _ hRe hRs, _, by simp [«sub/1», hse, hss],
          Or.inl ⟨_, _, rfl, by simp [NotKvT, kvT], build_custom_eq _ _ _ _ hboe hbos, rfl⟩⟩
      · exact ⟨_, sb_custom_e2 _ _ _ _ _ _ _ _ hRe hRs, _, by simp [«sub/1», hse, hss],
          Or.inr ⟨_, _, _, rfl, hbn, rfl⟩⟩
    · exact ⟨_, sb_custom_e1 _ _ _ _ _ _ _ hRe, _, by simp [«sub/1», hse], Or.inr ⟨_, _, _, rfl, hbn, rfl⟩⟩
  | _, .call n args hn hargs, bt, hb => by
    obtain ⟨bs, hbs⟩ := build_all_ex hargs
    rw [build_call_eq _ _ _ hbs] at hb; cases hb
    obtain ⟨R, hR, r, hs, g⟩ := suball_good m hargs bs hbs
    rcases g with ⟨o, bo, rfl, hbo, rfl⟩ | ⟨w, nd, bn, rfl, hbn, rfl⟩
    · exact ⟨_, sb_call_ok _ _ _ _ _ _ hR, _, by simp [«sub/1», hs],
        Or.inl ⟨_, _, rfl, by simp [NotKvT, kvT], build_call_eq _ _ _ hbo, rfl⟩⟩
    · exact ⟨_, sb_call_e _ _ _ _ _ _ _ hR, _, by simp [«sub/1», hs], Or.inr ⟨_, _, _, rfl, hbn, rfl⟩⟩
  | _, .fn args hargs, bt, hb => by
    obtain ⟨bs, hbs⟩ := build_args_ex hargs
    rw [build_fun_eq _ _ hbs] at hb; cases hb
    obtain ⟨R, hR, r, hs, g⟩ := subargs_good m hargs bs hbs
    rcases g with ⟨o, bo, rfl, hbo, rfl⟩ | ⟨w, nd, bn, rfl, hbn, rfl⟩
    · exact ⟨_, sb_fun_ok _ _ _ _ _ hR, _, by simp [«sub/1», hs],
        Or.inl ⟨_, _, rfl, by simp [NotKvT, kvT], build_fun_eq _ _ hbo, rfl⟩⟩
    · exact ⟨_, sb_fun_e _ _ _ _ _ _ hR, _, by simp [«sub/1», hs], Or.inr ⟨_, _, _, rfl, hbn, rfl⟩⟩
  | _, .lst es hes, bt, hb => by
    obtain ⟨bs, hbs⟩ := build_all_ex hes
    have e : bt = bs := by rw [build_list_eq _ _ hbs] at hb; exact (ok_inj hb).symm
    rw [e]
    obtain ⟨R, hR, r, hs, g⟩ := suball_good m hes bs hbs
    have hsh : Translate.«substitute/3» (DT (m + 3)) Lall bs HF = Translate.«substitute_all/3» (DT (m + 3)) Lall bs HF := by
      rcases build_all_shape hes hbs with h1 | ⟨x, y, h1⟩
      · rw [h1]; exact sb_nil _ _ _
      · rw [h1]; exact sb_cons _ _ _ _ _
    rcases g with ⟨o, bo, rfl, hbo, rfl⟩ | ⟨w, nd, bn, rfl, hbn, rfl⟩
    · exact ⟨_, by rw [hsh]; exact hR, _, by simp [«sub/1», hs],
        Or.inl ⟨_, _, rfl, by simp [NotKvT, kvT], build_list_eq _ _ hbo, rfl⟩⟩
    · exact ⟨_, by rw [hsh]; exact hR, _, by simp [«sub/1», hs], Or.inr ⟨_, _, _, rfl, hbn, rfl⟩⟩
theorem suball_good (m : Nat) : ∀ {l : Term}, TrL l → ∀ bl, «build_all/1» l = .ok bl →
    ∃ R, Translate.«substitute_all/3» (DT (m + 3)) Lall bl HF = .ok R ∧ GoodL («sub_all/1» l) R
  | _, .nil, bl, hb => by
    rw [build_all_nil] at hb; cases hb
    exact ⟨_, sa_nil _ _ _, _, by simp [«sub_all/1»], Or.inl ⟨_, _, rfl, build_all_nil, rfl⟩⟩
  | _, .cons t rest ht hrest, bl, hb => by
    obtain ⟨bt, hbt⟩ := build_ex ht
    obtain ⟨br, hbr⟩ := build_all_ex hrest
    rw [build_all_cons _ _ _ _ hbt hbr] at hb; cases hb
    obtain ⟨Rt, hRt, rt, hst, gt⟩ := sub_good m ht bt hbt
    obtain ⟨Rr, hRr, rr, hsr, gr⟩ := suball_good m hrest br hbr
    rcases gt with ⟨ot, bot, rfl, hnt, hbot, rfl⟩ | ⟨w, n, bn, rfl, hbn, rfl⟩
    · rcases gr with ⟨or_, bor, rfl, hbor, rfl⟩ | ⟨w, n, bn, rfl, hbn, rfl⟩
      · exact ⟨_, sa_ok _ _ _ _ _ _ _ hRt hRr, _, by simp [«sub_all/1», hst, hsr],
          Or.inl ⟨_, _, rfl, build_all_cons _ _ _ _ hbot hbor, rfl⟩⟩
      · exact ⟨_, sa_e2 _ _ _ _ _ _ _ _ hRt hRr, _, by simp [«sub_all/1», hst, hsr],
          Or.inr ⟨_, _, _, rfl, hbn, rfl⟩⟩
    · exact ⟨_, sa_e1 _ _ _ _ _ _ _ hRt, _, by simp [«sub_all/1», hst], Or.inr ⟨_, _, _, rfl, hbn, rfl⟩⟩
theorem subargs_good (m : Nat) : ∀ {l : Term}, TrA l → ∀ bl, «build_args/1» l = .ok bl →
    ∃ R, Translate.«substitute_arguments/3» (DT (m + 3)) Lall bl HF = .ok R ∧ GoodA («sub_args/1» l) R
  | _, .nil, bl, hb => by
    rw [build_args_nil] at hb; cases hb
    exact ⟨_, sg_nil _ _ _, _, by simp [«sub_args/1»], Or.inl ⟨_, _, rfl, build_args_nil, rfl⟩⟩
  | _, .kv k t rest hk ht hrest, bl, hb => by
    obtain ⟨bt, hbt⟩ := build_ex ht
    obtain ⟨br, hbr⟩ := build_args_ex hrest
    rw [build_args_kv _ _ _ _ _ hbt hbr] at hb; cases hb
    obtain ⟨Rt, hRt, rt, hst, gt⟩ := sub_good m ht bt hbt
    obtain ⟨Rr, hRr, rr, hsr, gr⟩ := subargs_good m hrest br hbr
    rcases gt with ⟨ot, bot, rfl, hnt, hbot, rfl⟩ | ⟨w, n, bn, rfl, hbn, rfl⟩
    · rcases gr with ⟨or_, bor, rfl, hbor, rfl⟩ | ⟨w, n, bn, rfl, hbn, rfl⟩
      · exact ⟨_, sg_kv_ok _ _ _ _ _ _ _ _ hk hRt hRr, _, by simp [«sub_args/1», hst, hsr],
          Or.inl ⟨_, _, rfl, build_args_kv _ _ _ _ _ hbot hbor, rfl⟩⟩
      · exact ⟨_, sg_kv_e2 _ _ _ _ _ _ _ _ _ hk hRt hRr, _, by simp [«sub_args/1», hst, hsr],
          Or.inr ⟨_, _, _, rfl, hbn, rfl⟩⟩
    · exact ⟨_, sg_kv_e1 _ _ _ _ _ _ _ _ hk hRt, _, by simp [«sub_args/1», hst], Or.inr ⟨_, _, _, rfl, hbn, rfl⟩⟩
  | _, .plain t rest ht hrest, bl, hb => by
    obtain ⟨bt, hbt⟩ := build_ex ht
    obtain ⟨br, hbr⟩ := build_args_ex hrest
    rw [build_args_plain _ _ _ _ (tr_not_kv ht) hbt hbr] at hb; cases hb
    have hn := build_not_tuple ht hbt
    obtain ⟨Rt, hRt, rt, hst, gt⟩ := sub_good m ht bt hbt
    obtain ⟨Rr, hRr, rr, hsr, gr⟩ := subargs_good m hrest br hbr
    rcases gt with ⟨ot, bot, rfl, hnt, hbot, rfl⟩ | ⟨w, n, bn, rfl, hbn, rfl⟩
    · rcases gr with ⟨or_, bor, rfl, hbor, rfl⟩ | ⟨w, n, bn, rfl, hbn, rfl⟩
      · exact ⟨_, sg_plain_ok _ _ _ _ _ _ _ hn hRt hRr, _, by simp [«sub_args/1», tr_not_kv ht, hst, hsr],
          Or.inl ⟨_, _, rfl, build_args_plain _ _ _ _ hnt hbot hbor, rfl⟩⟩
      · exact ⟨_, sg_plain_e2 _ _ _ _ _ _ _ _ hn hRt hRr, _, by simp [«sub_args/1», tr_not_kv ht, hst, hsr],
          Or.inr ⟨_, _, _, rfl, hbn, rfl⟩⟩
    · exact ⟨_, sg_plain_e1 _ _ _ _ _ _ _ hn hRt, _, by simp [«sub_args/1», tr_not_kv ht, hst], Or.inr ⟨_, _, _, rfl, hbn, rfl⟩⟩
end


-- --- the backward-rewrite walk --------------------------------------------------------------

abbrev DC : Term := Term.function Bool.false "Elixir.AshStrangler.Laws.TranslateFilterWalkTest" "decline" 3 #[]
abbrev AC : Term := Term.function Bool.false "Elixir.AshStrangler.Laws.TranslateFilterWalkTest" "accept" 3 #[]

theorem pure_dc (m : Nat) (x y z : Term) : Lynx.Dispatcher.pure (DT (m + 1)) DC #[x, y, z] = «decline/3» x y z := by
  simp [DT]
theorem pure_ac (m : Nat) (x y z : Term) : Lynx.Dispatcher.pure (DT (m + 1)) AC #[x, y, z] = «accept/3» x y z := by
  simp [DT]

mutual
theorem lit_good : ∀ {t : Term}, Tr t → ∀ bt, «build/1» t = .ok bt →
    Translate.«literal?/1» bt = «literal?/1» t
  | _, .ref a _, bt, hb => by
    rw [build_ref_eq] at hb; cases hb
    rw [Translate.«literal?/1».eq_def]
    simp [«literal?/1», refT, Lynx.Term.getMapKeys, Lynx.Term.equalExact_eq_decide, Lynx.Term.isMember, Lynx.Except.guard]
  | _, .rel a _, bt, hb => by
    rw [build_rel_eq] at hb; cases hb
    rw [Translate.«literal?/1».eq_def]
    simp [«literal?/1», refT, Lynx.Term.getMapKeys, Lynx.Term.equalExact_eq_decide, Lynx.Term.isMember, Lynx.Except.guard]
  | _, .lit v hv, bt, hb => by
    rw [build_lit_eq] at hb; cases hb
    rw [Translate.«literal?/1».eq_def]
    rcases hv with ⟨s, rfl⟩ | ⟨i, rfl⟩ | ⟨b, pf, rfl⟩ <;>
    simp [«literal?/1», Lynx.Term.getMapKeys, Lynx.Term.equalExact_eq_decide, Lynx.Term.isMember, Lynx.Except.guard,
      Erlang.erlang.«is_map/1», Erlang.erlang.«is_tuple/1», Erlang.erlang.«not/1»]
  | _, .date, bt, hb => by
    rw [build_date_eq] at hb; cases hb
    rw [Translate.«literal?/1».eq_def]
    simp [«literal?/1», dateT, Lynx.Term.getMapKeys, Lynx.Term.equalExact_eq_decide, Lynx.Term.isMember, Lynx.Except.guard]
  | _, .unk, bt, hb => by
    rw [build_unk_eq] at hb; cases hb
    rw [Translate.«literal?/1».eq_def]
    simp [«literal?/1», uriT, Lynx.Term.getMapKeys, Lynx.Term.equalExact_eq_decide, Lynx.Term.isMember, Lynx.Except.guard]
  | _, .exi e he, bt, hb => by
    obtain ⟨be, hbe⟩ := build_ex he
    rw [build_exists_eq _ _ hbe] at hb; cases hb
    rw [Translate.«literal?/1».eq_def]
    simp [«literal?/1», existsT, Lynx.Term.getMapKeys, Lynx.Term.equalExact_eq_decide, Lynx.Term.isMember, Lynx.Except.guard]
  | _, .par e he, bt, hb => by
    obtain ⟨be, hbe⟩ := build_ex he
    rw [build_parent_eq _ _ hbe] at hb; cases hb
    rw [Translate.«literal?/1».eq_def]
    simp [«literal?/1», parentT, Lynx.Term.getMapKeys, Lynx.Term.equalExact_eq_decide, Lynx.Term.isMember, Lynx.Except.guard]
  | _, .bool o l r ho hl hr, bt, hb => by
    obtain ⟨bl, hbl⟩ := build_ex hl
    obtain ⟨br, hbr⟩ := build_ex hr
    rw [build_bool_eq _ _ _ _ _ hbl hbr] at hb; cases hb
    rw [Translate.«literal?/1».eq_def]
    simp [«literal?/1», boolT, Lynx.Term.getMapKeys, Lynx.Term.equalExact_eq_decide, Lynx.Term.isMember, Lynx.Except.guard]
  | _, .neg e he, bt, hb => by
    obtain ⟨be, hbe⟩ := build_ex he
    rw [build_not_eq _ _ hbe] at hb; cases hb
    rw [Translate.«literal?/1».eq_def]
    simp [«literal?/1», notT, Lynx.Term.getMapKeys, Lynx.Term.equalExact_eq_decide, Lynx.Term.isMember, Lynx.Except.guard]
  | _, .op mm l r hm hl hr, bt, hb => by
    obtain ⟨bl, hbl⟩ := build_ex hl
    obtain ⟨br, hbr⟩ := build_ex hr
    rw [build_op_eq _ _ _ _ _ hm hbl hbr] at hb; cases hb
    rw [Translate.«literal?/1».eq_def]
    rcases hm with rfl | rfl | rfl | rfl <;>
    simp [«literal?/1», opT, opMod, EqM, NeqM, InM, GtM, Lynx.Term.getMapKeys, Lynx.Term.equalExact_eq_decide, Lynx.Term.isMember, Lynx.Except.guard]
  | _, .call n args hn hargs, bt, hb => by
    obtain ⟨bs, hbs⟩ := build_all_ex hargs
    rw [build_call_eq _ _ _ hbs] at hb; cases hb
    rw [Translate.«literal?/1».eq_def]
    simp [«literal?/1», callT, Lynx.Term.getMapKeys, Lynx.Term.equalExact_eq_decide, Lynx.Term.isMember, Lynx.Except.guard]
  | _, .fn args hargs, bt, hb => by
    obtain ⟨bs, hbs⟩ := build_args_ex hargs
    rw [build_fun_eq _ _ hbs] at hb; cases hb
    rw [Translate.«literal?/1».eq_def]
    simp [«literal?/1», containsT, Lynx.Term.getMapKeys, Lynx.Term.equalExact_eq_decide, Lynx.Term.isMember, Lynx.Except.guard]
  | _, .cus e s he hs, bt, hb => by
    obtain ⟨be, hbe⟩ := build_ex he
    obtain ⟨bs, hbs⟩ := build_ex hs
    rw [build_custom_eq _ _ _ _ hbe hbs] at hb; cases hb
    rw [Translate.«literal?/1».eq_def]
    simp [«literal?/1», customT, Lynx.Term.getMapKeys, Lynx.Term.equalExact_eq_decide, Lynx.Term.isMember, Lynx.Except.guard]
  | _, .lst es hes, bt, hb => by
    obtain ⟨bs, hbs⟩ := build_all_ex hes
    have e : bt = bs := by rw [build_list_eq _ _ hbs] at hb; exact (ok_inj hb).symm
    rw [e]
    have := lits_good hes bs hbs
    simp [«literal?/1», this]
theorem lits_good : ∀ {l : Term}, TrL l → ∀ bl, «build_all/1» l = .ok bl →
    Translate.«literal?/1» bl = «literals?/1» l
  | _, .nil, bl, hb => by
    rw [build_all_nil] at hb; cases hb
    rw [Translate.«literal?/1».eq_def]
    simp [«literals?/1», Lynx.Term.getMapKeys]
  | _, .cons t rest ht hrest, bl, hb => by
    obtain ⟨bt, hbt⟩ := build_ex ht
    obtain ⟨br, hbr⟩ := build_all_ex hrest
    rw [build_all_cons _ _ _ _ hbt hbr] at hb; cases hb
    have h1 := lit_good ht bt hbt
    have h2 := lits_good hrest br hbr
    rw [Translate.«literal?/1».eq_def]
    simp [«literals?/1», Lynx.Term.getMapKeys, h1, h2]
end


def IsCmpM (md : String) : Prop := md = EqM ∨ md = NeqM ∨ md = InM

theorem tr_cmp_nolit (m : Nat) (L a r H RW : Term) (md sy : String) (hm : IsCmpM md)
    (hl : Translate.«literal?/1» r = .ok (A "false")) :
    Translate.«translate/4» (DT (m + 3)) L (opT md sy (refT a Term.nil) r) H RW =
      Translate.«substitute/3» (DT (m + 3)) L (opT md sy (refT a Term.nil) r) H := by
  rw [Translate.«translate/4».eq_def]
  rcases hm with rfl | rfl | rfl <;>
  simp [opT, refT, EqM, NeqM, InM, Lynx.Term.getMapKeys, Lynx.Term.equalExact_eq_decide, Lynx.Except.guard,
    Lynx.Term.isMember, hl]

theorem tr_cmp_ac (m : Nat) (L a r H : Term) (md sy : String) (hm : IsCmpM md)
    (hl : Translate.«literal?/1» r = .ok (A "true")) :
    Translate.«translate/4» (DT (m + 3)) L (opT md sy (refT a Term.nil) r) H AC = .ok (okT (A "asked")) := by
  rw [Translate.«translate/4».eq_def]
  rcases hm with rfl | rfl | rfl <;>
  simp [opT, refT, EqM, NeqM, InM, Lynx.Term.getMapKeys, Lynx.Term.equalExact_eq_decide, Lynx.Except.guard,
    Lynx.Term.isMember, hl, «accept/3», okT]

theorem tr_cmp_dc (m : Nat) (L a r H : Term) (md sy : String) (hm : IsCmpM md)
    (hl : Translate.«literal?/1» r = .ok (A "true")) :
    Translate.«translate/4» (DT (m + 3)) L (opT md sy (refT a Term.nil) r) H DC =
      Translate.«substitute/3» (DT (m + 3)) L (opT md sy (refT a Term.nil) r) H := by
  rw [Translate.«translate/4».eq_def]
  rcases hm with rfl | rfl | rfl <;>
  simp [opT, refT, EqM, NeqM, InM, Lynx.Term.getMapKeys, Lynx.Term.equalExact_eq_decide, Lynx.Except.guard,
    Lynx.Term.isMember, hl, «decline/3»]


theorem trb_ok (D : Lynx.Dispatcher) (L o l r x y H RW : Term) (ho : o = A "and" ∨ o = A "or")
    (hl : Translate.«translate/4» D L l H RW = .ok (okT x)) (hr : Translate.«translate/4» D L r H RW = .ok (okT y)) :
    Translate.«translate/4» D L (boolT o l r) H RW = .ok (okT (boolT o x y)) := by
  rw [Translate.«translate/4».eq_def]
  rcases ho with rfl | rfl <;>
  simp [boolT, Lynx.Term.getMapKeys, Lynx.Term.equalExact_eq_decide, Lynx.Except.guard, Lynx.Term.isMember, hl, hr,
    Erlang.erlang.«is_map/1», Erlang.maps.«update/3», Lynx.Term.mapPut]

theorem trb_e1 (D : Lynx.Dispatcher) (L o l r w n H RW : Term) (ho : o = A "and" ∨ o = A "or")
    (hl : Translate.«translate/4» D L l H RW = .ok (errT w n)) :
    Translate.«translate/4» D L (boolT o l r) H RW = .ok (errT w n) := by
  rw [Translate.«translate/4».eq_def]
  rcases ho with rfl | rfl <;>
  simp [boolT, Lynx.Term.getMapKeys, Lynx.Term.equalExact_eq_decide, Lynx.Except.guard, Lynx.Term.isMember, hl]

theorem trb_e2 (D : Lynx.Dispatcher) (L o l r x w n H RW : Term) (ho : o = A "and" ∨ o = A "or")
    (hl : Translate.«translate/4» D L l H RW = .ok (okT x)) (hr : Translate.«translate/4» D L r H RW = .ok (errT w n)) :
    Translate.«translate/4» D L (boolT o l r) H RW = .ok (errT w n) := by
  rw [Translate.«translate/4».eq_def]
  rcases ho with rfl | rfl <;>
  simp [boolT, Lynx.Term.getMapKeys, Lynx.Term.equalExact_eq_decide, Lynx.Except.guard, Lynx.Term.isMember, hl, hr]

-- Nodes the rewrite is never asked about: the walk is `substitute`.
theorem tr_ref (D : Lynx.Dispatcher) (L a p H RW : Term) :
    Translate.«translate/4» D L (refT a p) H RW = Translate.«substitute/3» D L (refT a p) H := by
  rw [Translate.«translate/4».eq_def]
  simp [refT, Lynx.Term.getMapKeys, Lynx.Term.equalExact_eq_decide, Lynx.Except.guard, Lynx.Term.isMember]

theorem tr_lit (D : Lynx.Dispatcher) (L v H RW : Term) (hv : IsLitT v) :
    Translate.«translate/4» D L v H RW = Translate.«substitute/3» D L v H := by
  rw [Translate.«translate/4».eq_def]
  rcases hv with ⟨s, rfl⟩ | ⟨i, rfl⟩ | ⟨b, pf, rfl⟩ <;>
  simp [Lynx.Term.getMapKeys, Lynx.Term.equalExact_eq_decide, Lynx.Except.guard, Lynx.Term.isMember]

theorem tr_date (D : Lynx.Dispatcher) (L H RW : Term) :
    Translate.«translate/4» D L dateT H RW = Translate.«substitute/3» D L dateT H := by
  rw [Translate.«translate/4».eq_def]
  simp [dateT, Lynx.Term.getMapKeys, Lynx.Term.equalExact_eq_decide, Lynx.Except.guard, Lynx.Term.isMember]

theorem tr_unk (D : Lynx.Dispatcher) (L H RW : Term) :
    Translate.«translate/4» D L uriT H RW = Translate.«substitute/3» D L uriT H := by
  rw [Translate.«translate/4».eq_def]
  simp [uriT, Lynx.Term.getMapKeys, Lynx.Term.equalExact_eq_decide, Lynx.Except.guard, Lynx.Term.isMember]

theorem tr_exists (D : Lynx.Dispatcher) (L e H RW : Term) :
    Translate.«translate/4» D L (existsT e) H RW = Translate.«substitute/3» D L (existsT e) H := by
  rw [Translate.«translate/4».eq_def]
  simp [existsT, Lynx.Term.getMapKeys, Lynx.Term.equalExact_eq_decide, Lynx.Except.guard, Lynx.Term.isMember]

theorem tr_parent (D : Lynx.Dispatcher) (L e H RW : Term) :
    Translate.«translate/4» D L (parentT e) H RW = Translate.«substitute/3» D L (parentT e) H := by
  rw [Translate.«translate/4».eq_def]
  simp [parentT, Lynx.Term.getMapKeys, Lynx.Term.equalExact_eq_decide, Lynx.Except.guard, Lynx.Term.isMember]

theorem tr_not (D : Lynx.Dispatcher) (L e H RW : Term) :
    Translate.«translate/4» D L (notT e) H RW = Translate.«substitute/3» D L (notT e) H := by
  rw [Translate.«translate/4».eq_def]
  simp [notT, Lynx.Term.getMapKeys, Lynx.Term.equalExact_eq_decide, Lynx.Except.guard, Lynx.Term.isMember]

theorem tr_call (D : Lynx.Dispatcher) (L n args H RW : Term) :
    Translate.«translate/4» D L (callT n args) H RW = Translate.«substitute/3» D L (callT n args) H := by
  rw [Translate.«translate/4».eq_def]
  simp [callT, Lynx.Term.getMapKeys, Lynx.Term.equalExact_eq_decide, Lynx.Except.guard, Lynx.Term.isMember]

theorem tr_fun (D : Lynx.Dispatcher) (L args H RW : Term) :
    Translate.«translate/4» D L (containsT args) H RW = Translate.«substitute/3» D L (containsT args) H := by
  rw [Translate.«translate/4».eq_def]
  simp [containsT, Lynx.Term.getMapKeys, Lynx.Term.equalExact_eq_decide, Lynx.Except.guard, Lynx.Term.isMember]

theorem tr_custom (D : Lynx.Dispatcher) (L e s H RW : Term) :
    Translate.«translate/4» D L (customT e s) H RW = Translate.«substitute/3» D L (customT e s) H := by
  rw [Translate.«translate/4».eq_def]
  simp [customT, Lynx.Term.getMapKeys, Lynx.Term.equalExact_eq_decide, Lynx.Except.guard, Lynx.Term.isMember]

theorem tr_nil (D : Lynx.Dispatcher) (L H RW : Term) :
    Translate.«translate/4» D L Term.nil H RW = Translate.«substitute/3» D L Term.nil H := by
  rw [Translate.«translate/4».eq_def]
  simp [Lynx.Term.getMapKeys, Lynx.Term.equalExact_eq_decide, Lynx.Except.guard, Lynx.Term.isMember]

theorem tr_cons (D : Lynx.Dispatcher) (L x y H RW : Term) :
    Translate.«translate/4» D L (Term.cons x y) H RW = Translate.«substitute/3» D L (Term.cons x y) H := by
  rw [Translate.«translate/4».eq_def]
  simp [Lynx.Term.getMapKeys, Lynx.Term.equalExact_eq_decide, Lynx.Except.guard, Lynx.Term.isMember]


def RefNil (l : Term) : Prop :=
  Lynx.Term.getMapKeys [A "__struct__", A "relationship_path"] l = [A "Elixir.Ash.Query.Ref", Term.nil]

theorem built_notRefNil {l : Term} (hl : Tr l) (hne : ∀ a, l ≠ Term.cons (A "ref") (Term.cons a Term.nil))
    {bl : Term} (hb : «build/1» l = .ok bl) : ¬ RefNil bl := by
  intro h
  cases hl with
  | ref a ha => exact hne a rfl
  | rel a ha => rw [build_rel_eq] at hb; cases hb; simp [RefNil, refT, relPath, Lynx.Term.getMapKeys, Lynx.Term.equalExact_eq_decide] at h
  | lit v hv =>
    rw [build_lit_eq] at hb; cases hb
    rcases hv with ⟨s, rfl⟩ | ⟨i, rfl⟩ | ⟨b, pf, rfl⟩ <;> simp [RefNil, Lynx.Term.getMapKeys] at h
  | date => rw [build_date_eq] at hb; cases hb; simp [RefNil, dateT, Lynx.Term.getMapKeys, Lynx.Term.equalExact_eq_decide] at h
  | unk => rw [build_unk_eq] at hb; cases hb; simp [RefNil, uriT, Lynx.Term.getMapKeys, Lynx.Term.equalExact_eq_decide] at h
  | exi e he =>
    obtain ⟨be, hbe⟩ := build_ex he; rw [build_exists_eq _ _ hbe] at hb; cases hb
    simp [RefNil, existsT, Lynx.Term.getMapKeys, Lynx.Term.equalExact_eq_decide] at h
  | par e he =>
    obtain ⟨be, hbe⟩ := build_ex he; rw [build_parent_eq _ _ hbe] at hb; cases hb
    simp [RefNil, parentT, Lynx.Term.getMapKeys, Lynx.Term.equalExact_eq_decide] at h
  | bool o l r ho hl hr =>
    obtain ⟨bl, hbl⟩ := build_ex hl; obtain ⟨br, hbr⟩ := build_ex hr
    rw [build_bool_eq _ _ _ _ _ hbl hbr] at hb; cases hb
    simp [RefNil, boolT, Lynx.Term.getMapKeys, Lynx.Term.equalExact_eq_decide] at h
  | neg e he =>
    obtain ⟨be, hbe⟩ := build_ex he; rw [build_not_eq _ _ hbe] at hb; cases hb
    simp [RefNil, notT, Lynx.Term.getMapKeys, Lynx.Term.equalExact_eq_decide] at h
  | op mm l r hm hl hr =>
    obtain ⟨bl, hbl⟩ := build_ex hl; obtain ⟨br, hbr⟩ := build_ex hr
    rw [build_op_eq _ _ _ _ _ hm hbl hbr] at hb; cases hb
    simp [RefNil, opT, Lynx.Term.getMapKeys, Lynx.Term.equalExact_eq_decide] at h
  | call n args hn hargs =>
    obtain ⟨bs, hbs⟩ := build_all_ex hargs; rw [build_call_eq _ _ _ hbs] at hb; cases hb
    simp [RefNil, callT, Lynx.Term.getMapKeys, Lynx.Term.equalExact_eq_decide] at h
  | fn args hargs =>
    obtain ⟨bs, hbs⟩ := build_args_ex hargs; rw [build_fun_eq _ _ hbs] at hb; cases hb
    simp [RefNil, containsT, Lynx.Term.getMapKeys, Lynx.Term.equalExact_eq_decide] at h
  | cus e s he hs =>
    obtain ⟨be, hbe⟩ := build_ex he; obtain ⟨bs, hbs⟩ := build_ex hs
    rw [build_custom_eq _ _ _ _ hbe hbs] at hb; cases hb
    simp [RefNil, customT, Lynx.Term.getMapKeys, Lynx.Term.equalExact_eq_decide] at h
  | lst es hes =>
    obtain ⟨bs, hbs⟩ := build_all_ex hes
    have e : bl = bs := by rw [build_list_eq _ _ hbs] at hb; exact (ok_inj hb).symm
    rw [e] at h
    rcases build_all_shape hes hbs with h1 | ⟨x, y, h1⟩ <;> rw [h1] at h <;> simp [RefNil, Lynx.Term.getMapKeys] at h

theorem tr_op_noref (D : Lynx.Dispatcher) (L l r H RW : Term) (md sy : String) (hm : IsOpM md)
    (hn : ¬ RefNil l) :
    Translate.«translate/4» D L (opT md sy l r) H RW = Translate.«substitute/3» D L (opT md sy l r) H := by
  rw [Translate.«translate/4».eq_def]
  rcases hm with rfl | rfl | rfl | rfl <;>
  simp [opT, EqM, NeqM, InM, GtM, Lynx.Term.getMapKeys, Lynx.Term.equalExact_eq_decide, Lynx.Except.guard,
    Lynx.Term.isMember] <;>
  (try split) <;>
  first
    | (exfalso; apply hn; unfold RefNil; simpa [Lynx.Term.getMapKeys] using ‹_ = _›)
    | simp_all [RefNil]


theorem tr_op_gt (D : Lynx.Dispatcher) (L l r H RW : Term) (sy : String) :
    Translate.«translate/4» D L (opT GtM sy l r) H RW = Translate.«substitute/3» D L (opT GtM sy l r) H := by
  rw [Translate.«translate/4».eq_def]
  simp [opT, EqM, NeqM, InM, GtM, Lynx.Term.getMapKeys, Lynx.Term.equalExact_eq_decide, Lynx.Except.guard,
    Lynx.Term.isMember]
  split <;> rfl

mutual
theorem spec_lit_total : ∀ {t : Term}, Tr t → «literal?/1» t = .ok (A "true") ∨ «literal?/1» t = .ok (A "false")
  | _, .ref _ _ => by simp [«literal?/1»]
  | _, .rel _ _ => by simp [«literal?/1»]
  | _, .lit _ _ => by simp [«literal?/1»]
  | _, .date => by simp [«literal?/1»]
  | _, .unk => by simp [«literal?/1»]
  | _, .exi _ _ => by simp [«literal?/1»]
  | _, .par _ _ => by simp [«literal?/1»]
  | _, .bool .. => by simp [«literal?/1»]
  | _, .neg _ _ => by simp [«literal?/1»]
  | _, .op .. => by simp [«literal?/1»]
  | _, .call .. => by simp [«literal?/1»]
  | _, .fn _ _ => by simp [«literal?/1»]
  | _, .cus .. => by simp [«literal?/1»]
  | _, .lst es hes => by simp [«literal?/1»]; exact specs_lit_total hes
theorem specs_lit_total : ∀ {l : Term}, TrL l → «literals?/1» l = .ok (A "true") ∨ «literals?/1» l = .ok (A "false")
  | _, .nil => by simp [«literals?/1»]
  | _, .cons t rest ht hr => by
    rcases spec_lit_total ht with h1 | h1 <;> rcases specs_lit_total hr with h2 | h2 <;>
    simp [«literals?/1», h1, h2, Lynx.Except.andAlso, bind, Except.bind]
end

theorem good_congr {s1 s2 : Except Lynx.Exception Term} {R : Term} (h : s1 = s2) (g : Good s1 R) : Good s2 R := by
  rw [← h]; exact g


abbrev AskedOf : Term := Term.cons (A "asked") Term.nil

theorem build_asked_eq : «build/1» AskedOf = .ok (A "asked") := by simp [«build/1»]

abbrev RefTree (a : Term) : Term := Term.cons (A "ref") (Term.cons a Term.nil)

theorem top_nonref (mm l r : Term) (hne : ∀ a, l ≠ RefTree a) :
    «top/1» (Term.cons (A "op") (Term.cons mm (Term.cons l (Term.cons r Term.nil)))) =
      «sub/1» (Term.cons (A "op") (Term.cons mm (Term.cons l (Term.cons r Term.nil)))) := by
  rw [«top/1».eq_def]
  split
  all_goals simp_all

theorem tr_ref_inv {a : Term} (h : Tr (RefTree a)) : IsAtom a := by
  generalize e : RefTree a = t at h
  cases h
  all_goals (simp [RefTree] at e; try (subst e; assumption))

theorem other_case (m : Nat) (t bt : Term)
    (hsub : ∃ R, Translate.«substitute/3» (DT (m + 3)) Lall bt HF = .ok R ∧ Good («sub/1» t) R)
    (htr : Translate.«translate/4» (DT (m + 3)) Lall bt HF AC = Translate.«substitute/3» (DT (m + 3)) Lall bt HF)
    (htop : «top/1» t = «sub/1» t) :
    ∃ R, Translate.«translate/4» (DT (m + 3)) Lall bt HF AC = .ok R ∧ Good («top/1» t) R := by
  obtain ⟨R, hR, g⟩ := hsub
  exact ⟨R, by rw [htr]; exact hR, good_congr htop.symm g⟩


theorem top_good (m : Nat) : ∀ {t : Term}, Tr t → ∀ bt, «build/1» t = .ok bt →
    ∃ R, Translate.«translate/4» (DT (m + 3)) Lall bt HF AC = .ok R ∧ Good («top/1» t) R
  | _, .ref a ha, bt, hb => by
    have hs := sub_good m (Tr.ref a ha) bt hb
    rw [build_ref_eq] at hb; cases hb
    exact other_case m _ _ hs (tr_ref _ _ _ _ _ _) (by simp [«top/1»])
  | _, .rel a ha, bt, hb => by
    have hs := sub_good m (Tr.rel a ha) bt hb
    rw [build_rel_eq] at hb; cases hb
    exact other_case m _ _ hs (tr_ref _ _ _ _ _ _) (by simp [«top/1»])
  | _, .lit v hv, bt, hb => by
    have hs := sub_good m (Tr.lit v hv) bt hb
    rw [build_lit_eq] at hb; cases hb
    exact other_case m _ _ hs (tr_lit _ _ _ _ _ hv) (by simp [«top/1»])
  | _, .date, bt, hb => by
    have hs := sub_good m Tr.date bt hb
    rw [build_date_eq] at hb; cases hb
    exact other_case m _ _ hs (tr_date _ _ _ _) (by simp [«top/1»])
  | _, .unk, bt, hb => by
    have hs := sub_good m Tr.unk bt hb
    rw [build_unk_eq] at hb; cases hb
    exact other_case m _ _ hs (tr_unk _ _ _ _) (by simp [«top/1»])
  | _, .exi e he, bt, hb => by
    have hs := sub_good m (Tr.exi e he) bt hb
    obtain ⟨be, hbe⟩ := build_ex he
    rw [build_exists_eq _ _ hbe] at hb; cases hb
    exact other_case m _ _ hs (tr_exists _ _ _ _ _) (by simp [«top/1»])
  | _, .par e he, bt, hb => by
    have hs := sub_good m (Tr.par e he) bt hb
    obtain ⟨be, hbe⟩ := build_ex he
    rw [build_parent_eq _ _ hbe] at hb; cases hb
    exact other_case m _ _ hs (tr_parent _ _ _ _ _) (by simp [«top/1»])
  | _, .neg e he, bt, hb => by
    have hs := sub_good m (Tr.neg e he) bt hb
    obtain ⟨be, hbe⟩ := build_ex he
    rw [build_not_eq _ _ hbe] at hb; cases hb
    exact other_case m _ _ hs (tr_not _ _ _ _ _) (by simp [«top/1»])
  | _, .call n args hn hargs, bt, hb => by
    have hs := sub_good m (Tr.call n args hn hargs) bt hb
    obtain ⟨bs, hbs⟩ := build_all_ex hargs
    rw [build_call_eq _ _ _ hbs] at hb; cases hb
    exact other_case m _ _ hs (tr_call _ _ _ _ _ _) (by simp [«top/1»])
  | _, .fn args hargs, bt, hb => by
    have hs := sub_good m (Tr.fn args hargs) bt hb
    obtain ⟨bs, hbs⟩ := build_args_ex hargs
    rw [build_fun_eq _ _ hbs] at hb; cases hb
    exact other_case m _ _ hs (tr_fun _ _ _ _ _) (by simp [«top/1»])
  | _, .cus e s he hs', bt, hb => by
    have hs := sub_good m (Tr.cus e s he hs') bt hb
    obtain ⟨be, hbe⟩ := build_ex he
    obtain ⟨bs, hbs⟩ := build_ex hs'
    rw [build_custom_eq _ _ _ _ hbe hbs] at hb; cases hb
    exact other_case m _ _ hs (tr_custom _ _ _ _ _ _) (by simp [«top/1»])
  | _, .lst es hes, bt, hb => by
    have hs := sub_good m (Tr.lst es hes) bt hb
    obtain ⟨bs, hbs⟩ := build_all_ex hes
    have e : bt = bs := by rw [build_list_eq _ _ hbs] at hb; exact (ok_inj hb).symm
    rw [e] at hs ⊢
    have htr : Translate.«translate/4» (DT (m + 3)) Lall bs HF AC = Translate.«substitute/3» (DT (m + 3)) Lall bs HF := by
      rcases build_all_shape hes hbs with h1 | ⟨x, y, h1⟩
      · rw [h1]; exact tr_nil _ _ _ _
      · rw [h1]; exact tr_cons _ _ _ _ _ _
    exact other_case m _ _ hs htr (by simp [«top/1»])
  | _, .bool o l r ho hl hr, bt, hb => by
    obtain ⟨bl, hbl⟩ := build_ex hl
    obtain ⟨br, hbr⟩ := build_ex hr
    rw [build_bool_eq _ _ _ _ _ hbl hbr] at hb; cases hb
    obtain ⟨Rl, hRl, rl, hsl, gl⟩ := top_good m hl bl hbl
    obtain ⟨Rr, hRr, rr, hsr, gr⟩ := top_good m hr br hbr
    rcases gl with ⟨ol, bol, rfl, hnl, hbol, rfl⟩ | ⟨w, n, bn, rfl, hbn, rfl⟩
    · rcases gr with ⟨or_, bor, rfl, hnr, hbor, rfl⟩ | ⟨w, n, bn, rfl, hbn, rfl⟩
      · exact ⟨_, trb_ok _ _ _ _ _ _ _ _ _ ho hRl hRr, _, by simp [«top/1», hsl, hsr],
          Or.inl ⟨_, _, rfl, by simp [NotKvT, kvT], build_bool_eq _ _ _ _ _ hbol hbor, rfl⟩⟩
      · exact ⟨_, trb_e2 _ _ _ _ _ _ _ _ _ _ ho hRl hRr, _, by simp [«top/1», hsl, hsr],
          Or.inr ⟨_, _, _, rfl, hbn, rfl⟩⟩
    · exact ⟨_, trb_e1 _ _ _ _ _ _ _ _ _ ho hRl, _, by simp [«top/1», hsl], Or.inr ⟨_, _, _, rfl, hbn, rfl⟩⟩
  | _, .op mm l r hm hl hr, bt, hb => by
    obtain ⟨bl, hbl⟩ := build_ex hl
    obtain ⟨br, hbr⟩ := build_ex hr
    have hs := sub_good m (Tr.op mm l r hm hl hr) bt hb
    rw [build_op_eq _ _ _ _ _ hm hbl hbr] at hb; cases hb
    by_cases hlr : ∃ a, l = RefTree a
    · obtain ⟨a, rfl⟩ := hlr
      have ha : IsAtom a := tr_ref_inv hl
      rw [build_ref_eq] at hbl; cases hbl
      by_cases hg : mm = A "gt"
      · subst hg
        exact other_case m _ _ hs (by simpa [opMod, GtM] using tr_op_gt (DT (m + 3)) Lall (refT a Term.nil) br HF AC (opSym (A "gt")))
          (by simp [«top/1»])
      · have hmc : IsCmpM (opMod mm) := by
          rcases hm with rfl | rfl | rfl | rfl <;> simp_all [opMod, IsCmpM, EqM, NeqM, InM]
        have hlit := lit_good hr br hbr
        rcases spec_lit_total hr with ht | hf
        · rw [ht] at hlit
          have hmem : mm = A "eq" ∨ mm = A "neq" ∨ mm = A "in" := by
            rcases hm with h | h | h | h <;> simp_all
          refine ⟨_, tr_cmp_ac m Lall a br HF _ (opSym mm) hmc hlit, _, ?_,
            Or.inl ⟨AskedOf, A "asked", rfl, by simp [NotKvT, kvT], build_asked_eq, rfl⟩⟩
          rcases hmem with rfl | rfl | rfl <;> simp [«top/1», ht, Lynx.Term.isMember, Lynx.Except.guard]
        · rw [hf] at hlit
          obtain ⟨R, hR, g⟩ := hs
          refine ⟨R, by rw [tr_cmp_nolit m Lall a br HF AC _ (opSym mm) hmc hlit]; exact hR, ?_⟩
          have hmem : mm = A "eq" ∨ mm = A "neq" ∨ mm = A "in" := by
            rcases hm with h | h | h | h <;> simp_all
          refine good_congr ?_ g
          rcases hmem with rfl | rfl | rfl <;> simp [«top/1», hf, Lynx.Term.isMember, Lynx.Except.guard]
    · have hne : ∀ a, l ≠ RefTree a := fun a h => hlr ⟨a, h⟩
      have hn := built_notRefNil hl hne hbl
      exact other_case m _ _ hs (tr_op_noref _ _ _ _ _ _ _ _ (opMod_ok _ hm) hn) (top_nonref _ _ _ hne)


theorem translate_dc (m : Nat) : ∀ {t : Term}, Tr t → ∀ bt, «build/1» t = .ok bt →
    Translate.«translate/4» (DT (m + 3)) Lall bt HF DC = Translate.«substitute/3» (DT (m + 3)) Lall bt HF
  | _, .ref a ha, bt, hb => by rw [build_ref_eq] at hb; cases hb; exact tr_ref _ _ _ _ _ _
  | _, .rel a ha, bt, hb => by rw [build_rel_eq] at hb; cases hb; exact tr_ref _ _ _ _ _ _
  | _, .lit v hv, bt, hb => by rw [build_lit_eq] at hb; cases hb; exact tr_lit _ _ _ _ _ hv
  | _, .date, bt, hb => by rw [build_date_eq] at hb; cases hb; exact tr_date _ _ _ _
  | _, .unk, bt, hb => by rw [build_unk_eq] at hb; cases hb; exact tr_unk _ _ _ _
  | _, .exi e he, bt, hb => by
    obtain ⟨be, hbe⟩ := build_ex he
    rw [build_exists_eq _ _ hbe] at hb; cases hb; exact tr_exists _ _ _ _ _
  | _, .par e he, bt, hb => by
    obtain ⟨be, hbe⟩ := build_ex he
    rw [build_parent_eq _ _ hbe] at hb; cases hb; exact tr_parent _ _ _ _ _
  | _, .neg e he, bt, hb => by
    obtain ⟨be, hbe⟩ := build_ex he
    rw [build_not_eq _ _ hbe] at hb; cases hb; exact tr_not _ _ _ _ _
  | _, .call n args hn hargs, bt, hb => by
    obtain ⟨bs, hbs⟩ := build_all_ex hargs
    rw [build_call_eq _ _ _ hbs] at hb; cases hb; exact tr_call _ _ _ _ _ _
  | _, .fn args hargs, bt, hb => by
    obtain ⟨bs, hbs⟩ := build_args_ex hargs
    rw [build_fun_eq _ _ hbs] at hb; cases hb; exact tr_fun _ _ _ _ _
  | _, .cus e s he hs', bt, hb => by
    obtain ⟨be, hbe⟩ := build_ex he
    obtain ⟨bs, hbs⟩ := build_ex hs'
    rw [build_custom_eq _ _ _ _ hbe hbs] at hb; cases hb; exact tr_custom _ _ _ _ _ _
  | _, .lst es hes, bt, hb => by
    obtain ⟨bs, hbs⟩ := build_all_ex hes
    have e : bt = bs := by rw [build_list_eq _ _ hbs] at hb; exact (ok_inj hb).symm
    rw [e]
    rcases build_all_shape hes hbs with h1 | ⟨x, y, h1⟩
    · rw [h1]; exact tr_nil _ _ _ _
    · rw [h1]; exact tr_cons _ _ _ _ _ _
  | _, .bool o l r ho hl hr, bt, hb => by
    obtain ⟨bl, hbl⟩ := build_ex hl
    obtain ⟨br, hbr⟩ := build_ex hr
    rw [build_bool_eq _ _ _ _ _ hbl hbr] at hb; cases hb
    have el := translate_dc m hl bl hbl
    have er := translate_dc m hr br hbr
    obtain ⟨Rl, hRl, rl, hsl, gl⟩ := sub_good m hl bl hbl
    obtain ⟨Rr, hRr, rr, hsr, gr⟩ := sub_good m hr br hbr
    rw [hRl] at el; rw [hRr] at er
    rcases gl with ⟨ol, bol, rfl, hnl, hbol, rfl⟩ | ⟨w, n, bn, rfl, hbn, rfl⟩
    · rcases gr with ⟨or_, bor, rfl, hnr, hbor, rfl⟩ | ⟨w, n, bn, rfl, hbn, rfl⟩
      · rw [trb_ok _ _ _ _ _ _ _ _ _ ho el er, sb_bool_ok _ _ _ _ _ _ _ _ hRl hRr]
      · rw [trb_e2 _ _ _ _ _ _ _ _ _ _ ho el er, sb_bool_e2 _ _ _ _ _ _ _ _ _ hRl hRr]
    · rw [trb_e1 _ _ _ _ _ _ _ _ _ ho el, sb_bool_e1 _ _ _ _ _ _ _ _ hRl]
  | _, .op mm l r hm hl hr, bt, hb => by
    obtain ⟨bl, hbl⟩ := build_ex hl
    obtain ⟨br, hbr⟩ := build_ex hr
    rw [build_op_eq _ _ _ _ _ hm hbl hbr] at hb; cases hb
    by_cases hlr : ∃ a, l = RefTree a
    · obtain ⟨a, rfl⟩ := hlr
      rw [build_ref_eq] at hbl; cases hbl
      by_cases hg : mm = A "gt"
      · subst hg
        simpa [opMod, GtM] using tr_op_gt (DT (m + 3)) Lall (refT _ Term.nil) br HF DC (opSym (A "gt"))
      · have hmc : IsCmpM (opMod mm) := by
          rcases hm with rfl | rfl | rfl | rfl <;> simp_all [opMod, IsCmpM, EqM, NeqM, InM]
        have hlit := lit_good hr br hbr
        rcases spec_lit_total hr with ht | hf
        · rw [ht] at hlit
          exact tr_cmp_dc m Lall _ br HF _ (opSym mm) hmc hlit
        · rw [hf] at hlit
          exact tr_cmp_nolit m Lall _ br HF DC _ (opSym mm) hmc hlit
    · have hne : ∀ a, l ≠ RefTree a := fun a h => hlr ⟨a, h⟩
      exact tr_op_noref _ _ _ _ _ _ _ _ (opMod_ok _ hm) (built_notRefNil hl hne hbl)


-- --- filter_with and the laws --------------------------------------------------------------------

theorem fw_nil (D : Lynx.Dispatcher) (L H RW : Term) :
    Translate.«filter_with/4» D L (A "nil") H RW = .ok (okT (A "nil")) := by
  simp [Translate.«filter_with/4»]

theorem fw_ok (D : Lynx.Dispatcher) (L bt H RW x : Term) (hne : bt ≠ A "nil")
    (h : Translate.«translate/4» D L bt H RW = .ok (okT x)) :
    Translate.«filter_with/4» D L bt H RW = .ok (okT x) := by
  unfold Translate.«filter_with/4»
  split
  · exact absurd rfl hne
  · simp [h]

theorem fw_err (D : Lynx.Dispatcher) (L bt H RW w n : Term) (hne : bt ≠ A "nil")
    (h : Translate.«translate/4» D L bt H RW = .ok (errT w n)) :
    Translate.«filter_with/4» D L bt H RW = .ok (Term.tuple #[A "error", Term.tuple #[A "untranslatable", Term.tuple #[w, n]]]) := by
  unfold Translate.«filter_with/4»
  split
  · exact absurd rfl hne
  · simp [h]

theorem expected_ok (out bo : Term) (h : «build/1» out = .ok bo) : «expected/1» (okT out) = .ok (okT bo) := by
  simp [«expected/1», h]

theorem expected_err (w n bn : Term) (h : «build/1» n = .ok bn) :
    «expected/1» (errT w n) = .ok (Term.tuple #[A "error", Term.tuple #[A "untranslatable", Term.tuple #[w, bn]]]) := by
  simp [«expected/1», h]

-- The walk's answer for a filter, whatever the rewrite: from the answers of `translate`
theorem fw_good (D : Lynx.Dispatcher) (L bt H RW : Term) (t : Term) (spec : Except Lynx.Exception Term)
    (hbt : «build/1» t = .ok bt) (hnil : bt = A "nil" → ∃ r, spec = .ok r ∧ r = okT t)
    (htr : ∃ R, Translate.«translate/4» D L bt H RW = .ok R ∧ Good spec R) :
    ∃ r e, spec = .ok r ∧ «expected/1» r = .ok e ∧ Translate.«filter_with/4» D L bt H RW = .ok e := by
  obtain ⟨R, hR, r, hs, g⟩ := htr
  by_cases h0 : bt = A "nil"
  · obtain ⟨r', hs', e⟩ := hnil h0
    have hb' : «build/1» t = .ok (A "nil") := by rw [h0] at hbt; exact hbt
    refine ⟨r', okT (A "nil"), hs', ?_, ?_⟩
    · rw [e]; exact expected_ok _ _ hb'
    · rw [h0]; exact fw_nil _ _ _ _
  · rcases g with ⟨o, bo, rfl, hn, hbo, rfl⟩ | ⟨w, n, bn, rfl, hbn, rfl⟩
    · exact ⟨_, okT bo, hs, expected_ok _ _ hbo, fw_ok _ _ _ _ _ _ h0 hR⟩
    · exact ⟨_, _, hs, expected_err _ _ _ hbn, fw_err _ _ _ _ _ _ _ h0 hR⟩

theorem build_nil_inv {t : Term} (h : Tr t) {b : Term} (hb : «build/1» t = .ok b) (e : b = A "nil") :
    t = Term.cons (A "lit") (Term.cons (A "nil") Term.nil) := by
  subst e
  cases h with
  | lit v hv =>
    rw [build_lit_eq] at hb
    have := ok_inj hb
    subst this; rfl
  | lst es hes =>
    obtain ⟨bs, hbs⟩ := build_all_ex hes
    rw [build_list_eq _ _ hbs] at hb
    have := ok_inj hb
    rcases build_all_shape hes hbs with h1 | ⟨x, y, h1⟩ <;> simp_all
  | ref a ha => rw [build_ref_eq] at hb; have := ok_inj hb; simp [refT] at this
  | rel a ha => rw [build_rel_eq] at hb; have := ok_inj hb; simp [refT] at this
  | date => rw [build_date_eq] at hb; have := ok_inj hb; simp [dateT] at this
  | unk => rw [build_unk_eq] at hb; have := ok_inj hb; simp [uriT] at this
  | exi e he =>
    obtain ⟨be, hbe⟩ := build_ex he; rw [build_exists_eq _ _ hbe] at hb; have := ok_inj hb; simp [existsT] at this
  | par e he =>
    obtain ⟨be, hbe⟩ := build_ex he; rw [build_parent_eq _ _ hbe] at hb; have := ok_inj hb; simp [parentT] at this
  | bool o l r ho hl hr =>
    obtain ⟨bl, hbl⟩ := build_ex hl; obtain ⟨br, hbr⟩ := build_ex hr
    rw [build_bool_eq _ _ _ _ _ hbl hbr] at hb; have := ok_inj hb; simp [boolT] at this
  | neg e he =>
    obtain ⟨be, hbe⟩ := build_ex he; rw [build_not_eq _ _ hbe] at hb; have := ok_inj hb; simp [notT] at this
  | op mm l r hm hl hr =>
    obtain ⟨bl, hbl⟩ := build_ex hl; obtain ⟨br, hbr⟩ := build_ex hr
    rw [build_op_eq _ _ _ _ _ hm hbl hbr] at hb; have := ok_inj hb; simp [opT] at this
  | call n args hn hargs =>
    obtain ⟨bs, hbs⟩ := build_all_ex hargs; rw [build_call_eq _ _ _ hbs] at hb; have := ok_inj hb; simp [callT] at this
  | fn args hargs =>
    obtain ⟨bs, hbs⟩ := build_args_ex hargs; rw [build_fun_eq _ _ hbs] at hb; have := ok_inj hb; simp [containsT] at this
  | cus e s he hs =>
    obtain ⟨be, hbe⟩ := build_ex he; obtain ⟨bs, hbs⟩ := build_ex hs
    rw [build_custom_eq _ _ _ _ hbe hbs] at hb; have := ok_inj hb; simp [customT] at this

theorem eqeq_self (a : Term) : Erlang.erlang.«=:=/2» a a = .ok Term.true := by
  simp [compareExact_self, Term.true, Lynx.Term.equalExact_eq_decide]

theorem nil_good (t : Term) (ht : Tr t) {bt : Term} (hb : «build/1» t = .ok bt) (h : bt = A "nil") :
    ∃ r, «sub/1» t = .ok r ∧ r = okT t := by
  have := build_nil_inv ht hb h
  subst this
  exact ⟨_, by simp [«sub/1»], rfl⟩

theorem filter_walk_substitutes_law (t : Term) (canonical_t : Canonical t)
    (requires : «filter_walk_substitutes:requires/1» t = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «filter_walk_substitutes:ensures/1» Erlang.program.fun_table depth t = .ok Term.true := by
  simp only [«filter_walk_substitutes:requires/1»] at requires
  have htr := tree_of t requires
  obtain ⟨bt, hbt⟩ := build_ex htr
  refine ⟨3, fun depth hd => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, depth = m + 3 := ⟨depth - 3, by omega⟩
  obtain ⟨r, e, hr, he, hfw⟩ := fw_good (DT (m + 3)) Lall bt HF DC t («sub/1» t) hbt (nil_good t htr hbt)
    (by
      obtain ⟨R, hR, g⟩ := sub_good m htr bt hbt
      exact ⟨R, by rw [translate_dc m htr bt hbt]; exact hR, g⟩)
  simp [Lynx.apply, «filter_walk_substitutes:ensures/1», lenses_eq, hbt, hr, hfw, he, eqeq_self]


theorem nil_good_top (t : Term) (ht : Tr t) {bt : Term} (hb : «build/1» t = .ok bt) (h : bt = A "nil") :
    ∃ r, «top/1» t = .ok r ∧ r = okT t := by
  have := build_nil_inv ht hb h
  subst this
  exact ⟨_, by simp [«top/1», «sub/1»], rfl⟩

theorem filter_walk_rewrites_where_selected_law (t : Term) (canonical_t : Canonical t)
    (requires : «filter_walk_rewrites_where_selected:requires/1» t = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «filter_walk_rewrites_where_selected:ensures/1» Erlang.program.fun_table depth t = .ok Term.true := by
  simp only [«filter_walk_rewrites_where_selected:requires/1»] at requires
  have htr := tree_of t requires
  obtain ⟨bt, hbt⟩ := build_ex htr
  refine ⟨3, fun depth hd => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, depth = m + 3 := ⟨depth - 3, by omega⟩
  obtain ⟨r, e, hr, he, hfw⟩ := fw_good (DT (m + 3)) Lall bt HF AC t («top/1» t) hbt (nil_good_top t htr hbt)
    (top_good m htr bt hbt)
  simp [Lynx.apply, «filter_walk_rewrites_where_selected:ensures/1», lenses_eq, hbt, hr, hfw, he, eqeq_self]


-- --- F1: a node the walk must refuse is refused ---------------------------------------------------

def IsBinT (w : Term) : Prop := ∃ b pf, w = Term.bitstring b 0 pf
abbrev TrueT : Term := A "true"
abbrev FalseT : Term := A "false"

-- every answer is an ok or an error with a binary reason; a bad node makes it an error
def BadG (b : Except Lynx.Exception Term) (r : Term) : Prop :=
  ((∃ out, r = okT out) ∨ (∃ w n, r = errT w n ∧ IsBinT w)) ∧
  (b = .ok TrueT → ∃ w n, r = errT w n ∧ IsBinT w) ∧
  (b = .ok TrueT ∨ b = .ok FalseT)

def BadShape (t r : Term) : Prop := BadG («bad?/1» t) r

theorem bin_rel : IsBinT lynx_literal_moeuduak := ⟨_, _, rfl⟩
theorem bin_exists : IsBinT WhyExists := ⟨_, _, rfl⟩
theorem bin_parent : IsBinT WhyParent := ⟨_, _, rfl⟩
theorem bin_unk : IsBinT WhyUnk := ⟨_, _, rfl⟩
theorem bin_nofwd : IsBinT WhyNoFwd := ⟨_, _, rfl⟩
theorem bin_nocol : IsBinT WhyNoCol := ⟨_, _, rfl⟩

theorem ref_bad (s : String) :
    ∃ r, «sub/1» (Term.cons (A "ref") (Term.cons (A s) Term.nil)) = .ok r ∧
      BadShape (Term.cons (A "ref") (Term.cons (A s) Term.nil)) r := by
  by_cases h1 : s = "a"
  · subst h1; exact ⟨_, sub_ref_a, Or.inl ⟨_, rfl⟩, by simp [«bad?/1»], by simp [«bad?/1»]⟩
  by_cases h2 : s = "b"
  · subst h2
    refine ⟨errT WhyNoCol (Term.cons (A "ref") (Term.cons (A "col_b") Term.nil)), ?_, Or.inr ⟨_, _, rfl, bin_nocol⟩, by simp [«bad?/1»], by simp [«bad?/1»]⟩
    simp [«sub/1», «lens_result/1»]
  by_cases h3 : s = "d"
  · subst h3
    refine ⟨errT WhyNoFwd (Term.cons (A "lit") (Term.cons (A "d") Term.nil)), ?_, Or.inr ⟨_, _, rfl, bin_nofwd⟩, by simp [«bad?/1»], by simp [«bad?/1»]⟩
    simp [«sub/1», «lens_result/1»]
  by_cases h4 : s = "e"
  · subst h4
    refine ⟨okT (HydrOf (Term.cons (A "lit") (Term.cons NilT Term.nil))), ?_, Or.inl ⟨_, rfl⟩, by simp [«bad?/1»], by simp [«bad?/1»]⟩
    simp [«sub/1», «lens_result/1»]
  · refine ⟨errT WhyNoFwd (Term.cons (A "lit") (Term.cons (A s) Term.nil)), ?_, Or.inr ⟨_, _, rfl, bin_nofwd⟩, by simp [«bad?/1»], by simp [«bad?/1»]⟩
    simp [«sub/1», «lens_result/1», h1, h2, h3, h4]


theorem or_tot (a b : Except Lynx.Exception Term) (hb : b = .ok TrueT ∨ b = .ok FalseT) :
    (a = .ok TrueT ∨ a = .ok FalseT) → (Lynx.Except.orElse a b true = .ok TrueT ∨ Lynx.Except.orElse a b true = .ok FalseT) := by
  rintro (h | h) <;> rcases hb with hb | hb <;> simp [Lynx.Except.orElse, h, hb, bind, Except.bind, TrueT, FalseT]

theorem or_false (a b : Except Lynx.Exception Term) (ha : a = .ok FalseT) (hb : b = .ok FalseT) :
    Lynx.Except.orElse a b true = .ok FalseT := by
  simp [Lynx.Except.orElse, ha, hb, bind, Except.bind, FalseT]

theorem or_true_l (a b : Except Lynx.Exception Term) (ha : a = .ok TrueT) :
    Lynx.Except.orElse a b true = .ok TrueT := by
  simp [Lynx.Except.orElse, ha, bind, Except.bind, TrueT]

-- the combination of the two operands of `or`, whichever answer the node gives
theorem bg_first_err (ba bb : Except Lynx.Exception Term) (ra : Term)
    (hb : BadG bb rb) (ha : BadG ba ra) (he : ∃ w n, ra = errT w n ∧ IsBinT w) :
    BadG (Lynx.Except.orElse ba bb true) ra := by
  obtain ⟨hs, hi, ht⟩ := ha
  obtain ⟨hs2, hi2, ht2⟩ := hb
  exact ⟨hs, fun _ => he, or_tot _ _ ht2 ht⟩

theorem bg_second_err (ba bb : Except Lynx.Exception Term) (ra rb : Term)
    (ha : BadG ba ra) (hb : BadG bb rb) (hoka : ∃ out, ra = okT out) (he : ∃ w n, rb = errT w n ∧ IsBinT w) :
    BadG (Lynx.Except.orElse ba bb true) rb := by
  obtain ⟨hs, hi, ht⟩ := ha
  obtain ⟨hs2, hi2, ht2⟩ := hb
  exact ⟨hs2, fun _ => he, or_tot _ _ ht2 ht⟩

theorem bg_both_ok (ba bb : Except Lynx.Exception Term) (ra rb r : Term)
    (ha : BadG ba ra) (hb : BadG bb rb) (hoka : ∃ out, ra = okT out) (hokb : ∃ out, rb = okT out)
    (hok : ∃ out, r = okT out) :
    BadG (Lynx.Except.orElse ba bb true) r := by
  obtain ⟨hs, hi, ht⟩ := ha
  obtain ⟨hs2, hi2, ht2⟩ := hb
  have hfa : ba = .ok FalseT := by
    rcases ht with h | h
    · obtain ⟨w, n, e, _⟩ := hi h
      obtain ⟨o, ho⟩ := hoka; rw [e] at ho; simp [okT, errT] at ho
    · exact h
  have hfb : bb = .ok FalseT := by
    rcases ht2 with h | h
    · obtain ⟨w, n, e, _⟩ := hi2 h
      obtain ⟨o, ho⟩ := hokb; rw [e] at ho; simp [okT, errT] at ho
    · exact h
  refine ⟨Or.inl hok, fun h => ?_, Or.inr (or_false _ _ hfa hfb)⟩
  rw [or_false _ _ hfa hfb] at h; simp [TrueT, FalseT] at h


theorem noerr_ok (x : Term) : ¬ ∃ w n, okT x = errT w n ∧ IsBinT w := by
  rintro ⟨w, n, e, _⟩; simp [okT, errT] at e

mutual
theorem sub_bad : ∀ {t : Term}, Tr t → ∃ r, «sub/1» t = .ok r ∧ BadShape t r
  | _, .ref a ha => by obtain ⟨s, rfl⟩ := ha; exact ref_bad s
  | _, .rel a ha => by
    refine ⟨_, sub_rel a, Or.inr ⟨_, _, rfl, bin_rel⟩, ?_, by simp [«bad?/1»]⟩
    simp [«bad?/1», bin_rel]
  | _, .lit v hv => by
    refine ⟨okT (Term.cons (A "lit") (Term.cons v Term.nil)), by simp [«sub/1»], Or.inl ⟨_, rfl⟩, ?_, by simp [«bad?/1»]⟩
    simp [«bad?/1»]
  | _, .date => by
    refine ⟨okT (Term.cons (A "date") Term.nil), by simp [«sub/1»], Or.inl ⟨_, rfl⟩, ?_, by simp [«bad?/1»]⟩
    simp [«bad?/1»]
  | _, .unk => by
    refine ⟨errT WhyUnk (Term.cons (A "unknown") Term.nil), by simp [«sub/1»], Or.inr ⟨_, _, rfl, bin_unk⟩, ?_, by simp [«bad?/1»]⟩
    simp [«bad?/1», bin_unk]
  | _, .exi e he => by
    refine ⟨errT WhyExists (Term.cons (A "exists") (Term.cons e Term.nil)), by simp [«sub/1»], Or.inr ⟨_, _, rfl, bin_exists⟩, ?_, by simp [«bad?/1»]⟩
    simp [«bad?/1», bin_exists]
  | _, .par e he => by
    refine ⟨errT WhyParent (Term.cons (A "parent") (Term.cons e Term.nil)), by simp [«sub/1»], Or.inr ⟨_, _, rfl, bin_parent⟩, ?_, by simp [«bad?/1»]⟩
    simp [«bad?/1», bin_parent]
  | _, .bool o l r ho hl hr => by
    obtain ⟨rl, hsl, bl⟩ := sub_bad hl
    obtain ⟨rr, hsr, br⟩ := sub_bad hr
    have hb : «bad?/1» (Term.cons (A "bool") (Term.cons o (Term.cons l (Term.cons r Term.nil)))) =
        Lynx.Except.orElse («bad?/1» l) («bad?/1» r) true := by simp [«bad?/1»]
    have sl := bl.1
    rcases sl with ⟨x, rfl⟩ | ⟨w, n, rfl, hw⟩
    · have sr := br.1
      rcases sr with ⟨y, rfl⟩ | ⟨w, n, rfl, hw⟩
      · refine ⟨okT (Term.cons (A "bool") (Term.cons o (Term.cons x (Term.cons y Term.nil)))), by simp [«sub/1», hsl, hsr], ?_⟩
        rw [BadShape, hb]
        exact bg_both_ok _ _ _ _ _ bl br ⟨x, rfl⟩ ⟨y, rfl⟩ ⟨_, rfl⟩
      · refine ⟨errT w n, by simp [«sub/1», hsl, hsr], ?_⟩
        rw [BadShape, hb]
        exact bg_second_err _ _ _ _ bl br ⟨x, rfl⟩ ⟨_, _, rfl, hw⟩
    · refine ⟨errT w n, by simp [«sub/1», hsl], ?_⟩
      rw [BadShape, hb]
      exact bg_first_err _ _ _ br bl ⟨_, _, rfl, hw⟩
  | _, .neg e he => by
    obtain ⟨re, hse, be⟩ := sub_bad he
    have hb : «bad?/1» (Term.cons (A "not") (Term.cons e Term.nil)) = «bad?/1» e := by simp [«bad?/1»]
    obtain ⟨se, ie, te⟩ := be
    rcases se with ⟨x, rfl⟩ | ⟨w, n, rfl, hw⟩
    · refine ⟨okT (Term.cons (A "not") (Term.cons x Term.nil)), by simp [«sub/1», hse], ?_⟩
      rw [BadShape, hb]
      exact ⟨Or.inl ⟨_, rfl⟩, fun h => (noerr_ok x (ie h)).elim, te⟩
    · refine ⟨errT w n, by simp [«sub/1», hse], ?_⟩
      rw [BadShape, hb]
      exact ⟨Or.inr ⟨_, _, rfl, hw⟩, fun h => ie h, te⟩
  | _, .op mm l r hm hl hr => by
    obtain ⟨rl, hsl, bl⟩ := sub_bad hl
    obtain ⟨rr, hsr, br⟩ := sub_bad hr
    have hb : «bad?/1» (Term.cons (A "op") (Term.cons mm (Term.cons l (Term.cons r Term.nil)))) =
        Lynx.Except.orElse («bad?/1» l) («bad?/1» r) true := by simp [«bad?/1»]
    have sl := bl.1
    rcases sl with ⟨x, rfl⟩ | ⟨w, n, rfl, hw⟩
    · have sr := br.1
      rcases sr with ⟨y, rfl⟩ | ⟨w, n, rfl, hw⟩
      · refine ⟨okT (Term.cons (A "op") (Term.cons mm (Term.cons x (Term.cons y Term.nil)))), by simp [«sub/1», hsl, hsr], ?_⟩
        rw [BadShape, hb]
        exact bg_both_ok _ _ _ _ _ bl br ⟨x, rfl⟩ ⟨y, rfl⟩ ⟨_, rfl⟩
      · refine ⟨errT w n, by simp [«sub/1», hsl, hsr], ?_⟩
        rw [BadShape, hb]
        exact bg_second_err _ _ _ _ bl br ⟨x, rfl⟩ ⟨_, _, rfl, hw⟩
    · refine ⟨errT w n, by simp [«sub/1», hsl], ?_⟩
      rw [BadShape, hb]
      exact bg_first_err _ _ _ br bl ⟨_, _, rfl, hw⟩
  | _, .cus e s he hs => by
    obtain ⟨rl, hsl, bl⟩ := sub_bad he
    obtain ⟨rr, hsr, br⟩ := sub_bad hs
    have hb : «bad?/1» (Term.cons (A "custom") (Term.cons e (Term.cons s Term.nil))) =
        Lynx.Except.orElse («bad?/1» e) («bad?/1» s) true := by simp [«bad?/1»]
    have sl := bl.1
    rcases sl with ⟨x, rfl⟩ | ⟨w, n, rfl, hw⟩
    · have sr := br.1
      rcases sr with ⟨y, rfl⟩ | ⟨w, n, rfl, hw⟩
      · refine ⟨okT (Term.cons (A "custom") (Term.cons x (Term.cons y Term.nil))), by simp [«sub/1», hsl, hsr], ?_⟩
        rw [BadShape, hb]
        exact bg_both_ok _ _ _ _ _ bl br ⟨x, rfl⟩ ⟨y, rfl⟩ ⟨_, rfl⟩
      · refine ⟨errT w n, by simp [«sub/1», hsl, hsr], ?_⟩
        rw [BadShape, hb]
        exact bg_second_err _ _ _ _ bl br ⟨x, rfl⟩ ⟨_, _, rfl, hw⟩
    · refine ⟨errT w n, by simp [«sub/1», hsl], ?_⟩
      rw [BadShape, hb]
      exact bg_first_err _ _ _ br bl ⟨_, _, rfl, hw⟩
  | _, .call n args hn hargs => by
    obtain ⟨r, hs, bg⟩ := suball_bad hargs
    have hb : «bad?/1» (Term.cons (A "call") (Term.cons n (Term.cons args Term.nil))) = «bad_all?/1» args := by simp [«bad?/1»]
    obtain ⟨sh, ih, tt⟩ := bg
    rcases sh with ⟨x, rfl⟩ | ⟨w, nd, rfl, hw⟩
    · refine ⟨okT (Term.cons (A "call") (Term.cons n (Term.cons x Term.nil))), by simp [«sub/1», hs], ?_⟩
      rw [BadShape, hb]
      exact ⟨Or.inl ⟨_, rfl⟩, fun h => (noerr_ok x (ih h)).elim, tt⟩
    · refine ⟨errT w nd, by simp [«sub/1», hs], ?_⟩
      rw [BadShape, hb]
      exact ⟨Or.inr ⟨_, _, rfl, hw⟩, fun h => ih h, tt⟩
  | _, .fn args hargs => by
    obtain ⟨r, hs, bg⟩ := subargs_bad hargs
    have hb : «bad?/1» (Term.cons (A "fun") (Term.cons args Term.nil)) = «bad_args?/1» args := by simp [«bad?/1»]
    obtain ⟨sh, ih, tt⟩ := bg
    rcases sh with ⟨x, rfl⟩ | ⟨w, nd, rfl, hw⟩
    · refine ⟨okT (Term.cons (A "fun") (Term.cons x Term.nil)), by simp [«sub/1», hs], ?_⟩
      rw [BadShape, hb]
      exact ⟨Or.inl ⟨_, rfl⟩, fun h => (noerr_ok x (ih h)).elim, tt⟩
    · refine ⟨errT w nd, by simp [«sub/1», hs], ?_⟩
      rw [BadShape, hb]
      exact ⟨Or.inr ⟨_, _, rfl, hw⟩, fun h => ih h, tt⟩
  | _, .lst es hes => by
    obtain ⟨r, hs, bg⟩ := suball_bad hes
    have hb : «bad?/1» (Term.cons (A "list") (Term.cons es Term.nil)) = «bad_all?/1» es := by simp [«bad?/1»]
    obtain ⟨sh, ih, tt⟩ := bg
    rcases sh with ⟨x, rfl⟩ | ⟨w, nd, rfl, hw⟩
    · refine ⟨okT (Term.cons (A "list") (Term.cons x Term.nil)), by simp [«sub/1», hs], ?_⟩
      rw [BadShape, hb]
      exact ⟨Or.inl ⟨_, rfl⟩, fun h => (noerr_ok x (ih h)).elim, tt⟩
    · refine ⟨errT w nd, by simp [«sub/1», hs], ?_⟩
      rw [BadShape, hb]
      exact ⟨Or.inr ⟨_, _, rfl, hw⟩, fun h => ih h, tt⟩
theorem suball_bad : ∀ {l : Term}, TrL l → ∃ r, «sub_all/1» l = .ok r ∧ BadG («bad_all?/1» l) r
  | _, .nil => by
    refine ⟨okT Term.nil, by simp [«sub_all/1»], Or.inl ⟨_, rfl⟩, ?_, by simp [«bad_all?/1»]⟩
    simp [«bad_all?/1»]
  | _, .cons t rest ht hrest => by
    obtain ⟨rl, hsl, bl⟩ := sub_bad ht
    obtain ⟨rr, hsr, br⟩ := suball_bad hrest
    have hb : «bad_all?/1» (Term.cons t rest) = Lynx.Except.orElse («bad?/1» t) («bad_all?/1» rest) true := by simp [«bad_all?/1»]
    have sl := bl.1
    rcases sl with ⟨x, rfl⟩ | ⟨w, n, rfl, hw⟩
    · have sr := br.1
      rcases sr with ⟨y, rfl⟩ | ⟨w, n, rfl, hw⟩
      · refine ⟨okT (Term.cons x y), by simp [«sub_all/1», hsl, hsr], ?_⟩
        rw [hb]
        exact bg_both_ok _ _ _ _ _ bl br ⟨x, rfl⟩ ⟨y, rfl⟩ ⟨_, rfl⟩
      · refine ⟨errT w n, by simp [«sub_all/1», hsl, hsr], ?_⟩
        rw [hb]
        exact bg_second_err _ _ _ _ bl br ⟨x, rfl⟩ ⟨_, _, rfl, hw⟩
    · refine ⟨errT w n, by simp [«sub_all/1», hsl], ?_⟩
      rw [hb]
      exact bg_first_err _ _ _ br bl ⟨_, _, rfl, hw⟩
theorem subargs_bad : ∀ {l : Term}, TrA l → ∃ r, «sub_args/1» l = .ok r ∧ BadG («bad_args?/1» l) r
  | _, .nil => by
    refine ⟨okT Term.nil, by simp [«sub_args/1»], Or.inl ⟨_, rfl⟩, ?_, by simp [«bad_args?/1»]⟩
    simp [«bad_args?/1»]
  | _, .kv k t rest hk ht hrest => by
    obtain ⟨rl, hsl, bl⟩ := sub_bad ht
    obtain ⟨rr, hsr, br⟩ := subargs_bad hrest
    have hb : «bad_args?/1» (Term.cons (kvT k t) rest) = Lynx.Except.orElse («bad?/1» t) («bad_args?/1» rest) true := by simp [«bad_args?/1», kvT]
    have sl := bl.1
    rcases sl with ⟨x, rfl⟩ | ⟨w, n, rfl, hw⟩
    · have sr := br.1
      rcases sr with ⟨y, rfl⟩ | ⟨w, n, rfl, hw⟩
      · refine ⟨okT (Term.cons (Term.cons (A "kv") (Term.cons k (Term.cons x Term.nil))) y), by simp [«sub_args/1», kvT, hsl, hsr], ?_⟩
        rw [hb]
        exact bg_both_ok _ _ _ _ _ bl br ⟨x, rfl⟩ ⟨y, rfl⟩ ⟨_, rfl⟩
      · refine ⟨errT w n, by simp [«sub_args/1», kvT, hsl, hsr], ?_⟩
        rw [hb]
        exact bg_second_err _ _ _ _ bl br ⟨x, rfl⟩ ⟨_, _, rfl, hw⟩
    · refine ⟨errT w n, by simp [«sub_args/1», kvT, hsl], ?_⟩
      rw [hb]
      exact bg_first_err _ _ _ br bl ⟨_, _, rfl, hw⟩
  | _, .plain t rest ht hrest => by
    obtain ⟨rl, hsl, bl⟩ := sub_bad ht
    obtain ⟨rr, hsr, br⟩ := subargs_bad hrest
    have hn := tr_not_kv ht
    have hb : «bad_args?/1» (Term.cons t rest) = Lynx.Except.orElse («bad?/1» t) («bad_args?/1» rest) true := by
      rw [«bad_args?/1».eq_3 _ _ (fun k t' h => hn k t' h)]
    have hs : «sub_args/1» (Term.cons t rest) = (do
        let a ← «sub/1» t
        match a with
        | Term.tuple ⟨[Term.atom "ok", t2]⟩ => do
          let b ← «sub_args/1» rest
          match b with
          | Term.tuple ⟨[Term.atom "ok", rest2]⟩ => pure (Term.tuple #[Term.atom "ok", Term.cons t2 rest2])
          | v => pure v
        | v => pure v) := by
      exact «sub_args/1».eq_3 _ _ (fun k t' h => hn k t' h)
    have sl := bl.1
    rcases sl with ⟨x, rfl⟩ | ⟨w, n, rfl, hw⟩
    · have sr := br.1
      rcases sr with ⟨y, rfl⟩ | ⟨w, n, rfl, hw⟩
      · refine ⟨okT (Term.cons x y), by rw [hs]; simp [hsl, hsr], ?_⟩
        rw [hb]
        exact bg_both_ok _ _ _ _ _ bl br ⟨x, rfl⟩ ⟨y, rfl⟩ ⟨_, rfl⟩
      · refine ⟨errT w n, by rw [hs]; simp [hsl, hsr], ?_⟩
        rw [hb]
        exact bg_second_err _ _ _ _ bl br ⟨x, rfl⟩ ⟨_, _, rfl, hw⟩
    · refine ⟨errT w n, by rw [hs]; simp [hsl], ?_⟩
      rw [hb]
      exact bg_first_err _ _ _ br bl ⟨_, _, rfl, hw⟩
end


mutual
theorem lit_not_bad : ∀ {t : Term}, Tr t → «literal?/1» t = .ok TrueT → «bad?/1» t = .ok FalseT
  | _, .ref _ _, h => by simp [«literal?/1», TrueT] at h
  | _, .rel _ _, h => by simp [«literal?/1», TrueT] at h
  | _, .lit _ _, h => by simp [«bad?/1», FalseT]
  | _, .date, h => by simp [«bad?/1», FalseT]
  | _, .unk, h => by simp [«literal?/1», TrueT] at h
  | _, .exi _ _, h => by simp [«literal?/1», TrueT] at h
  | _, .par _ _, h => by simp [«literal?/1», TrueT] at h
  | _, .bool .., h => by simp [«literal?/1», TrueT] at h
  | _, .neg _ _, h => by simp [«literal?/1», TrueT] at h
  | _, .op .., h => by simp [«literal?/1», TrueT] at h
  | _, .call .., h => by simp [«literal?/1», TrueT] at h
  | _, .fn _ _, h => by simp [«literal?/1», TrueT] at h
  | _, .cus .., h => by simp [«literal?/1», TrueT] at h
  | _, .lst es hes, h => by
    simp [«literal?/1»] at h
    simp [«bad?/1»]
    exact lits_not_bad hes h
theorem lits_not_bad : ∀ {l : Term}, TrL l → «literals?/1» l = .ok TrueT → «bad_all?/1» l = .ok FalseT
  | _, .nil, h => by simp [«bad_all?/1», FalseT]
  | _, .cons t rest ht hr, h => by
    simp only [«literals?/1»] at h
    have h1 : «literal?/1» t = .ok TrueT := by
      rcases spec_lit_total ht with h1 | h1
      · exact h1
      · rw [h1] at h; simp [Lynx.Except.andAlso, bind, Except.bind, FalseT, TrueT] at h
    have h2 : «literals?/1» rest = .ok TrueT := by
      rw [h1] at h
      rcases specs_lit_total hr with h2 | h2
      · exact h2
      · rw [h2] at h; simp [Lynx.Except.andAlso, bind, Except.bind, FalseT, TrueT] at h
    have := lit_not_bad ht h1
    simp [«bad_all?/1», this, lits_not_bad hr h2, Lynx.Except.orElse, bind, Except.bind, FalseT]
end


theorem top_of_sub {t : Term} (ht : Tr t) (h : «top/1» t = «sub/1» t) : ∃ r, «top/1» t = .ok r ∧ BadShape t r := by
  obtain ⟨r, hs, b⟩ := sub_bad ht
  exact ⟨r, by rw [h]; exact hs, b⟩

theorem top_bad : ∀ {t : Term}, Tr t → ∃ r, «top/1» t = .ok r ∧ BadShape t r
  | _, .ref a ha => top_of_sub (Tr.ref a ha) (by simp [«top/1»])
  | _, .rel a ha => top_of_sub (Tr.rel a ha) (by simp [«top/1»])
  | _, .lit v hv => top_of_sub (Tr.lit v hv) (by simp [«top/1»])
  | _, .date => top_of_sub Tr.date (by simp [«top/1»])
  | _, .unk => top_of_sub Tr.unk (by simp [«top/1»])
  | _, .exi e he => top_of_sub (Tr.exi e he) (by simp [«top/1»])
  | _, .par e he => top_of_sub (Tr.par e he) (by simp [«top/1»])
  | _, .neg e he => top_of_sub (Tr.neg e he) (by simp [«top/1»])
  | _, .call n args hn hargs => top_of_sub (Tr.call n args hn hargs) (by simp [«top/1»])
  | _, .fn args hargs => top_of_sub (Tr.fn args hargs) (by simp [«top/1»])
  | _, .cus e s he hs => top_of_sub (Tr.cus e s he hs) (by simp [«top/1»])
  | _, .lst es hes => top_of_sub (Tr.lst es hes) (by simp [«top/1»])
  | _, .bool o l r ho hl hr => by
    obtain ⟨rl, hsl, bl⟩ := top_bad hl
    obtain ⟨rr, hsr, br⟩ := top_bad hr
    have hb : «bad?/1» (Term.cons (A "bool") (Term.cons o (Term.cons l (Term.cons r Term.nil)))) =
        Lynx.Except.orElse («bad?/1» l) («bad?/1» r) true := by simp [«bad?/1»]
    have sl := bl.1
    rcases sl with ⟨x, rfl⟩ | ⟨w, n, rfl, hw⟩
    · have sr := br.1
      rcases sr with ⟨y, rfl⟩ | ⟨w, n, rfl, hw⟩
      · refine ⟨okT (Term.cons (A "bool") (Term.cons o (Term.cons x (Term.cons y Term.nil)))), by simp [«top/1», hsl, hsr], ?_⟩
        rw [BadShape, hb]
        exact bg_both_ok _ _ _ _ _ bl br ⟨x, rfl⟩ ⟨y, rfl⟩ ⟨_, rfl⟩
      · refine ⟨errT w n, by simp [«top/1», hsl, hsr], ?_⟩
        rw [BadShape, hb]
        exact bg_second_err _ _ _ _ bl br ⟨x, rfl⟩ ⟨_, _, rfl, hw⟩
    · refine ⟨errT w n, by simp [«top/1», hsl], ?_⟩
      rw [BadShape, hb]
      exact bg_first_err _ _ _ br bl ⟨_, _, rfl, hw⟩
  | _, .op mm l r hm hl hr => by
    by_cases hlr : ∃ a, l = RefTree a
    · obtain ⟨a, rfl⟩ := hlr
      by_cases hmem : mm = A "eq" ∨ mm = A "neq" ∨ mm = A "in"
      · rcases spec_lit_total hr with ht | hf
        · -- the rewrite is asked and accepts: the node is replaced
          have hbr := lit_not_bad hr ht
          have hbl : «bad?/1» (RefTree a) = .ok FalseT := by simp [«bad?/1», FalseT]
          have hb : «bad?/1» (Term.cons (A "op") (Term.cons mm (Term.cons (RefTree a) (Term.cons r Term.nil)))) = .ok FalseT := by
            simp only [«bad?/1»]
            simp [hbl, hbr, Lynx.Except.orElse, bind, Except.bind, FalseT]
          refine ⟨okT AskedOf, ?_, Or.inl ⟨_, rfl⟩, ?_, ?_⟩
          · rcases hmem with rfl | rfl | rfl <;> simp [«top/1», ht, Lynx.Term.isMember, Lynx.Except.guard]
          · intro h; rw [hb] at h; simp [TrueT, FalseT] at h
          · exact Or.inr hb
        · exact top_of_sub (Tr.op mm _ r hm hl hr) (by
            rcases hmem with rfl | rfl | rfl <;> simp [«top/1», hf, Lynx.Term.isMember, Lynx.Except.guard])
      · exact top_of_sub (Tr.op mm _ r hm hl hr) (by
          have : mm = A "gt" := by rcases hm with h | h | h | h <;> simp_all
          subst this
          simp [«top/1», Lynx.Term.isMember, Lynx.Except.guard])
    · exact top_of_sub (Tr.op mm l r hm hl hr) (top_nonref _ _ _ (fun a h => hlr ⟨a, h⟩))


theorem expected_err_shape (w n e : Term) (h : «expected/1» (errT w n) = .ok e) :
    ∃ bn, e = Term.tuple #[A "error", Term.tuple #[A "untranslatable", Term.tuple #[w, bn]]] := by
  simp only [«expected/1», errT] at h
  cases hb : «build/1» n with
  | error ex => simp [hb] at h
  | ok bn => simp [hb] at h; exact ⟨bn, h.symm⟩

theorem refused_of (w bn : Term) (hw : IsBinT w) :
    «refused?/1» (Term.tuple #[A "error", Term.tuple #[A "untranslatable", Term.tuple #[w, bn]]]) = .ok TrueT := by
  obtain ⟨b, pf, rfl⟩ := hw
  simp [«refused?/1», Erlang.erlang.«is_binary/1», TrueT, Term.true]

theorem filter_walk_never_drops_law (t : Term) (canonical_t : Canonical t)
    (requires : «filter_walk_never_drops:requires/1» t = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «filter_walk_never_drops:ensures/1» Erlang.program.fun_table depth t = .ok Term.true := by
  simp only [«filter_walk_never_drops:requires/1»] at requires
  obtain ⟨h1, h2⟩ := andAlso_true_b _ _ _ requires
  have htr := tree_of t h1
  obtain ⟨bt, hbt⟩ := build_ex htr
  refine ⟨3, fun depth hd => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, depth = m + 3 := ⟨depth - 3, by omega⟩
  -- the declining walk
  obtain ⟨r, hs, bs⟩ := sub_bad htr
  obtain ⟨w, n, rfl, hw⟩ := bs.2.1 h2
  obtain ⟨r1, e1, hr1, he1, hfw1⟩ := fw_good (DT (m + 3)) Lall bt HF DC t («sub/1» t) hbt (nil_good t htr hbt)
    (by
      obtain ⟨R, hR, g⟩ := sub_good m htr bt hbt
      exact ⟨R, by rw [translate_dc m htr bt hbt]; exact hR, g⟩)
  rw [hs] at hr1; cases hr1
  obtain ⟨bn1, rfl⟩ := expected_err_shape _ _ _ he1
  -- the accepting walk
  obtain ⟨r', hs', bs'⟩ := top_bad htr
  obtain ⟨w', n', rfl, hw'⟩ := bs'.2.1 h2
  obtain ⟨r2, e2, hr2, he2, hfw2⟩ := fw_good (DT (m + 3)) Lall bt HF AC t («top/1» t) hbt (nil_good_top t htr hbt)
    (top_good m htr bt hbt)
  rw [hs'] at hr2; cases hr2
  obtain ⟨bn2, rfl⟩ := expected_err_shape _ _ _ he2
  simp [Lynx.apply, «filter_walk_never_drops:ensures/1», lenses_eq, hbt, hfw1, hfw2,
    refused_of _ _ hw, refused_of _ _ hw', Lynx.Except.andAlso, bind, Except.bind, TrueT, Term.true]


-- --- F2: no façade reference survives ------------------------------------------------------------

theorem bf_hyd (e : Term) : «bare_free?/1» (hydT e) = .ok TrueT := by
  rw [«bare_free?/1».eq_def]
  simp [hydT, TrueT]

theorem bf_lit (v : Term) (hv : IsLitT v) : «bare_free?/1» v = .ok TrueT := by
  rw [«bare_free?/1».eq_def]
  rcases hv with ⟨s, rfl⟩ | ⟨i, rfl⟩ | ⟨b, pf, rfl⟩ <;>
  simp [Lynx.Term.getMapKeys, Lynx.Except.guard, Erlang.erlang.«is_list/1», TrueT]

theorem bf_asked : «bare_free?/1» (A "asked") = .ok TrueT := bf_lit _ (Or.inl ⟨_, rfl⟩)

theorem bf_date : «bare_free?/1» dateT = .ok TrueT := by
  rw [«bare_free?/1».eq_def]
  simp [dateT, Lynx.Term.getMapKeys, Lynx.Term.equalExact_eq_decide, Lynx.Except.guard, Erlang.erlang.«is_list/1», TrueT]

theorem bf_bool (o l r : Term) (hl : «bare_free?/1» l = .ok TrueT) (hr : «bare_free?/1» r = .ok TrueT) :
    «bare_free?/1» (boolT o l r) = .ok TrueT := by
  rw [«bare_free?/1».eq_def]
  simp [boolT, Lynx.Term.getMapKeys, Lynx.Term.equalExact_eq_decide, Lynx.Except.guard, hl, hr,
    Lynx.Except.andAlso, bind, Except.bind, TrueT]

theorem bf_not (e : Term) (h : «bare_free?/1» e = .ok TrueT) : «bare_free?/1» (notT e) = .ok TrueT := by
  rw [«bare_free?/1».eq_def]
  simp [notT, Lynx.Term.getMapKeys, Lynx.Term.equalExact_eq_decide, Lynx.Except.guard, h]

theorem bf_call (n args : Term) (h : «bare_free_all?/1» args = .ok TrueT) : «bare_free?/1» (callT n args) = .ok TrueT := by
  rw [«bare_free?/1».eq_def]
  simp [callT, Lynx.Term.getMapKeys, Lynx.Term.equalExact_eq_decide, Lynx.Except.guard, h]

theorem bf_fun (args : Term) (h : «bare_free_args?/1» args = .ok TrueT) : «bare_free?/1» (containsT args) = .ok TrueT := by
  rw [«bare_free?/1».eq_def]
  simp [containsT, Lynx.Term.getMapKeys, Lynx.Term.equalExact_eq_decide, Lynx.Except.guard, h]

theorem bf_custom (e s : Term) (he : «bare_free?/1» e = .ok TrueT) (hs : «bare_free?/1» s = .ok TrueT) :
    «bare_free?/1» (customT e s) = .ok TrueT := by
  rw [«bare_free?/1».eq_def]
  simp [customT, Lynx.Term.getMapKeys, Lynx.Term.equalExact_eq_decide, Lynx.Except.guard, he, hs,
    Lynx.Except.andAlso, bind, Except.bind, TrueT]

theorem bf_op (md sy : String) (hm : IsOpM md) (l r : Term) (hl : «bare_free?/1» l = .ok TrueT) (hr : «bare_free?/1» r = .ok TrueT) :
    «bare_free?/1» (opT md sy l r) = .ok TrueT := by
  rw [«bare_free?/1».eq_def]
  rcases hm with rfl | rfl | rfl | rfl <;>
  simp [opT, EqM, NeqM, InM, GtM, Lynx.Term.getMapKeys, Lynx.Term.equalExact_eq_decide, Lynx.Except.guard, hl, hr,
    Lynx.Except.andAlso, bind, Except.bind, TrueT]

theorem bfa_nil : «bare_free_all?/1» Term.nil = .ok TrueT := by
  rw [«bare_free_all?/1».eq_def]; simp [TrueT]

theorem bfa_cons (x y : Term) (hx : «bare_free?/1» x = .ok TrueT) (hy : «bare_free_all?/1» y = .ok TrueT) :
    «bare_free_all?/1» (Term.cons x y) = .ok TrueT := by
  rw [«bare_free_all?/1».eq_def]; simp [hx, hy, Lynx.Except.andAlso, bind, Except.bind, TrueT]

theorem bf_nil : «bare_free?/1» Term.nil = .ok TrueT := by
  rw [«bare_free?/1».eq_def]
  simp [Lynx.Term.getMapKeys, Lynx.Except.guard, Erlang.erlang.«is_list/1», bfa_nil, TrueT]

theorem bf_cons (x y : Term) (hx : «bare_free?/1» x = .ok TrueT) (hy : «bare_free_all?/1» y = .ok TrueT) :
    «bare_free?/1» (Term.cons x y) = .ok TrueT := by
  rw [«bare_free?/1».eq_def]
  simp [Lynx.Term.getMapKeys, Lynx.Except.guard, Erlang.erlang.«is_list/1», bfa_cons _ _ hx hy, TrueT]

theorem bfg_nil : «bare_free_args?/1» Term.nil = .ok TrueT := by
  rw [«bare_free_args?/1».eq_def]; simp [TrueT]

theorem bfg_kv (k x y : Term) (hx : «bare_free?/1» x = .ok TrueT) (hy : «bare_free_args?/1» y = .ok TrueT) :
    «bare_free_args?/1» (Term.cons (Term.tuple #[k, x]) y) = .ok TrueT := by
  rw [«bare_free_args?/1».eq_def]; simp [hx, hy, Lynx.Except.andAlso, bind, Except.bind, TrueT]

theorem bfg_plain (x y : Term) (hn : NotKv x) (hx : «bare_free?/1» x = .ok TrueT) (hy : «bare_free_args?/1» y = .ok TrueT) :
    «bare_free_args?/1» (Term.cons x y) = .ok TrueT := by
  rw [«bare_free_args?/1».eq_def]
  split
  all_goals first
    | (simp_all; done)
    | (exfalso; rename_i k z rest heq; simp at heq; exact hn _ _ heq.1)
    | (simp [hx, hy, Lynx.Except.andAlso, bind, Except.bind, TrueT]; done)


-- --- F3: the skeleton is kept ---------------------------------------------------------------------

abbrev RefLeaf : Term := A "reference"

theorem sk_hyd (e : Term) : «skeleton/1» (hydT e) = .ok RefLeaf := by
  rw [«skeleton/1».eq_def]
  simp [hydT]

theorem sk_ref (a p : Term) : «skeleton/1» (refT a p) = .ok RefLeaf := by
  rw [«skeleton/1».eq_def]
  simp [refT, Lynx.Term.getMapKeys, Lynx.Term.equalExact_eq_decide, Lynx.Except.guard]

theorem sk_lit (v : Term) (hv : IsLitT v) : «skeleton/1» v = .ok v := by
  rw [«skeleton/1».eq_def]
  rcases hv with ⟨s, rfl⟩ | ⟨i, rfl⟩ | ⟨b, pf, rfl⟩ <;>
  simp [Lynx.Term.getMapKeys, Lynx.Except.guard, Erlang.erlang.«is_list/1»]

theorem sk_date : «skeleton/1» dateT = .ok dateT := by
  rw [«skeleton/1».eq_def]
  simp [dateT, Lynx.Term.getMapKeys, Lynx.Term.equalExact_eq_decide, Lynx.Except.guard, Erlang.erlang.«is_list/1»]

theorem sk_bool (o l r sl sr : Term) (hl : «skeleton/1» l = .ok sl) (hr : «skeleton/1» r = .ok sr) :
    «skeleton/1» (boolT o l r) = .ok (Term.tuple #[A "bool", o, sl, sr]) := by
  rw [«skeleton/1».eq_def]
  simp [boolT, Lynx.Term.getMapKeys, Lynx.Term.equalExact_eq_decide, Lynx.Except.guard, hl, hr]

theorem sk_not (e se : Term) (h : «skeleton/1» e = .ok se) :
    «skeleton/1» (notT e) = .ok (Term.tuple #[A "not", se]) := by
  rw [«skeleton/1».eq_def]
  simp [notT, Lynx.Term.getMapKeys, Lynx.Term.equalExact_eq_decide, Lynx.Except.guard, h]

theorem sk_call (n args sa : Term) (h : «skeleton_all/1» args = .ok sa) :
    «skeleton/1» (callT n args) = .ok (Term.tuple #[A "call", n, sa]) := by
  rw [«skeleton/1».eq_def]
  simp [callT, Lynx.Term.getMapKeys, Lynx.Term.equalExact_eq_decide, Lynx.Except.guard, h]

theorem sk_fun (args sa : Term) (h : «skeleton_args/1» args = .ok sa) :
    «skeleton/1» (containsT args) = .ok (Term.tuple #[A "fun", sa]) := by
  rw [«skeleton/1».eq_def]
  simp [containsT, Lynx.Term.getMapKeys, Lynx.Term.equalExact_eq_decide, Lynx.Except.guard, h]

theorem sk_custom (e s se ss : Term) (he : «skeleton/1» e = .ok se) (hs : «skeleton/1» s = .ok ss) :
    «skeleton/1» (customT e s) = .ok (Term.tuple #[A "custom", se, ss]) := by
  rw [«skeleton/1».eq_def]
  simp [customT, Lynx.Term.getMapKeys, Lynx.Term.equalExact_eq_decide, Lynx.Except.guard, he, hs]

theorem sk_op (md sy : String) (hm : IsOpM md) (l r sl sr : Term) (hl : «skeleton/1» l = .ok sl) (hr : «skeleton/1» r = .ok sr) :
    «skeleton/1» (opT md sy l r) = .ok (Term.tuple #[A (if md = EqM then "eq" else if md = NeqM then "neq" else if md = InM then "in" else "gt"), sl, sr]) := by
  rw [«skeleton/1».eq_def]
  rcases hm with rfl | rfl | rfl | rfl <;>
  simp [opT, EqM, NeqM, InM, GtM, Lynx.Term.getMapKeys, Lynx.Term.equalExact_eq_decide, Lynx.Except.guard, hl, hr]


theorem ska_nil : «skeleton_all/1» Term.nil = .ok Term.nil := by
  rw [«skeleton_all/1».eq_def]; simp

theorem ska_cons (x y sx sy : Term) (hx : «skeleton/1» x = .ok sx) (hy : «skeleton_all/1» y = .ok sy) :
    «skeleton_all/1» (Term.cons x y) = .ok (Term.cons sx sy) := by
  rw [«skeleton_all/1».eq_def]; simp [hx, hy]

theorem sk_nil : «skeleton/1» Term.nil = .ok Term.nil := by
  rw [«skeleton/1».eq_def]
  simp [Lynx.Term.getMapKeys, Lynx.Except.guard, Erlang.erlang.«is_list/1», ska_nil]

theorem sk_cons (x y sx sy : Term) (hx : «skeleton/1» x = .ok sx) (hy : «skeleton_all/1» y = .ok sy) :
    «skeleton/1» (Term.cons x y) = .ok (Term.cons sx sy) := by
  rw [«skeleton/1».eq_def]
  simp [Lynx.Term.getMapKeys, Lynx.Except.guard, Erlang.erlang.«is_list/1», ska_cons _ _ _ _ hx hy]

theorem skg_nil : «skeleton_args/1» Term.nil = .ok Term.nil := by
  rw [«skeleton_args/1».eq_def]; simp

theorem skg_kv (k x y sx sy : Term) (hx : «skeleton/1» x = .ok sx) (hy : «skeleton_args/1» y = .ok sy) :
    «skeleton_args/1» (Term.cons (Term.tuple #[k, x]) y) = .ok (Term.cons (Term.tuple #[k, sx]) sy) := by
  rw [«skeleton_args/1».eq_def]; simp [hx, hy]

theorem skg_plain (x y sx sy : Term) (hn : NotKv x) (hx : «skeleton/1» x = .ok sx) (hy : «skeleton_args/1» y = .ok sy) :
    «skeleton_args/1» (Term.cons x y) = .ok (Term.cons sx sy) := by
  rw [«skeleton_args/1».eq_def]
  split
  all_goals first
    | (simp_all; done)
    | (exfalso; rename_i k z rest heq; simp at heq; exact hn _ _ heq.1)
    | (simp [hx, hy]; done)


def OkProps (bt bo : Term) : Prop :=
  «bare_free?/1» bo = .ok TrueT ∧ NotKv bo ∧ ∃ sk, «skeleton/1» bo = .ok sk ∧ «skeleton/1» bt = .ok sk
def OkPropsL (bt bo : Term) : Prop :=
  «bare_free_all?/1» bo = .ok TrueT ∧ ∃ sk, «skeleton_all/1» bo = .ok sk ∧ «skeleton_all/1» bt = .ok sk
def OkPropsA (bt bo : Term) : Prop :=
  «bare_free_args?/1» bo = .ok TrueT ∧ ∃ sk, «skeleton_args/1» bo = .ok sk ∧ «skeleton_args/1» bt = .ok sk

theorem errT_ne_okT (w n x : Term) : errT w n ≠ okT x := by simp [errT, okT]

-- an ok answer of `substitute` for a leaf of the lens table
theorem ref_props (m : Nat) (s : String) (bo : Term)
    (h : Translate.«substitute/3» (DT (m + 3)) Lall (refT (A s) Term.nil) HF = .ok (okT bo)) :
    OkProps (refT (A s) Term.nil) bo := by
  by_cases h1 : s = "a"
  · subst h1; rw [sb_ref_a] at h; have := ok_inj h; simp [okT] at this; subst this
    exact ⟨bf_hyd _, by intro k v e; simp [hydT] at e, _, sk_hyd _, sk_ref _ _⟩
  by_cases h2 : s = "b"
  · subst h2; rw [sb_ref_b] at h; exact absurd (ok_inj h) (errT_ne_okT _ _ _)
  by_cases h3 : s = "d"
  · subst h3; rw [sb_ref_d] at h; exact absurd (ok_inj h) (errT_ne_okT _ _ _)
  by_cases h4 : s = "e"
  · subst h4; rw [sb_ref_e] at h; have := ok_inj h; simp [okT] at this; subst this
    exact ⟨bf_hyd _, by intro k v e; simp [hydT] at e, _, sk_hyd _, sk_ref _ _⟩
  · rw [sb_ref_x _ _ s h1 h2 h3 h4] at h; exact absurd (ok_inj h) (errT_ne_okT _ _ _)


theorem sk_cons_eq (x y : Term) : «skeleton/1» (Term.cons x y) = «skeleton_all/1» (Term.cons x y) := by
  rw [«skeleton/1».eq_def]
  simp [Lynx.Term.getMapKeys, Lynx.Except.guard, Erlang.erlang.«is_list/1»]

theorem sk_nil_eq : «skeleton/1» Term.nil = «skeleton_all/1» Term.nil := by
  rw [«skeleton/1».eq_def]
  simp [Lynx.Term.getMapKeys, Lynx.Except.guard, Erlang.erlang.«is_list/1»]

theorem bf_cons_eq (x y : Term) : «bare_free?/1» (Term.cons x y) = «bare_free_all?/1» (Term.cons x y) := by
  rw [«bare_free?/1».eq_def]
  simp [Lynx.Term.getMapKeys, Lynx.Except.guard, Erlang.erlang.«is_list/1»]

theorem bf_nil_eq : «bare_free?/1» Term.nil = «bare_free_all?/1» Term.nil := by
  rw [«bare_free?/1».eq_def]
  simp [Lynx.Term.getMapKeys, Lynx.Except.guard, Erlang.erlang.«is_list/1»]

theorem sk_list (l sk : Term) (hl : l = Term.nil ∨ ∃ x y, l = Term.cons x y) (h : «skeleton_all/1» l = .ok sk) :
    «skeleton/1» l = .ok sk := by
  rcases hl with rfl | ⟨x, y, rfl⟩
  · rw [sk_nil_eq]; exact h
  · rw [sk_cons_eq]; exact h

theorem bf_list (l : Term) (hl : l = Term.nil ∨ ∃ x y, l = Term.cons x y) (h : «bare_free_all?/1» l = .ok TrueT) :
    «bare_free?/1» l = .ok TrueT := by
  rcases hl with rfl | ⟨x, y, rfl⟩
  · rw [bf_nil_eq]; exact h
  · rw [bf_cons_eq]; exact h

theorem nk_map (l : List (Term × Term)) : NotKv (Term.map l) := by intro k v e; simp at e
theorem nk_lit (v : Term) (hv : IsLitT v) : NotKv v := by
  intro k x e; subst e; rcases hv with ⟨s, h⟩ | ⟨i, h⟩ | ⟨b, pf, h⟩ <;> simp at h
theorem nk_nil : NotKv Term.nil := by intro k v e; simp at e
theorem nk_cons (x y : Term) : NotKv (Term.cons x y) := by intro k v e; simp at e

mutual
theorem sub_props (m : Nat) : ∀ {t : Term}, Tr t → ∀ bt, «build/1» t = .ok bt → ∀ bo,
    Translate.«substitute/3» (DT (m + 3)) Lall bt HF = .ok (okT bo) → OkProps bt bo
  | _, .ref a ha, bt, hb, bo, h => by
    obtain ⟨s, rfl⟩ := ha
    rw [build_ref_eq] at hb; cases hb
    exact ref_props m s bo h
  | _, .rel a ha, bt, hb, bo, h => by
    rw [build_rel_eq] at hb; cases hb; rw [sb_rel] at h; exact absurd (ok_inj h) (errT_ne_okT _ _ _)
  | _, .lit v hv, bt, hb, bo, h => by
    rw [build_lit_eq] at hb; cases hb; rw [sb_lit _ _ _ _ hv] at h
    have := ok_inj h; simp [okT] at this; subst this
    exact ⟨bf_lit _ hv, nk_lit _ hv, _, sk_lit _ hv, sk_lit _ hv⟩
  | _, .date, bt, hb, bo, h => by
    rw [build_date_eq] at hb; cases hb; rw [sb_date] at h
    have := ok_inj h; simp [okT] at this; subst this
    exact ⟨bf_date, nk_map _, _, sk_date, sk_date⟩
  | _, .unk, bt, hb, bo, h => by
    rw [build_unk_eq] at hb; cases hb; rw [sb_unk] at h; exact absurd (ok_inj h) (errT_ne_okT _ _ _)
  | _, .exi e he, bt, hb, bo, h => by
    obtain ⟨be, hbe⟩ := build_ex he
    rw [build_exists_eq _ _ hbe] at hb; cases hb; rw [sb_exists] at h; exact absurd (ok_inj h) (errT_ne_okT _ _ _)
  | _, .par e he, bt, hb, bo, h => by
    obtain ⟨be, hbe⟩ := build_ex he
    rw [build_parent_eq _ _ hbe] at hb; cases hb; rw [sb_parent] at h; exact absurd (ok_inj h) (errT_ne_okT _ _ _)
  | _, .bool o l r ho hl hr, bt, hb, bo, h => by
    obtain ⟨bl, hbl⟩ := build_ex hl
    obtain ⟨br, hbr⟩ := build_ex hr
    rw [build_bool_eq _ _ _ _ _ hbl hbr] at hb; cases hb
    obtain ⟨Rl, hRl, rl, hsl, gl⟩ := sub_good m hl bl hbl
    obtain ⟨Rr, hRr, rr, hsr, gr⟩ := sub_good m hr br hbr
    rcases gl with ⟨ol, bol, rfl, hnl, hbol, rfl⟩ | ⟨w, n, bn, rfl, hbn, rfl⟩
    · rcases gr with ⟨or_, bor, rfl, hnr, hbor, rfl⟩ | ⟨w, n, bn, rfl, hbn, rfl⟩
      · rw [sb_bool_ok _ _ _ _ _ _ _ _ hRl hRr] at h
        have := ok_inj h; simp [okT] at this; subst this
        obtain ⟨hf1, _, s1, hs1, hs1'⟩ := sub_props m hl bl hbl bol hRl
        obtain ⟨hf2, _, s2, hs2, hs2'⟩ := sub_props m hr br hbr bor hRr
        exact ⟨bf_bool _ _ _ hf1 hf2, nk_map _, _, sk_bool _ _ _ _ _ hs1 hs2, sk_bool _ _ _ _ _ hs1' hs2'⟩
      · rw [sb_bool_e2 _ _ _ _ _ _ _ _ _ hRl hRr] at h; exact absurd (ok_inj h) (errT_ne_okT _ _ _)
    · rw [sb_bool_e1 _ _ _ _ _ _ _ _ hRl] at h; exact absurd (ok_inj h) (errT_ne_okT _ _ _)
  | _, .neg e he, bt, hb, bo, h => by
    obtain ⟨be, hbe⟩ := build_ex he
    rw [build_not_eq _ _ hbe] at hb; cases hb
    obtain ⟨Re, hRe, re, hse, ge⟩ := sub_good m he be hbe
    rcases ge with ⟨oe, boe, rfl, hne, hboe, rfl⟩ | ⟨w, n, bn, rfl, hbn, rfl⟩
    · rw [sb_not_ok _ _ _ _ _ hRe] at h
      have := ok_inj h; simp [okT] at this; subst this
      obtain ⟨hf1, _, s1, hs1, hs1'⟩ := sub_props m he be hbe boe hRe
      exact ⟨bf_not _ hf1, nk_map _, _, sk_not _ _ hs1, sk_not _ _ hs1'⟩
    · rw [sb_not_e _ _ _ _ _ _ hRe] at h; exact absurd (ok_inj h) (errT_ne_okT _ _ _)
  | _, .op mm l r hm hl hr, bt, hb, bo, h => by
    obtain ⟨bl, hbl⟩ := build_ex hl
    obtain ⟨br, hbr⟩ := build_ex hr
    rw [build_op_eq _ _ _ _ _ hm hbl hbr] at hb; cases hb
    have hmod := opMod_ok _ hm
    obtain ⟨Rl, hRl, rl, hsl, gl⟩ := sub_good m hl bl hbl
    obtain ⟨Rr, hRr, rr, hsr, gr⟩ := sub_good m hr br hbr
    rcases gl with ⟨ol, bol, rfl, hnl, hbol, rfl⟩ | ⟨w, n, bn, rfl, hbn, rfl⟩
    · rcases gr with ⟨or_, bor, rfl, hnr, hbor, rfl⟩ | ⟨w, n, bn, rfl, hbn, rfl⟩
      · rw [sb_op_ok _ _ _ _ _ _ _ _ _ hmod hRl hRr] at h
        have := ok_inj h; simp [okT] at this; subst this
        obtain ⟨hf1, _, s1, hs1, hs1'⟩ := sub_props m hl bl hbl bol hRl
        obtain ⟨hf2, _, s2, hs2, hs2'⟩ := sub_props m hr br hbr bor hRr
        exact ⟨bf_op _ _ hmod _ _ hf1 hf2, nk_map _, _, sk_op _ _ hmod _ _ _ _ hs1 hs2, sk_op _ _ hmod _ _ _ _ hs1' hs2'⟩
      · rw [sb_op_e2 _ _ _ _ _ _ _ _ _ _ hmod hRl hRr] at h; exact absurd (ok_inj h) (errT_ne_okT _ _ _)
    · rw [sb_op_e1 _ _ _ _ _ _ _ _ _ hmod hRl] at h; exact absurd (ok_inj h) (errT_ne_okT _ _ _)
  | _, .cus e s he hs', bt, hb, bo, h => by
    obtain ⟨be, hbe⟩ := build_ex he
    obtain ⟨bs, hbs⟩ := build_ex hs'
    rw [build_custom_eq _ _ _ _ hbe hbs] at hb; cases hb
    obtain ⟨Re, hRe, re, hse, ge⟩ := sub_good m he be hbe
    obtain ⟨Rs, hRs, rs, hss, gs⟩ := sub_good m hs' bs hbs
    rcases ge with ⟨oe, boe, rfl, hne, hboe, rfl⟩ | ⟨w, n, bn, rfl, hbn, rfl⟩
    · rcases gs with ⟨os, bos, rfl, hns, hbos, rfl⟩ | ⟨w, n, bn, rfl, hbn, rfl⟩
      · rw [sb_custom_ok _ _ _ _ _ _ _ hRe hRs] at h
        have := ok_inj h; simp [okT] at this; subst this
        obtain ⟨hf1, _, s1, hs1, hs1'⟩ := sub_props m he be hbe boe hRe
        obtain ⟨hf2, _, s2, hs2, hs2'⟩ := sub_props m hs' bs hbs bos hRs
        exact ⟨bf_custom _ _ hf1 hf2, nk_map _, _, sk_custom _ _ _ _ hs1 hs2, sk_custom _ _ _ _ hs1' hs2'⟩
      · rw [sb_custom_e2 _ _ _ _ _ _ _ _ hRe hRs] at h; exact absurd (ok_inj h) (errT_ne_okT _ _ _)
    · rw [sb_custom_e1 _ _ _ _ _ _ _ hRe] at h; exact absurd (ok_inj h) (errT_ne_okT _ _ _)
  | _, .call n args hn hargs, bt, hb, bo, h => by
    obtain ⟨bs, hbs⟩ := build_all_ex hargs
    rw [build_call_eq _ _ _ hbs] at hb; cases hb
    obtain ⟨R, hR, r, hs, g⟩ := suball_good m hargs bs hbs
    rcases g with ⟨o, bo', rfl, hbo, rfl⟩ | ⟨w, nd, bn, rfl, hbn, rfl⟩
    · rw [sb_call_ok _ _ _ _ _ _ hR] at h
      have := ok_inj h; simp [okT] at this; subst this
      obtain ⟨⟨hf, sk, hs1, hs1'⟩, _⟩ := suball_props m hargs bs hbs bo' hR
      exact ⟨bf_call _ _ hf, nk_map _, _, sk_call _ _ _ hs1, sk_call _ _ _ hs1'⟩
    · rw [sb_call_e _ _ _ _ _ _ _ hR] at h; exact absurd (ok_inj h) (errT_ne_okT _ _ _)
  | _, .fn args hargs, bt, hb, bo, h => by
    obtain ⟨bs, hbs⟩ := build_args_ex hargs
    rw [build_fun_eq _ _ hbs] at hb; cases hb
    obtain ⟨R, hR, r, hs, g⟩ := subargs_good m hargs bs hbs
    rcases g with ⟨o, bo', rfl, hbo, rfl⟩ | ⟨w, nd, bn, rfl, hbn, rfl⟩
    · rw [sb_fun_ok _ _ _ _ _ hR] at h
      have := ok_inj h; simp [okT] at this; subst this
      obtain ⟨hf, sk, hs1, hs1'⟩ := subargs_props m hargs bs hbs bo' hR
      exact ⟨bf_fun _ hf, nk_map _, _, sk_fun _ _ hs1, sk_fun _ _ hs1'⟩
    · rw [sb_fun_e _ _ _ _ _ _ hR] at h; exact absurd (ok_inj h) (errT_ne_okT _ _ _)
  | _, .lst es hes, bt, hb, bo, h => by
    obtain ⟨bs, hbs⟩ := build_all_ex hes
    have e : bt = bs := by rw [build_list_eq _ _ hbs] at hb; exact (ok_inj hb).symm
    rw [e] at h ⊢
    have hsh : Translate.«substitute/3» (DT (m + 3)) Lall bs HF = Translate.«substitute_all/3» (DT (m + 3)) Lall bs HF := by
      rcases build_all_shape hes hbs with h1 | ⟨x, y, h1⟩
      · rw [h1]; exact sb_nil _ _ _
      · rw [h1]; exact sb_cons _ _ _ _ _
    rw [hsh] at h
    obtain ⟨⟨hf, sk, hs1, hs1'⟩, hsh2⟩ := suball_props m hes bs hbs bo h
    have hb' := build_all_shape hes hbs
    refine ⟨bf_list _ hsh2 hf, ?_, _, sk_list _ _ hsh2 hs1, sk_list _ _ hb' hs1'⟩
    rcases hsh2 with rfl | ⟨x, y, rfl⟩
    · exact nk_nil
    · exact nk_cons _ _
theorem suball_props (m : Nat) : ∀ {l : Term}, TrL l → ∀ bl, «build_all/1» l = .ok bl → ∀ bo,
    Translate.«substitute_all/3» (DT (m + 3)) Lall bl HF = .ok (okT bo) →
      OkPropsL bl bo ∧ (bo = Term.nil ∨ ∃ x y, bo = Term.cons x y)
  | _, .nil, bl, hb, bo, h => by
    rw [build_all_nil] at hb; cases hb; rw [sa_nil] at h
    have := ok_inj h; simp [okT] at this; subst this
    exact ⟨⟨bfa_nil, _, ska_nil, ska_nil⟩, Or.inl rfl⟩
  | _, .cons t rest ht hrest, bl, hb, bo, h => by
    obtain ⟨bt, hbt⟩ := build_ex ht
    obtain ⟨br, hbr⟩ := build_all_ex hrest
    rw [build_all_cons _ _ _ _ hbt hbr] at hb; cases hb
    obtain ⟨Rt, hRt, rt, hst, gt⟩ := sub_good m ht bt hbt
    obtain ⟨Rr, hRr, rr, hsr, gr⟩ := suball_good m hrest br hbr
    rcases gt with ⟨ot, bot, rfl, hnt, hbot, rfl⟩ | ⟨w, n, bn, rfl, hbn, rfl⟩
    · rcases gr with ⟨or_, bor, rfl, hbor, rfl⟩ | ⟨w, n, bn, rfl, hbn, rfl⟩
      · rw [sa_ok _ _ _ _ _ _ _ hRt hRr] at h
        have := ok_inj h; simp [okT] at this; subst this
        obtain ⟨hf1, _, s1, hs1, hs1'⟩ := sub_props m ht bt hbt bot hRt
        obtain ⟨⟨hf2, s2, hs2, hs2'⟩, _⟩ := suball_props m hrest br hbr bor hRr
        exact ⟨⟨bfa_cons _ _ hf1 hf2, _, ska_cons _ _ _ _ hs1 hs2, ska_cons _ _ _ _ hs1' hs2'⟩, Or.inr ⟨_, _, rfl⟩⟩
      · rw [sa_e2 _ _ _ _ _ _ _ _ hRt hRr] at h; exact absurd (ok_inj h) (errT_ne_okT _ _ _)
    · rw [sa_e1 _ _ _ _ _ _ _ hRt] at h; exact absurd (ok_inj h) (errT_ne_okT _ _ _)
theorem subargs_props (m : Nat) : ∀ {l : Term}, TrA l → ∀ bl, «build_args/1» l = .ok bl → ∀ bo,
    Translate.«substitute_arguments/3» (DT (m + 3)) Lall bl HF = .ok (okT bo) → OkPropsA bl bo
  | _, .nil, bl, hb, bo, h => by
    rw [build_args_nil] at hb; cases hb; rw [sg_nil] at h
    have := ok_inj h; simp [okT] at this; subst this
    exact ⟨bfg_nil, _, skg_nil, skg_nil⟩
  | _, .kv k t rest hk ht hrest, bl, hb, bo, h => by
    obtain ⟨bt, hbt⟩ := build_ex ht
    obtain ⟨br, hbr⟩ := build_args_ex hrest
    rw [build_args_kv _ _ _ _ _ hbt hbr] at hb; cases hb
    obtain ⟨Rt, hRt, rt, hst, gt⟩ := sub_good m ht bt hbt
    obtain ⟨Rr, hRr, rr, hsr, gr⟩ := subargs_good m hrest br hbr
    rcases gt with ⟨ot, bot, rfl, hnt, hbot, rfl⟩ | ⟨w, n, bn, rfl, hbn, rfl⟩
    · rcases gr with ⟨or_, bor, rfl, hbor, rfl⟩ | ⟨w, n, bn, rfl, hbn, rfl⟩
      · rw [sg_kv_ok _ _ _ _ _ _ _ _ hk hRt hRr] at h
        have := ok_inj h; simp [okT] at this; subst this
        obtain ⟨hf1, _, s1, hs1, hs1'⟩ := sub_props m ht bt hbt bot hRt
        obtain ⟨hf2, s2, hs2, hs2'⟩ := subargs_props m hrest br hbr bor hRr
        exact ⟨bfg_kv _ _ _ hf1 hf2, _, skg_kv _ _ _ _ _ hs1 hs2, skg_kv _ _ _ _ _ hs1' hs2'⟩
      · rw [sg_kv_e2 _ _ _ _ _ _ _ _ _ hk hRt hRr] at h; exact absurd (ok_inj h) (errT_ne_okT _ _ _)
    · rw [sg_kv_e1 _ _ _ _ _ _ _ _ hk hRt] at h; exact absurd (ok_inj h) (errT_ne_okT _ _ _)
  | _, .plain t rest ht hrest, bl, hb, bo, h => by
    obtain ⟨bt, hbt⟩ := build_ex ht
    obtain ⟨br, hbr⟩ := build_args_ex hrest
    rw [build_args_plain _ _ _ _ (tr_not_kv ht) hbt hbr] at hb; cases hb
    have hn := build_not_tuple ht hbt
    obtain ⟨Rt, hRt, rt, hst, gt⟩ := sub_good m ht bt hbt
    obtain ⟨Rr, hRr, rr, hsr, gr⟩ := subargs_good m hrest br hbr
    rcases gt with ⟨ot, bot, rfl, hnt, hbot, rfl⟩ | ⟨w, n, bn, rfl, hbn, rfl⟩
    · rcases gr with ⟨or_, bor, rfl, hbor, rfl⟩ | ⟨w, n, bn, rfl, hbn, rfl⟩
      · rw [sg_plain_ok _ _ _ _ _ _ _ hn hRt hRr] at h
        have := ok_inj h; simp [okT] at this; subst this
        obtain ⟨hf1, hnk, s1, hs1, hs1'⟩ := sub_props m ht bt hbt bot hRt
        obtain ⟨hf2, s2, hs2, hs2'⟩ := subargs_props m hrest br hbr bor hRr
        exact ⟨bfg_plain _ _ hnk hf1 hf2, _, skg_plain _ _ _ _ hnk hs1 hs2, skg_plain _ _ _ _ hn hs1' hs2'⟩
      · rw [sg_plain_e2 _ _ _ _ _ _ _ _ hn hRt hRr] at h; exact absurd (ok_inj h) (errT_ne_okT _ _ _)
    · rw [sg_plain_e1 _ _ _ _ _ _ _ hn hRt] at h; exact absurd (ok_inj h) (errT_ne_okT _ _ _)
end


theorem top_bf_other (m : Nat) {t : Term} (ht : Tr t) (bt : Term) (hb : «build/1» t = .ok bt) (bo : Term)
    (htr : Translate.«translate/4» (DT (m + 3)) Lall bt HF AC = Translate.«substitute/3» (DT (m + 3)) Lall bt HF)
    (h : Translate.«translate/4» (DT (m + 3)) Lall bt HF AC = .ok (okT bo)) :
    «bare_free?/1» bo = .ok TrueT := by
  rw [htr] at h
  exact (sub_props m ht bt hb bo h).1

theorem top_bf (m : Nat) : ∀ {t : Term}, Tr t → ∀ bt, «build/1» t = .ok bt → ∀ bo,
    Translate.«translate/4» (DT (m + 3)) Lall bt HF AC = .ok (okT bo) → «bare_free?/1» bo = .ok TrueT
  | _, .ref a ha, bt, hb, bo, h => by
    rw [build_ref_eq] at hb; cases hb
    exact top_bf_other m (Tr.ref a ha) _ (build_ref_eq _) bo (tr_ref _ _ _ _ _ _) h
  | _, .rel a ha, bt, hb, bo, h => by
    rw [build_rel_eq] at hb; cases hb
    exact top_bf_other m (Tr.rel a ha) _ (build_rel_eq _) bo (tr_ref _ _ _ _ _ _) h
  | _, .lit v hv, bt, hb, bo, h => by
    rw [build_lit_eq] at hb; cases hb
    exact top_bf_other m (Tr.lit v hv) _ (build_lit_eq _) bo (tr_lit _ _ _ _ _ hv) h
  | _, .date, bt, hb, bo, h => by
    rw [build_date_eq] at hb; cases hb
    exact top_bf_other m Tr.date _ build_date_eq bo (tr_date _ _ _ _) h
  | _, .unk, bt, hb, bo, h => by
    rw [build_unk_eq] at hb; cases hb
    exact top_bf_other m Tr.unk _ build_unk_eq bo (tr_unk _ _ _ _) h
  | _, .exi e he, bt, hb, bo, h => by
    obtain ⟨be, hbe⟩ := build_ex he
    rw [build_exists_eq _ _ hbe] at hb; cases hb
    exact top_bf_other m (Tr.exi e he) _ (build_exists_eq _ _ hbe) bo (tr_exists _ _ _ _ _) h
  | _, .par e he, bt, hb, bo, h => by
    obtain ⟨be, hbe⟩ := build_ex he
    rw [build_parent_eq _ _ hbe] at hb; cases hb
    exact top_bf_other m (Tr.par e he) _ (build_parent_eq _ _ hbe) bo (tr_parent _ _ _ _ _) h
  | _, .neg e he, bt, hb, bo, h => by
    obtain ⟨be, hbe⟩ := build_ex he
    rw [build_not_eq _ _ hbe] at hb; cases hb
    exact top_bf_other m (Tr.neg e he) _ (build_not_eq _ _ hbe) bo (tr_not _ _ _ _ _) h
  | _, .call n args hn hargs, bt, hb, bo, h => by
    obtain ⟨bs, hbs⟩ := build_all_ex hargs
    rw [build_call_eq _ _ _ hbs] at hb; cases hb
    exact top_bf_other m (Tr.call n args hn hargs) _ (build_call_eq _ _ _ hbs) bo (tr_call _ _ _ _ _ _) h
  | _, .fn args hargs, bt, hb, bo, h => by
    obtain ⟨bs, hbs⟩ := build_args_ex hargs
    rw [build_fun_eq _ _ hbs] at hb; cases hb
    exact top_bf_other m (Tr.fn args hargs) _ (build_fun_eq _ _ hbs) bo (tr_fun _ _ _ _ _) h
  | _, .cus e s he hs', bt, hb, bo, h => by
    obtain ⟨be, hbe⟩ := build_ex he
    obtain ⟨bs, hbs⟩ := build_ex hs'
    rw [build_custom_eq _ _ _ _ hbe hbs] at hb; cases hb
    exact top_bf_other m (Tr.cus e s he hs') _ (build_custom_eq _ _ _ _ hbe hbs) bo (tr_custom _ _ _ _ _ _) h
  | _, .lst es hes, bt, hb, bo, h => by
    obtain ⟨bs, hbs⟩ := build_all_ex hes
    have e : bt = bs := by rw [build_list_eq _ _ hbs] at hb; exact (ok_inj hb).symm
    rw [e] at h
    have htr : Translate.«translate/4» (DT (m + 3)) Lall bs HF AC = Translate.«substitute/3» (DT (m + 3)) Lall bs HF := by
      rcases build_all_shape hes hbs with h1 | ⟨x, y, h1⟩
      · rw [h1]; exact tr_nil _ _ _ _
      · rw [h1]; exact tr_cons _ _ _ _ _ _
    exact top_bf_other m (Tr.lst es hes) bs (build_list_eq _ _ hbs) bo htr h
  | _, .bool o l r ho hl hr, bt, hb, bo, h => by
    obtain ⟨bl, hbl⟩ := build_ex hl
    obtain ⟨br, hbr⟩ := build_ex hr
    rw [build_bool_eq _ _ _ _ _ hbl hbr] at hb; cases hb
    obtain ⟨Rl, hRl, rl, hsl, gl⟩ := top_good m hl bl hbl
    obtain ⟨Rr, hRr, rr, hsr, gr⟩ := top_good m hr br hbr
    rcases gl with ⟨ol, bol, rfl, hnl, hbol, rfl⟩ | ⟨w, n, bn, rfl, hbn, rfl⟩
    · rcases gr with ⟨or_, bor, rfl, hnr, hbor, rfl⟩ | ⟨w, n, bn, rfl, hbn, rfl⟩
      · rw [trb_ok _ _ _ _ _ _ _ _ _ ho hRl hRr] at h
        have := ok_inj h; simp [okT] at this; subst this
        exact bf_bool _ _ _ (top_bf m hl bl hbl bol hRl) (top_bf m hr br hbr bor hRr)
      · rw [trb_e2 _ _ _ _ _ _ _ _ _ _ ho hRl hRr] at h; exact absurd (ok_inj h) (errT_ne_okT _ _ _)
    · rw [trb_e1 _ _ _ _ _ _ _ _ _ ho hRl] at h; exact absurd (ok_inj h) (errT_ne_okT _ _ _)
  | _, .op mm l r hm hl hr, bt, hb, bo, h => by
    obtain ⟨bl, hbl⟩ := build_ex hl
    obtain ⟨br, hbr⟩ := build_ex hr
    rw [build_op_eq _ _ _ _ _ hm hbl hbr] at hb; cases hb
    by_cases hlr : ∃ a, l = RefTree a
    · obtain ⟨a, rfl⟩ := hlr
      have ha : IsAtom a := tr_ref_inv hl
      rw [build_ref_eq] at hbl; cases hbl
      by_cases hg : mm = A "gt"
      · subst hg
        have htr : Translate.«translate/4» (DT (m + 3)) Lall (opT (opMod (A "gt")) (opSym (A "gt")) (refT a Term.nil) br) HF AC =
            Translate.«substitute/3» (DT (m + 3)) Lall (opT (opMod (A "gt")) (opSym (A "gt")) (refT a Term.nil) br) HF := by
          simpa [opMod, GtM] using tr_op_gt (DT (m + 3)) Lall (refT a Term.nil) br HF AC (opSym (A "gt"))
        exact top_bf_other m (Tr.op _ _ r hm hl hr) _ (build_op_eq _ _ _ _ _ hm (build_ref_eq _) hbr) bo htr h
      · have hmc : IsCmpM (opMod mm) := by
          rcases hm with rfl | rfl | rfl | rfl <;> simp_all [opMod, IsCmpM, EqM, NeqM, InM]
        have hlit := lit_good hr br hbr
        rcases spec_lit_total hr with ht | hf
        · rw [ht] at hlit
          rw [tr_cmp_ac m Lall a br HF _ (opSym mm) hmc hlit] at h
          have := ok_inj h; simp [okT] at this; subst this
          exact bf_asked
        · rw [hf] at hlit
          exact top_bf_other m (Tr.op _ _ r hm hl hr) _ (build_op_eq _ _ _ _ _ hm (build_ref_eq _) hbr) bo
            (tr_cmp_nolit m Lall a br HF AC _ (opSym mm) hmc hlit) h
    · have hne : ∀ a, l ≠ RefTree a := fun a h => hlr ⟨a, h⟩
      exact top_bf_other m (Tr.op _ _ r hm hl hr) _ (build_op_eq _ _ _ _ _ hm hbl hbr) bo
        (tr_op_noref _ _ _ _ _ _ _ _ (opMod_ok _ hm) (built_notRefNil hl hne hbl)) h


theorem fw_bf (D : Lynx.Dispatcher) (L bt H RW : Term) (spec : Except Lynx.Exception Term)
    (htr : ∃ R, Translate.«translate/4» D L bt H RW = .ok R ∧ Good spec R)
    (hbf : ∀ bo, Translate.«translate/4» D L bt H RW = .ok (okT bo) → «bare_free?/1» bo = .ok TrueT) :
    ∃ e, Translate.«filter_with/4» D L bt H RW = .ok e ∧ «accepted_bare_free?/1» e = .ok TrueT := by
  obtain ⟨R, hR, r, hs, g⟩ := htr
  by_cases h0 : bt = A "nil"
  · subst h0
    refine ⟨okT (A "nil"), fw_nil _ _ _ _, ?_⟩
    simp [«accepted_bare_free?/1», okT]
    exact bf_lit _ (Or.inl ⟨_, rfl⟩)
  · rcases g with ⟨o, bo, rfl, hn, hbo, rfl⟩ | ⟨w, n, bn, rfl, hbn, rfl⟩
    · refine ⟨okT bo, fw_ok _ _ _ _ _ _ h0 hR, ?_⟩
      simp [«accepted_bare_free?/1», okT]
      exact hbf bo hR
    · exact ⟨_, fw_err _ _ _ _ _ _ _ h0 hR, by simp [«accepted_bare_free?/1», TrueT]⟩

theorem filter_walk_leaves_no_facade_reference_law (t : Term) (canonical_t : Canonical t)
    (requires : «filter_walk_leaves_no_facade_reference:requires/1» t = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «filter_walk_leaves_no_facade_reference:ensures/1» Erlang.program.fun_table depth t = .ok Term.true := by
  simp only [«filter_walk_leaves_no_facade_reference:requires/1»] at requires
  have htr := tree_of t requires
  obtain ⟨bt, hbt⟩ := build_ex htr
  refine ⟨3, fun depth hd => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, depth = m + 3 := ⟨depth - 3, by omega⟩
  obtain ⟨e1, hfw1, hbf1⟩ := fw_bf (DT (m + 3)) Lall bt HF DC («sub/1» t)
    (by
      obtain ⟨R, hR, g⟩ := sub_good m htr bt hbt
      exact ⟨R, by rw [translate_dc m htr bt hbt]; exact hR, g⟩)
    (fun bo h => by
      rw [translate_dc m htr bt hbt] at h
      exact (sub_props m htr bt hbt bo h).1)
  obtain ⟨e2, hfw2, hbf2⟩ := fw_bf (DT (m + 3)) Lall bt HF AC («top/1» t) (top_good m htr bt hbt)
    (fun bo h => top_bf m htr bt hbt bo h)
  simp [Lynx.apply, «filter_walk_leaves_no_facade_reference:ensures/1», lenses_eq, hbt, hfw1, hfw2, hbf1, hbf2,
    Lynx.Except.andAlso, bind, Except.bind, TrueT, Term.true]

theorem fw_sk (D : Lynx.Dispatcher) (L bt H RW : Term) (spec : Except Lynx.Exception Term)
    (htr : ∃ R, Translate.«translate/4» D L bt H RW = .ok R ∧ Good spec R)
    (hsk : ∀ bo, Translate.«translate/4» D L bt H RW = .ok (okT bo) → ∃ sk, «skeleton/1» bo = .ok sk ∧ «skeleton/1» bt = .ok sk) :
    ∃ e, Translate.«filter_with/4» D L bt H RW = .ok e ∧ «same_skeleton?/2» e bt = .ok TrueT := by
  obtain ⟨R, hR, r, hs, g⟩ := htr
  by_cases h0 : bt = A "nil"
  · subst h0
    refine ⟨okT (A "nil"), fw_nil _ _ _ _, ?_⟩
    have hk := sk_lit (A "nil") (Or.inl ⟨_, rfl⟩)
    simp [«same_skeleton?/2», okT, hk, eqeq_self]
  · rcases g with ⟨o, bo, rfl, hn, hbo, rfl⟩ | ⟨w, n, bn, rfl, hbn, rfl⟩
    · refine ⟨okT bo, fw_ok _ _ _ _ _ _ h0 hR, ?_⟩
      obtain ⟨sk, h1, h2⟩ := hsk bo hR
      simp [«same_skeleton?/2», okT, h1, h2, eqeq_self]
    · exact ⟨_, fw_err _ _ _ _ _ _ _ h0 hR, by simp [«same_skeleton?/2», TrueT]⟩

theorem filter_walk_keeps_the_skeleton_law (t : Term) (canonical_t : Canonical t)
    (requires : «filter_walk_keeps_the_skeleton:requires/1» t = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «filter_walk_keeps_the_skeleton:ensures/1» Erlang.program.fun_table depth t = .ok Term.true := by
  simp only [«filter_walk_keeps_the_skeleton:requires/1»] at requires
  have htr := tree_of t requires
  obtain ⟨bt, hbt⟩ := build_ex htr
  refine ⟨3, fun depth hd => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, depth = m + 3 := ⟨depth - 3, by omega⟩
  obtain ⟨e, hfw, hsk⟩ := fw_sk (DT (m + 3)) Lall bt HF DC («sub/1» t)
    (by
      obtain ⟨R, hR, g⟩ := sub_good m htr bt hbt
      exact ⟨R, by rw [translate_dc m htr bt hbt]; exact hR, g⟩)
    (fun bo h => by
      rw [translate_dc m htr bt hbt] at h
      obtain ⟨_, _, sk, h1, h2⟩ := sub_props m htr bt hbt bo h
      exact ⟨sk, h1, h2⟩)
  simp [Lynx.apply, «filter_walk_keeps_the_skeleton:ensures/1», lenses_eq, hbt, hfw, hsk]

end Elixir.AshStrangler.TranslateFilterWalk

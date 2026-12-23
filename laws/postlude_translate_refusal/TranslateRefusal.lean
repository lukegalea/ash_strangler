-- SPDX-FileCopyrightText: 2026 Luke Galea
--
-- SPDX-License-Identifier: MIT

module

public import Lynx
import Lynx.Runner.Elab
public import Elixir.AshStrangler.Expr
public import Elixir.AshStrangler.Translate
public import Elixir.AshStrangler.Laws.TranslateRefusalTest
public import Erlang.program
@[expose] public section

set_option maxHeartbeats 8000000
set_option maxRecDepth 200000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Elixir.AshStrangler.TranslateRefusal

open Lynx Lynx.Term
open Elixir.AshStrangler
open Elixir.AshStrangler.Laws.TranslateRefusalTest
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

-- The compact trees the laws quantify over, with the Term shapes the law module writes.
mutual
inductive Tr : Term → Prop
  | ref (a : Term) : IsAtom a → Tr (Term.cons (Term.atom "ref") (Term.cons a Term.nil))
  | lit (v : Term) : IsLitT v → Tr (Term.cons (Term.atom "lit") (Term.cons v Term.nil))
  | call (n args : Term) : IsAtom n → n ≠ Term.atom "strangler_case" → n ≠ Term.atom "type" → TrL args →
      Tr (Term.cons (Term.atom "call") (Term.cons n (Term.cons args Term.nil)))
  | op (n args : Term) : IsAtom n → n ≠ Term.atom "strangler_case" → n ≠ Term.atom "type" → TrL args →
      Tr (Term.cons (Term.atom "op") (Term.cons n (Term.cons args Term.nil)))
  | bool (o l r : Term) : (o = Term.atom "and" ∨ o = Term.atom "or") → Tr l → Tr r →
      Tr (Term.cons (Term.atom "bool") (Term.cons o (Term.cons l (Term.cons r Term.nil))))
  | cast (e ty : Term) : Tr e → IsLitT ty →
      Tr (Term.cons (Term.atom "cast") (Term.cons e (Term.cons ty Term.nil)))
  | neg (e : Term) : Tr e → Tr (Term.cons (Term.atom "not") (Term.cons e Term.nil))
  | lst (es : Term) : TrL es → Tr (Term.cons (Term.atom "list") (Term.cons es Term.nil))
  | cif (c a b : Term) : Tr c → Tr a → Tr b →
      Tr (Term.cons (Term.atom "if") (Term.cons c (Term.cons a (Term.cons b Term.nil))))
  | exi (e : Term) : Tr e → Tr (Term.cons (Term.atom "exists") (Term.cons e Term.nil))
  | cus (e : Term) : Tr e → Tr (Term.cons (Term.atom "custom") (Term.cons e Term.nil))
  | cas (s ps d : Term) : Tr s → PL ps → IsLitT d →
      Tr (Term.cons (Term.atom "case") (Term.cons s (Term.cons ps (Term.cons d Term.nil))))
inductive TrL : Term → Prop
  | nil : TrL Term.nil
  | cons (t rest : Term) : Tr t → TrL rest → TrL (Term.cons t rest)
inductive PL : Term → Prop
  | nil : PL Term.nil
  | cons (m r rest : Term) : IsLitT m → IsLitT r → PL rest →
      PL (Term.cons (Term.cons m (Term.cons r Term.nil)) rest)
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

theorem ne_of (n : Term) (s : String) (h : Erlang.erlang.«/=/2» n (Term.atom s) = .ok Term.true) : n ≠ Term.atom s := by
  intro e; subst e
  simp [Erlang.erlang.«/=/2», Term.true, Term.false] at h

theorem mem_of (o : Term) (h : Except.ok (o.isMember [Term.atom "and", Term.atom "or"]) = (Except.ok Term.true : Except Lynx.Exception Term)) :
    o = Term.atom "and" ∨ o = Term.atom "or" := by
  simp [Lynx.Term.isMember, Term.true] at h
  by_cases h1 : o = Term.atom "and"
  · exact Or.inl h1
  · exact Or.inr (h h1)

theorem plain_of (n : Term) (h : «plain?/1» n = .ok Term.true) :
    IsAtom n ∧ n ≠ Term.atom "strangler_case" ∧ n ≠ Term.atom "type" := by
  obtain ⟨h1, h2⟩ := andAlso_true _ _ h
  obtain ⟨h11, h12⟩ := andAlso_true _ _ h1
  exact ⟨atom_of _ h11, ne_of _ _ h12, ne_of _ _ h2⟩

theorem tree_of_aux : ∀ (n : Nat) (t : Term), sizeOf t ≤ n →
    («tree?/1» t = .ok Term.true → Tr t) ∧ («trees?/1» t = .ok Term.true → TrL t) ∧
    («pairs?/1» t = .ok Term.true → PL t) := by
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
      · rename_i _ v
        exact Tr.lit _ (lit_of _ h)
      · rename_i _ m args
        obtain ⟨h1, h2⟩ := andAlso_true_b _ _ _ h
        obtain ⟨p1, p2, p3⟩ := plain_of _ h1
        have hs : sizeOf args ≤ n := by simp at ht; omega
        exact Tr.call _ _ p1 p2 p3 ((ih args hs).2.1 h2)
      · rename_i _ m args
        obtain ⟨h1, h2⟩ := andAlso_true_b _ _ _ h
        obtain ⟨p1, p2, p3⟩ := plain_of _ h1
        have hs : sizeOf args ≤ n := by simp at ht; omega
        exact Tr.op _ _ p1 p2 p3 ((ih args hs).2.1 h2)
      · rename_i _ e ty
        obtain ⟨h1, h2⟩ := andAlso_true_b _ _ _ h
        have hs : sizeOf e ≤ n := by simp at ht; omega
        exact Tr.cast _ _ ((ih e hs).1 h1) (lit_of _ h2)
      · rename_i _ o l r
        obtain ⟨h1, h2⟩ := andAlso_true_b _ _ _ h
        obtain ⟨h11, h12⟩ := andAlso_true _ _ h1
        have hl : sizeOf l ≤ n := by simp at ht; omega
        have hr : sizeOf r ≤ n := by simp at ht; omega
        exact Tr.bool _ _ _ (mem_of _ h11) ((ih l hl).1 h12) ((ih r hr).1 h2)
      · rename_i _ e
        have hs : sizeOf e ≤ n := by simp at ht; omega
        exact Tr.neg _ ((ih e hs).1 h)
      · rename_i _ es
        have hs : sizeOf es ≤ n := by simp at ht; omega
        exact Tr.lst _ ((ih es hs).2.1 h)
      · rename_i _ c a b
        obtain ⟨h1, h2⟩ := andAlso_true_b _ _ _ h
        obtain ⟨h11, h12⟩ := andAlso_true_b _ _ _ h1
        have hc : sizeOf c ≤ n := by simp at ht; omega
        have ha : sizeOf a ≤ n := by simp at ht; omega
        have hb : sizeOf b ≤ n := by simp at ht; omega
        exact Tr.cif _ _ _ ((ih c hc).1 h11) ((ih a ha).1 h12) ((ih b hb).1 h2)
      · rename_i _ e
        have hs : sizeOf e ≤ n := by simp at ht; omega
        exact Tr.exi _ ((ih e hs).1 h)
      · rename_i _ e
        have hs : sizeOf e ≤ n := by simp at ht; omega
        exact Tr.cus _ ((ih e hs).1 h)
      · rename_i _ s ps d
        obtain ⟨h1, h2⟩ := andAlso_true_b _ _ _ h
        obtain ⟨h11, h12⟩ := andAlso_true_b _ _ _ h1
        have hs : sizeOf s ≤ n := by simp at ht; omega
        have hp : sizeOf ps ≤ n := by simp at ht; omega
        exact Tr.cas _ _ _ ((ih s hs).1 h11) ((ih ps hp).2.2 h12) (lit_of _ h2)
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
      unfold «pairs?/1» at h
      split at h
      all_goals first | (exfalso; simp_all [Term.true, Term.false]; done) | skip
      · exact PL.nil
      · rename_i _ m r rest
        obtain ⟨h1, h2⟩ := andAlso_true_b _ _ _ h
        obtain ⟨h11, h12⟩ := andAlso_true_b _ _ _ h1
        have hs : sizeOf rest ≤ n := by simp at ht; omega
        exact PL.cons _ _ _ (lit_of _ h11) (lit_of _ h12) ((ih rest hs).2.2 h2)


theorem tree_of (t : Term) (h : «tree?/1» t = .ok Term.true) : Tr t := (tree_of_aux _ t (Nat.le_refl _)).1 h

-- --- the implementation's refusal, one node at a time -------------------------------------

abbrev NilT : Term := Term.atom "nil"

def callT (n args f : Term) : Term := Term.map
  [(Term.atom "__struct__", Term.atom "Elixir.Ash.Query.Call"), (Term.atom "name", n),
   (Term.atom "args", args), (Term.atom "operator?", f), (Term.atom "relationship_path", Term.nil)]

def boolT (o l r : Term) : Term := Term.map
  [(Term.atom "__struct__", Term.atom "Elixir.Ash.Query.BooleanExpression"), (Term.atom "op", o),
   (Term.atom "left", l), (Term.atom "right", r)]

def notT (e : Term) : Term := Term.map
  [(Term.atom "__struct__", Term.atom "Elixir.Ash.Query.Not"), (Term.atom "expression", e)]

def existsT (e : Term) : Term := Term.map
  [(Term.atom "__struct__", Term.atom "Elixir.Ash.Query.Exists"), (Term.atom "input?", Term.atom "false"),
   (Term.atom "related?", Term.atom "true"), (Term.atom "resource", Term.atom "nil"),
   (Term.atom "path", Term.cons (Term.atom "rel") Term.nil), (Term.atom "expr", e), (Term.atom "at_path", Term.nil)]

def customT (e : Term) : Term := Term.map
  [(Term.atom "__struct__", Term.atom "Elixir.Ash.CustomExpression"), (Term.atom "arguments", Term.atom "nil"),
   (Term.atom "module", Term.atom "nil"), (Term.atom "simple_expression", Term.atom "nil"),
   (Term.atom "expression", e)]

def refT (a : Term) : Term := Term.map
  [(Term.atom "__struct__", Term.atom "Elixir.Ash.Query.Ref"), (Term.atom "bare?", Term.atom "nil"),
   (Term.atom "combinations?", Term.atom "false"), (Term.atom "input?", Term.atom "nil"),
   (Term.atom "resource", Term.atom "nil"), (Term.atom "simple_equality?", Term.atom "nil"),
   (Term.atom "attribute", a), (Term.atom "relationship_path", Term.nil)]

theorem imp_call_nil (n args f : Term) (h : Translate.«refusal_of/1» args = .ok NilT) : Translate.«refusal/1» (callT n args f) = Translate.«call_refusal/1» (callT n args f) := by
  rw [Translate.«refusal/1».eq_def]
  simp [callT, Lynx.Term.getMapKeys, Lynx.Term.equalExact_eq_decide, h, Lynx.Except.guard, Lynx.Term.isMember]

theorem imp_call_found (n args f w c : Term) (h : Translate.«refusal_of/1» args = .ok (Term.tuple #[w, c])) :
    Translate.«refusal/1» (callT n args f) = .ok (Term.tuple #[w, c]) := by
  rw [Translate.«refusal/1».eq_def]
  simp [callT, Lynx.Term.getMapKeys, Lynx.Term.equalExact_eq_decide, h, Lynx.Except.guard, Lynx.Term.isMember]

theorem imp_bool_nil (o l r : Term) (h : Translate.«refusal/1» l = .ok NilT) :
    Translate.«refusal/1» (boolT o l r) = Translate.«refusal/1» r := by
  rw [Translate.«refusal/1».eq_def]
  simp [boolT, Lynx.Term.getMapKeys, Lynx.Term.equalExact_eq_decide, h, Lynx.Except.guard, Lynx.Term.isMember]

theorem imp_bool_found (o l r w c : Term) (h : Translate.«refusal/1» l = .ok (Term.tuple #[w, c])) :
    Translate.«refusal/1» (boolT o l r) = .ok (Term.tuple #[w, c]) := by
  rw [Translate.«refusal/1».eq_def]
  simp [boolT, Lynx.Term.getMapKeys, Lynx.Term.equalExact_eq_decide, h, Lynx.Except.guard, Lynx.Term.isMember]

theorem imp_not (e : Term) : Translate.«refusal/1» (notT e) = Translate.«refusal/1» e := by
  rw [Translate.«refusal/1».eq_def]
  simp [notT, Lynx.Term.getMapKeys, Lynx.Term.equalExact_eq_decide, Lynx.Except.guard, Lynx.Term.isMember]

theorem imp_exists (e : Term) : Translate.«refusal/1» (existsT e) = Translate.«refusal/1» e := by
  rw [Translate.«refusal/1».eq_def]
  simp [existsT, Lynx.Term.getMapKeys, Lynx.Term.equalExact_eq_decide, Lynx.Except.guard, Lynx.Term.isMember]

theorem imp_custom (e : Term) : Translate.«refusal/1» (customT e) = Translate.«refusal/1» e := by
  rw [Translate.«refusal/1».eq_def]
  simp [customT, Lynx.Term.getMapKeys, Lynx.Term.equalExact_eq_decide, Lynx.Except.guard, Lynx.Term.isMember]

theorem imp_ref (a : Term) : Translate.«refusal/1» (refT a) = .ok NilT := by
  rw [Translate.«refusal/1».eq_def]
  simp [refT, Lynx.Term.getMapKeys, Lynx.Term.equalExact_eq_decide, Lynx.Except.guard, Lynx.Term.isMember,
    Erlang.erlang.«is_list/1»]

theorem imp_leaf (v : Term) (h : IsLitT v) : Translate.«refusal/1» v = .ok NilT := by
  rw [Translate.«refusal/1».eq_def]
  rcases h with ⟨s, rfl⟩ | ⟨i, rfl⟩ | ⟨b, pf, rfl⟩ <;>
    simp [Lynx.Term.getMapKeys, Lynx.Except.guard, Erlang.erlang.«is_list/1»]

theorem imp_nil : Translate.«refusal/1» Term.nil = .ok NilT := by
  rw [Translate.«refusal/1».eq_def]
  simp [Lynx.Term.getMapKeys, Lynx.Except.guard, Erlang.erlang.«is_list/1»]
  rw [Translate.«refusal_of/1».eq_def]; simp

theorem imp_cons (x y : Term) : Translate.«refusal/1» (Term.cons x y) = Translate.«refusal_of/1» (Term.cons x y) := by
  rw [Translate.«refusal/1».eq_def]
  simp [Lynx.Term.getMapKeys, Lynx.Except.guard, Erlang.erlang.«is_list/1»]

theorem imp_of_nil : Translate.«refusal_of/1» Term.nil = .ok NilT := by
  rw [Translate.«refusal_of/1».eq_def]; simp

theorem imp_of_cons_nil (x y : Term) (h : Translate.«refusal/1» x = .ok NilT) :
    Translate.«refusal_of/1» (Term.cons x y) = Translate.«refusal_of/1» y := by
  rw [Translate.«refusal_of/1».eq_def]
  simp [h, Lynx.Except.guard, Lynx.Term.isMember]

theorem imp_of_cons_found (x y w c : Term) (h : Translate.«refusal/1» x = .ok (Term.tuple #[w, c])) :
    Translate.«refusal_of/1» (Term.cons x y) = .ok (Term.tuple #[w, c]) := by
  rw [Translate.«refusal_of/1».eq_def]
  simp [h, Lynx.Except.guard, Lynx.Term.isMember]


abbrev NoSpellT : List Term := [Term.atom "strangler_ext", Term.atom "strangler_ext_state", Term.atom "strangler_hold", Term.atom "strangler_touch", Term.atom "strangler_v8", Term.atom "strangler_v8_part", Term.atom "at_zone", Term.atom "fragment"]

def NoSpell : List String :=
  ["strangler_ext", "strangler_ext_state", "strangler_hold", "strangler_touch", "strangler_v8", "strangler_v8_part",
   "at_zone", "fragment"]

theorem bitSize_aligned (b : ByteArray) : Lynx.Term.Bitstring.bitSize b 0 % 8 = 0 := by
  simp [Lynx.Term.Bitstring.bitSize]
  split <;> simp

theorem cr_listed_core (s : String) (args bargs f : Term)
    (hm : Lynx.Term.isMember (Term.atom s) (NoSpellT) = Term.atom "true") :
    ∃ w, «why/1» (Term.cons (Term.atom "call") (Term.cons (Term.atom s) (Term.cons args Term.nil))) = .ok w ∧
      Translate.«call_refusal/1» (callT (Term.atom s) bargs f) =
        .ok (Term.tuple #[w, callT (Term.atom s) bargs f]) := by
  have hb := bitSize_aligned s.toByteArray
  simp [«why/1», Translate.«call_refusal/1», callT, Lynx.Term.getMapKeys, Lynx.Term.equalExact_eq_decide,
    Lynx.Except.guard, hm, Erlang.erlang.«atom_to_binary/1», Erlang.erlang.«atom_to_binary/2»,
    Lynx.Term.Bitstring.binarySegment, Lynx.Term.Bitstring.integerSegment, Lynx.Term.Bitstring.append, Lynx.Term.Bitstring.ofBits, hb, bind, Except.bind, pure, Except.pure]


theorem cr_listed (s : String) (args bargs f : Term) (hs : s ∈ NoSpell) :
    ∃ w, «why/1» (Term.cons (Term.atom "call") (Term.cons (Term.atom s) (Term.cons args Term.nil))) = .ok w ∧
      Translate.«call_refusal/1» (callT (Term.atom s) bargs f) =
        .ok (Term.tuple #[w, callT (Term.atom s) bargs f]) := by
  apply cr_listed_core
  simp only [NoSpell, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Lynx.Term.isMember]

theorem cr_listed_core_op2 (s : String) (args bargs f : Term)
    (hm : Lynx.Term.isMember (Term.atom s) (NoSpellT) = Term.atom "true") :
    ∃ w, «why/1» (Term.cons (Term.atom "op") (Term.cons (Term.atom s) (Term.cons args Term.nil))) = .ok w ∧
      Translate.«call_refusal/1» (callT (Term.atom s) bargs f) =
        .ok (Term.tuple #[w, callT (Term.atom s) bargs f]) := by
  have hb := bitSize_aligned s.toByteArray
  simp [«why/1», Translate.«call_refusal/1», callT, Lynx.Term.getMapKeys, Lynx.Term.equalExact_eq_decide,
    Lynx.Except.guard, hm, Erlang.erlang.«atom_to_binary/1», Erlang.erlang.«atom_to_binary/2»,
    Lynx.Term.Bitstring.binarySegment, Lynx.Term.Bitstring.integerSegment, Lynx.Term.Bitstring.append, Lynx.Term.Bitstring.ofBits, hb, bind, Except.bind, pure, Except.pure]


theorem cr_listed_op (s : String) (args bargs f : Term) (hs : s ∈ NoSpell) :
    ∃ w, «why/1» (Term.cons (Term.atom "op") (Term.cons (Term.atom s) (Term.cons args Term.nil))) = .ok w ∧
      Translate.«call_refusal/1» (callT (Term.atom s) bargs f) =
        .ok (Term.tuple #[w, callT (Term.atom s) bargs f]) := by
  apply cr_listed_core_op2
  simp only [NoSpell, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Lynx.Term.isMember]

theorem cr_plain (s : String) (bargs f : Term) (hs : s ∉ NoSpell) (ht : s ≠ "type") :
    Translate.«call_refusal/1» (callT (Term.atom s) bargs f) = .ok NilT := by
  simp only [NoSpell, List.mem_cons, List.not_mem_nil, or_false, not_or] at hs
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hs
  simp [Translate.«call_refusal/1», callT, Lynx.Term.getMapKeys, Lynx.Term.equalExact_eq_decide, Lynx.Except.guard,
    Lynx.Term.isMember, h1, h2, h3, h4, h5, h6, h7, h8, ht]

theorem cr_cast_bin (e bv b : Term) (bs : ByteArray) (pf) (f : Term) (hty : b = Term.bitstring bs 0 pf) :
    ∃ w, «why/1» (Term.cons (Term.atom "cast") (Term.cons e (Term.cons b Term.nil))) = .ok w ∧
      Translate.«call_refusal/1» (callT (Term.atom "type") (Term.cons bv (Term.cons b Term.nil)) f) =
        .ok (Term.tuple #[w, callT (Term.atom "type") (Term.cons bv (Term.cons b Term.nil)) f]) := by
  subst hty
  have hb := bitSize_aligned bs
  simp [«why/1», Translate.«call_refusal/1», callT, Lynx.Term.getMapKeys, Lynx.Term.equalExact_eq_decide,
    Lynx.Except.guard, Lynx.Term.isMember, Lynx.Term.Bitstring.binarySegment, Lynx.Term.Bitstring.integerSegment,
    Lynx.Term.Bitstring.append, Lynx.Term.Bitstring.ofBits, bind, Except.bind, pure, Except.pure, hb]

theorem cr_cast_other (bv ty f : Term) (hty : IsAtom ty ∨ ∃ i : Int, ty = Term.integer i) :
    Translate.«call_refusal/1» (callT (Term.atom "type") (Term.cons bv (Term.cons ty Term.nil)) f) = .ok NilT := by
  rcases hty with ⟨s, rfl⟩ | ⟨i, rfl⟩ <;>
  simp [Translate.«call_refusal/1», callT, Lynx.Term.getMapKeys, Lynx.Term.equalExact_eq_decide, Lynx.Except.guard,
    Lynx.Term.isMember]


-- --- the law module's build -----------------------------------------------------------

mutual
theorem build_ex : ∀ {t : Term}, Tr t → ∃ b, «build/1» t = .ok b
  | _, .ref a _ => by simp [«build/1»]
  | _, .lit v _ => by simp [«build/1»]
  | _, .call n args _ _ _ hargs => by
    obtain ⟨bs, hbs⟩ := build_all_ex hargs
    simp [«build/1», hbs, «call/3»]
  | _, .op n args _ _ _ hargs => by
    obtain ⟨bs, hbs⟩ := build_all_ex hargs
    simp [«build/1», hbs, «call/3»]
  | _, .cast e ty he _ => by
    obtain ⟨be, hbe⟩ := build_ex he
    simp [«build/1», hbe, «call/3»]
  | _, .bool o l r _ hl hr => by
    obtain ⟨bl, hbl⟩ := build_ex hl
    obtain ⟨br, hbr⟩ := build_ex hr
    simp [«build/1», hbl, hbr]
  | _, .neg e he => by
    obtain ⟨be, hbe⟩ := build_ex he
    simp [«build/1», hbe]
  | _, .lst es hes => by
    obtain ⟨bs, hbs⟩ := build_all_ex hes
    simp [«build/1», hbs]
  | _, .cif c a b hc ha hb => by
    obtain ⟨bc, hbc⟩ := build_ex hc
    obtain ⟨ba, hba⟩ := build_ex ha
    obtain ⟨bb, hbb⟩ := build_ex hb
    simp [«build/1», hbc, hba, hbb, «call/3»]
  | _, .exi e he => by
    obtain ⟨be, hbe⟩ := build_ex he
    simp [«build/1», hbe]
  | _, .cus e he => by
    obtain ⟨be, hbe⟩ := build_ex he
    simp [«build/1», hbe]
  | _, .cas s ps d hs hps _ => by
    obtain ⟨bs, hbs⟩ := build_ex hs
    obtain ⟨bp, hbp⟩ := build_pairs_ex hps
    simp [«build/1», hbs, hbp, «call/3»]
theorem build_all_ex : ∀ {l : Term}, TrL l → ∃ bs, «build_all/1» l = .ok bs
  | _, .nil => by simp [«build_all/1»]
  | _, .cons t rest ht hrest => by
    obtain ⟨b, hb⟩ := build_ex ht
    obtain ⟨bs, hbs⟩ := build_all_ex hrest
    simp [«build_all/1», hb, hbs]
theorem build_pairs_ex : ∀ {l : Term}, PL l → ∃ bs, «build_pairs/1» l = .ok bs
  | _, .nil => by simp [«build_pairs/1»]
  | _, .cons m r rest _ _ hrest => by
    obtain ⟨bs, hbs⟩ := build_pairs_ex hrest
    simp [«build_pairs/1», hbs]
end


theorem imp_tuple (a : String) (v : Term) : Translate.«refusal/1» (Term.tuple #[Term.atom a, v]) = Translate.«refusal/1» v := by
  rw [Translate.«refusal/1».eq_def]
  simp [Lynx.Term.getMapKeys, Lynx.Except.guard, Erlang.erlang.«is_list/1»]

def Rel (r g : Term) : Prop :=
  (r = NilT ∧ g = NilT) ∨
    ((∃ x y, r = Term.cons x y) ∧ ∃ w c, «why/1» r = .ok w ∧ «build/1» r = .ok c ∧ g = Term.tuple #[w, c])

theorem imp_pairs : ∀ {ps : Term}, PL ps → ∀ bp, «build_pairs/1» ps = .ok bp →
    Translate.«refusal/1» bp = .ok NilT ∧ Translate.«refusal_of/1» bp = .ok NilT
  | _, .nil, bp, hb => by
    simp [«build_pairs/1»] at hb; subst hb
    exact ⟨imp_nil, imp_of_nil⟩
  | _, .cons m r rest hm hr hrest, bp, hb => by
    obtain ⟨bp', hbp'⟩ := build_pairs_ex hrest
    simp [«build_pairs/1», hbp'] at hb; subst hb
    obtain ⟨h1, h2⟩ := imp_pairs hrest bp' hbp'
    have hel : Translate.«refusal/1» (Term.tuple #[m, r]) = .ok NilT := by
      rcases hm with ⟨s, rfl⟩ | ⟨i, rfl⟩ | ⟨b, pf, rfl⟩
      · rw [imp_tuple]; exact imp_leaf r hr
      · rw [Translate.«refusal/1».eq_def]; simp [Lynx.Term.getMapKeys, Lynx.Except.guard, Erlang.erlang.«is_list/1»]
      · rw [Translate.«refusal/1».eq_def]; simp [Lynx.Term.getMapKeys, Lynx.Except.guard, Erlang.erlang.«is_list/1»]
    have h3 := imp_of_cons_nil (Term.tuple #[m, r]) bp' hel
    refine ⟨?_, ?_⟩
    · rw [imp_cons, h3, h2]
    · rw [h3, h2]


theorem build_call_eq (n args bs : Term) (h : «build_all/1» args = .ok bs) :
    «build/1» (Term.cons (Term.atom "call") (Term.cons n (Term.cons args Term.nil))) = .ok (callT n bs (Term.atom "false")) := by
  simp [«build/1», h, «call/3», callT]

theorem build_op_eq (n args bs : Term) (h : «build_all/1» args = .ok bs) :
    «build/1» (Term.cons (Term.atom "op") (Term.cons n (Term.cons args Term.nil))) = .ok (callT n bs (Term.atom "true")) := by
  simp [«build/1», h, «call/3», callT]

theorem build_cast_eq (e ty be : Term) (h : «build/1» e = .ok be) :
    «build/1» (Term.cons (Term.atom "cast") (Term.cons e (Term.cons ty Term.nil))) =
      .ok (callT (Term.atom "type") (Term.cons be (Term.cons ty Term.nil)) (Term.atom "false")) := by
  simp [«build/1», h, «call/3», callT]

theorem build_bool_eq (o l r bl br : Term) (hl : «build/1» l = .ok bl) (hr : «build/1» r = .ok br) :
    «build/1» (Term.cons (Term.atom "bool") (Term.cons o (Term.cons l (Term.cons r Term.nil)))) = .ok (boolT o bl br) := by
  simp [«build/1», hl, hr, boolT]

theorem build_not_eq (e be : Term) (h : «build/1» e = .ok be) :
    «build/1» (Term.cons (Term.atom "not") (Term.cons e Term.nil)) = .ok (notT be) := by
  simp [«build/1», h, notT]

theorem build_exists_eq (e be : Term) (h : «build/1» e = .ok be) :
    «build/1» (Term.cons (Term.atom "exists") (Term.cons e Term.nil)) = .ok (existsT be) := by
  simp [«build/1», h, existsT]

theorem build_custom_eq (e be : Term) (h : «build/1» e = .ok be) :
    «build/1» (Term.cons (Term.atom "custom") (Term.cons e Term.nil)) = .ok (customT be) := by
  simp [«build/1», h, customT]

theorem build_list_eq (es bs : Term) (h : «build_all/1» es = .ok bs) :
    «build/1» (Term.cons (Term.atom "list") (Term.cons es Term.nil)) = .ok bs := by
  simp [«build/1», h]

def kwT (a b : Term) : Term :=
  Term.cons (Term.tuple #[Term.atom "do", a]) (Term.cons (Term.tuple #[Term.atom "else", b]) Term.nil)

theorem build_if_eq (c a b bc ba bb : Term) (hc : «build/1» c = .ok bc) (ha : «build/1» a = .ok ba) (hb : «build/1» b = .ok bb) :
    «build/1» (Term.cons (Term.atom "if") (Term.cons c (Term.cons a (Term.cons b Term.nil)))) =
      .ok (callT (Term.atom "if") (Term.cons bc (Term.cons (kwT ba bb) Term.nil)) (Term.atom "false")) := by
  simp [«build/1», hc, ha, hb, «call/3», callT, kwT]

theorem build_case_eq (s ps d bs bp : Term) (hs : «build/1» s = .ok bs) (hp : «build_pairs/1» ps = .ok bp) :
    «build/1» (Term.cons (Term.atom "case") (Term.cons s (Term.cons ps (Term.cons d Term.nil)))) =
      .ok (callT (Term.atom "strangler_case") (Term.cons bs (Term.cons bp (Term.cons d Term.nil))) (Term.atom "false")) := by
  simp [«build/1», hs, hp, «call/3», callT]

theorem ok_inj {α : Type} {x y : α} (h : (Except.ok x : Except Lynx.Exception α) = .ok y) : x = y := by
  cases h; rfl

theorem own_listed (s : String) (t : Term) (hs : s ∈ NoSpell) : «own/2» (Term.atom s) t = .ok t := by
  simp only [NoSpell, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [«own/2», Lynx.Term.isMember, Lynx.Except.guard]

theorem own_plain (s : String) (t : Term) (hs : s ∉ NoSpell) : «own/2» (Term.atom s) t = .ok NilT := by
  simp only [NoSpell, List.mem_cons, List.not_mem_nil, or_false, not_or] at hs
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hs
  simp [«own/2», Lynx.Term.isMember, Lynx.Except.guard, h1, h2, h3, h4, h5, h6, h7, h8]

theorem imp_if_ro_c (bc ba bb w c : Term) (h : Translate.«refusal/1» bc = .ok (Term.tuple #[w, c])) :
    Translate.«refusal_of/1» (Term.cons bc (Term.cons (kwT ba bb) Term.nil)) = .ok (Term.tuple #[w, c]) :=
  imp_of_cons_found _ _ w c h

theorem imp_kw_a (ba bb w c : Term) (h : Translate.«refusal/1» ba = .ok (Term.tuple #[w, c])) :
    Translate.«refusal/1» (kwT ba bb) = .ok (Term.tuple #[w, c]) := by
  rw [kwT, imp_cons]
  exact imp_of_cons_found _ _ w c (by rw [imp_tuple]; exact h)

theorem imp_kw_b (ba bb w c : Term) (ha : Translate.«refusal/1» ba = .ok NilT)
    (h : Translate.«refusal/1» bb = .ok (Term.tuple #[w, c])) :
    Translate.«refusal/1» (kwT ba bb) = .ok (Term.tuple #[w, c]) := by
  rw [kwT, imp_cons, imp_of_cons_nil _ _ (by rw [imp_tuple]; exact ha)]
  exact imp_of_cons_found _ _ w c (by rw [imp_tuple]; exact h)

theorem imp_kw_n (ba bb : Term) (ha : Translate.«refusal/1» ba = .ok NilT) (hb : Translate.«refusal/1» bb = .ok NilT) :
    Translate.«refusal/1» (kwT ba bb) = .ok NilT := by
  rw [kwT, imp_cons, imp_of_cons_nil _ _ (by rw [imp_tuple]; exact ha),
    imp_of_cons_nil _ _ (by rw [imp_tuple]; exact hb), imp_of_nil]

theorem imp_if_ro_a (bc ba bb w c : Term) (hc : Translate.«refusal/1» bc = .ok NilT)
    (ha : Translate.«refusal/1» ba = .ok (Term.tuple #[w, c])) :
    Translate.«refusal_of/1» (Term.cons bc (Term.cons (kwT ba bb) Term.nil)) = .ok (Term.tuple #[w, c]) := by
  rw [imp_of_cons_nil _ _ hc]
  exact imp_of_cons_found _ _ w c (imp_kw_a ba bb w c ha)

theorem imp_if_ro_b (bc ba bb w c : Term) (hc : Translate.«refusal/1» bc = .ok NilT)
    (ha : Translate.«refusal/1» ba = .ok NilT) (hb : Translate.«refusal/1» bb = .ok (Term.tuple #[w, c])) :
    Translate.«refusal_of/1» (Term.cons bc (Term.cons (kwT ba bb) Term.nil)) = .ok (Term.tuple #[w, c]) := by
  rw [imp_of_cons_nil _ _ hc]
  exact imp_of_cons_found _ _ w c (imp_kw_b ba bb w c ha hb)

theorem imp_if_ro_n (bc ba bb : Term) (hc : Translate.«refusal/1» bc = .ok NilT)
    (ha : Translate.«refusal/1» ba = .ok NilT) (hb : Translate.«refusal/1» bb = .ok NilT) :
    Translate.«refusal_of/1» (Term.cons bc (Term.cons (kwT ba bb) Term.nil)) = .ok NilT := by
  rw [imp_of_cons_nil _ _ hc, imp_of_cons_nil _ _ (imp_kw_n ba bb ha hb), imp_of_nil]

theorem rel_nil : Rel NilT NilT := Or.inl ⟨rfl, rfl⟩

mutual
theorem refusal_rel : ∀ {t : Term}, Tr t → ∀ b, «build/1» t = .ok b →
    ∃ r, «refusal/1» t = .ok r ∧ ∃ g, Translate.«refusal/1» b = .ok g ∧ Rel r g
  | _, .ref a _, b, hb => by
    simp [«build/1»] at hb; subst hb
    exact ⟨NilT, by simp [«refusal/1»], _, imp_ref a, rel_nil⟩
  | _, .lit v hv, b, hb => by
    simp [«build/1»] at hb; subst hb
    exact ⟨NilT, by simp [«refusal/1»], _, imp_leaf v hv, rel_nil⟩
  | _, .call n args hn h1 h2 hargs, b, hb => by
    obtain ⟨bs, hbs⟩ := build_all_ex hargs
    have hbc := build_call_eq n args bs hbs
    obtain rfl := ok_inj (hb.symm.trans hbc)
    obtain ⟨r1, hr1, g1, hg1, hrel⟩ := refusal_all_rel hargs bs hbs
    rcases hrel with ⟨rfl, rfl⟩ | ⟨⟨x, y, rfl⟩, w, c, hw, hc, rfl⟩
    · obtain ⟨s, rfl⟩ := hn
      by_cases hs : s ∈ NoSpell
      · obtain ⟨w, hw, hcr⟩ := cr_listed s args bs (Term.atom "false") hs
        refine ⟨_, by simp [«refusal/1», hr1, own_listed _ _ hs, Lynx.Except.guard, Lynx.Term.isMember], _,
          by rw [imp_call_nil _ _ _ hg1, hcr], Or.inr ⟨⟨_, _, rfl⟩, w, _, hw, hbc, rfl⟩⟩
      · refine ⟨_, by simp [«refusal/1», hr1, own_plain _ _ hs, Lynx.Except.guard, Lynx.Term.isMember], _,
          by rw [imp_call_nil _ _ _ hg1, cr_plain s bs _ hs (fun e => h2 (by rw [e])) ], rel_nil⟩
    · exact ⟨Term.cons x y, by simp [«refusal/1», hr1, Lynx.Except.guard, Lynx.Term.isMember], _,
        imp_call_found _ _ _ w c hg1, Or.inr ⟨⟨x, y, rfl⟩, w, c, hw, hc, rfl⟩⟩
  | _, .op n args hn h1 h2 hargs, b, hb => by
    obtain ⟨bs, hbs⟩ := build_all_ex hargs
    have hbc := build_op_eq n args bs hbs
    obtain rfl := ok_inj (hb.symm.trans hbc)
    obtain ⟨r1, hr1, g1, hg1, hrel⟩ := refusal_all_rel hargs bs hbs
    rcases hrel with ⟨rfl, rfl⟩ | ⟨⟨x, y, rfl⟩, w, c, hw, hc, rfl⟩
    · obtain ⟨s, rfl⟩ := hn
      by_cases hs : s ∈ NoSpell
      · obtain ⟨w, hw, hcr⟩ := cr_listed_op s args bs (Term.atom "true") hs
        refine ⟨_, by simp [«refusal/1», hr1, own_listed _ _ hs, Lynx.Except.guard, Lynx.Term.isMember], _,
          by rw [imp_call_nil _ _ _ hg1, hcr], Or.inr ⟨⟨_, _, rfl⟩, w, _, hw, hbc, rfl⟩⟩
      · refine ⟨_, by simp [«refusal/1», hr1, own_plain _ _ hs, Lynx.Except.guard, Lynx.Term.isMember], _,
          by rw [imp_call_nil _ _ _ hg1, cr_plain s bs _ hs (fun e => h2 (by rw [e])) ], rel_nil⟩
    · exact ⟨Term.cons x y, by simp [«refusal/1», hr1, Lynx.Except.guard, Lynx.Term.isMember], _,
        imp_call_found _ _ _ w c hg1, Or.inr ⟨⟨x, y, rfl⟩, w, c, hw, hc, rfl⟩⟩
  | _, .cast e ty he hty, b, hb => by
    obtain ⟨be, hbe⟩ := build_ex he
    have hbc := build_cast_eq e ty be hbe
    obtain rfl := ok_inj (hb.symm.trans hbc)
    obtain ⟨r1, hr1, g1, hg1, hrel⟩ := refusal_rel he be hbe
    have hleaf := imp_leaf ty hty
    rcases hrel with ⟨rfl, rfl⟩ | ⟨⟨x, y, rfl⟩, w, c, hw, hc, rfl⟩
    · have hro : Translate.«refusal_of/1» (Term.cons be (Term.cons ty Term.nil)) = .ok NilT := by
        rw [imp_of_cons_nil _ _ hg1, imp_of_cons_nil _ _ hleaf, imp_of_nil]
      have hcall := imp_call_nil (Term.atom "type") _ (Term.atom "false") hro
      rcases hty with ⟨s, rfl⟩ | ⟨i, rfl⟩ | ⟨bs, pf, rfl⟩
      · exact ⟨NilT, by simp [«refusal/1», hr1, Lynx.Except.guard, Lynx.Term.isMember, Erlang.erlang.«is_binary/1»], _,
          by rw [hcall, cr_cast_other _ _ _ (Or.inl ⟨s, rfl⟩)], rel_nil⟩
      · exact ⟨NilT, by simp [«refusal/1», hr1, Lynx.Except.guard, Lynx.Term.isMember, Erlang.erlang.«is_binary/1»], _,
          by rw [hcall, cr_cast_other _ _ _ (Or.inr ⟨i, rfl⟩)], rel_nil⟩
      · obtain ⟨w, hw, hcr⟩ := cr_cast_bin e be (Term.bitstring bs 0 pf) bs pf (Term.atom "false") rfl
        exact ⟨_, by simp [«refusal/1», hr1, Lynx.Except.guard, Lynx.Term.isMember, Erlang.erlang.«is_binary/1»], _,
          by rw [hcall, hcr], Or.inr ⟨⟨_, _, rfl⟩, w, _, hw, hbc, rfl⟩⟩
    · have hro := imp_of_cons_found be (Term.cons ty Term.nil) w c hg1
      exact ⟨Term.cons x y, by simp [«refusal/1», hr1, Lynx.Except.guard, Lynx.Term.isMember], _,
        imp_call_found _ _ _ w c hro, Or.inr ⟨⟨x, y, rfl⟩, w, c, hw, hc, rfl⟩⟩
  | _, .bool o l r ho hl hr, b, hb => by
    obtain ⟨bl, hbl⟩ := build_ex hl
    obtain ⟨br, hbr⟩ := build_ex hr
    have hbc := build_bool_eq o l r bl br hbl hbr
    obtain rfl := ok_inj (hb.symm.trans hbc)
    obtain ⟨r1, hr1, g1, hg1, hrel1⟩ := refusal_rel hl bl hbl
    obtain ⟨r2, hr2, g2, hg2, hrel2⟩ := refusal_rel hr br hbr
    rcases hrel1 with ⟨rfl, rfl⟩ | ⟨⟨x, y, rfl⟩, w, c, hw, hc, rfl⟩
    · exact ⟨r2, by simp [«refusal/1», hr1, hr2, Lynx.Except.guard, Lynx.Term.isMember], g2,
        by rw [imp_bool_nil _ _ _ hg1]; exact hg2, hrel2⟩
    · exact ⟨Term.cons x y, by simp [«refusal/1», hr1, Lynx.Except.guard, Lynx.Term.isMember], _,
        imp_bool_found _ _ _ w c hg1, Or.inr ⟨⟨x, y, rfl⟩, w, c, hw, hc, rfl⟩⟩
  | _, .neg e he, b, hb => by
    obtain ⟨be, hbe⟩ := build_ex he
    obtain rfl := ok_inj (hb.symm.trans (build_not_eq e be hbe))
    obtain ⟨r1, hr1, g1, hg1, hrel⟩ := refusal_rel he be hbe
    exact ⟨r1, by simp [«refusal/1», hr1], g1, by rw [imp_not]; exact hg1, hrel⟩
  | _, .lst es hes, b, hb => by
    obtain ⟨bs, hbs⟩ := build_all_ex hes
    obtain rfl : bs = b := (ok_inj (hb.symm.trans (build_list_eq es bs hbs))).symm
    obtain ⟨r1, hr1, g1, hg1, hrel⟩ := refusal_all_rel hes bs hbs
    refine ⟨r1, by simp [«refusal/1», hr1], g1, ?_, hrel⟩
    cases hes with
    | nil =>
      simp [«build_all/1»] at hbs; subst hbs
      rw [imp_nil]; rw [imp_of_nil] at hg1; exact hg1
    | cons t rest ht hrest =>
      obtain ⟨b1, hb1⟩ := build_ex ht
      obtain ⟨bs', hbs'⟩ := build_all_ex hrest
      simp [«build_all/1», hb1, hbs'] at hbs; subst hbs
      rw [imp_cons]; exact hg1
  | _, .cif c a b' hc ha hb', b, hb => by
    obtain ⟨bc, hbc'⟩ := build_ex hc
    obtain ⟨ba, hba⟩ := build_ex ha
    obtain ⟨bb, hbb⟩ := build_ex hb'
    have hbc := build_if_eq c a b' bc ba bb hbc' hba hbb
    obtain rfl := ok_inj (hb.symm.trans hbc)
    obtain ⟨r1, hr1, g1, hg1, hrel1⟩ := refusal_rel hc bc hbc'
    obtain ⟨r2, hr2, g2, hg2, hrel2⟩ := refusal_rel ha ba hba
    obtain ⟨r3, hr3, g3, hg3, hrel3⟩ := refusal_rel hb' bb hbb
    rcases hrel1 with ⟨rfl, rfl⟩ | ⟨⟨x, y, rfl⟩, w, c', hw, hc', rfl⟩
    · rcases hrel2 with ⟨rfl, rfl⟩ | ⟨⟨x, y, rfl⟩, w, c', hw, hc', rfl⟩
      · rcases hrel3 with ⟨rfl, rfl⟩ | ⟨⟨x, y, rfl⟩, w, c', hw, hc', rfl⟩
        · exact ⟨NilT, by simp [«refusal/1», hr1, hr2, hr3, Lynx.Except.guard, Lynx.Term.isMember], _,
            by rw [imp_call_nil _ _ _ (imp_if_ro_n bc ba bb hg1 hg2 hg3), cr_plain "if" _ _ (by simp [NoSpell]) (by simp)], rel_nil⟩
        · exact ⟨Term.cons x y, by simp [«refusal/1», hr1, hr2, hr3, Lynx.Except.guard, Lynx.Term.isMember], _,
            imp_call_found _ _ _ w c' (imp_if_ro_b bc ba bb w c' hg1 hg2 hg3), Or.inr ⟨⟨x, y, rfl⟩, w, c', hw, hc', rfl⟩⟩
      · exact ⟨Term.cons x y, by simp [«refusal/1», hr1, hr2, Lynx.Except.guard, Lynx.Term.isMember], _,
          imp_call_found _ _ _ w c' (imp_if_ro_a bc ba bb w c' hg1 hg2), Or.inr ⟨⟨x, y, rfl⟩, w, c', hw, hc', rfl⟩⟩
    · exact ⟨Term.cons x y, by simp [«refusal/1», hr1, Lynx.Except.guard, Lynx.Term.isMember], _,
        imp_call_found _ _ _ w c' (imp_if_ro_c bc ba bb w c' hg1), Or.inr ⟨⟨x, y, rfl⟩, w, c', hw, hc', rfl⟩⟩
  | _, .exi e he, b, hb => by
    obtain ⟨be, hbe⟩ := build_ex he
    obtain rfl := ok_inj (hb.symm.trans (build_exists_eq e be hbe))
    obtain ⟨r1, hr1, g1, hg1, hrel⟩ := refusal_rel he be hbe
    exact ⟨r1, by simp [«refusal/1», hr1], g1, by rw [imp_exists]; exact hg1, hrel⟩
  | _, .cus e he, b, hb => by
    obtain ⟨be, hbe⟩ := build_ex he
    obtain rfl := ok_inj (hb.symm.trans (build_custom_eq e be hbe))
    obtain ⟨r1, hr1, g1, hg1, hrel⟩ := refusal_rel he be hbe
    exact ⟨r1, by simp [«refusal/1», hr1], g1, by rw [imp_custom]; exact hg1, hrel⟩
  | _, .cas s ps d hs hps hd, b, hb => by
    obtain ⟨bs, hbs⟩ := build_ex hs
    obtain ⟨bp, hbp⟩ := build_pairs_ex hps
    have hbc := build_case_eq s ps d bs bp hbs hbp
    obtain rfl := ok_inj (hb.symm.trans hbc)
    obtain ⟨r1, hr1, g1, hg1, hrel⟩ := refusal_rel hs bs hbs
    obtain ⟨hp1, hp2⟩ := imp_pairs hps bp hbp
    have hd' := imp_leaf d hd
    have hro : ∀ g, Translate.«refusal_of/1» (Term.cons bs (Term.cons bp (Term.cons d Term.nil))) = g →
        Translate.«refusal_of/1» (Term.cons bs (Term.cons bp (Term.cons d Term.nil))) = g := fun _ h => h
    rcases hrel with ⟨rfl, rfl⟩ | ⟨⟨x, y, rfl⟩, w, c, hw, hc, rfl⟩
    · have hr : Translate.«refusal_of/1» (Term.cons bs (Term.cons bp (Term.cons d Term.nil))) = .ok NilT := by
        rw [imp_of_cons_nil _ _ hg1, imp_of_cons_nil _ _ hp1, imp_of_cons_nil _ _ hd', imp_of_nil]
      exact ⟨NilT, by simp [«refusal/1», hr1], _,
        by rw [imp_call_nil _ _ _ hr, cr_plain "strangler_case" _ _ (by simp [NoSpell]) (by simp)], rel_nil⟩
    · exact ⟨Term.cons x y, by simp [«refusal/1», hr1], _,
        imp_call_found _ _ _ w c (imp_of_cons_found _ _ w c hg1), Or.inr ⟨⟨x, y, rfl⟩, w, c, hw, hc, rfl⟩⟩
theorem refusal_all_rel : ∀ {l : Term}, TrL l → ∀ bs, «build_all/1» l = .ok bs →
    ∃ r, «refusal_all/1» l = .ok r ∧ ∃ g, Translate.«refusal_of/1» bs = .ok g ∧ Rel r g
  | _, .nil, bs, hb => by
    simp [«build_all/1»] at hb; subst hb
    exact ⟨NilT, by simp [«refusal_all/1»], _, imp_of_nil, rel_nil⟩
  | _, .cons t rest ht hrest, bs, hb => by
    obtain ⟨b1, hb1⟩ := build_ex ht
    obtain ⟨bs', hbs'⟩ := build_all_ex hrest
    simp [«build_all/1», hb1, hbs'] at hb; subst hb
    obtain ⟨r1, hr1, g1, hg1, hrel1⟩ := refusal_rel ht b1 hb1
    obtain ⟨r2, hr2, g2, hg2, hrel2⟩ := refusal_all_rel hrest bs' hbs'
    rcases hrel1 with ⟨rfl, rfl⟩ | ⟨⟨x, y, rfl⟩, w, c, hw, hc, rfl⟩
    · exact ⟨r2, by simp [«refusal_all/1», hr1, hr2, Lynx.Except.guard, Lynx.Term.isMember], g2,
        by rw [imp_of_cons_nil _ _ hg1]; exact hg2, hrel2⟩
    · exact ⟨Term.cons x y, by simp [«refusal_all/1», hr1, Lynx.Except.guard, Lynx.Term.isMember],
        _, imp_of_cons_found _ _ w c hg1, Or.inr ⟨⟨x, y, rfl⟩, w, c, hw, hc, rfl⟩⟩
end


theorem eqeq_self (a : Term) : Erlang.erlang.«=:=/2» a a = .ok Term.true := by
  simp [compareExact_self, Term.true, Lynx.Term.equalExact_eq_decide]

theorem ne_nil_of (r : Term) (h : (do let x ← Except.ok r; Erlang.erlang.«/=/2» x NilT : Except Lynx.Exception Term) = .ok Term.true) : r ≠ NilT := by
  intro e; subst e
  simp [Erlang.erlang.«/=/2», Term.true, Term.false] at h

theorem ash_expression_refuses_law (t : Term) (canonical_t : Canonical t)
    (requires : «ash_expression_refuses:requires/1» t = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «ash_expression_refuses:ensures/1» Erlang.program.fun_table depth t = .ok Term.true := by
  simp only [«ash_expression_refuses:requires/1»] at requires
  obtain ⟨h1, h2⟩ := andAlso_true_b _ _ _ requires
  have htr := tree_of t h1
  obtain ⟨b, hb⟩ := build_ex htr
  obtain ⟨r, hr, g, hg, hrel⟩ := refusal_rel htr b hb
  have hrne : r ≠ NilT := by
    rw [hr] at h2
    exact ne_nil_of r h2
  rcases hrel with ⟨rfl, _⟩ | ⟨⟨x, y, rfl⟩, w, c, hw, hc, rfl⟩
  · exact absurd rfl hrne
  · refine ⟨0, fun depth _ => ?_⟩
    simp [Lynx.apply, «ash_expression_refuses:ensures/1», hb, Translate.«ash_expression/1», hg, hr, hw, hc, eqeq_self]


abbrev ashF : Term := Term.function Bool.false "Elixir.AshStrangler.Translate" "ash_node" 1 #[]

theorem pure_ash (m : Nat) (x : Term) :
    Lynx.Dispatcher.pure (DT (m + 1)) ashF #[x] = Translate.«ash_node/1» (DT m) x := by
  simp [DT]


theorem ash_node_leaf (D : Lynx.Dispatcher) (v : Term) (h : IsLitT v) : Translate.«ash_node/1» D v = .ok v := by
  rcases h with ⟨s, rfl⟩ | ⟨i, rfl⟩ | ⟨b, pf, rfl⟩ <;>
    simp [Translate.«ash_node/1», Lynx.Term.getMapKeys]

theorem DT_succ (m : Nat) : DT (m + 1) = Lynx.Dispatcher.step Erlang.program.fun_table (some (DT m)) := rfl

theorem map_leaf (m : Nat) (v : Term) (h : IsLitT v) : Elixir.AshStrangler.Expr.«map/2» (DT (m + 2)) v ashF = .ok v := by
  have hl := ash_node_leaf (DT m) v h
  rw [DT_succ]
  rcases h with ⟨s, rfl⟩ | ⟨i, rfl⟩ | ⟨b, pf, rfl⟩ <;>
  simp [Elixir.AshStrangler.Expr.«map/2», Lynx.Dispatcher.step, Lynx.Term.getMapKeys, Lynx.Except.guard, Erlang.erlang.«is_list/1», DT] at hl ⊢ <;>
  exact hl


abbrev mapClos : Term := Term.function Bool.false "Elixir.AshStrangler.Expr" "-map/2-fun-0-" 1 #[ashF]
abbrev mapClos1 : Term := Term.function Bool.false "Elixir.AshStrangler.Expr" "-map/2-fun-1-" 1 #[ashF]

theorem map_call (m : Nat) (n args f args' res : Term)
    (hl : Elixir.Enum.«map/2» (DT (m + 1)) args mapClos = .ok args')
    (hr : Translate.«ash_node/1» (DT m) (callT n args' f) = .ok res) :
    Elixir.AshStrangler.Expr.«map/2» (DT (m + 2)) (callT n args f) ashF = .ok res := by
  rw [DT_succ]
  simp [Elixir.AshStrangler.Expr.«map/2», Lynx.Dispatcher.step, callT, Lynx.Term.getMapKeys, Lynx.Term.equalExact_eq_decide,
    Lynx.Except.guard, Erlang.erlang.«is_list/1», Erlang.erlang.«is_map/1», Erlang.maps.«update/3»,
    Lynx.Term.mapPut]
  simp only [mapClos, ashF] at hl
  rw [hl]
  simp [Lynx.Term.equalExact_eq_decide]
  exact hr


theorem ash_node_call (D : Lynx.Dispatcher) (n args f : Term) (hn : n ≠ Term.atom "strangler_case") :
    Translate.«ash_node/1» D (callT n args f) = .ok (callT n args f) := by
  simp [Translate.«ash_node/1», callT, Lynx.Term.getMapKeys, Lynx.Term.equalExact_eq_decide]
  split
  · rename_i h
    have h2 := (by simpa using h : _ ∧ n = Term.atom "strangler_case").2
    exact absurd h2 hn
  · rfl

theorem ash_node_bool (D : Lynx.Dispatcher) (o l r : Term) :
    Translate.«ash_node/1» D (boolT o l r) = .ok (boolT o l r) := by
  simp [Translate.«ash_node/1», boolT, Lynx.Term.getMapKeys, Lynx.Term.equalExact_eq_decide]

theorem ash_node_not (D : Lynx.Dispatcher) (e : Term) : Translate.«ash_node/1» D (notT e) = .ok (notT e) := by
  simp [Translate.«ash_node/1», notT, Lynx.Term.getMapKeys, Lynx.Term.equalExact_eq_decide]

theorem ash_node_exists (D : Lynx.Dispatcher) (e : Term) : Translate.«ash_node/1» D (existsT e) = .ok (existsT e) := by
  simp [Translate.«ash_node/1», existsT, Lynx.Term.getMapKeys, Lynx.Term.equalExact_eq_decide]

theorem ash_node_custom (D : Lynx.Dispatcher) (e : Term) : Translate.«ash_node/1» D (customT e) = .ok (customT e) := by
  simp [Translate.«ash_node/1», customT, Lynx.Term.getMapKeys, Lynx.Term.equalExact_eq_decide]

theorem ash_node_ref (D : Lynx.Dispatcher) (a : Term) : Translate.«ash_node/1» D (refT a) = .ok (refT a) := by
  simp [Translate.«ash_node/1», refT, Lynx.Term.getMapKeys, Lynx.Term.equalExact_eq_decide]

theorem ash_node_nil (D : Lynx.Dispatcher) : Translate.«ash_node/1» D Term.nil = .ok Term.nil := by
  simp [Translate.«ash_node/1», Lynx.Term.getMapKeys]

theorem ash_node_cons (D : Lynx.Dispatcher) (x y : Term) : Translate.«ash_node/1» D (Term.cons x y) = .ok (Term.cons x y) := by
  simp [Translate.«ash_node/1», Lynx.Term.getMapKeys]

theorem ash_node_tuple (D : Lynx.Dispatcher) (k v : Term) : Translate.«ash_node/1» D (Term.tuple #[k, v]) = .ok (Term.tuple #[k, v]) := by
  simp [Translate.«ash_node/1», Lynx.Term.getMapKeys]

theorem map_bool (m : Nat) (o l r l' r' res : Term)
    (hl : Elixir.AshStrangler.Expr.«map/2» (DT (m + 1)) l ashF = .ok l')
    (hr : Elixir.AshStrangler.Expr.«map/2» (DT (m + 1)) r ashF = .ok r')
    (hres : Translate.«ash_node/1» (DT m) (boolT o l' r') = .ok res) :
    Elixir.AshStrangler.Expr.«map/2» (DT (m + 2)) (boolT o l r) ashF = .ok res := by
  rw [DT_succ]
  simp [Elixir.AshStrangler.Expr.«map/2», Lynx.Dispatcher.step, boolT, Lynx.Term.getMapKeys, Lynx.Term.equalExact_eq_decide,
    Lynx.Except.guard, Erlang.erlang.«is_list/1», Erlang.erlang.«is_map/1», Erlang.maps.«update/3»,
    Lynx.Term.mapPut]
  rw [hl, hr]
  simp [Lynx.Term.equalExact_eq_decide]
  exact hres

theorem map_not (m : Nat) (e e' res : Term)
    (he : Elixir.AshStrangler.Expr.«map/2» (DT (m + 1)) e ashF = .ok e')
    (hres : Translate.«ash_node/1» (DT m) (notT e') = .ok res) :
    Elixir.AshStrangler.Expr.«map/2» (DT (m + 2)) (notT e) ashF = .ok res := by
  rw [DT_succ]
  simp [Elixir.AshStrangler.Expr.«map/2», Lynx.Dispatcher.step, notT, Lynx.Term.getMapKeys, Lynx.Term.equalExact_eq_decide,
    Lynx.Except.guard, Erlang.erlang.«is_list/1», Erlang.erlang.«is_map/1», Erlang.maps.«update/3»,
    Lynx.Term.mapPut]
  rw [he]
  simp [Lynx.Term.equalExact_eq_decide]
  exact hres

theorem map_exists (m : Nat) (e e' res : Term)
    (he : Elixir.AshStrangler.Expr.«map/2» (DT (m + 1)) e ashF = .ok e')
    (hres : Translate.«ash_node/1» (DT m) (existsT e') = .ok res) :
    Elixir.AshStrangler.Expr.«map/2» (DT (m + 2)) (existsT e) ashF = .ok res := by
  rw [DT_succ]
  simp [Elixir.AshStrangler.Expr.«map/2», Lynx.Dispatcher.step, existsT, Lynx.Term.getMapKeys, Lynx.Term.equalExact_eq_decide,
    Lynx.Except.guard, Erlang.erlang.«is_list/1», Erlang.erlang.«is_map/1», Erlang.maps.«update/3»,
    Lynx.Term.mapPut]
  rw [he]
  simp [Lynx.Term.equalExact_eq_decide]
  exact hres

theorem map_custom (m : Nat) (e e' res : Term)
    (he : Elixir.AshStrangler.Expr.«map/2» (DT (m + 1)) e ashF = .ok e')
    (hres : Translate.«ash_node/1» (DT m) (customT e') = .ok res) :
    Elixir.AshStrangler.Expr.«map/2» (DT (m + 2)) (customT e) ashF = .ok res := by
  rw [DT_succ]
  simp [Elixir.AshStrangler.Expr.«map/2», Lynx.Dispatcher.step, customT, Lynx.Term.getMapKeys, Lynx.Term.equalExact_eq_decide,
    Lynx.Except.guard, Erlang.erlang.«is_list/1», Erlang.erlang.«is_map/1», Erlang.maps.«update/3»,
    Lynx.Term.mapPut]
  rw [he]
  simp [Lynx.Term.equalExact_eq_decide]
  exact hres

theorem map_ref (m : Nat) (a : Term) : Elixir.AshStrangler.Expr.«map/2» (DT (m + 2)) (refT a) ashF = .ok (refT a) := by
  have hl := ash_node_ref (DT m) a
  rw [DT_succ]
  simp [Elixir.AshStrangler.Expr.«map/2», Lynx.Dispatcher.step, refT, Lynx.Term.getMapKeys, Lynx.Term.equalExact_eq_decide,
    Lynx.Except.guard, Erlang.erlang.«is_list/1», DT] at hl ⊢
  exact hl


abbrev LM (D : Lynx.Dispatcher) (l clos : Term) := Elixir.Enum.«-map/2-lists^map/1-/2» D l clos

theorem lm_nil (D : Lynx.Dispatcher) (clos : Term) (hc : clos = mapClos ∨ clos = mapClos1) : LM D Term.nil clos = .ok Term.nil := by
  rcases hc with rfl | rfl <;>
  simp [LM, Elixir.Enum.«-map/2-lists^map/1-/2», Erlang.erlang.«is_function/2», Lynx.Except.guard]

theorem lm_cons0 (m : Nat) (x y x' y' : Term)
    (hx : Elixir.AshStrangler.Expr.«map/2» (DT m) x ashF = .ok x')
    (hy : LM (DT (m + 1)) y mapClos = .ok y') :
    LM (DT (m + 1)) (Term.cons x y) mapClos = .ok (Term.cons x' y') := by
  simp [LM, Elixir.Enum.«-map/2-lists^map/1-/2», Erlang.erlang.«is_function/2», Lynx.Except.guard, DT,
    Elixir.AshStrangler.Expr.«-map/2-fun-0-/2»] at hy hx ⊢
  simp [hx, hy]

theorem lm_cons1 (m : Nat) (x y x' y' : Term)
    (hx : Elixir.AshStrangler.Expr.«map/2» (DT m) x ashF = .ok x')
    (hy : LM (DT (m + 1)) y mapClos1 = .ok y') :
    LM (DT (m + 1)) (Term.cons x y) mapClos1 = .ok (Term.cons x' y') := by
  simp [LM, Elixir.Enum.«-map/2-lists^map/1-/2», Erlang.erlang.«is_function/2», Lynx.Except.guard, DT,
    Elixir.AshStrangler.Expr.«-map/2-fun-1-/2»] at hy hx ⊢
  simp [hx, hy]

theorem enum_map_list (m : Nat) (l clos : Term) (hl : l = Term.nil ∨ ∃ x y, l = Term.cons x y) :
    Elixir.Enum.«map/2» (DT (m + 1)) l clos = LM (DT (m + 1)) l clos := by
  rcases hl with rfl | ⟨x, y, rfl⟩ <;>
  simp [Elixir.Enum.«map/2», LM, Erlang.erlang.«is_list/1», Lynx.Except.guard]


theorem map_list (m : Nat) (l l' res : Term) (hl : l = Term.nil ∨ ∃ x y, l = Term.cons x y)
    (hm : LM (DT (m + 1)) l mapClos1 = .ok l')
    (hres : Translate.«ash_node/1» (DT m) l' = .ok res) :
    Elixir.AshStrangler.Expr.«map/2» (DT (m + 2)) l ashF = .ok res := by
  have he := enum_map_list m l mapClos1 hl
  rw [DT_succ]
  rcases hl with rfl | ⟨x, y, rfl⟩ <;>
  simp [Elixir.AshStrangler.Expr.«map/2», Lynx.Dispatcher.step, Lynx.Term.getMapKeys, Lynx.Except.guard,
    Erlang.erlang.«is_list/1»] <;>
  (simp only [mapClos1, ashF, LM] at he hm ⊢; simp [he, hm, DT]; exact hres)

theorem map_tuple (m : Nat) (k v v' res : Term) (hk : IsAtom k)
    (hv : Elixir.AshStrangler.Expr.«map/2» (DT (m + 1)) v ashF = .ok v')
    (hres : Translate.«ash_node/1» (DT m) (Term.tuple #[k, v']) = .ok res) :
    Elixir.AshStrangler.Expr.«map/2» (DT (m + 2)) (Term.tuple #[k, v]) ashF = .ok res := by
  obtain ⟨s, rfl⟩ := hk
  rw [DT_succ]
  simp [Elixir.AshStrangler.Expr.«map/2», Lynx.Dispatcher.step, Lynx.Term.getMapKeys, Lynx.Except.guard,
    Erlang.erlang.«is_list/1»]
  simp [hv, DT] at *
  exact hres


theorem refusal_total {t : Term} (h : Tr t) : ∃ r, «refusal/1» t = .ok r ∧ (r = NilT ∨ ∃ x y, r = Term.cons x y) := by
  obtain ⟨b, hb⟩ := build_ex h
  obtain ⟨r, hr, g, _, hrel⟩ := refusal_rel h b hb
  refine ⟨r, hr, ?_⟩
  rcases hrel with ⟨rfl, _⟩ | ⟨hc, _⟩
  · exact Or.inl rfl
  · exact Or.inr hc

theorem refusal_all_total {l : Term} (h : TrL l) : ∃ r, «refusal_all/1» l = .ok r ∧ (r = NilT ∨ ∃ x y, r = Term.cons x y) := by
  obtain ⟨b, hb⟩ := build_all_ex h
  obtain ⟨r, hr, g, _, hrel⟩ := refusal_all_rel h b hb
  refine ⟨r, hr, ?_⟩
  rcases hrel with ⟨rfl, _⟩ | ⟨hc, _⟩
  · exact Or.inl rfl
  · exact Or.inr hc

theorem cons_ne_nil (x y : Term) : Term.cons x y ≠ NilT := by simp

theorem inv_call (n args : Term) (hn : IsAtom n) (hargs : TrL args)
    (h : «refusal/1» (Term.cons (Term.atom "call") (Term.cons n (Term.cons args Term.nil))) = .ok NilT) :
    «refusal_all/1» args = .ok NilT ∧ ∃ s, n = Term.atom s ∧ s ∉ NoSpell := by
  obtain ⟨s, rfl⟩ := hn
  obtain ⟨r1, hr1, hc1⟩ := refusal_all_total hargs
  rcases hc1 with rfl | ⟨x, y, rfl⟩
  · refine ⟨hr1, s, rfl, fun hs => ?_⟩
    simp [«refusal/1», hr1, own_listed _ _ hs, Lynx.Except.guard, Lynx.Term.isMember] at h
  · simp [«refusal/1», hr1, Lynx.Except.guard, Lynx.Term.isMember] at h

theorem inv_op (n args : Term) (hn : IsAtom n) (hargs : TrL args)
    (h : «refusal/1» (Term.cons (Term.atom "op") (Term.cons n (Term.cons args Term.nil))) = .ok NilT) :
    «refusal_all/1» args = .ok NilT ∧ ∃ s, n = Term.atom s ∧ s ∉ NoSpell := by
  obtain ⟨s, rfl⟩ := hn
  obtain ⟨r1, hr1, hc1⟩ := refusal_all_total hargs
  rcases hc1 with rfl | ⟨x, y, rfl⟩
  · refine ⟨hr1, s, rfl, fun hs => ?_⟩
    simp [«refusal/1», hr1, own_listed _ _ hs, Lynx.Except.guard, Lynx.Term.isMember] at h
  · simp [«refusal/1», hr1, Lynx.Except.guard, Lynx.Term.isMember] at h

theorem inv_cast (e ty : Term) (he : Tr e) (hty : IsLitT ty)
    (h : «refusal/1» (Term.cons (Term.atom "cast") (Term.cons e (Term.cons ty Term.nil))) = .ok NilT) :
    «refusal/1» e = .ok NilT ∧ ¬ ∃ bs pf, ty = Term.bitstring bs 0 pf := by
  obtain ⟨r1, hr1, hc1⟩ := refusal_total he
  rcases hc1 with rfl | ⟨x, y, rfl⟩
  · refine ⟨hr1, ?_⟩
    rintro ⟨bs, pf, rfl⟩
    simp [«refusal/1», hr1, Lynx.Except.guard, Lynx.Term.isMember, Erlang.erlang.«is_binary/1»] at h
  · simp [«refusal/1», hr1, Lynx.Except.guard, Lynx.Term.isMember] at h

theorem inv_bool (o l r : Term) (hl : Tr l) (hr : Tr r)
    (h : «refusal/1» (Term.cons (Term.atom "bool") (Term.cons o (Term.cons l (Term.cons r Term.nil)))) = .ok NilT) :
    «refusal/1» l = .ok NilT ∧ «refusal/1» r = .ok NilT := by
  obtain ⟨r1, hr1, hc1⟩ := refusal_total hl
  obtain ⟨r2, hr2, hc2⟩ := refusal_total hr
  rcases hc1 with rfl | ⟨x, y, rfl⟩
  · rcases hc2 with rfl | ⟨x, y, rfl⟩
    · exact ⟨hr1, hr2⟩
    · simp [«refusal/1», hr1, hr2, Lynx.Except.guard, Lynx.Term.isMember] at h
  · simp [«refusal/1», hr1, Lynx.Except.guard, Lynx.Term.isMember] at h

theorem inv_unary (tag : String) (e : Term) (he : Tr e) (ht : tag = "not" ∨ tag = "exists" ∨ tag = "custom")
    (h : «refusal/1» (Term.cons (Term.atom tag) (Term.cons e Term.nil)) = .ok NilT) : «refusal/1» e = .ok NilT := by
  obtain ⟨r1, hr1, hc1⟩ := refusal_total he
  rcases ht with rfl | rfl | rfl <;>
  rcases hc1 with rfl | ⟨x, y, rfl⟩ <;>
  simp_all [«refusal/1»]

theorem inv_list (es : Term) (hes : TrL es)
    (h : «refusal/1» (Term.cons (Term.atom "list") (Term.cons es Term.nil)) = .ok NilT) : «refusal_all/1» es = .ok NilT := by
  simpa [«refusal/1»] using h

theorem inv_if (c a b : Term) (hc : Tr c) (ha : Tr a) (hb : Tr b)
    (h : «refusal/1» (Term.cons (Term.atom "if") (Term.cons c (Term.cons a (Term.cons b Term.nil)))) = .ok NilT) :
    «refusal/1» c = .ok NilT ∧ «refusal/1» a = .ok NilT ∧ «refusal/1» b = .ok NilT := by
  obtain ⟨r1, hr1, hc1⟩ := refusal_total hc
  obtain ⟨r2, hr2, hc2⟩ := refusal_total ha
  obtain ⟨r3, hr3, hc3⟩ := refusal_total hb
  rcases hc1 with rfl | ⟨x, y, rfl⟩
  · rcases hc2 with rfl | ⟨x, y, rfl⟩
    · rcases hc3 with rfl | ⟨x, y, rfl⟩
      · exact ⟨hr1, hr2, hr3⟩
      · simp [«refusal/1», hr1, hr2, hr3, Lynx.Except.guard, Lynx.Term.isMember] at h
    · simp [«refusal/1», hr1, hr2, Lynx.Except.guard, Lynx.Term.isMember] at h
  · simp [«refusal/1», hr1, Lynx.Except.guard, Lynx.Term.isMember] at h

theorem inv_case (s ps d : Term) (hs : Tr s)
    (h : «refusal/1» (Term.cons (Term.atom "case") (Term.cons s (Term.cons ps (Term.cons d Term.nil)))) = .ok NilT) :
    «refusal/1» s = .ok NilT := by
  simpa [«refusal/1»] using h


abbrev T := Term.list

def tupT (p : Term × Term) : Term := Term.tuple #[p.1, p.2]
def cpT (p : Term × Term) : Term := Term.cons p.1 (Term.cons p.2 Term.nil)

def eqC (subj mt : Term) : Term := callT (Term.atom "==") (Term.cons subj (Term.cons mt Term.nil)) (Term.atom "true")
def ifC (c a b : Term) : Term := callT (Term.atom "if") (Term.cons c (Term.cons (kwT a b) Term.nil)) (Term.atom "false")

def chainB (subj : Term) : List (Term × Term) → Term → Term
  | [], o => o
  | p :: rest, o => ifC (eqC subj p.1) p.2 (chainB subj rest o)

abbrev caseClos (subj : Term) : Term :=
  Term.function Bool.false "Elixir.AshStrangler.Translate" "-ash_node/1-fun-0-" 2 #[subj]

theorem caseClos_gen (subj : Term) (p : Term × Term) (acc : Term) :
    Translate.«-ash_node/1-fun-0-/3» subj (tupT p) acc = .ok (ifC (eqC subj p.1) p.2 acc) := by
  simp [Translate.«-ash_node/1-fun-0-/3», tupT, ifC, eqC, callT, Translate.«call/3», kwT]

theorem fold_case (d : Nat) (subj : Term) (L : List (Term × Term)) (acc : Term) :
    Elixir.Enum.«-reduce/3-lists^foldl/2-/3» (DT (d + 1)) (T (L.map tupT)) acc (caseClos subj)
      = .ok (L.foldl (fun a p => ifC (eqC subj p.1) p.2 a) acc) := by
  induction L generalizing acc with
  | nil => simp [Elixir.Enum.«-reduce/3-lists^foldl/2-/3», Erlang.erlang.«is_function/2», Lynx.Except.guard, T]
  | cons p L ih =>
    simp only [List.map_cons, T, Term.list_cons]
    simp [Elixir.Enum.«-reduce/3-lists^foldl/2-/3», Lynx.Dispatcher.step, Lynx.Dispatcher.lookup, Lynx.Dispatcher.find,
      caseClos_gen, DT] at ih ⊢
    exact ih _


theorem reverse_gen (d : Nat) (l : List Term) :
    Elixir.Enum.«reverse/1» (Lynx.Dispatcher.ofTable Erlang.program.fun_table d) (Term.list l) = .ok (Term.list l.reverse) := by
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
  · simp [Elixir.Enum.«reverse/1»]
  · simp [Elixir.Enum.«reverse/1»]
  · simp [Elixir.Enum.«reverse/1»]
  · simp [Elixir.Enum.«reverse/1», Term.list_cons]
    rw [Erlang.lists.«reverse/2_lists»]
    simp

noncomputable def ow (d : Term) : Term := if d = Term.atom "none" then Term.atom "nil" else d

theorem foldl_chainB (subj : Term) (L : List (Term × Term)) (o : Term) :
    L.reverse.foldl (fun a p => ifC (eqC subj p.1) p.2 a) o = chainB subj L o := by
  induction L generalizing o with
  | nil => simp [chainB]
  | cons p L ih => simp [List.foldl_append, chainB, ← ih]

theorem foldl_chainB' (subj : Term) (L : List (Term × Term)) (o : Term) :
    L.reverse.foldl (fun a p => ifC (eqC subj p.1) p.2 a) o = chainB subj L o := foldl_chainB subj L o

theorem ash_case (d : Nat) (bs dd : Term) (L : List (Term × Term)) :
    Translate.«ash_node/1» (DT (d + 1))
      (callT (Term.atom "strangler_case") (Term.cons bs (Term.cons (T (L.map tupT)) (Term.cons dd Term.nil))) (Term.atom "false"))
      = .ok (chainB bs L (ow dd)) := by
  have h3 := fold_case d bs L.reverse (ow dd)
  rw [foldl_chainB'] at h3
  have hr := reverse_gen (d + 1) (L.map tupT)
  rw [← List.map_reverse] at hr
  simp [Translate.«ash_node/1», callT, Lynx.Term.getMapKeys, Lynx.Term.equalExact_eq_decide, Elixir.Enum.«reduce/3», DT]
  by_cases h : dd = Term.atom "none"
  · subst h
    simp only [List.map_reverse, T, ow, ite_true] at h3
    simp [ow, hr, T, Erlang.erlang.«==/2»]
    exact h3
  · simp only [List.map_reverse, T, ow, h, ite_false] at h3
    simp [ow, h, hr, T, Erlang.erlang.«==/2»]
    exact h3


theorem refusal_lit (v : Term) : «refusal/1» (Term.cons (Term.atom "lit") (Term.cons v Term.nil)) = .ok NilT := by
  simp [«refusal/1»]

theorem no_case_lit (v : Term) : «no_case?/1» (Term.cons (Term.atom "lit") (Term.cons v Term.nil)) = .ok Term.true := by
  simp [«no_case?/1»]

theorem chain_rel (ls bls o : Term) (hls : Tr ls) (hb : «build/1» ls = .ok bls)
    (hr : «refusal/1» ls = .ok NilT) (hn : «no_case?/1» ls = .ok Term.true) (ho : IsLitT o) :
    ∀ (L : List (Term × Term)), (∀ p ∈ L, IsLitT p.1 ∧ IsLitT p.2) →
    ∃ cc, «chain/3» ls (T (L.map cpT)) o = .ok cc ∧ Tr cc ∧ «build/1» cc = .ok (chainB bls L o) ∧
      «refusal/1» cc = .ok NilT ∧ «no_case?/1» cc = .ok Term.true := by
  intro L
  induction L with
  | nil =>
    intro _
    refine ⟨Term.cons (Term.atom "lit") (Term.cons o Term.nil), ?_, Tr.lit _ ho, ?_, refusal_lit o, no_case_lit o⟩
    · simp [«chain/3», T]
    · simp [«build/1», chainB]
  | cons p L ih =>
    intro hL
    obtain ⟨hp1, hp2⟩ := hL p (by simp)
    obtain ⟨cc', hc1, hc2, hc3, hc4, hc5⟩ := ih (fun q hq => hL q (by simp [hq]))
    have hlm : Tr (Term.cons (Term.atom "lit") (Term.cons p.1 Term.nil)) := Tr.lit _ hp1
    have hlr : Tr (Term.cons (Term.atom "lit") (Term.cons p.2 Term.nil)) := Tr.lit _ hp2
    have hargs : TrL (Term.cons ls (Term.cons (Term.cons (Term.atom "lit") (Term.cons p.1 Term.nil)) Term.nil)) :=
      TrL.cons _ _ hls (TrL.cons _ _ hlm TrL.nil)
    have hop : Tr (Term.cons (Term.atom "op") (Term.cons (Term.atom "==") (Term.cons
        (Term.cons ls (Term.cons (Term.cons (Term.atom "lit") (Term.cons p.1 Term.nil)) Term.nil)) Term.nil))) :=
      Tr.op _ _ ⟨_, rfl⟩ (by simp) (by simp) hargs
    refine ⟨Term.cons (Term.atom "if") (Term.cons (Term.cons (Term.atom "op") (Term.cons (Term.atom "==") (Term.cons
        (Term.cons ls (Term.cons (Term.cons (Term.atom "lit") (Term.cons p.1 Term.nil)) Term.nil)) Term.nil)))
        (Term.cons (Term.cons (Term.atom "lit") (Term.cons p.2 Term.nil)) (Term.cons cc' Term.nil))), ?_, Tr.cif _ _ _ hop hlr hc2, ?_, ?_, ?_⟩
    · simp only [List.map_cons, T, Term.list_cons, cpT] at hc1 ⊢
      simp [«chain/3», hc1]
    · have hbl : «build_all/1» (Term.cons ls (Term.cons (Term.cons (Term.atom "lit") (Term.cons p.1 Term.nil)) Term.nil)) =
          .ok (Term.cons bls (Term.cons p.1 Term.nil)) := by simp [«build_all/1», hb, «build/1»]
      have hbop := build_op_eq (Term.atom "==") _ _ hbl
      have hba : «build/1» (Term.cons (Term.atom "lit") (Term.cons p.2 Term.nil)) = .ok p.2 := by simp [«build/1»]
      have := build_if_eq _ _ _ _ p.2 (chainB bls L o) hbop hba hc3
      simpa [chainB, eqC, ifC] using this
    · have hall : «refusal_all/1» (Term.cons ls (Term.cons (Term.cons (Term.atom "lit") (Term.cons p.1 Term.nil)) Term.nil)) = .ok NilT := by
        simp [«refusal_all/1», hr, refusal_lit, Lynx.Except.guard, Lynx.Term.isMember]
      have hc : «refusal/1» (Term.cons (Term.atom "op") (Term.cons (Term.atom "==") (Term.cons
          (Term.cons ls (Term.cons (Term.cons (Term.atom "lit") (Term.cons p.1 Term.nil)) Term.nil)) Term.nil))) = .ok NilT := by
        simp [«refusal/1», hall, own_plain "==" _ (by simp [NoSpell]), Lynx.Except.guard, Lynx.Term.isMember]
      simp [«refusal/1», hc, refusal_lit, hc4, Lynx.Except.guard, Lynx.Term.isMember]
    · simp [«no_case?/1», «no_case_all?/1», hn, no_case_lit, hc5, Lynx.Except.andAlso]


theorem build_all_shape {l : Term} (h : TrL l) {bs : Term} (hb : «build_all/1» l = .ok bs) :
    bs = Term.nil ∨ ∃ x y, bs = Term.cons x y := by
  cases h with
  | nil => simp [«build_all/1»] at hb; exact Or.inl hb.symm
  | cons t rest ht hrest =>
    obtain ⟨b1, hb1⟩ := build_ex ht
    obtain ⟨bs', hbs'⟩ := build_all_ex hrest
    simp [«build_all/1», hb1, hbs'] at hb
    exact Or.inr ⟨_, _, hb.symm⟩

theorem pl_list : ∀ {ps : Term}, PL ps → ∃ L : List (Term × Term), ps = T (L.map cpT) ∧ ∀ p ∈ L, IsLitT p.1 ∧ IsLitT p.2
  | _, .nil => ⟨[], by simp [T], by simp⟩
  | _, .cons m r rest hm hr hrest => by
    obtain ⟨L, hL, hl⟩ := pl_list hrest
    refine ⟨(m, r) :: L, ?_, ?_⟩
    · subst hL; simp [T, cpT, Term.list_cons]
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨hm, hr⟩
      · exact hl p hp

theorem build_pairs_list (L : List (Term × Term)) : «build_pairs/1» (T (L.map cpT)) = .ok (T (L.map tupT)) := by
  induction L with
  | nil => simp [«build_pairs/1», T]
  | cons p L ih =>
    simp only [List.map_cons, T, Term.list_cons, cpT, tupT] at ih ⊢
    simp [«build_pairs/1», ih]

theorem map_tuple_other (m : Nat) (k v : Term) (hk : ¬ IsAtom k) :
    Elixir.AshStrangler.Expr.«map/2» (DT (m + 2)) (Term.tuple #[k, v]) ashF = .ok (Term.tuple #[k, v]) := by
  have hl := ash_node_tuple (DT m) k v
  rw [DT_succ]
  have : ∀ s, k ≠ Term.atom s := fun s e => hk ⟨s, e⟩
  cases k <;> simp_all [Elixir.AshStrangler.Expr.«map/2», Lynx.Dispatcher.step, Lynx.Term.getMapKeys, Lynx.Except.guard,
    Erlang.erlang.«is_list/1», DT, IsAtom]

theorem map_pair_lit (m : Nat) (k v : Term) (hk : IsLitT k) (hv : IsLitT v) :
    Elixir.AshStrangler.Expr.«map/2» (DT (m + 4)) (Term.tuple #[k, v]) ashF = .ok (Term.tuple #[k, v]) := by
  by_cases ha : IsAtom k
  · have := map_tuple (m + 2) k v v (res := Term.tuple #[k, v]) ha (map_leaf (m + 1) v hv) (ash_node_tuple _ k v)
    simpa using this
  · have := map_tuple_other (m + 2) k v ha
    simpa using this


theorem lm_pairs (m : Nat) (L : List (Term × Term)) (hL : ∀ p ∈ L, IsLitT p.1 ∧ IsLitT p.2) :
    LM (DT (m + 5)) (T (L.map tupT)) mapClos1 = .ok (T (L.map tupT)) := by
  induction L with
  | nil => simp only [List.map_nil, T]; exact lm_nil _ _ (Or.inr rfl)
  | cons p L ih =>
    obtain ⟨h1, h2⟩ := hL p (by simp)
    have ih' := ih (fun q hq => hL q (by simp [hq]))
    simp only [List.map_cons, T, Term.list_cons] at ih' ⊢
    exact lm_cons1 (m + 4) _ _ _ _ (map_pair_lit m p.1 p.2 h1 h2) ih'

theorem map_pairs (m : Nat) (L : List (Term × Term)) (hL : ∀ p ∈ L, IsLitT p.1 ∧ IsLitT p.2) :
    Elixir.AshStrangler.Expr.«map/2» (DT (m + 6)) (T (L.map tupT)) ashF = .ok (T (L.map tupT)) := by
  have hshape : T (L.map tupT) = Term.nil ∨ ∃ x y, T (L.map tupT) = Term.cons x y := by
    cases L <;> simp [T, Term.list_cons]
  have := map_list (m + 4) (T (L.map tupT)) (T (L.map tupT)) (T (L.map tupT)) hshape (lm_pairs m L hL)
    (by rcases hshape with h | ⟨x, y, h⟩ <;> rw [h]; exact ash_node_nil _; exact ash_node_cons _ _ _)
  simpa using this

theorem map_kw (m : Nat) (ba bb ba' bb' : Term)
    (ha : Elixir.AshStrangler.Expr.«map/2» (DT (m + 1)) ba ashF = .ok ba')
    (hb : Elixir.AshStrangler.Expr.«map/2» (DT (m + 1)) bb ashF = .ok bb') :
    Elixir.AshStrangler.Expr.«map/2» (DT (m + 4)) (kwT ba bb) ashF = .ok (kwT ba' bb') := by
  have hdo : Elixir.AshStrangler.Expr.«map/2» (DT (m + 2)) (Term.tuple #[Term.atom "do", ba]) ashF = .ok (Term.tuple #[Term.atom "do", ba']) :=
    map_tuple m _ _ _ _ ⟨_, rfl⟩ ha (ash_node_tuple _ _ _)
  have hel : Elixir.AshStrangler.Expr.«map/2» (DT (m + 2)) (Term.tuple #[Term.atom "else", bb]) ashF = .ok (Term.tuple #[Term.atom "else", bb']) :=
    map_tuple m _ _ _ _ ⟨_, rfl⟩ hb (ash_node_tuple _ _ _)
  have h1 : LM (DT (m + 3)) (kwT ba bb) mapClos1 = .ok (kwT ba' bb') := by
    simp only [kwT]
    exact lm_cons1 (m + 2) _ _ _ _ hdo (lm_cons1 (m + 2) _ _ _ _ hel (lm_nil _ _ (Or.inr rfl)))
  have := map_list (m + 2) (kwT ba bb) (kwT ba' bb') (kwT ba' bb') (by simp [kwT]) h1 (by simp only [kwT]; exact ash_node_cons _ _ _)
  simpa using this


theorem inv_all_cons (t rest : Term) (ht : Tr t) (hrest : TrL rest)
    (h : «refusal_all/1» (Term.cons t rest) = .ok NilT) :
    «refusal/1» t = .ok NilT ∧ «refusal_all/1» rest = .ok NilT := by
  obtain ⟨r1, hr1, hc1⟩ := refusal_total ht
  obtain ⟨r2, hr2, hc2⟩ := refusal_all_total hrest
  rcases hc1 with rfl | ⟨x, y, rfl⟩
  · rcases hc2 with rfl | ⟨x, y, rfl⟩
    · exact ⟨hr1, hr2⟩
    · simp [«refusal_all/1», hr1, hr2, Lynx.Except.guard, Lynx.Term.isMember] at h
  · simp [«refusal_all/1», hr1, Lynx.Except.guard, Lynx.Term.isMember] at h

mutual
theorem lower_all_rel : ∀ {l : Term}, TrL l → «refusal_all/1» l = .ok NilT → ∀ bs, «build_all/1» l = .ok bs →
    ∃ ll bls, «lower_all/1» l = .ok ll ∧ TrL ll ∧ «build_all/1» ll = .ok bls ∧ «refusal_all/1» ll = .ok NilT ∧
      «no_case_all?/1» ll = .ok Term.true ∧
      ∃ K, ∀ n, K ≤ n → LM (DT (n + 1)) bs mapClos = .ok bls ∧ LM (DT (n + 1)) bs mapClos1 = .ok bls
  | _, .nil, _, bs, hb => by
    simp [«build_all/1»] at hb; subst hb
    refine ⟨Term.nil, Term.nil, by simp [«lower_all/1»], TrL.nil, by simp [«build_all/1»],
      by simp [«refusal_all/1»], by simp [«no_case_all?/1»], 0, fun n _ => ⟨lm_nil _ _ (Or.inl rfl), lm_nil _ _ (Or.inr rfl)⟩⟩
  | _, .cons t rest ht hrest, hr, bs, hb => by
    obtain ⟨h1, h2⟩ := inv_all_cons t rest ht hrest hr
    obtain ⟨b1, hb1⟩ := build_ex ht
    obtain ⟨bs', hbs'⟩ := build_all_ex hrest
    simp [«build_all/1», hb1, hbs'] at hb; subst hb
    obtain ⟨lt, bl, hl1, hl2, hl3, hl4, hl5, K1, hK1⟩ := lower_rel ht h1 b1 hb1
    obtain ⟨ll, bls, hs1, hs2, hs3, hs4, hs5, K2, hK2⟩ := lower_all_rel hrest h2 bs' hbs'
    refine ⟨Term.cons lt ll, Term.cons bl bls, by simp [«lower_all/1», hl1, hs1], TrL.cons _ _ hl2 hs2,
      by simp [«build_all/1», hl3, hs3], ?_, ?_, max K1 K2, fun n hn => ?_⟩
    · simp [«refusal_all/1», hl4, hs4, Lynx.Except.guard, Lynx.Term.isMember]
    · simp [«no_case_all?/1», hl5, hs5, Lynx.Except.andAlso]
    · obtain ⟨hm0, hm1⟩ := hK2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
      have hx := hK1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
      exact ⟨lm_cons0 n _ _ _ _ hx hm0, lm_cons1 n _ _ _ _ hx hm1⟩
theorem lower_rel : ∀ {t : Term}, Tr t → «refusal/1» t = .ok NilT → ∀ b, «build/1» t = .ok b →
    ∃ lt bl, «lower/1» t = .ok lt ∧ Tr lt ∧ «build/1» lt = .ok bl ∧ «refusal/1» lt = .ok NilT ∧
      «no_case?/1» lt = .ok Term.true ∧ ∃ K, ∀ n, K ≤ n → Elixir.AshStrangler.Expr.«map/2» (DT n) b ashF = .ok bl
  | _, .ref a ha, _, b, hb => by
    have hb' : «build/1» (Term.cons (Term.atom "ref") (Term.cons a Term.nil)) = .ok (refT a) := by simp [«build/1», refT]
    obtain rfl := ok_inj (hb.symm.trans hb')
    refine ⟨_, refT a, by simp [«lower/1»], Tr.ref a ha, hb', by simp [«refusal/1»], by simp [«no_case?/1»], 2, fun n hn => ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    exact map_ref m a
  | _, .lit v hv, _, b, hb => by
    have hb' : «build/1» (Term.cons (Term.atom "lit") (Term.cons v Term.nil)) = .ok v := by simp [«build/1»]
    obtain rfl := ok_inj (hb.symm.trans hb')
    refine ⟨_, b, by simp [«lower/1»], Tr.lit b hv, hb', refusal_lit b, no_case_lit b, 2, fun n hn => ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    exact map_leaf m b hv
  | _, .call n args hn h1 h2 hargs, hr, b, hb => by
    obtain ⟨hrall, s, rfl, hsn⟩ := inv_call n args hn hargs hr
    obtain ⟨bs, hbs⟩ := build_all_ex hargs
    have hbc := build_call_eq (Term.atom s) args bs hbs
    obtain rfl := ok_inj (hb.symm.trans hbc)
    obtain ⟨ll, bls, hl1, hl2, hl3, hl4, hl5, K, hK⟩ := lower_all_rel hargs hrall bs hbs
    have hbc' := build_call_eq (Term.atom s) ll bls hl3
    refine ⟨Term.cons (Term.atom "call") (Term.cons (Term.atom s) (Term.cons ll Term.nil)),
      callT (Term.atom s) bls (Term.atom "false"), by simp [«lower/1», hl1], Tr.call _ _ ⟨_, rfl⟩ h1 h2 hl2, hbc', ?_, ?_,
      K + 2, fun n hn => ?_⟩
    · simp [«refusal/1», hl4, own_plain _ _ hsn, Lynx.Except.guard, Lynx.Term.isMember]
    · simp [«no_case?/1», hl5]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      have hmap : Elixir.Enum.«map/2» (DT (m + 1)) bs mapClos = .ok bls := by
        rw [enum_map_list m bs mapClos (build_all_shape hargs hbs)]; exact (hK m (by omega)).1
      exact map_call m _ _ _ bls _ hmap (ash_node_call _ _ _ _ h1)
  | _, .op n args hn h1 h2 hargs, hr, b, hb => by
    obtain ⟨hrall, s, rfl, hsn⟩ := inv_op n args hn hargs hr
    obtain ⟨bs, hbs⟩ := build_all_ex hargs
    have hbc := build_op_eq (Term.atom s) args bs hbs
    obtain rfl := ok_inj (hb.symm.trans hbc)
    obtain ⟨ll, bls, hl1, hl2, hl3, hl4, hl5, K, hK⟩ := lower_all_rel hargs hrall bs hbs
    have hbc' := build_op_eq (Term.atom s) ll bls hl3
    refine ⟨Term.cons (Term.atom "op") (Term.cons (Term.atom s) (Term.cons ll Term.nil)),
      callT (Term.atom s) bls (Term.atom "true"), by simp [«lower/1», hl1], Tr.op _ _ ⟨_, rfl⟩ h1 h2 hl2, hbc', ?_, ?_,
      K + 2, fun n hn => ?_⟩
    · simp [«refusal/1», hl4, own_plain _ _ hsn, Lynx.Except.guard, Lynx.Term.isMember]
    · simp [«no_case?/1», hl5]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      have hmap : Elixir.Enum.«map/2» (DT (m + 1)) bs mapClos = .ok bls := by
        rw [enum_map_list m bs mapClos (build_all_shape hargs hbs)]; exact (hK m (by omega)).1
      exact map_call m _ _ _ bls _ hmap (ash_node_call _ _ _ _ h1)
  | _, .cast e ty he hty, hr, b, hb => by
    obtain ⟨hre, hnb⟩ := inv_cast e ty he hty hr
    obtain ⟨be, hbe⟩ := build_ex he
    have hbc := build_cast_eq e ty be hbe
    obtain rfl := ok_inj (hb.symm.trans hbc)
    obtain ⟨le, ble, hl1, hl2, hl3, hl4, hl5, K, hK⟩ := lower_rel he hre be hbe
    have hbc' := build_cast_eq le ty ble hl3
    refine ⟨Term.cons (Term.atom "cast") (Term.cons le (Term.cons ty Term.nil)),
      callT (Term.atom "type") (Term.cons ble (Term.cons ty Term.nil)) (Term.atom "false"),
      by simp [«lower/1», hl1], Tr.cast _ _ hl2 hty, hbc', ?_, ?_, max K 2 + 2, fun n hn => ?_⟩
    · have hnbin : Erlang.erlang.«is_binary/1» ty = .ok Term.false := by
        rcases hty with ⟨s, rfl⟩ | ⟨i, rfl⟩ | ⟨bs, pf, rfl⟩
        · simp [Erlang.erlang.«is_binary/1»]
        · simp [Erlang.erlang.«is_binary/1»]
        · exact absurd ⟨bs, pf, rfl⟩ hnb
      simp [«refusal/1», hl4, hnbin, Lynx.Except.guard, Lynx.Term.isMember]
    · simp [«no_case?/1», hl5]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      have hx := hK m (by have := Nat.le_max_left K 2; omega)
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by have := Nat.le_max_right K 2; omega⟩
      have hty' := map_leaf m' ty hty
      have hmap : Elixir.Enum.«map/2» (DT (m' + 2 + 1)) (Term.cons be (Term.cons ty Term.nil)) mapClos =
          .ok (Term.cons ble (Term.cons ty Term.nil)) := by
        rw [enum_map_list (m' + 2) _ mapClos (Or.inr ⟨_, _, rfl⟩)]
        exact lm_cons0 (m' + 2) _ _ _ _ hx (lm_cons0 (m' + 2) _ _ _ _ hty' (lm_nil _ _ (Or.inl rfl)))
      exact map_call (m' + 2) _ _ _ _ _ hmap (ash_node_call _ _ _ _ (by simp))
  | _, .bool o l r ho hl hr', hr, b, hb => by
    obtain ⟨hrl, hrr⟩ := inv_bool o l r hl hr' hr
    obtain ⟨bl, hbl⟩ := build_ex hl
    obtain ⟨br, hbr⟩ := build_ex hr'
    have hbc := build_bool_eq o l r bl br hbl hbr
    obtain rfl := ok_inj (hb.symm.trans hbc)
    obtain ⟨ll, bll, hl1, hl2, hl3, hl4, hl5, K1, hK1⟩ := lower_rel hl hrl bl hbl
    obtain ⟨lr, blr, hr1, hr2, hr3, hr4, hr5, K2, hK2⟩ := lower_rel hr' hrr br hbr
    have hbc' := build_bool_eq o ll lr bll blr hl3 hr3
    refine ⟨Term.cons (Term.atom "bool") (Term.cons o (Term.cons ll (Term.cons lr Term.nil))), boolT o bll blr,
      by simp [«lower/1», hl1, hr1], Tr.bool _ _ _ ho hl2 hr2, hbc', ?_, ?_, max K1 K2 + 2, fun n hn => ?_⟩
    · simp [«refusal/1», hl4, hr4, Lynx.Except.guard, Lynx.Term.isMember]
    · simp [«no_case?/1», hl5, hr5, Lynx.Except.andAlso]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      exact map_bool m _ _ _ bll blr _ (hK1 _ (by have := Nat.le_max_left K1 K2; omega))
        (hK2 _ (by have := Nat.le_max_right K1 K2; omega)) (ash_node_bool _ _ _ _)
  | _, .neg e he, hr, b, hb => by
    have hre := inv_unary "not" e he (Or.inl rfl) hr
    obtain ⟨be, hbe⟩ := build_ex he
    obtain rfl := ok_inj (hb.symm.trans (build_not_eq e be hbe))
    obtain ⟨le, ble, hl1, hl2, hl3, hl4, hl5, K, hK⟩ := lower_rel he hre be hbe
    refine ⟨Term.cons (Term.atom "not") (Term.cons le Term.nil), notT ble, by simp [«lower/1», hl1], Tr.neg _ hl2,
      build_not_eq le ble hl3, by simp [«refusal/1», hl4], by simp [«no_case?/1», hl5], K + 2, fun n hn => ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    exact map_not m _ _ _ (hK _ (by omega)) (ash_node_not _ _)
  | _, .exi e he, hr, b, hb => by
    have hre := inv_unary "exists" e he (Or.inr (Or.inl rfl)) hr
    obtain ⟨be, hbe⟩ := build_ex he
    obtain rfl := ok_inj (hb.symm.trans (build_exists_eq e be hbe))
    obtain ⟨le, ble, hl1, hl2, hl3, hl4, hl5, K, hK⟩ := lower_rel he hre be hbe
    refine ⟨Term.cons (Term.atom "exists") (Term.cons le Term.nil), existsT ble, by simp [«lower/1», hl1], Tr.exi _ hl2,
      build_exists_eq le ble hl3, by simp [«refusal/1», hl4], by simp [«no_case?/1», hl5], K + 2, fun n hn => ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    exact map_exists m _ _ _ (hK _ (by omega)) (ash_node_exists _ _)
  | _, .cus e he, hr, b, hb => by
    have hre := inv_unary "custom" e he (Or.inr (Or.inr rfl)) hr
    obtain ⟨be, hbe⟩ := build_ex he
    obtain rfl := ok_inj (hb.symm.trans (build_custom_eq e be hbe))
    obtain ⟨le, ble, hl1, hl2, hl3, hl4, hl5, K, hK⟩ := lower_rel he hre be hbe
    refine ⟨Term.cons (Term.atom "custom") (Term.cons le Term.nil), customT ble, by simp [«lower/1», hl1], Tr.cus _ hl2,
      build_custom_eq le ble hl3, by simp [«refusal/1», hl4], by simp [«no_case?/1», hl5], K + 2, fun n hn => ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    exact map_custom m _ _ _ (hK _ (by omega)) (ash_node_custom _ _)
  | _, .lst es hes, hr, b, hb => by
    have hrall := inv_list es hes hr
    obtain ⟨bs, hbs⟩ := build_all_ex hes
    obtain rfl : bs = b := (ok_inj (hb.symm.trans (build_list_eq es bs hbs))).symm
    obtain ⟨ll, bls, hl1, hl2, hl3, hl4, hl5, K, hK⟩ := lower_all_rel hes hrall bs hbs
    refine ⟨Term.cons (Term.atom "list") (Term.cons ll Term.nil), bls, by simp [«lower/1», hl1], Tr.lst _ hl2,
      build_list_eq ll bls hl3, by simp [«refusal/1», hl4], by simp [«no_case?/1», hl5], K + 2, fun n hn => ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    have hsh := build_all_shape hl2 hl3
    exact map_list m bs bls bls (build_all_shape hes hbs) (hK m (by omega)).2
      (by rcases hsh with h | ⟨x, y, h⟩ <;> rw [h]; exact ash_node_nil _; exact ash_node_cons _ _ _)
  | _, .cif c a b' hc ha hb', hr, b, hb => by
    obtain ⟨hr1, hr2, hr3⟩ := inv_if c a b' hc ha hb' hr
    obtain ⟨bc, hbc'⟩ := build_ex hc
    obtain ⟨ba, hba⟩ := build_ex ha
    obtain ⟨bb, hbb⟩ := build_ex hb'
    have hbe := build_if_eq c a b' bc ba bb hbc' hba hbb
    obtain rfl := ok_inj (hb.symm.trans hbe)
    obtain ⟨lc, blc, hl1, hl2, hl3, hl4, hl5, K1, hK1⟩ := lower_rel hc hr1 bc hbc'
    obtain ⟨la, bla, ha1, ha2, ha3, ha4, ha5, K2, hK2⟩ := lower_rel ha hr2 ba hba
    obtain ⟨lb, blb, hb1, hb2, hb3, hb4, hb5, K3, hK3⟩ := lower_rel hb' hr3 bb hbb
    have hbe' := build_if_eq lc la lb blc bla blb hl3 ha3 hb3
    refine ⟨Term.cons (Term.atom "if") (Term.cons lc (Term.cons la (Term.cons lb Term.nil))),
      callT (Term.atom "if") (Term.cons blc (Term.cons (kwT bla blb) Term.nil)) (Term.atom "false"),
      by simp [«lower/1», hl1, ha1, hb1], Tr.cif _ _ _ hl2 ha2 hb2, hbe', ?_, ?_, max (max K1 K2) K3 + 6, fun n hn => ?_⟩
    · simp [«refusal/1», hl4, ha4, hb4, Lynx.Except.guard, Lynx.Term.isMember]
    · simp [«no_case?/1», hl5, ha5, hb5, Lynx.Except.andAlso]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
      have e1 := Nat.le_max_left K1 K2
      have e2 := Nat.le_max_right K1 K2
      have e3 := Nat.le_max_left (max K1 K2) K3
      have e4 := Nat.le_max_right (max K1 K2) K3
      have hx := hK1 (m + 4) (by omega)
      have hkw := map_kw m ba bb bla blb (hK2 (m + 1) (by omega)) (hK3 (m + 1) (by omega))
      have hmap : Elixir.Enum.«map/2» (DT (m + 4 + 1)) (Term.cons bc (Term.cons (kwT ba bb) Term.nil)) mapClos =
          .ok (Term.cons blc (Term.cons (kwT bla blb) Term.nil)) := by
        rw [enum_map_list (m + 4) _ mapClos (Or.inr ⟨_, _, rfl⟩)]
        exact lm_cons0 (m + 4) _ _ _ _ hx (lm_cons0 (m + 4) _ _ _ _ hkw (lm_nil _ _ (Or.inl rfl)))
      exact map_call (m + 4) _ _ _ _ _ hmap (ash_node_call _ _ _ _ (by simp))
  | _, .cas s ps d hs hps hd, hr, b, hb => by
    have hrs := inv_case s ps d hs hr
    obtain ⟨bs, hbs⟩ := build_ex hs
    obtain ⟨L, hpsL, hL⟩ := pl_list hps
    subst hpsL
    have hbp := build_pairs_list L
    have hbe := build_case_eq s _ d bs _ hbs hbp
    obtain rfl := ok_inj (hb.symm.trans hbe)
    obtain ⟨ls, bls, hl1, hl2, hl3, hl4, hl5, K, hK⟩ := lower_rel hs hrs bs hbs
    have hod : IsLitT (ow d) := by
      unfold ow
      split
      · exact Or.inl ⟨_, rfl⟩
      · exact hd
    obtain ⟨cc, hc1, hc2, hc3, hc4, hc5⟩ := chain_rel ls bls (ow d) hl2 hl3 hl4 hl5 hod L hL
    have hlow : «lower/1» (Term.cons (Term.atom "case") (Term.cons s (Term.cons (T (L.map cpT)) (Term.cons d Term.nil)))) = .ok cc := by
      by_cases h : d = Term.atom "none"
      · subst h; simp only [ow, ite_true] at hc1; simp [«lower/1», hl1, Erlang.erlang.«==/2», hc1]
      · simp only [ow, h, ite_false] at hc1; simp [«lower/1», hl1, Erlang.erlang.«==/2», h, hc1]
    refine ⟨cc, chainB bls L (ow d), hlow, hc2, hc3, hc4, hc5, max K 6 + 2, fun n hn => ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    have e1 := Nat.le_max_left K 6
    have e2 := Nat.le_max_right K 6
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 6 := ⟨m - 6, by omega⟩
    have hx := hK (m' + 6) (by omega)
    have hbpmap := map_pairs m' L hL
    have hdmap := map_leaf (m' + 4) d hd
    have hmap : Elixir.Enum.«map/2» (DT (m' + 6 + 1)) (Term.cons bs (Term.cons (T (L.map tupT)) (Term.cons d Term.nil))) mapClos =
        .ok (Term.cons bls (Term.cons (T (L.map tupT)) (Term.cons d Term.nil))) := by
      rw [enum_map_list (m' + 6) _ mapClos (Or.inr ⟨_, _, rfl⟩)]
      exact lm_cons0 (m' + 6) _ _ _ _ hx (lm_cons0 (m' + 6) _ _ _ _ hbpmap (lm_cons0 (m' + 6) _ _ _ _ hdmap (lm_nil _ _ (Or.inl rfl))))
    exact map_call (m' + 6) _ _ _ _ _ hmap (ash_case (m' + 5) bls d L)
end


theorem eq_nil_of (r : Term) (h : (Erlang.erlang.«==/2» r NilT) = .ok Term.true) : r = NilT := by
  revert h
  cases r <;> simp [Erlang.erlang.«==/2», Term.true, Term.false, Lynx.Term.equal_eq_decide]

theorem ash_expression_rewrites_law (t : Term) (canonical_t : Canonical t)
    (requires : «ash_expression_rewrites:requires/1» t = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «ash_expression_rewrites:ensures/1» Erlang.program.fun_table depth t = .ok Term.true := by
  simp only [«ash_expression_rewrites:requires/1»] at requires
  obtain ⟨h1, h2⟩ := andAlso_true_b _ _ _ requires
  have htr := tree_of t h1
  obtain ⟨b, hb⟩ := build_ex htr
  obtain ⟨r, hr, g, hg, hrel⟩ := refusal_rel htr b hb
  have hr0 : r = NilT := by
    rw [hr] at h2
    exact eq_nil_of r (by simpa using h2)
  subst hr0
  have hg0 : g = NilT := by
    rcases hrel with ⟨_, h⟩ | ⟨⟨x, y, h⟩, _⟩
    · exact h
    · exact absurd h (by simp)
  subst hg0
  obtain ⟨lt, bl, hl1, hl2, hl3, hl4, hl5, K, hK⟩ := lower_rel htr hr b hb
  refine ⟨K, fun depth hd => ?_⟩
  have hm := hK depth hd
  simp [Lynx.apply, «ash_expression_rewrites:ensures/1», hb, Translate.«ash_expression/1», hg, hm, hl1, hl3, hl4, hl5,
    «clean?/1», eqeq_self, Lynx.Except.andAlso, Erlang.erlang.«==/2»]


theorem mapget_hit (a L : Term) :
    Elixir.Map.«get/2» (Term.map (Lynx.Term.mapPutAll [] [(a, L)])) a = .ok L := by
  simp [Elixir.Map.«get/2», Elixir.Map.«get/3», Lynx.Term.mapPutAll, Lynx.Term.mapPut, Lynx.Term.getMapKeys, compareExact_self]

theorem mapget_miss (sa sb : String) (L : Term) (h : sa ≠ sb) :
    Elixir.Map.«get/2» (Term.map (Lynx.Term.mapPutAll [] [(Term.atom sa, L)])) (Term.atom sb) = .ok (Term.atom "nil") := by
  simp [Elixir.Map.«get/2», Elixir.Map.«get/3», Lynx.Term.mapPutAll, Lynx.Term.mapPut, Lynx.Term.getMapKeys,
    Lynx.Term.equalExact_eq_decide, h, Ne.symm h]


def LT (f : Term) : Term := Term.map
  [(Term.atom "__struct__", Term.atom "Elixir.AshStrangler.Lens"), (Term.atom "attribute", Term.atom "nil"),
   (Term.atom "because", Term.atom "nil"), (Term.atom "entry", Term.atom "nil"), (Term.atom "invertible", Term.atom "nil"),
   (Term.atom "opaque?", Term.atom "false"), (Term.atom "read_only?", Term.atom "false"), (Term.atom "sources", Term.atom "nil"),
   (Term.atom "subtypes", Term.nil), (Term.atom "type", Term.atom "nil"), (Term.atom "writes", Term.atom "nil"),
   (Term.atom "forward", f), (Term.atom "combinator", Term.atom "rename")]

theorem lens_eq (f : Term) : «lens/1» f = .ok (LT f) := by simp [«lens/1», LT]

theorem se_ref (D : Lynx.Dispatcher) (column dir : Term) (hc : IsAtom column) :
    Translate.«sort_entry/2» D (LT (refT column)) dir = .ok (Term.tuple #[Term.atom "ok", Term.tuple #[column, dir]]) := by
  obtain ⟨sc, rfl⟩ := hc
  simp [Translate.«sort_entry/2», LT, refT, Lynx.Term.getMapKeys, Lynx.Term.equalExact_eq_decide,
    Elixir.AshStrangler.Expr.«simple_reference/1»]

theorem se_err (D : Lynx.Dispatcher) (f dir g : Term)
    (hs : Elixir.AshStrangler.Expr.«simple_reference/1» f = .ok (Term.atom "error"))
    (he : Translate.«ash_expression/1» D f = .ok (Term.tuple #[Term.atom "error", g])) :
    Translate.«sort_entry/2» D (LT f) dir = .ok (Term.tuple #[Term.atom "error", g]) := by
  simp [Translate.«sort_entry/2», LT, Lynx.Term.getMapKeys, Lynx.Term.equalExact_eq_decide, hs, he]

theorem se_ok (D : Lynx.Dispatcher) (f dir e : Term)
    (hs : Elixir.AshStrangler.Expr.«simple_reference/1» f = .ok (Term.atom "error"))
    (he : Translate.«ash_expression/1» D f = .ok (Term.tuple #[Term.atom "ok", e])) :
    Translate.«sort_entry/2» D (LT f) dir = .ok (Term.tuple #[Term.atom "ok", Term.tuple #[e, dir]]) := by
  simp [Translate.«sort_entry/2», LT, Lynx.Term.getMapKeys, Lynx.Term.equalExact_eq_decide, hs, he]

theorem sort_one_ok (D : Lynx.Dispatcher) (a f dir entry : Term) (ha : IsAtom a) (hf : f ≠ Term.atom "nil")
    (h : Translate.«sort_entry/2» D (LT f) dir = .ok (Term.tuple #[Term.atom "ok", entry])) :
    Translate.«sort/2» D (Term.map (Lynx.Term.mapPutAll [] [(a, LT f)])) (Term.list [Term.tuple #[a, dir]])
      = .ok (Term.tuple #[Term.atom "ok", Term.list [entry]]) := by
  obtain ⟨sa, rfl⟩ := ha
  simp only [LT] at h ⊢
  simp [Translate.«sort/2», Translate.«sort_entries/2», Translate.«field_name/1», Translate.«fetch_lens/2», mapget_hit, h, Lynx.Term.getMapKeys, Lynx.Term.equalExact_eq_decide, hf, Lynx.Except.guard, Lynx.Except.tryWith_ok,
    Erlang.erlang.«==/2», Erlang.erlang.«not/1», Erlang.erlang.«map_get/2», Lynx.Except.orElse, Erlang.erlang.«=:=/2»]


theorem sort_one_err (D : Lynx.Dispatcher) (a f dir g : Term) (ha : IsAtom a) (hf : f ≠ Term.atom "nil")
    (h : Translate.«sort_entry/2» D (LT f) dir = .ok (Term.tuple #[Term.atom "error", g])) :
    Translate.«sort/2» D (Term.map (Lynx.Term.mapPutAll [] [(a, LT f)])) (Term.list [Term.tuple #[a, dir]])
      = .ok (Term.tuple #[Term.atom "error", Term.tuple #[Term.atom "untranslatable", g]]) := by
  obtain ⟨sa, rfl⟩ := ha
  simp only [LT] at h ⊢
  simp [Translate.«sort/2», Translate.«sort_entries/2», Translate.«field_name/1», Translate.«fetch_lens/2», mapget_hit, h,
    Lynx.Term.getMapKeys, Lynx.Term.equalExact_eq_decide, hf, Lynx.Except.guard, Lynx.Except.tryWith_ok,
    Erlang.erlang.«==/2», Erlang.erlang.«not/1», Erlang.erlang.«map_get/2», Lynx.Except.orElse, Erlang.erlang.«=:=/2»]

theorem sort_simple_reference_law (a column direction : Term) (ca : Canonical a) (cc : Canonical column) (cd : Canonical direction)
    (requires : «sort_simple_reference:requires/3» a column direction = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «sort_simple_reference:ensures/3» Erlang.program.fun_table depth a column direction = .ok Term.true := by
  simp only [«sort_simple_reference:requires/3»] at requires
  obtain ⟨h12, h3⟩ := andAlso_true_b _ _ _ requires
  obtain ⟨h1, h2⟩ := andAlso_true_b _ _ _ h12
  have ha := atom_of _ h1
  have hc := atom_of _ h2
  refine ⟨0, fun depth _ => ?_⟩
  have hs := sort_one_ok (DT depth) a (refT column) direction (Term.tuple #[column, direction]) ha (by simp [refT])
    (se_ref _ column direction hc)
  simp only [DT, LT, refT] at hs
  simp [Lynx.apply, «sort_simple_reference:ensures/3», «lens/1», hs, eqeq_self]

theorem sort_unknown_field_law (a b t direction : Term) (ca : Canonical a) (cb : Canonical b) (ct : Canonical t)
    (cd : Canonical direction)
    (requires : «sort_unknown_field:requires/4» a b t direction = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «sort_unknown_field:ensures/4» Erlang.program.fun_table depth a b t direction = .ok Term.true := by
  simp only [«sort_unknown_field:requires/4»] at requires
  obtain ⟨hX, hd⟩ := andAlso_true_b _ _ _ requires
  obtain ⟨hY, htree⟩ := andAlso_true_b _ _ _ hX
  obtain ⟨hZ, hne⟩ := andAlso_true_b _ _ _ hY
  obtain ⟨ha, hb⟩ := andAlso_true_b _ _ _ hZ
  obtain ⟨sa, rfl⟩ := atom_of _ ha
  obtain ⟨sb, rfl⟩ := atom_of _ hb
  have hsne : sa ≠ sb := by
    intro e; subst e
    simp [Erlang.erlang.«/=/2», Term.true, Term.false] at hne
  obtain ⟨bt, hbt⟩ := build_ex (tree_of t htree)
  refine ⟨0, fun depth _ => ?_⟩
  simp [Lynx.apply, «sort_unknown_field:ensures/4», hbt, lens_eq, mapget_miss sa sb _ hsne, Translate.«sort/2»,
    Translate.«sort_entries/2», Translate.«field_name/1», Translate.«fetch_lens/2», eqeq_self, Lynx.Term.getMapKeys]


theorem ae_refused (D : Lynx.Dispatcher) (b w c : Term) (hg : Translate.«refusal/1» b = .ok (Term.tuple #[w, c])) :
    Translate.«ash_expression/1» D b = .ok (Term.tuple #[Term.atom "error", Term.tuple #[w, c]]) := by
  simp [Translate.«ash_expression/1», hg]

theorem ae_ok (D : Lynx.Dispatcher) (b bl : Term) (hg : Translate.«refusal/1» b = .ok NilT)
    (hm : Elixir.AshStrangler.Expr.«map/2» D b ashF = .ok bl) :
    Translate.«ash_expression/1» D b = .ok (Term.tuple #[Term.atom "ok", bl]) := by
  simp [Translate.«ash_expression/1», hg, hm]

theorem sr_error : ∀ {t : Term}, Tr t → (¬ ∃ a, t = Term.cons (Term.atom "ref") (Term.cons a Term.nil)) → ∀ bt, «build/1» t = .ok bt →
    Elixir.AshStrangler.Expr.«simple_reference/1» bt = .ok (Term.atom "error") := by
  intro t ht hnr bt hb
  cases ht with
  | ref a ha => exact absurd ⟨a, rfl⟩ hnr
  | lit v hv =>
    simp [«build/1»] at hb; subst hb
    rcases hv with ⟨s, rfl⟩ | ⟨i, rfl⟩ | ⟨b, pf, rfl⟩ <;> simp [Elixir.AshStrangler.Expr.«simple_reference/1», Lynx.Term.getMapKeys]
  | call n args hn h1 h2 hargs =>
    obtain ⟨bs, hbs⟩ := build_all_ex hargs
    obtain rfl := ok_inj (hb.symm.trans (build_call_eq n args bs hbs))
    simp [Elixir.AshStrangler.Expr.«simple_reference/1», callT, Lynx.Term.getMapKeys, Lynx.Term.equalExact_eq_decide]
  | op n args hn h1 h2 hargs =>
    obtain ⟨bs, hbs⟩ := build_all_ex hargs
    obtain rfl := ok_inj (hb.symm.trans (build_op_eq n args bs hbs))
    simp [Elixir.AshStrangler.Expr.«simple_reference/1», callT, Lynx.Term.getMapKeys, Lynx.Term.equalExact_eq_decide]
  | cast e ty he hty =>
    obtain ⟨be, hbe⟩ := build_ex he
    obtain rfl := ok_inj (hb.symm.trans (build_cast_eq e ty be hbe))
    simp [Elixir.AshStrangler.Expr.«simple_reference/1», callT, Lynx.Term.getMapKeys, Lynx.Term.equalExact_eq_decide]
  | bool o l r ho hl hr =>
    obtain ⟨bl, hbl⟩ := build_ex hl
    obtain ⟨br, hbr⟩ := build_ex hr
    obtain rfl := ok_inj (hb.symm.trans (build_bool_eq o l r bl br hbl hbr))
    simp [Elixir.AshStrangler.Expr.«simple_reference/1», boolT, Lynx.Term.getMapKeys, Lynx.Term.equalExact_eq_decide]
  | neg e he =>
    obtain ⟨be, hbe⟩ := build_ex he
    obtain rfl := ok_inj (hb.symm.trans (build_not_eq e be hbe))
    simp [Elixir.AshStrangler.Expr.«simple_reference/1», notT, Lynx.Term.getMapKeys, Lynx.Term.equalExact_eq_decide]
  | lst es hes =>
    obtain ⟨bs, hbs⟩ := build_all_ex hes
    obtain rfl : bs = bt := (ok_inj (hb.symm.trans (build_list_eq es bs hbs))).symm
    rcases build_all_shape hes hbs with rfl | ⟨x, y, rfl⟩ <;>
      simp [Elixir.AshStrangler.Expr.«simple_reference/1», Lynx.Term.getMapKeys]
  | cif c a b' hc ha hb' =>
    obtain ⟨bc, hbc⟩ := build_ex hc
    obtain ⟨ba, hba⟩ := build_ex ha
    obtain ⟨bb, hbb⟩ := build_ex hb'
    obtain rfl := ok_inj (hb.symm.trans (build_if_eq c a b' bc ba bb hbc hba hbb))
    simp [Elixir.AshStrangler.Expr.«simple_reference/1», callT, Lynx.Term.getMapKeys, Lynx.Term.equalExact_eq_decide]
  | exi e he =>
    obtain ⟨be, hbe⟩ := build_ex he
    obtain rfl := ok_inj (hb.symm.trans (build_exists_eq e be hbe))
    simp [Elixir.AshStrangler.Expr.«simple_reference/1», existsT, Lynx.Term.getMapKeys, Lynx.Term.equalExact_eq_decide]
  | cus e he =>
    obtain ⟨be, hbe⟩ := build_ex he
    obtain rfl := ok_inj (hb.symm.trans (build_custom_eq e be hbe))
    simp [Elixir.AshStrangler.Expr.«simple_reference/1», customT, Lynx.Term.getMapKeys, Lynx.Term.equalExact_eq_decide]
  | cas s ps d hs hps hd =>
    obtain ⟨bs, hbs⟩ := build_ex hs
    obtain ⟨bp, hbp⟩ := build_pairs_ex hps
    obtain rfl := ok_inj (hb.symm.trans (build_case_eq s ps d bs bp hbs hbp))
    simp [Elixir.AshStrangler.Expr.«simple_reference/1», callT, Lynx.Term.getMapKeys, Lynx.Term.equalExact_eq_decide]


theorem build_ne_nil : ∀ {t : Term}, Tr t → (t ≠ Term.cons (Term.atom "lit") (Term.cons (Term.atom "nil") Term.nil)) →
    ∀ bt, «build/1» t = .ok bt → bt ≠ Term.atom "nil" := by
  intro t ht hne bt hb
  cases ht with
  | ref a ha => simp [«build/1»] at hb; subst hb; simp
  | lit v hv => simp [«build/1»] at hb; subst hb; intro e; subst e; exact hne rfl
  | call n args hn h1 h2 hargs =>
    obtain ⟨bs, hbs⟩ := build_all_ex hargs
    obtain rfl := ok_inj (hb.symm.trans (build_call_eq n args bs hbs)); simp [callT]
  | op n args hn h1 h2 hargs =>
    obtain ⟨bs, hbs⟩ := build_all_ex hargs
    obtain rfl := ok_inj (hb.symm.trans (build_op_eq n args bs hbs)); simp [callT]
  | cast e ty he hty =>
    obtain ⟨be, hbe⟩ := build_ex he
    obtain rfl := ok_inj (hb.symm.trans (build_cast_eq e ty be hbe)); simp [callT]
  | bool o l r ho hl hr =>
    obtain ⟨bl, hbl⟩ := build_ex hl
    obtain ⟨br, hbr⟩ := build_ex hr
    obtain rfl := ok_inj (hb.symm.trans (build_bool_eq o l r bl br hbl hbr)); simp [boolT]
  | neg e he =>
    obtain ⟨be, hbe⟩ := build_ex he
    obtain rfl := ok_inj (hb.symm.trans (build_not_eq e be hbe)); simp [notT]
  | lst es hes =>
    obtain ⟨bs, hbs⟩ := build_all_ex hes
    obtain rfl : bs = bt := (ok_inj (hb.symm.trans (build_list_eq es bs hbs))).symm
    rcases build_all_shape hes hbs with rfl | ⟨x, y, rfl⟩ <;> simp
  | cif c a b' hc ha hb' =>
    obtain ⟨bc, hbc⟩ := build_ex hc
    obtain ⟨ba, hba⟩ := build_ex ha
    obtain ⟨bb, hbb⟩ := build_ex hb'
    obtain rfl := ok_inj (hb.symm.trans (build_if_eq c a b' bc ba bb hbc hba hbb)); simp [callT]
  | exi e he =>
    obtain ⟨be, hbe⟩ := build_ex he
    obtain rfl := ok_inj (hb.symm.trans (build_exists_eq e be hbe)); simp [existsT]
  | cus e he =>
    obtain ⟨be, hbe⟩ := build_ex he
    obtain rfl := ok_inj (hb.symm.trans (build_custom_eq e be hbe)); simp [customT]
  | cas s ps d hs hps hd =>
    obtain ⟨bs, hbs⟩ := build_ex hs
    obtain ⟨bp, hbp⟩ := build_pairs_ex hps
    obtain rfl := ok_inj (hb.symm.trans (build_case_eq s ps d bs bp hbs hbp)); simp [callT]

theorem sort_forward_expression_law (a t direction : Term) (ca : Canonical a) (ct : Canonical t) (cd : Canonical direction)
    (requires : «sort_forward_expression:requires/3» a t direction = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «sort_forward_expression:ensures/3» Erlang.program.fun_table depth a t direction = .ok Term.true := by
  simp only [«sort_forward_expression:requires/3»] at requires
  obtain ⟨hX, hd⟩ := andAlso_true_b _ _ _ requires
  obtain ⟨hW, hnn⟩ := andAlso_true_b _ _ _ hX
  obtain ⟨hY, hnb⟩ := andAlso_true_b _ _ _ hW
  obtain ⟨ha, htree⟩ := andAlso_true_b _ _ _ hY
  have haa := atom_of _ ha
  have htr := tree_of t htree
  have hnr : ¬ ∃ x, t = Term.cons (Term.atom "ref") (Term.cons x Term.nil) := by
    rintro ⟨x, rfl⟩
    simp [«bare_ref?/1», Erlang.erlang.«not/1», Term.true, Term.false] at hnb
  have hnl : t ≠ Term.cons (Term.atom "lit") (Term.cons (Term.atom "nil") Term.nil) := by
    rintro rfl
    simp [«nil_lit?/1», Erlang.erlang.«not/1», Term.true, Term.false] at hnn
  obtain ⟨bt, hbt⟩ := build_ex htr
  have hsr := sr_error htr hnr bt hbt
  obtain ⟨r, hr, g, hg, hrel⟩ := refusal_rel htr bt hbt
  have hbtn := build_ne_nil htr hnl bt hbt
  rcases hrel with ⟨rfl, rfl⟩ | ⟨⟨x, y, rfl⟩, w, c, hw, hc, rfl⟩
  · obtain ⟨lt, bl, hl1, hl2, hl3, hl4, hl5, K, hK⟩ := lower_rel htr hr bt hbt
    refine ⟨K, fun depth hdepth => ?_⟩
    have hae := ae_ok (DT depth) bt bl hg (hK depth hdepth)
    have hse := se_ok (DT depth) bt direction bl hsr hae
    have hs := sort_one_ok (DT depth) a bt direction (Term.tuple #[bl, direction]) haa hbtn hse
    simp only [DT, LT] at hs
    simp [Lynx.apply, «sort_forward_expression:ensures/3», hbt, lens_eq, hs, hr, hl1, hl3, eqeq_self, LT,
      Erlang.erlang.«==/2»]
  · refine ⟨0, fun depth _ => ?_⟩
    have hae := ae_refused (DT depth) bt w c hg
    have hse := se_err (DT depth) bt direction (Term.tuple #[w, c]) hsr hae
    have hs := sort_one_err (DT depth) a bt direction (Term.tuple #[w, c]) haa hbtn hse
    simp only [DT, LT] at hs
    simp [Lynx.apply, «sort_forward_expression:ensures/3», hbt, lens_eq, hs, hr, hw, hc, eqeq_self, LT,
      Erlang.erlang.«==/2»]

end Elixir.AshStrangler.TranslateRefusal

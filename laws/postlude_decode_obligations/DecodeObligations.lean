-- SPDX-FileCopyrightText: 2026 Luke Galea
--
-- SPDX-License-Identifier: MIT

module
public import Lynx
public import Elixir.AshStrangler.Obligations
public import Erlang.program
public import LensCommon
import Lynx.Runner.Elab
@[expose] public section

set_option maxHeartbeats 8000000
set_option maxRecDepth 200000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace Elixir.AshStrangler.ObligationsRT
open Lynx Lynx.Term

/-- Only the same atom is equal to an atom; `Compare.lean` states this with the atom on the right. -/
@[simp] theorem cmp_atom_left (name : String) (b : Term) :
    Lynx.Term.compare ((Term.atom name).fuel b) (Term.atom name) b = Ordering.eq ↔ b = Term.atom name := by
  cases b <;> rw [Lynx.Term.compare_step] <;> simp [Lynx.Term.Compare.compareStep] <;> exact eq_comm

theorem cov_fun (d : Nat) (a b x : Int) :
    Elixir.AshStrangler.Obligations.«-covered/2-fun-0-/2» (Lynx.Dispatcher.ofTable Erlang.program.fun_table d) (Term.list [Term.integer a, Term.integer b]) (Term.integer x) =
    .ok (Term.atom (if x = a ∨ x = b then "true" else "false")) := by
  simp [Elixir.AshStrangler.Obligations.«-covered/2-fun-0-/2», Elixir.Enum.«__in__/2»]
  rw [Erlang.lists.«member/2_list»]
  by_cases h : x = a ∨ x = b <;> simp [h, Term.true, Term.false, Lynx.Term.compareExact_integers]

def domT : Option (Int × Int) → Term
  | none => Term.atom "nil"
  | some (x, y) => Term.list [Term.integer x, Term.integer y]

def covT : Option (Int × Int) → Int → Int → Term
  | none, _, _ => Term.atom "unbounded"
  | some (x, y), a, b =>
    if x = a ∨ x = b then
      (if y = a ∨ y = b then Term.atom "ok" else Term.tuple #[Term.atom "missing", Term.list [Term.integer y]])
    else
      (if y = a ∨ y = b then Term.tuple #[Term.atom "missing", Term.list [Term.integer x]]
       else Term.tuple #[Term.atom "missing", Term.list [Term.integer x, Term.integer y]])

theorem covered_gen (d : Nat) (dom : Option (Int × Int)) (a b : Int) :
    Elixir.AshStrangler.Obligations.«covered/2» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 14)) (domT dom) (Term.list [Term.integer a, Term.integer b]) =
    .ok (covT dom a b) := by
  rcases dom with _ | ⟨x, y⟩
  · simp [domT, covT, Elixir.AshStrangler.Obligations.«covered/2»]
  · simp only [domT, covT]
    simp [Elixir.AshStrangler.Obligations.«covered/2», Elixir.Enum.«reject/2», Elixir.Enum.«reject_list/2», cov_fun]
    rw [cov_fun, cov_fun]
    by_cases hx : x = a ∨ x = b <;> by_cases hy : y = a ∨ y = b <;> simp [hx, hy]

theorem exeqeq_int (a b : Int) :
    Erlang.erlang.«=:=/2» (Term.integer a) (Term.integer b) = .ok (Term.atom (if a = b then "true" else "false")) := by
  by_cases h : a = b <;> simp [Erlang.erlang.«=:=/2», h, Term.true, Term.false]

def collT (l1 l2 m1 m2 : Int) : Term :=
  if m1 = m2 then Term.tuple #[Term.atom "collisions", Term.list [Term.tuple #[Term.integer m1, Term.list [Term.integer l1, Term.integer l2]]]] else Term.atom "ok"

theorem collisions_2 (d : Nat) (l1 l2 m1 m2 : Int) :
    Elixir.AshStrangler.Obligations.«collisions/1» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 14))
      (Term.list [Term.tuple #[Term.integer l1, Term.integer m1], Term.tuple #[Term.integer l2, Term.integer m2]]) =
    .ok (collT l1 l2 m1 m2) := by
  simp [Elixir.AshStrangler.Obligations.«collisions/1», Elixir.AshStrangler.Obligations.«group_by_modern/2», Elixir.AshStrangler.Obligations.«add_legacy/3», Elixir.Enum.«filter/2»]
  by_cases h : m2 = m1
  · subst h
    simp (config := {decide := true}) [collT, Elixir.Enum.«filter_list/2», Elixir.AshStrangler.Obligations.«-collisions/1-fun-0-/1», Erlang.erlang.«++/2», Erlang.erlang.«length/1», Erlang.erlang.«>/2», Erlang.erlang.«is_list/1»]
  · simp [collT, h, Elixir.Enum.«filter_list/2», Elixir.AshStrangler.Obligations.«-collisions/1-fun-0-/1», Erlang.erlang.«length/1», Erlang.erlang.«>/2», Erlang.erlang.«is_list/1», Ne.symm h]

abbrev pairsT (l1 l2 m1 m2 : Int) : Term := Term.list [Term.tuple #[Term.integer l1, Term.integer m1], Term.tuple #[Term.integer l2, Term.integer m2]]

theorem dv_eq (d : Nat) (l1 l2 m1 m2 : Int) (dl ml : Option (Int × Int)) :
    Elixir.AshStrangler.Obligations.«decode_verdict/3» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 14))
      (pairsT l1 l2 m1 m2) (domT dl) (domT ml) =
    .ok (Term.map [(Term.atom "get_total", covT dl l1 l2), (Term.atom "put_total", covT ml m1 m2), (Term.atom "put_get", collT l1 l2 m1 m2)]) := by
  simp [pairsT, Elixir.AshStrangler.Obligations.«decode_verdict/3», Elixir.Enum.«map/2», Elixir.Enum.«-map/2-lists^map/1-/2», Elixir.AshStrangler.Obligations.«-decode_verdict/3-fun-0-/1», Elixir.AshStrangler.Obligations.«-decode_verdict/3-fun-1-/1», Erlang.erlang.«element/2», Erlang.erlang.«is_function/2», covered_gen, collisions_2]
  have e1 : (Term.integer l1).cons ((Term.integer l2).cons Term.nil) = Term.list [Term.integer l1, Term.integer l2] := rfl
  have e2 : (Term.integer m1).cons ((Term.integer m2).cons Term.nil) = Term.list [Term.integer m1, Term.integer m2] := rfl
  rw [e1, e2, covered_gen, covered_gen, collisions_2]
  rfl

theorem eq_tuple_atom (a : Array Term) (s : String) :
    Lynx.Term.equal ((Term.tuple a).fuel (Term.atom s)) (Term.tuple a) (Term.atom s) = Bool.false := by
  simp [Lynx.Term.equal_eq_decide]

def inB (x a b : Int) : Bool := decide (x = a ∨ x = b)

def errB (dl ml : Option (Int × Int)) (l1 l2 m1 m2 : Int) : Bool :=
  (match dl with | none => false | some (x, y) => !(inB x l1 l2 && inB y l1 l2)) ||
  (match ml with | none => true | some (x, y) => !(inB x m1 m2 && inB y m1 m2)) || decide (m1 = m2)

theorem derr (dl ml : Option (Int × Int)) (l1 l2 m1 m2 : Int) :
    Elixir.AshStrangler.Obligations.«decode_errors?/1»
      (Term.map [(Term.atom "get_total", covT dl l1 l2), (Term.atom "put_total", covT ml m1 m2), (Term.atom "put_get", collT l1 l2 m1 m2)]) =
    .ok (Term.atom (if errB dl ml l1 l2 m1 m2 then "true" else "false")) := by
  rcases dl with _ | ⟨x, y⟩ <;> rcases ml with _ | ⟨u, v⟩
  · by_cases hc : m1 = m2 <;> simp [Elixir.AshStrangler.Obligations.«decode_errors?/1», covT, collT, errB, inB, Erlang.erlang.«/=/2», Lynx.Term.getMapKeys, eq_tuple_atom, hc]
  · by_cases hc : m1 = m2
    · subst hc
      by_cases hu : u = m1 <;> by_cases hv : v = m1 <;> simp [Elixir.AshStrangler.Obligations.«decode_errors?/1», covT, collT, errB, inB, Erlang.erlang.«/=/2», Lynx.Term.getMapKeys, eq_tuple_atom, hu, hv]
    · by_cases hu : u = m1 ∨ u = m2 <;> by_cases hv : v = m1 ∨ v = m2 <;> simp [Elixir.AshStrangler.Obligations.«decode_errors?/1», covT, collT, errB, inB, Erlang.erlang.«/=/2», Lynx.Term.getMapKeys, eq_tuple_atom, hu, hv, hc]
  · by_cases hx : x = l1 ∨ x = l2 <;> by_cases hy : y = l1 ∨ y = l2 <;> by_cases hc : m1 = m2 <;> simp [Elixir.AshStrangler.Obligations.«decode_errors?/1», covT, collT, errB, inB, Erlang.erlang.«/=/2», Lynx.Term.getMapKeys, eq_tuple_atom, hx, hy, hc]
  · by_cases hx : x = l1 ∨ x = l2 <;> by_cases hy : y = l1 ∨ y = l2
    all_goals by_cases hc : m1 = m2
    all_goals first
      | (subst hc; by_cases hu : u = m1 <;> by_cases hv : v = m1 <;> simp [Elixir.AshStrangler.Obligations.«decode_errors?/1», covT, collT, errB, inB, Erlang.erlang.«/=/2», Lynx.Term.getMapKeys, eq_tuple_atom, hx, hy, hu, hv])
      | (by_cases hu : u = m1 ∨ u = m2 <;> by_cases hv : v = m1 ∨ v = m2 <;> simp [Elixir.AshStrangler.Obligations.«decode_errors?/1», covT, collT, errB, inB, Erlang.erlang.«/=/2», Lynx.Term.getMapKeys, eq_tuple_atom, hx, hy, hu, hv, hc])

end Elixir.AshStrangler.ObligationsRT

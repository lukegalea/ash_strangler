-- SPDX-FileCopyrightText: 2026 Luke Galea
--
-- SPDX-License-Identifier: MIT

module
public import Lynx
public import Elixir.AshStrangler.Eval
public import Elixir.AshStrangler.Lens
public import Erlang.program
public import LensCommon
public import LensDecode
@[expose] public section

set_option maxHeartbeats 8000000
set_option maxRecDepth 200000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Elixir.AshStrangler.LensRT

open Lynx Lynx.Term
def renEntry : Term := Term.map [(Term.atom "__spark_metadata__", Term.atom "nil"), (Term.atom "__struct__", Term.atom "Elixir.AshStrangler.Map"), (Term.atom "attribute", Term.atom "a"), (Term.atom "because", Term.atom "nil"), (Term.atom "from", Term.atom "c"), (Term.atom "read_only?", Term.atom "false"), (Term.atom "zone", Term.atom "nil")]
def renL : Term := Term.map [(Term.atom "__struct__", Term.atom "Elixir.AshStrangler.Lens"), (Term.atom "opaque?", Term.atom "false"), (Term.atom "read_only?", Term.atom "false"), (Term.atom "subtypes", Term.nil), (Term.atom "attribute", Term.atom "a"), (Term.atom "entry", renEntry), (Term.atom "combinator", Term.atom "rename"), (Term.atom "forward", (refT "c")), (Term.atom "writes", Term.cons (Term.tuple #[atom "c", (refT "a")]) Term.nil), (Term.atom "invertible", Term.atom "yes"), (Term.atom "type", Term.atom "identity"), (Term.atom "because", Term.atom "nil"), (Term.atom "sources", Term.cons (Term.tuple #[Term.nil, atom "c"]) Term.nil)]
def negEntry : Term := Term.map [(Term.atom "__spark_metadata__", Term.atom "nil"), (Term.atom "__struct__", Term.atom "Elixir.AshStrangler.Negate"), (Term.atom "attribute", Term.atom "a"), (Term.atom "because", Term.atom "nil"), (Term.atom "from", Term.atom "c"), (Term.atom "read_only?", Term.atom "false")]
def negL : Term := Term.map [(Term.atom "__struct__", Term.atom "Elixir.AshStrangler.Lens"), (Term.atom "opaque?", Term.atom "false"), (Term.atom "read_only?", Term.atom "false"), (Term.atom "subtypes", Term.nil), (Term.atom "attribute", Term.atom "a"), (Term.atom "entry", negEntry), (Term.atom "combinator", Term.atom "negate"), (Term.atom "forward", notT (refT "c")), (Term.atom "writes", Term.cons (Term.tuple #[atom "c", notT (refT "a")]) Term.nil), (Term.atom "invertible", Term.atom "yes"), (Term.atom "type", Term.atom "transformation"), (Term.atom "because", Term.atom "nil"), (Term.atom "sources", Term.cons (Term.tuple #[Term.nil, atom "c"]) Term.nil)]
def affEntry (m k : Int) : Term := Term.map [(Term.atom "__struct__", Term.atom "Elixir.AshStrangler.Affine"), (Term.atom "__spark_metadata__", Term.atom "nil"), (Term.atom "because", Term.atom "nil"), (Term.atom "read_only?", Term.atom "false"), (Term.atom "attribute", Term.atom "a"), (Term.atom "from", Term.atom "c"), (Term.atom "multiply", Term.integer m), (Term.atom "add", Term.integer k)]
def affL (m k : Int) : Term := Term.map [(Term.atom "__struct__", Term.atom "Elixir.AshStrangler.Lens"), (Term.atom "opaque?", Term.atom "false"), (Term.atom "read_only?", Term.atom "false"), (Term.atom "subtypes", Term.nil), (Term.atom "attribute", Term.atom "a"), (Term.atom "entry", affEntry m k), (Term.atom "combinator", Term.atom "affine"), (Term.atom "forward", callT "+" (Term.list [callT "*" (Term.list [refT "c", Term.integer m]) "true", Term.integer k]) "true"), (Term.atom "writes", Term.cons (Term.tuple #[atom "c", callT "/" (Term.list [callT "-" (Term.list [refT "a", Term.integer k]) "true", Term.integer m]) "true"]) Term.nil), (Term.atom "invertible", Term.atom "yes"), (Term.atom "type", Term.atom "transformation"), (Term.atom "because", Term.atom "nil"), (Term.atom "sources", Term.cons (Term.tuple #[Term.nil, atom "c"]) Term.nil)]
theorem ren_lens_eq :
    Elixir.AshStrangler.Lens.«rename_lens/1» (Term.map [(Term.atom "__spark_metadata__", Term.atom "nil"), (Term.atom "__struct__", Term.atom "Elixir.AshStrangler.Map"), (Term.atom "attribute", Term.atom "a"), (Term.atom "because", Term.atom "nil"), (Term.atom "from", Term.atom "c"), (Term.atom "read_only?", Term.atom "false"), (Term.atom "zone", Term.atom "nil")]) = .ok renL := by
  simp (config := {maxSteps := 600000}) [Elixir.AshStrangler.Lens.«negate_lens/1», Elixir.AshStrangler.Lens.«rename_lens/1», Elixir.AshStrangler.Lens.«affine_lens/1», Elixir.AshStrangler.Lens.«decode_lens/2», Elixir.AshStrangler.Lens.«map_lens_struct/7», Elixir.AshStrangler.Lens.«classify/1», Elixir.AshStrangler.Lens.«not_expr/1», Elixir.AshStrangler.Lens.«call/3», Elixir.AshStrangler.Lens.«column_ref/1», Elixir.AshStrangler.Lens.«attr_ref/1», Lynx.Term.getMapKeys, Lynx.Term.list, renEntry, renL, negEntry, negL, affEntry, affL, decEntry, decL, scT, refT, notT, callT, Elixir.Enum.«map/2», Elixir.Enum.«-map/2-lists^map/1-/2», Elixir.AshStrangler.Lens.«-decode_lens/2-fun-0-/1», Elixir.AshStrangler.Lens.«-decode_lens/2-fun-1-/1», Elixir.AshStrangler.Lens.«call/2», Erlang.erlang.«is_function/2», Lynx.Except.tryWith_ok]

theorem neg_lens_eq :
    Elixir.AshStrangler.Lens.«negate_lens/1» (Term.map [(Term.atom "__spark_metadata__", Term.atom "nil"), (Term.atom "__struct__", Term.atom "Elixir.AshStrangler.Negate"), (Term.atom "attribute", Term.atom "a"), (Term.atom "because", Term.atom "nil"), (Term.atom "from", Term.atom "c"), (Term.atom "read_only?", Term.atom "false")]) = .ok negL := by
  simp (config := {maxSteps := 600000}) [Elixir.AshStrangler.Lens.«negate_lens/1», Elixir.AshStrangler.Lens.«rename_lens/1», Elixir.AshStrangler.Lens.«affine_lens/1», Elixir.AshStrangler.Lens.«decode_lens/2», Elixir.AshStrangler.Lens.«map_lens_struct/7», Elixir.AshStrangler.Lens.«classify/1», Elixir.AshStrangler.Lens.«not_expr/1», Elixir.AshStrangler.Lens.«call/3», Elixir.AshStrangler.Lens.«column_ref/1», Elixir.AshStrangler.Lens.«attr_ref/1», Lynx.Term.getMapKeys, Lynx.Term.list, renEntry, renL, negEntry, negL, affEntry, affL, decEntry, decL, scT, refT, notT, callT, Elixir.Enum.«map/2», Elixir.Enum.«-map/2-lists^map/1-/2», Elixir.AshStrangler.Lens.«-decode_lens/2-fun-0-/1», Elixir.AshStrangler.Lens.«-decode_lens/2-fun-1-/1», Elixir.AshStrangler.Lens.«call/2», Erlang.erlang.«is_function/2», Lynx.Except.tryWith_ok]

theorem aff_lens_eq (m k : Int) :
    Elixir.AshStrangler.Lens.«affine_lens/1» (Term.map [(Term.atom "__struct__", Term.atom "Elixir.AshStrangler.Affine"), (Term.atom "__spark_metadata__", Term.atom "nil"), (Term.atom "because", Term.atom "nil"), (Term.atom "read_only?", Term.atom "false"), (Term.atom "attribute", Term.atom "a"), (Term.atom "from", Term.atom "c"), (Term.atom "multiply", Term.integer m), (Term.atom "add", Term.integer k)]) = .ok (affL m k) := by
  simp (config := {maxSteps := 600000}) [Elixir.AshStrangler.Lens.«negate_lens/1», Elixir.AshStrangler.Lens.«rename_lens/1», Elixir.AshStrangler.Lens.«affine_lens/1», Elixir.AshStrangler.Lens.«decode_lens/2», Elixir.AshStrangler.Lens.«map_lens_struct/7», Elixir.AshStrangler.Lens.«classify/1», Elixir.AshStrangler.Lens.«not_expr/1», Elixir.AshStrangler.Lens.«call/3», Elixir.AshStrangler.Lens.«column_ref/1», Elixir.AshStrangler.Lens.«attr_ref/1», Lynx.Term.getMapKeys, Lynx.Term.list, renEntry, renL, negEntry, negL, affEntry, affL, decEntry, decL, scT, refT, notT, callT, Elixir.Enum.«map/2», Elixir.Enum.«-map/2-lists^map/1-/2», Elixir.AshStrangler.Lens.«-decode_lens/2-fun-0-/1», Elixir.AshStrangler.Lens.«-decode_lens/2-fun-1-/1», Elixir.AshStrangler.Lens.«call/2», Erlang.erlang.«is_function/2», Lynx.Except.tryWith_ok]

def Plain (x : Term) : Prop :=
  Lynx.Term.getMapKeys [Term.atom "__struct__"] x ≠ [Term.atom "Elixir.Ash.NotLoaded"] ∧
  Lynx.Term.getMapKeys [Term.atom "__struct__"] x ≠ [Term.atom "Elixir.Ash.ForbiddenField"]

theorem fetch_plain (D : Lynx.Dispatcher) (name : String) (x : Term) (hx : Plain x) :
    Elixir.AshStrangler.Eval.«fetch!/2» D (Term.map [(Term.atom name, x)]) (Term.tuple #[Term.nil, Term.atom name]) = .ok x := by
  obtain ⟨h1, h2⟩ := hx
  simp [Elixir.AshStrangler.Eval.«fetch!/2», Erlang.maps.«find/2», Lynx.Term.mapLookup]


theorem forbidden_plain (name : String) (x : Term) (hx : Plain x) :
    Elixir.AshStrangler.Eval.«forbidden/2» (Term.map [(Term.atom name, x)]) (Term.tuple #[Term.nil, Term.atom name]) = .ok (Term.atom "nil") := by
  obtain ⟨h1, h2⟩ := hx
  simp [Elixir.AshStrangler.Eval.«forbidden/2», Elixir.Map.«get/2», Elixir.Map.«get/3», Erlang.maps.«find/2», Lynx.Term.mapLookup, Lynx.Term.getMapKeys_single]

theorem ee_atom (g : Term) (s : String) : Lynx.Term.equalExact (g.fuel (Term.atom s)) g (Term.atom s) = Bool.true ↔ g = Term.atom s := by
  rw [Lynx.Term.equalExact_iff]
  cases g <;> simp [Lynx.Term.compareExact_eq_atom]

theorem plain_of (x : Term)
    (h : (do
      let k ←
        (fun {lynxValue : Type}
            (lynxBody : (Unit → Except Lynx.Exception lynxValue) → Except Lynx.Exception lynxValue)
            (lynxNext : Unit → Except Lynx.Exception lynxValue) =>
          lynxBody lynxNext)
        (fun lynxMatchNext =>
          match (generalizing := false) x with
          | lynxMap88 =>
            match (Lynx.Term.getMapKeys [Lynx.Term.atom "__struct__"] lynxMap88) with
            | [g] =>
              Lynx.Except.guard (Erlang.erlang.«=:=/2» g (Lynx.Term.atom "Elixir.Ash.NotLoaded"))
                (fun _ => pure (Lynx.Term.atom "true")) lynxMatchNext
            | _ => lynxMatchNext ())
        (fun (_ : Unit) =>
          match (generalizing := false) x with
          | _12 => pure (Lynx.Term.atom "false"))
      (match k with
        | Lynx.Term.atom "false" =>
          (fun {lynxValue : Type}
            (lynxBody : (Unit → Except Lynx.Exception lynxValue) → Except Lynx.Exception lynxValue)
            (lynxNext : Unit → Except Lynx.Exception lynxValue) =>
          lynxBody lynxNext)
          (fun lynxMatchNext =>
            match (generalizing := false) x with
            | lynxMap110 =>
              match (Lynx.Term.getMapKeys [Lynx.Term.atom "__struct__"] lynxMap110) with
              | [g'] =>
                Lynx.Except.guard
                  (Erlang.erlang.«=:=/2» g' (Lynx.Term.atom "Elixir.Ash.ForbiddenField"))
                  (fun _ => pure (Lynx.Term.atom "false")) lynxMatchNext
              | _ => lynxMatchNext ())
          (fun (_ : Unit) =>
            match (generalizing := false) x with
            | _15 => pure (Lynx.Term.atom "true"))
        | Lynx.Term.atom "true" => pure (Lynx.Term.atom "false")
        | _v_3 =>
          Except.error
            (Lynx.Exception.error
              (Lynx.Term.tuple #[Lynx.Term.atom "badbool", Lynx.Term.atom "or", _v_3]))) : Except Lynx.Exception Lynx.Term)
      = .ok Lynx.Term.true) : Plain x := by
  unfold Plain
  rcases hg : Lynx.Term.getMapKeys [Term.atom "__struct__"] x with _ | ⟨a, _ | ⟨b, rest⟩⟩
  · simp
  · by_cases h1 : a = Term.atom "Elixir.Ash.NotLoaded"
    · simp [hg, Lynx.Except.guard, ee_atom, h1, Erlang.erlang.«=:=/2»] at h
    · by_cases h2 : a = Term.atom "Elixir.Ash.ForbiddenField"
      · simp [hg, Lynx.Except.guard, ee_atom, h1, h2, Erlang.erlang.«=:=/2»] at h
      · simp [h1, h2]
  · simp

theorem ren_fwd (d : Nat) (x : Term) (hx : Plain x) :
    Elixir.AshStrangler.Eval.«forward/3» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 12)) renL (Term.map [(Term.atom "c", x)]) optsT = .ok x := by
  simp (config := {maxSteps := 600000}) [renL, Elixir.AshStrangler.Lens.«negate_lens/1», Elixir.AshStrangler.Lens.«rename_lens/1», Elixir.AshStrangler.Lens.«affine_lens/1», Elixir.AshStrangler.Lens.«decode_lens/2», Elixir.AshStrangler.Lens.«map_lens_struct/7», Elixir.AshStrangler.Lens.«classify/1», Elixir.AshStrangler.Lens.«not_expr/1», Elixir.AshStrangler.Lens.«call/3», Elixir.AshStrangler.Lens.«column_ref/1», Elixir.AshStrangler.Lens.«attr_ref/1», Lynx.Term.getMapKeys,
    Elixir.AshStrangler.Eval.«forward/3», Elixir.AshStrangler.Eval.«put/3», Elixir.Enum.«find_value/2», Elixir.Enum.«find_value/3», Elixir.Keyword.«get_lazy/3», Elixir.Enum.«find_value_list/3», Elixir.AshStrangler.Eval.«context/2», Erlang.erlang.«is_function/2», Erlang.erlang.«is_atom/1», Erlang.erlang.«is_list/1», Erlang.erlang.«=:=/2», Erlang.lists.«keyfind/3», Lynx.Except.andAlso, Lynx.Except.orElse,
    eval_succ, Elixir.AshStrangler.Eval.«eval/2», Lynx.Dispatcher.step, Elixir.AshStrangler.Eval.«not3/1», Erlang.erlang.«not/1»,
    Elixir.AshStrangler.Eval.«-forward/3-fun-0-/2», Elixir.AshStrangler.Eval.«-forward/3-fun-1-/2», Elixir.AshStrangler.Eval.«-put/3-fun-0-/2», Elixir.AshStrangler.Eval.«-put/3-fun-1-/2», fetch_plain _ _ _ hx, forbidden_plain _ _ hx, Elixir.Keyword.«get/2», Elixir.Keyword.«get/3», Elixir.Enum.«map/2», Elixir.Enum.«-map/2-lists^map/1-/2», Lynx.Term.mapLookup, Lynx.Term.mapPut, Lynx.Except.tryWith_ok, Lynx.Except.tryWith_error, Erlang.maps.«find/2», Erlang.maps.«put/3», Elixir.Map.«get/2», Elixir.Map.«get/3», Erlang.erlang.«==/2», Erlang.erlang.«/=/2», arith_mul, arith_add, arith_sub, Elixir.AshStrangler.Eval.«-eval/2-fun-7-/3», Elixir.AshStrangler.Eval.«-eval/2-fun-8-/2», Elixir.AshStrangler.Eval.«-eval/2-fun-9-/2», Elixir.AshStrangler.Eval.«-eval/2-fun-4-/3», Elixir.AshStrangler.Eval.«compare/3», Elixir.AshStrangler.Eval.«normalize/1», Elixir.AshStrangler.Eval.«order/2», Elixir.Enum.«find_value/3», Elixir.Enum.«find_value_list/3», Lynx.Term.list, arith_mul, arith_add, arith_sub, arith_nl, Lynx.Term.list, scT, refT, notT, callT, optsT, optsP]

theorem ren_put (d : Nat) (opts v : Term) (hv : Plain v) (ho : opts = optsT ∨ ∃ P, opts = optsP P) :
    Elixir.AshStrangler.Eval.«put/3» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 12)) renL (Term.map [(Term.atom "a", v)]) opts = .ok (Term.tuple #[Term.atom "ok", Term.list [Term.tuple #[Term.atom "c", v]]]) := by
  rcases ho with rfl | ⟨P, rfl⟩ <;> simp (config := {maxSteps := 600000}) [renL, Elixir.AshStrangler.Lens.«negate_lens/1», Elixir.AshStrangler.Lens.«rename_lens/1», Elixir.AshStrangler.Lens.«affine_lens/1», Elixir.AshStrangler.Lens.«decode_lens/2», Elixir.AshStrangler.Lens.«map_lens_struct/7», Elixir.AshStrangler.Lens.«classify/1», Elixir.AshStrangler.Lens.«not_expr/1», Elixir.AshStrangler.Lens.«call/3», Elixir.AshStrangler.Lens.«column_ref/1», Elixir.AshStrangler.Lens.«attr_ref/1», Lynx.Term.getMapKeys,
    Elixir.AshStrangler.Eval.«forward/3», Elixir.AshStrangler.Eval.«put/3», Elixir.Enum.«find_value/2», Elixir.Enum.«find_value/3», Elixir.Keyword.«get_lazy/3», Elixir.Enum.«find_value_list/3», Elixir.AshStrangler.Eval.«context/2», Erlang.erlang.«is_function/2», Erlang.erlang.«is_atom/1», Erlang.erlang.«is_list/1», Erlang.erlang.«=:=/2», Erlang.lists.«keyfind/3», Lynx.Except.andAlso, Lynx.Except.orElse,
    eval_succ, Elixir.AshStrangler.Eval.«eval/2», Lynx.Dispatcher.step, Elixir.AshStrangler.Eval.«not3/1», Erlang.erlang.«not/1»,
    Elixir.AshStrangler.Eval.«-forward/3-fun-0-/2», Elixir.AshStrangler.Eval.«-forward/3-fun-1-/2», Elixir.AshStrangler.Eval.«-put/3-fun-0-/2», Elixir.AshStrangler.Eval.«-put/3-fun-1-/2», fetch_plain _ _ _ hv, Elixir.Keyword.«get/2», Elixir.Keyword.«get/3», Elixir.Enum.«map/2», Elixir.Enum.«-map/2-lists^map/1-/2», Lynx.Term.mapLookup, Lynx.Term.mapPut, Lynx.Except.tryWith_ok, Lynx.Except.tryWith_error, Erlang.maps.«find/2», Erlang.maps.«put/3», Elixir.Map.«get/2», Elixir.Map.«get/3», Erlang.erlang.«==/2», Erlang.erlang.«/=/2», arith_mul, arith_add, arith_sub, Elixir.AshStrangler.Eval.«-eval/2-fun-7-/3», Elixir.AshStrangler.Eval.«-eval/2-fun-8-/2», Elixir.AshStrangler.Eval.«-eval/2-fun-9-/2», Elixir.AshStrangler.Eval.«-eval/2-fun-4-/3», Elixir.AshStrangler.Eval.«compare/3», Elixir.AshStrangler.Eval.«normalize/1», Elixir.AshStrangler.Eval.«order/2», Elixir.Enum.«find_value/3», Elixir.Enum.«find_value_list/3», Lynx.Term.list, arith_mul, arith_add, arith_sub, arith_nl, Lynx.Term.list, scT, refT, notT, callT, optsT, optsP]

theorem neg_fwd (d : Nat) (x : String) (hx : x = "true" ∨ x = "false" ∨ x = "nil") :
    Elixir.AshStrangler.Eval.«forward/3» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 12)) negL (Term.map [(Term.atom "c", Term.atom x)]) optsT = .ok (Term.atom (not3S x)) := by
  rcases hx with rfl | rfl | rfl <;> simp (config := {maxSteps := 600000}) [negL, not3S, Elixir.AshStrangler.Lens.«negate_lens/1», Elixir.AshStrangler.Lens.«rename_lens/1», Elixir.AshStrangler.Lens.«affine_lens/1», Elixir.AshStrangler.Lens.«decode_lens/2», Elixir.AshStrangler.Lens.«map_lens_struct/7», Elixir.AshStrangler.Lens.«classify/1», Elixir.AshStrangler.Lens.«not_expr/1», Elixir.AshStrangler.Lens.«call/3», Elixir.AshStrangler.Lens.«column_ref/1», Elixir.AshStrangler.Lens.«attr_ref/1», Lynx.Term.getMapKeys,
    Elixir.AshStrangler.Eval.«forward/3», Elixir.AshStrangler.Eval.«put/3», Elixir.Enum.«find_value/2», Elixir.Enum.«find_value/3», Elixir.Keyword.«get_lazy/3», Elixir.Enum.«find_value_list/3», Elixir.AshStrangler.Eval.«context/2», Erlang.erlang.«is_function/2», Erlang.erlang.«is_atom/1», Erlang.erlang.«is_list/1», Erlang.erlang.«=:=/2», Erlang.lists.«keyfind/3», Lynx.Except.andAlso, Lynx.Except.orElse,
    eval_succ, Elixir.AshStrangler.Eval.«eval/2», Lynx.Dispatcher.step, Elixir.AshStrangler.Eval.«not3/1», Erlang.erlang.«not/1»,
    Elixir.AshStrangler.Eval.«-forward/3-fun-0-/2», Elixir.AshStrangler.Eval.«-forward/3-fun-1-/2», Elixir.AshStrangler.Eval.«-put/3-fun-0-/2», Elixir.AshStrangler.Eval.«-put/3-fun-1-/2», Elixir.AshStrangler.Eval.«forbidden/2», Elixir.AshStrangler.Eval.«fetch!/2», Elixir.Keyword.«get/2», Elixir.Keyword.«get/3», Elixir.Enum.«map/2», Elixir.Enum.«-map/2-lists^map/1-/2», Lynx.Term.mapLookup, Lynx.Term.mapPut, Lynx.Except.tryWith_ok, Lynx.Except.tryWith_error, Erlang.maps.«find/2», Erlang.maps.«put/3», Elixir.Map.«get/2», Elixir.Map.«get/3», Erlang.erlang.«==/2», Erlang.erlang.«/=/2», arith_mul, arith_add, arith_sub, Elixir.AshStrangler.Eval.«-eval/2-fun-7-/3», Elixir.AshStrangler.Eval.«-eval/2-fun-8-/2», Elixir.AshStrangler.Eval.«-eval/2-fun-9-/2», Elixir.AshStrangler.Eval.«-eval/2-fun-4-/3», Elixir.AshStrangler.Eval.«compare/3», Elixir.AshStrangler.Eval.«normalize/1», Elixir.AshStrangler.Eval.«order/2», Elixir.Enum.«find_value/3», Elixir.Enum.«find_value_list/3», Lynx.Term.list, arith_mul, arith_add, arith_sub, arith_nl, Lynx.Term.list, scT, refT, notT, callT, optsT, optsP]

theorem neg_put (d : Nat) (opts : Term) (v : String) (hv : v = "true" ∨ v = "false" ∨ v = "nil") (ho : opts = optsT ∨ ∃ P, opts = optsP P) :
    Elixir.AshStrangler.Eval.«put/3» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 12)) negL (Term.map [(Term.atom "a", Term.atom v)]) opts = .ok (Term.tuple #[Term.atom "ok", Term.list [Term.tuple #[Term.atom "c", Term.atom (not3S v)]]]) := by
  rcases ho with rfl | ⟨P, rfl⟩ <;> rcases hv with rfl | rfl | rfl <;> simp (config := {maxSteps := 600000}) [negL, not3S, Elixir.AshStrangler.Lens.«negate_lens/1», Elixir.AshStrangler.Lens.«rename_lens/1», Elixir.AshStrangler.Lens.«affine_lens/1», Elixir.AshStrangler.Lens.«decode_lens/2», Elixir.AshStrangler.Lens.«map_lens_struct/7», Elixir.AshStrangler.Lens.«classify/1», Elixir.AshStrangler.Lens.«not_expr/1», Elixir.AshStrangler.Lens.«call/3», Elixir.AshStrangler.Lens.«column_ref/1», Elixir.AshStrangler.Lens.«attr_ref/1», Lynx.Term.getMapKeys,
    Elixir.AshStrangler.Eval.«forward/3», Elixir.AshStrangler.Eval.«put/3», Elixir.Enum.«find_value/2», Elixir.Enum.«find_value/3», Elixir.Keyword.«get_lazy/3», Elixir.Enum.«find_value_list/3», Elixir.AshStrangler.Eval.«context/2», Erlang.erlang.«is_function/2», Erlang.erlang.«is_atom/1», Erlang.erlang.«is_list/1», Erlang.erlang.«=:=/2», Erlang.lists.«keyfind/3», Lynx.Except.andAlso, Lynx.Except.orElse,
    eval_succ, Elixir.AshStrangler.Eval.«eval/2», Lynx.Dispatcher.step, Elixir.AshStrangler.Eval.«not3/1», Erlang.erlang.«not/1»,
    Elixir.AshStrangler.Eval.«-forward/3-fun-0-/2», Elixir.AshStrangler.Eval.«-forward/3-fun-1-/2», Elixir.AshStrangler.Eval.«-put/3-fun-0-/2», Elixir.AshStrangler.Eval.«-put/3-fun-1-/2», Elixir.AshStrangler.Eval.«forbidden/2», Elixir.AshStrangler.Eval.«fetch!/2», Elixir.Keyword.«get/2», Elixir.Keyword.«get/3», Elixir.Enum.«map/2», Elixir.Enum.«-map/2-lists^map/1-/2», Lynx.Term.mapLookup, Lynx.Term.mapPut, Lynx.Except.tryWith_ok, Lynx.Except.tryWith_error, Erlang.maps.«find/2», Erlang.maps.«put/3», Elixir.Map.«get/2», Elixir.Map.«get/3», Erlang.erlang.«==/2», Erlang.erlang.«/=/2», arith_mul, arith_add, arith_sub, Elixir.AshStrangler.Eval.«-eval/2-fun-7-/3», Elixir.AshStrangler.Eval.«-eval/2-fun-8-/2», Elixir.AshStrangler.Eval.«-eval/2-fun-9-/2», Elixir.AshStrangler.Eval.«-eval/2-fun-4-/3», Elixir.AshStrangler.Eval.«compare/3», Elixir.AshStrangler.Eval.«normalize/1», Elixir.AshStrangler.Eval.«order/2», Elixir.Enum.«find_value/3», Elixir.Enum.«find_value_list/3», Lynx.Term.list, arith_mul, arith_add, arith_sub, arith_nl, Lynx.Term.list, scT, refT, notT, callT, optsT, optsP]

theorem aff_fwd (d : Nat) (m k : Int) (x : Term) (hx : (∃ n : Int, x = Term.integer n) ∨ x = Term.atom "nil") :
    Elixir.AshStrangler.Eval.«forward/3» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 12)) (affL m k) (Term.map [(Term.atom "c", x)]) optsT
      = .ok (match x with | Term.integer n => Term.integer (n * m + k) | _ => Term.atom "nil") := by
  rcases hx with ⟨n, rfl⟩ | rfl <;> simp (config := {maxSteps := 600000}) [affL, Elixir.AshStrangler.Lens.«negate_lens/1», Elixir.AshStrangler.Lens.«rename_lens/1», Elixir.AshStrangler.Lens.«affine_lens/1», Elixir.AshStrangler.Lens.«decode_lens/2», Elixir.AshStrangler.Lens.«map_lens_struct/7», Elixir.AshStrangler.Lens.«classify/1», Elixir.AshStrangler.Lens.«not_expr/1», Elixir.AshStrangler.Lens.«call/3», Elixir.AshStrangler.Lens.«column_ref/1», Elixir.AshStrangler.Lens.«attr_ref/1», Lynx.Term.getMapKeys,
    Elixir.AshStrangler.Eval.«forward/3», Elixir.AshStrangler.Eval.«put/3», Elixir.Enum.«find_value/2», Elixir.Enum.«find_value/3», Elixir.Keyword.«get_lazy/3», Elixir.Enum.«find_value_list/3», Elixir.AshStrangler.Eval.«context/2», Erlang.erlang.«is_function/2», Erlang.erlang.«is_atom/1», Erlang.erlang.«is_list/1», Erlang.erlang.«=:=/2», Erlang.lists.«keyfind/3», Lynx.Except.andAlso, Lynx.Except.orElse,
    eval_succ, Elixir.AshStrangler.Eval.«eval/2», Lynx.Dispatcher.step, Elixir.AshStrangler.Eval.«not3/1», Erlang.erlang.«not/1»,
    Elixir.AshStrangler.Eval.«-forward/3-fun-0-/2», Elixir.AshStrangler.Eval.«-forward/3-fun-1-/2», Elixir.AshStrangler.Eval.«-put/3-fun-0-/2», Elixir.AshStrangler.Eval.«-put/3-fun-1-/2», Elixir.AshStrangler.Eval.«forbidden/2», Elixir.AshStrangler.Eval.«fetch!/2», Elixir.Keyword.«get/2», Elixir.Keyword.«get/3», Elixir.Enum.«map/2», Elixir.Enum.«-map/2-lists^map/1-/2», Lynx.Term.mapLookup, Lynx.Term.mapPut, Lynx.Except.tryWith_ok, Lynx.Except.tryWith_error, Erlang.maps.«find/2», Erlang.maps.«put/3», Elixir.Map.«get/2», Elixir.Map.«get/3», Erlang.erlang.«==/2», Erlang.erlang.«/=/2», arith_mul, arith_add, arith_sub, Elixir.AshStrangler.Eval.«-eval/2-fun-7-/3», Elixir.AshStrangler.Eval.«-eval/2-fun-8-/2», Elixir.AshStrangler.Eval.«-eval/2-fun-9-/2», Elixir.AshStrangler.Eval.«-eval/2-fun-4-/3», Elixir.AshStrangler.Eval.«compare/3», Elixir.AshStrangler.Eval.«normalize/1», Elixir.AshStrangler.Eval.«order/2», Elixir.Enum.«find_value/3», Elixir.Enum.«find_value_list/3», Lynx.Term.list, arith_mul, arith_add, arith_sub, arith_nl, Lynx.Term.list, scT, refT, notT, callT, optsT, optsP]

theorem aff_put (d : Nat) (m k : Int) (hm : m ≠ 0) (opts v : Term) (hv : (∃ n : Int, v = Term.integer n) ∨ v = Term.atom "nil") (ho : opts = optsT ∨ ∃ P, opts = optsP P) :
    Elixir.AshStrangler.Eval.«put/3» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 12)) (affL m k) (Term.map [(Term.atom "a", v)]) opts
      = .ok (Term.tuple #[Term.atom "ok", Term.list [Term.tuple #[Term.atom "c", (match v with | Term.integer n => Term.integer ((n - k).tdiv m) | _ => Term.atom "nil")]]]) := by
  rcases ho with rfl | ⟨P, rfl⟩ <;> rcases hv with ⟨n, rfl⟩ | rfl <;> simp (config := {maxSteps := 600000}) [affL, Elixir.AshStrangler.Lens.«negate_lens/1», Elixir.AshStrangler.Lens.«rename_lens/1», Elixir.AshStrangler.Lens.«affine_lens/1», Elixir.AshStrangler.Lens.«decode_lens/2», Elixir.AshStrangler.Lens.«map_lens_struct/7», Elixir.AshStrangler.Lens.«classify/1», Elixir.AshStrangler.Lens.«not_expr/1», Elixir.AshStrangler.Lens.«call/3», Elixir.AshStrangler.Lens.«column_ref/1», Elixir.AshStrangler.Lens.«attr_ref/1», Lynx.Term.getMapKeys,
    Elixir.AshStrangler.Eval.«forward/3», Elixir.AshStrangler.Eval.«put/3», Elixir.Enum.«find_value/2», Elixir.Enum.«find_value/3», Elixir.Keyword.«get_lazy/3», Elixir.Enum.«find_value_list/3», Elixir.AshStrangler.Eval.«context/2», Erlang.erlang.«is_function/2», Erlang.erlang.«is_atom/1», Erlang.erlang.«is_list/1», Erlang.erlang.«=:=/2», Erlang.lists.«keyfind/3», Lynx.Except.andAlso, Lynx.Except.orElse,
    eval_succ, Elixir.AshStrangler.Eval.«eval/2», Lynx.Dispatcher.step, Elixir.AshStrangler.Eval.«not3/1», Erlang.erlang.«not/1»,
    Elixir.AshStrangler.Eval.«-forward/3-fun-0-/2», Elixir.AshStrangler.Eval.«-forward/3-fun-1-/2», Elixir.AshStrangler.Eval.«-put/3-fun-0-/2», Elixir.AshStrangler.Eval.«-put/3-fun-1-/2», Elixir.AshStrangler.Eval.«forbidden/2», Elixir.AshStrangler.Eval.«fetch!/2», Elixir.Keyword.«get/2», Elixir.Keyword.«get/3», Elixir.Enum.«map/2», Elixir.Enum.«-map/2-lists^map/1-/2», Lynx.Term.mapLookup, Lynx.Term.mapPut, Lynx.Except.tryWith_ok, Lynx.Except.tryWith_error, Erlang.maps.«find/2», Erlang.maps.«put/3», Elixir.Map.«get/2», Elixir.Map.«get/3», Erlang.erlang.«==/2», Erlang.erlang.«/=/2», arith_mul, arith_add, arith_sub, Elixir.AshStrangler.Eval.«-eval/2-fun-7-/3», Elixir.AshStrangler.Eval.«-eval/2-fun-8-/2», Elixir.AshStrangler.Eval.«-eval/2-fun-9-/2», Elixir.AshStrangler.Eval.«-eval/2-fun-4-/3», Elixir.AshStrangler.Eval.«compare/3», Elixir.AshStrangler.Eval.«normalize/1», Elixir.AshStrangler.Eval.«order/2», Elixir.Enum.«find_value/3», Elixir.Enum.«find_value_list/3», Lynx.Term.list, arith_mul, arith_add, arith_sub, arith_nl, Lynx.Term.list, scT, refT, notT, callT, optsT, optsP, arith_div _ _ hm]

theorem ren_classify : Elixir.AshStrangler.Lens.«classify/1» renL = .ok (Term.tuple #[Term.atom "identity", Term.list [Term.tuple #[Term.atom "invertible", Term.atom "yes"]]]) := by
  simp [Elixir.AshStrangler.Lens.«classify/1», renL, Lynx.Term.getMapKeys, Lynx.Term.list]

theorem neg_classify : Elixir.AshStrangler.Lens.«classify/1» negL = .ok (Term.tuple #[Term.atom "transformation", Term.list [Term.tuple #[Term.atom "invertible", Term.atom "yes"]]]) := by
  simp [Elixir.AshStrangler.Lens.«classify/1», negL, Lynx.Term.getMapKeys, Lynx.Term.list]

theorem aff_classify (m k : Int) : Elixir.AshStrangler.Lens.«classify/1» (affL m k) = .ok (Term.tuple #[Term.atom "transformation", Term.list [Term.tuple #[Term.atom "invertible", Term.atom "yes"]]]) := by
  simp [Elixir.AshStrangler.Lens.«classify/1», affL, Lynx.Term.getMapKeys, Lynx.Term.list]

theorem ren_put0 (d : Nat) (v : Term) (hv : Plain v) :
    Elixir.AshStrangler.Eval.«put/3» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 12)) renL (Term.map [(Term.atom "a", v)]) (Term.list [Term.tuple #[Term.atom "now", Term.integer 0]]) = .ok (Term.tuple #[Term.atom "ok", Term.list [Term.tuple #[Term.atom "c", v]]]) :=
  ren_put d _ v hv (Or.inl rfl)

theorem ren_putP (d : Nat) (v : Term) (hv : Plain v) (P : Term) :
    Elixir.AshStrangler.Eval.«put/3» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 12)) renL (Term.map [(Term.atom "a", v)]) (Term.list [Term.tuple #[Term.atom "now", Term.integer 0], Term.tuple #[Term.atom "prior", P]]) = .ok (Term.tuple #[Term.atom "ok", Term.list [Term.tuple #[Term.atom "c", v]]]) :=
  ren_put d _ v hv (Or.inr ⟨P, rfl⟩)

theorem neg_put0 (d : Nat) (v : String) (hv : v = "true" ∨ v = "false" ∨ v = "nil") :
    Elixir.AshStrangler.Eval.«put/3» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 12)) negL (Term.map [(Term.atom "a", Term.atom v)]) (Term.list [Term.tuple #[Term.atom "now", Term.integer 0]]) = .ok (Term.tuple #[Term.atom "ok", Term.list [Term.tuple #[Term.atom "c", Term.atom (not3S v)]]]) :=
  neg_put d _ v hv (Or.inl rfl)

theorem neg_putP (d : Nat) (v : String) (hv : v = "true" ∨ v = "false" ∨ v = "nil") (P : Term) :
    Elixir.AshStrangler.Eval.«put/3» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 12)) negL (Term.map [(Term.atom "a", Term.atom v)]) (Term.list [Term.tuple #[Term.atom "now", Term.integer 0], Term.tuple #[Term.atom "prior", P]]) = .ok (Term.tuple #[Term.atom "ok", Term.list [Term.tuple #[Term.atom "c", Term.atom (not3S v)]]]) :=
  neg_put d _ v hv (Or.inr ⟨P, rfl⟩)

theorem aff_put0 (d : Nat) (m k : Int) (hm : m ≠ 0) (v : Term) (hv : (∃ n : Int, v = Term.integer n) ∨ v = Term.atom "nil") :
    Elixir.AshStrangler.Eval.«put/3» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 12)) (affL m k) (Term.map [(Term.atom "a", v)]) (Term.list [Term.tuple #[Term.atom "now", Term.integer 0]]) = .ok (Term.tuple #[Term.atom "ok", Term.list [Term.tuple #[Term.atom "c", (match v with | Term.integer n => Term.integer ((n - k).tdiv m) | _ => Term.atom "nil")]]]) :=
  aff_put d m k hm _ v hv (Or.inl rfl)

theorem aff_putP (d : Nat) (m k : Int) (hm : m ≠ 0) (v : Term) (hv : (∃ n : Int, v = Term.integer n) ∨ v = Term.atom "nil") (P : Term) :
    Elixir.AshStrangler.Eval.«put/3» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 12)) (affL m k) (Term.map [(Term.atom "a", v)]) (Term.list [Term.tuple #[Term.atom "now", Term.integer 0], Term.tuple #[Term.atom "prior", P]]) = .ok (Term.tuple #[Term.atom "ok", Term.list [Term.tuple #[Term.atom "c", (match v with | Term.integer n => Term.integer ((n - k).tdiv m) | _ => Term.atom "nil")]]]) :=
  aff_put d m k hm _ v hv (Or.inr ⟨P, rfl⟩)

theorem ren_fwd0 (d : Nat) (x : Term) (hx : Plain x) :
    Elixir.AshStrangler.Eval.«forward/3» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 12)) renL (Term.map [(Term.atom "c", x)]) (Term.list [Term.tuple #[Term.atom "now", Term.integer 0]]) = .ok x :=
  ren_fwd d x hx

theorem neg_fwd0 (d : Nat) (x : String) (hx : x = "true" ∨ x = "false" ∨ x = "nil") :
    Elixir.AshStrangler.Eval.«forward/3» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 12)) negL (Term.map [(Term.atom "c", Term.atom x)]) (Term.list [Term.tuple #[Term.atom "now", Term.integer 0]]) = .ok (Term.atom (not3S x)) :=
  neg_fwd d x hx

theorem aff_fwd0 (d : Nat) (m k : Int) (x : Term) (hx : (∃ n : Int, x = Term.integer n) ∨ x = Term.atom "nil") :
    Elixir.AshStrangler.Eval.«forward/3» (Lynx.Dispatcher.ofTable Erlang.program.fun_table (d + 12)) (affL m k) (Term.map [(Term.atom "c", x)]) (Term.list [Term.tuple #[Term.atom "now", Term.integer 0]]) = .ok (match x with | Term.integer n => Term.integer (n * m + k) | _ => Term.atom "nil") :=
  aff_fwd d m k x hx

end Elixir.AshStrangler.LensRT

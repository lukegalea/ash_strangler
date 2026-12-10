module
public import Elixir.Base
public import Erlang.program
@[expose] public section

open Lynx
set_option maxRecDepth 8000
set_option maxHeartbeats 2000000

mutual
theorem Term.identicalList_self : ∀ l : List Lynx.Term, Term.identicalList l l = true
  | [] => rfl
  | first :: rest => by
      simp only [Term.identicalList, Bool.and_eq_true]
      exact ⟨Term.identical_self first, Term.identicalList_self rest⟩
theorem Term.identicalEntries_self : ∀ l : List (Lynx.Term × Lynx.Term), Term.identicalEntries l l = true
  | [] => rfl
  | (key, value) :: rest => by
      simp only [Term.identicalEntries, Bool.and_eq_true]
      exact ⟨⟨Term.identical_self key, Term.identical_self value⟩, Term.identicalEntries_self rest⟩
theorem Term.identical_self : ∀ t : Lynx.Term, Term.identical t t = true
  | .integer k => by simp [Term.identical]
  | .float f => by simp [Term.identical]
  | .atom s => by simp [Term.identical]
  | .reference r => by simp [Term.identical]
  | .function e m n a cs => by
      simp only [Term.identical, Bool.and_eq_true]
      exact ⟨⟨⟨⟨by simp, by simp⟩, by simp⟩, by simp⟩, Term.identicalList_self cs.toList⟩
  | .pid p => by simp [Term.identical]
  | .tuple xs => by simp only [Term.identical]; exact Term.identicalList_self xs.toList
  | .map es => by simp only [Term.identical]; exact Term.identicalEntries_self es
  | .nil => rfl
  | .cons hd tl => by
      simp only [Term.identical, Bool.and_eq_true]
      exact ⟨Term.identical_self hd, Term.identical_self tl⟩
  | .bitstring bytes last _ => by simp [Term.identical]
end

instance termDecEq : DecidableEq Lynx.Term := fun a b =>
  match h : Term.identical a b with
  | true => isTrue (Term.eq_of_identical h)
  | false => isFalse (fun hc => by
      rw [hc] at h
      simp [Term.identical_self] at h)

def pairOf (v : Nat) : Nat :=
  match Erlang.erlang.«element/2» (Lynx.Term.integer ((v + 1 : Nat) : Int)) Elixir.Base.lynx_literal_mlzumwm4 with
  | .ok (Lynx.Term.integer k) => k.toNat
  | _ => 0

def nibAt (c : Nat) : Nat :=
  match Erlang.erlang.«element/2» (Lynx.Term.integer (((c : Nat) : Int) - 47)) Elixir.Base.lynx_literal_ove2yder with
  | .ok (Lynx.Term.integer k) => k.toNat
  | _ => 99

theorem hbit (z : Nat) : (if z % 2 == 1 then 1 else 0) = z % 2 := by
  rcases Nat.mod_two_eq_zero_or_one z with h | h <;> simp [h]

theorem hbitI (z : Int) (hz : 0 ≤ z) : (if z % 2 == 1 then (1:Nat) else 0) = (z % 2).toNat := by
  rcases Int.emod_two_eq z with h | h <;> simp [h, Int.toNat_of_nonneg (by omega)]

theorem hpairInst : ∀ i : Fin 256,
    Erlang.erlang.«element/2» (Lynx.Term.integer ((i.val + 1 : Nat) : Int)) Elixir.Base.lynx_literal_mlzumwm4
      = Except.ok (Lynx.Term.integer (pairOf i.val)) := by
  decide

theorem hdecFix : ∀ i : Fin 256,
    Elixir.Base.«decode16mixed!/1» (Lynx.Term.integer ((pairOf i.val / 256 : Nat) : Int)) = Except.ok (Lynx.Term.integer (nibAt (pairOf i.val / 256)))
    ∧ Elixir.Base.«decode16mixed!/1» (Lynx.Term.integer ((pairOf i.val % 256 : Nat) : Int)) = Except.ok (Lynx.Term.integer (nibAt (pairOf i.val % 256))) := by
  decide

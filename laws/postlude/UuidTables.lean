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

theorem hcastBool : ∀ n : Nat, ((↑n : Int) % 2 == 1) = (n % 2 == 1) := by
  intro n
  have e : ((↑n : Int) % 2) = (((n % 2 : Nat) : Int)) := (Int.natCast_emod n 2).symm
  rw [e]
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · rw [h]; simp
  · rw [h]; simp

theorem hrngSplt : ∀ (v w1 w2 : Nat),
    Lynx.Term.Bitstring.integerBits v (w1 + w2) false
      = Lynx.Term.Bitstring.integerBits (v >>> w2) w1 false ++ Lynx.Term.Bitstring.integerBits v w2 false := by
  intro v w1 w2
  simp only [Lynx.Term.Bitstring.integerBits]
  simp
  rw [List.range_add, List.map_append]
  congr 1
  · apply List.map_congr_left
    intro a ha
    simp only [List.mem_range] at ha
    rw [← Int.shiftRight_add, show w2 + (w1 - 1 - a) = w1 + w2 - 1 - a from by omega]
  · simp only [List.map_map]
    apply List.map_congr_left
    intro a ha
    simp only [List.mem_range, Function.comp_apply] at ha ⊢
    rw [show w1 + w2 - 1 - (w1 + a) = w2 - 1 - a from by omega]

theorem hdecAll : ∀ (w : Nat) (v : Nat), v < 2 ^ w →
    Lynx.Term.Bitstring.decodeInteger (Lynx.Term.Bitstring.integerBits v w false) false = v := by
  intro w
  induction w with
  | zero =>
    intro v hv
    simp at hv
    simp [hv, Lynx.Term.Bitstring.integerBits, Lynx.Term.Bitstring.decodeInteger]
  | succ w ih =>
    intro v hv
    have h2w : (2:Nat) ^ (w + 1) = 2 * 2 ^ w := by rw [Nat.pow_succ, Nat.mul_comm]
    have split : Lynx.Term.Bitstring.integerBits v (w + 1) false
        = Lynx.Term.Bitstring.integerBits (v >>> 1) w false ++ [(v % 2 == 1)] := by
      simp only [Lynx.Term.Bitstring.integerBits]
      simp
      rw [List.range_succ, List.map_append, List.map_cons, List.map_nil]
      congr 1
      · apply List.map_congr_left
        intro a ha
        simp only [List.mem_range] at ha
        rw [← Int.shiftRight_add, show 1 + (w - 1 - a) = w - a from by omega]
      · rw [show ((w:Nat) - w) = 0 from by omega, Int.shiftRight_zero]
        simp [hcastBool v]
    rw [split]
    have dapp : ∀ (a : List Bool) (b : Bool),
        Lynx.Term.Bitstring.decodeInteger (a ++ [b]) false
          = Lynx.Term.Bitstring.decodeInteger a false * 2 + (if b then 1 else 0) := by
      intro a b
      simp only [Lynx.Term.Bitstring.decodeInteger, Bool.false_eq_true]
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      simp
    rw [dapp]
    have hshift : v >>> 1 = v / 2 := Nat.shiftRight_eq_div_pow v 1
    have hlt : v >>> 1 < 2 ^ w := by rw [hshift]; omega
    rw [ih (v >>> 1) hlt, hshift]
    rcases Nat.mod_two_eq_zero_or_one v with h | h
    · simp only [h]; simp; omega
    · simp only [h]; simp; omega

theorem hpackLen : ∀ bits : List Bool, (Lynx.Term.Bitstring.pack bits).data.toList.length = (bits.length + 7) / 8 := by
  intro bits
  simp [Lynx.Term.Bitstring.pack]

theorem hpackDropNe : ∀ (bits : List Bool) (k : Nat), k < (bits.length + 7) / 8 →
    ¬ ({ data := (List.drop k (Lynx.Term.Bitstring.pack bits).data.toList).toArray } : ByteArray) = ByteArray.empty := by
  intro bits k hk heq
  have h0 : ({ data := (List.drop k (Lynx.Term.Bitstring.pack bits).data.toList).toArray } : ByteArray).data.size
      = ByteArray.empty.data.size := by rw [heq]
  have h1 : ByteArray.empty.data.size = 0 := rfl
  rw [h1] at h0
  simp only [Array.size_eq_length_toList, List.length_drop] at h0
  rw [hpackLen] at h0
  omega

theorem hifNe : ∀ (b : ByteArray) (v : Nat), ¬ (b = ByteArray.empty) → ((if b = ByteArray.empty then 0 else v) = v) := by
  intro b v h
  simp [h]


/-- The dropped suffix of a packed 128-bit chain is never empty, for any field boundary. -/
theorem hdropNeLen : ∀ (bits : List Bool) (k : Nat), bits.length = 128 → k < 16 →
    ¬ ({ data := (List.drop k (Lynx.Term.Bitstring.pack bits).data.toList).toArray } : ByteArray) = ByteArray.empty := by
  intro bits k hbits hk
  exact hpackDropNe bits k (by rw [hbits]; simp; omega)

/-- The byte-count guard of a dropped suffix collapses to its else-branch. -/
theorem hifDropNe : ∀ (bits : List Bool) (k : Nat) (hbits : bits.length = 128) (hk : k < 16) (v : Nat),
    (if ({ data := (List.drop k (Lynx.Term.Bitstring.pack bits).data.toList).toArray } : ByteArray) = ByteArray.empty then 0 else v) = v := by
  intro bits k hbits hk v
  exact hifNe _ _ (hdropNeLen bits k hbits hk)

/-- A non-empty bitstring aligned to a whole byte has its full byte count as bit size. -/
theorem htakenNe : ∀ (bits : List Bool) (k : Nat), bits.length = 128 → k < 16 → k > 0 →
    ¬ ({ data := (List.take k (Lynx.Term.Bitstring.pack bits).data.toList).toArray } : ByteArray) = ByteArray.empty := by
  intro bits k hbits hk hpos heq
  have hs : ByteArray.size ({ data := (List.take k (Lynx.Term.Bitstring.pack bits).data.toList).toArray } : ByteArray) = ByteArray.size ByteArray.empty :=
    congrArg ByteArray.size heq
  rw [show ByteArray.size ByteArray.empty = 0 from rfl] at hs
  have hlen : ByteArray.size ({ data := (List.take k (Lynx.Term.Bitstring.pack bits).data.toList).toArray } : ByteArray) = k := by
    simp only [ByteArray.size, Array.size_eq_length_toList, List.length_take]
    simp [hbits, Lynx.Term.Bitstring.pack_size]
    omega
  omega

theorem hifTakenNe : ∀ (bits : List Bool) (k : Nat) (v : Nat), bits.length = 128 → k < 16 → k > 0 →
    (if ({ data := (List.take k (Lynx.Term.Bitstring.pack bits).data.toList).toArray } : ByteArray) = ByteArray.empty then 0 else v) = v :=
  fun bits k v hbits hk hpos => hifNe _ _ (htakenNe bits k hbits hk hpos)

theorem hbitSizeWhole0 : ∀ (bytes : ByteArray), bytes.size ≠ 0 →
    (if bytes = ByteArray.empty then 0 else bytes.size * 8) = bytes.size * 8 := by
  intro bytes hne
  have h1 : bytes = ByteArray.empty → bytes.size = 0 := by
    intro heq
    rw [heq]
    rfl
  by_cases hbe : bytes = ByteArray.empty
  · exact absurd (h1 hbe) hne
  · simp [hbe]

theorem htakenNe0 : ∀ (bytes : ByteArray) (n : Nat), n > 0 → n ≤ bytes.size →
    (if ({ data := (List.take n bytes.data.toList).toArray } : ByteArray) = ByteArray.empty then 0 else bytes.size * 8)
      = bytes.size * 8 := by
  intro bytes n hpos hle
  have hb : ({ data := (List.take n bytes.data.toList).toArray } : ByteArray) ≠ ByteArray.empty := by
    intro heq
    have hsz : ByteArray.size { data := (List.take n bytes.data.toList).toArray } = ByteArray.size ByteArray.empty := by
      rw [heq]
    rw [show ByteArray.size ByteArray.empty = 0 from rfl] at hsz
    simp only [ByteArray.size, Array.size_eq_length_toList, List.length_take] at hsz
    have h2 : bytes.data.toList.length = bytes.size := rfl
    omega
  rw [hifNe _ _ hb]

theorem hbitSizeWhole : ∀ (bytes : ByteArray) (f : Fin 8), bytes.size ≠ 0 → f = 0 →
    (if bytes.size = 0 then 0 else if f = 0 then bytes.size * 8 else (bytes.size - 1) * 8 + f.val)
      = bytes.size * 8 := by
  intro bytes f hne hf
  simp [hne, hf]
theorem hdecNe : ∀ {p : Prop} {d : Decidable p}, ¬ p → (decide p = false) := by
  intro p d h
  exact decide_eq_false_iff_not.mpr h


theorem hguard4 : ∀ n : Int,
    ¬ (({ data := (List.drop 4 (Lynx.Term.Bitstring.pack (Lynx.Term.Bitstring.integerBits 0 16 false ++
                                             (Lynx.Term.Bitstring.integerBits 1 12 false ++
                                               (Lynx.Term.Bitstring.integerBits
                                                   (↑(Lynx.Term.Bitstring.decodeInteger
                                                       (List.take 20
                                                         (Lynx.Term.Bitstring.integerBits (n + 2147483648) 32 false))
                                                       false))
                                                   20 false ++
                                                 (Lynx.Term.Bitstring.integerBits 8 4 false ++
                                                   (Lynx.Term.Bitstring.integerBits
                                                       (↑(Lynx.Term.Bitstring.decodeInteger
                                                           (List.drop 20
                                                             (Lynx.Term.Bitstring.integerBits (n + 2147483648) 32 false))
                                                           false))
                                                       12 false ++
                                                     (Lynx.Term.Bitstring.integerBits 2 2 false ++
                                                       Lynx.Term.Bitstring.integerBits
                                                         (↑(Lynx.Term.Bitstring.decodeInteger
                                                             (List.take 62 (Lynx.Term.Bitstring.integerBits 0 62 false))
                                                             false))
                                                         62 false))))))).data.toList).toArray } : ByteArray) = ByteArray.empty) := by
  intro n
  refine hpackDropNe _ 4 ?_
  simp [Lynx.Term.Bitstring.integerBits_length, List.length_append]

theorem hguard6 : ∀ n : Int,
    ¬ (({ data := (List.drop 6 (Lynx.Term.Bitstring.pack (Lynx.Term.Bitstring.integerBits 0 16 false ++
                                             (Lynx.Term.Bitstring.integerBits 1 12 false ++
                                               (Lynx.Term.Bitstring.integerBits
                                                   (↑(Lynx.Term.Bitstring.decodeInteger
                                                       (List.take 20
                                                         (Lynx.Term.Bitstring.integerBits (n + 2147483648) 32 false))
                                                       false))
                                                   20 false ++
                                                 (Lynx.Term.Bitstring.integerBits 8 4 false ++
                                                   (Lynx.Term.Bitstring.integerBits
                                                       (↑(Lynx.Term.Bitstring.decodeInteger
                                                           (List.drop 20
                                                             (Lynx.Term.Bitstring.integerBits (n + 2147483648) 32 false))
                                                           false))
                                                       12 false ++
                                                     (Lynx.Term.Bitstring.integerBits 2 2 false ++
                                                       Lynx.Term.Bitstring.integerBits
                                                         (↑(Lynx.Term.Bitstring.decodeInteger
                                                             (List.take 62 (Lynx.Term.Bitstring.integerBits 0 62 false))
                                                             false))
                                                         62 false))))))).data.toList).toArray } : ByteArray) = ByteArray.empty) := by
  intro n
  refine hpackDropNe _ 6 ?_
  simp [Lynx.Term.Bitstring.integerBits_length, List.length_append]

theorem hguard8 : ∀ n : Int,
    ¬ (({ data := (List.drop 8 (Lynx.Term.Bitstring.pack (Lynx.Term.Bitstring.integerBits 0 16 false ++
                                             (Lynx.Term.Bitstring.integerBits 1 12 false ++
                                               (Lynx.Term.Bitstring.integerBits
                                                   (↑(Lynx.Term.Bitstring.decodeInteger
                                                       (List.take 20
                                                         (Lynx.Term.Bitstring.integerBits (n + 2147483648) 32 false))
                                                       false))
                                                   20 false ++
                                                 (Lynx.Term.Bitstring.integerBits 8 4 false ++
                                                   (Lynx.Term.Bitstring.integerBits
                                                       (↑(Lynx.Term.Bitstring.decodeInteger
                                                           (List.drop 20
                                                             (Lynx.Term.Bitstring.integerBits (n + 2147483648) 32 false))
                                                           false))
                                                       12 false ++
                                                     (Lynx.Term.Bitstring.integerBits 2 2 false ++
                                                       Lynx.Term.Bitstring.integerBits
                                                         (↑(Lynx.Term.Bitstring.decodeInteger
                                                             (List.take 62 (Lynx.Term.Bitstring.integerBits 0 62 false))
                                                             false))
                                                         62 false))))))).data.toList).toArray } : ByteArray) = ByteArray.empty) := by
  intro n
  refine hpackDropNe _ 8 ?_
  simp [Lynx.Term.Bitstring.integerBits_length, List.length_append]

theorem hguard10 : ∀ n : Int,
    ¬ (({ data := (List.drop 10 (Lynx.Term.Bitstring.pack (Lynx.Term.Bitstring.integerBits 0 16 false ++
                                             (Lynx.Term.Bitstring.integerBits 1 12 false ++
                                               (Lynx.Term.Bitstring.integerBits
                                                   (↑(Lynx.Term.Bitstring.decodeInteger
                                                       (List.take 20
                                                         (Lynx.Term.Bitstring.integerBits (n + 2147483648) 32 false))
                                                       false))
                                                   20 false ++
                                                 (Lynx.Term.Bitstring.integerBits 8 4 false ++
                                                   (Lynx.Term.Bitstring.integerBits
                                                       (↑(Lynx.Term.Bitstring.decodeInteger
                                                           (List.drop 20
                                                             (Lynx.Term.Bitstring.integerBits (n + 2147483648) 32 false))
                                                           false))
                                                       12 false ++
                                                     (Lynx.Term.Bitstring.integerBits 2 2 false ++
                                                       Lynx.Term.Bitstring.integerBits
                                                         (↑(Lynx.Term.Bitstring.decodeInteger
                                                             (List.take 62 (Lynx.Term.Bitstring.integerBits 0 62 false))
                                                             false))
                                                         62 false))))))).data.toList).toArray } : ByteArray) = ByteArray.empty) := by
  intro n
  refine hpackDropNe _ 10 ?_
  simp [Lynx.Term.Bitstring.integerBits_length, List.length_append]

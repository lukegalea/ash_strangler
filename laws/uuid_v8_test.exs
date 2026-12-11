defmodule AshStrangler.Laws.UuidV8Test do
  @moduledoc """
  What this law set attempts: one part of every 32-bit width round-trips through the
  packer. For every integer `part` in the signed 32-bit range, `decode/4` of `encode/4`
  of `[part]` is `{:ok, [part]}`.

  STATUS (2026-12-09): the law translates and reaches a real Lean goal; the proof is
  open. `encode/4` needed value-path seams (`pack_payload/2`, `strip_hyphens/1` — the
  stdlib `Enum.zip/2` recurses across modules, which the translator refuses, and
  `String.replace/3` compiles a Regex) and six error-path cutoffs (`Kernel.inspect/1,2`,
  `Kernel.struct!/2`, `String.Chars`, `Inspect`, `ArgumentError.exception/1`) plus
  `Range.size/1` for `Enum.sum/1`'s generic Range clause (unreachable for this law's
  list input). Each cutoff's unreachability is a proof obligation the law still owes.
  What remains is bit-level lemma work in Lynx's Bool-list bit model
  (`Lynx.Term.Bitstring.Construction` has the equations, no simp theory yet).
  """

  use ExUnit.Case, async: false
  use Lynx.Case

  @tag timeout: :infinity

  alias AshStrangler.UuidV8

  laws "uuid v8 part round trip",
    options: [maxHeartbeats: 4_000_000, maxRecDepth: 40_000] do
    cutoff_impls(Enumerable, except: [List])
    postlude "postlude"
    cutoff(&Elixir.Kernel.inspect/1)
    cutoff(&Elixir.Kernel.inspect/2)
    cutoff(&Elixir.Kernel.struct!/2)
    cutoff(Elixir.String.Chars)
    cutoff(Elixir.Inspect)
    cutoff(&Elixir.ArgumentError.exception/1)
    cutoff(&Elixir.Range.size/1)

    law(part_round_trip_32(part),
      requires: is_integer(part) and part >= -2_147_483_648 and part <= 2_147_483_647,
      ensures: UuidV8.decode(0, 1, [32], UuidV8.encode(0, 1, [32], [part])) == {:ok, [part]},
      proof: ~LEAN"""
      exact ⟨2, fun depth hdepth => by
        cases depth with
        | zero => omega
        | succ k =>
          cases k with
          | zero => omega
          | succ j =>
            cases part with
            | integer n =>
              have hfn : Erlang.erlang.«/=/2» (Lynx.Term.atom "false") (Lynx.Term.atom "nil") = Except.ok (Lynx.Term.atom "true") := by
                simp [Erlang.erlang.«/=/2», Lynx.Term.compare_atoms]
              have hff : Erlang.erlang.«/=/2» (Lynx.Term.atom "false") (Lynx.Term.atom "false") = Except.ok (Lynx.Term.atom "false") := by
                simp [Erlang.erlang.«/=/2», Lynx.Term.compare_atoms]
              have hreq := requires
              rw [«part_round_trip_32:requires/1»] at hreq
              simp only [Lynx.Except.andAlso, Erlang.erlang.«is_integer/1».eq_1, Erlang.erlang.«>=/2_integers», Erlang.erlang.«=</2_integers», Lynx.Except.pure_eq_ok, Lynx.Term.true, reduceCtorEq, decide_eq_true_eq, Bool.and_eq_true] at hreq
              have hsh1 : ((-1 : Int) <<< (31 : Nat)) = -2147483648 := by decide
              have hsh2 : ((1 : Int) <<< (31 : Nat)) = 2147483648 := by decide
              have hbnd : -2147483648 ≤ n ∧ n ≤ 2147483647 := by
                by_cases h1 : -2147483648 ≤ n
                · by_cases h2 : n ≤ 2147483647
                  · exact ⟨h1, h2⟩
                  · rw [if_pos h1, if_neg h2] at hreq
                    split at hreq <;> simp at hreq
                · rw [if_neg h1] at hreq
                  split at hreq <;> simp at hreq
              have hlo : ¬(n < -2147483648) := by omega
              have hhi : ¬(2147483648 ≤ n) := by omega
              have hc : ¬(Ord.compare (32 : Int) 94 = Ordering.gt) := by decide
              simp only [hfn, hff, Lynx.apply_eq, «part_round_trip_32:ensures/1», AshStrangler.UuidV8.«encode/4», AshStrangler.UuidV8.«check_header!/3», Lynx.Except.andAlso, Erlang.erlang.«is_integer/1».eq_1, Lynx.Term.true, ↓Lynx.Except.bindReturned, Except.bind, Lynx.Term.Bitstring.ofBits, Erlang.erlang.«>=/2_integers», Std.le_refl, ↓reduceIte, Erlang.erlang.«=</2_integers», Int.zero_le_ofNat, Int.reduceLE, Erlang.erlang.«==/2», Lynx.Term.equal_eq_decide, Lynx.Term.compare_eq_nil, reduceCtorEq, decide_false, Bool.false_eq_true, Lynx.Term.false, Lynx.Except.pure_eq_ok, Elixir.Enum.«any?/2», Erlang.erlang.«is_list/1».eq_2, ↓Lynx.Except.guardReturned, Elixir.Enum.«predicate_list/3», Erlang.program.«Elixir.AshStrangler.UuidV8:-check_header!/3-fun-0-/1».pure, AshStrangler.UuidV8.«-check_header!/3-fun-0-/1», Erlang.erlang.«=:=/2_integers», Int.reduceEq, Erlang.erlang.«=:=/2_self», Lynx.Term.isMember_cons, Lynx.Term.compareExact_self, Lynx.Term.compare_self, decide_true, Lynx.Except.orElse_false, Elixir.Enum.«sum/1», Elixir.Enum.«-sum/1-lists^foldl/2-/2», Lynx.Term.compare_integers, Erlang.erlang.«bsl/2», Lynx.Term.getMapKeys, Erlang.erlang.«>/2», Ordering.isGT_iff_eq_gt, Fin.isValue, bind_assoc, Lynx.Except.guard_eq, Lynx.Except.tryWith, Erlang.erlang.«length/1», Int.zero_add, Erlang.erlang.«/=/2_integers», Erlang.program.«Elixir.AshStrangler.UuidV8:-encode/4-fun-0-/1».pure, AshStrangler.UuidV8.«-encode/4-fun-0-/1», Lynx.Term.compare_eq_atom, AshStrangler.UuidV8.«pack_payload/2», AshStrangler.UuidV8.«offset!/2», ↓Erlang.erlang.«-/2_integers», Int.reduceSub, Erlang.erlang.«+/2», Lynx.Except.throw_eq_error, Option.bind_eq_bind, Erlang.erlang.«bit_size/1», Erlang.erlang.«-/2», AshStrangler.UuidV8.«format/1», decide_eq_true_eq, Int.add_zero, Erlang.erlang.«-/1», Erlang.erlang.«</2_integers», Int.reduceNeg, hlo, hhi, Lynx.Term.Bitstring.extract_some, Lynx.Term.Bitstring.extract_none, Lynx.Term.Bitstring.ofBits_bitSize, Lynx.Term.Bitstring.pack_toBits, Lynx.Term.Bitstring.pack_bitSize, Lynx.Term.Bitstring.integerBits_length, Lynx.Term.Bitstring.valid_aligned, Lynx.Term.Bitstring.integerSegment_bits, Lynx.Term.Bitstring.binarySegment_bits, Lynx.Term.Bitstring.append_bits, Lynx.Term.Bitstring.integerBits_add, Lynx.Term.Bitstring.integerBits_decodeInteger, Lynx.Term.Bitstring.decodeInteger_integerBits, Lynx.Term.Bitstring.matchInteger_take, Lynx.Term.Bitstring.matchEnd_bits, Lynx.Term.Bitstring.matchTail_bits, Int.add_sub_cancel]
              simp only [hsh1, hsh2, ↓decide, hc, hlo, hhi]
              have hpack : Lynx.Term.Bitstring.integerSegment (Lynx.Term.integer (n + 2147483648)) (Lynx.Term.integer 32) 1 false
                  = Except.ok (Lynx.Term.Bitstring.ofBits (Lynx.Term.Bitstring.integerBits (n + 2147483648) 32 false)) :=
                Lynx.Term.Bitstring.integerSegment_bits (n + 2147483648) 32
              have hbase : Lynx.Term.Bitstring.binarySegment (Lynx.Term.bitstring { data := #[] } 0 UuidV8.«strip_hyphens/1»._proof_8) (Lynx.Term.atom "all") 1
                  = Except.ok (Lynx.Term.Bitstring.ofBits ([] : List Bool)) := by
                exact Lynx.Term.Bitstring.binarySegment_bits []
              have hpad : Lynx.Term.Bitstring.integerSegment (Lynx.Term.integer 0) (Lynx.Term.integer 62) 1 false
                  = Except.ok (Lynx.Term.Bitstring.ofBits (Lynx.Term.Bitstring.integerBits 0 62 false)) :=
                Lynx.Term.Bitstring.integerSegment_bits 0 62
              have hmpad : ∀ (bits : List Bool) (w : Nat), w ≤ bits.length →
                  Lynx.Term.Bitstring.matchInteger (Lynx.Term.Bitstring.ofBits bits) (Lynx.Term.integer w) 1 false false
                    = some (Lynx.Term.integer (Lynx.Term.Bitstring.decodeInteger (bits.take w) false), Lynx.Term.Bitstring.ofBits (bits.drop w)) := by
                intro bits w hw
                exact Lynx.Term.Bitstring.matchInteger_take bits w hw
              have hseg : ∀ (v : Int) (w : Nat), 0 ≤ w →
                  Lynx.Term.Bitstring.integerSegment (Lynx.Term.integer v) (Lynx.Term.integer w) 1 false
                    = Except.ok (Lynx.Term.Bitstring.ofBits (Lynx.Term.Bitstring.integerBits v w false)) := by
                intro v w _
                exact Lynx.Term.Bitstring.integerSegment_bits v w
              have hseg16 : ∀ v : Int, Lynx.Term.Bitstring.integerSegment (Lynx.Term.integer v) (Lynx.Term.integer 16) 1 false
                  = Except.ok (Lynx.Term.Bitstring.ofBits (Lynx.Term.Bitstring.integerBits v 16 false)) := fun v => Lynx.Term.Bitstring.integerSegment_bits v 16
              have hseg12 : ∀ v : Int, Lynx.Term.Bitstring.integerSegment (Lynx.Term.integer v) (Lynx.Term.integer 12) 1 false
                  = Except.ok (Lynx.Term.Bitstring.ofBits (Lynx.Term.Bitstring.integerBits v 12 false)) := fun v => Lynx.Term.Bitstring.integerSegment_bits v 12
              have hseg20 : ∀ v : Int, Lynx.Term.Bitstring.integerSegment (Lynx.Term.integer v) (Lynx.Term.integer 20) 1 false
                  = Except.ok (Lynx.Term.Bitstring.ofBits (Lynx.Term.Bitstring.integerBits v 20 false)) := fun v => Lynx.Term.Bitstring.integerSegment_bits v 20
              have hseg4 : ∀ v : Int, Lynx.Term.Bitstring.integerSegment (Lynx.Term.integer v) (Lynx.Term.integer 4) 1 false
                  = Except.ok (Lynx.Term.Bitstring.ofBits (Lynx.Term.Bitstring.integerBits v 4 false)) := fun v => Lynx.Term.Bitstring.integerSegment_bits v 4
              have hseg62 : ∀ v : Int, Lynx.Term.Bitstring.integerSegment (Lynx.Term.integer v) (Lynx.Term.integer 62) 1 false
                  = Except.ok (Lynx.Term.Bitstring.ofBits (Lynx.Term.Bitstring.integerBits v 62 false)) := fun v => Lynx.Term.Bitstring.integerSegment_bits v 62
              have hseg2 : ∀ v : Int, Lynx.Term.Bitstring.integerSegment (Lynx.Term.integer v) (Lynx.Term.integer 2) 1 false
                  = Except.ok (Lynx.Term.Bitstring.ofBits (Lynx.Term.Bitstring.integerBits v 2 false)) := fun v => Lynx.Term.Bitstring.integerSegment_bits v 2
              have hmi20 : ∀ (bits : List Bool), 20 ≤ bits.length →
                  Lynx.Term.Bitstring.matchInteger (Lynx.Term.Bitstring.ofBits bits) (Lynx.Term.integer 20) 1 false false
                    = some (Lynx.Term.integer (Lynx.Term.Bitstring.decodeInteger (bits.take 20) false), Lynx.Term.Bitstring.ofBits (bits.drop 20)) := by
                intro bits h
                exact Lynx.Term.Bitstring.matchInteger_take bits 20 h
              have hmi12 : ∀ (bits : List Bool), 12 ≤ bits.length →
                  Lynx.Term.Bitstring.matchInteger (Lynx.Term.Bitstring.ofBits bits) (Lynx.Term.integer 12) 1 false false
                    = some (Lynx.Term.integer (Lynx.Term.Bitstring.decodeInteger (bits.take 12) false), Lynx.Term.Bitstring.ofBits (bits.drop 12)) := by
                intro bits h
                exact Lynx.Term.Bitstring.matchInteger_take bits 12 h
              have hmi62 : ∀ (bits : List Bool), 62 ≤ bits.length →
                  Lynx.Term.Bitstring.matchInteger (Lynx.Term.Bitstring.ofBits bits) (Lynx.Term.integer 62) 1 false false
                    = some (Lynx.Term.integer (Lynx.Term.Bitstring.decodeInteger (bits.take 62) false), Lynx.Term.Bitstring.ofBits (bits.drop 62)) := by
                intro bits h
                exact Lynx.Term.Bitstring.matchInteger_take bits 62 h
              have hmi32 : ∀ (bits : List Bool), 32 ≤ bits.length →
                  Lynx.Term.Bitstring.matchInteger (Lynx.Term.Bitstring.ofBits bits) (Lynx.Term.integer 32) 1 false false
                    = some (Lynx.Term.integer (Lynx.Term.Bitstring.decodeInteger (bits.take 32) false), Lynx.Term.Bitstring.ofBits (bits.drop 32)) := by
                intro bits h
                exact Lynx.Term.Bitstring.matchInteger_take bits 32 h
              have hofBits : ∀ bits : List Bool, Lynx.Term.Bitstring.ofBits bits = Lynx.Term.bitstring (Lynx.Term.Bitstring.pack bits) ⟨bits.length % 8, Nat.mod_lt bits.length (by omega)⟩ (Lynx.Term.Bitstring.pack_valid bits) := fun bits => rfl
              have hbinU2 : ∀ (bytes : ByteArray) (last : Fin 8) (hv : Lynx.Term.Bitstring.Valid bytes last),
                  Lynx.Term.Bitstring.binarySegment (Lynx.Term.bitstring bytes last hv) (Lynx.Term.atom "all") 1
                    = Except.ok (Lynx.Term.bitstring bytes last hv) := by
                intro bytes last hv
                simp [Lynx.Term.Bitstring.binarySegment, Nat.mod_one]
              have hsizeU2 : ∀ (bytes : ByteArray) (last : Fin 8) (hv : Lynx.Term.Bitstring.Valid bytes last),
                  (match Lynx.Term.bitstring bytes last hv with
                    | Lynx.Term.bitstring b l _ => Except.ok (Lynx.Term.integer (Lynx.Term.Bitstring.bitSize b l))
                    | x => Except.error (Lynx.Exception.error (Lynx.Term.atom "badarg")))
                    = Except.ok (Lynx.Term.integer (Lynx.Term.Bitstring.bitSize bytes last)) := fun _ _ _ => rfl
              have hsizeU3 : ∀ (bits : List Bool) (hp : bits.length % 8 < 8),
                  Lynx.Term.Bitstring.bitSize (Lynx.Term.Bitstring.pack bits) ⟨bits.length % 8, hp⟩ = bits.length := fun bits hp => Lynx.Term.Bitstring.pack_bitSize bits
              have haff : ∀ (l : List Bool) (acc : Nat),
                  l.foldl (fun v bit => v * 2 + if bit then 1 else 0) acc
                    = acc * 2 ^ l.length + Lynx.Term.Bitstring.decodeInteger l false := by
                intro l acc
                induction l generalizing acc with
                | nil => simp [Lynx.Term.Bitstring.decodeInteger]
                | cons x xs ih =>
                  rw [List.foldl_cons, ih (acc * 2 + if x then 1 else 0), List.length_cons]
                  have hunfold : Lynx.Term.Bitstring.decodeInteger (x :: xs) false
                      = xs.foldl (fun v bit => v * 2 + if bit then 1 else 0) (if x then 1 else 0) := by
                    simp only [Lynx.Term.Bitstring.decodeInteger, ↓reduceIte, List.foldl_cons]
                    cases x <;> simp
                  rw [hunfold, ih (if x then 1 else 0)]
                  cases x <;>
                    simp only [Nat.pow_succ, Nat.add_mul, Nat.mul_one, Nat.mul_zero, Nat.one_mul, Nat.zero_mul, Nat.mul_add, Nat.mul_comm, Nat.mul_assoc, Nat.mul_left_comm, Nat.add_assoc]
              have hcomp : ∀ (a b : List Bool),
                  Lynx.Term.Bitstring.decodeInteger (a ++ b) false
                    = Lynx.Term.Bitstring.decodeInteger a false * 2 ^ b.length + Lynx.Term.Bitstring.decodeInteger b false := by
                intro a b
                have hu1 : Lynx.Term.Bitstring.decodeInteger (a ++ b) false
                    = (a ++ b).foldl (fun v bit => v * 2 + if bit then 1 else 0) 0 := by
                  simp only [Lynx.Term.Bitstring.decodeInteger]
                  rw [if_neg (by simp)]
                have hu2 : Lynx.Term.Bitstring.decodeInteger a false
                    = a.foldl (fun v bit => v * 2 + if bit then 1 else 0) 0 := by
                  simp only [Lynx.Term.Bitstring.decodeInteger]
                  rw [if_neg (by simp)]
                rw [hu1, List.foldl_append, haff b (a.foldl (fun v bit => v * 2 + if bit then 1 else 0) 0), <- hu2]
              have hszDrop : ∀ (bytes : ByteArray) (k : Nat),
                  ((bytes.data.toList.drop k).toArray).size = bytes.size - k := by
                intro bytes k
                simp [Array.size, ByteArray.size, List.length_drop, -Array.length_toList]
              have hbinB : ∀ (bytes : ByteArray) (last : Fin 8) (hv : Lynx.Term.Bitstring.Valid bytes last) (w : Nat),
                  last = 0 → w * 8 ≤ bytes.size * 8 →
                  Lynx.Term.Bitstring.matchBinary (Lynx.Term.bitstring bytes last hv) (Lynx.Term.integer w) 8
                    = some (Lynx.Term.bitstring ⟨(bytes.data.toList.take w).toArray⟩ 0 (Lynx.Term.Bitstring.valid_aligned _),
                            Lynx.Term.bitstring ⟨(bytes.data.toList.drop w).toArray⟩ 0 (Lynx.Term.Bitstring.valid_aligned _)) := by
                intro bytes last hv w hlast hle
                subst hlast
                simp only [Lynx.Term.Bitstring.matchBinary]
                have hbs : Lynx.Term.Bitstring.bitSize bytes (0 : Fin 8) = bytes.size * 8 := by
                  simp only [Lynx.Term.Bitstring.bitSize]
                  split <;> simp_all <;> omega
                have hguard : (0 : Int) ≤ ↑w ∧ 1 ≤ 8 ∧ 8 ≤ 256 ∧ ((w : Int).toNat * 8) ≤ Lynx.Term.Bitstring.bitSize bytes (0 : Fin 8) := by
                  refine ⟨by omega, ⟨by decide, ⟨by decide, ?_⟩⟩⟩
                  rw [hbs]
                  exact hle
                simp only [if_pos hguard]
                split
                · simp only [show ((w : Int).toNat = w) from by simp]
                  simp only [show ((w * 8) / 8 = w) from by omega]
                · exfalso
                  have hA : (⟨0, by decide⟩ : Fin 8) = 0 := rfl
                  have hB : w * 8 % 8 = 0 := by omega
                  simp [hA, hB] at *
              have hmtB : ∀ (bytes : ByteArray) (last : Fin 8) (hv : Lynx.Term.Bitstring.Valid bytes last) (w : Nat),
                  last = 0 → Lynx.Term.Bitstring.bitSize bytes last = w * 8 →
                  Lynx.Term.Bitstring.matchTail (Lynx.Term.bitstring bytes last hv) (Lynx.Term.integer w) 8 = true := by
                intro bytes last hv w hlast h
                subst hlast
                simp only [Lynx.Term.Bitstring.matchTail]
                split
                · simp only [show ((w : Int).toNat = w) from by simp, h]
                  rw [decide_eq_true (by exact ⟨Int.zero_le_ofNat w, trivial⟩)]
                · omega
              have hmiB8 : ∀ (bytes : ByteArray) (fin : Fin 8) (hv : Lynx.Term.Bitstring.Valid bytes fin), fin = 0 → 1 ≤ bytes.size →
                  Lynx.Term.Bitstring.matchInteger (Lynx.Term.bitstring bytes fin hv) (Lynx.Term.integer 8) 1 false false
                    = some (Lynx.Term.integer (Lynx.Term.Bitstring.decodeInteger ((Lynx.Term.Bitstring.toBits bytes 0).take 8) false),
                            Lynx.Term.Bitstring.ofBits ((Lynx.Term.Bitstring.toBits bytes 0).drop 8)) := by
                intro bytes fin hv hfin hsz
                have hsubj : Lynx.Term.bitstring bytes fin hv
                    = Lynx.Term.Bitstring.ofBits (Lynx.Term.Bitstring.toBits bytes 0) := by
                  have h0 : fin = (0 : Fin 8) := hfin
                  subst h0
                  rw [Lynx.Term.Bitstring.ofBits_toBits_aligned]
                rw [hsubj]
                exact Lynx.Term.Bitstring.matchInteger_take _ 8 (by
                  rw [Lynx.Term.Bitstring.toBits_length_aligned]
                  omega)
              simp [hpack, hbase, hpad, hseg16, hseg12, hseg20, hseg4, hseg62, hseg2, hmi20, hmi12, hmi62, hmi32, Lynx.Term.Bitstring.append_bits, Lynx.Term.Bitstring.ofBits_bitSize, Lynx.Term.Bitstring.matchEnd_bits, List.append_nil, List.take_append, List.drop_append, List.length_append]
              simp only [hofBits]
              simp only [hbinU2, hsizeU2, hsizeU3, ↓reduceIte, decide_eq_true_eq]
              simp only [← hofBits]
              simp [hpad, hseg62, hseg16, hseg12, hseg20, hseg4, hseg2, hmi20, hmi12, hmi62, hmi32, Lynx.Term.Bitstring.append_bits, Lynx.Term.Bitstring.matchEnd_bits, List.append_nil, List.take_append, List.drop_append, List.length_append, Except.bind, Lynx.Term.Bitstring.integerBits_length]
              have hlenQ : ∀ (bits : List Bool), bits.length = 128 →
                  List.length (Lynx.Term.Bitstring.pack bits).data.toList = 16 := by
                intro bits hb
                simp [hb, Lynx.Term.Bitstring.pack_size]
              first
                | split <;> (first | omega | simp_all [hifTakenNe, hifDropNe, Lynx.Term.Bitstring.pack_size, List.length_append, Lynx.Term.Bitstring.integerBits_length, hpackLen, ↓decide, hc, hbinU2, hpad, hsizeU3] | simp [↓decide, hbinU2, hpad])
                | simp_all [hpackLen, ↓decide, hc, hbinU2, hpad, hsizeU3]
                | set_option maxHeartbeats 4000000000 in set_option maxRecDepth 100000 in simp [hifDropNe, List.length_append, Lynx.Term.Bitstring.integerBits_length, Nat.reduceAdd, Nat.reduceDiv, Nat.reduceSub, Nat.reduceMul]
              have hszD2 : ∀ (bytes : ByteArray) (k : Nat),
                  ((bytes.data.toList.drop k).toArray).size = bytes.size - k := by
                intro bytes k
                simp [Array.size, ByteArray.size, List.length_drop, -Array.length_toList]
              have hbinP2 : ∀ (bits : List Bool) (fin : Fin 8) {q : Lynx.Term.Bitstring.Valid (Lynx.Term.Bitstring.pack bits) fin} (w : Nat), fin = 0 → w * 8 ≤ ((bits.length + 7) / 8) * 8 →
                  Lynx.Term.Bitstring.matchBinary (Lynx.Term.bitstring (Lynx.Term.Bitstring.pack bits) fin q) (Lynx.Term.integer w) 8
                    = some (Lynx.Term.bitstring ⟨((Lynx.Term.Bitstring.pack bits).data.toList.take w).toArray⟩ 0 (Lynx.Term.Bitstring.valid_aligned _),
                            Lynx.Term.bitstring ⟨((Lynx.Term.Bitstring.pack bits).data.toList.drop w).toArray⟩ 0 (Lynx.Term.Bitstring.valid_aligned _)) := by
                intro bits fin q w hfin hw
                subst hfin
                refine hbinB _ (0 : Fin 8) q w rfl ?_
                rw [Lynx.Term.Bitstring.pack_size bits]
                exact hw
              simp [hszD2, Lynx.Term.Bitstring.matchBinary, Lynx.Term.Bitstring.matchTail, Lynx.Term.Bitstring.matchInteger, AshStrangler.UuidV8.«format/1», AshStrangler.UuidV8.«-format/1-fun-0-/1», Elixir.Base.«encode16/2», Elixir.Base.«encode16lower/2», Elixir.Keyword.«get/3», Erlang.erlang.«iolist_to_binary/1», Lynx.Conversions.iodataBytes, Lynx.Term.Bitstring.bitSize, Lynx.apply_eq, ↓decide, hc, hbinU2, hsizeU3, Lynx.Term.Bitstring.integerBits_length, Lynx.Term.Bitstring.pack_size, List.length_append]
              have hdK : ∀ (bits : List Bool) (k : Nat), bits.length = 128 → k < 16 →
                  ¬({data := (List.drop k (Lynx.Term.Bitstring.pack bits).data.toList).toArray} = ByteArray.empty) :=
                fun bits k hb hk => hpackDropNe bits k (by rw [hb]; simp; omega)
              repeat (first
                | split <;> (first
                    | omega
                    | exact absurd (by assumption) (hpackDropNe _ 4
                        (by simp [Lynx.Term.Bitstring.integerBits_length, List.length_append]))
                    | (exfalso; simp only [ByteArray.size, Array.size_eq_length_toList, hpackLen, Lynx.Term.Bitstring.bitSize, Lynx.Term.Bitstring.pack_size, List.length_append, Lynx.Term.Bitstring.integerBits_length, List.length_drop, hszD2] at *; omega)
                    | set_option maxHeartbeats 4000000000 in simp_all [hifTakenNe, Lynx.Term.Bitstring.bitSize, hbitSizeWhole, hbitSizeWhole0, htakenNe0, Lynx.Dispatcher.pure_pure, AshStrangler.UuidV8.«format/1», AshStrangler.UuidV8.«-format/1-fun-0-/1», Elixir.Enum.«map_join/3», Elixir.Enum.«-map_join/3-fun-0-/1», Elixir.Enum.«map_intersperse/3», AshStrangler.UuidV8.«decode/4», AshStrangler.UuidV8.«strip_hyphens/1», hdecAll, hmpad, hmi20, hmi12, hmi62, hmi32, hofBits, hbinU2, hsizeU2, hsizeU3, hszD2, hpackDropNe, hifDropNe, hpackLen, hszDrop, Nat.reduceAdd, Nat.reduceSub, Nat.reduceDiv, Nat.reduceMul, Array.size_eq_length_toList, ByteArray.size, hszD2, Lynx.Term.Bitstring.bitSize, Lynx.Term.Bitstring.pack_size, List.length_drop, List.length_append, Lynx.Term.Bitstring.integerBits_length, ↓decide, hc, hbinU2, hsizeU3]
                    | set_option maxHeartbeats 4000000000 in set_option maxRecDepth 100000 in simp [Lynx.Term.Bitstring.bitSize, hbitSizeWhole, hbitSizeWhole0, htakenNe0, Lynx.Dispatcher.pure_pure, AshStrangler.UuidV8.«format/1», AshStrangler.UuidV8.«-format/1-fun-0-/1», Elixir.Enum.«map_join/3», Elixir.Enum.«-map_join/3-fun-0-/1», Elixir.Enum.«map_intersperse/3», AshStrangler.UuidV8.«decode/4», AshStrangler.UuidV8.«strip_hyphens/1», hdecAll, hmpad, hmi20, hmi12, hmi62, hmi32, hofBits, hbinU2, hsizeU2, hsizeU3, hszD2, hpackDropNe, hifDropNe, Lynx.Term.Bitstring.pack_size, List.length_append, Lynx.Term.Bitstring.integerBits_length, hpackLen, hpackLen, Lynx.Term.Bitstring.bitSize, Lynx.Term.Bitstring.pack_size, List.length_append, Lynx.Term.Bitstring.integerBits_length, hszD2, ↓decide, hc, hbinU2, hsizeU3, Array.size, ByteArray.size, List.length_drop, -Array.length_toList])
                | omega)
              have hlenQ2 : ∀ (bits : List Bool), bits.length = 128 →
                  List.length (Lynx.Term.Bitstring.pack bits).data.toList = 16 := by
                intro bits hb
                simp [hb, Lynx.Term.Bitstring.pack_size]
              have hne : ∀ (bytes : ByteArray) (k : Nat), k < bytes.size →
                  ¬(({ data := (List.drop k bytes.data.toList).toArray } : ByteArray) = ByteArray.empty) := by
                intro bytes k hk
                simp only [ByteArray.ext_iff]
                simp
                omega
              rw [if_neg (hne _ 4 (by simp [Lynx.Term.Bitstring.pack_size, hlenQ2, Lynx.Term.Bitstring.integerBits_length, List.length_append]))]
              simp only [ByteArray.size, List.size_toArray, List.length_drop, hlenQ2, Lynx.Term.Bitstring.integerBits_length, List.length_append, Nat.reduceMul, Nat.reduceSub]
              rw [if_pos (by decide : (16 : Nat) ≤ 96)]
              set_option maxHeartbeats 4000000000 in set_option maxRecDepth 1000000 in simp only [Lynx.Term.Bitstring.extract]
              simp only [ByteArray.size, List.size_toArray, List.length_drop, hlenQ2, hszD2, Lynx.Term.Bitstring.integerBits_length, List.length_append, Nat.reduceMul, Nat.reduceSub, ↓decide, ↓reduceIte, decide_eq_true_eq, hbinB, hmtB, hmiB8, hbinU2, hsizeU3]
              rw [if_neg (hne _ 6 (by simp [Lynx.Term.Bitstring.pack_size, hlenQ2, Lynx.Term.Bitstring.integerBits_length, List.length_append]))]
              rw [if_pos (by
                simp only [Array.size_eq_length_toList, hlenQ2, hszD2, List.size_toArray, List.length_drop, Lynx.Term.Bitstring.integerBits_length, List.length_append, Nat.reduceMul, ↓decide, decide_eq_true_eq]
                omega)]
              set_option maxHeartbeats 4000000000 in set_option maxRecDepth 1000000 in simp only [Lynx.Term.Bitstring.extract]
              have hneG : ∀ (l : List UInt8) (k : Nat), k < l.length →
                  ¬(({ data := (List.drop k l).toArray } : ByteArray) = ByteArray.empty) := by
                intro l k hk
                simp only [ByteArray.ext_iff]
                simp
                omega
              rw [if_neg (hneG _ (Int.toNat 2) (by
                simp only [hlenQ2, hszD2, List.size_toArray, List.length_drop, Lynx.Term.Bitstring.integerBits_length, List.length_append, Nat.reduceSub]
                omega))]
              simp [reduceCtorEq, hlenQ2, hne, List.length_drop, Lynx.Term.Bitstring.integerBits_length, List.length_append]
              set_option maxHeartbeats 4000000000 in set_option maxRecDepth 1000000 in simp only [Elixir.Enum.«map_join/3», Enum.«map_intersperse/3», Enum.«map_intersperse_list/3», Enum.«map_reduce/3», Enum.«any?/2», Enum.«predicate_list/3», Lynx.Except.guard, Lynx.Except.tryWith, Erlang.erlang.«is_list/1», Lynx.Term.Bitstring.toBits, Lynx.Term.true, Lynx.Dispatcher.pure_pure, Lynx.apply_eq, reduceCtorEq, ↓reduceIte, ↓decide]
              omega
            | _ => simp [«part_round_trip_32:requires/1»] at requires
            trace_state
            simp only [hifDropNe, hpackDropNe, hszD2, hszDrop, Lynx.Term.Bitstring.bitSize, Lynx.Term.Bitstring.pack_size, List.length_append, Lynx.Term.Bitstring.integerBits_length, hpackLen, Array.size_eq_length_toList, List.length_drop, ByteArray.size, Nat.reduceAdd, Nat.reduceSub, Nat.reduceDiv, Nat.reduceMul, if_neg (hguard4 n), if_neg (hguard6 n), if_neg (hguard8 n), if_neg (hguard10 n), vreduceIte, vdecide, ↓decide]
            trace_state
            first | simp only [Lynx.apply_eq] | skip
            first | set_option maxRecDepth 100000 in simp only [Lynx.Dispatcher.pure_pure, Elixir.Enum.«map_join/3», Elixir.Enum.«-map_join/3-fun-0-/1», AshStrangler.UuidV8.«decode/4», AshStrangler.UuidV8.«strip_hyphens/1», Elixir.Base.«encode16/2», Elixir.Base.«encode16lower/2», Elixir.Keyword.«get/3», Erlang.erlang.«iolist_to_binary/1», Lynx.Conversions.iodataBytes] | skip
            trace_state
            first | set_option maxRecDepth 50000 in simp only [Lynx.Term.Bitstring.bitSize, Lynx.Term.Bitstring.pack_size, List.length_append, Lynx.Term.Bitstring.integerBits_length, Lynx.Dispatcher.pure_pure] | skip
            trace_state
            first | simp only [Lynx.Except.pure_eq_ok] | skip
            trace_state
            first | simp only [AshStrangler.UuidV8.«format/1», AshStrangler.UuidV8.«-format/1-fun-0-/1»] | skip
            trace_state
            first | set_option maxRecDepth 50000 in simp only [Lynx.Term.Bitstring.bitSize, Lynx.Term.Bitstring.pack_size, List.length_append, Lynx.Term.Bitstring.integerBits_length, Elixir.Base.«encode16/2», Elixir.Base.«encode16lower/2», Elixir.Keyword.«get/3»] | skip
            trace_state
            first | simp only [Erlang.erlang.«iolist_to_binary/1», Lynx.Conversions.iodataBytes] | skip
            trace_state
            first | simp only [hmpad, hmi20, hmi12, hmi62, hmi32, hofBits, Lynx.Term.Bitstring.matchBinary, Lynx.Term.Bitstring.matchTail, Lynx.Term.Bitstring.matchInteger, Lynx.Term.Bitstring.bitSize] | skip
            trace_state
            first | simp only [Lynx.Except.andAlso, Except.bind, ↓Lynx.Except.bindReturned] | skip
            trace_state
            first | simp only [hdecAll] | skip
            trace_state
            first | simp only [hpackLen, Array.size_eq_length_toList, ByteArray.size, List.length_drop, List.length_append, Lynx.Term.Bitstring.integerBits_length, Lynx.Term.Bitstring.pack_size, vreduceIte, vdecide] | skip
            trace_state
            first | simp only [hc, hbinU2, hsizeU3, ↓decide] | skip
            trace_state
            first | set_option maxRecDepth 100000 in simp only [Lynx.Term.Bitstring.bitSize, Lynx.Term.Bitstring.pack_size, List.length_append, Lynx.Term.Bitstring.integerBits_length, Nat.reduceAdd, Nat.reduceSub, Nat.reduceDiv, Nat.reduceMul, vreduceIte, vdecide, ↓reduceIte, ↓decide, AshStrangler.UuidV8.«-format/1-fun-0-/1», Erlang.program.«Elixir.Enum:-map_join/3-fun-0-/1».pure, if_neg (hguard4 n), if_neg (hguard6 n), if_neg (hguard8 n), if_neg (hguard10 n), Erlang.erlang.«=</2_integers», Erlang.erlang.«>=/2_integers», Int.reduceLE, Std.le_refl, Int.zero_le_ofNat] | skip
            trace_state
            repeat (first
              | set_option maxRecDepth 100000 in simp only [Lynx.Term.Bitstring.bitSize, Lynx.Term.Bitstring.pack_size, List.length_append, Lynx.Term.Bitstring.integerBits_length, Nat.reduceAdd, Nat.reduceSub, Nat.reduceDiv, Nat.reduceMul, vreduceIte, vdecide, ↓reduceIte, ↓decide, AshStrangler.UuidV8.«-format/1-fun-0-/1», Erlang.program.«Elixir.Enum:-map_join/3-fun-0-/1».pure, if_neg (hguard4 n), if_neg (hguard6 n), if_neg (hguard8 n), if_neg (hguard10 n), Erlang.erlang.«=</2_integers», Erlang.erlang.«>=/2_integers», Int.reduceLE, Std.le_refl, Int.zero_le_ofNat]
              | split <;> (first
                  | omega
                  | simp only [hdecAll, hmpad, hmi20, hmi12, hmi62, hmi32, hofBits, hpackLen, Array.size_eq_length_toList, List.length_drop, ByteArray.size, Nat.reduceAdd, Nat.reduceSub, Nat.reduceDiv, Nat.reduceMul, vreduceIte, vdecide, ↓reduceIte, ↓decide, if_neg (hguard4 n), if_neg (hguard6 n), if_neg (hguard8 n), if_neg (hguard10 n)] <;> omega
                  | exact absurd (by assumption) (hguard4 n)
                  | exact absurd (by assumption) (hguard6 n)
                  | exact absurd (by assumption) (hguard8 n)
                  | exact absurd (by assumption) (hguard10 n)
                  | simp_all [↓decide])
              | omega)
            first
              | exact absurd (by assumption) (hguard4 n)
              | exact absurd (by assumption) (hguard6 n)
              | exact absurd (by assumption) (hguard8 n)
              | exact absurd (by assumption) (hguard10 n)
              | skip
            first
              | set_option maxRecDepth 50000 in simp only [Lynx.Term.Bitstring.bitSize, Lynx.Term.Bitstring.pack_size, List.length_append, Lynx.Term.Bitstring.integerBits_length, Lynx.Except.pure_eq_ok, Except.bind, ↓Lynx.Except.bindReturned, ↓Lynx.Except.guardReturned, Erlang.erlang.«is_list/1».eq_2, Lynx.Dispatcher.pure_pure, Erlang.program.«Elixir.Enum:-map_join/3-fun-0-/1».pure, Erlang.program.«Elixir.AshStrangler.UuidV8:-format/1-fun-0-/1».pure]
              | skip
            repeat (first
              | set_option maxRecDepth 100000 in simp only [Lynx.Term.Bitstring.bitSize, Lynx.Term.Bitstring.pack_size, List.length_append, Lynx.Term.Bitstring.integerBits_length, Elixir.Enum.«map_join/3», Elixir.Enum.«map_intersperse/3», Elixir.Enum.«map_intersperse_list/3», Elixir.Enum.«-map_join/3-fun-0-/2», Elixir.Base.«encode16/2», Elixir.Base.«encode16lower/2», Elixir.Keyword.«get/3», Erlang.erlang.«iolist_to_binary/1», Lynx.Conversions.iodataBytes, ↓reduceIte, ↓decide, Nat.reduceAdd, Nat.reduceSub, Nat.reduceDiv, Nat.reduceMul, vreduceIte, vdecide, Int.reduceAdd, Int.reduceSub, Int.reduceDiv, Int.reduceMul, Lynx.Term.compare_atoms, Lynx.Term.equal_eq_decide, Lynx.Term.compare_eq_nil, Erlang.erlang.«==/2», if_neg (hguard4 n), if_neg (hguard6 n), if_neg (hguard8 n), if_neg (hguard10 n)]
              | split <;> (first
                  | omega
                  | exact absurd (by assumption) (hguard4 n)
                  | exact absurd (by assumption) (hguard6 n)
                  | exact absurd (by assumption) (hguard8 n)
                  | exact absurd (by assumption) (hguard10 n)
                  | simp_all [↓decide])
              | omega)
            first
              | set_option maxRecDepth 50000 in simp only [Lynx.Term.Bitstring.bitSize, Lynx.Term.Bitstring.pack_size, List.length_append, Lynx.Term.Bitstring.integerBits_length, AshStrangler.UuidV8.«decode/4», AshStrangler.UuidV8.«strip_hyphens/1», AshStrangler.UuidV8.«split/1», AshStrangler.UuidV8.«unpack/2», Elixir.Base.«decode16mixed!/1», hdecFix, hpairInst, htab4, hmi32, hmi20, hmi12, hmi62, hmpad, hdecAll, hofBits, ↓reduceIte, ↓decide, Nat.reduceAdd, Nat.reduceSub, Nat.reduceDiv, Nat.reduceMul, vreduceIte, vdecide, Array.size_eq_length_toList, List.length_drop, ByteArray.size, hpackLen]
              | skip
            repeat (first
              | set_option maxRecDepth 100000 in simp only [AshStrangler.UuidV8.«decode/4», AshStrangler.UuidV8.«strip_hyphens/1», AshStrangler.UuidV8.«split/1», AshStrangler.UuidV8.«unpack/2», Elixir.Base.«decode16mixed!/1», hdecFix, hpairInst, htab4, hmi32, hmi20, hmi12, hmi62, hmpad, hdecAll, hofBits, ↓reduceIte, ↓decide, Nat.reduceAdd, Nat.reduceSub, Nat.reduceDiv, Nat.reduceMul, vreduceIte, vdecide, Array.size_eq_length_toList, List.length_drop, ByteArray.size, hpackLen, Lynx.Term.Bitstring.matchInteger, Lynx.Term.Bitstring.matchBinary, Lynx.Term.Bitstring.matchTail, Lynx.Term.Bitstring.bitSize, Lynx.Dispatcher.pure_pure, Erlang.program.«Elixir.AshStrangler.UuidV8:-format/1-fun-0-/1».pure, AshStrangler.UuidV8.«-format/1-fun-0-/1», Elixir.Enum.«map_join/3», Elixir.Enum.«map_intersperse/3», Elixir.Enum.«map_intersperse_list/3», Elixir.Enum.«-map_join/3-fun-0-/2», Elixir.Base.«encode16/2», Elixir.Base.«encode16lower/2», Elixir.Keyword.«get/3», Erlang.erlang.«iolist_to_binary/1», Lynx.Conversions.iodataBytes, ↓Lynx.Except.guardReturned, Erlang.erlang.«is_list/1».eq_2, Lynx.Except.pure_eq_ok, Except.bind, ↓Lynx.Except.bindReturned, Lynx.Term.compare_atoms, Lynx.Term.equal_eq_decide, Lynx.Term.compare_eq_nil, Erlang.erlang.«==/2», if_neg (hguard4 n), if_neg (hguard6 n), if_neg (hguard8 n), if_neg (hguard10 n)]
              | split <;> (first
                  | omega
                  | exact absurd (by assumption) (hguard4 n)
                  | exact absurd (by assumption) (hguard6 n)
                  | exact absurd (by assumption) (hguard8 n)
                  | exact absurd (by assumption) (hguard10 n)
                  | simp_all [↓decide])
              | omega)
      ⟩


      """
    )
  end
end

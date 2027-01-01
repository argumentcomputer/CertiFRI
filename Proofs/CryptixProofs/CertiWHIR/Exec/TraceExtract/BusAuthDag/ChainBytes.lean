import CryptixProofs.CertiWHIR.Exec.TraceExtract.BusBlake2b

/-!
# Boundary 1, Stage 1F-c (Part 1): RFC 7693 Chain Equivalence, `BadRomDagHash`, ROM/DAG Byte Decoders, and `pubEntries` Bridge Helpers
-/

set_option autoImplicit false

namespace Cryptix.CertiWHIR.Exec.TraceExtract

open Finset Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7
  Cryptix.CertiFRI.P3.GoldilocksExt5 Cryptix.CertiFRI.Stark.Model
  Cryptix.CertiWHIR Cryptix.CertiWHIR.Multilinear Cryptix.CertiWHIR.Ext5Air
  Cryptix.CertiWHIR.Blake2b512Air Cryptix.CertiWHIR.Hop3Air Cryptix.CertiWHIR.Hop4Air
  Cryptix.CertiWHIR.Exec.Ext5AirSound Cryptix.CertiWHIR.Exec.Blake2b512AirSound
  Cryptix.CertiWHIR.Exec.Hop4AirSound Cryptix.CertiWHIR.Exec.Refines
open scoped BigOperators

/-! ## 1. RFC 7693 Sequential Chain Equivalence, `BadRomDagHash`, and ROM/DAG Byte Decoders -/

/-- Sequential `BLAKE2b-512` chaining state after `k` non-final 128-byte blocks from `h0`. -/
def blake2bChainDigest (h0 : Digest64) (blockAt : ℕ → Blake2b.Block) : ℕ → Digest64
  | 0 => h0
  | k + 1 =>
    Blake2b.compress (blake2bChainDigest h0 blockAt k) (blockAt k)
      (128 * (k + 1)).toUInt64 0 false

private theorem u64_eq_of_toNat {a b : UInt64} (h : a.toNat = b.toNat) : a = b :=
  UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)

private theorem u8_eq_of_toNat {a b : UInt8} (h : a.toNat = b.toNat) : a = b :=
  UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)

namespace BusAuthDagInternal

theorem gl_toZMod_eq_natCast_toNat (a : Goldilocks) :
    a.toZMod = (a.toNat : GoldilocksField) := by
  rw [gl_toNat_eq_toZMod_val, ZMod.natCast_zmod_val]

theorem list_sum_flatMap_zmod {α : Type*} (l : List α) (f : α → List GoldilocksField) :
    (l.flatMap f).sum = (l.map fun x => (f x).sum).sum := by
  induction l with
  | nil => simp
  | cons a tl ih => simp [List.flatMap_cons, List.sum_append, ih]

theorem filter_flatMap_eq {α β : Type*} (l : List α) (f : α → List β) (p : β → Bool) :
    (l.flatMap f).filter p = l.flatMap (fun x => (f x).filter p) := by
  induction l with
  | nil => rfl
  | cons a tl ih => simp [List.flatMap_cons, List.filter_append, ih]

theorem glNetFlowInt_append (l1 l2 : List GlBusItem) (tag : ℕ) (vals : List Goldilocks) :
    glNetFlowInt (l1 ++ l2) tag vals = glNetFlowInt l1 tag vals + glNetFlowInt l2 tag vals := by
  unfold glNetFlowInt
  simp [List.filter_append, List.map_append, List.sum_append]

theorem glNetFlowInt_filter_tag (l : List GlBusItem) (tag : ℕ) (vals : List Goldilocks) :
    glNetFlowInt l tag vals =
      glNetFlowInt (l.filter fun it => decide (it.2.1 = tag)) tag vals := by
  unfold glNetFlowInt
  congr 2
  rw [List.filter_filter]
  refine List.filter_congr fun it _ => ?_
  by_cases ht : it.2.1 = tag <;> by_cases hv : it.2.2 = vals <;> simp [ht, hv]

theorem glNetFlowInt_flatMap {α : Type*} (l : List α) (f : α → List GlBusItem)
    (tag : ℕ) (vals : List Goldilocks) :
    glNetFlowInt (l.flatMap f) tag vals =
      (l.map fun x => glNetFlowInt (f x) tag vals).sum := by
  induction l with
  | nil => simp [glNetFlowInt]
  | cons a tl ih =>
    simp only [List.flatMap_cons, List.map_cons, List.sum_cons, glNetFlowInt_append, ih]

theorem glSignInt_one : glSignInt (1 : Goldilocks) = 1 := rfl
theorem glSignInt_neg_one : glSignInt (-1 : Goldilocks) = -1 := by decide
theorem glSignInt_zero : glSignInt (0 : Goldilocks) = 0 := by decide

end BusAuthDagInternal

private theorem blake2b_addCounter_128 {n : ℕ} (hn : n + 128 < 2 ^ 64) :
    Blake2b.addCounter n.toUInt64 0 128 = ((n + 128).toUInt64, 0) := by
  unfold Blake2b.addCounter
  have hlt1 : n < 2 ^ 64 := by omega
  have hto1 : n.toUInt64.toNat = n := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hlt1]
  have hadd_toNat : (n.toUInt64 + 128).toNat = n + 128 := by
    rw [UInt64.toNat_add, hto1]
    change (n + 128) % 2 ^ 64 = n + 128
    exact Nat.mod_eq_of_lt hn
  have hnotlt : ¬ (n.toUInt64 + 128 < n.toUInt64) := by
    intro hlt
    have hnat : (n.toUInt64 + 128).toNat < n.toUInt64.toNat := hlt
    omega
  have heq : n.toUInt64 + 128 = (n + 128).toUInt64 :=
    u64_eq_of_toNat (by rw [hadd_toNat, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hn])
  dsimp only
  rw [ite_eq_right_of_eq_false _ _ (eq_false hnotlt), heq]

theorem blake2b_chainBlocks_eq (h0 : Digest64) (blockAt : ℕ → Blake2b.Block) :
    ∀ (n startIdx : ℕ), 128 * (startIdx + n) < 2 ^ 64 →
      Blake2b.chainBlocks (blake2bChainDigest h0 blockAt startIdx) blockAt
        (128 * startIdx).toUInt64 0 startIdx n =
      (blake2bChainDigest h0 blockAt (startIdx + n), (128 * (startIdx + n)).toUInt64, 0)
  | 0, startIdx, _ => by simp [Blake2b.chainBlocks]
  | n + 1, startIdx, hlt => by
    unfold Blake2b.chainBlocks
    have hstep : 128 * startIdx + 128 < 2 ^ 64 := by omega
    rw [blake2b_addCounter_128 hstep]
    have hmul : 128 * startIdx + 128 = 128 * (startIdx + 1) := by omega
    rw [hmul]
    have ih := blake2b_chainBlocks_eq h0 blockAt n (startIdx + 1) (by omega)
    have hassoc : startIdx + 1 + n = startIdx + (n + 1) := by omega
    simpa [blake2bChainDigest, hassoc] using ih

theorem blake2b_hashWithInit_eq_chain (h0 : Digest64) (bytes : ByteArray) (K : ℕ)
    (hK1 : 1 ≤ K) (hKmax : 128 * K < 2 ^ 64) (hsz : bytes.size = 128 * K) :
    Blake2b.hashWithInit h0 bytes =
      Blake2b.compress
        (blake2bChainDigest h0 (fun j => Blake2b.bytesBlock bytes (128 * j)) (K - 1))
        (Blake2b.bytesBlock bytes (128 * (K - 1)))
        (128 * K).toUInt64 0 true := by
  unfold Blake2b.hashWithInit Blake2b.hashBlocksFrom
  rw [hsz]
  have hne : 128 * K ≠ 0 := by omega
  simp only [hne, ↓reduceIte]
  have hnf : (128 * K - 1) / 128 = K - 1 := by omega
  have hfl : 128 * K - 128 * (K - 1) = 128 := by omega
  rw [hnf, hfl]
  have hcb := blake2b_chainBlocks_eq h0 (fun j => Blake2b.bytesBlock bytes (128 * j)) (K - 1) 0 (by omega)
  simp only [Nat.mul_zero, Nat.zero_add] at hcb
  have h0eq : (0 : Nat).toUInt64 = (0 : UInt64) := rfl
  have hcb' : Blake2b.chainBlocks h0 (fun i => Blake2b.bytesBlock bytes (128 * i)) 0 0 0 (K - 1) =
      (blake2bChainDigest h0 (fun j => Blake2b.bytesBlock bytes (128 * j)) (K - 1),
       (128 * (K - 1)).toUInt64, 0) := by
    simpa [blake2bChainDigest, h0eq] using hcb
  rw [hcb']
  have hadd := blake2b_addCounter_128 (n := 128 * (K - 1)) (by omega)
  have h128 : 128 * (K - 1) + 128 = 128 * K := by omega
  rw [show (128 : Nat).toUInt64 = (128 : UInt64) from rfl, hadd, h128]

/-- **Non-Vacuous Concrete Per-Trace `BLAKE2b-512` ROM/DAG Hash-Collision Bad Event:**
Holds on a concrete committed trace `W` iff some `d_chain(isRomBlk = 1)` row `g` of `W` at
block index `j < K` exhibits a genuine `BLAKE2b-512` compression collision `(hIn, blk) ≠ (refPre j, refBlock j)`
producing the exact same digest as the reference chain of `targetBytes`. On any honest trace,
this predicate is identically `False`. -/
def BadRomDagHash {m : ℕ} (W : Fin (2 ^ (m - 2)) → MacroRow Goldilocks)
    (isDChain : Fin (2 ^ (m - 2)) → Prop) (isSM0 : Fin (2 ^ (m - 2)) → Prop)
    (targetBytes : ByteArray) (K : ℕ) : Prop :=
  let h0 := Blake2bDomain.whirTranscriptInit.initState
  let refBlock : ℕ → Blake2b.Block := fun j => Blake2b.bytesBlock targetBytes (128 * j)
  let refPre : ℕ → Digest64 := blake2bChainDigest h0 refBlock
  ∃ (g : Fin (2 ^ (m - 2))),
    isDChain g ∧ W g 2 6 = 1 ∧ (W g 2 12).toNat < K ∧
    let j := (W g 2 12).toNat
    let hIn := if W g 2 4 = 1 then h0 else b2TableOfTrace W (W g 2 3).toNat
    let blk := packTableBlock (packTableOfTrace W isSM0) (W g 2 2).toNat
    (hIn ≠ refPre j ∨ blk ≠ refBlock j) ∧
    Blake2b.compress hIn blk (128 * (j + 1)).toUInt64 0 (decide (j + 1 = K)) =
      Blake2b.compress (refPre j) (refBlock j) (128 * (j + 1)).toUInt64 0 (decide (j + 1 = K))

/-- Concrete per-trace `CoreChipAir` v2 ROM `BLAKE2b-512` collision event. -/
abbrev BadCoreRomHash {m : ℕ} (W : Fin (2 ^ (m - 2)) → MacroRow Goldilocks)
    (prog : Array VmInstr) : Prop :=
  BadRomDagHash W (fun g => coreRowModeOf (W g) = .dChain) (fun g => coreRowModeOf (W g) = .sM0)
    (encodeRomBytes prog) (prog.size / 8)

/-- Concrete per-trace `WhirVerAir` DAG `BLAKE2b-512` collision event. -/
abbrev BadWhirVerDagHash {m : ℕ} (W : Fin (2 ^ (m - 2)) → MacroRow Goldilocks)
    (dagEntries : Array DagEntry) : Prop :=
  BadRomDagHash W (fun g => whirVerRowModeOf (W g) = .dChain) (fun g => whirVerRowModeOf (W g) = .sM0)
    (encodeDagBytes dagEntries) (dagEntries.size / 8)

namespace BusAuthDagInternal

theorem badRomDagHash_congr {m : ℕ} {W : Fin (2 ^ (m - 2)) → MacroRow Goldilocks}
    {p1 p2 q1 q2 : Fin (2 ^ (m - 2)) → Prop} {targetBytes : ByteArray} {K : ℕ}
    (hp : ∀ g, p1 g ↔ p2 g) (hq : ∀ g, q1 g ↔ q2 g) :
    BadRomDagHash W p1 q1 targetBytes K ↔ BadRomDagHash W p2 q2 targetBytes K := by
  have hpEq : p1 = p2 := funext fun g => propext (hp g)
  have hqEq : q1 = q2 := funext fun g => propext (hq g)
  rw [hpEq, hqEq]

end BusAuthDagInternal

/-! ### Exact `ByteArray` & Little-Endian `word64` Decoding Helpers -/

private theorem byteOrZero_append_left {a b : ByteArray} {i : ℕ} (hi : i < a.size) :
    LittleEndian.byteOrZero (a ++ b) i = LittleEndian.byteOrZero a i := by
  unfold LittleEndian.byteOrZero
  have hlt : i < (a ++ b).size := by rw [ByteArray.size_append]; omega
  simp only [hlt, hi, ↓reduceDIte]
  exact ByteArray.getElem_append_left hi

private theorem byteOrZero_append_right {a b : ByteArray} {i : ℕ} (hge : a.size ≤ i) :
    LittleEndian.byteOrZero (a ++ b) i = LittleEndian.byteOrZero b (i - a.size) := by
  unfold LittleEndian.byteOrZero
  by_cases hlt : i < a.size + b.size
  · have h1 : i < (a ++ b).size := by rw [ByteArray.size_append]; omega
    have h2 : i - a.size < b.size := by omega
    simp only [h1, h2, ↓reduceDIte]
    exact ByteArray.getElem_append_right hge
  · have h1 : ¬ i < (a ++ b).size := by rw [ByteArray.size_append]; omega
    have h2 : ¬ i - a.size < b.size := by omega
    simp only [h1, h2, ↓reduceDIte]

private theorem list_forIn_yield_append (f : ℕ → ByteArray) :
    ∀ (l : List ℕ) (acc : ByteArray),
      (forIn (m := Id) l acc fun a s => pure (ForInStep.yield (s ++ f a))).run =
        l.foldl (fun b i => b ++ f i) acc
  | [], _ => rfl
  | a :: tl, acc => by
    simp only [List.forIn_cons, bind, pure, Id.run, List.foldl_cons]
    exact list_forIn_yield_append f tl (acc ++ f a)

private theorem byteArray_loop_forIn_eq (n : ℕ) (f : ℕ → ByteArray) (acc : ByteArray) :
    (Id.run do
      let mut bs := acc
      for i in [0:n] do
        bs := bs ++ f i
      return bs) = (List.range n).foldl (fun b i => b ++ f i) acc := by
  change (forIn (m := Id) [0:n] acc fun a s => pure (ForInStep.yield (s ++ f a))).run = _
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have h1 : ([:n] : Std.Legacy.Range).start = 0 := rfl
  have h2 : ([:n] : Std.Legacy.Range).size = n := by simp [Std.Legacy.Range.size]
  have h3 : ([:n] : Std.Legacy.Range).step = 1 := rfl
  rw [h1, h2, h3, ← List.range_eq_range']
  exact list_forIn_yield_append f (List.range n) acc

private theorem foldl_append_16_spec (f : ℕ → ByteArray) (hf : ∀ i, (f i).size = 16) :
    ∀ (l : List ℕ) (acc : ByteArray),
      (l.foldl (fun b i => b ++ f i) acc).size = acc.size + 16 * l.length ∧
      (∀ off < acc.size, LittleEndian.byteOrZero (l.foldl (fun b i => b ++ f i) acc) off =
        LittleEndian.byteOrZero acc off) ∧
      (∀ (idx : ℕ) (hi : idx < l.length) (off : ℕ), off < 16 →
        LittleEndian.byteOrZero (l.foldl (fun b i => b ++ f i) acc) (acc.size + 16 * idx + off) =
        LittleEndian.byteOrZero (f (l[idx]'hi)) off)
  | [], acc => by
    refine ⟨by simp, fun _ _ => rfl, fun _ hi => by cases hi⟩
  | a :: tl, acc => by
    simp only [List.foldl_cons, List.length_cons]
    have ih := foldl_append_16_spec f hf tl (acc ++ f a)
    have hsz1 : (acc ++ f a).size = acc.size + 16 := by rw [ByteArray.size_append, hf a]
    refine ⟨by rw [ih.1, hsz1]; omega, fun off hoff => ?_, fun idx hi off hoff => ?_⟩
    · rw [ih.2.1 off (by omega), byteOrZero_append_left hoff]
    · cases idx with
      | zero =>
        simp only [Nat.mul_zero, Nat.add_zero, List.getElem_cons_zero]
        rw [ih.2.1 (acc.size + off) (by omega), byteOrZero_append_right (by omega)]
        simp
      | succ k =>
        simp only [List.getElem_cons_succ]
        have heq : acc.size + 16 * (k + 1) + off = (acc ++ f a).size + 16 * k + off := by
          rw [hsz1]; omega
        rw [heq]
        exact ih.2.2 k (Nat.lt_of_succ_lt_succ hi) off hoff

private theorem byteOrZero_push_lt {a : ByteArray} {b : UInt8} {i : ℕ} (hi : i < a.size) :
    LittleEndian.byteOrZero (a.push b) i = LittleEndian.byteOrZero a i := by
  unfold LittleEndian.byteOrZero
  have h1 : i < (a.push b).size := by rw [ByteArray.size_push]; omega
  simp only [h1, hi, ↓reduceDIte]
  change (a.data.push b)[i] = a.data[i]
  exact Array.getElem_push_lt hi

private theorem byteOrZero_push_eq (a : ByteArray) (b : UInt8) :
    LittleEndian.byteOrZero (a.push b) a.size = b := by
  unfold LittleEndian.byteOrZero
  have h1 : a.size < (a.push b).size := by rw [ByteArray.size_push]; omega
  simp only [h1, ↓reduceDIte]
  change (a.data.push b)[a.data.size] = b
  exact Array.getElem_push_eq

private theorem u64_getLsbD_eq_testBit (x : UInt64) (i : ℕ) :
    x.toBitVec.getLsbD i = x.toNat.testBit i := by
  change x.toBitVec.getLsbD i = x.toBitVec.toNat.testBit i
  rw [BitVec.testBit_toNat]

private theorem u64_byte_mask_getLsbD (w : UInt64) (s i : ℕ) (hs : s < 64) (hi : i < 64) :
    (((w >>> s.toUInt64 &&& 0xFF).toUInt8.toUInt64 <<< s.toUInt64).toBitVec).getLsbD i =
      (decide (s ≤ i ∧ i < s + 8) && w.toBitVec.getLsbD i) := by
  rw [u64_getLsbD_eq_testBit _ i, u64_getLsbD_eq_testBit w i]
  have hsToNat : s.toUInt64.toNat % 64 = s := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : s < 2 ^ 64), Nat.mod_eq_of_lt hs]
  have h255 : (0xFF : UInt64).toNat = 2 ^ 8 - 1 := by decide
  rw [UInt64.toNat_shiftLeft, hsToNat, UInt8.toNat_toUInt64, UInt64.toNat_toUInt8,
      UInt64.toNat_and, UInt64.toNat_shiftRight, hsToNat, h255,
      Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod, Nat.testBit_mod_two_pow,
      decide_eq_true hi, Bool.true_and, Nat.testBit_shiftLeft,
      Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases hge : s ≤ i
  · by_cases hlt : i - s < 8
    · have hlt' : i < s + 8 := by omega
      have hsub : s + (i - s) = i := by omega
      simp [hge, hlt, hlt', hsub]
    · have hlt' : ¬ i < s + 8 := by omega
      simp [hge, hlt, hlt']
  · simp [hge]

private theorem u64_byte_reassemble (w : UInt64) :
    (w &&& 0xFF).toUInt8.toUInt64 |||
    ((w >>> 8) &&& 0xFF).toUInt8.toUInt64 <<< 8 |||
    ((w >>> 16) &&& 0xFF).toUInt8.toUInt64 <<< 16 |||
    ((w >>> 24) &&& 0xFF).toUInt8.toUInt64 <<< 24 |||
    ((w >>> 32) &&& 0xFF).toUInt8.toUInt64 <<< 32 |||
    ((w >>> 40) &&& 0xFF).toUInt8.toUInt64 <<< 40 |||
    ((w >>> 48) &&& 0xFF).toUInt8.toUInt64 <<< 48 |||
    ((w >>> 56) &&& 0xFF).toUInt8.toUInt64 <<< 56 = w := by
  have h0 : (w &&& 0xFF).toUInt8.toUInt64 =
      ((w >>> (0 : ℕ).toUInt64 &&& 0xFF).toUInt8.toUInt64 <<< (0 : ℕ).toUInt64) := by
    apply UInt64.eq_of_toBitVec_eq; ext i hi
    simp
  rw [h0]
  apply UInt64.eq_of_toBitVec_eq
  ext i hi
  have hi64 : i < 64 := hi
  rw [← BitVec.getLsbD_eq_getElem, ← BitVec.getLsbD_eq_getElem]
  simp only [UInt64.toBitVec_or, BitVec.getLsbD_or,
    show (8 : UInt64) = (8 : ℕ).toUInt64 from rfl,
    show (16 : UInt64) = (16 : ℕ).toUInt64 from rfl,
    show (24 : UInt64) = (24 : ℕ).toUInt64 from rfl,
    show (32 : UInt64) = (32 : ℕ).toUInt64 from rfl,
    show (40 : UInt64) = (40 : ℕ).toUInt64 from rfl,
    show (48 : UInt64) = (48 : ℕ).toUInt64 from rfl,
    show (56 : UInt64) = (56 : ℕ).toUInt64 from rfl,
    u64_byte_mask_getLsbD w 0 i (by decide) hi64,
    u64_byte_mask_getLsbD w 8 i (by decide) hi64,
    u64_byte_mask_getLsbD w 16 i (by decide) hi64,
    u64_byte_mask_getLsbD w 24 i (by decide) hi64,
    u64_byte_mask_getLsbD w 32 i (by decide) hi64,
    u64_byte_mask_getLsbD w 40 i (by decide) hi64,
    u64_byte_mask_getLsbD w 48 i (by decide) hi64,
    u64_byte_mask_getLsbD w 56 i (by decide) hi64]
  have hsplit : (0 ≤ i ∧ i < 8) ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨ (24 ≤ i ∧ i < 32) ∨
      (32 ≤ i ∧ i < 40) ∨ (40 ≤ i ∧ i < 48) ∨ (48 ≤ i ∧ i < 56) ∨ (56 ≤ i ∧ i < 64) := by omega
  rcases hsplit with h | h | h | h | h | h | h | h
  · simp [h, show ¬(8 ≤ i ∧ i < 16) by omega, show ¬(16 ≤ i ∧ i < 24) by omega,
      show ¬(24 ≤ i ∧ i < 32) by omega, show ¬(32 ≤ i ∧ i < 40) by omega,
      show ¬(40 ≤ i ∧ i < 48) by omega, show ¬(48 ≤ i ∧ i < 56) by omega, show ¬(56 ≤ i ∧ i < 64) by omega]
  · simp [h, show ¬(16 ≤ i ∧ i < 24) by omega,
      show ¬(24 ≤ i ∧ i < 32) by omega, show ¬(32 ≤ i ∧ i < 40) by omega,
      show ¬(40 ≤ i ∧ i < 48) by omega, show ¬(48 ≤ i ∧ i < 56) by omega, show ¬(56 ≤ i ∧ i < 64) by omega]
  · simp [show ¬(8 ≤ i ∧ i < 16) by omega, h,
      show ¬(24 ≤ i ∧ i < 32) by omega, show ¬(32 ≤ i ∧ i < 40) by omega,
      show ¬(40 ≤ i ∧ i < 48) by omega, show ¬(48 ≤ i ∧ i < 56) by omega, show ¬(56 ≤ i ∧ i < 64) by omega]
  · simp [show ¬(8 ≤ i ∧ i < 16) by omega,
      show ¬(16 ≤ i ∧ i < 24) by omega, h, show ¬(32 ≤ i ∧ i < 40) by omega,
      show ¬(40 ≤ i ∧ i < 48) by omega, show ¬(48 ≤ i ∧ i < 56) by omega, show ¬(56 ≤ i ∧ i < 64) by omega]
  · simp [show ¬(8 ≤ i ∧ i < 16) by omega,
      show ¬(16 ≤ i ∧ i < 24) by omega, show ¬(24 ≤ i ∧ i < 32) by omega, h,
      show ¬(40 ≤ i ∧ i < 48) by omega, show ¬(48 ≤ i ∧ i < 56) by omega, show ¬(56 ≤ i ∧ i < 64) by omega]
  · simp [show ¬(8 ≤ i ∧ i < 16) by omega,
      show ¬(16 ≤ i ∧ i < 24) by omega, show ¬(24 ≤ i ∧ i < 32) by omega,
      show ¬(32 ≤ i ∧ i < 40) by omega, h, show ¬(48 ≤ i ∧ i < 56) by omega, show ¬(56 ≤ i ∧ i < 64) by omega]
  · simp [show ¬(8 ≤ i ∧ i < 16) by omega,
      show ¬(16 ≤ i ∧ i < 24) by omega, show ¬(24 ≤ i ∧ i < 32) by omega,
      show ¬(32 ≤ i ∧ i < 40) by omega, show ¬(40 ≤ i ∧ i < 48) by omega, h, show ¬(56 ≤ i ∧ i < 64) by omega]
  · simp [show ¬(8 ≤ i ∧ i < 16) by omega,
      show ¬(16 ≤ i ∧ i < 24) by omega, show ¬(24 ≤ i ∧ i < 32) by omega,
      show ¬(32 ≤ i ∧ i < 40) by omega, show ¬(40 ≤ i ∧ i < 48) by omega,
      show ¬(48 ≤ i ∧ i < 56) by omega, h]

private theorem pushU64LE_size (bs : ByteArray) (w : UInt64) :
    (pushU64LE bs w).size = bs.size + 8 := by
  unfold pushU64LE
  simp only [ByteArray.size_push]

private theorem pushU16LE_size (bs : ByteArray) (v : ℕ) :
    (pushU16LE bs v).size = bs.size + 2 := by
  unfold pushU16LE
  simp only [ByteArray.size_push]

private theorem byteOrZero_pushU64LE_lt {bs : ByteArray} {w : UInt64} {i : ℕ} (hi : i < bs.size) :
    LittleEndian.byteOrZero (pushU64LE bs w) i = LittleEndian.byteOrZero bs i := by
  unfold pushU64LE
  rw [byteOrZero_push_lt (by simp only [ByteArray.size_push]; omega),
      byteOrZero_push_lt (by simp only [ByteArray.size_push]; omega),
      byteOrZero_push_lt (by simp only [ByteArray.size_push]; omega),
      byteOrZero_push_lt (by simp only [ByteArray.size_push]; omega),
      byteOrZero_push_lt (by simp only [ByteArray.size_push]; omega),
      byteOrZero_push_lt (by simp only [ByteArray.size_push]; omega),
      byteOrZero_push_lt (by simp only [ByteArray.size_push]; omega),
      byteOrZero_push_lt hi]

private theorem word64_pushU64LE_at_end (bs : ByteArray) (w : UInt64) :
    LittleEndian.word64 (pushU64LE bs w) bs.size = w := by
  have hb0 : LittleEndian.byteOrZero (pushU64LE bs w) bs.size = (w &&& 0xFF).toUInt8 := by
    unfold pushU64LE
    rw [byteOrZero_push_lt (by simp only [ByteArray.size_push]; omega),
        byteOrZero_push_lt (by simp only [ByteArray.size_push]; omega),
        byteOrZero_push_lt (by simp only [ByteArray.size_push]; omega),
        byteOrZero_push_lt (by simp only [ByteArray.size_push]; omega),
        byteOrZero_push_lt (by simp only [ByteArray.size_push]; omega),
        byteOrZero_push_lt (by simp only [ByteArray.size_push]; omega),
        byteOrZero_push_lt (by simp only [ByteArray.size_push]; omega),
        byteOrZero_push_eq]
  have hb1 : LittleEndian.byteOrZero (pushU64LE bs w) (bs.size + 1) = ((w >>> 8) &&& 0xFF).toUInt8 := by
    unfold pushU64LE
    rw [byteOrZero_push_lt (by simp only [ByteArray.size_push]; omega),
        byteOrZero_push_lt (by simp only [ByteArray.size_push]; omega),
        byteOrZero_push_lt (by simp only [ByteArray.size_push]; omega),
        byteOrZero_push_lt (by simp only [ByteArray.size_push]; omega),
        byteOrZero_push_lt (by simp only [ByteArray.size_push]; omega),
        byteOrZero_push_lt (by simp only [ByteArray.size_push]; omega)]
    rw [show bs.size + 1 = (bs.push (w &&& 0xFF).toUInt8).size by rw [ByteArray.size_push], byteOrZero_push_eq]
  have hb2 : LittleEndian.byteOrZero (pushU64LE bs w) (bs.size + 2) = ((w >>> 16) &&& 0xFF).toUInt8 := by
    unfold pushU64LE
    rw [byteOrZero_push_lt (by simp only [ByteArray.size_push]; omega),
        byteOrZero_push_lt (by simp only [ByteArray.size_push]; omega),
        byteOrZero_push_lt (by simp only [ByteArray.size_push]; omega),
        byteOrZero_push_lt (by simp only [ByteArray.size_push]; omega),
        byteOrZero_push_lt (by simp only [ByteArray.size_push]; omega)]
    rw [show bs.size + 2 = ((bs.push _).push _).size by simp only [ByteArray.size_push], byteOrZero_push_eq]
  have hb3 : LittleEndian.byteOrZero (pushU64LE bs w) (bs.size + 3) = ((w >>> 24) &&& 0xFF).toUInt8 := by
    unfold pushU64LE
    rw [byteOrZero_push_lt (by simp only [ByteArray.size_push]; omega),
        byteOrZero_push_lt (by simp only [ByteArray.size_push]; omega),
        byteOrZero_push_lt (by simp only [ByteArray.size_push]; omega),
        byteOrZero_push_lt (by simp only [ByteArray.size_push]; omega)]
    rw [show bs.size + 3 = (((bs.push _).push _).push _).size by simp only [ByteArray.size_push], byteOrZero_push_eq]
  have hb4 : LittleEndian.byteOrZero (pushU64LE bs w) (bs.size + 4) = ((w >>> 32) &&& 0xFF).toUInt8 := by
    unfold pushU64LE
    rw [byteOrZero_push_lt (by simp only [ByteArray.size_push]; omega),
        byteOrZero_push_lt (by simp only [ByteArray.size_push]; omega),
        byteOrZero_push_lt (by simp only [ByteArray.size_push]; omega)]
    rw [show bs.size + 4 = ((((bs.push _).push _).push _).push _).size by simp only [ByteArray.size_push], byteOrZero_push_eq]
  have hb5 : LittleEndian.byteOrZero (pushU64LE bs w) (bs.size + 5) = ((w >>> 40) &&& 0xFF).toUInt8 := by
    unfold pushU64LE
    rw [byteOrZero_push_lt (by simp only [ByteArray.size_push]; omega),
        byteOrZero_push_lt (by simp only [ByteArray.size_push]; omega)]
    rw [show bs.size + 5 = (((((bs.push _).push _).push _).push _).push _).size by simp only [ByteArray.size_push], byteOrZero_push_eq]
  have hb6 : LittleEndian.byteOrZero (pushU64LE bs w) (bs.size + 6) = ((w >>> 48) &&& 0xFF).toUInt8 := by
    unfold pushU64LE
    rw [byteOrZero_push_lt (by simp only [ByteArray.size_push]; omega)]
    rw [show bs.size + 6 = ((((((bs.push _).push _).push _).push _).push _).push _).size by simp only [ByteArray.size_push], byteOrZero_push_eq]
  have hb7 : LittleEndian.byteOrZero (pushU64LE bs w) (bs.size + 7) = ((w >>> 56) &&& 0xFF).toUInt8 := by
    unfold pushU64LE
    rw [show bs.size + 7 = (((((((bs.push _).push _).push _).push _).push _).push _).push _).size by simp only [ByteArray.size_push], byteOrZero_push_eq]
  unfold LittleEndian.word64
  rw [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7]
  exact u64_byte_reassemble w

theorem encodeRomEntry16B_size (pc : ℕ) (ins : VmInstr) :
    (encodeRomEntry16B pc ins).size = 16 := by
  unfold encodeRomEntry16B
  simp only [pushU64LE_size]
  rfl

theorem encodeDagEntry16B_size (e : DagEntry) :
    (encodeDagEntry16B e).size = 16 := by
  cases e with
  | ops g0 g1 =>
    unfold encodeDagEntry16B
    simp only [pushU16LE_size]
    rfl
  | const reg val =>
    unfold encodeDagEntry16B
    simp only [ByteArray.size_push, pushU16LE_size, pushU64LE_size]
    rfl

theorem encodeRomBytes_size (prog : Array VmInstr) :
    (encodeRomBytes prog).size = 16 * prog.size := by
  unfold encodeRomBytes
  rw [byteArray_loop_forIn_eq]
  have h := (foldl_append_16_spec (fun i => encodeRomEntry16B i prog[i]!)
    (fun i => encodeRomEntry16B_size i _) (List.range prog.size) ByteArray.empty).1
  rw [List.length_range, show ByteArray.empty.size = 0 from rfl, Nat.zero_add] at h
  exact h

theorem encodeDagBytes_size (dag : Array DagEntry) :
    (encodeDagBytes dag).size = 16 * dag.size := by
  unfold encodeDagBytes
  rw [byteArray_loop_forIn_eq]
  have h := (foldl_append_16_spec (fun i => encodeDagEntry16B dag[i]!)
    (fun i => encodeDagEntry16B_size _) (List.range dag.size) ByteArray.empty).1
  rw [List.length_range, show ByteArray.empty.size = 0 from rfl, Nat.zero_add] at h
  exact h

namespace BusAuthDagInternal

/-- Extract the two 64-bit words `(w0, w1)` of entry `8 * j + s` from `Blake2b.bytesBlock`! -/
theorem bytesBlock_slot_words {bs : ByteArray} {j : ℕ} {s : Fin 8}
    {packTable : ℕ → UInt64 × UInt64} {h : ℕ}
    (heq : packTableBlock packTable h = Blake2b.bytesBlock bs (128 * j)) :
    packTable (8 * h + s.val) =
      (LittleEndian.word64 bs (128 * j + 16 * s.val),
       LittleEndian.word64 bs (128 * j + 16 * s.val + 8)) := by
  unfold packTableBlock Blake2b.bytesBlock at heq
  rcases s with ⟨sv, hsv⟩
  match sv with
  | 0 =>
    have h0 := congrArg Blake2b.Block.m0 heq
    have h1 := congrArg Blake2b.Block.m1 heq
    exact Prod.ext (by simpa using h0) (by simpa using h1)
  | 1 =>
    have h0 := congrArg Blake2b.Block.m2 heq
    have h1 := congrArg Blake2b.Block.m3 heq
    exact Prod.ext (by simpa using h0) (by simpa using h1)
  | 2 =>
    have h0 := congrArg Blake2b.Block.m4 heq
    have h1 := congrArg Blake2b.Block.m5 heq
    exact Prod.ext (by simpa using h0) (by simpa using h1)
  | 3 =>
    have h0 := congrArg Blake2b.Block.m6 heq
    have h1 := congrArg Blake2b.Block.m7 heq
    exact Prod.ext (by simpa using h0) (by simpa using h1)
  | 4 =>
    have h0 := congrArg Blake2b.Block.m8 heq
    have h1 := congrArg Blake2b.Block.m9 heq
    exact Prod.ext (by simpa using h0) (by simpa using h1)
  | 5 =>
    have h0 := congrArg Blake2b.Block.m10 heq
    have h1 := congrArg Blake2b.Block.m11 heq
    exact Prod.ext (by simpa using h0) (by simpa using h1)
  | 6 =>
    have h0 := congrArg Blake2b.Block.m12 heq
    have h1 := congrArg Blake2b.Block.m13 heq
    exact Prod.ext (by simpa using h0) (by simpa using h1)
  | 7 =>
    have h0 := congrArg Blake2b.Block.m14 heq
    have h1 := congrArg Blake2b.Block.m15 heq
    exact Prod.ext (by simpa using h0) (by simpa using h1)
  | _ + 8 => omega

end BusAuthDagInternal

theorem encodeRomBytes_word64 (prog : Array VmInstr) {idx : ℕ} (hidx : idx < prog.size) :
    let ins := prog[idx]'hidx
    let w0Lo : UInt64 :=
      (ins.op % 256).toUInt64 ||| ((ins.a0 % 256).toUInt64 <<< 8) |||
      ((ins.a1 % 256).toUInt64 <<< 16) ||| ((ins.a2 % 256).toUInt64 <<< 24)
    LittleEndian.word64 (encodeRomBytes prog) (16 * idx) =
      (w0Lo ||| (((idx % 2 ^ 32).toUInt64) <<< (32 : UInt64))) ∧
    LittleEndian.word64 (encodeRomBytes prog) (16 * idx + 8) = ins.imm.toNat.toUInt64 := by
  have hbyte : ∀ off < 16,
      LittleEndian.byteOrZero (encodeRomBytes prog) (16 * idx + off) =
      LittleEndian.byteOrZero (encodeRomEntry16B idx (prog[idx]'hidx)) off := fun off hoff => by
    unfold encodeRomBytes
    rw [byteArray_loop_forIn_eq]
    have h := (foldl_append_16_spec (fun i => encodeRomEntry16B i prog[i]!)
      (fun i => encodeRomEntry16B_size i _) (List.range prog.size) ByteArray.empty).2.2
      idx (by simp [hidx]) off hoff
    have hsz0 : ByteArray.empty.size = 0 := rfl
    have hget : prog[idx]! = prog[idx]'hidx := getElem!_pos prog idx hidx
    rw [hsz0, Nat.zero_add, List.getElem_range, hget] at h
    exact h
  have hw0 : LittleEndian.word64 (encodeRomBytes prog) (16 * idx) =
      LittleEndian.word64 (encodeRomEntry16B idx (prog[idx]'hidx)) 0 := by
    unfold LittleEndian.word64
    rw [show 16 * idx = 16 * idx + 0 from rfl,
        hbyte 0 (by decide), hbyte 1 (by decide), hbyte 2 (by decide), hbyte 3 (by decide),
        hbyte 4 (by decide), hbyte 5 (by decide), hbyte 6 (by decide), hbyte 7 (by decide)]
  have hw1 : LittleEndian.word64 (encodeRomBytes prog) (16 * idx + 8) =
      LittleEndian.word64 (encodeRomEntry16B idx (prog[idx]'hidx)) 8 := by
    unfold LittleEndian.word64
    simp only [Nat.add_assoc]
    rw [hbyte 8 (by decide), hbyte 9 (by decide), hbyte 10 (by decide), hbyte 11 (by decide),
        hbyte 12 (by decide), hbyte 13 (by decide), hbyte 14 (by decide), hbyte 15 (by decide)]
  rw [hw0, hw1]
  unfold encodeRomEntry16B
  dsimp only
  have hpair : ∀ (v0 v1 : UInt64),
      LittleEndian.word64 (pushU64LE (pushU64LE ByteArray.empty v0) v1) 0 = v0 ∧
      LittleEndian.word64 (pushU64LE (pushU64LE ByteArray.empty v0) v1) 8 = v1 := fun v0 v1 => by
    have hsz0 : (pushU64LE ByteArray.empty v0).size = 8 := by rw [pushU64LE_size]; rfl
    constructor
    · have hlt8 : ∀ k < 8,
          LittleEndian.byteOrZero (pushU64LE (pushU64LE ByteArray.empty v0) v1) k =
          LittleEndian.byteOrZero (pushU64LE ByteArray.empty v0) k :=
        fun k hk => byteOrZero_pushU64LE_lt (by rw [hsz0]; omega)
      have heq0 : LittleEndian.word64 (pushU64LE (pushU64LE ByteArray.empty v0) v1) 0 =
          LittleEndian.word64 (pushU64LE ByteArray.empty v0) 0 := by
        unfold LittleEndian.word64
        rw [hlt8 0 (by decide), hlt8 1 (by decide), hlt8 2 (by decide), hlt8 3 (by decide),
            hlt8 4 (by decide), hlt8 5 (by decide), hlt8 6 (by decide), hlt8 7 (by decide)]
      rw [heq0]
      exact word64_pushU64LE_at_end ByteArray.empty v0
    · rw [← hsz0]
      exact word64_pushU64LE_at_end (pushU64LE ByteArray.empty v0) v1
  exact hpair _ _

/-- Byte-level injectivity of `word64` / `u64OfBytes` on 8 bytes `< 256`. -/
private theorem u64OfBytes_byte_at {b : Fin 8 → ℕ} (hb : ∀ j, b j < 256) (k : Fin 8) :
    ((u64OfBytes b).toNat / 2 ^ (8 * k.val)) % 256 = b k := by
  have htoNat : (u64OfBytes b).toNat =
      b 0 + 2 ^ 8 * b 1 + 2 ^ 16 * b 2 + 2 ^ 24 * b 3 +
      2 ^ 32 * b 4 + 2 ^ 40 * b 5 + 2 ^ 48 * b 6 + 2 ^ 56 * b 7 := by
    rw [← u64OfHalves_eq_u64OfBytes hb]
    have hlo := lo32Nat_lt b hb
    have hhi := hi32Nat_lt b hb
    have hu := u64OfHalves_toNat (lo32Nat b) (hi32Nat b) hlo hhi
    change (u64OfHalves (lo32Nat b) (hi32Nat b)).toNat =
      (b 0 + 256 * b 1 + 65536 * b 2 + 16777216 * b 3) +
      2 ^ 32 * (b 4 + 256 * b 5 + 65536 * b 6 + 16777216 * b 7) at hu
    omega
  have h0 := hb 0; have h1 := hb 1; have h2 := hb 2; have h3 := hb 3
  have h4 := hb 4; have h5 := hb 5; have h6 := hb 6; have h7 := hb 7
  rw [htoNat]
  fin_cases k
  · change (_ / 2 ^ 0) % 256 = b 0; omega
  · change (_ / 2 ^ 8) % 256 = b 1; omega
  · change (_ / 2 ^ 16) % 256 = b 2; omega
  · change (_ / 2 ^ 24) % 256 = b 3; omega
  · change (_ / 2 ^ 32) % 256 = b 4; omega
  · change (_ / 2 ^ 40) % 256 = b 5; omega
  · change (_ / 2 ^ 48) % 256 = b 6; omega
  · change (_ / 2 ^ 56) % 256 = b 7; omega

namespace BusAuthDagInternal

theorem word64_eq_u64OfBytes (bs : ByteArray) (off : ℕ) :
    LittleEndian.word64 bs off =
      u64OfBytes (fun j : Fin 8 => (LittleEndian.byteOrZero bs (off + j.val)).toNat) := by
  have hblt : ∀ j : Fin 8, (LittleEndian.byteOrZero bs (off + j.val)).toNat < 256 := fun j =>
    (LittleEndian.byteOrZero bs (off + j.val)).toNat_lt
  have hbyte_w : ∀ k : Fin 8,
      ((LittleEndian.word64 bs off >>> (8 * k.val).toUInt64) &&& 0xFF).toUInt8 =
      LittleEndian.byteOrZero bs (off + k.val) := fun k => by
    unfold LittleEndian.word64
    apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    change (((LittleEndian.byteOrZero bs off).toUInt64 |||
        ((LittleEndian.byteOrZero bs (off + 1)).toUInt64 <<< 8) |||
        ((LittleEndian.byteOrZero bs (off + 2)).toUInt64 <<< 16) |||
        ((LittleEndian.byteOrZero bs (off + 3)).toUInt64 <<< 24) |||
        ((LittleEndian.byteOrZero bs (off + 4)).toUInt64 <<< 32) |||
        ((LittleEndian.byteOrZero bs (off + 5)).toUInt64 <<< 40) |||
        ((LittleEndian.byteOrZero bs (off + 6)).toUInt64 <<< 48) |||
        ((LittleEndian.byteOrZero bs (off + 7)).toUInt64 <<< 56)) >>>
        (8 * k.val).toUInt64 &&& 0xFF).toUInt8.toNat =
      (LittleEndian.byteOrZero bs (off + k.val)).toNat
    have hk8 : 8 * k.val < 64 := by omega
    have hskToNat : (8 * k.val).toUInt64.toNat % 64 = 8 * k.val := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : 8 * k.val < 2 ^ 64), Nat.mod_eq_of_lt hk8]
    have h255 : (0xFF : UInt64).toNat = 2 ^ 8 - 1 := by decide
    have hsh : ∀ (x : UInt8) (s : ℕ) (hs : s < 64) (m : ℕ), m < 64 →
        ((x.toUInt64 <<< s.toUInt64).toNat).testBit m =
          (decide (s ≤ m ∧ m < s + 8) && x.toNat.testBit (m - s)) := fun x s hs m hm => by
      have hsT : s.toUInt64.toNat % 64 = s := by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : s < 2 ^ 64), Nat.mod_eq_of_lt hs]
      rw [UInt64.toNat_shiftLeft, hsT, UInt8.toNat_toUInt64,
          Nat.testBit_mod_two_pow, decide_eq_true hm, Bool.true_and, Nat.testBit_shiftLeft]
      by_cases hge : s ≤ m
      · by_cases hlt : m - s < 8
        · simp [hge, show m < s + 8 by omega]
        · have hxF : x.toNat.testBit (m - s) = false :=
            Nat.testBit_lt_two_pow (lt_of_lt_of_le x.toNat_lt (Nat.pow_le_pow_right (by decide) (by omega)))
          simp [hge, show ¬ m < s + 8 by omega, hxF]
      · simp [hge]
    apply Nat.eq_of_testBit_eq; intro i
    rw [UInt64.toNat_toUInt8, UInt64.toNat_and, UInt64.toNat_shiftRight, hskToNat, h255,
        Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod, Nat.testBit_mod_two_pow]
    by_cases hi8 : i < 8
    · have hik : 8 * k.val + i < 64 := by omega
      simp only [hi8, decide_true, Bool.true_and, Nat.testBit_shiftRight, UInt64.toNat_or, Nat.testBit_or,
        show (8 : UInt64) = (8 : ℕ).toUInt64 from rfl,
        show (16 : UInt64) = (16 : ℕ).toUInt64 from rfl,
        show (24 : UInt64) = (24 : ℕ).toUInt64 from rfl,
        show (32 : UInt64) = (32 : ℕ).toUInt64 from rfl,
        show (40 : UInt64) = (40 : ℕ).toUInt64 from rfl,
        show (48 : UInt64) = (48 : ℕ).toUInt64 from rfl,
        show (56 : UInt64) = (56 : ℕ).toUInt64 from rfl,
        hsh _ 8 (by decide) _ hik, hsh _ 16 (by decide) _ hik, hsh _ 24 (by decide) _ hik,
        hsh _ 32 (by decide) _ hik, hsh _ 40 (by decide) _ hik, hsh _ 48 (by decide) _ hik,
        hsh _ 56 (by decide) _ hik, UInt8.toNat_toUInt64]
      have h0F : ∀ m, 8 ≤ m → (LittleEndian.byteOrZero bs off).toNat.testBit m = false := fun m hm =>
        Nat.testBit_lt_two_pow (lt_of_lt_of_le (LittleEndian.byteOrZero bs off).toNat_lt
          (Nat.pow_le_pow_right (by decide) hm))
      fin_cases k
      · simp [show ¬(8 ≤ i ∧ i < 16) by omega, show ¬(16 ≤ i ∧ i < 24) by omega,
          show ¬(24 ≤ i ∧ i < 32) by omega, show ¬(32 ≤ i ∧ i < 40) by omega,
          show ¬(40 ≤ i ∧ i < 48) by omega, show ¬(48 ≤ i ∧ i < 56) by omega, show ¬(56 ≤ i ∧ i < 64) by omega]
      · simp [h0F (8 + i) (by omega), show 8 ≤ 8 + i ∧ 8 + i < 16 by omega,
          show ¬(16 ≤ 8 + i ∧ 8 + i < 24) by omega, show ¬(24 ≤ 8 + i ∧ 8 + i < 32) by omega,
          show ¬(32 ≤ 8 + i ∧ 8 + i < 40) by omega, show ¬(40 ≤ 8 + i ∧ 8 + i < 48) by omega,
          show ¬(48 ≤ 8 + i ∧ 8 + i < 56) by omega, show ¬(56 ≤ 8 + i ∧ 8 + i < 64) by omega]
      · simp [h0F (16 + i) (by omega),
          show 16 ≤ 16 + i ∧ 16 + i < 24 by omega, show ¬(24 ≤ 16 + i ∧ 16 + i < 32) by omega,
          show ¬(32 ≤ 16 + i ∧ 16 + i < 40) by omega, show ¬(40 ≤ 16 + i ∧ 16 + i < 48) by omega,
          show ¬(48 ≤ 16 + i ∧ 16 + i < 56) by omega, show ¬(56 ≤ 16 + i ∧ 16 + i < 64) by omega]
      · simp [h0F (24 + i) (by omega), show ¬(8 ≤ 24 + i ∧ 24 + i < 16) by omega,
          show 24 ≤ 24 + i ∧ 24 + i < 32 by omega,
          show ¬(32 ≤ 24 + i ∧ 24 + i < 40) by omega, show ¬(40 ≤ 24 + i ∧ 24 + i < 48) by omega,
          show ¬(48 ≤ 24 + i ∧ 24 + i < 56) by omega, show ¬(56 ≤ 24 + i ∧ 24 + i < 64) by omega]
      · simp [h0F (32 + i) (by omega), show ¬(8 ≤ 32 + i ∧ 32 + i < 16) by omega,
          show ¬(16 ≤ 32 + i ∧ 32 + i < 24) by omega,
          show 32 ≤ 32 + i ∧ 32 + i < 40 by omega, show ¬(40 ≤ 32 + i ∧ 32 + i < 48) by omega,
          show ¬(48 ≤ 32 + i ∧ 32 + i < 56) by omega, show ¬(56 ≤ 32 + i ∧ 32 + i < 64) by omega]
      · simp [h0F (40 + i) (by omega), show ¬(8 ≤ 40 + i ∧ 40 + i < 16) by omega,
          show ¬(16 ≤ 40 + i ∧ 40 + i < 24) by omega, show ¬(24 ≤ 40 + i ∧ 40 + i < 32) by omega,
          show 40 ≤ 40 + i ∧ 40 + i < 48 by omega,
          show ¬(48 ≤ 40 + i ∧ 40 + i < 56) by omega, show ¬(56 ≤ 40 + i ∧ 40 + i < 64) by omega]
      · simp [h0F (48 + i) (by omega), show ¬(8 ≤ 48 + i ∧ 48 + i < 16) by omega,
          show ¬(16 ≤ 48 + i ∧ 48 + i < 24) by omega, show ¬(24 ≤ 48 + i ∧ 48 + i < 32) by omega,
          show ¬(32 ≤ 48 + i ∧ 48 + i < 40) by omega,
          show 48 ≤ 48 + i ∧ 48 + i < 56 by omega, show ¬(56 ≤ 48 + i ∧ 48 + i < 64) by omega]
      · simp [h0F (56 + i) (by omega), show ¬(8 ≤ 56 + i ∧ 56 + i < 16) by omega,
          show ¬(16 ≤ 56 + i ∧ 56 + i < 24) by omega, show ¬(24 ≤ 56 + i ∧ 56 + i < 32) by omega,
          show ¬(32 ≤ 56 + i ∧ 56 + i < 40) by omega, show ¬(40 ≤ 56 + i ∧ 56 + i < 48) by omega,
          show 56 ≤ 56 + i ∧ 56 + i < 64 by omega]
    · have hxF : (LittleEndian.byteOrZero bs (off + k.val)).toNat.testBit i = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le (LittleEndian.byteOrZero bs (off + k.val)).toNat_lt
          (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [hi8, hxF]
  have hbyte_u : ∀ k : Fin 8,
      ((u64OfBytes (fun j : Fin 8 => (LittleEndian.byteOrZero bs (off + j.val)).toNat) >>>
        (8 * k.val).toUInt64) &&& 0xFF).toUInt8 =
      LittleEndian.byteOrZero bs (off + k.val) := fun k => by
    apply u8_eq_of_toNat
    have hdiv := u64OfBytes_byte_at hblt k
    rw [UInt64.toNat_toUInt8, UInt64.toNat_and, UInt64.toNat_shiftRight,
      show (0xFF : UInt64).toNat = 255 from rfl,
      show ((8 * k.val).toUInt64.toNat % 64) = 8 * k.val by fin_cases k <;> decide,
      Nat.shiftRight_eq_div_pow, Nat.and_two_pow_sub_one_eq_mod _ 8,
      show 2 ^ 8 = 256 from rfl, Nat.mod_mod, hdiv]
  let u := u64OfBytes (fun j : Fin 8 => (LittleEndian.byteOrZero bs (off + j.val)).toNat)
  let w := LittleEndian.word64 bs off
  change w = u
  rw [← u64_byte_reassemble w, ← u64_byte_reassemble u]
  have hu : ∀ (k : Fin 8) (s : UInt64), s = (8 * k.val).toUInt64 →
      ((u >>> s) &&& 0xFF).toUInt8 = ((w >>> s) &&& 0xFF).toUInt8 := fun k s hs => by
    rw [hs, hbyte_u k, hbyte_w k]
  have hu0 : (u &&& 0xFF).toUInt8 = (w &&& 0xFF).toUInt8 := by
    have h := hu ⟨0, by decide⟩ 0 rfl; simpa using h
  rw [hu0, hu ⟨1, by decide⟩ 8 rfl, hu ⟨2, by decide⟩ 16 rfl, hu ⟨3, by decide⟩ 24 rfl,
      hu ⟨4, by decide⟩ 32 rfl, hu ⟨5, by decide⟩ 40 rfl, hu ⟨6, by decide⟩ 48 rfl,
      hu ⟨7, by decide⟩ 56 rfl]

end BusAuthDagInternal

private theorem bytes_eq_of_u64OfBytes_eq_word64 {b : Fin 8 → ℕ} (hb : ∀ j, b j < 256)
    {bs : ByteArray} {off : ℕ}
    (heq : u64OfBytes b = LittleEndian.word64 bs off) :
    ∀ k : Fin 8, b k = (LittleEndian.byteOrZero bs (off + k.val)).toNat := fun k => by
  rw [BusAuthDagInternal.word64_eq_u64OfBytes] at heq
  have h1 := u64OfBytes_byte_at hb k
  have h2 := u64OfBytes_byte_at (fun j : Fin 8 => (LittleEndian.byteOrZero bs (off + j.val)).toNat_lt) k
  rw [← h1, heq, h2]

theorem encodeDagBytes_bytes_of_words (dag : Array DagEntry) {idx : ℕ} (hidx : idx < dag.size)
    {b : Fin 16 → ℕ} (hb : ∀ k, b k < 256)
    (hw0 : u64OfBytes (fun j : Fin 8 => b ⟨j.val, by omega⟩) = LittleEndian.word64 (encodeDagBytes dag) (16 * idx))
    (hw1 : u64OfBytes (fun j : Fin 8 => b ⟨8 + j.val, by omega⟩) = LittleEndian.word64 (encodeDagBytes dag) (16 * idx + 8)) :
    ∀ k : Fin 16, b k = (LittleEndian.byteOrZero (encodeDagEntry16B (dag[idx]'hidx)) k.val).toNat := by
  have hbyte : ∀ off < 16,
      LittleEndian.byteOrZero (encodeDagBytes dag) (16 * idx + off) =
      LittleEndian.byteOrZero (encodeDagEntry16B (dag[idx]'hidx)) off := fun off hoff => by
    unfold encodeDagBytes
    rw [byteArray_loop_forIn_eq]
    have h := (foldl_append_16_spec (fun i => encodeDagEntry16B dag[i]!)
      (fun i => encodeDagEntry16B_size _) (List.range dag.size) ByteArray.empty).2.2
      idx (by simp [hidx]) off hoff
    have hsz0 : ByteArray.empty.size = 0 := rfl
    have hget : dag[idx]! = dag[idx]'hidx := getElem!_pos dag idx hidx
    rw [hsz0, Nat.zero_add, List.getElem_range, hget] at h
    exact h
  have hlo := bytes_eq_of_u64OfBytes_eq_word64 (fun j => hb ⟨j.val, by omega⟩) hw0
  have hhi := bytes_eq_of_u64OfBytes_eq_word64 (fun j => hb ⟨8 + j.val, by omega⟩) hw1
  intro k
  by_cases h8 : k.val < 8
  · have := hlo ⟨k.val, h8⟩
    dsimp only at this
    rw [hbyte k.val (by omega)] at this
    exact this
  · have := hhi ⟨k.val - 8, by omega⟩
    dsimp only at this
    have hk1 : (⟨8 + (k.val - 8), by omega⟩ : Fin 16) = k := Fin.ext (by dsimp only; omega)
    have hk2 : 16 * idx + 8 + (k.val - 8) = 16 * idx + k.val := by omega
    rw [hk1, hk2, hbyte k.val k.isLt] at this
    exact this

namespace BusAuthDagInternal

theorem encodeDagEntry16B_ops_bytes (g0 g1 : DagGate) :
    let e := encodeDagEntry16B (.ops g0 g1)
    (LittleEndian.byteOrZero e 0).toNat = g0.ta % 256 ∧
    (LittleEndian.byteOrZero e 1).toNat = (g0.ta / 256) % 256 ∧
    (LittleEndian.byteOrZero e 2).toNat = g0.tb % 256 ∧
    (LittleEndian.byteOrZero e 3).toNat = (g0.tb / 256) % 256 ∧
    (LittleEndian.byteOrZero e 4).toNat = g0.td % 256 ∧
    (LittleEndian.byteOrZero e 5).toNat = (g0.td / 256) % 256 ∧
    (LittleEndian.byteOrZero e 6).toNat = g0.to_ % 256 ∧
    (LittleEndian.byteOrZero e 7).toNat = (g0.to_ / 256) % 256 ∧
    (LittleEndian.byteOrZero e 8).toNat = g1.ta % 256 ∧
    (LittleEndian.byteOrZero e 9).toNat = (g1.ta / 256) % 256 ∧
    (LittleEndian.byteOrZero e 10).toNat = g1.tb % 256 ∧
    (LittleEndian.byteOrZero e 11).toNat = (g1.tb / 256) % 256 ∧
    (LittleEndian.byteOrZero e 12).toNat = g1.td % 256 ∧
    (LittleEndian.byteOrZero e 13).toNat = (g1.td / 256) % 256 ∧
    (LittleEndian.byteOrZero e 14).toNat = g1.to_ % 256 ∧
    (LittleEndian.byteOrZero e 15).toNat = (g1.to_ / 256) % 256 := by
  have h1 : ∀ (bs : ByteArray) (v : ℕ),
      (LittleEndian.byteOrZero (pushU16LE bs v) bs.size).toNat = v % 256 := fun bs v => by
    unfold pushU16LE
    rw [byteOrZero_push_lt (by rw [ByteArray.size_push]; omega), byteOrZero_push_eq, UInt8.toNat_ofNat', Nat.mod_mod]
  have h2 : ∀ (bs : ByteArray) (v : ℕ),
      (LittleEndian.byteOrZero (pushU16LE bs v) (bs.size + 1)).toNat = (v / 256) % 256 := fun bs v => by
    unfold pushU16LE
    rw [show bs.size + 1 = (bs.push (v % 256).toUInt8).size by rw [ByteArray.size_push],
        byteOrZero_push_eq, UInt8.toNat_ofNat', Nat.mod_mod]
  have hlt : ∀ (bs : ByteArray) (v i : ℕ), i < bs.size →
      LittleEndian.byteOrZero (pushU16LE bs v) i = LittleEndian.byteOrZero bs i := fun bs v i hi => by
    unfold pushU16LE
    rw [byteOrZero_push_lt (by rw [ByteArray.size_push]; omega), byteOrZero_push_lt hi]
  let b1 := pushU16LE ByteArray.empty g0.ta
  let b2 := pushU16LE b1 g0.tb
  let b3 := pushU16LE b2 g0.td
  let b4 := pushU16LE b3 g0.to_
  let b5 := pushU16LE b4 g1.ta
  let b6 := pushU16LE b5 g1.tb
  let b7 := pushU16LE b6 g1.td
  let b8 := pushU16LE b7 g1.to_
  have s0 : ByteArray.empty.size = 0 := rfl
  have s1 : b1.size = 2 := by rw [pushU16LE_size, s0]
  have s2 : b2.size = 4 := by rw [pushU16LE_size, s1]
  have s3 : b3.size = 6 := by rw [pushU16LE_size, s2]
  have s4 : b4.size = 8 := by rw [pushU16LE_size, s3]
  have s5 : b5.size = 10 := by rw [pushU16LE_size, s4]
  have s6 : b6.size = 12 := by rw [pushU16LE_size, s5]
  have s7 : b7.size = 14 := by rw [pushU16LE_size, s6]
  change (LittleEndian.byteOrZero b8 0).toNat = _ ∧ (LittleEndian.byteOrZero b8 1).toNat = _ ∧
    (LittleEndian.byteOrZero b8 2).toNat = _ ∧ (LittleEndian.byteOrZero b8 3).toNat = _ ∧
    (LittleEndian.byteOrZero b8 4).toNat = _ ∧ (LittleEndian.byteOrZero b8 5).toNat = _ ∧
    (LittleEndian.byteOrZero b8 6).toNat = _ ∧ (LittleEndian.byteOrZero b8 7).toNat = _ ∧
    (LittleEndian.byteOrZero b8 8).toNat = _ ∧ (LittleEndian.byteOrZero b8 9).toNat = _ ∧
    (LittleEndian.byteOrZero b8 10).toNat = _ ∧ (LittleEndian.byteOrZero b8 11).toNat = _ ∧
    (LittleEndian.byteOrZero b8 12).toNat = _ ∧ (LittleEndian.byteOrZero b8 13).toNat = _ ∧
    (LittleEndian.byteOrZero b8 14).toNat = _ ∧ (LittleEndian.byteOrZero b8 15).toNat = _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hlt b7 _ _ (by omega), hlt b6 _ _ (by omega), hlt b5 _ _ (by omega), hlt b4 _ _ (by omega), hlt b3 _ _ (by omega), hlt b2 _ _ (by omega), hlt b1 _ _ (by omega)]; exact h1 ByteArray.empty g0.ta
  · rw [hlt b7 _ _ (by omega), hlt b6 _ _ (by omega), hlt b5 _ _ (by omega), hlt b4 _ _ (by omega), hlt b3 _ _ (by omega), hlt b2 _ _ (by omega), hlt b1 _ _ (by omega)]; exact h2 ByteArray.empty g0.ta
  · rw [hlt b7 _ _ (by omega), hlt b6 _ _ (by omega), hlt b5 _ _ (by omega), hlt b4 _ _ (by omega), hlt b3 _ _ (by omega), hlt b2 _ _ (by omega), ← s1]; exact h1 b1 g0.tb
  · rw [hlt b7 _ _ (by omega), hlt b6 _ _ (by omega), hlt b5 _ _ (by omega), hlt b4 _ _ (by omega), hlt b3 _ _ (by omega), hlt b2 _ _ (by omega), show (3 : ℕ) = b1.size + 1 by omega]; exact h2 b1 g0.tb
  · rw [hlt b7 _ _ (by omega), hlt b6 _ _ (by omega), hlt b5 _ _ (by omega), hlt b4 _ _ (by omega), hlt b3 _ _ (by omega), ← s2]; exact h1 b2 g0.td
  · rw [hlt b7 _ _ (by omega), hlt b6 _ _ (by omega), hlt b5 _ _ (by omega), hlt b4 _ _ (by omega), hlt b3 _ _ (by omega), show (5 : ℕ) = b2.size + 1 by omega]; exact h2 b2 g0.td
  · rw [hlt b7 _ _ (by omega), hlt b6 _ _ (by omega), hlt b5 _ _ (by omega), hlt b4 _ _ (by omega), ← s3]; exact h1 b3 g0.to_
  · rw [hlt b7 _ _ (by omega), hlt b6 _ _ (by omega), hlt b5 _ _ (by omega), hlt b4 _ _ (by omega), show (7 : ℕ) = b3.size + 1 by omega]; exact h2 b3 g0.to_
  · rw [hlt b7 _ _ (by omega), hlt b6 _ _ (by omega), hlt b5 _ _ (by omega), ← s4]; exact h1 b4 g1.ta
  · rw [hlt b7 _ _ (by omega), hlt b6 _ _ (by omega), hlt b5 _ _ (by omega), show (9 : ℕ) = b4.size + 1 by omega]; exact h2 b4 g1.ta
  · rw [hlt b7 _ _ (by omega), hlt b6 _ _ (by omega), ← s5]; exact h1 b5 g1.tb
  · rw [hlt b7 _ _ (by omega), hlt b6 _ _ (by omega), show (11 : ℕ) = b5.size + 1 by omega]; exact h2 b5 g1.tb
  · rw [hlt b7 _ _ (by omega), ← s6]; exact h1 b6 g1.td
  · rw [hlt b7 _ _ (by omega), show (13 : ℕ) = b6.size + 1 by omega]; exact h2 b6 g1.td
  · rw [← s7]; exact h1 b7 g1.to_
  · rw [show (15 : ℕ) = b7.size + 1 by omega]; exact h2 b7 g1.to_

theorem encodeDagEntry16B_const_spec (reg : ℕ) (val : Goldilocks) :
    let e := encodeDagEntry16B (.const reg val)
    LittleEndian.word64 e 0 = val.toNat.toUInt64 ∧
    (LittleEndian.byteOrZero e 8).toNat = reg % 256 ∧
    (LittleEndian.byteOrZero e 9).toNat = (reg / 256) % 256 ∧
    (LittleEndian.byteOrZero e 15).toNat = 255 := by
  let b0 := pushU64LE ByteArray.empty val.toNat.toUInt64
  let b1 := pushU16LE b0 reg
  let b2 := (((((b1.push 0).push 0).push 0).push 0).push 0).push 0xFF
  have s0 : b0.size = 8 := by rw [pushU64LE_size]; rfl
  have s1 : b1.size = 10 := by rw [pushU16LE_size, s0]
  have hlt10 : ∀ i < 10, LittleEndian.byteOrZero b2 i = LittleEndian.byteOrZero b1 i := fun i hi => by
    dsimp only [b2]
    rw [byteOrZero_push_lt (by simp only [ByteArray.size_push, s1]; omega),
        byteOrZero_push_lt (by simp only [ByteArray.size_push, s1]; omega),
        byteOrZero_push_lt (by simp only [ByteArray.size_push, s1]; omega),
        byteOrZero_push_lt (by simp only [ByteArray.size_push, s1]; omega),
        byteOrZero_push_lt (by simp only [ByteArray.size_push, s1]; omega),
        byteOrZero_push_lt (by omega)]
  have hlt8 : ∀ i < 8, LittleEndian.byteOrZero b1 i = LittleEndian.byteOrZero b0 i := fun i hi => by
    dsimp only [b1]; unfold pushU16LE
    rw [byteOrZero_push_lt (by rw [ByteArray.size_push, s0]; omega), byteOrZero_push_lt (by omega)]
  have hu8 : ∀ n : ℕ, (n % 256).toUInt8.toNat = n % 256 := fun n => by
    rw [UInt8.toNat_ofNat', Nat.mod_mod]
  change LittleEndian.word64 b2 0 = val.toNat.toUInt64 ∧
    (LittleEndian.byteOrZero b2 8).toNat = reg % 256 ∧
    (LittleEndian.byteOrZero b2 9).toNat = (reg / 256) % 256 ∧
    (LittleEndian.byteOrZero b2 15).toNat = 255
  refine ⟨?_, ?_, ?_, ?_⟩
  · have heq : LittleEndian.word64 b2 0 = LittleEndian.word64 b0 0 := by
      unfold LittleEndian.word64
      rw [hlt10 0 (by decide), hlt8 0 (by decide), hlt10 1 (by decide), hlt8 1 (by decide),
          hlt10 2 (by decide), hlt8 2 (by decide), hlt10 3 (by decide), hlt8 3 (by decide),
          hlt10 4 (by decide), hlt8 4 (by decide), hlt10 5 (by decide), hlt8 5 (by decide),
          hlt10 6 (by decide), hlt8 6 (by decide), hlt10 7 (by decide), hlt8 7 (by decide)]
    rw [heq]
    exact word64_pushU64LE_at_end ByteArray.empty val.toNat.toUInt64
  · rw [hlt10 8 (by decide)]
    dsimp only [b1]; unfold pushU16LE
    rw [byteOrZero_push_lt (by rw [ByteArray.size_push, s0]; omega), ← s0, byteOrZero_push_eq, hu8]
  · rw [hlt10 9 (by decide)]
    dsimp only [b1]; unfold pushU16LE
    rw [show (9 : ℕ) = (b0.push (reg % 256).toUInt8).size by rw [ByteArray.size_push, s0], byteOrZero_push_eq, hu8]
  · dsimp only [b2]
    rw [show (15 : ℕ) = (((((b1.push 0).push 0).push 0).push 0).push 0).size by simp only [ByteArray.size_push, s1],
        byteOrZero_push_eq]
    rfl

end BusAuthDagInternal

/-! ## 3. Shared `pubEntries` Bridge Helpers (`hop3SignedPubEntries`, `hop4SignedPubEntries`, `hop4WhirVerSignedPubEntriesOpt`) -/

namespace BusAuthDagInternal

/-- Exact characterization of `pubItems = negSignedPubGlItems pubEntries` for any
`CoreChipAir` v2 (`Hop 3` / `Hop 4`) or `WhirVerAir` (`Hop 4a` / `Hop 4b`) signed boundary array. -/
theorem digest64SignedPubEntries_gl_list (base : ℕ) (d : Digest64) :
    negSignedPubGlItems (digest64SignedPubEntries base d) =
    (List.finRange 4).map fun k =>
      let (lo0, hi0, lo1, hi1) := digest64PairLimbs d k.val
      (-1, tagPubIo, [Goldilocks.ofNat (base + k.val), lo0, hi0, lo1, hi1]) := by
  unfold negSignedPubGlItems digest64SignedPubEntries digest64PubIoTuples
  rw [Array.toList_map, Array.toList_ofFn, List.ofFn_eq_map, List.map_map, List.map_map]
  refine List.map_congr_left fun k _ => ?_
  fin_cases k <;> rfl

theorem negSignedPubGlItems_append (a b : Array SignedPubEntry) :
    negSignedPubGlItems (a ++ b) = negSignedPubGlItems a ++ negSignedPubGlItems b := by
  unfold negSignedPubGlItems
  rw [Array.toList_append, List.map_append]

theorem stmtPubIo_no_romBase (base : ℕ) (hbase : base + 4 ≤ 16) (d : Digest64) :
    (∀ it ∈ negSignedPubGlItems (digest64SignedPubEntries base d),
      it.1 = -1 ∧ it.2.1 = tagPubIo ∧
      (∀ k : Fin 5, it.2.2.head? ≠ some (Goldilocks.ofNat (romIoBaseFixed + k.val))) ∧
      (∀ idx v0 v1 v2 v3 : Goldilocks, it.2.2 = [idx, v0, v1, v2, v3] →
        base ≤ idx.toNat ∧ idx.toNat < base + 4 ∧
        digest64PairLimbs d (idx.toNat - base) = (v0, v1, v2, v3))) := by
  rw [digest64SignedPubEntries_gl_list]
  intro it hit
  rcases List.mem_map.mp hit with ⟨k, _, rfl⟩
  refine ⟨rfl, rfl, fun kf heq => ?_, fun idx v0 v1 v2 v3 heq => ?_⟩
  · have h1 := Option.some.inj heq
    have hlt1 : base + k.val < Goldilocks.order := by unfold Goldilocks.order; omega
    have hlt2 : romIoBaseFixed + kf.val < Goldilocks.order := by
      unfold romIoBaseFixed Goldilocks.order; omega
    have hnat := gl_ofNat_inj_of_lt hlt1 hlt2 h1
    unfold romIoBaseFixed at hnat; omega
  · rcases List.cons.inj heq with ⟨eIdx, heq⟩
    rcases List.cons.inj heq with ⟨e0, heq⟩
    rcases List.cons.inj heq with ⟨e1, heq⟩
    rcases List.cons.inj heq with ⟨e2, heq⟩
    rcases List.cons.inj heq with ⟨e3, _⟩
    have hIdxToNat : idx.toNat = base + k.val := by
      rw [← eIdx, gl_ofNat_toNat_eq_of_lt (by unfold Goldilocks.order; omega)]
    have hsub : idx.toNat - base = k.val := by omega
    rw [hsub]
    refine ⟨by omega, by have := k.isLt; omega, ?_⟩
    rw [← e0, ← e1, ← e2, ← e3]

theorem romDig_filter_head (targetDigest : Digest64) (k : Fin 4) :
    (negSignedPubGlItems (digest64SignedPubEntries romIoBaseFixed targetDigest)).filter
      (fun it => decide (it.2.1 = tagPubIo ∧ it.2.2.head? = some (Goldilocks.ofNat (romIoBaseFixed + k.val)))) =
    [(-1, tagPubIo, [Goldilocks.ofNat (romIoBaseFixed + k.val),
      (digest64PairLimbs targetDigest k.val).1,
      (digest64PairLimbs targetDigest k.val).2.1,
      (digest64PairLimbs targetDigest k.val).2.2.1,
      (digest64PairLimbs targetDigest k.val).2.2.2])] := by
  rw [digest64SignedPubEntries_gl_list, List.filter_map]
  have hfilt : (List.finRange 4).filter (fun j =>
      decide (tagPubIo = tagPubIo ∧ some (Goldilocks.ofNat (romIoBaseFixed + j.val)) =
        some (Goldilocks.ofNat (romIoBaseFixed + k.val)))) = [k] := by
    have hcongr : ∀ j ∈ List.finRange 4,
        decide (tagPubIo = tagPubIo ∧ some (Goldilocks.ofNat (romIoBaseFixed + j.val)) =
          some (Goldilocks.ofNat (romIoBaseFixed + k.val))) = decide (j = k) := fun j _ => by
      simp only [true_and, Option.some.injEq]
      by_cases hjk : j = k
      · subst hjk; simp
      · have hne : Goldilocks.ofNat (romIoBaseFixed + j.val) ≠ Goldilocks.ofNat (romIoBaseFixed + k.val) := fun h => by
          have hn := gl_ofNat_inj_of_lt
            (by unfold romIoBaseFixed Goldilocks.order; omega)
            (by unfold romIoBaseFixed Goldilocks.order; omega) h
          exact hjk (Fin.ext (by omega))
        simp [hjk, hne]
    rw [List.filter_congr hcongr]
    fin_cases k <;> decide
  have hmap : ((List.finRange 4).filter
      ((fun it => decide (it.2.1 = tagPubIo ∧ it.2.2.head? = some (Goldilocks.ofNat (romIoBaseFixed + k.val)))) ∘
        fun j : Fin 4 =>
          let (lo0, hi0, lo1, hi1) := digest64PairLimbs targetDigest j.val
          ((-1 : Goldilocks), tagPubIo, [Goldilocks.ofNat (romIoBaseFixed + j.val), lo0, hi0, lo1, hi1]))) = [k] := by
    have hcongr2 : ∀ j ∈ List.finRange 4,
        ((fun it => decide (it.2.1 = tagPubIo ∧ it.2.2.head? = some (Goldilocks.ofNat (romIoBaseFixed + k.val)))) ∘
          fun j : Fin 4 =>
            let (lo0, hi0, lo1, hi1) := digest64PairLimbs targetDigest j.val
            ((-1 : Goldilocks), tagPubIo, [Goldilocks.ofNat (romIoBaseFixed + j.val), lo0, hi0, lo1, hi1])) j =
        decide (tagPubIo = tagPubIo ∧ some (Goldilocks.ofNat (romIoBaseFixed + j.val)) =
          some (Goldilocks.ofNat (romIoBaseFixed + k.val))) := fun j _ => rfl
    rw [List.filter_congr hcongr2]
    exact hfilt
  rw [hmap]; rfl

theorem romDig_filter_head4 (targetDigest : Digest64) :
    (negSignedPubGlItems (digest64SignedPubEntries romIoBaseFixed targetDigest)).filter
      (fun it => decide (it.2.1 = tagPubIo ∧ it.2.2.head? = some (Goldilocks.ofNat (romIoBaseFixed + 4)))) = [] := by
  rw [digest64SignedPubEntries_gl_list, List.filter_eq_nil_iff]
  intro it hit
  rcases List.mem_map.mp hit with ⟨k, _, rfl⟩
  simp only [List.head?_cons, Option.some.injEq, decide_eq_true_eq, not_and]
  intro _ heq
  have hn := gl_ofNat_inj_of_lt
    (by unfold romIoBaseFixed Goldilocks.order; omega)
    (by unfold romIoBaseFixed Goldilocks.order; omega) heq
  have := k.isLt; omega

end BusAuthDagInternal

end Cryptix.CertiWHIR.Exec.TraceExtract

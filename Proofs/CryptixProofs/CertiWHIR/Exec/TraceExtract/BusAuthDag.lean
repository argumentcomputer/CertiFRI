import CryptixProofs.CertiWHIR.Exec.TraceExtract.BusRpc

/-!
# Boundary 1, Stage 1F-c: ROM / DAG Hash-Chain Authentication, `TAG_PUB_IO` Isolation, `TAG_ROM`, and `WhirVerDag` `TAG_EXT5_BUS` Extraction

This module closes the remaining bus-level extraction obligations shared by `CoreChipAir` v2
(`Hop 3`) and `WhirVerAir` (`Hop 4a`/`4b`) without circularity or vacuous hypotheses:

1. **RFC 7693 Chain Equivalence & Non-Vacuous Per-Trace `BadRomDagHash`:**
   - Proves `Blake2b.hashWithInit h0 targetBytes` (`targetBytes.size = 128 * K`, `1 ≤ K ≤ 8191`)
     equals the `K`-block sequential `Blake2b.compress` chain `blake2bChainDigest`.
   - Defines concrete per-trace `BadRomDagHash` (holds only if an actual `d_chain(isRomBlk = 1)`
     row of the committed trace `W` exhibits a `BLAKE2b-512` compression collision against the
     reference chain of `targetBytes`).
   - Proves exact byte-level decoding lemmas for `encodeRomBytes` (`VmInstr`) and
     `encodeDagBytes` (`DagEntry`).
2. **`SharedAuthTrace` (Zero-Mod-`p`-Cycle ROM/DAG Authentication + `TAG_PUB_IO` Isolation):**
   - Instantiated by BOTH `CoreAirBusCtx` and `WhirVerAirBusCtx`.
   - Uses `TAG_ROM_CHAIN` (`dag_flow_unique_chain`), Pigeonhole cycle exclusion on
     `TAG_ROM_HASH_CHAIN`, `TAG_ROM_BLK_AUTH` (`#auth = 8 * #dchain`), and `TAG_PUB_IO`
     bucket counting to prove:
     - Every `idx < 8 * K` has a unique `s_Rom` / `s_DagAuth` row with `blk = idx / 8 < K` and
       `slot = idx % 8`, and ZERO rows exist at `idx ≥ 8 * K`.
     - There is a UNIQUE `d_pub` row, pinned to `(targetDigest, K - 1)`, and ZERO client
       (`s_CpuIo`/`s_FsmCh`) rows touch `romIoBaseFixed + 0..4` (`0x10000..0x10004`), so every
       client `+1 TAG_PUB_IO` query satisfies `pubIo idx.toNat = some (v0, v1, v2, v3)`.
     - Under `¬ BadRomDagHash`, every block `j < K` satisfies
       `packTableBlock (packTableOfTrace W isSM0) hBlk_j = Blake2b.bytesBlock targetBytes (128 * j)`.
3. **`CoreChipAir` v2 `TAG_ROM` & `WhirVerAir` `DagSatisfied` + `WhirVerChRpc.{rpc0,rpc11,rpc12}`:**
   - Proves `CoreAirBusCtx.tagRom_sound` and `CoreAirBusCtx.tagPubIo_sound` parametrically over
     any well-formed `prog : Array VmInstr`.
   - Defines verbatim `DagGateSat`, `DagEntrySat`, `DagSatisfied` (matching `WhirVerSchedule/DagSpec.lean`),
     static SSA well-formedness `DagEntriesSsa`, and `WhirVerDagPushOk`, and proves
     `WhirVerAirBusCtx.dag_and_ext5_sound` discharging `DagSatisfied dagEntries dagRegs`,
     `WhirVerChRpc.rpc0`, `WhirVerChRpc.rpc11`, and `WhirVerChRpc.rpc12` even with unconstrained
     `Goldilocks` output multiplicities `outMult` / `multC` / `p2`!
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

private theorem gl_toZMod_eq_natCast_toNat (a : Goldilocks) :
    a.toZMod = (a.toNat : GoldilocksField) := by
  rw [gl_toNat_eq_toZMod_val, ZMod.natCast_zmod_val]

private theorem u64_eq_of_toNat {a b : UInt64} (h : a.toNat = b.toNat) : a = b :=
  UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)

private theorem u8_eq_of_toNat {a b : UInt8} (h : a.toNat = b.toNat) : a = b :=
  UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)

private theorem list_sum_flatMap_zmod {α : Type*} (l : List α) (f : α → List GoldilocksField) :
    (l.flatMap f).sum = (l.map fun x => (f x).sum).sum := by
  induction l with
  | nil => simp
  | cons a tl ih => simp [List.flatMap_cons, List.sum_append, ih]

private theorem filter_flatMap_eq {α β : Type*} (l : List α) (f : α → List β) (p : β → Bool) :
    (l.flatMap f).filter p = l.flatMap (fun x => (f x).filter p) := by
  induction l with
  | nil => rfl
  | cons a tl ih => simp [List.flatMap_cons, List.filter_append, ih]

private theorem glNetFlowInt_append (l1 l2 : List GlBusItem) (tag : ℕ) (vals : List Goldilocks) :
    glNetFlowInt (l1 ++ l2) tag vals = glNetFlowInt l1 tag vals + glNetFlowInt l2 tag vals := by
  unfold glNetFlowInt
  simp [List.filter_append, List.map_append, List.sum_append]

private theorem glNetFlowInt_filter_tag (l : List GlBusItem) (tag : ℕ) (vals : List Goldilocks) :
    glNetFlowInt l tag vals =
      glNetFlowInt (l.filter fun it => decide (it.2.1 = tag)) tag vals := by
  unfold glNetFlowInt
  congr 2
  rw [List.filter_filter]
  refine List.filter_congr fun it _ => ?_
  by_cases ht : it.2.1 = tag <;> by_cases hv : it.2.2 = vals <;> simp [ht, hv]

private theorem glNetFlowInt_flatMap {α : Type*} (l : List α) (f : α → List GlBusItem)
    (tag : ℕ) (vals : List Goldilocks) :
    glNetFlowInt (l.flatMap f) tag vals =
      (l.map fun x => glNetFlowInt (f x) tag vals).sum := by
  induction l with
  | nil => simp [glNetFlowInt]
  | cons a tl ih =>
    simp only [List.flatMap_cons, List.map_cons, List.sum_cons, glNetFlowInt_append, ih]

private theorem glSignInt_one : glSignInt (1 : Goldilocks) = 1 := rfl
private theorem glSignInt_neg_one : glSignInt (-1 : Goldilocks) = -1 := by decide
private theorem glSignInt_zero : glSignInt (0 : Goldilocks) = 0 := by decide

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

private theorem badRomDagHash_congr {m : ℕ} {W : Fin (2 ^ (m - 2)) → MacroRow Goldilocks}
    {p1 p2 q1 q2 : Fin (2 ^ (m - 2)) → Prop} {targetBytes : ByteArray} {K : ℕ}
    (hp : ∀ g, p1 g ↔ p2 g) (hq : ∀ g, q1 g ↔ q2 g) :
    BadRomDagHash W p1 q1 targetBytes K ↔ BadRomDagHash W p2 q2 targetBytes K := by
  have hpEq : p1 = p2 := funext fun g => propext (hp g)
  have hqEq : q1 = q2 := funext fun g => propext (hq g)
  rw [hpEq, hqEq]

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

/-- Extract the two 64-bit words `(w0, w1)` of entry `8 * j + s` from `Blake2b.bytesBlock`! -/
private theorem bytesBlock_slot_words {bs : ByteArray} {j : ℕ} {s : Fin 8}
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

private theorem word64_eq_u64OfBytes (bs : ByteArray) (off : ℕ) :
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

private theorem bytes_eq_of_u64OfBytes_eq_word64 {b : Fin 8 → ℕ} (hb : ∀ j, b j < 256)
    {bs : ByteArray} {off : ℕ}
    (heq : u64OfBytes b = LittleEndian.word64 bs off) :
    ∀ k : Fin 8, b k = (LittleEndian.byteOrZero bs (off + k.val)).toNat := fun k => by
  rw [word64_eq_u64OfBytes] at heq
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

private theorem encodeDagEntry16B_ops_bytes (g0 g1 : DagGate) :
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

private theorem encodeDagEntry16B_const_spec (reg : ℕ) (val : Goldilocks) :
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

/-! ## 2. `SharedAuthTrace`: Zero-Circularity ROM/DAG Chain & `TAG_PUB_IO` Isolation -/

/-- Shared ROM/DAG hash-chain & `TAG_PUB_IO` authentication bundle instantiated by BOTH
`CoreChipAir` v2 (`s_Rom`) and `WhirVerAir` (`s_DagAuth`). -/
structure SharedAuthTrace (m : ℕ) (W : Fin (2 ^ (m - 2)) → MacroRow Goldilocks)
    (rowItems : Fin (2 ^ (m - 2)) → List GlBusItem) (pubItems : List GlBusItem)
    (pubIo : PubIoMap) (targetBytes : ByteArray) (targetDigest : Digest64) (K : ℕ) where
  b2 : SharedBlake2bTrace m W rowItems pubItems
  hK_ge : 1 ≤ K
  hK_lt : 8 * K < pcHaltSentinel
  htargetSz : targetBytes.size = 128 * K
  htargetDig : targetDigest =
    Blake2b.hashWithInit Blake2bDomain.whirTranscriptInit.initState targetBytes
  isAuthRow : Fin (2 ^ (m - 2)) → Prop
  isDChain  : Fin (2 ^ (m - 2)) → Prop
  isDPub    : Fin (2 ^ (m - 2)) → Prop
  hAuthRow  : ∀ g, isAuthRow g →
    (W g 0 0).toNat < 65536 ∧ (W g 0 5).toNat < 8 ∧
    W g 0 0 = Goldilocks.ofNat 8 * W g 0 4 + W g 0 5 ∧
    (rowItems g).filter (fun it => decide (it.2.1 = tagRomChain)) =
      [(-1, tagRomChain, [W g 0 0]), (1, tagRomChain, [W g 0 0 + 1])] ∧
    (rowItems g).filter (fun it => decide (it.2.1 = tagRomBlkAuth)) =
      [(1, tagRomBlkAuth, [W g 0 3, W g 0 4])]
  hDChain   : ∀ g, isDChain g →
    rowItems g = dChainBusItems (W g) ∧
    ∃ selDc, selDc = 1 ∧ ∀ r ∈ dChainResidualsWith selDc (W g), r = Goldilocks.zero
  hDPub     : ∀ g, isDPub g → rowItems g = dPubBusItems (W g)
  hDisjAuthChain : ∀ g, ¬ (isAuthRow g ∧ isDChain g)
  hDisjAuthPub   : ∀ g, ¬ (isAuthRow g ∧ isDPub g)
  hDisjChainPub  : ∀ g, ¬ (isDChain g ∧ isDPub g)
  -- Exact per-row tag filters outside their owning modes
  hRomChainOther : ∀ g, ¬ isAuthRow g →
    (rowItems g).filter (fun it => decide (it.2.1 = tagRomChain)) = []
  hRomBlkOther : ∀ g, ¬ isAuthRow g → ¬ isDChain g →
    (rowItems g).filter (fun it => decide (it.2.1 = tagRomBlkAuth)) = []
  hRomHashOther : ∀ g, ¬ isDChain g → ¬ isDPub g →
    (rowItems g).filter (fun it => decide (it.2.1 = tagRomHashChain)) = []
  hPubIoOther : ∀ g, ¬ isDPub g → ∀ it ∈ rowItems g, it.2.1 = tagPubIo → it.1 = 0 ∨ it.1 = 1
  -- Exact `pubItems` projections on `tagRomChain`, `tagRomBlkAuth`, `tagRomHashChain`, `tagPubIo`
  hPubRomChain : pubItems.filter (fun it => decide (it.2.1 = tagRomChain)) =
    [(1, tagRomChain, [0]), (-1, tagRomChain, [Goldilocks.ofNat (8 * K)])]
  hPubNoRomBlk : ∀ it ∈ pubItems, it.2.1 ≠ tagRomBlkAuth
  hPubNoRomHash : ∀ it ∈ pubItems, it.2.1 ≠ tagRomHashChain
  hPubIoItems :
    (∀ it ∈ pubItems, it.2.1 = tagPubIo → it.1 = -1) ∧
    (∀ k : Fin 4,
      let (lo0, hi0, lo1, hi1) := digest64PairLimbs targetDigest k.val
      pubItems.filter (fun it => decide (it.2.1 = tagPubIo ∧ it.2.2.head? = some (Goldilocks.ofNat (romIoBaseFixed + k.val)))) =
        [(-1, tagPubIo, [Goldilocks.ofNat (romIoBaseFixed + k.val), lo0, hi0, lo1, hi1])]) ∧
    (pubItems.filter (fun it => decide (it.2.1 = tagPubIo ∧ it.2.2.head? = some (Goldilocks.ofNat (romIoBaseFixed + 4)))) =
      [(-1, tagPubIo, [Goldilocks.ofNat (romIoBaseFixed + 4), Goldilocks.ofNat (K - 1), 0, 0, 0])]) ∧
    (∀ idx v0 v1 v2 v3 : Goldilocks,
      (-1, tagPubIo, [idx, v0, v1, v2, v3]) ∈ pubItems →
      (∀ k : Fin 5, idx ≠ Goldilocks.ofNat (romIoBaseFixed + k.val)) →
      pubIo idx.toNat = some (v0, v1, v2, v3))

namespace SharedAuthTrace

variable {m : ℕ} {W : Fin (2 ^ (m - 2)) → MacroRow Goldilocks}
  {rowItems : Fin (2 ^ (m - 2)) → List GlBusItem} {pubItems : List GlBusItem}
  {pubIo : PubIoMap} {targetBytes : ByteArray} {targetDigest : Digest64} {K : ℕ}

private theorem eight_mul_bus_lt (A : SharedAuthTrace m W rowItems pubItems pubIo targetBytes targetDigest K) :
    8 * ((List.finRange (2 ^ (m - 2))).flatMap rowItems ++ pubItems).length < Goldilocks.order := by
  have hlen : ((List.finRange (2 ^ (m - 2))).flatMap rowItems ++ pubItems).length ≤
      35 * 2 ^ (m - 2) + 64 := by
    rw [List.length_append]
    have h1 : ∀ l : List (Fin (2 ^ (m - 2))),
        (l.flatMap rowItems).length ≤ 35 * l.length := fun l => by
      induction l with
      | nil => simp
      | cons a tl ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons]
        have := A.b2.hlenRow a; omega
    have htr := h1 (List.finRange (2 ^ (m - 2)))
    rw [List.length_finRange] at htr
    have hp := A.b2.hlenPub; omega
  have hpow : 2 ^ (m - 2) ≤ 2 ^ 25 := Nat.pow_le_pow_right (by decide) (by have := A.b2.hm_le; omega)
  unfold Goldilocks.order; omega

private theorem dChain_romBlk_flags (A : SharedAuthTrace m W rowItems pubItems pubIo targetBytes targetDigest K)
    {g : Fin (2 ^ (m - 2))} (hg : A.isDChain g) :
    (W g 2 1 = 0 ∨ W g 2 1 = 1) ∧ (W g 2 4 = 0 ∨ W g 2 4 = 1) ∧
    (W g 2 5 = 0 ∨ W g 2 5 = 1) ∧ (W g 2 6 = 0 ∨ W g 2 6 = 1) ∧
    (W g 2 7 = 0 ∨ W g 2 7 = 1) ∧ (W g 2 13 = 0 ∨ W g 2 13 = 1) ∧
    (W g 2 14 = 0 ∨ W g 2 14 = 1) ∧
    (W g 2 6 = 0 → W g 2 14 = 0) := by
  obtain ⟨_, selDc, hsDc, hres⟩ := A.hDChain g hg
  have hfl := CoreAirBusCtx.dChain_flags_bool hsDc hres
  refine ⟨hfl.1, hfl.2.1, hfl.2.2.1, hfl.2.2.2.1, hfl.2.2.2.2.1, hfl.2.2.2.2.2.1, hfl.2.2.2.2.2.2, ?_⟩
  intro h60
  have hr : selDc * W g 2 14 * ((1 : Goldilocks) - W g 2 6) = Goldilocks.zero :=
    hres _ (by
      unfold dChainResidualsWith
      exact List.mem_append_left _ (List.mem_append_right _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
  have hmul : W g 2 14 * ((1 : Goldilocks) - W g 2 6) = Goldilocks.zero :=
    gl_mul_eq_zero_of_one hsDc (toZMod_injective (by
      have hz := congrArg Goldilocks.toZMod hr
      simpa [Goldilocks.toZMod_mul, mul_assoc] using hz))
  rw [h60] at hmul
  have h10 : (1 : Goldilocks) - 0 = 1 := by decide
  rw [h10] at hmul
  exact toZMod_injective (by
    have hz := congrArg Goldilocks.toZMod hmul
    simpa [Goldilocks.toZMod_mul, Goldilocks.toZMod_one, Goldilocks.toZMod_zero, gl_toZMod_zero] using hz)

/-- **Step 1 (`TAG_ROM_CHAIN`):** Every `idx < 8 * K` has a UNIQUE `isAuthRow` row `g` with
`(W g 0 0).toNat = idx`, and ZERO `isAuthRow` rows have `(W g 0 0).toNat ≥ 8 * K`. -/
theorem authRow_unique_per_idx (A : SharedAuthTrace m W rowItems pubItems pubIo targetBytes targetDigest K) :
    ∀ idx : ℕ,
      let authRows := (List.finRange (2 ^ (m - 2))).filter fun g =>
        by classical exact decide (A.isAuthRow g ∧ (W g 0 0).toNat = idx)
      authRows.length = if idx < 8 * K then 1 else 0 := by
  classical
  let gs := (List.finRange (2 ^ (m - 2))).filter fun g => decide (A.isAuthRow g)
  let edges : List (ℕ × ℕ) := gs.map fun g => ((W g 0 0).toNat, (W g 0 0).toNat + 1)
  have hstep : ∀ e ∈ edges, e.2 = e.1 + 1 := by
    intro e he; rcases List.mem_map.mp he with ⟨g, _, rfl⟩; rfl
  have hnet : ∀ x : ℕ, x < Goldilocks.order →
      edgeNetFlow edges x =
        if x = 0 then (1 : ℤ) else if x = 8 * K then -1 else 0 := fun x hxLt => by
    have hunit : ∀ it ∈ ((List.finRange (2 ^ (m - 2))).flatMap rowItems ++ pubItems),
        it.2.1 = tagRomChain → it.2.2 = [Goldilocks.ofNat x] →
        it.1 = 0 ∨ it.1 = 1 ∨ it.1 = -1 := by
      intro it hit htag _
      rcases List.mem_append.mp hit with htr | hpub
      · rcases List.mem_flatMap.mp htr with ⟨g, _, hg⟩
        have hmemF : it ∈ (rowItems g).filter (fun i => decide (i.2.1 = tagRomChain)) :=
          List.mem_filter.mpr ⟨hg, decide_eq_true htag⟩
        by_cases ha : A.isAuthRow g
        · rw [(A.hAuthRow g ha).2.2.2.1] at hmemF
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hmemF
          rcases hmemF with rfl | rfl
          · exact Or.inr (Or.inr rfl)
          · exact Or.inr (Or.inl rfl)
        · rw [A.hRomChainOther g ha] at hmemF; cases hmemF
      · have hmemF : it ∈ pubItems.filter (fun i => decide (i.2.1 = tagRomChain)) :=
          List.mem_filter.mpr ⟨hpub, decide_eq_true htag⟩
        rw [A.hPubRomChain] at hmemF
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmemF
        rcases hmemF with rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
    have h0 := glBus_netFlowInt_eq_zero A.b2.hwt A.b2.hbal A.b2.bus_length_lt
      tagRomChain (by decide) [Goldilocks.ofNat x] rfl hunit
    rw [glNetFlowInt_append] at h0
    -- Compute `glNetFlowInt pubItems` at `x`:
    have hpubVal : glNetFlowInt pubItems tagRomChain [Goldilocks.ofNat x] =
        if x = 0 then (1 : ℤ) else if x = 8 * K then -1 else 0 := by
      rw [glNetFlowInt_filter_tag, A.hPubRomChain]
      have hKltOrd : 8 * K < Goldilocks.order := by
        have := A.hK_lt; unfold pcHaltSentinel Goldilocks.order at *; omega
      have h0ltOrd : 0 < Goldilocks.order := by unfold Goldilocks.order; decide
      have h8Kne0 : (8 * K : ℕ) ≠ 0 := by have := A.hK_ge; omega
      have hx0 : (0 : Goldilocks) = Goldilocks.ofNat x ↔ x = 0 := by
        constructor
        · intro h; exact (gl_ofNat_inj_of_lt h0ltOrd hxLt h).symm
        · intro h; subst h; rfl
      have hxK : Goldilocks.ofNat (8 * K) = Goldilocks.ofNat x ↔ x = 8 * K := by
        constructor
        · intro h; exact (gl_ofNat_inj_of_lt hKltOrd hxLt h).symm
        · intro h; subst h; rfl
      have h0eq : (0 : Goldilocks) = Goldilocks.ofNat 0 := rfl
      unfold glNetFlowInt
      by_cases h1 : x = 0
      · subst h1
        have hne : Goldilocks.ofNat (8 * K) ≠ Goldilocks.ofNat 0 := fun h =>
          h8Kne0 (gl_ofNat_inj_of_lt hKltOrd h0ltOrd h)
        simp [h0eq, hne, glSignInt_one]
      · by_cases h2 : x = 8 * K
        · subst h2
          have hne : (0 : Goldilocks) ≠ Goldilocks.ofNat (8 * K) := fun h =>
            h8Kne0 (gl_ofNat_inj_of_lt h0ltOrd hKltOrd h).symm
          simp [h1, hne, glSignInt_neg_one]
        · have hne1 : (0 : Goldilocks) ≠ Goldilocks.ofNat x := fun h => h1 (hx0.mp h)
          have hne2 : Goldilocks.ofNat (8 * K) ≠ Goldilocks.ofNat x := fun h => h2 (hxK.mp h)
          simp [h1, h2, hne1, hne2]
    -- Compute `glNetFlowInt traceBus` = `- edgeNetFlow edges x`:
    have htrVal : glNetFlowInt ((List.finRange (2 ^ (m - 2))).flatMap rowItems) tagRomChain [Goldilocks.ofNat x] =
        - edgeNetFlow edges x := by
      rw [glNetFlowInt_flatMap]
      have hrow : ∀ g : Fin (2 ^ (m - 2)),
          glNetFlowInt (rowItems g) tagRomChain [Goldilocks.ofNat x] =
          if A.isAuthRow g then
            (if (W g 0 0).toNat + 1 = x then (1 : ℤ) else 0) -
            (if (W g 0 0).toNat = x then (1 : ℤ) else 0)
          else 0 := fun g => by
        rw [glNetFlowInt_filter_tag]
        by_cases ha : A.isAuthRow g
        · have hA := A.hAuthRow g ha
          rw [hA.2.2.2.1]
          simp only [ha, ↓reduceIte]
          have hlt65 : (W g 0 0).toNat < 65536 := hA.1
          have hltOrd1 : (W g 0 0).toNat < Goldilocks.order := by unfold Goldilocks.order; omega
          have hltOrd2 : (W g 0 0).toNat + 1 < Goldilocks.order := by unfold Goldilocks.order; omega
          have h1eq : W g 0 0 = Goldilocks.ofNat x ↔ (W g 0 0).toNat = x := by
            constructor
            · intro h; rw [← gl_toNat_ofNat_self (W g 0 0)] at h; exact gl_ofNat_inj_of_lt hltOrd1 hxLt h
            · intro h; rw [← h, gl_toNat_ofNat_self]
          have h2eq : W g 0 0 + 1 = Goldilocks.ofNat x ↔ (W g 0 0).toNat + 1 = x := by
            have hadd : W g 0 0 + 1 = Goldilocks.ofNat ((W g 0 0).toNat + 1) := toZMod_injective (by
              rw [Goldilocks.toZMod_add, Goldilocks.toZMod_one, toZMod_ofNat,
                  gl_toNat_eq_toZMod_val, Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val])
            rw [hadd]
            exact ⟨fun h => gl_ofNat_inj_of_lt hltOrd2 hxLt h, fun h => by rw [h]⟩
          unfold glNetFlowInt
          by_cases c1 : (W g 0 0).toNat = x <;> by_cases c2 : (W g 0 0).toNat + 1 = x
          · omega
          · have e1 := h1eq.mpr c1
            have e2 : Goldilocks.ofNat x + 1 ≠ Goldilocks.ofNat x := fun h => c2 (h2eq.mp (by rwa [e1]))
            have hto : (Goldilocks.ofNat x).toNat = x := gl_ofNat_toNat_eq_of_lt hxLt
            simp [e1, e2, hto, glSignInt_neg_one]
          · have e1 : W g 0 0 ≠ Goldilocks.ofNat x := fun h => c1 (h1eq.mp h)
            have e2 := h2eq.mpr c2
            simp [c1, c2, e1, e2, glSignInt_one]
          · have e1 : W g 0 0 ≠ Goldilocks.ofNat x := fun h => c1 (h1eq.mp h)
            have e2 : W g 0 0 + 1 ≠ Goldilocks.ofNat x := fun h => c2 (h2eq.mp h)
            simp [c1, c2, e1, e2]
        · rw [A.hRomChainOther g ha]; simp [ha, glNetFlowInt]
      have hmap : ((List.finRange (2 ^ (m - 2))).map fun g =>
            glNetFlowInt (rowItems g) tagRomChain [Goldilocks.ofNat x]).sum =
          (gs.map fun g =>
            (if (W g 0 0).toNat + 1 = x then (1 : ℤ) else 0) -
            (if (W g 0 0).toNat = x then (1 : ℤ) else 0)).sum := by
        have haux : ∀ l : List (Fin (2 ^ (m - 2))),
            (l.map fun g => glNetFlowInt (rowItems g) tagRomChain [Goldilocks.ofNat x]).sum =
            ((l.filter fun g => decide (A.isAuthRow g)).map fun g =>
              (if (W g 0 0).toNat + 1 = x then (1 : ℤ) else 0) -
              (if (W g 0 0).toNat = x then (1 : ℤ) else 0)).sum := fun l => by
          induction l with
          | nil => simp
          | cons g tl ih =>
            simp only [List.map_cons, List.sum_cons, List.filter_cons, hrow g]
            by_cases ha : A.isAuthRow g <;> simp [ha, ih]
        exact haux (List.finRange (2 ^ (m - 2)))
      rw [hmap]
      unfold edgeNetFlow
      have hsum_sub : ∀ l : List (Fin (2 ^ (m - 2))),
          (l.map fun g =>
            (if (W g 0 0).toNat + 1 = x then (1 : ℤ) else 0) -
            (if (W g 0 0).toNat = x then (1 : ℤ) else 0)).sum =
          ((l.map fun g => ((W g 0 0).toNat, (W g 0 0).toNat + 1)).filter fun e => decide (e.2 = x)).length -
          ((l.map fun g => ((W g 0 0).toNat, (W g 0 0).toNat + 1)).filter fun e => decide (e.1 = x)).length := by
        intro l
        induction l with
        | nil => simp
        | cons g tl ih =>
          simp only [List.map_cons, List.sum_cons, List.filter_cons, ih]
          by_cases c1 : (W g 0 0).toNat + 1 = x <;> by_cases c2 : (W g 0 0).toNat = x
          · omega
          · rw [ite_eq_left_of_eq_true _ _ (eq_true c1), ite_eq_right_of_eq_false _ _ (eq_false c2),
                decide_eq_true c1, decide_eq_false c2]
            simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons, Nat.cast_add, Nat.cast_one]; omega
          · rw [ite_eq_right_of_eq_false _ _ (eq_false c1), ite_eq_left_of_eq_true _ _ (eq_true c2),
                decide_eq_false c1, decide_eq_true c2]
            simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons, Nat.cast_add, Nat.cast_one]; omega
          · rw [ite_eq_right_of_eq_false _ _ (eq_false c1), ite_eq_right_of_eq_false _ _ (eq_false c2),
                decide_eq_false c1, decide_eq_false c2]
            simp only [Bool.false_eq_true, ↓reduceIte]; omega
      rw [hsum_sub gs]; dsimp only [edges]; omega
    rw [htrVal, hpubVal] at h0
    omega
  have hnetAll : ∀ x : ℕ,
      edgeNetFlow edges x = if x = 0 then (1 : ℤ) else if x = 8 * K then -1 else 0 := fun x => by
    by_cases hlt : x < Goldilocks.order
    · exact hnet x hlt
    · have hge : 65537 ≤ x := by unfold Goldilocks.order at hlt; omega
      have hne0 : x ≠ 0 := by omega
      have hneK : x ≠ 8 * K := by have := A.hK_lt; unfold pcHaltSentinel at this; omega
      simp only [hne0, hneK, ↓reduceIte]
      unfold edgeNetFlow
      have h1 : (edges.filter fun e => decide (e.1 = x)).length = 0 := by
        rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro e he; rcases List.mem_map.mp he with ⟨g, hg, rfl⟩
        have hlt65 := (A.hAuthRow g (of_decide_eq_true (List.mem_filter.mp hg).2)).1
        simp; omega
      have h2 : (edges.filter fun e => decide (e.2 = x)).length = 0 := by
        rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro e he; rcases List.mem_map.mp he with ⟨g, hg, rfl⟩
        have hlt65 := (A.hAuthRow g (of_decide_eq_true (List.mem_filter.mp hg).2)).1
        simp; omega
      rw [h1, h2]; rfl
  have hchain := dag_flow_unique_chain (edges := edges) (N := 8 * K)
    (by have := A.hK_ge; omega) hstep
    (by simpa using hnetAll 0)
    (by have hne : (8 * K : ℕ) ≠ 0 := by have := A.hK_ge; omega
        simpa [hne] using hnetAll (8 * K))
    (fun x hx0 hxK => by simpa [hx0, hxK] using hnetAll x)
  intro idx
  have hlenEq :
      ((List.finRange (2 ^ (m - 2))).filter fun g => decide (A.isAuthRow g ∧ (W g 0 0).toNat = idx)).length =
      (edges.filter fun e => decide (e.1 = idx)).length := by
    have h1 : (edges.filter fun e => decide (e.1 = idx)).length =
        (gs.filter fun g => decide ((W g 0 0).toNat = idx)).length := by
      simp only [edges, List.filter_map, List.length_map]; rfl
    rw [h1]
    simp only [gs, List.filter_filter]
    congr 1
    refine List.filter_congr fun g _ => ?_
    by_cases ha : A.isAuthRow g <;> by_cases hi : (W g 0 0).toNat = idx <;> simp [ha, hi]
  dsimp only
  rw [hlenEq, hchain idx]

theorem authRow_idx_lt (A : SharedAuthTrace m W rowItems pubItems pubIo targetBytes targetDigest K)
    {g : Fin (2 ^ (m - 2))} (hg : A.isAuthRow g) :
    (W g 0 0).toNat < 8 * K := by
  classical
  have h := A.authRow_unique_per_idx (W g 0 0).toNat
  dsimp only at h
  have hmem : g ∈ (List.finRange (2 ^ (m - 2))).filter fun g' =>
      decide (A.isAuthRow g' ∧ (W g' 0 0).toNat = (W g 0 0).toNat) :=
    List.mem_filter.mpr ⟨List.mem_finRange g, decide_eq_true ⟨hg, rfl⟩⟩
  have hpos : 0 < ((List.finRange (2 ^ (m - 2))).filter fun g' =>
      decide (A.isAuthRow g' ∧ (W g' 0 0).toNat = (W g 0 0).toNat)).length :=
    List.length_pos_of_mem hmem
  by_contra hge
  simp only [hge, ↓reduceIte] at h
  omega

/-- Exact `TAG_ROM_BLK_AUTH` count identity: at EVERY `(hBlk, blk)`, the number of matching
`isAuthRow` rows equals `8` times the number of matching `isDChain(isRomBlk = 1)` rows! -/
theorem romBlkAuth_count_eq (A : SharedAuthTrace m W rowItems pubItems pubIo targetBytes targetDigest K)
    (hBlk blk : Goldilocks) :
    let authCnt := ((List.finRange (2 ^ (m - 2))).filter fun g =>
      by classical exact decide (A.isAuthRow g ∧ W g 0 3 = hBlk ∧ W g 0 4 = blk)).length
    let chainCnt := ((List.finRange (2 ^ (m - 2))).filter fun g =>
      by classical exact decide (A.isDChain g ∧ W g 2 6 = 1 ∧ W g 2 2 = hBlk ∧ W g 2 12 = blk)).length
    authCnt = 8 * chainCnt := by
  classical
  let bus := (List.finRange (2 ^ (m - 2))).flatMap rowItems ++ pubItems
  have hsum0 := glBus_sum_zero_at A.b2.hwt A.b2.hbal tagRomBlkAuth (by decide) [hBlk, blk] rfl
  let filt := bus.filter fun it => decide (it.2.1 = tagRomBlkAuth ∧ it.2.2 = [hBlk, blk])
  have hfilt_eq : filt = (List.finRange (2 ^ (m - 2))).flatMap fun g =>
      (rowItems g).filter fun it => decide (it.2.1 = tagRomBlkAuth ∧ it.2.2 = [hBlk, blk]) := by
    simp only [filt, bus, List.filter_append, filter_flatMap_eq]
    have hpub0 : pubItems.filter (fun it => decide (it.2.1 = tagRomBlkAuth ∧ it.2.2 = [hBlk, blk])) = [] := by
      rw [List.filter_eq_nil_iff]
      intro it hit; simp [A.hPubNoRomBlk it hit]
    rw [hpub0, List.append_nil]
  have hrowF : ∀ g : Fin (2 ^ (m - 2)),
      (((rowItems g).filter fun it => decide (it.2.1 = tagRomBlkAuth ∧ it.2.2 = [hBlk, blk])).map
        fun it => it.1.toZMod).sum =
      (if A.isAuthRow g ∧ W g 0 3 = hBlk ∧ W g 0 4 = blk then (1 : GoldilocksField) else 0) -
      (if A.isDChain g ∧ W g 2 6 = 1 ∧ W g 2 2 = hBlk ∧ W g 2 12 = blk then (8 : GoldilocksField) else 0) := fun g => by
    have hft : (rowItems g).filter (fun it => decide (it.2.1 = tagRomBlkAuth ∧ it.2.2 = [hBlk, blk])) =
        ((rowItems g).filter (fun it => decide (it.2.1 = tagRomBlkAuth))).filter
          (fun it => decide (it.2.2 = [hBlk, blk])) := by
      rw [List.filter_filter]
      refine List.filter_congr fun it _ => by
        by_cases h1 : it.2.1 = tagRomBlkAuth <;> by_cases h2 : it.2.2 = [hBlk, blk] <;> simp [h1, h2]
    rw [hft]
    by_cases ha : A.isAuthRow g
    · have hndc : ¬ A.isDChain g := fun hc => A.hDisjAuthChain g ⟨ha, hc⟩
      rw [(A.hAuthRow g ha).2.2.2.2]
      simp only [ha, hndc, false_and, ↓reduceIte, sub_zero, true_and]
      by_cases hm : W g 0 3 = hBlk ∧ W g 0 4 = blk
      · simp [hm, Goldilocks.toZMod_one]
      · have hne : [W g 0 3, W g 0 4] ≠ [hBlk, blk] := by
          intro heq; rcases List.cons.inj heq with ⟨e1, heq⟩; rcases List.cons.inj heq with ⟨e2, _⟩
          exact hm ⟨e1, e2⟩
        simp [hm, hne]
    · by_cases hc : A.isDChain g
      · have hrowDC := (A.hDChain g hc).1
        have hfl6 := (A.dChain_romBlk_flags hc).2.2.2.1
        have hdcFilt : (rowItems g).filter (fun it => decide (it.2.1 = tagRomBlkAuth)) =
            [(-(Goldilocks.ofNat 8) * W g 2 6, tagRomBlkAuth, [W g 2 2, W g 2 12])] := by
          rw [hrowDC]; unfold dChainBusItems; dsimp only
          simp only [List.filter_append, List.filter_cons, List.filter_nil]
          have hfm : ∀ {α : Type} (l : List α) (f : α → List GlBusItem),
              (∀ a ∈ l, ∀ it ∈ f a, it.2.1 ≠ tagRomBlkAuth) →
              (l.flatMap f).filter (fun it => decide (it.2.1 = tagRomBlkAuth)) = [] := by
            intro α l f hf; rw [List.filter_eq_nil_iff]
            intro it hit; rcases List.mem_flatMap.mp hit with ⟨a, ha, hm⟩
            simp [hf a ha it hm]
          rw [hfm (List.finRange 4) _ (fun _ _ it hit => by simp at hit; rcases hit with rfl | rfl <;> (dsimp only; decide)),
              hfm (List.finRange 2) _ (fun _ _ it hit => by simp at hit; rcases hit with rfl | rfl <;> (dsimp only; decide)),
              hfm (List.finRange 2) _ (fun _ _ it hit => by simp at hit; rcases hit with rfl | rfl <;> (dsimp only; decide)),
              hfm (List.finRange 4) _ (fun _ _ it hit => by simp at hit; rcases hit with rfl; dsimp only; decide)]
          simp [tagV7Circ, tagRomHashChain, tagB2Call, tagPackCall, tagRomBlkAuth]
        rw [hdcFilt]
        simp only [ha, hc, false_and, ↓reduceIte, zero_sub, true_and]
        rcases hfl6 with h60 | h61
        · have hne : W g 2 6 ≠ 1 := by rw [h60]; decide
          simp only [hne, false_and, ↓reduceIte, neg_zero]
          by_cases hm : [W g 2 2, W g 2 12] = [hBlk, blk]
          · simp [hm, h60, Goldilocks.toZMod_mul, Goldilocks.toZMod_zero]
          · simp [hm]
        · simp only [h61, true_and]
          by_cases hm : W g 2 2 = hBlk ∧ W g 2 12 = blk
          · simp [hm, Goldilocks.toZMod_mul, Goldilocks.toZMod_neg, Goldilocks.toZMod_one, toZMod_ofNat]
          · have hne : [W g 2 2, W g 2 12] ≠ [hBlk, blk] := by
              intro heq; rcases List.cons.inj heq with ⟨e1, heq⟩; rcases List.cons.inj heq with ⟨e2, _⟩
              exact hm ⟨e1, e2⟩
            simp [hm, hne]
      · rw [A.hRomBlkOther g ha hc]; simp [ha, hc]
  have hsumEq : (filt.map fun it => it.1.toZMod).sum =
      ((((List.finRange (2 ^ (m - 2))).filter fun g =>
          decide (A.isAuthRow g ∧ W g 0 3 = hBlk ∧ W g 0 4 = blk)).length : ℕ) : GoldilocksField) -
      (8 : GoldilocksField) *
        ((((List.finRange (2 ^ (m - 2))).filter fun g =>
          decide (A.isDChain g ∧ W g 2 6 = 1 ∧ W g 2 2 = hBlk ∧ W g 2 12 = blk)).length : ℕ) : GoldilocksField) := by
    rw [hfilt_eq, List.map_flatMap, list_sum_flatMap_zmod]
    have haux : ∀ l : List (Fin (2 ^ (m - 2))),
        (l.map fun g => (((rowItems g).filter fun it => decide (it.2.1 = tagRomBlkAuth ∧ it.2.2 = [hBlk, blk])).map
          fun it => it.1.toZMod).sum).sum =
        (((l.filter fun g => decide (A.isAuthRow g ∧ W g 0 3 = hBlk ∧ W g 0 4 = blk)).length : ℕ) : GoldilocksField) -
        (8 : GoldilocksField) *
          (((l.filter fun g => decide (A.isDChain g ∧ W g 2 6 = 1 ∧ W g 2 2 = hBlk ∧ W g 2 12 = blk)).length : ℕ) : GoldilocksField) := by
      intro l
      induction l with
      | nil => simp
      | cons g tl ih =>
        simp only [List.map_cons, List.sum_cons, List.filter_cons, hrowF g, ih]
        by_cases c1 : A.isAuthRow g ∧ W g 0 3 = hBlk ∧ W g 0 4 = blk <;>
          by_cases c2 : A.isDChain g ∧ W g 2 6 = 1 ∧ W g 2 2 = hBlk ∧ W g 2 12 = blk
        · exact absurd ⟨c1.1, c2.1⟩ (A.hDisjAuthChain g)
        · simp [c1, c2]; ring
        · simp [c1, c2]; ring
        · simp [c1, c2]
    exact haux (List.finRange (2 ^ (m - 2)))
  change (filt.map fun it => it.1.toZMod).sum = 0 at hsum0
  rw [hsumEq, sub_eq_zero] at hsum0
  have hcast : (((((List.finRange (2 ^ (m - 2))).filter fun g =>
      decide (A.isAuthRow g ∧ W g 0 3 = hBlk ∧ W g 0 4 = blk)).length : ℕ) : GoldilocksField)) =
      (((8 * ((List.finRange (2 ^ (m - 2))).filter fun g =>
        decide (A.isDChain g ∧ W g 2 6 = 1 ∧ W g 2 2 = hBlk ∧ W g 2 12 = blk)).length : ℕ) : GoldilocksField)) := by
    push_cast; exact hsum0
  have hlt1 : ((List.finRange (2 ^ (m - 2))).filter fun g =>
      decide (A.isAuthRow g ∧ W g 0 3 = hBlk ∧ W g 0 4 = blk)).length < Goldilocks.order := by
    have hle := List.length_filter_le (l := List.finRange (2 ^ (m - 2)))
      (p := fun g => decide (A.isAuthRow g ∧ W g 0 3 = hBlk ∧ W g 0 4 = blk))
    rw [List.length_finRange] at hle
    have hpow : 2 ^ (m - 2) ≤ 2 ^ 25 := Nat.pow_le_pow_right (by decide) (by have := A.b2.hm_le; omega)
    unfold Goldilocks.order; omega
  have hlt2 : 8 * ((List.finRange (2 ^ (m - 2))).filter fun g =>
      decide (A.isDChain g ∧ W g 2 6 = 1 ∧ W g 2 2 = hBlk ∧ W g 2 12 = blk)).length < Goldilocks.order := by
    have hle := List.length_filter_le (l := List.finRange (2 ^ (m - 2)))
      (p := fun g => decide (A.isDChain g ∧ W g 2 6 = 1 ∧ W g 2 2 = hBlk ∧ W g 2 12 = blk))
    rw [List.length_finRange] at hle
    have hpow : 2 ^ (m - 2) ≤ 2 ^ 25 := Nat.pow_le_pow_right (by decide) (by have := A.b2.hm_le; omega)
    unfold Goldilocks.order; omega
  have hv := congrArg ZMod.val hcast
  rwa [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hv

/-- Helper: every `tagPubIo` bucket has exact count equality `traceBus (+1) = pubItems (-1)`. -/
theorem tagPubIo_count_eq (A : SharedAuthTrace m W rowItems pubItems pubIo targetBytes targetDigest K)
    (vals : List Goldilocks) (hlen : vals.length = 5) :
    (((List.finRange (2 ^ (m - 2))).flatMap rowItems).filter
        fun it => decide (it.1 = 1 ∧ it.2.1 = tagPubIo ∧ it.2.2 = vals)).length =
    (pubItems.filter fun it => decide (it.2.1 = tagPubIo ∧ it.2.2 = vals)).length := by
  have htrKind : ∀ it ∈ (List.finRange (2 ^ (m - 2))).flatMap rowItems,
      it.2.1 = tagPubIo → it.1 = 0 ∨ it.1 = 1 := by
    intro it hit htag
    rcases List.mem_flatMap.mp hit with ⟨g, _, hmem⟩
    by_cases hp : A.isDPub g
    · rw [A.hDPub g hp] at hmem; unfold dPubBusItems at hmem
      simp only [List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with (⟨_, _, rfl | rfl⟩ | ⟨_, _, rfl | rfl⟩) | (rfl | rfl)
      · exact Or.inr rfl
      · exact Or.inr rfl
      · exact Or.inr rfl
      · exact Or.inr rfl
      · exact Or.inr rfl
      · exact Or.inr rfl
    · exact A.hPubIoOther g hp it hmem htag
  have h0 := glBus_netFlowInt_eq_zero A.b2.hwt A.b2.hbal A.b2.bus_length_lt
    tagPubIo (by decide) vals hlen (fun it hit htag _ => by
      rcases List.mem_append.mp hit with h1 | h2
      · rcases htrKind it h1 htag with h0 | h1; exact Or.inl h0; exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (A.hPubIoItems.1 it h2 htag)))
  rw [glNetFlowInt_append] at h0
  have htrEq : glNetFlowInt ((List.finRange (2 ^ (m - 2))).flatMap rowItems) tagPubIo vals =
      (((List.finRange (2 ^ (m - 2))).flatMap rowItems).filter
        fun it => decide (it.1 = 1 ∧ it.2.1 = tagPubIo ∧ it.2.2 = vals)).length := by
    have haux : ∀ l : List GlBusItem,
        (∀ it ∈ l, it.2.1 = tagPubIo → it.1 = 0 ∨ it.1 = 1) →
        glNetFlowInt l tagPubIo vals =
          (l.filter fun it => decide (it.1 = 1 ∧ it.2.1 = tagPubIo ∧ it.2.2 = vals)).length := by
      intro l
      induction l with
      | nil => intro _; simp [glNetFlowInt]
      | cons a tl ih =>
        intro hall
        have iht := ih fun x hx => hall x (List.mem_cons_of_mem a hx)
        unfold glNetFlowInt at iht ⊢
        simp only [List.filter_cons]
        by_cases hm : a.2.1 = tagPubIo ∧ a.2.2 = vals
        · rcases hall a List.mem_cons_self hm.1 with ha0 | ha1
          · have hne : a.1 ≠ 1 := by rw [ha0]; decide
            have hnot1 : ¬ (a.1 = 1 ∧ a.2.1 = tagPubIo ∧ a.2.2 = vals) := fun h => hne h.1
            rw [decide_eq_true hm, decide_eq_false hnot1]
            simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons,
              ha0, glSignInt_zero, zero_add, iht]
          · have h1 : a.1 = 1 ∧ a.2.1 = tagPubIo ∧ a.2.2 = vals := ⟨ha1, hm.1, hm.2⟩
            rw [decide_eq_true hm, decide_eq_true h1]
            simp only [↓reduceIte, List.map_cons, List.sum_cons, ha1, glSignInt_one,
              List.length_cons, Nat.cast_add, Nat.cast_one, iht]; omega
        · have hnot : ¬ (a.1 = 1 ∧ a.2.1 = tagPubIo ∧ a.2.2 = vals) := fun h => hm ⟨h.2.1, h.2.2⟩
          rw [decide_eq_false hm, decide_eq_false hnot]
          simp only [Bool.false_eq_true, ↓reduceIte, iht]
    exact haux _ htrKind
  have hpubEq : glNetFlowInt pubItems tagPubIo vals =
      - ((pubItems.filter fun it => decide (it.2.1 = tagPubIo ∧ it.2.2 = vals)).length : ℤ) := by
    have haux : ∀ l : List GlBusItem,
        (∀ it ∈ l, it.2.1 = tagPubIo → it.1 = -1) →
        glNetFlowInt l tagPubIo vals =
          - ((l.filter fun it => decide (it.2.1 = tagPubIo ∧ it.2.2 = vals)).length : ℤ) := by
      intro l
      induction l with
      | nil => intro _; simp [glNetFlowInt]
      | cons a tl ih =>
        intro hall
        have iht := ih fun x hx => hall x (List.mem_cons_of_mem a hx)
        unfold glNetFlowInt at iht ⊢
        simp only [List.filter_cons]
        by_cases hm : a.2.1 = tagPubIo ∧ a.2.2 = vals
        · have ham1 := hall a List.mem_cons_self hm.1
          simp only [hm, and_self, decide_true, ↓reduceIte, List.map_cons, List.sum_cons,
            ham1, glSignInt_neg_one, List.length_cons, Nat.cast_add, Nat.cast_one, iht]; omega
        · simp only [hm, decide_false, Bool.false_eq_true, ↓reduceIte, iht]
    exact haux pubItems A.hPubIoItems.1
  rw [htrEq, hpubEq] at h0
  omega

/-- Helper: every `d_pub` row is pinned to `W gP 2 2 = K - 1` and `b2Table (W gP 2 1) = targetDigest`! -/
theorem dPub_row_pinned (A : SharedAuthTrace m W rowItems pubItems pubIo targetBytes targetDigest K)
    {gP : Fin (2 ^ (m - 2))} (hgP : A.isDPub gP) :
    W gP 2 2 = Goldilocks.ofNat (K - 1) ∧
    (∀ k : Fin 4,
      (W gP 0 ⟨4 * k.val, by omega⟩, W gP 0 ⟨4 * k.val + 1, by omega⟩,
       W gP 0 ⟨4 * k.val + 2, by omega⟩, W gP 0 ⟨4 * k.val + 3, by omega⟩) =
      digest64PairLimbs targetDigest k.val) ∧
    b2TableOfTrace W (W gP 2 1).toNat = targetDigest := by
  have hrowP := A.hDPub gP hgP
  have hmemPub : ∀ (vals : List Goldilocks), vals.length = 5 →
      (1, tagPubIo, vals) ∈ dPubBusItems (W gP) →
      (-1, tagPubIo, vals) ∈ pubItems := fun vals hlen hmem => by
    have htrMem : (1, tagPubIo, vals) ∈ (List.finRange (2 ^ (m - 2))).flatMap rowItems :=
      List.mem_flatMap.mpr ⟨gP, List.mem_finRange gP, hrowP ▸ hmem⟩
    have hpos : 0 < (((List.finRange (2 ^ (m - 2))).flatMap rowItems).filter
        fun it => decide (it.1 = 1 ∧ it.2.1 = tagPubIo ∧ it.2.2 = vals)).length :=
      List.length_pos_of_mem (List.mem_filter.mpr ⟨htrMem, decide_eq_true ⟨rfl, rfl, rfl⟩⟩)
    rw [A.tagPubIo_count_eq vals hlen] at hpos
    obtain ⟨it, hit⟩ := List.length_pos_iff_exists_mem.mp hpos
    rcases List.mem_filter.mp hit with ⟨hm, hd⟩
    obtain ⟨ht, hv⟩ := of_decide_eq_true hd
    have h1 := A.hPubIoItems.1 it hm ht
    cases it with | mk c rest => cases rest with | mk t vs =>
      dsimp only at h1 ht hv; subst h1; subst ht; subst hv; exact hm
  have hrom4 : Goldilocks.ofNat romIoBaseFixed + Goldilocks.ofNat 4 =
      Goldilocks.ofNat (romIoBaseFixed + 4) := toZMod_injective (by
    rw [Goldilocks.toZMod_add, toZMod_ofNat, toZMod_ofNat, toZMod_ofNat, Nat.cast_add])
  have hromK : ∀ k : Fin 4, Goldilocks.ofNat romIoBaseFixed + Goldilocks.ofNat k.val =
      Goldilocks.ofNat (romIoBaseFixed + k.val) := fun k => toZMod_injective (by
    rw [Goldilocks.toZMod_add, toZMod_ofNat, toZMod_ofNat, toZMod_ofNat, Nat.cast_add])
  have hblkLast : W gP 2 2 = Goldilocks.ofNat (K - 1) := by
    have hm := hmemPub [Goldilocks.ofNat (romIoBaseFixed + 4), W gP 2 2, 0, 0, 0] rfl (by
      unfold dPubBusItems; dsimp only; rw [hrom4]
      exact List.mem_append_right _ List.mem_cons_self)
    have hf : (-1, tagPubIo, [Goldilocks.ofNat (romIoBaseFixed + 4), W gP 2 2, 0, 0, 0]) ∈
        pubItems.filter (fun it => decide (it.2.1 = tagPubIo ∧ it.2.2.head? = some (Goldilocks.ofNat (romIoBaseFixed + 4)))) :=
      List.mem_filter.mpr ⟨hm, decide_eq_true ⟨rfl, rfl⟩⟩
    rw [A.hPubIoItems.2.2.1] at hf
    simp only [List.mem_singleton, Prod.mk.injEq] at hf
    rcases List.cons.inj hf.2.2 with ⟨_, hrest⟩
    exact (List.cons.inj hrest).1
  have hpair : ∀ k : Fin 4,
      (W gP 0 ⟨4 * k.val, by omega⟩, W gP 0 ⟨4 * k.val + 1, by omega⟩,
       W gP 0 ⟨4 * k.val + 2, by omega⟩, W gP 0 ⟨4 * k.val + 3, by omega⟩) =
      digest64PairLimbs targetDigest k.val := fun k => by
    have hmemK : (1, tagPubIo, [Goldilocks.ofNat (romIoBaseFixed + k.val),
        W gP 0 ⟨4 * k.val, by omega⟩, W gP 0 ⟨4 * k.val + 1, by omega⟩,
        W gP 0 ⟨4 * k.val + 2, by omega⟩, W gP 0 ⟨4 * k.val + 3, by omega⟩]) ∈ dPubBusItems (W gP) := by
      unfold dPubBusItems
      refine List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.mpr
        ⟨⟨k.val / 2, by omega⟩, List.mem_finRange _, ?_⟩))
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      by_cases hp : k.val % 2 = 0
      · left
        have h2 : 2 * (k.val / 2) = k.val := by omega
        simp only [h2, hromK k]
      · right
        have h2 : 2 * (k.val / 2) + 1 = k.val := by omega
        simp only [h2, hromK k]
    have hm := hmemPub _ rfl hmemK
    have hf : (-1, tagPubIo, [Goldilocks.ofNat (romIoBaseFixed + k.val),
        W gP 0 ⟨4 * k.val, by omega⟩, W gP 0 ⟨4 * k.val + 1, by omega⟩,
        W gP 0 ⟨4 * k.val + 2, by omega⟩, W gP 0 ⟨4 * k.val + 3, by omega⟩]) ∈
        pubItems.filter (fun it => decide (it.2.1 = tagPubIo ∧ it.2.2.head? = some (Goldilocks.ofNat (romIoBaseFixed + k.val)))) :=
      List.mem_filter.mpr ⟨hm, decide_eq_true ⟨rfl, rfl⟩⟩
    have hfk := A.hPubIoItems.2.1 k
    dsimp only at hfk
    rw [hfk] at hf
    simp only [List.mem_singleton, Prod.mk.injEq] at hf
    rcases List.cons.inj hf.2.2 with ⟨_, hrest⟩
    rcases List.cons.inj hrest with ⟨e0, hrest⟩
    rcases List.cons.inj hrest with ⟨e1, hrest⟩
    rcases List.cons.inj hrest with ⟨e2, hrest⟩
    rcases List.cons.inj hrest with ⟨e3, _⟩
    exact Prod.ext e0 (Prod.ext e1 (Prod.ext e2 e3))
  have hdig : b2TableOfTrace W (W gP 2 1).toNat = targetDigest := by
    apply digest64_ext_of_laneLimbs
    intro l
    have hOut := (A.b2.tagB2Out_sound (h := W gP 2 1) (l := Goldilocks.ofNat l.val)
      (lo0 := W gP 0 ⟨2 * l.val, by omega⟩) (hi0 := W gP 0 ⟨2 * l.val + 1, by omega⟩)
      (lo4 := W gP 0 ⟨2 * (4 + l.val), by omega⟩) (hi4 := W gP 0 ⟨2 * (4 + l.val) + 1, by omega⟩)
      (List.mem_flatMap.mpr
      ⟨gP, List.mem_finRange gP, by
        rw [hrowP]; unfold dPubBusItems; dsimp only
        refine List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr
          ⟨⟨l.val / 2, by omega⟩, List.mem_finRange _, ?_⟩))
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        by_cases hp : l.val % 2 = 0
        · left; have h2 : 2 * (l.val / 2) = l.val := by omega
          simp only [h2]
        · right; have h2 : 2 * (l.val / 2) + 1 = l.val := by omega
          simp only [h2]⟩)).2.2.2.2.2.2.2
    rw [gl_ofNat_toNat_eq_of_lt (by have := l.isLt; unfold Goldilocks.order; omega)] at hOut
    rw [hOut]
    have hp0 := hpair ⟨0, by decide⟩; have hp1 := hpair ⟨1, by decide⟩
    have hp2 := hpair ⟨2, by decide⟩; have hp3 := hpair ⟨3, by decide⟩
    unfold digest64PairLimbs at hp0 hp1 hp2 hp3
    unfold digest64LaneLimbs
    unfold digest64Words at hp0 hp1 hp2 hp3 ⊢
    change (W gP 0 0, W gP 0 1, W gP 0 2, W gP 0 3) =
      (Goldilocks.ofNat (targetDigest.w0.toNat % 2 ^ 32), Goldilocks.ofNat (targetDigest.w0.toNat / 2 ^ 32),
       Goldilocks.ofNat (targetDigest.w1.toNat % 2 ^ 32), Goldilocks.ofNat (targetDigest.w1.toNat / 2 ^ 32)) at hp0
    change (W gP 0 4, W gP 0 5, W gP 0 6, W gP 0 7) =
      (Goldilocks.ofNat (targetDigest.w2.toNat % 2 ^ 32), Goldilocks.ofNat (targetDigest.w2.toNat / 2 ^ 32),
       Goldilocks.ofNat (targetDigest.w3.toNat % 2 ^ 32), Goldilocks.ofNat (targetDigest.w3.toNat / 2 ^ 32)) at hp1
    change (W gP 0 8, W gP 0 9, W gP 0 10, W gP 0 11) =
      (Goldilocks.ofNat (targetDigest.w4.toNat % 2 ^ 32), Goldilocks.ofNat (targetDigest.w4.toNat / 2 ^ 32),
       Goldilocks.ofNat (targetDigest.w5.toNat % 2 ^ 32), Goldilocks.ofNat (targetDigest.w5.toNat / 2 ^ 32)) at hp2
    change (W gP 0 12, W gP 0 13, W gP 0 14, W gP 0 15) =
      (Goldilocks.ofNat (targetDigest.w6.toNat % 2 ^ 32), Goldilocks.ofNat (targetDigest.w6.toNat / 2 ^ 32),
       Goldilocks.ofNat (targetDigest.w7.toNat % 2 ^ 32), Goldilocks.ofNat (targetDigest.w7.toNat / 2 ^ 32)) at hp3
    simp only [Prod.mk.injEq] at hp0 hp1 hp2 hp3
    fin_cases l
    · change (W gP 0 0, W gP 0 1, W gP 0 8, W gP 0 9) =
        (Goldilocks.ofNat (targetDigest.w0.toNat % 2 ^ 32), Goldilocks.ofNat (targetDigest.w0.toNat / 2 ^ 32),
         Goldilocks.ofNat (targetDigest.w4.toNat % 2 ^ 32), Goldilocks.ofNat (targetDigest.w4.toNat / 2 ^ 32))
      simp only [Prod.mk.injEq]; exact ⟨hp0.1, hp0.2.1, hp2.1, hp2.2.1⟩
    · change (W gP 0 2, W gP 0 3, W gP 0 10, W gP 0 11) =
        (Goldilocks.ofNat (targetDigest.w1.toNat % 2 ^ 32), Goldilocks.ofNat (targetDigest.w1.toNat / 2 ^ 32),
         Goldilocks.ofNat (targetDigest.w5.toNat % 2 ^ 32), Goldilocks.ofNat (targetDigest.w5.toNat / 2 ^ 32))
      simp only [Prod.mk.injEq]; exact ⟨hp0.2.2.1, hp0.2.2.2, hp2.2.2.1, hp2.2.2.2⟩
    · change (W gP 0 4, W gP 0 5, W gP 0 12, W gP 0 13) =
        (Goldilocks.ofNat (targetDigest.w2.toNat % 2 ^ 32), Goldilocks.ofNat (targetDigest.w2.toNat / 2 ^ 32),
         Goldilocks.ofNat (targetDigest.w6.toNat % 2 ^ 32), Goldilocks.ofNat (targetDigest.w6.toNat / 2 ^ 32))
      simp only [Prod.mk.injEq]; exact ⟨hp1.1, hp1.2.1, hp3.1, hp3.2.1⟩
    · change (W gP 0 6, W gP 0 7, W gP 0 14, W gP 0 15) =
        (Goldilocks.ofNat (targetDigest.w3.toNat % 2 ^ 32), Goldilocks.ofNat (targetDigest.w3.toNat / 2 ^ 32),
         Goldilocks.ofNat (targetDigest.w7.toNat % 2 ^ 32), Goldilocks.ofNat (targetDigest.w7.toNat / 2 ^ 32))
      simp only [Prod.mk.injEq]; exact ⟨hp1.2.2.1, hp1.2.2.2, hp3.2.2.1, hp3.2.2.2⟩
  exact ⟨hblkLast, hpair, hdig⟩

/-- Helper: `TAG_ROM_HASH_CHAIN` step lemmas (`f0 = 0` → successor `d_chain`; `f0 = 1` → `d_pub`;
`isFirst = 0` → predecessor `d_chain`). -/
private theorem romHashChain_pos_of_neg
    (A : SharedAuthTrace m W rowItems pubItems pubIo targetBytes targetDigest K)
    {hCur blk f0 : Goldilocks}
    (hneg : (-1, tagRomHashChain, [hCur, blk, f0]) ∈ (List.finRange (2 ^ (m - 2))).flatMap rowItems) :
    (f0 = 0 → ∃ g' : Fin (2 ^ (m - 2)), A.isDChain g' ∧ W g' 2 6 = 1 ∧ W g' 2 4 = 0 ∧
      W g' 2 3 = hCur ∧ W g' 2 12 = blk + 1) ∧
    (f0 = 1 → ∃ gP : Fin (2 ^ (m - 2)), A.isDPub gP ∧ W gP 2 1 = hCur ∧ W gP 2 2 = blk) := by
  have hunit : ∀ it ∈ ((List.finRange (2 ^ (m - 2))).flatMap rowItems ++ pubItems),
      it.2.1 = tagRomHashChain → it.2.2 = [hCur, blk, f0] → it.1 = 0 ∨ it.1 = 1 ∨ it.1 = -1 := by
    intro it hit htag _
    rcases List.mem_append.mp hit with h1 | h2
    · rcases List.mem_flatMap.mp h1 with ⟨g, _, hm⟩
      by_cases hc : A.isDChain g
      · rw [(A.hDChain g hc).1] at hm; unfold dChainBusItems at hm
        simp only [List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hm
        have hfl := A.dChain_romBlk_flags hc
        rcases hm with ((((⟨_, _, rfl | rfl⟩ | ⟨_, _, rfl | rfl⟩) | (rfl | rfl | rfl)) | ⟨_, _, rfl | rfl⟩) | ⟨_, _, rfl⟩) | (rfl | rfl | rfl)
        all_goals try (dsimp only at htag; exact absurd htag (by decide))
        · rcases hfl.2.2.2.1 with h6 | h6
          · exact Or.inl (by dsimp only; rw [h6]; decide)
          · exact Or.inr (Or.inr (by dsimp only; rw [h6]))
        · rcases hfl.2.2.2.1 with h6 | h6
          · have h14 := hfl.2.2.2.2.2.2.2 h6
            exact Or.inl (by dsimp only; rw [h6, h14]; decide)
          · rcases hfl.2.2.2.2.2.2.1 with h14 | h14
            · exact Or.inr (Or.inl (by dsimp only; rw [h6, h14]; decide))
            · exact Or.inl (by dsimp only; rw [h6, h14]; decide)
      · by_cases hp : A.isDPub g
        · rw [A.hDPub g hp] at hm; unfold dPubBusItems at hm
          simp only [List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with (⟨_, _, rfl | rfl⟩ | ⟨_, _, rfl | rfl⟩) | (rfl | rfl)
          · dsimp only at htag; exact absurd htag (by decide)
          · dsimp only at htag; exact absurd htag (by decide)
          · dsimp only at htag; exact absurd htag (by decide)
          · dsimp only at htag; exact absurd htag (by decide)
          · dsimp only at htag; exact absurd htag (by decide)
          · exact Or.inr (Or.inl rfl)
        · have hf : it ∈ (rowItems g).filter (fun i => decide (i.2.1 = tagRomHashChain)) :=
            List.mem_filter.mpr ⟨hm, decide_eq_true htag⟩
          rw [A.hRomHashOther g hc hp] at hf; cases hf
    · exact absurd htag (A.hPubNoRomHash it h2)
  have h0 := glBus_netFlowInt_eq_zero A.b2.hwt A.b2.hbal A.b2.bus_length_lt
    tagRomHashChain (by decide) [hCur, blk, f0] rfl hunit
  have hexPos : ∃ g : Fin (2 ^ (m - 2)), (1, tagRomHashChain, [hCur, blk, f0]) ∈ rowItems g := by
    by_contra hnone
    push Not at hnone
    have hle : ∀ l : List GlBusItem,
        (∀ it ∈ l, it.2.1 = tagRomHashChain → it.2.2 = [hCur, blk, f0] → it.1 ≠ 1) →
        (∀ it ∈ l, it.2.1 = tagRomHashChain → it.2.2 = [hCur, blk, f0] → it.1 = 0 ∨ it.1 = 1 ∨ it.1 = -1) →
        glNetFlowInt l tagRomHashChain [hCur, blk, f0] ≤ 0 ∧
        ((-1, tagRomHashChain, [hCur, blk, f0]) ∈ l → glNetFlowInt l tagRomHashChain [hCur, blk, f0] ≤ -1) := by
      intro l
      induction l with
      | nil => intro _ _; exact ⟨by simp [glNetFlowInt], fun h => by cases h⟩
      | cons a tl ih =>
        intro hno1 hall
        have iht := ih (fun x hx => hno1 x (List.mem_cons_of_mem a hx))
          (fun x hx => hall x (List.mem_cons_of_mem a hx))
        have hstep : glNetFlowInt (a :: tl) tagRomHashChain [hCur, blk, f0] =
            (if a.2.1 = tagRomHashChain ∧ a.2.2 = [hCur, blk, f0] then glSignInt a.1 else 0) +
            glNetFlowInt tl tagRomHashChain [hCur, blk, f0] := by
          unfold glNetFlowInt; simp only [List.filter_cons]
          by_cases hm : a.2.1 = tagRomHashChain ∧ a.2.2 = [hCur, blk, f0] <;> simp [hm]
        rw [hstep]
        by_cases hm : a.2.1 = tagRomHashChain ∧ a.2.2 = [hCur, blk, f0]
        · rcases hall a List.mem_cons_self hm.1 hm.2 with ha0 | ha1 | ham1
          · refine ⟨by simp [hm, ha0, glSignInt_zero]; omega, fun hmem => ?_⟩
            rcases List.mem_cons.mp hmem with rfl | htl
            · dsimp only at ha0; exact absurd ha0 (by decide)
            · simp [hm, ha0, glSignInt_zero]; have := iht.2 htl; omega
          · exact absurd ha1 (hno1 a List.mem_cons_self hm.1 hm.2)
          · refine ⟨by simp [hm, ham1, glSignInt_neg_one]; omega, fun _ => ?_⟩
            simp [hm, ham1, glSignInt_neg_one]; omega
        · refine ⟨by simp [hm]; exact iht.1, fun hmem => ?_⟩
          rcases List.mem_cons.mp hmem with rfl | htl
          · exact absurd ⟨rfl, rfl⟩ hm
          · simp [hm]; exact iht.2 htl
    have hlt0 := (hle _ (fun it hit htag hvals => by
      rcases List.mem_append.mp hit with h1 | h2
      · rcases List.mem_flatMap.mp h1 with ⟨g, _, hm⟩
        intro h1eq; cases it with | mk c rest => cases rest with | mk t vs =>
          dsimp only at h1eq htag hvals; subst h1eq; subst htag; subst hvals
          exact hnone g hm
      · exact absurd htag (A.hPubNoRomHash it h2)) hunit).2 (List.mem_append_left _ hneg)
    omega
  obtain ⟨g, hmem⟩ := hexPos
  have hcase : (A.isDChain g ∧ W g 2 6 = 1 ∧ W g 2 4 = 0 ∧ W g 2 3 = hCur ∧ W g 2 12 - 1 = blk ∧ f0 = 0) ∨
      (A.isDPub g ∧ W g 2 1 = hCur ∧ W g 2 2 = blk ∧ f0 = 1) := by
    by_cases hc : A.isDChain g
    · rw [(A.hDChain g hc).1] at hmem; unfold dChainBusItems at hmem
      simp only [List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hmem
      have hfl := A.dChain_romBlk_flags hc
      rcases hmem with ((((⟨_, _, h | h⟩ | ⟨_, _, h | h⟩) | (h | h | h)) | ⟨_, _, h | h⟩) | ⟨_, _, h⟩) | (h | h | h)
      all_goals try (have htag := congrArg (fun x : GlBusItem => x.2.1) h; dsimp only at htag; exact absurd htag (by decide))
      · have hm1 := congrArg Prod.fst h; dsimp only at hm1
        rcases hfl.2.2.2.1 with h6 | h6 <;> (rw [h6] at hm1; exact absurd hm1 (by decide))
      · have hm1 := congrArg Prod.fst h; have hvs := congrArg (fun x : GlBusItem => x.2.2) h
        dsimp only at hm1 hvs
        rcases List.cons.inj hvs with ⟨e1, hvs⟩
        rcases List.cons.inj hvs with ⟨e2, hvs⟩
        rcases List.cons.inj hvs with ⟨e3, _⟩
        have h61 : W g 2 6 = 1 := by
          rcases hfl.2.2.2.1 with h6 | h6
          · have h14 := hfl.2.2.2.2.2.2.2 h6; rw [h6, h14] at hm1; exact absurd hm1 (by decide)
          · exact h6
        have h14_0 : W g 2 14 = 0 := by
          rcases hfl.2.2.2.2.2.2.1 with h14 | h14
          · exact h14
          · rw [h61, h14] at hm1; exact absurd hm1 (by decide)
        obtain ⟨_, selDc, hsDc, hres⟩ := A.hDChain g hc
        have h14eq4 := (dChainResidualsWith_rom_blk_sound (W g) hsDc hres h61).2.2.2.2.2.1
        exact Or.inl ⟨hc, h61, h14eq4 ▸ h14_0, e1.symm, e2.symm, e3⟩
    · by_cases hp : A.isDPub g
      · rw [A.hDPub g hp] at hmem; unfold dPubBusItems at hmem
        simp only [List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with (⟨_, _, h | h⟩ | ⟨_, _, h | h⟩) | (h | h)
        all_goals try (have htag := congrArg (fun x : GlBusItem => x.2.1) h; dsimp only at htag; exact absurd htag (by decide))
        have hvs := congrArg (fun x : GlBusItem => x.2.2) h; dsimp only at hvs
        rcases List.cons.inj hvs with ⟨e1, hvs⟩
        rcases List.cons.inj hvs with ⟨e2, hvs⟩
        rcases List.cons.inj hvs with ⟨e3, _⟩
        exact Or.inr ⟨hp, e1.symm, e2.symm, e3⟩
      · have hf : (1, tagRomHashChain, [hCur, blk, f0]) ∈ (rowItems g).filter (fun i => decide (i.2.1 = tagRomHashChain)) :=
          List.mem_filter.mpr ⟨hmem, decide_eq_true rfl⟩
        rw [A.hRomHashOther g hc hp] at hf; cases hf
  constructor
  · intro hf0
    rcases hcase with ⟨hc, h61, h40, eh, eb, _⟩ | ⟨_, _, _, h1⟩
    · refine ⟨g, hc, h61, h40, eh, toZMod_injective ?_⟩
      have hz := congrArg Goldilocks.toZMod eb
      rw [Goldilocks.toZMod_sub, Goldilocks.toZMod_one] at hz
      rw [Goldilocks.toZMod_add, Goldilocks.toZMod_one]; linear_combination hz
    · rw [hf0] at h1; exact absurd h1 (by decide)
  · intro hf1
    rcases hcase with ⟨_, _, _, _, _, h0⟩ | ⟨hp, eh, eb, _⟩
    · rw [hf1] at h0; exact absurd h0 (by decide)
    · exact ⟨g, hp, eh, eb⟩

private theorem romHashChain_neg_of_pos0
    (A : SharedAuthTrace m W rowItems pubItems pubIo targetBytes targetDigest K)
    {hPrev blkPrev : Goldilocks}
    (hpos : (1, tagRomHashChain, [hPrev, blkPrev, 0]) ∈ (List.finRange (2 ^ (m - 2))).flatMap rowItems) :
    ∃ g' : Fin (2 ^ (m - 2)), A.isDChain g' ∧ W g' 2 6 = 1 ∧ W g' 2 1 = 0 ∧
      W g' 2 2 = hPrev ∧ W g' 2 12 = blkPrev := by
  have hunit : ∀ it ∈ ((List.finRange (2 ^ (m - 2))).flatMap rowItems ++ pubItems),
      it.2.1 = tagRomHashChain → it.2.2 = [hPrev, blkPrev, 0] → it.1 = 0 ∨ it.1 = 1 ∨ it.1 = -1 := by
    intro it hit htag _
    rcases List.mem_append.mp hit with h1 | h2
    · rcases List.mem_flatMap.mp h1 with ⟨g, _, hm⟩
      by_cases hc : A.isDChain g
      · rw [(A.hDChain g hc).1] at hm; unfold dChainBusItems at hm
        simp only [List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hm
        have hfl := A.dChain_romBlk_flags hc
        rcases hm with ((((⟨_, _, rfl | rfl⟩ | ⟨_, _, rfl | rfl⟩) | (rfl | rfl | rfl)) | ⟨_, _, rfl | rfl⟩) | ⟨_, _, rfl⟩) | (rfl | rfl | rfl)
        all_goals try (dsimp only at htag; exact absurd htag (by decide))
        · rcases hfl.2.2.2.1 with h6 | h6
          · exact Or.inl (by dsimp only; rw [h6]; decide)
          · exact Or.inr (Or.inr (by dsimp only; rw [h6]))
        · rcases hfl.2.2.2.1 with h6 | h6
          · have h14 := hfl.2.2.2.2.2.2.2 h6
            exact Or.inl (by dsimp only; rw [h6, h14]; decide)
          · rcases hfl.2.2.2.2.2.2.1 with h14 | h14
            · exact Or.inr (Or.inl (by dsimp only; rw [h6, h14]; decide))
            · exact Or.inl (by dsimp only; rw [h6, h14]; decide)
      · by_cases hp : A.isDPub g
        · rw [A.hDPub g hp] at hm; unfold dPubBusItems at hm
          simp only [List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with (⟨_, _, rfl | rfl⟩ | ⟨_, _, rfl | rfl⟩) | (rfl | rfl)
          · dsimp only at htag; exact absurd htag (by decide)
          · dsimp only at htag; exact absurd htag (by decide)
          · dsimp only at htag; exact absurd htag (by decide)
          · dsimp only at htag; exact absurd htag (by decide)
          · dsimp only at htag; exact absurd htag (by decide)
          · exact Or.inr (Or.inl rfl)
        · have hf : it ∈ (rowItems g).filter (fun i => decide (i.2.1 = tagRomHashChain)) :=
            List.mem_filter.mpr ⟨hm, decide_eq_true htag⟩
          rw [A.hRomHashOther g hc hp] at hf; cases hf
    · exact absurd htag (A.hPubNoRomHash it h2)
  have h0 := glBus_netFlowInt_eq_zero A.b2.hwt A.b2.hbal A.b2.bus_length_lt
    tagRomHashChain (by decide) [hPrev, blkPrev, 0] rfl hunit
  have hexNeg : ∃ g : Fin (2 ^ (m - 2)), (-1, tagRomHashChain, [hPrev, blkPrev, 0]) ∈ rowItems g := by
    by_contra hnone
    push Not at hnone
    have hge : ∀ l : List GlBusItem,
        (∀ it ∈ l, it.2.1 = tagRomHashChain → it.2.2 = [hPrev, blkPrev, 0] → it.1 ≠ -1) →
        (∀ it ∈ l, it.2.1 = tagRomHashChain → it.2.2 = [hPrev, blkPrev, 0] → it.1 = 0 ∨ it.1 = 1 ∨ it.1 = -1) →
        0 ≤ glNetFlowInt l tagRomHashChain [hPrev, blkPrev, 0] ∧
        ((1, tagRomHashChain, [hPrev, blkPrev, 0]) ∈ l → 1 ≤ glNetFlowInt l tagRomHashChain [hPrev, blkPrev, 0]) := by
      intro l
      induction l with
      | nil => intro _ _; exact ⟨by simp [glNetFlowInt], fun h => by cases h⟩
      | cons a tl ih =>
        intro hnom1 hall
        have iht := ih (fun x hx => hnom1 x (List.mem_cons_of_mem a hx))
          (fun x hx => hall x (List.mem_cons_of_mem a hx))
        have hstep : glNetFlowInt (a :: tl) tagRomHashChain [hPrev, blkPrev, 0] =
            (if a.2.1 = tagRomHashChain ∧ a.2.2 = [hPrev, blkPrev, 0] then glSignInt a.1 else 0) +
            glNetFlowInt tl tagRomHashChain [hPrev, blkPrev, 0] := by
          unfold glNetFlowInt; simp only [List.filter_cons]
          by_cases hm : a.2.1 = tagRomHashChain ∧ a.2.2 = [hPrev, blkPrev, 0] <;> simp [hm]
        rw [hstep]
        by_cases hm : a.2.1 = tagRomHashChain ∧ a.2.2 = [hPrev, blkPrev, 0]
        · rcases hall a List.mem_cons_self hm.1 hm.2 with ha0 | ha1 | ham1
          · refine ⟨by simp [hm, ha0, glSignInt_zero]; omega, fun hmem => ?_⟩
            rcases List.mem_cons.mp hmem with rfl | htl
            · dsimp only at ha0; exact absurd ha0 (by decide)
            · simp [hm, ha0, glSignInt_zero]; have := iht.2 htl; omega
          · refine ⟨by simp [hm, ha1, glSignInt_one]; omega, fun _ => ?_⟩
            simp [hm, ha1, glSignInt_one]; omega
          · exact absurd ham1 (hnom1 a List.mem_cons_self hm.1 hm.2)
        · refine ⟨by simp [hm]; exact iht.1, fun hmem => ?_⟩
          rcases List.mem_cons.mp hmem with rfl | htl
          · exact absurd ⟨rfl, rfl⟩ hm
          · simp [hm]; exact iht.2 htl
    have hgt0 := (hge _ (fun it hit htag hvals => by
      rcases List.mem_append.mp hit with h1 | h2
      · rcases List.mem_flatMap.mp h1 with ⟨g, _, hm⟩
        intro hm1; cases it with | mk c rest => cases rest with | mk t vs =>
          dsimp only at hm1 htag hvals; subst hm1; subst htag; subst hvals
          exact hnone g hm
      · exact absurd htag (A.hPubNoRomHash it h2)) hunit).2 (List.mem_append_left _ hpos)
    omega
  obtain ⟨g, hmem⟩ := hexNeg
  by_cases hc : A.isDChain g
  · rw [(A.hDChain g hc).1] at hmem; unfold dChainBusItems at hmem
    simp only [List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hmem
    have hfl := A.dChain_romBlk_flags hc
    rcases hmem with ((((⟨_, _, h | h⟩ | ⟨_, _, h | h⟩) | (h | h | h)) | ⟨_, _, h | h⟩) | ⟨_, _, h⟩) | (h | h | h)
    all_goals try (have htag := congrArg (fun x : GlBusItem => x.2.1) h; dsimp only at htag; exact absurd htag (by decide))
    · have hm1 := congrArg Prod.fst h; have hvs := congrArg (fun x : GlBusItem => x.2.2) h
      dsimp only at hm1 hvs
      rcases List.cons.inj hvs with ⟨e1, hvs⟩
      rcases List.cons.inj hvs with ⟨e2, hvs⟩
      rcases List.cons.inj hvs with ⟨e3, _⟩
      have h61 : W g 2 6 = 1 := by
        rcases hfl.2.2.2.1 with h6 | h6
        · rw [h6] at hm1; exact absurd hm1 (by decide)
        · exact h6
      exact ⟨g, hc, h61, e3.symm, e1.symm, e2.symm⟩
    · have hm1 := congrArg Prod.fst h; dsimp only at hm1
      rcases hfl.2.2.2.1 with h6 | h6
      · have h14 := hfl.2.2.2.2.2.2.2 h6; rw [h6, h14] at hm1; exact absurd hm1 (by decide)
      · rcases hfl.2.2.2.2.2.2.1 with h14 | h14 <;> (rw [h6, h14] at hm1; exact absurd hm1 (by decide))
  · by_cases hp : A.isDPub g
    · rw [A.hDPub g hp] at hmem; unfold dPubBusItems at hmem
      simp only [List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with (⟨_, _, h | h⟩ | ⟨_, _, h | h⟩) | (h | h)
      all_goals try (have htag := congrArg (fun x : GlBusItem => x.2.1) h; dsimp only at htag; exact absurd htag (by decide))
      have hm1 := congrArg Prod.fst h; dsimp only at hm1; exact absurd hm1 (by decide)
    · have hf : (-1, tagRomHashChain, [hPrev, blkPrev, 0]) ∈ (rowItems g).filter (fun i => decide (i.2.1 = tagRomHashChain)) :=
        List.mem_filter.mpr ⟨hmem, decide_eq_true rfl⟩
      rw [A.hRomHashOther g hc hp] at hf; cases hf

/-- **Step 2 & Step 3 (Zero Mod-`p` Cycles + Exact `blk < K`):**
Every `d_chain(isRomBlk = 1)` row has `(W g 2 12).toNat < K`, and there exists a `d_pub` row! -/
theorem dChain_romBlk_lt_K (A : SharedAuthTrace m W rowItems pubItems pubIo targetBytes targetDigest K)
    {g0 : Fin (2 ^ (m - 2))} (hg0 : A.isDChain g0) (h60 : W g0 2 6 = 1) :
    (W g0 2 12).toNat < K ∧ ∃ gP : Fin (2 ^ (m - 2)), A.isDPub gP := by
  classical
  -- Step 2: Follow `f0 = 0` forward; by Pigeonhole on `Fin (2^(m-2))`, must hit `f0 = 1` in `d ≤ 2^(m-2)` steps!
  have hStep : ∀ g : Fin (2 ^ (m - 2)), A.isDChain g → W g 2 6 = 1 → W g 2 1 = 0 →
      ∃ g' : Fin (2 ^ (m - 2)), A.isDChain g' ∧ W g' 2 6 = 1 ∧ W g' 2 12 = W g 2 12 + 1 := by
    intro g hc h6 hf0
    have hneg : (-1, tagRomHashChain, [W g 2 2, W g 2 12, 0]) ∈ (List.finRange (2 ^ (m - 2))).flatMap rowItems :=
      List.mem_flatMap.mpr ⟨g, List.mem_finRange g, by
        rw [(A.hDChain g hc).1]; unfold dChainBusItems; dsimp only; rw [h6, hf0]
        exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))))⟩
    obtain ⟨g', hc', h6', _, _, hb'⟩ := (A.romHashChain_pos_of_neg hneg).1 rfl
    exact ⟨g', hc', h6', hb'⟩
  -- Build a sequence `seq k` staying in `isDChain ∧ isRomBlk = 1`; if it hits `f0 = 1`, hold it.
  let stepFn : Fin (2 ^ (m - 2)) → Fin (2 ^ (m - 2)) := fun g =>
    if h : A.isDChain g ∧ W g 2 6 = 1 ∧ W g 2 1 = 0 then
      Classical.choose (hStep g h.1 h.2.1 h.2.2)
    else g
  let seq : ℕ → Fin (2 ^ (m - 2)) := fun k => Nat.rec g0 (fun _ acc => stepFn acc) k
  have hSeqInv : ∀ k, A.isDChain (seq k) ∧ W (seq k) 2 6 = 1 := fun k => by
    induction k with
    | zero => exact ⟨hg0, h60⟩
    | succ k ih =>
      change A.isDChain (stepFn (seq k)) ∧ W (stepFn (seq k)) 2 6 = 1
      dsimp only [stepFn]
      split_ifs with h
      · have hs := Classical.choose_spec (hStep (seq k) h.1 h.2.1 h.2.2)
        exact ⟨hs.1, hs.2.1⟩
      · exact ih
  have hexHit : ∃ d ≤ 2 ^ (m - 2),
      W (seq d) 2 1 = 1 ∧ W (seq d) 2 12 = W g0 2 12 + Goldilocks.ofNat d := by
    by_contra hno
    have hall0 : ∀ k ≤ 2 ^ (m - 2), W (seq k) 2 1 = 0 ∧
        W (seq k) 2 12 = W g0 2 12 + Goldilocks.ofNat k := by
      intro k
      induction k with
      | zero =>
        intro _
        have hfl1 := (A.dChain_romBlk_flags hg0).1
        have h0eq : W g0 2 12 = W g0 2 12 + Goldilocks.ofNat 0 := toZMod_injective (by
          rw [Goldilocks.toZMod_add, toZMod_ofNat, Nat.cast_zero, add_zero])
        rcases hfl1 with h0 | h1
        · exact ⟨h0, h0eq⟩
        · exfalso; exact hno ⟨0, Nat.zero_le _, h1, h0eq⟩
      | succ k ih =>
        intro hk
        have ihk := ih (by omega)
        have hInv := hSeqInv k
        have hcond : A.isDChain (seq k) ∧ W (seq k) 2 6 = 1 ∧ W (seq k) 2 1 = 0 :=
          ⟨hInv.1, hInv.2, ihk.1⟩
        have hnext : seq (k + 1) = Classical.choose (hStep (seq k) hcond.1 hcond.2.1 hcond.2.2) := by
          change stepFn (seq k) = _; simp [stepFn, hcond]
        have hs := Classical.choose_spec (hStep (seq k) hcond.1 hcond.2.1 hcond.2.2)
        have hblk : W (seq (k + 1)) 2 12 = W g0 2 12 + Goldilocks.ofNat (k + 1) := by
          rw [hnext, hs.2.2, ihk.2]
          apply toZMod_injective
          rw [Goldilocks.toZMod_add, Goldilocks.toZMod_add, Goldilocks.toZMod_add,
              Goldilocks.toZMod_one, toZMod_ofNat, toZMod_ofNat, Nat.cast_add, Nat.cast_one]
          ring
        have hfl1 := (A.dChain_romBlk_flags (hSeqInv (k + 1)).1).1
        rcases hfl1 with h0 | h1
        · exact ⟨h0, hblk⟩
        · exfalso; exact hno ⟨k + 1, hk, h1, hblk⟩
    -- Pigeonhole on `Fin (2^(m-2) + 1) → Fin (2^(m-2))`!
    obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (f := fun t : Fin (2 ^ (m - 2) + 1) => seq t.val) (by simp)
    wlog hlt : i.val < j.val generalizing i j
    · exact this j i hij.symm heq.symm (by have := Fin.val_ne_of_ne hij; omega)
    have hi := (hall0 i.val (by omega)).2
    have hj := (hall0 j.val (by omega)).2
    rw [heq] at hi
    have hdiff0 : Goldilocks.ofNat (j.val - i.val) = Goldilocks.ofNat 0 := by
      apply toZMod_injective
      have hz := congrArg Goldilocks.toZMod (hi.symm.trans hj)
      rw [Goldilocks.toZMod_add, Goldilocks.toZMod_add, toZMod_ofNat, toZMod_ofNat] at hz
      rw [toZMod_ofNat, toZMod_ofNat, Nat.cast_zero, Nat.cast_sub (by omega)]
      linear_combination -hz
    have hdLt : j.val - i.val < Goldilocks.order := by
      have hpow : 2 ^ (m - 2) ≤ 2 ^ 25 := Nat.pow_le_pow_right (by decide) (by have := A.b2.hm_le; omega)
      unfold Goldilocks.order; omega
    have h0 := gl_ofNat_inj_of_lt hdLt (by unfold Goldilocks.order; decide) hdiff0
    omega
  obtain ⟨d, hdLe, hf1, hblkD⟩ := hexHit
  have hInvD := hSeqInv d
  have hnegD : (-1, tagRomHashChain, [W (seq d) 2 2, W (seq d) 2 12, 1]) ∈
      (List.finRange (2 ^ (m - 2))).flatMap rowItems :=
    List.mem_flatMap.mpr ⟨seq d, List.mem_finRange _, by
      rw [(A.hDChain _ hInvD.1).1]; unfold dChainBusItems; dsimp only; rw [hInvD.2, hf1]
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))))⟩
  obtain ⟨gP, hgP, _, hbP⟩ := (A.romHashChain_pos_of_neg hnegD).2 rfl
  have hK1eq : W g0 2 12 + Goldilocks.ofNat d = Goldilocks.ofNat (K - 1) := by
    rw [← hblkD, ← hbP, (A.dPub_row_pinned hgP).1]
  -- Step 3: Match `g0` to an `isAuthRow` row `gR` via `TAG_ROM_BLK_AUTH`, eliminating mod-`p` wraparound!
  have hcnt := A.romBlkAuth_count_eq (W g0 2 2) (W g0 2 12)
  dsimp only at hcnt
  have hcPos : 0 < ((List.finRange (2 ^ (m - 2))).filter fun g =>
      decide (A.isDChain g ∧ W g 2 6 = 1 ∧ W g 2 2 = W g0 2 2 ∧ W g 2 12 = W g0 2 12)).length :=
    List.length_pos_of_mem (List.mem_filter.mpr ⟨List.mem_finRange g0, decide_eq_true ⟨hg0, h60, rfl, rfl⟩⟩)
  have haPos : 0 < ((List.finRange (2 ^ (m - 2))).filter fun g =>
      decide (A.isAuthRow g ∧ W g 0 3 = W g0 2 2 ∧ W g 0 4 = W g0 2 12)).length := by omega
  obtain ⟨gR, hgR⟩ := List.length_pos_iff_exists_mem.mp haPos
  obtain ⟨hAuthR, _, hBlkR⟩ := of_decide_eq_true (List.mem_filter.mp hgR).2
  have hRspec := A.hAuthRow gR hAuthR
  have hIdxLt : (W gR 0 0).toNat < 8 * K := A.authRow_idx_lt hAuthR
  have hSlotLt : (W gR 0 5).toNat < 8 := hRspec.2.1
  have hEqZ : (((W gR 0 0).toNat + 8 * d : ℕ) : GoldilocksField) =
      (((8 * (K - 1) + (W gR 0 5).toNat : ℕ) : GoldilocksField)) := by
    have hz1 := congrArg Goldilocks.toZMod hRspec.2.2.1
    rw [hBlkR, Goldilocks.toZMod_add, Goldilocks.toZMod_mul, toZMod_ofNat,
        gl_toZMod_eq_natCast_toNat (W gR 0 0), gl_toZMod_eq_natCast_toNat (W gR 0 5)] at hz1
    have hz2 := congrArg Goldilocks.toZMod hK1eq
    rw [Goldilocks.toZMod_add, toZMod_ofNat, toZMod_ofNat] at hz2
    push_cast at hz1 ⊢
    linear_combination hz1 + 8 * hz2
  have hpow : 2 ^ (m - 2) ≤ 2 ^ 25 := Nat.pow_le_pow_right (by decide) (by have := A.b2.hm_le; omega)
  have hKlt : 8 * K < 65536 := by have := A.hK_lt; unfold pcHaltSentinel at this; omega
  have hLtL : (W gR 0 0).toNat + 8 * d < Goldilocks.order := by unfold Goldilocks.order; omega
  have hLtR : 8 * (K - 1) + (W gR 0 5).toNat < Goldilocks.order := by unfold Goldilocks.order; omega
  have hEqNat : (W gR 0 0).toNat + 8 * d = 8 * (K - 1) + (W gR 0 5).toNat := by
    have hv := congrArg ZMod.val hEqZ
    rwa [ZMod.val_natCast_of_lt hLtL, ZMod.val_natCast_of_lt hLtR] at hv
  have hdLtK : d ≤ K - 1 := by omega
  have hW12 : W g0 2 12 = Goldilocks.ofNat (K - 1 - d) := by
    apply toZMod_injective
    have hz := congrArg Goldilocks.toZMod hK1eq
    rw [Goldilocks.toZMod_add, toZMod_ofNat, toZMod_ofNat] at hz
    rw [toZMod_ofNat, Nat.cast_sub hdLtK]
    linear_combination hz
  rw [hW12, gl_ofNat_toNat_eq_of_lt (by unfold Goldilocks.order; omega)]
  exact ⟨by have := A.hK_ge; omega, gP, hgP⟩

/-- Every `isAuthRow` row has exact `blk = idx / 8 < K` and `slot = idx % 8`! -/
theorem authRow_blk_slot_exact (A : SharedAuthTrace m W rowItems pubItems pubIo targetBytes targetDigest K)
    {gR : Fin (2 ^ (m - 2))} (hgR : A.isAuthRow gR) :
    (W gR 0 4).toNat = (W gR 0 0).toNat / 8 ∧
    (W gR 0 5).toNat = (W gR 0 0).toNat % 8 ∧
    (W gR 0 4).toNat < K := by
  classical
  have hcnt := A.romBlkAuth_count_eq (W gR 0 3) (W gR 0 4)
  dsimp only at hcnt
  have haPos : 0 < ((List.finRange (2 ^ (m - 2))).filter fun g =>
      decide (A.isAuthRow g ∧ W g 0 3 = W gR 0 3 ∧ W g 0 4 = W gR 0 4)).length :=
    List.length_pos_of_mem (List.mem_filter.mpr ⟨List.mem_finRange gR, decide_eq_true ⟨hgR, rfl, rfl⟩⟩)
  have hcPos : 0 < ((List.finRange (2 ^ (m - 2))).filter fun g =>
      decide (A.isDChain g ∧ W g 2 6 = 1 ∧ W g 2 2 = W gR 0 3 ∧ W g 2 12 = W gR 0 4)).length := by omega
  obtain ⟨gC, hgC⟩ := List.length_pos_iff_exists_mem.mp hcPos
  obtain ⟨hcC, h6C, _, hbC⟩ := of_decide_eq_true (List.mem_filter.mp hgC).2
  have hblkLt : (W gR 0 4).toNat < K := by rw [← hbC]; exact (A.dChain_romBlk_lt_K hcC h6C).1
  have hRspec := A.hAuthRow gR hgR
  have hSlotLt : (W gR 0 5).toNat < 8 := hRspec.2.1
  have hIdxLt : (W gR 0 0).toNat < 8 * K := A.authRow_idx_lt hgR
  have hEqNat : (W gR 0 0).toNat = 8 * (W gR 0 4).toNat + (W gR 0 5).toNat := by
    have hz := congrArg Goldilocks.toZMod hRspec.2.2.1
    rw [Goldilocks.toZMod_add, Goldilocks.toZMod_mul, toZMod_ofNat,
        gl_toZMod_eq_natCast_toNat (W gR 0 0), gl_toZMod_eq_natCast_toNat (W gR 0 4),
        gl_toZMod_eq_natCast_toNat (W gR 0 5)] at hz
    have hcast : ((W gR 0 0).toNat : GoldilocksField) =
        (((8 * (W gR 0 4).toNat + (W gR 0 5).toNat : ℕ) : GoldilocksField)) := by
      push_cast; exact hz
    have hKlt : 8 * K < 65536 := by have := A.hK_lt; unfold pcHaltSentinel at this; omega
    have hv := congrArg ZMod.val hcast
    rwa [ZMod.val_natCast_of_lt (by unfold Goldilocks.order; omega),
         ZMod.val_natCast_of_lt (by unfold Goldilocks.order; omega)] at hv
  exact ⟨by omega, by omega, hblkLt⟩

/-- **Step 4 (`d_pub` Uniqueness & Client `TAG_PUB_IO` Isolation):**
1. There exists a UNIQUE `d_pub` row `gPub`, pinned to `(targetDigest, K - 1)`.
2. EVERY non-`d_pub` client row (`s_CpuIo`/`s_FsmCh`) emitting `(1, tagPubIo, [idx, v0, v1, v2, v3])`
   avoids `romIoBaseFixed + 0..4` and satisfies `pubIo idx.toNat = some (v0, v1, v2, v3)`! -/
theorem dPub_unique_and_client_pubIo_sound
    (A : SharedAuthTrace m W rowItems pubItems pubIo targetBytes targetDigest K) :
    (∃ gPub : Fin (2 ^ (m - 2)), A.isDPub gPub ∧
      (∀ g', A.isDPub g' → g' = gPub) ∧
      W gPub 2 2 = Goldilocks.ofNat (K - 1) ∧
      b2TableOfTrace W (W gPub 2 1).toNat = targetDigest) ∧
    (∀ g : Fin (2 ^ (m - 2)), ¬ A.isDPub g → ∀ idx v0 v1 v2 v3 : Goldilocks,
      (1, tagPubIo, [idx, v0, v1, v2, v3]) ∈ rowItems g →
      pubIo idx.toNat = some (v0, v1, v2, v3)) := by
  classical
  -- First, obtain `gPub` via `idx = 0` → `isAuthRow` → `isDChain` → `isDPub`!
  have h0Cnt := A.authRow_unique_per_idx 0
  have h0Lt : 0 < 8 * K := by have := A.hK_ge; omega
  simp only [h0Lt, ↓reduceIte] at h0Cnt
  obtain ⟨gR0, hgR0⟩ := List.length_pos_iff_exists_mem.mp (by omega : 0 < ((List.finRange (2 ^ (m - 2))).filter fun g =>
      decide (A.isAuthRow g ∧ (W g 0 0).toNat = 0)).length)
  have hAuth0 := (of_decide_eq_true (List.mem_filter.mp hgR0).2).1
  have hcnt0 := A.romBlkAuth_count_eq (W gR0 0 3) (W gR0 0 4)
  dsimp only at hcnt0
  have haPos0 : 0 < ((List.finRange (2 ^ (m - 2))).filter fun g =>
      decide (A.isAuthRow g ∧ W g 0 3 = W gR0 0 3 ∧ W g 0 4 = W gR0 0 4)).length :=
    List.length_pos_of_mem (List.mem_filter.mpr ⟨List.mem_finRange gR0, decide_eq_true ⟨hAuth0, rfl, rfl⟩⟩)
  obtain ⟨gC0, hgC0⟩ := List.length_pos_iff_exists_mem.mp (by omega : 0 < ((List.finRange (2 ^ (m - 2))).filter fun g =>
      decide (A.isDChain g ∧ W g 2 6 = 1 ∧ W g 2 2 = W gR0 0 3 ∧ W g 2 12 = W gR0 0 4)).length)
  obtain ⟨hc0, h60, _, _⟩ := of_decide_eq_true (List.mem_filter.mp hgC0).2
  obtain ⟨_, gPub, hgPub⟩ := A.dChain_romBlk_lt_K hc0 h60
  have hPin := A.dPub_row_pinned hgPub
  have hrom4 : Goldilocks.ofNat romIoBaseFixed + Goldilocks.ofNat 4 =
      Goldilocks.ofNat (romIoBaseFixed + 4) := toZMod_injective (by
    rw [Goldilocks.toZMod_add, toZMod_ofNat, toZMod_ofNat, toZMod_ofNat, Nat.cast_add])
  have hromK : ∀ k : Fin 4, Goldilocks.ofNat romIoBaseFixed + Goldilocks.ofNat k.val =
      Goldilocks.ofNat (romIoBaseFixed + k.val) := fun k => toZMod_injective (by
    rw [Goldilocks.toZMod_add, toZMod_ofNat, toZMod_ofNat, toZMod_ofNat, Nat.cast_add])
  -- Helper: if `gPub` emits `(1, tagPubIo, vals)` AND `pubItems` has ONLY 1 item in that bucket,
  -- then ZERO other rows `g ≠ gPub` can emit `(1, tagPubIo, vals)`!
  have hNoOtherRow : ∀ (vals : List Goldilocks), vals.length = 5 →
      (1, tagPubIo, vals) ∈ rowItems gPub →
      (pubItems.filter fun it => decide (it.2.1 = tagPubIo ∧ it.2.2 = vals)).length = 1 →
      ∀ g : Fin (2 ^ (m - 2)), g ≠ gPub → (1, tagPubIo, vals) ∉ rowItems g := by
    intro vals hlen hmemP hcnt1 g hne hmemG
    have htrCnt := A.tagPubIo_count_eq vals hlen
    rw [hcnt1] at htrCnt
    -- Count of matching items across `finRange` is `≥ 2` (1 from `gPub` + 1 from `g`)!
    have hge2 : 2 ≤ (((List.finRange (2 ^ (m - 2))).flatMap rowItems).filter
        fun it => decide (it.1 = 1 ∧ it.2.1 = tagPubIo ∧ it.2.2 = vals)).length := by
      rw [filter_flatMap_eq]
      have hlenFlat : ∀ l : List (Fin (2 ^ (m - 2))),
          (l.flatMap fun x => (rowItems x).filter fun it => decide (it.1 = 1 ∧ it.2.1 = tagPubIo ∧ it.2.2 = vals)).length =
          (l.map fun x => ((rowItems x).filter fun it => decide (it.1 = 1 ∧ it.2.1 = tagPubIo ∧ it.2.2 = vals)).length).sum := by
        intro l; simp [List.length_flatMap]
      rw [hlenFlat]
      have hNodup : (List.finRange (2 ^ (m - 2))).Nodup := List.nodup_finRange _
      have h1 : 1 ≤ ((rowItems gPub).filter fun it => decide (it.1 = 1 ∧ it.2.1 = tagPubIo ∧ it.2.2 = vals)).length :=
        List.length_pos_of_mem (List.mem_filter.mpr ⟨hmemP, decide_eq_true ⟨rfl, rfl, rfl⟩⟩)
      have h2 : 1 ≤ ((rowItems g).filter fun it => decide (it.1 = 1 ∧ it.2.1 = tagPubIo ∧ it.2.2 = vals)).length :=
        List.length_pos_of_mem (List.mem_filter.mpr ⟨hmemG, decide_eq_true ⟨rfl, rfl, rfl⟩⟩)
      have hsum2 : ∀ {α : Type} (l : List α) (f : α → ℕ) (a b : α),
          l.Nodup → a ∈ l → b ∈ l → a ≠ b → f a + f b ≤ (l.map f).sum := by
        intro α l f a b hnd ha hb hab
        induction l with
        | nil => cases ha
        | cons x tl ih =>
          rcases List.nodup_cons.mp hnd with ⟨hxNot, hndTl⟩
          simp only [List.map_cons, List.sum_cons]
          rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with hxb | hb'
          · exact absurd hxb.symm hab
          · have : f b ≤ (tl.map f).sum := List.le_sum_of_mem (List.mem_map.mpr ⟨b, hb', rfl⟩)
            omega
          · subst hxb
            have : f a ≤ (tl.map f).sum := List.le_sum_of_mem (List.mem_map.mpr ⟨a, ha', rfl⟩)
            omega
          · have := ih hndTl ha' hb'; omega
      have := hsum2 (List.finRange (2 ^ (m - 2)))
        (fun x => ((rowItems x).filter fun it => decide (it.1 = 1 ∧ it.2.1 = tagPubIo ∧ it.2.2 = vals)).length)
        gPub g hNodup (List.mem_finRange gPub) (List.mem_finRange g) hne.symm
      omega
    omega
  have hPubMeta1 : (pubItems.filter fun it => decide (it.2.1 = tagPubIo ∧
      it.2.2 = [Goldilocks.ofNat (romIoBaseFixed + 4), Goldilocks.ofNat (K - 1), 0, 0, 0])).length = 1 := by
    have hft : (pubItems.filter fun it => decide (it.2.1 = tagPubIo ∧
        it.2.2 = [Goldilocks.ofNat (romIoBaseFixed + 4), Goldilocks.ofNat (K - 1), 0, 0, 0])) =
        (pubItems.filter fun it => decide (it.2.1 = tagPubIo ∧
          it.2.2.head? = some (Goldilocks.ofNat (romIoBaseFixed + 4)))).filter
          fun it => decide (it.2.2 = [Goldilocks.ofNat (romIoBaseFixed + 4), Goldilocks.ofNat (K - 1), 0, 0, 0]) := by
      rw [List.filter_filter]
      refine List.filter_congr fun it _ => by
        by_cases h1 : it.2.1 = tagPubIo <;> by_cases h2 : it.2.2 = [Goldilocks.ofNat (romIoBaseFixed + 4), Goldilocks.ofNat (K - 1), 0, 0, 0]
        · simp [h1, h2]
        · simp [h1, h2]
        · simp [h1, h2]
        · simp [h1, h2]
    rw [hft, A.hPubIoItems.2.2.1]; simp
  have hmemPubMeta : (1, tagPubIo, [Goldilocks.ofNat (romIoBaseFixed + 4), Goldilocks.ofNat (K - 1), 0, 0, 0]) ∈
      rowItems gPub := by
    rw [A.hDPub gPub hgPub]; unfold dPubBusItems; dsimp only
    rw [hrom4, hPin.1]
    exact List.mem_append_right _ List.mem_cons_self
  refine ⟨⟨gPub, hgPub, fun g' hg' => ?_, hPin.1, hPin.2.2⟩, fun g hng idx v0 v1 v2 v3 hmem => ?_⟩
  · by_contra hne
    have hPin' := A.dPub_row_pinned hg'
    have hmem' : (1, tagPubIo, [Goldilocks.ofNat (romIoBaseFixed + 4), Goldilocks.ofNat (K - 1), 0, 0, 0]) ∈
        rowItems g' := by
      rw [A.hDPub g' hg']; unfold dPubBusItems; dsimp only
      rw [hrom4, hPin'.1]
      exact List.mem_append_right _ List.mem_cons_self
    exact hNoOtherRow _ rfl hmemPubMeta hPubMeta1 g' hne hmem'
  · have hne : g ≠ gPub := fun heq => hng (heq ▸ hgPub)
    -- First, `(-1, tagPubIo, [idx, v0, v1, v2, v3]) ∈ pubItems`!
    have hmemPub : (-1, tagPubIo, [idx, v0, v1, v2, v3]) ∈ pubItems := by
      have htrMem : (1, tagPubIo, [idx, v0, v1, v2, v3]) ∈ (List.finRange (2 ^ (m - 2))).flatMap rowItems :=
        List.mem_flatMap.mpr ⟨g, List.mem_finRange g, hmem⟩
      have hpos : 0 < (((List.finRange (2 ^ (m - 2))).flatMap rowItems).filter
          fun it => decide (it.1 = 1 ∧ it.2.1 = tagPubIo ∧ it.2.2 = [idx, v0, v1, v2, v3])).length :=
        List.length_pos_of_mem (List.mem_filter.mpr ⟨htrMem, decide_eq_true ⟨rfl, rfl, rfl⟩⟩)
      rw [A.tagPubIo_count_eq _ rfl] at hpos
      obtain ⟨it, hit⟩ := List.length_pos_iff_exists_mem.mp hpos
      rcases List.mem_filter.mp hit with ⟨hm, hd⟩
      obtain ⟨ht, hv⟩ := of_decide_eq_true hd
      have h1 := A.hPubIoItems.1 it hm ht
      cases it with | mk c rest => cases rest with | mk t vs =>
        dsimp only at h1 ht hv; subst h1; subst ht; subst hv; exact hm
    -- Second, `idx ≠ romIoBaseFixed + k` for every `k : Fin 5`!
    refine A.hPubIoItems.2.2.2 idx v0 v1 v2 v3 hmemPub fun k heqIdx => ?_
    by_cases hk4 : k.val = 4
    · rw [hk4] at heqIdx; subst heqIdx
      have hf : (-1, tagPubIo, [Goldilocks.ofNat (romIoBaseFixed + 4), v0, v1, v2, v3]) ∈
          pubItems.filter (fun it => decide (it.2.1 = tagPubIo ∧
            it.2.2.head? = some (Goldilocks.ofNat (romIoBaseFixed + 4)))) :=
        List.mem_filter.mpr ⟨hmemPub, decide_eq_true ⟨rfl, rfl⟩⟩
      rw [A.hPubIoItems.2.2.1] at hf
      simp only [List.mem_singleton, Prod.mk.injEq] at hf
      rw [hf.2.2] at hmem
      exact hNoOtherRow _ rfl hmemPubMeta hPubMeta1 g hne hmem
    · let kf : Fin 4 := ⟨k.val, by omega⟩
      have hf : (-1, tagPubIo, [Goldilocks.ofNat (romIoBaseFixed + kf.val), v0, v1, v2, v3]) ∈
          pubItems.filter (fun it => decide (it.2.1 = tagPubIo ∧
            it.2.2.head? = some (Goldilocks.ofNat (romIoBaseFixed + kf.val)))) :=
        List.mem_filter.mpr ⟨heqIdx ▸ hmemPub, decide_eq_true ⟨rfl, rfl⟩⟩
      have hfk := A.hPubIoItems.2.1 kf
      dsimp only at hfk
      rw [hfk] at hf
      simp only [List.mem_singleton, Prod.mk.injEq] at hf
      have hvalsEq : [idx, v0, v1, v2, v3] =
          [Goldilocks.ofNat (romIoBaseFixed + kf.val),
           (digest64PairLimbs targetDigest kf.val).1,
           (digest64PairLimbs targetDigest kf.val).2.1,
           (digest64PairLimbs targetDigest kf.val).2.2.1,
           (digest64PairLimbs targetDigest kf.val).2.2.2] := by
        rw [heqIdx]; exact hf.2.2
      have hcntK1 : (pubItems.filter fun it => decide (it.2.1 = tagPubIo ∧ it.2.2 = [idx, v0, v1, v2, v3])).length = 1 := by
        have hft : (pubItems.filter fun it => decide (it.2.1 = tagPubIo ∧ it.2.2 = [idx, v0, v1, v2, v3])) =
            (pubItems.filter fun it => decide (it.2.1 = tagPubIo ∧
              it.2.2.head? = some (Goldilocks.ofNat (romIoBaseFixed + kf.val)))).filter
              fun it => decide (it.2.2 = [idx, v0, v1, v2, v3]) := by
          rw [List.filter_filter]
          refine List.filter_congr fun it _ => by
            by_cases h1 : it.2.1 = tagPubIo <;> by_cases h2 : it.2.2 = [idx, v0, v1, v2, v3]
            · simp [h1, h2, hvalsEq]
            · simp [h1, h2]
            · simp [h1, h2]
            · simp [h1, h2]
        rw [hft, hfk, hvalsEq]; simp
      have hmemPK : (1, tagPubIo, [idx, v0, v1, v2, v3]) ∈ rowItems gPub := by
        rw [hvalsEq, A.hDPub gPub hgPub]; unfold dPubBusItems
        have hpK := hPin.2.1 kf
        refine List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.mpr
          ⟨⟨kf.val / 2, by omega⟩, List.mem_finRange _, ?_⟩))
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        by_cases hp : kf.val % 2 = 0
        · left; have h2 : 2 * (kf.val / 2) = kf.val := by omega
          simp only [h2, hromK kf, ← hpK]
        · right; have h2 : 2 * (kf.val / 2) + 1 = kf.val := by omega
          simp only [h2, hromK kf, ← hpK]
      exact hNoOtherRow _ rfl hmemPK hcntK1 g hne hmem

/-- **Step 5 (Master Per-Block ROM/DAG Authentication Theorem):**
Under `¬ BadRomDagHash`, EVERY `isAuthRow` row `gR` at index `idx = (W gR 0 0).toNat < 8 * K`
has its packed 16-byte word-pair `packTableOfTrace W isSM0 (8 * (W gR 0 3).toNat + (W gR 0 5).toNat)`
equal to `(word64 targetBytes (16 * idx), word64 targetBytes (16 * idx + 8))`! -/
theorem authRow_pack_eq_target (A : SharedAuthTrace m W rowItems pubItems pubIo targetBytes targetDigest K)
    (hNoColl : ¬ BadRomDagHash W A.isDChain (fun g => A.b2.isSM g 0) targetBytes K) :
    ∀ gR : Fin (2 ^ (m - 2)), A.isAuthRow gR →
      let idx := (W gR 0 0).toNat
      idx < 8 * K ∧ (W gR 0 4).toNat = idx / 8 ∧ (W gR 0 5).toNat = idx % 8 ∧
      packTableOfTrace W (fun g => A.b2.isSM g 0) (8 * (W gR 0 3).toNat + (W gR 0 5).toNat) =
        (LittleEndian.word64 targetBytes (16 * idx),
         LittleEndian.word64 targetBytes (16 * idx + 8)) := by
  classical
  have hKlt : 8 * K < 65536 := by have := A.hK_lt; unfold pcHaltSentinel at this; omega
  have hKord : ∀ j < K, j < Goldilocks.order := fun j hj => by unfold Goldilocks.order; omega
  obtain ⟨⟨gPub, hgPub, hPubUniq, _, hPubDig⟩, _⟩ := A.dPub_unique_and_client_pubIo_sound
  -- Step 5a: For EVERY `j < K`, there are EXACTLY 8 `isAuthRow` rows at block `j`,
  -- a UNIQUE `d_chain(isRomBlk = 1)` row `gC j`, and all 8 `isAuthRow` rows at block `j` share `W (gC j) 2 2`!
  have hAuthBlk8 : ∀ j < K,
      ((List.finRange (2 ^ (m - 2))).filter fun g =>
        decide (A.isAuthRow g ∧ W g 0 4 = Goldilocks.ofNat j)).length = 8 := fun j hj => by
    have hsub : ∀ g : Fin (2 ^ (m - 2)),
        (A.isAuthRow g ∧ W g 0 4 = Goldilocks.ofNat j) ↔
        (A.isAuthRow g ∧ (W g 0 0).toNat / 8 = j) := fun g => by
      constructor
      · rintro ⟨ha, hb⟩
        have he := (A.authRow_blk_slot_exact ha).1
        rw [hb, gl_ofNat_toNat_eq_of_lt (hKord j hj)] at he
        exact ⟨ha, he.symm⟩
      · rintro ⟨ha, hd⟩
        have he := (A.authRow_blk_slot_exact ha).1
        rw [hd] at he
        exact ⟨ha, by rw [← he, gl_toNat_ofNat_self]⟩
    have hpart : ((List.finRange (2 ^ (m - 2))).filter fun g =>
          decide (A.isAuthRow g ∧ W g 0 4 = Goldilocks.ofNat j)).length =
        ((List.finRange 8).map fun s =>
          ((List.finRange (2 ^ (m - 2))).filter fun g =>
            decide (A.isAuthRow g ∧ (W g 0 0).toNat = 8 * j + s.val)).length).sum := by
      have haux : ∀ l : List (Fin (2 ^ (m - 2))),
          (l.filter fun g => decide (A.isAuthRow g ∧ W g 0 4 = Goldilocks.ofNat j)).length =
          ((List.finRange 8).map fun s =>
            (l.filter fun g => decide (A.isAuthRow g ∧ (W g 0 0).toNat = 8 * j + s.val)).length).sum := by
        intro l
        induction l with
        | nil => simp
        | cons g tl ih =>
          simp only [List.filter_cons]
          by_cases hm : A.isAuthRow g ∧ W g 0 4 = Goldilocks.ofNat j
          · have ⟨ha, hdiv⟩ := (hsub g).mp hm
            let s0 : Fin 8 := ⟨(W g 0 0).toNat % 8, Nat.mod_lt _ (by decide)⟩
            have hs0 : (W g 0 0).toNat = 8 * j + s0.val := by dsimp [s0]; omega
            rw [decide_eq_true hm]
            simp only [↓reduceIte, List.length_cons, ih]
            have hstep : ∀ fs : List (Fin 8), fs.Nodup →
                (fs.map fun s =>
                  ((if decide (A.isAuthRow g ∧ (W g 0 0).toNat = 8 * j + s.val) then g :: tl.filter (fun x => decide (A.isAuthRow x ∧ (W x 0 0).toNat = 8 * j + s.val))
                    else tl.filter (fun x => decide (A.isAuthRow x ∧ (W x 0 0).toNat = 8 * j + s.val)))).length).sum =
                (if s0 ∈ fs then 1 else 0) +
                (fs.map fun s => (tl.filter fun x => decide (A.isAuthRow x ∧ (W x 0 0).toNat = 8 * j + s.val)).length).sum := by
              intro fs hnd
              induction fs with
              | nil => simp
              | cons s rest ihr =>
                rcases List.nodup_cons.mp hnd with ⟨hsNot, hndR⟩
                simp only [List.map_cons, List.sum_cons, ihr hndR]
                by_cases hseq : s = s0
                · subst hseq
                  simp only [ha, hs0, and_self, decide_true, ↓reduceIte, List.length_cons, List.mem_cons, true_or, hsNot]
                  omega
                · have hne : (W g 0 0).toNat ≠ 8 * j + s.val := by
                    intro heq; apply hseq; apply Fin.ext; dsimp [s0]; omega
                  simp only [hne, and_false, decide_false, Bool.false_eq_true, ↓reduceIte, List.mem_cons, Ne.symm hseq, false_or]
                  omega
            have := hstep (List.finRange 8) (List.nodup_finRange 8)
            simp only [List.mem_finRange, ↓reduceIte] at this
            rw [this]; omega
          · have hnoS : ∀ s : Fin 8, ¬ (A.isAuthRow g ∧ (W g 0 0).toNat = 8 * j + s.val) := by
              intro s ⟨ha, heq⟩; apply hm; exact (hsub g).mpr ⟨ha, by have := s.isLt; omega⟩
            simp only [decide_eq_false hm, Bool.false_eq_true, ↓reduceIte, ih]
            congr 1; apply List.map_congr_left; intro s _
            simp [hnoS s]
      exact haux (List.finRange (2 ^ (m - 2)))
    rw [hpart]
    have h1s : ∀ s ∈ List.finRange 8,
        ((List.finRange (2 ^ (m - 2))).filter fun g =>
          decide (A.isAuthRow g ∧ (W g 0 0).toNat = 8 * j + s.val)).length = 1 := fun s _ => by
      have h := A.authRow_unique_per_idx (8 * j + s.val)
      have hlt : 8 * j + s.val < 8 * K := by have := s.isLt; omega
      simpa [hlt] using h
    rw [List.map_congr_left h1s]; decide
  have hBlkUniq : ∀ j < K,
      ∃ gC : Fin (2 ^ (m - 2)), A.isDChain gC ∧ W gC 2 6 = 1 ∧ W gC 2 12 = Goldilocks.ofNat j ∧
        (∀ gC', A.isDChain gC' → W gC' 2 6 = 1 → W gC' 2 12 = Goldilocks.ofNat j → gC' = gC) ∧
        (∀ gR, A.isAuthRow gR → W gR 0 4 = Goldilocks.ofNat j → W gR 0 3 = W gC 2 2) := fun j hj => by
    have h8 := hAuthBlk8 j hj
    obtain ⟨gR0, hgR0⟩ := List.length_pos_iff_exists_mem.mp (by omega : 0 < ((List.finRange (2 ^ (m - 2))).filter fun g =>
        decide (A.isAuthRow g ∧ W g 0 4 = Goldilocks.ofNat j)).length)
    obtain ⟨hAuth0, hBlk0⟩ := of_decide_eq_true (List.mem_filter.mp hgR0).2
    have hcnt0 := A.romBlkAuth_count_eq (W gR0 0 3) (Goldilocks.ofNat j)
    dsimp only at hcnt0
    have haPos : 0 < ((List.finRange (2 ^ (m - 2))).filter fun g =>
        decide (A.isAuthRow g ∧ W g 0 3 = W gR0 0 3 ∧ W g 0 4 = Goldilocks.ofNat j)).length :=
      List.length_pos_of_mem (List.mem_filter.mpr ⟨List.mem_finRange gR0, decide_eq_true ⟨hAuth0, rfl, hBlk0⟩⟩)
    have hle8 : ((List.finRange (2 ^ (m - 2))).filter fun g =>
        decide (A.isAuthRow g ∧ W g 0 3 = W gR0 0 3 ∧ W g 0 4 = Goldilocks.ofNat j)).length ≤ 8 := by
      rw [← h8]
      have hsub : ∀ l : List (Fin (2 ^ (m - 2))),
          (l.filter fun g => decide (A.isAuthRow g ∧ W g 0 3 = W gR0 0 3 ∧ W g 0 4 = Goldilocks.ofNat j)).length ≤
          (l.filter fun g => decide (A.isAuthRow g ∧ W g 0 4 = Goldilocks.ofNat j)).length := by
        intro l; induction l with
        | nil => simp
        | cons x tl ih =>
          simp only [List.filter_cons]
          by_cases c1 : A.isAuthRow x ∧ W x 0 3 = W gR0 0 3 ∧ W x 0 4 = Goldilocks.ofNat j
          · have c2 : A.isAuthRow x ∧ W x 0 4 = Goldilocks.ofNat j := ⟨c1.1, c1.2.2⟩
            simp only [decide_eq_true c1, decide_eq_true c2, ↓reduceIte, List.length_cons]; omega
          · by_cases c2 : A.isAuthRow x ∧ W x 0 4 = Goldilocks.ofNat j
            · simp only [decide_eq_false c1, decide_eq_true c2, Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
            · simp only [decide_eq_false c1, decide_eq_false c2, Bool.false_eq_true, ↓reduceIte]; omega
      exact hsub (List.finRange (2 ^ (m - 2)))
    have hcEq1 : ((List.finRange (2 ^ (m - 2))).filter fun g =>
        decide (A.isDChain g ∧ W g 2 6 = 1 ∧ W g 2 2 = W gR0 0 3 ∧ W g 2 12 = Goldilocks.ofNat j)).length = 1 := by omega
    have haEq8 : ((List.finRange (2 ^ (m - 2))).filter fun g =>
        decide (A.isAuthRow g ∧ W g 0 3 = W gR0 0 3 ∧ W g 0 4 = Goldilocks.ofNat j)).length = 8 := by omega
    obtain ⟨gC, hgC⟩ := List.length_pos_iff_exists_mem.mp (by omega : 0 < ((List.finRange (2 ^ (m - 2))).filter fun g =>
        decide (A.isDChain g ∧ W g 2 6 = 1 ∧ W g 2 2 = W gR0 0 3 ∧ W g 2 12 = Goldilocks.ofNat j)).length)
    obtain ⟨hcC, h6C, hhC, hbC⟩ := of_decide_eq_true (List.mem_filter.mp hgC).2
    -- Every `isAuthRow` with `W gR 0 4 = j` MUST have `W gR 0 3 = W gR0 0 3 = W gC 2 2`!
    have hallR : ∀ gR, A.isAuthRow gR → W gR 0 4 = Goldilocks.ofNat j → W gR 0 3 = W gC 2 2 := by
      intro gR haR hbR
      rw [hhC]
      by_contra hneH
      -- Count of `isAuthRow` at `j` with `h ≠ W gR0 0 3` is `≥ 1`, making total `≥ 9 > 8`!
      have hdisj : ∀ l : List (Fin (2 ^ (m - 2))),
          (l.filter fun g => decide (A.isAuthRow g ∧ W g 0 3 = W gR0 0 3 ∧ W g 0 4 = Goldilocks.ofNat j)).length +
          (l.filter fun g => decide (A.isAuthRow g ∧ W g 0 3 ≠ W gR0 0 3 ∧ W g 0 4 = Goldilocks.ofNat j)).length =
          (l.filter fun g => decide (A.isAuthRow g ∧ W g 0 4 = Goldilocks.ofNat j)).length := by
        intro l; induction l with
        | nil => simp
        | cons x tl ih =>
          simp only [List.filter_cons]
          by_cases ha : A.isAuthRow x
          · by_cases hb : W x 0 4 = Goldilocks.ofNat j
            · by_cases hh : W x 0 3 = W gR0 0 3
              · rw [decide_eq_true ⟨ha, hh, hb⟩, decide_eq_false (fun h => h.2.1 hh), decide_eq_true ⟨ha, hb⟩]
                simp only [↓reduceIte, Bool.false_eq_true, List.length_cons]; omega
              · rw [decide_eq_false (fun h => hh h.2.1), decide_eq_true ⟨ha, hh, hb⟩, decide_eq_true ⟨ha, hb⟩]
                simp only [↓reduceIte, Bool.false_eq_true, List.length_cons]; omega
            · rw [decide_eq_false (fun h => hb h.2.2), decide_eq_false (fun h => hb h.2.2), decide_eq_false (fun h => hb h.2)]
              simp only [Bool.false_eq_true, ↓reduceIte]; exact ih
          · rw [decide_eq_false (fun h => ha h.1), decide_eq_false (fun h => ha h.1), decide_eq_false (fun h => ha h.1)]
            simp only [Bool.false_eq_true, ↓reduceIte]; exact ih
      have hnePos : 0 < ((List.finRange (2 ^ (m - 2))).filter fun g =>
          decide (A.isAuthRow g ∧ W g 0 3 ≠ W gR0 0 3 ∧ W g 0 4 = Goldilocks.ofNat j)).length :=
        List.length_pos_of_mem (List.mem_filter.mpr ⟨List.mem_finRange gR, decide_eq_true ⟨haR, hneH, hbR⟩⟩)
      have htot := hdisj (List.finRange (2 ^ (m - 2)))
      omega
    -- Every `d_chain(isRomBlk = 1)` at `j` has `gC' = gC`!
    refine ⟨gC, hcC, h6C, hbC, fun gC' hc' h6' hb' => ?_, hallR⟩
    have hcnt' := A.romBlkAuth_count_eq (W gC' 2 2) (Goldilocks.ofNat j)
    dsimp only at hcnt'
    have hcPos' : 0 < ((List.finRange (2 ^ (m - 2))).filter fun g =>
        decide (A.isDChain g ∧ W g 2 6 = 1 ∧ W g 2 2 = W gC' 2 2 ∧ W g 2 12 = Goldilocks.ofNat j)).length :=
      List.length_pos_of_mem (List.mem_filter.mpr ⟨List.mem_finRange gC', decide_eq_true ⟨hc', h6', rfl, hb'⟩⟩)
    obtain ⟨gR', hgR'⟩ := List.length_pos_iff_exists_mem.mp (by omega : 0 < ((List.finRange (2 ^ (m - 2))).filter fun g =>
        decide (A.isAuthRow g ∧ W g 0 3 = W gC' 2 2 ∧ W g 0 4 = Goldilocks.ofNat j)).length)
    obtain ⟨haR', hhR', hbR'⟩ := of_decide_eq_true (List.mem_filter.mp hgR').2
    have hSameH : W gC' 2 2 = W gR0 0 3 := by rw [← hhR', hallR gR' haR' hbR', hhC]
    -- Both `gC` and `gC'` are in the length-1 nodup filter list!
    have hnd : ((List.finRange (2 ^ (m - 2))).filter fun g =>
        decide (A.isDChain g ∧ W g 2 6 = 1 ∧ W g 2 2 = W gR0 0 3 ∧ W g 2 12 = Goldilocks.ofNat j)).Nodup :=
      (List.nodup_finRange _).filter _
    have hm1 : gC ∈ (List.finRange (2 ^ (m - 2))).filter fun g =>
        decide (A.isDChain g ∧ W g 2 6 = 1 ∧ W g 2 2 = W gR0 0 3 ∧ W g 2 12 = Goldilocks.ofNat j) :=
      List.mem_filter.mpr ⟨List.mem_finRange gC, decide_eq_true ⟨hcC, h6C, hhC, hbC⟩⟩
    have hm2 : gC' ∈ (List.finRange (2 ^ (m - 2))).filter fun g =>
        decide (A.isDChain g ∧ W g 2 6 = 1 ∧ W g 2 2 = W gR0 0 3 ∧ W g 2 12 = Goldilocks.ofNat j) :=
      List.mem_filter.mpr ⟨List.mem_finRange gC', decide_eq_true ⟨hc', h6', hSameH, hb'⟩⟩
    rcases List.length_eq_one_iff.mp hcEq1 with ⟨x, hx⟩
    rw [hx, List.mem_singleton] at hm1 hm2
    exact hm2.trans hm1.symm
  -- Step 5b: Every `d_chain(isRomBlk = 1)` row `gC` at `j < K` satisfies exact RFC 7693 `Blake2b.compress`!
  let h0 := Blake2bDomain.whirTranscriptInit.initState
  let refBlock : ℕ → Blake2b.Block := fun j => Blake2b.bytesBlock targetBytes (128 * j)
  let refPre : ℕ → Digest64 := blake2bChainDigest h0 refBlock
  have hdChainCompress : ∀ (j : ℕ) (hj : j < K) (gC : Fin (2 ^ (m - 2))),
      A.isDChain gC → W gC 2 6 = 1 → W gC 2 12 = Goldilocks.ofNat j →
      (W gC 2 4 = 1 ↔ j = 0) ∧
      (W gC 2 1 = 1 ↔ j + 1 = K) ∧
      (j + 1 = K → W gC 2 2 = W gPub 2 1) ∧
      (0 < j → ∀ gPrev, A.isDChain gPrev → W gPrev 2 6 = 1 → W gPrev 2 12 = Goldilocks.ofNat (j - 1) →
        W gC 2 3 = W gPrev 2 2) ∧
      b2TableOfTrace W (W gC 2 2).toNat =
        Blake2b.compress
          (if W gC 2 4 = 1 then h0 else b2TableOfTrace W (W gC 2 3).toNat)
          (packTableBlock (packTableOfTrace W (fun g => A.b2.isSM g 0)) (W gC 2 2).toNat)
          (128 * (j + 1)).toUInt64 0 (decide (j + 1 = K)) := by
    intro j hj gC hcC h6C hbC
    obtain ⟨hrowDC, selDc, hsDc, hresDC⟩ := A.hDChain gC hcC
    have hRS := dChainResidualsWith_rom_blk_sound (W gC) hsDc hresDC h6C
    have h7 : W gC 2 7 = 1 := hRS.1
    have h8 : W gC 2 8 = 0 := hRS.2.2.1
    have hfl1 : W gC 2 1 = 0 ∨ W gC 2 1 = 1 := hRS.2.2.2.1
    have hfl4 : W gC 2 4 = 0 ∨ W gC 2 4 = 1 := hRS.2.2.2.2.1
    have h14eq4 : W gC 2 14 = W gC 2 4 := hRS.2.2.2.2.2.1
    have htLoEq : W gC 2 0 = Goldilocks.ofNat (128 * (j + 1)) := by
      rw [hRS.2.2.2.2.2.2.1, hbC]
      apply toZMod_injective
      change Goldilocks.toZMod (Goldilocks.ofNat 128 * (Goldilocks.ofNat j + 1)) = _
      rw [Goldilocks.toZMod_mul, Goldilocks.toZMod_add, Goldilocks.toZMod_one,
          toZMod_ofNat, toZMod_ofNat, toZMod_ofNat]
      push_cast; ring
    have htLoToNat : (W gC 2 0).toNat = 128 * (j + 1) := by
      rw [htLoEq, gl_ofNat_toNat_eq_of_lt (by unfold Goldilocks.order; omega)]
    -- `W gC 2 4 = 1 ↔ j = 0` AND predecessor handle match when `0 < j`:
    have hPrevMatch : W gC 2 4 = 0 →
        0 < j ∧ ∀ gPrev, A.isDChain gPrev → W gPrev 2 6 = 1 → W gPrev 2 12 = Goldilocks.ofNat (j - 1) →
          W gC 2 3 = W gPrev 2 2 := fun h40 => by
      have hpos0 : (1, tagRomHashChain, [W gC 2 3, W gC 2 12 - 1, 0]) ∈
          (List.finRange (2 ^ (m - 2))).flatMap rowItems :=
        List.mem_flatMap.mpr ⟨gC, List.mem_finRange gC, by
          rw [hrowDC]; unfold dChainBusItems; dsimp only
          have hsub1 : W gC 2 6 - W gC 2 14 = 1 := by rw [h6C, h14eq4, h40]; decide
          rw [hsub1]
          exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
            (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))⟩
      obtain ⟨gP0, hcP0, h6P0, _, hhP0, hbP0⟩ := A.romHashChain_neg_of_pos0 hpos0
      have hpLt := (A.dChain_romBlk_lt_K hcP0 h6P0).1
      have hjEq : (W gP0 2 12).toNat + 1 = j := by
        have hz := congrArg Goldilocks.toZMod hbP0
        rw [hbC, Goldilocks.toZMod_sub, Goldilocks.toZMod_one, toZMod_ofNat,
            gl_toZMod_eq_natCast_toNat (W gP0 2 12)] at hz
        have hcast : (((W gP0 2 12).toNat + 1 : ℕ) : GoldilocksField) = (j : GoldilocksField) := by
          push_cast; linear_combination hz
        have hv := congrArg ZMod.val hcast
        rwa [ZMod.val_natCast_of_lt (by unfold Goldilocks.order; omega),
             ZMod.val_natCast_of_lt (hKord j hj)] at hv
      have hjPos : 0 < j := by omega
      refine ⟨hjPos, fun gPrev hcPrev h6Prev hbPrev => ?_⟩
      obtain ⟨gU, _, _, _, hUniqPrev, _⟩ := hBlkUniq (j - 1) (by omega)
      have hbP0' : W gP0 2 12 = Goldilocks.ofNat (j - 1) := by
        rw [show j - 1 = (W gP0 2 12).toNat by omega, gl_toNat_ofNat_self]
      have heq1 := hUniqPrev gP0 hcP0 h6P0 hbP0'
      have heq2 := hUniqPrev gPrev hcPrev h6Prev hbPrev
      rw [← hhP0, heq1, heq2]
    have hFirstIff : W gC 2 4 = 1 ↔ j = 0 := by
      constructor
      · intro h41
        have h12_0 := (hRS.2.2.2.2.2.2.2.2 h41).1
        rw [hbC] at h12_0
        exact gl_ofNat_inj_of_lt (hKord j hj) (by unfold Goldilocks.order; decide) h12_0
      · intro hj0
        rcases hfl4 with h40 | h41
        · exact absurd hj0 (by have := (hPrevMatch h40).1; omega)
        · exact h41
    -- `W gC 2 1 = 1 ↔ j + 1 = K` AND last-block handle equals `W gPub 2 1`:
    have hLastAndPub : (W gC 2 1 = 1 ↔ j + 1 = K) ∧ (j + 1 = K → W gC 2 2 = W gPub 2 1) := by
      have h1Imp : W gC 2 1 = 1 → j + 1 = K ∧ W gC 2 2 = W gPub 2 1 := fun hf1 => by
        have hneg1 : (-1, tagRomHashChain, [W gC 2 2, W gC 2 12, 1]) ∈
            (List.finRange (2 ^ (m - 2))).flatMap rowItems :=
          List.mem_flatMap.mpr ⟨gC, List.mem_finRange gC, by
            rw [hrowDC]; unfold dChainBusItems; dsimp only; rw [h6C, hf1]
            exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
              (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))))⟩
        obtain ⟨gP', hgP', hhP', hbP'⟩ := (A.romHashChain_pos_of_neg hneg1).2 rfl
        have hEqP := hPubUniq gP' hgP'
        subst hEqP
        have hPin := A.dPub_row_pinned hgPub
        have hjEq : Goldilocks.ofNat j = Goldilocks.ofNat (K - 1) := by
          rw [← hbC, ← hbP', hPin.1]
        have hjNat := gl_ofNat_inj_of_lt (hKord j hj) (by have := A.hK_ge; unfold Goldilocks.order; omega) hjEq
        exact ⟨by have := A.hK_ge; omega, hhP'.symm⟩
      have h0Imp : W gC 2 1 = 0 → j + 1 ≠ K := fun hf0 => by
        have hneg0 : (-1, tagRomHashChain, [W gC 2 2, W gC 2 12, 0]) ∈
            (List.finRange (2 ^ (m - 2))).flatMap rowItems :=
          List.mem_flatMap.mpr ⟨gC, List.mem_finRange gC, by
            rw [hrowDC]; unfold dChainBusItems; dsimp only; rw [h6C, hf0]
            exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
              (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))))⟩
        obtain ⟨gN, hcN, h6N, _, _, hbN⟩ := (A.romHashChain_pos_of_neg hneg0).1 rfl
        have hnLt := (A.dChain_romBlk_lt_K hcN h6N).1
        have hAddEq : W gN 2 12 = Goldilocks.ofNat (j + 1) := by
          rw [hbN, hbC]; apply toZMod_injective
          rw [Goldilocks.toZMod_add, Goldilocks.toZMod_one, toZMod_ofNat, toZMod_ofNat, Nat.cast_add, Nat.cast_one]
        rw [hAddEq, gl_ofNat_toNat_eq_of_lt (by unfold Goldilocks.order; omega)] at hnLt
        omega
      refine ⟨⟨fun h => (h1Imp h).1, fun h => by
        rcases hfl1 with hf0 | hf1
        · exact absurd h (h0Imp hf0)
        · exact hf1⟩, fun h => (h1Imp (by
          rcases hfl1 with hf0 | hf1
          · exact absurd h (h0Imp hf0)
          · exact hf1)).2⟩
    -- Prove `b2In` holds for `hIn := if W gC 2 4 = 1 then h0 else b2TableOfTrace W (W gC 2 3).toNat`:
    let hIn := if W gC 2 4 = 1 then h0 else b2TableOfTrace W (W gC 2 3).toNat
    have hInLimbs : ∀ l : Fin 4,
        let w0 := digestWord hIn ⟨l.val, by omega⟩
        let w4 := digestWord hIn ⟨4 + l.val, by omega⟩
        W gC 0 ⟨2 * l.val, by omega⟩ = Goldilocks.ofNat (w0.toNat % 2 ^ 32) ∧
        W gC 0 ⟨2 * l.val + 1, by omega⟩ = Goldilocks.ofNat (w0.toNat / 2 ^ 32) ∧
        W gC 0 ⟨2 * (4 + l.val), by omega⟩ = Goldilocks.ofNat (w4.toNat % 2 ^ 32) ∧
        W gC 0 ⟨2 * (4 + l.val) + 1, by omega⟩ = Goldilocks.ofNat (w4.toNat / 2 ^ 32) := fun l => by
      rcases hfl4 with h40 | h41
      · have hne1 : W gC 2 4 ≠ 1 := by rw [h40]; decide
        have hhInEq : hIn = b2TableOfTrace W (W gC 2 3).toNat := by simp [hIn, hne1]
        rw [hhInEq]
        have hOut := (A.b2.tagB2Out_sound (h := W gC 2 3) (l := Goldilocks.ofNat l.val)
          (lo0 := W gC 0 ⟨2 * l.val, by omega⟩) (hi0 := W gC 0 ⟨2 * l.val + 1, by omega⟩)
          (lo4 := W gC 0 ⟨2 * (4 + l.val), by omega⟩) (hi4 := W gC 0 ⟨2 * (4 + l.val) + 1, by omega⟩)
          (List.mem_flatMap.mpr
          ⟨gC, List.mem_finRange gC, by
            rw [hrowDC]; unfold dChainBusItems; dsimp only
            have hsub1 : W gC 2 7 - W gC 2 4 = 1 := by rw [h7, h40]; decide
            refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
              (List.mem_append_left _ (List.mem_append_right _
                (List.mem_flatMap.mpr ⟨⟨l.val / 2, by omega⟩, List.mem_finRange _, ?_⟩)))))
            simp only [List.mem_cons, List.not_mem_nil, or_false]
            by_cases hp : l.val % 2 = 0
            · left; have h2 : 2 * (l.val / 2) = l.val := by omega
              simp only [hsub1, h2]
            · right; have h2 : 2 * (l.val / 2) + 1 = l.val := by omega
              simp only [hsub1, h2]⟩)).2.2.2.2.2.2.2
        rw [gl_ofNat_toNat_eq_of_lt (by have := l.isLt; unfold Goldilocks.order; omega)] at hOut
        unfold digest64LaneLimbs digest64Words at hOut
        unfold digestWord
        fin_cases l
        all_goals
          exact ⟨(congrArg Prod.fst hOut).symm, (congrArg (Prod.fst ∘ Prod.snd) hOut).symm,
                 (congrArg (Prod.fst ∘ Prod.snd ∘ Prod.snd) hOut).symm,
                 (congrArg (Prod.snd ∘ Prod.snd ∘ Prod.snd) hOut).symm⟩
      · have hhInEq : hIn = h0 := by simp [hIn, h41]
        rw [hhInEq]
        have hFix := (hRS.2.2.2.2.2.2.2.2 h41).2
        have hV7 := A.b2.hV7Circ (domId := 0) (h6Lo := W gC 0 12) (h6Hi := W gC 0 13)
          (h7Lo := W gC 0 14) (h7Hi := W gC 0 15) (List.mem_flatMap.mpr
            ⟨gC, List.mem_finRange gC, by
              rw [hrowDC]; unfold dChainBusItems; dsimp only; rw [h41, h8]
              exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
                (List.mem_append_right _ List.mem_cons_self)))⟩)
        have hDom0 : blake2bDomainH0 0 = h0 := rfl
        have hDom0Lt : 0 < numBlake2bDomains := by decide
        have h00 : (0 : Goldilocks).toNat = 0 := rfl
        rw [h00, hDom0] at hV7
        have hFixK : ∀ k : Fin 6,
            W gC 0 ⟨2 * k.val, by omega⟩ = Goldilocks.ofNat ((digestWord h0 ⟨k.val, by omega⟩).toNat % 2 ^ 32) ∧
            W gC 0 ⟨2 * k.val + 1, by omega⟩ = Goldilocks.ofNat ((digestWord h0 ⟨k.val, by omega⟩).toNat / 2 ^ 32) := fun k => by
          have hk := hFix k
          have heqD := blake2bFixedH0Word_eq_domain 0 hDom0Lt k
          rw [hDom0] at heqD
          rw [heqD] at hk
          exact ⟨hk.1.trans (toZMod_injective (by rw [toZMod_fieldOfNat, toZMod_ofNat])),
                 hk.2.trans (toZMod_injective (by rw [toZMod_fieldOfNat, toZMod_ofNat]))⟩
        fin_cases l
        · exact ⟨(hFixK 0).1, (hFixK 0).2, (hFixK 4).1, (hFixK 4).2⟩
        · exact ⟨(hFixK 1).1, (hFixK 1).2, (hFixK 5).1, (hFixK 5).2⟩
        · exact ⟨(hFixK 2).1, (hFixK 2).2, hV7.2.1, hV7.2.2.1⟩
        · exact ⟨(hFixK 3).1, (hFixK 3).2, hV7.2.2.2.1, hV7.2.2.2.2⟩
    have hComp := (A.b2.b2In_implies_compress (hCur := W gC 2 2) (tLo := W gC 2 0) (f0 := W gC 2 1)
      (hIn := hIn) hfl1 (fun l => by
        have hL := hInLimbs l
        constructor <;> refine List.mem_flatMap.mpr ⟨gC, List.mem_finRange gC, ?_⟩
        · rw [hrowDC]; unfold dChainBusItems
          refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
            (List.mem_append_left _ (List.mem_append_left _
              (List.mem_flatMap.mpr ⟨l, List.mem_finRange l, ?_⟩)))))
          simp only [List.mem_cons, List.not_mem_nil, or_false]
          left; simp only [h7, hL.1, hL.2.1]
        · rw [hrowDC]; unfold dChainBusItems
          refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
            (List.mem_append_left _ (List.mem_append_left _
              (List.mem_flatMap.mpr ⟨l, List.mem_finRange l, ?_⟩)))))
          simp only [List.mem_cons, List.not_mem_nil, or_false]
          right; simp only [h7, hL.2.2.1, hL.2.2.2])).2.2
    have hf0Dec : (W gC 2 1 == 1) = decide (j + 1 = K) := by
      by_cases hlast : j + 1 = K
      · have h1 := hLastAndPub.1.mpr hlast; simp [h1, hlast]
      · have h0 : W gC 2 1 = 0 := by
          rcases hfl1 with h0 | h1
          · exact h0
          · exact absurd (hLastAndPub.1.mp h1) hlast
        have hne : (0 : Goldilocks) ≠ 1 := by decide
        simp [h0, hlast, hne]
    rw [htLoToNat, hf0Dec] at hComp
    refine ⟨hFirstIff, hLastAndPub.1, hLastAndPub.2, fun hjPos => ?_, hComp⟩
    have h40 : W gC 2 4 = 0 := by
      rcases hfl4 with h40 | h41
      · exact h40
      · exact absurd (hFirstIff.mp h41) (by omega)
    exact (hPrevMatch h40).2
  -- Step 5c: Downward induction from `j = K - 1` down to `0` under `¬ BadRomDagHash`!
  have hDown : ∀ (r : ℕ), r < K →
      ∀ gC : Fin (2 ^ (m - 2)), A.isDChain gC → W gC 2 6 = 1 → W gC 2 12 = Goldilocks.ofNat (K - 1 - r) →
        b2TableOfTrace W (W gC 2 2).toNat =
          Blake2b.compress (refPre (K - 1 - r)) (refBlock (K - 1 - r))
            (128 * (K - 1 - r + 1)).toUInt64 0 (decide (K - 1 - r + 1 = K)) ∧
        packTableBlock (packTableOfTrace W (fun g => A.b2.isSM g 0)) (W gC 2 2).toNat = refBlock (K - 1 - r) := by
    intro r
    induction r with
    | zero =>
      intro hr gC hcC h6C hbC
      have hj : K - 1 - 0 < K := by omega
      have hLast : K - 1 - 0 + 1 = K := by omega
      have hC := hdChainCompress (K - 1 - 0) hj gC hcC h6C hbC
      have hTargetEq : b2TableOfTrace W (W gC 2 2).toNat =
          Blake2b.compress (refPre (K - 1 - 0)) (refBlock (K - 1 - 0))
            (128 * (K - 1 - 0 + 1)).toUInt64 0 (decide (K - 1 - 0 + 1 = K)) := by
        rw [hC.2.2.1 hLast, hPubDig, A.htargetDig,
            blake2b_hashWithInit_eq_chain h0 targetBytes K A.hK_ge (by omega) A.htargetSz]
        have hsub0 : K - 1 - 0 = K - 1 := by omega
        have hLast1 : K - 1 + 1 = K := by omega
        rw [hsub0, hLast1]
        simp only [refPre, refBlock, decide_true]
      have hCompEq := hC.2.2.2.2.symm.trans hTargetEq
      have hBlkEq : packTableBlock (packTableOfTrace W (fun g => A.b2.isSM g 0)) (W gC 2 2).toNat =
          refBlock (K - 1 - 0) := by
        by_contra hne
        apply hNoColl
        refine ⟨gC, hcC, h6C, ?_, ?_, ?_⟩
        · rw [hbC, gl_ofNat_toNat_eq_of_lt (hKord _ hj)]; exact hj
        · rw [hbC, gl_ofNat_toNat_eq_of_lt (hKord _ hj)]; exact Or.inr hne
        · rw [hbC, gl_ofNat_toNat_eq_of_lt (hKord _ hj)]; exact hCompEq
      exact ⟨hTargetEq, hBlkEq⟩
    | succ r ih =>
      intro hr gC hcC h6C hbC
      have hjSuccLt : K - 1 - r < K := by omega
      have hjLt : K - 1 - (r + 1) < K := by omega
      have hjPos : 0 < K - 1 - r := by omega
      have hjSub : K - 1 - r - 1 = K - 1 - (r + 1) := by omega
      obtain ⟨gNext, hcN, h6N, hbN, _, _⟩ := hBlkUniq (K - 1 - r) hjSuccLt
      have hih := ih (by omega) gNext hcN h6N hbN
      have hCN := hdChainCompress (K - 1 - r) hjSuccLt gNext hcN h6N hbN
      have hN40 : W gNext 2 4 = 0 := by
        rcases (A.dChain_romBlk_flags hcN).2.1 with h0' | h1'
        · exact h0'
        · exact absurd (hCN.1.mp h1') (by omega)
      have hNne1 : W gNext 2 4 ≠ 1 := by rw [hN40]; decide
      have hPrevHandle : W gNext 2 3 = W gC 2 2 :=
        hCN.2.2.2.1 hjPos gC hcC h6C (by rw [hjSub]; exact hbC)
      -- Since `¬ BadRomDagHash`, `gNext`'s `hIn` equals `refPre (K - 1 - r)`!
      have hInEq : b2TableOfTrace W (W gC 2 2).toNat = refPre (K - 1 - r) := by
        by_contra hne
        apply hNoColl
        refine ⟨gNext, hcN, h6N, ?_, ?_, ?_⟩
        · rw [hbN, gl_ofNat_toNat_eq_of_lt (hKord _ hjSuccLt)]; exact hjSuccLt
        · rw [hbN, gl_ofNat_toNat_eq_of_lt (hKord _ hjSuccLt)]
          left; simp only [hNne1, ↓reduceIte, hPrevHandle]; exact hne
        · rw [hbN, gl_ofNat_toNat_eq_of_lt (hKord _ hjSuccLt)]
          exact hCN.2.2.2.2.symm.trans hih.1
      have hNotLast : K - 1 - (r + 1) + 1 ≠ K := by omega
      have hRefUnfold : refPre (K - 1 - r) =
          Blake2b.compress (refPre (K - 1 - (r + 1))) (refBlock (K - 1 - (r + 1)))
            (128 * (K - 1 - (r + 1) + 1)).toUInt64 0 (decide (K - 1 - (r + 1) + 1 = K)) := by
        have hstepEq : K - 1 - r = (K - 1 - (r + 1)) + 1 := by omega
        rw [hstepEq]
        simp only [refPre, blake2bChainDigest, hNotLast, decide_false]
      have hTargetEq : b2TableOfTrace W (W gC 2 2).toNat =
          Blake2b.compress (refPre (K - 1 - (r + 1))) (refBlock (K - 1 - (r + 1)))
            (128 * (K - 1 - (r + 1) + 1)).toUInt64 0 (decide (K - 1 - (r + 1) + 1 = K)) :=
        hInEq.trans hRefUnfold
      have hCC := hdChainCompress (K - 1 - (r + 1)) hjLt gC hcC h6C hbC
      have hCompEq := hCC.2.2.2.2.symm.trans hTargetEq
      have hBlkEq : packTableBlock (packTableOfTrace W (fun g => A.b2.isSM g 0)) (W gC 2 2).toNat =
          refBlock (K - 1 - (r + 1)) := by
        by_contra hne
        apply hNoColl
        refine ⟨gC, hcC, h6C, ?_, ?_, ?_⟩
        · rw [hbC, gl_ofNat_toNat_eq_of_lt (hKord _ hjLt)]; exact hjLt
        · rw [hbC, gl_ofNat_toNat_eq_of_lt (hKord _ hjLt)]; exact Or.inr hne
        · rw [hbC, gl_ofNat_toNat_eq_of_lt (hKord _ hjLt)]; exact hCompEq
      exact ⟨hTargetEq, hBlkEq⟩
  -- Step 5d: Extract exact 16-byte word-pair for EVERY `isAuthRow` row `gR`!
  intro gR hgR
  have hIdxLt := A.authRow_idx_lt hgR
  have ⟨hBlkEq, hSlotEq, hBlkLt⟩ := A.authRow_blk_slot_exact hgR
  let j := (W gR 0 4).toNat
  obtain ⟨gC, hcC, h6C, hbC, _, hallR⟩ := hBlkUniq j hBlkLt
  have hSameH : W gR 0 3 = W gC 2 2 := hallR gR hgR (gl_toNat_ofNat_self _).symm
  have hr : K - 1 - j < K := by omega
  have hDownJ := hDown (K - 1 - j) hr gC hcC h6C (by
    have hjEq : K - 1 - (K - 1 - j) = j := by omega
    rw [hjEq]; exact hbC)
  have hPackBlk : packTableBlock (packTableOfTrace W (fun g => A.b2.isSM g 0)) (W gR 0 3).toNat =
      Blake2b.bytesBlock targetBytes (128 * j) := by
    have hjEq : K - 1 - (K - 1 - j) = j := by omega
    rw [hSameH, ← hjEq]; exact hDownJ.2
  have hSlotLt : (W gR 0 5).toNat < 8 := (A.hAuthRow gR hgR).2.1
  have hWords := bytesBlock_slot_words (s := ⟨(W gR 0 5).toNat, hSlotLt⟩) hPackBlk
  have hOffEq : 128 * j + 16 * (W gR 0 5).toNat = 16 * (W gR 0 0).toNat := by omega
  rw [hOffEq] at hWords
  exact ⟨hIdxLt, hBlkEq, hSlotEq, hWords⟩

end SharedAuthTrace

/-! ## 3. Shared `pubEntries` Bridge Helpers (`hop3SignedPubEntries`, `hop4SignedPubEntries`, `hop4WhirVerSignedPubEntriesOpt`) -/

/-- Exact characterization of `pubItems = negSignedPubGlItems pubEntries` for any
`CoreChipAir` v2 (`Hop 3` / `Hop 4`) or `WhirVerAir` (`Hop 4a` / `Hop 4b`) signed boundary array. -/
private theorem digest64SignedPubEntries_gl_list (base : ℕ) (d : Digest64) :
    negSignedPubGlItems (digest64SignedPubEntries base d) =
    (List.finRange 4).map fun k =>
      let (lo0, hi0, lo1, hi1) := digest64PairLimbs d k.val
      (-1, tagPubIo, [Goldilocks.ofNat (base + k.val), lo0, hi0, lo1, hi1]) := by
  unfold negSignedPubGlItems digest64SignedPubEntries digest64PubIoTuples
  rw [Array.toList_map, Array.toList_ofFn, List.ofFn_eq_map, List.map_map, List.map_map]
  refine List.map_congr_left fun k _ => ?_
  fin_cases k <;> rfl

private theorem negSignedPubGlItems_append (a b : Array SignedPubEntry) :
    negSignedPubGlItems (a ++ b) = negSignedPubGlItems a ++ negSignedPubGlItems b := by
  unfold negSignedPubGlItems
  rw [Array.toList_append, List.map_append]

private theorem stmtPubIo_no_romBase (base : ℕ) (hbase : base + 4 ≤ 16) (d : Digest64) :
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

private theorem romDig_filter_head (targetDigest : Digest64) (k : Fin 4) :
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

private theorem romDig_filter_head4 (targetDigest : Digest64) :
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

/-! ## 4. `CoreChipAir` v2 Parametric ROM & `TAG_PUB_IO` Extraction (`CoreAirBusCtx`) -/

/-- Parametric well-formedness predicate for ANY `CoreChipAir` v2 Micro-VM program `prog`. -/
def progWellFormed (prog : Array VmInstr) : Prop :=
  8 ≤ prog.size ∧ prog.size % 8 = 0 ∧ prog.size < pcHaltSentinel ∧
  ∀ i (hi : i < prog.size),
    (prog[i]'hi).op < 256 ∧ (prog[i]'hi).a0 < 256 ∧ (prog[i]'hi).a1 < 256 ∧ (prog[i]'hi).a2 < 256

/-- Extract byte-level `s_Rom` properties (`pc, op, a0..a2, immLo, immHi, slot, blk`). -/
private theorem sRom_row_fields {m : ℕ} {W : Fin (2 ^ (m - 2)) → MacroRow Goldilocks}
    {pubEntries : Array SignedPubEntry} (C : CoreAirBusCtx m W pubEntries)
    {g : Fin (2 ^ (m - 2))} (hg : coreRowModeOf (W g) = .sRom) :
    (W g 0 0).toNat < 65536 ∧ (W g 0 5).toNat < 8 ∧
    W g 0 0 = Goldilocks.ofNat 8 * W g 0 4 + W g 0 5 ∧
    (W g 0 9).toNat < 256 ∧ (W g 0 10).toNat < 256 ∧
    (W g 0 11).toNat < 256 ∧ (W g 0 12).toNat < 256 ∧
    (∀ j : Fin 8, (W g 1 ⟨j.val, by omega⟩).toNat < 256) ∧
    lo32Nat (fun j : Fin 8 => (W g 1 ⟨j.val, by omega⟩).toNat) +
      2 ^ 32 * hi32Nat (fun j : Fin 8 => (W g 1 ⟨j.val, by omega⟩).toNat) < Goldilocks.order := by
  have hsr : selRom (W g) = 1 := (C.mode_iff g).2.2.2.2.2.2.2.2.2.2.2.2.1.mpr hg
  have hres := C.hSRomRes g
  have hxor : ∀ idx : Fin 14,
      (#[W g 0 1, W g 0 2, W g 0 9, W g 0 10, W g 0 11, W g 0 12,
         W g 1 0, W g 1 1, W g 1 2, W g 1 3, W g 1 4, W g 1 5, W g 1 6, W g 1 7][idx.val]'idx.isLt).toNat < 256 := fun idx =>
    (C.hXorSound (List.mem_flatMap.mpr ⟨g, List.mem_finRange g, by
      unfold coreRowBusItems; dsimp only; rw [hg]; unfold sRomBusItems
      let arr : Array Goldilocks := #[W g 0 1, W g 0 2, W g 0 9, W g 0 10, W g 0 11, W g 0 12,
         W g 1 0, W g 1 1, W g 1 2, W g 1 3, W g 1 4, W g 1 5, W g 1 6, W g 1 7]
      refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨⟨idx.val / 2, by omega⟩, List.mem_finRange _, ?_⟩)
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      by_cases hp : idx.val % 2 = 0
      · left; have h2 : 2 * (idx.val / 2) = idx.val := by omega
        have heq : arr[2 * (idx.val / 2)]! = arr[idx.val]'idx.isLt := by rw [h2]; exact getElem!_pos arr idx.val idx.isLt
        change (1, tagXor, [arr[idx.val]'idx.isLt, 0, arr[idx.val]'idx.isLt]) =
          (1, tagXor, [arr[2 * (idx.val / 2)]!, 0, arr[2 * (idx.val / 2)]!])
        rw [heq]
      · right; have h2 : 2 * (idx.val / 2) + 1 = idx.val := by omega
        have heq : arr[2 * (idx.val / 2) + 1]! = arr[idx.val]'idx.isLt := by rw [h2]; exact getElem!_pos arr idx.val idx.isLt
        change (1, tagXor, [arr[idx.val]'idx.isLt, 0, arr[idx.val]'idx.isLt]) =
          (1, tagXor, [arr[2 * (idx.val / 2) + 1]!, 0, arr[2 * (idx.val / 2) + 1]!])
        rw [heq]⟩)).1
  have hb0 : (W g 0 1).toNat < 256 := hxor ⟨0, by decide⟩
  have hb1 : (W g 0 2).toNat < 256 := hxor ⟨1, by decide⟩
  have hop : (W g 0 9).toNat < 256 := hxor ⟨2, by decide⟩
  have ha0 : (W g 0 10).toNat < 256 := hxor ⟨3, by decide⟩
  have ha1 : (W g 0 11).toNat < 256 := hxor ⟨4, by decide⟩
  have ha2 : (W g 0 12).toNat < 256 := hxor ⟨5, by decide⟩
  have hib : ∀ j : Fin 8, (W g 1 ⟨j.val, by omega⟩).toNat < 256 := fun j => by
    fin_cases j
    · exact hxor ⟨6, by decide⟩
    · exact hxor ⟨7, by decide⟩
    · exact hxor ⟨8, by decide⟩
    · exact hxor ⟨9, by decide⟩
    · exact hxor ⟨10, by decide⟩
    · exact hxor ⟨11, by decide⟩
    · exact hxor ⟨12, by decide⟩
    · exact hxor ⟨13, by decide⟩
  have hr0 := gl_mul_eq_zero_of_one hsr (hres _ (by unfold sRomResiduals; exact List.mem_cons_self))
  have hr1 := gl_mul_eq_zero_of_one hsr (hres _ (by unfold sRomResiduals; exact List.mem_cons_of_mem _ List.mem_cons_self))
  have hsb : ∀ c ∈ [W g 0 6, W g 0 7, W g 0 8], c = 0 ∨ c = 1 := fun c hc => by
    have hmul : selRom (W g) * c * (c - 1) = Goldilocks.zero := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl
      · exact hres _ (by unfold sRomResiduals; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      · exact hres _ (by unfold sRomResiduals; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
      · exact hres _ (by unfold sRomResiduals; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
    exact gl_mul_sub_one_eq_zero (gl_mul_eq_zero_of_one hsr (toZMod_injective (by
      have hz := congrArg Goldilocks.toZMod hmul; simpa [Goldilocks.toZMod_mul, mul_assoc] using hz)))
  have hr5 := gl_mul_eq_zero_of_one hsr (hres _ (by
    unfold sRomResiduals
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
  have hr6 := gl_mul_eq_zero_of_one hsr (hres _ (by
    unfold sRomResiduals
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
  have hr7 := hres _ (by
    unfold sRomResiduals
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
  have hpcEq : W g 0 0 = Goldilocks.ofNat ((W g 0 1).toNat + 256 * (W g 0 2).toNat) := by
    apply toZMod_injective
    have hz := congrArg Goldilocks.toZMod hr0
    rw [Goldilocks.toZMod_sub, Goldilocks.toZMod_add, Goldilocks.toZMod_mul, gl_toZMod_zero,
        sub_eq_zero, gl_toZMod_eq_natCast_toNat (W g 0 1), gl_toZMod_eq_natCast_toNat (W g 0 2),
        toZMod_fieldOfNat] at hz
    rw [toZMod_ofNat]; push_cast; exact hz
  have hpcLt : (W g 0 0).toNat < 65536 := by
    rw [hpcEq, gl_ofNat_toNat_eq_of_lt (by unfold Goldilocks.order; omega)]; omega
  have hslotLt : (W g 0 5).toNat < 8 := by
    have hEq5 : W g 0 5 = W g 0 6 + fieldOfNat 2 * W g 0 7 + fieldOfNat 4 * W g 0 8 :=
      gl_toZMod_sub_eq_zero hr5
    rcases hsb (W g 0 6) (by simp) with h6 | h6 <;> rcases hsb (W g 0 7) (by simp) with h7 | h7 <;>
      rcases hsb (W g 0 8) (by simp) with h8 | h8
    all_goals (rw [h6, h7, h8] at hEq5; rw [hEq5]; decide)
  have hblkRel : W g 0 0 = Goldilocks.ofNat 8 * W g 0 4 + W g 0 5 := by
    have h := gl_toZMod_sub_eq_zero hr1
    have h8 : (fieldOfNat 8 : Goldilocks) = Goldilocks.ofNat 8 :=
      toZMod_injective (by rw [toZMod_fieldOfNat, toZMod_ofNat])
    rwa [h8] at h
  have hCanon : lo32Nat (fun j : Fin 8 => (W g 1 ⟨j.val, by omega⟩).toNat) +
      2 ^ 32 * hi32Nat (fun j : Fin 8 => (W g 1 ⟨j.val, by omega⟩).toNat) < Goldilocks.order := by
    let loN := lo32Nat (fun j : Fin 8 => (W g 1 ⟨j.val, by omega⟩).toNat)
    let hiN := hi32Nat (fun j : Fin 8 => (W g 1 ⟨j.val, by omega⟩).toNat)
    have hloLt : loN < 2 ^ 32 := lo32Nat_lt _ hib
    have hhiLt : hiN < 2 ^ 32 := hi32Nat_lt _ hib
    have hloEq : lo32 (fun j : Fin 8 => W g 1 ⟨j.val, by omega⟩) = Goldilocks.ofNat loN :=
      toZMod_injective (by
        rw [toZMod_lo32 (fun j : Fin 8 => W g 1 ⟨j.val, by omega⟩)
              (fun j : Fin 8 => (W g 1 ⟨j.val, by omega⟩).toNat)
              (fun j => by rw [gl_toNat_eq_toZMod_val, ZMod.natCast_zmod_val]), toZMod_ofNat])
    have hhiEq : hi32 (fun j : Fin 8 => W g 1 ⟨j.val, by omega⟩) = Goldilocks.ofNat hiN :=
      toZMod_injective (by
        rw [toZMod_hi32 (fun j : Fin 8 => W g 1 ⟨j.val, by omega⟩)
              (fun j : Fin 8 => (W g 1 ⟨j.val, by omega⟩).toNat)
              (fun j => by rw [gl_toNat_eq_toZMod_val, ZMod.natCast_zmod_val]), toZMod_ofNat])
    have hchk : W g 1 9 = (fieldOfNat 0xFFFFFFFF - Goldilocks.ofNat hiN) * W g 1 8 := by
      have h := (gl_toZMod_sub_eq_zero hr6).symm; rwa [hhiEq] at h
    have hmul0 : Goldilocks.ofNat loN * ((1 : Goldilocks) - W g 1 9) = Goldilocks.zero := by
      have hm0 : selRom (W g) * (lo32 (fun j : Fin 8 => W g 1 ⟨j.val, by omega⟩) * ((1 : Goldilocks) - W g 1 9)) = Goldilocks.zero :=
        toZMod_injective (by
          have hz := congrArg Goldilocks.toZMod hr7
          rw [Goldilocks.toZMod_mul, Goldilocks.toZMod_mul] at hz ⊢
          rwa [← mul_assoc])
      have hm := gl_mul_eq_zero_of_one hsr hm0
      rwa [hloEq] at hm
    by_contra hge
    have hhiMax : hiN = 0xFFFFFFFF := by unfold Goldilocks.order at hge; omega
    have hloPos : 1 ≤ loN := by unfold Goldilocks.order at hge; omega
    have hchk0 : W g 1 9 = 0 := by
      rw [hchk, hhiMax]
      exact toZMod_injective (by
        rw [Goldilocks.toZMod_mul, Goldilocks.toZMod_sub, toZMod_fieldOfNat, toZMod_ofNat,
            sub_self, zero_mul, Goldilocks.toZMod_zero])
    rw [hchk0] at hmul0
    have hloZ : Goldilocks.ofNat loN = Goldilocks.ofNat 0 := toZMod_injective (by
      have hz := congrArg Goldilocks.toZMod hmul0
      simpa [Goldilocks.toZMod_mul, Goldilocks.toZMod_sub, Goldilocks.toZMod_one,
             Goldilocks.toZMod_zero, gl_toZMod_zero, toZMod_ofNat] using hz)
    have hlo0 := gl_ofNat_inj_of_lt (by unfold Goldilocks.order; omega)
      (by unfold Goldilocks.order; decide) hloZ
    omega
  exact ⟨hpcLt, hslotLt, hblkRel, hop, ha0, ha1, ha2, hib, hCanon⟩

/-- Instantiate `SharedAuthTrace` for `CoreAirBusCtx` (works for BOTH `hop3SignedPubEntries` AND
`hop4SignedPubEntries` via a clean `pubIo` / `pubEntries` witness!). -/
def CoreAirBusCtx.toSharedAuth {m : ℕ} {W : Fin (2 ^ (m - 2)) → MacroRow Goldilocks}
    {pubEntries : Array SignedPubEntry} (C : CoreAirBusCtx m W pubEntries)
    (cfg : CoreProgramConfig) (prog : Array VmInstr) (pubIo : PubIoMap)
    (hProgWf : progWellFormed prog)
    (hCfgDig : cfg.progRomDigest64 = progRomDigest64 prog)
    (hPubRomChain : (negSignedPubGlItems pubEntries).filter (fun it => decide (it.2.1 = tagRomChain)) =
      [(1, tagRomChain, [0]), (-1, tagRomChain, [Goldilocks.ofNat (8 * (prog.size / 8))])])
    (hPubIoItems :
      (∀ it ∈ negSignedPubGlItems pubEntries, it.2.1 = tagPubIo → it.1 = -1) ∧
      (∀ k : Fin 4,
        let (lo0, hi0, lo1, hi1) := digest64PairLimbs cfg.progRomDigest64 k.val
        (negSignedPubGlItems pubEntries).filter
          (fun it => decide (it.2.1 = tagPubIo ∧ it.2.2.head? = some (Goldilocks.ofNat (romIoBaseFixed + k.val)))) =
          [(-1, tagPubIo, [Goldilocks.ofNat (romIoBaseFixed + k.val), lo0, hi0, lo1, hi1])]) ∧
      ((negSignedPubGlItems pubEntries).filter
          (fun it => decide (it.2.1 = tagPubIo ∧ it.2.2.head? = some (Goldilocks.ofNat (romIoBaseFixed + 4)))) =
        [(-1, tagPubIo, [Goldilocks.ofNat (romIoBaseFixed + 4), Goldilocks.ofNat (prog.size / 8 - 1), 0, 0, 0])]) ∧
      (∀ idx v0 v1 v2 v3 : Goldilocks,
        (-1, tagPubIo, [idx, v0, v1, v2, v3]) ∈ negSignedPubGlItems pubEntries →
        (∀ k : Fin 5, idx ≠ Goldilocks.ofNat (romIoBaseFixed + k.val)) →
        pubIo idx.toNat = some (v0, v1, v2, v3))) :
    SharedAuthTrace m W (coreRowBusItems W) (negSignedPubGlItems pubEntries)
      pubIo (encodeRomBytes prog) cfg.progRomDigest64 (prog.size / 8) where
  b2 := C.toSharedBlake2b
  hK_ge := by have := hProgWf.1; omega
  hK_lt := by have := hProgWf.2.1; have := hProgWf.2.2.1; omega
  htargetSz := by rw [encodeRomBytes_size]; have := hProgWf.2.1; omega
  htargetDig := by
    rw [hCfgDig]; rfl
  isAuthRow := fun g => coreRowModeOf (W g) = .sRom
  isDChain := fun g => coreRowModeOf (W g) = .dChain
  isDPub := fun g => coreRowModeOf (W g) = .dPub
  hAuthRow := fun g hg => by
    have hf := sRom_row_fields C hg
    refine ⟨hf.1, hf.2.1, hf.2.2.1, ?_, ?_⟩
    · unfold coreRowBusItems; dsimp only; rw [hg]; unfold sRomBusItems
      rw [List.filter_append, List.filter_eq_nil_iff.mpr (fun it hit => by
          rcases List.mem_flatMap.mp hit with ⟨_, _, hm⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl <;> simp [tagXor, tagRomChain]), List.nil_append]
      simp [tagRomChain, tagRomBlkAuth, tagU64Pack, tagRom]
    · unfold coreRowBusItems; dsimp only; rw [hg]; unfold sRomBusItems
      rw [List.filter_append, List.filter_eq_nil_iff.mpr (fun it hit => by
          rcases List.mem_flatMap.mp hit with ⟨_, _, hm⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl <;> simp [tagXor, tagRomBlkAuth]), List.nil_append]
      simp [tagRomChain, tagRomBlkAuth, tagU64Pack, tagRom]
  hDChain := fun g hg =>
    ⟨by unfold coreRowBusItems; dsimp only; rw [hg],
     selDChain (W g), (C.mode_iff g).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.mpr hg, C.hDChainRes g⟩
  hDPub := fun g hg => by unfold coreRowBusItems; dsimp only; rw [hg]
  hDisjAuthChain := fun g ⟨h1, h2⟩ => by rw [h1] at h2; cases h2
  hDisjAuthPub := fun g ⟨h1, h2⟩ => by rw [h1] at h2; cases h2
  hDisjChainPub := fun g ⟨h1, h2⟩ => by rw [h1] at h2; cases h2
  hRomChainOther := fun g hne => by
    rw [List.filter_eq_nil_iff]
    intro it hit; simp only [decide_eq_true_eq]
    unfold coreRowBusItems at hit; dsimp only at hit
    cases hmd : coreRowModeOf (W g) <;> rw [hmd] at hit
    · exact glBusInTags_ne (gCallBusItems_inTags _ _ _) (by decide) hit
    · exact glBusInTags_ne (b2InitBusItems_inTags _ _) (by decide) hit
    · exact glBusInTags_ne (b2FinBusItems_inTags _ _ _) (by decide) hit
    · exact glBusInTags_ne (tableBusItems_inTags _ _) (by decide) hit
    · exact glBusInTags_ne (cpuAluBusItems_inTags _) (by decide) hit
    · exact glBusInTags_ne (cpuMemExtBusItems_inTags _) (by decide) hit
    · exact glBusInTags_ne (cpuIoBusItems_inTags _) (by decide) hit
    · exact absurd hmd hne
    · exact glBusInTags_ne (sMemBusItems_inTags _) (by decide) hit
    · exact glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hit
    · exact glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hit
    · exact glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hit
    · exact glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hit
    · exact glBusInTags_ne (dMerkleBusItems_inTags _) (by decide) hit
    · exact glBusInTags_ne (dPackBusItems_inTags _) (by decide) hit
    · exact glBusInTags_ne (dChainBusItems_inTags _) (by decide) hit
    · exact glBusInTags_ne (dPubBusItems_inTags _) (by decide) hit
  hRomBlkOther := fun g hna hnc => by
    rw [List.filter_eq_nil_iff]
    intro it hit; simp only [decide_eq_true_eq]
    unfold coreRowBusItems at hit; dsimp only at hit
    cases hmd : coreRowModeOf (W g) <;> rw [hmd] at hit
    · exact glBusInTags_ne (gCallBusItems_inTags _ _ _) (by decide) hit
    · exact glBusInTags_ne (b2InitBusItems_inTags _ _) (by decide) hit
    · exact glBusInTags_ne (b2FinBusItems_inTags _ _ _) (by decide) hit
    · exact glBusInTags_ne (tableBusItems_inTags _ _) (by decide) hit
    · exact glBusInTags_ne (cpuAluBusItems_inTags _) (by decide) hit
    · exact glBusInTags_ne (cpuMemExtBusItems_inTags _) (by decide) hit
    · exact glBusInTags_ne (cpuIoBusItems_inTags _) (by decide) hit
    · exact absurd hmd hna
    · exact glBusInTags_ne (sMemBusItems_inTags _) (by decide) hit
    · exact glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hit
    · exact glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hit
    · exact glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hit
    · exact glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hit
    · exact glBusInTags_ne (dMerkleBusItems_inTags _) (by decide) hit
    · exact glBusInTags_ne (dPackBusItems_inTags _) (by decide) hit
    · exact absurd hmd hnc
    · exact glBusInTags_ne (dPubBusItems_inTags _) (by decide) hit
  hRomHashOther := fun g hnc hnp => by
    rw [List.filter_eq_nil_iff]
    intro it hit; simp only [decide_eq_true_eq]
    unfold coreRowBusItems at hit; dsimp only at hit
    cases hmd : coreRowModeOf (W g) <;> rw [hmd] at hit
    · exact glBusInTags_ne (gCallBusItems_inTags _ _ _) (by decide) hit
    · exact glBusInTags_ne (b2InitBusItems_inTags _ _) (by decide) hit
    · exact glBusInTags_ne (b2FinBusItems_inTags _ _ _) (by decide) hit
    · exact glBusInTags_ne (tableBusItems_inTags _ _) (by decide) hit
    · exact glBusInTags_ne (cpuAluBusItems_inTags _) (by decide) hit
    · exact glBusInTags_ne (cpuMemExtBusItems_inTags _) (by decide) hit
    · exact glBusInTags_ne (cpuIoBusItems_inTags _) (by decide) hit
    · exact glBusInTags_ne (sRomBusItems_inTags _) (by decide) hit
    · exact glBusInTags_ne (sMemBusItems_inTags _) (by decide) hit
    · exact glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hit
    · exact glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hit
    · exact glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hit
    · exact glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hit
    · exact glBusInTags_ne (dMerkleBusItems_inTags _) (by decide) hit
    · exact glBusInTags_ne (dPackBusItems_inTags _) (by decide) hit
    · exact absurd hmd hnc
    · exact absurd hmd hnp
  hPubIoOther := fun g hnp it hit htag => by
    unfold coreRowBusItems at hit; dsimp only at hit
    cases hmd : coreRowModeOf (W g) <;> rw [hmd] at hit
    · exact absurd htag (glBusInTags_ne (gCallBusItems_inTags _ _ _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (b2InitBusItems_inTags _ _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (b2FinBusItems_inTags _ _ _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (tableBusItems_inTags _ _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (cpuAluBusItems_inTags _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (cpuMemExtBusItems_inTags _) (by decide) hit)
    · unfold cpuIoBusItems cpuSharedBusItems at hit
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hit
      rcases hit with (rfl | rfl | rfl | rfl | rfl | rfl) |
        (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      all_goals try (dsimp only at htag; exact absurd htag (by decide))
      have hio := (C.mode_iff g).2.2.2.2.2.2.2.2.2.2.2.1.mpr hmd
      have hb : selCpuIo (W g) * W g 2 0 * (W g 2 0 - 1) = Goldilocks.zero :=
        C.hCpuIoRes g _ (by
          unfold cpuIoResiduals
          exact List.mem_append_left _ (List.mem_map.mpr ⟨⟨0, by decide⟩, List.mem_finRange _, rfl⟩))
      exact gl_mul_sub_one_eq_zero (gl_mul_eq_zero_of_one hio (toZMod_injective (by
        have hz := congrArg Goldilocks.toZMod hb; simpa [Goldilocks.toZMod_mul, mul_assoc] using hz)))
    · exact absurd htag (glBusInTags_ne (sRomBusItems_inTags _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (sMemBusItems_inTags _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (dMerkleBusItems_inTags _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (dPackBusItems_inTags _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (dChainBusItems_inTags _) (by decide) hit)
    · exact absurd hmd hnp
  hPubRomChain := hPubRomChain
  hPubNoRomBlk := fun it hit => by
    rcases C.pubItems_tag hit with h | h | h | h <;> rw [h] <;> decide
  hPubNoRomHash := fun it hit => by
    rcases C.pubItems_tag hit with h | h | h | h <;> rw [h] <;> decide
  hPubIoItems := hPubIoItems

/-- Helper: verify `SharedAuthTrace` `pubItems` hypotheses for `hop3SignedPubEntries`! -/
theorem hop3SignedPubEntries_auth_spec (cfg : CoreProgramConfig) (innerVk claim : Digest64)
    (hLenMod : cfg.romLen % 8 = 0) :
    let pubEntries := hop3SignedPubEntries cfg innerVk claim
    (negSignedPubGlItems pubEntries).filter (fun it => decide (it.2.1 = tagRomChain)) =
      [(1, tagRomChain, [0]), (-1, tagRomChain, [Goldilocks.ofNat (8 * (cfg.romLen / 8))])] ∧
    (∀ it ∈ negSignedPubGlItems pubEntries, it.2.1 = tagPubIo → it.1 = -1) ∧
    (∀ k : Fin 4,
      let (lo0, hi0, lo1, hi1) := digest64PairLimbs cfg.progRomDigest64 k.val
      (negSignedPubGlItems pubEntries).filter
        (fun it => decide (it.2.1 = tagPubIo ∧ it.2.2.head? = some (Goldilocks.ofNat (romIoBaseFixed + k.val)))) =
        [(-1, tagPubIo, [Goldilocks.ofNat (romIoBaseFixed + k.val), lo0, hi0, lo1, hi1])]) ∧
    ((negSignedPubGlItems pubEntries).filter
        (fun it => decide (it.2.1 = tagPubIo ∧ it.2.2.head? = some (Goldilocks.ofNat (romIoBaseFixed + 4)))) =
      [(-1, tagPubIo, [Goldilocks.ofNat (romIoBaseFixed + 4), Goldilocks.ofNat (cfg.romLen / 8 - 1), 0, 0, 0])]) ∧
    (∀ idx v0 v1 v2 v3 : Goldilocks,
      (-1, tagPubIo, [idx, v0, v1, v2, v3]) ∈ negSignedPubGlItems pubEntries →
      (∀ k : Fin 5, idx ≠ Goldilocks.ofNat (romIoBaseFixed + k.val)) →
      hop3PubIoMap innerVk claim idx.toNat = some (v0, v1, v2, v3)) := by
  have h8k : 8 * (cfg.romLen / 8) = cfg.romLen := by omega
  have hstmt0 := stmtPubIo_no_romBase 0 (by decide) innerVk
  have hstmt4 := stmtPubIo_no_romBase 4 (by decide) claim
  have hfiltStmt : ∀ (base : ℕ) (hbase : base + 4 ≤ 16) (d : Digest64) (kf : Fin 5),
      (negSignedPubGlItems (digest64SignedPubEntries base d)).filter
        (fun it => decide (it.2.1 = tagPubIo ∧ it.2.2.head? = some (Goldilocks.ofNat (romIoBaseFixed + kf.val)))) = [] := by
    intro base hbase d kf
    rw [List.filter_eq_nil_iff]
    intro it hit; simp only [decide_eq_true_eq, not_and]
    intro _; exact (stmtPubIo_no_romBase base hbase d it hit).2.2.1 kf
  have hfiltStmtTag : ∀ (base : ℕ) (d : Digest64) (t : ℕ), t ≠ tagPubIo →
      (negSignedPubGlItems (digest64SignedPubEntries base d)).filter (fun it => decide (it.2.1 = t)) = [] := by
    intro base d t hne
    rw [digest64SignedPubEntries_gl_list, List.filter_eq_nil_iff]
    intro it hit; rcases List.mem_map.mp hit with ⟨_, _, rfl⟩; simp [hne.symm]
  have hne4k : ∀ k : Fin 4, Goldilocks.ofNat (romIoBaseFixed + 4) ≠ Goldilocks.ofNat (romIoBaseFixed + k.val) := fun k heq => by
    have hn := gl_ofNat_inj_of_lt
      (by unfold romIoBaseFixed Goldilocks.order; decide)
      (by unfold romIoBaseFixed Goldilocks.order; omega) heq
    have := k.isLt; omega
  have hexpand : negSignedPubGlItems (hop3SignedPubEntries cfg innerVk claim) =
      negSignedPubGlItems (digest64SignedPubEntries 0 innerVk) ++
      negSignedPubGlItems (digest64SignedPubEntries 4 claim) ++
      negSignedPubGlItems (digest64SignedPubEntries romIoBaseFixed cfg.progRomDigest64) ++
      [(-1, tagPubIo, [Goldilocks.ofNat (romIoBaseFixed + 4), Goldilocks.ofNat (cfg.romLen / 8 - 1), 0, 0, 0]),
       (1, tagCpuExec, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
       (-1, tagCpuExec, [0, Goldilocks.ofNat pcHaltSentinel, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
       (1, tagRomChain, [0]),
       (-1, tagRomChain, [Goldilocks.ofNat cfg.romLen]),
       (1, tagMemInit, [0]),
       (-1, tagMemInit, [Goldilocks.ofNat cfg.memSize])] := by
    unfold hop3SignedPubEntries microVmBoundaryEntries
    simp only [negSignedPubGlItems_append, List.append_assoc]
    rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hexpand, h8k]
    simp only [List.filter_append, hfiltStmtTag _ _ tagRomChain (by decide), List.nil_append]
    simp [tagPubIo, tagCpuExec, tagRomChain, tagMemInit]
  · rw [hexpand]; intro it hit htag
    simp only [List.mem_append] at hit
    rcases hit with ((h1 | h2) | h3) | h4
    · exact (hstmt0 it h1).1
    · exact (hstmt4 it h2).1
    · rw [digest64SignedPubEntries_gl_list] at h3
      rcases List.mem_map.mp h3 with ⟨_, _, rfl⟩; rfl
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h4
      rcases h4 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | rfl | (dsimp only at htag; exact absurd htag (by decide))
  · intro k; rw [hexpand]
    simp only [List.filter_append, hfiltStmt 0 (by decide) innerVk ⟨k.val, by omega⟩,
      hfiltStmt 4 (by decide) claim ⟨k.val, by omega⟩, romDig_filter_head cfg.progRomDigest64 k,
      List.nil_append]
    simp [tagPubIo, tagCpuExec, tagRomChain, tagMemInit, hne4k k]
  · rw [hexpand]
    simp only [List.filter_append, hfiltStmt 0 (by decide) innerVk ⟨4, by decide⟩,
      hfiltStmt 4 (by decide) claim ⟨4, by decide⟩, romDig_filter_head4 cfg.progRomDigest64,
      List.nil_append]
    simp [tagPubIo, tagCpuExec, tagRomChain, tagMemInit]
  · intro idx v0 v1 v2 v3 hit hnoRom
    rw [hexpand] at hit
    simp only [List.mem_append] at hit
    rcases hit with ((h1 | h2) | h3) | h4
    · have hs := (hstmt0 _ h1).2.2.2 idx v0 v1 v2 v3 rfl
      unfold hop3PubIoMap
      have hlt4 : idx.toNat < 4 := hs.2.1
      simp only [hlt4, ↓reduceIte, Nat.sub_zero] at hs ⊢
      rw [hs.2.2]
    · have hs := (hstmt4 _ h2).2.2.2 idx v0 v1 v2 v3 rfl
      unfold hop3PubIoMap
      have hge4 : ¬ idx.toNat < 4 := by omega
      have hlt8 : idx.toNat < 8 := hs.2.1
      simp only [hge4, hlt8, ↓reduceIte]
      rw [hs.2.2]
    · rw [digest64SignedPubEntries_gl_list] at h3
      rcases List.mem_map.mp h3 with ⟨k, _, heq⟩
      have hidx := (List.cons.inj (Prod.mk.inj (Prod.mk.inj heq).2).2).1
      exact absurd hidx.symm (hnoRom ⟨k.val, by omega⟩)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h4
      rcases h4 with h | h | h | h | h | h | h
      · have hidx := (List.cons.inj (Prod.mk.inj (Prod.mk.inj h).2).2).1
        exact absurd hidx.symm (hnoRom ⟨4, by decide⟩).symm
      all_goals (have htag := congrArg (fun x : GlBusItem => x.2.1) h; dsimp only at htag; exact absurd htag (by decide))

private theorem rom_pack_word0_eq_u64OfHalves (op a0 a1 a2 pc : ℕ)
    (hop : op < 256) (ha0 : a0 < 256) (ha1 : a1 < 256) (ha2 : a2 < 256) (hpc : pc < 2 ^ 32) :
    ((op % 256).toUInt64 ||| ((a0 % 256).toUInt64 <<< (8 : UInt64)) |||
      ((a1 % 256).toUInt64 <<< (16 : UInt64)) ||| ((a2 % 256).toUInt64 <<< (24 : UInt64)) |||
      ((pc % 2 ^ 32).toUInt64 <<< (32 : UInt64))) =
    u64OfHalves (op + 256 * a0 + 65536 * a1 + 16777216 * a2) pc := by
  have hLoLt : op + 256 * a0 + 65536 * a1 + 16777216 * a2 < 2 ^ 32 := by omega
  rw [Nat.mod_eq_of_lt hop, Nat.mod_eq_of_lt ha0, Nat.mod_eq_of_lt ha1, Nat.mod_eq_of_lt ha2,
      Nat.mod_eq_of_lt hpc, u64OfHalves_eq_or_shl32 hLoLt hpc]
  apply congrArg (fun x : UInt64 => x ||| (pc.toUInt64 <<< (32 : UInt64)))
  apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
  change (op.toUInt64 ||| (a0.toUInt64 <<< (8 : UInt64)) |||
      (a1.toUInt64 <<< (16 : UInt64)) ||| (a2.toUInt64 <<< (24 : UInt64))).toNat =
    (op + 256 * a0 + 65536 * a1 + 16777216 * a2).toUInt64.toNat
  have hsh8 : ∀ (x s : ℕ), x < 256 → s < 32 → (x.toUInt64 <<< s.toUInt64).toNat = x <<< s := fun x s hx hs => by
    have hsT : s.toUInt64.toNat % 64 = s := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : s < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
    have hmulLt : x * 2 ^ s < 2 ^ 64 := by
      have hp : 2 ^ s ≤ 2 ^ 31 := Nat.pow_le_pow_right (by decide) (by omega)
      have h1 : x * 2 ^ s ≤ 255 * 2 ^ 31 := Nat.mul_le_mul (by omega) hp
      omega
    rw [UInt64.toNat_shiftLeft, hsT, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : x < 2 ^ 64),
        Nat.shiftLeft_eq, Nat.mod_eq_of_lt hmulLt, ← Nat.shiftLeft_eq]
  rw [UInt64.toNat_or, UInt64.toNat_or, UInt64.toNat_or,
      UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : op < 2 ^ 64),
      UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : op + 256 * a0 + 65536 * a1 + 16777216 * a2 < 2 ^ 64),
      show (8 : UInt64) = (8 : ℕ).toUInt64 from rfl,
      show (16 : UInt64) = (16 : ℕ).toUInt64 from rfl,
      show (24 : UInt64) = (24 : ℕ).toUInt64 from rfl,
      hsh8 a0 8 ha0 (by decide), hsh8 a1 16 ha1 (by decide), hsh8 a2 24 ha2 (by decide)]
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or,
      Nat.testBit_shiftLeft, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft]
  have hb : ∀ (x : ℕ) (k : ℕ), x < 2 ^ 8 → (8 ≤ k → x.testBit k = false) := fun x k hx hk =>
    Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) hk))
  have hsplit : ∀ (x y j : ℕ), x < 2 ^ 8 → (x + 2 ^ 8 * y).testBit j =
      if j < 8 then x.testBit j else y.testBit (j - 8) := fun x y j hx => by
    rw [Nat.testBit_eq_decide_div_mod_eq]
    by_cases hj : j < 8
    · simp only [hj, ↓reduceIte, Nat.testBit_eq_decide_div_mod_eq]
      have hdiv : (x + 2 ^ 8 * y) / 2 ^ j = x / 2 ^ j + y * 2 ^ (8 - j) := by
        have : 2 ^ 8 * y = (y * 2 ^ (8 - j)) * 2 ^ j := by
          rw [Nat.mul_assoc, ← Nat.pow_add, show 8 - j + j = 8 by omega, Nat.mul_comm]
        rw [this, Nat.add_mul_div_right _ _ (Nat.two_pow_pos j)]
      have hev : 2 ^ (8 - j) % 2 = 0 := by
        have : 2 ^ (8 - j) = 2 * 2 ^ (8 - j - 1) := by
          conv_lhs => rw [show 8 - j = (8 - j - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
        rw [this]; omega
      rw [hdiv, Nat.add_mod, Nat.mul_mod, hev, Nat.mul_zero, Nat.zero_mod, Nat.add_zero, Nat.mod_mod]
    · simp only [hj, ↓reduceIte, Nat.testBit_eq_decide_div_mod_eq]
      have hdiv : (x + 2 ^ 8 * y) / 2 ^ j = y / 2 ^ (j - 8) := by
        rw [show 2 ^ j = 2 ^ 8 * 2 ^ (j - 8) by rw [← Nat.pow_add, show 8 + (j - 8) = j by omega],
            ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by decide : 0 < 2 ^ 8),
            Nat.div_eq_of_lt hx, Nat.zero_add]
      rw [hdiv]
  have h0 : op + 256 * a0 + 65536 * a1 + 16777216 * a2 =
      op + 2 ^ 8 * (a0 + 2 ^ 8 * (a1 + 2 ^ 8 * a2)) := by omega
  rw [h0, hsplit _ _ i hop]
  by_cases c1 : i < 8
  · simp [c1, show ¬ 8 ≤ i by omega, show ¬ 16 ≤ i by omega, show ¬ 24 ≤ i by omega]
  · simp only [c1, ↓reduceIte, hb op i hop (by omega), Bool.false_or]
    rw [hsplit _ _ (i - 8) ha0]
    by_cases c2 : i < 16
    · simp [show i - 8 < 8 by omega, show 8 ≤ i by omega, show ¬ 16 ≤ i by omega, show ¬ 24 ≤ i by omega]
    · simp only [show ¬ i - 8 < 8 by omega, ↓reduceIte, hb a0 (i - 8) ha0 (by omega),
        show 8 ≤ i by omega, decide_true, Bool.and_false, Bool.false_or, show i - 8 - 8 = i - 16 by omega]
      rw [hsplit _ _ (i - 16) ha1]
      by_cases c3 : i < 24
      · simp [show i - 16 < 8 by omega, show 16 ≤ i by omega, show ¬ 24 ≤ i by omega]
      · simp [show ¬ i - 16 < 8 by omega, hb a1 (i - 16) ha1 (by omega),
          show 16 ≤ i by omega, show 24 ≤ i by omega, show i - 16 - 8 = i - 24 by omega]

private theorem core_tagRom_find_sRom {m : ℕ} {W : Fin (2 ^ (m - 2)) → MacroRow Goldilocks}
    {pubEntries : Array SignedPubEntry} (C : CoreAirBusCtx m W pubEntries)
    {pc op a0 a1 a2 imm : Goldilocks}
    (hex : (1, tagRom, [pc, op, a0, a1, a2, imm]) ∈ coreTraceBusItems W) :
    ∃ gR : Fin (2 ^ (m - 2)), coreRowModeOf (W gR) = .sRom ∧
      W gR 0 0 = pc ∧ W gR 0 9 = op ∧ W gR 0 10 = a0 ∧ W gR 0 11 = a1 ∧ W gR 0 12 = a2 ∧
      lo32 (fun j : Fin 8 => W gR 1 ⟨j.val, by omega⟩) +
        Goldilocks.ofNat (2 ^ 32) * hi32 (fun j : Fin 8 => W gR 1 ⟨j.val, by omega⟩) = imm := by
  let T := C.toSharedBlake2b
  have h1_ne0 : (1 : Goldilocks) ≠ 0 := by decide
  have h1_nat : (1 : Goldilocks).toNat = 1 := by decide
  obtain ⟨it, _, htag, hvals, gR, hgR, hmemR⟩ :=
    glBus_exists_server_of_const_client T.hwt T.hbal tagRom (by decide)
      [pc, op, a0, a1, a2, imm] rfl (1 : Goldilocks) h1_ne0
      (fun it => ∃ g : Fin (2 ^ (m - 2)), coreRowModeOf (W g) = .sRom ∧ it ∈ coreRowBusItems W g)
      (Or.inl (by rw [h1_nat, one_mul]; exact T.bus_length_lt))
      ⟨_, List.mem_append_left _ hex, rfl, rfl, rfl⟩
      (fun it hit htag _ => by
        rcases List.mem_append.mp hit with htr | hpub
        · rcases List.mem_flatMap.mp htr with ⟨g, _, hm⟩
          have hm0 := hm
          unfold coreRowBusItems at hm; dsimp only at hm
          cases hmd : coreRowModeOf (W g) <;> rw [hmd] at hm
          · exact absurd htag (glBusInTags_ne (gCallBusItems_inTags _ _ _) (by decide) hm)
          · exact absurd htag (glBusInTags_ne (b2InitBusItems_inTags _ _) (by decide) hm)
          · exact absurd htag (glBusInTags_ne (b2FinBusItems_inTags _ _ _) (by decide) hm)
          · exact absurd htag (glBusInTags_ne (tableBusItems_inTags _ _) (by decide) hm)
          · unfold cpuAluBusItems cpuSharedBusItems at hm
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
            rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
            · dsimp only at htag; exact absurd htag (by decide)
            · dsimp only at htag; exact absurd htag (by decide)
            · exact Or.inl rfl
            · dsimp only at htag; exact absurd htag (by decide)
            · dsimp only at htag; exact absurd htag (by decide)
            · dsimp only at htag; exact absurd htag (by decide)
          · unfold cpuMemExtBusItems at hm
            rcases List.mem_append.mp hm with hL | hR
            · unfold cpuSharedBusItems at hL
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
              rcases hL with rfl | rfl | rfl | rfl | rfl | rfl
              · dsimp only at htag; exact absurd htag (by decide)
              · dsimp only at htag; exact absurd htag (by decide)
              · exact Or.inl rfl
              · dsimp only at htag; exact absurd htag (by decide)
              · dsimp only at htag; exact absurd htag (by decide)
              · dsimp only at htag; exact absurd htag (by decide)
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hR
              rcases hR with rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only at htag; exact absurd htag (by decide))
          · unfold cpuIoBusItems at hm
            rcases List.mem_append.mp hm with hL | hR
            · unfold cpuSharedBusItems at hL
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
              rcases hL with rfl | rfl | rfl | rfl | rfl | rfl
              · dsimp only at htag; exact absurd htag (by decide)
              · dsimp only at htag; exact absurd htag (by decide)
              · exact Or.inl rfl
              · dsimp only at htag; exact absurd htag (by decide)
              · dsimp only at htag; exact absurd htag (by decide)
              · dsimp only at htag; exact absurd htag (by decide)
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hR
              rcases hR with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only at htag; exact absurd htag (by decide))
          · exact Or.inr (Or.inr ⟨g, hmd, hm0⟩)
          · exact absurd htag (glBusInTags_ne (sMemBusItems_inTags _) (by decide) hm)
          · exact absurd htag (glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hm)
          · exact absurd htag (glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hm)
          · exact absurd htag (glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hm)
          · exact absurd htag (glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hm)
          · exact absurd htag (glBusInTags_ne (dMerkleBusItems_inTags _) (by decide) hm)
          · exact absurd htag (glBusInTags_ne (dPackBusItems_inTags _) (by decide) hm)
          · exact absurd htag (glBusInTags_ne (dChainBusItems_inTags _) (by decide) hm)
          · exact absurd htag (glBusInTags_ne (dPubBusItems_inTags _) (by decide) hm)
        · rcases C.pubItems_tag hpub with h | h | h | h <;> rw [h] at htag <;> exact absurd htag (by decide))
  unfold coreRowBusItems at hmemR; dsimp only at hmemR; rw [hgR] at hmemR
  unfold sRomBusItems at hmemR
  simp only [List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hmemR
  rcases hmemR with ⟨_, _, rfl | rfl⟩ | (rfl | rfl | rfl | rfl | rfl)
  all_goals try (dsimp only at htag; exact absurd htag (by decide))
  dsimp only at hvals
  rcases List.cons.inj hvals with ⟨epc, hvals⟩
  rcases List.cons.inj hvals with ⟨eop, hvals⟩
  rcases List.cons.inj hvals with ⟨ea0, hvals⟩
  rcases List.cons.inj hvals with ⟨ea1, hvals⟩
  rcases List.cons.inj hvals with ⟨ea2, hvals⟩
  rcases List.cons.inj hvals with ⟨eimm, _⟩
  exact ⟨gR, hgR, epc, eop, ea0, ea1, ea2, eimm⟩

private theorem core_sRom_hBlk_lt {m : ℕ} {W : Fin (2 ^ (m - 2)) → MacroRow Goldilocks}
    {cfg : CoreProgramConfig} {innerVk claim : Digest64}
    (C : CoreAirBusCtx m W (hop3SignedPubEntries cfg innerVk claim))
    (prog : Array VmInstr) (hProgWf : progWellFormed prog)
    (hCfgLen : cfg.romLen = prog.size) (hCfgDig : cfg.progRomDigest64 = progRomDigest64 prog)
    {gR : Fin (2 ^ (m - 2))} (hgR : coreRowModeOf (W gR) = .sRom) :
    (W gR 0 3).toNat < 2 ^ (m - 4) := by
  classical
  have hSpec := hop3SignedPubEntries_auth_spec cfg innerVk claim (by rw [hCfgLen]; exact hProgWf.2.1)
  rw [hCfgLen] at hSpec
  let A := C.toSharedAuth cfg prog (hop3PubIoMap innerVk claim) hProgWf hCfgDig hSpec.1 hSpec.2
  let T := C.toSharedBlake2b
  have hcnt := A.romBlkAuth_count_eq (W gR 0 3) (W gR 0 4)
  dsimp only at hcnt
  have haPos : 0 < ((List.finRange (2 ^ (m - 2))).filter fun g =>
      decide (A.isAuthRow g ∧ W g 0 3 = W gR 0 3 ∧ W g 0 4 = W gR 0 4)).length :=
    List.length_pos_of_mem (List.mem_filter.mpr ⟨List.mem_finRange gR, decide_eq_true ⟨hgR, rfl, rfl⟩⟩)
  have hcPos : 0 < ((List.finRange (2 ^ (m - 2))).filter fun g =>
      decide (A.isDChain g ∧ W g 2 6 = 1 ∧ W g 2 2 = W gR 0 3 ∧ W g 2 12 = W gR 0 4)).length := by
    omega
  obtain ⟨gC, hgC⟩ := List.length_pos_iff_exists_mem.mp hcPos
  obtain ⟨hcC, h6C, hhC, _⟩ := of_decide_eq_true (List.mem_filter.mp hgC).2
  have h7C := (dChainResidualsWith_rom_blk_sound (W gC) ((C.mode_iff gC).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.mpr hcC) (C.hDChainRes gC) h6C).1
  have hIn0 : (-1, tagB2In, [W gC 2 2, Goldilocks.ofNat 0, 0, W gC 0 0, W gC 0 1, W gC 2 0, W gC 2 1]) ∈
      (List.finRange (2 ^ (m - 2))).flatMap (coreRowBusItems W) :=
    List.mem_flatMap.mpr ⟨gC, List.mem_finRange gC, by
      unfold coreRowBusItems; dsimp only; rw [hcC]; unfold dChainBusItems
      refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_left _
          (List.mem_flatMap.mpr ⟨⟨0, by decide⟩, List.mem_finRange _, ?_⟩)))))
      simp [h7C]⟩
  have hm1_ne0 : (-1 : Goldilocks) ≠ 0 := by decide
  have hm1_neg : -(-1 : Goldilocks) = 1 := by decide
  obtain ⟨itB, _, htagB, hvalsB, gBI, hgBI, hmemBI⟩ :=
    glBus_exists_server_of_const_client T.hwt T.hbal tagB2In (by decide)
      [W gC 2 2, Goldilocks.ofNat 0, 0, W gC 0 0, W gC 0 1, W gC 2 0, W gC 2 1] rfl (-1 : Goldilocks) hm1_ne0
      (fun it => ∃ g : Fin (2 ^ (m - 2)), selBInit (W g) = 1 ∧ it ∈ coreRowBusItems W g)
      (Or.inr (by rw [hm1_neg, show (1 : Goldilocks).toNat = 1 by decide, one_mul]; exact T.bus_length_lt))
      ⟨_, List.mem_append_left _ hIn0, rfl, rfl, rfl⟩
      (fun it hit ht _ => by
        rcases List.mem_append.mp hit with h1 | h2
        · rcases List.mem_flatMap.mp h1 with ⟨g', _, hm⟩
          rcases T.hB2InOnly g' it hm ht with hm1 | h0 | hBI
          · exact Or.inl hm1
          · exact Or.inr (Or.inl h0)
          · exact Or.inr (Or.inr ⟨g', hBI, hm⟩)
        · exact absurd ht (T.hNoPubInt it h2).2.1)
  rw [(T.hBIRes gBI hgBI).1] at hmemBI
  unfold b2InitBusItems at hmemBI
  simp only [List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hmemBI
  rcases hmemBI with (⟨_, _, rfl | rfl⟩ | ⟨_, _, rfl⟩) | (rfl | rfl | rfl | rfl)
  all_goals try (dsimp only at htagB; exact absurd htagB (by decide))
  all_goals
    dsimp only at hvalsB
    have hhEq := (List.cons.inj hvalsB).1
    rw [halfRoundOfBits_bitsOfNat (by have := T.hm_ge; omega) gBI] at hhEq
    rw [← hhC, ← hhEq, gl_ofNat_toNat_eq_of_lt (by
      have hlt := gBI.isLt
      have hm4 : 2 ^ (m - 2) = 4 * 2 ^ (m - 4) := by have := T.hm_ge; rw [show m - 2 = 2 + (m - 4) by omega, pow_add]; norm_num
      have hpow : 2 ^ (m - 4) ≤ 2 ^ 23 := Nat.pow_le_pow_right (by decide) (by have := T.hm_le; omega)
      unfold Goldilocks.order; omega)]
    have hlt := gBI.isLt
    have hm4 : 2 ^ (m - 2) = 4 * 2 ^ (m - 4) := by have := T.hm_ge; rw [show m - 2 = 2 + (m - 4) by omega, pow_add]; norm_num
    omega

/-- **Master `CoreChipAir` v2 Parametric `TAG_ROM` & Client `TAG_PUB_IO` Extraction Theorem:**
For ANY well-formed Micro-VM program `prog : Array VmInstr`, given `C : CoreAirBusCtx m W pubEntries`
bound to `hop3SignedPubEntries cfg innerVk claim` with `cfg.romLen = prog.size`,
`cfg.progRomDigest64 = progRomDigest64 prog`, and `¬ BadCoreRomHash W prog`:
1. Every `s_CpuIo` `+1 TAG_PUB_IO` query satisfies `hop3PubIoMap innerVk claim idx.toNat = some (v0, v1, v2, v3)`.
2. Every `+1 TAG_ROM(pc, op, a0, a1, a2, imm)` query in `coreTraceBusItems W` satisfies
   `pc.toNat < prog.size` and matches `prog[pc.toNat]!` field-for-field! -/
theorem CoreAirBusCtx.tagRom_and_pubIo_sound {m : ℕ} {W : Fin (2 ^ (m - 2)) → MacroRow Goldilocks}
    {cfg : CoreProgramConfig} {innerVk claim : Digest64}
    (C : CoreAirBusCtx m W (hop3SignedPubEntries cfg innerVk claim))
    (prog : Array VmInstr)
    (hProgWf : progWellFormed prog)
    (hCfgLen : cfg.romLen = prog.size)
    (hCfgDig : cfg.progRomDigest64 = progRomDigest64 prog)
    (hNoColl : ¬ BadCoreRomHash W prog) :
    (∀ g : Fin (2 ^ (m - 2)), coreRowModeOf (W g) = .sCpuIo →
      ∀ idx v0 v1 v2 v3 : Goldilocks,
        (1, tagPubIo, [idx, v0, v1, v2, v3]) ∈ coreRowBusItems W g →
        hop3PubIoMap innerVk claim idx.toNat = some (v0, v1, v2, v3)) ∧
    (∀ {pc op a0 a1 a2 imm : Goldilocks},
      (1, tagRom, [pc, op, a0, a1, a2, imm]) ∈ coreTraceBusItems W →
      ∃ hpc : pc.toNat < prog.size,
        op = Goldilocks.ofNat (prog[pc.toNat]'hpc).op ∧
        a0 = Goldilocks.ofNat (prog[pc.toNat]'hpc).a0 ∧
        a1 = Goldilocks.ofNat (prog[pc.toNat]'hpc).a1 ∧
        a2 = Goldilocks.ofNat (prog[pc.toNat]'hpc).a2 ∧
        imm = (prog[pc.toNat]'hpc).imm) := by
  have hSpec := hop3SignedPubEntries_auth_spec cfg innerVk claim (by rw [hCfgLen]; exact hProgWf.2.1)
  rw [hCfgLen] at hSpec
  let A := C.toSharedAuth cfg prog (hop3PubIoMap innerVk claim) hProgWf hCfgDig hSpec.1 hSpec.2
  have hPubClient := (A.dPub_unique_and_client_pubIo_sound).2
  have hNoCollA : ¬ BadRomDagHash W A.isDChain (fun g => A.b2.isSM g 0) (encodeRomBytes prog) (prog.size / 8) := by
    have hsm0 : ∀ g, A.b2.isSM g 0 ↔ coreRowModeOf (W g) = .sM0 := fun g => by
      constructor
      · intro h
        rcases h with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
        · exact h
        · cases h
        · cases h
        · cases h
      · intro h; exact Or.inl ⟨rfl, h⟩
    intro hb; apply hNoColl
    exact (badRomDagHash_congr (fun _ => Iff.rfl) hsm0).mp hb
  have hAuthPack := A.authRow_pack_eq_target hNoCollA
  refine ⟨fun g hg idx v0 v1 v2 v3 hmem => hPubClient g (by show coreRowModeOf (W g) ≠ .dPub; rw [hg]; decide) idx v0 v1 v2 v3 hmem, ?_⟩
  intro pc op a0 a1 a2 imm hex
  let T := A.b2
  obtain ⟨gR, hgR, epc, eop, ea0, ea1, ea2, eimm⟩ := core_tagRom_find_sRom C hex
  -- Extract `packTable` equality from `TAG_U64_PACK` on `gR` AND `hAuthPack gR hgR`!
  have hFields := sRom_row_fields C hgR
  have hAuth := hAuthPack gR hgR
  have h8k : 8 * (prog.size / 8) = prog.size := by have := hProgWf.2.1; omega
  have hpcLt : pc.toNat < prog.size := by rw [← epc]; have := hAuth.1; omega
  let ib : Fin 8 → Goldilocks := fun j => W gR 1 ⟨j.val, by omega⟩
  let w0Lo := W gR 0 9 + Goldilocks.ofNat 256 * W gR 0 10 + Goldilocks.ofNat 65536 * W gR 0 11 +
    Goldilocks.ofNat 16777216 * W gR 0 12
  let pid := Goldilocks.ofNat 8 * W gR 0 3 + W gR 0 5
  have hPackMem : (-(Goldilocks.ofNat 4), tagU64Pack, [pid, w0Lo, W gR 0 0, lo32 ib, hi32 ib]) ∈
      (List.finRange (2 ^ (m - 2))).flatMap (coreRowBusItems W) :=
    List.mem_flatMap.mpr ⟨gR, List.mem_finRange gR, by
      unfold coreRowBusItems; dsimp only; rw [hgR]; unfold sRomBusItems
      exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))⟩
  obtain ⟨_, _, _, _, _, _, _, _, hPackEq⟩ := T.u64Pack_exact (Or.inl hPackMem)
  have hHBlkLt : (W gR 0 3).toNat < 2 ^ (m - 4) := core_sRom_hBlk_lt C prog hProgWf hCfgLen hCfgDig hgR
  have hPidToNat : pid.toNat = 8 * (W gR 0 3).toNat + (W gR 0 5).toNat := by
    have hpow : 2 ^ (m - 4) ≤ 2 ^ 23 := Nat.pow_le_pow_right (by decide) (by have := T.hm_le; omega)
    have h5lt : (W gR 0 5).toNat < 8 := hFields.2.1
    have heq : pid = Goldilocks.ofNat (8 * (W gR 0 3).toNat + (W gR 0 5).toNat) := toZMod_injective (by
      dsimp only [pid]
      rw [Goldilocks.toZMod_add, Goldilocks.toZMod_mul, toZMod_ofNat, toZMod_ofNat,
          gl_toZMod_eq_natCast_toNat (W gR 0 3), gl_toZMod_eq_natCast_toNat (W gR 0 5)]
      push_cast; ring)
    rw [heq, gl_ofNat_toNat_eq_of_lt (by unfold Goldilocks.order; omega)]
  rw [hPidToNat, hAuth.2.2.2] at hPackEq
  let ins := prog[(W gR 0 0).toNat]'(by rw [epc]; exact hpcLt)
  have hRomW := encodeRomBytes_word64 prog (idx := (W gR 0 0).toNat) (by rw [epc]; exact hpcLt)
  dsimp only at hRomW
  have hW0Eq : u64OfHalves w0Lo.toNat (W gR 0 0).toNat =
      ((ins.op % 256).toUInt64 ||| ((ins.a0 % 256).toUInt64 <<< (8 : UInt64)) |||
       ((ins.a1 % 256).toUInt64 <<< (16 : UInt64)) ||| ((ins.a2 % 256).toUInt64 <<< (24 : UInt64)) |||
       (((W gR 0 0).toNat % 2 ^ 32).toUInt64 <<< (32 : UInt64))) := by
    have := congrArg Prod.fst hPackEq; rw [hRomW.1] at this; exact this.symm
  have hW1Eq : u64OfHalves (lo32 ib).toNat (hi32 ib).toNat = ins.imm.toNat.toUInt64 := by
    have := congrArg Prod.snd hPackEq; rw [hRomW.2] at this; exact this.symm
  -- Decode `w0Lo` (4 bytes `< 256`) and `imm` (`< Goldilocks.order`)!
  have hw0Lo_nat : w0Lo.toNat =
      (W gR 0 9).toNat + 256 * (W gR 0 10).toNat + 65536 * (W gR 0 11).toNat + 16777216 * (W gR 0 12).toNat := by
    have h9 := hFields.2.2.2.1; have h10 := hFields.2.2.2.2.1
    have h11 := hFields.2.2.2.2.2.1; have h12 := hFields.2.2.2.2.2.2.1
    have heq : w0Lo = Goldilocks.ofNat ((W gR 0 9).toNat + 256 * (W gR 0 10).toNat +
        65536 * (W gR 0 11).toNat + 16777216 * (W gR 0 12).toNat) := toZMod_injective (by
      dsimp only [w0Lo]
      rw [Goldilocks.toZMod_add, Goldilocks.toZMod_add, Goldilocks.toZMod_add,
          Goldilocks.toZMod_mul, Goldilocks.toZMod_mul, Goldilocks.toZMod_mul,
          toZMod_ofNat, toZMod_ofNat, toZMod_ofNat, toZMod_ofNat,
          gl_toZMod_eq_natCast_toNat (W gR 0 9), gl_toZMod_eq_natCast_toNat (W gR 0 10),
          gl_toZMod_eq_natCast_toNat (W gR 0 11), gl_toZMod_eq_natCast_toNat (W gR 0 12)]
      push_cast; ring)
    rw [heq, gl_ofNat_toNat_eq_of_lt (by unfold Goldilocks.order; omega)]
  have hw0Lo_lt : w0Lo.toNat < 2 ^ 32 := by
    have h9 := hFields.2.2.2.1; have h10 := hFields.2.2.2.2.1
    have h11 := hFields.2.2.2.2.2.1; have h12 := hFields.2.2.2.2.2.2.1; omega
  have hpc_lt32 : (W gR 0 0).toNat < 2 ^ 32 := by have := hFields.1; omega
  have hInsWf : ins.op < 256 ∧ ins.a0 < 256 ∧ ins.a1 < 256 ∧ ins.a2 < 256 :=
    hProgWf.2.2.2 (W gR 0 0).toNat (by rw [epc]; exact hpcLt)
  have hInsLoLt : ins.op + 256 * ins.a0 + 65536 * ins.a1 + 16777216 * ins.a2 < 2 ^ 32 := by
    have := hInsWf.1; have := hInsWf.2.1; have := hInsWf.2.2.1; have := hInsWf.2.2.2; omega
  have hRhsLo := rom_pack_word0_eq_u64OfHalves ins.op ins.a0 ins.a1 ins.a2 (W gR 0 0).toNat
    hInsWf.1 hInsWf.2.1 hInsWf.2.2.1 hInsWf.2.2.2 hpc_lt32
  rw [hRhsLo] at hW0Eq
  have hW0Nat := congrArg UInt64.toNat hW0Eq
  have hi0 := hInsWf.1; have hi1 := hInsWf.2.1; have hi2 := hInsWf.2.2.1; have hi3 := hInsWf.2.2.2
  rw [u64OfHalves_toNat _ _ hw0Lo_lt hpc_lt32,
      u64OfHalves_toNat _ _ hInsLoLt hpc_lt32] at hW0Nat
  have hw0LoEq : w0Lo.toNat = ins.op + 256 * ins.a0 + 65536 * ins.a1 + 16777216 * ins.a2 := by omega
  rw [hw0Lo_nat] at hw0LoEq
  have h9 := hFields.2.2.2.1; have h10 := hFields.2.2.2.2.1
  have h11 := hFields.2.2.2.2.2.1; have h12 := hFields.2.2.2.2.2.2.1
  have hOpNat : (W gR 0 9).toNat = ins.op := by omega
  have hA0Nat : (W gR 0 10).toNat = ins.a0 := by omega
  have hA1Nat : (W gR 0 11).toNat = ins.a1 := by omega
  have hA2Nat : (W gR 0 12).toNat = ins.a2 := by omega
  -- Decode `imm`:
  have hibLt : ∀ j : Fin 8, (ib j).toNat < 256 := hFields.2.2.2.2.2.2.2.1
  have hloNatLt : lo32Nat (fun j : Fin 8 => (ib j).toNat) < 2 ^ 32 := lo32Nat_lt _ hibLt
  have hhiNatLt : hi32Nat (fun j : Fin 8 => (ib j).toNat) < 2 ^ 32 := hi32Nat_lt _ hibLt
  have hloEq : (lo32 ib).toNat = lo32Nat (fun j : Fin 8 => (ib j).toNat) := by
    have h := toZMod_lo32 ib (fun j => (ib j).toNat) (fun j => by rw [gl_toNat_eq_toZMod_val, ZMod.natCast_zmod_val])
    have heq : lo32 ib = Goldilocks.ofNat (lo32Nat fun j => (ib j).toNat) := toZMod_injective (by rw [h, toZMod_ofNat])
    rw [heq, gl_ofNat_toNat_eq_of_lt (by unfold Goldilocks.order; omega)]
  have hhiEq : (hi32 ib).toNat = hi32Nat (fun j : Fin 8 => (ib j).toNat) := by
    have h := toZMod_hi32 ib (fun j => (ib j).toNat) (fun j => by rw [gl_toNat_eq_toZMod_val, ZMod.natCast_zmod_val])
    have heq : hi32 ib = Goldilocks.ofNat (hi32Nat fun j => (ib j).toNat) := toZMod_injective (by rw [h, toZMod_ofNat])
    rw [heq, gl_ofNat_toNat_eq_of_lt (by unfold Goldilocks.order; omega)]
  have hW1Nat := congrArg UInt64.toNat hW1Eq
  rw [u64OfHalves_toNat _ _ (by rw [hloEq]; exact hloNatLt) (by rw [hhiEq]; exact hhiNatLt),
      hloEq, hhiEq, UInt64.toNat_ofNat',
      Nat.mod_eq_of_lt (by have := Goldilocks.toNat_lt_order ins.imm; unfold Goldilocks.order at *; omega)] at hW1Nat
  have hImmEq : lo32 ib + Goldilocks.ofNat (2 ^ 32) * hi32 ib = ins.imm := by
    apply toZMod_injective
    rw [Goldilocks.toZMod_add, Goldilocks.toZMod_mul, toZMod_ofNat,
        gl_toZMod_eq_natCast_toNat (lo32 ib), gl_toZMod_eq_natCast_toNat (hi32 ib),
        gl_toZMod_eq_natCast_toNat ins.imm, hloEq, hhiEq]
    have hcast : ((lo32Nat (fun j => (ib j).toNat) + 2 ^ 32 * hi32Nat (fun j => (ib j).toNat) : ℕ) : GoldilocksField) =
        (ins.imm.toNat : GoldilocksField) := by rw [hW1Nat]
    simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hcast
  refine ⟨hpcLt, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← eop, ← gl_toNat_ofNat_self (W gR 0 9), hOpNat]; simp only [ins, epc]
  · rw [← ea0, ← gl_toNat_ofNat_self (W gR 0 10), hA0Nat]; simp only [ins, epc]
  · rw [← ea1, ← gl_toNat_ofNat_self (W gR 0 11), hA1Nat]; simp only [ins, epc]
  · rw [← ea2, ← gl_toNat_ofNat_self (W gR 0 12), hA2Nat]; simp only [ins, epc]
  · rw [← eimm, hImmEq]; simp only [ins, epc]

/-! ## 5. `WhirVerAir` Verbatim `DagSatisfied`, `TAG_DAG_OP`, `TAG_EXT5_BUS`, and `WhirVerChRpc.{rpc0,rpc11,rpc12}` -/

/-- Exact satisfaction of one straight-line SSA `WhirVerDag` gate (`td = 0xFFFF` denotes
inversion `reg[ta] * reg[to_] = 1`, else FMA `reg[to_] = reg[ta] * reg[tb] + reg[td]`),
aligned verbatim with `WhirVerSchedule/DagSpec.lean`! -/
def DagGateSat (dagRegs : Nat → GoldilocksExt5) (gate : DagGate) : Prop :=
  if gate.td = dagInvSentinel then
    dagRegs gate.ta * dagRegs gate.to_ = GoldilocksExt5.one
  else
    dagRegs gate.to_ = dagRegs gate.ta * dagRegs gate.tb + dagRegs gate.td

/-- Exact satisfaction of one 16-byte `s_DagAuth` `DagEntry` (`.const` or `.ops`). -/
def DagEntrySat (dagRegs : Nat → GoldilocksExt5) : DagEntry → Prop
  | .const reg val => dagRegs reg = GoldilocksExt5.embed val
  | .ops g0 g1 => DagGateSat dagRegs g0 ∧ DagGateSat dagRegs g1

/-- Exact satisfaction of an entire `WhirVerDag` table against `dagRegs : Nat → GoldilocksExt5`. -/
def DagSatisfied (dag : Array DagEntry) (dagRegs : Nat → GoldilocksExt5) : Prop :=
  ∀ i (hi : i < dag.size), DagEntrySat dagRegs (dag[i]'hi)

/-- Pure static SSA well-formedness of a `WhirVerDag` table `dag : Array DagEntry` (allows
`padDagTo8` repeated `.const 0 Goldilocks.zero` padding while ensuring every `.ops` gate has
a unique output register `< dagInvSentinel`, disjoint from all `.const` registers, and
`g1.to_ < 32768` so byte 15 `< 128 ≠ 255`). -/
def DagEntriesSsa (dag : Array DagEntry) : Prop :=
  8 ≤ dag.size ∧ dag.size % 8 = 0 ∧ dag.size < pcHaltSentinel ∧
  (∀ i (hi : i < dag.size), match dag[i]'hi with
    | .const reg _ => reg < dagInvSentinel
    | .ops g0 g1 =>
        g0.ta < 65536 ∧ g0.tb < 65536 ∧ g0.td < 65536 ∧ g0.to_ < dagInvSentinel ∧
        g1.ta < 65536 ∧ g1.tb < 65536 ∧ g1.td < 65536 ∧ g1.to_ < 32768 ∧
        g0.to_ ≠ g1.to_) ∧
  (∀ i (hi : i < dag.size) j (hj : j < dag.size),
    match dag[i]'hi, dag[j]'hj with
    | .const r1 v1, .const r2 v2 => r1 = r2 → v1 = v2
    | .const r _, .ops g0 g1 => r ≠ g0.to_ ∧ r ≠ g1.to_
    | .ops g0 g1, .const r _ => g0.to_ ≠ r ∧ g1.to_ ≠ r
    | .ops a0 a1, .ops b0 b1 =>
        i ≠ j → a0.to_ ≠ b0.to_ ∧ a0.to_ ≠ b1.to_ ∧ a1.to_ ≠ b0.to_ ∧ a1.to_ ≠ b1.to_)

/-- Single-assignment & disjoint-register discipline for `OP_CH_DAG_PUSH` (`fsmChOh 11 = 1`):
every pushed witness register `p0 + j` is disjoint from `dagInvSentinel` (`0xFFFF`) and from all
`.const`/`.ops` output registers in `dag`, and any two pushes to the same register push the same value. -/
def WhirVerDagPushOk {m : ℕ} (W : Fin (2 ^ (m - 2)) → MacroRow Goldilocks)
    (dag : Array DagEntry) : Prop :=
  (∀ g : Fin (2 ^ (m - 2)), whirVerRowModeOf (W g) = .sFsmCh →
    fsmChOh (W g) ⟨11, by decide⟩ = 1 →
    let r := (W g 1 18 + W g 1 4).toNat
    r ≠ dagInvSentinel ∧
    ∀ i (hi : i < dag.size), match dag[i]'hi with
      | .const reg _ => r ≠ reg
      | .ops g0 g1 => r ≠ g0.to_ ∧ r ≠ g1.to_) ∧
  (∀ g1 g2 : Fin (2 ^ (m - 2)),
    whirVerRowModeOf (W g1) = .sFsmCh → fsmChOh (W g1) ⟨11, by decide⟩ = 1 →
    whirVerRowModeOf (W g2) = .sFsmCh → fsmChOh (W g2) ⟨11, by decide⟩ = 1 →
    W g1 1 18 + W g1 1 4 = W g2 1 18 + W g2 1 4 →
    (⟨W g1 2 0, W g1 2 1, W g1 2 2, W g1 2 3, W g1 2 4⟩ : GoldilocksExt5) =
    ⟨W g2 2 0, W g2 2 1, W g2 2 2, W g2 2 3, W g2 2 4⟩)

/-- Canonical `dagRegs : Nat → GoldilocksExt5` extracted directly from a committed `WhirVerAir`
trace `W` and its authenticated `dag : Array DagEntry`. -/
noncomputable def dagRegsOfTrace {m : ℕ} (W : Fin (2 ^ (m - 2)) → MacroRow Goldilocks)
    (dag : Array DagEntry) (r : ℕ) : GoldilocksExt5 :=
  by classical
    exact
      if hPush : ∃ g : Fin (2 ^ (m - 2)),
          whirVerRowModeOf (W g) = .sFsmCh ∧ fsmChOh (W g) ⟨11, by decide⟩ = 1 ∧
          (W g 1 18 + W g 1 4).toNat = r then
        let g := Classical.choose hPush
        ⟨W g 2 0, W g 2 1, W g 2 2, W g 2 3, W g 2 4⟩
      else if hConst : ∃ (i : ℕ) (hi : i < dag.size) (val : Goldilocks),
          dag[i]'hi = .const r val then
        GoldilocksExt5.embed (Classical.choose (Classical.choose_spec (Classical.choose_spec hConst)))
      else if hOp : ∃ (g : Fin (2 ^ (m - 2))) (k : Fin 3),
          whirVerRowModeOf (W g) = .sE ∧
          (k.val = 0 ∨ ext5InvMode (W g) = 0) ∧
          (W g 3 ⟨12 + k.val, by omega⟩).toNat = r then
        let g := Classical.choose hOp
        let k := Classical.choose (Classical.choose_spec hOp)
        let invM := ext5InvMode (W g)
        let norm := (1 : Goldilocks) - invM
        if k.val = 0 then
          ⟨norm * W g 0 15 + invM * W g 0 5, norm * W g 0 16 + invM * W g 0 6,
           norm * W g 0 17 + invM * W g 0 7, norm * W g 0 18 + invM * W g 0 8,
           norm * W g 0 19 + invM * W g 0 9⟩
        else
          let bk : Fin 4 := ⟨k.val, by omega⟩
          ⟨W g bk 15, W g bk 16, W g bk 17, W g bk 18, W g bk 19⟩
      else
        GoldilocksExt5.zero

/-- Extract byte-level & flag properties of one `s_DagAuth` macro-row! -/
private theorem sDagAuth_row_fields {m : ℕ} {phaseTable : Array PhaseEntry}
    {W : Fin (2 ^ (m - 2)) → MacroRow Goldilocks} {pubEntries : Array SignedPubEntry}
    (C : WhirVerAirBusCtx m phaseTable W pubEntries)
    {g : Fin (2 ^ (m - 2))} (hg : whirVerRowModeOf (W g) = .sDagAuth) :
    (W g 0 0).toNat < 65536 ∧ (W g 0 5).toNat < 8 ∧
    W g 0 0 = Goldilocks.ofNat 8 * W g 0 4 + W g 0 5 ∧
    (W g 0 9 = 0 ∨ W g 0 9 = 1) ∧
    (W g 0 9 = 0 → W g 0 10 = 0 ∧ (W g 1 15).toNat < 128) ∧
    (W g 0 9 = 1 → W g 1 15 = Goldilocks.ofNat 255 ∧
      lo32Nat (fun j : Fin 8 => (W g 1 ⟨j.val, by omega⟩).toNat) +
        2 ^ 32 * hi32Nat (fun j : Fin 8 => (W g 1 ⟨j.val, by omega⟩).toNat) < Goldilocks.order) ∧
    (∀ k : Fin 16, (W g 1 ⟨k.val, by omega⟩).toNat < 256) := by
  have hsd : selDagAuth (W g) = 1 := (C.mode_iff g).2.2.2.2.2.2.2.2.2.2.2.2.2.1.mpr hg
  have hres := C.hSDagAuthRes g
  have hbyte : ∀ k : Fin 16, (W g 1 ⟨k.val, by omega⟩).toNat < 256 := fun k =>
    (C.hXorSound (b := 0) (c := W g 1 ⟨k.val, by omega⟩) (List.mem_flatMap.mpr ⟨g, List.mem_finRange g, by
      unfold whirVerRowBusItems; dsimp only; rw [hg]; unfold sDagAuthBusItems
      refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨⟨k.val / 2, by omega⟩, List.mem_finRange _, ?_⟩)
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      by_cases hp : k.val % 2 = 0
      · left
        have h2 : (⟨2 * (k.val / 2), by omega⟩ : Fin 20) = ⟨k.val, by omega⟩ := Fin.ext (by dsimp only; omega)
        change ((1 : Goldilocks), tagXor, [W g 1 ⟨k.val, by omega⟩, 0, W g 1 ⟨k.val, by omega⟩]) =
          ((1 : Goldilocks), tagXor, [W g 1 ⟨2 * (k.val / 2), by omega⟩, 0, W g 1 ⟨2 * (k.val / 2), by omega⟩])
        rw [h2]
      · right
        have h2 : (⟨2 * (k.val / 2) + 1, by omega⟩ : Fin 20) = ⟨k.val, by omega⟩ := Fin.ext (by dsimp only; omega)
        change ((1 : Goldilocks), tagXor, [W g 1 ⟨k.val, by omega⟩, 0, W g 1 ⟨k.val, by omega⟩]) =
          ((1 : Goldilocks), tagXor, [W g 1 ⟨2 * (k.val / 2) + 1, by omega⟩, 0, W g 1 ⟨2 * (k.val / 2) + 1, by omega⟩])
        rw [h2]⟩)).1
  have hib0 : (W g 0 1).toNat < 256 :=
    (C.hXorSound (List.mem_flatMap.mpr ⟨g, List.mem_finRange g, by
      unfold whirVerRowBusItems; dsimp only; rw [hg]; unfold sDagAuthBusItems
      exact List.mem_append_right _ List.mem_cons_self⟩)).1
  have hib1 : (W g 0 2).toNat < 256 :=
    (C.hXorSound (List.mem_flatMap.mpr ⟨g, List.mem_finRange g, by
      unfold whirVerRowBusItems; dsimp only; rw [hg]; unfold sDagAuthBusItems
      exact List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩)).1
  have hr0 := gl_mul_eq_zero_of_one hsd (hres _ (by unfold sDagAuthResiduals; exact List.mem_cons_self))
  have hr1 := gl_mul_eq_zero_of_one hsd (hres _ (by unfold sDagAuthResiduals; exact List.mem_cons_of_mem _ List.mem_cons_self))
  have hsb : ∀ c ∈ [W g 0 6, W g 0 7, W g 0 8], c = 0 ∨ c = 1 := fun c hc => by
    have hmul : selDagAuth (W g) * c * (c - 1) = Goldilocks.zero := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl
      · exact hres _ (by unfold sDagAuthResiduals; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      · exact hres _ (by unfold sDagAuthResiduals; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
      · exact hres _ (by unfold sDagAuthResiduals; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
    exact gl_mul_sub_one_eq_zero (gl_mul_eq_zero_of_one hsd (toZMod_injective (by
      have hz := congrArg Goldilocks.toZMod hmul; simpa [Goldilocks.toZMod_mul, mul_assoc] using hz)))
  have hr5 := gl_mul_eq_zero_of_one hsd (hres _ (by
    unfold sDagAuthResiduals
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
  have hr6 : selDagAuth (W g) * W g 0 9 * (W g 0 9 - 1) = Goldilocks.zero :=
    hres _ (by
      unfold sDagAuthResiduals
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
  have hr7 : selDagAuth (W g) * ((1 : Goldilocks) - W g 0 9) * W g 0 10 = Goldilocks.zero :=
    hres _ (by
      unfold sDagAuthResiduals
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
  have hr8 : selDagAuth (W g) * W g 0 9 * (W g 1 15 - fieldOfNat 255) = Goldilocks.zero :=
    hres _ (by
      unfold sDagAuthResiduals
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
  have hr9 := gl_mul_eq_zero_of_one hsd (hres _ (by
    unfold sDagAuthResiduals
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
  have hr10 := hres _ (by
    unfold sDagAuthResiduals
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
  have hidxEq : W g 0 0 = Goldilocks.ofNat ((W g 0 1).toNat + 256 * (W g 0 2).toNat) := by
    apply toZMod_injective
    have hz := congrArg Goldilocks.toZMod hr0
    rw [Goldilocks.toZMod_sub, Goldilocks.toZMod_add, Goldilocks.toZMod_mul, gl_toZMod_zero,
        sub_eq_zero, gl_toZMod_eq_natCast_toNat (W g 0 1), gl_toZMod_eq_natCast_toNat (W g 0 2),
        toZMod_fieldOfNat] at hz
    rw [toZMod_ofNat]; push_cast; exact hz
  have hidxLt : (W g 0 0).toNat < 65536 := by
    rw [hidxEq, gl_ofNat_toNat_eq_of_lt (by unfold Goldilocks.order; omega)]; omega
  have hslotLt : (W g 0 5).toNat < 8 := by
    have hEq5 : W g 0 5 = W g 0 6 + fieldOfNat 2 * W g 0 7 + fieldOfNat 4 * W g 0 8 :=
      gl_toZMod_sub_eq_zero hr5
    rcases hsb (W g 0 6) (by simp) with h6 | h6 <;> rcases hsb (W g 0 7) (by simp) with h7 | h7 <;>
      rcases hsb (W g 0 8) (by simp) with h8 | h8
    all_goals (rw [h6, h7, h8] at hEq5; rw [hEq5]; decide)
  have hblkRel : W g 0 0 = Goldilocks.ofNat 8 * W g 0 4 + W g 0 5 := by
    have h := gl_toZMod_sub_eq_zero hr1
    have h8 : (fieldOfNat 8 : Goldilocks) = Goldilocks.ofNat 8 :=
      toZMod_injective (by rw [toZMod_fieldOfNat, toZMod_ofNat])
    rwa [h8] at h
  have hIsCBool : W g 0 9 = 0 ∨ W g 0 9 = 1 :=
    gl_mul_sub_one_eq_zero (gl_mul_eq_zero_of_one hsd (toZMod_injective (by
      have hz := congrArg Goldilocks.toZMod hr6; simpa [Goldilocks.toZMod_mul, mul_assoc] using hz)))
  refine ⟨hidxLt, hslotLt, hblkRel, hIsCBool, fun h0 => ?_, fun h1 => ?_, hbyte⟩
  · have hmul0 : W g 0 10 = 0 := by
      have h1sub : (1 : Goldilocks) - W g 0 9 = 1 := by rw [h0]; decide
      have hm0 : selDagAuth (W g) * (((1 : Goldilocks) - W g 0 9) * W g 0 10) = Goldilocks.zero :=
        toZMod_injective (by
          have hz := congrArg Goldilocks.toZMod hr7
          rw [Goldilocks.toZMod_mul, Goldilocks.toZMod_mul] at hz ⊢
          rwa [← mul_assoc])
      have hm := gl_mul_eq_zero_of_one hsd hm0
      rw [h1sub] at hm; exact gl_mul_eq_zero_of_one rfl hm
    have hlt128 : (W g 1 15).toNat < 128 := by
      have h1sub : (1 : Goldilocks) - W g 0 9 = 1 := by rw [h0]; decide
      have hmemX : (1, tagXor, [W g 1 15, Goldilocks.ofNat 128, W g 1 15 + Goldilocks.ofNat 128]) ∈
          whirVerTraceBusItems phaseTable W :=
        List.mem_flatMap.mpr ⟨g, List.mem_finRange g, by
          unfold whirVerRowBusItems; dsimp only; rw [hg]; unfold sDagAuthBusItems
          rw [h1sub]
          exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ List.mem_cons_self))))))))⟩
      exact tagXor_lt_128 (C.hXorSound hmemX)
    exact ⟨hmul0, hlt128⟩
  · have hb15 : W g 1 15 = Goldilocks.ofNat 255 := by
      have hm0 : selDagAuth (W g) * (W g 0 9 * (W g 1 15 - fieldOfNat 255)) = Goldilocks.zero :=
        toZMod_injective (by
          have hz := congrArg Goldilocks.toZMod hr8
          rw [Goldilocks.toZMod_mul, Goldilocks.toZMod_mul] at hz ⊢
          rwa [← mul_assoc])
      have hm := gl_mul_eq_zero_of_one hsd hm0
      rw [h1] at hm
      have h255 : (fieldOfNat 255 : Goldilocks) = Goldilocks.ofNat 255 :=
        toZMod_injective (by rw [toZMod_fieldOfNat, toZMod_ofNat])
      rw [h255] at hm
      exact gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one rfl hm)
    have hib : ∀ j : Fin 8, (W g 1 ⟨j.val, by omega⟩).toNat < 256 := fun j => hbyte ⟨j.val, by omega⟩
    let loN := lo32Nat (fun j : Fin 8 => (W g 1 ⟨j.val, by omega⟩).toNat)
    let hiN := hi32Nat (fun j : Fin 8 => (W g 1 ⟨j.val, by omega⟩).toNat)
    have hloLt : loN < 2 ^ 32 := lo32Nat_lt _ hib
    have hhiLt : hiN < 2 ^ 32 := hi32Nat_lt _ hib
    have hloEq : lo32 (fun j : Fin 8 => W g 1 ⟨j.val, by omega⟩) = Goldilocks.ofNat loN :=
      toZMod_injective (by
        rw [toZMod_lo32 (fun j : Fin 8 => W g 1 ⟨j.val, by omega⟩)
              (fun j : Fin 8 => (W g 1 ⟨j.val, by omega⟩).toNat)
              (fun j => by rw [gl_toNat_eq_toZMod_val, ZMod.natCast_zmod_val]), toZMod_ofNat])
    have hhiEq : hi32 (fun j : Fin 8 => W g 1 ⟨j.val, by omega⟩) = Goldilocks.ofNat hiN :=
      toZMod_injective (by
        rw [toZMod_hi32 (fun j : Fin 8 => W g 1 ⟨j.val, by omega⟩)
              (fun j : Fin 8 => (W g 1 ⟨j.val, by omega⟩).toNat)
              (fun j => by rw [gl_toNat_eq_toZMod_val, ZMod.natCast_zmod_val]), toZMod_ofNat])
    have hchk : W g 0 12 = (fieldOfNat 0xFFFFFFFF - Goldilocks.ofNat hiN) * W g 0 11 := by
      have h := (gl_toZMod_sub_eq_zero hr9).symm; rwa [hhiEq] at h
    have hmul0 : Goldilocks.ofNat loN * ((1 : Goldilocks) - W g 0 12) = Goldilocks.zero := by
      have hm0 : selDagAuth (W g) * (lo32 (fun j : Fin 8 => W g 1 ⟨j.val, by omega⟩) * (W g 0 9 - W g 0 12)) = Goldilocks.zero :=
        toZMod_injective (by
          have hz := congrArg Goldilocks.toZMod hr10
          rw [Goldilocks.toZMod_mul, Goldilocks.toZMod_mul] at hz ⊢
          rwa [← mul_assoc])
      have hm := gl_mul_eq_zero_of_one hsd hm0
      rwa [h1, hloEq] at hm
    have hltOrd : loN + 2 ^ 32 * hiN < Goldilocks.order := by
      by_contra hge
      have hhiMax : hiN = 0xFFFFFFFF := by unfold Goldilocks.order at hge; omega
      have hloPos : 1 ≤ loN := by unfold Goldilocks.order at hge; omega
      have hchk0 : W g 0 12 = 0 := by
        rw [hchk, hhiMax]
        exact toZMod_injective (by
          rw [Goldilocks.toZMod_mul, Goldilocks.toZMod_sub, toZMod_fieldOfNat, toZMod_ofNat,
              sub_self, zero_mul, Goldilocks.toZMod_zero])
      rw [hchk0] at hmul0
      have hloZ : Goldilocks.ofNat loN = Goldilocks.ofNat 0 := toZMod_injective (by
        have hz := congrArg Goldilocks.toZMod hmul0
        simpa [Goldilocks.toZMod_mul, Goldilocks.toZMod_sub, Goldilocks.toZMod_one,
               Goldilocks.toZMod_zero, gl_toZMod_zero, toZMod_ofNat] using hz)
      have hlo0 := gl_ofNat_inj_of_lt (by unfold Goldilocks.order; omega)
        (by unfold Goldilocks.order; decide) hloZ
      omega
    exact ⟨hb15, hltOrd⟩

/-- Helper: verify `SharedAuthTrace` `pubItems` hypotheses for `hop4WhirVerSignedPubEntriesOpt`! -/
theorem hop4WhirVerSignedPubEntriesOpt_auth_spec (cfg : WhirVerConfig)
    (innerVk claim hop3Vk : Digest64) (hop4aVk? : Option Digest64)
    (hLenMod : cfg.dagLen % 8 = 0) :
    let pubEntries := hop4WhirVerSignedPubEntriesOpt cfg innerVk claim hop3Vk hop4aVk?
    (negSignedPubGlItems pubEntries).filter (fun it => decide (it.2.1 = tagRomChain)) =
      [(1, tagRomChain, [0]), (-1, tagRomChain, [Goldilocks.ofNat (8 * (cfg.dagLen / 8))])] ∧
    (∀ it ∈ negSignedPubGlItems pubEntries, it.2.1 = tagPubIo → it.1 = -1) ∧
    (∀ k : Fin 4,
      let (lo0, hi0, lo1, hi1) := digest64PairLimbs cfg.innerDagDigest64 k.val
      (negSignedPubGlItems pubEntries).filter
        (fun it => decide (it.2.1 = tagPubIo ∧ it.2.2.head? = some (Goldilocks.ofNat (romIoBaseFixed + k.val)))) =
        [(-1, tagPubIo, [Goldilocks.ofNat (romIoBaseFixed + k.val), lo0, hi0, lo1, hi1])]) ∧
    ((negSignedPubGlItems pubEntries).filter
        (fun it => decide (it.2.1 = tagPubIo ∧ it.2.2.head? = some (Goldilocks.ofNat (romIoBaseFixed + 4)))) =
      [(-1, tagPubIo, [Goldilocks.ofNat (romIoBaseFixed + 4), Goldilocks.ofNat (cfg.dagLen / 8 - 1), 0, 0, 0])]) ∧
    (∀ idx v0 v1 v2 v3 : Goldilocks,
      (-1, tagPubIo, [idx, v0, v1, v2, v3]) ∈ negSignedPubGlItems pubEntries →
      (∀ k : Fin 5, idx ≠ Goldilocks.ofNat (romIoBaseFixed + k.val)) →
      hop4PubIoMapOpt innerVk claim hop3Vk hop4aVk? idx.toNat = some (v0, v1, v2, v3)) := by
  have h8k : 8 * (cfg.dagLen / 8) = cfg.dagLen := by omega
  have hstmt0 := stmtPubIo_no_romBase 0 (by decide) innerVk
  have hstmt4 := stmtPubIo_no_romBase 4 (by decide) claim
  have hstmt8 := stmtPubIo_no_romBase 8 (by decide) hop3Vk
  have hfiltStmt : ∀ (base : ℕ) (hbase : base + 4 ≤ 16) (d : Digest64) (kf : Fin 5),
      (negSignedPubGlItems (digest64SignedPubEntries base d)).filter
        (fun it => decide (it.2.1 = tagPubIo ∧ it.2.2.head? = some (Goldilocks.ofNat (romIoBaseFixed + kf.val)))) = [] := by
    intro base hbase d kf
    rw [List.filter_eq_nil_iff]
    intro it hit; simp only [decide_eq_true_eq, not_and]
    intro _; exact (stmtPubIo_no_romBase base hbase d it hit).2.2.1 kf
  have hfiltStmtTag : ∀ (base : ℕ) (d : Digest64) (t : ℕ), t ≠ tagPubIo →
      (negSignedPubGlItems (digest64SignedPubEntries base d)).filter (fun it => decide (it.2.1 = t)) = [] := by
    intro base d t hne
    rw [digest64SignedPubEntries_gl_list, List.filter_eq_nil_iff]
    intro it hit; rcases List.mem_map.mp hit with ⟨_, _, rfl⟩; simp [hne.symm]
  have hne4k : ∀ k : Fin 4, Goldilocks.ofNat (romIoBaseFixed + 4) ≠ Goldilocks.ofNat (romIoBaseFixed + k.val) := fun k heq => by
    have hn := gl_ofNat_inj_of_lt
      (by unfold romIoBaseFixed Goldilocks.order; decide)
      (by unfold romIoBaseFixed Goldilocks.order; omega) heq
    have := k.isLt; omega
  let optGl : List GlBusItem := match hop4aVk? with
    | none => []
    | some h4a => negSignedPubGlItems (digest64SignedPubEntries 12 h4a)
  have hexpand : negSignedPubGlItems (hop4WhirVerSignedPubEntriesOpt cfg innerVk claim hop3Vk hop4aVk?) =
      negSignedPubGlItems (digest64SignedPubEntries 0 innerVk) ++
      negSignedPubGlItems (digest64SignedPubEntries 4 claim) ++
      negSignedPubGlItems (digest64SignedPubEntries 8 hop3Vk) ++
      optGl ++
      negSignedPubGlItems (digest64SignedPubEntries romIoBaseFixed cfg.innerDagDigest64) ++
      [(-1, tagPubIo, [Goldilocks.ofNat (romIoBaseFixed + 4), Goldilocks.ofNat (cfg.dagLen / 8 - 1), 0, 0, 0]),
       (1, tagFsmExec, List.replicate 16 0),
       (-1, tagFsmExec, 0 :: Goldilocks.ofNat fsmHaltSentinel :: List.replicate 14 0),
       (1, tagRomChain, [0]),
       (-1, tagRomChain, [Goldilocks.ofNat cfg.dagLen]),
       (1, tagMemInit, [0]),
       (-1, tagMemInit, [Goldilocks.ofNat cfg.memSize])] := by
    unfold hop4WhirVerSignedPubEntriesOpt whirVerBoundaryEntries
    cases hop4aVk? <;> simp only [optGl, negSignedPubGlItems_append, List.append_assoc] <;> rfl
  have hoptFiltTag : optGl.filter (fun it => decide (it.2.1 = tagRomChain)) = [] := by
    cases hop4aVk? with
    | none => rfl
    | some h4a => exact hfiltStmtTag 12 h4a tagRomChain (by decide)
  have hoptFiltK : ∀ kf : Fin 5, optGl.filter
      (fun it => decide (it.2.1 = tagPubIo ∧ it.2.2.head? = some (Goldilocks.ofNat (romIoBaseFixed + kf.val)))) = [] := by
    intro kf; cases hop4aVk? with
    | none => rfl
    | some h4a => exact hfiltStmt 12 (by decide) h4a kf
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hexpand, h8k]
    simp only [List.filter_append, hfiltStmtTag _ _ tagRomChain (by decide), hoptFiltTag, List.nil_append]
    simp [tagPubIo, tagFsmExec, tagRomChain, tagMemInit]
  · rw [hexpand]; intro it hit htag
    simp only [List.mem_append] at hit
    rcases hit with ((((h1 | h2) | h3) | hopt) | h4) | h5
    · exact (hstmt0 it h1).1
    · exact (hstmt4 it h2).1
    · exact (hstmt8 it h3).1
    · dsimp only [optGl] at hopt
      cases hopt4 : hop4aVk? <;> rw [hopt4] at hopt
      · cases hopt
      · exact (stmtPubIo_no_romBase 12 (by decide) _ it hopt).1
    · rw [digest64SignedPubEntries_gl_list] at h4
      rcases List.mem_map.mp h4 with ⟨_, _, rfl⟩; rfl
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h5
      rcases h5 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | rfl | (dsimp only at htag; exact absurd htag (by decide))
  · intro k; rw [hexpand]
    simp only [List.filter_append, hfiltStmt 0 (by decide) innerVk ⟨k.val, by omega⟩,
      hfiltStmt 4 (by decide) claim ⟨k.val, by omega⟩,
      hfiltStmt 8 (by decide) hop3Vk ⟨k.val, by omega⟩,
      hoptFiltK ⟨k.val, by omega⟩, romDig_filter_head cfg.innerDagDigest64 k, List.nil_append]
    simp [tagPubIo, tagFsmExec, tagRomChain, tagMemInit, hne4k k]
  · rw [hexpand]
    simp only [List.filter_append, hfiltStmt 0 (by decide) innerVk ⟨4, by decide⟩,
      hfiltStmt 4 (by decide) claim ⟨4, by decide⟩,
      hfiltStmt 8 (by decide) hop3Vk ⟨4, by decide⟩,
      hoptFiltK ⟨4, by decide⟩, romDig_filter_head4 cfg.innerDagDigest64, List.nil_append]
    simp [tagPubIo, tagFsmExec, tagRomChain, tagMemInit]
  · intro idx v0 v1 v2 v3 hit hnoRom
    rw [hexpand] at hit
    simp only [List.mem_append] at hit
    rcases hit with ((((h1 | h2) | h3) | hopt) | h4) | h5
    · have hs := (hstmt0 _ h1).2.2.2 idx v0 v1 v2 v3 rfl
      unfold hop4PubIoMapOpt
      simp only [hs.2.1, ↓reduceIte, Nat.sub_zero] at hs ⊢; rw [hs.2.2]
    · have hs := (hstmt4 _ h2).2.2.2 idx v0 v1 v2 v3 rfl
      unfold hop4PubIoMapOpt
      have hge4 : ¬ idx.toNat < 4 := by omega
      simp only [hge4, hs.2.1, ↓reduceIte]; rw [hs.2.2]
    · have hs := (hstmt8 _ h3).2.2.2 idx v0 v1 v2 v3 rfl
      unfold hop4PubIoMapOpt
      have hge4 : ¬ idx.toNat < 4 := by omega
      have hge8 : ¬ idx.toNat < 8 := by omega
      simp only [hge4, hge8, hs.2.1, ↓reduceIte]; rw [hs.2.2]
    · dsimp only [optGl] at hopt
      cases hopt4 : hop4aVk? <;> rw [hopt4] at hopt
      · cases hopt
      · rename_i h4a
        have hs := (stmtPubIo_no_romBase 12 (by decide) h4a _ hopt).2.2.2 idx v0 v1 v2 v3 rfl
        unfold hop4PubIoMapOpt
        have hge4 : ¬ idx.toNat < 4 := by omega
        have hge8 : ¬ idx.toNat < 8 := by omega
        have hge12 : ¬ idx.toNat < 12 := by omega
        simp only [hge4, hge8, hge12, hs.2.1, ↓reduceIte]; rw [hs.2.2]
    · rw [digest64SignedPubEntries_gl_list] at h4
      rcases List.mem_map.mp h4 with ⟨k, _, heq⟩
      have hidx := (List.cons.inj (Prod.mk.inj (Prod.mk.inj heq).2).2).1
      exact absurd hidx.symm (hnoRom ⟨k.val, by omega⟩)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h5
      rcases h5 with h | h | h | h | h | h | h
      · have hidx := (List.cons.inj (Prod.mk.inj (Prod.mk.inj h).2).2).1
        exact absurd hidx.symm (hnoRom ⟨4, by decide⟩).symm
      all_goals (have htag := congrArg (fun x : GlBusItem => x.2.1) h; dsimp only at htag; exact absurd htag (by decide))

/-- Instantiate `SharedAuthTrace` for `WhirVerAirBusCtx` (`Hop 4a` / `Hop 4b` direct & bridged)! -/
def WhirVerAirBusCtx.toSharedAuth {m : ℕ} {phaseTable : Array PhaseEntry}
    {W : Fin (2 ^ (m - 2)) → MacroRow Goldilocks} {cfg : WhirVerConfig}
    {innerVk claim hop3Vk : Digest64} {hop4aVk? : Option Digest64}
    (C : WhirVerAirBusCtx m phaseTable W (hop4WhirVerSignedPubEntriesOpt cfg innerVk claim hop3Vk hop4aVk?))
    (dag : Array DagEntry)
    (hSsa : DagEntriesSsa dag)
    (hCfgLen : cfg.dagLen = dag.size)
    (hCfgDig : cfg.innerDagDigest64 = dagDigest64With blake2bWhirOracle dag) :
    SharedAuthTrace m W (whirVerRowBusItems phaseTable W)
      (negSignedPubGlItems (hop4WhirVerSignedPubEntriesOpt cfg innerVk claim hop3Vk hop4aVk?))
      (hop4PubIoMapOpt innerVk claim hop3Vk hop4aVk?)
      (encodeDagBytes dag) cfg.innerDagDigest64 (dag.size / 8) where
  b2 := C.toSharedBlake2b
  hK_ge := by have := hSsa.1; omega
  hK_lt := by have := hSsa.2.1; have := hSsa.2.2.1; omega
  htargetSz := by rw [encodeDagBytes_size]; have := hSsa.2.1; omega
  htargetDig := by rw [hCfgDig]; rfl
  isAuthRow := fun g => whirVerRowModeOf (W g) = .sDagAuth
  isDChain := fun g => whirVerRowModeOf (W g) = .dChain
  isDPub := fun g => whirVerRowModeOf (W g) = .dPub
  hAuthRow := fun g hg => by
    have hf := sDagAuth_row_fields C hg
    refine ⟨hf.1, hf.2.1, hf.2.2.1, ?_, ?_⟩
    · unfold whirVerRowBusItems; dsimp only; rw [hg]; unfold sDagAuthBusItems
      rw [List.filter_append, List.filter_eq_nil_iff.mpr (fun it hit => by
          rcases List.mem_flatMap.mp hit with ⟨_, _, hm⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl <;> simp [tagXor, tagRomChain]), List.nil_append]
      simp [tagXor, tagRomChain, tagRomBlkAuth, tagU64Pack, tagDagOp, tagExt5Bus]
    · unfold whirVerRowBusItems; dsimp only; rw [hg]; unfold sDagAuthBusItems
      rw [List.filter_append, List.filter_eq_nil_iff.mpr (fun it hit => by
          rcases List.mem_flatMap.mp hit with ⟨_, _, hm⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl <;> simp [tagXor, tagRomBlkAuth]), List.nil_append]
      simp [tagXor, tagRomChain, tagRomBlkAuth, tagU64Pack, tagDagOp, tagExt5Bus]
  hDChain := fun g hg =>
    ⟨by unfold whirVerRowBusItems; dsimp only; rw [hg],
     selT (W g) * selWhirVerSub (W g) ⟨12, by decide⟩,
     (C.mode_iff g).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.mpr hg, C.hDChainRes g⟩
  hDPub := fun g hg => by unfold whirVerRowBusItems; dsimp only; rw [hg]
  hDisjAuthChain := fun g ⟨h1, h2⟩ => by rw [h1] at h2; cases h2
  hDisjAuthPub := fun g ⟨h1, h2⟩ => by rw [h1] at h2; cases h2
  hDisjChainPub := fun g ⟨h1, h2⟩ => by rw [h1] at h2; cases h2
  hRomChainOther := fun g hne => by
    rw [List.filter_eq_nil_iff]
    intro it hit; simp only [decide_eq_true_eq]
    unfold whirVerRowBusItems at hit; dsimp only at hit
    cases hmd : whirVerRowModeOf (W g) <;> rw [hmd] at hit
    · exact glBusInTags_ne (gCallBusItems_inTags _ _ _) (by decide) hit
    · exact glBusInTags_ne (b2InitBusItems_inTags _ _) (by decide) hit
    · exact glBusInTags_ne (b2FinBusItems_inTags _ _ _) (by decide) hit
    · exact glBusInTags_ne (ext5DagBusItems_inTags _) (by decide) hit
    · exact glBusInTags_ne (whirVerTableBusItems_inTags _ _ _ _) (by decide) hit
    · exact glBusInTags_ne (fsmMathABusItems_inTags _) (by decide) hit
    · exact glBusInTags_ne (fsmMerkleBusItems_inTags _) (by decide) hit
    · exact glBusInTags_ne (fsmMathBBusItems_inTags _) (by decide) hit
    · exact glBusInTags_ne (fsmChBusItems_inTags _) (by decide) hit
    · exact absurd hmd hne
    · exact glBusInTags_ne (sMemBusItems_inTags _) (by decide) hit
    · exact glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hit
    · exact glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hit
    · exact glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hit
    · exact glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hit
    · exact glBusInTags_ne (whirVerDMerkleBusItems_inTags _) (by decide) hit
    · exact glBusInTags_ne (dPackBusItems_inTags _) (by decide) hit
    · exact glBusInTags_ne (dChainBusItems_inTags _) (by decide) hit
    · exact glBusInTags_ne (dPubBusItems_inTags _) (by decide) hit
  hRomBlkOther := fun g hna hnc => by
    rw [List.filter_eq_nil_iff]
    intro it hit; simp only [decide_eq_true_eq]
    unfold whirVerRowBusItems at hit; dsimp only at hit
    cases hmd : whirVerRowModeOf (W g) <;> rw [hmd] at hit
    · exact glBusInTags_ne (gCallBusItems_inTags _ _ _) (by decide) hit
    · exact glBusInTags_ne (b2InitBusItems_inTags _ _) (by decide) hit
    · exact glBusInTags_ne (b2FinBusItems_inTags _ _ _) (by decide) hit
    · exact glBusInTags_ne (ext5DagBusItems_inTags _) (by decide) hit
    · exact glBusInTags_ne (whirVerTableBusItems_inTags _ _ _ _) (by decide) hit
    · exact glBusInTags_ne (fsmMathABusItems_inTags _) (by decide) hit
    · exact glBusInTags_ne (fsmMerkleBusItems_inTags _) (by decide) hit
    · exact glBusInTags_ne (fsmMathBBusItems_inTags _) (by decide) hit
    · exact glBusInTags_ne (fsmChBusItems_inTags _) (by decide) hit
    · exact absurd hmd hna
    · exact glBusInTags_ne (sMemBusItems_inTags _) (by decide) hit
    · exact glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hit
    · exact glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hit
    · exact glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hit
    · exact glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hit
    · exact glBusInTags_ne (whirVerDMerkleBusItems_inTags _) (by decide) hit
    · exact glBusInTags_ne (dPackBusItems_inTags _) (by decide) hit
    · exact absurd hmd hnc
    · exact glBusInTags_ne (dPubBusItems_inTags _) (by decide) hit
  hRomHashOther := fun g hnc hnp => by
    rw [List.filter_eq_nil_iff]
    intro it hit; simp only [decide_eq_true_eq]
    unfold whirVerRowBusItems at hit; dsimp only at hit
    cases hmd : whirVerRowModeOf (W g) <;> rw [hmd] at hit
    · exact glBusInTags_ne (gCallBusItems_inTags _ _ _) (by decide) hit
    · exact glBusInTags_ne (b2InitBusItems_inTags _ _) (by decide) hit
    · exact glBusInTags_ne (b2FinBusItems_inTags _ _ _) (by decide) hit
    · exact glBusInTags_ne (ext5DagBusItems_inTags _) (by decide) hit
    · exact glBusInTags_ne (whirVerTableBusItems_inTags _ _ _ _) (by decide) hit
    · exact glBusInTags_ne (fsmMathABusItems_inTags _) (by decide) hit
    · exact glBusInTags_ne (fsmMerkleBusItems_inTags _) (by decide) hit
    · exact glBusInTags_ne (fsmMathBBusItems_inTags _) (by decide) hit
    · exact glBusInTags_ne (fsmChBusItems_inTags _) (by decide) hit
    · exact glBusInTags_ne (sDagAuthBusItems_inTags _) (by decide) hit
    · exact glBusInTags_ne (sMemBusItems_inTags _) (by decide) hit
    · exact glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hit
    · exact glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hit
    · exact glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hit
    · exact glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hit
    · exact glBusInTags_ne (whirVerDMerkleBusItems_inTags _) (by decide) hit
    · exact glBusInTags_ne (dPackBusItems_inTags _) (by decide) hit
    · exact absurd hmd hnc
    · exact absurd hmd hnp
  hPubIoOther := fun g hnp it hit htag => by
    unfold whirVerRowBusItems at hit; dsimp only at hit
    cases hmd : whirVerRowModeOf (W g) <;> rw [hmd] at hit
    · exact absurd htag (glBusInTags_ne (gCallBusItems_inTags _ _ _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (b2InitBusItems_inTags _ _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (b2FinBusItems_inTags _ _ _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (ext5DagBusItems_inTags _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (whirVerTableBusItems_inTags _ _ _ _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (fsmMathABusItems_inTags _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (fsmMerkleBusItems_inTags _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (fsmMathBBusItems_inTags _) (by decide) hit)
    · unfold fsmChBusItems fsmHeaderBusItems at hit
      rcases List.mem_append.mp hit with hL | hR
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
        rcases hL with rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only at htag; exact absurd htag (by decide))
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hR
        rcases hR with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals try (dsimp only at htag; exact absurd htag (by decide))
        exact C.fsmChOh_bool hmd ⟨0, by decide⟩
    · exact absurd htag (glBusInTags_ne (sDagAuthBusItems_inTags _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (sMemBusItems_inTags _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (whirVerDMerkleBusItems_inTags _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (dPackBusItems_inTags _) (by decide) hit)
    · exact absurd htag (glBusInTags_ne (dChainBusItems_inTags _) (by decide) hit)
    · exact absurd hmd hnp
  hPubRomChain := by
    have h := (hop4WhirVerSignedPubEntriesOpt_auth_spec cfg innerVk claim hop3Vk hop4aVk?
      (by rw [hCfgLen]; exact hSsa.2.1)).1
    rwa [hCfgLen] at h
  hPubNoRomBlk := fun it hit => by
    rcases C.pubItems_tag hit with h | h | h | h <;> rw [h] <;> decide
  hPubNoRomHash := fun it hit => by
    rcases C.pubItems_tag hit with h | h | h | h <;> rw [h] <;> decide
  hPubIoItems := by
    have h := (hop4WhirVerSignedPubEntriesOpt_auth_spec cfg innerVk claim hop3Vk hop4aVk?
      (by rw [hCfgLen]; exact hSsa.2.1)).2
    rwa [hCfgLen] at h

private theorem ext5DagBusItems_mem_reads (w : MacroRow Goldilocks)
    (h0 : ext5InvMode w = 0) (k : Fin 3) :
    (1, tagExt5Bus, [w 3 ⟨3 + k.val, by omega⟩,
      w ⟨k.val, by omega⟩ 0, w ⟨k.val, by omega⟩ 1, w ⟨k.val, by omega⟩ 2,
      w ⟨k.val, by omega⟩ 3, w ⟨k.val, by omega⟩ 4]) ∈ ext5DagBusItems w ∧
    (1, tagExt5Bus, [w 3 ⟨6 + k.val, by omega⟩,
      w ⟨k.val, by omega⟩ 5, w ⟨k.val, by omega⟩ 6, w ⟨k.val, by omega⟩ 7,
      w ⟨k.val, by omega⟩ 8, w ⟨k.val, by omega⟩ 9]) ∈ ext5DagBusItems w ∧
    (1, tagExt5Bus, [w 3 ⟨9 + k.val, by omega⟩,
      w ⟨k.val, by omega⟩ 10, w ⟨k.val, by omega⟩ 11, w ⟨k.val, by omega⟩ 12,
      w ⟨k.val, by omega⟩ 13, w ⟨k.val, by omega⟩ 14]) ∈ ext5DagBusItems w := by
  have hnorm : (1 : Goldilocks) - ext5InvMode w = 1 := by rw [h0]; decide
  unfold ext5DagBusItems; dsimp only; rw [hnorm]
  fin_cases k
  · refine ⟨?_, ?_, ?_⟩
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self))
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
  · refine ⟨?_, ?_, ?_⟩
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self))
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
  · refine ⟨?_, ?_, ?_⟩
    · exact List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)
    · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))
    · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))

private theorem ext5FmaBank_sound (w : MacroRow Goldilocks) (hsE : selE w = 1)
    (hExt5Res : ∀ r ∈ ext5DagResiduals w, r = Goldilocks.zero) (bk : Fin 3) :
    ext5OfCoords (ext5Out w bk) =
      ext5OfCoords (ext5A w bk) * ext5OfCoords (ext5B w bk) + ext5OfCoords (ext5D w bk) := by
  apply ext5Fma_refines_mul_add
  intro r hr
  rw [← hsE] at hr
  unfold ext5DagResiduals at hExt5Res
  fin_cases bk
  · exact hExt5Res r (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hr))))
  · exact hExt5Res r (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hr))))
  · exact hExt5Res r (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hr)))

private theorem whirVer_sDagAuth_row_decoded {m : ℕ} {phaseTable : Array PhaseEntry}
    {W : Fin (2 ^ (m - 2)) → MacroRow Goldilocks} {cfg : WhirVerConfig}
    {innerVk claim hop3Vk : Digest64} {hop4aVk? : Option Digest64}
    (C : WhirVerAirBusCtx m phaseTable W (hop4WhirVerSignedPubEntriesOpt cfg innerVk claim hop3Vk hop4aVk?))
    (dag : Array DagEntry) (hSsa : DagEntriesSsa dag)
    (hCfgLen : cfg.dagLen = dag.size)
    (hCfgDig : cfg.innerDagDigest64 = dagDigest64With blake2bWhirOracle dag)
    (hNoColl : ¬ BadWhirVerDagHash W dag) :
    ∀ gR : Fin (2 ^ (m - 2)), whirVerRowModeOf (W gR) = .sDagAuth →
      ∃ hidx : (W gR 0 0).toNat < dag.size,
        match dag[(W gR 0 0).toNat]'hidx with
        | .const reg val =>
            W gR 0 9 = 1 ∧
            W gR 1 8 + Goldilocks.ofNat 256 * W gR 1 9 = Goldilocks.ofNat reg ∧
            lo32 (fun j : Fin 8 => W gR 1 ⟨j.val, by omega⟩) +
              Goldilocks.ofNat (2 ^ 32) * hi32 (fun j : Fin 8 => W gR 1 ⟨j.val, by omega⟩) = val
        | .ops g0 g1 =>
            W gR 0 9 = 0 ∧ W gR 0 10 = 0 ∧
            W gR 1 0 + Goldilocks.ofNat 256 * W gR 1 1 = Goldilocks.ofNat g0.ta ∧
            W gR 1 2 + Goldilocks.ofNat 256 * W gR 1 3 = Goldilocks.ofNat g0.tb ∧
            W gR 1 4 + Goldilocks.ofNat 256 * W gR 1 5 = Goldilocks.ofNat g0.td ∧
            W gR 1 6 + Goldilocks.ofNat 256 * W gR 1 7 = Goldilocks.ofNat g0.to_ ∧
            W gR 1 8 + Goldilocks.ofNat 256 * W gR 1 9 = Goldilocks.ofNat g1.ta ∧
            W gR 1 10 + Goldilocks.ofNat 256 * W gR 1 11 = Goldilocks.ofNat g1.tb ∧
            W gR 1 12 + Goldilocks.ofNat 256 * W gR 1 13 = Goldilocks.ofNat g1.td ∧
            W gR 1 14 + Goldilocks.ofNat 256 * W gR 1 15 = Goldilocks.ofNat g1.to_ := by
  classical
  let A := C.toSharedAuth dag hSsa hCfgLen hCfgDig
  let T := C.toSharedBlake2b
  have hNoCollA : ¬ BadRomDagHash W A.isDChain (fun g => A.b2.isSM g 0) (encodeDagBytes dag) (dag.size / 8) := by
    have hsm0 : ∀ g, A.b2.isSM g 0 ↔ whirVerRowModeOf (W g) = .sM0 := fun g => by
      constructor
      · intro h; rcases h with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩; exact h; cases h; cases h; cases h
      · intro h; exact Or.inl ⟨rfl, h⟩
    intro hb; apply hNoColl
    exact (badRomDagHash_congr (fun _ => Iff.rfl) hsm0).mp hb
  have hAuthPack := A.authRow_pack_eq_target hNoCollA
  have h8k : 8 * (dag.size / 8) = dag.size := by have := hSsa.2.1; omega
  intro gR hgR
  have hFields := sDagAuth_row_fields C hgR
  have hAuth := hAuthPack gR hgR
  have hidxLt : (W gR 0 0).toNat < dag.size := by have := hAuth.1; omega
  let dbLo : Fin 8 → Goldilocks := fun j => W gR 1 ⟨j.val, by omega⟩
  let dbHi : Fin 8 → Goldilocks := fun j => W gR 1 ⟨8 + j.val, by omega⟩
  let pid := Goldilocks.ofNat 8 * W gR 0 3 + W gR 0 5
  have hPackMem : (-(Goldilocks.ofNat 4), tagU64Pack, [pid, lo32 dbLo, hi32 dbLo, lo32 dbHi, hi32 dbHi]) ∈
      (List.finRange (2 ^ (m - 2))).flatMap (whirVerRowBusItems phaseTable W) :=
    List.mem_flatMap.mpr ⟨gR, List.mem_finRange gR, by
        unfold whirVerRowBusItems; dsimp only; rw [hgR]; unfold sDagAuthBusItems
        exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))⟩
  obtain ⟨_, _, _, _, _, _, _, _, hPackEq⟩ := T.u64Pack_exact (Or.inl hPackMem)
  -- Prove `(W gR 0 3).toNat < 2^(m-4)` via `TAG_ROM_BLK_AUTH` + `d_chain` `B2Init`!
  have hHBlkLt : (W gR 0 3).toNat < 2 ^ (m - 4) := by
    have hcnt := A.romBlkAuth_count_eq (W gR 0 3) (W gR 0 4)
    dsimp only at hcnt
    have haPos : 0 < ((List.finRange (2 ^ (m - 2))).filter fun g =>
        decide (A.isAuthRow g ∧ W g 0 3 = W gR 0 3 ∧ W g 0 4 = W gR 0 4)).length :=
      List.length_pos_of_mem (List.mem_filter.mpr ⟨List.mem_finRange gR, decide_eq_true ⟨hgR, rfl, rfl⟩⟩)
    obtain ⟨gC, hgC⟩ := List.length_pos_iff_exists_mem.mp (by omega : 0 < ((List.finRange (2 ^ (m - 2))).filter fun g =>
        decide (A.isDChain g ∧ W g 2 6 = 1 ∧ W g 2 2 = W gR 0 3 ∧ W g 2 12 = W gR 0 4)).length)
    obtain ⟨hcC, h6C, hhC, _⟩ := of_decide_eq_true (List.mem_filter.mp hgC).2
    have h7C := (dChainResidualsWith_rom_blk_sound (W gC)
      ((C.mode_iff gC).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.mpr hcC) (C.hDChainRes gC) h6C).1
    have hIn0 : (-1, tagB2In, [W gC 2 2, Goldilocks.ofNat 0, 0, W gC 0 0, W gC 0 1, W gC 2 0, W gC 2 1]) ∈
        (List.finRange (2 ^ (m - 2))).flatMap (whirVerRowBusItems phaseTable W) :=
      List.mem_flatMap.mpr ⟨gC, List.mem_finRange gC, by
        unfold whirVerRowBusItems; dsimp only; rw [hcC]; unfold dChainBusItems
        refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_left _ (List.mem_append_left _
            (List.mem_flatMap.mpr ⟨⟨0, by decide⟩, List.mem_finRange _, ?_⟩)))))
        simp [h7C]⟩
    have hm1_ne0 : (-1 : Goldilocks) ≠ 0 := by decide
    have hm1_neg : -(-1 : Goldilocks) = 1 := by decide
    obtain ⟨itB, _, htagB, hvalsB, gBI, hgBI, hmemBI⟩ :=
      glBus_exists_server_of_const_client T.hwt T.hbal tagB2In (by decide)
        [W gC 2 2, Goldilocks.ofNat 0, 0, W gC 0 0, W gC 0 1, W gC 2 0, W gC 2 1] rfl (-1 : Goldilocks) hm1_ne0
        (fun it => ∃ g : Fin (2 ^ (m - 2)), selBInit (W g) = 1 ∧ it ∈ whirVerRowBusItems phaseTable W g)
        (Or.inr (by rw [hm1_neg, show (1 : Goldilocks).toNat = 1 by decide, one_mul]; exact T.bus_length_lt))
        ⟨_, List.mem_append_left _ hIn0, rfl, rfl, rfl⟩
        (fun it hit ht _ => by
          rcases List.mem_append.mp hit with h1 | h2
          · rcases List.mem_flatMap.mp h1 with ⟨g', _, hm⟩
            rcases T.hB2InOnly g' it hm ht with hm1 | h0 | hBI
            · exact Or.inl hm1
            · exact Or.inr (Or.inl h0)
            · exact Or.inr (Or.inr ⟨g', hBI, hm⟩)
          · exact absurd ht (T.hNoPubInt it h2).2.1)
    rw [(T.hBIRes gBI hgBI).1] at hmemBI
    unfold b2InitBusItems at hmemBI
    simp only [List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hmemBI
    rcases hmemBI with (⟨_, _, rfl | rfl⟩ | ⟨_, _, rfl⟩) | (rfl | rfl | rfl | rfl)
    all_goals try (dsimp only at htagB; exact absurd htagB (by decide))
    all_goals
      dsimp only at hvalsB
      have hhEq := (List.cons.inj hvalsB).1
      rw [halfRoundOfBits_bitsOfNat (by have := T.hm_ge; omega) gBI] at hhEq
      rw [← hhC, ← hhEq, gl_ofNat_toNat_eq_of_lt (by
        have hlt := gBI.isLt
        have hm4 : 2 ^ (m - 2) = 4 * 2 ^ (m - 4) := by have := T.hm_ge; rw [show m - 2 = 2 + (m - 4) by omega, pow_add]; norm_num
        have hpow : 2 ^ (m - 4) ≤ 2 ^ 23 := Nat.pow_le_pow_right (by decide) (by have := T.hm_le; omega)
        unfold Goldilocks.order; omega)]
      have hlt := gBI.isLt
      have hm4 : 2 ^ (m - 2) = 4 * 2 ^ (m - 4) := by have := T.hm_ge; rw [show m - 2 = 2 + (m - 4) by omega, pow_add]; norm_num
      omega
  have hPidToNat : pid.toNat = 8 * (W gR 0 3).toNat + (W gR 0 5).toNat := by
    have hpow : 2 ^ (m - 4) ≤ 2 ^ 23 := Nat.pow_le_pow_right (by decide) (by have := T.hm_le; omega)
    have h5lt : (W gR 0 5).toNat < 8 := hFields.2.1
    have heq : pid = Goldilocks.ofNat (8 * (W gR 0 3).toNat + (W gR 0 5).toNat) := toZMod_injective (by
      dsimp only [pid]
      rw [Goldilocks.toZMod_add, Goldilocks.toZMod_mul, toZMod_ofNat, toZMod_ofNat,
          gl_toZMod_eq_natCast_toNat (W gR 0 3), gl_toZMod_eq_natCast_toNat (W gR 0 5)]
      push_cast; ring)
    rw [heq, gl_ofNat_toNat_eq_of_lt (by unfold Goldilocks.order; omega)]
  change packTableOfTrace W (fun g => A.b2.isSM g 0) pid.toNat = _ at hPackEq
  rw [hPidToNat, hAuth.2.2.2] at hPackEq
  have hbLt := hFields.2.2.2.2.2.2
  have hLoToNat : ∀ (u : Fin 8 → Goldilocks), (∀ j, (u j).toNat < 256) →
      (lo32 u).toNat = lo32Nat (fun j => (u j).toNat) ∧
      (hi32 u).toNat = hi32Nat (fun j => (u j).toNat) := fun u hu => by
    have hl := toZMod_lo32 u (fun j => (u j).toNat) (fun j => by rw [gl_toNat_eq_toZMod_val, ZMod.natCast_zmod_val])
    have hh := toZMod_hi32 u (fun j => (u j).toNat) (fun j => by rw [gl_toNat_eq_toZMod_val, ZMod.natCast_zmod_val])
    have heql : lo32 u = Goldilocks.ofNat (lo32Nat fun j => (u j).toNat) := toZMod_injective (by rw [hl, toZMod_ofNat])
    have heqh : hi32 u = Goldilocks.ofNat (hi32Nat fun j => (u j).toNat) := toZMod_injective (by rw [hh, toZMod_ofNat])
    exact ⟨by rw [heql, gl_ofNat_toNat_eq_of_lt (by have := lo32Nat_lt _ hu; unfold Goldilocks.order; omega)],
           by rw [heqh, gl_ofNat_toNat_eq_of_lt (by have := hi32Nat_lt _ hu; unfold Goldilocks.order; omega)]⟩
  have h0L := hLoToNat dbLo (fun j => hbLt ⟨j.val, by omega⟩)
  have h1L := hLoToNat dbHi (fun j => hbLt ⟨8 + j.val, by omega⟩)
  have hw0B : u64OfBytes (fun j : Fin 8 => (W gR 1 ⟨j.val, by omega⟩).toNat) =
      LittleEndian.word64 (encodeDagBytes dag) (16 * (W gR 0 0).toNat) := by
    have := congrArg Prod.fst hPackEq
    rw [h0L.1, h0L.2, u64OfHalves_eq_u64OfBytes (fun j => hbLt ⟨j.val, by omega⟩)] at this
    exact this.symm
  have hw1B : u64OfBytes (fun j : Fin 8 => (W gR 1 ⟨8 + j.val, by omega⟩).toNat) =
      LittleEndian.word64 (encodeDagBytes dag) (16 * (W gR 0 0).toNat + 8) := by
    have := congrArg Prod.snd hPackEq
    rw [h1L.1, h1L.2, u64OfHalves_eq_u64OfBytes (fun j => hbLt ⟨8 + j.val, by omega⟩)] at this
    exact this.symm
  have hBytes := encodeDagBytes_bytes_of_words dag hidxLt (b := fun k : Fin 16 => (W gR 1 ⟨k.val, by omega⟩).toNat)
    hbLt hw0B hw1B
  have hPair : ∀ (i : ℕ) (hi : i + 1 < 16) (v : ℕ), v < 65536 →
      (W gR 1 ⟨i, by omega⟩).toNat = v % 256 →
      (W gR 1 ⟨i + 1, by omega⟩).toNat = (v / 256) % 256 →
      W gR 1 ⟨i, by omega⟩ + Goldilocks.ofNat 256 * W gR 1 ⟨i + 1, by omega⟩ = Goldilocks.ofNat v := by
    intro i hi v hv hlo hhi
    have hdiv : (v / 256) % 256 = v / 256 := Nat.mod_eq_of_lt (by omega)
    rw [hdiv] at hhi
    apply toZMod_injective
    rw [Goldilocks.toZMod_add, Goldilocks.toZMod_mul, toZMod_ofNat, toZMod_ofNat,
        gl_toZMod_eq_natCast_toNat (W gR 1 ⟨i, by omega⟩),
        gl_toZMod_eq_natCast_toNat (W gR 1 ⟨i + 1, by omega⟩), hlo, hhi]
    have : (v % 256) + 256 * (v / 256) = v := by omega
    have hcast : (((v % 256) + 256 * (v / 256) : ℕ) : GoldilocksField) = (v : GoldilocksField) := by rw [this]
    simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using hcast
  refine ⟨hidxLt, ?_⟩
  have hSsaI := hSsa.2.2.2.1 (W gR 0 0).toNat hidxLt
  cases hEnt : dag[(W gR 0 0).toNat]'hidxLt with
  | const reg val =>
    rw [hEnt] at hSsaI
    have hSpecC := encodeDagEntry16B_const_spec reg val
    have hb15 : (W gR 1 15).toNat = 255 := by
      have h := hBytes ⟨15, by decide⟩; change (W gR 1 15).toNat = _ at h
      rw [hEnt] at h; exact h.trans hSpecC.2.2.2
    have hIsC1 : W gR 0 9 = 1 := by
      rcases hFields.2.2.2.1 with h0 | h1
      · have := (hFields.2.2.2.2.1 h0).2; omega
      · exact h1
    have hb8 := hBytes ⟨8, by decide⟩; have hb9 := hBytes ⟨9, by decide⟩
    dsimp only at hb8 hb9; rw [hEnt] at hb8 hb9
    have hRegEq := hPair 8 (by decide) reg (by unfold dagInvSentinel at hSsaI; omega)
      (hb8.trans hSpecC.2.1) (hb9.trans hSpecC.2.2.1)
    -- Decode `val`: `word64 (encodeDagEntry16B (.const reg val)) 0 = val.toNat.toUInt64`!
    have hValW : u64OfBytes (fun j : Fin 8 => (W gR 1 ⟨j.val, by omega⟩).toNat) = val.toNat.toUInt64 := by
      have hfun : (fun j : Fin 8 => (W gR 1 ⟨j.val, by omega⟩).toNat) =
          (fun j : Fin 8 => (LittleEndian.byteOrZero (encodeDagEntry16B (.const reg val)) (0 + j.val)).toNat) := by
        funext j
        have hj := hBytes ⟨j.val, by omega⟩; dsimp only at hj
        rw [hEnt] at hj; rw [Nat.zero_add]; exact hj
      rw [hfun, ← word64_eq_u64OfBytes]
      exact hSpecC.1
    have hValNat := congrArg UInt64.toNat hValW
    rw [← u64OfHalves_eq_u64OfBytes (fun j => hbLt ⟨j.val, by omega⟩),
        u64OfHalves_toNat _ _ (lo32Nat_lt _ (fun j => hbLt ⟨j.val, by omega⟩))
          (hi32Nat_lt _ (fun j => hbLt ⟨j.val, by omega⟩)),
        UInt64.toNat_ofNat',
        Nat.mod_eq_of_lt (by have := Goldilocks.toNat_lt_order val; unfold Goldilocks.order at *; omega)] at hValNat
    have hValEq : lo32 dbLo + Goldilocks.ofNat (2 ^ 32) * hi32 dbLo = val := by
      apply toZMod_injective
      rw [Goldilocks.toZMod_add, Goldilocks.toZMod_mul, toZMod_ofNat,
          gl_toZMod_eq_natCast_toNat (lo32 dbLo), gl_toZMod_eq_natCast_toNat (hi32 dbLo),
          gl_toZMod_eq_natCast_toNat val, h0L.1, h0L.2]
      have hcast : ((lo32Nat (fun j => (dbLo j).toNat) + 2 ^ 32 * hi32Nat (fun j => (dbLo j).toNat) : ℕ) : GoldilocksField) =
          (val.toNat : GoldilocksField) := by rw [hValNat]
      simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hcast
    exact ⟨hIsC1, hRegEq, hValEq⟩
  | ops g0 g1 =>
    rw [hEnt] at hSsaI
    have hSpecO := encodeDagEntry16B_ops_bytes g0 g1
    have hb15 : (W gR 1 15).toNat = (g1.to_ / 256) % 256 := by
      have h := hBytes ⟨15, by decide⟩; change (W gR 1 15).toNat = _ at h
      rw [hEnt] at h; exact h.trans hSpecO.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    have hIsC0 : W gR 0 9 = 0 := by
      rcases hFields.2.2.2.1 with h0 | h1
      · exact h0
      · have hb15Eq := (hFields.2.2.2.2.2.1 h1).1
        rw [hb15Eq, gl_ofNat_toNat_eq_of_lt (by unfold Goldilocks.order; decide)] at hb15
        omega
    have hMultC0 := (hFields.2.2.2.2.1 hIsC0).1
    have hB : ∀ k : Fin 16, (W gR 1 ⟨k.val, by omega⟩).toNat =
        (LittleEndian.byteOrZero (encodeDagEntry16B (.ops g0 g1)) k.val).toNat := fun k => by
      have hk := hBytes k; rwa [hEnt] at hk
    refine ⟨hIsC0, hMultC0,
      hPair 0 (by decide) g0.ta hSsaI.1 ((hB 0).trans hSpecO.1) ((hB 1).trans hSpecO.2.1),
      hPair 2 (by decide) g0.tb hSsaI.2.1 ((hB 2).trans hSpecO.2.2.1) ((hB 3).trans hSpecO.2.2.2.1),
      hPair 4 (by decide) g0.td hSsaI.2.2.1 ((hB 4).trans hSpecO.2.2.2.2.1) ((hB 5).trans hSpecO.2.2.2.2.2.1),
      hPair 6 (by decide) g0.to_ (by unfold dagInvSentinel at hSsaI; omega) ((hB 6).trans hSpecO.2.2.2.2.2.2.1) ((hB 7).trans hSpecO.2.2.2.2.2.2.2.1),
      hPair 8 (by decide) g1.ta hSsaI.2.2.2.2.1 ((hB 8).trans hSpecO.2.2.2.2.2.2.2.2.1) ((hB 9).trans hSpecO.2.2.2.2.2.2.2.2.2.1),
      hPair 10 (by decide) g1.tb hSsaI.2.2.2.2.2.1 ((hB 10).trans hSpecO.2.2.2.2.2.2.2.2.2.2.1) ((hB 11).trans hSpecO.2.2.2.2.2.2.2.2.2.2.2.1),
      hPair 12 (by decide) g1.td hSsaI.2.2.2.2.2.2.1 ((hB 12).trans hSpecO.2.2.2.2.2.2.2.2.2.2.2.2.1) ((hB 13).trans hSpecO.2.2.2.2.2.2.2.2.2.2.2.2.2.1),
      hPair 14 (by decide) g1.to_ (by omega) ((hB 14).trans hSpecO.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ((hB 15).trans hSpecO.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)⟩

/-- **Master `WhirVerAir` `DagSatisfied` + `WhirVerChRpc.{rpc0, rpc11, rpc12}` Extraction Theorem:**
Even with completely unconstrained `Goldilocks` output multiplicities `outMult` (`s_E`),
`multC` (`s_DagAuth`), and `p2` (`OP_CH_DAG_PUSH`), under `DagEntriesSsa dag`,
`WhirVerDagPushOk W dag`, and `¬ BadWhirVerDagHash W dag`:
1. `DagSatisfied dag (dagRegsOfTrace W dag)` holds verbatim!
2. Every `s_FsmCh` row satisfies `WhirVerChRpc.rpc0`, `rpc11`, and `rpc12` for
   `(hop4PubIoMapOpt innerVk claim hop3Vk hop4aVk?, dagRegsOfTrace W dag)`! -/
theorem WhirVerAirBusCtx.dag_and_ext5_sound {m : ℕ} {phaseTable : Array PhaseEntry}
    {W : Fin (2 ^ (m - 2)) → MacroRow Goldilocks} {cfg : WhirVerConfig}
    {innerVk claim hop3Vk : Digest64} {hop4aVk? : Option Digest64}
    (C : WhirVerAirBusCtx m phaseTable W (hop4WhirVerSignedPubEntriesOpt cfg innerVk claim hop3Vk hop4aVk?))
    (dag : Array DagEntry)
    (hSsa : DagEntriesSsa dag)
    (hPushOk : WhirVerDagPushOk W dag)
    (hCfgLen : cfg.dagLen = dag.size)
    (hCfgDig : cfg.innerDagDigest64 = dagDigest64With blake2bWhirOracle dag)
    (hNoColl : ¬ BadWhirVerDagHash W dag) :
    let dagRegs := dagRegsOfTrace W dag
    DagSatisfied dag dagRegs ∧
    (∀ g : Fin (2 ^ (m - 2)), whirVerRowModeOf (W g) = .sFsmCh →
      (fsmChOh (W g) ⟨0, by decide⟩ = 1 →
        hop4PubIoMapOpt innerVk claim hop3Vk hop4aVk? (W g 1 18 + W g 1 4).toNat =
          some (W g 0 0, W g 0 1, W g 0 2, W g 0 3)) ∧
      (fsmChOh (W g) ⟨11, by decide⟩ = 1 →
        dagRegs (W g 1 18 + W g 1 4).toNat = ⟨W g 2 0, W g 2 1, W g 2 2, W g 2 3, W g 2 4⟩) ∧
      (fsmChOh (W g) ⟨12, by decide⟩ = 1 →
        dagRegs (W g 1 18 + W g 1 4).toNat = ⟨W g 0 0, W g 0 1, W g 0 2, W g 0 3, W g 0 4⟩)) := by
  classical
  let A := C.toSharedAuth dag hSsa hCfgLen hCfgDig
  let T := C.toSharedBlake2b
  let dagRegs := dagRegsOfTrace W dag
  have hPubClient := (A.dPub_unique_and_client_pubIo_sound).2
  have h8k : 8 * (dag.size / 8) = dag.size := by have := hSsa.2.1; omega
  have hDagRowDecoded := whirVer_sDagAuth_row_decoded C dag hSsa hCfgLen hCfgDig hNoColl
  -- Step B: Exact `TAG_DAG_OP` balance (`±1/0` everywhere!):
  -- 1. Every active `s_E` bank `(g, k)` matches a `.ops` gate in `dag`!
  -- 2. Every `.ops` gate in `dag` is executed by a UNIQUE active `s_E` bank `(g, k)`!
  have hInvMBool : ∀ g : Fin (2 ^ (m - 2)), whirVerRowModeOf (W g) = .sE →
      ext5InvMode (W g) = 0 ∨ ext5InvMode (W g) = 1 := fun g hg => by
    have hsE : selE (W g) = 1 := (C.mode_iff g).2.2.2.2.2.2.1.mpr hg
    have hr : selE (W g) * ext5InvMode (W g) * (ext5InvMode (W g) - 1) = Goldilocks.zero :=
      C.hExt5DagRes g _ (by
        unfold ext5DagResiduals
        exact List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self))
    exact gl_mul_sub_one_eq_zero (gl_mul_eq_zero_of_one hsE (toZMod_injective (by
      have hz := congrArg Goldilocks.toZMod hr; simpa [Goldilocks.toZMod_mul, mul_assoc] using hz)))
  let gateTuple (gate : DagGate) : List Goldilocks :=
    [Goldilocks.ofNat gate.ta, Goldilocks.ofNat gate.tb, Goldilocks.ofNat gate.td, Goldilocks.ofNat gate.to_]
  let bankOpTuple (g : Fin (2 ^ (m - 2))) (k : Fin 3) : List Goldilocks :=
    let invM := ext5InvMode (W g)
    let norm := (1 : Goldilocks) - invM
    match k.val with
    | 0 => [W g 3 3, norm * W g 3 6, norm * W g 3 9 + invM * Goldilocks.ofNat dagInvSentinel, W g 3 12]
    | 1 => [W g 3 4, W g 3 7, W g 3 10, W g 3 13]
    | _ => [W g 3 5, W g 3 8, W g 3 11, W g 3 14]
  let bankActive (g : Fin (2 ^ (m - 2))) (k : Fin 3) : Prop :=
    whirVerRowModeOf (W g) = .sE ∧ (k.val = 0 ∨ ext5InvMode (W g) = 0)
  have hDagOpCount : ∀ tup : List Goldilocks, tup.length = 4 →
      (((List.finRange (2 ^ (m - 2))).flatMap fun g =>
          (List.finRange 3).filter fun k => decide (bankActive g k ∧ bankOpTuple g k = tup)).length : ℤ) =
      (((List.finRange (2 ^ (m - 2))).filter fun g =>
          decide (whirVerRowModeOf (W g) = .sDagAuth ∧ W g 0 9 = 0 ∧
            [W g 1 0 + Goldilocks.ofNat 256 * W g 1 1, W g 1 2 + Goldilocks.ofNat 256 * W g 1 3,
             W g 1 4 + Goldilocks.ofNat 256 * W g 1 5, W g 1 6 + Goldilocks.ofNat 256 * W g 1 7] = tup)).length : ℤ) +
      (((List.finRange (2 ^ (m - 2))).filter fun g =>
          decide (whirVerRowModeOf (W g) = .sDagAuth ∧ W g 0 9 = 0 ∧
            [W g 1 8 + Goldilocks.ofNat 256 * W g 1 9, W g 1 10 + Goldilocks.ofNat 256 * W g 1 11,
             W g 1 12 + Goldilocks.ofNat 256 * W g 1 13, W g 1 14 + Goldilocks.ofNat 256 * W g 1 15] = tup)).length : ℤ) := by
    intro tup htupLen
    have hunit : ∀ it ∈ ((List.finRange (2 ^ (m - 2))).flatMap (whirVerRowBusItems phaseTable W) ++
          negSignedPubGlItems (hop4WhirVerSignedPubEntriesOpt cfg innerVk claim hop3Vk hop4aVk?)),
        it.2.1 = tagDagOp → it.2.2 = tup → it.1 = 0 ∨ it.1 = 1 ∨ it.1 = -1 := by
      intro it hit htag _
      rcases List.mem_append.mp hit with htr | hpub
      · rcases List.mem_flatMap.mp htr with ⟨g, _, hm⟩
        unfold whirVerRowBusItems at hm; dsimp only at hm
        cases hmd : whirVerRowModeOf (W g) <;> rw [hmd] at hm
        · exact absurd htag (glBusInTags_ne (gCallBusItems_inTags _ _ _) (by decide) hm)
        · exact absurd htag (glBusInTags_ne (b2InitBusItems_inTags _ _) (by decide) hm)
        · exact absurd htag (glBusInTags_ne (b2FinBusItems_inTags _ _ _) (by decide) hm)
        · unfold ext5DagBusItems at hm
          rcases List.mem_append.mp hm with hL | hR
          · rcases List.mem_append.mp hL with hLL | hLR
            · rcases List.mem_append.mp hLL with hLLL | hLLR
              · simp only [List.mem_cons, List.not_mem_nil, or_false] at hLLL
                rcases hLLL with rfl | rfl | rfl | rfl <;> (dsimp only at htag; exact absurd htag (by decide))
              · simp only [List.mem_cons, List.not_mem_nil, or_false] at hLLR
                rcases hLLR with rfl | rfl | rfl | rfl <;> (dsimp only at htag; exact absurd htag (by decide))
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hLR
              rcases hLR with rfl | rfl | rfl | rfl <;> (dsimp only at htag; exact absurd htag (by decide))
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hR
            rcases hR with rfl | rfl | rfl
            · exact Or.inr (Or.inl rfl)
            · rcases hInvMBool g hmd with h0 | h1
              · exact Or.inr (Or.inl (by dsimp only; rw [h0]; decide))
              · exact Or.inl (by dsimp only; rw [h1]; decide)
            · rcases hInvMBool g hmd with h0 | h1
              · exact Or.inr (Or.inl (by dsimp only; rw [h0]; decide))
              · exact Or.inl (by dsimp only; rw [h1]; decide)
        · exact absurd htag (glBusInTags_ne (whirVerTableBusItems_inTags _ _ _ _) (by decide) hm)
        · exact absurd htag (glBusInTags_ne (fsmMathABusItems_inTags _) (by decide) hm)
        · exact absurd htag (glBusInTags_ne (fsmMerkleBusItems_inTags _) (by decide) hm)
        · exact absurd htag (glBusInTags_ne (fsmMathBBusItems_inTags _) (by decide) hm)
        · exact absurd htag (glBusInTags_ne (fsmChBusItems_inTags _) (by decide) hm)
        · unfold sDagAuthBusItems at hm
          rcases List.mem_append.mp hm with hL | hR
          · rcases List.mem_flatMap.mp hL with ⟨_, _, hx⟩
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl <;> (dsimp only at htag; exact absurd htag (by decide))
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hR
            rcases hR with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            all_goals try (dsimp only at htag; exact absurd htag (by decide))
            all_goals
              rcases (sDagAuth_row_fields C hmd).2.2.2.1 with h0 | h1
              · exact Or.inr (Or.inr (by dsimp only; rw [h0]; decide))
              · exact Or.inl (by dsimp only; rw [h1]; decide)
        · exact absurd htag (glBusInTags_ne (sMemBusItems_inTags _) (by decide) hm)
        · exact absurd htag (glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hm)
        · exact absurd htag (glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hm)
        · exact absurd htag (glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hm)
        · exact absurd htag (glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hm)
        · exact absurd htag (glBusInTags_ne (whirVerDMerkleBusItems_inTags _) (by decide) hm)
        · exact absurd htag (glBusInTags_ne (dPackBusItems_inTags _) (by decide) hm)
        · exact absurd htag (glBusInTags_ne (dChainBusItems_inTags _) (by decide) hm)
        · exact absurd htag (glBusInTags_ne (dPubBusItems_inTags _) (by decide) hm)
      · rcases C.pubItems_tag hpub with h | h | h | h <;> rw [h] at htag <;> exact absurd htag (by decide)
    have h0 := glBus_netFlowInt_eq_zero T.hwt T.hbal T.bus_length_lt tagDagOp (by decide) tup htupLen hunit
    rw [glNetFlowInt_append] at h0
    have hpub0 : glNetFlowInt (negSignedPubGlItems (hop4WhirVerSignedPubEntriesOpt cfg innerVk claim hop3Vk hop4aVk?))
        tagDagOp tup = 0 := by
      rw [glNetFlowInt_filter_tag]
      have hempty : (negSignedPubGlItems (hop4WhirVerSignedPubEntriesOpt cfg innerVk claim hop3Vk hop4aVk?)).filter
          (fun it => decide (it.2.1 = tagDagOp)) = [] := by
        rw [List.filter_eq_nil_iff]; intro it hit; simp only [decide_eq_true_eq]
        rcases C.pubItems_tag hit with h | h | h | h <;> rw [h] <;> decide
      rw [hempty]; rfl
    rw [hpub0, add_zero, glNetFlowInt_flatMap] at h0
    have hrow : ∀ g : Fin (2 ^ (m - 2)),
        glNetFlowInt (whirVerRowBusItems phaseTable W g) tagDagOp tup =
        (((List.finRange 3).filter fun k => decide (bankActive g k ∧ bankOpTuple g k = tup)).length : ℤ) -
        (if whirVerRowModeOf (W g) = .sDagAuth ∧ W g 0 9 = 0 ∧
            [W g 1 0 + Goldilocks.ofNat 256 * W g 1 1, W g 1 2 + Goldilocks.ofNat 256 * W g 1 3,
             W g 1 4 + Goldilocks.ofNat 256 * W g 1 5, W g 1 6 + Goldilocks.ofNat 256 * W g 1 7] = tup then 1 else 0) -
        (if whirVerRowModeOf (W g) = .sDagAuth ∧ W g 0 9 = 0 ∧
            [W g 1 8 + Goldilocks.ofNat 256 * W g 1 9, W g 1 10 + Goldilocks.ofNat 256 * W g 1 11,
             W g 1 12 + Goldilocks.ofNat 256 * W g 1 13, W g 1 14 + Goldilocks.ofNat 256 * W g 1 15] = tup then 1 else 0) := fun g => by
      rw [glNetFlowInt_filter_tag]
      have hfilt_other : ∀ {l : List GlBusItem}, (∀ it ∈ l, it.2.1 ≠ tagDagOp) →
          l.filter (fun it => decide (it.2.1 = tagDagOp)) = [] := fun h =>
        List.filter_eq_nil_iff.mpr fun it hit => by simp [h it hit]
      unfold whirVerRowBusItems; dsimp only
      suffices hM : ∀ md : WhirVerRowMode, whirVerRowModeOf (W g) = md →
          glNetFlowInt
            ((match md with
              | .sG => gCallBusItems (xHiOfBool (bitsOfNat (m - 2) g.val)) (W g) (traceShiftIn W g)
              | .sBInit => b2InitBusItems (xHiOfBool (bitsOfNat (m - 2) g.val)) (W g)
              | .sBFin => b2FinBusItems (xHiOfBool (bitsOfNat (m - 2) g.val)) (W g) (traceShiftIn W g)
              | .sE => ext5DagBusItems (W g)
              | .sLut => whirVerTableBusItems g.val (xHiOfBool (bitsOfNat (m - 2) g.val)) phaseTable (W g)
              | .sFsmMathA => fsmMathABusItems (W g)
              | .sFsmMerkle => fsmMerkleBusItems (W g)
              | .sFsmMathB => fsmMathBBusItems (W g)
              | .sFsmCh => fsmChBusItems (W g)
              | .sDagAuth => sDagAuthBusItems (W g)
              | .sMem => sMemBusItems (W g)
              | .sM0 => msgScheduleBusItems ⟨0, by decide⟩ (W g)
              | .sM1 => msgScheduleBusItems ⟨1, by decide⟩ (W g)
              | .sM2 => msgScheduleBusItems ⟨2, by decide⟩ (W g)
              | .sM3 => msgScheduleBusItems ⟨3, by decide⟩ (W g)
              | .dMerkle => whirVerDMerkleBusItems (W g)
              | .dPack => dPackBusItems (W g)
              | .dChain => dChainBusItems (W g)
              | .dPub => dPubBusItems (W g)).filter fun it => decide (it.2.1 = tagDagOp)) tagDagOp tup =
          (((List.finRange 3).filter fun k => decide (bankActive g k ∧ bankOpTuple g k = tup)).length : ℤ) -
          (if whirVerRowModeOf (W g) = .sDagAuth ∧ W g 0 9 = 0 ∧
              [W g 1 0 + Goldilocks.ofNat 256 * W g 1 1, W g 1 2 + Goldilocks.ofNat 256 * W g 1 3,
               W g 1 4 + Goldilocks.ofNat 256 * W g 1 5, W g 1 6 + Goldilocks.ofNat 256 * W g 1 7] = tup then 1 else 0) -
          (if whirVerRowModeOf (W g) = .sDagAuth ∧ W g 0 9 = 0 ∧
              [W g 1 8 + Goldilocks.ofNat 256 * W g 1 9, W g 1 10 + Goldilocks.ofNat 256 * W g 1 11,
               W g 1 12 + Goldilocks.ofNat 256 * W g 1 13, W g 1 14 + Goldilocks.ofNat 256 * W g 1 15] = tup then 1 else 0) by
        exact hM (whirVerRowModeOf (W g)) rfl
      intro md hmd
      cases md
      · rw [hfilt_other (fun it hi => glBusInTags_ne (gCallBusItems_inTags _ _ _) (by decide) hi)]; simp [bankActive, hmd, glNetFlowInt]
      · rw [hfilt_other (fun it hi => glBusInTags_ne (b2InitBusItems_inTags _ _) (by decide) hi)]; simp [bankActive, hmd, glNetFlowInt]
      · rw [hfilt_other (fun it hi => glBusInTags_ne (b2FinBusItems_inTags _ _ _) (by decide) hi)]; simp [bankActive, hmd, glNetFlowInt]
      · -- `sE`
        have hF : (ext5DagBusItems (W g)).filter (fun it => decide (it.2.1 = tagDagOp)) =
            [(1, tagDagOp, bankOpTuple g ⟨0, by decide⟩),
             ((1 : Goldilocks) - ext5InvMode (W g), tagDagOp, bankOpTuple g ⟨1, by decide⟩),
             ((1 : Goldilocks) - ext5InvMode (W g), tagDagOp, bankOpTuple g ⟨2, by decide⟩)] := by
          unfold ext5DagBusItems
          simp only [List.filter_append, List.filter_cons, List.filter_nil,
            tagExt5Bus, tagDagOp, decide_true, ↓reduceIte]
          rfl
        rw [hF]
        simp only [hmd, reduceCtorEq, false_and, ↓reduceIte, sub_zero]
        unfold glNetFlowInt
        rcases hInvMBool g hmd with h0 | h1
        · have hnorm : (1 : Goldilocks) - ext5InvMode (W g) = 1 := by rw [h0]; decide
          rw [hnorm]
          simp only [List.finRange_succ, List.finRange_zero, List.filter_cons, List.filter_nil,
            bankActive, hmd, h0, true_and, or_true, List.map_cons, List.map_nil]
          by_cases c0 : bankOpTuple g 0 = tup <;> by_cases c1 : bankOpTuple g 1 = tup <;>
            by_cases c2 : bankOpTuple g 2 = tup <;> simp [c0, c1, c2, glSignInt_one]
        · have hnorm : (1 : Goldilocks) - ext5InvMode (W g) = 0 := by rw [h1]; decide
          have hne0 : ext5InvMode (W g) ≠ 0 := by rw [h1]; decide
          rw [hnorm]
          simp only [List.finRange_succ, List.finRange_zero, List.filter_cons, List.filter_nil,
            bankActive, hmd, hne0, true_and, or_false, List.map_cons, List.map_nil]
          by_cases c0 : bankOpTuple g 0 = tup <;> by_cases c1 : bankOpTuple g 1 = tup <;>
            by_cases c2 : bankOpTuple g 2 = tup <;> simp [c0, c1, c2, glSignInt_one, glSignInt_zero]
      · rw [hfilt_other (fun it hi => glBusInTags_ne (whirVerTableBusItems_inTags _ _ _ _) (by decide) hi)]; simp [bankActive, hmd, glNetFlowInt]
      · rw [hfilt_other (fun it hi => glBusInTags_ne (fsmMathABusItems_inTags _) (by decide) hi)]; simp [bankActive, hmd, glNetFlowInt]
      · rw [hfilt_other (fun it hi => glBusInTags_ne (fsmMerkleBusItems_inTags _) (by decide) hi)]; simp [bankActive, hmd, glNetFlowInt]
      · rw [hfilt_other (fun it hi => glBusInTags_ne (fsmMathBBusItems_inTags _) (by decide) hi)]; simp [bankActive, hmd, glNetFlowInt]
      · rw [hfilt_other (fun it hi => glBusInTags_ne (fsmChBusItems_inTags _) (by decide) hi)]; simp [bankActive, hmd, glNetFlowInt]
      · -- `sDagAuth`
        have hF : (sDagAuthBusItems (W g)).filter (fun it => decide (it.2.1 = tagDagOp)) =
            [(-((1 : Goldilocks) - W g 0 9), tagDagOp,
               [W g 1 0 + Goldilocks.ofNat 256 * W g 1 1, W g 1 2 + Goldilocks.ofNat 256 * W g 1 3,
                W g 1 4 + Goldilocks.ofNat 256 * W g 1 5, W g 1 6 + Goldilocks.ofNat 256 * W g 1 7]),
             (-((1 : Goldilocks) - W g 0 9), tagDagOp,
               [W g 1 8 + Goldilocks.ofNat 256 * W g 1 9, W g 1 10 + Goldilocks.ofNat 256 * W g 1 11,
                W g 1 12 + Goldilocks.ofNat 256 * W g 1 13, W g 1 14 + Goldilocks.ofNat 256 * W g 1 15])] := by
          unfold sDagAuthBusItems
          rw [List.filter_append, List.filter_eq_nil_iff.mpr (fun it hit => by
            rcases List.mem_flatMap.mp hit with ⟨_, _, hm⟩
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
            rcases hm with rfl | rfl <;> simp [tagXor, tagDagOp]), List.nil_append]
          simp [tagXor, tagRomChain, tagRomBlkAuth, tagU64Pack, tagDagOp, tagExt5Bus]
        rw [hF]
        simp only [bankActive, hmd, reduceCtorEq, false_and, decide_false,
          List.finRange_succ, List.finRange_zero, List.filter_cons,
          Bool.false_eq_true, ↓reduceIte, true_and]
        unfold glNetFlowInt
        rcases (sDagAuth_row_fields C hmd).2.2.2.1 with h0 | h1
        · have hm1 : -((1 : Goldilocks) - W g 0 9) = -1 := by rw [h0]; decide
          rw [hm1]
          by_cases c0 : [W g 1 0 + Goldilocks.ofNat 256 * W g 1 1, W g 1 2 + Goldilocks.ofNat 256 * W g 1 3,
              W g 1 4 + Goldilocks.ofNat 256 * W g 1 5, W g 1 6 + Goldilocks.ofNat 256 * W g 1 7] = tup <;>
            by_cases c1 : [W g 1 8 + Goldilocks.ofNat 256 * W g 1 9, W g 1 10 + Goldilocks.ofNat 256 * W g 1 11,
              W g 1 12 + Goldilocks.ofNat 256 * W g 1 13, W g 1 14 + Goldilocks.ofNat 256 * W g 1 15] = tup <;>
            simp [h0, c0, c1, glSignInt_neg_one]
        · have h0' : -((1 : Goldilocks) - W g 0 9) = 0 := by rw [h1]; decide
          have hne0 : W g 0 9 ≠ 0 := by rw [h1]; decide
          rw [h0']
          by_cases c0 : [W g 1 0 + Goldilocks.ofNat 256 * W g 1 1, W g 1 2 + Goldilocks.ofNat 256 * W g 1 3,
              W g 1 4 + Goldilocks.ofNat 256 * W g 1 5, W g 1 6 + Goldilocks.ofNat 256 * W g 1 7] = tup <;>
            by_cases c1 : [W g 1 8 + Goldilocks.ofNat 256 * W g 1 9, W g 1 10 + Goldilocks.ofNat 256 * W g 1 11,
              W g 1 12 + Goldilocks.ofNat 256 * W g 1 13, W g 1 14 + Goldilocks.ofNat 256 * W g 1 15] = tup <;>
            simp [hne0, c0, c1, glSignInt_zero]
      · rw [hfilt_other (fun it hi => glBusInTags_ne (sMemBusItems_inTags _) (by decide) hi)]; simp [bankActive, hmd, glNetFlowInt]
      · rw [hfilt_other (fun it hi => glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hi)]; simp [bankActive, hmd, glNetFlowInt]
      · rw [hfilt_other (fun it hi => glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hi)]; simp [bankActive, hmd, glNetFlowInt]
      · rw [hfilt_other (fun it hi => glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hi)]; simp [bankActive, hmd, glNetFlowInt]
      · rw [hfilt_other (fun it hi => glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hi)]; simp [bankActive, hmd, glNetFlowInt]
      · rw [hfilt_other (fun it hi => glBusInTags_ne (whirVerDMerkleBusItems_inTags _) (by decide) hi)]; simp [bankActive, hmd, glNetFlowInt]
      · rw [hfilt_other (fun it hi => glBusInTags_ne (dPackBusItems_inTags _) (by decide) hi)]; simp [bankActive, hmd, glNetFlowInt]
      · rw [hfilt_other (fun it hi => glBusInTags_ne (dChainBusItems_inTags _) (by decide) hi)]; simp [bankActive, hmd, glNetFlowInt]
      · rw [hfilt_other (fun it hi => glBusInTags_ne (dPubBusItems_inTags _) (by decide) hi)]; simp [bankActive, hmd, glNetFlowInt]
    have hsum : ∀ l : List (Fin (2 ^ (m - 2))),
        (l.map fun g => glNetFlowInt (whirVerRowBusItems phaseTable W g) tagDagOp tup).sum =
        ((l.flatMap fun g => (List.finRange 3).filter fun k => decide (bankActive g k ∧ bankOpTuple g k = tup)).length : ℤ) -
        ((l.filter fun g => decide (whirVerRowModeOf (W g) = .sDagAuth ∧ W g 0 9 = 0 ∧
            [W g 1 0 + Goldilocks.ofNat 256 * W g 1 1, W g 1 2 + Goldilocks.ofNat 256 * W g 1 3,
             W g 1 4 + Goldilocks.ofNat 256 * W g 1 5, W g 1 6 + Goldilocks.ofNat 256 * W g 1 7] = tup)).length : ℤ) -
        ((l.filter fun g => decide (whirVerRowModeOf (W g) = .sDagAuth ∧ W g 0 9 = 0 ∧
            [W g 1 8 + Goldilocks.ofNat 256 * W g 1 9, W g 1 10 + Goldilocks.ofNat 256 * W g 1 11,
             W g 1 12 + Goldilocks.ofNat 256 * W g 1 13, W g 1 14 + Goldilocks.ofNat 256 * W g 1 15] = tup)).length : ℤ) := by
      intro l; induction l with
      | nil => simp
      | cons g tl ih =>
        simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.length_append,
          List.filter_cons, hrow g, ih]
        by_cases c1 : whirVerRowModeOf (W g) = .sDagAuth ∧ W g 0 9 = 0 ∧
            [W g 1 0 + Goldilocks.ofNat 256 * W g 1 1, W g 1 2 + Goldilocks.ofNat 256 * W g 1 3,
             W g 1 4 + Goldilocks.ofNat 256 * W g 1 5, W g 1 6 + Goldilocks.ofNat 256 * W g 1 7] = tup <;>
          by_cases c2 : whirVerRowModeOf (W g) = .sDagAuth ∧ W g 0 9 = 0 ∧
            [W g 1 8 + Goldilocks.ofNat 256 * W g 1 9, W g 1 10 + Goldilocks.ofNat 256 * W g 1 11,
             W g 1 12 + Goldilocks.ofNat 256 * W g 1 13, W g 1 14 + Goldilocks.ofNat 256 * W g 1 15] = tup
        · rw [ite_eq_left_of_eq_true _ _ (eq_true c1), ite_eq_left_of_eq_true _ _ (eq_true c2),
              decide_eq_true c1, decide_eq_true c2]
          simp only [↓reduceIte, List.length_cons, Nat.cast_add, Nat.cast_one]; omega
        · rw [ite_eq_left_of_eq_true _ _ (eq_true c1), ite_eq_right_of_eq_false _ _ (eq_false c2),
              decide_eq_true c1, decide_eq_false c2]
          simp only [↓reduceIte, Bool.false_eq_true, List.length_cons, Nat.cast_add, Nat.cast_one]; omega
        · rw [ite_eq_right_of_eq_false _ _ (eq_false c1), ite_eq_left_of_eq_true _ _ (eq_true c2),
              decide_eq_false c1, decide_eq_true c2]
          simp only [↓reduceIte, Bool.false_eq_true, List.length_cons, Nat.cast_add, Nat.cast_one]; omega
        · rw [ite_eq_right_of_eq_false _ _ (eq_false c1), ite_eq_right_of_eq_false _ _ (eq_false c2),
              decide_eq_false c1, decide_eq_false c2]
          simp only [↓reduceIte, Bool.false_eq_true]; omega
    rw [hsum (List.finRange (2 ^ (m - 2)))] at h0
    omega
  -- Helper: from `hDagOpCount`, every active `s_E` bank `(g, k)` corresponds to a `.ops` gate in `dag`,
  -- and any two active `s_E` banks writing to the same register `to_` MUST be equal (`g = g' ∧ k = k'`)!
  have hBankMatchesDag : ∀ (g : Fin (2 ^ (m - 2))) (k : Fin 3), bankActive g k →
      ∃ (i : ℕ) (hi : i < dag.size) (g0 g1 : DagGate), dag[i]'hi = .ops g0 g1 ∧
        (bankOpTuple g k = gateTuple g0 ∨ bankOpTuple g k = gateTuple g1) := by
    intro g k hact
    have hlen4 : (bankOpTuple g k).length = 4 := by
      unfold bankOpTuple; fin_cases k <;> rfl
    have hcnt := hDagOpCount (bankOpTuple g k) hlen4
    have hposL : 0 < ((List.finRange (2 ^ (m - 2))).flatMap fun g' =>
        (List.finRange 3).filter fun k' => decide (bankActive g' k' ∧ bankOpTuple g' k' = bankOpTuple g k)).length :=
      List.length_pos_of_mem (List.mem_flatMap.mpr ⟨g, List.mem_finRange g,
        List.mem_filter.mpr ⟨List.mem_finRange k, decide_eq_true ⟨hact, rfl⟩⟩⟩)
    have hposR : 0 < ((List.finRange (2 ^ (m - 2))).filter fun g' =>
        decide (whirVerRowModeOf (W g') = .sDagAuth ∧ W g' 0 9 = 0 ∧
          [W g' 1 0 + Goldilocks.ofNat 256 * W g' 1 1, W g' 1 2 + Goldilocks.ofNat 256 * W g' 1 3,
           W g' 1 4 + Goldilocks.ofNat 256 * W g' 1 5, W g' 1 6 + Goldilocks.ofNat 256 * W g' 1 7] = bankOpTuple g k)).length ∨
      0 < ((List.finRange (2 ^ (m - 2))).filter fun g' =>
        decide (whirVerRowModeOf (W g') = .sDagAuth ∧ W g' 0 9 = 0 ∧
          [W g' 1 8 + Goldilocks.ofNat 256 * W g' 1 9, W g' 1 10 + Goldilocks.ofNat 256 * W g' 1 11,
           W g' 1 12 + Goldilocks.ofNat 256 * W g' 1 13, W g' 1 14 + Goldilocks.ofNat 256 * W g' 1 15] = bankOpTuple g k)).length := by
      omega
    rcases hposR with hL | hR
    · obtain ⟨gR, hgR⟩ := List.length_pos_iff_exists_mem.mp hL
      obtain ⟨hmdR, h90, htup⟩ := of_decide_eq_true (List.mem_filter.mp hgR).2
      obtain ⟨hi, hDec⟩ := hDagRowDecoded gR hmdR
      cases hEnt : dag[(W gR 0 0).toNat]'hi with
      | const reg val => rw [hEnt] at hDec; rw [hDec.1] at h90; exact absurd h90 (by decide)
      | ops g0 g1 =>
        rw [hEnt] at hDec
        refine ⟨(W gR 0 0).toNat, hi, g0, g1, hEnt, Or.inl ?_⟩
        rw [← htup, hDec.2.2.1, hDec.2.2.2.1, hDec.2.2.2.2.1, hDec.2.2.2.2.2.1]
    · obtain ⟨gR, hgR⟩ := List.length_pos_iff_exists_mem.mp hR
      obtain ⟨hmdR, h90, htup⟩ := of_decide_eq_true (List.mem_filter.mp hgR).2
      obtain ⟨hi, hDec⟩ := hDagRowDecoded gR hmdR
      cases hEnt : dag[(W gR 0 0).toNat]'hi with
      | const reg val => rw [hEnt] at hDec; rw [hDec.1] at h90; exact absurd h90 (by decide)
      | ops g0 g1 =>
        rw [hEnt] at hDec
        refine ⟨(W gR 0 0).toNat, hi, g0, g1, hEnt, Or.inr ?_⟩
        rw [← htup, hDec.2.2.2.2.2.2.1, hDec.2.2.2.2.2.2.2.1, hDec.2.2.2.2.2.2.2.2.1, hDec.2.2.2.2.2.2.2.2.2]
  have hBankOutEq : ∀ (g : Fin (2 ^ (m - 2))) (k : Fin 3),
      (bankOpTuple g k)[3]? = some (W g 3 ⟨12 + k.val, by omega⟩) := fun g k => by
    unfold bankOpTuple; fin_cases k <;> rfl
  -- For EVERY `.ops` gate `gate` at entry `i`, there is a UNIQUE active `s_E` bank `(g, k)` with `bankOpTuple g k = gateTuple gate`!
  have hDagGateUniqueBank : ∀ (i : ℕ) (hi : i < dag.size) (g0 g1 : DagGate), dag[i]'hi = .ops g0 g1 →
      ∀ (gate : DagGate), (gate = g0 ∨ gate = g1) →
        ∃ (g : Fin (2 ^ (m - 2))) (k : Fin 3), bankActive g k ∧ bankOpTuple g k = gateTuple gate ∧
          ∀ g' k', bankActive g' k' → bankOpTuple g' k' = gateTuple gate → g' = g ∧ k' = k := by
    intro i hi g0 g1 hEnt gate hgate
    -- Count of matching `s_DagAuth` slots at `gateTuple gate` is EXACTLY `1`!
    have hAuthI := A.authRow_unique_per_idx i
    have hiLt : i < 8 * (dag.size / 8) := by omega
    simp only [hiLt, ↓reduceIte] at hAuthI
    obtain ⟨gR0, hgR0⟩ := List.length_pos_iff_exists_mem.mp (by omega : 0 < ((List.finRange (2 ^ (m - 2))).filter fun g =>
        decide (A.isAuthRow g ∧ (W g 0 0).toNat = i)).length)
    obtain ⟨hmdR0, hidxR0⟩ := of_decide_eq_true (List.mem_filter.mp hgR0).2
    -- Any `s_DagAuth` row `gR` emitting `gateTuple gate` in slot 0 or 1 MUST have `gR = gR0` AND exact slot!
    have hGateToLt : gate.to_ < Goldilocks.order := by
      have hS := hSsa.2.2.2.1 i hi; rw [hEnt] at hS
      unfold dagInvSentinel Goldilocks.order at *; rcases hgate with rfl | rfl <;> omega
    have hOnlyR0 : ∀ gR : Fin (2 ^ (m - 2)), whirVerRowModeOf (W gR) = .sDagAuth → W gR 0 9 = 0 →
        (([W gR 1 0 + Goldilocks.ofNat 256 * W gR 1 1, W gR 1 2 + Goldilocks.ofNat 256 * W gR 1 3,
           W gR 1 4 + Goldilocks.ofNat 256 * W gR 1 5, W gR 1 6 + Goldilocks.ofNat 256 * W gR 1 7] = gateTuple gate →
            gR = gR0 ∧ gate = g0) ∧
         ([W gR 1 8 + Goldilocks.ofNat 256 * W gR 1 9, W gR 1 10 + Goldilocks.ofNat 256 * W gR 1 11,
           W gR 1 12 + Goldilocks.ofNat 256 * W gR 1 13, W gR 1 14 + Goldilocks.ofNat 256 * W gR 1 15] = gateTuple gate →
            gR = gR0 ∧ gate = g1)) := by
      intro gR hmdR h90
      obtain ⟨hj, hDec⟩ := hDagRowDecoded gR hmdR
      cases hEntJ : dag[(W gR 0 0).toNat]'hj with
      | const reg val => rw [hEntJ] at hDec; rw [hDec.1] at h90; exact absurd h90 (by decide)
      | ops a0 a1 =>
        rw [hEntJ] at hDec
        have hSsaJ := hSsa.2.2.2.1 (W gR 0 0).toNat hj; rw [hEntJ] at hSsaJ
        have hSsaIJ := hSsa.2.2.2.2 i hi (W gR 0 0).toNat hj; rw [hEnt, hEntJ] at hSsaIJ
        have hSsaI := hSsa.2.2.2.1 i hi; rw [hEnt] at hSsaI
        have hUniqGR : (W gR 0 0).toNat = i → gR = gR0 := fun heq => by
          rcases List.length_eq_one_iff.mp hAuthI with ⟨x, hx⟩
          have hm1 : gR ∈ (List.finRange (2 ^ (m - 2))).filter fun g => decide (A.isAuthRow g ∧ (W g 0 0).toNat = i) :=
            List.mem_filter.mpr ⟨List.mem_finRange gR, decide_eq_true ⟨hmdR, heq⟩⟩
          have hm2 : gR0 ∈ (List.finRange (2 ^ (m - 2))).filter fun g => decide (A.isAuthRow g ∧ (W g 0 0).toNat = i) :=
            List.mem_filter.mpr ⟨List.mem_finRange gR0, decide_eq_true ⟨hmdR0, hidxR0⟩⟩
          rw [hx, List.mem_singleton] at hm1 hm2; exact hm1.trans hm2.symm
        constructor
        · intro heq
          have hto := congrArg (fun l => l[3]?) heq
          simp only [gateTuple, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hto
          rw [hDec.2.2.2.2.2.1] at hto
          have htoNat := gl_ofNat_inj_of_lt (by unfold dagInvSentinel Goldilocks.order at *; omega) hGateToLt hto
          have hij : (W gR 0 0).toNat = i := by
            by_contra hne; have hd := hSsaIJ (Ne.symm hne)
            rcases hgate with rfl | rfl <;> omega
          have hgrEq := hUniqGR hij
          have ha0Eq : a0 = g0 := by
            have h1 : dag[(W gR 0 0).toNat]'hj = dag[i]'hi := by congr 1
            rw [hEntJ, hEnt] at h1; exact (DagEntry.ops.inj h1).1
          have hgEq : gate = g0 := by
            rcases hgate with rfl | rfl; rfl; exfalso; rw [ha0Eq] at htoNat; exact hSsaI.2.2.2.2.2.2.2.2 htoNat
          exact ⟨hgrEq, hgEq⟩
        · intro heq
          have hto := congrArg (fun l => l[3]?) heq
          simp only [gateTuple, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hto
          rw [hDec.2.2.2.2.2.2.2.2.2] at hto
          have htoNat := gl_ofNat_inj_of_lt (by unfold Goldilocks.order; omega) hGateToLt hto
          have hij : (W gR 0 0).toNat = i := by
            by_contra hne; have hd := hSsaIJ (Ne.symm hne)
            rcases hgate with rfl | rfl <;> omega
          have hgrEq := hUniqGR hij
          have ha1Eq : a1 = g1 := by
            have h1 : dag[(W gR 0 0).toNat]'hj = dag[i]'hi := by congr 1
            rw [hEntJ, hEnt] at h1; exact (DagEntry.ops.inj h1).2
          have hgEq : gate = g1 := by
            rcases hgate with rfl | rfl; exfalso; rw [ha1Eq] at htoNat; exact hSsaI.2.2.2.2.2.2.2.2 htoNat.symm; rfl
          exact ⟨hgrEq, hgEq⟩
    have hcnt := hDagOpCount (gateTuple gate) rfl
    have hDec0 := hDagRowDecoded gR0 hmdR0
    obtain ⟨hi0, hD0⟩ := hDec0
    have hEnt0 : dag[(W gR0 0 0).toNat]'hi0 = .ops g0 g1 := by
      have : dag[(W gR0 0 0).toNat]'hi0 = dag[i]'hi := by congr 1
      exact this.trans hEnt
    rw [hEnt0] at hD0
    have hSsaI := hSsa.2.2.2.1 i hi; rw [hEnt] at hSsaI
    have hne01 : g0 ≠ g1 := fun h => hSsaI.2.2.2.2.2.2.2.2 (congrArg DagGate.to_ h)
    have hRhs1 : (((List.finRange (2 ^ (m - 2))).filter fun g =>
          decide (whirVerRowModeOf (W g) = .sDagAuth ∧ W g 0 9 = 0 ∧
            [W g 1 0 + Goldilocks.ofNat 256 * W g 1 1, W g 1 2 + Goldilocks.ofNat 256 * W g 1 3,
             W g 1 4 + Goldilocks.ofNat 256 * W g 1 5, W g 1 6 + Goldilocks.ofNat 256 * W g 1 7] = gateTuple gate)).length : ℤ) +
        (((List.finRange (2 ^ (m - 2))).filter fun g =>
          decide (whirVerRowModeOf (W g) = .sDagAuth ∧ W g 0 9 = 0 ∧
            [W g 1 8 + Goldilocks.ofNat 256 * W g 1 9, W g 1 10 + Goldilocks.ofNat 256 * W g 1 11,
             W g 1 12 + Goldilocks.ofNat 256 * W g 1 13, W g 1 14 + Goldilocks.ofNat 256 * W g 1 15] = gateTuple gate)).length : ℤ) = 1 := by
      have hsub1 : ∀ (P : Fin (2 ^ (m - 2)) → Prop) [DecidablePred P],
          (∀ g, P g → g = gR0) → P gR0 →
          ((List.finRange (2 ^ (m - 2))).filter fun g => decide (P g)).length = 1 := by
        intro P _ huniq hP0
        have heq : (List.finRange (2 ^ (m - 2))).filter (fun g => decide (P g)) = [gR0] := by
          have hnd : ((List.finRange (2 ^ (m - 2))).filter fun g => decide (P g)).Nodup :=
            (List.nodup_finRange _).filter _
          have hmem : gR0 ∈ (List.finRange (2 ^ (m - 2))).filter fun g => decide (P g) :=
            List.mem_filter.mpr ⟨List.mem_finRange gR0, decide_eq_true hP0⟩
          have hall : ∀ x ∈ (List.finRange (2 ^ (m - 2))).filter fun g => decide (P g), x = gR0 :=
            fun x hx => huniq x (of_decide_eq_true (List.mem_filter.mp hx).2)
          cases hL : (List.finRange (2 ^ (m - 2))).filter (fun g => decide (P g)) with
          | nil => rw [hL] at hmem; cases hmem
          | cons a tl =>
            rw [hL] at hnd hall
            have ha := hall a List.mem_cons_self; subst ha
            cases tl with
            | nil => rfl
            | cons b tl' =>
              have hb := hall b (List.mem_cons_of_mem _ List.mem_cons_self); subst hb
              exact absurd List.mem_cons_self (List.nodup_cons.mp hnd).1
        rw [heq]; rfl
      have hsub0 : ∀ (P : Fin (2 ^ (m - 2)) → Prop) [DecidablePred P], (∀ g, ¬ P g) →
          ((List.finRange (2 ^ (m - 2))).filter fun g => decide (P g)).length = 0 := by
        intro P _ hno
        rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro g _; simp [hno g]
      rcases hgate with hge | hge
      · rw [hge] at hOnlyR0 ⊢
        have h1 : ((List.finRange (2 ^ (m - 2))).filter fun g =>
            decide (whirVerRowModeOf (W g) = .sDagAuth ∧ W g 0 9 = 0 ∧
              [W g 1 0 + Goldilocks.ofNat 256 * W g 1 1, W g 1 2 + Goldilocks.ofNat 256 * W g 1 3,
               W g 1 4 + Goldilocks.ofNat 256 * W g 1 5, W g 1 6 + Goldilocks.ofNat 256 * W g 1 7] = gateTuple g0)).length = 1 :=
          hsub1 _ (fun g h => ((hOnlyR0 g h.1 h.2.1).1 h.2.2).1)
            ⟨hmdR0, hD0.1, by simp only [gateTuple, hD0.2.2.1, hD0.2.2.2.1, hD0.2.2.2.2.1, hD0.2.2.2.2.2.1]⟩
        have h0 : ((List.finRange (2 ^ (m - 2))).filter fun g =>
            decide (whirVerRowModeOf (W g) = .sDagAuth ∧ W g 0 9 = 0 ∧
              [W g 1 8 + Goldilocks.ofNat 256 * W g 1 9, W g 1 10 + Goldilocks.ofNat 256 * W g 1 11,
               W g 1 12 + Goldilocks.ofNat 256 * W g 1 13, W g 1 14 + Goldilocks.ofNat 256 * W g 1 15] = gateTuple g0)).length = 0 :=
          hsub0 _ (fun g h => hne01 ((hOnlyR0 g h.1 h.2.1).2 h.2.2).2)
        rw [h1, h0]; rfl
      · rw [hge] at hOnlyR0 ⊢
        have h0 : ((List.finRange (2 ^ (m - 2))).filter fun g =>
            decide (whirVerRowModeOf (W g) = .sDagAuth ∧ W g 0 9 = 0 ∧
              [W g 1 0 + Goldilocks.ofNat 256 * W g 1 1, W g 1 2 + Goldilocks.ofNat 256 * W g 1 3,
               W g 1 4 + Goldilocks.ofNat 256 * W g 1 5, W g 1 6 + Goldilocks.ofNat 256 * W g 1 7] = gateTuple g1)).length = 0 :=
          hsub0 _ (fun g h => hne01 ((hOnlyR0 g h.1 h.2.1).1 h.2.2).2.symm)
        have h1 : ((List.finRange (2 ^ (m - 2))).filter fun g =>
            decide (whirVerRowModeOf (W g) = .sDagAuth ∧ W g 0 9 = 0 ∧
              [W g 1 8 + Goldilocks.ofNat 256 * W g 1 9, W g 1 10 + Goldilocks.ofNat 256 * W g 1 11,
               W g 1 12 + Goldilocks.ofNat 256 * W g 1 13, W g 1 14 + Goldilocks.ofNat 256 * W g 1 15] = gateTuple g1)).length = 1 :=
          hsub1 _ (fun g h => ((hOnlyR0 g h.1 h.2.1).2 h.2.2).1)
            ⟨hmdR0, hD0.1, by simp only [gateTuple, hD0.2.2.2.2.2.2.1, hD0.2.2.2.2.2.2.2.1,
              hD0.2.2.2.2.2.2.2.2.1, hD0.2.2.2.2.2.2.2.2.2]⟩
        rw [h0, h1]; rfl
    have hL1 : ((List.finRange (2 ^ (m - 2))).flatMap fun g =>
        (List.finRange 3).filter fun k => decide (bankActive g k ∧ bankOpTuple g k = gateTuple gate)).length = 1 := by
      omega
    -- Extract the UNIQUE `(g, k)` from the length-1 flatMap!
    have hFlatPairs : (((List.finRange (2 ^ (m - 2))).flatMap fun g =>
          (List.finRange 3).map fun k => (g, k)).filter fun p =>
          decide (bankActive p.1 p.2 ∧ bankOpTuple p.1 p.2 = gateTuple gate)).length = 1 := by
      rw [filter_flatMap_eq]
      have hlenEq : ∀ l : List (Fin (2 ^ (m - 2))),
          (l.flatMap fun g => ((List.finRange 3).map fun k => (g, k)).filter fun p =>
            decide (bankActive p.1 p.2 ∧ bankOpTuple p.1 p.2 = gateTuple gate)).length =
          (l.flatMap fun g => (List.finRange 3).filter fun k =>
            decide (bankActive g k ∧ bankOpTuple g k = gateTuple gate)).length := by
        intro l; induction l with
        | nil => rfl
        | cons a tl ih =>
          simp only [List.flatMap_cons, List.length_append, ih]
          congr 1
          rw [List.filter_map, List.length_map]; rfl
      rw [hlenEq]; exact hL1
    rcases List.length_eq_one_iff.mp hFlatPairs with ⟨⟨g, k⟩, hEqL⟩
    have hmemGK : (g, k) ∈ ((List.finRange (2 ^ (m - 2))).flatMap fun g' =>
        (List.finRange 3).map fun k' => (g', k')).filter fun p =>
        decide (bankActive p.1 p.2 ∧ bankOpTuple p.1 p.2 = gateTuple gate) := by
      rw [hEqL]; exact List.mem_singleton_self _
    obtain ⟨hact, htup⟩ := of_decide_eq_true (List.mem_filter.mp hmemGK).2
    refine ⟨g, k, hact, htup, fun g' k' hact' htup' => ?_⟩
    have hmem' : (g', k') ∈ ((List.finRange (2 ^ (m - 2))).flatMap fun g'' =>
        (List.finRange 3).map fun k'' => (g'', k'')).filter fun p =>
        decide (bankActive p.1 p.2 ∧ bankOpTuple p.1 p.2 = gateTuple gate) :=
      List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨g', List.mem_finRange g',
        List.mem_map.mpr ⟨k', List.mem_finRange k', rfl⟩⟩, decide_eq_true ⟨hact', htup'⟩⟩
    rw [hEqL, List.mem_singleton] at hmem'
    exact Prod.mk.inj hmem'
  -- Step C: Show `dagRegs` agrees with EVERY writer (`OP_CH_DAG_PUSH`, `s_DagAuth(.const)`, and active `s_E` bank)!
  have hPushReg : ∀ g : Fin (2 ^ (m - 2)), whirVerRowModeOf (W g) = .sFsmCh →
      fsmChOh (W g) ⟨11, by decide⟩ = 1 →
      dagRegs (W g 1 18 + W g 1 4).toNat = ⟨W g 2 0, W g 2 1, W g 2 2, W g 2 3, W g 2 4⟩ := by
    intro g hmd h11
    dsimp only [dagRegs, dagRegsOfTrace]
    have hex : ∃ g' : Fin (2 ^ (m - 2)), whirVerRowModeOf (W g') = .sFsmCh ∧
        fsmChOh (W g') ⟨11, by decide⟩ = 1 ∧ (W g' 1 18 + W g' 1 4).toNat = (W g 1 18 + W g 1 4).toNat :=
      ⟨g, hmd, h11, rfl⟩
    simp only [hex, ↓reduceDIte]
    have hcs := Classical.choose_spec hex
    exact hPushOk.2 _ g hcs.1 hcs.2.1 hmd h11 (by
      rw [← gl_toNat_ofNat_self (W _ 1 18 + W _ 1 4), hcs.2.2, gl_toNat_ofNat_self])
  have hConstReg : ∀ (i : ℕ) (hi : i < dag.size) (reg : ℕ) (val : Goldilocks),
      dag[i]'hi = .const reg val → dagRegs reg = GoldilocksExt5.embed val := by
    intro i hi reg val hEnt
    dsimp only [dagRegs, dagRegsOfTrace]
    have hNoPush : ¬ ∃ g : Fin (2 ^ (m - 2)), whirVerRowModeOf (W g) = .sFsmCh ∧
        fsmChOh (W g) ⟨11, by decide⟩ = 1 ∧ (W g 1 18 + W g 1 4).toNat = reg := by
      rintro ⟨g, hmd, h11, hr⟩
      have hdisj := (hPushOk.1 g hmd h11).2 i hi
      rw [hEnt] at hdisj; exact hdisj hr
    have hex : ∃ (i' : ℕ) (hi' : i' < dag.size) (v : Goldilocks), dag[i']'hi' = .const reg v :=
      ⟨i, hi, val, hEnt⟩
    simp only [hNoPush, hex, ↓reduceDIte]
    have hcs := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hex))
    have hSsaEq := hSsa.2.2.2.2 _ (Classical.choose_spec hex).1 i hi
    rw [hcs, hEnt] at hSsaEq
    rw [hSsaEq rfl]
  let bankOutVal (g : Fin (2 ^ (m - 2))) (k : Fin 3) : GoldilocksExt5 :=
    let invM := ext5InvMode (W g)
    let norm := (1 : Goldilocks) - invM
    if k.val = 0 then
      ⟨norm * W g 0 15 + invM * W g 0 5, norm * W g 0 16 + invM * W g 0 6,
       norm * W g 0 17 + invM * W g 0 7, norm * W g 0 18 + invM * W g 0 8,
       norm * W g 0 19 + invM * W g 0 9⟩
    else
      let bk : Fin 4 := ⟨k.val, by omega⟩
      ⟨W g bk 15, W g bk 16, W g bk 17, W g bk 18, W g bk 19⟩
  have hOpReg : ∀ (g : Fin (2 ^ (m - 2))) (k : Fin 3), bankActive g k →
      (W g 3 ⟨12 + k.val, by omega⟩).toNat ≠ dagInvSentinel ∧
      dagRegs (W g 3 ⟨12 + k.val, by omega⟩).toNat = bankOutVal g k := by
    intro g k hact
    obtain ⟨i, hi, g0, g1, hEnt, hMatch⟩ := hBankMatchesDag g k hact
    let gate := if bankOpTuple g k = gateTuple g0 then g0 else g1
    have hgateOr : gate = g0 ∨ gate = g1 := by
      dsimp only [gate]; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
    have hTupEq : bankOpTuple g k = gateTuple gate := by
      dsimp only [gate]; split_ifs with h0; exact h0; exact hMatch.resolve_left h0
    have hSsaI := hSsa.2.2.2.1 i hi; rw [hEnt] at hSsaI
    have hToLt : gate.to_ < dagInvSentinel := by
      rcases hgateOr with hge | hge <;> rw [hge]
      · exact hSsaI.2.2.2.1
      · unfold dagInvSentinel; omega
    have hToEq : (W g 3 ⟨12 + k.val, by omega⟩).toNat = gate.to_ := by
      have h3 := congrArg (fun l => l[3]?) hTupEq
      rw [hBankOutEq g k] at h3
      simp only [gateTuple, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at h3
      rw [h3, gl_ofNat_toNat_eq_of_lt (by unfold dagInvSentinel Goldilocks.order at *; omega)]
    refine ⟨by omega, ?_⟩
    dsimp only [dagRegs, dagRegsOfTrace]
    have hNoPush : ¬ ∃ g' : Fin (2 ^ (m - 2)), whirVerRowModeOf (W g') = .sFsmCh ∧
        fsmChOh (W g') ⟨11, by decide⟩ = 1 ∧
        (W g' 1 18 + W g' 1 4).toNat = (W g 3 ⟨12 + k.val, by omega⟩).toNat := by
      rintro ⟨g', hmd', h11', hr'⟩
      have hdisj := (hPushOk.1 g' hmd' h11').2 i hi
      rw [hEnt] at hdisj
      rcases hgateOr with hge | hge
      · rw [hge] at hToEq; exact hdisj.1 (hr'.trans hToEq)
      · rw [hge] at hToEq; exact hdisj.2 (hr'.trans hToEq)
    have hNoConst : ¬ ∃ (j : ℕ) (hj : j < dag.size) (val : Goldilocks),
        dag[j]'hj = .const (W g 3 ⟨12 + k.val, by omega⟩).toNat val := by
      rintro ⟨j, hj, val, hCJ⟩
      have hdisj := hSsa.2.2.2.2 j hj i hi
      rw [hCJ, hEnt] at hdisj
      rcases hgateOr with hge | hge
      · rw [hge] at hToEq; exact hdisj.1 hToEq
      · rw [hge] at hToEq; exact hdisj.2 hToEq
    have hex : ∃ (g' : Fin (2 ^ (m - 2))) (k' : Fin 3),
        whirVerRowModeOf (W g') = .sE ∧ (k'.val = 0 ∨ ext5InvMode (W g') = 0) ∧
        (W g' 3 ⟨12 + k'.val, by omega⟩).toNat = (W g 3 ⟨12 + k.val, by omega⟩).toNat :=
      ⟨g, k, hact.1, hact.2, rfl⟩
    simp only [hNoPush, hNoConst, hex, ↓reduceDIte]
    let g' := Classical.choose hex
    let k' := Classical.choose (Classical.choose_spec hex)
    have hcs := Classical.choose_spec (Classical.choose_spec hex)
    have hact' : bankActive g' k' := ⟨hcs.1, hcs.2.1⟩
    -- Prove `(g', k') = (g, k)` via SSA output-register uniqueness + `hDagGateUniqueBank`!
    obtain ⟨i', hi', a0, a1, hEnt', hMatch'⟩ := hBankMatchesDag g' k' hact'
    let gate' := if bankOpTuple g' k' = gateTuple a0 then a0 else a1
    have hgateOr' : gate' = a0 ∨ gate' = a1 := by
      dsimp only [gate']; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
    have hTupEq' : bankOpTuple g' k' = gateTuple gate' := by
      dsimp only [gate']; split_ifs with h0; exact h0; exact hMatch'.resolve_left h0
    have hSsaI' := hSsa.2.2.2.1 i' hi'; rw [hEnt'] at hSsaI'
    have hToLt' : gate'.to_ < dagInvSentinel := by
      rcases hgateOr' with hge' | hge' <;> rw [hge']
      · exact hSsaI'.2.2.2.1
      · unfold dagInvSentinel; omega
    have hToEq' : (W g' 3 ⟨12 + k'.val, by omega⟩).toNat = gate'.to_ := by
      have h3 := congrArg (fun l => l[3]?) hTupEq'
      rw [hBankOutEq g' k'] at h3
      simp only [gateTuple, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at h3
      rw [h3, gl_ofNat_toNat_eq_of_lt (by unfold dagInvSentinel Goldilocks.order at *; omega)]
    have hSameTo : gate'.to_ = gate.to_ := by rw [← hToEq', hcs.2.2, hToEq]
    have hSameI : i' = i := by
      by_contra hne
      have hd := hSsa.2.2.2.2 i' hi' i hi
      rw [hEnt', hEnt] at hd
      have hd' := hd hne
      rcases hgateOr' with hge' | hge' <;> rcases hgateOr with hge | hge <;>
        (rw [hge', hge] at hSameTo; omega)
    have hSameGate : gate' = gate := by
      subst hSameI
      rw [hEnt] at hEnt'
      obtain ⟨ha0, ha1⟩ := DagEntry.ops.inj hEnt'
      rcases hgateOr' with hge' | hge' <;> rcases hgateOr with hge | hge
      · rw [hge', hge]; exact ha0.symm
      · exfalso; rw [hge', hge, ← ha0] at hSameTo; exact hSsaI.2.2.2.2.2.2.2.2 hSameTo
      · exfalso; rw [hge', hge, ← ha1] at hSameTo; exact hSsaI.2.2.2.2.2.2.2.2 hSameTo.symm
      · rw [hge', hge]; exact ha1.symm
    rw [hSameGate] at hTupEq'
    obtain ⟨gU, kU, _, _, hUniq⟩ := hDagGateUniqueBank i hi g0 g1 hEnt gate hgateOr
    have h1 := hUniq g k hact hTupEq
    have h2 := hUniq g' k' hact' hTupEq'
    have hgk : g' = g ∧ k' = k := ⟨h2.1.trans h1.1.symm, h2.2.trans h1.2.symm⟩
    change bankOutVal g' k' = bankOutVal g k
    rw [hgk.1, hgk.2]
  -- Step D: **KEY EXT5 BUS SOUNDNESS LEMMA:**
  -- For EVERY `(+1, tagExt5Bus, [r, v0, v1, v2, v3, v4]) ∈ whirVerTraceBusItems phaseTable W`:
  -- `r.toNat ≠ dagInvSentinel` AND `⟨v0, v1, v2, v3, v4⟩ = dagRegs r.toNat`!
  have hExt5ReaderSound : ∀ {r v0 v1 v2 v3 v4 : Goldilocks},
      (1, tagExt5Bus, [r, v0, v1, v2, v3, v4]) ∈ whirVerTraceBusItems phaseTable W →
      r.toNat ≠ dagInvSentinel ∧
      (⟨v0, v1, v2, v3, v4⟩ : GoldilocksExt5) = dagRegs r.toNat := by
    intro r v0 v1 v2 v3 v4 hex
    -- Suppose for contradiction that EITHER `r.toNat = dagInvSentinel` OR `⟨v0..v4⟩ ≠ dagRegs r.toNat`.
    -- Then EVERY item in bucket `(tagExt5Bus, [r, v0..v4])` has multiplicity `0` or `1` (ZERO writers in this bucket)!
    by_contra hbad
    have hNoWriter : ∀ it ∈ ((List.finRange (2 ^ (m - 2))).flatMap (whirVerRowBusItems phaseTable W) ++
          negSignedPubGlItems (hop4WhirVerSignedPubEntriesOpt cfg innerVk claim hop3Vk hop4aVk?)),
        it.2.1 = tagExt5Bus → it.2.2 = [r, v0, v1, v2, v3, v4] → it.1 = 0 ∨ it.1 = 1 := by
      intro it hit htag hvals
      rcases List.mem_append.mp hit with htr | hpub
      · rcases List.mem_flatMap.mp htr with ⟨g, _, hm⟩
        unfold whirVerRowBusItems at hm; dsimp only at hm
        cases hmd : whirVerRowModeOf (W g) <;> rw [hmd] at hm
        · exact absurd htag (glBusInTags_ne (gCallBusItems_inTags _ _ _) (by decide) hm)
        · exact absurd htag (glBusInTags_ne (b2InitBusItems_inTags _ _) (by decide) hm)
        · exact absurd htag (glBusInTags_ne (b2FinBusItems_inTags _ _ _) (by decide) hm)
        · -- `sE`
          unfold ext5DagBusItems at hm
          rcases List.mem_append.mp hm with hL | hR
          · rcases List.mem_append.mp hL with hLL | hLR
            · rcases List.mem_append.mp hLL with hB0 | hB1
              · -- bank 0
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hB0
                rcases hB0 with rfl | rfl | rfl | rfl
                · exact Or.inr rfl
                · rcases hInvMBool g hmd with h0 | h1
                  · exact Or.inr (by dsimp only; rw [h0]; decide)
                  · exact Or.inl (by dsimp only; rw [h1]; decide)
                · rcases hInvMBool g hmd with h0 | h1
                  · exact Or.inr (by dsimp only; rw [h0]; decide)
                  · exact Or.inl (by dsimp only; rw [h1]; decide)
                · -- bank 0 writer: `r = W g 3 12`, `⟨v0..v4⟩ = bankOutVal g 0` → contradicts `hbad`!
                  exfalso; apply hbad
                  dsimp only at hvals
                  rcases List.cons.inj hvals with ⟨er, hvals⟩
                  rcases List.cons.inj hvals with ⟨e0, hvals⟩
                  rcases List.cons.inj hvals with ⟨e1, hvals⟩
                  rcases List.cons.inj hvals with ⟨e2, hvals⟩
                  rcases List.cons.inj hvals with ⟨e3, hvals⟩
                  rcases List.cons.inj hvals with ⟨e4, _⟩
                  have hOp0 := hOpReg g ⟨0, by decide⟩ ⟨hmd, Or.inl rfl⟩
                  change (W g 3 12).toNat ≠ dagInvSentinel ∧ dagRegs (W g 3 12).toNat = bankOutVal g ⟨0, by decide⟩ at hOp0
                  refine ⟨er ▸ hOp0.1, ?_⟩
                  rw [← er, hOp0.2]; dsimp only [bankOutVal]
                  simp only [↓reduceIte]
                  cases e0; cases e1; cases e2; cases e3; cases e4; rfl
              · -- bank 1
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hB1
                rcases hB1 with rfl | rfl | rfl | rfl
                · rcases hInvMBool g hmd with h0 | h1
                  · exact Or.inr (by dsimp only; rw [h0]; decide)
                  · exact Or.inl (by dsimp only; rw [h1]; decide)
                · rcases hInvMBool g hmd with h0 | h1
                  · exact Or.inr (by dsimp only; rw [h0]; decide)
                  · exact Or.inl (by dsimp only; rw [h1]; decide)
                · rcases hInvMBool g hmd with h0 | h1
                  · exact Or.inr (by dsimp only; rw [h0]; decide)
                  · exact Or.inl (by dsimp only; rw [h1]; decide)
                · rcases hInvMBool g hmd with h0 | h1
                  · exfalso; apply hbad
                    dsimp only at hvals
                    rcases List.cons.inj hvals with ⟨er, hvals⟩
                    rcases List.cons.inj hvals with ⟨e0, hvals⟩
                    rcases List.cons.inj hvals with ⟨e1, hvals⟩
                    rcases List.cons.inj hvals with ⟨e2, hvals⟩
                    rcases List.cons.inj hvals with ⟨e3, hvals⟩
                    rcases List.cons.inj hvals with ⟨e4, _⟩
                    have hOp1 := hOpReg g ⟨1, by decide⟩ ⟨hmd, Or.inr h0⟩
                    change (W g 3 13).toNat ≠ dagInvSentinel ∧ dagRegs (W g 3 13).toNat = bankOutVal g ⟨1, by decide⟩ at hOp1
                    change W g 3 13 = r at er
                    refine ⟨er ▸ hOp1.1, ?_⟩
                    rw [← er, hOp1.2]; dsimp only [bankOutVal]
                    simp only [Nat.one_ne_zero, ↓reduceIte]
                    cases e0; cases e1; cases e2; cases e3; cases e4; rfl
                  · exact Or.inl (toZMod_injective (by
                      simp [h1, Goldilocks.toZMod_neg, Goldilocks.toZMod_mul, Goldilocks.toZMod_sub,
                        Goldilocks.toZMod_one, Goldilocks.toZMod_zero]))
            · -- bank 2
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hLR
              rcases hLR with rfl | rfl | rfl | rfl
              · rcases hInvMBool g hmd with h0 | h1
                · exact Or.inr (by dsimp only; rw [h0]; decide)
                · exact Or.inl (by dsimp only; rw [h1]; decide)
              · rcases hInvMBool g hmd with h0 | h1
                · exact Or.inr (by dsimp only; rw [h0]; decide)
                · exact Or.inl (by dsimp only; rw [h1]; decide)
              · rcases hInvMBool g hmd with h0 | h1
                · exact Or.inr (by dsimp only; rw [h0]; decide)
                · exact Or.inl (by dsimp only; rw [h1]; decide)
              · rcases hInvMBool g hmd with h0 | h1
                · exfalso; apply hbad
                  dsimp only at hvals
                  rcases List.cons.inj hvals with ⟨er, hvals⟩
                  rcases List.cons.inj hvals with ⟨e0, hvals⟩
                  rcases List.cons.inj hvals with ⟨e1, hvals⟩
                  rcases List.cons.inj hvals with ⟨e2, hvals⟩
                  rcases List.cons.inj hvals with ⟨e3, hvals⟩
                  rcases List.cons.inj hvals with ⟨e4, _⟩
                  have hOp2 := hOpReg g ⟨2, by decide⟩ ⟨hmd, Or.inr h0⟩
                  change (W g 3 14).toNat ≠ dagInvSentinel ∧ dagRegs (W g 3 14).toNat = bankOutVal g ⟨2, by decide⟩ at hOp2
                  change W g 3 14 = r at er
                  refine ⟨er ▸ hOp2.1, ?_⟩
                  rw [← er, hOp2.2]; dsimp only [bankOutVal]
                  simp only [OfNat.ofNat_ne_zero, ↓reduceIte]
                  cases e0; cases e1; cases e2; cases e3; cases e4; rfl
                · exact Or.inl (toZMod_injective (by
                    simp [h1, Goldilocks.toZMod_neg, Goldilocks.toZMod_mul, Goldilocks.toZMod_sub,
                      Goldilocks.toZMod_one, Goldilocks.toZMod_zero]))
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hR
            rcases hR with rfl | rfl | rfl <;> (dsimp only at htag; exact absurd htag (by decide))
        · exact absurd htag (glBusInTags_ne (whirVerTableBusItems_inTags _ _ _ _) (by decide) hm)
        · exact absurd htag (glBusInTags_ne (fsmMathABusItems_inTags _) (by decide) hm)
        · exact absurd htag (glBusInTags_ne (fsmMerkleBusItems_inTags _) (by decide) hm)
        · exact absurd htag (glBusInTags_ne (fsmMathBBusItems_inTags _) (by decide) hm)
        · -- `sFsmCh`
          unfold fsmChBusItems fsmHeaderBusItems at hm
          rcases List.mem_append.mp hm with hL | hR
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
            rcases hL with rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only at htag; exact absurd htag (by decide))
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hR
            rcases hR with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
              rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            all_goals try (dsimp only at htag; exact absurd htag (by decide))
            · -- `oh 11` (`OP_CH_DAG_PUSH`)
              rcases C.fsmChOh_bool hmd ⟨11, by decide⟩ with h11_0 | h11_1
              · exact Or.inl (by
                  dsimp only; rw [h11_0]
                  exact toZMod_injective (by simp [Goldilocks.toZMod_neg, Goldilocks.toZMod_mul, Goldilocks.toZMod_zero]))
              · exfalso; apply hbad
                dsimp only at hvals
                rcases List.cons.inj hvals with ⟨er, hvals⟩
                rcases List.cons.inj hvals with ⟨e0, hvals⟩
                rcases List.cons.inj hvals with ⟨e1, hvals⟩
                rcases List.cons.inj hvals with ⟨e2, hvals⟩
                rcases List.cons.inj hvals with ⟨e3, hvals⟩
                rcases List.cons.inj hvals with ⟨e4, _⟩
                refine ⟨er ▸ (hPushOk.1 g hmd h11_1).1, ?_⟩
                rw [← er, hPushReg g hmd h11_1, ← e0, ← e1, ← e2, ← e3, ← e4]
            · -- `oh 12` (`OP_CH_DAG_POP`)
              exact C.fsmChOh_bool hmd ⟨12, by decide⟩
        · -- `sDagAuth`
          unfold sDagAuthBusItems at hm
          rcases List.mem_append.mp hm with hL | hR
          · rcases List.mem_flatMap.mp hL with ⟨_, _, hx⟩
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl <;> (dsimp only at htag; exact absurd htag (by decide))
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hR
            rcases hR with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            all_goals try (dsimp only at htag; exact absurd htag (by decide))
            obtain ⟨hi, hDec⟩ := hDagRowDecoded g hmd
            cases hEnt : dag[(W g 0 0).toNat]'hi with
            | ops g0 g1 =>
              rw [hEnt] at hDec
              exact Or.inl (by dsimp only; rw [hDec.2.1]; decide)
            | const reg val =>
              rw [hEnt] at hDec
              exfalso; apply hbad
              dsimp only at hvals
              rcases List.cons.inj hvals with ⟨er, hvals⟩
              rcases List.cons.inj hvals with ⟨e0, hvals⟩
              rcases List.cons.inj hvals with ⟨e1, hvals⟩
              rcases List.cons.inj hvals with ⟨e2, hvals⟩
              rcases List.cons.inj hvals with ⟨e3, hvals⟩
              rcases List.cons.inj hvals with ⟨e4, _⟩
              have hRegLt : reg < dagInvSentinel := by
                have := hSsa.2.2.2.1 (W g 0 0).toNat hi; rwa [hEnt] at this
              have hrToNat : r.toNat = reg := by
                have hregEq : W g 1 ⟨8, by omega⟩ + Goldilocks.ofNat 256 * W g 1 ⟨8 + 1, by omega⟩ =
                    Goldilocks.ofNat reg := hDec.2.1
                rw [← er, hregEq, gl_ofNat_toNat_eq_of_lt (by unfold dagInvSentinel Goldilocks.order at *; omega)]
              refine ⟨by omega, ?_⟩
              rw [hrToNat, hConstReg _ hi reg val hEnt, ← e0, ← e1, ← e2, ← e3, ← e4, hDec.2.2]
              rfl
        · exact absurd htag (glBusInTags_ne (sMemBusItems_inTags _) (by decide) hm)
        · exact absurd htag (glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hm)
        · exact absurd htag (glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hm)
        · exact absurd htag (glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hm)
        · exact absurd htag (glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hm)
        · exact absurd htag (glBusInTags_ne (whirVerDMerkleBusItems_inTags _) (by decide) hm)
        · exact absurd htag (glBusInTags_ne (dPackBusItems_inTags _) (by decide) hm)
        · exact absurd htag (glBusInTags_ne (dChainBusItems_inTags _) (by decide) hm)
        · exact absurd htag (glBusInTags_ne (dPubBusItems_inTags _) (by decide) hm)
      · rcases C.pubItems_tag hpub with h | h | h | h <;> rw [h] at htag <;> exact absurd htag (by decide)
    -- Every item in bucket `(tagExt5Bus, [r, v0..v4])` has multiplicity `0` or `1`, AND `(1, ...)` is in it!
    have h0 := glBus_netFlowInt_eq_zero T.hwt T.hbal T.bus_length_lt tagExt5Bus (by decide)
      [r, v0, v1, v2, v3, v4] rfl (fun it hi ht hv =>
        (hNoWriter it hi ht hv).elim Or.inl (fun h => Or.inr (Or.inl h)))
    have hpos : ∀ l : List GlBusItem,
        (∀ it ∈ l, it.2.1 = tagExt5Bus → it.2.2 = [r, v0, v1, v2, v3, v4] → it.1 = 0 ∨ it.1 = 1) →
        0 ≤ glNetFlowInt l tagExt5Bus [r, v0, v1, v2, v3, v4] ∧
        ((1, tagExt5Bus, [r, v0, v1, v2, v3, v4]) ∈ l → 1 ≤ glNetFlowInt l tagExt5Bus [r, v0, v1, v2, v3, v4]) := by
      intro l; induction l with
      | nil => intro _; exact ⟨by simp [glNetFlowInt], fun h => by cases h⟩
      | cons a tl ih =>
        intro hall
        have iht := ih fun x hx => hall x (List.mem_cons_of_mem a hx)
        have hstep : glNetFlowInt (a :: tl) tagExt5Bus [r, v0, v1, v2, v3, v4] =
            (if a.2.1 = tagExt5Bus ∧ a.2.2 = [r, v0, v1, v2, v3, v4] then glSignInt a.1 else 0) +
            glNetFlowInt tl tagExt5Bus [r, v0, v1, v2, v3, v4] := by
          unfold glNetFlowInt; simp only [List.filter_cons]
          by_cases hm : a.2.1 = tagExt5Bus ∧ a.2.2 = [r, v0, v1, v2, v3, v4] <;> simp [hm]
        rw [hstep]
        by_cases hm : a.2.1 = tagExt5Bus ∧ a.2.2 = [r, v0, v1, v2, v3, v4]
        · rcases hall a List.mem_cons_self hm.1 hm.2 with ha0 | ha1
          · refine ⟨by simp [hm, ha0, glSignInt_zero]; omega, fun hmem => ?_⟩
            rcases List.mem_cons.mp hmem with rfl | htl
            · dsimp only at ha0; exact absurd ha0 (by decide)
            · simp [hm, ha0, glSignInt_zero]; have := iht.2 htl; omega
          · refine ⟨by simp [hm, ha1, glSignInt_one]; omega, fun _ => ?_⟩
            simp [hm, ha1, glSignInt_one]; omega
        · refine ⟨by simp [hm]; exact iht.1, fun hmem => ?_⟩
          rcases List.mem_cons.mp hmem with rfl | htl
          · exact absurd ⟨rfl, rfl⟩ hm
          · simp [hm]; exact iht.2 htl
    have hge1 := (hpos _ hNoWriter).2 (List.mem_append_left _ hex)
    omega
  -- Step E: Assemble `DagSatisfied dag dagRegs` AND `rpc0`/`rpc11`/`rpc12`!
  refine ⟨fun i hi => ?_, fun g hmd => ⟨fun h0 => ?_, fun h11 => hPushReg g hmd h11, fun h12 => ?_⟩⟩
  · -- Prove `DagEntrySat dagRegs (dag[i]'hi)`:
    cases hEnt : dag[i]'hi with
    | const reg val => exact hConstReg i hi reg val hEnt
    | ops g0 g1 =>
      have hGateSat : ∀ gate : DagGate, (gate = g0 ∨ gate = g1) → DagGateSat dagRegs gate := by
        intro gate hgateOr
        obtain ⟨g, k, hact, htup, _⟩ := hDagGateUniqueBank i hi g0 g1 hEnt gate hgateOr
        have hSsaI := hSsa.2.2.2.1 i hi; rw [hEnt] at hSsaI
        have hLt65 : gate.ta < 65536 ∧ gate.tb < 65536 ∧ gate.td < 65536 ∧ gate.to_ < dagInvSentinel := by
          rcases hgateOr with rfl | rfl
          · exact ⟨hSsaI.1, hSsaI.2.1, hSsaI.2.2.1, hSsaI.2.2.2.1⟩
          · exact ⟨hSsaI.2.2.2.2.1, hSsaI.2.2.2.2.2.1, hSsaI.2.2.2.2.2.2.1, by unfold dagInvSentinel; omega⟩
        have hsE : selE (W g) = 1 := (C.mode_iff g).2.2.2.2.2.2.1.mpr hact.1
        have hExt5Res := C.hExt5DagRes g
        have hFmaBank : ∀ bk : Fin 3,
            ext5OfCoords (ext5Out (W g) bk) =
              ext5OfCoords (ext5A (W g) bk) * ext5OfCoords (ext5B (W g) bk) + ext5OfCoords (ext5D (W g) bk) :=
          ext5FmaBank_sound (W g) hsE hExt5Res
        have hOpR := (hOpReg g k hact).2
        unfold DagGateSat
        by_cases hInv : gate.td = dagInvSentinel
        · -- Inversion gate (`gate.td = dagInvSentinel`): MUST be Bank 0 with `invM = 1`!
          simp only [hInv, ↓reduceIte]
          have hInvM1 : ext5InvMode (W g) = 1 ∧ k.val = 0 := by
            rcases hInvMBool g hact.1 with h0 | h1
            · -- If `invM = 0`, `norm = 1`, bank `k` reads `td = dagInvSentinel` on `TAG_EXT5_BUS`, impossible!
              exfalso
              have hnorm : (1 : Goldilocks) - ext5InvMode (W g) = 1 := by rw [h0]; decide
              have hTdEq : W g 3 ⟨9 + k.val, by omega⟩ = Goldilocks.ofNat dagInvSentinel := by
                have h2 := congrArg (fun l => l[2]?) htup
                unfold bankOpTuple gateTuple at h2
                fin_cases k
                · dsimp only at h2 ⊢
                  rw [hnorm, h0] at h2
                  have h1m : (1 : Goldilocks) * W g 3 9 + 0 * Goldilocks.ofNat dagInvSentinel = W g 3 9 :=
                    toZMod_injective (by simp [Goldilocks.toZMod_add, Goldilocks.toZMod_mul, Goldilocks.toZMod_one, Goldilocks.toZMod_zero])
                  rw [h1m] at h2
                  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at h2
                  change W g 3 9 = Goldilocks.ofNat dagInvSentinel
                  rw [h2, hInv]
                · dsimp only at h2 ⊢
                  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at h2
                  change W g 3 10 = Goldilocks.ofNat dagInvSentinel
                  rw [h2, hInv]
                · dsimp only at h2 ⊢
                  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at h2
                  change W g 3 11 = Goldilocks.ofNat dagInvSentinel
                  rw [h2, hInv]
              have hMemD : (1, tagExt5Bus, [Goldilocks.ofNat dagInvSentinel,
                  W g ⟨k.val, by omega⟩ 10, W g ⟨k.val, by omega⟩ 11, W g ⟨k.val, by omega⟩ 12,
                  W g ⟨k.val, by omega⟩ 13, W g ⟨k.val, by omega⟩ 14]) ∈ whirVerTraceBusItems phaseTable W :=
                List.mem_flatMap.mpr ⟨g, List.mem_finRange g, by
                  unfold whirVerRowBusItems; dsimp only; rw [hact.1]; dsimp only
                  rw [← hTdEq]; exact (ext5DagBusItems_mem_reads (W g) h0 k).2.2⟩
              have hNe := (hExt5ReaderSound hMemD).1
              rw [gl_ofNat_toNat_eq_of_lt (by unfold dagInvSentinel Goldilocks.order; decide)] at hNe
              exact hNe rfl
            · exact ⟨h1, hact.2.resolve_right (by rw [h1]; decide)⟩
          have hk0 : k = ⟨0, by decide⟩ := Fin.ext hInvM1.2
          subst hk0
          -- Extract `ta` and `to_` from `htup`:
          unfold bankOpTuple gateTuple at htup; dsimp only at htup
          rcases List.cons.inj htup with ⟨eta, htup⟩
          rcases List.cons.inj htup with ⟨_, htup⟩
          rcases List.cons.inj htup with ⟨_, htup⟩
          rcases List.cons.inj htup with ⟨eto, _⟩
          have hMemA : (1, tagExt5Bus, [W g 3 3, W g 0 0, W g 0 1, W g 0 2, W g 0 3, W g 0 4]) ∈
              whirVerTraceBusItems phaseTable W :=
            List.mem_flatMap.mpr ⟨g, List.mem_finRange g, by
              unfold whirVerRowBusItems; dsimp only; rw [hact.1]; dsimp only; unfold ext5DagBusItems
              exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self))⟩
          have hA := (hExt5ReaderSound hMemA).2
          rw [eta, gl_ofNat_toNat_eq_of_lt (by unfold Goldilocks.order; omega)] at hA
          have hOut : dagRegs gate.to_ = ext5OfCoords (ext5B (W g) 0) := by
            have h := hOpR
            change dagRegs (W g 3 12).toNat = bankOutVal g ⟨0, by decide⟩ at h
            rw [eto, gl_ofNat_toNat_eq_of_lt (by unfold dagInvSentinel Goldilocks.order at *; omega)] at h
            rw [h]; dsimp only [bankOutVal]
            have hnorm : (1 : Goldilocks) - ext5InvMode (W g) = 0 := by rw [hInvM1.1]; decide
            have h01 : ∀ a b : Goldilocks, (0 : Goldilocks) * a + 1 * b = b := fun a b =>
              toZMod_injective (by simp [Goldilocks.toZMod_add, Goldilocks.toZMod_mul, Goldilocks.toZMod_one, Goldilocks.toZMod_zero])
            simp only [↓reduceIte]
            rw [hnorm, hInvM1.1]
            simp only [h01]
            rfl
          -- From `ext5DagResiduals` when `selE = 1, invM = 1`: `d_0 = 0` and `out_0 = 1`!
          have hD0 : ext5OfCoords (ext5D (W g) 0) = GoldilocksExt5.zero := by
            have hcoord : ∀ r : Fin 5, ext5D (W g) 0 r = 0 := fun r => by
              have hr : selE (W g) * ext5InvMode (W g) * ext5D (W g) 0 r = Goldilocks.zero :=
                hExt5Res _ (by
                  unfold ext5DagResiduals
                  exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨r, List.mem_finRange r, List.mem_cons_self⟩))
              have hm : selE (W g) * (ext5InvMode (W g) * ext5D (W g) 0 r) = Goldilocks.zero :=
                toZMod_injective (by
                  have hz := congrArg Goldilocks.toZMod hr
                  simpa [Goldilocks.toZMod_mul, mul_assoc] using hz)
              have hm2 := gl_mul_eq_zero_of_one hsE hm
              rw [hInvM1.1] at hm2; exact gl_mul_eq_zero_of_one rfl hm2
            unfold ext5OfCoords; simp [hcoord]; rfl
          have hO0 : ext5OfCoords (ext5Out (W g) 0) = GoldilocksExt5.one := by
            have hcoord : ∀ r : Fin 5, ext5Out (W g) 0 r = (if r.val == 0 then (1 : Goldilocks) else 0) := fun r => by
              have hr : selE (W g) * ext5InvMode (W g) * (ext5Out (W g) 0 r - (if r.val == 0 then (1 : Goldilocks) else 0)) = Goldilocks.zero :=
                hExt5Res _ (by
                  unfold ext5DagResiduals
                  exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨r, List.mem_finRange r, List.mem_cons_of_mem _ List.mem_cons_self⟩))
              have hm : selE (W g) * (ext5InvMode (W g) * (ext5Out (W g) 0 r - (if r.val == 0 then (1 : Goldilocks) else 0))) = Goldilocks.zero :=
                toZMod_injective (by
                  have hz := congrArg Goldilocks.toZMod hr
                  simpa [Goldilocks.toZMod_mul, mul_assoc] using hz)
              have hm2 := gl_mul_eq_zero_of_one hsE hm
              rw [hInvM1.1] at hm2
              exact gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one rfl hm2)
            unfold ext5OfCoords; simp [hcoord]; rfl
          have hFma0 := hFmaBank 0
          rw [hD0, hO0] at hFma0
          rw [← hA, hOut]
          apply toModel_injective
          have hm := congrArg GoldilocksExt5.toModel hFma0
          rw [GoldilocksExt5.toModel_add, ext5_toModel_zero, add_zero] at hm
          exact hm.symm
        · -- Normal FMA gate (`gate.td ≠ dagInvSentinel`): MUST have `invM = 0`!
          simp only [hInv, ↓reduceIte]
          have hInvM0 : ext5InvMode (W g) = 0 := by
            rcases hInvMBool g hact.1 with h0 | h1
            · exact h0
            · exfalso
              have hk0 : k = ⟨0, by decide⟩ := Fin.ext (hact.2.resolve_right (by rw [h1]; decide))
              subst hk0
              have h2 := congrArg (fun l => l[2]?) htup
              have hnorm : (1 : Goldilocks) - ext5InvMode (W g) = 0 := by rw [h1]; decide
              have h01 : (0 : Goldilocks) * W g 3 9 + 1 * Goldilocks.ofNat dagInvSentinel =
                  Goldilocks.ofNat dagInvSentinel :=
                toZMod_injective (by simp [Goldilocks.toZMod_add, Goldilocks.toZMod_mul, Goldilocks.toZMod_one, Goldilocks.toZMod_zero])
              unfold bankOpTuple gateTuple at h2; dsimp only at h2
              rw [hnorm, h1, h01] at h2
              simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at h2
              exact hInv (gl_ofNat_inj_of_lt (by unfold Goldilocks.order; omega)
                (by unfold dagInvSentinel Goldilocks.order; decide) h2.symm)
          have hnorm : (1 : Goldilocks) - ext5InvMode (W g) = 1 := by rw [hInvM0]; decide
          have hCoords : W g 3 ⟨3 + k.val, by omega⟩ = Goldilocks.ofNat gate.ta ∧
              W g 3 ⟨6 + k.val, by omega⟩ = Goldilocks.ofNat gate.tb ∧
              W g 3 ⟨9 + k.val, by omega⟩ = Goldilocks.ofNat gate.td ∧
              W g 3 ⟨12 + k.val, by omega⟩ = Goldilocks.ofNat gate.to_ := by
            unfold bankOpTuple gateTuple at htup
            fin_cases k
            · dsimp only at htup ⊢
              rw [hnorm, hInvM0] at htup
              have h10 : ∀ a : Goldilocks, (1 : Goldilocks) * a = a := fun a =>
                toZMod_injective (by simp [Goldilocks.toZMod_mul, Goldilocks.toZMod_one])
              have h10b : ∀ a b : Goldilocks, (1 : Goldilocks) * a + 0 * b = a := fun a b =>
                toZMod_injective (by simp [Goldilocks.toZMod_add, Goldilocks.toZMod_mul, Goldilocks.toZMod_one, Goldilocks.toZMod_zero])
              rw [h10, h10b] at htup
              rcases List.cons.inj htup with ⟨e1, htup⟩
              rcases List.cons.inj htup with ⟨e2, htup⟩
              rcases List.cons.inj htup with ⟨e3, htup⟩
              rcases List.cons.inj htup with ⟨e4, _⟩
              exact ⟨e1, e2, e3, e4⟩
            · dsimp only at htup ⊢
              rcases List.cons.inj htup with ⟨e1, htup⟩
              rcases List.cons.inj htup with ⟨e2, htup⟩
              rcases List.cons.inj htup with ⟨e3, htup⟩
              rcases List.cons.inj htup with ⟨e4, _⟩
              exact ⟨e1, e2, e3, e4⟩
            · dsimp only at htup ⊢
              rcases List.cons.inj htup with ⟨e1, htup⟩
              rcases List.cons.inj htup with ⟨e2, htup⟩
              rcases List.cons.inj htup with ⟨e3, htup⟩
              rcases List.cons.inj htup with ⟨e4, _⟩
              exact ⟨e1, e2, e3, e4⟩
          have hReads := ext5DagBusItems_mem_reads (W g) hInvM0 k
          have hA : dagRegs gate.ta = ext5OfCoords (ext5A (W g) k) := by
            have hmem : (1, tagExt5Bus, [W g 3 ⟨3 + k.val, by omega⟩,
                W g ⟨k.val, by omega⟩ 0, W g ⟨k.val, by omega⟩ 1, W g ⟨k.val, by omega⟩ 2,
                W g ⟨k.val, by omega⟩ 3, W g ⟨k.val, by omega⟩ 4]) ∈ whirVerTraceBusItems phaseTable W :=
              List.mem_flatMap.mpr ⟨g, List.mem_finRange g, by
                unfold whirVerRowBusItems; dsimp only; rw [hact.1]; exact hReads.1⟩
            have hs := (hExt5ReaderSound hmem).2
            rw [hCoords.1, gl_ofNat_toNat_eq_of_lt (by unfold Goldilocks.order; omega)] at hs
            exact hs.symm
          have hB : dagRegs gate.tb = ext5OfCoords (ext5B (W g) k) := by
            have hmem : (1, tagExt5Bus, [W g 3 ⟨6 + k.val, by omega⟩,
                W g ⟨k.val, by omega⟩ 5, W g ⟨k.val, by omega⟩ 6, W g ⟨k.val, by omega⟩ 7,
                W g ⟨k.val, by omega⟩ 8, W g ⟨k.val, by omega⟩ 9]) ∈ whirVerTraceBusItems phaseTable W :=
              List.mem_flatMap.mpr ⟨g, List.mem_finRange g, by
                unfold whirVerRowBusItems; dsimp only; rw [hact.1]; exact hReads.2.1⟩
            have hs := (hExt5ReaderSound hmem).2
            rw [hCoords.2.1, gl_ofNat_toNat_eq_of_lt (by unfold Goldilocks.order; omega)] at hs
            exact hs.symm
          have hD : dagRegs gate.td = ext5OfCoords (ext5D (W g) k) := by
            have hmem : (1, tagExt5Bus, [W g 3 ⟨9 + k.val, by omega⟩,
                W g ⟨k.val, by omega⟩ 10, W g ⟨k.val, by omega⟩ 11, W g ⟨k.val, by omega⟩ 12,
                W g ⟨k.val, by omega⟩ 13, W g ⟨k.val, by omega⟩ 14]) ∈ whirVerTraceBusItems phaseTable W :=
              List.mem_flatMap.mpr ⟨g, List.mem_finRange g, by
                unfold whirVerRowBusItems; dsimp only; rw [hact.1]; exact hReads.2.2⟩
            have hs := (hExt5ReaderSound hmem).2
            rw [hCoords.2.2.1, gl_ofNat_toNat_eq_of_lt (by unfold Goldilocks.order; omega)] at hs
            exact hs.symm
          have hOut : dagRegs gate.to_ = ext5OfCoords (ext5Out (W g) k) := by
            have h := hOpR
            rw [hCoords.2.2.2, gl_ofNat_toNat_eq_of_lt (by unfold dagInvSentinel Goldilocks.order at *; omega)] at h
            rw [h]; dsimp only [bankOutVal]
            have h10b : ∀ a b : Goldilocks, (1 : Goldilocks) * a + 0 * b = a := fun a b =>
              toZMod_injective (by simp [Goldilocks.toZMod_add, Goldilocks.toZMod_mul, Goldilocks.toZMod_one, Goldilocks.toZMod_zero])
            fin_cases k
            · dsimp only; rw [ite_eq_left_of_eq_true _ _ (eq_true rfl), hnorm, hInvM0]; simp only [h10b]; rfl
            · dsimp only; rw [ite_eq_right_of_eq_false _ _ (eq_false (by decide))]; rfl
            · dsimp only; rw [ite_eq_right_of_eq_false _ _ (eq_false (by decide))]; rfl
          rw [hA, hB, hD, hOut]
          exact hFmaBank k
      exact ⟨hGateSat g0 (Or.inl rfl), hGateSat g1 (Or.inr rfl)⟩
  · -- `rpc0` (`fsmChOh 0 = 1`)
    refine hPubClient g (by show whirVerRowModeOf (W g) ≠ .dPub; rw [hmd]; decide) _ _ _ _ _ ?_
    unfold whirVerRowBusItems; dsimp only; rw [hmd]; dsimp only; unfold fsmChBusItems
    rw [← h0]
    exact List.mem_append_right _ (by simp [List.mem_cons])
  · -- `rpc12` (`fsmChOh 12 = 1`)
    have hmem : (1, tagExt5Bus, [W g 1 18 + W g 1 4, W g 0 0, W g 0 1, W g 0 2, W g 0 3, W g 0 4]) ∈
        whirVerTraceBusItems phaseTable W :=
      List.mem_flatMap.mpr ⟨g, List.mem_finRange g, by
        unfold whirVerRowBusItems; dsimp only; rw [hmd]; dsimp only; unfold fsmChBusItems
        rw [← h12]
        exact List.mem_append_right _ (by simp [List.mem_cons])⟩
    exact (hExt5ReaderSound hmem).2.symm

/-! ## 6. Strict Axiom Fences (`⊆ [propext, Classical.choice, Quot.sound]`) -/

/--
info: 'Cryptix.CertiWHIR.Exec.TraceExtract.SharedAuthTrace.authRow_pack_eq_target' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms SharedAuthTrace.authRow_pack_eq_target

/--
info: 'Cryptix.CertiWHIR.Exec.TraceExtract.CoreAirBusCtx.tagRom_and_pubIo_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreAirBusCtx.tagRom_and_pubIo_sound

/--
info: 'Cryptix.CertiWHIR.Exec.TraceExtract.WhirVerAirBusCtx.dag_and_ext5_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms WhirVerAirBusCtx.dag_and_ext5_sound

end Cryptix.CertiWHIR.Exec.TraceExtract

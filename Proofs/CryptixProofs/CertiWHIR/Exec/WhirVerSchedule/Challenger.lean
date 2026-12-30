import CryptixProofs.CertiWHIR.Exec.WhirVerSchedule.Blake2bStreamOps

/-!
# `V7Challenger` Core Subroutine Specs (`Challenger`)

Proves O(1)-composable forward-elimination Hoare specifications matching
`Cryptix.CertiWHIR.chInitWith`, `chFlushWith`, `chSqueezeBlockWith`, `chSampleU64With`,
`chSampleBaseAuxWith`, and `sampleChallengeExt5With` (instantiated with `blake2bWhirOracle`)
bit-for-bit for the 7 core challenger subroutines of `WhirVerFsm`:
- `chInitH`, `chObsW8`, `chFlushRaw`, `chFlush`, `chRefillRaw`, `chSampU64`, `chSampExt5`.

**Automatic Raw-Digest Canonicalization:** Pending digests observed via `readDigW8` → `chObsW8`
enter `ChPend` as `RawDig` (`Fin 8 → Goldilocks × Goldilocks`). When `chFlushRaw` compresses
them via `sub_b2PackW16_raw_spec`, it automatically proves `RawDig.IsCanonical` (`< 2^32` on all
16 limbs), upgrading `MemHasRawW8` to `MemHasDigestW8` for `hopRoot0W`, `curRootW`, and `nextRootW`.

**Unconditional `chSampExt5` Disjunction (Zero `hSample64`):** `sub_chSampExt5_spec` proves
the exact unbounded rejection-sampling sequence first, then derives the unconditional disjunction
`sampleChallengeExt5With blake2bWhirOracle ch = some (ch', x) ∨ ChStuckOnTape tape`.
-/

set_option autoImplicit false

namespace Cryptix.CertiWHIR.Exec.WhirVerSchedule

open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7 Cryptix.CertiWHIR
  Cryptix.CertiWHIR.Ext5Air Cryptix.CertiWHIR.Blake2b512Air Cryptix.CertiWHIR.Hop4Air
  Cryptix.CertiWHIR.Exec.Ext5AirSound

/-! ## 1. `RawDig`, `ChPend`, `ChOutBufInv`, and `ChMemInv` -/

/-- Unchecked 8-word `(lo, hi)` digest representation in RAM (`readDigW8` output). -/
abbrev RawDig := Fin 8 → Goldilocks × Goldilocks

/-- Canonical `< 2^32` limb predicate on a `RawDig` (discharged by `b2PackW16` on flush). -/
def RawDig.IsCanonical (ws : RawDig) : Prop :=
  ∀ k : Fin 8, (ws k).1.toNat < 2 ^ 32 ∧ (ws k).2.toNat < 2 ^ 32

/-- Reassemble a `RawDig` into a `Digest64` via `u64OfU32Pair`. -/
def rawDigToDigest (ws : RawDig) : Digest64 :=
  ⟨u64OfU32Pair (ws 0).1.toNat (ws 0).2.toNat,
   u64OfU32Pair (ws 1).1.toNat (ws 1).2.toNat,
   u64OfU32Pair (ws 2).1.toNat (ws 2).2.toNat,
   u64OfU32Pair (ws 3).1.toNat (ws 3).2.toNat,
   u64OfU32Pair (ws 4).1.toNat (ws 4).2.toNat,
   u64OfU32Pair (ws 5).1.toNat (ws 5).2.toNat,
   u64OfU32Pair (ws 6).1.toNat (ws 6).2.toNat,
   u64OfU32Pair (ws 7).1.toNat (ws 7).2.toNat⟩

/-- Split a `Digest64` into its canonical `RawDig`. -/
def digestToRawDig (d : Digest64) : RawDig := fun k =>
  (Goldilocks.ofNat ((digestWord d k.val).toNat % 2 ^ 32),
   Goldilocks.ofNat ((digestWord d k.val).toNat / 2 ^ 32))

theorem digestWord_rawDigToDigest (ws : RawDig) (k : Fin 8) :
    digestWord (rawDigToDigest ws) k.val = u64OfU32Pair (ws k).1.toNat (ws k).2.toNat := by
  fin_cases k <;> rfl

theorem digestToRawDig_isCanonical (d : Digest64) : (digestToRawDig d).IsCanonical := by
  intro k
  have hlt : (digestWord d k.val).toNat < 2 ^ 64 := (digestWord d k.val).toBitVec.isLt
  dsimp only [digestToRawDig]
  rw [gl_toNat_ofNat_lt (by unfold Goldilocks.order; omega),
      gl_toNat_ofNat_lt (by unfold Goldilocks.order; omega)]
  exact ⟨Nat.mod_lt _ (by decide), by omega⟩

theorem rawDigToDigest_digestToRawDig (d : Digest64) : rawDigToDigest (digestToRawDig d) = d := by
  apply digest64_ext_words
  intro i hi
  have h := digestWord_rawDigToDigest (digestToRawDig d) ⟨i, hi⟩
  dsimp only at h
  rw [h]
  have hlt : (digestWord d i).toNat < 2 ^ 64 := (digestWord d i).toBitVec.isLt
  dsimp only [digestToRawDig]
  rw [gl_toNat_ofNat_lt (by unfold Goldilocks.order; omega),
      gl_toNat_ofNat_lt (by unfold Goldilocks.order; omega),
      u64_reassemble_u32]

theorem memHasDigestW8_to_raw {m : Nat → GoldilocksExt5} {addr : Nat} {d : Digest64}
    (h : MemHasDigestW8 m addr d) : MemHasRawW8 m addr (digestToRawDig d) := fun k => h k.val k.isLt

theorem memHasRawW8_upgrade {m : Nat → GoldilocksExt5} {addr : Nat} {ws : RawDig}
    (hraw : MemHasRawW8 m addr ws) (hcan : ws.IsCanonical) :
    MemHasDigestW8 m addr (rawDigToDigest ws) := by
  intro i hi
  have h1 := hraw ⟨i, hi⟩
  have h2 := hcan ⟨i, hi⟩
  dsimp only at h1 h2
  rw [h1, digestWord_rawDigToDigest ws ⟨i, hi⟩]
  dsimp only [ext5OfU64W]
  rw [u64OfU32Pair_toNat h2.1 h2.2,
      show ((ws ⟨i, hi⟩).1.toNat + 2 ^ 32 * (ws ⟨i, hi⟩).2.toNat) % 2 ^ 32 = (ws ⟨i, hi⟩).1.toNat by omega,
      show ((ws ⟨i, hi⟩).1.toNat + 2 ^ 32 * (ws ⟨i, hi⟩).2.toNat) / 2 ^ 32 = (ws ⟨i, hi⟩).2.toNat by omega,
      gl_ofNat_toNat, gl_ofNat_toNat]

/-- Pending observed digests buffered in `chPend0W`/`chPend1W` (`chPendCnt ∈ {0, 1, 2}`). -/
inductive ChPend where
  | empty
  | one (ws0 : RawDig)
  | two (ws0 ws1 : RawDig)

/-- Apply pending observations to a flushed `V7Challenger`. -/
def ChPend.apply (ch : V7Challenger) : ChPend → V7Challenger
  | .empty => ch
  | .one ws0 => ch.observeDigest64 (rawDigToDigest ws0)
  | .two ws0 ws1 => (ch.observeDigest64 (rawDigToDigest ws0)).observeDigest64 (rawDigToDigest ws1)

/-- All pending `RawDig`s have `< 2^32` limbs. -/
def ChPend.AllCanonical : ChPend → Prop
  | .empty => True
  | .one ws0 => ws0.IsCanonical
  | .two ws0 ws1 => ws0.IsCanonical ∧ ws1.IsCanonical

/-- RAM addresses outside the entire `BLAKE2b` + `V7Challenger` working area. -/
def ChUnchanged (a : Nat) : Prop :=
  B2StrUnchanged a ∧
  a ≠ H4MemLayout.b2PairId ∧
  a ≠ H4MemLayout.chRoundId ∧ a ≠ H4MemLayout.chSqzCtr ∧
  a ≠ H4MemLayout.chOutPos ∧ a ≠ H4MemLayout.chPendCnt ∧
  a ≠ H4MemLayout.chOutHalf ∧
  ¬(H4MemLayout.chStateW ≤ a ∧ a < H4MemLayout.chStateW + 8) ∧
  ¬(H4MemLayout.chPend0W ≤ a ∧ a < H4MemLayout.chPend0W + 8) ∧
  ¬(H4MemLayout.chPend1W ≤ a ∧ a < H4MemLayout.chPend1W + 8) ∧
  ¬(H4MemLayout.chOutW ≤ a ∧ a < H4MemLayout.chOutW + 4) ∧
  ¬(H4MemLayout.tmpDigW ≤ a ∧ a < H4MemLayout.tmpDigW + 8)

theorem chUnchanged_lt_378 {a : Nat} (ha : a < 378) : ChUnchanged a := by
  refine ⟨b2StrUnchanged_lt_378 ha, ?_⟩
  unfold H4MemLayout.b2PairId H4MemLayout.chRoundId H4MemLayout.chSqzCtr H4MemLayout.chOutPos
    H4MemLayout.chPendCnt H4MemLayout.chOutHalf H4MemLayout.chStateW H4MemLayout.chPend0W
    H4MemLayout.chPend1W H4MemLayout.chOutW H4MemLayout.tmpDigW
  omega

theorem chUnchanged_432_455 {a : Nat} (h1 : 432 ≤ a) (h2 : a < 456) : ChUnchanged a := by
  refine ⟨?_, ?_⟩
  · unfold B2StrUnchanged H4MemLayout.b2NextH H4MemLayout.b2IsFirst H4MemLayout.b2HPrev
      H4MemLayout.b2TLo H4MemLayout.b2WCnt H4MemLayout.b2ByteAcc H4MemLayout.b2ByteShift
      H4MemLayout.b2HCur H4MemLayout.b2U32Buf H4MemLayout.b2BlkW
    omega
  · unfold H4MemLayout.b2PairId H4MemLayout.chRoundId H4MemLayout.chSqzCtr H4MemLayout.chOutPos
      H4MemLayout.chPendCnt H4MemLayout.chOutHalf H4MemLayout.chStateW H4MemLayout.chPend0W
      H4MemLayout.chPend1W H4MemLayout.chOutW H4MemLayout.tmpDigW
    omega

theorem chUnchanged_488_572 {a : Nat} (h1 : 488 ≤ a) (h2 : a < 573) : ChUnchanged a := by
  refine ⟨b2StrUnchanged_488_599 h1 (by omega), ?_⟩
  unfold H4MemLayout.b2PairId H4MemLayout.chRoundId H4MemLayout.chSqzCtr H4MemLayout.chOutPos
    H4MemLayout.chPendCnt H4MemLayout.chOutHalf H4MemLayout.chStateW H4MemLayout.chPend0W
    H4MemLayout.chPend1W H4MemLayout.chOutW H4MemLayout.tmpDigW
  omega

theorem chUnchanged_580_599 {a : Nat} (h1 : 580 ≤ a) (h2 : a < 600) : ChUnchanged a := by
  refine ⟨b2StrUnchanged_488_599 (by omega) h2, ?_⟩
  unfold H4MemLayout.b2PairId H4MemLayout.chRoundId H4MemLayout.chSqzCtr H4MemLayout.chOutPos
    H4MemLayout.chPendCnt H4MemLayout.chOutHalf H4MemLayout.chStateW H4MemLayout.chPend0W
    H4MemLayout.chPend1W H4MemLayout.chOutW H4MemLayout.tmpDigW
  omega

theorem chUnchanged_ge_616 {a : Nat} (ha : 616 ≤ a) : ChUnchanged a := by
  refine ⟨b2StrUnchanged_ge_616 ha, ?_⟩
  unfold H4MemLayout.b2PairId H4MemLayout.chRoundId H4MemLayout.chSqzCtr H4MemLayout.chOutPos
    H4MemLayout.chPendCnt H4MemLayout.chOutHalf H4MemLayout.chStateW H4MemLayout.chPend0W
    H4MemLayout.chPend1W H4MemLayout.chOutW H4MemLayout.tmpDigW
  omega

theorem chUnchanged_subT0 : ChUnchanged H4MemLayout.subT0 := by
  refine ⟨b2StrUnchanged_488_599 (by decide) (by decide), ?_⟩
  unfold H4MemLayout.subT0 H4MemLayout.b2PairId H4MemLayout.chRoundId H4MemLayout.chSqzCtr
    H4MemLayout.chOutPos H4MemLayout.chPendCnt H4MemLayout.chOutHalf H4MemLayout.chStateW
    H4MemLayout.chPend0W H4MemLayout.chPend1W H4MemLayout.chOutW H4MemLayout.tmpDigW
  omega

theorem chUnchanged_subI0 : ChUnchanged H4MemLayout.subI0 := by
  refine ⟨b2StrUnchanged_488_599 (by decide) (by decide), ?_⟩
  unfold H4MemLayout.subI0 H4MemLayout.b2PairId H4MemLayout.chRoundId H4MemLayout.chSqzCtr
    H4MemLayout.chOutPos H4MemLayout.chPendCnt H4MemLayout.chOutHalf H4MemLayout.chStateW
    H4MemLayout.chPend0W H4MemLayout.chPend1W H4MemLayout.chOutW H4MemLayout.tmpDigW
  omega

/-- Squeeze-buffer invariant relating `ch.outWords` / `ch.outPos` to `chOutW[0..3]`,
`chOutPos ∈ 0..4`, and `chOutHalf ∈ {0, 1}`. -/
def ChOutBufInv (ch : V7Challenger) (m : Nat → GoldilocksExt5) : Prop :=
  (ch.outWords.size ≤ ch.outPos ∧
    (m H4MemLayout.chOutPos).c0 = Goldilocks.ofNat 4 ∧
    (m H4MemLayout.chOutHalf).c0 = Goldilocks.ofNat 1) ∨
  (∃ (dOut : Digest64) (half pos : Nat),
    ch.outWords = digest64Words dOut ∧
    half < 2 ∧ pos ≤ 4 ∧ (half = 1 → pos < 4) ∧
    ch.outPos = 4 * half + pos ∧
    (m H4MemLayout.chOutPos).c0 = Goldilocks.ofNat pos ∧
    (m H4MemLayout.chOutHalf).c0 = Goldilocks.ofNat half ∧
    ∀ p < 4, m (H4MemLayout.chOutW + p) =
      ⟨(digest64LaneLimbs dOut p).1, (digest64LaneLimbs dOut p).2.1,
       (digest64LaneLimbs dOut p).2.2.1, (digest64LaneLimbs dOut p).2.2.2,
       Goldilocks.zero⟩)

/-- Full RAM-to-`V7Challenger` invariant (`chBase` is flushed, `pend` holds 0..2 pending digests). -/
def ChMemInv (chBase : V7Challenger) (pend : ChPend) (s : FsmState) : Prop :=
  chBase.absorbDomain = .whirAbsorb ∧
  chBase.squeezeDomain = .whirSqueeze ∧
  chBase.pending = ByteArray.empty ∧
  chBase.round.toNat + (2 ^ 24 - s.step) < 2 ^ 32 ∧
  chBase.squeezeCtr.toNat + (2 ^ 24 - s.step) < 2 ^ 32 ∧
  MemHasDigestW8 s.mem H4MemLayout.chStateW chBase.state ∧
  s.mem H4MemLayout.chRoundId = GoldilocksExt5.embed (Goldilocks.ofNat chBase.round.toNat) ∧
  s.mem H4MemLayout.chSqzCtr = GoldilocksExt5.embed (Goldilocks.ofNat chBase.squeezeCtr.toNat) ∧
  match pend with
  | .empty =>
      (s.mem H4MemLayout.chPendCnt).c0 = Goldilocks.ofNat 0 ∧
      ChOutBufInv chBase s.mem
  | .one ws0 =>
      (s.mem H4MemLayout.chPendCnt).c0 = Goldilocks.ofNat 1 ∧
      MemHasRawW8 s.mem H4MemLayout.chPend0W ws0 ∧
      (s.mem H4MemLayout.chOutPos).c0 = Goldilocks.ofNat 4 ∧
      (s.mem H4MemLayout.chOutHalf).c0 = Goldilocks.ofNat 1
  | .two ws0 ws1 =>
      (s.mem H4MemLayout.chPendCnt).c0 = Goldilocks.ofNat 2 ∧
      MemHasRawW8 s.mem H4MemLayout.chPend0W ws0 ∧
      MemHasRawW8 s.mem H4MemLayout.chPend1W ws1 ∧
      (s.mem H4MemLayout.chOutPos).c0 = Goldilocks.ofNat 4 ∧
      (s.mem H4MemLayout.chOutHalf).c0 = Goldilocks.ofNat 1

theorem chOutBufInv_congr {ch : V7Challenger} {m1 m2 : Nat → GoldilocksExt5}
    (h : ChOutBufInv ch m1)
    (hpos : m2 H4MemLayout.chOutPos = m1 H4MemLayout.chOutPos)
    (hhalf : m2 H4MemLayout.chOutHalf = m1 H4MemLayout.chOutHalf)
    (hout : ∀ p < 4, m2 (H4MemLayout.chOutW + p) = m1 (H4MemLayout.chOutW + p)) :
    ChOutBufInv ch m2 := by
  rcases h with ⟨hge, hp, hh⟩ | ⟨dOut, half, pos, hw, hhLt, hpLe, h1, hpo, hp, hh, hbuf⟩
  · exact Or.inl ⟨hge, by rw [hpos]; exact hp, by rw [hhalf]; exact hh⟩
  · exact Or.inr ⟨dOut, half, pos, hw, hhLt, hpLe, h1, hpo,
      by rw [hpos]; exact hp, by rw [hhalf]; exact hh, fun p hp4 => by rw [hout p hp4]; exact hbuf p hp4⟩

/-- The 9 RAM regions directly read by `ChMemInv` (`[388, 420) ∪ {573}`). -/
def ChCoreAddr (a : Nat) : Prop :=
  a = H4MemLayout.chRoundId ∨ a = H4MemLayout.chSqzCtr ∨
  a = H4MemLayout.chOutPos ∨ a = H4MemLayout.chPendCnt ∨ a = H4MemLayout.chOutHalf ∨
  (H4MemLayout.chStateW ≤ a ∧ a < H4MemLayout.chStateW + 8) ∨
  (H4MemLayout.chPend0W ≤ a ∧ a < H4MemLayout.chPend0W + 8) ∨
  (H4MemLayout.chPend1W ≤ a ∧ a < H4MemLayout.chPend1W + 8) ∨
  (H4MemLayout.chOutW ≤ a ∧ a < H4MemLayout.chOutW + 4)

theorem chCoreAddr_bounds {a : Nat} (ha : ChCoreAddr a) :
    (388 ≤ a ∧ a < 420) ∨ a = 573 := by
  unfold ChCoreAddr H4MemLayout.chRoundId H4MemLayout.chSqzCtr H4MemLayout.chOutPos
    H4MemLayout.chPendCnt H4MemLayout.chOutHalf H4MemLayout.chStateW H4MemLayout.chPend0W
    H4MemLayout.chPend1W H4MemLayout.chOutW at ha
  omega

theorem chCoreAddr_not_chUnchanged {a : Nat} (ha : ChCoreAddr a) : ¬ ChUnchanged a := by
  intro hu
  rcases ha with rfl | rfl | rfl | rfl | rfl | hr | hr | hr | hr
  · exact hu.2.2.1 rfl
  · exact hu.2.2.2.1 rfl
  · exact hu.2.2.2.2.1 rfl
  · exact hu.2.2.2.2.2.1 rfl
  · exact hu.2.2.2.2.2.2.1 rfl
  · exact hu.2.2.2.2.2.2.2.1 hr
  · exact hu.2.2.2.2.2.2.2.2.1 hr
  · exact hu.2.2.2.2.2.2.2.2.2.1 hr
  · exact hu.2.2.2.2.2.2.2.2.2.2.1 hr

theorem chMemInv_mem_congr_core {chBase : V7Challenger} {pend : ChPend} {s1 s2 : FsmState}
    (h : ChMemInv chBase pend s1)
    (hstep : s1.step ≤ s2.step)
    (heq : ∀ a, ChCoreAddr a → s2.mem a = s1.mem a) :
    ChMemInv chBase pend s2 := by
  rcases h with ⟨habs, hsqz, hp0, hrBd, hsBd, hstW, hrid, hctr, hpend⟩
  refine ⟨habs, hsqz, hp0, by omega, by omega,
    fun i hi => by rw [heq _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))))]; exact hstW i hi,
    by rw [heq _ (Or.inl rfl)]; exact hrid,
    by rw [heq _ (Or.inr (Or.inl rfl))]; exact hctr, ?_⟩
  cases pend with
  | empty =>
    refine ⟨by rw [heq _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))]; exact hpend.1,
      chOutBufInv_congr hpend.2
        (heq _ (Or.inr (Or.inr (Or.inl rfl))))
        (heq _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
        (fun p hp => heq _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)))))))))⟩
  | one ws0 =>
    refine ⟨by rw [heq _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))]; exact hpend.1,
      fun k => by rw [heq _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))))))]; exact hpend.2.1 k,
      by rw [heq _ (Or.inr (Or.inr (Or.inl rfl)))]; exact hpend.2.2.1,
      by rw [heq _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))]; exact hpend.2.2.2⟩
  | two ws0 ws1 =>
    refine ⟨by rw [heq _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))]; exact hpend.1,
      fun k => by rw [heq _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))))))]; exact hpend.2.1 k,
      fun k => by rw [heq _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))))))]; exact hpend.2.2.1 k,
      by rw [heq _ (Or.inr (Or.inr (Or.inl rfl)))]; exact hpend.2.2.2.1,
      by rw [heq _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))]; exact hpend.2.2.2.2⟩

theorem chMemInv_mem_congr {chBase : V7Challenger} {pend : ChPend} {s1 s2 : FsmState}
    (h : ChMemInv chBase pend s1)
    (hstep : s1.step ≤ s2.step)
    (heq : ∀ a, ¬ ChUnchanged a → s2.mem a = s1.mem a) :
    ChMemInv chBase pend s2 :=
  chMemInv_mem_congr_core h hstep (fun a ha => heq a (chCoreAddr_not_chUnchanged ha))

/-! ## 2. Exact `BLAKE2b-512` Message-Block Identities for `V7Challenger` -/

theorem byteArray_empty_append (b : ByteArray) : ByteArray.empty ++ b = b := by
  apply ByteArray.ext; simp

theorem digestWordsList_eq (d : Digest64) :
    pushDigest64 ByteArray.empty d = pushWords64 [d.w0, d.w1, d.w2, d.w3, d.w4, d.w5, d.w6, d.w7] :=
  pushDigest64_eq_pushWords64 d

theorem pushDigest64_eq_append (bs : ByteArray) (d : Digest64) :
    pushDigest64 bs d = bs ++ pushWords64 [d.w0, d.w1, d.w2, d.w3, d.w4, d.w5, d.w6, d.w7] := by
  unfold pushDigest64
  simp only [pushU64LE_eq_pushWord64]
  exact pushWords64_foldl bs [d.w0, d.w1, d.w2, d.w3, d.w4, d.w5, d.w6, d.w7]

theorem chInit_hash_eq (seed : Digest64) :
    let blk0 : Blake2b.Block :=
      ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, seed.w0, seed.w1, seed.w2, seed.w3, seed.w4, seed.w5, seed.w6⟩
    let blk1 : Blake2b.Block :=
      ⟨seed.w7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
    Blake2b.compress
      (Blake2b.compress (blake2bDomainH0 1) blk0 128 0 false) blk1 136 0 true =
      Blake2bDomain.whirAbsorb.hashBytes
        (pushDigest64 (pushU64LE ByteArray.empty 0) V7Challenger.zeroDigest ++
         pushDigest64 ByteArray.empty seed) := by
  intro blk0 blk1
  have hdom : blake2bDomainH0 1 = Blake2bDomain.whirAbsorb.initState := rfl
  set ws : List UInt64 :=
    [0, 0, 0, 0, 0, 0, 0, 0, 0, seed.w0, seed.w1, seed.w2, seed.w3, seed.w4, seed.w5, seed.w6, seed.w7]
  have hmsg : pushDigest64 (pushU64LE ByteArray.empty 0) V7Challenger.zeroDigest ++
      pushDigest64 ByteArray.empty seed = pushWords64 ws := by
    rw [pushDigest64_eq_append, pushU64LE_eq_pushWord64, pushDigest64_eq_pushWords64,
      show LittleEndian.pushWord64 ByteArray.empty 0 = pushWords64 [0] from rfl,
      ← pushWords64_append, ← pushWords64_append]; rfl
  rw [hdom, hmsg]
  have hsz : (pushWords64 ws).size = 136 := by rw [pushWords64_size]; rfl
  have hb0 : Blake2b.bytesBlock (pushWords64 ws) (128 * 0) = blk0 := by
    rw [bytesBlock_pushWords64]; rfl
  have hb1 : Blake2b.bytesBlock (pushWords64 ws) (128 * 1) = blk1 := by
    rw [bytesBlock_pushWords64]; rfl
  have hch := hashWithInit_of_chain (h0 := Blake2bDomain.whirAbsorb.initState)
    (acc := pushWords64 ws) (q := 1) (finalBlk := blk1)
    (by rw [hsz]; decide) (fun h => by omega) (fun _ => by rw [hsz]) (fun h => by omega) (fun _ => hb1.symm)
  rw [hsz] at hch
  have h128 : (0 : UInt64) + 128 = 128 := rfl
  have h0c : (if (128 : UInt64) < 0 then (0 : UInt64) + 1 else 0) = 0 := rfl
  have h136 : (136 : Nat).toUInt64 = 136 := rfl
  simp only [Nat.one_ne_zero, ↓reduceIte] at hch
  dsimp only [Blake2b.chainBlocks, Blake2b.addCounter] at hch
  rw [h128, h0c, h136, hb0] at hch
  exact hch

theorem chFlush_one_hash_eq (r : UInt64) (st d0 : Digest64) :
    let blk0 : Blake2b.Block :=
      ⟨r, st.w0, st.w1, st.w2, st.w3, st.w4, st.w5, st.w6, st.w7,
       d0.w0, d0.w1, d0.w2, d0.w3, d0.w4, d0.w5, d0.w6⟩
    let blk1 : Blake2b.Block :=
      ⟨d0.w7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
    Blake2b.compress
      (Blake2b.compress (blake2bDomainH0 1) blk0 128 0 false) blk1 136 0 true =
      Blake2bDomain.whirAbsorb.hashBytes
        (pushDigest64 (pushU64LE ByteArray.empty r) st ++ pushDigest64 ByteArray.empty d0) := by
  intro blk0 blk1
  have hdom : blake2bDomainH0 1 = Blake2bDomain.whirAbsorb.initState := rfl
  set ws : List UInt64 :=
    [r, st.w0, st.w1, st.w2, st.w3, st.w4, st.w5, st.w6, st.w7,
     d0.w0, d0.w1, d0.w2, d0.w3, d0.w4, d0.w5, d0.w6, d0.w7]
  have hmsg : pushDigest64 (pushU64LE ByteArray.empty r) st ++
      pushDigest64 ByteArray.empty d0 = pushWords64 ws := by
    rw [pushDigest64_eq_append, pushU64LE_eq_pushWord64, pushDigest64_eq_pushWords64,
      show LittleEndian.pushWord64 ByteArray.empty r = pushWords64 [r] from rfl,
      ← pushWords64_append, ← pushWords64_append]; rfl
  rw [hdom, hmsg]
  have hsz : (pushWords64 ws).size = 136 := by rw [pushWords64_size]; rfl
  have hb0 : Blake2b.bytesBlock (pushWords64 ws) (128 * 0) = blk0 := by
    rw [bytesBlock_pushWords64]; rfl
  have hb1 : Blake2b.bytesBlock (pushWords64 ws) (128 * 1) = blk1 := by
    rw [bytesBlock_pushWords64]; rfl
  have hch := hashWithInit_of_chain (h0 := Blake2bDomain.whirAbsorb.initState)
    (acc := pushWords64 ws) (q := 1) (finalBlk := blk1)
    (by rw [hsz]; decide) (fun h => by omega) (fun _ => by rw [hsz]) (fun h => by omega) (fun _ => hb1.symm)
  rw [hsz] at hch
  have h128 : (0 : UInt64) + 128 = 128 := rfl
  have h0c : (if (128 : UInt64) < 0 then (0 : UInt64) + 1 else 0) = 0 := rfl
  have h136 : (136 : Nat).toUInt64 = 136 := rfl
  simp only [Nat.one_ne_zero, ↓reduceIte] at hch
  dsimp only [Blake2b.chainBlocks, Blake2b.addCounter] at hch
  rw [h128, h0c, h136, hb0] at hch
  exact hch

theorem chFlush_two_hash_eq (r : UInt64) (st d0 d1 : Digest64) :
    let blk0 : Blake2b.Block :=
      ⟨r, st.w0, st.w1, st.w2, st.w3, st.w4, st.w5, st.w6, st.w7,
       d0.w0, d0.w1, d0.w2, d0.w3, d0.w4, d0.w5, d0.w6⟩
    let blk1 : Blake2b.Block :=
      ⟨d0.w7, d1.w0, d1.w1, d1.w2, d1.w3, d1.w4, d1.w5, d1.w6, d1.w7,
       0, 0, 0, 0, 0, 0, 0⟩
    Blake2b.compress
      (Blake2b.compress (blake2bDomainH0 1) blk0 128 0 false) blk1 200 0 true =
      Blake2bDomain.whirAbsorb.hashBytes
        (pushDigest64 (pushU64LE ByteArray.empty r) st ++
         (ByteArray.empty ++ pushDigest64 ByteArray.empty d0 ++ pushDigest64 ByteArray.empty d1)) := by
  intro blk0 blk1
  have hdom : blake2bDomainH0 1 = Blake2bDomain.whirAbsorb.initState := rfl
  set ws : List UInt64 :=
    [r, st.w0, st.w1, st.w2, st.w3, st.w4, st.w5, st.w6, st.w7,
     d0.w0, d0.w1, d0.w2, d0.w3, d0.w4, d0.w5, d0.w6, d0.w7,
     d1.w0, d1.w1, d1.w2, d1.w3, d1.w4, d1.w5, d1.w6, d1.w7]
  have hmsg : pushDigest64 (pushU64LE ByteArray.empty r) st ++
      (ByteArray.empty ++ pushDigest64 ByteArray.empty d0 ++ pushDigest64 ByteArray.empty d1) =
      pushWords64 ws := by
    rw [byteArray_empty_append, pushDigest64_eq_append, pushU64LE_eq_pushWord64,
      pushDigest64_eq_pushWords64, pushDigest64_eq_pushWords64,
      show LittleEndian.pushWord64 ByteArray.empty r = pushWords64 [r] from rfl,
      ← pushWords64_append, ← pushWords64_append, ← pushWords64_append]; rfl
  rw [hdom, hmsg]
  have hsz : (pushWords64 ws).size = 200 := by rw [pushWords64_size]; rfl
  have hb0 : Blake2b.bytesBlock (pushWords64 ws) (128 * 0) = blk0 := by
    rw [bytesBlock_pushWords64]; rfl
  have hb1 : Blake2b.bytesBlock (pushWords64 ws) (128 * 1) = blk1 := by
    rw [bytesBlock_pushWords64]; rfl
  have hch := hashWithInit_of_chain (h0 := Blake2bDomain.whirAbsorb.initState)
    (acc := pushWords64 ws) (q := 1) (finalBlk := blk1)
    (by rw [hsz]; decide) (fun h => by omega) (fun _ => by rw [hsz]) (fun h => by omega) (fun _ => hb1.symm)
  rw [hsz] at hch
  have h128 : (0 : UInt64) + 128 = 128 := rfl
  have h0c : (if (128 : UInt64) < 0 then (0 : UInt64) + 1 else 0) = 0 := rfl
  have h200 : (200 : Nat).toUInt64 = 200 := rfl
  simp only [Nat.one_ne_zero, ↓reduceIte] at hch
  dsimp only [Blake2b.chainBlocks, Blake2b.addCounter] at hch
  rw [h128, h0c, h200, hb0] at hch
  exact hch

theorem chSqueeze_hash_eq (r : UInt64) (st : Digest64) (ctr : UInt64) :
    let blk : Blake2b.Block :=
      ⟨r, st.w0, st.w1, st.w2, st.w3, st.w4, st.w5, st.w6, st.w7, ctr, 0, 0, 0, 0, 0, 0⟩
    Blake2b.compress (blake2bDomainH0 2) blk 80 0 true =
      Blake2bDomain.whirSqueeze.hashBytes
        (pushU64LE (pushDigest64 (pushU64LE ByteArray.empty r) st) ctr) := by
  intro blk
  have hdom : blake2bDomainH0 2 = Blake2bDomain.whirSqueeze.initState := rfl
  set ws : List UInt64 := [r, st.w0, st.w1, st.w2, st.w3, st.w4, st.w5, st.w6, st.w7, ctr]
  have hmsg : pushU64LE (pushDigest64 (pushU64LE ByteArray.empty r) st) ctr = pushWords64 ws := by
    rw [pushU64LE_eq_pushWord64, pushWord64_eq_append, pushDigest64_eq_append, pushU64LE_eq_pushWord64,
      show LittleEndian.pushWord64 ByteArray.empty r = pushWords64 [r] from rfl,
      show LittleEndian.pushWord64 ByteArray.empty ctr = pushWords64 [ctr] from rfl,
      ← pushWords64_append, ← pushWords64_append]; rfl
  rw [hdom, hmsg]
  have hsz : (pushWords64 ws).size = 80 := by rw [pushWords64_size]; rfl
  have hb0 : Blake2b.bytesBlock (pushWords64 ws) (128 * 0) = blk := by
    rw [bytesBlock_pushWords64]; rfl
  have hch := hashWithInit_of_chain (h0 := Blake2bDomain.whirSqueeze.initState)
    (acc := pushWords64 ws) (q := 0) (finalBlk := blk)
    (by rw [hsz]; decide) (fun h => by omega) (fun _ => by rw [hsz]) (fun h => by omega) (fun _ => hb0.symm)
  rw [hsz] at hch
  have h80 : (80 : Nat).toUInt64 = 80 := rfl
  simp only [↓reduceIte] at hch
  rw [h80] at hch
  dsimp only [Blake2bDomain.hashBytes]
  exact hch

theorem chFlushWith_observe_one (H : WhirHashOracle) (chBase : V7Challenger) (d0 : Digest64)
    (habs : chBase.absorbDomain = .whirAbsorb) (hp0 : chBase.pending = ByteArray.empty) :
    chFlushWith H (chBase.observeDigest64 d0) =
      { chBase with
        state := H.hashBytes .whirAbsorb
          (pushDigest64 (pushU64LE ByteArray.empty (chBase.round + 1)) chBase.state ++
           pushDigest64 ByteArray.empty d0)
        round := chBase.round + 1
        pending := ByteArray.empty
        squeezeCtr := 0
        outWords := #[]
        outPos := 8 } := by
  unfold V7Challenger.observeDigest64 V7Challenger.observeBytes chFlushWith
  dsimp only
  rw [hp0, byteArray_empty_append]
  have hsz : (pushDigest64 ByteArray.empty d0).size = 64 := by rw [pushDigest64_size]; rfl
  rw [hsz, show (64 == 0) = false from rfl, habs]
  rfl

theorem chFlushWith_observe_two (H : WhirHashOracle) (chBase : V7Challenger) (d0 d1 : Digest64)
    (habs : chBase.absorbDomain = .whirAbsorb) (hp0 : chBase.pending = ByteArray.empty) :
    chFlushWith H ((chBase.observeDigest64 d0).observeDigest64 d1) =
      { chBase with
        state := H.hashBytes .whirAbsorb
          (pushDigest64 (pushU64LE ByteArray.empty (chBase.round + 1)) chBase.state ++
           (ByteArray.empty ++ pushDigest64 ByteArray.empty d0 ++ pushDigest64 ByteArray.empty d1))
        round := chBase.round + 1
        pending := ByteArray.empty
        squeezeCtr := 0
        outWords := #[]
        outPos := 8 } := by
  have hsz128 : ((ByteArray.empty ++ pushDigest64 ByteArray.empty d0) ++
      pushDigest64 ByteArray.empty d1).size = 128 := by
    rw [ByteArray.size_append, ByteArray.size_append, ByteArray.size_empty,
      pushDigest64_size, pushDigest64_size]; rfl
  unfold V7Challenger.observeDigest64 V7Challenger.observeBytes chFlushWith
  dsimp only
  rw [hp0, hsz128, show (128 == 0) = false from rfl, habs]
  rfl

/-! ## 3. Core Challenger Subroutines (`chInitH`, `chObsW8`, `chFlushRaw`, `chFlush`, `chRefillRaw`) -/

section CoreChSubs

variable {table : Array PhaseEntry} {pubIo : PubIoMap} {memSize : Nat} {tape : FsmTape}

/-- Generic 4-instruction copy loop (`opMLoadE src 1 0; opMStoreE dst 1 0; addA0 1; brEqElse n exit loop`),
shared by `chInitH`, `chFlushRaw`, and `chRefillRaw`. -/
theorem elim_copyLoop4 {baseLoop exitPc src dst n fuel : Nat} {s : FsmState}
    (h0 : table[baseLoop]? = some (PhaseEntry.ofNat opMLoadE src 1 0 (baseLoop + 1)))
    (h1 : table[baseLoop + 1]? = some (PhaseEntry.ofNat opMStoreE dst 1 0 (baseLoop + 2)))
    (h2 : table[baseLoop + 2]? = some (PhaseEntry.ofNat opMRegLin regA0 0 1 (baseLoop + 3)))
    (h3 : table[baseLoop + 3]? = some (PhaseEntry.ofNat opMBrEq 0 n exitPc baseLoop))
    (hn : 0 < n) (hn_lt : n < Goldilocks.order)
    (hsrc : src + n < Goldilocks.order) (hdst : dst + n < Goldilocks.order)
    (hdisj : ∀ i < n, ∀ j < n, dst + i ≠ src + j)
    (hexit : exitPc < Goldilocks.order)
    (hst : s.st = baseLoop) (ha0 : s.a0 = Goldilocks.ofNat 0)
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true) :
    ∃ f' s', f' < fuel ∧ s.step < s'.step ∧ s'.st = exitPc ∧
      (∀ i < n, s'.mem (dst + i) = s.mem (src + i)) ∧
      MemKept s.mem s'.mem (fun a => ¬(dst ≤ a ∧ a < dst + n)) ∧
      runWhirVerFsmFuel table pubIo memSize tape f' s' = some true := by
  have hgo : ∀ (rem : Nat) (hrem : rem ≤ n) (hpos : rem > 0) {f : Nat} {st0 : FsmState},
      st0.st = baseLoop →
      st0.a0 = Goldilocks.ofNat (n - rem) →
      runWhirVerFsmFuel table pubIo memSize tape f st0 = some true →
      ∃ f' s', f' < f ∧ st0.step < s'.step ∧ s'.st = exitPc ∧
        (∀ i, n - rem ≤ i → i < n → s'.mem (dst + i) = st0.mem (src + i)) ∧
        MemKept st0.mem s'.mem (fun a => ¬(dst + (n - rem) ≤ a ∧ a < dst + n)) ∧
        runWhirVerFsmFuel table pubIo memSize tape f' s' = some true := by
    intro rem
    induction rem with
    | zero => intro _ hpos; omega
    | succ r ih =>
      intro hrle _ f st0 hst0 ha0' hr
      set k0 : Nat := n - (r + 1)
      have ha0_n : st0.a0.toNat = k0 := by rw [ha0', gl_toNat_ofNat_lt (by omega)]
      obtain ⟨_, f1, hf1, hr1⟩ := elim_loadE_idx (by rw [hst0]; exact h0) (by rw [ha0_n]; omega) hr
      obtain ⟨_, f2, hf2, hr2⟩ := elim_storeE_idx h1 (by dsimp only; rw [ha0_n]; omega) hr1
      dsimp only at hr2
      obtain ⟨f3, hf3, hr3⟩ := elim_addA0 h2 hr2
      dsimp only at hr3
      rw [ha0_n] at hr3
      cases r with
      | zero =>
        obtain ⟨f4, hf4, hr4⟩ := elim_brEq_taken h3 hexit
          (by dsimp only; rw [ha0', gl_ofNat_add, show k0 + 1 = n by omega]) hr3
        dsimp only at hr4
        refine ⟨f4, _, by omega, ?_, rfl, ?_, ?_, hr4⟩
        · dsimp only; omega
        · intro i hi1 hi2
          have hieq : i = k0 := by omega
          subst hieq; dsimp only; rw [mw_eq]
        · intro a ha; dsimp only; rw [mw_ne (by omega)]
      | succ r' =>
        obtain ⟨f4, hf4, hr4⟩ := elim_brEq_notTaken h3 hexit
          (by dsimp only; rw [ha0', gl_ofNat_add]
              exact gl_ofNat_ne_of_ne (by omega) hn_lt (by omega)) hr3
        dsimp only at hr4
        obtain ⟨fF, sF, hfF, hstepF, hstF, hmemF, hkeptF, hrF⟩ :=
          ih (by omega) (by omega) rfl
            (by dsimp only; rw [ha0', gl_ofNat_add, show k0 + 1 = n - (r' + 1) by omega]) hr4
        refine ⟨fF, sF, by omega, by dsimp only at hstepF; omega, hstF, ?_, ?_, hrF⟩
        · intro i hi1 hi2
          by_cases hieq : i = k0
          · rw [hieq, hkeptF _ (by omega)]; dsimp only; rw [mw_eq]
          · rw [hmemF i (by omega) hi2]; dsimp only
            rw [mw_ne (Ne.symm (hdisj k0 (by omega) i hi2))]
        · intro a ha; rw [hkeptF a (by omega)]; dsimp only; rw [mw_ne (by omega)]
  obtain ⟨f', s', hf', hstep', hst', hmem', hkept', hr'⟩ :=
    hgo n (le_refl _) hn hst (by rw [Nat.sub_self]; exact ha0) hrun
  exact ⟨f', s', hf', hstep', hst', fun i hi => hmem' i (by omega) hi,
    fun a ha => hkept' a (by rw [Nat.sub_self, Nat.add_zero]; exact ha), hr'⟩

/-- `sub_ch_init_h`: initializes `V7Challenger` from handle `arg0 = hSeed`, establishing
`ChMemInv (chInitWith blake2bWhirOracle (pushDigest64 ByteArray.empty (tape.b2Table hSeed)) .whirAbsorb .whirSqueeze) .empty s'`. -/
theorem sub_chInitH_spec {pcs : SubPc} {fuel retSt hSeed : Nat} {s : FsmState}
    (hsub : PhaseSlice table pcs.chInitH (emitSubChInitH pcs))
    (hunp : PhaseSlice table pcs.b2UnpackRaw (emitSubB2UnpackRaw pcs))
    (hz08 : PhaseSlice table pcs.zeroB2_0To8 (emitZeroB2_0To8 pcs))
    (hz1 : PhaseSlice table pcs.zeroB2From1 (emitZeroB2From1 pcs))
    (hpack : PhaseSlice table pcs.b2PackW16 (emitSubB2PackW16 pcs))
    (hst : s.st = pcs.chInitH)
    (hx2 : s.mem H4MemLayout.constExtX2 = constExtX2Val)
    (hnext : B2NextHOk s)
    (harg0 : (s.mem H4MemLayout.arg0).c0 = Goldilocks.ofNat hSeed)
    (hseed_lt : hSeed < Goldilocks.order)
    (hra : (s.mem H4MemLayout.raL0).c0 = Goldilocks.ofNat retSt)
    (hret : retSt < Goldilocks.order)
    (hpcs : pcs.chInitH + 39 < Goldilocks.order)
    (hpcsU : pcs.b2UnpackRaw + 24 < Goldilocks.order)
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true) :
    let seedD := tape.b2Table hSeed
    let ch0 := chInitWith blake2bWhirOracle (pushDigest64 ByteArray.empty seedD) .whirAbsorb .whirSqueeze
    ∃ f' s', f' < fuel ∧ s.step < s'.step ∧ s'.st = retSt ∧
      ChMemInv ch0 .empty s' ∧
      B2NextHOk s' ∧
      MemKept s.mem s'.mem (fun a => ChUnchanged a ∧ a ≠ H4MemLayout.raL2 ∧
        a ≠ H4MemLayout.subI2 ∧ a ≠ H4MemLayout.subT0 ∧ a ≠ H4MemLayout.subT1 ∧
        a ≠ H4MemLayout.subT2 ∧ a ≠ H4MemLayout.tmpSt) ∧
      runWhirVerFsmFuel table pubIo memSize tape f' s' = some true := by
  intro seedD ch0
  -- `b+0..3`: unpack `hSeed` into `tmpDigW`
  obtain ⟨_, f1, hf1, hr1⟩ := elim_loadA0_abs (by rw [hst]; ps_at hsub, 0) (gl_lt_order_of_le_65536 (by decide)) hrun
  obtain ⟨_, f2, hf2, hr2⟩ := elim_storeA0_abs (by ps_at hsub, 1) (gl_lt_order_of_le_65536 (by decide)) hr1
  dsimp only at hr2
  obtain ⟨_, f3, hf3, hr3⟩ := elim_storeImm_abs (by ps_at hsub, 2) (gl_lt_order_of_le_65536 (by decide)) hr2
  dsimp only at hr3
  obtain ⟨_, f4, hf4, hr4⟩ := elim_storeImm_abs (by ps_at hsub, 3) (gl_lt_order_of_le_65536 (by decide)) hr3
  dsimp only at hr4
  obtain ⟨f5, s5, hf5, hstep5, hst5, hdig5, hkept5, hr5⟩ :=
    sub_b2UnpackRaw_spec (hId := hSeed) (dst := H4MemLayout.tmpDigW) hunp rfl
      (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), hx2])
      (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_eq]; dsimp only [GoldilocksExt5.embed]
          rw [harg0, show Goldilocks.ofNat 0 = Goldilocks.zero from rfl, gl_add_zero])
      hseed_lt (by dsimp only; rw [mw_ne (by decide), mw_eq]; rfl) (by decide)
      (fun k hk => by unfold H4MemLayout.tmpDigW H4MemLayout.constExtX2 H4MemLayout.raL2 H4MemLayout.subI2
                        H4MemLayout.subT0 H4MemLayout.subT1 H4MemLayout.subT2 H4MemLayout.tmpSt; omega)
      (by dsimp only; rw [mw_eq]; rfl) (by omega) hpcsU hr4
  -- `b+4`: call `zeroB2_0To8`
  obtain ⟨_, f6, hf6, hr6⟩ := elim_storeImm_abs (by rw [hst5]; ps_at hsub, 4) (gl_lt_order_of_le_65536 (by decide)) hr5
  obtain ⟨f7, s7, hf7, hstep7, hst7, hz7, hkept7, hr7⟩ :=
    sub_zeroB2_0To8_at (off := 0) hz08 (by decide) (by dsimp only; rw [Nat.add_zero])
      (by dsimp only; rw [mw_eq]; rfl) (by omega) hr6
  -- `b+5..9`: copy `tmpDigW[0..6]` to `b2BlkW[9..15]`
  obtain ⟨f8, hf8, hr8⟩ := elim_setA0 (by rw [hst7]; ps_at hsub, 5) hr7
  obtain ⟨f9, s9, hf9, hstep9, hst9, hcp9, hkept9, hr9⟩ :=
    elim_copyLoop4 (baseLoop := pcs.chInitH + 6) (exitPc := pcs.chInitH + 10)
      (src := H4MemLayout.tmpDigW) (dst := H4MemLayout.b2BlkW + 9) (n := 7)
      (by ps_at hsub, 6) (by ps_at hsub, 7) (by ps_at hsub, 8) (by ps_at hsub, 9)
      (by decide) (by decide) (by decide) (by decide)
      (fun i hi j hj => by unfold H4MemLayout.b2BlkW H4MemLayout.tmpDigW; omega)
      (by omega) rfl rfl hr8
  have hkeep9 : ∀ a, a ≠ H4MemLayout.raL2 → a ≠ H4MemLayout.subI2 → a ≠ H4MemLayout.subT0 →
      a ≠ H4MemLayout.subT1 → a ≠ H4MemLayout.subT2 → a ≠ H4MemLayout.tmpSt →
      ¬(H4MemLayout.tmpDigW ≤ a ∧ a < H4MemLayout.tmpDigW + 8) →
      ¬(H4MemLayout.b2BlkW ≤ a ∧ a < H4MemLayout.b2BlkW + 16) → s9.mem a = s.mem a := by
    intro a h1 h2 h3 h4 h5 h6 h7 h8
    rw [hkept9 a (by omega)]; dsimp only
    rw [hkept7 a (by omega)]; dsimp only
    rw [mw_ne h1, hkept5 a ⟨h2, h6, h3, h7⟩]; dsimp only
    rw [mw_ne h1, mw_ne h5, mw_ne h4]
  have htmp9 : MemHasDigestW8 s9.mem H4MemLayout.tmpDigW seedD := fun i hi => by
    rw [hkept9 _ (by unfold H4MemLayout.tmpDigW H4MemLayout.b2BlkW; omega)]; dsimp only
    rw [hkept7 _ (by unfold H4MemLayout.tmpDigW H4MemLayout.b2BlkW; omega)]; dsimp only
    rw [mw_ne (by unfold H4MemLayout.tmpDigW H4MemLayout.raL2; omega), hdig5 i hi]
  -- `b+10`: pack block 0
  set blk0 : Blake2b.Block :=
    ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, seedD.w0, seedD.w1, seedD.w2, seedD.w3, seedD.w4, seedD.w5, seedD.w6⟩
  have hblk0 : MemHasBlockW16 s9.mem H4MemLayout.b2BlkW blk0 := by
    intro i hi
    by_cases hlt9 : i < 9
    · rw [hkept9 _ (by omega)]; dsimp only
      rw [hz7 i (by omega) (by omega)]
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact show GoldilocksExt5.zero = ext5OfU64W 0 by decide
    · have hj : i - 9 < 7 := by omega
      rw [show H4MemLayout.b2BlkW + i = H4MemLayout.b2BlkW + 9 + (i - 9) by omega, hcp9 (i - 9) hj]
      dsimp only
      rw [hkept7 _ (by unfold H4MemLayout.tmpDigW H4MemLayout.b2BlkW; omega)]; dsimp only
      rw [mw_ne (by unfold H4MemLayout.tmpDigW H4MemLayout.raL2; omega), hdig5 (i - 9) (by omega)]
      have : i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  obtain ⟨_, f10, hf10, hr10⟩ := elim_storeImm_abs (by rw [hst9]; ps_at hsub, 10) (gl_lt_order_of_le_65536 (by decide)) hr9
  obtain ⟨h0, f11, s11, hf11, hstep11, hst11, h0_lt, hhcur11, hnext11, hpk11, hkept11, hr11⟩ :=
    sub_b2PackW16_spec (blk := blk0) hpack rfl
      (by dsimp only; rw [mw_ne (by decide), hkeep9 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by unfold H4MemLayout.constExtX2 H4MemLayout.tmpDigW; omega) (by unfold H4MemLayout.constExtX2 H4MemLayout.b2BlkW; omega), hx2])
      (b2NextHOk_preserved hnext (by dsimp only at hstep5 hstep7 hstep9 ⊢; omega)
        (by dsimp only; rw [mw_ne (by decide), hkeep9 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
              (by unfold H4MemLayout.b2NextH H4MemLayout.tmpDigW; omega) (by unfold H4MemLayout.b2NextH H4MemLayout.b2BlkW; omega)]))
      (fun i hi => by dsimp only; rw [mw_ne (by unfold H4MemLayout.b2BlkW H4MemLayout.raL2; omega), hblk0 i hi])
      (by dsimp only; rw [mw_eq]; rfl) (by omega) hr10
  -- `b+11..15`: `b2Call(tLo=128, domId=1, f0=0, isFirst=1)`
  obtain ⟨f12, hf12, hr12⟩ := elim_setA0 (by rw [hst11]; ps_at hsub, 11) hr11
  obtain ⟨f13, hf13, hr13⟩ := elim_movA1 (by ps_at hsub, 12) hr12
  dsimp only at hr13
  obtain ⟨f14, hf14, hr14⟩ := elim_setA0 (by ps_at hsub, 13) hr13
  dsimp only at hr14
  obtain ⟨f15, hf15, hr15⟩ := elim_setE0 (by ps_at hsub, 14) hr14
  dsimp only at hr15
  obtain ⟨_, f16, hf16, hr16⟩ := elim_loadA0_abs (by ps_at hsub, 15) (gl_lt_order_of_le_65536 (by decide)) hr15
  dsimp only at hr16
  obtain ⟨_, _, hb2_0, f17, hf17, hr17⟩ := elim_b2Call (by ps_at hsub, 16) (by decide) (by decide) hr16
  dsimp only at hb2_0 hr17
  rw [hhcur11] at hb2_0; dsimp only [GoldilocksExt5.embed] at hb2_0
  rw [gl_toNat_ofNat_lt (by unfold Goldilocks.order; omega), hpk11,
    gl_toNat_ofNat_lt (by decide), gl_toNat_ofNat_lt (by decide)] at hb2_0
  simp only [beq_self_eq_true, show (0 == 1) = false from rfl, ↓reduceIte] at hb2_0
  -- `b+17..22`: `b2HPrev := b2HCur`, `b2BlkW[0] := tmpDigW[7]`, `zeroB2From1`, `b2PackW16`
  obtain ⟨_, f18, hf18, hr18⟩ := elim_loadE_abs (by ps_at hsub, 17) (gl_lt_order_of_le_65536 (by decide)) hr17
  dsimp only at hr18
  obtain ⟨_, f19, hf19, hr19⟩ := elim_storeE_abs (by ps_at hsub, 18) (gl_lt_order_of_le_65536 (by decide)) hr18
  dsimp only at hr19
  obtain ⟨_, f20, hf20, hr20⟩ := elim_loadE_abs (by ps_at hsub, 19) (gl_lt_order_of_le_65536 (by decide)) hr19
  dsimp only at hr20
  obtain ⟨_, f21, hf21, hr21⟩ := elim_storeE_abs (by ps_at hsub, 20) (gl_lt_order_of_le_65536 (by decide)) hr20
  dsimp only at hr21
  obtain ⟨_, f22, hf22, hr22⟩ := elim_storeImm_abs (by ps_at hsub, 21) (gl_lt_order_of_le_65536 (by decide)) hr21
  dsimp only at hr22
  obtain ⟨f23, s23, hf23, hstep23, hst23, hz23, hkept23, hr23⟩ :=
    sub_zeroB2From1_at (off := 0) hz1 (by decide) (by dsimp only; rw [Nat.add_zero])
      (by dsimp only; rw [mw_eq]; rfl) (by omega) hr22
  set blk1 : Blake2b.Block := ⟨seedD.w7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
  have hblk1 : MemHasBlockW16 s23.mem H4MemLayout.b2BlkW blk1 := by
    intro i hi
    by_cases hi0 : i = 0
    · subst hi0
      rw [Nat.add_zero, hkept23 _ (by unfold H4MemLayout.b2BlkW; omega)]; dsimp only
      rw [mw_ne (by decide), mw_eq, mw_ne (by decide),
        hkept11 _ ⟨by decide, by decide⟩]; dsimp only
      rw [mw_ne (by decide), htmp9 7 (by decide)]; rfl
    · rw [hz23 i (by omega) (by omega)]
      have : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
             i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact show GoldilocksExt5.zero = ext5OfU64W 0 by decide
  obtain ⟨_, f24, hf24, hr24⟩ := elim_storeImm_abs (by rw [hst23]; ps_at hsub, 22) (gl_lt_order_of_le_65536 (by decide)) hr23
  obtain ⟨h1, f25, s25, hf25, hstep25, hst25, h1_lt, hhcur25, hnext25, hpk25, hkept25, hr25⟩ :=
    sub_b2PackW16_spec (blk := blk1) hpack rfl
      (by dsimp only; rw [mw_ne (by decide), hkept23 _ (by unfold H4MemLayout.constExtX2 H4MemLayout.b2BlkW; omega)]; dsimp only
          rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), hkept11 _ ⟨by decide, by decide⟩]; dsimp only
          rw [mw_ne (by decide), hkeep9 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by unfold H4MemLayout.constExtX2 H4MemLayout.tmpDigW; omega) (by unfold H4MemLayout.constExtX2 H4MemLayout.b2BlkW; omega), hx2])
      (b2NextHOk_preserved hnext11 (by dsimp only at hstep23 ⊢; omega)
        (by dsimp only; rw [mw_ne (by decide), hkept23 _ (by unfold H4MemLayout.b2NextH H4MemLayout.b2BlkW; omega)]; dsimp only
            rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide)]))
      (fun i hi => by dsimp only; rw [mw_ne (by unfold H4MemLayout.b2BlkW H4MemLayout.raL2; omega), hblk1 i hi])
      (by dsimp only; rw [mw_eq]; rfl) (by omega) hr24
  -- `b+23..27`: `b2Call(tLo=136, prev=b2HPrev=h0, f0=1, isFirst=0)`
  obtain ⟨f26, hf26, hr26⟩ := elim_setA0 (by rw [hst25]; ps_at hsub, 23) hr25
  obtain ⟨f27, hf27, hr27⟩ := elim_movA1 (by ps_at hsub, 24) hr26
  dsimp only at hr27
  obtain ⟨_, f28, hf28, hr28⟩ := elim_loadE_abs (by ps_at hsub, 25) (gl_lt_order_of_le_65536 (by decide)) hr27
  dsimp only at hr28
  obtain ⟨_, f29, hf29, hr29⟩ := elim_loadA0_abs (by ps_at hsub, 26) (gl_lt_order_of_le_65536 (by decide)) hr28
  dsimp only at hr29
  obtain ⟨_, _, hb2_1, f30, hf30, hr30⟩ := elim_b2Call (by ps_at hsub, 27) (by decide) (by decide) hr29
  dsimp only at hb2_1 hr30
  have hprev25 : s25.mem H4MemLayout.b2HPrev = GoldilocksExt5.embed (Goldilocks.ofNat h0) := by
    rw [hkept25 _ ⟨by decide, by decide⟩]; dsimp only
    rw [mw_ne (by decide), hkept23 _ (by unfold H4MemLayout.b2HPrev H4MemLayout.b2BlkW; omega)]; dsimp only
    rw [mw_ne (by decide), mw_ne (by decide), mw_eq, hhcur11]
  rw [hhcur25, hprev25] at hb2_1; dsimp only [GoldilocksExt5.embed] at hb2_1
  rw [gl_toNat_ofNat_lt (by unfold Goldilocks.order; omega), hpk25,
    gl_toNat_ofNat_lt (n := 136) (by decide), gl_toNat_ofNat_lt (by unfold Goldilocks.order; omega)] at hb2_1
  simp only [show (0 == 1) = false from rfl, beq_self_eq_true] at hb2_1
  have hst0_eq : tape.b2Table h1 = ch0.state := by
    rw [hb2_1, hb2_0]; exact chInit_hash_eq seedD
  -- `b+28..38`: unpack `h1` to `chStateW`, zero counters, return
  obtain ⟨_, f31, hf31, hr31⟩ := elim_loadA0_abs (by ps_at hsub, 28) (gl_lt_order_of_le_65536 (by decide)) hr30
  dsimp only at hr31
  obtain ⟨_, f32, hf32, hr32⟩ := elim_storeA0_abs (by ps_at hsub, 29) (gl_lt_order_of_le_65536 (by decide)) hr31
  dsimp only at hr32
  obtain ⟨_, f33, hf33, hr33⟩ := elim_storeImm_abs (by ps_at hsub, 30) (gl_lt_order_of_le_65536 (by decide)) hr32
  dsimp only at hr33
  obtain ⟨_, f34, hf34, hr34⟩ := elim_storeImm_abs (by ps_at hsub, 31) (gl_lt_order_of_le_65536 (by decide)) hr33
  dsimp only at hr34
  obtain ⟨f35, s35, hf35, hstep35, hst35, hstW35, hkept35, hr35⟩ :=
    sub_b2UnpackRaw_spec (hId := h1) (dst := H4MemLayout.chStateW) hunp rfl
      (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide),
            hkept25 _ ⟨by decide, by decide⟩]; dsimp only
          rw [mw_ne (by decide), hkept23 _ (by unfold H4MemLayout.constExtX2 H4MemLayout.b2BlkW; omega)]; dsimp only
          rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), hkept11 _ ⟨by decide, by decide⟩]; dsimp only
          rw [mw_ne (by decide), hkeep9 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by unfold H4MemLayout.constExtX2 H4MemLayout.tmpDigW; omega) (by unfold H4MemLayout.constExtX2 H4MemLayout.b2BlkW; omega), hx2])
      (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_eq]; dsimp only [GoldilocksExt5.embed]
          rw [hhcur25]; dsimp only [GoldilocksExt5.embed]
          rw [show Goldilocks.ofNat 0 = Goldilocks.zero from rfl, gl_add_zero])
      (by unfold Goldilocks.order; omega)
      (by dsimp only; rw [mw_ne (by decide), mw_eq]; rfl) (by decide)
      (fun k hk => by unfold H4MemLayout.chStateW H4MemLayout.constExtX2 H4MemLayout.raL2 H4MemLayout.subI2
                        H4MemLayout.subT0 H4MemLayout.subT1 H4MemLayout.subT2 H4MemLayout.tmpSt; omega)
      (by dsimp only; rw [mw_eq]; rfl) (by omega) hpcsU hr34
  rw [hst0_eq] at hstW35
  obtain ⟨_, f36, hf36, hr36⟩ := elim_storeImm_abs (by rw [hst35]; ps_at hsub, 32) (gl_lt_order_of_le_65536 (by decide)) hr35
  obtain ⟨_, f37, hf37, hr37⟩ := elim_storeImm_abs (by ps_at hsub, 33) (gl_lt_order_of_le_65536 (by decide)) hr36
  dsimp only at hr37
  obtain ⟨_, f38, hf38, hr38⟩ := elim_storeImm_abs (by ps_at hsub, 34) (gl_lt_order_of_le_65536 (by decide)) hr37
  dsimp only at hr38
  obtain ⟨_, f39, hf39, hr39⟩ := elim_storeImm_abs (by ps_at hsub, 35) (gl_lt_order_of_le_65536 (by decide)) hr38
  dsimp only at hr39
  obtain ⟨_, f40, hf40, hr40⟩ := elim_storeImm_abs (by ps_at hsub, 36) (gl_lt_order_of_le_65536 (by decide)) hr39
  dsimp only at hr40
  obtain ⟨_, f41, hf41, hr41⟩ := elim_ret (by ps_at hsub, 37) (by ps_at hsub, 38)
    (gl_lt_order_of_le_65536 (by decide)) hr40
  dsimp only at hr41
  have hkeep35 : ∀ a, ChUnchanged a → a ≠ H4MemLayout.raL2 → a ≠ H4MemLayout.subI2 →
      a ≠ H4MemLayout.subT0 → a ≠ H4MemLayout.subT1 → a ≠ H4MemLayout.subT2 →
      a ≠ H4MemLayout.tmpSt → s35.mem a = s.mem a := by
    intro a hc h1 h2 h3 h4 h5 h6
    rw [hkept35 a ⟨h2, h6, h3, hc.2.2.2.2.2.2.2.1⟩]; dsimp only
    rw [mw_ne h1, mw_ne h5, mw_ne h4, hkept25 a ⟨hc.1.2.2.2.2.2.2.2.1, hc.1.1⟩]; dsimp only
    rw [mw_ne h1, hkept23 a (by intro h; exact hc.1.2.2.2.2.2.2.2.2.2 ⟨by omega, by omega⟩)]; dsimp only
    rw [mw_ne h1, mw_ne (by intro heq; subst heq; exact hc.1.2.2.2.2.2.2.2.2.2 ⟨by omega, by omega⟩),
      mw_ne hc.1.2.2.1, hkept11 a ⟨hc.1.2.2.2.2.2.2.2.1, hc.1.1⟩]; dsimp only
    rw [mw_ne h1, hkeep9 a h1 h2 h3 h4 h5 h6 hc.2.2.2.2.2.2.2.2.2.2.2 hc.1.2.2.2.2.2.2.2.2.2]
  refine ⟨f41, _, by omega, ?_, ?_, ?_, ?_, ?_, hr41⟩
  · dsimp only at hstep5 hstep7 hstep9 hstep11 hstep23 hstep25 hstep35 ⊢; omega
  · dsimp only
    rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_ne (by decide),
      hkeep35 _ (chUnchanged_lt_378 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hra, gl_toNat_ofNat_lt hret]
  · refine ⟨rfl, rfl, rfl,
      by dsimp only [ch0, chInitWith]; rw [show (0 : UInt64).toNat = 0 from rfl]; omega,
      by dsimp only [ch0, chInitWith]; rw [show (0 : UInt64).toNat = 0 from rfl]; omega,
      ?_, ?_, ?_, ?_, ?_⟩
    · intro i hi
      dsimp only
      rw [mw_ne (by unfold H4MemLayout.chStateW H4MemLayout.chPendCnt; omega),
        mw_ne (by unfold H4MemLayout.chStateW H4MemLayout.chOutHalf; omega),
        mw_ne (by unfold H4MemLayout.chStateW H4MemLayout.chOutPos; omega),
        mw_ne (by unfold H4MemLayout.chStateW H4MemLayout.chSqzCtr; omega),
        mw_ne (by unfold H4MemLayout.chStateW H4MemLayout.chRoundId; omega),
        hstW35 i hi]
    · dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_eq]; rfl
    · dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_eq]; rfl
    · dsimp only; rw [mw_eq]; rfl
    · exact Or.inl ⟨by dsimp only [ch0, chInitWith]; decide,
        by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_eq]; rfl,
        by dsimp only; rw [mw_ne (by decide), mw_eq]; rfl⟩
  · exact b2NextHOk_preserved hnext25 (by dsimp only at hstep35 ⊢; omega)
      (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_ne (by decide),
            hkept35 _ ⟨by decide, by decide, by decide, by unfold H4MemLayout.b2NextH H4MemLayout.chStateW; omega⟩]; dsimp only
          rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide)])
  · intro a ha
    dsimp only
    rw [mw_ne ha.1.2.2.2.2.2.1, mw_ne ha.1.2.2.2.2.2.2.1, mw_ne ha.1.2.2.2.2.1,
      mw_ne ha.1.2.2.2.1, mw_ne ha.1.2.2.1,
      hkeep35 a ha.1 ha.2.1 ha.2.2.1 ha.2.2.2.1 ha.2.2.2.2.1 ha.2.2.2.2.2.1 ha.2.2.2.2.2.2]

/-- `sub_ch_obs_w8`: appends raw 8-word digest at `arg0 = src` into `chPend0W`/`chPend1W`,
discarding buffered squeeze output. Halts via `failPc` if `pend = .two _ _`. -/
theorem sub_chObsW8_spec {pcs : SubPc} {fuel retSt src : Nat} {chBase : V7Challenger}
    {pend : ChPend} {ws : RawDig} {s : FsmState}
    (hsub : PhaseSlice table pcs.chObsW8 (emitSubChObsW8 pcs))
    (hcp : PhaseSlice table pcs.copyW8 (emitSubCopyW8 pcs))
    (hfail : IsFailTrap table pcs.failPc)
    (hst : s.st = pcs.chObsW8)
    (hch : ChMemInv chBase pend s)
    (harg0 : (s.mem H4MemLayout.arg0).c0 = Goldilocks.ofNat src)
    (hsrc_lt : src + 8 < Goldilocks.order)
    (hsrc : MemHasRawW8 s.mem src ws)
    (hdisj : ∀ k < 8, src + k ≠ H4MemLayout.chOutPos ∧ src + k ≠ H4MemLayout.chOutHalf ∧
      src + k ≠ H4MemLayout.chPendCnt ∧ src + k ≠ H4MemLayout.arg0 ∧
      src + k ≠ H4MemLayout.arg1 ∧ src + k ≠ H4MemLayout.subI0 ∧
      src + k ≠ H4MemLayout.raL0 ∧
      ¬(H4MemLayout.chPend0W ≤ src + k ∧ src + k < H4MemLayout.chPend0W + 8) ∧
      ¬(H4MemLayout.chPend1W ≤ src + k ∧ src + k < H4MemLayout.chPend1W + 8))
    (hra : (s.mem H4MemLayout.raL0).c0 = Goldilocks.ofNat retSt)
    (hret : retSt < Goldilocks.order)
    (hpcs : pcs.chObsW8 + 9 < Goldilocks.order)
    (_hfail_lt : pcs.failPc < Goldilocks.order)
    (hpcsCp : pcs.copyW8 + 14 < Goldilocks.order)
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true) :
    ∃ pend' f' s', f' < fuel ∧ s.step < s'.step ∧ s'.st = retSt ∧
      (match pend with
       | .empty => pend' = .one ws
       | .one ws0 => pend' = .two ws0 ws
       | .two _ _ => False) ∧
      ChMemInv chBase pend' s' ∧
      MemKept s.mem s'.mem (fun a => a ≠ H4MemLayout.chOutPos ∧ a ≠ H4MemLayout.chOutHalf ∧
        a ≠ H4MemLayout.chPendCnt ∧ a ≠ H4MemLayout.arg1 ∧ a ≠ H4MemLayout.subI0 ∧
        ¬(H4MemLayout.chPend0W ≤ a ∧ a < H4MemLayout.chPend0W + 8) ∧
        ¬(H4MemLayout.chPend1W ≤ a ∧ a < H4MemLayout.chPend1W + 8)) ∧
      runWhirVerFsmFuel table pubIo memSize tape f' s' = some true := by
  rcases hch with ⟨habs, hsqz, hp0, hrBd, hsBd, hstW, hrid, hctr, hpend⟩
  obtain ⟨_, f1, hf1, hr1⟩ := elim_storeImm_abs (by rw [hst]; ps_at hsub, 0) (gl_lt_order_of_le_65536 (by decide)) hrun
  obtain ⟨_, f2, hf2, hr2⟩ := elim_storeImm_abs (by ps_at hsub, 1) (gl_lt_order_of_le_65536 (by decide)) hr1
  dsimp only at hr2
  obtain ⟨_, f3, hf3, hr3⟩ := elim_loadA0_abs (by ps_at hsub, 2) (gl_lt_order_of_le_65536 (by decide)) hr2
  dsimp only at hr3
  cases pend with
  | empty =>
    obtain ⟨f4, hf4, hr4⟩ := elim_brEq_taken (by ps_at hsub, 3) (by omega)
      (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), hpend.1]) hr3
    dsimp only at hr4
    obtain ⟨_, f5, hf5, hr5⟩ := elim_storeImm_abs (by ps_at hsub, 5) (gl_lt_order_of_le_65536 (by decide)) hr4
    dsimp only at hr5
    obtain ⟨_, f6, hf6, hr6⟩ := elim_storeImm_abs (by ps_at hsub, 6) (gl_lt_order_of_le_65536 (by decide)) hr5
    dsimp only at hr6
    obtain ⟨f7, s7, hf7, hstep7, hst7, hcp7, hkept7, hr7⟩ :=
      sub_copyW8_spec (src := src) (dst := H4MemLayout.chPend0W) hcp rfl
        (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), harg0])
        (by dsimp only; rw [mw_eq]; rfl) hsrc_lt (by decide)
        (fun k hk => by unfold H4MemLayout.chPend0W H4MemLayout.raL0 H4MemLayout.arg0 H4MemLayout.arg1 H4MemLayout.subI0; omega)
        (fun k hk => (hdisj k hk).2.2.2.2.2.1)
        (fun i hi j hj => by have := (hdisj i hi).2.2.2.2.2.2.2.1; omega)
        (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), hra])
        hret hpcsCp hr6
    refine ⟨.one ws, f7, s7, by omega, by dsimp only at hstep7; omega, hst7, rfl, ?_, ?_, hr7⟩
    · refine ⟨habs, hsqz, hp0, by dsimp only at hstep7; omega, by dsimp only at hstep7; omega,
        fun i hi => by
          rw [hkept7 _ ⟨by unfold H4MemLayout.chStateW H4MemLayout.subI0; omega,
            by unfold H4MemLayout.chStateW H4MemLayout.chPend0W; omega⟩]; dsimp only
          rw [mw_ne (by unfold H4MemLayout.chStateW H4MemLayout.arg1; omega),
            mw_ne (by unfold H4MemLayout.chStateW H4MemLayout.chPendCnt; omega),
            mw_ne (by unfold H4MemLayout.chStateW H4MemLayout.chOutHalf; omega),
            mw_ne (by unfold H4MemLayout.chStateW H4MemLayout.chOutPos; omega), hstW i hi],
        by rw [hkept7 _ ⟨by decide, by unfold H4MemLayout.chRoundId H4MemLayout.chPend0W; omega⟩]; dsimp only
           rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), hrid],
        by rw [hkept7 _ ⟨by decide, by unfold H4MemLayout.chSqzCtr H4MemLayout.chPend0W; omega⟩]; dsimp only
           rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), hctr],
        by rw [hkept7 _ ⟨by decide, by unfold H4MemLayout.chPendCnt H4MemLayout.chPend0W; omega⟩]; dsimp only
           rw [mw_ne (by decide), mw_eq]; rfl,
        fun k => by
          rw [hcp7 k.val k.isLt]; dsimp only
          have hd := hdisj k.val k.isLt
          rw [mw_ne hd.2.2.2.2.1, mw_ne hd.2.2.1, mw_ne hd.2.1, mw_ne hd.1, hsrc k],
        by rw [hkept7 _ ⟨by decide, by unfold H4MemLayout.chOutPos H4MemLayout.chPend0W; omega⟩]; dsimp only
           rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_eq]; rfl,
        by rw [hkept7 _ ⟨by decide, by unfold H4MemLayout.chOutHalf H4MemLayout.chPend0W; omega⟩]; dsimp only
           rw [mw_ne (by decide), mw_ne (by decide), mw_eq]; rfl⟩
    · intro a ha
      rw [hkept7 a ⟨ha.2.2.2.2.1, ha.2.2.2.2.2.1⟩]; dsimp only
      rw [mw_ne ha.2.2.2.1, mw_ne ha.2.2.1, mw_ne ha.2.1, mw_ne ha.1]
  | one ws0 =>
    obtain ⟨f4, hf4, hr4⟩ := elim_brEq_notTaken (by ps_at hsub, 3) (by omega)
      (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), hpend.1]
          exact gl_ofNat_ne_of_ne (by decide) (by decide) (by decide)) hr3
    dsimp only at hr4
    obtain ⟨f5, hf5, hr5⟩ := elim_brEq_taken (by ps_at hsub, 4) (by omega)
      (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), hpend.1]) hr4
    dsimp only at hr5
    obtain ⟨_, f6, hf6, hr6⟩ := elim_storeImm_abs (by ps_at hsub, 7) (gl_lt_order_of_le_65536 (by decide)) hr5
    dsimp only at hr6
    obtain ⟨_, f7, hf7, hr7⟩ := elim_storeImm_abs (by ps_at hsub, 8) (gl_lt_order_of_le_65536 (by decide)) hr6
    dsimp only at hr7
    obtain ⟨f8, s8, hf8, hstep8, hst8, hcp8, hkept8, hr8⟩ :=
      sub_copyW8_spec (src := src) (dst := H4MemLayout.chPend1W) hcp rfl
        (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), harg0])
        (by dsimp only; rw [mw_eq]; rfl) hsrc_lt (by decide)
        (fun k hk => by unfold H4MemLayout.chPend1W H4MemLayout.raL0 H4MemLayout.arg0 H4MemLayout.arg1 H4MemLayout.subI0; omega)
        (fun k hk => (hdisj k hk).2.2.2.2.2.1)
        (fun i hi j hj => by have := (hdisj i hi).2.2.2.2.2.2.2.2; omega)
        (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), hra])
        hret hpcsCp hr7
    refine ⟨.two ws0 ws, f8, s8, by omega, by dsimp only at hstep8; omega, hst8, rfl, ?_, ?_, hr8⟩
    · refine ⟨habs, hsqz, hp0, by dsimp only at hstep8; omega, by dsimp only at hstep8; omega,
        fun i hi => by
          rw [hkept8 _ ⟨by unfold H4MemLayout.chStateW H4MemLayout.subI0; omega,
            by unfold H4MemLayout.chStateW H4MemLayout.chPend1W; omega⟩]; dsimp only
          rw [mw_ne (by unfold H4MemLayout.chStateW H4MemLayout.arg1; omega),
            mw_ne (by unfold H4MemLayout.chStateW H4MemLayout.chPendCnt; omega),
            mw_ne (by unfold H4MemLayout.chStateW H4MemLayout.chOutHalf; omega),
            mw_ne (by unfold H4MemLayout.chStateW H4MemLayout.chOutPos; omega), hstW i hi],
        by rw [hkept8 _ ⟨by decide, by unfold H4MemLayout.chRoundId H4MemLayout.chPend1W; omega⟩]; dsimp only
           rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), hrid],
        by rw [hkept8 _ ⟨by decide, by unfold H4MemLayout.chSqzCtr H4MemLayout.chPend1W; omega⟩]; dsimp only
           rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), hctr],
        by rw [hkept8 _ ⟨by decide, by unfold H4MemLayout.chPendCnt H4MemLayout.chPend1W; omega⟩]; dsimp only
           rw [mw_ne (by decide), mw_eq]; rfl,
        fun k => by
          rw [hkept8 _ ⟨by unfold H4MemLayout.chPend0W H4MemLayout.subI0; omega,
            by unfold H4MemLayout.chPend0W H4MemLayout.chPend1W; omega⟩]; dsimp only
          rw [mw_ne (by unfold H4MemLayout.chPend0W H4MemLayout.arg1; omega),
            mw_ne (by unfold H4MemLayout.chPend0W H4MemLayout.chPendCnt; omega),
            mw_ne (by unfold H4MemLayout.chPend0W H4MemLayout.chOutHalf; omega),
            mw_ne (by unfold H4MemLayout.chPend0W H4MemLayout.chOutPos; omega), hpend.2.1 k],
        fun k => by
          rw [hcp8 k.val k.isLt]; dsimp only
          have hd := hdisj k.val k.isLt
          rw [mw_ne hd.2.2.2.2.1, mw_ne hd.2.2.1, mw_ne hd.2.1, mw_ne hd.1, hsrc k],
        by rw [hkept8 _ ⟨by decide, by unfold H4MemLayout.chOutPos H4MemLayout.chPend1W; omega⟩]; dsimp only
           rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_eq]; rfl,
        by rw [hkept8 _ ⟨by decide, by unfold H4MemLayout.chOutHalf H4MemLayout.chPend1W; omega⟩]; dsimp only
           rw [mw_ne (by decide), mw_ne (by decide), mw_eq]; rfl⟩
    · intro a ha
      rw [hkept8 a ⟨ha.2.2.2.2.1, ha.2.2.2.2.2.2⟩]; dsimp only
      rw [mw_ne ha.2.2.2.1, mw_ne ha.2.2.1, mw_ne ha.2.1, mw_ne ha.1]
  | two ws0 ws1 =>
    obtain ⟨f4, hf4, hr4⟩ := elim_brEq_notTaken (by ps_at hsub, 3) (by omega)
      (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), hpend.1]
          exact gl_ofNat_ne_of_ne (by decide) (by decide) (by decide)) hr3
    dsimp only at hr4
    obtain ⟨f5, hf5, hr5⟩ := elim_brEq_notTaken (by ps_at hsub, 4) (by omega)
      (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), hpend.1]
          exact gl_ofNat_ne_of_ne (by decide) (by decide) (by decide)) hr4
    dsimp only at hr5
    exact absurd hr5 (fsmFailTrap_never_accepts hfail rfl)

/-- Helper for `sub_chFlushRaw_spec`: block-1 pack, compress (`f0 = 1`), unpack to `chStateW`,
reset `chPendCnt/chSqzCtr/chOutPos/chOutHalf`, and return via `raL1`. -/
private theorem sub_chFlushRaw_tail {pcs : SubPc} {fuel retSt h0 tLo : Nat}
    {chBase : V7Challenger} {dNext : Digest64} {ws1 : Nat → Goldilocks × Goldilocks} {s0 s : FsmState}
    (hsub : PhaseSlice table pcs.chFlushRaw (emitSubChFlushRaw pcs))
    (hpack : PhaseSlice table pcs.b2PackW16 (emitSubB2PackW16 pcs))
    (hunp : PhaseSlice table pcs.b2UnpackRaw (emitSubB2UnpackRaw pcs))
    (hst : s.st = pcs.chFlushRaw + 38)
    (hstep0 : s0.step < s.step)
    (hx2 : s.mem H4MemLayout.constExtX2 = constExtX2Val)
    (hnext : B2NextHOk s)
    (habs : chBase.absorbDomain = .whirAbsorb)
    (hsqz : chBase.squeezeDomain = .whirSqueeze)
    (hrBd : (chBase.round + 1).toNat + (2 ^ 24 - s.step) < 2 ^ 32)
    (hrid : s.mem H4MemLayout.chRoundId = GoldilocksExt5.embed (Goldilocks.ofNat (chBase.round + 1).toNat))
    (hprev : s.mem H4MemLayout.b2HPrev = GoldilocksExt5.embed (Goldilocks.ofNat h0))
    (hh0_lt : h0 < Goldilocks.order)
    (htlo : (s.mem H4MemLayout.subT1).c0 = Goldilocks.ofNat tLo) (htlo_lt : tLo < 2 ^ 32)
    (hws : ∀ i < 16, s.mem (H4MemLayout.b2BlkW + i) =
      ⟨(ws1 i).1, (ws1 i).2, Goldilocks.zero, Goldilocks.zero, Goldilocks.zero⟩)
    (hhash : ∀ blk1 : Blake2b.Block,
      (∀ i < 16, (ws1 i).1.toNat < 2 ^ 32 ∧ (ws1 i).2.toNat < 2 ^ 32 ∧
        blockWord blk1 i = u64OfU32Pair (ws1 i).1.toNat (ws1 i).2.toNat) →
      Blake2b.compress (tape.b2Table h0) blk1 tLo.toUInt64 0 true = dNext)
    (hra : (s.mem H4MemLayout.raL1).c0 = Goldilocks.ofNat retSt)
    (hret : retSt < Goldilocks.order)
    (hpcs : pcs.chFlushRaw + 54 < Goldilocks.order)
    (hpcsU : pcs.b2UnpackRaw + 24 < Goldilocks.order)
    (hkept0 : MemKept s0.mem s.mem (fun a => ChUnchanged a ∧ a ≠ H4MemLayout.raL2 ∧
      a ≠ H4MemLayout.subI2 ∧ a ≠ H4MemLayout.subT0 ∧ a ≠ H4MemLayout.subT1 ∧
      a ≠ H4MemLayout.subT2 ∧ a ≠ H4MemLayout.tmpSt))
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true) :
    (∀ i < 16, (ws1 i).1.toNat < 2 ^ 32 ∧ (ws1 i).2.toNat < 2 ^ 32) ∧
    ∃ f' s', f' < fuel ∧ s0.step < s'.step ∧ s'.st = retSt ∧
      ChMemInv { chBase with
        state := dNext, round := chBase.round + 1, pending := ByteArray.empty,
        squeezeCtr := 0, outWords := #[], outPos := 8 } .empty s' ∧
      B2NextHOk s' ∧
      MemKept s0.mem s'.mem (fun a => ChUnchanged a ∧ a ≠ H4MemLayout.raL2 ∧
        a ≠ H4MemLayout.subI2 ∧ a ≠ H4MemLayout.subT0 ∧ a ≠ H4MemLayout.subT1 ∧
        a ≠ H4MemLayout.subT2 ∧ a ≠ H4MemLayout.tmpSt) ∧
      runWhirVerFsmFuel table pubIo memSize tape f' s' = some true := by
  obtain ⟨_, f38, hf38, hr38⟩ := elim_storeImm_abs (by rw [hst]; ps_at hsub, 38) (gl_lt_order_of_le_65536 (by decide)) hrun
  obtain ⟨h1, blk1, f39, s39, hf39, hstep39, hst39, h1_lt, _, hhcur39, hnext39, hws1, hpk39, hkept39, hr39⟩ :=
    sub_b2PackW16_raw_spec (ws := ws1) hpack rfl
      (by dsimp only; rw [mw_ne (by decide), hx2])
      (b2NextHOk_preserved hnext (by dsimp only; omega) (by dsimp only; rw [mw_ne (by decide)]))
      (fun i hi => by dsimp only; rw [mw_ne (by unfold H4MemLayout.b2BlkW H4MemLayout.raL2; omega), hws i hi])
      (by dsimp only; rw [mw_eq]; rfl) (by omega) hr38
  -- `b+39..43`: `b2Call(tLo=subT1, prev=b2HPrev, f0=1, isFirst=0)`
  obtain ⟨_, f40, hf40, hr40⟩ := elim_loadA0_abs (by rw [hst39]; ps_at hsub, 39) (gl_lt_order_of_le_65536 (by decide)) hr39
  obtain ⟨f41, hf41, hr41⟩ := elim_movA1 (by ps_at hsub, 40) hr40
  dsimp only at hr41
  obtain ⟨_, f42, hf42, hr42⟩ := elim_loadE_abs (by ps_at hsub, 41) (gl_lt_order_of_le_65536 (by decide)) hr41
  dsimp only at hr42
  obtain ⟨_, f43, hf43, hr43⟩ := elim_loadA0_abs (by ps_at hsub, 42) (gl_lt_order_of_le_65536 (by decide)) hr42
  dsimp only at hr43
  obtain ⟨_, _, hb2_1, f44, hf44, hr44⟩ := elim_b2Call (by ps_at hsub, 43) (by decide) (by decide) hr43
  dsimp only at hb2_1 hr44
  have hkeep39 : ∀ a, a ≠ H4MemLayout.b2HCur → a ≠ H4MemLayout.b2NextH → a ≠ H4MemLayout.raL2 →
      s39.mem a = s.mem a := fun a h1 h2 h3 => by
    rw [hkept39 a ⟨h1, h2⟩]; dsimp only; rw [mw_ne h3]
  rw [hhcur39, hkeep39 H4MemLayout.subT1 (by decide) (by decide) (by decide), htlo,
    hkeep39 H4MemLayout.b2HPrev (by decide) (by decide) (by decide), hprev] at hb2_1
  dsimp only [GoldilocksExt5.embed] at hb2_1
  rw [gl_toNat_ofNat_lt (by unfold Goldilocks.order; omega), hpk39,
    gl_toNat_ofNat_lt (n := tLo) (by unfold Goldilocks.order; omega), gl_toNat_ofNat_lt hh0_lt] at hb2_1
  simp only [show (0 == 1) = false from rfl, beq_self_eq_true] at hb2_1
  have hdNext : tape.b2Table h1 = dNext := hb2_1.trans (hhash blk1 hws1)
  -- `b+44..53`: unpack `h1` into `chStateW`, reset pending/sqz/out, return via `raL1`
  obtain ⟨_, f45, hf45, hr45⟩ := elim_loadA0_abs (by ps_at hsub, 44) (gl_lt_order_of_le_65536 (by decide)) hr44
  dsimp only at hr45
  obtain ⟨_, f46, hf46, hr46⟩ := elim_storeA0_abs (by ps_at hsub, 45) (gl_lt_order_of_le_65536 (by decide)) hr45
  dsimp only at hr46
  obtain ⟨_, f47, hf47, hr47⟩ := elim_storeImm_abs (by ps_at hsub, 46) (gl_lt_order_of_le_65536 (by decide)) hr46
  dsimp only at hr47
  obtain ⟨_, f48, hf48, hr48⟩ := elim_storeImm_abs (by ps_at hsub, 47) (gl_lt_order_of_le_65536 (by decide)) hr47
  dsimp only at hr48
  obtain ⟨f49, s49, hf49, hstep49, hst49, hstW49, hkept49, hr49⟩ :=
    sub_b2UnpackRaw_spec (hId := h1) (dst := H4MemLayout.chStateW) hunp rfl
      (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide),
            hkeep39 _ (by decide) (by decide) (by decide), hx2])
      (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_eq]; dsimp only [GoldilocksExt5.embed]
          rw [hhcur39]; dsimp only [GoldilocksExt5.embed]
          rw [show Goldilocks.ofNat 0 = Goldilocks.zero from rfl, gl_add_zero])
      (by unfold Goldilocks.order; omega)
      (by dsimp only; rw [mw_ne (by decide), mw_eq]; rfl) (by decide)
      (fun k hk => by unfold H4MemLayout.chStateW H4MemLayout.constExtX2 H4MemLayout.raL2 H4MemLayout.subI2
                        H4MemLayout.subT0 H4MemLayout.subT1 H4MemLayout.subT2 H4MemLayout.tmpSt; omega)
      (by dsimp only; rw [mw_eq]; rfl) (by omega) hpcsU hr48
  rw [hdNext] at hstW49
  obtain ⟨_, f50, hf50, hr50⟩ := elim_storeImm_abs (by rw [hst49]; ps_at hsub, 48) (gl_lt_order_of_le_65536 (by decide)) hr49
  obtain ⟨_, f51, hf51, hr51⟩ := elim_storeImm_abs (by ps_at hsub, 49) (gl_lt_order_of_le_65536 (by decide)) hr50
  dsimp only at hr51
  obtain ⟨_, f52, hf52, hr52⟩ := elim_storeImm_abs (by ps_at hsub, 50) (gl_lt_order_of_le_65536 (by decide)) hr51
  dsimp only at hr52
  obtain ⟨_, f53, hf53, hr53⟩ := elim_storeImm_abs (by ps_at hsub, 51) (gl_lt_order_of_le_65536 (by decide)) hr52
  dsimp only at hr53
  obtain ⟨_, f54, hf54, hr54⟩ := elim_ret (by ps_at hsub, 52) (by ps_at hsub, 53)
    (gl_lt_order_of_le_65536 (by decide)) hr53
  dsimp only at hr54
  refine ⟨fun i hi => ⟨(hws1 i hi).1, (hws1 i hi).2.1⟩, f54, _, by omega, ?_, ?_, ?_, ?_, ?_, hr54⟩
  · dsimp only at hstep39 hstep49 ⊢; omega
  · dsimp only
    rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_ne (by decide),
      hkept49 _ ⟨by decide, by decide, by decide, by unfold H4MemLayout.raL1 H4MemLayout.chStateW; omega⟩]; dsimp only
    rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide),
      hkeep39 _ (by decide) (by decide) (by decide), hra, gl_toNat_ofNat_lt hret]
  · refine ⟨habs, hsqz, rfl, by dsimp only at hstep39 hstep49 ⊢; omega,
      by dsimp only; rw [show (0 : UInt64).toNat = 0 from rfl]; omega, ?_, ?_, ?_, ?_, ?_⟩
    · intro i hi
      dsimp only
      rw [mw_ne (by unfold H4MemLayout.chStateW H4MemLayout.chOutHalf; omega),
        mw_ne (by unfold H4MemLayout.chStateW H4MemLayout.chOutPos; omega),
        mw_ne (by unfold H4MemLayout.chStateW H4MemLayout.chSqzCtr; omega),
        mw_ne (by unfold H4MemLayout.chStateW H4MemLayout.chPendCnt; omega),
        hstW49 i hi]
    · dsimp only
      rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_ne (by decide),
        hkept49 _ ⟨by decide, by decide, by decide, by unfold H4MemLayout.chRoundId H4MemLayout.chStateW; omega⟩]; dsimp only
      rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide),
        hkeep39 _ (by decide) (by decide) (by decide), hrid]
    · dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_eq]; rfl
    · dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_eq]; rfl
    · exact Or.inl ⟨by dsimp only; decide,
        by dsimp only; rw [mw_ne (by decide), mw_eq]; rfl,
        by dsimp only; rw [mw_eq]; rfl⟩
  · exact b2NextHOk_preserved hnext39 (by dsimp only at hstep49 ⊢; omega)
      (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_ne (by decide),
            hkept49 _ ⟨by decide, by decide, by decide, by unfold H4MemLayout.b2NextH H4MemLayout.chStateW; omega⟩]; dsimp only
          rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide)])
  · intro a ha
    dsimp only
    rw [mw_ne ha.1.2.2.2.2.2.2.1, mw_ne ha.1.2.2.2.2.1, mw_ne ha.1.2.2.2.1, mw_ne ha.1.2.2.2.2.2.1,
      hkept49 a ⟨ha.2.2.1, ha.2.2.2.2.2.2, ha.2.2.2.1, ha.1.2.2.2.2.2.2.2.1⟩]; dsimp only
    rw [mw_ne ha.2.1, mw_ne ha.2.2.2.2.2.1, mw_ne ha.2.2.2.2.1,
      hkeep39 a ha.1.1.2.2.2.2.2.2.2.1 ha.1.1.1 ha.2.1, hkept0 a ha]

private theorem sub_chFlushRaw_one {pcs : SubPc} {fuel retSt : Nat} {chBase : V7Challenger}
    {ws0 : RawDig} {s : FsmState}
    (hsub : PhaseSlice table pcs.chFlushRaw (emitSubChFlushRaw pcs))
    (hpack : PhaseSlice table pcs.b2PackW16 (emitSubB2PackW16 pcs))
    (hunp : PhaseSlice table pcs.b2UnpackRaw (emitSubB2UnpackRaw pcs))
    (hz1 : PhaseSlice table pcs.zeroB2From1 (emitZeroB2From1 pcs))
    (hz08 : PhaseSlice table pcs.zeroB2_0To8 (emitZeroB2_0To8 pcs))
    (hz9 : pcs.zeroB2From9 = pcs.zeroB2From1 + 8)
    (hz18 : pcs.zeroB2_1To8 = pcs.zeroB2_0To8 + 1)
    (hst : s.st = pcs.chFlushRaw)
    (hx2 : s.mem H4MemLayout.constExtX2 = constExtX2Val)
    (hnext : B2NextHOk s)
    (hch : ChMemInv chBase (.one ws0) s)
    (hra : (s.mem H4MemLayout.raL1).c0 = Goldilocks.ofNat retSt)
    (hret : retSt < Goldilocks.order)
    (hpcs : pcs.chFlushRaw + 54 < Goldilocks.order)
    (hpcsU : pcs.b2UnpackRaw + 24 < Goldilocks.order)
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true) :
    ws0.IsCanonical ∧
    ∃ f' s', f' < fuel ∧ s.step < s'.step ∧ s'.st = retSt ∧
      ChMemInv (chFlushWith blake2bWhirOracle ((ChPend.one ws0).apply chBase)) .empty s' ∧
      B2NextHOk s' ∧
      MemKept s.mem s'.mem (fun a => ChUnchanged a ∧ a ≠ H4MemLayout.raL2 ∧
        a ≠ H4MemLayout.subI2 ∧ a ≠ H4MemLayout.subT0 ∧ a ≠ H4MemLayout.subT1 ∧
        a ≠ H4MemLayout.subT2 ∧ a ≠ H4MemLayout.tmpSt) ∧
      runWhirVerFsmFuel table pubIo memSize tape f' s' = some true := by
  rcases hch with ⟨habs, hsqz, hp0, hrBd, hsBd, hstW, hrid, hctr, hpend⟩
  have hstep_lt : s.step < 2 ^ 24 := step_lt_2p24_of_accept hrun
  obtain ⟨_, f1, hf1, hr1⟩ := elim_loadA0_abs (by rw [hst]; ps_at hsub, 0) (gl_lt_order_of_le_65536 (by decide)) hrun
  · obtain ⟨f2, hf2, hr2⟩ := elim_brEq_notTaken (by ps_at hsub, 1) (by omega)
      (by rw [hpend.1]; exact gl_ofNat_ne_of_ne (a := 1) (b := 0) (by decide) (by decide) (by decide)) hr1
    dsimp only at hr2
    -- `b+2..6`: `chRoundId += 1`, `b2BlkW[0] := chRoundId`, `a0 := 0`
    obtain ⟨_, f3, hf3, hr3⟩ := elim_incMem (by ps_at hsub, 2) (by ps_at hsub, 3)
      (gl_lt_order_of_le_65536 (by decide)) hr2
    dsimp only at hr3
    obtain ⟨_, f4, hf4, hr4⟩ := elim_loadE_abs (by ps_at hsub, 4) (gl_lt_order_of_le_65536 (by decide)) hr3
    dsimp only at hr4
    obtain ⟨_, f5, hf5, hr5⟩ := elim_storeE_abs (by ps_at hsub, 5) (gl_lt_order_of_le_65536 (by decide)) hr4
    dsimp only at hr5
    obtain ⟨f6, hf6, hr6⟩ := elim_setA0 (by ps_at hsub, 6) hr5
    dsimp only at hr6
    -- `b+7..10`: copy `chStateW[0..7]` → `b2BlkW[1..8]`
    obtain ⟨f7, s7, hf7, hstep7, hst7, hcpSt, hkept7, hr7⟩ :=
      elim_copyLoop4 (baseLoop := pcs.chFlushRaw + 7) (exitPc := pcs.chFlushRaw + 11)
        (src := H4MemLayout.chStateW) (dst := H4MemLayout.b2BlkW + 1) (n := 8)
        (by ps_at hsub, 7) (by ps_at hsub, 8) (by ps_at hsub, 9) (by ps_at hsub, 10)
        (by decide) (by decide) (by decide) (by decide)
        (fun i hi j hj => by unfold H4MemLayout.b2BlkW H4MemLayout.chStateW; omega)
        (by omega) rfl rfl hr6
    -- `b+11..15`: copy `chPend0W[0..6]` → `b2BlkW[9..15]`
    obtain ⟨f8, hf8, hr8⟩ := elim_setA0 (by rw [hst7]; ps_at hsub, 11) hr7
    obtain ⟨f9, s9, hf9, hstep9, hst9, hcpP0, hkept9, hr9⟩ :=
      elim_copyLoop4 (baseLoop := pcs.chFlushRaw + 12) (exitPc := pcs.chFlushRaw + 16)
        (src := H4MemLayout.chPend0W) (dst := H4MemLayout.b2BlkW + 9) (n := 7)
        (by ps_at hsub, 12) (by ps_at hsub, 13) (by ps_at hsub, 14) (by ps_at hsub, 15)
        (by decide) (by decide) (by decide) (by decide)
        (fun i hi j hj => by unfold H4MemLayout.b2BlkW H4MemLayout.chPend0W; omega)
        (by omega) rfl rfl hr8
    have hrInc : (chBase.round + 1).toNat = chBase.round.toNat + 1 := by
      rw [UInt64.toNat_add]; change (chBase.round.toNat + 1) % 2 ^ 64 = _; exact Nat.mod_eq_of_lt (by omega)
    have hridEq : GoldilocksExt5.embed ((s.mem H4MemLayout.chRoundId).c0.add Goldilocks.one) =
        GoldilocksExt5.embed (Goldilocks.ofNat (chBase.round + 1).toNat) := by
      rw [hrid]; dsimp only [GoldilocksExt5.embed]
      rw [show Goldilocks.one = Goldilocks.ofNat 1 from rfl, gl_ofNat_add, hrInc]
    have hkeep9 : ∀ a, a ≠ H4MemLayout.chRoundId →
        ¬(H4MemLayout.b2BlkW ≤ a ∧ a < H4MemLayout.b2BlkW + 16) → s9.mem a = s.mem a := by
      intro a h1 h2
      rw [hkept9 a (by omega)]; dsimp only; rw [hkept7 a (by omega)]; dsimp only
      rw [mw_ne (by intro h; subst h; exact h2 ⟨by omega, by omega⟩), mw_ne h1]
    -- `b+16`: pack block 0 (raw!) → extracts `< 2^32` for `ws0[0..6]`!
    let wsB0 : Nat → Goldilocks × Goldilocks := fun i =>
      if i = 0 then (Goldilocks.ofNat (chBase.round + 1).toNat, Goldilocks.zero)
      else if i < 9 then
        (Goldilocks.ofNat ((digestWord chBase.state (i - 1)).toNat % 2 ^ 32),
         Goldilocks.ofNat ((digestWord chBase.state (i - 1)).toNat / 2 ^ 32))
      else if h : i < 16 then ws0 ⟨i - 9, by omega⟩
      else (Goldilocks.zero, Goldilocks.zero)
    have hwsB0 : ∀ i < 16, s9.mem (H4MemLayout.b2BlkW + i) =
        ⟨(wsB0 i).1, (wsB0 i).2, Goldilocks.zero, Goldilocks.zero, Goldilocks.zero⟩ := by
      intro i hi
      by_cases hi0 : i = 0
      · subst hi0
        rw [Nat.add_zero, hkept9 _ (by unfold H4MemLayout.b2BlkW; omega)]; dsimp only
        rw [hkept7 _ (by unfold H4MemLayout.b2BlkW; omega)]; dsimp only
        rw [mw_eq, mw_eq, hridEq]; rfl
      · by_cases hi9 : i < 9
        · rw [hkept9 _ (by omega)]; dsimp only
          rw [show H4MemLayout.b2BlkW + i = H4MemLayout.b2BlkW + 1 + (i - 1) by omega, hcpSt (i - 1) (by omega)]
          dsimp only
          rw [mw_ne (by unfold H4MemLayout.chStateW H4MemLayout.b2BlkW; omega),
            mw_ne (by unfold H4MemLayout.chStateW H4MemLayout.chRoundId; omega),
            hstW (i - 1) (by omega)]
          simp only [wsB0, hi0, hi9, ↓reduceIte]; rfl
        · rw [show H4MemLayout.b2BlkW + i = H4MemLayout.b2BlkW + 9 + (i - 9) by omega, hcpP0 (i - 9) (by omega)]
          dsimp only
          rw [hkept7 _ (by unfold H4MemLayout.chPend0W H4MemLayout.b2BlkW; omega)]; dsimp only
          rw [mw_ne (by unfold H4MemLayout.chPend0W H4MemLayout.b2BlkW; omega),
            mw_ne (by unfold H4MemLayout.chPend0W H4MemLayout.chRoundId; omega),
            hpend.2.1 ⟨i - 9, by omega⟩]
          simp only [wsB0, hi0, hi9, hi, ↓reduceIte, ↓reduceDIte]
    obtain ⟨_, f10, hf10, hr10⟩ := elim_storeImm_abs (by rw [hst9]; ps_at hsub, 16) (gl_lt_order_of_le_65536 (by decide)) hr9
    obtain ⟨h0, blk0, f11, s11, hf11, hstep11, hst11, h0_lt, _, hhcur11, hnext11, hws0_bd, hpk11, hkept11, hr11⟩ :=
      sub_b2PackW16_raw_spec (ws := wsB0) hpack rfl
        (by dsimp only; rw [mw_ne (by decide), hkeep9 _ (by decide) (by unfold H4MemLayout.constExtX2 H4MemLayout.b2BlkW; omega), hx2])
        (b2NextHOk_preserved hnext (by dsimp only at hstep7 hstep9 ⊢; omega)
          (by dsimp only; rw [mw_ne (by decide), hkeep9 _ (by decide) (by unfold H4MemLayout.b2NextH H4MemLayout.b2BlkW; omega)]))
        (fun i hi => by dsimp only; rw [mw_ne (by unfold H4MemLayout.b2BlkW H4MemLayout.raL2; omega), hwsB0 i hi])
        (by dsimp only; rw [mw_eq]; rfl) (by omega) hr10
    -- `b+17..22`: `b2Call(tLo=128, domId=1, f0=0, isFirst=1)`
    obtain ⟨f12, hf12, hr12⟩ := elim_setA0 (by rw [hst11]; ps_at hsub, 17) hr11
    obtain ⟨f13, hf13, hr13⟩ := elim_movA1 (by ps_at hsub, 18) hr12
    dsimp only at hr13
    obtain ⟨f14, hf14, hr14⟩ := elim_setA0 (by ps_at hsub, 19) hr13
    dsimp only at hr14
    obtain ⟨f15, hf15, hr15⟩ := elim_setE0 (by ps_at hsub, 20) hr14
    dsimp only at hr15
    obtain ⟨_, f16, hf16, hr16⟩ := elim_loadA0_abs (by ps_at hsub, 21) (gl_lt_order_of_le_65536 (by decide)) hr15
    dsimp only at hr16
    obtain ⟨_, _, hb2_0, f17, hf17, hr17⟩ := elim_b2Call (by ps_at hsub, 22) (by decide) (by decide) hr16
    dsimp only at hb2_0 hr17
    rw [hhcur11] at hb2_0; dsimp only [GoldilocksExt5.embed] at hb2_0
    rw [gl_toNat_ofNat_lt (by unfold Goldilocks.order; omega), hpk11,
      gl_toNat_ofNat_lt (by decide), gl_toNat_ofNat_lt (by decide)] at hb2_0
    simp only [beq_self_eq_true, show (0 == 1) = false from rfl, ↓reduceIte] at hb2_0
    -- `b+23..31`: `b2HPrev := b2HCur`, `b2BlkW[0] := chPend0W[7]`, `zeroB2From9`, `brEq 2` (not taken), `zeroB2_1To8`, `subT1 := 136`, jump to `b+38`
    obtain ⟨_, f18, hf18, hr18⟩ := elim_loadE_abs (by ps_at hsub, 23) (gl_lt_order_of_le_65536 (by decide)) hr17
    dsimp only at hr18
    obtain ⟨_, f19, hf19, hr19⟩ := elim_storeE_abs (by ps_at hsub, 24) (gl_lt_order_of_le_65536 (by decide)) hr18
    dsimp only at hr19
    obtain ⟨_, f20, hf20, hr20⟩ := elim_loadE_abs (by ps_at hsub, 25) (gl_lt_order_of_le_65536 (by decide)) hr19
    dsimp only at hr20
    obtain ⟨_, f21, hf21, hr21⟩ := elim_storeE_abs (by ps_at hsub, 26) (gl_lt_order_of_le_65536 (by decide)) hr20
    dsimp only at hr21
    obtain ⟨_, f22, hf22, hr22⟩ := elim_storeImm_abs (by ps_at hsub, 27) (gl_lt_order_of_le_65536 (by decide)) hr21
    dsimp only at hr22
    obtain ⟨f23, s23, hf23, hstep23, hst23, hz23, hkept23, hr23⟩ :=
      sub_zeroB2From1_at (off := 8) hz1 (by decide) (by dsimp only; exact hz9)
        (by dsimp only; rw [mw_eq]; rfl) (by omega) hr22
    obtain ⟨_, f24, hf24, hr24⟩ := elim_loadA0_abs (by rw [hst23]; ps_at hsub, 28) (gl_lt_order_of_le_65536 (by decide)) hr23
    have hpcnt23 : (s23.mem H4MemLayout.chPendCnt).c0 = Goldilocks.ofNat 1 := by
      rw [hkept23 _ (by unfold H4MemLayout.chPendCnt H4MemLayout.b2BlkW; omega)]; dsimp only
      rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), hkept11 _ ⟨by decide, by decide⟩]; dsimp only
      rw [mw_ne (by decide), hkeep9 _ (by decide) (by unfold H4MemLayout.chPendCnt H4MemLayout.b2BlkW; omega), hpend.1]
    obtain ⟨f25, hf25, hr25⟩ := elim_brEq_notTaken (by ps_at hsub, 29) (by omega)
      (by dsimp only; rw [hpcnt23]; exact gl_ofNat_ne_of_ne (by decide) (by decide) (by decide)) hr24
    dsimp only at hr25
    obtain ⟨_, f26, hf26, hr26⟩ := elim_storeImm_abs (by ps_at hsub, 30) (gl_lt_order_of_le_65536 (by decide)) hr25
    dsimp only at hr26
    obtain ⟨f27, s27, hf27, hstep27, hst27, hz27, hkept27, hr27⟩ :=
      sub_zeroB2_0To8_at (off := 1) hz08 (by decide) (by dsimp only; exact hz18)
        (by dsimp only; rw [mw_eq]; rfl) (by omega) hr26
    obtain ⟨_, f28, hf28, hr28⟩ := elim_storeImm_abs (by rw [hst27]; ps_at hsub, 31) (gl_lt_order_of_le_65536 (by decide)) hr27
    -- Show `blk0` equals the canonical block 0 for `(chBase.round + 1, chBase.state, rawDigToDigest ws0)`:
    set d0 : Digest64 := rawDigToDigest ws0
    have hblk0_eq : blk0 =
        ⟨chBase.round + 1, chBase.state.w0, chBase.state.w1, chBase.state.w2, chBase.state.w3,
         chBase.state.w4, chBase.state.w5, chBase.state.w6, chBase.state.w7,
         d0.w0, d0.w1, d0.w2, d0.w3, d0.w4, d0.w5, d0.w6⟩ := by
      apply blake2b_block_ext_words
      intro i hi
      rw [(hws0_bd i hi).2.2]
      by_cases hi0 : i = 0
      · subst hi0; simp only [wsB0, ↓reduceIte, blockWord]
        apply UInt64.toNat_inj.mp
        rw [u64OfU32Pair_toNat (by rw [gl_toNat_ofNat_lt (by unfold Goldilocks.order; omega)]; omega)
              (by decide),
            gl_toNat_ofNat_lt (by unfold Goldilocks.order; omega),
            show Goldilocks.zero.toNat = 0 from rfl]; omega
      · by_cases hi9 : i < 9
        · simp only [wsB0, hi0, hi9, ↓reduceIte]
          have hlt64 : (digestWord chBase.state (i - 1)).toNat < 2 ^ 64 := (digestWord chBase.state (i - 1)).toBitVec.isLt
          rw [gl_toNat_ofNat_lt (by unfold Goldilocks.order; omega),
              gl_toNat_ofNat_lt (by unfold Goldilocks.order; omega),
              u64_reassemble_u32]
          have : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 := by omega
          rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
        · simp only [wsB0, hi0, hi9, hi, ↓reduceIte, ↓reduceDIte]
          have : i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
          rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    let wsB1 : Nat → Goldilocks × Goldilocks := fun i =>
      if i = 0 then ws0 7 else (Goldilocks.zero, Goldilocks.zero)
    have hkeep27 : ∀ a, ChUnchanged a → a ≠ H4MemLayout.raL2 → a ≠ H4MemLayout.subI2 →
        a ≠ H4MemLayout.subT0 → a ≠ H4MemLayout.subT1 → a ≠ H4MemLayout.subT2 →
        a ≠ H4MemLayout.tmpSt → s27.mem a = s.mem a := by
      intro a hc h1 _ _ _ _ _
      rw [hkept27 a (by intro h; exact hc.1.2.2.2.2.2.2.2.2.2 ⟨by omega, by omega⟩)]; dsimp only
      rw [mw_ne h1, hkept23 a (by intro h; exact hc.1.2.2.2.2.2.2.2.2.2 ⟨by omega, by omega⟩)]; dsimp only
      rw [mw_ne h1, mw_ne (by intro h; subst h; exact hc.1.2.2.2.2.2.2.2.2.2 ⟨by omega, by omega⟩),
        mw_ne hc.1.2.2.1, hkept11 a ⟨hc.1.2.2.2.2.2.2.2.1, hc.1.1⟩]; dsimp only
      rw [mw_ne h1, hkeep9 a hc.2.2.1 hc.1.2.2.2.2.2.2.2.2.2]
    set dNext : Digest64 :=
      blake2bWhirOracle.hashBytes .whirAbsorb
        (pushDigest64 (pushU64LE ByteArray.empty (chBase.round + 1)) chBase.state ++
         pushDigest64 ByteArray.empty d0)
    obtain ⟨hws1_bd, fF, sF, hfF, hstepF, hstF, hchF, hnextF, hkeptF, hrF⟩ :=
      sub_chFlushRaw_tail (h0 := h0) (tLo := 136) (chBase := chBase) (dNext := dNext) (ws1 := wsB1)
        (s0 := s) hsub hpack hunp rfl
        (by dsimp only at hstep7 hstep9 hstep11 hstep23 hstep27 ⊢; omega)
        (by dsimp only; rw [mw_ne (by decide), hkeep27 _ (chUnchanged_lt_378 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx2])
        (b2NextHOk_preserved hnext11 (by dsimp only at hstep23 hstep27 ⊢; omega)
          (by dsimp only; rw [mw_ne (by decide), hkept27 _ (by unfold H4MemLayout.b2NextH H4MemLayout.b2BlkW; omega)]; dsimp only
              rw [mw_ne (by decide), hkept23 _ (by unfold H4MemLayout.b2NextH H4MemLayout.b2BlkW; omega)]; dsimp only
              rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide)]))
        habs hsqz (by dsimp only at hstep7 hstep9 hstep11 hstep23 hstep27 ⊢; omega)
        (by dsimp only; rw [mw_ne (by decide), hkept27 _ (by unfold H4MemLayout.chRoundId H4MemLayout.b2BlkW; omega)]; dsimp only
            rw [mw_ne (by decide), hkept23 _ (by unfold H4MemLayout.chRoundId H4MemLayout.b2BlkW; omega)]; dsimp only
            rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), hkept11 _ ⟨by decide, by decide⟩]; dsimp only
            rw [mw_ne (by decide), hkept9 _ (by unfold H4MemLayout.chRoundId H4MemLayout.b2BlkW; omega)]; dsimp only
            rw [hkept7 _ (by unfold H4MemLayout.chRoundId H4MemLayout.b2BlkW; omega)]; dsimp only
            rw [mw_ne (by decide), mw_eq, hridEq])
        (by dsimp only; rw [mw_ne (by decide), hkept27 _ (by unfold H4MemLayout.b2HPrev H4MemLayout.b2BlkW; omega)]; dsimp only
            rw [mw_ne (by decide), hkept23 _ (by unfold H4MemLayout.b2HPrev H4MemLayout.b2BlkW; omega)]; dsimp only
            rw [mw_ne (by decide), mw_ne (by decide), mw_eq, hhcur11])
        (by unfold Goldilocks.order; omega)
        (by dsimp only; rw [mw_eq]; rfl) (by decide)
        (fun i hi => by
          dsimp only; rw [mw_ne (by unfold H4MemLayout.b2BlkW H4MemLayout.subT1; omega)]
          by_cases hi0 : i = 0
          · subst hi0
            rw [Nat.add_zero, hkept27 _ (by unfold H4MemLayout.b2BlkW; omega)]; dsimp only
            rw [mw_ne (by decide), hkept23 _ (by unfold H4MemLayout.b2BlkW; omega)]; dsimp only
            rw [mw_ne (by decide), mw_eq, mw_ne (by decide), hkept11 _ ⟨by decide, by decide⟩]; dsimp only
            rw [mw_ne (by decide), hkeep9 _ (by decide) (by unfold H4MemLayout.chPend0W H4MemLayout.b2BlkW; omega),
              hpend.2.1 ⟨7, by decide⟩]; rfl
          · by_cases hi9 : i < 9
            · rw [hz27 i (by omega) (by omega)]; simp only [wsB1, hi0, ↓reduceIte]; rfl
            · rw [hkept27 _ (by omega)]; dsimp only
              rw [mw_ne (by unfold H4MemLayout.b2BlkW H4MemLayout.raL2; omega), hz23 i (by omega) (by omega)]
              simp only [wsB1, hi0, ↓reduceIte]; rfl)
        (fun blk1 hblk1 => by
          have hblk1_eq : blk1 = ⟨d0.w7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ := by
            apply blake2b_block_ext_words
            intro i hi
            rw [(hblk1 i hi).2.2]
            by_cases hi0 : i = 0
            · subst hi0; rfl
            · simp only [wsB1, hi0, ↓reduceIte]
              have : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
                     i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
              rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
          rw [hb2_0, hblk0_eq, hblk1_eq,
            show (128 : Nat).toUInt64 = 128 from rfl,
            show (136 : Nat).toUInt64 = 136 from rfl]
          dsimp only [dNext, blake2bWhirOracle]
          exact chFlush_one_hash_eq (chBase.round + 1) chBase.state d0)
        (by dsimp only; rw [mw_ne (by decide), hkeep27 _ (chUnchanged_lt_378 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hra])
        hret hpcs hpcsU
        (fun a ha => by dsimp only; rw [mw_ne ha.2.2.2.2.1, hkeep27 a ha.1 ha.2.1 ha.2.2.1 ha.2.2.2.1 ha.2.2.2.2.1 ha.2.2.2.2.2.1 ha.2.2.2.2.2.2])
        hr28
    have hcan0 : ws0.IsCanonical := by
      intro k
      by_cases hk7 : k.val < 7
      · have hb := hws0_bd (k.val + 9) (by omega)
        have hkeq : (⟨k.val + 9 - 9, by omega⟩ : Fin 8) = k := by ext; dsimp only; omega
        simp only [wsB0, show k.val + 9 ≠ 0 by omega, show ¬(k.val + 9 < 9) by omega,
          show k.val + 9 < 16 by omega, ↓reduceIte, ↓reduceDIte, hkeq] at hb
        exact ⟨hb.1, hb.2.1⟩
      · have hk7' : k = 7 := Fin.ext (by change k.val = 7; omega)
        subst hk7'
        exact hws1_bd 0 (by decide)
    have happ : (ChPend.one ws0).apply chBase = chBase.observeDigest64 d0 := rfl
    rw [happ, chFlushWith_observe_one blake2bWhirOracle chBase d0 habs hp0]
    exact ⟨hcan0, fF, sF, by omega, hstepF, hstF, hchF, hnextF, hkeptF, hrF⟩

private theorem sub_chFlushRaw_two {pcs : SubPc} {fuel retSt : Nat} {chBase : V7Challenger}
    {ws0 ws1 : RawDig} {s : FsmState}
    (hsub : PhaseSlice table pcs.chFlushRaw (emitSubChFlushRaw pcs))
    (hpack : PhaseSlice table pcs.b2PackW16 (emitSubB2PackW16 pcs))
    (hunp : PhaseSlice table pcs.b2UnpackRaw (emitSubB2UnpackRaw pcs))
    (hz1 : PhaseSlice table pcs.zeroB2From1 (emitZeroB2From1 pcs))
    (hz9 : pcs.zeroB2From9 = pcs.zeroB2From1 + 8)
    (hst : s.st = pcs.chFlushRaw)
    (hx2 : s.mem H4MemLayout.constExtX2 = constExtX2Val)
    (hnext : B2NextHOk s)
    (hch : ChMemInv chBase (.two ws0 ws1) s)
    (hra : (s.mem H4MemLayout.raL1).c0 = Goldilocks.ofNat retSt)
    (hret : retSt < Goldilocks.order)
    (hpcs : pcs.chFlushRaw + 54 < Goldilocks.order)
    (hpcsU : pcs.b2UnpackRaw + 24 < Goldilocks.order)
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true) :
    (ws0.IsCanonical ∧ ws1.IsCanonical) ∧
    ∃ f' s', f' < fuel ∧ s.step < s'.step ∧ s'.st = retSt ∧
      ChMemInv (chFlushWith blake2bWhirOracle ((ChPend.two ws0 ws1).apply chBase)) .empty s' ∧
      B2NextHOk s' ∧
      MemKept s.mem s'.mem (fun a => ChUnchanged a ∧ a ≠ H4MemLayout.raL2 ∧
        a ≠ H4MemLayout.subI2 ∧ a ≠ H4MemLayout.subT0 ∧ a ≠ H4MemLayout.subT1 ∧
        a ≠ H4MemLayout.subT2 ∧ a ≠ H4MemLayout.tmpSt) ∧
      runWhirVerFsmFuel table pubIo memSize tape f' s' = some true := by
  rcases hch with ⟨habs, hsqz, hp0, hrBd, hsBd, hstW, hrid, hctr, hpend⟩
  have hstep_lt : s.step < 2 ^ 24 := step_lt_2p24_of_accept hrun
  obtain ⟨_, f1, hf1, hr1⟩ := elim_loadA0_abs (by rw [hst]; ps_at hsub, 0) (gl_lt_order_of_le_65536 (by decide)) hrun
  · obtain ⟨f2, hf2, hr2⟩ := elim_brEq_notTaken (by ps_at hsub, 1) (by omega)
      (by rw [hpend.1]; exact gl_ofNat_ne_of_ne (a := 2) (b := 0) (by decide) (by decide) (by decide)) hr1
    dsimp only at hr2
    obtain ⟨_, f3, hf3, hr3⟩ := elim_incMem (by ps_at hsub, 2) (by ps_at hsub, 3)
      (gl_lt_order_of_le_65536 (by decide)) hr2
    dsimp only at hr3
    obtain ⟨_, f4, hf4, hr4⟩ := elim_loadE_abs (by ps_at hsub, 4) (gl_lt_order_of_le_65536 (by decide)) hr3
    dsimp only at hr4
    obtain ⟨_, f5, hf5, hr5⟩ := elim_storeE_abs (by ps_at hsub, 5) (gl_lt_order_of_le_65536 (by decide)) hr4
    dsimp only at hr5
    obtain ⟨f6, hf6, hr6⟩ := elim_setA0 (by ps_at hsub, 6) hr5
    dsimp only at hr6
    obtain ⟨f7, s7, hf7, hstep7, hst7, hcpSt, hkept7, hr7⟩ :=
      elim_copyLoop4 (baseLoop := pcs.chFlushRaw + 7) (exitPc := pcs.chFlushRaw + 11)
        (src := H4MemLayout.chStateW) (dst := H4MemLayout.b2BlkW + 1) (n := 8)
        (by ps_at hsub, 7) (by ps_at hsub, 8) (by ps_at hsub, 9) (by ps_at hsub, 10)
        (by decide) (by decide) (by decide) (by decide)
        (fun i hi j hj => by unfold H4MemLayout.b2BlkW H4MemLayout.chStateW; omega)
        (by omega) rfl rfl hr6
    obtain ⟨f8, hf8, hr8⟩ := elim_setA0 (by rw [hst7]; ps_at hsub, 11) hr7
    obtain ⟨f9, s9, hf9, hstep9, hst9, hcpP0, hkept9, hr9⟩ :=
      elim_copyLoop4 (baseLoop := pcs.chFlushRaw + 12) (exitPc := pcs.chFlushRaw + 16)
        (src := H4MemLayout.chPend0W) (dst := H4MemLayout.b2BlkW + 9) (n := 7)
        (by ps_at hsub, 12) (by ps_at hsub, 13) (by ps_at hsub, 14) (by ps_at hsub, 15)
        (by decide) (by decide) (by decide) (by decide)
        (fun i hi j hj => by unfold H4MemLayout.b2BlkW H4MemLayout.chPend0W; omega)
        (by omega) rfl rfl hr8
    have hrInc : (chBase.round + 1).toNat = chBase.round.toNat + 1 := by
      rw [UInt64.toNat_add]; change (chBase.round.toNat + 1) % 2 ^ 64 = _; exact Nat.mod_eq_of_lt (by omega)
    have hridEq : GoldilocksExt5.embed ((s.mem H4MemLayout.chRoundId).c0.add Goldilocks.one) =
        GoldilocksExt5.embed (Goldilocks.ofNat (chBase.round + 1).toNat) := by
      rw [hrid]; dsimp only [GoldilocksExt5.embed]
      rw [show Goldilocks.one = Goldilocks.ofNat 1 from rfl, gl_ofNat_add, hrInc]
    have hkeep9 : ∀ a, a ≠ H4MemLayout.chRoundId →
        ¬(H4MemLayout.b2BlkW ≤ a ∧ a < H4MemLayout.b2BlkW + 16) → s9.mem a = s.mem a := by
      intro a h1 h2
      rw [hkept9 a (by omega)]; dsimp only; rw [hkept7 a (by omega)]; dsimp only
      rw [mw_ne (by intro h; subst h; exact h2 ⟨by omega, by omega⟩), mw_ne h1]
    let wsB0 : Nat → Goldilocks × Goldilocks := fun i =>
      if i = 0 then (Goldilocks.ofNat (chBase.round + 1).toNat, Goldilocks.zero)
      else if i < 9 then
        (Goldilocks.ofNat ((digestWord chBase.state (i - 1)).toNat % 2 ^ 32),
         Goldilocks.ofNat ((digestWord chBase.state (i - 1)).toNat / 2 ^ 32))
      else if h : i < 16 then ws0 ⟨i - 9, by omega⟩
      else (Goldilocks.zero, Goldilocks.zero)
    have hwsB0 : ∀ i < 16, s9.mem (H4MemLayout.b2BlkW + i) =
        ⟨(wsB0 i).1, (wsB0 i).2, Goldilocks.zero, Goldilocks.zero, Goldilocks.zero⟩ := by
      intro i hi
      by_cases hi0 : i = 0
      · subst hi0
        rw [Nat.add_zero, hkept9 _ (by unfold H4MemLayout.b2BlkW; omega)]; dsimp only
        rw [hkept7 _ (by unfold H4MemLayout.b2BlkW; omega)]; dsimp only
        rw [mw_eq, mw_eq, hridEq]; rfl
      · by_cases hi9 : i < 9
        · rw [hkept9 _ (by omega)]; dsimp only
          rw [show H4MemLayout.b2BlkW + i = H4MemLayout.b2BlkW + 1 + (i - 1) by omega, hcpSt (i - 1) (by omega)]
          dsimp only
          rw [mw_ne (by unfold H4MemLayout.chStateW H4MemLayout.b2BlkW; omega),
            mw_ne (by unfold H4MemLayout.chStateW H4MemLayout.chRoundId; omega),
            hstW (i - 1) (by omega)]
          simp only [wsB0, hi0, hi9, ↓reduceIte]; rfl
        · rw [show H4MemLayout.b2BlkW + i = H4MemLayout.b2BlkW + 9 + (i - 9) by omega, hcpP0 (i - 9) (by omega)]
          dsimp only
          rw [hkept7 _ (by unfold H4MemLayout.chPend0W H4MemLayout.b2BlkW; omega)]; dsimp only
          rw [mw_ne (by unfold H4MemLayout.chPend0W H4MemLayout.b2BlkW; omega),
            mw_ne (by unfold H4MemLayout.chPend0W H4MemLayout.chRoundId; omega),
            hpend.2.1 ⟨i - 9, by omega⟩]
          simp only [wsB0, hi0, hi9, hi, ↓reduceIte, ↓reduceDIte]
    obtain ⟨_, f10, hf10, hr10⟩ := elim_storeImm_abs (by rw [hst9]; ps_at hsub, 16) (gl_lt_order_of_le_65536 (by decide)) hr9
    obtain ⟨h0, blk0, f11, s11, hf11, hstep11, hst11, h0_lt, _, hhcur11, hnext11, hws0_bd, hpk11, hkept11, hr11⟩ :=
      sub_b2PackW16_raw_spec (ws := wsB0) hpack rfl
        (by dsimp only; rw [mw_ne (by decide), hkeep9 _ (by decide) (by unfold H4MemLayout.constExtX2 H4MemLayout.b2BlkW; omega), hx2])
        (b2NextHOk_preserved hnext (by dsimp only at hstep7 hstep9 ⊢; omega)
          (by dsimp only; rw [mw_ne (by decide), hkeep9 _ (by decide) (by unfold H4MemLayout.b2NextH H4MemLayout.b2BlkW; omega)]))
        (fun i hi => by dsimp only; rw [mw_ne (by unfold H4MemLayout.b2BlkW H4MemLayout.raL2; omega), hwsB0 i hi])
        (by dsimp only; rw [mw_eq]; rfl) (by omega) hr10
    obtain ⟨f12, hf12, hr12⟩ := elim_setA0 (by rw [hst11]; ps_at hsub, 17) hr11
    obtain ⟨f13, hf13, hr13⟩ := elim_movA1 (by ps_at hsub, 18) hr12
    dsimp only at hr13
    obtain ⟨f14, hf14, hr14⟩ := elim_setA0 (by ps_at hsub, 19) hr13
    dsimp only at hr14
    obtain ⟨f15, hf15, hr15⟩ := elim_setE0 (by ps_at hsub, 20) hr14
    dsimp only at hr15
    obtain ⟨_, f16, hf16, hr16⟩ := elim_loadA0_abs (by ps_at hsub, 21) (gl_lt_order_of_le_65536 (by decide)) hr15
    dsimp only at hr16
    obtain ⟨_, _, hb2_0, f17, hf17, hr17⟩ := elim_b2Call (by ps_at hsub, 22) (by decide) (by decide) hr16
    dsimp only at hb2_0 hr17
    rw [hhcur11] at hb2_0; dsimp only [GoldilocksExt5.embed] at hb2_0
    rw [gl_toNat_ofNat_lt (by unfold Goldilocks.order; omega), hpk11,
      gl_toNat_ofNat_lt (by decide), gl_toNat_ofNat_lt (by decide)] at hb2_0
    simp only [beq_self_eq_true, show (0 == 1) = false from rfl, ↓reduceIte] at hb2_0
    -- `b+23..37`: `b2HPrev := b2HCur`, `b2BlkW[0] := chPend0W[7]`, `zeroB2From9`, `brEq 2` (taken!), copy `chPend1W[0..7]` → `b2BlkW[1..8]`, `subT1 := 200`
    obtain ⟨_, f18, hf18, hr18⟩ := elim_loadE_abs (by ps_at hsub, 23) (gl_lt_order_of_le_65536 (by decide)) hr17
    dsimp only at hr18
    obtain ⟨_, f19, hf19, hr19⟩ := elim_storeE_abs (by ps_at hsub, 24) (gl_lt_order_of_le_65536 (by decide)) hr18
    dsimp only at hr19
    obtain ⟨_, f20, hf20, hr20⟩ := elim_loadE_abs (by ps_at hsub, 25) (gl_lt_order_of_le_65536 (by decide)) hr19
    dsimp only at hr20
    obtain ⟨_, f21, hf21, hr21⟩ := elim_storeE_abs (by ps_at hsub, 26) (gl_lt_order_of_le_65536 (by decide)) hr20
    dsimp only at hr21
    obtain ⟨_, f22, hf22, hr22⟩ := elim_storeImm_abs (by ps_at hsub, 27) (gl_lt_order_of_le_65536 (by decide)) hr21
    dsimp only at hr22
    obtain ⟨f23, s23, hf23, hstep23, hst23, hz23, hkept23, hr23⟩ :=
      sub_zeroB2From1_at (off := 8) hz1 (by decide) (by dsimp only; exact hz9)
        (by dsimp only; rw [mw_eq]; rfl) (by omega) hr22
    obtain ⟨_, f24, hf24, hr24⟩ := elim_loadA0_abs (by rw [hst23]; ps_at hsub, 28) (gl_lt_order_of_le_65536 (by decide)) hr23
    have hpcnt23 : (s23.mem H4MemLayout.chPendCnt).c0 = Goldilocks.ofNat 2 := by
      rw [hkept23 _ (by unfold H4MemLayout.chPendCnt H4MemLayout.b2BlkW; omega)]; dsimp only
      rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), hkept11 _ ⟨by decide, by decide⟩]; dsimp only
      rw [mw_ne (by decide), hkeep9 _ (by decide) (by unfold H4MemLayout.chPendCnt H4MemLayout.b2BlkW; omega), hpend.1]
    obtain ⟨f25, hf25, hr25⟩ := elim_brEq_taken (by ps_at hsub, 29) (by omega)
      (by dsimp only; exact hpcnt23) hr24
    dsimp only at hr25
    obtain ⟨f26, hf26, hr26⟩ := elim_setA0 (by ps_at hsub, 32) hr25
    dsimp only at hr26
    obtain ⟨f27, s27, hf27, hstep27, hst27, hcpP1, hkept27, hr27⟩ :=
      elim_copyLoop4 (baseLoop := pcs.chFlushRaw + 33) (exitPc := pcs.chFlushRaw + 37)
        (src := H4MemLayout.chPend1W) (dst := H4MemLayout.b2BlkW + 1) (n := 8)
        (by ps_at hsub, 33) (by ps_at hsub, 34) (by ps_at hsub, 35) (by ps_at hsub, 36)
        (by decide) (by decide) (by decide) (by decide)
        (fun i hi j hj => by unfold H4MemLayout.b2BlkW H4MemLayout.chPend1W; omega)
        (by omega) rfl rfl hr26
    obtain ⟨_, f28, hf28, hr28⟩ := elim_storeImm_abs (by rw [hst27]; ps_at hsub, 37) (gl_lt_order_of_le_65536 (by decide)) hr27
    set d0 : Digest64 := rawDigToDigest ws0
    set d1 : Digest64 := rawDigToDigest ws1
    have hblk0_eq : blk0 =
        ⟨chBase.round + 1, chBase.state.w0, chBase.state.w1, chBase.state.w2, chBase.state.w3,
         chBase.state.w4, chBase.state.w5, chBase.state.w6, chBase.state.w7,
         d0.w0, d0.w1, d0.w2, d0.w3, d0.w4, d0.w5, d0.w6⟩ := by
      apply blake2b_block_ext_words
      intro i hi
      rw [(hws0_bd i hi).2.2]
      by_cases hi0 : i = 0
      · subst hi0; simp only [wsB0, ↓reduceIte, blockWord]
        apply UInt64.toNat_inj.mp
        rw [u64OfU32Pair_toNat (by rw [gl_toNat_ofNat_lt (by unfold Goldilocks.order; omega)]; omega)
              (by decide),
            gl_toNat_ofNat_lt (by unfold Goldilocks.order; omega),
            show Goldilocks.zero.toNat = 0 from rfl]; omega
      · by_cases hi9 : i < 9
        · simp only [wsB0, hi0, hi9, ↓reduceIte]
          have hlt64 : (digestWord chBase.state (i - 1)).toNat < 2 ^ 64 := (digestWord chBase.state (i - 1)).toBitVec.isLt
          rw [gl_toNat_ofNat_lt (by unfold Goldilocks.order; omega),
              gl_toNat_ofNat_lt (by unfold Goldilocks.order; omega),
              u64_reassemble_u32]
          have : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 := by omega
          rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
        · simp only [wsB0, hi0, hi9, hi, ↓reduceIte, ↓reduceDIte]
          have : i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
          rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    let wsB1 : Nat → Goldilocks × Goldilocks := fun i =>
      if i = 0 then ws0 7
      else if h : i < 9 then ws1 ⟨i - 1, by omega⟩
      else (Goldilocks.zero, Goldilocks.zero)
    have hkeep27 : ∀ a, ChUnchanged a → a ≠ H4MemLayout.raL2 → a ≠ H4MemLayout.subI2 →
        a ≠ H4MemLayout.subT0 → a ≠ H4MemLayout.subT1 → a ≠ H4MemLayout.subT2 →
        a ≠ H4MemLayout.tmpSt → s27.mem a = s.mem a := by
      intro a hc h1 _ _ _ _ _
      rw [hkept27 a (by intro h; exact hc.1.2.2.2.2.2.2.2.2.2 ⟨by omega, by omega⟩)]; dsimp only
      rw [hkept23 a (by intro h; exact hc.1.2.2.2.2.2.2.2.2.2 ⟨by omega, by omega⟩)]; dsimp only
      rw [mw_ne h1, mw_ne (by intro h; subst h; exact hc.1.2.2.2.2.2.2.2.2.2 ⟨by omega, by omega⟩),
        mw_ne hc.1.2.2.1, hkept11 a ⟨hc.1.2.2.2.2.2.2.2.1, hc.1.1⟩]; dsimp only
      rw [mw_ne h1, hkeep9 a hc.2.2.1 hc.1.2.2.2.2.2.2.2.2.2]
    set dNext : Digest64 :=
      blake2bWhirOracle.hashBytes .whirAbsorb
        (pushDigest64 (pushU64LE ByteArray.empty (chBase.round + 1)) chBase.state ++
         (ByteArray.empty ++ pushDigest64 ByteArray.empty d0 ++ pushDigest64 ByteArray.empty d1))
    obtain ⟨hws1_bd, fF, sF, hfF, hstepF, hstF, hchF, hnextF, hkeptF, hrF⟩ :=
      sub_chFlushRaw_tail (h0 := h0) (tLo := 200) (chBase := chBase) (dNext := dNext) (ws1 := wsB1)
        (s0 := s) hsub hpack hunp rfl
        (by dsimp only at hstep7 hstep9 hstep11 hstep23 hstep27 ⊢; omega)
        (by dsimp only; rw [mw_ne (by decide), hkeep27 _ (chUnchanged_lt_378 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx2])
        (b2NextHOk_preserved hnext11 (by dsimp only at hstep23 hstep27 ⊢; omega)
          (by dsimp only; rw [mw_ne (by decide), hkept27 _ (by unfold H4MemLayout.b2NextH H4MemLayout.b2BlkW; omega)]; dsimp only
              rw [hkept23 _ (by unfold H4MemLayout.b2NextH H4MemLayout.b2BlkW; omega)]; dsimp only
              rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide)]))
        habs hsqz (by dsimp only at hstep7 hstep9 hstep11 hstep23 hstep27 ⊢; omega)
        (by dsimp only; rw [mw_ne (by decide), hkept27 _ (by unfold H4MemLayout.chRoundId H4MemLayout.b2BlkW; omega)]; dsimp only
            rw [hkept23 _ (by unfold H4MemLayout.chRoundId H4MemLayout.b2BlkW; omega)]; dsimp only
            rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), hkept11 _ ⟨by decide, by decide⟩]; dsimp only
            rw [mw_ne (by decide), hkept9 _ (by unfold H4MemLayout.chRoundId H4MemLayout.b2BlkW; omega)]; dsimp only
            rw [hkept7 _ (by unfold H4MemLayout.chRoundId H4MemLayout.b2BlkW; omega)]; dsimp only
            rw [mw_ne (by decide), mw_eq, hridEq])
        (by dsimp only; rw [mw_ne (by decide), hkept27 _ (by unfold H4MemLayout.b2HPrev H4MemLayout.b2BlkW; omega)]; dsimp only
            rw [hkept23 _ (by unfold H4MemLayout.b2HPrev H4MemLayout.b2BlkW; omega)]; dsimp only
            rw [mw_ne (by decide), mw_ne (by decide), mw_eq, hhcur11])
        (by unfold Goldilocks.order; omega)
        (by dsimp only; rw [mw_eq]; rfl) (by decide)
        (fun i hi => by
          dsimp only; rw [mw_ne (by unfold H4MemLayout.b2BlkW H4MemLayout.subT1; omega)]
          by_cases hi0 : i = 0
          · subst hi0
            rw [Nat.add_zero, hkept27 _ (by unfold H4MemLayout.b2BlkW; omega)]; dsimp only
            rw [hkept23 _ (by unfold H4MemLayout.b2BlkW; omega)]; dsimp only
            rw [mw_ne (by decide), mw_eq, mw_ne (by decide), hkept11 _ ⟨by decide, by decide⟩]; dsimp only
            rw [mw_ne (by decide), hkeep9 _ (by decide) (by unfold H4MemLayout.chPend0W H4MemLayout.b2BlkW; omega),
              hpend.2.1 ⟨7, by decide⟩]; rfl
          · by_cases hi9 : i < 9
            · rw [show H4MemLayout.b2BlkW + i = H4MemLayout.b2BlkW + 1 + (i - 1) by omega, hcpP1 (i - 1) (by omega)]
              dsimp only
              rw [hkept23 _ (by unfold H4MemLayout.chPend1W H4MemLayout.b2BlkW; omega)]; dsimp only
              rw [mw_ne (by unfold H4MemLayout.chPend1W H4MemLayout.raL2; omega),
                mw_ne (by unfold H4MemLayout.chPend1W H4MemLayout.b2BlkW; omega),
                mw_ne (by unfold H4MemLayout.chPend1W H4MemLayout.b2HPrev; omega),
                hkept11 _ ⟨by unfold H4MemLayout.chPend1W H4MemLayout.b2HCur; omega,
                           by unfold H4MemLayout.chPend1W H4MemLayout.b2NextH; omega⟩]; dsimp only
              rw [mw_ne (by unfold H4MemLayout.chPend1W H4MemLayout.raL2; omega),
                hkeep9 _ (by unfold H4MemLayout.chPend1W H4MemLayout.chRoundId; omega)
                  (by unfold H4MemLayout.chPend1W H4MemLayout.b2BlkW; omega),
                hpend.2.2.1 ⟨i - 1, by omega⟩]
              simp only [wsB1, hi0, hi9, ↓reduceIte, ↓reduceDIte]
            · rw [hkept27 _ (by omega)]; dsimp only
              rw [hz23 i (by omega) (by omega)]
              simp only [wsB1, hi0, hi9, ↓reduceIte, ↓reduceDIte]; rfl)
        (fun blk1 hblk1 => by
          have hblk1_eq : blk1 =
              ⟨d0.w7, d1.w0, d1.w1, d1.w2, d1.w3, d1.w4, d1.w5, d1.w6, d1.w7, 0, 0, 0, 0, 0, 0, 0⟩ := by
            apply blake2b_block_ext_words
            intro i hi
            rw [(hblk1 i hi).2.2]
            by_cases hi0 : i = 0
            · subst hi0; rfl
            · by_cases hi9 : i < 9
              · simp only [wsB1, hi0, hi9, ↓reduceIte, ↓reduceDIte]
                have : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 := by omega
                rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
              · simp only [wsB1, hi0, hi9, ↓reduceIte, ↓reduceDIte]
                have : i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
                rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
          rw [hb2_0, hblk0_eq, hblk1_eq,
            show (128 : Nat).toUInt64 = 128 from rfl,
            show (200 : Nat).toUInt64 = 200 from rfl]
          dsimp only [dNext, blake2bWhirOracle]
          exact chFlush_two_hash_eq (chBase.round + 1) chBase.state d0 d1)
        (by dsimp only; rw [mw_ne (by decide), hkeep27 _ (chUnchanged_lt_378 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hra])
        hret hpcs hpcsU
        (fun a ha => by dsimp only; rw [mw_ne ha.2.2.2.2.1, hkeep27 a ha.1 ha.2.1 ha.2.2.1 ha.2.2.2.1 ha.2.2.2.2.1 ha.2.2.2.2.2.1 ha.2.2.2.2.2.2])
        hr28
    have hcan0 : ws0.IsCanonical := by
      intro k
      by_cases hk7 : k.val < 7
      · have hb := hws0_bd (k.val + 9) (by omega)
        have hkeq : (⟨k.val + 9 - 9, by omega⟩ : Fin 8) = k := by ext; dsimp only; omega
        simp only [wsB0, show k.val + 9 ≠ 0 by omega, show ¬(k.val + 9 < 9) by omega,
          show k.val + 9 < 16 by omega, ↓reduceIte, ↓reduceDIte, hkeq] at hb
        exact ⟨hb.1, hb.2.1⟩
      · have hk7' : k = 7 := Fin.ext (by change k.val = 7; omega)
        subst hk7'
        exact hws1_bd 0 (by decide)
    have hcan1 : ws1.IsCanonical := by
      intro k
      have hb := hws1_bd (k.val + 1) (by omega)
      have hkeq : (⟨k.val + 1 - 1, by omega⟩ : Fin 8) = k := by ext; dsimp only; omega
      simp only [wsB1, show k.val + 1 ≠ 0 by omega, show k.val + 1 < 9 by omega,
        ↓reduceIte, ↓reduceDIte, hkeq] at hb
      exact hb
    have happ : (ChPend.two ws0 ws1).apply chBase = (chBase.observeDigest64 d0).observeDigest64 d1 := rfl
    rw [happ, chFlushWith_observe_two blake2bWhirOracle chBase d0 d1 habs hp0]
    exact ⟨⟨hcan0, hcan1⟩, fF, sF, by omega, hstepF, hstF, hchF, hnextF, hkeptF, hrF⟩

/-- `sub_ch_flush_raw`: flushes pending digests (`0`, `1`, or `2`) into `chStateW` via `BLAKE2b-512`
under `.whirAbsorb`, automatically proving `pend.AllCanonical` (`< 2^32` on all pending limbs!)
and matching `chFlushWith blake2bWhirOracle (pend.apply chBase)` bit-for-bit. Returns via `raL1`. -/
theorem sub_chFlushRaw_spec {pcs : SubPc} {fuel retSt : Nat} {chBase : V7Challenger}
    {pend : ChPend} {s : FsmState}
    (hsub : PhaseSlice table pcs.chFlushRaw (emitSubChFlushRaw pcs))
    (hpack : PhaseSlice table pcs.b2PackW16 (emitSubB2PackW16 pcs))
    (hunp : PhaseSlice table pcs.b2UnpackRaw (emitSubB2UnpackRaw pcs))
    (hz1 : PhaseSlice table pcs.zeroB2From1 (emitZeroB2From1 pcs))
    (hz08 : PhaseSlice table pcs.zeroB2_0To8 (emitZeroB2_0To8 pcs))
    (hz9 : pcs.zeroB2From9 = pcs.zeroB2From1 + 8)
    (hz18 : pcs.zeroB2_1To8 = pcs.zeroB2_0To8 + 1)
    (hst : s.st = pcs.chFlushRaw)
    (hx2 : s.mem H4MemLayout.constExtX2 = constExtX2Val)
    (hnext : B2NextHOk s)
    (hch : ChMemInv chBase pend s)
    (hra : (s.mem H4MemLayout.raL1).c0 = Goldilocks.ofNat retSt)
    (hret : retSt < Goldilocks.order)
    (hpcs : pcs.chFlushRaw + 54 < Goldilocks.order)
    (hpcsU : pcs.b2UnpackRaw + 24 < Goldilocks.order)
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true) :
    pend.AllCanonical ∧
    ∃ f' s', f' < fuel ∧ s.step < s'.step ∧ s'.st = retSt ∧
      ChMemInv (chFlushWith blake2bWhirOracle (pend.apply chBase)) .empty s' ∧
      B2NextHOk s' ∧
      MemKept s.mem s'.mem (fun a => ChUnchanged a ∧ a ≠ H4MemLayout.raL2 ∧
        a ≠ H4MemLayout.subI2 ∧ a ≠ H4MemLayout.subT0 ∧ a ≠ H4MemLayout.subT1 ∧
        a ≠ H4MemLayout.subT2 ∧ a ≠ H4MemLayout.tmpSt) ∧
      runWhirVerFsmFuel table pubIo memSize tape f' s' = some true := by
  cases pend with
  | empty =>
    rcases hch with ⟨habs, hsqz, hp0, hrBd, hsBd, hstW, hrid, hctr, hpend⟩
    obtain ⟨_, f1, hf1, hr1⟩ := elim_loadA0_abs (by rw [hst]; ps_at hsub, 0) (gl_lt_order_of_le_65536 (by decide)) hrun
    obtain ⟨f2, hf2, hr2⟩ := elim_brEq_taken (by ps_at hsub, 1) (by omega) hpend.1 hr1
    dsimp only at hr2
    obtain ⟨_, f3, hf3, hr3⟩ := elim_ret (by ps_at hsub, 52) (by ps_at hsub, 53)
      (gl_lt_order_of_le_65536 (by decide)) hr2
    dsimp only at hr3
    have hfl : chFlushWith blake2bWhirOracle chBase = chBase := by
      unfold chFlushWith; rw [hp0]; rfl
    rw [ChPend.apply, hfl]
    refine ⟨trivial, f3, _, by omega, ?_, ?_, ?_, ?_, ?_, hr3⟩
    · dsimp only; omega
    · dsimp only; rw [hra, gl_toNat_ofNat_lt hret]
    · exact chMemInv_mem_congr ⟨habs, hsqz, hp0, hrBd, hsBd, hstW, hrid, hctr, hpend⟩
        (by dsimp only; omega) (fun _ _ => rfl)
    · exact b2NextHOk_preserved hnext (by dsimp only; omega) rfl
    · intro _ _; rfl
  | one ws0 =>
    exact sub_chFlushRaw_one hsub hpack hunp hz1 hz08 hz9 hz18 hst hx2 hnext hch hra hret hpcs hpcsU hrun
  | two ws0 ws1 =>
    exact sub_chFlushRaw_two hsub hpack hunp hz1 hz9 hst hx2 hnext hch hra hret hpcs hpcsU hrun

/-- `sub_ch_flush`: public `raL0` wrapper around `sub_ch_flush_raw`. -/
theorem sub_chFlush_spec {pcs : SubPc} {fuel retSt : Nat} {chBase : V7Challenger}
    {pend : ChPend} {s : FsmState}
    (hsub : PhaseSlice table pcs.chFlush (emitSubChFlush pcs))
    (hraw : PhaseSlice table pcs.chFlushRaw (emitSubChFlushRaw pcs))
    (hpack : PhaseSlice table pcs.b2PackW16 (emitSubB2PackW16 pcs))
    (hunp : PhaseSlice table pcs.b2UnpackRaw (emitSubB2UnpackRaw pcs))
    (hz1 : PhaseSlice table pcs.zeroB2From1 (emitZeroB2From1 pcs))
    (hz08 : PhaseSlice table pcs.zeroB2_0To8 (emitZeroB2_0To8 pcs))
    (hz9 : pcs.zeroB2From9 = pcs.zeroB2From1 + 8)
    (hz18 : pcs.zeroB2_1To8 = pcs.zeroB2_0To8 + 1)
    (hst : s.st = pcs.chFlush)
    (hx2 : s.mem H4MemLayout.constExtX2 = constExtX2Val)
    (hnext : B2NextHOk s)
    (hch : ChMemInv chBase pend s)
    (hra : (s.mem H4MemLayout.raL0).c0 = Goldilocks.ofNat retSt)
    (hret : retSt < Goldilocks.order)
    (hpcs : pcs.chFlush + 3 < Goldilocks.order)
    (hpcsR : pcs.chFlushRaw + 54 < Goldilocks.order)
    (hpcsU : pcs.b2UnpackRaw + 24 < Goldilocks.order)
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true) :
    pend.AllCanonical ∧
    ∃ f' s', f' < fuel ∧ s.step < s'.step ∧ s'.st = retSt ∧
      ChMemInv (chFlushWith blake2bWhirOracle (pend.apply chBase)) .empty s' ∧
      B2NextHOk s' ∧
      MemKept s.mem s'.mem (fun a => ChUnchanged a ∧ a ≠ H4MemLayout.raL1 ∧ a ≠ H4MemLayout.raL2 ∧
        a ≠ H4MemLayout.subI2 ∧ a ≠ H4MemLayout.subT0 ∧ a ≠ H4MemLayout.subT1 ∧
        a ≠ H4MemLayout.subT2 ∧ a ≠ H4MemLayout.tmpSt) ∧
      runWhirVerFsmFuel table pubIo memSize tape f' s' = some true := by
  obtain ⟨_, f1, hf1, hr1⟩ := elim_storeImm_abs (by rw [hst]; ps_at hsub, 0) (gl_lt_order_of_le_65536 (by decide)) hrun
  obtain ⟨hcan, f2, s2, hf2, hstep2, hst2, hch2, hnext2, hkept2, hr2⟩ :=
    sub_chFlushRaw_spec hraw hpack hunp hz1 hz08 hz9 hz18 rfl
      (by dsimp only; rw [mw_ne (by decide), hx2])
      (b2NextHOk_preserved hnext (by dsimp only; omega) (by dsimp only; rw [mw_ne (by decide)]))
      (chMemInv_mem_congr hch (by dsimp only; omega) (fun a ha => by
        dsimp only; rw [mw_ne (by intro h; subst h; exact ha (chUnchanged_lt_378 (by decide)))]))
      (by dsimp only; rw [mw_eq]; rfl) (by omega) hpcsR hpcsU hr1
  obtain ⟨_, f3, hf3, hr3⟩ := elim_ret (by rw [hst2]; ps_at hsub, 1) (by rw [hst2]; ps_at hsub, 2)
    (gl_lt_order_of_le_65536 (by decide)) hr2
  refine ⟨hcan, f3, _, by omega, ?_, ?_, ?_, ?_, ?_, hr3⟩
  · dsimp only at hstep2 ⊢; omega
  · dsimp only
    rw [hkept2 _ ⟨chUnchanged_lt_378 (by decide), by decide, by decide, by decide, by decide, by decide, by decide⟩]; dsimp only
    rw [mw_ne (by decide), hra, gl_toNat_ofNat_lt hret]
  · exact chMemInv_mem_congr hch2 (by dsimp only; omega) (fun _ _ => rfl)
  · exact b2NextHOk_preserved hnext2 (by dsimp only; omega) rfl
  · intro a ha
    dsimp only
    rw [hkept2 a ⟨ha.1, ha.2.2.1, ha.2.2.2.1, ha.2.2.2.2.1, ha.2.2.2.2.2.1, ha.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2⟩]
    dsimp only; rw [mw_ne ha.2.1]


end CoreChSubs

end Cryptix.CertiWHIR.Exec.WhirVerSchedule

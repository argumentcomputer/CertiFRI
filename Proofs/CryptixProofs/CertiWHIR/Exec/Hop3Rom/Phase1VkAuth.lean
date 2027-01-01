import CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase1MemInv
import CryptixProofs.CertiWHIR.Exec.Hop3Rom.Blake2bPushU32

/-!
# `Hop 3` Phase 1 `DOM_V7_VK` & Option 1A `DOM_V7_VK_AUTH` Authentication Certification

Machine-level `ExecLeadsP` Hoare-logic proofs for the exact `PROG_VERIFY_BATCH_V7`
Phase 1 VK digest streaming (`p1_vk_hash`, `3624..4463`) and Option 1A authenticated
VK digest check (`p1_vk_auth`, `4463..4841`):

1. **`exec_emitPhase1VkAuth` (`4463..4841`, `378` instrs):**
   Given `Hop3Phase1MemInv st0.mem sys vkMeta`, `DigestLimbsAt st0.mem pubInnerVk innerVk`,
   and `DigestLimbsAt st0.mem v7VkDig vkDig`, ANY accepting execution streams the exact
   `v7VkAuthPreimageOf sys vkDig` (`vkDig || 1u8 || 0u64 || lb || lfp || mla || nq || cpow || qpow || n_circ || ∀ ci (prep_h, prep_idx, 20) || has_prep || prep_commit?`)
   under `DOM_V7_VK_AUTH = 24` and proves **`v7VkAuthDigest64Of sys vkDig = innerVk`**!
2. **`exec_emitPhase1VkHash` (`3624..4463`, `839` instrs):**
   Given `Hop3Phase1MemInv st0.mem sys vkMeta`, ANY accepting execution streams the exact
   `v7VkDigestPreimage sys vkMeta` under `DOM_V7_VK = 16`, calls `sub_b2_finalize`, and
   writes `DigestLimbsAt st1.mem v7VkDig (v7VkDigest64 sys vkMeta)`!
3. **`exec_emitPhase1VkHashAndAuth` (`3624..4841`, `1217` instrs):**
   Composes both to prove **`DigestLimbsAt st1.mem v7VkDig (v7VkDigest64 sys vkMeta) ∧ v7VkAuthDigest64 sys vkMeta = innerVk`**!

Zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms.
-/

set_option autoImplicit false

namespace Cryptix.CertiWHIR.Exec.Hop3Rom

open Cryptix.CertiFRI
open Cryptix.CertiFRI.Fri
open Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.P3.Blake2b
open Cryptix.CertiFRI.P3.V7
open Cryptix.CertiWHIR.Blake2b512Air
open Cryptix.CertiWHIR.Hop4Air
open Cryptix.CertiWHIR.Hop3Air
open Cryptix.CertiWHIR.Exec.Ext5AirSound
open Cryptix.CertiWHIR.Exec.Hop4AirSound

/-- Bundle of PCs for the shared BLAKE2b streamer + arithmetic subroutines called by Phase 1. -/
structure Hop3B2SubPcs where
  feed5Pc    : Nat
  feed8Pc    : Nat
  zeroPc     : Nat
  initPc     : Nat
  flushPc    : Nat
  pushBytePc : Nat
  pushU32WPc : Nat
  pushValPc  : Nat
  pushU32Pc  : Nat
  pushDigPc  : Nat
  finPc      : Nat
  ltBoolPc   : Nat
  failPc     : Nat

/-- `CodeAt` certificate for all BLAKE2b streamer + comparator subroutines at `pcs`. -/
structure Hop3B2SubsCode (prog : Array VmInstr) (pcs : Hop3B2SubPcs) : Prop where
  failTrap   : FailTrap prog pcs.failPc
  feed5Ord   : pcs.feed5Pc < Goldilocks.order
  feed8Ord   : pcs.feed8Pc + 100 < Goldilocks.order
  zeroOrd    : pcs.zeroPc < Goldilocks.order
  initOrd    : pcs.initPc + 35 < Goldilocks.order
  flushOrd   : pcs.flushPc + 111 < Goldilocks.order
  pushBOrd   : pcs.pushBytePc + 104 < Goldilocks.order
  pushUWOrd  : pcs.pushU32WPc + 223 < Goldilocks.order
  pushValOrd : pcs.pushValPc + 13 < Goldilocks.order
  pushU32Ord : pcs.pushU32Pc + 423 < Goldilocks.order
  pushDigOrd : pcs.pushDigPc + 87 < Goldilocks.order
  finOrd     : pcs.finPc + 76 < Goldilocks.order
  ltBoolOrd  : pcs.ltBoolPc + 21 < Goldilocks.order
  cFeed5     : CodeAt prog pcs.feed5Pc emitSubB2Feed5Pairs
  cFeed8     : CodeAt prog pcs.feed8Pc (emitSubB2Feed8Pairs pcs.feed5Pc)
  cZero      : CodeAt prog pcs.zeroPc emitSubB2ZeroBlk
  cInit      : CodeAt prog pcs.initPc (emitSubB2Init pcs.zeroPc)
  cFlush     : CodeAt prog pcs.flushPc (emitSubB2FlushBlock pcs.flushPc pcs.feed8Pc pcs.zeroPc)
  cPushB     : CodeAt prog pcs.pushBytePc (emitSubB2PushByte pcs.pushBytePc pcs.flushPc)
  cPushUW    : CodeAt prog pcs.pushU32WPc (emitSubB2PushU32Word pcs.pushU32WPc pcs.flushPc pcs.pushBytePc)
  cPushVal   : CodeAt prog pcs.pushValPc (emitSubB2PushVal pcs.pushU32WPc)
  cPushU32   : CodeAt prog pcs.pushU32Pc (emitSubB2PushU32Le pcs.pushU32Pc pcs.pushBytePc)
  cPushDig   : CodeAt prog pcs.pushDigPc (emitSubB2PushDigestLimbs pcs.pushDigPc pcs.pushU32WPc)
  cFin       : CodeAt prog pcs.finPc (emitSubB2Finalize pcs.finPc pcs.flushPc)
  cLtBool    : CodeAt prog pcs.ltBoolPc (emitSubH3U32LtBool pcs.ltBoolPc)

/-! ## 1. Exact Instruction Emitters (`p1_vk_auth`, `4463..4841`) -/

/-- Exact Option 1A `DOM_V7_VK_AUTH` (`domId = 24`) authentication emitter (`378` instrs, `4463..4841`). -/
def emitPhase1VkAuth (entryPc : Nat) (pcs : Hop3B2SubPcs) : List VmInstr :=
  let vaCircPc := entryPc + 97
  let vaCircDonePc := entryPc + 146
  let vaFinPc := entryPc + 169
  -- Init `DOM_V7_VK_AUTH = 24` (`7`):
  [insMoviNat 24] ++ emitStoreR0Abs Ram.ARG0 ++ [insJal pcs.initPc] ++
  -- Push `v7_vk_dig` (`64 B`, `7`):
  [insMoviNat Hop3ProdRam.v7VkDig] ++ emitStoreR0Abs Ram.ARG0 ++ [insJal pcs.pushDigPc] ++
  -- Push `stage_1_pinning = 1u8` (`7`), `cap_height = 0u64` (`7`):
  emitB2PushByteImm 1 pcs.pushBytePc ++
  emitB2PushValImm 0 pcs.pushValPc ++
  -- Push `p_lb, p_lfp, p_mla, p_nq, p_cpow, p_qpow, n_circ` (`7 * 9 = 63`):
  emitB2PushValAddr Hop3ProdRam.pLb pcs.pushValPc ++
  emitB2PushValAddr Hop3ProdRam.pLfp pcs.pushValPc ++
  emitB2PushValAddr Hop3ProdRam.pMla pcs.pushValPc ++
  emitB2PushValAddr Hop3ProdRam.pNq pcs.pushValPc ++
  emitB2PushValAddr Hop3ProdRam.pCpow pcs.pushValPc ++
  emitB2PushValAddr Hop3ProdRam.pQpow pcs.pushValPc ++
  emitB2PushValAddr Hop3ProdRam.nCirc pcs.pushValPc ++
  -- `t[0] = 0` (`6`):
  [insMoviNat 0] ++ emitStoreR0Abs (Hop3ProdRam.t 0) ++
  -- `p1_va_circ` (`entryPc + 97 .. entryPc + 146`, `49` instrs):
  emitLoadAbs Hop3ProdRam.nCirc ++ [insMovFromR0 2] ++ emitLoadAbs (Hop3ProdRam.t 0) ++ [insBeq 2 vaCircDonePc] ++
  emitLoadCm Hop3ProdRam.circMeta (Hop3ProdRam.t 0) CmOff.PREP_H ++ emitStoreR0Abs Ram.ARG0 ++ [insJal pcs.pushValPc] ++
  emitLoadCm Hop3ProdRam.circMeta (Hop3ProdRam.t 0) CmOff.PREP_IDX ++ emitStoreR0Abs Ram.ARG0 ++ [insJal pcs.pushValPc] ++
  emitB2PushValImm 20 pcs.pushValPc ++
  emitLoadAbs (Hop3ProdRam.t 0) ++ [insAddi 1] ++ emitStoreR0Abs (Hop3ProdRam.t 0) ++ [insJmp vaCircPc] ++
  -- `p1_va_circ_done` (`entryPc + 146 .. entryPc + 169`, `23` instrs):
  emitLoadAbs Hop3ProdRam.hasPrep ++ emitStoreR0Abs Ram.ARG0 ++ [insJal pcs.pushBytePc] ++
  emitLoadAbs Hop3ProdRam.hasPrep ++ emitBeqImm 0 vaFinPc ++
  [insMoviNat Hop3ProdRam.prepCommit] ++ emitStoreR0Abs Ram.ARG0 ++ [insJal pcs.pushDigPc] ++
  -- `p1_va_fin` (`entryPc + 169 .. entryPc + 378`, `209` instrs):
  [insJal pcs.finPc] ++
  emitLoadAbs Ram.RET0 ++ emitStoreR0Abs (Hop3ProdRam.t 0) ++
  emitAssertB2EqLimbs (Hop3ProdRam.t 0) Hop3ProdRam.pubInnerVk pcs.failPc

private theorem emitPackR0123_len (dstCell : Nat) :
    (emitPackR0123 dstCell).length = 10 := by
  simp only [emitPackR0123, List.length_append, List.length_cons, List.length_nil, emitStoreAbs_len]

private theorem emitAssertScratchLimbEq_len (limb expAddr failPc : Nat) :
    (emitAssertScratchLimbEq limb expAddr failPc).length = 9 := by
  simp only [emitAssertScratchLimbEq, List.length_append, List.length_cons, List.length_nil, emitLoadAbs_len]

private theorem emitAssertB2LaneEq_len (hAddr expBase lane failPc : Nat) :
    (emitAssertB2LaneEq hAddr expBase lane failPc).length = 50 := by
  simp only [emitAssertB2LaneEq, List.length_append, List.length_cons, List.length_nil,
    emitLoadAbs_len, emitPackR0123_len, emitAssertScratchLimbEq_len]

private theorem emitAssertB2EqLimbs_len (hAddr expBase failPc : Nat) :
    (emitAssertB2EqLimbs hAddr expBase failPc).length = 200 := by
  simp only [emitAssertB2EqLimbs, List.length_append, emitAssertB2LaneEq_len]

private theorem emitLoadCm_len (circMetaBase ciAddr field : Nat) :
    (emitLoadCm circMetaBase ciAddr field).length = 6 := by
  simp only [emitLoadCm, List.length_append, List.length_cons, List.length_nil, emitLoadAbs_len]

@[simp] theorem emitPhase1VkAuth_length (e : Nat) (pcs : Hop3B2SubPcs) :
    (emitPhase1VkAuth e pcs).length = 378 := by
  unfold emitPhase1VkAuth; dsimp only
  simp only [List.length_append, List.length_cons, List.length_nil,
    emitStoreR0Abs_len, emitLoadAbs_len, emitBeqImm_len,
    emitB2PushByteImm_length, emitB2PushValImm_length, emitB2PushValAddr_length,
    emitLoadCm_len, emitAssertB2EqLimbs_len]

/-! ## 2. Pure Preimage & Footprint Helpers -/

/-- Any address `≥ StdRam.APP_BASE` (`224`) is outside ALL stdlib/BLAKE2b/call-stack footprints! -/
theorem appAddr_not_b2PushDigFootprint {sp a : Nat} (_hspHi : sp + 6 < Ram.CALL_STACK_BASE + 32)
    (ha : StdRam.APP_BASE ≤ a) : ¬ B2PushFootprint sp a := by
  intro h
  unfold StdRam.APP_BASE at ha
  rcases h with h | h | h | h | h
  · rcases h with h | h | h
    · rcases h with h | h | h | ⟨_, h2⟩ | h
      · unfold B2StreamFootprint at h
        rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | ⟨_, h2⟩ <;>
          (dsimp only [Ram.B2_NEXT_H, Ram.SCRATCH0, Ram.BLK_WORD_IDX, Ram.BLK_BYTE_IN_WORD,
            Ram.BLK_BYTE_MUL, Ram.BLK_TOTAL_BYTES, Ram.BLK_IS_FIRST, Ram.BLK_DOM_OR_HPREV,
            Ram.BLK_LAST_H, Ram.BLK_CUR_LO, Ram.BLK_CUR_HI, Ram.BLK_TMP, Ram.B2_S0, Ram.B2_S1,
            StdRam.S14, Ram.RET0, Ram.BLK_W] at *; omega)
      · unfold Ram.ARG0 at h; omega
      · unfold Ram.SP at h; omega
      · unfold Ram.CALL_STACK_BASE at h2; omega
      · unfold StdRam.S15 at h; omega
    · unfold StdRam.S12 at h; omega
    · unfold StdRam.S13 at h; omega
  · unfold StdRam.S8 at h; omega
  · unfold StdRam.S9 at h; omega
  · unfold StdRam.S10 at h; omega
  · unfold StdRam.S11 at h; omega

theorem appAddr_not_b2PushWordFootprint {sp a : Nat} (hspHi : sp + 6 < Ram.CALL_STACK_BASE + 32)
    (ha : StdRam.APP_BASE ≤ a) : ¬ B2PushWordFootprint sp a :=
  fun h => appAddr_not_b2PushDigFootprint hspHi ha (Or.inl h)

theorem appAddr_not_b2PushByteFootprint {sp a : Nat} (hspHi : sp + 6 < Ram.CALL_STACK_BASE + 32)
    (ha : StdRam.APP_BASE ≤ a) : ¬ B2PushByteFootprint sp a :=
  fun h => appAddr_not_b2PushDigFootprint hspHi ha (Or.inl (Or.inl h))

theorem appAddr_not_b2StreamFootprint {a : Nat} (ha : StdRam.APP_BASE ≤ a) : ¬ B2StreamFootprint a := by
  have h := appAddr_not_b2PushDigFootprint (sp := Ram.CALL_STACK_BASE) (by decide) ha
  exact fun hs => h (Or.inl (Or.inl (Or.inl hs)))

theorem appAddr_not_callStack {a : Nat} (ha : StdRam.APP_BASE ≤ a) :
    ¬ (Ram.CALL_STACK_BASE ≤ a ∧ a < Ram.CALL_STACK_BASE + 32) := by
  unfold StdRam.APP_BASE Ram.CALL_STACK_BASE at *; omega

/-- The key decoder hands off both the read-only one cell (42) and application
RAM. They lie outside the entire BLAKE2b scratch and call-stack footprint. -/
abbrev VkSaved (a : Nat) : Prop := a = Ram.CONST_ONE ∨ StdRam.APP_BASE ≤ a

theorem VkSaved.not_push {sp a : Nat} (ha : VkSaved a) : ¬ B2PushFootprint sp a := by
  rcases ha with rfl | app
  · have low : ¬ B2PushFootprint 0 Ram.CONST_ONE := by
      unfold B2PushFootprint B2PushWordFootprint B2PushByteFootprint B2StreamFootprint
      decide
    exact fun h => low (b2PushFootprint_mono (Nat.zero_le sp) h)
  · exact not_b2PushFootprint_of_ge app

theorem VkSaved.not_word {sp a : Nat} (ha : VkSaved a) : ¬ B2PushWordFootprint sp a :=
  fun h => VkSaved.not_push ha (Or.inl h)

theorem VkSaved.not_byte {sp a : Nat} (ha : VkSaved a) : ¬ B2PushByteFootprint sp a :=
  fun h => VkSaved.not_word ha (Or.inl h)

theorem VkSaved.not_stream {a : Nat} (ha : VkSaved a) : ¬ B2StreamFootprint a :=
  fun h => VkSaved.not_byte (sp := 0) ha (Or.inl h)

theorem VkSaved.not_stack {a : Nat} (ha : VkSaved a) :
    ¬ (Ram.CALL_STACK_BASE ≤ a ∧ a < Ram.CALL_STACK_BASE + 32) := by
  unfold VkSaved Ram.CONST_ONE StdRam.APP_BASE Ram.CALL_STACK_BASE at *
  omega

theorem VkSaved.ne_arg {a : Nat} (ha : VkSaved a) : a ≠ Ram.ARG0 := by
  unfold VkSaved Ram.CONST_ONE StdRam.APP_BASE Ram.ARG0 at *
  omega

theorem VkSaved.ne_sp {a : Nat} (ha : VkSaved a) : a ≠ Ram.SP := by
  unfold VkSaved Ram.CONST_ONE StdRam.APP_BASE Ram.SP at *
  omega

private theorem pushWord64_data_toList_length (ba : ByteArray) (u : UInt64) :
    (LittleEndian.pushWord64 ba u).data.toList.length = ba.data.toList.length + 8 := by
  unfold LittleEndian.pushWord64
  simp only [ByteArray.push, Array.toList_push, List.length_append, List.length_cons, List.length_nil]

private theorem digest64_toBytes_length (d : Digest64) :
    d.toBytes.data.toList.length = 64 := by
  rcases d with ⟨w0, w1, w2, w3, w4, w5, w6, w7⟩
  unfold Digest64.toBytes
  simp only [List.foldl_cons, List.foldl_nil, pushWord64_data_toList_length]
  rfl

private theorem b2h_ord_mono {a b c d e : Nat} (hle : b ≤ a + c)
    (hord : 8 * (a + d) + 8 < Goldilocks.order) (hce : c + e ≤ d) :
    8 * (b + e) + 8 < Goldilocks.order :=
  Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_left 8 (by omega)) 8) hord

private theorem hop3Phase1MemInv_congr_va {m1 m2 : Nat → GoldilocksExt5}
    {sys : System Goldilocks Digest64} {vkMeta : V7VkDigestMeta}
    (hEq : ∀ a, StdRam.APP_BASE ≤ a → a ≠ Hop3ProdRam.t 0 → m2 a = m1 a)
    (hP1 : Hop3Phase1MemInv m1 sys vkMeta) : Hop3Phase1MemInv m2 sys vkMeta := by
  have hA : ∀ a, Hop3ProdRam.tBase + 20 ≤ a → m2 a = m1 a := fun a ha =>
    hEq a (by unfold Hop3ProdRam.tBase StdRam.APP_BASE at *; omega) (by unfold Hop3ProdRam.t Hop3ProdRam.tBase at *; omega)
  have hPC : ∀ a, Hop3ProdRam.prepCommit ≤ a → a < Hop3ProdRam.prepCommit + 16 → m2 a = m1 a := fun a h1 h2 =>
    hEq a (by unfold Hop3ProdRam.prepCommit StdRam.APP_BASE at *; omega)
      (by unfold Hop3ProdRam.prepCommit Hop3ProdRam.t Hop3ProdRam.tBase at *; omega)
  have hF := hP1.fri_ok
  refine {
    fri_ok := ⟨by rw [hEq _ (by decide) (by decide)]; exact hF.1,
      by rw [hEq _ (by decide) (by decide)]; exact hF.2.1,
      by rw [hEq _ (by decide) (by decide)]; exact hF.2.2.1,
      by rw [hEq _ (by decide) (by decide)]; exact hF.2.2.2.1,
      by rw [hEq _ (by decide) (by decide)]; exact hF.2.2.2.2.1,
      by rw [hEq _ (by decide) (by decide)]; exact hF.2.2.2.2.2.1,
      by rw [hEq _ (by decide) (by decide)]; exact hF.2.2.2.2.2.2.1,
      by rw [hEq _ (by decide) (by decide)]; exact hF.2.2.2.2.2.2.2.1,
      hF.2.2.2.2.2.2.2.2⟩
    maxLogDeg_eq := hP1.maxLogDeg_eq
    ncirc_pos := hP1.ncirc_pos
    ncirc_le := hP1.ncirc_le
    prepIdx_size := hP1.prepIdx_size
    lkpPref_size := hP1.lkpPref_size
    userMax_size := hP1.userMax_size
    mem_nCirc := by rw [hEq _ (by decide) (by decide)]; exact hP1.mem_nCirc
    circuits_ok := fun ci hci => by
      have hc := hP1.circuits_ok ci hci
      have hcm : ∀ off, m2 (Hop3ProdRam.circMeta + 16 * ci + off) = m1 (Hop3ProdRam.circMeta + 16 * ci + off) :=
        fun off => hA _ (by unfold Hop3ProdRam.circMeta Hop3ProdRam.tBase; omega)
      have hNo : circNodeOff m2 ci = circNodeOff m1 ci := by unfold circNodeOff; rw [hcm]
      have hZo : circZeroOff m2 ci = circZeroOff m1 ci := by unfold circZeroOff; rw [hcm]
      have hLo : circLkpOff m2 ci = circLkpOff m1 ci := by unfold circLkpOff; rw [hcm]
      refine {
        nodeOff_bound := by rw [hNo]; exact hc.nodeOff_bound
        zeroOff_bound := by rw [hZo]; exact hc.zeroOff_bound
        lkpOff_bound := by rw [hLo]; exact hc.lkpOff_bound
        mainW_pos := hc.mainW_pos, mainW_le := hc.mainW_le, prepW_le := hc.prepW_le
        maxDeg_lt := hc.maxDeg_lt, gsize_pos := hc.gsize_pos, gsize_le := hc.gsize_le
        lkpPref_le := hc.lkpPref_le, userMax_lt := hc.userMax_lt
        s2w_eq := hc.s2w_eq, s2w_le := hc.s2w_le, cc_eq := hc.cc_eq
        qd_le_blowup := hc.qd_le_blowup, qd_mul5_le := hc.qd_mul5_le
        prep_spec := by
          rcases hc.prep_spec with ⟨h1, h2, h3, h4, h5⟩ | ⟨plh, ridx, h1, h2, h3, h4, h5, h6, h7, h8⟩
          · exact Or.inl ⟨h1, h2, h3, by rw [hcm, h4], by rw [hcm, h5]⟩
          · exact Or.inr ⟨plh, ridx, h1, h2, h3, h4, h5, h6, by rw [hcm, h7], by rw [hcm, h8]⟩
        cm_mainW := by rw [hcm, hc.cm_mainW]
        cm_prepW := by rw [hcm, hc.cm_prepW]
        cm_prepH := by rw [hcm, hc.cm_prepH]
        cm_maxDeg := by rw [hcm, hc.cm_maxDeg]
        cm_gsize := by rw [hcm, hc.cm_gsize]
        cm_nodeOff := by rw [hNo, hcm, hc.cm_nodeOff]
        cm_nodeLen := by rw [hcm, hc.cm_nodeLen]
        cm_lkpPref := by rw [hcm, hc.cm_lkpPref]
        cm_zeroOff := by rw [hZo, hcm, hc.cm_zeroOff]
        cm_zeroLen := by rw [hcm, hc.cm_zeroLen]
        cm_lkpOff := by rw [hLo, hcm, hc.cm_lkpOff]
        cm_lkpLen := by rw [hcm, hc.cm_lkpLen]
        cm_userMax := by rw [hcm, hc.cm_userMax]
        cm_qd := by rw [hcm, hc.cm_qd]
        nodes_ok := fun i hi => by
          obtain ⟨deg, hnd⟩ := hc.nodes_ok i hi
          refine ⟨deg, ?_⟩
          rw [hNo, hA _ (by unfold Hop3ProdRam.nodeMeta Hop3ProdRam.tBase; omega)]
          unfold NodeCellOk at hnd ⊢
          refine ⟨hnd.1, hnd.2.1, ?_⟩
          cases hnd' : (sys.circuits[ci]'hci).graph.nodes[i]'hi with
          | const a =>
            rw [hnd'] at hnd
            rcases hnd.2.2 with ⟨hc0, cidx, hcidx, hc1, hcp⟩
            exact ⟨hc0, cidx, hcidx, hc1, by rw [hA _ (by unfold Hop3ProdRam.constPool Hop3ProdRam.tBase; omega), hcp]⟩
          | var col => rw [hnd'] at hnd; exact hnd.2.2
          | pub idx => rw [hnd'] at hnd; exact hnd.2.2
          | isFirstRow => rw [hnd'] at hnd; exact hnd.2.2
          | isLastRow => rw [hnd'] at hnd; exact hnd.2.2
          | isTransition => rw [hnd'] at hnd; exact hnd.2.2
          | add a b => rw [hnd'] at hnd; exact hnd.2.2
          | sub a b => rw [hnd'] at hnd; exact hnd.2.2
          | mul a b => rw [hnd'] at hnd; exact hnd.2.2
          | neg a => rw [hnd'] at hnd; exact hnd.2.2
        zeros_ok := fun i hi => by
          have ⟨h1, h2⟩ := hc.zeros_ok i hi
          exact ⟨h1, by rw [hZo, hA _ (by unfold Hop3ProdRam.zeros Hop3ProdRam.tBase; omega), h2]⟩
        lookups_ok := fun j hj => by
          obtain ⟨argOff, h1, h2, h3, h4, h5, h6⟩ := hc.lookups_ok j hj
          rw [hLo, hA _ (by unfold Hop3ProdRam.lkpMeta Hop3ProdRam.tBase; omega)]
          exact ⟨argOff, h1, h2, h3, h4, h5, fun k hk =>
            ⟨(h6 k hk).1, by rw [hA _ (by unfold Hop3ProdRam.lkpArgs Hop3ProdRam.tBase; omega)]; exact (h6 k hk).2⟩⟩
      }
    prepCommit_ok := by
      have hp := hP1.prepCommit_ok
      cases hpc : sys.preprocessedCommit with
      | none =>
        rw [hpc] at hp; exact ⟨by rw [hEq _ (by decide) (by decide), hp.1], hp.2⟩
      | some pcDig =>
        rw [hpc] at hp
        exact ⟨by rw [hEq _ (by decide) (by decide), hp.1],
          fun w hw => by
            rw [hPC _ (by omega) (by omega), hPC _ (by omega) (by omega)]
            exact hp.2.1 w hw, hp.2.2⟩
  }

private theorem encFelt_ofNat_eq {n : Nat} (hn : n < Goldilocks.order) :
    Wire.encFelt (Goldilocks.ofNat n) = Wire.encU64 n := by
  unfold Wire.encFelt
  change Wire.encU64 (Goldilocks.ofNat n).toNat = _
  rw [gl_toNat_ofNat_of_lt hn]

private theorem codeAt_peel_va {prog : Array VmInstr} {base : Nat} {xs ys : List VmInstr} {nx ny : Nat}
    (h : CodeAt prog base (xs ++ ys)) (hLen : (xs ++ ys).length = nx + ny)
    (hy : ys.length = ny) :
    CodeAt prog base xs ∧ CodeAt prog (base + nx) ys ∧ xs.length = nx := by
  have hx : xs.length = nx := by rw [List.length_append, hy] at hLen; omega
  exact ⟨codeAt_append_left h, hx ▸ codeAt_append_right h, hx⟩

private theorem lt_ord_va {n : Nat} (h : n < 40000) : n < Goldilocks.order := by
  rw [gl_order_val]; omega

/-! ## 3. Certified Option 1A `DOM_V7_VK_AUTH` Authentication (`exec_emitPhase1VkAuth`) -/

section VkAuthProofs

variable {prog : Array VmInstr} {pubIo : PubIoMap} {memSize : Nat} {tape : VmTape}

/-- Wrapper around `emitSubB2Init` that additionally witnesses `st1.mem Ram.B2_NEXT_H = st0.mem Ram.B2_NEXT_H`
(since `sub_b2_init` only clears `BLK_*` and never touches `B2_NEXT_H`). -/
theorem exec_subB2Init_keepB2N {pc zeroBlkPc retPc sp domId : Nat}
    (hret : retPc < Goldilocks.order) (hpcOrd : pc + 35 < Goldilocks.order)
    (hzOrd : zeroBlkPc < Goldilocks.order) (hdom : domId < numBlake2bDomains)
    (hspLo : Ram.CALL_STACK_BASE ≤ sp) (hspHi : sp + 1 < Ram.CALL_STACK_BASE + 32)
    (hcZero : CodeAt prog zeroBlkPc emitSubB2ZeroBlk)
    (hcode : CodeAt prog pc (emitSubB2Init zeroBlkPc)) :
    ExecLeadsP prog pubIo memSize tape pc retPc
      (fun st => st.r3 = Goldilocks.ofNat retPc ∧
        st.mem Ram.ARG0 = GoldilocksExt5.embed (Goldilocks.ofNat domId) ∧
        st.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp))
      (fun st0 st1 =>
        B2StreamInv tape st1.mem domId [] ∧
        st1.mem Ram.SP = st0.mem Ram.SP ∧
        st1.mem Ram.B2_NEXT_H = st0.mem Ram.B2_NEXT_H ∧
        MemAgreeOn (fun a => a ≠ Ram.SP ∧ ¬ B2StreamFootprint a ∧
          ¬ (sp ≤ a ∧ a < Ram.CALL_STACK_BASE + 32)) st0.mem st1.mem) := by
  intro fuel st0 hpc ⟨hr3, hArg, hsp⟩ hrun0
  have hcodeR : CodeAt prog pc (emitPushRa ++ ([insJal zeroBlkPc] ++ (emitSetReg 1 0 ++
      ([insMoviNat 0, insExt5FromR0, insStoreMem Ram.BLK_TOTAL_BYTES,
        insMoviNat 1, insExt5FromR0, insStoreMem Ram.BLK_IS_FIRST,
        insLoadMem Ram.ARG0, insStoreMem Ram.BLK_DOM_OR_HPREV] ++ emitPopRaAndRet)))) := by
    simpa only [emitSubB2Init, List.append_assoc] using hcode
  have ⟨hcPush, hr1⟩ := codeAt_split hcodeR (n := 14) (by simp)
  have ⟨hcJal, hr2⟩ := codeAt_split hr1 (n := 1) (by simp)
  have ⟨hcS0, hr3'⟩ := codeAt_split (codeAt_reidx (pc + 15) hr2 (by clear * -; omega)) (n := 2) (by simp)
  have ⟨hcBody, hcPopR⟩ := codeAt_split (codeAt_reidx (pc + 17) hr3' (by clear * -; omega)) (n := 8) (by simp)
  have hcPop := codeAt_reidx (pc + 25) hcPopR (by clear * -; omega)
  obtain ⟨f1, st1, hf1, hs1, hpc1, ⟨sp', _, _, hsp', hm1⟩, hrun1⟩ :=
    exec_emitPushRa hcPush fuel st0 hpc ⟨sp, hsp, hspLo, hspHi⟩ hrun0
  have hspEq : sp' = sp := by
    have h := congrArg GoldilocksExt5.c0 (hsp'.symm.trans hsp)
    exact gl_ofNat_inj_of_lt (by rw [gl_order_val]; dsimp only [Ram.CALL_STACK_BASE] at hspHi; omega)
      (by rw [gl_order_val]; dsimp only [Ram.CALL_STACK_BASE] at hspHi; omega) (by simpa [GoldilocksExt5.embed] using h)
  subst sp'
  obtain ⟨f2, st2, hf2, hs2, hpc2, hq2, hrun2⟩ :=
    exec_jal (pc := pc + 14) (target := zeroBlkPc) hzOrd (codeAt_head hcJal) f1 st1 hpc1 trivial hrun1
  obtain ⟨f3, st3, hf3, hs3, hpc3, ⟨hW3, hWI3, hBIW3, hLO3, hHI3, hTMP3, hMUL3, _, hfrZ⟩, hrun3⟩ :=
    exec_subB2ZeroBlk (pc := zeroBlkPc) (retPc := pc + 15) (by clear * - hpcOrd; omega) hcZero f2 st2 hpc2 (by rw [hq2]) hrun2
  obtain ⟨f4, st4, hf4, hs4, hpc4, hq4, hrun4⟩ :=
    exec_emitSetReg_ne0 (pc := pc + 15) (dst := 1) (val := 0) (by decide) (by decide) hcS0 f3 st3 hpc3 trivial hrun3
  obtain ⟨f5, st5, hf5, hs5, hpc5, hq5, hrun5⟩ := exec_moviNat 0 (codeAt_head hcBody) f4 st4 hpc4 trivial hrun4
  obtain ⟨f6, st6, hf6, hs6, hpc6, hq6, hrun6⟩ := exec_ext5FromR0 (codeAt_head (codeAt_tail hcBody)) f5 st5 hpc5 trivial hrun5
  obtain ⟨f7, st7, hf7, hs7, hpc7, ⟨_, hq7⟩, hrun7⟩ := exec_storeMem (codeAt_head (codeAt_tail (codeAt_tail hcBody))) f6 st6 hpc6 trivial hrun6
  obtain ⟨f8, st8, hf8, hs8, hpc8, hq8, hrun8⟩ := exec_moviNat 1 (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hcBody)))) f7 st7 hpc7 trivial hrun7
  have hcB4 := codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hcBody)))
  obtain ⟨f9, st9, hf9, hs9, hpc9, hq9, hrun9⟩ := exec_ext5FromR0 (codeAt_head hcB4) f8 st8 hpc8 trivial hrun8
  obtain ⟨f10, st10, hf10, hs10, hpc10, ⟨_, hq10⟩, hrun10⟩ := exec_storeMem (codeAt_head (codeAt_tail hcB4)) f9 st9 hpc9 trivial hrun9
  obtain ⟨f11, st11, hf11, hs11, hpc11, ⟨_, hq11⟩, hrun11⟩ := exec_loadMem (codeAt_head (codeAt_tail (codeAt_tail hcB4))) f10 st10 hpc10 trivial hrun10
  obtain ⟨f12, st12, hf12, hs12, hpc12, ⟨_, hq12⟩, hrun12⟩ := exec_storeMem (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hcB4)))) f11 st11 hpc11 trivial hrun11
  have hB2N3 : st3.mem Ram.B2_NEXT_H = st0.mem Ram.B2_NEXT_H := by
    rw [hfrZ Ram.B2_NEXT_H ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩,
        hq2, hm1, memWrite_ne (by clear * - hspLo; dsimp only [Ram.B2_NEXT_H, Ram.CALL_STACK_BASE] at *; omega), memWrite_ne (by decide)]
  have hArg3 : st3.mem Ram.ARG0 = GoldilocksExt5.embed (Goldilocks.ofNat domId) := by
    rw [hfrZ Ram.ARG0 ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩,
        hq2, hm1, memWrite_ne (by clear * - hspHi; dsimp only [Ram.ARG0, Ram.CALL_STACK_BASE] at *; omega), memWrite_ne (by decide), hArg]
  have hZAdd : ∀ a, a < 200 → ((Goldilocks.ofNat 0).add (Goldilocks.ofNat a)).toNat = a := fun a ha => by
    rw [gl_ofNat_zero, gl_zero_add, gl_toNat_ofNat_of_lt (lt_ord_va (by omega))]
  have hs10_eq : st10.r1 = Goldilocks.ofNat 0 ∧
      st10.mem = memWrite (memWrite st3.mem Ram.BLK_TOTAL_BYTES (GoldilocksExt5.embed (Goldilocks.ofNat 0)))
        Ram.BLK_IS_FIRST (GoldilocksExt5.embed (Goldilocks.ofNat 1)) := by
    simp only [hq10, hq9, hq8, hq7, hq6, hq5, hq4, VmState.setReg,
      hZAdd Ram.BLK_TOTAL_BYTES (by decide), hZAdd Ram.BLK_IS_FIRST (by decide), and_self]
  have hm12 : st12.mem = memWrite (memWrite (memWrite st3.mem
      Ram.BLK_TOTAL_BYTES (GoldilocksExt5.embed (Goldilocks.ofNat 0)))
      Ram.BLK_IS_FIRST (GoldilocksExt5.embed (Goldilocks.ofNat 1)))
      Ram.BLK_DOM_OR_HPREV (GoldilocksExt5.embed (Goldilocks.ofNat domId)) := by
    simp only [hq12, hq11, hs10_eq.1, hs10_eq.2, hZAdd Ram.ARG0 (by decide),
      hZAdd Ram.BLK_DOM_OR_HPREV (by decide),
      memWrite_ne (show Ram.ARG0 ≠ Ram.BLK_IS_FIRST by decide),
      memWrite_ne (show Ram.ARG0 ≠ Ram.BLK_TOTAL_BYTES by decide), hArg3]
  have hSP3 : st3.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat (sp + 1)) := by
    rw [hfrZ Ram.SP ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩,
        hq2, hm1, memWrite_ne (by clear * - hspLo; dsimp only [Ram.SP, Ram.CALL_STACK_BASE] at *; omega), memWrite_same]
  have hSp3 : st3.mem sp = GoldilocksExt5.embed (Goldilocks.ofNat retPc) := by
    rw [hfrZ sp ⟨by clear * - hspLo hspHi; dsimp only [Ram.BLK_W, Ram.CALL_STACK_BASE] at *; omega,
        by clear * - hspHi; dsimp only [Ram.BLK_WORD_IDX, Ram.CALL_STACK_BASE] at *; omega,
        by clear * - hspHi; dsimp only [Ram.BLK_BYTE_IN_WORD, Ram.CALL_STACK_BASE] at *; omega,
        by clear * - hspHi; dsimp only [Ram.BLK_CUR_LO, Ram.CALL_STACK_BASE] at *; omega,
        by clear * - hspHi; dsimp only [Ram.BLK_CUR_HI, Ram.CALL_STACK_BASE] at *; omega,
        by clear * - hspHi; dsimp only [Ram.BLK_TMP, Ram.CALL_STACK_BASE] at *; omega,
        by clear * - hspHi; dsimp only [Ram.BLK_BYTE_MUL, Ram.CALL_STACK_BASE] at *; omega⟩,
        hq2, hm1, memWrite_same, hr3]
  obtain ⟨f13, st13, hf13, hs13, hpc13, hq13, hrun13⟩ :=
    exec_emitPopRaAndRet_at (pc := pc + 25) (sp := sp) (retPc := retPc) hspLo (by clear * - hspHi; omega) hret hcPop
      f12 st12 (by clear * - hpc12; omega)
      ⟨by rw [hm12, memWrite_ne (by decide), memWrite_ne (by decide), memWrite_ne (by decide), hSP3],
       by rw [hm12, memWrite_ne (by clear * - hspHi; dsimp only [Ram.BLK_DOM_OR_HPREV, Ram.CALL_STACK_BASE] at *; omega),
              memWrite_ne (by clear * - hspHi; dsimp only [Ram.BLK_IS_FIRST, Ram.CALL_STACK_BASE] at *; omega),
              memWrite_ne (by clear * - hspHi; dsimp only [Ram.BLK_TOTAL_BYTES, Ram.CALL_STACK_BASE] at *; omega), hSp3]; rfl⟩ hrun12
  have hm13 : st13.mem = memWrite st12.mem Ram.SP (GoldilocksExt5.embed (Goldilocks.ofNat sp)) := by rw [hq13]
  refine ⟨f13, st13,
    by clear * - hf1 hf2 hf3 hf4 hf5 hf6 hf7 hf8 hf9 hf10 hf11 hf12 hf13; omega,
    by clear * - hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8 hs9 hs10 hs11 hs12 hs13; omega,
    hpc13, ⟨?_, by rw [hm13, memWrite_same, hsp],
    by rw [hm13, memWrite_ne (by decide), hm12, memWrite_ne (by decide), memWrite_ne (by decide), memWrite_ne (by decide), hB2N3], ?_⟩, hrun13⟩
  · unfold B2StreamInv; dsimp only
    have hnf0 : b2NumFull ([] : List UInt8).length = 0 := rfl
    rw [hnf0]; simp only [List.length_nil, Nat.mul_zero, Nat.sub_zero, Nat.zero_div, Nat.zero_mod, ↓reduceIte]
    refine ⟨hdom, by decide,
      by rw [hm13, memWrite_ne (by decide), hm12, memWrite_ne (by decide), memWrite_ne (by decide), memWrite_same],
      by rw [hm13, memWrite_ne (by decide), hm12, memWrite_ne (by decide), memWrite_same],
      by rw [hm13, memWrite_ne (by decide), hm12, memWrite_same],
      by rw [hm13, memWrite_ne (by decide), hm12, memWrite_ne (by decide), memWrite_ne (by decide), memWrite_ne (by decide), hWI3],
      by rw [hm13, memWrite_ne (by decide), hm12, memWrite_ne (by decide), memWrite_ne (by decide), memWrite_ne (by decide), hBIW3],
      by rw [hm13, memWrite_ne (by decide), hm12, memWrite_ne (by decide), memWrite_ne (by decide), memWrite_ne (by decide), hTMP3]; rfl,
      by rw [hm13, memWrite_ne (by decide), hm12, memWrite_ne (by decide), memWrite_ne (by decide), memWrite_ne (by decide), hMUL3]; rfl,
      fun w hw => by omega,
      fun w _ hw2 => by rw [hm13, memWrite_ne (by unfold Ram.BLK_W Ram.SP; omega), hm12,
        memWrite_ne (by unfold Ram.BLK_W Ram.BLK_DOM_OR_HPREV; omega),
        memWrite_ne (by unfold Ram.BLK_W Ram.BLK_IS_FIRST; omega),
        memWrite_ne (by unfold Ram.BLK_W Ram.BLK_TOTAL_BYTES; omega)]; exact hW3 w hw2,
      by simp only [show (0 : Nat) < 16 from by decide, ↓reduceIte]
         have hw0 : blockWord (bytesBlock ⟨#[]⟩ 0) 0 = 0 := rfl
         rw [hm13, memWrite_ne (by decide), memWrite_ne (by decide), hm12,
             memWrite_ne (by decide), memWrite_ne (by decide), memWrite_ne (by decide),
             memWrite_ne (by decide), memWrite_ne (by decide), memWrite_ne (by decide), hLO3, hHI3]
         exact ⟨rfl, rfl⟩⟩
  · intro a ⟨haSP, haB2, haCS⟩
    have hneSp : a ≠ sp := fun h => haCS ⟨by omega, by clear * - h hspHi; omega⟩
    rw [hm13, memWrite_ne haSP, hm12,
        memWrite_ne (fun h => haB2 (by simp [B2StreamFootprint, h])),
        memWrite_ne (fun h => haB2 (by simp [B2StreamFootprint, h])),
        memWrite_ne (fun h => haB2 (by simp [B2StreamFootprint, h])),
        hfrZ a ⟨fun h => haB2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))))))))))))),
          fun h => haB2 (by simp [B2StreamFootprint, h]), fun h => haB2 (by simp [B2StreamFootprint, h]),
          fun h => haB2 (by simp [B2StreamFootprint, h]), fun h => haB2 (by simp [B2StreamFootprint, h]),
          fun h => haB2 (by simp [B2StreamFootprint, h]), fun h => haB2 (by simp [B2StreamFootprint, h])⟩,
        hq2, hm1, memWrite_ne hneSp, memWrite_ne haSP]

/-- Helper: push `pLb, pLfp, pMla, pNq, pCpow, pQpow, nCirc` (`63` instrs) + `t[0] := 0` (`6` instrs). -/
private theorem exec_vkAuth_headerParams {pc sp : Nat} {pcs : Hop3B2SubPcs}
    {sys : System Goldilocks Digest64} {vkMeta : V7VkDigestMeta} {bs0 : List UInt8}
    (hpcOrd : pc + 69 < Goldilocks.order) (hbs0 : bs0.length = 73)
    (hspLo : Ram.CALL_STACK_BASE ≤ sp) (hspHi : sp + 6 < Ram.CALL_STACK_BASE + 32)
    (hSubs : Hop3B2SubsCode prog pcs)
    (hcode : CodeAt prog pc (
      emitB2PushValAddr Hop3ProdRam.pLb pcs.pushValPc ++
      emitB2PushValAddr Hop3ProdRam.pLfp pcs.pushValPc ++
      emitB2PushValAddr Hop3ProdRam.pMla pcs.pushValPc ++
      emitB2PushValAddr Hop3ProdRam.pNq pcs.pushValPc ++
      emitB2PushValAddr Hop3ProdRam.pCpow pcs.pushValPc ++
      emitB2PushValAddr Hop3ProdRam.pQpow pcs.pushValPc ++
      emitB2PushValAddr Hop3ProdRam.nCirc pcs.pushValPc ++
      [insMoviNat 0] ++ emitStoreR0Abs (Hop3ProdRam.t 0))) :
    ExecLeadsP prog pubIo memSize tape pc (pc + 69)
      (fun st =>
        st.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        8 * ((st.mem Ram.B2_NEXT_H).c0.toNat + 1500) + 8 < Goldilocks.order ∧
        Hop3Phase1MemInv st.mem sys vkMeta ∧
        B2StreamInv tape st.mem 24 bs0)
      (fun st0 st1 =>
        st1.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        st1.mem (Hop3ProdRam.t 0) = GoldilocksExt5.embed (Goldilocks.ofNat 0) ∧
        (st1.mem Ram.B2_NEXT_H).c0.toNat ≤ (st0.mem Ram.B2_NEXT_H).c0.toNat + 1500 ∧
        B2StreamInv tape st1.mem 24 (
          bs0 ++ Wire.encU64 sys.fri.logBlowup ++ Wire.encU64 sys.fri.logFinalPolyLen ++
          Wire.encU64 sys.fri.maxLogArity ++ Wire.encU64 sys.fri.numQueries ++
          Wire.encU64 sys.fri.commitPowBits ++ Wire.encU64 sys.fri.queryPowBits ++
          Wire.encU64 sys.circuits.size) ∧
        MemAgreeOn (fun a => VkSaved a ∧ a ≠ Hop3ProdRam.t 0) st0.mem st1.mem) := by
  intro fuel st0 hpc ⟨hSP, hhOrd, hP1, hInv0⟩ hrun0
  have hlen : (emitB2PushValAddr Hop3ProdRam.pLb pcs.pushValPc ++
      emitB2PushValAddr Hop3ProdRam.pLfp pcs.pushValPc ++ emitB2PushValAddr Hop3ProdRam.pMla pcs.pushValPc ++
      emitB2PushValAddr Hop3ProdRam.pNq pcs.pushValPc ++ emitB2PushValAddr Hop3ProdRam.pCpow pcs.pushValPc ++
      emitB2PushValAddr Hop3ProdRam.pQpow pcs.pushValPc ++ emitB2PushValAddr Hop3ProdRam.nCirc pcs.pushValPc ++
      [insMoviNat 0] ++ emitStoreR0Abs (Hop3ProdRam.t 0)).length = 69 := by
    simp only [List.length_append, List.length_cons, List.length_nil, emitStoreR0Abs_len, emitB2PushValAddr_length]
  have ⟨p7, hcT0S, l7⟩ := codeAt_peel_va hcode hlen (nx := 64) (ny := 5) (emitStoreR0Abs_len _)
  have ⟨p6, hcT0M, l6⟩ := codeAt_peel_va p7 l7 (nx := 63) (ny := 1) rfl
  have ⟨p5, hcNC, l5⟩ := codeAt_peel_va p6 l6 (nx := 54) (ny := 9) (emitB2PushValAddr_length _ _)
  have ⟨p4, hcQp, l4⟩ := codeAt_peel_va p5 l5 (nx := 45) (ny := 9) (emitB2PushValAddr_length _ _)
  have ⟨p3, hcCp, l3⟩ := codeAt_peel_va p4 l4 (nx := 36) (ny := 9) (emitB2PushValAddr_length _ _)
  have ⟨p2, hcNq, l2⟩ := codeAt_peel_va p3 l3 (nx := 27) (ny := 9) (emitB2PushValAddr_length _ _)
  have ⟨p1, hcMl, l1⟩ := codeAt_peel_va p2 l2 (nx := 18) (ny := 9) (emitB2PushValAddr_length _ _)
  have ⟨hcLb, hcLf, _⟩ := codeAt_peel_va p1 l1 (nx := 9) (ny := 9) (emitB2PushValAddr_length _ _)
  clear hcode hlen p7 l7 p6 l6 p5 l5 p4 l4 p3 l3 p2 l2 p1 l1
  have hPushAddr : ∀ {pcA addr : Nat} (val : Nat) {bs : List UInt8} (fIn : Nat) (stIn : VmState),
      pcA + 9 < Goldilocks.order → addr < 40000 → val < 40000 → bs.length + 8 < 2 ^ 32 →
      CodeAt prog pcA (emitB2PushValAddr addr pcs.pushValPc) →
      stIn.pc = pcA →
      stIn.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) →
      stIn.mem addr = GoldilocksExt5.embed (Goldilocks.ofNat val) →
      8 * ((stIn.mem Ram.B2_NEXT_H).c0.toNat + 208) + 8 < Goldilocks.order →
      B2StreamInv tape stIn.mem 24 bs →
      runMicroVmFuel prog pubIo memSize tape fIn stIn = some true →
      ∃ fOut stOut, fOut < fIn ∧ stIn.step < stOut.step ∧ stOut.pc = pcA + 9 ∧
        stOut.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        (stOut.mem Ram.B2_NEXT_H).c0.toNat ≤ (stIn.mem Ram.B2_NEXT_H).c0.toNat + 208 ∧
        B2StreamInv tape stOut.mem 24 (bs ++ Wire.encU64 val) ∧
        MemAgreeOn VkSaved stIn.mem stOut.mem ∧
        runMicroVmFuel prog pubIo memSize tape fOut stOut = some true := by
    intro pcA addr val bs fIn stIn hpcA haddrLt hvalLt hLenA hcA hpcIn hSPIn hValIn hhIn hInvIn hrunIn
    obtain ⟨fO, stO, hfO, hsO, hpcO, ⟨hSPO, hBO, hInvO, hFrO⟩, hrunO⟩ :=
      exec_emitB2PushValAddr (pc := pcA) (addr := addr) (pushValPc := pcs.pushValPc)
        (pushU32WordPc := pcs.pushU32WPc) (flushPc := pcs.flushPc) (pushBytePc := pcs.pushBytePc)
        (zeroPc := pcs.zeroPc) (feed8Pc := pcs.feed8Pc) (feed5Pc := pcs.feed5Pc) (sp := sp) (domId := 24)
        (lt_ord_va haddrLt) hpcA hSubs.pushValOrd hSubs.pushUWOrd hSubs.pushBOrd hSubs.flushOrd
        hSubs.zeroOrd hSubs.feed8Ord hSubs.feed5Ord hspLo (by clear * - hspHi; omega) hLenA
        hcA hSubs.cPushVal hSubs.cPushUW hSubs.cPushB hSubs.cFlush hSubs.cZero hSubs.cFeed8 hSubs.cFeed5
        fIn stIn hpcIn ⟨hSPIn, hhIn, hInvIn⟩ hrunIn
    rw [hValIn] at hInvO; dsimp only [GoldilocksExt5.embed] at hInvO
    rw [encFelt_ofNat_eq (lt_ord_va hvalLt)] at hInvO
    exact ⟨fO, stO, hfO, hsO, hpcO, hSPO, hBO, hInvO,
      fun a ha => hFrO a (VkSaved.not_word ha), hrunO⟩
  rcases hP1.fri_ok with ⟨hMLb, hMLfp, hMMla, hMNq, hMCp, hMQp, _, _, _, hLbLe, hLfpLe, _, _, _, hMlaLe, _, hNqLe, hCpLe, hQpLe, _⟩
  have hE8 : ∀ x, (Wire.encU64 x).length = 8 := fun _ => rfl
  obtain ⟨fg1, stg1, hfg1, hsg1, hpcg1, hSPg1, hBg1, hInvg1, hFrg1, hrung1⟩ :=
    hPushAddr sys.fri.logBlowup fuel st0 (by clear * - hpcOrd; omega) (by decide) (by clear * - hLbLe; omega)
      (by clear * - hbs0; omega) hcLb hpc hSP hMLb (by clear * - hhOrd; omega) hInv0 hrun0
  obtain ⟨fg2, stg2, hfg2, hsg2, hpcg2, hSPg2, hBg2, hInvg2, hFrg2, hrung2⟩ :=
    hPushAddr sys.fri.logFinalPolyLen fg1 stg1 (by clear * - hpcOrd; omega) (by decide) (by clear * - hLfpLe; omega)
      (by simp only [List.length_append, hbs0, hE8]; omega) hcLf hpcg1 hSPg1 (by rw [hFrg1 _ (by decide), hMLfp])
      (by clear * - hhOrd hBg1; omega) hInvg1 hrung1
  obtain ⟨fg3, stg3, hfg3, hsg3, hpcg3, hSPg3, hBg3, hInvg3, hFrg3, hrung3⟩ :=
    hPushAddr sys.fri.maxLogArity fg2 stg2 (by clear * - hpcOrd; omega) (by decide) (by clear * - hMlaLe; omega)
      (by simp only [List.length_append, hbs0, hE8]; omega) hcMl hpcg2 hSPg2 (by rw [hFrg2 _ (by decide), hFrg1 _ (by decide), hMMla])
      (by clear * - hhOrd hBg1 hBg2; omega) hInvg2 hrung2
  obtain ⟨fg4, stg4, hfg4, hsg4, hpcg4, hSPg4, hBg4, hInvg4, hFrg4, hrung4⟩ :=
    hPushAddr sys.fri.numQueries fg3 stg3 (by clear * - hpcOrd; omega) (by decide) (by clear * - hNqLe; unfold Hop3ProdRam.maxQueries at hNqLe; omega)
      (by simp only [List.length_append, hbs0, hE8]; omega) hcNq hpcg3 hSPg3 (by rw [hFrg3 _ (by decide), hFrg2 _ (by decide), hFrg1 _ (by decide), hMNq])
      (by clear * - hhOrd hBg1 hBg2 hBg3; omega) hInvg3 hrung3
  obtain ⟨fg5, stg5, hfg5, hsg5, hpcg5, hSPg5, hBg5, hInvg5, hFrg5, hrung5⟩ :=
    hPushAddr sys.fri.commitPowBits fg4 stg4 (by clear * - hpcOrd; omega) (by decide) (by clear * - hCpLe; omega)
      (by simp only [List.length_append, hbs0, hE8]; omega) hcCp hpcg4 hSPg4 (by rw [hFrg4 _ (by decide), hFrg3 _ (by decide), hFrg2 _ (by decide), hFrg1 _ (by decide), hMCp])
      (by clear * - hhOrd hBg1 hBg2 hBg3 hBg4; omega) hInvg4 hrung4
  obtain ⟨fg6, stg6, hfg6, hsg6, hpcg6, hSPg6, hBg6, hInvg6, hFrg6, hrung6⟩ :=
    hPushAddr sys.fri.queryPowBits fg5 stg5 (by clear * - hpcOrd; omega) (by decide) (by clear * - hQpLe; omega)
      (by simp only [List.length_append, hbs0, hE8]; omega) hcQp hpcg5 hSPg5 (by rw [hFrg5 _ (by decide), hFrg4 _ (by decide), hFrg3 _ (by decide), hFrg2 _ (by decide), hFrg1 _ (by decide), hMQp])
      (by clear * - hhOrd hBg1 hBg2 hBg3 hBg4 hBg5; omega) hInvg5 hrung5
  obtain ⟨fg7, stg7, hfg7, hsg7, hpcg7, hSPg7, hBg7, hInvg7, hFrg7, hrung7⟩ :=
    hPushAddr sys.circuits.size fg6 stg6 (by clear * - hpcOrd; omega) (by decide) (by have h := hP1.ncirc_le; clear * - h; unfold Hop3ProdRam.maxCirc at h; omega)
      (by simp only [List.length_append, hbs0, hE8]; omega) hcNC hpcg6 hSPg6 (by rw [hFrg6 _ (by decide), hFrg5 _ (by decide), hFrg4 _ (by decide), hFrg3 _ (by decide), hFrg2 _ (by decide), hFrg1 _ (by decide), hP1.mem_nCirc])
      (by clear * - hhOrd hBg1 hBg2 hBg3 hBg4 hBg5 hBg6; omega) hInvg6 hrung6
  obtain ⟨fh0, sth0, hfh0, hsh0, hpch0, hqh0, hrunh0⟩ := exec_moviNat 0 (codeAt_head hcT0M) fg7 stg7 hpcg7 trivial hrung7
  obtain ⟨fh1, sth1, hfh1, hsh1, hpch1, hqh1, hrunh1⟩ := exec_emitStoreR0Abs (lt_ord_va (by decide)) hcT0S fh0 sth0 hpch0 trivial hrunh0
  have hmh1 : sth1.mem = memWrite stg7.mem (Hop3ProdRam.t 0) (GoldilocksExt5.embed (Goldilocks.ofNat 0)) := by
    simp only [hqh1, hqh0]
  refine ⟨fh1, sth1,
    by clear * - hfg1 hfg2 hfg3 hfg4 hfg5 hfg6 hfg7 hfh0 hfh1; omega,
    by clear * - hsg1 hsg2 hsg3 hsg4 hsg5 hsg6 hsg7 hsh0 hsh1; omega,
    by clear * - hpch1; omega,
    ⟨by rw [hmh1, memWrite_ne (by decide), hSPg7],
     by rw [hmh1, memWrite_same],
     by rw [hmh1, memWrite_ne (by decide)]; clear * - hBg1 hBg2 hBg3 hBg4 hBg5 hBg6 hBg7; omega,
     b2StreamInv_congr_mem (fun a ha => by
       rw [hmh1, memWrite_ne (fun h => appAddr_not_b2StreamFootprint (by rw [h]; decide) ha)]) hInvg7,
     fun a ⟨haApp, haNe⟩ => by
       rw [hmh1, memWrite_ne haNe, hFrg7 a haApp, hFrg6 a haApp, hFrg5 a haApp, hFrg4 a haApp,
           hFrg3 a haApp, hFrg2 a haApp, hFrg1 a haApp]⟩, hrunh1⟩

/-- Helper: execute `emitPhase1VkAuth` header (`pc .. pc + 97`, pushing `v7_vk_dig`, `1u8`, `0u64`,
`lb, lfp, mla, nq, cpow, qpow, n_circ`, initializing `t[0] = 0`). -/
private theorem exec_vkAuth_header {pc sp : Nat} {pcs : Hop3B2SubPcs}
    {sys : System Goldilocks Digest64} {vkMeta : V7VkDigestMeta} {vkDig : Digest64}
    (hpcOrd : pc + 378 < Goldilocks.order)
    (hspLo : Ram.CALL_STACK_BASE ≤ sp) (hspHi : sp + 6 < Ram.CALL_STACK_BASE + 32)
    (hSubs : Hop3B2SubsCode prog pcs)
    (hHdr : CodeAt prog pc (
      [insMoviNat 24] ++ emitStoreR0Abs Ram.ARG0 ++ [insJal pcs.initPc] ++
      [insMoviNat Hop3ProdRam.v7VkDig] ++ emitStoreR0Abs Ram.ARG0 ++ [insJal pcs.pushDigPc] ++
      emitB2PushByteImm 1 pcs.pushBytePc ++
      emitB2PushValImm 0 pcs.pushValPc ++
      emitB2PushValAddr Hop3ProdRam.pLb pcs.pushValPc ++
      emitB2PushValAddr Hop3ProdRam.pLfp pcs.pushValPc ++
      emitB2PushValAddr Hop3ProdRam.pMla pcs.pushValPc ++
      emitB2PushValAddr Hop3ProdRam.pNq pcs.pushValPc ++
      emitB2PushValAddr Hop3ProdRam.pCpow pcs.pushValPc ++
      emitB2PushValAddr Hop3ProdRam.pQpow pcs.pushValPc ++
      emitB2PushValAddr Hop3ProdRam.nCirc pcs.pushValPc ++
      [insMoviNat 0] ++ emitStoreR0Abs (Hop3ProdRam.t 0))) :
    ExecLeadsP prog pubIo memSize tape pc (pc + 97)
      (fun st =>
        st.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        8 * ((st.mem Ram.B2_NEXT_H).c0.toNat + 3500) + 8 < Goldilocks.order ∧
        Hop3Phase1MemInv st.mem sys vkMeta ∧
        DigestLimbsAt st.mem Hop3ProdRam.v7VkDig vkDig)
      (fun st0 st1 =>
        let prefBytes : List UInt8 :=
          vkDig.toBytes.data.toList ++
          Wire.encU8 1 ++ Wire.encU64 0 ++
          Wire.encU64 sys.fri.logBlowup ++ Wire.encU64 sys.fri.logFinalPolyLen ++
          Wire.encU64 sys.fri.maxLogArity ++ Wire.encU64 sys.fri.numQueries ++
          Wire.encU64 sys.fri.commitPowBits ++ Wire.encU64 sys.fri.queryPowBits ++
          Wire.encU64 sys.circuits.size
        st1.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        st1.mem (Hop3ProdRam.t 0) = GoldilocksExt5.embed (Goldilocks.ofNat 0) ∧
        (st1.mem Ram.B2_NEXT_H).c0.toNat ≤ (st0.mem Ram.B2_NEXT_H).c0.toNat + 3400 ∧
        B2StreamInv tape st1.mem 24 prefBytes ∧
        MemAgreeOn (fun a => VkSaved a ∧ a ≠ Hop3ProdRam.t 0) st0.mem st1.mem) := by
  intro fuel st0 hpc ⟨hSP, hhOrd, hP1, hVkDig⟩ hrun0
  have hHdrR : CodeAt prog pc (
      ([insMoviNat 24] ++ emitStoreR0Abs Ram.ARG0 ++ [insJal pcs.initPc] ++
       [insMoviNat Hop3ProdRam.v7VkDig] ++ emitStoreR0Abs Ram.ARG0 ++ [insJal pcs.pushDigPc] ++
       emitB2PushByteImm 1 pcs.pushBytePc ++ emitB2PushValImm 0 pcs.pushValPc) ++
      (emitB2PushValAddr Hop3ProdRam.pLb pcs.pushValPc ++
       emitB2PushValAddr Hop3ProdRam.pLfp pcs.pushValPc ++
       emitB2PushValAddr Hop3ProdRam.pMla pcs.pushValPc ++
       emitB2PushValAddr Hop3ProdRam.pNq pcs.pushValPc ++
       emitB2PushValAddr Hop3ProdRam.pCpow pcs.pushValPc ++
       emitB2PushValAddr Hop3ProdRam.pQpow pcs.pushValPc ++
       emitB2PushValAddr Hop3ProdRam.nCirc pcs.pushValPc ++
       [insMoviNat 0] ++ emitStoreR0Abs (Hop3ProdRam.t 0))) := by
    simpa only [List.append_assoc] using hHdr
  have hlenPre : ([insMoviNat 24] ++ emitStoreR0Abs Ram.ARG0 ++ [insJal pcs.initPc] ++
      [insMoviNat Hop3ProdRam.v7VkDig] ++ emitStoreR0Abs Ram.ARG0 ++ [insJal pcs.pushDigPc] ++
      emitB2PushByteImm 1 pcs.pushBytePc ++ emitB2PushValImm 0 pcs.pushValPc).length = 28 := by
    simp only [List.length_append, List.length_cons, List.length_nil, emitStoreR0Abs_len,
      emitB2PushByteImm_length, emitB2PushValImm_length]
  have ⟨hcPre, hcParamsR⟩ := codeAt_split hHdrR (n := 28) hlenPre
  have hcParams := codeAt_reidx (pc + 28) hcParamsR (by clear * -; omega)
  have ⟨p6, hcCap, l6⟩ := codeAt_peel_va hcPre hlenPre (nx := 21) (ny := 7) (emitB2PushValImm_length _ _)
  have ⟨p5, hcPin, l5⟩ := codeAt_peel_va p6 l6 (nx := 14) (ny := 7) (emitB2PushByteImm_length _ _)
  have ⟨p4, hcDigJ, l4⟩ := codeAt_peel_va p5 l5 (nx := 13) (ny := 1) rfl
  have ⟨p3, hcDigS, l3⟩ := codeAt_peel_va p4 l4 (nx := 8) (ny := 5) (emitStoreR0Abs_len _)
  have ⟨p2, hcDigM, l2⟩ := codeAt_peel_va p3 l3 (nx := 7) (ny := 1) rfl
  have ⟨p1, hcInitJ, l1⟩ := codeAt_peel_va p2 l2 (nx := 6) (ny := 1) rfl
  have ⟨hcInitM, hcInitS, _⟩ := codeAt_peel_va p1 l1 (nx := 1) (ny := 5) (emitStoreR0Abs_len _)
  clear hHdr hHdrR hcPre hlenPre hcParamsR p6 l6 p5 l5 p4 l4 p3 l3 p2 l2 p1 l1
  -- Step 1: `sub_b2_init(24)` (`pc .. pc + 7`):
  obtain ⟨fa0, sta0, hfa0, hsa0, hpca0, hqa0, hruna0⟩ := exec_moviNat 24 (codeAt_head hcInitM) fuel st0 hpc trivial hrun0
  obtain ⟨fa1, sta1, hfa1, hsa1, hpca1, hqa1, hruna1⟩ := exec_emitStoreR0Abs (lt_ord_va (by decide)) hcInitS fa0 sta0 hpca0 trivial hruna0
  obtain ⟨fa2, sta2, hfa2, hsa2, hpca2, hqa2, hruna2⟩ := exec_jal (pc := pc + 6) (by clear * - hSubs; have := hSubs.initOrd; omega) (codeAt_head hcInitJ) fa1 sta1 hpca1 trivial hruna1
  have hma2 : sta2.r3 = Goldilocks.ofNat (pc + 7) ∧ sta2.mem = memWrite st0.mem Ram.ARG0 (GoldilocksExt5.embed (Goldilocks.ofNat 24)) := by
    simp only [hqa2, hqa1, hqa0, and_self]
  obtain ⟨fb0, stb0, hfb0, hsb0, hpcb0, ⟨hInv0, hSP0, hB2N0, hFr0⟩, hrunb0⟩ :=
    exec_subB2Init_keepB2N (pc := pcs.initPc) (zeroBlkPc := pcs.zeroPc) (retPc := pc + 7) (sp := sp) (domId := 24)
      (by clear * - hpcOrd; omega) hSubs.initOrd hSubs.zeroOrd (by decide) hspLo (by clear * - hspHi; omega)
      hSubs.cZero hSubs.cInit fa2 sta2 hpca2
      ⟨hma2.1, by rw [hma2.2, memWrite_same], by rw [hma2.2, memWrite_ne (by decide), hSP]⟩ hruna2
  have hSP0' : stb0.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) := by
    rw [hSP0, hma2.2, memWrite_ne (by decide), hSP]
  have hApp0 : MemAgreeOn VkSaved st0.mem stb0.mem := fun a ha => by
    rw [hFr0 a ⟨VkSaved.ne_sp ha, VkSaved.not_stream ha,
        fun ⟨h1, h2⟩ => VkSaved.not_stack ha ⟨by clear * - hspLo h1; omega, h2⟩⟩,
        hma2.2, memWrite_ne (VkSaved.ne_arg ha)]
  have hB0 : (stb0.mem Ram.B2_NEXT_H).c0.toNat = (st0.mem Ram.B2_NEXT_H).c0.toNat := by
    rw [hB2N0, hma2.2, memWrite_ne (by decide)]
  -- Step 2: `sub_b2_push_digest_limbs(v7VkDig)` (`pc + 7 .. pc + 14`):
  obtain ⟨fc0, stc0, hfc0, hsc0, hpcc0, hqc0, hrunc0⟩ := exec_moviNat Hop3ProdRam.v7VkDig (codeAt_head hcDigM) fb0 stb0 hpcb0 trivial hrunb0
  obtain ⟨fc1, stc1, hfc1, hsc1, hpcc1, hqc1, hrunc1⟩ := exec_emitStoreR0Abs (lt_ord_va (by decide)) hcDigS fc0 stc0 hpcc0 trivial hrunc0
  obtain ⟨fc2, stc2, hfc2, hsc2, hpcc2, hqc2, hrunc2⟩ := exec_jal (pc := pc + 13) (by clear * - hSubs; have := hSubs.pushDigOrd; omega) (codeAt_head hcDigJ) fc1 stc1 hpcc1 trivial hrunc1
  have hmc2 : stc2.r3 = Goldilocks.ofNat (pc + 14) ∧ stc2.mem = memWrite stb0.mem Ram.ARG0 (GoldilocksExt5.embed (Goldilocks.ofNat Hop3ProdRam.v7VkDig)) := by
    simp only [hqc2, hqc1, hqc0, and_self]
  have hInvC2 : B2StreamInv tape stc2.mem 24 [] :=
    b2StreamInv_congr_mem (fun a ha => by rw [hmc2.2, memWrite_ne (fun h => not_b2StreamFootprint_of_eq (Or.inl h) ha)]) hInv0
  have hDigC2 : DigestLimbsAt stc2.mem Hop3ProdRam.v7VkDig vkDig := fun w hw => by
    have h0 := hApp0 (Hop3ProdRam.v7VkDig + 2 * w) (by right; unfold Hop3ProdRam.v7VkDig StdRam.APP_BASE; omega)
    have h1 := hApp0 (Hop3ProdRam.v7VkDig + 2 * w + 1) (by right; unfold Hop3ProdRam.v7VkDig StdRam.APP_BASE; omega)
    rw [hmc2.2, memWrite_ne (by unfold Hop3ProdRam.v7VkDig Ram.ARG0; omega),
        memWrite_ne (by unfold Hop3ProdRam.v7VkDig Ram.ARG0; omega), h0, h1]
    exact hVkDig w hw
  have hOrdC2 : 8 * ((stc2.mem Ram.B2_NEXT_H).c0.toNat + 8 * 208) + 8 < Goldilocks.order := by
    rw [hmc2.2, memWrite_ne (by decide), hB0]
    exact b2h_ord_mono (c := 0) (le_refl _) hhOrd (by decide)
  obtain ⟨fd0, std0, hfd0, hsd0, hpcd0, ⟨hSP1, hB1, hInv1, hFr1⟩, hrund0⟩ :=
    exec_subB2PushDigestLimbs (pc := pcs.pushDigPc) (pushU32WordPc := pcs.pushU32WPc)
      (flushPc := pcs.flushPc) (pushBytePc := pcs.pushBytePc) (zeroPc := pcs.zeroPc)
      (feed8Pc := pcs.feed8Pc) (feed5Pc := pcs.feed5Pc) (retPc := pc + 14) (sp := sp) (domId := 24)
      (base := Hop3ProdRam.v7VkDig) (d := vkDig) (bs := [])
      (by clear * - hpcOrd; omega) hSubs.pushDigOrd hSubs.pushUWOrd hSubs.pushBOrd hSubs.flushOrd
      hSubs.zeroOrd hSubs.feed8Ord hSubs.feed5Ord (lt_ord_va (by decide))
      hspLo hspHi (by decide)
      (fun i _ => appAddr_not_b2PushDigFootprint hspHi (by unfold Hop3ProdRam.v7VkDig StdRam.APP_BASE; omega))
      hSubs.cPushDig hSubs.cPushUW hSubs.cPushB hSubs.cFlush hSubs.cZero hSubs.cFeed8 hSubs.cFeed5
      fc2 stc2 hpcc2
      ⟨hmc2.1, by rw [hmc2.2, memWrite_ne (by decide), hSP0'], by rw [hmc2.2, memWrite_same], hOrdC2, hDigC2, hInvC2⟩ hrunc2
  have hB1' : (std0.mem Ram.B2_NEXT_H).c0.toNat ≤ (st0.mem Ram.B2_NEXT_H).c0.toNat + 1664 := by
    rw [hmc2.2, memWrite_ne (by decide), hB0] at hB1; exact hB1
  have hApp1 : MemAgreeOn VkSaved st0.mem std0.mem := fun a ha => by
    rw [hFr1 a (VkSaved.not_push ha), hmc2.2,
        memWrite_ne (VkSaved.ne_arg ha), hApp0 a ha]
  -- Step 3: `push_byte(1)`, `push_val(0)` (`pc + 14 .. pc + 28`):
  have hDigL := digest64_toBytes_length vkDig
  have hE1 : (Wire.encU8 1).length = 1 := rfl
  have hE8 : (Wire.encU64 0).length = 8 := rfl
  obtain ⟨fe1, ste1, hfe1, hse1, hpce1, ⟨hSP2, hB2, hInv2, hFr2⟩, hrune1⟩ :=
    exec_emitB2PushByteImm (pc := pc + 14) (pushBytePc := pcs.pushBytePc) (flushPc := pcs.flushPc)
      (zeroPc := pcs.zeroPc) (feed8Pc := pcs.feed8Pc) (feed5Pc := pcs.feed5Pc) (sp := sp) (domId := 24)
      (b := 1) (by clear * - hpcOrd; omega) hSubs.pushBOrd hSubs.flushOrd hSubs.zeroOrd hSubs.feed8Ord hSubs.feed5Ord
      hspLo (by clear * - hspHi; omega) (by decide)
      (by rw [List.nil_append, hDigL]; omega) hcPin hSubs.cPushB hSubs.cFlush hSubs.cZero hSubs.cFeed8 hSubs.cFeed5
      fd0 std0 hpcd0 ⟨hSP1, by clear * - hhOrd hB1'; omega, hInv1⟩ hrund0
  obtain ⟨fe2, ste2, hfe2, hse2, hpce2, ⟨hSP3, hB3, hInv3, hFr3⟩, hrune2⟩ :=
    exec_emitB2PushValImm (pc := pc + 21) (pushValPc := pcs.pushValPc) (pushU32WordPc := pcs.pushU32WPc)
      (flushPc := pcs.flushPc) (pushBytePc := pcs.pushBytePc) (zeroPc := pcs.zeroPc)
      (feed8Pc := pcs.feed8Pc) (feed5Pc := pcs.feed5Pc) (sp := sp) (domId := 24) (v := 0)
      (lt_ord_va (by decide)) (by clear * - hpcOrd; omega) hSubs.pushValOrd hSubs.pushUWOrd hSubs.pushBOrd
      hSubs.flushOrd hSubs.zeroOrd hSubs.feed8Ord hSubs.feed5Ord hspLo (by clear * - hspHi; omega)
      (by simp only [List.length_append, List.nil_append, hDigL, hE1]; omega)
      hcCap hSubs.cPushVal hSubs.cPushUW hSubs.cPushB hSubs.cFlush hSubs.cZero hSubs.cFeed8 hSubs.cFeed5
      fe1 ste1 hpce1 ⟨hSP2, by clear * - hhOrd hB1' hB2; omega, hInv2⟩ hrune1
  have hApp3 : MemAgreeOn VkSaved st0.mem ste2.mem := fun a ha => by
    rw [hFr3 a (VkSaved.not_word ha), hFr2 a (VkSaved.not_byte ha), hApp1 a ha]
  have hB3' : (ste2.mem Ram.B2_NEXT_H).c0.toNat ≤ (st0.mem Ram.B2_NEXT_H).c0.toNat + 1898 := by
    clear * - hB1' hB2 hB3; omega
  have hInv3' : B2StreamInv tape ste2.mem 24 (vkDig.toBytes.data.toList ++ Wire.encU8 1 ++ Wire.encU64 0) := by
    simpa only [List.nil_append] using hInv3
  have hP1E2 : Hop3Phase1MemInv ste2.mem sys vkMeta :=
    hop3Phase1MemInv_congr_va (fun a ha _ => hApp3 a (Or.inr ha)) hP1
  -- Step 4: Push the 7 params `pLb..nCirc` + `t[0] := 0` (`pc + 28 .. pc + 97`):
  obtain ⟨fg, stg, hfg, hsg, hpcg, ⟨hSPg, hT0g, hBg, hInvg, hFrg⟩, hrung⟩ :=
    exec_vkAuth_headerParams (pc := pc + 28) (sp := sp) (pcs := pcs) (sys := sys) (vkMeta := vkMeta)
      (bs0 := vkDig.toBytes.data.toList ++ Wire.encU8 1 ++ Wire.encU64 0)
      (by clear * - hpcOrd; omega) (by simp only [List.length_append, hDigL, hE1, hE8])
      hspLo hspHi hSubs hcParams fe2 ste2 (by clear * - hpce2; omega)
      ⟨hSP3, b2h_ord_mono hB3' hhOrd (by decide), hP1E2, hInv3'⟩ hrune2
  exact ⟨fg, stg,
    by clear * - hfa0 hfa1 hfa2 hfb0 hfc0 hfc1 hfc2 hfd0 hfe1 hfe2 hfg; omega,
    by clear * - hsa0 hsa1 hsa2 hsb0 hsc0 hsc1 hsc2 hsd0 hse1 hse2 hsg; omega,
    by clear * - hpcg; omega,
    ⟨hSPg, hT0g, by clear * - hB3' hBg; omega, hInvg,
     fun a ⟨haApp, haNe⟩ => by rw [hFrg a ⟨haApp, haNe⟩, hApp3 a haApp]⟩, hrung⟩

/-- Helper: execute `p1_va_circ` loop (`pc .. pc + 49`, streaming `(prep_h, prep_idx, 20)` for all circuits). -/
private theorem exec_vkAuth_circLoop {pc sp : Nat} {pcs : Hop3B2SubPcs}
    {sys : System Goldilocks Digest64} {vkMeta : V7VkDigestMeta} {hdrBytes : List UInt8}
    (hpcOrd : pc + 49 < Goldilocks.order) (hHdrLen : hdrBytes.length = 129)
    (hspLo : Ram.CALL_STACK_BASE ≤ sp) (hspHi : sp + 6 < Ram.CALL_STACK_BASE + 32)
    (hSubs : Hop3B2SubsCode prog pcs)
    (hcode : CodeAt prog pc (
      emitLoadAbs Hop3ProdRam.nCirc ++ [insMovFromR0 2] ++ emitLoadAbs (Hop3ProdRam.t 0) ++ [insBeq 2 (pc + 49)] ++
      emitLoadCm Hop3ProdRam.circMeta (Hop3ProdRam.t 0) CmOff.PREP_H ++ emitStoreR0Abs Ram.ARG0 ++ [insJal pcs.pushValPc] ++
      emitLoadCm Hop3ProdRam.circMeta (Hop3ProdRam.t 0) CmOff.PREP_IDX ++ emitStoreR0Abs Ram.ARG0 ++ [insJal pcs.pushValPc] ++
      emitB2PushValImm 20 pcs.pushValPc ++
      emitLoadAbs (Hop3ProdRam.t 0) ++ [insAddi 1] ++ emitStoreR0Abs (Hop3ProdRam.t 0) ++ [insJmp pc])) :
    ExecLeadsS prog pubIo memSize tape pc (pc + 49)
      (fun st =>
        st.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        st.mem (Hop3ProdRam.t 0) = GoldilocksExt5.embed (Goldilocks.ofNat 0) ∧
        8 * ((st.mem Ram.B2_NEXT_H).c0.toNat + 20400) + 8 < Goldilocks.order ∧
        Hop3Phase1MemInv st.mem sys vkMeta ∧
        B2StreamInv tape st.mem 24 hdrBytes)
      (fun st0 st1 =>
        let circBytes (ci : Nat) : List UInt8 :=
          let c := sys.circuits.getD ci default
          let prepIdx := match sys.preprocessedIndices.getD ci none with | some idx => idx | none => 0xFFFF
          Wire.encU64 c.preprocessedHeight ++ Wire.encU64 prepIdx ++ Wire.encU64 20
        st1.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        (st1.mem Ram.B2_NEXT_H).c0.toNat ≤ (st0.mem Ram.B2_NEXT_H).c0.toNat + 624 * sys.circuits.size ∧
        B2StreamInv tape st1.mem 24 (hdrBytes ++ (List.range sys.circuits.size).flatMap circBytes) ∧
        MemAgreeOn (fun a => VkSaved a ∧ a ≠ Hop3ProdRam.t 0) st0.mem st1.mem) := by
  intro fuel st0 hpc ⟨hSP0, hT00, hhOrd, hP1, hInv0⟩ hrun0
  have hlen : (emitLoadAbs Hop3ProdRam.nCirc ++ [insMovFromR0 2] ++ emitLoadAbs (Hop3ProdRam.t 0) ++ [insBeq 2 (pc + 49)] ++
      emitLoadCm Hop3ProdRam.circMeta (Hop3ProdRam.t 0) CmOff.PREP_H ++ emitStoreR0Abs Ram.ARG0 ++ [insJal pcs.pushValPc] ++
      emitLoadCm Hop3ProdRam.circMeta (Hop3ProdRam.t 0) CmOff.PREP_IDX ++ emitStoreR0Abs Ram.ARG0 ++ [insJal pcs.pushValPc] ++
      emitB2PushValImm 20 pcs.pushValPc ++
      emitLoadAbs (Hop3ProdRam.t 0) ++ [insAddi 1] ++ emitStoreR0Abs (Hop3ProdRam.t 0) ++ [insJmp pc]).length = 49 := by
    simp only [List.length_append, List.length_cons, List.length_nil, emitLoadAbs_len, emitStoreR0Abs_len,
      emitLoadCm_len, emitB2PushValImm_length]
  have ⟨q12, hcLJmp, lq12⟩ := codeAt_peel_va hcode hlen (nx := 48) (ny := 1) rfl
  have ⟨q11, hcLSt, lq11⟩ := codeAt_peel_va q12 lq12 (nx := 43) (ny := 5) (emitStoreR0Abs_len _)
  have ⟨q10, hcLAdd, lq10⟩ := codeAt_peel_va q11 lq11 (nx := 42) (ny := 1) rfl
  have ⟨q9, hcLLd2, lq9⟩ := codeAt_peel_va q10 lq10 (nx := 39) (ny := 3) (emitLoadAbs_len _)
  have ⟨q8, hcL20, lq8⟩ := codeAt_peel_va q9 lq9 (nx := 32) (ny := 7) (emitB2PushValImm_length _ _)
  have ⟨q7, hcLIdxJ, lq7⟩ := codeAt_peel_va q8 lq8 (nx := 31) (ny := 1) rfl
  have ⟨q6, hcLIdxS, lq6⟩ := codeAt_peel_va q7 lq7 (nx := 26) (ny := 5) (emitStoreR0Abs_len _)
  have ⟨q5, hcLIdxCm, lq5⟩ := codeAt_peel_va q6 lq6 (nx := 20) (ny := 6) (emitLoadCm_len _ _ _)
  have ⟨q4, hcLPhJ, lq4⟩ := codeAt_peel_va q5 lq5 (nx := 19) (ny := 1) rfl
  have ⟨q3, hcLPhS, lq3⟩ := codeAt_peel_va q4 lq4 (nx := 14) (ny := 5) (emitStoreR0Abs_len _)
  have ⟨q2, hcLPhCm, lq2⟩ := codeAt_peel_va q3 lq3 (nx := 8) (ny := 6) (emitLoadCm_len _ _ _)
  have ⟨q1, hcLBeq, lq1⟩ := codeAt_peel_va q2 lq2 (nx := 7) (ny := 1) rfl
  have ⟨q0, hcLLdT0, lq0⟩ := codeAt_peel_va q1 lq1 (nx := 4) (ny := 3) (emitLoadAbs_len _)
  have ⟨hcLLdNC, hcLMov2, _⟩ := codeAt_peel_va q0 lq0 (nx := 3) (ny := 1) rfl
  clear hcode hlen q12 lq12 q11 lq11 q10 lq10 q9 lq9 q8 lq8 q7 lq7 q6 lq6 q5 lq5 q4 lq4 q3 lq3 q2 lq2 q1 lq1 q0 lq0
  let circBytes (ci : Nat) : List UInt8 :=
    let c := sys.circuits.getD ci default
    let prepIdx := match sys.preprocessedIndices.getD ci none with | some idx => idx | none => 0xFFFF
    Wire.encU64 c.preprocessedHeight ++ Wire.encU64 prepIdx ++ Wire.encU64 20
  let circPref (n : Nat) : List UInt8 := (List.range n).flatMap circBytes
  have hEnc8 : ∀ x, (Wire.encU64 x).length = 8 := fun _ => rfl
  have hCircPrefLen : ∀ n, (circPref n).length = 24 * n := fun n => by
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [circPref, List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.length_append, ih]
      have h24 : (circBytes n).length = 24 := rfl
      omega
  have hncMax : sys.circuits.size ≤ 32 := hP1.ncirc_le
  let LInv : VmState → Prop := fun st =>
    ∃ ci : Nat, ci ≤ sys.circuits.size ∧
      st.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
      st.mem (Hop3ProdRam.t 0) = GoldilocksExt5.embed (Goldilocks.ofNat ci) ∧
      (st.mem Ram.B2_NEXT_H).c0.toNat ≤ (st0.mem Ram.B2_NEXT_H).c0.toNat + 624 * ci ∧
      B2StreamInv tape st.mem 24 (hdrBytes ++ circPref ci) ∧
      MemAgreeOn (fun a => VkSaved a ∧ a ≠ Hop3ProdRam.t 0) st0.mem st.mem
  let LDone : VmState → Prop := fun st =>
    st.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
    (st.mem Ram.B2_NEXT_H).c0.toNat ≤ (st0.mem Ram.B2_NEXT_H).c0.toNat + 624 * sys.circuits.size ∧
    B2StreamInv tape st.mem 24 (hdrBytes ++ circPref sys.circuits.size) ∧
    MemAgreeOn (fun a => VkSaved a ∧ a ≠ Hop3ProdRam.t 0) st0.mem st.mem
  have hLoopStep : ∀ (f : Nat) (st : VmState),
      st.pc = pc → LInv st →
      runMicroVmFuel prog pubIo memSize tape f st = some true →
      (∃ f' st', f' ≤ f ∧ st.step ≤ st'.step ∧ st'.pc = pc + 49 ∧ LDone st' ∧
        runMicroVmFuel prog pubIo memSize tape f' st' = some true) ∨
      (∃ f' st', f' < f ∧ st.step < st'.step ∧ st'.pc = pc ∧ LInv st' ∧
        (∀ stEnd, LDone stEnd → LDone stEnd) ∧
        runMicroVmFuel prog pubIo memSize tape f' st' = some true) := by
    intro f st hpcL ⟨ci, hciLe, hSPL, hT0L, hBL, hInvL, hFrL⟩ hrunL
    have hNC : st.mem Hop3ProdRam.nCirc = GoldilocksExt5.embed (Goldilocks.ofNat sys.circuits.size) := by
      rw [hFrL _ ⟨by decide, by decide⟩, hP1.mem_nCirc]
    obtain ⟨fa0, sta0, hfa0, hsa0, hpca0, hqa0, hruna0⟩ := exec_emitLoadAbs (lt_ord_va (by decide)) hcLLdNC f st hpcL trivial hrunL
    obtain ⟨fa1, sta1, hfa1, hsa1, hpca1, hqa1, hruna1⟩ := exec_movFromR0 2 (by decide) (codeAt_head hcLMov2) fa0 sta0 hpca0 trivial hruna0
    obtain ⟨fa2, sta2, hfa2, hsa2, hpca2, hqa2, hruna2⟩ := exec_emitLoadAbs (lt_ord_va (by decide)) hcLLdT0 fa1 sta1 hpca1 trivial hruna1
    obtain ⟨fa3, sta3, hfa3, hsa3, hruna3, hbr⟩ :=
      exec_beq_split (rs := 2) (target := pc + 49) (by decide) (by clear * - hpcOrd; omega) (codeAt_head hcLBeq) hpca2 hruna2
    have hma2 : sta2.r0 = Goldilocks.ofNat ci ∧ sta2.r2 = Goldilocks.ofNat sys.circuits.size ∧ sta2.mem = st.mem := by
      simp only [hqa2, hqa1, hqa0, VmState.setReg, hNC, hT0L, GoldilocksExt5.embed, and_self]
    rcases hbr with ⟨heq, hsta3⟩ | ⟨hne, hsta3⟩
    · simp only [VmState.getReg, hma2.1, hma2.2.1] at heq
      have hciEq : ci = sys.circuits.size := gl_ofNat_inj_of_lt
        (lt_ord_va (by clear * - hciLe hncMax; omega)) (lt_ord_va (by clear * - hncMax; omega)) heq
      subst hciEq
      have hm3 : sta3.mem = st.mem := by rw [hsta3, hma2.2.2]
      exact Or.inl ⟨fa3, sta3, by clear * - hfa0 hfa1 hfa2 hfa3; omega, by clear * - hsa0 hsa1 hsa2 hsa3; omega,
        by rw [hsta3], ⟨by rw [hm3, hSPL], by rw [hm3]; exact hBL, by rw [hm3]; exact hInvL, fun a ha => by rw [hm3, hFrL a ha]⟩, hruna3⟩
    · simp only [VmState.getReg, hma2.1, hma2.2.1] at hne
      have hciLt : ci < sys.circuits.size := by
        by_contra hge
        have hEq : ci = sys.circuits.size := by clear * - hciLe hge; omega
        exact hne (by rw [hEq])
      have hm3 : sta3.mem = st.mem := by rw [hsta3, hma2.2.2]
      have hCirc := hP1.circuits_ok ci hciLt
      have hciToNat : (sta3.mem (Hop3ProdRam.t 0)).c0.toNat = ci := by
        rw [hm3, hT0L]; exact gl_toNat_ofNat_of_lt (lt_ord_va (by clear * - hciLt hncMax; omega))
      -- Push `CM_PREP_H`:
      have hOrdPh : 16 * (sta3.mem (Hop3ProdRam.t 0)).c0.toNat + (Hop3ProdRam.circMeta + CmOff.PREP_H) < Goldilocks.order := by
        rw [hciToNat]; exact lt_ord_va (by clear * - hciLt hncMax; unfold Hop3ProdRam.circMeta CmOff.PREP_H; omega)
      obtain ⟨fb0, stb0, hfb0, hsb0, hpcb0, ⟨_, _, hr0b0, hmb0, _, _⟩, hrunb0⟩ :=
        exec_emitLoadCm (lt_ord_va (by decide)) hcLPhCm fa3 sta3 (by rw [hsta3]) hOrdPh hruna3
      obtain ⟨fb1, stb1, hfb1, hsb1, hpcb1, hqb1, hrunb1⟩ := exec_emitStoreR0Abs (lt_ord_va (by decide)) hcLPhS fb0 stb0 hpcb0 trivial hrunb0
      obtain ⟨fb2, stb2, hfb2, hsb2, hpcb2, hqb2, hrunb2⟩ := exec_jal (pc := pc + 19) (by clear * - hSubs; have := hSubs.pushValOrd; omega) (codeAt_head hcLPhJ) fb1 stb1 hpcb1 trivial hrunb1
      have hPhMem : st.mem (Hop3ProdRam.circMeta + 16 * ci + CmOff.PREP_H) =
          GoldilocksExt5.embed (Goldilocks.ofNat (sys.circuits[ci]'hciLt).preprocessedHeight) := by
        rw [hFrL _ ⟨by right; unfold Hop3ProdRam.circMeta CmOff.PREP_H StdRam.APP_BASE; omega,
            by unfold Hop3ProdRam.circMeta CmOff.PREP_H Hop3ProdRam.t Hop3ProdRam.tBase; omega⟩]
        exact hCirc.cm_prepH
      have hPhLtOrd : (sys.circuits[ci]'hciLt).preprocessedHeight < Goldilocks.order := by
        rcases hCirc.prep_spec with ⟨h0, _⟩ | ⟨plh, _, _, hpow, _, hle, _⟩
        · rw [h0]; exact lt_ord_va (by decide)
        · rw [hpow]; have h2 : 2 ^ plh ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) (by clear * - hle; omega)
          clear * - h2; rw [gl_order_val]; omega
      have hmb2 : stb2.r3 = Goldilocks.ofNat (pc + 20) ∧
          stb2.mem = memWrite st.mem Ram.ARG0 (GoldilocksExt5.embed (Goldilocks.ofNat (sys.circuits[ci]'hciLt).preprocessedHeight)) := by
        have hr0' : stb0.r0 = Goldilocks.ofNat (sys.circuits[ci]'hciLt).preprocessedHeight := by
          rw [hr0b0, hciToNat,
              show 16 * ci + (Hop3ProdRam.circMeta + CmOff.PREP_H) = Hop3ProdRam.circMeta + 16 * ci + CmOff.PREP_H by omega,
              hm3, hPhMem]; rfl
        simp only [hqb2, hqb1, hr0', hmb0, hm3, and_self]
      have hInvB2 : B2StreamInv tape stb2.mem 24 (hdrBytes ++ circPref ci) :=
        b2StreamInv_congr_mem (fun a ha => by rw [hmb2.2, memWrite_ne (fun h => not_b2StreamFootprint_of_eq (Or.inl h) ha)]) hInvL
      obtain ⟨fb3, stb3, hfb3, hsb3, hpcb3, ⟨hSPb3, hBb3, hInvb3, hFrb3⟩, hrunb3⟩ :=
        exec_subB2PushVal (pc := pcs.pushValPc) (pushU32WordPc := pcs.pushU32WPc) (flushPc := pcs.flushPc)
          (pushBytePc := pcs.pushBytePc) (zeroPc := pcs.zeroPc) (feed8Pc := pcs.feed8Pc) (feed5Pc := pcs.feed5Pc)
          (retPc := pc + 20) (sp := sp) (domId := 24) (a := Goldilocks.ofNat (sys.circuits[ci]'hciLt).preprocessedHeight)
          (bs := hdrBytes ++ circPref ci)
          (by clear * - hpcOrd; omega) hSubs.pushUWOrd hSubs.pushBOrd hSubs.flushOrd hSubs.zeroOrd hSubs.feed8Ord hSubs.feed5Ord
          hspLo (by clear * - hspHi; omega) (by simp only [List.length_append, hHdrLen, hCircPrefLen]; clear * - hciLt hncMax; omega)
          hSubs.cPushVal hSubs.cPushUW hSubs.cPushB hSubs.cFlush hSubs.cZero hSubs.cFeed8 hSubs.cFeed5
          fb2 stb2 hpcb2 ⟨hmb2.1, by rw [hmb2.2, memWrite_ne (by decide), hSPL], by rw [hmb2.2, memWrite_same],
            by rw [hmb2.2, memWrite_ne (by decide)]; clear * - hhOrd hBL hciLt hncMax; omega, hInvB2⟩ hrunb2
      rw [encFelt_ofNat_eq hPhLtOrd] at hInvb3
      have hAppB3 : MemAgreeOn VkSaved st.mem stb3.mem := fun a ha => by
        rw [hFrb3 a (VkSaved.not_word ha), hmb2.2, memWrite_ne (VkSaved.ne_arg ha)]
      -- Push `CM_PREP_IDX`:
      let prepIdxNat : Nat := match sys.preprocessedIndices.getD ci none with | some idx => idx | none => 0xFFFF
      have hIdxMem : stb3.mem (Hop3ProdRam.circMeta + 16 * ci + CmOff.PREP_IDX) =
          GoldilocksExt5.embed (Goldilocks.ofNat prepIdxNat) := by
        rw [hAppB3 _ (by right; unfold Hop3ProdRam.circMeta CmOff.PREP_IDX StdRam.APP_BASE; omega),
            hFrL _ ⟨by right; unfold Hop3ProdRam.circMeta CmOff.PREP_IDX StdRam.APP_BASE; omega,
              by unfold Hop3ProdRam.circMeta CmOff.PREP_IDX Hop3ProdRam.t Hop3ProdRam.tBase; omega⟩]
        rcases hCirc.prep_spec with ⟨_, _, hNone, hIdxEq, _⟩ | ⟨_, ridx, _, _, _, _, hSome, _, hIdxEq, _⟩
        · simp only [prepIdxNat, hNone]; exact hIdxEq
        · simp only [prepIdxNat, hSome]; exact hIdxEq
      have hIdxLtOrd : prepIdxNat < Goldilocks.order := by
        rcases hCirc.prep_spec with ⟨_, _, hNone, _, _⟩ | ⟨_, ridx, _, _, _, _, hSome, hrLt, _, _⟩
        · simp only [prepIdxNat, hNone]; clear * -; rw [gl_order_val]; omega
        · simp only [prepIdxNat, hSome]; exact lt_ord_va (by clear * - hrLt; unfold Hop3ProdRam.maxCirc at hrLt; omega)
      have hciToNat3 : (stb3.mem (Hop3ProdRam.t 0)).c0.toNat = ci := by
        rw [hAppB3 _ (by decide), hT0L]; exact gl_toNat_ofNat_of_lt (lt_ord_va (by clear * - hciLt hncMax; omega))
      have hOrdIdx : 16 * (stb3.mem (Hop3ProdRam.t 0)).c0.toNat + (Hop3ProdRam.circMeta + CmOff.PREP_IDX) < Goldilocks.order := by
        rw [hciToNat3]; exact lt_ord_va (by clear * - hciLt hncMax; unfold Hop3ProdRam.circMeta CmOff.PREP_IDX; omega)
      obtain ⟨fc0, stc0, hfc0, hsc0, hpcc0, ⟨_, _, hr0c0, hmc0, _, _⟩, hrunc0⟩ :=
        exec_emitLoadCm (lt_ord_va (by decide)) hcLIdxCm fb3 stb3 hpcb3 hOrdIdx hrunb3
      obtain ⟨fc1, stc1, hfc1, hsc1, hpcc1, hqc1, hrunc1⟩ := exec_emitStoreR0Abs (lt_ord_va (by decide)) hcLIdxS fc0 stc0 hpcc0 trivial hrunc0
      obtain ⟨fc2, stc2, hfc2, hsc2, hpcc2, hqc2, hrunc2⟩ := exec_jal (pc := pc + 31) (by clear * - hSubs; have := hSubs.pushValOrd; omega) (codeAt_head hcLIdxJ) fc1 stc1 hpcc1 trivial hrunc1
      have hmc2 : stc2.r3 = Goldilocks.ofNat (pc + 32) ∧
          stc2.mem = memWrite stb3.mem Ram.ARG0 (GoldilocksExt5.embed (Goldilocks.ofNat prepIdxNat)) := by
        have hr0' : stc0.r0 = Goldilocks.ofNat prepIdxNat := by
          rw [hr0c0, hciToNat3,
              show 16 * ci + (Hop3ProdRam.circMeta + CmOff.PREP_IDX) = Hop3ProdRam.circMeta + 16 * ci + CmOff.PREP_IDX by omega,
              hIdxMem]; rfl
        simp only [hqc2, hqc1, hr0', hmc0, and_self]
      have hInvC2 : B2StreamInv tape stc2.mem 24 ((hdrBytes ++ circPref ci) ++ Wire.encU64 (sys.circuits[ci]'hciLt).preprocessedHeight) :=
        b2StreamInv_congr_mem (fun a ha => by rw [hmc2.2, memWrite_ne (fun h => not_b2StreamFootprint_of_eq (Or.inl h) ha)]) hInvb3
      have hBb3' : (stb3.mem Ram.B2_NEXT_H).c0.toNat ≤ (st0.mem Ram.B2_NEXT_H).c0.toNat + 624 * ci + 208 := by
        rw [hmb2.2, memWrite_ne (by decide)] at hBb3; clear * - hBL hBb3; omega
      obtain ⟨fc3, stc3, hfc3, hsc3, hpcc3, ⟨hSPc3, hBc3, hInvc3, hFrc3⟩, hrunc3⟩ :=
        exec_subB2PushVal (pc := pcs.pushValPc) (pushU32WordPc := pcs.pushU32WPc) (flushPc := pcs.flushPc)
          (pushBytePc := pcs.pushBytePc) (zeroPc := pcs.zeroPc) (feed8Pc := pcs.feed8Pc) (feed5Pc := pcs.feed5Pc)
          (retPc := pc + 32) (sp := sp) (domId := 24) (a := Goldilocks.ofNat prepIdxNat)
          (bs := (hdrBytes ++ circPref ci) ++ Wire.encU64 (sys.circuits[ci]'hciLt).preprocessedHeight)
          (by clear * - hpcOrd; omega) hSubs.pushUWOrd hSubs.pushBOrd hSubs.flushOrd hSubs.zeroOrd hSubs.feed8Ord hSubs.feed5Ord
          hspLo (by clear * - hspHi; omega) (by simp only [List.length_append, hHdrLen, hCircPrefLen, hEnc8]; clear * - hciLt hncMax; omega)
          hSubs.cPushVal hSubs.cPushUW hSubs.cPushB hSubs.cFlush hSubs.cZero hSubs.cFeed8 hSubs.cFeed5
          fc2 stc2 hpcc2 ⟨hmc2.1, by rw [hmc2.2, memWrite_ne (by decide), hSPb3], by rw [hmc2.2, memWrite_same],
            by rw [hmc2.2, memWrite_ne (by decide)]; clear * - hhOrd hBb3' hciLt hncMax; omega, hInvC2⟩ hrunc2
      rw [encFelt_ofNat_eq hIdxLtOrd] at hInvc3
      have hBc3' : (stc3.mem Ram.B2_NEXT_H).c0.toNat ≤ (st0.mem Ram.B2_NEXT_H).c0.toNat + 624 * ci + 416 := by
        rw [hmc2.2, memWrite_ne (by decide)] at hBc3; clear * - hBb3' hBc3; omega
      -- Push `20` (`V7_NUM_PUBLICS`), increment `t[0]`, `jmp pc`:
      obtain ⟨fd0, std0, hfd0, hsd0, hpcd0, ⟨hSPd0, hBd0, hInvd0, hFrd0⟩, hrund0⟩ :=
        exec_emitB2PushValImm (pc := pc + 32) (pushValPc := pcs.pushValPc) (pushU32WordPc := pcs.pushU32WPc)
          (flushPc := pcs.flushPc) (pushBytePc := pcs.pushBytePc) (zeroPc := pcs.zeroPc)
          (feed8Pc := pcs.feed8Pc) (feed5Pc := pcs.feed5Pc) (sp := sp) (domId := 24) (v := 20)
          (lt_ord_va (by decide)) (by clear * - hpcOrd; omega) hSubs.pushValOrd hSubs.pushUWOrd hSubs.pushBOrd
          hSubs.flushOrd hSubs.zeroOrd hSubs.feed8Ord hSubs.feed5Ord hspLo (by clear * - hspHi; omega)
          (by simp only [List.length_append, hHdrLen, hCircPrefLen, hEnc8]; clear * - hciLt hncMax; omega)
          hcL20 hSubs.cPushVal hSubs.cPushUW hSubs.cPushB hSubs.cFlush hSubs.cZero hSubs.cFeed8 hSubs.cFeed5
          fc3 stc3 hpcc3 ⟨hSPc3, by clear * - hhOrd hBc3' hciLt hncMax; omega, hInvc3⟩ hrunc3
      have hAppD0 : MemAgreeOn VkSaved st.mem std0.mem := fun a ha => by
        rw [hFrd0 a (VkSaved.not_word ha),
            hFrc3 a (VkSaved.not_word ha), hmc2.2,
            memWrite_ne (VkSaved.ne_arg ha), hAppB3 a ha]
      obtain ⟨fe0, ste0, hfe0, hse0, hpce0, hqe0, hrune0⟩ := exec_emitLoadAbs (lt_ord_va (by decide)) hcLLd2 fd0 std0 hpcd0 trivial hrund0
      obtain ⟨fe1, ste1, hfe1, hse1, hpce1, hqe1, hrune1⟩ := exec_addi 1 (codeAt_head hcLAdd) fe0 ste0 hpce0 trivial hrune0
      obtain ⟨fe2, ste2, hfe2, hse2, hpce2, hqe2, hrune2⟩ := exec_emitStoreR0Abs (lt_ord_va (by decide)) hcLSt fe1 ste1 hpce1 trivial hrune1
      obtain ⟨fe3, ste3, hfe3, hse3, hpce3, hqe3, hrune3⟩ := exec_jmp (pc := pc + 48) (target := pc) (by clear * - hpcOrd; omega) (codeAt_head hcLJmp) fe2 ste2 hpce2 trivial hrune2
      have hT0D0 : std0.mem (Hop3ProdRam.t 0) = GoldilocksExt5.embed (Goldilocks.ofNat ci) := by
        rw [hAppD0 (Hop3ProdRam.t 0) (by decide), hT0L]
      have hme3 : ste3.mem = memWrite std0.mem (Hop3ProdRam.t 0) (GoldilocksExt5.embed (Goldilocks.ofNat (ci + 1))) := by
        simp only [hqe3, hqe2, hqe1, hqe0, hT0D0, GoldilocksExt5.embed, gl_add_ofNat_eq]
      have hPrefSucc : hdrBytes ++ circPref (ci + 1) =
          (((hdrBytes ++ circPref ci) ++ Wire.encU64 (sys.circuits[ci]'hciLt).preprocessedHeight) ++
           Wire.encU64 prepIdxNat) ++ Wire.encU64 20 := by
        have hgetD : sys.circuits.getD ci default = sys.circuits[ci]'hciLt := by simp [Array.getD, hciLt]
        simp only [circPref, List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, circBytes, hgetD, prepIdxNat, List.append_assoc]
      refine Or.inr ⟨fe3, ste3,
        by clear * - hfa0 hfa1 hfa2 hfa3 hfb0 hfb1 hfb2 hfb3 hfc0 hfc1 hfc2 hfc3 hfd0 hfe0 hfe1 hfe2 hfe3; omega,
        by clear * - hsa0 hsa1 hsa2 hsa3 hsb0 hsb1 hsb2 hsb3 hsc0 hsc1 hsc2 hsc3 hsd0 hse0 hse1 hse2 hse3; omega,
        hpce3, ⟨ci + 1, by clear * - hciLt; omega,
          by rw [hme3, memWrite_ne (by decide), hSPd0],
          by rw [hme3, memWrite_same],
          by rw [hme3, memWrite_ne (by decide)]; clear * - hBc3' hBd0; omega,
          by rw [hPrefSucc]
             exact b2StreamInv_congr_mem (fun a ha => by
               rw [hme3, memWrite_ne (fun h => appAddr_not_b2StreamFootprint (by rw [h]; decide) ha)]) hInvd0,
          fun a ⟨haApp, haNe⟩ => by rw [hme3, memWrite_ne haNe, hAppD0 a haApp, hFrL a ⟨haApp, haNe⟩]⟩,
        fun _ h => h, hrune3⟩
  have hLInv0 : LInv st0 :=
    ⟨0, Nat.zero_le _, hSP0, hT00, by omega,
     by rw [show hdrBytes ++ circPref 0 = hdrBytes by simp [circPref]]; exact hInv0, fun _ _ => rfl⟩
  exact execLeadsS_while (prog := prog) (pubIo := pubIo) (memSize := memSize) (tape := tape)
    (pcLoop := pc) (pcExit := pc + 49) LInv (fun _ s => LDone s) hLoopStep fuel st0 hpc hLInv0 hrun0

/-- Helper: execute `p1_va_circ_done` + `p1_va_fin` (`pc .. pc + 232`, `has_prep`, optional `prep_commit`,
`sub_b2_finalize`, and `emit_assert_b2_eq_limbs(t[0], pubInnerVk, fail)`). -/
private theorem exec_vkAuth_prepAndFin {pc sp : Nat} {pcs : Hop3B2SubPcs}
    {sys : System Goldilocks Digest64} {vkMeta : V7VkDigestMeta} {vkDig innerVk : Digest64}
    (hpcOrd : pc + 232 < Goldilocks.order)
    (hspLo : Ram.CALL_STACK_BASE ≤ sp) (hspHi : sp + 6 < Ram.CALL_STACK_BASE + 32)
    (hSubs : Hop3B2SubsCode prog pcs)
    (hcode : CodeAt prog pc (
      emitLoadAbs Hop3ProdRam.hasPrep ++ emitStoreR0Abs Ram.ARG0 ++ [insJal pcs.pushBytePc] ++
      emitLoadAbs Hop3ProdRam.hasPrep ++ emitBeqImm 0 (pc + 23) ++
      [insMoviNat Hop3ProdRam.prepCommit] ++ emitStoreR0Abs Ram.ARG0 ++ [insJal pcs.pushDigPc] ++
      [insJal pcs.finPc] ++
      emitLoadAbs Ram.RET0 ++ emitStoreR0Abs (Hop3ProdRam.t 0) ++
      emitAssertB2EqLimbs (Hop3ProdRam.t 0) Hop3ProdRam.pubInnerVk pcs.failPc)) :
    ExecLeadsP prog pubIo memSize tape pc (pc + 232)
      (fun st =>
        let hdrBytes : List UInt8 :=
          vkDig.toBytes.data.toList ++ Wire.encU8 1 ++ Wire.encU64 0 ++
          Wire.encU64 sys.fri.logBlowup ++ Wire.encU64 sys.fri.logFinalPolyLen ++
          Wire.encU64 sys.fri.maxLogArity ++ Wire.encU64 sys.fri.numQueries ++
          Wire.encU64 sys.fri.commitPowBits ++ Wire.encU64 sys.fri.queryPowBits ++
          Wire.encU64 sys.circuits.size
        let circBytes (ci : Nat) : List UInt8 :=
          let c := sys.circuits.getD ci default
          let prepIdx := match sys.preprocessedIndices.getD ci none with | some idx => idx | none => 0xFFFF
          Wire.encU64 c.preprocessedHeight ++ Wire.encU64 prepIdx ++ Wire.encU64 20
        st.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        8 * ((st.mem Ram.B2_NEXT_H).c0.toNat + 2000) + 8 < Goldilocks.order ∧
        Hop3Phase1MemInv st.mem sys vkMeta ∧
        DigestLimbsAt st.mem Hop3ProdRam.pubInnerVk innerVk ∧
        B2StreamInv tape st.mem 24 (hdrBytes ++ (List.range sys.circuits.size).flatMap circBytes))
      (fun st0 st1 =>
        v7VkAuthDigest64Of sys vkDig = innerVk ∧
        st1.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        (st1.mem Ram.B2_NEXT_H).c0.toNat ≤ (st0.mem Ram.B2_NEXT_H).c0.toNat + 2000 ∧
        MemAgreeOn (fun a => VkSaved a ∧ a ≠ Hop3ProdRam.t 0) st0.mem st1.mem) := by
  intro fuel st0 hpc ⟨hSPL, hhOrd, hP1, hInnerVk, hInvL⟩ hrun0
  have hlen : (emitLoadAbs Hop3ProdRam.hasPrep ++ emitStoreR0Abs Ram.ARG0 ++ [insJal pcs.pushBytePc] ++
      emitLoadAbs Hop3ProdRam.hasPrep ++ emitBeqImm 0 (pc + 23) ++
      [insMoviNat Hop3ProdRam.prepCommit] ++ emitStoreR0Abs Ram.ARG0 ++ [insJal pcs.pushDigPc] ++
      [insJal pcs.finPc] ++ emitLoadAbs Ram.RET0 ++ emitStoreR0Abs (Hop3ProdRam.t 0) ++
      emitAssertB2EqLimbs (Hop3ProdRam.t 0) Hop3ProdRam.pubInnerVk pcs.failPc).length = 232 := by
    simp only [List.length_append, List.length_cons, List.length_nil, emitLoadAbs_len, emitStoreR0Abs_len,
      emitBeqImm_len, emitAssertB2EqLimbs_len]
  have ⟨p10, hcEq, l10⟩ := codeAt_peel_va hcode hlen (nx := 32) (ny := 200) (emitAssertB2EqLimbs_len _ _ _)
  have ⟨p9, hcFinSt, l9⟩ := codeAt_peel_va p10 l10 (nx := 27) (ny := 5) (emitStoreR0Abs_len _)
  have ⟨p8, hcFinLd, l8⟩ := codeAt_peel_va p9 l9 (nx := 24) (ny := 3) (emitLoadAbs_len _)
  have ⟨p7, hcFinJ, l7⟩ := codeAt_peel_va p8 l8 (nx := 23) (ny := 1) rfl
  have ⟨p6, hcPcJ, l6⟩ := codeAt_peel_va p7 l7 (nx := 22) (ny := 1) rfl
  have ⟨p5, hcPcS, l5⟩ := codeAt_peel_va p6 l6 (nx := 17) (ny := 5) (emitStoreR0Abs_len _)
  have ⟨p4, hcPcM, l4⟩ := codeAt_peel_va p5 l5 (nx := 16) (ny := 1) rfl
  have ⟨p3, hcHpBeq, l3⟩ := codeAt_peel_va p4 l4 (nx := 12) (ny := 4) (emitBeqImm_len _ _)
  have ⟨p2, hcHpLd2, l2⟩ := codeAt_peel_va p3 l3 (nx := 9) (ny := 3) (emitLoadAbs_len _)
  have ⟨p1, hcHpJ, l1⟩ := codeAt_peel_va p2 l2 (nx := 8) (ny := 1) rfl
  have ⟨hcHpLd1, hcHpS, _⟩ := codeAt_peel_va p1 l1 (nx := 3) (ny := 5) (emitStoreR0Abs_len _)
  clear hcode hlen p10 l10 p9 l9 p8 l8 p7 l7 p6 l6 p5 l5 p4 l4 p3 l3 p2 l2 p1 l1
  let hdrBytes : List UInt8 :=
    vkDig.toBytes.data.toList ++ Wire.encU8 1 ++ Wire.encU64 0 ++
    Wire.encU64 sys.fri.logBlowup ++ Wire.encU64 sys.fri.logFinalPolyLen ++
    Wire.encU64 sys.fri.maxLogArity ++ Wire.encU64 sys.fri.numQueries ++
    Wire.encU64 sys.fri.commitPowBits ++ Wire.encU64 sys.fri.queryPowBits ++
    Wire.encU64 sys.circuits.size
  let circBytes (ci : Nat) : List UInt8 :=
    let c := sys.circuits.getD ci default
    let prepIdx := match sys.preprocessedIndices.getD ci none with | some idx => idx | none => 0xFFFF
    Wire.encU64 c.preprocessedHeight ++ Wire.encU64 prepIdx ++ Wire.encU64 20
  let circPref (n : Nat) : List UInt8 := (List.range n).flatMap circBytes
  have hEnc8 : ∀ x, (Wire.encU64 x).length = 8 := fun _ => rfl
  have hEnc1 : ∀ x, (Wire.encU8 x).length = 1 := fun _ => rfl
  have hHdrLen : hdrBytes.length = 129 := by
    have hD := digest64_toBytes_length vkDig
    simp only [hdrBytes, List.length_append, hD, hEnc1, hEnc8]
  have hCircPrefLen : ∀ n, (circPref n).length = 24 * n := fun n => by
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [circPref, List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.length_append, ih]
      have h24 : (circBytes n).length = 24 := rfl
      omega
  have hncMax : sys.circuits.size ≤ 32 := hP1.ncirc_le
  let hasPrepByte : Nat := match sys.preprocessedCommit with | none => 0 | some _ => 1
  have hHasPrepL : st0.mem Hop3ProdRam.hasPrep = GoldilocksExt5.embed (Goldilocks.ofNat hasPrepByte) := by
    have hp := hP1.prepCommit_ok
    cases hpc' : sys.preprocessedCommit with
    | none => simp only [hasPrepByte, hpc'] at hp ⊢; exact hp.1
    | some pc0 => simp only [hasPrepByte, hpc'] at hp ⊢; exact hp.1
  obtain ⟨fp0, stp0, hfp0, hsp0, hpcp0, hqp0, hrunp0⟩ := exec_emitLoadAbs (lt_ord_va (by decide)) hcHpLd1 fuel st0 hpc trivial hrun0
  obtain ⟨fp1, stp1, hfp1, hsp1, hpcp1, hqp1, hrunp1⟩ := exec_emitStoreR0Abs (lt_ord_va (by decide)) hcHpS fp0 stp0 hpcp0 trivial hrunp0
  obtain ⟨fp2, stp2, hfp2, hsp2, hpcp2, hqp2, hrunp2⟩ := exec_jal (pc := pc + 8) (by clear * - hSubs; have := hSubs.pushBOrd; omega) (codeAt_head hcHpJ) fp1 stp1 hpcp1 trivial hrunp1
  have hmp2 : stp2.r3 = Goldilocks.ofNat (pc + 9) ∧
      stp2.mem = memWrite st0.mem Ram.ARG0 (GoldilocksExt5.embed (Goldilocks.ofNat hasPrepByte)) := by
    simp only [hqp2, hqp1, hqp0, hHasPrepL, GoldilocksExt5.embed, and_self]
  have hInvP2 : B2StreamInv tape stp2.mem 24 (hdrBytes ++ circPref sys.circuits.size) :=
    b2StreamInv_congr_mem (fun a ha => by rw [hmp2.2, memWrite_ne (fun h => not_b2StreamFootprint_of_eq (Or.inl h) ha)]) hInvL
  obtain ⟨fp3, stp3, hfp3, hsp3, hpcp3, ⟨hSPp3, _, hBp3, hInvp3, hFrp3⟩, hrunp3⟩ :=
    exec_subB2PushByte (pc := pcs.pushBytePc) (flushPc := pcs.flushPc) (zeroPc := pcs.zeroPc)
      (feed8Pc := pcs.feed8Pc) (feed5Pc := pcs.feed5Pc) (retPc := pc + 9) (sp := sp) (domId := 24)
      (b := hasPrepByte) (bs := hdrBytes ++ circPref sys.circuits.size)
      (by clear * - hpcOrd; omega) hSubs.pushBOrd hSubs.flushOrd hSubs.zeroOrd hSubs.feed8Ord hSubs.feed5Ord
      hspLo (by clear * - hspHi; omega) (by dsimp only [hasPrepByte]; split <;> decide)
      (by simp only [List.length_append, hHdrLen, hCircPrefLen]; clear * - hncMax; omega)
      hSubs.cPushB hSubs.cFlush hSubs.cZero hSubs.cFeed8 hSubs.cFeed5 fp2 stp2 hpcp2
      ⟨hmp2.1, by rw [hmp2.2, memWrite_ne (by decide), hSPL], by rw [hmp2.2, memWrite_same],
       by rw [hmp2.2, memWrite_ne (by decide)]; clear * - hhOrd; omega, hInvP2⟩ hrunp2
  have hAppP3 : MemAgreeOn VkSaved st0.mem stp3.mem := fun a ha => by
    rw [hFrp3 a (VkSaved.not_byte ha), hmp2.2,
        memWrite_ne (VkSaved.ne_arg ha)]
  have hBp3' : (stp3.mem Ram.B2_NEXT_H).c0.toNat ≤ (st0.mem Ram.B2_NEXT_H).c0.toNat + 26 := by
    rw [hmp2.2, memWrite_ne (by decide)] at hBp3; exact hBp3
  obtain ⟨fp4, stp4, hfp4, hsp4, hpcp4, hqp4, hrunp4⟩ := exec_emitLoadAbs (lt_ord_va (by decide)) hcHpLd2 fp3 stp3 hpcp3 trivial hrunp3
  obtain ⟨fp5, stp5, hfp5, hsp5, hrunp5, hbrPrep⟩ :=
    exec_emitBeqImm_split (pc := pc + 12) (val := 0) (target := pc + 23) (by clear * - hpcOrd; omega) hcHpBeq hpcp4 hrunp4
  have hPreEq : (v7VkAuthPreimageOf sys vkDig).data.toList =
      (hdrBytes ++ circPref sys.circuits.size) ++
      (match sys.preprocessedCommit with | none => Wire.encU8 0 | some pc0 => Wire.encU8 1 ++ pc0.toBytes.data.toList) := by
    have hCircZip : (sys.circuits.toList.zipIdx.flatMap fun x =>
        Wire.encU64 x.1.preprocessedHeight ++
        Wire.encU64 (match sys.preprocessedIndices.getD x.2 none with | some idx => idx | none => 0xFFFF) ++
        Wire.encU64 20) =
        circPref sys.circuits.size := by
      have hgen : ∀ (k : Nat) (hk : k ≤ sys.circuits.size),
          ((sys.circuits.toList.take k).zipIdx.flatMap fun x =>
            Wire.encU64 x.1.preprocessedHeight ++
            Wire.encU64 (match sys.preprocessedIndices.getD x.2 none with | some idx => idx | none => 0xFFFF) ++
            Wire.encU64 20) = circPref k := by
        intro k
        induction k with
        | zero => intro _; simp [circPref]
        | succ k ih =>
          intro hk
          have htk : sys.circuits.toList.take (k + 1) = sys.circuits.toList.take k ++ [sys.circuits[k]'(by omega)] := by
            rw [List.take_succ_eq_append_getElem (by simp; omega)]; rfl
          have hlenTk : (sys.circuits.toList.take k).length = k := by simp [Nat.min_eq_left (by omega : k ≤ sys.circuits.size)]
          have hgetD : sys.circuits.getD k default = sys.circuits[k]'(by omega) := by simp [Array.getD, show k < sys.circuits.size by omega]
          rw [htk, List.zipIdx_append, List.flatMap_append, ih (by omega), hlenTk, Nat.zero_add]
          simp only [List.zipIdx_cons, List.zipIdx_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil,
            circPref, List.range_succ, List.flatMap_append, circBytes, hgetD]
      have hAll := hgen sys.circuits.size (le_refl _)
      rwa [List.take_of_length_le (by simp)] at hAll
    unfold v7VkAuthPreimageOf; dsimp only
    rw [List.toList_toArray]
    have hStep : ((hdrBytes ++ (sys.circuits.toList.zipIdx.flatMap fun x =>
        Wire.encU64 x.1.preprocessedHeight ++
        Wire.encU64 (match sys.preprocessedIndices.getD x.2 none with | some idx => idx | none => 0xFFFF) ++
        Wire.encU64 20)) ++
      (match sys.preprocessedCommit with | none => Wire.encU8 0 | some pc0 => Wire.encU8 1 ++ pc0.toBytes.data.toList)) =
      (hdrBytes ++ circPref sys.circuits.size) ++
      (match sys.preprocessedCommit with | none => Wire.encU8 0 | some pc0 => Wire.encU8 1 ++ pc0.toBytes.data.toList) := by
      rw [hCircZip]
    simp only [hdrBytes, List.append_assoc] at hStep ⊢
    exact hStep
  have hAtFin : ∃ fF stF, fF ≤ fp5 ∧ stp5.step ≤ stF.step ∧ stF.pc = pc + 23 ∧
      stF.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
      (stF.mem Ram.B2_NEXT_H).c0.toNat ≤ (st0.mem Ram.B2_NEXT_H).c0.toNat + 1700 ∧
      B2StreamInv tape stF.mem 24 (v7VkAuthPreimageOf sys vkDig).data.toList ∧
      MemAgreeOn VkSaved st0.mem stF.mem ∧
      runMicroVmFuel prog pubIo memSize tape fF stF = some true := by
    have hhp5 : stp4.r0 = Goldilocks.ofNat hasPrepByte ∧ stp4.mem = stp3.mem := by
      have hHp3 : stp3.mem Hop3ProdRam.hasPrep = GoldilocksExt5.embed (Goldilocks.ofNat hasPrepByte) := by
        rw [hAppP3 Hop3ProdRam.hasPrep (by decide), hHasPrepL]
      simp only [hqp4, hHp3, GoldilocksExt5.embed, and_self]
    cases hpcOpt : sys.preprocessedCommit with
    | none =>
      have hhb0 : hasPrepByte = 0 := by simp [hasPrepByte, hpcOpt]
      rcases hbrPrep with ⟨_, hstp5⟩ | ⟨hne0, _⟩
      · have hmp5 : stp5.mem = stp3.mem := by rw [hstp5, hhp5.2]
        refine ⟨fp5, stp5, le_refl _, le_refl _, by rw [hstp5], by rw [hmp5, hSPp3],
          by rw [hmp5]; clear * - hBp3'; omega, ?_, fun a ha => by rw [hmp5, hAppP3 a ha], hrunp5⟩
        rw [hPreEq, hpcOpt, hmp5]; rw [hhb0] at hInvp3; exact hInvp3
      · exfalso; rw [hhp5.1, hhb0] at hne0; exact hne0 rfl
    | some pcDig =>
      have hhb1 : hasPrepByte = 1 := by simp [hasPrepByte, hpcOpt]
      rcases hbrPrep with ⟨heq0, _⟩ | ⟨_, hstp5⟩
      · exfalso; rw [hhp5.1, hhb1] at heq0
        exact absurd (gl_ofNat_inj_of_lt (lt_ord_va (by decide)) (lt_ord_va (by decide)) heq0) (by decide)
      · have hmp5 : stp5.mem = stp3.mem := by rw [hstp5, hhp5.2]
        obtain ⟨fq0, stq0, hfq0, hsq0, hpcq0, hqq0, hrunq0⟩ := exec_moviNat Hop3ProdRam.prepCommit (codeAt_head hcPcM) fp5 stp5 (by rw [hstp5]) trivial hrunp5
        obtain ⟨fq1, stq1, hfq1, hsq1, hpcq1, hqq1, hrunq1⟩ := exec_emitStoreR0Abs (lt_ord_va (by decide)) hcPcS fq0 stq0 hpcq0 trivial hrunq0
        obtain ⟨fq2, stq2, hfq2, hsq2, hpcq2, hqq2, hrunq2⟩ := exec_jal (pc := pc + 22) (by clear * - hSubs; have := hSubs.pushDigOrd; omega) (codeAt_head hcPcJ) fq1 stq1 hpcq1 trivial hrunq1
        have hmq2 : stq2.r3 = Goldilocks.ofNat (pc + 23) ∧
            stq2.mem = memWrite stp3.mem Ram.ARG0 (GoldilocksExt5.embed (Goldilocks.ofNat Hop3ProdRam.prepCommit)) := by
          simp only [hqq2, hqq1, hqq0, hmp5, and_self]
        have hDigPc : DigestLimbsAt stq2.mem Hop3ProdRam.prepCommit pcDig := by
          have hp := hP1.prepCommit_ok; rw [hpcOpt] at hp
          intro w hw
          rw [hmq2.2, memWrite_ne (by unfold Hop3ProdRam.prepCommit Ram.ARG0; omega),
              memWrite_ne (by unfold Hop3ProdRam.prepCommit Ram.ARG0; omega),
              hAppP3 _ (by right; unfold Hop3ProdRam.prepCommit StdRam.APP_BASE; omega),
              hAppP3 _ (by right; unfold Hop3ProdRam.prepCommit StdRam.APP_BASE; omega)]
          exact hp.2.1 w hw
        have hInvQ2 : B2StreamInv tape stq2.mem 24 ((hdrBytes ++ circPref sys.circuits.size) ++ [UInt8.ofNat 1]) := by
          rw [hhb1] at hInvp3
          exact b2StreamInv_congr_mem (fun a ha => by rw [hmq2.2, memWrite_ne (fun h => not_b2StreamFootprint_of_eq (Or.inl h) ha)]) hInvp3
        have hOrdQ2 : 8 * ((stq2.mem Ram.B2_NEXT_H).c0.toNat + 8 * 208) + 8 < Goldilocks.order := by
          rw [hmq2.2, memWrite_ne (by decide)]
          exact b2h_ord_mono hBp3' hhOrd (by decide)
        obtain ⟨fq3, stq3, hfq3, hsq3, hpcq3, ⟨hSPq3, hBq3, hInvq3, hFrq3⟩, hrunq3⟩ :=
          exec_subB2PushDigestLimbs (pc := pcs.pushDigPc) (pushU32WordPc := pcs.pushU32WPc)
            (flushPc := pcs.flushPc) (pushBytePc := pcs.pushBytePc) (zeroPc := pcs.zeroPc)
            (feed8Pc := pcs.feed8Pc) (feed5Pc := pcs.feed5Pc) (retPc := pc + 23) (sp := sp) (domId := 24)
            (base := Hop3ProdRam.prepCommit) (d := pcDig) (bs := (hdrBytes ++ circPref sys.circuits.size) ++ [UInt8.ofNat 1])
            (by clear * - hpcOrd; omega) hSubs.pushDigOrd hSubs.pushUWOrd hSubs.pushBOrd hSubs.flushOrd
            hSubs.zeroOrd hSubs.feed8Ord hSubs.feed5Ord (lt_ord_va (by decide))
            hspLo hspHi (by simp only [List.length_append, List.length_cons, List.length_nil, hHdrLen, hCircPrefLen]; clear * - hncMax; omega)
            (fun i _ => appAddr_not_b2PushDigFootprint hspHi (by unfold Hop3ProdRam.prepCommit StdRam.APP_BASE; omega))
            hSubs.cPushDig hSubs.cPushUW hSubs.cPushB hSubs.cFlush hSubs.cZero hSubs.cFeed8 hSubs.cFeed5
            fq2 stq2 hpcq2
            ⟨hmq2.1, by rw [hmq2.2, memWrite_ne (by decide), hSPp3], by rw [hmq2.2, memWrite_same], hOrdQ2, hDigPc, hInvQ2⟩ hrunq2
        refine ⟨fq3, stq3, by clear * - hfq0 hfq1 hfq2 hfq3; omega, by clear * - hsq0 hsq1 hsq2 hsq3; omega,
          hpcq3, hSPq3, by rw [hmq2.2, memWrite_ne (by decide)] at hBq3; clear * - hBp3' hBq3; omega, ?_,
          fun a ha => by rw [hFrq3 a (VkSaved.not_push ha), hmq2.2,
            memWrite_ne (VkSaved.ne_arg ha), hAppP3 a ha], hrunq3⟩
        rw [hPreEq, hpcOpt]
        simpa only [Wire.encU8, Wire.encLE, List.append_assoc] using hInvq3
  -- `sub_b2_finalize` + `emit_assert_b2_eq_limbs(t[0], pubInnerVk, fail)`:
  obtain ⟨fF, stF, hfF, hsF, hpcF, hSPF, hBF, hInvF, hFrF, hrunF⟩ := hAtFin
  obtain ⟨fr0, str0, hfr0, hsr0, hpcr0, hqr0, hrunr0⟩ :=
    exec_jal (pc := pc + 23) (by clear * - hSubs; have := hSubs.finOrd; omega) (codeAt_head hcFinJ) fF stF hpcF trivial hrunF
  have hmr0 : str0.r3 = Goldilocks.ofNat (pc + 24) ∧ str0.mem = stF.mem := by simp only [hqr0, and_self]
  obtain ⟨fr1, str1, hfr1, hsr1, hpcr1, ⟨hDigFin, hSPFin, hBFin, hFrFin⟩, hrunr1⟩ :=
    exec_subB2Finalize (pc := pcs.finPc) (flushPc := pcs.flushPc) (feed5Pc := pcs.feed5Pc)
      (feed8Pc := pcs.feed8Pc) (zeroBlkPc := pcs.zeroPc) (retPc := pc + 24) (sp := sp) (domId := 24)
      (bs := (v7VkAuthPreimageOf sys vkDig).data.toList)
      (by clear * - hpcOrd; omega) hSubs.finOrd hSubs.flushOrd hSubs.feed5Ord
      hSubs.feed8Ord hSubs.zeroOrd
      hspLo (by clear * - hspHi; omega) hSubs.cFeed5 hSubs.cFeed8 hSubs.cZero hSubs.cFlush hSubs.cFin
      fr0 str0 hpcr0 ⟨hmr0.1, by rw [hmr0.2, hSPF], by rw [hmr0.2]; clear * - hhOrd hBF; omega, by rw [hmr0.2]; exact hInvF⟩ hrunr0
  obtain ⟨fr2, str2, hfr2, hsr2, hpcr2, hqr2, hrunr2⟩ := exec_emitLoadAbs (lt_ord_va (by decide)) hcFinLd fr1 str1 hpcr1 trivial hrunr1
  obtain ⟨fr3, str3, hfr3, hsr3, hpcr3, hqr3, hrunr3⟩ := exec_emitStoreR0Abs (lt_ord_va (by decide)) hcFinSt fr2 str2 hpcr2 trivial hrunr2
  have hmr3 : str3.mem = memWrite str1.mem (Hop3ProdRam.t 0) (GoldilocksExt5.embed (str1.mem Ram.RET0).c0) := by
    simp only [hqr3, hqr2]
  have hAppR1 : MemAgreeOn VkSaved st0.mem str1.mem := fun a ha => by
    rw [hFrFin a ⟨VkSaved.ne_sp ha, VkSaved.not_stream ha,
        fun ⟨h1, h2⟩ => VkSaved.not_stack ha ⟨by clear * - hspLo h1; omega, h2⟩⟩, hmr0.2, hFrF a ha]
  have hExpInner : DigestLimbsAt str3.mem Hop3ProdRam.pubInnerVk innerVk := fun w hw => by
    rw [hmr3, memWrite_ne (by unfold Hop3ProdRam.pubInnerVk Hop3ProdRam.t Hop3ProdRam.tBase; omega),
        memWrite_ne (by unfold Hop3ProdRam.pubInnerVk Hop3ProdRam.t Hop3ProdRam.tBase; omega),
        hAppR1 _ (by right; unfold Hop3ProdRam.pubInnerVk StdRam.APP_BASE; omega),
        hAppR1 _ (by right; unfold Hop3ProdRam.pubInnerVk StdRam.APP_BASE; omega)]
    exact hInnerVk w hw
  obtain ⟨fr4, str4, hfr4, hsr4, hpcr4, ⟨hAuthEq, hFr4⟩, hrunr4⟩ :=
    exec_emitAssertB2EqLimbs (pc := pc + 32) (hAddr := Hop3ProdRam.t 0) (expBase := Hop3ProdRam.pubInnerVk)
      (failPc := pcs.failPc) (expected := innerVk)
      (lt_ord_va (by decide)) (by decide) (by decide) (lt_ord_va (by decide)) hSubs.failTrap hcEq
      fr3 str3 hpcr3 hExpInner hrunr3
  rw [hmr3, memWrite_same] at hAuthEq
  dsimp only [GoldilocksExt5.embed] at hAuthEq
  have hVkAuthFinal : v7VkAuthDigest64Of sys vkDig = innerVk := by
    unfold v7VkAuthDigest64Of Blake2bDomain.hashBytes
    rw [← blake2bDomainH0_v7VkAuth, ← hDigFin]
    exact hAuthEq
  refine ⟨fr4, str4,
    by clear * - hfp0 hfp1 hfp2 hfp3 hfp4 hfp5 hfF hfr0 hfr1 hfr2 hfr3 hfr4; omega,
    by clear * - hsp0 hsp1 hsp2 hsp3 hsp4 hsp5 hsF hsr0 hsr1 hsr2 hsr3 hsr4; omega,
    by clear * - hpcr4; omega,
    ⟨hVkAuthFinal,
     by rw [hFr4 Ram.SP (by decide), hmr3, memWrite_ne (by decide), hSPFin, hmr0.2, hSPF],
     by rw [hFr4 Ram.B2_NEXT_H (by decide), hmr3, memWrite_ne (by decide), hBFin, hmr0.2]; clear * - hBF; omega,
     fun a ha => by rw [hFr4 a (by clear * - ha; unfold VkSaved Ram.CONST_ONE Ram.SCRATCH0 StdRam.APP_BASE at *; omega), hmr3, memWrite_ne ha.2, hAppR1 a ha.1]⟩, hrunr4⟩

/-- **Certified Option 1A `DOM_V7_VK_AUTH` Authentication (`exec_emitPhase1VkAuth`, `378` instrs, `4463..4841`):**
Given `Hop3Phase1MemInv st0.mem sys vkMeta`, `DigestLimbsAt st0.mem pubInnerVk innerVk`, and
`DigestLimbsAt st0.mem v7VkDig vkDig`, ANY accepting execution of `emitPhase1VkAuth` proves
**`v7VkAuthDigest64Of sys vkDig = innerVk`** unconditionally! -/
theorem exec_emitPhase1VkAuth {pc sp : Nat} {pcs : Hop3B2SubPcs}
    {sys : System Goldilocks Digest64} {vkMeta : V7VkDigestMeta} {vkDig innerVk : Digest64}
    (hpcOrd : pc + 378 < Goldilocks.order)
    (hspLo : Ram.CALL_STACK_BASE ≤ sp) (hspHi : sp + 6 < Ram.CALL_STACK_BASE + 32)
    (hSubs : Hop3B2SubsCode prog pcs)
    (hcode : CodeAt prog pc (emitPhase1VkAuth pc pcs)) :
    ExecLeadsP prog pubIo memSize tape pc (pc + 378)
      (fun st =>
        st.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        8 * ((st.mem Ram.B2_NEXT_H).c0.toNat + 26000) + 8 < Goldilocks.order ∧
        Hop3Phase1MemInv st.mem sys vkMeta ∧
        DigestLimbsAt st.mem Hop3ProdRam.v7VkDig vkDig ∧
        DigestLimbsAt st.mem Hop3ProdRam.pubInnerVk innerVk)
      (fun st0 st1 =>
        v7VkAuthDigest64Of sys vkDig = innerVk ∧
        st1.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        (st1.mem Ram.B2_NEXT_H).c0.toNat ≤ (st0.mem Ram.B2_NEXT_H).c0.toNat + 26000 ∧
        MemAgreeOn (fun a => VkSaved a ∧ a ≠ Hop3ProdRam.t 0) st0.mem st1.mem) := by
  intro fuel st0 hpc ⟨hSP, hhOrd, hP1, hVkDig, hInnerVk⟩ hrun0
  have hcodeR : CodeAt prog pc (
      ([insMoviNat 24] ++ emitStoreR0Abs Ram.ARG0 ++ [insJal pcs.initPc] ++
       [insMoviNat Hop3ProdRam.v7VkDig] ++ emitStoreR0Abs Ram.ARG0 ++ [insJal pcs.pushDigPc] ++
       emitB2PushByteImm 1 pcs.pushBytePc ++ emitB2PushValImm 0 pcs.pushValPc ++
       emitB2PushValAddr Hop3ProdRam.pLb pcs.pushValPc ++ emitB2PushValAddr Hop3ProdRam.pLfp pcs.pushValPc ++
       emitB2PushValAddr Hop3ProdRam.pMla pcs.pushValPc ++ emitB2PushValAddr Hop3ProdRam.pNq pcs.pushValPc ++
       emitB2PushValAddr Hop3ProdRam.pCpow pcs.pushValPc ++ emitB2PushValAddr Hop3ProdRam.pQpow pcs.pushValPc ++
       emitB2PushValAddr Hop3ProdRam.nCirc pcs.pushValPc ++ [insMoviNat 0] ++ emitStoreR0Abs (Hop3ProdRam.t 0)) ++
      ((emitLoadAbs Hop3ProdRam.nCirc ++ [insMovFromR0 2] ++ emitLoadAbs (Hop3ProdRam.t 0) ++ [insBeq 2 (pc + 97 + 49)] ++
        emitLoadCm Hop3ProdRam.circMeta (Hop3ProdRam.t 0) CmOff.PREP_H ++ emitStoreR0Abs Ram.ARG0 ++ [insJal pcs.pushValPc] ++
        emitLoadCm Hop3ProdRam.circMeta (Hop3ProdRam.t 0) CmOff.PREP_IDX ++ emitStoreR0Abs Ram.ARG0 ++ [insJal pcs.pushValPc] ++
        emitB2PushValImm 20 pcs.pushValPc ++
        emitLoadAbs (Hop3ProdRam.t 0) ++ [insAddi 1] ++ emitStoreR0Abs (Hop3ProdRam.t 0) ++ [insJmp (pc + 97)]) ++
       (emitLoadAbs Hop3ProdRam.hasPrep ++ emitStoreR0Abs Ram.ARG0 ++ [insJal pcs.pushBytePc] ++
        emitLoadAbs Hop3ProdRam.hasPrep ++ emitBeqImm 0 (pc + 146 + 23) ++
        [insMoviNat Hop3ProdRam.prepCommit] ++ emitStoreR0Abs Ram.ARG0 ++ [insJal pcs.pushDigPc] ++
        [insJal pcs.finPc] ++ emitLoadAbs Ram.RET0 ++ emitStoreR0Abs (Hop3ProdRam.t 0) ++
        emitAssertB2EqLimbs (Hop3ProdRam.t 0) Hop3ProdRam.pubInnerVk pcs.failPc))) := by
    unfold emitPhase1VkAuth at hcode; dsimp only at hcode
    simpa only [show pc + 97 + 49 = pc + 146 by omega, show pc + 146 + 23 = pc + 169 by omega, List.append_assoc] using hcode
  have ⟨hcHdr, hcRest1⟩ := codeAt_split hcodeR (n := 97) (by
    simp only [List.length_append, List.length_cons, List.length_nil, emitStoreR0Abs_len,
      emitB2PushByteImm_length, emitB2PushValImm_length, emitB2PushValAddr_length])
  have ⟨hcLoop, hcTailR⟩ := codeAt_split hcRest1 (n := 49) (by
    simp only [List.length_append, List.length_cons, List.length_nil, emitLoadAbs_len, emitStoreR0Abs_len,
      emitLoadCm_len, emitB2PushValImm_length])
  have hcTail := codeAt_reidx (pc + 146) hcTailR (by clear * -; omega)
  have hHdrLen : (vkDig.toBytes.data.toList ++ Wire.encU8 1 ++ Wire.encU64 0 ++
      Wire.encU64 sys.fri.logBlowup ++ Wire.encU64 sys.fri.logFinalPolyLen ++
      Wire.encU64 sys.fri.maxLogArity ++ Wire.encU64 sys.fri.numQueries ++
      Wire.encU64 sys.fri.commitPowBits ++ Wire.encU64 sys.fri.queryPowBits ++
      Wire.encU64 sys.circuits.size).length = 129 := by
    have hD := digest64_toBytes_length vkDig
    have hE8 : ∀ x, (Wire.encU64 x).length = 8 := fun _ => rfl
    have hE1 : ∀ x, (Wire.encU8 x).length = 1 := fun _ => rfl
    simp only [List.length_append, hD, hE1, hE8]
  -- 1. Header (`pc .. pc + 97`):
  obtain ⟨fH, stH, hfH, hsH, hpcH, ⟨hSPH, hT0H, hBH, hInvH, hFrH⟩, hrunH⟩ :=
    exec_vkAuth_header hpcOrd hspLo hspHi hSubs hcHdr fuel st0 hpc
      ⟨hSP, b2h_ord_mono (c := 0) (le_refl _) hhOrd (by decide), hP1, hVkDig⟩ hrun0
  have hP1H : Hop3Phase1MemInv stH.mem sys vkMeta :=
    hop3Phase1MemInv_congr_va (fun a ha hne => hFrH a ⟨Or.inr ha, hne⟩) hP1
  -- 2. Circuit loop (`pc + 97 .. pc + 146`):
  obtain ⟨fL, stL, hfL, hsL, hpcL, ⟨hSPL, hBL, hInvL, hFrL⟩, hrunL⟩ :=
    exec_vkAuth_circLoop (pc := pc + 97) (sp := sp) (pcs := pcs) (sys := sys) (vkMeta := vkMeta)
      (by clear * - hpcOrd; omega) hHdrLen hspLo hspHi hSubs hcLoop fH stH hpcH
      ⟨hSPH, hT0H, b2h_ord_mono hBH hhOrd (by decide), hP1H, hInvH⟩ hrunH
  have hncMax : sys.circuits.size ≤ 32 := hP1.ncirc_le
  have hFrHL : MemAgreeOn (fun a => VkSaved a ∧ a ≠ Hop3ProdRam.t 0) st0.mem stL.mem := fun a ha => by
    rw [hFrL a ha, hFrH a ha]
  have hP1L : Hop3Phase1MemInv stL.mem sys vkMeta :=
    hop3Phase1MemInv_congr_va (fun a ha hne => hFrHL a ⟨Or.inr ha, hne⟩) hP1
  have hInnerL : DigestLimbsAt stL.mem Hop3ProdRam.pubInnerVk innerVk := fun w hw => by
    rw [hFrHL _ ⟨by right; unfold Hop3ProdRam.pubInnerVk StdRam.APP_BASE; omega, by unfold Hop3ProdRam.pubInnerVk Hop3ProdRam.t Hop3ProdRam.tBase; omega⟩,
        hFrHL _ ⟨by right; unfold Hop3ProdRam.pubInnerVk StdRam.APP_BASE; omega, by unfold Hop3ProdRam.pubInnerVk Hop3ProdRam.t Hop3ProdRam.tBase; omega⟩]
    exact hInnerVk w hw
  have hBHL : (stL.mem Ram.B2_NEXT_H).c0.toNat ≤ (st0.mem Ram.B2_NEXT_H).c0.toNat + 23400 := by
    clear * - hBH hBL hncMax; omega
  -- 3. `has_prep` + `prep_commit?` + `finalize` + `assert_eq` (`pc + 146 .. pc + 378`):
  obtain ⟨fE, stE, hfE, hsE, hpcE, ⟨hAuthEq, hSPE, hBE, hFrE⟩, hrunE⟩ :=
    exec_vkAuth_prepAndFin (pc := pc + 146) (sp := sp) (pcs := pcs) (sys := sys) (vkMeta := vkMeta)
      (vkDig := vkDig) (innerVk := innerVk)
      (by clear * - hpcOrd; omega) hspLo hspHi hSubs hcTail fL stL (by clear * - hpcL; omega)
      ⟨hSPL, b2h_ord_mono hBHL hhOrd (by decide), hP1L, hInnerL, hInvL⟩ hrunL
  exact ⟨fE, stE, by clear * - hfH hfL hfE; omega, by clear * - hsH hsL hsE; omega, by clear * - hpcE; omega,
    ⟨hAuthEq, hSPE, by clear * - hBH hBL hBE hncMax; omega,
     fun a ha => by rw [hFrE a ha, hFrHL a ha]⟩, hrunE⟩

end VkAuthProofs

end Cryptix.CertiWHIR.Exec.Hop3Rom

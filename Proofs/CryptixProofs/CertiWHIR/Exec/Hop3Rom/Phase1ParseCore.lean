import CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase1MemInv
import CryptixProofs.CertiWHIR.Exec.Hop3Rom.DomainPointLut

/-!
# `Hop 3` Startup (`0..1160`) & Phase 1 Circuit Header Decoder (`Phase1ParseCore`)

Certifies:
1. **`emitStartupPubIoAndFri`** (`1160` instrs, `pc = 0..1160`): composes `emitStdlibInit`,
   `emitInitConsts`, `emitInitRoots`, `emitInitPow2`, `emitInitDp`, both `emitReadPubDigest64`
   reads (`hop3PubIoMap innerVk claimDig`), and `emitPhase1FriParams` (`meetsCdhz25FloorHop3 0 fri = true`).
2. **`exec_emitStoreIdxFrom`**: Ext5-cell indexed store (`11` instrs, used by `p1_lk_loop`).
3. **`emitP1CircHeader`** (`547` instrs, `whir-prover/src/hop3_v7_aggr_air.rs:2002-2111`):
   per-circuit header decoding (`main_w`, `prep_w`, `prep_h` / `prep_log_h` / `prep_idx`,
   `max_deg`, exact `qd = Circuit.quotientDegree`, `qd ≤ 2^lb`, `qd * 5 ≤ max_width`,
   `1 ≤ lkp_gsize ≤ 8`, `node_off`, `node_len`, `lkp_pref`).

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
open Cryptix.CertiWHIR.Hop4Air
open Cryptix.CertiWHIR.Hop3Air
open Cryptix.CertiWHIR.Exec.Ext5AirSound
open Cryptix.CertiWHIR.Exec.Hop4AirSound

/-! ## 1. Startup + `PUB_IO` + Phase 1 FRI (`0..1160`, `1160` instrs) -/

/-- Exact `PROG_VERIFY_BATCH_V7` startup through Phase 1 FRI & `CDHZ25` floor (`1160` instrs, `0..1160`). -/
def emitStartupPubIoAndFri (romB2Start subAssertPc failPc : Nat) : List VmInstr :=
  emitStdlibInit romB2Start ++
  emitInitConsts ++
  emitInitRoots 78 ++
  emitInitPow2 154 ++
  emitInitDp 232 ++
  emitReadPubDigest64 0 Hop3ProdRam.pubInnerVk ++
  emitReadPubDigest64 4 Hop3ProdRam.pubClaimDig ++
  emitPhase1FriParams 871 subAssertPc failPc

theorem emitStartupPubIoAndFri_length (romB2Start subAssertPc failPc : Nat) :
    (emitStartupPubIoAndFri romB2Start subAssertPc failPc).length = 1160 := by
  have hPub : ∀ i b, (emitReadPubDigest64 i b).length = 196 := fun _ _ => by
    simp only [emitReadPubDigest64, emitReadPubQuad, emitPackR0123, List.length_append,
      List.length_cons, List.length_nil, emitLoadAbs_len, emitStoreAbs_len, emitStoreR0Abs_len]
    rfl
  simp only [emitStartupPubIoAndFri, List.length_append, emitStdlibInit_length,
    emitInitConsts_length, emitInitRoots_length, emitInitPow2_length, emitInitDp_length,
    hPub, emitPhase1FriParams_length]

/-- Exact RAM state established at `pc = 1160` (immediately before `n_circ` decode). -/
structure Hop3StartupRamInv (mem : Nat → GoldilocksExt5) (romB2Start : Nat)
    (innerVk claimDig : Digest64) (fri : FriParams) : Prop where
  mem_b2Next : mem Ram.B2_NEXT_H = GoldilocksExt5.embed (Goldilocks.ofNat romB2Start)
  mem_sp : mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat Ram.CALL_STACK_BASE)
  mem_c1 : mem Ram.CONST_ONE = GoldilocksExt5.embed (Goldilocks.ofNat 1)
  mem_cinv2 : mem Ram.CONST_INV2 = GoldilocksExt5.embed (Goldilocks.ofNat inv2U64)
  mem_c3 : mem Ram.CONST_THREE = GoldilocksExt5.embed (Goldilocks.ofNat 3)
  mem_two32 : mem StdRam.CONST_TWO32 = GoldilocksExt5.embed (Goldilocks.ofNat (2 ^ 32))
  mem_maxu32 : mem StdRam.CONST_MAX_U32 = GoldilocksExt5.embed (Goldilocks.ofNat (2 ^ 32 - 1))
  mem_constX : mem Hop3ProdRam.constX = ⟨Goldilocks.zero, Goldilocks.one, Goldilocks.zero, Goldilocks.zero, Goldilocks.zero⟩
  mem_inv7 : mem Hop3ProdRam.constInv7 = GoldilocksExt5.embed inv7Gl
  mem_negInv2 : mem Hop3ProdRam.constNegInv2 = GoldilocksExt5.embed negInv2Gl
  roots_ok : ∀ k ≤ 32, mem (Hop3ProdRam.twoAdicRoots + k) = GoldilocksExt5.embed (Goldilocks.twoAdicGenerator k)
  invRoots_ok : ∀ k ≤ 32, mem (Hop3ProdRam.invTwoAdicRoots + k) = GoldilocksExt5.embed (Goldilocks.twoAdicGenerator k).inv
  pow2_ok : ∀ k ≤ 32, mem (Hop3ProdRam.pow2U64 + k) = GoldilocksExt5.embed (Goldilocks.ofNat (2 ^ k))
  invPow2_ok : ∀ k ≤ 32, mem (Hop3ProdRam.invPow2 + k) = GoldilocksExt5.embed (glPow (Goldilocks.ofNat inv2U64) k)
  dp_ok : Hop3DpLutRamInv mem
  pubInnerVk_ok : DigestLimbsAt mem Hop3ProdRam.pubInnerVk innerVk
  pubClaimDig_ok : DigestLimbsAt mem Hop3ProdRam.pubClaimDig claimDig
  fri_ok : Hop3FriRamInv mem fri

/-! ## 2. Phase 1 Parse Subroutines & Circuit Header Emitter (`547` instrs) -/

/-- Subroutine addresses called during Phase 1 circuit DAG decoding (`1160..3624`). -/
structure Hop3Phase1ParseSubPcs where
  assertU32LtPc : Nat
  u32LtBoolPc   : Nat
  log2Pow2Pc    : Nat
  readDig16Pc   : Nat
  failPc        : Nat
  deriving DecidableEq, Repr

/-- Certified code placement for all subroutines used in Phase 1 DAG decoding. -/
structure Hop3Phase1ParseSubsCode (prog : Array VmInstr) (pcs : Hop3Phase1ParseSubPcs) : Prop where
  failTrap      : FailTrap prog pcs.failPc
  assertOrd     : pcs.assertU32LtPc < Goldilocks.order
  u32LtOrd      : pcs.u32LtBoolPc + 30 < Goldilocks.order
  log2Ord       : pcs.log2Pow2Pc + 71 < Goldilocks.order
  readDigOrd    : pcs.readDig16Pc + 75 < Goldilocks.order
  cAssertU32Lt  : CodeAt prog pcs.assertU32LtPc (emitSubAssertU32Lt pcs.failPc)
  cU32LtBool    : CodeAt prog pcs.u32LtBoolPc (emitSubH3U32LtBool pcs.u32LtBoolPc)
  cLog2Pow2     : CodeAt prog pcs.log2Pow2Pc (emitSubH3Log2Pow2 pcs.log2Pow2Pc pcs.failPc)
  cReadDig16    : CodeAt prog pcs.readDig16Pc (emitSubH3ReadDigest16 pcs.readDig16Pc pcs.failPc)

/-- Exact `p1_circ_loop` header decoder (`547` instrs, `hop3_v7_aggr_air.rs:2002-2111`). -/
def emitP1CircHeader (pc : Nat) (pcs : Hop3Phase1ParseSubPcs) : List VmInstr :=
  let hasPrepPc := pc + 139
  let prepOkPc  := pc + 257
  let qdLoopPc  := pc + 317
  let qdDonePc  := pc + 351
  -- 1. `main_w` (`37`, `0..37`):
  ([insReadWitScalar] ++ emitBeqImm 0 pcs.failPc ++ emitStoreR0Abs (Hop3ProdRam.t 7) ++
   emitAssertLeImm pcs.assertU32LtPc (Hop3ProdRam.t 7) Hop3ProdRam.maxWidth ++
   emitStoreCm Hop3ProdRam.circMeta (Hop3ProdRam.t 0) CmOff.MAIN_W (Hop3ProdRam.t 7)) ++
  -- 2. `prep_w` (`33`, `37..70`):
  ([insReadWitScalar] ++ emitStoreR0Abs (Hop3ProdRam.t 8) ++
   emitAssertLeImm pcs.assertU32LtPc (Hop3ProdRam.t 8) Hop3ProdRam.maxWidth ++
   emitStoreCm Hop3ProdRam.circMeta (Hop3ProdRam.t 0) CmOff.PREP_W (Hop3ProdRam.t 8)) ++
  -- 3. `prep_h` read + dispatch (`26`, `70..96`):
  ([insReadWitScalar] ++ emitStoreR0Abs (Hop3ProdRam.t 9) ++
   emitStoreCm Hop3ProdRam.circMeta (Hop3ProdRam.t 0) CmOff.PREP_H (Hop3ProdRam.t 9) ++
   emitLoadAbs (Hop3ProdRam.t 9) ++ emitBneImmSkip 0 hasPrepPc (pc + 96)) ++
  -- 4a. `prep_h == 0` branch (`43`, `96..139`):
  (emitLoadAbs (Hop3ProdRam.t 8) ++ emitBneImmFail 0 pcs.failPc ++
   [insMoviNat 0xFFFF] ++ emitStoreR0Abs (Hop3ProdRam.t 10) ++
   emitStoreCm Hop3ProdRam.circMeta (Hop3ProdRam.t 0) CmOff.PREP_IDX (Hop3ProdRam.t 10) ++
   [insMoviNat 0] ++ emitStoreR0Abs (Hop3ProdRam.t 10) ++
   emitStoreCm Hop3ProdRam.circMeta (Hop3ProdRam.t 0) CmOff.PREP_LOG_H (Hop3ProdRam.t 10) ++
   [insJmp prepOkPc]) ++
  -- 4b. `p1_has_prep_c` branch (`118`, `139..257`):
  (emitLoadAbs (Hop3ProdRam.t 8) ++ emitBeqImm 0 pcs.failPc ++
   emitLoadAbs (Hop3ProdRam.t 9) ++ emitStoreR0Abs Ram.ARG0 ++ [insJal pcs.log2Pow2Pc] ++
   emitLoadAbs Ram.RET0 ++ emitStoreR0Abs (Hop3ProdRam.t 10) ++
   emitAssertLeImm pcs.assertU32LtPc (Hop3ProdRam.t 10) 32 ++
   emitAssertLeAddr pcs.assertU32LtPc Hop3ProdRam.pLfp (Hop3ProdRam.t 10) ++
   emitLoadAbs Hop3ProdRam.pLb ++ [insMovFromR0 2] ++ emitLoadAbs (Hop3ProdRam.t 10) ++
   [insAddR 2] ++ emitStoreR0Abs (Hop3ProdRam.t 11) ++
   emitAssertLeImm pcs.assertU32LtPc (Hop3ProdRam.t 11) 32 ++
   emitStoreCm Hop3ProdRam.circMeta (Hop3ProdRam.t 0) CmOff.PREP_LOG_H (Hop3ProdRam.t 10) ++
   emitStoreCm Hop3ProdRam.circMeta (Hop3ProdRam.t 0) CmOff.PREP_IDX (Hop3ProdRam.t 6) ++
   emitLoadAbs (Hop3ProdRam.t 6) ++ [insAddi 1] ++ emitStoreR0Abs (Hop3ProdRam.t 6)) ++
  -- 5. `max_deg` & `qd` init (`60`, `257..317`):
  ([insReadWitScalar] ++ emitStoreR0Abs (Hop3ProdRam.t 10) ++
   emitAssertLtImm pcs.assertU32LtPc (Hop3ProdRam.t 10) 1024 ++
   emitStoreCm Hop3ProdRam.circMeta (Hop3ProdRam.t 0) CmOff.MAX_DEG (Hop3ProdRam.t 10) ++
   [insMoviNat 1] ++ emitStoreR0Abs (Hop3ProdRam.t 11) ++
   emitLoadAbs (Hop3ProdRam.t 10) ++
   emitBeqImm 0 qdDonePc ++ emitBeqImm 1 qdDonePc ++ emitBeqImm 2 qdDonePc ++
   [insSubi 1] ++ emitStoreR0Abs (Hop3ProdRam.t 12)) ++
  -- 6. `p1_qd_loop` (`34`, `317..351`):
  (emitLoadAbs (Hop3ProdRam.t 11) ++ emitStoreR0Abs Ram.ARG0 ++
   emitLoadAbs (Hop3ProdRam.t 12) ++ emitStoreR0Abs Ram.ARG1 ++
   [insJal pcs.u32LtBoolPc] ++ emitLoadAbs Ram.RET0 ++ emitBeqImm 0 qdDonePc ++
   emitLoadAbs (Hop3ProdRam.t 11) ++ [insScaleR0 2 0] ++ emitStoreR0Abs (Hop3ProdRam.t 11) ++
   [insJmp qdLoopPc]) ++
  -- 7. `p1_qd_done` (`65`, `351..416`):
  (emitStoreCm Hop3ProdRam.circMeta (Hop3ProdRam.t 0) CmOff.QD (Hop3ProdRam.t 11) ++
   emitLoadIdx Hop3ProdRam.pow2U64 Hop3ProdRam.pLb ++ emitStoreR0Abs (Hop3ProdRam.t 12) ++
   emitAssertLeAddr pcs.assertU32LtPc (Hop3ProdRam.t 11) (Hop3ProdRam.t 12) ++
   emitLoadAbs (Hop3ProdRam.t 11) ++ [insScaleR0 5 0] ++ emitStoreR0Abs (Hop3ProdRam.t 12) ++
   emitAssertLeImm pcs.assertU32LtPc (Hop3ProdRam.t 12) Hop3ProdRam.maxWidth) ++
  -- 8. `lkp_gsize` (`37`, `416..453`):
  ([insReadWitScalar] ++ emitBeqImm 0 pcs.failPc ++ emitStoreR0Abs (Hop3ProdRam.t 10) ++
   emitAssertLeImm pcs.assertU32LtPc (Hop3ProdRam.t 10) 8 ++
   emitStoreCm Hop3ProdRam.circMeta (Hop3ProdRam.t 0) CmOff.LKP_GSIZE (Hop3ProdRam.t 10)) ++
  -- 9. `node_off`, `node_len`, `lkp_pref` (`94`, `453..547`):
  (emitStoreCm Hop3ProdRam.circMeta (Hop3ProdRam.t 0) CmOff.NODE_OFF (Hop3ProdRam.t 1) ++
   [insReadWitScalar] ++ emitStoreR0Abs (Hop3ProdRam.t 10) ++
   emitStoreCm Hop3ProdRam.circMeta (Hop3ProdRam.t 0) CmOff.NODE_LEN (Hop3ProdRam.t 10) ++
   emitLoadAbs (Hop3ProdRam.t 1) ++ [insMovFromR0 2] ++ emitLoadAbs (Hop3ProdRam.t 10) ++
   [insAddR 2] ++ emitStoreR0Abs (Hop3ProdRam.t 11) ++
   emitAssertLeImm pcs.assertU32LtPc (Hop3ProdRam.t 11) Hop3ProdRam.maxNodes ++
   [insReadWitScalar] ++ emitStoreR0Abs (Hop3ProdRam.t 11) ++
   emitAssertLeAddr pcs.assertU32LtPc (Hop3ProdRam.t 11) (Hop3ProdRam.t 10) ++
   emitStoreCm Hop3ProdRam.circMeta (Hop3ProdRam.t 0) CmOff.LKP_PREF (Hop3ProdRam.t 11))

private theorem emitStoreCm_len_p1 (cmBase ci off val : Nat) :
    (emitStoreCm cmBase ci off val).length = 12 := by
  simp only [emitStoreCm, List.length_append, List.length_cons, List.length_nil, emitLoadAbs_len]

private theorem emitLoadIdx_len_p1 (base idx : Nat) :
    (emitLoadIdx base idx).length = 6 := by
  simp only [emitLoadIdx, List.length_append, List.length_cons, List.length_nil, emitLoadAbs_len]

private theorem emitBneImmFail_len_p1 (val failPc : Nat) :
    (emitBneImmFail val failPc).length = 3 := rfl

theorem emitP1CircHeader_length (pc : Nat) (pcs : Hop3Phase1ParseSubPcs) :
    (emitP1CircHeader pc pcs).length = 547 := by
  simp only [emitP1CircHeader, List.length_append, List.length_cons, List.length_nil,
    emitLoadAbs_len, emitStoreR0Abs_len, emitBeqImm_len, emitBneImmSkip_len, emitBneImmFail_len_p1,
    emitStoreCm_len_p1, emitLoadIdx_len_p1, emitAssertLeImm_length, emitAssertLtImm_length,
    emitAssertLeAddr_length]

/-! ## 3. Certified `ExecLeadsP` Proofs -/

section Phase1ParseCoreProofs

variable {prog : Array VmInstr} {pubIo : PubIoMap} {memSize : Nat} {tape : VmTape}

private theorem lt_ord_p1 {n : Nat} (h : n < 2 ^ 35) : n < Goldilocks.order := by
  rw [gl_order_val]; omega

private theorem codeAt_peel_p1 {pc n nx ny : Nat} {xs ys : List VmInstr}
    (hc : CodeAt prog pc (xs ++ ys)) (htot : (xs ++ ys).length = n)
    (hy : ys.length = ny) (hsum : nx + ny = n := by omega) :
    CodeAt prog pc xs ∧ CodeAt prog (pc + nx) ys ∧ xs.length = nx := by
  have hx : xs.length = nx := by rw [List.length_append, hy] at htot; omega
  exact ⟨codeAt_append_left hc, hx ▸ codeAt_append_right hc, hx⟩

theorem exec_readWitScalar_ex_p1 {pc : Nat}
    (hget : prog[pc]? = some insReadWitScalar) :
    ExecLeadsP prog pubIo memSize tape pc (pc + 1) (fun _ => True)
      (fun st0 st1 => ∃ v : Goldilocks,
        st1 = { st0 with step := st0.step + 1, pc := pc + 1, r0 := v }) := by
  intro fuel st0 hpc _ hrun
  obtain ⟨f1, st1, hf1, hs1, hpc1, hq1, hrun1⟩ := exec_readWitScalar hget fuel st0 hpc trivial hrun
  exact ⟨f1, st1, hf1, hs1, hpc1, ⟨tape.witScalar st0.step, hq1⟩, hrun1⟩

/-- **Certified Ext5 Indexed Store (`emitStoreIdxFrom`, `11` instrs):**
Writes the full 5-limb `Ext5` cell `mem[valAddr]` into `mem[base + mem[idxAddr].c0.toNat]`. -/
theorem exec_emitStoreIdxFrom {pc base idxAddr valAddr : Nat}
    (hidxOrd : idxAddr < Goldilocks.order)
    (hvalOrd : valAddr < Goldilocks.order)
    (hcode : CodeAt prog pc (emitStoreIdxFrom base idxAddr valAddr)) :
    ExecLeadsP prog pubIo memSize tape pc (pc + 11)
      (fun st => (st.mem idxAddr).c0.toNat + base < Goldilocks.order)
      (fun st0 st1 =>
        let addr := (st0.mem idxAddr).c0.toNat + base
        addr < memSize ∧
        st1.mem = memWrite st0.mem addr (st0.mem valAddr) ∧
        st1.r3 = st0.r3) := by
  intro fuel st0 hpc hOrd hrun0
  have hsp : emitStoreIdxFrom base idxAddr valAddr =
      (emitLoadAbs idxAddr ++ [insAddi base, insMovFromR0 2]) ++
      (emitLoadAbs valAddr ++ [insMovToR0 2, insMovFromR0 1, insStoreMem 0]) := by
    simp [emitStoreIdxFrom, List.append_assoc]
  rw [hsp] at hcode
  have hA := codeAt_append_left hcode
  have hB := codeAt_append_right hcode
  obtain ⟨f1, st1, hf1, hs1, hpc1, hq1, hrun1⟩ :=
    exec_emitLoadAbs hidxOrd (codeAt_append_left hA) fuel st0 hpc trivial hrun0
  obtain ⟨f2, st2, hf2, hs2, hpc2, hq2, hrun2⟩ :=
    exec_addi base (by simpa [emitLoadAbs, emitSetReg] using codeAt_head (codeAt_append_right hA))
      f1 st1 hpc1 trivial hrun1
  obtain ⟨f3, st3, hf3, hs3, hpc3, hq3, hrun3⟩ :=
    exec_movFromR0 2 (by decide)
      (by simpa [emitLoadAbs, emitSetReg] using codeAt_head (codeAt_tail (codeAt_append_right hA)))
      f2 st2 hpc2 trivial hrun2
  have hs3_eq : st3.r2 = (st0.mem idxAddr).c0.add (Goldilocks.ofNat base) ∧
      st3.mem = st0.mem ∧ st3.r3 = st0.r3 := by
    rw [hq3, hq2, hq1]; simp [VmState.setReg]
  obtain ⟨f4, st4, hf4, hs4, hpc4, hq4, hrun4⟩ :=
    exec_emitLoadAbs hvalOrd (by simpa [emitLoadAbs, emitSetReg] using codeAt_append_left hB)
      f3 st3 (by omega) trivial hrun3
  have hBt := codeAt_append_right hB
  obtain ⟨f5, st5, hf5, hs5, hpc5, hq5, hrun5⟩ :=
    exec_movToR0 2 (by decide) (by simpa [emitLoadAbs, emitSetReg] using codeAt_head hBt)
      f4 st4 (by omega) trivial hrun4
  obtain ⟨f6, st6, hf6, hs6, hpc6, hq6, hrun6⟩ :=
    exec_movFromR0 1 (by decide) (by simpa [emitLoadAbs, emitSetReg] using codeAt_head (codeAt_tail hBt))
      f5 st5 hpc5 trivial hrun5
  have hs6_eq : st6.r1 = (st0.mem idxAddr).c0.add (Goldilocks.ofNat base) ∧
      st6.e = st0.mem valAddr ∧ st6.mem = st0.mem ∧ st6.r3 = st0.r3 := by
    rw [hq6, hq5, hq4]
    simp [VmState.setReg, VmState.getReg, hs3_eq.1, hs3_eq.2.1, hs3_eq.2.2]
  obtain ⟨f7, st7, hf7, hs7, hpc7, ⟨hMem7, hq7⟩, hrun7⟩ :=
    exec_storeMem (off := 0)
      (by simpa [emitLoadAbs, emitSetReg] using codeAt_head (codeAt_tail (codeAt_tail hBt)))
      f6 st6 hpc6 trivial hrun6
  have haddr : (((st0.mem idxAddr).c0.add (Goldilocks.ofNat base)).add (Goldilocks.ofNat 0)).toNat =
      (st0.mem idxAddr).c0.toNat + base := by
    rw [gl_ofNat_zero, gl_add_zero, gl_add_toNat_of_lt]
    · rw [gl_toNat_ofNat_of_lt (by omega)]
    · rw [gl_toNat_ofNat_of_lt (by omega)]; exact hOrd
  have hst7 : (st0.mem idxAddr).c0.toNat + base < memSize ∧
      st7.mem = memWrite st0.mem ((st0.mem idxAddr).c0.toNat + base) (st0.mem valAddr) ∧
      st7.r3 = st0.r3 := by
    rw [hs6_eq.1, haddr] at hMem7
    rw [hq7, hs6_eq.1, hs6_eq.2.1, hs6_eq.2.2.1, hs6_eq.2.2.2, haddr]
    exact ⟨hMem7, rfl, rfl⟩
  exact ⟨f7, st7, by omega, by omega, by omega, hst7, hrun7⟩

/-- **Certified Startup + `PUB_IO` + Phase 1 FRI (`0 → 1160`):**
Starting from `pc = 0` with `pubIo = hop3PubIoMap innerVk claimDig`, ANY accepting execution
establishes `Hop3StartupRamInv st1.mem romB2Start innerVk claimDig fri` — in particular
all stdlib constants, `4×256` `dp_t`/`dp_it` LUTs, both public statement digests, and
`meetsCdhz25FloorHop3 0 fri = true`! -/
theorem exec_emitStartupPubIoAndFri {romB2Start subAssertPc failPc : Nat}
    {innerVk claimDig : Digest64}
    (hf : FailTrap prog failPc) (hsub : subAssertPc < Goldilocks.order)
    (hcSub : CodeAt prog subAssertPc (emitSubAssertU32Lt failPc))
    (hcode : CodeAt prog 0 (emitStartupPubIoAndFri romB2Start subAssertPc failPc)) :
    ExecLeadsP prog (hop3PubIoMap innerVk claimDig) memSize tape 0 1160 (fun _ => True)
      (fun _ st1 => ∃ fri : FriParams, Hop3StartupRamInv st1.mem romB2Start innerVk claimDig fri) := by
  intro fuel st0 hpc _ hrun0
  have hPubLen : ∀ i b, (emitReadPubDigest64 i b).length = 196 := fun _ _ => by
    simp only [emitReadPubDigest64, emitReadPubQuad, emitPackR0123, List.length_append,
      List.length_cons, List.length_nil, emitLoadAbs_len, emitStoreAbs_len, emitStoreR0Abs_len]
    rfl
  have hlen := emitStartupPubIoAndFri_length romB2Start subAssertPc failPc
  unfold emitStartupPubIoAndFri at hcode hlen
  have ⟨p6, hcFri, l6⟩ := codeAt_peel_p1 hcode hlen (nx := 871) (ny := 289) (emitPhase1FriParams_length _ _ _)
  have ⟨p5, hcPubCl, l5⟩ := codeAt_peel_p1 p6 l6 (nx := 675) (ny := 196) (hPubLen _ _)
  have ⟨p4, hcPubVk, l4⟩ := codeAt_peel_p1 p5 l5 (nx := 479) (ny := 196) (hPubLen _ _)
  have ⟨p3, hcDp, l3⟩ := codeAt_peel_p1 p4 l4 (nx := 232) (ny := 247) (emitInitDp_length _)
  have ⟨p2, hcPow2, l2⟩ := codeAt_peel_p1 p3 l3 (nx := 154) (ny := 78) (emitInitPow2_length _)
  have ⟨p1, hcRoots, l1⟩ := codeAt_peel_p1 p2 l2 (nx := 78) (ny := 76) (emitInitRoots_length _)
  have ⟨hcStd, hcConsts, _⟩ := codeAt_peel_p1 p1 l1 (nx := 59) (ny := 19) emitInitConsts_length
  clear hcode hlen p6 l6 p5 l5 p4 l4 p3 l3 p2 l2 p1 l1
  -- 1. `emitStdlibInit` (`0..59`):
  obtain ⟨f1, st1, hf1, hs1, hpc1, ⟨hB2_1, hSP_1, hC1_1, hI2_1, hC3_1, hT32_1, hM32_1, _, _, _, _⟩, hrun1⟩ :=
    exec_emitStdlibInit hcStd fuel st0 hpc trivial hrun0
  -- 2. `emitInitConsts` (`59..78`):
  obtain ⟨f2, st2, hf2, hs2, hpc2, ⟨hCX_2, hI7_2, hNI2_2, hFr2⟩, hrun2⟩ :=
    exec_emitInitConsts hcConsts f1 st1 hpc1 trivial hrun1
  -- 3. `emitInitRoots` (`78..154`):
  obtain ⟨f3, st3, hf3, hs3, hpc3, ⟨hR_3, hIR_3, hFr3⟩, hrun3⟩ :=
    exec_emitInitRoots (lt_ord_p1 (by decide)) hcRoots f2 st2 hpc2 trivial hrun2
  -- 4. `emitInitPow2` (`154..232`):
  obtain ⟨f4, st4, hf4, hs4, hpc4, ⟨hP2_4, hIP2_4, hFr4⟩, hrun4⟩ :=
    exec_emitInitPow2 (lt_ord_p1 (by decide)) hcPow2 f3 st3 hpc3 trivial hrun3
  -- 5. `emitInitDp` (`232..479`):
  have hR_4 : ∀ i ≤ 32, st4.mem (Hop3ProdRam.twoAdicRoots + i) = GoldilocksExt5.embed (Goldilocks.twoAdicGenerator i) := fun i hi => by
    rw [hFr4 _ ⟨by unfold Hop3ProdRam.twoAdicRoots Hop3ProdRam.pow2U64; omega,
      by unfold Hop3ProdRam.twoAdicRoots Hop3ProdRam.invPow2; omega,
      by unfold Hop3ProdRam.twoAdicRoots Hop3ProdRam.t Hop3ProdRam.tBase; omega,
      by unfold Hop3ProdRam.twoAdicRoots Hop3ProdRam.t Hop3ProdRam.tBase; omega,
      by unfold Hop3ProdRam.twoAdicRoots Hop3ProdRam.t Hop3ProdRam.tBase; omega⟩]
    exact hR_3 i hi
  have hIR_4 : ∀ i ≤ 32, st4.mem (Hop3ProdRam.invTwoAdicRoots + i) = GoldilocksExt5.embed (Goldilocks.twoAdicGenerator i).inv := fun i hi => by
    rw [hFr4 _ ⟨by unfold Hop3ProdRam.invTwoAdicRoots Hop3ProdRam.pow2U64; omega,
      by unfold Hop3ProdRam.invTwoAdicRoots Hop3ProdRam.invPow2; omega,
      by unfold Hop3ProdRam.invTwoAdicRoots Hop3ProdRam.t Hop3ProdRam.tBase; omega,
      by unfold Hop3ProdRam.invTwoAdicRoots Hop3ProdRam.t Hop3ProdRam.tBase; omega,
      by unfold Hop3ProdRam.invTwoAdicRoots Hop3ProdRam.t Hop3ProdRam.tBase; omega⟩]
    exact hIR_3 i hi
  obtain ⟨f5, st5, hf5, hs5, hpc5, ⟨hDp_5, hFr5⟩, hrun5⟩ :=
    exec_emitInitDp (lt_ord_p1 (by decide)) hcDp f4 st4 hpc4 ⟨hR_4, hIR_4⟩ hrun4
  -- 6. `emitReadPubDigest64 0 pubInnerVk` (`479..675`):
  have hPubVk : ∀ k < 4, hop3PubIoMap innerVk claimDig (0 + k) = some (digest64PairLimbs innerVk k) := fun k hk => by
    unfold hop3PubIoMap; simp [hk]
  obtain ⟨f6, st6, hf6, hs6, hpc6, ⟨hVk_6, hFr6⟩, hrun6⟩ :=
    exec_emitReadPubDigest64 (by decide) (lt_ord_p1 (by decide)) (lt_ord_p1 (by decide)) hPubVk hcPubVk f5 st5 hpc5 trivial hrun5
  -- 7. `emitReadPubDigest64 4 pubClaimDig` (`675..871`):
  have hPubCl : ∀ k < 4, hop3PubIoMap innerVk claimDig (4 + k) = some (digest64PairLimbs claimDig k) := fun k hk => by
    unfold hop3PubIoMap
    have h1 : ¬ (4 + k < 4) := by omega
    have h2 : 4 + k < 8 := by omega
    simp [h1, h2]
  obtain ⟨f7, st7, hf7, hs7, hpc7, ⟨hCl_7, hFr7⟩, hrun7⟩ :=
    exec_emitReadPubDigest64 (by decide) (lt_ord_p1 (by decide)) (lt_ord_p1 (by decide)) hPubCl hcPubCl f6 st6 hpc6 trivial hrun6
  -- 8. `emitPhase1FriParams` (`871..1160`):
  have hKeep4to7 : ∀ a, a ≠ Ram.SCRATCH0 →
      ¬ (Hop3ProdRam.dpT0 ≤ a ∧ a < Hop3ProdRam.dpT0 + 1024) →
      ¬ (Hop3ProdRam.dpIt0 ≤ a ∧ a < Hop3ProdRam.dpIt0 + 1024) →
      ¬ (Hop3ProdRam.tBase ≤ a ∧ a < Hop3ProdRam.tBase + 10) →
      ¬ (Hop3ProdRam.pubInnerVk ≤ a ∧ a < Hop3ProdRam.pubInnerVk + 16) →
      ¬ (Hop3ProdRam.pubClaimDig ≤ a ∧ a < Hop3ProdRam.pubClaimDig + 16) →
      st7.mem a = st4.mem a := fun a hs hd1 hd2 ht hv hc => by
    rw [hFr7 a ⟨hs, hc⟩, hFr6 a ⟨hs, hv⟩, hFr5 a ⟨hd1, hd2, ht⟩]
  have hP2_7 : ∀ k ≤ 32, st7.mem (Hop3ProdRam.pow2U64 + k) = GoldilocksExt5.embed (Goldilocks.ofNat (2 ^ k)) := fun k hk => by
    rw [hKeep4to7 _ (by unfold Hop3ProdRam.pow2U64 Ram.SCRATCH0; omega)
      (by unfold Hop3ProdRam.pow2U64 Hop3ProdRam.dpT0; omega)
      (by unfold Hop3ProdRam.pow2U64 Hop3ProdRam.dpIt0; omega)
      (by unfold Hop3ProdRam.pow2U64 Hop3ProdRam.tBase; omega)
      (by unfold Hop3ProdRam.pow2U64 Hop3ProdRam.pubInnerVk; omega)
      (by unfold Hop3ProdRam.pow2U64 Hop3ProdRam.pubClaimDig; omega)]
    exact hP2_4 k hk
  obtain ⟨f8, st8, hf8, hs8, hpc8, ⟨fri, hFri_8, hFr8⟩, hrun8⟩ :=
    exec_emitPhase1FriParams hf hsub (lt_ord_p1 (by decide)) hcSub hcFri f7 st7 hpc7 hP2_7 hrun7
  -- Assemble `Hop3StartupRamInv st8.mem`:
  have hKeepLow : ∀ a, a < StdRam.APP_BASE → a ≠ Ram.SCRATCH0 → a ≠ Ram.ARG0 → a ≠ Ram.ARG1 → st8.mem a = st1.mem a :=
    fun a hlo hscr ha0 ha1 => by
      have hneConst : ∀ x, StdRam.APP_BASE ≤ x → a ≠ x := fun x hx heq => by omega
      rw [hFr8 a ⟨ha0, ha1, by unfold StdRam.APP_BASE Hop3ProdRam.pLb at *; omega⟩,
          hKeep4to7 a hscr
            (by unfold StdRam.APP_BASE Hop3ProdRam.dpT0 at *; omega)
            (by unfold StdRam.APP_BASE Hop3ProdRam.dpIt0 at *; omega)
            (by unfold StdRam.APP_BASE Hop3ProdRam.tBase at *; omega)
            (by unfold StdRam.APP_BASE Hop3ProdRam.pubInnerVk at *; omega)
            (by unfold StdRam.APP_BASE Hop3ProdRam.pubClaimDig at *; omega),
          hFr4 a ⟨by unfold StdRam.APP_BASE Hop3ProdRam.pow2U64 at *; omega,
            by unfold StdRam.APP_BASE Hop3ProdRam.invPow2 at *; omega,
            hneConst _ (by decide), hneConst _ (by decide), hneConst _ (by decide)⟩,
          hFr3 a ⟨by unfold StdRam.APP_BASE Hop3ProdRam.twoAdicRoots at *; omega,
            by unfold StdRam.APP_BASE Hop3ProdRam.invTwoAdicRoots at *; omega,
            hneConst _ (by decide), hneConst _ (by decide), hneConst _ (by decide)⟩,
          hFr2 a ⟨hneConst _ (by decide), hneConst _ (by decide), hneConst _ (by decide)⟩]
  have hKeep2to8 : ∀ a, a = Hop3ProdRam.constX ∨ a = Hop3ProdRam.constInv7 ∨ a = Hop3ProdRam.constNegInv2 →
      st8.mem a = st2.mem a := fun a ha => by
    rcases ha with rfl | rfl | rfl <;>
      rw [hFr8 _ ⟨by decide, by decide, by decide⟩,
          hKeep4to7 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hFr4 _ ⟨by decide, by decide, by decide, by decide, by decide⟩,
          hFr3 _ ⟨by decide, by decide, by decide, by decide, by decide⟩]
  refine ⟨f8, st8, by clear * - hf1 hf2 hf3 hf4 hf5 hf6 hf7 hf8; omega,
    by clear * - hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8; omega, hpc8, ⟨fri, ?_⟩, hrun8⟩
  refine {
    mem_b2Next := by rw [hKeepLow _ (by decide) (by decide) (by decide) (by decide), hB2_1]
    mem_sp := by rw [hKeepLow _ (by decide) (by decide) (by decide) (by decide), hSP_1]
    mem_c1 := by rw [hKeepLow _ (by decide) (by decide) (by decide) (by decide), hC1_1]
    mem_cinv2 := by rw [hKeepLow _ (by decide) (by decide) (by decide) (by decide), hI2_1]
    mem_c3 := by rw [hKeepLow _ (by decide) (by decide) (by decide) (by decide), hC3_1]
    mem_two32 := by rw [hKeepLow _ (by decide) (by decide) (by decide) (by decide), hT32_1]
    mem_maxu32 := by rw [hKeepLow _ (by decide) (by decide) (by decide) (by decide), hM32_1]
    mem_constX := by rw [hKeep2to8 _ (Or.inl rfl), hCX_2]
    mem_inv7 := by rw [hKeep2to8 _ (Or.inr (Or.inl rfl)), hI7_2]
    mem_negInv2 := by rw [hKeep2to8 _ (Or.inr (Or.inr rfl)), hNI2_2]
    roots_ok := fun k hk => by
      rw [hFr8 _ ⟨by unfold Hop3ProdRam.twoAdicRoots Ram.ARG0; omega, by unfold Hop3ProdRam.twoAdicRoots Ram.ARG1; omega,
            by unfold Hop3ProdRam.twoAdicRoots Hop3ProdRam.pLb Hop3ProdRam.pFinPolyLen; omega⟩,
          hKeep4to7 _ (by unfold Hop3ProdRam.twoAdicRoots Ram.SCRATCH0; omega)
            (by unfold Hop3ProdRam.twoAdicRoots Hop3ProdRam.dpT0; omega)
            (by unfold Hop3ProdRam.twoAdicRoots Hop3ProdRam.dpIt0; omega)
            (by unfold Hop3ProdRam.twoAdicRoots Hop3ProdRam.tBase; omega)
            (by unfold Hop3ProdRam.twoAdicRoots Hop3ProdRam.pubInnerVk; omega)
            (by unfold Hop3ProdRam.twoAdicRoots Hop3ProdRam.pubClaimDig; omega)]
      exact hR_4 k hk
    invRoots_ok := fun k hk => by
      rw [hFr8 _ ⟨by unfold Hop3ProdRam.invTwoAdicRoots Ram.ARG0; omega, by unfold Hop3ProdRam.invTwoAdicRoots Ram.ARG1; omega,
            by unfold Hop3ProdRam.invTwoAdicRoots Hop3ProdRam.pLb Hop3ProdRam.pFinPolyLen; omega⟩,
          hKeep4to7 _ (by unfold Hop3ProdRam.invTwoAdicRoots Ram.SCRATCH0; omega)
            (by unfold Hop3ProdRam.invTwoAdicRoots Hop3ProdRam.dpT0; omega)
            (by unfold Hop3ProdRam.invTwoAdicRoots Hop3ProdRam.dpIt0; omega)
            (by unfold Hop3ProdRam.invTwoAdicRoots Hop3ProdRam.tBase; omega)
            (by unfold Hop3ProdRam.invTwoAdicRoots Hop3ProdRam.pubInnerVk; omega)
            (by unfold Hop3ProdRam.invTwoAdicRoots Hop3ProdRam.pubClaimDig; omega)]
      exact hIR_4 k hk
    pow2_ok := fun k hk => by
      rw [hFr8 _ ⟨by unfold Hop3ProdRam.pow2U64 Ram.ARG0; omega, by unfold Hop3ProdRam.pow2U64 Ram.ARG1; omega,
            by unfold Hop3ProdRam.pow2U64 Hop3ProdRam.pLb Hop3ProdRam.pFinPolyLen; omega⟩]
      exact hP2_7 k hk
    invPow2_ok := fun k hk => by
      rw [hFr8 _ ⟨by unfold Hop3ProdRam.invPow2 Ram.ARG0; omega, by unfold Hop3ProdRam.invPow2 Ram.ARG1; omega,
            by unfold Hop3ProdRam.invPow2 Hop3ProdRam.pLb Hop3ProdRam.pFinPolyLen; omega⟩,
          hKeep4to7 _ (by unfold Hop3ProdRam.invPow2 Ram.SCRATCH0; omega)
            (by unfold Hop3ProdRam.invPow2 Hop3ProdRam.dpT0; omega)
            (by unfold Hop3ProdRam.invPow2 Hop3ProdRam.dpIt0; omega)
            (by unfold Hop3ProdRam.invPow2 Hop3ProdRam.tBase; omega)
            (by unfold Hop3ProdRam.invPow2 Hop3ProdRam.pubInnerVk; omega)
            (by unfold Hop3ProdRam.invPow2 Hop3ProdRam.pubClaimDig; omega)]
      exact hIP2_4 k hk
    dp_ok :=
      ⟨fun k hk b hb => by
        rw [hFr8 _ ⟨by unfold Hop3ProdRam.dpT0 Ram.ARG0; omega, by unfold Hop3ProdRam.dpT0 Ram.ARG1; omega,
              by unfold Hop3ProdRam.dpT0 Hop3ProdRam.pLb Hop3ProdRam.pFinPolyLen; omega⟩,
            hFr7 _ ⟨by unfold Hop3ProdRam.dpT0 Ram.SCRATCH0; omega, by unfold Hop3ProdRam.dpT0 Hop3ProdRam.pubClaimDig; omega⟩,
            hFr6 _ ⟨by unfold Hop3ProdRam.dpT0 Ram.SCRATCH0; omega, by unfold Hop3ProdRam.dpT0 Hop3ProdRam.pubInnerVk; omega⟩]
        exact hDp_5.1 k hk b hb,
       fun k hk b hb => by
        rw [hFr8 _ ⟨by unfold Hop3ProdRam.dpIt0 Ram.ARG0; omega, by unfold Hop3ProdRam.dpIt0 Ram.ARG1; omega,
              by unfold Hop3ProdRam.dpIt0 Hop3ProdRam.pLb Hop3ProdRam.pFinPolyLen; omega⟩,
            hFr7 _ ⟨by unfold Hop3ProdRam.dpIt0 Ram.SCRATCH0; omega, by unfold Hop3ProdRam.dpIt0 Hop3ProdRam.pubClaimDig; omega⟩,
            hFr6 _ ⟨by unfold Hop3ProdRam.dpIt0 Ram.SCRATCH0; omega, by unfold Hop3ProdRam.dpIt0 Hop3ProdRam.pubInnerVk; omega⟩]
        exact hDp_5.2 k hk b hb⟩
    pubInnerVk_ok := fun w hw => by
      rw [hFr8 _ ⟨by unfold Hop3ProdRam.pubInnerVk Ram.ARG0; omega, by unfold Hop3ProdRam.pubInnerVk Ram.ARG1; omega,
            by unfold Hop3ProdRam.pubInnerVk Hop3ProdRam.pLb Hop3ProdRam.pFinPolyLen; omega⟩,
          hFr8 _ ⟨by unfold Hop3ProdRam.pubInnerVk Ram.ARG0; omega, by unfold Hop3ProdRam.pubInnerVk Ram.ARG1; omega,
            by unfold Hop3ProdRam.pubInnerVk Hop3ProdRam.pLb Hop3ProdRam.pFinPolyLen; omega⟩,
          hFr7 _ ⟨by unfold Hop3ProdRam.pubInnerVk Ram.SCRATCH0; omega, by unfold Hop3ProdRam.pubInnerVk Hop3ProdRam.pubClaimDig; omega⟩,
          hFr7 _ ⟨by unfold Hop3ProdRam.pubInnerVk Ram.SCRATCH0; omega, by unfold Hop3ProdRam.pubInnerVk Hop3ProdRam.pubClaimDig; omega⟩]
      exact hVk_6 w hw
    pubClaimDig_ok := fun w hw => by
      rw [hFr8 _ ⟨by unfold Hop3ProdRam.pubClaimDig Ram.ARG0; omega, by unfold Hop3ProdRam.pubClaimDig Ram.ARG1; omega,
            by unfold Hop3ProdRam.pubClaimDig Hop3ProdRam.pLb Hop3ProdRam.pFinPolyLen; omega⟩,
          hFr8 _ ⟨by unfold Hop3ProdRam.pubClaimDig Ram.ARG0; omega, by unfold Hop3ProdRam.pubClaimDig Ram.ARG1; omega,
            by unfold Hop3ProdRam.pubClaimDig Hop3ProdRam.pLb Hop3ProdRam.pFinPolyLen; omega⟩]
      exact hCl_7 w hw
    fri_ok := hFri_8 }

/-! ## 4. Certified `p1_qd_loop` & `emitP1CircHeader` -/

/-- Exact pure specification of `Circuit.quotientDegree` as a function of `maxDeg`. -/
def qdSpec (maxDeg : Nat) : Nat :=
  (max maxDeg 2 - 1).nextPowerOfTwo

theorem qdSpec_eq_circuit_qd (c : Circuit Goldilocks) :
    qdSpec c.maxConstraintDegree = c.quotientDegree := rfl

/-- Helper: certified `p1_qd_loop` (`34` instrs): doubles `t[11]` from `1` until `t[11] ≥ target = maxDeg - 1`. -/
private theorem exec_p1_qd_loop {pc maxDeg sp : Nat} {pcs : Hop3Phase1ParseSubPcs}
    (hpcOrd : pc + 34 < Goldilocks.order)
    (hGt2 : 2 < maxDeg) (hLt1024 : maxDeg < 1024)
    (_hspLo : Ram.CALL_STACK_BASE ≤ sp) (_hspHi : sp + 1 < Ram.CALL_STACK_BASE + 32)
    (hSubs : Hop3Phase1ParseSubsCode prog pcs)
    (hcLoop : CodeAt prog pc
      (emitLoadAbs (Hop3ProdRam.t 11) ++ emitStoreR0Abs Ram.ARG0 ++
       emitLoadAbs (Hop3ProdRam.t 12) ++ emitStoreR0Abs Ram.ARG1 ++
       [insJal pcs.u32LtBoolPc] ++ emitLoadAbs Ram.RET0 ++ emitBeqImm 0 (pc + 34) ++
       emitLoadAbs (Hop3ProdRam.t 11) ++ [insScaleR0 2 0] ++ emitStoreR0Abs (Hop3ProdRam.t 11) ++
       [insJmp pc])) :
    ExecLeadsS prog pubIo memSize tape pc (pc + 34)
      (fun st =>
        st.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        st.mem (Hop3ProdRam.t 11) = GoldilocksExt5.embed (Goldilocks.ofNat 1) ∧
        st.mem (Hop3ProdRam.t 12) = GoldilocksExt5.embed (Goldilocks.ofNat (maxDeg - 1)))
      (fun st0 st1 =>
        st1.mem (Hop3ProdRam.t 11) = GoldilocksExt5.embed (Goldilocks.ofNat (qdSpec maxDeg)) ∧
        st1.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        st1.mem Ram.B2_NEXT_H = st0.mem Ram.B2_NEXT_H ∧
        st1.mem Ram.CONST_ONE = st0.mem Ram.CONST_ONE ∧
        MemAgreeOn (fun a => StdRam.APP_BASE ≤ a ∧ a ≠ Hop3ProdRam.t 11) st0.mem st1.mem) := by
  intro fuel st0 hpc ⟨hSP0, hT11_0, hT12_0⟩ hrun0
  have hLen : (emitLoadAbs (Hop3ProdRam.t 11) ++ emitStoreR0Abs Ram.ARG0 ++
       emitLoadAbs (Hop3ProdRam.t 12) ++ emitStoreR0Abs Ram.ARG1 ++
       [insJal pcs.u32LtBoolPc] ++ emitLoadAbs Ram.RET0 ++ emitBeqImm 0 (pc + 34) ++
       emitLoadAbs (Hop3ProdRam.t 11) ++ [insScaleR0 2 0] ++ emitStoreR0Abs (Hop3ProdRam.t 11) ++
       [insJmp pc]).length = 34 := by
    simp only [List.length_append, List.length_cons, List.length_nil, emitLoadAbs_len, emitStoreR0Abs_len, emitBeqImm_len]
  have ⟨p9, hcJmp, l9⟩ := codeAt_peel_p1 hcLoop hLen (nx := 33) (ny := 1) rfl
  have ⟨p8, hcSt11, l8⟩ := codeAt_peel_p1 p9 l9 (nx := 28) (ny := 5) (emitStoreR0Abs_len _)
  have ⟨p7, hcSc2, l7⟩ := codeAt_peel_p1 p8 l8 (nx := 27) (ny := 1) rfl
  have ⟨p6, hcLd11b, l6⟩ := codeAt_peel_p1 p7 l7 (nx := 24) (ny := 3) (emitLoadAbs_len _)
  have ⟨p5, hcBeq, l5⟩ := codeAt_peel_p1 p6 l6 (nx := 20) (ny := 4) (emitBeqImm_len _ _)
  have ⟨p4, hcLdRet, l4⟩ := codeAt_peel_p1 p5 l5 (nx := 17) (ny := 3) (emitLoadAbs_len _)
  have ⟨p3, hcJal, l3⟩ := codeAt_peel_p1 p4 l4 (nx := 16) (ny := 1) rfl
  have ⟨p2, hcStA1, l2⟩ := codeAt_peel_p1 p3 l3 (nx := 11) (ny := 5) (emitStoreR0Abs_len _)
  have ⟨p1, hcLd12, l1⟩ := codeAt_peel_p1 p2 l2 (nx := 8) (ny := 3) (emitLoadAbs_len _)
  have ⟨hcLd11a, hcStA0, _⟩ := codeAt_peel_p1 p1 l1 (nx := 3) (ny := 5) (emitStoreR0Abs_len _)
  clear hcLoop hLen p9 l9 p8 l8 p7 l7 p6 l6 p5 l5 p4 l4 p3 l3 p2 l2 p1 l1
  let QFrame : Nat → Prop := fun a => StdRam.APP_BASE ≤ a ∧ a ≠ Hop3ProdRam.t 11
  let QInv : VmState → Prop := fun st =>
    ∃ k : Nat, k ≤ 10 ∧
      (k = 0 ∨ 2 ^ (k - 1) < maxDeg - 1) ∧
      st.mem (Hop3ProdRam.t 11) = GoldilocksExt5.embed (Goldilocks.ofNat (2 ^ k)) ∧
      st.mem (Hop3ProdRam.t 12) = GoldilocksExt5.embed (Goldilocks.ofNat (maxDeg - 1)) ∧
      st.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
      st.mem Ram.B2_NEXT_H = st0.mem Ram.B2_NEXT_H ∧
      st.mem Ram.CONST_ONE = st0.mem Ram.CONST_ONE ∧
      MemAgreeOn QFrame st0.mem st.mem
  let QDone : VmState → Prop := fun st =>
    st.mem (Hop3ProdRam.t 11) = GoldilocksExt5.embed (Goldilocks.ofNat (qdSpec maxDeg)) ∧
    st.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
    st.mem Ram.B2_NEXT_H = st0.mem Ram.B2_NEXT_H ∧
    st.mem Ram.CONST_ONE = st0.mem Ram.CONST_ONE ∧
    MemAgreeOn QFrame st0.mem st.mem
  have hStep : ∀ (f : Nat) (st : VmState), st.pc = pc → QInv st →
      runMicroVmFuel prog pubIo memSize tape f st = some true →
      (∃ f' st', f' ≤ f ∧ st.step ≤ st'.step ∧ st'.pc = pc + 34 ∧ QDone st' ∧
        runMicroVmFuel prog pubIo memSize tape f' st' = some true) ∨
      (∃ f' st', f' < f ∧ st.step < st'.step ∧ st'.pc = pc ∧ QInv st' ∧
        (∀ sEnd, QDone sEnd → QDone sEnd) ∧ runMicroVmFuel prog pubIo memSize tape f' st' = some true) := by
    intro f st hpcL ⟨k, hkLe, hMin, hT11, hT12, hSP, hB2, hC1, hFr⟩ hrunL
    have h2kLe : 2 ^ k ≤ 1024 := Nat.pow_le_pow_right (by decide) hkLe
    obtain ⟨f0, sta0, hf0, hs0, hpc0, hq0, hruna0⟩ := exec_emitLoadAbs (lt_ord_p1 (by decide)) hcLd11a f st hpcL trivial hrunL
    obtain ⟨f1, sta1, hf1, hs1, hpc1, hq1, hruna1⟩ := exec_emitStoreR0Abs (lt_ord_p1 (by decide)) hcStA0 f0 sta0 hpc0 trivial hruna0
    obtain ⟨f2, sta2, hf2, hs2, hpc2, hq2, hruna2⟩ := exec_emitLoadAbs (lt_ord_p1 (by decide)) hcLd12 f1 sta1 hpc1 trivial hruna1
    obtain ⟨f3, sta3, hf3, hs3, hpc3, hq3, hruna3⟩ := exec_emitStoreR0Abs (lt_ord_p1 (by decide)) hcStA1 f2 sta2 hpc2 trivial hruna2
    obtain ⟨f4, sta4, hf4, hs4, hpc4, hq4, hruna4⟩ :=
      exec_jal (pc := pc + 16) (target := pcs.u32LtBoolPc) (by clear * - hSubs; have := hSubs.u32LtOrd; omega) (codeAt_head hcJal) f3 sta3 hpc3 trivial hruna3
    have hm4 : sta4.r3 = Goldilocks.ofNat (pc + 17) ∧
        sta4.mem = memWrite (memWrite st.mem Ram.ARG0 (GoldilocksExt5.embed (Goldilocks.ofNat (2 ^ k))))
          Ram.ARG1 (GoldilocksExt5.embed (Goldilocks.ofNat (maxDeg - 1))) := by
      simp only [hq4, hq3, hq2, hq1, hq0, hT11,
        memWrite_ne (show Hop3ProdRam.t 12 ≠ Ram.ARG0 by decide), hT12]
      exact ⟨trivial, rfl⟩
    have hArg0_4 : (sta4.mem Ram.ARG0).c0.toNat = 2 ^ k := by
      rw [hm4.2, memWrite_ne (by decide), memWrite_same]
      exact gl_toNat_ofNat_of_lt (lt_ord_p1 (by omega))
    have hArg1_4 : (sta4.mem Ram.ARG1).c0.toNat = maxDeg - 1 := by
      rw [hm4.2, memWrite_same]
      exact gl_toNat_ofNat_of_lt (lt_ord_p1 (by omega))
    obtain ⟨f5, sta5, hf5, hs5, hpc5, ⟨hm5, _⟩, hruna5⟩ :=
      exec_subH3U32LtBool (pc := pcs.u32LtBoolPc) (retPc := pc + 17)
        (by clear * - hpcOrd; omega) (by clear * - hSubs; have := hSubs.u32LtOrd; omega) hSubs.cU32LtBool f4 sta4 hpc4
        ⟨hm4.1, by rw [hArg0_4]; omega, by rw [hArg1_4]; omega⟩ hruna4
    rw [hArg0_4, hArg1_4] at hm5
    obtain ⟨f6, sta6, hf6, hs6, hpc6, hq6, hruna6⟩ := exec_emitLoadAbs (lt_ord_p1 (by decide)) hcLdRet f5 sta5 hpc5 trivial hruna5
    obtain ⟨f7, sta7, hf7, hs7, hruna7, hbr⟩ :=
      exec_emitBeqImm_split (pc := pc + 20) (val := 0) (target := pc + 34) (by clear * - hpcOrd; omega) hcBeq hpc6 hruna6
    have hKeep5 : ∀ a, a ≠ Ram.ARG0 → a ≠ Ram.ARG1 → a ≠ Ram.RET0 → sta5.mem a = st.mem a := fun a h0 h1 hr => by
      rw [hm5, memWrite_ne hr, hm4.2, memWrite_ne h1, memWrite_ne h0]
    rcases hbr with ⟨hEq0, hsta7⟩ | ⟨hNe0, hsta7⟩
    · rw [hq6, hm5, memWrite_same] at hEq0
      dsimp only [GoldilocksExt5.embed] at hEq0
      have hGe : maxDeg - 1 ≤ 2 ^ k := by
        by_contra hlt
        simp only [show 2 ^ k < maxDeg - 1 by omega, ↓reduceIte] at hEq0
        exact absurd (gl_ofNat_inj_of_lt (lt_ord_p1 (by decide)) (lt_ord_p1 (by decide)) hEq0) (by decide)
      have hQdEq : qdSpec maxDeg = 2 ^ k := by
        unfold qdSpec
        have hm : max maxDeg 2 - 1 = maxDeg - 1 := by omega
        rw [hm, Nat.nextPowerOfTwo_eq_iff]
        refine ⟨hGe, ⟨k, rfl⟩, fun m hnm ⟨j, hj⟩ => ?_⟩
        subst hj
        rcases hMin with rfl | hlt'
        · simp at hGe; omega
        · have hkj : k ≤ j := by
            by_contra hltj
            have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (show j ≤ k - 1 by omega)
            omega
          exact Nat.pow_le_pow_right (by decide : 1 ≤ 2) hkj
      have hm7 : sta7.mem = sta5.mem := by rw [hsta7, hq6]
      exact Or.inl ⟨f7, sta7, by clear * - hf0 hf1 hf2 hf3 hf4 hf5 hf6 hf7; omega,
        by clear * - hs0 hs1 hs2 hs3 hs4 hs5 hs6 hs7; omega, by rw [hsta7],
        ⟨by rw [hm7, hKeep5 _ (by decide) (by decide) (by decide), hT11, hQdEq],
         by rw [hm7, hKeep5 _ (by decide) (by decide) (by decide), hSP],
         by rw [hm7, hKeep5 _ (by decide) (by decide) (by decide), hB2],
         by rw [hm7, hKeep5 _ (by decide) (by decide) (by decide), hC1],
         fun a ⟨hApp, h11⟩ => by rw [hm7, hKeep5 a (by unfold Ram.ARG0 StdRam.APP_BASE at *; omega)
           (by unfold Ram.ARG1 StdRam.APP_BASE at *; omega) (by unfold Ram.RET0 StdRam.APP_BASE at *; omega), hFr a ⟨hApp, h11⟩]⟩, hruna7⟩
    · rw [hq6, hm5, memWrite_same] at hNe0
      dsimp only [GoldilocksExt5.embed] at hNe0
      have hLt : 2 ^ k < maxDeg - 1 := by
        by_contra hge
        simp only [hge, ↓reduceIte] at hNe0; exact hNe0 rfl
      have hkLt10 : k < 10 := by
        by_contra hge
        have h10 : k = 10 := by omega
        subst h10; norm_num at hLt; omega
      have hm7 : sta7.mem = sta5.mem := by rw [hsta7, hq6]
      obtain ⟨f8, sta8, hf8, hs8, hpc8, hq8, hruna8⟩ := exec_emitLoadAbs (lt_ord_p1 (by decide)) hcLd11b f7 sta7 (by rw [hsta7]) trivial hruna7
      obtain ⟨f9, sta9, hf9, hs9, hpc9, hq9, hruna9⟩ := exec_scaleR0 2 0 (codeAt_head hcSc2) f8 sta8 hpc8 trivial hruna8
      obtain ⟨f10, sta10, hf10, hs10, hpc10, hq10, hruna10⟩ := exec_emitStoreR0Abs (lt_ord_p1 (by decide)) hcSt11 f9 sta9 hpc9 trivial hruna9
      obtain ⟨f11, sta11, hf11, hs11, hpc11, hq11, hruna11⟩ :=
        exec_jmp (pc := pc + 33) (target := pc) (by clear * - hpcOrd; omega) (codeAt_head hcJmp) f10 sta10 hpc10 trivial hruna10
      have hm11 : sta11.mem = memWrite sta5.mem (Hop3ProdRam.t 11) (GoldilocksExt5.embed (Goldilocks.ofNat (2 ^ (k + 1)))) := by
        rw [hq11, hq10, hq9, hq8, hm7, hKeep5 _ (by decide) (by decide) (by decide), hT11]
        dsimp only [GoldilocksExt5.embed]
        rw [gl_mul_ofNat_eq, gl_add_ofNat_eq, Nat.add_zero, Nat.pow_succ, Nat.mul_comm]
      exact Or.inr ⟨f11, sta11, by clear * - hf0 hf1 hf2 hf3 hf4 hf5 hf6 hf7 hf8 hf9 hf10 hf11; omega,
        by clear * - hs0 hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8 hs9 hs10 hs11; omega, hpc11,
        ⟨k + 1, by omega, Or.inr (by simpa using hLt),
         by rw [hm11, memWrite_same],
         by rw [hm11, memWrite_ne (by decide), hKeep5 _ (by decide) (by decide) (by decide), hT12],
         by rw [hm11, memWrite_ne (by decide), hKeep5 _ (by decide) (by decide) (by decide), hSP],
         by rw [hm11, memWrite_ne (by decide), hKeep5 _ (by decide) (by decide) (by decide), hB2],
         by rw [hm11, memWrite_ne (by decide), hKeep5 _ (by decide) (by decide) (by decide), hC1],
         fun a ⟨hApp, h11⟩ => by rw [hm11, memWrite_ne h11, hKeep5 a (by unfold Ram.ARG0 StdRam.APP_BASE at *; omega)
           (by unfold Ram.ARG1 StdRam.APP_BASE at *; omega) (by unfold Ram.RET0 StdRam.APP_BASE at *; omega), hFr a ⟨hApp, h11⟩]⟩,
        fun _ h => h, hruna11⟩
  have hInv0 : QInv st0 := ⟨0, by decide, Or.inl rfl, hT11_0, hT12_0, hSP0, rfl, rfl, fun _ _ => rfl⟩
  exact execLeadsS_while (prog := prog) (pubIo := pubIo) (memSize := memSize) (tape := tape)
    (pcLoop := pc) (pcExit := pc + 34) QInv (fun _ s => QDone s) hStep fuel st0 hpc hInv0 hrun0

/-- Decoded Phase 1 per-circuit header fields (before reading nodes/zeros/lookups). -/
structure P1CircHeaderRes where
  mainW      : Nat
  prepW      : Nat
  prepH      : Nat
  prepIdxOpt : Option Nat
  prepLogH   : Nat
  rankedNext : Nat
  maxDeg     : Nat
  gsize      : Nat
  nodeLenRaw : Goldilocks
  lkpPrefRaw : Goldilocks

/-- Part 1 of `emitP1CircHeader` (`pc .. pc + 257`: `main_w`, `prep_w`, `prep_h`, `no_prep` / `has_prep`). -/
private theorem exec_emitP1CircHeader_part1 {pc ci ranked sp : Nat} {pcs : Hop3Phase1ParseSubPcs}
    {fri : FriParams}
    (hpcOrd : pc + 547 < Goldilocks.order)
    (hciLt : ci < Hop3ProdRam.maxCirc)
    (hspLo : Ram.CALL_STACK_BASE ≤ sp) (hspHi : sp + 1 < Ram.CALL_STACK_BASE + 32)
    (hSubs : Hop3Phase1ParseSubsCode prog pcs)
    (hcMw : CodeAt prog pc
      ([insReadWitScalar] ++ emitBeqImm 0 pcs.failPc ++ emitStoreR0Abs (Hop3ProdRam.t 7) ++
       emitAssertLeImm pcs.assertU32LtPc (Hop3ProdRam.t 7) Hop3ProdRam.maxWidth ++
       emitStoreCm Hop3ProdRam.circMeta (Hop3ProdRam.t 0) CmOff.MAIN_W (Hop3ProdRam.t 7)))
    (hcPw : CodeAt prog (pc + 37)
      ([insReadWitScalar] ++ emitStoreR0Abs (Hop3ProdRam.t 8) ++
       emitAssertLeImm pcs.assertU32LtPc (Hop3ProdRam.t 8) Hop3ProdRam.maxWidth ++
       emitStoreCm Hop3ProdRam.circMeta (Hop3ProdRam.t 0) CmOff.PREP_W (Hop3ProdRam.t 8)))
    (hcPh : CodeAt prog (pc + 70)
      ([insReadWitScalar] ++ emitStoreR0Abs (Hop3ProdRam.t 9) ++
       emitStoreCm Hop3ProdRam.circMeta (Hop3ProdRam.t 0) CmOff.PREP_H (Hop3ProdRam.t 9) ++
       emitLoadAbs (Hop3ProdRam.t 9) ++ emitBneImmSkip 0 (pc + 139) (pc + 96)))
    (hcNoP : CodeAt prog (pc + 96)
      (emitLoadAbs (Hop3ProdRam.t 8) ++ emitBneImmFail 0 pcs.failPc ++
       [insMoviNat 0xFFFF] ++ emitStoreR0Abs (Hop3ProdRam.t 10) ++
       emitStoreCm Hop3ProdRam.circMeta (Hop3ProdRam.t 0) CmOff.PREP_IDX (Hop3ProdRam.t 10) ++
       [insMoviNat 0] ++ emitStoreR0Abs (Hop3ProdRam.t 10) ++
       emitStoreCm Hop3ProdRam.circMeta (Hop3ProdRam.t 0) CmOff.PREP_LOG_H (Hop3ProdRam.t 10) ++
       [insJmp (pc + 257)]))
    (hcHasP : CodeAt prog (pc + 139)
      (emitLoadAbs (Hop3ProdRam.t 8) ++ emitBeqImm 0 pcs.failPc ++
       emitLoadAbs (Hop3ProdRam.t 9) ++ emitStoreR0Abs Ram.ARG0 ++ [insJal pcs.log2Pow2Pc] ++
       emitLoadAbs Ram.RET0 ++ emitStoreR0Abs (Hop3ProdRam.t 10) ++
       emitAssertLeImm pcs.assertU32LtPc (Hop3ProdRam.t 10) 32 ++
       emitAssertLeAddr pcs.assertU32LtPc Hop3ProdRam.pLfp (Hop3ProdRam.t 10) ++
       emitLoadAbs Hop3ProdRam.pLb ++ [insMovFromR0 2] ++ emitLoadAbs (Hop3ProdRam.t 10) ++
       [insAddR 2] ++ emitStoreR0Abs (Hop3ProdRam.t 11) ++
       emitAssertLeImm pcs.assertU32LtPc (Hop3ProdRam.t 11) 32 ++
       emitStoreCm Hop3ProdRam.circMeta (Hop3ProdRam.t 0) CmOff.PREP_LOG_H (Hop3ProdRam.t 10) ++
       emitStoreCm Hop3ProdRam.circMeta (Hop3ProdRam.t 0) CmOff.PREP_IDX (Hop3ProdRam.t 6) ++
       emitLoadAbs (Hop3ProdRam.t 6) ++ [insAddi 1] ++ emitStoreR0Abs (Hop3ProdRam.t 6))) :
    ExecLeadsP prog pubIo memSize tape pc (pc + 257)
      (fun st =>
        st.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        st.mem (Hop3ProdRam.t 0) = GoldilocksExt5.embed (Goldilocks.ofNat ci) ∧
        st.mem (Hop3ProdRam.t 6) = GoldilocksExt5.embed (Goldilocks.ofNat ranked) ∧
        Hop3FriRamInv st.mem fri)
      (fun st0 stP =>
        ∃ (mainW prepW prepH : Nat) (prepIdxOpt : Option Nat) (prepLogH rankedNext : Nat),
          1 ≤ mainW ∧ mainW ≤ Hop3ProdRam.maxWidth ∧ prepW ≤ Hop3ProdRam.maxWidth ∧
          ((prepH = 0 ∧ prepW = 0 ∧ prepIdxOpt = none ∧ prepLogH = 0 ∧ rankedNext = ranked ∧
            stP.mem (Hop3ProdRam.circMeta + 16 * ci + CmOff.PREP_IDX) = GoldilocksExt5.embed (Goldilocks.ofNat 0xFFFF) ∧
            stP.mem (Hop3ProdRam.circMeta + 16 * ci + CmOff.PREP_LOG_H) = GoldilocksExt5.embed (Goldilocks.ofNat 0)) ∨
           (1 ≤ prepW ∧ prepH = 2 ^ prepLogH ∧ fri.logFinalPolyLen ≤ prepLogH ∧
            prepLogH + fri.logBlowup ≤ 32 ∧ prepIdxOpt = some ranked ∧ rankedNext = ranked + 1 ∧
            stP.mem (Hop3ProdRam.circMeta + 16 * ci + CmOff.PREP_IDX) = GoldilocksExt5.embed (Goldilocks.ofNat ranked) ∧
            stP.mem (Hop3ProdRam.circMeta + 16 * ci + CmOff.PREP_LOG_H) = GoldilocksExt5.embed (Goldilocks.ofNat prepLogH))) ∧
          stP.mem (Hop3ProdRam.circMeta + 16 * ci + CmOff.MAIN_W) = GoldilocksExt5.embed (Goldilocks.ofNat mainW) ∧
          stP.mem (Hop3ProdRam.circMeta + 16 * ci + CmOff.PREP_W) = GoldilocksExt5.embed (Goldilocks.ofNat prepW) ∧
          stP.mem (Hop3ProdRam.circMeta + 16 * ci + CmOff.PREP_H) = GoldilocksExt5.embed (Goldilocks.ofNat prepH) ∧
          stP.mem (Hop3ProdRam.t 6) = GoldilocksExt5.embed (Goldilocks.ofNat rankedNext) ∧
          stP.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
          stP.mem Ram.B2_NEXT_H = st0.mem Ram.B2_NEXT_H ∧
          stP.mem Ram.CONST_ONE = st0.mem Ram.CONST_ONE ∧
          MemAgreeOn (fun a => StdRam.APP_BASE ≤ a ∧ a ≠ Hop3ProdRam.t 6 ∧ a ≠ Hop3ProdRam.t 7 ∧ a ≠ Hop3ProdRam.t 8 ∧
            a ≠ Hop3ProdRam.t 9 ∧ a ≠ Hop3ProdRam.t 10 ∧ a ≠ Hop3ProdRam.t 11 ∧
            ¬ (Hop3ProdRam.circMeta + 16 * ci ≤ a ∧ a < Hop3ProdRam.circMeta + 16 * ci + 16)) st0.mem stP.mem) := by
  intro fuel st0 hpc ⟨hSP0, hT00, hT60, hFri0⟩ hrun0
  have hCiToNat : ∀ (mem : Nat → GoldilocksExt5), mem (Hop3ProdRam.t 0) = GoldilocksExt5.embed (Goldilocks.ofNat ci) →
      (mem (Hop3ProdRam.t 0)).c0.toNat = ci := fun mem hm => by
    rw [hm]; exact gl_toNat_ofNat_of_lt (lt_ord_p1 (by unfold Hop3ProdRam.maxCirc at hciLt; omega))
  have hCmOrd : ∀ off < 16, 16 * ci + (Hop3ProdRam.circMeta + off) < Goldilocks.order := fun off hoff =>
    lt_ord_p1 (by unfold Hop3ProdRam.circMeta Hop3ProdRam.maxCirc at *; omega)
  have hCmAddr : ∀ off, 16 * ci + (Hop3ProdRam.circMeta + off) = Hop3ProdRam.circMeta + 16 * ci + off := fun _ => by omega
  have hCmOffNe : ∀ o1 o2, o1 ≠ o2 → Hop3ProdRam.circMeta + 16 * ci + o1 ≠ Hop3ProdRam.circMeta + 16 * ci + o2 :=
    fun _ _ _ => by omega
  have hCmNeT : ∀ off (_ : off < 16) (k : Nat) (_ : k < 20 := by decide),
      Hop3ProdRam.circMeta + 16 * ci + off ≠ Hop3ProdRam.t k := fun off _ k hk => by
    unfold Hop3ProdRam.circMeta Hop3ProdRam.t Hop3ProdRam.tBase; omega
  -- 1. `main_w` (`0..37`):
  have ⟨mw3, hcMwCm, lmw3⟩ := codeAt_peel_p1 hcMw (n := 37) (by simp only [List.length_append, List.length_cons, List.length_nil, emitStoreR0Abs_len, emitBeqImm_len, emitAssertLeImm_length, emitStoreCm_len_p1]) (nx := 25) (ny := 12) (emitStoreCm_len_p1 _ _ _ _)
  have ⟨mw2, hcMwLe, lmw2⟩ := codeAt_peel_p1 mw3 lmw3 (nx := 10) (ny := 15) (emitAssertLeImm_length _ _ _)
  have ⟨mw1, hcMwSt, lmw1⟩ := codeAt_peel_p1 mw2 lmw2 (nx := 5) (ny := 5) (emitStoreR0Abs_len _)
  have ⟨hcMwRd, hcMwBeq, _⟩ := codeAt_peel_p1 mw1 lmw1 (nx := 1) (ny := 4) (emitBeqImm_len _ _)
  obtain ⟨fm0, stm0, hfm0, hsm0, hpcm0, ⟨mwv, hqm0⟩, hrunm0⟩ := exec_readWitScalar_ex_p1 (codeAt_head hcMwRd) fuel st0 hpc trivial hrun0
  obtain ⟨fm1, stm1, hfm1, hsm1, hrunm1, hbrMw⟩ := exec_emitBeqImm_split (pc := pc + 1) (val := 0) (target := pcs.failPc) hSubs.failTrap.lt_order hcMwBeq hpcm0 hrunm0
  rcases hbrMw with ⟨_, hstm1⟩ | ⟨hmwNe0, hstm1⟩
  · exact absurd hrunm1 (hSubs.failTrap.never_accepts (by rw [hstm1]))
  obtain ⟨fm2, stm2, hfm2, hsm2, hpcm2, hqm2, hrunm2⟩ := exec_emitStoreR0Abs (lt_ord_p1 (by decide)) hcMwSt fm1 stm1 (by rw [hstm1]) trivial hrunm1
  have hmm2 : stm2.mem = memWrite st0.mem (Hop3ProdRam.t 7) (GoldilocksExt5.embed mwv) := by rw [hqm2, hstm1, hqm0]
  obtain ⟨fm3, stm3, hfm3, hsm3, hpcm3, ⟨hmwLe', hFrm3⟩, hrunm3⟩ :=
    exec_emitAssertLeImm hSubs.failTrap hSubs.assertOrd (by clear * - hpcOrd; omega) (lt_ord_p1 (by decide)) (by decide) hSubs.cAssertU32Lt hcMwLe fm2 stm2 hpcm2 trivial hrunm2
  set mainW := mwv.toNat
  have hmwLe : mainW ≤ Hop3ProdRam.maxWidth := by rw [hmm2, memWrite_same] at hmwLe'; exact hmwLe'
  have hmwPos : 1 ≤ mainW := by
    by_contra h0; have he0 : mainW = 0 := by omega
    rw [hqm0] at hmwNe0; exact hmwNe0 (by rw [← gl_ofNat_toNat mwv, show mwv.toNat = 0 from he0])
  have hT0m3 : stm3.mem (Hop3ProdRam.t 0) = GoldilocksExt5.embed (Goldilocks.ofNat ci) := by
    rw [hFrm3 _ ⟨by decide, by decide⟩, hmm2, memWrite_ne (by decide), hT00]
  obtain ⟨fm4, stm4, hfm4, hsm4, hpcm4, ⟨_, hmm4, _⟩, hrunm4⟩ :=
    exec_emitStoreCm (lt_ord_p1 (by decide)) (lt_ord_p1 (by decide)) hcMwCm fm3 stm3 hpcm3
      (by dsimp only; rw [hCiToNat _ hT0m3]; exact hCmOrd _ (by decide)) hrunm3
  have hmm4' : stm4.mem = memWrite stm3.mem (Hop3ProdRam.circMeta + 16 * ci + CmOff.MAIN_W) (GoldilocksExt5.embed (Goldilocks.ofNat mainW)) := by
    rw [hmm4, hCiToNat _ hT0m3, hCmAddr, hFrm3 _ ⟨by decide, by decide⟩, hmm2, memWrite_same, gl_ofNat_toNat]; rfl
  -- 2. `prep_w` (`37..70`):
  have ⟨pw2, hcPwCm, lpw2⟩ := codeAt_peel_p1 hcPw (n := 33) (by simp only [List.length_append, List.length_cons, List.length_nil, emitStoreR0Abs_len, emitAssertLeImm_length, emitStoreCm_len_p1]) (nx := 21) (ny := 12) (emitStoreCm_len_p1 _ _ _ _)
  have ⟨pw1, hcPwLe, lpw1⟩ := codeAt_peel_p1 pw2 lpw2 (nx := 6) (ny := 15) (emitAssertLeImm_length _ _ _)
  have ⟨hcPwRd, hcPwSt, _⟩ := codeAt_peel_p1 pw1 lpw1 (nx := 1) (ny := 5) (emitStoreR0Abs_len _)
  obtain ⟨fp0, stp0, hfp0, hsp0, hpcp0, ⟨pwv, hqp0⟩, hrunp0⟩ := exec_readWitScalar_ex_p1 (codeAt_head hcPwRd) fm4 stm4 hpcm4 trivial hrunm4
  obtain ⟨fp1, stp1, hfp1, hsp1, hpcp1, hqp1, hrunp1⟩ := exec_emitStoreR0Abs (lt_ord_p1 (by decide)) hcPwSt fp0 stp0 hpcp0 trivial hrunp0
  have hmp1 : stp1.mem = memWrite stm4.mem (Hop3ProdRam.t 8) (GoldilocksExt5.embed pwv) := by rw [hqp1, hqp0]
  obtain ⟨fp2, stp2, hfp2, hsp2, hpcp2, ⟨hpwLe', hFrp2⟩, hrunp2⟩ :=
    exec_emitAssertLeImm hSubs.failTrap hSubs.assertOrd (by clear * - hpcOrd; omega) (lt_ord_p1 (by decide)) (by decide) hSubs.cAssertU32Lt hcPwLe fp1 stp1 hpcp1 trivial hrunp1
  set prepW := pwv.toNat
  have hpwLe : prepW ≤ Hop3ProdRam.maxWidth := by rw [hmp1, memWrite_same] at hpwLe'; exact hpwLe'
  have hT0p2 : stp2.mem (Hop3ProdRam.t 0) = GoldilocksExt5.embed (Goldilocks.ofNat ci) := by
    rw [hFrp2 _ ⟨by decide, by decide⟩, hmp1, memWrite_ne (by decide), hmm4', memWrite_ne (hCmNeT _ (by decide) 0).symm, hT0m3]
  obtain ⟨fp3, stp3, hfp3, hsp3, hpcp3, ⟨_, hmp3, _⟩, hrunp3⟩ :=
    exec_emitStoreCm (lt_ord_p1 (by decide)) (lt_ord_p1 (by decide)) hcPwCm fp2 stp2 hpcp2
      (by dsimp only; rw [hCiToNat _ hT0p2]; exact hCmOrd _ (by decide)) hrunp2
  have hmp3' : stp3.mem = memWrite stp2.mem (Hop3ProdRam.circMeta + 16 * ci + CmOff.PREP_W) (GoldilocksExt5.embed (Goldilocks.ofNat prepW)) := by
    rw [hmp3, hCiToNat _ hT0p2, hCmAddr, hFrp2 _ ⟨by decide, by decide⟩, hmp1, memWrite_same, gl_ofNat_toNat]; rfl
  -- 3. `prep_h` read + dispatch (`70..96`):
  have ⟨ph3, hcPhBne, lph3⟩ := codeAt_peel_p1 hcPh (n := 26) (by simp only [List.length_append, List.length_cons, List.length_nil, emitLoadAbs_len, emitStoreR0Abs_len, emitBneImmSkip_len, emitStoreCm_len_p1]) (nx := 21) (ny := 5) (emitBneImmSkip_len _ _ _)
  have ⟨ph2, hcPhLd, lph2⟩ := codeAt_peel_p1 ph3 lph3 (nx := 18) (ny := 3) (emitLoadAbs_len _)
  have ⟨ph1, hcPhCm, lph1⟩ := codeAt_peel_p1 ph2 lph2 (nx := 6) (ny := 12) (emitStoreCm_len_p1 _ _ _ _)
  have ⟨hcPhRd, hcPhSt, _⟩ := codeAt_peel_p1 ph1 lph1 (nx := 1) (ny := 5) (emitStoreR0Abs_len _)
  obtain ⟨fh0, sth0, hfh0, hsh0, hpch0, ⟨phv, hqh0⟩, hrunh0⟩ := exec_readWitScalar_ex_p1 (codeAt_head hcPhRd) fp3 stp3 hpcp3 trivial hrunp3
  obtain ⟨fh1, sth1, hfh1, hsh1, hpch1, hqh1, hrunh1⟩ := exec_emitStoreR0Abs (lt_ord_p1 (by decide)) hcPhSt fh0 sth0 hpch0 trivial hrunh0
  have hmh1 : sth1.mem = memWrite stp3.mem (Hop3ProdRam.t 9) (GoldilocksExt5.embed phv) := by rw [hqh1, hqh0]
  have hT0h1 : sth1.mem (Hop3ProdRam.t 0) = GoldilocksExt5.embed (Goldilocks.ofNat ci) := by
    rw [hmh1, memWrite_ne (by decide), hmp3', memWrite_ne (hCmNeT _ (by decide) 0).symm, hT0p2]
  obtain ⟨fh2, sth2, hfh2, hsh2, hpch2, ⟨_, hmh2, _⟩, hrunh2⟩ :=
    exec_emitStoreCm (lt_ord_p1 (by decide)) (lt_ord_p1 (by decide)) hcPhCm fh1 sth1 hpch1
      (by dsimp only; rw [hCiToNat _ hT0h1]; exact hCmOrd _ (by decide)) hrunh1
  have hmh2' : sth2.mem = memWrite sth1.mem (Hop3ProdRam.circMeta + 16 * ci + CmOff.PREP_H) (GoldilocksExt5.embed phv) := by
    rw [hmh2, hCiToNat _ hT0h1, hCmAddr, hmh1, memWrite_same]; rfl
  obtain ⟨fh3, sth3, hfh3, hsh3, hpch3, hqh3, hrunh3⟩ := exec_emitLoadAbs (lt_ord_p1 (by decide)) hcPhLd fh2 sth2 hpch2 trivial hrunh2
  obtain ⟨fh4, sth4, hfh4, hsh4, hrunh4, hbrPh⟩ :=
    exec_emitBneImmSkip_split (pc := pc + 91) (val := 0) (target := pc + 139)
      (by clear * - hpcOrd; omega) (by clear * - hpcOrd; omega)
      (by simpa only [Nat.add_assoc] using hcPhBne) hpch3 hrunh3
  have hKeepH2 : ∀ a, StdRam.APP_BASE ≤ a → a ≠ Hop3ProdRam.t 7 → a ≠ Hop3ProdRam.t 8 → a ≠ Hop3ProdRam.t 9 →
      ¬ (Hop3ProdRam.circMeta + 16 * ci ≤ a ∧ a < Hop3ProdRam.circMeta + 16 * ci + 16) → sth2.mem a = st0.mem a :=
    fun a hApp h7 h8 h9 hcm => by
      rw [hmh2', memWrite_ne (fun h => hcm ⟨by omega, by unfold CmOff.PREP_H at *; omega⟩),
          hmh1, memWrite_ne h9, hmp3', memWrite_ne (fun h => hcm ⟨by omega, by unfold CmOff.PREP_W at *; omega⟩),
          hFrp2 a ⟨by unfold Ram.ARG0 StdRam.APP_BASE at *; omega, by unfold Ram.ARG1 StdRam.APP_BASE at *; omega⟩,
          hmp1, memWrite_ne h8, hmm4', memWrite_ne (fun h => hcm ⟨by omega, by unfold CmOff.MAIN_W at *; omega⟩),
          hFrm3 a ⟨by unfold Ram.ARG0 StdRam.APP_BASE at *; omega, by unfold Ram.ARG1 StdRam.APP_BASE at *; omega⟩,
          hmm2, memWrite_ne h7]
  have hT8h2 : sth2.mem (Hop3ProdRam.t 8) = GoldilocksExt5.embed (Goldilocks.ofNat prepW) := by
    rw [hmh2', memWrite_ne (hCmNeT _ (by decide) 8).symm, hmh1, memWrite_ne (by decide),
        hmp3', memWrite_ne (hCmNeT _ (by decide) 8).symm, hFrp2 _ ⟨by decide, by decide⟩, hmp1, memWrite_same, gl_ofNat_toNat]
  have hT9h2 : sth2.mem (Hop3ProdRam.t 9) = GoldilocksExt5.embed phv := by
    rw [hmh2', memWrite_ne (hCmNeT _ (by decide) 9).symm, hmh1, memWrite_same]
  have hSPh2 : sth2.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) := by
    rw [hmh2', memWrite_ne (by unfold Hop3ProdRam.circMeta Ram.SP; omega), hmh1, memWrite_ne (by decide),
        hmp3', memWrite_ne (by unfold Hop3ProdRam.circMeta Ram.SP; omega), hFrp2 _ ⟨by decide, by decide⟩,
        hmp1, memWrite_ne (by decide), hmm4', memWrite_ne (by unfold Hop3ProdRam.circMeta Ram.SP; omega),
        hFrm3 _ ⟨by decide, by decide⟩, hmm2, memWrite_ne (by decide), hSP0]
  have hB2h2 : sth2.mem Ram.B2_NEXT_H = st0.mem Ram.B2_NEXT_H := by
    rw [hmh2', memWrite_ne (by unfold Hop3ProdRam.circMeta Ram.B2_NEXT_H; omega), hmh1, memWrite_ne (by decide),
        hmp3', memWrite_ne (by unfold Hop3ProdRam.circMeta Ram.B2_NEXT_H; omega), hFrp2 _ ⟨by decide, by decide⟩,
        hmp1, memWrite_ne (by decide), hmm4', memWrite_ne (by unfold Hop3ProdRam.circMeta Ram.B2_NEXT_H; omega),
        hFrm3 _ ⟨by decide, by decide⟩, hmm2, memWrite_ne (by decide)]
  have hC1h2 : sth2.mem Ram.CONST_ONE = st0.mem Ram.CONST_ONE := by
    rw [hmh2', memWrite_ne (by unfold Hop3ProdRam.circMeta Ram.CONST_ONE; omega), hmh1, memWrite_ne (by decide),
        hmp3', memWrite_ne (by unfold Hop3ProdRam.circMeta Ram.CONST_ONE; omega), hFrp2 _ ⟨by decide, by decide⟩,
        hmp1, memWrite_ne (by decide), hmm4', memWrite_ne (by unfold Hop3ProdRam.circMeta Ram.CONST_ONE; omega),
        hFrm3 _ ⟨by decide, by decide⟩, hmm2, memWrite_ne (by decide)]
  have hCmMW : sth2.mem (Hop3ProdRam.circMeta + 16 * ci + CmOff.MAIN_W) = GoldilocksExt5.embed (Goldilocks.ofNat mainW) := by
    rw [hmh2', memWrite_ne (hCmOffNe _ _ (by decide)), hmh1, memWrite_ne (hCmNeT _ (by decide) 9),
        hmp3', memWrite_ne (hCmOffNe _ _ (by decide)), hFrp2 _ ⟨by unfold Hop3ProdRam.circMeta Ram.ARG0; omega, by unfold Hop3ProdRam.circMeta Ram.ARG1; omega⟩,
        hmp1, memWrite_ne (hCmNeT _ (by decide) 8), hmm4', memWrite_same]
  have hCmPW : sth2.mem (Hop3ProdRam.circMeta + 16 * ci + CmOff.PREP_W) = GoldilocksExt5.embed (Goldilocks.ofNat prepW) := by
    rw [hmh2', memWrite_ne (hCmOffNe _ _ (by decide)), hmh1, memWrite_ne (hCmNeT _ (by decide) 9), hmp3', memWrite_same]
  rcases hbrPh with ⟨hphEq0, hsth4⟩ | ⟨hphNe0, hsth4⟩
  · -- Branch `prep_h == 0` (`pc + 96 .. pc + 139`):
    rw [hqh3, hT9h2] at hphEq0
    have hphZero : phv = Goldilocks.ofNat 0 := hphEq0
    have hmh4 : sth4.mem = sth2.mem := by simp only [hsth4, hqh3]
    have ⟨n6, hcNpJmp, ln6⟩ := codeAt_peel_p1 hcNoP (n := 43) (by simp only [List.length_append, List.length_cons, List.length_nil, emitLoadAbs_len, emitStoreR0Abs_len, emitBneImmFail_len_p1, emitStoreCm_len_p1]) (nx := 42) (ny := 1) rfl
    have ⟨n5, hcNpCmLog, ln5⟩ := codeAt_peel_p1 n6 ln6 (nx := 30) (ny := 12) (emitStoreCm_len_p1 _ _ _ _)
    have ⟨n4, hcNpSt0, ln4⟩ := codeAt_peel_p1 n5 ln5 (nx := 25) (ny := 5) (emitStoreR0Abs_len _)
    have ⟨n3, hcNpM0, ln3⟩ := codeAt_peel_p1 n4 ln4 (nx := 24) (ny := 1) rfl
    have ⟨n2, hcNpCmIdx, ln2⟩ := codeAt_peel_p1 n3 ln3 (nx := 12) (ny := 12) (emitStoreCm_len_p1 _ _ _ _)
    have ⟨n1, hcNpStFF, ln1⟩ := codeAt_peel_p1 n2 ln2 (nx := 7) (ny := 5) (emitStoreR0Abs_len _)
    have ⟨n0, hcNpMFF, ln0⟩ := codeAt_peel_p1 n1 ln1 (nx := 6) (ny := 1) rfl
    have ⟨hcNpLd8, hcNpBne0, _⟩ := codeAt_peel_p1 n0 ln0 (nx := 3) (ny := 3) (emitBneImmFail_len_p1 _ _)
    clear n6 ln6 n5 ln5 n4 ln4 n3 ln3 n2 ln2 n1 ln1 n0 ln0
    obtain ⟨fn0, stn0, hfn0, hsn0, hpcn0, hqn0, hrunn0⟩ := exec_emitLoadAbs (lt_ord_p1 (by decide)) hcNpLd8 fh4 sth4 (by rw [hsth4]) trivial hrunh4
    obtain ⟨fn1, stn1, hfn1, hsn1, hpcn1, ⟨hpwEq0, hqn1⟩, hrunn1⟩ := exec_emitBneImmFail hSubs.failTrap hcNpBne0 fn0 stn0 hpcn0 trivial hrunn0
    have hpwZero : prepW = 0 := by
      rw [hqn0, hmh4, hT8h2] at hpwEq0
      exact gl_ofNat_inj_of_lt (lt_ord_p1 (by unfold Hop3ProdRam.maxWidth at hpwLe; omega)) (lt_ord_p1 (by decide)) hpwEq0
    obtain ⟨fn2, stn2, hfn2, hsn2, hpcn2, hqn2, hrunn2⟩ := exec_moviNat 0xFFFF (codeAt_head hcNpMFF) fn1 stn1 hpcn1 trivial hrunn1
    obtain ⟨fn3, stn3, hfn3, hsn3, hpcn3, hqn3, hrunn3⟩ := exec_emitStoreR0Abs (lt_ord_p1 (by decide)) hcNpStFF fn2 stn2 hpcn2 trivial hrunn2
    have hmn3 : stn3.mem = memWrite sth2.mem (Hop3ProdRam.t 10) (GoldilocksExt5.embed (Goldilocks.ofNat 0xFFFF)) := by
      rw [hqn3, hqn2, hqn1, hqn0, hmh4]
    have hT0n3 : stn3.mem (Hop3ProdRam.t 0) = GoldilocksExt5.embed (Goldilocks.ofNat ci) := by
      rw [hmn3, memWrite_ne (by decide), hKeepH2 _ (by decide) (by decide) (by decide) (by decide) (by unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.circMeta; omega), hT00]
    obtain ⟨fn4, stn4, hfn4, hsn4, hpcn4, ⟨_, hmn4, _⟩, hrunn4⟩ :=
      exec_emitStoreCm (lt_ord_p1 (by decide)) (lt_ord_p1 (by decide)) hcNpCmIdx fn3 stn3 hpcn3
        (by dsimp only; rw [hCiToNat _ hT0n3]; exact hCmOrd _ (by decide)) hrunn3
    have hmn4' : stn4.mem = memWrite stn3.mem (Hop3ProdRam.circMeta + 16 * ci + CmOff.PREP_IDX) (GoldilocksExt5.embed (Goldilocks.ofNat 0xFFFF)) := by
      rw [hmn4, hCiToNat _ hT0n3, hCmAddr, hmn3, memWrite_same]; rfl
    obtain ⟨fn5, stn5, hfn5, hsn5, hpcn5, hqn5, hrunn5⟩ := exec_moviNat 0 (codeAt_head hcNpM0) fn4 stn4 hpcn4 trivial hrunn4
    obtain ⟨fn6, stn6, hfn6, hsn6, hpcn6, hqn6, hrunn6⟩ := exec_emitStoreR0Abs (lt_ord_p1 (by decide)) hcNpSt0 fn5 stn5 hpcn5 trivial hrunn5
    have hmn6 : stn6.mem = memWrite stn4.mem (Hop3ProdRam.t 10) (GoldilocksExt5.embed (Goldilocks.ofNat 0)) := by rw [hqn6, hqn5]
    have hT0n6 : stn6.mem (Hop3ProdRam.t 0) = GoldilocksExt5.embed (Goldilocks.ofNat ci) := by
      rw [hmn6, memWrite_ne (by decide), hmn4', memWrite_ne (hCmNeT _ (by decide) 0).symm, hT0n3]
    obtain ⟨fn7, stn7, hfn7, hsn7, hpcn7, ⟨_, hmn7, _⟩, hrunn7⟩ :=
      exec_emitStoreCm (lt_ord_p1 (by decide)) (lt_ord_p1 (by decide)) hcNpCmLog fn6 stn6 hpcn6
        (by dsimp only; rw [hCiToNat _ hT0n6]; exact hCmOrd _ (by decide)) hrunn6
    have hmn7' : stn7.mem = memWrite stn6.mem (Hop3ProdRam.circMeta + 16 * ci + CmOff.PREP_LOG_H) (GoldilocksExt5.embed (Goldilocks.ofNat 0)) := by
      rw [hmn7, hCiToNat _ hT0n6, hCmAddr, hmn6, memWrite_same]; rfl
    obtain ⟨fn8, stn8, hfn8, hsn8, hpcn8, hqn8, hrunn8⟩ :=
      exec_jmp (pc := pc + 138) (target := pc + 257) (by clear * - hpcOrd; omega) (codeAt_head hcNpJmp) fn7 stn7 hpcn7 trivial hrunn7
    have hKeepN8 : ∀ a, a ≠ Hop3ProdRam.t 10 → a ≠ Hop3ProdRam.circMeta + 16 * ci + CmOff.PREP_IDX →
        a ≠ Hop3ProdRam.circMeta + 16 * ci + CmOff.PREP_LOG_H → stn8.mem a = sth2.mem a := fun a h10 hi hl => by
      rw [hqn8, hmn7', memWrite_ne hl, hmn6, memWrite_ne h10, hmn4', memWrite_ne hi, hmn3, memWrite_ne h10]
    exact ⟨fn8, stn8,
      by clear * - hfm0 hfm1 hfm2 hfm3 hfm4 hfp0 hfp1 hfp2 hfp3 hfh0 hfh1 hfh2 hfh3 hfh4 hfn0 hfn1 hfn2 hfn3 hfn4 hfn5 hfn6 hfn7 hfn8; omega,
      by clear * - hsm0 hsm1 hsm2 hsm3 hsm4 hsp0 hsp1 hsp2 hsp3 hsh0 hsh1 hsh2 hsh3 hsh4 hsn0 hsn1 hsn2 hsn3 hsn4 hsn5 hsn6 hsn7 hsn8; omega,
      hpcn8,
      ⟨mainW, prepW, 0, none, 0, ranked, hmwPos, hmwLe, hpwLe,
       Or.inl ⟨rfl, hpwZero, rfl, rfl, rfl,
         by rw [hqn8, hmn7', memWrite_ne (hCmOffNe _ _ (by decide)), hmn6, memWrite_ne (hCmNeT _ (by decide) 10), hmn4', memWrite_same],
         by rw [hqn8, hmn7', memWrite_same]⟩,
       by rw [hKeepN8 _ (hCmNeT _ (by decide) 10) (hCmOffNe _ _ (by decide)) (hCmOffNe _ _ (by decide)), hCmMW],
       by rw [hKeepN8 _ (hCmNeT _ (by decide) 10) (hCmOffNe _ _ (by decide)) (hCmOffNe _ _ (by decide)), hCmPW],
       by rw [hKeepN8 _ (hCmNeT _ (by decide) 10) (hCmOffNe _ _ (by decide)) (hCmOffNe _ _ (by decide)), hmh2', memWrite_same, hphZero],
       by rw [hKeepN8 _ (by decide) (hCmNeT _ (by decide) 6).symm (hCmNeT _ (by decide) 6).symm,
              hKeepH2 _ (by decide) (by decide) (by decide) (by decide) (by unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.circMeta; omega), hT60],
       by rw [hKeepN8 _ (by decide) (by unfold Hop3ProdRam.circMeta Ram.SP; omega) (by unfold Hop3ProdRam.circMeta Ram.SP; omega), hSPh2],
       by rw [hKeepN8 _ (by decide) (by unfold Hop3ProdRam.circMeta Ram.B2_NEXT_H; omega) (by unfold Hop3ProdRam.circMeta Ram.B2_NEXT_H; omega), hB2h2],
       by rw [hKeepN8 _ (by decide) (by unfold Hop3ProdRam.circMeta Ram.CONST_ONE; omega) (by unfold Hop3ProdRam.circMeta Ram.CONST_ONE; omega), hC1h2],
       fun a ⟨hApp, _, h7, h8, h9, h10, _, hcm⟩ => by
         rw [hKeepN8 a h10 (fun h => hcm ⟨by omega, by unfold CmOff.PREP_IDX at *; omega⟩)
               (fun h => hcm ⟨by omega, by unfold CmOff.PREP_LOG_H at *; omega⟩),
             hKeepH2 a hApp h7 h8 h9 hcm]⟩, hrunn8⟩
  · -- Branch `prep_h ≠ 0` (`pc + 139 .. pc + 257`):
    have hmh4 : sth4.mem = sth2.mem := by simp only [hsth4, hqh3]
    have ⟨b14, hcHpSt6, lb14⟩ := codeAt_peel_p1 hcHasP (n := 118) (by simp only [List.length_append, List.length_cons, List.length_nil, emitLoadAbs_len, emitStoreR0Abs_len, emitBeqImm_len, emitAssertLeImm_length, emitAssertLeAddr_length, emitStoreCm_len_p1]) (nx := 113) (ny := 5) (emitStoreR0Abs_len _)
    have ⟨b13, hcHpAdd6, lb13⟩ := codeAt_peel_p1 b14 lb14 (nx := 112) (ny := 1) rfl
    have ⟨b12, hcHpLd6, lb12⟩ := codeAt_peel_p1 b13 lb13 (nx := 109) (ny := 3) (emitLoadAbs_len _)
    have ⟨b11, hcHpCmIdx, lb11⟩ := codeAt_peel_p1 b12 lb12 (nx := 97) (ny := 12) (emitStoreCm_len_p1 _ _ _ _)
    have ⟨b10, hcHpCmLog, lb10⟩ := codeAt_peel_p1 b11 lb11 (nx := 85) (ny := 12) (emitStoreCm_len_p1 _ _ _ _)
    have ⟨b9, hcHpLeLb, lb9⟩ := codeAt_peel_p1 b10 lb10 (nx := 70) (ny := 15) (emitAssertLeImm_length _ _ _)
    have ⟨b8, hcHpSt11, lb8⟩ := codeAt_peel_p1 b9 lb9 (nx := 65) (ny := 5) (emitStoreR0Abs_len _)
    have ⟨b7, hcHpAddLb, lb7⟩ := codeAt_peel_p1 b8 lb8 (nx := 64) (ny := 1) rfl
    have ⟨b6, hcHpLd10, lb6⟩ := codeAt_peel_p1 b7 lb7 (nx := 61) (ny := 3) (emitLoadAbs_len _)
    have ⟨b5, hcHpMv2, lb5⟩ := codeAt_peel_p1 b6 lb6 (nx := 60) (ny := 1) rfl
    have ⟨b4, hcHpLdLb, lb4⟩ := codeAt_peel_p1 b5 lb5 (nx := 57) (ny := 3) (emitLoadAbs_len _)
    have ⟨b3, hcHpLeLfp, lb3⟩ := codeAt_peel_p1 b4 lb4 (nx := 39) (ny := 18) (emitAssertLeAddr_length _ _ _)
    have ⟨b2, hcHpLe32, lb2⟩ := codeAt_peel_p1 b3 lb3 (nx := 24) (ny := 15) (emitAssertLeImm_length _ _ _)
    have ⟨b1, hcHpSt10, lb1⟩ := codeAt_peel_p1 b2 lb2 (nx := 19) (ny := 5) (emitStoreR0Abs_len _)
    have ⟨b0c, hcHpLdRet, lb0c⟩ := codeAt_peel_p1 b1 lb1 (nx := 16) (ny := 3) (emitLoadAbs_len _)
    have ⟨b0b, hcHpJal, lb0b⟩ := codeAt_peel_p1 b0c lb0c (nx := 15) (ny := 1) rfl
    have ⟨b0a, hcHpStA0, lb0a⟩ := codeAt_peel_p1 b0b lb0b (nx := 10) (ny := 5) (emitStoreR0Abs_len _)
    have ⟨b00, hcHpLd9, lb00⟩ := codeAt_peel_p1 b0a lb0a (nx := 7) (ny := 3) (emitLoadAbs_len _)
    have ⟨hcHpLd8, hcHpBeq0, _⟩ := codeAt_peel_p1 b00 lb00 (nx := 3) (ny := 4) (emitBeqImm_len _ _)
    clear b14 lb14 b13 lb13 b12 lb12 b11 lb11 b10 lb10 b9 lb9 b8 lb8 b7 lb7 b6 lb6 b5 lb5 b4 lb4 b3 lb3 b2 lb2 b1 lb1 b0c lb0c b0b lb0b b0a lb0a b00 lb00
    obtain ⟨fa0, sta0, hfa0, hsa0, hpca0, hqa0, hruna0⟩ := exec_emitLoadAbs (lt_ord_p1 (by decide)) hcHpLd8 fh4 sth4 (by rw [hsth4]) trivial hrunh4
    obtain ⟨fa1, sta1, hfa1, hsa1, hruna1, hbrPw⟩ := exec_emitBeqImm_split (pc := pc + 142) (val := 0) (target := pcs.failPc) hSubs.failTrap.lt_order hcHpBeq0 hpca0 hruna0
    rcases hbrPw with ⟨_, hsta1⟩ | ⟨hpwNe0, hsta1⟩
    · exact absurd hruna1 (hSubs.failTrap.never_accepts (by rw [hsta1]))
    have hpwPos : 1 ≤ prepW := by
      rw [hqa0, hmh4, hT8h2] at hpwNe0
      by_contra h0; have he0 : prepW = 0 := by omega
      exact hpwNe0 (congrArg Goldilocks.ofNat he0)
    have hma1 : sta1.mem = sth2.mem := by rw [hsta1, hqa0, hmh4]
    obtain ⟨fa2, sta2, hfa2, hsa2, hpca2, hqa2, hruna2⟩ := exec_emitLoadAbs (lt_ord_p1 (by decide)) hcHpLd9 fa1 sta1 (by rw [hsta1]) trivial hruna1
    obtain ⟨fa3, sta3, hfa3, hsa3, hpca3, hqa3, hruna3⟩ := exec_emitStoreR0Abs (lt_ord_p1 (by decide)) hcHpStA0 fa2 sta2 hpca2 trivial hruna2
    obtain ⟨fa4, sta4, hfa4, hsa4, hpca4, hqa4, hruna4⟩ :=
      exec_jal (pc := pc + 154) (target := pcs.log2Pow2Pc) (by clear * - hSubs; have := hSubs.log2Ord; omega) (codeAt_head hcHpJal) fa3 sta3 hpca3 trivial hruna3
    have hma4 : sta4.r3 = Goldilocks.ofNat (pc + 155) ∧ sta4.mem = memWrite sth2.mem Ram.ARG0 (GoldilocksExt5.embed phv) := by
      rw [hqa4, hqa3, hqa2, hma1, hT9h2]; exact ⟨rfl, rfl⟩
    obtain ⟨fa5, sta5, hfa5, hsa5, hpca5, ⟨pLogH, _, hPhPow, hRet5, hSPa5, hFra5⟩, hruna5⟩ :=
      exec_subH3Log2Pow2 hSubs.failTrap (by clear * - hpcOrd; omega) hSubs.log2Ord hSubs.cLog2Pow2 fa4 sta4 hpca4
        ⟨hma4.1, sp, by rw [hma4.2, memWrite_ne (by decide), hSPh2], hspLo, hspHi⟩ hruna4
    have hPhEqPow : phv = Goldilocks.ofNat (2 ^ pLogH) := by
      rw [hma4.2, memWrite_same] at hPhPow; dsimp only [GoldilocksExt5.embed] at hPhPow
      rw [← gl_ofNat_toNat phv, hPhPow]
    obtain ⟨fa6, sta6, hfa6, hsa6, hpca6, hqa6, hruna6⟩ := exec_emitLoadAbs (lt_ord_p1 (by decide)) hcHpLdRet fa5 sta5 hpca5 trivial hruna5
    obtain ⟨fa7, sta7, hfa7, hsa7, hpca7, hqa7, hruna7⟩ := exec_emitStoreR0Abs (lt_ord_p1 (by decide)) hcHpSt10 fa6 sta6 hpca6 trivial hruna6
    have hma7 : sta7.mem = memWrite sta5.mem (Hop3ProdRam.t 10) (GoldilocksExt5.embed (Goldilocks.ofNat pLogH)) := by
      rw [hqa7, hqa6, hRet5]; rfl
    obtain ⟨fa8, sta8, hfa8, hsa8, hpca8, ⟨hpLogLe32', hFra8⟩, hruna8⟩ :=
      exec_emitAssertLeImm hSubs.failTrap hSubs.assertOrd (by clear * - hpcOrd; omega) (lt_ord_p1 (by decide)) (by decide) hSubs.cAssertU32Lt hcHpLe32 fa7 sta7 hpca7 trivial hruna7
    have hpLogLe32 : pLogH ≤ 32 := by
      rw [hma7, memWrite_same] at hpLogLe32'; dsimp only [GoldilocksExt5.embed] at hpLogLe32'
      rwa [gl_toNat_ofNat_of_lt (lt_ord_p1 (by omega))] at hpLogLe32'
    have hT10_8 : sta8.mem (Hop3ProdRam.t 10) = GoldilocksExt5.embed (Goldilocks.ofNat pLogH) := by
      rw [hFra8 _ ⟨by decide, by decide⟩, hma7, memWrite_same]
    obtain ⟨hFLb, hFLfp, _, _, _, _, _, _, _, hFLbLe, hFLfpLe, _⟩ := hFri0
    have hKeep5to8 : ∀ a, StdRam.APP_BASE ≤ a → a ≠ Hop3ProdRam.t 10 → sta8.mem a = sth2.mem a := fun a hApp h10 => by
      rw [hFra8 a ⟨by unfold Ram.ARG0 StdRam.APP_BASE at *; omega, by unfold Ram.ARG1 StdRam.APP_BASE at *; omega⟩,
          hma7, memWrite_ne h10,
          hFra5 a ⟨by unfold Ram.SP StdRam.APP_BASE at *; omega, by unfold Ram.CALL_STACK_BASE StdRam.APP_BASE at *; omega,
            by unfold StdRam.S0 StdRam.APP_BASE at *; omega, by unfold Ram.RET0 StdRam.APP_BASE at *; omega⟩,
          hma4.2, memWrite_ne (by unfold Ram.ARG0 StdRam.APP_BASE at *; omega)]
    obtain ⟨fa9, sta9, hfa9, hsa9, hpca9, ⟨hlfpLe', hFra9⟩, hruna9⟩ :=
      exec_emitAssertLeAddr hSubs.failTrap hSubs.assertOrd (by clear * - hpcOrd; omega) (lt_ord_p1 (by decide)) (lt_ord_p1 (by decide)) (by decide) hSubs.cAssertU32Lt hcHpLeLfp fa8 sta8 hpca8
        (by show (sta8.mem (Hop3ProdRam.t 10)).c0.toNat + 1 < 2 ^ 32
            rw [hT10_8]; dsimp only [GoldilocksExt5.embed]; rw [gl_toNat_ofNat_of_lt (lt_ord_p1 (by omega))]; omega) hruna8
    have hlfpLe : fri.logFinalPolyLen ≤ pLogH := by
      rw [hKeep5to8 Hop3ProdRam.pLfp (by decide) (by decide), hKeepH2 _ (by decide) (by decide) (by decide) (by decide) (by unfold Hop3ProdRam.pLfp Hop3ProdRam.circMeta; omega), hFLfp, hT10_8] at hlfpLe'
      dsimp only [GoldilocksExt5.embed] at hlfpLe'
      rwa [gl_toNat_ofNat_of_lt (lt_ord_p1 (by omega)), gl_toNat_ofNat_of_lt (lt_ord_p1 (by omega))] at hlfpLe'
    have hLb9 : sta9.mem Hop3ProdRam.pLb = GoldilocksExt5.embed (Goldilocks.ofNat fri.logBlowup) := by
      rw [hFra9 _ ⟨by decide, by decide⟩, hKeep5to8 _ (by decide) (by decide),
          hKeepH2 _ (by decide) (by decide) (by decide) (by decide) (by unfold Hop3ProdRam.pLb Hop3ProdRam.circMeta; omega), hFLb]
    have hT10_9 : sta9.mem (Hop3ProdRam.t 10) = GoldilocksExt5.embed (Goldilocks.ofNat pLogH) := by
      rw [hFra9 _ ⟨by decide, by decide⟩, hT10_8]
    obtain ⟨fb0, stb0, hfb0, hsb0, hpcb0, hqb0, hrunb0⟩ := exec_emitLoadAbs (lt_ord_p1 (by decide)) hcHpLdLb fa9 sta9 hpca9 trivial hruna9
    obtain ⟨fb1, stb1, hfb1, hsb1, hpcb1, hqb1, hrunb1⟩ := exec_movFromR0 2 (by decide) (codeAt_head hcHpMv2) fb0 stb0 hpcb0 trivial hrunb0
    obtain ⟨fb2, stb2, hfb2, hsb2, hpcb2, hqb2, hrunb2⟩ := exec_emitLoadAbs (lt_ord_p1 (by decide)) hcHpLd10 fb1 stb1 hpcb1 trivial hrunb1
    obtain ⟨fb3, stb3, hfb3, hsb3, hpcb3, hqb3, hrunb3⟩ := exec_addR 2 (by decide) (codeAt_head hcHpAddLb) fb2 stb2 hpcb2 trivial hrunb2
    obtain ⟨fb4, stb4, hfb4, hsb4, hpcb4, hqb4, hrunb4⟩ := exec_emitStoreR0Abs (lt_ord_p1 (by decide)) hcHpSt11 fb3 stb3 hpcb3 trivial hrunb3
    have hmb4 : stb4.mem = memWrite sta9.mem (Hop3ProdRam.t 11) (GoldilocksExt5.embed (Goldilocks.ofNat (pLogH + fri.logBlowup))) := by
      rw [hqb4, hqb3, hqb2, hqb1, hqb0]; simp [VmState.setReg, VmState.getReg, hLb9, hT10_9, GoldilocksExt5.embed, gl_add_ofNat_eq]
    obtain ⟨fb5, stb5, hfb5, hsb5, hpcb5, ⟨hplbLe32', hFrb5⟩, hrunb5⟩ :=
      exec_emitAssertLeImm hSubs.failTrap hSubs.assertOrd (by clear * - hpcOrd; omega) (lt_ord_p1 (by decide)) (by decide) hSubs.cAssertU32Lt hcHpLeLb fb4 stb4 hpcb4 trivial hrunb4
    have hplbLe32 : pLogH + fri.logBlowup ≤ 32 := by
      rw [hmb4, memWrite_same] at hplbLe32'; dsimp only [GoldilocksExt5.embed] at hplbLe32'
      rwa [gl_toNat_ofNat_of_lt (lt_ord_p1 (by omega))] at hplbLe32'
    have hKeepH2b5 : ∀ a, StdRam.APP_BASE ≤ a → a ≠ Hop3ProdRam.t 10 → a ≠ Hop3ProdRam.t 11 → stb5.mem a = sth2.mem a := fun a hApp h10 h11 => by
      rw [hFrb5 a ⟨by unfold Ram.ARG0 StdRam.APP_BASE at *; omega, by unfold Ram.ARG1 StdRam.APP_BASE at *; omega⟩,
          hmb4, memWrite_ne h11, hFra9 a ⟨by unfold Ram.ARG0 StdRam.APP_BASE at *; omega, by unfold Ram.ARG1 StdRam.APP_BASE at *; omega⟩,
          hKeep5to8 a hApp h10]
    have hT0b5 : stb5.mem (Hop3ProdRam.t 0) = GoldilocksExt5.embed (Goldilocks.ofNat ci) := by
      rw [hKeepH2b5 _ (by decide) (by decide) (by decide), hKeepH2 _ (by decide) (by decide) (by decide) (by decide) (by unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.circMeta; omega), hT00]
    obtain ⟨fb6, stb6, hfb6, hsb6, hpcb6, ⟨_, hmb6, _⟩, hrunb6⟩ :=
      exec_emitStoreCm (lt_ord_p1 (by decide)) (lt_ord_p1 (by decide)) hcHpCmLog fb5 stb5 hpcb5
        (by dsimp only; rw [hCiToNat _ hT0b5]; exact hCmOrd _ (by decide)) hrunb5
    have hmb6' : stb6.mem = memWrite stb5.mem (Hop3ProdRam.circMeta + 16 * ci + CmOff.PREP_LOG_H) (GoldilocksExt5.embed (Goldilocks.ofNat pLogH)) := by
      rw [hmb6, hCiToNat _ hT0b5, hCmAddr, hFrb5 _ ⟨by decide, by decide⟩, hmb4, memWrite_ne (by decide), hT10_9]; rfl
    have hT0b6 : stb6.mem (Hop3ProdRam.t 0) = GoldilocksExt5.embed (Goldilocks.ofNat ci) := by
      rw [hmb6', memWrite_ne (hCmNeT _ (by decide) 0).symm, hT0b5]
    have hT6b6 : stb6.mem (Hop3ProdRam.t 6) = GoldilocksExt5.embed (Goldilocks.ofNat ranked) := by
      rw [hmb6', memWrite_ne (hCmNeT _ (by decide) 6).symm, hKeepH2b5 _ (by decide) (by decide) (by decide),
          hKeepH2 _ (by decide) (by decide) (by decide) (by decide) (by unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.circMeta; omega), hT60]
    obtain ⟨fb7, stb7, hfb7, hsb7, hpcb7, ⟨_, hmb7, _⟩, hrunb7⟩ :=
      exec_emitStoreCm (lt_ord_p1 (by decide)) (lt_ord_p1 (by decide)) hcHpCmIdx fb6 stb6 hpcb6
        (by dsimp only; rw [hCiToNat _ hT0b6]; exact hCmOrd _ (by decide)) hrunb6
    have hmb7' : stb7.mem = memWrite stb6.mem (Hop3ProdRam.circMeta + 16 * ci + CmOff.PREP_IDX) (GoldilocksExt5.embed (Goldilocks.ofNat ranked)) := by
      rw [hmb7, hCiToNat _ hT0b6, hCmAddr, hT6b6]; rfl
    obtain ⟨fb8, stb8, hfb8, hsb8, hpcb8, hqb8, hrunb8⟩ := exec_emitLoadAbs (lt_ord_p1 (by decide)) hcHpLd6 fb7 stb7 hpcb7 trivial hrunb7
    obtain ⟨fb9, stb9, hfb9, hsb9, hpcb9, hqb9, hrunb9⟩ := exec_addi 1 (codeAt_head hcHpAdd6) fb8 stb8 hpcb8 trivial hrunb8
    obtain ⟨fb10, stb10, hfb10, hsb10, hpcb10, hqb10, hrunb10⟩ := exec_emitStoreR0Abs (lt_ord_p1 (by decide)) hcHpSt6 fb9 stb9 hpcb9 trivial hrunb9
    have hmb10 : stb10.mem = memWrite stb7.mem (Hop3ProdRam.t 6) (GoldilocksExt5.embed (Goldilocks.ofNat (ranked + 1))) := by
      rw [hqb10, hqb9, hqb8, hmb7', memWrite_ne (hCmNeT _ (by decide) 6).symm, hT6b6]
      simp [GoldilocksExt5.embed, gl_add_ofNat_eq]
    exact ⟨fb10, stb10,
      by clear * - hfm0 hfm1 hfm2 hfm3 hfm4 hfp0 hfp1 hfp2 hfp3 hfh0 hfh1 hfh2 hfh3 hfh4 hfa0 hfa1 hfa2 hfa3 hfa4 hfa5 hfa6 hfa7 hfa8 hfa9 hfb0 hfb1 hfb2 hfb3 hfb4 hfb5 hfb6 hfb7 hfb8 hfb9 hfb10; omega,
      by clear * - hsm0 hsm1 hsm2 hsm3 hsm4 hsp0 hsp1 hsp2 hsp3 hsh0 hsh1 hsh2 hsh3 hsh4 hsa0 hsa1 hsa2 hsa3 hsa4 hsa5 hsa6 hsa7 hsa8 hsa9 hsb0 hsb1 hsb2 hsb3 hsb4 hsb5 hsb6 hsb7 hsb8 hsb9 hsb10; omega,
      hpcb10,
      ⟨mainW, prepW, 2 ^ pLogH, some ranked, pLogH, ranked + 1, hmwPos, hmwLe, hpwLe,
       Or.inr ⟨hpwPos, rfl, hlfpLe, hplbLe32, rfl, rfl,
         by rw [hmb10, memWrite_ne (hCmNeT _ (by decide) 6), hmb7', memWrite_same],
         by rw [hmb10, memWrite_ne (hCmNeT _ (by decide) 6), hmb7', memWrite_ne (hCmOffNe _ _ (by decide)), hmb6', memWrite_same]⟩,
       by rw [hmb10, memWrite_ne (hCmNeT _ (by decide) 6), hmb7', memWrite_ne (hCmOffNe _ _ (by decide)), hmb6', memWrite_ne (hCmOffNe _ _ (by decide)),
              hKeepH2b5 _ (by unfold StdRam.APP_BASE Hop3ProdRam.circMeta; omega) (hCmNeT _ (by decide) 10) (hCmNeT _ (by decide) 11), hCmMW],
       by rw [hmb10, memWrite_ne (hCmNeT _ (by decide) 6), hmb7', memWrite_ne (hCmOffNe _ _ (by decide)), hmb6', memWrite_ne (hCmOffNe _ _ (by decide)),
              hKeepH2b5 _ (by unfold StdRam.APP_BASE Hop3ProdRam.circMeta; omega) (hCmNeT _ (by decide) 10) (hCmNeT _ (by decide) 11), hCmPW],
       by rw [hmb10, memWrite_ne (hCmNeT _ (by decide) 6), hmb7', memWrite_ne (hCmOffNe _ _ (by decide)), hmb6', memWrite_ne (hCmOffNe _ _ (by decide)),
              hKeepH2b5 _ (by unfold StdRam.APP_BASE Hop3ProdRam.circMeta; omega) (hCmNeT _ (by decide) 10) (hCmNeT _ (by decide) 11), hmh2', memWrite_same, hPhEqPow],
       by rw [hmb10, memWrite_same],
       by rw [hmb10, memWrite_ne (by decide), hmb7', memWrite_ne (by unfold Hop3ProdRam.circMeta Ram.SP; omega),
              hmb6', memWrite_ne (by unfold Hop3ProdRam.circMeta Ram.SP; omega),
              hFrb5 _ ⟨by decide, by decide⟩, hmb4, memWrite_ne (by decide), hFra9 _ ⟨by decide, by decide⟩,
              hFra8 _ ⟨by decide, by decide⟩, hma7, memWrite_ne (by decide), hSPa5, hma4.2, memWrite_ne (by decide), hSPh2],
       by rw [hmb10, memWrite_ne (by decide), hmb7', memWrite_ne (by unfold Hop3ProdRam.circMeta Ram.B2_NEXT_H; omega),
              hmb6', memWrite_ne (by unfold Hop3ProdRam.circMeta Ram.B2_NEXT_H; omega),
              hFrb5 _ ⟨by decide, by decide⟩, hmb4, memWrite_ne (by decide), hFra9 _ ⟨by decide, by decide⟩,
              hFra8 _ ⟨by decide, by decide⟩, hma7, memWrite_ne (by decide),
              hFra5 _ ⟨by decide, by unfold Ram.B2_NEXT_H Ram.CALL_STACK_BASE; omega, by decide, by decide⟩,
              hma4.2, memWrite_ne (by decide), hB2h2],
       by rw [hmb10, memWrite_ne (by decide), hmb7', memWrite_ne (by unfold Hop3ProdRam.circMeta Ram.CONST_ONE; omega),
              hmb6', memWrite_ne (by unfold Hop3ProdRam.circMeta Ram.CONST_ONE; omega),
              hFrb5 _ ⟨by decide, by decide⟩, hmb4, memWrite_ne (by decide), hFra9 _ ⟨by decide, by decide⟩,
              hFra8 _ ⟨by decide, by decide⟩, hma7, memWrite_ne (by decide),
              hFra5 _ ⟨by decide, by unfold Ram.CONST_ONE Ram.CALL_STACK_BASE; omega, by decide, by decide⟩,
              hma4.2, memWrite_ne (by decide), hC1h2],
       fun a ⟨hApp, h6, h7, h8, h9, h10, h11, hcm⟩ => by
         rw [hmb10, memWrite_ne h6,
             hmb7', memWrite_ne (fun h => hcm ⟨by omega, by unfold CmOff.PREP_IDX at *; omega⟩),
             hmb6', memWrite_ne (fun h => hcm ⟨by omega, by unfold CmOff.PREP_LOG_H at *; omega⟩),
             hKeepH2b5 a hApp h10 h11, hKeepH2 a hApp h7 h8 h9 hcm]⟩, hrunb10⟩

/-- Part 2 of `emitP1CircHeader` (`pc + 257 .. pc + 547`: `max_deg`, `qd_loop`, `qd_done`, `lkp_gsize`, `node_off/len/lkp_pref`). -/
private theorem exec_emitP1CircHeader_part2 {pc ci nodeCur sp : Nat} {pcs : Hop3Phase1ParseSubPcs}
    {fri : FriParams}
    (hpcOrd : pc + 547 < Goldilocks.order)
    (hciLt : ci < Hop3ProdRam.maxCirc)
    (hspLo : Ram.CALL_STACK_BASE ≤ sp) (hspHi : sp + 1 < Ram.CALL_STACK_BASE + 32)
    (hSubs : Hop3Phase1ParseSubsCode prog pcs)
    (hcMd : CodeAt prog (pc + 257)
      ([insReadWitScalar] ++ emitStoreR0Abs (Hop3ProdRam.t 10) ++
       emitAssertLtImm pcs.assertU32LtPc (Hop3ProdRam.t 10) 1024 ++
       emitStoreCm Hop3ProdRam.circMeta (Hop3ProdRam.t 0) CmOff.MAX_DEG (Hop3ProdRam.t 10) ++
       [insMoviNat 1] ++ emitStoreR0Abs (Hop3ProdRam.t 11) ++
       emitLoadAbs (Hop3ProdRam.t 10) ++
       emitBeqImm 0 (pc + 351) ++ emitBeqImm 1 (pc + 351) ++ emitBeqImm 2 (pc + 351) ++
       [insSubi 1] ++ emitStoreR0Abs (Hop3ProdRam.t 12)))
    (hcQdLp : CodeAt prog (pc + 317)
      (emitLoadAbs (Hop3ProdRam.t 11) ++ emitStoreR0Abs Ram.ARG0 ++
       emitLoadAbs (Hop3ProdRam.t 12) ++ emitStoreR0Abs Ram.ARG1 ++
       [insJal pcs.u32LtBoolPc] ++ emitLoadAbs Ram.RET0 ++ emitBeqImm 0 (pc + 351) ++
       emitLoadAbs (Hop3ProdRam.t 11) ++ [insScaleR0 2 0] ++ emitStoreR0Abs (Hop3ProdRam.t 11) ++
       [insJmp (pc + 317)]))
    (hcQdDn : CodeAt prog (pc + 351)
      (emitStoreCm Hop3ProdRam.circMeta (Hop3ProdRam.t 0) CmOff.QD (Hop3ProdRam.t 11) ++
       emitLoadIdx Hop3ProdRam.pow2U64 Hop3ProdRam.pLb ++ emitStoreR0Abs (Hop3ProdRam.t 12) ++
       emitAssertLeAddr pcs.assertU32LtPc (Hop3ProdRam.t 11) (Hop3ProdRam.t 12) ++
       emitLoadAbs (Hop3ProdRam.t 11) ++ [insScaleR0 5 0] ++ emitStoreR0Abs (Hop3ProdRam.t 12) ++
       emitAssertLeImm pcs.assertU32LtPc (Hop3ProdRam.t 12) Hop3ProdRam.maxWidth))
    (hcGs : CodeAt prog (pc + 416)
      ([insReadWitScalar] ++ emitBeqImm 0 pcs.failPc ++ emitStoreR0Abs (Hop3ProdRam.t 10) ++
       emitAssertLeImm pcs.assertU32LtPc (Hop3ProdRam.t 10) 8 ++
       emitStoreCm Hop3ProdRam.circMeta (Hop3ProdRam.t 0) CmOff.LKP_GSIZE (Hop3ProdRam.t 10)))
    (hcNode : CodeAt prog (pc + 453)
      (emitStoreCm Hop3ProdRam.circMeta (Hop3ProdRam.t 0) CmOff.NODE_OFF (Hop3ProdRam.t 1) ++
       [insReadWitScalar] ++ emitStoreR0Abs (Hop3ProdRam.t 10) ++
       emitStoreCm Hop3ProdRam.circMeta (Hop3ProdRam.t 0) CmOff.NODE_LEN (Hop3ProdRam.t 10) ++
       emitLoadAbs (Hop3ProdRam.t 1) ++ [insMovFromR0 2] ++ emitLoadAbs (Hop3ProdRam.t 10) ++
       [insAddR 2] ++ emitStoreR0Abs (Hop3ProdRam.t 11) ++
       emitAssertLeImm pcs.assertU32LtPc (Hop3ProdRam.t 11) Hop3ProdRam.maxNodes ++
       [insReadWitScalar] ++ emitStoreR0Abs (Hop3ProdRam.t 11) ++
       emitAssertLeAddr pcs.assertU32LtPc (Hop3ProdRam.t 11) (Hop3ProdRam.t 10) ++
       emitStoreCm Hop3ProdRam.circMeta (Hop3ProdRam.t 0) CmOff.LKP_PREF (Hop3ProdRam.t 11))) :
    ExecLeadsP prog pubIo memSize tape (pc + 257) (pc + 547)
      (fun stP =>
        stP.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        stP.mem (Hop3ProdRam.t 0) = GoldilocksExt5.embed (Goldilocks.ofNat ci) ∧
        stP.mem (Hop3ProdRam.t 1) = GoldilocksExt5.embed (Goldilocks.ofNat nodeCur) ∧
        Hop3FriRamInv stP.mem fri ∧
        (∀ k ≤ 32, stP.mem (Hop3ProdRam.pow2U64 + k) = GoldilocksExt5.embed (Goldilocks.ofNat (2 ^ k))))
      (fun stP st1 =>
        ∃ (maxDeg gsize : Nat) (nlv lpv : Goldilocks),
          maxDeg < 1024 ∧ qdSpec maxDeg ≤ 2 ^ fri.logBlowup ∧ qdSpec maxDeg * 5 ≤ Hop3ProdRam.maxWidth ∧
          1 ≤ gsize ∧ gsize ≤ 8 ∧
          ((Goldilocks.ofNat nodeCur).add nlv).toNat ≤ Hop3ProdRam.maxNodes ∧
          lpv.toNat < (nlv.add (Goldilocks.ofNat 1)).toNat ∧
          st1.mem (Hop3ProdRam.circMeta + 16 * ci + CmOff.MAX_DEG) = GoldilocksExt5.embed (Goldilocks.ofNat maxDeg) ∧
          st1.mem (Hop3ProdRam.circMeta + 16 * ci + CmOff.QD) = GoldilocksExt5.embed (Goldilocks.ofNat (qdSpec maxDeg)) ∧
          st1.mem (Hop3ProdRam.circMeta + 16 * ci + CmOff.LKP_GSIZE) = GoldilocksExt5.embed (Goldilocks.ofNat gsize) ∧
          st1.mem (Hop3ProdRam.circMeta + 16 * ci + CmOff.NODE_OFF) = GoldilocksExt5.embed (Goldilocks.ofNat nodeCur) ∧
          st1.mem (Hop3ProdRam.circMeta + 16 * ci + CmOff.NODE_LEN) = GoldilocksExt5.embed nlv ∧
          st1.mem (Hop3ProdRam.circMeta + 16 * ci + CmOff.LKP_PREF) = GoldilocksExt5.embed lpv ∧
          st1.mem (Hop3ProdRam.t 10) = GoldilocksExt5.embed nlv ∧
          st1.mem (Hop3ProdRam.t 11) = GoldilocksExt5.embed lpv ∧
          st1.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
          st1.mem Ram.B2_NEXT_H = stP.mem Ram.B2_NEXT_H ∧
          st1.mem Ram.CONST_ONE = stP.mem Ram.CONST_ONE ∧
          MemAgreeOn (fun a =>
            StdRam.APP_BASE ≤ a ∧ a ≠ Hop3ProdRam.t 10 ∧ a ≠ Hop3ProdRam.t 11 ∧ a ≠ Hop3ProdRam.t 12 ∧
            a ≠ Hop3ProdRam.circMeta + 16 * ci + CmOff.MAX_DEG ∧
            a ≠ Hop3ProdRam.circMeta + 16 * ci + CmOff.QD ∧
            a ≠ Hop3ProdRam.circMeta + 16 * ci + CmOff.LKP_GSIZE ∧
            a ≠ Hop3ProdRam.circMeta + 16 * ci + CmOff.NODE_OFF ∧
            a ≠ Hop3ProdRam.circMeta + 16 * ci + CmOff.NODE_LEN ∧
            a ≠ Hop3ProdRam.circMeta + 16 * ci + CmOff.LKP_PREF) stP.mem st1.mem) := by
  intro fP stP hpcP ⟨hP_SP, hT00, hT10, hFri0, hPow20⟩ hrunP
  have hCiToNat : ∀ (mem : Nat → GoldilocksExt5), mem (Hop3ProdRam.t 0) = GoldilocksExt5.embed (Goldilocks.ofNat ci) →
      (mem (Hop3ProdRam.t 0)).c0.toNat = ci := fun mem hm => by
    rw [hm]; exact gl_toNat_ofNat_of_lt (lt_ord_p1 (by unfold Hop3ProdRam.maxCirc at hciLt; omega))
  have hCmOrd : ∀ off < 16, 16 * ci + (Hop3ProdRam.circMeta + off) < Goldilocks.order := fun off hoff =>
    lt_ord_p1 (by unfold Hop3ProdRam.circMeta Hop3ProdRam.maxCirc at *; omega)
  have hCmAddr : ∀ off, 16 * ci + (Hop3ProdRam.circMeta + off) = Hop3ProdRam.circMeta + 16 * ci + off := fun _ => by omega
  have hCmOffNe : ∀ o1 o2, o1 ≠ o2 → Hop3ProdRam.circMeta + 16 * ci + o1 ≠ Hop3ProdRam.circMeta + 16 * ci + o2 :=
    fun _ _ _ => by omega
  have hCmNeT : ∀ off (_ : off < 16) (k : Nat) (_ : k < 20 := by decide),
      Hop3ProdRam.circMeta + 16 * ci + off ≠ Hop3ProdRam.t k := fun off _ k hk => by
    unfold Hop3ProdRam.circMeta Hop3ProdRam.t Hop3ProdRam.tBase; omega
  -- 5 & 6. `max_deg` + `qd` (`pc + 257 .. pc + 351`):
  have ⟨md9, hcMdSt12, lmd9⟩ := codeAt_peel_p1 hcMd (n := 60) (by simp only [List.length_append, List.length_cons, List.length_nil, emitLoadAbs_len, emitStoreR0Abs_len, emitBeqImm_len, emitAssertLtImm_length, emitStoreCm_len_p1]) (nx := 55) (ny := 5) (emitStoreR0Abs_len _)
  have ⟨md8, hcMdSub1, lmd8⟩ := codeAt_peel_p1 md9 lmd9 (nx := 54) (ny := 1) rfl
  have ⟨md7, hcMdBeq2, lmd7⟩ := codeAt_peel_p1 md8 lmd8 (nx := 50) (ny := 4) (emitBeqImm_len _ _)
  have ⟨md6, hcMdBeq1, lmd6⟩ := codeAt_peel_p1 md7 lmd7 (nx := 46) (ny := 4) (emitBeqImm_len _ _)
  have ⟨md5, hcMdBeq0, lmd5⟩ := codeAt_peel_p1 md6 lmd6 (nx := 42) (ny := 4) (emitBeqImm_len _ _)
  have ⟨md4, hcMdLd10, lmd4⟩ := codeAt_peel_p1 md5 lmd5 (nx := 39) (ny := 3) (emitLoadAbs_len _)
  have ⟨md3, hcMdSt11, lmd3⟩ := codeAt_peel_p1 md4 lmd4 (nx := 34) (ny := 5) (emitStoreR0Abs_len _)
  have ⟨md2, hcMdM1, lmd2⟩ := codeAt_peel_p1 md3 lmd3 (nx := 33) (ny := 1) rfl
  have ⟨md1, hcMdCm, lmd1⟩ := codeAt_peel_p1 md2 lmd2 (nx := 21) (ny := 12) (emitStoreCm_len_p1 _ _ _ _)
  have ⟨md0, hcMdLt, lmd0⟩ := codeAt_peel_p1 md1 lmd1 (nx := 6) (ny := 15) (emitAssertLtImm_length _ _ _)
  have ⟨hcMdRd, hcMdSt10, _⟩ := codeAt_peel_p1 md0 lmd0 (nx := 1) (ny := 5) (emitStoreR0Abs_len _)
  clear md9 lmd9 md8 lmd8 md7 lmd7 md6 lmd6 md5 lmd5 md4 lmd4 md3 lmd3 md2 lmd2 md1 lmd1 md0 lmd0
  obtain ⟨fd0, std0, hfd0, hsd0, hpcd0, ⟨mdv, hqd0⟩, hrund0⟩ := exec_readWitScalar_ex_p1 (codeAt_head hcMdRd) fP stP hpcP trivial hrunP
  obtain ⟨fd1, std1, hfd1, hsd1, hpcd1, hqd1, hrund1⟩ := exec_emitStoreR0Abs (lt_ord_p1 (by decide)) hcMdSt10 fd0 std0 hpcd0 trivial hrund0
  have hmd1 : std1.mem = memWrite stP.mem (Hop3ProdRam.t 10) (GoldilocksExt5.embed mdv) := by rw [hqd1, hqd0]
  obtain ⟨fd2, std2, hfd2, hsd2, hpcd2, ⟨hmdLt', hFrd2⟩, hrund2⟩ :=
    exec_emitAssertLtImm hSubs.failTrap hSubs.assertOrd (by clear * - hpcOrd; omega) (lt_ord_p1 (by decide)) (by decide) hSubs.cAssertU32Lt hcMdLt fd1 std1 hpcd1 trivial hrund1
  set maxDeg := mdv.toNat
  have hmdLt : maxDeg < 1024 := by rw [hmd1, memWrite_same] at hmdLt'; exact hmdLt'
  have hT0d2 : std2.mem (Hop3ProdRam.t 0) = GoldilocksExt5.embed (Goldilocks.ofNat ci) := by
    rw [hFrd2 _ ⟨by decide, by decide⟩, hmd1, memWrite_ne (by decide), hT00]
  obtain ⟨fd3, std3, hfd3, hsd3, hpcd3, ⟨_, hmd3, _⟩, hrund3⟩ :=
    exec_emitStoreCm (lt_ord_p1 (by decide)) (lt_ord_p1 (by decide)) hcMdCm fd2 std2 hpcd2
      (by dsimp only; rw [hCiToNat _ hT0d2]; exact hCmOrd _ (by decide)) hrund2
  have hmd3' : std3.mem = memWrite std2.mem (Hop3ProdRam.circMeta + 16 * ci + CmOff.MAX_DEG) (GoldilocksExt5.embed (Goldilocks.ofNat maxDeg)) := by
    rw [hmd3, hCiToNat _ hT0d2, hCmAddr, hFrd2 _ ⟨by decide, by decide⟩, hmd1, memWrite_same, gl_ofNat_toNat]; rfl
  obtain ⟨fd4, std4, hfd4, hsd4, hpcd4, hqd4, hrund4⟩ := exec_moviNat 1 (codeAt_head hcMdM1) fd3 std3 hpcd3 trivial hrund3
  obtain ⟨fd5, std5, hfd5, hsd5, hpcd5, hqd5, hrund5⟩ := exec_emitStoreR0Abs (lt_ord_p1 (by decide)) hcMdSt11 fd4 std4 hpcd4 trivial hrund4
  obtain ⟨fd6, std6, hfd6, hsd6, hpcd6, hqd6, hrund6⟩ := exec_emitLoadAbs (lt_ord_p1 (by decide)) hcMdLd10 fd5 std5 hpcd5 trivial hrund5
  have hmd6 : std6.r0 = Goldilocks.ofNat maxDeg ∧
      std6.mem = memWrite std3.mem (Hop3ProdRam.t 11) (GoldilocksExt5.embed (Goldilocks.ofNat 1)) := by
    have hT10_3 : std3.mem (Hop3ProdRam.t 10) = GoldilocksExt5.embed (Goldilocks.ofNat maxDeg) := by
      rw [hmd3', memWrite_ne (hCmNeT _ (by decide) 10).symm, hFrd2 _ ⟨by decide, by decide⟩, hmd1, memWrite_same, gl_ofNat_toNat]
    simp only [hqd6, hqd5, hqd4, memWrite_ne (show Hop3ProdRam.t 10 ≠ Hop3ProdRam.t 11 by decide), hT10_3]
    exact ⟨rfl, trivial⟩
  have hAtQdDone : ∃ fQ stQ, fQ < fd6 ∧ std6.step < stQ.step ∧ stQ.pc = pc + 351 ∧
      stQ.mem (Hop3ProdRam.t 11) = GoldilocksExt5.embed (Goldilocks.ofNat (qdSpec maxDeg)) ∧
      stQ.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
      stQ.mem Ram.B2_NEXT_H = stP.mem Ram.B2_NEXT_H ∧
      stQ.mem Ram.CONST_ONE = stP.mem Ram.CONST_ONE ∧
      MemAgreeOn (fun a => StdRam.APP_BASE ≤ a ∧ a ≠ Hop3ProdRam.t 11 ∧ a ≠ Hop3ProdRam.t 12) std3.mem stQ.mem ∧
      runMicroVmFuel prog pubIo memSize tape fQ stQ = some true := by
    have hQd1 : ∀ d ≤ 2, qdSpec d = 1 := fun d hd => by
      unfold qdSpec; rw [show max d 2 - 1 = 1 by omega, Nat.nextPowerOfTwo_eq_iff]
      exact ⟨le_refl _, ⟨0, rfl⟩, fun _ h _ => h⟩
    have hSPd3 : std3.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) := by
      rw [hmd3', memWrite_ne (by unfold Hop3ProdRam.circMeta Ram.SP; omega), hFrd2 _ ⟨by decide, by decide⟩, hmd1, memWrite_ne (by decide), hP_SP]
    have hB2d3 : std3.mem Ram.B2_NEXT_H = stP.mem Ram.B2_NEXT_H := by
      rw [hmd3', memWrite_ne (by unfold Hop3ProdRam.circMeta Ram.B2_NEXT_H; omega), hFrd2 _ ⟨by decide, by decide⟩, hmd1, memWrite_ne (by decide)]
    have hC1d3 : std3.mem Ram.CONST_ONE = stP.mem Ram.CONST_ONE := by
      rw [hmd3', memWrite_ne (by unfold Hop3ProdRam.circMeta Ram.CONST_ONE; omega), hFrd2 _ ⟨by decide, by decide⟩, hmd1, memWrite_ne (by decide)]
    obtain ⟨fq0, stq0, hfq0, hsq0, hrunq0, hbr0⟩ := exec_emitBeqImm_split (pc := pc + 299) (val := 0) (target := pc + 351) (by clear * - hpcOrd; omega) hcMdBeq0 hpcd6 hrund6
    rcases hbr0 with ⟨h0, hstq0⟩ | ⟨hne0, hstq0⟩
    · rw [hmd6.1] at h0; have hm0 : maxDeg = 0 := gl_ofNat_inj_of_lt (lt_ord_p1 (by omega)) (lt_ord_p1 (by decide)) h0
      have hq1 : qdSpec maxDeg = 1 := hQd1 maxDeg (by omega)
      exact ⟨fq0, stq0, hfq0, hsq0, by rw [hstq0], by rw [hstq0, hmd6.2, memWrite_same, hq1],
        by rw [hstq0, hmd6.2, memWrite_ne (by decide), hSPd3],
        by rw [hstq0, hmd6.2, memWrite_ne (by decide), hB2d3],
        by rw [hstq0, hmd6.2, memWrite_ne (by decide), hC1d3],
        fun a ha => by rw [hstq0, hmd6.2, memWrite_ne ha.2.1], hrunq0⟩
    · obtain ⟨fq1, stq1, hfq1, hsq1, hrunq1, hbr1⟩ := exec_emitBeqImm_split (pc := pc + 303) (val := 1) (target := pc + 351) (by clear * - hpcOrd; omega) hcMdBeq1 (by rw [hstq0]) hrunq0
      rcases hbr1 with ⟨h1, hstq1⟩ | ⟨hne1, hstq1⟩
      · rw [hstq0, hmd6.1] at h1; have hm1 : maxDeg = 1 := gl_ofNat_inj_of_lt (lt_ord_p1 (by omega)) (lt_ord_p1 (by decide)) h1
        have hq1 : qdSpec maxDeg = 1 := hQd1 maxDeg (by omega)
        exact ⟨fq1, stq1, by omega, by omega, by rw [hstq1], by rw [hstq1, hstq0, hmd6.2, memWrite_same, hq1],
          by rw [hstq1, hstq0, hmd6.2, memWrite_ne (by decide), hSPd3],
          by rw [hstq1, hstq0, hmd6.2, memWrite_ne (by decide), hB2d3],
          by rw [hstq1, hstq0, hmd6.2, memWrite_ne (by decide), hC1d3],
          fun a ha => by rw [hstq1, hstq0, hmd6.2, memWrite_ne ha.2.1], hrunq1⟩
      · obtain ⟨fq2, stq2, hfq2, hsq2, hrunq2, hbr2⟩ := exec_emitBeqImm_split (pc := pc + 307) (val := 2) (target := pc + 351) (by clear * - hpcOrd; omega) hcMdBeq2 (by rw [hstq1]) hrunq1
        rcases hbr2 with ⟨h2, hstq2⟩ | ⟨hne2, hstq2⟩
        · rw [hstq1, hstq0, hmd6.1] at h2; have hm2 : maxDeg = 2 := gl_ofNat_inj_of_lt (lt_ord_p1 (by omega)) (lt_ord_p1 (by decide)) h2
          have hq1 : qdSpec maxDeg = 1 := hQd1 maxDeg (by omega)
          exact ⟨fq2, stq2, by omega, by omega, by rw [hstq2], by rw [hstq2, hstq1, hstq0, hmd6.2, memWrite_same, hq1],
            by rw [hstq2, hstq1, hstq0, hmd6.2, memWrite_ne (by decide), hSPd3],
            by rw [hstq2, hstq1, hstq0, hmd6.2, memWrite_ne (by decide), hB2d3],
            by rw [hstq2, hstq1, hstq0, hmd6.2, memWrite_ne (by decide), hC1d3],
            fun a ha => by rw [hstq2, hstq1, hstq0, hmd6.2, memWrite_ne ha.2.1], hrunq2⟩
        · rw [hmd6.1] at hne0; rw [hstq0, hmd6.1] at hne1; rw [hstq1, hstq0, hmd6.1] at hne2
          have hGt2 : 2 < maxDeg := by
            by_contra hle; have hc : maxDeg = 0 ∨ maxDeg = 1 ∨ maxDeg = 2 := by omega
            rcases hc with h | h | h
            · exact hne0 (congrArg Goldilocks.ofNat h)
            · exact hne1 (congrArg Goldilocks.ofNat h)
            · exact hne2 (congrArg Goldilocks.ofNat h)
          obtain ⟨fq3, stq3, hfq3, hsq3, hpcq3, hqq3, hrunq3⟩ := exec_subi 1 (codeAt_head hcMdSub1) fq2 stq2 (by rw [hstq2]) trivial hrunq2
          obtain ⟨fq4, stq4, hfq4, hsq4, hpcq4, hqq4, hrunq4⟩ := exec_emitStoreR0Abs (lt_ord_p1 (by decide)) hcMdSt12 fq3 stq3 hpcq3 trivial hrunq3
          have hmq4 : stq4.mem = memWrite std6.mem (Hop3ProdRam.t 12) (GoldilocksExt5.embed (Goldilocks.ofNat (maxDeg - 1))) := by
            have hsub : (Goldilocks.ofNat maxDeg).sub (Goldilocks.ofNat 1) = Goldilocks.ofNat (maxDeg - 1) := by
              apply toZMod_injective; rw [gl_toZMod_sub, toZMod_ofNat, toZMod_ofNat, toZMod_ofNat]
              have : maxDeg = (maxDeg - 1) + 1 := by omega
              conv => lhs; rw [this]
              push_cast; ring
            rw [hqq4, hqq3, hstq2, hstq1, hstq0, hmd6.1, hsub]
          obtain ⟨fq5, stq5, hfq5, hsq5, hpcq5, ⟨hT11_5, hSP5, hB25, hC15, hFr5⟩, hrunq5⟩ :=
            exec_p1_qd_loop (pc := pc + 317) (maxDeg := maxDeg) (sp := sp) (pcs := pcs)
              (by clear * - hpcOrd; omega) hGt2 hmdLt hspLo hspHi hSubs hcQdLp fq4 stq4 hpcq4
              ⟨by rw [hmq4, memWrite_ne (by decide), hmd6.2, memWrite_ne (by decide), hSPd3],
               by rw [hmq4, memWrite_ne (by decide), hmd6.2, memWrite_same],
               by rw [hmq4, memWrite_same]⟩ hrunq4
          exact ⟨fq5, stq5, by clear * - hfq0 hfq1 hfq2 hfq3 hfq4 hfq5; omega,
            by clear * - hsq0 hsq1 hsq2 hsq3 hsq4 hsq5; omega, hpcq5, hT11_5, hSP5,
            by rw [hB25, hmq4, memWrite_ne (by decide), hmd6.2, memWrite_ne (by decide), hB2d3],
            by rw [hC15, hmq4, memWrite_ne (by decide), hmd6.2, memWrite_ne (by decide), hC1d3],
            fun a ⟨hApp, h11, h12⟩ => by rw [hFr5 a ⟨hApp, h11⟩, hmq4, memWrite_ne h12, hmd6.2, memWrite_ne h11], hrunq5⟩
  obtain ⟨fQ, stQ, hfQ, hsQ, hpcQ, hQ_T11, hQ_SP, hQ_B2, hQ_C1, hQ_Fr, hrunQ⟩ := hAtQdDone
  have hQdLe1024 : qdSpec maxDeg ≤ 1024 := by
    unfold qdSpec
    have h1 := (Nat.nextPowerOfTwo_eq_iff (n := max maxDeg 2 - 1) (m := (max maxDeg 2 - 1).nextPowerOfTwo)).mp rfl
    exact h1.2.2 1024 (by omega) ⟨10, by decide⟩
  -- 7. `p1_qd_done` (`351..416`):
  have ⟨q6, hcQdLeW, lq6⟩ := codeAt_peel_p1 hcQdDn (n := 65) (by simp only [List.length_append, List.length_cons, List.length_nil, emitLoadAbs_len, emitStoreR0Abs_len, emitStoreCm_len_p1, emitLoadIdx_len_p1, emitAssertLeAddr_length, emitAssertLeImm_length]) (nx := 50) (ny := 15) (emitAssertLeImm_length _ _ _)
  have ⟨q5, hcQdSt12b, lq5⟩ := codeAt_peel_p1 q6 lq6 (nx := 45) (ny := 5) (emitStoreR0Abs_len _)
  have ⟨q4, hcQdSc5, lq4⟩ := codeAt_peel_p1 q5 lq5 (nx := 44) (ny := 1) rfl
  have ⟨q3, hcQdLd11, lq3⟩ := codeAt_peel_p1 q4 lq4 (nx := 41) (ny := 3) (emitLoadAbs_len _)
  have ⟨q2, hcQdLeBl, lq2⟩ := codeAt_peel_p1 q3 lq3 (nx := 23) (ny := 18) (emitAssertLeAddr_length _ _ _)
  have ⟨q1, hcQdSt12a, lq1⟩ := codeAt_peel_p1 q2 lq2 (nx := 18) (ny := 5) (emitStoreR0Abs_len _)
  have ⟨hcQdCm, hcQdLdP2, _⟩ := codeAt_peel_p1 q1 lq1 (nx := 12) (ny := 6) (emitLoadIdx_len_p1 _ _)
  clear q6 lq6 q5 lq5 q4 lq4 q3 lq3 q2 lq2 q1 lq1
  have hKeepStQ : ∀ a, StdRam.APP_BASE ≤ a → a ≠ Hop3ProdRam.t 10 → a ≠ Hop3ProdRam.t 11 → a ≠ Hop3ProdRam.t 12 →
      a ≠ Hop3ProdRam.circMeta + 16 * ci + CmOff.MAX_DEG → stQ.mem a = stP.mem a :=
    fun a hApp h10 h11 h12 hmd => by
      rw [hQ_Fr a ⟨hApp, h11, h12⟩, hmd3', memWrite_ne hmd,
          hFrd2 a ⟨by unfold Ram.ARG0 StdRam.APP_BASE at *; omega, by unfold Ram.ARG1 StdRam.APP_BASE at *; omega⟩,
          hmd1, memWrite_ne h10]
  have hT0Q : stQ.mem (Hop3ProdRam.t 0) = GoldilocksExt5.embed (Goldilocks.ofNat ci) := by
    rw [hKeepStQ _ (by decide) (by decide) (by decide) (by decide) (hCmNeT _ (by decide) 0).symm, hT00]
  obtain ⟨fqd0, stqd0, hfqd0, hsqd0, hpcqd0, ⟨_, hmqd0, _⟩, hrunqd0⟩ :=
    exec_emitStoreCm (lt_ord_p1 (by decide)) (lt_ord_p1 (by decide)) hcQdCm fQ stQ hpcQ
      (by dsimp only; rw [hCiToNat _ hT0Q]; exact hCmOrd _ (by decide)) hrunQ
  have hmqd0' : stqd0.mem = memWrite stQ.mem (Hop3ProdRam.circMeta + 16 * ci + CmOff.QD) (GoldilocksExt5.embed (Goldilocks.ofNat (qdSpec maxDeg))) := by
    rw [hmqd0, hCiToNat _ hT0Q, hCmAddr, hQ_T11]; rfl
  obtain ⟨hFLb, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hCdhz⟩ := hFri0
  have hFLbLe4 : fri.logBlowup ≤ 4 := by
    unfold meetsCdhz25FloorHop3 at hCdhz
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hCdhz
    omega
  have hLbQd0 : stqd0.mem Hop3ProdRam.pLb = GoldilocksExt5.embed (Goldilocks.ofNat fri.logBlowup) := by
    rw [hmqd0', memWrite_ne (by unfold Hop3ProdRam.pLb Hop3ProdRam.circMeta; omega),
        hKeepStQ _ (by decide) (by decide) (by decide) (by decide) (by unfold Hop3ProdRam.pLb Hop3ProdRam.circMeta; omega), hFLb]
  have hLbToNat : (stqd0.mem Hop3ProdRam.pLb).c0.toNat = fri.logBlowup := by
    rw [hLbQd0]; exact gl_toNat_ofNat_of_lt (lt_ord_p1 (by omega))
  obtain ⟨fqd1, stqd1, hfqd1, hsqd1, hpcqd1, ⟨_, _, hr0qd1, hmqd1, _, _⟩, hrunqd1⟩ :=
    exec_emitLoadIdx (lt_ord_p1 (by decide)) hcQdLdP2 fqd0 stqd0 hpcqd0
      (by dsimp only; rw [hLbToNat]; exact lt_ord_p1 (by unfold Hop3ProdRam.pow2U64; omega)) hrunqd0
  obtain ⟨fqd2, stqd2, hfqd2, hsqd2, hpcqd2, hqqd2, hrunqd2⟩ := exec_emitStoreR0Abs (lt_ord_p1 (by decide)) hcQdSt12a fqd1 stqd1 hpcqd1 trivial hrunqd1
  have hmqd2 : stqd2.mem = memWrite stqd0.mem (Hop3ProdRam.t 12) (GoldilocksExt5.embed (Goldilocks.ofNat (2 ^ fri.logBlowup))) := by
    rw [hqqd2, hr0qd1, hmqd1, hLbToNat, show fri.logBlowup + Hop3ProdRam.pow2U64 = Hop3ProdRam.pow2U64 + fri.logBlowup by omega,
        hmqd0', memWrite_ne (by unfold Hop3ProdRam.pow2U64 Hop3ProdRam.circMeta; omega),
        hKeepStQ _ (by unfold StdRam.APP_BASE Hop3ProdRam.pow2U64; omega)
          (by unfold Hop3ProdRam.pow2U64 Hop3ProdRam.t Hop3ProdRam.tBase; omega)
          (by unfold Hop3ProdRam.pow2U64 Hop3ProdRam.t Hop3ProdRam.tBase; omega)
          (by unfold Hop3ProdRam.pow2U64 Hop3ProdRam.t Hop3ProdRam.tBase; omega)
          (by unfold Hop3ProdRam.pow2U64 Hop3ProdRam.circMeta; omega), hPow20 _ (by omega)]; rfl
  have h2lbLe : 2 ^ fri.logBlowup ≤ 16 := Nat.pow_le_pow_right (by decide) hFLbLe4
  obtain ⟨fqd3, stqd3, hfqd3, hsqd3, hpcqd3, ⟨hqdLeBl', hFrqd3⟩, hrunqd3⟩ :=
    exec_emitAssertLeAddr hSubs.failTrap hSubs.assertOrd (by clear * - hpcOrd; omega) (lt_ord_p1 (by decide)) (lt_ord_p1 (by decide)) (by decide) hSubs.cAssertU32Lt hcQdLeBl fqd2 stqd2 hpcqd2
      (by show (stqd2.mem (Hop3ProdRam.t 12)).c0.toNat + 1 < 2 ^ 32
          rw [hmqd2, memWrite_same]; dsimp only [GoldilocksExt5.embed]; rw [gl_toNat_ofNat_of_lt (lt_ord_p1 (by omega))]; omega) hrunqd2
  have hqdLeBl : qdSpec maxDeg ≤ 2 ^ fri.logBlowup := by
    rw [hmqd2, memWrite_same, memWrite_ne (by decide), hmqd0', memWrite_ne (hCmNeT _ (by decide) 11).symm, hQ_T11] at hqdLeBl'
    dsimp only [GoldilocksExt5.embed] at hqdLeBl'
    rwa [gl_toNat_ofNat_of_lt (lt_ord_p1 (by omega)), gl_toNat_ofNat_of_lt (lt_ord_p1 (by omega))] at hqdLeBl'
  obtain ⟨fqd4, stqd4, hfqd4, hsqd4, hpcqd4, hqqd4, hrunqd4⟩ := exec_emitLoadAbs (lt_ord_p1 (by decide)) hcQdLd11 fqd3 stqd3 hpcqd3 trivial hrunqd3
  obtain ⟨fqd5, stqd5, hfqd5, hsqd5, hpcqd5, hqqd5, hrunqd5⟩ := exec_scaleR0 5 0 (codeAt_head hcQdSc5) fqd4 stqd4 hpcqd4 trivial hrunqd4
  obtain ⟨fqd6, stqd6, hfqd6, hsqd6, hpcqd6, hqqd6, hrunqd6⟩ := exec_emitStoreR0Abs (lt_ord_p1 (by decide)) hcQdSt12b fqd5 stqd5 hpcqd5 trivial hrunqd5
  have hmqd6 : stqd6.mem = memWrite stqd3.mem (Hop3ProdRam.t 12) (GoldilocksExt5.embed (Goldilocks.ofNat (qdSpec maxDeg * 5))) := by
    have hT11_3 : stqd3.mem (Hop3ProdRam.t 11) = GoldilocksExt5.embed (Goldilocks.ofNat (qdSpec maxDeg)) := by
      rw [hFrqd3 _ ⟨by decide, by decide⟩, hmqd2, memWrite_ne (by decide), hmqd0', memWrite_ne (hCmNeT _ (by decide) 11).symm, hQ_T11]
    rw [hqqd6, hqqd5, hqqd4, hT11_3]; dsimp only [GoldilocksExt5.embed]
    rw [gl_mul_ofNat_eq, gl_add_ofNat_eq, Nat.add_zero, Nat.mul_comm]
  obtain ⟨fqd7, stqd7, hfqd7, hsqd7, hpcqd7, ⟨hqd5Le', hFrqd7⟩, hrunqd7⟩ :=
    exec_emitAssertLeImm hSubs.failTrap hSubs.assertOrd (by clear * - hpcOrd; omega) (lt_ord_p1 (by decide)) (by decide) hSubs.cAssertU32Lt hcQdLeW fqd6 stqd6 hpcqd6 trivial hrunqd6
  have hqd5Le : qdSpec maxDeg * 5 ≤ Hop3ProdRam.maxWidth := by
    rw [hmqd6, memWrite_same] at hqd5Le'; dsimp only [GoldilocksExt5.embed] at hqd5Le'
    rwa [gl_toNat_ofNat_of_lt (lt_ord_p1 (by omega))] at hqd5Le'
  -- 8. `lkp_gsize` (`416..453`):
  have ⟨gs3, hcGsCm, lgs3⟩ := codeAt_peel_p1 hcGs (n := 37) (by simp only [List.length_append, List.length_cons, List.length_nil, emitStoreR0Abs_len, emitBeqImm_len, emitAssertLeImm_length, emitStoreCm_len_p1]) (nx := 25) (ny := 12) (emitStoreCm_len_p1 _ _ _ _)
  have ⟨gs2, hcGsLe, lgs2⟩ := codeAt_peel_p1 gs3 lgs3 (nx := 10) (ny := 15) (emitAssertLeImm_length _ _ _)
  have ⟨gs1, hcGsSt, lgs1⟩ := codeAt_peel_p1 gs2 lgs2 (nx := 5) (ny := 5) (emitStoreR0Abs_len _)
  have ⟨hcGsRd, hcGsBeq, _⟩ := codeAt_peel_p1 gs1 lgs1 (nx := 1) (ny := 4) (emitBeqImm_len _ _)
  obtain ⟨fg0, stg0, hfg0, hsg0, hpcg0, ⟨gsv, hqg0⟩, hrung0⟩ := exec_readWitScalar_ex_p1 (codeAt_head hcGsRd) fqd7 stqd7 hpcqd7 trivial hrunqd7
  obtain ⟨fg1, stg1, hfg1, hsg1, hrung1, hbrGs⟩ := exec_emitBeqImm_split (pc := pc + 417) (val := 0) (target := pcs.failPc) hSubs.failTrap.lt_order hcGsBeq hpcg0 hrung0
  rcases hbrGs with ⟨_, hstg1⟩ | ⟨hgsNe0, hstg1⟩
  · exact absurd hrung1 (hSubs.failTrap.never_accepts (by rw [hstg1]))
  obtain ⟨fg2, stg2, hfg2, hsg2, hpcg2, hqg2, hrung2⟩ := exec_emitStoreR0Abs (lt_ord_p1 (by decide)) hcGsSt fg1 stg1 (by rw [hstg1]) trivial hrung1
  have hmg2 : stg2.mem = memWrite stqd7.mem (Hop3ProdRam.t 10) (GoldilocksExt5.embed gsv) := by rw [hqg2, hstg1, hqg0]
  obtain ⟨fg3, stg3, hfg3, hsg3, hpcg3, ⟨hgsLe', hFrg3⟩, hrung3⟩ :=
    exec_emitAssertLeImm hSubs.failTrap hSubs.assertOrd (by clear * - hpcOrd; omega) (lt_ord_p1 (by decide)) (by decide) hSubs.cAssertU32Lt hcGsLe fg2 stg2 hpcg2 trivial hrung2
  set gsize := gsv.toNat
  have hgsLe : gsize ≤ 8 := by rw [hmg2, memWrite_same] at hgsLe'; exact hgsLe'
  have hgsPos : 1 ≤ gsize := by
    by_contra h0; have he0 : gsize = 0 := by omega
    rw [hqg0] at hgsNe0; exact hgsNe0 (by rw [← gl_ofNat_toNat gsv, show gsv.toNat = 0 from he0])
  have hKeepQd7 : ∀ a, StdRam.APP_BASE ≤ a → a ≠ Hop3ProdRam.t 12 → a ≠ Hop3ProdRam.circMeta + 16 * ci + CmOff.QD →
      stqd7.mem a = stQ.mem a := fun a hApp h12 hqd => by
    rw [hFrqd7 a ⟨by unfold Ram.ARG0 StdRam.APP_BASE at *; omega, by unfold Ram.ARG1 StdRam.APP_BASE at *; omega⟩,
        hmqd6, memWrite_ne h12,
        hFrqd3 a ⟨by unfold Ram.ARG0 StdRam.APP_BASE at *; omega, by unfold Ram.ARG1 StdRam.APP_BASE at *; omega⟩,
        hmqd2, memWrite_ne h12, hmqd0', memWrite_ne hqd]
  have hT0g3 : stg3.mem (Hop3ProdRam.t 0) = GoldilocksExt5.embed (Goldilocks.ofNat ci) := by
    rw [hFrg3 _ ⟨by decide, by decide⟩, hmg2, memWrite_ne (by decide),
        hKeepQd7 _ (by decide) (by decide) (hCmNeT _ (by decide) 0).symm, hT0Q]
  obtain ⟨fg4, stg4, hfg4, hsg4, hpcg4, ⟨_, hmg4, _⟩, hrung4⟩ :=
    exec_emitStoreCm (lt_ord_p1 (by decide)) (lt_ord_p1 (by decide)) hcGsCm fg3 stg3 hpcg3
      (by dsimp only; rw [hCiToNat _ hT0g3]; exact hCmOrd _ (by decide)) hrung3
  have hmg4' : stg4.mem = memWrite stg3.mem (Hop3ProdRam.circMeta + 16 * ci + CmOff.LKP_GSIZE) (GoldilocksExt5.embed (Goldilocks.ofNat gsize)) := by
    rw [hmg4, hCiToNat _ hT0g3, hCmAddr, hFrg3 _ ⟨by decide, by decide⟩, hmg2, memWrite_same, gl_ofNat_toNat]; rfl
  -- 9. `node_off`, `node_len`, `lkp_pref` (`453..547`):
  have ⟨nd11, hcNdCmLp, lnd11⟩ := codeAt_peel_p1 hcNode (n := 94) (by simp only [List.length_append, List.length_cons, List.length_nil, emitLoadAbs_len, emitStoreR0Abs_len, emitStoreCm_len_p1, emitAssertLeImm_length, emitAssertLeAddr_length]) (nx := 82) (ny := 12) (emitStoreCm_len_p1 _ _ _ _)
  have ⟨nd10, hcNdLeLp, lnd10⟩ := codeAt_peel_p1 nd11 lnd11 (nx := 64) (ny := 18) (emitAssertLeAddr_length _ _ _)
  have ⟨nd9, hcNdSt11b, lnd9⟩ := codeAt_peel_p1 nd10 lnd10 (nx := 59) (ny := 5) (emitStoreR0Abs_len _)
  have ⟨nd8, hcNdRdLp, lnd8⟩ := codeAt_peel_p1 nd9 lnd9 (nx := 58) (ny := 1) rfl
  have ⟨nd7, hcNdLeMn, lnd7⟩ := codeAt_peel_p1 nd8 lnd8 (nx := 43) (ny := 15) (emitAssertLeImm_length _ _ _)
  have ⟨nd6, hcNdSt11a, lnd6⟩ := codeAt_peel_p1 nd7 lnd7 (nx := 38) (ny := 5) (emitStoreR0Abs_len _)
  have ⟨nd5, hcNdAdd, lnd5⟩ := codeAt_peel_p1 nd6 lnd6 (nx := 37) (ny := 1) rfl
  have ⟨nd4, hcNdLd10, lnd4⟩ := codeAt_peel_p1 nd5 lnd5 (nx := 34) (ny := 3) (emitLoadAbs_len _)
  have ⟨nd3, hcNdMv2, lnd3⟩ := codeAt_peel_p1 nd4 lnd4 (nx := 33) (ny := 1) rfl
  have ⟨nd2, hcNdLd1, lnd2⟩ := codeAt_peel_p1 nd3 lnd3 (nx := 30) (ny := 3) (emitLoadAbs_len _)
  have ⟨nd1, hcNdCmNl, lnd1⟩ := codeAt_peel_p1 nd2 lnd2 (nx := 18) (ny := 12) (emitStoreCm_len_p1 _ _ _ _)
  have ⟨nd0, hcNdSt10, lnd0⟩ := codeAt_peel_p1 nd1 lnd1 (nx := 13) (ny := 5) (emitStoreR0Abs_len _)
  have ⟨hcNdCmNo, hcNdRdNl, _⟩ := codeAt_peel_p1 nd0 lnd0 (nx := 12) (ny := 1) rfl
  clear nd11 lnd11 nd10 lnd10 nd9 lnd9 nd8 lnd8 nd7 lnd7 nd6 lnd6 nd5 lnd5 nd4 lnd4 nd3 lnd3 nd2 lnd2 nd1 lnd1 nd0 lnd0
  have hT0g4 : stg4.mem (Hop3ProdRam.t 0) = GoldilocksExt5.embed (Goldilocks.ofNat ci) := by
    rw [hmg4', memWrite_ne (hCmNeT _ (by decide) 0).symm, hT0g3]
  have hT1g4 : stg4.mem (Hop3ProdRam.t 1) = GoldilocksExt5.embed (Goldilocks.ofNat nodeCur) := by
    rw [hmg4', memWrite_ne (hCmNeT _ (by decide) 1).symm, hFrg3 _ ⟨by decide, by decide⟩, hmg2, memWrite_ne (by decide),
        hKeepQd7 _ (by decide) (by decide) (hCmNeT _ (by decide) 1).symm,
        hKeepStQ _ (by decide) (by decide) (by decide) (by decide) (hCmNeT _ (by decide) 1).symm, hT10]
  obtain ⟨fn0, stn0, hfn0, hsn0, hpcn0, ⟨_, hmn0, _⟩, hrunn0⟩ :=
    exec_emitStoreCm (lt_ord_p1 (by decide)) (lt_ord_p1 (by decide)) hcNdCmNo fg4 stg4 hpcg4
      (by dsimp only; rw [hCiToNat _ hT0g4]; exact hCmOrd _ (by decide)) hrung4
  have hmn0' : stn0.mem = memWrite stg4.mem (Hop3ProdRam.circMeta + 16 * ci + CmOff.NODE_OFF) (GoldilocksExt5.embed (Goldilocks.ofNat nodeCur)) := by
    rw [hmn0, hCiToNat _ hT0g4, hCmAddr, hT1g4]; rfl
  obtain ⟨fn1, stn1, hfn1, hsn1, hpcn1, ⟨nlv, hqn1⟩, hrunn1⟩ := exec_readWitScalar_ex_p1 (codeAt_head hcNdRdNl) fn0 stn0 hpcn0 trivial hrunn0
  obtain ⟨fn2, stn2, hfn2, hsn2, hpcn2, hqn2, hrunn2⟩ := exec_emitStoreR0Abs (lt_ord_p1 (by decide)) hcNdSt10 fn1 stn1 hpcn1 trivial hrunn1
  have hmn2 : stn2.mem = memWrite stn0.mem (Hop3ProdRam.t 10) (GoldilocksExt5.embed nlv) := by rw [hqn2, hqn1]
  have hT0n2 : stn2.mem (Hop3ProdRam.t 0) = GoldilocksExt5.embed (Goldilocks.ofNat ci) := by
    rw [hmn2, memWrite_ne (by decide), hmn0', memWrite_ne (hCmNeT _ (by decide) 0).symm, hT0g4]
  obtain ⟨fn3, stn3, hfn3, hsn3, hpcn3, ⟨_, hmn3, _⟩, hrunn3⟩ :=
    exec_emitStoreCm (lt_ord_p1 (by decide)) (lt_ord_p1 (by decide)) hcNdCmNl fn2 stn2 hpcn2
      (by dsimp only; rw [hCiToNat _ hT0n2]; exact hCmOrd _ (by decide)) hrunn2
  have hmn3' : stn3.mem = memWrite stn2.mem (Hop3ProdRam.circMeta + 16 * ci + CmOff.NODE_LEN) (GoldilocksExt5.embed nlv) := by
    rw [hmn3, hCiToNat _ hT0n2, hCmAddr, hmn2, memWrite_same]; rfl
  obtain ⟨fn4, stn4, hfn4, hsn4, hpcn4, hqn4, hrunn4⟩ := exec_emitLoadAbs (lt_ord_p1 (by decide)) hcNdLd1 fn3 stn3 hpcn3 trivial hrunn3
  obtain ⟨fn5, stn5, hfn5, hsn5, hpcn5, hqn5, hrunn5⟩ := exec_movFromR0 2 (by decide) (codeAt_head hcNdMv2) fn4 stn4 hpcn4 trivial hrunn4
  obtain ⟨fn6, stn6, hfn6, hsn6, hpcn6, hqn6, hrunn6⟩ := exec_emitLoadAbs (lt_ord_p1 (by decide)) hcNdLd10 fn5 stn5 hpcn5 trivial hrunn5
  obtain ⟨fn7, stn7, hfn7, hsn7, hpcn7, hqn7, hrunn7⟩ := exec_addR 2 (by decide) (codeAt_head hcNdAdd) fn6 stn6 hpcn6 trivial hrunn6
  obtain ⟨fn8, stn8, hfn8, hsn8, hpcn8, hqn8, hrunn8⟩ := exec_emitStoreR0Abs (lt_ord_p1 (by decide)) hcNdSt11a fn7 stn7 hpcn7 trivial hrunn7
  have hT1n3 : stn3.mem (Hop3ProdRam.t 1) = GoldilocksExt5.embed (Goldilocks.ofNat nodeCur) := by
    rw [hmn3', memWrite_ne (hCmNeT _ (by decide) 1).symm, hmn2, memWrite_ne (by decide), hmn0', memWrite_ne (hCmNeT _ (by decide) 1).symm, hT1g4]
  have hT10n3 : stn3.mem (Hop3ProdRam.t 10) = GoldilocksExt5.embed nlv := by
    rw [hmn3', memWrite_ne (hCmNeT _ (by decide) 10).symm, hmn2, memWrite_same]
  have hmn8 : stn8.mem = memWrite stn3.mem (Hop3ProdRam.t 11) (GoldilocksExt5.embed (nlv.add (Goldilocks.ofNat nodeCur))) := by
    rw [hqn8, hqn7, hqn6, hqn5, hqn4]; simp [VmState.setReg, VmState.getReg, hT1n3, hT10n3, GoldilocksExt5.embed]
  obtain ⟨fn9, stn9, hfn9, hsn9, hpcn9, ⟨hNlSumLe', hFrn9⟩, hrunn9⟩ :=
    exec_emitAssertLeImm hSubs.failTrap hSubs.assertOrd (by clear * - hpcOrd; omega) (lt_ord_p1 (by decide)) (by decide) hSubs.cAssertU32Lt hcNdLeMn fn8 stn8 hpcn8 trivial hrunn8
  have hNlSumLe : ((Goldilocks.ofNat nodeCur).add nlv).toNat ≤ Hop3ProdRam.maxNodes := by
    rw [hmn8, memWrite_same] at hNlSumLe'
    have hcomm : nlv.add (Goldilocks.ofNat nodeCur) = (Goldilocks.ofNat nodeCur).add nlv := by
      apply toZMod_injective; simp only [gl_toZMod_add]; ring
    simpa only [GoldilocksExt5.embed, hcomm] using hNlSumLe'
  obtain ⟨fn10, stn10, hfn10, hsn10, hpcn10, ⟨lpv, hqn10⟩, hrunn10⟩ := exec_readWitScalar_ex_p1 (codeAt_head hcNdRdLp) fn9 stn9 hpcn9 trivial hrunn9
  obtain ⟨fn11, stn11, hfn11, hsn11, hpcn11, hqn11, hrunn11⟩ := exec_emitStoreR0Abs (lt_ord_p1 (by decide)) hcNdSt11b fn10 stn10 hpcn10 trivial hrunn10
  have hmn11 : stn11.mem = memWrite stn9.mem (Hop3ProdRam.t 11) (GoldilocksExt5.embed lpv) := by rw [hqn11, hqn10]
  have hT10_11 : stn11.mem (Hop3ProdRam.t 10) = GoldilocksExt5.embed nlv := by
    rw [hmn11, memWrite_ne (by decide), hFrn9 _ ⟨by decide, by decide⟩, hmn8, memWrite_ne (by decide), hT10n3]
  have hLpLeRes : ∃ fn12 stn12, fn12 < fn11 ∧ stn11.step < stn12.step ∧ stn12.pc = pc + 535 ∧
      lpv.toNat < (nlv.add (Goldilocks.ofNat 1)).toNat ∧
      MemAgreeOn (fun a => a ≠ Ram.ARG0 ∧ a ≠ Ram.ARG1) stn11.mem stn12.mem ∧
      runMicroVmFuel prog pubIo memSize tape fn12 stn12 = some true := by
    unfold emitAssertLeAddr at hcNdLeLp
    have hL18 : (emitLoadAbs (Hop3ProdRam.t 11) ++ emitStoreR0Abs Ram.ARG0 ++
      emitLoadAbs (Hop3ProdRam.t 10) ++ [insAddi 1] ++ emitStoreR0Abs Ram.ARG1 ++ [insJal pcs.assertU32LtPc]).length = 18 := by
      simp only [List.length_append, List.length_cons, List.length_nil, emitLoadAbs_len, emitStoreR0Abs_len]
    have ⟨u4, hcJal, lu4⟩ := codeAt_peel_p1 hcNdLeLp hL18 (nx := 17) (ny := 1) rfl
    have ⟨u3, hcStA1, lu3⟩ := codeAt_peel_p1 u4 lu4 (nx := 12) (ny := 5) (emitStoreR0Abs_len _)
    have ⟨u2, hcAdd1, lu2⟩ := codeAt_peel_p1 u3 lu3 (nx := 11) (ny := 1) rfl
    have ⟨u1, hcLd10, lu1⟩ := codeAt_peel_p1 u2 lu2 (nx := 8) (ny := 3) (emitLoadAbs_len _)
    have ⟨hcLd11, hcStA0, _⟩ := codeAt_peel_p1 u1 lu1 (nx := 3) (ny := 5) (emitStoreR0Abs_len _)
    obtain ⟨f0, s0, hf0, hs0, hpc0, hq0, hrun0⟩ := exec_emitLoadAbs (lt_ord_p1 (by decide)) hcLd11 fn11 stn11 hpcn11 trivial hrunn11
    obtain ⟨f1, s1, hf1, hs1, hpc1, hq1, hrun1⟩ := exec_emitStoreR0Abs (lt_ord_p1 (by decide)) hcStA0 f0 s0 hpc0 trivial hrun0
    obtain ⟨f2, s2, hf2, hs2, hpc2, hq2, hrun2⟩ := exec_emitLoadAbs (lt_ord_p1 (by decide)) hcLd10 f1 s1 hpc1 trivial hrun1
    obtain ⟨f3, s3, hf3, hs3, hpc3, hq3, hrun3⟩ := exec_addi 1 (codeAt_head hcAdd1) f2 s2 hpc2 trivial hrun2
    obtain ⟨f4, s4, hf4, hs4, hpc4, hq4, hrun4⟩ := exec_emitStoreR0Abs (lt_ord_p1 (by decide)) hcStA1 f3 s3 hpc3 trivial hrun3
    obtain ⟨f5, s5, hf5, hs5, hpc5, hq5, hrun5⟩ := exec_jal (pc := pc + 534) (target := pcs.assertU32LtPc) hSubs.assertOrd (codeAt_head hcJal) f4 s4 hpc4 trivial hrun4
    have hm5 : s5.r3 = Goldilocks.ofNat (pc + 535) ∧
        s5.mem = memWrite (memWrite stn11.mem Ram.ARG0 (GoldilocksExt5.embed lpv)) Ram.ARG1 (GoldilocksExt5.embed (nlv.add (Goldilocks.ofNat 1))) := by
      simp only [hq5, hq4, hq3, hq2, hq1, hq0, hmn11, memWrite_same,
        memWrite_ne (show Hop3ProdRam.t 10 ≠ Ram.ARG0 by decide)]
      rw [show (memWrite stn9.mem (Hop3ProdRam.t 11) (GoldilocksExt5.embed lpv)) (Hop3ProdRam.t 10) = GoldilocksExt5.embed nlv by rw [← hmn11]; exact hT10_11]
      exact ⟨trivial, rfl⟩
    obtain ⟨f6, s6, hf6, hs6, hpc6, ⟨hlt, _, hm6, _⟩, hrun6⟩ :=
      exec_subAssertU32Lt hSubs.failTrap (by clear * - hpcOrd; omega) hSubs.cAssertU32Lt f5 s5 hpc5 hm5.1 hrun5
    rw [hm5.2, memWrite_same, memWrite_ne (by decide), memWrite_same] at hlt
    exact ⟨f6, s6, by clear * - hf0 hf1 hf2 hf3 hf4 hf5 hf6; omega, by clear * - hs0 hs1 hs2 hs3 hs4 hs5 hs6; omega, hpc6, hlt,
      fun a ⟨h0, h1⟩ => by rw [hm6, hm5.2, memWrite_ne h1, memWrite_ne h0], hrun6⟩
  obtain ⟨fn12, stn12, hfn12, hsn12, hpcn12, hLpLt, hFrn12, hrunn12⟩ := hLpLeRes
  have hT0n12 : stn12.mem (Hop3ProdRam.t 0) = GoldilocksExt5.embed (Goldilocks.ofNat ci) := by
    rw [hFrn12 _ ⟨by decide, by decide⟩, hmn11, memWrite_ne (by decide), hFrn9 _ ⟨by decide, by decide⟩,
        hmn8, memWrite_ne (by decide), hmn3', memWrite_ne (hCmNeT _ (by decide) 0).symm, hT0n2]
  obtain ⟨fn13, stn13, hfn13, hsn13, hpcn13, ⟨_, hmn13, _⟩, hrunn13⟩ :=
    exec_emitStoreCm (lt_ord_p1 (by decide)) (lt_ord_p1 (by decide)) hcNdCmLp fn12 stn12 hpcn12
      (by dsimp only; rw [hCiToNat _ hT0n12]; exact hCmOrd _ (by decide)) hrunn12
  have hT11_12 : stn12.mem (Hop3ProdRam.t 11) = GoldilocksExt5.embed lpv := by
    rw [hFrn12 _ ⟨by decide, by decide⟩, hmn11, memWrite_same]
  have hmn13' : stn13.mem = memWrite stn12.mem (Hop3ProdRam.circMeta + 16 * ci + CmOff.LKP_PREF) (GoldilocksExt5.embed lpv) := by
    rw [hmn13, hCiToNat _ hT0n12, hCmAddr, hT11_12]; rfl
  have hKeepQto13 : ∀ a, StdRam.APP_BASE ≤ a → a ≠ Hop3ProdRam.t 10 → a ≠ Hop3ProdRam.t 11 → a ≠ Hop3ProdRam.t 12 →
      a ≠ Hop3ProdRam.circMeta + 16 * ci + CmOff.QD →
      a ≠ Hop3ProdRam.circMeta + 16 * ci + CmOff.LKP_GSIZE →
      a ≠ Hop3ProdRam.circMeta + 16 * ci + CmOff.NODE_OFF →
      a ≠ Hop3ProdRam.circMeta + 16 * ci + CmOff.NODE_LEN →
      a ≠ Hop3ProdRam.circMeta + 16 * ci + CmOff.LKP_PREF →
      stn13.mem a = stQ.mem a := fun a hApp h10 h11 h12 hqd hgs hno hnl hlp => by
    rw [hmn13', memWrite_ne hlp,
        hFrn12 a ⟨by unfold Ram.ARG0 StdRam.APP_BASE at *; omega, by unfold Ram.ARG1 StdRam.APP_BASE at *; omega⟩,
        hmn11, memWrite_ne h11,
        hFrn9 a ⟨by unfold Ram.ARG0 StdRam.APP_BASE at *; omega, by unfold Ram.ARG1 StdRam.APP_BASE at *; omega⟩,
        hmn8, memWrite_ne h11, hmn3', memWrite_ne hnl, hmn2, memWrite_ne h10, hmn0', memWrite_ne hno,
        hmg4', memWrite_ne hgs,
        hFrg3 a ⟨by unfold Ram.ARG0 StdRam.APP_BASE at *; omega, by unfold Ram.ARG1 StdRam.APP_BASE at *; omega⟩,
        hmg2, memWrite_ne h10, hKeepQd7 a hApp h12 hqd]
  have hKeepPto13 : ∀ a, StdRam.APP_BASE ≤ a → a ≠ Hop3ProdRam.t 10 → a ≠ Hop3ProdRam.t 11 → a ≠ Hop3ProdRam.t 12 →
      a ≠ Hop3ProdRam.circMeta + 16 * ci + CmOff.MAX_DEG →
      a ≠ Hop3ProdRam.circMeta + 16 * ci + CmOff.QD →
      a ≠ Hop3ProdRam.circMeta + 16 * ci + CmOff.LKP_GSIZE →
      a ≠ Hop3ProdRam.circMeta + 16 * ci + CmOff.NODE_OFF →
      a ≠ Hop3ProdRam.circMeta + 16 * ci + CmOff.NODE_LEN →
      a ≠ Hop3ProdRam.circMeta + 16 * ci + CmOff.LKP_PREF →
      stn13.mem a = stP.mem a := fun a hApp h10 h11 h12 hmd hqd hgs hno hnl hlp => by
    rw [hKeepQto13 a hApp h10 h11 h12 hqd hgs hno hnl hlp, hKeepStQ a hApp h10 h11 h12 hmd]
  have hKeepLow13 : ∀ a, a ≠ Ram.ARG0 → a ≠ Ram.ARG1 → a < StdRam.APP_BASE → stn13.mem a = stQ.mem a := fun a ha0 ha1 hlo => by
    have hgt : ∀ x, StdRam.APP_BASE ≤ x → a ≠ x := fun x hx heq => by omega
    rw [hmn13', memWrite_ne (hgt _ (by unfold StdRam.APP_BASE Hop3ProdRam.circMeta; omega)),
        hFrn12 a ⟨ha0, ha1⟩, hmn11, memWrite_ne (hgt _ (by decide)),
        hFrn9 a ⟨ha0, ha1⟩, hmn8, memWrite_ne (hgt _ (by decide)),
        hmn3', memWrite_ne (hgt _ (by unfold StdRam.APP_BASE Hop3ProdRam.circMeta; omega)),
        hmn2, memWrite_ne (hgt _ (by decide)),
        hmn0', memWrite_ne (hgt _ (by unfold StdRam.APP_BASE Hop3ProdRam.circMeta; omega)),
        hmg4', memWrite_ne (hgt _ (by unfold StdRam.APP_BASE Hop3ProdRam.circMeta; omega)),
        hFrg3 a ⟨ha0, ha1⟩, hmg2, memWrite_ne (hgt _ (by decide)),
        hFrqd7 a ⟨ha0, ha1⟩, hmqd6, memWrite_ne (hgt _ (by decide)),
        hFrqd3 a ⟨ha0, ha1⟩, hmqd2, memWrite_ne (hgt _ (by decide)),
        hmqd0', memWrite_ne (hgt _ (by unfold StdRam.APP_BASE Hop3ProdRam.circMeta; omega))]
  exact ⟨fn13, stn13,
    by clear * - hfd0 hfd1 hfd2 hfd3 hfd4 hfd5 hfd6 hfQ hfqd0 hfqd1 hfqd2 hfqd3 hfqd4 hfqd5 hfqd6 hfqd7 hfg0 hfg1 hfg2 hfg3 hfg4 hfn0 hfn1 hfn2 hfn3 hfn4 hfn5 hfn6 hfn7 hfn8 hfn9 hfn10 hfn11 hfn12 hfn13; omega,
    by clear * - hsd0 hsd1 hsd2 hsd3 hsd4 hsd5 hsd6 hsQ hsqd0 hsqd1 hsqd2 hsqd3 hsqd4 hsqd5 hsqd6 hsqd7 hsg0 hsg1 hsg2 hsg3 hsg4 hsn0 hsn1 hsn2 hsn3 hsn4 hsn5 hsn6 hsn7 hsn8 hsn9 hsn10 hsn11 hsn12 hsn13; omega,
    hpcn13,
    ⟨maxDeg, gsize, nlv, lpv, hmdLt, hqdLeBl, hqd5Le, hgsPos, hgsLe, hNlSumLe, hLpLt,
     by rw [hKeepQto13 _ (by unfold StdRam.APP_BASE Hop3ProdRam.circMeta; omega) (hCmNeT _ (by decide) 10) (hCmNeT _ (by decide) 11) (hCmNeT _ (by decide) 12) (hCmOffNe _ _ (by decide)) (hCmOffNe _ _ (by decide)) (hCmOffNe _ _ (by decide)) (hCmOffNe _ _ (by decide)) (hCmOffNe _ _ (by decide)),
            hQ_Fr _ ⟨by unfold StdRam.APP_BASE Hop3ProdRam.circMeta; omega, hCmNeT _ (by decide) 11, hCmNeT _ (by decide) 12⟩, hmd3', memWrite_same],
     by rw [hmn13', memWrite_ne (hCmOffNe _ _ (by decide)), hFrn12 _ ⟨by unfold Hop3ProdRam.circMeta Ram.ARG0; omega, by unfold Hop3ProdRam.circMeta Ram.ARG1; omega⟩,
            hmn11, memWrite_ne (hCmNeT _ (by decide) 11), hFrn9 _ ⟨by unfold Hop3ProdRam.circMeta Ram.ARG0; omega, by unfold Hop3ProdRam.circMeta Ram.ARG1; omega⟩,
            hmn8, memWrite_ne (hCmNeT _ (by decide) 11), hmn3', memWrite_ne (hCmOffNe _ _ (by decide)), hmn2, memWrite_ne (hCmNeT _ (by decide) 10),
            hmn0', memWrite_ne (hCmOffNe _ _ (by decide)), hmg4', memWrite_ne (hCmOffNe _ _ (by decide)),
            hFrg3 _ ⟨by unfold Hop3ProdRam.circMeta Ram.ARG0; omega, by unfold Hop3ProdRam.circMeta Ram.ARG1; omega⟩,
            hmg2, memWrite_ne (hCmNeT _ (by decide) 10),
            hFrqd7 _ ⟨by unfold Hop3ProdRam.circMeta Ram.ARG0; omega, by unfold Hop3ProdRam.circMeta Ram.ARG1; omega⟩,
            hmqd6, memWrite_ne (hCmNeT _ (by decide) 12),
            hFrqd3 _ ⟨by unfold Hop3ProdRam.circMeta Ram.ARG0; omega, by unfold Hop3ProdRam.circMeta Ram.ARG1; omega⟩,
            hmqd2, memWrite_ne (hCmNeT _ (by decide) 12), hmqd0', memWrite_same],
     by rw [hmn13', memWrite_ne (hCmOffNe _ _ (by decide)), hFrn12 _ ⟨by unfold Hop3ProdRam.circMeta Ram.ARG0; omega, by unfold Hop3ProdRam.circMeta Ram.ARG1; omega⟩,
            hmn11, memWrite_ne (hCmNeT _ (by decide) 11), hFrn9 _ ⟨by unfold Hop3ProdRam.circMeta Ram.ARG0; omega, by unfold Hop3ProdRam.circMeta Ram.ARG1; omega⟩,
            hmn8, memWrite_ne (hCmNeT _ (by decide) 11), hmn3', memWrite_ne (hCmOffNe _ _ (by decide)), hmn2, memWrite_ne (hCmNeT _ (by decide) 10),
            hmn0', memWrite_ne (hCmOffNe _ _ (by decide)), hmg4', memWrite_same],
     by rw [hmn13', memWrite_ne (hCmOffNe _ _ (by decide)), hFrn12 _ ⟨by unfold Hop3ProdRam.circMeta Ram.ARG0; omega, by unfold Hop3ProdRam.circMeta Ram.ARG1; omega⟩,
            hmn11, memWrite_ne (hCmNeT _ (by decide) 11), hFrn9 _ ⟨by unfold Hop3ProdRam.circMeta Ram.ARG0; omega, by unfold Hop3ProdRam.circMeta Ram.ARG1; omega⟩,
            hmn8, memWrite_ne (hCmNeT _ (by decide) 11), hmn3', memWrite_ne (hCmOffNe _ _ (by decide)), hmn2, memWrite_ne (hCmNeT _ (by decide) 10), hmn0', memWrite_same],
     by rw [hmn13', memWrite_ne (hCmOffNe _ _ (by decide)), hFrn12 _ ⟨by unfold Hop3ProdRam.circMeta Ram.ARG0; omega, by unfold Hop3ProdRam.circMeta Ram.ARG1; omega⟩,
            hmn11, memWrite_ne (hCmNeT _ (by decide) 11), hFrn9 _ ⟨by unfold Hop3ProdRam.circMeta Ram.ARG0; omega, by unfold Hop3ProdRam.circMeta Ram.ARG1; omega⟩,
            hmn8, memWrite_ne (hCmNeT _ (by decide) 11), hmn3', memWrite_same],
     by rw [hmn13', memWrite_same],
     by rw [hmn13', memWrite_ne (hCmNeT _ (by decide) 10).symm, hFrn12 _ ⟨by decide, by decide⟩, hT10_11],
     by rw [hmn13', memWrite_ne (hCmNeT _ (by decide) 11).symm, hT11_12],
     by rw [hKeepLow13 _ (by decide) (by decide) (by decide), hQ_SP],
     by rw [hKeepLow13 _ (by decide) (by decide) (by decide), hQ_B2],
     by rw [hKeepLow13 _ (by decide) (by decide) (by decide), hQ_C1],
     fun a ⟨hApp, h10, h11, h12, hmd, hqd, hgs, hno, hnl, hlp⟩ =>
       hKeepPto13 a hApp h10 h11 h12 hmd hqd hgs hno hnl hlp⟩, hrunn13⟩

/-- **Certified `emitP1CircHeader` (`547` instrs, `hop3_v7_aggr_air.rs:2002-2111`):**
Decodes and validates all per-circuit header fields into `circ_meta[16 * ci + ...]`, enforcing:
- `1 ≤ mainW ≤ maxWidth`, `prepW ≤ maxWidth`,
- `prepH = 0 ↔ prepW = 0` (`prepIdx = 0xFFFF`, `prepLogH = 0`, `rankedNext = ranked`), OR
  `1 ≤ prepW ∧ prepH = 2 ^ prepLogH ∧ fri.logFinalPolyLen ≤ prepLogH ∧ prepLogH + fri.logBlowup ≤ 32 ∧ prepIdx = ranked ∧ rankedNext = ranked + 1`,
- `maxDeg < 1024`, exact `qd = qdSpec maxDeg`, `qd ≤ 2 ^ fri.logBlowup`, `qd * 5 ≤ maxWidth`,
- `1 ≤ gsize ≤ 8`, `nodeOff = nodeCur`, `(nodeCur + nodeLenRaw) mod p ≤ maxNodes`, and
  `lkpPrefRaw < (nodeLenRaw + 1) mod p` (which `p1_nd_loop`'s OOB trap upgrades to `nodeCur + nodeLen ≤ maxNodes ∧ lkpPref ≤ nodeLen`!). -/
theorem exec_emitP1CircHeader {pc ci nodeCur ranked sp : Nat} {pcs : Hop3Phase1ParseSubPcs}
    {fri : FriParams}
    (hpcOrd : pc + 547 < Goldilocks.order)
    (hciLt : ci < Hop3ProdRam.maxCirc)
    (_hncLe : nodeCur ≤ Hop3ProdRam.maxNodes)
    (_hrkLe : ranked ≤ ci)
    (hspLo : Ram.CALL_STACK_BASE ≤ sp) (hspHi : sp + 1 < Ram.CALL_STACK_BASE + 32)
    (hSubs : Hop3Phase1ParseSubsCode prog pcs)
    (hcode : CodeAt prog pc (emitP1CircHeader pc pcs)) :
    ExecLeadsP prog pubIo memSize tape pc (pc + 547)
      (fun st =>
        st.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        st.mem (Hop3ProdRam.t 0) = GoldilocksExt5.embed (Goldilocks.ofNat ci) ∧
        st.mem (Hop3ProdRam.t 1) = GoldilocksExt5.embed (Goldilocks.ofNat nodeCur) ∧
        st.mem (Hop3ProdRam.t 6) = GoldilocksExt5.embed (Goldilocks.ofNat ranked) ∧
        Hop3FriRamInv st.mem fri ∧
        (∀ k ≤ 32, st.mem (Hop3ProdRam.pow2U64 + k) = GoldilocksExt5.embed (Goldilocks.ofNat (2 ^ k))))
      (fun st0 st1 =>
        ∃ h : P1CircHeaderRes,
          1 ≤ h.mainW ∧ h.mainW ≤ Hop3ProdRam.maxWidth ∧ h.prepW ≤ Hop3ProdRam.maxWidth ∧
          h.maxDeg < 1024 ∧ qdSpec h.maxDeg ≤ 2 ^ fri.logBlowup ∧ qdSpec h.maxDeg * 5 ≤ Hop3ProdRam.maxWidth ∧
          1 ≤ h.gsize ∧ h.gsize ≤ 8 ∧
          ((Goldilocks.ofNat nodeCur).add h.nodeLenRaw).toNat ≤ Hop3ProdRam.maxNodes ∧
          h.lkpPrefRaw.toNat < (h.nodeLenRaw.add (Goldilocks.ofNat 1)).toNat ∧
          ((h.prepH = 0 ∧ h.prepW = 0 ∧ h.prepIdxOpt = none ∧ h.prepLogH = 0 ∧ h.rankedNext = ranked ∧
            st1.mem (Hop3ProdRam.circMeta + 16 * ci + CmOff.PREP_IDX) = GoldilocksExt5.embed (Goldilocks.ofNat 0xFFFF) ∧
            st1.mem (Hop3ProdRam.circMeta + 16 * ci + CmOff.PREP_LOG_H) = GoldilocksExt5.embed (Goldilocks.ofNat 0)) ∨
           (1 ≤ h.prepW ∧ h.prepH = 2 ^ h.prepLogH ∧ fri.logFinalPolyLen ≤ h.prepLogH ∧
            h.prepLogH + fri.logBlowup ≤ 32 ∧ h.prepIdxOpt = some ranked ∧ h.rankedNext = ranked + 1 ∧
            st1.mem (Hop3ProdRam.circMeta + 16 * ci + CmOff.PREP_IDX) = GoldilocksExt5.embed (Goldilocks.ofNat ranked) ∧
            st1.mem (Hop3ProdRam.circMeta + 16 * ci + CmOff.PREP_LOG_H) = GoldilocksExt5.embed (Goldilocks.ofNat h.prepLogH))) ∧
          st1.mem (Hop3ProdRam.circMeta + 16 * ci + CmOff.MAIN_W) = GoldilocksExt5.embed (Goldilocks.ofNat h.mainW) ∧
          st1.mem (Hop3ProdRam.circMeta + 16 * ci + CmOff.PREP_W) = GoldilocksExt5.embed (Goldilocks.ofNat h.prepW) ∧
          st1.mem (Hop3ProdRam.circMeta + 16 * ci + CmOff.PREP_H) = GoldilocksExt5.embed (Goldilocks.ofNat h.prepH) ∧
          st1.mem (Hop3ProdRam.circMeta + 16 * ci + CmOff.MAX_DEG) = GoldilocksExt5.embed (Goldilocks.ofNat h.maxDeg) ∧
          st1.mem (Hop3ProdRam.circMeta + 16 * ci + CmOff.QD) = GoldilocksExt5.embed (Goldilocks.ofNat (qdSpec h.maxDeg)) ∧
          st1.mem (Hop3ProdRam.circMeta + 16 * ci + CmOff.LKP_GSIZE) = GoldilocksExt5.embed (Goldilocks.ofNat h.gsize) ∧
          st1.mem (Hop3ProdRam.circMeta + 16 * ci + CmOff.NODE_OFF) = GoldilocksExt5.embed (Goldilocks.ofNat nodeCur) ∧
          st1.mem (Hop3ProdRam.circMeta + 16 * ci + CmOff.NODE_LEN) = GoldilocksExt5.embed h.nodeLenRaw ∧
          st1.mem (Hop3ProdRam.circMeta + 16 * ci + CmOff.LKP_PREF) = GoldilocksExt5.embed h.lkpPrefRaw ∧
          st1.mem (Hop3ProdRam.t 6) = GoldilocksExt5.embed (Goldilocks.ofNat h.rankedNext) ∧
          st1.mem (Hop3ProdRam.t 10) = GoldilocksExt5.embed h.nodeLenRaw ∧
          st1.mem (Hop3ProdRam.t 11) = GoldilocksExt5.embed h.lkpPrefRaw ∧
          st1.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
          st1.mem Ram.B2_NEXT_H = st0.mem Ram.B2_NEXT_H ∧
          st1.mem Ram.CONST_ONE = st0.mem Ram.CONST_ONE ∧
          MemAgreeOn (fun a =>
            StdRam.APP_BASE ≤ a ∧
            a ≠ Hop3ProdRam.t 6 ∧ a ≠ Hop3ProdRam.t 7 ∧ a ≠ Hop3ProdRam.t 8 ∧
            a ≠ Hop3ProdRam.t 9 ∧ a ≠ Hop3ProdRam.t 10 ∧ a ≠ Hop3ProdRam.t 11 ∧ a ≠ Hop3ProdRam.t 12 ∧
            ¬ (Hop3ProdRam.circMeta + 16 * ci ≤ a ∧ a < Hop3ProdRam.circMeta + 16 * ci + 16)) st0.mem st1.mem) := by
  intro fuel st0 hpc ⟨hSP0, hT00, hT10, hT60, hFri0, hPow20⟩ hrun0
  have hlen := emitP1CircHeader_length pc pcs
  unfold emitP1CircHeader at hcode hlen; dsimp only at hcode hlen
  have ⟨p8, hcNode, l8⟩ := codeAt_peel_p1 hcode hlen (nx := 453) (ny := 94) (by simp only [List.length_append, List.length_cons, List.length_nil, emitLoadAbs_len, emitStoreR0Abs_len, emitStoreCm_len_p1, emitAssertLeImm_length, emitAssertLeAddr_length])
  have ⟨p7, hcGs, l7⟩ := codeAt_peel_p1 p8 l8 (nx := 416) (ny := 37) (by simp only [List.length_append, List.length_cons, List.length_nil, emitStoreR0Abs_len, emitBeqImm_len, emitAssertLeImm_length, emitStoreCm_len_p1])
  have ⟨p6, hcQdDn, l6⟩ := codeAt_peel_p1 p7 l7 (nx := 351) (ny := 65) (by simp only [List.length_append, List.length_cons, List.length_nil, emitLoadAbs_len, emitStoreR0Abs_len, emitStoreCm_len_p1, emitLoadIdx_len_p1, emitAssertLeAddr_length, emitAssertLeImm_length])
  have ⟨p5, hcQdLp, l5⟩ := codeAt_peel_p1 p6 l6 (nx := 317) (ny := 34) (by simp only [List.length_append, List.length_cons, List.length_nil, emitLoadAbs_len, emitStoreR0Abs_len, emitBeqImm_len])
  have ⟨p4, hcMd, l4⟩ := codeAt_peel_p1 p5 l5 (nx := 257) (ny := 60) (by simp only [List.length_append, List.length_cons, List.length_nil, emitLoadAbs_len, emitStoreR0Abs_len, emitBeqImm_len, emitAssertLtImm_length, emitStoreCm_len_p1])
  have ⟨p3, hcHasP, l3⟩ := codeAt_peel_p1 p4 l4 (nx := 139) (ny := 118) (by simp only [List.length_append, List.length_cons, List.length_nil, emitLoadAbs_len, emitStoreR0Abs_len, emitBeqImm_len, emitAssertLeImm_length, emitAssertLeAddr_length, emitStoreCm_len_p1])
  have ⟨p2, hcNoP, l2⟩ := codeAt_peel_p1 p3 l3 (nx := 96) (ny := 43) (by simp only [List.length_append, List.length_cons, List.length_nil, emitLoadAbs_len, emitStoreR0Abs_len, emitBneImmFail_len_p1, emitStoreCm_len_p1])
  have ⟨p1, hcPh, l1⟩ := codeAt_peel_p1 p2 l2 (nx := 70) (ny := 26) (by simp only [List.length_append, List.length_cons, List.length_nil, emitLoadAbs_len, emitStoreR0Abs_len, emitBneImmSkip_len, emitStoreCm_len_p1])
  have ⟨hcMw, hcPw, _⟩ := codeAt_peel_p1 p1 l1 (nx := 37) (ny := 33) (by simp only [List.length_append, List.length_cons, List.length_nil, emitStoreR0Abs_len, emitAssertLeImm_length, emitStoreCm_len_p1])
  clear hcode hlen p8 l8 p7 l7 p6 l6 p5 l5 p4 l4 p3 l3 p2 l2 p1 l1
  have hCmOffNe : ∀ o1 o2, o1 ≠ o2 → Hop3ProdRam.circMeta + 16 * ci + o1 ≠ Hop3ProdRam.circMeta + 16 * ci + o2 :=
    fun _ _ _ => by omega
  have hCmNeT : ∀ off (_ : off < 16) (k : Nat) (_ : k < 20 := by decide),
      Hop3ProdRam.circMeta + 16 * ci + off ≠ Hop3ProdRam.t k := fun off _ k hk => by
    unfold Hop3ProdRam.circMeta Hop3ProdRam.t Hop3ProdRam.tBase; omega
  obtain ⟨fP, stP, hfP, hsP, hpcP, ⟨mainW, prepW, prepH, prepIdxOpt, prepLogH, rankedNext,
      hmwPos, hmwLe, hpwLe, hPrepDisj, hP_MW, hP_PW, hP_PH, hP_T6, hP_SP, hP_B2, hP_C1, hP_Fr⟩, hrunP⟩ :=
    exec_emitP1CircHeader_part1 hpcOrd hciLt hspLo hspHi hSubs hcMw hcPw hcPh hcNoP hcHasP
      fuel st0 hpc ⟨hSP0, hT00, hT60, hFri0⟩ hrun0
  have hP_Fri : Hop3FriRamInv stP.mem fri := by
    have hEqF : ∀ a, Hop3ProdRam.pLb ≤ a → a ≤ Hop3ProdRam.pFinPolyLen → stP.mem a = st0.mem a := fun a h1 h2 =>
      hP_Fr a ⟨by unfold StdRam.APP_BASE Hop3ProdRam.pLb at *; omega,
        by unfold Hop3ProdRam.pLb Hop3ProdRam.pFinPolyLen Hop3ProdRam.t Hop3ProdRam.tBase at *; omega,
        by unfold Hop3ProdRam.pLb Hop3ProdRam.pFinPolyLen Hop3ProdRam.t Hop3ProdRam.tBase at *; omega,
        by unfold Hop3ProdRam.pLb Hop3ProdRam.pFinPolyLen Hop3ProdRam.t Hop3ProdRam.tBase at *; omega,
        by unfold Hop3ProdRam.pLb Hop3ProdRam.pFinPolyLen Hop3ProdRam.t Hop3ProdRam.tBase at *; omega,
        by unfold Hop3ProdRam.pLb Hop3ProdRam.pFinPolyLen Hop3ProdRam.t Hop3ProdRam.tBase at *; omega,
        by unfold Hop3ProdRam.pLb Hop3ProdRam.pFinPolyLen Hop3ProdRam.t Hop3ProdRam.tBase at *; omega,
        by unfold Hop3ProdRam.pLb Hop3ProdRam.pFinPolyLen Hop3ProdRam.circMeta at *; omega⟩
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, rest⟩ := hFri0
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rest⟩ <;>
      rwa [hEqF _ (by decide) (by decide)]
  have hP_Pow2 : ∀ k ≤ 32, stP.mem (Hop3ProdRam.pow2U64 + k) = GoldilocksExt5.embed (Goldilocks.ofNat (2 ^ k)) := fun k hk => by
    rw [hP_Fr _ ⟨by unfold StdRam.APP_BASE Hop3ProdRam.pow2U64; omega,
          by unfold Hop3ProdRam.pow2U64 Hop3ProdRam.t Hop3ProdRam.tBase; omega,
          by unfold Hop3ProdRam.pow2U64 Hop3ProdRam.t Hop3ProdRam.tBase; omega,
          by unfold Hop3ProdRam.pow2U64 Hop3ProdRam.t Hop3ProdRam.tBase; omega,
          by unfold Hop3ProdRam.pow2U64 Hop3ProdRam.t Hop3ProdRam.tBase; omega,
          by unfold Hop3ProdRam.pow2U64 Hop3ProdRam.t Hop3ProdRam.tBase; omega,
          by unfold Hop3ProdRam.pow2U64 Hop3ProdRam.t Hop3ProdRam.tBase; omega,
          by unfold Hop3ProdRam.pow2U64 Hop3ProdRam.circMeta; omega⟩]
    exact hPow20 k hk
  obtain ⟨f1, st1, hf1, hs1, hpc1, ⟨maxDeg, gsize, nlv, lpv, hmdLt, hqdLeBl, hqd5Le, hgsPos, hgsLe, hNlSumLe, hLpLt,
      h1_MD, h1_QD, h1_GS, h1_NO, h1_NL, h1_LP, h1_T10, h1_T11, h1_SP, h1_B2, h1_C1, h1_Fr⟩, hrun1⟩ :=
    exec_emitP1CircHeader_part2 hpcOrd hciLt hspLo hspHi hSubs hcMd hcQdLp hcQdDn hcGs hcNode
      fP stP hpcP
      ⟨hP_SP,
       by rw [hP_Fr _ ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.circMeta; omega⟩, hT00],
       by rw [hP_Fr _ ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.circMeta; omega⟩, hT10],
       hP_Fri, hP_Pow2⟩ hrunP
  have hKeepCmP : ∀ off < 16, off ≠ CmOff.MAX_DEG → off ≠ CmOff.QD → off ≠ CmOff.LKP_GSIZE →
      off ≠ CmOff.NODE_OFF → off ≠ CmOff.NODE_LEN → off ≠ CmOff.LKP_PREF →
      st1.mem (Hop3ProdRam.circMeta + 16 * ci + off) = stP.mem (Hop3ProdRam.circMeta + 16 * ci + off) :=
    fun off hoff hmd hqd hgs hno hnl hlp =>
      h1_Fr _ ⟨by unfold StdRam.APP_BASE Hop3ProdRam.circMeta; omega,
        hCmNeT off hoff 10, hCmNeT off hoff 11, hCmNeT off hoff 12,
        hCmOffNe _ _ hmd, hCmOffNe _ _ hqd, hCmOffNe _ _ hgs, hCmOffNe _ _ hno, hCmOffNe _ _ hnl, hCmOffNe _ _ hlp⟩
  refine ⟨f1, st1, by omega, by omega, hpc1,
    ⟨⟨mainW, prepW, prepH, prepIdxOpt, prepLogH, rankedNext, maxDeg, gsize, nlv, lpv⟩,
     hmwPos, hmwLe, hpwLe, hmdLt, hqdLeBl, hqd5Le, hgsPos, hgsLe, hNlSumLe, hLpLt, ?_,
     by rw [hKeepCmP _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hP_MW],
     by rw [hKeepCmP _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hP_PW],
     by rw [hKeepCmP _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hP_PH],
     h1_MD, h1_QD, h1_GS, h1_NO, h1_NL, h1_LP,
     by rw [h1_Fr _ ⟨by decide, by decide, by decide, by decide,
          (hCmNeT _ (by decide) 6).symm, (hCmNeT _ (by decide) 6).symm, (hCmNeT _ (by decide) 6).symm,
          (hCmNeT _ (by decide) 6).symm, (hCmNeT _ (by decide) 6).symm, (hCmNeT _ (by decide) 6).symm⟩, hP_T6],
     h1_T10, h1_T11, h1_SP, h1_B2.trans hP_B2, h1_C1.trans hP_C1,
     fun a ⟨hApp, h6, h7, h8, h9, h10, h11, h12, hcm⟩ => by
       rw [h1_Fr a ⟨hApp, h10, h11, h12,
             fun h => hcm ⟨by omega, by unfold CmOff.MAX_DEG at *; omega⟩,
             fun h => hcm ⟨by omega, by unfold CmOff.QD at *; omega⟩,
             fun h => hcm ⟨by omega, by unfold CmOff.LKP_GSIZE at *; omega⟩,
             fun h => hcm ⟨by omega, by unfold CmOff.NODE_OFF at *; omega⟩,
             fun h => hcm ⟨by omega, by unfold CmOff.NODE_LEN at *; omega⟩,
             fun h => hcm ⟨by omega, by unfold CmOff.LKP_PREF at *; omega⟩⟩,
           hP_Fr a ⟨hApp, h6, h7, h8, h9, h10, h11, hcm⟩]⟩, hrun1⟩
  rcases hPrepDisj with ⟨h1, h2, h3, h4, h5, h6, h7⟩ | ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  · exact Or.inl ⟨h1, h2, h3, h4, h5,
      by rw [hKeepCmP _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h6],
      by rw [hKeepCmP _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h7]⟩
  · exact Or.inr ⟨h1, h2, h3, h4, h5, h6,
      by rw [hKeepCmP _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h7],
      by rw [hKeepCmP _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h8]⟩

end Phase1ParseCoreProofs

end Cryptix.CertiWHIR.Exec.Hop3Rom

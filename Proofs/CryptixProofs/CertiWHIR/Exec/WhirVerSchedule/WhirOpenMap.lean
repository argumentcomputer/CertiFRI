import CryptixProofs.CertiWHIR.Exec.WhirVerSchedule.WhirLeafFold

/-!
# WHIR Phases 3d–3f Composed Opening & Query Mapping (`WhirOpenMap`)

Composes `phase3d_r0Leaf_spec`, `phase3e_rposLeaf_spec`, `phase3f_fold_spec`,
`sub_verifyMdag_spec`, `mdagTree_leaves_idx_inj`, `query_div_mod_recover`,
`sampleQueryIndicesWith_of_words`, `prunedAuthTreeOfMdag`, and `prunedAuthTree_readAndVerify`
into the single O(1)-composable specification `phase3df_openAndMap_spec` (`pcs.phase3d → pcs.phase3g`)!
-/

set_option autoImplicit false

namespace Cryptix.CertiWHIR.Exec.WhirVerSchedule

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7 Cryptix.CertiWHIR
  Cryptix.CertiWHIR.Ext5Air Cryptix.CertiWHIR.Blake2b512Air Cryptix.CertiWHIR.Hop4Air
  Cryptix.CertiWHIR.Hop3Air Cryptix.CertiWHIR.Exec.Ext5AirSound

section OpenMapFsm

variable {table : Array PhaseEntry} {pubIo : PubIoMap} {memSize : Nat} {tape : FsmTape}

private theorem arr_cons_zero {α : Type _} (x : α) (xs : Array α) (h : 0 < (#[x] ++ xs).size) :
    (#[x] ++ xs)[0]'h = x := by
  simp [Array.getElem_append_left]

private theorem arr_cons_succ {α : Type _} (x : α) (xs : Array α) (j : Nat) (h : j + 1 < (#[x] ++ xs).size) :
    (#[x] ++ xs)[j + 1]'h = xs[j]'(by simp at h; omega) := by
  simp [Array.getElem_append_right]

/-- Zeroes `cosetBuf[0..7]` (`pcs.phase3d + 22 → pcs.phase3d + 25`). -/
private theorem phase3df_zeroCosetBuf {sp : ScheduleParams} {pcs : SubPc}
    (h3d : Phase3dSlices table sp pcs) (hpcs : pcs = SubPc.ofOffset sp.off) :
    ∀ (kRem : Nat) (_hkRem : 0 < kRem ∧ kRem ≤ 8) {fC : Nat} {sC : FsmState},
      sC.st = pcs.phase3d + 22 → sC.e = GoldilocksExt5.zero → sC.a0 = Goldilocks.ofNat (8 - kRem) →
      (∀ j < 8 - kRem, sC.mem (H4MemLayout.cosetBuf + j) = GoldilocksExt5.zero) →
      runWhirVerFsmFuel table pubIo memSize tape fC sC = some true →
      ∃ fC' sC', fC' < fC ∧ sC.step < sC'.step ∧ sC'.st = pcs.phase3d + 25 ∧
        (∀ j < 8, sC'.mem (H4MemLayout.cosetBuf + j) = GoldilocksExt5.zero) ∧
        MemKept sC.mem sC'.mem (fun a => ¬(H4MemLayout.cosetBuf ≤ a ∧ a < H4MemLayout.cosetBuf + 8)) ∧
        runWhirVerFsmFuel table pubIo memSize tape fC' sC' = some true := by
  have h3dLt : pcs.phase3d + 86 < Goldilocks.order := by
    subst hpcs; unfold SubPc.ofOffset ScheduleParams.off; cases sp.isBridged <;> decide
  intro kRem; induction kRem with
  | zero => intro hk; exfalso; omega
  | succ kr ihk =>
    intro hkle fC sC hstC heC ha0C hzC hrC
    set j0 : Nat := 8 - (kr + 1)
    have haN : sC.a0.toNat = j0 := by rw [ha0C]; exact gl_toNat_ofNat_lt (by unfold Goldilocks.order; omega)
    obtain ⟨_, fa, hfa, hra⟩ := elim_storeE_idx (by rw [hstC]; ps_at h3d.hCosZ, 2)
      (by rw [haN]; unfold H4MemLayout.cosetBuf Goldilocks.order; omega) hrC
    obtain ⟨fb, hfb, hrb⟩ := elim_addA0 (by ps_at h3d.hCosZ, 3) hra; dsimp only at hrb
    have haNext : sC.a0.add (Goldilocks.ofNat 1) = Goldilocks.ofNat (j0 + 1) := by rw [ha0C, gl_ofNat_add]
    cases kr with
    | zero =>
      obtain ⟨fc, hfc, hrc⟩ := elim_brEq_taken (by ps_at h3d.hCosZ, 4) (by omega) (by exact haNext) hrb
      obtain ⟨sC', hsC', hrc⟩ : ∃ sC', sC' = _ ∧ runWhirVerFsmFuel table pubIo memSize tape fc sC' = some true := ⟨_, rfl, hrc⟩
      exact ⟨fc, sC', by omega, by rw [hsC']; dsimp only; omega, by rw [hsC'],
        fun j hj => by rw [hsC']; dsimp only; rw [haN]; by_cases hje : j = j0; · subst hje; rw [mw_eq, heC]
                       · rw [mw_ne (by omega)]; exact hzC j (by omega),
        fun a ha => by rw [hsC']; dsimp only; rw [haN, mw_ne (by omega)], hrc⟩
    | succ kr' =>
      obtain ⟨fc, hfc, hrc⟩ := elim_brEq_notTaken (by ps_at h3d.hCosZ, 4) (by omega)
        (by rw [haNext]; exact gl_ofNat_ne_of_ne (by unfold Goldilocks.order; omega) (by decide) (by omega)) hrb
      dsimp only at hrc
      obtain ⟨sNext, hsNext, hrc⟩ : ∃ sNext, sNext = _ ∧ runWhirVerFsmFuel table pubIo memSize tape fc sNext = some true := ⟨_, rfl, hrc⟩
      obtain ⟨fC', sC', hfC', hstepC', hstC', hzC', hkC', hrC'⟩ :=
        ihk (sC := sNext) (by omega) (by rw [hsNext]) (by rw [hsNext]; exact heC)
          (by rw [hsNext]; dsimp only; rw [haNext]; congr 1; omega)
          (fun j hj => by rw [hsNext]; dsimp only; rw [haN]; by_cases hje : j = j0; · subst hje; rw [mw_eq, heC]
                          · rw [mw_ne (by omega)]; exact hzC j (by omega)) hrc
      exact ⟨fC', sC', by omega, by rw [hsNext] at hstepC'; dsimp only at hstepC'; omega, hstC', hzC',
        fun a ha => by rw [hkC' a ha, hsNext]; dsimp only; rw [haN, mw_ne (by omega)], hrC'⟩

/-- Single iteration of `whir_u_loop` (`pcs.phase3d + 8 → pcs.phase3d + 8`): reads `leafIdx0`,
stores `leafTag[u0]`, hashes leaf (`r = 0` or `r > 0`), folds coset, writes `nodes[u0]` and increments `i0`. -/
private theorem phase3df_uStep {sp : ScheduleParams} {pcs : SubPc} {r nU u0 fL : Nat}
    {batchGamma : GoldilocksExt5} {roundAlphas : Array GoldilocksExt5} {sL : FsmState}
    (hs : ScheduleSlices table sp pcs) (h3d : Phase3dSlices table sp pcs) (h3f : Phase3fSlices table sp pcs)
    (hpcs : pcs = SubPc.ofOffset sp.off)
    (hk3 : sp.p.foldingFactor = 3)
    (hndLt : sp.L.nodes + 4096 < Goldilocks.order)
    (hnULt : nU ≤ sp.L.maxQueries) (hnU4096 : nU ≤ 4096) (hu0LtN : u0 < nU) (hrLt : r < 8)
    (hrASz : roundAlphas.size = 3)
    (hstL : sL.st = pcs.phase3d + 8)
    (hnextL : B2NextHOk sL) (hscL : StartupConstsMem sL.mem sp.p sp.isBridged)
    (hbtL : BitrevTablesMem sL.mem sp.p.foldingFactor)
    (hnUL : sL.mem H4MemLayout.nUnique = GoldilocksExt5.embed (Goldilocks.ofNat nU))
    (hi0L : (sL.mem H4MemLayout.i0).c0 = Goldilocks.ofNat u0)
    (hrCurL : sL.mem H4MemLayout.rCur = GoldilocksExt5.embed (Goldilocks.ofNat r))
    (hbgL : sL.mem H4MemLayout.batchGamma = batchGamma)
    (hrAL : MemHasExt5Array sL.mem H4MemLayout.roundAlphas roundAlphas)
    (hrL : runWhirVerFsmFuel table pubIo memSize tape fL sL = some true) :
    ∃ (leafIdx0 : Goldilocks) (pay0 : ByteArray) (comb0 : Array GoldilocksExt5)
      (hLeaf0 fP : Nat) (sP : FsmState),
      comb0.size = 8 ∧ hLeaf0 < 2 ^ 60 ∧ fP < fL ∧ sL.step < sP.step ∧ sP.st = pcs.phase3d + 8 ∧
      B2NextHOk sP ∧ StartupConstsMem sP.mem sp.p sp.isBridged ∧ BitrevTablesMem sP.mem sp.p.foldingFactor ∧
      (sP.mem H4MemLayout.i0).c0 = Goldilocks.ofNat (u0 + 1) ∧
      sP.mem (sp.L.nodes + u0) = ⟨Goldilocks.one, Goldilocks.ofNat hLeaf0, Goldilocks.zero, leafIdx0, Goldilocks.zero⟩ ∧
      sP.mem (sp.L.leafTag + u0) = ⟨Goldilocks.ofNat (r + 1), leafIdx0, Goldilocks.zero, Goldilocks.zero, Goldilocks.zero⟩ ∧
      tape.b2Table hLeaf0 = Blake2bDomain.whirLeaf.hashBytes pay0 ∧
      pay0.size = (if r == 0 then 20 * 8 * 8 else 8 * 40) ∧
      (if r == 0 then ∃ cols, decodeBaseColsLeaf pay0 20 8 = some cols ∧ combineBaseColsLeaf cols batchGamma 8 = some comb0
       else decodeExt5Leaf pay0 8 = some comb0) ∧
      (∀ (ll : Nat), ll ≤ 29 → leafIdx0.toNat < 2 ^ ll →
        ∃ (xLeaf leafYBase : Goldilocks) (leafFv : GoldilocksExt5),
          cosetLeafPoint (ll + 3) ll leafIdx0.toNat = some xLeaf ∧
          foldCosetLeaf comb0 xLeaf roundAlphas = some (leafFv, leafYBase) ∧
          sP.mem (sp.L.leafFv + u0) = leafFv ∧
          sP.mem (sp.L.leafY + u0) = GoldilocksExt5.embed leafYBase) ∧
      MemKept sL.mem sP.mem (fun a => a ≠ H4MemLayout.raL0 ∧ a ≠ H4MemLayout.arg0 ∧
        a ≠ H4MemLayout.arg1 ∧ a ≠ H4MemLayout.arg2 ∧ a ≠ H4MemLayout.b2NextH ∧
        a ≠ H4MemLayout.b2HCur ∧ a ≠ H4MemLayout.b2PairId ∧ a ≠ H4MemLayout.t0 ∧
        a ≠ H4MemLayout.t2 ∧ a ≠ H4MemLayout.t3 ∧ a ≠ H4MemLayout.t4 ∧ a ≠ H4MemLayout.t5 ∧
        a ≠ H4MemLayout.t6 ∧ a ≠ H4MemLayout.t7 ∧ a ≠ H4MemLayout.i0 ∧ a ≠ H4MemLayout.i1 ∧
        a ≠ H4MemLayout.i2 ∧ a ≠ H4MemLayout.xCur ∧
        ¬(H4MemLayout.cosetBuf ≤ a ∧ a < H4MemLayout.cosetBuf + 8) ∧
        ¬(H4MemLayout.leafVals ≤ a ∧ a < H4MemLayout.leafVals + 40) ∧
        a ≠ sp.L.leafTag + u0 ∧ a ≠ sp.L.leafFv + u0 ∧ a ≠ sp.L.leafY + u0 ∧ a ≠ sp.L.nodes + u0) ∧
      runWhirVerFsmFuel table pubIo memSize tape fP sP = some true := by
  have h3dLt : pcs.phase3d + 86 < Goldilocks.order := by
    subst hpcs; unfold SubPc.ofOffset ScheduleParams.off; cases sp.isBridged <;> decide
  have h3fLt : pcs.phase3f + 102 < Goldilocks.order := by
    subst hpcs; unfold SubPc.ofOffset ScheduleParams.off; cases sp.isBridged <;> decide
  have h3eLt : pcs.phase3e < Goldilocks.order := by
    subst hpcs; unfold SubPc.ofOffset ScheduleParams.off; cases sp.isBridged <;> decide
  have hlt1804 : 1804 ≤ sp.L.leafTag := by
    unfold H4MemLayout.leafTag H4MemLayout.roundFvs H4MemLayout.roundYs H4MemLayout.queries
      H4MemLayout.residual H4MemLayout.maxResidual H4MemLayout.gluedStart
      H4MemLayout.gluedY H4MemLayout.gluedCoeff H4MemLayout.maxGlued; omega
  have hfv1804 : 1804 ≤ sp.L.leafFv := by unfold H4MemLayout.leafFv; omega
  have hly1804 : 1804 ≤ sp.L.leafY := by unfold H4MemLayout.leafY; omega
  have hnd3468 := nodes_ge_3468 sp.L
  have hu0Lt : u0 < sp.L.maxQueries := by omega
  have htagNeFv0 : sp.L.leafTag + u0 ≠ sp.L.leafFv + u0 := by unfold H4MemLayout.leafFv; omega
  have htagNeLy0 : sp.L.leafTag + u0 ≠ sp.L.leafY + u0 := by unfold H4MemLayout.leafY H4MemLayout.leafFv; omega
  have htagNeNd0 : sp.L.leafTag + u0 ≠ sp.L.nodes + u0 := by unfold H4MemLayout.nodes H4MemLayout.leafY H4MemLayout.leafFv; omega
  have hu0N : (sL.mem H4MemLayout.i0).c0.toNat = u0 := by
    rw [hi0L]; exact gl_toNat_ofNat_lt (by unfold Goldilocks.order; omega)
  -- `b+8..19`: read `leafIdx0 := witA0`, store `t0` & `leafTag[u0]`:
  obtain ⟨_, f1, hf1, hr1⟩ := elim_loadE_abs (by rw [hstL]; ps_at h3d.hULoop, 2) (gl_lt_order_of_le_65536 (by decide)) hrL
  obtain ⟨_, f2, hf2, hr2⟩ := elim_subMem_abs (by ps_at h3d.hULoop, 3) (gl_lt_order_of_le_65536 (by decide)) hr1; dsimp only at hr2
  obtain ⟨f3, hf3, hr3⟩ := elim_getE0 (by ps_at h3d.hULoop, 4) hr2; dsimp only at hr3
  have hdNe : ((sL.mem H4MemLayout.nUnique).sub (sL.mem H4MemLayout.i0)).c0 ≠ Goldilocks.ofNat 0 := by
    unfold GoldilocksExt5.sub; dsimp only; rw [hnUL, hi0L]
    exact gl_sub_ofNat_ne_zero (by unfold Goldilocks.order; omega) (by unfold Goldilocks.order; omega) (by omega)
  obtain ⟨f4, hf4, hr4⟩ := elim_brEq_notTaken (by ps_at h3d.hULoop, 5) (by omega) hdNe hr3
  obtain ⟨f5, hf5, hr5⟩ := elim_witA0 (by ps_at h3d.hULoop, 6) hr4; dsimp only at hr5
  set leafIdx0 : Goldilocks := tape.witScalar (sL.step + 4)
  obtain ⟨_, f6, hf6, hr6⟩ := elim_storeA0_abs (by ps_at h3d.hULoop, 7) (gl_lt_order_of_le_65536 (by decide)) hr5; dsimp only at hr6
  rw [show Goldilocks.ofNat 0 = Goldilocks.zero from rfl, gl_add_zero] at hr6
  obtain ⟨f7, hf7, hr7⟩ := elim_setE0 (by ps_at h3d.hULoop, 8) hr6; dsimp only at hr7
  obtain ⟨_, f8, hf8, hr8⟩ := elim_mulMem_abs (by ps_at h3d.hULoop, 9) (gl_lt_order_of_le_65536 (by decide)) hr7; dsimp only at hr8
  obtain ⟨_, f9, hf9, hr9⟩ := elim_addMem_abs (by ps_at h3d.hULoop, 10) (gl_lt_order_of_le_65536 (by decide)) hr8; dsimp only at hr9
  obtain ⟨_, f10, hf10, hr10⟩ := elim_addMem_abs (by ps_at h3d.hULoop, 11) (gl_lt_order_of_le_65536 (by decide)) hr9; dsimp only at hr10
  obtain ⟨_, f11, hf11, hr11⟩ := elim_loadA0_abs (by ps_at h3d.hStTag, 0) (gl_lt_order_of_le_65536 (by decide)) hr10; dsimp only at hr11
  obtain ⟨_, f12, hf12, hr12⟩ := elim_storeE_idx (by ps_at h3d.hStTag, 1)
    (by dsimp only; rw [mw_ne (by decide), hu0N]; unfold H4MemLayout.nodes H4MemLayout.leafY H4MemLayout.leafFv at hndLt; omega) hr11
  dsimp only at hr12
  have htag0 : (((GoldilocksExt5.embed leafIdx0).mul (memWrite sL.mem H4MemLayout.t0
      (GoldilocksExt5.embed leafIdx0) H4MemLayout.constExtX)).add
      (memWrite sL.mem H4MemLayout.t0 (GoldilocksExt5.embed leafIdx0) H4MemLayout.rCur)).add
      (memWrite sL.mem H4MemLayout.t0 (GoldilocksExt5.embed leafIdx0) H4MemLayout.constOne) =
      ⟨Goldilocks.ofNat (r + 1), leafIdx0, Goldilocks.zero, Goldilocks.zero, Goldilocks.zero⟩ := by
    rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), hscL.2.1, hrCurL, startupConstsMem_constOne hscL,
      ext5_mul_extX]
    unfold GoldilocksExt5.embed GoldilocksExt5.add
    simp only [gl_zero_add, gl_add_zero, show Goldilocks.one = Goldilocks.ofNat 1 from rfl, gl_ofNat_add]
  rw [mw_ne (by decide), hu0N, htag0] at hr12
  -- `b+20..24`: zero `cosetBuf[0..7]`
  obtain ⟨_, f13, hf13, hr13⟩ := elim_loadE_abs (by ps_at h3d.hCosZ, 0) (gl_lt_order_of_le_65536 (by decide)) hr12; dsimp only at hr13
  obtain ⟨f14, hf14, hr14⟩ := elim_setA0 (by ps_at h3d.hCosZ, 1) hr13; dsimp only at hr14
  obtain ⟨f15, s15, hf15, hstep15, hst15, hcos15, hk15, hr15⟩ :=
    phase3df_zeroCosetBuf h3d hpcs 8 ⟨by omega, le_refl _⟩ rfl
      (by dsimp only; rw [mw_ne (by unfold H4MemLayout.constZero; omega), mw_ne (by decide), hscL.1])
      rfl (fun _ h => by omega) hr14
  have hkeep15 : MemKept sL.mem s15.mem (fun a => a ≠ H4MemLayout.t0 ∧ a ≠ sp.L.leafTag + u0 ∧
      ¬(H4MemLayout.cosetBuf ≤ a ∧ a < H4MemLayout.cosetBuf + 8)) := fun a ha => by
    rw [hk15 a ha.2.2]; dsimp only; rw [mw_ne ha.2.1, mw_ne ha.1]
  -- `b+25..26`: branch `rCur == 0` → `phase3d_r0Leaf_spec` vs `phase3e_rposLeaf_spec`!
  obtain ⟨_, f16, hf16, hr16⟩ := elim_loadA0_abs (by rw [hst15]; ps_at h3d.hCosZ, 5) (gl_lt_order_of_le_65536 (by decide)) hr15
  obtain ⟨s16, hs16, hr16⟩ : ∃ s16, s16 = _ ∧ runWhirVerFsmFuel table pubIo memSize tape f16 s16 = some true := ⟨_, rfl, hr16⟩
  have hsc15 : StartupConstsMem s15.mem sp.p sp.isBridged :=
    startupConstsMem_preserved hscL (fun a ha => hkeep15 a
      ⟨by unfold H4MemLayout.raL0 H4MemLayout.t0 at *; omega, by unfold H4MemLayout.raL0 at *; omega,
       by unfold H4MemLayout.raL0 H4MemLayout.cosetBuf at *; omega⟩)
  have hrCur15 : (s15.mem H4MemLayout.rCur).c0 = Goldilocks.ofNat r := by
    rw [hkeep15 _ ⟨by decide, by unfold H4MemLayout.rCur; omega, by unfold H4MemLayout.rCur H4MemLayout.cosetBuf; omega⟩, hrCurL]; rfl
  have hhashRes : ∃ (pay0 : ByteArray) (comb0 : Array GoldilocksExt5) (hLeaf0 fH : Nat) (sH : FsmState),
      comb0.size = 8 ∧ hLeaf0 < 2 ^ 60 ∧ fH < f16 ∧ s15.step < sH.step ∧ sH.st = pcs.phase3f ∧
      pay0.size = (if r == 0 then 20 * 8 * 8 else 8 * 40) ∧
      (if r == 0 then ∃ cols, decodeBaseColsLeaf pay0 20 8 = some cols ∧ combineBaseColsLeaf cols batchGamma 8 = some comb0
       else decodeExt5Leaf pay0 8 = some comb0) ∧
      tape.b2Table hLeaf0 = Blake2bDomain.whirLeaf.hashBytes pay0 ∧
      (sH.mem H4MemLayout.t6).c0 = Goldilocks.ofNat hLeaf0 ∧
      MemHasExt5Array sH.mem H4MemLayout.cosetBuf comb0 ∧
      B2NextHOk sH ∧
      MemKept s15.mem sH.mem (fun a => a ≠ H4MemLayout.b2NextH ∧ a ≠ H4MemLayout.b2HCur ∧
        a ≠ H4MemLayout.b2PairId ∧ a ≠ H4MemLayout.t5 ∧ a ≠ H4MemLayout.t6 ∧ a ≠ H4MemLayout.t7 ∧
        a ≠ H4MemLayout.i1 ∧ a ≠ H4MemLayout.i2 ∧
        ¬(H4MemLayout.cosetBuf ≤ a ∧ a < H4MemLayout.cosetBuf + 8) ∧
        ¬(H4MemLayout.leafVals ≤ a ∧ a < H4MemLayout.leafVals + 40)) ∧
      runWhirVerFsmFuel table pubIo memSize tape fH sH = some true := by
    by_cases hr0 : r = 0
    · obtain ⟨f17, hf17, hr17⟩ := elim_brEq_taken (by rw [hs16]; ps_at h3d.hCosZ, 6) (by omega)
        (by rw [hs16]; dsimp only; rw [hrCur15, hr0]) hr16
      obtain ⟨s17, hs17, hr17⟩ : ∃ s17, s17 = _ ∧ runWhirVerFsmFuel table pubIo memSize tape f17 s17 = some true := ⟨_, rfl, hr17⟩
      have hmem17 : s17.mem = s15.mem := by rw [hs17, hs16]
      obtain ⟨cols, comb0, hLeaf0, fH, sH, _, _, hcombSz, hfH, hstepH, hstH, hhLt, hdec, hcomb, hhash, ht6H, hcosH, hnextH, hkH, hrH⟩ :=
        phase3d_r0Leaf_spec h3d hpcs (by rw [hs17])
          (b2NextHOk_preserved hnextL (by rw [hs17, hs16]; dsimp only at hstep15 ⊢; omega)
            (by rw [hmem17]; exact hkeep15 _ ⟨by decide, by unfold H4MemLayout.b2NextH; omega,
              by unfold H4MemLayout.b2NextH H4MemLayout.cosetBuf; omega⟩))
          (by rw [hmem17]; exact hsc15)
          (by rw [hmem17, hkeep15 _ ⟨by decide, by unfold H4MemLayout.batchGamma; omega,
            by unfold H4MemLayout.batchGamma H4MemLayout.cosetBuf; omega⟩, hbgL])
          (by rw [hmem17]; exact hcos15) hr17
      refine ⟨r0PayloadOfCols cols, comb0, hLeaf0, fH, sH, hcombSz, hhLt, by omega,
        by rw [hs17, hs16] at hstepH; dsimp only at hstepH; omega, hstH, ?_, ?_, hhash, ht6H, hcosH, hnextH,
        fun a ha => by rw [← hmem17]; exact hkH a ⟨ha.1, ha.2.1, ha.2.2.1, ha.2.2.2.1, ha.2.2.2.2.1, ha.2.2.2.2.2.1,
          ha.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.2.1⟩, hrH⟩
      · simp only [hr0, beq_self_eq_true, ↓reduceIte]; exact r0PayloadOfCols_size cols
      · simp only [hr0, beq_self_eq_true, ↓reduceIte]; exact ⟨cols, hdec, hcomb⟩
    · obtain ⟨f17, hf17, hr17⟩ := elim_brEq_notTaken (by rw [hs16]; ps_at h3d.hCosZ, 6) (by omega)
        (by rw [hs16]; dsimp only; rw [hrCur15]; exact gl_ofNat_ne_of_ne (by unfold Goldilocks.order; omega) (by decide) hr0) hr16
      obtain ⟨s17, hs17, hr17⟩ : ∃ s17, s17 = _ ∧ runWhirVerFsmFuel table pubIo memSize tape f17 s17 = some true := ⟨_, rfl, hr17⟩
      have hmem17 : s17.mem = s15.mem := by rw [hs17, hs16]
      obtain ⟨vals, hLeaf0, fH, sH, hvalsSz, hfH, hstepH, hstH, hhLt, hdec, hhash, ht6H, hcosH, hnextH, hkH, hrH⟩ :=
        phase3e_rposLeaf_spec hs hpcs (by rw [hs17])
          (b2NextHOk_preserved hnextL (by rw [hs17, hs16]; dsimp only at hstep15 ⊢; omega)
            (by rw [hmem17]; exact hkeep15 _ ⟨by decide, by unfold H4MemLayout.b2NextH; omega,
              by unfold H4MemLayout.b2NextH H4MemLayout.cosetBuf; omega⟩))
          (by rw [hmem17]; exact hsc15) hr17
      refine ⟨rposPayloadOfVals vals, vals, hLeaf0, fH, sH, hvalsSz, hhLt, by omega,
        by rw [hs17, hs16] at hstepH; dsimp only at hstepH; omega, hstH, ?_, ?_, hhash, ht6H, hcosH, hnextH,
        fun a ha => by rw [← hmem17]; exact hkH a ha, hrH⟩
      · simp only [beq_false_of_ne hr0, Bool.false_eq_true, ↓reduceIte]; exact rposPayloadOfVals_size vals
      · simp only [beq_false_of_ne hr0, Bool.false_eq_true, ↓reduceIte]; exact hdec
  obtain ⟨pay0, comb0, hLeaf0, fH, sH, hcombSz, hhLeafLt, hfH, hstepH, hstH, hpaySz, hpayDec,
    hhash0, ht6H, hcosH, hnextH, hkH, hrH⟩ := hhashRes
  have hscH : StartupConstsMem sH.mem sp.p sp.isBridged :=
    startupConstsMem_preserved hsc15 (fun a ha => hkH a ⟨by unfold H4MemLayout.raL0 H4MemLayout.b2NextH at *; omega,
      by unfold H4MemLayout.raL0 H4MemLayout.b2HCur at *; omega, by unfold H4MemLayout.raL0 H4MemLayout.b2PairId at *; omega,
      by unfold H4MemLayout.raL0 H4MemLayout.t5 at *; omega, by unfold H4MemLayout.raL0 H4MemLayout.t6 at *; omega,
      by unfold H4MemLayout.raL0 H4MemLayout.t7 at *; omega, by unfold H4MemLayout.raL0 H4MemLayout.i1 at *; omega,
      by unfold H4MemLayout.raL0 H4MemLayout.i2 at *; omega, by unfold H4MemLayout.raL0 H4MemLayout.cosetBuf at *; omega,
      by unfold H4MemLayout.raL0 H4MemLayout.leafVals at *; omega⟩)
  have hbtH : BitrevTablesMem sH.mem sp.p.foldingFactor :=
    bitrevTablesMem_preserved hbtL (fun a ha => by
      rw [hkH a ⟨by unfold H4MemLayout.bitrevT0 H4MemLayout.b2NextH at *; omega,
        by unfold H4MemLayout.bitrevT0 H4MemLayout.b2HCur at *; omega, by unfold H4MemLayout.bitrevT0 H4MemLayout.b2PairId at *; omega,
        by unfold H4MemLayout.bitrevT0 H4MemLayout.t5 at *; omega, by unfold H4MemLayout.bitrevT0 H4MemLayout.t6 at *; omega,
        by unfold H4MemLayout.bitrevT0 H4MemLayout.t7 at *; omega, by unfold H4MemLayout.bitrevT0 H4MemLayout.i1 at *; omega,
        by unfold H4MemLayout.bitrevT0 H4MemLayout.i2 at *; omega, by unfold H4MemLayout.bitrevT0 H4MemLayout.cosetBuf at *; omega,
        by unfold H4MemLayout.bitrevT0 H4MemLayout.leafVals at *; omega⟩,
        hkeep15 a ⟨by unfold H4MemLayout.bitrevT0 H4MemLayout.t0 at *; omega, by unfold H4MemLayout.bitrevT3 at *; omega,
          by unfold H4MemLayout.bitrevT0 H4MemLayout.cosetBuf at *; omega⟩])
  -- Phase 3f fold (`pcs.phase3f → pcs.phase3d + 8`):
  obtain ⟨fP, sP, hfP, hstepP, hstP, hndP, hi0P, hnextP, hscP, hbtP, hfoldP, hkP, hrP⟩ :=
    phase3f_fold_spec (u := u0) (hLeaf := hLeaf0) (leafIdx := leafIdx0) (cosetVals := comb0)
      (roundAlphas := roundAlphas) hs h3f hpcs hk3 hndLt hu0Lt (by omega) hhLeafLt hcombSz hrASz
      hstH hnextH hscH hbtH
      (by rw [hkH _ ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
          by unfold H4MemLayout.i0 H4MemLayout.cosetBuf; omega, by unfold H4MemLayout.i0 H4MemLayout.leafVals; omega⟩,
          hkeep15 _ ⟨by decide, by unfold H4MemLayout.i0; omega, by unfold H4MemLayout.i0 H4MemLayout.cosetBuf; omega⟩, hi0L])
      (by rw [hkH _ ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
          by unfold H4MemLayout.t0 H4MemLayout.cosetBuf; omega, by unfold H4MemLayout.t0 H4MemLayout.leafVals; omega⟩,
          hk15 _ (by unfold H4MemLayout.t0 H4MemLayout.cosetBuf; omega)]; dsimp only
          rw [mw_ne (by unfold H4MemLayout.t0; omega), mw_eq]; rfl)
      ht6H hcosH
      (fun j hj => by
        rw [hkH _ ⟨by unfold H4MemLayout.roundAlphas H4MemLayout.b2NextH; omega,
          by unfold H4MemLayout.roundAlphas H4MemLayout.b2HCur; omega, by unfold H4MemLayout.roundAlphas H4MemLayout.b2PairId; omega,
          by unfold H4MemLayout.roundAlphas H4MemLayout.t5; omega, by unfold H4MemLayout.roundAlphas H4MemLayout.t6; omega,
          by unfold H4MemLayout.roundAlphas H4MemLayout.t7; omega, by unfold H4MemLayout.roundAlphas H4MemLayout.i1; omega,
          by unfold H4MemLayout.roundAlphas H4MemLayout.i2; omega, by unfold H4MemLayout.roundAlphas H4MemLayout.cosetBuf; omega,
          by unfold H4MemLayout.roundAlphas H4MemLayout.leafVals; omega⟩,
          hkeep15 _ ⟨by unfold H4MemLayout.roundAlphas H4MemLayout.t0; omega, by unfold H4MemLayout.roundAlphas; omega,
            by unfold H4MemLayout.roundAlphas H4MemLayout.cosetBuf; omega⟩, hrAL j hj]) hrH
  have htagP : sP.mem (sp.L.leafTag + u0) =
      ⟨Goldilocks.ofNat (r + 1), leafIdx0, Goldilocks.zero, Goldilocks.zero, Goldilocks.zero⟩ := by
    rw [hkP _ ⟨by unfold H4MemLayout.raL0; omega, by unfold H4MemLayout.arg0; omega,
        by unfold H4MemLayout.arg1; omega, by unfold H4MemLayout.arg2; omega, by unfold H4MemLayout.t2; omega,
        by unfold H4MemLayout.t3; omega, by unfold H4MemLayout.t4; omega, by unfold H4MemLayout.t5; omega,
        by unfold H4MemLayout.t6; omega, by unfold H4MemLayout.i0; omega, by unfold H4MemLayout.i1; omega,
        by unfold H4MemLayout.i2; omega, by unfold H4MemLayout.xCur; omega, by unfold H4MemLayout.cosetBuf; omega,
        htagNeNd0, htagNeFv0, htagNeLy0⟩,
      hkH _ ⟨by unfold H4MemLayout.b2NextH; omega, by unfold H4MemLayout.b2HCur; omega,
        by unfold H4MemLayout.b2PairId; omega, by unfold H4MemLayout.t5; omega, by unfold H4MemLayout.t6; omega,
        by unfold H4MemLayout.t7; omega, by unfold H4MemLayout.i1; omega, by unfold H4MemLayout.i2; omega,
        by unfold H4MemLayout.cosetBuf; omega, by unfold H4MemLayout.leafVals; omega⟩,
      hk15 _ (by unfold H4MemLayout.cosetBuf; omega)]; dsimp only; rw [mw_eq]
  have hkeepP : MemKept sL.mem sP.mem (fun a => a ≠ H4MemLayout.raL0 ∧ a ≠ H4MemLayout.arg0 ∧
      a ≠ H4MemLayout.arg1 ∧ a ≠ H4MemLayout.arg2 ∧ a ≠ H4MemLayout.b2NextH ∧
      a ≠ H4MemLayout.b2HCur ∧ a ≠ H4MemLayout.b2PairId ∧ a ≠ H4MemLayout.t0 ∧
      a ≠ H4MemLayout.t2 ∧ a ≠ H4MemLayout.t3 ∧ a ≠ H4MemLayout.t4 ∧ a ≠ H4MemLayout.t5 ∧
      a ≠ H4MemLayout.t6 ∧ a ≠ H4MemLayout.t7 ∧ a ≠ H4MemLayout.i0 ∧ a ≠ H4MemLayout.i1 ∧
      a ≠ H4MemLayout.i2 ∧ a ≠ H4MemLayout.xCur ∧
      ¬(H4MemLayout.cosetBuf ≤ a ∧ a < H4MemLayout.cosetBuf + 8) ∧
      ¬(H4MemLayout.leafVals ≤ a ∧ a < H4MemLayout.leafVals + 40) ∧
      a ≠ sp.L.leafTag + u0 ∧ a ≠ sp.L.leafFv + u0 ∧ a ≠ sp.L.leafY + u0 ∧ a ≠ sp.L.nodes + u0) := by
    intro a ⟨hra0, ha0, ha1, ha2, hbn, hbh, hbp, ht0, ht2, ht3, ht4, ht5, ht6, ht7, hi0, hi1, hi2,
      hx, hcos, hlv, hlt, hlf, hly, hnd⟩
    rw [hkP a ⟨hra0, ha0, ha1, ha2, ht2, ht3, ht4, ht5, ht6, hi0, hi1, hi2, hx, hcos, hnd, hlf, hly⟩,
        hkH a ⟨hbn, hbh, hbp, ht5, ht6, ht7, hi1, hi2, hcos, hlv⟩,
        hkeep15 a ⟨ht0, hlt, hcos⟩]
  exact ⟨leafIdx0, pay0, comb0, hLeaf0, fP, sP, hcombSz, hhLeafLt,
    by clear * - hf1 hf2 hf3 hf4 hf5 hf6 hf7 hf8 hf9 hf10 hf11 hf12 hf13 hf14 hf15 hf16 hfH hfP; omega,
    by clear * - hstep15 hstepH hstepP; dsimp only at *; omega,
    hstP, hnextP, hscP, hbtP, hi0P, hndP, htagP, hhash0, hpaySz, hpayDec, hfoldP, hkeepP, hrP⟩

/-- `whir_u_loop` (`pcs.phase3d + 8 → pcs.phase3f + 71`): hashes and folds `nU` unique leaves. -/
private theorem phase3df_uLoop {sp : ScheduleParams} {pcs : SubPc} {r nU fuel : Nat}
    {batchGamma : GoldilocksExt5} {roundAlphas : Array GoldilocksExt5} {s : FsmState}
    (hs : ScheduleSlices table sp pcs) (h3d : Phase3dSlices table sp pcs) (h3f : Phase3fSlices table sp pcs)
    (hpcs : pcs = SubPc.ofOffset sp.off)
    (hk3 : sp.p.foldingFactor = 3)
    (hndLt : sp.L.nodes + 4096 < Goldilocks.order)
    (hnULt : nU ≤ sp.L.maxQueries) (hnU4096 : nU ≤ 4096) (hrLt : r < 8)
    (hrASz : roundAlphas.size = 3)
    (hst : s.st = pcs.phase3d + 8)
    (hnext : B2NextHOk s) (hsc : StartupConstsMem s.mem sp.p sp.isBridged)
    (hbt : BitrevTablesMem s.mem sp.p.foldingFactor)
    (hnd0 : NodesCleared sp.L s.mem)
    (hnU : s.mem H4MemLayout.nUnique = GoldilocksExt5.embed (Goldilocks.ofNat nU))
    (hi0 : s.mem H4MemLayout.i0 = GoldilocksExt5.embed (Goldilocks.ofNat 0))
    (hrCur : s.mem H4MemLayout.rCur = GoldilocksExt5.embed (Goldilocks.ofNat r))
    (hbg : s.mem H4MemLayout.batchGamma = batchGamma)
    (hrAlphas : MemHasExt5Array s.mem H4MemLayout.roundAlphas roundAlphas)
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true) :
    ∃ (leafIdxs : Array Goldilocks) (leafDigs : Array Digest64) (leafPays : Array ByteArray)
      (leafCombs : Array (Array GoldilocksExt5)) (f' : Nat) (s' : FsmState)
      (_hidxSz : leafIdxs.size = nU) (_hdigSz : leafDigs.size = nU)
      (_hpaySz : leafPays.size = nU) (_hcombSz : leafCombs.size = nU),
      f' < fuel ∧ s.step < s'.step ∧ s'.st = pcs.phase3f + 71 ∧
      B2NextHOk s' ∧ StartupConstsMem s'.mem sp.p sp.isBridged ∧ BitrevTablesMem s'.mem sp.p.foldingFactor ∧
      (∀ u, nU ≤ u → u < 4096 → (s'.mem (sp.L.nodes + u)).c0 = Goldilocks.zero) ∧
      (∀ u (hu : u < nU),
        (s'.mem (sp.L.nodes + u)).c0 = Goldilocks.one ∧
        (s'.mem (sp.L.nodes + u)).c2 = Goldilocks.zero ∧
        (s'.mem (sp.L.nodes + u)).c3 = leafIdxs[u]'(by omega) ∧
        tape.b2Table (s'.mem (sp.L.nodes + u)).c1.toNat = leafDigs[u]'(by omega) ∧
        leafDigs[u]'(by omega) = Blake2bDomain.whirLeaf.hashBytes (leafPays[u]'(by omega)) ∧
        (leafPays[u]'(by omega)).size = (if r == 0 then 20 * 8 * 8 else 8 * 40) ∧
        (if r == 0 then
          ∃ cols, decodeBaseColsLeaf (leafPays[u]'(by omega)) 20 8 = some cols ∧
            combineBaseColsLeaf cols batchGamma 8 = some (leafCombs[u]'(by omega))
         else decodeExt5Leaf (leafPays[u]'(by omega)) 8 = some (leafCombs[u]'(by omega))) ∧
        s'.mem (sp.L.leafTag + u) =
          ⟨Goldilocks.ofNat (r + 1), leafIdxs[u]'(by omega), Goldilocks.zero, Goldilocks.zero, Goldilocks.zero⟩ ∧
        (∀ (ll : Nat), ll ≤ 29 → (leafIdxs[u]'(by omega)).toNat < 2 ^ ll →
          ∃ (xLeaf leafYBase : Goldilocks) (leafFv : GoldilocksExt5),
            cosetLeafPoint (ll + 3) ll (leafIdxs[u]'(by omega)).toNat = some xLeaf ∧
            foldCosetLeaf (leafCombs[u]'(by omega)) xLeaf roundAlphas = some (leafFv, leafYBase) ∧
            s'.mem (sp.L.leafFv + u) = leafFv ∧
            s'.mem (sp.L.leafY + u) = GoldilocksExt5.embed leafYBase)) ∧
      MemKept s.mem s'.mem (fun a => a ≠ H4MemLayout.raL0 ∧ a ≠ H4MemLayout.arg0 ∧
        a ≠ H4MemLayout.arg1 ∧ a ≠ H4MemLayout.arg2 ∧ a ≠ H4MemLayout.b2NextH ∧
        a ≠ H4MemLayout.b2HCur ∧ a ≠ H4MemLayout.b2PairId ∧ a ≠ H4MemLayout.t0 ∧
        a ≠ H4MemLayout.t2 ∧ a ≠ H4MemLayout.t3 ∧ a ≠ H4MemLayout.t4 ∧ a ≠ H4MemLayout.t5 ∧
        a ≠ H4MemLayout.t6 ∧ a ≠ H4MemLayout.t7 ∧ a ≠ H4MemLayout.i0 ∧ a ≠ H4MemLayout.i1 ∧
        a ≠ H4MemLayout.i2 ∧ a ≠ H4MemLayout.xCur ∧
        ¬(H4MemLayout.cosetBuf ≤ a ∧ a < H4MemLayout.cosetBuf + 8) ∧
        ¬(H4MemLayout.leafVals ≤ a ∧ a < H4MemLayout.leafVals + 40) ∧
        ¬(sp.L.leafTag ≤ a ∧ a < sp.L.leafTag + nU) ∧
        ¬(sp.L.leafFv ≤ a ∧ a < sp.L.leafFv + nU) ∧
        ¬(sp.L.leafY ≤ a ∧ a < sp.L.leafY + nU) ∧
        ¬(sp.L.nodes ≤ a ∧ a < sp.L.nodes + nU)) ∧
      runWhirVerFsmFuel table pubIo memSize tape f' s' = some true := by
  have h3fLt : pcs.phase3f + 102 < Goldilocks.order := by
    subst hpcs; unfold SubPc.ofOffset ScheduleParams.off; cases sp.isBridged <;> decide
  have hlt1804 : 1804 ≤ sp.L.leafTag := by
    unfold H4MemLayout.leafTag H4MemLayout.roundFvs H4MemLayout.roundYs H4MemLayout.queries
      H4MemLayout.residual H4MemLayout.maxResidual H4MemLayout.gluedStart
      H4MemLayout.gluedY H4MemLayout.gluedCoeff H4MemLayout.maxGlued; omega
  have hfv1804 : 1804 ≤ sp.L.leafFv := by unfold H4MemLayout.leafFv; omega
  have hly1804 : 1804 ≤ sp.L.leafY := by unfold H4MemLayout.leafY; omega
  have hnd3468 := nodes_ge_3468 sp.L
  have htagNeFv : ∀ a b, a < sp.L.maxQueries → b < sp.L.maxQueries → sp.L.leafTag + a ≠ sp.L.leafFv + b := by
    intro a b ha hb; unfold H4MemLayout.leafFv; omega
  have htagNeLy : ∀ a b, a < sp.L.maxQueries → b < sp.L.maxQueries → sp.L.leafTag + a ≠ sp.L.leafY + b := by
    intro a b ha hb; unfold H4MemLayout.leafY H4MemLayout.leafFv; omega
  have htagNeNd : ∀ a b, a < sp.L.maxQueries → sp.L.leafTag + a ≠ sp.L.nodes + b := by
    intro a b ha; unfold H4MemLayout.nodes H4MemLayout.leafY H4MemLayout.leafFv; omega
  have hfvNeLy : ∀ a b, a < sp.L.maxQueries → b < sp.L.maxQueries → sp.L.leafFv + a ≠ sp.L.leafY + b := by
    intro a b ha hb; unfold H4MemLayout.leafY; omega
  have hfvNeNd : ∀ a b, a < sp.L.maxQueries → sp.L.leafFv + a ≠ sp.L.nodes + b := by
    intro a b ha; unfold H4MemLayout.nodes H4MemLayout.leafY; omega
  have hlyNeNd : ∀ a b, a < sp.L.maxQueries → sp.L.leafY + a ≠ sp.L.nodes + b := by
    intro a b ha; unfold H4MemLayout.nodes; omega
  have hloop : ∀ (rem : Nat) (hrem : rem ≤ nU) {fL : Nat} {sL : FsmState},
      sL.st = pcs.phase3d + 8 →
      B2NextHOk sL → StartupConstsMem sL.mem sp.p sp.isBridged → BitrevTablesMem sL.mem sp.p.foldingFactor →
      (∀ u, nU - rem ≤ u → u < 4096 → (sL.mem (sp.L.nodes + u)).c0 = Goldilocks.zero) →
      sL.mem H4MemLayout.nUnique = GoldilocksExt5.embed (Goldilocks.ofNat nU) →
      (sL.mem H4MemLayout.i0).c0 = Goldilocks.ofNat (nU - rem) →
      sL.mem H4MemLayout.rCur = GoldilocksExt5.embed (Goldilocks.ofNat r) →
      sL.mem H4MemLayout.batchGamma = batchGamma →
      MemHasExt5Array sL.mem H4MemLayout.roundAlphas roundAlphas →
      runWhirVerFsmFuel table pubIo memSize tape fL sL = some true →
      ∃ (leafIdxs : Array Goldilocks) (leafDigs : Array Digest64) (leafPays : Array ByteArray)
        (leafCombs : Array (Array GoldilocksExt5)) (fF : Nat) (sF : FsmState)
        (_hidxSz : leafIdxs.size = rem) (_hdigSz : leafDigs.size = rem)
        (_hpaySz : leafPays.size = rem) (_hcombSz : leafCombs.size = rem),
        fF < fL ∧ sL.step < sF.step ∧ sF.st = pcs.phase3f + 71 ∧
        B2NextHOk sF ∧ StartupConstsMem sF.mem sp.p sp.isBridged ∧ BitrevTablesMem sF.mem sp.p.foldingFactor ∧
        (∀ u, nU ≤ u → u < 4096 → (sF.mem (sp.L.nodes + u)).c0 = Goldilocks.zero) ∧
        (∀ j (hj : j < rem),
          let u := nU - rem + j
          (sF.mem (sp.L.nodes + u)).c0 = Goldilocks.one ∧
          (sF.mem (sp.L.nodes + u)).c2 = Goldilocks.zero ∧
          (sF.mem (sp.L.nodes + u)).c3 = leafIdxs[j]'(by omega) ∧
          tape.b2Table (sF.mem (sp.L.nodes + u)).c1.toNat = leafDigs[j]'(by omega) ∧
          leafDigs[j]'(by omega) = Blake2bDomain.whirLeaf.hashBytes (leafPays[j]'(by omega)) ∧
          (leafPays[j]'(by omega)).size = (if r == 0 then 20 * 8 * 8 else 8 * 40) ∧
          (if r == 0 then
            ∃ cols, decodeBaseColsLeaf (leafPays[j]'(by omega)) 20 8 = some cols ∧
              combineBaseColsLeaf cols batchGamma 8 = some (leafCombs[j]'(by omega))
           else decodeExt5Leaf (leafPays[j]'(by omega)) 8 = some (leafCombs[j]'(by omega))) ∧
          sF.mem (sp.L.leafTag + u) =
            ⟨Goldilocks.ofNat (r + 1), leafIdxs[j]'(by omega), Goldilocks.zero, Goldilocks.zero, Goldilocks.zero⟩ ∧
          (∀ (ll : Nat), ll ≤ 29 → (leafIdxs[j]'(by omega)).toNat < 2 ^ ll →
            ∃ (xLeaf leafYBase : Goldilocks) (leafFv : GoldilocksExt5),
              cosetLeafPoint (ll + 3) ll (leafIdxs[j]'(by omega)).toNat = some xLeaf ∧
              foldCosetLeaf (leafCombs[j]'(by omega)) xLeaf roundAlphas = some (leafFv, leafYBase) ∧
              sF.mem (sp.L.leafFv + u) = leafFv ∧
              sF.mem (sp.L.leafY + u) = GoldilocksExt5.embed leafYBase)) ∧
        MemKept sL.mem sF.mem (fun a => a ≠ H4MemLayout.raL0 ∧ a ≠ H4MemLayout.arg0 ∧
          a ≠ H4MemLayout.arg1 ∧ a ≠ H4MemLayout.arg2 ∧ a ≠ H4MemLayout.b2NextH ∧
          a ≠ H4MemLayout.b2HCur ∧ a ≠ H4MemLayout.b2PairId ∧ a ≠ H4MemLayout.t0 ∧
          a ≠ H4MemLayout.t2 ∧ a ≠ H4MemLayout.t3 ∧ a ≠ H4MemLayout.t4 ∧ a ≠ H4MemLayout.t5 ∧
          a ≠ H4MemLayout.t6 ∧ a ≠ H4MemLayout.t7 ∧ a ≠ H4MemLayout.i0 ∧ a ≠ H4MemLayout.i1 ∧
          a ≠ H4MemLayout.i2 ∧ a ≠ H4MemLayout.xCur ∧
          ¬(H4MemLayout.cosetBuf ≤ a ∧ a < H4MemLayout.cosetBuf + 8) ∧
          ¬(H4MemLayout.leafVals ≤ a ∧ a < H4MemLayout.leafVals + 40) ∧
          ¬(sp.L.leafTag + (nU - rem) ≤ a ∧ a < sp.L.leafTag + nU) ∧
          ¬(sp.L.leafFv + (nU - rem) ≤ a ∧ a < sp.L.leafFv + nU) ∧
          ¬(sp.L.leafY + (nU - rem) ≤ a ∧ a < sp.L.leafY + nU) ∧
          ¬(sp.L.nodes + (nU - rem) ≤ a ∧ a < sp.L.nodes + nU)) ∧
        runWhirVerFsmFuel table pubIo memSize tape fF sF = some true := by
    intro rem; induction rem with
    | zero =>
      intro _ fL sL hstL hnextL hscL hbtL hndL hnUL hi0L _ _ _ hrL
      obtain ⟨_, f1, hf1, hr1⟩ := elim_loadE_abs (by rw [hstL]; ps_at h3d.hULoop, 2) (gl_lt_order_of_le_65536 (by decide)) hrL
      obtain ⟨_, f2, hf2, hr2⟩ := elim_subMem_abs (by ps_at h3d.hULoop, 3) (gl_lt_order_of_le_65536 (by decide)) hr1; dsimp only at hr2
      obtain ⟨f3, hf3, hr3⟩ := elim_getE0 (by ps_at h3d.hULoop, 4) hr2; dsimp only at hr3
      have hd0 : ((sL.mem H4MemLayout.nUnique).sub (sL.mem H4MemLayout.i0)).c0 = Goldilocks.ofNat 0 := by
        unfold GoldilocksExt5.sub; dsimp only; rw [hnUL, hi0L, Nat.sub_zero]; exact gl_sub_self _
      obtain ⟨f4, hf4, hr4⟩ := elim_brEq_taken (by ps_at h3d.hULoop, 5) (by omega) hd0 hr3; dsimp only at hr4
      obtain ⟨s4, hs4, hr4⟩ : ∃ s4, s4 = _ ∧ runWhirVerFsmFuel table pubIo memSize tape f4 s4 = some true := ⟨_, rfl, hr4⟩
      exact ⟨#[], #[], #[], #[], f4, s4, rfl, rfl, rfl, rfl, by omega, by rw [hs4]; dsimp only; omega, by rw [hs4],
        b2NextHOk_preserved hnextL (by rw [hs4]; dsimp only; omega) (by rw [hs4]),
        by rw [hs4]; exact hscL, by rw [hs4]; exact hbtL,
        fun u hu1 hu2 => by rw [hs4]; exact hndL u (by omega) hu2, fun _ hj => by omega, fun _ _ => by rw [hs4], hr4⟩
    | succ rem' ih =>
      intro hrle fL sL hstL hnextL hscL hbtL hndL hnUL hi0L hrCurL hbgL hrAL hrL
      set u0 : Nat := nU - (rem' + 1)
      have hu0Lt : u0 < sp.L.maxQueries := by omega
      obtain ⟨leafIdx0, pay0, comb0, hLeaf0, fP, sP, _, hhLeafLt, hfP, hstepP, hstP, hnextP, hscP, hbtP,
        hi0P, hndP, htagP, hhash0, hpaySz, hpayDec, hfoldP, hkeepP, hrP⟩ :=
        phase3df_uStep hs h3d h3f hpcs hk3 hndLt hnULt hnU4096 (by omega) hrLt hrASz
          hstL hnextL hscL hbtL hnUL hi0L hrCurL hbgL hrAL hrL
      have hsafeP : ∀ a, a = H4MemLayout.nUnique ∨ a = H4MemLayout.rCur ∨ a = H4MemLayout.batchGamma ∨
          (H4MemLayout.roundAlphas ≤ a ∧ a < H4MemLayout.roundAlphas + 3) → sP.mem a = sL.mem a := by
        intro a ha
        have hltA : a < 1804 := by
          clear * - ha
          rcases ha with rfl | rfl | rfl | ⟨h1, h2⟩
          · decide
          · decide
          · decide
          · unfold H4MemLayout.roundAlphas at *; omega
        have hcoreA : a ≠ H4MemLayout.raL0 ∧ a ≠ H4MemLayout.arg0 ∧ a ≠ H4MemLayout.arg1 ∧
            a ≠ H4MemLayout.arg2 ∧ a ≠ H4MemLayout.b2NextH ∧ a ≠ H4MemLayout.b2HCur ∧
            a ≠ H4MemLayout.b2PairId ∧ a ≠ H4MemLayout.t0 ∧ a ≠ H4MemLayout.t2 ∧ a ≠ H4MemLayout.t3 ∧
            a ≠ H4MemLayout.t4 ∧ a ≠ H4MemLayout.t5 ∧ a ≠ H4MemLayout.t6 ∧ a ≠ H4MemLayout.t7 ∧
            a ≠ H4MemLayout.i0 ∧ a ≠ H4MemLayout.i1 ∧ a ≠ H4MemLayout.i2 ∧ a ≠ H4MemLayout.xCur ∧
            ¬(H4MemLayout.cosetBuf ≤ a ∧ a < H4MemLayout.cosetBuf + 8) ∧
            ¬(H4MemLayout.leafVals ≤ a ∧ a < H4MemLayout.leafVals + 40) := by
          clear * - ha
          rcases ha with rfl | rfl | rfl | ⟨h1, h2⟩
          · decide
          · decide
          · decide
          · unfold H4MemLayout.roundAlphas H4MemLayout.raL0 H4MemLayout.arg0 H4MemLayout.arg1
              H4MemLayout.arg2 H4MemLayout.b2NextH H4MemLayout.b2HCur H4MemLayout.b2PairId
              H4MemLayout.t0 H4MemLayout.t2 H4MemLayout.t3 H4MemLayout.t4 H4MemLayout.t5
              H4MemLayout.t6 H4MemLayout.t7 H4MemLayout.i0 H4MemLayout.i1 H4MemLayout.i2
              H4MemLayout.xCur H4MemLayout.cosetBuf H4MemLayout.leafVals at *; omega
        exact hkeepP a ⟨hcoreA.1, hcoreA.2.1, hcoreA.2.2.1, hcoreA.2.2.2.1, hcoreA.2.2.2.2.1,
          hcoreA.2.2.2.2.2.1, hcoreA.2.2.2.2.2.2.1, hcoreA.2.2.2.2.2.2.2.1, hcoreA.2.2.2.2.2.2.2.2.1,
          hcoreA.2.2.2.2.2.2.2.2.2.1, hcoreA.2.2.2.2.2.2.2.2.2.2.1, hcoreA.2.2.2.2.2.2.2.2.2.2.2.1,
          hcoreA.2.2.2.2.2.2.2.2.2.2.2.2.1, hcoreA.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hcoreA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hcoreA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hcoreA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hcoreA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hcoreA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hcoreA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
          by clear * - hltA hlt1804; omega, by clear * - hltA hfv1804; omega,
          by clear * - hltA hly1804; omega, by clear * - hltA hnd3468; omega⟩
      have hge1804_core : ∀ a, 1804 ≤ a →
          a ≠ H4MemLayout.raL0 ∧ a ≠ H4MemLayout.arg0 ∧ a ≠ H4MemLayout.arg1 ∧
          a ≠ H4MemLayout.arg2 ∧ a ≠ H4MemLayout.b2NextH ∧ a ≠ H4MemLayout.b2HCur ∧
          a ≠ H4MemLayout.b2PairId ∧ a ≠ H4MemLayout.t0 ∧ a ≠ H4MemLayout.t2 ∧ a ≠ H4MemLayout.t3 ∧
          a ≠ H4MemLayout.t4 ∧ a ≠ H4MemLayout.t5 ∧ a ≠ H4MemLayout.t6 ∧ a ≠ H4MemLayout.t7 ∧
          a ≠ H4MemLayout.i0 ∧ a ≠ H4MemLayout.i1 ∧ a ≠ H4MemLayout.i2 ∧ a ≠ H4MemLayout.xCur ∧
          ¬(H4MemLayout.cosetBuf ≤ a ∧ a < H4MemLayout.cosetBuf + 8) ∧
          ¬(H4MemLayout.leafVals ≤ a ∧ a < H4MemLayout.leafVals + 40) := by
        intro a ha; clear * - ha
        unfold H4MemLayout.raL0 H4MemLayout.arg0 H4MemLayout.arg1 H4MemLayout.arg2
          H4MemLayout.b2NextH H4MemLayout.b2HCur H4MemLayout.b2PairId H4MemLayout.t0 H4MemLayout.t2
          H4MemLayout.t3 H4MemLayout.t4 H4MemLayout.t5 H4MemLayout.t6 H4MemLayout.t7 H4MemLayout.i0
          H4MemLayout.i1 H4MemLayout.i2 H4MemLayout.xCur H4MemLayout.cosetBuf H4MemLayout.leafVals
        omega
      obtain ⟨idxsT, digsT, paysT, combsT, fF, sF, hiSz, hdSz, hpSz, hcSz, hfF, hstepF, hstF,
        hnextF, hscF, hbtF, hndHiF, hslotsT, hkeptF, hrF⟩ :=
        ih (by omega) hstP hnextP hscP hbtP
          (fun u hu1 hu2 => by
            have hc := hge1804_core (sp.L.nodes + u) (by clear * - hnd3468; omega)
            rw [hkeepP _ ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2.1,
              hc.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.1,
              hc.2.2.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.2.2.2.1,
              hc.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
              hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
              hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
              Ne.symm (htagNeNd u0 u hu0Lt), Ne.symm (hfvNeNd u0 u hu0Lt), Ne.symm (hlyNeNd u0 u hu0Lt),
              by clear * - hu1 hrle; omega⟩]
            exact hndL u (by clear * - hu1 hrle; omega) hu2)
          (by rw [hsafeP _ (Or.inl rfl), hnUL])
          (by rw [hi0P]; congr 1; clear * - hrle; omega)
          (by rw [hsafeP _ (Or.inr (Or.inl rfl)), hrCurL])
          (by rw [hsafeP _ (Or.inr (Or.inr (Or.inl rfl))), hbgL])
          (fun j hj => by rw [hsafeP _ (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))), hrAL j hj]) hrP
      have hkeepF_u0 : ∀ a, a = sp.L.nodes + u0 ∨ a = sp.L.leafTag + u0 ∨ a = sp.L.leafFv + u0 ∨ a = sp.L.leafY + u0 →
          sF.mem a = sP.mem a := fun a ha => by
        have haGe : 1804 ≤ a := by
          clear * - ha hlt1804 hfv1804 hly1804 hnd3468
          rcases ha with rfl | rfl | rfl | rfl <;> omega
        have hc := hge1804_core a haGe
        refine hkeptF a ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2.1,
          hc.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.1,
          hc.2.2.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hc.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
          ?_, ?_, ?_, ?_⟩
        · intro h; rcases ha with heq | heq | heq | heq
          · exact absurd (by clear * - h heq; omega) (htagNeNd (a - sp.L.leafTag) u0 (by clear * - h hnULt; omega))
          · clear * - h heq hrle; omega
          · exact absurd (by clear * - h heq; omega) (htagNeFv (a - sp.L.leafTag) u0 (by clear * - h hnULt; omega) hu0Lt)
          · exact absurd (by clear * - h heq; omega) (htagNeLy (a - sp.L.leafTag) u0 (by clear * - h hnULt; omega) hu0Lt)
        · intro h; rcases ha with heq | heq | heq | heq
          · exact absurd (by clear * - h heq; omega) (hfvNeNd (a - sp.L.leafFv) u0 (by clear * - h hnULt; omega))
          · exact absurd (by clear * - h heq; omega) (htagNeFv u0 (a - sp.L.leafFv) hu0Lt (by clear * - h hnULt; omega))
          · clear * - h heq hrle; omega
          · exact absurd (by clear * - h heq; omega) (hfvNeLy (a - sp.L.leafFv) u0 (by clear * - h hnULt; omega) hu0Lt)
        · intro h; rcases ha with heq | heq | heq | heq
          · exact absurd (by clear * - h heq; omega) (hlyNeNd (a - sp.L.leafY) u0 (by clear * - h hnULt; omega))
          · exact absurd (by clear * - h heq; omega) (htagNeLy u0 (a - sp.L.leafY) hu0Lt (by clear * - h hnULt; omega))
          · exact absurd (by clear * - h heq; omega) (hfvNeLy u0 (a - sp.L.leafY) hu0Lt (by clear * - h hnULt; omega))
          · clear * - h heq hrle; omega
        · intro h; rcases ha with heq | heq | heq | heq
          · clear * - h heq hrle; omega
          · exact absurd (by clear * - h heq; omega) (htagNeNd u0 (a - sp.L.nodes) hu0Lt)
          · exact absurd (by clear * - h heq; omega) (hfvNeNd u0 (a - sp.L.nodes) hu0Lt)
          · exact absurd (by clear * - h heq; omega) (hlyNeNd u0 (a - sp.L.nodes) hu0Lt)
      refine ⟨#[leafIdx0] ++ idxsT, #[tape.b2Table hLeaf0] ++ digsT, #[pay0] ++ paysT, #[comb0] ++ combsT,
        fF, sF, by simp [hiSz]; omega, by simp [hdSz]; omega, by simp [hpSz]; omega, by simp [hcSz]; omega,
        by clear * - hfP hfF; omega, by clear * - hstepP hstepF; omega, hstF, hnextF, hscF, hbtF, hndHiF, ?_, ?_, hrF⟩
      · intro j hj
        cases j with
        | zero =>
          simp only [Nat.add_zero, arr_cons_zero]
          have hndF0 : sF.mem (sp.L.nodes + u0) = ⟨Goldilocks.one, Goldilocks.ofNat hLeaf0, Goldilocks.zero, leafIdx0, Goldilocks.zero⟩ := by
            rw [hkeepF_u0 _ (Or.inl rfl), hndP]
          have htagF0 : sF.mem (sp.L.leafTag + u0) = ⟨Goldilocks.ofNat (r + 1), leafIdx0, Goldilocks.zero, Goldilocks.zero, Goldilocks.zero⟩ := by
            rw [hkeepF_u0 _ (Or.inr (Or.inl rfl)), htagP]
          refine ⟨by rw [hndF0], by rw [hndF0], by rw [hndF0],
            by rw [hndF0]; dsimp only; rw [gl_toNat_ofNat_lt (by unfold Goldilocks.order; clear * - hhLeafLt; omega)],
            hhash0, hpaySz, hpayDec, htagF0, fun ll hll hqll => ?_⟩
          obtain ⟨xLeaf, leafYBase, leafFv, hxEq, hflEq, hfvEq, hlyEq⟩ := hfoldP ll hll hqll
          exact ⟨xLeaf, leafYBase, leafFv, hxEq, hflEq,
            by rw [hkeepF_u0 _ (Or.inr (Or.inr (Or.inl rfl))), hfvEq],
            by rw [hkeepF_u0 _ (Or.inr (Or.inr (Or.inr rfl))), hlyEq]⟩
        | succ j' =>
          have hsub : u0 + (j' + 1) = nU - rem' + j' := by clear * - hrle; omega
          simpa only [hsub, arr_cons_succ] using hslotsT j' (by clear * - hj; omega)
      · intro a ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
          h19, h20, h21, h22, h23, h24⟩
        rw [hkeptF a ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
            h19, h20, fun h => h21 ⟨by clear * - hrle h; omega, h.2⟩,
            fun h => h22 ⟨by clear * - hrle h; omega, h.2⟩,
            fun h => h23 ⟨by clear * - hrle h; omega, h.2⟩,
            fun h => h24 ⟨by clear * - hrle h; omega, h.2⟩⟩,
          hkeepP a ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
            h19, h20, fun h => h21 ⟨by clear * - hrle h; omega, by clear * - hrle h; omega⟩,
            fun h => h22 ⟨by clear * - hrle h; omega, by clear * - hrle h; omega⟩,
            fun h => h23 ⟨by clear * - hrle h; omega, by clear * - hrle h; omega⟩,
            fun h => h24 ⟨by clear * - hrle h; omega, by clear * - hrle h; omega⟩⟩]
  simpa only [Nat.sub_self, Nat.zero_add, Nat.add_zero] using
    hloop nU (le_refl _) hst hnext hsc hbt (fun u _ hu => hnd0 u hu) hnU
      (by rw [Nat.sub_self, hi0]; rfl) hrCur hbg hrAlphas hrun

/-- Single iteration of `whir_map_loop` (`pcs.phase3f + 73 → pcs.phase3f + 73`). -/
private theorem phase3df_mapStep {sp : ScheduleParams} {pcs : SubPc} {r qCount nU i0V fL : Nat}
    {leafIdxs : Array Goldilocks} {s sL : FsmState}
    (hs : ScheduleSlices table sp pcs) (h3f : Phase3fSlices table sp pcs)
    (hpcs : pcs = SubPc.ofOffset sp.off)
    (hnoAlias : NoLeafAlias table pubIo memSize tape sp.L pcs)
    (hndLt : sp.L.nodes + 4096 < Goldilocks.order)
    (hqLe : qCount ≤ sp.L.maxQueries) (_hnULe : nU ≤ sp.L.maxQueries) (hi0Lt : i0V < qCount) (hrLt : r < 8)
    (hidxSz : leafIdxs.size = nU)
    (hstL : sL.st = pcs.phase3f + 73)
    (hsc : StartupConstsMem s.mem sp.p sp.isBridged)
    (hrCur : s.mem H4MemLayout.rCur = GoldilocksExt5.embed (Goldilocks.ofNat r))
    (hrQ : s.mem H4MemLayout.rCurQ = GoldilocksExt5.embed (Goldilocks.ofNat qCount))
    (hi0L : (sL.mem H4MemLayout.i0).c0 = Goldilocks.ofNat i0V)
    (hqEmb : ∀ i < qCount, ∃ qg, s.mem (H4MemLayout.queries + i) = GoldilocksExt5.embed qg)
    (htagU : ∀ u (hu : u < nU), s.mem (sp.L.leafTag + u) =
      ⟨Goldilocks.ofNat (r + 1), leafIdxs[u]'(by omega), Goldilocks.zero, Goldilocks.zero, Goldilocks.zero⟩)
    (htagHi : ∀ u, nU ≤ u → u < sp.L.maxQueries → ∃ k ≤ r, (s.mem (sp.L.leafTag + u)).c0 = Goldilocks.ofNat k)
    (hkpL : MemKept s.mem sL.mem (fun a => a ≠ H4MemLayout.i0 ∧ a ≠ H4MemLayout.t0 ∧ a ≠ H4MemLayout.t1 ∧
      ¬(sp.L.roundFvs ≤ a ∧ a < sp.L.roundFvs + i0V) ∧
      ¬(sp.L.roundYs ≤ a ∧ a < sp.L.roundYs + i0V)))
    (hrL : runWhirVerFsmFuel table pubIo memSize tape fL sL = some true) :
    ∃ (slot0 f27 : Nat) (s27 : FsmState) (_hsl : slot0 < nU),
      f27 < fL ∧ sL.step < s27.step ∧ s27.st = pcs.phase3f + 73 ∧
      (s27.mem H4MemLayout.i0).c0 = Goldilocks.ofNat (i0V + 1) ∧
      s.mem (H4MemLayout.queries + i0V) = GoldilocksExt5.embed (leafIdxs[slot0]'(by omega)) ∧
      s27.mem (sp.L.roundFvs + i0V) = s.mem (sp.L.leafFv + slot0) ∧
      s27.mem (sp.L.roundYs + i0V) = s.mem (sp.L.leafY + slot0) ∧
      MemKept sL.mem s27.mem (fun a => a ≠ H4MemLayout.i0 ∧ a ≠ H4MemLayout.t0 ∧ a ≠ H4MemLayout.t1 ∧
        a ≠ sp.L.roundFvs + i0V ∧ a ≠ sp.L.roundYs + i0V) ∧
      runWhirVerFsmFuel table pubIo memSize tape f27 s27 = some true := by
  have h3fLt : pcs.phase3f + 102 < Goldilocks.order := by
    subst hpcs; unfold SubPc.ofOffset ScheduleParams.off; cases sp.isBridged <;> decide
  have hfailLt : pcs.failPc < Goldilocks.order := by
    subst hpcs; unfold SubPc.ofOffset ScheduleParams.off; cases sp.isBridged <;> decide
  have hmqLt : sp.L.maxQueries < Goldilocks.order := by
    unfold H4MemLayout.nodes H4MemLayout.leafY H4MemLayout.leafFv H4MemLayout.leafTag
      H4MemLayout.roundFvs H4MemLayout.roundYs at hndLt; omega
  have hfail := scheduleSlices_isFailTrap hs
  have hq1804 : 1804 ≤ H4MemLayout.queries := by
    unfold H4MemLayout.queries H4MemLayout.residual H4MemLayout.maxResidual H4MemLayout.gluedStart
      H4MemLayout.gluedY H4MemLayout.gluedCoeff H4MemLayout.maxGlued; omega
  have hry1804 : 1804 ≤ sp.L.roundYs := by
    unfold H4MemLayout.roundYs H4MemLayout.queries H4MemLayout.residual H4MemLayout.maxResidual
      H4MemLayout.gluedStart H4MemLayout.gluedY H4MemLayout.gluedCoeff H4MemLayout.maxGlued; omega
  have hrf1804 : 1804 ≤ sp.L.roundFvs := by unfold H4MemLayout.roundFvs; omega
  have hqNeRy : ∀ i j, i < sp.L.maxQueries → j < sp.L.maxQueries → H4MemLayout.queries + i ≠ sp.L.roundYs + j := by
    intro i j hi hj; unfold H4MemLayout.roundYs; omega
  have hqNeRf : ∀ i j, i < sp.L.maxQueries → j < sp.L.maxQueries → H4MemLayout.queries + i ≠ sp.L.roundFvs + j := by
    intro i j hi hj; unfold H4MemLayout.roundFvs H4MemLayout.roundYs; omega
  have hryNeRf : ∀ i j, i < sp.L.maxQueries → j < sp.L.maxQueries → sp.L.roundYs + i ≠ sp.L.roundFvs + j := by
    intro i j hi hj; unfold H4MemLayout.roundFvs; omega
  have htagNeRy : ∀ i j, i < sp.L.maxQueries → j < sp.L.maxQueries → sp.L.leafTag + i ≠ sp.L.roundYs + j := by
    intro i j hi hj; unfold H4MemLayout.leafTag H4MemLayout.roundFvs; omega
  have htagNeRf : ∀ i j, i < sp.L.maxQueries → j < sp.L.maxQueries → sp.L.leafTag + i ≠ sp.L.roundFvs + j := by
    intro i j hi hj; unfold H4MemLayout.leafTag; omega
  have hfvNeRy : ∀ i j, i < sp.L.maxQueries → j < sp.L.maxQueries → sp.L.leafFv + i ≠ sp.L.roundYs + j := by
    intro i j hi hj; unfold H4MemLayout.leafFv H4MemLayout.leafTag H4MemLayout.roundFvs; omega
  have hfvNeRf : ∀ i j, i < sp.L.maxQueries → j < sp.L.maxQueries → sp.L.leafFv + i ≠ sp.L.roundFvs + j := by
    intro i j hi hj; unfold H4MemLayout.leafFv H4MemLayout.leafTag; omega
  have hlyNeRy : ∀ i j, i < sp.L.maxQueries → j < sp.L.maxQueries → sp.L.leafY + i ≠ sp.L.roundYs + j := by
    intro i j hi hj; unfold H4MemLayout.leafY H4MemLayout.leafFv H4MemLayout.leafTag H4MemLayout.roundFvs; omega
  have hlyNeRf : ∀ i j, i < sp.L.maxQueries → j < sp.L.maxQueries → sp.L.leafY + i ≠ sp.L.roundFvs + j := by
    intro i j hi hj; unfold H4MemLayout.leafY H4MemLayout.leafFv H4MemLayout.leafTag; omega
  have hi0N : (sL.mem H4MemLayout.i0).c0.toNat = i0V := by
    rw [hi0L]; exact gl_toNat_ofNat_lt (by omega)
  have hrQL : sL.mem H4MemLayout.rCurQ = GoldilocksExt5.embed (Goldilocks.ofNat qCount) := by
    rw [hkpL _ ⟨by decide, by decide, by decide, by unfold H4MemLayout.rCurQ; omega, by unfold H4MemLayout.rCurQ; omega⟩, hrQ]
  obtain ⟨_, f1, hf1, hr1⟩ := elim_loadE_abs (by rw [hstL]; ps_at h3f.hMdag, 2) (gl_lt_order_of_le_65536 (by decide)) hrL
  obtain ⟨_, f2, hf2, hr2⟩ := elim_subMem_abs (by ps_at h3f.hMdag, 3) (gl_lt_order_of_le_65536 (by decide)) hr1; dsimp only at hr2
  obtain ⟨f3, hf3, hr3⟩ := elim_getE0 (by ps_at h3f.hMdag, 4) hr2; dsimp only at hr3
  have hdNe : ((sL.mem H4MemLayout.rCurQ).sub (sL.mem H4MemLayout.i0)).c0 ≠ Goldilocks.ofNat 0 := by
    unfold GoldilocksExt5.sub; dsimp only; rw [hrQL, hi0L]
    exact gl_sub_ofNat_ne_zero (by omega) (by omega) (by omega)
  obtain ⟨f4, hf4, hr4⟩ := elim_brEq_notTaken (by ps_at h3f.hMdag, 5) (by omega) hdNe hr3
  have hslotLtMax : (tape.witScalar (sL.step + 4)).toNat < sp.L.maxQueries :=
    hnoAlias.2 f4 _ rfl hr4
  set slotGl : Goldilocks := tape.witScalar (sL.step + 4)
  set slot0 : Nat := slotGl.toNat
  obtain ⟨f5, hf5, hr5⟩ := elim_witA0 (by ps_at h3f.hMdag, 6) hr4; dsimp only at hr5
  obtain ⟨_, f6, hf6, hr6⟩ := elim_storeA0_abs (by ps_at h3f.hMdag, 7) (gl_lt_order_of_le_65536 (by decide)) hr5; dsimp only at hr6
  obtain ⟨f7, hf7, hr7⟩ := elim_splitByte (by ps_at h3f.hMdag, 8) hr6; dsimp only at hr7
  obtain ⟨f8, hf8, hr8⟩ := elim_copyReg (by ps_at h3f.hMapC, 0) (by ps_at h3f.hMapC, 1) (Or.inr (Or.inr rfl)) hr7
  simp only [fsmRegSel, regA1] at hr8
  rw [show Goldilocks.ofNat 0 = Goldilocks.zero from rfl, gl_add_zero] at hr8
  have hdiv0 : slot0 / 256 = 0 := by
    by_contra hne
    have hlt : slot0 / 256 < Goldilocks.order := by have := Goldilocks.toNat_lt_order slotGl; omega
    obtain ⟨_, _, hrF⟩ := elim_brEq_notTaken (by ps_at h3f.hMapOk, 0) (by omega)
      (gl_ofNat_ne_of_ne hlt (by decide) hne) hr8
    exact absurd hrF (fsmFailTrap_never_accepts hfail rfl)
  obtain ⟨f9, hf9, hr9⟩ := elim_brEq_taken (by ps_at h3f.hMapOk, 0) (by omega) (by rw [hdiv0]) hr8
  obtain ⟨_, f10, hf10, hr10⟩ := elim_loadA0_abs (by ps_at h3f.hMapOk, 1) (gl_lt_order_of_le_65536 (by decide)) hr9; dsimp only at hr10
  obtain ⟨_, f11, hf11, hr11⟩ := elim_loadE_idx (by ps_at h3f.hMapOk, 2)
    (by dsimp only; rw [mw_ne (by decide), hi0N]; unfold H4MemLayout.nodes H4MemLayout.leafY
          H4MemLayout.leafFv H4MemLayout.leafTag H4MemLayout.roundFvs H4MemLayout.roundYs at hndLt; omega) hr10; dsimp only at hr11
  obtain ⟨_, f12, hf12, hr12⟩ := elim_mulMem_abs (by ps_at h3f.hMapOk, 3) (gl_lt_order_of_le_65536 (by decide)) hr11; dsimp only at hr12
  obtain ⟨_, f13, hf13, hr13⟩ := elim_addMem_abs (by ps_at h3f.hMapOk, 4) (gl_lt_order_of_le_65536 (by decide)) hr12; dsimp only at hr13
  obtain ⟨_, f14, hf14, hr14⟩ := elim_addMem_abs (by ps_at h3f.hMapOk, 5) (gl_lt_order_of_le_65536 (by decide)) hr13; dsimp only at hr14
  obtain ⟨_, f15, hf15, hr15⟩ := elim_storeE_abs (by ps_at h3f.hMapOk, 6) (gl_lt_order_of_le_65536 (by decide)) hr14; dsimp only at hr15
  obtain ⟨_, f16, hf16, hr16⟩ := elim_loadA0_abs (by ps_at h3f.hMapOk, 7) (gl_lt_order_of_le_65536 (by decide)) hr15; dsimp only at hr16
  have ht0N : ∀ v, (memWrite (memWrite sL.mem H4MemLayout.t0 (GoldilocksExt5.embed slotGl))
      H4MemLayout.t1 v H4MemLayout.t0).c0.toNat = slot0 := fun v => by
    rw [mw_ne (by decide), mw_eq]; rfl
  obtain ⟨_, f17, hf17, hr17⟩ := elim_loadE_idx (by ps_at h3f.hMapOk, 8)
    (by dsimp only; rw [ht0N]; unfold H4MemLayout.nodes H4MemLayout.leafY H4MemLayout.leafFv at *; omega) hr16; dsimp only at hr17
  obtain ⟨_, f18, hf18, hr18⟩ := elim_subMem_abs (by ps_at h3f.hMapOk, 9) (gl_lt_order_of_le_65536 (by decide)) hr17; dsimp only at hr18
  obtain ⟨he0, f19, hf19, hr19⟩ := elim_assertE0 (by ps_at h3f.hMapOk, 10) hr18; dsimp only at he0 hr19
  obtain ⟨qg, hqgEq⟩ := hqEmb i0V hi0Lt
  have hqAtL : sL.mem (H4MemLayout.queries + i0V) = GoldilocksExt5.embed qg := by
    rw [hkpL _ ⟨by unfold H4MemLayout.i0; omega, by unfold H4MemLayout.t0; omega,
      by unfold H4MemLayout.t1; omega,
      fun h => hqNeRf i0V (H4MemLayout.queries + i0V - sp.L.roundFvs) (by omega) (by omega) (by omega),
      fun h => hqNeRy i0V (H4MemLayout.queries + i0V - sp.L.roundYs) (by omega) (by omega) (by omega)⟩, hqgEq]
  have htagAtL : sL.mem (sp.L.leafTag + slot0) = s.mem (sp.L.leafTag + slot0) :=
    hkpL _ ⟨by unfold H4MemLayout.i0 H4MemLayout.leafTag H4MemLayout.roundFvs; omega,
      by unfold H4MemLayout.t0 H4MemLayout.leafTag H4MemLayout.roundFvs; omega,
      by unfold H4MemLayout.t1 H4MemLayout.leafTag H4MemLayout.roundFvs; omega,
      fun h => htagNeRf slot0 (sp.L.leafTag + slot0 - sp.L.roundFvs) hslotLtMax (by omega) (by omega),
      fun h => htagNeRy slot0 (sp.L.leafTag + slot0 - sp.L.roundYs) hslotLtMax (by omega) (by omega)⟩
  have htagMatch : s.mem (sp.L.leafTag + slot0) =
      ⟨Goldilocks.ofNat (r + 1), qg, Goldilocks.zero, Goldilocks.zero, Goldilocks.zero⟩ := by
    rw [mw_eq, mw_ne (by unfold H4MemLayout.t1 H4MemLayout.leafTag H4MemLayout.roundFvs; omega),
      mw_ne (by unfold H4MemLayout.t0 H4MemLayout.leafTag H4MemLayout.roundFvs; omega),
      ht0N, htagAtL, mw_ne (show H4MemLayout.i0 ≠ H4MemLayout.t0 by decide), hi0N,
      mw_ne (by unfold H4MemLayout.t0; omega),
      hqAtL, mw_ne (by decide), mw_ne (by decide), mw_ne (by decide),
      hkpL _ ⟨by decide, by decide, by decide, by unfold H4MemLayout.constExtX; omega, by unfold H4MemLayout.constExtX; omega⟩,
      hkpL _ ⟨by decide, by decide, by decide, by unfold H4MemLayout.rCur; omega, by unfold H4MemLayout.rCur; omega⟩,
      hkpL _ ⟨by decide, by decide, by decide, by unfold H4MemLayout.constOne; omega, by unfold H4MemLayout.constOne; omega⟩,
      hsc.2.1, hrCur, startupConstsMem_constOne hsc, ext5_mul_extX] at he0
    have heq := (ext5_sub_eq_zero_iff _ _).mp he0
    rw [heq]; unfold GoldilocksExt5.embed GoldilocksExt5.add
    simp only [gl_zero_add, gl_add_zero, show Goldilocks.one = Goldilocks.ofNat 1 from rfl, gl_ofNat_add]
  have hslotLtU : slot0 < nU := by
    by_contra hge
    obtain ⟨k, hkLe, hkEq⟩ := htagHi slot0 (by omega) hslotLtMax
    have hc0 := congrArg GoldilocksExt5.c0 htagMatch
    rw [hkEq] at hc0
    exact gl_ofNat_ne_of_ne (by unfold Goldilocks.order; omega) (by unfold Goldilocks.order; omega) (by omega) hc0
  have hqEqIdx : s.mem (H4MemLayout.queries + i0V) = GoldilocksExt5.embed (leafIdxs[slot0]'(by omega)) := by
    rw [hqgEq]; have h1 := htagU slot0 hslotLtU; rw [h1] at htagMatch
    exact congrArg GoldilocksExt5.embed (congrArg GoldilocksExt5.c1 htagMatch).symm
  obtain ⟨s19, hs19, hr19⟩ : ∃ s19, s19 = _ ∧ runWhirVerFsmFuel table pubIo memSize tape f19 s19 = some true := ⟨_, rfl, hr19⟩
  have h19_st : s19.st = pcs.phase3f + 93 := by rw [hs19]
  have h19_t0 : (s19.mem H4MemLayout.t0).c0.toNat = slot0 := by rw [hs19]; dsimp only; exact ht0N _
  have h19_a0 : s19.a0.toNat = slot0 := by rw [hs19]; dsimp only; exact ht0N _
  have h19_i0 : (s19.mem H4MemLayout.i0).c0 = Goldilocks.ofNat i0V := by
    rw [hs19]; dsimp only; rw [mw_ne (by decide), mw_ne (by decide), hi0L]
  have h19_i0N : (s19.mem H4MemLayout.i0).c0.toNat = i0V := by
    rw [h19_i0]; exact gl_toNat_ofNat_lt (by omega)
  have h19_kp : MemKept sL.mem s19.mem (fun a => a ≠ H4MemLayout.t0 ∧ a ≠ H4MemLayout.t1) := fun a ha => by
    rw [hs19]; dsimp only; rw [mw_ne ha.2, mw_ne ha.1]
  obtain ⟨_, f20, hf20, hr20⟩ := elim_loadE_idx (by rw [h19_st]; ps_at h3f.hMapOk, 11)
    (by rw [h19_a0]; unfold H4MemLayout.nodes H4MemLayout.leafY at *; omega) hr19
  obtain ⟨_, f21, hf21, hr21⟩ := elim_loadA0_abs (by ps_at h3f.hStRFv, 0) (gl_lt_order_of_le_65536 (by decide)) hr20; dsimp only at hr21
  obtain ⟨_, f22, hf22, hr22⟩ := elim_storeE_idx (by ps_at h3f.hStRFv, 1)
    (by rw [h19_i0N]; unfold H4MemLayout.nodes H4MemLayout.leafY H4MemLayout.leafFv H4MemLayout.leafTag at *; omega) hr21; dsimp only at hr22
  obtain ⟨_, f23, hf23, hr23⟩ := elim_loadA0_abs (by ps_at h3f.hLdLY, 0) (gl_lt_order_of_le_65536 (by decide)) hr22; dsimp only at hr23
  have h23_t0 : (memWrite s19.mem (sp.L.roundFvs + i0V) (s19.mem (sp.L.leafFv + slot0)) H4MemLayout.t0).c0.toNat = slot0 := by
    rw [mw_ne (by unfold H4MemLayout.t0; omega), h19_t0]
  rw [h19_a0, h19_i0N] at hr23
  obtain ⟨_, f24, hf24, hr24⟩ := elim_loadE_idx (by ps_at h3f.hLdLY, 1)
    (by dsimp only; rw [h23_t0]; unfold H4MemLayout.nodes at *; omega) hr23; dsimp only at hr24
  rw [h23_t0] at hr24
  obtain ⟨_, f25, hf25, hr25⟩ := elim_loadA0_abs (by ps_at h3f.hStRY, 0) (gl_lt_order_of_le_65536 (by decide)) hr24; dsimp only at hr25
  have h25_i0 : (memWrite s19.mem (sp.L.roundFvs + i0V) (s19.mem (sp.L.leafFv + slot0)) H4MemLayout.i0).c0 = Goldilocks.ofNat i0V := by
    rw [mw_ne (by unfold H4MemLayout.i0; omega), h19_i0]
  have h25_i0N : (memWrite s19.mem (sp.L.roundFvs + i0V) (s19.mem (sp.L.leafFv + slot0)) H4MemLayout.i0).c0.toNat = i0V := by
    rw [h25_i0]; exact gl_toNat_ofNat_lt (by omega)
  obtain ⟨_, f26, hf26, hr26⟩ := elim_storeE_idx (by ps_at h3f.hStRY, 1)
    (by dsimp only; rw [h25_i0N]; unfold H4MemLayout.nodes H4MemLayout.leafY H4MemLayout.leafFv H4MemLayout.leafTag H4MemLayout.roundFvs at *; omega) hr25; dsimp only at hr26
  rw [h25_i0N] at hr26
  obtain ⟨_, f27, hf27, hr27⟩ := elim_storeA0_abs (by ps_at h3f.hMapInc, 0) (gl_lt_order_of_le_65536 (by decide)) hr26; dsimp only at hr27
  obtain ⟨s27, hs27, hr27⟩ : ∃ s27, s27 = _ ∧ runWhirVerFsmFuel table pubIo memSize tape f27 s27 = some true := ⟨_, rfl, hr27⟩
  have hrfv27 : s27.mem (sp.L.roundFvs + i0V) = s.mem (sp.L.leafFv + slot0) := by
    rw [hs27]; dsimp only
    rw [mw_ne (by unfold H4MemLayout.i0; omega),
      mw_ne (Ne.symm (hryNeRf i0V i0V (by omega) (by omega))),
      mw_eq,
      h19_kp _ ⟨by unfold H4MemLayout.t0 H4MemLayout.leafFv H4MemLayout.leafTag H4MemLayout.roundFvs; omega,
        by unfold H4MemLayout.t1 H4MemLayout.leafFv H4MemLayout.leafTag H4MemLayout.roundFvs; omega⟩,
      hkpL _ ⟨by unfold H4MemLayout.i0 H4MemLayout.leafFv H4MemLayout.leafTag H4MemLayout.roundFvs; omega,
        by unfold H4MemLayout.t0 H4MemLayout.leafFv H4MemLayout.leafTag H4MemLayout.roundFvs; omega,
        by unfold H4MemLayout.t1 H4MemLayout.leafFv H4MemLayout.leafTag H4MemLayout.roundFvs; omega,
        fun h => hfvNeRf slot0 (sp.L.leafFv + slot0 - sp.L.roundFvs) hslotLtMax (by omega) (by omega),
        fun h => hfvNeRy slot0 (sp.L.leafFv + slot0 - sp.L.roundYs) hslotLtMax (by omega) (by omega)⟩]
  have hry27 : s27.mem (sp.L.roundYs + i0V) = s.mem (sp.L.leafY + slot0) := by
    rw [hs27]; dsimp only
    rw [mw_ne (by unfold H4MemLayout.i0; omega), mw_eq,
      mw_ne (hlyNeRf slot0 i0V hslotLtMax (by omega)),
      h19_kp _ ⟨by unfold H4MemLayout.t0 H4MemLayout.leafY H4MemLayout.leafFv H4MemLayout.leafTag H4MemLayout.roundFvs; omega,
        by unfold H4MemLayout.t1 H4MemLayout.leafY H4MemLayout.leafFv H4MemLayout.leafTag H4MemLayout.roundFvs; omega⟩,
      hkpL _ ⟨by unfold H4MemLayout.i0 H4MemLayout.leafY H4MemLayout.leafFv H4MemLayout.leafTag H4MemLayout.roundFvs; omega,
        by unfold H4MemLayout.t0 H4MemLayout.leafY H4MemLayout.leafFv H4MemLayout.leafTag H4MemLayout.roundFvs; omega,
        by unfold H4MemLayout.t1 H4MemLayout.leafY H4MemLayout.leafFv H4MemLayout.leafTag H4MemLayout.roundFvs; omega,
        fun h => hlyNeRf slot0 (sp.L.leafY + slot0 - sp.L.roundFvs) hslotLtMax (by omega) (by omega),
        fun h => hlyNeRy slot0 (sp.L.leafY + slot0 - sp.L.roundYs) hslotLtMax (by omega) (by omega)⟩]
  have hkeep27 : MemKept sL.mem s27.mem (fun a => a ≠ H4MemLayout.i0 ∧ a ≠ H4MemLayout.t0 ∧ a ≠ H4MemLayout.t1 ∧
      a ≠ sp.L.roundFvs + i0V ∧ a ≠ sp.L.roundYs + i0V) := fun a ha => by
    rw [hs27]; dsimp only
    rw [mw_ne ha.1, mw_ne ha.2.2.2.2, mw_ne ha.2.2.2.1, h19_kp a ⟨ha.2.1, ha.2.2.1⟩]
  exact ⟨slot0, f27, s27, hslotLtU,
    by have h1 : f20 < fL := by clear * - hf1 hf2 hf3 hf4 hf5 hf6 hf7 hf8 hf9 hf10 hf11 hf12 hf13 hf14 hf15 hf16 hf17 hf18 hf19 hf20; omega
       clear * - h1 hf21 hf22 hf23 hf24 hf25 hf26 hf27; omega,
    by rw [hs27, hs19]; dsimp only; omega, by rw [hs27],
    by rw [hs27]; dsimp only; rw [mw_eq]; dsimp only [GoldilocksExt5.embed]; rw [h25_i0, gl_ofNat_add],
    hqEqIdx, hrfv27, hry27, hkeep27, hr27⟩

/-- `whir_map_loop` (`pcs.phase3f + 73 → pcs.phase3g`): maps each query `i < qCount` to a fresh
unique leaf slot `slotIdx i < nU` with `leafIdxs[slotIdx i] = queries[i]` and copies
`(leafFv[s], leafY[s]) → (roundFvs[i], roundYs[i])`. -/
private theorem phase3df_mapLoop {sp : ScheduleParams} {pcs : SubPc} {r qCount nU fuel : Nat}
    {leafIdxs : Array Goldilocks} {s : FsmState}
    (hs : ScheduleSlices table sp pcs) (h3f : Phase3fSlices table sp pcs)
    (hpcs : pcs = SubPc.ofOffset sp.off)
    (hnoAlias : NoLeafAlias table pubIo memSize tape sp.L pcs)
    (hndLt : sp.L.nodes + 4096 < Goldilocks.order)
    (hqLe : qCount ≤ sp.L.maxQueries) (hnULe : nU ≤ sp.L.maxQueries) (hrLt : r < 8)
    (hidxSz : leafIdxs.size = nU)
    (hst : s.st = pcs.phase3f + 73)
    (hsc : StartupConstsMem s.mem sp.p sp.isBridged)
    (hrCur : s.mem H4MemLayout.rCur = GoldilocksExt5.embed (Goldilocks.ofNat r))
    (hrQ : s.mem H4MemLayout.rCurQ = GoldilocksExt5.embed (Goldilocks.ofNat qCount))
    (hi0 : (s.mem H4MemLayout.i0).c0 = Goldilocks.ofNat 0)
    (hqEmb : ∀ i < qCount, ∃ qg, s.mem (H4MemLayout.queries + i) = GoldilocksExt5.embed qg)
    (htagU : ∀ u (hu : u < nU), s.mem (sp.L.leafTag + u) =
      ⟨Goldilocks.ofNat (r + 1), leafIdxs[u]'(by omega), Goldilocks.zero, Goldilocks.zero, Goldilocks.zero⟩)
    (htagHi : ∀ u, nU ≤ u → u < sp.L.maxQueries → ∃ k ≤ r, (s.mem (sp.L.leafTag + u)).c0 = Goldilocks.ofNat k)
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true) :
    ∃ (slotOf : Nat → Nat) (f' : Nat) (s' : FsmState),
      f' < fuel ∧ s.step < s'.step ∧ s'.st = pcs.phase3g ∧
      (∀ i (_hi : i < qCount),
        ∃ (_hsl : slotOf i < nU),
          s.mem (H4MemLayout.queries + i) = GoldilocksExt5.embed (leafIdxs[slotOf i]'(by omega)) ∧
          s'.mem (sp.L.roundFvs + i) = s.mem (sp.L.leafFv + slotOf i) ∧
          s'.mem (sp.L.roundYs + i) = s.mem (sp.L.leafY + slotOf i)) ∧
      MemKept s.mem s'.mem (fun a => a ≠ H4MemLayout.i0 ∧ a ≠ H4MemLayout.t0 ∧ a ≠ H4MemLayout.t1 ∧
        ¬(sp.L.roundFvs ≤ a ∧ a < sp.L.roundFvs + qCount) ∧
        ¬(sp.L.roundYs ≤ a ∧ a < sp.L.roundYs + qCount)) ∧
      runWhirVerFsmFuel table pubIo memSize tape f' s' = some true := by
  have h3fLt : pcs.phase3f + 102 < Goldilocks.order := by
    subst hpcs; unfold SubPc.ofOffset ScheduleParams.off; cases sp.isBridged <;> decide
  have h3gEq : pcs.phase3f + 101 = pcs.phase3g := by
    subst hpcs; unfold SubPc.ofOffset; dsimp only; omega
  have hry1804 : 1804 ≤ sp.L.roundYs := by
    unfold H4MemLayout.roundYs H4MemLayout.queries H4MemLayout.residual H4MemLayout.maxResidual
      H4MemLayout.gluedStart H4MemLayout.gluedY H4MemLayout.gluedCoeff H4MemLayout.maxGlued; omega
  have hrf1804 : 1804 ≤ sp.L.roundFvs := by unfold H4MemLayout.roundFvs; omega
  have hryNeRf : ∀ i j, i < sp.L.maxQueries → j < sp.L.maxQueries → sp.L.roundYs + i ≠ sp.L.roundFvs + j := by
    intro i j hi hj; unfold H4MemLayout.roundFvs; omega
  have hloop : ∀ (rem : Nat) (hrem : rem ≤ qCount) {fL : Nat} {sL : FsmState},
      sL.st = pcs.phase3f + 73 →
      (sL.mem H4MemLayout.i0).c0 = Goldilocks.ofNat (qCount - rem) →
      MemKept s.mem sL.mem (fun a => a ≠ H4MemLayout.i0 ∧ a ≠ H4MemLayout.t0 ∧ a ≠ H4MemLayout.t1 ∧
        ¬(sp.L.roundFvs ≤ a ∧ a < sp.L.roundFvs + (qCount - rem)) ∧
        ¬(sp.L.roundYs ≤ a ∧ a < sp.L.roundYs + (qCount - rem))) →
      runWhirVerFsmFuel table pubIo memSize tape fL sL = some true →
      ∃ (slotOf : Nat → Nat) (fF : Nat) (sF : FsmState),
        fF < fL ∧ sL.step < sF.step ∧ sF.st = pcs.phase3g ∧
        (∀ j (hj : j < rem),
          let i := qCount - rem + j
          ∃ (_hsl : slotOf i < nU),
            s.mem (H4MemLayout.queries + i) = GoldilocksExt5.embed (leafIdxs[slotOf i]'(by omega)) ∧
            sF.mem (sp.L.roundFvs + i) = s.mem (sp.L.leafFv + slotOf i) ∧
            sF.mem (sp.L.roundYs + i) = s.mem (sp.L.leafY + slotOf i)) ∧
        MemKept sL.mem sF.mem (fun a => a ≠ H4MemLayout.i0 ∧ a ≠ H4MemLayout.t0 ∧ a ≠ H4MemLayout.t1 ∧
          ¬(sp.L.roundFvs + (qCount - rem) ≤ a ∧ a < sp.L.roundFvs + qCount) ∧
          ¬(sp.L.roundYs + (qCount - rem) ≤ a ∧ a < sp.L.roundYs + qCount)) ∧
        runWhirVerFsmFuel table pubIo memSize tape fF sF = some true := by
    intro rem; induction rem with
    | zero =>
      intro _ fL sL hstL hi0L hkpL hrL
      obtain ⟨_, f1, hf1, hr1⟩ := elim_loadE_abs (by rw [hstL]; ps_at h3f.hMdag, 2) (gl_lt_order_of_le_65536 (by decide)) hrL
      obtain ⟨_, f2, hf2, hr2⟩ := elim_subMem_abs (by ps_at h3f.hMdag, 3) (gl_lt_order_of_le_65536 (by decide)) hr1; dsimp only at hr2
      obtain ⟨f3, hf3, hr3⟩ := elim_getE0 (by ps_at h3f.hMdag, 4) hr2; dsimp only at hr3
      have hrQL : sL.mem H4MemLayout.rCurQ = GoldilocksExt5.embed (Goldilocks.ofNat qCount) := by
        rw [hkpL _ ⟨by decide, by decide, by decide, by unfold H4MemLayout.rCurQ; omega, by unfold H4MemLayout.rCurQ; omega⟩, hrQ]
      have hd0 : ((sL.mem H4MemLayout.rCurQ).sub (sL.mem H4MemLayout.i0)).c0 = Goldilocks.ofNat 0 := by
        unfold GoldilocksExt5.sub; dsimp only; rw [hrQL, hi0L, Nat.sub_zero]; exact gl_sub_self _
      obtain ⟨f4, hf4, hr4⟩ := elim_brEq_taken (by ps_at h3f.hMdag, 5) (by omega) hd0 hr3; dsimp only at hr4
      obtain ⟨s4, hs4, hr4⟩ : ∃ s4, s4 = _ ∧ runWhirVerFsmFuel table pubIo memSize tape f4 s4 = some true := ⟨_, rfl, hr4⟩
      exact ⟨fun _ => 0, f4, s4, by omega, by rw [hs4]; dsimp only; omega, by rw [hs4, ← h3gEq],
        fun _ hj => by omega, fun _ _ => by rw [hs4], hr4⟩
    | succ rem' ih =>
      intro hrle fL sL hstL hi0L hkpL hrL
      set i0V : Nat := qCount - (rem' + 1)
      obtain ⟨slot0, f27, s27, hslotLtU, hf27, hstep27, hst27, hi027, hqEqIdx, hrfv27, hry27, hkeep27, hr27⟩ :=
        phase3df_mapStep (i0V := i0V) hs h3f hpcs hnoAlias hndLt hqLe hnULe (by omega) hrLt hidxSz
          hstL hsc hrCur hrQ hi0L hqEmb htagU htagHi hkpL hrL
      obtain ⟨slotT, fF, sF, hfF, hstepF, hstF, hmapT, hkeptF, hrF⟩ :=
        ih (by omega) hst27 (by rw [hi027]; congr 1; omega)
          (fun a ha => by
            rw [hkeep27 a ⟨ha.1, ha.2.1, ha.2.2.1, fun h => ha.2.2.2.1 ⟨by omega, by omega⟩, fun h => ha.2.2.2.2 ⟨by omega, by omega⟩⟩,
              hkpL a ⟨ha.1, ha.2.1, ha.2.2.1, fun h => ha.2.2.2.1 ⟨h.1, by omega⟩, fun h => ha.2.2.2.2 ⟨h.1, by omega⟩⟩])
          hr27
      refine ⟨fun i => if i = i0V then slot0 else slotT i, fF, sF, by omega, by omega, hstF, ?_, ?_, hrF⟩
      · intro j hj
        cases j with
        | zero =>
          simp only [Nat.add_zero]
          have heq0 : qCount - (rem' + 1) = i0V := rfl
          simp only [heq0, ↓reduceIte]
          refine ⟨hslotLtU, hqEqIdx, ?_, ?_⟩
          · rw [hkeptF _ ⟨by unfold H4MemLayout.i0; omega, by unfold H4MemLayout.t0; omega, by unfold H4MemLayout.t1; omega,
              by omega, fun h => hryNeRf (sp.L.roundFvs + i0V - sp.L.roundYs) i0V (by omega) (by omega) (by omega)⟩, hrfv27]
          · rw [hkeptF _ ⟨by unfold H4MemLayout.i0; omega, by unfold H4MemLayout.t0; omega, by unfold H4MemLayout.t1; omega,
              fun h => hryNeRf i0V (sp.L.roundYs + i0V - sp.L.roundFvs) (by omega) (by omega) (by omega), by omega⟩, hry27]
        | succ j' =>
          have hsub : qCount - (rem' + 1) + (j' + 1) = qCount - rem' + j' := by omega
          have hne : qCount - rem' + j' ≠ i0V := by omega
          simp only [hsub, hne, ↓reduceIte]
          exact hmapT j' (by omega)
      · intro a ha
        rw [hkeptF a ⟨ha.1, ha.2.1, ha.2.2.1, fun h => ha.2.2.2.1 ⟨by omega, h.2⟩, fun h => ha.2.2.2.2 ⟨by omega, h.2⟩⟩,
          hkeep27 a ⟨ha.1, ha.2.1, ha.2.2.1, fun h => ha.2.2.2.1 ⟨by omega, by omega⟩, fun h => ha.2.2.2.2 ⟨by omega, by omega⟩⟩]
  simpa only [Nat.sub_self, Nat.zero_add, Nat.add_zero] using hloop qCount (le_refl _) hst (by rw [Nat.sub_self]; exact hi0) (fun _ _ => rfl) hrun

/-- **Complete Phase 3d–3f Specification (`pcs.phase3d → pcs.phase3g`):**
Reads `nUnique`, hashes & folds every unique leaf, runs `sub_verifyMdag_spec` to extract an
authenticated root-anchored `MdagTree` (with pairwise-distinct leaf indices via
`mdagTree_leaves_idx_inj`), maps every query `i < qCount` to its unique folded leaf, recovers
the exact `sampleQueryIndicesWith` array `qs`, constructs the back-cursor pruned opening
`openingBytes` accepted by `readAndVerifyPrunedOpeningWith`, and proves every
`(roundYs[i], roundFvs[i])` matches `foldCosetLeaf` bit-for-bit! -/
theorem phase3df_openAndMap_spec {sp : ScheduleParams} {pcs : SubPc} {r qCount ll fuel : Nat}
    {chPow chQ : V7Challenger} {ws : Array UInt64} {quots : Array Nat}
    {curRoot : Digest64} {batchGamma : GoldilocksExt5} {roundAlphas : Array GoldilocksExt5}
    {s : FsmState}
    (hs : ScheduleSlices table sp pcs)
    (hpcs : pcs = SubPc.ofOffset sp.off)
    (hnoAlias : NoLeafAlias table pubIo memSize tape sp.L pcs)
    (hk3 : sp.p.foldingFactor = 3)
    (hndMem : memSize ≤ sp.L.nodes + 4096)
    (hndLt : sp.L.nodes + 4096 < Goldilocks.order)
    (hqPos : 0 < qCount) (hqLe : qCount ≤ sp.L.maxQueries) (hrLt : r < 8) (hll : ll ≤ 29)
    (hwsSz : ws.size = qCount) (hquotsSz : quots.size = qCount) (hrASz : roundAlphas.size = 3)
    (hchWords : sampleQueryWords chPow qCount = (chQ, ws))
    (hqMem : ∀ i (hi : i < qCount) (hiw : i < ws.size) (hiq : i < quots.size),
      quots[i]'hiq < 2 ^ (32 - ll) ∧
      s.mem (H4MemLayout.queries + i) = GoldilocksExt5.embed
        ((Goldilocks.ofNat ((ws[i]'hiw).toNat % 2 ^ 32)).sub
          ((Goldilocks.ofNat (quots[i]'hiq)).mul (Goldilocks.ofNat (2 ^ ll)))))
    (hst : s.st = pcs.phase3d)
    (hf : CoreFrame sp s)
    (htagLt : LeafTagLtRound sp.L s.mem r)
    (hrCur : s.mem H4MemLayout.rCur = GoldilocksExt5.embed (Goldilocks.ofNat r))
    (hrQ : s.mem H4MemLayout.rCurQ = GoldilocksExt5.embed (Goldilocks.ofNat qCount))
    (hrLl : s.mem H4MemLayout.rCurLl = GoldilocksExt5.embed (Goldilocks.ofNat ll))
    (hroot : MemHasDigestW8 s.mem H4MemLayout.curRootW curRoot)
    (hbg : s.mem H4MemLayout.batchGamma = batchGamma)
    (hrAlphas : MemHasExt5Array s.mem H4MemLayout.roundAlphas roundAlphas)
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true) :
    let payloadBytes := if r == 0 then 20 * 8 * 8 else 8 * 40
    ∃ (qs : Array Nat) (openingBytes : ByteArray) (payloads : Array ByteArray)
      (foldedQueries : Array (GoldilocksExt5 × GoldilocksExt5)) (f' : Nat) (s' : FsmState)
      (_hqsSz : qs.size = qCount) (_hpaySz : payloads.size = qCount) (_hfqSz : foldedQueries.size = qCount),
      f' < fuel ∧ s.step < s'.step ∧ s'.st = pcs.phase3g ∧
      sampleQueryIndicesWith blake2bWhirOracle chPow ll qCount = some (chQ, qs) ∧
      (∀ (cur : TwoCursor) (pre : ByteArray), HasBackSuffix cur (pre ++ openingBytes) →
        readAndVerifyPrunedOpeningWith blake2bWhirOracle cur curRoot ll qs payloadBytes 0 .whirLeaf =
          some ({ cur with back := cur.back - openingBytes.size }, payloads) ∧
        HasBackSuffix { cur with back := cur.back - openingBytes.size } pre) ∧
      (∀ i (hi : i < qCount),
        ∃ (combinedVals : Array GoldilocksExt5) (xLeaf foldedPtBase : Goldilocks) (foldedVal : GoldilocksExt5),
          (if r == 0 then
            ∃ cols, decodeBaseColsLeaf (payloads[i]'(by omega)) 20 8 = some cols ∧
              combineBaseColsLeaf cols batchGamma 8 = some combinedVals
           else decodeExt5Leaf (payloads[i]'(by omega)) 8 = some combinedVals) ∧
          cosetLeafPoint (ll + 3) ll (qs[i]'(by omega)) = some xLeaf ∧
          foldCosetLeaf combinedVals xLeaf roundAlphas = some (foldedVal, foldedPtBase) ∧
          foldedQueries[i]'(by omega) = (GoldilocksExt5.embed foldedPtBase, foldedVal) ∧
          s'.mem (sp.L.roundYs + i) = GoldilocksExt5.embed foldedPtBase ∧
          s'.mem (sp.L.roundFvs + i) = foldedVal) ∧
      CoreFrame sp s' ∧ LeafTagLtRound sp.L s'.mem (r + 1) ∧
      MemKept s.mem s'.mem (fun a => a ≠ H4MemLayout.raL0 ∧ a ≠ H4MemLayout.raL2 ∧
        a ≠ H4MemLayout.arg0 ∧ a ≠ H4MemLayout.arg1 ∧ a ≠ H4MemLayout.arg2 ∧
        a ≠ H4MemLayout.tmpSt ∧ a ≠ H4MemLayout.b2NextH ∧ a ≠ H4MemLayout.b2HCur ∧
        a ≠ H4MemLayout.b2PairId ∧ a ≠ H4MemLayout.nUnique ∧ a ≠ H4MemLayout.xCur ∧
        a ≠ H4MemLayout.i0 ∧ a ≠ H4MemLayout.i1 ∧ a ≠ H4MemLayout.i2 ∧
        a ≠ H4MemLayout.subI0 ∧ a ≠ H4MemLayout.subI2 ∧
        a ≠ H4MemLayout.subT0 ∧ a ≠ H4MemLayout.subT1 ∧ a ≠ H4MemLayout.subT2 ∧
        ¬(H4MemLayout.tmpDigW ≤ a ∧ a < H4MemLayout.tmpDigW + 8) ∧
        ¬(H4MemLayout.t0 ≤ a ∧ a < H4MemLayout.t7 + 1) ∧
        ¬(H4MemLayout.cosetBuf ≤ a ∧ a < H4MemLayout.cosetBuf + 8) ∧
        ¬(H4MemLayout.leafVals ≤ a ∧ a < H4MemLayout.leafVals + 40) ∧
        ¬(sp.L.roundYs ≤ a ∧ a < sp.L.nodes + 4096)) ∧
      runWhirVerFsmFuel table pubIo memSize tape f' s' = some true := by
  intro payloadBytes
  have hb := subPc_ofOffset_bounds sp hpcs
  have h3d := peel_phase3d hs.hPhase3d
  have h3f := peel_phase3f hs.hPhase3f
  have hfail := scheduleSlices_isFailTrap hs
  have h3dLt : pcs.phase3d + 86 < Goldilocks.order := by
    subst hpcs; unfold SubPc.ofOffset ScheduleParams.off; cases sp.isBridged <;> decide
  have h3fLt : pcs.phase3f + 102 < Goldilocks.order := by
    subst hpcs; unfold SubPc.ofOffset ScheduleParams.off; cases sp.isBridged <;> decide
  have hfailLt : pcs.failPc < Goldilocks.order := by
    subst hpcs; unfold SubPc.ofOffset ScheduleParams.off; cases sp.isBridged <;> decide
  have hry1804 : 1804 ≤ sp.L.roundYs := by
    unfold H4MemLayout.roundYs H4MemLayout.queries H4MemLayout.residual H4MemLayout.maxResidual
      H4MemLayout.gluedStart H4MemLayout.gluedY H4MemLayout.gluedCoeff H4MemLayout.maxGlued; omega
  -- `b+0..7`: read `nU := witScalar s.step`, prove `0 < nU ≤ sp.L.maxQueries` & `nU < 256`:
  have hnULeMax : (tape.witScalar s.step).toNat ≤ sp.L.maxQueries := hnoAlias.1 fuel s hst hrun
  set nUGl : Goldilocks := tape.witScalar s.step
  set nU : Nat := nUGl.toNat
  obtain ⟨f1, hf1, hr1⟩ := elim_witA0 (by rw [hst]; ps_at h3d.hNuPre, 0) hrun
  have hnUNe0 : nUGl ≠ Goldilocks.ofNat 0 := by
    intro h0; obtain ⟨_, _, hrF⟩ := elim_brEq_taken (by ps_at h3d.hNuPre, 1) (by omega) h0 hr1
    exact absurd hrF (fsmFailTrap_never_accepts hfail rfl)
  obtain ⟨f2, hf2, hr2⟩ := elim_brEq_notTaken (by ps_at h3d.hNuPre, 1) (by omega) hnUNe0 hr1
  obtain ⟨_, f3, hf3, hr3⟩ := elim_storeA0_abs (by ps_at h3d.hNuPre, 2) (gl_lt_order_of_le_65536 (by decide)) hr2; dsimp only at hr3
  obtain ⟨f4, hf4, hr4⟩ := elim_splitByte (by ps_at h3d.hNuPre, 3) hr3; dsimp only at hr4
  obtain ⟨f5, hf5, hr5⟩ := elim_copyReg (by ps_at h3d.hNuC1, 0) (by ps_at h3d.hNuC1, 1) (Or.inr (Or.inr rfl)) hr4
  simp only [fsmRegSel, regA1] at hr5
  rw [show Goldilocks.ofNat 0 = Goldilocks.zero from rfl, gl_add_zero] at hr5
  have hnUDiv0 : nU / 256 = 0 := by
    by_contra hne
    have hlt : nU / 256 < Goldilocks.order := by have := Goldilocks.toNat_lt_order nUGl; omega
    obtain ⟨_, _, hrF⟩ := elim_brEq_notTaken (by ps_at h3d.hULoop, 0) (by omega)
      (gl_ofNat_ne_of_ne hlt (by decide) hne) hr5
    exact absurd hrF (fsmFailTrap_never_accepts hfail rfl)
  obtain ⟨f6, hf6, hr6⟩ := elim_brEq_taken (by ps_at h3d.hULoop, 0) (by omega) (by rw [hnUDiv0]) hr5
  obtain ⟨_, f7, hf7, hr7⟩ := elim_storeImm_abs (by ps_at h3d.hULoop, 1) (gl_lt_order_of_le_65536 (by decide)) hr6; dsimp only at hr7
  obtain ⟨s7, hs7, hr7⟩ : ∃ s7, s7 = _ ∧ runWhirVerFsmFuel table pubIo memSize tape f7 s7 = some true := ⟨_, rfl, hr7⟩
  have hkeep7 : MemKept s.mem s7.mem (fun a => a ≠ H4MemLayout.nUnique ∧ a ≠ H4MemLayout.i0) := fun a ha => by
    rw [hs7]; dsimp only; rw [mw_ne ha.2, mw_ne ha.1]
  have hnUEq7 : s7.mem H4MemLayout.nUnique = GoldilocksExt5.embed (Goldilocks.ofNat nU) := by
    rw [hs7]; dsimp only; rw [mw_ne (by decide), mw_eq]; apply congrArg GoldilocksExt5.embed
    exact (gl_ofNat_toNat nUGl).symm
  -- Run `whir_u_loop` (`pcs.phase3d + 8 → pcs.phase3f + 71`):
  obtain ⟨leafIdxs, leafDigs, leafPays, leafCombs, fU, sU, hidxSz, hdigSz, hpaySz, hcombSz,
    hfU, hstepU, hstU, hnextU, hscU, hbtU, hndHiU, hslotsU, hkeptU, hrU⟩ :=
    phase3df_uLoop (r := r) (nU := nU) hs h3d h3f hpcs hk3 hndLt hnULeMax (by omega) hrLt hrASz
      (by rw [hs7])
      (b2NextHOk_preserved hf.hnext (by rw [hs7]; dsimp only; omega) (hkeep7 _ ⟨by decide, by decide⟩))
      (startupConstsMem_preserved hf.hsc (fun a ha => hkeep7 a ⟨by unfold H4MemLayout.raL0 H4MemLayout.nUnique at *; omega,
        by unfold H4MemLayout.raL0 H4MemLayout.i0 at *; omega⟩))
      (bitrevTablesMem_preserved hf.hbt (fun a ha => hkeep7 a ⟨by unfold H4MemLayout.bitrevT0 H4MemLayout.nUnique at *; omega,
        by unfold H4MemLayout.bitrevT0 H4MemLayout.i0 at *; omega⟩))
      (nodesCleared_preserved hf.hnd (fun a ha => hkeep7 a ⟨by unfold H4MemLayout.nUnique; have := nodes_ge_3468 sp.L; omega,
        by unfold H4MemLayout.i0; have := nodes_ge_3468 sp.L; omega⟩))
      hnUEq7 (by rw [hs7]; dsimp only; rw [mw_eq])
      (by rw [hkeep7 _ ⟨by decide, by decide⟩, hrCur])
      (by rw [hkeep7 _ ⟨by decide, by decide⟩, hbg])
      (fun j hj => by rw [hkeep7 _ ⟨by unfold H4MemLayout.roundAlphas H4MemLayout.nUnique; omega,
        by unfold H4MemLayout.roundAlphas H4MemLayout.i0; omega⟩, hrAlphas j hj]) hr7
  -- `b+71..72`: call `sub_verifyMdag_spec`, then `storeImm i0 0`:
  obtain ⟨_, fM1, hfM1, hrM1⟩ := elim_storeImm_abs (by rw [hstU]; ps_at h3f.hMdag, 0) (gl_lt_order_of_le_65536 (by decide)) hrU
  have hkeepU_ge : ∀ a, a ≠ H4MemLayout.raL0 → a ≠ H4MemLayout.arg0 → a ≠ H4MemLayout.arg1 →
      a ≠ H4MemLayout.arg2 → a ≠ H4MemLayout.b2NextH → a ≠ H4MemLayout.b2HCur → a ≠ H4MemLayout.b2PairId →
      a ≠ H4MemLayout.t0 → a ≠ H4MemLayout.t2 → a ≠ H4MemLayout.t3 → a ≠ H4MemLayout.t4 → a ≠ H4MemLayout.t5 →
      a ≠ H4MemLayout.t6 → a ≠ H4MemLayout.t7 → a ≠ H4MemLayout.i0 → a ≠ H4MemLayout.i1 →
      a ≠ H4MemLayout.i2 → a ≠ H4MemLayout.xCur → a ≠ H4MemLayout.nUnique →
      ¬(H4MemLayout.cosetBuf ≤ a ∧ a < H4MemLayout.cosetBuf + 8) →
      ¬(H4MemLayout.leafVals ≤ a ∧ a < H4MemLayout.leafVals + 40) →
      a < sp.L.leafTag → sU.mem a = s.mem a := fun a h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 hlt => by
    rw [hkeptU a ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h20, h21,
      by omega, by unfold H4MemLayout.leafFv; omega, by unfold H4MemLayout.leafY H4MemLayout.leafFv; omega,
      by unfold H4MemLayout.nodes H4MemLayout.leafY H4MemLayout.leafFv; omega⟩, hkeep7 a ⟨h19, h15⟩]
  have hnd3468 := nodes_ge_3468 sp.L
  obtain ⟨tRoot, fM2, sM, hfM2, hstepM, hstM, htRootVal, htRootLeaves, hndClrM, hnextM, hkeptM, hrM2⟩ :=
    sub_verifyMdag_spec (ll := ll) (nU := nU) (root := curRoot)
      (leafIdx := fun u => leafIdxs[u]!) (leafDig := fun u => leafDigs[u]!)
      hs.hVerifyMdag hs.hB2UnpackRaw hfail rfl hndMem hndLt (by omega)
      (by dsimp only; rw [mw_ne (by decide), hkeptU _ ⟨by decide, by decide, by decide, by decide, by decide,
          by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
          by decide, by decide, by decide, by decide, by unfold H4MemLayout.nUnique H4MemLayout.cosetBuf; omega,
          by unfold H4MemLayout.nUnique H4MemLayout.leafVals; omega,
          by unfold H4MemLayout.nUnique H4MemLayout.leafTag H4MemLayout.roundFvs; omega,
          by unfold H4MemLayout.nUnique H4MemLayout.leafFv H4MemLayout.leafTag H4MemLayout.roundFvs; omega,
          by unfold H4MemLayout.nUnique H4MemLayout.leafY H4MemLayout.leafFv H4MemLayout.leafTag H4MemLayout.roundFvs; omega,
          by unfold H4MemLayout.nUnique; omega⟩, hnUEq7]; rfl)
      (b2NextHOk_preserved hnextU (by dsimp only; omega) (by dsimp only; rw [mw_ne (by decide)]))
      (fun u hu1 hu2 => by dsimp only; rw [mw_ne (by unfold H4MemLayout.raL0; omega)]; exact hndHiU u hu1 hu2)
      (fun u hu => by
        dsimp only; rw [mw_ne (by unfold H4MemLayout.raL0; omega)]
        have hs' := hslotsU u hu
        exact ⟨hs'.1, hs'.2.1, hs'.2.2.1.trans (getElem!_pos leafIdxs u (by omega)).symm,
          hs'.2.2.2.1.trans (getElem!_pos leafDigs u (by omega)).symm⟩)
      (by dsimp only; rw [mw_ne (by decide), hscU.1])
      (by dsimp only; rw [mw_ne (by decide), startupConstsMem_constOne hscU]; rfl)
      (by dsimp only; rw [mw_ne (by decide), hscU.2.1])
      (by dsimp only; rw [mw_ne (by decide), hscU.2.2.1])
      (by dsimp only; rw [mw_ne (by decide), hkeepU_ge _ (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by unfold H4MemLayout.rCurLl H4MemLayout.cosetBuf; omega) (by unfold H4MemLayout.rCurLl H4MemLayout.leafVals; omega)
          (by unfold H4MemLayout.rCurLl H4MemLayout.leafTag H4MemLayout.roundFvs; omega), hrLl])
      (by omega)
      (fun j hj => by
        dsimp only; rw [mw_ne (by unfold H4MemLayout.curRootW H4MemLayout.raL0; omega),
          hkeepU_ge _ (by unfold H4MemLayout.curRootW H4MemLayout.raL0; omega)
            (by unfold H4MemLayout.curRootW H4MemLayout.arg0; omega) (by unfold H4MemLayout.curRootW H4MemLayout.arg1; omega)
            (by unfold H4MemLayout.curRootW H4MemLayout.arg2; omega) (by unfold H4MemLayout.curRootW H4MemLayout.b2NextH; omega)
            (by unfold H4MemLayout.curRootW H4MemLayout.b2HCur; omega) (by unfold H4MemLayout.curRootW H4MemLayout.b2PairId; omega)
            (by unfold H4MemLayout.curRootW H4MemLayout.t0; omega) (by unfold H4MemLayout.curRootW H4MemLayout.t2; omega)
            (by unfold H4MemLayout.curRootW H4MemLayout.t3; omega) (by unfold H4MemLayout.curRootW H4MemLayout.t4; omega)
            (by unfold H4MemLayout.curRootW H4MemLayout.t5; omega) (by unfold H4MemLayout.curRootW H4MemLayout.t6; omega)
            (by unfold H4MemLayout.curRootW H4MemLayout.t7; omega) (by unfold H4MemLayout.curRootW H4MemLayout.i0; omega)
            (by unfold H4MemLayout.curRootW H4MemLayout.i1; omega) (by unfold H4MemLayout.curRootW H4MemLayout.i2; omega)
            (by unfold H4MemLayout.curRootW H4MemLayout.xCur; omega) (by unfold H4MemLayout.curRootW H4MemLayout.nUnique; omega)
            (by unfold H4MemLayout.curRootW H4MemLayout.cosetBuf; omega) (by unfold H4MemLayout.curRootW H4MemLayout.leafVals; omega)
            (by unfold H4MemLayout.curRootW H4MemLayout.leafTag H4MemLayout.roundFvs; omega), hroot j hj])
      (by dsimp only; rw [mw_eq]; rfl) (by omega)
      hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hb.2.2.2.2.2.1 hrM1
  obtain ⟨_, fM3, hfM3, hrM3⟩ := elim_storeImm_abs (by rw [hstM]; ps_at h3f.hMdag, 1) (gl_lt_order_of_le_65536 (by decide)) hrM2
  obtain ⟨sM3, hsM3, hrM3⟩ : ∃ sM3, sM3 = _ ∧ runWhirVerFsmFuel table pubIo memSize tape fM3 sM3 = some true := ⟨_, rfl, hrM3⟩
  have hkeepM3_U : MemKept sU.mem sM3.mem (fun a => a ≠ H4MemLayout.raL0 ∧ a ≠ H4MemLayout.i0 ∧ MdagUntouched sp.L a) := fun a ha => by
    rw [hsM3]; dsimp only; rw [mw_ne ha.2.1, hkeptM a ha.2.2]; dsimp only; rw [mw_ne ha.1]
  have hscM3 : StartupConstsMem sM3.mem sp.p sp.isBridged :=
    startupConstsMem_preserved hscU (fun a ha => hkeepM3_U a ⟨by omega, by unfold H4MemLayout.raL0 H4MemLayout.i0 at *; omega,
      ⟨by unfold H4MemLayout.raL0 H4MemLayout.raL2 at *; omega, by unfold H4MemLayout.raL0 H4MemLayout.tmpSt at *; omega,
       by unfold H4MemLayout.raL0 H4MemLayout.b2NextH at *; omega, by unfold H4MemLayout.raL0 H4MemLayout.tmpDigW at *; omega,
       by unfold H4MemLayout.raL0 H4MemLayout.t0 H4MemLayout.t7 at *; omega, by unfold H4MemLayout.raL0 H4MemLayout.subI0 at *; omega,
       by unfold H4MemLayout.raL0 H4MemLayout.subI2 at *; omega, by unfold H4MemLayout.raL0 H4MemLayout.subT0 at *; omega,
       by unfold H4MemLayout.raL0 H4MemLayout.subT1 at *; omega, by unfold H4MemLayout.raL0 H4MemLayout.subT2 at *; omega,
       by unfold H4MemLayout.raL0 at *; omega⟩⟩)
  have hmdagBelowNd : ∀ a, a < sp.L.nodes → 1804 ≤ a → MdagUntouched sp.L a := fun a hlt hge =>
    ⟨by unfold H4MemLayout.raL2; omega, by unfold H4MemLayout.tmpSt; omega, by unfold H4MemLayout.b2NextH; omega,
     by unfold H4MemLayout.tmpDigW; omega, by unfold H4MemLayout.t0 H4MemLayout.t7; omega,
     by unfold H4MemLayout.subI0; omega, by unfold H4MemLayout.subI2; omega,
     by unfold H4MemLayout.subT0; omega, by unfold H4MemLayout.subT1; omega, by unfold H4MemLayout.subT2; omega, by omega⟩
  have hkeepM3_leaf : ∀ a, sp.L.leafTag ≤ a → a < sp.L.nodes → sM3.mem a = sU.mem a := fun a hlo hhi =>
    hkeepM3_U a ⟨by unfold H4MemLayout.raL0 H4MemLayout.leafTag H4MemLayout.roundFvs at *; omega,
      by unfold H4MemLayout.i0 H4MemLayout.leafTag H4MemLayout.roundFvs at *; omega,
      hmdagBelowNd a hhi (by unfold H4MemLayout.leafTag H4MemLayout.roundFvs at *; omega)⟩
  have hq1804 : 1804 ≤ H4MemLayout.queries := by
    unfold H4MemLayout.queries H4MemLayout.residual H4MemLayout.maxResidual H4MemLayout.gluedStart
      H4MemLayout.gluedY H4MemLayout.gluedCoeff H4MemLayout.maxGlued; omega
  have hqEqS_all : ∀ i < qCount, sM3.mem (H4MemLayout.queries + i) = s.mem (H4MemLayout.queries + i) := fun i hi => by
    rw [hkeepM3_U _ ⟨by unfold H4MemLayout.raL0; omega, by unfold H4MemLayout.i0; omega,
      hmdagBelowNd _ (by unfold H4MemLayout.nodes H4MemLayout.leafY H4MemLayout.leafFv H4MemLayout.leafTag H4MemLayout.roundFvs H4MemLayout.roundYs; omega) (by omega)⟩,
      hkeepU_ge _ (by unfold H4MemLayout.raL0; omega) (by unfold H4MemLayout.arg0; omega)
        (by unfold H4MemLayout.arg1; omega) (by unfold H4MemLayout.arg2; omega)
        (by unfold H4MemLayout.b2NextH; omega) (by unfold H4MemLayout.b2HCur; omega)
        (by unfold H4MemLayout.b2PairId; omega) (by unfold H4MemLayout.t0; omega)
        (by unfold H4MemLayout.t2; omega) (by unfold H4MemLayout.t3; omega)
        (by unfold H4MemLayout.t4; omega) (by unfold H4MemLayout.t5; omega)
        (by unfold H4MemLayout.t6; omega) (by unfold H4MemLayout.t7; omega)
        (by unfold H4MemLayout.i0; omega) (by unfold H4MemLayout.i1; omega)
        (by unfold H4MemLayout.i2; omega) (by unfold H4MemLayout.xCur; omega)
        (by unfold H4MemLayout.nUnique; omega) (by unfold H4MemLayout.cosetBuf; omega)
        (by unfold H4MemLayout.leafVals; omega)
        (by unfold H4MemLayout.leafTag H4MemLayout.roundFvs H4MemLayout.roundYs; omega)]
  -- Run `whir_map_loop` (`pcs.phase3f + 73 → pcs.phase3g`):
  obtain ⟨slotOf, fF, sF, hfF, hstepF, hstF, hmapF, hkeptF, hrF⟩ :=
    phase3df_mapLoop (r := r) (qCount := qCount) (nU := nU) (leafIdxs := leafIdxs) hs h3f hpcs hnoAlias
      hndLt hqLe hnULeMax hrLt hidxSz (by rw [hsM3]) hscM3
      (by rw [hkeepM3_U _ ⟨by decide, by decide,
            ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
             by decide, by decide, by unfold H4MemLayout.rCur; omega⟩⟩,
          hkeepU_ge _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by unfold H4MemLayout.rCur H4MemLayout.cosetBuf; omega)
            (by unfold H4MemLayout.rCur H4MemLayout.leafVals; omega)
            (by unfold H4MemLayout.rCur H4MemLayout.leafTag H4MemLayout.roundFvs; omega), hrCur])
      (by rw [hkeepM3_U _ ⟨by decide, by decide,
            ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
             by decide, by decide, by unfold H4MemLayout.rCurQ; omega⟩⟩,
          hkeepU_ge _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by unfold H4MemLayout.rCurQ H4MemLayout.cosetBuf; omega)
            (by unfold H4MemLayout.rCurQ H4MemLayout.leafVals; omega)
            (by unfold H4MemLayout.rCurQ H4MemLayout.leafTag H4MemLayout.roundFvs; omega), hrQ])
      (by rw [hsM3]; dsimp only; rw [mw_eq]; rfl)
      (fun i hi => by rw [hqEqS_all i hi]; exact ⟨_, (hqMem i hi (by omega) (by omega)).2⟩)
      (fun u hu => by
        rw [hkeepM3_leaf _ (by omega) (by unfold H4MemLayout.nodes H4MemLayout.leafY H4MemLayout.leafFv; omega)]
        exact (hslotsU u hu).2.2.2.2.2.2.2.1)
      (fun u hu1 hu2 => by
        rw [hkeepM3_leaf _ (by omega) (by unfold H4MemLayout.nodes H4MemLayout.leafY H4MemLayout.leafFv; omega),
          hkeptU _ ⟨by unfold H4MemLayout.raL0 H4MemLayout.leafTag H4MemLayout.roundFvs; omega,
            by unfold H4MemLayout.arg0 H4MemLayout.leafTag H4MemLayout.roundFvs; omega,
            by unfold H4MemLayout.arg1 H4MemLayout.leafTag H4MemLayout.roundFvs; omega,
            by unfold H4MemLayout.arg2 H4MemLayout.leafTag H4MemLayout.roundFvs; omega,
            by unfold H4MemLayout.b2NextH H4MemLayout.leafTag H4MemLayout.roundFvs; omega,
            by unfold H4MemLayout.b2HCur H4MemLayout.leafTag H4MemLayout.roundFvs; omega,
            by unfold H4MemLayout.b2PairId H4MemLayout.leafTag H4MemLayout.roundFvs; omega,
            by unfold H4MemLayout.t0 H4MemLayout.leafTag H4MemLayout.roundFvs; omega,
            by unfold H4MemLayout.t2 H4MemLayout.leafTag H4MemLayout.roundFvs; omega,
            by unfold H4MemLayout.t3 H4MemLayout.leafTag H4MemLayout.roundFvs; omega,
            by unfold H4MemLayout.t4 H4MemLayout.leafTag H4MemLayout.roundFvs; omega,
            by unfold H4MemLayout.t5 H4MemLayout.leafTag H4MemLayout.roundFvs; omega,
            by unfold H4MemLayout.t6 H4MemLayout.leafTag H4MemLayout.roundFvs; omega,
            by unfold H4MemLayout.t7 H4MemLayout.leafTag H4MemLayout.roundFvs; omega,
            by unfold H4MemLayout.i0 H4MemLayout.leafTag H4MemLayout.roundFvs; omega,
            by unfold H4MemLayout.i1 H4MemLayout.leafTag H4MemLayout.roundFvs; omega,
            by unfold H4MemLayout.i2 H4MemLayout.leafTag H4MemLayout.roundFvs; omega,
            by unfold H4MemLayout.xCur H4MemLayout.leafTag H4MemLayout.roundFvs; omega,
            by unfold H4MemLayout.cosetBuf H4MemLayout.leafTag H4MemLayout.roundFvs; omega,
            by unfold H4MemLayout.leafVals H4MemLayout.leafTag H4MemLayout.roundFvs; omega,
            by omega, by unfold H4MemLayout.leafFv; omega, by unfold H4MemLayout.leafY H4MemLayout.leafFv; omega,
            by unfold H4MemLayout.nodes H4MemLayout.leafY H4MemLayout.leafFv; omega⟩,
          hkeep7 _ ⟨by unfold H4MemLayout.nUnique H4MemLayout.leafTag H4MemLayout.roundFvs; omega,
            by unfold H4MemLayout.i0 H4MemLayout.leafTag H4MemLayout.roundFvs; omega⟩]
        exact htagLt u hu2) hrM3
  -- Assemble `qs`, `PrunedAuthTree`, `openingBytes`, and `foldedQueries`!
  classical
  have hslotInfo : ∀ u < nU, ∃ q < 2 ^ ll,
      (u, leafIdxs[u]!, leafDigs[u]!) ∈ tRoot.leaves ∧
      leafIdxs[u]! = Goldilocks.ofNat q ∧ tRoot.hasNode 0 0 q ∧
      tRoot.lookupDig blake2bWhirOracle 0 q = leafDigs[u]! := htRootLeaves
  -- Every query `i < qCount` matches `(ws[i] &&& mask).toNat`:
  let qs : Array Nat := Array.ofFn (n := qCount) fun i =>
    ((ws[i.val]'(by omega)) &&& (if ll == 0 then (0 : UInt64) else ((1 : UInt64) <<< ll.toUInt64) - 1)).toNat
  have hqsSz : qs.size = qCount := by simp [qs]
  have hqsSamp : sampleQueryIndicesWith blake2bWhirOracle chPow ll qCount = some (chQ, qs) :=
    sampleQueryIndicesWith_of_words (by omega) hchWords hqsSz
      (fun i hi hiw hiq => by simp only [qs, Array.getElem_ofFn])
  have hqMatch : ∀ i (hi : i < qCount),
      qs[i]'(by omega) < 2 ^ ll ∧
      leafIdxs[slotOf i]'(by obtain ⟨hsLt, _⟩ := hmapF i hi; omega) = Goldilocks.ofNat (qs[i]'(by omega)) := by
    intro i hi
    obtain ⟨hsLt, hqM, _, _⟩ := hmapF i hi
    have hqS : sM3.mem (H4MemLayout.queries + i) = s.mem (H4MemLayout.queries + i) := hqEqS_all i hi
    obtain ⟨qU, hqULt, _, hqUEq, _, _⟩ := hslotInfo (slotOf i) hsLt
    rw [getElem!_pos leafIdxs (slotOf i) (by omega)] at hqUEq
    have ⟨hquLt, hqm⟩ := hqMem i hi (by omega) (by omega)
    have hglEq : Goldilocks.ofNat qU =
        (Goldilocks.ofNat ((ws[i]'(by omega)).toNat % 2 ^ 32)).sub
          ((Goldilocks.ofNat (quots[i]'(by omega))).mul (Goldilocks.ofNat (2 ^ ll))) := by
      have h1 : GoldilocksExt5.embed (Goldilocks.ofNat qU) = s.mem (H4MemLayout.queries + i) := by
        rw [← hqUEq, ← hqM, hqS]
      rw [hqm] at h1; exact congrArg GoldilocksExt5.c0 h1
    have hqRec := query_div_mod_recover (ll := ll) (t1 := quots[i]'(by omega)) (q := qU)
      (w := ws[i]'(by omega)) (by omega) hquLt hqULt hglEq.symm
    have hqsAt : qs[i]'(by omega) = qU := by simp only [qs, Array.getElem_ofFn]; exact hqRec.symm
    exact ⟨by omega, by rwa [hqsAt]⟩
  -- Build `payFn : Nat → ByteArray` and prove uniqueness via `mdagTree_leaves_idx_inj`!
  let hasSlot (q : Nat) : Prop := q < 2 ^ ll ∧ ∃ u < nU, leafIdxs[u]! = Goldilocks.ofNat q
  let payFn (q : Nat) : ByteArray :=
    if h : hasSlot q then leafPays[Classical.choose h.2]! else ByteArray.empty
  let payloadOpt (q : Nat) : Option ByteArray :=
    if hasSlot q then some (payFn q) else none
  have hslotInj : ∀ u1 u2, u1 < nU → u2 < nU → leafIdxs[u1]! = leafIdxs[u2]! → u1 = u2 := by
    intro u1 u2 hu1 hu2 heq
    obtain ⟨_, _, hm1, _, _, _⟩ := hslotInfo u1 hu1
    obtain ⟨_, _, hm2, _, _, _⟩ := hslotInfo u2 hu2
    have hbd : (0 + 1) * 2 ^ ll ≤ Goldilocks.order := by
      have : 2 ^ ll ≤ 2 ^ 29 := Nat.pow_le_pow_right (by decide) hll
      unfold Goldilocks.order; omega
    exact mdagTree_leaves_idx_inj tRoot htRootVal rfl hbd hm1 hm2 heq
  have hpayAtSlot : ∀ u (hu : u < nU) (q : Nat), q < 2 ^ ll →
      leafIdxs[u]'(by omega) = Goldilocks.ofNat q →
      payFn q = leafPays[u]'(by omega) ∧ payloadOpt q = some (leafPays[u]'(by omega)) := by
    intro u hu q hqLt hidxEq
    have hhas : hasSlot q := ⟨hqLt, u, hu, by rw [getElem!_pos leafIdxs u (by omega)]; exact hidxEq⟩
    have hch := Classical.choose_spec hhas.2
    have huEq : Classical.choose hhas.2 = u :=
      hslotInj _ u hch.1 hu (by rw [hch.2, getElem!_pos leafIdxs u (by omega), hidxEq])
    have hp : payFn q = leafPays[u]'(by omega) := by
      simp only [payFn, hhas, ↓reduceDIte, huEq, getElem!_pos leafPays u (by omega)]
    exact ⟨hp, by simp only [payloadOpt, hhas, ↓reduceIte, hp]⟩
  let hT : PrunedAuthTree blake2bWhirOracle .whirLeaf curRoot ll :=
    prunedAuthTreeOfMdag tRoot htRootVal payloadOpt (fun slot q bs hmem hpay => by
      by_cases hhas : hasSlot q
      · simp only [payloadOpt, hhas, ↓reduceIte, Option.some.injEq] at hpay
        have hch := Classical.choose_spec hhas.2
        set u := Classical.choose hhas.2
        obtain ⟨qU, hqULt, _, hqUEq, _, hdigU⟩ := hslotInfo u hch.1
        have hqEq : q = qU := by
          by_contra hne
          have hlt1 : q < Goldilocks.order := by have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hll; unfold Goldilocks.order; omega
          have hlt2 : qU < Goldilocks.order := by have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hll; unfold Goldilocks.order; omega
          exact gl_ofNat_ne_of_ne hlt1 hlt2 hne (hch.2.symm.trans hqUEq)
        subst hqEq
        rw [hdigU, getElem!_pos leafDigs u (by omega), (hslotsU u hch.1).2.2.2.2.1, ← hpay]
        simp only [payFn, hhas, ↓reduceDIte]
        rw [show leafPays[Classical.choose hhas.2]! = leafPays[u]'(by omega) from getElem!_pos leafPays u (by omega)]; rfl
      · simp only [payloadOpt, hhas, ↓reduceIte] at hpay; cases hpay)
  let uniqueIdx := uniqueSortedIndices qs
  let sibs := extractMissingSiblings hT.dig ll 0 uniqueIdx
  let openingBytes := encodePrunedOpeningBackBytes uniqueIdx payFn sibs
  let payloads := qs.map payFn
  let foldedQueries : Array (GoldilocksExt5 × GoldilocksExt5) :=
    Array.ofFn (n := qCount) fun i => (sF.mem (sp.L.roundYs + i.val), sF.mem (sp.L.roundFvs + i.val))
  have hkeepAll : MemKept s.mem sF.mem (fun a => a ≠ H4MemLayout.raL0 ∧ a ≠ H4MemLayout.raL2 ∧
      a ≠ H4MemLayout.arg0 ∧ a ≠ H4MemLayout.arg1 ∧ a ≠ H4MemLayout.arg2 ∧
      a ≠ H4MemLayout.tmpSt ∧ a ≠ H4MemLayout.b2NextH ∧ a ≠ H4MemLayout.b2HCur ∧
      a ≠ H4MemLayout.b2PairId ∧ a ≠ H4MemLayout.nUnique ∧ a ≠ H4MemLayout.xCur ∧
      a ≠ H4MemLayout.i0 ∧ a ≠ H4MemLayout.i1 ∧ a ≠ H4MemLayout.i2 ∧
      a ≠ H4MemLayout.subI0 ∧ a ≠ H4MemLayout.subI2 ∧
      a ≠ H4MemLayout.subT0 ∧ a ≠ H4MemLayout.subT1 ∧ a ≠ H4MemLayout.subT2 ∧
      ¬(H4MemLayout.tmpDigW ≤ a ∧ a < H4MemLayout.tmpDigW + 8) ∧
      ¬(H4MemLayout.t0 ≤ a ∧ a < H4MemLayout.t7 + 1) ∧
      ¬(H4MemLayout.cosetBuf ≤ a ∧ a < H4MemLayout.cosetBuf + 8) ∧
      ¬(H4MemLayout.leafVals ≤ a ∧ a < H4MemLayout.leafVals + 40) ∧
      ¬(sp.L.roundYs ≤ a ∧ a < sp.L.nodes + 4096)) := fun a ha => by
    have hnotRf : ¬(sp.L.roundFvs ≤ a ∧ a < sp.L.roundFvs + qCount) := fun h =>
      ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 ⟨by unfold H4MemLayout.roundFvs at *; omega,
        by unfold H4MemLayout.nodes H4MemLayout.leafY H4MemLayout.leafFv H4MemLayout.leafTag H4MemLayout.roundFvs at *; omega⟩
    have hnotRy : ¬(sp.L.roundYs ≤ a ∧ a < sp.L.roundYs + qCount) := fun h =>
      ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 ⟨h.1,
        by unfold H4MemLayout.nodes H4MemLayout.leafY H4MemLayout.leafFv H4MemLayout.leafTag H4MemLayout.roundFvs at *; omega⟩
    have hnotT : ∀ addr, H4MemLayout.t0 ≤ addr → addr ≤ H4MemLayout.t7 → a ≠ addr := fun addr h1 h2 heq =>
      ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨by omega, by omega⟩
    rw [hkeptF a ⟨ha.2.2.2.2.2.2.2.2.2.2.2.1, hnotT _ (by decide) (by decide), hnotT _ (by decide) (by decide), hnotRf, hnotRy⟩,
      hkeepM3_U a ⟨ha.1, ha.2.2.2.2.2.2.2.2.2.2.2.1,
        ⟨ha.2.1, ha.2.2.2.2.2.1, ha.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         fun h => ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 ⟨by unfold H4MemLayout.nodes H4MemLayout.leafY H4MemLayout.leafFv H4MemLayout.leafTag H4MemLayout.roundFvs at *; omega, h.2⟩⟩⟩,
      hkeptU a ⟨ha.1, ha.2.2.1, ha.2.2.2.1, ha.2.2.2.2.1, ha.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.2.1,
        hnotT _ (by decide) (by decide), hnotT _ (by decide) (by decide), hnotT _ (by decide) (by decide),
        hnotT _ (by decide) (by decide), hnotT _ (by decide) (by decide), hnotT _ (by decide) (by decide),
        hnotT _ (by decide) (by decide), ha.2.2.2.2.2.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.2.2.2.2.2.1,
        ha.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.2.2.2.1,
        ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        fun h => ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 ⟨by unfold H4MemLayout.leafTag H4MemLayout.roundFvs at *; omega,
          by unfold H4MemLayout.nodes H4MemLayout.leafY H4MemLayout.leafFv at *; omega⟩,
        fun h => ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 ⟨by unfold H4MemLayout.leafFv H4MemLayout.leafTag H4MemLayout.roundFvs at *; omega,
          by unfold H4MemLayout.nodes H4MemLayout.leafY at *; omega⟩,
        fun h => ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 ⟨by unfold H4MemLayout.leafY H4MemLayout.leafFv H4MemLayout.leafTag H4MemLayout.roundFvs at *; omega,
          by unfold H4MemLayout.nodes at *; omega⟩,
        fun h => ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 ⟨by unfold H4MemLayout.nodes H4MemLayout.leafY H4MemLayout.leafFv H4MemLayout.leafTag H4MemLayout.roundFvs at *; omega,
          by omega⟩⟩,
      hkeep7 a ⟨ha.2.2.2.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.2.2.2.2.1⟩]
  refine ⟨qs, openingBytes, payloads, foldedQueries, fF, sF, hqsSz, by simp [payloads, hqsSz], by simp [foldedQueries],
    by have h1 : f7 < fuel := by clear * - hf1 hf2 hf3 hf4 hf5 hf6 hf7; omega
       clear * - h1 hfU hfM1 hfM2 hfM3 hfF; omega,
    by rw [hs7] at hstepU; rw [hsM3] at hstepF; clear * - hstepU hstepM hstepF; dsimp only at *; omega,
    hstF, hqsSamp, ?_, ?_, ?_, ?_, hkeepAll, hrF⟩
  · -- Back-cursor `readAndVerifyPrunedOpeningWith` acceptance!
    intro cur pre hsuf
    have hne : !qs.isEmpty = true := by simp [Array.isEmpty, hqsSz]; omega
    have hqIn : ∀ q ∈ qs.toList, q < 2 ^ ll ∧ hT.inTree 0 q ∧ hT.payload q = some (payFn q) ∧ (payFn q).size = payloadBytes := by
      intro q hmem
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
      rw [Array.length_toList, hqsSz] at hi
      rw [Array.getElem_toList]
      obtain ⟨hqLt, hidxEq⟩ := hqMatch i hi
      obtain ⟨hsLt, _⟩ := hmapF i hi
      obtain ⟨qU, hqULt, _, hqUEq, hnode, _⟩ := hslotInfo (slotOf i) hsLt
      rw [getElem!_pos leafIdxs (slotOf i) (by omega)] at hqUEq
      have hqEq : qs[i]'(by omega) = qU := by
        by_contra hne'
        have hlt1 : qs[i]'(by omega) < Goldilocks.order := by have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hll; unfold Goldilocks.order; omega
        have hlt2 : qU < Goldilocks.order := by have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hll; unfold Goldilocks.order; omega
        exact gl_ofNat_ne_of_ne hlt1 hlt2 hne' (hidxEq.symm.trans hqUEq)
      obtain ⟨hpEq, hpOpt⟩ := hpayAtSlot (slotOf i) hsLt (qs[i]'(by omega)) hqLt hidxEq
      exact ⟨hqLt, by rw [hqEq]; exact hnode, by rw [hpEq]; exact hpOpt, by rw [hpEq]; exact (hslotsU (slotOf i) hsLt).2.2.2.2.2.1⟩
    have hsufOpen : HasBackSuffix cur openingBytes := by
      rcases hsuf with ⟨hfb, hbc, hext⟩
      rw [ByteArray.size_append] at hfb hext
      have ⟨hb, _⟩ := byteArray_extract_sub hbc (by omega) hext
      exact ⟨by omega, hbc, hb⟩
    exact ⟨prunedAuthTree_readAndVerify hT cur qs payFn hne hqIn hsufOpen,
      (readBackBytes_of_hasBackSuffix hsuf).2⟩
  · -- Per-query decode + combine + cosetLeafPoint + foldCosetLeaf match!
    intro i hi
    obtain ⟨hsLt, _, hrfM, hryM⟩ := hmapF i hi
    obtain ⟨hqLt, hidxEq⟩ := hqMatch i hi
    obtain ⟨hpEq, _⟩ := hpayAtSlot (slotOf i) hsLt (qs[i]'(by omega)) hqLt hidxEq
    have hpayAt : payloads[i]'(by simp [payloads, hqsSz]; omega) = leafPays[slotOf i]'(by omega) := by
      simp only [payloads, Array.getElem_map]; exact hpEq
    have hslot := hslotsU (slotOf i) hsLt
    have hidxToNat : (leafIdxs[slotOf i]'(by omega)).toNat = qs[i]'(by omega) := by
      rw [hidxEq]; exact gl_toNat_ofNat_lt (by have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hll; unfold Goldilocks.order; omega)
    obtain ⟨xLeaf, leafYBase, leafFv, hxEq, hflEq, hfvEq, hlyEq⟩ :=
      hslot.2.2.2.2.2.2.2.2 ll hll (by rw [hidxToNat]; exact hqLt)
    rw [hidxToNat] at hxEq
    have hryEq : sF.mem (sp.L.roundYs + i) = GoldilocksExt5.embed leafYBase := by
      rw [hryM, hkeepM3_leaf _ (by unfold H4MemLayout.leafY H4MemLayout.leafFv; omega) (by unfold H4MemLayout.nodes; omega), hlyEq]
    have hrfEq : sF.mem (sp.L.roundFvs + i) = leafFv := by
      rw [hrfM, hkeepM3_leaf _ (by unfold H4MemLayout.leafFv; omega) (by unfold H4MemLayout.nodes H4MemLayout.leafY; omega), hfvEq]
    exact ⟨leafCombs[slotOf i]'(by omega), xLeaf, leafYBase, leafFv, by rw [hpayAt]; exact hslot.2.2.2.2.2.2.1,
      hxEq, hflEq, by simp only [foldedQueries, Array.getElem_ofFn, hryEq, hrfEq], hryEq, hrfEq⟩
  · -- `CoreFrame sp sF`:
    refine ⟨b2NextHOk_preserved hnextM (by rw [hsM3] at hstepF; dsimp only at hstepF ⊢; omega)
        (by rw [hkeptF _ ⟨by decide, by decide, by decide, by unfold H4MemLayout.b2NextH H4MemLayout.roundFvs; omega,
            by unfold H4MemLayout.b2NextH; omega⟩, hsM3]; dsimp only; rw [mw_ne (by decide)]),
      startupConstsMem_preserved hscM3 (fun a ha => hkeptF a ⟨by unfold H4MemLayout.raL0 H4MemLayout.i0 at *; omega,
        by unfold H4MemLayout.raL0 H4MemLayout.t0 at *; omega, by unfold H4MemLayout.raL0 H4MemLayout.t1 at *; omega,
        by unfold H4MemLayout.raL0 H4MemLayout.roundFvs at *; omega, by unfold H4MemLayout.raL0 at *; omega⟩),
      bitrevTablesMem_preserved hbtU (fun a ha => by
        rw [hkeptF a ⟨by unfold H4MemLayout.bitrevT0 H4MemLayout.i0 at *; omega,
          by unfold H4MemLayout.bitrevT0 H4MemLayout.t0 at *; omega, by unfold H4MemLayout.bitrevT0 H4MemLayout.t1 at *; omega,
          by unfold H4MemLayout.bitrevT3 H4MemLayout.roundFvs at *; omega, by unfold H4MemLayout.bitrevT3 at *; omega⟩,
          hkeepM3_U a ⟨by unfold H4MemLayout.bitrevT0 H4MemLayout.raL0 at *; omega,
            by unfold H4MemLayout.bitrevT0 H4MemLayout.i0 at *; omega,
            ⟨by unfold H4MemLayout.bitrevT0 H4MemLayout.raL2 at *; omega, by unfold H4MemLayout.bitrevT0 H4MemLayout.tmpSt at *; omega,
             by unfold H4MemLayout.bitrevT0 H4MemLayout.b2NextH at *; omega, by unfold H4MemLayout.bitrevT0 H4MemLayout.tmpDigW at *; omega,
             by unfold H4MemLayout.bitrevT0 H4MemLayout.t0 H4MemLayout.t7 at *; omega, by unfold H4MemLayout.bitrevT0 H4MemLayout.subI0 at *; omega,
             by unfold H4MemLayout.bitrevT0 H4MemLayout.subI2 at *; omega, by unfold H4MemLayout.bitrevT0 H4MemLayout.subT0 at *; omega,
             by unfold H4MemLayout.bitrevT0 H4MemLayout.subT1 at *; omega, by unfold H4MemLayout.bitrevT0 H4MemLayout.subT2 at *; omega,
             by unfold H4MemLayout.bitrevT3 at *; omega⟩⟩]),
      fun u hu => by
        rw [hkeptF _ ⟨by unfold H4MemLayout.i0; omega, by unfold H4MemLayout.t0; omega, by unfold H4MemLayout.t1; omega,
          by unfold H4MemLayout.nodes H4MemLayout.leafY H4MemLayout.leafFv H4MemLayout.leafTag; omega,
          by unfold H4MemLayout.nodes H4MemLayout.leafY H4MemLayout.leafFv H4MemLayout.leafTag H4MemLayout.roundFvs; omega⟩,
          hsM3]; dsimp only; rw [mw_ne (by unfold H4MemLayout.i0; omega)]; exact hndClrM u hu⟩
  · -- `LeafTagLtRound sp.L sF.mem (r + 1)`:
    intro u hu
    have hkeptTag : sF.mem (sp.L.leafTag + u) = sU.mem (sp.L.leafTag + u) := by
      rw [hkeptF _ ⟨by unfold H4MemLayout.i0 H4MemLayout.leafTag H4MemLayout.roundFvs; omega,
        by unfold H4MemLayout.t0 H4MemLayout.leafTag H4MemLayout.roundFvs; omega,
        by unfold H4MemLayout.t1 H4MemLayout.leafTag H4MemLayout.roundFvs; omega,
        by unfold H4MemLayout.leafTag; omega, by unfold H4MemLayout.leafTag H4MemLayout.roundFvs; omega⟩,
        hkeepM3_leaf _ (by omega) (by unfold H4MemLayout.nodes H4MemLayout.leafY H4MemLayout.leafFv; omega)]
    rw [hkeptTag]
    by_cases hlt : u < nU
    · exact ⟨r + 1, le_refl _, by rw [(hslotsU u hlt).2.2.2.2.2.2.2.1]⟩
    · obtain ⟨k, hkLe, hkEq⟩ := htagLt u hu
      refine ⟨k, by omega, ?_⟩
      rw [hkeptU _ ⟨by unfold H4MemLayout.raL0 H4MemLayout.leafTag H4MemLayout.roundFvs; omega,
        by unfold H4MemLayout.arg0 H4MemLayout.leafTag H4MemLayout.roundFvs; omega,
        by unfold H4MemLayout.arg1 H4MemLayout.leafTag H4MemLayout.roundFvs; omega,
        by unfold H4MemLayout.arg2 H4MemLayout.leafTag H4MemLayout.roundFvs; omega,
        by unfold H4MemLayout.b2NextH H4MemLayout.leafTag H4MemLayout.roundFvs; omega,
        by unfold H4MemLayout.b2HCur H4MemLayout.leafTag H4MemLayout.roundFvs; omega,
        by unfold H4MemLayout.b2PairId H4MemLayout.leafTag H4MemLayout.roundFvs; omega,
        by unfold H4MemLayout.t0 H4MemLayout.leafTag H4MemLayout.roundFvs; omega,
        by unfold H4MemLayout.t2 H4MemLayout.leafTag H4MemLayout.roundFvs; omega,
        by unfold H4MemLayout.t3 H4MemLayout.leafTag H4MemLayout.roundFvs; omega,
        by unfold H4MemLayout.t4 H4MemLayout.leafTag H4MemLayout.roundFvs; omega,
        by unfold H4MemLayout.t5 H4MemLayout.leafTag H4MemLayout.roundFvs; omega,
        by unfold H4MemLayout.t6 H4MemLayout.leafTag H4MemLayout.roundFvs; omega,
        by unfold H4MemLayout.t7 H4MemLayout.leafTag H4MemLayout.roundFvs; omega,
        by unfold H4MemLayout.i0 H4MemLayout.leafTag H4MemLayout.roundFvs; omega,
        by unfold H4MemLayout.i1 H4MemLayout.leafTag H4MemLayout.roundFvs; omega,
        by unfold H4MemLayout.i2 H4MemLayout.leafTag H4MemLayout.roundFvs; omega,
        by unfold H4MemLayout.xCur H4MemLayout.leafTag H4MemLayout.roundFvs; omega,
        by unfold H4MemLayout.cosetBuf H4MemLayout.leafTag H4MemLayout.roundFvs; omega,
        by unfold H4MemLayout.leafVals H4MemLayout.leafTag H4MemLayout.roundFvs; omega,
        by omega, by unfold H4MemLayout.leafFv; omega, by unfold H4MemLayout.leafY H4MemLayout.leafFv; omega,
        by unfold H4MemLayout.nodes H4MemLayout.leafY H4MemLayout.leafFv; omega⟩,
        hkeep7 _ ⟨by unfold H4MemLayout.nUnique H4MemLayout.leafTag H4MemLayout.roundFvs; omega,
          by unfold H4MemLayout.i0 H4MemLayout.leafTag H4MemLayout.roundFvs; omega⟩, hkEq]

end OpenMapFsm

end Cryptix.CertiWHIR.Exec.WhirVerSchedule

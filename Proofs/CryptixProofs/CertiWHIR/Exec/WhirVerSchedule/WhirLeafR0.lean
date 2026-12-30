import CryptixProofs.CertiWHIR.Exec.WhirVerSchedule.WhirLeafPayloads

/-!
# WHIR Phase 3d Round-0 Leaf Hashing (`WhirLeafR0`)

Proves `phase3d_r0Leaf_spec` (`pcs.phase3d + 27 → pcs.phase3f`, `r = 0`): `10`-block streaming
`BLAKE2b-512` (`domId = 3 = .whirLeaf`) + `opMrkLeafR0Even`/`Odd` + `opMHorner`!
-/

set_option autoImplicit false

namespace Cryptix.CertiWHIR.Exec.WhirVerSchedule

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7 Cryptix.CertiWHIR
  Cryptix.CertiWHIR.Ext5Air Cryptix.CertiWHIR.Blake2b512Air Cryptix.CertiWHIR.Hop4Air
  Cryptix.CertiWHIR.Hop3Air Cryptix.CertiWHIR.Exec.Ext5AirSound

section LeafR0Fsm

variable {table : Array PhaseEntry} {pubIo : PubIoMap} {memSize : Nat} {tape : FsmTape}
/-- **Round-0 Leaf Hashing Spec** (`pcs.phase3d + 27 → pcs.phase3f`):
hashes `10` blocks (`20` columns × `8` base vals = `1,280 B`) under `Blake2bDomain.whirLeaf`
(`domId = 3`), accumulates `cosetBuf[u] := ∑_c batchGamma^c * cols[c][u]`, and stores the
resulting leaf digest handle `hLeaf` in `t6`! -/
theorem phase3d_r0Leaf_spec {sp : ScheduleParams} {pcs : SubPc} {fuel : Nat}
    {batchGamma : GoldilocksExt5} {s : FsmState}
    (h3d : Phase3dSlices table sp pcs)
    (hpcs : pcs = SubPc.ofOffset sp.off)
    (hst : s.st = pcs.phase3d + 27)
    (hnext : B2NextHOk s)
    (hsc : StartupConstsMem s.mem sp.p sp.isBridged)
    (hbg : s.mem H4MemLayout.batchGamma = batchGamma)
    (hcos0 : ∀ u < 8, s.mem (H4MemLayout.cosetBuf + u) = GoldilocksExt5.zero)
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true) :
    ∃ (cols : Array (Array Goldilocks)) (combinedVals : Array GoldilocksExt5)
      (hLeaf f' : Nat) (s' : FsmState),
      cols.size = 20 ∧ (∀ c (_ : c < 20) (hc' : c < cols.size), (cols[c]'hc').size = 8) ∧
      combinedVals.size = 8 ∧ f' < fuel ∧ s.step < s'.step ∧ s'.st = pcs.phase3f ∧
      hLeaf < 2 ^ 60 ∧
      decodeBaseColsLeaf (r0PayloadOfCols cols) 20 8 = some cols ∧
      combineBaseColsLeaf cols batchGamma 8 = some combinedVals ∧
      tape.b2Table hLeaf = Blake2bDomain.whirLeaf.hashBytes (r0PayloadOfCols cols) ∧
      (s'.mem H4MemLayout.t6).c0 = Goldilocks.ofNat hLeaf ∧
      MemHasExt5Array s'.mem H4MemLayout.cosetBuf combinedVals ∧
      B2NextHOk s' ∧
      MemKept s.mem s'.mem (fun a => a ≠ H4MemLayout.b2NextH ∧ a ≠ H4MemLayout.b2HCur ∧
        a ≠ H4MemLayout.b2PairId ∧ a ≠ H4MemLayout.t5 ∧ a ≠ H4MemLayout.t6 ∧ a ≠ H4MemLayout.t7 ∧
        a ≠ H4MemLayout.i1 ∧ a ≠ H4MemLayout.i2 ∧
        ¬(H4MemLayout.cosetBuf ≤ a ∧ a < H4MemLayout.cosetBuf + 8)) ∧
      runWhirVerFsmFuel table pubIo memSize tape f' s' = some true := by
  have hbLt : pcs.phase3d + 86 < Goldilocks.order := by
    subst hpcs; unfold SubPc.ofOffset ScheduleParams.off; cases sp.isBridged <;> decide
  have h3fLt : pcs.phase3f < Goldilocks.order := by
    subst hpcs; unfold SubPc.ofOffset ScheduleParams.off; cases sp.isBridged <;> decide
  -- `b+27..30`: `loadY constOne; storeImm t6 3; storeImm i1 0; storeImm t7 0`
  obtain ⟨_, f1, hf1, hr1⟩ := elim_loadY_abs (by rw [hst]; ps_at h3d.hCosZ, 7) (gl_lt_order_of_le_65536 (by decide)) hrun
  obtain ⟨_, f2, hf2, hr2⟩ := elim_storeImm_abs (by ps_at h3d.hCosZ, 8) (gl_lt_order_of_le_65536 (by decide)) hr1; dsimp only at hr2
  obtain ⟨_, f3, hf3, hr3⟩ := elim_storeImm_abs (by ps_at h3d.hCosZ, 9) (gl_lt_order_of_le_65536 (by decide)) hr2; dsimp only at hr3
  obtain ⟨_, f4, hf4, hr4⟩ := elim_storeImm_abs (by ps_at h3d.hCosZ, 10) (gl_lt_order_of_le_65536 (by decide)) hr3; dsimp only at hr4
  obtain ⟨s4, hs4, hr4⟩ : ∃ s4, s4 = _ ∧ runWhirVerFsmFuel table pubIo memSize tape f4 s4 = some true := ⟨_, rfl, hr4⟩
  let r0Keep : Nat → Prop := fun a => a ≠ H4MemLayout.b2NextH ∧ a ≠ H4MemLayout.b2HCur ∧
    a ≠ H4MemLayout.b2PairId ∧ a ≠ H4MemLayout.t5 ∧ a ≠ H4MemLayout.t6 ∧ a ≠ H4MemLayout.t7 ∧
    a ≠ H4MemLayout.i1 ∧ a ≠ H4MemLayout.i2 ∧ ¬(H4MemLayout.cosetBuf ≤ a ∧ a < H4MemLayout.cosetBuf + 8)
  -- Helper: run the 2-column inner loop `r0_col_loop` (`b+42..62 → b+63`):
  have hcolPair : ∀ {bIdx hCur fC : Nat} {sC : FsmState} {colsPre : Array (Array Goldilocks)},
      sC.st = pcs.phase3d + 42 → colsPre.size = 2 * bIdx → bIdx < 10 →
      (∀ c (hc : c < colsPre.size), (colsPre[c]'hc).size = 8) →
      sC.mem H4MemLayout.constZero = GoldilocksExt5.zero →
      sC.mem H4MemLayout.batchGamma = batchGamma →
      sC.mem H4MemLayout.i2 = GoldilocksExt5.embed (Goldilocks.ofNat 0) →
      (sC.mem H4MemLayout.b2PairId).c0 = Goldilocks.ofNat (8 * hCur) →
      hCur < 2 ^ 60 →
      sC.y = powExt5 batchGamma (2 * bIdx) →
      (∀ u < 8, sC.mem (H4MemLayout.cosetBuf + u) = colCombAcc colsPre batchGamma u (2 * bIdx)) →
      runWhirVerFsmFuel table pubIo memSize tape fC sC = some true →
      ∃ (c0 c1 : Array Goldilocks) (fD : Nat) (sD : FsmState),
        c0.size = 8 ∧ c1.size = 8 ∧ fD < fC ∧ sC.step < sD.step ∧ sD.st = pcs.phase3d + 63 ∧
        sD.y = powExt5 batchGamma (2 * bIdx + 2) ∧
        packTableBlock tape.packTable hCur =
          blockOfWords (fun i => if i < 8 then (c0[i]!).val else (c1[i - 8]!).val) ∧
        (∀ u < 8, sD.mem (H4MemLayout.cosetBuf + u) =
          colCombAcc ((colsPre.push c0).push c1) batchGamma u (2 * bIdx + 2)) ∧
        MemKept sC.mem sD.mem (fun a => a ≠ H4MemLayout.b2PairId ∧ a ≠ H4MemLayout.t5 ∧
          a ≠ H4MemLayout.i2 ∧ ¬(H4MemLayout.cosetBuf ≤ a ∧ a < H4MemLayout.cosetBuf + 8)) ∧
        runWhirVerFsmFuel table pubIo memSize tape fD sD = some true := by
    intro bIdx hCur fC sC colsPre hstC hpreSz hb10 hpreCol hzeroC hbgC hi2C hpidC hhCurLt hyC hcosC hrC
    -- Unroll `i2 = 0`, `i2 = 1`, exit `i2 = 2`:
    have honeCol : ∀ {i2v pairB colIdx f0 : Nat} {s0 : FsmState} {colsA : Array (Array Goldilocks)},
        i2v < 2 → colsA.size = colIdx → colIdx < 20 →
        s0.st = pcs.phase3d + 42 →
        s0.mem H4MemLayout.constZero = GoldilocksExt5.zero →
        s0.mem H4MemLayout.batchGamma = batchGamma →
        (s0.mem H4MemLayout.i2).c0 = Goldilocks.ofNat i2v →
        (s0.mem H4MemLayout.b2PairId).c0 = Goldilocks.ofNat pairB →
        pairB + 4 < Goldilocks.order →
        s0.y = powExt5 batchGamma colIdx →
        (∀ u < 8, s0.mem (H4MemLayout.cosetBuf + u) = colCombAcc colsA batchGamma u colIdx) →
        runWhirVerFsmFuel table pubIo memSize tape f0 s0 = some true →
        ∃ (col : Array Goldilocks) (f1 : Nat) (s1 : FsmState),
          col.size = 8 ∧ f1 < f0 ∧ s0.step < s1.step ∧ s1.st = pcs.phase3d + 42 ∧
          (s1.mem H4MemLayout.i2).c0 = Goldilocks.ofNat (i2v + 1) ∧
          (s1.mem H4MemLayout.b2PairId).c0 = Goldilocks.ofNat (pairB + 4) ∧
          s1.y = powExt5 batchGamma (colIdx + 1) ∧
          (∀ k (_ : k < 4) (h1 : 2 * k < col.size) (h2 : 2 * k + 1 < col.size),
            tape.packTable (pairB + k) = ((col[2 * k]'h1).val, (col[2 * k + 1]'h2).val)) ∧
          (∀ u < 8, s1.mem (H4MemLayout.cosetBuf + u) = colCombAcc (colsA.push col) batchGamma u (colIdx + 1)) ∧
          MemKept s0.mem s1.mem (fun a => a ≠ H4MemLayout.b2PairId ∧ a ≠ H4MemLayout.t5 ∧
            a ≠ H4MemLayout.i2 ∧ ¬(H4MemLayout.cosetBuf ≤ a ∧ a < H4MemLayout.cosetBuf + 8)) ∧
          runWhirVerFsmFuel table pubIo memSize tape f1 s1 = some true := by
      intro i2v pairB colIdx f0 s0 colsA hi2Lt hcsz hc20 hst0 hz0 hbg0 hi20 hpid0 hpbLt hy0 hcos0 hr0
      obtain ⟨_, fa, hfa, hra⟩ := elim_loadA0_abs (by rw [hst0]; ps_at h3d.hCosZ, 22) (gl_lt_order_of_le_65536 (by decide)) hr0
      obtain ⟨fb, hfb, hrb⟩ := elim_brEq_notTaken (by ps_at h3d.hCosZ, 23) (by omega)
        (by dsimp only; rw [hi20]; exact gl_ofNat_ne_of_ne (by unfold Goldilocks.order; omega) (by decide) (by omega)) hra
      obtain ⟨_, fc, hfc, hrc⟩ := elim_loadE_abs (by ps_at h3d.hCosZ, 24) (gl_lt_order_of_le_65536 (by decide)) hrb; dsimp only at hrc
      obtain ⟨fd, hfd, hrd⟩ := elim_setA0 (by ps_at h3d.hCosZ, 25) hrc; dsimp only at hrd
      obtain ⟨col, fe, se, hcolSz, hfe, hstepe, hste, _, hee, hye, hpk, hcosE, hkeptE, hre⟩ :=
        elim_leaf8Lanes (aStart := 0) (pairBase := pairB) (yVal := powExt5 batchGamma colIdx) h3d.hR0Lanes
          rfl rfl (by dsimp only; exact hpid0) (by dsimp only; exact hy0)
          (by unfold H4MemLayout.cosetBuf Goldilocks.order; omega) hpbLt hrd
      obtain ⟨_, ff, hff, hrf⟩ := elim_storeE_abs (by rw [hste]; ps_at h3d.hR0ColT, 0) (gl_lt_order_of_le_65536 (by decide)) hre
      obtain ⟨_, fg, hfg, hrg⟩ := elim_loadE_abs (by ps_at h3d.hR0ColT, 1) (gl_lt_order_of_le_65536 (by decide)) hrf; dsimp only at hrg
      obtain ⟨fh, hfh, hrh⟩ := elim_setA0 (by ps_at h3d.hR0ColT, 2) hrg; dsimp only at hrh
      obtain ⟨fi, hfi, hri⟩ := elim_movJ (by ps_at h3d.hR0ColT, 3) hrh; dsimp only at hri
      obtain ⟨_, fj, hfj, hrj⟩ := elim_horner_once (by ps_at h3d.hR0ColT, 4) rfl (gl_lt_order_of_le_65536 (by decide)) hri; dsimp only at hrj
      obtain ⟨_, fk, hfk, hrk⟩ := elim_storeE_abs (by ps_at h3d.hR0ColT, 5) (gl_lt_order_of_le_65536 (by decide)) hrj; dsimp only at hrk
      obtain ⟨_, fl, hfl, hrl⟩ := elim_loadY_abs (by ps_at h3d.hR0ColT, 6) (gl_lt_order_of_le_65536 (by decide)) hrk; dsimp only at hrl
      obtain ⟨_, fm, hfm, hrm⟩ := elim_incMem (by ps_at h3d.hR0IncC, 0) (by ps_at h3d.hR0IncC, 1)
        (gl_lt_order_of_le_65536 (by decide)) hrl; dsimp only at hrm
      obtain ⟨sm, hsm, hrm⟩ : ∃ sm, sm = _ ∧ runWhirVerFsmFuel table pubIo memSize tape fm sm = some true := ⟨_, rfl, hrm⟩
      have haccEq : ∀ u (hu : u < 8), colCombAcc (colsA.push col) batchGamma u colIdx =
          colCombAcc colsA batchGamma u colIdx := by
        intro u hu
        have hstep : ∀ k (hk : k ≤ colIdx), colCombAcc (colsA.push col) batchGamma u k = colCombAcc colsA batchGamma u k := by
          intro k; induction k with
          | zero => intro _; rfl
          | succ k' ihk =>
            intro hk'; dsimp only [colCombAcc]
            rw [ihk (by omega), getElem!_pos (colsA.push col) k' (by rw [Array.size_push]; omega),
              Array.getElem_push_lt (by omega), ← getElem!_pos colsA k' (by omega)]
        exact hstep colIdx (le_refl _)
      refine ⟨col, fm, sm, hcolSz, by clear * - hfa hfb hfc hfd hfe hff hfg hfh hfi hfj hfk hfl hfm; omega,
        by rw [hsm]; dsimp only at hstepe ⊢; omega, by rw [hsm],
        by rw [hsm]; dsimp only; rw [mw_eq]; dsimp only [GoldilocksExt5.embed]
           rw [mw_ne (by decide), mw_ne (by decide), hkeptE _ (by unfold H4MemLayout.i2 H4MemLayout.cosetBuf; omega)]
           dsimp only; rw [hi20, show Goldilocks.one = Goldilocks.ofNat 1 from rfl, gl_ofNat_add],
        by rw [hsm]; dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_eq]; exact hee,
        by rw [hsm]; dsimp only; rw [mw_eq, mw_ne (by decide), hkeptE _ (by unfold H4MemLayout.batchGamma H4MemLayout.cosetBuf; omega),
            mw_ne (by decide), hkeptE _ (by unfold H4MemLayout.constZero H4MemLayout.cosetBuf; omega)]
           dsimp only; rw [hbg0, hz0, hye]
           apply toModel_injective; simp only [ext5_toModel_add, ext5_toModel_zero, add_zero, powExt5_succ_comm],
        hpk,
        fun u hu => by
          rw [hsm]; dsimp only
          rw [mw_ne (by unfold H4MemLayout.cosetBuf H4MemLayout.i2; omega),
            mw_ne (by unfold H4MemLayout.cosetBuf H4MemLayout.t5; omega),
            mw_ne (by unfold H4MemLayout.cosetBuf H4MemLayout.b2PairId; omega)]
          have hce := hcosE u hu (by omega); rw [Nat.add_zero] at hce; rw [hce]; dsimp only
          rw [hcos0 u hu, ← haccEq u hu]; dsimp only [colCombAcc]
          rw [getElem!_pos (colsA.push col) colIdx (by rw [Array.size_push]; omega),
            show (colsA.push col)[colIdx]'(by rw [Array.size_push]; omega) = col by
              simp only [Array.getElem_push, show ¬(colIdx < colsA.size) by omega, ↓reduceDIte],
            getElem!_pos col u (by omega)]
          apply toModel_injective; simp only [ext5_toModel_add]; ring,
        fun a ha => by
          rw [hsm]; dsimp only; rw [mw_ne ha.2.2.1, mw_ne ha.2.1, mw_ne ha.1,
            hkeptE a (by simpa [Nat.add_zero] using ha.2.2.2)], hrm⟩
    obtain ⟨c0, f1, s1, hc0Sz, hf1, hst1s, hst1, hi2_1, hpid1, hy1, hpk0, hcos1, hk1, hr1⟩ :=
      honeCol (i2v := 0) (pairB := 8 * hCur) (colIdx := 2 * bIdx) (by decide) hpreSz (by omega) hstC
        hzeroC hbgC (by rw [hi2C]; rfl) hpidC (by unfold Goldilocks.order; omega) hyC hcosC hrC
    obtain ⟨c1, f2, s2, hc1Sz, hf2, hst2s, hst2, hi2_2, _, hy2, hpk1, hcos2, hk2, hr2⟩ :=
      honeCol (i2v := 1) (pairB := 8 * hCur + 4) (colIdx := 2 * bIdx + 1) (by decide) (by rw [Array.size_push, hpreSz])
        (by omega) hst1
        (by rw [hk1 _ ⟨by decide, by decide, by decide, by unfold H4MemLayout.constZero H4MemLayout.cosetBuf; omega⟩, hzeroC])
        (by rw [hk1 _ ⟨by decide, by decide, by decide, by unfold H4MemLayout.batchGamma H4MemLayout.cosetBuf; omega⟩, hbgC])
        hi2_1 hpid1 (by unfold Goldilocks.order; omega) hy1 hcos1 hr1
    obtain ⟨_, f3, hf3, hr3⟩ := elim_loadA0_abs (by rw [hst2]; ps_at h3d.hCosZ, 22) (gl_lt_order_of_le_65536 (by decide)) hr2
    obtain ⟨f4, hf4, hr4⟩ := elim_brEq_taken (by ps_at h3d.hCosZ, 23) (by omega) (by dsimp only; exact hi2_2) hr3
    dsimp only at hr4
    obtain ⟨s4', hs4', hr4⟩ : ∃ s4', s4' = _ ∧ runWhirVerFsmFuel table pubIo memSize tape f4 s4' = some true := ⟨_, rfl, hr4⟩
    refine ⟨c0, c1, f4, s4', hc0Sz, hc1Sz, by omega, by rw [hs4']; dsimp only at hst1s hst2s ⊢; omega, by rw [hs4'],
      by rw [hs4']; exact hy2, ?_, by rw [hs4']; exact hcos2,
      fun a ha => by rw [hs4']; dsimp only; rw [hk2 a ha, hk1 a ha], hr4⟩
    apply blake2b_block_ext_words; intro i hi
    rw [blockWord_blockOfWords _ hi]
    have hieq : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
                i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
    rcases hieq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hp := hpk0 0 (by decide) (by omega) (by omega); rw [Nat.add_zero] at hp; unfold packTableBlock blockWord; simp [hp, getElem!_pos c0 0 (by omega)]
    · have hp := hpk0 0 (by decide) (by omega) (by omega); rw [Nat.add_zero] at hp; unfold packTableBlock blockWord; simp [hp, getElem!_pos c0 1 (by omega)]
    · have hp := hpk0 1 (by decide) (by omega) (by omega); unfold packTableBlock blockWord; simp [hp, getElem!_pos c0 2 (by omega)]
    · have hp := hpk0 1 (by decide) (by omega) (by omega); unfold packTableBlock blockWord; simp [hp, getElem!_pos c0 3 (by omega)]
    · have hp := hpk0 2 (by decide) (by omega) (by omega); unfold packTableBlock blockWord; simp [hp, getElem!_pos c0 4 (by omega)]
    · have hp := hpk0 2 (by decide) (by omega) (by omega); unfold packTableBlock blockWord; simp [hp, getElem!_pos c0 5 (by omega)]
    · have hp := hpk0 3 (by decide) (by omega) (by omega); unfold packTableBlock blockWord; simp [hp, getElem!_pos c0 6 (by omega)]
    · have hp := hpk0 3 (by decide) (by omega) (by omega); unfold packTableBlock blockWord; simp [hp, getElem!_pos c0 7 (by omega)]
    · have hp := hpk1 0 (by decide) (by omega) (by omega); unfold packTableBlock blockWord; simp [hp, getElem!_pos c1 0 (by omega)]
    · have hp := hpk1 0 (by decide) (by omega) (by omega); unfold packTableBlock blockWord; simp [hp, getElem!_pos c1 1 (by omega)]
    · have hp := hpk1 1 (by decide) (by omega) (by omega); unfold packTableBlock blockWord; simp [hp, getElem!_pos c1 2 (by omega)]
    · have hp := hpk1 1 (by decide) (by omega) (by omega); unfold packTableBlock blockWord; simp [hp, getElem!_pos c1 3 (by omega)]
    · have hp := hpk1 2 (by decide) (by omega) (by omega); unfold packTableBlock blockWord; simp [hp, getElem!_pos c1 4 (by omega)]
    · have hp := hpk1 2 (by decide) (by omega) (by omega); unfold packTableBlock blockWord; simp [hp, getElem!_pos c1 5 (by omega)]
    · have hp := hpk1 3 (by decide) (by omega) (by omega); unfold packTableBlock blockWord; simp [hp, getElem!_pos c1 6 (by omega)]
    · have hp := hpk1 3 (by decide) (by omega) (by omega); unfold packTableBlock blockWord; simp [hp, getElem!_pos c1 7 (by omega)]
  -- Outer `10`-block loop (`r0_blk_loop`, `b+31..84 → pcs.phase3f`):
  have hblkLoop : ∀ (rem : Nat) (hrem : rem ≤ 10) {fL : Nat} {sL : FsmState}
      {colsAcc : Array (Array Goldilocks)} {prevH : Nat},
      sL.st = pcs.phase3d + 31 →
      colsAcc.size = 2 * (10 - rem) →
      (∀ c (hc : c < colsAcc.size), (colsAcc[c]'hc).size = 8) →
      B2NextHOk sL →
      sL.mem H4MemLayout.constZero = GoldilocksExt5.zero →
      sL.mem H4MemLayout.batchGamma = batchGamma →
      (sL.mem H4MemLayout.i1).c0 = Goldilocks.ofNat (10 - rem) →
      (sL.mem H4MemLayout.t7).c0 = Goldilocks.ofNat (128 * (10 - rem)) →
      (sL.mem H4MemLayout.t6).c0 = Goldilocks.ofNat prevH →
      prevH < 2 ^ 60 →
      (10 - rem = 0 → prevH = 3) →
      (∀ _ : 0 < 10 - rem, 0 < rem →
        tape.b2Table prevH =
          (Blake2b.chainBlocks (blake2bDomainH0 3)
            (fun i => blockOfWords (fun j =>
              if j < 8 then ((colsAcc[2 * i]!)[j]!).val else ((colsAcc[2 * i + 1]!)[j - 8]!).val))
            0 0 0 (10 - rem)).1) →
      sL.y = powExt5 batchGamma (2 * (10 - rem)) →
      (∀ u < 8, sL.mem (H4MemLayout.cosetBuf + u) = colCombAcc colsAcc batchGamma u (2 * (10 - rem))) →
      runWhirVerFsmFuel table pubIo memSize tape fL sL = some true →
      ∃ (colsF : Array (Array Goldilocks)) (hLeaf fF : Nat) (sF : FsmState),
        colsF.size = 20 ∧ (∀ c (_ : c < 20) (hc' : c < colsF.size), (colsF[c]'hc').size = 8) ∧
        fF < fL ∧ sL.step < sF.step ∧ sF.st = pcs.phase3f ∧ hLeaf < 2 ^ 60 ∧
        (∀ c (hc : c < 2 * (10 - rem)) (hc1 : c < colsF.size) (hc2 : c < colsAcc.size), colsF[c]'hc1 = colsAcc[c]'hc2) ∧
        (if rem == 0 then hLeaf = prevH
         else tape.b2Table hLeaf = Blake2bDomain.whirLeaf.hashBytes (r0PayloadOfCols colsF)) ∧
        (sF.mem H4MemLayout.t6).c0 = Goldilocks.ofNat hLeaf ∧
        (∀ u < 8, sF.mem (H4MemLayout.cosetBuf + u) = colCombAcc colsF batchGamma u 20) ∧
        B2NextHOk sF ∧ MemKept sL.mem sF.mem r0Keep ∧
        runWhirVerFsmFuel table pubIo memSize tape fF sF = some true := by
    intro rem; induction rem with
    | zero =>
      intro _ fL sL colsAcc prevH hstL hszL hcolL hnextL _ _ hi1L _ ht6L hprevLt _ _ _ hcosL hrL
      obtain ⟨_, f1, hf1, hr1⟩ := elim_loadA0_abs (by rw [hstL]; ps_at h3d.hCosZ, 11) (gl_lt_order_of_le_65536 (by decide)) hrL
      obtain ⟨f2, hf2, hr2⟩ := elim_brEq_taken (by ps_at h3d.hCosZ, 12) (by omega)
        (by dsimp only; exact hi1L) hr1
      dsimp only at hr2
      obtain ⟨s2, hs2, hr2⟩ : ∃ s2, s2 = _ ∧ runWhirVerFsmFuel table pubIo memSize tape f2 s2 = some true := ⟨_, rfl, hr2⟩
      exact ⟨colsAcc, prevH, f2, s2, by omega, fun c _ hc' => hcolL c hc',
        by omega, by rw [hs2]; dsimp only; omega, by rw [hs2], hprevLt, fun _ _ _ _ => rfl, rfl,
        by rw [hs2]; exact ht6L, by rw [hs2]; exact hcosL,
        b2NextHOk_preserved hnextL (by rw [hs2]; dsimp only; omega) (by rw [hs2]), fun _ _ => by rw [hs2], hr2⟩
    | succ r ih =>
      intro hrle fL sL colsAcc prevH hstL hszL hcolL hnextL hzeroL hbgL hi1L ht7L ht6L hprevLt hzeroP hchainP hyL hcosL hrL
      set bIdx : Nat := 10 - (r + 1)
      rcases hnextL with ⟨hCur, hhNext, hhBd⟩
      obtain ⟨_, f1, hf1, hr1⟩ := elim_loadA0_abs (by rw [hstL]; ps_at h3d.hCosZ, 11) (gl_lt_order_of_le_65536 (by decide)) hrL
      obtain ⟨f2, hf2, hr2⟩ := elim_brEq_notTaken (by ps_at h3d.hCosZ, 12) (by omega)
        (by dsimp only; rw [hi1L]; exact gl_ofNat_ne_of_ne (by unfold Goldilocks.order; omega) (by decide) (by omega)) hr1
      obtain ⟨_, f3, hf3, hr3⟩ := elim_loadA0_abs (by ps_at h3d.hCosZ, 13) (gl_lt_order_of_le_65536 (by decide)) hr2; dsimp only at hr3
      obtain ⟨_, f4, hf4, hr4⟩ := elim_storeA0_abs (by ps_at h3d.hCosZ, 14) (gl_lt_order_of_le_65536 (by decide)) hr3; dsimp only at hr4
      obtain ⟨_, f5, hf5, hr5⟩ := elim_loadA0_abs (by ps_at h3d.hCosZ, 15) (gl_lt_order_of_le_65536 (by decide)) hr4; dsimp only at hr5
      obtain ⟨_, f6, hf6, hr6⟩ := elim_storeA0_abs (by ps_at h3d.hCosZ, 16) (gl_lt_order_of_le_65536 (by decide)) hr5; dsimp only at hr6
      obtain ⟨_, f7, hf7, hr7⟩ := elim_storeA0_abs (by ps_at h3d.hCosZ, 17) (gl_lt_order_of_le_65536 (by decide)) hr6; dsimp only at hr7
      obtain ⟨sM, hsM, hr7⟩ : ∃ sM, sM = _ ∧ runWhirVerFsmFuel table pubIo memSize tape f7 sM = some true := ⟨_, rfl, hr7⟩
      have hhCurM : (sM.mem H4MemLayout.b2HCur).c0 = Goldilocks.ofNat hCur := by
        rw [hsM]; dsimp only; rw [mw_ne (by decide), mw_eq]; dsimp only [GoldilocksExt5.embed]
        rw [mw_ne (by decide), hhNext, show Goldilocks.ofNat 0 = Goldilocks.zero from rfl, gl_add_zero]
      have hnextM : (sM.mem H4MemLayout.b2NextH).c0 = Goldilocks.ofNat (hCur + 26) := by
        rw [hsM]; dsimp only; rw [mw_eq]; dsimp only [GoldilocksExt5.embed]
        rw [mw_ne (by decide), hhNext, show Goldilocks.ofNat 0 = Goldilocks.zero from rfl, gl_add_zero, gl_ofNat_add]
      have ht7M : (sM.mem H4MemLayout.t7).c0 = Goldilocks.ofNat (128 * (bIdx + 1)) := by
        rw [hsM]; dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_eq]; dsimp only [GoldilocksExt5.embed]
        rw [ht7L, gl_ofNat_add]; congr 1
      have hkeepM : ∀ a, a ≠ H4MemLayout.b2NextH → a ≠ H4MemLayout.b2HCur → a ≠ H4MemLayout.t7 → sM.mem a = sL.mem a :=
        fun a h1 h2 h3 => by rw [hsM]; dsimp only; rw [mw_ne h1, mw_ne h2, mw_ne h3]
      obtain ⟨_, f8, hf8, hr8⟩ := elim_loadA0_abs (by rw [hsM]; ps_at h3d.hCosZ, 18) (gl_lt_order_of_le_65536 (by decide)) hr7
      rw [hhCurM] at hr8
      obtain ⟨f9, hf9, hr9⟩ := elim_regLin_a0 (by ps_at h3d.hCosZ, 19) hr8; dsimp only at hr9
      have hpidEq : ((Goldilocks.ofNat hCur).add (Goldilocks.ofNat 0)).add ((Goldilocks.ofNat 7).mul (Goldilocks.ofNat hCur)) =
          Goldilocks.ofNat (8 * hCur) := by
        simp only [show Goldilocks.ofNat 0 = Goldilocks.zero from rfl, gl_add_zero]
        rw [gl_ofNat_mul, gl_ofNat_add]; congr 1; omega
      rw [hpidEq] at hr9
      obtain ⟨_, f10, hf10, hr10⟩ := elim_storeA0_abs (by ps_at h3d.hCosZ, 20) (gl_lt_order_of_le_65536 (by decide)) hr9; dsimp only at hr10
      obtain ⟨_, f11, hf11, hr11⟩ := elim_storeImm_abs (by ps_at h3d.hCosZ, 21) (gl_lt_order_of_le_65536 (by decide)) hr10; dsimp only at hr11
      obtain ⟨s11, hs11, hr11⟩ : ∃ s11, s11 = _ ∧ runWhirVerFsmFuel table pubIo memSize tape f11 s11 = some true := ⟨_, rfl, hr11⟩
      have hcurBd : hCur < 2 ^ 60 := by omega
      obtain ⟨c0, c1, f12, s12, hc0Sz, hc1Sz, hf12, hstep12, hst12, hy12, hblk12, hcos12, hkept12, hr12⟩ :=
        hcolPair (bIdx := bIdx) (hCur := hCur) (by rw [hs11]) hszL (by omega) hcolL
          (by rw [hs11]; dsimp only; rw [mw_ne (by decide), mw_ne (by decide), hkeepM _ (by decide) (by decide) (by decide), hzeroL])
          (by rw [hs11]; dsimp only; rw [mw_ne (by decide), mw_ne (by decide), hkeepM _ (by decide) (by decide) (by decide), hbgL])
          (by rw [hs11]; dsimp only; rw [mw_eq])
          (by rw [hs11]; dsimp only; rw [mw_ne (by decide), mw_eq]; dsimp only [GoldilocksExt5.embed]
              rw [show Goldilocks.ofNat 0 = Goldilocks.zero from rfl, gl_add_zero])
          hcurBd (by rw [hs11, hsM]; dsimp only; exact hyL)
          (fun u hu => by rw [hs11]; dsimp only; rw [mw_ne (by unfold H4MemLayout.cosetBuf H4MemLayout.i2; omega),
            mw_ne (by unfold H4MemLayout.cosetBuf H4MemLayout.b2PairId; omega),
            hkeepM _ (by unfold H4MemLayout.cosetBuf H4MemLayout.b2NextH; omega)
              (by unfold H4MemLayout.cosetBuf H4MemLayout.b2HCur; omega)
              (by unfold H4MemLayout.cosetBuf H4MemLayout.t7; omega), hcosL u hu])
          hr11
      -- `b+63..80 → b+81`: dispatch `i1 = 0` (`isFirst=1, f0=0`), `0 < i1 < 9` (`0, 0`), `i1 = 9` (`0, 1`):
      have hi1_12 : (s12.mem H4MemLayout.i1).c0 = Goldilocks.ofNat bIdx := by
        rw [hkept12 _ ⟨by decide, by decide, by decide, by unfold H4MemLayout.i1 H4MemLayout.cosetBuf; omega⟩, hs11]
        dsimp only; rw [mw_ne (by decide), mw_ne (by decide), hkeepM _ (by decide) (by decide) (by decide), hi1L]
      have ht7_12 : (s12.mem H4MemLayout.t7).c0 = Goldilocks.ofNat (128 * (bIdx + 1)) := by
        rw [hkept12 _ ⟨by decide, by decide, by decide, by unfold H4MemLayout.t7 H4MemLayout.cosetBuf; omega⟩, hs11]
        dsimp only; rw [mw_ne (by decide), mw_ne (by decide), ht7M]
      have ht6_12 : (s12.mem H4MemLayout.t6).c0 = Goldilocks.ofNat prevH := by
        rw [hkept12 _ ⟨by decide, by decide, by decide, by unfold H4MemLayout.t6 H4MemLayout.cosetBuf; omega⟩, hs11]
        dsimp only; rw [mw_ne (by decide), mw_ne (by decide), hkeepM _ (by decide) (by decide) (by decide), ht6L]
      have hhCur12 : (s12.mem H4MemLayout.b2HCur).c0 = Goldilocks.ofNat hCur := by
        rw [hkept12 _ ⟨by decide, by decide, by decide, by unfold H4MemLayout.b2HCur H4MemLayout.cosetBuf; omega⟩, hs11]
        dsimp only; rw [mw_ne (by decide), mw_ne (by decide), hhCurM]
      obtain ⟨_, f13, hf13, hr13⟩ := elim_loadA0_abs (by rw [hst12]; ps_at h3d.hR0Br, 0) (gl_lt_order_of_le_65536 (by decide)) hr12
      have hb2Step : ∃ (f15 : Nat) (s15 : FsmState),
          f15 < f13 ∧ s12.step < s15.step ∧ s15.st = pcs.phase3d + 81 ∧ s15.mem = s12.mem ∧ s15.y = s12.y ∧
          tape.b2Table hCur =
            Blake2b.compress (if bIdx == 0 then blake2bDomainH0 prevH else tape.b2Table prevH)
              (packTableBlock tape.packTable hCur) (128 * (bIdx + 1)).toUInt64 0 (bIdx == 9) ∧
          runWhirVerFsmFuel table pubIo memSize tape f15 s15 = some true := by
        by_cases hb0 : bIdx = 0
        · obtain ⟨f14, hf14, hr14⟩ := elim_brEq_taken (by ps_at h3d.hR0Br, 1) (by omega)
            (by dsimp only; rw [hi1_12, hb0]) hr13
          obtain ⟨_, _, hb2, f15, s15, hf15, hstep15, hst15, hm15, hy15, hr15⟩ :=
            elim_iB2Call_mem h3d.hR0B2F rfl (by decide) (by decide) (gl_lt_order_of_le_65536 (by decide))
              (by dsimp only; exact ht7_12) (by unfold Goldilocks.order; omega)
              (by dsimp only; exact ht6_12) (by unfold Goldilocks.order; omega)
              (by dsimp only; exact hhCur12) (by unfold Goldilocks.order; omega) hr14
          exact ⟨f15, s15, by omega, by dsimp only at hstep15; omega, hst15, hm15, hy15,
            by simp only [hb0, beq_self_eq_true, show ((0 : Nat) == 9) = false from rfl] at hb2 ⊢; exact hb2, hr15⟩
        · obtain ⟨f14a, hf14a, hr14a⟩ := elim_brEq_notTaken (by ps_at h3d.hR0Br, 1) (by omega)
            (by dsimp only; rw [hi1_12]; exact gl_ofNat_ne_of_ne (by unfold Goldilocks.order; omega) (by decide) hb0) hr13
          dsimp only at hr14a
          by_cases hb9 : bIdx = 9
          · obtain ⟨f14, hf14, hr14⟩ := elim_brEq_taken (by ps_at h3d.hR0Br, 2) (by omega)
              (by dsimp only; rw [hi1_12, hb9]) hr14a
            obtain ⟨_, _, hb2, f15, s15, hf15, hstep15, hst15, hm15, hy15, hr15⟩ :=
              elim_iB2Call_mem_fall h3d.hR0B2L rfl (by decide) (by decide) (gl_lt_order_of_le_65536 (by decide))
                (by dsimp only; exact ht7_12) (by unfold Goldilocks.order; omega)
                (by dsimp only; exact ht6_12) (by unfold Goldilocks.order; omega)
                (by dsimp only; exact hhCur12) (by unfold Goldilocks.order; omega) hr14
            exact ⟨f15, s15, by omega, by dsimp only at hstep15; omega, by omega, hm15, hy15,
              by simp only [hb9, beq_self_eq_true, show ((9 : Nat) == 0) = false from rfl] at hb2 ⊢; exact hb2, hr15⟩
          · obtain ⟨f14, hf14, hr14⟩ := elim_brEq_notTaken (by ps_at h3d.hR0Br, 2) (by omega)
              (by dsimp only; rw [hi1_12]; exact gl_ofNat_ne_of_ne (by unfold Goldilocks.order; omega) (by decide) hb9) hr14a
            obtain ⟨_, _, hb2, f15, s15, hf15, hstep15, hst15, hm15, hy15, hr15⟩ :=
              elim_iB2Call_mem h3d.hR0B2M rfl (by decide) (by decide) (gl_lt_order_of_le_65536 (by decide))
                (by dsimp only; exact ht7_12) (by unfold Goldilocks.order; omega)
                (by dsimp only; exact ht6_12) (by unfold Goldilocks.order; omega)
                (by dsimp only; exact hhCur12) (by unfold Goldilocks.order; omega) hr14
            exact ⟨f15, s15, by omega, by dsimp only at hstep15; omega, hst15, hm15, hy15,
              by simp only [beq_false_of_ne hb0, beq_false_of_ne hb9] at hb2 ⊢; exact hb2, hr15⟩
      obtain ⟨f15, s15, hf15, hstep15, hst15, hm15, hy15, hb2_15, hr15⟩ := hb2Step
      -- `b+81..84`: `t6 := b2HCur; i1 += 1; jmp b+31`
      obtain ⟨_, f16, hf16, hr16⟩ := elim_loadE_abs (by rw [hst15]; ps_at h3d.hR0Nxt, 0) (gl_lt_order_of_le_65536 (by decide)) hr15
      obtain ⟨_, f17, hf17, hr17⟩ := elim_storeE_abs (by ps_at h3d.hR0Nxt, 1) (gl_lt_order_of_le_65536 (by decide)) hr16; dsimp only at hr17
      obtain ⟨_, f18, hf18, hr18⟩ := elim_incMem (by ps_at h3d.hR0Nxt, 2) (by ps_at h3d.hR0Nxt, 3)
        (gl_lt_order_of_le_65536 (by decide)) hr17; dsimp only at hr18
      obtain ⟨s18, hs18, hr18⟩ : ∃ s18, s18 = _ ∧ runWhirVerFsmFuel table pubIo memSize tape f18 s18 = some true := ⟨_, rfl, hr18⟩
      set colsN := (colsAcc.push c0).push c1
      have hcolsNSz : colsN.size = 2 * (10 - r) := by simp [colsN, hszL]; omega
      have hkeep18 : ∀ a, r0Keep a → s18.mem a = sL.mem a := fun a ha => by
        rw [hs18]; dsimp only; rw [mw_ne ha.2.2.2.2.2.2.1, mw_ne ha.2.2.2.2.1, hm15,
          hkept12 a ⟨ha.2.2.1, ha.2.2.2.1, ha.2.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.2⟩, hs11]
        dsimp only; rw [mw_ne ha.2.2.2.2.2.2.2.1, mw_ne ha.2.2.1, hkeepM a ha.1 ha.2.1 ha.2.2.2.2.2.1]
      have hs18Lt : s18.step < 2 ^ 24 := step_lt_2p24_of_accept hr18
      have hnext18 : B2NextHOk s18 := by
        refine ⟨hCur + 26, ?_, ?_⟩
        · rw [hs18]; dsimp only; rw [mw_ne (by decide), mw_ne (by decide), hm15,
            hkept12 _ ⟨by decide, by decide, by decide, by unfold H4MemLayout.b2NextH H4MemLayout.cosetBuf; omega⟩, hs11]
          dsimp only; rw [mw_ne (by decide), mw_ne (by decide), hnextM]
        · rw [hs18] at hs18Lt ⊢; rw [hs11, hsM] at hstep12; clear * - hhBd hs18Lt hstep12 hstep15; dsimp only at *; omega
      have hblkEqFn : ∀ i (hi : i < bIdx),
          blockOfWords (fun j => if j < 8 then ((colsN[2 * i]!)[j]!).val else ((colsN[2 * i + 1]!)[j - 8]!).val) =
          blockOfWords (fun j => if j < 8 then ((colsAcc[2 * i]!)[j]!).val else ((colsAcc[2 * i + 1]!)[j - 8]!).val) := fun i hi => by
        apply congrArg blockOfWords; funext j; split
        · rw [getElem!_pos colsN (2 * i) (by clear * - hcolsNSz hi hrle; omega),
              getElem!_pos colsAcc (2 * i) (by clear * - hszL hi; omega)]
          have h1 : colsN[2 * i]'(by clear * - hcolsNSz hi hrle; omega) = colsAcc[2 * i]'(by clear * - hszL hi; omega) := by
            dsimp only [colsN]
            rw [Array.getElem_push_lt (show 2 * i < (colsAcc.push c0).size by rw [Array.size_push]; clear * - hszL hi; omega),
                Array.getElem_push_lt (show 2 * i < colsAcc.size by clear * - hszL hi; omega)]
          rw [h1]
        · rw [getElem!_pos colsN (2 * i + 1) (by clear * - hcolsNSz hi hrle; omega),
              getElem!_pos colsAcc (2 * i + 1) (by clear * - hszL hi; omega)]
          have h1 : colsN[2 * i + 1]'(by clear * - hcolsNSz hi hrle; omega) = colsAcc[2 * i + 1]'(by clear * - hszL hi; omega) := by
            dsimp only [colsN]
            rw [Array.getElem_push_lt (show 2 * i + 1 < (colsAcc.push c0).size by rw [Array.size_push]; clear * - hszL hi; omega),
                Array.getElem_push_lt (show 2 * i + 1 < colsAcc.size by clear * - hszL hi; omega)]
          rw [h1]
      have hblkAt : blockOfWords (fun j => if j < 8 then ((colsN[2 * bIdx]!)[j]!).val else ((colsN[2 * bIdx + 1]!)[j - 8]!).val) =
          packTableBlock tape.packTable hCur := by
        rw [hblk12]; apply congrArg blockOfWords; funext j; split
        · rw [getElem!_pos colsN (2 * bIdx) (by clear * - hcolsNSz hrle; omega)]
          have : colsN[2 * bIdx]'(by clear * - hcolsNSz hrle; omega) = c0 := by
            dsimp only [colsN]
            rw [Array.getElem_push_lt (show 2 * bIdx < (colsAcc.push c0).size by rw [Array.size_push]; clear * - hszL; omega)]
            simp only [Array.getElem_push, show ¬(2 * bIdx < colsAcc.size) by clear * - hszL; omega, ↓reduceDIte]
          rw [this]
        · rw [getElem!_pos colsN (2 * bIdx + 1) (by clear * - hcolsNSz hrle; omega)]
          have : colsN[2 * bIdx + 1]'(by clear * - hcolsNSz hrle; omega) = c1 := by
            dsimp only [colsN]
            simp only [Array.getElem_push, Array.size_push, show ¬(2 * bIdx + 1 < colsAcc.size + 1) by clear * - hszL; omega, ↓reduceDIte]
          rw [this]
      -- Case split on `r = 0` (`bIdx = 9`, final block!) vs `r > 0` (`bIdx < 9`, non-final chain step!):
      have hchainNext : ∀ (hrPos : 0 < r),
          tape.b2Table hCur =
            (Blake2b.chainBlocks (blake2bDomainH0 3)
              (fun i => blockOfWords (fun j =>
                if j < 8 then ((colsN[2 * i]!)[j]!).val else ((colsN[2 * i + 1]!)[j - 8]!).val))
              0 0 0 (10 - r)).1 := by
        intro hrPos
        have hbNe9 : bIdx ≠ 9 := by clear * - hrPos hrle; omega
        rw [beq_false_of_ne hbNe9] at hb2_15
        rw [show 10 - r = bIdx + 1 by clear * - hrle; omega]
        by_cases hb0 : bIdx = 0
        · have hp3 := hzeroP hb0
          simp only [hb0, beq_self_eq_true, ↓reduceIte, hp3] at hb2_15 ⊢
          dsimp only [Blake2b.chainBlocks, Blake2b.addCounter]
          rw [← hblkAt, hb0] at hb2_15
          simpa using hb2_15
        · rw [beq_false_of_ne hb0] at hb2_15
          simp only [Bool.false_eq_true, ↓reduceIte] at hb2_15
          have hstep := chainBlocks_step_append (blake2bDomainH0 3)
            (fun i => blockOfWords (fun j => if j < 8 then ((colsN[2 * i]!)[j]!).val else ((colsN[2 * i + 1]!)[j - 8]!).val))
            0 0 0 bIdx
          have hctr := chainBlocks_counter_small (blake2bDomainH0 3)
            (fun i => blockOfWords (fun j => if j < 8 then ((colsN[2 * i]!)[j]!).val else ((colsN[2 * i + 1]!)[j - 8]!).val))
            bIdx (by clear * - hrle; omega)
          have hcongr := chainBlocks_congr (blake2bDomainH0 3)
            (f := fun i => blockOfWords (fun j => if j < 8 then ((colsN[2 * i]!)[j]!).val else ((colsN[2 * i + 1]!)[j - 8]!).val))
            (g := fun i => blockOfWords (fun j => if j < 8 then ((colsAcc[2 * i]!)[j]!).val else ((colsAcc[2 * i + 1]!)[j - 8]!).val))
            0 0 0 bIdx (fun i hi => by simpa using hblkEqFn i hi)
          have h128 : Blake2b.addCounter (128 * bIdx).toUInt64 0 128 = ((128 * (bIdx + 1)).toUInt64, 0) := by
            have hbCases : bIdx = 0 ∨ bIdx = 1 ∨ bIdx = 2 ∨ bIdx = 3 ∨ bIdx = 4 ∨
                bIdx = 5 ∨ bIdx = 6 ∨ bIdx = 7 ∨ bIdx = 8 ∨ bIdx = 9 := by clear * - hrle; omega
            rcases hbCases with h | h | h | h | h | h | h | h | h | h <;> (rw [h]; decide)
          have hctr1 := congrArg Prod.fst hctr
          have hctr2 := congrArg Prod.snd hctr
          rw [hstep]; dsimp only
          rw [hctr1, hctr2, h128]; dsimp only
          rw [hcongr]
          have hpv := hchainP (by clear * - hb0; omega) (by omega)
          rw [← hpv]; simp only [Nat.zero_add]; rw [hblkAt]
          exact hb2_15
      obtain ⟨colsF, hLeaf, fF, sF, hcolsFSz, hcolF, hfF, hstepF, hstF, hhLeafLt, hpreEqF, hhashF,
        ht6F, hcosF, hfF', hkeptF, hrF⟩ :=
        ih (by omega) (colsAcc := colsN) (prevH := hCur) (by rw [hs18]) hcolsNSz
          (fun c hc => by
            by_cases hc1 : c < colsAcc.size
            · have : colsN[c]'hc = colsAcc[c]'hc1 := by
                dsimp only [colsN]
                rw [Array.getElem_push_lt (show c < (colsAcc.push c0).size by rw [Array.size_push]; omega),
                    Array.getElem_push_lt hc1]
              rw [this]; exact hcolL c hc1
            · by_cases hc2 : c = colsAcc.size
              · subst hc2
                have : colsN[colsAcc.size]'hc = c0 := by
                  dsimp only [colsN]
                  rw [Array.getElem_push_lt (show colsAcc.size < (colsAcc.push c0).size by rw [Array.size_push]; omega)]
                  simp only [Array.getElem_push, show ¬(colsAcc.size < colsAcc.size) by omega, ↓reduceDIte]
                rw [this, hc0Sz]
              · have hceq : c = colsAcc.size + 1 := by clear * - hc hc1 hc2 hcolsNSz hszL hrle; omega
                subst hceq
                have : colsN[colsAcc.size + 1]'hc = c1 := by
                  dsimp only [colsN]
                  simp only [Array.getElem_push, Array.size_push, show ¬(colsAcc.size + 1 < colsAcc.size + 1) by omega, ↓reduceDIte]
                rw [this, hc1Sz])
          hnext18
          (by rw [hkeep18 _ ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
                by unfold H4MemLayout.constZero H4MemLayout.cosetBuf; omega⟩, hzeroL])
          (by rw [hkeep18 _ ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
                by unfold H4MemLayout.batchGamma H4MemLayout.cosetBuf; omega⟩, hbgL])
          (by rw [hs18]; dsimp only; rw [mw_eq]; dsimp only [GoldilocksExt5.embed]
              rw [mw_ne (by decide), hm15, hi1_12, show Goldilocks.one = Goldilocks.ofNat 1 from rfl, gl_ofNat_add,
                show bIdx + 1 = 10 - r by clear * - hrle; omega])
          (by rw [hs18]; dsimp only; rw [mw_ne (by decide), mw_ne (by decide), hm15, ht7_12,
                show bIdx + 1 = 10 - r by clear * - hrle; omega])
          (by rw [hs18]; dsimp only; rw [mw_ne (by decide), mw_eq, hm15, hhCur12])
          hcurBd (fun h => by clear * - h hrle; omega)
          (fun _ hrPos => hchainNext hrPos)
          (by rw [hs18]; dsimp only; rw [hy15, hy12, show 2 * bIdx + 2 = 2 * (10 - r) by clear * - hrle; omega])
          (fun u hu => by rw [hs18]; dsimp only; rw [mw_ne (by unfold H4MemLayout.cosetBuf H4MemLayout.i1; omega),
            mw_ne (by unfold H4MemLayout.cosetBuf H4MemLayout.t6; omega), hm15, hcos12 u hu,
            show 2 * bIdx + 2 = 2 * (10 - r) by clear * - hrle; omega])
          hr18
      refine ⟨colsF, hLeaf, fF, sF, hcolsFSz, hcolF,
        by clear * - hf1 hf2 hf3 hf4 hf5 hf6 hf7 hf8 hf9 hf10 hf11 hf12 hf13 hf15 hf16 hf17 hf18 hfF; omega,
        by rw [hs18] at hstepF; rw [hs11, hsM] at hstep12; clear * - hstep12 hstep15 hstepF; dsimp only at *; omega,
        hstF, hhLeafLt, fun c hc hc1 hc2 => by
          rw [hpreEqF c (by clear * - hc hrle; omega) hc1 (by clear * - hcolsNSz hc hrle; omega)]
          dsimp only [colsN]
          rw [Array.getElem_push_lt (show c < (colsAcc.push c0).size by rw [Array.size_push]; clear * - hszL hc; omega),
              Array.getElem_push_lt (show c < colsAcc.size by clear * - hszL hc; omega)],
        ?_, ht6F, hcosF, hfF', fun a ha => by rw [hkeptF a ha, hkeep18 a ha], hrF⟩
      simp only [show ((r + 1 : Nat) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
      cases r with
      | zero =>
        simp only [beq_self_eq_true, ↓reduceIte] at hhashF
        rw [hhashF]
        have hcolsFEq : colsF = colsN := by
          apply Array.ext
          · rw [hcolsFSz, hcolsNSz]
          · intro c hc hc'; exact hpreEqF c (by clear * - hc hcolsFSz; omega) hc hc'
        rw [hcolsFEq]
        have hb9 : bIdx = 9 := rfl
        simp only [hb9, show ((9 : Nat) == 0) = false from rfl, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at hb2_15
        have hdom : blake2bDomainH0 3 = Blake2bDomain.whirLeaf.initState := rfl
        have hsz1280 : (r0PayloadOfCols colsN).size = 1280 := r0PayloadOfCols_size colsN
        have hblkPayload : ∀ q (hq : q < 10),
            Blake2b.bytesBlock (r0PayloadOfCols colsN) (128 * q) =
              blockOfWords (fun j => if j < 8 then ((colsN[2 * q]!)[j]!).val else ((colsN[2 * q + 1]!)[j - 8]!).val) := by
          intro q hq; unfold r0PayloadOfCols; rw [bytesBlock_pushWords64]
          apply blake2b_block_ext_words; intro j hj
          rw [blockWord_blockOfWords _ hj, blockWord_blockOfWords _ hj]
          by_cases hj8 : j < 8
          · simp only [hj8, ↓reduceIte]
            rw [show 16 * q + j = 8 * (2 * q) + j by omega, r0WordsOfCols_getD colsN (by omega) hj8]
          · simp only [hj8, ↓reduceIte]
            rw [show 16 * q + j = 8 * (2 * q + 1) + (j - 8) by omega, r0WordsOfCols_getD colsN (by omega) (by omega)]
        have hch := hashWithInit_of_chain (h0 := Blake2bDomain.whirLeaf.initState)
          (acc := r0PayloadOfCols colsN) (q := 9) (finalBlk := packTableBlock tape.packTable hCur)
          (by rw [hsz1280]; decide) (fun h => by clear * - h hsz1280; omega) (fun _ => by rw [hsz1280])
          (fun h => by clear * - h hsz1280; omega) (fun _ => by rw [hblkPayload 9 (by decide), hblkAt])
        rw [hsz1280] at hch
        simp only [show (9 : Nat) ≠ 0 by decide, ↓reduceIte] at hch
        have hcbCongr : (Blake2b.chainBlocks (blake2bDomainH0 3) (fun i => Blake2b.bytesBlock (r0PayloadOfCols colsN) (128 * i)) 0 0 0 9).1 =
            tape.b2Table prevH := by
          rw [chainBlocks_congr (blake2bDomainH0 3)
            (f := fun i => Blake2b.bytesBlock (r0PayloadOfCols colsN) (128 * i))
            (g := fun i => blockOfWords (fun j => if j < 8 then ((colsAcc[2 * i]!)[j]!).val else ((colsAcc[2 * i + 1]!)[j - 8]!).val))
            0 0 0 9 (fun i hi => by simp only [Nat.zero_add]; rw [hblkPayload i (by omega), hblkEqFn i (by omega)])]
          exact (hchainP (by decide) (by decide)).symm
        rw [← hdom, hcbCongr] at hch
        dsimp only [Blake2bDomain.hashBytes]
        exact hb2_15.trans hch
      | succ r' =>
        simp only [show ((r' + 1 : Nat) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte] at hhashF
        exact hhashF
  have hkeep4 : ∀ a, a ≠ H4MemLayout.t6 → a ≠ H4MemLayout.t7 → a ≠ H4MemLayout.i1 → s4.mem a = s.mem a := fun a h1 h2 h3 => by
    rw [hs4]; dsimp only; rw [mw_ne h2, mw_ne h3, mw_ne h1]
  obtain ⟨cols, hLeaf, fF, sF, hcolsSz, hcolSz, hfF, hstepF, hstF, hhLeafLt, _, hhash, ht6F, hcosF,
    hfF', hkeptF, hrF⟩ :=
    hblkLoop 10 (le_refl _) (colsAcc := #[]) (prevH := 3) (by rw [hs4]) rfl (fun _ hc => by simp at hc)
      (b2NextHOk_preserved hnext (by rw [hs4]; dsimp only; omega) (hkeep4 _ (by decide) (by decide) (by decide)))
      (by rw [hkeep4 _ (by decide) (by decide) (by decide), hsc.1])
      (by rw [hkeep4 _ (by decide) (by decide) (by decide), hbg])
      (by rw [hs4]; dsimp only; rw [mw_ne (by decide), mw_eq]; rfl)
      (by rw [hs4]; dsimp only; rw [mw_eq]; rfl)
      (by rw [hs4]; dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_eq]; rfl)
      (by decide) (fun _ => rfl) (fun h _ => by omega)
      (by rw [hs4]; dsimp only; rw [startupConstsMem_constOne hsc]; rfl)
      (fun u hu => by rw [hkeep4 _ (by unfold H4MemLayout.cosetBuf H4MemLayout.t6; omega)
        (by unfold H4MemLayout.cosetBuf H4MemLayout.t7; omega)
        (by unfold H4MemLayout.cosetBuf H4MemLayout.i1; omega), hcos0 u hu]; rfl)
      hr4
  simp only [show ((10 : Nat) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte] at hhash
  set combinedVals : Array GoldilocksExt5 := Array.ofFn (n := 8) fun u => colCombAcc cols batchGamma u.val 20
  refine ⟨cols, combinedVals, hLeaf, fF, sF, hcolsSz, hcolSz, by simp [combinedVals],
    by omega, by rw [hs4] at hstepF; dsimp only at hstepF; omega, hstF, hhLeafLt,
    decodeBaseColsLeaf_r0Payload hcolsSz (fun c hc => hcolSz c hc (by omega)),
    combineBaseColsLeaf_eq hcolsSz (fun c hc => hcolSz c hc (by omega)),
    hhash, ht6F, fun u hu => by simp only [combinedVals, Array.getElem_ofFn]; exact hcosF u (by simpa [combinedVals] using hu),
    hfF', fun a ha => by rw [hkeptF a ha, hkeep4 a ha.2.2.2.2.1 ha.2.2.2.2.2.1 ha.2.2.2.2.2.2.1], hrF⟩

/-! ## 3. Phase 3e Round `r > 0` Leaf Hashing (`pcs.phase3e → pcs.phase3f`) -/

end LeafR0Fsm

end Cryptix.CertiWHIR.Exec.WhirVerSchedule

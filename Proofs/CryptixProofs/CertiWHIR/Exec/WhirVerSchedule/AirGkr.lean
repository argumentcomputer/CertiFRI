import CryptixProofs.CertiWHIR.Exec.WhirVerSchedule.AirGkrLoops

/-!
# Phase 2b Layer Composition & Complete GKR LogUp Verification (`AirGkr`)

Composes the inner loop and gate lemmas of `AirGkrLoops` into `phase2b_layerStep`,
`elim_dagPushSlice`, and the top-level Phase 2b theorem `phase2b_spec` matching
`verifyGkrLogupTransparentWith blake2bWhirOracle (sp.p.logNumRows + 2)`.
-/

set_option autoImplicit false

namespace Cryptix.CertiWHIR.Exec.WhirVerSchedule

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7 Cryptix.CertiWHIR
  Cryptix.CertiWHIR.Ext5Air Cryptix.CertiWHIR.Blake2b512Air Cryptix.CertiWHIR.Hop4Air
  Cryptix.CertiWHIR.Hop3Air Cryptix.CertiWHIR.Exec.Ext5AirSound

section Phase2b

variable {table : Array PhaseEntry} {pubIo : PubIoMap} {memSize : Nat} {tape : FsmTape}

/-- Prefix of a single GKR layer `k < sp.gkrLen` (`b + 0` → `b + 53`, right before the
binary-vs-4-ary branch): samples `lam`, runs `spec.bitDepth` sumcheck rounds, reads & observes
`cnt = 4` or `8` child values, computes `eqEval rCur uL`, stores `eqV` to `t0`, and loads
`gkrCurStep` into `a0`. -/
private theorem phase2b_layerPrefix {sp : ScheduleParams} {pcs : SubPc} {k fuel : Nat}
    {spec : GkrLayerSpec} {ch0 : V7Challenger} {pend0 : ChPend}
    {rCur : Array GoldilocksExt5} {vNum0 vDen0 : GoldilocksExt5}
    {root0 : Digest64} {s : FsmState}
    (hs : ScheduleSlices table sp pcs)
    (h2b : Phase2bSlices table sp pcs)
    (hpcs : pcs = SubPc.ofOffset sp.off)
    (hmIn : 5 ≤ sp.p.logNumRows ∧ sp.p.logNumRows ≤ 28)
    (hk : k < sp.gkrLen)
    (hspec : (gkrLayerSchedule (sp.p.logNumRows + 2))[k]? = some spec)
    (hrSz : rCur.size = spec.bitDepth)
    (hst : s.st = pcs.phase2b)
    (hf : CoreFrame sp s)
    (hch : ChMemInv ch0 pend0 s)
    (hroot : MemHasDigestW8 s.mem H4MemLayout.hopRoot0W root0)
    (hgkrCur : (s.mem H4MemLayout.gkrCur).c0 = Goldilocks.ofNat k)
    (hvNum : s.mem H4MemLayout.vNum = vNum0)
    (hvDen : s.mem H4MemLayout.vDen = vDen0)
    (hrMem : MemHasExt5Array s.mem H4MemLayout.gkrRCur rCur)
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true) :
    let cnt : Nat := if spec.arity == 1 then 4 else 8
    ∃ (scBs : ByteArray) (ch1 ch2 : V7Challenger) (lamV cl1 eqV : GoldilocksExt5)
      (uL chVals : Array GoldilocksExt5) (f' : Nat) (s' : FsmState),
      uL.size = spec.bitDepth ∧ chVals.size = cnt ∧ f' < fuel ∧ s.step < s'.step ∧
      s'.st = pcs.phase2b + 53 ∧
      (sampleChallengeExt5With blake2bWhirOracle (pend0.apply ch0) = some (ch1, lamV) ∨ ChStuckOnTape tape) ∧
      (ChStuckOnTape tape ∨
        ∀ (cur : TwoCursor) (rest : ByteArray), HasFrontPrefix cur (scBs ++ rest) →
          forIn (m := Option) [0:spec.bitDepth]
            (cur, ch1, vNum0.add (lamV.mul vDen0), Array.mkEmpty spec.bitDepth)
            (fun _ st => do
              let (c', t', α, nextClaim) ← recvSumcheckPolyWith blake2bWhirOracle spec.deg st.2.2.1 st.1 st.2.1
              pure (.yield (c', t', nextClaim, st.2.2.2.push α))) =
            some ({ cur with front := cur.front + scBs.size }, ch2, cl1, uL) ∧
          HasFrontPrefix { cur with front := cur.front + scBs.size } rest) ∧
      (if spec.bitDepth == 0 then some GoldilocksExt5.one else eqEval rCur uL) = some eqV ∧
      s'.a0 = Goldilocks.ofNat spec.arity ∧
      CoreFrame sp s' ∧
      ChMemInv ch2 (.one (digestToRawDig ((blake2bDomainOfId 8).hashBytes (pushExt5Slice chVals)))) s' ∧
      MemHasExt5Array s'.mem H4MemLayout.gkrCh chVals ∧
      s'.mem H4MemLayout.lam = lamV ∧
      s'.mem H4MemLayout.t0 = eqV ∧
      s'.mem H4MemLayout.claim = cl1 ∧
      s'.mem H4MemLayout.gkrCurL = GoldilocksExt5.embed (Goldilocks.ofNat spec.bitDepth) ∧
      s'.mem H4MemLayout.gkrCurStep = GoldilocksExt5.embed (Goldilocks.ofNat spec.arity) ∧
      MemHasExt5Array s'.mem H4MemLayout.gkrUL uL ∧
      MemHasDigestW8 s'.mem H4MemLayout.hopRoot0W root0 ∧
      (s'.mem H4MemLayout.gkrCur).c0 = Goldilocks.ofNat k ∧
      MemKept s.mem s'.mem (fun a => 3468 ≤ a) ∧
      runWhirVerFsmFuel table pubIo memSize tape f' s' = some true := by
  intro cnt
  have hb := subPc_ofOffset_bounds sp hpcs
  have hbLt : pcs.phase2b + 177 < Goldilocks.order := by
    subst hpcs; unfold SubPc.ofOffset ScheduleParams.off; cases sp.isBridged <;> decide
  have hgkrSpec := gkrLayerSchedule_spec (lGkr := sp.p.logNumRows + 2) (by omega)
  have hgkrSz : (gkrLayerSchedule (sp.p.logNumRows + 2)).size = sp.gkrLen := rfl
  have hk16 : k < 16 := by rw [← hgkrSz, hgkrSpec.1] at hk; omega
  have hspecEq : (gkrLayerSchedule (sp.p.logNumRows + 2))[k]'(by omega) = spec := by
    rw [Array.getElem?_eq_getElem (by omega)] at hspec; exact Option.some.inj hspec
  have hspecProp := hgkrSpec.2.2.2.1 k (by omega)
  rw [hspecEq] at hspecProp
  have hdepthLe : spec.bitDepth + spec.arity ≤ 30 := by
    have hmono : ∀ i (hi : i < (gkrLayerSchedule (sp.p.logNumRows + 2)).size),
        ((gkrLayerSchedule (sp.p.logNumRows + 2))[i]'hi).bitDepth +
        ((gkrLayerSchedule (sp.p.logNumRows + 2))[i]'hi).arity ≤ sp.p.logNumRows + 2 := by
      intro i hi
      induction hrem : (gkrLayerSchedule (sp.p.logNumRows + 2)).size - 1 - i generalizing i with
      | zero =>
        have hiLast : i = (gkrLayerSchedule (sp.p.logNumRows + 2)).size - 1 := by omega
        subst hiLast; omega
      | succ r' ihr =>
        have hnxt := hgkrSpec.2.2.2.2.1 i (by omega)
        have hle := ihr (i + 1) (by omega) (by omega)
        omega
    have := hmono k (by omega); rw [hspecEq] at this; omega
  -- `b+0..11`: load `gkrCur`, `gkrCurL`, `gkrCurStep`, sample `lam`, `claim := lam * vDen + vNum`
  obtain ⟨_, f1, hf1, hr1⟩ := elim_loadA0_abs (by rw [hst]; ps_at h2b.hL1, 0) (gl_lt_order_of_le_65536 (by decide)) hrun
  obtain ⟨f2, hf2, hr2⟩ := elim_brEq_notTaken (by ps_at h2b.hL1, 1) (by omega)
    (by dsimp only; rw [hgkrCur]
        exact gl_ofNat_ne_of_ne (by unfold Goldilocks.order; omega)
          (by unfold ScheduleParams.gkrLen Goldilocks.order; omega) (by omega)) hr1
  have hkNat : (s.mem H4MemLayout.gkrCur).c0.toNat = k := by
    rw [hgkrCur]; exact gl_toNat_ofNat_lt (by unfold Goldilocks.order; omega)
  obtain ⟨_, f3, hf3, hr3⟩ := elim_loadE_idx (by ps_at h2b.hL1, 2)
    (by dsimp only; rw [hkNat]; unfold H4MemLayout.gkrLTbl Goldilocks.order; omega) hr2
  dsimp only at hr3
  obtain ⟨_, f4, hf4, hr4⟩ := elim_storeE_abs (by ps_at h2b.hL1, 3) (gl_lt_order_of_le_65536 (by decide)) hr3
  dsimp only at hr4
  obtain ⟨_, f5, hf5, hr5⟩ := elim_loadE_idx (by ps_at h2b.hL1, 4)
    (by dsimp only; rw [hkNat]; unfold H4MemLayout.gkrStepTbl Goldilocks.order; omega) hr4
  dsimp only at hr5
  obtain ⟨_, f6, hf6, hr6⟩ := elim_storeE_abs (by ps_at h2b.hL1, 5) (gl_lt_order_of_le_65536 (by decide)) hr5
  dsimp only at hr6
  obtain ⟨_, f7, hf7, hr7⟩ := elim_storeImm_abs (by ps_at h2b.hL1, 6) (gl_lt_order_of_le_65536 (by decide)) hr6
  dsimp only at hr7
  have hLval : s.mem (H4MemLayout.gkrLTbl + k) = GoldilocksExt5.embed (Goldilocks.ofNat spec.bitDepth) :=
    startupConstsMem_gkrLTbl hf.hsc hk16 hspec
  have hSval : s.mem (H4MemLayout.gkrStepTbl + k) = GoldilocksExt5.embed (Goldilocks.ofNat spec.arity) :=
    startupConstsMem_gkrStepTbl hf.hsc hk16 hspec
  rw [hkNat, hLval, mw_ne (by unfold H4MemLayout.gkrStepTbl H4MemLayout.gkrCurL; omega), hSval] at hr7
  obtain ⟨_, ch1, lamV, f8, s8, hf8, hstep8, hst8, hsampLam, hret8, hch8, hf8', hkept8, hr8⟩ :=
    call_chSampExt5 hs hpcs rfl
      (coreFrame_of_ge_bitrev hf
        (b2NextHOk_preserved hf.hnext (by dsimp only; omega)
          (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide)]))
        (fun a ha => by dsimp only; rw [mw_ne (by omega),
          mw_ne (by unfold H4MemLayout.raL0 H4MemLayout.gkrCurStep at *; omega),
          mw_ne (by unfold H4MemLayout.raL0 H4MemLayout.gkrCurL at *; omega)])
        (fun a ha => by dsimp only; rw [mw_ne (by unfold H4MemLayout.bitrevT0 H4MemLayout.raL0 at *; omega),
          mw_ne (by unfold H4MemLayout.bitrevT0 H4MemLayout.gkrCurStep at *; omega),
          mw_ne (by unfold H4MemLayout.bitrevT0 H4MemLayout.gkrCurL at *; omega)]))
      (chMemInv_mem_congr_core hch (by dsimp only; omega) (fun a ha => by
        have hcb := chCoreAddr_bounds ha; dsimp only
        rw [mw_ne (by unfold H4MemLayout.raL0; omega), mw_ne (by unfold H4MemLayout.gkrCurStep; omega),
          mw_ne (by unfold H4MemLayout.gkrCurL; omega)]))
      (by dsimp only; rw [mw_eq]; rfl) (by omega) hr7
  -- `b+7..18`: `lam := ret0`, `claim := lam * vDen + vNum`, set `(i1, i2) := (deg, 2*2^arity)`, `i0 := 0`
  obtain ⟨_, f9, hf9, hr9⟩ := elim_loadE_abs (by rw [hst8]; ps_at h2b.hL1, 7) (gl_lt_order_of_le_65536 (by decide)) hr8
  obtain ⟨_, f10, hf10, hr10⟩ := elim_storeE_abs (by ps_at h2b.hL1, 8) (gl_lt_order_of_le_65536 (by decide)) hr9
  dsimp only at hr10
  obtain ⟨_, f11, hf11, hr11⟩ := elim_mulMem_abs (by ps_at h2b.hL1, 9) (gl_lt_order_of_le_65536 (by decide)) hr10
  dsimp only at hr11
  obtain ⟨_, f12, hf12, hr12⟩ := elim_addMem_abs (by ps_at h2b.hL1, 10) (gl_lt_order_of_le_65536 (by decide)) hr11
  dsimp only at hr12
  obtain ⟨_, f13, hf13, hr13⟩ := elim_storeE_abs (by ps_at h2b.hL1, 11) (gl_lt_order_of_le_65536 (by decide)) hr12
  dsimp only at hr13
  obtain ⟨_, f14, hf14, hr14⟩ := elim_loadA0_abs (by ps_at h2b.hL1, 12) (gl_lt_order_of_le_65536 (by decide)) hr13
  dsimp only at hr14
  have hkeep8 : ∀ a, ChUnchanged a → a ≠ H4MemLayout.raL0 → a ≠ H4MemLayout.raL1 →
      a ≠ H4MemLayout.raL2 → a ≠ H4MemLayout.ret0 → a ≠ H4MemLayout.tmpSt →
      a ≠ H4MemLayout.gkrCurL → a ≠ H4MemLayout.gkrCurStep →
      a ≠ H4MemLayout.subI0 → a ≠ H4MemLayout.subI2 →
      a ≠ H4MemLayout.subT0 → a ≠ H4MemLayout.subT1 → a ≠ H4MemLayout.subT2 →
      s8.mem a = s.mem a := fun a hc h0 h1 h2 hr hts hgl hgs hi0 hi2 ht0 ht1 ht2 => by
    rw [hkept8 a ⟨hc, h1, h2, hr, hts, hi0, hi2, ht0, ht1, ht2⟩]; dsimp only
    rw [mw_ne h0, mw_ne hgs, mw_ne hgl]
  have hstep8_mem : s8.mem H4MemLayout.gkrCurStep = GoldilocksExt5.embed (Goldilocks.ofNat spec.arity) := by
    rw [hkept8 _ ⟨chUnchanged_580_599 (by decide) (by decide), by decide, by decide, by decide,
      by decide, by decide, by decide, by decide, by decide, by decide⟩]
    dsimp only; rw [mw_ne (by decide), mw_eq]
  have hl8_mem : s8.mem H4MemLayout.gkrCurL = GoldilocksExt5.embed (Goldilocks.ofNat spec.bitDepth) := by
    rw [hkept8 _ ⟨chUnchanged_580_599 (by decide) (by decide), by decide, by decide, by decide,
      by decide, by decide, by decide, by decide, by decide, by decide⟩]
    dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_eq]
  have hvDen8 : s8.mem H4MemLayout.vDen = vDen0 := by
    rw [hkeep8 _ (chUnchanged_488_572 (by decide) (by decide)) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hvDen]
  have hvNum8 : s8.mem H4MemLayout.vNum = vNum0 := by
    rw [hkeep8 _ (chUnchanged_488_572 (by decide) (by decide)) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hvNum]
  have hclInitEq : (lamV.mul vDen0).add vNum0 = vNum0.add (lamV.mul vDen0) := by
    apply toModel_injective; simp only [ext5_toModel_add, ext5_toModel_mul]; ring
  -- Merge branch on `spec.arity ∈ {1, 2}` at `b + 18` (`gkr_sc_start`) with `(deg, cnt)` set:
  have h18 : ∃ f18 s18, f18 < f14 ∧ s8.step < s18.step ∧ s18.st = pcs.phase2b + 19 ∧
      s18.mem H4MemLayout.gkrCurL = GoldilocksExt5.embed (Goldilocks.ofNat spec.bitDepth) ∧
      (s18.mem H4MemLayout.i1).c0 = Goldilocks.ofNat spec.deg ∧
      s18.mem H4MemLayout.i2 = GoldilocksExt5.embed (Goldilocks.ofNat cnt) ∧
      s18.mem H4MemLayout.i0 = GoldilocksExt5.embed (Goldilocks.ofNat 0) ∧
      s18.mem H4MemLayout.lam = lamV ∧
      s18.mem H4MemLayout.claim = vNum0.add (lamV.mul vDen0) ∧
      ChMemInv ch1 .empty s18 ∧ CoreFrame sp s18 ∧
      MemKept s8.mem s18.mem (fun a => a ≠ H4MemLayout.lam ∧ a ≠ H4MemLayout.claim ∧
        a ≠ H4MemLayout.i0 ∧ a ≠ H4MemLayout.i1 ∧ a ≠ H4MemLayout.i2) ∧
      runWhirVerFsmFuel table pubIo memSize tape f18 s18 = some true := by
    rcases hspecProp with ⟨ha1, hd3, _, _⟩ | ⟨ha2, hd5⟩
    · have hcnt4 : cnt = 4 := by dsimp only [cnt]; rw [ha1]; rfl
      obtain ⟨f15, hf15, hr15⟩ := elim_brEq_notTaken (by ps_at h2b.hL1, 13) (by omega)
        (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), hstep8_mem, ha1]
            dsimp only [GoldilocksExt5.embed]
            exact gl_ofNat_ne_of_ne (by decide) (by decide) (by decide)) hr14
      obtain ⟨_, f16, hf16, hr16⟩ := elim_storeImm_abs (by ps_at h2b.hL1, 14) (gl_lt_order_of_le_65536 (by decide)) hr15
      dsimp only at hr16
      obtain ⟨_, f17, hf17, hr17⟩ := elim_storeImm_abs (by ps_at h2b.hL1, 15) (gl_lt_order_of_le_65536 (by decide)) hr16
      dsimp only at hr17
      obtain ⟨_, f18, hf18, hr18⟩ := elim_storeImm_abs (by ps_at h2b.hL1, 18) (gl_lt_order_of_le_65536 (by decide)) hr17
      dsimp only at hr18
      obtain ⟨s18, hs18, hr18⟩ : ∃ s18, s18 = _ ∧ runWhirVerFsmFuel table pubIo memSize tape f18 s18 = some true := ⟨_, rfl, hr18⟩
      refine ⟨f18, s18, by clear * - hf15 hf16 hf17 hf18; omega, by rw [hs18]; dsimp only; omega, by rw [hs18],
        (by rw [hs18]; dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), hl8_mem]),
        (by rw [hs18]; dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_eq, hd3]; rfl),
        (by rw [hs18]; dsimp only; rw [mw_ne (by decide), mw_eq, hcnt4]),
        (by rw [hs18]; dsimp only; rw [mw_eq]),
        (by rw [hs18]; dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_eq, hret8]),
        (by rw [hs18]; dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_eq,
            mw_ne (by decide), mw_ne (by decide), hret8, hvDen8, hvNum8, hclInitEq]),
        chMemInv_mem_congr_core hch8 (by rw [hs18]; dsimp only; omega) (fun a ha => by
          have hcb := chCoreAddr_bounds ha; rw [hs18]; dsimp only
          rw [mw_ne (by unfold H4MemLayout.i0; omega), mw_ne (by unfold H4MemLayout.i2; omega),
            mw_ne (by unfold H4MemLayout.i1; omega), mw_ne (by unfold H4MemLayout.claim; omega),
            mw_ne (by unfold H4MemLayout.lam; omega)]),
        coreFrame_of_ge_bitrev hf8'
          (b2NextHOk_preserved hf8'.hnext (by rw [hs18]; dsimp only; omega)
            (by rw [hs18]; dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_ne (by decide)]))
          (fun a ha => by rw [hs18]; dsimp only; rw [mw_ne (by unfold H4MemLayout.raL0 H4MemLayout.i0 at *; omega),
            mw_ne (by unfold H4MemLayout.raL0 H4MemLayout.i2 at *; omega),
            mw_ne (by unfold H4MemLayout.raL0 H4MemLayout.i1 at *; omega),
            mw_ne (by unfold H4MemLayout.raL0 H4MemLayout.claim at *; omega),
            mw_ne (by unfold H4MemLayout.raL0 H4MemLayout.lam at *; omega)])
          (fun a ha => by rw [hs18]; dsimp only; rw [mw_ne (by unfold H4MemLayout.bitrevT0 H4MemLayout.i0 at *; omega),
            mw_ne (by unfold H4MemLayout.bitrevT0 H4MemLayout.i2 at *; omega),
            mw_ne (by unfold H4MemLayout.bitrevT0 H4MemLayout.i1 at *; omega),
            mw_ne (by unfold H4MemLayout.bitrevT0 H4MemLayout.claim at *; omega),
            mw_ne (by unfold H4MemLayout.bitrevT0 H4MemLayout.lam at *; omega)]),
        fun a ha => by rw [hs18]; dsimp only; rw [mw_ne ha.2.2.1, mw_ne ha.2.2.2.2, mw_ne ha.2.2.2.1, mw_ne ha.2.1, mw_ne ha.1],
        hr18⟩
    · have hcnt8 : cnt = 8 := by dsimp only [cnt]; rw [ha2]; rfl
      obtain ⟨f15, hf15, hr15⟩ := elim_brEq_taken (by ps_at h2b.hL1, 13) (by omega)
        (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), hstep8_mem, ha2]; rfl) hr14
      obtain ⟨_, f16, hf16, hr16⟩ := elim_storeImm_abs (by ps_at h2b.hL1, 16) (gl_lt_order_of_le_65536 (by decide)) hr15
      dsimp only at hr16
      obtain ⟨_, f17, hf17, hr17⟩ := elim_storeImm_abs (by ps_at h2b.hL1, 17) (gl_lt_order_of_le_65536 (by decide)) hr16
      dsimp only at hr17
      obtain ⟨_, f18, hf18, hr18⟩ := elim_storeImm_abs (by ps_at h2b.hL1, 18) (gl_lt_order_of_le_65536 (by decide)) hr17
      dsimp only at hr18
      obtain ⟨s18, hs18, hr18⟩ : ∃ s18, s18 = _ ∧ runWhirVerFsmFuel table pubIo memSize tape f18 s18 = some true := ⟨_, rfl, hr18⟩
      refine ⟨f18, s18, by clear * - hf15 hf16 hf17 hf18; omega, by rw [hs18]; dsimp only; omega, by rw [hs18],
        (by rw [hs18]; dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), hl8_mem]),
        (by rw [hs18]; dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_eq, hd5]; rfl),
        (by rw [hs18]; dsimp only; rw [mw_ne (by decide), mw_eq, hcnt8]),
        (by rw [hs18]; dsimp only; rw [mw_eq]),
        (by rw [hs18]; dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_eq, hret8]),
        (by rw [hs18]; dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_eq,
            mw_ne (by decide), mw_ne (by decide), hret8, hvDen8, hvNum8, hclInitEq]),
        chMemInv_mem_congr_core hch8 (by rw [hs18]; dsimp only; omega) (fun a ha => by
          have hcb := chCoreAddr_bounds ha; rw [hs18]; dsimp only
          rw [mw_ne (by unfold H4MemLayout.i0; omega), mw_ne (by unfold H4MemLayout.i2; omega),
            mw_ne (by unfold H4MemLayout.i1; omega), mw_ne (by unfold H4MemLayout.claim; omega),
            mw_ne (by unfold H4MemLayout.lam; omega)]),
        coreFrame_of_ge_bitrev hf8'
          (b2NextHOk_preserved hf8'.hnext (by rw [hs18]; dsimp only; omega)
            (by rw [hs18]; dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_ne (by decide)]))
          (fun a ha => by rw [hs18]; dsimp only; rw [mw_ne (by unfold H4MemLayout.raL0 H4MemLayout.i0 at *; omega),
            mw_ne (by unfold H4MemLayout.raL0 H4MemLayout.i2 at *; omega),
            mw_ne (by unfold H4MemLayout.raL0 H4MemLayout.i1 at *; omega),
            mw_ne (by unfold H4MemLayout.raL0 H4MemLayout.claim at *; omega),
            mw_ne (by unfold H4MemLayout.raL0 H4MemLayout.lam at *; omega)])
          (fun a ha => by rw [hs18]; dsimp only; rw [mw_ne (by unfold H4MemLayout.bitrevT0 H4MemLayout.i0 at *; omega),
            mw_ne (by unfold H4MemLayout.bitrevT0 H4MemLayout.i2 at *; omega),
            mw_ne (by unfold H4MemLayout.bitrevT0 H4MemLayout.i1 at *; omega),
            mw_ne (by unfold H4MemLayout.bitrevT0 H4MemLayout.claim at *; omega),
            mw_ne (by unfold H4MemLayout.bitrevT0 H4MemLayout.lam at *; omega)]),
        fun a ha => by rw [hs18]; dsimp only; rw [mw_ne ha.2.2.1, mw_ne ha.2.2.2.2, mw_ne ha.2.2.2.1, mw_ne ha.2.1, mw_ne ha.1],
        hr18⟩
  obtain ⟨f18, s18, hf18, hstep18, hst18, hl18, hi1_18, hi2_18, hi0_18, hlam18, hcl18,
    hch18, hf18', hkept18, hr18⟩ := h18
  -- `b+19..29`: `phase2b_scLoop`
  have hdegBds : 2 ≤ spec.deg ∧ spec.deg ≤ 5 := by rcases hspecProp with ⟨_, hd, _, _⟩ | ⟨_, hd⟩ <;> omega
  obtain ⟨scBs, ch2, uL, cl1, f20, s20, huSz, hf20, hstep20, hst20, hforSc, huMem20, hcl20, hch20, hf20', hkept20, hr20⟩ :=
    phase2b_scLoop hs h2b hpcs (by omega) hdegBds.1 hdegBds.2 hst18 hf18' hch18 hl18 hi1_18 hi0_18 hcl18 hr18
  -- `b+30..39`: `phase2b_rdChLoop`
  have hcntLe8 : cnt ≤ 8 := by dsimp only [cnt]; split <;> omega
  have hi2_20 : s20.mem H4MemLayout.i2 = GoldilocksExt5.embed (Goldilocks.ofNat cnt) := by
    rw [hkept20 _ ⟨chUnchanged_488_572 (by decide) (by decide), by decide, by decide, by decide,
      by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      by unfold H4MemLayout.i2 H4MemLayout.scCoeffs; omega,
      by unfold H4MemLayout.i2 H4MemLayout.gkrUL; omega⟩, hi2_18]
  obtain ⟨chVals, f22, s22, hchVSz, hf22, hstep22, hst22, hchVMem, hkept22, hr22⟩ :=
    phase2b_rdChLoop hs h2b hpcs hcntLe8 hst20 hi2_20 hr20
  -- `b+40..44` (offsets `1..5` of `hL3`): `chObsExt5 8 gkrCh i2`
  have hi2_22 : s22.mem H4MemLayout.i2 = GoldilocksExt5.embed (Goldilocks.ofNat cnt) := by
    rw [hkept22 _ ⟨by decide, by decide, by decide, by unfold H4MemLayout.i2 H4MemLayout.gkrCh; omega⟩, hi2_20]
  obtain ⟨_, f23, hf23, hr23⟩ := elim_storeImm_abs (by rw [hst22]; ps_at h2b.hL3, 1) (gl_lt_order_of_le_65536 (by decide)) hr22
  obtain ⟨_, f24, hf24, hr24⟩ := elim_storeImm_abs (by ps_at h2b.hL3, 2) (gl_lt_order_of_le_65536 (by decide)) hr23
  dsimp only at hr24
  obtain ⟨_, f25, hf25, hr25⟩ := elim_loadA0_abs (by ps_at h2b.hL3, 3) (gl_lt_order_of_le_65536 (by decide)) hr24
  dsimp only at hr25
  obtain ⟨_, f26, hf26, hr26⟩ := elim_storeA0_abs (by ps_at h2b.hL3, 4) (gl_lt_order_of_le_65536 (by decide)) hr25
  dsimp only at hr26
  obtain ⟨_, f27, hf27, hr27⟩ := elim_storeImm_abs (by ps_at h2b.hL3, 5) (gl_lt_order_of_le_65536 (by decide)) hr26
  dsimp only at hr27
  have hf22' : CoreFrame sp s22 := coreFrame_of_ge_bitrev hf20'
    (b2NextHOk_preserved hf20'.hnext (by omega)
      (hkept22 _ ⟨by decide, by decide, by decide, by unfold H4MemLayout.b2NextH H4MemLayout.gkrCh; omega⟩))
    (fun a ha => hkept22 a ⟨by omega, by unfold H4MemLayout.raL0 H4MemLayout.ret0 at *; omega,
      by unfold H4MemLayout.raL0 H4MemLayout.i0 at *; omega, by unfold H4MemLayout.raL0 H4MemLayout.gkrCh at *; omega⟩)
    (fun a ha => hkept22 a ⟨by unfold H4MemLayout.bitrevT0 H4MemLayout.raL0 at *; omega,
      by unfold H4MemLayout.bitrevT0 H4MemLayout.ret0 at *; omega,
      by unfold H4MemLayout.bitrevT0 H4MemLayout.i0 at *; omega,
      by unfold H4MemLayout.bitrevT0 H4MemLayout.gkrCh at *; omega⟩)
  have hGkrChUntouched : ∀ j < chVals.size, SoteLoopUntouched (H4MemLayout.gkrCh + j) := by
    intro j _
    unfold SoteLoopUntouched SoteFlushUntouched H4MemLayout.gkrCh H4MemLayout.b2NextH H4MemLayout.b2IsFirst H4MemLayout.b2HPrev H4MemLayout.b2TLo H4MemLayout.b2WCnt H4MemLayout.b2ByteAcc H4MemLayout.b2HCur H4MemLayout.b2PairId H4MemLayout.raL2 H4MemLayout.subI0 H4MemLayout.subI2 H4MemLayout.subT0 H4MemLayout.subT1
    omega
  obtain ⟨pend28, f28, s28, hf28, hstep28, hst28, hpend28, hch28, hf28', hkept28, hr28⟩ :=
    call_chObsExt5 (domId := 8) (src := H4MemLayout.gkrCh) (xs := chVals) hs hpcs rfl
      (coreFrame_of_ge_bitrev hf22'
        (b2NextHOk_preserved hf22'.hnext (by dsimp only; omega)
          (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_ne (by decide)]))
        (fun a ha => by dsimp only; rw [mw_ne (by omega), mw_ne (by unfold H4MemLayout.raL0 H4MemLayout.arg2 at *; omega),
          mw_ne (by unfold H4MemLayout.raL0 H4MemLayout.arg1 at *; omega),
          mw_ne (by unfold H4MemLayout.raL0 H4MemLayout.arg0 at *; omega)])
        (fun a ha => by dsimp only; rw [mw_ne (by unfold H4MemLayout.bitrevT0 H4MemLayout.raL0 at *; omega),
          mw_ne (by unfold H4MemLayout.bitrevT0 H4MemLayout.arg2 at *; omega),
          mw_ne (by unfold H4MemLayout.bitrevT0 H4MemLayout.arg1 at *; omega),
          mw_ne (by unfold H4MemLayout.bitrevT0 H4MemLayout.arg0 at *; omega)]))
      (chMemInv_mem_congr_core hch20 (by dsimp only; omega) (fun a ha => by
        have hcb := chCoreAddr_bounds ha; dsimp only
        rw [mw_ne (by unfold H4MemLayout.raL0; omega), mw_ne (by unfold H4MemLayout.arg2; omega),
          mw_ne (by unfold H4MemLayout.arg1; omega), mw_ne (by unfold H4MemLayout.arg0; omega),
          hkept22 a ⟨by unfold H4MemLayout.raL0; omega, by unfold H4MemLayout.ret0; omega,
            by unfold H4MemLayout.i0; omega, by unfold H4MemLayout.gkrCh; omega⟩]))
      (by decide)
      (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_eq])
      (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_eq]; rfl)
      (by dsimp only; rw [mw_ne (by decide), mw_eq, mw_ne (by decide), mw_ne (by decide), hi2_22]
          dsimp only [GoldilocksExt5.embed]; rw [show Goldilocks.ofNat 0 = Goldilocks.zero from rfl, gl_add_zero, hchVSz])
      (by omega) (by unfold H4MemLayout.gkrCh Goldilocks.order; omega)
      (fun j hj => by dsimp only; rw [mw_ne (by unfold H4MemLayout.gkrCh H4MemLayout.raL0; omega),
        mw_ne (by unfold H4MemLayout.gkrCh H4MemLayout.arg2; omega),
        mw_ne (by unfold H4MemLayout.gkrCh H4MemLayout.arg1; omega),
        mw_ne (by unfold H4MemLayout.gkrCh H4MemLayout.arg0; omega), hchVMem j hj])
      hGkrChUntouched
      (by dsimp only; rw [mw_eq]; rfl) (by omega) hr27
  subst hpend28
  -- Frame helper `s28` → `s20` → `s18` → `s8` → `s`:
  have hkeep28_20 : ∀ a, ChUnchanged a → a ≠ H4MemLayout.raL0 → a ≠ H4MemLayout.raL2 →
      a ≠ H4MemLayout.arg0 → a ≠ H4MemLayout.arg1 → a ≠ H4MemLayout.arg2 → a ≠ H4MemLayout.ret0 →
      a ≠ H4MemLayout.i0 → a ≠ H4MemLayout.tmpSt →
      a ≠ H4MemLayout.subI0 → a ≠ H4MemLayout.subI2 →
      a ≠ H4MemLayout.subT0 → a ≠ H4MemLayout.subT1 → a ≠ H4MemLayout.subT2 →
      ¬(H4MemLayout.gkrCh ≤ a ∧ a < H4MemLayout.gkrCh + 8) → s28.mem a = s20.mem a :=
    fun a hc h0 h2 ha0 ha1 ha2 hr hi0 hts hsi0 hsi2 hst0 hst1 hst2 hchR => by
      rw [hkept28 a ⟨hc, ha0, ha1, h2, hsi0, hsi2, hst0, hst1, hst2, hts⟩]; dsimp only
      rw [mw_ne h0, mw_ne ha2, mw_ne ha1, mw_ne ha0, hkept22 a ⟨h0, hr, hi0, hchR⟩]
  have hrMem28 : MemHasExt5Array s28.mem H4MemLayout.gkrRCur rCur := fun i hi => by
    rw [hkeep28_20 _ (chUnchanged_ge_616 (by unfold H4MemLayout.gkrRCur; omega))
      (by unfold H4MemLayout.gkrRCur H4MemLayout.raL0; omega)
      (by unfold H4MemLayout.gkrRCur H4MemLayout.raL2; omega)
      (by unfold H4MemLayout.gkrRCur H4MemLayout.arg0; omega)
      (by unfold H4MemLayout.gkrRCur H4MemLayout.arg1; omega)
      (by unfold H4MemLayout.gkrRCur H4MemLayout.arg2; omega)
      (by unfold H4MemLayout.gkrRCur H4MemLayout.ret0; omega)
      (by unfold H4MemLayout.gkrRCur H4MemLayout.i0; omega)
      (by unfold H4MemLayout.gkrRCur H4MemLayout.tmpSt; omega)
      (by unfold H4MemLayout.gkrRCur H4MemLayout.subI0; omega)
      (by unfold H4MemLayout.gkrRCur H4MemLayout.subI2; omega)
      (by unfold H4MemLayout.gkrRCur H4MemLayout.subT0; omega)
      (by unfold H4MemLayout.gkrRCur H4MemLayout.subT1; omega)
      (by unfold H4MemLayout.gkrRCur H4MemLayout.subT2; omega)
      (by unfold H4MemLayout.gkrRCur H4MemLayout.gkrCh; omega),
      hkept20 _ ⟨chUnchanged_ge_616 (by unfold H4MemLayout.gkrRCur; omega),
        by unfold H4MemLayout.gkrRCur H4MemLayout.raL0; omega,
        by unfold H4MemLayout.gkrRCur H4MemLayout.raL1; omega,
        by unfold H4MemLayout.gkrRCur H4MemLayout.raL2; omega,
        by unfold H4MemLayout.gkrRCur H4MemLayout.arg0; omega,
        by unfold H4MemLayout.gkrRCur H4MemLayout.arg1; omega,
        by unfold H4MemLayout.gkrRCur H4MemLayout.arg2; omega,
        by unfold H4MemLayout.gkrRCur H4MemLayout.ret0; omega,
        by unfold H4MemLayout.gkrRCur H4MemLayout.tmpSt; omega,
        by unfold H4MemLayout.gkrRCur H4MemLayout.claim; omega,
        by unfold H4MemLayout.gkrRCur H4MemLayout.i0; omega,
        by unfold H4MemLayout.gkrRCur H4MemLayout.t5; omega,
        by unfold H4MemLayout.gkrRCur H4MemLayout.t6; omega,
        by unfold H4MemLayout.gkrRCur H4MemLayout.t7; omega,
        by unfold H4MemLayout.gkrRCur H4MemLayout.subI0; omega,
        by unfold H4MemLayout.gkrRCur H4MemLayout.subI2; omega,
        by unfold H4MemLayout.gkrRCur H4MemLayout.subT0; omega,
        by unfold H4MemLayout.gkrRCur H4MemLayout.subT1; omega,
        by unfold H4MemLayout.gkrRCur H4MemLayout.subT2; omega,
        by unfold H4MemLayout.gkrRCur H4MemLayout.scCoeffs; omega,
        by unfold H4MemLayout.gkrRCur H4MemLayout.gkrUL; omega⟩,
      hkept18 _ ⟨by unfold H4MemLayout.gkrRCur H4MemLayout.lam; omega,
        by unfold H4MemLayout.gkrRCur H4MemLayout.claim; omega,
        by unfold H4MemLayout.gkrRCur H4MemLayout.i0; omega,
        by unfold H4MemLayout.gkrRCur H4MemLayout.i1; omega,
        by unfold H4MemLayout.gkrRCur H4MemLayout.i2; omega⟩,
      hkeep8 _ (chUnchanged_ge_616 (by unfold H4MemLayout.gkrRCur; omega))
        (by unfold H4MemLayout.gkrRCur H4MemLayout.raL0; omega)
        (by unfold H4MemLayout.gkrRCur H4MemLayout.raL1; omega)
        (by unfold H4MemLayout.gkrRCur H4MemLayout.raL2; omega)
        (by unfold H4MemLayout.gkrRCur H4MemLayout.ret0; omega)
        (by unfold H4MemLayout.gkrRCur H4MemLayout.tmpSt; omega)
        (by unfold H4MemLayout.gkrRCur H4MemLayout.gkrCurL; omega)
        (by unfold H4MemLayout.gkrRCur H4MemLayout.gkrCurStep; omega)
        (by unfold H4MemLayout.gkrRCur H4MemLayout.subI0; omega)
        (by unfold H4MemLayout.gkrRCur H4MemLayout.subI2; omega)
        (by unfold H4MemLayout.gkrRCur H4MemLayout.subT0; omega)
        (by unfold H4MemLayout.gkrRCur H4MemLayout.subT1; omega)
        (by unfold H4MemLayout.gkrRCur H4MemLayout.subT2; omega), hrMem i hi]
  have huMem28 : MemHasExt5Array s28.mem H4MemLayout.gkrUL uL := fun i hi => by
    rw [hkeep28_20 _ (chUnchanged_ge_616 (by unfold H4MemLayout.gkrUL; omega))
      (by unfold H4MemLayout.gkrUL H4MemLayout.raL0; omega)
      (by unfold H4MemLayout.gkrUL H4MemLayout.raL2; omega)
      (by unfold H4MemLayout.gkrUL H4MemLayout.arg0; omega)
      (by unfold H4MemLayout.gkrUL H4MemLayout.arg1; omega)
      (by unfold H4MemLayout.gkrUL H4MemLayout.arg2; omega)
      (by unfold H4MemLayout.gkrUL H4MemLayout.ret0; omega)
      (by unfold H4MemLayout.gkrUL H4MemLayout.i0; omega)
      (by unfold H4MemLayout.gkrUL H4MemLayout.tmpSt; omega)
      (by unfold H4MemLayout.gkrUL H4MemLayout.subI0; omega)
      (by unfold H4MemLayout.gkrUL H4MemLayout.subI2; omega)
      (by unfold H4MemLayout.gkrUL H4MemLayout.subT0; omega)
      (by unfold H4MemLayout.gkrUL H4MemLayout.subT1; omega)
      (by unfold H4MemLayout.gkrUL H4MemLayout.subT2; omega)
      (by unfold H4MemLayout.gkrUL H4MemLayout.gkrCh; omega), huMem20 i hi]
  have hl28 : s28.mem H4MemLayout.gkrCurL = GoldilocksExt5.embed (Goldilocks.ofNat spec.bitDepth) := by
    rw [hkeep28_20 _ (chUnchanged_580_599 (by decide) (by decide)) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by unfold H4MemLayout.gkrCurL H4MemLayout.gkrCh; omega),
      hkept20 _ ⟨chUnchanged_580_599 (by decide) (by decide), by decide, by decide, by decide,
        by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
        by decide, by decide, by decide, by decide, by decide, by decide, by decide,
        by unfold H4MemLayout.gkrCurL H4MemLayout.scCoeffs; omega,
        by unfold H4MemLayout.gkrCurL H4MemLayout.gkrUL; omega⟩, hl18]
  -- `b+45..53` (offsets `6..14` of `hL3`): `eqEval gkrRCur gkrUL gkrCurL; storeE t0; loadA0 gkrCurStep; brEq 1 (b+136)`
  obtain ⟨_, f29, hf29, hr29⟩ := elim_storeImm_abs (by rw [hst28]; ps_at h2b.hL3, 6) (gl_lt_order_of_le_65536 (by decide)) hr28
  obtain ⟨_, f30, hf30, hr30⟩ := elim_storeImm_abs (by ps_at h2b.hL3, 7) (gl_lt_order_of_le_65536 (by decide)) hr29
  dsimp only at hr30
  obtain ⟨_, f31, hf31, hr31⟩ := elim_loadA0_abs (by ps_at h2b.hL3, 8) (gl_lt_order_of_le_65536 (by decide)) hr30
  dsimp only at hr31
  obtain ⟨_, f32, hf32, hr32⟩ := elim_storeA0_abs (by ps_at h2b.hL3, 9) (gl_lt_order_of_le_65536 (by decide)) hr31
  dsimp only at hr32
  obtain ⟨_, f33, hf33, hr33⟩ := elim_storeImm_abs (by ps_at h2b.hL3, 10) (gl_lt_order_of_le_65536 (by decide)) hr32
  dsimp only at hr33
  obtain ⟨f34, s34, hf34, hstep34, hst34, heqEval, hkept34, hr34⟩ :=
    sub_eqEval_spec (baseX := H4MemLayout.gkrRCur) (baseY := H4MemLayout.gkrUL) (n := spec.bitDepth)
      (xs := rCur) (ys := uL) hs.hEqEval rfl
      (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_ne (by decide),
          startupConstsMem_constOne hf28'.hsc]; rfl)
      (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_eq]; rfl)
      (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_eq]; rfl)
      (by dsimp only; rw [mw_ne (by decide), mw_eq, mw_ne (by decide), mw_ne (by decide), hl28]
          dsimp only [GoldilocksExt5.embed]; rw [show Goldilocks.ofNat 0 = Goldilocks.zero from rfl, gl_add_zero])
      hrSz huSz (by unfold H4MemLayout.gkrRCur Goldilocks.order; omega)
      (by unfold H4MemLayout.gkrUL Goldilocks.order; omega)
      (fun j hj => by dsimp only; rw [mw_ne (by unfold H4MemLayout.gkrRCur H4MemLayout.raL0; omega),
        mw_ne (by unfold H4MemLayout.gkrRCur H4MemLayout.arg2; omega),
        mw_ne (by unfold H4MemLayout.gkrRCur H4MemLayout.arg1; omega),
        mw_ne (by unfold H4MemLayout.gkrRCur H4MemLayout.arg0; omega), hrMem28 j hj])
      (fun j hj => by dsimp only; rw [mw_ne (by unfold H4MemLayout.gkrUL H4MemLayout.raL0; omega),
        mw_ne (by unfold H4MemLayout.gkrUL H4MemLayout.arg2; omega),
        mw_ne (by unfold H4MemLayout.gkrUL H4MemLayout.arg1; omega),
        mw_ne (by unfold H4MemLayout.gkrUL H4MemLayout.arg0; omega), huMem28 j hj])
      (fun j hj => ⟨by unfold H4MemLayout.gkrRCur H4MemLayout.ret0; omega,
        by unfold H4MemLayout.gkrRCur H4MemLayout.subI0; omega,
        by unfold H4MemLayout.gkrRCur H4MemLayout.subT0; omega,
        by unfold H4MemLayout.gkrRCur H4MemLayout.subT1; omega,
        by unfold H4MemLayout.gkrRCur H4MemLayout.subT2; omega⟩)
      (fun j hj => ⟨by unfold H4MemLayout.gkrUL H4MemLayout.ret0; omega,
        by unfold H4MemLayout.gkrUL H4MemLayout.subI0; omega,
        by unfold H4MemLayout.gkrUL H4MemLayout.subT0; omega,
        by unfold H4MemLayout.gkrUL H4MemLayout.subT1; omega,
        by unfold H4MemLayout.gkrUL H4MemLayout.subT2; omega⟩)
      (by dsimp only; rw [mw_eq]; rfl) (by omega) hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hr33
  set eqV : GoldilocksExt5 := s34.mem H4MemLayout.ret0
  have hret34 : s34.mem H4MemLayout.ret0 = eqV := rfl
  have heqBranch : (if spec.bitDepth == 0 then some GoldilocksExt5.one else eqEval rCur uL) = some eqV := by
    by_cases h0 : spec.bitDepth = 0
    · simp only [h0, beq_self_eq_true, ↓reduceIte]
      have h1 : eqEval rCur uL = some GoldilocksExt5.one := by
        unfold eqEval; simp [hrSz, huSz, h0]
      rw [h1] at heqEval; exact heqEval
    · simp only [beq_false_of_ne h0, Bool.false_eq_true, ↓reduceIte]; exact heqEval
  obtain ⟨_, f35, hf35, hr35⟩ := elim_loadE_abs (by rw [hst34]; ps_at h2b.hL3, 11) (gl_lt_order_of_le_65536 (by decide)) hr34
  obtain ⟨_, f36, hf36, hr36⟩ := elim_storeE_abs (by ps_at h2b.hL3, 12) (gl_lt_order_of_le_65536 (by decide)) hr35
  dsimp only at hr36
  obtain ⟨_, f37, hf37, hr37⟩ := elim_loadA0_abs (by ps_at h2b.hL3, 13) (gl_lt_order_of_le_65536 (by decide)) hr36
  dsimp only at hr37
  have hkeep34_28 : ∀ a, a ≠ H4MemLayout.raL0 → a ≠ H4MemLayout.arg0 → a ≠ H4MemLayout.arg1 →
      a ≠ H4MemLayout.arg2 → a ≠ H4MemLayout.ret0 → a ≠ H4MemLayout.subI0 →
      a ≠ H4MemLayout.subT0 → a ≠ H4MemLayout.subT1 → a ≠ H4MemLayout.subT2 →
      s34.mem a = s28.mem a := fun a h0 ha0 ha1 ha2 hr hi0 ht0 ht1 ht2 => by
    rw [hkept34 a ⟨hr, hi0, ht0, ht1, ht2⟩]; dsimp only; rw [mw_ne h0, mw_ne ha2, mw_ne ha1, mw_ne ha0]
  have hf34' : CoreFrame sp s34 := coreFrame_of_ge_bitrev hf28'
    (b2NextHOk_preserved hf28'.hnext (by dsimp only at hstep34; omega)
      (hkeep34_28 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)))
    (fun a ha => hkeep34_28 a (by omega) (by unfold H4MemLayout.raL0 H4MemLayout.arg0 at *; omega)
      (by unfold H4MemLayout.raL0 H4MemLayout.arg1 at *; omega) (by unfold H4MemLayout.raL0 H4MemLayout.arg2 at *; omega)
      (by unfold H4MemLayout.raL0 H4MemLayout.ret0 at *; omega) (by unfold H4MemLayout.raL0 H4MemLayout.subI0 at *; omega)
      (by unfold H4MemLayout.raL0 H4MemLayout.subT0 at *; omega) (by unfold H4MemLayout.raL0 H4MemLayout.subT1 at *; omega)
      (by unfold H4MemLayout.raL0 H4MemLayout.subT2 at *; omega))
    (fun a ha => hkeep34_28 a (by unfold H4MemLayout.bitrevT0 H4MemLayout.raL0 at *; omega)
      (by unfold H4MemLayout.bitrevT0 H4MemLayout.arg0 at *; omega) (by unfold H4MemLayout.bitrevT0 H4MemLayout.arg1 at *; omega)
      (by unfold H4MemLayout.bitrevT0 H4MemLayout.arg2 at *; omega) (by unfold H4MemLayout.bitrevT0 H4MemLayout.ret0 at *; omega)
      (by unfold H4MemLayout.bitrevT0 H4MemLayout.subI0 at *; omega) (by unfold H4MemLayout.bitrevT0 H4MemLayout.subT0 at *; omega)
      (by unfold H4MemLayout.bitrevT0 H4MemLayout.subT1 at *; omega) (by unfold H4MemLayout.bitrevT0 H4MemLayout.subT2 at *; omega))
  have hstep34_m : s34.mem H4MemLayout.gkrCurStep = GoldilocksExt5.embed (Goldilocks.ofNat spec.arity) := by
    rw [hkeep34_28 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hkeep28_20 _ (chUnchanged_580_599 (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by unfold H4MemLayout.gkrCurStep H4MemLayout.gkrCh; omega),
      hkept20 _ ⟨chUnchanged_580_599 (by decide) (by decide), by decide, by decide, by decide, by decide, by decide,
        by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
        by decide, by decide, by decide, by unfold H4MemLayout.gkrCurStep H4MemLayout.scCoeffs; omega,
        by unfold H4MemLayout.gkrCurStep H4MemLayout.gkrUL; omega⟩,
      hkept18 _ ⟨by decide, by decide, by decide, by decide, by decide⟩, hstep8_mem]
  have hlam34 : s34.mem H4MemLayout.lam = lamV := by
    rw [hkeep34_28 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hkeep28_20 _ (chUnchanged_488_572 (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by unfold H4MemLayout.lam H4MemLayout.gkrCh; omega),
      hkept20 _ ⟨chUnchanged_488_572 (by decide) (by decide), by decide, by decide, by decide, by decide, by decide,
        by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
        by decide, by decide, by decide, by unfold H4MemLayout.lam H4MemLayout.scCoeffs; omega,
        by unfold H4MemLayout.lam H4MemLayout.gkrUL; omega⟩, hlam18]
  have hcl34 : s34.mem H4MemLayout.claim = cl1 := by
    rw [hkeep34_28 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hkeep28_20 _ (chUnchanged_488_572 (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by unfold H4MemLayout.claim H4MemLayout.gkrCh; omega), hcl20]
  have hchV34 : MemHasExt5Array s34.mem H4MemLayout.gkrCh chVals := fun j hj => by
    rw [hkeep34_28 _ (by unfold H4MemLayout.gkrCh H4MemLayout.raL0; omega)
      (by unfold H4MemLayout.gkrCh H4MemLayout.arg0; omega) (by unfold H4MemLayout.gkrCh H4MemLayout.arg1; omega)
      (by unfold H4MemLayout.gkrCh H4MemLayout.arg2; omega) (by unfold H4MemLayout.gkrCh H4MemLayout.ret0; omega)
      (by unfold H4MemLayout.gkrCh H4MemLayout.subI0; omega) (by unfold H4MemLayout.gkrCh H4MemLayout.subT0; omega)
      (by unfold H4MemLayout.gkrCh H4MemLayout.subT1; omega) (by unfold H4MemLayout.gkrCh H4MemLayout.subT2; omega),
      hkept28 _ ⟨chUnchanged_ge_616 (by unfold H4MemLayout.gkrCh; omega),
        by unfold H4MemLayout.gkrCh H4MemLayout.arg0; omega, by unfold H4MemLayout.gkrCh H4MemLayout.arg1; omega,
        by unfold H4MemLayout.gkrCh H4MemLayout.raL2; omega, by unfold H4MemLayout.gkrCh H4MemLayout.subI0; omega,
        by unfold H4MemLayout.gkrCh H4MemLayout.subI2; omega, by unfold H4MemLayout.gkrCh H4MemLayout.subT0; omega,
        by unfold H4MemLayout.gkrCh H4MemLayout.subT1; omega, by unfold H4MemLayout.gkrCh H4MemLayout.subT2; omega,
        by unfold H4MemLayout.gkrCh H4MemLayout.tmpSt; omega⟩]
    dsimp only; rw [mw_ne (by unfold H4MemLayout.gkrCh H4MemLayout.raL0; omega),
      mw_ne (by unfold H4MemLayout.gkrCh H4MemLayout.arg2; omega),
      mw_ne (by unfold H4MemLayout.gkrCh H4MemLayout.arg1; omega),
      mw_ne (by unfold H4MemLayout.gkrCh H4MemLayout.arg0; omega), hchVMem j hj]
  have hroot34 : MemHasDigestW8 s34.mem H4MemLayout.hopRoot0W root0 := fun j hj => by
    have hne : ∀ m, m < H4MemLayout.hopRoot0W ∨ H4MemLayout.hopRoot0W + 8 ≤ m → H4MemLayout.hopRoot0W + j ≠ m :=
      fun m hm => by clear * - hj hm; omega
    have hnc : ¬(H4MemLayout.gkrCh ≤ H4MemLayout.hopRoot0W + j ∧ H4MemLayout.hopRoot0W + j < H4MemLayout.gkrCh + 8) := by
      clear * - hj; unfold H4MemLayout.hopRoot0W H4MemLayout.gkrCh; omega
    have hns : ¬(H4MemLayout.scCoeffs ≤ H4MemLayout.hopRoot0W + j ∧ H4MemLayout.hopRoot0W + j < H4MemLayout.scCoeffs + 6) := by
      clear * - hj; unfold H4MemLayout.hopRoot0W H4MemLayout.scCoeffs; omega
    have hnu : ¬(H4MemLayout.gkrUL ≤ H4MemLayout.hopRoot0W + j ∧ H4MemLayout.hopRoot0W + j < H4MemLayout.gkrUL + 32) := by
      clear * - hj; unfold H4MemLayout.hopRoot0W H4MemLayout.gkrUL; omega
    rw [hkeep34_28 _ (hne _ (by decide)) (hne _ (by decide)) (hne _ (by decide)) (hne _ (by decide))
        (hne _ (by decide)) (hne _ (by decide)) (hne _ (by decide)) (hne _ (by decide)) (hne _ (by decide)),
      hkeep28_20 _ (chUnchanged_hopRoot0W hj) (hne _ (by decide)) (hne _ (by decide)) (hne _ (by decide))
        (hne _ (by decide)) (hne _ (by decide)) (hne _ (by decide)) (hne _ (by decide)) (hne _ (by decide))
        (hne _ (by decide)) (hne _ (by decide)) (hne _ (by decide)) (hne _ (by decide)) (hne _ (by decide)) hnc,
      hkept20 _ ⟨chUnchanged_hopRoot0W hj, hne _ (by decide), hne _ (by decide), hne _ (by decide),
        hne _ (by decide), hne _ (by decide), hne _ (by decide), hne _ (by decide), hne _ (by decide),
        hne _ (by decide), hne _ (by decide), hne _ (by decide), hne _ (by decide), hne _ (by decide),
        hne _ (by decide), hne _ (by decide), hne _ (by decide), hne _ (by decide), hne _ (by decide), hns, hnu⟩,
      hkept18 _ ⟨hne _ (by decide), hne _ (by decide), hne _ (by decide), hne _ (by decide), hne _ (by decide)⟩,
      hkeep8 _ (chUnchanged_hopRoot0W hj) (hne _ (by decide)) (hne _ (by decide)) (hne _ (by decide))
        (hne _ (by decide)) (hne _ (by decide)) (hne _ (by decide)) (hne _ (by decide)) (hne _ (by decide))
        (hne _ (by decide)) (hne _ (by decide)) (hne _ (by decide)) (hne _ (by decide)), hroot j hj]
  have hcur34 : (s34.mem H4MemLayout.gkrCur).c0 = Goldilocks.ofNat k := by
    rw [hkeep34_28 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hkeep28_20 _ (chUnchanged_580_599 (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide),
      hkept20 _ ⟨chUnchanged_580_599 (by decide) (by decide), by decide, by decide, by decide, by decide, by decide,
        by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
        by decide, by decide, by decide, by decide, by decide⟩,
      hkept18 _ ⟨by decide, by decide, by decide, by decide, by decide⟩,
      hkeep8 _ (chUnchanged_580_599 (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hgkrCur]
  obtain ⟨s37, hs37, hr37⟩ : ∃ s37, s37 = _ ∧ runWhirVerFsmFuel table pubIo memSize tape f37 s37 = some true := ⟨_, rfl, hr37⟩
  have hkp37 : MemKept s.mem s37.mem (fun a => 3468 ≤ a) := fun a ha => by
    have hne : ∀ m < 1000, a ≠ m := fun m hm => by clear * - ha hm; omega
    have hge616 : 616 ≤ a := by clear * - ha; omega
    have hngkrCh : ¬(H4MemLayout.gkrCh ≤ a ∧ a < H4MemLayout.gkrCh + 8) := by
      clear * - ha; unfold H4MemLayout.gkrCh; omega
    have hngkrUL : ¬(H4MemLayout.gkrUL ≤ a ∧ a < H4MemLayout.gkrUL + 32) := by
      clear * - ha; unfold H4MemLayout.gkrUL; omega
    have hnsc : ¬(H4MemLayout.scCoeffs ≤ a ∧ a < H4MemLayout.scCoeffs + 6) := by
      clear * - ha; unfold H4MemLayout.scCoeffs; omega
    rw [hs37]; dsimp only; rw [mw_ne (hne _ (by decide)),
      hkeep34_28 a (hne _ (by decide)) (hne _ (by decide)) (hne _ (by decide)) (hne _ (by decide))
        (hne _ (by decide)) (hne _ (by decide)) (hne _ (by decide)) (hne _ (by decide)) (hne _ (by decide)),
      hkeep28_20 a (chUnchanged_ge_616 hge616) (hne _ (by decide)) (hne _ (by decide)) (hne _ (by decide))
        (hne _ (by decide)) (hne _ (by decide)) (hne _ (by decide)) (hne _ (by decide)) (hne _ (by decide))
        (hne _ (by decide)) (hne _ (by decide)) (hne _ (by decide)) (hne _ (by decide)) (hne _ (by decide))
        hngkrCh,
      hkept20 a ⟨chUnchanged_ge_616 hge616, hne _ (by decide), hne _ (by decide), hne _ (by decide),
        hne _ (by decide), hne _ (by decide), hne _ (by decide), hne _ (by decide), hne _ (by decide),
        hne _ (by decide), hne _ (by decide), hne _ (by decide), hne _ (by decide), hne _ (by decide),
        hne _ (by decide), hne _ (by decide), hne _ (by decide), hne _ (by decide), hne _ (by decide),
        hnsc, hngkrUL⟩,
      hkept18 a ⟨hne _ (by decide), hne _ (by decide), hne _ (by decide), hne _ (by decide), hne _ (by decide)⟩,
      hkeep8 a (chUnchanged_ge_616 hge616) (hne _ (by decide)) (hne _ (by decide)) (hne _ (by decide))
        (hne _ (by decide)) (hne _ (by decide)) (hne _ (by decide)) (hne _ (by decide)) (hne _ (by decide))
        (hne _ (by decide)) (hne _ (by decide)) (hne _ (by decide)) (hne _ (by decide))]
  refine ⟨scBs, ch1, ch2, lamV, cl1, eqV, uL, chVals, f37, s37, huSz, hchVSz,
    by clear * - hf1 hf2 hf3 hf4 hf5 hf6 hf7 hf8 hf9 hf10 hf11 hf12 hf13 hf14 hf18 hf20 hf22 hf23 hf24 hf25 hf26 hf27 hf28 hf29 hf30 hf31 hf32 hf33 hf34 hf35 hf36 hf37; omega,
    by rw [hs37]; clear * - hstep8 hstep18 hstep20 hstep22 hstep28 hstep34; dsimp only at *; omega,
    by rw [hs37], hsampLam, hforSc, heqBranch,
    (by rw [hs37]; dsimp only; rw [mw_ne (by decide), hstep34_m]; rfl),
    coreFrame_of_ge_bitrev hf34'
      (b2NextHOk_preserved hf34'.hnext (by rw [hs37]; dsimp only; omega) (by rw [hs37]; dsimp only; rw [mw_ne (by decide)]))
      (fun a ha => by rw [hs37]; dsimp only; rw [mw_ne (by clear * - ha; unfold H4MemLayout.raL0 H4MemLayout.t0 at *; omega)])
      (fun a ha => by rw [hs37]; dsimp only; rw [mw_ne (by clear * - ha; unfold H4MemLayout.bitrevT0 H4MemLayout.t0 at *; omega)]),
    chMemInv_mem_congr_core hch28 (by rw [hs37]; clear * - hstep34; dsimp only at hstep34 ⊢; omega) (fun a ha => by
      have hcb := chCoreAddr_bounds ha
      have hne : ∀ m, (m < 388 ∨ 420 ≤ m) ∧ m ≠ 573 → a ≠ m := fun m hm => by clear * - hcb hm; omega
      rw [hs37]; dsimp only
      rw [mw_ne (hne _ (by decide)),
        hkeep34_28 a (hne _ (by decide)) (hne _ (by decide)) (hne _ (by decide)) (hne _ (by decide))
          (hne _ (by decide)) (hne _ (by decide)) (hne _ (by decide)) (hne _ (by decide)) (hne _ (by decide))]),
    (fun j hj => by rw [hs37]; dsimp only; rw [mw_ne (by clear * - hj; unfold H4MemLayout.gkrCh H4MemLayout.t0; omega), hchV34 j hj]),
    (by rw [hs37]; dsimp only; rw [mw_ne (by decide), hlam34]),
    (by rw [hs37]; dsimp only; rw [mw_eq, hret34]),
    (by rw [hs37]; dsimp only; rw [mw_ne (by decide), hcl34]),
    (by rw [hs37]; dsimp only; rw [mw_ne (by decide), hkeep34_28 _ (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide), hl28]),
    (by rw [hs37]; dsimp only; rw [mw_ne (by decide), hstep34_m]),
    (fun j hj => by
      have hne : ∀ m < H4MemLayout.gkrUL, H4MemLayout.gkrUL + j ≠ m := fun m hm => by clear * - hm; omega
      rw [hs37]; dsimp only; rw [mw_ne (hne _ (by decide)),
        hkeep34_28 _ (hne _ (by decide)) (hne _ (by decide)) (hne _ (by decide)) (hne _ (by decide))
          (hne _ (by decide)) (hne _ (by decide)) (hne _ (by decide)) (hne _ (by decide)) (hne _ (by decide)),
        huMem28 j hj]),
    (fun j hj => by rw [hs37]; dsimp only; rw [mw_ne (by clear * - hj; unfold H4MemLayout.hopRoot0W H4MemLayout.t0; omega), hroot34 j hj]),
    (by rw [hs37]; dsimp only; rw [mw_ne (by decide), hcur34]),
    hkp37,
    hr37⟩

/-- Single GKR layer `k < sp.gkrLen` (`b + 0` with `gkrCur = k` → `b + 0` with `gkrCur = k + 1`),
matching one iteration of the `for spec in layers` loop of `verifyGkrLogupTransparentWith`. -/
private theorem phase2b_layerStep {sp : ScheduleParams} {pcs : SubPc} {k fuel : Nat}
    {spec : GkrLayerSpec} {ch0 : V7Challenger} {pend0 : ChPend}
    {rCur : Array GoldilocksExt5} {vNum0 vDen0 : GoldilocksExt5}
    {root0 : Digest64} {s : FsmState}
    (hs : ScheduleSlices table sp pcs)
    (h2b : Phase2bSlices table sp pcs)
    (hpcs : pcs = SubPc.ofOffset sp.off)
    (hmIn : 5 ≤ sp.p.logNumRows ∧ sp.p.logNumRows ≤ 28)
    (hk : k < sp.gkrLen)
    (hspec : (gkrLayerSchedule (sp.p.logNumRows + 2))[k]? = some spec)
    (hrSz : rCur.size = spec.bitDepth)
    (hst : s.st = pcs.phase2b)
    (hf : CoreFrame sp s)
    (hch : ChMemInv ch0 pend0 s)
    (hroot : MemHasDigestW8 s.mem H4MemLayout.hopRoot0W root0)
    (hgkrCur : (s.mem H4MemLayout.gkrCur).c0 = Goldilocks.ofNat k)
    (hvNum : s.mem H4MemLayout.vNum = vNum0)
    (hvDen : s.mem H4MemLayout.vDen = vDen0)
    (hrMem : MemHasExt5Array s.mem H4MemLayout.gkrRCur rCur)
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true) :
    ∃ (layerBs : ByteArray) (chF : V7Challenger) (rNext : Array GoldilocksExt5)
      (vNum1 vDen1 : GoldilocksExt5) (f' : Nat) (s' : FsmState),
      rNext.size = spec.bitDepth + spec.arity ∧ f' < fuel ∧ s.step < s'.step ∧ s'.st = pcs.phase2b ∧
      (ChStuckOnTape tape ∨
        ∀ (cur : TwoCursor) (rest : ByteArray),
          HasFrontPrefix cur (layerBs ++ rest) →
          (do
            let (t1, lam) ← sampleChallengeExt5With blake2bWhirOracle (pend0.apply ch0)
            let (c1, t2, claim1, uL) ← forIn (m := Option) [0:spec.bitDepth]
              (cur, t1, vNum0.add (lam.mul vDen0), Array.mkEmpty spec.bitDepth)
              (fun _ st => do
                let (c', t', α, nextClaim) ← recvSumcheckPolyWith blake2bWhirOracle spec.deg st.2.2.1 st.1 st.2.1
                pure (.yield (c', t', nextClaim, st.2.2.2.push α)))
            let eqV ← if spec.bitDepth == 0 then some GoldilocksExt5.one else eqEval rCur uL
            if spec.arity == 1 then do
              let (c2, quad) ← forIn (m := Option) [0:4] (c1, Array.mkEmpty 4)
                (fun _ st => do let (c', v) ← st.1.readFrontExt5; pure (.yield (c', st.2.push v)))
              let t3 := observeExt5SliceWith blake2bWhirOracle t2 quad
              let (n0, n1, d0, d1) := (quad[0]!, quad[1]!, quad[2]!, quad[3]!)
              if eqV.mul (gate2Ary n0 n1 d0 d1 lam) != claim1 then failure
              let (t4, b0) ← sampleChallengeExt5With blake2bWhirOracle t3
              pure (ForInStep.yield (c2, t4, #[b0] ++ uL, foldPair b0 n0 n1, foldPair b0 d0 d1))
            else do
              let (c2, oct) ← forIn (m := Option) [0:8] (c1, Array.mkEmpty 8)
                (fun _ st => do let (c', v) ← st.1.readFrontExt5; pure (.yield (c', st.2.push v)))
              let t3 := observeExt5SliceWith blake2bWhirOracle t2 oct
              let (n0, n1, n2, n3) := (oct[0]!, oct[1]!, oct[2]!, oct[3]!)
              let (d0, d1, d2, d3) := (oct[4]!, oct[5]!, oct[6]!, oct[7]!)
              if eqV.mul (gate4Ary n0 n1 n2 n3 d0 d1 d2 d3 lam) != claim1 then failure
              let (t4, b0) ← sampleChallengeExt5With blake2bWhirOracle t3
              let (t5, b1) ← sampleChallengeExt5With blake2bWhirOracle t4
              pure (ForInStep.yield (c2, t5, #[b0, b1] ++ uL, foldQuad n0 n1 n2 n3 b0 b1, foldQuad d0 d1 d2 d3 b0 b1))) =
            some (ForInStep.yield ({ cur with front := cur.front + layerBs.size }, chF, rNext, vNum1, vDen1)) ∧
          HasFrontPrefix { cur with front := cur.front + layerBs.size } rest) ∧
      ChMemInv chF .empty s' ∧ CoreFrame sp s' ∧
      MemHasDigestW8 s'.mem H4MemLayout.hopRoot0W root0 ∧
      (s'.mem H4MemLayout.gkrCur).c0 = Goldilocks.ofNat (k + 1) ∧
      s'.mem H4MemLayout.vNum = vNum1 ∧ s'.mem H4MemLayout.vDen = vDen1 ∧
      MemHasExt5Array s'.mem H4MemLayout.gkrRCur rNext ∧
      MemKept s.mem s'.mem (fun a => 3468 ≤ a) ∧
      runWhirVerFsmFuel table pubIo memSize tape f' s' = some true := by
  have hbLt : pcs.phase2b + 177 < Goldilocks.order := by
    subst hpcs; unfold SubPc.ofOffset ScheduleParams.off; cases sp.isBridged <;> decide
  have hgkrSpec := gkrLayerSchedule_spec (lGkr := sp.p.logNumRows + 2) (by omega)
  have hgkrSz : (gkrLayerSchedule (sp.p.logNumRows + 2)).size = sp.gkrLen := rfl
  have hspecEq : (gkrLayerSchedule (sp.p.logNumRows + 2))[k]'(by omega) = spec := by
    rw [Array.getElem?_eq_getElem (by omega)] at hspec; exact Option.some.inj hspec
  have hspecProp := hgkrSpec.2.2.2.1 k (by omega)
  rw [hspecEq] at hspecProp
  have hdepthLe : spec.bitDepth + spec.arity ≤ 30 := by
    have hmono : ∀ i (hi : i < (gkrLayerSchedule (sp.p.logNumRows + 2)).size),
        ((gkrLayerSchedule (sp.p.logNumRows + 2))[i]'hi).bitDepth +
        ((gkrLayerSchedule (sp.p.logNumRows + 2))[i]'hi).arity ≤ sp.p.logNumRows + 2 := by
      intro i hi
      induction hrem : (gkrLayerSchedule (sp.p.logNumRows + 2)).size - 1 - i generalizing i with
      | zero =>
        have hiLast : i = (gkrLayerSchedule (sp.p.logNumRows + 2)).size - 1 := by omega
        subst hiLast; omega
      | succ r' ihr =>
        have hnxt := hgkrSpec.2.2.2.2.1 i (by omega)
        have hle := ihr (i + 1) (by omega) (by omega)
        omega
    have := hmono k (by omega); rw [hspecEq] at this; omega
  obtain ⟨scBs, ch1, ch2, lamV, cl1, eqV, uL, chVals, f37, s37, huSz, hchVSz, hf37, hstep37, hst37,
    hsampLam, hforSc, heqBranch, ha0_37, hf37', hch37, hchV37, hlam37, ht0_37, hcl37, hl37, hstep37_m,
    huMem37, hroot37, hcur37, hkp37, hr37⟩ :=
    phase2b_layerPrefix hs h2b hpcs hmIn hk hspec hrSz hst hf hch hroot hgkrCur hvNum hvDen hrMem hrun
  -- Dispatch on `spec.arity = 1` (binary gate) vs `spec.arity = 2` (4-ary gate), landing at `b + 117`,
  -- then finish with `phase2b_cpLoop` (`b + 117 -> b + 161`) and `iIncMemTo gkrCur b` (`b + 161 -> b`):
  rcases hspecProp with ⟨ha1, _, _, _⟩ | ⟨ha2, _⟩
  · -- Binary layer (`spec.arity = 1`, `cnt = 4`):
    have hcnt4 : chVals.size = 4 := by simpa [ha1] using hchVSz
    obtain ⟨f38, hf38, hr38⟩ := elim_brEq_taken (by rw [hst37]; ps_at h2b.hL3, 14) (by omega)
      (by rw [ha0_37, ha1]) hr37
    obtain ⟨s38, hs38, hr38⟩ : ∃ s38, s38 = _ ∧ runWhirVerFsmFuel table pubIo memSize tape f38 s38 = some true := ⟨_, rfl, hr38⟩
    obtain ⟨hgateEq, chF, b0, f39, s39, hf39, hstep39, hst39, hsampB0, ht1_39, hvNum39, hvDen39, hch39, hf39', hkept39, hr39⟩ :=
      phase2b_gate2Ary (lamV := lamV) (eqV := eqV) (clV := cl1) hs h2b hpcs hcnt4 (by rw [hs38])
        (coreFrame_of_step hf37' (by rw [hs38]; dsimp only; omega) (by rw [hs38]))
        (chMemInv_mem_congr_core hch37 (by rw [hs38]; dsimp only; omega) (fun _ _ => by rw [hs38]))
        (by rw [hs38]; exact hchV37) (by rw [hs38]; exact hlam37)
        (by rw [hs38]; exact ht0_37) (by rw [hs38]; exact hcl37) hr38
    obtain ⟨f40, s40, hf40, hstep40, hst40, hrNext40, hkept40, hr40⟩ :=
      phase2b_cpLoop (l := spec.bitDepth) (step := 1) (uL := uL) (b0 := b0) (b1 := s39.mem H4MemLayout.t2)
        h2b hpcs (Or.inl rfl) (by omega) huSz hst39
        (by rw [hkept39 _ ⟨chUnchanged_580_599 (by decide) (by decide), by decide, by decide, by decide,
              by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩, hs38, hl37])
        (by rw [hkept39 _ ⟨chUnchanged_580_599 (by decide) (by decide), by decide, by decide, by decide,
              by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩,
              hs38, hstep37_m, ha1]; rfl)
        ht1_39 rfl
        (fun j hj => by
          rw [hkept39 _ ⟨chUnchanged_ge_616 (by unfold H4MemLayout.gkrUL; omega),
            by unfold H4MemLayout.gkrUL H4MemLayout.raL0; omega, by unfold H4MemLayout.gkrUL H4MemLayout.raL1; omega,
            by unfold H4MemLayout.gkrUL H4MemLayout.raL2; omega, by unfold H4MemLayout.gkrUL H4MemLayout.ret0; omega,
            by unfold H4MemLayout.gkrUL H4MemLayout.tmpSt; omega, by unfold H4MemLayout.gkrUL H4MemLayout.vNum; omega,
            by unfold H4MemLayout.gkrUL H4MemLayout.vDen; omega, by unfold H4MemLayout.gkrUL H4MemLayout.t1; omega,
            by unfold H4MemLayout.gkrUL H4MemLayout.subI0; omega, by unfold H4MemLayout.gkrUL H4MemLayout.subI2; omega,
            by unfold H4MemLayout.gkrUL H4MemLayout.subT0; omega, by unfold H4MemLayout.gkrUL H4MemLayout.subT1; omega,
            by unfold H4MemLayout.gkrUL H4MemLayout.subT2; omega⟩, hs38, huMem37 j hj]) hr39
    simp only [beq_self_eq_true, ↓reduceIte] at hrNext40
    obtain ⟨_, f41, hf41, hr41⟩ := elim_incMem (by rw [hst40]; ps_at h2b.hI2, 0)
      (by rw [hst40]; ps_at h2b.hI2, 1) (gl_lt_order_of_le_65536 (by decide)) hr40
    obtain ⟨s41, hs41, hr41⟩ : ∃ s41, s41 = _ ∧ runWhirVerFsmFuel table pubIo memSize tape f41 s41 = some true := ⟨_, rfl, hr41⟩
    have hcur40 : (s40.mem H4MemLayout.gkrCur).c0 = Goldilocks.ofNat k := by
      rw [hkept40 _ ⟨by decide, by unfold H4MemLayout.gkrCur H4MemLayout.gkrRCur; omega⟩,
        hkept39 _ ⟨chUnchanged_580_599 (by decide) (by decide), by decide, by decide, by decide,
          by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩, hs38, hcur37]
    refine ⟨scBs ++ pushExt5Slice chVals, chF, #[b0] ++ uL,
      foldPair b0 chVals[0]! chVals[1]!, foldPair b0 chVals[2]! chVals[3]!, f41, s41,
      by simp [huSz, ha1]; omega,
      by clear * - hf37 hf38 hf39 hf40 hf41; omega,
      by rw [hs41]; clear * - hs38 hstep37 hstep39 hstep40; subst hs38; dsimp only at *; omega,
      by rw [hs41], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hr41⟩
    · rcases hsampLam with hsl | hst
      · rcases hforSc with hst | hfsc
        · exact Or.inl hst
        · rcases hsampB0 with hst | hsb0
          · exact Or.inl hst
          · right; intro cur rest hfr
            rw [ByteArray.append_assoc] at hfr
            obtain ⟨hfor1, hfr1⟩ := hfsc cur (pushExt5Slice chVals ++ rest) hfr
            obtain ⟨hfor2, hfr2⟩ := forIn_range_readFrontExt5 chVals hcnt4 _ rest (Array.mkEmpty 4) hfr1
            have hbe : (eqV.mul (gate2Ary chVals[0]! chVals[1]! chVals[2]! chVals[3]! lamV) != cl1) = false := by
              rw [hgateEq]; exact bne_self_eq_false _
            dsimp only
            rw [hsl, option_bind_some]; dsimp only
            rw [hfor1, option_bind_some]; dsimp only
            have htail2 : (do
                if (spec.arity == 1) = true then do
                  let __x ← forIn (m := Option) [0:4]
                    ({ cur with front := cur.front + scBs.size }, Array.mkEmpty 4)
                    (fun _ st => do let (c', v) ← st.1.readFrontExt5; pure (ForInStep.yield (c', st.2.push v)))
                  let t3 := observeExt5SliceWith blake2bWhirOracle ch2 __x.2
                  if (eqV.mul (gate2Ary __x.2[0]! __x.2[1]! __x.2[2]! __x.2[3]! lamV) != cl1) = true then failure
                  let (t4, b0) ← sampleChallengeExt5With blake2bWhirOracle t3
                  pure (ForInStep.yield (__x.1, t4, #[b0] ++ uL, foldPair b0 __x.2[0]! __x.2[1]!, foldPair b0 __x.2[2]! __x.2[3]!))
                else do
                  let __x ← forIn (m := Option) [0:8]
                    ({ cur with front := cur.front + scBs.size }, Array.mkEmpty 8)
                    (fun _ st => do let (c', v) ← st.1.readFrontExt5; pure (ForInStep.yield (c', st.2.push v)))
                  let t3 := observeExt5SliceWith blake2bWhirOracle ch2 __x.2
                  if (eqV.mul (gate4Ary __x.2[0]! __x.2[1]! __x.2[2]! __x.2[3]! __x.2[4]! __x.2[5]! __x.2[6]! __x.2[7]! lamV) != cl1) = true then failure
                  let (t4, b0) ← sampleChallengeExt5With blake2bWhirOracle t3
                  let (t5, b1) ← sampleChallengeExt5With blake2bWhirOracle t4
                  pure (ForInStep.yield (__x.1, t5, #[b0, b1] ++ uL, foldQuad __x.2[0]! __x.2[1]! __x.2[2]! __x.2[3]! b0 b1, foldQuad __x.2[4]! __x.2[5]! __x.2[6]! __x.2[7]! b0 b1))) =
                some (ForInStep.yield ({ cur with front := cur.front + (scBs ++ pushExt5Slice chVals).size }, chF,
                  #[b0] ++ uL, foldPair b0 chVals[0]! chVals[1]!, foldPair b0 chVals[2]! chVals[3]!)) := by
              rw [ha1]; simp only [beq_self_eq_true, ↓reduceIte]
              rw [Array.mkEmpty_eq] at hfor2 ⊢; rw [Array.empty_append] at hfor2
              rw [hfor2, option_bind_some]; dsimp only
              simp only [hbe, Bool.false_eq_true, ↓reduceIte]
              rw [hsb0, option_bind_some]; dsimp only
              rw [ByteArray.size_append, pushExt5Slice_size, hcnt4, ← Nat.add_assoc]; rfl
            rw [ByteArray.size_append, pushExt5Slice_size, hcnt4, ← Nat.add_assoc] at htail2 ⊢
            cases h0 : (spec.bitDepth == 0)
            · simp only [h0, Bool.false_eq_true, ↓reduceIte] at heqBranch ⊢
              rw [heqBranch, option_bind_some]
              exact ⟨htail2, hfr2⟩
            · simp only [h0, ↓reduceIte] at heqBranch ⊢
              rw [option_bind_some, Option.some.inj heqBranch]
              exact ⟨htail2, hfr2⟩
      · exact Or.inl hst
    · exact chMemInv_mem_congr_core hch39 (by rw [hs41]; dsimp only; omega) (fun a ha => by
        have hcb := chCoreAddr_bounds ha; rw [hs41]; dsimp only
        rw [mw_ne (by unfold H4MemLayout.gkrCur; omega),
          hkept40 a ⟨by unfold H4MemLayout.i0; omega, by unfold H4MemLayout.gkrRCur; omega⟩])
    · exact coreFrame_of_ge_bitrev hf39'
        (b2NextHOk_preserved hf39'.hnext (by rw [hs41]; dsimp only; omega)
          (by rw [hs41]; dsimp only; rw [mw_ne (by decide), hkept40 _ ⟨by decide, by unfold H4MemLayout.b2NextH H4MemLayout.gkrRCur; omega⟩]))
        (fun a ha => by rw [hs41]; dsimp only; rw [mw_ne (by unfold H4MemLayout.raL0 H4MemLayout.gkrCur at *; omega),
          hkept40 a ⟨by unfold H4MemLayout.raL0 H4MemLayout.i0 at *; omega, by unfold H4MemLayout.raL0 H4MemLayout.gkrRCur at *; omega⟩])
        (fun a ha => by rw [hs41]; dsimp only; rw [mw_ne (by unfold H4MemLayout.bitrevT0 H4MemLayout.gkrCur at *; omega),
          hkept40 a ⟨by unfold H4MemLayout.bitrevT0 H4MemLayout.i0 at *; omega, by unfold H4MemLayout.bitrevT0 H4MemLayout.gkrRCur at *; omega⟩])
    · intro j hj; rw [hs41]; dsimp only
      rw [mw_ne (by unfold H4MemLayout.hopRoot0W H4MemLayout.gkrCur; omega),
        hkept40 _ ⟨by unfold H4MemLayout.hopRoot0W H4MemLayout.i0; omega, by unfold H4MemLayout.hopRoot0W H4MemLayout.gkrRCur; omega⟩,
        hkept39 _ ⟨chUnchanged_hopRoot0W hj, by unfold H4MemLayout.hopRoot0W H4MemLayout.raL0; omega,
          by unfold H4MemLayout.hopRoot0W H4MemLayout.raL1; omega, by unfold H4MemLayout.hopRoot0W H4MemLayout.raL2; omega,
          by unfold H4MemLayout.hopRoot0W H4MemLayout.ret0; omega, by unfold H4MemLayout.hopRoot0W H4MemLayout.tmpSt; omega,
          by unfold H4MemLayout.hopRoot0W H4MemLayout.vNum; omega, by unfold H4MemLayout.hopRoot0W H4MemLayout.vDen; omega,
          by unfold H4MemLayout.hopRoot0W H4MemLayout.t1; omega, by unfold H4MemLayout.hopRoot0W H4MemLayout.subI0; omega,
          by unfold H4MemLayout.hopRoot0W H4MemLayout.subI2; omega, by unfold H4MemLayout.hopRoot0W H4MemLayout.subT0; omega,
          by unfold H4MemLayout.hopRoot0W H4MemLayout.subT1; omega, by unfold H4MemLayout.hopRoot0W H4MemLayout.subT2; omega⟩,
        hs38, hroot37 j hj]
    · rw [hs41]; dsimp only; rw [mw_eq, hcur40]; dsimp only [GoldilocksExt5.embed]
      rw [show Goldilocks.one = Goldilocks.ofNat 1 from rfl, gl_ofNat_add]
    · rw [hs41]; dsimp only; rw [mw_ne (by decide), hkept40 _ ⟨by decide, by unfold H4MemLayout.vNum H4MemLayout.gkrRCur; omega⟩, hvNum39]
    · rw [hs41]; dsimp only; rw [mw_ne (by decide), hkept40 _ ⟨by decide, by unfold H4MemLayout.vDen H4MemLayout.gkrRCur; omega⟩, hvDen39]
    · intro j hj; rw [hs41]; dsimp only; rw [mw_ne (by unfold H4MemLayout.gkrRCur H4MemLayout.gkrCur; omega), hrNext40 j hj]
    · intro a ha; rw [hs41]; dsimp only
      rw [mw_ne (by unfold H4MemLayout.gkrCur; omega),
        hkept40 a ⟨by unfold H4MemLayout.i0; omega, by unfold H4MemLayout.gkrRCur; omega⟩,
        hkept39 a ⟨chUnchanged_ge_616 (by omega), by unfold H4MemLayout.raL0; omega,
          by unfold H4MemLayout.raL1; omega, by unfold H4MemLayout.raL2; omega,
          by unfold H4MemLayout.ret0; omega, by unfold H4MemLayout.tmpSt; omega,
          by unfold H4MemLayout.vNum; omega, by unfold H4MemLayout.vDen; omega,
          by unfold H4MemLayout.t1; omega, by unfold H4MemLayout.subI0; omega,
          by unfold H4MemLayout.subI2; omega, by unfold H4MemLayout.subT0; omega,
          by unfold H4MemLayout.subT1; omega, by unfold H4MemLayout.subT2; omega⟩,
        hs38, hkp37 a ha]
  · -- `4`-ary layer (`spec.arity = 2`, `cnt = 8`):
    have hcnt8 : chVals.size = 8 := by simpa [ha2] using hchVSz
    obtain ⟨f38, hf38, hr38⟩ := elim_brEq_notTaken (by rw [hst37]; ps_at h2b.hL3, 14) (by omega)
      (by rw [ha0_37, ha2]; exact gl_ofNat_ne_of_ne (by decide) (by decide) (by decide)) hr37
    obtain ⟨s38, hs38, hr38⟩ : ∃ s38, s38 = _ ∧ runWhirVerFsmFuel table pubIo memSize tape f38 s38 = some true := ⟨_, rfl, hr38⟩
    obtain ⟨hgateEq, chMid, chF, b0, b1, f39, s39, hf39, hstep39, hst39, hsampB, ht1_39, ht2_39, hvNum39, hvDen39, hch39, hf39', hkept39, hr39⟩ :=
      phase2b_gate4Ary (lamV := lamV) (eqV := eqV) (clV := cl1) hs h2b hpcs hcnt8 (by rw [hs38])
        (coreFrame_of_step hf37' (by rw [hs38]; dsimp only; omega) (by rw [hs38]))
        (chMemInv_mem_congr_core hch37 (by rw [hs38]; dsimp only; omega) (fun _ _ => by rw [hs38]))
        (by rw [hs38]; exact hchV37) (by rw [hs38]; exact hlam37)
        (by rw [hs38]; exact ht0_37) (by rw [hs38]; exact hcl37) hr38
    obtain ⟨f40, s40, hf40, hstep40, hst40, hrNext40, hkept40, hr40⟩ :=
      phase2b_cpLoop (l := spec.bitDepth) (step := 2) (uL := uL) (b0 := b0) (b1 := b1)
        h2b hpcs (Or.inr rfl) (by omega) huSz hst39
        (by rw [hkept39 _ ⟨chUnchanged_580_599 (by decide) (by decide), by decide, by decide, by decide,
              by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
              by decide, by decide, by decide, by decide, by decide, by decide⟩, hs38, hl37])
        (by rw [hkept39 _ ⟨chUnchanged_580_599 (by decide) (by decide), by decide, by decide, by decide,
              by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
              by decide, by decide, by decide, by decide, by decide, by decide⟩, hs38, hstep37_m, ha2]; rfl)
        ht1_39 ht2_39
        (fun j hj => by
          rw [hkept39 _ ⟨chUnchanged_ge_616 (by unfold H4MemLayout.gkrUL; omega),
            by unfold H4MemLayout.gkrUL H4MemLayout.raL0; omega, by unfold H4MemLayout.gkrUL H4MemLayout.raL1; omega,
            by unfold H4MemLayout.gkrUL H4MemLayout.raL2; omega, by unfold H4MemLayout.gkrUL H4MemLayout.ret0; omega,
            by unfold H4MemLayout.gkrUL H4MemLayout.tmpSt; omega, by unfold H4MemLayout.gkrUL H4MemLayout.vNum; omega,
            by unfold H4MemLayout.gkrUL H4MemLayout.vDen; omega, by unfold H4MemLayout.gkrUL H4MemLayout.t1; omega,
            by unfold H4MemLayout.gkrUL H4MemLayout.t2; omega, by unfold H4MemLayout.gkrUL H4MemLayout.t3; omega,
            by unfold H4MemLayout.gkrUL H4MemLayout.t4; omega, by unfold H4MemLayout.gkrUL H4MemLayout.t5; omega,
            by unfold H4MemLayout.gkrUL H4MemLayout.subI0; omega, by unfold H4MemLayout.gkrUL H4MemLayout.subI2; omega,
            by unfold H4MemLayout.gkrUL H4MemLayout.subT0; omega, by unfold H4MemLayout.gkrUL H4MemLayout.subT1; omega,
            by unfold H4MemLayout.gkrUL H4MemLayout.subT2; omega⟩, hs38, huMem37 j hj]) hr39
    simp only [show ((2 : Nat) == 1) = false from rfl, Bool.false_eq_true, ↓reduceIte] at hrNext40
    obtain ⟨_, f41, hf41, hr41⟩ := elim_incMem (by rw [hst40]; ps_at h2b.hI2, 0)
      (by rw [hst40]; ps_at h2b.hI2, 1) (gl_lt_order_of_le_65536 (by decide)) hr40
    obtain ⟨s41, hs41, hr41⟩ : ∃ s41, s41 = _ ∧ runWhirVerFsmFuel table pubIo memSize tape f41 s41 = some true := ⟨_, rfl, hr41⟩
    have hcur40 : (s40.mem H4MemLayout.gkrCur).c0 = Goldilocks.ofNat k := by
      rw [hkept40 _ ⟨by decide, by unfold H4MemLayout.gkrCur H4MemLayout.gkrRCur; omega⟩,
        hkept39 _ ⟨chUnchanged_580_599 (by decide) (by decide), by decide, by decide, by decide,
          by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
          by decide, by decide, by decide, by decide, by decide, by decide⟩, hs38, hcur37]
    refine ⟨scBs ++ pushExt5Slice chVals, chF, #[b0, b1] ++ uL,
      foldQuad chVals[0]! chVals[1]! chVals[2]! chVals[3]! b0 b1,
      foldQuad chVals[4]! chVals[5]! chVals[6]! chVals[7]! b0 b1, f41, s41,
      by simp [huSz, ha2]; omega,
      by clear * - hf37 hf38 hf39 hf40 hf41; omega,
      by rw [hs41]; clear * - hs38 hstep37 hstep39 hstep40; subst hs38; dsimp only at *; omega,
      by rw [hs41], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hr41⟩
    · rcases hsampLam with hsl | hst
      · rcases hforSc with hst | hfsc
        · exact Or.inl hst
        · rcases hsampB with hst | ⟨hsb0, hsb1⟩
          · exact Or.inl hst
          · right; intro cur rest hfr
            rw [ByteArray.append_assoc] at hfr
            obtain ⟨hfor1, hfr1⟩ := hfsc cur (pushExt5Slice chVals ++ rest) hfr
            obtain ⟨hfor2, hfr2⟩ := forIn_range_readFrontExt5 chVals hcnt8 _ rest (Array.mkEmpty 8) hfr1
            have hbe : (eqV.mul (gate4Ary chVals[0]! chVals[1]! chVals[2]! chVals[3]!
                chVals[4]! chVals[5]! chVals[6]! chVals[7]! lamV) != cl1) = false := by
              rw [hgateEq]; exact bne_self_eq_false _
            dsimp only
            rw [hsl, option_bind_some]; dsimp only
            rw [hfor1, option_bind_some]; dsimp only
            have htail4 : (do
                if (spec.arity == 1) = true then do
                  let __x ← forIn (m := Option) [0:4]
                    ({ cur with front := cur.front + scBs.size }, Array.mkEmpty 4)
                    (fun _ st => do let (c', v) ← st.1.readFrontExt5; pure (ForInStep.yield (c', st.2.push v)))
                  let t3 := observeExt5SliceWith blake2bWhirOracle ch2 __x.2
                  if (eqV.mul (gate2Ary __x.2[0]! __x.2[1]! __x.2[2]! __x.2[3]! lamV) != cl1) = true then failure
                  let (t4, b0) ← sampleChallengeExt5With blake2bWhirOracle t3
                  pure (ForInStep.yield (__x.1, t4, #[b0] ++ uL, foldPair b0 __x.2[0]! __x.2[1]!, foldPair b0 __x.2[2]! __x.2[3]!))
                else do
                  let __x ← forIn (m := Option) [0:8]
                    ({ cur with front := cur.front + scBs.size }, Array.mkEmpty 8)
                    (fun _ st => do let (c', v) ← st.1.readFrontExt5; pure (ForInStep.yield (c', st.2.push v)))
                  let t3 := observeExt5SliceWith blake2bWhirOracle ch2 __x.2
                  if (eqV.mul (gate4Ary __x.2[0]! __x.2[1]! __x.2[2]! __x.2[3]! __x.2[4]! __x.2[5]! __x.2[6]! __x.2[7]! lamV) != cl1) = true then failure
                  let (t4, b0) ← sampleChallengeExt5With blake2bWhirOracle t3
                  let (t5, b1) ← sampleChallengeExt5With blake2bWhirOracle t4
                  pure (ForInStep.yield (__x.1, t5, #[b0, b1] ++ uL, foldQuad __x.2[0]! __x.2[1]! __x.2[2]! __x.2[3]! b0 b1, foldQuad __x.2[4]! __x.2[5]! __x.2[6]! __x.2[7]! b0 b1))) =
                some (ForInStep.yield ({ cur with front := cur.front + (scBs ++ pushExt5Slice chVals).size }, chF,
                  #[b0, b1] ++ uL, foldQuad chVals[0]! chVals[1]! chVals[2]! chVals[3]! b0 b1,
                  foldQuad chVals[4]! chVals[5]! chVals[6]! chVals[7]! b0 b1)) := by
              rw [ha2]; simp only [show ((2 : Nat) == 1) = false from rfl, Bool.false_eq_true, ↓reduceIte]
              rw [Array.mkEmpty_eq] at hfor2 ⊢; rw [Array.empty_append] at hfor2
              rw [hfor2, option_bind_some]; dsimp only
              simp only [hbe, Bool.false_eq_true, ↓reduceIte]
              rw [hsb0, option_bind_some]; dsimp only
              rw [hsb1, option_bind_some]; dsimp only
              rw [ByteArray.size_append, pushExt5Slice_size, hcnt8, ← Nat.add_assoc]; rfl
            rw [ByteArray.size_append, pushExt5Slice_size, hcnt8, ← Nat.add_assoc] at htail4 ⊢
            cases h0 : (spec.bitDepth == 0)
            · simp only [h0, Bool.false_eq_true, ↓reduceIte] at heqBranch ⊢
              rw [heqBranch, option_bind_some]
              exact ⟨htail4, hfr2⟩
            · simp only [h0, ↓reduceIte] at heqBranch ⊢
              rw [option_bind_some, Option.some.inj heqBranch]
              exact ⟨htail4, hfr2⟩
      · exact Or.inl hst
    · exact chMemInv_mem_congr_core hch39 (by rw [hs41]; dsimp only; omega) (fun a ha => by
        have hcb := chCoreAddr_bounds ha; rw [hs41]; dsimp only
        rw [mw_ne (by unfold H4MemLayout.gkrCur; omega),
          hkept40 a ⟨by unfold H4MemLayout.i0; omega, by unfold H4MemLayout.gkrRCur; omega⟩])
    · exact coreFrame_of_ge_bitrev hf39'
        (b2NextHOk_preserved hf39'.hnext (by rw [hs41]; dsimp only; omega)
          (by rw [hs41]; dsimp only; rw [mw_ne (by decide), hkept40 _ ⟨by decide, by unfold H4MemLayout.b2NextH H4MemLayout.gkrRCur; omega⟩]))
        (fun a ha => by rw [hs41]; dsimp only; rw [mw_ne (by unfold H4MemLayout.raL0 H4MemLayout.gkrCur at *; omega),
          hkept40 a ⟨by unfold H4MemLayout.raL0 H4MemLayout.i0 at *; omega, by unfold H4MemLayout.raL0 H4MemLayout.gkrRCur at *; omega⟩])
        (fun a ha => by rw [hs41]; dsimp only; rw [mw_ne (by unfold H4MemLayout.bitrevT0 H4MemLayout.gkrCur at *; omega),
          hkept40 a ⟨by unfold H4MemLayout.bitrevT0 H4MemLayout.i0 at *; omega, by unfold H4MemLayout.bitrevT0 H4MemLayout.gkrRCur at *; omega⟩])
    · intro j hj; rw [hs41]; dsimp only
      rw [mw_ne (by unfold H4MemLayout.hopRoot0W H4MemLayout.gkrCur; omega),
        hkept40 _ ⟨by unfold H4MemLayout.hopRoot0W H4MemLayout.i0; omega, by unfold H4MemLayout.hopRoot0W H4MemLayout.gkrRCur; omega⟩,
        hkept39 _ ⟨chUnchanged_hopRoot0W hj, by unfold H4MemLayout.hopRoot0W H4MemLayout.raL0; omega,
          by unfold H4MemLayout.hopRoot0W H4MemLayout.raL1; omega, by unfold H4MemLayout.hopRoot0W H4MemLayout.raL2; omega,
          by unfold H4MemLayout.hopRoot0W H4MemLayout.ret0; omega, by unfold H4MemLayout.hopRoot0W H4MemLayout.tmpSt; omega,
          by unfold H4MemLayout.hopRoot0W H4MemLayout.vNum; omega, by unfold H4MemLayout.hopRoot0W H4MemLayout.vDen; omega,
          by unfold H4MemLayout.hopRoot0W H4MemLayout.t1; omega, by unfold H4MemLayout.hopRoot0W H4MemLayout.t2; omega,
          by unfold H4MemLayout.hopRoot0W H4MemLayout.t3; omega, by unfold H4MemLayout.hopRoot0W H4MemLayout.t4; omega,
          by unfold H4MemLayout.hopRoot0W H4MemLayout.t5; omega, by unfold H4MemLayout.hopRoot0W H4MemLayout.subI0; omega,
          by unfold H4MemLayout.hopRoot0W H4MemLayout.subI2; omega, by unfold H4MemLayout.hopRoot0W H4MemLayout.subT0; omega,
          by unfold H4MemLayout.hopRoot0W H4MemLayout.subT1; omega, by unfold H4MemLayout.hopRoot0W H4MemLayout.subT2; omega⟩,
        hs38, hroot37 j hj]
    · rw [hs41]; dsimp only; rw [mw_eq, hcur40]; dsimp only [GoldilocksExt5.embed]
      rw [show Goldilocks.one = Goldilocks.ofNat 1 from rfl, gl_ofNat_add]
    · rw [hs41]; dsimp only; rw [mw_ne (by decide), hkept40 _ ⟨by decide, by unfold H4MemLayout.vNum H4MemLayout.gkrRCur; omega⟩, hvNum39]
    · rw [hs41]; dsimp only; rw [mw_ne (by decide), hkept40 _ ⟨by decide, by unfold H4MemLayout.vDen H4MemLayout.gkrRCur; omega⟩, hvDen39]
    · intro j hj; rw [hs41]; dsimp only; rw [mw_ne (by unfold H4MemLayout.gkrRCur H4MemLayout.gkrCur; omega), hrNext40 j hj]
    · intro a ha; rw [hs41]; dsimp only
      rw [mw_ne (by unfold H4MemLayout.gkrCur; omega),
        hkept40 a ⟨by unfold H4MemLayout.i0; omega, by unfold H4MemLayout.gkrRCur; omega⟩,
        hkept39 a ⟨chUnchanged_ge_616 (by omega), by unfold H4MemLayout.raL0; omega,
          by unfold H4MemLayout.raL1; omega, by unfold H4MemLayout.raL2; omega,
          by unfold H4MemLayout.ret0; omega, by unfold H4MemLayout.tmpSt; omega,
          by unfold H4MemLayout.vNum; omega, by unfold H4MemLayout.vDen; omega,
          by unfold H4MemLayout.t1; omega, by unfold H4MemLayout.t2; omega,
          by unfold H4MemLayout.t3; omega, by unfold H4MemLayout.t4; omega,
          by unfold H4MemLayout.t5; omega, by unfold H4MemLayout.subI0; omega,
          by unfold H4MemLayout.subI2; omega, by unfold H4MemLayout.subT0; omega,
          by unfold H4MemLayout.subT1; omega, by unfold H4MemLayout.subT2; omega⟩,
        hs38, hkp37 a ha]

/-- Generic 7-instruction `setA0 0; movJ; loadE_idx src; dagPush dagBase; addA0 1; movJ; brEqElse cnt` loop. -/
private theorem elim_dagPushSlice {bPush src dagBase cnt fuel : Nat} {s : FsmState}
    (hslice : PhaseSlice table bPush (seqEmit bPush
      [ iSetA0 0, iOp opChMovJ 0 0 0,
        iOp opMLoadE src 1 0, iOp opChDagPush dagBase 0 1,
        iAddA0 1, iOp opChMovJ 0 0 0,
        iBrEqElse cnt (bPush + 7) (bPush + 2) ]))
    (hst : s.st = bPush)
    (hcntPos : 0 < cnt) (hcntLe : cnt ≤ 64)
    (hsrcLt : src + cnt < Goldilocks.order) (hdagLt : dagBase + cnt < Goldilocks.order)
    (hbPush : bPush + 8 < Goldilocks.order)
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true) :
    (∀ k < cnt, tape.dagRegs (dagBase + k) = s.mem (src + k)) ∧
    ∃ f' s', f' < fuel ∧ s.step < s'.step ∧ s'.st = bPush + 7 ∧
      s'.mem = s.mem ∧
      runWhirVerFsmFuel table pubIo memSize tape f' s' = some true := by
  obtain ⟨f1, hf1, hr1⟩ := elim_setA0 (by rw [hst]; ps_at hslice, 0) hrun
  obtain ⟨f2, hf2, hr2⟩ := elim_movJ (by ps_at hslice, 1) hr1
  dsimp only at hr2
  have hloop : ∀ (rem : Nat) (hpos : 0 < rem) (hrem : rem ≤ cnt) {fL : Nat} {sL : FsmState},
      sL.st = bPush + 2 → s.step < sL.step → sL.mem = s.mem →
      sL.a0 = Goldilocks.ofNat (cnt - rem) → sL.j = Goldilocks.ofNat (cnt - rem) →
      runWhirVerFsmFuel table pubIo memSize tape fL sL = some true →
      (∀ k, cnt - rem ≤ k → k < cnt → tape.dagRegs (dagBase + k) = s.mem (src + k)) ∧
      ∃ f' s', f' < fL ∧ s.step < s'.step ∧ s'.st = bPush + 7 ∧ s'.mem = s.mem ∧
        runWhirVerFsmFuel table pubIo memSize tape f' s' = some true := by
    intro rem; induction rem with
    | zero => intro hpos; omega
    | succ r ih =>
      intro _ hrle fL sL hstL hstepL hmL ha0L hjL hrL
      set idx : Nat := cnt - (r + 1)
      have ha0_n : sL.a0.toNat = idx := by rw [ha0L, gl_toNat_ofNat_lt (by unfold Goldilocks.order; omega)]
      have hj_n : sL.j.toNat = idx := by rw [hjL, gl_toNat_ofNat_lt (by unfold Goldilocks.order; omega)]
      obtain ⟨_, fa, hfa, hra⟩ := elim_loadE_idx (by rw [hstL]; ps_at hslice, 2) (by rw [ha0_n]; omega) hrL
      obtain ⟨hdag, fb, hfb, hrb⟩ := elim_dagPush (by ps_at hslice, 3) (by dsimp only; rw [hj_n]; omega) hra
      dsimp only at hdag hrb; rw [hj_n, ha0_n, hmL] at hdag
      obtain ⟨fc, hfc, hrc⟩ := elim_addA0 (by ps_at hslice, 4) hrb
      dsimp only at hrc
      obtain ⟨fd, hfd, hrd⟩ := elim_movJ (by ps_at hslice, 5) hrc
      dsimp only at hrd
      have ha0_nxt : sL.a0.add (Goldilocks.ofNat 1) = Goldilocks.ofNat (idx + 1) := by rw [ha0L, gl_ofNat_add]
      cases r with
      | zero =>
        obtain ⟨fe, hfe, hre⟩ := elim_brEq_taken (by ps_at hslice, 6) (by omega)
          (by dsimp only; rw [ha0_nxt]; congr 1; omega) hrd
        dsimp only at hre
        obtain ⟨sE, hsE, hre⟩ : ∃ sE, sE = _ ∧ runWhirVerFsmFuel table pubIo memSize tape fe sE = some true := ⟨_, rfl, hre⟩
        refine ⟨fun k hk1 hk2 => ?_, fe, sE, by omega, by rw [hsE]; dsimp only; omega, by rw [hsE], (by rw [hsE]; exact hmL), hre⟩
        have hk : k = idx := by omega
        rwa [hk]
      | succ r' =>
        obtain ⟨fe, hfe, hre⟩ := elim_brEq_notTaken (by ps_at hslice, 6) (by omega)
          (by dsimp only; rw [ha0_nxt]
              exact gl_ofNat_ne_of_ne (by unfold Goldilocks.order; omega) (by unfold Goldilocks.order; omega) (by omega)) hrd
        obtain ⟨hrest, f', s', hf', hstep', hst', hm', hr'⟩ :=
          ih (by omega) (by omega) rfl (by dsimp only; omega) (by dsimp only; exact hmL)
            (by dsimp only; rw [ha0_nxt]; congr 1; omega) (by dsimp only; rw [ha0_nxt]; congr 1; omega) hre
        refine ⟨fun k hk1 hk2 => ?_, f', s', by omega, hstep', hst', hm', hr'⟩
        by_cases hkeq : k = idx
        · rwa [hkeq]
        · exact hrest k (by omega) hk2
  obtain ⟨hdags, f', s', hf', hstep', hst', hm', hr'⟩ :=
    hloop cnt hcntPos (le_refl _) rfl (by dsimp only; omega) (by exact rfl)
      (by dsimp only; rw [Nat.sub_self]) (by dsimp only; rw [Nat.sub_self]) hr2
  exact ⟨fun k hk => hdags k (by omega) hk, f', s', by omega, hstep', hst', hm', hr'⟩

/-! ## 4. Main Phase 2b Theorem (`phase2b_spec`) -/

/-- **Phase 2b (`emitPhase2b`) Specification:**
Executes all `sp.gkrLen` layers of `gkrLayerSchedule (sp.p.logNumRows + 2)`, pushes
`rSlot = rLu[0..3]` and `rHiLu = rLu[4..4+mHi-1]` to `tape.dagRegs`, constructs `gkrBytes` such
that `verifyGkrLogupTransparentWith blake2bWhirOracle (sp.p.logNumRows + 2) pubRat` accepts
`den0.pushBytes ByteArray.empty ++ gkrBytes`, and lands at `pcs.phase2c`! -/
theorem phase2b_spec {sp : ScheduleParams} {pcs : SubPc} {fuel : Nat}
    {ch3 : V7Challenger} {pubRat den0 : GoldilocksExt5} {root0 : Digest64} {s : FsmState}
    (hs : ScheduleSlices table sp pcs)
    (hpcs : pcs = SubPc.ofOffset sp.off)
    (hmIn : 5 ≤ sp.p.logNumRows ∧ sp.p.logNumRows ≤ 28)
    (hdenNe0 : den0 ≠ GoldilocksExt5.zero)
    (hst : s.st = pcs.phase2b)
    (hf : CoreFrame sp s)
    (hch : ChMemInv ch3 (.one (digestToRawDig ((blake2bDomainOfId 8).hashBytes (den0.pushBytes ByteArray.empty)))) s)
    (hroot : MemHasDigestW8 s.mem H4MemLayout.hopRoot0W root0)
    (hgkrCur : (s.mem H4MemLayout.gkrCur).c0 = Goldilocks.ofNat 0)
    (hvNum : s.mem H4MemLayout.vNum = pubRat.mul den0)
    (hvDen : s.mem H4MemLayout.vDen = den0)
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true) :
    ∃ (gkrBytes : ByteArray) (ch4 : V7Challenger) (rLu : Array GoldilocksExt5)
      (vNumF vDenF : GoldilocksExt5) (f' : Nat) (s' : FsmState),
      rLu.size = sp.p.logNumRows + 2 ∧ f' < fuel ∧ s.step < s'.step ∧ s'.st = pcs.phase2c ∧
      (∀ i (_ : i < 4) (hi' : i < rLu.size), tape.dagRegs (DagReg.rSlot + i) = rLu[i]'hi') ∧
      (∀ i (_ : i < sp.mHi) (hi' : 4 + i < rLu.size), tape.dagRegs (DagReg.rHiLu + i) = rLu[4 + i]'hi') ∧
      (ChStuckOnTape tape ∨
        ∀ (cur : TwoCursor) (rest : ByteArray),
          HasFrontPrefix cur (den0.pushBytes ByteArray.empty ++ gkrBytes ++ rest) →
          verifyGkrLogupTransparentWith blake2bWhirOracle (sp.p.logNumRows + 2) pubRat cur ch3 =
            some ({ cur with front := cur.front + 40 + gkrBytes.size }, ch4, rLu, vNumF, vDenF) ∧
          HasFrontPrefix { cur with front := cur.front + 40 + gkrBytes.size } rest) ∧
      ChMemInv ch4 .empty s' ∧ CoreFrame sp s' ∧
      MemHasDigestW8 s'.mem H4MemLayout.hopRoot0W root0 ∧
      s'.mem H4MemLayout.vNum = vNumF ∧ s'.mem H4MemLayout.vDen = vDenF ∧
      MemKept s.mem s'.mem (fun a => 3468 ≤ a) ∧
      runWhirVerFsmFuel table pubIo memSize tape f' s' = some true := by
  have h2b := peel_phase2b hs.hPhase2b
  have hbLt : pcs.phase2b + 180 < Goldilocks.order := by
    subst hpcs; unfold SubPc.ofOffset ScheduleParams.off; cases sp.isBridged <;> decide
  have h2cEq : pcs.phase2b + 177 = pcs.phase2c := by
    subst hpcs; unfold SubPc.ofOffset; dsimp only; omega
  set layers := gkrLayerSchedule (sp.p.logNumRows + 2)
  have hgkrSpec := gkrLayerSchedule_spec (lGkr := sp.p.logNumRows + 2) (by omega)
  have hszEq : layers.size = sp.gkrLen := rfl
  -- Induction over remaining layers `rem = layers.size - k` (`1 ≤ rem` down to `0`):
  let layerBody (spec : GkrLayerSpec)
      (st : TwoCursor × V7Challenger × Array GoldilocksExt5 × GoldilocksExt5 × GoldilocksExt5) :
      Option (ForInStep (TwoCursor × V7Challenger × Array GoldilocksExt5 × GoldilocksExt5 × GoldilocksExt5)) := do
    let (c, t, rCur, vNum, vDen) := st
    let (t1, lam) ← sampleChallengeExt5With blake2bWhirOracle t
    let (c1, t2, claim1, uL) ← forIn (m := Option) [0:spec.bitDepth]
      (c, t1, vNum.add (lam.mul vDen), Array.mkEmpty spec.bitDepth)
      (fun _ st' => do
        let (c', t', α, nextClaim) ← recvSumcheckPolyWith blake2bWhirOracle spec.deg st'.2.2.1 st'.1 st'.2.1
        pure (.yield (c', t', nextClaim, st'.2.2.2.push α)))
    let eqV ← if spec.bitDepth == 0 then some GoldilocksExt5.one else eqEval rCur uL
    if spec.arity == 1 then do
      let (c2, quad) ← forIn (m := Option) [0:4] (c1, Array.mkEmpty 4)
        (fun _ st' => do let (c', v) ← st'.1.readFrontExt5; pure (.yield (c', st'.2.push v)))
      let t3 := observeExt5SliceWith blake2bWhirOracle t2 quad
      let (n0, n1, d0, d1) := (quad[0]!, quad[1]!, quad[2]!, quad[3]!)
      if eqV.mul (gate2Ary n0 n1 d0 d1 lam) != claim1 then failure
      let (t4, b0) ← sampleChallengeExt5With blake2bWhirOracle t3
      pure (.yield (c2, t4, #[b0] ++ uL, foldPair b0 n0 n1, foldPair b0 d0 d1))
    else do
      let (c2, oct) ← forIn (m := Option) [0:8] (c1, Array.mkEmpty 8)
        (fun _ st' => do let (c', v) ← st'.1.readFrontExt5; pure (.yield (c', st'.2.push v)))
      let t3 := observeExt5SliceWith blake2bWhirOracle t2 oct
      let (n0, n1, n2, n3) := (oct[0]!, oct[1]!, oct[2]!, oct[3]!)
      let (d0, d1, d2, d3) := (oct[4]!, oct[5]!, oct[6]!, oct[7]!)
      if eqV.mul (gate4Ary n0 n1 n2 n3 d0 d1 d2 d3 lam) != claim1 then failure
      let (t4, b0) ← sampleChallengeExt5With blake2bWhirOracle t3
      let (t5, b1) ← sampleChallengeExt5With blake2bWhirOracle t4
      pure (.yield (c2, t5, #[b0, b1] ++ uL, foldQuad n0 n1 n2 n3 b0 b1, foldQuad d0 d1 d2 d3 b0 b1))
  have hloop : ∀ (rem : Nat) (hrem : rem ≤ layers.size) {fL : Nat} {sL : FsmState}
      {chL : V7Challenger} {pendL : ChPend} {rL : Array GoldilocksExt5} {vNumL vDenL : GoldilocksExt5},
      sL.st = pcs.phase2b →
      (rem = 0 → pendL = .empty ∧ rL.size = sp.p.logNumRows + 2) →
      (∀ (hk : layers.size - rem < layers.size), rL.size = (layers[layers.size - rem]'hk).bitDepth) →
      CoreFrame sp sL → ChMemInv chL pendL sL →
      MemHasDigestW8 sL.mem H4MemLayout.hopRoot0W root0 →
      (sL.mem H4MemLayout.gkrCur).c0 = Goldilocks.ofNat (layers.size - rem) →
      sL.mem H4MemLayout.vNum = vNumL → sL.mem H4MemLayout.vDen = vDenL →
      MemHasExt5Array sL.mem H4MemLayout.gkrRCur rL →
      runWhirVerFsmFuel table pubIo memSize tape fL sL = some true →
      ∃ (bs : ByteArray) (chF : V7Challenger) (rF : Array GoldilocksExt5)
        (vNumF vDenF : GoldilocksExt5) (fF : Nat) (sF : FsmState),
        rF.size = sp.p.logNumRows + 2 ∧ fF < fL ∧ sL.step < sF.step ∧ sF.st = pcs.phase2b + 163 ∧
        (ChStuckOnTape tape ∨
          ∀ (cur : TwoCursor) (rest : ByteArray),
            HasFrontPrefix cur (bs ++ rest) →
            forIn (m := Option) (layers.toList.drop (layers.size - rem))
              (cur, pendL.apply chL, rL, vNumL, vDenL) layerBody =
              some ({ cur with front := cur.front + bs.size }, chF, rF, vNumF, vDenF) ∧
            HasFrontPrefix { cur with front := cur.front + bs.size } rest) ∧
        ChMemInv chF .empty sF ∧ CoreFrame sp sF ∧
        MemHasDigestW8 sF.mem H4MemLayout.hopRoot0W root0 ∧
        sF.mem H4MemLayout.vNum = vNumF ∧ sF.mem H4MemLayout.vDen = vDenF ∧
        MemHasExt5Array sF.mem H4MemLayout.gkrRCur rF ∧
        MemKept sL.mem sF.mem (fun a => 3468 ≤ a) ∧
        runWhirVerFsmFuel table pubIo memSize tape fF sF = some true := by
    intro rem; induction rem with
    | zero =>
      intro _ fL sL chL pendL rL vNumL vDenL hstL hrem0 _ hfL hchL hrootL hcurL hvNL hvDL hrML hrL
      obtain ⟨hpend0, hrSz⟩ := hrem0 rfl
      subst hpend0
      obtain ⟨_, f1, hf1, hr1⟩ := elim_loadA0_abs (by rw [hstL]; ps_at h2b.hL1, 0) (gl_lt_order_of_le_65536 (by decide)) hrL
      obtain ⟨f2, hf2, hr2⟩ := elim_brEq_taken (by ps_at h2b.hL1, 1) (by omega)
        (by dsimp only; rw [hcurL, Nat.sub_zero, hszEq]) hr1
      dsimp only at hr2
      obtain ⟨s2, hs2, hr2⟩ : ∃ s2, s2 = _ ∧ runWhirVerFsmFuel table pubIo memSize tape f2 s2 = some true := ⟨_, rfl, hr2⟩
      refine ⟨ByteArray.empty, chL, rL, vNumL, vDenL, f2, s2, hrSz, by omega, by rw [hs2]; dsimp only; omega, by rw [hs2],
        Or.inr (fun cur rest hfr => by
          rw [byteArray_empty_append] at hfr
          have hdrop : layers.toList.drop (layers.size - 0) = [] := by simp
          rw [hdrop, List.forIn_nil]
          simpa [ChPend.apply, ByteArray.size_empty] using hfr),
        chMemInv_mem_congr_core hchL (by rw [hs2]; dsimp only; omega) (fun _ _ => by rw [hs2]),
        coreFrame_of_step hfL (by rw [hs2]; dsimp only; omega) (by rw [hs2]),
        (by rw [hs2]; exact hrootL), (by rw [hs2]; exact hvNL), (by rw [hs2]; exact hvDL),
        (by rw [hs2]; exact hrML), (fun _ _ => by rw [hs2]), hr2⟩
    | succ r ih =>
      intro hrle fL sL chL pendL rL vNumL vDenL hstL _ hrBit hfL hchL hrootL hcurL hvNL hvDL hrML hrL
      set k : Nat := layers.size - (r + 1)
      have hkLt : k < layers.size := by omega
      set spec : GkrLayerSpec := layers[k]'hkLt
      have hspecOpt : layers[k]? = some spec := Array.getElem?_eq_getElem hkLt
      obtain ⟨bs1, ch1, r1, vNum1, vDen1, f1, s1, hr1Sz, hf1, hstep1, hst1, hstepOpt,
        hch1, hf1', hroot1, hcur1, hvN1, hvD1, hrM1, hkp1, hr1⟩ :=
        phase2b_layerStep hs h2b hpcs hmIn (by omega) hspecOpt (hrBit hkLt) hstL hfL hchL hrootL hcurL hvNL hvDL hrML hrL
      have hkNext : k + 1 = layers.size - r := by omega
      obtain ⟨bsTail, chF, rF, vNumF, vDenF, fF, sF, hrFSz, hfF, hstepF, hstF, htailOpt,
        hchF, hfF', hrootF, hvNF, hvDF, hrMF, hkpT, hrF⟩ :=
        ih (by omega) hst1
          (fun hr0 => by
            subst hr0; refine ⟨rfl, ?_⟩
            have hlast := hgkrSpec.2.2.2.2.2
            have hsp : spec = (gkrLayerSchedule (sp.p.logNumRows + 2))[(gkrLayerSchedule (sp.p.logNumRows + 2)).size - 1]'(by omega) := rfl
            rw [hr1Sz, hsp]; exact hlast)
          (fun hk1 => by
            have hnxt := hgkrSpec.2.2.2.2.1 k (by rw [← hkNext] at hk1; exact hk1)
            rw [hr1Sz]
            have hidxEq : layers[layers.size - r]'hk1 = (gkrLayerSchedule (sp.p.logNumRows + 2))[k + 1]'(by rw [← hkNext] at hk1; exact hk1) := by
              dsimp only [layers]; congr 1; exact hkNext.symm
            rw [hidxEq]; exact hnxt.symm)
          hf1' hch1 hroot1 (by rwa [hkNext] at hcur1) hvN1 hvD1 hrM1 hr1
      refine ⟨bs1 ++ bsTail, chF, rF, vNumF, vDenF, fF, sF, hrFSz, by omega, by omega, hstF, ?_,
        hchF, hfF', hrootF, hvNF, hvDF, hrMF, (fun a ha => (hkpT a ha).trans (hkp1 a ha)), hrF⟩
      rcases hstepOpt with hst | hstep1
      · exact Or.inl hst
      · rcases htailOpt with hst | htail1
        · exact Or.inl hst
        · right; intro cur rest hfr
          rw [ByteArray.append_assoc] at hfr
          obtain ⟨hbody1, hfr1⟩ := hstep1 cur (bsTail ++ rest) hfr
          obtain ⟨hbodyT, hfrT⟩ := htail1 { cur with front := cur.front + bs1.size } rest hfr1
          have hdrop : layers.toList.drop k = spec :: layers.toList.drop (layers.size - r) := by
            rw [List.drop_eq_getElem_cons (by simp; omega)]
            simp only [hkNext, Array.getElem_toList, spec]
          rw [hdrop, List.forIn_cons]
          have hlb : layerBody spec (cur, pendL.apply chL, rL, vNumL, vDenL) =
              some (.yield ({ cur with front := cur.front + bs1.size }, ch1, r1, vNum1, vDen1)) := hbody1
          rw [hlb, option_bind_some]; dsimp only
          dsimp only [ChPend.apply] at hbodyT hfrT
          rw [ByteArray.size_append, ← Nat.add_assoc]
          exact ⟨hbodyT, hfrT⟩
  -- Run the layer loop from `k = 0` (`rem = layers.size`) to `b + 163`:
  have hlayersPos : 0 < layers.size := hgkrSpec.2.1
  obtain ⟨gkrBs, ch4, rLu, vNumF, vDenF, fD, sD, hrLuSz, hfD, hstepD, hstD, hforLayers,
    hchD, hfD', hrootD, hvND, hvDD, hrMD, hkpD, hrD⟩ :=
    hloop layers.size (le_refl _) (rL := #[]) hst
      (fun h0 => absurd h0 (by omega))
      (fun _ => by simp only [Nat.sub_self]; exact hgkrSpec.2.2.1.symm)
      hf hch hroot (by rwa [Nat.sub_self]) hvNum hvDen (fun _ hk => by simp at hk) hrun
  -- `b + 163 .. b + 176`: push `rSlot` (`4` elems) and `rHiLu` (`sp.mHi` elems) to `tape.dagRegs`:
  obtain ⟨hPushSlot, hPushHi⟩ := phaseSlice_seqEmit_split (xs :=
    [ iSetA0 0, iOp opChMovJ 0 0 0, iOp opMLoadE H4MemLayout.gkrRCur 1 0,
      iOp opChDagPush DagReg.rSlot 0 1, iAddA0 1, iOp opChMovJ 0 0 0,
      iBrEqElse 4 (pcs.phase2b + 170) (pcs.phase2b + 165) ]) h2b.hL5
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.add_assoc] at hPushHi
  obtain ⟨hdagSlot, fP1, sP1, hfP1, hstepP1, hstP1, hmP1, hrP1⟩ :=
    elim_dagPushSlice hPushSlot hstD (by decide) (by decide) (by decide) (by decide) (by omega) hrD
  have hmHiPos : 0 < sp.mHi := by unfold ScheduleParams.mHi; omega
  have hmHiLe : sp.mHi ≤ 64 := by unfold ScheduleParams.mHi; omega
  obtain ⟨hdagHi, fP2, sP2, hfP2, hstepP2, hstP2, hmP2, hrP2⟩ :=
    elim_dagPushSlice hPushHi hstP1 hmHiPos hmHiLe
      (by unfold H4MemLayout.gkrRCur Goldilocks.order; omega)
      (by unfold DagReg.rHiLu Goldilocks.order; omega) (by omega) hrP1
  refine ⟨gkrBs, ch4, rLu, vNumF, vDenF, fP2, sP2, hrLuSz, by omega, by omega,
    by rw [hstP2, ← h2cEq],
    (fun i hi _ => by rw [hdagSlot i hi, hrMD i (by omega)]),
    (fun i hi _ => by
      rw [hdagHi i hi, hmP1, show H4MemLayout.gkrRCur + 4 + i = H4MemLayout.gkrRCur + (4 + i) by omega]
      exact hrMD (4 + i) (by unfold ScheduleParams.mHi at *; omega)),
    ?_,
    chMemInv_mem_congr_core hchD (by omega) (fun a _ => by rw [hmP2, hmP1]),
    coreFrame_of_step hfD' (by omega) (by rw [hmP2, hmP1]),
    (by rw [hmP2, hmP1]; exact hrootD),
    (by rw [hmP2, hmP1]; exact hvND),
    (by rw [hmP2, hmP1]; exact hvDD),
    (fun a ha => by rw [hmP2, hmP1]; exact hkpD a ha), hrP2⟩
  rcases hforLayers with hst | hfl
  · exact Or.inl hst
  · right; intro cur rest hfr
    rw [ByteArray.append_assoc] at hfr
    obtain ⟨hrdDen, hfr1⟩ := readFrontExt5_of_hasFrontPrefix hfr
    obtain ⟨hforFin, hfrFin⟩ := hfl { cur with front := cur.front + 40 } rest hfr1
    have hdenBeq : (den0 == GoldilocksExt5.zero) = false := beq_false_of_ne hdenNe0
    have hpendEq : (ChPend.one (digestToRawDig ((blake2bDomainOfId 8).hashBytes (den0.pushBytes ByteArray.empty)))).apply ch3 =
        observeTaggedWith blake2bWhirOracle ch3 .whirSumcheck (den0.pushBytes ByteArray.empty) := by
      rw [show blake2bDomainOfId 8 = .whirSumcheck from rfl]
      unfold ChPend.apply observeTaggedWith blake2bWhirOracle; dsimp only
      rw [rawDigToDigest_digestToRawDig]
    rw [Nat.sub_self, List.drop_zero, hpendEq] at hforFin
    unfold verifyGkrLogupTransparentWith
    dsimp only; rw [hrdDen, option_bind_some]; dsimp only
    simp only [hdenBeq, Bool.false_eq_true, ↓reduceIte]
    rw [← Array.forIn_toList]
    have hforFin' : forIn (m := Option) layers.toList
        ({ cur with front := cur.front + 40 },
         observeTaggedWith blake2bWhirOracle ch3 .whirSumcheck (den0.pushBytes ByteArray.empty),
         #[], pubRat.mul den0, den0) layerBody =
        some ({ cur with front := cur.front + 40 + gkrBs.size }, ch4, rLu, vNumF, vDenF) := hforFin
    dsimp only [layerBody] at hforFin'
    rw [hforFin', option_bind_some]
    exact ⟨rfl, hfrFin⟩

end Phase2b

end Cryptix.CertiWHIR.Exec.WhirVerSchedule

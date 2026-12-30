import CryptixProofs.CertiWHIR.Exec.WhirVerSchedule.AirSection

/-!
# WHIR Phases 3a & 3b (`WhirPhase3a`)

Provides:
1. `GluedMem`: RAM invariant representing `glued : Array GluedClaim` in `gluedCnt`, `gluedCoeff`,
   `gluedY`, and `gluedStart`, plus append/base-OOD helpers.
2. `runSumcheckRoundsWith_of_recvDeg2`: exact bridge from `forIn [0:n]` of `recvSumcheckPolyWith H 2`
   (produced by `call_whirScRnd (deg := 2)`) to `runSumcheckRoundsWith H`.
3. `phase3a_spec` (`emitPhase3a`, 37 instructions): initializes `initWhirChallengerMultiWith`,
   copies & observes `hopRoot0W → curRootW`, samples `batchGamma`, pops `outWhirInitClaim`,
   reads 2 base OOD samples (`readOodSamplesWith`), samples `combRand`, and glues the 2 base
   OOD claims at `foldStart = 0`, landing at `pcs.phase3b`.
4. `phase3b_spec` (`emitPhase3b` round body `b + 1` for `r < sp.numRounds`): loads round tables,
   runs `k = 3` deg-2 sumcheck rounds (`runSumcheckRoundsWith`), and either reads+observes
   `nextRoot` + 2 OOD samples (`r + 1 < sp.numRounds`) or reads+observes `sp.resLen` residual
   coefficients (`r + 1 = sp.numRounds`), landing at `pcs.phase3c`.
-/

set_option autoImplicit false

namespace Cryptix.CertiWHIR.Exec.WhirVerSchedule

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7 Cryptix.CertiWHIR
  Cryptix.CertiWHIR.Ext5Air Cryptix.CertiWHIR.Blake2b512Air Cryptix.CertiWHIR.Hop4Air
  Cryptix.CertiWHIR.Hop3Air Cryptix.CertiWHIR.Exec.Ext5AirSound

/-! ## 1. `GluedMem` Invariant & `runSumcheckRoundsWith` Bridge -/

/-- `glued : Array GluedClaim` is faithfully stored in `gluedCnt`, `gluedCoeff`, `gluedY`,
and `gluedStart`. -/
def GluedMem (mem : Nat → GoldilocksExt5) (glued : Array GluedClaim) : Prop :=
  glued.size ≤ H4MemLayout.maxGlued ∧
  (mem H4MemLayout.gluedCnt).c0 = Goldilocks.ofNat glued.size ∧
  ∀ i (hi : i < glued.size),
    mem (H4MemLayout.gluedCoeff + i) = (glued[i]'hi).scalar ∧
    mem (H4MemLayout.gluedY + i) = (glued[i]'hi).point ∧
    mem (H4MemLayout.gluedStart + i) = GoldilocksExt5.embed (Goldilocks.ofNat (glued[i]'hi).foldStart)

theorem gluedMem_congr {m1 m2 : Nat → GoldilocksExt5} {glued : Array GluedClaim}
    (hg : GluedMem m1 glued)
    (hcnt : m2 H4MemLayout.gluedCnt = m1 H4MemLayout.gluedCnt)
    (hkept : ∀ i < glued.size,
      m2 (H4MemLayout.gluedCoeff + i) = m1 (H4MemLayout.gluedCoeff + i) ∧
      m2 (H4MemLayout.gluedY + i) = m1 (H4MemLayout.gluedY + i) ∧
      m2 (H4MemLayout.gluedStart + i) = m1 (H4MemLayout.gluedStart + i)) :
    GluedMem m2 glued := by
  refine ⟨hg.1, by rw [hcnt]; exact hg.2.1, fun i hi => ?_⟩
  have ⟨h1, h2, h3⟩ := hkept i hi
  rw [h1, h2, h3]; exact hg.2.2 i hi

theorem gluedMem_of_ge_bitrev {m1 m2 : Nat → GoldilocksExt5} {glued : Array GluedClaim}
    (hg : GluedMem m1 glued)
    (hcnt : m2 H4MemLayout.gluedCnt = m1 H4MemLayout.gluedCnt)
    (hhi : MemKept m1 m2 (fun a => H4MemLayout.bitrevT0 ≤ a)) :
    GluedMem m2 glued :=
  gluedMem_congr hg hcnt (fun i hi =>
    ⟨hhi _ (by unfold H4MemLayout.bitrevT0 H4MemLayout.gluedCoeff; omega),
     hhi _ (by unfold H4MemLayout.bitrevT0 H4MemLayout.gluedY H4MemLayout.gluedCoeff H4MemLayout.maxGlued; omega),
     hhi _ (by unfold H4MemLayout.bitrevT0 H4MemLayout.gluedStart H4MemLayout.gluedY H4MemLayout.gluedCoeff H4MemLayout.maxGlued; omega)⟩)

/-- Exact `powersExt5` expansion for `n = 3` (`#[1, r, r^2]`). -/
theorem powersExt5_three (r : GoldilocksExt5) :
    powersExt5 r 3 = #[GoldilocksExt5.one, r, r.mul r] := by
  unfold powersExt5; dsimp only
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have hrg : List.range' [0:3].start [0:3].size [0:3].step = [0, 1, 2] := by
    simp [Std.Legacy.Range.size, List.range'_succ]
  rw [hrg]
  simp only [List.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure, List.foldl_cons, List.foldl_nil]
  have h1 : GoldilocksExt5.one.mul r = r := by
    apply toModel_injective; simp [ext5_toModel_mul, ext5_toModel_one]
  rw [h1]; rfl

/-- Exact 1-step equivalence between `recvSumcheckPolyWith H 2` and one iteration of
`runSumcheckRoundsWith H`. -/
theorem runSumcheckStep_eq_recvDeg2 (H : WhirHashOracle)
    (st : TwoCursor × V7Challenger × GoldilocksExt5 × Array GoldilocksExt5) :
    (do
      let (c1, c0) ← st.1.readFrontExt5
      let (c2, c2Coeff) ← c1.readFrontExt5
      let c1Coeff := sumcheckRecoverC1 st.2.2.1 c0 c2Coeff
      if !(sumcheckCheckDeg2 st.2.2.1 c0 c1Coeff c2Coeff) then failure
      let t1 := observeTaggedWith H st.2.1 .whirSumcheck (encodeSumcheckRound c0 c2Coeff)
      let (t2, α) ← sampleChallengeExt5With H t1
      pure (ForInStep.yield (c2, t2, sumcheckEvalDeg2 c0 c1Coeff c2Coeff α, st.2.2.2.push α))) =
    (do
      let (c', t', α, nextClaim) ← recvSumcheckPolyWith H 2 st.2.2.1 st.1 st.2.1
      pure (ForInStep.yield (c', t', nextClaim, st.2.2.2.push α))) := by
  rcases st with ⟨cur, ch, claim, alphas⟩
  dsimp only
  have hrg3 : List.range' [0:2 + 1].start [0:2 + 1].size [0:2 + 1].step = [0, 1, 2] := by
    simp [Std.Legacy.Range.size]; rfl
  cases hr0 : cur.readFrontExt5 with
  | none =>
    have hrec : recvSumcheckPolyWith H 2 claim cur ch = none := by
      unfold recvSumcheckPolyWith; dsimp only
      simp only [show ¬((2 : Nat) < 2) by decide, ↓reduceIte]
      rw [Std.Legacy.Range.forIn_eq_forIn_range', hrg3, List.forIn_cons]
      dsimp only
      simp only [show ((0 : Nat) != 1) = true from rfl, ↓reduceIte, hr0]; rfl
    rw [hrec]; rfl
  | some p0 =>
    rcases p0 with ⟨c1, c0⟩
    cases hr2 : c1.readFrontExt5 with
    | none =>
      have hrec : recvSumcheckPolyWith H 2 claim cur ch = none := by
        unfold recvSumcheckPolyWith; dsimp only
        simp only [show ¬((2 : Nat) < 2) by decide, ↓reduceIte]
        rw [Std.Legacy.Range.forIn_eq_forIn_range', hrg3, List.forIn_cons]
        dsimp only
        simp only [show ((0 : Nat) != 1) = true from rfl, show ¬((0 : Nat) ≥ 2) by decide, ↓reduceIte, hr0]
        rw [option_bind_some, option_pure_bind]; dsimp only
        rw [List.forIn_cons]; dsimp only
        simp only [show ((1 : Nat) != 1) = false from rfl, Bool.false_eq_true, ↓reduceIte]
        rw [option_pure_bind]; dsimp only
        rw [List.forIn_cons]; dsimp only
        simp only [show ((2 : Nat) != 1) = true from rfl, ↓reduceIte, hr2]; rfl
      rw [hrec, option_bind_some]; dsimp only; rw [hr2]; rfl
    | some p2 =>
      rcases p2 with ⟨c2, c2Coeff⟩
      cases hs : sampleChallengeExt5With H (observeTaggedWith H ch .whirSumcheck (encodeSumcheckRound c0 c2Coeff)) with
      | none =>
        have hrec : recvSumcheckPolyWith H 2 claim cur ch = none := by
          unfold recvSumcheckPolyWith; dsimp only
          simp only [show ¬((2 : Nat) < 2) by decide, ↓reduceIte]
          rw [Std.Legacy.Range.forIn_eq_forIn_range', hrg3, List.forIn_cons]
          dsimp only
          simp only [show ((0 : Nat) != 1) = true from rfl, show ¬((0 : Nat) ≥ 2) by decide, ↓reduceIte, hr0]
          rw [option_bind_some, option_pure_bind]; dsimp only
          rw [List.forIn_cons]; dsimp only
          simp only [show ((1 : Nat) != 1) = false from rfl, Bool.false_eq_true, ↓reduceIte]
          rw [option_pure_bind]; dsimp only
          rw [List.forIn_cons]; dsimp only
          simp only [show ((2 : Nat) != 1) = true from rfl, show (2 : Nat) ≥ 2 by decide, ↓reduceIte, hr2]
          rw [option_bind_some, option_pure_bind]; dsimp only
          rw [List.forIn_nil, option_pure_bind]; dsimp only
          have henc : c2Coeff.pushBytes (c0.pushBytes ByteArray.empty) = encodeSumcheckRound c0 c2Coeff := rfl
          rw [henc, hs]; rfl
        rw [hrec, option_bind_some]; dsimp only; rw [hr2, option_bind_some]; dsimp only
        rw [sumcheckCheckDeg2_recover]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hs]; rfl
      | some p3 =>
        rcases p3 with ⟨t2, α⟩
        rw [recvSumcheckPolyWith_deg2_eq hr0 hr2 hs, option_bind_some]; dsimp only
        rw [hr2, option_bind_some]; dsimp only
        rw [sumcheckCheckDeg2_recover]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hs]; rfl

/-- Exact equivalence between `runSumcheckRoundsWith H cur ch claimInit rounds` and
`forIn [0:rounds] (cur, ch, claimInit, Array.mkEmpty rounds)` of `recvSumcheckPolyWith H 2`. -/
theorem runSumcheckRoundsWith_eq_forIn (H : WhirHashOracle) (cur : TwoCursor)
    (ch : V7Challenger) (claimInit : GoldilocksExt5) (rounds : Nat) :
    runSumcheckRoundsWith H cur ch claimInit rounds =
    forIn (m := Option) [0:rounds] (cur, ch, claimInit, Array.mkEmpty rounds)
      (fun _ st => do
        let (c', t', α, nextClaim) ← recvSumcheckPolyWith H 2 st.2.2.1 st.1 st.2.1
        pure (ForInStep.yield (c', t', nextClaim, st.2.2.2.push α))) := by
  unfold runSumcheckRoundsWith
  have hfun : (fun (_ : Nat) (st : TwoCursor × V7Challenger × GoldilocksExt5 × Array GoldilocksExt5) => do
        let (c1, c0) ← st.1.readFrontExt5
        let (c2, c2Coeff) ← c1.readFrontExt5
        let c1Coeff := sumcheckRecoverC1 st.2.2.1 c0 c2Coeff
        if !(sumcheckCheckDeg2 st.2.2.1 c0 c1Coeff c2Coeff) then failure
        let t1 := observeTaggedWith H st.2.1 .whirSumcheck (encodeSumcheckRound c0 c2Coeff)
        let (t2, α) ← sampleChallengeExt5With H t1
        pure (ForInStep.yield (c2, t2, sumcheckEvalDeg2 c0 c1Coeff c2Coeff α, st.2.2.2.push α))) =
      (fun (_ : Nat) (st : TwoCursor × V7Challenger × GoldilocksExt5 × Array GoldilocksExt5) => do
        let (c', t', α, nextClaim) ← recvSumcheckPolyWith H 2 st.2.2.1 st.1 st.2.1
        pure (ForInStep.yield (c', t', nextClaim, st.2.2.2.push α))) := by
    funext _ st; exact runSumcheckStep_eq_recvDeg2 H st
  change (forIn (m := Option) [0:rounds] (cur, ch, claimInit, Array.mkEmpty rounds) _ >>= fun x => some x) = _
  rw [hfun]
  cases forIn (m := Option) [0:rounds] (cur, ch, claimInit, Array.mkEmpty rounds)
      (fun _ st => do
        let (c', t', α, nextClaim) ← recvSumcheckPolyWith H 2 st.2.2.1 st.1 st.2.1
        pure (ForInStep.yield (c', t', nextClaim, st.2.2.2.push α))) <;> rfl

/-- Generic `n`-round degree-2 sumcheck loop appending `α_k` to `allAlphas[allLen0 + k]`
(and optionally writing `roundAlphas[k]`), parameterized by `deg = 2`. -/
theorem phase3_scLoop_deg2_append {table : Array PhaseEntry} {pubIo : PubIoMap} {memSize : Nat}
    {tape : FsmTape} {sp : ScheduleParams} {pcs : SubPc}
    {bLoop n allLen0 fuel : Nat} {ch0 : V7Challenger} {pend0 : ChPend} {cl0 : GoldilocksExt5}
    {allAcc0 : Array GoldilocksExt5} {s : FsmState}
    (hs : ScheduleSlices table sp pcs)
    (hpcs : pcs = SubPc.ofOffset sp.off)
    (hslice : PhaseSlice table bLoop (seqEmit bLoop (
      [ iLoadA0 H4MemLayout.i0, iBrEq n (bLoop + 10),
        iStoreImm H4MemLayout.arg0 2, iCall H4MemLayout.raL0 pcs.whirScRnd ] ++
      iStoreIdxFrom H4MemLayout.allAlphas H4MemLayout.allAlphasLen H4MemLayout.ret0 ++
      [ iOp opChStoreA0 H4MemLayout.allAlphasLen 0 1 ] ++
      iIncMemTo H4MemLayout.i0 bLoop)))
    (hnLe : n ≤ 32) (hallLe : allLen0 + n ≤ 32) (hallSz : allAcc0.size = allLen0)
    (hbLt : bLoop + 12 < Goldilocks.order)
    (hst : s.st = bLoop)
    (hf : CoreFrame sp s)
    (hch : ChMemInv ch0 pend0 s)
    (hi0 : (s.mem H4MemLayout.i0).c0 = Goldilocks.ofNat 0)
    (hallLen : (s.mem H4MemLayout.allAlphasLen).c0 = Goldilocks.ofNat allLen0)
    (hcl : s.mem H4MemLayout.claim = cl0)
    (hallMem : MemHasExt5Array s.mem H4MemLayout.allAlphas allAcc0)
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true) :
    ∃ (scBs : ByteArray) (chF : V7Challenger) (alphas : Array GoldilocksExt5)
      (clF : GoldilocksExt5) (f' : Nat) (s' : FsmState),
      alphas.size = n ∧ f' < fuel ∧ s.step < s'.step ∧ s'.st = bLoop + 10 ∧
      (ChStuckOnTape tape ∨
        ∀ (cur : TwoCursor) (rest : ByteArray), HasFrontPrefix cur (scBs ++ rest) →
          runSumcheckRoundsWith blake2bWhirOracle cur (pend0.apply ch0) cl0 n =
            some ({ cur with front := cur.front + scBs.size },
              (if n == 0 then pend0 else .empty).apply chF, clF, alphas) ∧
          HasFrontPrefix { cur with front := cur.front + scBs.size } rest) ∧
      (s'.mem H4MemLayout.allAlphasLen).c0 = Goldilocks.ofNat (allLen0 + n) ∧
      MemHasExt5Array s'.mem H4MemLayout.allAlphas (allAcc0 ++ alphas) ∧
      s'.mem H4MemLayout.claim = clF ∧
      ChMemInv chF (if n == 0 then pend0 else .empty) s' ∧ CoreFrame sp s' ∧
      MemKept s.mem s'.mem (fun a => ChUnchanged a ∧
        a ≠ H4MemLayout.raL0 ∧ a ≠ H4MemLayout.raL1 ∧ a ≠ H4MemLayout.raL2 ∧
        a ≠ H4MemLayout.arg0 ∧ a ≠ H4MemLayout.arg1 ∧ a ≠ H4MemLayout.arg2 ∧
        a ≠ H4MemLayout.ret0 ∧ a ≠ H4MemLayout.tmpSt ∧ a ≠ H4MemLayout.claim ∧
        a ≠ H4MemLayout.i0 ∧ a ≠ H4MemLayout.allAlphasLen ∧
        a ≠ H4MemLayout.t5 ∧ a ≠ H4MemLayout.t6 ∧ a ≠ H4MemLayout.t7 ∧
        a ≠ H4MemLayout.subI0 ∧ a ≠ H4MemLayout.subI2 ∧
        a ≠ H4MemLayout.subT0 ∧ a ≠ H4MemLayout.subT1 ∧ a ≠ H4MemLayout.subT2 ∧
        ¬(H4MemLayout.scCoeffs ≤ a ∧ a < H4MemLayout.scCoeffs + 6) ∧
        ¬(H4MemLayout.allAlphas ≤ a ∧ a < H4MemLayout.allAlphas + 32)) ∧
      runWhirVerFsmFuel table pubIo memSize tape f' s' = some true := by
  obtain ⟨hP1, hI⟩ := phaseSlice_seqEmit_split hslice
  obtain ⟨hP2, hIncAll⟩ := phaseSlice_seqEmit_split hP1
  obtain ⟨hHead, hStAll⟩ := phaseSlice_seqEmit_split hP2
  simp only [List.length_append, List.length_cons, List.length_nil, iStoreIdxFrom_len,
    Nat.reduceAdd] at hStAll hIncAll hI
  let keep : Nat → Prop := fun a => ChUnchanged a ∧
    a ≠ H4MemLayout.raL0 ∧ a ≠ H4MemLayout.raL1 ∧ a ≠ H4MemLayout.raL2 ∧
    a ≠ H4MemLayout.arg0 ∧ a ≠ H4MemLayout.arg1 ∧ a ≠ H4MemLayout.arg2 ∧
    a ≠ H4MemLayout.ret0 ∧ a ≠ H4MemLayout.tmpSt ∧ a ≠ H4MemLayout.claim ∧
    a ≠ H4MemLayout.i0 ∧ a ≠ H4MemLayout.allAlphasLen ∧
    a ≠ H4MemLayout.t5 ∧ a ≠ H4MemLayout.t6 ∧ a ≠ H4MemLayout.t7 ∧
    a ≠ H4MemLayout.subI0 ∧ a ≠ H4MemLayout.subI2 ∧
    a ≠ H4MemLayout.subT0 ∧ a ≠ H4MemLayout.subT1 ∧ a ≠ H4MemLayout.subT2 ∧
    ¬(H4MemLayout.scCoeffs ≤ a ∧ a < H4MemLayout.scCoeffs + 6) ∧
    ¬(H4MemLayout.allAlphas ≤ a ∧ a < H4MemLayout.allAlphas + 32)
  have hloop : ∀ (rem : Nat) (hrem : rem ≤ n) {fL : Nat} {sL : FsmState}
      {chL : V7Challenger} {pendL : ChPend} {clL : GoldilocksExt5} {aAcc : Array GoldilocksExt5},
      sL.st = bLoop → aAcc.size = n - rem →
      CoreFrame sp sL → ChMemInv chL pendL sL →
      (sL.mem H4MemLayout.i0).c0 = Goldilocks.ofNat (n - rem) →
      (sL.mem H4MemLayout.allAlphasLen).c0 = Goldilocks.ofNat (allLen0 + (n - rem)) →
      sL.mem H4MemLayout.claim = clL →
      MemHasExt5Array sL.mem H4MemLayout.allAlphas (allAcc0 ++ aAcc) →
      runWhirVerFsmFuel table pubIo memSize tape fL sL = some true →
      ∃ (bs : ByteArray) (chF : V7Challenger) (aTail : Array GoldilocksExt5)
        (clF : GoldilocksExt5) (fF : Nat) (sF : FsmState),
        aTail.size = rem ∧ fF < fL ∧ sL.step < sF.step ∧ sF.st = bLoop + 10 ∧
        (ChStuckOnTape tape ∨
          ∀ (cur : TwoCursor) (rest : ByteArray), HasFrontPrefix cur (bs ++ rest) →
            forIn (m := Option) [0:rem] (cur, pendL.apply chL, clL, aAcc)
              (fun _ st => do
                let (c', t', α, nextClaim) ← recvSumcheckPolyWith blake2bWhirOracle 2 st.2.2.1 st.1 st.2.1
                pure (ForInStep.yield (c', t', nextClaim, st.2.2.2.push α))) =
              some ({ cur with front := cur.front + bs.size },
                (if rem == 0 then pendL else .empty).apply chF, clF, aAcc ++ aTail) ∧
            HasFrontPrefix { cur with front := cur.front + bs.size } rest) ∧
        (sF.mem H4MemLayout.allAlphasLen).c0 = Goldilocks.ofNat (allLen0 + n) ∧
        MemHasExt5Array sF.mem H4MemLayout.allAlphas (allAcc0 ++ (aAcc ++ aTail)) ∧
        sF.mem H4MemLayout.claim = clF ∧
        ChMemInv chF (if rem == 0 then pendL else .empty) sF ∧ CoreFrame sp sF ∧
        MemKept sL.mem sF.mem keep ∧
        runWhirVerFsmFuel table pubIo memSize tape fF sF = some true := by
    intro rem; induction rem with
    | zero =>
      intro _ fL sL chL pendL clL aAcc hstL _ hfL hchL hi0L hallL hclL hallML hrL
      obtain ⟨_, f1, hf1, hr1⟩ := elim_loadA0_abs (by rw [hstL]; ps_at hHead, 0) (gl_lt_order_of_le_65536 (by decide)) hrL
      obtain ⟨f2, hf2, hr2⟩ := elim_brEq_taken (by ps_at hHead, 1) (by omega)
        (by dsimp only; rw [hi0L, Nat.sub_zero]) hr1
      dsimp only at hr2
      obtain ⟨s2, hs2, hr2⟩ : ∃ s2, s2 = _ ∧ runWhirVerFsmFuel table pubIo memSize tape f2 s2 = some true := ⟨_, rfl, hr2⟩
      exact ⟨ByteArray.empty, chL, #[], clL, f2, s2, rfl, by omega, by rw [hs2]; dsimp only; omega, by rw [hs2],
        Or.inr (fun cur rest hfr => by
          rw [byteArray_empty_append] at hfr; rw [forIn_stdRange_eq_range']
          simpa [ByteArray.size_empty] using hfr),
        (by rw [hs2]; simpa using hallL), (by rw [hs2]; simpa using hallML), (by rw [hs2]; exact hclL),
        chMemInv_mem_congr_core hchL (by rw [hs2]; dsimp only; omega) (fun _ _ => by rw [hs2]),
        coreFrame_of_step hfL (by rw [hs2]; dsimp only; omega) (by rw [hs2]), fun _ _ => by rw [hs2], hr2⟩
    | succ r ih =>
      intro hrle fL sL chL pendL clL aAcc hstL haSz hfL hchL hi0L hallL hclL hallML hrL
      set idx : Nat := n - (r + 1)
      obtain ⟨_, f1, hf1, hr1⟩ := elim_loadA0_abs (by rw [hstL]; ps_at hHead, 0) (gl_lt_order_of_le_65536 (by decide)) hrL
      obtain ⟨f2, hf2, hr2⟩ := elim_brEq_notTaken (by ps_at hHead, 1) (by omega)
        (by dsimp only; rw [hi0L]
            exact gl_ofNat_ne_of_ne (by unfold Goldilocks.order; omega) (by unfold Goldilocks.order; omega) (by omega)) hr1
      obtain ⟨_, f3, hf3, hr3⟩ := elim_storeImm_abs (by ps_at hHead, 2) (gl_lt_order_of_le_65536 (by decide)) hr2; dsimp only at hr3
      obtain ⟨_, f4, hf4, hr4⟩ := elim_storeImm_abs (by ps_at hHead, 3) (gl_lt_order_of_le_65536 (by decide)) hr3; dsimp only at hr4
      obtain ⟨_, trans, ch1, α, cl1, f5, s5, htsz, hf5, hstep5, hst5, hsc1, hret5, hcl5, hch5, hf5', hkept5, hr5⟩ :=
        call_whirScRnd (deg := 2) (claimIn := clL) hs hpcs rfl
          (coreFrame_of_ge_bitrev hfL
            (b2NextHOk_preserved hfL.hnext (by dsimp only; omega) (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide)]))
            (fun a ha => by dsimp only; rw [mw_ne (by omega), mw_ne (by unfold H4MemLayout.raL0 H4MemLayout.arg0 at *; omega)])
            (fun a ha => by dsimp only; rw [mw_ne (by unfold H4MemLayout.bitrevT0 H4MemLayout.raL0 at *; omega),
              mw_ne (by unfold H4MemLayout.bitrevT0 H4MemLayout.arg0 at *; omega)]))
          (chMemInv_mem_congr_core hchL (by dsimp only; omega) (fun a ha => by
            have hcb := chCoreAddr_bounds ha; dsimp only
            rw [mw_ne (by unfold H4MemLayout.raL0; omega), mw_ne (by unfold H4MemLayout.arg0; omega)]))
          (by decide) (by decide) (by dsimp only; rw [mw_ne (by decide), mw_eq]; rfl)
          (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), hclL])
          (by dsimp only; rw [mw_eq]; rfl) (by omega) hr4
      have hkeep5_sc : ∀ a, keep a → s5.mem a = sL.mem a := fun a ha => by
        rw [hkept5 a ⟨ha.1, ha.2.1, ha.2.2.1, ha.2.2.2.1, ha.2.2.2.2.1, ha.2.2.2.2.2.1,
          ha.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.2.2.1,
          ha.2.2.2.2.2.2.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩]
        dsimp only; rw [mw_ne ha.2.1, mw_ne ha.2.2.2.2.1]
      have hall5 : (s5.mem H4MemLayout.allAlphasLen).c0 = Goldilocks.ofNat (allLen0 + idx) := by
        rw [hkept5 _ ⟨chUnchanged_488_572 (by decide) (by decide), by decide, by decide, by decide,
          by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
          by decide, by decide, by decide, by decide, by decide, by decide,
          by unfold H4MemLayout.allAlphasLen H4MemLayout.scCoeffs; omega⟩]
        dsimp only; rw [mw_ne (by decide), mw_ne (by decide), hallL]
      have hall5_n : (s5.mem H4MemLayout.allAlphasLen).c0.toNat = allLen0 + idx := by
        rw [hall5]; exact gl_toNat_ofNat_lt (by unfold Goldilocks.order; omega)
      have hi0_5 : (s5.mem H4MemLayout.i0).c0 = Goldilocks.ofNat idx := by
        rw [hkept5 _ ⟨chUnchanged_488_572 (by decide) (by decide), by decide, by decide, by decide,
          by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
          by decide, by decide, by decide, by decide, by decide, by decide,
          by unfold H4MemLayout.i0 H4MemLayout.scCoeffs; omega⟩]
        dsimp only; rw [mw_ne (by decide), mw_ne (by decide), hi0L]
      obtain ⟨_, f6, hf6, hr6⟩ := elim_loadA0_abs (by rw [hst5]; ps_at hStAll, 0) (gl_lt_order_of_le_65536 (by decide)) hr5
      obtain ⟨_, f7, hf7, hr7⟩ := elim_loadE_abs (by ps_at hStAll, 1) (gl_lt_order_of_le_65536 (by decide)) hr6; dsimp only at hr7
      obtain ⟨_, f8, hf8, hr8⟩ := elim_storeE_idx (by ps_at hStAll, 2)
        (by dsimp only; rw [hall5_n]; unfold H4MemLayout.allAlphas Goldilocks.order; omega) hr7; dsimp only at hr8
      obtain ⟨_, f9, hf9, hr9⟩ := elim_storeA0_abs (by ps_at hIncAll, 0) (gl_lt_order_of_le_65536 (by decide)) hr8; dsimp only at hr9
      obtain ⟨_, f10, hf10, hr10⟩ := elim_incMem (by ps_at hI, 0) (by ps_at hI, 1)
        (gl_lt_order_of_le_65536 (by decide)) hr9; dsimp only at hr10
      have hallM1 : MemHasExt5Array
          (memWrite (memWrite (memWrite s5.mem (H4MemLayout.allAlphas + (s5.mem H4MemLayout.allAlphasLen).c0.toNat) (s5.mem H4MemLayout.ret0))
            H4MemLayout.allAlphasLen (GoldilocksExt5.embed ((s5.mem H4MemLayout.allAlphasLen).c0.add (Goldilocks.ofNat 1))))
            H4MemLayout.i0 (GoldilocksExt5.embed ((memWrite (memWrite s5.mem (H4MemLayout.allAlphas + (s5.mem H4MemLayout.allAlphasLen).c0.toNat) (s5.mem H4MemLayout.ret0))
              H4MemLayout.allAlphasLen (GoldilocksExt5.embed ((s5.mem H4MemLayout.allAlphasLen).c0.add (Goldilocks.ofNat 1))) H4MemLayout.i0).c0.add Goldilocks.one)))
          H4MemLayout.allAlphas (allAcc0 ++ aAcc.push α) := by
        intro k hk
        rw [hall5_n, mw_ne (by unfold H4MemLayout.allAlphas H4MemLayout.i0; omega),
          mw_ne (by unfold H4MemLayout.allAlphas H4MemLayout.allAlphasLen; omega)]
        have hpush : allAcc0 ++ aAcc.push α = (allAcc0 ++ aAcc).push α := Array.push_append.symm
        by_cases hkeq : k = allLen0 + idx
        · subst hkeq; rw [mw_eq, hret5]
          have hszA : (allAcc0 ++ aAcc).size = allLen0 + idx := by simp [hallSz, haSz]
          have : (allAcc0 ++ aAcc.push α)[allLen0 + idx]'hk = α := by
            simp only [hpush, Array.getElem_push, show ¬(allLen0 + idx < (allAcc0 ++ aAcc).size) by omega, ↓reduceDIte]
          exact this.symm
        · have hklt : k < (allAcc0 ++ aAcc).size := by
            simp only [Array.size_append, Array.size_push, hallSz, haSz] at hk ⊢; omega
          rw [mw_ne (by omega)]
          have hget : (allAcc0 ++ aAcc.push α)[k]'hk = (allAcc0 ++ aAcc)[k]'hklt := by
            simp only [hpush, Array.getElem_push_lt hklt]
          rw [hget, hkept5 _ ⟨chUnchanged_ge_616 (by unfold H4MemLayout.allAlphas; omega),
            by unfold H4MemLayout.allAlphas H4MemLayout.raL0; omega, by unfold H4MemLayout.allAlphas H4MemLayout.raL1; omega,
            by unfold H4MemLayout.allAlphas H4MemLayout.raL2; omega, by unfold H4MemLayout.allAlphas H4MemLayout.arg0; omega,
            by unfold H4MemLayout.allAlphas H4MemLayout.arg1; omega, by unfold H4MemLayout.allAlphas H4MemLayout.arg2; omega,
            by unfold H4MemLayout.allAlphas H4MemLayout.ret0; omega, by unfold H4MemLayout.allAlphas H4MemLayout.tmpSt; omega,
            by unfold H4MemLayout.allAlphas H4MemLayout.claim; omega, by unfold H4MemLayout.allAlphas H4MemLayout.t5; omega,
            by unfold H4MemLayout.allAlphas H4MemLayout.t6; omega, by unfold H4MemLayout.allAlphas H4MemLayout.t7; omega,
            by unfold H4MemLayout.allAlphas H4MemLayout.subI0; omega, by unfold H4MemLayout.allAlphas H4MemLayout.subI2; omega,
            by unfold H4MemLayout.allAlphas H4MemLayout.subT0; omega, by unfold H4MemLayout.allAlphas H4MemLayout.subT1; omega,
            by unfold H4MemLayout.allAlphas H4MemLayout.subT2; omega, by unfold H4MemLayout.allAlphas H4MemLayout.scCoeffs; omega⟩]
          dsimp only; rw [mw_ne (by unfold H4MemLayout.allAlphas H4MemLayout.raL0; omega),
            mw_ne (by unfold H4MemLayout.allAlphas H4MemLayout.arg0; omega), hallML k hklt]
      obtain ⟨bsTail, chF, aTail, clF, fF, sF, haTSz, hfF, hstepF, hstF, hforTail, hallLF,
        hallMF, hclF, hchF, hfF', hkeptF, hrF⟩ :=
        ih (by omega) (clL := cl1) rfl (by simp only [Array.size_push]; omega)
          (coreFrame_of_ge_bitrev hf5'
            (b2NextHOk_preserved hf5'.hnext (by dsimp only; omega)
              (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by rw [hall5_n]; unfold H4MemLayout.allAlphas H4MemLayout.b2NextH; omega)]))
            (fun a ha => by dsimp only; rw [mw_ne (by unfold H4MemLayout.raL0 H4MemLayout.i0 at *; omega),
              mw_ne (by unfold H4MemLayout.raL0 H4MemLayout.allAlphasLen at *; omega),
              mw_ne (by rw [hall5_n]; unfold H4MemLayout.raL0 H4MemLayout.allAlphas at *; omega)])
            (fun a ha => by dsimp only; rw [mw_ne (by unfold H4MemLayout.bitrevT0 H4MemLayout.i0 at *; omega),
              mw_ne (by unfold H4MemLayout.bitrevT0 H4MemLayout.allAlphasLen at *; omega),
              mw_ne (by rw [hall5_n]; unfold H4MemLayout.bitrevT0 H4MemLayout.allAlphas at *; omega)]))
          (chMemInv_mem_congr_core hch5 (by dsimp only; omega) (fun a ha => by
            have hcb := chCoreAddr_bounds ha; dsimp only
            rw [mw_ne (by unfold H4MemLayout.i0; omega), mw_ne (by unfold H4MemLayout.allAlphasLen; omega),
              mw_ne (by rw [hall5_n]; unfold H4MemLayout.allAlphas; omega)]))
          (by dsimp only; rw [mw_eq]; dsimp only [GoldilocksExt5.embed]
              rw [mw_ne (by decide), mw_ne (by rw [hall5_n]; unfold H4MemLayout.allAlphas H4MemLayout.i0; omega), hi0_5,
                show Goldilocks.one = Goldilocks.ofNat 1 from rfl, gl_ofNat_add, show idx + 1 = n - r by omega])
          (by dsimp only; rw [mw_ne (by decide), mw_eq]; dsimp only [GoldilocksExt5.embed]
              rw [hall5, gl_ofNat_add, show allLen0 + idx + 1 = allLen0 + (n - r) by omega])
          (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by rw [hall5_n]; unfold H4MemLayout.allAlphas H4MemLayout.claim; omega), hcl5])
          hallM1 hr10
      have hpushAppend : aAcc ++ (#[α] ++ aTail) = aAcc.push α ++ aTail :=
        array_append_cons_eq_push_append aAcc aTail α
      have hchPendF : (if r == 0 then ChPend.empty else ChPend.empty) = ChPend.empty := by
        cases r <;> rfl
      rw [hchPendF] at hchF
      let bs1 := pushExt5Slice trans
      have hbs1Sz : bs1.size = 80 := by rw [pushExt5Slice_size, htsz]
      refine ⟨bs1 ++ bsTail, chF, #[α] ++ aTail, clF, fF, sF, by simp [haTSz]; omega,
        by clear * - hf1 hf2 hf3 hf4 hf5 hf6 hf7 hf8 hf9 hf10 hfF; omega,
        by clear * - hstep5 hstepF; dsimp only at *; omega, hstF, ?_, hallLF,
        by rwa [hpushAppend], hclF, by simpa using hchF, hfF', ?_, hrF⟩
      · rcases hforTail with hst | hfT
        · exact Or.inl hst
        · by_cases hst : ChStuckOnTape tape
          · exact Or.inl hst
          · right; intro cur rest hfr
            rw [ByteArray.append_assoc] at hfr
            rcases hsc1 cur (bsTail ++ rest) hfr with ⟨hrec1, hfr1⟩ | hst1
            · rw [forIn_stdRange_eq_range', List.range'_succ, List.forIn_cons]
              dsimp only; rw [hrec1, option_bind_some, option_pure_bind]; dsimp only
              have htail := hfT { cur with front := cur.front + 80 } rest hfr1
              rw [forIn_stdRange_eq_range', hchPendF] at htail
              dsimp only [ChPend.apply] at htail
              rw [forIn_range'_shift _ r 1, htail.1, hpushAppend]
              have hszEq : cur.front + 80 + bsTail.size = cur.front + (bs1 ++ bsTail).size := by
                rw [ByteArray.size_append, hbs1Sz]; omega
              exact ⟨by rw [hszEq]; rfl, by rw [← hszEq]; exact htail.2⟩
            · exact absurd hst1 hst
      · intro a ha
        have hnotAll : ¬(H4MemLayout.allAlphas ≤ a ∧ a < H4MemLayout.allAlphas + 32) :=
          ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
        rw [hkeptF a ha]; dsimp only
        rw [mw_ne ha.2.2.2.2.2.2.2.2.2.2.1, mw_ne ha.2.2.2.2.2.2.2.2.2.2.2.1,
          mw_ne (by rw [hall5_n]; intro h; exact hnotAll ⟨by clear * - h; omega, by clear * - h hallLe hrle; omega⟩),
          hkeep5_sc a ha]
  obtain ⟨scBs, chF, alphas, clF, fF, sF, haSz, hfF, hstepF, hstF, hforF, hallLF, hallMF,
    hclF, hchF, hfF', hkeptF, hrF⟩ :=
    hloop n (le_refl _) (aAcc := #[]) hst (by simp) hf hch
      (by rwa [Nat.sub_self]) (by rwa [Nat.sub_self, Nat.add_zero]) hcl
      (by simpa using hallMem) hrun
  exact ⟨scBs, chF, alphas, clF, fF, sF, haSz, hfF, hstepF, hstF,
    by rcases hforF with hst | hf'; exact Or.inl hst; exact Or.inr (fun cur rest hfr => by
        rw [runSumcheckRoundsWith_eq_forIn, Array.mkEmpty_eq]
        have h := hf' cur rest hfr; rwa [Array.empty_append] at h),
    hallLF, by simpa using hallMF, hclF, hchF, hfF', hkeptF, hrF⟩

/-! ## 2. Phase 3a (`emitPhase3a`, 37 Instructions) -/

section Phase3ab

variable {table : Array PhaseEntry} {pubIo : PubIoMap} {memSize : Nat} {tape : FsmTape}

/-- First half of `emitPhase3a` (`0..14`): builds `initWhirChallengerMultiWith blake2bWhirOracle sp.p zWhir targets`
via `b2StrInit 0`, `b2PushU32S whirSeedU32`, `b2PushExt5 zWhir`, `b2PushExt5 targets`, `b2StrFin`, `chInitH`. -/
private theorem phase3a_init_ch {sp : ScheduleParams} {pcs : SubPc} {fuel : Nat}
    {root0 : Digest64} {zWhir targets : Array GoldilocksExt5} {s : FsmState}
    (hs : ScheduleSlices table sp pcs)
    (hpcs : pcs = SubPc.ofOffset sp.off)
    (hmIn : 5 ≤ sp.p.logNumRows ∧ sp.p.logNumRows ≤ 28)
    (hseed4 : sp.p.encodeSeedHeader.size % 4 = 0)
    (hseedLe : sp.p.encodeSeedHeader.size ≤ 152)
    (hzSz : zWhir.size = sp.p.logNumRows) (htgtSz : targets.size = 20)
    (hst : s.st = pcs.phase3a)
    (hf : CoreFrame sp s)
    (hroot : MemHasDigestW8 s.mem H4MemLayout.hopRoot0W root0)
    (hzMem : MemHasExt5Array s.mem H4MemLayout.zWhir zWhir)
    (htgtMem : MemHasExt5Array s.mem H4MemLayout.targets targets)
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true) :
    let ch0 := initWhirChallengerMultiWith blake2bWhirOracle sp.p zWhir targets
    ∃ f' s', f' < fuel ∧ s.step < s'.step ∧ s'.st = pcs.phase3a + 15 ∧
      ChMemInv ch0 .empty s' ∧ CoreFrame sp s' ∧
      MemHasDigestW8 s'.mem H4MemLayout.hopRoot0W root0 ∧
      MemHasExt5Array s'.mem H4MemLayout.zWhir zWhir ∧
      MemKept s.mem s'.mem (fun a => 3468 ≤ a) ∧
      runWhirVerFsmFuel table pubIo memSize tape f' s' = some true := by
  intro ch0
  have hb := subPc_ofOffset_bounds sp hpcs
  have h3aLt : pcs.phase3a + 40 < Goldilocks.order := by
    subst hpcs; unfold SubPc.ofOffset ScheduleParams.off; cases sp.isBridged <;> decide
  have hsub := hs.hPhase3a
  -- `0..1`: `b2Dom := 0; call b2StrInit`
  obtain ⟨_, f1, hf1, hr1⟩ := elim_storeImm_abs (by rw [hst]; ps_at hsub, 0) (gl_lt_order_of_le_65536 (by decide)) hrun
  obtain ⟨_, f2, hf2, hr2⟩ := elim_storeImm_abs (by ps_at hsub, 1) (gl_lt_order_of_le_65536 (by decide)) hr1; dsimp only at hr2
  obtain ⟨f3, s3, hf3, hstep3, hst3, hraw3, hnext3, hkept3, hr3⟩ :=
    sub_b2StrInit_spec (domId := 0) hs.hB2StrInit rfl
      (by dsimp only; rw [mw_ne (by decide), mw_eq]; rfl) (by decide)
      (b2NextHOk_preserved hf.hnext (by dsimp only; omega)
        (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide)]))
      (by dsimp only; rw [mw_eq]; rfl) (by omega) hr2
  have hf3' : CoreFrame sp s3 := coreFrame_of_ge_bitrev hf hnext3
    (fun a ha => by rw [hkept3 a (b2StrUnchanged_lt_378 (by unfold H4MemLayout.raL0 at *; omega))]; dsimp only
                    rw [mw_ne (by omega), mw_ne (by unfold H4MemLayout.raL0 H4MemLayout.b2Dom at *; omega)])
    (fun a ha => by rw [hkept3 a (b2StrUnchanged_ge_616 (by unfold H4MemLayout.bitrevT0 at *; omega))]; dsimp only
                    rw [mw_ne (by unfold H4MemLayout.bitrevT0 H4MemLayout.raL0 at *; omega),
                        mw_ne (by unfold H4MemLayout.bitrevT0 H4MemLayout.b2Dom at *; omega)])
  -- `2..4`: `b2PushU32S whirSeedU32 sp.whirU32Len`
  obtain ⟨_, f4, hf4, hr4⟩ := elim_storeImm_abs (by rw [hst3]; ps_at hsub, 2) (gl_lt_order_of_le_65536 (by decide)) hr3
  obtain ⟨_, f5, hf5, hr5⟩ := elim_storeImm_abs (by ps_at hsub, 3) (gl_lt_order_of_le_65536 (by decide)) hr4; dsimp only at hr5
  obtain ⟨_, f6, hf6, hr6⟩ := elim_storeImm_abs (by ps_at hsub, 4) (gl_lt_order_of_le_65536 (by decide)) hr5; dsimp only at hr6
  have hwhirMem : MemHasU32Bytes s3.mem H4MemLayout.whirSeedU32 sp.p.encodeSeedHeader :=
    startupConstsMem_whirSeedU32 hf3'.hsc hseed4 hseedLe
  have hwhirLen : sp.whirU32Len = sp.p.encodeSeedHeader.size / 4 := rfl
  obtain ⟨f7, s7, hf7, hstep7, hst7, hraw7, hnext7, hkept7, hr7⟩ :=
    sub_b2PushU32S_spec (domId := 0) (src := H4MemLayout.whirSeedU32) (acc := ByteArray.empty)
      (bs := sp.p.encodeSeedHeader) hs.hB2PushU32S hs.hB2PushU32 hs.hB2FlushBlk hs.hB2PackU32
      hs.hB2PackW16 rfl
      (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), hf3'.hsc.2.1])
      (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), hf3'.hsc.2.2.1])
      (b2NextHOk_preserved hf3'.hnext (by dsimp only; omega)
        (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide)]))
      (by rcases hraw3 with ⟨q, w, k, hne, hr⟩
          have hk0 : k = 0 := by have := hr.2.2.2.2.1; rw [ByteArray.size_empty] at this; omega
          subst hk0
          exact ⟨q, w, by rcases hne with h | h | h; exact Or.inl h; exact Or.inr h; omega,
            b2StreamRaw_mem_congr hr (fun a ha => by
              dsimp only; rw [mw_ne (by intro h; subst h; exact ha (b2StrUnchanged_lt_378 (by decide))),
                mw_ne (by intro h; subst h; exact ha (b2StrUnchanged_lt_378 (by decide))),
                mw_ne (by intro h; subst h; exact ha (b2StrUnchanged_lt_378 (by decide)))])⟩)
      (by rw [ByteArray.size_empty]; omega)
      (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_eq]; rfl)
      (by dsimp only; rw [mw_ne (by decide), mw_eq, hwhirLen])
      (by unfold H4MemLayout.whirSeedU32 Goldilocks.order; omega)
      ⟨hwhirMem.1, fun i hi => by
        dsimp only; rw [mw_ne (by unfold H4MemLayout.whirSeedU32 H4MemLayout.raL0; omega),
          mw_ne (by unfold H4MemLayout.whirSeedU32 H4MemLayout.arg1; omega),
          mw_ne (by unfold H4MemLayout.whirSeedU32 H4MemLayout.arg0; omega)]
        exact hwhirMem.2 i hi⟩
      (fun k hk => ⟨b2StrUnchanged_lt_378 (by unfold H4MemLayout.whirSeedU32; omega),
        by unfold H4MemLayout.whirSeedU32 H4MemLayout.raL1; omega,
        by unfold H4MemLayout.whirSeedU32 H4MemLayout.raL2; omega,
        by unfold H4MemLayout.whirSeedU32 H4MemLayout.tmpSt; omega,
        by unfold H4MemLayout.whirSeedU32 H4MemLayout.subI0; omega,
        by unfold H4MemLayout.whirSeedU32 H4MemLayout.subT0; omega⟩)
      (by dsimp only; rw [mw_eq]; rfl) (by omega) hb.2.2.2.2.2.2.2.2.2.1 hb.2.2.2.2.2.2.2.2.1
      hb.2.2.2.2.2.2.2.1 hb.2.2.2.2.2.2.1 hr6
  rw [byteArray_empty_append] at hraw7
  have hf7' : CoreFrame sp s7 := coreFrame_of_ge_bitrev hf3' hnext7
    (fun a ha => by
      rw [hkept7 a ⟨b2StrUnchanged_lt_378 (by unfold H4MemLayout.raL0 at *; omega),
        by unfold H4MemLayout.raL0 H4MemLayout.raL1 at *; omega, by unfold H4MemLayout.raL0 H4MemLayout.raL2 at *; omega,
        by unfold H4MemLayout.raL0 H4MemLayout.tmpSt at *; omega, by unfold H4MemLayout.raL0 H4MemLayout.subI0 at *; omega,
        by unfold H4MemLayout.raL0 H4MemLayout.subT0 at *; omega⟩]
      dsimp only; rw [mw_ne (by omega), mw_ne (by unfold H4MemLayout.raL0 H4MemLayout.arg1 at *; omega),
        mw_ne (by unfold H4MemLayout.raL0 H4MemLayout.arg0 at *; omega)])
    (fun a ha => by
      rw [hkept7 a ⟨b2StrUnchanged_ge_616 (by unfold H4MemLayout.bitrevT0 at *; omega),
        by unfold H4MemLayout.bitrevT0 H4MemLayout.raL1 at *; omega, by unfold H4MemLayout.bitrevT0 H4MemLayout.raL2 at *; omega,
        by unfold H4MemLayout.bitrevT0 H4MemLayout.tmpSt at *; omega, by unfold H4MemLayout.bitrevT0 H4MemLayout.subI0 at *; omega,
        by unfold H4MemLayout.bitrevT0 H4MemLayout.subT0 at *; omega⟩]
      dsimp only; rw [mw_ne (by unfold H4MemLayout.bitrevT0 H4MemLayout.raL0 at *; omega),
        mw_ne (by unfold H4MemLayout.bitrevT0 H4MemLayout.arg1 at *; omega),
        mw_ne (by unfold H4MemLayout.bitrevT0 H4MemLayout.arg0 at *; omega)])
  have hkeep7_ge : MemKept s.mem s7.mem (fun a => 616 ≤ a) := fun a ha => by
    rw [hkept7 a ⟨b2StrUnchanged_ge_616 ha, by unfold H4MemLayout.raL1; omega, by unfold H4MemLayout.raL2; omega,
      by unfold H4MemLayout.tmpSt; omega, by unfold H4MemLayout.subI0; omega, by unfold H4MemLayout.subT0; omega⟩]
    dsimp only; rw [mw_ne (by unfold H4MemLayout.raL0; omega), mw_ne (by unfold H4MemLayout.arg1; omega),
      mw_ne (by unfold H4MemLayout.arg0; omega), hkept3 a (b2StrUnchanged_ge_616 ha)]
    dsimp only; rw [mw_ne (by unfold H4MemLayout.raL0; omega), mw_ne (by unfold H4MemLayout.b2Dom; omega)]
  -- `5..7`: `b2PushExt5 zWhir sp.mIn`
  obtain ⟨_, f8, hf8, hr8⟩ := elim_storeImm_abs (by rw [hst7]; ps_at hsub, 5) (gl_lt_order_of_le_65536 (by decide)) hr7
  obtain ⟨_, f9, hf9, hr9⟩ := elim_storeImm_abs (by ps_at hsub, 6) (gl_lt_order_of_le_65536 (by decide)) hr8; dsimp only at hr9
  obtain ⟨_, f10, hf10, hr10⟩ := elim_storeImm_abs (by ps_at hsub, 7) (gl_lt_order_of_le_65536 (by decide)) hr9; dsimp only at hr10
  obtain ⟨f11, s11, hf11, hstep11, hst11, hraw11, hnext11, hkept11, hr11⟩ :=
    sub_b2PushExt5_spec (domId := 0) (src := H4MemLayout.zWhir) (acc := sp.p.encodeSeedHeader)
      (xs := zWhir) hs.hB2PushExt5 hs.hB2PushU32 hs.hB2FlushBlk hs.hB2PackU32 hs.hB2PackW16 rfl
      (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), hf7'.hsc.2.1])
      (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), hf7'.hsc.2.2.1])
      (b2NextHOk_preserved hnext7 (by dsimp only; omega)
        (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide)]))
      (by rcases hraw7 with ⟨q, w, hne, hr⟩
          exact ⟨q, w, hne, b2StreamRaw_mem_congr hr (fun a ha => by
            dsimp only; rw [mw_ne (by intro h; subst h; exact ha (b2StrUnchanged_lt_378 (by decide))),
              mw_ne (by intro h; subst h; exact ha (b2StrUnchanged_lt_378 (by decide))),
              mw_ne (by intro h; subst h; exact ha (b2StrUnchanged_lt_378 (by decide)))])⟩)
      (by omega)
      (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_eq]; rfl)
      (by dsimp only; rw [mw_ne (by decide), mw_eq, hzSz]; rfl)
      (by unfold H4MemLayout.zWhir Goldilocks.order; omega)
      (fun j hj => by dsimp only; rw [mw_ne (by unfold H4MemLayout.zWhir H4MemLayout.raL0; omega),
        mw_ne (by unfold H4MemLayout.zWhir H4MemLayout.arg1; omega),
        mw_ne (by unfold H4MemLayout.zWhir H4MemLayout.arg0; omega),
        hkeep7_ge _ (by unfold H4MemLayout.zWhir; omega), hzMem j hj])
      (fun j _ => ⟨b2StrUnchanged_ge_616 (by unfold H4MemLayout.zWhir; omega),
        by unfold H4MemLayout.zWhir H4MemLayout.raL1; omega, by unfold H4MemLayout.zWhir H4MemLayout.raL2; omega,
        by unfold H4MemLayout.zWhir H4MemLayout.tmpSt; omega, by unfold H4MemLayout.zWhir H4MemLayout.subI0; omega,
        by unfold H4MemLayout.zWhir H4MemLayout.subI1; omega, by unfold H4MemLayout.zWhir H4MemLayout.subT0; omega,
        by unfold H4MemLayout.zWhir H4MemLayout.subT1; omega, by unfold H4MemLayout.zWhir H4MemLayout.subT2; omega⟩)
      (by dsimp only; rw [mw_eq]; rfl) (by omega) hb.2.2.2.2.2.2.2.2.2.2.1 hb.2.2.2.2.2.2.2.2.1
      hb.2.2.2.2.2.2.2.1 hb.2.2.2.2.2.2.1 hr10
  have hf11' : CoreFrame sp s11 := coreFrame_of_ge_bitrev hf7' hnext11
    (fun a ha => by
      rw [hkept11 a ⟨b2StrUnchanged_lt_378 (by unfold H4MemLayout.raL0 at *; omega),
        by unfold H4MemLayout.raL0 H4MemLayout.raL1 at *; omega, by unfold H4MemLayout.raL0 H4MemLayout.raL2 at *; omega,
        by unfold H4MemLayout.raL0 H4MemLayout.tmpSt at *; omega, by unfold H4MemLayout.raL0 H4MemLayout.subI0 at *; omega,
        by unfold H4MemLayout.raL0 H4MemLayout.subI1 at *; omega, by unfold H4MemLayout.raL0 H4MemLayout.subT0 at *; omega,
        by unfold H4MemLayout.raL0 H4MemLayout.subT1 at *; omega, by unfold H4MemLayout.raL0 H4MemLayout.subT2 at *; omega⟩]
      dsimp only; rw [mw_ne (by omega), mw_ne (by unfold H4MemLayout.raL0 H4MemLayout.arg1 at *; omega),
        mw_ne (by unfold H4MemLayout.raL0 H4MemLayout.arg0 at *; omega)])
    (fun a ha => by
      rw [hkept11 a ⟨b2StrUnchanged_ge_616 (by unfold H4MemLayout.bitrevT0 at *; omega),
        by unfold H4MemLayout.bitrevT0 H4MemLayout.raL1 at *; omega, by unfold H4MemLayout.bitrevT0 H4MemLayout.raL2 at *; omega,
        by unfold H4MemLayout.bitrevT0 H4MemLayout.tmpSt at *; omega, by unfold H4MemLayout.bitrevT0 H4MemLayout.subI0 at *; omega,
        by unfold H4MemLayout.bitrevT0 H4MemLayout.subI1 at *; omega, by unfold H4MemLayout.bitrevT0 H4MemLayout.subT0 at *; omega,
        by unfold H4MemLayout.bitrevT0 H4MemLayout.subT1 at *; omega, by unfold H4MemLayout.bitrevT0 H4MemLayout.subT2 at *; omega⟩]
      dsimp only; rw [mw_ne (by unfold H4MemLayout.bitrevT0 H4MemLayout.raL0 at *; omega),
        mw_ne (by unfold H4MemLayout.bitrevT0 H4MemLayout.arg1 at *; omega),
        mw_ne (by unfold H4MemLayout.bitrevT0 H4MemLayout.arg0 at *; omega)])
  have hkeep11_ge : MemKept s.mem s11.mem (fun a => 616 ≤ a) := fun a ha => by
    rw [hkept11 a ⟨b2StrUnchanged_ge_616 ha, by unfold H4MemLayout.raL1; omega, by unfold H4MemLayout.raL2; omega,
      by unfold H4MemLayout.tmpSt; omega, by unfold H4MemLayout.subI0; omega, by unfold H4MemLayout.subI1; omega,
      by unfold H4MemLayout.subT0; omega, by unfold H4MemLayout.subT1; omega, by unfold H4MemLayout.subT2; omega⟩]
    dsimp only; rw [mw_ne (by unfold H4MemLayout.raL0; omega), mw_ne (by unfold H4MemLayout.arg1; omega),
      mw_ne (by unfold H4MemLayout.arg0; omega), hkeep7_ge a ha]
  -- `8..10`: `b2PushExt5 targets 20`
  have hacc11Sz : (zWhir.foldl (fun buf x => x.pushBytes buf) sp.p.encodeSeedHeader).size =
      sp.p.encodeSeedHeader.size + 40 * zWhir.size := by
    have hfold : ∀ (xs : Array GoldilocksExt5) (init : ByteArray),
        (xs.foldl (fun (buf : ByteArray) (x : GoldilocksExt5) => x.pushBytes buf) init).size = init.size + 40 * xs.size := fun xs => by
      refine array_ind (P := fun xs => ∀ (init : ByteArray),
          (xs.foldl (fun (buf : ByteArray) (x : GoldilocksExt5) => x.pushBytes buf) init).size = init.size + 40 * xs.size)
        (fun init => by simp) (fun ys y ih init => by
          rw [Array.foldl_push, pushBytes_ext5_size, ih, Array.size_push]; omega) xs
    exact hfold zWhir sp.p.encodeSeedHeader
  obtain ⟨_, f12, hf12, hr12⟩ := elim_storeImm_abs (by rw [hst11]; ps_at hsub, 8) (gl_lt_order_of_le_65536 (by decide)) hr11
  obtain ⟨_, f13, hf13, hr13⟩ := elim_storeImm_abs (by ps_at hsub, 9) (gl_lt_order_of_le_65536 (by decide)) hr12; dsimp only at hr13
  obtain ⟨_, f14, hf14, hr14⟩ := elim_storeImm_abs (by ps_at hsub, 10) (gl_lt_order_of_le_65536 (by decide)) hr13; dsimp only at hr14
  obtain ⟨f15, s15, hf15, hstep15, hst15, hraw15, hnext15, hkept15, hr15⟩ :=
    sub_b2PushExt5_spec (domId := 0) (src := H4MemLayout.targets)
      (acc := zWhir.foldl (fun buf x => x.pushBytes buf) sp.p.encodeSeedHeader)
      (xs := targets) hs.hB2PushExt5 hs.hB2PushU32 hs.hB2FlushBlk hs.hB2PackU32 hs.hB2PackW16 rfl
      (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), hf11'.hsc.2.1])
      (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), hf11'.hsc.2.2.1])
      (b2NextHOk_preserved hnext11 (by dsimp only; omega)
        (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide)]))
      (by rcases hraw11 with ⟨q, w, hne, hr⟩
          exact ⟨q, w, hne, b2StreamRaw_mem_congr hr (fun a ha => by
            dsimp only; rw [mw_ne (by intro h; subst h; exact ha (b2StrUnchanged_lt_378 (by decide))),
              mw_ne (by intro h; subst h; exact ha (b2StrUnchanged_lt_378 (by decide))),
              mw_ne (by intro h; subst h; exact ha (b2StrUnchanged_lt_378 (by decide)))])⟩)
      (by rw [hacc11Sz, hzSz, htgtSz]; omega)
      (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_eq]; rfl)
      (by dsimp only; rw [mw_ne (by decide), mw_eq, htgtSz])
      (by unfold H4MemLayout.targets Goldilocks.order; omega)
      (fun j hj => by dsimp only; rw [mw_ne (by unfold H4MemLayout.targets H4MemLayout.raL0; omega),
        mw_ne (by unfold H4MemLayout.targets H4MemLayout.arg1; omega),
        mw_ne (by unfold H4MemLayout.targets H4MemLayout.arg0; omega),
        hkeep11_ge _ (by unfold H4MemLayout.targets; omega), htgtMem j hj])
      (fun j _ => ⟨b2StrUnchanged_ge_616 (by unfold H4MemLayout.targets; omega),
        by unfold H4MemLayout.targets H4MemLayout.raL1; omega, by unfold H4MemLayout.targets H4MemLayout.raL2; omega,
        by unfold H4MemLayout.targets H4MemLayout.tmpSt; omega, by unfold H4MemLayout.targets H4MemLayout.subI0; omega,
        by unfold H4MemLayout.targets H4MemLayout.subI1; omega, by unfold H4MemLayout.targets H4MemLayout.subT0; omega,
        by unfold H4MemLayout.targets H4MemLayout.subT1; omega, by unfold H4MemLayout.targets H4MemLayout.subT2; omega⟩)
      (by dsimp only; rw [mw_eq]; rfl) (by omega) hb.2.2.2.2.2.2.2.2.2.2.1 hb.2.2.2.2.2.2.2.2.1
      hb.2.2.2.2.2.2.2.1 hb.2.2.2.2.2.2.1 hr14
  have hf15' : CoreFrame sp s15 := coreFrame_of_ge_bitrev hf11' hnext15
    (fun a ha => by
      rw [hkept15 a ⟨b2StrUnchanged_lt_378 (by unfold H4MemLayout.raL0 at *; omega),
        by unfold H4MemLayout.raL0 H4MemLayout.raL1 at *; omega, by unfold H4MemLayout.raL0 H4MemLayout.raL2 at *; omega,
        by unfold H4MemLayout.raL0 H4MemLayout.tmpSt at *; omega, by unfold H4MemLayout.raL0 H4MemLayout.subI0 at *; omega,
        by unfold H4MemLayout.raL0 H4MemLayout.subI1 at *; omega, by unfold H4MemLayout.raL0 H4MemLayout.subT0 at *; omega,
        by unfold H4MemLayout.raL0 H4MemLayout.subT1 at *; omega, by unfold H4MemLayout.raL0 H4MemLayout.subT2 at *; omega⟩]
      dsimp only; rw [mw_ne (by omega), mw_ne (by unfold H4MemLayout.raL0 H4MemLayout.arg1 at *; omega),
        mw_ne (by unfold H4MemLayout.raL0 H4MemLayout.arg0 at *; omega)])
    (fun a ha => by
      rw [hkept15 a ⟨b2StrUnchanged_ge_616 (by unfold H4MemLayout.bitrevT0 at *; omega),
        by unfold H4MemLayout.bitrevT0 H4MemLayout.raL1 at *; omega, by unfold H4MemLayout.bitrevT0 H4MemLayout.raL2 at *; omega,
        by unfold H4MemLayout.bitrevT0 H4MemLayout.tmpSt at *; omega, by unfold H4MemLayout.bitrevT0 H4MemLayout.subI0 at *; omega,
        by unfold H4MemLayout.bitrevT0 H4MemLayout.subI1 at *; omega, by unfold H4MemLayout.bitrevT0 H4MemLayout.subT0 at *; omega,
        by unfold H4MemLayout.bitrevT0 H4MemLayout.subT1 at *; omega, by unfold H4MemLayout.bitrevT0 H4MemLayout.subT2 at *; omega⟩]
      dsimp only; rw [mw_ne (by unfold H4MemLayout.bitrevT0 H4MemLayout.raL0 at *; omega),
        mw_ne (by unfold H4MemLayout.bitrevT0 H4MemLayout.arg1 at *; omega),
        mw_ne (by unfold H4MemLayout.bitrevT0 H4MemLayout.arg0 at *; omega)])
  -- `11..14`: `call b2StrFin; loadA0 ret0; storeA0 arg0; call chInitH`
  obtain ⟨_, f16, hf16, hr16⟩ := elim_storeImm_abs (by rw [hst15]; ps_at hsub, 11) (gl_lt_order_of_le_65536 (by decide)) hr15
  obtain ⟨hSeed, f17, s17, hf17, hstep17, hst17, hhSeedLt, hb2Seed, hret17, hnext17, hkept17, hr17⟩ :=
    sub_b2StrFin_spec hs.hB2StrFin hs.hB2FlushBlk hs.hB2PackU32 hs.hB2PackW16 rfl
      (by dsimp only; rw [mw_ne (by decide), hf15'.hsc.1])
      (by dsimp only; rw [mw_ne (by decide), hf15'.hsc.2.1])
      (by dsimp only; rw [mw_ne (by decide), hf15'.hsc.2.2.1])
      (b2NextHOk_preserved hnext15 (by dsimp only; omega) (by dsimp only; rw [mw_ne (by decide)]))
      (by rcases hraw15 with ⟨q, w, hne, hr⟩
          exact ⟨q, w, 0, by rcases hne with hq | hw <;> [exact Or.inl hq; exact Or.inr (Or.inl hw)],
            b2StreamRaw_mem_congr hr (fun a ha => by dsimp only; rw [mw_ne (by intro h; subst h; exact ha (b2StrUnchanged_lt_378 (by decide)))])⟩)
      (by dsimp only; rw [mw_eq]; rfl) (by omega) hb.2.2.2.2.2.2.2.2.2.2.2.1
      hb.2.2.2.2.2.2.2.1 hb.2.2.2.2.2.2.1 hr16
  have hf17' : CoreFrame sp s17 := coreFrame_of_ge_bitrev hf15' hnext17
    (fun a ha => by
      rw [hkept17 a ⟨b2StrUnchanged_lt_378 (by unfold H4MemLayout.raL0 at *; omega),
        by unfold H4MemLayout.raL0 H4MemLayout.raL2 at *; omega, by unfold H4MemLayout.raL0 H4MemLayout.tmpSt at *; omega,
        by unfold H4MemLayout.raL0 H4MemLayout.ret0 at *; omega, by unfold H4MemLayout.raL0 H4MemLayout.subI0 at *; omega,
        by unfold H4MemLayout.raL0 H4MemLayout.subT1 at *; omega, by unfold H4MemLayout.raL0 H4MemLayout.subT2 at *; omega⟩]
      dsimp only; rw [mw_ne (by omega)])
    (fun a ha => by
      rw [hkept17 a ⟨b2StrUnchanged_ge_616 (by unfold H4MemLayout.bitrevT0 at *; omega),
        by unfold H4MemLayout.bitrevT0 H4MemLayout.raL2 at *; omega, by unfold H4MemLayout.bitrevT0 H4MemLayout.tmpSt at *; omega,
        by unfold H4MemLayout.bitrevT0 H4MemLayout.ret0 at *; omega, by unfold H4MemLayout.bitrevT0 H4MemLayout.subI0 at *; omega,
        by unfold H4MemLayout.bitrevT0 H4MemLayout.subT1 at *; omega, by unfold H4MemLayout.bitrevT0 H4MemLayout.subT2 at *; omega⟩]
      dsimp only; rw [mw_ne (by unfold H4MemLayout.bitrevT0 H4MemLayout.raL0 at *; omega)])
  obtain ⟨_, f18, hf18, hr18⟩ := elim_loadA0_abs (by rw [hst17]; ps_at hsub, 12) (gl_lt_order_of_le_65536 (by decide)) hr17
  obtain ⟨_, f19, hf19, hr19⟩ := elim_storeA0_abs (by ps_at hsub, 13) (gl_lt_order_of_le_65536 (by decide)) hr18; dsimp only at hr19
  obtain ⟨_, f20, hf20, hr20⟩ := elim_storeImm_abs (by ps_at hsub, 14) (gl_lt_order_of_le_65536 (by decide)) hr19; dsimp only at hr20
  obtain ⟨f21, s21, hf21, hstep21, hst21, hch21, hnext21, hkept21, hr21⟩ :=
    sub_chInitH_spec (hSeed := hSeed) hs.hChInitH hs.hB2UnpackRaw hs.hZeroB2_0To8
      hs.hZeroB2From1 hs.hB2PackW16 rfl
      (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), hf17'.hsc.2.2.1])
      (b2NextHOk_preserved hnext17 (by dsimp only; omega) (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide)]))
      (by dsimp only; rw [mw_ne (by decide), mw_eq]; dsimp only [GoldilocksExt5.embed]
          rw [hret17]; dsimp only [GoldilocksExt5.embed]
          rw [show Goldilocks.ofNat 0 = Goldilocks.zero from rfl, gl_add_zero])
      (by unfold Goldilocks.order; omega)
      (by dsimp only; rw [mw_eq]; rfl) (by omega)
      hb.2.2.2.2.2.2.2.2.2.2.2.2.1 hb.2.2.2.2.2.1 hr20
  have hch21Eq : chInitWith blake2bWhirOracle (pushDigest64 ByteArray.empty (tape.b2Table hSeed))
      .whirAbsorb .whirSqueeze = ch0 := by
    rw [hb2Seed]; rfl
  rw [hch21Eq] at hch21
  have hkeep21_all : ∀ a, ChUnchanged a → B2StrUnchanged a →
      a ≠ H4MemLayout.raL0 → a ≠ H4MemLayout.raL1 → a ≠ H4MemLayout.raL2 →
      a ≠ H4MemLayout.arg0 → a ≠ H4MemLayout.arg1 → a ≠ H4MemLayout.ret0 →
      a ≠ H4MemLayout.tmpSt → a ≠ H4MemLayout.b2Dom →
      a ≠ H4MemLayout.subI0 → a ≠ H4MemLayout.subI1 → a ≠ H4MemLayout.subI2 →
      a ≠ H4MemLayout.subT0 → a ≠ H4MemLayout.subT1 → a ≠ H4MemLayout.subT2 →
      s21.mem a = s.mem a := fun a hcu hbu h0 h1 h2 ha0 ha1 hr hts hd hi0 hi1 hi2 ht0 ht1 ht2 => by
    rw [hkept21 a ⟨hcu, h2, hi2, ht0, ht1, ht2, hts⟩]; dsimp only; rw [mw_ne h0, mw_ne ha0]
    rw [hkept17 a ⟨hbu, h2, hts, hr, hi0, ht1, ht2⟩]; dsimp only; rw [mw_ne h0]
    rw [hkept15 a ⟨hbu, h1, h2, hts, hi0, hi1, ht0, ht1, ht2⟩]; dsimp only; rw [mw_ne h0, mw_ne ha1, mw_ne ha0]
    rw [hkept11 a ⟨hbu, h1, h2, hts, hi0, hi1, ht0, ht1, ht2⟩]; dsimp only; rw [mw_ne h0, mw_ne ha1, mw_ne ha0]
    rw [hkept7 a ⟨hbu, h1, h2, hts, hi0, ht0⟩]; dsimp only; rw [mw_ne h0, mw_ne ha1, mw_ne ha0]
    rw [hkept3 a hbu]; dsimp only; rw [mw_ne h0, mw_ne hd]
  have hf15_lt : f15 < fuel := by clear * - hf1 hf2 hf3 hf4 hf5 hf6 hf7 hf8 hf9 hf10 hf11 hf12 hf13 hf14 hf15; omega
  refine ⟨f21, s21, by clear * - hf15_lt hf16 hf17 hf18 hf19 hf20 hf21; omega,
    by clear * - hstep3 hstep7 hstep11 hstep15 hstep17 hstep21; dsimp only at *; omega,
    hst21, hch21,
    coreFrame_of_ge_bitrev hf17' hnext21
      (fun a ha => by
        rw [hkept21 a ⟨chUnchanged_lt_378 (by unfold H4MemLayout.raL0 at *; omega),
          by unfold H4MemLayout.raL0 H4MemLayout.raL2 at *; omega, by unfold H4MemLayout.raL0 H4MemLayout.subI2 at *; omega,
          by unfold H4MemLayout.raL0 H4MemLayout.subT0 at *; omega, by unfold H4MemLayout.raL0 H4MemLayout.subT1 at *; omega,
          by unfold H4MemLayout.raL0 H4MemLayout.subT2 at *; omega, by unfold H4MemLayout.raL0 H4MemLayout.tmpSt at *; omega⟩]
        dsimp only; rw [mw_ne (by omega), mw_ne (by unfold H4MemLayout.raL0 H4MemLayout.arg0 at *; omega)])
      (fun a ha => by
        rw [hkept21 a ⟨chUnchanged_ge_616 (by unfold H4MemLayout.bitrevT0 at *; omega),
          by unfold H4MemLayout.bitrevT0 H4MemLayout.raL2 at *; omega, by unfold H4MemLayout.bitrevT0 H4MemLayout.subI2 at *; omega,
          by unfold H4MemLayout.bitrevT0 H4MemLayout.subT0 at *; omega, by unfold H4MemLayout.bitrevT0 H4MemLayout.subT1 at *; omega,
          by unfold H4MemLayout.bitrevT0 H4MemLayout.subT2 at *; omega, by unfold H4MemLayout.bitrevT0 H4MemLayout.tmpSt at *; omega⟩]
        dsimp only; rw [mw_ne (by unfold H4MemLayout.bitrevT0 H4MemLayout.raL0 at *; omega),
          mw_ne (by unfold H4MemLayout.bitrevT0 H4MemLayout.arg0 at *; omega)]),
    (fun j hj => by
      rw [hkeep21_all _ (chUnchanged_hopRoot0W hj)
        (by unfold B2StrUnchanged H4MemLayout.hopRoot0W H4MemLayout.b2NextH H4MemLayout.b2IsFirst
              H4MemLayout.b2HPrev H4MemLayout.b2TLo H4MemLayout.b2WCnt H4MemLayout.b2ByteAcc
              H4MemLayout.b2ByteShift H4MemLayout.b2HCur H4MemLayout.b2U32Buf H4MemLayout.b2BlkW; omega)
        (by unfold H4MemLayout.hopRoot0W H4MemLayout.raL0; omega) (by unfold H4MemLayout.hopRoot0W H4MemLayout.raL1; omega)
        (by unfold H4MemLayout.hopRoot0W H4MemLayout.raL2; omega) (by unfold H4MemLayout.hopRoot0W H4MemLayout.arg0; omega)
        (by unfold H4MemLayout.hopRoot0W H4MemLayout.arg1; omega) (by unfold H4MemLayout.hopRoot0W H4MemLayout.ret0; omega)
        (by unfold H4MemLayout.hopRoot0W H4MemLayout.tmpSt; omega) (by unfold H4MemLayout.hopRoot0W H4MemLayout.b2Dom; omega)
        (by unfold H4MemLayout.hopRoot0W H4MemLayout.subI0; omega) (by unfold H4MemLayout.hopRoot0W H4MemLayout.subI1; omega)
        (by unfold H4MemLayout.hopRoot0W H4MemLayout.subI2; omega) (by unfold H4MemLayout.hopRoot0W H4MemLayout.subT0; omega)
        (by unfold H4MemLayout.hopRoot0W H4MemLayout.subT1; omega) (by unfold H4MemLayout.hopRoot0W H4MemLayout.subT2; omega),
        hroot j hj]),
    (fun j hj => by
      rw [hkeep21_all _ (chUnchanged_ge_616 (by unfold H4MemLayout.zWhir; omega))
        (b2StrUnchanged_ge_616 (by unfold H4MemLayout.zWhir; omega))
        (by unfold H4MemLayout.zWhir H4MemLayout.raL0; omega) (by unfold H4MemLayout.zWhir H4MemLayout.raL1; omega)
        (by unfold H4MemLayout.zWhir H4MemLayout.raL2; omega) (by unfold H4MemLayout.zWhir H4MemLayout.arg0; omega)
        (by unfold H4MemLayout.zWhir H4MemLayout.arg1; omega) (by unfold H4MemLayout.zWhir H4MemLayout.ret0; omega)
        (by unfold H4MemLayout.zWhir H4MemLayout.tmpSt; omega) (by unfold H4MemLayout.zWhir H4MemLayout.b2Dom; omega)
        (by unfold H4MemLayout.zWhir H4MemLayout.subI0; omega) (by unfold H4MemLayout.zWhir H4MemLayout.subI1; omega)
        (by unfold H4MemLayout.zWhir H4MemLayout.subI2; omega) (by unfold H4MemLayout.zWhir H4MemLayout.subT0; omega)
        (by unfold H4MemLayout.zWhir H4MemLayout.subT1; omega) (by unfold H4MemLayout.zWhir H4MemLayout.subT2; omega),
        hzMem j hj]),
    (fun a ha => hkeep21_all a (chUnchanged_ge_616 (by omega)) (b2StrUnchanged_ge_616 (by omega))
      (by unfold H4MemLayout.raL0; omega) (by unfold H4MemLayout.raL1; omega) (by unfold H4MemLayout.raL2; omega)
      (by unfold H4MemLayout.arg0; omega) (by unfold H4MemLayout.arg1; omega) (by unfold H4MemLayout.ret0; omega)
      (by unfold H4MemLayout.tmpSt; omega) (by unfold H4MemLayout.b2Dom; omega) (by unfold H4MemLayout.subI0; omega)
      (by unfold H4MemLayout.subI1; omega) (by unfold H4MemLayout.subI2; omega) (by unfold H4MemLayout.subT0; omega)
      (by unfold H4MemLayout.subT1; omega) (by unfold H4MemLayout.subT2; omega)), hr21⟩

/-- **Phase 3a (`emitPhase3a`, 37 instructions) Specification:**
Initializes the WHIR challenger `ch0`, copies & observes `hopRoot0W → curRootW`, samples
`batchGamma`, pushes `DagReg.batchGamma`, pops `DagReg.outWhirInitClaim`, reads 2 base OOD
samples, samples `combRand`, and glues the 2 base OOD claims at `foldStart = 0`, landing at
`pcs.phase3b`! -/
theorem phase3a_spec {sp : ScheduleParams} {pcs : SubPc} {fuel : Nat}
    {root0 : Digest64} {zWhir targets : Array GoldilocksExt5} {s : FsmState}
    (hs : ScheduleSlices table sp pcs)
    (hpcs : pcs = SubPc.ofOffset sp.off)
    (hoodN : sp.oodN = 2)
    (hmIn : 5 ≤ sp.p.logNumRows ∧ sp.p.logNumRows ≤ 28)
    (hseed4 : sp.p.encodeSeedHeader.size % 4 = 0)
    (hseedLe : sp.p.encodeSeedHeader.size ≤ 152)
    (hzSz : zWhir.size = sp.p.logNumRows) (htgtSz : targets.size = 20)
    (hst : s.st = pcs.phase3a)
    (hf : CoreFrame sp s)
    (hroot : MemHasDigestW8 s.mem H4MemLayout.hopRoot0W root0)
    (hzMem : MemHasExt5Array s.mem H4MemLayout.zWhir zWhir)
    (htgtMem : MemHasExt5Array s.mem H4MemLayout.targets targets)
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true) :
    let ch0 := initWhirChallengerMultiWith blake2bWhirOracle sp.p zWhir targets
    let batchedTarget := tape.dagRegs DagReg.outWhirInitClaim
    ∃ (ood0Bs : ByteArray) (ch2 ch3 ch4 : V7Challenger)
      (batchGamma combRand p0 p1 v0 v1 : GoldilocksExt5) (f' : Nat) (s' : FsmState),
      f' < fuel ∧ s.step < s'.step ∧ s'.st = pcs.phase3b ∧
      tape.dagRegs DagReg.batchGamma = batchGamma ∧
      (ChStuckOnTape tape ∨
        (sampleChallengeExt5With blake2bWhirOracle (ch0.observeDigest64 root0) = some (ch2, batchGamma) ∧
         (∀ (cur : TwoCursor) (rest : ByteArray), HasFrontPrefix cur (ood0Bs ++ rest) →
           readOodSamplesWith blake2bWhirOracle cur ch2 2 =
             some ({ cur with front := cur.front + ood0Bs.size }, ch3, #[(p0, v0), (p1, v1)]) ∧
           HasFrontPrefix { cur with front := cur.front + ood0Bs.size } rest) ∧
         sampleChallengeExt5With blake2bWhirOracle ch3 = some (ch4, combRand))) ∧
      ChMemInv ch4 .empty s' ∧ CoreFrame sp s' ∧
      MemHasDigestW8 s'.mem H4MemLayout.curRootW root0 ∧
      MemHasExt5Array s'.mem H4MemLayout.zWhir zWhir ∧
      s'.mem H4MemLayout.batchGamma = batchGamma ∧
      s'.mem H4MemLayout.claim = (batchedTarget.add (combRand.mul v0)).add ((combRand.mul combRand).mul v1) ∧
      (s'.mem H4MemLayout.allAlphasLen).c0 = Goldilocks.ofNat 0 ∧
      GluedMem s'.mem #[{ foldStart := 0, scalar := combRand, point := p0 },
                        { foldStart := 0, scalar := combRand.mul combRand, point := p1 }] ∧
      MemKept s.mem s'.mem (fun a => 3468 ≤ a) ∧
      runWhirVerFsmFuel table pubIo memSize tape f' s' = some true := by
  intro ch0 batchedTarget
  have hb := subPc_ofOffset_bounds sp hpcs
  have h3aLt : pcs.phase3a + 40 < Goldilocks.order := by
    subst hpcs; unfold SubPc.ofOffset ScheduleParams.off; cases sp.isBridged <;> decide
  have h3bEq : pcs.phase3a + 37 = pcs.phase3b := by
    subst hpcs; unfold SubPc.ofOffset; dsimp only; omega
  have hsub := hs.hPhase3a
  obtain ⟨f21, s21, hf21, hstep21, hst21, hch21, hf21', hroot21, hz21, hkp21, hr21⟩ :=
    phase3a_init_ch hs hpcs hmIn hseed4 hseedLe hzSz htgtSz hst hf hroot hzMem htgtMem hrun
  -- `15..17`: `copyW8 hopRoot0W curRootW`
  obtain ⟨_, f22, hf22, hr22⟩ := elim_storeImm_abs (by rw [hst21]; ps_at hsub, 15) (gl_lt_order_of_le_65536 (by decide)) hr21
  obtain ⟨_, f23, hf23, hr23⟩ := elim_storeImm_abs (by ps_at hsub, 16) (gl_lt_order_of_le_65536 (by decide)) hr22; dsimp only at hr23
  obtain ⟨_, f24, hf24, hr24⟩ := elim_storeImm_abs (by ps_at hsub, 17) (gl_lt_order_of_le_65536 (by decide)) hr23; dsimp only at hr24
  obtain ⟨f25, s25, hf25, hstep25, hst25, hcp25, hkept25, hr25⟩ :=
    sub_copyW8_spec (src := H4MemLayout.hopRoot0W) (dst := H4MemLayout.curRootW) hs.hCopyW8 rfl
      (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_eq]; rfl)
      (by dsimp only; rw [mw_ne (by decide), mw_eq]; rfl)
      (by decide) (by decide)
      (fun k hk => ⟨by unfold H4MemLayout.curRootW H4MemLayout.raL0; omega,
        by unfold H4MemLayout.curRootW H4MemLayout.arg0; omega,
        by unfold H4MemLayout.curRootW H4MemLayout.arg1; omega,
        by unfold H4MemLayout.curRootW H4MemLayout.subI0; omega⟩)
      (fun k hk => by unfold H4MemLayout.hopRoot0W H4MemLayout.subI0; omega)
      (fun i hi j hj => by unfold H4MemLayout.curRootW H4MemLayout.hopRoot0W; omega)
      (by dsimp only; rw [mw_eq]; rfl) (by omega) hb.2.2.2.2.1 hr24
  have hcurRoot25 : MemHasDigestW8 s25.mem H4MemLayout.curRootW root0 := fun j hj => by
    rw [hcp25 j hj]; dsimp only
    rw [mw_ne (by unfold H4MemLayout.hopRoot0W H4MemLayout.raL0; omega),
      mw_ne (by unfold H4MemLayout.hopRoot0W H4MemLayout.arg1; omega),
      mw_ne (by unfold H4MemLayout.hopRoot0W H4MemLayout.arg0; omega), hroot21 j hj]
  -- `18..19`: `chObsW8 curRootW`
  obtain ⟨_, f26, hf26, hr26⟩ := elim_storeImm_abs (by rw [hst25]; ps_at hsub, 18) (gl_lt_order_of_le_65536 (by decide)) hr25
  obtain ⟨_, f27, hf27, hr27⟩ := elim_storeImm_abs (by ps_at hsub, 19) (gl_lt_order_of_le_65536 (by decide)) hr26; dsimp only at hr27
  obtain ⟨pend28, f28, s28, hf28, hstep28, hst28, hpend28, hch28, hkept28, hr28⟩ :=
    sub_chObsW8_spec (src := H4MemLayout.curRootW) (ws := digestToRawDig root0) hs.hChObsW8 hs.hCopyW8
      (scheduleSlices_isFailTrap hs) rfl
      (chMemInv_mem_congr_core hch21 (by dsimp only at hstep25 ⊢; omega) (fun a ha => by
        have hcb := chCoreAddr_bounds ha; dsimp only
        rw [mw_ne (by unfold H4MemLayout.raL0; omega), mw_ne (by unfold H4MemLayout.arg0; omega),
          hkept25 a ⟨by unfold H4MemLayout.subI0; omega, by unfold H4MemLayout.curRootW; omega⟩]
        dsimp only; rw [mw_ne (by unfold H4MemLayout.raL0; omega), mw_ne (by unfold H4MemLayout.arg1; omega),
          mw_ne (by unfold H4MemLayout.arg0; omega)]))
      (by dsimp only; rw [mw_ne (by decide), mw_eq]; rfl) (by decide)
      (fun j => by dsimp only; rw [mw_ne (by unfold H4MemLayout.curRootW H4MemLayout.raL0; omega),
        mw_ne (by unfold H4MemLayout.curRootW H4MemLayout.arg0; omega)]; exact hcurRoot25 j.val j.isLt)
      (fun j hj => ⟨by unfold H4MemLayout.curRootW H4MemLayout.chOutPos; omega,
        by unfold H4MemLayout.curRootW H4MemLayout.chOutHalf; omega,
        by unfold H4MemLayout.curRootW H4MemLayout.chPendCnt; omega,
        by unfold H4MemLayout.curRootW H4MemLayout.arg0; omega,
        by unfold H4MemLayout.curRootW H4MemLayout.arg1; omega,
        by unfold H4MemLayout.curRootW H4MemLayout.subI0; omega,
        by unfold H4MemLayout.curRootW H4MemLayout.raL0; omega,
        by unfold H4MemLayout.curRootW H4MemLayout.chPend0W; omega,
        by unfold H4MemLayout.curRootW H4MemLayout.chPend1W; omega⟩)
      (by dsimp only; rw [mw_eq]; rfl) (by omega)
      hb.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hb.2.2.2.1 hb.2.2.2.2.1 hr27
  dsimp only at hpend28; subst hpend28
  -- `20`: `call chSampExt5` → `batchGamma`
  have hf28' : CoreFrame sp s28 := coreFrame_of_ge_bitrev hf21'
    (b2NextHOk_preserved hf21'.hnext (by dsimp only at hstep25 hstep28; omega) (by
      rw [hkept28 _ ⟨by decide, by decide, by decide, by decide, by decide,
        by unfold H4MemLayout.b2NextH H4MemLayout.chPend0W; omega,
        by unfold H4MemLayout.b2NextH H4MemLayout.chPend1W; omega⟩]; dsimp only
      rw [mw_ne (by decide), mw_ne (by decide), hkept25 _ ⟨by decide, by unfold H4MemLayout.b2NextH H4MemLayout.curRootW; omega⟩]
      dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide)]))
    (fun a ha => by
      rw [hkept28 a ⟨by unfold H4MemLayout.raL0 H4MemLayout.chOutPos at *; omega,
        by unfold H4MemLayout.raL0 H4MemLayout.chOutHalf at *; omega,
        by unfold H4MemLayout.raL0 H4MemLayout.chPendCnt at *; omega,
        by unfold H4MemLayout.raL0 H4MemLayout.arg1 at *; omega,
        by unfold H4MemLayout.raL0 H4MemLayout.subI0 at *; omega,
        by unfold H4MemLayout.raL0 H4MemLayout.chPend0W at *; omega,
        by unfold H4MemLayout.raL0 H4MemLayout.chPend1W at *; omega⟩]
      dsimp only; rw [mw_ne (by omega), mw_ne (by unfold H4MemLayout.raL0 H4MemLayout.arg0 at *; omega),
        hkept25 a ⟨by unfold H4MemLayout.raL0 H4MemLayout.subI0 at *; omega, by unfold H4MemLayout.raL0 H4MemLayout.curRootW at *; omega⟩]
      dsimp only; rw [mw_ne (by omega), mw_ne (by unfold H4MemLayout.raL0 H4MemLayout.arg1 at *; omega),
        mw_ne (by unfold H4MemLayout.raL0 H4MemLayout.arg0 at *; omega)])
    (fun a ha => by
      rw [hkept28 a ⟨by unfold H4MemLayout.bitrevT0 H4MemLayout.chOutPos at *; omega,
        by unfold H4MemLayout.bitrevT0 H4MemLayout.chOutHalf at *; omega,
        by unfold H4MemLayout.bitrevT0 H4MemLayout.chPendCnt at *; omega,
        by unfold H4MemLayout.bitrevT0 H4MemLayout.arg1 at *; omega,
        by unfold H4MemLayout.bitrevT0 H4MemLayout.subI0 at *; omega,
        by unfold H4MemLayout.bitrevT0 H4MemLayout.chPend0W at *; omega,
        by unfold H4MemLayout.bitrevT0 H4MemLayout.chPend1W at *; omega⟩]
      dsimp only; rw [mw_ne (by unfold H4MemLayout.bitrevT0 H4MemLayout.raL0 at *; omega),
        mw_ne (by unfold H4MemLayout.bitrevT0 H4MemLayout.arg0 at *; omega),
        hkept25 a ⟨by unfold H4MemLayout.bitrevT0 H4MemLayout.subI0 at *; omega, by unfold H4MemLayout.bitrevT0 H4MemLayout.curRootW at *; omega⟩]
      dsimp only; rw [mw_ne (by unfold H4MemLayout.bitrevT0 H4MemLayout.raL0 at *; omega),
        mw_ne (by unfold H4MemLayout.bitrevT0 H4MemLayout.arg1 at *; omega),
        mw_ne (by unfold H4MemLayout.bitrevT0 H4MemLayout.arg0 at *; omega)])
  obtain ⟨_, f29, hf29, hr29⟩ := elim_storeImm_abs (by rw [hst28]; ps_at hsub, 20) (gl_lt_order_of_le_65536 (by decide)) hr28
  obtain ⟨_, ch2, batchGamma, f30, s30, hf30, hstep30, hst30, hsampBG, hret30, hch30, hf30', hkept30, hr30⟩ :=
    call_chSampExt5 hs hpcs rfl
      (coreFrame_of_ge_bitrev hf28'
        (b2NextHOk_preserved hf28'.hnext (by dsimp only; omega) (by dsimp only; rw [mw_ne (by decide)]))
        (fun a ha => by dsimp only; rw [mw_ne (by omega)])
        (fun a ha => by dsimp only; rw [mw_ne (by unfold H4MemLayout.bitrevT0 H4MemLayout.raL0 at *; omega)]))
      (chMemInv_mem_congr_core hch28 (by dsimp only; omega) (fun a ha => by
        have hcb := chCoreAddr_bounds ha; dsimp only; rw [mw_ne (by unfold H4MemLayout.raL0; omega)]))
      (by dsimp only; rw [mw_eq]; rfl) (by omega) hr29
  have hpendObs : (ChPend.one (digestToRawDig root0)).apply ch0 = ch0.observeDigest64 root0 := by
    unfold ChPend.apply; dsimp only; rw [rawDigToDigest_digestToRawDig]
  rw [hpendObs] at hsampBG
  -- `21..30`: `batchGamma := ret0; dagPush batchGamma; dagPop outWhirInitClaim; claim := e; gluedCnt := 0; allAlphasLen := 0; call sampReadOod`
  have hj0_n : (Goldilocks.ofNat 0).toNat = 0 := gl_toNat_ofNat_lt (by decide)
  obtain ⟨_, f31, hf31, hr31⟩ := elim_loadE_abs (by rw [hst30]; ps_at hsub, 21) (gl_lt_order_of_le_65536 (by decide)) hr30
  obtain ⟨_, f32, hf32, hr32⟩ := elim_storeE_abs (by ps_at hsub, 22) (gl_lt_order_of_le_65536 (by decide)) hr31; dsimp only at hr32
  obtain ⟨f33, hf33, hr33⟩ := elim_setA0 (by ps_at hsub, 23) hr32; dsimp only at hr33
  obtain ⟨f34, hf34, hr34⟩ := elim_movJ (by ps_at hsub, 24) hr33; dsimp only at hr34
  obtain ⟨hdagBG, f35, hf35, hr35⟩ := elim_dagPush (by ps_at hsub, 25) (by dsimp only; rw [hj0_n]; decide) hr34
  dsimp only at hdagBG hr35; rw [hj0_n, Nat.add_zero, hret30] at hdagBG
  obtain ⟨f36, hf36, hr36⟩ := elim_dagPop (by ps_at hsub, 26) (by dsimp only; rw [hj0_n]; decide) hr35; dsimp only at hr36
  obtain ⟨_, f37, hf37, hr37⟩ := elim_storeE_abs (by ps_at hsub, 27) (gl_lt_order_of_le_65536 (by decide)) hr36; dsimp only at hr37
  obtain ⟨_, f38, hf38, hr38⟩ := elim_storeImm_abs (by ps_at hsub, 28) (gl_lt_order_of_le_65536 (by decide)) hr37; dsimp only at hr38
  obtain ⟨_, f39, hf39, hr39⟩ := elim_storeImm_abs (by ps_at hsub, 29) (gl_lt_order_of_le_65536 (by decide)) hr38; dsimp only at hr39
  obtain ⟨_, f40, hf40, hr40⟩ := elim_storeImm_abs (by ps_at hsub, 30) (gl_lt_order_of_le_65536 (by decide)) hr39; dsimp only at hr40
  have hnot5_30 : ∀ a, a ≠ H4MemLayout.batchGamma → a ≠ H4MemLayout.claim →
      a ≠ H4MemLayout.gluedCnt → a ≠ H4MemLayout.allAlphasLen → a ≠ H4MemLayout.raL0 →
      ∀ (v1 v2 v3 v4 v5 : GoldilocksExt5),
      memWrite (memWrite (memWrite (memWrite (memWrite s30.mem H4MemLayout.batchGamma v1)
        H4MemLayout.claim v2) H4MemLayout.gluedCnt v3) H4MemLayout.allAlphasLen v4)
        H4MemLayout.raL0 v5 a = s30.mem a := fun a h1 h2 h3 h4 h5 _ _ _ _ _ => by
    rw [mw_ne h5, mw_ne h4, mw_ne h3, mw_ne h2, mw_ne h1]
  have hf30_lt : f30 < fuel := by clear * - hf21 hf22 hf23 hf24 hf25 hf26 hf27 hf28 hf29 hf30; omega
  obtain ⟨_, p0, p1, v0, v1, chOod, pendOod, f41, s41, hf41, hstep41, hst41, hoodSpec,
    hp0_41, hp1_41, hv0_41, hv1_41, hch41, hnext41, hkept41, hr41⟩ :=
    sub_sampReadOod_spec hs.hSampReadOod hs.hReadExt5 hs.hChObsExt5 hs.hSoteFlush hs.hB2UnpackRaw
      hs.hChObsW8 hs.hCopyW8 hs.hChSampExt5 hs.hChFlushRaw hs.hB2PackW16 hs.hZeroB2From1
      hs.hZeroB2_0To8 hs.hChRefillRaw (scheduleSlices_isFailTrap hs)
      hb.1 hb.2.1 hb.2.2.1 hoodN rfl
      (by dsimp only; rw [hnot5_30 _ (by decide) (by decide) (by decide) (by decide) (by decide), hf30'.hsc.1])
      (by dsimp only; rw [hnot5_30 _ (by decide) (by decide) (by decide) (by decide) (by decide), hf30'.hsc.2.2.1])
      (b2NextHOk_preserved hf30'.hnext (by dsimp only; omega)
        (by dsimp only; exact hnot5_30 _ (by decide) (by decide) (by decide) (by decide) (by decide) _ _ _ _ _))
      (chMemInv_mem_congr_core hch30 (by dsimp only; omega) (fun a ha => by
        have hcb := chCoreAddr_bounds ha; dsimp only
        exact hnot5_30 a (by unfold H4MemLayout.batchGamma; omega) (by unfold H4MemLayout.claim; omega)
          (by unfold H4MemLayout.gluedCnt; omega) (by unfold H4MemLayout.allAlphasLen; omega)
          (by unfold H4MemLayout.raL0; omega) _ _ _ _ _))
      (by dsimp only; rw [mw_eq]; rfl) (by omega)
      hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      hb.2.2.2.2.2.1 hb.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hb.2.2.2.1 hb.2.2.2.2.1
      hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hr40
  have hf41' : CoreFrame sp s41 := coreFrame_of_ge_bitrev hf30' hnext41
    (fun a ha => by
      rw [hkept41 a ⟨chUnchanged_lt_378 (by unfold H4MemLayout.raL0 at *; omega),
        by omega, by unfold H4MemLayout.raL0 H4MemLayout.raL1 at *; omega,
        by unfold H4MemLayout.raL0 H4MemLayout.raL2 at *; omega, by unfold H4MemLayout.raL0 H4MemLayout.arg0 at *; omega,
        by unfold H4MemLayout.raL0 H4MemLayout.arg1 at *; omega, by unfold H4MemLayout.raL0 H4MemLayout.arg2 at *; omega,
        by unfold H4MemLayout.raL0 H4MemLayout.ret0 at *; omega, by unfold H4MemLayout.raL0 H4MemLayout.tmpSt at *; omega,
        by unfold H4MemLayout.raL0 H4MemLayout.t6 at *; omega, by unfold H4MemLayout.raL0 H4MemLayout.t7 at *; omega,
        by unfold H4MemLayout.raL0 H4MemLayout.subI0 at *; omega, by unfold H4MemLayout.raL0 H4MemLayout.subI2 at *; omega,
        by unfold H4MemLayout.raL0 H4MemLayout.subT0 at *; omega, by unfold H4MemLayout.raL0 H4MemLayout.subT1 at *; omega,
        by unfold H4MemLayout.raL0 H4MemLayout.subT2 at *; omega, by unfold H4MemLayout.raL0 H4MemLayout.oodPts at *; omega,
        by unfold H4MemLayout.raL0 H4MemLayout.oodVals at *; omega⟩]
      dsimp only; exact hnot5_30 a (by unfold H4MemLayout.raL0 H4MemLayout.batchGamma at *; omega)
        (by unfold H4MemLayout.raL0 H4MemLayout.claim at *; omega)
        (by unfold H4MemLayout.raL0 H4MemLayout.gluedCnt at *; omega)
        (by unfold H4MemLayout.raL0 H4MemLayout.allAlphasLen at *; omega) (by omega) _ _ _ _ _)
    (fun a ha => by
      rw [hkept41 a ⟨chUnchanged_ge_616 (by unfold H4MemLayout.bitrevT0 at *; omega),
        by unfold H4MemLayout.bitrevT0 H4MemLayout.raL0 at *; omega, by unfold H4MemLayout.bitrevT0 H4MemLayout.raL1 at *; omega,
        by unfold H4MemLayout.bitrevT0 H4MemLayout.raL2 at *; omega, by unfold H4MemLayout.bitrevT0 H4MemLayout.arg0 at *; omega,
        by unfold H4MemLayout.bitrevT0 H4MemLayout.arg1 at *; omega, by unfold H4MemLayout.bitrevT0 H4MemLayout.arg2 at *; omega,
        by unfold H4MemLayout.bitrevT0 H4MemLayout.ret0 at *; omega, by unfold H4MemLayout.bitrevT0 H4MemLayout.tmpSt at *; omega,
        by unfold H4MemLayout.bitrevT0 H4MemLayout.t6 at *; omega, by unfold H4MemLayout.bitrevT0 H4MemLayout.t7 at *; omega,
        by unfold H4MemLayout.bitrevT0 H4MemLayout.subI0 at *; omega, by unfold H4MemLayout.bitrevT0 H4MemLayout.subI2 at *; omega,
        by unfold H4MemLayout.bitrevT0 H4MemLayout.subT0 at *; omega, by unfold H4MemLayout.bitrevT0 H4MemLayout.subT1 at *; omega,
        by unfold H4MemLayout.bitrevT0 H4MemLayout.subT2 at *; omega, by unfold H4MemLayout.bitrevT0 H4MemLayout.oodPts at *; omega,
        by unfold H4MemLayout.bitrevT0 H4MemLayout.oodVals at *; omega⟩]
      dsimp only; exact hnot5_30 a (by unfold H4MemLayout.bitrevT0 H4MemLayout.batchGamma at *; omega)
        (by unfold H4MemLayout.bitrevT0 H4MemLayout.claim at *; omega)
        (by unfold H4MemLayout.bitrevT0 H4MemLayout.gluedCnt at *; omega)
        (by unfold H4MemLayout.bitrevT0 H4MemLayout.allAlphasLen at *; omega)
        (by unfold H4MemLayout.bitrevT0 H4MemLayout.raL0 at *; omega) _ _ _ _ _)
  -- `31..36`: `call chSampExt5` → `combRand`, `crPow := combRand`, `arg0 := 0; call glueOod`
  obtain ⟨_, f42, hf42, hr42⟩ := elim_storeImm_abs (by rw [hst41]; ps_at hsub, 31) (gl_lt_order_of_le_65536 (by decide)) hr41
  obtain ⟨_, ch4, combRand, f43, s43, hf43, hstep43, hst43, hsampCR, hret43, hch43, hf43', hkept43, hr43⟩ :=
    call_chSampExt5 hs hpcs rfl
      (coreFrame_of_ge_bitrev hf41'
        (b2NextHOk_preserved hf41'.hnext (by dsimp only; omega) (by dsimp only; rw [mw_ne (by decide)]))
        (fun a ha => by dsimp only; rw [mw_ne (by omega)])
        (fun a ha => by dsimp only; rw [mw_ne (by unfold H4MemLayout.bitrevT0 H4MemLayout.raL0 at *; omega)]))
      (chMemInv_mem_congr_core hch41 (by dsimp only; omega) (fun a ha => by
        have hcb := chCoreAddr_bounds ha; dsimp only; rw [mw_ne (by unfold H4MemLayout.raL0; omega)]))
      (by dsimp only; rw [mw_eq]; rfl) (by omega) hr42
  obtain ⟨_, f44, hf44, hr44⟩ := elim_loadE_abs (by rw [hst43]; ps_at hsub, 32) (gl_lt_order_of_le_65536 (by decide)) hr43
  obtain ⟨_, f45, hf45, hr45⟩ := elim_storeE_abs (by ps_at hsub, 33) (gl_lt_order_of_le_65536 (by decide)) hr44; dsimp only at hr45
  obtain ⟨_, f46, hf46, hr46⟩ := elim_storeE_abs (by ps_at hsub, 34) (gl_lt_order_of_le_65536 (by decide)) hr45; dsimp only at hr46
  obtain ⟨_, f47, hf47, hr47⟩ := elim_storeImm_abs (by ps_at hsub, 35) (gl_lt_order_of_le_65536 (by decide)) hr46; dsimp only at hr47
  obtain ⟨_, f48, hf48, hr48⟩ := elim_storeImm_abs (by ps_at hsub, 36) (gl_lt_order_of_le_65536 (by decide)) hr47; dsimp only at hr48
  have hkeep43_41 : ∀ a, ChUnchanged a → a ≠ H4MemLayout.raL0 → a ≠ H4MemLayout.raL1 →
      a ≠ H4MemLayout.raL2 → a ≠ H4MemLayout.ret0 → a ≠ H4MemLayout.tmpSt →
      a ≠ H4MemLayout.subI0 → a ≠ H4MemLayout.subI2 →
      a ≠ H4MemLayout.subT0 → a ≠ H4MemLayout.subT1 → a ≠ H4MemLayout.subT2 →
      s43.mem a = s41.mem a := fun a hc h0 h1 h2 hr hts hi0 hi2 ht0 ht1 ht2 => by
    rw [hkept43 a ⟨hc, h1, h2, hr, hts, hi0, hi2, ht0, ht1, ht2⟩]; dsimp only; rw [mw_ne h0]
  have hglCnt43 : (s43.mem H4MemLayout.gluedCnt).c0 = Goldilocks.ofNat 0 := by
    rw [hkeep43_41 _ (chUnchanged_488_572 (by decide) (by decide)) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hkept41 _ ⟨chUnchanged_488_572 (by decide) (by decide), by decide, by decide, by decide, by decide,
        by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
        by decide, by decide, by unfold H4MemLayout.gluedCnt H4MemLayout.oodPts; omega,
        by unfold H4MemLayout.gluedCnt H4MemLayout.oodVals; omega⟩]
    dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_eq]; rfl
  have hcl43 : s43.mem H4MemLayout.claim = batchedTarget := by
    rw [hkeep43_41 _ (chUnchanged_488_572 (by decide) (by decide)) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hkept41 _ ⟨chUnchanged_488_572 (by decide) (by decide), by decide, by decide, by decide, by decide,
        by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
        by decide, by decide, by unfold H4MemLayout.claim H4MemLayout.oodPts; omega,
        by unfold H4MemLayout.claim H4MemLayout.oodVals; omega⟩]
    dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_eq, hj0_n]; rfl
  have hnot4_43 : ∀ a, a ≠ H4MemLayout.combRand → a ≠ H4MemLayout.crPow →
      a ≠ H4MemLayout.arg0 → a ≠ H4MemLayout.raL0 → ∀ (v1 v2 v3 v4 : GoldilocksExt5),
      memWrite (memWrite (memWrite (memWrite s43.mem H4MemLayout.combRand v1)
        H4MemLayout.crPow v2) H4MemLayout.arg0 v3) H4MemLayout.raL0 v4 a = s43.mem a := fun a h1 h2 h3 h4 _ _ _ _ => by
    rw [mw_ne h4, mw_ne h3, mw_ne h2, mw_ne h1]
  obtain ⟨f49, s49, hf49, hstep49, hst49, hglCnt49, hgc0, hgc1, hgy0, hgy1, hgs0, hgs1, hcl49, _, hkept49, hr49⟩ :=
    sub_glueOod_spec (cnt := 0) (foldStart := 0) (p0 := p0) (p1 := p1) (v0 := v0) (v1 := v1)
      (claimIn := batchedTarget) (crIn := combRand) (combR := combRand) hs.hGlueOod hoodN rfl
      (by dsimp only; rw [hnot4_43 _ (by decide) (by decide) (by decide) (by decide), hglCnt43])
      (by decide)
      (by dsimp only; rw [mw_ne (by decide), mw_eq])
      (by dsimp only; rw [hnot4_43 _ (by decide) (by decide) (by decide) (by decide),
          hkeep43_41 _ (chUnchanged_ge_616 (by decide)) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hp0_41])
      (by dsimp only; rw [hnot4_43 _ (by decide) (by decide) (by decide) (by decide),
          hkeep43_41 _ (chUnchanged_ge_616 (by decide)) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hp1_41])
      (by dsimp only; rw [hnot4_43 _ (by decide) (by decide) (by decide) (by decide),
          hkeep43_41 _ (chUnchanged_ge_616 (by decide)) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hv0_41])
      (by dsimp only; rw [hnot4_43 _ (by decide) (by decide) (by decide) (by decide),
          hkeep43_41 _ (chUnchanged_ge_616 (by decide)) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hv1_41])
      (by dsimp only; rw [hnot4_43 _ (by decide) (by decide) (by decide) (by decide), hcl43])
      (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_eq, hret43])
      (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_eq, hret43])
      (by dsimp only; rw [mw_eq]; rfl) (by omega) hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hr48
  have hkeep49_43 : ∀ a, a ≠ H4MemLayout.subI0 → a ≠ H4MemLayout.gluedCnt → a ≠ H4MemLayout.claim →
      a ≠ H4MemLayout.crPow → a ≠ H4MemLayout.combRand → a ≠ H4MemLayout.arg0 → a ≠ H4MemLayout.raL0 →
      a < H4MemLayout.gluedCoeff → s49.mem a = s43.mem a := fun a h1 h2 h3 h4 h5 h6 h7 hlt => by
    rw [hkept49 a ⟨h1, h2, h3, h4, by omega, by omega,
      by unfold H4MemLayout.gluedY H4MemLayout.gluedCoeff H4MemLayout.maxGlued at *; omega,
      by unfold H4MemLayout.gluedY H4MemLayout.gluedCoeff H4MemLayout.maxGlued at *; omega,
      by unfold H4MemLayout.gluedStart H4MemLayout.gluedY H4MemLayout.gluedCoeff H4MemLayout.maxGlued at *; omega,
      by unfold H4MemLayout.gluedStart H4MemLayout.gluedY H4MemLayout.gluedCoeff H4MemLayout.maxGlued at *; omega⟩]
    dsimp only; exact hnot4_43 a h5 h4 h6 h7 _ _ _ _
  have hclComm : (batchedTarget.add (v0.mul combRand)).add (v1.mul (combRand.mul combRand)) =
      (batchedTarget.add (combRand.mul v0)).add ((combRand.mul combRand).mul v1) := by
    apply toModel_injective; simp only [ext5_toModel_add, ext5_toModel_mul]; ring
  have hf41_lt : f41 < fuel := by clear * - hf30_lt hf31 hf32 hf33 hf34 hf35 hf36 hf37 hf38 hf39 hf40 hf41; omega
  refine ⟨v0.pushBytes ByteArray.empty ++ v1.pushBytes ByteArray.empty, ch2, pendOod.apply chOod, ch4,
    batchGamma, combRand, p0, p1, v0, v1, f49, s49,
    by clear * - hf41_lt hf42 hf43 hf44 hf45 hf46 hf47 hf48 hf49; omega,
    by clear * - hstep21 hstep25 hstep28 hstep30 hstep41 hstep43 hstep49; dsimp only at *; omega,
    by rw [hst49]; omega, hdagBG, ?_, ?_, ?_, ?_, ?_, ?_, by rw [hcl49, hclComm], ?_, ?_, ?_, hr49⟩
  · rcases hsampBG with hbg | hst
    · rcases hsampCR with hcr | hst
      · by_cases hst : ChStuckOnTape tape
        · exact Or.inl hst
        · right; refine ⟨hbg, fun cur rest hfr => ?_, hcr⟩
          have hsz80 : (v0.pushBytes ByteArray.empty ++ v1.pushBytes ByteArray.empty).size = 80 := by
            rw [ByteArray.size_append, pushBytes_ext5_size, pushBytes_ext5_size]; rfl
          rcases hoodSpec cur rest hfr with ⟨hro, hfr2⟩ | hst2
          · rw [hsz80]; exact ⟨by simpa [ChPend.apply] using hro, hfr2⟩
          · exact absurd hst2 hst
      · exact Or.inl hst
    · exact Or.inl hst
  · exact chMemInv_mem_congr_core hch43 (by dsimp only at hstep49; omega) (fun a ha => by
      have hcb := chCoreAddr_bounds ha
      exact hkeep49_43 a (by unfold H4MemLayout.subI0; omega) (by unfold H4MemLayout.gluedCnt; omega)
        (by unfold H4MemLayout.claim; omega) (by unfold H4MemLayout.crPow; omega)
        (by unfold H4MemLayout.combRand; omega) (by unfold H4MemLayout.arg0; omega)
        (by unfold H4MemLayout.raL0; omega) (by unfold H4MemLayout.gluedCoeff; omega))
  · exact coreFrame_preserved hf43'
      (b2NextHOk_preserved hf43'.hnext (by dsimp only at hstep49; omega)
        (hkeep49_43 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)))
      (fun a ha => hkeep49_43 a (by unfold H4MemLayout.raL0 H4MemLayout.subI0 at *; omega)
        (by unfold H4MemLayout.raL0 H4MemLayout.gluedCnt at *; omega)
        (by unfold H4MemLayout.raL0 H4MemLayout.claim at *; omega)
        (by unfold H4MemLayout.raL0 H4MemLayout.crPow at *; omega)
        (by unfold H4MemLayout.raL0 H4MemLayout.combRand at *; omega)
        (by unfold H4MemLayout.raL0 H4MemLayout.arg0 at *; omega) (by omega)
        (by unfold H4MemLayout.raL0 H4MemLayout.gluedCoeff at *; omega))
      (fun a ha => hkeep49_43 a (by unfold H4MemLayout.bitrevT0 H4MemLayout.subI0 at *; omega)
        (by unfold H4MemLayout.bitrevT0 H4MemLayout.gluedCnt at *; omega)
        (by unfold H4MemLayout.bitrevT0 H4MemLayout.claim at *; omega)
        (by unfold H4MemLayout.bitrevT0 H4MemLayout.crPow at *; omega)
        (by unfold H4MemLayout.bitrevT0 H4MemLayout.combRand at *; omega)
        (by unfold H4MemLayout.bitrevT0 H4MemLayout.arg0 at *; omega)
        (by unfold H4MemLayout.bitrevT0 H4MemLayout.raL0 at *; omega)
        (by unfold H4MemLayout.bitrevT3 H4MemLayout.gluedCoeff at *; omega))
      (fun a ha => by
        have hnd3468 := nodes_ge_3468 sp.L
        rw [hkept49 a ⟨by unfold H4MemLayout.subI0; omega, by unfold H4MemLayout.gluedCnt; omega,
          by unfold H4MemLayout.claim; omega, by unfold H4MemLayout.crPow; omega,
          by unfold H4MemLayout.gluedCoeff; omega, by unfold H4MemLayout.gluedCoeff; omega,
          by unfold H4MemLayout.gluedY H4MemLayout.gluedCoeff H4MemLayout.maxGlued; omega,
          by unfold H4MemLayout.gluedY H4MemLayout.gluedCoeff H4MemLayout.maxGlued; omega,
          by unfold H4MemLayout.gluedStart H4MemLayout.gluedY H4MemLayout.gluedCoeff H4MemLayout.maxGlued; omega,
          by unfold H4MemLayout.gluedStart H4MemLayout.gluedY H4MemLayout.gluedCoeff H4MemLayout.maxGlued; omega⟩]
        dsimp only; exact hnot4_43 a (by unfold H4MemLayout.combRand; omega) (by unfold H4MemLayout.crPow; omega)
          (by unfold H4MemLayout.arg0; omega) (by unfold H4MemLayout.raL0; omega) _ _ _ _)
  · intro j hj
    rw [hkeep49_43 _ (by unfold H4MemLayout.curRootW H4MemLayout.subI0; omega)
      (by unfold H4MemLayout.curRootW H4MemLayout.gluedCnt; omega) (by unfold H4MemLayout.curRootW H4MemLayout.claim; omega)
      (by unfold H4MemLayout.curRootW H4MemLayout.crPow; omega) (by unfold H4MemLayout.curRootW H4MemLayout.combRand; omega)
      (by unfold H4MemLayout.curRootW H4MemLayout.arg0; omega) (by unfold H4MemLayout.curRootW H4MemLayout.raL0; omega)
      (by unfold H4MemLayout.curRootW H4MemLayout.gluedCoeff; omega),
      hkeep43_41 _ (chUnchanged_432_455 (by unfold H4MemLayout.curRootW; omega) (by unfold H4MemLayout.curRootW; omega))
        (by unfold H4MemLayout.curRootW H4MemLayout.raL0; omega) (by unfold H4MemLayout.curRootW H4MemLayout.raL1; omega)
        (by unfold H4MemLayout.curRootW H4MemLayout.raL2; omega) (by unfold H4MemLayout.curRootW H4MemLayout.ret0; omega)
        (by unfold H4MemLayout.curRootW H4MemLayout.tmpSt; omega) (by unfold H4MemLayout.curRootW H4MemLayout.subI0; omega)
        (by unfold H4MemLayout.curRootW H4MemLayout.subI2; omega) (by unfold H4MemLayout.curRootW H4MemLayout.subT0; omega)
        (by unfold H4MemLayout.curRootW H4MemLayout.subT1; omega) (by unfold H4MemLayout.curRootW H4MemLayout.subT2; omega),
      hkept41 _ ⟨chUnchanged_432_455 (by unfold H4MemLayout.curRootW; omega) (by unfold H4MemLayout.curRootW; omega),
        by unfold H4MemLayout.curRootW H4MemLayout.raL0; omega, by unfold H4MemLayout.curRootW H4MemLayout.raL1; omega,
        by unfold H4MemLayout.curRootW H4MemLayout.raL2; omega, by unfold H4MemLayout.curRootW H4MemLayout.arg0; omega,
        by unfold H4MemLayout.curRootW H4MemLayout.arg1; omega, by unfold H4MemLayout.curRootW H4MemLayout.arg2; omega,
        by unfold H4MemLayout.curRootW H4MemLayout.ret0; omega, by unfold H4MemLayout.curRootW H4MemLayout.tmpSt; omega,
        by unfold H4MemLayout.curRootW H4MemLayout.t6; omega, by unfold H4MemLayout.curRootW H4MemLayout.t7; omega,
        by unfold H4MemLayout.curRootW H4MemLayout.subI0; omega, by unfold H4MemLayout.curRootW H4MemLayout.subI2; omega,
        by unfold H4MemLayout.curRootW H4MemLayout.subT0; omega, by unfold H4MemLayout.curRootW H4MemLayout.subT1; omega,
        by unfold H4MemLayout.curRootW H4MemLayout.subT2; omega, by unfold H4MemLayout.curRootW H4MemLayout.oodPts; omega,
        by unfold H4MemLayout.curRootW H4MemLayout.oodVals; omega⟩]
    dsimp only; rw [hnot5_30 _ (by unfold H4MemLayout.curRootW H4MemLayout.batchGamma; omega)
      (by unfold H4MemLayout.curRootW H4MemLayout.claim; omega) (by unfold H4MemLayout.curRootW H4MemLayout.gluedCnt; omega)
      (by unfold H4MemLayout.curRootW H4MemLayout.allAlphasLen; omega) (by unfold H4MemLayout.curRootW H4MemLayout.raL0; omega),
      hkept30 _ ⟨chUnchanged_432_455 (by unfold H4MemLayout.curRootW; omega) (by unfold H4MemLayout.curRootW; omega),
        by unfold H4MemLayout.curRootW H4MemLayout.raL1; omega, by unfold H4MemLayout.curRootW H4MemLayout.raL2; omega,
        by unfold H4MemLayout.curRootW H4MemLayout.ret0; omega, by unfold H4MemLayout.curRootW H4MemLayout.tmpSt; omega,
        by unfold H4MemLayout.curRootW H4MemLayout.subI0; omega, by unfold H4MemLayout.curRootW H4MemLayout.subI2; omega,
        by unfold H4MemLayout.curRootW H4MemLayout.subT0; omega, by unfold H4MemLayout.curRootW H4MemLayout.subT1; omega,
        by unfold H4MemLayout.curRootW H4MemLayout.subT2; omega⟩]
    dsimp only; rw [mw_ne (by unfold H4MemLayout.curRootW H4MemLayout.raL0; omega),
      hkept28 _ ⟨by unfold H4MemLayout.curRootW H4MemLayout.chOutPos; omega,
        by unfold H4MemLayout.curRootW H4MemLayout.chOutHalf; omega,
        by unfold H4MemLayout.curRootW H4MemLayout.chPendCnt; omega,
        by unfold H4MemLayout.curRootW H4MemLayout.arg1; omega,
        by unfold H4MemLayout.curRootW H4MemLayout.subI0; omega,
        by unfold H4MemLayout.curRootW H4MemLayout.chPend0W; omega,
        by unfold H4MemLayout.curRootW H4MemLayout.chPend1W; omega⟩]
    dsimp only; rw [mw_ne (by unfold H4MemLayout.curRootW H4MemLayout.raL0; omega),
      mw_ne (by unfold H4MemLayout.curRootW H4MemLayout.arg0; omega), hcurRoot25 j hj]
  · intro j hj
    rw [hkeep49_43 _ (by unfold H4MemLayout.zWhir H4MemLayout.subI0; omega)
      (by unfold H4MemLayout.zWhir H4MemLayout.gluedCnt; omega) (by unfold H4MemLayout.zWhir H4MemLayout.claim; omega)
      (by unfold H4MemLayout.zWhir H4MemLayout.crPow; omega) (by unfold H4MemLayout.zWhir H4MemLayout.combRand; omega)
      (by unfold H4MemLayout.zWhir H4MemLayout.arg0; omega) (by unfold H4MemLayout.zWhir H4MemLayout.raL0; omega)
      (by unfold H4MemLayout.zWhir H4MemLayout.gluedCoeff; omega),
      hkeep43_41 _ (chUnchanged_ge_616 (by unfold H4MemLayout.zWhir; omega))
        (by unfold H4MemLayout.zWhir H4MemLayout.raL0; omega) (by unfold H4MemLayout.zWhir H4MemLayout.raL1; omega)
        (by unfold H4MemLayout.zWhir H4MemLayout.raL2; omega) (by unfold H4MemLayout.zWhir H4MemLayout.ret0; omega)
        (by unfold H4MemLayout.zWhir H4MemLayout.tmpSt; omega) (by unfold H4MemLayout.zWhir H4MemLayout.subI0; omega)
        (by unfold H4MemLayout.zWhir H4MemLayout.subI2; omega) (by unfold H4MemLayout.zWhir H4MemLayout.subT0; omega)
        (by unfold H4MemLayout.zWhir H4MemLayout.subT1; omega) (by unfold H4MemLayout.zWhir H4MemLayout.subT2; omega),
      hkept41 _ ⟨chUnchanged_ge_616 (by unfold H4MemLayout.zWhir; omega),
        by unfold H4MemLayout.zWhir H4MemLayout.raL0; omega, by unfold H4MemLayout.zWhir H4MemLayout.raL1; omega,
        by unfold H4MemLayout.zWhir H4MemLayout.raL2; omega, by unfold H4MemLayout.zWhir H4MemLayout.arg0; omega,
        by unfold H4MemLayout.zWhir H4MemLayout.arg1; omega, by unfold H4MemLayout.zWhir H4MemLayout.arg2; omega,
        by unfold H4MemLayout.zWhir H4MemLayout.ret0; omega, by unfold H4MemLayout.zWhir H4MemLayout.tmpSt; omega,
        by unfold H4MemLayout.zWhir H4MemLayout.t6; omega, by unfold H4MemLayout.zWhir H4MemLayout.t7; omega,
        by unfold H4MemLayout.zWhir H4MemLayout.subI0; omega, by unfold H4MemLayout.zWhir H4MemLayout.subI2; omega,
        by unfold H4MemLayout.zWhir H4MemLayout.subT0; omega, by unfold H4MemLayout.zWhir H4MemLayout.subT1; omega,
        by unfold H4MemLayout.zWhir H4MemLayout.subT2; omega, by unfold H4MemLayout.zWhir H4MemLayout.oodPts; omega,
        by unfold H4MemLayout.zWhir H4MemLayout.oodVals; omega⟩]
    dsimp only; rw [hnot5_30 _ (by unfold H4MemLayout.zWhir H4MemLayout.batchGamma; omega)
      (by unfold H4MemLayout.zWhir H4MemLayout.claim; omega) (by unfold H4MemLayout.zWhir H4MemLayout.gluedCnt; omega)
      (by unfold H4MemLayout.zWhir H4MemLayout.allAlphasLen; omega) (by unfold H4MemLayout.zWhir H4MemLayout.raL0; omega),
      hkept30 _ ⟨chUnchanged_ge_616 (by unfold H4MemLayout.zWhir; omega),
        by unfold H4MemLayout.zWhir H4MemLayout.raL1; omega, by unfold H4MemLayout.zWhir H4MemLayout.raL2; omega,
        by unfold H4MemLayout.zWhir H4MemLayout.ret0; omega, by unfold H4MemLayout.zWhir H4MemLayout.tmpSt; omega,
        by unfold H4MemLayout.zWhir H4MemLayout.subI0; omega, by unfold H4MemLayout.zWhir H4MemLayout.subI2; omega,
        by unfold H4MemLayout.zWhir H4MemLayout.subT0; omega, by unfold H4MemLayout.zWhir H4MemLayout.subT1; omega,
        by unfold H4MemLayout.zWhir H4MemLayout.subT2; omega⟩]
    dsimp only; rw [mw_ne (by unfold H4MemLayout.zWhir H4MemLayout.raL0; omega),
      hkept28 _ ⟨by unfold H4MemLayout.zWhir H4MemLayout.chOutPos; omega,
        by unfold H4MemLayout.zWhir H4MemLayout.chOutHalf; omega,
        by unfold H4MemLayout.zWhir H4MemLayout.chPendCnt; omega,
        by unfold H4MemLayout.zWhir H4MemLayout.arg1; omega,
        by unfold H4MemLayout.zWhir H4MemLayout.subI0; omega,
        by unfold H4MemLayout.zWhir H4MemLayout.chPend0W; omega,
        by unfold H4MemLayout.zWhir H4MemLayout.chPend1W; omega⟩]
    dsimp only; rw [mw_ne (by unfold H4MemLayout.zWhir H4MemLayout.raL0; omega),
      mw_ne (by unfold H4MemLayout.zWhir H4MemLayout.arg0; omega),
      hkept25 _ ⟨by unfold H4MemLayout.zWhir H4MemLayout.subI0; omega, by unfold H4MemLayout.zWhir H4MemLayout.curRootW; omega⟩]
    dsimp only; rw [mw_ne (by unfold H4MemLayout.zWhir H4MemLayout.raL0; omega),
      mw_ne (by unfold H4MemLayout.zWhir H4MemLayout.arg1; omega),
      mw_ne (by unfold H4MemLayout.zWhir H4MemLayout.arg0; omega), hz21 j hj]
  · rw [hkeep49_43 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hkeep43_41 _ (chUnchanged_488_572 (by decide) (by decide)) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hkept41 _ ⟨chUnchanged_488_572 (by decide) (by decide), by decide, by decide, by decide, by decide,
        by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
        by decide, by decide, by unfold H4MemLayout.batchGamma H4MemLayout.oodPts; omega,
        by unfold H4MemLayout.batchGamma H4MemLayout.oodVals; omega⟩]
    dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_eq, hret30]
  · rw [hkeep49_43 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hkeep43_41 _ (chUnchanged_488_572 (by decide) (by decide)) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hkept41 _ ⟨chUnchanged_488_572 (by decide) (by decide), by decide, by decide, by decide, by decide,
        by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
        by decide, by decide, by unfold H4MemLayout.allAlphasLen H4MemLayout.oodPts; omega,
        by unfold H4MemLayout.allAlphasLen H4MemLayout.oodVals; omega⟩]
    dsimp only; rw [mw_ne (by decide), mw_eq]; rfl
  · refine ⟨by simp [H4MemLayout.maxGlued], hglCnt49, fun i hi => ?_⟩
    have hi2 : i = 0 ∨ i = 1 := by simp only [show (#[{ foldStart := 0, scalar := combRand, point := p0 },
        { foldStart := 0, scalar := combRand.mul combRand, point := p1 }] : Array GluedClaim).size = 2 from rfl] at hi; omega
    rcases hi2 with rfl | rfl
    · exact ⟨hgc0, hgy0, hgs0⟩
    · exact ⟨hgc1, hgy1, hgs1⟩
  · intro a ha
    rw [hkept49 a ⟨by unfold H4MemLayout.subI0; omega, by unfold H4MemLayout.gluedCnt; omega,
      by unfold H4MemLayout.claim; omega, by unfold H4MemLayout.crPow; omega,
      by unfold H4MemLayout.gluedCoeff; omega, by unfold H4MemLayout.gluedCoeff; omega,
      by unfold H4MemLayout.gluedY H4MemLayout.gluedCoeff H4MemLayout.maxGlued; omega,
      by unfold H4MemLayout.gluedY H4MemLayout.gluedCoeff H4MemLayout.maxGlued; omega,
      by unfold H4MemLayout.gluedStart H4MemLayout.gluedY H4MemLayout.gluedCoeff H4MemLayout.maxGlued; omega,
      by unfold H4MemLayout.gluedStart H4MemLayout.gluedY H4MemLayout.gluedCoeff H4MemLayout.maxGlued; omega⟩]
    dsimp only
    rw [hnot4_43 a (by unfold H4MemLayout.combRand; omega) (by unfold H4MemLayout.crPow; omega)
      (by unfold H4MemLayout.arg0; omega) (by unfold H4MemLayout.raL0; omega),
      hkeep43_41 a (chUnchanged_ge_616 (by omega)) (by unfold H4MemLayout.raL0; omega)
        (by unfold H4MemLayout.raL1; omega) (by unfold H4MemLayout.raL2; omega)
        (by unfold H4MemLayout.ret0; omega) (by unfold H4MemLayout.tmpSt; omega)
        (by unfold H4MemLayout.subI0; omega) (by unfold H4MemLayout.subI2; omega)
        (by unfold H4MemLayout.subT0; omega) (by unfold H4MemLayout.subT1; omega)
        (by unfold H4MemLayout.subT2; omega),
      hkept41 a ⟨chUnchanged_ge_616 (by omega), by unfold H4MemLayout.raL0; omega, by unfold H4MemLayout.raL1; omega,
        by unfold H4MemLayout.raL2; omega, by unfold H4MemLayout.arg0; omega, by unfold H4MemLayout.arg1; omega,
        by unfold H4MemLayout.arg2; omega, by unfold H4MemLayout.ret0; omega, by unfold H4MemLayout.tmpSt; omega,
        by unfold H4MemLayout.t6; omega, by unfold H4MemLayout.t7; omega, by unfold H4MemLayout.subI0; omega,
        by unfold H4MemLayout.subI2; omega, by unfold H4MemLayout.subT0; omega, by unfold H4MemLayout.subT1; omega,
        by unfold H4MemLayout.subT2; omega, by unfold H4MemLayout.oodPts; omega, by unfold H4MemLayout.oodVals; omega⟩]
    dsimp only; rw [hnot5_30 a (by unfold H4MemLayout.batchGamma; omega) (by unfold H4MemLayout.claim; omega)
      (by unfold H4MemLayout.gluedCnt; omega) (by unfold H4MemLayout.allAlphasLen; omega) (by unfold H4MemLayout.raL0; omega),
      hkept30 a ⟨chUnchanged_ge_616 (by omega), by unfold H4MemLayout.raL1; omega, by unfold H4MemLayout.raL2; omega,
        by unfold H4MemLayout.ret0; omega, by unfold H4MemLayout.tmpSt; omega, by unfold H4MemLayout.subI0; omega,
        by unfold H4MemLayout.subI2; omega, by unfold H4MemLayout.subT0; omega, by unfold H4MemLayout.subT1; omega,
        by unfold H4MemLayout.subT2; omega⟩]
    dsimp only; rw [mw_ne (by unfold H4MemLayout.raL0; omega),
      hkept28 a ⟨by unfold H4MemLayout.chOutPos; omega, by unfold H4MemLayout.chOutHalf; omega,
        by unfold H4MemLayout.chPendCnt; omega, by unfold H4MemLayout.arg1; omega,
        by unfold H4MemLayout.subI0; omega, by unfold H4MemLayout.chPend0W; omega,
        by unfold H4MemLayout.chPend1W; omega⟩]
    dsimp only; rw [mw_ne (by unfold H4MemLayout.raL0; omega), mw_ne (by unfold H4MemLayout.arg0; omega),
      hkept25 a ⟨by unfold H4MemLayout.subI0; omega, by unfold H4MemLayout.curRootW; omega⟩]
    dsimp only; rw [mw_ne (by unfold H4MemLayout.raL0; omega), mw_ne (by unfold H4MemLayout.arg1; omega),
      mw_ne (by unfold H4MemLayout.arg0; omega), hkp21 a ha]

end Phase3ab

end Cryptix.CertiWHIR.Exec.WhirVerSchedule

import CryptixProofs.CertiWHIR.Qrom.WhirVerifierQrom.GenRRound

/-!
# Reversible `Nv`-Query WHIR Verifier QROM: `verifyWhirZkWithWeightWith` (`F9 05`)

Contains the reversible `Nv`-query classical verifier for ZK mode with `ExtraMaskOpening`
(`qSetupZkWithWeightGen`, `whirVerCompGenWithWeight`, `runVerifierInQromGenWithWeight`,
`runVerifierInQromGenWithWeight_measProb_le`, and `GenStageSteps`).
-/

namespace Cryptix.CertiWHIR.Qrom

open Finset Cryptix.CertiFRI Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp
  Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7 Cryptix.CertiFRI.P3.GoldilocksExt5
  Cryptix.CertiFRI.Qrom Cryptix.CertiWHIR Cryptix.CertiWHIR.Exec.Refines
open scoped BigOperators

attribute [local irreducible] sampleChallengeExt5With sampleQueryIndicesWith

/-! ## 6. Reversible `Nv`-Query Classical Verifier for `verifyWhirZkWithWeightWith` (`F9 05`) -/

/-- Setup + core oracle computation for ZK mode with `ExtraMaskOpening` (`F9 05`). -/
noncomputable def qSetupZkWithWeightGen (ctx : WhirQromGenCtx) (em : ExtraMaskOpening)
    (cur1 : TwoCursor) (ch0 : V7Challenger) (root0 : Digest64) : WhirComp Unit :=
  match cur1.readFrontExt5 with
  | none => .pure ()
  | some (cur2, maskTarget) =>
    if em.rDots.size != ctx.p.numCols || decide (em.msbWeights.size > 2 ^ ctx.p.logNumRows) then
      .pure ()
    else
      (qObserveTagged (ch0.observeDigest64 root0) .whirSumcheck
        (GoldilocksExt5.pushBytes ByteArray.empty maskTarget)).bind fun ch2a =>
        (qObserveTagged ch2a .whirSumcheck
          (GoldilocksExt5.pushBytes ByteArray.empty em.msbCoord)).bind fun ch2b =>
          (qObserveTagged ch2b .whirSumcheck (encodeExt5Arr em.rDots)).bind fun ch2c =>
            (qObserveTagged ch2c .whirSumcheck
              (GoldilocksExt5.pushBytes ByteArray.empty em.maskEval)).bind fun ch2 =>
              (qFlush ch2).bind fun pFl1 =>
                match sampleChallengeExt5With (xofOnlyOracle pFl1.2) pFl1.1 with
                | none => .pure ()
                | some (ch3, _) =>
                  match sampleChallengeExt5With (xofOnlyOracle pFl1.2) ch3 with
                  | none => .pure ()
                  | some (ch4, _) =>
                    match sampleChallengeExt5With (xofOnlyOracle pFl1.2) ch4 with
                    | none => .pure ()
                    | some (ch5, _) =>
                      (qReadOod2 cur2 ch5 pFl1.2).bind fun oOod =>
                        match oOod with
                        | none => .pure ()
                        | some (cur3, ch6) =>
                          (qFlush ch6).bind fun pFl2 =>
                            match sampleChallengeExt5With (xofOnlyOracle pFl2.2) pFl2.1 with
                            | none => .pure ()
                            | some (ch7, _) => qWhirCoreGen ctx cur3 ch7 (ctx.p.numCols + 5)

/-- Generalized bounded-query classical WHIR-ZK verifier with `ExtraMaskOpening` (`F9 05`). -/
noncomputable def whirVerCompGenWithWeight (ctx : WhirQromGenCtx) (em : ExtraMaskOpening)
    (proof : ByteArray) : WhirComp Unit :=
  match TwoCursor.init proof with
  | none => .pure ()
  | some (mode, cur0) =>
    if mode != .zk then .pure ()
    else
      match cur0.readFrontDigest64 with
      | none => .pure ()
      | some (cur1, root0) =>
        (qInitChallenger ctx.p ctx.evalPointArr ctx.targetsArr).bind fun ch0 =>
          qSetupZkWithWeightGen ctx em cur1 ch0 root0

theorem queryBound_whirVerCompGenWithWeight {ctx : WhirQromGenCtx} (hctx : ctx.OK)
    (em : ExtraMaskOpening) (proof : ByteArray) :
    (whirVerCompGenWithWeight ctx em proof).QueryBound whirVerifierQueryBound := by
  delta whirVerCompGenWithWeight whirVerifierQueryBound
  cases TwoCursor.init proof with
  | none => exact queryBound_pure_whir () 32768
  | some p0 =>
    rcases p0 with ⟨mode, cur0⟩; dsimp only
    by_cases hne : (mode != .zk) = true
    · rw [ite_eq_left hne]; exact queryBound_pure_whir () 32768
    · rw [ite_eq_right hne]
      cases cur0.readFrontDigest64 with
      | none => exact queryBound_pure_whir () 32768
      | some p1 =>
        rcases p1 with ⟨cur1, root0⟩; dsimp only
        refine ((queryBound_qInitChallenger ctx.p ctx.evalPointArr ctx.targetsArr).bind
          (m := 32010) ?_).mono (by omega)
        intro ch0
        delta qSetupZkWithWeightGen
        cases cur1.readFrontExt5 with
        | none => exact queryBound_pure_whir () 32010
        | some p2 =>
          rcases p2 with ⟨cur2, maskTarget⟩; dsimp only
          by_cases hem : (em.rDots.size != ctx.p.numCols ||
              decide (em.msbWeights.size > 2 ^ ctx.p.logNumRows)) = true
          · rw [ite_eq_left hem]; exact queryBound_pure_whir () 32010
          · rw [ite_eq_right hem]
            refine ((queryBound_qObserveTagged (ch0.observeDigest64 root0) .whirSumcheck
              (GoldilocksExt5.pushBytes ByteArray.empty maskTarget)).bind (m := 32009) ?_).mono (by omega)
            intro ch2a
            refine ((queryBound_qObserveTagged ch2a .whirSumcheck
              (GoldilocksExt5.pushBytes ByteArray.empty em.msbCoord)).bind (m := 32008) ?_).mono (by omega)
            intro ch2b
            refine ((queryBound_qObserveTagged ch2b .whirSumcheck
              (encodeExt5Arr em.rDots)).bind (m := 32007) ?_).mono (by omega)
            intro ch2c
            refine ((queryBound_qObserveTagged ch2c .whirSumcheck
              (GoldilocksExt5.pushBytes ByteArray.empty em.maskEval)).bind (m := 32006) ?_).mono (by omega)
            intro ch2
            refine ((queryBound_qFlush ch2).bind (m := 32005) ?_).mono (by omega)
            rintro ⟨ch1Fl, xof1⟩
            cases sampleChallengeExt5With (xofOnlyOracle xof1) ch1Fl with
            | none => exact queryBound_pure_whir () 32005
            | some p3 =>
              rcases p3 with ⟨ch3, _⟩; dsimp only
              cases sampleChallengeExt5With (xofOnlyOracle xof1) ch3 with
              | none => exact queryBound_pure_whir () 32005
              | some p4 =>
                rcases p4 with ⟨ch4, _⟩; dsimp only
                cases sampleChallengeExt5With (xofOnlyOracle xof1) ch4 with
                | none => exact queryBound_pure_whir () 32005
                | some p5 =>
                  rcases p5 with ⟨ch5, _⟩; dsimp only
                  refine ((queryBound_qReadOod2 cur2 ch5 xof1).bind (m := 32002) ?_).mono (by omega)
                  intro oOod
                  cases oOod with
                  | none => exact queryBound_pure_whir () 32002
                  | some p6 =>
                    rcases p6 with ⟨cur3, ch6⟩; dsimp only
                    refine ((queryBound_qFlush ch6).bind (m := 32000) ?_).mono (by omega)
                    rintro ⟨ch6Fl, xof2⟩
                    cases sampleChallengeExt5With (xofOnlyOracle xof2) ch6Fl with
                    | none => exact queryBound_pure_whir () 32000
                    | some p7 =>
                      rcases p7 with ⟨ch7, _⟩
                      exact queryBound_qWhirCoreGen hctx cur3 ch7 (ctx.p.numCols + 5)

structure TermWeightKeysInDbGen (R : ℕ) (D : WhirQromX → Option WhirQromY) (pAct : WhirParams)
    (em : ExtraMaskOpening) (betaMask : GoldilocksExt5)
    (curIn : TwoCursor) (chIn : V7Challenger) (evalPoint : Array GoldilocksExt5)
    (claimIn : GoldilocksExt5) (baseOods : Array (GoldilocksExt5 × GoldilocksExt5))
    (combRand : GoldilocksExt5) (allFolds : Array GoldilocksExt5) (glued : Array GluedClaim)
    (residual : Array GoldilocksExt5)
    (td : WhirTermWeightData (whirOracleOfDbFor R D) pAct em betaMask curIn chIn evalPoint claimIn
      baseOods combRand allFolds glued residual) : Type where
  cursSc : Fin (pAct.logFinalPolyLen + 1) → TwoCursor
  chsSc : Fin (pAct.logFinalPolyLen + 1) → V7Challenger
  sigmasSc : Fin (pAct.logFinalPolyLen + 1) → GoldilocksExt5
  c0s : Fin pAct.logFinalPolyLen → GoldilocksExt5
  c2s : Fin pAct.logFinalPolyLen → GoldilocksExt5
  hTailSz : td.tail.size = pAct.logFinalPolyLen
  hSc0 : cursSc 0 = curIn ∧ chsSc 0 = chIn ∧ chsSc (Fin.last pAct.logFinalPolyLen) = td.tFin ∧
    sigmasSc 0 = claimIn ∧ sigmasSc (Fin.last pAct.logFinalPolyLen) = td.claimFin
  hScStep : ∀ j : Fin pAct.logFinalPolyLen, ∃ cMid,
    (cursSc j.castSucc).readFrontExt5 = some (cMid, c0s j) ∧
    cMid.readFrontExt5 = some (cursSc j.succ, c2s j) ∧
    sampleChallengeExt5With (whirOracleOfDbFor R D)
      (observeTaggedWith (whirOracleOfDbFor R D) (chsSc j.castSucc) .whirSumcheck
        (encodeSumcheckRound (c0s j) (c2s j))) = some (chsSc j.succ, td.tail[j.val]!) ∧
    sigmasSc j.succ = sumcheckEvalDeg2 (c0s j)
      (sumcheckRecoverC1 (sigmasSc j.castSucc) (c0s j) (c2s j)) (c2s j) td.tail[j.val]!
  hScDb : AllScStepsInDb D (6 * R + 1).toUInt64 pAct.logFinalPolyLen c0s c2s chsSc

structure WhirCoreWeightKeysInDbGen (ctx : WhirQromGenCtx) (em : ExtraMaskOpening)
    (D : WhirQromX → Option WhirQromY) (curInit : TwoCursor) (chInit : V7Challenger)
    (evalPoint : Array GoldilocksExt5) (claimInit : GoldilocksExt5) (root0 : Digest64)
    (batchGamma : GoldilocksExt5) (betaMask : GoldilocksExt5)
    (baseOods : Array (GoldilocksExt5 × GoldilocksExt5)) (combRand : GoldilocksExt5)
    (zookRho : GoldilocksExt5) where
  curMid : TwoCursor
  chMid : V7Challenger
  claimMid : GoldilocksExt5
  rootMid : Digest64
  foldsMid : Array GoldilocksExt5
  gluedMid : Array GluedClaim
  inter : WhirInterChain (whirOracleOfDbFor ctx.numRounds D) ctx.pAct batchGamma (some zookRho)
    (fun k => (ctx.rcAt k).numQueries) 0 (ctx.pAct.numRounds - 1)
    curInit chInit claimInit root0 #[] #[] curMid chMid claimMid rootMid foldsMid gluedMid
  rdFin : WhirFinalRoundData (whirOracleOfDbFor ctx.numRounds D) ctx.pAct (ctx.pAct.numRounds - 1)
    curMid chMid claimMid rootMid (ctx.rcAt (ctx.pAct.numRounds - 1)).numQueries
  td : WhirTermWeightData (whirOracleOfDbFor ctx.numRounds D) ctx.pAct em betaMask rdFin.c5 rdFin.t5
    evalPoint rdFin.claimOut baseOods combRand (foldsMid ++ rdFin.roundAlphas) gluedMid rdFin.residual
  kInter : InterChainKeysInDbGen ctx.numRounds D ctx.pAct batchGamma (some zookRho)
    (fun k => (ctx.rcAt k).numQueries) inter
  kFin : FinalRoundKeysInDbGen ctx.numRounds (ctx.pAct.numRounds - 1) D ctx.pAct curMid chMid
    claimMid rootMid (ctx.rcAt (ctx.pAct.numRounds - 1)).numQueries rdFin
  kTerm : TermWeightKeysInDbGen ctx.numRounds D ctx.pAct em betaMask rdFin.c5 rdFin.t5 evalPoint
    rdFin.claimOut baseOods combRand (foldsMid ++ rdFin.roundAlphas) gluedMid rdFin.residual td

private theorem transport_weight_core_fields {H : WhirHashOracle} {p₁ p₂ : WhirParams}
    (hp : p₁ = p₂) {em : ExtraMaskOpening} {betaMask : GoldilocksExt5}
    {curInit curMid : TwoCursor} {chInit chMid : V7Challenger}
    {evalPoint : Array GoldilocksExt5} {claimInit claimMid : GoldilocksExt5}
    {root0 rootMid : Digest64} {batchGamma zookRho combRand : GoldilocksExt5}
    {baseOods : Array (GoldilocksExt5 × GoldilocksExt5)}
    {foldsMid : Array GoldilocksExt5} {gluedMid : Array GluedClaim} {qAt : ℕ → ℕ}
    (inter : WhirInterChain H p₁ batchGamma (some zookRho) qAt 0 (p₁.numRounds - 1)
      curInit chInit claimInit root0 #[] #[] curMid chMid claimMid rootMid foldsMid gluedMid)
    (rdFin : WhirFinalRoundData H p₁ (p₁.numRounds - 1) curMid chMid claimMid rootMid
      (qAt (p₁.numRounds - 1)))
    (td : WhirTermWeightData H p₁ em betaMask rdFin.c5 rdFin.t5 evalPoint rdFin.claimOut
      baseOods combRand (foldsMid ++ rdFin.roundAlphas) gluedMid rdFin.residual) :
    Nonempty (WhirInterChain H p₂ batchGamma (some zookRho) qAt 0 (p₂.numRounds - 1)
        curInit chInit claimInit root0 #[] #[] curMid chMid claimMid rootMid foldsMid gluedMid ×'
      Σ' (rdFin' : WhirFinalRoundData H p₂ (p₂.numRounds - 1) curMid chMid claimMid rootMid
        (qAt (p₂.numRounds - 1))),
        WhirTermWeightData H p₂ em betaMask rdFin'.c5 rdFin'.t5 evalPoint rdFin'.claimOut
          baseOods combRand (foldsMid ++ rdFin'.roundAlphas) gluedMid rdFin'.residual) := by
  subst hp; exact ⟨⟨inter, rdFin, td⟩⟩

private theorem qWhirCoreGen_allInDb_weight {H : WhirQromX → WhirQromY}
    {D : WhirQromX → Option WhirQromY} (hNoCol : ¬ DbHasCollision whirObs D)
    {ctx : WhirQromGenCtx} (hctx : ctx.OK) (hmode : ctx.p.mode = .zk)
    {em : ExtraMaskOpening} {curInit curMid : TwoCursor} {chInit chMid : V7Challenger}
    {stInit : Digest64} {evalPoint : Array GoldilocksExt5} {claimInit claimMid : GoldilocksExt5}
    {root0 rootMid : Digest64} {batchGamma betaMask combRand zookRho : GoldilocksExt5}
    {baseOods : Array (GoldilocksExt5 × GoldilocksExt5)}
    {foldsMid : Array GoldilocksExt5} {gluedMid : Array GluedClaim}
    (hmInit : ChMeta chInit 2 stInit ByteArray.empty)
    (inter : WhirInterChain (whirOracleOfDbFor ctx.numRounds D) ctx.pAct batchGamma (some zookRho)
      (fun k => (ctx.rcAt k).numQueries) 0 (ctx.pAct.numRounds - 1)
      curInit chInit claimInit root0 #[] #[] curMid chMid claimMid rootMid foldsMid gluedMid)
    (rdFin : WhirFinalRoundData (whirOracleOfDbFor ctx.numRounds D) ctx.pAct (ctx.pAct.numRounds - 1)
      curMid chMid claimMid rootMid (ctx.rcAt (ctx.pAct.numRounds - 1)).numQueries)
    (td : WhirTermWeightData (whirOracleOfDbFor ctx.numRounds D) ctx.pAct em betaMask rdFin.c5 rdFin.t5
      evalPoint rdFin.claimOut baseOods combRand (foldsMid ++ rdFin.roundAlphas) gluedMid rdFin.residual)
    (hAll : AllQueriesInDb H D (qWhirCoreGen ctx curInit chInit (ctx.p.numCols + 5))) :
    Nonempty (WhirCoreWeightKeysInDbGen ctx em D curInit chInit evalPoint claimInit root0
      batchGamma betaMask baseOods combRand zookRho) := by
  have hpActEq : ctx.pAct = ctx.p.zkExtParams := by unfold WhirQromGenCtx.pAct; rw [hmode]
  have hpR : ctx.pAct.numRounds = ctx.numRounds := WhirQromGenCtx.OK.pAct_numRounds (ctx := ctx)
  have hsaltLe := shapeValid_zkSaltBytes_le_gen hctx
  have hr0Eq : whirRound0Cols ctx.pAct.numCols (some zookRho) =
      (match ctx.p.mode with | .transparent => ctx.p.numCols | .zk => ctx.p.numCols + 5) := by
    unfold whirRound0Cols; rw [hpActEq, hmode]; rfl
  delta qWhirCoreGen at hAll
  obtain ⟨hInterAll, hC1⟩ := allQueriesInDb_bind.mp hAll
  have hm0 : ChMeta chInit (6 * 0 + 2).toUInt64 stInit ByteArray.empty := hmInit
  have hInterAll' : AllQueriesInDb H D (qInterRoundsFor ctx.pAct 0 (ctx.pAct.numRounds - 1) curInit chInit
      (match ctx.p.mode with | .transparent => ctx.p.numCols | .zk => ctx.p.numCols + 5)) := by
    rw [hpR, hmode]; exact hInterAll
  obtain ⟨hInterRun, hmMid, ⟨kInter⟩⟩ := qInterRoundsFor_allInDb_for hNoCol hctx hr0Eq hsaltLe
    inter (by rw [hpR]; omega) hm0 hInterAll'
  have hInterRun' : (qInterRoundsFor ctx.pAct 0 (ctx.numRounds - 1) curInit chInit
      (ctx.p.numCols + 5)).run H = some (curMid, chMid) := by
    have h1 : (qInterRoundsFor ctx.pAct 0 (ctx.pAct.numRounds - 1) curInit chInit
        (ctx.p.numCols + 5)).run H = some (curMid, chMid) := by rw [hmode] at hInterRun; exact hInterRun
    exact (congrArg (fun n => (qInterRoundsFor ctx.pAct 0 (n - 1) curInit chInit
      (ctx.p.numCols + 5)).run H) hpR).symm.trans h1
  rw [hInterRun'] at hC1; dsimp only at hC1
  obtain ⟨hFinAll, hC2⟩ := allQueriesInDb_bind.mp hC1
  have hrFinEq : ctx.pAct.numRounds - 1 = ctx.numRounds - 1 := by rw [hpR]
  have hmMid' : ChMeta chMid (6 * (ctx.pAct.numRounds - 1) + 2).toUInt64 chMid.state ByteArray.empty := by
    simpa using hmMid
  have hFinAll' : AllQueriesInDb H D (qFinalRoundFor ctx.pAct (ctx.pAct.numRounds - 1) curMid chMid) := by
    rw [hrFinEq]; exact hFinAll
  obtain ⟨hFinRun, ⟨kFin⟩⟩ := qFinalRoundFor_allInDb_for hNoCol hctx hrFinEq hmMid' hsaltLe rdFin hFinAll'
  have hFinRun' : (qFinalRoundFor ctx.pAct (ctx.numRounds - 1) curMid chMid).run H =
      some (rdFin.c5, rdFin.t5) :=
    (congrArg (fun n => (qFinalRoundFor ctx.pAct n curMid chMid).run H) hrFinEq).symm.trans hFinRun
  rw [hFinRun'] at hC2; dsimp only at hC2
  obtain ⟨hTermAll, _⟩ := allQueriesInDb_bind.mp hC2
  obtain ⟨hTailSz, cursT, chsT, sigsT, c0T, c2T, hc0, hcL, hch0, hchL, hsig0, hsigL, hstT⟩ :=
    runSumcheckRoundsWith_extract td.hsc
  have hstT' : ∀ j : Fin ctx.pAct.logFinalPolyLen, ∃ cMid,
      (cursT j.castSucc).readFrontExt5 = some (cMid, c0T j) ∧
      cMid.readFrontExt5 = some (cursT j.succ, c2T j) ∧
      sampleChallengeExt5With (whirOracleOfDbFor ctx.numRounds D)
        (observeTaggedWith (whirOracleOfDbFor ctx.numRounds D) (chsT j.castSucc) .whirSumcheck
          (encodeSumcheckRound (c0T j) (c2T j))) = some (chsT j.succ, td.tail[j.val]!) ∧
      sigsT j.succ = sumcheckEvalDeg2 (c0T j)
        (sumcheckRecoverC1 (sigsT j.castSucc) (c0T j) (c2T j)) (c2T j) td.tail[j.val]! := by
    intro j
    obtain ⟨cMid, a, b, c, d⟩ := hstT j
    have haE : td.tail[j.val]'(by omega) = td.tail[j.val]! :=
      (getElem!_pos td.tail j.val (by omega)).symm
    rw [haE] at c d; exact ⟨cMid, a, b, c, d⟩
  have hrTerm : ∀ j : Fin ctx.fln,
      isWhirAbsSqzRoundFor ctx.numRounds ((6 * ctx.numRounds + 1).toUInt64 + (j.val + 1).toUInt64) = true := by
    intro j
    have hj : j.val < 9 := lt_of_lt_of_le j.isLt hctx.flnLe9
    have hR6 := hctx.numRoundsLe6
    have htn : ((6 * ctx.numRounds + 1).toUInt64 + (j.val + 1).toUInt64).toNat =
        6 * ctx.numRounds + 2 + j.val := by
      simp [Nat.toUInt64, UInt64.toNat_add]; omega
    unfold isWhirAbsSqzRoundFor
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, htn]
    right; omega
  obtain ⟨_, _, hScDbT⟩ := qRunSumcheckRounds_allInDb_for (R := ctx.numRounds) hNoCol ctx.fln
    (6 * ctx.numRounds + 1).toUInt64 (kFin.yPowAbs 0) rdFin.c5 td.cFin
    rdFin.t5 td.tFin chsT cursT c0T c2T (fun j => td.tail[j.val]!)
    kFin.hMetaOut hc0 hcL hch0 hchL hrTerm
    (fun j => by obtain ⟨c, a, b, d, _⟩ := hstT' j; exact ⟨c, a, b, d⟩) hTermAll
  exact ⟨{
    curMid := curMid, chMid := chMid, claimMid := claimMid, rootMid := rootMid,
    foldsMid := foldsMid, gluedMid := gluedMid,
    inter := inter, rdFin := rdFin, td := td,
    kInter := kInter, kFin := kFin,
    kTerm := {
      cursSc := cursT, chsSc := chsT, sigmasSc := sigsT, c0s := c0T, c2s := c2T,
      hTailSz := hTailSz, hSc0 := ⟨hc0, hch0, hchL, hsig0, hsigL⟩,
      hScStep := hstT', hScDb := hScDbT } }⟩

private theorem qSetupZkWithWeightGen_allInDb {H : WhirQromX → WhirQromY}
    {D : WhirQromX → Option WhirQromY} (hNoCol : ¬ DbHasCollision whirObs D)
    {ctx : WhirQromGenCtx} (hctx : ctx.OK) {em : ExtraMaskOpening}
    {cur1 cur2 cur3 : TwoCursor} {ch0 ch3 ch4 ch5 ch6 ch7 : V7Challenger} {root0 : Digest64}
    {maskTarget zookRho batchGamma betaMask combRand : GoldilocksExt5}
    {baseOods : Array (GoldilocksExt5 × GoldilocksExt5)}
    (hm0 : ChMeta ch0 0 ch0.state ByteArray.empty)
    (hrdots : em.rDots.size = ctx.p.numCols)
    (hmsbSz : em.msbWeights.size ≤ 2 ^ ctx.p.logNumRows)
    (hmask : cur1.readFrontExt5 = some (cur2, maskTarget))
    (hrho :
      let ch1 := ch0.observeDigest64 root0
      let chMt := observeTaggedWith (whirOracleOfDbFor ctx.numRounds D) ch1 .whirSumcheck
        (GoldilocksExt5.pushBytes ByteArray.empty maskTarget)
      let chEm0 := observeTaggedWith (whirOracleOfDbFor ctx.numRounds D) chMt .whirSumcheck
        (GoldilocksExt5.pushBytes ByteArray.empty em.msbCoord)
      let chEm1 := observeTaggedWith (whirOracleOfDbFor ctx.numRounds D) chEm0 .whirSumcheck
        (encodeExt5Arr em.rDots)
      let chEm2 := observeTaggedWith (whirOracleOfDbFor ctx.numRounds D) chEm1 .whirSumcheck
        (GoldilocksExt5.pushBytes ByteArray.empty em.maskEval)
      sampleChallengeExt5With (whirOracleOfDbFor ctx.numRounds D) chEm2 = some (ch3, zookRho))
    (hgamma : sampleChallengeExt5With (whirOracleOfDbFor ctx.numRounds D) ch3 = some (ch4, batchGamma))
    (hbeta : sampleChallengeExt5With (whirOracleOfDbFor ctx.numRounds D) ch4 = some (ch5, betaMask))
    (hoods : readOodSamplesWith (whirOracleOfDbFor ctx.numRounds D) cur2 ch5 ctx.p.zkExtParams.oodSamples =
      some (cur3, ch6, baseOods))
    (hcomb : sampleChallengeExt5With (whirOracleOfDbFor ctx.numRounds D) ch6 = some (ch7, combRand))
    (hAll : AllQueriesInDb H D (qSetupZkWithWeightGen ctx em cur1 ch0 root0)) :
    ∃ (yMask yMsb yRDots yMaskEval y1 yO0 yO1 y2 : WhirQromY),
      D (ext5HashKey .whirSumcheck maskTarget) = some yMask ∧
      D (ext5HashKey .whirSumcheck em.msbCoord) = some yMsb ∧
      D (resHashKey em.rDots (by have := hctx.numCols20; omega)) = some yRDots ∧
      D (ext5HashKey .whirSumcheck em.maskEval) = some yMaskEval ∧
      D (absorb5Key 1 ch0.state root0 (yMask 0) (yMsb 0) (yRDots 0) (yMaskEval 0)) = some y1 ∧
      D (ext5HashKey .whirOod (baseOods[0]!).2) = some yO0 ∧
      D (ext5HashKey .whirOod (baseOods[1]!).2) = some yO1 ∧
      D (absorb2Key 2 (y1 0) (yO0 0) (yO1 0)) = some y2 ∧
      ChMeta ch7 2 (y2 0) ByteArray.empty ∧
      AllQueriesInDb H D (qWhirCoreGen ctx cur3 ch7 (ctx.p.numCols + 5)) := by
  set R := ctx.numRounds
  delta qSetupZkWithWeightGen at hAll
  rw [hmask] at hAll; dsimp only at hAll
  have hemF : (em.rDots.size != ctx.p.numCols ||
      decide (em.msbWeights.size > 2 ^ ctx.p.logNumRows)) = false := by
    simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq, decide_eq_false_iff_not, not_lt]
    exact ⟨hrdots, hmsbSz⟩
  rw [hemF, ite_eq_right Bool.false_ne_true] at hAll
  have hmObsR : ChMeta (ch0.observeDigest64 root0) 0 ch0.state (digest64Bytes root0) :=
    observeDigest64_meta_empty hm0 root0
  obtain ⟨hMaskAll, hC1⟩ := allQueriesInDb_bind.mp hAll
  obtain ⟨yMask, hDMask, hRunMask, hHMask⟩ :=
    qObserveTagged_allInDb_ex_for (R := R) (by decide) (ext5Bytes_size_le _) hMaskAll
  rw [hRunMask] at hC1
  set chMt := observeTaggedWith (whirOracleOfDbFor R D) (ch0.observeDigest64 root0) .whirSumcheck
    (GoldilocksExt5.pushBytes ByteArray.empty maskTarget)
  have hmMt : ChMeta chMt 0 ch0.state (digest64Bytes root0 ++ digest64Bytes (yMask 0)) := by
    dsimp only [chMt]; unfold observeTaggedWith; rw [hHMask]
    exact observeDigest64_meta_append hmObsR (yMask 0)
  obtain ⟨hMsbAll, hC2⟩ := allQueriesInDb_bind.mp hC1
  obtain ⟨yMsb, hDMsb, hRunMsb, hHMsb⟩ :=
    qObserveTagged_allInDb_ex_for (R := R) (by decide) (ext5Bytes_size_le _) hMsbAll
  rw [hRunMsb] at hC2
  set chEm0 := observeTaggedWith (whirOracleOfDbFor R D) chMt .whirSumcheck
    (GoldilocksExt5.pushBytes ByteArray.empty em.msbCoord)
  have hmEm0 : ChMeta chEm0 0 ch0.state
      ((digest64Bytes root0 ++ digest64Bytes (yMask 0)) ++ digest64Bytes (yMsb 0)) := by
    dsimp only [chEm0]; unfold observeTaggedWith; rw [hHMsb]
    exact observeDigest64_meta_append hmMt (yMsb 0)
  obtain ⟨hRDAll, hC3⟩ := allQueriesInDb_bind.mp hC2
  have hrdLe : em.rDots.size ≤ 512 := by have := hctx.numCols20; omega
  obtain ⟨yRDots, hDRDots, hRunRDots, hHRDots⟩ :=
    qObserveTagged_allInDb_ex_for (R := R) (by decide) (resArrBytes_size_le hrdLe) hRDAll
  rw [hRunRDots] at hC3
  set chEm1 := observeTaggedWith (whirOracleOfDbFor R D) chEm0 .whirSumcheck (encodeExt5Arr em.rDots)
  have hmEm1 : ChMeta chEm1 0 ch0.state
      (((digest64Bytes root0 ++ digest64Bytes (yMask 0)) ++ digest64Bytes (yMsb 0)) ++
        digest64Bytes (yRDots 0)) := by
    dsimp only [chEm1]; unfold observeTaggedWith; rw [hHRDots]
    exact observeDigest64_meta_append hmEm0 (yRDots 0)
  obtain ⟨hMEAll, hC4⟩ := allQueriesInDb_bind.mp hC3
  obtain ⟨yMaskEval, hDMaskEval, hRunME, hHME⟩ :=
    qObserveTagged_allInDb_ex_for (R := R) (by decide) (ext5Bytes_size_le _) hMEAll
  rw [hRunME] at hC4
  set chEm2 := observeTaggedWith (whirOracleOfDbFor R D) chEm1 .whirSumcheck
    (GoldilocksExt5.pushBytes ByteArray.empty em.maskEval)
  have hmEm2 : ChMeta chEm2 0 ch0.state
      (digest64FiveBytes root0 (yMask 0) (yMsb 0) (yRDots 0) (yMaskEval 0)) := by
    dsimp only [chEm2]; unfold observeTaggedWith; rw [hHME]
    exact observeDigest64_meta_append hmEm1 (yMaskEval 0)
  obtain ⟨hFl1, hC5⟩ := allQueriesInDb_bind.mp hC4
  have h01 : (0 : UInt64) + 1 = 1 := rfl
  obtain ⟨y1, hD1, hRunFl1, hmFl1⟩ := qFlush_allInDb_ex_for (R := R) hmEm2 h01
    (by rw [digest64FiveBytes_size]; decide) (absorbMsg_digest64Five_size_le 1 _ _ _ _ _ _) hFl1
  rw [hRunFl1] at hC5; dsimp only at hC5
  have hXof1 := xofOnlyOracle_eq_db_abs_for (R := R) hNoCol (isWhirAbsSqzRoundFor_one R) hD1
  have hrhoXof : sampleChallengeExt5With (xofOnlyOracle fun i => y1 i.succ)
      (chFlushWith (whirOracleOfDbFor R D) chEm2) = some (ch3, zookRho) := by
    rw [← sampleChallengeExt5With_congr_flushed hmFl1 hXof1, ← sampleChallengeExt5With_eq_flush]
    exact hrho
  rw [hrhoXof] at hC5; dsimp only at hC5
  have hmCh3 := sampleChallengeExt5With_meta hmFl1 hrho
  have hflCh3 : chFlushWith (whirOracleOfDbFor R D) ch3 = ch3 := chFlushWith_eq_of_empty hmCh3.2.2.2.2
  have hgammaXof : sampleChallengeExt5With (xofOnlyOracle fun i => y1 i.succ) ch3 =
      some (ch4, batchGamma) := by
    rw [← sampleChallengeExt5With_congr_flushed hmCh3 hXof1]; exact hgamma
  rw [hgammaXof] at hC5; dsimp only at hC5
  have hmCh4 := sampleChallengeExt5With_meta (by rwa [hflCh3]) hgamma
  have hflCh4 : chFlushWith (whirOracleOfDbFor R D) ch4 = ch4 := chFlushWith_eq_of_empty hmCh4.2.2.2.2
  have hbetaXof : sampleChallengeExt5With (xofOnlyOracle fun i => y1 i.succ) ch4 =
      some (ch5, betaMask) := by
    rw [← sampleChallengeExt5With_congr_flushed hmCh4 hXof1]; exact hbeta
  rw [hbetaXof] at hC5; dsimp only at hC5
  have hmCh5 := sampleChallengeExt5With_meta (by rwa [hflCh4]) hbeta
  obtain ⟨hOodAll, hC6⟩ := allQueriesInDb_bind.mp hC5
  have hoods2 : readOodSamplesWith (whirOracleOfDbFor R D) cur2 ch5 2 = some (cur3, ch6, baseOods) := by
    have hoodZk : ctx.p.zkExtParams.oodSamples = 2 := hctx.ood2
    rw [← hoodZk]; exact hoods
  obtain ⟨yO0, yO1, hDO0, hDO1, hRunOod, hmCh6⟩ := qReadOod2_allInDb_for (R := R) hmCh5 hXof1 hoods2 hOodAll
  rw [hRunOod] at hC6; dsimp only at hC6
  obtain ⟨hFl2, hC7⟩ := allQueriesInDb_bind.mp hC6
  have h11 : (1 : UInt64) + 1 = 2 := rfl
  obtain ⟨y2, hD2, hRunFl2, hmFl2⟩ := qFlush_allInDb_ex_for (R := R) hmCh6 h11
    (by rw [digest64PairBytes_size]; decide) (absorbMsg_digest64Pair_size_le 2 _ _ _) hFl2
  rw [hRunFl2] at hC7; dsimp only at hC7
  have hXof2 := xofOnlyOracle_eq_db_abs_for (R := R) hNoCol (isWhirAbsSqzRoundFor_two R) hD2
  have hcombXof : sampleChallengeExt5With (xofOnlyOracle fun i => y2 i.succ)
      (chFlushWith (whirOracleOfDbFor R D) ch6) = some (ch7, combRand) := by
    rw [← sampleChallengeExt5With_congr_flushed hmFl2 hXof2, ← sampleChallengeExt5With_eq_flush]
    exact hcomb
  rw [hcombXof] at hC7; dsimp only at hC7
  exact ⟨yMask, yMsb, yRDots, yMaskEval, y1, yO0, yO1, y2,
    hDMask, hDMsb, hDRDots, hDMaskEval, hD1, hDO0, hDO1, hD2,
    sampleChallengeExt5With_meta hmFl2 hcomb, hC7⟩

theorem whirVerCompGenWithWeight_records_all_keys {H : WhirQromX → WhirQromY}
    {D : WhirQromX → Option WhirQromY} (hNoCol : ¬ DbHasCollision whirObs D)
    {ctx : WhirQromGenCtx} (hctx : ctx.OK) (hmode : ctx.p.mode = .zk)
    {em : ExtraMaskOpening} {proof : ByteArray} {root0 : Digest64} {maskTarget : GoldilocksExt5}
    (hacc : verifyWhirZkWithWeightWith (whirOracleOfDbFor ctx.numRounds D) ctx.p
      ctx.evalPointArr ctx.targetsArr (some em) proof = some (root0, maskTarget))
    (hAll : AllQueriesInDb H D (whirVerCompGenWithWeight ctx em proof)) :
    ∃ (cur0 cur1 cur2 cur3 : TwoCursor) (ch3 ch4 ch5 ch6 ch7 : V7Challenger) (claim0 : GoldilocksExt5)
      (zookRho batchGamma betaMask : GoldilocksExt5)
      (baseOods : Array (GoldilocksExt5 × GoldilocksExt5)) (combRand : GoldilocksExt5)
      (yMask yMsb yRDots yMaskEval y1 yO0 yO1 y2 : WhirQromY)
      (hrdotsLe : em.rDots.size ≤ 512),
      let ch0 := initWhirChallengerMultiWith (whirOracleOfDbFor ctx.numRounds D) ctx.p
        ctx.evalPointArr ctx.targetsArr
      let ch1 := ch0.observeDigest64 root0
      let chMt := observeTaggedWith (whirOracleOfDbFor ctx.numRounds D) ch1 .whirSumcheck
        (GoldilocksExt5.pushBytes ByteArray.empty maskTarget)
      let chEm0 := observeTaggedWith (whirOracleOfDbFor ctx.numRounds D) chMt .whirSumcheck
        (GoldilocksExt5.pushBytes ByteArray.empty em.msbCoord)
      let chEm1 := observeTaggedWith (whirOracleOfDbFor ctx.numRounds D) chEm0 .whirSumcheck
        (encodeExt5Arr em.rDots)
      let chEm2 := observeTaggedWith (whirOracleOfDbFor ctx.numRounds D) chEm1 .whirSumcheck
        (GoldilocksExt5.pushBytes ByteArray.empty em.maskEval)
      ctx.p.zkSaltBytes = 64 ∧
      ctx.evalPointArr.size = ctx.p.logNumRows ∧
      ctx.targetsArr.size = ctx.p.numCols ∧
      em.rDots.size = ctx.p.numCols ∧
      em.msbWeights.size ≤ 2 ^ ctx.p.logNumRows ∧
      TwoCursor.init proof = some (.zk, cur0) ∧
      cur0.readFrontDigest64 = some (cur1, root0) ∧
      cur1.readFrontExt5 = some (cur2, maskTarget) ∧
      D (ext5HashKey .whirSumcheck maskTarget) = some yMask ∧
      D (ext5HashKey .whirSumcheck em.msbCoord) = some yMsb ∧
      D (resHashKey em.rDots hrdotsLe) = some yRDots ∧
      D (ext5HashKey .whirSumcheck em.maskEval) = some yMaskEval ∧
      D (absorb5Key 1 ch0.state root0 (yMask 0) (yMsb 0) (yRDots 0) (yMaskEval 0)) = some y1 ∧
      D (ext5HashKey .whirOod (baseOods[0]!).2) = some yO0 ∧
      D (ext5HashKey .whirOod (baseOods[1]!).2) = some yO1 ∧
      D (absorb2Key 2 (y1 0) (yO0 0) (yO1 0)) = some y2 ∧
      ChMeta ch7 2 (y2 0) ByteArray.empty ∧
      sampleChallengeExt5With (whirOracleOfDbFor ctx.numRounds D) chEm2 = some (ch3, zookRho) ∧
      sampleChallengeExt5With (whirOracleOfDbFor ctx.numRounds D) ch3 = some (ch4, batchGamma) ∧
      sampleChallengeExt5With (whirOracleOfDbFor ctx.numRounds D) ch4 = some (ch5, betaMask) ∧
      readOodSamplesWith (whirOracleOfDbFor ctx.numRounds D) cur2 ch5 ctx.p.zkExtParams.oodSamples =
        some (cur3, ch6, baseOods) ∧
      sampleChallengeExt5With (whirOracleOfDbFor ctx.numRounds D) ch6 = some (ch7, combRand) ∧
      GoldilocksExt5.toModel claim0 =
        ((∑ c : Fin ctx.targetsArr.size,
            (GoldilocksExt5.toModel batchGamma) ^ c.val * GoldilocksExt5.toModel ctx.targetsArr[c.val]) +
          GoldilocksExt5.toModel zookRho * GoldilocksExt5.toModel maskTarget) +
        GoldilocksExt5.toModel betaMask *
          ((∑ c : Fin em.rDots.size,
              (GoldilocksExt5.toModel batchGamma) ^ c.val * GoldilocksExt5.toModel em.rDots[c.val]) +
            GoldilocksExt5.toModel zookRho * GoldilocksExt5.toModel em.maskEval) +
        ∑ i : Fin baseOods.size,
          (GoldilocksExt5.toModel combRand) ^ (1 + i.val) *
            GoldilocksExt5.toModel baseOods[i.val].2 ∧
      Nonempty (WhirCoreWeightKeysInDbGen ctx em D cur3 ch7 (ctx.evalPointArr.push em.msbCoord)
        claim0 root0 batchGamma betaMask baseOods combRand zookRho) := by
  have hpActEq : ctx.pAct = ctx.p.zkExtParams := by unfold WhirQromGenCtx.pAct; rw [hmode]
  have hpR : ctx.p.zkExtParams.numRounds = ctx.numRounds := by
    rw [← hpActEq]; exact WhirQromGenCtx.OK.pAct_numRounds (ctx := ctx)
  obtain ⟨ext⟩ := verifyWhirZkWithWeightWith_fullR_extract
    (qAt := fun k => (ctx.rcAt k).numQueries)
    (by rw [hpR]; exact hctx.numRoundsGe2)
    (fun r hr => by rw [← hpActEq]; exact hctx.qEq r (by rwa [hpR] at hr)) hacc
  delta whirVerCompGenWithWeight at hAll
  rw [ext.hinit] at hAll; simp only at hAll
  rw [show (WhirMode.zk != WhirMode.zk) = false from rfl,
    ite_eq_right Bool.false_ne_true, ext.hroot0] at hAll; simp only at hAll
  obtain ⟨hInitAll, hCont1⟩ := allQueriesInDb_bind.mp hAll
  rw [qInitChallenger_allInDb_for (R := ctx.numRounds) hInitAll] at hCont1
  have hm0 : ChMeta (initWhirChallengerMultiWith (whirOracleOfDbFor ctx.numRounds D) ctx.p
      ctx.evalPointArr ctx.targetsArr) 0
      (initWhirChallengerMultiWith (whirOracleOfDbFor ctx.numRounds D) ctx.p
        ctx.evalPointArr ctx.targetsArr).state ByteArray.empty := chInitWith_meta _ _
  obtain ⟨yMask, yMsb, yRDots, yMaskEval, y1, yO0, yO1, y2,
    hDMask, hDMsb, hDRDots, hDMaskEval, hD1, hDO0, hDO1, hD2, hmCh7, hContCore⟩ :=
    qSetupZkWithWeightGen_allInDb hNoCol hctx hm0 ext.hrdots ext.hmsbSz ext.hmask ext.hrho
      ext.hgamma ext.hbeta ext.hoods ext.hcomb hCont1
  obtain ⟨⟨inter', rdFin', td'⟩⟩ := transport_weight_core_fields hpActEq.symm ext.inter ext.rdFin ext.td
  have hCoreKeys := qWhirCoreGen_allInDb_weight hNoCol hctx hmode hmCh7 inter' rdFin' td' hContCore
  exact ⟨ext.cur0, ext.cur1, ext.cur2, ext.cur3, ext.ch3, ext.ch4, ext.ch5, ext.ch6, ext.ch7,
    ext.claim0, ext.zookRho, ext.batchGamma, ext.betaMask, ext.baseOods, ext.combRand,
    yMask, yMsb, yRDots, yMaskEval, y1, yO0, yO1, y2,
    (by have := ext.hrdots; have := hctx.numCols20; omega),
    ext.hsalt, ext.heval, ext.htarg, ext.hrdots, ext.hmsbSz,
    ext.hinit, ext.hroot0, ext.hmask,
    hDMask, hDMsb, hDRDots, hDMaskEval, hD1, hDO0, hDO1, hD2, hmCh7,
    ext.hrho, ext.hgamma, ext.hbeta, ext.hoods, ext.hcomb, ext.hclaim0, hCoreKeys⟩

/-- Generalized QROM experiment with `Nv`-query reversible classical WHIR-ZK `WithWeight` verifier (`F9 05`). -/
noncomputable def runVerifierInQromGenWithWeight {W_aux : Type*} [Fintype W_aux]
    (ctx : WhirQromGenCtx) (em : ExtraMaskOpening)
    (proofOf : (WhirQromX × (WhirQromY × W_aux)) → ByteArray)
    {advU : ℕ → QState (WhirQromX × (WhirQromY × W_aux)) → QState (WhirQromX × (WhirQromY × W_aux))}
    (hAdvU : ∀ k, IsUnitary (advU k))
    {ψ0 : QState (WhirQromX × (WhirQromY × W_aux))} (hψ0 : IsUnitState ψ0)
    (Q Nv : ℕ) :
    QState (COState (VerState WhirQromX WhirQromY W_aux Nv) WhirQromX WhirQromY) :=
  liftAdv (verFinalOfComp whirX0 Nv)
    (runAlg (verCOAlg (fun a => whirVerCompGenWithWeight ctx em (proofOf a))
      whirOpY whirX0 whirY0 hAdvU hψ0 Q Nv) (Q + Nv))

private theorem stdRun_ver_support_spec_gen_weight {W_aux : Type*} [Fintype W_aux]
    (ctx : WhirQromGenCtx) (em : ExtraMaskOpening)
    (proofOf : (WhirQromX × (WhirQromY × W_aux)) → ByteArray)
    {advU : ℕ → QState (WhirQromX × (WhirQromY × W_aux)) → QState (WhirQromX × (WhirQromY × W_aux))}
    (hAdvU : ∀ k, IsUnitary (advU k)) (ψ0 : QState (WhirQromX × (WhirQromY × W_aux)))
    (Q Nv : ℕ) (s : VerState WhirQromX WhirQromY W_aux Nv) (H : WhirQromX → WhirQromY)
    (hne : liftAdvStd (verFinalOfComp whirX0 Nv)
      (stdRun (combinedSteps Q (fun k => liftAdvStep (Nv := Nv) (advU k))
          (verUOfComp (fun a => whirVerCompGenWithWeight ctx em (proofOf a)) whirX0 whirY0 Nv))
        (permOracleV whirOpY) (liftAdvInit whirX0 whirY0 Nv ψ0) (Q + Nv)) (s, H) ≠ 0) :
    (∀ k : Fin Nv, verTrX s k =
      nextQueryAt (trYFun whirY0 (verTrY s)) k.val
        (whirVerCompGenWithWeight ctx em (proofOf (verSavedAdv s)))) ∧
    (∀ k : Fin Nv, verTrY s k = H ((verTrX s k).getD whirX0)) := by
  let comp := fun a => whirVerCompGenWithWeight ctx em (proofOf a)
  have hAdvExt : ∀ j, IsUnitary (liftAdvStep (Nv := Nv) (advU j)) := fun j =>
    isUnitary_liftAdvStep (hAdvU j)
  have hVerU : ∀ j, IsUnitary (verUOfComp comp whirX0 whirY0 Nv j) :=
    isUnitary_verUOfComp comp whirX0 whirY0 Nv
  have hVerFin : IsUnitary (verFinalOfComp (Y := WhirQromY) (W_aux := W_aux) whirX0 Nv) :=
    isUnitary_verFinalOfComp whirX0 Nv
  set M : ℝ := (Fintype.card (WhirQromX → WhirQromY) : ℝ)
  have hpt : liftAdvStd (verFinalOfComp whirX0 Nv)
      (stdRun (combinedSteps Q (fun j => liftAdvStep (Nv := Nv) (advU j))
          (verUOfComp comp whirX0 whirY0 Nv))
        (permOracleV whirOpY) (liftAdvInit whirX0 whirY0 Nv ψ0) (Q + Nv)) (s, H) =
      verFinalOfComp whirX0 Nv (runWithOracle H (verUOfComp comp whirX0 whirY0 Nv)
        (permOracleV whirOpY)
        (runWithOracle H (fun j => liftAdvStep (Nv := Nv) (advU j)) (permOracleV whirOpY)
          (liftAdvInit whirX0 whirY0 Nv ψ0) Q) Nv) s /
        ((Real.sqrt M : ℝ) : ℂ) := by
    set c : ℂ := ((Real.sqrt M : ℝ) : ℂ)⁻¹
    have hfn : (fun a' =>
        stdRun (combinedSteps Q (fun j => liftAdvStep (Nv := Nv) (advU j))
            (verUOfComp comp whirX0 whirY0 Nv))
          (permOracleV whirOpY) (liftAdvInit whirX0 whirY0 Nv ψ0) (Q + Nv) (a', H)) =
        c • runWithOracle H (verUOfComp comp whirX0 whirY0 Nv) (permOracleV whirOpY)
          (runWithOracle H (fun j => liftAdvStep (Nv := Nv) (advU j)) (permOracleV whirOpY)
            (liftAdvInit whirX0 whirY0 Nv ψ0) Q) Nv := by
      funext a'
      rw [stdRun_apply (isUnitary_combinedSteps Q hAdvExt hVerU) (isUnitary_permOracleV whirOpY)
        (liftAdvInit whirX0 whirY0 Nv ψ0) (Q + Nv) a' H,
        runWithOracle_combinedSteps H Q (fun j => liftAdvStep (Nv := Nv) (advU j))
          (verUOfComp comp whirX0 whirY0 Nv) (permOracleV whirOpY)
          (liftAdvInit whirX0 whirY0 Nv ψ0) Nv, div_eq_inv_mul]
      rfl
    change verFinalOfComp whirX0 Nv (fun a' =>
      stdRun (combinedSteps Q (fun j => liftAdvStep (Nv := Nv) (advU j))
          (verUOfComp comp whirX0 whirY0 Nv))
        (permOracleV whirOpY) (liftAdvInit whirX0 whirY0 Nv ψ0) (Q + Nv) (a', H)) s = _
    rw [hfn, hVerFin.map_smul, div_eq_inv_mul]; rfl
  have hne' : verFinalOfComp whirX0 Nv (runWithOracle H (verUOfComp comp whirX0 whirY0 Nv)
      (permOracleV whirOpY)
      (runWithOracle H (fun j => liftAdvStep (Nv := Nv) (advU j)) (permOracleV whirOpY)
        (liftAdvInit whirX0 whirY0 Nv ψ0) Q) Nv) s ≠ 0 := by
    intro hz; apply hne; rw [hpt, hz, zero_div]
  rw [verFinal_runWithOracle_verUOfComp_eq_perm] at hne'
  let π := verFullPerm comp whirOpY whirX0 whirY0 Nv H
  let pre := π.symm s
  have hpre_reg : pre.2.2.2 = verRegInit whirX0 whirY0 Nv := by
    by_contra hnot; apply hne'
    change runWithOracle H (fun j => liftAdvStep (Nv := Nv) (advU j)) (permOracleV whirOpY)
      (liftAdvInit whirX0 whirY0 Nv ψ0) Q pre = 0
    rw [runWithOracle_liftAdvStep whirOpY whirX0 whirY0 Nv H hAdvU ψ0 Q pre]; simp [hnot]
  have hs_eq : s = π (pre.1, (pre.2.1, (pre.2.2.1, verRegInit whirX0 whirY0 Nv))) := by
    have hpre_eq : pre = (pre.1, (pre.2.1, (pre.2.2.1, verRegInit whirX0 whirY0 Nv))) := by
      rcases pre with ⟨xP, yP, wP, rP⟩; dsimp only at hpre_reg; rw [hpre_reg]
    rw [← hpre_eq]; exact (π.apply_symm_apply s).symm
  have hspec := verFullPerm_spec comp whirOpY whirX0 whirY0 whirOpY_zero Nv H (pre.1, (pre.2.1, pre.2.2.1))
  rw [← hs_eq] at hspec
  rw [hspec.1]
  exact hspec.2

/-- **Generalized Unconditional QROM Reduction Theorem for `verifyWhirZkWithWeightWith` (`F9 05`):**
For ANY `2 ≤ R ≤ 6` ladder certified at `(7/8)/2^259` with `(ctx.rcAt 0).step0WeightOK259`,
ANY `Q`-query quantum adversary, and ANY `Nv ≥ whirVerifierQueryBound` with `Q + Nv ≤ 2^128`:
`measProb Forge (runVerifierInQromGenWithWeight ...) ≤ (62 / 64) * ((Q + Nv) / 2 ^ 128) ^ 2`! -/
theorem runVerifierInQromGenWithWeight_measProb_le {W_aux : Type*} [Fintype W_aux]
    {ctx : WhirQromGenCtx} (hctx : ctx.OK) (hStep0W : (ctx.rcAt 0).step0WeightOK259)
    (em : ExtraMaskOpening)
    (proofOf : (WhirQromX × (WhirQromY × W_aux)) → ByteArray)
    {advU : ℕ → QState (WhirQromX × (WhirQromY × W_aux)) → QState (WhirQromX × (WhirQromY × W_aux))}
    (hAdvU : ∀ k, IsUnitary (advU k))
    {ψ0 : QState (WhirQromX × (WhirQromY × W_aux))} (hψ0 : IsUnitState ψ0)
    {Q Nv : ℕ} (hNv : whirVerifierQueryBound ≤ Nv) (hN : Q + Nv ≤ 2 ^ 128)
    (Forge : COState (VerState WhirQromX WhirQromY W_aux Nv) WhirQromX WhirQromY → Prop)
    [DecidablePred Forge]
    (hRed : ∀ (s : VerState WhirQromX WhirQromY W_aux Nv) (D : WhirQromX → Option WhirQromY),
      (∃ H : WhirQromX → WhirQromY,
        AllQueriesInDb H D (whirVerCompGenWithWeight ctx em (proofOf (verSavedAdv s)))) →
      Forge (s, D) → WhirDbBadGenWithWeight ctx em D) :
    measProb Forge (runVerifierInQromGenWithWeight ctx em proofOf hAdvU hψ0 Q Nv) ≤
      (62 / 64 : ℝ) * (((Q + Nv : ℕ) : ℝ) / (2 : ℝ) ^ 128) ^ 2 := by
  classical
  let comp := fun a => whirVerCompGenWithWeight ctx em (proofOf a)
  have hAdvExt : ∀ k, IsUnitary (liftAdvStep (Nv := Nv) (advU k)) :=
    fun k => isUnitary_liftAdvStep (hAdvU k)
  have hVerU : ∀ k, IsUnitary (verUOfComp comp whirX0 whirY0 Nv k) :=
    isUnitary_verUOfComp comp whirX0 whirY0 Nv
  have hVerFin : IsUnitary (verFinalOfComp (Y := WhirQromY) (W_aux := W_aux) whirX0 Nv) :=
    isUnitary_verFinalOfComp whirX0 Nv
  have hψ0Ext : IsUnitState (liftAdvInit whirX0 whirY0 Nv ψ0) :=
    isUnitState_liftAdvInit whirX0 whirY0 Nv hψ0
  set coAlg := verCOAlg comp whirOpY whirX0 whirY0 hAdvU hψ0 Q Nv
  set ψ_co := runVerifierInQromGenWithWeight ctx em proofOf hAdvU hψ0 Q Nv
  set φ_std : QState (StdState (VerState WhirQromX WhirQromY W_aux Nv) WhirQromX WhirQromY) :=
    liftAdvStd (verFinalOfComp whirX0 Nv)
      (stdRun (combinedSteps Q (fun k => liftAdvStep (Nv := Nv) (advU k))
          (verUOfComp comp whirX0 whirY0 Nv))
        (permOracleV whirOpY) (liftAdvInit whirX0 whirY0 Nv ψ0) (Q + Nv))
  have hdecomp : decompAll ψ_co = embedStd φ_std := by
    dsimp only [ψ_co, runVerifierInQromGenWithWeight, φ_std, coAlg, verCOAlg]
    rw [decompAll_liftAdv hVerFin,
      decompAll_runAlg_eq_embedStd (isUnitary_permOracleV whirOpY) _ (fun _ => rfl)
        (liftAdvInit whirX0 whirY0 Nv ψ0) rfl (Q + Nv),
      liftAdv_embedStd hVerFin]
    rfl
  have hφ_unit : IsUnitState φ_std :=
    (isUnitary_liftAdvStd hVerFin).preserve_unit
      (isUnitState_stdRun (isUnitary_combinedSteps Q hAdvExt hVerU)
        (isUnitary_permOracleV whirOpY) hψ0Ext (Q + Nv))
  let ErrRec : COState (VerState WhirQromX WhirQromY W_aux Nv) WhirQromX WhirQromY → Prop :=
    fun st => True ∧ ∃ (k : Fin Nv) (p : WhirQromX × WhirQromY),
      verTranscript st.1 k = some p ∧ st.2 p.1 ≠ some p.2
  have hCons : ∀ (s : VerState WhirQromX WhirQromY W_aux Nv) (H : WhirQromX → WhirQromY),
      φ_std (s, H) ≠ 0 → ∀ (k : Fin Nv) (p : WhirQromX × WhirQromY),
        verTranscript s k = some p → H p.1 = p.2 := by
    intro s H hne k p hp
    have hsp := (stdRun_ver_support_spec_gen_weight ctx em proofOf hAdvU ψ0 Q Nv s H hne).2 k
    unfold verTranscript at hp
    cases htk : verTrX s k with
    | none => simp [htk] at hp
    | some x =>
      simp only [htk, Option.map_some, Option.some.injEq] at hp
      subst hp; rw [htk, Option.getD_some] at hsp; exact hsp.symm
  have hSupp : ∀ s D, ψ_co (s, D) ≠ 0 → ∃ H : WhirQromX → WhirQromY, φ_std (s, H) ≠ 0 := by
    intro s D hne
    by_contra hall; push Not at hall
    have hzeroEmb : measProb (fun st : COState _ WhirQromX WhirQromY => st.1 = s) (embedStd φ_std) = 0 := by
      rw [measProb_embedStd _ (fun st => st.1 = s) (fun st => st.1 = s) (fun _ _ => Iff.rfl)]
      rw [measProb, sqNorm]
      refine Finset.sum_eq_zero fun ⟨a, H⟩ _ => ?_
      by_cases ha : a = s
      · subst ha; simp [proj, hall H]
      · simp [proj, ha]
    have hzeroCo : measProb (fun st : COState _ WhirQromX WhirQromY => st.1 = s) ψ_co = 0 := by
      rw [← measProb_adv_decompAll (P := fun a => a = s) ψ_co, hdecomp, hzeroEmb]
    have hle : ‖ψ_co (s, D)‖ ^ 2 ≤ measProb (fun st : COState _ WhirQromX WhirQromY => st.1 = s) ψ_co := by
      rw [measProb, sqNorm]
      have hterm : ‖proj (fun st : COState _ WhirQromX WhirQromY => st.1 = s) ψ_co (s, D)‖ ^ 2 =
          ‖ψ_co (s, D)‖ ^ 2 := by simp [proj]
      rw [← hterm]
      exact Finset.single_le_sum
        (fun st _ => sq_nonneg ‖proj (fun st : COState _ WhirQromX WhirQromY => st.1 = s) ψ_co st‖)
        (Finset.mem_univ (s, D))
    rw [hzeroCo] at hle
    have hnorm0 : ‖ψ_co (s, D)‖ = 0 := by nlinarith [norm_nonneg (ψ_co (s, D))]
    exact hne (norm_eq_zero.mp hnorm0)
  have hUnion : measProb Forge ψ_co ≤
      measProb (fun st => WhirDbBadGenWithWeight ctx em st.2) ψ_co + measProb ErrRec ψ_co := by
    simp only [measProb, sqNorm, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun ⟨s, D⟩ _ => ?_
    by_cases hF : Forge (s, D)
    · by_cases hz : ψ_co (s, D) = 0
      · simp [proj, hz]
      · by_cases hE : ErrRec (s, D)
        · simp only [proj, hF, hE, ↓reduceIte]
          linarith [sq_nonneg ‖if WhirDbBadGenWithWeight ctx em D then ψ_co (s, D) else 0‖]
        · obtain ⟨H, hHne⟩ := hSupp s D hz
          obtain ⟨hTrX, hTrY⟩ := stdRun_ver_support_spec_gen_weight ctx em proofOf hAdvU ψ0 Q Nv s H hHne
          have hAllIn : AllQueriesInDb H D (whirVerCompGenWithWeight ctx em (proofOf (verSavedAdv s))) := by
            refine allQueriesInDb_of_verTrace ((queryBound_whirVerCompGenWithWeight hctx em _).mono hNv)
              (H := H) (D := D) (ans := trYFun whirY0 (verTrY s)) fun k hk x hq => ?_
            let kf : Fin Nv := ⟨k, hk⟩
            have htx : verTrX s kf = some x := (hTrX kf).trans hq
            have hty : verTrY s kf = H x := by
              have h1 := hTrY kf; rw [htx, Option.getD_some] at h1; exact h1
            have hDx : D x = some (H x) := by
              by_contra hneD
              exact hE ⟨trivial, kf, (x, verTrY s kf), by simp [verTranscript, htx], by rwa [hty]⟩
            exact ⟨by simp [trYFun, hk, kf, hty], hDx⟩
          have hBad : WhirDbBadGenWithWeight ctx em D := hRed s D ⟨H, hAllIn⟩ hF
          simp only [proj, hF, hBad, ↓reduceIte]
          linarith [sq_nonneg ‖if ErrRec (s, D) then ψ_co (s, D) else 0‖]
    · simp only [proj, hF, ↓reduceIte, norm_zero, zero_pow two_ne_zero]
      exact add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hDbBound : measProb (fun st => WhirDbBadGenWithWeight ctx em st.2) ψ_co ≤
      (61 / 64 : ℝ) * (((Q + Nv : ℕ) : ℝ) / (2 : ℝ) ^ 128) ^ 2 := by
    dsimp only [ψ_co, runVerifierInQromGenWithWeight]
    rw [measProb_db_liftAdv hVerFin (WhirDbBadGenWithWeight ctx em)]
    exact whir_qrom_gen_weight_db_bound_128_arith hctx hStep0W (isUnitary_permOracleV whirOpY)
      coAlg (fun _ => rfl) hN
  have hRecBound : measProb ErrRec ψ_co ≤
      (1 / 64 : ℝ) * (((Q + Nv : ℕ) : ℝ) / (2 : ℝ) ^ 128) ^ 2 := by
    have h1 := zhandry_recording_error_bound hdecomp verTranscript hCons (fun _ => True)
    have hTrue : measProb (fun _ : StdState (VerState WhirQromX WhirQromY W_aux Nv) WhirQromX WhirQromY => True)
        φ_std = 1 := by
      rw [measProb, sqNorm]
      have : ∀ st, ‖proj (fun _ => True) φ_std st‖ ^ 2 = ‖φ_std st‖ ^ 2 := fun _ => by simp [proj]
      simp_rw [this]; exact hφ_unit
    rw [hTrue, mul_one] at h1
    have hNv1 : 1 ≤ Nv := le_trans (by unfold whirVerifierQueryBound; decide) hNv
    exact h1.trans (whir_recording_error_le hNv1)
  have hSum := add_le_add hDbBound hRecBound
  linarith [hUnion, hSum]


section GenStageSteps
open Polynomial Cryptix.CertiWHIR.Multilinear Cryptix.CertiWHIR.WhirMCA

/-- Polymorphic intermediate round step parameterized by `entryAt`, shared cleanly between
`whirInterRoundGen_step` (standard) and `whirInterRoundGenWithWeight_step` (`F9 05`). -/
private theorem whirInterRoundGen_step_poly
    {ctx : WhirQromGenCtx} (hctx : ctx.OK) {D : WhirQromX → Option WhirQromY}
    (hNoCol : ¬ DbHasCollision whirObs D)
    {k : ℕ} (hk1 : 1 ≤ k) (hkNext : k + 1 < ctx.numRounds)
    (entryAt : (WhirQromX → Option WhirQromY) → Digest64 → Option (RoundEntryState (ctx.mAt (k + 1) + 3)))
    (hNoSc1 : ∀ stP d y, D (absorb1Key ((6 * k + 2).toUInt64 + 1) stP d) = some y →
      ¬ whirInterSc1BadAtGen ctx k entryAt D stP (digest64Bytes d) y)
    (hNoSc2 : ∀ stP d y, D (absorb1Key ((6 * k + 2).toUInt64 + 2) stP d) = some y →
      ¬ whirInterSc2BadAtGen ctx k entryAt (6 * k + 2).toUInt64 D stP (digest64Bytes d) y)
    (hNoSc3 : ∀ stP d y, D (absorb1Key ((6 * k + 2).toUInt64 + 3) stP d) = some y →
      ¬ whirInterSc3BadAtGen ctx k entryAt (6 * k + 2).toUInt64 D stP (digest64Bytes d) y)
    (hNoOod : ∀ stP d y, D (absorb1Key ((6 * k + 2).toUInt64 + 4) stP d) = some y →
      ¬ whirInterOodBadAtGen ctx (k + 1) D (digest64Bytes d) y)
    (hNoPow : ∀ nonce stP y, D (powKey nonce stP) = some y →
      (∃ info, dbAbsorbInfo D stP = some info ∧ info.1 = (6 * k + 2).toUInt64 + 5) →
      ¬ whirInterPowBadAtGen ctx k (k + 1) entryAt (6 * k + 2).toUInt64 D stP y)
    {stIn : Digest64} {eIn : RoundEntryState (ctx.mAt k)}
    {curIn : TwoCursor} {chIn : V7Challenger} {claimIn : GoldilocksExt5} {curRoot : Digest64}
    {batchGamma : GoldilocksExt5} {zookRhoOpt : Option GoldilocksExt5} {foldStartOut : ℕ}
    (heInCDb : entryAt D stIn =
      some (castRoundEntry (WhirQromGenCtx.OK.mAt_step (by omega : k < ctx.numRounds)) eIn))
    (hmIn : ChMeta chIn (6 * k + 2).toUInt64 stIn ByteArray.empty)
    (heInRoot : eIn.root = curRoot)
    (hclIn : eIn.claim = GoldilocksExt5.toModel claimIn)
    (rd : WhirInterRoundData (whirOracleOfDbFor ctx.numRounds D) ctx.pAct k curIn chIn claimIn curRoot
      batchGamma zookRhoOpt (ctx.rcAt k).numQueries foldStartOut)
    (kd : InterRoundKeysInDbGen ctx.numRounds D ctx.pAct k (6 * k + 2).toUInt64 curIn chIn claimIn curRoot
      batchGamma zookRhoOpt (ctx.rcAt k).numQueries foldStartOut rd) :
    ∃ (eOut : RoundEntryState (ctx.mAt (k + 1))) (qPts : Fin (ctx.rcAt k).numQueries → Fp5Model),
      dbInterNextEntryGen ctx k entryAt (6 * k + 2).toUInt64 D (kd.yAbsPow 0) = some eOut ∧
      eOut.root = rd.nextRoot ∧
      eOut.claim = GoldilocksExt5.toModel rd.claimOut ∧
      eOut.wt = whirWeightShift
        (foldFirst (GoldilocksExt5.toModel rd.roundAlphas[2]!)
          (foldFirst (GoldilocksExt5.toModel rd.roundAlphas[1]!)
            (foldFirst (GoldilocksExt5.toModel rd.roundAlphas[0]!)
              (castRoundEntry (WhirQromGenCtx.OK.mAt_step (by omega : k < ctx.numRounds)) eIn).wt)))
        (GoldilocksExt5.toModel rd.shiftRand)
        (GoldilocksExt5.toModel (rd.nextOod[0]!).1)
        (GoldilocksExt5.toModel (rd.nextOod[1]!).1) qPts ∧
      (∀ j : Fin (ctx.rcAt k).numQueries, qPts j = GoldilocksExt5.toModel (rd.foldedQueries[j.val]!).1) ∧
      rd.nextOod.size = 2 ∧
      rd.foldedQueries.size = (ctx.rcAt k).numQueries ∧
      ((∃ PNext ∈ dbRoundJohnsonList D ctx.pAct (k + 1) (ctx.rcAt (k + 1)) eOut.root,
          eOut.claim = whirClaimSum eOut.wt (polyTable (ctx.mAt (k + 1)) PNext)) →
        ∃ PIn ∈ dbRoundJohnsonList D ctx.pAct k (ctx.rcAt k) eIn.root,
          eIn.claim = whirClaimSum eIn.wt (polyTable (ctx.mAt k) PIn)) := by
  subst heInRoot
  have hkLt : k < ctx.numRounds := by omega
  have hR6 := hctx.numRoundsLe6
  let H := whirOracleOfDbFor ctx.numRounds D
  let rBase : UInt64 := (6 * k + 2).toUInt64
  let mOut := ctx.mAt (k + 1)
  let eInC : RoundEntryState (mOut + 3) := castRoundEntry (WhirQromGenCtx.OK.mAt_step hkLt) eIn
  have hk3Act : ctx.pAct.foldingFactor = 3 := by
    unfold WhirQromGenCtx.pAct; cases ctx.p.mode <;> exact hctx.foldK3
  have hood2Act : ctx.pAct.oodSamples = 2 := by
    unfold WhirQromGenCtx.pAct; cases ctx.p.mode <;> exact hctx.ood2
  have hsaltLe := shapeValid_zkSaltBytes_le_qrom_gen hctx
  have h23 : (2 : ℕ) ^ 3 = 8 := rfl
  -- Round-number arithmetic helpers
  have hrSc1 : (rBase + 1).toNat = 6 * k + 3 := by dsimp only [rBase]; simp [Nat.toUInt64, UInt64.toNat_add]; omega
  have hrSc2 : (rBase + 2).toNat = 6 * k + 4 := by dsimp only [rBase]; simp [Nat.toUInt64, UInt64.toNat_add]; omega
  have hrSc3 : (rBase + 3).toNat = 6 * k + 5 := by dsimp only [rBase]; simp [Nat.toUInt64, UInt64.toNat_add]; omega
  have hrOod : (rBase + 4).toNat = 6 * k + 6 := by dsimp only [rBase]; simp [Nat.toUInt64, UInt64.toNat_add]; omega
  have hrFl5 : (rBase + 5).toNat = 6 * k + 7 := by dsimp only [rBase]; simp [Nat.toUInt64, UInt64.toNat_add]; omega
  have hrPow : (rBase + 6).toNat = 6 * k + 8 := by dsimp only [rBase]; simp [Nat.toUInt64, UInt64.toNat_add]; omega
  have hrAbs1 : isWhirAbsSqzRoundFor ctx.numRounds (rBase + 1) = true := by
    unfold isWhirAbsSqzRoundFor; simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, hrSc1]
    left; left; right; exact ⟨⟨by omega, by omega⟩, by omega⟩
  have hrAbs2 : isWhirAbsSqzRoundFor ctx.numRounds (rBase + 2) = true := by
    unfold isWhirAbsSqzRoundFor; simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, hrSc2]
    left; left; right; exact ⟨⟨by omega, by omega⟩, by omega⟩
  have hrAbs3 : isWhirAbsSqzRoundFor ctx.numRounds (rBase + 3) = true := by
    unfold isWhirAbsSqzRoundFor; simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, hrSc3]
    left; left; right; exact ⟨⟨by omega, by omega⟩, by omega⟩
  have hrAbs4 : isWhirAbsSqzRoundFor ctx.numRounds (rBase + 4) = true := by
    unfold isWhirAbsSqzRoundFor; simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, hrOod]
    left; left; right; exact ⟨⟨by omega, by omega⟩, by omega⟩
  have hrPow6 : isWhirPowRoundFor ctx.numRounds (rBase + 6) = true := by
    unfold isWhirPowRoundFor; simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, hrPow]
    right; exact ⟨⟨by omega, by omega⟩, by omega⟩
  -- === 3 sumcheck steps ===
  obtain ⟨_, hchSc0, hchScL, hsig0, hsigL⟩ := kd.hSc0
  obtain ⟨_, _, _, hsc0_s, hsc0_e⟩ := kd.hScStep 0
  obtain ⟨_, _, _, hsc1_s, hsc1_e⟩ := kd.hScStep 1
  obtain ⟨_, _, _, hsc2_s, hsc2_e⟩ := kd.hScStep 2
  change sampleChallengeExt5With H
    (observeTaggedWith H (kd.chsSc 0) .whirSumcheck (encodeSumcheckRound (kd.c0s 0) (kd.c2s 0))) =
    some (kd.chsSc 1, rd.roundAlphas[0]!) at hsc0_s
  change kd.sigmasSc 1 = sumcheckEvalDeg2 (kd.c0s 0)
    (sumcheckRecoverC1 (kd.sigmasSc 0) (kd.c0s 0) (kd.c2s 0)) (kd.c2s 0) rd.roundAlphas[0]! at hsc0_e
  change sampleChallengeExt5With H
    (observeTaggedWith H (kd.chsSc 1) .whirSumcheck (encodeSumcheckRound (kd.c0s 1) (kd.c2s 1))) =
    some (kd.chsSc 2, rd.roundAlphas[1]!) at hsc1_s
  change kd.sigmasSc 2 = sumcheckEvalDeg2 (kd.c0s 1)
    (sumcheckRecoverC1 (kd.sigmasSc 1) (kd.c0s 1) (kd.c2s 1)) (kd.c2s 1) rd.roundAlphas[1]! at hsc1_e
  change sampleChallengeExt5With H
    (observeTaggedWith H (kd.chsSc 2) .whirSumcheck (encodeSumcheckRound (kd.c0s 2) (kd.c2s 2))) =
    some (kd.chsSc (Fin.last 3), rd.roundAlphas[2]!) at hsc2_s
  change kd.sigmasSc (Fin.last 3) = sumcheckEvalDeg2 (kd.c0s 2)
    (sumcheckRecoverC1 (kd.sigmasSc 2) (kd.c0s 2) (kd.c2s 2)) (kd.c2s 2) rd.roundAlphas[2]! at hsc2_e
  rw [hchSc0] at hsc0_s; rw [hsig0] at hsc0_e
  have heInCRoot : eInC.root = eIn.root := castRoundEntry_root _ eIn
  have heInCCl : eInC.claim = GoldilocksExt5.toModel claimIn := (castRoundEntry_claim _ eIn).trans hclIn
  let w₀ := dbExtractRoundWord D ctx.pAct k eInC.root
  let L₀ := dbRoundJohnsonList D ctx.pAct k (ctx.rcAt k) eInC.root
  -- Step 1 (`rBase + 1`)
  obtain ⟨yS0, yA1, hDS0, hDA1, hm1⟩ := kd.hScDb 0
  have hr1E : rBase + (0 + 1 : ℕ).toUInt64 = rBase + 1 := rfl
  change D (absorb1Key (rBase + (0 + 1 : ℕ).toUInt64) (kd.chsSc 0).state (yS0 0)) = some yA1 at hDA1
  change ChMeta (kd.chsSc 1) (rBase + (0 + 1 : ℕ).toUInt64) (yA1 0) ByteArray.empty at hm1
  rw [hr1E, hchSc0, hmIn.2.2.2.1] at hDA1; rw [hr1E] at hm1
  have hdS0 : H.hashBytes .whirSumcheck (encodeSumcheckRound (kd.c0s 0) (kd.c2s 0)) = yS0 0 :=
    whirOracleOfDbFor_hashBytes_ne_sqz (by decide) (scRoundBytes_size_le _ _) hDS0
  have hPreS0 := dbPreimageSc_of_noCol hNoCol hDS0
  have hm_sc0 : ChMeta (observeTaggedWith H chIn .whirSumcheck (encodeSumcheckRound (kd.c0s 0) (kd.c2s 0)))
      rBase stIn (digest64Bytes (yS0 0)) := by
    unfold observeTaggedWith; rw [hdS0]; exact observeDigest64_meta_empty hmIn (yS0 0)
  obtain ⟨_, hal1⟩ := chFlushWith_aligned_abs_for (R := ctx.numRounds) hNoCol hm_sc0
    (by rw [digest64Bytes_size]; decide) hrAbs1 (absorbMsg_digest64_size_le (rBase + 1) _ _) hDA1
  have hNoHit1 : ¬ xofHit1 (xofWords fun i : Fin 24 => yA1 i.succ) fun α0M =>
      lineFoldMcaBad (cosetDom1 (ctx.logDomAt k) (ctx.logLeavesAt k))
        ((ctx.rcAt k).cert.d / 2) (((ctx.rcAt k).cert.thrLo + 2 ^ 1 - 1) / 2 ^ 1)
        (evenWord w₀ (cosetRep1 (ctx.logDomAt k) (ctx.logLeavesAt k)))
        (oddWord w₀ (cosetRep1 (ctx.logDomAt k) (ctx.logLeavesAt k))) α0M ∨
      scStepBad (m := mOut + 2) L₀ (fun P => polyTable (mOut + 3) P) eInC.wt
        eInC.claim (GoldilocksExt5.toModel (kd.c0s 0)) (GoldilocksExt5.toModel (kd.c2s 0)) α0M :=
    fun hh => hNoSc1 stIn (yS0 0) yA1 hDA1
      ⟨yS0 0, eInC, kd.c0s 0, kd.c2s 0, decodeDigest64_digest64Bytes _, heInCDb, hPreS0, hh⟩
  obtain ⟨p1, x1, hsc1, hNoBad1'⟩ := xofHit1_not_elim hNoHit1
  have hα0Eq := (sampleChallengeExt5With_eq_of_aligned_some hal1 hsc1 hsc0_s).1
  have hNoBad1 : ¬ (lineFoldMcaBad (cosetDom1 (ctx.logDomAt k) (ctx.logLeavesAt k))
        ((ctx.rcAt k).cert.d / 2) (((ctx.rcAt k).cert.thrLo + 1) / 2)
        (evenWord w₀ (cosetRep1 (ctx.logDomAt k) (ctx.logLeavesAt k)))
        (oddWord w₀ (cosetRep1 (ctx.logDomAt k) (ctx.logLeavesAt k)))
        (GoldilocksExt5.toModel rd.roundAlphas[0]!) ∨
      scStepBad (m := mOut + 2) L₀ (fun P => polyTable (mOut + 3) P) eInC.wt
        eInC.claim (GoldilocksExt5.toModel (kd.c0s 0)) (GoldilocksExt5.toModel (kd.c2s 0))
        (GoldilocksExt5.toModel rd.roundAlphas[0]!)) := by
    have : ((ctx.rcAt k).cert.thrLo + 2 ^ 1 - 1) / 2 ^ 1 = ((ctx.rcAt k).cert.thrLo + 1) / 2 := by omega
    rw [← this, hα0Eq]; exact hNoBad1'
  let s1 : InterSc1State mOut := ⟨eInC, kd.c0s 0, kd.c2s 0, rd.roundAlphas[0]!⟩
  have hs1Db : dbInterSc1 entryAt rBase D (yA1 0) = some s1 :=
    dbInterSc1_eq (dbAbsorbInfo_of_noCol hNoCol hDA1) heInCDb hPreS0 (hα0Eq ▸ hsc1)
  have hs1Cl : s1.claim1 = GoldilocksExt5.toModel (kd.sigmasSc 1) := by
    unfold InterSc1State.claim1; dsimp only [s1]; rw [heInCCl, hsc0_e, sumcheckEvalDeg2_refines]
  -- Step 2 (`rBase + 2`)
  obtain ⟨yS1, yA2, hDS1, hDA2, hm2⟩ := kd.hScDb 1
  have hr2E : rBase + (1 + 1 : ℕ).toUInt64 = rBase + 2 := rfl
  have hr12 : (rBase + 1) + 1 = rBase + 2 := by rw [add_assoc]; rfl
  change D (absorb1Key (rBase + (1 + 1 : ℕ).toUInt64) (kd.chsSc 1).state (yS1 0)) = some yA2 at hDA2
  change ChMeta (kd.chsSc 2) (rBase + (1 + 1 : ℕ).toUInt64) (yA2 0) ByteArray.empty at hm2
  rw [hr2E, hm1.2.2.2.1] at hDA2; rw [hr2E] at hm2
  have hdS1 : H.hashBytes .whirSumcheck (encodeSumcheckRound (kd.c0s 1) (kd.c2s 1)) = yS1 0 :=
    whirOracleOfDbFor_hashBytes_ne_sqz (by decide) (scRoundBytes_size_le _ _) hDS1
  have hPreS1 := dbPreimageSc_of_noCol hNoCol hDS1
  have hm_sc1 : ChMeta (observeTaggedWith H (kd.chsSc 1) .whirSumcheck (encodeSumcheckRound (kd.c0s 1) (kd.c2s 1)))
      (rBase + 1) (yA1 0) (digest64Bytes (yS1 0)) := by
    unfold observeTaggedWith; rw [hdS1]; exact observeDigest64_meta_empty hm1 (yS1 0)
  obtain ⟨_, hal2⟩ := chFlushWith_aligned_abs_for (R := ctx.numRounds) hNoCol hm_sc1
    (by rw [digest64Bytes_size]; decide) (hr12.symm ▸ hrAbs2)
    (absorbMsg_digest64_size_le ((rBase + 1) + 1) _ _) (by rw [hr12]; exact hDA2)
  let α0M := GoldilocksExt5.toModel rd.roundAlphas[0]!
  let w₁ := foldWordStep α0M w₀ (cosetRep1 (ctx.logDomAt k) (ctx.logLeavesAt k))
  have hNoHit2 : ¬ xofHit1 (xofWords fun i : Fin 24 => yA2 i.succ) fun α1M =>
      lineFoldMcaBad (cosetDom2 (ctx.logDomAt k) (ctx.logLeavesAt k))
        ((ctx.rcAt k).cert.d / 4) (((ctx.rcAt k).cert.thrLo + 2 ^ 2 - 1) / 2 ^ 2)
        (evenWord w₁ (cosetRep2 (ctx.logDomAt k) (ctx.logLeavesAt k)))
        (oddWord w₁ (cosetRep2 (ctx.logDomAt k) (ctx.logLeavesAt k))) α1M ∨
      scStepBad (m := mOut + 1) L₀ (fun P => foldFirst α0M (polyTable (mOut + 3) P)) s1.wt1
        s1.claim1 (GoldilocksExt5.toModel (kd.c0s 1)) (GoldilocksExt5.toModel (kd.c2s 1)) α1M :=
    fun hh => hNoSc2 (yA1 0) (yS1 0) yA2 hDA2
      ⟨yS1 0, s1, kd.c0s 1, kd.c2s 1, decodeDigest64_digest64Bytes _, hs1Db, hPreS1, hh⟩
  obtain ⟨p2, x2, hsc2, hNoBad2'⟩ := xofHit1_not_elim hNoHit2
  have hα1Eq := (sampleChallengeExt5With_eq_of_aligned_some hal2 hsc2 hsc1_s).1
  have hNoBad2 : ¬ (lineFoldMcaBad (cosetDom2 (ctx.logDomAt k) (ctx.logLeavesAt k))
        ((ctx.rcAt k).cert.d / 4) (((ctx.rcAt k).cert.thrLo + 3) / 4)
        (evenWord w₁ (cosetRep2 (ctx.logDomAt k) (ctx.logLeavesAt k)))
        (oddWord w₁ (cosetRep2 (ctx.logDomAt k) (ctx.logLeavesAt k)))
        (GoldilocksExt5.toModel rd.roundAlphas[1]!) ∨
      scStepBad (m := mOut + 1) L₀ (fun P => foldFirst α0M (polyTable (mOut + 3) P)) s1.wt1
        s1.claim1 (GoldilocksExt5.toModel (kd.c0s 1)) (GoldilocksExt5.toModel (kd.c2s 1))
        (GoldilocksExt5.toModel rd.roundAlphas[1]!)) := by
    have : ((ctx.rcAt k).cert.thrLo + 2 ^ 2 - 1) / 2 ^ 2 = ((ctx.rcAt k).cert.thrLo + 3) / 4 := by omega
    rw [← this, hα1Eq]; exact hNoBad2'
  let s2 : InterSc2State mOut := ⟨s1, kd.c0s 1, kd.c2s 1, rd.roundAlphas[1]!⟩
  have hs2Db : dbInterSc2 entryAt rBase D (yA2 0) = some s2 :=
    dbInterSc2_eq (dbAbsorbInfo_of_noCol hNoCol hDA2) hs1Db hPreS1 (hα1Eq ▸ hsc2)
  have hs2Cl : s2.claim2 = GoldilocksExt5.toModel (kd.sigmasSc 2) := by
    unfold InterSc2State.claim2; dsimp only [s2]; rw [hs1Cl, hsc1_e, sumcheckEvalDeg2_refines]
  -- Step 3 (`rBase + 3`)
  obtain ⟨yS2, yA3, hDS2, hDA3, hm3'⟩ := kd.hScDb 2
  have hr3E : rBase + (2 + 1 : ℕ).toUInt64 = rBase + 3 := rfl
  have hr23 : (rBase + 2) + 1 = rBase + 3 := by rw [add_assoc]; rfl
  change D (absorb1Key (rBase + (2 + 1 : ℕ).toUInt64) (kd.chsSc 2).state (yS2 0)) = some yA3 at hDA3
  change ChMeta (kd.chsSc (Fin.last 3)) (rBase + (2 + 1 : ℕ).toUInt64) (yA3 0) ByteArray.empty at hm3'
  rw [hr3E, hm2.2.2.2.1] at hDA3; rw [hr3E] at hm3'
  have hm3 : ChMeta rd.t1 (rBase + 3) (yA3 0) ByteArray.empty := by rwa [← hchScL]
  have hdS2 : H.hashBytes .whirSumcheck (encodeSumcheckRound (kd.c0s 2) (kd.c2s 2)) = yS2 0 :=
    whirOracleOfDbFor_hashBytes_ne_sqz (by decide) (scRoundBytes_size_le _ _) hDS2
  have hPreS2 := dbPreimageSc_of_noCol hNoCol hDS2
  have hm_sc2 : ChMeta (observeTaggedWith H (kd.chsSc 2) .whirSumcheck (encodeSumcheckRound (kd.c0s 2) (kd.c2s 2)))
      (rBase + 2) (yA2 0) (digest64Bytes (yS2 0)) := by
    unfold observeTaggedWith; rw [hdS2]; exact observeDigest64_meta_empty hm2 (yS2 0)
  obtain ⟨_, hal3⟩ := chFlushWith_aligned_abs_for (R := ctx.numRounds) hNoCol hm_sc2
    (by rw [digest64Bytes_size]; decide) (hr23.symm ▸ hrAbs3)
    (absorbMsg_digest64_size_le ((rBase + 2) + 1) _ _) (by rw [hr23]; exact hDA3)
  let α1M := GoldilocksExt5.toModel rd.roundAlphas[1]!
  let w₂ := foldWordStep α1M w₁ (cosetRep2 (ctx.logDomAt k) (ctx.logLeavesAt k))
  have hNoHit3 : ¬ xofHit1 (xofWords fun i : Fin 24 => yA3 i.succ) fun α2M =>
      lineFoldMcaBad (cosetDom3 (ctx.logDomAt k) (ctx.logLeavesAt k))
        ((ctx.rcAt k).cert.d / 8) (((ctx.rcAt k).cert.thrLo + 2 ^ 3 - 1) / 2 ^ 3)
        (evenWord w₂ (cosetRep3 (ctx.logDomAt k) (ctx.logLeavesAt k)))
        (oddWord w₂ (cosetRep3 (ctx.logDomAt k) (ctx.logLeavesAt k))) α2M ∨
      scStepBad (m := mOut) L₀ (fun P => foldFirst α1M (foldFirst α0M (polyTable (mOut + 3) P))) s2.wt2
        s2.claim2 (GoldilocksExt5.toModel (kd.c0s 2)) (GoldilocksExt5.toModel (kd.c2s 2)) α2M :=
    fun hh => hNoSc3 (yA2 0) (yS2 0) yA3 hDA3
      ⟨yS2 0, s2, kd.c0s 2, kd.c2s 2, decodeDigest64_digest64Bytes _, hs2Db, hPreS2, hh⟩
  obtain ⟨p3, x3, hsc3, hNoBad3'⟩ := xofHit1_not_elim hNoHit3
  have hα2Eq := (sampleChallengeExt5With_eq_of_aligned_some hal3 hsc3 hsc2_s).1
  have hNoBad3 : ¬ (lineFoldMcaBad (cosetDom3 (ctx.logDomAt k) (ctx.logLeavesAt k))
        ((ctx.rcAt k).cert.d / 8) (((ctx.rcAt k).cert.thrLo + 7) / 8)
        (evenWord w₂ (cosetRep3 (ctx.logDomAt k) (ctx.logLeavesAt k)))
        (oddWord w₂ (cosetRep3 (ctx.logDomAt k) (ctx.logLeavesAt k)))
        (GoldilocksExt5.toModel rd.roundAlphas[2]!) ∨
      scStepBad (m := mOut) L₀ (fun P => foldFirst α1M (foldFirst α0M (polyTable (mOut + 3) P))) s2.wt2
        s2.claim2 (GoldilocksExt5.toModel (kd.c0s 2)) (GoldilocksExt5.toModel (kd.c2s 2))
        (GoldilocksExt5.toModel rd.roundAlphas[2]!)) := by
    have : ((ctx.rcAt k).cert.thrLo + 2 ^ 3 - 1) / 2 ^ 3 = ((ctx.rcAt k).cert.thrLo + 7) / 8 := by omega
    rw [← this, hα2Eq]; exact hNoBad3'
  let s3 : InterSc3State mOut := ⟨s2, kd.c0s 2, kd.c2s 2, rd.roundAlphas[2]!⟩
  have hs3Db : dbInterSc3 entryAt rBase D (yA3 0) = some s3 :=
    dbInterSc3_eq (dbAbsorbInfo_of_noCol hNoCol hDA3) hs2Db hPreS2 (hα2Eq ▸ hsc3)
  have hs3Cl : s3.claim3 = GoldilocksExt5.toModel rd.claim1 := by
    unfold InterSc3State.claim3; dsimp only [s3]
    rw [hs2Cl, ← hsigL, hsc2_e, sumcheckEvalDeg2_refines]
  -- === Step 4 (`rBase + 4`): nextRoot + nextOod pts ===
  have hoodsN : readOodSamplesWith H rd.c2 (rd.t1.observeDigest64 rd.nextRoot) 2 =
      some (rd.c3, rd.t3, rd.nextOod) := by rw [← hood2Act]; exact rd.hoods
  obtain ⟨hoSz, chs1, _, chs2, h10, h20, h2L, _, _, h1st, h2st⟩ := readOodSamplesWith_extract hoodsN
  have ho0E : rd.nextOod[0]! = rd.nextOod[0]'(by omega) := getElem!_pos rd.nextOod 0 (by omega)
  have ho1E : rd.nextOod[1]! = rd.nextOod[1]'(by omega) := getElem!_pos rd.nextOod 1 (by omega)
  have hr34 : (rBase + 3) + 1 = rBase + 4 := by rw [add_assoc]; rfl
  have hDRoot : D (absorb1Key (rBase + 4) (yA3 0) rd.nextRoot) = some kd.yRoot := by
    have h := kd.hRootDb; rw [hm3.2.2.2.1] at h; exact h
  have hm_nr : ChMeta (chs1 0) (rBase + 3) (yA3 0) (digest64Bytes rd.nextRoot) := by
    rw [h10]; exact observeDigest64_meta_empty hm3 rd.nextRoot
  obtain ⟨hmFl4, hal4⟩ := chFlushWith_aligned_abs_for (R := ctx.numRounds) hNoCol hm_nr
    (by rw [digest64Bytes_size]; decide) (hr34.symm ▸ hrAbs4)
    (absorbMsg_digest64_size_le ((rBase + 3) + 1) _ _) (by rw [hr34]; exact hDRoot)
  have hNoHit4 : ¬ xofHit2 (xofWords fun i : Fin 24 => kd.yRoot i.succ)
      (fun z0 => ∃ P₁ ∈ dbRoundJohnsonList D ctx.pAct (k + 1) (ctx.rcAt (k + 1)) rd.nextRoot,
        ∃ P₂ ∈ dbRoundJohnsonList D ctx.pAct (k + 1) (ctx.rcAt (k + 1)) rd.nextRoot,
          P₁ ≠ P₂ ∧ P₁.eval z0 = P₂.eval z0)
      (fun _ _ => False) := fun hh =>
    hNoOod (yA3 0) rd.nextRoot kd.yRoot hDRoot ⟨rd.nextRoot, decodeDigest64_digest64Bytes _, hh⟩
  obtain ⟨p4a, z0', p4b, z1', hsc4a, hsc4c, hsc4, hNoOodCol, _⟩ := xofHit2_not_elim hNoHit4
  have hs0 := h1st 0
  change sampleChallengeExt5With H (chs1 0) = some (chs1 1, (rd.nextOod[0]'(by omega)).1) at hs0
  rw [← ho0E] at hs0
  obtain ⟨hz0Eq, hal4b⟩ := sampleChallengeExt5With_eq_of_aligned_some hal4 hsc4a hs0
  have hfl4_1 : chFlushWith H (chs1 1) = chs1 1 := by
    have hm4a := sampleChallengeExt5With_meta hmFl4 hs0
    unfold chFlushWith; simp [hm4a.2.2.2.2]
  have hs1 := h1st 1
  change sampleChallengeExt5With H (chs1 1) = some (chs1 (Fin.last 2), (rd.nextOod[1]'(by omega)).1) at hs1
  rw [← ho1E] at hs1
  have hz1Eq := (sampleChallengeExt5With_eq_of_aligned_some (by rwa [hfl4_1]) hsc4c hs1).1
  have hOodUniq : ∀ P₁ ∈ dbRoundJohnsonList D ctx.pAct (k + 1) (ctx.rcAt (k + 1)) rd.nextRoot,
      ∀ P₂ ∈ dbRoundJohnsonList D ctx.pAct (k + 1) (ctx.rcAt (k + 1)) rd.nextRoot,
        P₁.eval (GoldilocksExt5.toModel (rd.nextOod[0]!).1) =
          P₂.eval (GoldilocksExt5.toModel (rd.nextOod[0]!).1) → P₁ = P₂ := by
    intro P₁ hP₁ P₂ hP₂ hev; by_contra hne
    exact hNoOodCol ⟨P₁, hP₁, P₂, hP₂, hne, by rw [← hz0Eq]; exact hev⟩
  let s4 : InterOodPtState mOut := ⟨s3, rd.nextRoot, (rd.nextOod[0]!).1, (rd.nextOod[1]!).1⟩
  have hs4Db : dbInterOodPt entryAt rBase D (kd.yRoot 0) = some s4 :=
    dbInterOodPt_eq (dbAbsorbInfo_of_noCol hNoCol hDRoot) hs3Db (hz0Eq ▸ hz1Eq ▸ hsc4)
  have hm4_1 : ChMeta (chs1 1) (rBase + 4) (kd.yRoot 0) ByteArray.empty := by
    rw [← hr34]; exact sampleChallengeExt5With_meta hmFl4 hs0
  have hm4_2 : ChMeta (chs2 0) (rBase + 4) (kd.yRoot 0) ByteArray.empty := by
    rw [h20]; exact sampleChallengeExt5With_meta (by rw [hfl4_1]; exact hm4_1) hs1
  -- === Step 5 & 6 (`rBase + 5, +6`) ===
  have hdO0 : H.hashBytes .whirOod (GoldilocksExt5.pushBytes ByteArray.empty (rd.nextOod[0]!).2) = kd.yOod0 0 :=
    whirOracleOfDbFor_hashBytes_ne_sqz (by decide) (ext5Bytes_size_le _) kd.hOod0Db
  have hdO1 : H.hashBytes .whirOod (GoldilocksExt5.pushBytes ByteArray.empty (rd.nextOod[1]!).2) = kd.yOod1 0 :=
    whirOracleOfDbFor_hashBytes_ne_sqz (by decide) (ext5Bytes_size_le _) kd.hOod1Db
  have hPreO0 := dbPreimageExt5_of_noCol hNoCol kd.hOod0Db
  have hPreO1 := dbPreimageExt5_of_noCol hNoCol kd.hOod1Db
  have hm_ood1 : ChMeta (chs2 1) (rBase + 4) (kd.yRoot 0) (digest64Bytes (kd.yOod0 0)) := by
    have hst0 := (h2st 0).2
    change chs2 1 = observeTaggedWith H (chs2 0) .whirOod
      (GoldilocksExt5.pushBytes ByteArray.empty (rd.nextOod[0]'(by omega)).2) at hst0
    rw [← ho0E] at hst0; rw [hst0]; unfold observeTaggedWith; rw [hdO0]
    exact observeDigest64_meta_empty hm4_2 (kd.yOod0 0)
  have hm_ood2 : ChMeta rd.t3 (rBase + 4) (kd.yRoot 0) (digest64PairBytes (kd.yOod0 0) (kd.yOod1 0)) := by
    have hst1 := (h2st 1).2
    change chs2 (Fin.last 2) = observeTaggedWith H (chs2 1) .whirOod
      (GoldilocksExt5.pushBytes ByteArray.empty (rd.nextOod[1]'(by omega)).2) at hst1
    rw [← ho1E] at hst1; rw [← h2L, hst1]; unfold observeTaggedWith; rw [hdO1]
    exact observeDigest64_meta_one hm_ood1 (kd.yOod1 0)
  have hr45 : (rBase + 4) + 1 = rBase + 5 := by rw [add_assoc]; rfl
  have hr56 : (rBase + 5) + 1 = rBase + 6 := by rw [add_assoc]; rfl
  obtain ⟨hmFl5, _, _, _⟩ := chFlushWith_meta_for (R := ctx.numRounds) hm_ood2
    (by rw [digest64PairBytes_size]; decide)
    (absorbMsg_digest64Pair_size_le ((rBase + 4) + 1) _ _ _) (by rw [hr45]; exact kd.hFlDb)
  have hdPowEq : H.hashBytes .whirPow (powMsg kd.nonce.val (kd.yFl 0)) = kd.yPow 0 :=
    whirOracleOfDbFor_hashBytes_ne_sqz (by decide) (powMsg_size_le _ _) kd.hPowDb
  have hpowUnp : kd.tPow = chFlushWith H rd.t3 ∧ kd.dPow = kd.yPow 0 :=
    powDigestWith_unp kd.hPowExt.2.1 hmFl5.2.2.2.1 hdPowEq
  have hm_t4 : ChMeta rd.t4 (rBase + 5) (kd.yFl 0) (digest64Bytes (kd.yPow 0)) := by
    rw [kd.hPowExt.2.2.2, hpowUnp.1, hpowUnp.2, ← hr45]
    exact observeDigest64_meta_empty hmFl5 (kd.yPow 0)
  obtain ⟨_, hal6⟩ := chFlushWith_aligned_pow_for (R := ctx.numRounds) hNoCol hm_t4
    (hr56.symm ▸ hrPow6) (by rw [hr56]; exact kd.hAbsPowDb) kd.hPowDb rfl
  have hqBound := hctx.qBound k hkLt
  have hqLe192 : (ctx.rcAt k).numQueries ≤ 192 := by omega
  obtain ⟨halAfterQ, hqSz, hqVal⟩ :=
    sampleQueryIndicesWith_eq_of_aligned_flush hal6 (hctx.qPos k hkLt) hqLe192 rd.hqs
  let s5 : InterOodValState mOut := ⟨s4, (rd.nextOod[0]!).2, (rd.nextOod[1]!).2⟩
  have hAbs5 := dbAbsorbInfo_of_noCol hNoCol kd.hFlDb
  have hs5Db : dbInterOodVal entryAt rBase D (kd.yFl 0) = some s5 :=
    dbInterOodVal_eq hAbs5 hs4Db hPreO0 hPreO1
  have hNoPowK : ¬ whirInterPowBadAtGen ctx k (k + 1) entryAt rBase D (kd.yFl 0) kd.yPow :=
    hNoPow kd.nonce.val (kd.yFl 0) kd.yPow kd.hPowDb ⟨_, hAbs5, rfl⟩
  have hlogLt : ctx.logLeavesAt k < 64 := by
    have := hctx.domEq k hkLt; have := hctx.domLe32 k hkLt; omega
  let wsPow := xofWords fun i : Fin 24 => kd.yPow i.succ
  let qIdx : Fin (ctx.rcAt k).numQueries → Fin (2 ^ ctx.logLeavesAt k) := fun j =>
    ⟨maskQueryWord (ctx.logLeavesAt k) (wsPow ⟨j.val, by omega⟩), maskQueryWord_lt hlogLt _⟩
  let qPts : Fin (ctx.rcAt k).numQueries → Fp5Model := fun j =>
    cosetDom3Pt (ctx.logDomAt k) (ctx.logLeavesAt k) (qIdx j)
  have hqIdxEq : ∀ j : Fin (ctx.rcAt k).numQueries,
      (⟨rd.queries[j.val]'(by omega), kd.hOpenExt.2.1 j.val (by omega)⟩ : Fin (2 ^ ctx.logLeavesAt k)) =
        qIdx j := fun j => Fin.ext (hqVal j)
  have hNoPowBody : ¬ ((checkPowDigest (ctx.rcAt k).qpow (kd.yPow 0) = true ∧
      ∀ j : Fin (ctx.rcAt k).numQueries, qIdx j ∈ interBadQuerySetGen ctx k (k + 1) D s5) ∨
    xofHitAt wsPow (ctx.rcAt k).numQueries fun srM =>
      let w₃ := foldWordStep (GoldilocksExt5.toModel rd.roundAlphas[2]!) w₂
        (cosetRep3 (ctx.logDomAt k) (ctx.logLeavesAt k))
      shiftBatchBad (dbRoundJohnsonList D ctx.pAct (k + 1) (ctx.rcAt (k + 1)) rd.nextRoot)
        s3.wt3 s3.claim3
        (GoldilocksExt5.toModel (rd.nextOod[0]!).1) (GoldilocksExt5.toModel (rd.nextOod[0]!).2)
        (GoldilocksExt5.toModel (rd.nextOod[1]!).1) (GoldilocksExt5.toModel (rd.nextOod[1]!).2)
        qPts (fun j => w₃ (qPts j)) srM) := fun hb =>
    hNoPowK ⟨hlogLt, hqBound, s5, hs5Db, hb⟩
  have hpowChk : checkPowDigest (ctx.rcAt k).qpow (kd.yPow 0) = true := by
    have h1 := kd.hPowExt.2.2.1; rw [hctx.qpowEq k hkLt, hpowUnp.2] at h1; exact h1
  have hNotAllInB : ¬ ∀ j : Fin (ctx.rcAt k).numQueries, qIdx j ∈ interBadQuerySetGen ctx k (k + 1) D s5 :=
    fun hall => hNoPowBody (Or.inl ⟨hpowChk, hall⟩)
  have hflT5 : chFlushWith H rd.t5 = rd.t5 := by unfold chFlushWith; simp [halAfterQ.1]
  obtain ⟨p6, x6, hsc6, hNoShift'⟩ := xofHitAt_not_elim (fun hh => hNoPowBody (Or.inr hh))
  have hsrEq := (sampleChallengeExt5With_eq_of_aligned_some (by rwa [hflT5]) hsc6 rd.hshift).1
  have hNoShift : ¬ shiftBatchBad (dbRoundJohnsonList D ctx.pAct (k + 1) (ctx.rcAt (k + 1)) rd.nextRoot)
      s3.wt3 s3.claim3
      (GoldilocksExt5.toModel (rd.nextOod[0]!).1) (GoldilocksExt5.toModel (rd.nextOod[0]!).2)
      (GoldilocksExt5.toModel (rd.nextOod[1]!).1) (GoldilocksExt5.toModel (rd.nextOod[1]!).2)
      qPts
      (fun j => foldWordStep (GoldilocksExt5.toModel rd.roundAlphas[2]!) w₂
        (cosetRep3 (ctx.logDomAt k) (ctx.logLeavesAt k)) (qPts j))
      (GoldilocksExt5.toModel rd.shiftRand) := by rw [hsrEq]; exact hNoShift'
  -- Align opened Round-`k` folded queries with `w₃`
  have hLeafDomNe : ctx.pAct.mode.leafDomain ≠ .whirSqueeze := by
    unfold WhirQromGenCtx.pAct; cases hm : ctx.p.mode <;>
      simp [hm, WhirParams.zkExtParams, WhirMode.leafDomain]
  have hfqAlign : ∀ i : Fin rd.queries.size,
      let idx : Fin (2 ^ ctx.logLeavesAt k) := ⟨rd.queries[i.val], kd.hOpenExt.2.1 i.val i.isLt⟩
      let w₃ := foldWordStep (GoldilocksExt5.toModel rd.roundAlphas[2]!) w₂
        (cosetRep3 (ctx.logDomAt k) (ctx.logLeavesAt k))
      GoldilocksExt5.toModel (rd.foldedQueries[i.val]'(by have := rd.hfqSz; omega)).2 =
        w₃ (cosetDom3Pt (ctx.logDomAt k) (ctx.logLeavesAt k) idx) ∧
      GoldilocksExt5.toModel (rd.foldedQueries[i.val]'(by have := rd.hfqSz; omega)).1 =
        cosetDom3Pt (ctx.logDomAt k) (ctx.logLeavesAt k) idx := by
    intro i
    obtain ⟨vals, xLeaf, foldedPtBase, foldedVal, hdec0, hxLeaf, hfold, hfqEq⟩ :=
      rd.hfqProps i.val i.isLt
    have hkBeq : (k == 0) = false := beq_false_of_ne (by omega)
    rw [hkBeq, ite_eq_right Bool.false_ne_true, hk3Act, h23] at hdec0
    obtain ⟨lf, salt, hor, hlfEq, hpSz, hsSz⟩ := kd.hOpenExt.2.2.1 i.val i.isLt
    rw [hkBeq, ite_eq_right Bool.false_ne_true, hk3Act, h23] at hpSz
    have hlfSz : lf.size ≤ whirMaxHashBytes := by
      rw [hlfEq, ByteArray.size_append, hpSz, hsSz]; unfold whirMaxHashBytes; omega
    have hqiSome : rd.queries[i.val]? = some rd.queries[i.val] := Array.getElem?_eq_getElem i.isLt
    obtain ⟨hRecLf, hRecNd⟩ := kd.hMkDb i.val rd.queries[i.val] lf hlfSz hqiSome hor
    have hleafDb : dbExtractMerkleLeaf D ctx.pAct.mode.leafDomain eIn.root
        (ctx.pAct.roundLeaves k) rd.queries[i.val] = some (rd.payloads[i.val]! ++ salt) := by
      rw [← hlfEq]
      exact dbExtractMerkleLeaf_of_prunedOpening_for (R := ctx.numRounds) hNoCol hLeafDomNe
        kd.hOpenExt.2.2.2 hqiSome hor hlfSz hRecLf hRecNd
    have hvalsAg : ∀ u : Fin 8,
        GoldilocksExt5.toModel vals[u.val]! =
          w₀ (cosetDom0Pt (ctx.logDomAt k) (ctx.logLeavesAt k)
            ⟨rd.queries[i.val], kd.hOpenExt.2.1 i.val i.isLt⟩ u) := fun u =>
      (dbExtractRoundWord_at_leaf (hctx.domEq k hkLt) (hctx.domLe32 k hkLt)
        ⟨rd.queries[i.val], kd.hOpenExt.2.1 i.val i.isLt⟩ u
        (by rw [heInCRoot]; exact hleafDb) hpSz hsSz hdec0).symm
    have hxBase : xLeaf = cosetLeafBasePt (ctx.logDomAt k) (ctx.logLeavesAt k) rd.queries[i.val] := by
      have h1 := cosetLeafPoint_eq_some (by have := hctx.domEq k hkLt; omega) (hctx.domLe32 k hkLt)
        (show rd.queries[i.val] < 2 ^ ctx.logLeavesAt k from kd.hOpenExt.2.1 i.val i.isLt)
      rw [getElem!_pos rd.queries i.val i.isLt] at hxLeaf
      exact Option.some.inj (hxLeaf.symm.trans h1)
    have halArr : rd.roundAlphas = #[rd.roundAlphas[0]!, rd.roundAlphas[1]!, rd.roundAlphas[2]!] := by
      apply Array.ext
      · simp [kd.hScLen]
      · intro j hj1 hj2
        have hlt3 : j < 3 := by simp at hj2; exact hj2
        rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
        · simp [getElem!_pos rd.roundAlphas 0 (by omega)]
        · simp [getElem!_pos rd.roundAlphas 1 (by omega)]
        · simp [getElem!_pos rd.roundAlphas 2 (by omega)]
    have hfold3 : foldCosetLeaf vals
        (cosetLeafBasePt (ctx.logDomAt k) (ctx.logLeavesAt k) rd.queries[i.val])
        #[rd.roundAlphas[0]!, rd.roundAlphas[1]!, rd.roundAlphas[2]!] = some (foldedVal, foldedPtBase) := by
      rw [← hxBase, ← halArr]; exact hfold
    have hfAlign := foldCosetLeaf_eq_foldWord3 (hctx.domEq k hkLt) (hctx.domLe32 k hkLt)
      ⟨rd.queries[i.val], kd.hOpenExt.2.1 i.val i.isLt⟩ w₀ hvalsAg hfold3
    rw [hfqEq]
    exact ⟨hfAlign.1, by rw [goldilocksExt5_toModel_embed]; exact hfAlign.2⟩
  -- Build `dbRoundEntryGen ctx (k + 1) D (kd.yAbsPow 0) = some eOut`
  have hclOutEq : GoldilocksExt5.toModel rd.claimOut =
      s3.claim3 +
      GoldilocksExt5.toModel rd.shiftRand * GoldilocksExt5.toModel (rd.nextOod[0]!).2 +
      (GoldilocksExt5.toModel rd.shiftRand) ^ 2 * GoldilocksExt5.toModel (rd.nextOod[1]!).2 +
      ∑ j : Fin (ctx.rcAt k).numQueries,
        (GoldilocksExt5.toModel rd.shiftRand) ^ (3 + j.val) *
          foldWordStep (GoldilocksExt5.toModel rd.roundAlphas[2]!) w₂
            (cosetRep3 (ctx.logDomAt k) (ctx.logLeavesAt k)) (qPts j) := by
    rw [rd.hclOut, ← hs3Cl]
    have hoSum : ∑ i : Fin rd.nextOod.size,
        (GoldilocksExt5.toModel rd.shiftRand) ^ (1 + i.val) * GoldilocksExt5.toModel rd.nextOod[i.val].2 =
        GoldilocksExt5.toModel rd.shiftRand * GoldilocksExt5.toModel (rd.nextOod[0]!).2 +
        (GoldilocksExt5.toModel rd.shiftRand) ^ 2 * GoldilocksExt5.toModel (rd.nextOod[1]!).2 := by
      rw [← Equiv.sum_comp (finCongr hoSz.symm), Fin.sum_univ_two]
      simp only [finCongr_apply, Fin.val_cast, Fin.val_zero, Fin.val_one, add_zero, pow_one, ho0E, ho1E]
    have hfqSum : ∑ j : Fin rd.foldedQueries.size,
        (GoldilocksExt5.toModel rd.shiftRand) ^ (1 + rd.nextOod.size + j.val) *
          GoldilocksExt5.toModel rd.foldedQueries[j.val].2 =
        ∑ j : Fin (ctx.rcAt k).numQueries,
          (GoldilocksExt5.toModel rd.shiftRand) ^ (3 + j.val) *
            foldWordStep (GoldilocksExt5.toModel rd.roundAlphas[2]!) w₂
              (cosetRep3 (ctx.logDomAt k) (ctx.logLeavesAt k)) (qPts j) := by
      rw [← Equiv.sum_comp (finCongr (rd.hfqSz.trans hqSz).symm)]
      refine Finset.sum_congr rfl fun j _ => ?_
      have halj := (hfqAlign ⟨j.val, by omega⟩).1
      rw [hqIdxEq j] at halj
      simp only [finCongr_apply, Fin.val_cast, hoSz]; rw [halj]
    rw [hoSum, hfqSum]; ring
  have hqPtsEq : ∀ j : Fin (ctx.rcAt k).numQueries,
      qPts j = GoldilocksExt5.toModel (rd.foldedQueries[j.val]!).1 := fun j => by
    have hptj := (hfqAlign ⟨j.val, by omega⟩).2
    rw [hqIdxEq j] at hptj
    rw [getElem!_pos rd.foldedQueries j.val (by have := rd.hfqSz; omega), hptj]
  let eOut : RoundEntryState mOut :=
    ⟨rd.nextRoot,
     whirWeightShift s3.wt3 (GoldilocksExt5.toModel rd.shiftRand)
       (GoldilocksExt5.toModel (rd.nextOod[0]!).1) (GoldilocksExt5.toModel (rd.nextOod[1]!).1) qPts,
     s3.claim3 +
       GoldilocksExt5.toModel rd.shiftRand * GoldilocksExt5.toModel (rd.nextOod[0]!).2 +
       (GoldilocksExt5.toModel rd.shiftRand) ^ 2 * GoldilocksExt5.toModel (rd.nextOod[1]!).2 +
       ∑ j : Fin (ctx.rcAt k).numQueries,
         (GoldilocksExt5.toModel rd.shiftRand) ^ (3 + j.val) *
           foldWordStep (GoldilocksExt5.toModel rd.roundAlphas[2]!) w₂
             (cosetRep3 (ctx.logDomAt k) (ctx.logLeavesAt k)) (qPts j)⟩
  have hNextEq : dbInterNextEntryGen ctx k entryAt rBase D (kd.yAbsPow 0) = some eOut :=
    dbInterNextEntryGen_eq (ctx := ctx) (k := k) (entryOf := entryAt)
      (rBase := rBase) hlogLt hqBound (dbAbsorbInfo_of_noCol hNoCol kd.hAbsPowDb) hs5Db
      (dbPowInfo_of_noCol hNoCol kd.hPowDb) (hsrEq ▸ hsc6)
  refine ⟨eOut, qPts, hNextEq,
    rfl, hclOutEq.symm, rfl, hqPtsEq, hoSz, rd.hfqSz.trans hqSz, ?_⟩
  -- Backward peel: Round `k + 1` → Round `k`
  rintro ⟨PNext, hPL, hNextCl⟩
  have hPNDeg2 : PNext.degree < (2 ^ mOut : ℕ) := by
    rw [← hctx.dEq (k + 1) hkNext]; exact (mem_singleJohnsonList.mp hPL).1
  have hExp : eOut.claim =
      whirClaimSum s3.wt3 (polyTable mOut PNext) +
      GoldilocksExt5.toModel rd.shiftRand * PNext.eval (GoldilocksExt5.toModel (rd.nextOod[0]!).1) +
      (GoldilocksExt5.toModel rd.shiftRand) ^ 2 * PNext.eval (GoldilocksExt5.toModel (rd.nextOod[1]!).1) +
      ∑ j : Fin (ctx.rcAt k).numQueries,
        (GoldilocksExt5.toModel rd.shiftRand) ^ (3 + j.val) * PNext.eval (qPts j) := by
    rw [hNextCl]; exact whirClaimSum_whirWeightShift _ _ _ _ _ hPNDeg2
  have hShiftZero :
      (s3.claim3 - whirClaimSum s3.wt3 (polyTable mOut PNext)) +
        GoldilocksExt5.toModel rd.shiftRand *
          (GoldilocksExt5.toModel (rd.nextOod[0]!).2 - PNext.eval (GoldilocksExt5.toModel (rd.nextOod[0]!).1)) +
        (GoldilocksExt5.toModel rd.shiftRand) ^ 2 *
          (GoldilocksExt5.toModel (rd.nextOod[1]!).2 - PNext.eval (GoldilocksExt5.toModel (rd.nextOod[1]!).1)) +
        ∑ j : Fin (ctx.rcAt k).numQueries,
          (GoldilocksExt5.toModel rd.shiftRand) ^ (3 + j.val) *
            (foldWordStep (GoldilocksExt5.toModel rd.roundAlphas[2]!) w₂
                (cosetRep3 (ctx.logDomAt k) (ctx.logLeavesAt k)) (qPts j) - PNext.eval (qPts j)) = 0 := by
    have hsub := sub_eq_zero.mpr hExp
    dsimp only [eOut] at hsub
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    linear_combination hsub
  have hPMatch :
      s3.claim3 = whirClaimSum s3.wt3 (polyTable mOut PNext) ∧
      GoldilocksExt5.toModel (rd.nextOod[0]!).2 = PNext.eval (GoldilocksExt5.toModel (rd.nextOod[0]!).1) ∧
      ∀ j : Fin (ctx.rcAt k).numQueries,
        foldWordStep (GoldilocksExt5.toModel rd.roundAlphas[2]!) w₂
          (cosetRep3 (ctx.logDomAt k) (ctx.logLeavesAt k)) (qPts j) = PNext.eval (qPts j) := by
    refine ⟨?_, ?_, ?_⟩
    · by_contra hne; exact hNoShift ⟨PNext, hPL, Or.inl hne, hShiftZero⟩
    · by_contra hne; exact hNoShift ⟨PNext, hPL, Or.inr (Or.inl hne), hShiftZero⟩
    · intro j; by_contra hne; exact hNoShift ⟨PNext, hPL, Or.inr (Or.inr (Or.inr ⟨j, hne⟩)), hShiftZero⟩
  let G : Finset (Fin (2 ^ ctx.logLeavesAt k)) := Finset.univ.filter fun idx =>
    foldWordStep (GoldilocksExt5.toModel rd.roundAlphas[2]!) w₂
      (cosetRep3 (ctx.logDomAt k) (ctx.logLeavesAt k))
      (cosetDom3Pt (ctx.logDomAt k) (ctx.logLeavesAt k) idx) =
    PNext.eval (cosetDom3Pt (ctx.logDomAt k) (ctx.logLeavesAt k) idx)
  have hGcard : (ctx.rcAt k).cert.thrLo ≤ 8 * G.card := by
    by_contra hlt; push Not at hlt
    have hBeqG : interBadQuerySetGen ctx k (k + 1) D s5 = G :=
      interBadQuerySetGen_eq_of_unique hPL hPMatch.2.1.symm
        (fun P hP hev => hOodUniq P hP PNext hPL (hev.trans hPMatch.2.1)) hlt
    apply hNotAllInB; intro j; rw [hBeqG]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPMatch.2.2 j⟩
  have hPNDeg8 : PNext.degree < ((ctx.rcAt k).cert.d / 8 : ℕ) := by
    have hd1 := (mem_singleJohnsonList.mp hPL).1
    have hdEq : (ctx.rcAt k).cert.d / 8 = (ctx.rcAt (k + 1)).cert.d := by have := hctx.dDiv8 hkNext; omega
    rwa [hdEq]
  rcases whir_three_fold_reconstruct_259 (hctx.domEq k hkLt) (hctx.domLe32 k hkLt) (hctx.κGe3 k hkLt)
      (hctx.sub1Ok259 k hkLt) (hctx.sub2Ok259 k hkLt) (hctx.sub3Ok259 k hkLt) w₀ α0M α1M
      (GoldilocksExt5.toModel rd.roundAlphas[2]!) hPNDeg8 hGcard
      (fun idx hidx => (Finset.mem_filter.mp hidx).2) with
    hL1 | hL2 | hL3 | ⟨PIn, BIn, hPDeg, hBSub, hBCard, hBAg, hFold3⟩
  · exact False.elim (hNoBad1 (Or.inl hL1))
  · exact False.elim (hNoBad2 (Or.inl hL2))
  · exact False.elim (hNoBad3 (Or.inl hL3))
  · have hPInL : PIn ∈ L₀ := by
      dsimp only [L₀, dbRoundJohnsonList]; rw [mem_singleJohnsonList]
      refine ⟨hPDeg, hBCard.trans (Finset.card_le_card fun x hx =>
        Finset.mem_filter.mpr ⟨hBSub hx, hBAg x hx⟩)⟩
    have hpt3 : polyTable mOut PNext =
        foldFirst (GoldilocksExt5.toModel rd.roundAlphas[2]!)
          (foldFirst α1M (foldFirst α0M (polyTable (mOut + 3) PIn))) := by
      rw [← hFold3, polyTable_foldPoly, polyTable_foldPoly, polyTable_foldPoly]
    have hCl2 : s2.claim2 = whirClaimSum s2.wt2
        (foldFirst α1M (foldFirst α0M (polyTable (mOut + 3) PIn))) := by
      by_contra hne; refine hNoBad3 (Or.inr ⟨PIn, hPInL, hne, ?_⟩); rw [← hpt3]; exact hPMatch.1
    have hCl1 : s1.claim1 = whirClaimSum s1.wt1 (foldFirst α0M (polyTable (mOut + 3) PIn)) := by
      by_contra hne; exact hNoBad2 (Or.inr ⟨PIn, hPInL, hne, hCl2⟩)
    have hCl0 : eInC.claim = whirClaimSum eInC.wt (polyTable (mOut + 3) PIn) := by
      by_contra hne; exact hNoBad1 (Or.inr ⟨PIn, hPInL, hne, hCl1⟩)
    rw [castRoundEntry_claim, whirClaimSum_castRoundEntry] at hCl0
    exact ⟨PIn, by dsimp only [L₀] at hPInL; rwa [heInCRoot] at hPInL, hCl0⟩

/-- **Generalized Intermediate Round Step (`whirInterRoundGen_step`):**
Works uniformly for ANY intermediate round `1 ≤ k` with `k + 1 < ctx.numRounds` (`R ∈ {4, 5, 6}`)! -/
theorem whirInterRoundGen_step
    {ctx : WhirQromGenCtx} (hctx : ctx.OK) {D : WhirQromX → Option WhirQromY}
    (hNoBad : ¬ WhirDbBadGen ctx D)
    {k : ℕ} (hk1 : 1 ≤ k) (hkNext : k + 1 < ctx.numRounds)
    {stIn : Digest64} {eIn : RoundEntryState (ctx.mAt k)}
    {curIn : TwoCursor} {chIn : V7Challenger} {claimIn : GoldilocksExt5} {curRoot : Digest64}
    {batchGamma : GoldilocksExt5} {zookRhoOpt : Option GoldilocksExt5} {foldStartOut : ℕ}
    (heInDb : dbRoundEntryGen ctx k D stIn = some eIn)
    (hmIn : ChMeta chIn (6 * k + 2).toUInt64 stIn ByteArray.empty)
    (heInRoot : eIn.root = curRoot)
    (hclIn : eIn.claim = GoldilocksExt5.toModel claimIn)
    (rd : WhirInterRoundData (whirOracleOfDbFor ctx.numRounds D) ctx.pAct k curIn chIn claimIn curRoot
      batchGamma zookRhoOpt (ctx.rcAt k).numQueries foldStartOut)
    (kd : InterRoundKeysInDbGen ctx.numRounds D ctx.pAct k (6 * k + 2).toUInt64 curIn chIn claimIn curRoot
      batchGamma zookRhoOpt (ctx.rcAt k).numQueries foldStartOut rd) :
    ∃ (eOut : RoundEntryState (ctx.mAt (k + 1))) (qPts : Fin (ctx.rcAt k).numQueries → Fp5Model),
      dbRoundEntryGen ctx (k + 1) D (kd.yAbsPow 0) = some eOut ∧
      eOut.root = rd.nextRoot ∧
      eOut.claim = GoldilocksExt5.toModel rd.claimOut ∧
      eOut.wt = whirWeightShift
        (foldFirst (GoldilocksExt5.toModel rd.roundAlphas[2]!)
          (foldFirst (GoldilocksExt5.toModel rd.roundAlphas[1]!)
            (foldFirst (GoldilocksExt5.toModel rd.roundAlphas[0]!)
              (castRoundEntry (WhirQromGenCtx.OK.mAt_step (by omega : k < ctx.numRounds)) eIn).wt)))
        (GoldilocksExt5.toModel rd.shiftRand)
        (GoldilocksExt5.toModel (rd.nextOod[0]!).1)
        (GoldilocksExt5.toModel (rd.nextOod[1]!).1) qPts ∧
      (∀ j : Fin (ctx.rcAt k).numQueries, qPts j = GoldilocksExt5.toModel (rd.foldedQueries[j.val]!).1) ∧
      rd.nextOod.size = 2 ∧
      rd.foldedQueries.size = (ctx.rcAt k).numQueries ∧
      ((∃ PNext ∈ dbRoundJohnsonList D ctx.pAct (k + 1) (ctx.rcAt (k + 1)) eOut.root,
          eOut.claim = whirClaimSum eOut.wt (polyTable (ctx.mAt (k + 1)) PNext)) →
        ∃ PIn ∈ dbRoundJohnsonList D ctx.pAct k (ctx.rcAt k) eIn.root,
          eIn.claim = whirClaimSum eIn.wt (polyTable (ctx.mAt k) PIn)) := by
  have hkLt : k < ctx.numRounds := by omega
  have hR6 := hctx.numRoundsLe6
  let rBase : UInt64 := (6 * k + 2).toUInt64
  have hNoCol : ¬ DbHasCollision whirObs D := fun h => hNoBad (Or.inl h)
  have hNoKey : ∀ x y, D x = some y → ¬ whirKeyBadAtGen ctx D x y :=
    fun x y hx hb => hNoBad (Or.inr ⟨x, y, hx, hb⟩)
  have hrSc1 : (rBase + 1).toNat = 6 * k + 3 := by dsimp only [rBase]; simp [Nat.toUInt64, UInt64.toNat_add]; omega
  have hrSc2 : (rBase + 2).toNat = 6 * k + 4 := by dsimp only [rBase]; simp [Nat.toUInt64, UInt64.toNat_add]; omega
  have hrSc3 : (rBase + 3).toNat = 6 * k + 5 := by dsimp only [rBase]; simp [Nat.toUInt64, UInt64.toNat_add]; omega
  have hrOod : (rBase + 4).toNat = 6 * k + 6 := by dsimp only [rBase]; simp [Nat.toUInt64, UInt64.toNat_add]; omega
  have hrFl5 : (rBase + 5).toNat = 6 * k + 7 := by dsimp only [rBase]; simp [Nat.toUInt64, UInt64.toNat_add]; omega
  obtain ⟨eOut, qPts, hNext, hrest⟩ :=
    whirInterRoundGen_step_poly hctx hNoCol hk1 hkNext (dbEntryAtGen ctx k)
      (fun stP d y hD hb => by
        refine hNoKey _ y hD (Or.inl ⟨_, rBase + 1, stP, digest64Bytes d, rfl,
          by simp only [BoundedBytes.toByteArray_ofByteArray, decodeAbsorbMsg_absorbMsg]; rfl,
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, ?_⟩))))))⟩)
        have hkEq : ((rBase + 1).toNat - 3) / 6 = k := by omega
        rwa [hkEq])
      (fun stP d y hD hb => by
        refine hNoKey _ y hD (Or.inl ⟨_, rBase + 2, stP, digest64Bytes d, rfl,
          by simp only [BoundedBytes.toByteArray_ofByteArray, decodeAbsorbMsg_absorbMsg]; rfl,
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, ?_⟩)))))))⟩)
        have hkEq : ((rBase + 2).toNat - 3) / 6 = k := by omega
        rwa [hkEq])
      (fun stP d y hD hb => by
        refine hNoKey _ y hD (Or.inl ⟨_, rBase + 3, stP, digest64Bytes d, rfl,
          by simp only [BoundedBytes.toByteArray_ofByteArray, decodeAbsorbMsg_absorbMsg]; rfl,
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, ?_⟩))))))))⟩)
        have hkEq : ((rBase + 3).toNat - 3) / 6 = k := by omega
        rwa [hkEq])
      (fun stP d y hD hb => by
        refine hNoKey _ y hD (Or.inl ⟨_, rBase + 4, stP, digest64Bytes d, rfl,
          by simp only [BoundedBytes.toByteArray_ofByteArray, decodeAbsorbMsg_absorbMsg]; rfl,
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, ?_⟩)))))))))⟩)
        have hkEq : ((rBase + 4).toNat - 3) / 6 = k := by omega
        rwa [hkEq])
      (fun nonce stP y hD ⟨info, hi, hir⟩ hb => by
        have hirN : info.1.toNat = 6 * k + 7 := by rw [hir]; exact hrFl5
        refine hNoKey _ y hD (Or.inr ⟨_, nonce, stP, rfl,
          by simp [BoundedBytes.toByteArray_ofByteArray, decodePowMsg_powMsg],
          ⟨info, hi, Or.inr (Or.inl ⟨by omega, by omega, by omega, ?_⟩)⟩⟩)
        have hkEq : (info.1.toNat - 7) / 6 = k := by omega
        rwa [hkEq])
      (dbEntryAtGen_eq hkLt heInDb) hmIn heInRoot hclIn rd kd
  exact ⟨eOut, qPts, by rw [dbRoundEntryGen_succ_eq hk1 hkLt]; exact hNext, hrest⟩

/-- **Generalized Intermediate Round Step (`WithWeight`, `F9 05`):**
Works uniformly for ANY intermediate round `1 ≤ k` with `k + 1 < ctx.numRounds` (`R ∈ {4, 5, 6}`)! -/
theorem whirInterRoundGenWithWeight_step
    {ctx : WhirQromGenCtx} (hctx : ctx.OK) {em : ExtraMaskOpening}
    {D : WhirQromX → Option WhirQromY}
    (hNoBad : ¬ WhirDbBadGenWithWeight ctx em D)
    {k : ℕ} (hk1 : 1 ≤ k) (hkNext : k + 1 < ctx.numRounds)
    {stIn : Digest64} {eIn : RoundEntryState (ctx.mAt k)}
    {curIn : TwoCursor} {chIn : V7Challenger} {claimIn : GoldilocksExt5} {curRoot : Digest64}
    {batchGamma : GoldilocksExt5} {zookRhoOpt : Option GoldilocksExt5} {foldStartOut : ℕ}
    (heInDb : dbRoundEntryGenWithWeight ctx em k D stIn = some eIn)
    (hmIn : ChMeta chIn (6 * k + 2).toUInt64 stIn ByteArray.empty)
    (heInRoot : eIn.root = curRoot)
    (hclIn : eIn.claim = GoldilocksExt5.toModel claimIn)
    (rd : WhirInterRoundData (whirOracleOfDbFor ctx.numRounds D) ctx.pAct k curIn chIn claimIn curRoot
      batchGamma zookRhoOpt (ctx.rcAt k).numQueries foldStartOut)
    (kd : InterRoundKeysInDbGen ctx.numRounds D ctx.pAct k (6 * k + 2).toUInt64 curIn chIn claimIn curRoot
      batchGamma zookRhoOpt (ctx.rcAt k).numQueries foldStartOut rd) :
    ∃ (eOut : RoundEntryState (ctx.mAt (k + 1))) (qPts : Fin (ctx.rcAt k).numQueries → Fp5Model),
      dbRoundEntryGenWithWeight ctx em (k + 1) D (kd.yAbsPow 0) = some eOut ∧
      eOut.root = rd.nextRoot ∧
      eOut.claim = GoldilocksExt5.toModel rd.claimOut ∧
      eOut.wt = whirWeightShift
        (foldFirst (GoldilocksExt5.toModel rd.roundAlphas[2]!)
          (foldFirst (GoldilocksExt5.toModel rd.roundAlphas[1]!)
            (foldFirst (GoldilocksExt5.toModel rd.roundAlphas[0]!)
              (castRoundEntry (WhirQromGenCtx.OK.mAt_step (by omega : k < ctx.numRounds)) eIn).wt)))
        (GoldilocksExt5.toModel rd.shiftRand)
        (GoldilocksExt5.toModel (rd.nextOod[0]!).1)
        (GoldilocksExt5.toModel (rd.nextOod[1]!).1) qPts ∧
      (∀ j : Fin (ctx.rcAt k).numQueries, qPts j = GoldilocksExt5.toModel (rd.foldedQueries[j.val]!).1) ∧
      rd.nextOod.size = 2 ∧
      rd.foldedQueries.size = (ctx.rcAt k).numQueries ∧
      ((∃ PNext ∈ dbRoundJohnsonList D ctx.pAct (k + 1) (ctx.rcAt (k + 1)) eOut.root,
          eOut.claim = whirClaimSum eOut.wt (polyTable (ctx.mAt (k + 1)) PNext)) →
        ∃ PIn ∈ dbRoundJohnsonList D ctx.pAct k (ctx.rcAt k) eIn.root,
          eIn.claim = whirClaimSum eIn.wt (polyTable (ctx.mAt k) PIn)) := by
  have hkLt : k < ctx.numRounds := by omega
  have hR6 := hctx.numRoundsLe6
  let rBase : UInt64 := (6 * k + 2).toUInt64
  have hNoCol : ¬ DbHasCollision whirObs D := fun h => hNoBad (Or.inl h)
  have hNoKey : ∀ x y, D x = some y → ¬ whirKeyBadAtGenWithWeight ctx em D x y :=
    fun x y hx hb => hNoBad (Or.inr ⟨x, y, hx, hb⟩)
  have hrSc1 : (rBase + 1).toNat = 6 * k + 3 := by dsimp only [rBase]; simp [Nat.toUInt64, UInt64.toNat_add]; omega
  have hrSc2 : (rBase + 2).toNat = 6 * k + 4 := by dsimp only [rBase]; simp [Nat.toUInt64, UInt64.toNat_add]; omega
  have hrSc3 : (rBase + 3).toNat = 6 * k + 5 := by dsimp only [rBase]; simp [Nat.toUInt64, UInt64.toNat_add]; omega
  have hrOod : (rBase + 4).toNat = 6 * k + 6 := by dsimp only [rBase]; simp [Nat.toUInt64, UInt64.toNat_add]; omega
  have hrFl5 : (rBase + 5).toNat = 6 * k + 7 := by dsimp only [rBase]; simp [Nat.toUInt64, UInt64.toNat_add]; omega
  obtain ⟨eOut, qPts, hNext, hrest⟩ :=
    whirInterRoundGen_step_poly hctx hNoCol hk1 hkNext (dbEntryAtGenWithWeight ctx em k)
      (fun stP d y hD hb => by
        refine hNoKey _ y hD (Or.inl ⟨_, rBase + 1, stP, digest64Bytes d, rfl,
          by simp only [BoundedBytes.toByteArray_ofByteArray, decodeAbsorbMsg_absorbMsg]; rfl,
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, ?_⟩))))))⟩)
        have hkEq : ((rBase + 1).toNat - 3) / 6 = k := by omega
        rwa [hkEq])
      (fun stP d y hD hb => by
        refine hNoKey _ y hD (Or.inl ⟨_, rBase + 2, stP, digest64Bytes d, rfl,
          by simp only [BoundedBytes.toByteArray_ofByteArray, decodeAbsorbMsg_absorbMsg]; rfl,
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, ?_⟩)))))))⟩)
        have hkEq : ((rBase + 2).toNat - 3) / 6 = k := by omega
        rwa [hkEq])
      (fun stP d y hD hb => by
        refine hNoKey _ y hD (Or.inl ⟨_, rBase + 3, stP, digest64Bytes d, rfl,
          by simp only [BoundedBytes.toByteArray_ofByteArray, decodeAbsorbMsg_absorbMsg]; rfl,
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, ?_⟩))))))))⟩)
        have hkEq : ((rBase + 3).toNat - 3) / 6 = k := by omega
        rwa [hkEq])
      (fun stP d y hD hb => by
        refine hNoKey _ y hD (Or.inl ⟨_, rBase + 4, stP, digest64Bytes d, rfl,
          by simp only [BoundedBytes.toByteArray_ofByteArray, decodeAbsorbMsg_absorbMsg]; rfl,
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, ?_⟩)))))))))⟩)
        have hkEq : ((rBase + 4).toNat - 3) / 6 = k := by omega
        rwa [hkEq])
      (fun nonce stP y hD ⟨info, hi, hir⟩ hb => by
        have hirN : info.1.toNat = 6 * k + 7 := by rw [hir]; exact hrFl5
        refine hNoKey _ y hD (Or.inr ⟨_, nonce, stP, rfl,
          by simp [BoundedBytes.toByteArray_ofByteArray, decodePowMsg_powMsg],
          ⟨info, hi, Or.inr (Or.inl ⟨by omega, by omega, by omega, ?_⟩)⟩⟩)
        have hkEq : (info.1.toNat - 7) / 6 = k := by omega
        rwa [hkEq])
      (dbEntryAtGenWithWeight_eq hkLt heInDb) hmIn heInRoot hclIn rd kd
  exact ⟨eOut, qPts, by rw [dbRoundEntryGenWithWeight_eq_succ ctx em hk1 hkLt]; exact hNext, hrest⟩


end GenStageSteps

end Cryptix.CertiWHIR.Qrom

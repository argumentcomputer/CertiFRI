import CryptixProofs.CertiWHIR.Qrom.WhirVerifierQrom.Base

/-!
# Reversible `Nv`-Query WHIR Verifier QROM: 4-Round Classical Verifier (`whirVerComp`, `runVerifierInQrom`)

Contains the 4-round + terminal sumcheck classical verifier (`qFinalRound`, `qWhirCore`,
`qSetupTransparent`, `qSetupZk`, `whirVerComp`), exact recorded-keys extraction
(`whirVerComp_records_all_keys_transparent`, `whirVerComp_records_all_keys_zk`),
and the unconditional QROM reduction (`runVerifierInQrom`, `runVerifierInQrom_measProb_le`).
-/

namespace Cryptix.CertiWHIR.Qrom

open Finset Cryptix.CertiFRI Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp
  Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7 Cryptix.CertiFRI.P3.GoldilocksExt5
  Cryptix.CertiFRI.Qrom Cryptix.CertiWHIR Cryptix.CertiWHIR.Exec.Refines
open scoped BigOperators

attribute [local irreducible] sampleChallengeExt5With sampleQueryIndicesWith

/-! ## 5. Full 4-Round + Terminal Sumcheck Classical Verifier `whirVerComp` -/

/-- Monadic final WHIR round (`r = 3`): 3 sumcheck steps, residual coeffs, PoW + flush, pruned opening. -/
noncomputable def qFinalRound (pAct : WhirParams) (cur : TwoCursor) (ch : V7Challenger) :
    WhirComp (Option (TwoCursor × V7Challenger)) :=
  match pAct.queries[3]? with
  | none => .pure none
  | some q3 =>
    let logLeaves := pAct.roundLeaves 3
    (qRunSumcheckRounds 3 cur ch).bind fun o1 =>
      match o1 with
      | none => .pure none
      | some (c1, t1) =>
        match qReadResCoeffs (2 ^ pAct.logFinalPolyLen) c1 ByteArray.empty with
        | none => .pure none
        | some (c2, resBytes) =>
          (qObserveTagged t1 .whirSumcheck resBytes).bind fun t2 =>
            match c2.readFrontBase with
            | none => .pure none
            | some (c4, nonce) =>
              (qPowFlush t2 nonce).bind fun (t4Fl, xofPow) =>
                match sampleQueryIndicesWith (xofOnlyOracle xofPow) t4Fl logLeaves q3 with
                | none => .pure none
                | some (t5, queries) =>
                  match parsePrunedOpening c4 logLeaves queries (8 * 40) pAct.zkSaltBytes with
                  | none => .pure none
                  | some (c5, openedRows, _, siblings) =>
                    (if queries.size ≤ q3 then
                      prunedOpeningM pAct.mode.leafDomain logLeaves queries openedRows siblings
                    else .pure ()).bind fun _ => .pure (some (c5, t5))

theorem queryBound_qFinalRound (pAct : WhirParams) (cur : TwoCursor) (ch : V7Challenger)
    (q3 : Nat) (hq3 : pAct.queries[3]? = some q3) :
    (qFinalRound pAct cur ch).QueryBound (10 + q3 * (2 * pAct.roundLeaves 3 + 2)) := by
  delta qFinalRound; rw [hq3]; dsimp only
  set Q := q3 * (2 * pAct.roundLeaves 3 + 2)
  refine ((queryBound_qRunSumcheckRounds 3 cur ch).bind (m := 4 + Q) ?_).mono (by omega)
  intro o1
  cases o1 with
  | none => exact queryBound_pure_whir _ (4 + Q)
  | some p1 =>
    rcases p1 with ⟨c1, t1⟩
    dsimp only
    cases qReadResCoeffs (2 ^ pAct.logFinalPolyLen) c1 ByteArray.empty with
    | none => exact queryBound_pure_whir _ (4 + Q)
    | some p2 =>
      rcases p2 with ⟨c2, resBytes⟩
      dsimp only
      refine ((queryBound_qObserveTagged t1 .whirSumcheck resBytes).bind (m := 3 + Q) ?_).mono (by omega)
      intro t2
      cases c2.readFrontBase with
      | none => exact queryBound_pure_whir _ (3 + Q)
      | some p4 =>
        rcases p4 with ⟨c4, nonce⟩
        dsimp only
        refine (queryBound_qPowFlush t2 nonce).bind (m := Q) ?_
        rintro ⟨t4Fl, xofPow⟩
        cases sampleQueryIndicesWith (xofOnlyOracle xofPow) t4Fl (pAct.roundLeaves 3) q3 with
        | none => exact queryBound_pure_whir _ Q
        | some p5 =>
          rcases p5 with ⟨t5, queries⟩
          dsimp only
          cases parsePrunedOpening c4 (pAct.roundLeaves 3) queries (8 * 40) pAct.zkSaltBytes with
          | none => exact queryBound_pure_whir _ Q
          | some p6 =>
            rcases p6 with ⟨c5, openedRows, _, siblings⟩
            dsimp only
            by_cases hq : queries.size ≤ q3
            · rw [ite_eq_left hq]
              exact queryBound_bind_zero
                ((queryBound_prunedOpeningM pAct.mode.leafDomain (pAct.roundLeaves 3)
                  queries openedRows siblings).mono (Nat.mul_le_mul_right _ hq))
                fun _ => queryBound_pure_whir _ 0
            · rw [ite_eq_right hq]
              exact queryBound_bind_zero (queryBound_pure_whir () Q) fun _ => queryBound_pure_whir _ 0

/-- Monadic 4-round + terminal sumcheck core verifier query pass. -/
noncomputable def qWhirCore (ctx : WhirQromCtx) (cur : TwoCursor) (ch : V7Challenger) (r0Cols : Nat) :
    WhirComp Unit :=
  (qInterRound ctx.pAct 0 cur ch r0Cols).bind fun o0 =>
    match o0 with
    | none => .pure ()
    | some (c0, t0) =>
      (qInterRound ctx.pAct 1 c0 t0 r0Cols).bind fun o1 =>
        match o1 with
        | none => .pure ()
        | some (c1, t1) =>
          (qInterRound ctx.pAct 2 c1 t1 r0Cols).bind fun o2 =>
            match o2 with
            | none => .pure ()
            | some (c2, t2) =>
              (qFinalRound ctx.pAct c2 t2).bind fun o3 =>
                match o3 with
                | none => .pure ()
                | some (c3, t3) =>
                  (qRunSumcheckRounds ctx.fln c3 t3).bind fun _ => .pure ()

/-- Setup + core oracle computation for transparent mode (`r = 1, 2` + `qWhirCore`). -/
noncomputable def qSetupTransparent (ctx : WhirQromCtx) (cur1 : TwoCursor)
    (ch0 : V7Challenger) (root0 : Digest64) : WhirComp Unit :=
  (qFlush (ch0.observeDigest64 root0)).bind fun pFl1 =>
    match sampleChallengeExt5With (xofOnlyOracle pFl1.2) pFl1.1 with
    | none => .pure ()
    | some (ch2, _) =>
      (qReadOod2 cur1 ch2 pFl1.2).bind fun oOod =>
        match oOod with
        | none => .pure ()
        | some (cur2, ch3) =>
          (qFlush ch3).bind fun pFl2 =>
            match sampleChallengeExt5With (xofOnlyOracle pFl2.2) pFl2.1 with
            | none => .pure ()
            | some (ch4, _) => qWhirCore ctx cur2 ch4 ctx.p.numCols

/-- Setup + core oracle computation for ZK mode (`maskTarget`, `r = 1, 2` + `qWhirCore`). -/
noncomputable def qSetupZk (ctx : WhirQromCtx) (cur1 : TwoCursor)
    (ch0 : V7Challenger) (root0 : Digest64) : WhirComp Unit :=
  match cur1.readFrontExt5 with
  | none => .pure ()
  | some (cur2, maskTarget) =>
    (qObserveTagged (ch0.observeDigest64 root0) .whirSumcheck
      (GoldilocksExt5.pushBytes ByteArray.empty maskTarget)).bind fun ch2 =>
      (qFlush ch2).bind fun pFl1 =>
        match sampleChallengeExt5With (xofOnlyOracle pFl1.2) pFl1.1 with
        | none => .pure ()
        | some (ch3, _) =>
          match sampleChallengeExt5With (xofOnlyOracle pFl1.2) ch3 with
          | none => .pure ()
          | some (ch4, _) =>
            (qReadOod2 cur2 ch4 pFl1.2).bind fun oOod =>
              match oOod with
              | none => .pure ()
              | some (cur3, ch5) =>
                (qFlush ch5).bind fun pFl2 =>
                  match sampleChallengeExt5With (xofOnlyOracle pFl2.2) pFl2.1 with
                  | none => .pure ()
                  | some (ch6, _) => qWhirCore ctx cur3 ch6 (ctx.p.numCols + 5)

/-- **Full Bounded-Query Classical WHIR Verifier (`whirVerComp`):**
Runs ALL `.hash` and `.compress` queries of `verifyTransparentMultiWith` (when `ctx.p.mode = .transparent`)
or `verifyZkMultiWith` (when `ctx.p.mode = .zk`) across Init, Setup (`r = 1, 2`), Rounds `0, 1, 2, 3`,
and Terminal Sumcheck (`fln` steps). -/
noncomputable def whirVerComp (ctx : WhirQromCtx) (proof : ByteArray) : WhirComp Unit :=
  match TwoCursor.init proof with
  | none => .pure ()
  | some (mode, cur0) =>
    if mode != ctx.p.mode then .pure ()
    else
      match cur0.readFrontDigest64 with
      | none => .pure ()
      | some (cur1, root0) =>
        (qInitChallenger ctx.p ctx.evalPointArr ctx.targetsArr).bind fun ch0 =>
          match ctx.p.mode with
          | .transparent => qSetupTransparent ctx cur1 ch0 root0
          | .zk => qSetupZk ctx cur1 ch0 root0


private theorem roundQueryBound_le {ctx : WhirQromCtx} (hctx : ctx.OK) (r : Fin 4) :
    (ctx.rcAt r).numQueries * (2 * ctx.pAct.roundLeaves r.val + 2) ≤ 7920 := by
  have hq : (ctx.rcAt r).numQueries ≤ 132 := by have := hctx.qBound r; omega
  have hl : ctx.pAct.roundLeaves r.val ≤ 29 := by
    have h1 := hctx.domEq r; have h2 := hctx.domLe32 r
    change ctx.logLeavesAt r ≤ 29; omega
  have hl2 : 2 * ctx.pAct.roundLeaves r.val + 2 ≤ 60 := by omega
  exact (Nat.mul_le_mul hq hl2).trans (by decide)

theorem queryBound_qWhirCore {ctx : WhirQromCtx} (hctx : ctx.OK)
    (cur : TwoCursor) (ch : V7Challenger) (r0Cols : Nat) :
    (qWhirCore ctx cur ch r0Cols).QueryBound 32000 := by
  have hb0 : (ctx.rcAt 0).numQueries * (2 * ctx.pAct.roundLeaves 0 + 2) ≤ 7920 :=
    roundQueryBound_le hctx 0
  have hb1 : (ctx.rcAt 1).numQueries * (2 * ctx.pAct.roundLeaves 1 + 2) ≤ 7920 :=
    roundQueryBound_le hctx 1
  have hb2 : (ctx.rcAt 2).numQueries * (2 * ctx.pAct.roundLeaves 2 + 2) ≤ 7920 :=
    roundQueryBound_le hctx 2
  have hb3 : (ctx.rcAt 3).numQueries * (2 * ctx.pAct.roundLeaves 3 + 2) ≤ 7920 :=
    roundQueryBound_le hctx 3
  have hfl : ctx.fln ≤ 9 := hctx.flnLe9
  delta qWhirCore
  have hq0 := (queryBound_qInterRound ctx.pAct 0 cur ch r0Cols _ (hctx.qEq 0)).mono
    (show 12 + (ctx.rcAt 0).numQueries * (2 * ctx.pAct.roundLeaves 0 + 2) ≤ 7940 by omega)
  refine (hq0.bind (m := 24060) ?_).mono (by omega)
  intro o0
  cases o0 with
  | none => exact queryBound_pure_whir () 24060
  | some p0 =>
    rcases p0 with ⟨c0, t0⟩
    have hq1 := (queryBound_qInterRound ctx.pAct 1 c0 t0 r0Cols _ (hctx.qEq 1)).mono
      (show 12 + (ctx.rcAt 1).numQueries * (2 * ctx.pAct.roundLeaves 1 + 2) ≤ 7940 by omega)
    refine (hq1.bind (m := 16120) ?_).mono (by omega)
    intro o1
    cases o1 with
    | none => exact queryBound_pure_whir () 16120
    | some p1 =>
      rcases p1 with ⟨c1, t1⟩
      have hq2 := (queryBound_qInterRound ctx.pAct 2 c1 t1 r0Cols _ (hctx.qEq 2)).mono
        (show 12 + (ctx.rcAt 2).numQueries * (2 * ctx.pAct.roundLeaves 2 + 2) ≤ 7940 by omega)
      refine (hq2.bind (m := 8180) ?_).mono (by omega)
      intro o2
      cases o2 with
      | none => exact queryBound_pure_whir () 8180
      | some p2 =>
        rcases p2 with ⟨c2, t2⟩
        have hq3 := (queryBound_qFinalRound ctx.pAct c2 t2 _ (hctx.qEq 3)).mono
          (show 10 + (ctx.rcAt 3).numQueries * (2 * ctx.pAct.roundLeaves 3 + 2) ≤ 7940 by omega)
        refine (hq3.bind (m := 18) ?_).mono (by omega)
        intro o3
        cases o3 with
        | none => exact queryBound_pure_whir () 18
        | some p3 =>
          rcases p3 with ⟨c3, t3⟩
          exact queryBound_bind_zero
            ((queryBound_qRunSumcheckRounds ctx.fln c3 t3).mono (show 2 * ctx.fln ≤ 18 by omega))
            fun _ => queryBound_pure_whir () 0

/-- Unconditional query bound `(whirVerComp ctx proof).QueryBound whirVerifierQueryBound`. -/
theorem queryBound_whirVerComp {ctx : WhirQromCtx} (hctx : ctx.OK) (proof : ByteArray) :
    (whirVerComp ctx proof).QueryBound whirVerifierQueryBound := by
  delta whirVerComp whirVerifierQueryBound
  cases TwoCursor.init proof with
  | none => exact queryBound_pure_whir () 32768
  | some p0 =>
    rcases p0 with ⟨mode, cur0⟩
    dsimp only
    by_cases hne : (mode != ctx.p.mode) = true
    · rw [ite_eq_left hne]; exact queryBound_pure_whir () 32768
    · rw [ite_eq_right hne]
      cases cur0.readFrontDigest64 with
      | none => exact queryBound_pure_whir () 32768
      | some p1 =>
        rcases p1 with ⟨cur1, root0⟩
        dsimp only
        refine ((queryBound_qInitChallenger ctx.p ctx.evalPointArr ctx.targetsArr).bind
          (m := 32010) ?_).mono (by omega)
        intro ch0
        cases ctx.p.mode with
        | transparent =>
          delta qSetupTransparent
          refine ((queryBound_qFlush (ch0.observeDigest64 root0)).bind (m := 32005) ?_).mono (by omega)
          rintro ⟨ch1Fl, xof1⟩
          cases sampleChallengeExt5With (xofOnlyOracle xof1) ch1Fl with
          | none => exact queryBound_pure_whir () 32005
          | some p2 =>
            rcases p2 with ⟨ch2, _⟩
            dsimp only
            refine ((queryBound_qReadOod2 cur1 ch2 xof1).bind (m := 32002) ?_).mono (by omega)
            intro oOod
            cases oOod with
            | none => exact queryBound_pure_whir () 32002
            | some p3 =>
              rcases p3 with ⟨cur2, ch3⟩
              dsimp only
              refine ((queryBound_qFlush ch3).bind (m := 32000) ?_).mono (by omega)
              rintro ⟨ch3Fl, xof2⟩
              cases sampleChallengeExt5With (xofOnlyOracle xof2) ch3Fl with
              | none => exact queryBound_pure_whir () 32000
              | some p4 =>
                rcases p4 with ⟨ch4, _⟩
                exact queryBound_qWhirCore hctx cur2 ch4 ctx.p.numCols
        | zk =>
          delta qSetupZk
          cases cur1.readFrontExt5 with
          | none => exact queryBound_pure_whir () 32010
          | some p2 =>
            rcases p2 with ⟨cur2, maskTarget⟩
            dsimp only
            refine ((queryBound_qObserveTagged (ch0.observeDigest64 root0) .whirSumcheck
              (GoldilocksExt5.pushBytes ByteArray.empty maskTarget)).bind (m := 32006) ?_).mono (by omega)
            intro ch2
            refine ((queryBound_qFlush ch2).bind (m := 32005) ?_).mono (by omega)
            rintro ⟨ch1Fl, xof1⟩
            cases sampleChallengeExt5With (xofOnlyOracle xof1) ch1Fl with
            | none => exact queryBound_pure_whir () 32005
            | some p3 =>
              rcases p3 with ⟨ch3, _⟩
              dsimp only
              cases sampleChallengeExt5With (xofOnlyOracle xof1) ch3 with
              | none => exact queryBound_pure_whir () 32005
              | some p4 =>
                rcases p4 with ⟨ch4, _⟩
                dsimp only
                refine ((queryBound_qReadOod2 cur2 ch4 xof1).bind (m := 32002) ?_).mono (by omega)
                intro oOod
                cases oOod with
                | none => exact queryBound_pure_whir () 32002
                | some p5 =>
                  rcases p5 with ⟨cur3, ch5⟩
                  dsimp only
                  refine ((queryBound_qFlush ch5).bind (m := 32000) ?_).mono (by omega)
                  rintro ⟨ch5Fl, xof2⟩
                  cases sampleChallengeExt5With (xofOnlyOracle xof2) ch5Fl with
                  | none => exact queryBound_pure_whir () 32000
                  | some p6 =>
                    rcases p6 with ⟨ch6, _⟩
                    exact queryBound_qWhirCore hctx cur3 ch6 (ctx.p.numCols + 5)

/-! ### Exact Recorded-Keys Extraction from `AllQueriesInDb H D (whirVerComp ctx proof)` -/

/-- Flat witness of ALL transcript, PoW, and Merkle keys recorded in `D` for one intermediate
WHIR round `r ∈ {0, 1, 2}` starting at challenger round `rBase` (`2, 8, 14`). -/
structure InterRoundKeysInDb (D : WhirQromX → Option WhirQromY) (pAct : WhirParams)
    (r : Nat) (rBase : UInt64) (curIn : TwoCursor) (chIn : V7Challenger) (claimIn : GoldilocksExt5)
    (curRoot : Digest64) (batchGamma : GoldilocksExt5) (zookRhoOpt : Option GoldilocksExt5)
    (qCount foldStartOut : Nat)
    (rd : WhirInterRoundData (whirOracleOfDb D) pAct r curIn chIn claimIn curRoot batchGamma
      zookRhoOpt qCount foldStartOut) : Type where
  cursSc : Fin 4 → TwoCursor
  chsSc : Fin 4 → V7Challenger
  sigmasSc : Fin 4 → GoldilocksExt5
  c0s : Fin 3 → GoldilocksExt5
  c2s : Fin 3 → GoldilocksExt5
  hScLen : rd.roundAlphas.size = 3
  hSc0 : cursSc 0 = curIn ∧ chsSc 0 = chIn ∧ chsSc (Fin.last 3) = rd.t1 ∧
    sigmasSc 0 = claimIn ∧ sigmasSc (Fin.last 3) = rd.claim1
  hScStep : ∀ j : Fin 3, ∃ cMid,
    (cursSc j.castSucc).readFrontExt5 = some (cMid, c0s j) ∧
    cMid.readFrontExt5 = some (cursSc j.succ, c2s j) ∧
    sampleChallengeExt5With (whirOracleOfDb D)
      (observeTaggedWith (whirOracleOfDb D) (chsSc j.castSucc) .whirSumcheck
        (encodeSumcheckRound (c0s j) (c2s j))) = some (chsSc j.succ, rd.roundAlphas[j.val]!) ∧
    sigmasSc j.succ = sumcheckEvalDeg2 (c0s j)
      (sumcheckRecoverC1 (sigmasSc j.castSucc) (c0s j) (c2s j)) (c2s j) rd.roundAlphas[j.val]!
  hScDb : AllScStepsInDb D rBase 3 c0s c2s chsSc
  yRoot : WhirQromY
  hRootDb : D (absorb1Key (rBase + 4) rd.t1.state rd.nextRoot) = some yRoot
  yOod0 : WhirQromY
  yOod1 : WhirQromY
  hOod0Db : D (ext5HashKey .whirOod (rd.nextOod[0]!).2) = some yOod0
  hOod1Db : D (ext5HashKey .whirOod (rd.nextOod[1]!).2) = some yOod1
  yFl : WhirQromY
  hFlDb : D (absorb2Key (rBase + 5) (yRoot 0) (yOod0 0) (yOod1 0)) = some yFl
  nonce : Goldilocks
  tPow : V7Challenger
  dPow : Digest64
  hPowExt : rd.c3.readFrontBase = some (rd.c4, nonce) ∧
    powDigestWith (whirOracleOfDb D) rd.t3 nonce = (tPow, dPow) ∧
    checkPowDigest pAct.queryPowBits dPow = true ∧
    rd.t4 = tPow.observeDigest64 dPow
  yPow : WhirQromY
  hPowDb : D (powKey nonce.val (yFl 0)) = some yPow
  hPow0 : yPow 0 = dPow
  yAbsPow : WhirQromY
  hAbsPowDb : D (absorb1Key (rBase + 6) (yFl 0) (yPow 0)) = some yAbsPow
  hMetaOut : ChMeta rd.t6 (rBase + 6) (yAbsPow 0) ByteArray.empty
  openedRows : Array (Array (Array ByteArray))
  siblings : Array Digest64
  hOpenExt : openedRows.size = rd.queries.size ∧
    (∀ i (hi : i < rd.queries.size), rd.queries[i]'hi < 2 ^ pAct.roundLeaves r) ∧
    (∀ i (_hi : i < rd.queries.size), ∃ lf salt,
      openedRows[i]? = some #[#[lf]] ∧ lf = rd.payloads[i]! ++ salt ∧
      rd.payloads[i]!.size =
        (if r == 0 then whirRound0Cols pAct.numCols zookRhoOpt *
          (2 ^ pAct.foldingFactor) * 8 else (2 ^ pAct.foldingFactor) * 40) ∧
      salt.size = pAct.zkSaltBytes) ∧
    (prunedMmcs (whirMerkleHasherWith (whirOracleOfDb D) pAct.mode.leafDomain)).verifyMultiBatch curRoot
      #[{ width := 1, logHeight := pAct.roundLeaves r }] rd.queries openedRows ⟨siblings⟩ = true
  hMkDb : merkleOpeningKeysInDb D pAct.mode.leafDomain (pAct.roundLeaves r) rd.queries openedRows siblings

/-- Flat witness of ALL transcript, residual, PoW, and Merkle keys recorded in `D` for Round `3`. -/
structure FinalRoundKeysInDb (D : WhirQromX → Option WhirQromY) (pAct : WhirParams)
    (curIn : TwoCursor) (chIn : V7Challenger) (claimIn : GoldilocksExt5) (curRoot : Digest64)
    (q3 : Nat) (rd : WhirFinalRoundData (whirOracleOfDb D) pAct 3 curIn chIn claimIn curRoot q3) : Type where
  cursSc : Fin 4 → TwoCursor
  chsSc : Fin 4 → V7Challenger
  sigmasSc : Fin 4 → GoldilocksExt5
  c0s : Fin 3 → GoldilocksExt5
  c2s : Fin 3 → GoldilocksExt5
  hScLen : rd.roundAlphas.size = 3
  hSc0 : cursSc 0 = curIn ∧ chsSc 0 = chIn ∧ chsSc (Fin.last 3) = rd.t1 ∧
    sigmasSc 0 = claimIn ∧ sigmasSc (Fin.last 3) = rd.claimOut
  hScStep : ∀ j : Fin 3, ∃ cMid,
    (cursSc j.castSucc).readFrontExt5 = some (cMid, c0s j) ∧
    cMid.readFrontExt5 = some (cursSc j.succ, c2s j) ∧
    sampleChallengeExt5With (whirOracleOfDb D)
      (observeTaggedWith (whirOracleOfDb D) (chsSc j.castSucc) .whirSumcheck
        (encodeSumcheckRound (c0s j) (c2s j))) = some (chsSc j.succ, rd.roundAlphas[j.val]!) ∧
    sigmasSc j.succ = sumcheckEvalDeg2 (c0s j)
      (sumcheckRecoverC1 (sigmasSc j.castSucc) (c0s j) (c2s j)) (c2s j) rd.roundAlphas[j.val]!
  hScDb : AllScStepsInDb D 20 3 c0s c2s chsSc
  hResLe : rd.residual.size ≤ 512
  yRes : WhirQromY
  hResDb : D (resHashKey rd.residual hResLe) = some yRes
  y24 : WhirQromY
  h24Db : D (absorb1Key 24 rd.t1.state (yRes 0)) = some y24
  nonce : Goldilocks
  tPow : V7Challenger
  dPow : Digest64
  hPowExt : rd.c2.readFrontBase = some (rd.c4, nonce) ∧
    powDigestWith (whirOracleOfDb D)
      (observeTaggedWith (whirOracleOfDb D) rd.t1 .whirSumcheck rd.resBytes) nonce = (tPow, dPow) ∧
    checkPowDigest pAct.queryPowBits dPow = true ∧
    rd.t4 = tPow.observeDigest64 dPow
  yPow : WhirQromY
  hPowDb : D (powKey nonce.val (y24 0)) = some yPow
  hPow0 : yPow 0 = dPow
  y25 : WhirQromY
  h25Db : D (absorb1Key 25 (y24 0) (yPow 0)) = some y25
  hMetaOut : ChMeta rd.t5 25 (y25 0) ByteArray.empty
  openedRows : Array (Array (Array ByteArray))
  siblings : Array Digest64
  hOpenExt : openedRows.size = rd.queries.size ∧
    (∀ i (hi : i < rd.queries.size), rd.queries[i]'hi < 2 ^ pAct.roundLeaves 3) ∧
    (∀ i (_hi : i < rd.queries.size), ∃ lf salt,
      openedRows[i]? = some #[#[lf]] ∧ lf = rd.payloads[i]! ++ salt ∧
      rd.payloads[i]!.size = (2 ^ pAct.foldingFactor) * 40 ∧ salt.size = pAct.zkSaltBytes) ∧
    (prunedMmcs (whirMerkleHasherWith (whirOracleOfDb D) pAct.mode.leafDomain)).verifyMultiBatch curRoot
      #[{ width := 1, logHeight := pAct.roundLeaves 3 }] rd.queries openedRows ⟨siblings⟩ = true
  hMkDb : merkleOpeningKeysInDb D pAct.mode.leafDomain (pAct.roundLeaves 3) rd.queries openedRows siblings

/-- Flat witness of ALL terminal sumcheck keys recorded in `D` (`fln` steps, `r = 26 .. 25+fln`). -/
structure TermKeysInDb (D : WhirQromX → Option WhirQromY) (pAct : WhirParams)
    (curIn : TwoCursor) (chIn : V7Challenger) (evalPoint : Array GoldilocksExt5)
    (claimIn : GoldilocksExt5) (baseOods : Array (GoldilocksExt5 × GoldilocksExt5))
    (combRand : GoldilocksExt5) (allFolds : Array GoldilocksExt5) (glued : Array GluedClaim)
    (residual : Array GoldilocksExt5)
    (td : WhirTermData (whirOracleOfDb D) pAct curIn chIn evalPoint claimIn baseOods combRand
      allFolds glued residual) : Type where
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
    sampleChallengeExt5With (whirOracleOfDb D)
      (observeTaggedWith (whirOracleOfDb D) (chsSc j.castSucc) .whirSumcheck
        (encodeSumcheckRound (c0s j) (c2s j))) = some (chsSc j.succ, td.tail[j.val]!) ∧
    sigmasSc j.succ = sumcheckEvalDeg2 (c0s j)
      (sumcheckRecoverC1 (sigmasSc j.castSucc) (c0s j) (c2s j)) (c2s j) td.tail[j.val]!
  hScDb : AllScStepsInDb D 25 pAct.logFinalPolyLen c0s c2s chsSc

private theorem qObserveTagged_allInDb_ex {H : WhirQromX → WhirQromY} {D : WhirQromX → Option WhirQromY}
    {ch : V7Challenger} {dom : Blake2bDomain} {bs : ByteArray}
    (hdom : dom ≠ .whirSqueeze) (hsz : bs.size ≤ whirMaxHashBytes)
    (hAll : AllQueriesInDb H D (qObserveTagged ch dom bs)) :
    ∃ y : WhirQromY,
      D (.hash dom (BoundedBytes.ofByteArray bs hsz)) = some y ∧
      (qObserveTagged ch dom bs).run H = observeTaggedWith (whirOracleOfDb D) ch dom bs ∧
      (whirOracleOfDb D).hashBytes dom bs = y 0 :=
  ⟨_, qObserveTagged_allInDb hdom hsz hAll⟩

private theorem qFlush_allInDb_ex {H : WhirQromX → WhirQromY} {D : WhirQromX → Option WhirQromY}
    {ch : V7Challenger} {r r' : UInt64} {st : Digest64} {pend : ByteArray}
    (hm : ChMeta ch r st pend) (hr : r + 1 = r') (hne : pend.size ≠ 0)
    (hsz : (absorbMsg r' st pend).size ≤ whirMaxHashBytes)
    (hAll : AllQueriesInDb H D (qFlush ch)) :
    ∃ y : WhirQromY,
      D (.hash .whirAbsorb (BoundedBytes.ofByteArray (absorbMsg r' st pend) hsz)) = some y ∧
      (qFlush ch).run H = (chFlushWith (whirOracleOfDb D) ch, fun i => y i.succ) ∧
      ChMeta (chFlushWith (whirOracleOfDb D) ch) r' (y 0) ByteArray.empty := by
  subst hr; exact ⟨_, qFlush_allInDb hm hne hsz hAll⟩

private theorem qPowFlush_allInDb_ex {H : WhirQromX → WhirQromY} {D : WhirQromX → Option WhirQromY}
    {ch tPow t4 : V7Challenger} {r r1 r2 : UInt64} {st : Digest64} {pend : ByteArray}
    {nonce : Goldilocks} {dPow : Digest64}
    (hm : ChMeta ch r st pend) (hr1 : r + 1 = r1) (hr2 : r + 2 = r2) (hne : pend.size ≠ 0)
    (hsz : (absorbMsg r1 st pend).size ≤ whirMaxHashBytes)
    (hpowDig : powDigestWith (whirOracleOfDb D) ch nonce = (tPow, dPow))
    (ht4 : t4 = tPow.observeDigest64 dPow)
    (hAll : AllQueriesInDb H D (qPowFlush ch nonce)) :
    ∃ yF yP yA : WhirQromY,
      D (.hash .whirAbsorb (BoundedBytes.ofByteArray (absorbMsg r1 st pend) hsz)) = some yF ∧
      D (powKey nonce.val (yF 0)) = some yP ∧
      D (absorb1Key r2 (yF 0) (yP 0)) = some yA ∧
      tPow = chFlushWith (whirOracleOfDb D) ch ∧ dPow = yP 0 ∧
      (qPowFlush ch nonce).run H = (chFlushWith (whirOracleOfDb D) t4, fun i => yP i.succ) ∧
      ChMeta (chFlushWith (whirOracleOfDb D) t4) r2 (yA 0) ByteArray.empty := by
  subst hr1; subst hr2; exact ⟨_, _, _, qPowFlush_allInDb hm hne hsz hpowDig ht4 hAll⟩

private theorem qInterRound_allInDb {H : WhirQromX → WhirQromY} {D : WhirQromX → Option WhirQromY}
    (hNoCol : ¬ DbHasCollision whirObs D) {ctx : WhirQromCtx} (hctx : ctx.OK)
    (r : Fin 4) (_hrLt : r.val < 3) (rBase : UInt64)
    (hrSc : ∀ j : Fin 3, isWhirAbsSqzRound (rBase + (j.val + 1).toUInt64) = true)
    (hrRoot : isWhirAbsSqzRound (rBase + 4) = true)
    (hrPow : isWhirPowRound (rBase + 6) = true)
    {curIn : TwoCursor} {chIn : V7Challenger} {stIn : Digest64} {claimIn : GoldilocksExt5}
    {curRoot : Digest64} {batchGamma : GoldilocksExt5} {zookRhoOpt : Option GoldilocksExt5}
    {foldStartOut : Nat}
    (hmIn : ChMeta chIn rBase stIn ByteArray.empty)
    (hr0Cols : whirRound0Cols ctx.pAct.numCols zookRhoOpt =
      (match ctx.p.mode with | .transparent => ctx.p.numCols | .zk => ctx.p.numCols + 5))
    (hsaltLe : ctx.pAct.zkSaltBytes ≤ 64)
    (rd : WhirInterRoundData (whirOracleOfDb D) ctx.pAct r.val curIn chIn claimIn curRoot
      batchGamma zookRhoOpt (ctx.rcAt r).numQueries foldStartOut)
    (hAll : AllQueriesInDb H D (qInterRound ctx.pAct r.val curIn chIn
      (match ctx.p.mode with | .transparent => ctx.p.numCols | .zk => ctx.p.numCols + 5))) :
    (qInterRound ctx.pAct r.val curIn chIn
      (match ctx.p.mode with | .transparent => ctx.p.numCols | .zk => ctx.p.numCols + 5)).run H =
      some (rd.c5, rd.t6) ∧
    Nonempty (InterRoundKeysInDb D ctx.pAct r.val rBase curIn chIn claimIn curRoot batchGamma zookRhoOpt
      (ctx.rcAt r).numQueries foldStartOut rd) := by
  have hk3 : ctx.pAct.foldingFactor = 3 := by
    unfold WhirQromCtx.pAct; cases ctx.p.mode <;> exact hctx.foldK3
  have hood2 : ctx.pAct.oodSamples = 2 := by
    unfold WhirQromCtx.pAct; cases ctx.p.mode <;> exact hctx.ood2
  have hcols20 : ctx.pAct.numCols = 20 := by
    unfold WhirQromCtx.pAct; cases ctx.p.mode <;> exact hctx.numCols20
  have hsc := rd.hsc; rw [hk3] at hsc
  obtain ⟨hScLen, cursSc, chsSc, sigmasSc, c0s, c2s, hc0, hcL, hch0, hchL, hsig0, hsigL, hscStep⟩ :=
    runSumcheckRoundsWith_extract hsc
  have hscStep' : ∀ j : Fin 3, ∃ cMid,
      (cursSc j.castSucc).readFrontExt5 = some (cMid, c0s j) ∧
      cMid.readFrontExt5 = some (cursSc j.succ, c2s j) ∧
      sampleChallengeExt5With (whirOracleOfDb D)
        (observeTaggedWith (whirOracleOfDb D) (chsSc j.castSucc) .whirSumcheck
          (encodeSumcheckRound (c0s j) (c2s j))) = some (chsSc j.succ, rd.roundAlphas[j.val]!) ∧
      sigmasSc j.succ = sumcheckEvalDeg2 (c0s j)
        (sumcheckRecoverC1 (sigmasSc j.castSucc) (c0s j) (c2s j)) (c2s j) rd.roundAlphas[j.val]! := by
    intro j
    obtain ⟨cMid, a, b, c, d⟩ := hscStep j
    have haE : rd.roundAlphas[j.val]'(by omega) = rd.roundAlphas[j.val]! :=
      (getElem!_pos rd.roundAlphas j.val (by omega)).symm
    rw [haE] at c d; exact ⟨cMid, a, b, c, d⟩
  delta qInterRound at hAll ⊢
  rw [hctx.qEq r] at hAll ⊢; dsimp only at hAll ⊢
  obtain ⟨hScAll, hCont1⟩ := allQueriesInDb_bind.mp hAll
  obtain ⟨hScRun, hmT1, hScDb⟩ := qRunSumcheckRounds_allInDb hNoCol 3 rBase stIn curIn rd.c1
    chIn rd.t1 chsSc cursSc c0s c2s (fun j => rd.roundAlphas[j.val]!)
    hmIn hc0 hcL hch0 hchL hrSc (fun j => by obtain ⟨c, a, b, d, _⟩ := hscStep' j; exact ⟨c, a, b, d⟩) hScAll
  rw [hScRun] at hCont1; dsimp only at hCont1
  rw [run_bind_whir, hScRun]; dsimp only
  rw [rd.hroot] at hCont1 ⊢; dsimp only at hCont1 ⊢
  obtain ⟨hFlR, hCont2⟩ := allQueriesInDb_bind.mp hCont1
  have hmNR : ChMeta (rd.t1.observeDigest64 rd.nextRoot) (rBase + 3) rd.t1.state
      (digest64Bytes rd.nextRoot) :=
    observeDigest64_meta_empty (by simpa using hmT1) rd.nextRoot
  have hneNR : (digest64Bytes rd.nextRoot).size ≠ 0 := by rw [digest64Bytes_size]; decide
  have hr4eq : (rBase + 3) + 1 = rBase + 4 := by rw [add_assoc]; rfl
  obtain ⟨yRoot, hDRoot, hRunFlR, hmFlR⟩ :=
    qFlush_allInDb_ex hmNR hr4eq hneNR (absorbMsg_digest64_size_le (rBase + 4) _ _) hFlR
  rw [hRunFlR] at hCont2; dsimp only at hCont2
  rw [run_bind_whir, hRunFlR]; dsimp only
  obtain ⟨hOodAll, hCont3⟩ := allQueriesInDb_bind.mp hCont2
  have hoods2 : readOodSamplesWith (whirOracleOfDb D) rd.c2 (rd.t1.observeDigest64 rd.nextRoot) 2 =
      some (rd.c3, rd.t3, rd.nextOod) := by rw [← hood2]; exact rd.hoods
  have hoods2Fl : readOodSamplesWith (whirOracleOfDb D) rd.c2
      (chFlushWith (whirOracleOfDb D) (rd.t1.observeDigest64 rd.nextRoot)) 2 =
      some (rd.c3, rd.t3, rd.nextOod) := by
    rw [readOodSamplesWith_eq_flush]; exact hoods2
  have hXofR := xofOnlyOracle_eq_db_abs hNoCol hrRoot hDRoot
  obtain ⟨yOod0, yOod1, hDO0, hDO1, hRunOod, hmT3⟩ :=
    qReadOod2_allInDb hmFlR hXofR hoods2Fl hOodAll
  rw [hRunOod] at hCont3; dsimp only at hCont3
  rw [run_bind_whir, hRunOod]; dsimp only
  have hqpowNe : ctx.pAct.queryPowBits ≠ 0 := by rw [hctx.qpowEq r]; have := hctx.qpowPos r; omega
  obtain ⟨nonce, tPow, dPow, hnonceRead, hpowDig, hpowChk, ht4Eq⟩ :=
    checkRoundPowWith_extract hqpowNe rd.hpow
  rw [hnonceRead] at hCont3 ⊢; dsimp only at hCont3 ⊢
  obtain ⟨hPowAll, hCont4⟩ := allQueriesInDb_bind.mp hCont3
  have hnePair : (digest64PairBytes (yOod0 0) (yOod1 0)).size ≠ 0 := by
    rw [digest64PairBytes_size]; decide
  have hr5eq : rBase + 4 + 1 = rBase + 5 := by rw [add_assoc]; rfl
  have hr6eq : rBase + 4 + 2 = rBase + 6 := by rw [add_assoc]; rfl
  obtain ⟨yFl, yPow, yAbsPow, hDFl, hDPow, hDAbsPow, htPowEq, hdPowEq, hRunPow, hmT4Fl⟩ :=
    qPowFlush_allInDb_ex hmT3 hr5eq hr6eq hnePair (absorbMsg_digest64Pair_size_le (rBase + 5) _ _ _)
      hpowDig ht4Eq hPowAll
  rw [hRunPow] at hCont4; dsimp only at hCont4
  rw [run_bind_whir, hRunPow]; dsimp only
  have hXofPow := xofOnlyOracle_eq_db_pow hNoCol hrPow hDAbsPow hDPow rfl
  have hqsXof : sampleQueryIndicesWith (xofOnlyOracle fun i => yPow i.succ)
      (chFlushWith (whirOracleOfDb D) rd.t4) (ctx.pAct.roundLeaves r.val) (ctx.rcAt r).numQueries =
      some (rd.t5, rd.queries) := by
    rw [← sampleQueryIndicesWith_congr_flushed hmT4Fl hXofPow,
      ← sampleQueryIndicesWith_eq_flush _ _ _ _ (hctx.qPos r)]
    exact rd.hqs
  rw [hqsXof] at hCont4 ⊢
  dsimp only at hCont4 ⊢
  have h23 : (2 : Nat) ^ 3 = 8 := rfl
  have hopen := rd.hopen
  rw [hk3, h23, hr0Cols] at hopen
  obtain ⟨openedRows, siblings, hparse, hvm⟩ := readAndVerifyPrunedOpeningWith_eq_parse hopen
  obtain ⟨hqsLt, horSz, _, hrowProps⟩ := parsePrunedOpening_props hparse
  have hparseEq : openedRows.size = rd.queries.size ∧
      (∀ i (hi : i < rd.queries.size), ∃ lf salt,
        openedRows[i]? = some #[#[lf]] ∧ lf = rd.payloads[i]! ++ salt ∧
        rd.payloads[i]!.size =
          (if r.val == 0 then whirRound0Cols ctx.pAct.numCols zookRhoOpt *
            (2 ^ ctx.pAct.foldingFactor) * 8 else (2 ^ ctx.pAct.foldingFactor) * 40) ∧
        salt.size = ctx.pAct.zkSaltBytes) := by
    refine ⟨horSz, fun i hi => ?_⟩
    obtain ⟨lf, salt, hor, hlf, hp, hs⟩ := hrowProps i hi
    refine ⟨lf, salt, hor, hlf, ?_, hs⟩
    rw [hk3, h23, hr0Cols]; exact hp
  rw [hparse] at hCont4 ⊢; dsimp only at hCont4 ⊢
  have hqSz : rd.queries.size = (ctx.rcAt r).numQueries := (sampleQueryIndicesWith_extract rd.hqs).2.1
  rw [ite_eq_left hqSz.le] at hCont4 ⊢
  obtain ⟨hMkAll, hCont5⟩ := allQueriesInDb_bind.mp hCont4
  have hLeafDomNe : ctx.pAct.mode.leafDomain ≠ .whirSqueeze := by
    unfold WhirQromCtx.pAct; cases hm : ctx.p.mode <;>
      simp [hm, WhirParams.zkExtParams, WhirMode.leafDomain]
  have hmrLe : whirRound0Cols ctx.pAct.numCols zookRhoOpt ≤ 25 :=
    whirRound0Cols_le_25 hcols20 zookRhoOpt
  have hRowsLe : ∀ i (hi : i < rd.queries.size), ∃ lf : ByteArray,
      openedRows[i]? = some #[#[lf]] ∧ lf.size ≤ whirMaxHashBytes := by
    intro i hi
    obtain ⟨lf, salt, hor, hlfEq, hpSz, hsSz⟩ := hparseEq.2 i hi
    refine ⟨lf, hor, ?_⟩
    rw [hlfEq, ByteArray.size_append, hpSz, hsSz, hk3, h23]
    split_ifs <;> (unfold whirMaxHashBytes; omega)
  have hMkDb := prunedOpeningM_allInDb hLeafDomNe hvm hRowsLe hMkAll
  have hmT5 := sampleQueryIndicesWith_meta (hctx.qPos r) hmT4Fl rd.hqs
  rw [run_bind_whir, ← sampleChallengeExt5With_congr_flushed hmT5 hXofPow, rd.hshift]; dsimp only
  have hflT5 : chFlushWith (whirOracleOfDb D) rd.t5 = rd.t5 := chFlushWith_eq_of_empty hmT5.2.2.2.2
  have hmT6 := sampleChallengeExt5With_meta (by rwa [hflT5]) rd.hshift
  refine ⟨rfl, ⟨{
    cursSc := cursSc, chsSc := chsSc, sigmasSc := sigmasSc, c0s := c0s, c2s := c2s,
    hScLen := hScLen, hSc0 := ⟨hc0, hch0, hchL, hsig0, hsigL⟩, hScStep := hscStep',
    hScDb := hScDb, yRoot := yRoot, hRootDb := hDRoot, yOod0 := yOod0, yOod1 := yOod1,
    hOod0Db := hDO0, hOod1Db := hDO1, yFl := yFl, hFlDb := hDFl,
    nonce := nonce, tPow := tPow, dPow := dPow,
    hPowExt := ⟨hnonceRead, hpowDig, hpowChk, ht4Eq⟩,
    yPow := yPow, hPowDb := hDPow, hPow0 := hdPowEq.symm,
    yAbsPow := yAbsPow, hAbsPowDb := hDAbsPow, hMetaOut := hmT6,
    openedRows := openedRows, siblings := siblings,
    hOpenExt := ⟨hparseEq.1, hqsLt, hparseEq.2, hvm⟩, hMkDb := hMkDb }⟩⟩

private theorem qFinalRound_allInDb {H : WhirQromX → WhirQromY} {D : WhirQromX → Option WhirQromY}
    (hNoCol : ¬ DbHasCollision whirObs D) {ctx : WhirQromCtx} (hctx : ctx.OK)
    {curIn : TwoCursor} {chIn : V7Challenger} {stIn : Digest64} {claimIn : GoldilocksExt5}
    {curRoot : Digest64}
    (hmIn : ChMeta chIn 20 stIn ByteArray.empty)
    (hsaltLe : ctx.pAct.zkSaltBytes ≤ 64)
    (rd : WhirFinalRoundData (whirOracleOfDb D) ctx.pAct 3 curIn chIn claimIn curRoot ctx.rc3.numQueries)
    (hAll : AllQueriesInDb H D (qFinalRound ctx.pAct curIn chIn)) :
    (qFinalRound ctx.pAct curIn chIn).run H = some (rd.c5, rd.t5) ∧
    Nonempty (FinalRoundKeysInDb D ctx.pAct curIn chIn claimIn curRoot ctx.rc3.numQueries rd) := by
  have hk3 : ctx.pAct.foldingFactor = 3 := by
    unfold WhirQromCtx.pAct; cases ctx.p.mode <;> exact hctx.foldK3
  have hsc := rd.hsc; rw [hk3] at hsc
  obtain ⟨hScLen, cursSc, chsSc, sigmasSc, c0s, c2s, hc0, hcL, hch0, hchL, hsig0, hsigL, hscStep⟩ :=
    runSumcheckRoundsWith_extract hsc
  have hscStep' : ∀ j : Fin 3, ∃ cMid,
      (cursSc j.castSucc).readFrontExt5 = some (cMid, c0s j) ∧
      cMid.readFrontExt5 = some (cursSc j.succ, c2s j) ∧
      sampleChallengeExt5With (whirOracleOfDb D)
        (observeTaggedWith (whirOracleOfDb D) (chsSc j.castSucc) .whirSumcheck
          (encodeSumcheckRound (c0s j) (c2s j))) = some (chsSc j.succ, rd.roundAlphas[j.val]!) ∧
      sigmasSc j.succ = sumcheckEvalDeg2 (c0s j)
        (sumcheckRecoverC1 (sigmasSc j.castSucc) (c0s j) (c2s j)) (c2s j) rd.roundAlphas[j.val]! := by
    intro j
    obtain ⟨cMid, a, b, c, d⟩ := hscStep j
    have haE : rd.roundAlphas[j.val]'(by omega) = rd.roundAlphas[j.val]! :=
      (getElem!_pos rd.roundAlphas j.val (by omega)).symm
    rw [haE] at c d; exact ⟨cMid, a, b, c, d⟩
  have hrSc3 : ∀ j : Fin 3, isWhirAbsSqzRound (20 + (j.val + 1).toUInt64) = true := by
    intro j; fin_cases j <;> decide
  have hq3 : ctx.pAct.queries[3]? = some ctx.rc3.numQueries := hctx.qEq 3
  delta qFinalRound at hAll ⊢
  rw [hq3] at hAll ⊢; dsimp only at hAll ⊢
  obtain ⟨hScAll, hCont1⟩ := allQueriesInDb_bind.mp hAll
  obtain ⟨hScRun, hmT1, hScDb⟩ := qRunSumcheckRounds_allInDb hNoCol 3 20 stIn curIn rd.c1
    chIn rd.t1 chsSc cursSc c0s c2s (fun j => rd.roundAlphas[j.val]!)
    hmIn hc0 hcL hch0 hchL hrSc3 (fun j => by obtain ⟨c, a, b, d, _⟩ := hscStep' j; exact ⟨c, a, b, d⟩) hScAll
  rw [hScRun] at hCont1; dsimp only at hCont1
  rw [run_bind_whir, hScRun]; dsimp only
  obtain ⟨cursRes, hr0, hrL, hrSt⟩ := rd.hresRead
  have hReadRes := qReadResCoeffs_eq_of_extract (2 ^ ctx.pAct.logFinalPolyLen) rd.c1 rd.c2
    ByteArray.empty cursRes rd.hresSz hr0 hrL hrSt
  have hResBytesEq : rd.residual.toList.foldl (fun acc x => GoldilocksExt5.pushBytes acc x) ByteArray.empty =
      encodeExt5Arr rd.residual := by
    unfold encodeExt5Arr; rw [← Array.foldl_toList]
  have hRdResBytes : rd.resBytes = encodeExt5Arr rd.residual := rd.hresBytes
  rw [hResBytesEq] at hReadRes
  rw [hReadRes] at hCont1 ⊢; dsimp only at hCont1 ⊢
  obtain ⟨hObsAll, hCont2⟩ := allQueriesInDb_bind.mp hCont1
  have hResLe : rd.residual.size ≤ 512 := by
    rw [rd.hresSz]
    have hfl : ctx.pAct.logFinalPolyLen ≤ 9 := hctx.flnLe9
    exact (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hfl).trans (by decide)
  obtain ⟨yRes, hDRes, hRunObs, hHObs⟩ := qObserveTagged_allInDb_ex
    (by decide : Blake2bDomain.whirSumcheck ≠ .whirSqueeze) (resArrBytes_size_le hResLe) hObsAll
  rw [hRunObs] at hCont2
  rw [run_bind_whir, hRunObs]
  have hqpowNe : ctx.pAct.queryPowBits ≠ 0 := by rw [hctx.qpowEq 3]; have := hctx.qpowPos 3; omega
  obtain ⟨nonce, tPow, dPow, hnonceRead, hpowDig, hpowChk, ht4Eq⟩ :=
    checkRoundPowWith_extract hqpowNe rd.hpow
  rw [hnonceRead] at hCont2 ⊢; dsimp only at hCont2 ⊢
  obtain ⟨hPowAll, hCont3⟩ := allQueriesInDb_bind.mp hCont2
  have hmT2 : ChMeta (observeTaggedWith (whirOracleOfDb D) rd.t1 .whirSumcheck (encodeExt5Arr rd.residual))
      23 rd.t1.state (digest64Bytes (yRes 0)) := by
    unfold observeTaggedWith; rw [hHObs]
    exact observeDigest64_meta_empty (by simpa using hmT1) _
  have hneResD : (digest64Bytes (yRes 0)).size ≠ 0 := by
    rw [digest64Bytes_size]; decide
  have hpowDig' : powDigestWith (whirOracleOfDb D)
      (observeTaggedWith (whirOracleOfDb D) rd.t1 .whirSumcheck (encodeExt5Arr rd.residual)) nonce =
      (tPow, dPow) := by rw [← hRdResBytes]; exact hpowDig
  have h231 : (23 : UInt64) + 1 = 24 := rfl
  have h232 : (23 : UInt64) + 2 = 25 := rfl
  obtain ⟨y24, yPow, y25, hD24, hDPow, hD25, _, hdPowEq, hRunPow, hmT4Fl⟩ :=
    qPowFlush_allInDb_ex hmT2 h231 h232 hneResD (absorbMsg_digest64_size_le 24 _ _) hpowDig' ht4Eq hPowAll
  rw [hRunPow] at hCont3; dsimp only at hCont3
  rw [run_bind_whir, hRunPow]; dsimp only
  have hXofPow := xofOnlyOracle_eq_db_pow hNoCol (by decide : isWhirPowRound 25 = true) hD25 hDPow rfl
  have hqsXof : sampleQueryIndicesWith (xofOnlyOracle fun i => yPow i.succ)
      (chFlushWith (whirOracleOfDb D) rd.t4) (ctx.pAct.roundLeaves 3) ctx.rc3.numQueries =
      some (rd.t5, rd.queries) := by
    rw [← sampleQueryIndicesWith_congr_flushed hmT4Fl hXofPow,
      ← sampleQueryIndicesWith_eq_flush _ _ _ _ (show 0 < ctx.rc3.numQueries from hctx.qPos 3)]
    exact rd.hqs
  rw [hqsXof] at hCont3 ⊢
  dsimp only at hCont3 ⊢
  have h23 : (2 : Nat) ^ 3 = 8 := rfl
  have hopen := rd.hopen; rw [hk3, h23] at hopen
  obtain ⟨openedRows, siblings, hparse, hvm⟩ := readAndVerifyPrunedOpeningWith_eq_parse hopen
  obtain ⟨hqsLt, horSz, _, hrowProps⟩ := parsePrunedOpening_props hparse
  rw [hparse] at hCont3 ⊢; dsimp only at hCont3 ⊢
  have hqSz : rd.queries.size = ctx.rc3.numQueries := (sampleQueryIndicesWith_extract rd.hqs).2.1
  rw [ite_eq_left hqSz.le] at hCont3 ⊢
  obtain ⟨hMkAll, _⟩ := allQueriesInDb_bind.mp hCont3
  have hLeafDomNe : ctx.pAct.mode.leafDomain ≠ .whirSqueeze := by
    unfold WhirQromCtx.pAct; cases hm : ctx.p.mode <;>
      simp [hm, WhirParams.zkExtParams, WhirMode.leafDomain]
  have hRowsLe : ∀ i (hi : i < rd.queries.size), ∃ lf : ByteArray,
      openedRows[i]? = some #[#[lf]] ∧ lf.size ≤ whirMaxHashBytes := by
    intro i hi
    obtain ⟨lf, salt, hor, hlfEq, hpSz, hsSz⟩ := hrowProps i hi
    refine ⟨lf, hor, ?_⟩
    rw [hlfEq, ByteArray.size_append, hpSz, hsSz]; unfold whirMaxHashBytes; omega
  have hMkDb := prunedOpeningM_allInDb hLeafDomNe hvm hRowsLe hMkAll
  have hmT5 := sampleQueryIndicesWith_meta (hctx.qPos 3) hmT4Fl rd.hqs
  rw [run_bind_whir]
  refine ⟨rfl, ⟨{
    cursSc := cursSc, chsSc := chsSc, sigmasSc := sigmasSc, c0s := c0s, c2s := c2s,
    hScLen := hScLen, hSc0 := ⟨hc0, hch0, hchL, hsig0, hsigL⟩, hScStep := hscStep',
    hScDb := hScDb, hResLe := hResLe, yRes := yRes, hResDb := hDRes,
    y24 := y24, h24Db := hD24, nonce := nonce, tPow := tPow, dPow := dPow,
    hPowExt := ⟨hnonceRead, hpowDig, hpowChk, ht4Eq⟩,
    yPow := yPow, hPowDb := hDPow, hPow0 := hdPowEq.symm,
    y25 := y25, h25Db := hD25, hMetaOut := hmT5,
    openedRows := openedRows, siblings := siblings,
    hOpenExt := ⟨horSz, hqsLt, fun i hi => by
      obtain ⟨lf, salt, hor, hlf, hp, hs⟩ := hrowProps i hi
      exact ⟨lf, salt, hor, hlf, by rw [hk3, h23]; exact hp, hs⟩, hvm⟩,
    hMkDb := hMkDb }⟩⟩

private theorem shapeValid_zkSaltBytes_le {ctx : WhirQromCtx} (hctx : ctx.OK) :
    ctx.pAct.zkSaltBytes ≤ 64 := by
  have hs := hctx.shapeOk
  unfold WhirParams.shapeValid at hs
  simp only [Bool.and_eq_true] at hs
  have htail := hs.2
  unfold WhirQromCtx.pAct
  cases hm : ctx.p.mode
  · rw [hm] at htail; dsimp only at htail ⊢; simp only [beq_iff_eq] at htail; omega
  · rw [hm] at htail; dsimp only at htail ⊢; simp only [Bool.and_eq_true, beq_iff_eq] at htail
    change ctx.p.zkSaltBytes ≤ 64; omega

private theorem qWhirCore_allInDb {H : WhirQromX → WhirQromY} {D : WhirQromX → Option WhirQromY}
    (hNoCol : ¬ DbHasCollision whirObs D) {ctx : WhirQromCtx} (hctx : ctx.OK)
    {curInit : TwoCursor} {chInit : V7Challenger} {stInit : Digest64}
    {evalPoint : Array GoldilocksExt5} {claimInit : GoldilocksExt5} {root0 : Digest64}
    {batchGamma : GoldilocksExt5} {baseOods : Array (GoldilocksExt5 × GoldilocksExt5)}
    {combRand : GoldilocksExt5} {zookRhoOpt : Option GoldilocksExt5}
    (hmInit : ChMeta chInit 2 stInit ByteArray.empty)
    (hr0Cols : whirRound0Cols ctx.pAct.numCols zookRhoOpt =
      (match ctx.p.mode with | .transparent => ctx.p.numCols | .zk => ctx.p.numCols + 5))
    (hcore : verifyWhirCoreWith (whirOracleOfDb D) ctx.pAct curInit chInit evalPoint claimInit root0
      batchGamma baseOods combRand zookRhoOpt = true)
    (hAll : AllQueriesInDb H D (qWhirCore ctx curInit chInit
      (match ctx.p.mode with | .transparent => ctx.p.numCols | .zk => ctx.p.numCols + 5))) :
    ∃ (rd0 : WhirInterRoundData (whirOracleOfDb D) ctx.pAct 0 curInit chInit claimInit root0
        batchGamma zookRhoOpt ctx.rc0.numQueries ctx.pAct.foldingFactor)
      (rd1 : WhirInterRoundData (whirOracleOfDb D) ctx.pAct 1 rd0.c5 rd0.t6 rd0.claimOut rd0.nextRoot
        batchGamma zookRhoOpt ctx.rc1.numQueries (ctx.pAct.foldingFactor + ctx.pAct.foldingFactor))
      (rd2 : WhirInterRoundData (whirOracleOfDb D) ctx.pAct 2 rd1.c5 rd1.t6 rd1.claimOut rd1.nextRoot
        batchGamma zookRhoOpt ctx.rc2.numQueries
        (ctx.pAct.foldingFactor + ctx.pAct.foldingFactor + ctx.pAct.foldingFactor))
      (rd3 : WhirFinalRoundData (whirOracleOfDb D) ctx.pAct 3 rd2.c5 rd2.t6 rd2.claimOut rd2.nextRoot
        ctx.rc3.numQueries)
      (td : WhirTermData (whirOracleOfDb D) ctx.pAct rd3.c5 rd3.t5 evalPoint rd3.claimOut
        baseOods combRand
        (((rd0.roundAlphas ++ rd1.roundAlphas) ++ rd2.roundAlphas) ++ rd3.roundAlphas)
        ((rd0.gluedAdded ++ rd1.gluedAdded) ++ rd2.gluedAdded) rd3.residual),
      Nonempty (InterRoundKeysInDb D ctx.pAct 0 2 curInit chInit claimInit root0 batchGamma zookRhoOpt
        ctx.rc0.numQueries ctx.pAct.foldingFactor rd0) ∧
      Nonempty (InterRoundKeysInDb D ctx.pAct 1 8 rd0.c5 rd0.t6 rd0.claimOut rd0.nextRoot batchGamma
        zookRhoOpt ctx.rc1.numQueries (ctx.pAct.foldingFactor + ctx.pAct.foldingFactor) rd1) ∧
      Nonempty (InterRoundKeysInDb D ctx.pAct 2 14 rd1.c5 rd1.t6 rd1.claimOut rd1.nextRoot batchGamma
        zookRhoOpt ctx.rc2.numQueries
        (ctx.pAct.foldingFactor + ctx.pAct.foldingFactor + ctx.pAct.foldingFactor) rd2) ∧
      Nonempty (FinalRoundKeysInDb D ctx.pAct rd2.c5 rd2.t6 rd2.claimOut rd2.nextRoot ctx.rc3.numQueries rd3) ∧
      Nonempty (TermKeysInDb D ctx.pAct rd3.c5 rd3.t5 evalPoint rd3.claimOut baseOods combRand
        (((rd0.roundAlphas ++ rd1.roundAlphas) ++ rd2.roundAlphas) ++ rd3.roundAlphas)
        ((rd0.gluedAdded ++ rd1.gluedAdded) ++ rd2.gluedAdded) rd3.residual td) := by
  have hnr4 : ctx.pAct.numRounds = 4 := by
    unfold WhirQromCtx.pAct; cases ctx.p.mode <;> exact hctx.numRounds4
  have hsaltLe := shapeValid_zkSaltBytes_le hctx
  obtain ⟨rd0, rd1, rd2, rd3, td, _⟩ := verifyWhirCoreWith_full4_extract hnr4
    (hctx.qEq 0) (hctx.qEq 1) (hctx.qEq 2) (hctx.qEq 3) hcore
  delta qWhirCore at hAll
  obtain ⟨hA0, hC1⟩ := allQueriesInDb_bind.mp hAll
  obtain ⟨hR0, ⟨k0⟩⟩ := qInterRound_allInDb hNoCol hctx 0 (by decide) 2
    (fun j => by fin_cases j <;> decide) (by decide) (by decide) hmInit hr0Cols hsaltLe rd0 hA0
  change (qInterRound ctx.pAct 0 _ _ _).run H = _ at hR0
  rw [hR0] at hC1; dsimp only at hC1
  obtain ⟨hA1, hC2⟩ := allQueriesInDb_bind.mp hC1
  obtain ⟨hR1, ⟨k1⟩⟩ := qInterRound_allInDb hNoCol hctx 1 (by decide) 8
    (fun j => by fin_cases j <;> decide) (by decide) (by decide) k0.hMetaOut hr0Cols hsaltLe rd1 hA1
  change (qInterRound ctx.pAct 1 _ _ _).run H = _ at hR1
  rw [hR1] at hC2; dsimp only at hC2
  obtain ⟨hA2, hC3⟩ := allQueriesInDb_bind.mp hC2
  obtain ⟨hR2, ⟨k2⟩⟩ := qInterRound_allInDb hNoCol hctx 2 (by decide) 14
    (fun j => by fin_cases j <;> decide) (by decide) (by decide) k1.hMetaOut hr0Cols hsaltLe rd2 hA2
  change (qInterRound ctx.pAct 2 _ _ _).run H = _ at hR2
  rw [hR2] at hC3; dsimp only at hC3
  obtain ⟨hA3, hC4⟩ := allQueriesInDb_bind.mp hC3
  obtain ⟨hR3, ⟨k3⟩⟩ := qFinalRound_allInDb hNoCol hctx k2.hMetaOut hsaltLe rd3 hA3
  rw [hR3] at hC4; dsimp only at hC4
  obtain ⟨hAT, _⟩ := allQueriesInDb_bind.mp hC4
  obtain ⟨hTailSz, cursT, chsT, sigsT, c0T, c2T, hc0, hcL, hch0, hchL, hsig0, hsigL, hstT⟩ :=
    runSumcheckRoundsWith_extract td.hsc
  have hstT' : ∀ j : Fin ctx.pAct.logFinalPolyLen, ∃ cMid,
      (cursT j.castSucc).readFrontExt5 = some (cMid, c0T j) ∧
      cMid.readFrontExt5 = some (cursT j.succ, c2T j) ∧
      sampleChallengeExt5With (whirOracleOfDb D)
        (observeTaggedWith (whirOracleOfDb D) (chsT j.castSucc) .whirSumcheck
          (encodeSumcheckRound (c0T j) (c2T j))) = some (chsT j.succ, td.tail[j.val]!) ∧
      sigsT j.succ = sumcheckEvalDeg2 (c0T j)
        (sumcheckRecoverC1 (sigsT j.castSucc) (c0T j) (c2T j)) (c2T j) td.tail[j.val]! := by
    intro j
    obtain ⟨cMid, a, b, c, d⟩ := hstT j
    have haE : td.tail[j.val]'(by omega) = td.tail[j.val]! := (getElem!_pos td.tail j.val (by omega)).symm
    rw [haE] at c d; exact ⟨cMid, a, b, c, d⟩
  have hrTerm : ∀ j : Fin ctx.fln, isWhirAbsSqzRound ((25 : UInt64) + (j.val + 1).toUInt64) = true := by
    intro j
    have hj : j.val < 9 := lt_of_lt_of_le j.isLt hctx.flnLe9
    have htn : ((25 : UInt64) + (j.val + 1).toUInt64).toNat = 26 + j.val := by
      simp [Nat.toUInt64, UInt64.toNat_add]; omega
    unfold isWhirAbsSqzRound
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, htn]
    exact Or.inr ⟨by omega, by omega⟩
  obtain ⟨_, _, hScDbT⟩ := qRunSumcheckRounds_allInDb hNoCol ctx.fln 25 (k3.y25 0) rd3.c5 td.cFin
    rd3.t5 td.tFin chsT cursT c0T c2T (fun j => td.tail[j.val]!)
    k3.hMetaOut hc0 hcL hch0 hchL hrTerm
    (fun j => by obtain ⟨c, a, b, d, _⟩ := hstT' j; exact ⟨c, a, b, d⟩) hAT
  exact ⟨rd0, rd1, rd2, rd3, td, ⟨k0⟩, ⟨k1⟩, ⟨k2⟩, ⟨k3⟩, ⟨{
    cursSc := cursT, chsSc := chsT, sigmasSc := sigsT, c0s := c0T, c2s := c2T,
    hTailSz := hTailSz, hSc0 := ⟨hc0, hch0, hchL, hsig0, hsigL⟩,
    hScStep := hstT', hScDb := hScDbT }⟩⟩

private theorem qSetupTransparent_allInDb {H : WhirQromX → WhirQromY}
    {D : WhirQromX → Option WhirQromY} (hNoCol : ¬ DbHasCollision whirObs D)
    {ctx : WhirQromCtx} (hctx : ctx.OK)
    {cur1 cur2 : TwoCursor} {ch0 ch2 ch3 ch4 : V7Challenger} {root0 : Digest64}
    {batchGamma combRand : GoldilocksExt5} {baseOods : Array (GoldilocksExt5 × GoldilocksExt5)}
    (hm0 : ChMeta ch0 0 ch0.state ByteArray.empty)
    (hgamma : sampleChallengeExt5With (whirOracleOfDb D) (ch0.observeDigest64 root0) = some (ch2, batchGamma))
    (hoods : readOodSamplesWith (whirOracleOfDb D) cur1 ch2 ctx.p.oodSamples = some (cur2, ch3, baseOods))
    (hcomb : sampleChallengeExt5With (whirOracleOfDb D) ch3 = some (ch4, combRand))
    (hAll : AllQueriesInDb H D (qSetupTransparent ctx cur1 ch0 root0)) :
    ∃ (y1 yO0 yO1 y2 : WhirQromY),
      D (absorb1Key 1 ch0.state root0) = some y1 ∧
      D (ext5HashKey .whirOod (baseOods[0]!).2) = some yO0 ∧
      D (ext5HashKey .whirOod (baseOods[1]!).2) = some yO1 ∧
      D (absorb2Key 2 (y1 0) (yO0 0) (yO1 0)) = some y2 ∧
      ChMeta ch4 2 (y2 0) ByteArray.empty ∧
      AllQueriesInDb H D (qWhirCore ctx cur2 ch4 ctx.p.numCols) := by
  delta qSetupTransparent at hAll
  have hmObs : ChMeta (ch0.observeDigest64 root0) 0 ch0.state (digest64Bytes root0) :=
    observeDigest64_meta_empty hm0 root0
  obtain ⟨hFl1, hCont2⟩ := allQueriesInDb_bind.mp hAll
  have h01 : (0 : UInt64) + 1 = 1 := rfl
  obtain ⟨y1, hD1, hRunFl1, hmFl1⟩ := qFlush_allInDb_ex hmObs h01
    (by rw [digest64Bytes_size]; decide) (absorbMsg_digest64_size_le 1 _ _) hFl1
  rw [hRunFl1] at hCont2; dsimp only at hCont2
  have hXof1 := xofOnlyOracle_eq_db_abs hNoCol (by decide : isWhirAbsSqzRound 1 = true) hD1
  have hgammaXof : sampleChallengeExt5With (xofOnlyOracle fun i => y1 i.succ)
      (chFlushWith (whirOracleOfDb D) (ch0.observeDigest64 root0)) = some (ch2, batchGamma) := by
    rw [← sampleChallengeExt5With_congr_flushed hmFl1 hXof1, ← sampleChallengeExt5With_eq_flush]
    exact hgamma
  rw [hgammaXof] at hCont2; dsimp only at hCont2
  have hmCh2 := sampleChallengeExt5With_meta hmFl1 hgamma
  obtain ⟨hOodAll, hCont3⟩ := allQueriesInDb_bind.mp hCont2
  have hoods2 : readOodSamplesWith (whirOracleOfDb D) cur1 ch2 2 = some (cur2, ch3, baseOods) := by
    rw [← hctx.ood2]; exact hoods
  obtain ⟨yO0, yO1, hDO0, hDO1, hRunOod, hmCh3⟩ := qReadOod2_allInDb hmCh2 hXof1 hoods2 hOodAll
  rw [hRunOod] at hCont3; dsimp only at hCont3
  obtain ⟨hFl2, hCont4⟩ := allQueriesInDb_bind.mp hCont3
  have h11 : (1 : UInt64) + 1 = 2 := rfl
  obtain ⟨y2, hD2, hRunFl2, hmFl2⟩ := qFlush_allInDb_ex hmCh3 h11
    (by rw [digest64PairBytes_size]; decide) (absorbMsg_digest64Pair_size_le 2 _ _ _) hFl2
  rw [hRunFl2] at hCont4; dsimp only at hCont4
  have hXof2 := xofOnlyOracle_eq_db_abs hNoCol (by decide : isWhirAbsSqzRound 2 = true) hD2
  have hcombXof : sampleChallengeExt5With (xofOnlyOracle fun i => y2 i.succ)
      (chFlushWith (whirOracleOfDb D) ch3) = some (ch4, combRand) := by
    rw [← sampleChallengeExt5With_congr_flushed hmFl2 hXof2, ← sampleChallengeExt5With_eq_flush]
    exact hcomb
  rw [hcombXof] at hCont4; dsimp only at hCont4
  exact ⟨y1, yO0, yO1, y2, hD1, hDO0, hDO1, hD2, sampleChallengeExt5With_meta hmFl2 hcomb, hCont4⟩

private theorem qSetupZk_allInDb {H : WhirQromX → WhirQromY}
    {D : WhirQromX → Option WhirQromY} (hNoCol : ¬ DbHasCollision whirObs D)
    {ctx : WhirQromCtx} (hctx : ctx.OK)
    {cur1 cur2 cur3 : TwoCursor} {ch0 ch3 ch4 ch5 ch6 : V7Challenger} {root0 : Digest64}
    {maskTarget zookRho batchGamma combRand : GoldilocksExt5}
    {baseOods : Array (GoldilocksExt5 × GoldilocksExt5)}
    (hm0 : ChMeta ch0 0 ch0.state ByteArray.empty)
    (hmask : cur1.readFrontExt5 = some (cur2, maskTarget))
    (hrho : sampleChallengeExt5With (whirOracleOfDb D)
      (observeTaggedWith (whirOracleOfDb D) (ch0.observeDigest64 root0) .whirSumcheck
        (GoldilocksExt5.pushBytes ByteArray.empty maskTarget)) = some (ch3, zookRho))
    (hgamma : sampleChallengeExt5With (whirOracleOfDb D) ch3 = some (ch4, batchGamma))
    (hoods : readOodSamplesWith (whirOracleOfDb D) cur2 ch4 ctx.p.oodSamples = some (cur3, ch5, baseOods))
    (hcomb : sampleChallengeExt5With (whirOracleOfDb D) ch5 = some (ch6, combRand))
    (hAll : AllQueriesInDb H D (qSetupZk ctx cur1 ch0 root0)) :
    ∃ (yMask y1 yO0 yO1 y2 : WhirQromY),
      D (ext5HashKey .whirSumcheck maskTarget) = some yMask ∧
      D (absorb2Key 1 ch0.state root0 (yMask 0)) = some y1 ∧
      D (ext5HashKey .whirOod (baseOods[0]!).2) = some yO0 ∧
      D (ext5HashKey .whirOod (baseOods[1]!).2) = some yO1 ∧
      D (absorb2Key 2 (y1 0) (yO0 0) (yO1 0)) = some y2 ∧
      ChMeta ch6 2 (y2 0) ByteArray.empty ∧
      AllQueriesInDb H D (qWhirCore ctx cur3 ch6 (ctx.p.numCols + 5)) := by
  delta qSetupZk at hAll
  rw [hmask] at hAll; dsimp only at hAll
  have hmObsR : ChMeta (ch0.observeDigest64 root0) 0 ch0.state (digest64Bytes root0) :=
    observeDigest64_meta_empty hm0 root0
  obtain ⟨hMaskAll, hCont2⟩ := allQueriesInDb_bind.mp hAll
  obtain ⟨yMask, hDMask, hRunMask, hHMask⟩ :=
    qObserveTagged_allInDb_ex (by decide) (ext5Bytes_size_le _) hMaskAll
  rw [hRunMask] at hCont2
  set ch2 := observeTaggedWith (whirOracleOfDb D) (ch0.observeDigest64 root0) .whirSumcheck
    (GoldilocksExt5.pushBytes ByteArray.empty maskTarget)
  have hmCh2 : ChMeta ch2 0 ch0.state (digest64PairBytes root0 (yMask 0)) := by
    dsimp only [ch2]; unfold observeTaggedWith; rw [hHMask]
    exact observeDigest64_meta_one hmObsR _
  obtain ⟨hFl1, hCont3⟩ := allQueriesInDb_bind.mp hCont2
  have h01 : (0 : UInt64) + 1 = 1 := rfl
  obtain ⟨y1, hD1, hRunFl1, hmFl1⟩ := qFlush_allInDb_ex hmCh2 h01
    (by rw [digest64PairBytes_size]; decide) (absorbMsg_digest64Pair_size_le 1 _ _ _) hFl1
  rw [hRunFl1] at hCont3; dsimp only at hCont3
  have hXof1 := xofOnlyOracle_eq_db_abs hNoCol (by decide : isWhirAbsSqzRound 1 = true) hD1
  have hrhoXof : sampleChallengeExt5With (xofOnlyOracle fun i => y1 i.succ)
      (chFlushWith (whirOracleOfDb D) ch2) = some (ch3, zookRho) := by
    rw [← sampleChallengeExt5With_congr_flushed hmFl1 hXof1, ← sampleChallengeExt5With_eq_flush]
    exact hrho
  rw [hrhoXof] at hCont3; dsimp only at hCont3
  have hmCh3 := sampleChallengeExt5With_meta hmFl1 hrho
  have hflCh3 : chFlushWith (whirOracleOfDb D) ch3 = ch3 := chFlushWith_eq_of_empty hmCh3.2.2.2.2
  have hgammaXof : sampleChallengeExt5With (xofOnlyOracle fun i => y1 i.succ) ch3 =
      some (ch4, batchGamma) := by
    rw [← sampleChallengeExt5With_congr_flushed hmCh3 hXof1]
    exact hgamma
  rw [hgammaXof] at hCont3; dsimp only at hCont3
  have hmCh4 := sampleChallengeExt5With_meta (by rwa [hflCh3]) hgamma
  obtain ⟨hOodAll, hCont4⟩ := allQueriesInDb_bind.mp hCont3
  have hoods2 : readOodSamplesWith (whirOracleOfDb D) cur2 ch4 2 = some (cur3, ch5, baseOods) := by
    rw [← hctx.ood2]; exact hoods
  obtain ⟨yO0, yO1, hDO0, hDO1, hRunOod, hmCh5⟩ := qReadOod2_allInDb hmCh4 hXof1 hoods2 hOodAll
  rw [hRunOod] at hCont4; dsimp only at hCont4
  obtain ⟨hFl2, hCont5⟩ := allQueriesInDb_bind.mp hCont4
  have h11 : (1 : UInt64) + 1 = 2 := rfl
  obtain ⟨y2, hD2, hRunFl2, hmFl2⟩ := qFlush_allInDb_ex hmCh5 h11
    (by rw [digest64PairBytes_size]; decide) (absorbMsg_digest64Pair_size_le 2 _ _ _) hFl2
  rw [hRunFl2] at hCont5; dsimp only at hCont5
  have hXof2 := xofOnlyOracle_eq_db_abs hNoCol (by decide : isWhirAbsSqzRound 2 = true) hD2
  have hcombXof : sampleChallengeExt5With (xofOnlyOracle fun i => y2 i.succ)
      (chFlushWith (whirOracleOfDb D) ch5) = some (ch6, combRand) := by
    rw [← sampleChallengeExt5With_congr_flushed hmFl2 hXof2, ← sampleChallengeExt5With_eq_flush]
    exact hcomb
  rw [hcombXof] at hCont5; dsimp only at hCont5
  exact ⟨yMask, y1, yO0, yO1, y2, hDMask, hD1, hDO0, hDO1, hD2,
    sampleChallengeExt5With_meta hmFl2 hcomb, hCont5⟩

/-- **Full Transparent Key-Recording Theorem (`whirVerComp_records_all_keys_transparent`):**
If `¬ DbHasCollision whirObs D`, `verifyTransparentMultiWith (whirOracleOfDb D) = true`, and
`AllQueriesInDb H D (whirVerComp ctx proof)`, then EVERY Setup, Round `0..3`, PoW, Merkle,
and Terminal Sumcheck key is genuinely recorded in `D`! -/
theorem whirVerComp_records_all_keys_transparent {H : WhirQromX → WhirQromY}
    {D : WhirQromX → Option WhirQromY} (hNoCol : ¬ DbHasCollision whirObs D)
    {ctx : WhirQromCtx} (hctx : ctx.OK) (hmode : ctx.p.mode = .transparent)
    {proof : ByteArray}
    (hacc : verifyTransparentMultiWith (whirOracleOfDb D) ctx.p ctx.evalPointArr ctx.targetsArr proof = true)
    (hAll : AllQueriesInDb H D (whirVerComp ctx proof)) :
    ∃ (cur0 cur1 cur2 : TwoCursor) (ch2 ch3 ch4 : V7Challenger) (claim0 : GoldilocksExt5)
      (root0 : Digest64) (batchGamma : GoldilocksExt5)
      (baseOods : Array (GoldilocksExt5 × GoldilocksExt5)) (combRand : GoldilocksExt5)
      (y1 yO0 yO1 y2 : WhirQromY),
      let ch0 := initWhirChallengerMultiWith (whirOracleOfDb D) ctx.p ctx.evalPointArr ctx.targetsArr
      cur0 = ⟨proof, 4, proof.size⟩ ∧
      cur0.readFrontDigest64 = some (cur1, root0) ∧
      D (absorb1Key 1 ch0.state root0) = some y1 ∧
      D (ext5HashKey .whirOod (baseOods[0]!).2) = some yO0 ∧
      D (ext5HashKey .whirOod (baseOods[1]!).2) = some yO1 ∧
      D (absorb2Key 2 (y1 0) (yO0 0) (yO1 0)) = some y2 ∧
      ChMeta ch4 2 (y2 0) ByteArray.empty ∧
      sampleChallengeExt5With (whirOracleOfDb D) (ch0.observeDigest64 root0) = some (ch2, batchGamma) ∧
      readOodSamplesWith (whirOracleOfDb D) cur1 ch2 ctx.p.oodSamples = some (cur2, ch3, baseOods) ∧
      sampleChallengeExt5With (whirOracleOfDb D) ch3 = some (ch4, combRand) ∧
      GoldilocksExt5.toModel claim0 =
        (∑ c : Fin ctx.targetsArr.size,
          GoldilocksExt5.toModel ctx.targetsArr[c.val] * (GoldilocksExt5.toModel batchGamma) ^ c.val) +
        (∑ i : Fin baseOods.size,
          (GoldilocksExt5.toModel combRand) ^ (1 + i.val) *
            GoldilocksExt5.toModel baseOods[i.val].2) ∧
      ∃ (rd0 : WhirInterRoundData (whirOracleOfDb D) ctx.pAct 0 cur2 ch4 claim0 root0
          batchGamma none ctx.rc0.numQueries ctx.pAct.foldingFactor)
        (rd1 : WhirInterRoundData (whirOracleOfDb D) ctx.pAct 1 rd0.c5 rd0.t6 rd0.claimOut rd0.nextRoot
          batchGamma none ctx.rc1.numQueries (ctx.pAct.foldingFactor + ctx.pAct.foldingFactor))
        (rd2 : WhirInterRoundData (whirOracleOfDb D) ctx.pAct 2 rd1.c5 rd1.t6 rd1.claimOut rd1.nextRoot
          batchGamma none ctx.rc2.numQueries
          (ctx.pAct.foldingFactor + ctx.pAct.foldingFactor + ctx.pAct.foldingFactor))
        (rd3 : WhirFinalRoundData (whirOracleOfDb D) ctx.pAct 3 rd2.c5 rd2.t6 rd2.claimOut rd2.nextRoot
          ctx.rc3.numQueries)
        (td : WhirTermData (whirOracleOfDb D) ctx.pAct rd3.c5 rd3.t5 ctx.evalPointArr rd3.claimOut
          baseOods combRand
          (((rd0.roundAlphas ++ rd1.roundAlphas) ++ rd2.roundAlphas) ++ rd3.roundAlphas)
          ((rd0.gluedAdded ++ rd1.gluedAdded) ++ rd2.gluedAdded) rd3.residual),
        Nonempty (InterRoundKeysInDb D ctx.pAct 0 2 cur2 ch4 claim0 root0 batchGamma none
          ctx.rc0.numQueries ctx.pAct.foldingFactor rd0) ∧
        Nonempty (InterRoundKeysInDb D ctx.pAct 1 8 rd0.c5 rd0.t6 rd0.claimOut rd0.nextRoot batchGamma
          none ctx.rc1.numQueries (ctx.pAct.foldingFactor + ctx.pAct.foldingFactor) rd1) ∧
        Nonempty (InterRoundKeysInDb D ctx.pAct 2 14 rd1.c5 rd1.t6 rd1.claimOut rd1.nextRoot batchGamma
          none ctx.rc2.numQueries
          (ctx.pAct.foldingFactor + ctx.pAct.foldingFactor + ctx.pAct.foldingFactor) rd2) ∧
        Nonempty (FinalRoundKeysInDb D ctx.pAct rd2.c5 rd2.t6 rd2.claimOut rd2.nextRoot ctx.rc3.numQueries rd3) ∧
        Nonempty (TermKeysInDb D ctx.pAct rd3.c5 rd3.t5 ctx.evalPointArr rd3.claimOut baseOods combRand
          (((rd0.roundAlphas ++ rd1.roundAlphas) ++ rd2.roundAlphas) ++ rd3.roundAlphas)
          ((rd0.gluedAdded ++ rd1.gluedAdded) ++ rd2.gluedAdded) rd3.residual td) := by
  obtain ⟨_, _, _, _, hsz4, hb0, hb1, hb2, hb3, cur0, cur1, cur2, ch2, ch3, ch4, claim0, root0,
    batchGamma, baseOods, combRand, hcur0, hroot0, hgamma, hoods, hcomb, hcl0, hcore⟩ :=
    verifyTransparentMultiWith_guards_full hacc
  have hinitT : TwoCursor.init proof = some (.transparent, cur0) :=
    (twoCursor_init_transparent_iff proof cur0).mpr ⟨hsz4, hb0, hb1, hb2, hb3, hcur0⟩
  delta whirVerComp at hAll
  rw [hinitT, hmode] at hAll; simp only at hAll
  rw [show (WhirMode.transparent != WhirMode.transparent) = false from rfl,
    ite_eq_right Bool.false_ne_true, hroot0] at hAll; simp only at hAll
  obtain ⟨hInitAll, hCont1⟩ := allQueriesInDb_bind.mp hAll
  rw [qInitChallenger_allInDb hInitAll] at hCont1
  have hm0 : ChMeta (initWhirChallengerMultiWith (whirOracleOfDb D) ctx.p ctx.evalPointArr ctx.targetsArr)
      0 (initWhirChallengerMultiWith (whirOracleOfDb D) ctx.p ctx.evalPointArr ctx.targetsArr).state
      ByteArray.empty := chInitWith_meta _ _
  obtain ⟨y1, yO0, yO1, y2, hD1, hDO0, hDO1, hD2, hmCh4, hCont4⟩ :=
    qSetupTransparent_allInDb hNoCol hctx hm0 hgamma hoods hcomb hCont1
  have hpActEq : ctx.pAct = ctx.p := by unfold WhirQromCtx.pAct; rw [hmode]
  have hcoreAct : verifyWhirCoreWith (whirOracleOfDb D) ctx.pAct cur2 ch4 ctx.evalPointArr claim0
      root0 batchGamma baseOods combRand none = true := by rw [hpActEq]; exact hcore
  have hr0Eq : whirRound0Cols ctx.pAct.numCols none =
      (match ctx.p.mode with | .transparent => ctx.p.numCols | .zk => ctx.p.numCols + 5) := by
    unfold whirRound0Cols; rw [hpActEq, hmode]
  have hContCore : AllQueriesInDb H D (qWhirCore ctx cur2 ch4
      (match ctx.p.mode with | .transparent => ctx.p.numCols | .zk => ctx.p.numCols + 5)) := by
    rw [hmode]; exact hCont4
  obtain ⟨rd0, rd1, rd2, rd3, td, k0, k1, k2, k3, kt⟩ :=
    qWhirCore_allInDb hNoCol hctx hmCh4 hr0Eq hcoreAct hContCore
  exact ⟨cur0, cur1, cur2, ch2, ch3, ch4, claim0, root0, batchGamma, baseOods, combRand,
    y1, yO0, yO1, y2, hcur0, hroot0, hD1, hDO0, hDO1, hD2, hmCh4, hgamma, hoods, hcomb, hcl0,
    rd0, rd1, rd2, rd3, td, k0, k1, k2, k3, kt⟩

/-- **Full ZK Key-Recording Theorem (`whirVerComp_records_all_keys_zk`):**
If `¬ DbHasCollision whirObs D`, `verifyZkMultiWith (whirOracleOfDb D) = true`, and
`AllQueriesInDb H D (whirVerComp ctx proof)`, then EVERY Setup (incl. `maskTarget`), Round `0..3`,
PoW, Merkle, and Terminal Sumcheck key is genuinely recorded in `D`! -/
theorem whirVerComp_records_all_keys_zk {H : WhirQromX → WhirQromY}
    {D : WhirQromX → Option WhirQromY} (hNoCol : ¬ DbHasCollision whirObs D)
    {ctx : WhirQromCtx} (hctx : ctx.OK) (hmode : ctx.p.mode = .zk)
    {proof : ByteArray}
    (hacc : verifyZkMultiWith (whirOracleOfDb D) ctx.p ctx.evalPointArr ctx.targetsArr proof = true)
    (hAll : AllQueriesInDb H D (whirVerComp ctx proof)) :
    ∃ (cur0 cur1 cur2 cur3 : TwoCursor) (ch3 ch4 ch5 ch6 : V7Challenger) (claim0 : GoldilocksExt5)
      (root0 : Digest64) (maskTarget zookRho batchGamma : GoldilocksExt5)
      (baseOods : Array (GoldilocksExt5 × GoldilocksExt5)) (combRand : GoldilocksExt5)
      (yMask y1 yO0 yO1 y2 : WhirQromY),
      let ch0 := initWhirChallengerMultiWith (whirOracleOfDb D) ctx.p ctx.evalPointArr ctx.targetsArr
      let ch2 := observeTaggedWith (whirOracleOfDb D) (ch0.observeDigest64 root0) .whirSumcheck
        (GoldilocksExt5.pushBytes ByteArray.empty maskTarget)
      cur0 = ⟨proof, 4, proof.size⟩ ∧
      cur0.readFrontDigest64 = some (cur1, root0) ∧
      cur1.readFrontExt5 = some (cur2, maskTarget) ∧
      D (ext5HashKey .whirSumcheck maskTarget) = some yMask ∧
      D (absorb2Key 1 ch0.state root0 (yMask 0)) = some y1 ∧
      D (ext5HashKey .whirOod (baseOods[0]!).2) = some yO0 ∧
      D (ext5HashKey .whirOod (baseOods[1]!).2) = some yO1 ∧
      D (absorb2Key 2 (y1 0) (yO0 0) (yO1 0)) = some y2 ∧
      ChMeta ch6 2 (y2 0) ByteArray.empty ∧
      sampleChallengeExt5With (whirOracleOfDb D) ch2 = some (ch3, zookRho) ∧
      sampleChallengeExt5With (whirOracleOfDb D) ch3 = some (ch4, batchGamma) ∧
      readOodSamplesWith (whirOracleOfDb D) cur2 ch4 ctx.p.oodSamples = some (cur3, ch5, baseOods) ∧
      sampleChallengeExt5With (whirOracleOfDb D) ch5 = some (ch6, combRand) ∧
      GoldilocksExt5.toModel claim0 =
        ((∑ c : Fin ctx.targetsArr.size,
          GoldilocksExt5.toModel ctx.targetsArr[c.val] * (GoldilocksExt5.toModel batchGamma) ^ c.val) +
          GoldilocksExt5.toModel maskTarget * GoldilocksExt5.toModel zookRho) +
        (∑ i : Fin baseOods.size,
          (GoldilocksExt5.toModel combRand) ^ (1 + i.val) *
            GoldilocksExt5.toModel baseOods[i.val].2) ∧
      ∃ (rd0 : WhirInterRoundData (whirOracleOfDb D) ctx.pAct 0 cur3 ch6 claim0 root0
          batchGamma (some zookRho) ctx.rc0.numQueries ctx.pAct.foldingFactor)
        (rd1 : WhirInterRoundData (whirOracleOfDb D) ctx.pAct 1 rd0.c5 rd0.t6 rd0.claimOut rd0.nextRoot
          batchGamma (some zookRho) ctx.rc1.numQueries (ctx.pAct.foldingFactor + ctx.pAct.foldingFactor))
        (rd2 : WhirInterRoundData (whirOracleOfDb D) ctx.pAct 2 rd1.c5 rd1.t6 rd1.claimOut rd1.nextRoot
          batchGamma (some zookRho) ctx.rc2.numQueries
          (ctx.pAct.foldingFactor + ctx.pAct.foldingFactor + ctx.pAct.foldingFactor))
        (rd3 : WhirFinalRoundData (whirOracleOfDb D) ctx.pAct 3 rd2.c5 rd2.t6 rd2.claimOut rd2.nextRoot
          ctx.rc3.numQueries)
        (td : WhirTermData (whirOracleOfDb D) ctx.pAct rd3.c5 rd3.t5 (ctx.evalPointArr.push GoldilocksExt5.zero)
          rd3.claimOut baseOods combRand
          (((rd0.roundAlphas ++ rd1.roundAlphas) ++ rd2.roundAlphas) ++ rd3.roundAlphas)
          ((rd0.gluedAdded ++ rd1.gluedAdded) ++ rd2.gluedAdded) rd3.residual),
        Nonempty (InterRoundKeysInDb D ctx.pAct 0 2 cur3 ch6 claim0 root0 batchGamma (some zookRho)
          ctx.rc0.numQueries ctx.pAct.foldingFactor rd0) ∧
        Nonempty (InterRoundKeysInDb D ctx.pAct 1 8 rd0.c5 rd0.t6 rd0.claimOut rd0.nextRoot batchGamma
          (some zookRho) ctx.rc1.numQueries (ctx.pAct.foldingFactor + ctx.pAct.foldingFactor) rd1) ∧
        Nonempty (InterRoundKeysInDb D ctx.pAct 2 14 rd1.c5 rd1.t6 rd1.claimOut rd1.nextRoot batchGamma
          (some zookRho) ctx.rc2.numQueries
          (ctx.pAct.foldingFactor + ctx.pAct.foldingFactor + ctx.pAct.foldingFactor) rd2) ∧
        Nonempty (FinalRoundKeysInDb D ctx.pAct rd2.c5 rd2.t6 rd2.claimOut rd2.nextRoot ctx.rc3.numQueries rd3) ∧
        Nonempty (TermKeysInDb D ctx.pAct rd3.c5 rd3.t5 (ctx.evalPointArr.push GoldilocksExt5.zero) rd3.claimOut
          baseOods combRand
          (((rd0.roundAlphas ++ rd1.roundAlphas) ++ rd2.roundAlphas) ++ rd3.roundAlphas)
          ((rd0.gluedAdded ++ rd1.gluedAdded) ++ rd2.gluedAdded) rd3.residual td) := by
  obtain ⟨_, _, _, _, _, hsz4, hb0, hb1, hb2, hb3, cur0, cur1, cur2, cur3, ch3, ch4, ch5, ch6,
    claim0, root0, maskTarget, zookRho, batchGamma, baseOods, combRand, hcur0, hroot0, hmask,
    hrho, hgamma, hoods, hcomb, hcl0, hcore⟩ := verifyZkMultiWith_guards_full hacc
  have hinitZ : TwoCursor.init proof = some (.zk, cur0) :=
    (twoCursor_init_zk_iff proof cur0).mpr ⟨hsz4, hb0, hb1, hb2, hb3, hcur0⟩
  delta whirVerComp at hAll
  rw [hinitZ, hmode] at hAll; simp only at hAll
  rw [show (WhirMode.zk != WhirMode.zk) = false from rfl,
    ite_eq_right Bool.false_ne_true, hroot0] at hAll; simp only at hAll
  obtain ⟨hInitAll, hCont1⟩ := allQueriesInDb_bind.mp hAll
  rw [qInitChallenger_allInDb hInitAll] at hCont1
  have hm0 : ChMeta (initWhirChallengerMultiWith (whirOracleOfDb D) ctx.p ctx.evalPointArr ctx.targetsArr)
      0 (initWhirChallengerMultiWith (whirOracleOfDb D) ctx.p ctx.evalPointArr ctx.targetsArr).state
      ByteArray.empty := chInitWith_meta _ _
  obtain ⟨yMask, y1, yO0, yO1, y2, hDMask, hD1, hDO0, hDO1, hD2, hmCh6, hCont5⟩ :=
    qSetupZk_allInDb hNoCol hctx hm0 hmask hrho hgamma hoods hcomb hCont1
  have hpActEq : ctx.pAct = ctx.p.zkExtParams := by unfold WhirQromCtx.pAct; rw [hmode]
  have hcoreAct : verifyWhirCoreWith (whirOracleOfDb D) ctx.pAct cur3 ch6
      (ctx.evalPointArr.push GoldilocksExt5.zero) claim0 root0 batchGamma baseOods combRand
      (some zookRho) = true := by rw [hpActEq]; exact hcore
  have hr0Eq : whirRound0Cols ctx.pAct.numCols (some zookRho) =
      (match ctx.p.mode with | .transparent => ctx.p.numCols | .zk => ctx.p.numCols + 5) := by
    unfold whirRound0Cols; rw [hpActEq, hmode]; rfl
  have hContCore : AllQueriesInDb H D (qWhirCore ctx cur3 ch6
      (match ctx.p.mode with | .transparent => ctx.p.numCols | .zk => ctx.p.numCols + 5)) := by
    rw [hmode]; exact hCont5
  obtain ⟨rd0, rd1, rd2, rd3, td, k0, k1, k2, k3, kt⟩ :=
    qWhirCore_allInDb hNoCol hctx hmCh6 hr0Eq hcoreAct hContCore
  exact ⟨cur0, cur1, cur2, cur3, ch3, ch4, ch5, ch6, claim0, root0, maskTarget, zookRho,
    batchGamma, baseOods, combRand, yMask, y1, yO0, yO1, y2,
    hcur0, hroot0, hmask, hDMask, hD1, hDO0, hDO1, hD2, hmCh6, hrho, hgamma, hoods, hcomb, hcl0,
    rd0, rd1, rd2, rd3, td, k0, k1, k2, k3, kt⟩

/-! ## 6. `runVerifierInQrom` & Unconditional QROM Reduction (Discharging `Nv`!) -/

/-- **Concrete QROM Experiment with `Nv`-Query Reversible Classical WHIR Verifier (`runVerifierInQrom`):**
Runs an arbitrary `Q`-query quantum adversary `(advU, ψ0)` against the standard XOR quantum
random oracle `permOracleV whirOpY`, followed by the `Nv`-query reversible classical verifier
`verUOfComp (fun a => whirVerComp ctx (proofOf a)) whirX0 whirY0 Nv` and finalization
`verFinalOfComp whirX0 Nv` in Zhandry's compressed-oracle representation. -/
noncomputable def runVerifierInQrom {W_aux : Type*} [Fintype W_aux]
    (ctx : WhirQromCtx)
    (proofOf : (WhirQromX × (WhirQromY × W_aux)) → ByteArray)
    {advU : ℕ → QState (WhirQromX × (WhirQromY × W_aux)) → QState (WhirQromX × (WhirQromY × W_aux))}
    (hAdvU : ∀ k, IsUnitary (advU k))
    {ψ0 : QState (WhirQromX × (WhirQromY × W_aux))} (hψ0 : IsUnitState ψ0)
    (Q Nv : ℕ) :
    QState (COState (VerState WhirQromX WhirQromY W_aux Nv) WhirQromX WhirQromY) :=
  liftAdv (verFinalOfComp whirX0 Nv)
    (runAlg (verCOAlg (fun a => whirVerComp ctx (proofOf a)) whirOpY whirX0 whirY0 hAdvU hψ0 Q Nv)
      (Q + Nv))


private theorem stdRun_ver_support_spec {W_aux : Type*} [Fintype W_aux]
    (ctx : WhirQromCtx) (proofOf : (WhirQromX × (WhirQromY × W_aux)) → ByteArray)
    {advU : ℕ → QState (WhirQromX × (WhirQromY × W_aux)) → QState (WhirQromX × (WhirQromY × W_aux))}
    (hAdvU : ∀ k, IsUnitary (advU k)) (ψ0 : QState (WhirQromX × (WhirQromY × W_aux)))
    (Q Nv : ℕ) (s : VerState WhirQromX WhirQromY W_aux Nv) (H : WhirQromX → WhirQromY)
    (hne : liftAdvStd (verFinalOfComp whirX0 Nv)
      (stdRun (combinedSteps Q (fun k => liftAdvStep (Nv := Nv) (advU k))
          (verUOfComp (fun a => whirVerComp ctx (proofOf a)) whirX0 whirY0 Nv))
        (permOracleV whirOpY) (liftAdvInit whirX0 whirY0 Nv ψ0) (Q + Nv)) (s, H) ≠ 0) :
    (∀ k : Fin Nv, verTrX s k =
      nextQueryAt (trYFun whirY0 (verTrY s)) k.val (whirVerComp ctx (proofOf (verSavedAdv s)))) ∧
    (∀ k : Fin Nv, verTrY s k = H ((verTrX s k).getD whirX0)) := by
  let comp := fun a => whirVerComp ctx (proofOf a)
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

/-- **Unconditional QROM Reduction Theorem (`runVerifierInQrom_measProb_le`):**
For ANY `Q`-query quantum adversary `(advU, ψ0)`, ANY verifier query budget `Nv ≥ whirVerifierQueryBound`
with `Q + Nv ≤ 2 ^ 128`, and ANY event `Forge` on `COState (VerState ...) WhirQromX WhirQromY`:
if `AllQueriesInDb H D (whirVerComp ctx (proofOf (verSavedAdv s)))` and `Forge (s, D)` imply
`WhirDbBad ctx D`, then:
`measProb Forge (runVerifierInQrom ctx proofOf hAdvU hψ0 Q Nv) ≤ (63 / 64) * ((Q + Nv) / 2 ^ 128) ^ 2`! -/
theorem runVerifierInQrom_measProb_le {W_aux : Type*} [Fintype W_aux]
    {ctx : WhirQromCtx} (hctx : ctx.OK)
    (proofOf : (WhirQromX × (WhirQromY × W_aux)) → ByteArray)
    {advU : ℕ → QState (WhirQromX × (WhirQromY × W_aux)) → QState (WhirQromX × (WhirQromY × W_aux))}
    (hAdvU : ∀ k, IsUnitary (advU k))
    {ψ0 : QState (WhirQromX × (WhirQromY × W_aux))} (hψ0 : IsUnitState ψ0)
    {Q Nv : ℕ} (hNv : whirVerifierQueryBound ≤ Nv) (hN : Q + Nv ≤ 2 ^ 128)
    (Forge : COState (VerState WhirQromX WhirQromY W_aux Nv) WhirQromX WhirQromY → Prop)
    [DecidablePred Forge]
    (hRed : ∀ (s : VerState WhirQromX WhirQromY W_aux Nv) (D : WhirQromX → Option WhirQromY),
      (∃ H : WhirQromX → WhirQromY,
        AllQueriesInDb H D (whirVerComp ctx (proofOf (verSavedAdv s)))) →
      Forge (s, D) → WhirDbBad ctx D) :
    measProb Forge (runVerifierInQrom ctx proofOf hAdvU hψ0 Q Nv) ≤
      (63 / 64 : ℝ) * (((Q + Nv : ℕ) : ℝ) / (2 : ℝ) ^ 128) ^ 2 := by
  classical
  let comp := fun a => whirVerComp ctx (proofOf a)
  have hAdvExt : ∀ k, IsUnitary (liftAdvStep (Nv := Nv) (advU k)) :=
    fun k => isUnitary_liftAdvStep (hAdvU k)
  have hVerU : ∀ k, IsUnitary (verUOfComp comp whirX0 whirY0 Nv k) :=
    isUnitary_verUOfComp comp whirX0 whirY0 Nv
  have hVerFin : IsUnitary (verFinalOfComp (Y := WhirQromY) (W_aux := W_aux) whirX0 Nv) :=
    isUnitary_verFinalOfComp whirX0 Nv
  have hψ0Ext : IsUnitState (liftAdvInit whirX0 whirY0 Nv ψ0) :=
    isUnitState_liftAdvInit whirX0 whirY0 Nv hψ0
  set coAlg := verCOAlg comp whirOpY whirX0 whirY0 hAdvU hψ0 Q Nv
  set ψ_co := runVerifierInQrom ctx proofOf hAdvU hψ0 Q Nv
  set φ_std : QState (StdState (VerState WhirQromX WhirQromY W_aux Nv) WhirQromX WhirQromY) :=
    liftAdvStd (verFinalOfComp whirX0 Nv)
      (stdRun (combinedSteps Q (fun k => liftAdvStep (Nv := Nv) (advU k))
          (verUOfComp comp whirX0 whirY0 Nv))
        (permOracleV whirOpY) (liftAdvInit whirX0 whirY0 Nv ψ0) (Q + Nv))
  have hdecomp : decompAll ψ_co = embedStd φ_std := by
    dsimp only [ψ_co, runVerifierInQrom, φ_std, coAlg, verCOAlg]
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
    have hsp := (stdRun_ver_support_spec ctx proofOf hAdvU ψ0 Q Nv s H hne).2 k
    unfold verTranscript at hp
    cases htk : verTrX s k with
    | none => simp [htk] at hp
    | some x =>
      simp only [htk, Option.map_some, Option.some.injEq] at hp
      subst hp; rw [htk, Option.getD_some] at hsp; exact hsp.symm
  -- Support lemma: any `(s, D)` in the support of `ψ_co` has some `H` with `φ_std (s, H) ≠ 0`.
  have hSupp : ∀ s D, ψ_co (s, D) ≠ 0 → ∃ H : WhirQromX → WhirQromY, φ_std (s, H) ≠ 0 := by
    intro s D hne
    by_contra hall
    push Not at hall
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
  -- Pointwise split on the support of `ψ_co`: `Forge (s, D) → WhirDbBad ctx D ∨ ErrRec (s, D)`.
  have hUnion : measProb Forge ψ_co ≤
      measProb (fun st => WhirDbBad ctx st.2) ψ_co + measProb ErrRec ψ_co := by
    simp only [measProb, sqNorm, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun ⟨s, D⟩ _ => ?_
    by_cases hF : Forge (s, D)
    · by_cases hz : ψ_co (s, D) = 0
      · simp [proj, hz]
      · by_cases hE : ErrRec (s, D)
        · simp only [proj, hF, hE, ↓reduceIte]
          linarith [sq_nonneg ‖if WhirDbBad ctx D then ψ_co (s, D) else 0‖]
        · obtain ⟨H, hHne⟩ := hSupp s D hz
          obtain ⟨hTrX, hTrY⟩ := stdRun_ver_support_spec ctx proofOf hAdvU ψ0 Q Nv s H hHne
          have hAllIn : AllQueriesInDb H D (whirVerComp ctx (proofOf (verSavedAdv s))) := by
            refine allQueriesInDb_of_verTrace ((queryBound_whirVerComp hctx _).mono hNv)
              (H := H) (D := D) (ans := trYFun whirY0 (verTrY s)) fun k hk x hq => ?_
            let kf : Fin Nv := ⟨k, hk⟩
            have htx : verTrX s kf = some x := (hTrX kf).trans hq
            have hty : verTrY s kf = H x := by
              have h1 := hTrY kf; rw [htx, Option.getD_some] at h1; exact h1
            have hDx : D x = some (H x) := by
              by_contra hneD
              exact hE ⟨trivial, kf, (x, verTrY s kf), by simp [verTranscript, htx], by rwa [hty]⟩
            exact ⟨by simp [trYFun, hk, kf, hty], hDx⟩
          have hBad : WhirDbBad ctx D := hRed s D ⟨H, hAllIn⟩ hF
          simp only [proj, hF, hBad, ↓reduceIte]
          linarith [sq_nonneg ‖if ErrRec (s, D) then ψ_co (s, D) else 0‖]
    · simp only [proj, hF, ↓reduceIte, norm_zero, zero_pow two_ne_zero]
      exact add_nonneg (sq_nonneg _) (sq_nonneg _)
  -- Bound part 1 (`WhirDbBad ctx st.2`): `≤ (31 / 32) * ((Q + Nv) / 2 ^ 128) ^ 2`.
  have hDbBound : measProb (fun st => WhirDbBad ctx st.2) ψ_co ≤
      (31 / 32 : ℝ) * (((Q + Nv : ℕ) : ℝ) / (2 : ℝ) ^ 128) ^ 2 := by
    dsimp only [ψ_co, runVerifierInQrom]
    rw [measProb_db_liftAdv hVerFin (WhirDbBad ctx)]
    exact whir_qrom_db_bound_128_arith hctx (isUnitary_permOracleV whirOpY) coAlg (fun _ => rfl) hN
  -- Bound part 2 (`ErrRec`): `≤ (1 / 64) * ((Q + Nv) / 2 ^ 128) ^ 2`.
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


end Cryptix.CertiWHIR.Qrom

import Cryptix.CertiWHIR.Sumcheck
import Cryptix.CertiWHIR.Wire

/-!
# Executable Transparent `Cryptix.CertiWHIR` Verifier (`v7-whir-128`)

Pure Mathlib-free verifier for transparent multi-column odd-characteristic WHIR
over `Goldilocks` (`p = 2^64 - 2^32 + 1`), `GoldilocksExt5` (`Fp[X]/(X^5 - 3)`),
and `BLAKE2b-512` (`Digest64`, `cap_height = 0`, pruned binary MMCS via
`Cryptix.CertiFRI.P3.prunedMmcs`).

Also exports the shared round-by-round verification core `verifyWhirCore` reused
by `Cryptix.CertiWHIR.VerifyZk` (ZOOK `ePrint 2026/391` + `64 B` leaf salts).
-/

namespace Cryptix.CertiWHIR

open Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.P3.V7

/-- A glued univariate evaluation claim `(foldStart, scalar, point)` owed back
into the terminal weight evaluation:
`scalar * eqEval (univariateToMlPoint point (fullPoint.size - foldStart)) fullPoint[foldStart..]`. -/
structure GluedClaim where
  foldStart : Nat
  scalar : GoldilocksExt5
  point : GoldilocksExt5
  deriving DecidableEq, Repr, Inhabited

/-- Oracle-parameterized initial Fiat-Shamir challenger seed bound to mode header,
WHIR parameters, evaluation point, and claimed column evaluation targets under
`whirTranscriptInit`. -/
def initWhirChallengerMultiWith (H : WhirHashOracle) (p : WhirParams)
    (evalPoint : Array GoldilocksExt5) (targets : Array GoldilocksExt5) : V7Challenger :=
  let bs := p.encodeSeedHeader
  let bs := evalPoint.foldl (fun acc x => GoldilocksExt5.pushBytes acc x) bs
  let bs := targets.foldl (fun acc x => GoldilocksExt5.pushBytes acc x) bs
  let seed := pushDigest64 ByteArray.empty (H.hashBytes .whirTranscriptInit bs)
  chInitWith H seed .whirAbsorb .whirSqueeze

/-- Initial Fiat-Shamir challenger seed bound to mode header, WHIR parameters,
evaluation point, and claimed column evaluation targets under `whirTranscriptInit`. -/
def initWhirChallengerMulti (p : WhirParams) (evalPoint : Array GoldilocksExt5)
    (targets : Array GoldilocksExt5) : V7Challenger :=
  initWhirChallengerMultiWith blake2bWhirOracle p evalPoint targets

/-- Single-claim wrapper for `initWhirChallengerMulti`. -/
def initWhirChallenger (p : WhirParams) (evalPoint : Array GoldilocksExt5)
    (target : GoldilocksExt5) : V7Challenger :=
  initWhirChallengerMulti p evalPoint #[target]

/-- Combine `C` base-field columns of a round-0 leaf with powers of `batchGamma`. -/
def combineBaseColsLeaf (cols : Array (Array Goldilocks)) (batchGamma : GoldilocksExt5)
    (leafLen : Nat) : Option (Array GoldilocksExt5) :=
  if cols.isEmpty then
    none
  else if !(cols.all (fun col => col.size == leafLen)) then
    none
  else
    let gammas := powersExt5 batchGamma cols.size
    some <| Id.run do
      let mut out := Array.mkEmpty leafLen
      for u in [0:leafLen] do
        let mut acc := GoldilocksExt5.zero
        for c in [0:cols.size] do
          let v := GoldilocksExt5.embed cols[c]![u]!
          acc := acc.add (gammas[c]!.mul v)
        out := out.push acc
      return out

/-- Oracle-parameterized query index sampler (`count` leaf indices in `[0, 2^logLeaves)`). -/
def sampleQueryIndicesWith (H : WhirHashOracle) (ch : V7Challenger) (logLeaves count : Nat) :
    Option (V7Challenger × Array Nat) :=
  if logLeaves >= 64 then
    none
  else
    let mask : UInt64 := if logLeaves == 0 then 0 else (1 <<< logLeaves.toUInt64) - 1
    Id.run do
      let mut cur := ch
      let mut out := Array.mkEmpty count
      for _ in [0:count] do
        let (next, w) := chSampleU64With H cur
        cur := next
        out := out.push (w &&& mask).toNat
      return some (cur, out)

/-- Sample `count` leaf indices in `[0, 2^logLeaves)` from `V7Challenger`. -/
def sampleQueryIndices (ch : V7Challenger) (logLeaves count : Nat) :
    Option (V7Challenger × Array Nat) :=
  sampleQueryIndicesWith blake2bWhirOracle ch logLeaves count

/-- Oracle-parameterized OOD sampler: squeezes all `count` univariate challenge points
`z_i ∈ Fp^5` first, then reads and observes all `count` `oodVal_i` values under
`Blake2bDomain.whirOod`. -/
def readOodSamplesWith (H : WhirHashOracle) (cur : TwoCursor) (ch : V7Challenger)
    (count : Nat) :
    Option (TwoCursor × V7Challenger × Array (GoldilocksExt5 × GoldilocksExt5)) := do
  let mut c := cur
  let mut t := ch
  let mut pts := Array.mkEmpty count
  for _ in [0:count] do
    let (t1, oodPt) ← sampleChallengeExt5With H t
    t := t1
    pts := pts.push oodPt
  let mut samples := Array.mkEmpty count
  for i in [0:count] do
    let (c1, oodVal) ← c.readFrontExt5
    t := observeTaggedWith H t .whirOod (GoldilocksExt5.pushBytes ByteArray.empty oodVal)
    c := c1
    samples := samples.push (pts[i]!, oodVal)
  some (c, t, samples)

/-- Read and verify `oodSamples` out-of-domain evaluations from the front cursor. -/
def readOodSamples (cur : TwoCursor) (ch : V7Challenger) (count : Nat) :
    Option (TwoCursor × V7Challenger × Array (GoldilocksExt5 × GoldilocksExt5)) :=
  readOodSamplesWith blake2bWhirOracle cur ch count

/-- Oracle-parameterized degree-2 odd-characteristic sumcheck verifier (`c_1 = claim - 2*c_0 - c_2`),
observing `(c_0, c_2)` under `Blake2bDomain.whirSumcheck`. -/
def runSumcheckRoundsWith (H : WhirHashOracle) (cur : TwoCursor) (ch : V7Challenger)
    (claimInit : GoldilocksExt5) (rounds : Nat) :
    Option (TwoCursor × V7Challenger × GoldilocksExt5 × Array GoldilocksExt5) := do
  let mut c := cur
  let mut t := ch
  let mut claim := claimInit
  let mut alphas := Array.mkEmpty rounds
  for _ in [0:rounds] do
    let (c1, c0) ← c.readFrontExt5
    let (c2, c2Coeff) ← c1.readFrontExt5
    let c1Coeff := sumcheckRecoverC1 claim c0 c2Coeff
    if !(sumcheckCheckDeg2 claim c0 c1Coeff c2Coeff) then
      failure
    let t1 := observeTaggedWith H t .whirSumcheck (encodeSumcheckRound c0 c2Coeff)
    let (t2, α) ← sampleChallengeExt5With H t1
    claim := sumcheckEvalDeg2 c0 c1Coeff c2Coeff α
    c := c2
    t := t2
    alphas := alphas.push α
  some (c, t, claim, alphas)

/-- Run `rounds` degree-2 odd-characteristic sumcheck steps (`c_1 = claim - 2*c_0 - c_2`),
observing `(c_0, c_2)` under `Blake2bDomain.whirSumcheck`. -/
def runSumcheckRounds (cur : TwoCursor) (ch : V7Challenger) (claimInit : GoldilocksExt5)
    (rounds : Nat) :
    Option (TwoCursor × V7Challenger × GoldilocksExt5 × Array GoldilocksExt5) :=
  runSumcheckRoundsWith blake2bWhirOracle cur ch claimInit rounds

/-- Oracle-parameterized round PoW check (`H.hashBytes .whirPow (nonce_le || ch.state)`
with low `qpow` bits of `w0` zero). Skipped when `qpow == 0`. -/
def checkRoundPowWith (H : WhirHashOracle) (cur : TwoCursor) (ch : V7Challenger)
    (qpow : Nat) : Option (TwoCursor × V7Challenger) := do
  if qpow == 0 then
    some (cur, ch)
  else
    let (c1, nonce) ← cur.readFrontBase
    let (t1, d) := powDigestWith H ch nonce
    if !(checkPowDigest qpow d) then
      none
    else
      some (c1, t1.observeDigest64 d)

/-- Optional round PoW check (`whirPow.hashBytes(nonce_le || ch.state)` with low
`qpow` bits of `w0` zero). Skipped when `qpow == 0`. -/
def checkRoundPow (cur : TwoCursor) (ch : V7Challenger) (qpow : Nat) :
    Option (TwoCursor × V7Challenger) :=
  checkRoundPowWith blake2bWhirOracle cur ch qpow

/-- Evaluate the accumulated weight polynomial at the full terminal point
`fullPoint` (`fullPoint.size == p.logNumRows`), using a caller-supplied base
weight function `baseWeight` (e.g., `eq(evalPoint, fullPoint) + ∑ combRand^(i+1) * univariateWeightEval ood0_i fullPoint`). -/
def evalGluedWeight (fullPoint : Array GoldilocksExt5) (glued : Array GluedClaim)
    (baseWeight : GoldilocksExt5) : Option GoldilocksExt5 := do
  let mut acc := baseWeight
  for g in glued do
    if g.foldStart > fullPoint.size then
      failure
    let suffix := fullPoint.extract g.foldStart fullPoint.size
    let wv := univariateWeightEval g.point suffix
    acc := acc.add (g.scalar.mul wv)
  some acc

/-- Oracle-parameterized core round-by-round WHIR verifier shared by transparent
(`Verify`) and ZOOK hiding (`VerifyZk`) modes.

In ZK mode (`zookRhoOpt = some zookRho`), `p` is the MSB-blinded parameter set
`pOrig.zkExtParams` (`logNumRows + 1`, `logFinalPolyLen + 1`), `evalPoint` is
`evalPointOrig.push 0` (fixing the MSB variable to `0`), and the single round-0
Merkle tree `root0` commits `p.numCols + 5` MSB-blinded base-field columns (the
last 5 base columns encode one uniform `GoldilocksExt5` masking polynomial `g`)
with `64 B` leaf salts under `Blake2bDomain.whirZkLeaf`. -/
def verifyWhirCoreWith (H : WhirHashOracle) (p : WhirParams) (curInit : TwoCursor)
    (chInit : V7Challenger) (evalPoint : Array GoldilocksExt5)
    (claimInit : GoldilocksExt5) (root0 : Digest64) (batchGamma : GoldilocksExt5)
    (baseOodSamples : Array (GoldilocksExt5 × GoldilocksExt5))
    (combRand : GoldilocksExt5)
    (zookRhoOpt : Option GoldilocksExt5) : Bool :=
  let run : Option Unit := do
    let k := p.foldingFactor
    let leafLen := 2 ^ k
    let leafDom := p.mode.leafDomain
    let saltBytes := p.zkSaltBytes
    let mut cur := curInit
    let mut ch := chInit
    let mut claim := claimInit
    let mut currentRoot := root0
    let mut allFolds : Array GoldilocksExt5 := #[]
    let mut glued : Array GluedClaim := #[]
    let mut residual : Array GoldilocksExt5 := #[]
    for r in [0:p.numRounds] do
      let qCount ← p.queries[r]?
      let logDom := p.roundDomain r
      let logLeaves := p.roundLeaves r
      -- 1. `k` degree-2 odd-char sumcheck rounds
      let (c1, t1, claim1, roundAlphas) ← runSumcheckRoundsWith H cur ch claim k
      cur := c1
      ch := t1
      claim := claim1
      allFolds := allFolds ++ roundAlphas
      let isFinal := r + 1 == p.numRounds
      -- 2. Next commitment + OOD samples, or final residual polynomial
      let mut nextRoot : Digest64 := currentRoot
      let mut nextOod : Array (GoldilocksExt5 × GoldilocksExt5) := #[]
      if isFinal then
        let resLen := 2 ^ p.logFinalPolyLen
        let mut resVals := Array.mkEmpty resLen
        let mut resBytes := ByteArray.empty
        for _ in [0:resLen] do
          let (c2, coeff) ← cur.readFrontExt5
          cur := c2
          resVals := resVals.push coeff
          resBytes := GoldilocksExt5.pushBytes resBytes coeff
        ch := observeTaggedWith H ch .whirSumcheck resBytes
        residual := resVals
      else
        let (c2, nr) ← cur.readFrontDigest64
        let t2 := ch.observeDigest64 nr
        let (c3, t3, oods) ← readOodSamplesWith H c2 t2 p.oodSamples
        cur := c3
        ch := t3
        nextRoot := nr
        nextOod := oods
      -- 3. Proof-of-work grinding + query index sampling
      let (c4, t4) ← checkRoundPowWith H cur ch p.queryPowBits
      let (t5, queries) ← sampleQueryIndicesWith H t4 logLeaves qCount
      cur := c4
      ch := t5
      -- 4. Pruned binary Merkle opening from back cursor (`Cryptix.CertiFRI.P3.prunedMmcs`).
      -- In ZK mode, round 0 commits `p.numCols + 5` MSB-blinded base columns in ONE
      -- combined tree (the last 5 columns encode the single `GoldilocksExt5` masking poly).
      let r0Cols := match zookRhoOpt with | some _ => p.numCols + 5 | none => p.numCols
      let payloadBytes := if r == 0 then r0Cols * leafLen * 8 else leafLen * 40
      let (c5, payloads) ←
        readAndVerifyPrunedOpeningWith H cur currentRoot logLeaves queries payloadBytes
          saltBytes leafDom
      cur := c5
      -- 5. Fold each opened coset leaf (odd-char) and check/glue shift claims
      let mut foldedQueries : Array (GoldilocksExt5 × GoldilocksExt5) := Array.mkEmpty queries.size
      for i in [0:queries.size] do
        let qIdx := queries[i]!
        let payload := payloads[i]!
        let combinedVals ←
          if r == 0 then
            let cols ← decodeBaseColsLeaf payload r0Cols leafLen
            let witnessCols := cols.extract 0 p.numCols
            let baseComb ← combineBaseColsLeaf witnessCols batchGamma leafLen
            match zookRhoOpt with
            | some zookRho =>
              let mut out := Array.mkEmpty leafLen
              for u in [0:leafLen] do
                let maskVal : GoldilocksExt5 :=
                  ⟨cols[p.numCols]![u]!, cols[p.numCols + 1]![u]!, cols[p.numCols + 2]![u]!,
                   cols[p.numCols + 3]![u]!, cols[p.numCols + 4]![u]!⟩
                out := out.push (baseComb[u]!.add (zookRho.mul maskVal))
              some out
            | none => some baseComb
          else
            decodeExt5Leaf payload leafLen
        let xLeaf ← cosetLeafPoint logDom logLeaves qIdx
        let (foldedVal, foldedPtBase) ← foldCosetLeaf combinedVals xLeaf roundAlphas
        let foldedPt := GoldilocksExt5.embed foldedPtBase
        foldedQueries := foldedQueries.push (foldedPt, foldedVal)
      if isFinal then
        for (foldedPt, foldedVal) in foldedQueries do
          if foldedVal != evalUnivariateHorner residual foldedPt then
            failure
      else
        let (t6, shiftRand) ← sampleChallengeExt5With H ch
        ch := t6
        let totalClaims := nextOod.size + foldedQueries.size
        let shiftPows := powersExt5 shiftRand (totalClaims + 1)
        let foldStart := allFolds.size
        for i in [0:nextOod.size] do
          let (oodPt, oodVal) := nextOod[i]!
          let sc := shiftPows[1 + i]!
          claim := claim.add (sc.mul oodVal)
          glued := glued.push { foldStart := foldStart, scalar := sc, point := oodPt }
        for j in [0:foldedQueries.size] do
          let (pt, fv) := foldedQueries[j]!
          let sc := shiftPows[1 + nextOod.size + j]!
          claim := claim.add (sc.mul fv)
          glued := glued.push { foldStart := foldStart, scalar := sc, point := pt }
        currentRoot := nextRoot
    -- 6. Terminal `fln` sumcheck rounds
    let (cFin, _tFin, claimFin, tail) ← runSumcheckRoundsWith H cur ch claim p.logFinalPolyLen
    if !cFin.finish then
      failure
    let fullPoint := allFolds ++ tail
    if fullPoint.size != evalPoint.size then
      failure
    -- Base weight: `eq(evalPoint, fullPoint) + ∑_i combRand^(i+1) * univariateWeightEval ood0_i fullPoint`
    let mut baseW ← eqEval evalPoint fullPoint
    let combPows := powersExt5 combRand (baseOodSamples.size + 1)
    for i in [0:baseOodSamples.size] do
      let (oodPt, _) := baseOodSamples[i]!
      let wOod := univariateWeightEval oodPt fullPoint
      baseW := baseW.add (combPows[1 + i]!.mul wOod)
    let termW ← evalGluedWeight fullPoint glued baseW
    let resEval ← mleEval residual tail
    if claimFin != termW.mul resEval then
      failure
    some ()
  run.isSome

/-- Core round-by-round WHIR verifier instantiated with concrete `BLAKE2b-512`. -/
def verifyWhirCore (p : WhirParams) (curInit : TwoCursor) (chInit : V7Challenger)
    (evalPoint : Array GoldilocksExt5) (claimInit : GoldilocksExt5)
    (root0 : Digest64) (batchGamma : GoldilocksExt5)
    (baseOodSamples : Array (GoldilocksExt5 × GoldilocksExt5))
    (combRand : GoldilocksExt5)
    (zookRhoOpt : Option GoldilocksExt5) : Bool :=
  verifyWhirCoreWith blake2bWhirOracle p curInit chInit evalPoint claimInit root0 batchGamma
    baseOodSamples combRand zookRhoOpt

/-- Oracle-parameterized transparent multi-column `v7-whir-128` verifier
(`[0xF9, 0x04, 0x00, 0x06]`) against `(p, evalPoint, targets)`. -/
def verifyTransparentMultiWith (H : WhirHashOracle) (p : WhirParams)
    (evalPoint : Array GoldilocksExt5) (targets : Array GoldilocksExt5)
    (proof : ByteArray) : Bool :=
  let run : Option Unit := do
    if p.mode != .transparent || !p.shapeValid ||
        evalPoint.size != p.logNumRows || targets.size != p.numCols then
      failure
    let (mode, cur0) ← TwoCursor.init proof
    if mode != .transparent then
      failure
    let ch0 := initWhirChallengerMultiWith H p evalPoint targets
    let (cur1, root0) ← cur0.readFrontDigest64
    let ch1 := ch0.observeDigest64 root0
    let (ch2, batchGamma) ← sampleChallengeExt5With H ch1
    let gammas := powersExt5 batchGamma targets.size
    let mut batchedTarget := GoldilocksExt5.zero
    for c in [0:targets.size] do
      batchedTarget := batchedTarget.add (gammas[c]!.mul targets[c]!)
    let (cur2, ch3, baseOods) ← readOodSamplesWith H cur1 ch2 p.oodSamples
    let (ch4, combRand) ← sampleChallengeExt5With H ch3
    let combPows := powersExt5 combRand (baseOods.size + 1)
    let mut claim0 := batchedTarget
    for i in [0:baseOods.size] do
      claim0 := claim0.add (combPows[1 + i]!.mul baseOods[i]!.2)
    if !(verifyWhirCoreWith H p cur2 ch4 evalPoint claim0 root0 batchGamma baseOods combRand
          none) then
      failure
    some ()
  run.isSome

/-- Verify a transparent multi-column `v7-whir-128` proof
(`[0xF9, 0x04, 0x00, 0x06]`) against `(p, evalPoint, targets)` where
`targets.size == p.numCols` holds `f̃_c(evalPoint)` for each column `c`. -/
def verifyTransparentMulti (p : WhirParams) (evalPoint : Array GoldilocksExt5)
    (targets : Array GoldilocksExt5) (proof : ByteArray) : Bool :=
  verifyTransparentMultiWith blake2bWhirOracle p evalPoint targets proof

/-- Verify a transparent single-column `v7-whir-128` proof
(`[0xF9, 0x04, 0x00, 0x06]`) against `(p, evalPoint, target)`. -/
def verifyTransparent (p : WhirParams) (evalPoint : Array GoldilocksExt5)
    (target : GoldilocksExt5) (proof : ByteArray) : Bool :=
  verifyTransparentMulti p evalPoint #[target] proof

end Cryptix.CertiWHIR

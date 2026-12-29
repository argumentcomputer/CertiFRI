import Cryptix.CertiWHIR.Verify

/-!
# Executable Hiding `Cryptix.CertiWHIR` Verifier (`v7-whir-128-zk`, ZOOK `ePrint 2026/391`)

Extends `Cryptix.CertiWHIR.verifyWhirCore` with zero-knowledge protections for
`v7-whir-128-zk` (`[0xF9, 0x05, 0x00, 0x06]`):

1. **Exact `Ix 0.6.0` ZK framing:** rejects any header prefix other than
   `[0xF9, 0x05, 0x00, 0x06]` and requires `p.mode == .zk` with `p.zkSaltBytes == 64`
   and `p.shapeValid == true` (which enforces `q_0 * 2^k ≤ 2^m` and active domain `≤ 32`).
2. **Unconditional MSB Blinding (`P_ext(X) = P_col(X) + X^N P_rnd(X)`):**
   Every witness column `P_col` (degree `< N = 2^m`) is committed as an MSB-blinded
   polynomial of degree `< 2 * N = 2^(m+1)` via `pExt := p.zkExtParams` (`logNumRows + 1`,
   `logFinalPolyLen + 1`) and evaluated at `extPoint := evalPoint.push 0` (fixing the MSB
   variable `b_m = 0` so `P̃_ext(evalPoint, 0) = P̃_col(evalPoint)`). Because `x^N ≠ 0`
   on the Round-0 coset and `q_0 * 2^k ≤ N`, ALL Round-0 coset evaluations (including
   antipodal pairs `(x, -x)`) are jointly uniformly random with exact `tvDist = 0`!
3. **Single combined Round-0 tree + ZOOK (`ePrint 2026/391`) strict Fiat-Shamir order:**
   - Reads `root_0 : Digest64`, committing `C` MSB-blinded witness base columns plus `5`
     extra base columns encoding one uniform `GoldilocksExt5` masking polynomial `g_ext`
     (with `64 B` leaf salts under `Blake2bDomain.whirZkLeaf`).
   - Reads AND absorbs `maskTarget : GoldilocksExt5` (`g̃_ext(evalPoint, 0)`) under
     `Blake2bDomain.whirSumcheck` **STRICTLY BEFORE** squeezing `zookRho` (`ρ`) and
     `batchGamma` (`γ`), eliminating the `g = 0` adaptive `maskTarget` forgery!
   - Forms the blinded sumcheck claim `blindedTarget = (∑ γ^c f̃_c(evalPoint)) + ρ · maskTarget`
     and opens the virtual masked polynomial `h_ext = (∑ γ^c P_{c,ext}) + ρ · g_ext`
     at `extPoint = evalPoint ++ [0]` through `verifyWhirCoreWith`.
4. **64-byte leaf-salt Merkle verification:** every pruned Merkle opening across
   all rounds hashes `payload || salt_64B` under `Blake2bDomain.whirZkLeaf` and
   compresses pairs under `Blake2bDomain.whirNode`.
-/

namespace Cryptix.CertiWHIR

open Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.P3.V7

/-- Oracle-parameterized hiding multi-column `v7-whir-128-zk` verifier
(`[0xF9, 0x05, 0x00, 0x06]`) against `(p, evalPoint, targets)` using MSB blinding
(`p.zkExtParams`, `evalPoint.push 0`), strict ZOOK Fiat-Shamir order (`maskTarget`
absorbed BEFORE `zookRho` and `batchGamma`), single combined Round-0 tree, and
`64 B` leaf salts. Fails closed on any error or trailing byte. -/
def verifyZkMultiWith (H : WhirHashOracle) (p : WhirParams)
    (evalPoint : Array GoldilocksExt5) (targets : Array GoldilocksExt5)
    (proof : ByteArray) : Bool :=
  let run : Option Unit := do
    if p.mode != .zk || p.zkSaltBytes != 64 || !p.shapeValid ||
        evalPoint.size != p.logNumRows || targets.size != p.numCols then
      failure
    let (mode, cur0) ← TwoCursor.init proof
    if mode != .zk then
      failure
    let ch0 := initWhirChallengerMultiWith H p evalPoint targets
    -- Combined MSB-blinded witness + masking polynomial commitment `root_0` (`C + 5` cols)
    let (cur1, root0) ← cur0.readFrontDigest64
    let ch1 := ch0.observeDigest64 root0
    -- STRICT ZOOK FIAT-SHAMIR ORDER (P0-1.1): read AND observe `maskTarget` (`g̃(z, 0)`)
    -- BEFORE squeezing `zookRho` (`ρ`) and `batchGamma` (`γ`)!
    let (cur2, maskTarget) ← cur1.readFrontExt5
    let ch2 := observeTaggedWith H ch1 .whirSumcheck
      (GoldilocksExt5.pushBytes ByteArray.empty maskTarget)
    let (ch3, zookRho) ← sampleChallengeExt5With H ch2
    let (ch4, batchGamma) ← sampleChallengeExt5With H ch3
    let gammas := powersExt5 batchGamma targets.size
    let mut batchedTarget := GoldilocksExt5.zero
    for c in [0:targets.size] do
      batchedTarget := batchedTarget.add (gammas[c]!.mul targets[c]!)
    let blindedTarget := batchedTarget.add (zookRho.mul maskTarget)
    -- Round-0 OOD samples of `h_ext = (∑ γ^c P_{c,ext}) + ρ · g_ext`
    let (cur3, ch5, baseOods) ← readOodSamplesWith H cur2 ch4 p.oodSamples
    let (ch6, combRand) ← sampleChallengeExt5With H ch5
    let combPows := powersExt5 combRand (baseOods.size + 1)
    let mut claim0 := blindedTarget
    for i in [0:baseOods.size] do
      claim0 := claim0.add (combPows[1 + i]!.mul baseOods[i]!.2)
    -- UNCONDITIONAL MSB BLINDING (P0-1.2): open on `p.zkExtParams` (`m + 1`, `fln + 1`)
    -- at `extPoint = evalPoint ++ [0]` so Round-0 leaves NEVER reveal unblinded witness values.
    let pExt := p.zkExtParams
    let extPoint := evalPoint.push GoldilocksExt5.zero
    if !(verifyWhirCoreWith H pExt cur3 ch6 extPoint claim0 root0 batchGamma baseOods combRand
          (some zookRho)) then
      failure
    some ()
  run.isSome

/-- Verify a hiding multi-column `v7-whir-128-zk` proof
(`[0xF9, 0x05, 0x00, 0x06]`) against `(p, evalPoint, targets)` using MSB blinding,
strict ZOOK Fiat-Shamir order, a single combined Round-0 salted Merkle tree, and
`64 B` leaf salts. Fails closed on any error or trailing byte. -/
def verifyZkMulti (p : WhirParams) (evalPoint : Array GoldilocksExt5)
    (targets : Array GoldilocksExt5) (proof : ByteArray) : Bool :=
  verifyZkMultiWith blake2bWhirOracle p evalPoint targets proof

/-- Verify a hiding single-column `v7-whir-128-zk` proof
(`[0xF9, 0x05, 0x00, 0x06]`) against `(p, evalPoint, target)`. -/
def verifyZk (p : WhirParams) (evalPoint : Array GoldilocksExt5)
    (target : GoldilocksExt5) (proof : ByteArray) : Bool :=
  verifyZkMulti p evalPoint #[target] proof

/-- Oracle-parameterized mode-dispatching verifier for multi-column `v7-whir-128`
(`0x04`) and `v7-whir-128-zk` (`0x05`) proofs under `Ix 0.6.0` (`[0x00, 0x06]`). -/
def verifyMultiWith (H : WhirHashOracle) (p : WhirParams)
    (evalPoint : Array GoldilocksExt5) (targets : Array GoldilocksExt5)
    (proof : ByteArray) : Bool :=
  match p.mode with
  | .transparent => verifyTransparentMultiWith H p evalPoint targets proof
  | .zk => verifyZkMultiWith H p evalPoint targets proof

/-- Unified mode-dispatching verifier for multi-column `v7-whir-128` (`0x04`)
and `v7-whir-128-zk` (`0x05`) proofs under `Ix 0.6.0` (`[0x00, 0x06]`). -/
def verifyMulti (p : WhirParams) (evalPoint : Array GoldilocksExt5)
    (targets : Array GoldilocksExt5) (proof : ByteArray) : Bool :=
  verifyMultiWith blake2bWhirOracle p evalPoint targets proof

/-- Unified mode-dispatching verifier for single-column `v7-whir-128` (`0x04`)
and `v7-whir-128-zk` (`0x05`) proofs under `Ix 0.6.0` (`[0x00, 0x06]`). -/
def verify (p : WhirParams) (evalPoint : Array GoldilocksExt5)
    (target : GoldilocksExt5) (proof : ByteArray) : Bool :=
  verifyMulti p evalPoint #[target] proof

/-! ## `ExtraMaskOpening` & `verifyWhirZkWithWeight` (`zook.rs::verify_whir_zk_with_weight`)

Supports opening an arbitrary MSB-half sparse linear functional `W` (supported exclusively on
`b_m = 1`, indices `N .. N + msbWeights.len()`) against `(rDots[0..C], maskEval)` inside the
single combined Round-0 salted Merkle tree `root_0`, authenticating ALL Hop-4 ZK-GKR, outer
AIR, and shift-batching ZOOK mask equations with zero extra columns and zero extra Merkle trees.
When `extraMask = none`, reduces identically to `verifyZkMultiWith`. -/

/-- Extra MSB-half sparse linear-functional opening bundled into WHIR-ZK
(matches `whir-prover/src/zook.rs::ExtraMaskOpening` field-for-field). -/
structure ExtraMaskOpening where
  msbCoord   : GoldilocksExt5
  msbWeights : Array GoldilocksExt5
  rDots      : Array GoldilocksExt5
  maskEval   : GoldilocksExt5
  deriving DecidableEq, Repr, Inhabited

/-- Build the `2^point.size` LSB-first equality table `eq(point, ·)`. -/
def buildEqTable (point : Array GoldilocksExt5) : Array GoldilocksExt5 :=
  Id.run do
    let mut out := #[GoldilocksExt5.one]
    for r in point do
      let omr := GoldilocksExt5.one.sub r
      let mut lo := Array.mkEmpty out.size
      let mut hi := Array.mkEmpty out.size
      for v in out do
        lo := lo.push (v.mul omr)
        hi := hi.push (v.mul r)
      out := lo ++ hi
    return out

/-- Smallest `sBits` such that `2 ^ sBits >= len` (`len > 0`). -/
def ceilLog2 (len : Nat) : Nat :=
  let rec go (bits pow : Nat) : Nat → Nat
    | 0 => bits
    | fuel + 1 => if pow >= len then bits else go (bits + 1) (2 * pow) fuel
  go 0 1 64

/-- Evaluate the multilinear extension of an MSB-half sparse weight vector `msbWeights`
(supported on `N + off ↦ msbWeights[off]`) at `fullPoint` (`fullPoint.size == m + 1`),
matching `zook.rs::eval_msb_sparse_weight` bit-for-bit. -/
def evalMsbSparseWeight (msbWeights fullPoint : Array GoldilocksExt5) :
    Option GoldilocksExt5 := do
  if fullPoint.size == 0 then failure
  let m := fullPoint.size - 1
  if msbWeights.size > 2 ^ m then failure
  if msbWeights.isEmpty then
    return GoldilocksExt5.zero
  let sBits := ceilLog2 msbWeights.size
  if sBits > m then failure
  let eqLo := buildEqTable (fullPoint.extract 0 sBits)
  let mut hiFactor := fullPoint[m]!
  for i in [sBits:m] do
    hiFactor := hiFactor.mul (GoldilocksExt5.one.sub fullPoint[i]!)
  let mut acc := GoldilocksExt5.zero
  for off in [0:msbWeights.size] do
    acc := acc.add (msbWeights[off]!.mul eqLo[off]!)
  some (hiFactor.mul acc)

/-- Oracle-parameterized hiding WHIR-ZK verifier supporting `Option ExtraMaskOpening`,
matching `zook.rs::verify_whir_zk_with_weight` bit-for-bit (and reducing identically to
`verifyZkMultiWith` when `extraMask = none`). Returns `some (root0, maskTarget)` on accept. -/
def verifyWhirZkWithWeightWith (H : WhirHashOracle) (p : WhirParams)
    (evalPoint targets : Array GoldilocksExt5) (extraMask : Option ExtraMaskOpening)
    (proof : ByteArray) : Option (Digest64 × GoldilocksExt5) := do
  if p.mode != .zk || p.zkSaltBytes != 64 || !p.shapeValid ||
      evalPoint.size != p.logNumRows || targets.size != p.numCols then
    failure
  let (mode, cur0) ← TwoCursor.init proof
  if mode != .zk then failure
  let ch0 := initWhirChallengerMultiWith H p evalPoint targets
  let (cur1, root0) ← cur0.readFrontDigest64
  let ch1 := ch0.observeDigest64 root0
  -- STRICT ZOOK FIAT-SHAMIR ORDER: read & observe `maskTarget` BEFORE squeezing `zookRho`/`batchGamma`
  let (cur2, maskTarget) ← cur1.readFrontExt5
  let mut ch := observeTaggedWith H ch1 .whirSumcheck
    (GoldilocksExt5.pushBytes ByteArray.empty maskTarget)
  let msbCoord ← match extraMask with
    | none => some GoldilocksExt5.zero
    | some em =>
      if em.rDots.size != p.numCols || em.msbWeights.size > 2 ^ p.logNumRows then
        none
      else
        ch := observeTaggedWith H ch .whirSumcheck
          (GoldilocksExt5.pushBytes ByteArray.empty em.msbCoord)
        let rDotsBytes := em.rDots.foldl (fun acc x => GoldilocksExt5.pushBytes acc x) ByteArray.empty
        ch := observeTaggedWith H ch .whirSumcheck rDotsBytes
        ch := observeTaggedWith H ch .whirSumcheck
          (GoldilocksExt5.pushBytes ByteArray.empty em.maskEval)
        some em.msbCoord
  let (ch3, zookRho) ← sampleChallengeExt5With H ch
  let (ch4, batchGamma) ← sampleChallengeExt5With H ch3
  let (ch5, betaMask) ← match extraMask with
    | none => some (ch4, GoldilocksExt5.zero)
    | some _ => sampleChallengeExt5With H ch4
  let gammas := powersExt5 batchGamma targets.size
  let mut claim := zookRho.mul maskTarget
  for c in [0:targets.size] do
    claim := claim.add (gammas[c]!.mul targets[c]!)
  match extraMask with
  | none => pure ()
  | some em =>
    let mut extraClaim := zookRho.mul em.maskEval
    for c in [0:em.rDots.size] do
      extraClaim := extraClaim.add (gammas[c]!.mul em.rDots[c]!)
    claim := claim.add (betaMask.mul extraClaim)
  let pExt := p.zkExtParams
  let extPoint := evalPoint.push msbCoord
  let (cur3, ch6, baseOods) ← readOodSamplesWith H cur2 ch5 pExt.oodSamples
  let (ch7, combRand) ← sampleChallengeExt5With H ch6
  let combPows := powersExt5 combRand (baseOods.size + 1)
  for i in [0:baseOods.size] do
    claim := claim.add (combPows[1 + i]!.mul baseOods[i]!.2)
  let k := pExt.foldingFactor
  let leafLen := 2 ^ k
  let leafDom := pExt.mode.leafDomain
  let saltBytes := pExt.zkSaltBytes
  let mut cur := cur3
  let mut t := ch7
  let mut currentRoot := root0
  let mut allFolds : Array GoldilocksExt5 := #[]
  let mut glued : Array GluedClaim := #[]
  let mut residual : Array GoldilocksExt5 := #[]
  for r in [0:pExt.numRounds] do
    let qCount ← pExt.queries[r]?
    let logDom := pExt.roundDomain r
    let logLeaves := pExt.roundLeaves r
    let (c1, t1, claim1, roundAlphas) ← runSumcheckRoundsWith H cur t claim k
    cur := c1
    t := t1
    claim := claim1
    allFolds := allFolds ++ roundAlphas
    let isFinal := r + 1 == pExt.numRounds
    let mut nextRoot : Digest64 := currentRoot
    let mut nextOod : Array (GoldilocksExt5 × GoldilocksExt5) := #[]
    if isFinal then
      let resLen := 2 ^ pExt.logFinalPolyLen
      let mut resVals := Array.mkEmpty resLen
      let mut resBytes := ByteArray.empty
      for _ in [0:resLen] do
        let (c2, coeff) ← cur.readFrontExt5
        cur := c2
        resVals := resVals.push coeff
        resBytes := GoldilocksExt5.pushBytes resBytes coeff
      t := observeTaggedWith H t .whirSumcheck resBytes
      residual := resVals
    else
      let (c2, nr) ← cur.readFrontDigest64
      let t2 := t.observeDigest64 nr
      let (c3, t3, oods) ← readOodSamplesWith H c2 t2 pExt.oodSamples
      cur := c3
      t := t3
      nextRoot := nr
      nextOod := oods
    let (c4, t4) ← checkRoundPowWith H cur t pExt.queryPowBits
    let (t5, queries) ← sampleQueryIndicesWith H t4 logLeaves qCount
    cur := c4
    t := t5
    let r0Cols := pExt.numCols + 5
    let payloadBytes := if r == 0 then r0Cols * leafLen * 8 else leafLen * 40
    let (c5, payloads) ←
      readAndVerifyPrunedOpeningWith H cur currentRoot logLeaves queries payloadBytes
        saltBytes leafDom
    cur := c5
    let mut foldedQueries : Array (GoldilocksExt5 × GoldilocksExt5) := Array.mkEmpty queries.size
    for i in [0:queries.size] do
      let qIdx := queries[i]!
      let payload := payloads[i]!
      let combinedVals ←
        if r == 0 then
          let cols ← decodeBaseColsLeaf payload r0Cols leafLen
          let witnessCols := cols.extract 0 pExt.numCols
          let baseComb ← combineBaseColsLeaf witnessCols batchGamma leafLen
          let mut out := Array.mkEmpty leafLen
          for u in [0:leafLen] do
            let maskVal : GoldilocksExt5 :=
              ⟨cols[pExt.numCols]![u]!, cols[pExt.numCols + 1]![u]!,
               cols[pExt.numCols + 2]![u]!, cols[pExt.numCols + 3]![u]!,
               cols[pExt.numCols + 4]![u]!⟩
            out := out.push (baseComb[u]!.add (zookRho.mul maskVal))
          some out
        else
          decodeExt5Leaf payload leafLen
      let xLeaf ← cosetLeafPoint logDom logLeaves qIdx
      let (foldedVal, foldedPtBase) ← foldCosetLeaf combinedVals xLeaf roundAlphas
      foldedQueries := foldedQueries.push (GoldilocksExt5.embed foldedPtBase, foldedVal)
    if isFinal then
      for (foldedPt, foldedVal) in foldedQueries do
        if foldedVal != evalUnivariateHorner residual foldedPt then
          failure
    else
      let (t6, shiftRand) ← sampleChallengeExt5With H t
      t := t6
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
  let (cFin, _tFin, claimFin, tail) ← runSumcheckRoundsWith H cur t claim pExt.logFinalPolyLen
  if !cFin.finish then failure
  let fullPoint := allFolds ++ tail
  if fullPoint.size != extPoint.size then failure
  let mut baseW ← eqEval extPoint fullPoint
  match extraMask with
  | none => pure ()
  | some em =>
    let sparseW ← evalMsbSparseWeight em.msbWeights fullPoint
    baseW := baseW.add (betaMask.mul sparseW)
  for i in [0:baseOods.size] do
    let (oodPt, _) := baseOods[i]!
    let wOod := univariateWeightEval oodPt fullPoint
    baseW := baseW.add (combPows[1 + i]!.mul wOod)
  let termW ← evalGluedWeight fullPoint glued baseW
  let resEval ← mleEval residual tail
  if claimFin != termW.mul resEval then failure
  some (root0, maskTarget)

/-- Concrete `BLAKE2b-512` hiding WHIR-ZK verifier with optional `ExtraMaskOpening`,
matching `zook.rs::verify_whir_zk_with_weight` bit-for-bit. -/
def verifyWhirZkWithWeight (p : WhirParams)
    (evalPoint targets : Array GoldilocksExt5) (extraMask : Option ExtraMaskOpening)
    (proof : ByteArray) : Option (Digest64 × GoldilocksExt5) :=
  verifyWhirZkWithWeightWith blake2bWhirOracle p evalPoint targets extraMask proof

/-- Boolean wrapper around `verifyWhirZkWithWeightWith`. -/
def verifyZkMultiWithWeightWith (H : WhirHashOracle) (p : WhirParams)
    (evalPoint targets : Array GoldilocksExt5) (extraMask : Option ExtraMaskOpening)
    (proof : ByteArray) : Bool :=
  (verifyWhirZkWithWeightWith H p evalPoint targets extraMask proof).isSome

/-- Concrete `BLAKE2b-512` Boolean wrapper around `verifyWhirZkWithWeight`. -/
def verifyZkMultiWithWeight (p : WhirParams)
    (evalPoint targets : Array GoldilocksExt5) (extraMask : Option ExtraMaskOpening)
    (proof : ByteArray) : Bool :=
  verifyZkMultiWithWeightWith blake2bWhirOracle p evalPoint targets extraMask proof

end Cryptix.CertiWHIR

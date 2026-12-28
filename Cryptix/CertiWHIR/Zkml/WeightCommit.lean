import Cryptix.CertiWHIR.Verify
import Cryptix.B2M16
import Cryptix.CertiBlake2b.P3Bridge

/-!
# Executable Pure-Lean Verifier for Offline Non-Depleting `CertiWHIR` Weight Commitments

Mathlib-free executable verifier (`Cryptix.CertiWHIR.Zkml.WeightCommit`) matching
Rust `zkml-whir/src/weight_commit.rs` and `zkml-whir/src/b2m16.rs` **bit-for-bit**:

1. **Open-Weight Direct MLE Opening (`[0xF9, 0x06, 0x00, 0x06]`):**
   Verifies direct multi-column or single-column MLE openings against a fixed offline
   `64 B` MSB-blinded salted `CertiWHIR` commitment root `C_W`, delegating directly to
   the formally verified `Cryptix.CertiWHIR.verifyWhirCoreWith` core.
2. **Private-Weight Blinded `ZOOK` Evaluation Opening (`[0xF9, 0x07, 0x00, 0x06]`):**
   Verifies 2-tree Round-0 salted openings combining fixed offline `C_W` with a fresh
   per-query 5-column CSPRNG masking oracle `C_M` (`u = (∑ γ^c W̃_c(z)) + ρ · M̃(z)`),
   never revealing raw `W̃_c(z)` in the clear (preventing linear-algebra recovery of `W`
   across ∞ queries).
3. **`B2M16 ↔ CertiWHIR` Offline Binding Certificate (`[0xF9, 0x0C, 0x00, 0x06]`):**
   Verifies binding between a canonical 64-byte-aligned `TensorBlobV1` (`[0xE9, 0x14, 0x00, 0x06]`)
   `B2M16` digest and `C_W`, including exact `INT8` & finite OCP `FP8 E4M3FN` (rejecting
   `0x7F`/`0xFF` NaNs) Goldilocks decoding.

Zero `sorry`, zero `native_decide`/`bv_decide`, zero Mathlib imports, RFC 7693 `BLAKE2b-512` only.
-/

set_option autoImplicit false

namespace Cryptix.CertiWHIR.Zkml

open Cryptix.CertiFRI
open Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.P3.V7
open Cryptix.CertiWHIR

/-- 4-byte wire header for open-weight direct MLE opening against offline `C_W`. -/
def openWeightHeader : ByteArray := ByteArray.mk #[0xF9, 0x06, 0x00, 0x06]

/-- 4-byte wire header for private-weight blinded `ZOOK` opening against `(C_W, C_M)`. -/
def privateWeightHeader : ByteArray := ByteArray.mk #[0xF9, 0x07, 0x00, 0x06]

/-- 4-byte wire header for `B2M16 ↔ CertiWHIR` offline binding certificate. -/
def weightBindingHeader : ByteArray := ByteArray.mk #[0xF9, 0x0C, 0x00, 0x06]

/-- 4-byte canonical `TensorBlobV1` (`0xE9 14`, `IxVersion = [0x00, 0x06]`) header. -/
def tensorBlobV1Header : ByteArray := ByteArray.mk #[0xE9, 0x14, 0x00, 0x06]

/-- Supported `TensorBlobV1` weight dtypes (`0x05` = OCP `FP8 E4M3FN`, `0x10` = `INT8`). -/
inductive WeightDType where
  | fp8E4m3fn
  | int8
  deriving BEq, DecidableEq, Repr, Inhabited

namespace WeightDType

def code : WeightDType → UInt8
  | .fp8E4m3fn => 0x05
  | .int8 => 0x10

def ofCode? : UInt8 → Option WeightDType
  | 0x05 => some .fp8E4m3fn
  | 0x10 => some .int8
  | _ => none

end WeightDType

/-- Check exact 4-byte header prefix and return a `TwoCursor` over `bytes[4..]`. -/
def initTwoCursorWithHeader (bytes expectedHeader : ByteArray) : Option TwoCursor :=
  if bytes.size < 4 || expectedHeader.size != 4 then
    none
  else if bytes[0]! != expectedHeader[0]! || bytes[1]! != expectedHeader[1]! ||
          bytes[2]! != expectedHeader[2]! || bytes[3]! != expectedHeader[3]! then
    none
  else
    some { bytes := bytes, front := 4, back := bytes.size }

/-- Serialize `WhirParams` with an explicit 4-byte header prefix matching Rust
`build_whir_multi_init_seed`. -/
def encodeSeedHeaderWithPrefix (prefix4 : ByteArray) (p : WhirParams) : ByteArray :=
  let bs := prefix4
  let bs := pushU64LE bs p.logNumRows.toUInt64
  let bs := pushU64LE bs p.numCols.toUInt64
  let bs := pushU64LE bs p.logBlowup0.toUInt64
  let bs := pushU64LE bs p.foldingFactor.toUInt64
  let bs := pushU64LE bs p.domainShrink.toUInt64
  let bs := pushU64LE bs p.logFinalPolyLen.toUInt64
  let bs := pushU64LE bs p.oodSamples.toUInt64
  let bs := pushU64LE bs p.queryPowBits.toUInt64
  let bs := pushU64LE bs p.zkSaltBytes.toUInt64
  let bs := pushU64LE bs p.numRounds.toUInt64
  p.queries.foldl (fun acc q => pushU64LE acc q.toUInt64) bs

/-- Compute the exact `B2M16` root digest as a `Cryptix.CertiFRI.P3.Digest64`. -/
def b2m16RootP3 (bytes : ByteArray) : Digest64 :=
  Cryptix.CertiBlake2b.P3Bridge.toP3Digest (Cryptix.B2M16.root bytes)

/-- Encode a signed `Int` in `[-(p-1)/2, (p-1)/2]` canonically into `Goldilocks`. -/
def signedIntToGoldilocks (x : Int) : Goldilocks :=
  if x >= 0 then
    Goldilocks.ofNat x.toNat
  else
    let mag := (-x).toNat
    Goldilocks.ofNat (Goldilocks.order - (mag % Goldilocks.order))

/-- Encode an `INT8` byte (two's complement `[-128, 127]`) canonically into `Goldilocks`. -/
def int8ByteToGoldilocks (b : UInt8) : Goldilocks :=
  let n := b.toNat
  if n < 128 then
    Goldilocks.ofNat n
  else
    let mag := 256 - n
    Goldilocks.ofNat (Goldilocks.order - mag)

/-- Exact scaled OCP `FP8 E4M3FN` decode (`decodeE4M3FN(b) * 2^9 ∈ [-229376, 229376]`),
failing closed with `none` on NaN bytes `0x7F` and `0xFF`. -/
def decodeFp8E4m3fnScaled? (b : UInt8) : Option Int :=
  if b == 0x7F || b == 0xFF then
    none
  else
    let n := b.toNat
    let s := (n / 128) % 2
    let e := (n / 8) % 16
    let m := n % 8
    let mag : Nat := if e == 0 then m else (8 + m) * (2 ^ (e - 1))
    some (if s == 1 then -(mag : Int) else (mag : Int))

/-- Encode a finite OCP `FP8 E4M3FN` byte into `Goldilocks` scaled by `2^9 = 512`. -/
def fp8E4m3fnByteToGoldilocks? (b : UInt8) : Option Goldilocks :=
  (decodeFp8E4m3fnScaled? b).map signedIntToGoldilocks

/-- Decode packed `WeightDType` payload bytes into `Goldilocks`, failing closed on FP8 NaNs. -/
def decodeWeightsToGoldilocks? (dtype : WeightDType) (payload : ByteArray) :
    Option (Array Goldilocks) := Id.run do
  let mut out := Array.mkEmpty payload.size
  for i in [0:payload.size] do
    let b := payload[i]!
    match dtype with
    | .int8 => out := out.push (int8ByteToGoldilocks b)
    | .fp8E4m3fn =>
      match fp8E4m3fnByteToGoldilocks? b with
      | some v => out := out.push v
      | none => return none
  return some out

/-- Compute `ceil(log2(max(n, 1)))` by bounded structural recursion. -/
def ceilLog2Aux (fuel p exp n : Nat) : Nat :=
  match fuel with
  | 0 => exp
  | fuel + 1 =>
    if p >= n then exp else ceilLog2Aux fuel (p * 2) (exp + 1) n

/-- Smallest `e` such that `2^e >= max(n, 1)`. -/
def ceilLog2 (n : Nat) : Nat :=
  if n <= 1 then 0 else ceilLog2Aux 64 1 0 n

/-- Pad a row-major `rows × cols` matrix of `Goldilocks` elements into
`(2^logRows) × (2^logCols)` row-major, extended with zeros up to `2^targetLogN`. -/
def padMatrixRowMajor (vals : Array Goldilocks) (rows cols targetLogN : Nat) :
    Option (Array Goldilocks × Nat × Nat) :=
  if vals.size != rows * cols then
    none
  else
    let logR := ceilLog2 rows
    let logC := ceilLog2 cols
    let pr := 2 ^ logR
    let pc := 2 ^ logC
    let total := 2 ^ targetLogN
    if pr * pc > total then
      none
    else
      some <| Id.run do
        let mut out := Array.replicate total Goldilocks.zero
        for r in [0:rows] do
          for c in [0:cols] do
            out := out.set! (r * pc + c) vals[r * cols + c]!
        return (out, logR, logC)

/-- Evaluate the multilinear extension of a base-field `Array Goldilocks` at `point` (LSB-first). -/
def mleEvalBase (evals : Array Goldilocks) (point : Array GoldilocksExt5) :
    Option GoldilocksExt5 :=
  mleEval (evals.map GoldilocksExt5.embed) point

/-! ## 1. Open-Weight Direct MLE Opening Verifier (`[0xF9, 0x06, 0x00, 0x06]`) -/

/-- Oracle-parameterized challenger init for `HEADER_OPEN_WEIGHT`. -/
def initOpenWeightChallengerWith (H : WhirHashOracle) (p : WhirParams)
    (evalPoint targets : Array GoldilocksExt5) : V7Challenger :=
  let bs := encodeSeedHeaderWithPrefix openWeightHeader p
  let bs := evalPoint.foldl (fun acc x => GoldilocksExt5.pushBytes acc x) bs
  let bs := targets.foldl (fun acc x => GoldilocksExt5.pushBytes acc x) bs
  let seed := pushDigest64 ByteArray.empty (H.hashBytes .whirTranscriptInit bs)
  chInitWith H seed .whirAbsorb .whirSqueeze

/-- Oracle-parameterized verifier for multi-column open-weight direct MLE openings
against a fixed offline `64 B` root `expectedRootW`. Delegates all WHIR folding rounds,
sumchecks, pruned salted Merkle openings, and terminal check directly to the verified
`Cryptix.CertiWHIR.verifyWhirCoreWith` core. -/
def verifyOpenWeightMultiWith (H : WhirHashOracle) (p : WhirParams)
    (expectedRootW : Digest64) (evalPoint targets : Array GoldilocksExt5)
    (proof : ByteArray) : Bool :=
  let run : Option Unit := do
    if p.mode != .zk || p.zkSaltBytes != 64 || !p.shapeValid ||
        evalPoint.size != p.logNumRows || targets.size != p.numCols then
      failure
    let cur0 ← initTwoCursorWithHeader proof openWeightHeader
    let ch0 := initOpenWeightChallengerWith H p evalPoint targets
    let (cur1, root0) ← cur0.readFrontDigest64
    if root0 != expectedRootW then
      failure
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
    let pExt := p.zkExtParams
    let extPoint := evalPoint.push GoldilocksExt5.zero
    if !(verifyWhirCoreWith H pExt cur2 ch4 extPoint claim0 root0 batchGamma baseOods combRand
          none) then
      failure
    some ()
  run.isSome

/-- Concrete RFC 7693 `BLAKE2b-512` verifier for multi-column open-weight direct MLE openings. -/
def verifyOpenWeightMulti (p : WhirParams) (expectedRootW : Digest64)
    (evalPoint targets : Array GoldilocksExt5) (proof : ByteArray) : Bool :=
  verifyOpenWeightMultiWith blake2bWhirOracle p expectedRootW evalPoint targets proof

/-- Concrete verifier for single-column open-weight direct MLE openings against `expectedRootW`. -/
def verifyOpenWeight (p : WhirParams) (expectedRootW : Digest64)
    (evalPoint : Array GoldilocksExt5) (target : GoldilocksExt5) (proof : ByteArray) : Bool :=
  verifyOpenWeightMulti p expectedRootW evalPoint #[target] proof

/-! ## 2. Private-Weight Blinded `ZOOK` Opening Verifier (`[0xF9, 0x07, 0x00, 0x06]`) -/

/-- Oracle-parameterized challenger init for `HEADER_PRIVATE_WEIGHT`. -/
def initPrivateWeightChallengerWith (H : WhirHashOracle) (p : WhirParams)
    (evalPoint : Array GoldilocksExt5)
    (externalRhoTarget : Option (GoldilocksExt5 × GoldilocksExt5)) : V7Challenger :=
  let bs := encodeSeedHeaderWithPrefix privateWeightHeader p
  let bs := evalPoint.foldl (fun acc x => GoldilocksExt5.pushBytes acc x) bs
  let bs := match externalRhoTarget with
    | some (rho, u) =>
      let b1 := pushU64LE bs 1
      let b2 := GoldilocksExt5.pushBytes b1 rho
      GoldilocksExt5.pushBytes b2 u
    | none =>
      pushU64LE bs 0
  let seed := pushDigest64 ByteArray.empty (H.hashBytes .whirTranscriptInit bs)
  chInitWith H seed .whirAbsorb .whirSqueeze

/-- Combine a Round-0 2-tree leaf pair `(payloadW, payloadM)` into `2^k` `GoldilocksExt5` lanes:
`(∑_{c=0}^{C-1} γ^c W_c[u]) + zookRho * Ext5(M_0..M_4[u])`. -/
def combineTwoTreeZkLeaf (payloadW payloadM : ByteArray) (numCols leafLen : Nat)
    (batchGamma zookRho : GoldilocksExt5) : Option (Array GoldilocksExt5) := do
  let wCols ← decodeBaseColsLeaf payloadW numCols leafLen
  let mCols ← decodeBaseColsLeaf payloadM 5 leafLen
  let baseComb ← combineBaseColsLeaf wCols batchGamma leafLen
  let mut out := Array.mkEmpty leafLen
  for u in [0:leafLen] do
    let maskVal : GoldilocksExt5 :=
      ⟨mCols[0]![u]!, mCols[1]![u]!, mCols[2]![u]!, mCols[3]![u]!, mCols[4]![u]!⟩
    out := out.push (baseComb[u]!.add (zookRho.mul maskVal))
  some out

/-- Oracle-parameterized verifier for private-weight blinded `ZOOK` evaluation openings
(`[0xF9, 0x07, 0x00, 0x06]`) against fixed offline root `expectedRootW` + fresh per-query
5-column mask oracle `rootM`.

Returns `some (rootM, zookRho, blindedTarget)` on acceptance, or `none` fail-closed. -/
def verifyPrivateWeightZookWith (H : WhirHashOracle) (p : WhirParams)
    (expectedRootW : Digest64) (evalPoint : Array GoldilocksExt5)
    (externalBinding : Option (Digest64 × GoldilocksExt5 × GoldilocksExt5))
    (proof : ByteArray) : Option (Digest64 × GoldilocksExt5 × GoldilocksExt5) := do
  if p.mode != .zk || p.zkSaltBytes != 64 || !p.shapeValid || evalPoint.size != p.logNumRows then
    failure
  if externalBinding.isSome && p.numCols != 1 then
    failure
  let cur0 ← initTwoCursorWithHeader proof privateWeightHeader
  let ch0 := initPrivateWeightChallengerWith H p evalPoint
    (externalBinding.map fun (_, rho, u) => (rho, u))
  let (cur1, rootW) ← cur0.readFrontDigest64
  if rootW != expectedRootW then
    failure
  let ch1 := ch0.observeDigest64 rootW
  let (cur2, rootM) ← cur1.readFrontDigest64
  match externalBinding with
  | some (expRm, _, _) =>
    if rootM != expRm then failure
  | none => pure ()
  let ch2 := ch1.observeDigest64 rootM
  let (cur3, ch3, zookRho, batchGamma, blindedTarget) ←
    match externalBinding with
    | some (_, expRho, expU) =>
      if expRho == GoldilocksExt5.zero then failure
      let (cNext, u) ← cur2.readFrontExt5
      if u != expU then failure
      let tNext := observeTaggedWith H ch2 .whirSumcheck
        (GoldilocksExt5.pushBytes ByteArray.empty u)
      some (cNext, tNext, expRho, GoldilocksExt5.one, u)
    | none =>
      let (t1, rho) ← sampleChallengeExt5With H ch2
      if rho == GoldilocksExt5.zero then failure
      let (t2, gamma) ← sampleChallengeExt5With H t1
      let (cNext, u) ← cur2.readFrontExt5
      let tNext := observeTaggedWith H t2 .whirSumcheck
        (GoldilocksExt5.pushBytes ByteArray.empty u)
      some (cNext, tNext, rho, gamma, u)
  let (cur4, ch4, baseOods) ← readOodSamplesWith H cur3 ch3 p.oodSamples
  let (ch5, combRand) ← sampleChallengeExt5With H ch4
  let combPows := powersExt5 combRand (baseOods.size + 1)
  let mut claim := blindedTarget
  for i in [0:baseOods.size] do
    claim := claim.add (combPows[1 + i]!.mul baseOods[i]!.2)
  let pExt := p.zkExtParams
  let extPoint := evalPoint.push GoldilocksExt5.zero
  let k := pExt.foldingFactor
  let leafLen := 2 ^ k
  let leafDom := pExt.mode.leafDomain
  let saltBytes := pExt.zkSaltBytes
  let mut cur := cur4
  let mut ch := ch5
  let mut currentRoot := rootW
  let mut allFolds : Array GoldilocksExt5 := #[]
  let mut glued : Array GluedClaim := #[]
  let mut residual : Array GoldilocksExt5 := #[]
  for r in [0:pExt.numRounds] do
    let qCount ← pExt.queries[r]?
    let logDom := pExt.roundDomain r
    let logLeaves := pExt.roundLeaves r
    let (c1, t1, claim1, roundAlphas) ← runSumcheckRoundsWith H cur ch claim k
    cur := c1
    ch := t1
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
      ch := observeTaggedWith H ch .whirSumcheck resBytes
      residual := resVals
    else
      let (c2, nr) ← cur.readFrontDigest64
      let t2 := ch.observeDigest64 nr
      let (c3, t3, oods) ← readOodSamplesWith H c2 t2 pExt.oodSamples
      cur := c3
      ch := t3
      nextRoot := nr
      nextOod := oods
    let (c4, t4) ← checkRoundPowWith H cur ch pExt.queryPowBits
    let (t5, queries) ← sampleQueryIndicesWith H t4 logLeaves qCount
    cur := c4
    ch := t5
    let mut foldedQueries : Array (GoldilocksExt5 × GoldilocksExt5) := Array.mkEmpty queries.size
    if r == 0 then
      let payloadWBytes := pExt.numCols * leafLen * 8
      let payloadMBytes := 5 * leafLen * 8
      let (c5, payloadsW) ←
        readAndVerifyPrunedOpeningWith H cur rootW logLeaves queries payloadWBytes saltBytes leafDom
      let (c6, payloadsM) ←
        readAndVerifyPrunedOpeningWith H c5 rootM logLeaves queries payloadMBytes saltBytes leafDom
      cur := c6
      for i in [0:queries.size] do
        let qIdx := queries[i]!
        let laneVals ←
          combineTwoTreeZkLeaf payloadsW[i]! payloadsM[i]! pExt.numCols leafLen batchGamma zookRho
        let xLeaf ← cosetLeafPoint logDom logLeaves qIdx
        let (fv, foldedPtBase) ← foldCosetLeaf laneVals xLeaf roundAlphas
        foldedQueries := foldedQueries.push (GoldilocksExt5.embed foldedPtBase, fv)
    else
      let payloadBytes := leafLen * 40
      let (c5, payloads) ←
        readAndVerifyPrunedOpeningWith H cur currentRoot logLeaves queries payloadBytes saltBytes leafDom
      cur := c5
      for i in [0:queries.size] do
        let qIdx := queries[i]!
        let laneVals ← decodeExt5Leaf payloads[i]! leafLen
        let xLeaf ← cosetLeafPoint logDom logLeaves qIdx
        let (fv, foldedPtBase) ← foldCosetLeaf laneVals xLeaf roundAlphas
        foldedQueries := foldedQueries.push (GoldilocksExt5.embed foldedPtBase, fv)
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
  let (cFin, _tFin, claimFin, tail) ← runSumcheckRoundsWith H cur ch claim pExt.logFinalPolyLen
  if !cFin.finish then
    failure
  let fullPoint := allFolds ++ tail
  if fullPoint.size != extPoint.size then
    failure
  let mut baseW ← eqEval extPoint fullPoint
  for i in [0:baseOods.size] do
    let (oodPt, _) := baseOods[i]!
    let wOod := univariateWeightEval oodPt fullPoint
    baseW := baseW.add (combPows[1 + i]!.mul wOod)
  let termW ← evalGluedWeight fullPoint glued baseW
  let resEval ← mleEval residual tail
  if claimFin != termW.mul resEval then
    failure
  some (rootM, zookRho, blindedTarget)

/-- Concrete RFC 7693 `BLAKE2b-512` verifier for private-weight blinded `ZOOK` openings. -/
def verifyPrivateWeightZook (p : WhirParams) (expectedRootW : Digest64)
    (evalPoint : Array GoldilocksExt5)
    (externalBinding : Option (Digest64 × GoldilocksExt5 × GoldilocksExt5))
    (proof : ByteArray) : Option (Digest64 × GoldilocksExt5 × GoldilocksExt5) :=
  verifyPrivateWeightZookWith blake2bWhirOracle p expectedRootW evalPoint externalBinding proof

/-! ## 3. `TensorBlobV1` (`0xE9 14`) & `B2M16 ↔ CertiWHIR` Offline Binding Certificate -/

/-- Decoded rank-2 `TensorBlobV1` (`0xE9 14`) descriptor + raw payload. -/
structure DecodedTensorBlob2D where
  dtype : WeightDType
  flags : UInt8
  rows : Nat
  cols : Nat
  maxAbsBits : UInt64
  payload : ByteArray
  deriving DecidableEq

/-- Parse and validate a canonical rank-2 64-byte-aligned `TensorBlobV1` (`[0xE9, 0x14, 0x00, 0x06]`)
fail-closed (rejecting invalid headers, flags, non-zero alignment pad, FP8 NaNs, and trailing bytes). -/
def decodeTensorBlobV12D (bytes : ByteArray) : Option DecodedTensorBlob2D := do
  if bytes.size < 39 then failure
  if bytes[0]! != 0xE9 || bytes[1]! != 0x14 || bytes[2]! != 0x00 || bytes[3]! != 0x06 then
    failure
  let dtype ← WeightDType.ofCode? bytes[4]!
  let flags := bytes[5]!
  if (flags &&& 0x02) == 0 || (flags &&& 0xF8) != 0 || (flags &&& 0x04) != 0 then
    failure
  if bytes[6]! != 2 then failure
  let rows := (TwoCursor.getU64LE bytes 7).toNat
  let cols := (TwoCursor.getU64LE bytes 15).toNat
  let maxAbsBits := TwoCursor.getU64LE bytes 23
  let payloadLen := (TwoCursor.getU64LE bytes 31).toNat
  if payloadLen != rows * cols then failure
  let prePad := 39
  let rem := prePad % 64
  let padLen := if rem == 0 then 0 else 64 - rem
  let payloadStart := prePad + padLen
  if bytes.size != payloadStart + payloadLen then failure
  for i in [prePad:payloadStart] do
    if bytes[i]! != 0 then failure
  let payload := bytes.extract payloadStart (payloadStart + payloadLen)
  if dtype == .fp8E4m3fn then
    for i in [0:payload.size] do
      let b := payload[i]!
      if b == 0x7F || b == 0xFF then failure
  some { dtype := dtype, flags := flags, rows := rows, cols := cols,
         maxAbsBits := maxAbsBits, payload := payload }

/-- Parsed `B2M16 ↔ CertiWHIR` offline binding certificate (`[0xF9, 0x0C, 0x00, 0x06]`). -/
structure WeightBindingCert where
  dtype : WeightDType
  rows : Nat
  cols : Nat
  logRows : Nat
  logCols : Nat
  b2m16Root : Digest64
  whirRoot : Digest64
  evalAtZBind : GoldilocksExt5
  openProof : ByteArray
  deriving DecidableEq

/-- Read a 32-bit little-endian `Nat` at byte offset `off`. -/
def getU32LE (bytes : ByteArray) (off : Nat) : Nat :=
  let b0 := (bytes[off]!).toNat
  let b1 := (bytes[off + 1]!).toNat
  let b2 := (bytes[off + 2]!).toNat
  let b3 := (bytes[off + 3]!).toNat
  b0 + b1 * 256 + b2 * 65536 + b3 * 16777216

/-- Decode a canonical `WeightBindingCert` fail-closed (zero trailing bytes). -/
def decodeBindingCert (bytes : ByteArray) : Option WeightBindingCert := do
  if bytes.size < 209 then failure
  if bytes[0]! != 0xF9 || bytes[1]! != 0x0C || bytes[2]! != 0x00 || bytes[3]! != 0x06 then
    failure
  let dtype ← WeightDType.ofCode? bytes[4]!
  let rows := (TwoCursor.getU64LE bytes 5).toNat
  let cols := (TwoCursor.getU64LE bytes 13).toNat
  let logRows := (TwoCursor.getU64LE bytes 21).toNat
  let logCols := (TwoCursor.getU64LE bytes 29).toNat
  let b2m16Root ← Digest64.ofBytes? (bytes.extract 37 101)
  let whirRoot ← Digest64.ofBytes? (bytes.extract 101 165)
  let evalAtZBind ← GoldilocksExt5.ofBytesAt? bytes 165
  let proofLen := getU32LE bytes 205
  if bytes.size != 209 + proofLen then failure
  let openProof := bytes.extract 209 (209 + proofLen)
  some { dtype := dtype, rows := rows, cols := cols, logRows := logRows, logCols := logCols,
         b2m16Root := b2m16Root, whirRoot := whirRoot, evalAtZBind := evalAtZBind,
         openProof := openProof }

/-- Deterministically derive the Fiat-Shamir binding point `z_bind ∈ (Fp^5)^{logN}`
matching Rust `derive_binding_point` bit-for-bit. -/
def deriveBindingPointWith (H : WhirHashOracle) (dtype : WeightDType)
    (rows cols logRows logCols logN : Nat) (b2m16Root whirRoot : Digest64) :
    Option (Array GoldilocksExt5) := do
  let bs := weightBindingHeader.push dtype.code
  let bs := pushU64LE bs rows.toUInt64
  let bs := pushU64LE bs cols.toUInt64
  let bs := pushU64LE bs logRows.toUInt64
  let bs := pushU64LE bs logCols.toUInt64
  let bs := pushU64LE bs logN.toUInt64
  let bs := pushDigest64 bs b2m16Root
  let bs := pushDigest64 bs whirRoot
  let seed := pushDigest64 ByteArray.empty (H.hashBytes .whirTranscriptInit bs)
  let mut ch := chInitWith H seed .whirAbsorb .whirSqueeze
  let mut pts := Array.mkEmpty logN
  for _ in [0:logN] do
    let (ch', x) ← sampleChallengeExt5With H ch
    ch := ch'
    pts := pts.push x
  some pts

/-- Fast Pure-Lean verification of a `WeightBindingCert` (`~ms`, no raw tensor bytes needed). -/
def verifyBindingCertWith (H : WhirHashOracle) (p : WhirParams) (certBytes : ByteArray) : Bool :=
  let run : Option Unit := do
    let cert ← decodeBindingCert certBytes
    let zBind ← deriveBindingPointWith H cert.dtype cert.rows cert.cols cert.logRows cert.logCols
      p.logNumRows cert.b2m16Root cert.whirRoot
    if !(verifyOpenWeightMultiWith H p cert.whirRoot zBind #[cert.evalAtZBind] cert.openProof) then
      failure
    some ()
  run.isSome

/-- Concrete RFC 7693 `BLAKE2b-512` fast binding certificate verifier. -/
def verifyBindingCert (p : WhirParams) (certBytes : ByteArray) : Bool :=
  verifyBindingCertWith blake2bWhirOracle p certBytes

/-- Full Pure-Lean offline audit verifying a `WeightBindingCert` directly against
a canonical `TensorBlobV1` (`0xE9 14`) buffer (`B2M16` root + NaN/flags check +
`mleEval(decode(blob), z_bind) == evalAtZBind` + `CertiWHIR` opening proof). -/
def verifyBindingCertAgainstBlob (p : WhirParams) (certBytes tensorBlobBytes : ByteArray) : Bool :=
  let run : Option Unit := do
    let cert ← decodeBindingCert certBytes
    let zBind ← deriveBindingPointWith blake2bWhirOracle cert.dtype cert.rows cert.cols
      cert.logRows cert.logCols p.logNumRows cert.b2m16Root cert.whirRoot
    if !(verifyOpenWeightMulti p cert.whirRoot zBind #[cert.evalAtZBind] cert.openProof) then
      failure
    let decoded ← decodeTensorBlobV12D tensorBlobBytes
    if decoded.dtype != cert.dtype || decoded.rows != cert.rows || decoded.cols != cert.cols then
      failure
    if b2m16RootP3 tensorBlobBytes != cert.b2m16Root then
      failure
    let vals ← decodeWeightsToGoldilocks? decoded.dtype decoded.payload
    let (padded, logR, logC) ← padMatrixRowMajor vals decoded.rows decoded.cols p.logNumRows
    if logR != cert.logRows || logC != cert.logCols then failure
    let expectedEval ← mleEvalBase padded zBind
    if expectedEval != cert.evalAtZBind then failure
    some ()
  run.isSome

end Cryptix.CertiWHIR.Zkml

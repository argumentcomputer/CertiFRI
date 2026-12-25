import Cryptix.CertiWHIR

/-!
# Self-Contained Small-Domain `Cryptix.CertiWHIR` Prover & Round-Trip Vectors

Builds real, cryptographically valid small-domain proofs for both:
* **Transparent multi-column `v7-whir-128`** (`[0xF9, 0x04, 0x00, 0x06]`, `C = 2`,
  `m = 6`, `b0 = 2`, `k = 2`, `domainShrink = 1`, `fln = 2`, `ood = 2`, `qpow = 4`,
  `queries = [4, 3]`)
* **Hiding multi-column `v7-whir-128-zk`** (`[0xF9, 0x05, 0x00, 0x06]`, `C = 2`,
  single combined round-0 tree with `C + 5 = 7` base columns, ZOOK blinded sumcheck,
  and `64 B` leaf salts under `Blake2bDomain.whirZkLeaf`)

Also records exact byte offsets of every sensitive proof field (header version,
`root_0`, `ood_0`, sumcheck `c_0`, `pow` nonce, round-0 Merkle sibling, round-0
leaf byte, and round-0 ZK salt byte) so `CryptixTest.CertiWHIR.NegativeControls` can
flip a single bit in every field and assert fail-closed rejection.
-/

namespace CryptixTest.CertiWHIR

open Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.P3.V7
open Cryptix.CertiWHIR

/-- Small-domain transparent test params (`N = 64, C = 2, b0 = 2, k = 2, fln = 2, qpow = 4`). -/
def testParamsTransparent : WhirParams :=
  { logNumRows := 6, numCols := 2, logBlowup0 := 2, foldingFactor := 2,
    domainShrink := 1, logFinalPolyLen := 2, oodSamples := 2, queryPowBits := 4,
    zkSaltBytes := 0, queries := [4, 3], mode := .transparent, capHeight := 0 }

/-- Small-domain hiding ZK test params (single combined round-0 tree, `64 B` leaf salts). -/
def testParamsZk : WhirParams :=
  { logNumRows := 6, numCols := 2, logBlowup0 := 2, foldingFactor := 2,
    domainShrink := 1, logFinalPolyLen := 2, oodSamples := 2, queryPowBits := 4,
    zkSaltBytes := 64, queries := [4, 3], mode := .zk, capHeight := 0 }

/-- Deterministic pseudo-random `Goldilocks` element from `(seed, idx)`. -/
def synthBase (seed idx : Nat) : Goldilocks :=
  Goldilocks.ofNat ((seed * 6364136223846793005 + idx * 1442695040888963407 + 1234567) %
    Goldilocks.order)

/-- Deterministic pseudo-random `GoldilocksExt5` element from `(seed, idx)`. -/
def synthExt5 (seed idx : Nat) : GoldilocksExt5 :=
  ⟨synthBase (seed + 1) (idx * 5), synthBase (seed + 2) (idx * 5 + 1),
   synthBase (seed + 3) (idx * 5 + 2), synthBase (seed + 4) (idx * 5 + 3),
   synthBase (seed + 5) (idx * 5 + 4)⟩

/-- Deterministic 64-byte leaf salt (matches `BLAKE2b-512` length). -/
def synthSalt (seed round leafIdx : Nat) : ByteArray :=
  let msg := pushU64LE (pushU64LE (pushU64LE ByteArray.empty seed.toUInt64)
    round.toUInt64) leafIdx.toUInt64
  pushDigest64 ByteArray.empty (Blake2bDomain.whirZkLeaf.hashBytes msg)

/-- Metadata recording exact byte offsets inside a generated proof for surgical
1-bit-flip negative controls. -/
structure ProofBundle where
  params : WhirParams
  evalPoint : Array GoldilocksExt5
  targets : Array GoldilocksExt5
  proof : ByteArray
  root0Offset : Nat
  maskTargetOffset : Option Nat
  ood0Offset : Nat
  sumcheckOffset : Nat
  powNonceOffset : Nat
  r0SaltOffset : Option Nat
  r0LeafOffset : Nat
  r0SiblingOffset : Nat
  deriving Inhabited

/-- Complete binary Merkle tree (layer 0 = leaves, layer `height` = `[root]`). -/
structure MerkleTree64 where
  height : Nat
  layers : Array (Array Digest64)
  payloads : Array ByteArray
  salts : Array ByteArray

/-- Build a binary `BLAKE2b-512` Merkle tree using `whirLeaf`/`whirZkLeaf` and `whirNode`. -/
def buildMerkleTree (height : Nat) (payloads salts : Array ByteArray)
    (leafDomain : Blake2bDomain) : MerkleTree64 :=
  Id.run do
    let numLeaves := 2 ^ height
    let mut leaves := Array.mkEmpty numLeaves
    for i in [0:numLeaves] do
      let leafBytes := payloads[i]! ++ salts[i]!
      leaves := leaves.push (leafDomain.hashBytes leafBytes)
    let mut layers := #[leaves]
    let mut cur := leaves
    for _ in [0:height] do
      let half := cur.size / 2
      let mut next := Array.mkEmpty half
      for i in [0:half] do
        next := next.push (Blake2bDomain.whirNode.compressPair cur[2 * i]! cur[2 * i + 1]!)
      layers := layers.push next
      cur := next
    return { height := height, layers := layers, payloads := payloads, salts := salts }

def MerkleTree64.root (t : MerkleTree64) : Digest64 :=
  t.layers[t.height]![0]!

/-- Compute the ascending bottom-up missing sibling digests for a sorted deduplicated
frontier (exact inverse of `Cryptix.CertiFRI.P3.Pruned.walk`). -/
def collectMissingSiblings (t : MerkleTree64) (uniqueIdx : List Nat) : Array Digest64 :=
  Id.run do
    let mut out : Array Digest64 := #[]
    let mut frontier := uniqueIdx
    for lvl in [0:t.height] do
      let layer := t.layers[lvl]!
      let mut parents : List Nat := []
      let mut rem := frontier
      while !rem.isEmpty do
        match rem with
        | [] => break
        | [a] =>
          out := out.push layer[a ^^^ 1]!
          parents := parents ++ [a / 2]
          rem := []
        | a :: b :: rest =>
          if a / 2 == b / 2 then
            parents := parents ++ [a / 2]
            rem := rest
          else
            out := out.push layer[a ^^^ 1]!
            parents := parents ++ [a / 2]
            rem := b :: rest
      frontier := parents
    return out

/-- Encode one pruned Merkle opening as back-cursor tokens (returned as the
left-to-right tail slice, together with relative offsets of the first sibling,
first leaf payload byte, and first salt byte inside the returned slice). -/
def encodePrunedOpening (t : MerkleTree64) (queries : Array Nat) (saltBytes : Nat) :
    ByteArray × Nat × Nat × Option Nat :=
  Id.run do
    let uniqueIdx := uniqueSortedIndices queries
    let sibs := collectMissingSiblings t uniqueIdx
    -- Left-to-right tail layout = exact reverse of back-cursor read order:
    -- [sib_{M-1}, ..., sib_0, payload_{u-1}, salt_{u-1}, ..., payload_0, salt_0]
    let mut bs := ByteArray.empty
    let mut i := sibs.size
    while i > 0 do
      i := i - 1
      bs := pushDigest64 bs sibs[i]!
    let firstSibOff := if sibs.size > 0 then bs.size - 64 else 0
    let mut firstLeafOff := bs.size
    let mut firstSaltOff : Option Nat := none
    let mut j := uniqueIdx.length
    while j > 0 do
      j := j - 1
      let idx := uniqueIdx[j]!
      firstLeafOff := bs.size
      bs := bs ++ t.payloads[idx]!
      if saltBytes > 0 then
        firstSaltOff := some bs.size
        bs := bs ++ t.salts[idx]!
    return (bs, firstSibOff, firstLeafOff, firstSaltOff)

/-- Evaluate a univariate polynomial in `Goldilocks` coeffs at `x ∈ Goldilocks`. -/
def evalBasePoly (coeffs : Array Goldilocks) (x : Goldilocks) : Goldilocks :=
  Id.run do
    let mut acc := Goldilocks.zero
    let mut i := coeffs.size
    while i > 0 do
      i := i - 1
      acc := (acc.mul x).add coeffs[i]!
    return acc

/-- Build a round-0 base-column Merkle tree evaluating `cols` on `g · ⟨ω_logDom⟩`
in bit-reversed coset-leaf order. -/
def commitBaseCols (cols : Array (Array Goldilocks)) (logDom k : Nat)
    (leafDomain : Blake2bDomain) (saltBytes seed : Nat) : MerkleTree64 :=
  Id.run do
    let logLeaves := logDom - k
    let numLeaves := 2 ^ logLeaves
    let leafLen := 2 ^ k
    let mut payloads := Array.mkEmpty numLeaves
    let mut salts := Array.mkEmpty numLeaves
    for idx in [0:numLeaves] do
      let xLeaf := (cosetLeafPoint logDom logLeaves idx).getD Goldilocks.one
      let pts := cosetLeafPoints xLeaf k
      let mut pay := ByteArray.empty
      for c in [0:cols.size] do
        let poly := cols[c]!
        for u in [0:leafLen] do
          pay := (evalBasePoly poly pts[u]!).pushBytes pay
      payloads := payloads.push pay
      let salt := if saltBytes > 0 then synthSalt seed 0 idx else ByteArray.empty
      salts := salts.push salt
    return buildMerkleTree logLeaves payloads salts leafDomain

/-- Build a round `≥ 1` `GoldilocksExt5` Merkle tree evaluating `coeffs` on `g · ⟨ω_logDom⟩`
in bit-reversed coset-leaf order. -/
def commitExt5Poly (coeffs : Array GoldilocksExt5) (logDom k round : Nat)
    (leafDomain : Blake2bDomain) (saltBytes seed : Nat) : MerkleTree64 :=
  Id.run do
    let logLeaves := logDom - k
    let numLeaves := 2 ^ logLeaves
    let leafLen := 2 ^ k
    let mut payloads := Array.mkEmpty numLeaves
    let mut salts := Array.mkEmpty numLeaves
    for idx in [0:numLeaves] do
      let xLeaf := (cosetLeafPoint logDom logLeaves idx).getD Goldilocks.one
      let pts := cosetLeafPoints xLeaf k
      let mut pay := ByteArray.empty
      for u in [0:leafLen] do
        let v := evalUnivariateHorner coeffs (GoldilocksExt5.embed pts[u]!)
        pay := GoldilocksExt5.pushBytes pay v
      payloads := payloads.push pay
      let salt := if saltBytes > 0 then synthSalt seed round idx else ByteArray.empty
      salts := salts.push salt
    return buildMerkleTree logLeaves payloads salts leafDomain

/-- Grind a `Goldilocks` nonce such that `checkPowDigest qpow (powDigest ch nonce).2 = true`. -/
def grindPow (ch : V7Challenger) (qpow : Nat) : Goldilocks × V7Challenger :=
  Id.run do
    let mut n : Nat := 0
    while true do
      let nonce := Goldilocks.ofNat n
      let (ch', d) := powDigest ch nonce
      if checkPowDigest qpow d then
        return (nonce, ch'.observeDigest64 d)
      n := n + 1
    return (Goldilocks.zero, ch)

/-- Generate a complete valid `ProofBundle` for small-domain parameters `p`
(supports both `.transparent` and MSB-blinded `.zk` modes with strict `P0-1.1` FS order!). -/
def buildValidProof (p : WhirParams) (seed : Nat := 42) : ProofBundle :=
  Id.run do
    let isZk := p.mode == .zk
    let pAct := p.activeParams
    let nRows := 2 ^ p.logNumRows
    let nAct := 2 ^ pAct.logNumRows
    let k := pAct.foldingFactor
    let leafDom := p.mode.leafDomain
    let saltBytes := p.zkSaltBytes
    -- Witness evaluation point (`logNumRows`) and active evaluation point (`evalPoint ++ [0]` if ZK)
    let mut evalPoint := Array.mkEmpty p.logNumRows
    for i in [0:p.logNumRows] do
      evalPoint := evalPoint.push (synthExt5 (seed + 10) i)
    let activePoint := if isZk then evalPoint.push GoldilocksExt5.zero else evalPoint
    -- Witness base columns (MSB-blinded to length `2 * N` in ZK mode!)
    let mut witnessCols := Array.mkEmpty p.numCols
    let mut targets := Array.mkEmpty p.numCols
    for c in [0:p.numCols] do
      let mut col := Array.mkEmpty nAct
      let mut colExt := Array.mkEmpty nRows
      for i in [0:nRows] do
        let v := synthBase (seed + 100 + c * 17) i
        col := col.push v
        colExt := colExt.push (GoldilocksExt5.embed v)
      if isZk then
        for i in [0:nRows] do
          col := col.push (synthBase (seed + 700 + c * 23) i)
      witnessCols := witnessCols.push col
      let t := (mleEval colExt evalPoint).getD GoldilocksExt5.zero
      targets := targets.push t
    -- In ZK mode, construct 1 `GoldilocksExt5` masking polynomial (length `2 * N`) encoded as 5 base cols
    let mut maskPoly := Array.mkEmpty nAct
    let mut r0Cols := witnessCols
    let mut maskTarget := GoldilocksExt5.zero
    if isZk then
      let mut m0 := Array.mkEmpty nAct
      let mut m1 := Array.mkEmpty nAct
      let mut m2 := Array.mkEmpty nAct
      let mut m3 := Array.mkEmpty nAct
      let mut m4 := Array.mkEmpty nAct
      for i in [0:nAct] do
        let g := synthExt5 (seed + 500) i
        maskPoly := maskPoly.push g
        m0 := m0.push g.c0
        m1 := m1.push g.c1
        m2 := m2.push g.c2
        m3 := m3.push g.c3
        m4 := m4.push g.c4
      r0Cols := r0Cols.push m0 |>.push m1 |>.push m2 |>.push m3 |>.push m4
      maskTarget := (mleEval maskPoly activePoint).getD GoldilocksExt5.zero
    -- Front and back buffers (proof = header4 ++ front ++ back)
    let mut front := p.mode.headerPrefix
    let mut back := ByteArray.empty
    let ch0 := initWhirChallengerMulti p evalPoint targets
    -- Commit round 0 (single combined tree on `pAct.roundDomain 0`!)
    let tree0 := commitBaseCols r0Cols (pAct.roundDomain 0) k leafDom saltBytes seed
    let root0 := tree0.root
    let root0Offset := front.size
    front := pushDigest64 front root0
    let mut ch := ch0.observeDigest64 root0
    -- STRICT ZOOK FS ORDER (P0-1.1): emit & observe `maskTarget` BEFORE squeezing `zookRho` & `batchGamma`!
    let mut maskTargetOffset : Option Nat := none
    let mut zookRho := GoldilocksExt5.zero
    if isZk then
      maskTargetOffset := some front.size
      front := GoldilocksExt5.pushBytes front maskTarget
      let ch1 := observeTagged ch .whirSumcheck (GoldilocksExt5.pushBytes ByteArray.empty maskTarget)
      let (ch2, rho) := (sampleChallengeExt5 ch1).getD (ch1, GoldilocksExt5.one)
      zookRho := rho
      ch := ch2
    -- Column batching challenge
    let (ch2, batchGamma) := (sampleChallengeExt5 ch).getD (ch, GoldilocksExt5.one)
    ch := ch2
    let gammas := powersExt5 batchGamma p.numCols
    let mut fCur := Array.mkEmpty nAct
    for i in [0:nAct] do
      let mut acc := GoldilocksExt5.zero
      for c in [0:p.numCols] do
        acc := acc.add (gammas[c]!.mul (GoldilocksExt5.embed witnessCols[c]![i]!))
      if isZk then
        acc := acc.add (zookRho.mul maskPoly[i]!)
      fCur := fCur.push acc
    let mut wCur := eqEvalTableLsb activePoint
    let mut claim := GoldilocksExt5.zero
    for i in [0:nAct] do
      claim := claim.add (wCur[i]!.mul fCur[i]!)
    -- Round-0 OOD samples (batch-squeeze all points first, then emit & observe values)
    let mut ood0Offset := front.size
    let mut baseOodPts := Array.mkEmpty pAct.oodSamples
    for _ in [0:pAct.oodSamples] do
      let (t1, oodPt) := (sampleChallengeExt5 ch).getD (ch, GoldilocksExt5.one)
      ch := t1
      baseOodPts := baseOodPts.push oodPt
    let mut baseOods : Array (GoldilocksExt5 × GoldilocksExt5) := #[]
    for i in [0:pAct.oodSamples] do
      let oodPt := baseOodPts[i]!
      let oodVal := evalUnivariateHorner fCur oodPt
      if i == 0 then ood0Offset := front.size
      front := GoldilocksExt5.pushBytes front oodVal
      ch := observeTagged ch .whirOod (GoldilocksExt5.pushBytes ByteArray.empty oodVal)
      baseOods := baseOods.push (oodPt, oodVal)
    let (ch3, combRand) := (sampleChallengeExt5 ch).getD (ch, GoldilocksExt5.one)
    ch := ch3
    let combPows := powersExt5 combRand (baseOods.size + 1)
    for i in [0:baseOods.size] do
      let (oodPt, oodVal) := baseOods[i]!
      let oodTab := univariateWeightTableLsb oodPt pAct.logNumRows
      let sc := combPows[1 + i]!
      for j in [0:wCur.size] do
        wCur := wCur.set! j (wCur[j]!.add (sc.mul oodTab[j]!))
      claim := claim.add (sc.mul oodVal)
    -- Folding rounds (using `pAct`!)
    let mut curTree := tree0
    let mut sumcheckOffset := front.size
    let mut powNonceOffset := front.size
    let mut r0OpenLen := 0
    let mut r0SibRel := 0
    let mut r0LeafRel := 0
    let mut r0SaltRel : Option Nat := none
    for r in [0:pAct.numRounds] do
      let qCount := pAct.queries[r]!
      let logDom := pAct.roundDomain r
      let logLeaves := pAct.roundLeaves r
      let isFinal := r + 1 == pAct.numRounds
      -- `k` degree-2 sumcheck rounds
      let mut roundAlphas := Array.mkEmpty k
      for j in [0:k] do
        let (c0, c1, c2) := (computeSumcheckRoundDeg2 wCur fCur).getD
          (GoldilocksExt5.zero, GoldilocksExt5.zero, GoldilocksExt5.zero)
        if r == 0 && j == 0 then sumcheckOffset := front.size
        front := GoldilocksExt5.pushBytes (GoldilocksExt5.pushBytes front c0) c2
        let t1 := observeTagged ch .whirSumcheck (encodeSumcheckRound c0 c2)
        let (t2, α) := (sampleChallengeExt5 t1).getD (t1, GoldilocksExt5.one)
        ch := t2
        claim := sumcheckEvalDeg2 c0 c1 c2 α
        wCur := (foldEvalStep wCur α).getD wCur
        fCur := (foldEvalStep fCur α).getD fCur
        roundAlphas := roundAlphas.push α
      -- Next commitment + OOD samples, or residual polynomial
      let mut nextTree := curTree
      let mut nextOod : Array (GoldilocksExt5 × GoldilocksExt5) := #[]
      if isFinal then
        let mut resBytes := ByteArray.empty
        for coeff in fCur do
          front := GoldilocksExt5.pushBytes front coeff
          resBytes := GoldilocksExt5.pushBytes resBytes coeff
        ch := observeTagged ch .whirSumcheck resBytes
      else
        nextTree := commitExt5Poly fCur (pAct.roundDomain (r + 1)) k (r + 1) leafDom saltBytes seed
        let nr := nextTree.root
        front := pushDigest64 front nr
        ch := ch.observeDigest64 nr
        let mut oodPts := Array.mkEmpty pAct.oodSamples
        for _ in [0:pAct.oodSamples] do
          let (t1, oodPt) := (sampleChallengeExt5 ch).getD (ch, GoldilocksExt5.one)
          ch := t1
          oodPts := oodPts.push oodPt
        for oodPt in oodPts do
          let oodVal := evalUnivariateHorner fCur oodPt
          front := GoldilocksExt5.pushBytes front oodVal
          ch := observeTagged ch .whirOod (GoldilocksExt5.pushBytes ByteArray.empty oodVal)
          nextOod := nextOod.push (oodPt, oodVal)
      -- PoW grinding + query sampling
      if pAct.queryPowBits > 0 then
        let (nonce, chPow) := grindPow ch pAct.queryPowBits
        if r == 0 then powNonceOffset := front.size
        front := nonce.pushBytes front
        ch := chPow
      let (chQ, queries) := (sampleQueryIndices ch logLeaves qCount).getD (ch, #[])
      ch := chQ
      -- Prepend this round's pruned Merkle opening onto `back` (last opening first!)
      let (openBytes, sibRel, leafRel, saltRel) := encodePrunedOpening curTree queries saltBytes
      if r == 0 then
        r0OpenLen := openBytes.size
        r0SibRel := sibRel
        r0LeafRel := leafRel
        r0SaltRel := saltRel
      back := openBytes ++ back
      -- Compute folded shift queries and glue if non-final
      if !isFinal then
        let (t6, shiftRand) := (sampleChallengeExt5 ch).getD (ch, GoldilocksExt5.one)
        ch := t6
        let totalClaims := nextOod.size + queries.size
        let shiftPows := powersExt5 shiftRand (totalClaims + 1)
        let remVars := pAct.roundVars (r + 1)
        for i in [0:nextOod.size] do
          let (oodPt, oodVal) := nextOod[i]!
          let sc := shiftPows[1 + i]!
          let oodTab := univariateWeightTableLsb oodPt remVars
          for j in [0:wCur.size] do
            wCur := wCur.set! j (wCur[j]!.add (sc.mul oodTab[j]!))
          claim := claim.add (sc.mul oodVal)
        for i in [0:queries.size] do
          let qIdx := queries[i]!
          let xLeaf := (cosetLeafPoint logDom logLeaves qIdx).getD Goldilocks.one
          let yPt := GoldilocksExt5.embed (powTwoBase xLeaf k)
          let fv := evalUnivariateHorner fCur yPt
          let sc := shiftPows[1 + nextOod.size + i]!
          let sTab := univariateWeightTableLsb yPt remVars
          for j in [0:wCur.size] do
            wCur := wCur.set! j (wCur[j]!.add (sc.mul sTab[j]!))
          claim := claim.add (sc.mul fv)
        curTree := nextTree
    -- Terminal `pAct.logFinalPolyLen` sumcheck rounds
    for _ in [0:pAct.logFinalPolyLen] do
      let (c0, c1, c2) := (computeSumcheckRoundDeg2 wCur fCur).getD
        (GoldilocksExt5.zero, GoldilocksExt5.zero, GoldilocksExt5.zero)
      front := GoldilocksExt5.pushBytes (GoldilocksExt5.pushBytes front c0) c2
      let t1 := observeTagged ch .whirSumcheck (encodeSumcheckRound c0 c2)
      let (t2, α) := (sampleChallengeExt5 t1).getD (t1, GoldilocksExt5.one)
      ch := t2
      claim := sumcheckEvalDeg2 c0 c1 c2 α
      wCur := (foldEvalStep wCur α).getD wCur
      fCur := (foldEvalStep fCur α).getD fCur
    let proof := front ++ back
    let r0Base := proof.size - r0OpenLen
    return {
      params := p
      evalPoint := evalPoint
      targets := targets
      proof := proof
      root0Offset := root0Offset
      maskTargetOffset := maskTargetOffset
      ood0Offset := ood0Offset
      sumcheckOffset := sumcheckOffset
      powNonceOffset := powNonceOffset
      r0SaltOffset := r0SaltRel.map (fun rel => r0Base + rel)
      r0LeafOffset := r0Base + r0LeafRel
      r0SiblingOffset := r0Base + r0SibRel
    }

/-- Attempt the exact `P0-1.1` ZOOK forgery (`g = 0`, false target `T*_0 = f_0(z) + 1`,
adaptive `maskTarget = guessedRho⁻¹ * (f_0(z) - T*_0)` computed from the pre-`maskTarget`
challenger state) against `verifyZkMulti`, returning `(evalPoint, forgedTargets, forgedProof)`. -/
def buildP011ForgedZkProof (p : WhirParams) (seed : Nat := 123) :
    Array GoldilocksExt5 × Array GoldilocksExt5 × ByteArray :=
  Id.run do
    let pAct := p.activeParams
    let nRows := 2 ^ p.logNumRows
    let nAct := 2 ^ pAct.logNumRows
    let k := pAct.foldingFactor
    let leafDom := p.mode.leafDomain
    let saltBytes := p.zkSaltBytes
    let mut evalPoint := Array.mkEmpty p.logNumRows
    for i in [0:p.logNumRows] do
      evalPoint := evalPoint.push (synthExt5 (seed + 10) i)
    let activePoint := evalPoint.push GoldilocksExt5.zero
    let mut witnessCols := Array.mkEmpty p.numCols
    let mut targets := Array.mkEmpty p.numCols
    for c in [0:p.numCols] do
      let mut col := Array.mkEmpty nAct
      let mut colExt := Array.mkEmpty nRows
      for i in [0:nRows] do
        let v := synthBase (seed + 100 + c * 17) i
        col := col.push v
        colExt := colExt.push (GoldilocksExt5.embed v)
      for _ in [0:nRows] do
        col := col.push Goldilocks.zero
      witnessCols := witnessCols.push col
      targets := targets.push ((mleEval colExt evalPoint).getD GoldilocksExt5.zero)
    let zeroCol := Array.replicate nAct Goldilocks.zero
    let r0Cols := witnessCols.push zeroCol |>.push zeroCol |>.push zeroCol
      |>.push zeroCol |>.push zeroCol
    let trueT0 := targets[0]!
    let falseT0 := trueT0.add GoldilocksExt5.one
    let forgedTargets := targets.set! 0 falseT0
    let tree0 := commitBaseCols r0Cols (pAct.roundDomain 0) k leafDom saltBytes seed
    let root0 := tree0.root
    let ch0 := initWhirChallengerMulti p evalPoint forgedTargets
    let ch1 := ch0.observeDigest64 root0
    -- Attacker guesses `rho` before observing `maskTarget` (old P0-1.1 schedule)
    let (_, guessedRho) := (sampleChallengeExt5 ch1).getD (ch1, GoldilocksExt5.one)
    let forgedMaskTarget := (guessedRho.inv).mul (trueT0.sub falseT0)
    -- Now emit proof following the fixed verifier schedule: `maskTarget` changes `zookRho`!
    let mut front := p.mode.headerPrefix
    let mut back := ByteArray.empty
    front := pushDigest64 front root0
    front := GoldilocksExt5.pushBytes front forgedMaskTarget
    let ch2 := observeTagged ch1 .whirSumcheck
      (GoldilocksExt5.pushBytes ByteArray.empty forgedMaskTarget)
    let (ch3, actualRho) := (sampleChallengeExt5 ch2).getD (ch2, GoldilocksExt5.one)
    let (ch4, batchGamma) := (sampleChallengeExt5 ch3).getD (ch3, GoldilocksExt5.one)
    let mut ch := ch4
    let gammas := powersExt5 batchGamma p.numCols
    let mut fCur := Array.mkEmpty nAct
    for i in [0:nAct] do
      let mut acc := GoldilocksExt5.zero
      for c in [0:p.numCols] do
        acc := acc.add (gammas[c]!.mul (GoldilocksExt5.embed witnessCols[c]![i]!))
      fCur := fCur.push acc
    let mut wCur := eqEvalTableLsb activePoint
    let mut claim := actualRho.mul forgedMaskTarget
    for c in [0:p.numCols] do
      claim := claim.add (gammas[c]!.mul forgedTargets[c]!)
    let mut baseOodPts := Array.mkEmpty pAct.oodSamples
    for _ in [0:pAct.oodSamples] do
      let (t1, oodPt) := (sampleChallengeExt5 ch).getD (ch, GoldilocksExt5.one)
      ch := t1
      baseOodPts := baseOodPts.push oodPt
    let mut baseOods : Array (GoldilocksExt5 × GoldilocksExt5) := #[]
    for oodPt in baseOodPts do
      let oodVal := evalUnivariateHorner fCur oodPt
      front := GoldilocksExt5.pushBytes front oodVal
      ch := observeTagged ch .whirOod (GoldilocksExt5.pushBytes ByteArray.empty oodVal)
      baseOods := baseOods.push (oodPt, oodVal)
    let (ch5, combRand) := (sampleChallengeExt5 ch).getD (ch, GoldilocksExt5.one)
    ch := ch5
    let combPows := powersExt5 combRand (baseOods.size + 1)
    for i in [0:baseOods.size] do
      let (oodPt, oodVal) := baseOods[i]!
      let oodTab := univariateWeightTableLsb oodPt pAct.logNumRows
      let sc := combPows[1 + i]!
      for j in [0:wCur.size] do
        wCur := wCur.set! j (wCur[j]!.add (sc.mul oodTab[j]!))
      claim := claim.add (sc.mul oodVal)
    let mut curTree := tree0
    for r in [0:pAct.numRounds] do
      let qCount := pAct.queries[r]!
      let logDom := pAct.roundDomain r
      let logLeaves := pAct.roundLeaves r
      let isFinal := r + 1 == pAct.numRounds
      for _ in [0:k] do
        let c0 := GoldilocksExt5.zero
        let c2 := GoldilocksExt5.zero
        let c1 := sumcheckRecoverC1 claim c0 c2
        front := GoldilocksExt5.pushBytes (GoldilocksExt5.pushBytes front c0) c2
        let t1 := observeTagged ch .whirSumcheck (encodeSumcheckRound c0 c2)
        let (t2, α) := (sampleChallengeExt5 t1).getD (t1, GoldilocksExt5.one)
        ch := t2
        claim := sumcheckEvalDeg2 c0 c1 c2 α
        wCur := (foldEvalStep wCur α).getD wCur
        fCur := (foldEvalStep fCur α).getD fCur
      let mut nextTree := curTree
      let mut nextOod : Array (GoldilocksExt5 × GoldilocksExt5) := #[]
      if isFinal then
        let mut resBytes := ByteArray.empty
        for coeff in fCur do
          front := GoldilocksExt5.pushBytes front coeff
          resBytes := GoldilocksExt5.pushBytes resBytes coeff
        ch := observeTagged ch .whirSumcheck resBytes
      else
        nextTree := commitExt5Poly fCur (pAct.roundDomain (r + 1)) k (r + 1) leafDom saltBytes seed
        let nr := nextTree.root
        front := pushDigest64 front nr
        ch := ch.observeDigest64 nr
        let mut oodPts := Array.mkEmpty pAct.oodSamples
        for _ in [0:pAct.oodSamples] do
          let (t1, oodPt) := (sampleChallengeExt5 ch).getD (ch, GoldilocksExt5.one)
          ch := t1
          oodPts := oodPts.push oodPt
        for oodPt in oodPts do
          let oodVal := evalUnivariateHorner fCur oodPt
          front := GoldilocksExt5.pushBytes front oodVal
          ch := observeTagged ch .whirOod (GoldilocksExt5.pushBytes ByteArray.empty oodVal)
          nextOod := nextOod.push (oodPt, oodVal)
      if pAct.queryPowBits > 0 then
        let (nonce, chPow) := grindPow ch pAct.queryPowBits
        front := nonce.pushBytes front
        ch := chPow
      let (chQ, queries) := (sampleQueryIndices ch logLeaves qCount).getD (ch, #[])
      ch := chQ
      let (openBytes, _, _, _) := encodePrunedOpening curTree queries saltBytes
      back := openBytes ++ back
      if !isFinal then
        let (t6, shiftRand) := (sampleChallengeExt5 ch).getD (ch, GoldilocksExt5.one)
        ch := t6
        let totalClaims := nextOod.size + queries.size
        let shiftPows := powersExt5 shiftRand (totalClaims + 1)
        let remVars := pAct.roundVars (r + 1)
        for i in [0:nextOod.size] do
          let (oodPt, oodVal) := nextOod[i]!
          let sc := shiftPows[1 + i]!
          let oodTab := univariateWeightTableLsb oodPt remVars
          for j in [0:wCur.size] do
            wCur := wCur.set! j (wCur[j]!.add (sc.mul oodTab[j]!))
          claim := claim.add (sc.mul oodVal)
        for i in [0:queries.size] do
          let qIdx := queries[i]!
          let xLeaf := (cosetLeafPoint logDom logLeaves qIdx).getD Goldilocks.one
          let yPt := GoldilocksExt5.embed (powTwoBase xLeaf k)
          let fv := evalUnivariateHorner fCur yPt
          let sc := shiftPows[1 + nextOod.size + i]!
          let sTab := univariateWeightTableLsb yPt remVars
          for j in [0:wCur.size] do
            wCur := wCur.set! j (wCur[j]!.add (sc.mul sTab[j]!))
          claim := claim.add (sc.mul fv)
        curTree := nextTree
    for _ in [0:pAct.logFinalPolyLen] do
      let (c0, c1, c2) := (computeSumcheckRoundDeg2 wCur fCur).getD
        (GoldilocksExt5.zero, GoldilocksExt5.zero, GoldilocksExt5.zero)
      front := GoldilocksExt5.pushBytes (GoldilocksExt5.pushBytes front c0) c2
      let t1 := observeTagged ch .whirSumcheck (encodeSumcheckRound c0 c2)
      let (t2, α) := (sampleChallengeExt5 t1).getD (t1, GoldilocksExt5.one)
      ch := t2
      claim := sumcheckEvalDeg2 c0 c1 c2 α
      wCur := (foldEvalStep wCur α).getD wCur
      fCur := (foldEvalStep fCur α).getD fCur
    return (evalPoint, forgedTargets, front ++ back)

/-- Regression check for `P0-1.2`: under MSB blinding `P_ext(X) = P_col(X) + X^N P_rnd(X)`,
antipodal pair averages `(P_ext(x) + P_ext(-x)) / 2` on Round-0 coset leaves depend on `P_rnd`
and do NOT recover `P_col(x^2)`! -/
def checkMsbAntipodalAvgRandomized : Bool :=
  Id.run do
    let m := 5
    let n := 2 ^ m
    let logDom := m + 1 + 2
    let k := 2
    let logLeaves := logDom - k
    let mut col := Array.mkEmpty n
    let mut extA := Array.mkEmpty (2 * n)
    let mut extB := Array.mkEmpty (2 * n)
    for i in [0:n] do
      let v := synthBase 11 i
      col := col.push v
      extA := extA.push v
      extB := extB.push v
    for i in [0:n] do
      extA := extA.push (synthBase 37 i)
      extB := extB.push (synthBase 91 i)
    let xLeaf := (cosetLeafPoint logDom logLeaves 3).getD Goldilocks.one
    let pts := cosetLeafPoints xLeaf k
    let v0A := evalBasePoly extA pts[0]!
    let v1A := evalBasePoly extA pts[1]!
    let avgA := (v0A.add v1A).mul invTwoBase
    let v0B := evalBasePoly extB pts[0]!
    let v1B := evalBasePoly extB pts[1]!
    let avgB := (v0B.add v1B).mul invTwoBase
    let pColSq := evalBasePoly col (pts[0]!.mul pts[0]!)
    return (avgA != avgB) && (avgA != pColSq) && (avgB != pColSq)

/-- Precomputed valid transparent `v7-whir-128` test proof bundle. -/
def validTransparentBundle : ProofBundle :=
  buildValidProof testParamsTransparent 42

/-- Precomputed valid hiding `v7-whir-128-zk` test proof bundle. -/
def validZkBundle : ProofBundle :=
  buildValidProof testParamsZk 99


/-! ## Pinned Rust `whir-prover` KAT vectors (exact bit-for-bit cross-language parity)

Generated by `whir-prover` (`certiwhir-rust-prover` @ `8be4a6ad5f`),
SHA-256 `a84fd3bb9c6b1c7f759b58bf893d2b267a9a304ad5b9caf13141bb7dde9033f6`:
`logN=8, C=2, b0=3, k=2, shrink=1, fln=4, ood=2, qpow=4, queries=[6, 4]`. -/

private def hexNib (c : Char) : UInt8 :=
  let n := c.toNat
  if 48 ≤ n && n ≤ 57 then (n - 48).toUInt8
  else if 97 ≤ n && n ≤ 102 then (n - 87).toUInt8
  else if 65 ≤ n && n ≤ 70 then (n - 55).toUInt8
  else 0

def hexToBytes (s : String) : ByteArray := Id.run do
  let cs := s.toList.toArray
  let mut out := ByteArray.emptyWithCapacity (cs.size / 2)
  let mut i := 0
  while i + 1 < cs.size do
    out := out.push ((hexNib cs[i]! <<< 4) ||| hexNib cs[i + 1]!)
    i := i + 2
  return out

def parseExt5Csv (s : String) : Array GoldilocksExt5 :=
  (s.splitOn ",").toArray.map fun part =>
    (GoldilocksExt5.ofBytesAt? (hexToBytes part) 0).getD GoldilocksExt5.zero

def rustKatParamsTransparent : WhirParams :=
  { logNumRows := 8, numCols := 2, logBlowup0 := 3, foldingFactor := 2,
    domainShrink := 1, logFinalPolyLen := 4, oodSamples := 2, queryPowBits := 4,
    zkSaltBytes := 0, queries := [6, 4], mode := .transparent, capHeight := 0 }

def rustKatParamsZk : WhirParams :=
  { rustKatParamsTransparent with zkSaltBytes := 64, mode := .zk }


def rustKatSingleParamsTransparent : WhirParams :=
  { rustKatParamsTransparent with numCols := 1 }

def rustKatSingleParamsZk : WhirParams :=
  { rustKatParamsZk with numCols := 1 }

def rustKatEvalPointHex : String :=
  "03000000000000000a00000000000000110000000000000018000000000000001f00000000000000,100000000000000017000000000000001e0" ++
  "000000000000025000000000000002c00000000000000,1d0000000000000024000000000000002b000000000000003200000000000000390000" ++
  "0000000000,2a00000000000000310000000000000038000000000000003f000000000000004600000000000000,37000000000000003e000000" ++
  "0000000045000000000000004c000000000000005300000000000000,44000000000000004b00000000000000520000000000000059000000000" ++
  "000006000000000000000,510000000000000058000000000000005f0000000000000066000000000000006d00000000000000,5e00000000000" ++
  "00065000000000000006c0000000000000073000000000000007a00000000000000"

def rustKatTargetsHex : String :=
  "8c6205000000000010d9050000000000994f06000000000022c6060000000000ab3c070000000000,ab6205000000000010d9050000000000994" ++
  "f06000000000022c6060000000000ab3c070000000000"

def rustKatSingleTargetHex : String :=
  "8c6205000000000010d9050000000000994f06000000000022c6060000000000ab3c070000000000"

def rustKatTransparentProofHex : String :=
  "f9040006a2fb4a87eee70a3516897cd815d395b3d243cfc3638958c3da694c30ac976258e48e0ab43052ec9a1afb9540ca43cb1bd66298395e8e" ++
  "7987b461ecfa3986275f35c1cff0579f59228a5d793327ba809e26d0d8924be974775166275b62e111f4a470ccd937e90a01de1c4f2d0da7588e" ++
  "af60e754e2faf6b21e65218e6c225002f51370b18962257b9f768138019cc10fed9f4c53f1d7530b06dfcd7c56ac1b82bc2f769d7dc43b5e389b" ++
  "e413530f7b1656d5f86048a591a7148d0e4bc97e810034220285cdfe247f3f493762d0cce8828a0281a48633ec64efe291746c02b6247d29a0ca" ++
  "16152de342023454913873154388fbdceb03957289d06b2a8a008c52aff5448ebd70d6faa2ef8857b6a70b3b83b5b1b39b4ca49dc9e4596fc449" ++
  "a0e7f17d021bad4bf7a445f4ce6741b171d89e8e2a4986d6cfa3b0b6e46f39c03787ad2f310b0a5d488c836a10b7c6703d6b2b413b26b5591d05" ++
  "7b28bde9805b0fefcce906dfc23419568677de2f730cc96e5aee5e9c353a7d033f844d458e739437196a2da63d556ec56348ebba1f42e2fd58b6" ++
  "fa8c18d376e7dae38256177c0b3197dcaf931e8d6a8b080134abe3a61a6c13eb2702e74367705882caf0c8b59f1b0500000000000000f9782146" ++
  "cb9d41238df963ac6926131399227434a522a1be9b063081eb5fb049d765153c1cbc6edb0421e37d80b0da72a1ec9b8a082034d92508606d8ea8" ++
  "256706870f8ad2694574778c960cbbf4bb2c95683a7ef839e61aacf92f4a76b51c47ea163e2e7134b34deb1983ed23cc714a88ded9fbe366766c" ++
  "d635af801f5dab54d6eaffcdb34bb22b7ba73b9e27ecffa2ac659b69c54c5e51b766415a7a0304c04515daa377e9640143e58176b8789da0dd8a" ++
  "85519749de317f927d001d7da4adfbe30ca273f715ef2e98fe7c14178ae01f5e9e7eae76560642f58ab86604cd52fb104b86eaee03bd212f4c86" ++
  "0f230b5e161b2356b244afbffcd6ba86a3740f6ca75f901f36bfbb73778f180cb86063cc487a8b6aaa4e00cdfe9d472f5072d49ed94fd78e9872" ++
  "c8d10cca9586057aaa94f30de69185d2c2db6ec5ca4e467af53be6206c08ee9ff97db5c8f3968e70813771349bedd43499b56f8cb317534422eb" ++
  "95100a33e1a5eaaacea390e18bcd1e5d9241109f836e3a9dd69ea054a4ef87d6eb0a819d20b681fabb5b49177dd1df19b626b5ba29fb433c6eba" ++
  "2ca7796cf3023b09a6bb73aa76f766894e23ef27e109e2a688fb17fdd4889ea9d993c728691b4b3349af6e6aac689f73ab2244656518e2071ca9" ++
  "bc99401909f2c7dfb228caf7872cfe6c64568efa28ac65b7636865ce04deb089132054395e86e92e8a0ba0282f3d07c44e54bf666faf22460284" ++
  "b3d9042582bf59661e346948b6f0e2da425ada04b7b4577dff37568846a8e97fb4d55732471fa0b1d8b8e19d9ec74e64d799ceb2bb57b295317b" ++
  "5683843a25ef5e477cd3858c85aba9443fb56bf83ddffd97be16bbcf436290ff331dc1be8150209cd20152c0f260be56a31ec57020d79eb32738" ++
  "90d1db0c23779a8fd7d7396049659887c625510b0fbd4e801f46c0d21d66c9690455bc0294220fbbb4aa793a48567708f4df2e5e02cbfdf1cb8c" ++
  "20c6fdddcafeeccb8d447d75f0b44339572e8991f73dd98317686d35538110e8245cbb30625cd1f3ef80ecfe467dba515bb6dc841600831df359" ++
  "7e00dfc0fd5cb595921430fa2cf0195a7496c6c6d65ac03bdb1fc2fb87d728283c943d4bc2018e85736f0a00000000000000ad1ff7babf3d0852" ++
  "a8227000f0a18fc0979e7e3ca7e41df238894af43e34453cf7f4329384afa332867de8d46e2593c60a40619f21442b252e054b258d067b55a0b6" ++
  "4cf8700f8daaf1637ded9f610d31353e9363168d7dd280d4f2e2647e0bf4acb8b6545498f63c2c333d1f49129a1e2492d9a8218e1988f2c8a5a1" ++
  "5c01cbd3e9451611919f56c34fd25730911cea5d788fc88db2434dba81272b15523cd14ac224a634e7cfe3d9912126a9feef4fb5845687e66296" ++
  "d69f56436103ac4e8c9e21a9b096a584f5cff57fd074cc10d6f24fd36e5ca2b2362ec9222cfaa46b47d211572cec3f0bae2a96d76709884d482a" ++
  "0bd07b8ac7812629ba3042f2000eca212e7da49192197353776b0b9e17faa6824bda95bdcf0b7a56910d66e40830c7ddb135f27706e88642aca6" ++
  "b840617564a55cdfb997aa36fcddd9b9dd30c2bcad2e86f6104e64439076d6ce647b70c6eb34d9707e2285749d2de7346be0b0d864691230eb74" ++
  "22a7252d698fd7901fd6a5627f568da86a69ac34b41a16fba4a32fc7c03ed906a215bb406f0a1183938920d4d46af06c874f370d00456b4dbc23" ++
  "4228e1ced2934fd513fca205aa3a47ab18367ee7377d4e26fbdaaeabe01ae440ddff0a8454cd4c521ade14059c6bb345c345232b53c536c13107" ++
  "adc2a8809f00f22652eddb47ff353bc564b1e8293b37523004b5e2cfcd6149eefba97b5f1d0f932789fc18649a2a253bff2d48cc9f40a843eae9" ++
  "44bdc38ae9eb4432bcfe84efdd3e228edb9ca8e0dbaf17ade31017754c7fada11b23ec56e1734798225349deafe3f54c9adaec61fab90357f4c4" ++
  "21ff47014e555ec9178681e8107dafbb0f1713ae107434b1919b7edefce7d9c1a9e5fa0c4bb2b575bcd7d96edacc76e9499f1df009c845800927" ++
  "e3e2ff9e06123507d98562f138a76329db254c731a6311b8577e1322593567a5511041b900c56e519f7158f3b9a8960860b5585acd7338a8b819" ++
  "2cd4f5cc60a1d9dddadf7cdfeb16dee6309d34e70cd4efccf8e7f68678c12c619e4b7b7b71f518a0ddb86148e1148d3fff4eb04e6efdb35c4056" ++
  "d303e865d539d94480bcae21e4f4b93da12d53be3a658f489d2e9e134af5c15a31b248e97ca37c6c92f8da9f5326563083c2a1e68462abc595a5" ++
  "81928ed6e15bc1912cda1c48b81cbaa7a4095e1eaf8af773711c6465ec0f51fd1050fb80dac8b4466b34a7344f704be8d7e7f81ace642c4d4cb2" ++
  "5474180b65fae05772d82ccfa105abe66ca472d9309c4dbed640d121ff98d7fe5bdd2d8b7610ac202ea2a974e68d78a8d5aaf9c8bcb111bafaee" ++
  "99c7aaa4b276aa9b7d219d26a05e30e02cf29f23e4a3539146362cd7f3d263d25d1c995a71585f0d9cb9e033f82f04cf3648239382e93654f4a7" ++
  "72f1fbfad7cd71f096ab95ff570df4901f7951b6074cc6052899f51b2058efd27c60e69c0422e0a5c6b45065cd0c9f239219cf18fda0cc27c9c7" ++
  "052fc794572e03dc696b28d8f4ee30ab80b21968949c123f68d8fb16548f206b4571aeec8a1f16351c2a1c906d89f3d5d9e64f2f97f773360457" ++
  "a7f1caf3e0493f628d662a3cf5f6e9e047c949e2ca7646be10f7bf32c65fb11cd24f4f2b83bf3de663c1e1f60e69166a71c85ee3e6ef9a63e18e" ++
  "689aa09666e0e5e119fe828934475be71919a8b97138e540f21fb0d3d891a220d49cecdbf462b9f4a9df79138dd8eb819c376c554fb0606a2ea1" ++
  "c997988b84fac1827baaebd61e6645e3baf58e11119f20c7fcea31530b2cd7d3d9559505904554de9ad35e79fd87d42dfdbdf1e317d460e924fc" ++
  "41edd26c1627eee4588e22067ff0f5b41eba69ccb436b0ed53fe7e578558012081848cbfe72701ef4d77cbc51468571a5ad4963d308bc3a18995" ++
  "79da2435856372488de52ef2194fb0ebd0db33f0f22616e9d01ce501050c74b2744b4a261e309245584dd14867a9b5a020cdd3a67d3547530bfc" ++
  "2773a31b55bef9ca2dbc99eb5b6ec912de7be2529f33bf560bb3bad7b9a08cf9a1ffe8c75917ea4a64b198ba952b7fb27e46e4fcc88c90310261" ++
  "172e41b75084cee2d8112268786313658126b2d4dd9c36592c99458f585e4277a2d4aab0d52aac82c80b5eb128c0ea694f4392be3714fc0db3fc" ++
  "aceec2e090d2b8de7361a1c10581207b820a13c874e68c08b4b2b8308af65f00084fc5419647a7a4934c31241743cec53acaa13f8d003a5e98b3" ++
  "d642e2685de62e68e049fccafad34d5c6866e097bd9754927b7e07ff503bfc0bf36c4f1e068e9289a77070f0f33d1b6803bd87e0b37f712ec697" ++
  "9ff3c3236d5aa5e6aaa64e43cfdd3bec6200312395211ad7f14edc4801613d682a4f58adf58b67c62a8cd63018d490ff066fe5ac7557e1d67b54" ++
  "82b2d629323ab0b6b55dd78a7fd1603226e5e0c83b102f6411fd555d92effe00559e9b6935956710c3cc7edc0f8047d4ccf45f678996f8019c79" ++
  "b024a6e5f46292d7586a876e353a31c81c4b9c4aaf8b44e38d7b2979985e15f8b51c76ef5ded5782011287f12a312bd1ef30b3fef081a2e2b199" ++
  "3e60df315f156db655b5ddb207f44d66da2d2cdec20a289fcd9d3d2568f2b6c1ba75a67a266cc32f45a8d9c9495fa865eec2b29869354ff83d68" ++
  "7fe501cea95980a84ca83019618f803cddc73042f3453eec3c04136a04d74e3fe94f4174aaf7d61a6d06d5567ad63aa4a5ab82c1b95b22c69371" ++
  "b1c590a29513b0f0951d268bfece144d87d4c7cb28fa558852e076ca922f6a3d3fb995ee4c4d1ca4cea20e5129baee294a6c2f1c3e002cb232db" ++
  "94012658f7888477ea9f35b3a5ec204754e0096f4a4bd6ba6a57b5c785e1e73cbe5bb9ddb9a7e6ef902ec680ee8aacb49e2525d29f176886b546" ++
  "eea3ade85b1526b920a0f4ae7a5000140324aed2c70f56ca2c57a4dde12b12b6eb5ed81eae65ba311c1bc5623052a02164374d0081093213b0f9" ++
  "6f8c631a7b9e20270b24552e73e4cb5b5456c5afc1c1c4cca50c37f8eed34bce938508c3f165d9065da718e674379c9405219cc4f94264eab119" ++
  "d9f6b0d226d1bdd7a1b379baadd78042e9867882beb500317472dced0b50068931c414b1b380330969188455c6f95ba0d1b703fe53672cba3c8b" ++
  "747794de89cd7f83f6fc12f29a69733509f348c470fd653536e526170fa7924ed48f2650c2f2d2529edb71f0966258b942d72d19fc21d797d5ac" ++
  "6e960db74576bca418838d484fcf65886268d5b18c3aca9a95eb3d7679f37cb6ed138f3cd6ea7a29d34efd617e61b2a6cb5f3d9a33bf27b25f57" ++
  "8f1c79188cc495fa33b3fa56d99c3b1c751364cf62e8f7cb60038a7b3a7e5601f8281e326d197ab79c9cfefda0d4b86a9ceb14a686f243d7324b" ++
  "432b4ffa07a7836a3ef426397d293964cb112a4205fcdd2592215adaa335eeb713ee852f2ef7522579b74ff9cf2f39e607b3b8ccf4c8607a86cd" ++
  "368607dd27148548a7c9a3c1a5b1b190fd98100d6a5b0d42956a4f2e020e72e9512f5c8a815a8d1ac548a2937b3d6d3e83579d29cf640567ad0d" ++
  "1672462f994db3bb57bfc621b775622ea999058791af1b580206877526660aedab346a5a3cd3b23221fe0ed44d7cd0f65d959876ad4a3fed6721" ++
  "536eed55fd05d53322a9afb637c0ad0abc1b184a3e65fe5ff8edea869c31876ed8f21f32597daae483ff6e2d0f41ffedd2b7ae377033a106244a" ++
  "dcb845015692aa7a1d14b3f7bf37a3b3baf870eede3550be2c58eb787832deea4eeb49ae4a32c96faa5e7e937def0ea54cac9efd9967921a2b7a" ++
  "81da964167ff3b193fbfffdd524077252efb2add40c6ea4f2a5672853dfeb264bd86c3bda759957cf4f25fc312171402c1426ad71197ec745011" ++
  "7c5997a0fb904d2958510ae9235af2674db2187e221d431617a6e6508935f4893a7321a9fded0103e57f109007276622f581cb7c7c38d1fab79d" ++
  "8bb4e37a0d6223deb2df3b3f7e8bafc815eff839a680ac4190f726577323fe9bedf8fc0954789b573d3274cbda4a2519839e66e4900fbc918b78" ++
  "cf588ca762c54ec8c8d1634eb0516098145ff15019cf6b66ece0ff4f12ab9d16a0928e157601a418e8299d999842b4953eb7c2a5e5a5a16d6f83" ++
  "a360497f5d3d0a0f24da2f86a3a945ef146df40f550ff2b83f959289a848b1ba72123d9bdfb69bbdf2b5d88110f8a87f8a62f9d7fd810cc6e563" ++
  "cd78939a7b915d3caa7ea17c0b015e5d2fc399150ff9c4ccaa75f92b696670a489d32efe0ae5ace2c1c50710cb8af4edcf091c2008adc5166291" ++
  "9c876d6789516d18255e2cbde892ad10f8f4c3bb7cbefd697484e3b7f99909a70145623172b20eeb97828ac10051519ab27e67d7adf2df1420fe" ++
  "b06884254ee21ad04242fa5a02240ba4c9eb9c509abed798de9cd77dc9b0206032db45c958ca504ba88b615f0cb9e210c875309b8985faf273bb" ++
  "579e036140531516a8ba51e759b91e9af1b16dfcbf9ccc78d95d3610f097f4b01303265edb177d88b2f1f5f43e5016860c410c0a0cfe5448a85e" ++
  "a79a24d04db8e6035ffd3af238b80194255a84897d1a9d50cf1b918b65f46c4b1f1d4d51f21b9718b3868be236da51e6509638f4e769e9abfc46" ++
  "56922189b54b8eff1ccdaa391e47194d4e5d2a2f730a4281d75a6beba6fe73eb1f7c91e35bc7b0abbb3903d62ac21902f615b7ab71a42f7e9fbd" ++
  "2db93f64ef168097b49b17dc6c56ede995e71cc467ec5ffa2a6f62f2835a08009f0f403692edd35cb84ad99f706d82c93ac409954911817039bd" ++
  "819c9f6a41b33d167bd996ce09ce40b719fc88478ca05fd9a285e844af44cc3ce70b65b349d776b389953ed21afb22007bb1a1a09f4c43fe53d0" ++
  "e1b1a3bc76e9343aab945feaed448affa090076791d72917b655e4c70b65c8bdf1242bf1457226394e4d8cdbaca1ff442790cc8e8337827f74d0" ++
  "f5c0554927abfd6b3b60fb6cf48cf69365b4c5b4866d4b8ab34edd93f101479dad4e252792485ce188b3fb68ceccde3fd6d99ffb0c09947c6cb4" ++
  "9c37dbe732309ffb204bce8f774cee2aa95f5da90e4e709057816b20ab7cb392867f427de3d13893eaa840d284bfde376f6a3506d88e68c795f4" ++
  "d3fdb84036fa9174490fa7e7fd99acd23e9f5e60537d09c754c8b24ff98d1a322a8b58a1ff2e015ca443c5277597964730b8456f34fd8afa6234" ++
  "628e8cf7bcb17678fe1e2b2f81698cff660df766a6aafcfeee9eeb58fa76a7580b9e7f58f828b08169f7e5ebaf467bbc8b76d5710d40986034fd" ++
  "82251f3cbfbff7d4218ab98fdd4b0104b9b8bf6837abf9d953206202471f3617eb5088badbb22d0a2e62415d1b86b53242cb327fc68d526f0bd2" ++
  "3af80e5d4f8a8ce6784b479122ef1b1423d163c402ff3eb31e7472f7884194e804c0acd04672133c3a46507845541a6374a9e4afb7aba1cbbcb0" ++
  "5993ffcf79886a32b32fc1e473c2d2f4a28781c2c752f9d7439c6d593361c3110648a657303bb6fca1b21dedac3298ae311012b417e25841d513" ++
  "2558bd2b89d0954f95144bbb708c441ab4f9db2d648452c530bf3b30f93fa5e32d358f6b1d36285517de80511cff058a035909acd01c14a91552" ++
  "51ffb721b9a056ca8f0d5591ce719b2680e49236e48acf9ec1bdbcd7ec9dcb3a06c28178d20a2195e20b679aa55c0d1da3db6449ed4e2fadaaee" ++
  "c0662b076db7745d04b9b0b4059c9095602b983882679c0ac3785ccda7164092cb7f9bc1b2340ae4fb17d9c4b6c16cf94fd71b22b528cf111ab7" ++
  "70a449ded419281cbeb1476fe7b5c4ec42ad8fff1f60f404e33ec9eb4566782d5d5fa7c15da08f96a2d95d982e1e1082ba0858c9254c38979f76" ++
  "a5a179b5e75be34b54a121ec6e91d5d8988a4651e2783cba72b651ed72ee6f54bf8737eb74bab2ed465e93fd826e6231c7ab0bd29b87e28fe56e" ++
  "40c6ecf8efde22a96ee6afebad318e6d78f0e87e4bf6546169bf42c37fa92cf884d411fab085b98162759c754ff6d2bb4cb9f51629076acd7baf" ++
  "8c3ec71793bf826dfe03d3af8123e0502ecdb2b2aa0de6dec731f1941fded3d06b47c7a2d741f581f237821459487f159855588603992122b0fe" ++
  "f2c8b80252b16ec5295de47c26178f3a218ccf8afa6b109f0891117305a3eda824d569b4df892bcd05d4d91d895fc89451987879ce0a8a006491" ++
  "b2dceb00c863322ad25b3f3d5457849449cb2cba889179e5c7a86f5971df1d40013f0270984f318e3c3a3a83aff36b6a4c71ec4ba3271685e4c0" ++
  "c31a2a4c7fd2167a675bbfd20f0408e1305c5562e10e4f0b1d8210139d72203bd52c67680db562ee9e445c19f6d03b804065061688fcbb06b9e1" ++
  "f05c75108973fc7a9bebb545de5eb7ad3f4573259557cf892500299bedd7d3480fca516efdca7c2a63e581fe6ad1b4c737055faedd703a30d3f5" ++
  "a0ce7fa87cb136c31dfa2a9fc42442bffa0a30a32ded7a28e97049db47221b933d7af244514a620309ebd0c12449319e48073b3ce49be9711f8b" ++
  "b234707cf47d021ce8379ce4110a0afbec477f07e361371961df67770553259b939b39379bd50232bce1bdc5ed99640643911bedb36195f5ed4a" ++
  "e495bef0db8583ae6d74dbb3623d72742bf473ff53b3e61e"

def rustKatZkProofHex : String :=
  "f905000604be03351d73c0cae1d5e8e0efc783a434e52ec21d3968cd5138cd2d3746f436d63203cd37ee63721e388248fa38fef5adb88635c922" ++
  "8990731f2fb2f8c5c2ff541aa0edec34249eee0250688d24826194f883560e2ce63d6116a81ce5a4561ace68eeef3b05e452e45fda16c16e64e3" ++
  "a8de7b43e0d932a8075ce3262a19903dad145320ba2036006067525d45689ff8b9413d1fdce906dc5fd3c0a0890d9547e3ad349abc056e280054" ++
  "db6225d4a5ecf2e4526860c3bc016005effa691863b11c30e53c33f7b588992c1f1daac7255468d8c84df108bb9cf873e43a4b7923a1be7bbb42" ++
  "3ef7ccd15a2986be2bd29a4ae57cddb5f6c9da97aadea4f50cf82fe82cb35baed2789a8d6e9c3fd3d02906cef47375daf2a552404b8d38d498e1" ++
  "8ff6edcfda5a90a7476bc14feab08695066a4f42a82ded779c6594214e43caf4cc38183a565fb00a1e118972744e4c747bb38febfbe03f224897" ++
  "f4b58bc544d004d2ee7d71f37869e3489ee8b575298cdf78f2082dda6870479671102ea2d764c225a118956645137a7438b371904f909048b120" ++
  "f243326ae1a537bb93a05e1de45f040df6e17fe13708838c9def8189a482569840b6f70ae0a8fec5f854c4e9fd476950320ad1b75b532294a3b9" ++
  "f81a480089f6f8b2939ffcf054a96538d1b132b08a5bd4f893b8c3192000000000000000d718be8b02dac92c13313344c56643efdaa223c92b3c" ++
  "e24b092bc89030604a18bf44fa0cd6910339a4507f5d95cc2e52a293e299a5245fd85bc0abcee80e2c9a2e218050882ac4846c374e6f6bbded58" ++
  "1279b4ea9b848f67bbea8fb91873afdc7ae7f25077fd06c23557581eccde3da7c5b0f8b078ebeb4dd7cd0b97211e3010b485ee65a3e2890cf893" ++
  "20740b3cc7c630c0b4862fef3c679162a5bdf7f3da413757825146b661525dbe025f269f9e653140222538ad9e14da495a3fd125467d244f9716" ++
  "b1032a9fb05a63771b85342c0188d68b5553af82e14f9a064a860279a56867ac259816aa2d0e1cf4b1a5cdda70b8d8d84d0ab641b0a2ef42914b" ++
  "766f024fa235e8b5af40d980f1be6a2e34f6b1876364736bba20c9f86ee2d1a0268fe9140d485616f577f1b171b1a39321427180be65e5ae1f89" ++
  "56b555168f5f3fabd4b2315ff01a62e9c355aa59ceb366146977437d7637d91bdd2a1a76725985a1dccf1cdb5e2acf0652d48f5c6f2089710832" ++
  "71853ef800804cb375dc531015b1904a7313bb2bc1e81c752e9a5e0145ca54db9366ee8e08c327bf57dea2c1246b6fc7c0b1efa27157e56961b8" ++
  "f914f4482bcee2d743f1f7779565929333ea03407f791b62cd1cf200fd10ff56965c0e2f99c4911b71a832389523d1d0367e61dd9975fcef8914" ++
  "e6501af7554011a8519527c0746cbcc302dbae0f9607d86dc05477b2e66530a7f644619ac8ff5a1157d5b81c92c381a08b7d09f4c436dfe03826" ++
  "b5537a87ddb3bef355cb5f529d9c54e09cd77c539609b3f31b9eb312b2f2498b26204b20b99361e7f919a3c406162d5fbda05a21cb6d2492b3ea" ++
  "e1e8436909a4ff8e937fb33074f363eb64c3255e611aa35a9d13e669c89e700d20d14146eba90167a545ada8de6cfe1fae32d71549f0439ab941" ++
  "b8cbd3c81332dee0391744066bf3462c8b6db0a1b9352b218a02e1871499018ec8c57ca560e5621a841ea151c1b80d88d11392719b088fe1d79a" ++
  "23c207db4504a868114554aa09fb777e622eee7e7e1713e6738071ec02d0c14c43ccb348519c0476dc76cd0357d0172deb43a3b747406a8827f3" ++
  "9f229914b04ded486b963412508edaa94397a651449dcc9c8e12304ab16d513aa99b8f831798a948a8bf3a56c3b2d9f0aefe908a68f4f20fa44c" ++
  "f74726e530a74630cb1e52e13a267ee9a5718de52b4503392ae77aa61fec0cc47004712de4d36f36ecd601a6e82c3dd4884ea7dd72c0c6dbc7bf" ++
  "e1719d5f008ea7dce47c33f420d077c7cc1ee82ca70c1e172a567c572e952f525dd1d7f50f9651b7590ba0c38307f495c32f74d4617b9d1b2b80" ++
  "fa8b98a67bfbd3c4720d35cadb2bc19babc1e37247e8b1e950bc24fe76e157725076bc9f46cdfedbe9146da36d34d6712e4904499270adcd6bf5" ++
  "9dca394d1299fcee1a1b9709476144662df4e36bbb26e94dd13f68b9152c754beae29a5025843936eb624a3964660d244156348e93d12b49f2e7" ++
  "b34602b995e12eb540ef9ea7a6de94b59e4a31b462b9119b2e9386d5c9315a5a9c529543acd8128fe304e75797953df384df6b3e88f030fe66e6" ++
  "f4366dc0b56ff796ae112a13d21326617b1a80d3d4f183b8e7ac55e4474709eee5df62b39c7e7d6f675dafe2f5ec44a6f35288d68393101f0bce" ++
  "7ac0706ba8178decec868c9206b9e48c00f9f108436e814fe4df8e419c8da5f2fc997b0a82a854bea66fc897d057a2d2d7752f9f01fd4a02640e" ++
  "957a0f6f6ab9ab41d24a16720b6dc7557fc57f758749dff1e360173a21a12ca6e12cd2f599c2d72417a92923ca51ea8c6b360aa30d8a3019c77e" ++
  "cca79811c9fcb9c0bcc8e041c1f5f5838747616692979590c8f942e605c05e01edea38df48968e4c0d5170d153d7c42cb59ad4cbf7ade0e6da2d" ++
  "ba0a2baa03b123f68632c9946d2806e33a17c7b802990763b0671e5fd95feaf07ffab9c1e53cfeeb6c48b601eb924e8ddf5af61b21ac78e06720" ++
  "939e7cfc526bdbf216c637e230600923f8e55290a272eccd49874900000000000000de09743b92bbbc7d955fb0ff169b4fdd658d1e1a7f8f9215" ++
  "f78c72e8f55d9e3248e31e832dcb3fa1517d0e72116a4717f6f129bf218421af9d302a18a6aba9552004c3b76a3ae54c669a9a78f7ac651361c8" ++
  "cc18f1c9c9a46b0d35e5c749853029fc9123b1cd65e9a05b982b0d7159cff801b044710173d4a69d235a09a862486342907188fae4a4900bebc3" ++
  "0917cbd4a941c0e978287861649989213d6d48ce10d2685bfc78dbf9a976be5fdf6e1631958a8dee9ee963b3d79a732e3561513ed8a02fe42e6d" ++
  "89d896ea2953b4f98d8cf7ee9a1decf6ff1c1b58f821f4966d5d2c647f1b0968581f2c33ec9e75c6d9070e1d0539cf26fe0599ec551357fc4722" ++
  "5d6063a5b32e30d9bd478620cfab938ba45f295b504c6fd4ef5fc590f8d54860de8d4c59b4e18079249e0685062dfa06b94276ec513a5ecae47d" ++
  "b08ca258711a6e754e3dbe7eab85a69084272770beb69f8fc5b3756e9b2d5f33c1da4ca7f47b4afa4698711939ae8b54689144d4b3088ce71957" ++
  "84aac5706fa007f574fe6238eb6bdab183320fa29214e60723430da42c88c93e54bbc9f9b55ad20857cc1ea398dd1cc09599c3b106a5de2671ac" ++
  "4680a66c636763b4ef606196a9ab06c9d9c6f5ca67a2067c8b14806c1b0dda8583d255d0c2b4179ae8a4b644f01923d991d817f38ea95bdb0e19" ++
  "ceaed5a46113ca7d4f398bc11d7828631fde13d7676ea6cfe77258f011661e0c0c49b42b8c47b36bf83eb2544de954a046fb71aa5951a754d1f6" ++
  "572abbc659951174d4b9c3f422dd75befe240cfa2da2e852c67ffd8c5bcad6ea8c39028f71c31e76bcccae9d6f0dbade4e93687ff25e8041c5ca" ++
  "5c5de183877617f977fd04b19ddc933aa9819982c27dd1c4ff03f7cba42d840c658d588cfe91b8998673a85ab547f5cf30b6e804b64ca3b67a4f" ++
  "0dd2c39dd6eb8c8a366339a66abece7b261ea4969935d847cb939c07d90616de9b657f689adddb9cb503309daf53f50f430f08479a915b2cc67b" ++
  "d3b9592fc649edf1d9eef0206d6701cacffb361f50554eaaf6897a38d2d34a415313a76853f406309215adfc899e7eea691f8f18f0d5b0b57f03" ++
  "eace56cdd0ed3008ced694ccf2737c5a6a372aaff0fe1a614836058d30b0b7bd0555e73ad6fbf0743c690176994891842d34c4fd09ef126bb5b6" ++
  "ad08684d408c311a1895341a51db0036e43b51403eb9391ba8d165dac780d897c20078eb6d49bb11625bfdf069165c572c665fef66875fc8ff76" ++
  "93cb5f7234de528302e73a4dadbf40b82c29c152b0a90688b669658e2269e313081900ca31b7f546f775b61a3fa1c1a8041156000414d7a0c83f" ++
  "055ca5026adf081606ae53f4c103a10d314c94f5b875679c550728e5b26e0c4ff9995f8b529a0bcd021a885e49829815d712bea680b40a67ceb3" ++
  "443efa531739a57f6e50c1c91a00a4dc9d2ef1f9e68ca4a365a4d6b1e31c1a5f5243ba43474eddbccaecb69cdbdd04187eb433949b6d4c93e5f7" ++
  "747147465649e6b1a45d74cd3ecd00186052609661aeaf276e81fb30bf91d07b6e5d2cef5b2b70bdd95dbb9ec1a8851206a3391b9ed855ff17ac" ++
  "165ea9f65e9a08be135bc6463b4c1496885fb242bebd839a971ef1e818337c478173658b066032b7172158b29e027c905d683c4731544ac79ce4" ++
  "f4f696a931f7a620ac83c706430d1176dcf993b3579762c472cb1ef6721073e1628e79b29043b1a8522502e2ce37aa9dd709f436222a9d2e4d10" ++
  "1d5aca3c53f0013687f620636d9199e18159a9c71477680e668425365f773c5a5208fe283bbf652991c5d9edbe498ea2878c8da08ea88e6e7676" ++
  "4e85f944806f9b1d2f0b3871e40fbc3d080d4481bc989437d3be72dfa524435256371a7bd6d6b41806a6e9c746b885444b57ade62240a41228a9" ++
  "3fe2ca98345f1dab7862fa6dfdc2bb61dd900278a02b391680ac32fa6382ddb87e0d22d80be5bed1515d94c525d5103f462d5f8e482151e8f1ed" ++
  "dfaea6acd865670e59877e02401def55c209ca62b771a0da74d5ea5013979fed4b52a23438e4128ca4d36d86f60fe073425b7692b9e73100386b" ++
  "7a777c55a97fe6a10df296e6bfbbc778f9711142a98c738b09f7e7323a0581f474b0132c951b738ba9a5344866303befd72eb96520d803bda352" ++
  "d5213fb2ce8d1948ab3bd2e8d48b4cd8baead2d75726b81eb2d6e0b5ffa154172b892236a6d42f2f9c688b4f983c5d2872b22a2878e4ba5a0629" ++
  "af07511be4955cebf7b6c2c8b12fb64e5c896a513af7966481281ece4218941db5903b0034de1057b8786d78fddeece40696de39a76a9e0ceba3" ++
  "e418f41a6f4b0693e66f8305aa1ad34496541c01715fded5dc19297f7094860517e65c49a39df5fc7369f26fa6bd8cb2bbf20cacefd12cba8187" ++
  "898ac14ff5b02ad0d9bc34b8be5daf6c740edc9af86ecfd4b47e1ef6467f13eeaf2ce27b902390157bfaef801da5554a24cb2fd21aa449ce3e6b" ++
  "e277ccf070083ba1c201233b272ab102ffc5421ad7e11d06bcc1cb62d118f4fc58bbec30ca40b02f529c9e620d900ab7ec84963fa0e87c2c1dc8" ++
  "202faeeb21323d6992f1e852d562997ae9ffaedb8b9f52a8c004efa6bbc74a641a3b7f25c2ec138cfdb17963b3c7ece5892d614390a62ac23b38" ++
  "4ac1bd0ee709bb99cd3ab326228cb1fa80b707f8d90eb89e85acd1a3f92e6dfdacf414c60642d4ffb8d24a3cc749780d23113f7e475c4d1b90e6" ++
  "158aa633cb09dbe460e7207878a83edec2e5791fc5749383ddf6339f15a2470312edcbbd7df04e43284178f73ff6992eab97f65033289e23c41f" ++
  "4958a73745b6c7fef9543a4b4f1cd574c471a76704a45c9fd8d3b0861df4821f86928b3d6c95ea400f4c0908ad408bbec5fa71c156dfc32fe303" ++
  "b32d23a756c7db4e8e4d0c3285d376756c81ca1eb8878d2ebc3b6087f9c940f965a13cb30da0df73d2f025db79635e1613c1dde39088c17629e7" ++
  "4ef018c479c5c39eb4e7e24d5e51d6590b9fb012c405cab7b69392fcd35ed63c014cd142c8884c1a29fb91a5709f14383741b625ddf58c7d7a62" ++
  "4d5b628a001f82a6552856325e87bb69d5394f9df6a60ccb2952ef2dd37465f99427be0431c70f0c4d56239980104b844226b6ede9391d3d8017" ++
  "fbb142cb2b8d0da91fe00bd576ba982d9d06fe6e7958368294cc34262b540c470479171582da10b5fdde5bccbcbb54e1a45ce3012beee724e942" ++
  "3edba4ce678af2e27c06e02511750f130b07e597fbe4f900278ebc26d7a534274dc29178b2730cbb41268c8ed16d3e135bc27575d97e0862715d" ++
  "bde829dc2f801939357ea9bb9cbeaab9b77822f49473ef3cfe468f3444606e56d04ccad6c5ab51416a21121beb2821b8a18c6716457ec830e474" ++
  "8f41da785e8c6be6cf3e8ecd8fc366208424f3cde15094e1fb5b6e1bb244877c668c8b1f24dcb57e3bc133de2edd8f6e6470b9bb2cbcb010a3f0" ++
  "d0ee41d8e43e735c7076e85a348857c18bc72d43f230297c20565231db8dac46070fd91a9f99f6c09f4a3a19809431fddc6d441c9fbc28da7eb8" ++
  "6b977e6cf5bcd9e26b4ef6ea97bbaa599a03a68173f0ad934010f362fe768558ecffb6125b3c583a62d828f759a6cebbd62e8a4bbfaecbe72771" ++
  "2a38e7a1f2084e622a08c780e139d5b34285c2b5375321c7af951a87ce95e7d4c1a20d87c3d38537d643b28cf10766f380532d1703e02e59a463" ++
  "532e3317e5d11462c26fe84fe888aa6f5d272c2ce44d3f2f6c30f8e1539426872b36a28c8311bad1f94a0b47c906e6ab00fb603df146b4906df9" ++
  "c973b8613047a5464213cd627c946f353a61452cfccb68c29cb3aa7313d0fd6b5d54800c64468568e2712ba9446b64fb71cf6e3802c403e20044" ++
  "5353746de11b5ed9284b1d443f746a7c7cbbe2fcb7f43d12b03bb0f9fa017cf061f592af2658b8aca523b8eaeab06234b9de2b8119887812037b" ++
  "386be4bb8c05d06154000990c42d779c426eb30aa23e0d59aff0015fa6063ef2ab02af03b4d5ecec6083e9dd490314b15f903d8f045b1fcf3f77" ++
  "20fc1c642398958fd6c4b20f7675edd88f9aba98cec3313723d95899e189cda4b4f92b33e13b26294277d0440f7bb3e4c00fe5865a74d8fdb007" ++
  "786a48c1ce14cd45e0c5580dca4c4c5e65286a821ca2fa04c188fb7065f28286936135b6e509ece6cb0f454e25a5f2f164fe285fe924a0ac3303" ++
  "8c81850cc8cb46158de72123077e866df511938c3a98826c313092cfd73e28f48e955409ca4fb036a39e71ea73badb8ef70cd5a6007310f0d78a" ++
  "6a193ffdc1f94b32f041679792945fae34eeafec69ebf2474edeb2f1def30cdbb9795e3d5bdc57657aca8f4ab334a6e6d8b8fa5fe8be20a4e18a" ++
  "bf177c721f3fa042078bc181614bb8d5cbf4cd45eed30b86304ec5bb3d2b1f4975caa41e154ce8710a9856741e85aff293b47e22f6805e93336a" ++
  "1c979a26379c827b4f3c103e71a1bd73bbe211facfaa15b69ef897a48dbb358f5cdb4580fb2a3a7ea29077db9eaf1fc494fa8b0b0d88dba574b2" ++
  "7981dc5dff5c7f871a2a6d77195173bee512414df217d18d5b937c17a62d35411448c265d9d75b5cbf3c97c05c416d58f13ece1b2a0d45afd15d" ++
  "e04203abd28c69bd29a8bcc242446d485b4fbcb19d9f711f86a258a2245e11b4e01de7ee2498570c8ac4c6b22d7ed812cee8635ff66a4dc4c97a" ++
  "746d3055ce52ee30a0e8795f1cbb43b7ba24898c451152fecc887ca8eb559ef9622d9a40453211722702ed737e73e542676d40236ed518885bbf" ++
  "dab0637150f9fdbbe9f613113924a796f75bd0d73d2a2863cc6b2459aa43c1bbb1d62dcb5b576b25462dc73fab2f7714f44ee4504ed78aae0c02" ++
  "4db6e49a09854bdd888f564c1b7adc485e7d9e780cddba7815d830616d8f19dd2d3a64770da65a1021edd9b0c2719be1ea8fb1419407f7b15f79" ++
  "5e0a74f47c6b09224b4e999ee52530618ab79ed16f8495f8878c2a5e496ea5227b1b43db46facdceee068eecd485c64e88b71ab5cf94510f7603" ++
  "b560e9f709280584bd0579540eb164fd46fabf2cf17eff51223c57b99d9a56834f174d02225229c58adda65b5d8757d012a1bb662e60b087d2d9" ++
  "03726cde7e4350db1242999889760c693f0d3bdef01bdbf4f1b9c5d2b8aad2a94700d8c7ba1b86e970333ab1ca2ded964e6560dabf1a494fa258" ++
  "dc0b54116f400e9cfa91f8cb570f347cd9ece772cf9aa3164dfe7acea50ab7413e2576e241f20ab85c5d61f38d8c18b5b84e458aa2396b66dce8" ++
  "be6242f9950cfb063fb16a75dd68eface97460b468de52b7af4b432cda6edbff51ed0b073bdf5466c0575a706c68e405e6ed6e43b851bc1a9c6b" ++
  "351ce7c5eea57be749a34a4c07dd2e03066bb58d285e94e3dba37d4039530d881360a4a971a629237ff7a1aafe1f993ba78b27c68332dc869bc6" ++
  "c9a8c72c73338e8460f0e123f68edd9831aa0933f9664245667dd2dfa66f096012f4e3b50c9c4edead4aa35d897b552bcc7ebfb5c58b7c622a71" ++
  "72c98070c76a875e989474e1c622078b5c815dc8cb2f02cbbd586b84d6287226edfe2108c18d564deb98d14ddf3ebf91ca9400f45615b5fffac7" ++
  "718f0b44f4c11d33754279e2dc3d6c0dd1c40ae321ced13938b52cecd128f53fb3aa449da2db74515379b7b3bf1fd02fc957ee89fc85af117d4f" ++
  "65189469fb835924bf77d63b451e0229a9f82baf12e935aebe9d07b3c48dddaeb87d18dcc785c6ef7d0f39fa164161421b79c0b3b359188b09b8" ++
  "b5b0a415d24541567457a803961d0e2fcc8cd210918bdb55ab4c37c846362f006d832b4585a723e488ce45cb201d75acba05bdd9152be7d885cc" ++
  "5db93d931debb671a6a4a640d0eee8a6e3ba87823787936f3e4255ef554e3d69963f22a8eadb20dea023d1aada28922f7784368054df6e286dbc" ++
  "35d4ce82b04c28a0f0f166020996798cc96457b8d9d858e7954fb25cf5f771d3e467e659df11352abeb24a87f63f4b3fe893a6b9b5e0537d91aa" ++
  "b036d66a366e439a17d2529bc1c2be949e8a2fd02d77bcd51ca7016a842383bd0f105da23033daa8af98cdb81312564cb8725b3067ac9bf44f04" ++
  "ee6d523cb5ee93d460c101d04342aa266ca4c8d2c779f2a9db03d1d19bbbc1181f49fee1a2ecc00eafb5fa93a392c613c853000076570e97a13b" ++
  "51a7d9074bccac8218dc0feb897d4c77e5b336187ca945b3312f40b98e5a6a54c71134ffdd37e2ba1b3a5e2ea7dfa7eb0423f44e6ca117f4f02d" ++
  "5732654b0f4cccdf3425a5c5b49d513ba7882553c9eff7243499960d3738d03b0e5fb8a9d0ae313d048006e340aa93e14a98490f609f7a2d3540" ++
  "8203611aee3a1d3284d8b8e5747e470e0347a4aa1be9e4cb93c49371d3509b50a8c6cb529f06a636ca62b9d945962f126a7cfb431976a963e6eb" ++
  "d40000158de1d9a986f3ed39393502e87ab0277d37aac7719a46bca03f3607f4cbbc55e985d710ce8e6ad72e0369d4989efa16b0a24838f64520" ++
  "bf2300a69c221b64d506cbdc8ffcf6a8cddc915c6b5075d6a3ac4e00067df67df2b56ca0740e7fba24a8326321bbef6f2a48256609346f013261" ++
  "aa9d774738e8a833c5ade3f22d280f2ae75bd900e6d079ba3177b2f0079f2d8876670e63f30564135f332ab390e850215afeb450d4a195d6d4b3" ++
  "eab04b75cbcccf1fd886246e4313c4e8e190c7723515fbdbfc6be9463b9aefe992ec5749e80ca0dee21d3df0f5f387e8281eb31de31709f8e285" ++
  "14091a5b4ef2520a80597a52fc8646982363c33d8c02cda3486245eddc40e50d4761e9d589f4caab726e826ee4283d523b862ae5209719e6a918" ++
  "12be3609f4ec577e958d9c7b2e686a81f4d00dbd1020e4c3404622114683ec0f2f994e02211b74152a94a884a3269017974ab64c1af1d390caa2" ++
  "baf4735c20d3e620d6dacf26d3f91af0d6cba8c7606e3f9410af41b6af0c2c5541a643c7143113c23c9e13810040e60973510c2df76951424195" ++
  "eedcc8a4c47e676ed85674ca424e388c1a161831b9c503bfae325498e0764afb148d26f100cdfe0b38d87326ef0588fd9f2ab23fb32b100edc0c" ++
  "712586688a59ac01f266e049a49cb6040ab12b68abdb69f546a5d04326ebc5b73a996cc9f3b94c195803ab75c606fd09bdea337cf8f1e21a7c18" ++
  "c675ab046ac06a437e7f0ccde9e9afd33a89f1e2173c73a939bcf596162242cef05205cf329c3d54e9476e8933a4031f3d5c4e2c12ccb9621819" ++
  "6adb3faf6098b7f337acb7edfe429ee3361154c3a703bac02870e6e65714167542f197c12ae293235e113c39f607f89901ec5f3f216b8b355aa8" ++
  "e657ef563774fdfc9741b86d1962e4048942dd5af3ea55c4b10eedec666c3f90e95cff1d48f6e0219631ff3fb92d5aadc2ae5031a51acad472f1" ++
  "303f060300e2a86157eeb2f149dc7f585ba9741d8a3b3bc34701802e46db51f7e1b1aeeb63d99e08e2c19af87823ef447f15b6d4640f092ac555" ++
  "9128079fb0984ef20d97ad531391100d1be42bd81bc653be5a97b071338a7052eddc07c51aacc9e45597169f46504c1ef490570baba3a4afade2" ++
  "ddd15aba34c4c74b5200d3a0eb2e6d44958d22f96048d5619aebefad281c80669c4abd8a828b6b1d82db6326bb0cc64284cac9403914be98686d" ++
  "3696af6a6e3b879879ac38b28c35e6b5f1e3e78cedafbee6b71a309a284e5463755cb44282623ad3680542981f5e05317201fa17ed5a7a96d849" ++
  "d366e8aa4678651519248aa1c7925db3d58e55dce35628a6c9de3386dd3d99f5b8370dcb714693707d57a2fe414051a6ae3103d49c83b999a699" ++
  "da9f3306cad620d2a5a880f4a9867b46c7147729ed28c747e42f44d688f485b8f9058dfa3745e2fa036d9a90019ccea2f87ae3615378e8a4061a" ++
  "a29c75fd5a590b535ecda7c77899d2e241fb4ee2ed7a6a9860ec00324040f3aa9533a47461a9a962a40e228c1081b446fbeb25dcea884f4c56bb" ++
  "1a5b3cd52fe323f1a06a979c5ad9c897f02fa887d0868795f9e91c2c73a1750b719e38719368910c9f85901c35903a509fa6bbc648ed996a9c01" ++
  "924034c263ee3f5580e6023b942bff202e73acbe694a9de3932f7d0b922888ea8a9c8f70bf1128439ccbbb22d8c0d18fb8d78bf87c502c8e1f17" ++
  "65563a8e1a158b6dd060b6cf666764a79fee56c2db96a22e5e79c592febb1a405a38766376b03c4adbaea5f66bef97c6297993e95cc5bfc9ed10" ++
  "d72866e83ee2170ea6831ac0a29daa67b042b5e5966eef2a1dad72f254b49a93a832ae9d14c63e0fa3e988c46dd517fb50b309bdfe9d1fc161c0" ++
  "3423b16c8652eca3bba1faaca1120eefad841cfc93ca83b7fdaefe84afb93758a508ad46760b4a9c5925f31bc847d0ef82d3b355b1775ebf551d" ++
  "2be9c522f631ce9d36136beae1bd4ce4a295cb8b79df3956923bf5eb1b967f6c24189bde61d52e59c9ff63d7e72d8c23b0eadc837942faf52786" ++
  "f6a79cdf589ee424b1b4b70c0f31cbe5f4ecb09a3d4318fee617d1234906e869e6d9d297c8bf5f7ae3f235c4ba2bcbd33c103637d2273f2f2fd9" ++
  "33ee72a4db15fc238ae1434fa95119e05ea42902214d115e9d06679719f6652efd6913b8fc0d3f1065e54b61372b32a705df2df985bb9d3b9f1f" ++
  "b7def553088d413ec2d9dd2f8cc04aeb1e09959f8c9173353997a87d20571072042828f5962319e8d0397757cee762bfd8ca3e3352ad76caf78a" ++
  "fbea622574d49d711cd2543c01350ef822cefd5522578db6b06f004a0c5105da197cb0eb57034c8cbc43035b1d3b47bdcbeb096973634c82123f" ++
  "8b14003f896b80ff8108206edad8fec81ccfa61c4963058d07d8246449bbbec9c93a309863969ee0c5b1270c91a85579b9a08ce67695c3800057" ++
  "55ce87273f2ab5795a581b3a5d759436f1ba2d83f2a5daf19c21a8abe1efbaf3b556208ca95ea4357e875fc8ccb4ba46fa7c9c7df81ef5a65e78" ++
  "c6564ab7967fd0268116cd5d4cfdc46f44028c065e34d3d0b7184a4d191614967da570a0008c4ea3c7d3d93eb8541657f02bf7c6becd129492b6" ++
  "831b44165bacc8d132f7f925a68bdcb9bb69862a80fc324ae4a97b632849ef2893f1df8b7bfe206920539fe00349f36a68f9d66de56cb41cd628" ++
  "7a692ef881a880b31fa6eb198cc90c5d7401a737aa34fd86822a962c15ef80f2fd3e49afc31712b9e1dbe209924796e25f04e7fe0e2c6ee90404" ++
  "241cf1b39551c18dad2469bd270a240beaacb1d4e2e2b9728078ada87ca676be466eaf48f19b1f6efdb156af7a549f05628275eba5a3ab722d63" ++
  "e0fee8ec3a0ec0beb23585a73b55c6c7ee2eadb9888ed9fde1b16bd22d89869f9c684720b08966d5142d093450e3e2aca7e633690c738eda1928" ++
  "5f206bdd0d990ab1160c5abb9022c26af700637c0dea18efd1453e33ac5aeb22199d6f5fc7f47c8b8b06984ea07e8d5871373383378cfa8d9018" ++
  "fd0702320b9a09f6e82860f303849e62fb4ed3f208c8dfab35191122b83547ccd476bd646c1e4ae4536eb3038a77eb5cc2def1120f1c7fd1066c" ++
  "61ef8427f365560d8d57091ee8c9d3116db755abbd8f7744288ebdc6fbf7408560f96b0500912ed79df075b204d3e59ba7795e7e80e5b36b847b" ++
  "82226a5cf99f172613cb3af55dd10dccc1f607b4aa3c98b3da7aeb49288d3ec440158d5c8b110b37b60dc4bc74f81dd7cf947fb04e55efc8c8e2" ++
  "e64fd8151144bee0822d8d0d8fa7dc91cb4bd1c54e26f00df6a97bc3e144f0090ad731afc1f736c3ab1e532b99c1919f6524c067ff177debbfd2" ++
  "2d4c5e6a228dea607b5bc7109d0272877f47a3cc76bde45454b9e00d4a7834ced7b46446f8186cf0b2519b5b4bbed23b72c844605f07ddf59ab0" ++
  "e2c262db0fd4681a0281caa5fd063b71c6e7d592f4912c1a9d1ab9773ded28ea83957c60097bed991acfb7bd5d7854764361e4080bfb65969b2e" ++
  "5ead5f3d0f59e3fd8f9b4fdc2b775cf8acbe0563df8014a87f222750cc8686d9791bd83acb6dd665948501298a8cd03f916ddcc1eaaf6aeb2805" ++
  "6106bedecf6a45a4aa860076bcf3f1250f032e9d91481bc4c7ec2036f964426319933c0fff2806e3e6c57e30232d6590e7dab09b36c9628a71a7" ++
  "a1a90e8d7c8b75489b46926a826b23aff64b4d0938aaaa9cb7c11a4831999675daa23490296ed2bc1348984a98d4cff1fef5104fd46b73763216" ++
  "2d66248d2dd94f2a691771141cea14c50c378488a3f2995f833a1b5b5ffc9f6a25f94fcec4c8499ca36f04d14f50f5a86dc6d65b381748178da4" ++
  "0f0aa78a4b76c7926bf440b16336e4e45d941be034da1cc75148214b9a0900befa2f8c5df65b254781961d6758701342cfdf21bb0d55f43e217c" ++
  "2e38e3fd7b508ccf799421cdbd7f9d3c0e26d28201337373459aa777ab797dc11f7706377bf0f8bf4d2ff64563510229fcc14efb368d3f6b9f27" ++
  "d3f254153bb29601fbb400101902c891ac66d2f479e08d17abbe32d27f97cf5d03843134a343fed526884fb6ae08487f182b90cd924d426681ca" ++
  "500dec315740905ac6027009db3ecde30e0403de7e8ff0cf4cf6803d6eea2c84341cd0de92f01dc3e3f876189a91fb3a41af9392525b8cb0"

def rustKatSingleTransparentProofHex : String :=
  "f9040006110356d0537d3b91f95638a81760b5c6e66d2e88406c8e96af8ea79ff7c22958c3fe70bf96281b9aab530b3eba7e59ce8672def34d69" ++
  "fc576f7c9e5d929d38701459474803bc0cf153be5da5cf68065a59506c05080a59ab470d3079e56ec42d17797c0f483610c9c0c8da124ee27a5e" ++
  "6a4984ba21b9ef49a7dd9c04b17fb44ea1e7c39f4211f0a30c3016fa55739e8705779db412c19595b047cc11e3e01838047ab2c4059f6c5c1753" ++
  "0540725b8373a3e22a1eeb055e1151517efdffcdc34182671fafa21a763ce02b94f53e27167276590c41dfd02213ec7551be4f98d1a4990b6b9f" ++
  "d4c81ecf1cfbecfcefc77bb8e9f816023c1bfcc1f42948b10d0c9f38894b6e320cb05276b6625c10720d79a5e200c215446e9de5870bbf056ffc" ++
  "c69a81b5b3c8a51d7db3da91b5654ee16acc69575e4ecaee2e6a2a34e7f5694541641d5ddfa0b3804f3eb48f9822aec225257b3c1ca02ce7e504" ++
  "9ecdd27c1f9ab6d6d521c03bbee0b1939dfec2bff290b5dd5a9691828526d0f5dcd9b1f5ac2523000156cf02bb33e768694c351ded3189ead1a5" ++
  "6db2f65bacf1543eb87ae53a479c8f627566deda801a95f5ca3e7c3cf407b877e7d2551dc27d0bb7896807c7da880b00000000000000e62422ce" ++
  "51d44c937fcfaab1d00fc3e05c0539ce1b580522c74f3b3e911cf8b1ef808ec73a27b01f56e5571c223ad63b4ab0a4f2052f203987a439501084" ++
  "ed8aa24de7418e34648a668630e8ee06ba5347b40fd3d84c155b5ab3bba232ae58725ed2f176a2b5a8fdde594ca002bcce3fba6e33c487a29bd7" ++
  "46aa2f9366390654536e5519ebe2451097177f752c514d78c3e1a8c5cd893c3fe102698d04c33d407301b9e35b9194f87bcee8989ff9a40ffa66" ++
  "f4ec708b78801fd80c9ea21d063ca884b2a8e34ad9c38302b9e35b9194f87bcee8989ff9a40ffa66f4ec708b78801fd80c9ea21d063ca884b2a8" ++
  "e34ad9c39303b9e35b9194f87bcee8989ff9a40ffa66f4ec708b78801fd80c9ea21d063ca884b2a8e34ad9c3a304b9e35b9194f87bcee8989ff9" ++
  "a40ffa66f4ec708b78801fd80c9ea21d063ca884b2a8e34ad9c3b305b9e35b9194f87bcee8989ff9a40ffa66f4ec708b78801fd80c9ea21d063c" ++
  "a884b2a8e34ad9c3c306b9e35b9194f87bcee8989ff9a40ffa66f4ec708b78801fd80c9ea21d063ca884b2a8e34ad9c3d307b9e35b9194f87bce" ++
  "e8989ff9a40ffa66f4ec708b78801fd80c9ea21d063ca884b2a8e34ad9c3e308b9e35b9194f87bcee8989ff9a40ffa66f4ec708b78801fd80c9e" ++
  "a21d063ca884b2a8e34ad9c3f309b9e35b9194f87bcee8989ff9a40ffa66f4ec708b78801fd80c9ea21d063ca884b2a8e34ad9c3030bb9e35b91" ++
  "94f87bcee8989ff9a40ffa66f4ec708b78801fd80c9ea21d063ca884b2a8e34ad9c3130cb9e35b9194f87bcee8989ff9a40ffa66f4ec708b7880" ++
  "1fd80c9ea21d063ca884b2a8e34ad9c3230db9e35b9194f87bcee8989ff9a40ffa66f4ec708b78801fd80c9ea21d063ca884b2a8e34ad9c3330e" ++
  "b9e35b9194f87bcee8989ff9a40ffa66f4ec708b78801fd80c9ea21d063ca884b2a8e34ad9c3430fb9e35b9194f87bcee8989ff9a40ffa66f4ec" ++
  "708b78801fd80c9ea21d063ca884b2a8e34ad9c35310b9e35b9194f87bcee8989ff9a40ffa66f4ec708b78801fd80c9ea21d063ca884b2a8e34a" ++
  "d9c36311b9e35b9194f87bcee8989ff9a40ffa66f4ec708b78801fd80c9ea21d063ca884b2a8e34ad9c34d00000000000000bdd9cd5ecb5e520f" ++
  "a864d8b5987fc4c5a88e9de275f60ee7af10b5138b0d9a099b47f40c0165fc79ff7eafb84729f3433fd8b65a0235e0ee2eb85894abf5a3a25e10" ++
  "1c86662f35e244638dfbc6d5c8aa17f09910abb16c6561ba9bbbf092e0b78d783ba37d58f5775a2bd41da1c4d1e2a7e7406592884ff11ec9b4d8" ++
  "5878f9c2a6fc85b08e9d8e165c396df7879b3b02ccdb6eb4f4fc65ba5a0acdc4b76f7fb2513771ed3e647b950e20a1fd5451da5878fb3b305beb" ++
  "c26a1244f9c54251a32c914f2b33c3aa673455d9995f5163fd059a93aba94ddca488ba28d3e6413dfc6b0e1a99244af38759456a240d021b74b3" ++
  "bdc2fc6384e17eac527060a6668017ee438c5c5fd5210994094781129ad0f0391c43933d04a0adb68eee8f5accedef20f298618bbea134325a5a" ++
  "f80fa7d7fd3131aee66ea7a13e2053a4e62e9ab032e41b41514f7f5b213f78117a49fd24f7ecc9531d39dc2541bdd36c52ad6a601fa6e0b90b25" ++
  "a717e263ae99ef2fd702043c3e196c1530b1c5004313410c6f05b5cf66e571d023cea66d8eaeaff96bfa85de9afbbcbedcef88c667bbabeae031" ++
  "cde1043f1017816c162cb61e8c3b57f746c13ccb86ec24b272471a40192fbd75a043e660c99b59d98fb2aecea51a78c673531b38e3a5ec932797" ++
  "acd001bc4970e8af8b0170c1d5cea20ae5fa6834783b3f8b3356aaaa02c17ecc85cc58f2a6b8c5136ba115d95e5d1e1afe2ec923e3aa2af03bba" ++
  "35a4351a1513be4d45433fbbe42e5617f9dfa71b3d75c64d50dc1286716eada82d3c73a64a924b3c9890ee0c27c6c90f62eaf19a6e2abf31bf7d" ++
  "7dfcd0a11b908d75c17d484e9c45afef43f21878d2457ce1b6223200d3de4adaaf14e7c3e0f1a00e5d1bc3974199afb55049484bbd7b93835804" ++
  "dc83c695fb552dc193b54351eb8aff1d2059edc8d9ffeaeabac00fc52214a29eaf3fba83460ef99eb23d4ea8fe6155eda75406064b446a94b0b1" ++
  "f0fb2e8a867d95701f096852c4dd15fa96568d55b1e7ccc48eddbcdf7efe5f8b79571a1f48a01c2f8e641c89e7ffabe696b5c4731ee5833dd249" ++
  "7b10201fd3dca33ec0b1b4c8f1995af78436726f32539c35c4efcbff4da69064b80192e66c62f0d6595fd8a93934598d4f3154fefbe2db298fc1" ++
  "95e17263f5e27d1c8478a59861ba843bf3069e687573defed15c237047e1504617ffd91b238923a809c04c10ea3a2a9f500fcb296c997710e5c1" ++
  "7a045cf01c0e9b7372cfbaa52623d18b4b664bb387f5ad60c4b0adbf4c7068655e6497d76ee22c39a43f016c60c7ef28c36e4b08dba181caf77b" ++
  "7a807c80aca4256172cbf8e545b59535603166a098b727276a00bb7257327b5c974f271b899b551c9aa715101e3eadc24215673459d76a4468a5" ++
  "8e2c5412c1ec2c9d9d34e2f059a6a943ca76b48480e2e4e0656a23ed7e620c519d8815643c758b963381b1d39e3cda792f87a533134b42319c8c" ++
  "dafb9adfaf1b2a8812d88233107daa13b88790d1f28c925bf3e7958591e6b1eec4c2cb285b68e5968705b18162fc7619db27747dfee87fddedbc" ++
  "ad9bf65ab8b23c93d3d2361bd7708d23e1d6b5868006fa3ad144ca64ac50575214c5142a3dab3a54a7e3ab73538e8dfb4fddf0cd94b9d8ed22a5" ++
  "3e69a344b22c3918720aa667b64d63b3f6abb4f26b58bed8ff58a20935671935944e7f8ffc741fb5c0c00d570b6b2d8435beb1a57141139c367f" ++
  "c9837f33b79b7e13c398a3174751ec48cb429b17d63bff698cdf2d0ad56c73259c437307ba326a40292d8529dee5a36be8cc59b29e49e72c9608" ++
  "4431306948faa83e7af8432680ec25f10380fb1a43dee185596723b90cc5777ba1568e74a7b95bf4b491be55f14d4b8ce0814893d46d1c4e958a" ++
  "f2de7f5f88588f219c6b40d351b3f5ee41833255abb5504e11d406cc4fb08fdc78caadb310b540ee86464c905978c9275438850738012805692c" ++
  "43557d9e84e06606a79e657ee971c6d23b8646e8a81edb04acb0c7c6cd2ab5da959a514882d9a0b7cbcd68a6f6e19a0ff2dbf1ea42e388bade22" ++
  "abbc71f3b5ec94d468b68f1ba3a478963c1eb3d3f87641cd2df4d9ac89315a728712f3a6eb06a1466660ad94e11ea1d29c6b005c7ffe3a6fbd49" ++
  "a95a0c06a1cbdbe56f852377a0ca539e98315b3dbda86400da95329c5b8c2229612da0fbea1785cf60e34c6ceff0f5f4ccf44268927f8ec5cced" ++
  "5d3a4f5dfdadfc5b6f177bbae14950b23d00d2beee48fcdda711f99494944ee6581dbb38170a62dd14128471ac64daa45cd2b65152e1d279f6ca" ++
  "34ed1b0e1920281755544db38add1c2cc0da0b2979437cdc7204b5f152474579b5038f787ee4129bcf43c7c77fe46f243f9b27406ec98a32dd34" ++
  "7a2f41df88dc23c5d033a46a4acfb39d65cf787602529a3e03ef70c8b533c6d6e8b596f61025a34f861bd9fa9d023cae7c23d53d10b57c4bc035" ++
  "c3d6bf4103a61e983da1a316e08451a8da55c7425c3c5984709693222be74c92c06a8df14f0a51753cecebc63d297646c94e008a61c27df24088" ++
  "23a592e50a054ff8decc91a71588f3cf7488eaa0cc747b5dd1c57de8f97b583a37e341b94574384c8ee4133184102a0f1e6ee153835b40ac3a52" ++
  "a60804d9cec4e4ced7b097fb2abd51e3562f6104f2a5256fd3d0927ec9adc9d9628e3ac283153d251a5e68a19c9ae8558c31d0c6fa093ea2f7c6" ++
  "446d231e22d68574e3bbb827726cfa181b15dc7b651c7f3b858064d7c89ea36fdeb6a762235dbe3a787da9ab874717663cd8cb7ab7cb9671d4bf" ++
  "6c817cb1bd6726aa039515a2acb99064f7f36fa8b557cf2c9b1cc7e4169486df5791c5abb5a4875f7a8d937eabf33b4d3adff74ac4c3a96031de" ++
  "ade1ab6195b84228bd55c44ef104eaf273c6a5074ac12e353248e56f29ddab71fb825eff689e729a69295769c50235b387b890267bae2ef12021" ++
  "12fa82416d882ebcf4e114bc320cab0da2640959ba8464d0ece2cf17cde6b25257894395279f6eb0359b6fe33546fcb70bb83fcf8d28b227f7cc" ++
  "f63f93d42258d6736ecc68717128c3f67674e1cdc9a1cceb2928793976e89822169747c86de9035b001cf991758ea339cb69c837509e6a4ec1cd" ++
  "b3ee645050828fea999028320dbc0cb939fcce28c749394ed11a6df8b7b1e58434b05880bb7a9140797742bec62033297c66a2315e32649fe09a" ++
  "30a2e12a0c21a3b601ca835f9c50eb9f93b4184451ea5982166890cfc0a2919d671d470ba872598800a180349f147b7dc6391a8649738ebc9ec6" ++
  "b7e3c6ef599c10cf67e7555c0c248e4a63249caf383fb3cfec867b4727c9358c9ebc8fba6dedd56258580c51a771cf3fbdccd5773456213624b2" ++
  "a222bde371335aeead29f729f5f87aa51acd592547be178011813a6101bd14ffba3bda1b771af0a2ae88c2ec40a0a00d605d460df74c39cf06df" ++
  "d25932f1141b7dbb7a535869e892e3e553133b4243919d339abcbdd714d1e7c580b41090d7ba3dfd080a7a65775a280e24767b696fea886a27e2" ++
  "bfd989ebb1b497ed0b20f2b55cf894e7dca531e462b58757c323debc604699adedfb3de1d95d9b392da8f3d435057bbbe27fbc5d27115b4fc1d0" ++
  "608bebf7724047be07c168c000f187634e77b708836249b4bc299a3492481385f898ed3dfe3bd66b33f5618a97d4a6955a5835e5e6e283a6ee68" ++
  "3537b37752ff1f4615b27d4a498c0227852ac4fe77c4fb513b02fdd5fb7303f7b56ebeb21f4913a09840a91836b060db7b95e79184dbf18b8ee7" ++
  "29195e3ef7662b5cc8b4481a4e7a08784fedf4d75d7e4e730dbe2fe89375b916208d4794df40ab001c97ddc88079d12d4926f2f0ba3d35fae80e" ++
  "ef0a65c5f527d9363d28fa78b28f1874c4d40758e744dc013a80db1d663fbc69bd387bc5ff23101b21b3ef75be3199f5ef9d572566e50da9466f" ++
  "954328e4e2bfc353464ab57c8a75cb64de8bbf33fa23d277bea19908ff480b7fec24f668adeeac9d758201fd91af965d892a81b51e91db0564a9" ++
  "eb8c04752d2fd54698205ee55022977d9820620e014020810f8c72038faba8de1623bbad06458094033db77cc38fb5d418d5ad5870eac2f18367" ++
  "0dc883f589a7f893f57da55e388733d652196ba0ae4c8b82ed945cf1cbeed5a41f826038bc8c4966ac917743dfa2819c3ea44cdce8218fcd68e1" ++
  "5088535e66aa94e85d65b3f7b80f2b9f90e12e69d5870fb327c4612ced7d95a1b3cb8755ee8e384c7b39280ce5bf48c8ebf2dfe8f6f6e05c68f1" ++
  "37b5e2c2a6005de1014b415f0964c74d2dbbd388a80f4ceeafcae3d30933d668949ee6260a0467e693764c9f3fa61b55a00c09b2393146e36e03" ++
  "f43864342c4fe056067e1038ce8736c58a9c28af15fbcc29636431d2c1aa3041568d5225c6b49608550f3fe6e28e61b18643f64a9d3aebb8d69c" ++
  "a98c4f2d20784a62718c0fc3d483426ea8e9c34970d0396ccb29c0671c943117a9db426d2d6ac1febfb720ce54527eb2a9628428f05661c8c84f" ++
  "efe65f1a73b26f386dea02eb07ed7b78b0bb782533cadc08b1f376a96d7b946e40215ed3d73a8c9e2efc73239988a63fb4b74d976bfef0bb94ea" ++
  "fd5452c7ac2cfc9ce92e838e07720f985db3b3e6dc2510e419876d27f2df95b98174a34517db720df4237863649ff1171ef71453bfd4b44835ee" ++
  "19c8111c1445a92fe8b76647b2b4795548e107df5ba46d2f1d450d59b3b0ba2a0fc4dd8bac286f8497278c8ec68ceb798c364ffaa9988d34478f" ++
  "3eeb7f04accb25ad91e3c8cccc9cc636e7c46119b9d9df7002b133399724207aac29ec159d7726ab1a43fc25c59baef2018145bed40900ef5033" ++
  "eeef9889e39a9a1509cf8c8d1c9fbf808a22fcc436442ff5cc28cc10d64b0151941783f8873348fa73a7146779875c3c066e07d7026f0d8ac32f" ++
  "403be54407a1a722befacacb7ed9f1b51e97cc4e781ad9d9fe4c65d3fc32f189feb4bc8e342137f87c8486eec6ce9abb85d41dac532bcfaecc8d" ++
  "618b723af204552ca61d689d678368fb870c3127b5d0c7f12cc374ef39d6dc219b91e49ad87d2cbd52a1a4651bdc4fcb205cb12c4da734d3f90e" ++
  "1d5b0420821269aae628d15a25ae34a6be04fe522f4f972b5079876e76b3ab4c50fc322212d2382206851b78a7f0852a63e22f67c180feeb8b57" ++
  "8a225ca5db1104607fffb0ac75ec30df0673988d25d13fa23240fe74ccf69047e4095f7ee98f65840c4b55c04eb6dfcc69fafee03ab9ce3a6626" ++
  "e2f2860ca3283017c2f9118870d125e2c32905df6006cac436c6d914d823a0d0a11d35be99684e14028fe32fe77cd9a52aaaa28d8c53eb1705bd" ++
  "80eb95e2d43b5cc6bb8ef29392fcd817f8c1906f3303db410c4e76f4cfdb4795e50547623772cfcbe7537756e8647e4b63d1b1acf04f6a48d327" ++
  "2b0974afea16c539e88cb89372824ef942cb3bad4cde900c34737b408522582bce0e85e1cc0e4ef1995957f4504564f2e1184b29ea3cace076e1" ++
  "ea0b9c68738d8fb2bf550cc9f55d1e83da2b62c6583ee9866b067433d598388c40c5f9934f3f06b5eeb1df6bfc9af43808f1778a60107421daf5" ++
  "5115332688a32ad65a286a9505a80b08559aedc865528d2f272185e49980255546a35c93f1ca3a7fbe78acda770f1ba102b992499f0e7fee6ddf" ++
  "c812eb64c94286ebe7a7ed85f54aad6c7440ffe873473d233948bb78fdc9506ad624b0575a4d0a1abb75a7dee412f5210f09149547e78725627c" ++
  "0d167e5ab48ab0c32bba49dd8370ec1012edc1c3297821a899558a3b31ea166593592a15609561f78b956411a69aca3f551f7e43131fe65ba99b" ++
  "b120c405c3489e5ec981efed62f7d2b4579cc2a6a2cdfa8facad0de127ee4e595f0123ec80914eef7acac0749648f3a475e962c354f94062597e" ++
  "d5d777cc3a5380bdcc7115bde37af9cb0f845c24f8d4e8a0fc57e1474a60af7e485dc585f82ed02c257165210ea749f98e81ee2f74e18c729fb2" ++
  "531ff2cb2efde1f79553ea88e62eba7e4af40bbff40916b1fe0da23c8a6c6ee65e103004b5fc1a1101de558f79d39e61d2434aaf4340c90e2abe" ++
  "bd61160dbfc067854818c89c4bab17ee8fa863323661005931662066322574678e1a2542a0eed99e57f8aef99a75a1f9c77da40375e829c1b350" ++
  "a23dea8758b2a85e8b8eaa0c9e6c444527436fdc540032c55d16b073fdd11ec6b8ad5cf7fe00c2c423992f2b94f3f7ecad6de3c3b41eb2aa84a3"

def rustKatSingleZkProofHex : String :=
  "f9050006352cb772b1741330e3762fdf2df3ce329ef1802eee061be3170d139e0b940eafad9c5c73511070885942304f07671d9be602628c7139" ++
  "f1d04a3eb729b5aaecdc4b5c24148ca86097ae4fa2aaf34e200e222fc1852d8e37b2d67ead4bdc28bc0cecf72d7c5b81d92d2326511aa2d9e4e6" ++
  "f3945749151b29ef33b39db516e6cfe183adaef1724df4c83e0e866b7747d008f9e07f70fe18e8cce11debac4582bd0e60784e55c62699a8deea" ++
  "6f2591ad5712817e05a6a6e26216ab7e6c03e878c81cfb893a12fe36fff020f1a877faa51be0def91fb18997be252647a6cfdba4610fc82ad7d9" ++
  "ae7c09a97ab42a27bb0f0a4dc117c7dc975ce6f9366fed62378f527efc10854379c7318bf7e80ff35a4abf3b1ba323bb1da139c128e581258feb" ++
  "d53341712b8c47d78da5158a24881addcffd56b98a52272bd66682625d440c46a1f6c270cbd2ff5f428c848524c86d2817ceff7741781e314844" ++
  "054f9b908a32f25e97ab89acb9df5be06a61b42fade0ab3a0be1bbe62a724ca165848f22ea4d30bcf3e03047c692fc396eb556095237dec7127a" ++
  "a2df2aad944ff67e5c20e1346be2478308a8fc678b922ec71343f73b7bf4f1e195161be63e3c5ee548b316706282e048d3f7325670a8fce70a31" ++
  "e6e312399baf4d5b97ba2bbf006749709c974cfee30892885da948f92400000000000000401b71180cc02c968873685a1d492e1cf53bf4f81003" ++
  "1b79fdd6233aebac2a96d62785312c5aa19ec7adfce713080bc9a8693fda2cc24c0532c599e3fda94cd79d52b6b3eab25ada45147f13b305884a" ++
  "ae10a8c9497053473387fd122caa60642672c4e58e307581a7ee0cb1a3fd7aef89aac24e81e2d76d149f4ca72416cb742b4954e8441fd86882e6" ++
  "ddef7bd58ac61a12c35ff6eafd4edda9f74b445877ae9ef530cab2eaf0e99b0369ed8c7594c82d5091a5789ac37acbc93eca489bf14006f4b2f3" ++
  "4f45f5dce7a529a7aa1136b10a21d8c1a0ccba9a6a66ffa3daf42254c5c01289c1dd2e02a54b3cd85e9237d8e4b719cc861e4d8dad2a28dd1c46" ++
  "6bfcf67fc8bb8b5b8a5ed169b1563549ad3d7ff0ae8345a68fb6a8a3ad4b29d7bd70f8dc66e30e9e39c6bbd6bbeff3ab2b8fb1cb642809975430" ++
  "a5eee1228be18f3f7fe47dc4e837a2750e66db15b536fd9689ac7f0aeea33162d422dc6add3af8ae0ec6a5f38b19e551e5b67e43679f04a2ee32" ++
  "e2fa5e20961292d866f2aa149bdce29fd3dc28d3656d013cb8270bb435dbed7ecc0eb80c566e64718c22dfd71cbb0a6a61e92cd5d42f6bac1afa" ++
  "adf23c705b6a02f8308a2f90074f1c0aed61088b0e8b040af044de605473a3f5dedbc905ef75e50310b3c0e8d932b71accb3bca941acb3d20803" ++
  "7dad6a7eaf6e6cf8680ff158e2a0a49203d8a04eb3fd98587fa34fff44bfc3b0d20986781461c2b34b2f26a3d5c06fb09baad9c38f4e382344a6" ++
  "7ac583cbf95e89733cc09479421bf4c859658379c4f936f47828fac30b35cdc3adda0d02fc1f232b3b4e2cda42aaf9677a6a39f144ea711b2e6a" ++
  "311c41d2dc1f676c697c6780a66b9e8b3949c37e224e634f5737351940eabb08efffcca056374944f469527d220481ef172295edcce80ae49c17" ++
  "8f74e87a37a43535dd0f969f3415afdcfa957d9cc44e7fd4a8dc554264b769a1d04f1b717172cc6eb0f5703dd4d921a82e4b97232fa0ca05de6d" ++
  "5eef89037243662b744a7e4fdbd23e73634f9809301c64531d0b7c2b8905d01e4637785fd773baf7e3108564f5ae116be9691e30848e5d68cb5c" ++
  "4597f97df51ddaa018f3a63369ebcb3fbd43ce47a8492da62595e02511e538d9c89a62e9ea38883f6efadf52328e9e85f6248d23f4f03843882d" ++
  "34fa50f44a0e3bd86a6c9dbcc2b8f2e69023c2e79bed1a8b7adbdce92ddc9f7824b3ee6df860583ece8e246ff2ba7b641a23eaeabd4b5a301e50" ++
  "aa3d7f93004d6971c93d3e94d15e6dd8b95946e33108d4f4d5706d98b371e09131e6d2307d1c40a432e2abeaab28f831f8d6dab545c6166865e0" ++
  "148faa4166f03b7974ff534c0fe90c9634663965a6ca6fdb39e1f8b57d79f9dd3151bd9e4075bdae71ffbfc6f055bf53e03f1fb92d64d570f4e3" ++
  "d84e510c5035acfa17d8af2eac5a6cc74799d9e08a82c23a2abc18e25aabaadc424bb410830acfdc69199baa02bcd5ff58ea3ad13b2b8d876d6b" ++
  "1ce353201fdd296451c14ab0033b083a0927fc1fc9e64c491d4f1e35ad3719278d82abd445b5796c4e76c234b65ff58dc94d093b84e1507f3487" ++
  "7d31200e63d982db514f4c38f950ebb120f149ce2cf8940068db10e06576c65b47316325c791f22226f166f22967634caf50c7f30cd4ca94509f" ++
  "2a10cbb8931ee386c5b40e5aacf72e8819b259085f9b0ef9abc743ac2c293494c181cbe00bb9fa9158a872efe22389814436cfa30b6b5c9926f5" ++
  "0b2778a924d43951fe2e01b1fac691e1574111aeb32662a0f6ccdd9caef0ba9d98bf1ebc79acaf6ba9097916a24fc3c48f96c74f377b5e96ff38" ++
  "74a915624f580ef8b58c439ce91f372b1bb794c9ba029aebb0dc977f5996add0b5cca5937d7129642f8c464bf7213c686193a1d66025455d4c50" ++
  "f3243bfb54b3085d6d2ceccdc989a67c7bf820fad50ab238fd9a2acb485aa917dfc82f50c5b3727433d7f0f2facd60543fe3239b0523a6a759ae" ++
  "534bc344dc910650076a0774a4f2fb399d2935f6a59ee7081bfe0800000000000000c8ebe42741f0b89d2bd9ab45e013567edf7dfae51ea8c61f" ++
  "230a8a4d41a7ec0b413a12233cdf599e34a3e3c311fa8041a6826bae08bb5c8bb978ff7aeea50ecdcf6d6b10c68176936b951fa32729649cbf80" ++
  "45b91445696bdf35235093ee1a76016560de1bb34ba0287d511cd9f47934849fe9a0731174c0f82529d0f09639ee621bd08976c2ef3271266a0e" ++
  "7c84a76a25a4ab1f227581b8264de5b74b7cbdfb417349c77c275e122db21dc81d29adadeafe638090537eb91850f1dba7a009fb2e752c175432" ++
  "a19eab754fd7bd1a7ecdc8e2e44a4613180ebc2aff4c8aca1b44937449a22099dda9084c2a252be4e0d66d635673b039a876e122426a5a38fe2e" ++
  "64d2a65ebea8183e8a59ad781dbacf0723abc3c0e12329d5cd0c0258fdd36aeaf6623c1d918b246e50bb6e73368778dc9255fa54281cba34d066" ++
  "b38e18e0d7e5afce279b0ba64ae2bca2c9509157802a694606621b8c3f71a6f0727dd578066d3885aacf86a570fae43f3eedda31b2e3ad92d951" ++
  "49055438c4780c9cec4994214cf63c8699445f50b9132bed504413d63c51e468a02afaac5de783a99b0648c49126df2e3596cf919da90a7a9276" ++
  "6914e97097905ce5ccbbc4ae3cb0383548befbe7c5be11c7aa1256978c0788e2a85d06627f3c6a1af4ffa73db3184392a452997eb1983beba740" ++
  "789463418ebeca9d88cc9d4ff04b4c9a1ba21f3b26bc6ead3f48727c586c3ee318ce56b511354b2fa5c3f2e9bb3e3bc65fea49d1c1b6a866a496" ++
  "31dbe2c6ef6d2cf6814c3e307b9d42d1a7e1363f733a6e37995be0aaa12e96ae6a57626ae0e80d1d661d6e2688ccdd0d556cf6c78c6b82fc671c" ++
  "8a2003f42616b737bbb454286739fe7c8b51a28e16f2e580a07a55646293a759ce72f34aaf81794ac95434c32f18283fd7c031112f3e66295cd4" ++
  "af78f7d2945924b4b324fcdce36903e5c9835c7eeec2cff2d71c91677a1bf67574e2feaa750b290b418d09fdcb86899e327761409f732b17ad9c" ++
  "cdbdf3d5f6bca3631e48836763be830e8781b0e181b16ef904a6cfa95c4ff01e38428e6f3b7e6ed19fe568c9650546e1d932fbca7ec27ea2e881" ++
  "e40c39af98d2ca182854d60b526f2036729826ca7a55252ed5060ef553d7467a0fcadf8ab72c01a2096a5fac1032bdc2cbfc3cf5ac8628a2cb3f" ++
  "d045a34fb46ca90d97b9f63ecdb14dffab7fe9bee76fe6d70f028b3b31631cff4d45dc0e7fb57280196ea731b56620226264d5a0114d24bfd3f8" ++
  "ac6e155c684c16e29b0d41c9ead8fb0e3aede6b92f700433e1b815a8a6fdf5efca8a4cc6f6c7402930cc3eb7161414e7889588cc13679959ee07" ++
  "73053653574a2a150684dd5cc78246a9c8cd2456d3d052791f349c70e2bb03f02bea205c02692158d97d7de6e98ec295bcb63430e527144135ba" ++
  "1f8358bf0a78f3ea08312c88ca03816966f60308c235b068bacf1ab36bc240755a556c128f19fc7182b5f284b30c4a5c6bd05c29158f89c859f9" ++
  "95a3794a7b0af21e61e7401e3704974c4112f66c6403f5b775d93c3fef39fce204a8eadb50bb0e369074297c72e21e0c063d6bef03d7b39d6468" ++
  "d8b62e0c99419b5ed4c580cd470bdef2452aec65fee7deb393ab00661692e3a4057066726247076d1fed590c591366af45ac00e345852b7ccd9f" ++
  "c6662316180cae84c7dfd35e5306dd477a0e359a2660828b8e117ce41816b38d9c98ac64a70f09404ad4f4b9ee88041724b20c647e1ccfafd2c5" ++
  "cafd1330ad65d540e9a745b196418825ce3936d977d3d5fc08060e20b4413e0b237c65cc5037baa3389e1fe748bae2dc7fb80f00b3a9a6832023" ++
  "331763178124add4c646a102605fe0db26c63188020f31ef9363774128dc497e55b58ba08b2297f0369ff22547cfac5b2a7b4b6ee167c01b5da9" ++
  "579ba3e10d88352d421544fc87e583567300238b55df86d1f070719715afa0f9c4eb5f4874a23c70bdaf7529f5108945b113e1a94bae8fda12c8" ++
  "95a8efd1e449020ae8134e0d35823afc0b0178ef0f48471b1dd9988a2c6de5dd5d7cbe310cdcaf8cc15a6746b52dff3601bc8346dac8b8951aff" ++
  "c312c8b7fd2186b1f91d87d46561cd588fbac232383f5198be3c0abf8d326017acc5c42b34f09e450bdc0bf5b4d90a38859d78362810844dbd0f" ++
  "54c44d0addd07017d044b5be0995bb8171b1109ad4072615689299705c504305083ae3a0a7b2b2725bcac14076c79894188fdbd89decf08c664f" ++
  "aee113e3268f25fc3643977fae19d702aabd8f1a0d2ed254e70f0d96757ad92de4d19dc0ccf1dcfb105cc8b01ffb953836c0ddb4bdef54d4f159" ++
  "967c952fe0bb566c8ac61286578e1b32557e21ea6dca1099126d89169ce93937abca77ad0e5a71a58f1a58e58704eeaf366f1469af604f8eca44" ++
  "9ac80f370733785a41a6282bad195ed56ecfe69ea3da663150250188f0c4542a95e0ab0a28ffd50cca144cf3d46f89f55e27dfb9c73ae5af29ff" ++
  "d5129dc4594ef0f2b6fb89b2011d6648a721117ff7caad20b00e032d22c9434c5b60a1976fe8bf7207459c3f263df8cb49bf4ac0f55a7b3714d4" ++
  "a5f78f614c147cb8b378f4cb3e212057313f52ae9aba7367fe1d4a891d27775b429964be056c663f38cd95090c6c87d4c43a394b4d769155e515" ++
  "548f3121e5729a43b856dbf2accc774ec3dd50bfc008d259627431915ef36ff8cd7648b003be7b90a75a64e79c6baf8ce7253e1ee16862ca9f08" ++
  "255597bdfbdb1f57d29d4393a25bf71a45c4ab5f4c31b00dd264ff455f7cb19bd62df12fdb6a2c206bf646724a46a0ff4cf9a935d0b35047f11a" ++
  "d1b95101b6e3a45f1b962f7fdd26682cdb4c26e016ed908c85148c8fca85fcd22359e41ea0bc375494e59204fad9b6836845e6fdc5c0c2e6faf1" ++
  "a90a6536b21bb80c56fb21f7334c0d58f2deb4f63fc448e4e835113b363599d277ee5f0554a73b985003fba625e8746fdcf6ba74f2033449bbb5" ++
  "d20b2f26ac9d92aa62346db2b385a130dae338bee63b6fc819d33f539b0ba16605973bf08b329d0b62872ee220584c0d80700768e3cf26831b02" ++
  "f04626e962759a41ae48ef4aa890b9c20da014eb3c43ac07470e34b9c8cb379c2d97d36f0a0ec1282b5d194a7a14bac05e9dbdf2682447db1267" ++
  "5928baf9ed5b80aa2593acc093ef5a87586ea1a2b29b73476cab9d27044d995c771fa70334269e9be9d7726aaee123f5725a4342ec3eca3b5385" ++
  "77a1cf74a064cdfdb54a75f078a5603a730ecfd9a99f6ae86bd7e7c7f56c881207d3f1d26c729a88c48f4d5f2b8cd5311fbb2c8b8b1b396b6fb2" ++
  "a4f34f3a9d9e99ea9c5b18319656d34140497be56cd838cf008d929578a71eb233db40dbda222c3c30f8614ef0ce157d714c58e4ec09d99bf9e0" ++
  "cb720be62c1f0282cdd1a2634042476321028fd95676c5c564954f82fe7ae00b15d5dc2d022b48d94a40e50993fc3e6af6e352c5ac064f35cc6e" ++
  "08f95a824e456395e8ffd8b6b2947aad52deb836849b8bf71d5f34ade374cbd89fe3525284727ee77c00beb7e396ef43f6213753768bcec5f863" ++
  "6b9a361941c0f319e03214a3c5c451886fe9d0e9db97530744f32b168b049233e7f2b4310d73f813045a8aeae0e57d804100839fe4d7592e274b" ++
  "2f2900deecbcf4f76597d2dd929936f0319d98b8f27ee828616434344fb5c09c58715a41985cbc47c3418ce2036f0179afae83ef9554999c8809" ++
  "5d674d9bf943d264ac1e842b647d7d3a76915a3c3be44905999e0da7fcae60d5f80c9ca986ddc89b29df91f72c98c44243a2251c663542399d67" ++
  "85738c7c7b859f9f669785090a5927eb26a5d59d1f3f1eb7caa38eee4bde9d5c858a54a63f56f93e120256fe406642113bb323e5dc0b2428eda3" ++
  "5641cb33df851ccf0d442c3f05e6dc77fb1d1c4078a0f6ce91630c18ea12456993050ddc6a8053db0b4e742162ceae6104af71d0537a4d94c0ea" ++
  "138e185ea97742c968b0c4bcf246f2767fe6dfb843bcf02d64e67fe79bdb10534888e9a2f47bffee932fe382f800c3182e857e78a5a8b79039cb" ++
  "21cd118e82fc2c95938cf57dd735e422742ecf5df1e9060ec43f215456f806d12716131a00b2f2d3ea2d90263d2403385321826c74ae5f1967ba" ++
  "43118df4fcec2e1cb869b6c24039845d8d53da1b96922dcca2132ae954c704e521c7cdcc63a17bf45d23513c8dc29ac5311cc34738eea193c825" ++
  "a8181b366534ce77b27651f36f4e9ca0693611cea7dc17304ec6ae24acaaceefd09134e54908399b23f1721d071bfc1668a4a19394c301f321b1" ++
  "e3bc7aaaeff52883d4bb3c0048726f95ee4c172013b77e4bc9ab595405e24dfccde96c5aefbe712a561a011eb78270b6f4c53eaf6c2d7b278c08" ++
  "5b8262c7b31d00526f9686c639e5d47da11ed744cbc70be01fbd581072f04f2922fe325b2c8e25b7b0fb3d8b4b103da293b97fa5c95ac89da6bb" ++
  "20694e3e02b7d08b305c82d7d8327f8e0d6bb46357740cb30e411c630c7ae8121e7743d3fc452b8e3080a7f35a08c3a9789ce1ad26236f0a05f5" ++
  "2e003f2d065eacfb3656d24cfb24dd2fc20c92afeebb53b53a3859a7c22058db91f733e6f25dbb14a08e32a2f98bfc82dd2e27995f35a152aa1a" ++
  "420c6105ded7493096b85b473c41ac67b828e306fa9d6bdfdcd74a01b3bbea526197691dc86edb91a62d05f9114600c08a8bc746f45f7c3a6332" ++
  "1e0f9b2fb0f98553075f88f1379166756978f53603fc3ae47968e768a7bbb93f21d0dfa1e51e3a6941cf826d9e5c02fe8ce0c73aeec5fbe89e2d" ++
  "5899a6c0971341e8448fe522d6d1806defb1689d22a5b11dd8017c881665dbd698fca476768165f8fe647a925280cda794b9fc2d1d9a55d0729b" ++
  "64f07341162b2d0123acef253d49e70de2ddd3c592bedfef62ecb441c164370662e951c388220a900b00d4a3ee96502c4b78bafab07f6ed9f999" ++
  "eaf5766aa4c4594a8d51063ca004ba6889fe656d7f72e7f12ac57a359eb5359d915b7abd4022d7cf3058333d012e48badcd12eba8c687c992ca8" ++
  "e2307f416dd63c2ccbe8b2026ce47bab39df837945a328637394fcf56dcbf4c2238e67042fb0de1d5630e450fc2bce8b3075cdada1eb3961d457" ++
  "f798cdd12948860eba4fb5c71d78bef06c97bb446ebf38cc981700497b061c00cba375ca4eb4d00cb3a9901bf6738fa68c0475eec874005c0baf" ++
  "d9a7e4279307f801be96bb45f3c6dd14853b458432d5c113a8a0da4a80674040418c079d57bb044a33f38367245e043ab5b3b00aae4db3bbb919" ++
  "d17b47699030cfb4cc82d77e91a0fcde10b8a11dc71d509eb5f8682bec181aa6b5717cb9bdec56f999ce8af85f73014b73db1c192c197ba3d8fc" ++
  "44f9949525eca69f017575db9c50dceccf8f1e0f5fcfcef8adc4060660fd9032d9060f61167fa192c1369cea122f37a9f0b6824d4e44962f995c" ++
  "8d4cee86af88bf2c7eb683b4bd8e62fa61ab54e90aed54d6912867817d30d870aad4af63e6b9de6d49c175187bf82956325c54d73f00e0f06d2c" ++
  "e917fcc7c3f7dabeaf2cbee1731b7a7fad6cdc67bace4d63aca67b84674d4a4b3cf4eb435ed2f1dba031be5b8bd1936653252e33ae894b3c27b3" ++
  "63ce99e6cd3ec790bacd58597095ba9b1a8429636d93aa856c51ee0b5536875ced21ac10c155ebe19e23c8e3e83da1647d1fb4e81e1c1b801a0a" ++
  "8f8131cd1d78046e787be45f6bebf7d087da5e0b2c19082a26686bb222c3b1ac11585af9c42f5834a1184c43c20990dc18b9360cbad4f69f1ed5" ++
  "ae0e786bf2c9140d2f4142669fc8637957044246e099404a0f2c33dd0c284b55216258f12e798f79803fc09ddce943b92a367908aaa0f02206e7" ++
  "cd1b75e557310860a0a134710ff7a489eb3a7d4284519ab6c861f2ddf502cd047508af7a951fe2d97f7e4015f5578fdb17eec3654c87cc5b9b21" ++
  "0c21277836921ba6da24d66de352b034b556dde1910638324fd52b3177276383d86d84a05aa28b3164a20ef4ecc5045be9332d95e4d1a11793d8" ++
  "e364ae490395b5960e4bfe69e194446a9b9b30074619a22825c9d4eb5441bd4602dc8457d0deea702c897f02ae3b09581df973f168bd9824a51c" ++
  "cd1ac5db736e3a5dd3cb73735586c6927fe12195a9b3c0c0950b86fc8b1580a047af8efeb89dbdc4b4e7438b612698f46cbd11dcebf26d5f45ca" ++
  "c2c57c0e30006a996c1d61e7eea0d198f85b10dc350adfc42c2e296d5af0b13dae7ddb792852890f282c517da83a72cfc44272db6c6f427f7b4a" ++
  "9107004eb29753f0ca06ea6c9e666bd66af786e68dde3ba945e39ff9f0286fb8d4f5e4214efd72a99b0dc3fefa3fd22ea6701be8e5af0ce1c072" ++
  "ba21c6afef7a53c4359522bab40dda3eea7292ef79a6b1f151cbdec143ed4bd74b990b87c8de896f3c050b198920f1b277798744fd595d971c6a" ++
  "14be960aa3178c8aef75c8677d466464316f95865af781d53f60ccb908af095bdecb66abdccc52365280850e1124d5f7e21c193902697f39327b" ++
  "90ebe20844a2dd592d5bf69770b2b2338936ba39d1f59814bb4585b0dc19b5ece2c61efdddfeeb30c19a1ba1e69e635c598396f02e0c53b79b02" ++
  "37cbb77f1647df8e5425ac4d30d59a18b4af926ff1dbdb3ec67b31778a0b4ed33268f2ea4af3718fa983fd657347b248310d2baccaedab2ce49b" ++
  "14b5c0c745c7fb6cc39351ceb197b96f0ae16ec380cbeb470c482c45eedc68d50736e7d250c81942b3b2f64bc548d172b3d71317bc280c1ce66d" ++
  "180445a0d99e5d8fc3fd96849d745fa15b1c02eab5d2abe803919f8e943035db34ef9a473479b36c1e1a77870815c45baf49a0dd5541c35b141a" ++
  "1462e7a874132afa86ce138daf2be8a4e6169ecd9c92f0796442f4accc59a19f67b74d23aaab9118a87cc9d955fdf54cd92eb245678878c65446" ++
  "a44e0865c93e3f9096dbece39d741e3b842ff5b484326202bdb46c0df149ca508b090bc3c6682a7d3944375a8937438e7b03b112a668e4e74a4a" ++
  "6834ee4e5d46faa65233b27637f08337b75b84011c31764bcb4c3676f7f704b70c9b502a0a01d89b0d9216ba73f43dfa0c1055d1ea23d118096f" ++
  "8be83000128e352e2ccb3ad8732c85029e2427f716a09298d125b63a44ba4b3f7798cdff6022a5d78f1a40ec8ded454183ac1acfd3d930c17ca9" ++
  "1452dac8bac8cb7dcd97c7098edd9c1b087fb5c5b2ddb494fb89cee89f48f12b1809c93e073cfc98d65eca3e8638e052f3237d516d2ec26462ee" ++
  "501114703a76b21fb2d589d96f33aa246b5e45ae552f8c9fef15bd1f32eeb5f48e5e99fcb477c8a1f36de0a2b8858736f2d5fe5dc98960851a79" ++
  "3a2dcc13d188a8ea67cf814774ca5ec5e70d88a5051183e87021d3ea29e0ad20efdd3098de29065727b1f59a2914170328562f460db673445d3c" ++
  "ee4d21772db1d69a1e1036c6656e313b1eafcb0be4809e3c6df4d8c6eb252bb2714fdc675ff13367b938cf7d3513685b34b81fab13c16d69411f" ++
  "e13ff37c78b82c07a281de6de777fed3f69e0ec352ea1146db6b852c2bc9ca38e276bbc1ae390b95439a803d0a24fae1936465627aa872ac1ac0" ++
  "248be76628f532d4b6459ff4ec5790b339f11b3ef5fbbfe7eea462c62f11b8358acb80db7267f10b45c4ece8a769750e12905d6509e1b28074a9" ++
  "b4dd633a063e7419563448e4772528734b9e95206bff1b246e37eda1fe199b375eb8feeda2ad2c738af1a4faacc9cd6b1d048b444d2e75fc181c" ++
  "61046e69bb4e6ae641f6ee06f527d628ae6ce44dbb51464bd153dce9eeb2d9872851ef8b04930545c6d0b6a54da6cfaa06e0978effae571a13cc" ++
  "a54498f5e7505d9d276cbc1922bf84eb92781644af35190e0d0ae49d08ca608a63e251bb80623678d8e3b920c35b28ae1c80df69f69c1f4693ea" ++
  "4223c1d66dcabd67f110634598636d8c0a8478529e90a55963ee051fd2fa2c4acf9408215df083b7d27b45f786001157b4eb8bebfd16fc8beb4f" ++
  "05418149816e034d8f125d870e5622003ed24081f0e033b60d64f145d7081e932d4fc50421d96f838bebc04e9bc9c1815d2b0b08a703be60ccd5" ++
  "9084b2ad23f8cfc7afe10efd0ae15253494bf3465fd72b4a6be576e62f64504650d6f4703620ec232c88bd8ee278bbd8a47cafbf5aac5120bf41" ++
  "d7ada56a092e6c1faaa93cc5b45cf62150b04d387f49757c3c0b981e5722041598ebd23beea870f9c52a2c665503321b82d9e90e71e80856eaab" ++
  "b72579285c9117c628de4fbb233020fa9d5bea00b131906d56f77ac8c654f2b0e3329ba2abcfc907784beee7c3db46cf9d0d7d3f07b3f1378d84" ++
  "941235a0c5143b79e998a3cc2b0eafd542cf67d474f1528caab8f86e33e1d13cd61418d99414cf5574fa8100e988e810850c52e4508fc7af35a8" ++
  "1af12433d7f3df339d5f727bf17189043702fa928a4718e9f6d510a4c288a493e24cc87d3e57bb896144237b60cb56266fafb6095c13b37be69c" ++
  "0191c65ffefe99ad726e50c9383a21f01e474b8bba5ecfa2ebda1a03e34aaf4d9cfae52b13d876139da05868b9fc3387fc37f2b6d4207bcac7d2" ++
  "e2da7ab01d331102b7a66005b3f940a542a0743ef398f0843a0226a842807259243019bbac433642039db0c409f7a09fe0353db4fd233e174268" ++
  "5ffd4f1f190ffcc03703d6996dbed58505fe81aae8fa16d22f635352db69d1d1d2006ce2ccf5d83760b7a3a99602419292677e7534267ce4cb44" ++
  "108beb34d478f170cd9aed646491c371a3f2d2de571ebc75fb32057c1873c31880b90e56064d68a85cc5a30fdb70926923eaf5b31e2f9fa9c372" ++
  "13e7be77065ab23c05d0ebfa49df19f6c11472d0af68448ec884e1a47bd51eb27b603b1bfaa599acbcc7257e8a4e4e76ae284805567b4a107a61" ++
  "17ee4b278b1cbe811e98ba0b1d7bf5fcf50c5fcbb234ed760c3384a2526d1a0b441c1c679312a64ed9b29dc2b9211ca8ebf1b3ce7f7d9312c31a" ++
  "9d640a0f30b1a1d66b6ef7b10af0971a1001cbdebc0755a2deb8f210ff15c1d4db7caec6400856031b3a55d03e8d9e7624556f9ab2aaa256e332" ++
  "9803ac273103012aab6e73fcf7ad57234829cc440de79b2a1eadb5b61f70390882b33467ed5e9bebe40ed21f611eda71e9b3c300f080d51c8ec0" ++
  "412ffc7efd615e2b22af34568aeea29fbb6b2509a47615f4ccd001fa6442017c5a346585e3590f975d7625de1863ef4258cdd5978cade2c6a91e" ++
  "5e72d62457273e5a287381bf952cb08ecbc9662d3c8675d585cc86021150d5bdb737dd554187136cd41dd4fedbb643c768dfbd0c0f1564003df4" ++
  "f726f12ed75a588529e668292fa1286a572a93e8b1dc23a5eae55d0a519157dd2049aebf20f10ee85b09173de97694439fdf3d81ebc1bbd99916" ++
  "8d321fe943b64e1f4527b9089280758900acae4ec28837bddba94d0a19eab9e1508f21353be22cfb7fe10031d27155358200bbb2d60590e64ba9" ++
  "78b4b65d1e0ad1558b3a0f2c4d87bda8cfad390b3139063c5b782238a20a3b618be2ec6fe87ebd3778a57cff32d9f063ddf31ee86d5035b4e580" ++
  "2e7d83b5046e6c9b7641c11691909b44b643e22260fe1b9e7c11598b92832ab3c1b3003dd65bcd0dc27eb27e7d295a83268e974b80f2ad606988" ++
  "0d1c827c49728096c941ed459469dd04a268b2d129201910322530f9c994527a2c5a4acc11a808935b963d4ff8813ae7bef6d0ebc35f26f1abb3" ++
  "49f5b7f53b3ef838b28e19f93372b46ed1b44979b2815aed87e764e86a6353a26a98c3e6b7fd471ac0906116435d1ccdf54f639e591c907e6350" ++
  "1079"

def rustKatEvalPoint : Array GoldilocksExt5 := parseExt5Csv rustKatEvalPointHex
def rustKatTargets : Array GoldilocksExt5 := parseExt5Csv rustKatTargetsHex
def rustKatSingleTarget : GoldilocksExt5 :=
  (GoldilocksExt5.ofBytesAt? (hexToBytes rustKatSingleTargetHex) 0).getD GoldilocksExt5.zero
def rustKatTransparentProof : ByteArray := hexToBytes rustKatTransparentProofHex
def rustKatZkProof : ByteArray := hexToBytes rustKatZkProofHex
def rustKatSingleTransparentProof : ByteArray := hexToBytes rustKatSingleTransparentProofHex
def rustKatSingleZkProof : ByteArray := hexToBytes rustKatSingleZkProofHex

end CryptixTest.CertiWHIR

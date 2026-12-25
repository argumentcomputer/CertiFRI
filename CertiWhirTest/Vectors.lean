import CertiWhir

/-!
# Self-Contained Small-Domain `CertiWhir` Prover & Round-Trip Vectors

Builds real, cryptographically valid small-domain proofs for both:
* **Transparent multi-column `v7-whir-128`** (`[0xF9, 0x04, 0x00, 0x06]`, `C = 2`,
  `m = 6`, `b0 = 2`, `k = 2`, `domainShrink = 1`, `fln = 2`, `ood = 2`, `qpow = 4`,
  `queries = [4, 3]`)
* **Hiding multi-column `v7-whir-128-zk`** (`[0xF9, 0x05, 0x00, 0x06]`, `C = 2`,
  single combined round-0 tree with `C + 5 = 7` base columns, ZOOK blinded sumcheck,
  and `64 B` leaf salts under `Blake2bDomain.whirZkLeaf`)

Also records exact byte offsets of every sensitive proof field (header version,
`root_0`, `ood_0`, sumcheck `c_0`, `pow` nonce, round-0 Merkle sibling, round-0
leaf byte, and round-0 ZK salt byte) so `CertiWhirTest.NegativeControls` can
flip a single bit in every field and assert fail-closed rejection.
-/

namespace CertiWhirTest

open CertiFri.P3
open CertiFri.P3.V7
open CertiWhir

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
frontier (exact inverse of `CertiFriP3.Pruned.walk`). -/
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
(supports both `.transparent` and `.zk` modes!). -/
def buildValidProof (p : WhirParams) (seed : Nat := 42) : ProofBundle :=
  Id.run do
    let nRows := 2 ^ p.logNumRows
    let k := p.foldingFactor
    let leafDom := p.mode.leafDomain
    let saltBytes := p.zkSaltBytes
    let isZk := p.mode == .zk
    -- Evaluation point and witness base columns
    let mut evalPoint := Array.mkEmpty p.logNumRows
    for i in [0:p.logNumRows] do
      evalPoint := evalPoint.push (synthExt5 (seed + 10) i)
    let mut witnessCols := Array.mkEmpty p.numCols
    let mut targets := Array.mkEmpty p.numCols
    for c in [0:p.numCols] do
      let mut col := Array.mkEmpty nRows
      let mut colExt := Array.mkEmpty nRows
      for i in [0:nRows] do
        let v := synthBase (seed + 100 + c * 17) i
        col := col.push v
        colExt := colExt.push (GoldilocksExt5.embed v)
      witnessCols := witnessCols.push col
      let t := (mleEval colExt evalPoint).getD GoldilocksExt5.zero
      targets := targets.push t
    -- In ZK mode, construct 1 `GoldilocksExt5` masking polynomial encoded as 5 base cols
    let mut maskPoly := Array.mkEmpty nRows
    let mut r0Cols := witnessCols
    let mut maskTarget := GoldilocksExt5.zero
    if isZk then
      let mut m0 := Array.mkEmpty nRows
      let mut m1 := Array.mkEmpty nRows
      let mut m2 := Array.mkEmpty nRows
      let mut m3 := Array.mkEmpty nRows
      let mut m4 := Array.mkEmpty nRows
      for i in [0:nRows] do
        let g := synthExt5 (seed + 500) i
        maskPoly := maskPoly.push g
        m0 := m0.push g.c0
        m1 := m1.push g.c1
        m2 := m2.push g.c2
        m3 := m3.push g.c3
        m4 := m4.push g.c4
      r0Cols := r0Cols.push m0 |>.push m1 |>.push m2 |>.push m3 |>.push m4
      maskTarget := (mleEval maskPoly evalPoint).getD GoldilocksExt5.zero
    -- Front and back buffers (proof = header4 ++ front ++ back)
    let mut front := p.mode.headerPrefix
    let mut back := ByteArray.empty
    let ch0 := initWhirChallengerMulti p evalPoint targets
    -- Commit round 0 (single combined tree!)
    let tree0 := commitBaseCols r0Cols (p.roundDomain 0) k leafDom saltBytes seed
    let root0 := tree0.root
    let root0Offset := front.size
    front := pushDigest64 front root0
    let mut ch := ch0.observeDigest64 root0
    -- Optional ZK blinding challenge & masking claim
    let mut zookRho := GoldilocksExt5.zero
    if isZk then
      let (ch1, rho) := (sampleChallengeExt5 ch).getD (ch, GoldilocksExt5.one)
      zookRho := rho
      front := GoldilocksExt5.pushBytes front maskTarget
      ch := observeTagged ch1 .whirSumcheck (GoldilocksExt5.pushBytes ByteArray.empty maskTarget)
    -- Column batching challenge
    let (ch2, batchGamma) := (sampleChallengeExt5 ch).getD (ch, GoldilocksExt5.one)
    ch := ch2
    let gammas := powersExt5 batchGamma p.numCols
    let mut fCur := Array.mkEmpty nRows
    for i in [0:nRows] do
      let mut acc := GoldilocksExt5.zero
      for c in [0:p.numCols] do
        acc := acc.add (gammas[c]!.mul (GoldilocksExt5.embed witnessCols[c]![i]!))
      if isZk then
        acc := acc.add (zookRho.mul maskPoly[i]!)
      fCur := fCur.push acc
    let mut wCur := eqEvalTableLsb evalPoint
    let mut claim := GoldilocksExt5.zero
    for i in [0:nRows] do
      claim := claim.add (wCur[i]!.mul fCur[i]!)
    -- Round-0 OOD samples
    let mut ood0Offset := front.size
    let mut baseOods : Array (GoldilocksExt5 × GoldilocksExt5) := #[]
    for i in [0:p.oodSamples] do
      let (t1, oodPt) := (sampleChallengeExt5 ch).getD (ch, GoldilocksExt5.one)
      let oodVal := evalUnivariateHorner fCur oodPt
      if i == 0 then ood0Offset := front.size
      front := GoldilocksExt5.pushBytes front oodVal
      ch := observeTagged t1 .whirOod (GoldilocksExt5.pushBytes ByteArray.empty oodVal)
      baseOods := baseOods.push (oodPt, oodVal)
    let (ch3, combRand) := (sampleChallengeExt5 ch).getD (ch, GoldilocksExt5.one)
    ch := ch3
    let combPows := powersExt5 combRand (baseOods.size + 1)
    for i in [0:baseOods.size] do
      let (oodPt, oodVal) := baseOods[i]!
      let oodTab := univariateWeightTableLsb oodPt p.logNumRows
      let sc := combPows[1 + i]!
      for j in [0:wCur.size] do
        wCur := wCur.set! j (wCur[j]!.add (sc.mul oodTab[j]!))
      claim := claim.add (sc.mul oodVal)
    -- Folding rounds
    let mut curTree := tree0
    let mut sumcheckOffset := front.size
    let mut powNonceOffset := front.size
    let mut r0OpenLen := 0
    let mut r0SibRel := 0
    let mut r0LeafRel := 0
    let mut r0SaltRel : Option Nat := none
    for r in [0:p.numRounds] do
      let qCount := p.queries[r]!
      let logDom := p.roundDomain r
      let logLeaves := p.roundLeaves r
      let isFinal := r + 1 == p.numRounds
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
        nextTree := commitExt5Poly fCur (p.roundDomain (r + 1)) k (r + 1) leafDom saltBytes seed
        let nr := nextTree.root
        front := pushDigest64 front nr
        ch := ch.observeDigest64 nr
        for _ in [0:p.oodSamples] do
          let (t1, oodPt) := (sampleChallengeExt5 ch).getD (ch, GoldilocksExt5.one)
          let oodVal := evalUnivariateHorner fCur oodPt
          front := GoldilocksExt5.pushBytes front oodVal
          ch := observeTagged t1 .whirOod (GoldilocksExt5.pushBytes ByteArray.empty oodVal)
          nextOod := nextOod.push (oodPt, oodVal)
      -- PoW grinding + query sampling
      if p.queryPowBits > 0 then
        let (nonce, chPow) := grindPow ch p.queryPowBits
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
        let remVars := p.roundVars (r + 1)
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
    -- Terminal `fln` sumcheck rounds
    for _ in [0:p.logFinalPolyLen] do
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
      ood0Offset := ood0Offset
      sumcheckOffset := sumcheckOffset
      powNonceOffset := powNonceOffset
      r0SaltOffset := r0SaltRel.map (fun rel => r0Base + rel)
      r0LeafOffset := r0Base + r0LeafRel
      r0SiblingOffset := r0Base + r0SibRel
    }

/-- Precomputed valid transparent `v7-whir-128` test proof bundle. -/
def validTransparentBundle : ProofBundle :=
  buildValidProof testParamsTransparent 42

/-- Precomputed valid hiding `v7-whir-128-zk` test proof bundle. -/
def validZkBundle : ProofBundle :=
  buildValidProof testParamsZk 99

end CertiWhirTest

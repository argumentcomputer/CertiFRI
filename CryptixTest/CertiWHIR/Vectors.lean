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
    -- Round-0 OOD samples (batch-squeeze all points first, then emit & observe values)
    let mut ood0Offset := front.size
    let mut baseOodPts := Array.mkEmpty p.oodSamples
    for _ in [0:p.oodSamples] do
      let (t1, oodPt) := (sampleChallengeExt5 ch).getD (ch, GoldilocksExt5.one)
      ch := t1
      baseOodPts := baseOodPts.push oodPt
    let mut baseOods : Array (GoldilocksExt5 × GoldilocksExt5) := #[]
    for i in [0:p.oodSamples] do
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
        let mut oodPts := Array.mkEmpty p.oodSamples
        for _ in [0:p.oodSamples] do
          let (t1, oodPt) := (sampleChallengeExt5 ch).getD (ch, GoldilocksExt5.one)
          ch := t1
          oodPts := oodPts.push oodPt
        for oodPt in oodPts do
          let oodVal := evalUnivariateHorner fCur oodPt
          front := GoldilocksExt5.pushBytes front oodVal
          ch := observeTagged ch .whirOod (GoldilocksExt5.pushBytes ByteArray.empty oodVal)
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
  "f905000603a40c5ceabc166421e13d8b72c1baad839707e17990e57cba7dd7148fea6aa12651475e495e2be95e95f48a661482d2bc092e4a1fcc" ++
  "73ebb5eac490d508b1459898f2bada4ab69b67b124c2ab6bea18e69b4db36afb8ca33c323982c92100845763cab798cb5d1811bef667158739d4" ++
  "c28daf6ac3d74fd89def6cc50749ee6db33d5e804281592fda68a2129e6abe8e051150a7b62eb103cc3e03942d515d687dc63ce3f3f63a26f241" ++
  "d9786bf093dcec3fba7d582549ba52973dd75c4e8a048e216d945957ce9256e8dab012100d973f55f8605c2ecd6925c98258de2d9ac640022051" ++
  "3eb3decbee0e2036fc1aa9b6442a0e76e68bbff65f3ea841d8f8cfb0b91a9d4b409f72614269f6fa16f787d0e7e664f56d50e25a852a57b96b6f" ++
  "f8745bff85a6775ef1e6ffb610aa241cc07300483c442d3bf82860eed13fa010027e543dbe2f3f622a03801eb8ab5c65a6a5d68dd6edcd90230c" ++
  "365c380a63217ccb7d433ac03f9361603faf92424a8a418b61706161de9d1e1cc2cc9c9673091651bcc98810e75ac8ee82fa944498aba9a8ac9c" ++
  "aa1dd8e2d3f0394105d6ebfe7eaffa4e0b4b3f443ede3dbe8b2279e2a22bfa01ce0761511b57be9725beccfcb9583e95281f2561e5bcf7772e02" ++
  "da0d6af4ed9cd4ee42b60bc654bd9486dfd7c127e133608e12b878d50300000000000000b13222aac9ee38153ecbb27fb4d587ea5e1593ad7c27" ++
  "65bfec01a72b2aee31539a113404a72a15fed0e3a088b9da3c1880d11efad97a59321e00c0ddee00f96e192a89d127a1ef7fc69ec4c3cdf187c6" ++
  "30632ef210f8d5e141078b12a5d46c4f59d435076f896e1f76d57f1da00bf607fb0e00df7eb924413fe552d1b54cb8475c48d63c92e1d0944a4f" ++
  "e2d22461830aed0cb806c388920f84ecfe5e4affc43a98d033b1cdd510b26aa598303c9b8cf2a2350e92d3b1db9cf91970f26ad5551385769df4" ++
  "6efe90c75784ebcc1206e75c53bfa3b5c2d0af7e25f6e391d7f97bcbe2fe6e2c038753237b073a100d38798c3b7ea16f462e0f149a0a5b4ef8c8" ++
  "7446fc92e30d06ce28d946ac0d83a70d47ca9d442916235915f336a663a8a4b9547012794d328d129d746a96229969fed66ba56517cc2ad5dbeb" ++
  "3aa35181a9743131c32709a8549c18a717facf217b739e0c7092462e7aef6840749faa8214d60d342a34423130fd729b300b9638bbb8343df3c2" ++
  "8aced6ef17448d1bedb5efa966cde0e0c959805867c4b06ac447c207d1dcdf8313a0bd870faebbef657a5d5917bf0762a613974cb6a3d945a7e6" ++
  "1584e8552495ee6297c40d276403cb7648cff66400c0933dade5e9559d725ea221dea961bf84bb3f29ccb8f3a8ce01f6b3f9ab727fb95d6be74e" ++
  "313caf4e18996220aba3eebb9658788e6d1c0fd21e1e8b649183f6be31bcfc7171418f41bf33008dbbceda5b29252554e8ec3ac27915a0d33aff" ++
  "4882fa6c03a9dc668c718e58044c93668ce383341799e08213fbcaf36a03f62aa7ae2e08efc0ec1a2f91341b5ed5f944176e6db5baca2fb921a9" ++
  "cfac7a1051d02efad4961ce67c102343f00221e99dc4e4a153f6247867a0f5bb988a7b4614e2c15aab23194fb55db17406068a2dab588f2cd35e" ++
  "5984c299bb278eefc6471fa0dad0b5ac68068b834821e25f94b78598114311d15b559b191d6e04b4f58f12b317886fd8b752f1e675f848cb247a" ++
  "43a33d1a2505eab22bc58d46d9c0867c6bab93d4069414de03c056503b2c320f33248f0d99293dad8298cb560213897aa05098cf1255b813b789" ++
  "026279bec87fa87c75b417c871f0d3d6cde46ea9bc4b00a80b000000000000007bcc610378828505789c2749b8f328c0370ea6dfa4f9bc0d89e0" ++
  "4f2227acb673dc844a6e21c9be2c0180d9d321b832cfc275291e343e0b1fef8aef44f4d7e291bb4d7394e78208ae5709de761e4595b24fd299b8" ++
  "4b69722e6900c0afc4407d0d6e5c822c9fc37e315614cf7f359e748f35c867e60d1ef927e3c6d71f37db6223b0ff2af350fb7da6e20168a42e53" ++
  "324eaa9043f0f3e8e52d929a1c3865c708a951ee74e39da8866e6683092e3a61c0781979afb1d853373ca4cc5469836b6e5d24f85f5c5d39c889" ++
  "7754787adf7faf94bf946a7ebda2f84fa7ef7e48917604d215de6bcd699acc64dbf50e8309eb0ce18e1aa55794c241f7e31f6d9fd6405f480c5f" ++
  "09b64fd9e021c87f8fc7b949f869ccdb75df0bce7fb6542455a2ea911efa6c96de656c26b97f4813017350364b5003b872d42555ef8d426c8807" ++
  "94a43785a55019246041761d32676a479f83cb9daa9a62b00488e8bbcd952c03736245b4e36ffddf9e874d8a0777262544e6d6a468a92d343de4" ++
  "2b19aa7c3119cafea2260696feebe948d6a9ab5d9e1ea101dab334e3e1e3a089d0fb5fca3e100aeb9bf14bcda0ceb2ba6cfb28b610487d907b8f" ++
  "58bb97c4663d7b4a8dfdc48a24088438df589b54486eab18b1dbe455ccd3524d6d092759b4b6b6f5ae226f121504f989b87cd691c53a9852159b" ++
  "9c13df504155829df6e29ab141291a3adcdade8df02dc032d9ba431a886e06b1081ef4f8843ce7a7642517392d3f9f240c2323ae24bd2c00ffa8" ++
  "a4935f32203ab91d39392cf90032f6add8b4480237071ce05686c3e040f6187b48f48f3cbce767c7f585a83c9f2e7e719aa1610e96e1441a1545" ++
  "d516f767a46b8ff60773f77d0732904ea1d161b50c76d1a3c7d2f6b5d21bc53698c688bca55e7ede98bb6f74af669fc9822dfde541967c301cc6" ++
  "f6751652740821fa173ece6123e7fff1c8745eee0e4f3f8bd38cea6f074b0133dbc9df158ef2a721509ad82f0d330ffa07eb968aef38f4886fe7" ++
  "0d6a8c7a70f07c6bb38fe9da08eec3e2ae6c42642c6f5ac896fd516b2432d8ab5c3a4413642d37767778c1fbffb52cc5e60aa1111293296db56b" ++
  "bd78de5b616d85d1594dd42b50e6ccebd5f394b23493c6df7f8cdb462e4ce56960d46a92b5dad9a2d817e263e741e4f4a4d1472299f0dcf1c475" ++
  "b941a35058efc0cef1d3cd9a70222e0bca2a7228c33cfb734eb5efa188f4095f0370b02e7ca48e397d31d5f16e201e0def1c0a7c24abf7d58770" ++
  "7029e99af5c7c3036dae34dc6aa5c7dc02ca1d6b775c96caf8771f5e9ea7d4fe756928228aedfe973d89e49b64c801a48ac3a19202f47a12ede3" ++
  "c613c70a758a82e3efb10569e689a82709425c2e2bdeda6bcc2248311c407d5f4d344d9c231596873af627a8ad09c8557c43b0a7f7a81e1223d0" ++
  "2216eabdc752d33b477dd894d63dbe4d4e862136da3cb97ef1fa97b1b147fe356500093b718d4cb6cbb4e942105848796bccf9e77cb36e617222" ++
  "466b7ad19c18b69fd29a70313903afaccfa51c0e3c21865356ea571eb5c4a940d79c8a0d94e1738325cb072ddcf345aa01387350e155e7e7fe09" ++
  "b6c9ba40a0ccd21d58afa2c1efb0ac368a266ac5ac44e5c23938e6f8e3b3423bf3586c38d3c87c35a849db2d7750e816ab376585ea32b66fa30c" ++
  "13583ef24700c6d6497f39a246916f735065595286bda87e3b15f63f0171e752f46b396c1c691434a6160c3134319b9108ed58bb3f12732496ef" ++
  "88593aa7fb70a0218fc68ac80478f3010accc5ea4ab8c371221478de67a93ac6e80150279fd72dee1c3d78d6701d1dc675e1b803603cb2e00f08" ++
  "cfd8de8486169b7aca201bf02bd2425ac382ed559ecf653847b885557ce874712fb7f9d7cc9228d0891b7d71ddfe39a172f3368088818e42eb20" ++
  "08e874f3c696e406eaaf16bbeb98aaf58913f015d234215721702ce337af93530800795e38af7ee357e3fb9c72aee3c334d240093a8e3921cd30" ++
  "bf8ff49b0b3b468850252d8c4ffa0b52da452c12a54bd83aef259088ae726848425fe269676adb0a116dd9d24a903fc80b93f313880e8a26e981" ++
  "5a59db604a81afb2765236476e3600b9f0430ba11cabe2fd5387c3349207f481d42e7651b560ab96a083c46f25e85d84f73638e977ac3f42c6c6" ++
  "9c6afe68db397a70f2f3e581d909f0fb960c1c7b6ef0004dae9489018984017c164140d424a512b8720444e3e07c193896633cb288586bd8ed26" ++
  "9f7057c3bcf352c37ff1b49862e55fe997d2c92886fc1fdad4a83cd50e092eb7e953099a5333f9c179e2170174256a87e5300fd641912ac51c63" ++
  "27bc39bc5c12510bdc7351b955b4215c2a15281b70f8988173292dbb550e23d2cbf5f72defa2f14686efb29f3778d96f4e2cfe5f48013751a4aa" ++
  "7d7d324154f8e8f37354ca0323a6afe3c621be523dadbdfc01b97a22cc0c3886d5e1c5cadfcc57f11be0d38cdbea52f59ff5be082e4e5a0298cf" ++
  "10d1a986536545e517863567c0708c59031fcfc8f52073735b2be9fea20781d75dcb0de31ad06ef0e47e63aefdd9ce38774f2728424118261dc8" ++
  "d29343e3fc81c1fa174045a5a9b96ab51efb12f2c1c372c14fe1b81a62aefa67b68df8644c94ab9ea2d1db78d232db58158fcfe89dddbc7ee732" ++
  "b4fd79cfc458efdefaf3d3358bfff613fd94c714a335ad7b17ffd90f8e7886b23b981af49ff5b6c381ad438225a8bb2721aada66f4b3c478ee20" ++
  "db38b02a2c469d7ae8a9bdb5c08b7503f5f28c5db50c025206f6fc4d4cff22467bc62e2ecf0611b2d917b951f73a05a7f2752de99d07fd4ad270" ++
  "99558bbbfb4fa2527110565520e7b66e0116221b26b5850f17bfd0e762838ee8e9c850acdb285c9076988e91690d5cff37154531726fa5a1c828" ++
  "b90581722ba342a0500bf831da4483f360ff9ff8ffaabad090542ca65b775ea2570079d953d0e88bcd3b91c9ce7a75dd8b0bfaa993662368bac5" ++
  "cce1ecca0c5aeffd294bb2b7550d6f16bde2fb9e8f5d081405ee5632d0c49a8a80710bfa11d067d8244e2aed11d22baaefa8f5a75b7b9834fa3e" ++
  "f7f661708280a3cdbeb6d04e83203d091322be58cc77c9b120db0621570e14d553315ab46bf256a8a4e4ccd056654f87ac312e18bcf8ba3f8a14" ++
  "4e7c6057af33ea6dd14a7b7f0bbbb83427d7897286dd81b5f9b0c48810a005d2697c5c3d756eeb206c3df0fa7a4a8a9f78ef5f2e633cb75280ad" ++
  "043f619a0317ba128c6279bfdd0e0b9462d15516cd8610a9081e67394b596a611ebab8e60e5999147b658e2e3f1b0d619ca19a15dba616d989ed" ++
  "3b5fdf64ba65648d8f79040954e88316d1f7cf8c7198543b4e496cebdc6e4b5acac1de2ce494095436c4951dfe7b15501ddd580b172e8345ce07" ++
  "4f9df462bf5662abca6ed0f657f1d4345cb517ee9b1ae0a4b17183eca8b871b1cda84fb6cf7c2e5a07bc9919c1667fe37bafd0e135ad48361f9c" ++
  "85428893ec95663839fa19e36702533bf84b317d65fd48fcd0be6e169d33bd2908564a989b5be4b46fb925b9cce76ab5554b6d5f9567488b940a" ++
  "2e7c2673d27e9477c57132db228475ed90efad0f0f5c134ce39a81799b7da238a8a6879b2160e5f4cbc39248f9643a6df63d215184e6c9ac0e40" ++
  "54eb399fc20505d850050e5d9ec8e09c07577477b161d6e21639815926366b8e5d1808fa7d13e4229abda15923f0a72c79f8c844aded3183e532" ++
  "a68bde9c53ac17486cfd21565b1247141214170c8e3ebb74e732509fe0eaf303626e7829cc844cf93f78407a6f2a633b0401293499eff773ee69" ++
  "71de50ddb055c90b84fe074c5377c775013673666fdc861538b7bac32e13d4cbf94b0fc14cc4540da418c81f0068ea057559400405780750a17b" ++
  "5580cb762194f97a614bc1b92a82cb86dc9e18a8ba93ed990f3b64b132424e73a673d7b31cd00735a0f683ab7e01487aa36e1d4603b1f3c2c677" ++
  "0c7ecdb37f3566231a67c3c9385545168d3c7e73485b5295aeb43c3192fff162cddcb37ec8b6f9998a3338f6450aa233c73e5e66bb44ee7607e7" ++
  "41b3d2714b342451fcc8b802aece9f2c2425bfee1a19cf1388084bcff65184f8634166ae180ec365030b976c3c79db5efac8dba897073137868a" ++
  "7ef987ceec0193b83491fa801e7b9d4eebf037f27b11f92e54d141082d7c14376f1bfbbaafa4c41586aae47071211e24c2712658e6c4c5c0fe62" ++
  "5c031ce11f58e80aa2ab450969997c314df5b03829a6a9adfad0321f8d4a640272f18a41094c640b01f12a001614a90a51dcde64dd3a68121b24" ++
  "2e1a81c0d0fe7281133f87a9de77b7b3a896449439a3b46fe5f2f0659242ef86fd082de39fa9a9b0a2fecda976674807d5e9001b90aa736003ac" ++
  "e808b4787ce75bc9ea651bb74ca3c7224daf36643231813553843c24621d68bcf863dcc63052bed8d96955a8139b78cec3407a1c0cc6c84444cd" ++
  "45f91e7efb3002a145dd1e9fb906a0dc0b7228797c36a60fb6faf698092dc55c4fcb26c2bff230092ffef5c803d20abc75a293d397cf365d2bf5" ++
  "e30de28bde0de5383749ee57319ea605a36ae5c6de522988620e6845e5c14b711d996bbd022b2751277d9f6c69f3c3e23c40f3048ef9a742af2f" ++
  "8b7de2be019bf1cc92b80d198eebe0e00fa8f46ae5002c6520c36ab4134a4954b3489aee4996594d88561b5fd7637e7f019137ad968764408905" ++
  "b264dbdfbf45580efd779918cbc4620248543ac2c14fd5bdc468c13bfca3687567e8082fa68570e3e30abfb39c60582ae29e12f7149ff38d1d51" ++
  "09c29afc23e28ab472eb979a0571d33f46ec04c8ebe9f1a7289c5ab292a5b6d2b02b0a413b9873965c0d1eaa4eca91b972a50ba8d7fef1b2e8a4" ++
  "b94de5ddb1b9d3147331488fed97943d04e2b905be56135629938740f079da96fee4b5d0b75fe69d7aba8d662f5c25e6ee43ad4a90d624685e4e" ++
  "f996345d3b1a423e98e21da69115c06ac0f456c1631e8d3f756b8d9048336bca95fe637fb8b309d09a01cbb2749a95f9e341c11795cf248d97aa" ++
  "4dc4bb0f311036badd9bba89d9d0bc7839c9f4709a0ed9fe014f169ffe6809bba391eb240158167ad872e0939cb2541bdb1bcbe62aaddf4f64f6" ++
  "93c8b0f23bd18d1bd0453ad3ed738c8cb9449aeda4fc7cd921738337232d94adbcacd291d14a6b84c7175afee50d1196a9d4ac94be3e1eb98e8f" ++
  "40cb7a0d868bec1a49210f0e62f769089497be1e919d5b5191e9e4fc41ac56fa9109143dae26b6795c77fa0b607059644e941f89ec0bc2b5e4ca" ++
  "c1556d55430e90f72824d8f743e1535a22632343ea02189bcf35b24eb12692b5f883973f5ee90a149372a3ca6681cabdfd87cf90500712df7ce1" ++
  "b0df1da5930b2e5ea590c0ac481099db56a6838acff9bebc881189f76ac6db977c4f22abcd369e1bed8a9d6b224f89dd8fd967da112bd721adde" ++
  "319725e77ff87a65b94aa3feef8c9acb414b0398555045d69cae7158aa0b7feb680c72f6552db1b60d19bb9998861be662526c74db1846242878" ++
  "09ebc58c92744c6001d04619afba5e490677f8f624dc8a8d5292aeaab377db064721042732c9fd65b528f3ab0ed633a1ba2bf7c66a94f9b3dca0" ++
  "6f80ecaec3a260ccee42e3bfd11fbd691ee765419d17b0a426715f7c6901677276fa2aa9bb29a3bd311699905b66ca75457cf9e3ddc72326926a" ++
  "58277c3a1e9709eaab1a3bd61ac08b387208aaf0f8f285ea471dc0357d1aa265e10c14e30013e1aab8107ae55ab397463bd311521d43dedd7aa1" ++
  "5250365f3290835f23e63513194829ea999bb7eb4b458455f8253202269af31a77dbd08e2de18dc6c168b4cac9113d788ba3350b1978f3dbaa4d" ++
  "3a1683a0054ffce29b080c74709b07e649acf4e101404258fcd41f0804deb338cbe94033f09cc7b71fd985c5dcb5ef7b2643f34683d3c3a4cb23" ++
  "48419d6ee46ef3a4f5071939b888be129498e9a987ab1e08035c0e4d1129a392df97c6aee9c64e0a6d0eb0c6bad8d1084810c735568466c49e91" ++
  "4cff65a30794df13b6ae0211a670f139a553b51f18b6ead69b4cca3a814276cab485584bc8423fbf5d918917811b6512412283858c86c13eca61" ++
  "3a9a983404697fbd9902b07f22d534d665acc9548741feb635dafa2d7fddd1cf3127abad8004794d73e7be14aee28063076a022417fb11e28548" ++
  "96eca7cebb7ae20278d1088fb1cf43839436282c5a1b4708531df53c5fdd5f07b6994614614edf4e8380b115134338364c82ed8c5435bde78333" ++
  "fecf5d6f8bb4c68816cc463e55ac8dbf7583cbb9b7c04c422619cec3075cd00546cb9f87f216db34e58a1fecbc277c002f984cda6d5d1ebc7833" ++
  "dc1a74c965003054aef3ccf9a712203ca28e406051ad937450ff327fcdc060125d9c0ca7429209c881d2ee2187d06b4138912a02b744292ea626" ++
  "8dc96ded0d2406865879c89f3da1cca660fc0ef90b2be6c3f2e27579ab49bf6b27dd034a14a1d9420fe42dc32920fa851521aa9a48ccc9bb09d9" ++
  "95718ced59ed2b04e10375601fd6ac05a8cd4619be23bd730bbe9ef79fba9d035490651061b1fc16d2e51102026782250b80346c8fb2b9e71819" ++
  "1d439a4bb3341356655df5ac2f838518d811b99782143484d10efbae812c58ccf0189de281a42fa8b8301a6c22712dcb1967bbfa07bc0ea22afc" ++
  "a80a4bbd87e21c06b5c3817133d2414918bbcd6c68c312268f21b949f1edec47cf3887294c241927cbce85319118cfb0f7ef0fe9283dc621029d" ++
  "6538bca2b02e06729742fe6307d0c942ca08df291c93c72c8af5b438714b4ca95982893d8861e47bea905edb1a02683b3d3992e2021f180a7bde" ++
  "78520da71e790fa4cadcc6216a977b3a34bc6427a4df8677e4d7e48265a0ef9819f47c906129b77174416dc111b20c7e9e08457d532594562882" ++
  "ce4dfdff0a397be13032833007433b0e3ad52e4d04d4603fefb1c2cd2954e2505d2b275640d5ec4938277456aa2c665ec6dd174cfdf71f9ca28a" ++
  "00b0a8384ecbb3b6c02f744d172e97dc3206afd5057fcfdcc1aeaca9bca660b4c3ec3106ec0bfad6eca126ca4a5f5d74d1379d9f013b1b10dac5" ++
  "9bb3392aa8419caa149da8a8ee83e18da99b721441baa2bd100cd352b6ded4aaa40e2d6e52466a550a75c5c86beaf7aae06d39a9e24e7e650848" ++
  "8f610b47fcd42b2875d4504ccd374a2b7bd14b82544892b30370894c8407316ce8e774df0a344a88f64358e39a7e0771d3949fd77318edf15a0f" ++
  "be42e443f27b8b1bb3257a2901d041b2ef790f59eac9bed04b4dd7ba2058d52408037a2eb87f1fa9bdc9671a824853c5caa10db27782a69fbd97" ++
  "e405cc0453679bf5b3e4fa9e7adb55f053d733347c0113e8b60dc447deeeb6fdbdeb4302145a30fd86dcac7d4d67027bd8710de0ee3ce0504531" ++
  "b169631c23d0c142fe7331f3debcea34e32a544a62ca376c8e1b872a4d4e05025f2f95e0e69be2c9025b9eecfdf063a98ff91d583fa74f039670" ++
  "02b5dfe3afddc144fc7a9bebb545de5eb7ad3f4573259557cf892500299bedd7d3480fca516efdca7c2a63e581fe6ad1b4c737055faedd703a30" ++
  "d3f5a0ce7fa87cb136c31dfa2a9f238afc80d06a42b75251f16255e3f40101e321a755c34390a94cc6011d9f5734410df0c9c4b4d51ca284b1b0" ++
  "09a9033160856e8305be83baba4b27e520bd614c4c8d60fb04e89afd68217a58d1441079addf8d3a237a004583908297b6198121bca388f336ad" ++
  "ba5a54797ad8f3c7821b7aa5f779cef65f88540aea7cb76bda6df2c654770c5ded84d5dc28409674e47508ac53c727910bcba18656d191d73642" ++
  "69540ea346dfcd5bd78f13a18f0db8569149978acf76f29af41f355a25b946e762f731adaeceaffab0befc0540aa6ce65f04a902555bcf1b3b1d" ++
  "b09ba472dfa9294277dbaf2347eb54c396db018e0629baa0ff005fe12f799eba1a7a6c36b97d0600fdcb9a96a4e0b6d5227965b438c6fd5c2b85" ++
  "2700cf318b47879032a80bf6f459fd303eaae5d81213a0caffec1c049a4260f94863b28d832e1a6b49edd5b066dbb03cbe46509a0789abf5d066" ++
  "92c2857a1b22b02b78ef79ad14c4f5ab3502de77cb290b51620f0b4f97f7f3e30050e02f49d25f97d4733406c654f338c0f5bf164dcc77f10a7d" ++
  "a66a6c4f3744e6a34504c4b2b641d5bad9a271a473a3e58f737a909724714020c47c7414956184650c8fd9b4937db7cb6a28904ed9e7c2aac9d2" ++
  "35ca932ccd643811d9f89d7fb519fa5539af801a6c88336f11ea144a51669a75e59e0d0cf4d0e6946c7218aa35e5f928cd89658644a9b85ad336" ++
  "f06cbf7cbd25a5bf8f0d01e28285a47187b4fef380a51ba6bebb23fca26fe6911ea584c8e8a4b2a4f1b32f1aa857f89fd7adc14a41c52b890687" ++
  "eeef3c43ef95f6fc8411638c6641da786a7ce04d880e0c3f1496e049c45cc17f4da7987c829aeed726ae0a5cef6231c2c69037629054d22936c7" ++
  "d3993f2499daeaa8d51d2d3b9f66c47132c402b3c4d02d88ef66d0b5c834d2f49f30ba2cc07c4019e557be94f2ddb6c0a1b58936f9070c70147a" ++
  "ca14b462ad9d1e2c56fb586a0acfbb45891b5c1ad6863b64c057ac5fdd8daa87f1ba1f5a6977bd5dcf9b0512cd8258a182917f65e1c09e9734ab" ++
  "45c92bc115a4b1b80dbd165e7df2ab53adcf203aef237311e2e1d118e2347978658508e1fdd373064c7c87adf1c46e3cd8f44c527ac559c35cb7" ++
  "27ab8e065e161d2a70af60cd307a7e51834ecfd694a241417f43dc3a29e744ff9c1e29fbb4b3f3c7cc1677a61324da676434d0c8e67a0d084252" ++
  "b11412efc210bedbde9229002fac0465e1372484c34a23ddd5fc8067ed2e149703265474efa1c5c49c594a22075c50ba67876e199c68412099ac" ++
  "813c18ac435b766cdb4cb937ec352b2091293fb6708406d23d422f0ba0954b8e8f682851da7de633b15962679e3c9e01cb4afb228e87c8943e5c" ++
  "3f85523233a7e904d103e675cc67ce37f8cef4097e08c0e0ead1df3a8327f0f5489c7d377b1322a7c8c7557412122151778535ecd0083371a8a2" ++
  "cd08013c2a20997ebe26189a20d77fbb66cde779c3b3a2967d0919cc8b3408dfe73696fe9250e5250c2efd8913a563bbdf64b5d41dda78a87c34"

def rustKatEvalPoint : Array GoldilocksExt5 := parseExt5Csv rustKatEvalPointHex
def rustKatTargets : Array GoldilocksExt5 := parseExt5Csv rustKatTargetsHex
def rustKatTransparentProof : ByteArray := hexToBytes rustKatTransparentProofHex
def rustKatZkProof : ByteArray := hexToBytes rustKatZkProofHex


end CryptixTest.CertiWHIR

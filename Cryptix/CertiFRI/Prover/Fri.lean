import Cryptix.CertiFRI.Pcs
import Cryptix.CertiFRI.MultiArity
import Cryptix.Ntt.Goldilocks
import Cryptix.Merkle.Blake2b8Way
import Cryptix.CertiFRI.Prover.Transcript
import Cryptix.CertiFRI.Prover.Mmcs

/-!
# Multi-Arity Tensor-Batched FRI Prover (`v7` & `v7-zk`)

Pure-Lean (`Init`-only, zero Mathlib, zero `partial`, zero FFI) multi-arity
tensor-batched FRI commit, fold, PoW-grind, and query prover over Goldilocks
(`p = 2^64 - 2^32 + 1`) and `GoldilocksExt5` (`X^5 - 3`), matching
`Cryptix.CertiFRI.Fri.verifyClaimsTensorMultiArity` and
`Cryptix.CertiFRI.Fri.verifyClaimsFromTensorMultiArity` bit-for-bit!

## Capabilities

* Supports all blowups (`logBlowup = 2, 3, 4, ...`, covering `innerLb2JohnsonParams`,
  `innerLb3Params`, `innerLb4Params`, and `ep1Lb4Params`).
* Supports arbitrary per-round variable folding schedules derived via
  `Cryptix.CertiFRI.Fri.scheduleOfShape` (`maxLogArity = 1` binary 2-ary folding,
  `maxLogArity = 2` 4-ary, `maxLogArity = 3` 8-ary folding).
* Supports both:
  - **Transparent `v7`:** unsalted 64-byte `BLAKE2b-512` `PrunedPaths Digest64`
    (`v7InputMmcs`, `v7FriMmcs`).
  - **Hiding `v7-zk`:** 64-byte keyed leaf salts
    `HidingMultiProof Salt64 (PrunedPaths Digest64)` (`v7ZkInputMmcs`, `v7ZkFriMmcs`).
* Uses Montgomery batch inversion (`ext5BatchInv`) for reduced openings and
  precomputed `(-2)⁻¹ · (ω_h⁻¹)^{bitrev(k)}` for folding passes (1 scalar field
  inversion per folding pass instead of `O(N)` inversions).
* Uses 8-way batched `BLAKE2b-512` PoW grinding (`grindPow`) and 8-way Merkle
  tree construction (`buildMerkleTree8Way`).
-/

namespace Cryptix.CertiFRI.Prover

open Cryptix.CertiFRI
open Cryptix.CertiFRI.Fri
open Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.P3
open Cryptix.Ntt.Goldilocks
open Cryptix.Merkle.Blake2b8Way

/-! ## Building Opening Claims from Committed Polynomial Batches -/

/-- Build `Array (CommitmentOpening GoldilocksExt5 Digest64)` by evaluating each
committed matrix's column polynomials at its requested opening points. -/
def buildOpeningClaims (batches : Array CommittedPolyBatch)
    (openPoints : Array (Array (Array GoldilocksExt5))) :
    Array (CommitmentOpening GoldilocksExt5 Digest64) :=
  Array.ofFn (n := batches.size) fun b =>
    let batch := batches[b]
    let bPts := openPoints.getD b.val #[]
    let mats : Array (MatrixOpening GoldilocksExt5) :=
      Array.ofFn (n := batch.polys.size) fun m =>
        let pm := batch.polys[m]
        let mPts := bPts.getD m.val #[]
        let pts : Array (PointOpening GoldilocksExt5) := mPts.map fun z =>
          { point := z, values := pm.evalAt z }
        { logDegree := pm.logDegree, points := pts }
    { commitment := batch.root, matrices := mats }

/-! ## Tensor-Batched Reduced Openings (with Montgomery Batch Inversion) -/

/-- Compute `∑_{c < width} colWeights[c] * claimed[c]` in `GoldilocksExt5`. -/
private def dotExt5 (colWeights claimed : Array GoldilocksExt5) (width : Nat) : GoldilocksExt5 :=
  (go colWeights claimed width 0 Ext5U64.zero).toExt5
where
  go (w v : Array GoldilocksExt5) : Nat → Nat → Ext5U64 → Ext5U64
    | 0, _, acc => acc
    | rem + 1, c, acc =>
      let wc := Ext5U64.ofExt5 (w.getD c GoldilocksExt5.zero)
      let vc := Ext5U64.ofExt5 (v.getD c GoldilocksExt5.zero)
      go w v rem (c + 1) (acc.add (wc.mul vc))

/-- Compute `∑_{c < width} colWeights[c] * embed(mat[row, c])` using 5-mul
base-field scaling per column (avoiding full 25-mul extension multiplication). -/
private def dotColWeightsWithBaseRow (colWeightsU64 : Array Ext5U64) (mat : BaseMatrix)
    (row : Nat) : Ext5U64 :=
  let baseOff := row * mat.width
  go colWeightsU64 mat.data baseOff mat.width 0 Ext5U64.zero
where
  go (w : Array Ext5U64) (data : Array UInt64) (baseOff : Nat) :
      Nat → Nat → Ext5U64 → Ext5U64
    | 0, _, acc => acc
    | rem + 1, c, acc =>
      let val := data.getD (baseOff + c) 0
      let wc := w.getD c Ext5U64.zero
      go w data baseOff rem (c + 1) (acc.add (wc.scaleBase val))

/-- Compute the reduced-opening evaluation vector of length `2^(n - j)` at
domain level `j`, combining all opening groups `ops` at height `n - j` via
`TensorSchedule`. Returns `none` if `ops` is empty. -/
def computeReducedOpeningAtLevel (batches : Array CommittedPolyBatch)
    (n j : Nat) (ops : List OpeningRef) (sched : TensorSchedule GoldilocksExt5)
    (points values : Array GoldilocksExt5) : Option (Array GoldilocksExt5) :=
  if ops.isEmpty then none
  else
    let h := n - j
    let domSize := 1 <<< h
    let ωPows := powersU64 (twoAdicGen h) domSize
    let colWeightsU64 := sched.colWeights.map Ext5U64.ofExt5
    let initRo := Array.replicate domSize GoldilocksExt5.zero
    some (opsLoop batches h domSize ωPows colWeightsU64 sched points values ops 0 initRo)
where
  buildDenoms (z : GoldilocksExt5) (ωPows : Array UInt64) (h : Nat) :
      Nat → Nat → Array GoldilocksExt5 → Array GoldilocksExt5
    | 0, _, out => out
    | rem + 1, idx, out =>
      let x := glMul COSET_SHIFT (ωPows.getD (reverseBitsLen idx h) 0)
      let denom := z.sub (GoldilocksExt5.embed (toGoldilocks x))
      buildDenoms z ωPows h rem (idx + 1) (out.push denom)
  accumRows (mat : BaseMatrix) (colWeightsU64 : Array Ext5U64) (wOpen claimedDot : Ext5U64)
      (invDenoms : Array GoldilocksExt5) :
      Nat → Nat → Array GoldilocksExt5 → Array GoldilocksExt5
    | 0, _, ro => ro
    | rem + 1, idx, ro =>
      let openedDot := dotColWeightsWithBaseRow colWeightsU64 mat idx
      let diff := claimedDot.sub openedDot
      let invD := Ext5U64.ofExt5 (invDenoms.getD idx GoldilocksExt5.zero)
      let term := (wOpen.mul diff).mul invD
      let cur := Ext5U64.ofExt5 (ro.getD idx GoldilocksExt5.zero)
      accumRows mat colWeightsU64 wOpen claimedDot invDenoms rem (idx + 1)
        (ro.setIfInBounds idx (cur.add term).toExt5)
  opsLoop (batches : Array CommittedPolyBatch) (h domSize : Nat) (ωPows : Array UInt64)
      (colWeightsU64 : Array Ext5U64) (sched : TensorSchedule GoldilocksExt5)
      (points values : Array GoldilocksExt5) :
      List OpeningRef → Nat → Array GoldilocksExt5 → Array GoldilocksExt5
    | [], _, ro => ro
    | o :: rest, oIdx, ro =>
      let z := points.getD o.pointIdx GoldilocksExt5.zero
      let wOpen := Ext5U64.ofExt5 (sched.openWeights.getD oIdx GoldilocksExt5.zero)
      let claimed := Fri.claimedRow values o
      let claimedDot := Ext5U64.ofExt5 (dotExt5 sched.colWeights claimed o.width)
      let denoms := buildDenoms z ωPows h domSize 0 (Array.mkEmpty domSize)
      let invDenoms := ext5BatchInv denoms
      let mat := (batches.getD o.batch default).polys.getD o.matrix default
      let ro' := accumRows mat.lde colWeightsU64 wOpen claimedDot invDenoms domSize 0 ro
      opsLoop batches h domSize ωPows colWeightsU64 sched points values rest (oIdx + 1) ro'

/-! ## Multi-Arity FRI Folding (1 Scalar Inversion per Pass) -/

/-- Perform one binary FRI fold pass on bit-reversed evaluation vector `evals`
of length `2^curH` (`curH = n - curLevel`) with challenge `beta`, producing a
bit-reversed vector of length `2^(curH - 1)`.

Matches `Cryptix.CertiFRI.Fri.foldRow` identically using
`(-2 · ω_{curH}^{bitrev(k)})⁻¹ = (-2)⁻¹ · (ω_{curH}⁻¹)^{bitrev(k)}`. -/
def foldBinaryPass (evals : Array GoldilocksExt5) (curH : Nat) (beta : GoldilocksExt5) :
    Array GoldilocksExt5 :=
  let halfH := curH - 1
  let halfN := 1 <<< halfH
  let ωPows := powersU64 (twoAdicGen curH) halfN
  let ωInvPows := powersU64 (twoAdicInvGen curH) halfN
  let invNeg2 := glInv (glNeg 2)
  let betaU := Ext5U64.ofExt5 beta
  go evals ωPows ωInvPows invNeg2 betaU halfH halfN 0 (Array.mkEmpty halfN)
where
  go (evals : Array GoldilocksExt5) (ωPows ωInvPows : Array UInt64) (invNeg2 : UInt64)
      (betaU : Ext5U64) (halfH : Nat) :
      Nat → Nat → Array GoldilocksExt5 → Array GoldilocksExt5
    | 0, _, out => out
    | rem + 1, k, out =>
      let rev := reverseBitsLen k halfH
      let x := ωPows.getD rev 0
      let invNeg2x := glMul invNeg2 (ωInvPows.getD rev 0)
      let e0 := Ext5U64.ofExt5 (evals.getD (2 * k) GoldilocksExt5.zero)
      let e1 := Ext5U64.ofExt5 (evals.getD (2 * k + 1) GoldilocksExt5.zero)
      let betaMinusX := { betaU with c0 := glSub betaU.c0 x }
      let folded := e0.add ((betaMinusX.mul (e1.sub e0)).scaleBase invNeg2x)
      go evals ωPows ωInvPows invNeg2 betaU halfH rem (k + 1) (out.push folded.toExt5)

/-- Perform a `2^logArity`-ary FRI fold round (`logArity` iterated binary
passes with challenges `β, β^2, ..., β^(2^(logArity - 1))`), matching
`Cryptix.CertiFRI.Fri.foldRowMulti` identically. -/
def foldMultiArityRound (evals : Array GoldilocksExt5) (curH logArity : Nat)
    (beta : GoldilocksExt5) : Array GoldilocksExt5 :=
  go logArity curH beta evals
where
  go : Nat → Nat → GoldilocksExt5 → Array GoldilocksExt5 → Array GoldilocksExt5
    | 0, _, _, cur => cur
    | a + 1, h, b, cur =>
      let next := foldBinaryPass cur h b
      go a (h - 1) (b.mul b) next

/-- Combine folded codeword with the next level's reduced opening:
`folded[g] + (beta ^ (2^logArity)) * roNext[g]`. -/
private def combineWithNextRo (folded roNext : Array GoldilocksExt5)
    (beta : GoldilocksExt5) (logArity : Nat) : Array GoldilocksExt5 :=
  let factor := Ext5U64.ofExt5 (fieldPowTwo beta logArity)
  let n := folded.size
  go folded roNext factor n 0 (Array.mkEmpty n)
where
  go (folded roNext : Array GoldilocksExt5) (factor : Ext5U64) :
      Nat → Nat → Array GoldilocksExt5 → Array GoldilocksExt5
    | 0, _, out => out
    | rem + 1, g, out =>
      let f := Ext5U64.ofExt5 (folded.getD g GoldilocksExt5.zero)
      let r := Ext5U64.ofExt5 (roNext.getD g GoldilocksExt5.zero)
      go folded roNext factor rem (g + 1) (out.push (f.add (factor.mul r)).toExt5)

/-- Extract the `arity - 1` sibling values of `fullRow` excluding `idxInGroup`,
in ascending slot order (exact inverse of `Fri.placeRowMulti`). -/
private def extractSiblings (fullRow : Array GoldilocksExt5) (arity idxInGroup : Nat) :
    Array GoldilocksExt5 :=
  go fullRow idxInGroup arity 0 (Array.mkEmpty (arity - 1))
where
  go (fullRow : Array GoldilocksExt5) (idxInGroup : Nat) :
      Nat → Nat → Array GoldilocksExt5 → Array GoldilocksExt5
    | 0, _, acc => acc
    | rem + 1, j, acc =>
      let acc' :=
        if j == idxInGroup then acc
        else acc.push (fullRow.getD j GoldilocksExt5.zero)
      go fullRow idxInGroup rem (j + 1) acc'

/-! ## Generic Commit-Phase / Query-Phase Core Shared by `v7` and `v7-zk` -/

/-- State produced by the FRI commit phase before query openings. -/
private structure CommitPhaseResult where
  commitRoots : Array Digest64
  commitPowWitnesses : Array Goldilocks
  commitTrees : Array Ext5ProverData
  finalPoly : Array GoldilocksExt5
  queryPowWitness : Goldilocks
  indices : Array Nat
  rng : Csprng

/-- Run the full FRI commit phase + final polynomial extraction + query PoW
grinding + query index sampling from transcript state `st` right after
`values` have been absorbed. -/
private def runCommitAndQueryChallenges (mode : V7Mode) (params : FriParams)
    (shape : ClaimShape) (arities : List Nat) (batches : Array CommittedPolyBatch)
    (points values : Array GoldilocksExt5) (st : V7ProverTranscript) (rng : Csprng)
    (maxPowIters : Nat) : Option CommitPhaseResult := do
  let n := Fri.logMaxHeight params.logBlowup shape
  let rounds := arities.length
  let (sched, st1) := TensorSchedule.sample v7Challenger st (Fri.maxWidth shape)
    (Fri.maxOpeningsPerHeight params.logBlowup shape)
  let ros : Array (Option (Array GoldilocksExt5)) :=
    Array.ofFn (n := rounds + 1) fun r =>
      let j := cumLogArity arities r.val
      let ops := Fri.levelOpenings params.logBlowup shape n j
      computeReducedOpeningAtLevel batches n j ops sched points values
  let initEval ← ros.getD 0 none
  let (roots, pows, trees, finalEval, stAfterCommit, rngAfterCommit) ←
    commitRounds mode params.commitPowBits maxPowIters n ros arities 0 0 initEval
      #[] #[] #[] st1 rng
  let allFinalCoeffs := ext5InttBitRev finalEval params.logFinalHeight
  let finalPoly := allFinalCoeffs.extract 0 params.finalPolyLen
  let stAfterFinal := v7Challenger.observeAll stAfterCommit
    (Fri.finalMessageMulti arities finalPoly)
  let (queryPowWitness, stAfterQueryPow) ← grindPow stAfterFinal params.queryPowBits maxPowIters
  let indices := (v7Challenger.sampleIndices n params.numQueries stAfterQueryPow).toArray
  some {
    commitRoots := roots
    commitPowWitnesses := pows
    commitTrees := trees
    finalPoly
    queryPowWitness
    indices
    rng := rngAfterCommit }
where
  commitRounds (mode : V7Mode) (commitPowBits maxPowIters n : Nat)
      (ros : Array (Option (Array GoldilocksExt5))) :
      List Nat → Nat → Nat → Array GoldilocksExt5 →
      Array Digest64 → Array Goldilocks → Array Ext5ProverData →
      V7ProverTranscript → Csprng →
      Option (Array Digest64 × Array Goldilocks × Array Ext5ProverData ×
        Array GoldilocksExt5 × V7ProverTranscript × Csprng)
    | [], _, _, cur, roots, pows, trees, st, rng =>
      some (roots, pows, trees, cur, st, rng)
    | a :: rest, i, cum, cur, roots, pows, trees, st, rng =>
      let arity := 1 <<< a
      let curH := n - cum
      let nextH := curH - a
      let mat := Ext5Matrix.ofFlatExt5 nextH arity cur
      let (root, tree, rng1) :=
        match mode with
        | .transparent =>
          let (r, t) := commitExt5Transparent #[mat]
          (r, t, rng)
        | .zk =>
          let (rng', seed) := rng.nextSeed32
          let (r, t) := commitExt5Zk #[mat] seed
          (r, t, rng')
      let st1 := v7Challenger.observe st (.digest root)
      match grindPow st1 commitPowBits maxPowIters with
      | none => none
      | some (w, st2) =>
        let (beta, st3) := v7Challenger.sampleExt st2
        let folded := foldMultiArityRound cur curH a beta
        let nextCur :=
          match ros.getD (i + 1) none with
          | some roNext => combineWithNextRo folded roNext beta a
          | none => folded
        commitRounds mode commitPowBits maxPowIters n ros rest (i + 1) (cum + a) nextCur
          (roots.push root) (pows.push w) (trees.push tree) st3 rng1

/-! ## Public Transparent `v7` & Hiding `v7-zk` Multi-Arity FRI Provers -/

/-- Transparent `v7` FRI proof type (`PrunedPaths Digest64`). -/
abbrev V7FriProof : Type :=
  FriProof Goldilocks GoldilocksExt5 Digest64 (PrunedPaths Digest64) (PrunedPaths Digest64)

/-- Hiding `v7-zk` FRI proof type (`HidingMultiProof Salt64 (PrunedPaths Digest64)`). -/
abbrev V7ZkFriProof : Type :=
  FriProof Goldilocks GoldilocksExt5 Digest64
    (HidingMultiProof Salt64 (PrunedPaths Digest64))
    (HidingMultiProof Salt64 (PrunedPaths Digest64))

/-- **Protocol-embedded transparent `v7` multi-arity FRI prover:**
Starts from caller transcript state `st` (after commitments & opening points
were already bound), absorbs `values`, and emits a `V7FriProof` accepted by
`Cryptix.CertiFRI.Fri.verifyClaimsFromTensorMultiArity v7InputMmcs v7FriMmcs v7Challenger`. -/
def proveFriFromTensorV7 (params : FriParams) (batches : Array CommittedPolyBatch)
    (claims : Array (CommitmentOpening GoldilocksExt5 Digest64)) (st : V7ProverTranscript)
    (maxPowIters : Nat := 1 <<< 20) : Option V7FriProof := do
  let shape := Fri.claimShape claims
  let points := Fri.claimPoints claims
  let values := Fri.claimValues claims
  let n := Fri.logMaxHeight params.logBlowup shape
  let arities := Fri.scheduleOfShape params shape
  let stVal := v7Challenger.observeAll st (values.toList.map .ext)
  let dummyRng := Csprng.init ByteArray.empty
  let res ← runCommitAndQueryChallenges .transparent params shape arities batches
    points values stVal dummyRng maxPowIters
  let inputOpenings : Array (BatchOpening Goldilocks (PrunedPaths Digest64)) :=
    Array.ofFn (n := batches.size) fun b =>
      let batch := batches[b]
      let shift := n - batch.proverData.tree.topLogHeight
      let bIdx := res.indices.map (· >>> shift)
      openBaseTransparent batch.proverData bIdx
  let commitPhaseOpenings : Array (CommitPhaseStep GoldilocksExt5 (PrunedPaths Digest64)) :=
    Array.ofFn (n := arities.length) fun i =>
      let a := arities.getD i.val 1
      let arity := 1 <<< a
      let cum := cumLogArity arities i.val
      let cumNext := cum + a
      let rIdx := res.indices.map (· >>> cumNext)
      let tree := res.commitTrees.getD i.val default
      let (opened, openingProof) := openExt5Transparent tree rIdx
      let siblingValues : Array (Array GoldilocksExt5) :=
        Array.ofFn (n := params.numQueries) fun t =>
          let fullRow := (opened.getD t.val #[]).getD 0 #[]
          let idxInGroup := (res.indices.getD t.val 0 >>> cum) % arity
          extractSiblings fullRow arity idxInGroup
      { logArity := a, siblingValues, openingProof }
  some {
    commitPhaseCommits := res.commitRoots
    commitPowWitnesses := res.commitPowWitnesses
    inputOpenings
    commitPhaseOpenings
    finalPoly := res.finalPoly
    queryPowWitness := res.queryPowWitness }

/-- **Standalone transparent `v7` multi-arity FRI prover:**
Absorbs commitments, opening points, and claimed values from `init`, returning
`(claims, proof)` accepted by
`Cryptix.CertiFRI.Fri.verifyClaimsTensorMultiArity v7InputMmcs v7FriMmcs v7Challenger init params`. -/
def proveFriTensorV7 (params : FriParams) (batches : Array CommittedPolyBatch)
    (openPoints : Array (Array (Array GoldilocksExt5))) (init : V7ProverTranscript)
    (maxPowIters : Nat := 1 <<< 20) :
    Option (Array (CommitmentOpening GoldilocksExt5 Digest64) × V7FriProof) := do
  let claims := buildOpeningClaims batches openPoints
  let commitments := claims.map (·.commitment)
  let points := Fri.claimPoints claims
  let stPre := v7Challenger.observeAll init
    (commitments.toList.map .digest ++ points.toList.map .ext)
  let proof ← proveFriFromTensorV7 params batches claims stPre maxPowIters
  some (claims, proof)

/-- **Protocol-embedded hiding `v7-zk` (`64 B` salted) multi-arity FRI prover:**
Starts from caller transcript state `st`, absorbs `values`, draws fresh `64 B`
salt seeds per folding round from `rng`, and emits `(rng', proof)` accepted by
`Cryptix.CertiFRI.Fri.verifyClaimsFromTensorMultiArity v7ZkInputMmcs v7ZkFriMmcs v7Challenger`. -/
def proveFriFromTensorV7Zk (params : FriParams) (batches : Array CommittedPolyBatch)
    (claims : Array (CommitmentOpening GoldilocksExt5 Digest64)) (st : V7ProverTranscript)
    (rng : Csprng) (maxPowIters : Nat := 1 <<< 20) : Option (Csprng × V7ZkFriProof) := do
  let shape := Fri.claimShape claims
  let points := Fri.claimPoints claims
  let values := Fri.claimValues claims
  let n := Fri.logMaxHeight params.logBlowup shape
  let arities := Fri.scheduleOfShape params shape
  let stVal := v7Challenger.observeAll st (values.toList.map .ext)
  let res ← runCommitAndQueryChallenges .zk params shape arities batches
    points values stVal rng maxPowIters
  let inputOpenings :
      Array (BatchOpening Goldilocks (HidingMultiProof Salt64 (PrunedPaths Digest64))) :=
    Array.ofFn (n := batches.size) fun b =>
      let batch := batches[b]
      let shift := n - batch.proverData.tree.topLogHeight
      let bIdx := res.indices.map (· >>> shift)
      openBaseZk batch.proverData bIdx
  let commitPhaseOpenings :
      Array (CommitPhaseStep GoldilocksExt5 (HidingMultiProof Salt64 (PrunedPaths Digest64))) :=
    Array.ofFn (n := arities.length) fun i =>
      let a := arities.getD i.val 1
      let arity := 1 <<< a
      let cum := cumLogArity arities i.val
      let cumNext := cum + a
      let rIdx := res.indices.map (· >>> cumNext)
      let tree := res.commitTrees.getD i.val default
      let (opened, openingProof) := openExt5Zk tree rIdx
      let siblingValues : Array (Array GoldilocksExt5) :=
        Array.ofFn (n := params.numQueries) fun t =>
          let fullRow := (opened.getD t.val #[]).getD 0 #[]
          let idxInGroup := (res.indices.getD t.val 0 >>> cum) % arity
          extractSiblings fullRow arity idxInGroup
      { logArity := a, siblingValues, openingProof }
  some (res.rng, {
    commitPhaseCommits := res.commitRoots
    commitPowWitnesses := res.commitPowWitnesses
    inputOpenings
    commitPhaseOpenings
    finalPoly := res.finalPoly
    queryPowWitness := res.queryPowWitness })

/-- **Standalone hiding `v7-zk` (`64 B` salted) multi-arity FRI prover:**
Absorbs commitments, opening points, and claimed values from `init`, returning
`(rng', claims, proof)` accepted by
`Cryptix.CertiFRI.Fri.verifyClaimsTensorMultiArity v7ZkInputMmcs v7ZkFriMmcs v7Challenger init params`. -/
def proveFriTensorV7Zk (params : FriParams) (batches : Array CommittedPolyBatch)
    (openPoints : Array (Array (Array GoldilocksExt5))) (init : V7ProverTranscript)
    (rng : Csprng) (maxPowIters : Nat := 1 <<< 20) :
    Option (Csprng × Array (CommitmentOpening GoldilocksExt5 Digest64) × V7ZkFriProof) := do
  let claims := buildOpeningClaims batches openPoints
  let commitments := claims.map (·.commitment)
  let points := Fri.claimPoints claims
  let stPre := v7Challenger.observeAll init
    (commitments.toList.map .digest ++ points.toList.map .ext)
  let (rng', proof) ← proveFriFromTensorV7Zk params batches claims stPre rng maxPowIters
  some (rng', claims, proof)

/-! ## Verifier Convenience Wrappers (Delegating Directly to `Cryptix.CertiFRI.Fri`) -/

/-- Verify a transparent `v7` multi-arity FRI proof via `Cryptix.CertiFRI.Fri`. -/
def verifyFriTensorV7 (init : V7ProverTranscript) (params : FriParams)
    (claims : Array (CommitmentOpening GoldilocksExt5 Digest64)) (proof : V7FriProof) : Bool :=
  Fri.verifyClaimsTensorMultiArity v7InputMmcs v7FriMmcs v7Challenger init params claims proof

/-- Verify a hiding `v7-zk` (`64 B` salted) multi-arity FRI proof via `Cryptix.CertiFRI.Fri`. -/
def verifyFriTensorV7Zk (init : V7ProverTranscript) (params : FriParams)
    (claims : Array (CommitmentOpening GoldilocksExt5 Digest64)) (proof : V7ZkFriProof) : Bool :=
  Fri.verifyClaimsTensorMultiArity v7ZkInputMmcs v7ZkFriMmcs v7Challenger init params claims proof

end Cryptix.CertiFRI.Prover

import Cryptix.CertiWHIR.VerifyZk
import Cryptix.CertiWHIR.Prover.Multilinear
import Cryptix.CertiWHIR.Prover.Sumcheck
import Cryptix.CertiWHIR.Prover.Merkle

/-!
# ZOOK MSB-Blinded WHIR Prover (`v7-whir-128-zk`) & Shared WHIR Prover Core

Pure-Lean (`Init`-only, zero `partial`, zero `while`, zero Mathlib) prover implementing:

1. **Deterministic keyed `BLAKE2b-512` CSPRNG** (`personal = "ix/v7zk/csprng\0\0"`,
   chunk size `4096`, canonical `< p` rejection sampling with zero modulo bias)
   matching Rust `whir-prover/src/zook.rs::csprng_val_vec` bit-for-bit, plus
   domain-separated 32-byte sub-seed derivation (`personal = "ix/v7zk/seedmix\0"`).
2. **`P0-1.2` Unconditional MSB Witness Blinding (`P_ext(X) = P_col(X) + X^N P_rnd(X)`):**
   every witness column of length `N = 2^m` is extended to length `2 * N = 2^(m+1)`
   with uniform CSPRNG upper half `P_rnd`, committed on `p.zkExtParams` (`logNumRows + 1`,
   `logFinalPolyLen + 1`) in ONE combined `(C + 5)`-column Round-0 salted Merkle tree
   (`64 B` keyed `BLAKE2b-512` leaf salts under `Blake2bDomain.whirZkLeaf`), and opened
   at `extPoint = evalPoint.push 0` so unblinded witness evaluations are never exposed.
3. **`P0-1.1` Strict ZOOK Fiat-Shamir Order (`ePrint 2026/391`):**
   commits combined `(C + 5)` Round-0 tree (`root_0`) → writes & observes `maskTarget`
   under `Blake2bDomain.whirSumcheck` **strictly before** squeezing `zookRho` and
   `batchGamma`, matching `Cryptix.CertiWHIR.VerifyZk.verifyZkMulti` byte-for-byte!
4. **Shared round-by-round WHIR prover core (`proveWhirCore`)** reused by both
   transparent (`Cryptix.CertiWHIR.Prover`) and ZOOK ZK modes.
-/

set_option autoImplicit false

namespace Cryptix.CertiWHIR.Prover

open Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.P3.V7
open Cryptix.CertiWHIR

/-! ## Constants & Deterministic `BLAKE2b-512` CSPRNG -/

/-- Minimum required entropy length in bytes for ZK blinding/salt seeds (`256` bits, `P1-2`). -/
def minZkSeedBytes : Nat := 32

/-- Predicate enforcing that a caller-supplied ZK seed has at least `32` bytes (`256` bits)
and is not all-zero (`P1-2`: prevents any ZK prover entry point from failing open on empty,
short, or zero-entropy seeds). -/
def isValidZkSeed (seed : ByteArray) : Bool :=
  decide (minZkSeedBytes ≤ seed.size) && !(seed.data.all (· == 0))

/-- Number of extra base-field columns encoding the `GoldilocksExt5` ZOOK masking polynomial `g_ext`. -/
def zookMaskBaseCols : Nat := 5

/-- Exact 16-byte RFC 7693 `personal` tag `"ix/v7zk/csprng\0\0"` matching Rust `zook.rs`. -/
def zkCsprngPersonal : ByteArray :=
  ByteArray.mk #[0x69, 0x78, 0x2f, 0x76, 0x37, 0x7a, 0x6b, 0x2f,
                 0x63, 0x73, 0x70, 0x72, 0x6e, 0x67, 0x00, 0x00]

/-- Exact 16-byte RFC 7693 `personal` tag `"ix/v7zk/seedmix\0"` for sub-seed domain separation. -/
def zkSeedMixPersonal : ByteArray :=
  ByteArray.mk #[0x69, 0x78, 0x2f, 0x76, 0x37, 0x7a, 0x6b, 0x2f,
                 0x73, 0x65, 0x65, 0x64, 0x6d, 0x69, 0x78, 0x00]

/-- Normalize an arbitrary-length seed into a canonical 32-byte key (32-byte seeds are
preserved verbatim for exact cross-language KAT parity). -/
def normalizeSeed32 (seed : ByteArray) : ByteArray :=
  if seed.size == 32 then seed
  else (Blake2b.hashWithPersonal zkSeedMixPersonal seed).toBytes.extract 0 32

/-- Derive a deterministic 32-byte domain-separated sub-seed from `(masterSeed, tag, idx)`. -/
def deriveSubSeed (masterSeed : ByteArray) (tag idx : UInt64) : ByteArray :=
  let key32 := normalizeSeed32 masterSeed
  let h0 := Blake2b.initState 64 32 zkSeedMixPersonal
  let h1 := Blake2b.compress h0 (Blake2b.bytesBlock key32 0) 128 0 false
  let d := Blake2b.compress h1
    ⟨tag, idx, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ 144 0 true
  d.toBytes.extract 0 32

/-- Pull canonical `Goldilocks` elements from one 8-word `Digest64` block via `< p` rejection. -/
private def pushCanonicalBlock (d : Digest64) (need : Nat) (acc : Array Goldilocks) :
    Nat × Array Goldilocks :=
  let step (w : UInt64) (st : Nat × Array Goldilocks) : Nat × Array Goldilocks :=
    let (rem, out) := st
    if rem == 0 then (0, out)
    else
      match Goldilocks.ofCanonical? w with
      | some x => (rem - 1, out.push x)
      | none => (rem, out)
  step d.w7 (step d.w6 (step d.w5 (step d.w4
    (step d.w3 (step d.w2 (step d.w1 (step d.w0 (need, acc))))))))

/-- Generate `chunkLen` uniform `Goldilocks` elements for chunk `chunkIdx` using pre-keyed
`BLAKE2b-512` state `h1` (`personal = "ix/v7zk/csprng\0\0"`, rejection sampling `< p`). -/
private def csprngChunk (h1 : Digest64) (chunkIdx : UInt64) (chunkLen : Nat)
    (acc : Array Goldilocks) : Option (Array Goldilocks) :=
  let maxBlocks := chunkLen + 64
  let rec go (fuel : Nat) (ctr : UInt64) (need : Nat) (out : Array Goldilocks) :
      Option (Array Goldilocks) :=
    if need == 0 then some out
    else
      match fuel with
      | 0 => none
      | f + 1 =>
        let d := Blake2b.compress h1
          ⟨chunkIdx, ctr, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ 144 0 true
        let (need', out') := pushCanonicalBlock d need out
        go f (ctr + 1) need' out'
  go maxBlocks 0 chunkLen acc

/-- Deterministic keyed `BLAKE2b-512` Goldilocks CSPRNG vector matching Rust
`whir_prover::zook::csprng_val_vec` (chunk size `4096`, `personal = "ix/v7zk/csprng\0\0"`,
exact `< p` rejection sampling, zero modulo bias). Fails closed with `none` if `seed`
is `< 32` bytes or all-zero (`P1-2`). -/
def csprngBaseVec (seed : ByteArray) (count : Nat) : Option (Array Goldilocks) :=
  if !isValidZkSeed seed then
    none
  else if count == 0 then
    some #[]
  else
    let key32 := normalizeSeed32 seed
    let h0 := Blake2b.initState 64 32 zkCsprngPersonal
    let h1 := Blake2b.compress h0 (Blake2b.bytesBlock key32 0) 128 0 false
    let chunkSize := 4096
    let numChunks := (count + chunkSize - 1) / chunkSize
    let rec go (remChunks ci remaining : Nat) (acc : Array Goldilocks) :
        Option (Array Goldilocks) :=
      match remChunks with
      | 0 => some acc
      | r + 1 => do
        let take := if remaining < chunkSize then remaining else chunkSize
        let acc' ← csprngChunk h1 ci.toUInt64 take acc
        go r (ci + 1) (remaining - take) acc'
    go numChunks 0 count (Array.emptyWithCapacity count)

/-! ## `P0-1.2` Unconditional MSB Blinding -/

/-- Apply unconditional MSB witness blinding `P_ext(X) = P_col(X) + X^N P_rnd(X)` using
an explicit randomizer vector `rnd` of equal length `N`:
`ext[0..N) = col[0..N)` (MSB `b_m = 0`), `ext[N..2N) = rnd[0..N)` (MSB `b_m = 1`). -/
def msbBlindColumnWithRand (col rnd : Array Goldilocks) : Option (Array Goldilocks) :=
  if col.size != rnd.size then none
  else some (col ++ rnd)

/-- Apply unconditional MSB witness blinding `P_ext(X) = P_col(X) + X^N P_rnd(X)` using
deterministic `BLAKE2b-512` CSPRNG randomness seeded by `seed`. -/
def msbBlindColumn (col : Array Goldilocks) (seed : ByteArray) : Option (Array Goldilocks) := do
  let rnd ← csprngBaseVec seed col.size
  msbBlindColumnWithRand col rnd

/-! ## Shared Proof Statistics & Transcript Helpers -/

/-- Component-level byte breakdown of a generated WHIR / WHIR-ZK proof. -/
structure WhirProofStats where
  totalBytes : Nat := 0
  frontBytes : Nat := 0
  openingsBytes : Nat := 0
  residualBytes : Nat := 0
  roundLeafBytes : Array Nat := #[]
  roundSaltBytes : Array Nat := #[]
  roundSiblingCounts : Array Nat := #[]
  deriving DecidableEq, Repr, Inhabited

/-- Output of a transparent WHIR prover run. -/
structure WhirProofOutput where
  proof : ByteArray
  root0 : Digest64
  targets : Array GoldilocksExt5
  stats : WhirProofStats
  deriving Inhabited

/-- Output of a hiding ZOOK MSB-blinded WHIR-ZK prover run. -/
structure WhirZkProofOutput where
  proof : ByteArray
  root0 : Digest64
  targets : Array GoldilocksExt5
  maskTarget : GoldilocksExt5
  stats : WhirProofStats
  deriving Inhabited

/-- Squeeze `count` `GoldilocksExt5` challenges sequentially from `V7Challenger`. -/
def sampleChallengesExt5 (ch : V7Challenger) (count : Nat) :
    Option (V7Challenger × Array GoldilocksExt5) :=
  let rec go (rem : Nat) (t : V7Challenger) (acc : Array GoldilocksExt5) :
      Option (V7Challenger × Array GoldilocksExt5) :=
    match rem with
    | 0 => some (t, acc)
    | r + 1 => do
      let (t1, x) ← sampleChallengeExt5 t
      go r t1 (acc.push x)
  go count ch (Array.emptyWithCapacity count)

/-- Evaluate `poly` at all pre-squeezed OOD points `oodPts`, write each `oodVal` to
`ProofWriter`, and observe each `oodVal` under `Blake2bDomain.whirOod` (matching
`Cryptix.CertiWHIR.readOodSamples` bit-for-bit!). -/
def emitOodSamples (poly oodPts : Array GoldilocksExt5) (wr : ProofWriter)
    (ch : V7Challenger) :
    ProofWriter × V7Challenger × Array (GoldilocksExt5 × GoldilocksExt5) :=
  let rec go (rem idx : Nat) (wCur : ProofWriter) (tCur : V7Challenger)
      (acc : Array (GoldilocksExt5 × GoldilocksExt5)) :
      ProofWriter × V7Challenger × Array (GoldilocksExt5 × GoldilocksExt5) :=
    match rem with
    | 0 => (wCur, tCur, acc)
    | r + 1 =>
      let z := oodPts[idx]!
      let yv := hornerEvalExt5 poly z
      let wNext := wCur.pushExt5 yv
      let tNext := observeTagged tCur .whirOod (GoldilocksExt5.pushBytes ByteArray.empty yv)
      go r (idx + 1) wNext tNext (acc.push (z, yv))
  go oodPts.size 0 wr ch (Array.emptyWithCapacity oodPts.size)

/-- Serialize an `Array GoldilocksExt5` into canonical little-endian bytes (`40 * xs.size` B). -/
def encodeExt5Array (xs : Array GoldilocksExt5) : ByteArray :=
  let rec go (rem idx : Nat) (acc : ByteArray) : ByteArray :=
    match rem with
    | 0 => acc
    | r + 1 => go r (idx + 1) (GoldilocksExt5.pushBytes acc xs[idx]!)
  go xs.size 0 (ByteArray.emptyWithCapacity (xs.size * 40))

/-- Glue a sequence of `(point, eval)` univariate claims into `(w, claim)` using
`scalars[startOffset + i]`. -/
def glueUnivariateClaims (w : Array GoldilocksExt5) (claim : GoldilocksExt5)
    (claims : Array (GoldilocksExt5 × GoldilocksExt5))
    (scalars : Array GoldilocksExt5) (startOffset : Nat) :
    Array GoldilocksExt5 × GoldilocksExt5 :=
  let rec go (rem idx : Nat) (wCur : Array GoldilocksExt5) (cCur : GoldilocksExt5) :
      Array GoldilocksExt5 × GoldilocksExt5 :=
    match rem with
    | 0 => (wCur, cCur)
    | r + 1 =>
      let (pt, yv) := claims[idx]!
      let sc := scalars[startOffset + idx]!
      let wNext := addPowWeightTable wCur sc pt
      go r (idx + 1) wNext (cCur.add (sc.mul yv))
  go claims.size 0 w claim

/-- Fold all queried coset leaves for round `r` using `roundAlphas`, returning
`(foldedPoint, foldedEval)` pairs matching `Cryptix.CertiWHIR.verifyWhirCore`. -/
private def foldQueriedLeaves (r logDom logLeaves k : Nat)
    (queries : Array Nat) (roundAlphas : Array GoldilocksExt5)
    (curBaseLde : Option (Array (Array Goldilocks)))
    (curExtLde : Option (Array GoldilocksExt5))
    (gammas : Array GoldilocksExt5) (zookRhoOpt : Option GoldilocksExt5) :
    Option (Array (GoldilocksExt5 × GoldilocksExt5)) :=
  let rec go (rem idx : Nat) (acc : Array (GoldilocksExt5 × GoldilocksExt5)) :
      Option (Array (GoldilocksExt5 × GoldilocksExt5)) :=
    match rem with
    | 0 => some acc
    | s + 1 => do
      let q := queries[idx]!
      let xLeaf ← cosetLeafPoint logDom logLeaves q
      let laneVals ←
        if r == 0 then do
          let lde ← curBaseLde
          match zookRhoOpt with
          | none => some (combineBaseLeafFromLde lde gammas k q)
          | some zookRho => some (combineZkBaseLeafFromLde lde gammas zookRho k q)
        else do
          let lde ← curExtLde
          some (extractExt5LeafFromLde lde k q)
      let (fv, ptBase) ← foldCosetLeaf laneVals xLeaf roundAlphas
      go s (idx + 1) (acc.push (GoldilocksExt5.embed ptBase, fv))
  go queries.size 0 (Array.emptyWithCapacity queries.size)

/-- Check that every final-round folded query `(pt, fv)` matches `hornerEvalExt5 residual pt`. -/
private def checkFinalQueries (residual : Array GoldilocksExt5)
    (foldedQueries : Array (GoldilocksExt5 × GoldilocksExt5)) : Bool :=
  let rec go (rem idx : Nat) : Bool :=
    match rem with
    | 0 => true
    | r + 1 =>
      let (pt, fv) := foldedQueries[idx]!
      if hornerEvalExt5 residual pt == fv then go r (idx + 1) else false
  go foldedQueries.size 0

/-! ## Shared Round-by-Round WHIR Prover Core -/

/-- Core round-by-round WHIR prover shared by transparent (`Cryptix.CertiWHIR.Prover`)
and hiding ZOOK MSB-blinded (`proveZkPrecommitted`) modes. Matches
`Cryptix.CertiWHIR.verifyWhirCore` byte-for-byte! -/
def proveWhirCore (pAct : WhirParams) (fInit wInit : Array GoldilocksExt5)
    (claimInit : GoldilocksExt5) (writerInit : ProofWriter) (chInit : V7Challenger)
    (lde0 : Array (Array Goldilocks)) (tree0 : MerkleTree)
    (gammas : Array GoldilocksExt5) (zookRhoOpt : Option GoldilocksExt5)
    (saltSeedForRound : Nat → Option ByteArray) (useCutTree : Bool) :
    Option (ByteArray × WhirProofStats) :=
  let k := pAct.foldingFactor
  let leafLen := 2 ^ k
  let leafDom := pAct.mode.leafDomain
  let numRounds := pAct.numRounds
  let r0Cols := match zookRhoOpt with | some _ => pAct.numCols + zookMaskBaseCols | none => pAct.numCols
  let rec loopRounds (rem r : Nat) (fCur wCur : Array GoldilocksExt5)
      (claimCur : GoldilocksExt5) (wr : ProofWriter) (ch : V7Challenger)
      (curBaseLde : Option (Array (Array Goldilocks)))
      (curExtLde : Option (Array GoldilocksExt5))
      (curTree : MerkleTree) (stats : WhirProofStats) :
      Option (ByteArray × WhirProofStats) :=
    match rem with
    | 0 => do
      -- Terminal `pAct.logFinalPolyLen` sumcheck rounds
      let scFin ← proveSumcheckRounds fCur wCur claimCur pAct.logFinalPolyLen wr ch
      if scFin.f.size != 1 || scFin.w.size != 1 then
        none
      else if scFin.f[0]!.mul scFin.w[0]! != scFin.claim then
        none
      else
        let proof := scFin.writer.intoProof
        let finalStats : WhirProofStats := {
          stats with
          totalBytes := proof.size
          frontBytes := scFin.writer.frontSize
          openingsBytes := scFin.writer.openingsBytes
        }
        some (proof, finalStats)
    | rem' + 1 => do
      let qCount ← pAct.queries[r]?
      let logDom := pAct.roundDomain r
      let logLeaves := pAct.roundLeaves r
      let isFinal := r + 1 == numRounds
      -- 1. `k` degree-2 odd-characteristic sumcheck rounds
      let sc ← proveSumcheckRounds fCur wCur claimCur k wr ch
      let f1 := sc.f
      let w1 := sc.w
      let claim1 := sc.claim
      let wr1 := sc.writer
      let ch1 := sc.ch
      let roundAlphas := sc.alphas
      -- 2. Next commitment + OOD samples, or final residual polynomial
      let (wr2, ch2, nextStep, resBytesLen) ←
        if isFinal then
          let resBytes := encodeExt5Array f1
          let wr' := wr1.pushFrontBytes resBytes
          let ch' := observeTagged ch1 .whirSumcheck resBytes
          some (wr', ch', none, resBytes.size)
        else do
          let nextM := pAct.roundVars (r + 1)
          let nextB := pAct.roundBlowup (r + 1)
          let nextLogLeaves := pAct.roundLeaves (r + 1)
          let nextLde ← encodeExt5Poly f1 nextM nextB
          let nextSalt ←
            if pAct.mode == .zk || pAct.zkSaltBytes > 0 then
              match saltSeedForRound (r + 1) with
              | some roundSaltSeed =>
                if !isValidZkSeed roundSaltSeed then none else some (some roundSaltSeed)
              | none => none
            else
              some (saltSeedForRound (r + 1))
          let nextTree :=
            if useCutTree then
              MerkleTree.buildCut nextLogLeaves leafDom nextSalt (encodeExt5LeafPayload nextLde k)
            else
              MerkleTree.buildFull nextLogLeaves leafDom nextSalt (encodeExt5LeafPayload nextLde k)
          let nextRoot := nextTree.root
          let wr' := wr1.pushDigest64 nextRoot
          let ch' := ch1.observeDigest64 nextRoot
          let (chOodPts, oodPts) ← sampleChallengesExt5 ch' pAct.oodSamples
          let (wrOod, chOod, nextOod) := emitOodSamples f1 oodPts wr' chOodPts
          some (wrOod, chOod, some (nextTree, nextLde, nextOod), stats.residualBytes)
      -- 3. Proof-of-work grinding + query index sampling
      let (wr3, ch3) ←
        if pAct.queryPowBits == 0 then
          some (wr2, ch2)
        else do
          let (nonce, chPow) ← grindPow ch2 pAct.queryPowBits
          some (wr2.pushBase nonce, chPow)
      let (ch4, queries) ← sampleQueryIndices ch3 logLeaves qCount
      -- 4. Pruned binary Merkle multi-opening (reverse back-cursor order)
      let (openBytes, sibCount) ←
        if r == 0 then do
          let lde ← curBaseLde
          curTree.openPruned queries (encodeBaseLeafPayload lde k)
        else do
          let lde ← curExtLde
          curTree.openPruned queries (encodeExt5LeafPayload lde k)
      let wr4 := wr3.pushOpening openBytes
      let uniqCount := (uniqueSortedIndices queries).length
      let leafUnit := if r == 0 then r0Cols * leafLen * 8 else leafLen * 40
      let stats' : WhirProofStats := {
        stats with
        residualBytes := resBytesLen
        roundLeafBytes := stats.roundLeafBytes.push (uniqCount * leafUnit)
        roundSaltBytes := stats.roundSaltBytes.push (uniqCount * pAct.zkSaltBytes)
        roundSiblingCounts := stats.roundSiblingCounts.push sibCount
      }
      -- 5. Fold queried coset leaves & check/glue shift claims
      let foldedQueries ←
        foldQueriedLeaves r logDom logLeaves k queries roundAlphas curBaseLde curExtLde
          gammas zookRhoOpt
      match nextStep with
      | none =>
        if !(checkFinalQueries f1 foldedQueries) then
          none
        else
          loopRounds rem' (r + 1) f1 w1 claim1 wr4 ch4 none none curTree stats'
      | some (nextTree, nextLde, nextOod) => do
        let (ch5, shiftRand) ← sampleChallengeExt5 ch4
        let totalClaims := nextOod.size + foldedQueries.size
        let shiftPows := powersExt5Prover shiftRand (totalClaims + 1)
        let (w2, claim2) := glueUnivariateClaims w1 claim1 nextOod shiftPows 1
        let (w3, claim3) :=
          glueUnivariateClaims w2 claim2 foldedQueries shiftPows (1 + nextOod.size)
        loopRounds rem' (r + 1) f1 w3 claim3 wr4 ch5 none (some nextLde) nextTree stats'
  loopRounds numRounds 0 fInit wInit claimInit writerInit chInit (some lde0) none tree0 {}

/-! ## ZOOK MSB-Blinded Oracle Commitment & Full `v7-whir-128-zk` Prover -/

/-- Pre-committed MSB-blinded Round-0 ZK oracle (`C` MSB-blinded witness base columns
plus `5` uniform CSPRNG base columns encoding the `GoldilocksExt5` masking polynomial
`g_ext`, all length `2 * N = 2^(logNumRows + 1)`), committed in ONE combined salted
Merkle tree with `64 B` leaf salts under `Blake2bDomain.whirZkLeaf`. -/
structure CommittedZkOracle where
  /-- Length `C + 5`, each column of length `2 * N`. -/
  extCols : Array (Array Goldilocks)
  /-- Column-major bit-reversed LDE of all `C + 5` columns (`domain = 2^(pExt.roundDomain 0)`). -/
  lde0 : Array (Array Goldilocks)
  tree0 : MerkleTree
  root0 : Digest64
  deriving Inhabited

namespace CommittedZkOracle

/-- Extract `g_ext[idx]` as a `GoldilocksExt5` from the last `5` columns of `oracle`. -/
@[inline] def maskCoeff (oracle : CommittedZkOracle) (numCols idx : Nat) : GoldilocksExt5 :=
  ⟨oracle.extCols[numCols]![idx]!, oracle.extCols[numCols + 1]![idx]!,
   oracle.extCols[numCols + 2]![idx]!, oracle.extCols[numCols + 3]![idx]!,
   oracle.extCols[numCols + 4]![idx]!⟩

end CommittedZkOracle

/-- Commit a Round-0 MSB-blinded `(C + 5)`-column salted Merkle oracle with explicit
MSB randomizers `msbRands` (`C` cols of length `N`), `5` mask base columns `maskCols`
(length `2 * N`), and non-zero `≥ 32`-byte `saltSeed0` (`P1-2` fail-closed). -/
def commitZkOracleWith (p : WhirParams) (cols msbRands maskCols : Array (Array Goldilocks))
    (saltSeed0 : ByteArray) (useCutTree : Bool := true) : Option CommittedZkOracle := do
  if !isValidZkSeed saltSeed0 then
    none
  else if p.mode != .zk || p.zkSaltBytes != 64 || !p.shapeValid then
    none
  else if cols.size != p.numCols || msbRands.size != p.numCols ||
      maskCols.size != zookMaskBaseCols then
    none
  else
    let nBase := 2 ^ p.logNumRows
    let pExt := p.zkExtParams
    let nExt := 2 ^ pExt.logNumRows
    if !(cols.all (fun c => c.size == nBase)) ||
        !(msbRands.all (fun r => r.size == nBase)) ||
        !(maskCols.all (fun m => m.size == nExt)) then
      none
    else
      let rec appendBlinded (rem c : Nat) (acc : Array (Array Goldilocks)) :
          Option (Array (Array Goldilocks)) :=
        match rem with
        | 0 => some acc
        | r + 1 => do
          let blinded ← msbBlindColumnWithRand cols[c]! msbRands[c]!
          appendBlinded r (c + 1) (acc.push blinded)
      let ext0 ← appendBlinded p.numCols 0 (Array.emptyWithCapacity (p.numCols + zookMaskBaseCols))
      let extCols := ext0 ++ maskCols
      let lde0 ← encodeBaseColumns extCols pExt.logNumRows pExt.logBlowup0
      let logLeaves0 := pExt.roundLeaves 0
      let k := pExt.foldingFactor
      let tree0 :=
        if useCutTree then
          MerkleTree.buildCut logLeaves0 .whirZkLeaf (some saltSeed0)
            (encodeBaseLeafPayload lde0 k)
        else
          MerkleTree.buildFull logLeaves0 .whirZkLeaf (some saltSeed0)
            (encodeBaseLeafPayload lde0 k)
      some {
        extCols := extCols
        lde0 := lde0
        tree0 := tree0
        root0 := tree0.root
      }

/-- Commit a Round-0 MSB-blinded `(C + 5)`-column salted Merkle oracle deterministically
from `masterSeed : ByteArray` using keyed `BLAKE2b-512` CSPRNG randomness (`P0-1.2`).
Fails closed with `none` if `masterSeed.size < 32` or `masterSeed` is all-zero (`P1-2`). -/
def commitZkOracle (p : WhirParams) (cols : Array (Array Goldilocks))
    (masterSeed : ByteArray) (useCutTree : Bool := true) : Option CommittedZkOracle := do
  if !isValidZkSeed masterSeed then
    none
  else if p.mode != .zk || p.zkSaltBytes != 64 || !p.shapeValid || cols.size != p.numCols then
    none
  else
    let nBase := 2 ^ p.logNumRows
    let nExt := 2 ^ (p.logNumRows + 1)
    let rec genRands (rem c : Nat) (acc : Array (Array Goldilocks)) :
        Option (Array (Array Goldilocks)) :=
      match rem with
      | 0 => some acc
      | r + 1 => do
        let sub := deriveSubSeed masterSeed 1 c.toUInt64
        let vec ← csprngBaseVec sub nBase
        genRands r (c + 1) (acc.push vec)
    let rec genMasks (rem b : Nat) (acc : Array (Array Goldilocks)) :
        Option (Array (Array Goldilocks)) :=
      match rem with
      | 0 => some acc
      | r + 1 => do
        let sub := deriveSubSeed masterSeed 2 b.toUInt64
        let vec ← csprngBaseVec sub nExt
        genMasks r (b + 1) (acc.push vec)
    let msbRands ← genRands p.numCols 0 (Array.emptyWithCapacity p.numCols)
    let maskCols ← genMasks zookMaskBaseCols 0 (Array.emptyWithCapacity zookMaskBaseCols)
    let saltSeed0 := deriveSubSeed masterSeed 3 0
    commitZkOracleWith p cols msbRands maskCols saltSeed0 useCutTree

/-- Compute witness evaluation targets `f̃_c(evalPoint) = ⟨extCols[c], w⟩` for `c = 0 .. C - 1`. -/
private def computeColumnTargets (cols : Array (Array Goldilocks)) (numCols : Nat)
    (w : Array GoldilocksExt5) : Option (Array GoldilocksExt5) :=
  let rec go (rem c : Nat) (acc : Array GoldilocksExt5) : Option (Array GoldilocksExt5) :=
    match rem with
    | 0 => some acc
    | r + 1 => do
      let t ← dotBaseExt5 cols[c]! w
      go r (c + 1) (acc.push t)
  go numCols 0 (Array.emptyWithCapacity numCols)

/-- Compute `maskTarget = g̃_ext(extPoint) = ∑_i g_ext[i] * w[i]` (`P0-1.1`). -/
private def computeMaskTarget (oracle : CommittedZkOracle) (numCols : Nat)
    (w : Array GoldilocksExt5) : GoldilocksExt5 :=
  let rec go (rem i : Nat) (acc : GoldilocksExt5) : GoldilocksExt5 :=
    match rem with
    | 0 => acc
    | r + 1 => go r (i + 1) (acc.add ((oracle.maskCoeff numCols i).mul w[i]!))
  go w.size 0 GoldilocksExt5.zero

/-- Form the virtual masked polynomial `h_ext[i] = (∑_c γ^c · extCols[c][i]) + ρ · g_ext[i]`. -/
private def combineZkVirtualPoly (oracle : CommittedZkOracle) (gammas : Array GoldilocksExt5)
    (zookRho : GoldilocksExt5) (nExt : Nat) : Array GoldilocksExt5 :=
  let numCols := gammas.size
  let rec sumWitness (idx : Nat) (rem c : Nat) (acc : GoldilocksExt5) : GoldilocksExt5 :=
    match rem with
    | 0 => acc
    | r + 1 =>
      sumWitness idx r (c + 1) (acc.add (scaleBaseExt5 oracle.extCols[c]![idx]! gammas[c]!))
  let rec go (rem i : Nat) (acc : Array GoldilocksExt5) : Array GoldilocksExt5 :=
    match rem with
    | 0 => acc
    | r + 1 =>
      let wSum := sumWitness i numCols 0 GoldilocksExt5.zero
      let mVal := oracle.maskCoeff numCols i
      go r (i + 1) (acc.push (wSum.add (zookRho.mul mVal)))
  go nExt 0 (Array.emptyWithCapacity nExt)

/-- Compute `∑_c gammas[c] * targets[c]`. -/
private def dotTargetGammas (gammas targets : Array GoldilocksExt5) : GoldilocksExt5 :=
  let rec go (rem c : Nat) (acc : GoldilocksExt5) : GoldilocksExt5 :=
    match rem with
    | 0 => acc
    | r + 1 => go r (c + 1) (acc.add (gammas[c]!.mul targets[c]!))
  go targets.size 0 GoldilocksExt5.zero

/-- Verify that every intermediate ZK round `r = 1 .. numRounds - 1` supplies a valid
`≥ 32`-byte non-zero salt seed (`Pass-4 P2-1` fail-closed guard matching
`csprngBaseVec` / `commitZkOracleWith` / `proveZkMulti`). -/
def validZkRoundSaltSeedsAux (saltSeedForRound : Nat → Option ByteArray) : Nat → Nat → Bool
  | 0, _ => true
  | rem + 1, r =>
    match saltSeedForRound r with
    | some roundSaltSeed =>
      if !isValidZkSeed roundSaltSeed then false
      else validZkRoundSaltSeedsAux saltSeedForRound rem (r + 1)
    | none => false

/-- Check all per-round salt seeds (`1 ≤ r < numRounds`) for a ZK prover run. -/
def validZkRoundSaltSeeds (numRounds : Nat) (saltSeedForRound : Nat → Option ByteArray) : Bool :=
  validZkRoundSaltSeedsAux saltSeedForRound (numRounds - 1) 1

/-- Prove a hiding multi-column `v7-whir-128-zk` proof (`[0xF9, 0x05, 0x00, 0x06]`) from
a pre-committed `CommittedZkOracle` and per-round salt seed schedule `saltSeedForRound`.
Fails closed with `none` if any intermediate round `1 ≤ r < p.zkExtParams.numRounds`
omits its salt seed or supplies a seed `< 32` bytes or all-zero (`Pass-4 P2-1`).
Implements exact **`P0-1.1`** Fiat-Shamir order and **`P0-1.2`** unconditional MSB blinding,
accepted bit-for-bit by `Cryptix.CertiWHIR.VerifyZk.verifyZkMulti`! -/
def proveZkPrecommittedWith (p : WhirParams) (oracle : CommittedZkOracle)
    (evalPoint : Array GoldilocksExt5) (saltSeedForRound : Nat → Option ByteArray)
    (useCutTree : Bool := true) : Option WhirZkProofOutput := do
  let pExt := p.zkExtParams
  if p.mode != .zk || p.zkSaltBytes != 64 || !p.shapeValid ||
      evalPoint.size != p.logNumRows ||
      oracle.extCols.size != p.numCols + zookMaskBaseCols ||
      !validZkRoundSaltSeeds pExt.numRounds saltSeedForRound then
    none
  else
    let nExt := 2 ^ pExt.logNumRows
    -- MSB-blinded evaluation point `extPoint = evalPoint ++ [0]` (MSB variable fixed to 0)
    let extPoint := evalPoint.push GoldilocksExt5.zero
    let w0 := eqEvalTable extPoint
    let targets ← computeColumnTargets oracle.extCols p.numCols w0
    -- Compute `maskTarget = g̃_ext(evalPoint, 0)` BEFORE squeezing `zookRho` or `batchGamma`!
    let maskTarget := computeMaskTarget oracle p.numCols w0
    -- Bind `(p, evalPoint, targets)` under `whirTranscriptInit` (uses original `p` & `evalPoint`!)
    let ch0 := initWhirChallengerMulti p evalPoint targets
    let wr0 := ProofWriter.init zkHeaderPrefix
    -- 1. Emit & observe combined `(C + 5)`-column Round-0 commitment `root_0`
    let root0 := oracle.root0
    let wr1 := wr0.pushDigest64 root0
    let ch1 := ch0.observeDigest64 root0
    -- 2. STRICT ZOOK FIAT-SHAMIR ORDER (P0-1.1):
    --    Emit & observe `maskTarget` under `.whirSumcheck` BEFORE squeezing `zookRho` & `batchGamma`!
    let wr2 := wr1.pushExt5 maskTarget
    let ch2 := observeTagged ch1 .whirSumcheck (GoldilocksExt5.pushBytes ByteArray.empty maskTarget)
    let (ch3, zookRho) ← sampleChallengeExt5 ch2
    let (ch4, batchGamma) ← sampleChallengeExt5 ch3
    let gammas := powersExt5Prover batchGamma p.numCols
    let batchedTarget := dotTargetGammas gammas targets
    let claim0 := batchedTarget.add (zookRho.mul maskTarget)
    let h0 := combineZkVirtualPoly oracle gammas zookRho nExt
    -- 3. Round-0 OOD samples on `h_ext` (batch-squeeze all `oodSamples` points first!)
    let (ch5, ood0Pts) ← sampleChallengesExt5 ch4 pExt.oodSamples
    let (wr3, ch6, ood0Samples) := emitOodSamples h0 ood0Pts wr2 ch5
    let (ch7, combRand) ← sampleChallengeExt5 ch6
    let combPows := powersExt5Prover combRand (ood0Samples.size + 1)
    let (w1, claim1) := glueUnivariateClaims w0 claim0 ood0Samples combPows 1
    -- 4. Execute shared WHIR prover core on `pExt = p.zkExtParams`
    let (proof, stats) ←
      proveWhirCore pExt h0 w1 claim1 wr3 ch7 oracle.lde0 oracle.tree0 gammas
        (some zookRho) saltSeedForRound useCutTree
    some {
      proof := proof
      root0 := root0
      targets := targets
      maskTarget := maskTarget
      stats := stats
    }

/-- Prove a hiding multi-column `v7-whir-128-zk` proof (`[0xF9, 0x05, 0x00, 0x06]`) from
witness columns `cols` and deterministic `masterSeed : ByteArray` (deriving all MSB
randomizers, `5` ZOOK mask columns, and `64 B` per-round leaf salt seeds via keyed
`BLAKE2b-512`). Fails closed with `none` if `masterSeed.size < 32` or `masterSeed` is
all-zero (`P1-2`). Accepted by `Cryptix.CertiWHIR.VerifyZk.verifyZkMulti`! -/
def proveZkMulti (p : WhirParams) (cols : Array (Array Goldilocks))
    (evalPoint : Array GoldilocksExt5) (masterSeed : ByteArray)
    (useCutTree : Bool := true) : Option WhirZkProofOutput := do
  if !isValidZkSeed masterSeed then
    none
  else
    let oracle ← commitZkOracle p cols masterSeed useCutTree
    let saltForRound : Nat → Option ByteArray := fun r =>
      some (deriveSubSeed masterSeed 3 r.toUInt64)
    proveZkPrecommittedWith p oracle evalPoint saltForRound useCutTree

/-- Prove a hiding single-target `v7-whir-128-zk` proof (`[0xF9, 0x05, 0x00, 0x06]`) for
a single base-field witness column `col`. Fails closed with `none` if `masterSeed.size < 32`
or `masterSeed` is all-zero (`P1-2`). Accepted by `Cryptix.CertiWHIR.VerifyZk.verifyZk`! -/
def proveZk (p : WhirParams) (col : Array Goldilocks)
    (evalPoint : Array GoldilocksExt5) (masterSeed : ByteArray)
    (useCutTree : Bool := true) : Option WhirZkProofOutput :=
  if !isValidZkSeed masterSeed then
    none
  else
    proveZkMulti p #[col] evalPoint masterSeed useCutTree

/-! ## `P1-2` Fail-Closed Seed Enforcement Theorems -/

theorem isValidZkSeed_false_of_lt {seed : ByteArray} (hlt : seed.size < 32) :
    isValidZkSeed seed = false := by
  unfold isValidZkSeed minZkSeedBytes
  have h : ¬ (32 ≤ seed.size) := Nat.not_le_of_lt hlt
  simp [h]

theorem isValidZkSeed_false_of_all_zero {seed : ByteArray}
    (hzero : seed.data.all (· == 0) = true) :
    isValidZkSeed seed = false := by
  unfold isValidZkSeed
  rw [hzero]
  simp

theorem commitZkOracle_short_seed_none (p : WhirParams) (cols : Array (Array Goldilocks))
    (seed : ByteArray) (useCutTree : Bool) (hlt : seed.size < 32) :
    commitZkOracle p cols seed useCutTree = none := by
  unfold commitZkOracle
  simp [isValidZkSeed_false_of_lt hlt]

theorem commitZkOracle_all_zero_seed_none (p : WhirParams) (cols : Array (Array Goldilocks))
    (seed : ByteArray) (useCutTree : Bool) (hzero : seed.data.all (· == 0) = true) :
    commitZkOracle p cols seed useCutTree = none := by
  unfold commitZkOracle
  simp [isValidZkSeed_false_of_all_zero hzero]

theorem proveZkMulti_short_seed_none (p : WhirParams) (cols : Array (Array Goldilocks))
    (evalPoint : Array GoldilocksExt5) (seed : ByteArray) (useCutTree : Bool)
    (hlt : seed.size < 32) :
    proveZkMulti p cols evalPoint seed useCutTree = none := by
  unfold proveZkMulti
  simp [isValidZkSeed_false_of_lt hlt]

theorem proveZkMulti_empty_seed_none (p : WhirParams) (cols : Array (Array Goldilocks))
    (evalPoint : Array GoldilocksExt5) (useCutTree : Bool) :
    proveZkMulti p cols evalPoint ByteArray.empty useCutTree = none :=
  proveZkMulti_short_seed_none p cols evalPoint ByteArray.empty useCutTree (by decide)

theorem proveZkMulti_all_zero_seed_none (p : WhirParams) (cols : Array (Array Goldilocks))
    (evalPoint : Array GoldilocksExt5) (seed : ByteArray) (useCutTree : Bool)
    (hzero : seed.data.all (· == 0) = true) :
    proveZkMulti p cols evalPoint seed useCutTree = none := by
  unfold proveZkMulti
  simp [isValidZkSeed_false_of_all_zero hzero]

theorem proveZk_short_seed_none (p : WhirParams) (col : Array Goldilocks)
    (evalPoint : Array GoldilocksExt5) (seed : ByteArray) (useCutTree : Bool)
    (hlt : seed.size < 32) :
    proveZk p col evalPoint seed useCutTree = none := by
  unfold proveZk
  simp [isValidZkSeed_false_of_lt hlt]

theorem proveZk_3byte_seed_none (p : WhirParams) (col : Array Goldilocks)
    (evalPoint : Array GoldilocksExt5) (useCutTree : Bool) :
    proveZk p col evalPoint (ByteArray.mk #[1, 2, 3]) useCutTree = none :=
  proveZk_short_seed_none p col evalPoint (ByteArray.mk #[1, 2, 3]) useCutTree (by decide)

/-! ## `Pass-4 P2-1` Per-Round Salt Seed Enforcement Theorems -/

private theorem validZkRoundSaltSeedsAux_false_of_invalid
    (saltSeedForRound : Nat → Option ByteArray) :
    ∀ (rem start r : Nat), start ≤ r → r < start + rem →
      (match saltSeedForRound r with
       | some s => isValidZkSeed s = false
       | none => True) →
      validZkRoundSaltSeedsAux saltSeedForRound rem start = false
  | 0, _, _, _, hlt, _ => by omega
  | rem + 1, start, r, hle, hlt, hbad => by
    unfold validZkRoundSaltSeedsAux
    by_cases heq : r = start
    · subst heq
      cases hs : saltSeedForRound r with
      | none => rfl
      | some s =>
        rw [hs] at hbad
        simp [hbad]
    · cases hs : saltSeedForRound start with
      | none => rfl
      | some s =>
        by_cases hv : isValidZkSeed s = true
        · simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          exact validZkRoundSaltSeedsAux_false_of_invalid saltSeedForRound rem (start + 1) r
            (by omega) (by omega) hbad
        · simp [hv]

theorem validZkRoundSaltSeeds_false_of_none {numRounds r : Nat}
    {saltSeedForRound : Nat → Option ByteArray}
    (hr1 : 1 ≤ r) (hr2 : r < numRounds) (hnone : saltSeedForRound r = none) :
    validZkRoundSaltSeeds numRounds saltSeedForRound = false := by
  unfold validZkRoundSaltSeeds
  exact validZkRoundSaltSeedsAux_false_of_invalid saltSeedForRound (numRounds - 1) 1 r
    hr1 (by omega) (by rw [hnone]; trivial)

theorem validZkRoundSaltSeeds_false_of_invalid_seed {numRounds r : Nat}
    {saltSeedForRound : Nat → Option ByteArray} {seed : ByteArray}
    (hr1 : 1 ≤ r) (hr2 : r < numRounds)
    (hsome : saltSeedForRound r = some seed) (hbad : isValidZkSeed seed = false) :
    validZkRoundSaltSeeds numRounds saltSeedForRound = false := by
  unfold validZkRoundSaltSeeds
  exact validZkRoundSaltSeedsAux_false_of_invalid saltSeedForRound (numRounds - 1) 1 r
    hr1 (by omega) (by rw [hsome]; exact hbad)

theorem proveZkPrecommittedWith_invalid_round_salt_none (p : WhirParams)
    (oracle : CommittedZkOracle) (evalPoint : Array GoldilocksExt5)
    (saltSeedForRound : Nat → Option ByteArray) (useCutTree : Bool)
    {r : Nat} {seed : ByteArray}
    (hr1 : 1 ≤ r) (hr2 : r < p.zkExtParams.numRounds)
    (hsome : saltSeedForRound r = some seed) (hbad : isValidZkSeed seed = false) :
    proveZkPrecommittedWith p oracle evalPoint saltSeedForRound useCutTree = none := by
  unfold proveZkPrecommittedWith
  have hf := validZkRoundSaltSeeds_false_of_invalid_seed hr1 hr2 hsome hbad
  simp [hf]

theorem proveZkPrecommittedWith_empty_round_salt_none (p : WhirParams)
    (oracle : CommittedZkOracle) (evalPoint : Array GoldilocksExt5)
    (saltSeedForRound : Nat → Option ByteArray) (useCutTree : Bool)
    {r : Nat} (hr1 : 1 ≤ r) (hr2 : r < p.zkExtParams.numRounds)
    (hempty : saltSeedForRound r = some ByteArray.empty) :
    proveZkPrecommittedWith p oracle evalPoint saltSeedForRound useCutTree = none :=
  proveZkPrecommittedWith_invalid_round_salt_none p oracle evalPoint saltSeedForRound useCutTree
    hr1 hr2 hempty (isValidZkSeed_false_of_lt (by decide))

theorem proveZkPrecommittedWith_all_zero_round_salt_none (p : WhirParams)
    (oracle : CommittedZkOracle) (evalPoint : Array GoldilocksExt5)
    (saltSeedForRound : Nat → Option ByteArray) (useCutTree : Bool)
    {r : Nat} {seed : ByteArray} (hr1 : 1 ≤ r) (hr2 : r < p.zkExtParams.numRounds)
    (hsome : saltSeedForRound r = some seed) (hzero : seed.data.all (· == 0) = true) :
    proveZkPrecommittedWith p oracle evalPoint saltSeedForRound useCutTree = none :=
  proveZkPrecommittedWith_invalid_round_salt_none p oracle evalPoint saltSeedForRound useCutTree
    hr1 hr2 hsome (isValidZkSeed_false_of_all_zero hzero)

theorem proveZkPrecommittedWith_none_round_salt_none (p : WhirParams)
    (oracle : CommittedZkOracle) (evalPoint : Array GoldilocksExt5)
    (saltSeedForRound : Nat → Option ByteArray) (useCutTree : Bool)
    {r : Nat} (hr1 : 1 ≤ r) (hr2 : r < p.zkExtParams.numRounds)
    (hnone : saltSeedForRound r = none) :
    proveZkPrecommittedWith p oracle evalPoint saltSeedForRound useCutTree = none := by
  unfold proveZkPrecommittedWith
  have hf := validZkRoundSaltSeeds_false_of_none hr1 hr2 hnone
  simp [hf]

end Cryptix.CertiWHIR.Prover

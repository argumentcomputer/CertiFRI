import Cryptix.CertiWHIR.Verify
import Cryptix.CertiWHIR.VerifyZk
import Cryptix.CertiWHIR.Prover.Multilinear
import Cryptix.CertiWHIR.Prover.Sumcheck
import Cryptix.CertiWHIR.Prover.Merkle
import Cryptix.CertiWHIR.Prover.ZookMsb

/-!
# `Cryptix.CertiWHIR.Prover` — Pure-Lean Transparent & ZOOK MSB-Blinded WHIR CPU Prover

Zero-Mathlib, zero-Rust, zero-`partial`, `Init`-only executable CPU prover for
both `Ix 0.6.0` WHIR modes:

* **Transparent `v7-whir-128` (`[0xF9, 0x04, 0x00, 0x06]`):**
  `proveTransparentMulti` / `proveTransparent` — matches
  `Cryptix.CertiWHIR.Verify.{verifyTransparentMulti, verifyTransparent}` AND
  Rust `whir-prover/src/whir.rs` **bit-for-bit**!
* **Hiding ZOOK MSB-blinded `v7-whir-128-zk` (`[0xF9, 0x05, 0x00, 0x06]`):**
  `proveZkMulti` / `proveZk` (from `Cryptix.CertiWHIR.Prover.ZookMsb`) —
  exact **`P0-1.1`** Fiat-Shamir order (`root_0` → observe `maskTarget` under
  `.whirSumcheck` → squeeze `zookRho` & `batchGamma`), exact **`P0-1.2`**
  unconditional MSB witness blinding (`P_ext(X) = P_col(X) + X^N P_rnd(X)` over
  `p.zkExtParams`), and `64 B` keyed `BLAKE2b-512` leaf salts, matching
  `Cryptix.CertiWHIR.VerifyZk.{verifyZkMulti, verifyZk}` **bit-for-bit**!
* **Unified mode-dispatching entry points:** `proveMulti` and `prove`.
-/

set_option autoImplicit false

namespace Cryptix.CertiWHIR.Prover

open Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.P3.V7
open Cryptix.CertiWHIR

/-! ## Transparent Round-0 Oracle Commitment -/

/-- Pre-committed transparent Round-0 witness state (`C` base-field columns encoded on
`7 · ⟨ω_{2^(logNumRows + logBlowup0)}⟩` in bit-reversed row order and committed in a
binary `BLAKE2b-512` Merkle tree under `Blake2bDomain.whirLeaf`). -/
structure CommittedBaseOracle where
  lde0 : Array (Array Goldilocks)
  tree0 : MerkleTree
  root0 : Digest64
  deriving Inhabited

/-- Commit `cols` (each of length `2^p.logNumRows`) into a transparent Round-0 RS LDE
and binary `BLAKE2b-512` Merkle tree (`CutTree` when `useCutTree = true`). -/
def commitBaseOracle (p : WhirParams) (cols : Array (Array Goldilocks))
    (useCutTree : Bool := true) : Option CommittedBaseOracle := do
  if p.mode != .transparent || !p.shapeValid || cols.size != p.numCols then
    none
  else
    let lde0 ← encodeBaseColumns cols p.logNumRows p.logBlowup0
    let logLeaves0 := p.roundLeaves 0
    let k := p.foldingFactor
    let tree0 :=
      if useCutTree then
        MerkleTree.buildCut logLeaves0 .whirLeaf none (encodeBaseLeafPayload lde0 k)
      else
        MerkleTree.buildFull logLeaves0 .whirLeaf none (encodeBaseLeafPayload lde0 k)
    some {
      lde0 := lde0
      tree0 := tree0
      root0 := tree0.root
    }

/-! ## Transparent `v7-whir-128` Prover (`[0xF9, 0x04, 0x00, 0x06]`) -/

/-- Compute witness evaluation targets `f̃_c(evalPoint) = ⟨cols[c], w⟩` for `c = 0 .. C - 1`. -/
private def computeBaseTargets (cols : Array (Array Goldilocks))
    (w : Array GoldilocksExt5) : Option (Array GoldilocksExt5) :=
  let rec go (rem c : Nat) (acc : Array GoldilocksExt5) : Option (Array GoldilocksExt5) :=
    match rem with
    | 0 => some acc
    | r + 1 => do
      let t ← dotBaseExt5 cols[c]! w
      go r (c + 1) (acc.push t)
  go cols.size 0 (Array.emptyWithCapacity cols.size)

/-- Combine `C` base-field columns with powers `gammas = #[1, γ, ..., γ^(C-1)]`:
`f[i] = ∑_{c=0}^{C-1} γ^c · embed(cols[c][i])`. -/
private def combineBaseColumns (cols : Array (Array Goldilocks))
    (gammas : Array GoldilocksExt5) (n : Nat) : Array GoldilocksExt5 :=
  let numCols := cols.size
  let rec sumCols (row : Nat) (rem c : Nat) (acc : GoldilocksExt5) : GoldilocksExt5 :=
    match rem with
    | 0 => acc
    | r + 1 => sumCols row r (c + 1) (acc.add (scaleBaseExt5 cols[c]![row]! gammas[c]!))
  let rec go (rem i : Nat) (acc : Array GoldilocksExt5) : Array GoldilocksExt5 :=
    match rem with
    | 0 => acc
    | r + 1 => go r (i + 1) (acc.push (sumCols i numCols 0 GoldilocksExt5.zero))
  go n 0 (Array.emptyWithCapacity n)

/-- Compute `∑_c gammas[c] * targets[c]`. -/
private def combineTargets (gammas targets : Array GoldilocksExt5) : GoldilocksExt5 :=
  let rec go (rem c : Nat) (acc : GoldilocksExt5) : GoldilocksExt5 :=
    match rem with
    | 0 => acc
    | r + 1 => go r (c + 1) (acc.add (gammas[c]!.mul targets[c]!))
  go targets.size 0 GoldilocksExt5.zero

/-- Prove a transparent multi-column `v7-whir-128` proof (`[0xF9, 0x04, 0x00, 0x06]`) from
a pre-committed `CommittedBaseOracle`. Matches `Cryptix.CertiWHIR.verifyTransparentMulti`
and Rust `whir_prover::whir::prove_whir_precommitted` **bit-for-bit**! -/
def proveTransparentPrecommitted (p : WhirParams) (cols : Array (Array Goldilocks))
    (oracle : CommittedBaseOracle) (evalPoint : Array GoldilocksExt5)
    (useCutTree : Bool := true) : Option WhirProofOutput := do
  if p.mode != .transparent || !p.shapeValid ||
      evalPoint.size != p.logNumRows || cols.size != p.numCols then
    none
  else
    let n := 2 ^ p.logNumRows
    if !(cols.all (fun col => col.size == n)) then
      none
    else
      let w0 := eqEvalTable evalPoint
      let targets ← computeBaseTargets cols w0
      let ch0 := initWhirChallengerMulti p evalPoint targets
      let wr0 := ProofWriter.init transparentHeaderPrefix
      -- 1. Emit & observe Round-0 Merkle root `root_0`
      let root0 := oracle.root0
      let wr1 := wr0.pushDigest64 root0
      let ch1 := ch0.observeDigest64 root0
      -- 2. Squeeze `batchGamma` and form batched polynomial `f = ∑ γ^c cols[c]`
      let (ch2, batchGamma) ← sampleChallengeExt5 ch1
      let gammas := powersExt5Prover batchGamma p.numCols
      let claim0 := combineTargets gammas targets
      let f0 := combineBaseColumns cols gammas n
      -- 3. Round-0 OOD samples on `f` (batch-squeeze all `oodSamples` points first!)
      let (ch3, ood0Pts) ← sampleChallengesExt5 ch2 p.oodSamples
      let (wr2, ch4, ood0Samples) := emitOodSamples f0 ood0Pts wr1 ch3
      let (ch5, combRand) ← sampleChallengeExt5 ch4
      let combPows := powersExt5Prover combRand (ood0Samples.size + 1)
      let (w1, claim1) := glueUnivariateClaims w0 claim0 ood0Samples combPows 1
      -- 4. Execute shared WHIR prover core
      let (proof, stats) ←
        proveWhirCore p f0 w1 claim1 wr2 ch5 oracle.lde0 oracle.tree0 gammas none
          (fun _ => none) useCutTree
      some {
        proof := proof
        root0 := root0
        targets := targets
        stats := stats
      }

/-- Prove a transparent multi-column `v7-whir-128` proof (`[0xF9, 0x04, 0x00, 0x06]`)
for `cols` at `evalPoint`. Matches `Cryptix.CertiWHIR.verifyTransparentMulti` and Rust
`whir_prover::whir::prove_whir_multi` **bit-for-bit**! -/
def proveTransparentMulti (p : WhirParams) (cols : Array (Array Goldilocks))
    (evalPoint : Array GoldilocksExt5) (useCutTree : Bool := true) :
    Option WhirProofOutput := do
  let oracle ← commitBaseOracle p cols useCutTree
  proveTransparentPrecommitted p cols oracle evalPoint useCutTree

/-- Prove a transparent single-target `v7-whir-128` proof (`[0xF9, 0x04, 0x00, 0x06]`)
for a single base-field column `col` at `evalPoint`. Matches `Cryptix.CertiWHIR.verifyTransparent`
and Rust `whir_prover::whir::prove_whir` **bit-for-bit**! -/
def proveTransparent (p : WhirParams) (col : Array Goldilocks)
    (evalPoint : Array GoldilocksExt5) (useCutTree : Bool := true) :
    Option WhirProofOutput :=
  proveTransparentMulti p #[col] evalPoint useCutTree

/-! ## Unified Mode-Dispatching Prover Entry Points -/

/-- Unified mode-dispatching multi-column prover for both `.transparent` (`0x04`) and
`.zk` (`0x05`, ZOOK + MSB blinding + `64 B` leaf salts) modes. In `.zk` mode, `zkSeed`
seeds the deterministic `BLAKE2b-512` CSPRNG; in `.transparent` mode, `zkSeed` is ignored. -/
def proveMulti (p : WhirParams) (cols : Array (Array Goldilocks))
    (evalPoint : Array GoldilocksExt5) (zkSeed : ByteArray := ByteArray.empty)
    (useCutTree : Bool := true) : Option WhirProofOutput :=
  match p.mode with
  | .transparent => proveTransparentMulti p cols evalPoint useCutTree
  | .zk => do
    let res ← proveZkMulti p cols evalPoint zkSeed useCutTree
    some {
      proof := res.proof
      root0 := res.root0
      targets := res.targets
      stats := res.stats
    }

/-- Unified mode-dispatching single-column prover for both `.transparent` (`0x04`) and
`.zk` (`0x05`) modes. -/
def prove (p : WhirParams) (col : Array Goldilocks)
    (evalPoint : Array GoldilocksExt5) (zkSeed : ByteArray := ByteArray.empty)
    (useCutTree : Bool := true) : Option WhirProofOutput :=
  proveMulti p #[col] evalPoint zkSeed useCutTree

end Cryptix.CertiWHIR.Prover

import Cryptix.CertiWHIR.Verify

/-!
# Executable Hiding `Cryptix.CertiWHIR` Verifier (`v7-whir-128-zk`, ZOOK `ePrint 2026/391`)

Extends `Cryptix.CertiWHIR.verifyWhirCore` with zero-knowledge protections for
`v7-whir-128-zk` (`[0xF9, 0x05, 0x00, 0x06]`):

1. **Exact `Ix 0.6.0` ZK framing:** rejects any header prefix other than
   `[0xF9, 0x05, 0x00, 0x06]` and requires `p.mode == .zk` with `p.zkSaltBytes == 64`.
2. **Single combined Round-0 tree + ZOOK (`ePrint 2026/391`) blinded sumcheck:**
   - Reads `root_0 : Digest64`, committing `C` witness base columns plus `5`
     extra base columns encoding one `GoldilocksExt5` masking polynomial `g`
     (with `64 B` leaf salts under `Blake2bDomain.whirZkLeaf`). No second Merkle
     tree opening is needed, keeping `v7-zk` proofs compact (`< 500 KiB`).
   - Squeezes the sumcheck blinding challenge `zookRho : GoldilocksExt5` *after*
     `root_0` is observed so `g` is binding before `ρ` is drawn.
   - Reads the masking evaluation claim `maskTarget : GoldilocksExt5` (`g̃(evalPoint)`),
     absorbing it under `Blake2bDomain.whirSumcheck`.
   - Forms the blinded sumcheck claim `blindedTarget = (∑ γ^c f̃_c(evalPoint)) + ρ · maskTarget`
     and opens the virtual masked polynomial `h = (∑ γ^c f_c) + ρ · g` through
     `verifyWhirCore`.
3. **64-byte leaf-salt Merkle verification:** every pruned Merkle opening across
   all rounds hashes `payload || salt_64B` under `Blake2bDomain.whirZkLeaf` and
   compresses pairs under `Blake2bDomain.whirNode`.
-/

namespace Cryptix.CertiWHIR

open Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.P3.V7

/-- Verify a hiding multi-column `v7-whir-128-zk` proof
(`[0xF9, 0x05, 0x00, 0x06]`) against `(p, evalPoint, targets)` using a single
combined round-0 salted Merkle tree, ZOOK blinded sumcheck, and `64 B` leaf salts.
Fails closed on any error or trailing byte. -/
def verifyZkMulti (p : WhirParams) (evalPoint : Array GoldilocksExt5)
    (targets : Array GoldilocksExt5) (proof : ByteArray) : Bool :=
  let run : Option Unit := do
    if p.mode != .zk || p.zkSaltBytes != 64 || !p.shapeValid ||
        evalPoint.size != p.logNumRows || targets.size != p.numCols then
      failure
    let (mode, cur0) ← TwoCursor.init proof
    if mode != .zk then
      failure
    let ch0 := initWhirChallengerMulti p evalPoint targets
    -- Combined witness + masking polynomial commitment `root_0` (`C + 5` cols)
    let (cur1, root0) ← cur0.readFrontDigest64
    let ch1 := ch0.observeDigest64 root0
    -- Squeeze ZOOK blinding scalar `ρ` (after `root_0` is bound!) and absorb `maskTarget`
    let (ch2, zookRho) ← sampleChallengeExt5 ch1
    let (cur2, maskTarget) ← cur1.readFrontExt5
    let ch3 := observeTagged ch2 .whirSumcheck (GoldilocksExt5.pushBytes ByteArray.empty maskTarget)
    -- Squeeze column batching scalar `γ` and form blinded claim `(∑ γ^c f̃_c + ρ·g̃)(evalPoint)`
    let (ch4, batchGamma) ← sampleChallengeExt5 ch3
    let gammas := powersExt5 batchGamma targets.size
    let mut batchedTarget := GoldilocksExt5.zero
    for c in [0:targets.size] do
      batchedTarget := batchedTarget.add (gammas[c]!.mul targets[c]!)
    let blindedTarget := batchedTarget.add (zookRho.mul maskTarget)
    -- Round-0 OOD samples of `h = (∑ γ^c f_c) + ρ · g`
    let (cur3, ch5, baseOods) ← readOodSamples cur2 ch4 p.oodSamples
    let (ch6, combRand) ← sampleChallengeExt5 ch5
    let combPows := powersExt5 combRand (baseOods.size + 1)
    let mut claim0 := blindedTarget
    for i in [0:baseOods.size] do
      claim0 := claim0.add (combPows[1 + i]!.mul baseOods[i]!.2)
    if !(verifyWhirCore p cur3 ch6 evalPoint claim0 root0 batchGamma baseOods combRand
          (some zookRho)) then
      failure
    some ()
  run.isSome

/-- Verify a hiding single-column `v7-whir-128-zk` proof
(`[0xF9, 0x05, 0x00, 0x06]`) against `(p, evalPoint, target)`. -/
def verifyZk (p : WhirParams) (evalPoint : Array GoldilocksExt5)
    (target : GoldilocksExt5) (proof : ByteArray) : Bool :=
  verifyZkMulti p evalPoint #[target] proof

/-- Unified mode-dispatching verifier for multi-column `v7-whir-128` (`0x04`)
and `v7-whir-128-zk` (`0x05`) proofs under `Ix 0.6.0` (`[0x00, 0x06]`). -/
def verifyMulti (p : WhirParams) (evalPoint : Array GoldilocksExt5)
    (targets : Array GoldilocksExt5) (proof : ByteArray) : Bool :=
  match p.mode with
  | .transparent => verifyTransparentMulti p evalPoint targets proof
  | .zk => verifyZkMulti p evalPoint targets proof

/-- Unified mode-dispatching verifier for single-column `v7-whir-128` (`0x04`)
and `v7-whir-128-zk` (`0x05`) proofs under `Ix 0.6.0` (`[0x00, 0x06]`). -/
def verify (p : WhirParams) (evalPoint : Array GoldilocksExt5)
    (target : GoldilocksExt5) (proof : ByteArray) : Bool :=
  verifyMulti p evalPoint #[target] proof

end Cryptix.CertiWHIR

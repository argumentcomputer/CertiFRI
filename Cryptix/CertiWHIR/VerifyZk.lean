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

end Cryptix.CertiWHIR

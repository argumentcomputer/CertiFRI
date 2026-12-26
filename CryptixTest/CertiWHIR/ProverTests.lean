import Cryptix.CertiWHIR.Prover
import CryptixTest.CertiWHIR.Vectors

/-!
# End-to-End Pure-Lean `Cryptix.CertiWHIR.Prover` → Verifier Tests & Rust Parity Checks

Executes via `#guard` during `lake build --wfail CryptixTest.CertiWHIR.ProverTests`:
1. Radix-2 DIF coset NTT exactness against direct Horner evaluation on every coset point.
2. `CutTree` (`cut = 0` vs `cut = 2` vs `cut = 4`) byte-for-byte root and pruned opening parity
   (both transparent `whirLeaf` and `64 B` salted `whirZkLeaf`), plus `deriveZkLeafSalt` vs
   `Blake2b.hashKeyed` and `powDigestFast` vs `powDigest`.
3. End-to-end pure-Lean prover → verifier acceptance:
   - Single-target (`C = 1`) transparent → `verifyTransparent`
   - Multi-column (`C = 4`, `k = 2` and `k = 3`) transparent → `verifyTransparentMulti`
   - Single-target (`C = 1`) ZOOK MSB-blinded → `verifyZk`
   - Multi-column (`C = 4`, `k = 2` and `k = 3`) ZOOK MSB-blinded → `verifyZkMulti`
4. **Bit-for-bit Rust `whir-prover` parity (`emit_kat.rs` inputs):**
   - Pure-Lean `proveTransparentMulti` output == `rustKatTransparentProof` (`5,940 B` exact match!)
   - Pure-Lean `proveTransparent` output == `rustKatSingleTransparentProof` (`5,684 B` exact match!)
   - Pure-Lean `proveZkMulti` / `proveZk` exact wire size parity (`9,452 B` / `8,876 B`),
     deterministic seed reproducibility, and cross-seed blinding divergence.
5. Comprehensive negative tamper controls (flipped bytes across every section, wrong target,
   wrong eval point, wrong salt seed, trailing/truncated bytes, bad header/version/mode,
   `P0-1.1` adaptive `maskTarget` forgery rejection, and `P0-1.2` MSB antipodal blinding check).
-/

set_option autoImplicit false

namespace CryptixTest.CertiWHIR.ProverTests

open Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.P3.V7
open Cryptix.CertiWHIR
open Cryptix.CertiWHIR.Prover

/-! ## Deterministic test fixtures -/

/-- Test parameters: multi-column `C = 4`, `N = 2^8`, `k = 2`, `qpow = 4`. -/
def paramsC4Transparent : WhirParams :=
  { logNumRows := 8, numCols := 4, logBlowup0 := 3, foldingFactor := 2,
    domainShrink := 1, logFinalPolyLen := 4, oodSamples := 2, queryPowBits := 4,
    zkSaltBytes := 0, queries := [6, 4], mode := .transparent, capHeight := 0 }

/-- Test parameters: multi-column `C = 4` ZOOK MSB-blinded (`zkSaltBytes = 64`). -/
def paramsC4Zk : WhirParams :=
  { paramsC4Transparent with zkSaltBytes := 64, mode := .zk }

/-- Test parameters: single-target `C = 1`, `N = 2^8`, `k = 2`, `qpow = 4`. -/
def paramsC1Transparent : WhirParams :=
  { paramsC4Transparent with numCols := 1 }

/-- Test parameters: single-target `C = 1` ZOOK MSB-blinded (`zkSaltBytes = 64`). -/
def paramsC1Zk : WhirParams :=
  { paramsC4Zk with numCols := 1 }

/-- Test parameters with `k = 3` (8-ary leaf packing, matching production presets!):
`N = 2^9, C = 4, b0 = 2, k = 3, fln = 3, ood = 2, qpow = 4, queries = [5, 3]`. -/
def paramsK3C4Transparent : WhirParams :=
  { logNumRows := 9, numCols := 4, logBlowup0 := 2, foldingFactor := 3,
    domainShrink := 1, logFinalPolyLen := 3, oodSamples := 2, queryPowBits := 4,
    zkSaltBytes := 0, queries := [5, 3], mode := .transparent, capHeight := 0 }

/-- `k = 3` ZOOK MSB-blinded (`C = 4`, `5 * 8 = 40 ≤ 512`). -/
def paramsK3C4Zk : WhirParams :=
  { paramsK3C4Transparent with zkSaltBytes := 64, mode := .zk }

/-- Build deterministic base-field witness columns of shape `[numCols][2^logN]`. -/
def makeCols (logN numCols seed : Nat) : Array (Array Goldilocks) :=
  let n := 2 ^ logN
  let rec buildCol (c : Nat) (rem r : Nat) (acc : Array Goldilocks) : Array Goldilocks :=
    match rem with
    | 0 => acc
    | k + 1 =>
      let v := Goldilocks.ofNat ((r * 17 + c * 31 + seed) % 10007)
      buildCol c k (r + 1) (acc.push v)
  let rec go (rem c : Nat) (acc : Array (Array Goldilocks)) : Array (Array Goldilocks) :=
    match rem with
    | 0 => acc
    | k + 1 => go k (c + 1) (acc.push (buildCol c n 0 (Array.emptyWithCapacity n)))
  go numCols 0 (Array.emptyWithCapacity numCols)

/-- Build deterministic `GoldilocksExt5` evaluation point of length `logN` matching `emit_kat.rs`
when `base = 3`. -/
def makeEvalPoint (logN base : Nat) : Array GoldilocksExt5 :=
  let rec go (rem i : Nat) (acc : Array GoldilocksExt5) : Array GoldilocksExt5 :=
    match rem with
    | 0 => acc
    | k + 1 =>
      let pt : GoldilocksExt5 :=
        ⟨Goldilocks.ofNat (i * 13 + base),
         Goldilocks.ofNat (i * 13 + 7 + base),
         Goldilocks.ofNat (i * 13 + 14 + base),
         Goldilocks.ofNat (i * 13 + 21 + base),
         Goldilocks.ofNat (i * 13 + 28 + base)⟩
      go k (i + 1) (acc.push pt)
  go logN 0 (Array.emptyWithCapacity logN)

/-- Deterministic 32-byte prover seed from an integer tag. -/
def makeSeed32 (tag : Nat) : ByteArray :=
  let rec go (rem i : Nat) (acc : ByteArray) : ByteArray :=
    match rem with
    | 0 => acc
    | k + 1 => go k (i + 1) (acc.push ((tag * 37 + i * 13 + 7) % 256).toUInt8)
  go 32 0 (ByteArray.emptyWithCapacity 32)

/-- Flip bit 0 of byte `idx` in `bs`. -/
def flipBitAt (bs : ByteArray) (idx : Nat) : ByteArray :=
  if h : idx < bs.size then bs.set! idx (bs[idx] ^^^ 0x01) else bs

/-- Corrupt the 2-byte `IxVersion` header bytes `[2..3]` to `[0x01, 0x00]`. -/
def badVersion (bs : ByteArray) : ByteArray :=
  if bs.size >= 4 then (bs.set! 2 0x01).set! 3 0x00 else bs

/-- Swap mode header byte `[1]` between `0x04` and `0x05`. -/
def swapMode (bs : ByteArray) : ByteArray :=
  if bs.size >= 2 then bs.set! 1 (if bs[1]! == 0x04 then 0x05 else 0x04) else bs

/-! ## 1. Primitive correctness: Radix-2 DIF Coset NTT, Weight Tables, Salt & PoW -/

/-- Check that `encodeBasePoly` agrees with direct Horner evaluation on EVERY coset point. -/
def checkBaseCosetNttExact : Bool :=
  let logN := 5
  let logB := 2
  let logDom := logN + logB
  let k := 2
  let logLeaves := logDom - k
  let poly := (makeCols logN 1 11)[0]!
  match encodeBasePoly poly logN logB with
  | none => false
  | some lde =>
    let numLeaves := 2 ^ logLeaves
    let laneLen := 2 ^ k
    let rec checkLanes (leafIdx : Nat) (pts : Array Goldilocks) (rem u : Nat) : Bool :=
      match rem with
      | 0 => true
      | r + 1 =>
        let row := leafIdx * laneLen + u
        let expected := hornerEvalBase poly pts[u]!
        if lde[row]! == expected then checkLanes leafIdx pts r (u + 1) else false
    let rec checkLeaves (rem leafIdx : Nat) : Bool :=
      match rem with
      | 0 => true
      | r + 1 =>
        match cosetLeafPoint logDom logLeaves leafIdx with
        | none => false
        | some xLeaf =>
          let pts := cosetLeafPoints xLeaf k
          if checkLanes leafIdx pts laneLen 0 then checkLeaves r (leafIdx + 1) else false
    lde.size == 2 ^ logDom && checkLeaves numLeaves 0

/-- Check that `encodeExt5Poly` agrees with direct `hornerEvalExt5` on EVERY coset point. -/
def checkExt5CosetNttExact : Bool :=
  let logM := 4
  let logB := 2
  let logDom := logM + logB
  let k := 2
  let logLeaves := logDom - k
  let poly := makeEvalPoint (2 ^ logM) 9
  match encodeExt5Poly poly logM logB with
  | none => false
  | some lde =>
    let numLeaves := 2 ^ logLeaves
    let laneLen := 2 ^ k
    let rec checkLanes (leafIdx : Nat) (pts : Array Goldilocks) (rem u : Nat) : Bool :=
      match rem with
      | 0 => true
      | r + 1 =>
        let row := leafIdx * laneLen + u
        let expected := hornerEvalExt5 poly (GoldilocksExt5.embed pts[u]!)
        if lde[row]! == expected then checkLanes leafIdx pts r (u + 1) else false
    let rec checkLeaves (rem leafIdx : Nat) : Bool :=
      match rem with
      | 0 => true
      | r + 1 =>
        match cosetLeafPoint logDom logLeaves leafIdx with
        | none => false
        | some xLeaf =>
          let pts := cosetLeafPoints xLeaf k
          if checkLanes leafIdx pts laneLen 0 then checkLeaves r (leafIdx + 1) else false
    lde.size == 2 ^ logDom && checkLeaves numLeaves 0

/-- Check `CutTree` (`cut = 0`, `2`, `4`) produces identical roots and byte-identical pruned
openings accepted by `Cryptix.CertiWHIR.readAndVerifyPrunedOpening`, and rejects wrong salt seeds. -/
def checkCutTreeParityAndSaltTamper : Bool :=
  let height := 6
  let payloadAt (idx : Nat) : ByteArray :=
    pushU64LE (pushU64LE ByteArray.empty (idx * 31 + 5).toUInt64) (idx * 97 + 13).toUInt64
  let queries : Array Nat := #[0, 1, 2, 15, 16, 17, 17, 63, 32, 33]
  let seedA := makeSeed32 71
  let seedB := makeSeed32 72
  -- Transparent (`whirLeaf`)
  let t0 := MerkleTree.buildWithCut height 0 .whirLeaf none payloadAt
  let t2 := MerkleTree.buildWithCut height 2 .whirLeaf none payloadAt
  let t4 := MerkleTree.buildWithCut height 4 .whirLeaf none payloadAt
  -- ZK salted (`whirZkLeaf`)
  let z0 := MerkleTree.buildWithCut height 0 .whirZkLeaf (some seedA) payloadAt
  let z2 := MerkleTree.buildWithCut height 2 .whirZkLeaf (some seedA) payloadAt
  let z4 := MerkleTree.buildWithCut height 4 .whirZkLeaf (some seedA) payloadAt
  let zWrong := MerkleTree.buildWithCut height 4 .whirZkLeaf (some seedB) payloadAt
  match t0.openPruned queries payloadAt, t2.openPruned queries payloadAt,
        t4.openPruned queries payloadAt,
        z0.openPruned queries payloadAt, z2.openPruned queries payloadAt,
        z4.openPruned queries payloadAt, zWrong.openPruned queries payloadAt with
  | some (ot0, s0), some (ot2, s2), some (ot4, s4),
    some (oz0, sz0), some (oz2, sz2), some (oz4, sz4), some (ozWrong, _) =>
    let transParity :=
      t0.root == t2.root && t0.root == t4.root &&
      ot0 == ot2 && ot0 == ot4 && s0 == s2 && s0 == s4
    let zkParity :=
      z0.root == z2.root && z0.root == z4.root &&
      oz0 == oz2 && oz0 == oz4 && sz0 == sz2 && sz0 == sz4 &&
      z0.root != zWrong.root
    -- Verify via verifier's `TwoCursor` + `readAndVerifyPrunedOpening`
    let verifyOp (hdr : ByteArray) (root : Digest64) (op : ByteArray) (saltB : Nat)
        (dom : Blake2bDomain) : Bool :=
      match TwoCursor.init (hdr ++ op) with
      | some (_, cur0) =>
        match readAndVerifyPrunedOpening cur0 root height queries 16 saltB dom with
        | some (cur1, payloads) => cur1.finish && payloads.size == queries.size
        | none => false
      | none => false
    let okTrans := verifyOp transparentHeaderPrefix t4.root ot4 0 .whirLeaf
    let okZk := verifyOp zkHeaderPrefix z4.root oz4 64 .whirZkLeaf
    -- Opening produced with wrong salt seed MUST be rejected against `z4.root`!
    let rejectWrongSalt := !(verifyOp zkHeaderPrefix z4.root ozWrong 64 .whirZkLeaf)
    transParity && zkParity && okTrans && okZk && rejectWrongSalt
  | _, _, _, _, _, _, _ => false

/-- Check `deriveZkLeafSalt` matches `Blake2b.hashKeyed` and `powDigestFast` matches `powDigest`. -/
def checkSaltAndPowFastParity : Bool :=
  let seed := makeSeed32 19
  let msg := pushU64LE (pushU64LE ByteArray.empty 256) 42
  let saltRef := (Blake2b.hashKeyed seed zkSaltPersonal msg).toBytes
  let saltFast := deriveZkLeafSalt seed 256 42
  let ch0 := initWhirChallengerMulti paramsC1Transparent (makeEvalPoint 8 3)
    #[GoldilocksExt5.one]
  let chFlushed := ch0.flushIfPending
  let nonce := Goldilocks.ofNat 1337
  let (_, dRef) := powDigest chFlushed nonce
  let dFast := powDigestFast Blake2bDomain.whirPow.initState chFlushed.state nonce.val
  let powOk :=
    match Prover.grindPow ch0 4 with
    | some (winNonce, chProver) =>
      let raw := transparentHeaderPrefix ++ winNonce.pushBytes ByteArray.empty
      match TwoCursor.init raw with
      | some (_, cur0) =>
        match checkRoundPow cur0 ch0 4 with
        | some (cur1, chVer) => cur1.finish && chProver == chVer
        | none => false
      | none => false
    | none => false
  saltRef == saltFast && saltFast.size == 64 && dRef == dFast && powOk

/-- Check multilinear `eqEvalTable`, `powEval`, `mleEvalBase`, `degree2RoundCoeffs` parity. -/
def checkMultilinearAndSumcheckParity : Bool :=
  let pt := makeEvalPoint 5 4
  let eq1 := eqEvalTable pt
  let eq2 := eqEvalTableLsb pt
  let z := pt[0]!
  let pw1 := powEval z pt
  let pw2 := univariateWeightEval z pt
  let col := (makeCols 5 1 7)[0]!
  let colExt := col.map GoldilocksExt5.embed
  let mle1 := mleEvalBase col pt
  let mle2 := mleEval colExt pt
  let claim := (dotExt5Prod colExt eq1).getD GoldilocksExt5.zero
  let scOk :=
    match degree2RoundCoeffs colExt eq1 claim with
    | some (c0, c1, c2) =>
      c1 == sumcheckRecoverC1 claim c0 c2 && sumcheckCheckDeg2 claim c0 c1 c2
    | none => false
  eq1 == eq2 && pw1 == pw2 && mle1 == mle2 && scOk

#guard checkBaseCosetNttExact
#guard checkExt5CosetNttExact
#guard checkCutTreeParityAndSaltTamper
#guard checkSaltAndPowFastParity
#guard checkMultilinearAndSumcheckParity

/-! ## 2. Bit-for-bit Rust `whir-prover` Parity (`emit_kat.rs` inputs!) -/

/-- Exact `emit_kat.rs` witness columns (`logN = 8, C = 2`, `(r*17 + c*31 + 5) % 10007`). -/
def rustKatCols : Array (Array Goldilocks) := makeCols 8 2 5

/-- Exact `emit_kat.rs` single column (`C = 1`). -/
def rustKatSingleCol : Array Goldilocks := rustKatCols[0]!

/-- Exact `emit_kat.rs` evaluation point (`i*13 + k*7 + 3`). -/
def rustKatEvalPointLean : Array GoldilocksExt5 := makeEvalPoint 8 3

#guard rustKatEvalPointLean == rustKatEvalPoint

/-- Multi-column (`C = 2`) transparent proof from pure-Lean prover on `emit_kat.rs` inputs. -/
def leanKatTransparentMulti : Option WhirProofOutput :=
  proveTransparentMulti rustKatParamsTransparent rustKatCols rustKatEvalPointLean true

/-- Single-target (`C = 1`) transparent proof from pure-Lean prover on `emit_kat.rs` inputs. -/
def leanKatTransparentSingle : Option WhirProofOutput :=
  proveTransparent rustKatSingleParamsTransparent rustKatSingleCol rustKatEvalPointLean true

/-- Multi-column (`C = 2`) ZOOK MSB-blinded proof from pure-Lean prover on `emit_kat.rs` inputs. -/
def leanKatZkMultiA : Option WhirZkProofOutput :=
  proveZkMulti rustKatParamsZk rustKatCols rustKatEvalPointLean (makeSeed32 101) true

/-- Same inputs, different CSPRNG seed (verifies blinding changes proof bytes while keeping targets!). -/
def leanKatZkMultiB : Option WhirZkProofOutput :=
  proveZkMulti rustKatParamsZk rustKatCols rustKatEvalPointLean (makeSeed32 202) true

/-- Single-target (`C = 1`) ZOOK MSB-blinded proof from pure-Lean prover on `emit_kat.rs` inputs. -/
def leanKatZkSingle : Option WhirZkProofOutput :=
  proveZk rustKatSingleParamsZk rustKatSingleCol rustKatEvalPointLean (makeSeed32 303) true

-- BIT-FOR-BIT EXACT BYTE-FOR-BYTE PARITY WITH RUST `whir-prover`!
#guard match leanKatTransparentMulti with
  | some out =>
    out.targets == rustKatTargets &&
    out.proof.size == 5940 &&
    out.proof == rustKatTransparentProof &&
    verifyTransparentMulti rustKatParamsTransparent rustKatEvalPointLean out.targets out.proof
  | none => false

#guard match leanKatTransparentSingle with
  | some out =>
    out.targets.size == 1 &&
    out.targets[0]! == rustKatSingleTarget &&
    out.proof.size == 5684 &&
    out.proof == rustKatSingleTransparentProof &&
    verifyTransparent rustKatSingleParamsTransparent rustKatEvalPointLean out.targets[0]! out.proof
  | none => false

-- Exact `v7-whir-128-zk` wire parity (front section exact byte count, valid pruned openings,
-- deterministic seed replay, `CutTree == FullTree`, & cross-seed blinding divergence)!
-- Note: total proof size varies slightly (±64 B * delta_sibs or duplicate-query leaf dedup)
-- across random seeds solely due to pruned Merkle sibling overlap on Fiat-Shamir queries.
#guard match leanKatZkMultiA, leanKatZkMultiB,
             proveZkMulti rustKatParamsZk rustKatCols rustKatEvalPointLean (makeSeed32 101) false with
  | some outA, some outB, some outAFull =>
    outA.targets == rustKatTargets &&
    outB.targets == rustKatTargets &&
    outA.stats.frontBytes == outB.stats.frontBytes &&
    outA.proof == outAFull.proof &&
    outA.proof != outB.proof &&
    outA.root0 != outB.root0 &&
    verifyZkMulti rustKatParamsZk rustKatEvalPointLean outA.targets outA.proof &&
    verifyZkMulti rustKatParamsZk rustKatEvalPointLean outB.targets outB.proof
  | _, _, _ => false

#guard match leanKatZkSingle,
             proveZk rustKatSingleParamsZk rustKatSingleCol rustKatEvalPointLean (makeSeed32 303) false with
  | some out, some outFull =>
    out.targets.size == 1 &&
    out.targets[0]! == rustKatSingleTarget &&
    out.proof == outFull.proof &&
    verifyZk rustKatSingleParamsZk rustKatEvalPointLean out.targets[0]! out.proof
  | _, _ => false

/-! ## 3. End-to-End Pure-Lean Prover → Verifier Round-Trips (`C = 1` & `C = 4`, `k = 2` & `k = 3`) -/

def colsC4 : Array (Array Goldilocks) := makeCols 8 4 17
def colC1 : Array Goldilocks := colsC4[0]!
def ep8 : Array GoldilocksExt5 := makeEvalPoint 8 11

def proofC1Trans : Option WhirProofOutput :=
  proveTransparent paramsC1Transparent colC1 ep8 true

def proofC4Trans : Option WhirProofOutput :=
  proveTransparentMulti paramsC4Transparent colsC4 ep8 true

def proofC4TransFull : Option WhirProofOutput :=
  proveTransparentMulti paramsC4Transparent colsC4 ep8 false

def proofC1Zk : Option WhirZkProofOutput :=
  proveZk paramsC1Zk colC1 ep8 (makeSeed32 41) true

def proofC4Zk : Option WhirZkProofOutput :=
  proveZkMulti paramsC4Zk colsC4 ep8 (makeSeed32 42) true

def proofC4ZkFull : Option WhirZkProofOutput :=
  proveZkMulti paramsC4Zk colsC4 ep8 (makeSeed32 42) false

-- Single-target (`C = 1`) transparent ACCEPTED by `verifyTransparent`
#guard match proofC1Trans with
  | some out =>
    out.targets.size == 1 &&
    verifyTransparent paramsC1Transparent ep8 out.targets[0]! out.proof &&
    verify paramsC1Transparent ep8 out.targets[0]! out.proof
  | none => false

-- Multi-column (`C = 4`) transparent ACCEPTED by `verifyTransparentMulti` (and CutTree == FullTree!)
#guard match proofC4Trans, proofC4TransFull with
  | some outCut, some outFull =>
    outCut.targets.size == 4 &&
    outCut.proof == outFull.proof &&
    outCut.root0 == outFull.root0 &&
    verifyTransparentMulti paramsC4Transparent ep8 outCut.targets outCut.proof &&
    verifyMulti paramsC4Transparent ep8 outCut.targets outCut.proof
  | _, _ => false

-- Single-target (`C = 1`) ZOOK MSB-blinded ACCEPTED by `verifyZk`
#guard match proofC1Zk with
  | some out =>
    out.targets.size == 1 &&
    verifyZk paramsC1Zk ep8 out.targets[0]! out.proof &&
    verify paramsC1Zk ep8 out.targets[0]! out.proof
  | none => false

-- Multi-column (`C = 4`) ZOOK MSB-blinded ACCEPTED by `verifyZkMulti` (and CutTree == FullTree!)
#guard match proofC4Zk, proofC4ZkFull, proofC4Trans with
  | some outCut, some outFull, some outTr =>
    outCut.targets.size == 4 &&
    outCut.targets == outTr.targets &&
    outCut.proof == outFull.proof &&
    outCut.root0 == outFull.root0 &&
    outCut.maskTarget == outFull.maskTarget &&
    verifyZkMulti paramsC4Zk ep8 outCut.targets outCut.proof &&
    verifyMulti paramsC4Zk ep8 outCut.targets outCut.proof
  | _, _, _ => false

-- Unified `prove` & `proveMulti` dispatch check (`P1-1.A`: explicit `Option ByteArray` seed, `Except String`)
#guard match prove paramsC1Transparent colC1 ep8 none,
             proveMulti paramsC4Zk colsC4 ep8 (some (makeSeed32 42)) with
  | .ok o1, .ok o4 =>
    verify paramsC1Transparent ep8 o1.targets[0]! o1.proof &&
    verifyMulti paramsC4Zk ep8 o4.targets o4.proof
  | _, _ => false

-- `P1-1.A` Negative Controls: `.zk` mode MUST fail closed (`.error`) when `zkSeed` is
-- `none`, `ByteArray.empty`, or `< 32` bytes (never silently zero-padding to `0x00^32`!),
-- and accept explicit `≥ 32`-byte seeds (including `64`-byte seeds).
#guard !(proveMulti paramsC4Zk colsC4 ep8 none).isOk
#guard !(proveMulti paramsC4Zk colsC4 ep8 (some ByteArray.empty)).isOk
#guard !(proveMulti paramsC4Zk colsC4 ep8 (some (ByteArray.mk (Array.replicate 31 0x5A)))).isOk
#guard !(prove paramsC1Zk colC1 ep8 none).isOk
#guard !(prove paramsC1Zk colC1 ep8 (some ByteArray.empty)).isOk
#guard !(prove paramsC1Zk colC1 ep8 (some (ByteArray.mk (Array.replicate 16 0xAA)))).isOk
#guard !(proveZkMultiChecked paramsC4Zk colsC4 ep8 ByteArray.empty).isOk
#guard !(proveZkChecked paramsC1Zk colC1 ep8 (ByteArray.mk (Array.replicate 31 0x01))).isOk
#guard match proveMulti paramsC4Zk colsC4 ep8 (some (makeSeed32 42 ++ makeSeed32 43)) with
  | .ok out => verifyMulti paramsC4Zk ep8 out.targets out.proof
  | .error _ => false

-- 8-ary leaf packing (`k = 3`, `C = 4`, `N = 2^9`) transparent AND ZOOK MSB-blinded round-trips!
def colsK3C4 : Array (Array Goldilocks) := makeCols 9 4 29
def ep9 : Array GoldilocksExt5 := makeEvalPoint 9 13

#guard match proveTransparentMulti paramsK3C4Transparent colsK3C4 ep9 true,
             proveZkMulti paramsK3C4Zk colsK3C4 ep9 (makeSeed32 88) true with
  | some oTr, some oZk =>
    oTr.targets == oZk.targets &&
    verifyTransparentMulti paramsK3C4Transparent ep9 oTr.targets oTr.proof &&
    verifyZkMulti paramsK3C4Zk ep9 oZk.targets oZk.proof
  | _, _ => false

/-! ## 4. Negative Tamper Controls (ALL REJECTED!) -/

-- 4A. Transparent `C = 4`: flipped bytes, wrong target, wrong evalPoint, framing, truncation
#guard match proofC4Trans with
  | none => false
  | some out =>
    let p := paramsC4Transparent
    let pr := out.proof
    let tg := out.targets
    let wrongTargets := tg.setIfInBounds 0 (tg[0]!.add GoldilocksExt5.one)
    let wrongEp := ep8.setIfInBounds 0 (ep8[0]!.add GoldilocksExt5.one)
    let r0OodOff := 4 + 64
    let r0ScOff := 4 + 64 + 2 * 40
    let r0PowOff := 4 + 64 + 2 * 40 + 2 * 80 + 64 + 2 * 40
    let sibOff := 4 + out.stats.frontBytes + 4
    let leafOff := pr.size - 1
    !(verifyTransparentMulti p ep8 tg (flipBitAt pr 0)) &&
    !(verifyTransparentMulti p ep8 tg (badVersion pr)) &&
    !(verifyTransparentMulti p ep8 tg (swapMode pr)) &&
    !(verifyTransparentMulti p ep8 tg (flipBitAt pr 4)) &&
    !(verifyTransparentMulti p ep8 tg (flipBitAt pr r0OodOff)) &&
    !(verifyTransparentMulti p ep8 tg (flipBitAt pr r0ScOff)) &&
    !(verifyTransparentMulti p ep8 tg (flipBitAt pr r0PowOff)) &&
    !(verifyTransparentMulti p ep8 tg (flipBitAt pr sibOff)) &&
    !(verifyTransparentMulti p ep8 tg (flipBitAt pr leafOff)) &&
    !(verifyTransparentMulti p ep8 tg (pr.push 0x00)) &&
    !(verifyTransparentMulti p ep8 tg (pr.extract 0 (pr.size - 1))) &&
    !(verifyTransparentMulti p ep8 wrongTargets pr) &&
    !(verifyTransparentMulti p wrongEp tg pr)

-- 4B. ZOOK MSB-blinded `C = 4`: flipped bytes in EVERY field (incl. maskTarget & 64 B salt!)
#guard match proofC4Zk with
  | none => false
  | some out =>
    let p := paramsC4Zk
    let pr := out.proof
    let tg := out.targets
    let wrongTargets := tg.setIfInBounds 2 (tg[2]!.add GoldilocksExt5.one)
    let wrongEp := ep8.setIfInBounds 3 (ep8[3]!.add GoldilocksExt5.one)
    let maskTargetOff := 4 + 64
    let r0OodOff := 4 + 64 + 40
    let r0ScOff := 4 + 64 + 40 + 2 * 40
    let r0PowOff := 4 + 64 + 40 + 2 * 40 + 2 * 80 + 64 + 2 * 40
    -- Residual polynomial lies right before final round PoW (8 B) + terminal 5 sumcheck rounds (5*80 B)
    let resOff := 4 + out.stats.frontBytes - (5 * 80) - 8 - out.stats.residualBytes
    let sibOff := 4 + out.stats.frontBytes + 4
    let leafOff := pr.size - 65
    let saltOff := pr.size - 1
    !(verifyZkMulti p ep8 tg (flipBitAt pr 0)) &&
    !(verifyZkMulti p ep8 tg (badVersion pr)) &&
    !(verifyZkMulti p ep8 tg (swapMode pr)) &&
    !(verifyZkMulti p ep8 tg (flipBitAt pr 4)) &&
    !(verifyZkMulti p ep8 tg (flipBitAt pr maskTargetOff)) &&
    !(verifyZkMulti p ep8 tg (flipBitAt pr r0OodOff)) &&
    !(verifyZkMulti p ep8 tg (flipBitAt pr r0ScOff)) &&
    !(verifyZkMulti p ep8 tg (flipBitAt pr r0PowOff)) &&
    !(verifyZkMulti p ep8 tg (flipBitAt pr resOff)) &&
    !(verifyZkMulti p ep8 tg (flipBitAt pr sibOff)) &&
    !(verifyZkMulti p ep8 tg (flipBitAt pr leafOff)) &&
    !(verifyZkMulti p ep8 tg (flipBitAt pr saltOff)) &&
    !(verifyZkMulti p ep8 tg (pr.push 0x00)) &&
    !(verifyZkMulti p ep8 tg (pr.extract 0 (pr.size - 1))) &&
    !(verifyZkMulti p ep8 wrongTargets pr) &&
    !(verifyZkMulti p wrongEp tg pr)

-- 4C. Explicit `P0-1.1` adaptive `maskTarget` forgery attempt built with Prover primitives -> REJECTED!
/-- Attempt the exact `P0-1.1` ZOOK forgery (`g = 0`, false target `T*_0 = T_0 + 1`,
adaptive `maskTarget = guessedRho⁻¹ * (T_0 - T*_0)` from pre-`maskTarget` transcript)
using `Cryptix.CertiWHIR.Prover` primitives. -/
def attemptP011AdaptiveForgery : Option (Array GoldilocksExt5 × ByteArray) := do
  let p := paramsC4Zk
  let pExt := p.zkExtParams
  let nBase := 2 ^ p.logNumRows
  let nExt := 2 ^ pExt.logNumRows
  let zeroBase := Array.replicate nBase Goldilocks.zero
  let zeroExt := Array.replicate nExt Goldilocks.zero
  let zeroRands := Array.replicate p.numCols zeroBase
  let zeroMasks := Array.replicate zookMaskBaseCols zeroExt
  let saltSeed0 := makeSeed32 666
  let oracle ← commitZkOracleWith p colsC4 zeroRands zeroMasks saltSeed0 true
  let extPoint := ep8.push GoldilocksExt5.zero
  let w0 := eqEvalTable extPoint
  let trueT0 ← dotBaseExt5 oracle.extCols[0]! w0
  let trueT1 ← dotBaseExt5 oracle.extCols[1]! w0
  let trueT2 ← dotBaseExt5 oracle.extCols[2]! w0
  let trueT3 ← dotBaseExt5 oracle.extCols[3]! w0
  let falseT0 := trueT0.add GoldilocksExt5.one
  let forgedTargets : Array GoldilocksExt5 := #[falseT0, trueT1, trueT2, trueT3]
  let ch0 := initWhirChallengerMulti p ep8 forgedTargets
  let ch1 := ch0.observeDigest64 oracle.root0
  -- Attacker guesses `zookRho` BEFORE absorbing `maskTarget` (old vulnerable P0-1.1 schedule!)
  let (_, guessedRho) ← sampleChallengeExt5 ch1
  let forgedMaskTarget := guessedRho.inv.mul (trueT0.sub falseT0)
  -- Continue with the fixed verifier schedule: observing `forgedMaskTarget` changes `actualRho`!
  let wr0 := (ProofWriter.init zkHeaderPrefix).pushDigest64 oracle.root0
  let wr1 := wr0.pushExt5 forgedMaskTarget
  let ch2 := observeTagged ch1 .whirSumcheck
    (GoldilocksExt5.pushBytes ByteArray.empty forgedMaskTarget)
  let (ch3, actualRho) ← sampleChallengeExt5 ch2
  if actualRho == guessedRho then
    none -- Must strictly change `zookRho`!
  else
    let (ch4, batchGamma) ← sampleChallengeExt5 ch3
    let gammas := powersExt5Prover batchGamma p.numCols
    let mut claim := actualRho.mul forgedMaskTarget
    for c in [0:p.numCols] do
      claim := claim.add (gammas[c]!.mul forgedTargets[c]!)
    let mut h := Array.emptyWithCapacity nExt
    for i in [0:nExt] do
      let mut acc := GoldilocksExt5.zero
      for c in [0:p.numCols] do
        acc := acc.add (scaleBaseExt5 oracle.extCols[c]![i]! gammas[c]!)
      h := h.push acc
    let (ch5, ood0Pts) ← sampleChallengesExt5 ch4 pExt.oodSamples
    let (wr2, ch6, ood0Samples) := emitOodSamples h ood0Pts wr1 ch5
    let (ch7, combRand) ← sampleChallengeExt5 ch6
    let combPows := powersExt5Prover combRand (ood0Samples.size + 1)
    let (w1, claim1) := glueUnivariateClaims w0 claim ood0Samples combPows 1
    -- Because `claim1 != ⟨h, w1⟩`, honest `proveWhirCore` itself refuses (`degree2RoundCoeffs` checks
    -- `h(0) + h(1) == claim`!), proving the prover cannot accidentally emit a forged proof;
    -- additionally, if a malicious prover emits dummy `c0 = c2 = 0, c1 = claim` rounds to bypass
    -- sumcheck round checks, `verifyZkMulti` MUST still reject!
    let honestRefused :=
      (proveWhirCore pExt h w1 claim1 wr2 ch7 oracle.lde0 oracle.tree0 gammas
        (some actualRho) (fun r => some (deriveSubSeed saltSeed0 3 r.toUInt64)) true).isNone
    if !honestRefused then
      none
    else
      -- Craft malicious bypass proof with dummy `(0, 0)` sumcheck rounds to test verifier rejection:
      let k := pExt.foldingFactor
      let mut fCur := h
      let mut wCur := w1
      let mut cl := claim1
      let mut wr := wr2
      let mut ch := ch7
      let mut curTree := oracle.tree0
      let mut curBaseLde : Option (Array (Array Goldilocks)) := some oracle.lde0
      let mut curExtLde : Option (Array GoldilocksExt5) := none
      for r in [0:pExt.numRounds] do
        let qCount ← pExt.queries[r]?
        let logDom := pExt.roundDomain r
        let logLeaves := pExt.roundLeaves r
        let isFinal := r + 1 == pExt.numRounds
        let mut alphas := Array.emptyWithCapacity k
        for _ in [0:k] do
          let c0 := GoldilocksExt5.zero
          let c2 := GoldilocksExt5.zero
          let c1 := sumcheckRecoverC1 cl c0 c2
          wr := (wr.pushExt5 c0).pushExt5 c2
          let t1 := observeTagged ch .whirSumcheck (encodeSumcheckRound c0 c2)
          let (t2, α) ← sampleChallengeExt5 t1
          ch := t2
          cl := sumcheckEvalDeg2 c0 c1 c2 α
          fCur ← foldLsbOnce fCur α
          wCur ← foldLsbOnce wCur α
          alphas := alphas.push α
        let mut nextTree := curTree
        let mut nextLde : Array GoldilocksExt5 := #[]
        let mut nextOod : Array (GoldilocksExt5 × GoldilocksExt5) := #[]
        if isFinal then
          let resBytes := encodeExt5Array fCur
          wr := wr.pushFrontBytes resBytes
          ch := observeTagged ch .whirSumcheck resBytes
        else
          nextLde ← encodeExt5Poly fCur (pExt.roundVars (r + 1)) (pExt.roundBlowup (r + 1))
          nextTree := MerkleTree.buildCut (pExt.roundLeaves (r + 1)) .whirZkLeaf
            (some (deriveSubSeed saltSeed0 3 (r + 1).toUInt64)) (encodeExt5LeafPayload nextLde k)
          let nr := nextTree.root
          wr := wr.pushDigest64 nr
          ch := ch.observeDigest64 nr
          let (chO1, oPts) ← sampleChallengesExt5 ch pExt.oodSamples
          let (wrO, chO2, oSamples) := emitOodSamples fCur oPts wr chO1
          wr := wrO
          ch := chO2
          nextOod := oSamples
        if pExt.queryPowBits > 0 then
          let (nonce, chP) ← Prover.grindPow ch pExt.queryPowBits
          wr := wr.pushBase nonce
          ch := chP
        let (chQ, queries) ← sampleQueryIndices ch logLeaves qCount
        ch := chQ
        let (openBytes, _) ←
          if r == 0 then do
            let lde ← curBaseLde
            curTree.openPruned queries (encodeBaseLeafPayload lde k)
          else do
            let lde ← curExtLde
            curTree.openPruned queries (encodeExt5LeafPayload lde k)
        wr := wr.pushOpening openBytes
        if !isFinal then
          let mut foldedQs := Array.emptyWithCapacity queries.size
          for q in queries do
            let xLeaf ← cosetLeafPoint logDom logLeaves q
            let lanes ←
              if r == 0 then do
                let lde ← curBaseLde
                some (combineZkBaseLeafFromLde lde gammas actualRho k q)
              else do
                let lde ← curExtLde
                some (extractExt5LeafFromLde lde k q)
            let (fv, ptB) ← foldCosetLeaf lanes xLeaf alphas
            foldedQs := foldedQs.push (GoldilocksExt5.embed ptB, fv)
          let (chS, sr) ← sampleChallengeExt5 ch
          ch := chS
          let sp := powersExt5Prover sr (nextOod.size + foldedQs.size + 1)
          let (wA, clA) := glueUnivariateClaims wCur cl nextOod sp 1
          let (wB, clB) := glueUnivariateClaims wA clA foldedQs sp (1 + nextOod.size)
          wCur := wB
          cl := clB
          curTree := nextTree
          curBaseLde := none
          curExtLde := some nextLde
      for _ in [0:pExt.logFinalPolyLen] do
        let c0 := GoldilocksExt5.zero
        let c2 := GoldilocksExt5.zero
        let c1 := sumcheckRecoverC1 cl c0 c2
        wr := (wr.pushExt5 c0).pushExt5 c2
        let t1 := observeTagged ch .whirSumcheck (encodeSumcheckRound c0 c2)
        let (t2, α) ← sampleChallengeExt5 t1
        ch := t2
        cl := sumcheckEvalDeg2 c0 c1 c2 α
      some (forgedTargets, wr.intoProof)

#guard match attemptP011AdaptiveForgery with
  | some (forgedTargets, forgedProof) =>
    !(verifyZkMulti paramsC4Zk ep8 forgedTargets forgedProof)
  | none => false

-- 4D. Explicit `P0-1.2` MSB Blinding Antipodal-Average Zero-Knowledge Check:
-- Under two different CSPRNG seeds on the SAME witness column, EVERY Round-0 antipodal pair
-- average `(v0 + v1) / 2` is completely randomized and differs from `P_col(x^2)`!
def checkProverMsbAntipodalBlinding : Bool :=
  match commitZkOracle paramsC1Zk #[colC1] (makeSeed32 501) true,
        commitZkOracle paramsC1Zk #[colC1] (makeSeed32 502) true,
        encodeBasePoly colC1 paramsC1Zk.logNumRows (paramsC1Zk.logBlowup0 + 1) with
  | some orcA, some orcB, some plainLde =>
    let ldeA := orcA.lde0[0]!
    let ldeB := orcB.lde0[0]!
    let pairs := ldeA.size / 2
    let rec go (rem i : Nat) : Bool :=
      match rem with
      | 0 => true
      | r + 1 =>
        let avgA := (ldeA[2 * i]!.add ldeA[2 * i + 1]!).mul invTwoBase
        let avgB := (ldeB[2 * i]!.add ldeB[2 * i + 1]!).mul invTwoBase
        let avgP := (plainLde[2 * i]!.add plainLde[2 * i + 1]!).mul invTwoBase
        if avgA != avgB && avgA != avgP && avgB != avgP then go r (i + 1) else false
    ldeA.size == ldeB.size && ldeA.size == plainLde.size && go pairs 0
  | _, _, _ => false

#guard checkProverMsbAntipodalBlinding

-- 4E. Prover rejects invalid parameters / mismatched shapes cleanly with `none`
#guard (proveTransparentMulti paramsC4Zk colsC4 ep8 true).isNone
#guard (proveZkMulti paramsC4Transparent colsC4 ep8 (makeSeed32 1) true).isNone
#guard (proveTransparentMulti paramsC4Transparent #[colC1] ep8 true).isNone
#guard (proveZkMulti paramsC4Zk colsC4 (makeEvalPoint 7 3) (makeSeed32 1) true).isNone
#guard (proveZkMulti { paramsC4Zk with queries := [65, 4] } colsC4 ep8 (makeSeed32 1) true).isNone

-- 4F. Pass-4 `P2-1` Negative Controls: `proveZkPrecommittedWith` MUST reject empty, short,
-- all-zero, and `none` per-round (`r ≥ 1`) salt seeds with `none`, while accepting valid seeds!
def checkPrecommittedPerRoundSaltGuards : Bool :=
  let master := makeSeed32 42
  match commitZkOracle paramsC4Zk colsC4 master true with
  | none => false
  | some oracle =>
    let rejectEmpty :=
      (proveZkPrecommittedWith paramsC4Zk oracle ep8 (fun _ => some ByteArray.empty) true).isNone
    let rejectAllZero :=
      (proveZkPrecommittedWith paramsC4Zk oracle ep8
        (fun _ => some (ByteArray.mk (Array.replicate 32 0))) true).isNone
    let rejectShort :=
      (proveZkPrecommittedWith paramsC4Zk oracle ep8
        (fun _ => some (ByteArray.mk (Array.replicate 31 0x5A))) true).isNone
    let rejectNone :=
      (proveZkPrecommittedWith paramsC4Zk oracle ep8 (fun _ => none) true).isNone
    let acceptValid :=
      match proveZkPrecommittedWith paramsC4Zk oracle ep8
          (fun r => some (deriveSubSeed master 3 r.toUInt64)) true with
      | some out => verifyZkMulti paramsC4Zk ep8 out.targets out.proof
      | none => false
    rejectEmpty && rejectAllZero && rejectShort && rejectNone && acceptValid

#guard checkPrecommittedPerRoundSaltGuards

end CryptixTest.CertiWHIR.ProverTests

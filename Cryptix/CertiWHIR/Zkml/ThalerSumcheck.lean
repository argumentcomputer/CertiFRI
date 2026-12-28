import Cryptix.CertiWHIR.Zkml.WeightCommit

/-!
# Executable Pure-Lean Verifier for Degree-2 Thaler Matmul Sumcheck & Batched `Q,K,V`

Mathlib-free executable verifier (`Cryptix.CertiWHIR.Zkml.ThalerSumcheck`) matching
Rust `zkml-whir/src/thaler_sumcheck.rs` **bit-for-bit**:

1. **Open-Weight Thaler Matmul Sumcheck (`[0xF9, 0x08, 0x00, 0x06]`):**
   Verifies `C̃(r2, r1) = ∑_{k ∈ {0,1}^{log K}} Ã(k, r1) · W̃(r2, k)` in `O(log K + CertiWHIR)`
   time against offline `64 B` root `C_W`.
2. **Private-Weight Blinded `ZOOK` Thaler Matmul Sumcheck (`[0xF9, 0x09, 0x00, 0x06]`):**
   Enforces strict ZOOK Fiat-Shamir ordering (`root_m` and `δ` absorbed strictly BEFORE
   squeezing `ρ ≠ 0`) and verifies blinded evaluation `u_W = W̃(r2 || r_k) + ρ · M̃(r2 || r_k)`
   against `(C_W, C_M, ρ)` — never revealing `W̃(r2 || r_k)`.
3. **Batched `Q, K, V` Multi-Matmul (`[0xF9, 0x0A, 0x00, 0x06]`):**
   Verifies `L` shared-activation matmuls (`Q, K, V = X W_{Q,K,V}`) via ONE `log K`-round
   degree-2 sumcheck + ONE multi-column `CertiWHIR` opening against offline `C_{QKV}`.

Zero `sorry`, zero `native_decide`/`bv_decide`, zero Mathlib imports, RFC 7693 `BLAKE2b-512` only.
-/

set_option autoImplicit false

namespace Cryptix.CertiWHIR.Zkml

open Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.P3.V7
open Cryptix.CertiWHIR

/-- 4-byte wire header for open-weight degree-2 Thaler matmul sumcheck. -/
def thalerOpenHeader : ByteArray := ByteArray.mk #[0xF9, 0x08, 0x00, 0x06]

/-- 4-byte wire header for private-weight blinded `ZOOK` Thaler matmul sumcheck. -/
def thalerPrivateHeader : ByteArray := ByteArray.mk #[0xF9, 0x09, 0x00, 0x06]

/-- 4-byte wire header for batched multi-matmul (`Q, K, V = X W_{Q,K,V}`). -/
def thalerBatchedHeader : ByteArray := ByteArray.mk #[0xF9, 0x0A, 0x00, 0x06]

/-- Simple forward byte cursor with exact fail-closed bounds checks. -/
structure ForwardCursor where
  bytes : ByteArray
  pos : Nat
  deriving DecidableEq

namespace ForwardCursor

def init (bytes expectedHeader : ByteArray) : Option ForwardCursor :=
  if bytes.size < 4 || expectedHeader.size != 4 then
    none
  else if bytes[0]! != expectedHeader[0]! || bytes[1]! != expectedHeader[1]! ||
          bytes[2]! != expectedHeader[2]! || bytes[3]! != expectedHeader[3]! then
    none
  else
    some { bytes := bytes, pos := 4 }

def readBytes (c : ForwardCursor) (n : Nat) : Option (ForwardCursor × ByteArray) :=
  if c.pos + n <= c.bytes.size then
    some ({ c with pos := c.pos + n }, c.bytes.extract c.pos (c.pos + n))
  else
    none

def readU32 (c : ForwardCursor) : Option (ForwardCursor × Nat) :=
  if c.pos + 4 <= c.bytes.size then
    some ({ c with pos := c.pos + 4 }, getU32LE c.bytes c.pos)
  else
    none

def readDigest64 (c : ForwardCursor) : Option (ForwardCursor × Digest64) := do
  let (c', bs) ← c.readBytes 64
  let d ← Digest64.ofBytes? bs
  some (c', d)

def readExt5 (c : ForwardCursor) : Option (ForwardCursor × GoldilocksExt5) := do
  if c.pos + 40 <= c.bytes.size then
    let x ← GoldilocksExt5.ofBytesAt? c.bytes c.pos
    some ({ c with pos := c.pos + 40 }, x)
  else
    none

def finish (c : ForwardCursor) : Bool :=
  c.pos == c.bytes.size

end ForwardCursor

/-- Sample `count` `GoldilocksExt5` challenges sequentially from `ch`. -/
def sampleExt5VecWith (H : WhirHashOracle) (ch : V7Challenger) (count : Nat) :
    Option (V7Challenger × Array GoldilocksExt5) := do
  let mut cur := ch
  let mut out := Array.mkEmpty count
  for _ in [0:count] do
    let (next, x) ← sampleChallengeExt5With H cur
    cur := next
    out := out.push x
  some (cur, out)

/-- Run `rounds` odd-characteristic degree-2 sumcheck verifier steps from a `ForwardCursor`. -/
def runForwardSumcheckWith (H : WhirHashOracle) (curInit : ForwardCursor)
    (chInit : V7Challenger) (claimInit : GoldilocksExt5) (rounds : Nat) :
    Option (ForwardCursor × V7Challenger × GoldilocksExt5 × Array GoldilocksExt5) := do
  let mut c := curInit
  let mut t := chInit
  let mut claim := claimInit
  let mut alphas := Array.mkEmpty rounds
  for _ in [0:rounds] do
    let (c1, c0) ← c.readExt5
    let (c2, c2Coeff) ← c1.readExt5
    let c1Coeff := sumcheckRecoverC1 claim c0 c2Coeff
    if !(sumcheckCheckDeg2 claim c0 c1Coeff c2Coeff) then
      failure
    let t1 := observeTaggedWith H t .whirSumcheck (encodeSumcheckRound c0 c2Coeff)
    let (t2, α) ← sampleChallengeExt5With H t1
    claim := sumcheckEvalDeg2 c0 c1Coeff c2Coeff α
    c := c2
    t := t2
    alphas := alphas.push α
  some (c, t, claim, alphas)

/-- Pad `wPoint = r2 ++ rK` with trailing zeros up to `targetLogN`. -/
def padWeightEvalPoint (r2 rK : Array GoldilocksExt5) (targetLogN : Nat) :
    Option (Array GoldilocksExt5) :=
  let base := r2 ++ rK
  if base.size > targetLogN then
    none
  else
    some (base ++ Array.replicate (targetLogN - base.size) GoldilocksExt5.zero)

/-- Canonical `B2M16` digest of an `Array Goldilocks` (8 LE bytes per element). -/
def b2m16ValsDigest (vals : Array Goldilocks) : Digest64 :=
  let bs := vals.foldl (fun acc v => Goldilocks.pushBytes acc v) (ByteArray.emptyWithCapacity (vals.size * 8))
  b2m16RootP3 bs

/-- Transcript seed for Open or Private Thaler matmul sumcheck. -/
def initThalerChallengerWith (H : WhirHashOracle) (header : ByteArray)
    (logM logK logN : Nat) (rootW digestA digestC : Digest64) : V7Challenger :=
  let bs := header
  let bs := pushU64LE bs logM.toUInt64
  let bs := pushU64LE bs logK.toUInt64
  let bs := pushU64LE bs logN.toUInt64
  let bs := pushDigest64 bs rootW
  let bs := pushDigest64 bs digestA
  let bs := pushDigest64 bs digestC
  let seed := pushDigest64 ByteArray.empty (H.hashBytes .whirTranscriptInit bs)
  chInitWith H seed .whirAbsorb .whirSqueeze

/-- Verified claims returned by `verifyThalerOpenWith`. -/
structure VerifiedThalerOpen where
  r1 : Array GoldilocksExt5
  r2 : Array GoldilocksExt5
  rK : Array GoldilocksExt5
  vC : GoldilocksExt5
  vA : GoldilocksExt5
  vW : GoldilocksExt5
  deriving DecidableEq

/-- Oracle-parameterized claim-level verifier for Open-Weight Degree-2 Thaler Matmul Sumcheck
(`[0xF9, 0x08, 0x00, 0x06]`) against offline `64 B` root `rootW`. -/
def verifyThalerOpenWith (H : WhirHashOracle) (wParams : WhirParams)
    (logM logK logN : Nat) (rootW digestA digestC : Digest64) (proof : ByteArray) :
    Option VerifiedThalerOpen := do
  if logK + logN > wParams.logNumRows || wParams.numCols != 1 then
    failure
  let cur0 ← ForwardCursor.init proof thalerOpenHeader
  let ch0 := initThalerChallengerWith H thalerOpenHeader logM logK logN rootW digestA digestC
  let (ch1, r1) ← sampleExt5VecWith H ch0 logM
  let (ch2, r2) ← sampleExt5VecWith H ch1 logN
  let (cur1, vC) ← cur0.readExt5
  let ch3 := observeTaggedWith H ch2 .whirSumcheck (GoldilocksExt5.pushBytes ByteArray.empty vC)
  let (cur2, _ch4, claimFin, rK) ← runForwardSumcheckWith H cur1 ch3 vC logK
  let (cur3, vA) ← cur2.readExt5
  let (cur4, vW) ← cur3.readExt5
  if vA.mul vW != claimFin then
    failure
  let (cur5, whirLen) ← cur4.readU32
  let (cur6, whirProof) ← cur5.readBytes whirLen
  if !cur6.finish then
    failure
  let wEvalPt ← padWeightEvalPoint r2 rK wParams.logNumRows
  if !(verifyOpenWeightMultiWith H wParams rootW wEvalPt #[vW] whirProof) then
    failure
  some { r1 := r1, r2 := r2, rK := rK, vC := vC, vA := vA, vW := vW }

/-- Concrete RFC 7693 `BLAKE2b-512` verifier for Open-Weight Thaler Matmul Sumcheck. -/
def verifyThalerOpen (wParams : WhirParams) (logM logK logN : Nat)
    (rootW digestA digestC : Digest64) (proof : ByteArray) : Option VerifiedThalerOpen :=
  verifyThalerOpenWith blake2bWhirOracle wParams logM logK logN rootW digestA digestC proof

/-- Verified claims returned by `verifyThalerPrivateWith`. -/
structure VerifiedThalerPrivate where
  rootM : Digest64
  rho : GoldilocksExt5
  delta : GoldilocksExt5
  r1 : Array GoldilocksExt5
  r2 : Array GoldilocksExt5
  rK : Array GoldilocksExt5
  vC : GoldilocksExt5
  vA : GoldilocksExt5
  uW : GoldilocksExt5
  deriving DecidableEq

/-- Oracle-parameterized claim-level verifier for Private-Weight Blinded `ZOOK`
Thaler Matmul Sumcheck (`[0xF9, 0x09, 0x00, 0x06]`) against offline `64 B` root `rootW`. -/
def verifyThalerPrivateWith (H : WhirHashOracle) (wParams : WhirParams)
    (logM logK logN : Nat) (rootW digestA digestC : Digest64) (proof : ByteArray) :
    Option VerifiedThalerPrivate := do
  if logK + logN > wParams.logNumRows || wParams.numCols != 1 then
    failure
  let cur0 ← ForwardCursor.init proof thalerPrivateHeader
  let ch0 := initThalerChallengerWith H thalerPrivateHeader logM logK logN rootW digestA digestC
  let (ch1, r1) ← sampleExt5VecWith H ch0 logM
  let (ch2, r2) ← sampleExt5VecWith H ch1 logN
  let (cur1, vC) ← cur0.readExt5
  let ch3 := observeTaggedWith H ch2 .whirSumcheck (GoldilocksExt5.pushBytes ByteArray.empty vC)
  -- STRICT ZOOK BLINDING ORDER: read & observe `rootM` and `delta` BEFORE squeezing `rho`!
  let (cur2, rootM) ← cur1.readDigest64
  let ch4 := ch3.observeDigest64 rootM
  let (cur3, delta) ← cur2.readExt5
  let ch5 := observeTaggedWith H ch4 .whirSumcheck (GoldilocksExt5.pushBytes ByteArray.empty delta)
  let (ch6, rho) ← sampleChallengeExt5With H ch5
  if rho == GoldilocksExt5.zero then
    failure
  let sigmaBlind := vC.add (rho.mul delta)
  let (cur4, _ch7, claimFin, rK) ← runForwardSumcheckWith H cur3 ch6 sigmaBlind logK
  let (cur5, vA) ← cur4.readExt5
  let (cur6, uW) ← cur5.readExt5
  if vA.mul uW != claimFin then
    failure
  let (cur7, whirLen) ← cur6.readU32
  let (cur8, whirProof) ← cur7.readBytes whirLen
  if !cur8.finish then
    failure
  let wEvalPt ← padWeightEvalPoint r2 rK wParams.logNumRows
  let _ ← verifyPrivateWeightZookWith H wParams rootW wEvalPt (some (rootM, rho, uW)) whirProof
  some { rootM := rootM, rho := rho, delta := delta, r1 := r1, r2 := r2, rK := rK,
         vC := vC, vA := vA, uW := uW }

/-- Concrete RFC 7693 `BLAKE2b-512` verifier for Private-Weight Blinded `ZOOK` Thaler Matmul. -/
def verifyThalerPrivate (wParams : WhirParams) (logM logK logN : Nat)
    (rootW digestA digestC : Digest64) (proof : ByteArray) : Option VerifiedThalerPrivate :=
  verifyThalerPrivateWith blake2bWhirOracle wParams logM logK logN rootW digestA digestC proof

/-- Transcript seed for Batched Multi-Matmul (`Q, K, V = X W_{Q,K,V}`). -/
def initBatchedThalerChallengerWith (H : WhirHashOracle) (logM logK logN : Nat)
    (rootWMulti digestX : Digest64) (digestYs : Array Digest64) : V7Challenger :=
  let bs := thalerBatchedHeader
  let bs := pushU64LE bs logM.toUInt64
  let bs := pushU64LE bs logK.toUInt64
  let bs := pushU64LE bs logN.toUInt64
  let bs := pushU64LE bs digestYs.size.toUInt64
  let bs := pushDigest64 bs rootWMulti
  let bs := pushDigest64 bs digestX
  let bs := digestYs.foldl (fun acc d => pushDigest64 acc d) bs
  let seed := pushDigest64 ByteArray.empty (H.hashBytes .whirTranscriptInit bs)
  chInitWith H seed .whirAbsorb .whirSqueeze

/-- Verified claims returned by `verifyThalerBatchedWith`. -/
structure VerifiedThalerBatched where
  r1 : Array GoldilocksExt5
  r2 : Array GoldilocksExt5
  rK : Array GoldilocksExt5
  batchGamma : GoldilocksExt5
  vYs : Array GoldilocksExt5
  vX : GoldilocksExt5
  vWs : Array GoldilocksExt5
  deriving DecidableEq

/-- Oracle-parameterized verifier for Batched Multi-Matmul (`Q, K, V = X W_{Q,K,V}`,
`[0xF9, 0x0A, 0x00, 0x06]`) verifying `L` projections with ONE `log K`-round sumcheck
and ONE multi-column `CertiWHIR` opening against offline `rootWMulti`. -/
def verifyThalerBatchedWith (H : WhirHashOracle) (wParams : WhirParams)
    (logM logK logN : Nat) (rootWMulti digestX : Digest64) (digestYs : Array Digest64)
    (proof : ByteArray) : Option VerifiedThalerBatched := do
  let numMats := digestYs.size
  if numMats == 0 || wParams.numCols != numMats || logK + logN > wParams.logNumRows then
    failure
  let cur0 ← ForwardCursor.init proof thalerBatchedHeader
  let ch0 := initBatchedThalerChallengerWith H logM logK logN rootWMulti digestX digestYs
  let (ch1, r1) ← sampleExt5VecWith H ch0 logM
  let (ch2, r2) ← sampleExt5VecWith H ch1 logN
  let (ch3, batchGamma) ← sampleChallengeExt5With H ch2
  let mut cur := cur0
  let mut vYs := Array.mkEmpty numMats
  let mut vyBytes := ByteArray.empty
  for _ in [0:numMats] do
    let (cNext, vy) ← cur.readExt5
    cur := cNext
    vYs := vYs.push vy
    vyBytes := GoldilocksExt5.pushBytes vyBytes vy
  let ch4 := observeTaggedWith H ch3 .whirSumcheck vyBytes
  let gammas := powersExt5 batchGamma numMats
  let mut sigmaBatch := GoldilocksExt5.zero
  for i in [0:numMats] do
    sigmaBatch := sigmaBatch.add (gammas[i]!.mul vYs[i]!)
  let (cur2, _ch5, claimFin, rK) ← runForwardSumcheckWith H cur ch4 sigmaBatch logK
  let (cur3, vX) ← cur2.readExt5
  let mut curW := cur3
  let mut vWs := Array.mkEmpty numMats
  let mut vWBatch := GoldilocksExt5.zero
  for i in [0:numMats] do
    let (cNext, vw) ← curW.readExt5
    curW := cNext
    vWs := vWs.push vw
    vWBatch := vWBatch.add (gammas[i]!.mul vw)
  if vX.mul vWBatch != claimFin then
    failure
  let (cur4, whirLen) ← curW.readU32
  let (cur5, whirProof) ← cur4.readBytes whirLen
  if !cur5.finish then
    failure
  let wEvalPt ← padWeightEvalPoint r2 rK wParams.logNumRows
  if !(verifyOpenWeightMultiWith H wParams rootWMulti wEvalPt vWs whirProof) then
    failure
  some { r1 := r1, r2 := r2, rK := rK, batchGamma := batchGamma,
         vYs := vYs, vX := vX, vWs := vWs }

/-- Concrete RFC 7693 `BLAKE2b-512` verifier for Batched Multi-Matmul (`Q, K, V`). -/
def verifyThalerBatched (wParams : WhirParams) (logM logK logN : Nat)
    (rootWMulti digestX : Digest64) (digestYs : Array Digest64)
    (proof : ByteArray) : Option VerifiedThalerBatched :=
  verifyThalerBatchedWith blake2bWhirOracle wParams logM logK logN rootWMulti digestX digestYs proof

end Cryptix.CertiWHIR.Zkml

import Cryptix.CertiFRI.P3.V7Transcript
import Cryptix.CertiWHIR.Multilinear

/-!
# Odd-Characteristic Degree-2 Sumcheck Primitives for `Cryptix.CertiWHIR`

Each WHIR sumcheck round polynomial has degree 2:
`h(X) = c_0 + c_1 X + c_2 X^2`.

Because `h(0) + h(1) = c_0 + (c_0 + c_1 + c_2) = 2 * c_0 + c_1 + c_2 = claim`,
the wire omits `c_1` and the verifier reconstructs it in odd characteristic as:
`c_1 = claim - 2 * c_0 - c_2`
(NOTE: NOT characteristic-2 `claim - c_2`!).

The pair `(c_0, c_2)` is absorbed under `Blake2bDomain.whirSumcheck`, the
challenge `α : GoldilocksExt5` is squeezed, and the running claim advances to
`h(α) = c_0 + α * (c_1 + α * c_2)`.
-/

namespace Cryptix.CertiWHIR

open Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.P3.V7

/-- Reconstruct `c_1` from `(claim, c_0, c_2)` for a degree-2 sumcheck round
polynomial `h(X) = c_0 + c_1 X + c_2 X^2` satisfying `h(0) + h(1) = claim`
in odd characteristic: `c_1 = claim - 2 * c_0 - c_2`. -/
@[inline] def sumcheckRecoverC1 (claim c0 c2 : GoldilocksExt5) : GoldilocksExt5 :=
  ((claim.sub c0).sub c0).sub c2

/-- Evaluate a degree-2 round polynomial `h(X) = c_0 + c_1 X + c_2 X^2` at `α`. -/
@[inline] def sumcheckEvalDeg2 (c0 c1 c2 α : GoldilocksExt5) : GoldilocksExt5 :=
  c0.add (α.mul (c1.add (α.mul c2)))

/-- Verify `h(0) + h(1) = claim` for reconstructed `(c_0, c_1, c_2)`. -/
def sumcheckCheckDeg2 (claim c0 c1 c2 : GoldilocksExt5) : Bool :=
  let h0 := c0
  let h1 := (c0.add c1).add c2
  h0.add h1 == claim

/-- Abstract hash/compression oracle for `Cryptix.CertiWHIR`, allowing the executable
verifier to be parameterized over an arbitrary random oracle (while `blake2bWhirOracle`
recovers the concrete RFC 7693 `BLAKE2b-512` verifier definitionally). -/
structure WhirHashOracle where
  hashBytes : Blake2bDomain → ByteArray → Digest64
  compressPair : Blake2bDomain → Digest64 → Digest64 → Digest64

/-- Concrete RFC 7693 `BLAKE2b-512` oracle for `Cryptix.CertiWHIR`. -/
def blake2bWhirOracle : WhirHashOracle where
  hashBytes d msg := d.hashBytes msg
  compressPair d l r := d.compressPair l r

/-- Oracle-parameterized `V7Challenger.init`:
`state_0 = H.hashBytes absorbDomain (0_u64_le || 0^64 || seed)`. -/
def chInitWith (H : WhirHashOracle) (seed : ByteArray)
    (absorbDomain squeezeDomain : Blake2bDomain) : V7Challenger :=
  let msg := (pushDigest64 (pushU64LE ByteArray.empty 0) V7Challenger.zeroDigest) ++ seed
  let st0 := H.hashBytes absorbDomain msg
  { absorbDomain := absorbDomain
    squeezeDomain := squeezeDomain
    state := st0
    round := 0
    pending := ByteArray.empty
    squeezeCtr := 0
    outWords := #[]
    outPos := 8 }

/-- Oracle-parameterized `V7Challenger.flushIfPending`. -/
def chFlushWith (H : WhirHashOracle) (c : V7Challenger) : V7Challenger :=
  if c.pending.size == 0 then c
  else
    let nextRound := c.round + 1
    let msg := (pushDigest64 (pushU64LE ByteArray.empty nextRound) c.state) ++ c.pending
    let nextState := H.hashBytes c.absorbDomain msg
    { c with
      state := nextState
      round := nextRound
      pending := ByteArray.empty
      squeezeCtr := 0
      outWords := #[]
      outPos := 8 }

/-- Oracle-parameterized `V7Challenger.squeezeBlock`. -/
def chSqueezeBlockWith (H : WhirHashOracle) (c : V7Challenger) :
    V7Challenger × Array UInt64 :=
  let c := chFlushWith H c
  let msg := pushU64LE (pushDigest64 (pushU64LE ByteArray.empty c.round) c.state) c.squeezeCtr
  let d := H.hashBytes c.squeezeDomain msg
  let words := digest64Words d
  ({ c with squeezeCtr := c.squeezeCtr + 1, outWords := words, outPos := 0 }, words)

/-- Oracle-parameterized `V7Challenger.sampleU64`. -/
def chSampleU64With (H : WhirHashOracle) (c : V7Challenger) : V7Challenger × UInt64 :=
  let c := chFlushWith H c
  if h : c.outPos < c.outWords.size then
    let w := c.outWords[c.outPos]
    ({ c with outPos := c.outPos + 1 }, w)
  else
    let (c', words) := chSqueezeBlockWith H c
    ({ c' with outPos := 1 }, words.getD 0 0)

/-- Oracle-parameterized `V7Challenger.sampleBaseAux`. -/
def chSampleBaseAuxWith (H : WhirHashOracle) (fuel : Nat) (c : V7Challenger) :
    V7Challenger × Option Goldilocks :=
  match fuel with
  | 0 => (c, none)
  | n + 1 =>
    let (c', w) := chSampleU64With H c
    match Goldilocks.ofCanonical? w with
    | some x => (c', some x)
    | none => chSampleBaseAuxWith H n c'

/-- Oracle-parameterized `V7Challenger.sampleExt5Aux`. -/
def chSampleExt5AuxWith (H : WhirHashOracle) (fuel : Nat) (c : V7Challenger) :
    V7Challenger × Option GoldilocksExt5 :=
  let (c, x0) := chSampleBaseAuxWith H fuel c
  let (c, x1) := chSampleBaseAuxWith H fuel c
  let (c, x2) := chSampleBaseAuxWith H fuel c
  let (c, x3) := chSampleBaseAuxWith H fuel c
  let (c, x4) := chSampleBaseAuxWith H fuel c
  match x0, x1, x2, x3, x4 with
  | some c0, some c1, some c2, some c3, some c4 => (c, some ⟨c0, c1, c2, c3, c4⟩)
  | _, _, _, _, _ => (c, none)

/-- Oracle-parameterized domain-separated tag digest observation:
`observeTaggedWith H ch dom payload := ch.observeDigest64 (H.hashBytes dom payload)`. -/
def observeTaggedWith (H : WhirHashOracle) (ch : V7Challenger) (dom : Blake2bDomain)
    (payload : ByteArray) : V7Challenger :=
  ch.observeDigest64 (H.hashBytes dom payload)

/-- Encode a domain-separated tag digest for `V7Challenger`:
`obsTag ch dom payload := ch.observeDigest64 (dom.hashBytes payload)`. -/
def observeTagged (ch : V7Challenger) (dom : Blake2bDomain) (payload : ByteArray) :
    V7Challenger :=
  observeTaggedWith blake2bWhirOracle ch dom payload

/-- Encode `(c0, c2)` as 80 canonical little-endian bytes for `whirSumcheck`. -/
def encodeSumcheckRound (c0 c2 : GoldilocksExt5) : ByteArray :=
  GoldilocksExt5.pushBytes (GoldilocksExt5.pushBytes ByteArray.empty c0) c2

/-- Prover helper: compute the odd-char degree-2 sumcheck round polynomial
`(c0, c1, c2)` for `∑_{b} w(X, b) * f(X, b)` from current LSB-first tables
`w` and `f` (each of even length `2 * half`), where `w[2*i]`/`f[2*i]` are the
`X = 0` values and `w[2*i+1]`/`f[2*i+1]` are the `X = 1` values. -/
def computeSumcheckRoundDeg2 (w f : Array GoldilocksExt5) :
    Option (GoldilocksExt5 × GoldilocksExt5 × GoldilocksExt5) :=
  if w.size != f.size || w.size == 0 || w.size % 2 != 0 then
    none
  else
    let half := w.size / 2
    some <| Id.run do
      let mut h0 := GoldilocksExt5.zero
      let mut h1 := GoldilocksExt5.zero
      let mut h2 := GoldilocksExt5.zero
      for i in [0:half] do
        let w0 := w[2 * i]!
        let w1 := w[2 * i + 1]!
        let f0 := f[2 * i]!
        let f1 := f[2 * i + 1]!
        let dw := w1.sub w0
        let df := f1.sub f0
        -- h(0) = w0 * f0
        h0 := h0.add (w0.mul f0)
        -- h(1) = w1 * f1
        h1 := h1.add (w1.mul f1)
        -- leading coeff c2 = (w1 - w0) * (f1 - f0)
        h2 := h2.add (dw.mul df)
      let c0 := h0
      let c2 := h2
      let c1 := (h1.sub c0).sub c2
      return (c0, c1, c2)

/-- Maximum rejection-sampling fuel per `Goldilocks` coordinate.
Probability of exceeding 16 trials for `p = 2^64 - 2^32 + 1` is `< 2^-512`. -/
def sampleFuel : Nat := 64

/-- Oracle-parameterized `GoldilocksExt5` challenge sampler with canonical fuel. -/
def sampleChallengeExt5With (H : WhirHashOracle) (ch : V7Challenger) :
    Option (V7Challenger × GoldilocksExt5) :=
  match chSampleExt5AuxWith H sampleFuel ch with
  | (ch', some x) => some (ch', x)
  | (_, none) => none

/-- Sample a `GoldilocksExt5` challenge from `V7Challenger` with canonical fuel. -/
def sampleChallengeExt5 (ch : V7Challenger) : Option (V7Challenger × GoldilocksExt5) :=
  sampleChallengeExt5With blake2bWhirOracle ch

/-- Oracle-parameterized 64-byte `whirPow` digest binding a grinding `nonce` to
the flushed transcript state (`8 + 64 = 72 ≤ 128` bytes: single compression). -/
def powDigestWith (H : WhirHashOracle) (ch : V7Challenger) (nonce : Goldilocks) :
    V7Challenger × Digest64 :=
  let ch' := chFlushWith H ch
  let msg := pushDigest64 (pushU64LE ByteArray.empty nonce.val) ch'.state
  (ch', H.hashBytes .whirPow msg)

/-- Compute the 64-byte `whirPow` digest binding a grinding `nonce` to the flushed
transcript state (`8 + 64 = 72 ≤ 128` bytes: single `BLAKE2b-512` compression!). -/
def powDigest (ch : V7Challenger) (nonce : Goldilocks) : V7Challenger × Digest64 :=
  powDigestWith blake2bWhirOracle ch nonce

/-- Check that the low `bits` bits of `d.w0` are zero (`bits < 64`). -/
def checkPowDigest (bits : Nat) (d : Digest64) : Bool :=
  if bits == 0 then true
  else if bits >= 64 then false
  else
    let mask : UInt64 := (1 <<< bits.toUInt64) - 1
    (d.w0 &&& mask) == 0

end Cryptix.CertiWHIR

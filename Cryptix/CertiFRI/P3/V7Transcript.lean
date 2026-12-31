import Cryptix.CertiFRI.P3.Blake2b
import Cryptix.CertiFRI.P3.GoldilocksExt5

/-!
# Protocol `v7` / `v7-zk` `BLAKE2b-512` Domains and Chained-Absorb / Counter-Squeeze Transcript

Pure-Lean specification matching Rust `multi_stark::p3_adapter::domain_blake2b`
(`Blake2bDomain` and `Blake2b512V7Challenger`) bit-for-bit:

* **27 pairwise-distinct RFC 7693 16-byte `personal` domain-separation tags**
  covering plain KATs, `v7` and `v7-zk` Merkle leaf/compress, single/batch
  transcript absorb/squeeze, verifying-key / VK-auth / framed claim digests,
  and the 10 unified `ix/whir/*` WHIR / WHIR-ZK domains.
* **Fixed-state chained-absorb / counter-mode-squeeze challenger:**
  - `state_0 = BLAKE2b-512(absorbDom, 0_u64_le || 0^64 || seed)`
  - On first squeeze after observations (`pending ≠ []`), advance `round := round + 1`,
    update `state := BLAKE2b-512(absorbDom, round_u64_le || state || pending)`,
    clear `pending`, reset `squeezeCtr := 0`.
  - Each squeeze block computes
    `out = BLAKE2b-512(squeezeDom, round_u64_le || state || squeezeCtr_u64_le)`
    (8 little-endian `u64` words) and increments `squeezeCtr := squeezeCtr + 1`.
  - Observing any bytes discards remaining buffered squeeze words.
-/

namespace Cryptix.CertiFRI.P3.V7

open Cryptix.CertiFRI.P3.Blake2b

/-- Exact domain-separation roles for RFC 7693 `BLAKE2b-512` in Protocol `v7` / `v7-zk`,
matching Rust `multi_stark::p3_adapter::domain_blake2b::Blake2bDomain`. -/
inductive Blake2bDomain where
  | plain
  | v7MerkleLeaf
  | v7MerkleCompress
  | v7TranscriptAbsorbSingle
  | v7TranscriptSqueezeSingle
  | v7TranscriptAbsorbBatch
  | v7TranscriptSqueezeBatch
  | v7VerifyingKey
  | v7VkAuth
  | v7Claim
  | v7ZkMerkleLeaf
  | v7ZkMerkleCompress
  | v7ZkTranscriptAbsorbSingle
  | v7ZkTranscriptSqueezeSingle
  | v7ZkTranscriptAbsorbBatch
  | v7ZkTranscriptSqueezeBatch
  | v7ZkVerifyingKey
  | whirTranscriptInit
  | whirAbsorb
  | whirSqueeze
  | whirLeaf
  | whirZkLeaf
  | whirNode
  | whirPow
  | whirOod
  | whirSumcheck
  | whirShift
  deriving DecidableEq, Repr, Inhabited

/-- Exact 16-byte RFC 7693 `personal` tag string for each `Blake2bDomain`
(padded with `\0` to 16 bytes by `Blake2b.initState512`). -/
def Blake2bDomain.personalBytes : Blake2bDomain → ByteArray
  | .plain                      => ByteArray.empty
  | .v7MerkleLeaf               => "ix/v7/merkle/lf".toUTF8
  | .v7MerkleCompress           => "ix/v7/merkle/nd".toUTF8
  | .v7TranscriptAbsorbSingle   => "ix/v7/fs/abs/sg".toUTF8
  | .v7TranscriptSqueezeSingle  => "ix/v7/fs/sqz/sg".toUTF8
  | .v7TranscriptAbsorbBatch    => "ix/v7/fs/abs/bt".toUTF8
  | .v7TranscriptSqueezeBatch   => "ix/v7/fs/sqz/bt".toUTF8
  | .v7VerifyingKey             => "ix/v7/vk/digest".toUTF8
  | .v7VkAuth                   => "ix/v7/vk/auth".toUTF8
  | .v7Claim                    => "ix/v7/claim/dig".toUTF8
  | .v7ZkMerkleLeaf             => "ix/v7zk/mrk/lf".toUTF8
  | .v7ZkMerkleCompress         => "ix/v7zk/mrk/nd".toUTF8
  | .v7ZkTranscriptAbsorbSingle  => "ix/v7zk/abs/sg".toUTF8
  | .v7ZkTranscriptSqueezeSingle => "ix/v7zk/sqz/sg".toUTF8
  | .v7ZkTranscriptAbsorbBatch   => "ix/v7zk/abs/bt".toUTF8
  | .v7ZkTranscriptSqueezeBatch  => "ix/v7zk/sqz/bt".toUTF8
  | .v7ZkVerifyingKey            => "ix/v7zk/vk/digs".toUTF8
  | .whirTranscriptInit         => "ix/whir/txinit00".toUTF8
  | .whirAbsorb                 => "ix/whir/absorb00".toUTF8
  | .whirSqueeze                => "ix/whir/squeez00".toUTF8
  | .whirLeaf                   => "ix/whir/leaf0000".toUTF8
  | .whirZkLeaf                 => "ix/whir/zkleaf00".toUTF8
  | .whirNode                   => "ix/whir/node0000".toUTF8
  | .whirPow                    => "ix/whir/pow00000".toUTF8
  | .whirOod                    => "ix/whir/ood00000".toUTF8
  | .whirSumcheck               => "ix/whir/sumchk00".toUTF8
  | .whirShift                  => "ix/whir/shift000".toUTF8

/-- Precomputed initial RFC 7693 `BLAKE2b-512` chaining state for `d`. -/
def Blake2bDomain.initState (d : Blake2bDomain) : Digest64 :=
  initState512 d.personalBytes

/-- Every `Blake2bDomain.personalBytes` tag fits within RFC 7693's 16-byte `personal` field. -/
theorem Blake2bDomain.personalBytes_size_le_16 (d : Blake2bDomain) :
    d.personalBytes.size ≤ 16 := by
  cases d <;> decide

/-- `Blake2bDomain.v7Claim` uses exact 15-byte ASCII `"ix/v7/claim/dig"` (NUL-padded to
exact 16-byte RFC 7693 `personal` tag `"ix/v7/claim/dig\0"`). -/
theorem Blake2bDomain.v7Claim_personalBytes_size :
    Blake2bDomain.v7Claim.personalBytes.size = 15 := rfl

/-- `Blake2bDomain.v7Claim` has a distinct RFC 7693 `BLAKE2b-512` initial chaining state
from every other `Blake2bDomain` variant (kernel-checked pairwise disjointness). -/
theorem Blake2bDomain.v7Claim_initState_disjoint (d : Blake2bDomain) (h : d ≠ .v7Claim) :
    d.initState ≠ Blake2bDomain.v7Claim.initState := by
  cases d <;> first | exact absurd rfl h | decide

/-- Hash a `ByteArray` under domain `d`. -/
def Blake2bDomain.hashBytes (d : Blake2bDomain) (msg : ByteArray) : Digest64 :=
  hashWithInit d.initState msg

/-- Single-block 2-to-1 Merkle compression of two 64-byte digests under domain `d`. -/
def Blake2bDomain.compressPair (d : Blake2bDomain) (left right : Digest64) : Digest64 :=
  hashPair64WithInit d.initState left right

/-- Append a little-endian `UInt64` to a `ByteArray`. -/
def pushU64LE (bs : ByteArray) (v : UInt64) : ByteArray :=
  bs.push (v &&& 0xFF).toUInt8
    |>.push ((v >>> 8) &&& 0xFF).toUInt8
    |>.push ((v >>> 16) &&& 0xFF).toUInt8
    |>.push ((v >>> 24) &&& 0xFF).toUInt8
    |>.push ((v >>> 32) &&& 0xFF).toUInt8
    |>.push ((v >>> 40) &&& 0xFF).toUInt8
    |>.push ((v >>> 48) &&& 0xFF).toUInt8
    |>.push ((v >>> 56) &&& 0xFF).toUInt8

/-- Append the 8 little-endian `UInt64` words of a `Digest64` (64 bytes). -/
def pushDigest64 (bs : ByteArray) (d : Digest64) : ByteArray :=
  pushU64LE (pushU64LE (pushU64LE (pushU64LE
    (pushU64LE (pushU64LE (pushU64LE (pushU64LE bs d.w0) d.w1) d.w2) d.w3)
    d.w4) d.w5) d.w6) d.w7

/-- Unpack a `Digest64` into its 8 little-endian `UInt64` words. -/
def digest64Words (d : Digest64) : Array UInt64 :=
  #[d.w0, d.w1, d.w2, d.w3, d.w4, d.w5, d.w6, d.w7]

/-- State of the Protocol `v7` / `v7-zk` fixed-state chained-absorb /
counter-mode-squeeze Fiat-Shamir challenger. -/
structure V7Challenger where
  absorbDomain : Blake2bDomain
  squeezeDomain : Blake2bDomain
  state : Digest64
  round : UInt64
  pending : ByteArray
  squeezeCtr : UInt64
  outWords : Array UInt64
  outPos : Nat
  deriving DecidableEq

namespace V7Challenger

/-- Zero 64-byte digest (`[0; 8]`). -/
def zeroDigest : Digest64 := ⟨0, 0, 0, 0, 0, 0, 0, 0⟩

/-- Initialize a `V7Challenger` with domain tags and protocol seed:
`state_0 = BLAKE2b-512(absorbDomain, 0_u64_le || 0^64 || seed)`. -/
def init (seed : ByteArray) (absorbDomain squeezeDomain : Blake2bDomain) : V7Challenger :=
  let msg := (pushDigest64 (pushU64LE ByteArray.empty 0) zeroDigest) ++ seed
  let st0 := absorbDomain.hashBytes msg
  { absorbDomain := absorbDomain
    squeezeDomain := squeezeDomain
    state := st0
    round := 0
    pending := ByteArray.empty
    squeezeCtr := 0
    outWords := #[]
    outPos := 8 }

/-- Observe raw bytes into the pending absorb buffer, discarding any unused
buffered squeeze words. -/
def observeBytes (c : V7Challenger) (bytes : ByteArray) : V7Challenger :=
  { c with
    pending := c.pending ++ bytes
    outWords := #[]
    outPos := 8 }

/-- Observe a canonical Goldilocks element (8 little-endian bytes). -/
def observeBase (c : V7Challenger) (x : Goldilocks) : V7Challenger :=
  c.observeBytes (x.pushBytes ByteArray.empty)

/-- Observe a `GoldilocksExt5` element (40 canonical little-endian bytes). -/
def observeExt5 (c : V7Challenger) (x : GoldilocksExt5) : V7Challenger :=
  c.observeBytes (x.pushBytes ByteArray.empty)

/-- Observe a 64-byte `Digest64` commitment word-by-word in little-endian order. -/
def observeDigest64 (c : V7Challenger) (d : Digest64) : V7Challenger :=
  c.observeBytes (pushDigest64 ByteArray.empty d)

/-- Flush pending observed bytes into the chained state:
`round' = round + 1`, `state' = H_abs(round'_le || state || pending)`,
clearing `pending` and resetting the squeeze counter. -/
def flushIfPending (c : V7Challenger) : V7Challenger :=
  if c.pending.size == 0 then c
  else
    let nextRound := c.round + 1
    let msg := (pushDigest64 (pushU64LE ByteArray.empty nextRound) c.state) ++ c.pending
    let nextState := c.absorbDomain.hashBytes msg
    { c with
      state := nextState
      round := nextRound
      pending := ByteArray.empty
      squeezeCtr := 0
      outWords := #[]
      outPos := 8 }

/-- Squeeze one 64-byte (8-word) counter-mode block:
`H_sqz(round_le || state || squeezeCtr_le)`. -/
def squeezeBlock (c : V7Challenger) : V7Challenger × Array UInt64 :=
  let c := c.flushIfPending
  let msg := pushU64LE (pushDigest64 (pushU64LE ByteArray.empty c.round) c.state) c.squeezeCtr
  let d := c.squeezeDomain.hashBytes msg
  let words := digest64Words d
  ({ c with squeezeCtr := c.squeezeCtr + 1, outWords := words, outPos := 0 }, words)

/-- Sample the next raw little-endian `UInt64` word from the counter-mode squeeze stream. -/
def sampleU64 (c : V7Challenger) : V7Challenger × UInt64 :=
  let c := c.flushIfPending
  if h : c.outPos < c.outWords.size then
    let w := c.outWords[c.outPos]
    ({ c with outPos := c.outPos + 1 }, w)
  else
    let (c', words) := c.squeezeBlock
    ({ c' with outPos := 1 }, words.getD 0 0)

/-- Sample one canonical Goldilocks element by rejection (`w < p`), bounded by `fuel`. -/
def sampleBaseAux (fuel : Nat) (c : V7Challenger) : V7Challenger × Option Goldilocks :=
  match fuel with
  | 0 => (c, none)
  | n + 1 =>
    let (c', w) := c.sampleU64
    match Goldilocks.ofCanonical? w with
    | some x => (c', some x)
    | none => sampleBaseAux n c'

/-- Sample a `GoldilocksExt5` element (`c0..c4` sequentially). -/
def sampleExt5Aux (fuel : Nat) (c : V7Challenger) : V7Challenger × Option GoldilocksExt5 :=
  let (c, x0) := sampleBaseAux fuel c
  let (c, x1) := sampleBaseAux fuel c
  let (c, x2) := sampleBaseAux fuel c
  let (c, x3) := sampleBaseAux fuel c
  let (c, x4) := sampleBaseAux fuel c
  match x0, x1, x2, x3, x4 with
  | some c0, some c1, some c2, some c3, some c4 => (c, some ⟨c0, c1, c2, c3, c4⟩)
  | _, _, _, _, _ => (c, none)

/-- Sample the low `bits` bits of the next `UInt64` word. -/
def sampleBits (c : V7Challenger) (bits : Nat) : V7Challenger × UInt64 :=
  let (c', w) := c.sampleU64
  if bits == 0 then (c', 0)
  else
    let mask : UInt64 := (1 <<< bits.toUInt64) - 1
    (c', w &&& mask)

/-- Verify a proof-of-work grinding witness (`observeBase witness`, then check
that the low `bits` bits of `sampleBits bits` are zero). -/
def checkWitness (c : V7Challenger) (bits : Nat) (witness : Goldilocks) : V7Challenger × Bool :=
  let c1 := c.observeBase witness
  if bits == 0 then
    (c1, true)
  else
    let (c2, sampled) := c1.sampleBits bits
    (c2, sampled == 0)

end V7Challenger

end Cryptix.CertiFRI.P3.V7

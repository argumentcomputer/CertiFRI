import Cryptix.CertiFRI.Challenger
import Cryptix.CertiFRI.Params
import Cryptix.CertiFRI.P3.V7Transcript
import Cryptix.Merkle.Blake2b8Way
import Cryptix.Ntt.Goldilocks

/-!
# Protocol `v7` / `v7-zk` Prover Transcript, 8-Way PoW Grinding & Deterministic CSPRNG

Pure-Lean (`Init`-only, zero Mathlib, zero `partial`, zero FFI) prover-side
Fiat-Shamir transcript and deterministic `BLAKE2b-512` counter-mode CSPRNG:

* **`Csprng`:** Keyed `BLAKE2b-512` counter-mode DRBG seeded from an explicit
  32-byte or 64-byte seed (`personal = "ix/v7zk/csprng\0\0"`), matching
  `multi-stark/src/p3_adapter/v7_zk.rs` and ready for `ProverShell` Linux
  `AT_RANDOM` seed injection (`Csprng.mixSeeds` under `"ix/v7zk/seedmix\0"`).
  Provides exact zero-bias rejection sampling (`< P64`) for Goldilocks base
  and `GoldilocksExt5` elements as well as 32B/64B seeds & salts.
* **`V7ProverTranscript` & `v7Challenger`:** Wraps
  `Cryptix.CertiFRI.P3.V7.V7Challenger` into the certified
  `Cryptix.CertiFRI.Challenger` interface over `(Goldilocks, GoldilocksExt5, Digest64)`
  with sticky rejection-exhaustion fail-closed semantics.
* **`v7ChallengerSeed` & `v7ZkChallengerSeed`:** Exact Protocol `v7` / `v7-zk`
  domain seeds matching `domain_blake2b.rs` and `v7_zk.rs` bit-for-bit.
* **`grindPow` (8-Way Batched PoW Grinding):** Pre-hashes all full 128-byte
  blocks of the pending absorb prefix once, then tests 8 consecutive witness
  candidates `w..w+7` simultaneously via `Blake2b8Way.compress8Way` (zero byte
  serialization between absorb output and 80-byte squeeze input), returning the
  exact deterministic smallest valid witness `w`!
-/

namespace Cryptix.CertiFRI.Prover

open Cryptix.CertiFRI
open Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.P3.Blake2b
open Cryptix.CertiFRI.P3.V7
open Cryptix.Merkle.Blake2b8Way
open Cryptix.Ntt.Goldilocks

/-! ## Deterministic `BLAKE2b-512` Counter-Mode CSPRNG (`AT_RANDOM`-Ready) -/

/-- RFC 7693 `personal` tag for `BLAKE2b-512` counter-mode CSPRNG expansion
(`"ix/v7zk/csprng\0\0"`, matching `multi-stark/src/p3_adapter/v7_zk.rs`). -/
def csprngPersonal : ByteArray := "ix/v7zk/csprng".toUTF8

/-- RFC 7693 `personal` tag for mixing OS `AT_RANDOM` and caller seed bytes
(`"ix/v7zk/seedmix\0"`, matching `ProverShell` §B.2 G3). -/
def seedMixPersonal : ByteArray := "ix/v7zk/seedmix".toUTF8

/-- Deterministic `BLAKE2b-512` counter-mode CSPRNG state. -/
structure Csprng where
  /-- Key bytes (`1..64` bytes, typically 32B or 64B). -/
  key : ByteArray
  /-- Independent stream identifier (for parallel chunk/column separation). -/
  streamId : UInt64
  /-- Next 64-byte block counter. -/
  counter : UInt64
  /-- Buffered 8 little-endian `UInt64` words from the current block. -/
  buf : Array UInt64
  /-- Next unread word index in `buf` (`0..8`; `8` means refill needed). -/
  pos : Nat
  deriving DecidableEq

namespace Csprng

/-- Mix OS `AT_RANDOM` bytes with an optional caller seed into a 64-byte
domain-separated CSPRNG seed (ready for `ProverShell` pre-seccomp injection). -/
def mixSeeds (atRandom callerSeed : ByteArray) : ByteArray :=
  let msg :=
    pushU64LE ByteArray.empty atRandom.size.toUInt64
      ++ atRandom
      ++ pushU64LE ByteArray.empty callerSeed.size.toUInt64
      ++ callerSeed
  (hashWithPersonal seedMixPersonal msg).toBytes

/-- Normalize an arbitrary seed into a valid `1..64`-byte BLAKE2b key:
- empty seed → 32 zero bytes;
- `1..64` bytes (including 32B and 64B seeds) → used directly;
- `> 64` bytes → compressed to 64 bytes under `seedMixPersonal`. -/
def normalizeKey (seed : ByteArray) : ByteArray :=
  if seed.size == 0 then
    ByteArray.mk (Array.replicate 32 0)
  else if seed.size ≤ 64 then
    seed
  else
    (hashWithPersonal seedMixPersonal seed).toBytes

/-- Initialize a deterministic CSPRNG from an explicit 32B/64B `seed` and
optional `streamId`. -/
def init (seed : ByteArray) (streamId : UInt64 := 0) : Csprng :=
  { key := normalizeKey seed
    streamId
    counter := 0
    buf := #[]
    pos := 8 }

/-- Fork a child stream with a distinct `streamId` sharing the same key. -/
def fork (rng : Csprng) (newStreamId : UInt64) : Csprng :=
  { key := rng.key, streamId := newStreamId, counter := 0, buf := #[], pos := 8 }

/-- Refill the 8-word buffer via keyed `BLAKE2b-512(key, "ix/v7zk/csprng", streamId || counter)`. -/
def refill (rng : Csprng) : Csprng × Array UInt64 :=
  let msg := pushU64LE (pushU64LE ByteArray.empty rng.streamId) rng.counter
  let d := hashKeyed rng.key csprngPersonal msg
  let words := digest64Words d
  ({ rng with counter := rng.counter + 1, buf := words, pos := 0 }, words)

/-- Draw the next uniform `UInt64` word. -/
def nextU64 (rng : Csprng) : Csprng × UInt64 :=
  if h : rng.pos < rng.buf.size then
    ({ rng with pos := rng.pos + 1 }, rng.buf[rng.pos])
  else
    let (rng', words) := rng.refill
    ({ rng' with pos := 1 }, words.getD 0 0)

/-- Draw `n` uniform bytes (packed from consecutive LE `UInt64` words). -/
def nextBytes (rng : Csprng) (n : Nat) : Csprng × ByteArray :=
  let numWords := (n + 7) / 8
  let (rng', full) := go numWords rng (ByteArray.emptyWithCapacity (8 * numWords))
  (rng', full.extract 0 n)
where
  go : Nat → Csprng → ByteArray → Csprng × ByteArray
    | 0, r, acc => (r, acc)
    | k + 1, r, acc =>
      let (r', w) := r.nextU64
      go k r' (pushU64LE acc w)

/-- Draw a fresh 32-byte salt seed (for `v7-zk` Merkle commitments). -/
def nextSeed32 (rng : Csprng) : Csprng × ByteArray :=
  rng.nextBytes 32

/-- Draw a fresh 64-byte `Salt64`. -/
def nextSalt64 (rng : Csprng) : Csprng × Salt64 :=
  let (r, w0) := rng.nextU64
  let (r, w1) := r.nextU64
  let (r, w2) := r.nextU64
  let (r, w3) := r.nextU64
  let (r, w4) := r.nextU64
  let (r, w5) := r.nextU64
  let (r, w6) := r.nextU64
  let (r, w7) := r.nextU64
  (r, ⟨⟨w0, w1, w2, w3, w4, w5, w6, w7⟩⟩)

/-- Draw one canonical Goldilocks word `< P64` by exact rejection sampling
(zero modulo bias), bounded by `fuel` steps. -/
def nextGoldilocksU64 (rng : Csprng) (fuel : Nat := 256) : Csprng × UInt64 :=
  go fuel rng
where
  go : Nat → Csprng → Csprng × UInt64
    | 0, r => (r, 0)
    | k + 1, r =>
      let (r', w) := r.nextU64
      if w < P64 then (r', w) else go k r'

/-- Draw one canonical `Goldilocks` element by exact rejection sampling. -/
def nextGoldilocks (rng : Csprng) (fuel : Nat := 256) : Csprng × Goldilocks :=
  let (r', w) := rng.nextGoldilocksU64 fuel
  (r', toGoldilocks w)

/-- Draw `count` uniform canonical Goldilocks words into a flat `Array UInt64`. -/
def nextGoldilocksArray (rng : Csprng) (count : Nat) : Csprng × Array UInt64 :=
  go count rng (Array.mkEmpty count)
where
  go : Nat → Csprng → Array UInt64 → Csprng × Array UInt64
    | 0, r, acc => (r, acc)
    | k + 1, r, acc =>
      let (r', w) := r.nextGoldilocksU64
      go k r' (acc.push w)

/-- Draw one uniform `GoldilocksExt5` element (5 canonical base coordinates). -/
def nextExt5 (rng : Csprng) : Csprng × GoldilocksExt5 :=
  let (r, c0) := rng.nextGoldilocks
  let (r, c1) := r.nextGoldilocks
  let (r, c2) := r.nextGoldilocks
  let (r, c3) := r.nextGoldilocks
  let (r, c4) := r.nextGoldilocks
  (r, ⟨c0, c1, c2, c3, c4⟩)

end Csprng

/-! ## Protocol `v7` / `v7-zk` Challenger Seeds -/

/-- Canonical Protocol `v7` (`GoldilocksExt5`, `FriBatching::Tensor`) challenger
seed matching `GoldilocksV7Config::challenger_seed` in
`multi-stark/src/p3_adapter/domain_blake2b.rs` bit-for-bit. -/
def v7ChallengerSeed (params : FriParams) (capHeight : Nat := 0)
    (stage1Pinning : Bool := false) : ByteArray :=
  let bs := "multi-stark/v7".toUTF8
    |>.push 1                                     -- FriBatching::Tensor = 1
  let bs := pushU64LE bs 5                        -- ExtVal5 degree D = 5
  let bs := bs.push 1                             -- ExtensionModulus::Binomial tag = 1
  let bs := pushU64LE bs 3                        -- non-residue W = 3 (X^5 - 3)
  let bs := bs.push (if stage1Pinning then 1 else 0)
  let bs := pushU64LE bs params.logBlowup.toUInt64
  let bs := pushU64LE bs capHeight.toUInt64
  let bs := pushU64LE bs params.logFinalPolyLen.toUInt64
  let bs := pushU64LE bs params.maxLogArity.toUInt64
  let bs := pushU64LE bs params.numQueries.toUInt64
  let bs := pushU64LE bs params.commitPowBits.toUInt64
  pushU64LE bs params.queryPowBits.toUInt64

/-- Canonical Protocol `v7-zk` (`GoldilocksExt5`, `FriBatching::Tensor`, 64 B salts)
challenger seed matching `GoldilocksV7ZkConfig::challenger_seed` in
`multi-stark/src/p3_adapter/v7_zk.rs` bit-for-bit. -/
def v7ZkChallengerSeed (params : FriParams) (randomizerWidth minLogDegree : Nat)
    (capHeight : Nat := 0) (stage1Pinning : Bool := false)
    (fixedOuterShape : Bool := true) : ByteArray :=
  let bs := "multi-stark/v7-zk".toUTF8
    |>.push 1                                     -- FriBatching::Tensor = 1
  let bs := pushU64LE bs 5                        -- ExtVal5 degree D = 5
  let bs := bs.push 1                             -- ExtensionModulus::Binomial tag = 1
  let bs := pushU64LE bs 3                        -- non-residue W = 3 (X^5 - 3)
  let bs := bs.push (if stage1Pinning then 1 else 0)
  let bs := bs.push (if fixedOuterShape then 1 else 0)
  let bs := pushU64LE bs params.logBlowup.toUInt64
  let bs := pushU64LE bs capHeight.toUInt64
  let bs := pushU64LE bs params.logFinalPolyLen.toUInt64
  let bs := pushU64LE bs params.maxLogArity.toUInt64
  let bs := pushU64LE bs params.numQueries.toUInt64
  let bs := pushU64LE bs params.commitPowBits.toUInt64
  let bs := pushU64LE bs params.queryPowBits.toUInt64
  let bs := pushU64LE bs randomizerWidth.toUInt64
  pushU64LE bs minLogDegree.toUInt64

/-! ## `V7ProverTranscript` & Certified `Cryptix.CertiFRI.Challenger` Instance -/

/-- Rejection-sampling fuel per Goldilocks coordinate (256 consecutive words
above `p` occurs with probability `< 2^-8192`). -/
def v7RejectionFuel : Nat := 256

/-- Prover/verifier transcript state wrapping `V7Challenger` with a sticky
rejection-exhaustion bit (matching `ChallengerState.exhausted`). -/
structure V7ProverTranscript where
  inner : V7Challenger
  exhausted : Bool := false
  deriving DecidableEq

namespace V7ProverTranscript

/-- Initialize a `V7ProverTranscript` with explicit domain tags and seed. -/
def init (seed : ByteArray) (absorbDomain squeezeDomain : Blake2bDomain) : V7ProverTranscript :=
  { inner := V7Challenger.init seed absorbDomain squeezeDomain, exhausted := false }

/-- Initialize for transparent `v7` single-proof mode. -/
def initV7Single (seed : ByteArray) : V7ProverTranscript :=
  init seed .v7TranscriptAbsorbSingle .v7TranscriptSqueezeSingle

/-- Initialize for transparent `v7` batch-proof mode. -/
def initV7Batch (seed : ByteArray) : V7ProverTranscript :=
  init seed .v7TranscriptAbsorbBatch .v7TranscriptSqueezeBatch

/-- Initialize for hiding `v7-zk` single-proof mode. -/
def initV7ZkSingle (seed : ByteArray) : V7ProverTranscript :=
  init seed .v7ZkTranscriptAbsorbSingle .v7ZkTranscriptSqueezeSingle

/-- Initialize for hiding `v7-zk` batch-proof mode. -/
def initV7ZkBatch (seed : ByteArray) : V7ProverTranscript :=
  init seed .v7ZkTranscriptAbsorbBatch .v7ZkTranscriptSqueezeBatch

/-- Observe one `Observation Goldilocks GoldilocksExt5 Digest64`. -/
def observe (st : V7ProverTranscript) :
    Observation Goldilocks GoldilocksExt5 Digest64 → V7ProverTranscript
  | .base a => { st with inner := st.inner.observeBase a }
  | .ext e => { st with inner := st.inner.observeExt5 e }
  | .digest d => { st with inner := st.inner.observeDigest64 d }

/-- Sample one `GoldilocksExt5` challenge, setting `exhausted := true` on fuel
exhaustion so verification fails closed. -/
def sampleExt5 (st : V7ProverTranscript) : GoldilocksExt5 × V7ProverTranscript :=
  if st.exhausted then
    (GoldilocksExt5.zero, st)
  else
    let (inner', res) := st.inner.sampleExt5Aux v7RejectionFuel
    match res with
    | some e => (e, { st with inner := inner' })
    | none => (GoldilocksExt5.zero, { inner := inner', exhausted := true })

/-- Sample an integer below `2 ^ bits` (exact match to `V7Challenger.sampleBits`
for `bits < 64`). -/
def sampleBitsNat (st : V7ProverTranscript) (bits : Nat) : Nat × V7ProverTranscript :=
  if bits ≥ 64 then
    let (inner', w) := st.inner.sampleU64
    (w.toNat, { st with inner := inner' })
  else
    let (inner', w) := st.inner.sampleBits bits
    (w.toNat, { st with inner := inner' })

end V7ProverTranscript

/-- Certified `Cryptix.CertiFRI.Challenger` instance backed by
`Cryptix.CertiFRI.P3.V7.V7Challenger` (`BLAKE2b-512` chained-absorb /
counter-mode-squeeze over `Goldilocks`, `GoldilocksExt5`, `Digest64`). -/
def v7Challenger : Challenger V7ProverTranscript Goldilocks GoldilocksExt5 Digest64 where
  observe := V7ProverTranscript.observe
  sampleExt := V7ProverTranscript.sampleExt5
  sampleBits := V7ProverTranscript.sampleBitsNat
  ok st := !st.exhausted

/-! ## Deterministic Smallest-Witness PoW Grinding (Scalar & 8-Way Batched) -/

/-- Reference scalar deterministic smallest-witness PoW grinder using
`v7Challenger.checkWitness` directly. At `bits = 0` returns `(0, st)` without
absorbing (matching `Challenger.checkWitness` and `powWitnessesCanonical`). -/
def grindPowScalar (st : V7ProverTranscript) (bits : Nat) (maxIters : Nat := 1 <<< 20) :
    Option (Goldilocks × V7ProverTranscript) :=
  if st.exhausted then none
  else if bits == 0 then
    some (Goldilocks.zero, st)
  else
    go st bits maxIters 0
where
  go (st : V7ProverTranscript) (bits : Nat) :
      Nat → UInt64 → Option (Goldilocks × V7ProverTranscript)
    | 0, _ => none
    | rem + 1, w =>
      if h : w < P64 then
        let gw : Goldilocks := ⟨w, h⟩
        let (ok, st') := v7Challenger.checkWitness st bits gw
        if ok then some (gw, st') else go st bits rem (w + 1)
      else none

/-- Scan 8 squeeze output words `w0` for the smallest lane `0..7` satisfying
`(word &&& mask) == 0` with `baseW + lane < P64`. -/
private def findMatchingLane8 (sqW0 : Vec8U64) (mask baseW : UInt64) : Option UInt64 :=
  if (sqW0.l0 &&& mask) == 0 && baseW < P64 then some baseW
  else if (sqW0.l1 &&& mask) == 0 && baseW + 1 < P64 then some (baseW + 1)
  else if (sqW0.l2 &&& mask) == 0 && baseW + 2 < P64 then some (baseW + 2)
  else if (sqW0.l3 &&& mask) == 0 && baseW + 3 < P64 then some (baseW + 3)
  else if (sqW0.l4 &&& mask) == 0 && baseW + 4 < P64 then some (baseW + 4)
  else if (sqW0.l5 &&& mask) == 0 && baseW + 5 < P64 then some (baseW + 5)
  else if (sqW0.l6 &&& mask) == 0 && baseW + 6 < P64 then some (baseW + 6)
  else if (sqW0.l7 &&& mask) == 0 && baseW + 7 < P64 then some (baseW + 7)
  else none

/-- **8-Way Batched Deterministic Smallest-Witness PoW Grinder (`qpow` loop):**
Precomputes the chaining state over all full 128-byte blocks of
`(round + 1)_le || state || pending`, then evaluates 8 candidate witnesses
`w..w+7` per step via `Blake2b8Way.compress8Way` (absorb finalization + direct
register-wired 80-byte squeeze block).

Guaranteed to find the **exact same smallest witness** as `grindPowScalar`
(and validated through `v7Challenger.checkWitness` before returning). -/
def grindPow (st : V7ProverTranscript) (bits : Nat) (maxIters : Nat := 1 <<< 20) :
    Option (Goldilocks × V7ProverTranscript) :=
  if st.exhausted then none
  else if bits == 0 then
    some (Goldilocks.zero, st)
  else if bits ≥ 64 then
    none
  else
    let c := st.inner
    let nextRound := c.round + 1
    let pfx := (pushDigest64 (pushU64LE ByteArray.empty nextRound) c.state) ++ c.pending
    let fullBlocks := pfx.size / 128
    let (hPre, tLoPre, tHiPre) :=
      chainBlocks c.absorbDomain.initState (fun i => bytesBlock pfx (128 * i)) 0 0 0 fullBlocks
    let tail := pfx.extract (128 * fullBlocks) pfx.size
    let tailPlus8 := tail.size + 8
    let squeezeInit := c.squeezeDomain.initState
    let mask : UInt64 := (1 <<< bits.toUInt64) - 1
    let batches := (maxIters + 7) / 8
    match search8 hPre tLoPre tHiPre tail tailPlus8 nextRound squeezeInit mask batches 0 with
    | none => none
    | some w =>
      if h : w < P64 then
        let gw : Goldilocks := ⟨w, h⟩
        let (ok, st') := v7Challenger.checkWitness st bits gw
        if ok then some (gw, st') else none
      else none
where
  evalBatch8 (hPre : Digest64) (tLoPre tHiPre : UInt64) (tail : ByteArray) (tailPlus8 : Nat)
      (nextRound : UInt64) (squeezeInit : Digest64) (baseW : UInt64) : Vec8U64 :=
    let m0 := pushU64LE tail baseW
    let m1 := pushU64LE tail (baseW + 1)
    let m2 := pushU64LE tail (baseW + 2)
    let m3 := pushU64LE tail (baseW + 3)
    let m4 := pushU64LE tail (baseW + 4)
    let m5 := pushU64LE tail (baseW + 5)
    let m6 := pushU64LE tail (baseW + 6)
    let m7 := pushU64LE tail (baseW + 7)
    let b0 := Block8Way.pack
      (bytesBlock m0 0) (bytesBlock m1 0) (bytesBlock m2 0) (bytesBlock m3 0)
      (bytesBlock m4 0) (bytesBlock m5 0) (bytesBlock m6 0) (bytesBlock m7 0)
    let newState8 :=
      if tailPlus8 ≤ 128 then
        let (tLoF, tHiF) := addCounter tLoPre tHiPre tailPlus8.toUInt64
        compress8Way (Digest8Way.splat hPre) b0 (Vec8U64.splat tLoF) (Vec8U64.splat tHiF) true
      else
        let (tLo1, tHi1) := addCounter tLoPre tHiPre 128
        let hMid := compress8Way (Digest8Way.splat hPre) b0
          (Vec8U64.splat tLo1) (Vec8U64.splat tHi1) false
        let (tLo2, tHi2) := addCounter tLo1 tHi1 (tailPlus8 - 128).toUInt64
        let b1 := Block8Way.pack
          (bytesBlock m0 128) (bytesBlock m1 128) (bytesBlock m2 128) (bytesBlock m3 128)
          (bytesBlock m4 128) (bytesBlock m5 128) (bytesBlock m6 128) (bytesBlock m7 128)
        compress8Way hMid b1 (Vec8U64.splat tLo2) (Vec8U64.splat tHi2) true
    -- Direct register-wired 80-byte squeeze block: `nextRound_le || newState8 || 0_u64_le`
    let z := Vec8U64.splat 0
    let sqBlk : Block8Way :=
      ⟨Vec8U64.splat nextRound,
       newState8.w0, newState8.w1, newState8.w2, newState8.w3,
       newState8.w4, newState8.w5, newState8.w6, newState8.w7,
       z, z, z, z, z, z, z⟩
    let sqOut := compress8Way (Digest8Way.splat squeezeInit) sqBlk
      (Vec8U64.splat 80) (Vec8U64.splat 0) true
    sqOut.w0
  search8 (hPre : Digest64) (tLoPre tHiPre : UInt64) (tail : ByteArray) (tailPlus8 : Nat)
      (nextRound : UInt64) (squeezeInit : Digest64) (mask : UInt64) :
      Nat → UInt64 → Option UInt64
    | 0, _ => none
    | rem + 1, baseW =>
      let w0s := evalBatch8 hPre tLoPre tHiPre tail tailPlus8 nextRound squeezeInit baseW
      match findMatchingLane8 w0s mask baseW with
      | some hit => some hit
      | none => search8 hPre tLoPre tHiPre tail tailPlus8 nextRound squeezeInit mask rem (baseW + 8)

end Cryptix.CertiFRI.Prover

import CertiFri.Stark.Zk
import CertiFriP3.HidingPruned
import CertiFriP3.DomainSep
import CertiFriP3.Challenger

/-!
# The `v6-zk` verifier over Goldilocks, its cubic extension and BLAKE3

`CertiFri.Stark.verifyZk` instantiated as multi-stark's
`GoldilocksBlake3V6ZkConfig` (`multi-stark/src/types.rs`):

* the hiding commitment schemes (`hidingMmcs`), with leaves hashed under
  BLAKE3 `derive_key("multi-stark/v6-zk/merkle/leaf")` and nodes compressed
  under `derive_key("multi-stark/v6-zk/merkle/compress")`, over base-field
  rows for the trace commitments and cubic-extension rows (24 bytes per
  element, as `ExtensionMmcs` flattens them) for the FRI codewords;
* the challenger `challenger3V6ZkSingle` (BLAKE3
  `derive_key("multi-stark/v6-zk/transcript/single")`), started from the
  `v6-zk` seed (`build_v6_zk_challenger_seed`) and the `v6` shape prefix of
  `System::observe_shape` (extension degree 3, modulus tag 2, the
  verifying-key digest).

`verifyEp1Zk` is the Endpoint 1 entry: one circuit with a fixed trace, and
FRI parameters one of the two Endpoint 1 profiles.

Nothing is proved here; the instantiation is tested against proofs made by
multi-stark (`CertiFriTest/Stark/Zk.lean`, `certifri-zk-diff`).
-/

namespace CertiFri.P3

open CertiFri.Stark

/-! ## Hashers -/

/-- The bytes of an augmented base-field row: eight bytes per value, sixteen
per salt. -/
def zkBaseRowBytes (row : Array (ZkEntry Goldilocks)) : ByteArray :=
  row.foldl (fun acc e =>
    match e with
    | .val x => Goldilocks.pushBytes acc x
    | .salt s => acc ++ s.toBytes) (ByteArray.emptyWithCapacity (8 * row.size + 16))

/-- The bytes of an augmented cubic-extension row: 24 bytes per value
(`c0`, `c1`, `c2`), sixteen per salt. -/
def zkExt3RowBytes (row : Array (ZkEntry GoldilocksExt3)) : ByteArray :=
  row.foldl (fun acc e =>
    match e with
    | .val x => GoldilocksExt3.pushBytes acc x
    | .salt s => acc ++ s.toBytes) (ByteArray.emptyWithCapacity (24 * row.size + 16))

/-- The salted Merkle hasher over base-field rows. -/
def zkBaseHasher (sep : DomainSep := .v6ZkSingle) : MerkleHasher (ZkEntry Goldilocks) Digest where
  hashRows row := Blake3.deriveKeyWithKey sep.leafKey (zkBaseRowBytes row)
  compress left right := Blake3.deriveKeyPair sep.compressKey left right

/-- The salted Merkle hasher over cubic-extension rows. -/
def zkExt3Hasher (sep : DomainSep := .v6ZkSingle) :
    MerkleHasher (ZkEntry GoldilocksExt3) Digest where
  hashRows row := Blake3.deriveKeyWithKey sep.leafKey (zkExt3RowBytes row)
  compress left right := Blake3.deriveKeyPair sep.compressKey left right

/-- The hiding commitment scheme of the trace commitments. -/
def zkInputMmcs : Mmcs Goldilocks Digest := hidingMmcs zkBaseHasher

/-- The hiding commitment scheme of the FRI codewords. -/
def zkFriMmcs : Mmcs GoldilocksExt3 Digest := hidingMmcs zkExt3Hasher

/-! ## The transcript start -/

/-- Append `n` as eight little-endian bytes. -/
def pushU64 (bytes : ByteArray) (n : Nat) : ByteArray :=
  (List.range 8).foldl (fun b i => b.push ((n >>> (8 * i)) % 256).toUInt8) bytes

/-- **The `v6-zk` challenger seed** (`build_v6_zk_challenger_seed`):
`"multi-stark/v6-zk"`, then as `u64` little-endian: the extension degree (3),
the modulus tag (2, cubic trinomial), the modulus parameter (0), the batching
tag (1, tensor), the salt length (16), the randomizer width, the minimum log
degree, the log blowup, the cap height (0), the log final polynomial length,
the maximum log arity, the number of queries and the two grinding bit counts. -/
def v6ZkSeed (fri : FriParams) (randomizerWidth minLogDegree : Nat) : ByteArray :=
  [3, 2, 0, 1, 16, randomizerWidth, minLogDegree, fri.logBlowup, 0, fri.logFinalPolyLen,
    fri.maxLogArity, fri.numQueries, fri.commitPowBits, fri.queryPowBits].foldl pushU64
    "multi-stark/v6-zk".toUTF8

/-- The `v6` prefix of `System::observe_shape`: the extension degree, the
modulus tag and the verifying-key digest. -/
def v6ShapePrefix (vkDigest : Digest) : List (Observation Goldilocks GoldilocksExt3 Digest) :=
  [.base (Goldilocks.ofNat 3), .base (Goldilocks.ofNat 2), .digest vkDigest]

/-- The challenger state the `v6-zk` single-proof transcript reaches before
the circuit sizes: the seed, then the shape prefix. -/
def v6ZkInit (fri : FriParams) (randomizerWidth seedMinLogDegree : Nat) (vkDigest : Digest) :
    ChallengerState :=
  challenger3V6ZkSingle.observeAll (ChallengerState.new (v6ZkSeed fri randomizerWidth seedMinLogDegree))
    (v6ShapePrefix vkDigest)

/-! ## The verifier -/

/-- A `v6-zk` proof over Goldilocks, its cubic extension and BLAKE3, with
hiding opening proofs. -/
abbrev ZkProof := Proof Goldilocks GoldilocksExt3 Digest (HidingProof Digest) (HidingProof Digest)

/-- The `v6-zk` configuration values of `GoldilocksBlake3V6ZkConfig` for the
FRI parameters `fri` (arity-aware HVZK floor, `W_R = 4`). -/
def v6ZkParams (fri : FriParams) : ZkParams :=
  ZkParams.ofFri fri (TwoAdicOps.twoAdicity (F := Goldilocks)) 3

/-- **The `v6-zk` verifier over Goldilocks.** `seedMinLogDegree` is the minimum
log degree the prover's challenger seed binds: `zp.minLogDegree` for
multi-stark at CertiFRI 2c2f50a and later, `minZkLogDegreeLegacy` for the
e815d47 multi-stark ix pins (which enforces the arity-aware floor outside the
seed). -/
def verifyV6Zk (zp : ZkParams) (seedMinLogDegree : Nat) (sys : System Goldilocks Digest)
    (vkDigest : Digest) (claims : Array (Array Goldilocks)) (proof : ZkProof) : Bool :=
  verifyZk zp zkInputMmcs zkFriMmcs challenger3V6ZkSingle
    (v6ZkInit sys.fri zp.randomizerWidth seedMinLogDegree vkDigest) sys claims proof

/-- The FRI parameters of the two Endpoint 1 profiles. -/
def ep1Profiles : List FriParams :=
  [FriParams.ultraCompact400KBZk, FriParams.compact400KBBalanced]

/-- The Endpoint 1 `v6-zk` verifier for a prover whose challenger seed binds
`seedMinLogDegree`: the system is one circuit whose height is fixed by a fixed
trace (`check_endpoint1_outer_layout`), its FRI parameters are an Endpoint 1
profile, and the proof passes `verifyV6Zk` with the configuration multi-stark
derives for that profile (arity-aware height floor, `W_R = 4`). -/
def verifyEp1ZkWithSeed (seedMinLogDegree : Nat) (sys : System Goldilocks Digest)
    (vkDigest : Digest) (claims : Array (Array Goldilocks)) (proof : ZkProof) : Bool :=
  ep1Profiles.contains sys.fri
    && sys.circuits.size == 1
    && (sys.preprocessedIndices.getD 0 none).isSome
    && verifyV6Zk (v6ZkParams sys.fri) seedMinLogDegree sys vkDigest claims proof

/-- **The Endpoint 1 `v6-zk` verifier** for multi-stark at CertiFRI 2c2f50a and
later, whose seed binds the arity-aware floor. -/
def verifyEp1Zk (sys : System Goldilocks Digest) (vkDigest : Digest)
    (claims : Array (Array Goldilocks)) (proof : ZkProof) : Bool :=
  verifyEp1ZkWithSeed (v6ZkParams sys.fri).minLogDegree sys vkDigest claims proof

/-- The Endpoint 1 `v6-zk` verifier for the e815d47 multi-stark ix pins, whose
seed binds the legacy floor `minZkLogDegreeLegacy` while ix enforces the
arity-aware floor on the trace heights (ix 6cb0725a2). -/
def verifyEp1ZkIxPin (sys : System Goldilocks Digest) (vkDigest : Digest)
    (claims : Array (Array Goldilocks)) (proof : ZkProof) : Bool :=
  verifyEp1ZkWithSeed (minZkLogDegreeLegacy sys.fri.numQueries 3) sys vkDigest claims proof

end CertiFri.P3

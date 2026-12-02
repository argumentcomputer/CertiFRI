import CertiFri.Stark.VerifierZk
import CertiFriP3.Wire

/-!
# Decoding hiding keys and hiding batch proofs of multi-stark `v6-zk`

Decoders and encoders for the two inputs of the hiding byte-level verifier
(`CertiFriP3/VerifyBytesZk.lean`) whose format differs from `v6`: the hiding
verifying key and the hiding batch proof. The claims and the batch messages
are those of `CertiFriP3/Wire.lean`. Every decoder is built from the
combinators of `Wire.lean` and fails closed in the same way: input that ends
early, bytes left over, a field element of `p` or more, a tag other than those
listed, and a header other than the one below are rejected.

## The hiding key

The dense `v6` key of `stark-key` (`Wire.Key`), with two changes:

```text
u16 protocol_version = 6, u16 extension_degree = 3, u16 fri_batching = 1
32 bytes vk_digest            under derive_key("multi-stark/v6-zk/vk")
u16 x 9  log_blowup, cap_height, log_final_poly_len, max_log_arity,
         num_queries, commit_proof_of_work_bits, query_proof_of_work_bits,
         randomizer_width, min_log_degree
then the circuit records and the trailer of the v6 key
```

The digest of the circuits is taken in the `v6-zk` verifying-key domain
(`Blake3Domain.zkVerifyingKey`), so a hiding key and a `v6` key never have the
same digest for the same circuits unless BLAKE3 collides. The eighth and
ninth parameters are the two that multi-stark's `v6-zk` challenger seed adds
to the seven of a `v6` key (`build_v6_zk_challenger_seed`), in the order of
Ix's `stark-shrinker` envelope. A `v6` decoder reads the eighth parameter as
the stage-1 pinning flag, which must be `0` or `1`, and a hiding key has
`randomizer_width ≥ 4`; so neither decoder reads a key of the other kind. A
hiding key never asks for stage-1 pinning (`GoldilocksV6ZkConfig` has none):
its `Key.params.stage1Pinning` is `false`.

The checks of a hiding key (`ZkKey.check`) are those of a `v6` key
(`Key.check`), with the digest in the `v6-zk` domain and the fixed traces
committed at twice their height (as every hiding commitment is), and:

* `randomizer_width ≥ 4` (`ZK_RANDOMIZER_WIDTH`);
* `min_log_degree` is the floor `min_zk_log_degree` of the key's parameters
  (`VerifierZk.minZkLogDegree numQueries 3 maxLogArity`), and it is at most the
  largest log trace height `twoAdicity - 1 - log_blowup`.

## The hiding batch proof

multi-stark's `BatchProof` under `GoldilocksBlake3V6ZkConfig`: the format of
`Wire.batch`, with every Merkle multi-proof, of the input commitments and of
the folding rounds, a `HidingMultiProof`:

```text
Vec<Vec<[u8; 16]>>   salts, by height group, tallest first
Vec<[u8; 32]>        the sibling digests of the pruned Merkle proof
```

A salt is 16 bytes with no length, read as four little-endian 32-bit words
(`DomainSep.Salt16`). The opened values of a hiding proof include the
randomizer (the last quotient matrix) and, with more than one active circuit,
the boundary mask (the last lookup matrix); their shape is the verifier's
concern (`shapeOkZk`), not the decoder's.
-/

namespace CertiFri.P3.Wire

open CertiFri CertiFri.Stark Decoder

/-! ## Salts and hiding multi-proofs -/

/-- A Merkle leaf salt of `v6-zk`. -/
abbrev Salt : Type := DomainSep.Salt16

/-- The hiding multi-proof of the pruned BLAKE3 Merkle trees of `v6-zk`. -/
abbrev HidingPaths : Type := HidingMultiProof Salt (PrunedPaths Digest)

/-- A 16-byte salt, as four 32-bit words, least significant byte first. -/
def salt16 : Decoder Salt := do
  let w0 ← u32
  let w1 ← u32
  let w2 ← u32
  let w3 ← u32
  pure ⟨UInt32.ofNat w0, UInt32.ofNat w1, UInt32.ofNat w2, UInt32.ofNat w3⟩

/-- A 16-byte salt (`Salt16.toBytes`). -/
def encSalt16 (s : Salt) : List UInt8 :=
  encU32 s.w0.toNat ++ encU32 s.w1.toNat ++ encU32 s.w2.toNat ++ encU32 s.w3.toNat

/-- A pruned Merkle multi-proof, `PrunedMerklePaths`. -/
def encPrunedPaths (p : PrunedPaths Digest) : List UInt8 := encVec encDigest p.siblingHashes

/-- A hiding multi-proof (`HidingMultiProof`): the salts by height group, then
the pruned Merkle proof. -/
def hidingPaths : Decoder HidingPaths := do
  let salts ← vec (vec salt16)
  let pruned ← prunedPaths
  pure { salts, pruned }

/-- A hiding multi-proof. -/
def encHidingPaths (h : HidingPaths) : List UInt8 :=
  encVec (encVec encSalt16) h.salts ++ encPrunedPaths h.pruned

/-! ## Batch proofs over any multi-proof

The decoders of `Wire.lean` for the parts of a batch proof, with the decoder of
the Merkle multi-proofs as a parameter. With `prunedPaths` they read what the
decoders of `Wire.lean` read, except that an opening of the fixed traces with
no matrix is rejected (`preprocessedRound`). -/

section Generic

variable {P : Type}

/-- The openings of one input commitment (`BatchMultiOpening`). -/
def batchOpeningWith (proof : Decoder P) : Decoder (BatchOpening Goldilocks P) := do
  let openedValues ← vec (vec (vec felt))
  let openingProof ← proof
  pure { openedValues, openingProof }

/-- The openings of one input commitment. -/
def encBatchOpeningWith (enc : P → List UInt8) (o : BatchOpening Goldilocks P) : List UInt8 :=
  encVec (encVec (encVec encFelt)) o.openedValues ++ enc o.openingProof

/-- The openings of one folding round (`CommitPhaseMultiStep`). -/
def commitPhaseStepWith (proof : Decoder P) : Decoder (CommitPhaseStep GoldilocksExt3 P) := do
  let logArity ← u8
  let siblingValues ← vec (vec ext3)
  let openingProof ← proof
  pure { logArity, siblingValues, openingProof }

/-- The openings of one folding round. -/
def encCommitPhaseStepWith (enc : P → List UInt8) (s : CommitPhaseStep GoldilocksExt3 P) :
    List UInt8 :=
  encU8 s.logArity ++ encVec (encVec encExt3) s.siblingValues ++ enc s.openingProof

/-- A Merkle cap of exactly one root. -/
def encCap1 (d : Digest) : List UInt8 := encU64 1 ++ encDigest d

/-- An opening proof (`FriProof`). -/
def friProofWith (proof : Decoder P) :
    Decoder (FriProof Goldilocks GoldilocksExt3 Digest P P) := do
  let commitPhaseCommits ← vec cap1
  let commitPowWitnesses ← vec felt
  let inputOpenings ← vec (batchOpeningWith proof)
  let commitPhaseOpenings ← vec (commitPhaseStepWith proof)
  let finalPoly ← vec ext3
  let queryPowWitness ← felt
  pure ⟨commitPhaseCommits, commitPowWitnesses, inputOpenings, commitPhaseOpenings, finalPoly,
    queryPowWitness⟩

/-- An opening proof. -/
def encFriProofWith (enc : P → List UInt8) (f : FriProof Goldilocks GoldilocksExt3 Digest P P) :
    List UInt8 :=
  encVec encCap1 f.commitPhaseCommits ++ encVec encFelt f.commitPowWitnesses
    ++ encVec (encBatchOpeningWith enc) f.inputOpenings
    ++ encVec (encCommitPhaseStepWith enc) f.commitPhaseOpenings
    ++ encVec encExt3 f.finalPoly ++ encFelt f.queryPowWitness

/-- Opened values of one commitment round, by matrix, point and column. -/
def encOpenedRound (r : Array (Array (Array GoldilocksExt3))) : List UInt8 :=
  encVec (encVec (encVec encExt3)) r

/-- A boolean byte. -/
def encBool (b : Bool) : List UInt8 := encU8 (if b then 1 else 0)

/-- The opened values of the fixed traces: `None` when there are none, as
multi-stark writes a proof for a key without fixed traces. -/
def encPreprocessedRound (r : Array (Array (Array GoldilocksExt3))) : List UInt8 :=
  if r.isEmpty then encU8 0 else encU8 1 ++ encOpenedRound r

/-- The opened values of the fixed traces: `None` is no opened matrices, and
`Some` must carry at least one matrix. multi-stark's verifier rejects
`Some([])` (`verify_shape`: an opening of fixed traces exactly when the key has
some), so reading it as no matrices would accept bytes multi-stark rejects;
whether the number of matrices is that of the key is `shapeOkZk`'s check. -/
def preprocessedRound : Decoder (Array (Array (Array GoldilocksExt3))) := do
  let r ← option openedRound
  match r with
  | none => pure #[]
  | some r => if r.isEmpty then fail else pure r

/-- One shard proof (`Proof`): as `Wire.shardProof`, except that the opened
values of the fixed traces are read by `preprocessedRound`. -/
def shardProofWith (proof : Decoder P) :
    Decoder (Proof Goldilocks GoldilocksExt3 Digest P P) := do
  let active ← vec bool
  let stage1Commit ← cap1
  let stage2Commit ← cap1
  let quotientCommit ← cap1
  let intermediateAccumulators ← vec ext3
  let logDegrees ← vec u8
  let openingProof ← friProofWith proof
  let quotientOpened ← openedRound
  let preprocessedOpened ← preprocessedRound
  let stage1Opened ← openedRound
  let stage2Opened ← openedRound
  pure ⟨active, stage1Commit, stage2Commit, quotientCommit, intermediateAccumulators, logDegrees,
    quotientOpened, preprocessedOpened, stage1Opened, stage2Opened, openingProof⟩

/-- One shard proof. -/
def encShardProofWith (enc : P → List UInt8) (p : Proof Goldilocks GoldilocksExt3 Digest P P) :
    List UInt8 :=
  encVec encBool p.active ++ encCap1 p.stage1Commit ++ encCap1 p.stage2Commit
    ++ encCap1 p.quotientCommit ++ encVec encExt3 p.intermediateAccumulators
    ++ encVec encU8 p.logDegrees ++ encFriProofWith enc p.openingProof
    ++ encOpenedRound p.quotientOpened ++ encPreprocessedRound p.preprocessedOpened
    ++ encOpenedRound p.stage1Opened ++ encOpenedRound p.stage2Opened

/-- One shard header. -/
def encShardHeader (h : ShardHeader Goldilocks Digest) : List UInt8 :=
  encVec encBool h.active ++ encCap1 h.stage1Commit ++ encVec encU8 h.logDegrees
    ++ encVec (encVec encFelt) h.claims

/-- A batch proof (`BatchProof`): the headers, the messages, the shard proofs. -/
def batchWith (proof : Decoder P) :
    Decoder (BatchProof Goldilocks GoldilocksExt3 Digest P P) := do
  let headers ← vec shardHeader
  let messages ← vec batchMessage
  let proofs ← vec (shardProofWith proof)
  pure { preamble := { headers, messages }, proofs }

/-- A batch proof. -/
def encBatchWith (enc : P → List UInt8) (b : BatchProof Goldilocks GoldilocksExt3 Digest P P) :
    List UInt8 :=
  encVec encShardHeader b.preamble.headers ++ encVec encBatchMessage b.preamble.messages
    ++ encVec (encShardProofWith enc) b.proofs

end Generic

/-! ## Hiding batch proofs -/

/-- The hiding batch proofs the hiding verifier reads: Goldilocks, its cubic
extension, 32-byte digests and hiding multi-proofs over pruned Merkle trees,
for the input commitments and for the folding rounds alike. -/
abbrev ZkBatch : Type := BatchProof Goldilocks GoldilocksExt3 Digest HidingPaths HidingPaths

/-- A shard proof of a `ZkBatch`. -/
abbrev ZkShardProof : Type := Proof Goldilocks GoldilocksExt3 Digest HidingPaths HidingPaths

/-- A hiding batch proof. -/
def zkBatch : Decoder ZkBatch := batchWith hidingPaths

/-- Decode a hiding batch proof; fails on trailing bytes. -/
def decodeZkBatch (bytes : ByteArray) : Option ZkBatch := run zkBatch bytes

/-- A hiding batch proof, as multi-stark writes it (`BatchProof::to_bytes`). -/
def encZkBatch (b : ZkBatch) : List UInt8 := encBatchWith encHidingPaths b

/-- Encode a hiding batch proof. -/
def encodeZkBatch (b : ZkBatch) : ByteArray := ⟨(encZkBatch b).toArray⟩

/-- The messages a hiding batch proof carries, if it decodes. -/
def zkBatchMessagesOf (proofBytes : ByteArray) : Option (Array (BatchMessage Goldilocks)) :=
  (decodeZkBatch proofBytes).map (·.preamble.messages)

/-! ## The hiding key -/

/-- A hiding verifying key: a `v6` key without stage-1 pinning, whose digest is
in the `v6-zk` domain, with the randomizer width and the least log trace
height of the hiding configuration. -/
structure ZkKey where
  /-- The digest, parameters, circuits and fixed-trace commitment. -/
  key : Key
  /-- The number of base-field columns of the randomizer (`W_R`). -/
  randomizerWidth : Nat
  /-- The least log trace height of an active circuit (`min_log_degree`). -/
  minLogDegree : Nat
  deriving Inhabited

/-- The nine parameters of the header of a hiding key: the seven of a `v6` key,
the randomizer width and the least log trace height. -/
def zkKeyParams : Decoder (KeyParams × Nat × Nat) := do
  let logBlowup ← u16
  let capHeight ← u16
  let logFinalPolyLen ← u16
  let maxLogArity ← u16
  let numQueries ← u16
  let commitPowBits ← u16
  let queryPowBits ← u16
  let randomizerWidth ← u16
  let minLogDegree ← u16
  pure (⟨logBlowup, capHeight, logFinalPolyLen, maxLogArity, numQueries, commitPowBits,
    queryPowBits, false⟩, randomizerWidth, minLogDegree)

/-- The nine parameters of the header of a hiding key. -/
def encZkKeyParams (p : KeyParams) (randomizerWidth minLogDegree : Nat) : List UInt8 :=
  encU16 p.logBlowup ++ encU16 p.capHeight ++ encU16 p.logFinalPolyLen ++ encU16 p.maxLogArity
    ++ encU16 p.numQueries ++ encU16 p.commitPowBits ++ encU16 p.queryPowBits
    ++ encU16 randomizerWidth ++ encU16 minLogDegree

/-- A hiding key, without its checks. -/
def zkKey : Decoder ZkKey := do
  let version ← u16
  ensure (version == 6)
  let extDegree ← u16
  ensure (extDegree == 3)
  let batching ← u16
  ensure (batching == 1)
  let vkDigest ← digest
  let (params, randomizerWidth, minLogDegree) ← zkKeyParams
  let n ← u16
  let circuits ← many keyCircuit n
  let preprocessedCommit ← keyCommit
  let preprocessedIndices ← many prepIndex n
  pure ⟨⟨vkDigest, params, circuits, preprocessedCommit, preprocessedIndices⟩, randomizerWidth,
    minLogDegree⟩

/-- A hiding key. -/
def encZkKey (k : ZkKey) : List UInt8 :=
  encU16 6 ++ encU16 3 ++ encU16 1 ++ encDigest k.key.vkDigest
    ++ encZkKeyParams k.key.params k.randomizerWidth k.minLogDegree
    ++ encU16 k.key.circuits.size ++ encMany encKeyCircuit k.key.circuits
    ++ encKeyCommit k.key.preprocessedCommit ++ encMany encPrepIndex k.key.preprocessedIndices

/-- The digest of the circuits under `derive_key("multi-stark/v6-zk/vk")`
(`compute_vk_digest_with_domain` with `ZkVerifyingKey`): the preimage of
`vkDigestOf`, in the `v6-zk` domain. -/
def vkDigestOfZk (circuits : Array KeyCircuit) (userMax : Array Nat) : Digest :=
  Blake3Domain.zkVerifyingKey.hash ⟨(vkDigestPreimage circuits userMax).toArray⟩

/-- The hiding parameters are those of a `v6-zk` configuration: the key does
not ask for stage-1 pinning, `W_R ≥ 4`, the least log trace height is
`min_zk_log_degree` of the parameters (`VerifierZk.minZkLogDegree` over the
cubic extension), and a trace of that height fits under the largest log
trace height `twoAdicity - 1 - logBlowup`. -/
def ZkKey.paramsOk (k : ZkKey) : Bool :=
  let p := k.key.params
  !p.stage1Pinning
    && decide (zkRandomizerWidthMin ≤ k.randomizerWidth)
    && k.minLogDegree == minZkLogDegree p.numQueries 3 p.maxLogArity
    && decide (k.minLogDegree + 1 + p.logBlowup ≤ twoAdicity)

/-- The trailer of a hiding key is consistent: `Key.trailerOk` for fixed traces
committed at twice their height, so with `2 ^ min(capHeight, h + 1 + logBlowup)`
roots for `2 ^ h` the tallest fixed trace. -/
def ZkKey.trailerOk (k : ZkKey) : Bool :=
  { k.key with params := { k.key.params with logBlowup := k.key.params.logBlowup + 1 } }.trailerOk

/-- **The checks of a hiding key**: the hiding parameters (`ZkKey.paramsOk`),
the parameters of `KeyParams.ok`, every circuit record passes
`KeyCircuit.validate`, the digest in the header is the `v6-zk` digest of the
circuits, and the trailer is consistent (`ZkKey.trailerOk`). -/
def ZkKey.check (k : ZkKey) : Bool :=
  k.paramsOk && k.key.params.ok &&
    match k.key.circuits.mapM (KeyCircuit.validate k.key.params.logBlowup) with
    | none => false
    | some userMax => k.key.vkDigest == vkDigestOfZk k.key.circuits userMax && k.trailerOk

/-- Decode a hiding key and run its checks; fails on trailing bytes. -/
def decodeZkKey (bytes : ByteArray) : Option ZkKey :=
  match run zkKey bytes with
  | some k => if k.check then some k else none
  | none => none

/-- Encode a hiding key. -/
def encodeZkKey (k : ZkKey) : ByteArray := ⟨(encZkKey k).toArray⟩

/-- **The system of a hiding key**: the system of the underlying key
(`Key.buildSystem`, so cap height `0` and at most one root), with the largest
log trace height `twoAdicity - 2 - logBlowup`. Every committed polynomial of a
hiding proof has degree below twice its trace height, so its first domain has
log size at most `maxLogDegree + 1 + logBlowup = twoAdicity - 1`; the joint
Johnson bound of the opening protocol at `ultraCompact400KBZk` holds up to that
size and not at `twoAdicity`. A `v6-zk` configuration allows one more,
`twoAdicity - 1 - logBlowup`: proofs with a trace of `2 ^ (twoAdicity - 1 -
logBlowup)` rows, which Rust accepts, are rejected here (a loss of completeness
only). -/
def ZkKey.toSystem (k : ZkKey) : Option (System Goldilocks Digest) :=
  if k.key.params.stage1Pinning then none
  else
    k.key.buildSystem.map fun sys =>
      { sys with maxLogDegree := twoAdicity - 2 - k.key.params.logBlowup }

/-- The hiding parameters the verifier reads, from the key: its randomizer
width and least log trace height, and the two-adicity of Goldilocks as the
largest log size of the quotient domain (`max_log_quotient_domain`). -/
def ZkKey.hidingParams (k : ZkKey) : HidingParams where
  randomizerWidth := k.randomizerWidth
  minLogDegree := k.minLogDegree
  maxLogQuotientDomain := twoAdicity

end CertiFri.P3.Wire

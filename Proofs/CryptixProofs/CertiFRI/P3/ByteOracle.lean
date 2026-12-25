import Cryptix.CertiFRI.Stark.Verifier
import Cryptix.CertiFRI.P3.Pruned
import CryptixProofs.CertiFRI.P3.EncodingInjective
import Cryptix.CertiFRI.Stark.VerifierWeak

/-!
# The `v6` verifier against a byte-level oracle

The `v6` verifier over `GoldilocksExt3` hashes with keyed BLAKE3 in three
domains: Merkle leaves, Merkle nodes and the transcript. By
`P3/EncodingInjective.lean`, each of its hash evaluations is
`Encoding.keyedDigest` of the keyed input of one `Encoding.HashCall`, and
distinct calls have distinct keyed inputs.

This file replaces keyed BLAKE3 by an arbitrary function
`G : DomainSep.KeyedInput → Digest`, the byte-level oracle:

* `baseHasherOf`, `ext3HasherOf`, `challengerOf`: the hashers and the
  challenger with every keyed BLAKE3 evaluation answered by `G`;
* `verifyBatchOf sep G init sys batch`: `Stark.verifyBatchTensor` with Plonky3's
  pruned Merkle proofs, against `G`;
* `verifyBatchMultiArityOf sep G init sys batch`: the same for
  `Stark.verifyBatchTensorMultiArity`, the verifier of the profiles that fold
  with arities above two;
* `verifyBatchOf_keyedDigest`, `verifyBatchMultiArityOf_keyedDigest`: with
  `G = keyedDigest`, these are the executable `v6` verifiers with
  `baseHasherSep`, `ext3HasherSep` and `challenger3Sep`.

So the executable verifier is the byte-level verifier at one particular
oracle, and modelling keyed BLAKE3 as a random oracle on keyed inputs is
modelling `G` as uniformly random.

`leafInput_ne_flatten3_embed`: a nonempty row of base elements and the same
row embedded in the extension are hashed at distinct keyed inputs, as they are
in the ideal model, which hashes an extension row as the base coordinates of its
entries (`P3/ByteLink.lean`, `induced_hashers`).
-/

namespace Cryptix.CertiFRI.P3.ByteOracle

open Encoding

/-- The answers of the byte-level oracle: a digest for every keyed input. -/
abbrev ByteAns : DomainSep.KeyedInput → Type := fun _ => Digest

/-- The hasher of base rows with keyed BLAKE3 answered by `G`. -/
def baseHasherOf (sep : DomainSep) (G : DomainSep.KeyedInput → Digest) :
    MerkleHasher Goldilocks Digest where
  hashRows row := G ((HashCall.leaf row).input sep)
  compress a b := G ((HashCall.node a b).input sep)

/-- The hasher of cubic-extension rows with keyed BLAKE3 answered by `G`: a row
is hashed as the leaf of its base coordinates. -/
def ext3HasherOf (sep : DomainSep) (G : DomainSep.KeyedInput → Digest) :
    MerkleHasher GoldilocksExt3 Digest where
  hashRows row := G ((HashCall.leaf (flatten3 row)).input sep)
  compress a b := G ((HashCall.node a b).input sep)

/-- The transcript hash with keyed BLAKE3 answered by `G`. -/
def transcriptOf (sep : DomainSep) (G : DomainSep.KeyedInput → Digest) (input : ByteArray) :
    ByteArray :=
  (G ((HashCall.transcript input).input sep)).toBytes

/-- The challenger with keyed BLAKE3 answered by `G`. -/
def challengerOf (sep : DomainSep) (G : DomainSep.KeyedInput → Digest) :
    Challenger ChallengerState Goldilocks GoldilocksExt3 Digest :=
  challenger3With (transcriptOf sep G)

/-- The tensor-batched multi-shard STARK verifier with pruned Merkle proofs,
with keyed BLAKE3 answered by `G`. -/
def verifyBatchOf (sep : DomainSep) (G : DomainSep.KeyedInput → Digest) (init : ChallengerState)
    (sys : Stark.System Goldilocks Digest)
    (batch : Stark.BatchProof Goldilocks GoldilocksExt3 Digest (PrunedPaths Digest)
      (PrunedPaths Digest)) : Bool :=
  Stark.verifyBatchTensor (prunedMmcs (baseHasherOf sep G)) (prunedMmcs (ext3HasherOf sep G))
    (challengerOf sep G) init sys batch

/-- `verifyBatchOf` with the shape check `shapeOkWith qlog`. -/
def verifyBatchOfWith (qlog : Stark.Circuit Goldilocks → ℕ) (sep : DomainSep) (G : DomainSep.KeyedInput → Digest) (init : ChallengerState)
    (sys : Stark.System Goldilocks Digest)
    (batch : Stark.BatchProof Goldilocks GoldilocksExt3 Digest (PrunedPaths Digest)
      (PrunedPaths Digest)) : Bool :=
  Stark.verifyBatchTensorWith qlog (prunedMmcs (baseHasherOf sep G)) (prunedMmcs (ext3HasherOf sep G))
    (challengerOf sep G) init sys batch

/-- The multi-arity tensor-batched multi-shard STARK verifier with pruned
Merkle proofs, with keyed BLAKE3 answered by `G`. -/
def verifyBatchMultiArityOf (sep : DomainSep) (G : DomainSep.KeyedInput → Digest)
    (init : ChallengerState) (sys : Stark.System Goldilocks Digest)
    (batch : Stark.BatchProof Goldilocks GoldilocksExt3 Digest (PrunedPaths Digest)
      (PrunedPaths Digest)) : Bool :=
  Stark.verifyBatchTensorMultiArity (prunedMmcs (baseHasherOf sep G))
    (prunedMmcs (ext3HasherOf sep G)) (challengerOf sep G) init sys batch

/-- `verifyBatchMultiArityOf` with the shape check `shapeOkWith qlog`. -/
def verifyBatchMultiArityOfWith (qlog : Stark.Circuit Goldilocks → ℕ) (sep : DomainSep) (G : DomainSep.KeyedInput → Digest)
    (init : ChallengerState) (sys : Stark.System Goldilocks Digest)
    (batch : Stark.BatchProof Goldilocks GoldilocksExt3 Digest (PrunedPaths Digest)
      (PrunedPaths Digest)) : Bool :=
  Stark.verifyBatchTensorMultiArityWith qlog (prunedMmcs (baseHasherOf sep G))
    (prunedMmcs (ext3HasherOf sep G)) (challengerOf sep G) init sys batch

/-- The byte-level verifier of batches of at most `S` shards: a batch with more
headers is rejected before anything is hashed. -/
def verifyBatchBoundedOf (S : ℕ) (sep : DomainSep) (G : DomainSep.KeyedInput → Digest)
    (init : ChallengerState) (sys : Stark.System Goldilocks Digest)
    (batch : Stark.BatchProof Goldilocks GoldilocksExt3 Digest (PrunedPaths Digest)
      (PrunedPaths Digest)) : Bool :=
  decide (batch.preamble.headers.size ≤ S) && verifyBatchOf sep G init sys batch

/-- The multi-arity byte-level verifier of batches of at most `S` shards. -/
def verifyBatchMultiArityBoundedOf (S : ℕ) (sep : DomainSep) (G : DomainSep.KeyedInput → Digest)
    (init : ChallengerState) (sys : Stark.System Goldilocks Digest)
    (batch : Stark.BatchProof Goldilocks GoldilocksExt3 Digest (PrunedPaths Digest)
      (PrunedPaths Digest)) : Bool :=
  decide (batch.preamble.headers.size ≤ S) && verifyBatchMultiArityOf sep G init sys batch

theorem merkleHasher_ext {T D : Type} {H₁ H₂ : MerkleHasher T D} (h₁ : H₁.hashRows = H₂.hashRows)
    (h₂ : H₁.compress = H₂.compress) : H₁ = H₂ := by
  cases H₁
  cases H₂
  cases h₁
  cases h₂
  rfl

theorem baseHasherOf_keyedDigest (sep : DomainSep) :
    baseHasherOf sep keyedDigest = baseHasherSep sep := by
  refine merkleHasher_ext ?_ ?_
  · funext row
    exact (baseHasherSep_hashRows_eq sep row).symm
  · funext a b
    exact (hasherSep_compress_eq sep a b).symm

theorem ext3HasherOf_keyedDigest (sep : DomainSep) :
    ext3HasherOf sep keyedDigest = ext3HasherSep sep := by
  refine merkleHasher_ext ?_ ?_
  · funext row
    exact (ext3HasherSep_hashRows_eq sep row).symm
  · funext a b
    exact (ext3HasherSep_compress sep a b).symm

theorem challengerOf_keyedDigest (sep : DomainSep) :
    challengerOf sep keyedDigest = challenger3Sep sep := rfl

/-- At the oracle `keyedDigest` the byte-level verifier is the executable `v6`
verifier. -/
theorem verifyBatchOf_keyedDigest (sep : DomainSep) (init : ChallengerState)
    (sys : Stark.System Goldilocks Digest)
    (batch : Stark.BatchProof Goldilocks GoldilocksExt3 Digest (PrunedPaths Digest)
      (PrunedPaths Digest)) :
    verifyBatchOf sep keyedDigest init sys batch =
      Stark.verifyBatchTensor (prunedMmcs (baseHasherSep sep)) (prunedMmcs (ext3HasherSep sep))
        (challenger3Sep sep) init sys batch := by
  unfold verifyBatchOf
  rw [baseHasherOf_keyedDigest, ext3HasherOf_keyedDigest, challengerOf_keyedDigest]

/-- At the oracle `keyedDigest` the multi-arity byte-level verifier is the
executable multi-arity `v6` verifier. -/
theorem verifyBatchMultiArityOf_keyedDigest (sep : DomainSep) (init : ChallengerState)
    (sys : Stark.System Goldilocks Digest)
    (batch : Stark.BatchProof Goldilocks GoldilocksExt3 Digest (PrunedPaths Digest)
      (PrunedPaths Digest)) :
    verifyBatchMultiArityOf sep keyedDigest init sys batch =
      Stark.verifyBatchTensorMultiArity (prunedMmcs (baseHasherSep sep))
        (prunedMmcs (ext3HasherSep sep)) (challenger3Sep sep) init sys batch := by
  unfold verifyBatchMultiArityOf
  rw [baseHasherOf_keyedDigest, ext3HasherOf_keyedDigest, challengerOf_keyedDigest]

/-- A nonempty row of base elements and the same row embedded in the cubic
extension are hashed at distinct keyed inputs: `8 · n` bytes against
`24 · n`. -/
theorem leafInput_ne_flatten3_embed (sep : DomainSep) (row : Array Goldilocks)
    (hrow : row.size ≠ 0) :
    (HashCall.leaf row).input sep ≠
      (HashCall.leaf
        (flatten3 (row.map (ExtensionOps.embed (EF := GoldilocksExt3))))).input sep := by
  intro h
  have h' := HashCall.input_injective sep h
  simp only [HashCall.leaf.injEq] at h'
  have hs := congrArg Array.size h'
  rw [flatten3_size, Array.size_map] at hs
  omega

end Cryptix.CertiFRI.P3.ByteOracle

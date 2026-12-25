import Cryptix.CertiFRI.P3.WireZk

/-!
# The encoders of the batch proof formats, and what fits the wire

Encoders for the batch proofs of multi-stark `v6` (`Batch`) and for the batch proofs under
stage-1 pinning (`PinnedBatch`), inverse to the decoders of `Cryptix/CertiFRI/P3/Wire.lean`: the generic
batch encoder of `Cryptix/CertiFRI/P3/WireZk.lean` (`encBatchWith`) at the transparent Merkle multi-proofs
(`encPrunedPaths`). Their round trips are proved in the proofs package
(`Proofs/CryptixProofs/CertiFRI/P3/BatchRoundTrip.lean`: `decodeBatch_encodeBatch`,
`decodeBatchPinned_encodeBatchPinned`).

## What is encoded

Bincode with little-endian fixed-width integers, as the decoders read it: a `Vec` is its length
as a `u64` then its elements, a base-field element its canonical `u64`, an extension element its
three coordinates, a digest its 32 bytes, a `bool` one byte `0` or `1`, a log arity and a log
trace height one byte each, and a Merkle cap of one root the length `1` then the root. The opened
values of the fixed traces are a bincode `Option`: `None` for no opened matrices, `Some`
otherwise (`encPreprocessedRound`), as multi-stark writes them; the decoder reads both back to the
same proof.

## What fits the wire

The value types need no condition: a `Goldilocks` element is canonical by construction, and a
digest is eight 32-bit words. The encoding cannot carry a length of `2 ^ 64` or more (every
`Vec`), nor a log arity or a log trace height of `256` or more (each one byte).
`Batch.wireOk` and `PinnedBatch.wireOk` are executable checks of exactly these bounds;
`shardProofWireOkWith` is the check of a shard proof over any multi-proof, at a check `ok` of the
multi-proof.
-/

namespace Cryptix.CertiFRI.P3.Wire

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark

variable {α : Type}

/-! ## Encoders -/

/-- A batch proof (`BatchProof`): the headers, the messages, the shard proofs. -/
def encBatch (b : Batch) : List UInt8 := encBatchWith encPrunedPaths b

/-- A batch proof under stage-1 pinning: the batch proof, then the claimed values at `z₀` as a
`Vec<Vec<Vec<Challenge>>>`. -/
def encPinnedBatch (pb : PinnedBatch) : List UInt8 :=
  encBatch pb.batch ++ encVec (encVec (encVec encExt3)) pb.pinned

/-- Encode a batch proof. -/
def encodeBatch (b : Batch) : ByteArray := ⟨(encBatch b).toArray⟩

/-- Encode a batch proof under stage-1 pinning. -/
def encodeBatchPinned (pb : PinnedBatch) : ByteArray := ⟨(encPinnedBatch pb).toArray⟩

/-! ## Wire bounds -/

/-- A `Vec` fits the wire: its length fits a `u64` and every element satisfies `ok`. -/
def vecOk (ok : α → Bool) (xs : Array α) : Bool :=
  decide (xs.size < 18446744073709551616) && xs.all ok

/-- Any value: for elements with a fixed-size encoding. -/
def anyOk (_ : α) : Bool := true

/-- A value fits one byte. -/
def byteOk (n : Nat) : Bool := decide (n < 256)

/-- Opened values of one round: three nested lengths fit a `u64`. -/
def openedRoundWireOk (r : Array (Array (Array GoldilocksExt3))) : Bool :=
  vecOk (vecOk (vecOk anyOk)) r

/-- The number of sibling digests fits a `u64`. -/
def prunedPathsWireOk (p : PrunedPaths Digest) : Bool := vecOk anyOk p.siblingHashes

section Generic

variable {P : Type} (ok : P → Bool)

/-- The nested lengths of the opened values fit a `u64` and the multi-proof passes `ok`. -/
def batchOpeningWireOkWith (o : BatchOpening Goldilocks P) : Bool :=
  vecOk (vecOk (vecOk anyOk)) o.openedValues && ok o.openingProof

/-- The log arity fits a byte, the lengths a `u64`, and the multi-proof passes `ok`. -/
def commitPhaseStepWireOkWith (s : CommitPhaseStep GoldilocksExt3 P) : Bool :=
  byteOk s.logArity && vecOk (vecOk anyOk) s.siblingValues && ok s.openingProof

/-- Every length of an opening proof fits a `u64`, every log arity a byte, and every multi-proof
passes `ok`. -/
def friProofWireOkWith (f : FriProof Goldilocks GoldilocksExt3 Digest P P) : Bool :=
  vecOk anyOk f.commitPhaseCommits && vecOk anyOk f.commitPowWitnesses
    && vecOk (batchOpeningWireOkWith ok) f.inputOpenings
    && vecOk (commitPhaseStepWireOkWith ok) f.commitPhaseOpenings && vecOk anyOk f.finalPoly

/-- Every length of a shard proof fits a `u64`, every log trace height and log arity a byte, and
every multi-proof passes `ok`. -/
def shardProofWireOkWith (sp : Proof Goldilocks GoldilocksExt3 Digest P P) : Bool :=
  vecOk anyOk sp.active && vecOk anyOk sp.intermediateAccumulators
    && vecOk byteOk sp.logDegrees && friProofWireOkWith ok sp.openingProof
    && openedRoundWireOk sp.quotientOpened && openedRoundWireOk sp.preprocessedOpened
    && openedRoundWireOk sp.stage1Opened && openedRoundWireOk sp.stage2Opened

end Generic

/-- The nested lengths of the opened values and of the Merkle proof fit a `u64`. -/
def batchOpeningWireOk (o : BatchOpening Goldilocks (PrunedPaths Digest)) : Bool :=
  batchOpeningWireOkWith prunedPathsWireOk o

/-- The log arity fits a byte, the lengths a `u64`. -/
def commitPhaseStepWireOk (s : CommitPhaseStep GoldilocksExt3 (PrunedPaths Digest)) : Bool :=
  commitPhaseStepWireOkWith prunedPathsWireOk s

/-- Every length of an opening proof fits a `u64`, every log arity a byte. -/
def friProofWireOk
    (f : FriProof Goldilocks GoldilocksExt3 Digest (PrunedPaths Digest) (PrunedPaths Digest)) :
    Bool :=
  friProofWireOkWith prunedPathsWireOk f

/-- Every length of a shard proof fits a `u64`, every log trace height and log arity a byte. -/
def shardProofWireOk (sp : ShardProof) : Bool := shardProofWireOkWith prunedPathsWireOk sp

/-- Every length of a shard header fits a `u64`, every log trace height a byte. -/
def shardHeaderWireOk (h : ShardHeader Goldilocks Digest) : Bool :=
  vecOk anyOk h.active && vecOk byteOk h.logDegrees && vecOk (vecOk anyOk) h.claims

/-- The number of arguments of a message fits a `u64`. -/
def batchMessageWireOk (m : BatchMessage Goldilocks) : Bool := vecOk anyOk m.args

/-- **A batch proof fits the wire format**: every length fits a `u64`, every log trace height and
log arity a byte. -/
def Batch.wireOk (b : Batch) : Bool :=
  vecOk shardHeaderWireOk b.preamble.headers && vecOk batchMessageWireOk b.preamble.messages
    && vecOk shardProofWireOk b.proofs

/-- **A batch proof under stage-1 pinning fits the wire format**: the batch proof does
(`Batch.wireOk`) and the three nested lengths of the claimed values fit a `u64`. -/
def PinnedBatch.wireOk (pb : PinnedBatch) : Bool :=
  Batch.wireOk pb.batch && vecOk (vecOk (vecOk anyOk)) pb.pinned

end Cryptix.CertiFRI.P3.Wire

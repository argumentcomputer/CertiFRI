import CertiFriProofs.P3.WireRoundTrip

/-!
# Round trips of the batch proof codecs

Encoders for the batch proofs of multi-stark `v6` (`Batch`) and for the batch
proofs under stage-1 pinning (`PinnedBatch`), mirroring the decoders of
`CertiFriP3/Wire.lean` field by field, and the round trips: an honestly encoded
proof decodes to itself.

## What is encoded

Bincode with little-endian fixed-width integers, as the decoders read it:
a `Vec` is its length as a `u64` then its elements, a base-field element its
canonical `u64`, an extension element its three coordinates, a digest its 32
bytes, a `bool` one byte `0` or `1`, a log arity and a log trace height one
byte each, and a Merkle cap of one root the length `1` then the root
(`encCap1`).

The opened values of the fixed traces of a shard proof are a bincode
`Option`; the decoder reads a missing value as no opened matrices
(`getD #[]`). The encoder writes `None` for no opened matrices and `Some`
otherwise (`encPreprocessedOpened`), as multi-stark does for a shard without
fixed traces; either choice reads back the same proof.

## What fits the wire

The value types need no condition: a `Goldilocks` element is canonical by
construction, and a digest is eight 32-bit words. The encoding cannot carry:

* a length of `2 ^ 64` or more (every `Vec`);
* a log arity of a folding round, or a log trace height, of `256` or more
  (each is one byte).

`Batch.wireOk` and `PinnedBatch.wireOk` are executable checks of exactly
these bounds.

## Round trips

* `decodeBatch_encodeBatch`: `decodeBatch (encodeBatch b) = some b` when
  `b.wireOk = true`.
* `decodeBatchPinned_encodeBatchPinned`:
  `decodeBatchPinned (encodeBatchPinned pb) = some pb` when `pb.wireOk = true`.

The claims and the batch messages, which a batch proof also carries, have
their own round trips in `WireRoundTrip.lean` (`decodeClaims_encodeClaims`,
`decodeMessages_encodeMessages`).
-/

namespace CertiFri.P3.Wire

open CertiFri CertiFri.Fri CertiFri.Stark Decoder

variable {α β : Type}

/-! ## Encoders -/

/-- A boolean byte: `0` or `1`. -/
def encBool (b : Bool) : List UInt8 := encU8 (if b then 1 else 0)

/-- A Merkle cap of exactly one root: the length `1`, then the root. -/
def encCap1 (d : Digest) : List UInt8 := encU64 1 ++ encDigest d

/-- A pruned Merkle multi-proof: its sibling digests as a bincode `Vec`. -/
def encPrunedPaths (p : PrunedPaths Digest) : List UInt8 := encVec encDigest p.siblingHashes

/-- The openings of one input commitment (`BatchMultiOpening`). -/
def encBatchOpening (o : BatchOpening Goldilocks (PrunedPaths Digest)) : List UInt8 :=
  encVec (encVec (encVec encFelt)) o.openedValues ++ encPrunedPaths o.openingProof

/-- The openings of one folding round (`CommitPhaseMultiStep`); the log arity is
one byte. -/
def encCommitPhaseStep (s : CommitPhaseStep GoldilocksExt3 (PrunedPaths Digest)) :
    List UInt8 :=
  encU8 s.logArity ++ encVec (encVec encExt3) s.siblingValues ++ encPrunedPaths s.openingProof

/-- An opening proof (`FriProof`). -/
def encFriProof
    (f : FriProof Goldilocks GoldilocksExt3 Digest (PrunedPaths Digest) (PrunedPaths Digest)) :
    List UInt8 :=
  encVec encCap1 f.commitPhaseCommits ++ encVec encFelt f.commitPowWitnesses
    ++ encVec encBatchOpening f.inputOpenings ++ encVec encCommitPhaseStep f.commitPhaseOpenings
    ++ encVec encExt3 f.finalPoly ++ encFelt f.queryPowWitness

/-- Opened values of one commitment round, by matrix, point and column. -/
def encOpenedRound (r : Array (Array (Array GoldilocksExt3))) : List UInt8 :=
  encVec (encVec (encVec encExt3)) r

/-- The opened values of the fixed traces as a bincode `Option`: `None` when
there are no opened matrices, `Some` otherwise. -/
def encPreprocessedOpened (r : Array (Array (Array GoldilocksExt3))) : List UInt8 :=
  if r.isEmpty then encU8 0 else encU8 1 ++ encOpenedRound r

/-- One shard proof (`Proof`), in the order `shardProof` reads it. -/
def encShardProof (sp : ShardProof) : List UInt8 :=
  encVec encBool sp.active ++ encCap1 sp.stage1Commit ++ encCap1 sp.stage2Commit
    ++ encCap1 sp.quotientCommit ++ encVec encExt3 sp.intermediateAccumulators
    ++ encVec encU8 sp.logDegrees ++ encFriProof sp.openingProof
    ++ encOpenedRound sp.quotientOpened ++ encPreprocessedOpened sp.preprocessedOpened
    ++ encOpenedRound sp.stage1Opened ++ encOpenedRound sp.stage2Opened

/-- One shard header (`ShardHeader`). -/
def encShardHeader (h : ShardHeader Goldilocks Digest) : List UInt8 :=
  encVec encBool h.active ++ encCap1 h.stage1Commit ++ encVec encU8 h.logDegrees
    ++ encVec (encVec encFelt) h.claims

/-- A batch proof (`BatchProof`): the headers, the messages, the shard proofs. -/
def encBatch (b : Batch) : List UInt8 :=
  encVec encShardHeader b.preamble.headers ++ encMessages b.preamble.messages
    ++ encVec encShardProof b.proofs

/-- A batch proof under stage-1 pinning: the batch proof, then the claimed
values at `z₀` as a `Vec<Vec<Vec<Challenge>>>`. -/
def encPinnedBatch (pb : PinnedBatch) : List UInt8 :=
  encBatch pb.batch ++ encVec (encVec (encVec encExt3)) pb.pinned

/-- Encode a batch proof. -/
def encodeBatch (b : Batch) : ByteArray := ⟨(encBatch b).toArray⟩

/-- Encode a batch proof under stage-1 pinning. -/
def encodeBatchPinned (pb : PinnedBatch) : ByteArray := ⟨(encPinnedBatch pb).toArray⟩

/-! ## Wire bounds -/

/-- A `Vec` fits the wire: its length fits a `u64` and every element satisfies
`ok`. -/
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

/-- The nested lengths of the opened values and of the Merkle proof fit a
`u64`. -/
def batchOpeningWireOk (o : BatchOpening Goldilocks (PrunedPaths Digest)) : Bool :=
  vecOk (vecOk (vecOk anyOk)) o.openedValues && prunedPathsWireOk o.openingProof

/-- The log arity fits a byte, the lengths a `u64`. -/
def commitPhaseStepWireOk (s : CommitPhaseStep GoldilocksExt3 (PrunedPaths Digest)) : Bool :=
  byteOk s.logArity && vecOk (vecOk anyOk) s.siblingValues && prunedPathsWireOk s.openingProof

/-- Every length of an opening proof fits a `u64`, every log arity a byte. -/
def friProofWireOk
    (f : FriProof Goldilocks GoldilocksExt3 Digest (PrunedPaths Digest) (PrunedPaths Digest)) :
    Bool :=
  vecOk anyOk f.commitPhaseCommits && vecOk anyOk f.commitPowWitnesses
    && vecOk batchOpeningWireOk f.inputOpenings
    && vecOk commitPhaseStepWireOk f.commitPhaseOpenings && vecOk anyOk f.finalPoly

/-- Every length of a shard proof fits a `u64`, every log trace height and log
arity a byte. -/
def shardProofWireOk (sp : ShardProof) : Bool :=
  vecOk anyOk sp.active && vecOk anyOk sp.intermediateAccumulators
    && vecOk byteOk sp.logDegrees && friProofWireOk sp.openingProof
    && openedRoundWireOk sp.quotientOpened && openedRoundWireOk sp.preprocessedOpened
    && openedRoundWireOk sp.stage1Opened && openedRoundWireOk sp.stage2Opened

/-- Every length of a shard header fits a `u64`, every log trace height a
byte. -/
def shardHeaderWireOk (h : ShardHeader Goldilocks Digest) : Bool :=
  vecOk anyOk h.active && vecOk byteOk h.logDegrees && vecOk (vecOk anyOk) h.claims

/-- The number of arguments of a message fits a `u64`. -/
def batchMessageWireOk (m : BatchMessage Goldilocks) : Bool := vecOk anyOk m.args

/-- **A batch proof fits the wire format**: every length fits a `u64`, every
log trace height and log arity a byte. -/
def Batch.wireOk (b : Batch) : Bool :=
  vecOk shardHeaderWireOk b.preamble.headers && vecOk batchMessageWireOk b.preamble.messages
    && vecOk shardProofWireOk b.proofs

/-- **A batch proof under stage-1 pinning fits the wire format**: the batch
proof does (`Batch.wireOk`) and the three nested lengths of the claimed values
fit a `u64`. -/
def PinnedBatch.wireOk (pb : PinnedBatch) : Bool :=
  Batch.wireOk pb.batch && vecOk (vecOk (vecOk anyOk)) pb.pinned

/-! ## Inverting the encoders -/

theorem Inverts.anyOk {p : Decoder α} {enc : α → List UInt8} (h : Inverts p enc fun _ => True) :
    Inverts p enc (fun x => anyOk x = true) :=
  fun x _ rest => h x trivial rest

theorem vecOk_inverts {p : Decoder α} {enc : α → List UInt8} {ok : α → Bool}
    (hp : Inverts p enc (fun x => ok x = true)) :
    Inverts (vec p) (encVec enc) (fun xs => vecOk ok xs = true) := by
  intro xs h rest
  simp only [vecOk, Bool.and_eq_true, decide_eq_true_eq, Array.all_eq_true_iff_forall_mem] at h
  exact vec_inverts hp xs h rest

theorem u8_inverts_byteOk : Inverts u8 encU8 (fun n => byteOk n = true) :=
  fun n h rest => u8_inverts n (by simpa [byteOk] using h) rest

theorem bool_inverts : Inverts bool encBool (fun x => anyOk x = true) := by
  intro b _ rest
  cases b
  · simp only [bool, encBool, Bool.false_eq_true, ↓reduceIte,
      bind_enc u8_inverts (show (0 : Nat) < 256 by decide)]
    rfl
  · simp only [bool, encBool, ↓reduceIte, Nat.one_ne_zero,
      bind_enc u8_inverts (show (1 : Nat) < 256 by decide)]
    rfl

theorem cap1_inverts : Inverts cap1 encCap1 (fun x => anyOk x = true) := by
  intro d _ rest
  simp only [cap1, encCap1, List.append_assoc,
    bind_enc u64_inverts (show (1 : Nat) < 18446744073709551616 by decide), ↓reduceIte]
  exact digest_inverts d trivial rest

theorem prunedPaths_inverts : Inverts prunedPaths encPrunedPaths (prunedPathsWireOk · = true) := by
  intro p h rest
  simp only [prunedPaths, encPrunedPaths,
    bind_enc (vecOk_inverts digest_inverts.anyOk) (show vecOk anyOk p.siblingHashes = true from h)]
  rfl

theorem batchOpening_inverts :
    Inverts batchOpening encBatchOpening (batchOpeningWireOk · = true) := by
  intro o h rest
  simp only [batchOpeningWireOk, Bool.and_eq_true] at h
  simp only [batchOpening, encBatchOpening, List.append_assoc,
    bind_enc (vecOk_inverts (vecOk_inverts (vecOk_inverts felt_inverts.anyOk))) h.1,
    bind_enc prunedPaths_inverts h.2]
  rfl

theorem commitPhaseStep_inverts :
    Inverts commitPhaseStep encCommitPhaseStep (commitPhaseStepWireOk · = true) := by
  intro s h rest
  simp only [commitPhaseStepWireOk, Bool.and_eq_true] at h
  obtain ⟨⟨h₁, h₂⟩, h₃⟩ := h
  simp only [commitPhaseStep, encCommitPhaseStep, List.append_assoc,
    bind_enc u8_inverts_byteOk h₁,
    bind_enc (vecOk_inverts (vecOk_inverts ext3_inverts.anyOk)) h₂,
    bind_enc prunedPaths_inverts h₃]
  rfl

theorem friProof_inverts : Inverts friProof encFriProof (friProofWireOk · = true) := by
  intro f h rest
  simp only [friProofWireOk, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₅⟩ := h
  simp only [friProof, encFriProof, List.append_assoc,
    bind_enc (vecOk_inverts cap1_inverts) h₁,
    bind_enc (vecOk_inverts felt_inverts.anyOk) h₂,
    bind_enc (vecOk_inverts batchOpening_inverts) h₃,
    bind_enc (vecOk_inverts commitPhaseStep_inverts) h₄,
    bind_enc (vecOk_inverts ext3_inverts.anyOk) h₅,
    bind_enc felt_inverts trivial]
  rfl

theorem openedRound_inverts :
    Inverts openedRound encOpenedRound (openedRoundWireOk · = true) :=
  vecOk_inverts (vecOk_inverts (vecOk_inverts ext3_inverts.anyOk))

/-- The optional opened values of the fixed traces read back as `none` when
there are none, `some` otherwise. -/
theorem option_openedRound_encPreprocessedOpened {r : Array (Array (Array GoldilocksExt3))}
    (h : openedRoundWireOk r = true) (rest : List UInt8) :
    option openedRound (encPreprocessedOpened r ++ rest)
      = some ((if r.isEmpty then none else some r), rest) := by
  by_cases he : r.isEmpty
  · simp only [option, encPreprocessedOpened, he, ↓reduceIte,
      bind_enc u8_inverts (show (0 : Nat) < 256 by decide)]
    rfl
  · simp only [option, encPreprocessedOpened, he, ↓reduceIte, List.append_assoc,
      Nat.one_ne_zero, Bool.false_eq_true,
      bind_enc u8_inverts (show (1 : Nat) < 256 by decide),
      bind_enc openedRound_inverts h]
    rfl

theorem getD_preprocessedOpened (r : Array (Array (Array GoldilocksExt3))) :
    (if r.isEmpty then none else some r).getD #[] = r := by
  by_cases he : r.isEmpty
  · simp only [he, ↓reduceIte, Option.getD_none]
    exact (Array.isEmpty_iff.mp he).symm
  · simp only [he, Bool.false_eq_true, ↓reduceIte, Option.getD_some]

theorem preprocessedRound_encPreprocessedOpened {r : Array (Array (Array GoldilocksExt3))}
    (h : openedRoundWireOk r = true) (rest : List UInt8) :
    preprocessedRound (encPreprocessedOpened r ++ rest) = some (r, rest) := by
  unfold preprocessedRound
  rw [bind_apply, option_openedRound_encPreprocessedOpened h]
  by_cases he : r.isEmpty
  · simp only [he, ↓reduceIte]
    rw [Array.isEmpty_iff.mp he]
    rfl
  · have hs : r.size ≠ 0 := fun h0 => he (Array.isEmpty_iff_size_eq_zero.mpr h0)
    simp only [he, Bool.false_eq_true, ↓reduceIte, hs]
    rfl

theorem shardProof_inverts : Inverts shardProof encShardProof (shardProofWireOk · = true) := by
  intro sp h rest
  simp only [shardProofWireOk, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₅⟩, h₆⟩, h₇⟩, h₈⟩ := h
  simp only [shardProof, encShardProof, List.append_assoc,
    bind_enc (vecOk_inverts bool_inverts) h₁,
    bind_enc cap1_inverts (rfl : anyOk sp.stage1Commit = true),
    bind_enc cap1_inverts (rfl : anyOk sp.stage2Commit = true),
    bind_enc cap1_inverts (rfl : anyOk sp.quotientCommit = true),
    bind_enc (vecOk_inverts ext3_inverts.anyOk) h₂,
    bind_enc (vecOk_inverts u8_inverts_byteOk) h₃,
    bind_enc friProof_inverts h₄,
    bind_enc openedRound_inverts h₅,
    bind_apply preprocessedRound, preprocessedRound_encPreprocessedOpened h₆,
    bind_enc openedRound_inverts h₇,
    bind_enc openedRound_inverts h₈]
  rfl

theorem shardHeader_inverts :
    Inverts shardHeader encShardHeader (shardHeaderWireOk · = true) := by
  intro sh h rest
  simp only [shardHeaderWireOk, Bool.and_eq_true] at h
  obtain ⟨⟨h₁, h₂⟩, h₃⟩ := h
  simp only [shardHeader, encShardHeader, List.append_assoc,
    bind_enc (vecOk_inverts bool_inverts) h₁,
    bind_enc cap1_inverts (rfl : anyOk sh.stage1Commit = true),
    bind_enc (vecOk_inverts u8_inverts_byteOk) h₂,
    bind_enc (vecOk_inverts (vecOk_inverts felt_inverts.anyOk)) h₃]
  rfl

theorem batchMessage_inverts_wireOk :
    Inverts batchMessage encBatchMessage (batchMessageWireOk · = true) :=
  fun m h rest => batchMessage_inverts m
    (by simp only [batchMessageWireOk, vecOk, Bool.and_eq_true, decide_eq_true_eq] at h
        exact h.1) rest

theorem batch_inverts : Inverts batch encBatch (Batch.wireOk · = true) := by
  intro b h rest
  simp only [Batch.wireOk, Bool.and_eq_true] at h
  obtain ⟨⟨h₁, h₂⟩, h₃⟩ := h
  simp only [batch, encBatch, encMessages, List.append_assoc,
    bind_enc (vecOk_inverts shardHeader_inverts) h₁,
    bind_enc (vecOk_inverts batchMessage_inverts_wireOk) h₂,
    bind_enc (vecOk_inverts shardProof_inverts) h₃]
  rfl

theorem pinnedBatch_inverts : Inverts pinnedBatch encPinnedBatch (PinnedBatch.wireOk · = true) := by
  intro pb h rest
  simp only [PinnedBatch.wireOk, Bool.and_eq_true] at h
  simp only [pinnedBatch, encPinnedBatch, List.append_assoc,
    bind_enc batch_inverts h.1,
    bind_enc (vecOk_inverts (vecOk_inverts (vecOk_inverts ext3_inverts.anyOk))) h.2]
  rfl

/-! ## Round trips -/

/-- **The batch decoder reads back the batch encoder**, for a batch proof that
fits the wire format. -/
theorem decodeBatch_encodeBatch {b : Batch} (h : b.wireOk = true) :
    decodeBatch (encodeBatch b) = some b :=
  run_mk (batch_inverts b h [])

/-- **The pinned batch decoder reads back the pinned batch encoder**, for a
batch proof under stage-1 pinning that fits the wire format. -/
theorem decodeBatchPinned_encodeBatchPinned {pb : PinnedBatch} (h : pb.wireOk = true) :
    decodeBatchPinned (encodeBatchPinned pb) = some pb :=
  run_mk (pinnedBatch_inverts pb h [])

end CertiFri.P3.Wire

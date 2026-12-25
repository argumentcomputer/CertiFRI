import Cryptix.CertiFRI.Stark.Pinned

/-!
# The pinned batch verifier without the quotient-domain bound

`shapeOk` bounds two sizes of every active circuit with a trace of `2 ^ k` rows by the system's
`maxLogDegree`: the trace domain (`k ≤ maxLogDegree`) and the quotient domain
(`k + log₂ quotientDegree ≤ maxLogDegree`). The quotient domain is the domain of
`2 ^ k · quotientDegree` points on which the prover evaluates the quotient before splitting it into
`quotientDegree` chunks; the bound says that this domain, and its coset, exist in the two-adic
subgroup the system supports. The verifier never evaluates anything on that domain: each chunk is
committed and opened like a trace, on the coset of `2 ^ (k + logBlowup)` points, and is read at
`ζ` only. The bound is a condition for the honest prover, not a check the soundness of the
verifier rests on.

This file adds, beside the verifiers of `Cryptix/CertiFRI/Stark/Pinned.lean`, which it does not change:

* `shapeOkWith qlog`: the shape check with the quotient-domain bound `k + qlog c ≤ maxLogDegree`
  for a circuit `c`. `shapeOk` is `shapeOkWith quotientLog` with
  `quotientLog c = log₂ c.quotientDegree`.
* `shapeOkWeak`: the shape check with the quotient-domain bound replaced by the trace-domain bound
  `k ≤ maxLogDegree`; it is `shapeOkWith (fun _ => 0)`.
* `shardOkPinnedWith`, `verifyBatchPinnedWith`: `shardOkPinned` and `verifyBatchPinned` with
  `shapeOkWith qlog` in place of `shapeOk`; at `quotientLog` they are the shipped verifiers.
* `verifyBatchPinnedWeak`, `verifyBatchTensorPinnedWeak`,
  `verifyBatchTensorMultiArityPinnedWeak`: the pinned batch verifiers with `shapeOkWeak`.

The soundness theorems of the proofs package hold for `verifyBatchPinnedWith qlog` for every
`qlog`, so for the weak verifier with the bounds of the shipped one.
-/

namespace Cryptix.CertiFRI.Stark

open Cryptix.CertiFRI.Fri

section Shape

variable {F EF D InputProof CommitProof : Type}

/-- The log size, above the trace domain, of the domain on which the quotient of a circuit is
computed: `log₂ quotientDegree`. -/
def quotientLog (c : Circuit F) : Nat :=
  Nat.log2 c.quotientDegree

/-- **The shape check with the quotient-domain bound `k + qlog c ≤ maxLogDegree`**: `shapeOk`
with `qlog c` in place of `log₂ c.quotientDegree`. -/
def shapeOkWith [FieldOps F] [FieldOps EF] [ExtensionOps F EF] (qlog : Circuit F → Nat)
    (sys : System F D) (proof : Proof F EF D InputProof CommitProof) : Bool :=
  let d := ExtensionOps.degree (F := F) (EF := EF)
  let act := activeIndices proof.active
  let numPreprocessed := (sys.preprocessedIndices.toList.filter Option.isSome).length
  sys.circuits.size != 0
    && proof.active.size == sys.circuits.size
    && !act.isEmpty
    && proof.logDegrees.size == act.length
    && sys.preprocessedCommit.isNone == (numPreprocessed == 0)
    && proof.preprocessedOpened.size == numPreprocessed
    && proof.stage1Opened.size == act.length
    && proof.stage2Opened.size == act.length
    && proof.quotientOpened.size == act.length
    && proof.intermediateAccumulators.size == act.length
    && (List.range sys.circuits.size).all (fun ci =>
      proof.active.getD ci false || (sys.preprocessedIndices.getD ci none).isNone
        || rowsOk (preprocessedRows sys proof ci) 1 (sys.circuits.getD ci default).preprocessedWidth)
    && act.zipIdx.all (fun (ci, pos) =>
      let c := sys.circuits.getD ci default
      let k := proof.logDegrees.getD pos 0
      decide (k ≤ sys.maxLogDegree)
        && decide (k + qlog c ≤ sys.maxLogDegree)
        && (c.preprocessedHeight == 0 || 2 ^ k == c.preprocessedHeight)
        && rowsOk (proof.stage1Opened.getD pos #[]) 2 c.mainWidth
        && rowsOk (proof.stage2Opened.getD pos #[]) 2 c.stage2Width
        && ((sys.preprocessedIndices.getD ci none).isNone
          || rowsOk (preprocessedRows sys proof ci) 2 c.preprocessedWidth)
        && rowsOk (proof.quotientOpened.getD pos #[]) 1 (c.quotientDegree * d))

/-- **The shape check without the quotient-domain bound**: `shapeOk` with
`k + log₂ quotientDegree ≤ maxLogDegree` replaced by `k ≤ maxLogDegree`. -/
def shapeOkWeak [FieldOps F] [FieldOps EF] [ExtensionOps F EF] (sys : System F D)
    (proof : Proof F EF D InputProof CommitProof) : Bool :=
  let d := ExtensionOps.degree (F := F) (EF := EF)
  let act := activeIndices proof.active
  let numPreprocessed := (sys.preprocessedIndices.toList.filter Option.isSome).length
  sys.circuits.size != 0
    && proof.active.size == sys.circuits.size
    && !act.isEmpty
    && proof.logDegrees.size == act.length
    && sys.preprocessedCommit.isNone == (numPreprocessed == 0)
    && proof.preprocessedOpened.size == numPreprocessed
    && proof.stage1Opened.size == act.length
    && proof.stage2Opened.size == act.length
    && proof.quotientOpened.size == act.length
    && proof.intermediateAccumulators.size == act.length
    && (List.range sys.circuits.size).all (fun ci =>
      proof.active.getD ci false || (sys.preprocessedIndices.getD ci none).isNone
        || rowsOk (preprocessedRows sys proof ci) 1 (sys.circuits.getD ci default).preprocessedWidth)
    && act.zipIdx.all (fun (ci, pos) =>
      let c := sys.circuits.getD ci default
      let k := proof.logDegrees.getD pos 0
      decide (k ≤ sys.maxLogDegree)
        && decide (k ≤ sys.maxLogDegree)
        && (c.preprocessedHeight == 0 || 2 ^ k == c.preprocessedHeight)
        && rowsOk (proof.stage1Opened.getD pos #[]) 2 c.mainWidth
        && rowsOk (proof.stage2Opened.getD pos #[]) 2 c.stage2Width
        && ((sys.preprocessedIndices.getD ci none).isNone
          || rowsOk (preprocessedRows sys proof ci) 2 c.preprocessedWidth)
        && rowsOk (proof.quotientOpened.getD pos #[]) 1 (c.quotientDegree * d))

variable [FieldOps F] [FieldOps EF] [ExtensionOps F EF]

/-- `shapeOk` is the shape check with the quotient-domain bound of `quotientLog`. -/
theorem shapeOk_eq_shapeOkWith (sys : System F D) (proof : Proof F EF D InputProof CommitProof) :
    shapeOk sys proof = shapeOkWith quotientLog sys proof :=
  rfl

/-- `shapeOkWeak` is the shape check with the quotient-domain bound of `fun _ => 0`. -/
theorem shapeOkWeak_eq_shapeOkWith (sys : System F D)
    (proof : Proof F EF D InputProof CommitProof) :
    shapeOkWeak sys proof = shapeOkWith (fun _ => 0) sys proof :=
  rfl

end Shape

section Verify

variable {σ F EF D : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Inhabited D]

/-- `shardOkPinned` with the shape check `shapeOkWith qlog`. -/
def shardOkPinnedWith [BEq D] (qlog : Circuit F → Nat) (multiArity : Bool) (inputMmcs : Mmcs F D)
    (friMmcs : Mmcs EF D) (chal : Challenger σ F EF D) (sys : System F D) (s : σ)
    (beta gamma z0 : EF) (shard : Nat) (header : ShardHeader F D) (pins : Array (Array EF))
    (proof : Proof F EF D inputMmcs.MultiProof friMmcs.MultiProof) : Bool :=
  shapeOkWith qlog sys proof
    && header.active == proof.active
    && header.stage1Commit == proof.stage1Commit
    && header.logDegrees == proof.logDegrees
    &&
      let acc := claimsAccumulator beta gamma header.claims
      acc.1 && checkAfterChallengesPinned multiArity inputMmcs friMmcs chal sys proof
        (chal.observe s (observeNat shard)) beta gamma acc.2 z0 pins

/-- `verifyBatchPinned` with the shape check `shapeOkWith qlog` in every shard. -/
def verifyBatchPinnedWith [BEq D] (qlog : Circuit F → Nat) (multiArity : Bool)
    (inputMmcs : Mmcs F D) (friMmcs : Mmcs EF D) (chal : Challenger σ F EF D) (init : σ)
    (sys : System F D) (pb : PinnedBatchProof F EF D inputMmcs.MultiProof friMmcs.MultiProof) :
    Bool :=
  let batch := pb.batch
  let headers := batch.preamble.headers
  headers.size != 0
    && headers.size == batch.proofs.size
    && pinsOk sys batch.preamble pb.pinned
    &&
      let z0 := chal.sampleExt (chal.observeAll init (batchFirstMessage sys batch.preamble))
      let lc := lookupChallenges chal (chal.observeAll z0.2 (pinnedMessage pb.pinned))
      let messages := messagesAccumulator lc.1 lc.2.1
        (batch.preamble.messages.toList.map fun m => (m.args, m.multiplicity))
      messages.1
        && (headers.toList.zip batch.proofs.toList).zipIdx.all (fun (hp, shard) =>
          shardOkPinnedWith qlog multiArity inputMmcs friMmcs chal sys lc.2.2 lc.1 lc.2.1 z0.1
            shard hp.1 (pb.pinned.getD shard #[]) hp.2)
        && batch.proofs.foldl (fun total proof => total + residual proof) messages.2 == 0

/-- **The pinned batch verifier without the quotient-domain bound**: `verifyBatchPinned` with
`shapeOkWeak` in place of `shapeOk`. -/
def verifyBatchPinnedWeak [BEq D] (multiArity : Bool) (inputMmcs : Mmcs F D)
    (friMmcs : Mmcs EF D) (chal : Challenger σ F EF D) (init : σ) (sys : System F D)
    (pb : PinnedBatchProof F EF D inputMmcs.MultiProof friMmcs.MultiProof) : Bool :=
  verifyBatchPinnedWith (fun _ => 0) multiArity inputMmcs friMmcs chal init sys pb

/-- `verifyBatchPinnedWeak` with binary folding. -/
def verifyBatchTensorPinnedWeak [BEq D] (inputMmcs : Mmcs F D) (friMmcs : Mmcs EF D)
    (chal : Challenger σ F EF D) (init : σ) (sys : System F D)
    (pb : PinnedBatchProof F EF D inputMmcs.MultiProof friMmcs.MultiProof) : Bool :=
  verifyBatchPinnedWeak false inputMmcs friMmcs chal init sys pb

/-- `verifyBatchPinnedWeak` with variable-arity folding. -/
def verifyBatchTensorMultiArityPinnedWeak [BEq D] (inputMmcs : Mmcs F D) (friMmcs : Mmcs EF D)
    (chal : Challenger σ F EF D) (init : σ) (sys : System F D)
    (pb : PinnedBatchProof F EF D inputMmcs.MultiProof friMmcs.MultiProof) : Bool :=
  verifyBatchPinnedWeak true inputMmcs friMmcs chal init sys pb

/-- `shardOkPinned` is `shardOkPinnedWith quotientLog`. -/
theorem shardOkPinned_eq_with [BEq D] (multiArity : Bool) (inputMmcs : Mmcs F D)
    (friMmcs : Mmcs EF D) (chal : Challenger σ F EF D) (sys : System F D) (s : σ)
    (beta gamma z0 : EF) (shard : Nat) (header : ShardHeader F D) (pins : Array (Array EF))
    (proof : Proof F EF D inputMmcs.MultiProof friMmcs.MultiProof) :
    shardOkPinned multiArity inputMmcs friMmcs chal sys s beta gamma z0 shard header pins proof =
      shardOkPinnedWith quotientLog multiArity inputMmcs friMmcs chal sys s beta gamma z0 shard
        header pins proof :=
  rfl

/-- `verifyBatchPinned` is `verifyBatchPinnedWith quotientLog`. -/
theorem verifyBatchPinned_eq_with [BEq D] (multiArity : Bool) (inputMmcs : Mmcs F D)
    (friMmcs : Mmcs EF D) (chal : Challenger σ F EF D) (init : σ) (sys : System F D)
    (pb : PinnedBatchProof F EF D inputMmcs.MultiProof friMmcs.MultiProof) :
    verifyBatchPinned multiArity inputMmcs friMmcs chal init sys pb =
      verifyBatchPinnedWith quotientLog multiArity inputMmcs friMmcs chal init sys pb :=
  rfl

end Verify

end Cryptix.CertiFRI.Stark

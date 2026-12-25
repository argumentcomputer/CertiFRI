import Cryptix.CertiFRI.Stark.PinnedWeak

/-!
# The unpinned verifiers without the quotient-domain bound

The verifiers of `Cryptix/CertiFRI/Stark/Verifier.lean` without stage-1 pinning, with the shape check
`shapeOkWith qlog` (`Cryptix/CertiFRI/Stark/PinnedWeak.lean`) in place of `shapeOk`; this file does not
change them. As for the pinned verifier, the quotient-domain bound `k + log₂ quotientDegree ≤
maxLogDegree` of `shapeOk` is a condition for the honest prover: the verifier reads every quotient
chunk at `ζ` only, opened on the coset of the trace, and never evaluates anything on the quotient
domain.

* `verifyTensorWith`, `verifyTensorMultiArityWith`: the single-proof verifiers `verifyTensor` and
  `verifyTensorMultiArity` with `shapeOkWith qlog`.
* `shardOkTensorWith`, `shardOkTensorMultiArityWith`, `verifyBatchTensorWith`,
  `verifyBatchTensorMultiArityWith`: the shard checks and the batch verifiers with
  `shapeOkWith qlog` in every shard.
* `verifyTensorWeak`, `verifyTensorMultiArityWeak`, `verifyBatchTensorWeak`,
  `verifyBatchTensorMultiArityWeak`: the same at `qlog = fun _ => 0`, the shape check
  `shapeOkWeak`.

At `qlog = quotientLog` each is the shipped verifier, by `rfl` (the theorems `…_eq_with`).
-/

namespace Cryptix.CertiFRI.Stark

open Cryptix.CertiFRI.Fri

variable {σ F EF D : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Inhabited D]

/-! ## One proof -/

/-- `verifyTensor` with the shape check `shapeOkWith qlog`. -/
def verifyTensorWith (qlog : Circuit F → Nat) (inputMmcs : Mmcs F D) (friMmcs : Mmcs EF D)
    (chal : Challenger σ F EF D) (init : σ) (sys : System F D) (claims : Array (Array F))
    (proof : Proof F EF D inputMmcs.MultiProof friMmcs.MultiProof) : Bool :=
  shapeOkWith qlog sys proof
    && residual proof == 0
    &&
      let lc := lookupChallenges chal (chal.observeAll init (firstMessage sys proof claims))
      let acc := claimsAccumulator lc.1 lc.2.1 claims
      acc.1 && checkAfterChallengesTensor inputMmcs friMmcs chal sys proof lc.2.2 lc.1 lc.2.1 acc.2

/-- `verifyTensorMultiArity` with the shape check `shapeOkWith qlog`. -/
def verifyTensorMultiArityWith (qlog : Circuit F → Nat) (inputMmcs : Mmcs F D)
    (friMmcs : Mmcs EF D) (chal : Challenger σ F EF D) (init : σ) (sys : System F D)
    (claims : Array (Array F)) (proof : Proof F EF D inputMmcs.MultiProof friMmcs.MultiProof) :
    Bool :=
  shapeOkWith qlog sys proof
    && residual proof == 0
    &&
      let lc := lookupChallenges chal (chal.observeAll init (firstMessage sys proof claims))
      let acc := claimsAccumulator lc.1 lc.2.1 claims
      acc.1 && checkAfterChallengesTensorMultiArity inputMmcs friMmcs chal sys proof
        lc.2.2 lc.1 lc.2.1 acc.2

/-- **The single-proof verifier without the quotient-domain bound**: `verifyTensor` with
`shapeOkWeak` in place of `shapeOk`. -/
def verifyTensorWeak (inputMmcs : Mmcs F D) (friMmcs : Mmcs EF D) (chal : Challenger σ F EF D)
    (init : σ) (sys : System F D) (claims : Array (Array F))
    (proof : Proof F EF D inputMmcs.MultiProof friMmcs.MultiProof) : Bool :=
  verifyTensorWith (fun _ => 0) inputMmcs friMmcs chal init sys claims proof

/-- **The multi-arity single-proof verifier without the quotient-domain bound**:
`verifyTensorMultiArity` with `shapeOkWeak` in place of `shapeOk`. -/
def verifyTensorMultiArityWeak (inputMmcs : Mmcs F D) (friMmcs : Mmcs EF D)
    (chal : Challenger σ F EF D) (init : σ) (sys : System F D) (claims : Array (Array F))
    (proof : Proof F EF D inputMmcs.MultiProof friMmcs.MultiProof) : Bool :=
  verifyTensorMultiArityWith (fun _ => 0) inputMmcs friMmcs chal init sys claims proof

/-! ## Batches -/

/-- `shardOkTensor` with the shape check `shapeOkWith qlog`. -/
def shardOkTensorWith [BEq D] (qlog : Circuit F → Nat) (inputMmcs : Mmcs F D)
    (friMmcs : Mmcs EF D) (chal : Challenger σ F EF D) (sys : System F D) (s : σ)
    (beta gamma : EF) (shard : Nat) (header : ShardHeader F D)
    (proof : Proof F EF D inputMmcs.MultiProof friMmcs.MultiProof) : Bool :=
  shapeOkWith qlog sys proof
    && header.active == proof.active
    && header.stage1Commit == proof.stage1Commit
    && header.logDegrees == proof.logDegrees
    &&
      let acc := claimsAccumulator beta gamma header.claims
      acc.1 && checkAfterChallengesTensor inputMmcs friMmcs chal sys proof
        (chal.observe s (observeNat shard)) beta gamma acc.2

/-- `shardOkTensorMultiArity` with the shape check `shapeOkWith qlog`. -/
def shardOkTensorMultiArityWith [BEq D] (qlog : Circuit F → Nat) (inputMmcs : Mmcs F D)
    (friMmcs : Mmcs EF D) (chal : Challenger σ F EF D) (sys : System F D) (s : σ)
    (beta gamma : EF) (shard : Nat) (header : ShardHeader F D)
    (proof : Proof F EF D inputMmcs.MultiProof friMmcs.MultiProof) : Bool :=
  shapeOkWith qlog sys proof
    && header.active == proof.active
    && header.stage1Commit == proof.stage1Commit
    && header.logDegrees == proof.logDegrees
    &&
      let acc := claimsAccumulator beta gamma header.claims
      acc.1 && checkAfterChallengesTensorMultiArity inputMmcs friMmcs chal sys proof
        (chal.observe s (observeNat shard)) beta gamma acc.2

/-- `verifyBatchTensor` with the shape check `shapeOkWith qlog` in every shard. -/
def verifyBatchTensorWith [BEq D] (qlog : Circuit F → Nat) (inputMmcs : Mmcs F D)
    (friMmcs : Mmcs EF D) (chal : Challenger σ F EF D) (init : σ) (sys : System F D)
    (batch : BatchProof F EF D inputMmcs.MultiProof friMmcs.MultiProof) : Bool :=
  let headers := batch.preamble.headers
  headers.size != 0
    && headers.size == batch.proofs.size
    &&
      let lc := lookupChallenges chal
        (chal.observeAll init (batchFirstMessage sys batch.preamble))
      let messages := messagesAccumulator lc.1 lc.2.1
        (batch.preamble.messages.toList.map fun m => (m.args, m.multiplicity))
      messages.1
        && (headers.toList.zip batch.proofs.toList).zipIdx.all (fun (hp, shard) =>
          shardOkTensorWith qlog inputMmcs friMmcs chal sys lc.2.2 lc.1 lc.2.1 shard hp.1 hp.2)
        && batch.proofs.foldl (fun total proof => total + residual proof) messages.2 == 0

/-- `verifyBatchTensorMultiArity` with the shape check `shapeOkWith qlog` in every shard. -/
def verifyBatchTensorMultiArityWith [BEq D] (qlog : Circuit F → Nat) (inputMmcs : Mmcs F D)
    (friMmcs : Mmcs EF D) (chal : Challenger σ F EF D) (init : σ) (sys : System F D)
    (batch : BatchProof F EF D inputMmcs.MultiProof friMmcs.MultiProof) : Bool :=
  let headers := batch.preamble.headers
  headers.size != 0
    && headers.size == batch.proofs.size
    &&
      let lc := lookupChallenges chal
        (chal.observeAll init (batchFirstMessage sys batch.preamble))
      let messages := messagesAccumulator lc.1 lc.2.1
        (batch.preamble.messages.toList.map fun m => (m.args, m.multiplicity))
      messages.1
        && (headers.toList.zip batch.proofs.toList).zipIdx.all (fun (hp, shard) =>
          shardOkTensorMultiArityWith qlog inputMmcs friMmcs chal sys lc.2.2 lc.1 lc.2.1 shard
            hp.1 hp.2)
        && batch.proofs.foldl (fun total proof => total + residual proof) messages.2 == 0

/-- **The batch verifier without the quotient-domain bound**: `verifyBatchTensor` with
`shapeOkWeak` in place of `shapeOk` in every shard. -/
def verifyBatchTensorWeak [BEq D] (inputMmcs : Mmcs F D) (friMmcs : Mmcs EF D)
    (chal : Challenger σ F EF D) (init : σ) (sys : System F D)
    (batch : BatchProof F EF D inputMmcs.MultiProof friMmcs.MultiProof) : Bool :=
  verifyBatchTensorWith (fun _ => 0) inputMmcs friMmcs chal init sys batch

/-- **The multi-arity batch verifier without the quotient-domain bound**:
`verifyBatchTensorMultiArity` with `shapeOkWeak` in place of `shapeOk` in every shard. -/
def verifyBatchTensorMultiArityWeak [BEq D] (inputMmcs : Mmcs F D) (friMmcs : Mmcs EF D)
    (chal : Challenger σ F EF D) (init : σ) (sys : System F D)
    (batch : BatchProof F EF D inputMmcs.MultiProof friMmcs.MultiProof) : Bool :=
  verifyBatchTensorMultiArityWith (fun _ => 0) inputMmcs friMmcs chal init sys batch

/-! ## The shipped verifiers are the instances at `quotientLog` -/

/-- `verifyTensor` is `verifyTensorWith quotientLog`. -/
theorem verifyTensor_eq_with (inputMmcs : Mmcs F D) (friMmcs : Mmcs EF D)
    (chal : Challenger σ F EF D) (init : σ) (sys : System F D) (claims : Array (Array F))
    (proof : Proof F EF D inputMmcs.MultiProof friMmcs.MultiProof) :
    verifyTensor inputMmcs friMmcs chal init sys claims proof =
      verifyTensorWith quotientLog inputMmcs friMmcs chal init sys claims proof :=
  rfl

/-- `verifyTensorMultiArity` is `verifyTensorMultiArityWith quotientLog`. -/
theorem verifyTensorMultiArity_eq_with (inputMmcs : Mmcs F D) (friMmcs : Mmcs EF D)
    (chal : Challenger σ F EF D) (init : σ) (sys : System F D) (claims : Array (Array F))
    (proof : Proof F EF D inputMmcs.MultiProof friMmcs.MultiProof) :
    verifyTensorMultiArity inputMmcs friMmcs chal init sys claims proof =
      verifyTensorMultiArityWith quotientLog inputMmcs friMmcs chal init sys claims proof :=
  rfl

/-- `shardOkTensor` is `shardOkTensorWith quotientLog`. -/
theorem shardOkTensor_eq_with [BEq D] (inputMmcs : Mmcs F D) (friMmcs : Mmcs EF D)
    (chal : Challenger σ F EF D) (sys : System F D) (s : σ) (beta gamma : EF) (shard : Nat)
    (header : ShardHeader F D) (proof : Proof F EF D inputMmcs.MultiProof friMmcs.MultiProof) :
    shardOkTensor inputMmcs friMmcs chal sys s beta gamma shard header proof =
      shardOkTensorWith quotientLog inputMmcs friMmcs chal sys s beta gamma shard header proof :=
  rfl

/-- `shardOkTensorMultiArity` is `shardOkTensorMultiArityWith quotientLog`. -/
theorem shardOkTensorMultiArity_eq_with [BEq D] (inputMmcs : Mmcs F D) (friMmcs : Mmcs EF D)
    (chal : Challenger σ F EF D) (sys : System F D) (s : σ) (beta gamma : EF) (shard : Nat)
    (header : ShardHeader F D) (proof : Proof F EF D inputMmcs.MultiProof friMmcs.MultiProof) :
    shardOkTensorMultiArity inputMmcs friMmcs chal sys s beta gamma shard header proof =
      shardOkTensorMultiArityWith quotientLog inputMmcs friMmcs chal sys s beta gamma shard header
        proof :=
  rfl

/-- `verifyBatchTensor` is `verifyBatchTensorWith quotientLog`. -/
theorem verifyBatchTensor_eq_with [BEq D] (inputMmcs : Mmcs F D) (friMmcs : Mmcs EF D)
    (chal : Challenger σ F EF D) (init : σ) (sys : System F D)
    (batch : BatchProof F EF D inputMmcs.MultiProof friMmcs.MultiProof) :
    verifyBatchTensor inputMmcs friMmcs chal init sys batch =
      verifyBatchTensorWith quotientLog inputMmcs friMmcs chal init sys batch :=
  rfl

/-- `verifyBatchTensorMultiArity` is `verifyBatchTensorMultiArityWith quotientLog`. -/
theorem verifyBatchTensorMultiArity_eq_with [BEq D] (inputMmcs : Mmcs F D) (friMmcs : Mmcs EF D)
    (chal : Challenger σ F EF D) (init : σ) (sys : System F D)
    (batch : BatchProof F EF D inputMmcs.MultiProof friMmcs.MultiProof) :
    verifyBatchTensorMultiArity inputMmcs friMmcs chal init sys batch =
      verifyBatchTensorMultiArityWith quotientLog inputMmcs friMmcs chal init sys batch :=
  rfl

end Cryptix.CertiFRI.Stark

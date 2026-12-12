import CertiFriProofs.P3.VerifyBytesComplete

/-!
# Axiom pins for completeness without pinning

Mechanically pins (`#guard_msgs` on `#print axioms`) the completeness chain of the verifier
without stage-1 pinning:

* the byte-level verifier accepts the encoded honest proof, under an oracle `G` and at keyed
  BLAKE3 (`verifyBytesOf_complete`, `verifyBytes_complete`), and except on the failure events,
  whose density over ideal challenges is bounded (`verifyBytesOf_complete_except`,
  `fractionLE_not_challengesGoodU`);
* the batch verifier accepts the honest batch proof, with binary or variable-arity folding
  (`verifyBatchTensorOf_complete`, `verifyBatchTensor_complete`,
  `verifyBatchTensorMultiArity_complete`, `verifyBatchTensorOf_honest`), shard by shard
  (`shardOkTensorOf_honest`), the opening check accepting the honest opening proof
  (`pcsCheck_honestU`);
* the pinned and the unpinned byte-level completeness theorems at a variable-arity profile
  (`verifyBytesOf_complete_compact400KBBalanced`,
  `verifyBytesPinnedOf_complete_compact400KBBalanced`).
-/

namespace CertiFri.Audit128.CompletenessUnpinned

/-- info: 'CertiFri.P3.Complete.verifyBytesOf_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.Complete.verifyBytesOf_complete

/-- info: 'CertiFri.P3.Complete.verifyBytes_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.Complete.verifyBytes_complete

/-- info: 'CertiFri.P3.Complete.verifyBytesOf_complete_except' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.Complete.verifyBytesOf_complete_except

/-- info: 'CertiFri.P3.Complete.verifyBytesOf_complete_compact400KBBalanced' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.Complete.verifyBytesOf_complete_compact400KBBalanced

/-- info: 'CertiFri.P3.Complete.verifyBytesPinnedOf_complete_compact400KBBalanced' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.Complete.verifyBytesPinnedOf_complete_compact400KBBalanced

/-- info: 'CertiFri.Exec.Stark.verifyBatchTensorOf_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.verifyBatchTensorOf_complete

/-- info: 'CertiFri.Exec.Stark.verifyBatchTensor_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.verifyBatchTensor_complete

/-- info: 'CertiFri.Exec.Stark.verifyBatchTensorMultiArity_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.verifyBatchTensorMultiArity_complete

/-- info: 'CertiFri.Exec.Stark.verifyBatchTensorOf_honest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.verifyBatchTensorOf_honest

/-- info: 'CertiFri.Exec.Stark.shardOkTensorOf_honest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.shardOkTensorOf_honest

/-- info: 'CertiFri.Exec.Stark.pcsCheck_honestU' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.pcsCheck_honestU

/-- info: 'CertiFri.Exec.Stark.fractionLE_not_challengesGoodU' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.fractionLE_not_challengesGoodU

end CertiFri.Audit128.CompletenessUnpinned

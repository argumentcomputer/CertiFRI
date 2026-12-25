import CryptixProofs.CertiFRI.P3.VerifyBytesComplete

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

namespace Cryptix.CertiFRI.Audit128.CompletenessUnpinned

/-- info: 'Cryptix.CertiFRI.P3.Complete.verifyBytesOf_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.Complete.verifyBytesOf_complete

/-- info: 'Cryptix.CertiFRI.P3.Complete.verifyBytes_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.Complete.verifyBytes_complete

/-- info: 'Cryptix.CertiFRI.P3.Complete.verifyBytesOf_complete_except' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.Complete.verifyBytesOf_complete_except

/-- info: 'Cryptix.CertiFRI.P3.Complete.verifyBytesOf_complete_compact400KBBalanced' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.Complete.verifyBytesOf_complete_compact400KBBalanced

/-- info: 'Cryptix.CertiFRI.P3.Complete.verifyBytesPinnedOf_complete_compact400KBBalanced' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.Complete.verifyBytesPinnedOf_complete_compact400KBBalanced

/-- info: 'Cryptix.CertiFRI.Exec.Stark.verifyBatchTensorOf_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.verifyBatchTensorOf_complete

/-- info: 'Cryptix.CertiFRI.Exec.Stark.verifyBatchTensor_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.verifyBatchTensor_complete

/--
info: 'Cryptix.CertiFRI.Exec.Stark.verifyBatchTensorMultiArity_complete' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.verifyBatchTensorMultiArity_complete

/-- info: 'Cryptix.CertiFRI.Exec.Stark.verifyBatchTensorOf_honest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.verifyBatchTensorOf_honest

/-- info: 'Cryptix.CertiFRI.Exec.Stark.shardOkTensorOf_honest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.shardOkTensorOf_honest

/-- info: 'Cryptix.CertiFRI.Exec.Stark.pcsCheck_honestU' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.pcsCheck_honestU

/-- info: 'Cryptix.CertiFRI.Exec.Stark.fractionLE_not_challengesGoodU' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.fractionLE_not_challengesGoodU

end Cryptix.CertiFRI.Audit128.CompletenessUnpinned

import CryptixProofs.CertiFRI.P3.VerifyBytesPinnedComplete

/-!
# Axiom pins for completeness

Mechanically pins (`#guard_msgs` on `#print axioms`) the completeness chain of the pinned
verifier:

* the pinned byte-level verifier accepts the encoded honest proof, under an oracle `G` and at
  keyed BLAKE3 (`verifyBytesPinnedOf_complete`, `verifyBytesPinned_complete`), and except on the
  failure events, whose density over ideal challenges is bounded
  (`verifyBytesPinnedOf_complete_except`, `fractionLE_not_challengesGood`);
* the pinned batch verifier accepts the honest batch proof (`verifyBatchPinned_complete`,
  `verifyBatchPinned_honest`), shard by shard (`shardOkPinned_honest`), with the honest
  polynomials (`honestShardPolys_honest`);
* the honest quotient (`compPoly_eq_vanishing_mul_honestQuotient`) and the honest LogUp trace
  (`honest_constraintVals_logup_eq_zero`, `honestNext_sub`);
* completeness of the tensor-batched opening proof, binary and variable-arity
  (`completeness_honestProverTensor_from`, `completeness_honestProverTensorMulti_from`, and the
  nested-claims forms), and of Plonky3's pruned Merkle proofs
  (`prunedMmcs_verifyMultiBatch_tree`);
* the batch-proof wire round trips (`decodeBatch_encodeBatch`,
  `decodeBatchPinned_encodeBatchPinned`).
-/

namespace Cryptix.CertiFRI.Audit128.Completeness

/-- info: 'Cryptix.CertiFRI.P3.Complete.verifyBytesPinnedOf_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.Complete.verifyBytesPinnedOf_complete

/-- info: 'Cryptix.CertiFRI.P3.Complete.verifyBytesPinned_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.Complete.verifyBytesPinned_complete

/--
info: 'Cryptix.CertiFRI.P3.Complete.verifyBytesPinnedOf_complete_except' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.Complete.verifyBytesPinnedOf_complete_except

/-- info: 'Cryptix.CertiFRI.P3.Complete.indepOver_fp3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.Complete.indepOver_fp3

/-- info: 'Cryptix.CertiFRI.Exec.Stark.verifyBatchPinned_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.verifyBatchPinned_complete

/-- info: 'Cryptix.CertiFRI.Exec.Stark.verifyBatchPinned_honest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.verifyBatchPinned_honest

/-- info: 'Cryptix.CertiFRI.Exec.Stark.shardOkPinned_honest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.shardOkPinned_honest

/-- info: 'Cryptix.CertiFRI.Exec.Stark.honestShardPolys_honest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.honestShardPolys_honest

/-- info: 'Cryptix.CertiFRI.Exec.Stark.fractionLE_not_challengesGood' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.fractionLE_not_challengesGood

/-- info: 'Cryptix.CertiFRI.Exec.Stark.lookupSum_eq_zero_of_balanced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.lookupSum_eq_zero_of_balanced

/-- info: 'Cryptix.CertiFRI.Exec.Stark.tensorPcsProver' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.tensorPcsProver

/-- info: 'Cryptix.CertiFRI.Exec.completeness_verifyClaimsFromTensor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.completeness_verifyClaimsFromTensor

/--
info: 'Cryptix.CertiFRI.Exec.completeness_verifyClaimsFromTensorMultiArity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.completeness_verifyClaimsFromTensorMultiArity

/-- info: 'Cryptix.CertiFRI.Exec.completeness_honestProverTensor_from' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.completeness_honestProverTensor_from

/--
info: 'Cryptix.CertiFRI.Exec.completeness_honestProverTensorMulti_from' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.completeness_honestProverTensorMulti_from

/-- info: 'Cryptix.CertiFRI.P3.prunedMmcs_verifyMultiBatch_tree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.prunedMmcs_verifyMultiBatch_tree

/-- info: 'Cryptix.CertiFRI.Exec.HonestMmcs.pruned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.HonestMmcs.pruned

/-- info: 'Cryptix.CertiFRI.Stark.Model.compPoly_eq_vanishing_mul_honestQuotient' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Stark.Model.compPoly_eq_vanishing_mul_honestQuotient

/--
info: 'Cryptix.CertiFRI.Stark.Model.honest_constraintVals_logup_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Stark.Model.honest_constraintVals_logup_eq_zero

/-- info: 'Cryptix.CertiFRI.Stark.Model.honestNext_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Stark.Model.honestNext_sub

/--
info: 'Cryptix.CertiFRI.Stark.Model.fractionLE_challengesBad_pointBad' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Stark.Model.fractionLE_challengesBad_pointBad

/--
info: 'Cryptix.CertiFRI.P3.Wire.decodeBatchPinned_encodeBatchPinned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.Wire.decodeBatchPinned_encodeBatchPinned

/-- info: 'Cryptix.CertiFRI.P3.Wire.decodeBatch_encodeBatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.Wire.decodeBatch_encodeBatch

end Cryptix.CertiFRI.Audit128.Completeness

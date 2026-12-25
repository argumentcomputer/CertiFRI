import CryptixProofs.CertiFRI.P3.UnpinnedMultiFast
import CryptixProofs.CertiFRI.P3.VerifyBytesUnpinnedMultiSound
import CryptixProofs.CertiFRI.P3.VerifyBytesUnpinnedMultiField

/-!
# Axiom pins for the unpinned variable-arity (Endpoint 1) byte-level chain

* One-shard soundness of `Profile.verifyBytes`, variable arity, at `compact400KBBalanced`,
  `ultraCompact400KBZk` (non-hiding) and `compact400KBFast`: for keys generated from fixed traces
  with integer balance (`P3/VerifyBytesUnpinnedMultiKeyed.lean`, `P3/UnpinnedMultiFast.lean`), and
  with balance in the field for generated keys and for keys without fixed traces
  (`P3/VerifyBytesUnpinnedMultiField.lean`), with the ideal-model theorems
  (`Exec/Stark/OneShardFixedMulti.lean`, `Exec/Stark/OneShardFieldMulti.lean`,
  `P3/GoldilocksExt3OneShardFixedMulti.lean`, `P3/GoldilocksExt3OneShardFieldMulti.lean`).
* Constraint soundness for any number of shards (`P3/VerifyBytesUnpinnedMultiSound.lean`,
  `Exec/Stark/SoundnessTensorMultiSq.lean`).
* The grammar, walk and transcript simulators (`P3/UnpinnedWalkMulti.lean`,
  `P3/ByteLinkUnpinnedFixedMulti.lean`).
-/

namespace Cryptix.CertiFRI.Audit128.UnpinnedMultiBytes

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1Balanced_keyed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1Balanced_keyed

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1UltraZk_keyed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1UltraZk_keyed

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1Fast_keyed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1Fast_keyed

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytesUnpinnedMulti_keyed_of_ideal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytesUnpinnedMulti_keyed_of_ideal

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_tensorFixedMulti_compact400KBBalanced_checked_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_tensorFixedMulti_compact400KBBalanced_checked_sq

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_tensorFixedMulti_ultraCompact400KBZk_checked_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_tensorFixedMulti_ultraCompact400KBZk_checked_sq

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_tensorFixedMulti_compact400KBFast_checked_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_tensorFixedMulti_compact400KBFast_checked_sq

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.rbrSound_pcsTensorMultiJoint_compact400KBFast_full' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.rbrSound_pcsTensorMultiJoint_compact400KBFast_full

/-- info: 'Cryptix.CertiFRI.Exec.Stark.soundness_tensorFixedMulti_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.soundness_tensorFixedMulti_sq

/-- info: 'Cryptix.CertiFRI.P3.ByteLinkUnpinnedFixed.fixedBatchTranscriptSimulationSqM' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.ByteLinkUnpinnedFixed.fixedBatchTranscriptSimulationSqM

/-- info: 'Cryptix.CertiFRI.P3.UnpinnedWalk.batchTranscriptSimulationM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.UnpinnedWalk.batchTranscriptSimulationM

/--
info: 'Cryptix.CertiFRI.P3.UnpinnedWalk.batchTranscriptSimulationSqM' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.UnpinnedWalk.batchTranscriptSimulationSqM

/-- info: 'Cryptix.CertiFRI.P3.UnpinnedWalk.unpinnedM_walk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.UnpinnedWalk.unpinnedM_walk

/-- info: 'Cryptix.CertiFRI.P3.UnpinnedWalk.unpinnedGrammarFamM_walk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.UnpinnedWalk.unpinnedGrammarFamM_walk

/-- info: 'Cryptix.CertiFRI.P3.UnpinnedWalk.roundOKUM_chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.UnpinnedWalk.roundOKUM_chain

/-- info: 'Cryptix.CertiFRI.P3.UnpinnedWalk.shardUM_joint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.UnpinnedWalk.shardUM_joint

/-- info: 'Cryptix.CertiFRI.P3.UnpinnedWalk.verifyBytes_soundness_ep1Balanced_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.UnpinnedWalk.verifyBytes_soundness_ep1Balanced_sq

/-- info: 'Cryptix.CertiFRI.P3.UnpinnedWalk.verifyBytes_soundness_ep1UltraZk_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.UnpinnedWalk.verifyBytes_soundness_ep1UltraZk_sq

/-- info: 'Cryptix.CertiFRI.P3.UnpinnedWalk.verifyBytes_soundness_multi_sq_of_ideal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.UnpinnedWalk.verifyBytes_soundness_multi_sq_of_ideal

/-- info: 'Cryptix.CertiFRI.Exec.Stark.soundness_verifyBatchTensorMultiArityPrunedSpongeJ_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.soundness_verifyBatchTensorMultiArityPrunedSpongeJ_sq

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1Balanced_keyed_field' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1Balanced_keyed_field

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1Balanced_keyed_plain_field' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1Balanced_keyed_plain_field

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1Balanced_noFixed_field' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1Balanced_noFixed_field

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1Balanced_noFixed_plain_field' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1Balanced_noFixed_plain_field

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1UltraZk_keyed_field' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1UltraZk_keyed_field

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1UltraZk_keyed_plain_field' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1UltraZk_keyed_plain_field

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1UltraZk_noFixed_field' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1UltraZk_noFixed_field

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1UltraZk_noFixed_plain_field' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1UltraZk_noFixed_plain_field

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1Fast_keyed_field' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1Fast_keyed_field

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1Fast_keyed_plain_field' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1Fast_keyed_plain_field

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1Fast_noFixed_field' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1Fast_noFixed_field

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1Fast_noFixed_plain_field' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1Fast_noFixed_plain_field

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_tensorFixedMultiField_compact400KBBalanced_checked_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_tensorFixedMultiField_compact400KBBalanced_checked_sq

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_verifyBatchTensorMultiArityPrunedSpongeJ1_compact400KBBalanced_checked_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_verifyBatchTensorMultiArityPrunedSpongeJ1_compact400KBBalanced_checked_sq

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_tensorFixedMultiField_ultraCompact400KBZk_checked_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_tensorFixedMultiField_ultraCompact400KBZk_checked_sq

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_verifyBatchTensorMultiArityPrunedSpongeJ1_ultraCompact400KBZk_checked_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_verifyBatchTensorMultiArityPrunedSpongeJ1_ultraCompact400KBZk_checked_sq

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_tensorFixedMultiField_compact400KBFast_checked_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_tensorFixedMultiField_compact400KBFast_checked_sq

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_verifyBatchTensorMultiArityPrunedSpongeJ1_compact400KBFast_checked_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_verifyBatchTensorMultiArityPrunedSpongeJ1_compact400KBFast_checked_sq

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytesUnpinnedMulti_keyed_field_of_ideal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytesUnpinnedMulti_keyed_field_of_ideal

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytesUnpinnedMulti_noFixed_field_of_ideal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytesUnpinnedMulti_noFixed_field_of_ideal

/--
info: 'Cryptix.CertiFRI.Exec.Stark.soundness_tensorFixedMultiField_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.soundness_tensorFixedMultiField_sq

/-- info: 'Cryptix.CertiFRI.Exec.Stark.soundness_verifyBatchTensorMultiArityPrunedSpongeJ1_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.soundness_verifyBatchTensorMultiArityPrunedSpongeJ1_sq

end Cryptix.CertiFRI.Audit128.UnpinnedMultiBytes

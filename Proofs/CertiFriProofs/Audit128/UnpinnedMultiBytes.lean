import CertiFriProofs.P3.UnpinnedMultiFast
import CertiFriProofs.P3.VerifyBytesUnpinnedMultiSound

/-!
# Axiom pins for the unpinned variable-arity (Endpoint 1) byte-level chain

* One-shard soundness of `Profile.verifyBytes` for keys generated from fixed traces, variable
  arity, at `compact400KBBalanced`, `ultraCompact400KBZk` (non-hiding) and `compact400KBFast`
  (`P3/VerifyBytesUnpinnedMultiKeyed.lean`, `P3/UnpinnedMultiFast.lean`), with the ideal-model
  theorems (`Exec/Stark/OneShardFixedMulti.lean`, `P3/GoldilocksExt3OneShardFixedMulti.lean`).
* Constraint soundness for any number of shards (`P3/VerifyBytesUnpinnedMultiSound.lean`,
  `Exec/Stark/SoundnessTensorMultiSq.lean`).
* The grammar, walk and transcript simulators (`P3/UnpinnedWalkMulti.lean`,
  `P3/ByteLinkUnpinnedFixedMulti.lean`).
-/

namespace CertiFri.Audit128.UnpinnedMultiBytes

/-- info: 'CertiFri.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1Balanced_keyed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1Balanced_keyed

/-- info: 'CertiFri.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1UltraZk_keyed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1UltraZk_keyed

/-- info: 'CertiFri.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1Fast_keyed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1Fast_keyed

/-- info: 'CertiFri.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytesUnpinnedMulti_keyed_of_ideal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytesUnpinnedMulti_keyed_of_ideal

/-- info: 'CertiFri.P3.GoldilocksExt3.soundness_tensorFixedMulti_compact400KBBalanced_checked_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.GoldilocksExt3.soundness_tensorFixedMulti_compact400KBBalanced_checked_sq

/-- info: 'CertiFri.P3.GoldilocksExt3.soundness_tensorFixedMulti_ultraCompact400KBZk_checked_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.GoldilocksExt3.soundness_tensorFixedMulti_ultraCompact400KBZk_checked_sq

/-- info: 'CertiFri.P3.GoldilocksExt3.soundness_tensorFixedMulti_compact400KBFast_checked_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.GoldilocksExt3.soundness_tensorFixedMulti_compact400KBFast_checked_sq

/-- info: 'CertiFri.P3.GoldilocksExt3.rbrSound_pcsTensorMultiJoint_compact400KBFast_full' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.GoldilocksExt3.rbrSound_pcsTensorMultiJoint_compact400KBFast_full

/-- info: 'CertiFri.Exec.Stark.soundness_tensorFixedMulti_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.soundness_tensorFixedMulti_sq

/-- info: 'CertiFri.P3.ByteLinkUnpinnedFixed.fixedBatchTranscriptSimulationSqM' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.ByteLinkUnpinnedFixed.fixedBatchTranscriptSimulationSqM

/-- info: 'CertiFri.P3.UnpinnedWalk.batchTranscriptSimulationM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.UnpinnedWalk.batchTranscriptSimulationM

/-- info: 'CertiFri.P3.UnpinnedWalk.batchTranscriptSimulationSqM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.UnpinnedWalk.batchTranscriptSimulationSqM

/-- info: 'CertiFri.P3.UnpinnedWalk.unpinnedM_walk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.UnpinnedWalk.unpinnedM_walk

/-- info: 'CertiFri.P3.UnpinnedWalk.unpinnedGrammarFamM_walk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.UnpinnedWalk.unpinnedGrammarFamM_walk

/-- info: 'CertiFri.P3.UnpinnedWalk.roundOKUM_chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.UnpinnedWalk.roundOKUM_chain

/-- info: 'CertiFri.P3.UnpinnedWalk.shardUM_joint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.UnpinnedWalk.shardUM_joint

/-- info: 'CertiFri.P3.UnpinnedWalk.verifyBytes_soundness_ep1Balanced_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.UnpinnedWalk.verifyBytes_soundness_ep1Balanced_sq

/-- info: 'CertiFri.P3.UnpinnedWalk.verifyBytes_soundness_ep1UltraZk_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.UnpinnedWalk.verifyBytes_soundness_ep1UltraZk_sq

/-- info: 'CertiFri.P3.UnpinnedWalk.verifyBytes_soundness_multi_sq_of_ideal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.UnpinnedWalk.verifyBytes_soundness_multi_sq_of_ideal

/-- info: 'CertiFri.Exec.Stark.soundness_verifyBatchTensorMultiArityPrunedSpongeJ_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.soundness_verifyBatchTensorMultiArityPrunedSpongeJ_sq

end CertiFri.Audit128.UnpinnedMultiBytes

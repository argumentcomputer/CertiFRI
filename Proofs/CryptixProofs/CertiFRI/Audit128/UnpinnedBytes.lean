import CryptixProofs.CertiFRI.P3.VerifyBytesUnpinnedNoFixed

/-!
# Axiom pins for the byte-level verifier without stage-1 pinning

* The byte-level batch check has a query-bounded computation whose accepting runs are accepted by
  the log-strict challenger (`P3/ByteFaithfulBatch.lean`).
* The walk: acceptance with the log-strict challenger gives acceptance with the ideal challenger
  (`P3/UnpinnedWalk.lean`, `P3/UnpinnedWalkFamily.lean`); the transcript simulators of the binary
  batch check, for a fixed key and for a generated key.
* Multi-shard constraint soundness of `Profile.verifyBytes`, round error per squeeze query
  (`P3/VerifyBytesUnpinnedSound.lean`).
* One-shard soundness of `Profile.verifyBytes`: for generated keys and keys without fixed traces,
  with integer balance, with balance in the field (no channel check), and plain forms; every key
  is covered (`Key.unpinned_cases`). For generated keys: constraints
  and integer lookup balance (`P3/VerifyBytesUnpinnedKeyed.lean`).
-/

namespace Cryptix.CertiFRI.Audit128.UnpinnedBytes

/-- info: 'Cryptix.CertiFRI.P3.ByteFaithful.exists_faithfulBatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.ByteFaithful.exists_faithfulBatch

/-- info: 'Cryptix.CertiFRI.P3.UnpinnedWalk.unpinned_walk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.UnpinnedWalk.unpinned_walk

/-- info: 'Cryptix.CertiFRI.P3.UnpinnedWalk.batchTranscriptSimulation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.UnpinnedWalk.batchTranscriptSimulation

/--
info: 'Cryptix.CertiFRI.P3.UnpinnedWalk.batchTranscriptSimulationSq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.UnpinnedWalk.batchTranscriptSimulationSq

/-- info: 'Cryptix.CertiFRI.P3.UnpinnedWalk.unpinnedGrammarFam_walk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.UnpinnedWalk.unpinnedGrammarFam_walk

/-- info: 'Cryptix.CertiFRI.Exec.Stark.soundness_verifyBatchTensorPrunedSpongeJ_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.soundness_verifyBatchTensorPrunedSpongeJ_sq

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_verifyBatchTensorPrunedSpongeJ_v6_569_checked_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_verifyBatchTensorPrunedSpongeJ_v6_569_checked_sq

/--
info: 'Cryptix.CertiFRI.P3.UnpinnedWalk.verifyBytes_soundness_v6_569_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.UnpinnedWalk.verifyBytes_soundness_v6_569_sq

/-- info: 'Cryptix.CertiFRI.P3.ByteLinkUnpinnedFixed.fixedBatchTranscriptSimulationSq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.ByteLinkUnpinnedFixed.fixedBatchTranscriptSimulationSq

/-- info: 'Cryptix.CertiFRI.Exec.Stark.soundness_tensorFixed_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.soundness_tensorFixed_sq

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_tensorFixed_v6_569_checked_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_tensorFixed_v6_569_checked_sq

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesUnpinnedKeyed.verifyBytes_oneShard_soundness_v6_569_keyed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesUnpinnedKeyed.verifyBytes_oneShard_soundness_v6_569_keyed


/-- info: 'Cryptix.CertiFRI.Exec.Stark.soundness_tensorFixedField_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.soundness_tensorFixedField_sq

/-- info: 'Cryptix.CertiFRI.Exec.Stark.soundness_verifyBatchTensorPrunedSpongeJ1_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.soundness_verifyBatchTensorPrunedSpongeJ1_sq

/-- info: 'Cryptix.CertiFRI.Exec.Stark.fieldWitness_oneShardTuple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.fieldWitness_oneShardTuple

/-- info: 'Cryptix.CertiFRI.Exec.Stark.OneShardStatementHoldsField.tableBalanceFp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.OneShardStatementHoldsField.tableBalanceFp

/-- info: 'Cryptix.CertiFRI.Exec.Stark.OneShardStatementHoldsField.intBalancedTrim' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.OneShardStatementHoldsField.intBalancedTrim

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_tensorFixedField_v6_569_checked_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_tensorFixedField_v6_569_checked_sq

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_verifyBatchTensorPrunedSpongeJ1_v6_569_checked_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_verifyBatchTensorPrunedSpongeJ1_v6_569_checked_sq

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesUnpinnedKeyed.verifyBytes_oneShard_soundness_v6_569_keyed_field' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesUnpinnedKeyed.verifyBytes_oneShard_soundness_v6_569_keyed_field

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesUnpinnedKeyed.verifyBytes_oneShard_soundness_v6_569_keyed_plain_field' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesUnpinnedKeyed.verifyBytes_oneShard_soundness_v6_569_keyed_plain_field

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesUnpinnedKeyed.verifyBytes_oneShard_soundness_v6_569_keyed_plain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesUnpinnedKeyed.verifyBytes_oneShard_soundness_v6_569_keyed_plain

/-- info: 'Cryptix.CertiFRI.P3.UnpinnedWalk.verifyBytes_oneShard_soundness_v6_569_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.UnpinnedWalk.verifyBytes_oneShard_soundness_v6_569_sq

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesUnpinnedNoFixed.verifyBytes_oneShard_soundness_v6_569_noFixed_field' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesUnpinnedNoFixed.verifyBytes_oneShard_soundness_v6_569_noFixed_field

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesUnpinnedNoFixed.verifyBytes_oneShard_soundness_v6_569_noFixed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesUnpinnedNoFixed.verifyBytes_oneShard_soundness_v6_569_noFixed

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesUnpinnedNoFixed.verifyBytes_oneShard_soundness_v6_569_noFixed_plain_field' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesUnpinnedNoFixed.verifyBytes_oneShard_soundness_v6_569_noFixed_plain_field

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesUnpinnedNoFixed.verifyBytes_oneShard_soundness_v6_569_noFixed_plain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesUnpinnedNoFixed.verifyBytes_oneShard_soundness_v6_569_noFixed_plain

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesUnpinnedNoFixed.Key.unpinned_cases' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesUnpinnedNoFixed.Key.unpinned_cases

end Cryptix.CertiFRI.Audit128.UnpinnedBytes

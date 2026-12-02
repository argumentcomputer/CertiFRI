import CertiFriProofs.P3.VerifyBytesUnpinnedKeyed

/-!
# Axiom pins for the byte-level verifier without stage-1 pinning

* The byte-level batch check has a query-bounded computation whose accepting runs are accepted by
  the log-strict challenger (`P3/ByteFaithfulBatch.lean`).
* The walk: acceptance with the log-strict challenger gives acceptance with the ideal challenger
  (`P3/UnpinnedWalk.lean`, `P3/UnpinnedWalkFamily.lean`); the transcript simulators of the binary
  batch check, for a fixed key and for a generated key.
* Multi-shard constraint soundness of `Profile.verifyBytes`, round error per squeeze query
  (`P3/VerifyBytesUnpinnedSound.lean`).
* One-shard soundness of `Profile.verifyBytes` for keys generated from fixed traces: constraints
  and integer lookup balance (`P3/VerifyBytesUnpinnedKeyed.lean`).
-/

namespace CertiFri.Audit128.UnpinnedBytes

/-- info: 'CertiFri.P3.ByteFaithful.exists_faithfulBatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.ByteFaithful.exists_faithfulBatch

/-- info: 'CertiFri.P3.UnpinnedWalk.unpinned_walk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.UnpinnedWalk.unpinned_walk

/-- info: 'CertiFri.P3.UnpinnedWalk.batchTranscriptSimulation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.UnpinnedWalk.batchTranscriptSimulation

/-- info: 'CertiFri.P3.UnpinnedWalk.batchTranscriptSimulationSq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.UnpinnedWalk.batchTranscriptSimulationSq

/-- info: 'CertiFri.P3.UnpinnedWalk.unpinnedGrammarFam_walk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.UnpinnedWalk.unpinnedGrammarFam_walk

/-- info: 'CertiFri.Exec.Stark.soundness_verifyBatchTensorPrunedSpongeJ_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.soundness_verifyBatchTensorPrunedSpongeJ_sq

/-- info: 'CertiFri.P3.GoldilocksExt3.soundness_verifyBatchTensorPrunedSpongeJ_v6_569_checked_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.GoldilocksExt3.soundness_verifyBatchTensorPrunedSpongeJ_v6_569_checked_sq

/-- info: 'CertiFri.P3.UnpinnedWalk.verifyBytes_soundness_v6_569_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.UnpinnedWalk.verifyBytes_soundness_v6_569_sq

/-- info: 'CertiFri.P3.ByteLinkUnpinnedFixed.fixedBatchTranscriptSimulationSq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.ByteLinkUnpinnedFixed.fixedBatchTranscriptSimulationSq

/-- info: 'CertiFri.Exec.Stark.soundness_tensorFixed_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.soundness_tensorFixed_sq

/-- info: 'CertiFri.P3.GoldilocksExt3.soundness_tensorFixed_v6_569_checked_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.GoldilocksExt3.soundness_tensorFixed_v6_569_checked_sq

/-- info: 'CertiFri.P3.VerifyBytesUnpinnedKeyed.verifyBytes_oneShard_soundness_v6_569_keyed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.VerifyBytesUnpinnedKeyed.verifyBytes_oneShard_soundness_v6_569_keyed

end CertiFri.Audit128.UnpinnedBytes

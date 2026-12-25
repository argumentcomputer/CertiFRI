import CryptixProofs.CertiFRI.Exec.Stark.ExtractPinned
import CryptixProofs.CertiFRI.P3.GoldilocksExt3PinnedExtract
import CryptixProofs.CertiFRI.P3.VerifyBytesPinnedExtractKeyed

/-!
# Axiom pins for straight-line extraction of the pinned verifier with a generated key

* Field-level knowledge soundness of the pinned batch verifier for a key generated from fixed
  traces, at the soundness bound: the extracted family witnesses the statement
  (`knowledge_pinnedFixed_sq`), and its stage-1 tuples are the only pinned members of their
  Johnson balls (`knowledge_pinnedFixed_unique_sq`); the instances over the cubic extension of
  Goldilocks at `v6` (`knowledge_pinnedFixed_v6_569_sq`, `knowledge_pinnedFixed_v6_569_unique_sq`).
* The deterministic core: the facts of an accepted batch in a good log
  (`pinnedBatchFacts_of_good`), a candidate for every pair (`exists_pinnedCand`), balance of every
  choice of candidates (`balanced_of_pinnedCand`), uniqueness of the pinned stage-1 tuples
  (`stageOneUnique_of_pinnedCand`), the selection (`pinnedSelect_spec`).
* The extractor reads the log only through its committed rows and the oracles that agree with it
  (`extractPinnedFixed_congr`); a witness gives the statement (`batchStatementHolds_iff`).
* Every candidate family is a witness in a good log (`knowledge_pinnedFixed_all_sq`,
  `knowledge_pinnedFixed_v6_569_all_sq`).
* The pieces of the byte-level lift: the transcript hybrid for events that read the byte-level log
  (`prob_byteExperiment_le_of_simulator_log`, `prob_byteExperiment_le_hybridLoss_log`,
  `Outcome.of_merge_keys`), the equality of the challenges (`pinned_walk_chals`,
  `byteChals_eq_pinnedChalsOf`), the commitments of an accepted batch are hash outputs
  (`commitOutputs_of_verifyBatchPinned`), the committed rows of the two logs
  (`spongeCommittedRow_merkleLogOf`, `spongeCommittedRow_append_of_present`), the deterministic
  core (`extractedValidBytes_of_goodValid`).
* Byte-level knowledge soundness at the bound of `verifyBytesPinned_soundness_v6_569_keyed_checked`
  (`verifyBytesPinned_knowledge_v6_569_keyed_checked`, and with the stage-1 tuples determined by
  the byte-level log, `verifyBytesPinned_knowledge_v6_569_keyed_checked_unique`).
-/

namespace Cryptix.CertiFRI.Audit128.Extract128

/-- info: 'Cryptix.CertiFRI.Exec.Stark.knowledge_pinnedFixed_unique_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.knowledge_pinnedFixed_unique_sq

/-- info: 'Cryptix.CertiFRI.Exec.Stark.knowledge_pinnedFixed_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.knowledge_pinnedFixed_sq

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.knowledge_pinnedFixed_v6_569_unique_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.knowledge_pinnedFixed_v6_569_unique_sq

/--
info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.knowledge_pinnedFixed_v6_569_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.knowledge_pinnedFixed_v6_569_sq

/-- info: 'Cryptix.CertiFRI.Exec.Stark.pinnedBatchFacts_of_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.pinnedBatchFacts_of_good

/-- info: 'Cryptix.CertiFRI.Exec.Stark.exists_pinnedCand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.exists_pinnedCand

/-- info: 'Cryptix.CertiFRI.Exec.Stark.balanced_of_pinnedCand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.balanced_of_pinnedCand

/-- info: 'Cryptix.CertiFRI.Exec.Stark.stageOneUnique_of_pinnedCand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.stageOneUnique_of_pinnedCand

/-- info: 'Cryptix.CertiFRI.Exec.Stark.pinnedSelect_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.pinnedSelect_spec

/-- info: 'Cryptix.CertiFRI.Exec.Stark.extractPinnedFixed_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.extractPinnedFixed_congr

/-- info: 'Cryptix.CertiFRI.Exec.Stark.batchStatementHolds_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.batchStatementHolds_iff

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedExtract.verifyBytesPinned_knowledge_v6_569_keyed_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedExtract.verifyBytesPinned_knowledge_v6_569_keyed_checked

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedExtract.not_statementWitness_of_not_batchStatementHolds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedExtract.not_statementWitness_of_not_batchStatementHolds

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedExtract.verifyBytesPinned_knowledge_v6_569_keyed_checked_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedExtract.verifyBytesPinned_knowledge_v6_569_keyed_checked_unique

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedExtract.extractedValidBytes_of_goodValid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedExtract.extractedValidBytes_of_goodValid

/-- info: 'Cryptix.CertiFRI.Exec.Stark.knowledge_pinnedFixed_all_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.knowledge_pinnedFixed_all_sq

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.knowledge_pinnedFixed_v6_569_all_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.knowledge_pinnedFixed_v6_569_all_sq

/-- info: 'Cryptix.CertiFRI.P3.ByteLinkHybrid.prob_byteExperiment_le_of_simulator_log' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.ByteLinkHybrid.prob_byteExperiment_le_of_simulator_log

/-- info: 'Cryptix.CertiFRI.P3.ByteLinkHybrid.prob_byteExperiment_le_hybridLoss_log' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.ByteLinkHybrid.prob_byteExperiment_le_hybridLoss_log

/--
info: 'Cryptix.CertiFRI.P3.PinnedWalkChals.byteChals_eq_pinnedChalsOf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.PinnedWalkChals.byteChals_eq_pinnedChalsOf

/-- info: 'Cryptix.CertiFRI.P3.PinnedWalkChals.pinned_walk_chals' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.PinnedWalkChals.pinned_walk_chals

/-- info: 'Cryptix.CertiFRI.P3.CommitOutputs.commitOutputs_of_verifyBatchPinned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.CommitOutputs.commitOutputs_of_verifyBatchPinned

/--
info: 'Cryptix.CertiFRI.P3.ExtractWords.spongeCommittedRow_merkleLogOf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.ExtractWords.spongeCommittedRow_merkleLogOf

/-- info: 'Cryptix.CertiFRI.P3.ExtractWords.spongeCommittedRow_append_of_present' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.ExtractWords.spongeCommittedRow_append_of_present

/-- info: 'Cryptix.CertiFRI.Oracle.OracleComp.Outcome.of_merge_keys' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Oracle.OracleComp.Outcome.of_merge_keys

end Cryptix.CertiFRI.Audit128.Extract128

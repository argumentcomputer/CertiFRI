import CertiFriProofs.Exec.Stark.ExtractPinned
import CertiFriProofs.P3.GoldilocksExt3PinnedExtract
import CertiFriProofs.P3.VerifyBytesPinnedExtract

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
* Byte-level knowledge soundness under the named residual `ByteExtractTransfer`
  (`verifyBytesPinned_knowledge_v6_569_keyed_checked`).
-/

namespace CertiFri.Audit128.Extract128

/-- info: 'CertiFri.Exec.Stark.knowledge_pinnedFixed_unique_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.knowledge_pinnedFixed_unique_sq

/-- info: 'CertiFri.Exec.Stark.knowledge_pinnedFixed_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.knowledge_pinnedFixed_sq

/-- info: 'CertiFri.P3.GoldilocksExt3.knowledge_pinnedFixed_v6_569_unique_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.GoldilocksExt3.knowledge_pinnedFixed_v6_569_unique_sq

/-- info: 'CertiFri.P3.GoldilocksExt3.knowledge_pinnedFixed_v6_569_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.GoldilocksExt3.knowledge_pinnedFixed_v6_569_sq

/-- info: 'CertiFri.Exec.Stark.pinnedBatchFacts_of_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.pinnedBatchFacts_of_good

/-- info: 'CertiFri.Exec.Stark.exists_pinnedCand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.exists_pinnedCand

/-- info: 'CertiFri.Exec.Stark.balanced_of_pinnedCand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.balanced_of_pinnedCand

/-- info: 'CertiFri.Exec.Stark.stageOneUnique_of_pinnedCand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.stageOneUnique_of_pinnedCand

/-- info: 'CertiFri.Exec.Stark.pinnedSelect_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.pinnedSelect_spec

/-- info: 'CertiFri.Exec.Stark.extractPinnedFixed_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.extractPinnedFixed_congr

/-- info: 'CertiFri.Exec.Stark.batchStatementHolds_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.batchStatementHolds_iff

/-- info: 'CertiFri.P3.VerifyBytesPinnedExtract.verifyBytesPinned_knowledge_v6_569_keyed_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.VerifyBytesPinnedExtract.verifyBytesPinned_knowledge_v6_569_keyed_checked

/-- info: 'CertiFri.P3.VerifyBytesPinnedExtract.not_statementWitness_of_not_batchStatementHolds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.VerifyBytesPinnedExtract.not_statementWitness_of_not_batchStatementHolds

end CertiFri.Audit128.Extract128

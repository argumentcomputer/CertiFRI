import CryptixProofs.CertiFRI.Exec.Stark.StatementPlain
import CryptixProofs.CertiFRI.Exec.Stark.LookupMeaning
import CryptixProofs.CertiFRI.P3.VerifyBytesPinnedKeyedPlain
import CryptixProofs.CertiFRI.P3.VerifyBytesPinnedNoFixed
import CryptixProofs.CertiFRI.P3.FixedKeygenEq
import CryptixProofs.CertiFRI.P3.VerifyBytesPinnedNoFixedPlain
import CryptixProofs.CertiFRI.P3.PinnedKeyCoverage

/-!
# Axiom pins for the restated keyed pinned statement

* For keys whose user constraints read only fixed and main columns and selectors
  (`Admissible.constraintsPlainOk`), the statement with every user constraint vanishing on every
  row, without lookup challenges or lookup trace (`BatchStatementHolds.plain`), and the keyed
  pinned soundness theorem with that conclusion (`verifyBytesPinned_soundness_v6_569_keyed_plain`).
* What integer lookup balance says per channel: exact counting on channels with no table
  receiver, membership in the rows of the tables otherwise (`lookupMeaning_batchItemsJT`,
  `BatchStatementHolds.lookupMeaning`, `BatchStatementHoldsPlain.lookupMeaning`), and the
  agreement of the executable receiver classification with the one of the weight analysis
  (`keyRecv_eq_lookupIsTable`).
* The executable commitment to fixed traces is the root of the model's key generation, for every
  oracle and for keyed BLAKE3 (`fixedRootWith_eq`, `fixedRoot_eq`, `run_keygenRoot`,
  `keyedExperiment_root_eq_fixedRoot`).
* The pinned byte-level soundness for keys without fixed traces, with the statement of the keyed
  theorem at the empty fixed traces (`verifyBytesPinned_soundness_v6_569_noFixed`), and with the
  plain statement (`verifyBytesPinned_soundness_v6_569_noFixed_plain`).
* Every key that passes the key checks and describes a pinned system either has no fixed trace or
  is the key generated with its own commitment root (`Key.pinned_cases`).
-/

namespace Cryptix.CertiFRI.Audit128.StatementReview

/-- info: 'Cryptix.CertiFRI.Exec.Stark.BatchStatementHolds.plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.BatchStatementHolds.plain

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedKeyed.verifyBytesPinned_soundness_v6_569_keyed_plain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedKeyed.verifyBytesPinned_soundness_v6_569_keyed_plain

/-- info: 'Cryptix.CertiFRI.Exec.Stark.lookupMeaning_batchItemsJT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.lookupMeaning_batchItemsJT

/--
info: 'Cryptix.CertiFRI.Exec.Stark.BatchStatementHolds.lookupMeaning' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.BatchStatementHolds.lookupMeaning

/--
info: 'Cryptix.CertiFRI.Exec.Stark.BatchStatementHoldsPlain.lookupMeaning' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.BatchStatementHoldsPlain.lookupMeaning

/-- info: 'Cryptix.CertiFRI.Exec.Stark.keyRecv_eq_lookupIsTable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.keyRecv_eq_lookupIsTable

/-- info: 'Cryptix.CertiFRI.P3.FixedKeygenEq.fixedRootWith_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.FixedKeygenEq.fixedRootWith_eq

/-- info: 'Cryptix.CertiFRI.P3.FixedKeygenEq.fixedRoot_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.FixedKeygenEq.fixedRoot_eq

/-- info: 'Cryptix.CertiFRI.P3.FixedKeygenEq.run_keygenRoot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.FixedKeygenEq.run_keygenRoot

/--
info: 'Cryptix.CertiFRI.P3.FixedKeygenEq.keyedExperiment_root_eq_fixedRoot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.FixedKeygenEq.keyedExperiment_root_eq_fixedRoot

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedNoFixed.verifyBytesPinned_soundness_v6_569_noFixed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedNoFixed.verifyBytesPinned_soundness_v6_569_noFixed

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedNoFixed.verifyBytesPinned_soundness_v6_569_noFixed_plain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedNoFixed.verifyBytesPinned_soundness_v6_569_noFixed_plain

/-- info: 'Cryptix.CertiFRI.P3.PinnedKeyCoverage.Key.pinned_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.PinnedKeyCoverage.Key.pinned_cases

end Cryptix.CertiFRI.Audit128.StatementReview

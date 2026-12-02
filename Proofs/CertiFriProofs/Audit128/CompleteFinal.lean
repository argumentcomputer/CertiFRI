import CertiFriProofs.P3.CompleteFinalProfiles
import CertiFriProofs.P3.CompleteFinalFast

/-!
# Axiom pins for the final completeness theorems

Mechanically pins (`#guard_msgs` on `#print axioms`) the end-to-end completeness theorems whose
hypotheses are the decoded key, runnable checks, the definition of a satisfying witness, the
commitment of the key to the fixed traces and `1 ≤ W ≤ p` (`P3/CompleteFinal.lean`), and their
instances at the production profiles (`P3/CompleteFinalProfiles.lean`,
`P3/CompleteFinalFast.lean`); and the oracle-free checks on the honest bytes they rest on
(`P3/HonestBytesChecks.lean`, `P3/HonestBytesWireBatch.lean`).
-/

namespace CertiFri.Audit128.CompleteFinal

/-- info: 'CertiFri.P3.CompleteFinal.verifyBytesPinned_complete_final' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.CompleteFinal.verifyBytesPinned_complete_final

/-- info: 'CertiFri.P3.CompleteFinal.verifyBytes_complete_final' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.CompleteFinal.verifyBytes_complete_final

/-- info: 'CertiFri.P3.CompleteFinal.verifyBytesPinned_complete_final_v6' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.CompleteFinal.verifyBytesPinned_complete_final_v6

/-- info: 'CertiFri.P3.CompleteFinal.verifyBytes_complete_final_oneShard' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.CompleteFinal.verifyBytes_complete_final_oneShard

/-- info: 'CertiFri.P3.CompleteFinal.verifyBytes_complete_final_ep1Balanced' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.CompleteFinal.verifyBytes_complete_final_ep1Balanced

/-- info: 'CertiFri.P3.CompleteFinal.verifyBytes_complete_final_ep1UltraZk' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.CompleteFinal.verifyBytes_complete_final_ep1UltraZk

/-- info: 'CertiFri.P3.CompleteFinal.verifyBytes_complete_final_ep1Fast' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.CompleteFinal.verifyBytes_complete_final_ep1Fast

/-- info: 'CertiFri.P3.HonestChecks.verifyBytesPinned_complete_end_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.HonestChecks.verifyBytesPinned_complete_end_checked

/-- info: 'CertiFri.P3.HonestChecks.verifyBytes_complete_end_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.HonestChecks.verifyBytes_complete_end_checked

/-- info: 'CertiFri.P3.HonestChecks.pinnedPreambleChecks_honest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.HonestChecks.pinnedPreambleChecks_honest

/-- info: 'CertiFri.P3.HonestChecks.preambleOk_honest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.HonestChecks.preambleOk_honest

/-- info: 'CertiFri.P3.HonestChecks.statementAdmitted_honest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.HonestChecks.statementAdmitted_honest

/-- info: 'CertiFri.P3.HonestChecks.statementAdmitted_honestU' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.HonestChecks.statementAdmitted_honestU

/-- info: 'CertiFri.P3.HonestChecks.claimsWireOk_honest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.HonestChecks.claimsWireOk_honest

/-- info: 'CertiFri.P3.HonestChecks.claimsWireOk_honestU' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.HonestChecks.claimsWireOk_honestU

/-- info: 'CertiFri.P3.HonestChecks.batchClaims_honestBytesBatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.HonestChecks.batchClaims_honestBytesBatch

/-- info: 'CertiFri.P3.HonestChecks.batchClaims_honestBytesBatchU' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.HonestChecks.batchClaims_honestBytesBatchU

/-- info: 'CertiFri.P3.HonestChecks.powWitnessesCanonical_honest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.HonestChecks.powWitnessesCanonical_honest

/-- info: 'CertiFri.P3.HonestChecks.powWitnessesCanonical_honestU' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.HonestChecks.powWitnessesCanonical_honestU

/-- info: 'CertiFri.P3.HonestChecks.grindList_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.HonestChecks.grindList_zero

/-- info: 'CertiFri.P3.HonestWire.wireOk_honestBytesBatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.HonestWire.wireOk_honestBytesBatch

/-- info: 'CertiFri.P3.HonestWire.wireOk_honestBytesBatchU' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.HonestWire.wireOk_honestBytesBatchU

end CertiFri.Audit128.CompleteFinal

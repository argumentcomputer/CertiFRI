import CryptixProofs.CertiFRI.P3.VerifyBytesPinnedCompleteChecked
import CryptixProofs.CertiFRI.P3.VerifyBytesCompleteChecked
import CryptixProofs.CertiFRI.P3.HonestRunBound
import CryptixProofs.CertiFRI.P3.PowSearch

/-!
# Axiom pins for completeness over checked keys and over the oracle

Mechanically pins (`#guard_msgs` on `#print axioms`):

* completeness for keys that pass `Key.check`, without a separate quotient-fit hypothesis, pinned
  and unpinned (`verifyBytesPinnedOf_complete_checked`, `verifyBytesPinned_complete_checked`,
  `verifyBytesPinnedOf_complete_bool`, `verifyBytesOf_complete_checked`);
* the honest run's challenges as an oracle computation over the transcript oracle
  (`run_honestRunC`, `run_honestRunUC`), the bound on transcript collisions (`badQFraction`),
  and the completeness theorems with their failure probability
  (`verifyBytesPinned_complete_prob`, `verifyBytes_complete_prob`);
* the proof-of-work search (`grindList_passes_of_searchM`, `prob_searchM_false_le`).
-/

namespace Cryptix.CertiFRI.Audit128.CompletenessProb

/--
info: 'Cryptix.CertiFRI.P3.Complete.verifyBytesPinnedOf_complete_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.Complete.verifyBytesPinnedOf_complete_checked

/--
info: 'Cryptix.CertiFRI.P3.Complete.verifyBytesPinned_complete_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.Complete.verifyBytesPinned_complete_checked

/--
info: 'Cryptix.CertiFRI.P3.Complete.verifyBytesPinnedOf_complete_bool' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.Complete.verifyBytesPinnedOf_complete_bool

/-- info: 'Cryptix.CertiFRI.P3.Complete.verifyBytesOf_complete_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.Complete.verifyBytesOf_complete_checked

/-- info: 'Cryptix.CertiFRI.P3.HonestRunC.run_honestRunC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.HonestRunC.run_honestRunC

/-- info: 'Cryptix.CertiFRI.P3.HonestRunC.run_honestRunUC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.HonestRunC.run_honestRunUC

/-- info: 'Cryptix.CertiFRI.P3.HonestRunBound.badQFraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.HonestRunBound.badQFraction

/--
info: 'Cryptix.CertiFRI.P3.HonestRunBound.verifyBytesPinned_complete_prob' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.HonestRunBound.verifyBytesPinned_complete_prob

/--
info: 'Cryptix.CertiFRI.P3.HonestRunBound.verifyBytes_complete_prob' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.HonestRunBound.verifyBytes_complete_prob

/-- info: 'Cryptix.CertiFRI.P3.PowSearch.grindList_passes_of_searchM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.PowSearch.grindList_passes_of_searchM

/-- info: 'Cryptix.CertiFRI.P3.PowSearch.prob_searchM_false_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.PowSearch.prob_searchM_false_le

end Cryptix.CertiFRI.Audit128.CompletenessProb

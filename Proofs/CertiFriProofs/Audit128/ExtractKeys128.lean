import CertiFriProofs.P3.VerifyBytesPinnedExtractBinField
import CertiFriProofs.P3.VerifyBytesPinnedExtractNoFixed

/-!
# Axiom pins: straight-line extraction with balance in the field for every pinned key

* Binary pinned verifier at `v6`, keys generated from fixed traces, with lookup balance in the
  field: field level (`knowledge_pinnedFixedField_v6_569_{all_sq,unique_sq,sq}`) and byte level
  (`verifyBytesPinned_knowledgeField_v6_569_keyed_checked{_unique,}`).
* Keys without fixed traces (`PinnedKeyCoverage.Key.pinned_cases`), binary and at the two `EP1`
  presets: generic field level (`knowledge_pinnedFieldNF_all_sq`), instances
  (`knowledge_pinnedFieldNF_{v6_569,compact400KBBalanced,ultraCompact400KBZk}_all_sq`), the
  generic byte-level statement (`verifyBytesPinnedKey_knowledgeField_of_ideal`), the plain
  transfer (`plain_of_extractedValid`) and the byte-level theorems
  (`verifyBytesPinned_knowledgeField_{v6_569,ep1Balanced,ep1UltraZk}_noFixed{_unique,,_plain}`).
-/

namespace CertiFri.Audit128.ExtractKeys128

/-- info: 'CertiFri.P3.GoldilocksExt3.knowledge_pinnedFixedField_v6_569_all_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.GoldilocksExt3.knowledge_pinnedFixedField_v6_569_all_sq

/-- info: 'CertiFri.P3.GoldilocksExt3.knowledge_pinnedFixedField_v6_569_unique_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.GoldilocksExt3.knowledge_pinnedFixedField_v6_569_unique_sq

/-- info: 'CertiFri.P3.GoldilocksExt3.knowledge_pinnedFixedField_v6_569_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.GoldilocksExt3.knowledge_pinnedFixedField_v6_569_sq

/-- info: 'CertiFri.P3.VerifyBytesPinnedExtractField.verifyBytesPinned_knowledgeField_v6_569_keyed_checked_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesPinnedExtractField.verifyBytesPinned_knowledgeField_v6_569_keyed_checked_unique

/-- info: 'CertiFri.P3.VerifyBytesPinnedExtractField.verifyBytesPinned_knowledgeField_v6_569_keyed_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesPinnedExtractField.verifyBytesPinned_knowledgeField_v6_569_keyed_checked

/-- info: 'CertiFri.Exec.Stark.knowledge_pinnedFieldNF_all_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.Exec.Stark.knowledge_pinnedFieldNF_all_sq

/-- info: 'CertiFri.P3.GoldilocksExt3.knowledge_pinnedFieldNF_v6_569_all_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.GoldilocksExt3.knowledge_pinnedFieldNF_v6_569_all_sq

/-- info: 'CertiFri.P3.GoldilocksExt3.knowledge_pinnedFieldNF_compact400KBBalanced_all_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.GoldilocksExt3.knowledge_pinnedFieldNF_compact400KBBalanced_all_sq

/-- info: 'CertiFri.P3.GoldilocksExt3.knowledge_pinnedFieldNF_ultraCompact400KBZk_all_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.GoldilocksExt3.knowledge_pinnedFieldNF_ultraCompact400KBZk_all_sq

/-- info: 'CertiFri.P3.VerifyBytesPinnedExtractNoFixed.verifyBytesPinnedKey_knowledgeField_of_ideal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesPinnedExtractNoFixed.verifyBytesPinnedKey_knowledgeField_of_ideal

/-- info: 'CertiFri.P3.VerifyBytesPinnedExtractNoFixed.plain_of_extractedValid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesPinnedExtractNoFixed.plain_of_extractedValid

/-- info: 'CertiFri.P3.VerifyBytesPinnedExtractNoFixed.verifyBytesPinned_knowledgeField_v6_569_noFixed_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesPinnedExtractNoFixed.verifyBytesPinned_knowledgeField_v6_569_noFixed_unique

/-- info: 'CertiFri.P3.VerifyBytesPinnedExtractNoFixed.verifyBytesPinned_knowledgeField_v6_569_noFixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesPinnedExtractNoFixed.verifyBytesPinned_knowledgeField_v6_569_noFixed

/-- info: 'CertiFri.P3.VerifyBytesPinnedExtractNoFixed.verifyBytesPinned_knowledgeField_v6_569_noFixed_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesPinnedExtractNoFixed.verifyBytesPinned_knowledgeField_v6_569_noFixed_plain

/-- info: 'CertiFri.P3.VerifyBytesPinnedExtractNoFixed.verifyBytesPinned_knowledgeField_ep1Balanced_noFixed_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesPinnedExtractNoFixed.verifyBytesPinned_knowledgeField_ep1Balanced_noFixed_unique

/-- info: 'CertiFri.P3.VerifyBytesPinnedExtractNoFixed.verifyBytesPinned_knowledgeField_ep1Balanced_noFixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesPinnedExtractNoFixed.verifyBytesPinned_knowledgeField_ep1Balanced_noFixed

/-- info: 'CertiFri.P3.VerifyBytesPinnedExtractNoFixed.verifyBytesPinned_knowledgeField_ep1Balanced_noFixed_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesPinnedExtractNoFixed.verifyBytesPinned_knowledgeField_ep1Balanced_noFixed_plain

/-- info: 'CertiFri.P3.VerifyBytesPinnedExtractNoFixed.verifyBytesPinned_knowledgeField_ep1UltraZk_noFixed_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesPinnedExtractNoFixed.verifyBytesPinned_knowledgeField_ep1UltraZk_noFixed_unique

/-- info: 'CertiFri.P3.VerifyBytesPinnedExtractNoFixed.verifyBytesPinned_knowledgeField_ep1UltraZk_noFixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesPinnedExtractNoFixed.verifyBytesPinned_knowledgeField_ep1UltraZk_noFixed

/-- info: 'CertiFri.P3.VerifyBytesPinnedExtractNoFixed.verifyBytesPinned_knowledgeField_ep1UltraZk_noFixed_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesPinnedExtractNoFixed.verifyBytesPinned_knowledgeField_ep1UltraZk_noFixed_plain

end CertiFri.Audit128.ExtractKeys128

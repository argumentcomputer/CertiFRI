import CryptixProofs.CertiFRI.P3.GoldilocksExt3PinnedExtractMulti
import CryptixProofs.CertiFRI.P3.VerifyBytesPinnedExtractMulti
import CryptixProofs.CertiFRI.P3.GoldilocksExt3PinnedExtractMultiField
import CryptixProofs.CertiFRI.P3.VerifyBytesPinnedExtractMultiField

/-!
# Axiom pins for straight-line extraction of the variable-arity pinned verifier (Endpoint 1)

* Field-level knowledge soundness of the variable-arity pinned batch verifier for a key generated
  from fixed traces, at the two `EP1` presets, at the soundness bound
  (`knowledge_pinnedFixed_compact400KBBalanced_{unique_sq,sq,all_sq}`,
  `knowledge_pinnedFixed_ultraCompact400KBZk_{unique_sq,sq,all_sq}`).
* Byte-level knowledge soundness of `Profile.verifyBytesPinned` at the two presets, at the bound of
  the byte-level soundness theorems, with their hypotheses
  (`verifyBytesPinned_knowledge_{ep1Balanced,ep1UltraZk}_keyed_checked{_unique,}`), and the generic
  statement from the field-level `GoodValid` bound
  (`verifyBytesPinnedMulti_knowledge_keyed_of_ideal`).
* The facts specific to variable arity: challenge agreement along the variable-arity walk
  (`pinned_walkM_chals`, `pinnedGrammarFamM_walk_chals`, `byteChals_eq_pinnedChalsOfM`), the
  opened commitments are hash outputs for either arity (`commitOutputs_of_verifyBatchPinned_any`),
  and the deterministic core (`extractedValidBytesM_of_goodValid_of_chals`,
  `extractedValidBytesM_of_goodValid`).
* The same with lookup balance in the field (`FieldWitness`), without the key check `balanceKeyOk`
  or the statement checks: generic (`knowledge_pinnedFixedField_{all_sq,unique_sq,sq}`), field
  level at the two presets
  (`knowledge_pinnedFixedField_{compact400KBBalanced,ultraCompact400KBZk}_*`) and byte level
  (`verifyBytesPinned_knowledgeField_{ep1Balanced,ep1UltraZk}_keyed_checked{_unique,}`,
  `verifyBytesPinnedMulti_knowledgeField_keyed_of_ideal`).
-/

namespace Cryptix.CertiFRI.Audit128.ExtractMulti128

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.knowledge_pinnedFixed_compact400KBBalanced_unique_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.knowledge_pinnedFixed_compact400KBBalanced_unique_sq

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.knowledge_pinnedFixed_compact400KBBalanced_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.knowledge_pinnedFixed_compact400KBBalanced_sq

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.knowledge_pinnedFixed_compact400KBBalanced_all_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.knowledge_pinnedFixed_compact400KBBalanced_all_sq

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.knowledge_pinnedFixed_ultraCompact400KBZk_unique_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.knowledge_pinnedFixed_ultraCompact400KBZk_unique_sq

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.knowledge_pinnedFixed_ultraCompact400KBZk_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.knowledge_pinnedFixed_ultraCompact400KBZk_sq

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.knowledge_pinnedFixed_ultraCompact400KBZk_all_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.knowledge_pinnedFixed_ultraCompact400KBZk_all_sq

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractMulti.verifyBytesPinned_knowledge_ep1Balanced_keyed_checked_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractMulti.verifyBytesPinned_knowledge_ep1Balanced_keyed_checked_unique

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractMulti.verifyBytesPinned_knowledge_ep1Balanced_keyed_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractMulti.verifyBytesPinned_knowledge_ep1Balanced_keyed_checked

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractMulti.verifyBytesPinned_knowledge_ep1UltraZk_keyed_checked_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractMulti.verifyBytesPinned_knowledge_ep1UltraZk_keyed_checked_unique

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractMulti.verifyBytesPinned_knowledge_ep1UltraZk_keyed_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractMulti.verifyBytesPinned_knowledge_ep1UltraZk_keyed_checked

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractMulti.verifyBytesPinnedMulti_knowledge_keyed_of_ideal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractMulti.verifyBytesPinnedMulti_knowledge_keyed_of_ideal

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractMulti.extractedValidBytesM_of_goodValid_of_chals' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractMulti.extractedValidBytesM_of_goodValid_of_chals

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractMulti.extractedValidBytesM_of_goodValid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractMulti.extractedValidBytesM_of_goodValid

/-- info: 'Cryptix.CertiFRI.P3.PinnedWalkMultiChals.pinned_walkM_chals' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.PinnedWalkMultiChals.pinned_walkM_chals

/-- info: 'Cryptix.CertiFRI.P3.PinnedWalkMultiChals.pinnedGrammarFamM_walk_chals' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.PinnedWalkMultiChals.pinnedGrammarFamM_walk_chals

/-- info: 'Cryptix.CertiFRI.P3.PinnedWalkMultiChals.byteChals_eq_pinnedChalsOfM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.PinnedWalkMultiChals.byteChals_eq_pinnedChalsOfM

/-- info: 'Cryptix.CertiFRI.P3.CommitOutputs.commitOutputs_of_verifyBatchPinned_any' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.CommitOutputs.commitOutputs_of_verifyBatchPinned_any

/-- info: 'Cryptix.CertiFRI.Exec.Stark.knowledge_pinnedFixedField_all_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.Exec.Stark.knowledge_pinnedFixedField_all_sq

/-- info: 'Cryptix.CertiFRI.Exec.Stark.knowledge_pinnedFixedField_unique_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.Exec.Stark.knowledge_pinnedFixedField_unique_sq

/-- info: 'Cryptix.CertiFRI.Exec.Stark.knowledge_pinnedFixedField_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.Exec.Stark.knowledge_pinnedFixedField_sq

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.knowledge_pinnedFixedField_compact400KBBalanced_all_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.knowledge_pinnedFixedField_compact400KBBalanced_all_sq

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.knowledge_pinnedFixedField_compact400KBBalanced_unique_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.knowledge_pinnedFixedField_compact400KBBalanced_unique_sq

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.knowledge_pinnedFixedField_compact400KBBalanced_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.knowledge_pinnedFixedField_compact400KBBalanced_sq

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.knowledge_pinnedFixedField_ultraCompact400KBZk_all_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.knowledge_pinnedFixedField_ultraCompact400KBZk_all_sq

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.knowledge_pinnedFixedField_ultraCompact400KBZk_unique_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.knowledge_pinnedFixedField_ultraCompact400KBZk_unique_sq

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.knowledge_pinnedFixedField_ultraCompact400KBZk_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.knowledge_pinnedFixedField_ultraCompact400KBZk_sq

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractMulti.verifyBytesPinnedMulti_knowledgeField_keyed_of_ideal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractMulti.verifyBytesPinnedMulti_knowledgeField_keyed_of_ideal

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractMulti.verifyBytesPinned_knowledgeField_ep1Balanced_keyed_checked_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractMulti.verifyBytesPinned_knowledgeField_ep1Balanced_keyed_checked_unique

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractMulti.verifyBytesPinned_knowledgeField_ep1Balanced_keyed_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractMulti.verifyBytesPinned_knowledgeField_ep1Balanced_keyed_checked

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractMulti.verifyBytesPinned_knowledgeField_ep1UltraZk_keyed_checked_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractMulti.verifyBytesPinned_knowledgeField_ep1UltraZk_keyed_checked_unique

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractMulti.verifyBytesPinned_knowledgeField_ep1UltraZk_keyed_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractMulti.verifyBytesPinned_knowledgeField_ep1UltraZk_keyed_checked

end Cryptix.CertiFRI.Audit128.ExtractMulti128

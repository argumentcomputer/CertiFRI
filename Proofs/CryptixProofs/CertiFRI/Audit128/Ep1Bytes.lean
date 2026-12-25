import CryptixProofs.CertiFRI.P3.VerifyBytesPinnedMultiKeyed

/-!
# Axiom pins for the variable-arity (Endpoint 1) pinned byte-level chain

* The byte-level soundness of the variable-arity pinned verifier for keys generated from fixed
  traces at the two `EP1` presets (`verifyBytesPinned_soundness_ep1Balanced_keyed_checked`,
  `verifyBytesPinned_soundness_ep1UltraZk_keyed_checked`), and the generic statement from the
  ideal-model bound (`verifyBytesPinnedMulti_keyed_of_ideal`).
* The field-level soundness of the variable-arity pinned batch verifier for keys generated from
  fixed traces at the two presets (`soundness_pinnedFixed_compact400KBBalanced_checked_sq`,
  `soundness_pinnedFixed_ultraCompact400KBZk_checked_sq`).
* The transcript simulator of the variable-arity pinned byte-level check, for a key fixed in
  advance (`pinnedTranscriptSimulationM`) and for generated keys
  (`pinnedFixedTranscriptSimulationSqM`), with the grammar facts the coupling reads
  (`pinnedGrammarM_props`, `pinnedGrammarFamM_props`) and the walks (`pinned_walkM`,
  `pinnedGrammarFamM_walk`, `verifyClaimsFromTensorMultiArity_joint`).
-/

namespace Cryptix.CertiFRI.Audit128.Ep1Bytes

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedMultiKeyed.verifyBytesPinned_soundness_ep1Balanced_keyed_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedMultiKeyed.verifyBytesPinned_soundness_ep1Balanced_keyed_checked

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedMultiKeyed.verifyBytesPinned_soundness_ep1UltraZk_keyed_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedMultiKeyed.verifyBytesPinned_soundness_ep1UltraZk_keyed_checked

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedMultiKeyed.verifyBytesPinnedMulti_keyed_of_ideal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedMultiKeyed.verifyBytesPinnedMulti_keyed_of_ideal

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_pinnedFixed_compact400KBBalanced_checked_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_pinnedFixed_compact400KBBalanced_checked_sq

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_pinnedFixed_ultraCompact400KBZk_checked_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_pinnedFixed_ultraCompact400KBZk_checked_sq

/-- info: 'Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.pinnedFixedTranscriptSimulationSqM' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.pinnedFixedTranscriptSimulationSqM

/--
info: 'Cryptix.CertiFRI.P3.PinnedWalkMulti.pinnedTranscriptSimulationM' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.PinnedWalkMulti.pinnedTranscriptSimulationM

/-- info: 'Cryptix.CertiFRI.P3.PinnedWalkMulti.pinned_walkM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.PinnedWalkMulti.pinned_walkM

/-- info: 'Cryptix.CertiFRI.P3.PinnedWalkMulti.pinnedGrammarFamM_walk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.PinnedWalkMulti.pinnedGrammarFamM_walk

/-- info: 'Cryptix.CertiFRI.P3.PinnedWalkMulti.pinnedGrammarM_props' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.PinnedWalkMulti.pinnedGrammarM_props

/-- info: 'Cryptix.CertiFRI.P3.PinnedWalkMulti.pinnedGrammarFamM_props' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.PinnedWalkMulti.pinnedGrammarFamM_props

/-- info: 'Cryptix.CertiFRI.P3.PinnedWalkMulti.verifyClaimsFromTensorMultiArity_joint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.PinnedWalkMulti.verifyClaimsFromTensorMultiArity_joint

end Cryptix.CertiFRI.Audit128.Ep1Bytes

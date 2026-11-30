import CertiFriProofs.Exec.Stark.JohnsonPinnedBatch

/-!
# Axiom audit of the pinned link and of the pinned batch verifier

Pins (via `#guard_msgs` on `#print axioms`) the axioms of the constraint rounds restricted to the
tuples that satisfy a condition fixed beforehand (`Exec/Stark/JohnsonBall.lean`), of the link
between the opening at the pinning point and the pinned values (`Exec/Stark/PinnedLink.lean`),
and of the round-event statement for the executable pinned batch verifier
(`Exec/Stark/JohnsonPinnedBatch.lean`): the standard axioms only.
-/

namespace CertiFri.Audit128

/-- info: 'CertiFri.Exec.Stark.fractionLE_alphaFailJW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.fractionLE_alphaFailJW

/-- info: 'CertiFri.Exec.Stark.fractionLE_zetaFailJW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.fractionLE_zetaFailJW

/-- info: 'CertiFri.Exec.Stark.okReads_pinOk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.okReads_pinOk

/-- info: 'CertiFri.Exec.Stark.forget_starkShapePinned' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.forget_starkShapePinned

/-- info: 'CertiFri.Exec.Stark.logMaxHeight_starkShapePinned' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.logMaxHeight_starkShapePinned

/-- info: 'CertiFri.Exec.Stark.claimShape_openingClaimsPinned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.claimShape_openingClaimsPinned

/-- info: 'CertiFri.Exec.Stark.widthsUniform_openingClaimsPinned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.widthsUniform_openingClaimsPinned

/-- info: 'CertiFri.Exec.Stark.point_of_mem_openingClaimsPinned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.point_of_mem_openingClaimsPinned

/-- info: 'CertiFri.Exec.Stark.pinningPointOk_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.pinningPointOk_model

/-- info: 'CertiFri.Exec.Stark.claimsFail_of_zetaFailJPinned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.claimsFail_of_zetaFailJPinned

/-- info: 'CertiFri.Exec.Stark.not_constraintFailJPinned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.not_constraintFailJPinned

/-- info: 'CertiFri.Exec.Stark.exists_balanced_of_pinnedChecks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.exists_balanced_of_pinnedChecks

/-- info: 'CertiFri.Exec.Stark.two_final_of_verifyClaims' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.two_final_of_verifyClaims

/-- info: 'CertiFri.Exec.Stark.exists_balanced_of_verifyBatchPinned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.exists_balanced_of_verifyBatchPinned

end CertiFri.Audit128

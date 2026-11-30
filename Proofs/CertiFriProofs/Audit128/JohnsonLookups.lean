import CertiFriProofs.Exec.Stark.LookupsGeneral
import CertiFriProofs.Exec.Stark.JohnsonLookups
import CertiFriProofs.P3.GoldilocksExt3JohnsonLookups
import CertiFriProofs.Exec.Stark.JohnsonLookupsSoundness
import CertiFriProofs.P3.Digest32Budget

/-!
# Axiom audit of the Johnson-regime lookup rounds

Pins (via `#guard_msgs` on `#print axioms`) the axioms of the lookup-sum
identity for arbitrary columns (`Exec/Stark/LookupsGeneral.lean`), of the
stage-1 ball, the two lookup rounds and the state functions with the lookup
rounds (`Exec/Stark/JohnsonLookups.lean`), and of their `GoldilocksExt3`
instances (`P3/GoldilocksExt3JohnsonLookups.lean`), and of the soundness
theorems with one witness for constraints and lookup balance
(`Exec/Stark/JohnsonLookupsSoundness.lean`) and their literal `N / 2 ^ 128`
corollaries for the 32-byte digest (`P3/Digest32Budget.lean`): the standard
axioms only.
-/

namespace CertiFri.Audit128

/-- info: 'CertiFri.Exec.Stark.lookupSum_of_not_circCFail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.lookupSum_of_not_circCFail

/-- info: 'CertiFri.Exec.Stark.lookupSum_of_forall_not_circCFail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.lookupSum_of_forall_not_circCFail

/--
info: 'CertiFri.Exec.Stark.lookupSum_of_not_constraintFail_shardCols' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.lookupSum_of_not_constraintFail_shardCols

/-- info: 'CertiFri.Exec.Stark.lookupSum_colsOfTuple_of_not_circCFail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.lookupSum_colsOfTuple_of_not_circCFail

/-- info: 'CertiFri.Exec.Stark.inBall1_projTuple1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.inBall1_projTuple1

/-- info: 'CertiFri.Exec.Stark.inBall1_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.inBall1_congr

/-- info: 'CertiFri.Exec.Stark.exists_ball1Finset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.exists_ball1Finset

/-- info: 'CertiFri.Exec.Stark.fractionLE_lookupBetaFailJ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.fractionLE_lookupBetaFailJ

/-- info: 'CertiFri.Exec.Stark.fractionLE_lookupGammaFailJ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.fractionLE_lookupGammaFailJ

/-- info: 'CertiFri.Exec.Stark.fractionLE_lookupBetaFailJ_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.fractionLE_lookupBetaFailJ_bounds

/-- info: 'CertiFri.Exec.Stark.fractionLE_lookupGammaFailJ_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.fractionLE_lookupGammaFailJ_bounds

/-- info: 'CertiFri.Exec.Stark.balanced_of_johnson' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.balanced_of_johnson

/-- info: 'CertiFri.Exec.Stark.fractionLE_lookupDoomedJ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.fractionLE_lookupDoomedJ

/-- info: 'CertiFri.Exec.Stark.fractionLE_sdoomedTensorJBL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.fractionLE_sdoomedTensorJBL

/-- info: 'CertiFri.Exec.Stark.fractionLE_sdoomedTensorMultiJBL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.fractionLE_sdoomedTensorMultiJBL

/-- info: 'CertiFri.Exec.Stark.prob_not_goodLogTensorSpongeJBL_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.prob_not_goodLogTensorSpongeJBL_le

/-- info: 'CertiFri.Exec.Stark.prob_not_goodLogTensorMultiSpongeJBL_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.prob_not_goodLogTensorMultiSpongeJBL_le

/-- info: 'CertiFri.P3.GoldilocksExt3.roundErrJB_le_128' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.GoldilocksExt3.roundErrJB_le_128

/--
info: 'CertiFri.P3.GoldilocksExt3.prob_not_goodLogTensorMultiSpongeJBL_compact400KBBalanced' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CertiFri.P3.GoldilocksExt3.prob_not_goodLogTensorMultiSpongeJBL_compact400KBBalanced

/--
info: 'CertiFri.P3.GoldilocksExt3.prob_not_goodLogTensorMultiSpongeJBL_ultraCompact400KBZk' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CertiFri.P3.GoldilocksExt3.prob_not_goodLogTensorMultiSpongeJBL_ultraCompact400KBZk

/-- info: 'CertiFri.Exec.Stark.lookupBetaFailJ_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.lookupBetaFailJ_congr

/-- info: 'CertiFri.Exec.Stark.lookupGammaFailJ_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.lookupGammaFailJ_congr

/--
info: 'CertiFri.Exec.Stark.verifyBatchTensorMultiArityPrunedSpongeJBL_good' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.verifyBatchTensorMultiArityPrunedSpongeJBL_good

/--
info: 'CertiFri.Exec.Stark.soundness_verifyBatchTensorMultiArityPrunedSpongeJBL' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.soundness_verifyBatchTensorMultiArityPrunedSpongeJBL

/-- info: 'CertiFri.Exec.Stark.verifyBatchTensorPrunedSpongeJBL_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.verifyBatchTensorPrunedSpongeJBL_good

/--
info: 'CertiFri.Exec.Stark.soundness_verifyBatchTensorPrunedSpongeJBL' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.soundness_verifyBatchTensorPrunedSpongeJBL

/--
info: 'CertiFri.P3.GoldilocksExt3.soundness_verifyBatchTensorMultiArityPrunedSpongeJBL_compact400KBBalanced' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CertiFri.P3.GoldilocksExt3.soundness_verifyBatchTensorMultiArityPrunedSpongeJBL_compact400KBBalanced

/--
info: 'CertiFri.P3.GoldilocksExt3.soundness_verifyBatchTensorMultiArityPrunedSpongeJBL_ultraCompact400KBZk' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CertiFri.P3.GoldilocksExt3.soundness_verifyBatchTensorMultiArityPrunedSpongeJBL_ultraCompact400KBZk

/-- info: 'CertiFri.Exec.Stark.not_lookupFailJ_of_shardTranscript' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.not_lookupFailJ_of_shardTranscript

/-- info: 'CertiFri.Exec.Stark.exists_balanced_of_batchChecks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.exists_balanced_of_batchChecks

/--
info: 'CertiFri.Exec.Stark.verifyBatchTensorMultiArityPrunedSpongeJ_good' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.verifyBatchTensorMultiArityPrunedSpongeJ_good

/-- info: 'CertiFri.Exec.Stark.verifyBatchTensorPrunedSpongeJ_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.verifyBatchTensorPrunedSpongeJ_good

/--
info: 'CertiFri.P3.GoldilocksExt3.soundness_verifyBatchTensorMultiArityPrunedSpongeJBL_compact400KBBalanced_digest32' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CertiFri.P3.GoldilocksExt3.soundness_verifyBatchTensorMultiArityPrunedSpongeJBL_compact400KBBalanced_digest32

/--
info: 'CertiFri.P3.GoldilocksExt3.soundness_verifyBatchTensorMultiArityPrunedSpongeJBL_ultraCompact400KBZk_digest32' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CertiFri.P3.GoldilocksExt3.soundness_verifyBatchTensorMultiArityPrunedSpongeJBL_ultraCompact400KBZk_digest32

end CertiFri.Audit128

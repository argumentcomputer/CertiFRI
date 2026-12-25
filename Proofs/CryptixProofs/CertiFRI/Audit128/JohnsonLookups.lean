import CryptixProofs.CertiFRI.Exec.Stark.LookupsGeneral
import CryptixProofs.CertiFRI.Exec.Stark.JohnsonLookups
import CryptixProofs.CertiFRI.P3.GoldilocksExt3JohnsonLookups
import CryptixProofs.CertiFRI.Exec.Stark.JohnsonLookupsSoundness
import CryptixProofs.CertiFRI.P3.Digest32Budget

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

namespace Cryptix.CertiFRI.Audit128

/-- info: 'Cryptix.CertiFRI.Exec.Stark.lookupSum_of_not_circCFail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.lookupSum_of_not_circCFail

/--
info: 'Cryptix.CertiFRI.Exec.Stark.lookupSum_of_forall_not_circCFail' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.lookupSum_of_forall_not_circCFail

/--
info: 'Cryptix.CertiFRI.Exec.Stark.lookupSum_of_not_constraintFail_shardCols' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.lookupSum_of_not_constraintFail_shardCols

/--
info: 'Cryptix.CertiFRI.Exec.Stark.lookupSum_colsOfTuple_of_not_circCFail' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.lookupSum_colsOfTuple_of_not_circCFail

/-- info: 'Cryptix.CertiFRI.Exec.Stark.inBall1_projTuple1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.inBall1_projTuple1

/-- info: 'Cryptix.CertiFRI.Exec.Stark.inBall1_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.inBall1_congr

/-- info: 'Cryptix.CertiFRI.Exec.Stark.exists_ball1Finset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.exists_ball1Finset

/-- info: 'Cryptix.CertiFRI.Exec.Stark.fractionLE_lookupBetaFailJ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.fractionLE_lookupBetaFailJ

/-- info: 'Cryptix.CertiFRI.Exec.Stark.fractionLE_lookupGammaFailJ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.fractionLE_lookupGammaFailJ

/--
info: 'Cryptix.CertiFRI.Exec.Stark.fractionLE_lookupBetaFailJ_bounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.fractionLE_lookupBetaFailJ_bounds

/--
info: 'Cryptix.CertiFRI.Exec.Stark.fractionLE_lookupGammaFailJ_bounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.fractionLE_lookupGammaFailJ_bounds

/-- info: 'Cryptix.CertiFRI.Exec.Stark.balanced_of_johnson' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.balanced_of_johnson

/-- info: 'Cryptix.CertiFRI.Exec.Stark.fractionLE_lookupDoomedJ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.fractionLE_lookupDoomedJ

/-- info: 'Cryptix.CertiFRI.Exec.Stark.fractionLE_sdoomedTensorJBL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.fractionLE_sdoomedTensorJBL

/--
info: 'Cryptix.CertiFRI.Exec.Stark.fractionLE_sdoomedTensorMultiJBL' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.fractionLE_sdoomedTensorMultiJBL

/--
info: 'Cryptix.CertiFRI.Exec.Stark.prob_not_goodLogTensorSpongeJBL_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.prob_not_goodLogTensorSpongeJBL_le

/--
info: 'Cryptix.CertiFRI.Exec.Stark.prob_not_goodLogTensorMultiSpongeJBL_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.prob_not_goodLogTensorMultiSpongeJBL_le

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.roundErrJB_le_128' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.roundErrJB_le_128

/--
info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.prob_not_goodLogTensorMultiSpongeJBL_compact400KBBalanced' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.prob_not_goodLogTensorMultiSpongeJBL_compact400KBBalanced

/--
info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.prob_not_goodLogTensorMultiSpongeJBL_ultraCompact400KBZk' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.prob_not_goodLogTensorMultiSpongeJBL_ultraCompact400KBZk

/-- info: 'Cryptix.CertiFRI.Exec.Stark.lookupBetaFailJ_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.lookupBetaFailJ_congr

/-- info: 'Cryptix.CertiFRI.Exec.Stark.lookupGammaFailJ_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.lookupGammaFailJ_congr

/--
info: 'Cryptix.CertiFRI.Exec.Stark.verifyBatchTensorMultiArityPrunedSpongeJBL_good' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.verifyBatchTensorMultiArityPrunedSpongeJBL_good

/--
info: 'Cryptix.CertiFRI.Exec.Stark.soundness_verifyBatchTensorMultiArityPrunedSpongeJBL' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.soundness_verifyBatchTensorMultiArityPrunedSpongeJBL

/--
info: 'Cryptix.CertiFRI.Exec.Stark.verifyBatchTensorPrunedSpongeJBL_good' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.verifyBatchTensorPrunedSpongeJBL_good

/--
info: 'Cryptix.CertiFRI.Exec.Stark.soundness_verifyBatchTensorPrunedSpongeJBL' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.soundness_verifyBatchTensorPrunedSpongeJBL

/--
info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_verifyBatchTensorMultiArityPrunedSpongeJBL_compact400KBBalanced' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_verifyBatchTensorMultiArityPrunedSpongeJBL_compact400KBBalanced

/--
info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_verifyBatchTensorMultiArityPrunedSpongeJBL_ultraCompact400KBZk' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_verifyBatchTensorMultiArityPrunedSpongeJBL_ultraCompact400KBZk

/--
info: 'Cryptix.CertiFRI.Exec.Stark.not_lookupFailJ_of_shardTranscript' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.not_lookupFailJ_of_shardTranscript

/-- info: 'Cryptix.CertiFRI.Exec.Stark.exists_balanced_of_batchChecks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.exists_balanced_of_batchChecks

/--
info: 'Cryptix.CertiFRI.Exec.Stark.verifyBatchTensorMultiArityPrunedSpongeJ_good' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.verifyBatchTensorMultiArityPrunedSpongeJ_good

/--
info: 'Cryptix.CertiFRI.Exec.Stark.verifyBatchTensorPrunedSpongeJ_good' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.verifyBatchTensorPrunedSpongeJ_good

/--
info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_verifyBatchTensorMultiArityPrunedSpongeJBL_compact400KBBalanced_digest32' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_verifyBatchTensorMultiArityPrunedSpongeJBL_compact400KBBalanced_digest32

/--
info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_verifyBatchTensorMultiArityPrunedSpongeJBL_ultraCompact400KBZk_digest32' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_verifyBatchTensorMultiArityPrunedSpongeJBL_ultraCompact400KBZk_digest32

end Cryptix.CertiFRI.Audit128

import CertiFriProofs.Exec.Stark.JohnsonPinnedBatch
import CertiFriProofs.P3.GoldilocksExt3JohnsonPinnedOneShard
import CertiFriP3.VerifyBytes
import CertiFriProofs.P3.VerifyBytesPinnedCovered

/-!
# Axiom audit of the pinned link and of the pinned batch verifier

Pins (via `#guard_msgs` on `#print axioms`) the axioms of the constraint rounds restricted to the
tuples that satisfy a condition fixed beforehand (`Exec/Stark/JohnsonBall.lean`), of the link
between the opening at the pinning point and the pinned values (`Exec/Stark/PinnedLink.lean`),
of the round-event statement for the executable pinned batch verifier
(`Exec/Stark/JohnsonPinnedBatch.lean`), of the state function and the sponge soundness of the
pinned batch verifier with binary and with variable-arity folding (`Exec/Stark/StatePinned.lean`,
`Exec/Stark/ShardGoodPinned.lean`, `Exec/Stark/StatePinnedMulti.lean`,
`Exec/Stark/SoundnessPinnedSponge.lean`, `Exec/Stark/SoundnessPinnedSpongeMulti.lean`,
`Exec/Stark/SoundnessPinnedBatch.lean`), of its `GoldilocksExt3` instances
(`P3/GoldilocksExt3JohnsonPinned.lean`, `P3/GoldilocksExt3JohnsonPinnedMulti.lean`), of
their corollaries for proofs of one shard (`P3/GoldilocksExt3JohnsonPinnedOneShard.lean`,
`CertiFriP3/VerifyBytes.lean`) and of the pinning checks (`Exec/Stark/AdmissibleSound.lean`): the
standard axioms only.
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

/-- info: 'CertiFri.Exec.Stark.forget_starkShapePinned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.forget_starkShapePinned

/-- info: 'CertiFri.Exec.Stark.logMaxHeight_starkShapePinned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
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

/-- info: 'CertiFri.Exec.Stark.two_final_of_verifyClaims' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.two_final_of_verifyClaims

/-- info: 'CertiFri.Exec.Stark.exists_balanced_of_verifyBatchPinned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.exists_balanced_of_verifyBatchPinned

/-- info: 'CertiFri.Exec.Stark.pinnedMessage_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.pinnedMessage_injective

/-- info: 'CertiFri.Exec.Stark.pinsOf_pinnedMessage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.pinsOf_pinnedMessage

/-- info: 'CertiFri.Exec.Stark.claimPoints_openingClaimsPinned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.claimPoints_openingClaimsPinned

/-- info: 'CertiFri.Exec.Stark.fractionLE_sdoomedPinShardL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.fractionLE_sdoomedPinShardL

/-- info: 'CertiFri.Exec.Stark.fractionLE_sdoomedPinnedL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.fractionLE_sdoomedPinnedL

/-- info: 'CertiFri.Exec.Stark.prob_not_goodLogPinnedSponge_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.prob_not_goodLogPinnedSponge_le

/-- info: 'CertiFri.Exec.Stark.good_of_sdoomedPinShardL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.good_of_sdoomedPinShardL

/-- info: 'CertiFri.Exec.Stark.verifyClaimsFromTensor_ufree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.verifyClaimsFromTensor_ufree

/-- info: 'CertiFri.Exec.Stark.run_of_verifyClaimsFromTensor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.run_of_verifyClaimsFromTensor

/-- info: 'CertiFri.Exec.Stark.pinnedChallenges_ufree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.pinnedChallenges_ufree

/-- info: 'CertiFri.Exec.Stark.mainChallenges_ufree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.mainChallenges_ufree

/-- info: 'CertiFri.Exec.Stark.shard_goodPinned_of_doomedL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.shard_goodPinned_of_doomedL

/-- info: 'CertiFri.Exec.Stark.unprune_checkPinned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.unprune_checkPinned

/-- info: 'CertiFri.Exec.Stark.pinnedDoomed_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.pinnedDoomed_congr

/-- info: 'CertiFri.Exec.Stark.pinnedMessage_ne_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.pinnedMessage_ne_nil

/-- info: 'CertiFri.Exec.Stark.verifyBatchPinnedPrunedSpongeJ_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.verifyBatchPinnedPrunedSpongeJ_good

/-- info: 'CertiFri.Exec.Stark.soundness_verifyBatchPinnedPrunedSpongeJ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.soundness_verifyBatchPinnedPrunedSpongeJ

/-- info: 'CertiFri.Stark.Admissible.pinningOk_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Stark.Admissible.pinningOk_sound

/-- info: 'CertiFri.Stark.Admissible.mainWidthOk_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Stark.Admissible.mainWidthOk_sound

/-- info: 'CertiFri.P3.GoldilocksExt3.roundErrP_le_128' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.GoldilocksExt3.roundErrP_le_128

/-- info: 'CertiFri.P3.GoldilocksExt3.rbrSound_pcsTensorP_v6_569' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.GoldilocksExt3.rbrSound_pcsTensorP_v6_569

/-- info: 'CertiFri.P3.GoldilocksExt3.soundness_verifyBatchPinnedPrunedSpongeJ_v6_569' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.GoldilocksExt3.soundness_verifyBatchPinnedPrunedSpongeJ_v6_569

/-- info: 'CertiFri.P3.GoldilocksExt3.soundness_verifyBatchPinnedPrunedSpongeJ_v6_569_digest32' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.GoldilocksExt3.soundness_verifyBatchPinnedPrunedSpongeJ_v6_569_digest32

/-- info: 'CertiFri.P3.GoldilocksExt3.soundness_verifyBatchPinnedPrunedSpongeJ_v6_569_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.GoldilocksExt3.soundness_verifyBatchPinnedPrunedSpongeJ_v6_569_checked

/-- info: 'CertiFri.P3.GoldilocksExt3.soundness_verifyBatchPinnedPrunedSpongeJ_v6_569_digest32_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.GoldilocksExt3.soundness_verifyBatchPinnedPrunedSpongeJ_v6_569_digest32_checked

/-! ## The state of the opening protocol as a parameter, and variable-arity folding -/

/-- info: 'CertiFri.Exec.Stark.pinPcsStep_bin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.pinPcsStep_bin

/-- info: 'CertiFri.Exec.Stark.claimsFail_firstMessageP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.claimsFail_firstMessageP

/-- info: 'CertiFri.Exec.Stark.pcsDoomed_of_sdoomedPinShardL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.pcsDoomed_of_sdoomedPinShardL

/-- info: 'CertiFri.Exec.Stark.pinPcsStep_multi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.pinPcsStep_multi

/-- info: 'CertiFri.Exec.Stark.starkShapePinned_flatten_ne_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.starkShapePinned_flatten_ne_nil

/-- info: 'CertiFri.Exec.Stark.good_of_sdoomedPinShardLM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.good_of_sdoomedPinShardLM

/-- info: 'CertiFri.Exec.Stark.verifyClaimsFromTensorMultiArity_ufree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.verifyClaimsFromTensorMultiArity_ufree

/-- info: 'CertiFri.Exec.Stark.run_of_verifyClaimsFromTensorMultiArity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.run_of_verifyClaimsFromTensorMultiArity

/-- info: 'CertiFri.Exec.Stark.accepts_pcsTPM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.accepts_pcsTPM

/-- info: 'CertiFri.Exec.Stark.shard_goodPinnedMulti_of_doomedL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.shard_goodPinnedMulti_of_doomedL

/-- info: 'CertiFri.Exec.Stark.pinPcsStep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.pinPcsStep

/-- info: 'CertiFri.Exec.Stark.queryBound_shardCompPinnedBinSponge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.queryBound_shardCompPinnedBinSponge

/-- info: 'CertiFri.Exec.Stark.shard_goodPinnedBinSponge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.shard_goodPinnedBinSponge

/-- info: 'CertiFri.Exec.Stark.queryBound_shardCompPinnedMultiSponge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.queryBound_shardCompPinnedMultiSponge

/-- info: 'CertiFri.Exec.Stark.unprune_checkPinnedMulti' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.unprune_checkPinnedMulti

/-- info: 'CertiFri.Exec.Stark.shard_goodPinnedMultiSponge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.shard_goodPinnedMultiSponge

/-- info: 'CertiFri.Exec.Stark.queryBound_shardCompPinnedSponge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.queryBound_shardCompPinnedSponge

/-- info: 'CertiFri.Exec.Stark.shard_goodPinnedSponge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.shard_goodPinnedSponge

/-- info: 'CertiFri.Exec.Stark.queryBound_batchExperimentPinnedSponge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.queryBound_batchExperimentPinnedSponge

/-- info: 'CertiFri.Exec.Stark.PinnedPcsRbr.hcap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.PinnedPcsRbr.hcap

/-- info: 'CertiFri.Exec.Stark.soundness_verifyBatchTensorPinnedPrunedSpongeJ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.soundness_verifyBatchTensorPinnedPrunedSpongeJ

/-- info: 'CertiFri.Exec.Stark.soundness_verifyBatchTensorMultiArityPinnedPrunedSpongeJ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.soundness_verifyBatchTensorMultiArityPinnedPrunedSpongeJ

/-- info: 'CertiFri.P3.GoldilocksExt3.rbrSound_pcsTensorPMulti_of_nonempty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.GoldilocksExt3.rbrSound_pcsTensorPMulti_of_nonempty

/-- info: 'CertiFri.P3.GoldilocksExt3.rbrSound_pcsTensorPMulti_compact400KBBalanced' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.GoldilocksExt3.rbrSound_pcsTensorPMulti_compact400KBBalanced

/-- info: 'CertiFri.P3.GoldilocksExt3.rbrSound_pcsTensorPMulti_ultraCompact400KBZk' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.GoldilocksExt3.rbrSound_pcsTensorPMulti_ultraCompact400KBZk

/-- info: 'CertiFri.P3.GoldilocksExt3.soundness_verifyBatchTensorMultiArityPinnedPrunedSpongeJ_compact400KBBalanced' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.GoldilocksExt3.soundness_verifyBatchTensorMultiArityPinnedPrunedSpongeJ_compact400KBBalanced

/-- info: 'CertiFri.P3.GoldilocksExt3.soundness_verifyBatchTensorMultiArityPinnedPrunedSpongeJ_ultraCompact400KBZk' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.GoldilocksExt3.soundness_verifyBatchTensorMultiArityPinnedPrunedSpongeJ_ultraCompact400KBZk

/-- info: 'CertiFri.P3.GoldilocksExt3.soundness_verifyBatchTensorMultiArityPinnedPrunedSpongeJ_compact400KBBalanced_digest32' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.GoldilocksExt3.soundness_verifyBatchTensorMultiArityPinnedPrunedSpongeJ_compact400KBBalanced_digest32

/-- info: 'CertiFri.P3.GoldilocksExt3.soundness_verifyBatchTensorMultiArityPinnedPrunedSpongeJ_ultraCompact400KBZk_digest32' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.GoldilocksExt3.soundness_verifyBatchTensorMultiArityPinnedPrunedSpongeJ_ultraCompact400KBZk_digest32

/-- info: 'CertiFri.P3.GoldilocksExt3.soundness_verifyBatchTensorMultiArityPinnedPrunedSpongeJ_compact400KBBalanced_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.GoldilocksExt3.soundness_verifyBatchTensorMultiArityPinnedPrunedSpongeJ_compact400KBBalanced_checked

/-- info: 'CertiFri.P3.GoldilocksExt3.soundness_verifyBatchTensorMultiArityPinnedPrunedSpongeJ_ultraCompact400KBZk_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.GoldilocksExt3.soundness_verifyBatchTensorMultiArityPinnedPrunedSpongeJ_ultraCompact400KBZk_checked

/-- info: 'CertiFri.P3.GoldilocksExt3.soundness_verifyBatchTensorMultiArityPinnedPrunedSpongeJ_compact400KBBalanced_digest32_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.GoldilocksExt3.soundness_verifyBatchTensorMultiArityPinnedPrunedSpongeJ_compact400KBBalanced_digest32_checked

/-- info: 'CertiFri.P3.GoldilocksExt3.soundness_verifyBatchTensorMultiArityPinnedPrunedSpongeJ_ultraCompact400KBZk_digest32_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.GoldilocksExt3.soundness_verifyBatchTensorMultiArityPinnedPrunedSpongeJ_ultraCompact400KBZk_digest32_checked

/-- info: 'CertiFri.P3.GoldilocksExt3.soundness_oneShardPinnedPrunedSpongeJ_v6_569_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.GoldilocksExt3.soundness_oneShardPinnedPrunedSpongeJ_v6_569_checked

/-- info: 'CertiFri.P3.GoldilocksExt3.soundness_oneShardPinnedPrunedSpongeJ_v6_569_digest32_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.GoldilocksExt3.soundness_oneShardPinnedPrunedSpongeJ_v6_569_digest32_checked

/-- info: 'CertiFri.P3.GoldilocksExt3.soundness_oneShardTensorMultiArityPinnedPrunedSpongeJ_compact400KBBalanced_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.GoldilocksExt3.soundness_oneShardTensorMultiArityPinnedPrunedSpongeJ_compact400KBBalanced_checked

/-- info: 'CertiFri.P3.GoldilocksExt3.soundness_oneShardTensorMultiArityPinnedPrunedSpongeJ_ultraCompact400KBZk_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.GoldilocksExt3.soundness_oneShardTensorMultiArityPinnedPrunedSpongeJ_ultraCompact400KBZk_checked

/-- info: 'CertiFri.P3.GoldilocksExt3.soundness_oneShardTensorMultiArityPinnedPrunedSpongeJ_compact400KBBalanced_digest32_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.GoldilocksExt3.soundness_oneShardTensorMultiArityPinnedPrunedSpongeJ_compact400KBBalanced_digest32_checked

/-- info: 'CertiFri.P3.GoldilocksExt3.soundness_oneShardTensorMultiArityPinnedPrunedSpongeJ_ultraCompact400KBZk_digest32_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.GoldilocksExt3.soundness_oneShardTensorMultiArityPinnedPrunedSpongeJ_ultraCompact400KBZk_digest32_checked

/-- info: 'CertiFri.Stark.Admissible.rowBudgetOk_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Stark.Admissible.rowBudgetOk_spec

/-- info: 'CertiFri.Stark.Admissible.rowBudgetOk_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Stark.Admissible.rowBudgetOk_sound

/-- info: 'CertiFri.Stark.Admissible.rowItemBound_eq' does not depend on any axioms -/
#guard_msgs in
#print axioms CertiFri.Stark.Admissible.rowItemBound_eq

/-- info: 'CertiFri.Stark.Admissible.pinningOk_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Stark.Admissible.pinningOk_spec

/-- info: 'CertiFri.Stark.Profile.verifyBytesPinned_oneShard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Stark.Profile.verifyBytesPinned_oneShard

/-- info: 'CertiFri.Stark.Profile.verifyBytesPinned_covered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Stark.Profile.verifyBytesPinned_covered

end CertiFri.Audit128

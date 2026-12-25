import CryptixProofs.CertiFRI.Exec.Stark.JohnsonPinnedBatch
import CryptixProofs.CertiFRI.P3.GoldilocksExt3JohnsonPinnedOneShard
import Cryptix.CertiFRI.P3.VerifyBytes
import CryptixProofs.CertiFRI.P3.VerifyBytesPinnedCovered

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
`Cryptix/CertiFRI/P3/VerifyBytes.lean`) and of the pinning checks (`Exec/Stark/AdmissibleSound.lean`): the
standard axioms only.
-/

namespace Cryptix.CertiFRI.Audit128

/-- info: 'Cryptix.CertiFRI.Exec.Stark.fractionLE_alphaFailJW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.fractionLE_alphaFailJW

/-- info: 'Cryptix.CertiFRI.Exec.Stark.fractionLE_zetaFailJW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.fractionLE_zetaFailJW

/-- info: 'Cryptix.CertiFRI.Exec.Stark.okReads_pinOk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.okReads_pinOk

/-- info: 'Cryptix.CertiFRI.Exec.Stark.forget_starkShapePinned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.forget_starkShapePinned

/-- info: 'Cryptix.CertiFRI.Exec.Stark.logMaxHeight_starkShapePinned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.logMaxHeight_starkShapePinned

/-- info: 'Cryptix.CertiFRI.Exec.Stark.claimShape_openingClaimsPinned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.claimShape_openingClaimsPinned

/--
info: 'Cryptix.CertiFRI.Exec.Stark.widthsUniform_openingClaimsPinned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.widthsUniform_openingClaimsPinned

/--
info: 'Cryptix.CertiFRI.Exec.Stark.point_of_mem_openingClaimsPinned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.point_of_mem_openingClaimsPinned

/-- info: 'Cryptix.CertiFRI.Exec.Stark.pinningPointOk_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.pinningPointOk_model

/-- info: 'Cryptix.CertiFRI.Exec.Stark.claimsFail_of_zetaFailJPinned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.claimsFail_of_zetaFailJPinned

/-- info: 'Cryptix.CertiFRI.Exec.Stark.not_constraintFailJPinned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.not_constraintFailJPinned

/-- info: 'Cryptix.CertiFRI.Exec.Stark.exists_balanced_of_pinnedChecks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.exists_balanced_of_pinnedChecks

/-- info: 'Cryptix.CertiFRI.Exec.Stark.two_final_of_verifyClaims' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.two_final_of_verifyClaims

/--
info: 'Cryptix.CertiFRI.Exec.Stark.exists_balanced_of_verifyBatchPinned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.exists_balanced_of_verifyBatchPinned

/-- info: 'Cryptix.CertiFRI.Exec.Stark.pinnedMessage_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.pinnedMessage_injective

/-- info: 'Cryptix.CertiFRI.Exec.Stark.pinsOf_pinnedMessage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.pinsOf_pinnedMessage

/-- info: 'Cryptix.CertiFRI.Exec.Stark.claimPoints_openingClaimsPinned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.claimPoints_openingClaimsPinned

/-- info: 'Cryptix.CertiFRI.Exec.Stark.fractionLE_sdoomedPinShardL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.fractionLE_sdoomedPinShardL

/-- info: 'Cryptix.CertiFRI.Exec.Stark.fractionLE_sdoomedPinnedL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.fractionLE_sdoomedPinnedL

/-- info: 'Cryptix.CertiFRI.Exec.Stark.prob_not_goodLogPinnedSponge_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.prob_not_goodLogPinnedSponge_le

/-- info: 'Cryptix.CertiFRI.Exec.Stark.good_of_sdoomedPinShardL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.good_of_sdoomedPinShardL

/-- info: 'Cryptix.CertiFRI.Exec.Stark.verifyClaimsFromTensor_ufree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.verifyClaimsFromTensor_ufree

/-- info: 'Cryptix.CertiFRI.Exec.Stark.run_of_verifyClaimsFromTensor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.run_of_verifyClaimsFromTensor

/-- info: 'Cryptix.CertiFRI.Exec.Stark.pinnedChallenges_ufree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.pinnedChallenges_ufree

/-- info: 'Cryptix.CertiFRI.Exec.Stark.mainChallenges_ufree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.mainChallenges_ufree

/-- info: 'Cryptix.CertiFRI.Exec.Stark.shard_goodPinned_of_doomedL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.shard_goodPinned_of_doomedL

/-- info: 'Cryptix.CertiFRI.Exec.Stark.unprune_checkPinned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.unprune_checkPinned

/-- info: 'Cryptix.CertiFRI.Exec.Stark.pinnedDoomed_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.pinnedDoomed_congr

/-- info: 'Cryptix.CertiFRI.Exec.Stark.pinnedMessage_ne_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.pinnedMessage_ne_nil

/--
info: 'Cryptix.CertiFRI.Exec.Stark.verifyBatchPinnedPrunedSpongeJ_good' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.verifyBatchPinnedPrunedSpongeJ_good

/-- info: 'Cryptix.CertiFRI.Exec.Stark.soundness_verifyBatchPinnedPrunedSpongeJ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.soundness_verifyBatchPinnedPrunedSpongeJ

/-- info: 'Cryptix.CertiFRI.Stark.Admissible.pinningOk_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Stark.Admissible.pinningOk_sound

/-- info: 'Cryptix.CertiFRI.Stark.Admissible.mainWidthOk_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Stark.Admissible.mainWidthOk_sound

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.roundErrP_le_128' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.roundErrP_le_128

/--
info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.rbrSound_pcsTensorP_v6_569' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.rbrSound_pcsTensorP_v6_569

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_verifyBatchPinnedPrunedSpongeJ_v6_569' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_verifyBatchPinnedPrunedSpongeJ_v6_569

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_verifyBatchPinnedPrunedSpongeJ_v6_569_digest32' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_verifyBatchPinnedPrunedSpongeJ_v6_569_digest32

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_verifyBatchPinnedPrunedSpongeJ_v6_569_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_verifyBatchPinnedPrunedSpongeJ_v6_569_checked

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_verifyBatchPinnedPrunedSpongeJ_v6_569_digest32_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_verifyBatchPinnedPrunedSpongeJ_v6_569_digest32_checked

/-! ## The state of the opening protocol as a parameter, and variable-arity folding -/

/-- info: 'Cryptix.CertiFRI.Exec.Stark.pinPcsStep_bin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.pinPcsStep_bin

/-- info: 'Cryptix.CertiFRI.Exec.Stark.claimsFail_firstMessageP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.claimsFail_firstMessageP

/-- info: 'Cryptix.CertiFRI.Exec.Stark.pcsDoomed_of_sdoomedPinShardL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.pcsDoomed_of_sdoomedPinShardL

/-- info: 'Cryptix.CertiFRI.Exec.Stark.pinPcsStep_multi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.pinPcsStep_multi

/-- info: 'Cryptix.CertiFRI.Exec.Stark.starkShapePinned_flatten_ne_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.starkShapePinned_flatten_ne_nil

/-- info: 'Cryptix.CertiFRI.Exec.Stark.good_of_sdoomedPinShardLM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.good_of_sdoomedPinShardLM

/--
info: 'Cryptix.CertiFRI.Exec.Stark.verifyClaimsFromTensorMultiArity_ufree' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.verifyClaimsFromTensorMultiArity_ufree

/--
info: 'Cryptix.CertiFRI.Exec.Stark.run_of_verifyClaimsFromTensorMultiArity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.run_of_verifyClaimsFromTensorMultiArity

/-- info: 'Cryptix.CertiFRI.Exec.Stark.accepts_pcsTPM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.accepts_pcsTPM

/--
info: 'Cryptix.CertiFRI.Exec.Stark.shard_goodPinnedMulti_of_doomedL' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.shard_goodPinnedMulti_of_doomedL

/-- info: 'Cryptix.CertiFRI.Exec.Stark.pinPcsStep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.pinPcsStep

/--
info: 'Cryptix.CertiFRI.Exec.Stark.queryBound_shardCompPinnedBinSponge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.queryBound_shardCompPinnedBinSponge

/-- info: 'Cryptix.CertiFRI.Exec.Stark.shard_goodPinnedBinSponge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.shard_goodPinnedBinSponge

/--
info: 'Cryptix.CertiFRI.Exec.Stark.queryBound_shardCompPinnedMultiSponge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.queryBound_shardCompPinnedMultiSponge

/-- info: 'Cryptix.CertiFRI.Exec.Stark.unprune_checkPinnedMulti' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.unprune_checkPinnedMulti

/-- info: 'Cryptix.CertiFRI.Exec.Stark.shard_goodPinnedMultiSponge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.shard_goodPinnedMultiSponge

/--
info: 'Cryptix.CertiFRI.Exec.Stark.queryBound_shardCompPinnedSponge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.queryBound_shardCompPinnedSponge

/-- info: 'Cryptix.CertiFRI.Exec.Stark.shard_goodPinnedSponge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.shard_goodPinnedSponge

/--
info: 'Cryptix.CertiFRI.Exec.Stark.queryBound_batchExperimentPinnedSponge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.queryBound_batchExperimentPinnedSponge

/-- info: 'Cryptix.CertiFRI.Exec.Stark.PinnedPcsRbr.hcap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.PinnedPcsRbr.hcap

/-- info: 'Cryptix.CertiFRI.Exec.Stark.soundness_verifyBatchTensorPinnedPrunedSpongeJ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.soundness_verifyBatchTensorPinnedPrunedSpongeJ

/-- info: 'Cryptix.CertiFRI.Exec.Stark.soundness_verifyBatchTensorMultiArityPinnedPrunedSpongeJ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.soundness_verifyBatchTensorMultiArityPinnedPrunedSpongeJ

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.rbrSound_pcsTensorPMulti_of_nonempty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.rbrSound_pcsTensorPMulti_of_nonempty

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.rbrSound_pcsTensorPMulti_compact400KBBalanced' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.rbrSound_pcsTensorPMulti_compact400KBBalanced

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.rbrSound_pcsTensorPMulti_ultraCompact400KBZk' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.rbrSound_pcsTensorPMulti_ultraCompact400KBZk

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_verifyBatchTensorMultiArityPinnedPrunedSpongeJ_compact400KBBalanced' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_verifyBatchTensorMultiArityPinnedPrunedSpongeJ_compact400KBBalanced

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_verifyBatchTensorMultiArityPinnedPrunedSpongeJ_ultraCompact400KBZk' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_verifyBatchTensorMultiArityPinnedPrunedSpongeJ_ultraCompact400KBZk

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_verifyBatchTensorMultiArityPinnedPrunedSpongeJ_compact400KBBalanced_digest32' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_verifyBatchTensorMultiArityPinnedPrunedSpongeJ_compact400KBBalanced_digest32

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_verifyBatchTensorMultiArityPinnedPrunedSpongeJ_ultraCompact400KBZk_digest32' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_verifyBatchTensorMultiArityPinnedPrunedSpongeJ_ultraCompact400KBZk_digest32

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_verifyBatchTensorMultiArityPinnedPrunedSpongeJ_compact400KBBalanced_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_verifyBatchTensorMultiArityPinnedPrunedSpongeJ_compact400KBBalanced_checked

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_verifyBatchTensorMultiArityPinnedPrunedSpongeJ_ultraCompact400KBZk_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_verifyBatchTensorMultiArityPinnedPrunedSpongeJ_ultraCompact400KBZk_checked

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_verifyBatchTensorMultiArityPinnedPrunedSpongeJ_compact400KBBalanced_digest32_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_verifyBatchTensorMultiArityPinnedPrunedSpongeJ_compact400KBBalanced_digest32_checked

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_verifyBatchTensorMultiArityPinnedPrunedSpongeJ_ultraCompact400KBZk_digest32_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_verifyBatchTensorMultiArityPinnedPrunedSpongeJ_ultraCompact400KBZk_digest32_checked

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_oneShardPinnedPrunedSpongeJ_v6_569_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_oneShardPinnedPrunedSpongeJ_v6_569_checked

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_oneShardPinnedPrunedSpongeJ_v6_569_digest32_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_oneShardPinnedPrunedSpongeJ_v6_569_digest32_checked

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_oneShardTensorMultiArityPinnedPrunedSpongeJ_compact400KBBalanced_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_oneShardTensorMultiArityPinnedPrunedSpongeJ_compact400KBBalanced_checked

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_oneShardTensorMultiArityPinnedPrunedSpongeJ_ultraCompact400KBZk_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_oneShardTensorMultiArityPinnedPrunedSpongeJ_ultraCompact400KBZk_checked

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_oneShardTensorMultiArityPinnedPrunedSpongeJ_compact400KBBalanced_digest32_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_oneShardTensorMultiArityPinnedPrunedSpongeJ_compact400KBBalanced_digest32_checked

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_oneShardTensorMultiArityPinnedPrunedSpongeJ_ultraCompact400KBZk_digest32_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_oneShardTensorMultiArityPinnedPrunedSpongeJ_ultraCompact400KBZk_digest32_checked

/-- info: 'Cryptix.CertiFRI.Stark.Admissible.rowBudgetOk_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Stark.Admissible.rowBudgetOk_spec

/-- info: 'Cryptix.CertiFRI.Stark.Admissible.rowBudgetOk_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Stark.Admissible.rowBudgetOk_sound

/-- info: 'Cryptix.CertiFRI.Stark.Admissible.rowItemBound_eq' does not depend on any axioms -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Stark.Admissible.rowItemBound_eq

/-- info: 'Cryptix.CertiFRI.Stark.Admissible.pinningOk_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Stark.Admissible.pinningOk_spec

/-- info: 'Cryptix.CertiFRI.Stark.Profile.verifyBytesPinned_oneShard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Stark.Profile.verifyBytesPinned_oneShard

/-- info: 'Cryptix.CertiFRI.Stark.Profile.verifyBytesPinned_covered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Stark.Profile.verifyBytesPinned_covered

end Cryptix.CertiFRI.Audit128

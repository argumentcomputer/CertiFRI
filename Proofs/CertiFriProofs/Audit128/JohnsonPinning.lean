import CertiFriProofs.Exec.Stark.JohnsonPinning
import CertiFriProofs.Exec.Stark.JohnsonLookupsBatch

/-!
# Axiom audit of the pinning lemma and of the lookup rounds over selections

Pins (via `#guard_msgs` on `#print axioms`) the axioms of the pinning lemma
for a set of tuples and for the stage-1 balls of a batch, of the pinned and
the unpinned lookup rounds over selections of one stage-1 tuple per pair
(shard, circuit), and of the joint-witness theorems across circuits and shards
(`Exec/Stark/JohnsonPinning.lean`), and of the soundness theorems of the batch
verifiers with the lookup rounds over selections
(`Exec/Stark/JohnsonLookupsBatch.lean`): the standard axioms only.
-/

namespace CertiFri.Audit128

/-- info: 'CertiFri.Exec.Stark.fractionLE_agreeAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.fractionLE_agreeAt

/-- info: 'CertiFri.Exec.Stark.fractionLE_pinFails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.fractionLE_pinFails

/-- info: 'CertiFri.Exec.Stark.eq_of_not_pinFails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.eq_of_not_pinFails

/-- info: 'CertiFri.Exec.Stark.card_pinned_le_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.card_pinned_le_one

/-- info: 'CertiFri.Exec.Stark.fractionLE_pinFail1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.fractionLE_pinFail1

/-- info: 'CertiFri.Exec.Stark.length_shardPairs_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.length_shardPairs_le

/-- info: 'CertiFri.Oracle.FractionLE.exists_mem_list_nat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Oracle.FractionLE.exists_mem_list_nat

/-- info: 'CertiFri.Exec.Stark.sum_shardPairs_eq_preambleRows' depends on axioms: [propext] -/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.sum_shardPairs_eq_preambleRows

/-- info: 'CertiFri.Exec.Stark.sum_shardPairs_le_rows' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.sum_shardPairs_le_rows

/-- info: 'CertiFri.Exec.Stark.fractionLE_pinFailBatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.fractionLE_pinFailBatch

/-- info: 'CertiFri.Exec.Stark.length_batchItemsJ_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.length_batchItemsJ_le

/-- info: 'CertiFri.Exec.Stark.length_batchItemsJ_le_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.length_batchItemsJ_le_rows

/-- info: 'CertiFri.Exec.Stark.length_args_batchItemsJ_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.length_args_batchItemsJ_le

/-- info: 'CertiFri.Exec.Stark.sel_eq_of_not_pinFailBatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.sel_eq_of_not_pinFailBatch

/-- info: 'CertiFri.Exec.Stark.fractionLE_pinBetaFail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.fractionLE_pinBetaFail

/-- info: 'CertiFri.Exec.Stark.fractionLE_pinGammaFail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.fractionLE_pinGammaFail

/-- info: 'CertiFri.Exec.Stark.fractionLE_pinnedDoomed_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.fractionLE_pinnedDoomed_zero

/-- info: 'CertiFri.Exec.Stark.fractionLE_pinnedDoomed_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.fractionLE_pinnedDoomed_one

/-- info: 'CertiFri.Exec.Stark.fractionLE_pinnedDoomed_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.fractionLE_pinnedDoomed_two

/-- info: 'CertiFri.Exec.Stark.fractionLE_pinnedDoomed_one_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.fractionLE_pinnedDoomed_one_bounds

/-- info: 'CertiFri.Exec.Stark.fractionLE_pinnedDoomed_two_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.fractionLE_pinnedDoomed_two_bounds

/-- info: 'CertiFri.Exec.Stark.exists_itemsFinset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.exists_itemsFinset

/-- info: 'CertiFri.Exec.Stark.fractionLE_selBetaFail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.fractionLE_selBetaFail

/-- info: 'CertiFri.Exec.Stark.fractionLE_selGammaFail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.fractionLE_selGammaFail

/-- info: 'CertiFri.Exec.Stark.fractionLE_selBetaFail_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.fractionLE_selBetaFail_bounds

/-- info: 'CertiFri.Exec.Stark.fractionLE_selGammaFail_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.fractionLE_selGammaFail_bounds

/-- info: 'CertiFri.Exec.Stark.lookupSum_batchItemsJ_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.lookupSum_batchItemsJ_eq_zero

/-- info: 'CertiFri.Exec.Stark.balanced_of_pinned_johnson' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.balanced_of_pinned_johnson

/-- info: 'CertiFri.Exec.Stark.balanced_of_sel_johnson' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.balanced_of_sel_johnson


/-- info: 'CertiFri.Exec.Stark.fractionLE_selLookupDoomedJ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.fractionLE_selLookupDoomedJ

/-- info: 'CertiFri.Exec.Stark.fractionLE_sdoomedTensorJBS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.fractionLE_sdoomedTensorJBS

/-- info: 'CertiFri.Exec.Stark.fractionLE_sdoomedTensorMultiJBS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.fractionLE_sdoomedTensorMultiJBS

/-- info: 'CertiFri.Exec.Stark.prob_not_goodLogTensorSpongeJBS_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.prob_not_goodLogTensorSpongeJBS_le

/-- info: 'CertiFri.Exec.Stark.prob_not_goodLogTensorMultiSpongeJBS_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.prob_not_goodLogTensorMultiSpongeJBS_le

/-- info: 'CertiFri.Exec.Stark.not_selFailJ_of_shardTranscript' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.not_selFailJ_of_shardTranscript

/-- info: 'CertiFri.Exec.Stark.exists_balanced_of_batchChecksS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.exists_balanced_of_batchChecksS

/-- info: 'CertiFri.Exec.Stark.not_batchViolatesBalancedSelJ_of_facts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.not_batchViolatesBalancedSelJ_of_facts

/-- info: 'CertiFri.Exec.Stark.verifyBatchTensorPrunedSpongeJBS_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.verifyBatchTensorPrunedSpongeJBS_good

/--
info: 'CertiFri.Exec.Stark.verifyBatchTensorMultiArityPrunedSpongeJBS_good' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.verifyBatchTensorMultiArityPrunedSpongeJBS_good

/--
info: 'CertiFri.Exec.Stark.soundness_verifyBatchTensorPrunedSpongeJBS' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.soundness_verifyBatchTensorPrunedSpongeJBS

/--
info: 'CertiFri.Exec.Stark.soundness_verifyBatchTensorMultiArityPrunedSpongeJBS' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.soundness_verifyBatchTensorMultiArityPrunedSpongeJBS

end CertiFri.Audit128

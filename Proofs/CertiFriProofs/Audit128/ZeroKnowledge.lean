import CertiFriProofs.Exec.Zk.HidingHvzkGoldilocks
import CertiFriProofs.Exec.Zk.HidingHvzkMulti
import CertiFriProofs.Exec.Zk.HidingNizk
import CertiFriProofs.Exec.Zk.HidingHvzkHeightsFri
import CertiFriProofs.Exec.Zk.HonestIff
import CertiFriProofs.Theory.Oracle.SaltedHiding
import CertiFriProofs.P3.ByteZk
import CertiFriProofs.P3.ByteZkSingle
import CertiFriProofs.P3.DecodeZk
import CertiFriProofs.P3.ByteZkBad
import CertiFriProofs.Theory.Oracle.SaltedMmcsZk
import CertiFriProofs.Exec.Zk.WholeProofZk
import CertiFriProofs.Exec.Zk.WholeProofSweep
import CertiFriProofs.Exec.Zk.WholeProofResiduals
import CertiFriProofs.Exec.Zk.HidingProverMemo
import CertiFriProofs.Exec.Zk.WholeProofFreshTotalAssembly
import CertiFriProofs.Exec.Zk.WholeProofMaskFloor
import CertiFriProofs.P3.ByteZkStreamFresh
import CertiFriProofs.Exec.Zk.HidingHeightsAveraged
import CertiFriProofs.Theory.Oracle.Program
import CertiFriProofs.Theory.Oracle.FiatShamirZk

/-!
# Axiom audit of zero knowledge of the hiding STARK

Pins (via `#guard_msgs` on `#print axioms`) the axioms of the base-field blinding lemmas
(`Theory/Zk/BaseFieldEval.lean`), the randomizer resampling (`Theory/Zk/RandomizerMask.lean`),
the telescoping slice blinding (`Theory/Zk/SliceBlinding.lean`), the residue lemmas
(`Theory/Zk/DeepResidue.lean`, `Theory/Zk/QuotientValues.lean`), honest-verifier zero knowledge
of one hiding circuit (`Exec/Zk/HidingHvzk.lean`) and its Goldilocks instance
(`Exec/Zk/HidingHvzkGoldilocks.lean`), the bad-`ζ` probability over `Fp3Model`
(`P3/GoldilocksExt3Zk.lean`), and the random-oracle programming and Fiat–Shamir zero-knowledge
reductions (`Theory/Oracle/Program.lean`, `Theory/Oracle/FiatShamirZk.lean`): the standard
axioms only.
-/

namespace CertiFri.Audit128

/-- info: 'CertiFri.Zk.evalLin_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Zk.evalLin_surjective

/-- info: 'CertiFri.Zk.blind_eval_zeta_succ_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Zk.blind_eval_zeta_succ_uniform

/-- info: 'CertiFri.Zk.aeval_mul_minpoly_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Zk.aeval_mul_minpoly_ne_zero

/-- info: 'CertiFri.Zk.randomizer_mask_simulation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Zk.randomizer_mask_simulation

/-- info: 'CertiFri.Zk.baseSlice_tail_uniform_pi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Zk.baseSlice_tail_uniform_pi

/-- info: 'CertiFri.Zk.maskQuot_dvd_deepBatch_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Zk.maskQuot_dvd_deepBatch_sub

/-- info: 'CertiFri.Zk.aeval_coordPoly_quot_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Zk.aeval_coordPoly_quot_eq

/-- info: 'CertiFri.Zk.eval_coordPoly_quot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Zk.eval_coordPoly_quot

/-- info: 'CertiFri.Zk.Hiding.hiding_hvzk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Zk.Hiding.hiding_hvzk

/-- info: 'CertiFri.Zk.Hiding.hiding_hvzk_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Zk.Hiding.hiding_hvzk_comp

/-- info: 'CertiFri.Zk.Hiding.hiding_hvzk_goldilocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Zk.Hiding.hiding_hvzk_goldilocks

/-- info: 'CertiFri.P3.fp3_baseField_prob_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.fp3_baseField_prob_eq

/-- info: 'CertiFri.Oracle.Program.nizk_of_hvzkRom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Oracle.Program.nizk_of_hvzkRom

/-- info: 'CertiFri.Oracle.Program.hvzkRom_of_hidden' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Oracle.Program.hvzkRom_of_hidden

/-- info: 'CertiFri.Oracle.nizk_fiatShamir' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Oracle.nizk_fiatShamir

/-- info: 'CertiFri.Zk.HidingMulti.hiding_hvzk_multi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Zk.HidingMulti.hiding_hvzk_multi

/-- info: 'CertiFri.Zk.Hiding.hiding_nizk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Zk.Hiding.hiding_nizk


/-- info: 'CertiFri.Zk.HidingHeights.hiding_hvzk_heights' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Zk.HidingHeights.hiding_hvzk_heights

/-- info: 'CertiFri.Zk.HidingHeights.hiding_hvzk_heights_fri' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Zk.HidingHeights.hiding_hvzk_heights_fri

/-- info: 'CertiFri.Zk.multiRoll_simulation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Zk.multiRoll_simulation

/-- info: 'CertiFri.Zk.multiRoll_rollSim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Zk.multiRoll_rollSim

/-- info: 'CertiFri.Zk.Hiding.dvd_numPoly_cols_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Zk.Hiding.dvd_numPoly_cols_iff

/-- info: 'CertiFri.Oracle.hvzkRom_of_saltedLeaves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Oracle.hvzkRom_of_saltedLeaves

/-- info: 'CertiFri.Oracle.powSimulation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Oracle.powSimulation

/-- info: 'CertiFri.Oracle.saltedTreeFreshness_of_nodeHit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Oracle.saltedTreeFreshness_of_nodeHit


/-- info: 'CertiFri.P3.ByteZk.nizk_progSim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.ByteZk.nizk_progSim


/-- info: 'CertiFri.Oracle.saltedTreeFreshness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Oracle.saltedTreeFreshness


/-- info: 'CertiFri.P3.hinj_of_not_mem_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.hinj_of_not_mem_range

/-- info: 'CertiFri.P3.hdisj_of_not_mem_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.hdisj_of_not_mem_range

/-- info: 'CertiFri.Zk.HidingHeights.hiding_hvzk_heights_fri_avg_fp3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Zk.HidingHeights.hiding_hvzk_heights_fri_avg_fp3

/-- info: 'CertiFri.P3.DecodeZk.avg_algBad_betaBad_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.DecodeZk.avg_algBad_betaBad_le

/-- info: 'CertiFri.P3.DecodeZk.hGood_of_not_bad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.DecodeZk.hGood_of_not_bad

/-- info: 'CertiFri.P3.DecodeZk.toModel_reducedOpeningsTensor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.DecodeZk.toModel_reducedOpeningsTensor

/-- info: 'CertiFri.Oracle.abs_expect_sub_avg_stream' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Oracle.abs_expect_sub_avg_stream

/-- info: 'CertiFri.Oracle.abs_expect_agree_sub_le_prob' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Oracle.abs_expect_agree_sub_le_prob

/-- info: 'CertiFri.Oracle.expect_perm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Oracle.expect_perm


/-- info: 'CertiFri.P3.ByteZk.byteLevelZkSingle_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.ByteZk.byteLevelZkSingle_of


/-- info: 'CertiFri.Oracle.hvzkRom_openProve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Oracle.hvzkRom_openProve

/-- info: 'CertiFri.Oracle.hvzkRom_proveTree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Oracle.hvzkRom_proveTree

/-- info: 'CertiFri.Oracle.hvzkRom_mmcs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Oracle.hvzkRom_mmcs

/-- info: 'CertiFri.Oracle.hvzkRom_hidingMmcs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Oracle.hvzkRom_hidingMmcs

/-- info: 'CertiFri.Oracle.run_mmcsCommit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Oracle.run_mmcsCommit

/-- info: 'CertiFri.Zk.HidingProver.hidingSingleComplete_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Zk.HidingProver.hidingSingleComplete_of

/-- info: 'CertiFri.Zk.HidingProver.hidingMmcs_verifyMultiBatch_salted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Zk.HidingProver.hidingMmcs_verifyMultiBatch_salted

/-- info: 'CertiFri.P3.ByteZk.lazyHvzk_byteProveA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.ByteZk.lazyHvzk_byteProveA

/-- info: 'CertiFri.P3.ByteZk.lazyHvzk_heightsFri' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.ByteZk.lazyHvzk_heightsFri

/-- info: 'CertiFri.P3.ByteZk.unpredictable_heights' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.ByteZk.unpredictable_heights

/-- info: 'CertiFri.P3.ByteZk.heightsFriGood_of_not_bad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.ByteZk.heightsFriGood_of_not_bad

/-- info: 'CertiFri.P3.ByteZk.expect_ext3M_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.ByteZk.expect_ext3M_le

/-- info: 'CertiFri.Zk.WholeProof.hvzkRom_hidingSingle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Zk.WholeProof.hvzkRom_hidingSingle

/-- info: 'CertiFri.Zk.WholeProof.nizk_hidingSingle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Zk.WholeProof.nizk_hidingSingle

/-- info: 'CertiFri.Zk.WholeProof.nizk_hidingSingle_preset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Zk.WholeProof.nizk_hidingSingle_preset


/-! Negative results about the first whole-proof statement and the unmemoized prover model:
with fixed traces the prover and simulator always query a public key; a layer below the opening
count makes every record bad; the unmemoized prover repeats queries, so its runs are never fresh;
with no fresh run the agreement and hidden-key parts hold vacuously. -/

/-- info: 'CertiFri.Zk.WholeProof.not_proverUnpredictable_preset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Zk.WholeProof.not_proverUnpredictable_preset

/-- info: 'CertiFri.Zk.WholeProof.not_simUnpredictable_preset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Zk.WholeProof.not_simUnpredictable_preset

/-- info: 'CertiFri.Zk.WholeProof.not_wholeBadBound_of_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Zk.WholeProof.not_wholeBadBound_of_count

/-- info: 'CertiFri.Zk.WholeProof.not_wholeBadBound_preset_of_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Zk.WholeProof.not_wholeBadBound_preset_of_count

/-- info: 'CertiFri.Zk.WholeProof.not_wholeBadBound_of_small' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Zk.WholeProof.not_wholeBadBound_of_small

/-- info: 'CertiFri.Zk.WholeProof.freshAgree_of_not_progFresh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Zk.WholeProof.freshAgree_of_not_progFresh

/-- info: 'CertiFri.Zk.WholeProof.hiddenUnhit_false' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Zk.WholeProof.hiddenUnhit_false

/-- info: 'CertiFri.Zk.WholeProof.not_progFresh_hidingSingleProofO' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Zk.WholeProof.not_progFresh_hidingSingleProofO

/-- info: 'CertiFri.Zk.HidingProver.run_hidingSingleProveMO' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Zk.HidingProver.run_hidingSingleProveMO

/-- info: 'CertiFri.Zk.WholeProof.wholeQueryBound_of_dims' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Zk.WholeProof.wholeQueryBound_of_dims


/-- info: 'CertiFri.Zk.WholeProof.avg_nfP_hidingSingleProveMOWith_total_keygen' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Zk.WholeProof.avg_nfP_hidingSingleProveMOWith_total_keygen

/-- info: 'CertiFri.Zk.WholeProof.starkPhaseFresh_of'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Zk.WholeProof.starkPhaseFresh_of'

/-- info: 'CertiFri.Zk.WholeProof.friPhaseFresh_of'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Zk.WholeProof.friPhaseFresh_of'

/-- info: 'CertiFri.Zk.WholeProof.streamAlgLaw_memo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Zk.WholeProof.streamAlgLaw_memo

/-- info: 'CertiFri.Zk.WholeProof.prefixAlgLaw_fresh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Zk.WholeProof.prefixAlgLaw_fresh

/-- info: 'CertiFri.Zk.HidingHeightsMask.hiding_hvzk_heights_mask' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Zk.HidingHeightsMask.hiding_hvzk_heights_mask

/-- info: 'CertiFri.Zk.WholeProof.MaskFloor.maskCountP_of_check_shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Zk.WholeProof.MaskFloor.maskCountP_of_check_shape

/-- info: 'CertiFri.Zk.WholeProof.keygenTableOf_nonT_nil' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Zk.WholeProof.keygenTableOf_nonT_nil

/-- info: 'CertiFri.Zk.WholeProof.Floor.floor_of_check_shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Zk.WholeProof.Floor.floor_of_check_shape

end CertiFri.Audit128

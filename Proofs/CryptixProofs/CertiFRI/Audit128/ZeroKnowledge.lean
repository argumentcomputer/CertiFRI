import CryptixProofs.CertiFRI.Exec.Zk.HidingHvzkGoldilocks
import CryptixProofs.CertiFRI.Exec.Zk.HidingHvzkMulti
import CryptixProofs.CertiFRI.Exec.Zk.HidingNizk
import CryptixProofs.CertiFRI.Exec.Zk.HidingHvzkHeightsFri
import CryptixProofs.CertiFRI.Exec.Zk.HonestIff
import CryptixProofs.CertiFRI.Theory.Oracle.SaltedHiding
import CryptixProofs.CertiFRI.P3.ByteZk
import CryptixProofs.CertiFRI.P3.ByteZkSingle
import CryptixProofs.CertiFRI.P3.DecodeZk
import CryptixProofs.CertiFRI.P3.ByteZkBad
import CryptixProofs.CertiFRI.Theory.Oracle.SaltedMmcsZk
import CryptixProofs.CertiFRI.Exec.Zk.WholeProofZk
import CryptixProofs.CertiFRI.Exec.Zk.WholeProofSweep
import CryptixProofs.CertiFRI.Exec.Zk.WholeProofResiduals
import CryptixProofs.CertiFRI.Exec.Zk.HidingProverMemo
import CryptixProofs.CertiFRI.Exec.Zk.WholeProofFreshTotalAssembly
import CryptixProofs.CertiFRI.Exec.Zk.WholeProofMaskFloor
import CryptixProofs.CertiFRI.P3.ByteZkStreamFresh
import CryptixProofs.CertiFRI.Exec.Zk.HidingHeightsAveraged
import CryptixProofs.CertiFRI.Theory.Oracle.Program
import CryptixProofs.CertiFRI.Theory.Oracle.FiatShamirZk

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

namespace Cryptix.CertiFRI.Audit128

/-- info: 'Cryptix.CertiFRI.Zk.evalLin_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Zk.evalLin_surjective

/-- info: 'Cryptix.CertiFRI.Zk.blind_eval_zeta_succ_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Zk.blind_eval_zeta_succ_uniform

/-- info: 'Cryptix.CertiFRI.Zk.aeval_mul_minpoly_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Zk.aeval_mul_minpoly_ne_zero

/-- info: 'Cryptix.CertiFRI.Zk.randomizer_mask_simulation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Zk.randomizer_mask_simulation

/-- info: 'Cryptix.CertiFRI.Zk.baseSlice_tail_uniform_pi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Zk.baseSlice_tail_uniform_pi

/-- info: 'Cryptix.CertiFRI.Zk.maskQuot_dvd_deepBatch_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Zk.maskQuot_dvd_deepBatch_sub

/-- info: 'Cryptix.CertiFRI.Zk.aeval_coordPoly_quot_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Zk.aeval_coordPoly_quot_eq

/-- info: 'Cryptix.CertiFRI.Zk.eval_coordPoly_quot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Zk.eval_coordPoly_quot

/-- info: 'Cryptix.CertiFRI.Zk.Hiding.hiding_hvzk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Zk.Hiding.hiding_hvzk

/-- info: 'Cryptix.CertiFRI.Zk.Hiding.hiding_hvzk_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Zk.Hiding.hiding_hvzk_comp

/-- info: 'Cryptix.CertiFRI.Zk.Hiding.hiding_hvzk_goldilocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Zk.Hiding.hiding_hvzk_goldilocks

/-- info: 'Cryptix.CertiFRI.P3.fp3_baseField_prob_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.fp3_baseField_prob_eq

/-- info: 'Cryptix.CertiFRI.Oracle.Program.nizk_of_hvzkRom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Oracle.Program.nizk_of_hvzkRom

/-- info: 'Cryptix.CertiFRI.Oracle.Program.hvzkRom_of_hidden' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Oracle.Program.hvzkRom_of_hidden

/-- info: 'Cryptix.CertiFRI.Oracle.nizk_fiatShamir' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Oracle.nizk_fiatShamir

/-- info: 'Cryptix.CertiFRI.Zk.HidingMulti.hiding_hvzk_multi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Zk.HidingMulti.hiding_hvzk_multi

/-- info: 'Cryptix.CertiFRI.Zk.Hiding.hiding_nizk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Zk.Hiding.hiding_nizk


/-- info: 'Cryptix.CertiFRI.Zk.HidingHeights.hiding_hvzk_heights' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Zk.HidingHeights.hiding_hvzk_heights

/-- info: 'Cryptix.CertiFRI.Zk.HidingHeights.hiding_hvzk_heights_fri' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Zk.HidingHeights.hiding_hvzk_heights_fri

/-- info: 'Cryptix.CertiFRI.Zk.multiRoll_simulation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Zk.multiRoll_simulation

/-- info: 'Cryptix.CertiFRI.Zk.multiRoll_rollSim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Zk.multiRoll_rollSim

/-- info: 'Cryptix.CertiFRI.Zk.Hiding.dvd_numPoly_cols_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Zk.Hiding.dvd_numPoly_cols_iff

/-- info: 'Cryptix.CertiFRI.Oracle.hvzkRom_of_saltedLeaves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Oracle.hvzkRom_of_saltedLeaves

/-- info: 'Cryptix.CertiFRI.Oracle.powSimulation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Oracle.powSimulation

/-- info: 'Cryptix.CertiFRI.Oracle.saltedTreeFreshness_of_nodeHit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Oracle.saltedTreeFreshness_of_nodeHit


/-- info: 'Cryptix.CertiFRI.P3.ByteZk.nizk_progSim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.ByteZk.nizk_progSim


/-- info: 'Cryptix.CertiFRI.Oracle.saltedTreeFreshness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Oracle.saltedTreeFreshness


/-- info: 'Cryptix.CertiFRI.P3.hinj_of_not_mem_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.hinj_of_not_mem_range

/-- info: 'Cryptix.CertiFRI.P3.hdisj_of_not_mem_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.hdisj_of_not_mem_range

/--
info: 'Cryptix.CertiFRI.Zk.HidingHeights.hiding_hvzk_heights_fri_avg_fp3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Zk.HidingHeights.hiding_hvzk_heights_fri_avg_fp3

/-- info: 'Cryptix.CertiFRI.P3.DecodeZk.avg_algBad_betaBad_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.DecodeZk.avg_algBad_betaBad_le

/-- info: 'Cryptix.CertiFRI.P3.DecodeZk.hGood_of_not_bad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.DecodeZk.hGood_of_not_bad

/-- info: 'Cryptix.CertiFRI.P3.DecodeZk.toModel_reducedOpeningsTensor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.DecodeZk.toModel_reducedOpeningsTensor

/-- info: 'Cryptix.CertiFRI.Oracle.abs_expect_sub_avg_stream' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Oracle.abs_expect_sub_avg_stream

/-- info: 'Cryptix.CertiFRI.Oracle.abs_expect_agree_sub_le_prob' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Oracle.abs_expect_agree_sub_le_prob

/-- info: 'Cryptix.CertiFRI.Oracle.expect_perm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Oracle.expect_perm


/-- info: 'Cryptix.CertiFRI.P3.ByteZk.byteLevelZkSingle_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.ByteZk.byteLevelZkSingle_of


/-- info: 'Cryptix.CertiFRI.Oracle.hvzkRom_openProve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Oracle.hvzkRom_openProve

/-- info: 'Cryptix.CertiFRI.Oracle.hvzkRom_proveTree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Oracle.hvzkRom_proveTree

/-- info: 'Cryptix.CertiFRI.Oracle.hvzkRom_mmcs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Oracle.hvzkRom_mmcs

/-- info: 'Cryptix.CertiFRI.Oracle.hvzkRom_hidingMmcs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Oracle.hvzkRom_hidingMmcs

/-- info: 'Cryptix.CertiFRI.Oracle.run_mmcsCommit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Oracle.run_mmcsCommit

/-- info: 'Cryptix.CertiFRI.Zk.HidingProver.hidingSingleComplete_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Zk.HidingProver.hidingSingleComplete_of

/--
info: 'Cryptix.CertiFRI.Zk.HidingProver.hidingMmcs_verifyMultiBatch_salted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Zk.HidingProver.hidingMmcs_verifyMultiBatch_salted

/-- info: 'Cryptix.CertiFRI.P3.ByteZk.lazyHvzk_byteProveA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.ByteZk.lazyHvzk_byteProveA

/-- info: 'Cryptix.CertiFRI.P3.ByteZk.lazyHvzk_heightsFri' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.ByteZk.lazyHvzk_heightsFri

/-- info: 'Cryptix.CertiFRI.P3.ByteZk.unpredictable_heights' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.ByteZk.unpredictable_heights

/-- info: 'Cryptix.CertiFRI.P3.ByteZk.heightsFriGood_of_not_bad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.ByteZk.heightsFriGood_of_not_bad

/-- info: 'Cryptix.CertiFRI.P3.ByteZk.expect_ext3M_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.ByteZk.expect_ext3M_le

/-- info: 'Cryptix.CertiFRI.Zk.WholeProof.hvzkRom_hidingSingle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Zk.WholeProof.hvzkRom_hidingSingle

/-- info: 'Cryptix.CertiFRI.Zk.WholeProof.nizk_hidingSingle_parts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Zk.WholeProof.nizk_hidingSingle_parts

/-- info: 'Cryptix.CertiFRI.Zk.WholeProof.nizk_hidingSingle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Zk.WholeProof.nizk_hidingSingle

/-- info: 'Cryptix.CertiFRI.Zk.WholeProof.nizk_hidingSingle_preset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Zk.WholeProof.nizk_hidingSingle_preset


/-! Negative results: with fixed traces the unmemoized prover always queries a public key; a
layer below the opening count makes every record bad; the unmemoized prover repeats queries, so
its runs are never fresh. -/

/-- info: 'Cryptix.CertiFRI.Zk.WholeProof.not_proverUnpredictable_hidingSingleProve' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Zk.WholeProof.not_proverUnpredictable_hidingSingleProve

/-- info: 'Cryptix.CertiFRI.Zk.WholeProof.not_wholeBadBound_of_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Zk.WholeProof.not_wholeBadBound_of_count

/-- info: 'Cryptix.CertiFRI.Zk.WholeProof.not_wholeBadBound_of_small' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Zk.WholeProof.not_wholeBadBound_of_small

/--
info: 'Cryptix.CertiFRI.Zk.WholeProof.not_progFresh_hidingSingleProofO' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Zk.WholeProof.not_progFresh_hidingSingleProofO

/-- info: 'Cryptix.CertiFRI.Zk.HidingProver.run_hidingSingleProveMO' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Zk.HidingProver.run_hidingSingleProveMO


/-- info: 'Cryptix.CertiFRI.Zk.WholeProof.avg_nfP_hidingSingleProveMOWith_total_keygen' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Zk.WholeProof.avg_nfP_hidingSingleProveMOWith_total_keygen

/-- info: 'Cryptix.CertiFRI.Zk.WholeProof.starkPhaseFresh_of'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Zk.WholeProof.starkPhaseFresh_of'

/-- info: 'Cryptix.CertiFRI.Zk.WholeProof.friPhaseFresh_of'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Zk.WholeProof.friPhaseFresh_of'

/-- info: 'Cryptix.CertiFRI.Zk.WholeProof.streamAlgLaw_memo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Zk.WholeProof.streamAlgLaw_memo

/-- info: 'Cryptix.CertiFRI.Zk.WholeProof.prefixAlgLaw_fresh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Zk.WholeProof.prefixAlgLaw_fresh

/--
info: 'Cryptix.CertiFRI.Zk.HidingHeightsMask.hiding_hvzk_heights_mask' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Zk.HidingHeightsMask.hiding_hvzk_heights_mask

/--
info: 'Cryptix.CertiFRI.Zk.WholeProof.MaskFloor.maskCountP_of_check_shape' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Zk.WholeProof.MaskFloor.maskCountP_of_check_shape

/-- info: 'Cryptix.CertiFRI.Zk.WholeProof.keygenTableOf_nonT_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Zk.WholeProof.keygenTableOf_nonT_nil

/-- info: 'Cryptix.CertiFRI.Zk.WholeProof.Floor.floor_of_check_shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Zk.WholeProof.Floor.floor_of_check_shape


/-- info: 'Cryptix.CertiFRI.Zk.WholeProof.nizk_hidingSingle_disch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Zk.WholeProof.nizk_hidingSingle_disch

/-- info: 'Cryptix.CertiFRI.Zk.WholeProof.layoutFresh_wholeRel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Zk.WholeProof.layoutFresh_wholeRel

/-- info: 'Cryptix.CertiFRI.Zk.WholeProof.freshAgree_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Zk.WholeProof.freshAgree_holds

/-- info: 'Cryptix.CertiFRI.Zk.WholeProof.codeKeysFrom_memo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Zk.WholeProof.codeKeysFrom_memo

end Cryptix.CertiFRI.Audit128

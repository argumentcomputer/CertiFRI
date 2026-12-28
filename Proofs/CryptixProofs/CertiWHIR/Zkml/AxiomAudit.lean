import CryptixProofs.CertiWHIR.Zkml.WeightCommitSound
import CryptixProofs.CertiWHIR.Zkml.ThalerSumcheckSound
import CryptixProofs.CertiWHIR.Zkml.JaggedPcsSound

/-!
# Axiom Fence for Track C ("Verified Sable") Soundness & HVZK Theorems

Audits every headline theorem in `CryptixProofs.CertiWHIR.Zkml.{WeightCommitSound,
ThalerSumcheckSound, JaggedPcsSound}` to verify `#print axioms ⊆ [propext, Classical.choice,
Quot.sound]` (zero `sorryAx`, zero `Lean.ofReduceBool`, zero custom axioms).
-/

#print axioms Cryptix.CertiWHIR.Zkml.WeightCommitSound.weight_msb_eval_preservation
#print axioms Cryptix.CertiWHIR.Zkml.WeightCommitSound.weight_msb_coset_tvDist_zero
#print axioms Cryptix.CertiWHIR.Zkml.WeightCommitSound.weight_private_zook_multi_query_hvzk
#print axioms Cryptix.CertiWHIR.Zkml.WeightCommitSound.weight_private_zook_multi_query_tvDist_zero
#print axioms Cryptix.CertiWHIR.Zkml.WeightCommitSound.weight_private_zook_batch_sound
#print axioms Cryptix.CertiWHIR.Zkml.WeightCommitSound.mle_schwartz_zippel
#print axioms Cryptix.CertiWHIR.Zkml.WeightCommitSound.b2m16_whir_binding_sound_fp5

#print axioms Cryptix.CertiWHIR.Zkml.ThalerSumcheckSound.int_mod_goldilocks_injective
#print axioms Cryptix.CertiWHIR.Zkml.ThalerSumcheckSound.int8_goldilocks_matmul_injective
#print axioms Cryptix.CertiWHIR.Zkml.ThalerSumcheckSound.fp8_e4m3fn_scaled_bounds
#print axioms Cryptix.CertiWHIR.Zkml.ThalerSumcheckSound.fp8_e4m3fn_goldilocks_matmul_injective
#print axioms Cryptix.CertiWHIR.Zkml.ThalerSumcheckSound.thaler_matmul_mle_identity
#print axioms Cryptix.CertiWHIR.Zkml.ThalerSumcheckSound.thaler_matmul_sumcheck_complete
#print axioms Cryptix.CertiWHIR.Zkml.ThalerSumcheckSound.thaler_matmul_sumcheck_rbr_sound
#print axioms Cryptix.CertiWHIR.Zkml.ThalerSumcheckSound.thaler_matmul_sumcheck_sound_fp5
#print axioms Cryptix.CertiWHIR.Zkml.ThalerSumcheckSound.thaler_soundness_error_lt_inv_2p315
#print axioms Cryptix.CertiWHIR.Zkml.ThalerSumcheckSound.thaler_blinded_zook_hvzk
#print axioms Cryptix.CertiWHIR.Zkml.ThalerSumcheckSound.thaler_blinded_zook_batch_sound
#print axioms Cryptix.CertiWHIR.Zkml.ThalerSumcheckSound.batched_qkv_matmul_sound
#print axioms Cryptix.CertiWHIR.Zkml.ThalerSumcheckSound.batched_qkv_3_sound_fp5

#print axioms Cryptix.CertiWHIR.Zkml.JaggedPcsSound.jaggedPieceEval_eq_sum
#print axioms Cryptix.CertiWHIR.Zkml.JaggedPcsSound.jagged_to_dense_identity
#print axioms Cryptix.CertiWHIR.Zkml.JaggedPcsSound.jagged_indicator_mle_eq
#print axioms Cryptix.CertiWHIR.Zkml.JaggedPcsSound.jagged_to_dense_eval_sound
#print axioms Cryptix.CertiWHIR.Zkml.JaggedPcsSound.jagged_to_dense_eval_sound_fp5

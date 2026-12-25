import CryptixProofs.CertiFRI.Exec.Stark.HidingMmcs
import CryptixProofs.CertiFRI.Exec.Stark.StateZk
import CryptixProofs.CertiFRI.P3.GoldilocksExt3JohnsonStarkZk
import CryptixProofs.CertiFRI.Exec.SoundnessZk

/-!
# Axiom audit of the hiding proof shape

Pins (via `#guard_msgs` on `#print axioms`) the axioms of the hiding Johnson balls and the
Johnson-regime link for the hiding shape (`Exec/Stark/JohnsonZk.lean`), of the hiding state
function and its round-by-round soundness (`Exec/Stark/StateZk.lean`), of the binding of the
salted commitment scheme (`Exec/Stark/HidingMmcs.lean`), of the `GoldilocksExt3` instance for
`FriParams.ultraCompact400KBZk` (`P3/GoldilocksExt3JohnsonStarkZk.lean`), and of the
arity-aware trace-height floor of the zero-knowledge configuration (`Exec/SoundnessZk.lean`):
the standard axioms only.
-/

namespace Cryptix.CertiFRI.Audit128

/-- info: 'Cryptix.CertiFRI.Exec.Stark.exists_wordBallFinset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.exists_wordBallFinset

/-- info: 'Cryptix.CertiFRI.Exec.Stark.exists_ballFinsetZk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.exists_ballFinsetZk

/-- info: 'Cryptix.CertiFRI.Exec.Stark.fractionLE_alphaFailJZk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.fractionLE_alphaFailJZk

/-- info: 'Cryptix.CertiFRI.Exec.Stark.fractionLE_zetaFailJZk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.fractionLE_zetaFailJZk

/-- info: 'Cryptix.CertiFRI.Exec.Stark.fractionLE_offCosetsZk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.fractionLE_offCosetsZk

/-- info: 'Cryptix.CertiFRI.Exec.Stark.claimsFail_of_zetaFailJZk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.claimsFail_of_zetaFailJZk

/-- info: 'Cryptix.CertiFRI.Exec.Stark.claimPoints_openingClaimsZk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.claimPoints_openingClaimsZk

/--
info: 'Cryptix.CertiFRI.Exec.Stark.fractionLE_sdoomedTensorMultiJLZk' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.fractionLE_sdoomedTensorMultiJLZk

/-- info: 'Cryptix.CertiFRI.Exec.Stark.good_of_sdoomedTensorMultiJLZk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.good_of_sdoomedTensorMultiJLZk

/--
info: 'Cryptix.CertiFRI.Exec.Stark.prob_not_goodLogTensorMultiSpongeJZk_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.prob_not_goodLogTensorMultiSpongeJZk_le

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.roundErrJZk_le_128' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.roundErrJZk_le_128

/-- info: 'Cryptix.CertiFRI.Exec.Stark.hidingMmcs_prunedMmcs_binding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.hidingMmcs_prunedMmcs_binding

/--
info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.rbrSound_pcsTensorMultiJZk_ultraCompact400KBZk' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.rbrSound_pcsTensorMultiJZk_ultraCompact400KBZk

/--
info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.prob_not_goodLogZk_ultraCompact400KBZk' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.prob_not_goodLogZk_ultraCompact400KBZk

/-- info: 'Cryptix.CertiFRI.P3.Exec.zkGuardrails_trace_height_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.Exec.zkGuardrails_trace_height_ge

/-- info: 'Cryptix.CertiFRI.P3.Exec.negControl_zk_trap1_arity' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.Exec.negControl_zk_trap1_arity

end Cryptix.CertiFRI.Audit128

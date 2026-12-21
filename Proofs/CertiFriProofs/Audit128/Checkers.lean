import CertiFriProofs.P3.GoldilocksExt3Checked
import CertiFriProofs.P3.VerifyBytesCovered

/-!
# Axiom pins for the checks on keys and batch sizes

Pins, with `#guard_msgs` on `#print axioms`, the theorems about the
executable checks of `CertiFri/Stark/Admissible.lean`: what each check says in
its own terms (`*_spec`), what it gives to the soundness theorems (`*_sound`,
`Exec/Stark/AdmissibleSound.lean`), the conversion of the numeric check into
round errors (`Exec/Stark/AdmissibleNum.lean`), the `GoldilocksExt3`
instances restated over the checks (`*_checked`, `P3/GoldilocksExt3Checked.lean`),
and what acceptance by the byte-level verifier of a profile says
(`CertiFriP3/VerifyBytes.lean`, `P3/VerifyBytesCovered.lean`).
-/

namespace CertiFri.Audit128

/-- info: 'CertiFri.Stark.Admissible.numericOk_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Stark.Admissible.numericOk_spec

/--
info: 'CertiFri.Stark.Admissible.le_boundsMax' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CertiFri.Stark.Admissible.le_boundsMax

/-- info: 'CertiFri.Stark.Admissible.batchCoveredOk_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Stark.Admissible.batchCoveredOk_spec

/-- info: 'CertiFri.Stark.Admissible.fixedOk_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Stark.Admissible.fixedOk_spec

/-- info: 'CertiFri.Stark.Admissible.heightOk_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Stark.Admissible.heightOk_spec

/--
info: 'CertiFri.Stark.Admissible.circuitLookupsPlainOk_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CertiFri.Stark.Admissible.circuitLookupsPlainOk_spec

/-- info: 'CertiFri.Stark.Admissible.lookupsPlainOk_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Stark.Admissible.lookupsPlainOk_spec

/-- info: 'CertiFri.Stark.Admissible.admissible_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Stark.Admissible.admissible_spec

/-- info: 'CertiFri.Stark.Admissible.constraintBound_eq' does not depend on any axioms -/
#guard_msgs in
#print axioms CertiFri.Stark.Admissible.constraintBound_eq

/-- info: 'CertiFri.Stark.Admissible.zetaBound_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Stark.Admissible.zetaBound_eq

/-- info: 'CertiFri.Stark.Admissible.cosetBound_eq' depends on axioms: [propext] -/
#guard_msgs in
#print axioms CertiFri.Stark.Admissible.cosetBound_eq

/-- info: 'CertiFri.Stark.Admissible.itemBound_eq' depends on axioms: [propext] -/
#guard_msgs in
#print axioms CertiFri.Stark.Admissible.itemBound_eq

/-- info: 'CertiFri.Stark.Admissible.lenBound_eq' does not depend on any axioms -/
#guard_msgs in
#print axioms CertiFri.Stark.Admissible.lenBound_eq

/--
info: 'CertiFri.Stark.Admissible.numericOk_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CertiFri.Stark.Admissible.numericOk_sound

/--
info: 'CertiFri.Stark.Profile.numericOk_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CertiFri.Stark.Profile.numericOk_sound

/--
info: 'CertiFri.Stark.Admissible.batchCoveredOk_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CertiFri.Stark.Admissible.batchCoveredOk_sound

/-- info: 'CertiFri.Stark.Admissible.fixedOk_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Stark.Admissible.fixedOk_sound

/-- info: 'CertiFri.Stark.Admissible.heightOk_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Stark.Admissible.heightOk_sound

/-- info: 'CertiFri.Stark.Admissible.nodeIsPlain_iff' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in
#print axioms CertiFri.Stark.Admissible.nodeIsPlain_iff

/--
info: 'CertiFri.Stark.Admissible.circuitLookupsPlainOk_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CertiFri.Stark.Admissible.circuitLookupsPlainOk_sound

/--
info: 'CertiFri.Stark.Admissible.lookupsPlainOk_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CertiFri.Stark.Admissible.lookupsPlainOk_sound

/-- info: 'CertiFri.Stark.System.admissible_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Stark.System.admissible_sound

/--
info: 'CertiFri.Exec.Stark.mul_div_card_le_128' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.mul_div_card_le_128

/--
info: 'CertiFri.Exec.Stark.div_card_le_128' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.div_card_le_128

/--
info: 'CertiFri.P3.GoldilocksExt3.lookupRoundErr_le_128' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CertiFri.P3.GoldilocksExt3.lookupRoundErr_le_128

/--
info: 'CertiFri.P3.GoldilocksExt3.soundness_verifyBatchTensorPrunedSpongeJ_v6_569_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CertiFri.P3.GoldilocksExt3.soundness_verifyBatchTensorPrunedSpongeJ_v6_569_checked

/--
info: 'CertiFri.P3.GoldilocksExt3.soundness_verifyBatchTensorPrunedSpongeJ_v6_569_digest64_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CertiFri.P3.GoldilocksExt3.soundness_verifyBatchTensorPrunedSpongeJ_v6_569_digest64_checked

/--
info: 'CertiFri.P3.GoldilocksExt3.soundness_verifyBatchTensorPrunedSpongeJ_v6_71_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CertiFri.P3.GoldilocksExt3.soundness_verifyBatchTensorPrunedSpongeJ_v6_71_checked

/--
info: 'CertiFri.P3.GoldilocksExt3.soundness_verifyBatchTensorMultiArityPrunedSpongeJ_compact400KBBalanced_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CertiFri.P3.GoldilocksExt3.soundness_verifyBatchTensorMultiArityPrunedSpongeJ_compact400KBBalanced_checked

/--
info: 'CertiFri.P3.GoldilocksExt3.soundness_verifyBatchTensorMultiArityPrunedSpongeJ_ultraCompact400KBZk_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CertiFri.P3.GoldilocksExt3.soundness_verifyBatchTensorMultiArityPrunedSpongeJ_ultraCompact400KBZk_checked

/-- info: 'CertiFri.Stark.Admissible.openingOk_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Stark.Admissible.openingOk_spec

/-- info: 'CertiFri.Stark.Admissible.singleOk_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Stark.Admissible.singleOk_spec

/--
info: 'CertiFri.Stark.Admissible.fixedActiveOk_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CertiFri.Stark.Admissible.fixedActiveOk_spec

/-- info: 'CertiFri.Stark.Admissible.maxWidthBound_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Stark.Admissible.maxWidthBound_eq

/-- info: 'CertiFri.Stark.Admissible.maxOpeningsBound_eq' does not depend on any axioms -/
#guard_msgs in
#print axioms CertiFri.Stark.Admissible.maxOpeningsBound_eq

/-- info: 'CertiFri.Stark.Admissible.openingOk_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Stark.Admissible.openingOk_sound

/-- info: 'CertiFri.Stark.Admissible.singleOk_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Stark.Admissible.singleOk_sound

/-- info: 'CertiFri.Stark.Profile.preambleOk_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Stark.Profile.preambleOk_spec

/-- info: 'CertiFri.Stark.Profile.verifyBytes_eq_true' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Stark.Profile.verifyBytes_eq_true

/--
info: 'CertiFri.Stark.Profile.verifyBytes_fixedActive' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CertiFri.Stark.Profile.verifyBytes_fixedActive

/-- info: 'CertiFri.Stark.Profile.verifyBytes_zk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Stark.Profile.verifyBytes_zk

/-- info: 'CertiFri.Stark.Profile.verifyBytes_covered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Stark.Profile.verifyBytes_covered

/--
info: 'CertiFri.P3.GoldilocksExt3.soundness_verifyBatchTensorMultiArityPrunedSpongeJBL_compact400KBBalanced_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CertiFri.P3.GoldilocksExt3.soundness_verifyBatchTensorMultiArityPrunedSpongeJBL_compact400KBBalanced_checked

/--
info: 'CertiFri.P3.GoldilocksExt3.soundness_verifyBatchTensorMultiArityPrunedSpongeJBL_ultraCompact400KBZk_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CertiFri.P3.GoldilocksExt3.soundness_verifyBatchTensorMultiArityPrunedSpongeJBL_ultraCompact400KBZk_checked

/--
info: 'CertiFri.P3.GoldilocksExt3.soundness_verifyBatchTensorMultiArityPrunedSpongeJBL_compact400KBBalanced_digest32_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CertiFri.P3.GoldilocksExt3.soundness_verifyBatchTensorMultiArityPrunedSpongeJBL_compact400KBBalanced_digest32_checked

/--
info: 'CertiFri.P3.GoldilocksExt3.soundness_verifyBatchTensorMultiArityPrunedSpongeJBL_ultraCompact400KBZk_digest32_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CertiFri.P3.GoldilocksExt3.soundness_verifyBatchTensorMultiArityPrunedSpongeJBL_ultraCompact400KBZk_digest32_checked

/--
info: 'CertiFri.P3.GoldilocksExt3.soundness_verifyBatchTensorPrunedSponge_ud160_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CertiFri.P3.GoldilocksExt3.soundness_verifyBatchTensorPrunedSponge_ud160_checked

/--
info: 'CertiFri.P3.GoldilocksExt3.soundness_verifyBatchTensorPrunedSponge_lookups_ud160_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CertiFri.P3.GoldilocksExt3.soundness_verifyBatchTensorPrunedSponge_lookups_ud160_checked

end CertiFri.Audit128

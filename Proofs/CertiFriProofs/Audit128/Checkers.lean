import CertiFriProofs.Exec.Stark.AdmissibleSound

/-!
# Axiom pins for the checks on keys and batch sizes

Pins, with `#guard_msgs` on `#print axioms`, the theorems about the
executable checks of `CertiFri/Stark/Admissible.lean`: what each check says in
its own terms (`*_spec`), what it gives to the soundness theorems (`*_sound`,
`Exec/Stark/AdmissibleSound.lean`), the conversion of the numeric check into
round errors (`Exec/Stark/AdmissibleNum.lean`), and the Johnson-regime
`GoldilocksExt3` instances restated over the checks (`*_checked`).
-/

namespace CertiFri.Audit128

/-- info: 'CertiFri.Stark.Admissible.numericOk_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Stark.Admissible.numericOk_spec

/--
info: 'CertiFri.Stark.Admissible.le_boundsMax' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CertiFri.Stark.Admissible.le_boundsMax

/-- info: 'CertiFri.Stark.Admissible.batchCoveredOk_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Stark.Admissible.batchCoveredOk_spec

/-- info: 'CertiFri.Stark.Admissible.fixedOk_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Stark.Admissible.fixedOk_spec

/-- info: 'CertiFri.Stark.Admissible.heightOk_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Stark.Admissible.heightOk_spec

/--
info: 'CertiFri.Stark.Admissible.circuitLookupsPlainOk_spec' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms CertiFri.Stark.Admissible.circuitLookupsPlainOk_spec

/-- info: 'CertiFri.Stark.Admissible.lookupsPlainOk_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Stark.Admissible.lookupsPlainOk_spec

/-- info: 'CertiFri.Stark.Admissible.admissible_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Stark.Admissible.admissible_spec

/-- info: 'CertiFri.Stark.Admissible.constraintBound_eq' does not depend on any axioms -/
#guard_msgs in
#print axioms CertiFri.Stark.Admissible.constraintBound_eq

/-- info: 'CertiFri.Stark.Admissible.zetaBound_eq' depends on axioms: [propext, Quot.sound] -/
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
info: 'CertiFri.Stark.Admissible.batchCoveredOk_sound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms CertiFri.Stark.Admissible.batchCoveredOk_sound

/-- info: 'CertiFri.Stark.Admissible.fixedOk_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Stark.Admissible.fixedOk_sound

/-- info: 'CertiFri.Stark.Admissible.heightOk_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Stark.Admissible.heightOk_sound

/-- info: 'CertiFri.Stark.Admissible.nodeIsPlain_iff' depends on axioms: [propext] -/
#guard_msgs in
#print axioms CertiFri.Stark.Admissible.nodeIsPlain_iff

/--
info: 'CertiFri.Stark.Admissible.circuitLookupsPlainOk_sound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms CertiFri.Stark.Admissible.circuitLookupsPlainOk_sound

/--
info: 'CertiFri.Stark.Admissible.lookupsPlainOk_sound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms CertiFri.Stark.Admissible.lookupsPlainOk_sound

/-- info: 'CertiFri.Stark.System.admissible_sound' depends on axioms: [propext, Quot.sound] -/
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

end CertiFri.Audit128

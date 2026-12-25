import CryptixProofs.CertiFRI.P3.GoldilocksExt3Checked
import CryptixProofs.CertiFRI.P3.VerifyBytesCovered

/-!
# Axiom pins for the checks on keys and batch sizes

Pins, with `#guard_msgs` on `#print axioms`, the theorems about the
executable checks of `Cryptix/CertiFRI/Stark/Admissible.lean`: what each check says in
its own terms (`*_spec`), what it gives to the soundness theorems (`*_sound`,
`Exec/Stark/AdmissibleSound.lean`), the conversion of the numeric check into
round errors (`Exec/Stark/AdmissibleNum.lean`), the `GoldilocksExt3`
instances restated over the checks (`*_checked`, `P3/GoldilocksExt3Checked.lean`),
and what acceptance by the byte-level verifier of a profile says
(`Cryptix/CertiFRI/P3/VerifyBytes.lean`, `P3/VerifyBytesCovered.lean`).
-/

namespace Cryptix.CertiFRI.Audit128

/-- info: 'Cryptix.CertiFRI.Stark.Admissible.numericOk_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Stark.Admissible.numericOk_spec

/--
info: 'Cryptix.CertiFRI.Stark.Admissible.le_boundsMax' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Stark.Admissible.le_boundsMax

/-- info: 'Cryptix.CertiFRI.Stark.Admissible.batchCoveredOk_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Stark.Admissible.batchCoveredOk_spec

/-- info: 'Cryptix.CertiFRI.Stark.Admissible.fixedOk_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Stark.Admissible.fixedOk_spec

/-- info: 'Cryptix.CertiFRI.Stark.Admissible.heightOk_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Stark.Admissible.heightOk_spec

/--
info: 'Cryptix.CertiFRI.Stark.Admissible.circuitLookupsPlainOk_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Stark.Admissible.circuitLookupsPlainOk_spec

/-- info: 'Cryptix.CertiFRI.Stark.Admissible.lookupsPlainOk_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Stark.Admissible.lookupsPlainOk_spec

/-- info: 'Cryptix.CertiFRI.Stark.Admissible.admissible_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Stark.Admissible.admissible_spec

/-- info: 'Cryptix.CertiFRI.Stark.Admissible.constraintBound_eq' does not depend on any axioms -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Stark.Admissible.constraintBound_eq

/-- info: 'Cryptix.CertiFRI.Stark.Admissible.zetaBound_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Stark.Admissible.zetaBound_eq

/-- info: 'Cryptix.CertiFRI.Stark.Admissible.cosetBound_eq' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Stark.Admissible.cosetBound_eq

/-- info: 'Cryptix.CertiFRI.Stark.Admissible.itemBound_eq' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Stark.Admissible.itemBound_eq

/-- info: 'Cryptix.CertiFRI.Stark.Admissible.lenBound_eq' does not depend on any axioms -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Stark.Admissible.lenBound_eq

/--
info: 'Cryptix.CertiFRI.Stark.Admissible.numericOk_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Stark.Admissible.numericOk_sound

/--
info: 'Cryptix.CertiFRI.Stark.Profile.numericOk_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Stark.Profile.numericOk_sound

/--
info: 'Cryptix.CertiFRI.Stark.Admissible.batchCoveredOk_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Stark.Admissible.batchCoveredOk_sound

/-- info: 'Cryptix.CertiFRI.Stark.Admissible.fixedOk_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Stark.Admissible.fixedOk_sound

/-- info: 'Cryptix.CertiFRI.Stark.Admissible.heightOk_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Stark.Admissible.heightOk_sound

/-- info: 'Cryptix.CertiFRI.Stark.Admissible.nodeIsPlain_iff' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Stark.Admissible.nodeIsPlain_iff

/--
info: 'Cryptix.CertiFRI.Stark.Admissible.circuitLookupsPlainOk_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Stark.Admissible.circuitLookupsPlainOk_sound

/--
info: 'Cryptix.CertiFRI.Stark.Admissible.lookupsPlainOk_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Stark.Admissible.lookupsPlainOk_sound

/-- info: 'Cryptix.CertiFRI.Stark.System.admissible_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Stark.System.admissible_sound

/--
info: 'Cryptix.CertiFRI.Exec.Stark.mul_div_card_le_128' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.mul_div_card_le_128

/--
info: 'Cryptix.CertiFRI.Exec.Stark.div_card_le_128' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.div_card_le_128

/--
info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.lookupRoundErr_le_128' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.lookupRoundErr_le_128

/--
info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_verifyBatchTensorPrunedSpongeJ_v6_569_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_verifyBatchTensorPrunedSpongeJ_v6_569_checked

/--
info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_verifyBatchTensorPrunedSpongeJ_v6_569_digest64_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_verifyBatchTensorPrunedSpongeJ_v6_569_digest64_checked

/--
info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_verifyBatchTensorPrunedSpongeJ_v6_71_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_verifyBatchTensorPrunedSpongeJ_v6_71_checked

/--
info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_verifyBatchTensorMultiArityPrunedSpongeJ_compact400KBBalanced_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_verifyBatchTensorMultiArityPrunedSpongeJ_compact400KBBalanced_checked

/--
info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_verifyBatchTensorMultiArityPrunedSpongeJ_ultraCompact400KBZk_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_verifyBatchTensorMultiArityPrunedSpongeJ_ultraCompact400KBZk_checked

/-- info: 'Cryptix.CertiFRI.Stark.Admissible.openingOk_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Stark.Admissible.openingOk_spec

/-- info: 'Cryptix.CertiFRI.Stark.Admissible.singleOk_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Stark.Admissible.singleOk_spec

/--
info: 'Cryptix.CertiFRI.Stark.Admissible.fixedActiveOk_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Stark.Admissible.fixedActiveOk_spec

/-- info: 'Cryptix.CertiFRI.Stark.Admissible.maxWidthBound_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Stark.Admissible.maxWidthBound_eq

/-- info: 'Cryptix.CertiFRI.Stark.Admissible.maxOpeningsBound_eq' does not depend on any axioms -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Stark.Admissible.maxOpeningsBound_eq

/-- info: 'Cryptix.CertiFRI.Stark.Admissible.openingOk_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Stark.Admissible.openingOk_sound

/-- info: 'Cryptix.CertiFRI.Stark.Admissible.singleOk_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Stark.Admissible.singleOk_sound

/-- info: 'Cryptix.CertiFRI.Stark.Profile.preambleOk_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Stark.Profile.preambleOk_spec

/-- info: 'Cryptix.CertiFRI.Stark.Profile.verifyBytes_eq_true' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Stark.Profile.verifyBytes_eq_true

/--
info: 'Cryptix.CertiFRI.Stark.Profile.verifyBytes_fixedActive' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Stark.Profile.verifyBytes_fixedActive

/-- info: 'Cryptix.CertiFRI.Stark.Profile.verifyBytes_zk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Stark.Profile.verifyBytes_zk

/-- info: 'Cryptix.CertiFRI.Stark.Profile.verifyBytes_covered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Stark.Profile.verifyBytes_covered

/--
info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_verifyBatchTensorMultiArityPrunedSpongeJBL_compact400KBBalanced_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_verifyBatchTensorMultiArityPrunedSpongeJBL_compact400KBBalanced_checked

/--
info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_verifyBatchTensorMultiArityPrunedSpongeJBL_ultraCompact400KBZk_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_verifyBatchTensorMultiArityPrunedSpongeJBL_ultraCompact400KBZk_checked

/--
info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_verifyBatchTensorMultiArityPrunedSpongeJBL_compact400KBBalanced_digest32_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_verifyBatchTensorMultiArityPrunedSpongeJBL_compact400KBBalanced_digest32_checked

/--
info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_verifyBatchTensorMultiArityPrunedSpongeJBL_ultraCompact400KBZk_digest32_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_verifyBatchTensorMultiArityPrunedSpongeJBL_ultraCompact400KBZk_digest32_checked

/--
info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_verifyBatchTensorPrunedSponge_ud160_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_verifyBatchTensorPrunedSponge_ud160_checked

/--
info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_verifyBatchTensorPrunedSponge_lookups_ud160_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_verifyBatchTensorPrunedSponge_lookups_ud160_checked

end Cryptix.CertiFRI.Audit128

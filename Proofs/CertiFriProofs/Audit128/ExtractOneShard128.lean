import CertiFriProofs.P3.GoldilocksExt3ExtractOneShard
import CertiFriProofs.P3.GoldilocksExt3ExtractOneShardMulti
import CertiFriProofs.P3.GoldilocksExt3ExtractOneShardField

/-!
# Axiom pins for straight-line extraction of the one-shard verifier with a generated key

* The selection by the openings: a member of the shard ball opens to the proof's values when the
  joint opening claims do not fail (`exists_opensTo_of_not_claimsFailJoint`), and the opened
  values refute the failure at the out-of-domain point (`not_circZFail_of_opensTo`); the
  separation of the stage-1 ball at the out-of-domain point (`fractionLE_zetaSeparates01`).
* The refined state functions and their round errors (`fractionLE_sdoomedTensorJ1O`,
  `fractionLE_sdoomedTensorMultiJ1O`).
* What a good log gives for an accepted one-shard batch (`verifyBatchTensorPrunedSpongeJ1O_good`,
  `verifyBatchTensorMultiArityPrunedSpongeJ1O_good`).
* The extractor reads the log only through its committed rows and the oracles that agree with it
  (`extractOneShard_congr`, `extractOneShardMulti_congr`); a field witness is a witness of the
  statement of one shard under the checks of integer balance (`statementWitness_of_fieldWitness`).
* Field-level knowledge soundness, binary folding (`knowledge_tensorFixed_field_unique_sq`,
  `knowledge_tensorFixed_unique_sq`, `knowledge_tensorFixed_sq`) and variable arity
  (`knowledge_tensorFixedMulti_field_unique_sq`, `knowledge_tensorFixedMulti_unique_sq`,
  `knowledge_tensorFixedMulti_sq`); the instances over the cubic extension of Goldilocks at `v6`
  and at the two `EP1` presets.
* The same for the field statement of one shard (`OneShardStatementHoldsField`), without key
  checks (`knowledge_tensorFixed_fieldWitness_unique_sq`,
  `knowledge_tensorFixedMulti_fieldWitness_unique_sq` and their instances).
-/

namespace CertiFri.Audit128.ExtractOneShard128

/-- info: 'CertiFri.Exec.Stark.exists_opensTo_of_not_claimsFailJoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.exists_opensTo_of_not_claimsFailJoint

/-- info: 'CertiFri.Exec.Stark.not_circZFail_of_opensTo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.not_circZFail_of_opensTo

/-- info: 'CertiFri.Exec.Stark.fractionLE_zetaSeparates01' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.fractionLE_zetaSeparates01

/-- info: 'CertiFri.Exec.Stark.fractionLE_sdoomedTensorJ1O' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.fractionLE_sdoomedTensorJ1O

/-- info: 'CertiFri.Exec.Stark.fractionLE_sdoomedTensorMultiJ1O' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.fractionLE_sdoomedTensorMultiJ1O

/-- info: 'CertiFri.Exec.Stark.verifyBatchTensorPrunedSpongeJ1O_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.verifyBatchTensorPrunedSpongeJ1O_good

/-- info: 'CertiFri.Exec.Stark.verifyBatchTensorMultiArityPrunedSpongeJ1O_good' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.verifyBatchTensorMultiArityPrunedSpongeJ1O_good

/-- info: 'CertiFri.Exec.Stark.extractOneShard_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.extractOneShard_congr

/-- info: 'CertiFri.Exec.Stark.extractOneShardMulti_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.extractOneShardMulti_congr

/-- info: 'CertiFri.Exec.Stark.statementWitness_of_fieldWitness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.statementWitness_of_fieldWitness

/-- info: 'CertiFri.Exec.Stark.knowledge_tensorFixed_field_unique_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.knowledge_tensorFixed_field_unique_sq

/-- info: 'CertiFri.Exec.Stark.knowledge_tensorFixed_unique_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.knowledge_tensorFixed_unique_sq

/-- info: 'CertiFri.Exec.Stark.knowledge_tensorFixed_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.knowledge_tensorFixed_sq

/-- info: 'CertiFri.Exec.Stark.knowledge_tensorFixedMulti_field_unique_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.knowledge_tensorFixedMulti_field_unique_sq

/-- info: 'CertiFri.Exec.Stark.knowledge_tensorFixedMulti_unique_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.knowledge_tensorFixedMulti_unique_sq

/-- info: 'CertiFri.Exec.Stark.knowledge_tensorFixedMulti_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.knowledge_tensorFixedMulti_sq

/-- info: 'CertiFri.P3.GoldilocksExt3.knowledge_tensorFixed_v6_569_field_unique_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.GoldilocksExt3.knowledge_tensorFixed_v6_569_field_unique_sq

/-- info: 'CertiFri.P3.GoldilocksExt3.knowledge_tensorFixed_v6_569_checked_unique_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.GoldilocksExt3.knowledge_tensorFixed_v6_569_checked_unique_sq

/-- info: 'CertiFri.P3.GoldilocksExt3.knowledge_tensorFixedMulti_compact400KBBalanced_field_unique_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.GoldilocksExt3.knowledge_tensorFixedMulti_compact400KBBalanced_field_unique_sq

/-- info: 'CertiFri.P3.GoldilocksExt3.knowledge_tensorFixedMulti_compact400KBBalanced_checked_unique_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.GoldilocksExt3.knowledge_tensorFixedMulti_compact400KBBalanced_checked_unique_sq

/-- info: 'CertiFri.P3.GoldilocksExt3.knowledge_tensorFixedMulti_ultraCompact400KBZk_field_unique_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.GoldilocksExt3.knowledge_tensorFixedMulti_ultraCompact400KBZk_field_unique_sq

/-- info: 'CertiFri.P3.GoldilocksExt3.knowledge_tensorFixedMulti_ultraCompact400KBZk_checked_unique_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.GoldilocksExt3.knowledge_tensorFixedMulti_ultraCompact400KBZk_checked_unique_sq

/-- info: 'CertiFri.Exec.Stark.knowledge_tensorFixed_fieldWitness_unique_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.knowledge_tensorFixed_fieldWitness_unique_sq

/-- info: 'CertiFri.Exec.Stark.knowledge_tensorFixedMulti_fieldWitness_unique_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.knowledge_tensorFixedMulti_fieldWitness_unique_sq

/-- info: 'CertiFri.P3.GoldilocksExt3.knowledge_tensorFixedField_v6_569_unique_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.GoldilocksExt3.knowledge_tensorFixedField_v6_569_unique_sq

/-- info: 'CertiFri.P3.GoldilocksExt3.knowledge_tensorFixedMultiField_compact400KBBalanced_unique_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.GoldilocksExt3.knowledge_tensorFixedMultiField_compact400KBBalanced_unique_sq

/-- info: 'CertiFri.P3.GoldilocksExt3.knowledge_tensorFixedMultiField_ultraCompact400KBZk_unique_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.GoldilocksExt3.knowledge_tensorFixedMultiField_ultraCompact400KBZk_unique_sq

end CertiFri.Audit128.ExtractOneShard128

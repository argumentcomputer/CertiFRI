import CertiFriProofs.P3.GoldilocksExt3ExtractOneShard
import CertiFriProofs.P3.GoldilocksExt3ExtractOneShardMulti
import CertiFriProofs.P3.GoldilocksExt3ExtractOneShardField
import CertiFriProofs.P3.VerifyBytesUnpinnedExtract
import CertiFriProofs.Exec.Stark.ExtractOneShardAllMulti
import CertiFriProofs.Exec.Stark.ExtractOneShardPlain
import CertiFriProofs.P3.VerifyBytesUnpinnedExtractMulti
import CertiFriProofs.P3.VerifyBytesUnpinnedExtractNoFixed
import CertiFriProofs.P3.VerifyBytesUnpinnedExtractPlain
import CertiFriProofs.Exec.Stark.ExtractOneShardBase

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
* Every member of the ball that opens to the proof is a witness in a good log
  (`knowledge_tensorFixed_all_sq`, `knowledge_tensorFixedMulti_all_sq`,
  `knowledge_tensorFixed_v6_569_all_sq`); the pieces of the byte-level lift: the out-of-domain
  point of the walk (`unpinned_walk_zeta`, `byteZeta_eq_zetaOfBatchTensor`), the commitments of an
  accepted batch are hash outputs (`commitOutputs_of_verifyBatchTensor`), the deterministic core
  (`extractedFieldValidBytesU_of_goodValid`).
* Byte-level knowledge soundness of the unpinned one-shard verifier for generated keys
  (`verifyBytes_oneShard_knowledge_v6_569_keyed_field`, without key checks;
  `verifyBytes_oneShard_knowledge_v6_569_keyed_unique`, `verifyBytes_oneShard_knowledge_v6_569_keyed`).
* The plain field statement of one shard (`knowledge_tensorFixed_fieldPlain_unique_sq`,
  `knowledge_tensorFixedMulti_fieldPlain_unique_sq`); variable-arity byte-level knowledge
  soundness at the two `EP1` presets (`verifyBytes_oneShard_knowledge_ep1{Balanced,UltraZk}_keyed*`)
  and its pieces.
* Base-field values: every member of the shard ball under base-field rows has base-field
  coefficients (`inShardBall_coeff_mem_base`), and the extraction is read off base-field tables
  (`knowledge_tensorFixed{,Multi}_fieldPlainBase_unique_sq`).
-/

namespace CertiFri.Audit128.ExtractOneShard128

/-- info: 'CertiFri.Exec.Stark.exists_opensTo_of_not_claimsFailJoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.Exec.Stark.exists_opensTo_of_not_claimsFailJoint

/-- info: 'CertiFri.Exec.Stark.not_circZFail_of_opensTo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.Exec.Stark.not_circZFail_of_opensTo

/-- info: 'CertiFri.Exec.Stark.fractionLE_zetaSeparates01' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.Exec.Stark.fractionLE_zetaSeparates01

/-- info: 'CertiFri.Exec.Stark.fractionLE_sdoomedTensorJ1O' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.Exec.Stark.fractionLE_sdoomedTensorJ1O

/-- info: 'CertiFri.Exec.Stark.fractionLE_sdoomedTensorMultiJ1O' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.Exec.Stark.fractionLE_sdoomedTensorMultiJ1O

/-- info: 'CertiFri.Exec.Stark.verifyBatchTensorPrunedSpongeJ1O_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.Exec.Stark.verifyBatchTensorPrunedSpongeJ1O_good

/-- info: 'CertiFri.Exec.Stark.verifyBatchTensorMultiArityPrunedSpongeJ1O_good' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.Exec.Stark.verifyBatchTensorMultiArityPrunedSpongeJ1O_good

/-- info: 'CertiFri.Exec.Stark.extractOneShard_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.Exec.Stark.extractOneShard_congr

/-- info: 'CertiFri.Exec.Stark.extractOneShardMulti_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.Exec.Stark.extractOneShardMulti_congr

/-- info: 'CertiFri.Exec.Stark.statementWitness_of_fieldWitness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.Exec.Stark.statementWitness_of_fieldWitness

/-- info: 'CertiFri.Exec.Stark.knowledge_tensorFixed_field_unique_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.Exec.Stark.knowledge_tensorFixed_field_unique_sq

/-- info: 'CertiFri.Exec.Stark.knowledge_tensorFixed_unique_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.Exec.Stark.knowledge_tensorFixed_unique_sq

/-- info: 'CertiFri.Exec.Stark.knowledge_tensorFixed_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.Exec.Stark.knowledge_tensorFixed_sq

/-- info: 'CertiFri.Exec.Stark.knowledge_tensorFixedMulti_field_unique_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.Exec.Stark.knowledge_tensorFixedMulti_field_unique_sq

/-- info: 'CertiFri.Exec.Stark.knowledge_tensorFixedMulti_unique_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.Exec.Stark.knowledge_tensorFixedMulti_unique_sq

/-- info: 'CertiFri.Exec.Stark.knowledge_tensorFixedMulti_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.Exec.Stark.knowledge_tensorFixedMulti_sq

/-- info: 'CertiFri.P3.GoldilocksExt3.knowledge_tensorFixed_v6_569_field_unique_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.GoldilocksExt3.knowledge_tensorFixed_v6_569_field_unique_sq

/-- info: 'CertiFri.P3.GoldilocksExt3.knowledge_tensorFixed_v6_569_checked_unique_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.GoldilocksExt3.knowledge_tensorFixed_v6_569_checked_unique_sq

/-- info: 'CertiFri.P3.GoldilocksExt3.knowledge_tensorFixedMulti_compact400KBBalanced_field_unique_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.GoldilocksExt3.knowledge_tensorFixedMulti_compact400KBBalanced_field_unique_sq

/-- info: 'CertiFri.P3.GoldilocksExt3.knowledge_tensorFixedMulti_compact400KBBalanced_checked_unique_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.GoldilocksExt3.knowledge_tensorFixedMulti_compact400KBBalanced_checked_unique_sq

/-- info: 'CertiFri.P3.GoldilocksExt3.knowledge_tensorFixedMulti_ultraCompact400KBZk_field_unique_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.GoldilocksExt3.knowledge_tensorFixedMulti_ultraCompact400KBZk_field_unique_sq

/-- info: 'CertiFri.P3.GoldilocksExt3.knowledge_tensorFixedMulti_ultraCompact400KBZk_checked_unique_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.GoldilocksExt3.knowledge_tensorFixedMulti_ultraCompact400KBZk_checked_unique_sq

/-- info: 'CertiFri.Exec.Stark.knowledge_tensorFixed_fieldWitness_unique_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.Exec.Stark.knowledge_tensorFixed_fieldWitness_unique_sq

/-- info: 'CertiFri.Exec.Stark.knowledge_tensorFixedMulti_fieldWitness_unique_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.Exec.Stark.knowledge_tensorFixedMulti_fieldWitness_unique_sq

/-- info: 'CertiFri.P3.GoldilocksExt3.knowledge_tensorFixedField_v6_569_unique_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.GoldilocksExt3.knowledge_tensorFixedField_v6_569_unique_sq

/-- info: 'CertiFri.P3.GoldilocksExt3.knowledge_tensorFixedMultiField_compact400KBBalanced_unique_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.GoldilocksExt3.knowledge_tensorFixedMultiField_compact400KBBalanced_unique_sq

/-- info: 'CertiFri.P3.GoldilocksExt3.knowledge_tensorFixedMultiField_ultraCompact400KBZk_unique_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.GoldilocksExt3.knowledge_tensorFixedMultiField_ultraCompact400KBZk_unique_sq

/-- info: 'CertiFri.Exec.Stark.knowledge_tensorFixed_all_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.Exec.Stark.knowledge_tensorFixed_all_sq

/-- info: 'CertiFri.Exec.Stark.knowledge_tensorFixedMulti_all_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.Exec.Stark.knowledge_tensorFixedMulti_all_sq

/-- info: 'CertiFri.P3.GoldilocksExt3.knowledge_tensorFixed_v6_569_all_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.GoldilocksExt3.knowledge_tensorFixed_v6_569_all_sq

/-- info: 'CertiFri.P3.UnpinnedWalkChals.unpinned_walk_zeta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.UnpinnedWalkChals.unpinned_walk_zeta

/-- info: 'CertiFri.P3.UnpinnedWalkChals.byteZeta_eq_zetaOfBatchTensor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.UnpinnedWalkChals.byteZeta_eq_zetaOfBatchTensor

/-- info: 'CertiFri.P3.CommitOutputs.commitOutputs_of_verifyBatchTensor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.CommitOutputs.commitOutputs_of_verifyBatchTensor

/-- info: 'CertiFri.P3.VerifyBytesUnpinnedExtract.extractedFieldValidBytesU_of_goodValid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesUnpinnedExtract.extractedFieldValidBytesU_of_goodValid

/-- info: 'CertiFri.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_v6_569_keyed_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_v6_569_keyed_unique

/-- info: 'CertiFri.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_v6_569_keyed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_v6_569_keyed

/-- info: 'CertiFri.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_v6_569_keyed_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_v6_569_keyed_field

/-- info: 'CertiFri.Exec.Stark.knowledge_tensorFixed_fieldPlain_unique_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.Exec.Stark.knowledge_tensorFixed_fieldPlain_unique_sq

/-- info: 'CertiFri.Exec.Stark.knowledge_tensorFixedMulti_fieldPlain_unique_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.Exec.Stark.knowledge_tensorFixedMulti_fieldPlain_unique_sq

/-- info: 'CertiFri.P3.GoldilocksExt3.knowledge_tensorFixedMulti_compact400KBBalanced_all_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.GoldilocksExt3.knowledge_tensorFixedMulti_compact400KBBalanced_all_sq

/-- info: 'CertiFri.P3.GoldilocksExt3.knowledge_tensorFixedMulti_ultraCompact400KBZk_all_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.GoldilocksExt3.knowledge_tensorFixedMulti_ultraCompact400KBZk_all_sq

/-- info: 'CertiFri.P3.UnpinnedWalkChals.byteZeta_eq_zetaOfBatchTensorMulti' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.UnpinnedWalkChals.byteZeta_eq_zetaOfBatchTensorMulti

/-- info: 'CertiFri.P3.CommitOutputs.commitOutputs_of_verifyBatchTensorMultiArity_of_getElem?' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.CommitOutputs.commitOutputs_of_verifyBatchTensorMultiArity_of_getElem?

/-- info: 'CertiFri.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Balanced_keyed_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Balanced_keyed_field

/-- info: 'CertiFri.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Balanced_keyed_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Balanced_keyed_unique

/-- info: 'CertiFri.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Balanced_keyed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Balanced_keyed

/-- info: 'CertiFri.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1UltraZk_keyed_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1UltraZk_keyed_field

/-- info: 'CertiFri.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1UltraZk_keyed_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1UltraZk_keyed_unique

/-- info: 'CertiFri.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1UltraZk_keyed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1UltraZk_keyed

/-- info: 'CertiFri.P3.GoldilocksExt3.knowledge_tensorFixedMulti_compact400KBFast_all_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.GoldilocksExt3.knowledge_tensorFixedMulti_compact400KBFast_all_sq

/-- info: 'CertiFri.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Fast_keyed_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Fast_keyed_field

/-- info: 'CertiFri.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Fast_keyed_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Fast_keyed_unique

/-- info: 'CertiFri.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Fast_keyed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Fast_keyed

/-- info: 'CertiFri.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_v6_569_noFixed_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_v6_569_noFixed_field

/-- info: 'CertiFri.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Balanced_noFixed_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Balanced_noFixed_field

/-- info: 'CertiFri.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1UltraZk_noFixed_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1UltraZk_noFixed_field

/-- info: 'CertiFri.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Fast_noFixed_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Fast_noFixed_field

/-- info: 'CertiFri.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_v6_569_keyed_plain_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_v6_569_keyed_plain_field

/-- info: 'CertiFri.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_v6_569_noFixed_plain_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_v6_569_noFixed_plain_field

/-- info: 'CertiFri.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Balanced_keyed_plain_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Balanced_keyed_plain_field

/-- info: 'CertiFri.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Balanced_noFixed_plain_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Balanced_noFixed_plain_field

/-- info: 'CertiFri.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1UltraZk_keyed_plain_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1UltraZk_keyed_plain_field

/-- info: 'CertiFri.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1UltraZk_noFixed_plain_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1UltraZk_noFixed_plain_field

/-- info: 'CertiFri.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Fast_keyed_plain_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Fast_keyed_plain_field

/-- info: 'CertiFri.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Fast_noFixed_plain_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Fast_noFixed_plain_field

/-- info: 'CertiFri.Exec.Stark.inShardBall_coeff_mem_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.Exec.Stark.inShardBall_coeff_mem_base

/-- info: 'CertiFri.Exec.Stark.tuplesBase_oneShardTuple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.Exec.Stark.tuplesBase_oneShardTuple

/-- info: 'CertiFri.Exec.Stark.knowledge_tensorFixed_fieldPlainBase_unique_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.Exec.Stark.knowledge_tensorFixed_fieldPlainBase_unique_sq

/-- info: 'CertiFri.Exec.Stark.knowledge_tensorFixedMulti_fieldPlainBase_unique_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.Exec.Stark.knowledge_tensorFixedMulti_fieldPlainBase_unique_sq

end CertiFri.Audit128.ExtractOneShard128

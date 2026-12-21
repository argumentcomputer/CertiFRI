import CertiFriProofs.Exec.Stark.StatementFieldTrim
import CertiFriProofs.Exec.Stark.PrefixChannels
import CertiFriProofs.P3.VerifyBytesPinnedKeyedField
import CertiFriProofs.P3.VerifyBytesPinnedNoFixedField
import CertiFriProofs.Exec.Stark.StatementFieldExact

/-!
# Axiom pins for the field-balance theorems

Pins (via `#guard_msgs` on `#print axioms`) the axioms of the theorems whose conclusion is
lookup balance in the field, with no channel check on the key or the statement:

1. the byte-level soundness theorems for generated keys and for keys without fixed traces, plain
   forms included (`P3/VerifyBytesPinnedKeyedField.lean`, `P3/VerifyBytesPinnedNoFixedField.lean`),
   and the theorems below them (`Exec/Stark/SoundnessPinnedFixedField.lean`,
   `P3/GoldilocksExt3PinnedFixedField.lean`);
2. the statements and their relations (`Exec/Stark/StatementField.lean`): the plain statement,
   the integer statement under the channel checks (`toInt`), counting by fingerprint polynomial;
3. messages up to trailing zeros (`Exec/Stark/TrailingZeros.lean`,
   `Exec/Stark/StatementFieldTrim.lean`, `Exec/Stark/PrefixChannels.lean`);
4. exact messages for separated signatures (`Exec/Stark/BalanceExact.lean`,
   `Exec/Stark/StatementFieldExact.lean`).

Every pinned theorem depends on at most `propext`, `Classical.choice` and `Quot.sound`. The
hypotheses of the byte-level theorems and of the counting corollaries are evaluated on the
`pinned_three_shard` fixture in `CertiFriTest/Stark/FieldBalanceHypotheses.lean`.
-/

namespace CertiFri.Audit128

/--
info: 'CertiFri.P3.VerifyBytesPinnedKeyed.verifyBytesPinned_soundness_v6_569_keyed_field' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesPinnedKeyed.verifyBytesPinned_soundness_v6_569_keyed_field

/--
info: 'CertiFri.P3.VerifyBytesPinnedKeyed.verifyBytesPinned_soundness_v6_569_keyed_checked_field' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesPinnedKeyed.verifyBytesPinned_soundness_v6_569_keyed_checked_field

/--
info: 'CertiFri.P3.VerifyBytesPinnedKeyed.verifyBytesPinned_soundness_v6_569_keyed_plain_field' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesPinnedKeyed.verifyBytesPinned_soundness_v6_569_keyed_plain_field

/--
info: 'CertiFri.P3.VerifyBytesPinnedNoFixed.batchStatementHoldsField_of_not_violates' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesPinnedNoFixed.batchStatementHoldsField_of_not_violates

/--
info: 'CertiFri.P3.VerifyBytesPinnedNoFixed.verifyBytesPinned_soundness_v6_569_noFixed_field' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesPinnedNoFixed.verifyBytesPinned_soundness_v6_569_noFixed_field

/--
info: 'CertiFri.P3.VerifyBytesPinnedNoFixed.verifyBytesPinned_soundness_v6_569_noFixed_plain_field' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesPinnedNoFixed.verifyBytesPinned_soundness_v6_569_noFixed_plain_field

/--
info: 'CertiFri.Exec.Stark.soundness_pinnedFixedField_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.Exec.Stark.soundness_pinnedFixedField_sq

/--
info: 'CertiFri.P3.GoldilocksExt3.soundness_pinnedFixedField_v6_569_checked_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.GoldilocksExt3.soundness_pinnedFixedField_v6_569_checked_sq

/--
info: 'CertiFri.Exec.Stark.senderBound_of_not_circCFail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.Exec.Stark.senderBound_of_not_circCFail

/--
info: 'CertiFri.Exec.Stark.FieldWitness.plain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.Exec.Stark.FieldWitness.plain

/--
info: 'CertiFri.Exec.Stark.BatchStatementHoldsField.plain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.Exec.Stark.BatchStatementHoldsField.plain

/--
info: 'CertiFri.Exec.Stark.FieldWitness.toInt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.Exec.Stark.FieldWitness.toInt

/--
info: 'CertiFri.Exec.Stark.BatchStatementHoldsField.toInt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.Exec.Stark.BatchStatementHoldsField.toInt

/--
info: 'CertiFri.Exec.Stark.FieldWitness.tableBalanceFp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.Exec.Stark.FieldWitness.tableBalanceFp

/--
info: 'CertiFri.Exec.Stark.FieldWitnessPlain.tableBalanceFp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.Exec.Stark.FieldWitnessPlain.tableBalanceFp

/--
info: 'CertiFri.Exec.Stark.FieldWitness.intBalancedTrim' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.Exec.Stark.FieldWitness.intBalancedTrim

/--
info: 'CertiFri.Exec.Stark.FieldWitnessPlain.intBalancedTrim' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.Exec.Stark.FieldWitnessPlain.intBalancedTrim

/--
info: 'CertiFri.Stark.Model.messagesUnitOk_of_statementOk' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.Stark.Model.messagesUnitOk_of_statementOk

/--
info: 'CertiFri.Stark.Model.hornerPoly_trimZeros' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.Stark.Model.hornerPoly_trimZeros

/--
info: 'CertiFri.Stark.Model.hornerPoly_eq_iff_trimZeros_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.Stark.Model.hornerPoly_eq_iff_trimZeros_eq

/--
info: 'CertiFri.Stark.Model.eq_append_zeros_of_hornerPoly_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.Stark.Model.eq_append_zeros_of_hornerPoly_eq

/--
info: 'CertiFri.Stark.Model.TableBalanceBy.congr_key' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.Stark.Model.TableBalanceBy.congr_key

/--
info: 'CertiFri.Stark.Model.TableBalanceBy.trimZeros_of_hornerPoly' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.Stark.Model.TableBalanceBy.trimZeros_of_hornerPoly

/--
info: 'CertiFri.Stark.Model.TableBalanceBy.exists_intBalanced_trim' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.Stark.Model.TableBalanceBy.exists_intBalanced_trim

/--
info: 'CertiFri.Stark.Model.trimZeros_append_replicate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.Stark.Model.trimZeros_append_replicate

/--
info: 'CertiFri.Stark.Model.eq_of_trimZeros_eq_of_length_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.Stark.Model.eq_of_trimZeros_eq_of_length_eq


/--
info: 'CertiFri.Stark.Model.eq_of_sigSep' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.Stark.Model.eq_of_sigSep

/--
info: 'CertiFri.Stark.Model.exact_of_tableBalanceFp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.Stark.Model.exact_of_tableBalanceFp

/--
info: 'CertiFri.Stark.Model.tableBalanceBy_id_of_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.Stark.Model.tableBalanceBy_id_of_exact

/--
info: 'CertiFri.Exec.Stark.matchesSig_batchItemsJT' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.Exec.Stark.matchesSig_batchItemsJT

/--
info: 'CertiFri.Exec.Stark.tableBalanceBy_id_batchItemsJT' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.Exec.Stark.tableBalanceBy_id_batchItemsJT

/--
info: 'CertiFri.Exec.Stark.exact_lookup_of_tableBalanceFp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.Exec.Stark.exact_lookup_of_tableBalanceFp

/--
info: 'CertiFri.Exec.Stark.FieldWitness.tableBalanceExact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.Exec.Stark.FieldWitness.tableBalanceExact

/--
info: 'CertiFri.Exec.Stark.FieldWitness.exactLookup' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.Exec.Stark.FieldWitness.exactLookup

end CertiFri.Audit128

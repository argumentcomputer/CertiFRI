import CryptixProofs.CertiFRI.Exec.Stark.StatementFieldTrim
import CryptixProofs.CertiFRI.Exec.Stark.PrefixChannels
import CryptixProofs.CertiFRI.P3.VerifyBytesPinnedKeyedField
import CryptixProofs.CertiFRI.P3.VerifyBytesPinnedNoFixedField
import CryptixProofs.CertiFRI.Exec.Stark.StatementFieldExact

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
`pinned_three_shard` fixture in `CryptixTest/CertiFRI/Stark/FieldBalanceHypotheses.lean`.
-/

namespace Cryptix.CertiFRI.Audit128

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedKeyed.verifyBytesPinned_soundness_v6_569_keyed_field' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedKeyed.verifyBytesPinned_soundness_v6_569_keyed_field

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedKeyed.verifyBytesPinned_soundness_v6_569_keyed_checked_field' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedKeyed.verifyBytesPinned_soundness_v6_569_keyed_checked_field

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedKeyed.verifyBytesPinned_soundness_v6_569_keyed_plain_field' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedKeyed.verifyBytesPinned_soundness_v6_569_keyed_plain_field

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedNoFixed.batchStatementHoldsField_of_not_violates' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedNoFixed.batchStatementHoldsField_of_not_violates

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedNoFixed.verifyBytesPinned_soundness_v6_569_noFixed_field' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedNoFixed.verifyBytesPinned_soundness_v6_569_noFixed_field

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedNoFixed.verifyBytesPinned_soundness_v6_569_noFixed_plain_field' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedNoFixed.verifyBytesPinned_soundness_v6_569_noFixed_plain_field

/--
info: 'Cryptix.CertiFRI.Exec.Stark.soundness_pinnedFixedField_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.Exec.Stark.soundness_pinnedFixedField_sq

/--
info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_pinnedFixedField_v6_569_checked_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_pinnedFixedField_v6_569_checked_sq

/--
info: 'Cryptix.CertiFRI.Exec.Stark.senderBound_of_not_circCFail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.Exec.Stark.senderBound_of_not_circCFail

/--
info: 'Cryptix.CertiFRI.Exec.Stark.FieldWitness.plain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.Exec.Stark.FieldWitness.plain

/--
info: 'Cryptix.CertiFRI.Exec.Stark.BatchStatementHoldsField.plain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.Exec.Stark.BatchStatementHoldsField.plain

/--
info: 'Cryptix.CertiFRI.Exec.Stark.FieldWitness.toInt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.Exec.Stark.FieldWitness.toInt

/--
info: 'Cryptix.CertiFRI.Exec.Stark.BatchStatementHoldsField.toInt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.Exec.Stark.BatchStatementHoldsField.toInt

/--
info: 'Cryptix.CertiFRI.Exec.Stark.FieldWitness.tableBalanceFp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.Exec.Stark.FieldWitness.tableBalanceFp

/--
info: 'Cryptix.CertiFRI.Exec.Stark.FieldWitnessPlain.tableBalanceFp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.Exec.Stark.FieldWitnessPlain.tableBalanceFp

/--
info: 'Cryptix.CertiFRI.Exec.Stark.FieldWitness.intBalancedTrim' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.Exec.Stark.FieldWitness.intBalancedTrim

/--
info: 'Cryptix.CertiFRI.Exec.Stark.FieldWitnessPlain.intBalancedTrim' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.Exec.Stark.FieldWitnessPlain.intBalancedTrim

/--
info: 'Cryptix.CertiFRI.Stark.Model.messagesUnitOk_of_statementOk' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.Stark.Model.messagesUnitOk_of_statementOk

/--
info: 'Cryptix.CertiFRI.Stark.Model.hornerPoly_trimZeros' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.Stark.Model.hornerPoly_trimZeros

/--
info: 'Cryptix.CertiFRI.Stark.Model.hornerPoly_eq_iff_trimZeros_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.Stark.Model.hornerPoly_eq_iff_trimZeros_eq

/--
info: 'Cryptix.CertiFRI.Stark.Model.eq_append_zeros_of_hornerPoly_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.Stark.Model.eq_append_zeros_of_hornerPoly_eq

/--
info: 'Cryptix.CertiFRI.Stark.Model.TableBalanceBy.congr_key' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.Stark.Model.TableBalanceBy.congr_key

/--
info: 'Cryptix.CertiFRI.Stark.Model.TableBalanceBy.trimZeros_of_hornerPoly' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.Stark.Model.TableBalanceBy.trimZeros_of_hornerPoly

/--
info: 'Cryptix.CertiFRI.Stark.Model.TableBalanceBy.exists_intBalanced_trim' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.Stark.Model.TableBalanceBy.exists_intBalanced_trim

/--
info: 'Cryptix.CertiFRI.Stark.Model.trimZeros_append_replicate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.Stark.Model.trimZeros_append_replicate

/--
info: 'Cryptix.CertiFRI.Stark.Model.eq_of_trimZeros_eq_of_length_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.Stark.Model.eq_of_trimZeros_eq_of_length_eq


/--
info: 'Cryptix.CertiFRI.Stark.Model.eq_of_sigSep' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.Stark.Model.eq_of_sigSep

/--
info: 'Cryptix.CertiFRI.Stark.Model.exact_of_tableBalanceFp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.Stark.Model.exact_of_tableBalanceFp

/--
info: 'Cryptix.CertiFRI.Stark.Model.tableBalanceBy_id_of_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.Stark.Model.tableBalanceBy_id_of_exact

/--
info: 'Cryptix.CertiFRI.Exec.Stark.matchesSig_batchItemsJT' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.Exec.Stark.matchesSig_batchItemsJT

/--
info: 'Cryptix.CertiFRI.Exec.Stark.tableBalanceBy_id_batchItemsJT' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.Exec.Stark.tableBalanceBy_id_batchItemsJT

/--
info: 'Cryptix.CertiFRI.Exec.Stark.exact_lookup_of_tableBalanceFp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.Exec.Stark.exact_lookup_of_tableBalanceFp

/--
info: 'Cryptix.CertiFRI.Exec.Stark.FieldWitness.tableBalanceExact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.Exec.Stark.FieldWitness.tableBalanceExact

/--
info: 'Cryptix.CertiFRI.Exec.Stark.FieldWitness.exactLookup' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.Exec.Stark.FieldWitness.exactLookup

end Cryptix.CertiFRI.Audit128

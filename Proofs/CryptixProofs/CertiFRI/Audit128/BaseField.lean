import CryptixProofs.CertiFRI.P3.VerifyBytesPinnedBaseImported
import CryptixProofs.CertiFRI.P3.VerifyBytesPinnedBaseNoFixed
import CryptixProofs.CertiFRI.Exec.Stark.BaseFieldBall

/-!
# Axiom pins for the base-field theorems

Pins (via `#guard_msgs` on `#print axioms`) the axioms of the theorems whose statements have
base-field traces:

1. the Johnson ball around a base-valued word, and the trace heights of an accepted batch
   (`Exec/Stark/BaseField.lean`), and their forms for any family of ball members
   (`Exec/Stark/BaseFieldBall.lean`);
2. the statements with base-field tuples and tables and their relations
   (`Exec/Stark/BaseFieldStatement.lean`);
3. the soundness theorems for them: the field-level theorem
   (`Exec/Stark/SoundnessPinnedFixedBase.lean`), its Goldilocks instance
   (`P3/GoldilocksExt3PinnedFixedBase.lean`), the byte-level theorems for generated keys
   (`P3/VerifyBytesPinnedBaseKeyed.lean`) and for keys without fixed traces
   (`P3/VerifyBytesPinnedBaseNoFixed.lean`), and the theorem for an imported key
   (`P3/VerifyBytesPinnedBaseImported.lean`).

Every pinned theorem depends on at most `propext`, `Classical.choice` and `Quot.sound`.
-/

namespace Cryptix.CertiFRI.Audit128

/--
info: 'Cryptix.CertiFRI.Exec.Stark.coeff_mem_subfield_of_eval_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.Exec.Stark.coeff_mem_subfield_of_eval_mem

/--
info: 'Cryptix.CertiFRI.Exec.Stark.circWord_baseRows_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.Exec.Stark.circWord_baseRows_mem

/--
info: 'Cryptix.CertiFRI.Exec.Stark.coeff_mem_base_of_agree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.Exec.Stark.coeff_mem_base_of_agree

/--
info: 'Cryptix.CertiFRI.Exec.Stark.inBall_coeff_mem_base' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.Exec.Stark.inBall_coeff_mem_base

/--
info: 'Cryptix.CertiFRI.Exec.Stark.twoAdic_of_verifyBatchPinned' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.Exec.Stark.twoAdic_of_verifyBatchPinned

/--
info: 'Cryptix.CertiFRI.Exec.Stark.exists_stageOneTables' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.Exec.Stark.exists_stageOneTables

/--
info: 'Cryptix.CertiFRI.Exec.Stark.FieldWitness.toIntWitness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.Exec.Stark.FieldWitness.toIntWitness

/--
info: 'Cryptix.CertiFRI.Exec.Stark.BatchStatementHoldsFieldBase.toInt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.Exec.Stark.BatchStatementHoldsFieldBase.toInt

/--
info: 'Cryptix.CertiFRI.Exec.Stark.IntWitness.plain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.Exec.Stark.IntWitness.plain

/--
info: 'Cryptix.CertiFRI.Exec.Stark.BatchStatementHoldsBase.plainBase' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.Exec.Stark.BatchStatementHoldsBase.plainBase

/--
info: 'Cryptix.CertiFRI.Exec.Stark.BatchStatementHoldsFieldBase.plainBase' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.Exec.Stark.BatchStatementHoldsFieldBase.plainBase

/--
info: 'Cryptix.CertiFRI.Exec.Stark.soundness_pinnedFixedFieldBase_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.Exec.Stark.soundness_pinnedFixedFieldBase_sq

/--
info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_pinnedFixedFieldBase_v6_569_checked_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_pinnedFixedFieldBase_v6_569_checked_sq

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedKeyed.twoAdic_of_verifyBytesPinnedOf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedKeyed.twoAdic_of_verifyBytesPinnedOf

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedKeyed.verifyBytesPinned_soundness_v6_569_keyed_field_base' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedKeyed.verifyBytesPinned_soundness_v6_569_keyed_field_base

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedKeyed.verifyBytesPinned_soundness_v6_569_keyed_checked_field_base' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedKeyed.verifyBytesPinned_soundness_v6_569_keyed_checked_field_base

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedKeyed.verifyBytesPinned_soundness_v6_569_keyed_plain_field_base' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedKeyed.verifyBytesPinned_soundness_v6_569_keyed_plain_field_base

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedKeyed.verifyBytesPinned_soundness_v6_569_keyed_base' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedKeyed.verifyBytesPinned_soundness_v6_569_keyed_base

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedKeyed.verifyBytesPinned_soundness_v6_569_keyed_checked_base' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedKeyed.verifyBytesPinned_soundness_v6_569_keyed_checked_base

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedKeyed.verifyBytesPinned_soundness_v6_569_keyed_plain_base' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedKeyed.verifyBytesPinned_soundness_v6_569_keyed_plain_base

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedNoFixed.batchStatementHoldsFieldBase_of_not_violates' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedNoFixed.batchStatementHoldsFieldBase_of_not_violates

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedNoFixed.verifyBytesPinned_soundness_v6_569_noFixed_field_base' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedNoFixed.verifyBytesPinned_soundness_v6_569_noFixed_field_base

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedNoFixed.verifyBytesPinned_soundness_v6_569_noFixed_plain_field_base' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedNoFixed.verifyBytesPinned_soundness_v6_569_noFixed_plain_field_base

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedNoFixed.verifyBytesPinned_soundness_v6_569_noFixed_base' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedNoFixed.verifyBytesPinned_soundness_v6_569_noFixed_base

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedNoFixed.verifyBytesPinned_soundness_v6_569_noFixed_plain_base' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedNoFixed.verifyBytesPinned_soundness_v6_569_noFixed_plain_base

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedImported.verifyBytesPinned_soundness_v6_569_imported_plain_base' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedImported.verifyBytesPinned_soundness_v6_569_imported_plain_base

/--
info: 'Cryptix.CertiFRI.Exec.Stark.inBall1_coeff_mem_base' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.Exec.Stark.inBall1_coeff_mem_base

/--
info: 'Cryptix.CertiFRI.Exec.Stark.tuplesBase_of_inBall' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.Exec.Stark.tuplesBase_of_inBall

/--
info: 'Cryptix.CertiFRI.Exec.Stark.tuplesBase_of_inBall1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.Exec.Stark.tuplesBase_of_inBall1

/--
info: 'Cryptix.CertiFRI.Exec.Stark.twoAdic_of_verifyClaimsFromTensor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.Exec.Stark.twoAdic_of_verifyClaimsFromTensor

/--
info: 'Cryptix.CertiFRI.Exec.Stark.twoAdic_of_verifyClaimsFromTensorMultiArity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.Exec.Stark.twoAdic_of_verifyClaimsFromTensorMultiArity

end Cryptix.CertiFRI.Audit128

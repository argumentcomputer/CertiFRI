import CertiFriProofs.Theory.Stark.BalanceWeight
import CertiFriProofs.Theory.Stark.MultiplicityWeight
import CertiFriProofs.Exec.Stark.BalanceIntBatch

/-!
# Axiom pins for integer balance

Pins (via `#guard_msgs` on `#print axioms`) the axioms of the theorems that
turn balance of the lookup messages in the field into balance over the
integers and into equal multisets of messages sent and received:

1. integer lifts of multiplicities and their weights (`BalanceWeight.lean`);
2. bounded multiplicities of a circuit, the syntactic bound and its check, and
   the weight of the messages of a batch (`MultiplicityWeight.lean`);
3. the corollaries for the lookup messages of a preamble and of an accepted
   batch (`Exec/Stark/BalanceIntBatch.lean`).

Every pinned theorem depends on at most `propext`, `Classical.choice` and
`Quot.sound`.
-/

namespace CertiFri.Audit128

/-! ## Weights and fingerprints -/

/-- info: 'CertiFri.Stark.Model.sum_natAbs_flatMap_le' depends on axioms: [propext] -/
#guard_msgs in
#print axioms CertiFri.Stark.Model.sum_natAbs_flatMap_le

/-- info: 'CertiFri.Stark.Model.sum_natAbs_le_length_mul' depends on axioms: [propext] -/
#guard_msgs in
#print axioms CertiFri.Stark.Model.sum_natAbs_le_length_mul

/-- info: 'CertiFri.Stark.Model.IntLift.append' depends on axioms: [propext] -/
#guard_msgs in
#print axioms CertiFri.Stark.Model.IntLift.append

/-- info: 'CertiFri.Stark.Model.intLift_flatMap' depends on axioms: [propext] -/
#guard_msgs in
#print axioms CertiFri.Stark.Model.intLift_flatMap

/-- info: 'CertiFri.Stark.Model.intLift_flatMap_const' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Stark.Model.intLift_flatMap_const

/-- info: 'CertiFri.Stark.Model.intLift_of_forall' depends on axioms: [propext] -/
#guard_msgs in
#print axioms CertiFri.Stark.Model.intLift_of_forall

/--
info: 'CertiFri.Stark.Model.intBalancedBy_of_fieldBalancedBy' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CertiFri.Stark.Model.intBalancedBy_of_fieldBalancedBy

/--
info: 'CertiFri.Stark.Model.intBalancedBy_id_of_injOn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CertiFri.Stark.Model.intBalancedBy_id_of_injOn

/--
info: 'CertiFri.Stark.Model.sent_eq_received' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CertiFri.Stark.Model.sent_eq_received

/--
info: 'CertiFri.Stark.Model.hornerPoly_inj_of_length_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CertiFri.Stark.Model.hornerPoly_inj_of_length_eq

/--
info: 'CertiFri.Stark.Model.hornerPoly_inj_of_hasArity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CertiFri.Stark.Model.hornerPoly_inj_of_hasArity

/-! ## Multiplicities of a circuit and weight of a batch -/

/--
info: 'CertiFri.Stark.Model.getD_sweep_lift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CertiFri.Stark.Model.getD_sweep_lift

/--
info: 'CertiFri.Stark.Circuit.multBoundedAt_of_multWeightOk' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CertiFri.Stark.Circuit.multBoundedAt_of_multWeightOk

/--
info: 'CertiFri.Stark.Circuit.multiplicityBounded_of_multWeightOk' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CertiFri.Stark.Circuit.multiplicityBounded_of_multWeightOk

/-- info: 'CertiFri.Stark.Model.intLift_circuitMsgs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Stark.Model.intLift_circuitMsgs

/--
info: 'CertiFri.Stark.Model.intLift_shardMsgs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CertiFri.Stark.Model.intLift_shardMsgs

/--
info: 'CertiFri.Stark.Model.intLift_batchMsgs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CertiFri.Stark.Model.intLift_batchMsgs

/--
info: 'CertiFri.Stark.Model.intLift_batchMsgs_of_bounded' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CertiFri.Stark.Model.intLift_batchMsgs_of_bounded

/-- info: 'CertiFri.Stark.Model.batchWeight_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Stark.Model.batchWeight_eq

/-! ## Integer balance of the lookup messages -/

/--
info: 'CertiFri.Stark.Model.fieldBalancedBy_of_balanced' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CertiFri.Stark.Model.fieldBalancedBy_of_balanced

/--
info: 'CertiFri.Stark.Model.intBalancedBy_of_balanced' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CertiFri.Stark.Model.intBalancedBy_of_balanced

/--
info: 'CertiFri.Stark.Model.sent_eq_received_of_balanced' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CertiFri.Stark.Model.sent_eq_received_of_balanced

/--
info: 'CertiFri.Stark.Model.sent_eq_received_of_balanced_of_hasArity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CertiFri.Stark.Model.sent_eq_received_of_balanced_of_hasArity

/--
info: 'CertiFri.Exec.Stark.allItems_eq_batchMsgs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.allItems_eq_batchMsgs

/--
info: 'CertiFri.Exec.Stark.intLift_allItems' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.intLift_allItems

/--
info: 'CertiFri.Exec.Stark.intLift_allItems_of_bounded' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.intLift_allItems_of_bounded

/--
info: 'CertiFri.Exec.Stark.intBalanced_allItems' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.intBalanced_allItems

/--
info: 'CertiFri.Exec.Stark.sent_eq_received_allItems' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.sent_eq_received_allItems

/--
info: 'CertiFri.Exec.Stark.sent_eq_received_of_batchLookupsBalanced' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.sent_eq_received_of_batchLookupsBalanced

end CertiFri.Audit128

import CryptixProofs.CertiFRI.Theory.Stark.BalanceWeight
import CryptixProofs.CertiFRI.Theory.Stark.MultiplicityWeight
import CryptixProofs.CertiFRI.Exec.Stark.BalanceIntBatch
import CryptixProofs.CertiFRI.Exec.Stark.BalanceReceiverBatch

/-!
# Axiom pins for integer balance

Pins (via `#guard_msgs` on `#print axioms`) the axioms of the theorems that
turn balance of the lookup messages in the field into balance over the
integers and into equal multisets of messages sent and received:

1. integer lifts of multiplicities and their weights (`BalanceWeight.lean`);
2. bounded multiplicities of a circuit, the syntactic bound and its check, and
   the weight of the messages of a batch (`MultiplicityWeight.lean`);
3. the corollaries for the lookup messages of a preamble and of an accepted
   batch (`Exec/Stark/BalanceIntBatch.lean`);
4. table balance against receivers with unbounded multiplicities
   (`BalanceReceiver.lean`), the classification of lookups into senders and
   receivers (`LookupRoles.lean`), booleanity from the constraints
   (`Booleanity.lean`), the arity check (`ChannelArity.lean`), the check of a
   fixed table (`FixedTable.lean`), and their corollaries for a preamble, an
   accepted batch and a tuple of the Johnson ball
   (`Exec/Stark/BalanceReceiverBatch.lean`).

Every pinned theorem depends on at most `propext`, `Classical.choice` and
`Quot.sound`.
-/

namespace Cryptix.CertiFRI.Audit128

/-! ## Weights and fingerprints -/

/-- info: 'Cryptix.CertiFRI.Stark.Model.sum_natAbs_flatMap_le' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Stark.Model.sum_natAbs_flatMap_le

/-- info: 'Cryptix.CertiFRI.Stark.Model.sum_natAbs_le_length_mul' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Stark.Model.sum_natAbs_le_length_mul

/-- info: 'Cryptix.CertiFRI.Stark.Model.IntLift.append' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Stark.Model.IntLift.append

/-- info: 'Cryptix.CertiFRI.Stark.Model.intLift_flatMap' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Stark.Model.intLift_flatMap

/-- info: 'Cryptix.CertiFRI.Stark.Model.intLift_flatMap_const' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Stark.Model.intLift_flatMap_const

/-- info: 'Cryptix.CertiFRI.Stark.Model.intLift_of_forall' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Stark.Model.intLift_of_forall

/--
info: 'Cryptix.CertiFRI.Stark.Model.intBalancedBy_of_fieldBalancedBy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Stark.Model.intBalancedBy_of_fieldBalancedBy

/--
info: 'Cryptix.CertiFRI.Stark.Model.intBalancedBy_id_of_injOn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Stark.Model.intBalancedBy_id_of_injOn

/--
info: 'Cryptix.CertiFRI.Stark.Model.sent_eq_received' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Stark.Model.sent_eq_received

/--
info: 'Cryptix.CertiFRI.Stark.Model.hornerPoly_inj_of_length_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Stark.Model.hornerPoly_inj_of_length_eq

/--
info: 'Cryptix.CertiFRI.Stark.Model.hornerPoly_inj_of_hasArity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Stark.Model.hornerPoly_inj_of_hasArity

/-! ## Multiplicities of a circuit and weight of a batch -/

/--
info: 'Cryptix.CertiFRI.Stark.Model.getD_sweep_lift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Stark.Model.getD_sweep_lift

/--
info: 'Cryptix.CertiFRI.Stark.Circuit.multBoundedAt_of_multWeightOk' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Stark.Circuit.multBoundedAt_of_multWeightOk

/--
info: 'Cryptix.CertiFRI.Stark.Circuit.multiplicityBounded_of_multWeightOk' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Stark.Circuit.multiplicityBounded_of_multWeightOk

/-- info: 'Cryptix.CertiFRI.Stark.Model.intLift_circuitMsgs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Stark.Model.intLift_circuitMsgs

/--
info: 'Cryptix.CertiFRI.Stark.Model.intLift_shardMsgs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Stark.Model.intLift_shardMsgs

/--
info: 'Cryptix.CertiFRI.Stark.Model.intLift_batchMsgs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Stark.Model.intLift_batchMsgs

/--
info: 'Cryptix.CertiFRI.Stark.Model.intLift_batchMsgs_of_bounded' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Stark.Model.intLift_batchMsgs_of_bounded

/-- info: 'Cryptix.CertiFRI.Stark.Model.batchWeight_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Stark.Model.batchWeight_eq

/-! ## Integer balance of the lookup messages -/

/--
info: 'Cryptix.CertiFRI.Stark.Model.fieldBalancedBy_of_balanced' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Stark.Model.fieldBalancedBy_of_balanced

/--
info: 'Cryptix.CertiFRI.Stark.Model.intBalancedBy_of_balanced' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Stark.Model.intBalancedBy_of_balanced

/--
info: 'Cryptix.CertiFRI.Stark.Model.sent_eq_received_of_balanced' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Stark.Model.sent_eq_received_of_balanced

/--
info: 'Cryptix.CertiFRI.Stark.Model.sent_eq_received_of_balanced_of_hasArity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Stark.Model.sent_eq_received_of_balanced_of_hasArity

/--
info: 'Cryptix.CertiFRI.Exec.Stark.allItems_eq_batchMsgs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.allItems_eq_batchMsgs

/--
info: 'Cryptix.CertiFRI.Exec.Stark.intLift_allItems' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.intLift_allItems

/--
info: 'Cryptix.CertiFRI.Exec.Stark.intLift_allItems_of_bounded' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.intLift_allItems_of_bounded

/--
info: 'Cryptix.CertiFRI.Exec.Stark.intBalanced_allItems' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.intBalanced_allItems

/--
info: 'Cryptix.CertiFRI.Exec.Stark.sent_eq_received_allItems' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.sent_eq_received_allItems

/--
info: 'Cryptix.CertiFRI.Exec.Stark.sent_eq_received_of_batchLookupsBalanced' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.sent_eq_received_of_batchLookupsBalanced

/-! ## Table receivers, roles, booleanity, arity and fixed tables -/

/--
info: 'Cryptix.CertiFRI.Stark.Model.natAbs_netBy_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Stark.Model.natAbs_netBy_le

/--
info: 'Cryptix.CertiFRI.Stark.Model.tableBalanceBy_of_fieldBalancedBy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Stark.Model.tableBalanceBy_of_fieldBalancedBy

/--
info: 'Cryptix.CertiFRI.Stark.Model.TableBalanceBy.eq_neg_netBy_of_nodup' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Stark.Model.TableBalanceBy.eq_neg_netBy_of_nodup

/--
info: 'Cryptix.CertiFRI.Stark.Model.TableBalanceBy.map_recvLift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Stark.Model.TableBalanceBy.map_recvLift

/--
info: 'Cryptix.CertiFRI.Stark.Model.TableBalanceBy.intBalancedBy_of_nodup' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Stark.Model.TableBalanceBy.intBalancedBy_of_nodup

/--
info: 'Cryptix.CertiFRI.Stark.Model.TableBalanceBy.id_of_injOn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Stark.Model.TableBalanceBy.id_of_injOn

/--
info: 'Cryptix.CertiFRI.Stark.Model.TableBalanceBy.sent_eq_received_of_nodup' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Stark.Model.TableBalanceBy.sent_eq_received_of_nodup

/--
info: 'Cryptix.CertiFRI.Stark.Model.perm_senders_append_receivers' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Stark.Model.perm_senders_append_receivers

/--
info: 'Cryptix.CertiFRI.Stark.Model.fieldBalancedBy_senders_append_receivers' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Stark.Model.fieldBalancedBy_senders_append_receivers

/--
info: 'Cryptix.CertiFRI.Stark.Model.intLift_sendersOf_of_forall' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Stark.Model.intLift_sendersOf_of_forall

/--
info: 'Cryptix.CertiFRI.Stark.Model.exists_tableBalanceBy' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Stark.Model.exists_tableBalanceBy

/--
info: 'Cryptix.CertiFRI.Stark.Model.exists_tableBalance_of_hasArity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Stark.Model.exists_tableBalance_of_hasArity

/--
info: 'Cryptix.CertiFRI.Stark.Model.getD_sweep_eq_nodeVal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Stark.Model.getD_sweep_eq_nodeVal

/--
info: 'Cryptix.CertiFRI.Stark.Model.getD_foldl_push_rel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Stark.Model.getD_foldl_push_rel

/--
info: 'Cryptix.CertiFRI.Stark.Circuit.sendersBoundedAt_lookupRecv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Stark.Circuit.sendersBoundedAt_lookupRecv

/--
info: 'Cryptix.CertiFRI.Stark.Circuit.recvMult_of_rolesOk' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Stark.Circuit.recvMult_of_rolesOk

/--
info: 'Cryptix.CertiFRI.Stark.Model.lookupRecv_eq_false_of_multWeightOk' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Stark.Model.lookupRecv_eq_false_of_multWeightOk

/-- info: 'Cryptix.CertiFRI.Stark.Model.map_snd_batchMsgsT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Stark.Model.map_snd_batchMsgsT

/--
info: 'Cryptix.CertiFRI.Stark.Model.intLift_senders_batchMsgsT' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Stark.Model.intLift_senders_batchMsgsT

/--
info: 'Cryptix.CertiFRI.Stark.Model.getD_sweep_of_boolColOf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Stark.Model.getD_sweep_of_boolColOf

/--
info: 'Cryptix.CertiFRI.Stark.Model.boolCols_boolZeroCols' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Stark.Model.boolCols_boolZeroCols

/--
info: 'Cryptix.CertiFRI.Stark.Model.source_ne_stage2_of_boolZeroCols' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Stark.Model.source_ne_stage2_of_boolZeroCols

/-- info: 'Cryptix.CertiFRI.Stark.Model.BoolCols.of_rowAgree' does not depend on any axioms -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Stark.Model.BoolCols.of_rowAgree

/--
info: 'Cryptix.CertiFRI.Stark.Model.chanArity_tag' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Stark.Model.chanArity_tag

/--
info: 'Cryptix.CertiFRI.Stark.Model.hasArity_batchMsgsT' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Stark.Model.hasArity_batchMsgsT

/--
info: 'Cryptix.CertiFRI.Stark.Model.hasArity_batchMsgs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Stark.Model.hasArity_batchMsgs

/--
info: 'Cryptix.CertiFRI.Stark.Model.getD_sweepFixed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Stark.Model.getD_sweepFixed

/--
info: 'Cryptix.CertiFRI.Stark.Model.nodup_receivers_circuitMsgsT' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Stark.Model.nodup_receivers_circuitMsgsT

/-- info: 'Cryptix.CertiFRI.Exec.Stark.constLift_unitWeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.constLift_unitWeight

/--
info: 'Cryptix.CertiFRI.Exec.Stark.tableBalanceBy_allItems' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.tableBalanceBy_allItems

/--
info: 'Cryptix.CertiFRI.Exec.Stark.tableBalance_allItems' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.tableBalance_allItems

/--
info: 'Cryptix.CertiFRI.Exec.Stark.tableBalance_allItems_of_checks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.tableBalance_allItems_of_checks

/--
info: 'Cryptix.CertiFRI.Exec.Stark.sent_eq_received_allItems_of_nodup' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.sent_eq_received_allItems_of_nodup

/--
info: 'Cryptix.CertiFRI.Exec.Stark.tableBalance_of_batchLookupsBalanced' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.tableBalance_of_batchLookupsBalanced

/--
info: 'Cryptix.CertiFRI.Exec.Stark.boolCols_headerRows_of_not_constraintFail' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.boolCols_headerRows_of_not_constraintFail

/--
info: 'Cryptix.CertiFRI.Exec.Stark.boolCols_colsPlainRow_of_not_circCFail' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.boolCols_colsPlainRow_of_not_circCFail

/--
info: 'Cryptix.CertiFRI.Exec.Stark.tableBalance_itemsJ_of_checks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.tableBalance_itemsJ_of_checks

/--
info: 'Cryptix.CertiFRI.Exec.Stark.sent_eq_received_itemsJ_of_fixedTable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.sent_eq_received_itemsJ_of_fixedTable

end Cryptix.CertiFRI.Audit128

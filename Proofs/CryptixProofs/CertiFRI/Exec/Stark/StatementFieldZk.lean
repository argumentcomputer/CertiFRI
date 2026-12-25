import CryptixProofs.CertiFRI.Exec.Stark.StatementFieldTrim
import CryptixProofs.CertiFRI.Exec.Stark.OneShardField
import CryptixProofs.CertiFRI.Exec.Stark.FixedFamilyZk

/-!
# The statements of a one-shard hiding batch with lookup balance in the field and over the
integers

`OneShardStatementHoldsFieldZk` and `OneShardStatementHoldsFieldFixedZk`
(`P3/VerifyBytesZkNoFixed.lean`, `Exec/Stark/FixedFamilyZk.lean`) state the constraints of a
one-shard hiding batch and the balance of its lookup messages in the field. The non-hiding
statements of one shard (`OneShardStatementHoldsField`, `Exec/Stark/OneShardField.lean`) carry
one more conjunct, the bound on the senders: for unit batch messages the senders (`keyRecv`)
among the lookup messages have an integer lift of total weight at most
`balanceWeight (oneShardBounds sys B) sys`. With the weight check `oneShardBalanceKeyOk'` it turns
balance in the field into balance over the integers by fingerprint polynomial, and with the
channel checks `oneShardBalanceKeyOk` and `statementOk` into integer balance message by message.
This file states the hiding counterparts and derives them.

## The sender bound

The bound uses only booleanity: on every row the columns that the zeros of a circuit force
boolean are `0` or `1` (`BoolCols`). Booleanity reads the zeros of the graph, on the fixed and
main columns of a row. In the masked check of a shard with more than one active circuit the masks
enter only the boundary term of the lookup argument on the first row, not the zeros
(`getD_constraintValsSel_zero`), so a tuple satisfying the masked constraints has the zeros, and
the sender bound, of the unmasked one (`senderBound_of_not_circCFailMasked`). The check of
`System.hidingView` has the row constraints of the system (`circCFail_hidingView_iff`).

## Main definitions

* `FieldWitnessZk`: what the tuple of a one-shard hiding batch satisfies with balance in the
  field: degrees at most `2 ^ (k + 1)`, the zeros on every row at some challenges, the sender
  bound for unit batch messages, balance in the field.
* `IntWitnessZk`: the same with integer balance message by message in place of the last two.
* `OneShardStatementHoldsFieldLiftZk`, `OneShardStatementHoldsIntZk`: the statements for keys
  without fixed traces; `OneShardStatementHoldsFieldLiftFixedZk`,
  `OneShardStatementHoldsIntFixedZk`: for keys generated from the fixed traces `T`, the fixed
  coordinates the interpolants of `T`.

## Main results

* `intLift_senders_batchItemsJT_of_bool`: the sender bound of a batch from booleanity.
* `senderBound_of_not_circCFailMasked`, `senderBound_of_not_circCFailMasked_hidingView`,
  `senderBound_of_not_circCFail_hidingView`: the sender bound from the masked constraints, from
  the masked constraints of `System.hidingView`, from the constraints of `System.hidingView`.
* `OneShardStatementHoldsFieldZk.lift`, `OneShardStatementHoldsFieldFixedZk.lift`: for a preamble
  within the bounds, the statements of the hiding verifier give the statements with the sender
  bound, with no check on the key.
* `FieldWitnessZk.tableBalanceFp`, `FieldWitnessZk.intBalancedTrim`: with the weight check, integer
  balance by fingerprint polynomial and of the messages up to trailing zeros.
* `FieldWitnessZk.toInt`, `OneShardStatementHoldsFieldLiftZk.toInt`,
  `OneShardStatementHoldsFieldLiftFixedZk.toInt`: with the channel checks, integer balance message
  by message.
-/

namespace Cryptix.CertiFRI.Exec.Stark

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri Polynomial

/-! ## Booleanity from the zeros -/

section Bool

/-- **Booleanity on a row from the zeros.** If every zero of the graph of circuit `p` vanishes on
row `r` of columns `cols`, at any public values, then on the same row of the stage-1 tuple `s`
whose fixed and main columns are those of `cols`, the columns the zeros force boolean are `0` or
`1`. -/
theorem boolCols_colsPlainRow_of_zeros {F EF D K : Type} [FieldOps F] [FieldOps EF]
    [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K] {M : StarkModel F EF K}
    {sys : System F D}
    {logDegrees : Array ℕ} {p : ℕ × ℕ} {s : Fin (w1 (sys.circuits.getD p.1 default)) → K[X]}
    {cols : Columns K} {publics : Array K}
    (hpre : (colsOfTuple (sys.circuits.getD p.1 default) 0 s).pre = cols.pre)
    (hmain : (colsOfTuple (sys.circuits.getD p.1 default) 0 s).main = cols.main) {r : ℕ}
    (hzero : ∀ z ∈ (sys.circuits.getD p.1 default).graph.zeros,
      (sweep M.base.toModel (sys.circuits.getD p.1 default).graph.nodes
        (pointRow (sys.circuits.getD p.1 default) (2 ^ logDegrees.getD p.2 0)
          (M.gen (logDegrees.getD p.2 0)) cols publics
          (M.gen (logDegrees.getD p.2 0) ^ r))).getD z 0 = 0) :
    BoolCols (boolZeroCols (· == 1) (sys.circuits.getD p.1 default).graph)
      (colsPlainRow M sys logDegrees p (colsOfTuple (sys.circuits.getD p.1 default) 0 s) r) :=
  BoolCols.of_rowAgree (fun col hcol => source_ne_stage2_of_boolZeroCols hcol)
    (v := pointRow (sys.circuits.getD p.1 default) (2 ^ logDegrees.getD p.2 0)
      (M.gen (logDegrees.getD p.2 0)) cols publics (M.gen (logDegrees.getD p.2 0) ^ r))
    ⟨by simp only [colsPlainRow, pointRow, hpre], by simp only [colsPlainRow, pointRow, hpre],
      by simp only [colsPlainRow, pointRow, hmain], by simp only [colsPlainRow, pointRow, hmain],
      rfl, rfl, rfl⟩
    (boolCols_boolZeroCols (isOne_beq M.base) hzero)

/-- The constraints of circuit `p` give its zeros on every row. -/
theorem zeros_of_not_circCFail {F EF D K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F]
    [ExtensionOps F EF] [Field K] [DecidableEq K] {M : StarkModel F EF K} {sys : System F D}
    {logDegrees : Array ℕ} {β γ acc0 : K} {accs : Array K} {p : ℕ × ℕ} {cols : Columns K}
    (h : ¬ CircCFail M sys logDegrees β γ acc0 accs p cols) {r : ℕ}
    (hr : r < 2 ^ logDegrees.getD p.2 0) :
    ∀ z ∈ (sys.circuits.getD p.1 default).graph.zeros,
      (sweep M.base.toModel (sys.circuits.getD p.1 default).graph.nodes
        (pointRow (sys.circuits.getD p.1 default) (2 ^ logDegrees.getD p.2 0)
          (M.gen (logDegrees.getD p.2 0)) cols (shardPublics M β γ acc0 accs p.2)
          (M.gen (logDegrees.getD p.2 0) ^ r))).getD z 0 = 0 := by
  intro z hz
  obtain ⟨n, hn, rfl⟩ := Array.mem_iff_getElem.mp hz
  by_contra hne
  refine h ⟨r, hr, n, ?_⟩
  rw [circRowVals, getD_constraintVals_zero _ _ _ _ _ _ hn,
    Array.getD_eq_getD_getElem? (xs := (sys.circuits.getD p.1 default).graph.zeros),
    Array.getElem?_eq_getElem hn, Option.getD_some]
  exact hne

/-- **The masked constraints of circuit `p` give its zeros on every row**: the masks enter only
the boundary term of the lookup argument, not the zeros. -/
theorem zeros_of_not_circCFailMasked {F EF D K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F]
    [ExtensionOps F EF] [Field K] [DecidableEq K] {M : StarkModel F EF K} {sys : System F D}
    {logDegrees : Array ℕ} {β γ acc0 : K} {accs : Array K} {nAct : ℕ} {U : ℕ → K[X]}
    {p : ℕ × ℕ} {cols : Columns K}
    (h : ¬ CircCFailMasked M sys logDegrees β γ acc0 accs nAct U p cols) {r : ℕ}
    (hr : r < 2 ^ logDegrees.getD p.2 0) :
    ∀ z ∈ (sys.circuits.getD p.1 default).graph.zeros,
      (sweep M.base.toModel (sys.circuits.getD p.1 default).graph.nodes
        (pointRow (sys.circuits.getD p.1 default) (2 ^ logDegrees.getD p.2 0)
          (M.gen (logDegrees.getD p.2 0)) cols (shardPublics M β γ acc0 accs p.2)
          (M.gen (logDegrees.getD p.2 0) ^ r))).getD z 0 = 0 := by
  intro z hz
  obtain ⟨n, hn, rfl⟩ := Array.mem_iff_getElem.mp hz
  by_contra hne
  refine h ⟨r, hr, n, ?_⟩
  rw [circRowValsMasked, rowValsMasked, getD_constraintValsSel_zero _ _ _ _ _ _ _ hn,
    Array.getD_eq_getD_getElem? (xs := (sys.circuits.getD p.1 default).graph.zeros),
    Array.getElem?_eq_getElem hn, Option.getD_some]
  exact hne

/-- The zeros of a circuit of `System.hidingView` on the columns of a tuple read by its circuit
are the zeros of the circuit of the system on the columns of the tuple. -/
theorem zeros_hidingView_iff {F EF D K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F]
    [ExtensionOps F EF] [Field K] [DecidableEq K] {M : StarkModel F EF K} {sys : System F D}
    {ci n qw qw' : ℕ}
    {m : ℕ} {u : Fin m → K[X]} {g : K} {publics : Array K} {x : K} :
    (∀ z ∈ (sys.hidingView.circuits.getD ci default).graph.zeros,
      (sweep M.base.toModel (sys.hidingView.circuits.getD ci default).graph.nodes
        (pointRow (sys.hidingView.circuits.getD ci default) n g
          (colsOfTuple (sys.circuits.getD ci default).hidingView qw u) publics x)).getD z 0 =
        0) ↔
    ∀ z ∈ (sys.circuits.getD ci default).graph.zeros,
      (sweep M.base.toModel (sys.circuits.getD ci default).graph.nodes
        (pointRow (sys.circuits.getD ci default) n g
          (colsOfTuple (sys.circuits.getD ci default) qw' u) publics x)).getD z 0 = 0 := by
  rw [getD_hidingView_graph, pointRow_getD_hidingView, pointRow_colsOfTuple_hidingView _ qw qw']

end Bool

/-! ## The sender bound of a batch -/

section Batch

/-- **The senders of a batch have a small integer lift, from booleanity.** For a preamble within
the size bounds and the row budgets, and a selection on whose rows the columns that the zeros of
its circuit force boolean are `0` or `1`, the senders of `keyRecv` have an integer lift within
`balanceWeight`, when the messages of the batch lift to integers of absolute value at most `1`.
The proof of `intLift_senders_batchItemsJT` with booleanity as the hypothesis. -/
theorem intLift_senders_batchItemsJT_of_bool {F EF D K : Type} [FieldOps F] [FieldOps EF]
    [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K] {M : StarkModel F EF K}
    {sys : System F D}
    {B : BatchBounds} {pre : BatchPreamble F D}
    (hpre : PreOk sys B.toBounds pre) (hrows : RowBudgetOk sys B.toBounds pre)
    {s : Selection (K := K) sys}
    (hbool : ∀ q ∈ shardPairs pre, ∀ r < 2 ^ q.2.1.logDegrees.getD q.2.2.2 0,
      BoolCols (boolZeroCols (· == 1) (sys.circuits.getD q.2.2.1 default).graph)
        (colsPlainRow M sys q.2.1.logDegrees q.2.2
          (colsOfTuple (sys.circuits.getD q.2.2.1 default) 0 (s q.1 q.2.2)) r))
    (hmsg : ∀ m ∈ pre.messages.toList,
      ∃ z : ℤ, M.base.toModel m.multiplicity = (z : K) ∧ z.natAbs ≤ 1) :
    IntLift (sendersOf (batchItemsJT M sys (keyRecv sys) pre s)) (balanceWeight B sys) := by
  have hclaims : ((pre.headers.toList.zipIdx).map fun e : ShardHeader F D × ℕ =>
      e.1.claims.size).sum ≤ B.shards * B.claims := by
    refine (List.sum_le_length_nsmul _ B.claims fun x hx => ?_).trans ?_
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
      exact (hpre.header _ (Array.mem_toList_iff.mp
        (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp he)))).claims
    · rw [List.length_map, List.length_zipIdx, Array.length_toList, smul_eq_mul]
      exact Nat.mul_le_mul_right _ hpre.shards
  have hlookups : ((pre.headers.toList.zipIdx).map fun e : ShardHeader F D × ℕ =>
      Admissible.headerRows (fun c => c.graph.lookups.size) sys e.1).sum ≤ B.lookupRows := by
    have e : ((pre.headers.toList.zipIdx).map fun e : ShardHeader F D × ℕ =>
        Admissible.headerRows (fun c => c.graph.lookups.size) sys e.1) =
        pre.headers.toList.map (Admissible.headerRows (fun c => c.graph.lookups.size) sys) := by
      conv_rhs => rw [← List.zipIdx_map_fst 0 pre.headers.toList, List.map_map]
      rfl
    rw [e]
    exact hrows.lookupRows
  unfold balanceWeight
  rw [batchItemsJT, sendersOf_append, sendersOf_flatMap, sendersOf_map_false]
  refine IntLift.append ((intLift_flatMap _ _ (fun e : ShardHeader F D × ℕ =>
      e.1.claims.size + Admissible.headerRows (fun c => c.graph.lookups.size) sys e.1 *
        keyWeight sys) fun e he => ?_).mono ?_) ((intLift_of_forall _ 1 fun it hit => ?_).mono ?_)
  · rw [sendersOf_append, sendersOf_map_false, sendersOf_flatMap]
    refine IntLift.append ((intLift_of_forall _ 1 fun it hit => ?_).mono ?_)
      ((intLift_flatMap _ _ (fun p => 2 ^ e.1.logDegrees.getD p.2 0 *
        ((sys.circuits.getD p.1 default).graph.lookups.size * keyWeight sys))
        fun p hp => ?_).mono ?_)
    · obtain ⟨c, -, rfl⟩ := List.mem_map.mp hit
      exact ⟨1, Int.cast_one.symm, le_refl _⟩
    · rw [List.length_map, Array.length_toList, Nat.mul_one]
    · exact intLift_senders_circuitMsgsT _ _ _ _ _ _ fun r hr =>
        Circuit.sendersBoundedAt_lookupRecv _ _ (constLift_unitWeight M.base)
          (hbool _ (mem_shardPairs he hp) r hr)
    · rw [Admissible.headerRows, ← List.sum_map_mul_right]
      exact le_of_eq (congrArg List.sum (List.map_congr_left fun p _ =>
        (Nat.mul_assoc _ _ _).symm))
  · rw [List.sum_map_add, List.sum_map_mul_right]
    exact Nat.add_le_add hclaims (Nat.mul_le_mul_right _ hlookups)
  · obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hit
    exact hmsg m hm
  · rw [List.length_map, Array.length_toList, Nat.mul_one]
    exact hpre.messages

/-- **The sender bound from the masked constraints**: the masked counterpart of
`senderBound_of_not_circCFail`. For a preamble within the size bounds and the row budgets, a tuple
per pair on whose columns no masked constraint fails, at any masks, has the sender-bound conjunct
of `FieldWitness`. -/
theorem senderBound_of_not_circCFailMasked {F EF D K : Type} [FieldOps F] [FieldOps EF]
    [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K] {M : StarkModel F EF K}
    {sys : System F D} {B : BatchBounds} {pre : BatchPreamble F D}
    (hpre : PreOk sys B.toBounds pre) (hrows : RowBudgetOk sys B.toBounds pre) {β γ : K}
    {acc0 : ℕ × ShardHeader F D × (ℕ × ℕ) → K} {accs : ℕ × ShardHeader F D × (ℕ × ℕ) → Array K}
    {nAct : ℕ × ShardHeader F D × (ℕ × ℕ) → ℕ} {U : ℕ × ShardHeader F D × (ℕ × ℕ) → ℕ → K[X]}
    {w : ℕ → (p : ℕ × ℕ) → Fin (w12 (sys.circuits.getD p.1 default)) → K[X]}
    (hfail : ∀ q ∈ shardPairs pre, ¬ CircCFailMasked M sys q.2.1.logDegrees β γ (acc0 q) (accs q)
      (nAct q) (U q) q.2.2
      (colsOfTuple (sys.circuits.getD q.2.2.1 default) (qwOf M (sys.circuits.getD q.2.2.1 default))
        (w q.1 q.2.2))) :
    messagesUnitOk pre.messages = true →
      IntLift (sendersOf (batchItemsJT M sys (keyRecv sys) pre fun h p => projTuple1 _ (w h p)))
        (balanceWeight B sys) := fun hu =>
  intLift_senders_batchItemsJT_of_bool hpre hrows
    (fun q hq _ hr => boolCols_colsPlainRow_of_zeros
      (colsOfTuple_projTuple1 _ 0 _ (w q.1 q.2.2)).1 (colsOfTuple_projTuple1 _ 0 _ (w q.1 q.2.2)).2
      (zeros_of_not_circCFailMasked (hfail q hq) hr))
    (multiplicity_lift_of_messagesUnitOk hu)

/-- **The sender bound from the masked constraints of `System.hidingView`**, as the hiding check
of a shard with more than one active circuit states them (`tupleOkMaskedZk`). -/
theorem senderBound_of_not_circCFailMasked_hidingView {F EF D K : Type} [FieldOps F]
    [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K]
    {M : StarkModel F EF K} {sys : System F D} {B : BatchBounds} {pre : BatchPreamble F D}
    (hpre : PreOk sys B.toBounds pre) (hrows : RowBudgetOk sys B.toBounds pre) {β γ : K}
    {acc0 : ℕ × ShardHeader F D × (ℕ × ℕ) → K} {accs : ℕ × ShardHeader F D × (ℕ × ℕ) → Array K}
    {nAct : ℕ × ShardHeader F D × (ℕ × ℕ) → ℕ} {U : ℕ × ShardHeader F D × (ℕ × ℕ) → ℕ → K[X]}
    {w : ℕ → (p : ℕ × ℕ) → Fin (w12 (sys.circuits.getD p.1 default)) → K[X]}
    (hfail : ∀ q ∈ shardPairs pre, ¬ CircCFailMasked M sys.hidingView q.2.1.logDegrees β γ
      (acc0 q) (accs q) (nAct q) (U q) q.2.2
      (colsOfTuple (sys.circuits.getD q.2.2.1 default).hidingView
        (qwOf M (sys.circuits.getD q.2.2.1 default).hidingView) (w q.1 q.2.2))) :
    messagesUnitOk pre.messages = true →
      IntLift (sendersOf (batchItemsJT M sys (keyRecv sys) pre fun h p => projTuple1 _ (w h p)))
        (balanceWeight B sys) := fun hu =>
  intLift_senders_batchItemsJT_of_bool hpre hrows
    (fun q hq _ hr => boolCols_colsPlainRow_of_zeros
      (colsOfTuple_projTuple1 _ 0 (qwOf M (sys.circuits.getD q.2.2.1 default)) (w q.1 q.2.2)).1
      (colsOfTuple_projTuple1 _ 0 (qwOf M (sys.circuits.getD q.2.2.1 default)) (w q.1 q.2.2)).2
      (zeros_hidingView_iff.mp (zeros_of_not_circCFailMasked (hfail q hq) hr)))
    (multiplicity_lift_of_messagesUnitOk hu)

/-- **The sender bound from the constraints of `System.hidingView`**, as the hiding check of a
shard with one active circuit states them (`tupleOkPlainZk`). -/
theorem senderBound_of_not_circCFail_hidingView {F EF D K : Type} [FieldOps F] [FieldOps EF]
    [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K] [Inhabited D]
    {M : StarkModel F EF K} {sys : System F D} {B : BatchBounds} {pre : BatchPreamble F D}
    (hpre : PreOk sys B.toBounds pre) (hrows : RowBudgetOk sys B.toBounds pre) {β γ : K}
    {acc0 : ℕ × ShardHeader F D × (ℕ × ℕ) → K} {accs : ℕ × ShardHeader F D × (ℕ × ℕ) → Array K}
    {w : ℕ → (p : ℕ × ℕ) → Fin (w12 (sys.circuits.getD p.1 default)) → K[X]}
    (hfail : ∀ q ∈ shardPairs pre, ¬ CircCFail M sys.hidingView q.2.1.logDegrees β γ (acc0 q)
      (accs q) q.2.2
      (colsOfTuple (sys.circuits.getD q.2.2.1 default).hidingView
        (qwOf M (sys.circuits.getD q.2.2.1 default).hidingView) (w q.1 q.2.2))) :
    messagesUnitOk pre.messages = true →
      IntLift (sendersOf (batchItemsJT M sys (keyRecv sys) pre fun h p => projTuple1 _ (w h p)))
        (balanceWeight B sys) := fun hu =>
  intLift_senders_batchItemsJT_of_bool hpre hrows
    (fun q hq r hr => boolCols_colsPlainRow_of_zeros
      (colsOfTuple_projTuple1 _ 0 (qwOf M (sys.circuits.getD q.2.2.1 default)) (w q.1 q.2.2)).1
      (colsOfTuple_projTuple1 _ 0 (qwOf M (sys.circuits.getD q.2.2.1 default)) (w q.1 q.2.2)).2
      (by
        rw [← pointRow_colsOfTuple_hidingView _
          (qwOf M (sys.circuits.getD q.2.2.1 default).hidingView)]
        exact zeros_of_not_circCFail (circCFail_hidingView_iff.not.mp (hfail q hq)) hr))
    (multiplicity_lift_of_messagesUnitOk hu)

end Batch

/-! ## The statements of one shard -/

section Defs

variable {F EF D K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Field K] [DecidableEq K] [Inhabited D] (M : StarkModel F EF K) (sys : System F D)

/-- The zeros of every graph of a one-shard hiding tuple `V` vanish on every row of its trace, at
the lookup challenges `β, γ` and the accumulators `acc0, accs`. -/
def ZerosZk (hdr : ShardHeader F D) (V : ShardTuple sys hdr.active w12 K) (β γ acc0 : K)
    (accs : Array K) : Prop :=
  ∀ (i : Fin (activeIndices hdr.active).length) (r : ℕ),
    r < 2 ^ hdr.logDegrees.getD i.val 0 →
    ∀ z ∈ (sys.circuits.getD (activeIndices hdr.active)[i] default).graph.zeros,
      (sweep M.base.toModel
        (sys.circuits.getD (activeIndices hdr.active)[i] default).graph.nodes
        (pointRow (sys.circuits.getD (activeIndices hdr.active)[i] default)
          (2 ^ hdr.logDegrees.getD i.val 0) (M.gen (hdr.logDegrees.getD i.val 0))
          (colsOfTuple (sys.circuits.getD (activeIndices hdr.active)[i] default) 0 (V i))
          (shardPublics M β γ acc0 accs i.val)
          (M.gen (hdr.logDegrees.getD i.val 0) ^ r))).getD z 0 = 0

/-- The fixed coordinates of a one-shard hiding tuple `V` are the interpolants of the columns of
the fixed traces `T`, for every active circuit with a fixed trace. -/
def FixedZk (T : FixedTrace F) (hdr : ShardHeader F D) (V : ShardTuple sys hdr.active w12 K) :
    Prop :=
  ∀ i : Fin (activeIndices hdr.active).length,
    (sys.preprocessedIndices.getD (activeIndices hdr.active)[i] none).isSome →
    ∀ j : Fin (w12 (sys.circuits.getD (activeIndices hdr.active)[i] default)),
      (j : ℕ) < (sys.circuits.getD (activeIndices hdr.active)[i] default).preprocessedWidth →
        V i j = fixedInterp M T (activeIndices hdr.active)[i] j

/-- **What the tuple of a one-shard hiding batch satisfies, with lookup balance in the field**:
for the single header `hdr` of the preamble, every coordinate has degree at most `2 ^ (k + 1)`
for a trace of `2 ^ k` rows; at some challenges and accumulators every zero of every graph
vanishes on every row; when the messages of the batch have multiplicity `±1`, the senders
(`keyRecv`) among the lookup messages of the `pre + main` coordinates have an integer lift of total
absolute value at most `balanceWeight (oneShardBounds sys B) sys`; and the lookup messages, with
the claims and the messages of the batch, are balanced in the field. -/
def FieldWitnessZk (B : BatchBounds) (pre : BatchPreamble F D) (hdr : ShardHeader F D)
    (V : ShardTuple sys hdr.active w12 K) : Prop :=
  (∀ i j, (V i j).degree < (2 ^ (hdr.logDegrees.getD i.val 0 + 1) + 1 : ℕ)) ∧
  (∃ β γ acc0 : K, ∃ accs : Array K, ZerosZk M sys hdr V β γ acc0 accs) ∧
  (messagesUnitOk pre.messages = true →
    IntLift (sendersOf (batchItemsJT M sys (keyRecv sys) pre
      fun h p => projTuple1 _ (oneShardTuple sys hdr V h p)))
      (balanceWeight (oneShardBounds sys B) sys)) ∧
  Balanced (allTupleItems M sys pre hdr (projShard01 sys V))

/-- **What the tuple of a one-shard hiding batch satisfies, with integer lookup balance**: the
degrees and the zeros of `FieldWitnessZk`, and integers for all lookup messages: `S` for the
senders, an integer lift of their multiplicities of total weight at most
`balanceWeight (oneShardBounds sys B) sys`, and `R` for the table receivers, whose sum over the
receivers of each message is, in the field, the sum of their multiplicities. Together they carry
exactly the messages of the shard and the batch, are balanced message by message over the
integers, and the multiset of messages sent is the multiset of messages received. -/
def IntWitnessZk (B : BatchBounds) (pre : BatchPreamble F D) (hdr : ShardHeader F D)
    (V : ShardTuple sys hdr.active w12 K) : Prop :=
  (∀ i j, (V i j).degree < (2 ^ (hdr.logDegrees.getD i.val 0 + 1) + 1 : ℕ)) ∧
  (∃ β γ acc0 : K, ∃ accs : Array K, ZerosZk M sys hdr V β γ acc0 accs) ∧
  ∃ S R : List (ℤ × List K),
    S.map (fun it => ((it.1 : K), it.2)) =
      sendersOf (batchItemsJT M sys (keyRecv sys) pre
        fun h p => projTuple1 _ (oneShardTuple sys hdr V h p)) ∧
    (S.map fun it => it.1.natAbs).sum ≤ balanceWeight (oneShardBounds sys B) sys ∧
    R.map Prod.snd = (receiversOf (batchItemsJT M sys (keyRecv sys) pre
      fun h p => projTuple1 _ (oneShardTuple sys hdr V h p))).map Prod.snd ∧
    (∀ m, ((netBy id R m : ℤ) : K) = (((receiversOf (batchItemsJT M sys (keyRecv sys) pre
      fun h p => projTuple1 _ (oneShardTuple sys hdr V h p))).filter fun t => t.2 = m).map
        Prod.fst).sum) ∧
    ((S ++ R).map Prod.snd).Perm
      ((allTupleItems M sys pre hdr (projShard01 sys V)).map Prod.snd) ∧
    IntBalancedBy id (S ++ R) ∧ sentMsgs (S ++ R) = receivedMsgs (S ++ R)

/-- **The statement of a one-shard hiding batch with lookup balance in the field and the sender
bound**: the preamble has a single header `hdr`, with a tuple satisfying `FieldWitnessZk`. -/
def OneShardStatementHoldsFieldLiftZk (B : BatchBounds) (pre : BatchPreamble F D) : Prop :=
  ∃ hdr : ShardHeader F D, pre.headers = #[hdr] ∧
    ∃ V : ShardTuple sys hdr.active w12 K, FieldWitnessZk M sys B pre hdr V

/-- **The statement of a one-shard hiding batch with integer lookup balance**: the preamble has a
single header `hdr`, with a tuple satisfying `IntWitnessZk`. -/
def OneShardStatementHoldsIntZk (B : BatchBounds) (pre : BatchPreamble F D) : Prop :=
  ∃ hdr : ShardHeader F D, pre.headers = #[hdr] ∧
    ∃ V : ShardTuple sys hdr.active w12 K, IntWitnessZk M sys B pre hdr V

/-- **The statement of a one-shard hiding batch for a key generated from the fixed traces `T`,
with lookup balance in the field and the sender bound**: `OneShardStatementHoldsFieldLiftZk` with
the fixed coordinates of the tuple the interpolants of `T`. -/
def OneShardStatementHoldsFieldLiftFixedZk (T : FixedTrace F) (B : BatchBounds)
    (pre : BatchPreamble F D) : Prop :=
  ∃ hdr : ShardHeader F D, pre.headers = #[hdr] ∧
    ∃ V : ShardTuple sys hdr.active w12 K, FixedZk M sys T hdr V ∧ FieldWitnessZk M sys B pre hdr V

/-- **The statement of a one-shard hiding batch for a key generated from the fixed traces `T`,
with integer lookup balance**: `OneShardStatementHoldsIntZk` with the fixed coordinates of the
tuple the interpolants of `T`. -/
def OneShardStatementHoldsIntFixedZk (T : FixedTrace F) (B : BatchBounds)
    (pre : BatchPreamble F D) : Prop :=
  ∃ hdr : ShardHeader F D, pre.headers = #[hdr] ∧
    ∃ V : ShardTuple sys hdr.active w12 K, FixedZk M sys T hdr V ∧ IntWitnessZk M sys B pre hdr V

end Defs

/-! ## The sender bound of one shard -/

section OneShard

/-- **The sender bound of a one-shard hiding tuple from its zeros.** For a preamble of the single
header `hdr` within the bounds, a tuple whose zeros vanish on every row has the sender bound of
`FieldWitnessZk`. -/
theorem senderBound_of_zerosZk {F EF D K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F]
    [ExtensionOps F EF] [Field K] [DecidableEq K] [Inhabited D] {M : StarkModel F EF K}
    {sys : System F D} {B : BatchBounds} {pre : BatchPreamble F D} {hdr : ShardHeader F D}
    (hpre : PreOk sys B.toBounds pre) (hhdr : pre.headers = #[hdr])
    {V : ShardTuple sys hdr.active w12 K} {β γ acc0 : K} {accs : Array K}
    (hzero : ZerosZk M sys hdr V β γ acc0 accs) :
    messagesUnitOk pre.messages = true →
      IntLift (sendersOf (batchItemsJT M sys (keyRecv sys) pre
        fun h p => projTuple1 _ (oneShardTuple sys hdr V h p)))
        (balanceWeight (oneShardBounds sys B) sys) := by
  intro hu
  refine intLift_senders_batchItemsJT_of_bool (preOk_oneShardBounds hpre hhdr)
    (rowBudgetOk_oneShardBounds hpre hhdr) (fun q hq r hr => ?_)
    (multiplicity_lift_of_messagesUnitOk hu)
  obtain ⟨i, rfl⟩ := exists_eq_of_mem_shardPairs hhdr hq
  have key : ∀ x : Fin (w12 (sys.circuits.getD (activeIndices hdr.active)[i] default)) → K[X],
      x = V i →
      BoolCols (boolZeroCols (· == 1)
        (sys.circuits.getD (activeIndices hdr.active)[i] default).graph)
        (colsPlainRow M sys hdr.logDegrees ((activeIndices hdr.active)[i], i.val)
          (colsOfTuple (sys.circuits.getD (activeIndices hdr.active)[i] default) 0
            (projTuple1 _ x)) r) := by
    rintro x rfl
    exact boolCols_colsPlainRow_of_zeros (M := M) (sys := sys) (logDegrees := hdr.logDegrees)
      (p := ((activeIndices hdr.active)[i], i.val)) (s := projTuple1 _ (V i))
      (cols := colsOfTuple (sys.circuits.getD (activeIndices hdr.active)[i] default) 0 (V i))
      (publics := shardPublics M β γ acc0 accs i.val)
      (colsOfTuple_projTuple1 _ 0 0 (V i)).1 (colsOfTuple_projTuple1 _ 0 0 (V i)).2
      (hzero i r hr)
  exact key (oneShardTuple sys hdr V 0 ((activeIndices hdr.active)[i], i.val))
    (oneShardTuple_pair V 0 i)

/-- **The statement of a one-shard hiding batch gives the statement with the sender bound**, for a
preamble within the bounds, with no check on the key. -/
theorem OneShardStatementHoldsFieldZk.lift {F EF D K : Type} [FieldOps F] [FieldOps EF]
    [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K] [Inhabited D] [DecidableEq D]
    [DecidableEq F] [DecidableEq EF] {M : StarkModel F EF K} {sys : System F D}
    {B : BatchBounds} {pre : BatchPreamble F D} (h : OneShardStatementHoldsFieldZk M sys pre)
    (hpre : PreOk sys B.toBounds pre) : OneShardStatementHoldsFieldLiftZk M sys B pre := by
  obtain ⟨hdr, hhdr, V, β, γ, acc0, accs, hdeg, hzero, hbal⟩ := h
  exact ⟨hdr, hhdr, V, ⟨hdeg, ⟨β, γ, acc0, accs, hzero⟩, senderBound_of_zerosZk hpre hhdr hzero,
    hbal⟩⟩

/-- **The statement of a one-shard hiding batch for a generated key gives the statement with the
sender bound**, for a preamble within the bounds, with no check on the key. -/
theorem OneShardStatementHoldsFieldFixedZk.lift {F EF D K : Type} [FieldOps F] [FieldOps EF]
    [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K] [Inhabited D] [DecidableEq D]
    [DecidableEq F] [DecidableEq EF] {M : StarkModel F EF K} {sys : System F D}
    {T : FixedTrace F} {B : BatchBounds} {pre : BatchPreamble F D}
    (h : OneShardStatementHoldsFieldFixedZk M sys T pre) (hpre : PreOk sys B.toBounds pre) :
    OneShardStatementHoldsFieldLiftFixedZk M sys T B pre := by
  obtain ⟨hdr, hhdr, V, β, γ, acc0, accs, hdeg, hfix, hzero, hbal⟩ := h
  exact ⟨hdr, hhdr, V, hfix, ⟨hdeg, ⟨β, γ, acc0, accs, hzero⟩,
    senderBound_of_zerosZk hpre hhdr hzero, hbal⟩⟩

/-- Without the sender bound, the statement of the hiding verifier. -/
theorem OneShardStatementHoldsFieldLiftZk.toField {F EF D K : Type} [FieldOps F] [FieldOps EF]
    [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K] [Inhabited D] [DecidableEq D]
    [DecidableEq F] [DecidableEq EF] {M : StarkModel F EF K} {sys : System F D}
    {B : BatchBounds} {pre : BatchPreamble F D}
    (h : OneShardStatementHoldsFieldLiftZk M sys B pre) :
    OneShardStatementHoldsFieldZk M sys pre := by
  obtain ⟨hdr, hhdr, V, hdeg, ⟨β, γ, acc0, accs, hzero⟩, -, hbal⟩ := h
  exact ⟨hdr, hhdr, V, β, γ, acc0, accs, hdeg, hzero, hbal⟩

/-- Without the sender bound, the statement of the hiding verifier for a generated key. -/
theorem OneShardStatementHoldsFieldLiftFixedZk.toField {F EF D K : Type} [FieldOps F]
    [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K] [Inhabited D]
    [DecidableEq D] [DecidableEq F] [DecidableEq EF] {M : StarkModel F EF K} {sys : System F D}
    {T : FixedTrace F} {B : BatchBounds} {pre : BatchPreamble F D}
    (h : OneShardStatementHoldsFieldLiftFixedZk M sys T B pre) :
    OneShardStatementHoldsFieldFixedZk M sys T pre := by
  obtain ⟨hdr, hhdr, V, hfix, hdeg, ⟨β, γ, acc0, accs, hzero⟩, -, hbal⟩ := h
  exact ⟨hdr, hhdr, V, β, γ, acc0, accs, hdeg, hfix, hzero, hbal⟩

/-- The statement of a generated key without the tie to `T`. -/
theorem OneShardStatementHoldsFieldLiftFixedZk.toLift {F EF D K : Type} [FieldOps F]
    [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K] [Inhabited D]
    {M : StarkModel F EF K} {sys : System F D} {T : FixedTrace F} {B : BatchBounds}
    {pre : BatchPreamble F D} (h : OneShardStatementHoldsFieldLiftFixedZk M sys T B pre) :
    OneShardStatementHoldsFieldLiftZk M sys B pre :=
  let ⟨hdr, hhdr, V, _, hw⟩ := h
  ⟨hdr, hhdr, V, hw⟩

/-- The integer statement of a generated key without the tie to `T`. -/
theorem OneShardStatementHoldsIntFixedZk.toInt {F EF D K : Type} [FieldOps F]
    [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K] [Inhabited D]
    {M : StarkModel F EF K} {sys : System F D} {T : FixedTrace F} {B : BatchBounds}
    {pre : BatchPreamble F D} (h : OneShardStatementHoldsIntFixedZk M sys T B pre) :
    OneShardStatementHoldsIntZk M sys B pre :=
  let ⟨hdr, hhdr, V, _, hw⟩ := h
  ⟨hdr, hhdr, V, hw⟩

end OneShard

/-! ## Integer balance -/

section Int

/-- The lookup messages of the family of a one-shard tuple are balanced in the field. -/
theorem FieldWitnessZk.balanced {F EF D K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F]
    [ExtensionOps F EF] [Field K] [DecidableEq K] [Inhabited D] {M : StarkModel F EF K}
    {sys : System F D} {B : BatchBounds} {pre : BatchPreamble F D} {hdr : ShardHeader F D}
    {V : ShardTuple sys hdr.active w12 K} (h : FieldWitnessZk M sys B pre hdr V)
    (hhdr : pre.headers = #[hdr]) :
    Balanced (batchItemsJ M sys pre fun h p => projTuple1 _ (oneShardTuple sys hdr V h p)) := by
  rw [batchItemsJ_oneShardTuple hhdr V]
  exact h.2.2.2

/-- **Counting by fingerprint polynomial, one hiding shard.** With the weight check of one shard
and unit batch messages, the senders have an integer lift `S` within
`balanceWeight (oneShardBounds sys B) sys`, and for every fingerprint polynomial their net count
cancels against the multiplicities of the receivers with that fingerprint. -/
theorem FieldWitnessZk.tableBalanceFp {F EF D K : Type} [FieldOps F] [FieldOps EF]
    [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K] [Inhabited D] {char : ℕ}
    [CharP K char] {M : StarkModel F EF K} {sys : System F D} {B : BatchBounds}
    {pre : BatchPreamble F D} {hdr : ShardHeader F D} {V : ShardTuple sys hdr.active w12 K}
    (h : FieldWitnessZk M sys B pre hdr V) (hhdr : pre.headers = #[hdr])
    (hW : oneShardBalanceKeyOk' char B sys = true) (hu : messagesUnitOk pre.messages = true) :
    ∃ S : List (ℤ × List K),
      S.map (fun it => ((it.1 : K), it.2)) = sendersOf (batchItemsJT M sys (keyRecv sys) pre
        fun h p => projTuple1 _ (oneShardTuple sys hdr V h p)) ∧
      (S.map fun it => it.1.natAbs).sum ≤ balanceWeight (oneShardBounds sys B) sys ∧
      TableBalanceBy hornerPoly S (receiversOf (batchItemsJT M sys (keyRecv sys) pre
        fun h p => projTuple1 _ (oneShardTuple sys hdr V h p))) :=
  exists_tableBalanceBy hornerPoly
    (by rw [map_snd_batchItemsJT]; exact fieldBalancedBy_of_balanced (h.balanced hhdr))
    (h.2.2.1 hu) (of_decide_eq_true hW)

/-- **Integer balance up to trailing zeros, one hiding shard.** With the weight check of one shard
and unit batch messages, the trimmed messages sent and received are equal multisets over the
integers (as `FieldWitness.intBalancedTrim`). -/
theorem FieldWitnessZk.intBalancedTrim {F EF D K : Type} [FieldOps F] [FieldOps EF]
    [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K] [Inhabited D] {char : ℕ}
    [CharP K char] {M : StarkModel F EF K} {sys : System F D} {B : BatchBounds}
    {pre : BatchPreamble F D} {hdr : ShardHeader F D} {V : ShardTuple sys hdr.active w12 K}
    (h : FieldWitnessZk M sys B pre hdr V) (hhdr : pre.headers = #[hdr])
    (hW : oneShardBalanceKeyOk' char B sys = true) (hu : messagesUnitOk pre.messages = true) :
    ∃ S R : List (ℤ × List K),
      S.map (fun it => ((it.1 : K), it.2)) = sendersOf (batchItemsJT M sys (keyRecv sys) pre
        fun h p => projTuple1 _ (oneShardTuple sys hdr V h p)) ∧
      (S.map fun it => it.1.natAbs).sum ≤ balanceWeight (oneShardBounds sys B) sys ∧
      TableBalanceBy trimZeros S (receiversOf (batchItemsJT M sys (keyRecv sys) pre
        fun h p => projTuple1 _ (oneShardTuple sys hdr V h p))) ∧
      R.map Prod.snd = (receiversOf (batchItemsJT M sys (keyRecv sys) pre
        fun h p => projTuple1 _ (oneShardTuple sys hdr V h p))).map (fun t => trimZeros t.2) ∧
      (∀ m, ((netBy id R m : ℤ) : K) = (((receiversOf (batchItemsJT M sys (keyRecv sys) pre
        fun h p => projTuple1 _ (oneShardTuple sys hdr V h p))).filter
          fun t => trimZeros t.2 = m).map Prod.fst).sum) ∧
      IntBalancedBy id ((S.map fun it => (it.1, trimZeros it.2)) ++ R) ∧
      sentMsgs ((S.map fun it => (it.1, trimZeros it.2)) ++ R) =
        receivedMsgs ((S.map fun it => (it.1, trimZeros it.2)) ++ R) := by
  obtain ⟨S, hS, hWS, htab⟩ := h.tableBalanceFp hhdr hW hu
  obtain ⟨R, hR, hsum, hint, hsent⟩ := htab.exists_intBalanced_trim
  exact ⟨S, R, hS, hWS, htab.trimZeros_of_hornerPoly, hR, hsum, hint, hsent⟩

/-- **With the channel checks, the field witness of a hiding shard gives the integer witness**, for
the same tuple. -/
theorem FieldWitnessZk.toInt {F EF D K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F]
    [ExtensionOps F EF] [Field K] [DecidableEq K] [Inhabited D] {char : ℕ} [CharP K char]
    {M : StarkModel F EF K} {sys : System F D} {B : BatchBounds} {pre : BatchPreamble F D}
    {hdr : ShardHeader F D} {V : ShardTuple sys hdr.active w12 K}
    (h : FieldWitnessZk M sys B pre hdr V) (hhdr : pre.headers = #[hdr])
    (hkey : oneShardBalanceKeyOk char B sys = true)
    (hstmt : statementOk sys (preambleClaims pre) pre.messages = true) :
    IntWitnessZk M sys B pre hdr V := by
  have hbal := h.balanced hhdr
  obtain ⟨hdeg, hzero, hlift, -⟩ := h
  rw [oneShardBalanceKeyOk, balanceKeyOk, Bool.and_eq_true, decide_eq_true_eq] at hkey
  obtain ⟨hprea, -⟩ := statementOk_spec hstmt
  obtain ⟨S, hS, hW, htab⟩ := exists_tableBalance_of_hasArity
    (by rw [map_snd_batchItemsJT]; exact fieldBalancedBy_of_balanced hbal)
    (hlift (messagesUnitOk_of_statementOk hstmt)) hkey.2 1
    (chanArity M.base.toModel (keyChans sys)) (hasArity_batchItemsJT hkey.1 hprea _ _)
  obtain ⟨R, hR, hsum, hint, hsent⟩ := htab.exists_intBalanced
  refine ⟨hdeg, hzero, S, R, hS, hW, hR,
    fun m => (hsum m).trans (sum_filter_decide_congr _ _ _ _ _), ?_, hint, hsent⟩
  have hSsnd : S.map Prod.snd = (sendersOf (batchItemsJT M sys (keyRecv sys) pre
      fun h p => projTuple1 _ (oneShardTuple sys hdr V h p))).map Prod.snd := by
    rw [← hS, List.map_map]
    rfl
  rw [← batchItemsJ_oneShardTuple hhdr V, List.map_append, hSsnd, hR, ← List.map_append,
    ← map_snd_batchItemsJT M sys (keyRecv sys)]
  exact (perm_senders_append_receivers _).map Prod.snd

/-- **With the channel checks, the field statement of a hiding shard gives the integer
statement.** -/
theorem OneShardStatementHoldsFieldLiftZk.toInt {F EF D K : Type} [FieldOps F] [FieldOps EF]
    [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K] [Inhabited D] {char : ℕ}
    [CharP K char] {M : StarkModel F EF K} {sys : System F D} {B : BatchBounds}
    {pre : BatchPreamble F D} (h : OneShardStatementHoldsFieldLiftZk M sys B pre)
    (hkey : oneShardBalanceKeyOk char B sys = true)
    (hstmt : statementOk sys (preambleClaims pre) pre.messages = true) :
    OneShardStatementHoldsIntZk M sys B pre :=
  let ⟨hdr, hhdr, V, hw⟩ := h
  ⟨hdr, hhdr, V, hw.toInt hhdr hkey hstmt⟩

/-- **With the channel checks, the field statement of a hiding shard for a generated key gives the
integer statement.** -/
theorem OneShardStatementHoldsFieldLiftFixedZk.toInt {F EF D K : Type} [FieldOps F]
    [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K] [Inhabited D]
    {char : ℕ} [CharP K char] {M : StarkModel F EF K} {sys : System F D} {T : FixedTrace F}
    {B : BatchBounds} {pre : BatchPreamble F D}
    (h : OneShardStatementHoldsFieldLiftFixedZk M sys T B pre)
    (hkey : oneShardBalanceKeyOk char B sys = true)
    (hstmt : statementOk sys (preambleClaims pre) pre.messages = true) :
    OneShardStatementHoldsIntFixedZk M sys T B pre :=
  let ⟨hdr, hhdr, V, hfix, hw⟩ := h
  ⟨hdr, hhdr, V, hfix, hw.toInt hhdr hkey hstmt⟩

end Int

end Cryptix.CertiFRI.Exec.Stark

import Cryptix.CertiFRI.Stark.BalanceField
import CryptixProofs.CertiFRI.Exec.Stark.StatementPlain

/-!
# The statement of a batch with lookup balance in the field

`BatchStatementHolds` (`Exec/Stark/SoundnessPinnedFixed.lean`) concludes with integer balance of
the lookup messages, which needs the channel checks `balanceKeyOk` and `statementOk`. Keys whose
circuits are grouped fail them. The statements of this file keep every conjunct of
`BatchStatementHolds` (and `BatchStatementHoldsPlain`) except the integer part, and state lookup
balance as the verifier establishes it: in the field, by fingerprint polynomial
(`Balanced`), across all shards, with the claims and the messages of the batch.

## The witness

`FieldWitness M sys T B pre w` is what a tuple `w` per pair (shard, active circuit) satisfies:

* degrees: every coordinate has degree at most the trace height `2 ^ k` of its pair;
* fixed columns: for a circuit with a fixed trace, its fixed coordinates are the interpolants of
  the columns of its fixed trace in `T`;
* constraints: there are challenges and accumulators at which no constraint value of any pair
  fails on any row;
* sender bound: when the messages of the batch have multiplicity `±1` (`messagesUnitOk`), the
  senders (`keyRecv`) among the lookup messages have an integer lift of total absolute value at
  most `balanceWeight B sys`;
* balance: the lookup messages of the stage-1 projections of the tuples, with the claims and the
  messages of the batch, are `Balanced` in `K`.

`FieldWitnessPlain` is the same for stage-1 tuples, with the fixed coordinates equal to the fixed
traces on every row and every zero vanishing on every row without challenges, in place of the
constraint conjunct.

## What a consumer with count bounds gets

`FieldWitness.tableBalanceFp`: if moreover `balanceWeight B sys < char` (`balanceKeyOk'`), then
for every fingerprint polynomial the integer net count of the senders cancels exactly against
the sum, in `K`, of the multiplicities of the receivers with that fingerprint
(`TableBalanceBy hornerPoly`), and every fingerprint the senders use with a nonzero net count is
the fingerprint of a receiver's message.

A fingerprint polynomial `∑ m_i X ^ i` identifies a message up to trailing zeros: two messages
have the same one exactly when they agree after their trailing zeros are dropped
(`Exec/Stark/TrailingZeros.lean`).

## Contents

* `FieldWitness`, `BatchStatementHoldsField`, `FieldWitnessPlain`,
  `BatchStatementHoldsFieldPlain`.
* `FieldWitness.plain`, `BatchStatementHoldsField.plain`: the plain statement from the other one,
  for plain zeros.
* `FieldWitness.toInt`, `BatchStatementHoldsField.toInt`: with `balanceKeyOk` and `statementOk`,
  the field statement gives `BatchStatementHolds`.
* `FieldWitness.tableBalanceFp`, `FieldWitnessPlain.tableBalanceFp`: the count corollary.
-/

namespace Cryptix.CertiFRI.Exec.Stark

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri Polynomial

variable {F EF D K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Field K] [DecidableEq K]

/-! ## The statements -/

section Defs

variable (M : StarkModel F EF K) (sys : System F D) (T : FixedTrace F)

/-- **What a tuple per pair satisfies in the field statement**: degrees, fixed columns,
constraints at some challenges, the sender bound for unit batch messages, and balance in the
field of the lookup messages of its stage-1 projections with the claims and messages. -/
def FieldWitness (B : BatchBounds) (pre : BatchPreamble F D)
    (w : ℕ → (p : ℕ × ℕ) → Fin (w12 (sys.circuits.getD p.1 default)) → K[X]) : Prop :=
  (∀ q ∈ shardPairs pre, ∀ i,
    (w q.1 q.2.2 i).natDegree ≤ 2 ^ q.2.1.logDegrees.getD q.2.2.2 0) ∧
  (∀ q ∈ shardPairs pre, (sys.preprocessedIndices.getD q.2.2.1 none).isSome →
    ∀ i : Fin (w12 (sys.circuits.getD q.2.2.1 default)),
      (i : ℕ) < (sys.circuits.getD q.2.2.1 default).preprocessedWidth →
        w q.1 q.2.2 i = fixedInterp M T q.2.2.1 i) ∧
  (∃ (β γ : K) (acc0 : ℕ × ShardHeader F D × (ℕ × ℕ) → K)
      (accs : ℕ × ShardHeader F D × (ℕ × ℕ) → Array K),
    ∀ q ∈ shardPairs pre, ¬ CircCFail M sys q.2.1.logDegrees β γ (acc0 q) (accs q) q.2.2
      (colsOfTuple (sys.circuits.getD q.2.2.1 default)
        (qwOf M (sys.circuits.getD q.2.2.1 default)) (w q.1 q.2.2))) ∧
  (messagesUnitOk pre.messages = true →
    IntLift (sendersOf (batchItemsJT M sys (keyRecv sys) pre fun h p => projTuple1 _ (w h p)))
      (balanceWeight B sys)) ∧
  Balanced (batchItemsJ M sys pre fun h p => projTuple1 _ (w h p))

/-- **The statement of a batch for a key generated from the fixed traces `T`, with lookup
balance in the field.** There is a tuple of polynomials per pair (shard, active circuit) of the
preamble satisfying `FieldWitness`. -/
def BatchStatementHoldsField (B : BatchBounds) (pre : BatchPreamble F D) : Prop :=
  ∃ w : ℕ → (p : ℕ × ℕ) → Fin (w12 (sys.circuits.getD p.1 default)) → K[X],
    FieldWitness M sys T B pre w

/-- **What a stage-1 tuple per pair satisfies in the plain field statement**: degrees, fixed
coordinates equal to the fixed traces on every row, every zero vanishing on every row without
lookup trace, public values or challenges, the sender bound for unit batch messages, and balance
in the field of its lookup messages with the claims and messages. -/
def FieldWitnessPlain (B : BatchBounds) (pre : BatchPreamble F D) (w : Selection (K := K) sys) :
    Prop :=
  (∀ q ∈ shardPairs pre, ∀ i,
    (w q.1 q.2.2 i).natDegree ≤ 2 ^ q.2.1.logDegrees.getD q.2.2.2 0) ∧
  (∀ q ∈ shardPairs pre, (sys.preprocessedIndices.getD q.2.2.1 none).isSome →
    ∀ i : Fin (w1 (sys.circuits.getD q.2.2.1 default)),
      (i : ℕ) < (sys.circuits.getD q.2.2.1 default).preprocessedWidth →
        w q.1 q.2.2 i = fixedInterp M T q.2.2.1 i ∧
          ∀ r < 2 ^ q.2.1.logDegrees.getD q.2.2.2 0,
            (w q.1 q.2.2 i).eval (M.gen (q.2.1.logDegrees.getD q.2.2.2 0) ^ r) =
              fixedVal M T q.2.2.1 r i) ∧
  (∀ q ∈ shardPairs pre, ∀ r < 2 ^ q.2.1.logDegrees.getD q.2.2.2 0,
    ∀ z ∈ (sys.circuits.getD q.2.2.1 default).graph.zeros,
      (sweep M.base.toModel (sys.circuits.getD q.2.2.1 default).graph.nodes
        (pointRow (sys.circuits.getD q.2.2.1 default) (2 ^ q.2.1.logDegrees.getD q.2.2.2 0)
          (M.gen (q.2.1.logDegrees.getD q.2.2.2 0))
          { pre := (colsOfTuple (sys.circuits.getD q.2.2.1 default) 0 (w q.1 q.2.2)).pre
            main := (colsOfTuple (sys.circuits.getD q.2.2.1 default) 0 (w q.1 q.2.2)).main
            stage2 := fun _ => 0
            quotient := fun _ => 0 }
          #[] (M.gen (q.2.1.logDegrees.getD q.2.2.2 0) ^ r))).getD z 0 = 0) ∧
  (messagesUnitOk pre.messages = true →
    IntLift (sendersOf (batchItemsJT M sys (keyRecv sys) pre w)) (balanceWeight B sys)) ∧
  Balanced (batchItemsJ M sys pre w)

/-- **The statement of a batch for a key generated from the fixed traces `T`, with every
constraint enforced on every row and lookup balance in the field.** There is a stage-1 tuple per
pair (shard, active circuit) of the preamble satisfying `FieldWitnessPlain`. -/
def BatchStatementHoldsFieldPlain (B : BatchBounds) (pre : BatchPreamble F D) : Prop :=
  ∃ w : Selection (K := K) sys, FieldWitnessPlain M sys T B pre w

end Defs

variable {M : StarkModel F EF K} {sys : System F D} {T : FixedTrace F}

/-! ## Building the witness -/

omit [DecidableEq K] in
/-- A unit multiplicity check gives the integer lift of each message multiplicity. -/
theorem multiplicity_lift_of_messagesUnitOk {pre : BatchPreamble F D}
    (h : messagesUnitOk pre.messages = true) :
    ∀ m ∈ pre.messages.toList, ∃ z : ℤ, M.base.toModel m.multiplicity = (z : K) ∧ z.natAbs ≤ 1 :=
  fun m hm => multiplicity_lift_of_statementOk
    (Array.all_eq_true_iff_forall_mem.mp h m (Array.mem_toList_iff.mp hm))

/-- **The sender bound from the constraints**: for a preamble within the size bounds and the row
budgets, a tuple per pair on whose columns no constraint fails has the sender-bound conjunct of
`FieldWitness`. -/
theorem senderBound_of_not_circCFail {B : BatchBounds} {pre : BatchPreamble F D}
    (hpre : PreOk sys B.toBounds pre) (hrows : RowBudgetOk sys B.toBounds pre) {β γ : K}
    {acc0 : ℕ × ShardHeader F D × (ℕ × ℕ) → K} {accs : ℕ × ShardHeader F D × (ℕ × ℕ) → Array K}
    {w : ℕ → (p : ℕ × ℕ) → Fin (w12 (sys.circuits.getD p.1 default)) → K[X]}
    (hfail : ∀ q ∈ shardPairs pre, ¬ CircCFail M sys q.2.1.logDegrees β γ (acc0 q) (accs q) q.2.2
      (colsOfTuple (sys.circuits.getD q.2.2.1 default) (qwOf M (sys.circuits.getD q.2.2.1 default))
        (w q.1 q.2.2))) :
    messagesUnitOk pre.messages = true →
      IntLift (sendersOf (batchItemsJT M sys (keyRecv sys) pre fun h p => projTuple1 _ (w h p)))
        (balanceWeight B sys) :=
  fun hu => intLift_senders_batchItemsJT hpre hrows hfail (multiplicity_lift_of_messagesUnitOk hu)

/-! ## The plain statement -/

/-- **For plain zeros, the field witness gives the plain field witness** of its stage-1
projections, when every active circuit has the height of its fixed trace. -/
theorem FieldWitness.plain {B : BatchBounds} {pre : BatchPreamble F D}
    {w : ℕ → (p : ℕ × ℕ) → Fin (w12 (sys.circuits.getD p.1 default)) → K[X]}
    (h : FieldWitness M sys T B pre w)
    (hplainC : Admissible.constraintsPlainOk sys = true) (hT : fixedTraceOk sys T = true)
    (hheights : ∀ q ∈ shardPairs pre,
      (sys.circuits.getD q.2.2.1 default).preprocessedHeight = 0 ∨
        2 ^ q.2.1.logDegrees.getD q.2.2.2 0 =
          (sys.circuits.getD q.2.2.1 default).preprocessedHeight) :
    FieldWitnessPlain M sys T B pre fun h p => projTuple1 _ (w h p) := by
  obtain ⟨hdeg, hfix, ⟨β, γ, acc0, accs, hfail⟩, hlift, hbal⟩ := h
  refine ⟨fun q hq i => hdeg q hq _, fun q hq hs i hi => ⟨hfix q hq hs _ hi, fun r hr => ?_⟩,
    ?_, hlift, hbal⟩
  · obtain ⟨-, hph, htwo, hrowsT⟩ := fixedTraceOk_spec hT hs
    have hk : fixedLog T q.2.2.1 = q.2.1.logDegrees.getD q.2.2.2 0 := by
      rcases hheights q hq with h0 | h2
      · rw [h0] at hph
        exact absurd hph (Nat.pos_iff_ne_zero.mp (Nat.two_pow_pos _)).symm
      · rw [fixedLog, hrowsT, ← h2, Nat.log2_two_pow]
    have hlog : fixedLog T q.2.2.1 ≤ TwoAdicOps.twoAdicity (F := F) := by
      rw [fixedLog, hrowsT]
      omega
    have hval := eval_fixedInterp M T q.2.2.1 i hlog (by rw [hk]; exact hr)
    rw [hk] at hval
    show (w q.1 q.2.2 (Fin.castLE (w1_le_w12 _) i)).eval _ = _
    rw [hfix q hq hs _ hi]
    exact hval
  intro q hq r hr z hz
  obtain ⟨k, hnodes, hzeros⟩ := Admissible.constraintsPlainOk_sound_getD hplainC q.2.2.1
  have hzk := hzeros z hz
  obtain ⟨hpre, hmain⟩ := colsOfTuple_projTuple1 (sys.circuits.getD q.2.2.1 default) 0
    (qwOf M (sys.circuits.getD q.2.2.1 default)) (w q.1 q.2.2)
  obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hz
  have hval : (circRowVals M sys q.2.1.logDegrees β γ (acc0 q) (accs q) q.2.2
      (colsOfTuple (sys.circuits.getD q.2.2.1 default)
        (qwOf M (sys.circuits.getD q.2.2.1 default)) (w q.1 q.2.2))
      (M.gen (q.2.1.logDegrees.getD q.2.2.2 0) ^ r)).getD i 0 = 0 := by
    by_contra hne
    exact hfail q hq ⟨r, hr, i, hne⟩
  rw [circRowVals, getD_constraintVals_zero _ _ _ _ _ _ hi,
    Array.getD_eq_getD_getElem? (xs := (sys.circuits.getD q.2.2.1 default).graph.zeros),
    Array.getElem?_eq_getElem hi, Option.getD_some] at hval
  refine (getD_sweep_congr_of_plain _ _ k hnodes ?_ hzk).trans hval
  exact ⟨by simp only [pointRow, hpre], by simp only [pointRow, hpre],
    by simp only [pointRow, hmain], by simp only [pointRow, hmain], rfl, rfl, rfl⟩

/-- **For plain zeros, the field statement implies the plain field statement**, when every
active circuit has the height of its fixed trace. -/
theorem BatchStatementHoldsField.plain {B : BatchBounds} {pre : BatchPreamble F D}
    (h : BatchStatementHoldsField M sys T B pre)
    (hplainC : Admissible.constraintsPlainOk sys = true) (hT : fixedTraceOk sys T = true)
    (hheights : ∀ q ∈ shardPairs pre,
      (sys.circuits.getD q.2.2.1 default).preprocessedHeight = 0 ∨
        2 ^ q.2.1.logDegrees.getD q.2.2.2 0 =
          (sys.circuits.getD q.2.2.1 default).preprocessedHeight) :
    BatchStatementHoldsFieldPlain M sys T B pre :=
  let ⟨_, hw⟩ := h
  ⟨_, hw.plain hplainC hT hheights⟩

/-! ## Counting -/

omit [DecidableEq K] in
/-- **Counting by fingerprint polynomial.** For a field witness, if the messages of the batch
have multiplicity `±1` and the weight bound is below the characteristic, the senders have an
integer lift `S` of total weight at most `balanceWeight B sys`, and for every fingerprint
polynomial the net integer count of the senders with that fingerprint cancels against the sum of
the multiplicities of the receivers with that fingerprint: `TableBalanceBy hornerPoly`. -/
theorem FieldWitness.tableBalanceFp {char : ℕ} [CharP K char] {B : BatchBounds}
    {pre : BatchPreamble F D}
    {w : ℕ → (p : ℕ × ℕ) → Fin (w12 (sys.circuits.getD p.1 default)) → K[X]}
    (h : FieldWitness M sys T B pre w) (hW : balanceKeyOk' char B sys = true)
    (hu : messagesUnitOk pre.messages = true) :
    ∃ S : List (ℤ × List K),
      S.map (fun it => ((it.1 : K), it.2)) =
        sendersOf (batchItemsJT M sys (keyRecv sys) pre fun h p => projTuple1 _ (w h p)) ∧
      (S.map fun it => it.1.natAbs).sum ≤ balanceWeight B sys ∧
      TableBalanceBy hornerPoly S
        (receiversOf (batchItemsJT M sys (keyRecv sys) pre fun h p => projTuple1 _ (w h p))) :=
  exists_tableBalanceBy hornerPoly
    (by rw [map_snd_batchItemsJT]; exact fieldBalancedBy_of_balanced h.2.2.2.2)
    (h.2.2.2.1 hu) (of_decide_eq_true hW)

omit [DecidableEq K] in
/-- **Counting by fingerprint polynomial, plain statement.** As `FieldWitness.tableBalanceFp`. -/
theorem FieldWitnessPlain.tableBalanceFp {char : ℕ} [CharP K char] {B : BatchBounds}
    {pre : BatchPreamble F D} {w : Selection (K := K) sys}
    (h : FieldWitnessPlain M sys T B pre w) (hW : balanceKeyOk' char B sys = true)
    (hu : messagesUnitOk pre.messages = true) :
    ∃ S : List (ℤ × List K),
      S.map (fun it => ((it.1 : K), it.2)) = sendersOf (batchItemsJT M sys (keyRecv sys) pre w) ∧
      (S.map fun it => it.1.natAbs).sum ≤ balanceWeight B sys ∧
      TableBalanceBy hornerPoly S (receiversOf (batchItemsJT M sys (keyRecv sys) pre w)) :=
  exists_tableBalanceBy hornerPoly
    (by rw [map_snd_batchItemsJT]; exact fieldBalancedBy_of_balanced h.2.2.2.2)
    (h.2.2.2.1 hu) (of_decide_eq_true hW)

/-! ## The integer statement -/

/-- **With the channel checks, the field witness gives the integer statement.** -/
theorem FieldWitness.toInt {char : ℕ} [CharP K char] {B : BatchBounds} {pre : BatchPreamble F D}
    {w : ℕ → (p : ℕ × ℕ) → Fin (w12 (sys.circuits.getD p.1 default)) → K[X]}
    (h : FieldWitness M sys T B pre w) (hkey : balanceKeyOk char B sys = true)
    (hstmt : statementOk sys (preambleClaims pre) pre.messages = true) :
    BatchStatementHolds M sys T B pre := by
  obtain ⟨hdeg, hfix, hcon, hlift, hbal⟩ := h
  rw [balanceKeyOk, Bool.and_eq_true, decide_eq_true_eq] at hkey
  obtain ⟨hprea, -⟩ := statementOk_spec hstmt
  obtain ⟨S, hS, hW, htab⟩ := exists_tableBalance_of_hasArity
    (by rw [map_snd_batchItemsJT]; exact fieldBalancedBy_of_balanced hbal)
    (hlift (messagesUnitOk_of_statementOk hstmt)) hkey.2 1
    (chanArity M.base.toModel (keyChans sys)) (hasArity_batchItemsJT hkey.1 hprea _ _)
  obtain ⟨R, hR, hsum, hint, hsent⟩ := htab.exists_intBalanced
  refine ⟨w, hdeg, hfix, hcon, S, R, hS, hW, hR,
    fun m => (hsum m).trans (sum_filter_decide_congr _ _ _ _ _), ?_, hint, hsent⟩
  have hSsnd : S.map Prod.snd = (sendersOf (batchItemsJT M sys (keyRecv sys) pre
      fun h p => projTuple1 _ (w h p))).map Prod.snd := by
    rw [← hS, List.map_map]
    rfl
  rw [List.map_append, hSsnd, hR, ← List.map_append,
    ← map_snd_batchItemsJT M sys (keyRecv sys)]
  exact (perm_senders_append_receivers _).map Prod.snd

/-- **With the channel checks, the field statement gives the integer statement**
`BatchStatementHolds`: the field statement is the stronger of the two wherever both apply. -/
theorem BatchStatementHoldsField.toInt {char : ℕ} [CharP K char] {B : BatchBounds}
    {pre : BatchPreamble F D} (h : BatchStatementHoldsField M sys T B pre)
    (hkey : balanceKeyOk char B sys = true)
    (hstmt : statementOk sys (preambleClaims pre) pre.messages = true) :
    BatchStatementHolds M sys T B pre :=
  let ⟨_, hw⟩ := h
  hw.toInt hkey hstmt

end Cryptix.CertiFRI.Exec.Stark

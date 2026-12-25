import CryptixProofs.CertiFRI.Exec.Stark.Lookups
import CryptixProofs.CertiFRI.Theory.Stark.BalanceWeight
import CryptixProofs.CertiFRI.Theory.Stark.MultiplicityWeight

/-!
# Integer balance of the lookup messages of a batch

The lookup theorems (`Exec/Stark/Lookups.lean` and their tensor, pruned and
multi-arity counterparts) conclude that the lookup messages of an accepted
batch, `allItems`, are balanced *in the field* (`Balanced`). This file turns
that into balance over the integers and into an equality of the multisets of
messages sent and received, under a bound on the weight of the batch.

## Contents

* `fpPoly_eq_hornerPoly`, `fieldBalancedBy_of_balanced`: `Balanced` is balance
  by `hornerPoly` (`Theory/Stark/BalanceWeight.lean`).
* `intBalancedBy_of_balanced`: a list balanced in a field of characteristic
  `p`, with an integer lift of its multiplicities within a weight `W < p`, has
  such a lift that is balanced over the integers by fingerprint polynomial.
  `sent_eq_received_of_balanced`: if moreover the fingerprint polynomial is
  injective on the messages of the list, the lift is balanced message by
  message and the multisets of messages sent and received are equal;
  `sent_eq_received_of_balanced_of_hasArity` for messages whose first `k`
  arguments fix their length.
* `headerRows`, `allItems_eq_batchMsgs`: `allItems` is `batchMsgs`
  (`Theory/Stark/MultiplicityWeight.lean`) on the rows of the decoded columns.
* `itemWeightBound sys B w wmsg`: the weight bound of a batch within the bounds
  `B`, when every circuit `c` has multiplicities bounded by `w c` and every
  message of the preamble by `wmsg`. It is
  `B.shards * ∑_c 2 ^ maxLogDegree * lookups_c * w c + B.shards * B.claims
  + B.messages * wmsg` (`itemWeightBound_eq`), and `itemBound` for unit weights
  (`itemBound_eq_itemWeightBound`).
* `intLift_allItems`, `intLift_allItems_of_bounded`: the messages of a
  preamble within the bounds have an integer lift within `itemWeightBound`,
  when the multiplicities are bounded on the rows of the decoded columns, or on
  every row (`Circuit.MultiplicityBounded`).
* `intBalanced_allItems`, `sent_eq_received_allItems`: field balance of the
  messages of a preamble within the bounds, with `itemWeightBound < p`, gives
  integer balance, and equal multisets of messages sent and received when the
  first `k` arguments of every message fix its length.
  `sent_eq_received_of_batchLookupsBalanced`: the same for the conclusion of
  `soundness_verifyBatch_lookups`.

## Assumptions

* The characteristic `p` of the field is above the weight bound. The weight
  bound counts every row of the tallest trace for every circuit of every
  shard: it is a property of the system and the bounds alone.
* The multiplicities of the circuits are bounded (`Circuit.MultiplicityBounded`
  or `Circuit.MultBoundedAt` on the rows), and those of the preamble messages
  are images of integers bounded by `wmsg`. A table whose multiplicity is a
  main-trace column chosen by the prover is not covered here: nothing bounds
  such a column. `Exec/Stark/BalanceReceiverBatch.lean` treats tables.
* For the multisets of messages, the first `k` arguments of every message fix
  its length (`HasArity`); otherwise messages that differ by trailing zeros are
  identified.
-/

namespace Cryptix.CertiFRI.Stark.Model

open Polynomial

section Fingerprint

variable {K : Type} [Field K]

/-- The fingerprint polynomial is `hornerPoly`: both are `∑_i args_i * X ^ i`
by Horner's rule. -/
theorem fpPoly_eq_hornerPoly (args : List K) : fpPoly args = hornerPoly args := rfl

/-- A balanced list is balanced by `hornerPoly`. -/
theorem fieldBalancedBy_of_balanced {items : List (K × List K)} (h : Balanced items) :
    FieldBalancedBy hornerPoly items := fun q =>
  (sum_filter_decide_congr _ items Prod.fst _ _).trans (h q)

/-- **Balance over the integers.** A list balanced in a field of
characteristic `p`, whose multiplicities have an integer lift within a weight
below `p`, has such a lift that is balanced over the integers: for every
fingerprint polynomial, the integer multiplicities of the items with that
fingerprint add up to zero. -/
theorem intBalancedBy_of_balanced {p : ℕ} [CharP K p] {items : List (K × List K)} {W : ℕ}
    (hbal : Balanced items) (hlift : IntLift items W) (hW : W < p) :
    ∃ zs : List (ℤ × List K), zs.map (fun it => ((it.1 : K), it.2)) = items ∧
      IntBalancedBy hornerPoly zs := by
  obtain ⟨zs, hzs, hsum⟩ := hlift
  refine ⟨zs, hzs, intBalancedBy_of_fieldBalancedBy (K := K) (p := p) hornerPoly ?_
    (Or.inr (lt_of_le_of_lt hsum hW))⟩
  rw [hzs]
  exact fieldBalancedBy_of_balanced hbal

/-- **Messages sent are the messages received.** A list balanced in a field of
characteristic `p`, whose multiplicities have an integer lift within a weight
below `p`, and whose messages lie in a set on which the fingerprint polynomial
is injective, has such a lift that is balanced message by message: the
multiset of the messages sent is that of the messages received. -/
theorem sent_eq_received_of_balanced {p : ℕ} [CharP K p] {items : List (K × List K)} {W : ℕ}
    {S : Set (List K)} (hbal : Balanced items) (hlift : IntLift items W) (hW : W < p)
    (hS : ∀ it ∈ items, it.2 ∈ S) (hinj : Set.InjOn hornerPoly S) :
    ∃ zs : List (ℤ × List K), zs.map (fun it => ((it.1 : K), it.2)) = items ∧
      IntBalancedBy id zs ∧ sentMsgs zs = receivedMsgs zs := by
  obtain ⟨zs, hzs, hbz⟩ := intBalancedBy_of_balanced hbal hlift hW
  have hS' : ∀ it ∈ zs, it.2 ∈ S := fun it hit => by
    have hmem : ((it.1 : K), it.2) ∈ items := by
      rw [← hzs]
      exact List.mem_map_of_mem (f := fun it : ℤ × List K => ((it.1 : K), it.2)) hit
    exact hS _ hmem
  have hid := intBalancedBy_id_of_injOn hornerPoly hS' hinj hbz
  exact ⟨zs, hzs, hid, sent_eq_received hid⟩

/-- `sent_eq_received_of_balanced`, for messages whose first `k` arguments fix
their length. -/
theorem sent_eq_received_of_balanced_of_hasArity {p : ℕ} [CharP K p]
    {items : List (K × List K)} {W : ℕ} (k : ℕ) (arity : List K → ℕ) (hbal : Balanced items)
    (hlift : IntLift items W) (hW : W < p) (harity : ∀ it ∈ items, HasArity k arity it.2) :
    ∃ zs : List (ℤ × List K), zs.map (fun it => ((it.1 : K), it.2)) = items ∧
      IntBalancedBy id zs ∧ sentMsgs zs = receivedMsgs zs :=
  sent_eq_received_of_balanced (S := {m | HasArity k arity m}) hbal hlift hW harity
    (hornerPoly_injOn_hasArity k arity)

end Fingerprint

end Cryptix.CertiFRI.Stark.Model

namespace Cryptix.CertiFRI.Exec.Stark

open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.PcsRbr

variable {F EF D K : Type}

/-! ## The messages of a preamble -/

/-- The row `r` of the active circuit `p.1` at position `p.2` of a shard, as
`headerItems` reads it: the values of the decoded fixed and main columns at the
point of the row, with the selectors, and no public values. -/
noncomputable def headerRows [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
    [Field K] [DecidableEq K] [Inhabited D] (M : StarkModel F EF K) (sys : System F D) (θ : ℝ)
    (com : Compiled.Committed K D) (h : ShardHeader F D) (p : ℕ × ℕ) (r : ℕ) : RowValues K :=
  pointRow (sys.circuits.getD p.1 default) (2 ^ h.logDegrees.getD p.2 0)
    (M.gen (h.logDegrees.getD p.2 0))
    (shardCols M sys θ com h.active h.logDegrees h.stage1Commit default default p.2 p.1)
    #[] (M.gen (h.logDegrees.getD p.2 0) ^ r)

/-- The lookup messages of a preamble are `batchMsgs` on the rows of the
decoded columns. -/
theorem allItems_eq_batchMsgs [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
    [Field K] [DecidableEq K] [Inhabited D] (M : StarkModel F EF K) (sys : System F D) (θ : ℝ)
    (com : Compiled.Committed K D) (pre : BatchPreamble F D) :
    allItems M sys θ com pre = batchMsgs M.base.toModel sys (headerRows M sys θ com) pre :=
  rfl

/-- The weight bound of a batch within the bounds `B`, when every circuit `c`
has multiplicities bounded by `w c` and every message of the preamble by
`wmsg`. -/
def itemWeightBound (sys : System F D) (B : Bounds) (w : Circuit F → ℕ) (wmsg : ℕ) : ℕ :=
  batchWeight sys B.shards B.claims B.messages w wmsg

/-- The weight bound: every lookup of every circuit of every shard on every row
of the tallest trace, every claim with multiplicity one, and the messages of
the preamble. -/
theorem itemWeightBound_eq (sys : System F D) (B : Bounds) (w : Circuit F → ℕ) (wmsg : ℕ) :
    itemWeightBound sys B w wmsg =
      B.shards *
          (sys.circuits.toList.map fun c => 2 ^ sys.maxLogDegree * c.graph.lookups.size * w c).sum
        + B.shards * B.claims + B.messages * wmsg :=
  batchWeight_eq sys B.shards B.claims B.messages w wmsg

/-- For unit weights the weight bound is the bound on the number of messages. -/
theorem itemBound_eq_itemWeightBound [FieldOps F] [TwoAdicOps F] [Inhabited D] [DecidableEq D]
    (sys : System F D) (B : Bounds) : itemBound sys B = itemWeightBound sys B (fun _ => 1) 1 := by
  unfold itemBound itemWeightBound batchWeight
  simp only [Nat.mul_one]

/-- **The messages of a preamble have a small integer lift.** For a preamble
within the bounds, on whose rows the multiplicities of every active circuit `c`
are bounded by `w c`, and whose messages have multiplicities that are images of
integers of absolute value at most `wmsg`, the lookup messages have an integer
lift within `itemWeightBound`. -/
theorem intLift_allItems [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
    [Field K] [DecidableEq K] [Inhabited D] (M : StarkModel F EF K) (sys : System F D) (θ : ℝ)
    (com : Compiled.Committed K D) {B : Bounds} {pre : BatchPreamble F D} {w : Circuit F → ℕ}
    {wmsg : ℕ} (hpre : PreOk sys B pre)
    (hrow : ∀ h ∈ pre.headers.toList, ∀ p ∈ (activeIndices h.active).zipIdx,
      ∀ r < 2 ^ h.logDegrees.getD p.2 0,
        (sys.circuits.getD p.1 default).MultBoundedAt M.base.toModel
          (w (sys.circuits.getD p.1 default)) (headerRows M sys θ com h p r))
    (hmsg : ∀ m ∈ pre.messages.toList,
      ∃ z : ℤ, M.base.toModel m.multiplicity = (z : K) ∧ z.natAbs ≤ wmsg) :
    IntLift (allItems M sys θ com pre) (itemWeightBound sys B w wmsg) := by
  rw [allItems_eq_batchMsgs]
  exact intLift_batchMsgs M.base.toModel sys (headerRows M sys θ com) pre hpre.shards
    (fun h hh =>
      ⟨(hpre.header h (Array.mem_toList_iff.mp hh)).active,
        (hpre.header h (Array.mem_toList_iff.mp hh)).logDegree_le,
        (hpre.header h (Array.mem_toList_iff.mp hh)).claims⟩)
    hrow hpre.messages hmsg

/-- `intLift_allItems` for circuits whose multiplicities are bounded on every
row. -/
theorem intLift_allItems_of_bounded [FieldOps F] [FieldOps EF] [TwoAdicOps F]
    [ExtensionOps F EF] [Field K] [DecidableEq K] [Inhabited D] (M : StarkModel F EF K)
    (sys : System F D) (θ : ℝ) (com : Compiled.Committed K D) {B : Bounds}
    {pre : BatchPreamble F D} {w : Circuit F → ℕ} {wmsg : ℕ} (hpre : PreOk sys B pre)
    (hw : ∀ c ∈ sys.circuits.toList, c.MultiplicityBounded M.base.toModel (w c))
    (hmsg : ∀ m ∈ pre.messages.toList,
      ∃ z : ℤ, M.base.toModel m.multiplicity = (z : K) ∧ z.natAbs ≤ wmsg) :
    IntLift (allItems M sys θ com pre) (itemWeightBound sys B w wmsg) := by
  rw [allItems_eq_batchMsgs]
  exact intLift_batchMsgs_of_bounded M.base.toModel sys (headerRows M sys θ com) pre hpre.shards
    (fun h hh =>
      ⟨(hpre.header h (Array.mem_toList_iff.mp hh)).active,
        (hpre.header h (Array.mem_toList_iff.mp hh)).logDegree_le,
        (hpre.header h (Array.mem_toList_iff.mp hh)).claims⟩)
    hw hpre.messages hmsg

/-! ## Integer balance -/

/-- **The lookup messages of a preamble are balanced over the integers.** If
the messages of a preamble within the bounds are balanced in a field of
characteristic `p`, the multiplicities of every circuit `c` are bounded by
`w c` on every row and those of the preamble messages by `wmsg`, and the weight
bound is below `p`, then the messages have an integer lift that is balanced by
fingerprint polynomial over the integers. -/
theorem intBalanced_allItems [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
    [Field K] [DecidableEq K] [Inhabited D] {p : ℕ} [CharP K p] (M : StarkModel F EF K)
    (sys : System F D) (θ : ℝ) (com : Compiled.Committed K D) {B : Bounds}
    {pre : BatchPreamble F D} {w : Circuit F → ℕ} {wmsg : ℕ}
    (hbal : Balanced (allItems M sys θ com pre)) (hpre : PreOk sys B pre)
    (hw : ∀ c ∈ sys.circuits.toList, c.MultiplicityBounded M.base.toModel (w c))
    (hmsg : ∀ m ∈ pre.messages.toList,
      ∃ z : ℤ, M.base.toModel m.multiplicity = (z : K) ∧ z.natAbs ≤ wmsg)
    (hlt : itemWeightBound sys B w wmsg < p) :
    ∃ zs : List (ℤ × List K), zs.map (fun it => ((it.1 : K), it.2)) = allItems M sys θ com pre ∧
      IntBalancedBy hornerPoly zs :=
  intBalancedBy_of_balanced hbal (intLift_allItems_of_bounded M sys θ com hpre hw hmsg) hlt

/-- **Messages sent are the messages received, for a preamble.** Under the
hypotheses of `intBalanced_allItems`, if the first `k` arguments of every
message fix its length, the messages have an integer lift that is balanced
message by message: the multiset of the messages sent is that of the messages
received. -/
theorem sent_eq_received_allItems [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
    [Field K] [DecidableEq K] [Inhabited D] {p : ℕ} [CharP K p] (M : StarkModel F EF K)
    (sys : System F D) (θ : ℝ) (com : Compiled.Committed K D) {B : Bounds}
    {pre : BatchPreamble F D} {w : Circuit F → ℕ} {wmsg : ℕ} (k : ℕ) (arity : List K → ℕ)
    (hbal : Balanced (allItems M sys θ com pre)) (hpre : PreOk sys B pre)
    (hw : ∀ c ∈ sys.circuits.toList, c.MultiplicityBounded M.base.toModel (w c))
    (hmsg : ∀ m ∈ pre.messages.toList,
      ∃ z : ℤ, M.base.toModel m.multiplicity = (z : K) ∧ z.natAbs ≤ wmsg)
    (hlt : itemWeightBound sys B w wmsg < p)
    (harity : ∀ it ∈ allItems M sys θ com pre, HasArity k arity it.2) :
    ∃ zs : List (ℤ × List K), zs.map (fun it => ((it.1 : K), it.2)) = allItems M sys θ com pre ∧
      IntBalancedBy id zs ∧ sentMsgs zs = receivedMsgs zs :=
  sent_eq_received_of_balanced_of_hasArity k arity hbal
    (intLift_allItems_of_bounded M sys θ com hpre hw hmsg) hlt harity

/-- **Messages sent are the messages received, for an accepted batch.** The
conclusion of `soundness_verifyBatch_lookups` (`BatchLookupsBalanced`) for a
batch whose preamble is within the bounds, with the hypotheses of
`sent_eq_received_allItems`, gives an integer lift of the lookup messages in
which the multiset of the messages sent is that of the messages received. -/
theorem sent_eq_received_of_batchLookupsBalanced [FieldOps F] [FieldOps EF] [TwoAdicOps F]
    [ExtensionOps F EF] [Field K] [DecidableEq K] [Inhabited D] [DecidableEq D] [DecidableEq F]
    [DecidableEq EF] {p : ℕ} [CharP K p] {slots width : ℕ} (M : StarkModel F EF K)
    (sys : System F D) (θ : ℝ) (B : Bounds) {l : Log (SAns F EF D K slots width)}
    {a : BAttempt F EF D} {w : Circuit F → ℕ} {wmsg : ℕ} (k : ℕ) (arity : List K → ℕ)
    (hbal : BatchLookupsBalanced M sys θ B l a) (hpre : PreOk sys B a.preamble)
    (hw : ∀ c ∈ sys.circuits.toList, c.MultiplicityBounded M.base.toModel (w c))
    (hmsg : ∀ m ∈ a.preamble.messages.toList,
      ∃ z : ℤ, M.base.toModel m.multiplicity = (z : K) ∧ z.natAbs ≤ wmsg)
    (hlt : itemWeightBound sys B w wmsg < p)
    (harity : ∀ it ∈ allItems M sys θ
        (M.baseRows (readMsg B (batchFirstMessage sys a.preamble : RawMsg F EF D)
          (committedRow l)).2) a.preamble,
      HasArity k arity it.2) :
    ∃ zs : List (ℤ × List K), zs.map (fun it => ((it.1 : K), it.2)) =
        allItems M sys θ
          (M.baseRows (readMsg B (batchFirstMessage sys a.preamble : RawMsg F EF D)
            (committedRow l)).2) a.preamble ∧
      IntBalancedBy id zs ∧ sentMsgs zs = receivedMsgs zs := by
  have hb : Balanced (allItems M sys θ
      (M.baseRows (readMsg B (batchFirstMessage sys a.preamble : RawMsg F EF D)
        (committedRow l)).2) a.preamble) := hbal
  exact sent_eq_received_allItems M sys θ _ k arity hb hpre hw hmsg hlt harity

end Cryptix.CertiFRI.Exec.Stark

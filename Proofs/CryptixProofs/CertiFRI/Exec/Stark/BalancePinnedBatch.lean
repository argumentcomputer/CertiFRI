import Cryptix.CertiFRI.Stark.Statement
import CryptixProofs.CertiFRI.Exec.Stark.AdmissibleSound
import CryptixProofs.CertiFRI.Exec.Stark.BalanceReceiverBatch
import CryptixProofs.CertiFRI.Exec.Stark.JohnsonPinning
import CryptixProofs.CertiFRI.P3.GoldilocksExt3Model

/-!
# Integer balance of the lookup messages of a pinned batch

The soundness theorem of the pinned batch verifier
(`Exec/Stark/SoundnessPinnedBatch.lean`) concludes, outside its error event, with a witness: one
tuple per pair (shard, active circuit) of the batch, each satisfying the constraints of its
circuit, whose stage-1 messages, together with the claims and the messages of the batch, are
balanced in the field (`Balanced (batchItemsJ …)`). Balance in the field is balance of the
fingerprint polynomials, with multiplicities in the field. This file turns it into balance of
the messages over the integers, under the checks of `Cryptix/CertiFRI/Stark/Statement.lean`.

## The statement

The lookups of a key are senders or table receivers (`keyRecv`): a sender has a multiplicity
that the weight analysis bounds (`keyWeight`), a receiver one the prover chooses. Claims and
messages of the batch are senders, of multiplicity `1` and `±1`. Then:

* the senders have an integer lift `S` of total weight at most `balanceWeight B sys`, below the
  characteristic by `balanceKeyOk`;
* by message (`TableBalanceBy id`): every message the senders send with a nonzero net integer
  count is the message of a receiver, and the receivers of a message have multiplicities
  summing in the field to minus the image of that net count.

Every message carries its channel tag and the arity of the channel (`statementOk`,
`systemArityOk` of `keyChans`), so equal fingerprints are equal messages.

The integer multiset form (`intBalanced_batchItemsJ_of_checks`) assigns integers `R` to the
receivers whose sum over the receivers of each message is minus the net sender count: the
whole lift is balanced message by message over the integers, and the multiset of the messages
sent is that of the messages received. The integer of each receiver is not determined. A table
entry that occurs on several rows, or in several shards, is received on each of them, and only
the sum of their multiplicities is fixed by balance: a prover may split it between the rows in
any way, with summands that need not be images of small integers. `firstLift` gives the whole
count to the first receiver of each message and zero to the others.

## Contents

* `netBy_cons`, `firstLift`, `map_snd_firstLift`, `netBy_id_firstLift`,
  `TableBalanceBy.exists_intBalanced`: integer receivers for table balance by message.
* `keyRecv`, `balanceWeight`: the classification of the lookups of a key and the weight bound.
  `le_keyWeight`, `keyRecv_eq_true_iff`: the receivers are the lookups whose multiplicity the
  analysis does not bound.
* `batchItemsJT`, `map_snd_batchItemsJT`: the lookup messages of a batch for a selection,
  `batchItemsJ`, tagged with their role.
* `statementOk_spec`, `multiplicity_lift_of_statementOk`, `hasArity_batchItemsJT`,
  `intLift_senders_batchItemsJT`: what the checks give.
* `tableBalance_batchItemsJ_of_checks`, `intBalanced_batchItemsJ_of_checks`: **the main
  theorems**.
* `fp3Model_charP`, `GoldilocksExt3.tableBalance_batchItemsJ_of_checks`: the characteristic
  of `Fp3Model` is the Goldilocks prime, and the first main theorem at the Goldilocks model.
-/

/-! ## Integer receivers -/

namespace Cryptix.CertiFRI.Stark.Model

section FirstLift

variable {K α β : Type*}

open Classical

/-- The net multiplicity of a list with one more item in front. -/
theorem netBy_cons (key : α → β) (x : ℤ × α) (zs : List (ℤ × α)) (b : β) :
    netBy key (x :: zs) b = (if key x.2 = b then x.1 else 0) + netBy key zs b := by
  unfold netBy
  rw [List.filter_cons]
  by_cases h : key x.2 = b
  · simp [h]
  · simp [h]

/-- The receivers `T` with integer multiplicities: the first receiver of each message `m` takes
`n m`, every later receiver of `m` takes zero. -/
noncomputable def firstLift (n : α → ℤ) : List (K × α) → List (ℤ × α)
  | [] => []
  | t :: T => (n t.2, t.2) :: firstLift (fun a => if a = t.2 then 0 else n a) T

/-- `firstLift` keeps the messages. -/
theorem map_snd_firstLift (n : α → ℤ) (T : List (K × α)) :
    (firstLift n T).map Prod.snd = T.map Prod.snd := by
  induction T generalizing n with
  | nil => rfl
  | cons t T ih => simp only [firstLift, List.map_cons, ih]

/-- The net multiplicity of a message in `firstLift n T` is `n m` if `m` is a message of `T`,
and zero otherwise. -/
theorem netBy_id_firstLift (n : α → ℤ) (T : List (K × α)) (m : α) :
    netBy id (firstLift n T) m = if m ∈ T.map Prod.snd then n m else 0 := by
  induction T generalizing n with
  | nil => simp [firstLift, netBy]
  | cons t T ih =>
    rw [firstLift, netBy_cons, ih]
    by_cases h : t.2 = m
    · subst h
      simp
    · have h' : m ≠ t.2 := fun e => h e.symm
      simp [h, h']

/-- **Integer receivers for table balance by message.** If the senders `S` and the receivers
`T` satisfy table balance by message, there are integers `R` for the receivers, with the same
messages, whose sum over the receivers of each message has the image of the receivers' sum in
the field: the senders followed by `R` are balanced message by message over the integers, and
the multiset of the messages sent is that of the messages received.

The integer of each receiver is not determined by balance: only their sum over the receivers of
one message is. -/
theorem TableBalanceBy.exists_intBalanced [Ring K] {S : List (ℤ × α)} {T : List (K × α)}
    (h : TableBalanceBy id S T) :
    ∃ R : List (ℤ × α), R.map Prod.snd = T.map Prod.snd ∧
      (∀ m, ((netBy id R m : ℤ) : K) = ((T.filter fun t => id t.2 = m).map Prod.fst).sum) ∧
      IntBalancedBy id (S ++ R) ∧ sentMsgs (S ++ R) = receivedMsgs (S ++ R) := by
  have hnet : ∀ m, m ∉ T.map Prod.snd → netBy id S m = 0 := by
    intro m hm
    by_contra hS
    obtain ⟨t, ht, he⟩ := h.mem m hS
    exact hm (List.mem_map.mpr ⟨t, ht, he⟩)
  have hbal : IntBalancedBy id (S ++ firstLift (fun m => -netBy id S m) T) := by
    intro m
    change netBy id (S ++ firstLift (fun m => -netBy id S m) T) m = 0
    rw [netBy_append, netBy_id_firstLift]
    split
    · exact add_neg_cancel _
    · next hm => rw [hnet m hm, add_zero]
  refine ⟨firstLift (fun m => -netBy id S m) T, map_snd_firstLift _ _, fun m => ?_, hbal,
    sent_eq_received hbal⟩
  rw [netBy_id_firstLift]
  split
  · rw [h.sum m, Int.cast_neg]
  · next hm =>
    have hnil : T.filter (fun t => decide (id t.2 = m)) = [] :=
      List.filter_eq_nil_iff.mpr fun t ht he =>
        hm (List.mem_map.mpr ⟨t, ht, of_decide_eq_true he⟩)
    rw [hnil, List.map_nil, List.sum_nil, Int.cast_zero]

end FirstLift

end Cryptix.CertiFRI.Stark.Model

namespace Cryptix.CertiFRI.Exec.Stark

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Polynomial

variable {F EF D K : Type}

/-! ## The classification of a key and the weight bound -/

section Key

variable [FieldOps F]

/-- **The roles of the lookups of a key**: a lookup is a sender when the weight analysis, with
the constants `0`, `±1` and the columns its circuit forces boolean, bounds its multiplicity by
`keyWeight`, and a table receiver otherwise. Every lookup with a bound is a sender, since
`keyWeight` is the largest bound (`keyRecv_eq_true_iff`). -/
def keyRecv (sys : System F D) : Circuit F → Lookup → Bool :=
  checkedRecv unitWeight (· == 1) fun _ => keyWeight sys

/-- The weight bound of a batch within the bounds `B` (`balanceKeyOk`): the claims, of weight
one, the lookup messages of the traces, of weight at most `keyWeight`, and the messages of the
batch, of weight one. -/
def balanceWeight (B : BatchBounds) (sys : System F D) : ℕ :=
  B.shards * B.claims + B.lookupRows * keyWeight sys + B.messages

omit [FieldOps F] in
/-- A running maximum is at least its start and at least every value it runs over. -/
private theorem le_foldl_max {α : Type} (f : α → ℕ) :
    ∀ (l : List α) (init : ℕ), init ≤ l.foldl (fun acc a => max acc (f a)) init ∧
      ∀ a ∈ l, f a ≤ l.foldl (fun acc a => max acc (f a)) init
  | [], init => ⟨le_rfl, fun _ h => by cases h⟩
  | b :: l, init => by
    obtain ⟨h1, h2⟩ := le_foldl_max f l (max init (f b))
    refine ⟨(le_max_left _ _).trans h1, fun a ha => ?_⟩
    rcases List.mem_cons.mp ha with rfl | ha
    · exact (le_max_right _ _).trans h1
    · exact h2 a ha

/-- The weight of a lookup of a circuit of the key is at most `keyWeight`. -/
theorem le_keyWeight {sys : System F D} {c : Circuit F} (hc : c ∈ sys.circuits) {l : Lookup}
    (hl : l ∈ c.graph.lookups) {x : ℕ}
    (hx : (sweepWeight unitWeight (boolZeroCols (· == 1) c.graph) c.graph.nodes).getD
      l.multiplicity none = some x) : x ≤ keyWeight sys := by
  have hcw : x ≤ circuitWeight c := by
    rw [circuitWeight, ← Array.foldl_toList]
    refine le_of_eq_of_le ?_ ((le_foldl_max (fun w : Option ℕ => w.getD 0) _ 0).2 (some x) ?_)
    · rfl
    · rw [lookupWeights, Array.toList_map, ← hx]
      exact List.mem_map_of_mem (Array.mem_toList_iff.mpr hl)
  rw [keyWeight, ← Array.foldl_toList]
  exact hcw.trans ((le_foldl_max circuitWeight _ 0).2 c (Array.mem_toList_iff.mpr hc))

/-- **The receivers of a key are the lookups without a bound.** A lookup of a circuit of the
key is a table receiver for `keyRecv` exactly when the weight analysis gives no bound on its
multiplicity. -/
theorem keyRecv_eq_true_iff {sys : System F D} {c : Circuit F} (hc : c ∈ sys.circuits)
    {l : Lookup} (hl : l ∈ c.graph.lookups) :
    keyRecv sys c l = true ↔
      (sweepWeight unitWeight (boolZeroCols (· == 1) c.graph) c.graph.nodes).getD
        l.multiplicity none = none := by
  unfold keyRecv checkedRecv lookupRecv senderOk
  cases h : (sweepWeight unitWeight (boolZeroCols (· == 1) c.graph) c.graph.nodes).getD
      l.multiplicity none with
  | none => simp
  | some x => simp [le_keyWeight hc hl h]

end Key

/-! ## The messages of a batch, tagged -/

section Tagged

variable [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K]
  (M : StarkModel F EF K) (sys : System F D)

/-- **The lookup messages of a batch for a selection, tagged with their role**: for every
shard, its public claims (senders) and the messages of its active circuits read off the
selected tuples, each lookup of a circuit `c` as `recv c` classifies it; then the messages of
the batch (senders). -/
noncomputable def batchItemsJT (recv : Circuit F → Lookup → Bool) (pre : BatchPreamble F D)
    (sel : Selection (K := K) sys) : List (Bool × K × List K) :=
  pre.headers.toList.zipIdx.flatMap (fun e =>
      (e.1.claims.toList.map fun c => (false, (1 : K), c.toList.map M.base.toModel)) ++
        (activeIndices e.1.active).zipIdx.flatMap fun p =>
          circuitMsgsT M.base.toModel (sys.circuits.getD p.1 default)
            (recv (sys.circuits.getD p.1 default))
            (fun r => colsPlainRow M sys e.1.logDegrees p
              (colsOfTuple (sys.circuits.getD p.1 default) 0 (sel e.2 p)) r)
            (2 ^ e.1.logDegrees.getD p.2 0)) ++
    pre.messages.toList.map fun m =>
      (false, M.base.toModel m.multiplicity, m.args.toList.map M.base.toModel)

omit [DecidableEq K] in
/-- Without the tags, the lookup messages of a batch for a selection. -/
theorem map_snd_batchItemsJT (recv : Circuit F → Lookup → Bool) (pre : BatchPreamble F D)
    (sel : Selection (K := K) sys) :
    (batchItemsJT M sys recv pre sel).map Prod.snd = batchItemsJ M sys pre sel := by
  simp only [batchItemsJT, batchItemsJ, List.map_append, List.map_flatMap, map_snd_circuitMsgsT,
    List.map_map]
  rfl

end Tagged

/-! ## What the checks give -/

section Checks

variable [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K]
  {M : StarkModel F EF K} {sys : System F D}

omit [TwoAdicOps F] in
/-- **The check on the public statement.** For the claims of a preamble and its messages,
`statementOk` gives the arity check of the preamble for the channels of the key, and every
message has multiplicity `1` or `-1`. -/
theorem statementOk_spec {pre : BatchPreamble F D}
    (h : statementOk sys (preambleClaims pre) pre.messages = true) :
    preambleArityOk (keyChans sys) pre = true ∧
      ∀ m ∈ pre.messages, (m.multiplicity == 1 || m.multiplicity == -1) = true := by
  dsimp only [statementOk] at h
  rw [Bool.and_eq_true] at h
  have hc := Array.all_eq_true_iff_forall_mem.mp h.1
  have hm := Array.all_eq_true_iff_forall_mem.mp h.2
  refine ⟨?_, fun m hmem => ((Bool.and_eq_true _ _).mp (hm m hmem)).2⟩
  rw [preambleArityOk, Bool.and_eq_true]
  refine ⟨Array.all_eq_true_iff_forall_mem.mpr fun hdr hhdr =>
      Array.all_eq_true_iff_forall_mem.mpr fun c hcl => hc c ?_,
    Array.all_eq_true_iff_forall_mem.mpr fun m hmem => ((Bool.and_eq_true _ _).mp (hm m hmem)).1⟩
  exact Array.mem_flatMap.mpr ⟨hdr, hhdr, hcl⟩

omit [DecidableEq K] in
/-- A multiplicity that passes the check of `statementOk` is the image of `1` or `-1`. -/
theorem multiplicity_lift_of_statementOk {x : F} (h : (x == 1 || x == -1) = true) :
    ∃ z : ℤ, M.base.toModel x = (z : K) ∧ z.natAbs ≤ 1 := by
  rcases Bool.or_eq_true _ _ |>.mp h with h1 | h1
  · exact ⟨1, by rw [(M.base.beq_iff _ _).mp h1, M.base.map_one, Int.cast_one], le_rfl⟩
  · exact ⟨-1, by rw [(M.base.beq_iff _ _).mp h1, M.base.map_neg, M.base.map_one, Int.cast_neg,
      Int.cast_one], le_rfl⟩

omit [DecidableEq K] in
/-- **The messages of a batch have their arity**, for a system and a preamble that pass the
arity checks of `chans`, for any classification and selection. -/
theorem hasArity_batchItemsJT {chans : List (F × ℕ)} (hsys : systemArityOk chans sys = true)
    {pre : BatchPreamble F D} (hprea : preambleArityOk chans pre = true)
    (recv : Circuit F → Lookup → Bool) (sel : Selection (K := K) sys) :
    ∀ it ∈ batchItemsJT M sys recv pre sel,
      HasArity 1 (chanArity M.base.toModel chans) it.2.2 := by
  rw [systemArityOk, Bool.and_eq_true] at hsys
  rw [preambleArityOk, Bool.and_eq_true] at hprea
  intro it hit
  rcases List.mem_append.mp hit with hit | hit
  · obtain ⟨e, he, hit⟩ := List.mem_flatMap.mp hit
    have hhdr : e.1 ∈ pre.headers :=
      Array.mem_toList_iff.mp (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp he))
    rcases List.mem_append.mp hit with hit | hit
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hit
      exact hasArity_of_argsArityOk M.base.toModel M.base.beq_iff hsys.1
        (Array.all_eq_true_iff_forall_mem.mp
          (Array.all_eq_true_iff_forall_mem.mp hprea.1 e.1 hhdr) c (Array.mem_toList_iff.mp hc))
    · obtain ⟨p, -, hit⟩ := List.mem_flatMap.mp hit
      exact hasArity_circuitMsgsT M.base.toModel M.base.beq_iff hsys.1
        (circuitArityOk_getD hsys.2 p.1) _ _ _ it hit
  · obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hit
    exact hasArity_of_argsArityOk M.base.toModel M.base.beq_iff hsys.1
      (Array.all_eq_true_iff_forall_mem.mp hprea.2 m (Array.mem_toList_iff.mp hm))

/-- **The senders of a batch have a small integer lift.** For a preamble within the size bounds
and the row budgets, and one tuple per pair (shard, active circuit) on whose columns no
constraint of its circuit fails, the senders of `keyRecv` among the lookup messages of the
stage-1 projections, the claims and the messages of multiplicity `±1` have an integer lift within
`balanceWeight`: the senders of a pair are `2 ^ k * lookups` messages of weight at most
`keyWeight`, and the row budget bounds the sum of `2 ^ k * lookups` over the pairs. -/
theorem intLift_senders_batchItemsJT {B : BatchBounds} {pre : BatchPreamble F D}
    (hpre : PreOk sys B.toBounds pre) (hrows : RowBudgetOk sys B.toBounds pre) {β γ : K}
    {acc0 : ℕ × ShardHeader F D × (ℕ × ℕ) → K} {accs : ℕ × ShardHeader F D × (ℕ × ℕ) → Array K}
    {w : ℕ → (p : ℕ × ℕ) → Fin (w12 (sys.circuits.getD p.1 default)) → K[X]}
    (hfail : ∀ q ∈ shardPairs pre, ¬ CircCFail M sys q.2.1.logDegrees β γ (acc0 q) (accs q) q.2.2
      (colsOfTuple (sys.circuits.getD q.2.2.1 default) (qwOf M (sys.circuits.getD q.2.2.1 default))
        (w q.1 q.2.2)))
    (hmsg : ∀ m ∈ pre.messages.toList,
      ∃ z : ℤ, M.base.toModel m.multiplicity = (z : K) ∧ z.natAbs ≤ 1) :
    IntLift (sendersOf (batchItemsJT M sys (keyRecv sys) pre fun h p => projTuple1 _ (w h p)))
      (balanceWeight B sys) := by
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
          (boolCols_colsPlainRow_of_not_circCFail (hfail _ (mem_shardPairs he hp)) hr)
    · rw [Admissible.headerRows, ← List.sum_map_mul_right]
      exact le_of_eq (congrArg List.sum (List.map_congr_left fun p _ =>
        (Nat.mul_assoc _ _ _).symm))
  · rw [List.sum_map_add, List.sum_map_mul_right]
    exact Nat.add_le_add hclaims (Nat.mul_le_mul_right _ hlookups)
  · obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hit
    exact hmsg m hm
  · rw [List.length_map, Array.length_toList, Nat.mul_one]
    exact hpre.messages

end Checks

/-! ## The main theorems -/

section Main

variable [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K]
  {M : StarkModel F EF K} {sys : System F D}

/-- **Table balance by message for a pinned batch.** Let `pre` be a preamble within the size
bounds and the row budgets of `B` (`BatchCoveredPinned`), and `w` one tuple per pair (shard,
active circuit) of `pre` on whose columns no constraint of its circuit fails, at any challenges
and accumulators, and whose stage-1 projections have lookup messages, with the claims and the
messages of the batch, balanced in a field of characteristic `char` (the witness of the negated
`BatchViolatesPinnedJ`). If the key passes `balanceKeyOk char B` and the claims and messages of
the batch pass `statementOk`, then the senders of `keyRecv` (claims, batch messages, and the
lookups whose multiplicity the analysis bounds) have an integer lift `S` of total weight at most
`balanceWeight B sys < char`, every message they send with a nonzero net integer count is the
message of a table receiver, and the receivers of each message have multiplicities summing in
the field to minus the image of its net count. -/
theorem tableBalance_batchItemsJ_of_checks {char : ℕ} [CharP K char] {B : BatchBounds}
    {pre : BatchPreamble F D} (hpre : PreOk sys B.toBounds pre)
    (hrows : RowBudgetOk sys B.toBounds pre) {β γ : K}
    {acc0 : ℕ × ShardHeader F D × (ℕ × ℕ) → K} {accs : ℕ × ShardHeader F D × (ℕ × ℕ) → Array K}
    {w : ℕ → (p : ℕ × ℕ) → Fin (w12 (sys.circuits.getD p.1 default)) → K[X]}
    (hfail : ∀ q ∈ shardPairs pre, ¬ CircCFail M sys q.2.1.logDegrees β γ (acc0 q) (accs q) q.2.2
      (colsOfTuple (sys.circuits.getD q.2.2.1 default) (qwOf M (sys.circuits.getD q.2.2.1 default))
        (w q.1 q.2.2)))
    (hbal : Balanced (batchItemsJ M sys pre fun h p => projTuple1 _ (w h p)))
    (hkey : balanceKeyOk char B sys = true)
    (hstmt : statementOk sys (preambleClaims pre) pre.messages = true) :
    ∃ S : List (ℤ × List K),
      S.map (fun it => ((it.1 : K), it.2)) =
        sendersOf (batchItemsJT M sys (keyRecv sys) pre fun h p => projTuple1 _ (w h p)) ∧
      (S.map fun it => it.1.natAbs).sum ≤ balanceWeight B sys ∧
      TableBalanceBy id S
        (receiversOf (batchItemsJT M sys (keyRecv sys) pre fun h p => projTuple1 _ (w h p))) := by
  rw [balanceKeyOk, Bool.and_eq_true, decide_eq_true_eq] at hkey
  obtain ⟨hprea, hmult⟩ := statementOk_spec hstmt
  exact exists_tableBalance_of_hasArity
    (by rw [map_snd_batchItemsJT]; exact fieldBalancedBy_of_balanced hbal)
    (intLift_senders_batchItemsJT hpre hrows hfail fun m hm =>
      multiplicity_lift_of_statementOk (hmult m (Array.mem_toList_iff.mp hm)))
    hkey.2 1 (chanArity M.base.toModel (keyChans sys)) (hasArity_batchItemsJT hkey.1 hprea _ _)

/-- **Integer balance of the messages of a pinned batch.** Under the hypotheses of
`tableBalance_batchItemsJ_of_checks`, there are integers for all lookup messages of the batch:
`S` for the senders, an integer lift of their multiplicities of total weight at most
`balanceWeight B sys`, and `R` for the table receivers, whose sum over the receivers of each
message is, in the field, the sum of their multiplicities. Together they carry exactly the
messages of the batch, are balanced message by message over the integers, and the multiset of
the messages sent is that of the messages received.

The integers `R` of the individual receivers are not determined: a table entry repeated on
several rows or in several shards is received once per row, and balance fixes only the sum of
the multiplicities of its rows, which a prover may split in any way. -/
theorem intBalanced_batchItemsJ_of_checks {char : ℕ} [CharP K char] {B : BatchBounds}
    {pre : BatchPreamble F D} (hpre : PreOk sys B.toBounds pre)
    (hrows : RowBudgetOk sys B.toBounds pre) {β γ : K}
    {acc0 : ℕ × ShardHeader F D × (ℕ × ℕ) → K} {accs : ℕ × ShardHeader F D × (ℕ × ℕ) → Array K}
    {w : ℕ → (p : ℕ × ℕ) → Fin (w12 (sys.circuits.getD p.1 default)) → K[X]}
    (hfail : ∀ q ∈ shardPairs pre, ¬ CircCFail M sys q.2.1.logDegrees β γ (acc0 q) (accs q) q.2.2
      (colsOfTuple (sys.circuits.getD q.2.2.1 default) (qwOf M (sys.circuits.getD q.2.2.1 default))
        (w q.1 q.2.2)))
    (hbal : Balanced (batchItemsJ M sys pre fun h p => projTuple1 _ (w h p)))
    (hkey : balanceKeyOk char B sys = true)
    (hstmt : statementOk sys (preambleClaims pre) pre.messages = true) :
    ∃ S R : List (ℤ × List K),
      S.map (fun it => ((it.1 : K), it.2)) =
        sendersOf (batchItemsJT M sys (keyRecv sys) pre fun h p => projTuple1 _ (w h p)) ∧
      (S.map fun it => it.1.natAbs).sum ≤ balanceWeight B sys ∧
      R.map Prod.snd = (receiversOf (batchItemsJT M sys (keyRecv sys) pre
        fun h p => projTuple1 _ (w h p))).map Prod.snd ∧
      (∀ m, ((netBy id R m : ℤ) : K) = (((receiversOf (batchItemsJT M sys (keyRecv sys) pre
        fun h p => projTuple1 _ (w h p))).filter fun t => t.2 = m).map Prod.fst).sum) ∧
      ((S ++ R).map Prod.snd).Perm
        ((batchItemsJ M sys pre fun h p => projTuple1 _ (w h p)).map Prod.snd) ∧
      IntBalancedBy id (S ++ R) ∧ sentMsgs (S ++ R) = receivedMsgs (S ++ R) := by
  obtain ⟨S, hS, hW, htab⟩ :=
    tableBalance_batchItemsJ_of_checks hpre hrows hfail hbal hkey hstmt
  obtain ⟨R, hR, hsum, hint, hsent⟩ := htab.exists_intBalanced
  refine ⟨S, R, hS, hW, hR, fun m => (hsum m).trans (sum_filter_decide_congr _ _ _ _ _), ?_,
    hint, hsent⟩
  have hSsnd : S.map Prod.snd = (sendersOf (batchItemsJT M sys (keyRecv sys) pre
      fun h p => projTuple1 _ (w h p))).map Prod.snd := by
    rw [← hS, List.map_map]
    rfl
  rw [List.map_append, hSsnd, hR, ← List.map_append,
    ← map_snd_batchItemsJT M sys (keyRecv sys)]
  exact (perm_senders_append_receivers _).map Prod.snd

end Main

end Cryptix.CertiFRI.Exec.Stark

/-! ## The Goldilocks model -/

namespace Cryptix.CertiFRI.P3

open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Exec.Stark Polynomial

/-- `Fp3Model` has characteristic the Goldilocks prime: it contains `ZMod Goldilocks.order`. -/
theorem fp3Model_charP : CharP Fp3Model Goldilocks.order :=
  charP_of_injective_ringHom Fp3Model.embedHom_injective Goldilocks.order

/-- **Table balance by message for a pinned batch, Goldilocks.**
`tableBalance_batchItemsJ_of_checks`
at the Goldilocks model `GoldilocksExt3.starkModel`, with `balanceKeyOk` at the Goldilocks
prime. -/
theorem GoldilocksExt3.tableBalance_batchItemsJ_of_checks {D : Type} {sys : System Goldilocks D}
    {B : BatchBounds} {pre : BatchPreamble Goldilocks D}
    (hpre : PreOk sys B.toBounds pre) (hrows : RowBudgetOk sys B.toBounds pre) {β γ : Fp3Model}
    {acc0 : ℕ × ShardHeader Goldilocks D × (ℕ × ℕ) → Fp3Model}
    {accs : ℕ × ShardHeader Goldilocks D × (ℕ × ℕ) → Array Fp3Model}
    {w : ℕ → (p : ℕ × ℕ) → Fin (w12 (sys.circuits.getD p.1 default)) → Fp3Model[X]}
    (hfail : ∀ q ∈ shardPairs pre, ¬ CircCFail GoldilocksExt3.starkModel sys q.2.1.logDegrees β γ
      (acc0 q) (accs q) q.2.2 (colsOfTuple (sys.circuits.getD q.2.2.1 default)
        (qwOf GoldilocksExt3.starkModel (sys.circuits.getD q.2.2.1 default)) (w q.1 q.2.2)))
    (hbal : Balanced (batchItemsJ GoldilocksExt3.starkModel sys pre
      fun h p => projTuple1 _ (w h p)))
    (hkey : balanceKeyOk Goldilocks.order B sys = true)
    (hstmt : statementOk sys (preambleClaims pre) pre.messages = true) :
    ∃ S : List (ℤ × List Fp3Model),
      S.map (fun it => ((it.1 : Fp3Model), it.2)) =
        sendersOf (batchItemsJT GoldilocksExt3.starkModel sys (keyRecv sys) pre
          fun h p => projTuple1 _ (w h p)) ∧
      (S.map fun it => it.1.natAbs).sum ≤ balanceWeight B sys ∧
      TableBalanceBy id S (receiversOf (batchItemsJT GoldilocksExt3.starkModel sys (keyRecv sys)
        pre fun h p => projTuple1 _ (w h p))) :=
  haveI := fp3Model_charP
  Exec.Stark.tableBalance_batchItemsJ_of_checks hpre hrows hfail hbal hkey hstmt

end Cryptix.CertiFRI.P3

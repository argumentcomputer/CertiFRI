import CryptixProofs.CertiFRI.Exec.Stark.SoundnessPinnedFixed
import CryptixProofs.CertiFRI.Exec.Stark.JohnsonShardBall

/-!
# The statement of a batch of one shard

The statement of the pinned verifier, `BatchStatementHolds M sys T B pre`, asks for one tuple of
polynomials per pair (shard, active circuit) of the preamble and bounds the weight of the integer
balance by `balanceWeight B sys`, which reads the row budgets `B.rows` and `B.lookupRows`. For a
preamble of a single shard there is one tuple per active circuit, and the row budgets are bounded
by the key alone: every trace height is at most `2 ^ maxLogDegree`, and every circuit is active at
most once (`oneShardBounds`).

A witness of a single shard is one shard-wide tuple `V` (`ShardTuple`), whose `pre + main`
projection has lookup messages `allTupleItems` balanced in the field. Read as a family indexed by
the pairs of the preamble (`oneShardTuple`), it has the same lookup messages as the family of
the pinned statement (`batchItemsJ_oneShardTuple`), so the checks on the key and on the statement
turn its field balance into integer balance.

## Main results

* `oneShardBounds`, `oneShardBalanceKeyOk`, `OneShardStatementHolds`.
* `headerRows_le_of_headerOk`: the weighted rows of a header within the bounds are at most those
  of all circuits at the maximal trace height.
* `batchItemsJ_oneShardTuple`: the lookup messages of the family read off `V`.
* `oneShardStatementHolds_of_witness`: a shard-wide witness gives the statement.
-/

namespace Cryptix.CertiFRI.Exec.Stark

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Polynomial

/-! ## The bounds of one shard -/

section Bounds

variable {F D : Type} [FieldOps F]

/-- **The bounds of one shard**: those of `B`, with one shard, and the row budgets bounded by the
key: every circuit active once at the maximal trace height `2 ^ maxLogDegree`, for the rows, and
times its number of lookups, for the lookup rows. -/
def oneShardBounds (sys : System F D) (B : BatchBounds) : BatchBounds where
  shards := 1
  claims := B.claims
  messages := B.messages
  len := B.len
  rows := (sys.circuits.toList.map fun _ => 2 ^ sys.maxLogDegree).sum
  lookupRows := (sys.circuits.toList.map fun c => 2 ^ sys.maxLogDegree * c.graph.lookups.size).sum

/-- The key check of integer balance for one shard, in characteristic `p`: `balanceKeyOk` for the
bounds of one shard. -/
def oneShardBalanceKeyOk (p : ℕ) (B : BatchBounds) (sys : System F D) : Bool :=
  balanceKeyOk p (oneShardBounds sys B) sys

end Bounds

variable {F EF D K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Field K] [DecidableEq K] [Inhabited D] [DecidableEq D] [DecidableEq F] [DecidableEq EF]

/-! ## The statement -/

section Statement

variable (M : StarkModel F EF K) (sys : System F D) (T : FixedTrace F)

/-- **The statement of a batch of one shard for a key generated from the fixed traces `T`**:
the statement `BatchStatementHolds` for the bounds of one shard. There is one tuple of polynomials
for every active circuit of the shard, with one coordinate per fixed, main and stage-2 column of
the circuit, such that every coordinate has degree at most the trace height of the circuit; for a
circuit with a fixed trace, its fixed coordinates are the interpolants of the columns of its fixed
trace in `T`; at some challenges and accumulators every constraint value of every circuit vanishes
on every row of its trace; and the lookup messages, with the claims of the shard and the messages
of the batch, are balanced over the integers message by message, the senders carrying a total
weight at most `balanceWeight (oneShardBounds sys B) sys`. -/
def OneShardStatementHolds (B : BatchBounds) (pre : BatchPreamble F D) : Prop :=
  BatchStatementHolds M sys T (oneShardBounds sys B) pre

end Statement

/-! ## The rows of one shard -/

section Rows

variable {sys : System F D}

omit [FieldOps F] [TwoAdicOps F] [Inhabited D] [DecidableEq D] [DecidableEq F] in
/-- **The weighted rows of a header within the bounds** are at most those of all circuits at the
maximal trace height: every trace height is at most `2 ^ maxLogDegree`, and the active circuits
are distinct circuits of the key. -/
theorem headerRows_le_of_headerOk {B : Bounds} {hdr : ShardHeader F D} (hok : HeaderOk sys B hdr)
    (w : Circuit F → ℕ) :
    Admissible.headerRows w sys hdr ≤
      (sys.circuits.toList.map fun c => 2 ^ sys.maxLogDegree * w c).sum := by
  unfold Admissible.headerRows
  calc _ ≤ ((activeIndices hdr.active).zipIdx.map fun p =>
          2 ^ sys.maxLogDegree * w (sys.circuits.getD p.1 default)).sum :=
        List.sum_le_sum fun p _ =>
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (hok.logDegree_le _))
    _ = ((activeIndices hdr.active).map fun ci =>
          2 ^ sys.maxLogDegree * w (sys.circuits.getD ci default)).sum := by
        conv_rhs => rw [← List.zipIdx_map_fst 0 (activeIndices hdr.active), List.map_map]
        rfl
    _ ≤ _ := by
        have hl : sys.circuits.toList =
            (List.range sys.circuits.size).map fun ci => sys.circuits.getD ci default := by
          refine List.ext_getElem (by simp) fun i h₁ _ => ?_
          simp at h₁
          simp [h₁]
        rw [hl, List.map_map, ← hok.active]
        exact List.Sublist.sum_le_sum (List.Sublist.map _ List.filter_sublist)
          fun _ _ => Nat.zero_le _

omit [FieldOps F] [TwoAdicOps F] [Inhabited D] [DecidableEq D] [DecidableEq F] in
/-- A preamble of one shard within the bounds is within the bounds of one shard. -/
theorem preOk_oneShardBounds {B : BatchBounds} {pre : BatchPreamble F D} {hdr : ShardHeader F D}
    (hpre : PreOk sys B.toBounds pre) (hhdr : pre.headers = #[hdr]) :
    PreOk sys (oneShardBounds sys B).toBounds pre :=
  ⟨by rw [hhdr]; exact le_rfl, fun h hh => ⟨(hpre.header h hh).active,
    (hpre.header h hh).logDegrees,
    (hpre.header h hh).logDegree_le, (hpre.header h hh).claims, (hpre.header h hh).claim_len⟩,
    hpre.messages, hpre.message_len⟩

omit [FieldOps F] [TwoAdicOps F] [Inhabited D] [DecidableEq D] [DecidableEq F] in
/-- **A preamble of one shard within the bounds is within the row budgets of one shard.** -/
theorem rowBudgetOk_oneShardBounds {B : BatchBounds} {pre : BatchPreamble F D}
    {hdr : ShardHeader F D} (hpre : PreOk sys B.toBounds pre) (hhdr : pre.headers = #[hdr]) :
    RowBudgetOk sys (oneShardBounds sys B).toBounds pre := by
  have hok : HeaderOk sys B.toBounds hdr := hpre.header hdr (by rw [hhdr]; simp)
  have hrows : ∀ w : Circuit F → ℕ,
      Admissible.preambleRows w sys pre = Admissible.headerRows w sys hdr := by
    intro w
    simp [Admissible.preambleRows, hhdr]
  refine ⟨?_, ?_⟩
  · rw [hrows]
    have h1 := headerRows_le_of_headerOk hok (fun _ => 1)
    simp only [mul_one] at h1
    exact h1
  · rw [hrows]
    exact headerRows_le_of_headerOk hok _

end Rows

/-! ## The family of a shard-wide tuple -/

section Family

variable (sys : System F D)

/-- **The family of a shard-wide tuple**: the tuple of the active circuit at position `pos` of
`V`, for the pair `(ci, pos)` of every shard, laid out coordinate by coordinate; zero beyond the
active circuits. -/
noncomputable def oneShardTuple (hdr : ShardHeader F D) (V : ShardTuple sys hdr.active w12 K) :
    ℕ → (p : ℕ × ℕ) → Fin (w12 (sys.circuits.getD p.1 default)) → K[X] :=
  fun _ p j => if h : p.2 < (activeIndices hdr.active).length then tupleAt (V ⟨p.2, h⟩) j else 0

variable {sys}

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [DecidableEq K] [DecidableEq D]
  [DecidableEq F] [DecidableEq EF] in
/-- At an active circuit of the shard, the family is the tuple of `V`. -/
theorem oneShardTuple_pair {hdr : ShardHeader F D} (V : ShardTuple sys hdr.active w12 K) (h : ℕ)
    (i : Fin (activeIndices hdr.active).length) :
    oneShardTuple sys hdr V h ((activeIndices hdr.active)[i], i.val) = V i := by
  funext j
  have hj : (j : ℕ) < w12 (sys.circuits.getD (activeIndices hdr.active)[i] default) := j.isLt
  show (if h : (i : ℕ) < (activeIndices hdr.active).length then tupleAt (V ⟨i, h⟩) j else 0) =
    V i j
  simp only [i.isLt, ↓reduceDIte]
  show (if h : (j : ℕ) < w12 (sys.circuits.getD (activeIndices hdr.active)[i] default) then
    V i ⟨j, h⟩ else 0) = V i j
  simp only [hj, ↓reduceDIte]

omit [FieldOps F] [Inhabited D] [DecidableEq D] [DecidableEq F] in
/-- The pairs of a preamble of one shard are its active circuits, at shard `0`. -/
theorem exists_eq_of_mem_shardPairs {pre : BatchPreamble F D} {hdr : ShardHeader F D}
    (hhdr : pre.headers = #[hdr]) {q : ℕ × ShardHeader F D × (ℕ × ℕ)} (hq : q ∈ shardPairs pre) :
    ∃ i : Fin (activeIndices hdr.active).length,
      q = (0, hdr, ((activeIndices hdr.active)[i], i.val)) := by
  rw [shardPairs, hhdr] at hq
  obtain ⟨e, he, hq⟩ := List.mem_flatMap.mp hq
  have he' : e = (hdr, 0) := by simpa using he
  subst he'
  obtain ⟨⟨ci, pos⟩, hp, rfl⟩ := List.mem_map.mp hq
  obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hp)
  exact ⟨⟨pos, hlt⟩, by simp [heq]⟩

omit [FieldOps F] [TwoAdicOps F] [DecidableEq K] [DecidableEq D] [DecidableEq F] [DecidableEq EF] in
/-- The columns of a `pre + main` tuple have no stage-2 and no quotient coordinates. -/
theorem colsOfTuple_w1 (c : Circuit F) {m : ℕ} (hm : m ≤ c.preprocessedWidth + c.mainWidth)
    (s : Fin m → K[X]) :
    colsOfTuple c 0 s =
      { pre := (colsOfTuple c 0 s).pre, main := (colsOfTuple c 0 s).main,
        stage2 := fun _ => 0, quotient := fun _ => 0 } := by
  have h2 : ∀ j, (colsOfTuple c 0 s).stage2 j = 0 := by
    intro j
    simp only [colsOfTuple, tupleAt]
    split_ifs <;> first | rfl | (exfalso; omega)
  have hq : ∀ j, (colsOfTuple c 0 s).quotient j = 0 := by
    intro j
    simp [colsOfTuple]
  generalize colsOfTuple c 0 s = X at h2 hq ⊢
  obtain ⟨p, m, s2, qu⟩ := X
  dsimp only at h2 hq ⊢
  rw [show s2 = fun _ => 0 from funext h2, show qu = fun _ => 0 from funext hq]

variable {M : StarkModel F EF K}

omit [DecidableEq K] [DecidableEq D] [DecidableEq F] [DecidableEq EF] in
/-- **The lookup messages of the family of a shard-wide tuple** are those of the tuple: the
claims of the shard, the messages of its active circuits read off the `pre + main` coordinates,
and the messages of the batch. -/
theorem batchItemsJ_oneShardTuple {pre : BatchPreamble F D} {hdr : ShardHeader F D}
    (hhdr : pre.headers = #[hdr]) (V : ShardTuple sys hdr.active w12 K) :
    batchItemsJ M sys pre (fun h p => projTuple1 _ (oneShardTuple sys hdr V h p)) =
      allTupleItems M sys pre hdr (projShard01 sys V) := by
  have hz : (activeIndices hdr.active).zipIdx =
      (List.finRange (activeIndices hdr.active).length).map fun i =>
        ((activeIndices hdr.active)[i], i.val) := by
    refine List.ext_getElem (by simp) fun n h₁ _ => ?_
    simp [List.getElem_zipIdx]
  rw [batchItemsJ, allTupleItems, headerTupleItems, shardTupleLookupItems, hhdr]
  simp only [List.zipIdx_singleton, List.flatMap_cons, List.flatMap_nil,
    List.append_nil]
  rw [hz, List.flatMap_map]
  congr 2
  congr 1
  funext i
  dsimp only [Function.comp]
  rw [oneShardTuple_pair]
  unfold stage1Items colsItems
  congr 1
  funext r
  unfold colsPlainRow tuplePlainRow
  rw [colsOfTuple_w1 _ (le_refl (w01 _)) (projShard01 sys V i)]
  rfl

end Family

/-! ## The statement from a shard-wide witness -/

section Main

variable {M : StarkModel F EF K} {sys : System F D} {T : FixedTrace F}

omit [DecidableEq D] [DecidableEq F] [DecidableEq EF] in
/-- **A shard-wide witness gives the statement of one shard.** Let the preamble have the single
header `hdr`, within the bounds `B`, and `V` one tuple per active circuit of `hdr`, of degree at
most the trace height of its circuit, whose fixed coordinates are the interpolants of `T`, on
whose columns no constraint fails at the challenges `β`, `γ` and the accumulators, and whose
`pre + main` projection has lookup messages, with the claims and the messages of the batch,
balanced in a field of characteristic `char`. If the key passes `oneShardBalanceKeyOk char B` and
the claims and messages pass `statementOk`, the statement of one shard holds. -/
theorem oneShardStatementHolds_of_witness {char : ℕ} [CharP K char] {B : BatchBounds}
    {pre : BatchPreamble F D} {hdr : ShardHeader F D} (hpre : PreOk sys B.toBounds pre)
    (hhdr : pre.headers = #[hdr]) {V : ShardTuple sys hdr.active w12 K}
    (hdeg : ∀ i j, (V i j).degree < (2 ^ hdr.logDegrees.getD i.val 0 + 1 : ℕ))
    (hfixedV : ∀ i : Fin (activeIndices hdr.active).length,
      (sys.preprocessedIndices.getD (activeIndices hdr.active)[i] none).isSome →
      ∀ j : Fin (w12 (sys.circuits.getD (activeIndices hdr.active)[i] default)),
        (j : ℕ) < (sys.circuits.getD (activeIndices hdr.active)[i] default).preprocessedWidth →
          V i j = fixedInterp M T (activeIndices hdr.active)[i] j)
    {β γ acc0 : K} {accs : Array K}
    (hok : ∀ i : Fin (activeIndices hdr.active).length,
      ¬ CircCFail M sys hdr.logDegrees β γ acc0 accs ((activeIndices hdr.active)[i], i.val)
        (colsOfTuple (sys.circuits.getD (activeIndices hdr.active)[i] default)
          (qwOf M (sys.circuits.getD (activeIndices hdr.active)[i] default)) (V i)))
    (hbal : Balanced (allTupleItems M sys pre hdr (projShard01 sys V)))
    (hkey : oneShardBalanceKeyOk char B sys = true)
    (hstmt : statementOk sys (preambleClaims pre) pre.messages = true) :
    OneShardStatementHolds M sys T B pre := by
  set w := oneShardTuple sys hdr V with hw
  have hfail : ∀ q ∈ shardPairs pre, ¬ CircCFail M sys q.2.1.logDegrees β γ
      ((fun _ => acc0 : ℕ × ShardHeader F D × (ℕ × ℕ) → K) q)
      ((fun _ => accs : ℕ × ShardHeader F D × (ℕ × ℕ) → Array K) q) q.2.2
      (colsOfTuple (sys.circuits.getD q.2.2.1 default)
        (qwOf M (sys.circuits.getD q.2.2.1 default)) (w q.1 q.2.2)) := by
    intro q hq
    obtain ⟨i, rfl⟩ := exists_eq_of_mem_shardPairs hhdr hq
    simp only [hw]
    rw [oneShardTuple_pair]
    exact hok i
  obtain ⟨S, R, hS, hW, hR, hsum, hperm, hint, hsent⟩ :=
    intBalanced_batchItemsJ_of_checks (B := oneShardBounds sys B) (w := w)
      (preOk_oneShardBounds hpre hhdr) (rowBudgetOk_oneShardBounds hpre hhdr) hfail
      (by rw [hw, batchItemsJ_oneShardTuple hhdr]; exact hbal) hkey hstmt
  refine ⟨w, fun q hq j => ?_, fun q hq hfix j hj => ?_,
    ⟨_, _, _, _, hfail⟩, S, R, hS, hW, hR, hsum, hperm, hint, hsent⟩
  · obtain ⟨i, rfl⟩ := exists_eq_of_mem_shardPairs hhdr hq
    simp only [hw]
    rw [oneShardTuple_pair]
    exact natDegree_le_iff_degree_le.mpr (Order.le_of_lt_succ (by exact_mod_cast hdeg i j))
  · obtain ⟨i, rfl⟩ := exists_eq_of_mem_shardPairs hhdr hq
    simp only [hw]
    rw [oneShardTuple_pair]
    exact hfixedV i hfix j hj

end Main

end Cryptix.CertiFRI.Exec.Stark

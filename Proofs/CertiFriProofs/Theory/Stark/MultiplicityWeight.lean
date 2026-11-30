import Mathlib
import CertiFri.Stark.System
import CertiFri.Stark.Verifier
import CertiFriProofs.Theory.Stark.Graph
import CertiFriProofs.Theory.Stark.BalanceWeight

/-!
# Integer bounds on the multiplicities of a circuit

The lookups of a circuit send, on every row, a message with the multiplicity
its graph computes on that row. Turning balance in the field into balance over
the integers (`BalanceWeight.lean`, `BalanceInt.lean`) needs each
multiplicity to be the image of a small integer. This file states that
property and gives a syntactic sufficient condition for it.

## Contents

* `Circuit.MultBoundedAt ι c w v`: on the row `v`, the multiplicity of every
  lookup of `c` is the image of an integer of absolute value at most `w`.
  `Circuit.MultiplicityBounded ι c w`: this holds on every row, whatever the
  values of the columns, the public values and the selectors.
* `circuitMsgs`: the messages a circuit sends on rows (the definition of
  `circuitItems`, `Air.lean`). `intLift_circuitMsgs`: on `n` rows on which the
  multiplicities are bounded by `w`, they have an integer lift within
  `n * (lookups * w)`.
* `sweepWeight`: an analysis of the graph that bounds the absolute value of a
  node as an integer, for nodes built from constants with known integer
  values, boolean columns, sums, differences, products and negations.
  `getD_sweep_lift`: the bound is sound on a row on which the boolean columns
  are `0` or `1`.
* `multWeightOk`: a check that the analysis bounds every multiplicity by `w`.
  `Circuit.multBoundedAt_of_multWeightOk` and
  `Circuit.multiplicityBounded_of_multWeightOk`: what it gives, on a row whose
  boolean columns are boolean, and on every row when no column is assumed
  boolean.
* `sum_zipIdx_fst`, `sum_activeIndices_le_sum_circuits`: sums over the active
  circuits of a bitmap, by position, are at most the sums over all circuits.
* `shardMsgs`, `batchMsgs`: the messages of a shard and of a batch, for given
  rows of the active circuits (`headerItems` and `allItems` of
  `Exec/Stark/Preamble.lean` on the rows of the decoded columns).
  `batchWeight`: the weight bound
  `shards * ∑_c 2 ^ maxLogDegree * lookups_c * w c + shards * claims
  + messages * wmsg` (`batchWeight_eq`). `intLift_shardMsgs`,
  `intLift_batchMsgs`, `intLift_batchMsgs_of_bounded`: the messages of a batch
  within the size bounds have an integer lift within `batchWeight`.

## Assumptions

The analysis takes two parameters, each with a hypothesis that makes it
sound:

* `cw : F → Option ℕ`, an integer bound for a constant of the graph, with
  `ConstLift ι cw`: whenever `cw c = some x`, the constant `c` is, in the
  model, the image of an integer of absolute value at most `x`. For a prime
  field this is a check on the canonical representative of `c` (at most `x`,
  or at least `p - x`).
* `boolCol : ColRef → Bool`, the columns taken to be boolean, with
  `BoolCols boolCol v`: on the row `v` each of them is `0` or `1`. That a
  column is boolean is a consequence of other constraints of the circuit
  (a zero `b * (b - 1)`) on the rows of the trace, not a property of the
  graph alone, so it is a hypothesis on the row; `Booleanity.lean` derives it
  from such zeros.

The selectors are not in the analysis: on the rows of the trace domain the
first-row selector is the number of rows on the first row, and the other two
are not small integers.
-/

namespace CertiFri.Stark.Model

open CertiFri.Stark

variable {F K : Type}

/-! ## Bounded multiplicities -/

section Bounded

variable [CommRing K]

/-- On the row `v`, the multiplicity of every lookup of the circuit is the
image of an integer of absolute value at most `w`. -/
def _root_.CertiFri.Stark.Circuit.MultBoundedAt (ι : F → K) (c : Circuit F) (w : ℕ)
    (v : RowValues K) : Prop :=
  ∀ l ∈ c.graph.lookups, ∃ z : ℤ,
    (sweep ι c.graph.nodes v).getD l.multiplicity 0 = (z : K) ∧ z.natAbs ≤ w

/-- On every row, whatever the values of the columns, the public values and
the selectors, the multiplicity of every lookup of the circuit is the image of
an integer of absolute value at most `w`. -/
def _root_.CertiFri.Stark.Circuit.MultiplicityBounded (ι : F → K) (c : Circuit F) (w : ℕ) :
    Prop :=
  ∀ v : RowValues K, c.MultBoundedAt ι w v

/-- The messages a circuit sends on rows: for each of the `n` rows and each
lookup, the value of the multiplicity and the values of the arguments, where
`rows r` are the values of row `r`. The same definition as `circuitItems`
(`Air.lean`). -/
def circuitMsgs (ι : F → K) (c : Circuit F) (rows : ℕ → RowValues K) (n : ℕ) :
    List (K × List K) :=
  (List.range n).flatMap fun r =>
    c.graph.lookups.toList.map fun l =>
      ((sweep ι c.graph.nodes (rows r)).getD l.multiplicity 0,
        l.args.toList.map fun a => (sweep ι c.graph.nodes (rows r)).getD a 0)

/-- **The messages of a circuit have a small integer lift.** On `n` rows on
which the multiplicities of a circuit are bounded by `w`, the messages it
sends have an integer lift within `n * (lookups * w)`. -/
theorem intLift_circuitMsgs (ι : F → K) (c : Circuit F) (rows : ℕ → RowValues K) (n w : ℕ)
    (h : ∀ r < n, c.MultBoundedAt ι w (rows r)) :
    IntLift (circuitMsgs ι c rows n) (n * (c.graph.lookups.size * w)) := by
  unfold circuitMsgs
  have hall := intLift_flatMap_const (List.range n) (fun r =>
      c.graph.lookups.toList.map fun l =>
        ((sweep ι c.graph.nodes (rows r)).getD l.multiplicity 0,
          l.args.toList.map fun a => (sweep ι c.graph.nodes (rows r)).getD a 0))
    (c.graph.lookups.size * w) fun r hr => by
      have hl := intLift_of_forall (c.graph.lookups.toList.map fun l =>
          ((sweep ι c.graph.nodes (rows r)).getD l.multiplicity 0,
            l.args.toList.map fun a => (sweep ι c.graph.nodes (rows r)).getD a 0)) w
        fun it hit => by
          obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hit
          exact h r (List.mem_range.mp hr) l (Array.mem_toList_iff.mp hl)
      rwa [List.length_map, Array.length_toList] at hl
  rwa [List.length_range] at hall

end Bounded

/-! ## A syntactic bound -/

section Analysis

/-- Two optional bounds combined by `f`, when both are known. -/
def bound₂ (f : ℕ → ℕ → ℕ) : Option ℕ → Option ℕ → Option ℕ
  | some x, some y => some (f x y)
  | _, _ => none

/-- A combined bound is known only when both bounds are. -/
theorem bound₂_eq_some {f : ℕ → ℕ → ℕ} {a b : Option ℕ} {x : ℕ} (h : bound₂ f a b = some x) :
    ∃ xa xb, a = some xa ∧ b = some xb ∧ x = f xa xb := by
  cases a with
  | none => cases h
  | some xa =>
    cases b with
    | none => cases h
    | some xb => exact ⟨xa, xb, rfl, rfl, (Option.some.inj h).symm⟩

/-- A bound on the absolute value of a node as an integer, given bounds `buf`
for the nodes before it: `cw c` for a constant `c`, `1` for a column of
`boolCol`, the sum of the bounds for a sum or a difference, their product for
a product, the bound of the operand for a negation. Nothing is known about
the other nodes, or about a reference to a node with no known bound. -/
def nodeWeight (cw : F → Option ℕ) (boolCol : ColRef → Bool) (buf : Array (Option ℕ)) :
    Node F → Option ℕ
  | .const c => cw c
  | .var col => if boolCol col then some 1 else none
  | .add a b => bound₂ (· + ·) (buf.getD a none) (buf.getD b none)
  | .sub a b => bound₂ (· + ·) (buf.getD a none) (buf.getD b none)
  | .mul a b => bound₂ (· * ·) (buf.getD a none) (buf.getD b none)
  | .neg a => buf.getD a none
  | .pub _ => none
  | .isFirstRow => none
  | .isLastRow => none
  | .isTransition => none

/-- The bounds of all nodes, first to last, as `sweep` computes their values. -/
def sweepWeight (cw : F → Option ℕ) (boolCol : ColRef → Bool) (nodes : Array (Node F)) :
    Array (Option ℕ) :=
  nodes.foldl (fun buf node => buf.push (nodeWeight cw boolCol buf node)) #[]

/-- The bounds for the constants are sound: a constant with a bound `x` is,
in the model, the image of an integer of absolute value at most `x`. -/
def ConstLift [CommRing K] (ι : F → K) (cw : F → Option ℕ) : Prop :=
  ∀ c x, cw c = some x → ∃ z : ℤ, ι c = (z : K) ∧ z.natAbs ≤ x

/-- On the row `v`, every column of `boolCol` is `0` or `1`. -/
def BoolCols [CommRing K] (boolCol : ColRef → Bool) (v : RowValues K) : Prop :=
  ∀ col, boolCol col = true → varVal v col = 0 ∨ varVal v col = 1

variable [CommRing K]

/-- A read of a buffer after a push: the pushed value at the old size, the old
read elsewhere. -/
private theorem getD_push {α : Type} (buf : Array α) (x d : α) (i : ℕ) :
    (buf.push x).getD i d = if i = buf.size then x else buf.getD i d := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_push]
  split <;> rfl

/-- The bound of one node is sound, given sound bounds for the nodes before
it. -/
private theorem nodeVal_lift (ι : F → K) (cw : F → Option ℕ) (boolCol : ColRef → Bool)
    {v : RowValues K} (hc : ConstLift ι cw) (hv : BoolCols boolCol v) {buf : Array K}
    {wbuf : Array (Option ℕ)}
    (hbuf : ∀ i x, wbuf.getD i none = some x → ∃ z : ℤ, buf.getD i 0 = (z : K) ∧ z.natAbs ≤ x)
    (node : Node F) {x : ℕ} (hx : nodeWeight cw boolCol wbuf node = some x) :
    ∃ z : ℤ, nodeVal ι v buf node = (z : K) ∧ z.natAbs ≤ x := by
  cases node with
  | const c => exact hc c x hx
  | var col =>
    simp only [nodeWeight] at hx
    split at hx
    · next hb =>
      obtain rfl := (Option.some.inj hx).symm
      rcases hv col hb with h0 | h1
      · exact ⟨0, by simp only [nodeVal, h0, Int.cast_zero], Nat.zero_le _⟩
      · exact ⟨1, by simp only [nodeVal, h1, Int.cast_one], le_refl _⟩
    · cases hx
  | pub index => cases hx
  | isFirstRow => cases hx
  | isLastRow => cases hx
  | isTransition => cases hx
  | add a b =>
    obtain ⟨xa, xb, ha, hb, rfl⟩ := bound₂_eq_some hx
    obtain ⟨za, hza, hwa⟩ := hbuf a xa ha
    obtain ⟨zb, hzb, hwb⟩ := hbuf b xb hb
    exact ⟨za + zb, by simp only [nodeVal, hza, hzb, Int.cast_add],
      (Int.natAbs_add_le za zb).trans (Nat.add_le_add hwa hwb)⟩
  | sub a b =>
    obtain ⟨xa, xb, ha, hb, rfl⟩ := bound₂_eq_some hx
    obtain ⟨za, hza, hwa⟩ := hbuf a xa ha
    obtain ⟨zb, hzb, hwb⟩ := hbuf b xb hb
    exact ⟨za - zb, by simp only [nodeVal, hza, hzb, Int.cast_sub],
      (Int.natAbs_sub_le za zb).trans (Nat.add_le_add hwa hwb)⟩
  | mul a b =>
    obtain ⟨xa, xb, ha, hb, rfl⟩ := bound₂_eq_some hx
    obtain ⟨za, hza, hwa⟩ := hbuf a xa ha
    obtain ⟨zb, hzb, hwb⟩ := hbuf b xb hb
    exact ⟨za * zb, by simp only [nodeVal, hza, hzb, Int.cast_mul],
      by rw [Int.natAbs_mul]; exact Nat.mul_le_mul hwa hwb⟩
  | neg a =>
    obtain ⟨za, hza, hwa⟩ := hbuf a x hx
    exact ⟨-za, by simp only [nodeVal, hza, Int.cast_neg], by rw [Int.natAbs_neg]; exact hwa⟩

/-- `getD_sweep_lift`, for the folds over a list of nodes from two buffers of
the same size whose bounds are sound. -/
private theorem foldl_lift (ι : F → K) (cw : F → Option ℕ) (boolCol : ColRef → Bool)
    {v : RowValues K} (hc : ConstLift ι cw) (hv : BoolCols boolCol v) (l : List (Node F))
    (buf : Array K) (wbuf : Array (Option ℕ)) (hsize : buf.size = wbuf.size)
    (hbuf : ∀ i x, wbuf.getD i none = some x → ∃ z : ℤ, buf.getD i 0 = (z : K) ∧ z.natAbs ≤ x)
    (i x : ℕ)
    (hx : (l.foldl (fun buf node => buf.push (nodeWeight cw boolCol buf node)) wbuf).getD i none
      = some x) :
    ∃ z : ℤ, (l.foldl (fun buf node => buf.push (nodeVal ι v buf node)) buf).getD i 0 = (z : K) ∧
      z.natAbs ≤ x := by
  induction l generalizing buf wbuf with
  | nil => exact hbuf i x hx
  | cons node l ih =>
    rw [List.foldl_cons] at hx
    rw [List.foldl_cons]
    refine ih _ _ (by rw [Array.size_push, Array.size_push, hsize]) (fun j y hy => ?_) hx
    rw [getD_push] at hy
    rw [getD_push, hsize]
    split
    · next hj =>
      rw [ite_eq_left hj] at hy
      exact nodeVal_lift ι cw boolCol hc hv hbuf node hy
    · next hj =>
      rw [ite_eq_right hj] at hy
      exact hbuf j y hy

/-- **The bounds of the analysis are sound.** On a row on which the columns of
`boolCol` are `0` or `1`, with sound bounds for the constants, a node with a
bound `x` has a value that is the image of an integer of absolute value at
most `x`. -/
theorem getD_sweep_lift (ι : F → K) (cw : F → Option ℕ) (boolCol : ColRef → Bool)
    {v : RowValues K} (hc : ConstLift ι cw) (hv : BoolCols boolCol v) (nodes : Array (Node F))
    {i x : ℕ} (h : (sweepWeight cw boolCol nodes).getD i none = some x) :
    ∃ z : ℤ, (sweep ι nodes v).getD i 0 = (z : K) ∧ z.natAbs ≤ x := by
  rw [sweepWeight, ← Array.foldl_toList] at h
  rw [sweep, ← Array.foldl_toList]
  refine foldl_lift ι cw boolCol hc hv nodes.toList #[] #[] rfl (fun j y hy => ?_) i x h
  simp [Array.getD_eq_getD_getElem?] at hy

/-- The check that the analysis bounds the multiplicity of every lookup of the
circuit by `w`. -/
def multWeightOk (cw : F → Option ℕ) (boolCol : ColRef → Bool) (c : Circuit F) (w : ℕ) :
    Bool :=
  c.graph.lookups.all fun l =>
    match (sweepWeight cw boolCol c.graph.nodes).getD l.multiplicity none with
    | some x => decide (x ≤ w)
    | none => false

/-- **The check bounds the multiplicities on a row.** If the check passes, the
bounds for the constants are sound and the columns of `boolCol` are `0` or `1`
on the row `v`, the multiplicities of the circuit on `v` are bounded by `w`. -/
theorem _root_.CertiFri.Stark.Circuit.multBoundedAt_of_multWeightOk {ι : F → K}
    {cw : F → Option ℕ} {boolCol : ColRef → Bool} {c : Circuit F} {w : ℕ}
    (hok : multWeightOk cw boolCol c w = true) (hc : ConstLift ι cw) {v : RowValues K}
    (hv : BoolCols boolCol v) : c.MultBoundedAt ι w v := by
  intro l hl
  have hl' := Array.all_eq_true_iff_forall_mem.mp hok l hl
  revert hl'
  split
  · next x hx =>
    intro hxw
    obtain ⟨z, hz, hzx⟩ := getD_sweep_lift ι cw boolCol hc hv c.graph.nodes hx
    exact ⟨z, hz, hzx.trans (of_decide_eq_true hxw)⟩
  · intro h
    cases h

/-- **The check bounds the multiplicities on every row**, when no column is
taken to be boolean. -/
theorem _root_.CertiFri.Stark.Circuit.multiplicityBounded_of_multWeightOk {ι : F → K}
    {cw : F → Option ℕ} {c : Circuit F} {w : ℕ}
    (hok : multWeightOk cw (fun _ => false) c w = true) (hc : ConstLift ι cw) :
    c.MultiplicityBounded ι w :=
  fun _ => c.multBoundedAt_of_multWeightOk hok hc fun _ h => by cases h

end Analysis

/-! ## Sums over the active circuits -/

section Active

variable {D : Type}

/-- A sum over the positions of a list, of a function of the element, is the
sum over the list. -/
theorem sum_zipIdx_fst (l : List ℕ) (g : ℕ → ℕ) :
    ((l.zipIdx).map fun p => g p.1).sum = (l.map g).sum := by
  conv_rhs => rw [← List.zipIdx_map_fst 0 l, List.map_map]
  rfl

/-- The circuits of a system, read by position. -/
private theorem toList_circuits (sys : System F D) :
    sys.circuits.toList =
      (List.range sys.circuits.size).map fun ci => sys.circuits.getD ci default := by
  refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
  simp at h₁
  simp [h₁]

/-- A sum over the active circuits of a bitmap with one bit per circuit is at
most the sum over all circuits. -/
theorem sum_activeIndices_le_sum_circuits (sys : System F D) {active : Array Bool}
    (hsize : active.size = sys.circuits.size) (f : Circuit F → ℕ) :
    ((activeIndices active).map fun ci => f (sys.circuits.getD ci default)).sum ≤
      (sys.circuits.toList.map f).sum := by
  rw [toList_circuits, List.map_map, ← hsize]
  exact List.Sublist.sum_le_sum (List.Sublist.map _ List.filter_sublist) fun _ _ => Nat.zero_le _

/-- An active circuit of a bitmap with one bit per circuit is a circuit of the
system. -/
theorem getD_mem_circuits (sys : System F D) {active : Array Bool}
    (hsize : active.size = sys.circuits.size) {p : ℕ × ℕ}
    (hp : p ∈ (activeIndices active).zipIdx) :
    sys.circuits.getD p.1 default ∈ sys.circuits.toList := by
  have hmem : p.1 ∈ activeIndices active :=
    List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hp)
  have hlt : p.1 < sys.circuits.size := by
    rw [← hsize]
    exact List.mem_range.mp (List.mem_filter.mp hmem).1
  rw [toList_circuits]
  exact List.mem_map.mpr ⟨p.1, List.mem_range.mpr hlt, rfl⟩

end Active

/-! ## The messages of a batch -/

section Batch

variable {D : Type} [CommRing K]

/-- The messages of one shard: its public claims, each with multiplicity one,
and what its active circuits send on the rows of their traces, where
`rowsOf h p r` are the values of row `r` of the active circuit `p.1` at
position `p.2`. With the rows read off the decoded columns, this is
`headerItems` (`Exec/Stark/Preamble.lean`). -/
def shardMsgs (ι : F → K) (sys : System F D)
    (rowsOf : ShardHeader F D → ℕ × ℕ → ℕ → RowValues K) (h : ShardHeader F D) :
    List (K × List K) :=
  (h.claims.toList.map fun c => ((1 : K), c.toList.map ι)) ++
    (activeIndices h.active).zipIdx.flatMap fun p =>
      circuitMsgs ι (sys.circuits.getD p.1 default) (rowsOf h p) (2 ^ h.logDegrees.getD p.2 0)

/-- The messages of a batch: those of every shard, and the messages of the
preamble with their multiplicities. With the rows read off the decoded
columns, this is `allItems` (`Exec/Stark/Preamble.lean`). -/
def batchMsgs (ι : F → K) (sys : System F D)
    (rowsOf : ShardHeader F D → ℕ × ℕ → ℕ → RowValues K) (pre : BatchPreamble F D) :
    List (K × List K) :=
  pre.headers.toList.flatMap (shardMsgs ι sys rowsOf) ++
    pre.messages.toList.map fun m => (ι m.multiplicity, m.args.toList.map ι)

/-- The weight bound of a batch with at most `shards` shards of at most
`claims` claims each and at most `messages` messages in the preamble, when
every circuit `c` has multiplicities bounded by `w c` and every message of the
preamble by `wmsg`: every circuit of every shard on `2 ^ maxLogDegree` rows,
every claim with multiplicity one, and the messages of the preamble. -/
def batchWeight (sys : System F D) (shards claims messages : ℕ) (w : Circuit F → ℕ)
    (wmsg : ℕ) : ℕ :=
  shards * (claims +
    (sys.circuits.toList.map fun c => 2 ^ sys.maxLogDegree * (c.graph.lookups.size * w c)).sum)
    + messages * wmsg

/-- The weight bound, as a sum of the contributions of the circuits, of the
claims and of the preamble. -/
theorem batchWeight_eq (sys : System F D) (shards claims messages : ℕ) (w : Circuit F → ℕ)
    (wmsg : ℕ) :
    batchWeight sys shards claims messages w wmsg =
      shards *
          (sys.circuits.toList.map fun c => 2 ^ sys.maxLogDegree * c.graph.lookups.size * w c).sum
        + shards * claims + messages * wmsg := by
  unfold batchWeight
  simp only [Nat.mul_assoc]
  ring

/-- **The messages of a shard have a small integer lift.** For a header with
one activation bit per circuit, trace heights at most `2 ^ maxLogDegree` and at
most `claims` claims, on whose rows the multiplicities of every active circuit
`c` are bounded by `w c`, the messages have an integer lift within
`claims + ∑_c 2 ^ maxLogDegree * lookups_c * w c`. -/
theorem intLift_shardMsgs (ι : F → K) (sys : System F D)
    (rowsOf : ShardHeader F D → ℕ × ℕ → ℕ → RowValues K) (h : ShardHeader F D) {claims : ℕ}
    {w : Circuit F → ℕ} (hactive : h.active.size = sys.circuits.size)
    (hlog : ∀ pos, h.logDegrees.getD pos 0 ≤ sys.maxLogDegree)
    (hclaims : h.claims.size ≤ claims)
    (hrow : ∀ p ∈ (activeIndices h.active).zipIdx, ∀ r < 2 ^ h.logDegrees.getD p.2 0,
      (sys.circuits.getD p.1 default).MultBoundedAt ι (w (sys.circuits.getD p.1 default))
        (rowsOf h p r)) :
    IntLift (shardMsgs ι sys rowsOf h) (claims +
      (sys.circuits.toList.map fun c =>
        2 ^ sys.maxLogDegree * (c.graph.lookups.size * w c)).sum) := by
  unfold shardMsgs
  refine IntLift.append ?_ ?_
  · refine (intLift_of_forall _ 1 fun it hit => ?_).mono ?_
    · obtain ⟨c, -, rfl⟩ := List.mem_map.mp hit
      exact ⟨1, Int.cast_one.symm, le_refl _⟩
    · rw [List.length_map, Array.length_toList, Nat.mul_one]
      exact hclaims
  · refine (intLift_flatMap _ _ (fun p => 2 ^ sys.maxLogDegree *
        ((sys.circuits.getD p.1 default).graph.lookups.size *
          w (sys.circuits.getD p.1 default))) fun p hp => ?_).mono ?_
    · exact (intLift_circuitMsgs ι _ _ _ _ (hrow p hp)).mono
        (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (hlog _)))
    · exact (sum_zipIdx_fst (activeIndices h.active) fun ci => 2 ^ sys.maxLogDegree *
          ((sys.circuits.getD ci default).graph.lookups.size *
            w (sys.circuits.getD ci default))).trans_le
        (sum_activeIndices_le_sum_circuits sys hactive fun c =>
          2 ^ sys.maxLogDegree * (c.graph.lookups.size * w c))

/-- **The messages of a batch have a small integer lift.** For a preamble with
at most `shards` headers, each with one activation bit per circuit, trace
heights at most `2 ^ maxLogDegree` and at most `claims` claims, on whose rows
the multiplicities of every active circuit `c` are bounded by `w c`, and with
at most `messages` messages whose multiplicities are images of integers of
absolute value at most `wmsg`, the messages of the batch have an integer lift
within `batchWeight`. -/
theorem intLift_batchMsgs (ι : F → K) (sys : System F D)
    (rowsOf : ShardHeader F D → ℕ × ℕ → ℕ → RowValues K) (pre : BatchPreamble F D)
    {shards claims messages wmsg : ℕ} {w : Circuit F → ℕ}
    (hshards : pre.headers.size ≤ shards)
    (hheader : ∀ h ∈ pre.headers.toList, h.active.size = sys.circuits.size ∧
      (∀ pos, h.logDegrees.getD pos 0 ≤ sys.maxLogDegree) ∧ h.claims.size ≤ claims)
    (hrow : ∀ h ∈ pre.headers.toList, ∀ p ∈ (activeIndices h.active).zipIdx,
      ∀ r < 2 ^ h.logDegrees.getD p.2 0,
        (sys.circuits.getD p.1 default).MultBoundedAt ι (w (sys.circuits.getD p.1 default))
          (rowsOf h p r))
    (hmessages : pre.messages.size ≤ messages)
    (hmsg : ∀ m ∈ pre.messages.toList, ∃ z : ℤ, ι m.multiplicity = (z : K) ∧ z.natAbs ≤ wmsg) :
    IntLift (batchMsgs ι sys rowsOf pre) (batchWeight sys shards claims messages w wmsg) := by
  unfold batchMsgs batchWeight
  refine IntLift.append ?_ ?_
  · refine (intLift_flatMap_const _ _ (claims + (sys.circuits.toList.map fun c =>
        2 ^ sys.maxLogDegree * (c.graph.lookups.size * w c)).sum) fun h hh => ?_).mono ?_
    · obtain ⟨ha, hl, hc⟩ := hheader h hh
      exact intLift_shardMsgs ι sys rowsOf h ha hl hc (hrow h hh)
    · rw [Array.length_toList]
      exact Nat.mul_le_mul_right _ hshards
  · refine (intLift_of_forall _ wmsg fun it hit => ?_).mono ?_
    · obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hit
      exact hmsg m hm
    · rw [List.length_map, Array.length_toList]
      exact Nat.mul_le_mul_right _ hmessages

/-- `intLift_batchMsgs` for circuits whose multiplicities are bounded on every
row (`Circuit.MultiplicityBounded`). -/
theorem intLift_batchMsgs_of_bounded (ι : F → K) (sys : System F D)
    (rowsOf : ShardHeader F D → ℕ × ℕ → ℕ → RowValues K) (pre : BatchPreamble F D)
    {shards claims messages wmsg : ℕ} {w : Circuit F → ℕ}
    (hshards : pre.headers.size ≤ shards)
    (hheader : ∀ h ∈ pre.headers.toList, h.active.size = sys.circuits.size ∧
      (∀ pos, h.logDegrees.getD pos 0 ≤ sys.maxLogDegree) ∧ h.claims.size ≤ claims)
    (hw : ∀ c ∈ sys.circuits.toList, c.MultiplicityBounded ι (w c))
    (hmessages : pre.messages.size ≤ messages)
    (hmsg : ∀ m ∈ pre.messages.toList, ∃ z : ℤ, ι m.multiplicity = (z : K) ∧ z.natAbs ≤ wmsg) :
    IntLift (batchMsgs ι sys rowsOf pre) (batchWeight sys shards claims messages w wmsg) :=
  intLift_batchMsgs ι sys rowsOf pre hshards hheader
    (fun h hh p hp r _ =>
      hw _ (getD_mem_circuits sys (hheader h hh).1 hp) (rowsOf h p r))
    hmessages hmsg

end Batch

end CertiFri.Stark.Model

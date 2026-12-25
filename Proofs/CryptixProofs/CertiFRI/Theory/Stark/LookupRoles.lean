import CryptixProofs.CertiFRI.Theory.Stark.MultiplicityWeight
import CryptixProofs.CertiFRI.Theory.Stark.BalanceReceiver
import CryptixProofs.CertiFRI.Theory.Stark.SweepNodes

/-!
# Senders and table receivers of a circuit

The lookups of a circuit are of two kinds. A *sender* has a multiplicity the
weight analysis of `MultiplicityWeight.lean` bounds: a constant `±1`, a
boolean column, a sum or product of such. A *table receiver* has a
multiplicity that is a column the prover fills (`m(0)` in a table of
multi-stark, pulled as `-m(0)`), which nothing bounds. This file classifies the
lookups of a circuit by the analysis, tags the messages of a batch with their
role, and bounds the weight of the senders, so that `exists_tableBalanceBy`
(`BalanceReceiver.lean`) applies to a batch.

## Contents

* `senderOk cw boolCol nodes w l`: the analysis bounds the multiplicity of `l`
  by `w`. `lookupRecv cw boolCol c w`: the classification, a lookup is a
  receiver exactly when it is not such a sender.
* `Circuit.SendersBoundedAt ι c recv w v`: on the row `v`, every lookup that
  `recv` does not classify as a receiver has a multiplicity that is the image
  of an integer of absolute value at most `w`.
  `Circuit.sendersBoundedAt_lookupRecv`: the classification gives it on a row
  whose boolean columns are boolean.
* `rolesOk`: the check that every lookup is a sender or has as multiplicity a
  column of the main or fixed trace, or its negation.
  `Circuit.recvMult_of_rolesOk`: what it gives on a row.
  `lookupRecv_eq_false_of_multWeightOk`: a circuit that passes `multWeightOk`
  has no receiver.
* `circuitMsgsT`, `shardMsgsT`, `batchMsgsT`: the messages of a circuit, a
  shard and a batch (`circuitMsgs`, `shardMsgs`, `batchMsgs`) tagged with
  their role; claims and preamble messages are senders.
  `map_snd_batchMsgsT`: without the tags they are `batchMsgs`.
* `intLift_senders_batchMsgsT`: the senders of a batch within the size
  bounds have an integer lift within `batchWeight`.

## Assumptions

`ConstLift ι cw` and `BoolCols boolCol v` (`MultiplicityWeight.lean`) are the
hypotheses of the analysis. `BoolCols` follows from constraints of the shape
`c * (c - 1)` (`Booleanity.lean`).

The row selectors are outside the analysis (`nodeWeight` returns nothing for
them), so a lookup whose multiplicity reads a selector is a receiver, and
fails `rolesOk`. On the rows of the trace domain the first-row selector is the
number of rows `n` on the first row and zero elsewhere (`selector_first_pow`),
the last-row selector is `n * g` on the last row and zero elsewhere
(`selector_last_pow`), and the transition selector is `g ^ r - g⁻¹` on row `r`:
only the first is the image of an integer, and of one as large as the trace.
multi-stark's compiler rejects selectors in lookups (`SelectorInLookup`).
-/

namespace Cryptix.CertiFRI.Stark.Model

open Cryptix.CertiFRI.Stark

variable {F K : Type}

/-! ## The classification -/

section Roles

/-- The analysis bounds the multiplicity of the lookup by `w`. -/
def senderOk (cw : F → Option ℕ) (boolCol : ColRef → Bool) (nodes : Array (Node F)) (w : ℕ)
    (l : Lookup) : Bool :=
  match (sweepWeight cw boolCol nodes).getD l.multiplicity none with
  | some x => decide (x ≤ w)
  | none => false

/-- The classification of the lookups of a circuit: a lookup is a receiver
(`true`) unless the analysis bounds its multiplicity by `w`. -/
def lookupRecv (cw : F → Option ℕ) (boolCol : ColRef → Bool) (c : Circuit F) (w : ℕ)
    (l : Lookup) : Bool :=
  !senderOk cw boolCol c.graph.nodes w l

/-- The node is a column of the main or fixed trace. -/
def colAt (nodes : Array (Node F)) (i : ℕ) : Bool :=
  match nodes[i]? with
  | some (.var col) => col.source != .stage2
  | _ => false

/-- The node is a column of the main or fixed trace, or the negation of such a
column before it. -/
def colOrNegColAt (nodes : Array (Node F)) (i : ℕ) : Bool :=
  colAt nodes i ||
    match nodes[i]? with
    | some (.neg a) => decide (a < i) && colAt nodes a
    | _ => false

/-- The check that every lookup of the circuit is a sender, whose multiplicity
the analysis bounds by `w`, or a receiver whose multiplicity is a column of the
main or fixed trace or its negation. -/
def rolesOk (cw : F → Option ℕ) (boolCol : ColRef → Bool) (c : Circuit F) (w : ℕ) : Bool :=
  c.graph.lookups.all fun l =>
    senderOk cw boolCol c.graph.nodes w l || colOrNegColAt c.graph.nodes l.multiplicity

variable [CommRing K]

/-- On the row `v`, every lookup of the circuit that `recv` does not classify
as a receiver has a multiplicity that is the image of an integer of absolute
value at most `w`. -/
def _root_.Cryptix.CertiFRI.Stark.Circuit.SendersBoundedAt (ι : F → K) (c : Circuit F)
    (recv : Lookup → Bool) (w : ℕ) (v : RowValues K) : Prop :=
  ∀ l ∈ c.graph.lookups, recv l = false → ∃ z : ℤ,
    (sweep ι c.graph.nodes v).getD l.multiplicity 0 = (z : K) ∧ z.natAbs ≤ w

/-- Bounded multiplicities bound the senders of any classification. -/
theorem _root_.Cryptix.CertiFRI.Stark.Circuit.MultBoundedAt.sendersBoundedAt {ι : F → K}
    {c : Circuit F} {w : ℕ} {v : RowValues K} (h : c.MultBoundedAt ι w v) (recv : Lookup → Bool) :
    c.SendersBoundedAt ι recv w v :=
  fun l hl _ => h l hl

/-- **The classification bounds the senders.** With sound bounds for the
constants, on a row on which the columns of `boolCol` are `0` or `1`, every
lookup that `lookupRecv` does not classify as a receiver has a multiplicity
that is the image of an integer of absolute value at most `w`. -/
theorem _root_.Cryptix.CertiFRI.Stark.Circuit.sendersBoundedAt_lookupRecv {ι : F → K}
    {cw : F → Option ℕ} {boolCol : ColRef → Bool} (c : Circuit F) (w : ℕ)
    (hc : ConstLift ι cw) {v : RowValues K} (hv : BoolCols boolCol v) :
    c.SendersBoundedAt ι (lookupRecv cw boolCol c w) w v := by
  intro l _ hr
  have hs : senderOk cw boolCol c.graph.nodes w l = true := by
    simpa [lookupRecv] using hr
  unfold senderOk at hs
  split at hs
  · next x hx =>
    obtain ⟨z, hz, hzx⟩ := getD_sweep_lift ι cw boolCol hc hv c.graph.nodes hx
    exact ⟨z, hz, hzx.trans (of_decide_eq_true hs)⟩
  · cases hs

/-- A circuit that passes `multWeightOk` has no receiver. -/
theorem lookupRecv_eq_false_of_multWeightOk {cw : F → Option ℕ} {boolCol : ColRef → Bool}
    {c : Circuit F} {w : ℕ} (hok : multWeightOk cw boolCol c w = true) {l : Lookup}
    (hl : l ∈ c.graph.lookups) : lookupRecv cw boolCol c w l = false := by
  have h := Array.all_eq_true_iff_forall_mem.mp hok l hl
  simp only [lookupRecv, Bool.not_eq_eq_eq_not, Bool.not_false]
  exact h

/-- The value of a column node of the main or fixed trace. -/
private theorem colAt_val (ι : F → K) {nodes : Array (Node F)} (v : RowValues K) {i : ℕ}
    (h : colAt nodes i = true) :
    ∃ col : ColRef, col.source ≠ .stage2 ∧ (sweep ι nodes v).getD i 0 = varVal v col := by
  unfold colAt at h
  split at h
  · next col hcol =>
    exact ⟨col, by simpa using h, getD_sweep_var ι nodes v hcol⟩
  · cases h

/-- **The multiplicity of a receiver.** If the circuit passes `rolesOk`, the
multiplicity of every lookup classified as a receiver is, on every row, the
value of a column of the main or fixed trace or its negation. -/
theorem _root_.Cryptix.CertiFRI.Stark.Circuit.recvMult_of_rolesOk (ι : F → K) {cw : F → Option ℕ}
    {boolCol : ColRef → Bool} {c : Circuit F} {w : ℕ} (hok : rolesOk cw boolCol c w = true)
    {l : Lookup} (hl : l ∈ c.graph.lookups) (hr : lookupRecv cw boolCol c w l = true)
    (v : RowValues K) :
    ∃ col : ColRef, col.source ≠ .stage2 ∧
      ((sweep ι c.graph.nodes v).getD l.multiplicity 0 = varVal v col ∨
        (sweep ι c.graph.nodes v).getD l.multiplicity 0 = -varVal v col) := by
  have h := Array.all_eq_true_iff_forall_mem.mp hok l hl
  have hs : senderOk cw boolCol c.graph.nodes w l = false := by
    simpa [lookupRecv] using hr
  rw [hs, Bool.false_or, colOrNegColAt, Bool.or_eq_true] at h
  rcases h with h | h
  · obtain ⟨col, hcol, hval⟩ := colAt_val ι v h
    exact ⟨col, hcol, Or.inl hval⟩
  · split at h
    · next a hneg =>
      rw [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨col, hcol, hval⟩ := colAt_val ι v h.2
      exact ⟨col, hcol, Or.inr (by rw [getD_sweep_neg ι _ v hneg h.1, hval])⟩
    · cases h

end Roles

/-! ## Tagged messages -/

section Tagged

variable {D : Type} [CommRing K]

/-- The messages a circuit sends on rows, as `circuitMsgs`, each tagged with
the role `recv` gives its lookup. -/
def circuitMsgsT (ι : F → K) (c : Circuit F) (recv : Lookup → Bool) (rows : ℕ → RowValues K)
    (n : ℕ) : List (Bool × K × List K) :=
  (List.range n).flatMap fun r =>
    c.graph.lookups.toList.map fun l =>
      (recv l, (sweep ι c.graph.nodes (rows r)).getD l.multiplicity 0,
        l.args.toList.map fun a => (sweep ι c.graph.nodes (rows r)).getD a 0)

/-- Without the tags, the messages of a circuit. -/
theorem map_snd_circuitMsgsT (ι : F → K) (c : Circuit F) (recv : Lookup → Bool)
    (rows : ℕ → RowValues K) (n : ℕ) :
    (circuitMsgsT ι c recv rows n).map Prod.snd = circuitMsgs ι c rows n := by
  simp [circuitMsgsT, circuitMsgs, List.map_flatMap, Function.comp_def]

/-- The messages of one shard tagged with their role: the claims are senders. -/
def shardMsgsT (ι : F → K) (sys : System F D) (recv : Circuit F → Lookup → Bool)
    (rowsOf : ShardHeader F D → ℕ × ℕ → ℕ → RowValues K) (h : ShardHeader F D) :
    List (Bool × K × List K) :=
  (h.claims.toList.map fun c => (false, (1 : K), c.toList.map ι)) ++
    (activeIndices h.active).zipIdx.flatMap fun p =>
      circuitMsgsT ι (sys.circuits.getD p.1 default) (recv (sys.circuits.getD p.1 default))
        (rowsOf h p) (2 ^ h.logDegrees.getD p.2 0)

/-- The messages of a batch tagged with their role: the messages of the
preamble are senders. -/
def batchMsgsT (ι : F → K) (sys : System F D) (recv : Circuit F → Lookup → Bool)
    (rowsOf : ShardHeader F D → ℕ × ℕ → ℕ → RowValues K) (pre : BatchPreamble F D) :
    List (Bool × K × List K) :=
  pre.headers.toList.flatMap (shardMsgsT ι sys recv rowsOf) ++
    pre.messages.toList.map fun m => (false, ι m.multiplicity, m.args.toList.map ι)

/-- Without the tags, the messages of a shard. -/
theorem map_snd_shardMsgsT (ι : F → K) (sys : System F D) (recv : Circuit F → Lookup → Bool)
    (rowsOf : ShardHeader F D → ℕ × ℕ → ℕ → RowValues K) (h : ShardHeader F D) :
    (shardMsgsT ι sys recv rowsOf h).map Prod.snd = shardMsgs ι sys rowsOf h := by
  simp [shardMsgsT, shardMsgs, List.map_flatMap, map_snd_circuitMsgsT]

/-- Without the tags, the messages of a batch. -/
theorem map_snd_batchMsgsT (ι : F → K) (sys : System F D) (recv : Circuit F → Lookup → Bool)
    (rowsOf : ShardHeader F D → ℕ × ℕ → ℕ → RowValues K) (pre : BatchPreamble F D) :
    (batchMsgsT ι sys recv rowsOf pre).map Prod.snd = batchMsgs ι sys rowsOf pre := by
  simp [batchMsgsT, batchMsgs, List.map_flatMap, map_snd_shardMsgsT]

/-- **The senders of a circuit have a small integer lift.** On `n` rows on
which the senders of a circuit are bounded by `w`, they have an integer lift
within `n * (lookups * w)`. -/
theorem intLift_senders_circuitMsgsT (ι : F → K) (c : Circuit F) (recv : Lookup → Bool)
    (rows : ℕ → RowValues K) (n w : ℕ) (h : ∀ r < n, c.SendersBoundedAt ι recv w (rows r)) :
    IntLift (sendersOf (circuitMsgsT ι c recv rows n)) (n * (c.graph.lookups.size * w)) := by
  have hl := intLift_sendersOf_of_forall (circuitMsgsT ι c recv rows n) w fun it hit hr => by
    obtain ⟨r, hr', hit⟩ := List.mem_flatMap.mp hit
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hit
    exact h r (List.mem_range.mp hr') l (Array.mem_toList_iff.mp hl) hr
  have hlen : (circuitMsgsT ι c recv rows n).length = n * c.graph.lookups.size := by
    simp [circuitMsgsT, List.length_flatMap]
  rwa [hlen, Nat.mul_assoc] at hl

/-- **The senders of a shard have a small integer lift**, as
`intLift_shardMsgs` for the senders of a classification. -/
theorem intLift_senders_shardMsgsT (ι : F → K) (sys : System F D)
    (recv : Circuit F → Lookup → Bool) (rowsOf : ShardHeader F D → ℕ × ℕ → ℕ → RowValues K)
    (h : ShardHeader F D) {claims : ℕ} {w : Circuit F → ℕ}
    (hactive : h.active.size = sys.circuits.size)
    (hlog : ∀ pos, h.logDegrees.getD pos 0 ≤ sys.maxLogDegree)
    (hclaims : h.claims.size ≤ claims)
    (hrow : ∀ p ∈ (activeIndices h.active).zipIdx, ∀ r < 2 ^ h.logDegrees.getD p.2 0,
      (sys.circuits.getD p.1 default).SendersBoundedAt ι (recv (sys.circuits.getD p.1 default))
        (w (sys.circuits.getD p.1 default)) (rowsOf h p r)) :
    IntLift (sendersOf (shardMsgsT ι sys recv rowsOf h)) (claims +
      (sys.circuits.toList.map fun c =>
        2 ^ sys.maxLogDegree * (c.graph.lookups.size * w c)).sum) := by
  unfold shardMsgsT
  rw [sendersOf_append, sendersOf_map_false, sendersOf_flatMap]
  refine IntLift.append ?_ ?_
  · refine (intLift_of_forall _ 1 fun it hit => ?_).mono ?_
    · obtain ⟨c, -, rfl⟩ := List.mem_map.mp hit
      exact ⟨1, Int.cast_one.symm, le_refl _⟩
    · rw [List.length_map, Array.length_toList, Nat.mul_one]
      exact hclaims
  · refine (intLift_flatMap _ _ (fun p => 2 ^ sys.maxLogDegree *
        ((sys.circuits.getD p.1 default).graph.lookups.size *
          w (sys.circuits.getD p.1 default))) fun p hp => ?_).mono ?_
    · exact (intLift_senders_circuitMsgsT ι _ _ _ _ _ (hrow p hp)).mono
        (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (hlog _)))
    · exact (sum_zipIdx_fst (activeIndices h.active) fun ci => 2 ^ sys.maxLogDegree *
          ((sys.circuits.getD ci default).graph.lookups.size *
            w (sys.circuits.getD ci default))).trans_le
        (sum_activeIndices_le_sum_circuits sys hactive fun c =>
          2 ^ sys.maxLogDegree * (c.graph.lookups.size * w c))

/-- **The senders of a batch have a small integer lift.** For a preamble with
at most `shards` headers, each with one activation bit per circuit, trace
heights at most `2 ^ maxLogDegree` and at most `claims` claims, on whose rows
the senders of every active circuit `c` are bounded by `w c`, and with at most
`messages` messages whose multiplicities are images of integers of absolute
value at most `wmsg`, the senders of the batch have an integer lift within
`batchWeight`. The receivers are not bounded. -/
theorem intLift_senders_batchMsgsT (ι : F → K) (sys : System F D)
    (recv : Circuit F → Lookup → Bool) (rowsOf : ShardHeader F D → ℕ × ℕ → ℕ → RowValues K)
    (pre : BatchPreamble F D) {shards claims messages wmsg : ℕ} {w : Circuit F → ℕ}
    (hshards : pre.headers.size ≤ shards)
    (hheader : ∀ h ∈ pre.headers.toList, h.active.size = sys.circuits.size ∧
      (∀ pos, h.logDegrees.getD pos 0 ≤ sys.maxLogDegree) ∧ h.claims.size ≤ claims)
    (hrow : ∀ h ∈ pre.headers.toList, ∀ p ∈ (activeIndices h.active).zipIdx,
      ∀ r < 2 ^ h.logDegrees.getD p.2 0,
        (sys.circuits.getD p.1 default).SendersBoundedAt ι (recv (sys.circuits.getD p.1 default))
          (w (sys.circuits.getD p.1 default)) (rowsOf h p r))
    (hmessages : pre.messages.size ≤ messages)
    (hmsg : ∀ m ∈ pre.messages.toList, ∃ z : ℤ, ι m.multiplicity = (z : K) ∧ z.natAbs ≤ wmsg) :
    IntLift (sendersOf (batchMsgsT ι sys recv rowsOf pre))
      (batchWeight sys shards claims messages w wmsg) := by
  unfold batchMsgsT batchWeight
  rw [sendersOf_append, sendersOf_flatMap, sendersOf_map_false]
  refine IntLift.append ?_ ?_
  · refine (intLift_flatMap_const _ _ (claims + (sys.circuits.toList.map fun c =>
        2 ^ sys.maxLogDegree * (c.graph.lookups.size * w c)).sum) fun h hh => ?_).mono ?_
    · obtain ⟨ha, hl, hc⟩ := hheader h hh
      exact intLift_senders_shardMsgsT ι sys recv rowsOf h ha hl hc (hrow h hh)
    · rw [Array.length_toList]
      exact Nat.mul_le_mul_right _ hshards
  · refine (intLift_of_forall _ wmsg fun it hit => ?_).mono ?_
    · obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hit
      exact hmsg m hm
    · rw [List.length_map, Array.length_toList]
      exact Nat.mul_le_mul_right _ hmessages

end Tagged

end Cryptix.CertiFRI.Stark.Model

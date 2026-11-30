import CertiFriProofs.Exec.Stark.Link
import CertiFriProofs.Exec.Zk.VerifierZk

/-!
# The shape and the opening claims of a `v6-zk` proof

What the `v6-zk` shape check (`CertiFri.Stark.shapeOkZk`) says of a proof, and
the layout of its opening claims (`openingClaimsZk`), for a proof with one
active circuit (`masked proof = false`, the Endpoint 1 case). These are the
`v6-zk` counterparts of the shape facts of `Exec/Stark/Shard.lean` and
`Exec/Stark/Link.lean`.

## Contents

* `Circuit.zkLift`: the circuit with `2 * quotientDegreeZk` quotient chunks
  (`quotientDegree_zkLift`). Every check of the theory of one circuit
  (`Theory/Stark/Air.lean`, `Theory/Stark/Check.lean`) applies to a `v6-zk`
  circuit through its lift: the lift has the same graph, widths and lookups,
  and the number of quotient chunks the `v6-zk` verifier reassembles.
* `starkShapeZk`: the shape of the `v6-zk` opening claims: the `v6` shape with
  the quotient width of the lift, every matrix on a doubled domain, and the
  randomizer appended to the quotient round.
* `shapeOkZk_spec`, `shapeOkZk_active`: the facts of the shape check.
* `claimShape_openingClaimsZk`, `widthsUniform_openingClaimsZk`: the claims of
  a proof that passes the shape check have the shape `starkShapeZk`, with
  uniform widths.
* `openingClaimsZk_traces`, `openingClaimsZk_fixed`: where the rows of an
  active circuit are in the claims.
* `point_of_mem_openingClaimsZk`: every opening point is `ζ` or the successor
  of `ζ` on the (undoubled) trace domain of its matrix.
-/

namespace CertiFri.Exec.Stark

open CertiFri.Stark CertiFri.Stark.Model CertiFri.Fri CertiFri.Oracle Polynomial

/-! ## The lifted circuit -/

section Lift

variable {F : Type}

/-- The circuit with `2 * quotientDegreeZk` quotient chunks: the number of
blinded chunks the `v6-zk` verifier reassembles. -/
def _root_.CertiFri.Stark.Circuit.zkLift (c : Circuit F) : Circuit F :=
  { c with maxConstraintDegree := 2 * c.quotientDegreeZk + 1 }

theorem isPowerOfTwo_quotientDegreeZk (c : Circuit F) : c.quotientDegreeZk.isPowerOfTwo :=
  Nat.isPowerOfTwo_nextPowerOfTwo _

theorem quotientDegreeZk_pos (c : Circuit F) : 0 < c.quotientDegreeZk :=
  Nat.pos_of_isPowerOfTwo (isPowerOfTwo_quotientDegreeZk c)

/-- The lift has `2 * quotientDegreeZk` quotient chunks. -/
theorem quotientDegree_zkLift (c : Circuit F) :
    c.zkLift.quotientDegree = 2 * c.quotientDegreeZk := by
  have hq := quotientDegreeZk_pos c
  have hp : (2 * c.quotientDegreeZk).isPowerOfTwo := by
    rw [Nat.mul_comm]
    exact Nat.isPowerOfTwo_mul_two_of_isPowerOfTwo (isPowerOfTwo_quotientDegreeZk c)
  simp only [Circuit.quotientDegree, Circuit.zkLift]
  rw [show max (2 * c.quotientDegreeZk + 1) 2 - 1 = 2 * c.quotientDegreeZk by omega]
  exact Nat.nextPowerOfTwo_eq_self hp

/-- `log2 (2 * q) = log2 q + 1` for the number of chunks. -/
theorem log2_two_mul_quotientDegreeZk (c : Circuit F) :
    Nat.log2 (2 * c.quotientDegreeZk) = Nat.log2 c.quotientDegreeZk + 1 := by
  obtain ⟨j, hj⟩ := isPowerOfTwo_quotientDegreeZk c
  rw [hj, show 2 * 2 ^ j = 2 ^ (j + 1) by ring, Nat.log2_two_pow, Nat.log2_two_pow]

end Lift

/-! ## The shape of the claims -/

section Shape

variable {F D : Type}

/-- **The shape of the opening claims of a `v6-zk` proof with one active
circuit**, for an extension of degree `d` and randomizer width `rw`: the main
traces, the lookup traces, the quotients (of `2 * quotientDegreeZk` chunks) and
the randomizer, then the fixed traces; every domain doubled. The randomizer is
on the largest trace domain. -/
def starkShapeZk (sys : System F D) (d rw : ℕ) (active : Array Bool) (logDegrees : Array ℕ) :
    ClaimShape :=
  [(traceShapes (activeIndices active) logDegrees
      (fun ci => (sys.circuits.getD ci default).mainWidth) 2).map CertiFri.Exec.Zk.MatrixShape.double,
    (traceShapes (activeIndices active) logDegrees
      (fun ci => (sys.circuits.getD ci default).stage2Width) 2).map CertiFri.Exec.Zk.MatrixShape.double,
    (traceShapes (activeIndices active) logDegrees
      (fun ci => 2 * (sys.circuits.getD ci default).quotientDegreeZk * d) 1).map CertiFri.Exec.Zk.MatrixShape.double
      ++ [⟨logDegrees.foldl max 0 + 1, rw, 1⟩]]
    ++ match sys.preprocessedCommit with
      | some _ => [(fixedShapes sys (activeIndices active) logDegrees).map CertiFri.Exec.Zk.MatrixShape.double]
      | none => []

end Shape

/-! ## The shape check -/

section ShapeCheck

variable {F EF D : Type} [FieldOps F] [FieldOps EF] [ExtensionOps F EF]
  {InputProof CommitProof : Type}

/-- **What the `v6-zk` shape check says of the whole proof.** -/
theorem shapeOkZk_spec {zp : ZkParams} {sys : System F D}
    {proof : Proof F EF D InputProof CommitProof} (h : shapeOkZk zp sys proof = true) :
    sys.circuits.size ≠ 0 ∧ zkRandomizerWidthMin ≤ zp.randomizerWidth
      ∧ proof.active.size = sys.circuits.size
      ∧ (activeIndices proof.active).length ≠ 0
      ∧ proof.logDegrees.size = (activeIndices proof.active).length
      ∧ sys.preprocessedCommit.isNone =
          ((sys.preprocessedIndices.toList.filter Option.isSome).length == 0)
      ∧ proof.preprocessedOpened.size = (sys.preprocessedIndices.toList.filter Option.isSome).length
      ∧ proof.stage1Opened.size = (activeIndices proof.active).length
      ∧ proof.quotientOpened.size = (activeIndices proof.active).length + 1
      ∧ rowsOk (proof.quotientOpened.getD (activeIndices proof.active).length #[]) 1
          zp.randomizerWidth = true
      ∧ proof.intermediateAccumulators.size = (activeIndices proof.active).length := by
  simp only [shapeOkZk, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, -⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, -⟩, h10⟩, -⟩, -⟩, h13⟩, h14⟩,
    h15⟩, -⟩ := h
  exact ⟨by simpa using h1, by simpa using h2, by simpa using h4, by simpa using h5,
    by simpa using h6, by simpa using h7, by simpa using h8, by simpa using h10,
    by simpa using h13, h14, by simpa using h15⟩

/-- **What the `v6-zk` shape check says of an active circuit**: it is a circuit
of the system, it has no fixed trace if the system has no commitment to fixed
traces, its opened rows have the numbers and the widths of its matrices, and
its trace height is within the bounds. -/
theorem shapeOkZk_active {zp : ZkParams} {sys : System F D}
    {proof : Proof F EF D InputProof CommitProof} (h : shapeOkZk zp sys proof = true) {ci pos : ℕ}
    (hp : (ci, pos) ∈ (activeIndices proof.active).zipIdx) :
    ci < sys.circuits.size ∧
      (sys.preprocessedCommit = none → sys.preprocessedIndices.getD ci none = none) ∧
      rowsOk (proof.stage1Opened.getD pos #[]) 2
        (sys.circuits.getD ci default).mainWidth = true ∧
      rowsOk (proof.stage2Opened.getD pos #[]) 2
        (sys.circuits.getD ci default).stage2Width = true ∧
      (sys.preprocessedIndices.getD ci none ≠ none →
        rowsOk (preprocessedRows sys proof ci) 2
          (sys.circuits.getD ci default).preprocessedWidth = true) ∧
      rowsOk (proof.quotientOpened.getD pos #[]) 1
        (2 * (sys.circuits.getD ci default).quotientDegreeZk *
          ExtensionOps.degree (F := F) (EF := EF)) = true ∧
      zp.minLogDegree ≤ proof.logDegrees.getD pos 0 ∧
      proof.logDegrees.getD pos 0 ≤ zp.maxLogDegree ∧
      proof.logDegrees.getD pos 0 + 1 + Nat.log2 (sys.circuits.getD ci default).quotientDegreeZk
        ≤ zp.maxLogQuotientDomain ∧
      ((sys.circuits.getD ci default).preprocessedHeight = 0 ∨
        2 ^ proof.logDegrees.getD pos 0 = (sys.circuits.getD ci default).preprocessedHeight) := by
  simp only [shapeOkZk, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, hsize⟩, -⟩, -⟩, hcommit⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩,
    -⟩, hact⟩ := h
  have hact' := List.all_eq_true.mp hact (ci, pos) hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hact'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hh, -⟩, hmin⟩, hmax⟩, -⟩, hq⟩, h1⟩, h2⟩, hpre⟩, hquot⟩ := hact'
  refine ⟨?_, fun hnone => ?_, h1, h2, fun hsome => ?_, hquot, hmin, hmax, hq, ?_⟩
  · have hmem : ci ∈ activeIndices proof.active :=
      List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hp)
    rw [← beq_iff_eq.mp hsize]
    exact List.mem_range.mp (List.mem_filter.mp hmem).1
  · rw [hnone] at hcommit
    have hlen : (List.filter Option.isSome sys.preprocessedIndices.toList).length = 0 := by
      simpa using hcommit
    rw [Array.getD_eq_getD_getElem?]
    rcases hget : sys.preprocessedIndices[ci]? with _ | a
    · rfl
    · have ha := List.filter_eq_nil_iff.mp (List.eq_nil_of_length_eq_zero hlen) a
        (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hget))
      rw [Option.getD_some]
      simpa using ha
  · rcases (Bool.or_eq_true _ _).mp hpre with hn | hr
    · exact absurd (Option.isNone_iff_eq_none.mp hn) hsome
    · exact hr
  · rcases (Bool.or_eq_true _ _).mp hh with h0 | h0
    · exact .inl (beq_iff_eq.mp h0)
    · exact .inr (beq_iff_eq.mp h0)

/-- The inactive fixed traces of a proof that passes the shape check are
opened at one point, with rows of their width. -/
theorem shapeOkZk_inactive {zp : ZkParams} {sys : System F D}
    {proof : Proof F EF D InputProof CommitProof} (h : shapeOkZk zp sys proof = true) {ci : ℕ}
    (hci : ci < sys.circuits.size) (hact : ci ∉ activeIndices proof.active)
    (hn : (sys.preprocessedIndices.getD ci none).isNone = false) :
    rowsOk (preprocessedRows sys proof ci) 1
      (sys.circuits.getD ci default).preprocessedWidth = true := by
  simp only [shapeOkZk, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, hin⟩, -⟩, -⟩, -⟩, -⟩, -⟩,
    -⟩, -⟩ := h
  have hc := List.all_eq_true.mp hin ci (List.mem_range.mpr hci)
  simp only [Bool.or_eq_true] at hc
  rcases hc with (hc | hc) | hc
  · refine absurd ?_ hact
    simp only [activeIndices, List.mem_filter, List.mem_range]
    refine ⟨?_, hc⟩
    by_contra hlt
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (Nat.le_of_not_lt hlt)] at hc
    cases hc
  · rw [hn] at hc
    cases hc
  · exact hc

end ShapeCheck

/-! ## Lists and arrays -/

section Lists

/-- Entry `i` of a list mapped over its indexed elements. -/
theorem getElem?_map_zipIdxZk {α β : Type} (f : α × ℕ → β) {l : List α} {a : α} {i : ℕ}
    (h : (a, i) ∈ l.zipIdx) : (l.zipIdx.map f).toArray[i]? = some (f (a, i)) := by
  rw [List.getElem?_toArray, List.getElem?_map, List.getElem?_zipIdx,
    List.mem_zipIdx_iff_getElem?.mp h, Option.map_some, Option.map_some, Nat.zero_add]

/-- A circuit found among the active circuits is at the position it is found
at. -/
theorem mem_zipIdx_of_idxOf?Zk {act : List ℕ} {ci pos : ℕ}
    (h : act.idxOf? ci = some pos) : (ci, pos) ∈ act.zipIdx := by
  obtain ⟨hlt, heq, -⟩ := List.idxOf?_eq_some_iff.mp h
  rw [List.mem_zipIdx_iff_getElem?, List.getElem?_eq_getElem hlt, heq]

/-- The position of an element of a list without duplicates. -/
theorem idxOf?_of_mem_zipIdxZk {l : List ℕ} (hl : l.Nodup) {a i : ℕ}
    (h : (a, i) ∈ l.zipIdx) : l.idxOf? a = some i := by
  have hi := List.mem_zipIdx_iff_getElem?.mp h
  obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.mp hi
  rw [List.idxOf?, List.findIdx?_eq_some_iff_getElem]
  refine ⟨hlt, by simpa using hget, fun j hji => ?_⟩
  have hne : l[j] ≠ l[i] := fun e => by
    have := (List.Nodup.getElem_inj_iff hl).mp e
    omega
  simpa [hget] using hne

/-- In the list of the values of a partial function on a list, the value at
entry `i` is at the position that counts the earlier entries with a value. -/
theorem getElem?_filterMapZk {α β : Type} (f : α → Option β) {l : List α} {i : ℕ} {a : α}
    {y : β} (ha : l[i]? = some a) (hy : f a = some y) :
    (l.filterMap f)[((l.take i).filter fun c => (f c).isSome).length]? = some y := by
  induction l generalizing i with
  | nil => cases ha
  | cons b l ih =>
    cases i with
    | zero =>
      rw [List.getElem?_cons_zero, Option.some.injEq] at ha
      rw [ha, List.filterMap_cons_some hy]
      rfl
    | succ i =>
      rw [List.getElem?_cons_succ] at ha
      rw [List.take_succ_cons]
      cases hb : f b with
      | none =>
        rw [List.filterMap_cons_none hb, List.filter_cons_of_neg (by rw [hb]; simp)]
        exact ih ha
      | some z =>
        rw [List.filterMap_cons_some hb, List.filter_cons_of_pos (by rw [hb]; rfl),
          List.length_cons, List.getElem?_cons_succ]
        exact ih ha

/-- `getElem?_filterMapZk` for a list of consecutive numbers, the entries with a
value counted with any test that tells them. -/
theorem getElem?_filterMap_rangeZk {β : Type} (f : ℕ → Option β) (q : ℕ → Bool)
    (hq : ∀ c, (f c).isSome = q c) {n i : ℕ} (hi : i < n) {y : β} (hy : f i = some y) :
    ((List.range n).filterMap f)[((List.range i).filter q).length]? = some y := by
  have h := getElem?_filterMapZk f (List.getElem?_range hi) hy
  rwa [List.take_range, min_eq_left hi.le, show (fun c => (f c).isSome) = q from funext hq] at h

end Lists

/-! ## The opening claims -/

section Claims

variable {F EF D : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  {InputProof CommitProof : Type}

/-- A claim on its doubled domain. -/
def doubleClaim (c : CommitmentOpening EF D) : CommitmentOpening EF D :=
  { c with matrices := c.matrices.map fun m => { m with logDegree := m.logDegree + 1 } }

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] in
theorem doubleDomains_getElem? (claims : Array (CommitmentOpening EF D)) (i : ℕ) :
    (doubleDomains claims)[i]? = claims[i]?.map doubleClaim := by
  rw [doubleDomains, Array.getElem?_map]
  rfl

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] in
/-- A matrix of claims, on its doubled domain. -/
theorem double_matrixOpening (k : ℕ) (pts : List EF) (rows : Array (Array EF)) :
    ({ matrixOpening k pts rows with logDegree := (matrixOpening k pts rows).logDegree + 1 } :
      MatrixOpening EF) = matrixOpening (k + 1) pts rows :=
  rfl

/-- **The claims about the traces of an active circuit**, for a proof with one
active circuit: the main trace and the lookup trace on the doubled domain at
`ζ` and its successor on the trace domain, the quotient at `ζ`. -/
theorem openingClaimsZk_traces (sys : System F D) (proof : Proof F EF D InputProof CommitProof)
    (ζ : EF) (hm : masked proof = false) {ci pos : ℕ}
    (hp : (ci, pos) ∈ (activeIndices proof.active).zipIdx) :
    (∃ ms, (openingClaimsZk sys proof ζ)[0]? = some ⟨proof.stage1Commit, ms⟩ ∧
        ms[pos]? = some (matrixOpening (proof.logDegrees.getD pos 0 + 1)
          [ζ, nextPoint (F := F) (proof.logDegrees.getD pos 0) ζ]
          (proof.stage1Opened.getD pos #[]))) ∧
      (∃ ms, (openingClaimsZk sys proof ζ)[1]? = some ⟨proof.stage2Commit, ms⟩ ∧
        ms[pos]? = some (matrixOpening (proof.logDegrees.getD pos 0 + 1)
          [ζ, nextPoint (F := F) (proof.logDegrees.getD pos 0) ζ]
          (proof.stage2Opened.getD pos #[]))) ∧
      ∃ ms, (openingClaimsZk sys proof ζ)[2]? = some ⟨proof.quotientCommit, ms⟩ ∧
        ms[pos]? = some (matrixOpening (proof.logDegrees.getD pos 0 + 1) [ζ]
          (proof.quotientOpened.getD pos #[])) := by
  obtain ⟨⟨ms0, hb0, hm0⟩, ⟨ms1, hb1, hm1⟩, ms2, hb2, hm2⟩ :
      (∃ ms, (openingClaims sys proof ζ)[0]? = some ⟨proof.stage1Commit, ms⟩ ∧
        ms[pos]? = some (matrixOpening (proof.logDegrees.getD pos 0)
          [ζ, nextPoint (F := F) (proof.logDegrees.getD pos 0) ζ]
          (proof.stage1Opened.getD pos #[]))) ∧
      (∃ ms, (openingClaims sys proof ζ)[1]? = some ⟨proof.stage2Commit, ms⟩ ∧
        ms[pos]? = some (matrixOpening (proof.logDegrees.getD pos 0)
          [ζ, nextPoint (F := F) (proof.logDegrees.getD pos 0) ζ]
          (proof.stage2Opened.getD pos #[]))) ∧
      ∃ ms, (openingClaims sys proof ζ)[2]? = some ⟨proof.quotientCommit, ms⟩ ∧
        ms[pos]? = some (matrixOpening (proof.logDegrees.getD pos 0) [ζ]
          (proof.quotientOpened.getD pos #[])) :=
    ⟨⟨_, (Array.getElem?_append_left (show 0 < 3 by omega)).trans rfl, getElem?_map_zipIdxZk _ hp⟩,
      ⟨_, (Array.getElem?_append_left (show 1 < 3 by omega)).trans rfl,
        getElem?_map_zipIdxZk _ hp⟩,
      ⟨_, (Array.getElem?_append_left (show 2 < 3 by omega)).trans rfl,
        getElem?_map_zipIdxZk _ hp⟩⟩
  rw [CertiFri.Exec.Zk.openingClaimsZk_unmasked sys proof ζ hm]
  have hpos2 : pos < ms2.size := (Array.getElem?_eq_some_iff.mp hm2).1
  let dbl : MatrixOpening EF → MatrixOpening EF := fun m => { m with logDegree := m.logDegree + 1 }
  refine ⟨⟨ms0.map dbl, ?_, ?_⟩, ⟨ms1.map dbl, ?_, ?_⟩,
    ⟨(ms2.push (matrixOpening (maxLogDegreeOf proof) [ζ]
      (proof.quotientOpened.getD (activeIndices proof.active).length #[]))).map dbl, ?_, ?_⟩⟩
  · rw [doubleDomains_getElem?, Array.getElem?_modify, ite_eq_right (by omega), hb0]
    rfl
  · rw [Array.getElem?_map, hm0]
    rfl
  · rw [doubleDomains_getElem?, Array.getElem?_modify, ite_eq_right (by omega), hb1]
    rfl
  · rw [Array.getElem?_map, hm1]
    rfl
  · rw [doubleDomains_getElem?, Array.getElem?_modify, ite_eq_left rfl, hb2]
    rfl
  · rw [Array.getElem?_map, Array.getElem?_push, ite_eq_right (by omega), hm2]
    rfl

/-! ### Matrices of claims -/

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] in
/-- The claims about a matrix whose rows pass `rowsOk` for the number of its
opening points have the log-height, the width and the number of points of the
check. -/
theorem shape_matrixOpeningZk (k : ℕ) {points : List EF} {rows : Array (Array EF)} {w : ℕ}
    (hpts : points ≠ []) (h : rowsOk rows points.length w = true) :
    (⟨(matrixOpening k points rows).logDegree, claimedWidth (matrixOpening k points rows),
      (matrixOpening k points rows).points.size⟩ : MatrixShape) = ⟨k, w, points.length⟩ := by
  obtain ⟨rs⟩ := rows
  simp only [rowsOk, Bool.and_eq_true, beq_iff_eq, Array.all_eq_true_iff_forall_mem] at h
  obtain ⟨hsize, hall⟩ := h
  cases points with
  | nil => exact absurd rfl hpts
  | cons p ps =>
    cases rs with
    | nil => simp at hsize
    | cons r rs =>
      have hr : r.size = w := hall r (by simp)
      have hlen : rs.length = ps.length := by simpa using hsize
      simp [matrixOpening, claimedWidth, hr, hlen]

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] in
/-- In the claims about a matrix whose rows pass `rowsOk`, every opening point
has as many values as the first. -/
theorem uniform_matrixOpeningZk (k : ℕ) (points : List EF) {rows : Array (Array EF)}
    {count w : ℕ} (h : rowsOk rows count w = true) :
    (matrixOpening k points rows).points.all
      (fun p => p.values.size == claimedWidth (matrixOpening k points rows)) = true := by
  simp only [rowsOk, Bool.and_eq_true, beq_iff_eq, Array.all_eq_true_iff_forall_mem] at h
  have hw : ∀ p ∈ (matrixOpening k points rows).points, p.values.size = w := by
    intro p hp
    simp only [matrixOpening, List.mem_toArray, List.mem_map] at hp
    obtain ⟨⟨x, row⟩, hmem, rfl⟩ := hp
    exact h.2 row (Array.mem_toList_iff.mp (List.of_mem_zip hmem).2)
  rw [Array.all_eq_true_iff_forall_mem]
  intro p hp
  obtain ⟨i, hi⟩ := Array.getElem?_of_mem hp
  have h0 : 0 < (matrixOpening k points rows).points.size := by
    have := (Array.getElem?_eq_some_iff.mp hi).1
    omega
  have hc : claimedWidth (matrixOpening k points rows) = w := by
    rw [claimedWidth, Array.getElem?_eq_getElem h0]
    exact hw _ (Array.getElem_mem h0)
  rw [hc, hw p hp]
  exact beq_self_eq_true w

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] in
/-- An opening point of the claims about a matrix is one of the points the
claims are built from. -/
theorem point_mem_of_mem_matrixOpeningZk {k : ℕ} {points : List EF}
    {rows : Array (Array EF)} {po : PointOpening EF}
    (h : po ∈ (matrixOpening k points rows).points) : po.point ∈ points := by
  simp only [matrixOpening, List.mem_toArray, List.mem_map] at h
  obtain ⟨⟨x, row⟩, hmem, rfl⟩ := h
  exact (List.of_mem_zip hmem).1

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] in
/-- The shapes of the claims about one commitment to traces of the active
circuits, each opened at `n` points. -/
theorem map_shape_tracesZk (act : List ℕ) (logDegrees : Array ℕ)
    (opened : Array (Array (Array EF))) (points : ℕ → List EF) (width : ℕ → ℕ) (n : ℕ)
    (hpts : ∀ k, points k ≠ [] ∧ (points k).length = n)
    (h : ∀ p ∈ act.zipIdx, rowsOk (opened.getD p.2 #[]) n (width p.1) = true) :
    (act.zipIdx.map fun p =>
        matrixOpening (logDegrees.getD p.2 0) (points (logDegrees.getD p.2 0))
          (opened.getD p.2 #[])).map
      (fun m => (⟨m.logDegree, claimedWidth m, m.points.size⟩ : MatrixShape)) =
      traceShapes act logDegrees width n := by
  rw [List.map_map, traceShapes]
  refine List.map_congr_left fun p hp => ?_
  have hs := shape_matrixOpeningZk (logDegrees.getD p.2 0) (hpts (logDegrees.getD p.2 0)).1
    (rows := opened.getD p.2 #[]) (w := width p.1) (by rw [(hpts _).2]; exact h p hp)
  rw [(hpts _).2] at hs
  exact hs

/-- **The claims about the fixed trace of an active circuit**, for a proof with
one active circuit: the fourth commitment is that of the fixed traces, and its
matrix at the position `fixedRank sys ci` holds the rows opened on the fixed
trace of `ci`, on the doubled domain, at `ζ` and its successor. -/
theorem openingClaimsZk_fixed (sys : System F D) (proof : Proof F EF D InputProof CommitProof)
    (ζ : EF) (hm : masked proof = false) {root : D} (hroot : sys.preprocessedCommit = some root)
    {ci pos : ℕ} (hp : (ci, pos) ∈ (activeIndices proof.active).zipIdx)
    (hci : ci < sys.circuits.size) (hsome : sys.preprocessedIndices.getD ci none ≠ none) :
    ∃ ms, (openingClaimsZk sys proof ζ)[3]? = some ⟨root, ms⟩ ∧
      ms[fixedRank sys ci]? = some (matrixOpening (proof.logDegrees.getD pos 0 + 1)
        [ζ, nextPoint (F := F) (proof.logDegrees.getD pos 0) ζ]
        (preprocessedRows sys proof ci)) := by
  have hidx : (activeIndices proof.active).idxOf? ci = some pos :=
    idxOf?_of_mem_zipIdxZk (List.Nodup.filter _ List.nodup_range) hp
  have key : ∀ a b c d : CommitmentOpening EF D, (#[a, b, c] ++ #[d])[3]? = some d :=
    fun _ _ _ _ => rfl
  obtain ⟨ms, hb, hms⟩ : ∃ ms, (openingClaims sys proof ζ)[3]? = some ⟨root, ms⟩ ∧
      ms[fixedRank sys ci]? = some (matrixOpening (proof.logDegrees.getD pos 0)
        [ζ, nextPoint (F := F) (proof.logDegrees.getD pos 0) ζ]
        (preprocessedRows sys proof ci)) := by
    simp only [openingClaims, hroot]
    refine ⟨_, key _ _ _ _, ?_⟩
    rw [List.getElem?_toArray]
    refine getElem?_filterMap_rangeZk _ _ (fun c => ?_) hci ?_
    · rcases sys.preprocessedIndices.getD c none with _ | slot
      · rfl
      · cases List.idxOf? c (activeIndices proof.active) <;> rfl
    · rw [ite_eq_right (by rw [Option.isNone_iff_eq_none]; exact hsome), hidx]
  rw [CertiFri.Exec.Zk.openingClaimsZk_unmasked sys proof ζ hm]
  refine ⟨ms.map fun m => { m with logDegree := m.logDegree + 1 }, ?_, ?_⟩
  · rw [doubleDomains_getElem?, Array.getElem?_modify, ite_eq_right (by omega), hb]
    rfl
  · rw [Array.getElem?_map, hms]
    rfl

/-- **The opening points of a `v6-zk` proof.** Every opening point of a matrix
of the claims of a proof with one active circuit is `ζ` or the successor of
`ζ` on the trace domain of that matrix, whose log-size is one less than the
matrix's (doubled) log-degree. -/
theorem point_of_mem_openingClaimsZk (sys : System F D)
    (proof : Proof F EF D InputProof CommitProof) (ζ : EF) (hm : masked proof = false)
    {c : CommitmentOpening EF D} (hc : c ∈ openingClaimsZk sys proof ζ) {m : MatrixOpening EF}
    (hmem : m ∈ c.matrices) {po : PointOpening EF} (hpo : po ∈ m.points) :
    po.point = ζ ∨ po.point = nextPoint (F := F) (m.logDegree - 1) ζ := by
  rw [CertiFri.Exec.Zk.openingClaimsZk_unmasked sys proof ζ hm] at hc
  obtain ⟨i, hi⟩ := Array.getElem?_of_mem hc
  rw [doubleDomains_getElem?, Array.getElem?_modify] at hi
  obtain ⟨c', hc', rfl⟩ : ∃ c', (c' ∈ openingClaims sys proof ζ ∨
      ∃ c'' ∈ openingClaims sys proof ζ, c' = { c'' with
        matrices := c''.matrices.push (matrixOpening (maxLogDegreeOf proof) [ζ]
          (proof.quotientOpened.getD (activeIndices proof.active).length #[])) }) ∧
      c = doubleClaim c' := by
    split at hi
    · obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp hi
      obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hx
      exact ⟨_, .inr ⟨y, Array.mem_of_getElem? hy, rfl⟩, rfl⟩
    · obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp hi
      exact ⟨x, .inl (Array.mem_of_getElem? hx), rfl⟩
  simp only [doubleClaim, Array.mem_map] at hmem
  obtain ⟨m', hm', rfl⟩ := hmem
  simp only [Nat.add_sub_cancel]
  rcases hc' with hc' | ⟨c'', hc'', rfl⟩
  · exact point_of_mem_openingClaims sys proof ζ hc' hm' hpo
  · rcases Array.mem_push.mp hm' with hm' | rfl
    · exact point_of_mem_openingClaims sys proof ζ hc'' hm' hpo
    · exact .inl (List.mem_singleton.mp (point_mem_of_mem_matrixOpeningZk hpo))

/-! ### The shape of the claims -/

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] in
/-- Appending a matrix to the claims of commitment `i` appends its shape. -/
theorem claimShape_modify_push (X : Array (CommitmentOpening EF D)) (i : ℕ)
    (r : MatrixOpening EF) :
    claimShape (X.modify i fun c => { c with matrices := c.matrices.push r }) =
      (claimShape X).modify i (· ++ [⟨r.logDegree, claimedWidth r, r.points.size⟩]) := by
  apply List.ext_getElem?
  intro j
  simp only [claimShape, Array.toList_modify, List.getElem?_map, List.getElem?_modify]
  split
  · cases X.toList[j]? <;> simp
  · simp

/-- The claims of a proof that passes the `v6-zk` shape check, before the
randomizer and the doubling, have the `v6` layout with the `v6-zk` quotient
width. -/
theorem claimShape_openingClaims_zkBase {zp : ZkParams} (sys : System F D)
    (proof : Proof F EF D InputProof CommitProof) (h : shapeOkZk zp sys proof = true) (ζ : EF) :
    claimShape (openingClaims sys proof ζ) =
      [traceShapes (activeIndices proof.active) proof.logDegrees
          (fun ci => (sys.circuits.getD ci default).mainWidth) 2,
        traceShapes (activeIndices proof.active) proof.logDegrees
          (fun ci => (sys.circuits.getD ci default).stage2Width) 2,
        traceShapes (activeIndices proof.active) proof.logDegrees
          (fun ci => 2 * (sys.circuits.getD ci default).quotientDegreeZk *
            ExtensionOps.degree (F := F) (EF := EF)) 1]
        ++ match sys.preprocessedCommit with
          | some _ => [fixedShapes sys (activeIndices proof.active) proof.logDegrees]
          | none => [] := by
  have h1 := map_shape_tracesZk (activeIndices proof.active) proof.logDegrees proof.stage1Opened
    (fun k => [ζ, nextPoint (F := F) k ζ]) (fun ci => (sys.circuits.getD ci default).mainWidth) 2
    (fun _ => ⟨List.cons_ne_nil _ _, rfl⟩) fun p hp => (shapeOkZk_active h hp).2.2.1
  have h2 := map_shape_tracesZk (activeIndices proof.active) proof.logDegrees proof.stage2Opened
    (fun k => [ζ, nextPoint (F := F) k ζ]) (fun ci => (sys.circuits.getD ci default).stage2Width)
    2 (fun _ => ⟨List.cons_ne_nil _ _, rfl⟩) fun p hp => (shapeOkZk_active h hp).2.2.2.1
  have h3 := map_shape_tracesZk (activeIndices proof.active) proof.logDegrees proof.quotientOpened
    (fun _ => [ζ])
    (fun ci => 2 * (sys.circuits.getD ci default).quotientDegreeZk *
      ExtensionOps.degree (F := F) (EF := EF)) 1
    (fun _ => ⟨List.cons_ne_nil _ _, rfl⟩) fun p hp => (shapeOkZk_active h hp).2.2.2.2.2.1
  simp only [openingClaims, claimShape]
  cases sys.preprocessedCommit with
  | none =>
    simp only [Array.append_empty, List.append_nil, List.map_cons, List.map_nil]
    rw [h1, h2, h3]
  | some c =>
    simp only [Array.toList_append, List.map_append, List.map_cons, List.map_nil]
    rw [h1, h2, h3, List.map_filterMap, fixedShapes]
    refine congrArg (fun x => _ ++ [x]) (List.filterMap_congr fun ci hci => ?_)
    by_cases hn : (sys.preprocessedIndices.getD ci none).isNone = true
    · rw [ite_eq_left hn, ite_eq_left hn]
      rfl
    · rw [ite_eq_right hn, ite_eq_right hn]
      rw [Bool.not_eq_true] at hn
      cases hidx : (activeIndices proof.active).idxOf? ci with
      | some pos =>
        exact congrArg some (shape_matrixOpeningZk _ (List.cons_ne_nil _ _)
          ((shapeOkZk_active h (mem_zipIdx_of_idxOf?Zk hidx)).2.2.2.2.1
            (fun h0 => by simp [h0] at hn)))
      | none =>
        exact congrArg some (shape_matrixOpeningZk _ (List.cons_ne_nil _ _)
          (shapeOkZk_inactive h (List.mem_range.mp hci) (List.idxOf?_eq_none_iff.mp hidx) hn))

/-- **The shape of the `v6-zk` claims.** The opening claims of a proof with
one active circuit that passes the `v6-zk` shape check have the shape
`starkShapeZk`. -/
theorem claimShape_openingClaimsZk {zp : ZkParams} (sys : System F D)
    (proof : Proof F EF D InputProof CommitProof) (h : shapeOkZk zp sys proof = true)
    (hm : masked proof = false) (ζ : EF) :
    claimShape (openingClaimsZk sys proof ζ) =
      starkShapeZk sys (ExtensionOps.degree (F := F) (EF := EF)) zp.randomizerWidth proof.active
        proof.logDegrees := by
  have hr := shape_matrixOpeningZk (maxLogDegreeOf proof) (points := [ζ])
    (rows := proof.quotientOpened.getD (activeIndices proof.active).length #[])
    (w := zp.randomizerWidth) (List.cons_ne_nil _ _) (shapeOkZk_spec h).2.2.2.2.2.2.2.2.2.1
  rw [CertiFri.Exec.Zk.openingClaimsZk_unmasked sys proof ζ hm,
    CertiFri.Exec.Zk.claimShape_doubleDomains, claimShape_modify_push,
    claimShape_openingClaims_zkBase sys proof h ζ, hr]
  simp only [starkShapeZk, maxLogDegreeOf, List.cons_append, List.modify_succ_cons,
    List.modify_zero_cons, List.map_cons, List.map_append, List.map_nil]
  cases sys.preprocessedCommit <;> rfl

/-- The claims of a proof that passes the `v6-zk` shape check have as many
values at every point of a matrix as at its first. -/
theorem widthsUniform_openingClaimsZk {zp : ZkParams} (sys : System F D)
    (proof : Proof F EF D InputProof CommitProof) (h : shapeOkZk zp sys proof = true)
    (hm : masked proof = false) (ζ : EF) :
    widthsUniform (openingClaimsZk sys proof ζ) = true := by
  rw [CertiFri.Exec.Zk.openingClaimsZk_unmasked sys proof ζ hm,
    CertiFri.Exec.Zk.widthsUniform_doubleDomains, widthsUniform, Array.all_eq_true_iff_forall_mem]
  intro c hc
  rw [Array.all_eq_true_iff_forall_mem]
  intro m hm'
  obtain ⟨i, hi⟩ := Array.getElem?_of_mem hc
  rw [Array.getElem?_modify] at hi
  -- Every matrix is given by rows that pass `rowsOk`.
  have hbase : ∀ c' ∈ openingClaims sys proof ζ, ∀ m' ∈ c'.matrices,
      ∃ k points rows count w, m' = matrixOpening k points rows ∧ rowsOk rows count w = true := by
    intro c' hc' m' hm''
    simp only [openingClaims, Array.mem_append, List.mem_toArray, List.mem_cons,
      List.not_mem_nil, or_false] at hc'
    rcases hc' with (rfl | rfl | rfl) | hc'
    · simp only [List.mem_toArray, List.mem_map] at hm''
      obtain ⟨p, hp, rfl⟩ := hm''
      exact ⟨_, _, _, _, _, rfl, (shapeOkZk_active h hp).2.2.1⟩
    · simp only [List.mem_toArray, List.mem_map] at hm''
      obtain ⟨p, hp, rfl⟩ := hm''
      exact ⟨_, _, _, _, _, rfl, (shapeOkZk_active h hp).2.2.2.1⟩
    · simp only [List.mem_toArray, List.mem_map] at hm''
      obtain ⟨p, hp, rfl⟩ := hm''
      exact ⟨_, _, _, _, _, rfl, (shapeOkZk_active h hp).2.2.2.2.2.1⟩
    · split at hc'
      · simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hc'
        subst hc'
        simp only [List.mem_toArray, List.mem_filterMap, List.mem_range] at hm''
        obtain ⟨ci, hci, hm''⟩ := hm''
        by_cases hn : (sys.preprocessedIndices.getD ci none).isNone = true
        · rw [ite_eq_left hn] at hm''
          cases hm''
        · rw [ite_eq_right hn] at hm''
          rw [Bool.not_eq_true] at hn
          cases hidx : (activeIndices proof.active).idxOf? ci with
          | some pos =>
            rw [hidx, Option.some.injEq] at hm''
            exact ⟨_, _, _, _, _, hm''.symm,
              (shapeOkZk_active h (mem_zipIdx_of_idxOf?Zk hidx)).2.2.2.2.1
                (fun h0 => by simp [h0] at hn)⟩
          | none =>
            rw [hidx, Option.some.injEq] at hm''
            exact ⟨_, _, _, _, _, hm''.symm,
              shapeOkZk_inactive h hci (List.idxOf?_eq_none_iff.mp hidx) hn⟩
      · exact absurd hc' (Array.not_mem_empty c')
  have hrand : ∃ k points rows count w,
      matrixOpening (maxLogDegreeOf proof) [ζ]
          (proof.quotientOpened.getD (activeIndices proof.active).length #[]) =
        matrixOpening k points rows ∧ rowsOk rows count w = true :=
    ⟨_, _, _, _, _, rfl, (shapeOkZk_spec h).2.2.2.2.2.2.2.2.2.1⟩
  obtain ⟨k, points, rows, count, w, rfl, hrows⟩ : ∃ k points rows count w,
      m = matrixOpening k points rows ∧ rowsOk rows count w = true := by
    split at hi
    · obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp hi
      rcases Array.mem_push.mp hm' with hm' | rfl
      · exact hbase x (Array.mem_of_getElem? hx) m hm'
      · exact hrand
    · exact hbase c (Array.mem_of_getElem? hi) m hm'
  exact uniform_matrixOpeningZk k points hrows

end Claims

end CertiFri.Exec.Stark

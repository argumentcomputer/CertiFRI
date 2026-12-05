import CertiFriProofs.Exec.Stark.ShapeZk
import CertiFriProofs.Exec.Stark.Link

/-!
# Johnson balls and the check at `ζ` for the hiding proof shape

Hiding counterpart of `Exec/Stark/JohnsonBall.lean` and of the Johnson-regime link of
`Exec/Stark/Link.lean`, for a hiding proof with one active circuit
(`CertiFri.Stark.VerifierZk`). Every column of a hiding proof is committed at twice its trace
height (`hidingShape`), so the Johnson ball of an active circuit with a trace of `2 ^ k` rows is
made of tuples of polynomials of degree at most `2 ^ (k + 1)` agreeing with the committed words on
a `θ`-fraction of the coset of `2 ^ (k + 1 + lb)` points. The rows of the trace are still read on
the trace domain of `2 ^ k` points, and the check at `ζ` is that of the circuit of the hiding
check (`Circuit.hidingView`, whose quotient has `2 * q_zk` chunks).

## Contents

* `circWordZk`, `InBallZk`: the committed words of an active circuit of a hiding proof and its
  Johnson ball. `exists_ballFinsetZk`: the ball has at most `L` tuples
  (`exists_wordBallFinset`, the same proof as for the ordinary shape).
* `ConstraintFailJZk`, `AlphaFailJZk`, `ZetaFailJZk`: some active circuit fails, for every tuple
  of its Johnson ball, some constraint on some row, the folded constraints on some row, or the
  check at `ζ` (`CircCFail`, `CircAFail`, `CircZFail` of `System.hidingView`).
* `fractionLE_alphaFailJZk`, `fractionLE_zetaFailJZk`: the constraint challenge costs
  `L * (constraintBound - 1) / |K|`, the out-of-domain point `L * zetaBoundZk / |K|`.
* `fractionLE_offCosetsZk`: all but a fraction `cosetBoundZk / |K|` of the points are off the
  cosets of a hiding proof.
* `claimsFail_of_zetaFailJZk`: **if a hiding proof with one active circuit passes its executable
  checks at `ζ` while `ZetaFailJZk` holds and `ζ` is off its cosets, its opening claims fail.**
-/

namespace CertiFri.Exec.Stark

open CertiFri.Stark CertiFri.Stark.Model CertiFri.Fri CertiFri.Oracle Polynomial

/-! ## Lists and claims -/

section ListsZk

private theorem length_flatMap_zipIdxZk {α β : Type} (f : α × ℕ → List β) (g : α → ℕ)
    (h : ∀ p, (f p).length = g p.1) (l : List α) (n : ℕ) :
    ((l.zipIdx n).flatMap f).length = (l.map g).sum := by
  induction l generalizing n with
  | nil => rfl
  | cons a l ih =>
    rw [List.zipIdx_cons, List.flatMap_cons, List.length_append, h, ih, List.map_cons,
      List.sum_cons]

private theorem getElem?_map_zipIdxZk {α β : Type} (f : α × ℕ → β) {l : List α} {a : α} {i : ℕ}
    (h : (a, i) ∈ l.zipIdx) : (l.zipIdx.map f).toArray[i]? = some (f (a, i)) := by
  rw [List.getElem?_toArray, List.getElem?_map, List.getElem?_zipIdx,
    List.mem_zipIdx_iff_getElem?.mp h, Option.map_some, Option.map_some, Nat.zero_add]

private theorem getElem?_filterMapZk {α β : Type} (f : α → Option β) {l : List α} {i : ℕ} {a : α}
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

private theorem idxOf?_of_mem_zipIdxZk {l : List ℕ} (hl : l.Nodup) {a i : ℕ}
    (h : (a, i) ∈ l.zipIdx) : l.idxOf? a = some i := by
  have hi := List.mem_zipIdx_iff_getElem?.mp h
  obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.mp hi
  rw [List.idxOf?, List.findIdx?_eq_some_iff_getElem]
  refine ⟨hlt, by simpa using hget, fun j hji => ?_⟩
  have hne : l[j] ≠ l[i] := fun e => by
    have := (List.Nodup.getElem_inj_iff hl).mp e
    omega
  simpa [hget] using hne

private theorem getElem?_filterMap_rangeZk {β : Type} (f : ℕ → Option β) (q : ℕ → Bool)
    (hq : ∀ c, (f c).isSome = q c) {n i : ℕ} (hi : i < n) {y : β} (hy : f i = some y) :
    ((List.range n).filterMap f)[((List.range i).filter q).length]? = some y := by
  have h := getElem?_filterMapZk f (List.getElem?_range hi) hy
  rwa [List.take_range, min_eq_left hi.le, show (fun c => (f c).isSome) = q from funext hq] at h

private theorem getD_map_mapZk {α β : Type} (φ : α → β) (ms : Array (Array α)) (i : ℕ) :
    (ms.map fun row => row.map φ).getD i #[] = (ms.getD i #[]).map φ := by
  rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.getElem?_map]
  cases ms[i]? with
  | none => exact Array.map_empty.symm
  | some a => rfl

end ListsZk

section MatrixZk

variable {EF D : Type}

private theorem size_claimPointsZk (lb : ℕ) (claims : Array (CommitmentOpening EF D)) :
    (claimPoints claims).size = (pointRefs lb (claimShape claims)).length := by
  rw [pointRefs, length_flatMap_zipIdxZk _ (fun mats => (mats.map (·.numPoints)).sum)
    (fun p => length_flatMap_zipIdxZk _ (·.numPoints) (fun q => List.length_replicate) p.1 0)]
  simp only [claimPoints, claimShape, List.size_toArray, List.length_flatMap, List.map_map,
    List.length_map, Array.length_toList, Function.comp_def]

private theorem uniform_matrixOpeningZk (k : ℕ) (points : List EF) {rows : Array (Array EF)}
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

private theorem point_mem_of_mem_matrixOpeningZk {k : ℕ} {points : List EF}
    {rows : Array (Array EF)} {po : PointOpening EF}
    (h : po ∈ (matrixOpening k points rows).points) : po.point ∈ points := by
  simp only [matrixOpening, List.mem_toArray, List.mem_map] at h
  obtain ⟨⟨x, row⟩, hmem, rfl⟩ := h
  exact (List.of_mem_zip hmem).1

end MatrixZk

/-! ## The opening claims of a hiding proof -/

section ClaimsZk

variable {F EF D : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  {hp : HidingParams} {sys : System F D}

/-- Every matrix of the opening claims of a hiding proof that passes `shapeOkZk` is given by rows
that pass `rowsOk`. -/
private theorem exists_rowsOk_of_mem_openingClaimsZk {InputProof CommitProof : Type}
    {proof : Proof F EF D InputProof CommitProof} (h : shapeOkZk hp sys proof = true) {ζ : EF}
    {c : CommitmentOpening EF D} (hc : c ∈ openingClaimsZk sys proof ζ) {m : MatrixOpening EF}
    (hm : m ∈ c.matrices) :
    ∃ k points rows count w, m = matrixOpening k points rows ∧ rowsOk rows count w = true := by
  have hf := shapeZkFacts_of_shapeOkZk h
  simp only [openingClaimsZk, Array.mem_append, List.mem_toArray, List.mem_cons,
    List.not_mem_nil, or_false] at hc
  rcases hc with (rfl | rfl | rfl) | hc
  · simp only [List.mem_toArray, List.mem_map] at hm
    obtain ⟨p, hp', rfl⟩ := hm
    exact ⟨_, _, _, _, _, rfl, (active_of_shapeOkZk h hp').2.2.2.2.1⟩
  · simp only [Array.mem_append, List.mem_toArray, List.mem_map] at hm
    rcases hm with ⟨p, hp', rfl⟩ | hm
    · exact ⟨_, _, _, _, _, rfl, (active_of_shapeOkZk h hp').2.2.2.2.2.1⟩
    · split at hm
      · next hu =>
        simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hm
        exact ⟨_, _, _, _, _, hm, hf.mask hu⟩
      · exact absurd hm (Array.not_mem_empty m)
  · simp only [Array.mem_append, List.mem_toArray, List.mem_map, List.mem_cons,
      List.not_mem_nil, or_false] at hm
    rcases hm with ⟨p, hp', rfl⟩ | rfl
    · exact ⟨_, _, _, _, _, rfl, (active_of_shapeOkZk h hp').2.2.2.2.2.2.1⟩
    · exact ⟨_, _, _, _, _, rfl, hf.randomizer⟩
  · split at hc
    · simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hc
      subst hc
      simp only [List.mem_toArray, List.mem_filterMap, List.mem_range] at hm
      obtain ⟨ci, hci, hm⟩ := hm
      by_cases hn : (sys.preprocessedIndices.getD ci none).isNone = true
      · rw [ite_eq_left hn] at hm
        cases hm
      · rw [ite_eq_right hn] at hm
        rw [Bool.not_eq_true] at hn
        cases hidx : (activeIndices proof.active).idxOf? ci with
        | some pos =>
          rw [hidx, Option.some.injEq] at hm
          exact ⟨_, _, _, _, _, hm.symm,
            (active_of_shapeOkZk h (mem_zipIdx_of_idxOf?_zk hidx)).2.2.2.2.2.2.2 hn⟩
        | none =>
          rw [hidx, Option.some.injEq] at hm
          exact ⟨_, _, _, _, _, hm.symm,
            rowsOk_fixed_of_shapeOkZk h hci (List.idxOf?_eq_none_iff.mp hidx) hn⟩
    · exact absurd hc (Array.not_mem_empty c)

/-- The opening claims of a hiding proof that passes `shapeOkZk` have as many values at every
point of a matrix as at its first. -/
theorem widthsUniform_openingClaimsZk {InputProof CommitProof : Type}
    (proof : Proof F EF D InputProof CommitProof) (h : shapeOkZk hp sys proof = true) (ζ : EF) :
    widthsUniform (openingClaimsZk sys proof ζ) = true := by
  rw [widthsUniform, Array.all_eq_true_iff_forall_mem]
  intro c hc
  rw [Array.all_eq_true_iff_forall_mem]
  intro m hm
  obtain ⟨k, points, rows, count, w, rfl, hrows⟩ := exists_rowsOk_of_mem_openingClaimsZk h hc hm
  exact uniform_matrixOpeningZk k points hrows

/-- **The opening points of a hiding proof.** Every opening point of a matrix of the hiding
claims, committed at log-height `h`, is `ζ` or the successor of `ζ` on the domain of `2 ^ (h - 1)`
points: the trace domain of a matrix committed at twice its trace height. -/
theorem point_of_mem_openingClaimsZk {InputProof CommitProof : Type}
    (proof : Proof F EF D InputProof CommitProof) (ζ : EF) {c : CommitmentOpening EF D}
    (hc : c ∈ openingClaimsZk sys proof ζ) {m : MatrixOpening EF} (hm : m ∈ c.matrices)
    {po : PointOpening EF} (hpo : po ∈ m.points) :
    po.point = ζ ∨ po.point = nextPoint (F := F) (m.logDegree - 1) ζ := by
  have key : ∀ (k : ℕ) (pts : List EF) (rows : Array (Array EF)),
      (∀ x ∈ pts, x = ζ ∨ x = nextPoint (F := F) (k + 1 - 1) ζ) →
      po ∈ (matrixOpening (k + 1) pts rows).points →
        po.point = ζ ∨
          po.point = nextPoint (F := F) ((matrixOpening (k + 1) pts rows).logDegree - 1) ζ :=
    fun k pts rows hpts h => hpts _ (point_mem_of_mem_matrixOpeningZk h)
  have h2 : ∀ k : ℕ, ∀ x ∈ [ζ, nextPoint (F := F) k ζ],
      x = ζ ∨ x = nextPoint (F := F) (k + 1 - 1) ζ := by
    intro k x hx
    rw [Nat.add_sub_cancel]
    simpa using hx
  have h1 : ∀ k : ℕ, ∀ x ∈ [ζ], x = ζ ∨ x = nextPoint (F := F) (k + 1 - 1) ζ := by
    intro k x hx
    exact Or.inl (by simpa using hx)
  simp only [openingClaimsZk, Array.mem_append, List.mem_toArray, List.mem_cons,
    List.not_mem_nil, or_false] at hc
  rcases hc with (rfl | rfl | rfl) | hc
  · simp only [List.mem_toArray, List.mem_map] at hm
    obtain ⟨p, -, rfl⟩ := hm
    exact key _ _ _ (h2 _) hpo
  · simp only [Array.mem_append, List.mem_toArray, List.mem_map] at hm
    rcases hm with ⟨p, -, rfl⟩ | hm
    · exact key _ _ _ (h2 _) hpo
    · split at hm
      · simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hm
        subst hm
        exact key _ _ _ (h1 _) hpo
      · exact absurd hm (Array.not_mem_empty m)
  · simp only [Array.mem_append, List.mem_toArray, List.mem_map, List.mem_cons,
      List.not_mem_nil, or_false] at hm
    rcases hm with ⟨p, -, rfl⟩ | rfl
    · exact key _ _ _ (h1 _) hpo
    · exact key _ _ _ (h1 _) hpo
  · split at hc
    · simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hc
      subst hc
      simp only [List.mem_toArray, List.mem_filterMap, List.mem_range] at hm
      obtain ⟨ci, -, hm⟩ := hm
      by_cases hn : (sys.preprocessedIndices.getD ci none).isNone = true
      · rw [ite_eq_left hn] at hm
        cases hm
      · rw [ite_eq_right hn] at hm
        cases hidx : (activeIndices proof.active).idxOf? ci with
        | some pos =>
          rw [hidx, Option.some.injEq] at hm
          subst hm
          exact key _ _ _ (h2 _) hpo
        | none =>
          rw [hidx, Option.some.injEq] at hm
          subst hm
          exact key _ _ _ (h1 _) hpo
    · exact absurd hc (Array.not_mem_empty c)

omit [TwoAdicOps F] in
/-- **What `shapeOkZk` says of an active circuit, for the link**: it is a circuit of the system,
and it has no fixed trace if the system has no commitment to fixed traces. -/
private theorem shapeOkZk_active {InputProof CommitProof : Type}
    {proof : Proof F EF D InputProof CommitProof} (h : shapeOkZk hp sys proof = true) {ci pos : ℕ}
    (hp' : (ci, pos) ∈ (activeIndices proof.active).zipIdx) :
    ci < sys.circuits.size ∧
      (sys.preprocessedCommit = none → sys.preprocessedIndices.getD ci none = none) := by
  have hf := shapeZkFacts_of_shapeOkZk h
  refine ⟨?_, fun hnone => ?_⟩
  · have hmem : ci ∈ activeIndices proof.active :=
      List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hp')
    rw [← hf.active_size]
    exact List.mem_range.mp (List.mem_filter.mp hmem).1
  · have hcommit : (sys.preprocessedCommit.isNone ==
        ((sys.preprocessedIndices.toList.filter Option.isSome).length == 0)) = true := by
      simp only [shapeOkZk, Bool.and_eq_true] at h
      exact h.1.1.1.1.1.1.1.1.1.2
    rw [hnone] at hcommit
    have hlen : (List.filter Option.isSome sys.preprocessedIndices.toList).length = 0 := by
      simpa using hcommit
    rw [Array.getD_eq_getD_getElem?]
    rcases hget : sys.preprocessedIndices[ci]? with _ | a
    · rfl
    · have ha := List.filter_eq_nil_iff.mp (List.eq_nil_of_length_eq_zero hlen) a
        (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hget))
      rw [Option.getD_some]
      simpa using ha

/-- **The hiding claims about the traces of an active circuit**: the first three commitments,
with the rows opened for the circuit, each matrix at twice the trace height. -/
private theorem openingClaimsZk_traces {InputProof CommitProof : Type}
    (proof : Proof F EF D InputProof CommitProof) (ζ : EF) {ci pos : ℕ}
    (hp' : (ci, pos) ∈ (activeIndices proof.active).zipIdx) :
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
  refine ⟨⟨_, (Array.getElem?_append_left (show 0 < 3 by omega)).trans rfl,
      getElem?_map_zipIdxZk _ hp'⟩, ⟨_, (Array.getElem?_append_left (show 1 < 3 by omega)).trans rfl,
      ?_⟩, ⟨_, (Array.getElem?_append_left (show 2 < 3 by omega)).trans rfl, ?_⟩⟩
  · exact (Array.getElem?_append_left
      (by rw [List.size_toArray, List.length_map, List.length_zipIdx]
          exact pos_lt_of_mem_zipIdx hp')).trans (getElem?_map_zipIdxZk _ hp')
  · exact (Array.getElem?_append_left
      (by rw [List.size_toArray, List.length_map, List.length_zipIdx]
          exact pos_lt_of_mem_zipIdx hp')).trans (getElem?_map_zipIdxZk _ hp')

/-- **The hiding claims about the fixed trace of an active circuit**: the fourth commitment, at
position `fixedRank sys ci`, at twice the trace height. -/
private theorem openingClaimsZk_fixed {InputProof CommitProof : Type}
    (proof : Proof F EF D InputProof CommitProof) (ζ : EF) {root : D}
    (hroot : sys.preprocessedCommit = some root) {ci pos : ℕ}
    (hp' : (ci, pos) ∈ (activeIndices proof.active).zipIdx) (hci : ci < sys.circuits.size)
    (hsome : sys.preprocessedIndices.getD ci none ≠ none) :
    ∃ ms, (openingClaimsZk sys proof ζ)[3]? = some ⟨root, ms⟩ ∧
      ms[fixedRank sys ci]? = some (matrixOpening (proof.logDegrees.getD pos 0 + 1)
        [ζ, nextPoint (F := F) (proof.logDegrees.getD pos 0) ζ]
        (preprocessedRows sys proof ci)) := by
  have hidx : (activeIndices proof.active).idxOf? ci = some pos :=
    idxOf?_of_mem_zipIdxZk (List.Nodup.filter _ List.nodup_range) hp'
  have key : ∀ a b c d : CommitmentOpening EF D, (#[a, b, c] ++ #[d])[3]? = some d :=
    fun _ _ _ _ => rfl
  simp only [openingClaimsZk, hroot]
  refine ⟨_, key _ _ _ _, ?_⟩
  · rw [List.getElem?_toArray]
    refine getElem?_filterMap_rangeZk _ _ (fun c => ?_) hci ?_
    · rcases sys.preprocessedIndices.getD c none with _ | slot
      · rfl
      · cases List.idxOf? c (activeIndices proof.active) <;> rfl
    · rw [ite_eq_right (by rw [Option.isNone_iff_eq_none]; exact hsome), hidx]

end ClaimsZk

/-! ## The Johnson ball of an active circuit of a hiding proof -/

section BallZk

variable {F EF D K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Field K] [DecidableEq K] (M : StarkModel F EF K) (sys : System F D) (prm : HidingParams)

/-- **The committed word of coordinate `i` of active circuit `p = (ci, pos)` of a hiding proof**,
in the layout `pre ++ main ++ stage2 ++ quotient` of the circuit of the hiding check, on the coset
of `2 ^ (k + 1 + lb)` points for a trace of `2 ^ k` rows. -/
noncomputable def circWordZk (com : Compiled.Committed K D) (active : Array Bool)
    (logDegrees : Array ℕ) (stage1 stage2 quot : D) (p : ℕ × ℕ) (i : ℕ) : K → K :=
  if i < (sys.hidingView.circuits.getD p.1 default).preprocessedWidth then
    match sys.preprocessedCommit with
    | some root => M.colWord com root
        (batchDims sys.fri.logBlowup
          ((hidingShape sys M.extData.d prm active logDegrees).getD 3 []))
        (fixedRank sys p.1) i (logDegrees.getD p.2 0 + 1 + sys.fri.logBlowup)
    | none => fun _ => 0
  else if i < (sys.hidingView.circuits.getD p.1 default).preprocessedWidth +
      (sys.hidingView.circuits.getD p.1 default).mainWidth then
    M.colWord com stage1
      (batchDims sys.fri.logBlowup ((hidingShape sys M.extData.d prm active logDegrees).getD 0 []))
      p.2 (i - (sys.hidingView.circuits.getD p.1 default).preprocessedWidth)
      (logDegrees.getD p.2 0 + 1 + sys.fri.logBlowup)
  else if i < w12 (sys.hidingView.circuits.getD p.1 default) then
    M.colWord com stage2
      (batchDims sys.fri.logBlowup ((hidingShape sys M.extData.d prm active logDegrees).getD 1 []))
      p.2 (i - (sys.hidingView.circuits.getD p.1 default).preprocessedWidth -
        (sys.hidingView.circuits.getD p.1 default).mainWidth)
      (logDegrees.getD p.2 0 + 1 + sys.fri.logBlowup)
  else
    M.colWord com quot
      (batchDims sys.fri.logBlowup ((hidingShape sys M.extData.d prm active logDegrees).getD 2 []))
      p.2 (i - w12 (sys.hidingView.circuits.getD p.1 default))
      (logDegrees.getD p.2 0 + 1 + sys.fri.logBlowup)

/-- **The Johnson ball of active circuit `p` of a hiding proof**: tuples of polynomials of degree
at most `2 ^ (logDegrees[pos] + 1)` agreeing jointly with the committed words of the circuit on a
set `B` of the coset holding a fraction `θ` of it. -/
def InBallZk (com : Compiled.Committed K D) (active : Array Bool) (logDegrees : Array ℕ)
    (stage1 stage2 quot : D) (θ : ℝ) (p : ℕ × ℕ) {m : ℕ} (v : Fin m → K[X]) : Prop :=
  (∀ i, (v i).degree < (2 ^ (logDegrees.getD p.2 0 + 1) + 1 : ℕ)) ∧
    ∃ B ⊆ M.coset (logDegrees.getD p.2 0 + 1 + sys.fri.logBlowup),
      θ * (M.coset (logDegrees.getD p.2 0 + 1 + sys.fri.logBlowup)).card ≤ B.card ∧
      ∀ x ∈ B, ∀ i : Fin m,
        circWordZk M sys prm com active logDegrees stage1 stage2 quot p i x = (v i).eval x

/-- Some active circuit of a hiding proof fails some constraint on some row for every tuple of
its Johnson ball. -/
def ConstraintFailJZk (θ : ℝ) (com : Compiled.Committed K D) (active : Array Bool)
    (logDegrees : Array ℕ) (stage1 stage2 quot : D) (β γ acc0 : K) (accs : Array K) : Prop :=
  ∃ p ∈ (activeIndices active).zipIdx,
    ∀ v : Fin (w12 (sys.hidingView.circuits.getD p.1 default)) → K[X],
      InBallZk M sys prm com active logDegrees stage1 stage2 quot θ p v →
        CircCFail M sys.hidingView logDegrees β γ acc0 accs p
          (colsOfTuple (sys.hidingView.circuits.getD p.1 default)
            (qwOf M (sys.hidingView.circuits.getD p.1 default)) v)

/-- Some active circuit of a hiding proof has a non-zero folded constraint on some row for every
tuple of its Johnson ball. -/
def AlphaFailJZk (θ : ℝ) (com : Compiled.Committed K D) (active : Array Bool)
    (logDegrees : Array ℕ) (stage1 stage2 quot : D) (β γ acc0 : K) (accs : Array K)
    (α : K) : Prop :=
  ∃ p ∈ (activeIndices active).zipIdx,
    ∀ v : Fin (w12 (sys.hidingView.circuits.getD p.1 default)) → K[X],
      InBallZk M sys prm com active logDegrees stage1 stage2 quot θ p v →
        CircAFail M sys.hidingView logDegrees β γ acc0 accs p
          (colsOfTuple (sys.hidingView.circuits.getD p.1 default)
            (qwOf M (sys.hidingView.circuits.getD p.1 default)) v) α

/-- Some active circuit of a hiding proof fails the check at `ζ` for every tuple (with quotient)
of its Johnson ball. -/
def ZetaFailJZk (θ : ℝ) (com : Compiled.Committed K D) (active : Array Bool)
    (logDegrees : Array ℕ) (stage1 stage2 quot : D) (β γ acc0 : K) (accs : Array K)
    (α ζ : K) : Prop :=
  ∃ p ∈ (activeIndices active).zipIdx,
    ∀ w : Fin (w12 (sys.hidingView.circuits.getD p.1 default) +
        qwOf M (sys.hidingView.circuits.getD p.1 default)) → K[X],
      InBallZk M sys prm com active logDegrees stage1 stage2 quot θ p w →
        CircZFail M sys.hidingView logDegrees β γ acc0 accs p
          (colsOfTuple (sys.hidingView.circuits.getD p.1 default)
            (qwOf M (sys.hidingView.circuits.getD p.1 default)) w) α ζ

variable {M sys prm}

/-- The projection of a tuple of the ball with quotient is in the ball without quotient. -/
theorem inBallZk_projTuple {com : Compiled.Committed K D} {active : Array Bool}
    {logDegrees : Array ℕ} {stage1 stage2 quot : D} {θ : ℝ} {p : ℕ × ℕ} {qw : ℕ}
    {w : Fin (w12 (sys.hidingView.circuits.getD p.1 default) + qw) → K[X]}
    (h : InBallZk M sys prm com active logDegrees stage1 stage2 quot θ p w) :
    InBallZk M sys prm com active logDegrees stage1 stage2 quot θ p
      (projTuple (sys.hidingView.circuits.getD p.1 default) w) := by
  obtain ⟨hdeg, B, hB, hcard, hagree⟩ := h
  exact ⟨fun i => hdeg _, B, hB, hcard, fun x hx i =>
    hagree x hx (Fin.castLE (Nat.le_add_right _ _) i)⟩

/-- The ball without quotient does not read the commitment to the quotients. -/
theorem inBallZk_quot_congr {com com' : Compiled.Committed K D} {active : Array Bool}
    {logDegrees : Array ℕ} {stage1 stage2 quot quot' : D} {θ : ℝ} {p : ℕ × ℕ}
    (h1 : com stage1 = com' stage1) (h2 : com stage2 = com' stage2)
    (h3 : ∀ root, sys.preprocessedCommit = some root → com root = com' root)
    {v : Fin (w12 (sys.hidingView.circuits.getD p.1 default)) → K[X]} :
    InBallZk M sys prm com active logDegrees stage1 stage2 quot θ p v ↔
      InBallZk M sys prm com' active logDegrees stage1 stage2 quot' θ p v := by
  have hw : ∀ i : Fin (w12 (sys.hidingView.circuits.getD p.1 default)),
      circWordZk M sys prm com active logDegrees stage1 stage2 quot p i =
        circWordZk M sys prm com' active logDegrees stage1 stage2 quot' p i := by
    intro i
    have hi := i.isLt
    unfold circWordZk
    split_ifs with ha hb
    · cases hpc : sys.preprocessedCommit with
      | none => rfl
      | some root =>
        simp only
        unfold StarkModel.colWord
        rw [h3 root hpc]
    · unfold StarkModel.colWord; rw [h1]
    · unfold StarkModel.colWord; rw [h2]
  unfold InBallZk
  simp only [hw]

/-- **The Johnson list of an active circuit of a hiding proof** (Lemma B): at most `L` tuples. -/
theorem exists_ballFinsetZk (com : Compiled.Committed K D) (active : Array Bool)
    (logDegrees : Array ℕ) (stage1 stage2 quot : D) {θ : ℝ} (p : ℕ × ℕ) (m : ℕ) {L : ℕ}
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2)
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1)
    (hh : logDegrees.getD p.2 0 + 1 + sys.fri.logBlowup ≤ TwoAdicOps.twoAdicity (F := F)) :
    ∃ S : Finset (Fin m → K[X]), S.card ≤ L ∧
      ∀ v : Fin m → K[X], InBallZk M sys prm com active logDegrees stage1 stage2 quot θ p v →
        v ∈ S := by
  obtain ⟨S, hS, hmem⟩ := exists_wordBallFinset M sys.fri.logBlowup (logDegrees.getD p.2 0 + 1)
    (fun i : Fin m => circWordZk M sys prm com active logDegrees stage1 stage2 quot p i) hθ0 hθ1
    hgap hL hh
  exact ⟨S, hS, fun v hv => hmem v hv.1 hv.2⟩

omit [FieldOps F] [TwoAdicOps F] in
/-- The circuits of the hiding check have the constraint values of the circuits. -/
theorem constraintBound_hidingView (sys : System F D) (d : ℕ) :
    constraintBound sys.hidingView d = constraintBound sys d := by
  simp only [constraintBound, System.hidingView, Array.toList_map, List.map_map]
  rfl

omit [FieldOps F] [TwoAdicOps F] in
/-- The trace of an active circuit of a hiding proof, at twice its height, sits in the first
domain of the opening. -/
theorem height_le_logMaxHeight_of_memZk {d : ℕ} {active : Array Bool} {logDegrees : Array ℕ}
    {p : ℕ × ℕ} (hp : p ∈ (activeIndices active).zipIdx) :
    logDegrees.getD p.2 0 + 1 + sys.fri.logBlowup ≤
      logMaxHeight sys.fri.logBlowup (hidingShape sys d prm active logDegrees) := by
  have hmem : (⟨logDegrees.getD p.2 0 + 1, (sys.circuits.getD p.1 default).mainWidth, 2⟩ :
      MatrixShape) ∈ (hidingShape sys d prm active logDegrees).flatten := by
    rw [hidingShape, List.flatten_append, List.flatten_cons]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨p, hp, rfl⟩))
  exact CertiFri.Exec.le_logMaxHeight hmem

private theorem le_foldr_maxJZk {l : List ℕ} {a : ℕ} (h : a ∈ l) : a ≤ l.foldr max 0 := by
  induction l with
  | nil => cases h
  | cons b l ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_max_left _ _
    · exact (ih h).trans (Nat.le_max_right _ _)

/-- **The constraint challenge for a hiding proof (Johnson).** If some active circuit fails some
constraint for every tuple of its Johnson ball, then for all but a fraction
`L * (constraintBound - 1) / |K|` of the `α` it has a non-zero folded constraint for every tuple
of its Johnson ball. -/
theorem fractionLE_alphaFailJZk [Fintype K] {θ : ℝ} {L : ℕ} {com : Compiled.Committed K D}
    {active : Array Bool} {logDegrees : Array ℕ} {stage1 stage2 quot : D} {β γ acc0 : K}
    {accs : Array K} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2)
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1)
    (htwo : logMaxHeight sys.fri.logBlowup (hidingShape sys M.extData.d prm active logDegrees) ≤
      TwoAdicOps.twoAdicity (F := F))
    (hact : active.size ≤ sys.circuits.size)
    (h : ConstraintFailJZk M sys prm θ com active logDegrees stage1 stage2 quot β γ acc0 accs) :
    FractionLE
      (fun α : K =>
        ¬ AlphaFailJZk M sys prm θ com active logDegrees stage1 stage2 quot β γ acc0 accs α)
      (L * ((constraintBound sys M.extData.d - 1 : ℕ) / Fintype.card K)) := by
  obtain ⟨p, hp, hall⟩ := h
  set c := sys.hidingView.circuits.getD p.1 default
  have hact' : active.size ≤ sys.hidingView.circuits.size := by
    rw [size_circuits_hidingView]; exact hact
  obtain ⟨S, hS, hmemS⟩ := exists_ballFinsetZk (M := M) (sys := sys) (prm := prm) com active
    logDegrees stage1 stage2 quot p (w12 c) hθ0 hθ1 hgap hL
    ((height_le_logMaxHeight_of_memZk hp).trans htwo)
  have hone : ∀ v ∈ S, FractionLE (fun α : K =>
      InBallZk M sys prm com active logDegrees stage1 stage2 quot θ p v ∧
        ¬ CircAFail M sys.hidingView logDegrees β γ acc0 accs p (colsOfTuple c (qwOf M c) v) α)
      ((constraintBound sys M.extData.d - 1 : ℕ) / Fintype.card K) := by
    intro v _
    by_cases hv : InBallZk M sys prm com active logDegrees stage1 stage2 quot θ p v
    · obtain ⟨r, hr, idx, hne⟩ := hall v hv
      have hsize : (circRowVals M sys.hidingView logDegrees β γ acc0 accs p
          (colsOfTuple c (qwOf M c) v) (M.gen (logDegrees.getD p.2 0) ^ r)).size ≤
          constraintBound sys M.extData.d := by
        rw [circRowVals, size_constraintVals, ← constraintBound_hidingView]
        exact le_foldr_maxJZk (List.mem_map_of_mem
          (f := fun c : Circuit F =>
            c.graph.zeros.size + lookupGroups c.graph.lookups.size c.lookupGroupSize *
              M.extData.d)
          (getD_mem_circuitsJ hact' hp))
      have hle : (((circRowVals M sys.hidingView logDegrees β γ acc0 accs p
          (colsOfTuple c (qwOf M c) v)
          (M.gen (logDegrees.getD p.2 0) ^ r)).size - 1 : ℕ) : ℝ) / Fintype.card K ≤
          ((constraintBound sys M.extData.d - 1 : ℕ) : ℝ) / Fintype.card K :=
        div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le_sub_right hsize 1))
          (Nat.cast_nonneg _)
      refine ((fractionLE_foldAlpha _ ⟨idx, hne⟩).mono_left fun α hα' => ?_).mono_right hle
      by_contra hfold
      exact hα'.2 ⟨r, hr, hfold⟩
    · exact (FractionLE.false.mono_right (by positivity)).mono_left fun α h => hv h.1
  refine (fractionLE_exists_mem_finset (by positivity) hS hone).mono_left fun α hα => ?_
  by_contra hno
  refine hα ⟨p, hp, fun v hv => ?_⟩
  by_contra hfail
  exact hno ⟨v, hmemS v hv, hv, hfail⟩

/-- **The out-of-domain point for a hiding proof (Johnson).** If some active circuit has a
non-zero folded constraint for every tuple of its Johnson ball, then for all but a fraction
`L * zetaBoundZk / |K|` of the `ζ` it fails the check at `ζ` for every tuple (with quotient) of its
Johnson ball. -/
theorem fractionLE_zetaFailJZk [Fintype K] {θ : ℝ} {L : ℕ} {com : Compiled.Committed K D}
    {active : Array Bool} {logDegrees : Array ℕ} {stage1 stage2 quot : D} {β γ acc0 : K}
    {accs : Array K} {α : K} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2)
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1)
    (htwo : logMaxHeight sys.fri.logBlowup (hidingShape sys M.extData.d prm active logDegrees) ≤
      TwoAdicOps.twoAdicity (F := F))
    (hact : active.size ≤ sys.circuits.size)
    (hdeg : ∀ pos, logDegrees.getD pos 0 ≤ sys.maxLogDegree)
    (h : AlphaFailJZk M sys prm θ com active logDegrees stage1 stage2 quot β γ acc0 accs α) :
    FractionLE
      (fun ζ : K =>
        ¬ ZetaFailJZk M sys prm θ com active logDegrees stage1 stage2 quot β γ acc0 accs α ζ)
      (L * (zetaBoundZk sys / Fintype.card K)) := by
  obtain ⟨p, hp, hall⟩ := h
  set c := sys.hidingView.circuits.getD p.1 default
  set k := logDegrees.getD p.2 0
  have hact' : active.size ≤ sys.hidingView.circuits.size := by
    rw [size_circuits_hidingView]; exact hact
  have hh : k + 1 + sys.fri.logBlowup ≤ TwoAdicOps.twoAdicity (F := F) :=
    (height_le_logMaxHeight_of_memZk hp).trans htwo
  obtain ⟨S, hS, hmemS⟩ := exists_ballFinsetZk (M := M) (sys := sys) (prm := prm) com active
    logDegrees stage1 stage2 quot p (w12 c + qwOf M c) hθ0 hθ1 hgap hL hh
  have hprim : IsPrimitiveRoot (M.gen k) (2 ^ k) := M.generator _ (by omega)
  have hbound : (c.zetaDegree (2 ^ k) (2 ^ (k + 1)) : ℝ) / Fintype.card K ≤
      zetaBoundZk sys / Fintype.card K := by
    refine div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) (Nat.cast_nonneg _)
    exact (le_foldr_maxJZk (List.mem_map_of_mem
      (f := fun k => c.zetaDegree (2 ^ k) (2 ^ (k + 1)))
      (List.mem_range.mpr (Nat.lt_succ_of_le (hdeg p.2))))).trans
      (le_foldr_maxJZk (List.mem_map_of_mem
        (f := fun c : Circuit F =>
          ((List.range (sys.maxLogDegree + 1)).map fun k =>
            c.zetaDegree (2 ^ k) (2 ^ (k + 1))).foldr max 0)
        (getD_mem_circuitsJ hact' hp)))
  have hone : ∀ w ∈ S, FractionLE (fun ζ : K =>
      InBallZk M sys prm com active logDegrees stage1 stage2 quot θ p w ∧
        ¬ CircZFail M sys.hidingView logDegrees β γ acc0 accs p (colsOfTuple c (qwOf M c) w) α ζ)
      (zetaBoundZk sys / Fintype.card K) := by
    intro w _
    by_cases hw : InBallZk M sys prm com active logDegrees stage1 stage2 quot θ p w
    · have hA := hall (projTuple c w) (inBallZk_projTuple hw)
      obtain ⟨hpre, hmain, hs2⟩ := colsOfTuple_projTuple c (qwOf M c) w
      obtain ⟨r, -, hne⟩ := (circAFail_congr hpre hmain hs2).mp hA
      refine ((fractionLE_zeta (n := 2 ^ k) M.base.toModel M.extData.basis M.extData.d
        M.extData.table c (M.gen k) (degLE_colsOfTuple c (qwOf M c) hw.1)
        (shardPublics M β γ acc0 accs p.2)
        (deltaScaled M.extData.d (2 ^ k) (M.gen k) (shardPublics M β γ acc0 accs p.2)) α
        ⟨M.gen k ^ r, ?_, ?_⟩).mono_left fun ζ hζ' => ?_).mono_right hbound
      · rw [← pow_mul, mul_comm, pow_mul, hprim.pow_eq_one, one_pow]
      · rw [eval_compPoly]; exact hne
      · by_contra hfail; exact hζ'.2 hfail
    · exact (FractionLE.false.mono_right (by positivity)).mono_left fun ζ h => hw h.1
  refine (fractionLE_exists_mem_finset (by positivity) hS hone).mono_left fun ζ hζ => ?_
  by_contra hno
  refine hζ ⟨p, hp, fun w hw => ?_⟩
  by_contra hfail
  exact hno ⟨w, hmemS w hw, hw, hfail⟩

omit [FieldOps F] [TwoAdicOps F] in
/-- A hiding shape has at most four matrices per circuit of the system, and two more: a main
trace, a lookup trace and a quotient per active circuit, the boundary mask, the randomizer, and a
fixed trace per circuit. -/
theorem length_flatten_hidingShape_le (sys : System F D) (d : ℕ) (prm : HidingParams)
    {active : Array Bool} (logDegrees : Array ℕ) (hact : active.size ≤ sys.circuits.size) :
    (hidingShape sys d prm active logDegrees).flatten.length ≤ 4 * sys.circuits.size + 2 := by
  have hlen : (activeIndices active).length ≤ sys.circuits.size :=
    (List.length_filter_le _ _).trans (by rw [List.length_range]; exact hact)
  have htr : ∀ (width : ℕ → ℕ) (n : ℕ),
      (zkTraceShapes (activeIndices active) logDegrees width n).length ≤ sys.circuits.size := by
    intro width n
    rw [zkTraceShapes, List.length_map, List.length_zipIdx]
    exact hlen
  have hfix : (zkFixedShapes sys (activeIndices active) logDegrees).length ≤
      sys.circuits.size := by
    rw [zkFixedShapes]
    exact (List.length_filterMap_le _ _).trans (by rw [List.length_range])
  have hmask : (if usesAccMask (activeIndices active).length then
      [(⟨logDegrees.foldl min (logDegrees.getD 0 0) + 1,
        ((activeIndices active).length - 1) * d, 1⟩ : MatrixShape)] else []).length ≤ 1 := by
    split <;> simp
  have h1 := htr (fun ci => (sys.circuits.getD ci default).mainWidth) 2
  have h2 := htr (fun ci => (sys.circuits.getD ci default).stage2Width) 2
  have h3 := htr (fun ci => (sys.circuits.getD ci default).zkSlices * d) 1
  rw [hidingShape]
  cases sys.preprocessedCommit with
  | none =>
    simp only [List.append_nil, List.flatten_cons, List.flatten_nil, List.length_append,
      List.length_singleton]
    omega
  | some _ =>
    simp only [List.cons_append, List.nil_append, List.flatten_cons, List.flatten_nil,
      List.length_append, List.length_nil, List.length_singleton]
    omega

/-- **The out-of-domain point is off the cosets of a hiding proof.** For a bitmap of the length
of the system and a first domain that exists in the field and is at most twice the largest
supported trace times the blowup, all but a fraction `cosetBoundZk / |K|` of the points `ζ` are
off the cosets: the shape has at most `4 * circuits + 2` matrices, and a matrix on a coset of
`2 ^ h` points excludes the `2 ^ h` points of the coset and the `2 ^ h` points whose successor on
the domain of `2 ^ (h - 1)` points is in the coset. -/
theorem fractionLE_offCosetsZk [Fintype K] {active : Array Bool} {logDegrees : Array ℕ}
    (hact : active.size = sys.circuits.size)
    (hheight : logMaxHeight sys.fri.logBlowup (hidingShape sys M.extData.d prm active logDegrees)
      ≤ sys.maxLogDegree + 1 + sys.fri.logBlowup)
    (htwo : logMaxHeight sys.fri.logBlowup (hidingShape sys M.extData.d prm active logDegrees) ≤
      TwoAdicOps.twoAdicity (F := F)) :
    FractionLE (fun ζ : K => ¬ OffCosetsZk M sys prm active logDegrees ζ)
      (cosetBoundZk sys / Fintype.card K) := by
  have hK : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
  set H := sys.maxLogDegree + 1 + sys.fri.logBlowup
  have hone : ∀ m ∈ (hidingShape sys M.extData.d prm active logDegrees).flatten,
      FractionLE (fun ζ : K => ζ ∈ M.coset (m.logDegree + sys.fri.logBlowup) ∨
          ζ * M.gen (m.logDegree - 1) ∈ M.coset (m.logDegree + sys.fri.logBlowup))
        ((2 * 2 ^ H : ℕ) / Fintype.card K) := by
    intro m hm
    have hle : m.logDegree + sys.fri.logBlowup ≤
        logMaxHeight sys.fri.logBlowup (hidingShape sys M.extData.d prm active logDegrees) :=
      CertiFri.Exec.le_logMaxHeight hm
    have hg : M.gen (m.logDegree - 1) ≠ 0 :=
      (M.generator _ (by omega)).ne_zero (pow_ne_zero _ two_ne_zero)
    have hcard : (M.coset (m.logDegree + sys.fri.logBlowup)).card ≤ 2 ^ H := by
      rw [M.card_coset (hle.trans htwo)]
      exact Nat.pow_le_pow_right (by norm_num) (hle.trans hheight)
    refine ⟨M.coset (m.logDegree + sys.fri.logBlowup) ∪
      (M.coset (m.logDegree + sys.fri.logBlowup)).image (· * (M.gen (m.logDegree - 1))⁻¹), ?_,
      fun ζ hζ => ?_⟩
    · rw [div_mul_cancel₀ _ hK.ne']
      have hunion := Finset.card_union_le (M.coset (m.logDegree + sys.fri.logBlowup))
        ((M.coset (m.logDegree + sys.fri.logBlowup)).image (· * (M.gen (m.logDegree - 1))⁻¹))
      have himage := (Finset.card_image_le (s := M.coset (m.logDegree + sys.fri.logBlowup))
        (f := (· * (M.gen (m.logDegree - 1))⁻¹))).trans hcard
      exact_mod_cast (by omega :
        (M.coset (m.logDegree + sys.fri.logBlowup) ∪
          (M.coset (m.logDegree + sys.fri.logBlowup)).image
            (· * (M.gen (m.logDegree - 1))⁻¹)).card ≤ 2 * 2 ^ H)
    · rcases hζ with h | h
      · exact Finset.mem_union_left _ h
      · exact Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨_, h, mul_inv_cancel_right₀ hg ζ⟩)
  refine ((FractionLE.exists_mem_list _ hone).mono_left fun ζ hζ => ?_).mono_right ?_
  · by_contra hno
    exact hζ fun m hm => ⟨fun h => hno ⟨m, hm, Or.inl h⟩, fun h => hno ⟨m, hm, Or.inr h⟩⟩
  · have hlen := length_flatten_hidingShape_le sys M.extData.d prm logDegrees hact.le
    have hnat : (hidingShape sys M.extData.d prm active logDegrees).flatten.length *
        (2 * 2 ^ H) ≤ cosetBoundZk sys := by
      unfold cosetBoundZk
      calc _ ≤ (4 * sys.circuits.size + 2) * (2 * 2 ^ H) := Nat.mul_le_mul_right _ hlen
        _ = ((4 * sys.circuits.size + 2) * 2) * 2 ^ H := by ring
        _ ≤ 8 * (sys.circuits.size + 1) * 2 ^ H := Nat.mul_le_mul_right _ (by omega)
    rw [← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ hK.le
    exact_mod_cast hnat

end BallZk

/-! ## The Johnson-regime link for a hiding proof -/

private theorem isNone_eq_false_of_ne_none {α : Type} {o : Option α} (h : o ≠ none) :
    o.isNone = false := by
  cases o with
  | none => exact absurd rfl h
  | some _ => rfl

section LinkZk

variable {F EF D K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Field K] [DecidableEq K] (M : StarkModel F EF K) {sys : System F D} {prm : HidingParams}
  {com : Compiled.Committed K D} {active : Array Bool} {logDegrees : Array ℕ}
  {stage1 stage2 quot : D} {ci pos j : ℕ}

private theorem circWordZk_pre_eq {root : D} (hroot : sys.preprocessedCommit = some root)
    (hj : j < (sys.hidingView.circuits.getD ci default).preprocessedWidth) :
    circWordZk M sys prm com active logDegrees stage1 stage2 quot (ci, pos) j =
      M.colWord com root
        (batchDims sys.fri.logBlowup
          ((hidingShape sys M.extData.d prm active logDegrees).getD 3 []))
        (fixedRank sys ci) j (logDegrees.getD pos 0 + 1 + sys.fri.logBlowup) := by
  simp only [circWordZk, hj, ↓reduceIte, hroot]

private theorem circWordZk_main_eq (hj : j < (sys.hidingView.circuits.getD ci default).mainWidth) :
    circWordZk M sys prm com active logDegrees stage1 stage2 quot (ci, pos)
        ((sys.hidingView.circuits.getD ci default).preprocessedWidth + j) =
      M.colWord com stage1
        (batchDims sys.fri.logBlowup
          ((hidingShape sys M.extData.d prm active logDegrees).getD 0 []))
        pos j (logDegrees.getD pos 0 + 1 + sys.fri.logBlowup) := by
  have h1 : ¬ (sys.hidingView.circuits.getD ci default).preprocessedWidth + j <
      (sys.hidingView.circuits.getD ci default).preprocessedWidth := by omega
  have h2 : (sys.hidingView.circuits.getD ci default).preprocessedWidth + j <
      (sys.hidingView.circuits.getD ci default).preprocessedWidth +
        (sys.hidingView.circuits.getD ci default).mainWidth := by omega
  simp only [circWordZk, h1, h2, ↓reduceIte, Nat.add_sub_cancel_left]

private theorem circWordZk_stage2_eq
    (hj : j < (sys.hidingView.circuits.getD ci default).stage2Width) :
    circWordZk M sys prm com active logDegrees stage1 stage2 quot (ci, pos)
        ((sys.hidingView.circuits.getD ci default).preprocessedWidth +
          (sys.hidingView.circuits.getD ci default).mainWidth + j) =
      M.colWord com stage2
        (batchDims sys.fri.logBlowup
          ((hidingShape sys M.extData.d prm active logDegrees).getD 1 []))
        pos j (logDegrees.getD pos 0 + 1 + sys.fri.logBlowup) := by
  set c := sys.hidingView.circuits.getD ci default
  have h1 : ¬ c.preprocessedWidth + c.mainWidth + j < c.preprocessedWidth := by omega
  have h2 : ¬ c.preprocessedWidth + c.mainWidth + j < c.preprocessedWidth + c.mainWidth := by
    omega
  have h3 : c.preprocessedWidth + c.mainWidth + j < w12 c := by unfold w12; omega
  have h : c.preprocessedWidth + c.mainWidth + j - c.preprocessedWidth - c.mainWidth = j := by
    omega
  simp only [circWordZk, c, h1, h2, h3, ↓reduceIte, h]

private theorem circWordZk_quot_eq :
    circWordZk M sys prm com active logDegrees stage1 stage2 quot (ci, pos)
        (w12 (sys.hidingView.circuits.getD ci default) + j) =
      M.colWord com quot
        (batchDims sys.fri.logBlowup
          ((hidingShape sys M.extData.d prm active logDegrees).getD 2 []))
        pos j (logDegrees.getD pos 0 + 1 + sys.fri.logBlowup) := by
  set c := sys.hidingView.circuits.getD ci default
  have h1 : ¬ w12 c + j < c.preprocessedWidth := by unfold w12; omega
  have h2 : ¬ w12 c + j < c.preprocessedWidth + c.mainWidth := by unfold w12; omega
  have h3 : ¬ w12 c + j < w12 c := by omega
  simp only [circWordZk, c, h1, h2, h3, ↓reduceIte, Nat.add_sub_cancel_left]

variable {M}

set_option maxHeartbeats 400000 in
/-- **The Johnson-regime link for a hiding proof with one active circuit.** Let a proof pass
`shapeOkZk` and the constraint check of the circuits of the hiding check (`constraintsOk` of
`System.hidingView`, which is `constraintsOkZk` for one active circuit), with `ζ` usable, the
first domain existing in the field, no column shorter than the final height, `ζ` off the cosets
of the proof and `2 ^ (-lb) < θ ≤ 1`. If some active circuit fails the check at `ζ` for every
tuple of its Johnson ball (`ZetaFailJZk`), the hiding opening claims fail.

As for the ordinary shape: the claims at each height share one agreement set, on which every
column decodes to one polynomial of degree at most `2 ^ (k + 1)`; the decoded columns of the
failing circuit form a tuple of its ball whose values at `ζ` and at its successor on the trace
domain of `2 ^ k` points are the opened values, which pass the executable check. -/
theorem claimsFail_of_zetaFailJZk [Inhabited D] {InputProof CommitProof : Type}
    (hfixed : sys.FixedOk) (proof : Proof F EF D InputProof CommitProof)
    (hshape : shapeOkZk prm sys proof = true) (β γ acc0 α ζ : EF)
    (hcheck : constraintsOk sys.hidingView proof β γ acc0 α ζ = true)
    (hzeta : zetaOk proof ζ = true) {θ : ℝ}
    (htwo : logMaxHeight sys.fri.logBlowup
      (hidingShape sys M.extData.d prm proof.active proof.logDegrees) ≤
        TwoAdicOps.twoAdicity (F := F))
    (hfinal : ∀ m ∈ (hidingShape sys M.extData.d prm proof.active proof.logDegrees).flatten,
      sys.fri.logFinalHeight ≤ m.logDegree + sys.fri.logBlowup)
    (hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ) (hθ1 : θ ≤ 1)
    (hoff : OffCosetsZk M sys prm proof.active proof.logDegrees (M.ext.toModel ζ))
    (hfail : ZetaFailJZk M sys prm θ com proof.active proof.logDegrees proof.stage1Commit
      proof.stage2Commit proof.quotientCommit (M.ext.toModel β) (M.ext.toModel γ)
      (M.ext.toModel acc0) (proof.intermediateAccumulators.map M.ext.toModel) (M.ext.toModel α)
      (M.ext.toModel ζ)) :
    PcsRbr.ClaimsFail
      (modelParams M.toFieldModel sys.fri
        (hidingShape sys M.extData.d prm proof.active proof.logDegrees)
        (M.wellFormed sys.fri _ htwo)).ldt
      (modelParams M.toFieldModel sys.fri
        (hidingShape sys M.extData.d prm proof.active proof.logDegrees)
        (M.wellFormed sys.fri _ htwo)).shift θ
      ((modelParams M.toFieldModel sys.fri
        (hidingShape sys M.extData.d prm proof.active proof.logDegrees)
        (M.wellFormed sys.fri _ htwo)).claims
        (view M.toFieldModel sys.fri
          (hidingShape sys M.extData.d prm proof.active proof.logDegrees)
          (firstMessage ((openingClaimsZk sys proof ζ).map (·.commitment))
            (claimPoints (openingClaimsZk sys proof ζ))
            (claimValues (openingClaimsZk sys proof ζ))))
        com) := by
  by_contra hnf
  set shape := hidingShape sys M.extData.d prm proof.active proof.logDegrees with hshape_def
  set lb := sys.fri.logBlowup
  have hsh : claimShape (openingClaimsZk sys proof ζ) = shape := by
    rw [claimShape_openingClaimsZk prm sys proof hshape ζ, ← M.degree_eq]
  have huni := widthsUniform_openingClaimsZk proof hshape ζ
  -- No opening point lies in the coset of a column it is claimed for.
  have hpoint : ∀ r ∈ claimRefs lb shape,
      M.ext.toModel ((claimPoints (openingClaimsZk sys proof ζ)).getD r.pointIdx 0) ∉
        M.coset r.logHeight := by
    intro r hr
    rw [← hsh] at hr
    obtain ⟨c, hc, m, hm, po, hpo, hh, hpt⟩ :=
      exists_point_of_mem_claimRefs lb (openingClaimsZk sys proof ζ) hr 0
    have hmem : (⟨m.logDegree, claimedWidth m, m.points.size⟩ : MatrixShape) ∈ shape.flatten := by
      rw [← hsh]
      exact List.mem_flatten.mpr ⟨_, List.mem_map_of_mem (Array.mem_toList_iff.mpr hc),
        List.mem_map_of_mem (Array.mem_toList_iff.mpr hm)⟩
    have hm' := hoff _ hmem
    rw [hpt, hh]
    rcases point_of_mem_openingClaimsZk proof ζ hc hm hpo with h | h
    · rw [h]
      exact hm'.1
    · rw [h, nextPoint, M.ext.map_mul, M.embed]
      exact hm'.2
  -- One agreement set per height explains every claim, through one decoder per height.
  have hsz : (claimPoints (openingClaimsZk sys proof ζ)).size =
      (pointRefs lb shape).length := by
    rw [← hsh]; exact size_claimPointsZk _ _
  have hdec := exists_decoder_of_not_claimsFail (M := M) (com := com) sys.fri _ htwo hθρ _ _ _
    hsz hfinal hpoint hnf
  rcases hdec with ⟨Bsel, hdec⟩
  rcases hdec with ⟨Pf, hdec⟩
  have hPf := hdec.1
  have hagree := hdec.2
  clear hdec
  have heval : ∀ r ∈ claimRefs lb (claimShape (openingClaimsZk sys proof ζ)),
      (Pf (((openingClaimsZk sys proof ζ).map (·.commitment)).getD r.batch default)
          (batchDims lb ((claimShape (openingClaimsZk sys proof ζ)).getD r.batch []))
          r.matrix r.col r.logHeight).eval
          (M.ext.toModel ((claimPoints (openingClaimsZk sys proof ζ)).getD r.pointIdx 0)) =
        M.ext.toModel ((claimValues (openingClaimsZk sys proof ζ)).getD r.valueIdx 0) := by
    rw [hsh]
    exact fun r hr => (hagree r hr).2.2.2
  -- The circuit that fails for every tuple of its Johnson ball.
  obtain ⟨⟨ci, pos⟩, hp, hall⟩ := hfail
  obtain ⟨hci, hnoCommit⟩ := shapeOkZk_active hshape hp
  obtain ⟨-, -, -, -, hrows1, hrows2, hrowsQ, hrowsPre⟩ := active_of_shapeOkZk hshape hp
  obtain ⟨⟨ms0, hb0, hm0⟩, ⟨ms1, hb1, hm1⟩, ms2, hb2, hm2⟩ := openingClaimsZk_traces (sys := sys)
    proof ζ hp
  have hpos : pos < (activeIndices proof.active).length := pos_lt_of_mem_zipIdx hp
  set k := proof.logDegrees.getD pos 0
  set c := sys.hidingView.circuits.getD ci default with hc_def
  have hch : c = (sys.circuits.getD ci default).hidingView := getD_circuits_hidingView hci
  have hrows1' : rowsOk (proof.stage1Opened.getD pos #[]) 2 c.mainWidth = true := by
    rw [hch]; exact hrows1
  have hrows2' : rowsOk (proof.stage2Opened.getD pos #[]) 2 c.stage2Width = true := by
    rw [hch]; exact hrows2
  have hrowsPre' : (sys.preprocessedIndices.getD ci none).isNone = false →
      rowsOk (preprocessedRows sys proof ci) 2 c.preprocessedWidth = true := by
    rw [hch]; exact hrowsPre
  have hrowsQ' : rowsOk (proof.quotientOpened.getD pos #[]) 1
      (c.quotientDegree * M.extData.d) = true := by
    rw [hch, Circuit.quotientDegree_hidingView, M.degree_eq]; exact hrowsQ
  have hfixed' : (sys.preprocessedIndices.getD ci none) = none → c.preprocessedWidth = 0 := by
    intro hn
    rw [hch]
    exact hfixed ci (by rw [hn]; rfl)
  have hktwo : k + 1 + lb ≤ TwoAdicOps.twoAdicity (F := F) :=
    (height_le_logMaxHeight_of_memZk (d := M.extData.d) hp).trans htwo
  have hprim := M.generator k (by omega)
  have hnext : M.ext.toModel (nextPoint (F := F) k ζ) = M.ext.toModel ζ * M.gen k := by
    rw [nextPoint, M.ext.map_mul, M.embed]
    rfl
  obtain ⟨w₀, hw₀⟩ : ∃ w₀ : Fin (w12 c + qwOf M c) → K[X], ∀ i, w₀ i =
      decodeOnSet (Bsel (logMaxHeight lb shape - (k + 1 + lb))) (2 ^ (k + 1))
        (circWordZk M sys prm com proof.active proof.logDegrees proof.stage1Commit
          proof.stage2Commit proof.quotientCommit (ci, pos) i) :=
    ⟨fun i => decodeOnSet (Bsel (logMaxHeight lb shape - (k + 1 + lb))) (2 ^ (k + 1))
        (circWordZk M sys prm com proof.active proof.logDegrees proof.stage1Commit
          proof.stage2Commit proof.quotientCommit (ci, pos) i), fun _ => rfl⟩
  have hPfk : ∀ root dims mi col, Pf root dims mi col (k + 1 + lb) =
      decodeOnSet (Bsel (logMaxHeight lb shape - (k + 1 + lb))) (2 ^ (k + 1))
        (M.colWord com root dims mi col (k + 1 + lb)) := by
    intro root dims mi col
    rw [hPf, Nat.add_sub_cancel]
  -- Every column of the circuit is named by a claim at the height of the circuit.
  have hcolClaim : ∀ i : Fin (w12 c + qwOf M c),
      ∃ r ∈ claimRefs lb shape, r.logHeight = k + 1 + lb ∧
      circWordZk M sys prm com proof.active proof.logDegrees proof.stage1Commit proof.stage2Commit
          proof.quotientCommit (ci, pos) i =
        M.colWord com (((openingClaimsZk sys proof ζ).map (·.commitment)).getD r.batch default)
          (batchDims lb (shape.getD r.batch [])) r.matrix r.col r.logHeight := by
    intro ⟨i, hi⟩
    by_cases h1 : i < c.preprocessedWidth
    · have hsome : sys.preprocessedIndices.getD ci none ≠ none := by
        intro hn
        have := hfixed' hn
        omega
      obtain ⟨root, hroot⟩ : ∃ root, sys.preprocessedCommit = some root := by
        cases hpc : sys.preprocessedCommit with
        | none => exact absurd (hnoCommit hpc) hsome
        | some root => exact ⟨root, rfl⟩
      obtain ⟨ms3, hb3, hm3⟩ := openingClaimsZk_fixed proof ζ hroot hp hci hsome
      obtain ⟨r, hr, hrb, hrm, hrc, hrh, hcom⟩ := exists_claimRef_col lb huni hb3
        hm3 (p := 0) (x := ζ) rfl (hrowsPre' (isNone_eq_false_of_ne_none hsome)) h1
      rw [hsh] at hr
      refine ⟨r, hr, hrh, ?_⟩
      show circWordZk M sys prm com proof.active proof.logDegrees proof.stage1Commit
        proof.stage2Commit proof.quotientCommit (ci, pos) i = _
      rw [circWordZk_pre_eq M hroot h1, hcom, hrb, hrm, hrc, hrh]
    by_cases h2 : i < c.preprocessedWidth + c.mainWidth
    · obtain ⟨r, hr, hrb, hrm, hrc, hrh, hcom⟩ := exists_claimRef_col lb huni hb0
        hm0 (p := 0) (x := ζ) (j := i - c.preprocessedWidth) rfl hrows1' (by omega)
      rw [hsh] at hr
      refine ⟨r, hr, hrh, ?_⟩
      have hi' : i = c.preprocessedWidth + (i - c.preprocessedWidth) := by omega
      show circWordZk M sys prm com proof.active proof.logDegrees proof.stage1Commit
        proof.stage2Commit proof.quotientCommit (ci, pos) i = _
      rw [hi', circWordZk_main_eq M (show i - c.preprocessedWidth < c.mainWidth by omega), hcom,
        hrb, hrm, hrc, hrh]
    by_cases h3 : i < w12 c
    · have h3' : i < c.preprocessedWidth + c.mainWidth + c.stage2Width := h3
      obtain ⟨r, hr, hrb, hrm, hrc, hrh, hcom⟩ := exists_claimRef_col lb huni hb1
        hm1 (p := 0) (x := ζ) (j := i - c.preprocessedWidth - c.mainWidth) rfl hrows2'
        (by omega)
      rw [hsh] at hr
      refine ⟨r, hr, hrh, ?_⟩
      have hi' : i = c.preprocessedWidth + c.mainWidth +
          (i - c.preprocessedWidth - c.mainWidth) := by omega
      show circWordZk M sys prm com proof.active proof.logDegrees proof.stage1Commit
        proof.stage2Commit proof.quotientCommit (ci, pos) i = _
      rw [hi', circWordZk_stage2_eq M
        (show i - c.preprocessedWidth - c.mainWidth < c.stage2Width by omega), hcom, hrb, hrm, hrc,
        hrh]
    · obtain ⟨r, hr, hrb, hrm, hrc, hrh, hcom⟩ := exists_claimRef_col lb huni hb2
        hm2 (p := 0) (x := ζ) (j := i - w12 c) rfl hrowsQ'
        (by have : i < w12 c + qwOf M c := hi; unfold qwOf at this; omega)
      rw [hsh] at hr
      refine ⟨r, hr, hrh, ?_⟩
      have hi' : i = w12 c + (i - w12 c) := by omega
      show circWordZk M sys prm com proof.active proof.logDegrees proof.stage1Commit
        proof.stage2Commit proof.quotientCommit (ci, pos) i = _
      rw [hi', circWordZk_quot_eq M, hcom, hrb, hrm, hrc, hrh]
  -- The decoded tuple lies in the Johnson ball of the circuit.
  have hball : InBallZk M sys prm com proof.active proof.logDegrees proof.stage1Commit
      proof.stage2Commit proof.quotientCommit θ (ci, pos) w₀ := by
    refine ⟨fun i => by rw [hw₀]; exact degree_decodeOnSet_lt _ _ _, ?_⟩
    by_cases hex : Nonempty (Fin (w12 c + qwOf M c))
    · obtain ⟨i₀⟩ := hex
      obtain ⟨r₀, hr₀, hrh₀, -⟩ := hcolClaim i₀
      obtain ⟨hBD, hB, -, -⟩ := hagree r₀ hr₀
      rw [hrh₀] at hBD hB
      refine ⟨_, hBD, hB, fun x hx i => ?_⟩
      obtain ⟨r, hr, hrh, hword⟩ := hcolClaim i
      obtain ⟨-, -, hag, -⟩ := hagree r hr
      have hx' : x ∈ Bsel (logMaxHeight lb shape - r.logHeight) := by
        rw [hrh]; exact hx
      have hPfr : Pf (((openingClaimsZk sys proof ζ).map (·.commitment)).getD r.batch default)
          (batchDims lb (shape.getD r.batch [])) r.matrix r.col r.logHeight = w₀ i := by
        rw [hw₀, hword, hPf, hrh, Nat.add_sub_cancel]
      rw [← hPfr, congrFun hword x]
      exact hag x hx'
    · refine ⟨M.coset (k + 1 + lb), subset_rfl, ?_, fun x _ i => absurd ⟨i⟩ hex⟩
      have h0 : (0 : ℝ) ≤ (M.coset (k + 1 + lb)).card := Nat.cast_nonneg _
      exact mul_le_of_le_one_left h0 hθ1
  -- The decoded columns explain the opened rows.
  have hmain : ∀ (p : ℕ) (x : EF), [ζ, nextPoint (F := F) k ζ][p]? = some x →
      ((proof.stage1Opened.getD pos #[]).map fun row => row.map M.ext.toModel).getD p #[] =
        Array.ofFn (n := c.mainWidth) fun j =>
          ((colsOfTuple c (qwOf M c) w₀).main j.val).eval (M.ext.toModel x) := by
    intro p x hx
    rw [opened_rowWith M lb Pf huni heval hb0 hm0 hx hrows1', hsh]
    refine Array.ext (by simp) fun j h₁ _ => ?_
    have hj : j < c.mainWidth := by simpa using h₁
    rw [Array.getElem_ofFn, Array.getElem_ofFn,
      colsOfTuple_main _ _ _ hj (by unfold w12; omega), hw₀, hPfk]
    dsimp only
    rw [circWordZk_main_eq M hj]
  have hs2 : ∀ (p : ℕ) (x : EF), [ζ, nextPoint (F := F) k ζ][p]? = some x →
      ((proof.stage2Opened.getD pos #[]).map fun row => row.map M.ext.toModel).getD p #[] =
        Array.ofFn (n := c.stage2Width) fun j =>
          ((colsOfTuple c (qwOf M c) w₀).stage2 j.val).eval (M.ext.toModel x) := by
    intro p x hx
    rw [opened_rowWith M lb Pf huni heval hb1 hm1 hx hrows2', hsh]
    refine Array.ext (by simp) fun j h₁ _ => ?_
    have hj : j < c.stage2Width := by simpa using h₁
    rw [Array.getElem_ofFn, Array.getElem_ofFn,
      colsOfTuple_stage2 _ _ _ hj (by unfold w12; omega), hw₀, hPfk]
    dsimp only
    rw [circWordZk_stage2_eq M hj]
  have hpre : ∀ (p : ℕ) (x : EF), [ζ, nextPoint (F := F) k ζ][p]? = some x →
      ((preprocessedRows sys proof ci).map fun row => row.map M.ext.toModel).getD p #[] =
        Array.ofFn (n := c.preprocessedWidth) fun j =>
          ((colsOfTuple c (qwOf M c) w₀).pre j.val).eval (M.ext.toModel x) := by
    intro p x hx
    by_cases hnone : sys.preprocessedIndices.getD ci none = none
    · have hw : c.preprocessedWidth = 0 := hfixed' hnone
      have hrows : preprocessedRows sys proof ci = #[] := by rw [preprocessedRows, hnone]
      rw [hrows, getD_map_mapZk, Array.getD_eq_getD_getElem?, Array.getElem?_empty,
        Option.getD_none, Array.map_empty]
      exact Array.ext (by rw [Array.size_ofFn, hw]; rfl) fun i h₁ _ => absurd h₁ (Nat.not_lt_zero i)
    · rcases hroot : sys.preprocessedCommit with _ | root
      · exact absurd (hnoCommit hroot) hnone
      · obtain ⟨ms3, hb3, hm3⟩ := openingClaimsZk_fixed proof ζ hroot hp hci hnone
        rw [opened_rowWith M lb Pf huni heval hb3 hm3 hx
          (hrowsPre' (isNone_eq_false_of_ne_none hnone)), hsh]
        refine Array.ext (by simp) fun j h₁ _ => ?_
        have hj : j < c.preprocessedWidth := by simpa using h₁
        rw [Array.getElem_ofFn, Array.getElem_ofFn,
          colsOfTuple_pre _ _ _ hj (by unfold w12; omega), hw₀, hPfk]
        dsimp only
        rw [circWordZk_pre_eq M hroot hj]
  have hquot : ∀ i < c.quotientDegree * M.extData.d,
      (((proof.quotientOpened.getD pos #[]).getD 0 #[]).map M.ext.toModel).getD i 0 =
        ((colsOfTuple c (qwOf M c) w₀).quotient i).eval (M.ext.toModel ζ) := by
    intro i hi
    have h := opened_rowWith M lb Pf huni heval hb2 hm2 (p := 0) (x := ζ)
      (w := c.quotientDegree * M.extData.d) rfl hrowsQ'
    rw [getD_map_mapZk] at h
    rw [h, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_left hi, Option.getD_some,
      hsh, colsOfTuple_quotient _ _ _ (show i < qwOf M c from hi)
        (by have : i < qwOf M c := hi; omega), hw₀, hPfk]
    dsimp only
    rw [circWordZk_quot_eq M]
  -- The executable check is the check on the decoded tuple.
  have hcirc := (circuitOk_iff M _ _ _ _ _ _ _ _ _ _ _ _).mp
    (List.all_eq_true.mp hcheck (ci, pos) hp)
  have key := (circuitCheck_iff_eval M.base.toModel M.extData c
    hprim.pow_eq_one (hprim.ne_zero (pow_ne_zero _ two_ne_zero)) _ _ _ _ _
    ((zetaOk_model M proof ζ hzeta).2 pos hpos)
    (colsOfTuple c (qwOf M c) w₀)
    (hpre 0 ζ rfl) (by have h := hpre 1 _ rfl; rwa [hnext] at h) (hmain 0 ζ rfl)
    (by have h := hmain 1 _ rfl; rwa [hnext] at h) (hs2 0 ζ rfl)
    (by have h := hs2 1 _ rfl; rwa [hnext] at h) hquot).mp hcirc
  have hpub : shardPublics M (M.ext.toModel β) (M.ext.toModel γ) (M.ext.toModel acc0)
      (proof.intermediateAccumulators.map M.ext.toModel) pos =
      M.extData.publics (M.ext.toModel β) (M.ext.toModel γ)
        (M.ext.toModel (if pos = 0 then acc0 else proof.intermediateAccumulators.getD (pos - 1) 0))
        (M.ext.toModel (proof.intermediateAccumulators.getD pos 0)) := by
    rw [shardPublics, accIn, accOut, toModel_getD_array_map, toModel_getD_array_map,
      apply_ite M.ext.toModel]
  have hz := hall w₀ hball
  unfold CircZFail at hz
  dsimp only at hz
  rw [hpub] at hz
  exact hz key

end LinkZk

end CertiFri.Exec.Stark

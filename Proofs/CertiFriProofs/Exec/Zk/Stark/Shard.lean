import CertiFriProofs.Exec.Zk.Stark.Arith

/-!
# One `v6-zk` proof: its columns, its constraints, and the two bounds

The `v6-zk` counterpart of the shard section of `Exec/Stark/Shard.lean`. A
committed column of a `v6-zk` proof is committed on a doubled domain: under 2x
odd-coset blinding it is a polynomial of degree below twice its trace height,
`T(X) = T₀(X) + Z_H(X) b(X)`, which agrees with the trace on the trace domain
`H` of `2 ^ k` points. The constraints are checked on `H` (selectors, vanishing
polynomial and successor of `H`), the quotient is reassembled from
`2 * quotientDegreeZk` blinded chunks.

## Contents

* `shardColsZk`: the columns of an active circuit, decoded on the doubled
  domain: polynomials of degree at most `2 ^ (k + 1)` (`degLE_shardColsZk`).
* `rowValsZk`, `ConstraintFailZk`, `AlphaFailZk`, `ZetaFailZk`: as in `v6`, on
  these columns, on the rows of the trace domain; the check at `ζ` is that of
  the lifted circuit (`Circuit.zkLift`).
* `zetaBoundZk`, `OffCosetsZk`, `cosetBoundZk`: the numbers in the error terms
  and the event that `ζ` and its successor avoid the doubled cosets.
* `fractionLE_alphaFailZk`, `fractionLE_zetaFailZk`, `fractionLE_offCosetsZk`:
  the three round bounds. The first is unchanged; the second has the degree of
  the composition of degree-`2 ^ (k + 1)` columns
  (`(zkLift c).zetaDegree (2 ^ k) (2 ^ (k + 1))`); the third counts one more
  matrix per proof (the randomizer) on cosets twice as large.

Nothing here assumes one active circuit; `Exec/Zk/Stark/Link.lean` does.
-/

namespace CertiFri.Exec.Stark

open CertiFri.Stark CertiFri.Stark.Model CertiFri.Fri CertiFri.Oracle Polynomial

/-! ## Lists -/

private theorem le_foldr_max {l : List ℕ} {a : ℕ} (h : a ∈ l) : a ≤ l.foldr max 0 := by
  induction l with
  | nil => cases h
  | cons b l ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_max_left _ _
    · exact (ih h).trans (Nat.le_max_right _ _)

private theorem getD_mem_circuits {F D : Type} {sys : System F D} {active : Array Bool}
    (hact : active.size ≤ sys.circuits.size) {p : ℕ × ℕ}
    (hp : p ∈ (activeIndices active).zipIdx) :
    sys.circuits.getD p.1 default ∈ sys.circuits.toList := by
  have hmem : p.1 ∈ activeIndices active :=
    List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hp)
  simp only [activeIndices, List.mem_filter, List.mem_range] at hmem
  have hlt : p.1 < sys.circuits.size := lt_of_lt_of_le hmem.1 hact
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hlt, Option.getD_some]
  exact Array.getElem_mem_toList hlt

/-- The shape of a `v6-zk` proof has at most four matrices per circuit, and the
randomizer. -/
theorem length_flatten_starkShapeZk_le {F D : Type} (sys : System F D) (d rw : ℕ)
    {active : Array Bool} (logDegrees : Array ℕ) (hact : active.size ≤ sys.circuits.size) :
    (starkShapeZk sys d rw active logDegrees).flatten.length ≤ 4 * sys.circuits.size + 1 := by
  have hlen : (activeIndices active).length ≤ sys.circuits.size :=
    (List.length_filter_le _ _).trans (by rw [List.length_range]; exact hact)
  have htr : ∀ (width : ℕ → ℕ) (n : ℕ),
      (traceShapes (activeIndices active) logDegrees width n).length ≤ sys.circuits.size := by
    intro width n
    rw [traceShapes, List.length_map, List.length_zipIdx]
    exact hlen
  have hfix : (fixedShapes sys (activeIndices active) logDegrees).length ≤
      sys.circuits.size := by
    rw [fixedShapes]
    exact (List.length_filterMap_le _ _).trans (by rw [List.length_range])
  have h1 := htr (fun ci => (sys.circuits.getD ci default).mainWidth) 2
  have h2 := htr (fun ci => (sys.circuits.getD ci default).stage2Width) 2
  have h3 := htr (fun ci => 2 * (sys.circuits.getD ci default).quotientDegreeZk * d) 1
  rw [starkShapeZk]
  cases sys.preprocessedCommit with
  | none =>
    simp only [List.append_nil, List.flatten_cons, List.flatten_nil, List.length_append,
      List.length_map, List.length_cons, List.length_nil]
    omega
  | some _ =>
    simp only [List.cons_append, List.nil_append, List.flatten_cons, List.flatten_nil,
      List.length_append, List.length_map, List.length_cons, List.length_nil]
    omega

/-! ## The columns and the constraints of one proof -/

section Shard

variable {F EF D K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Field K] [DecidableEq K] (M : StarkModel F EF K) (sys : System F D) (θ : ℝ) (rw : ℕ)
  (com : Compiled.Committed K D)

/-- The columns of the active circuit `ci`, at position `pos`, of a `v6-zk`
proof: the polynomials its columns decode to on the doubled domain, under the
commitments to the main traces, the lookup traces, the quotients and the fixed
traces. `rw` is the width of the randomizer, which is committed with the
quotients. -/
noncomputable def shardColsZk (active : Array Bool) (logDegrees : Array ℕ)
    (stage1 stage2 quot : D) (pos ci : ℕ) : Columns K where
  main := fun j => M.colPoly sys.fri.logBlowup θ com stage1
    (batchDims sys.fri.logBlowup ((starkShapeZk sys M.extData.d rw active logDegrees).getD 0 []))
    pos j (logDegrees.getD pos 0 + 1 + sys.fri.logBlowup)
  stage2 := fun j => M.colPoly sys.fri.logBlowup θ com stage2
    (batchDims sys.fri.logBlowup ((starkShapeZk sys M.extData.d rw active logDegrees).getD 1 []))
    pos j (logDegrees.getD pos 0 + 1 + sys.fri.logBlowup)
  quotient := fun j => M.colPoly sys.fri.logBlowup θ com quot
    (batchDims sys.fri.logBlowup ((starkShapeZk sys M.extData.d rw active logDegrees).getD 2 []))
    pos j (logDegrees.getD pos 0 + 1 + sys.fri.logBlowup)
  pre := fun j =>
    match sys.preprocessedCommit with
    | some root => M.colPoly sys.fri.logBlowup θ com root
        (batchDims sys.fri.logBlowup
          ((starkShapeZk sys M.extData.d rw active logDegrees).getD 3 []))
        (fixedRank sys ci) j (logDegrees.getD pos 0 + 1 + sys.fri.logBlowup)
    | none => 0

/-- The constraint values of the active circuit `ci`, at position `pos`, at the
point `x`, on the `v6-zk` columns: the trace domain is that of `2 ^ k` rows. -/
noncomputable def rowValsZk (active : Array Bool) (logDegrees : Array ℕ)
    (stage1 stage2 quot : D) (β γ acc0 : K) (accs : Array K) (pos ci : ℕ) (x : K) : Array K :=
  constraintVals M.base.toModel M.extData.d M.extData.table (sys.circuits.getD ci default)
    (pointRow (sys.circuits.getD ci default) (2 ^ logDegrees.getD pos 0)
      (M.gen (logDegrees.getD pos 0))
      (shardColsZk M sys θ rw com active logDegrees stage1 stage2 quot pos ci)
      (shardPublics M β γ acc0 accs pos) x)
    (deltaScaled M.extData.d (2 ^ logDegrees.getD pos 0) (M.gen (logDegrees.getD pos 0))
      (shardPublics M β γ acc0 accs pos))

/-- Some constraint value of some active circuit is not zero on some row of
its trace domain, for the `v6-zk` columns. -/
def ConstraintFailZk (active : Array Bool) (logDegrees : Array ℕ) (stage1 stage2 quot : D)
    (β γ acc0 : K) (accs : Array K) : Prop :=
  ∃ p ∈ (activeIndices active).zipIdx, ∃ r < 2 ^ logDegrees.getD p.2 0, ∃ idx,
    (rowValsZk M sys θ rw com active logDegrees stage1 stage2 quot β γ acc0 accs p.2 p.1
      (M.gen (logDegrees.getD p.2 0) ^ r)).getD idx 0 ≠ 0

/-- The constraints of some active circuit, folded with `α`, are not zero on
some row of its trace domain, for the `v6-zk` columns. -/
def AlphaFailZk (active : Array Bool) (logDegrees : Array ℕ) (stage1 stage2 quot : D)
    (β γ acc0 : K) (accs : Array K) (α : K) : Prop :=
  ∃ p ∈ (activeIndices active).zipIdx, ∃ r < 2 ^ logDegrees.getD p.2 0,
    foldAlpha α (rowValsZk M sys θ rw com active logDegrees stage1 stage2 quot β γ acc0 accs p.2
      p.1 (M.gen (logDegrees.getD p.2 0) ^ r)) ≠ 0

/-- For some active circuit, the folded constraints at `ζ` are not the
vanishing polynomial of the trace domain times the quotient reassembled from
its `2 * quotientDegreeZk` blinded chunks at `ζ`, for the `v6-zk` columns. -/
def ZetaFailZk (active : Array Bool) (logDegrees : Array ℕ) (stage1 stage2 quot : D)
    (β γ acc0 : K) (accs : Array K) (α ζ : K) : Prop :=
  ∃ p ∈ (activeIndices active).zipIdx,
    (compPoly M.base.toModel M.extData.d M.extData.table (sys.circuits.getD p.1 default).zkLift
        (2 ^ logDegrees.getD p.2 0) (M.gen (logDegrees.getD p.2 0))
        (shardColsZk M sys θ rw com active logDegrees stage1 stage2 quot p.2 p.1)
        (shardPublics M β γ acc0 accs p.2)
        (deltaScaled M.extData.d (2 ^ logDegrees.getD p.2 0) (M.gen (logDegrees.getD p.2 0))
          (shardPublics M β γ acc0 accs p.2)) α).eval ζ ≠
      (ζ ^ 2 ^ logDegrees.getD p.2 0 - 1) *
        (quotientPoly M.extData.basis M.extData.d (2 ^ logDegrees.getD p.2 0)
          (sys.circuits.getD p.1 default).zkLift.quotientDegree
          (shardColsZk M sys θ rw com active logDegrees stage1 stage2 quot p.2 p.1)).eval ζ

/-- The largest degree of the polynomial the `v6-zk` check at `ζ` is about,
over the circuits of the system and the trace heights up to `2 ^ kmax`: columns
of degree `2 ^ (k + 1)` on a trace domain of `2 ^ k` points, and
`2 * quotientDegreeZk` chunks. -/
def zetaBoundZk (sys : System F D) (kmax : ℕ) : ℕ :=
  (sys.circuits.toList.map fun c =>
    ((List.range (kmax + 1)).map fun k => c.zkLift.zetaDegree (2 ^ k) (2 ^ (k + 1))).foldr max
      0).foldr max 0

/-- The point `ζ` is off the cosets of a `v6-zk` proof: for every committed
matrix, on its doubled coset, neither `ζ` nor its successor on the trace domain
(of log-size one less than the matrix's log-degree) is a point of the coset. -/
def OffCosetsZk (active : Array Bool) (logDegrees : Array ℕ) (ζ : K) : Prop :=
  ∀ m ∈ (starkShapeZk sys M.extData.d rw active logDegrees).flatten,
    ζ ∉ M.coset (m.logDegree + sys.fri.logBlowup) ∧
      ζ * M.gen (m.logDegree - 1) ∉ M.coset (m.logDegree + sys.fri.logBlowup)

/-- A bound on the number of points `ζ` that are not off the cosets of a
`v6-zk` proof with traces of at most `2 ^ kmax` rows. -/
def cosetBoundZk (sys : System F D) (kmax : ℕ) : ℕ :=
  2 * (4 * sys.circuits.size + 1) * 2 ^ (kmax + 1 + sys.fri.logBlowup)

/-- The `v6-zk` columns of an active circuit have degree at most twice the
height of its trace. -/
theorem degLE_shardColsZk (active : Array Bool) (logDegrees : Array ℕ)
    (stage1 stage2 quot : D) (pos ci : ℕ) :
    (shardColsZk M sys θ rw com active logDegrees stage1 stage2 quot pos ci).DegLE
      (2 ^ (logDegrees.getD pos 0 + 1)) := by
  have hcol : ∀ root dims mi col,
      (M.colPoly sys.fri.logBlowup θ com root dims mi col
        (logDegrees.getD pos 0 + 1 + sys.fri.logBlowup)).natDegree ≤
          2 ^ (logDegrees.getD pos 0 + 1) := by
    intro root dims mi col
    have h := M.natDegree_colPoly_le sys.fri.logBlowup θ com root dims mi col
      (logDegrees.getD pos 0 + 1 + sys.fri.logBlowup)
    rwa [Nat.add_sub_cancel] at h
  refine ⟨fun j => ?_, fun j => hcol _ _ _ _, fun j => hcol _ _ _ _, fun j => hcol _ _ _ _⟩
  rw [shardColsZk]
  split
  · exact hcol _ _ _ _
  · rw [natDegree_zero]
    exact Nat.zero_le _

variable {M sys θ rw com}

/-- **The constraint challenge.** If some constraint fails on some row, then
for all but a fraction `(constraintBound - 1) / |K|` of the challenges `α` the
folded constraints of some circuit are not zero on some row. -/
theorem fractionLE_alphaFailZk [Fintype K] {active : Array Bool} {logDegrees : Array ℕ}
    {stage1 stage2 quot : D} {β γ acc0 : K} {accs : Array K}
    (hact : active.size ≤ sys.circuits.size)
    (h : ConstraintFailZk M sys θ rw com active logDegrees stage1 stage2 quot β γ acc0 accs) :
    FractionLE
      (fun α : K =>
        ¬ AlphaFailZk M sys θ rw com active logDegrees stage1 stage2 quot β γ acc0 accs α)
      ((constraintBound sys M.extData.d - 1 : ℕ) / Fintype.card K) := by
  obtain ⟨p, hp, r, hr, idx, hne⟩ := h
  refine ((fractionLE_foldAlpha _ ⟨idx, hne⟩).mono_left fun α hα => ?_).mono_right ?_
  · by_contra hfold
    exact hα ⟨p, hp, r, hr, hfold⟩
  · refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le_sub_right ?_ 1))
      (Nat.cast_nonneg _)
    rw [rowValsZk, size_constraintVals]
    exact le_foldr_max (List.mem_map_of_mem
      (f := fun c : Circuit F =>
        c.graph.zeros.size + lookupGroups c.graph.lookups.size c.lookupGroupSize * M.extData.d)
      (getD_mem_circuits hact hp))

/-- **The out-of-domain point.** If the folded constraints of some circuit are
not zero on some row, then for all but a fraction `zetaBoundZk / |K|` of the
points `ζ` the `v6-zk` check at `ζ` fails for some circuit. -/
theorem fractionLE_zetaFailZk [Fintype K] {active : Array Bool} {logDegrees : Array ℕ}
    {stage1 stage2 quot : D} {β γ acc0 : K} {accs : Array K} {α : K} {kmax : ℕ}
    (hact : active.size ≤ sys.circuits.size)
    (hdeg : ∀ pos, logDegrees.getD pos 0 ≤ kmax)
    (htwo : kmax ≤ TwoAdicOps.twoAdicity (F := F))
    (h : AlphaFailZk M sys θ rw com active logDegrees stage1 stage2 quot β γ acc0 accs α) :
    FractionLE
      (fun ζ : K =>
        ¬ ZetaFailZk M sys θ rw com active logDegrees stage1 stage2 quot β γ acc0 accs α ζ)
      (zetaBoundZk sys kmax / Fintype.card K) := by
  obtain ⟨p, hp, r, -, hne⟩ := h
  have hk := hdeg p.2
  have hprim : IsPrimitiveRoot (M.gen (logDegrees.getD p.2 0)) (2 ^ logDegrees.getD p.2 0) :=
    M.generator _ (hk.trans htwo)
  refine ((fractionLE_zeta (n := 2 ^ logDegrees.getD p.2 0) M.base.toModel M.extData.basis
    M.extData.d M.extData.table (sys.circuits.getD p.1 default).zkLift
    (M.gen (logDegrees.getD p.2 0))
    (degLE_shardColsZk M sys θ rw com active logDegrees stage1 stage2 quot p.2 p.1)
    (shardPublics M β γ acc0 accs p.2)
    (deltaScaled M.extData.d (2 ^ logDegrees.getD p.2 0) (M.gen (logDegrees.getD p.2 0))
      (shardPublics M β γ acc0 accs p.2)) α
    ⟨M.gen (logDegrees.getD p.2 0) ^ r, ?_, ?_⟩).mono_left fun ζ hζ => ?_).mono_right ?_
  · rw [← pow_mul, mul_comm, pow_mul, hprim.pow_eq_one, one_pow]
  · rw [eval_compPoly]
    exact hne
  · by_contra hfail
    exact hζ ⟨p, hp, hfail⟩
  · refine div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) (Nat.cast_nonneg _)
    exact (le_foldr_max (List.mem_map_of_mem
      (f := fun k => (sys.circuits.getD p.1 default).zkLift.zetaDegree (2 ^ k) (2 ^ (k + 1)))
      (List.mem_range.mpr (Nat.lt_succ_of_le hk)))).trans
      (le_foldr_max (List.mem_map_of_mem
        (f := fun c : Circuit F =>
          ((List.range (kmax + 1)).map fun k =>
            c.zkLift.zetaDegree (2 ^ k) (2 ^ (k + 1))).foldr max 0)
        (getD_mem_circuits hact hp)))

/-- **The out-of-domain point is off the doubled cosets.** For a bitmap of the
length of the system and a first domain of at most `2 ^ (kmax + 1 + lb)`
points that exists in the field, all but a fraction `cosetBoundZk / |K|` of the
points `ζ` are off the cosets of the proof. -/
theorem fractionLE_offCosetsZk [Fintype K] {active : Array Bool} {logDegrees : Array ℕ}
    {kmax : ℕ} (hact : active.size = sys.circuits.size)
    (hheight : logMaxHeight sys.fri.logBlowup
        (starkShapeZk sys M.extData.d rw active logDegrees) ≤
      kmax + 1 + sys.fri.logBlowup)
    (htwo : logMaxHeight sys.fri.logBlowup
        (starkShapeZk sys M.extData.d rw active logDegrees) ≤
      TwoAdicOps.twoAdicity (F := F)) :
    FractionLE (fun ζ : K => ¬ OffCosetsZk M sys rw active logDegrees ζ)
      (cosetBoundZk sys kmax / Fintype.card K) := by
  have hK : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
  have hone : ∀ m ∈ (starkShapeZk sys M.extData.d rw active logDegrees).flatten,
      FractionLE (fun ζ : K => ζ ∈ M.coset (m.logDegree + sys.fri.logBlowup) ∨
          ζ * M.gen (m.logDegree - 1) ∈ M.coset (m.logDegree + sys.fri.logBlowup))
        ((2 * 2 ^ (kmax + 1 + sys.fri.logBlowup) : ℕ) / Fintype.card K) := by
    intro m hm
    have hle : m.logDegree + sys.fri.logBlowup ≤
        logMaxHeight sys.fri.logBlowup (starkShapeZk sys M.extData.d rw active logDegrees) :=
      CertiFri.Exec.le_logMaxHeight hm
    have hg : M.gen (m.logDegree - 1) ≠ 0 :=
      (M.generator _ ((Nat.sub_le _ _).trans ((Nat.le_add_right _ _).trans
        (hle.trans htwo)))).ne_zero (pow_ne_zero _ two_ne_zero)
    have hcard : (M.coset (m.logDegree + sys.fri.logBlowup)).card ≤
        2 ^ (kmax + 1 + sys.fri.logBlowup) := by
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
            (· * (M.gen (m.logDegree - 1))⁻¹)).card ≤
          2 * 2 ^ (kmax + 1 + sys.fri.logBlowup))
    · rcases hζ with h | h
      · exact Finset.mem_union_left _ h
      · exact Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨_, h, mul_inv_cancel_right₀ hg ζ⟩)
  refine ((FractionLE.exists_mem_list _ hone).mono_left fun ζ hζ => ?_).mono_right ?_
  · by_contra hno
    exact hζ fun m hm => ⟨fun h => hno ⟨m, hm, Or.inl h⟩, fun h => hno ⟨m, hm, Or.inr h⟩⟩
  · have hlen := length_flatten_starkShapeZk_le sys M.extData.d rw logDegrees hact.le
    have hnat : (starkShapeZk sys M.extData.d rw active logDegrees).flatten.length *
        (2 * 2 ^ (kmax + 1 + sys.fri.logBlowup)) ≤ cosetBoundZk sys kmax := by
      unfold cosetBoundZk
      calc _ ≤ (4 * sys.circuits.size + 1) * (2 * 2 ^ (kmax + 1 + sys.fri.logBlowup)) :=
            Nat.mul_le_mul_right _ hlen
        _ = 2 * (4 * sys.circuits.size + 1) * 2 ^ (kmax + 1 + sys.fri.logBlowup) := by ring
    rw [← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ hK.le
    exact_mod_cast hnat

end Shard

end CertiFri.Exec.Stark

import CertiFriProofs.Exec.Zk.Stark.Shard
import CertiFriProofs.Exec.Zk.Stark.Points
import CertiFriProofs.Exec.Zk.Stark.Compiled
import CertiFriProofs.Exec.MultiArity.StarkState

/-!
# What a chain says about a `v6-zk` shard, and the opening protocol on doubled shapes

* `maxWidthBoundZk`, `maxOpeningsBoundZk`, `fslotsBoundZk`, `pcsErrTensorZk`: the
  static bounds of the opening protocol of a `v6-zk` shard (the quotient of
  `2 * quotientDegreeZk * d` columns, the randomizer of `W_R` columns, traces up
  to `2 ^ (maxLogDegree + 1)` rows on the doubled domains).
* `ShardView.shapeZk`, `SupportedZk`, `ShardView.CFailZk`, `AFailZk`, `ZFailZk`,
  `OffZk`, `CheckZk`: the `v6-zk` counterparts of the predicates of
  `Exec/Stark/State.lean`. The committed rows are read from the augmented
  (salted) trees: `augCom`.
* `rbrSound_pcsTensorMultiZk_ud`: unique-decoding round-by-round soundness of
  the multi-arity tensor opening protocol on every supported `v6-zk` shape; the
  proof is that of `rbrSound_pcsTensorMulti_ud` with the `v6-zk` bounds.
-/

namespace CertiFri.Exec.Stark

open CertiFri.Stark CertiFri.Stark.Model CertiFri.Fri CertiFri.Oracle CertiFri.PcsRbr
  OracleComp Polynomial
open CertiFri.Compiled (augCom)

variable {F EF D K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Field K] [DecidableEq K] [Inhabited D] [DecidableEq D]

/-! ## Static bounds -/

section Bounds

private theorem foldr_max_le_of_forallZ {l : List ℕ} {bound : ℕ}
    (h : ∀ x ∈ l, x ≤ bound) : l.foldr max 0 ≤ bound := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons a l ih =>
    simp only [List.foldr_cons, max_le_iff]
    exact ⟨h a List.mem_cons_self, ih fun x hx => h x (List.mem_cons_of_mem _ hx)⟩

private theorem le_foldr_max_of_memZ {l : List ℕ} {x : ℕ} (hx : x ∈ l) : x ≤ l.foldr max 0 := by
  induction l with
  | nil => cases hx
  | cons a l ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp hx with rfl | hx
    · exact le_max_left _ _
    · exact (ih hx).trans (le_max_right _ _)

/-- A static bound on the widths of the matrices of a `v6-zk` shard. -/
def maxWidthBoundZk (sys : System F D) (d rw : ℕ) : ℕ :=
  max rw ((sys.circuits.toList.map fun c =>
    max (max c.mainWidth c.stage2Width) (max (2 * c.quotientDegreeZk * d) c.preprocessedWidth)).foldr
      max 0)

/-- A static bound on the number of opening points at any height of a `v6-zk`
shard: at most two points per matrix. -/
def maxOpeningsBoundZk (sys : System F D) : ℕ :=
  2 * (4 * sys.circuits.size + 1)

/-- The number of field challenge slots a round of a `v6-zk` shard needs. -/
def fslotsBoundZk (sys : System F D) (d rw : ℕ) : ℕ :=
  max 1 (tensorNumChallenges (maxWidthBoundZk sys d rw) +
    tensorNumChallenges (maxOpeningsBoundZk sys))

omit [FieldOps F] [TwoAdicOps F] [Inhabited D] [DecidableEq D] in
theorem pos_fslotsBoundZk (sys : System F D) (d rw : ℕ) : 0 < fslotsBoundZk sys d rw :=
  Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)

omit [FieldOps F] [TwoAdicOps F] [Inhabited D] [DecidableEq D] in
/-- **A matrix of a `v6-zk` shape** is the randomizer, or a matrix of a circuit of
the system with one of its widths, opened at one or two points. -/
theorem mem_starkShapeZk {sys : System F D} {d rw : ℕ} {active : Array Bool}
    {logDegrees : Array ℕ} (hact : active.size ≤ sys.circuits.size) {m : MatrixShape}
    (hm : m ∈ (starkShapeZk sys d rw active logDegrees).flatten) :
    (m.width = rw ∧ m.numPoints = 1) ∨
      ∃ ci < sys.circuits.size, m.numPoints ≤ 2 ∧
        (m.width = (sys.circuits.getD ci default).mainWidth ∨
          m.width = (sys.circuits.getD ci default).stage2Width ∨
          m.width = 2 * (sys.circuits.getD ci default).quotientDegreeZk * d ∨
          m.width = (sys.circuits.getD ci default).preprocessedWidth) := by
  have hact_lt : ∀ ci ∈ activeIndices active, ci < sys.circuits.size := fun ci hci => by
    have := List.mem_range.mp (List.mem_filter.mp hci).1
    omega
  have htr : ∀ (w : ℕ → ℕ) (np : ℕ), np ≤ 2 → ∀ m ∈ (traceShapes (activeIndices active)
      logDegrees w np).map CertiFri.Exec.Zk.MatrixShape.double,
      ∃ ci < sys.circuits.size, m.numPoints ≤ 2 ∧ m.width = w ci := by
    intro w np hnp m hm
    obtain ⟨m', hm', rfl⟩ := List.mem_map.mp hm
    obtain ⟨⟨ci, pos⟩, hp, rfl⟩ := List.mem_map.mp hm'
    exact ⟨ci, hact_lt ci (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hp)), hnp, rfl⟩
  unfold starkShapeZk at hm
  rw [List.flatten_append, List.mem_append] at hm
  rcases hm with hm | hm
  · simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.mem_append,
      List.mem_singleton] at hm
    rcases hm with hm | hm | hm | rfl
    · obtain ⟨ci, hci, hn, hw⟩ := htr _ 2 le_rfl m hm
      exact .inr ⟨ci, hci, hn, .inl hw⟩
    · obtain ⟨ci, hci, hn, hw⟩ := htr _ 2 le_rfl m hm
      exact .inr ⟨ci, hci, hn, .inr (.inl hw)⟩
    · obtain ⟨ci, hci, hn, hw⟩ := htr _ 1 (by omega) m hm
      exact .inr ⟨ci, hci, hn, .inr (.inr (.inl hw))⟩
    · exact .inl ⟨rfl, rfl⟩
  · split at hm
    · simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at hm
      obtain ⟨m', hm', rfl⟩ := List.mem_map.mp hm
      simp only [fixedShapes, List.mem_filterMap] at hm'
      obtain ⟨ci, hci, hopt⟩ := hm'
      have hci_lt : ci < sys.circuits.size := List.mem_range.mp hci
      split_ifs at hopt
      refine .inr ⟨ci, hci_lt, ?_⟩
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hci_lt, Option.getD_some]
      split at hopt <;> cases hopt <;>
        exact ⟨by simp [CertiFri.Exec.Zk.MatrixShape.double], .inr (.inr (.inr rfl))⟩
    · cases hm

omit [FieldOps F] [TwoAdicOps F] [Inhabited D] [DecidableEq D] in
theorem maxWidth_starkShapeZk_le (sys : System F D) (d rw : ℕ) {active : Array Bool}
    (hact : active.size ≤ sys.circuits.size) (logDegrees : Array ℕ) :
    maxWidth (starkShapeZk sys d rw active logDegrees) ≤ maxWidthBoundZk sys d rw := by
  unfold maxWidth
  refine foldr_max_le_of_forallZ fun w hw => ?_
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hw
  rcases mem_starkShapeZk hact hm with ⟨hw, -⟩ | ⟨ci, hci, -, hw⟩
  · rw [hw]
    exact le_max_left _ _
  · have hget : sys.circuits.getD ci default = sys.circuits[ci] := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hci, Option.getD_some]
    have hle : max (max sys.circuits[ci].mainWidth sys.circuits[ci].stage2Width)
        (max (2 * sys.circuits[ci].quotientDegreeZk * d) sys.circuits[ci].preprocessedWidth) ≤
        maxWidthBoundZk sys d rw :=
      (le_foldr_max_of_memZ (List.mem_map_of_mem (f := fun c : Circuit F =>
          max (max c.mainWidth c.stage2Width)
            (max (2 * c.quotientDegreeZk * d) c.preprocessedWidth))
          (Array.getElem_mem_toList hci))).trans (le_max_right _ _)
    rw [hget] at hw
    rcases hw with hw | hw | hw | hw <;> rw [hw] <;> omega

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [DecidableEq K] [Inhabited D] [DecidableEq D] in
private theorem length_pointRefs_eqZ (lb : ℕ) (shape : ClaimShape) :
    (pointRefs lb shape).length = (shape.flatten.map (·.numPoints)).sum := by
  have h1 : ∀ (l : List (List MatrixShape)) (k : ℕ),
      ((l.zipIdx k).flatMap fun (mats, batch) =>
        mats.zipIdx.flatMap fun (m, matrix) =>
          List.replicate m.numPoints (PointRef.mk batch matrix (m.logDegree + lb) m.width)).length =
        (l.flatten.map (·.numPoints)).sum := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons mats rest ih =>
      intro k
      rw [List.zipIdx_cons, List.flatMap_cons, List.length_append, ih (k + 1),
        List.flatten_cons, List.map_append, List.sum_append]
      congr 1
      have h2 : ∀ (ms : List MatrixShape) (j : ℕ),
          ((ms.zipIdx j).flatMap fun (m, matrix) =>
            List.replicate m.numPoints (PointRef.mk k matrix (m.logDegree + lb) m.width)).length =
            (ms.map (·.numPoints)).sum := by
        intro ms
        induction ms with
        | nil => intro _; rfl
        | cons m ms ihm =>
          intro j
          rw [List.zipIdx_cons, List.flatMap_cons, List.length_append, List.length_replicate,
            ihm (j + 1), List.map_cons, List.sum_cons]
      exact h2 mats 0
  exact h1 shape 0

omit [FieldOps F] [TwoAdicOps F] [Inhabited D] [DecidableEq D] in
theorem maxOpeningsPerHeight_starkShapeZk_le (sys : System F D) (d rw : ℕ) {active : Array Bool}
    (hact : active.size ≤ sys.circuits.size) (logDegrees : Array ℕ) :
    maxOpeningsPerHeight sys.fri.logBlowup (starkShapeZk sys d rw active logDegrees) ≤
      maxOpeningsBoundZk sys := by
  have hle : maxOpeningsPerHeight sys.fri.logBlowup (starkShapeZk sys d rw active logDegrees) ≤
      (pointRefs sys.fri.logBlowup (starkShapeZk sys d rw active logDegrees)).length := by
    unfold maxOpeningsPerHeight
    refine foldr_max_le_of_forallZ fun len hlen => ?_
    obtain ⟨p, -, rfl⟩ := List.mem_map.mp hlen
    exact List.length_filter_le _ _
  refine hle.trans ?_
  rw [length_pointRefs_eqZ]
  have hsum := List.sum_le_length_nsmul
    ((starkShapeZk sys d rw active logDegrees).flatten.map (·.numPoints)) 2 fun x hx => by
      obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hx
      rcases mem_starkShapeZk hact hm with ⟨-, hn⟩ | ⟨ci, -, hn, -⟩
      · omega
      · exact hn
  have hlen := length_flatten_starkShapeZk_le sys d rw logDegrees hact
  rw [List.length_map, smul_eq_mul] at hsum
  unfold maxOpeningsBoundZk
  calc _ ≤ _ := hsum
    _ ≤ (4 * sys.circuits.size + 1) * 2 := Nat.mul_le_mul_right _ hlen
    _ = _ := by ring

omit [FieldOps F] [TwoAdicOps F] [Inhabited D] [DecidableEq D] in
theorem tensorNumChallenges_starkShapeZk_le_fslotsBoundZk (sys : System F D) (d rw : ℕ)
    {active : Array Bool} (hact : active.size ≤ sys.circuits.size) (logDegrees : Array ℕ) :
    tensorNumChallenges (maxWidth (starkShapeZk sys d rw active logDegrees)) +
      tensorNumChallenges (maxOpeningsPerHeight sys.fri.logBlowup
        (starkShapeZk sys d rw active logDegrees)) ≤ fslotsBoundZk sys d rw :=
  (Nat.add_le_add
    (tensorNumChallenges_mono (maxWidth_starkShapeZk_le sys d rw hact logDegrees))
    (tensorNumChallenges_mono (maxOpeningsPerHeight_starkShapeZk_le sys d rw hact logDegrees))).trans
    (le_max_right _ _)

omit [FieldOps F] [TwoAdicOps F] [Inhabited D] [DecidableEq D] in
/-- The randomizer makes the tensor batching of a `v6-zk` shape draw at least
one column challenge. -/
theorem pos_tensorNumChallenges_starkShapeZk (sys : System F D) (d : ℕ) {rw : ℕ}
    (hrw : zkRandomizerWidthMin ≤ rw) (active : Array Bool) (logDegrees : Array ℕ) :
    0 < tensorNumChallenges (maxWidth (starkShapeZk sys d rw active logDegrees)) := by
  have hmem : (⟨logDegrees.foldl max 0 + 1, rw, 1⟩ : MatrixShape) ∈
      (starkShapeZk sys d rw active logDegrees).flatten := by
    unfold starkShapeZk
    exact List.mem_flatten.mpr ⟨_, List.mem_append_left _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_singleton_self _))),
      List.mem_append_right _ (List.mem_singleton_self _)⟩
  have hle : rw ≤ maxWidth (starkShapeZk sys d rw active logDegrees) := by
    unfold maxWidth
    exact le_foldr_max_of_memZ (List.mem_map_of_mem (f := (·.width)) hmem)
  unfold tensorNumChallenges
  unfold zkRandomizerWidthMin at hrw
  split_ifs with h <;> omega

/-- **The per-round error of the opening protocol of a `v6-zk` shard**: the
tensor-batching error at the largest doubled domain, then the folding and the
query errors with their grinding. -/
noncomputable def pcsErrTensorZk [Fintype K] (sys : System F D) (d rw : ℕ) (δ : ℝ) : ℝ :=
  max
    (((tensorNumChallenges (maxWidthBoundZk sys d rw) +
        tensorNumChallenges (maxOpeningsBoundZk sys) : ℕ) : ℝ) *
      ((1 + δ) * (2 : ℝ) ^ (sys.maxLogDegree + 1 + sys.fri.logBlowup)) / Fintype.card K)
    (max
      (((1 + δ) * (2 : ℝ) ^ (sys.maxLogDegree + 1 + sys.fri.logBlowup)) / Fintype.card K /
        2 ^ sys.fri.commitPowBits)
      ((1 - δ) ^ sys.fri.numQueries / 2 ^ sys.fri.queryPowBits))

omit [FieldOps F] [TwoAdicOps F] [DecidableEq K] [Inhabited D] [DecidableEq D] in
theorem pcsErrTensorZk_nonneg [Fintype K] (sys : System F D) (d rw : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) :
    0 ≤ pcsErrTensorZk (K := K) sys d rw δ := by
  refine le_max_of_le_left ?_
  positivity

end Bounds

/-! ## Lookup messages on doubled-domain columns -/

section ItemsZk

variable (M : StarkModel F EF K) (sys : System F D) (θ : ℝ) (rw : ℕ)
  (com : Compiled.Committed K D)

/-- The lookup messages of one `v6-zk` shard: its public claims, each with
multiplicity one, and what its active circuits send on the rows of their traces,
read off the polynomials the doubled-domain columns decode to. -/
noncomputable def headerItemsZk (h : ShardHeader F D) : List (K × List K) :=
  (h.claims.toList.map fun c => ((1 : K), c.toList.map M.base.toModel)) ++
    (activeIndices h.active).zipIdx.flatMap fun p =>
      circuitItems M.base.toModel (sys.circuits.getD p.1 default)
        (fun r => pointRow (sys.circuits.getD p.1 default) (2 ^ h.logDegrees.getD p.2 0)
          (M.gen (h.logDegrees.getD p.2 0))
          (shardColsZk M sys θ rw com h.active h.logDegrees h.stage1Commit default default p.2 p.1)
          #[] (M.gen (h.logDegrees.getD p.2 0) ^ r))
        (2 ^ h.logDegrees.getD p.2 0)

/-- The lookup messages of a `v6-zk` preamble: those of every shard, and the
messages of the batch with their multiplicities. -/
noncomputable def allItemsZk (pre : BatchPreamble F D) : List (K × List K) :=
  pre.headers.toList.flatMap (headerItemsZk M sys θ rw com) ++
    pre.messages.toList.map fun m =>
      (M.base.toModel m.multiplicity, m.args.toList.map M.base.toModel)

variable {M sys θ rw com}

omit [FieldOps F] [TwoAdicOps F] [DecidableEq K] in
private theorem length_circuitItemsZk (ι : F → K) (c : Circuit F) (rows : ℕ → RowValues K)
    (n : ℕ) : (circuitItems ι c rows n).length = n * c.graph.lookups.size := by
  simp [circuitItems, List.length_flatMap]

omit [FieldOps F] [TwoAdicOps F] [Inhabited D] [DecidableEq D] in
private theorem toList_circuitsZk :
    sys.circuits.toList =
      (List.range sys.circuits.size).map fun ci => sys.circuits.getD ci default := by
  refine List.ext_getElem (by simp) fun i h₁ _ => ?_
  simp at h₁
  simp [h₁]

omit [FieldOps F] [TwoAdicOps F] [Inhabited D] [DecidableEq D] in
private theorem getD_mem_circuitsZk {active : Array Bool}
    (hsize : active.size = sys.circuits.size) {p : ℕ × ℕ}
    (hp : p ∈ (activeIndices active).zipIdx) :
    sys.circuits.getD p.1 default ∈ sys.circuits.toList := by
  have hmem : p.1 ∈ activeIndices active :=
    List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hp)
  have hlt : p.1 < sys.circuits.size := by
    rw [← hsize]
    exact List.mem_range.mp (List.mem_filter.mp hmem).1
  rw [toList_circuitsZk]
  exact List.mem_map.mpr ⟨p.1, List.mem_range.mpr hlt, rfl⟩

omit [FieldOps F] [TwoAdicOps F] [Inhabited D] [DecidableEq D] in
private theorem sum_activeIndices_leZk {active : Array Bool}
    (hsize : active.size = sys.circuits.size) (f : Circuit F → ℕ) :
    ((activeIndices active).map fun ci => f (sys.circuits.getD ci default)).sum ≤
      (sys.circuits.toList.map f).sum := by
  rw [toList_circuitsZk, List.map_map, ← hsize]
  exact List.Sublist.sum_le_sum (List.Sublist.map _ List.filter_sublist) fun _ _ => Nat.zero_le _

omit [DecidableEq D] in
private theorem length_headerItemsZk_le {B : Bounds} {h : ShardHeader F D}
    (hh : HeaderOk sys B h) :
    (headerItemsZk M sys θ rw com h).length ≤ B.claims +
      (sys.circuits.toList.map fun c => 2 ^ sys.maxLogDegree * c.graph.lookups.size).sum := by
  rw [headerItemsZk, List.length_append, List.length_flatMap, List.length_map,
    Array.length_toList (xs := h.claims)]
  refine Nat.add_le_add hh.claims ?_
  calc _ ≤ ((activeIndices h.active).zipIdx.map fun p =>
        2 ^ sys.maxLogDegree * (sys.circuits.getD p.1 default).graph.lookups.size).sum :=
        List.sum_le_sum fun p _ => by
          rw [length_circuitItemsZk]
          exact Nat.mul_le_mul_right _
            (Nat.pow_le_pow_right (by norm_num) (hh.logDegree_le _))
    _ = ((activeIndices h.active).map fun ci =>
        2 ^ sys.maxLogDegree * (sys.circuits.getD ci default).graph.lookups.size).sum := by
        conv_rhs => rw [← List.zipIdx_map_fst 0 (activeIndices h.active), List.map_map]
        rfl
    _ ≤ _ := sum_activeIndices_leZk hh.active fun c =>
        2 ^ sys.maxLogDegree * c.graph.lookups.size

omit [DecidableEq D] in
/-- A `v6-zk` preamble within the size bounds has at most `itemBound` lookup messages. -/
theorem length_allItemsZk_le {B : Bounds} {pre : BatchPreamble F D} (hpre : PreOk sys B pre) :
    (allItemsZk M sys θ rw com pre).length ≤ itemBound sys B := by
  rw [allItemsZk, List.length_append, List.length_flatMap, List.length_map,
    Array.length_toList (xs := pre.messages), itemBound]
  refine Nat.add_le_add (le_trans (List.sum_le_length_nsmul _ (B.claims +
    (sys.circuits.toList.map fun c => 2 ^ sys.maxLogDegree * c.graph.lookups.size).sum)
    fun x hx => ?_) ?_) hpre.messages
  · obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hx
    exact length_headerItemsZk_le (hpre.header h (Array.mem_toList_iff.mp hh))
  · rw [List.length_map, Array.length_toList, smul_eq_mul]
    exact Nat.mul_le_mul_right _ hpre.shards

omit [DecidableEq D] in
/-- The lookup messages of a `v6-zk` preamble within the size bounds have length at
most `lenBound`. -/
theorem length_args_allItemsZk_le {B : Bounds} {pre : BatchPreamble F D} (hpre : PreOk sys B pre) :
    ∀ it ∈ allItemsZk M sys θ rw com pre, it.2.length ≤ lenBound sys B := by
  intro it hit
  rw [allItemsZk, List.mem_append] at hit
  rcases hit with hit | hit
  · obtain ⟨h, hh, hit⟩ := List.mem_flatMap.mp hit
    have hok := hpre.header h (Array.mem_toList_iff.mp hh)
    rw [headerItemsZk, List.mem_append] at hit
    rcases hit with hit | hit
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hit
      rw [List.length_map, Array.length_toList]
      exact (hok.claim_len c (Array.mem_toList_iff.mp hc)).trans (le_max_left _ _)
    · obtain ⟨p, hp, hit⟩ := List.mem_flatMap.mp hit
      rw [circuitItems] at hit
      obtain ⟨r, -, hit⟩ := List.mem_flatMap.mp hit
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hit
      rw [List.length_map, Array.length_toList]
      exact le_trans
        (le_trans (le_foldr_max_of_memZ (List.mem_map_of_mem (f := fun l => l.args.size) hl))
          (le_foldr_max_of_memZ (List.mem_map_of_mem
            (f := fun c : Circuit F =>
              (c.graph.lookups.toList.map fun l => l.args.size).foldr max 0)
            (getD_mem_circuitsZk hok.active hp))))
        (le_max_right _ _)
  · obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hit
    rw [List.length_map, Array.length_toList]
    exact (hpre.message_len m (Array.mem_toList_iff.mp hm)).trans (le_max_left _ _)

end ItemsZk

/-! ## One `v6-zk` shard -/

section ShardZk

variable (M : StarkModel F EF K) (sys : System F D) (θ : ℝ) (zp : ZkParams)

/-- The shape of the opening claims of a `v6-zk` shard. -/
def ShardView.shapeZk (v : ShardView F EF D K) : ClaimShape :=
  starkShapeZk sys M.extData.d zp.randomizerWidth v.hdr.active v.hdr.logDegrees

/-- The shape of a `v6-zk` shard is supported: as `Supported`, on the doubled
shape, whose first domain is at most `2 ^ (maxLogDegree + 1 + logBlowup)`. -/
structure SupportedZk (v : ShardView F EF D K) : Prop where
  /-- The first domain exists in the field. -/
  two : logMaxHeight sys.fri.logBlowup (v.shapeZk M sys zp) ≤ TwoAdicOps.twoAdicity (F := F)
  /-- No committed column is shorter than the final height. -/
  final : ∀ m ∈ (v.shapeZk M sys zp).flatten,
    sys.fri.logFinalHeight ≤ m.logDegree + sys.fri.logBlowup
  /-- The strict margin of unique decoding. -/
  margin : ∀ m ∈ (v.shapeZk M sys zp).flatten,
    StrictMargin (M.coset (m.logDegree + sys.fri.logBlowup)) (2 ^ m.logDegree) θ
  /-- The header has one activation bit per circuit. -/
  active : v.hdr.active.size = sys.circuits.size
  /-- The first domain is no larger than the largest the system supports, doubled. -/
  height : logMaxHeight sys.fri.logBlowup (v.shapeZk M sys zp) ≤
    sys.maxLogDegree + 1 + sys.fri.logBlowup

/-- Some constraint of the shard fails on some row, for the rows committed in
the augmented trees. -/
def ShardView.CFailZk (v : ShardView F EF D K) (com : Compiled.Committed K D) : Prop :=
  ConstraintFailZk M sys θ zp.randomizerWidth (augCom com) v.hdr.active v.hdr.logDegrees
    v.hdr.stage1Commit v.stage2 v.quot v.β v.γ (M.ext.toModel v.acc0) (v.accs.map M.ext.toModel)

/-- The folded constraints of the shard fail on some row. -/
def ShardView.AFailZk (v : ShardView F EF D K) (com : Compiled.Committed K D) : Prop :=
  AlphaFailZk M sys θ zp.randomizerWidth (augCom com) v.hdr.active v.hdr.logDegrees
    v.hdr.stage1Commit v.stage2 v.quot v.β v.γ (M.ext.toModel v.acc0) (v.accs.map M.ext.toModel)
    v.α

/-- The `v6-zk` check at the out-of-domain point fails for some circuit. -/
def ShardView.ZFailZk (v : ShardView F EF D K) (com : Compiled.Committed K D) : Prop :=
  ZetaFailZk M sys θ zp.randomizerWidth (augCom com) v.hdr.active v.hdr.logDegrees
    v.hdr.stage1Commit v.stage2 v.quot v.β v.γ (M.ext.toModel v.acc0) (v.accs.map M.ext.toModel)
    v.α v.ζ

/-- The out-of-domain point is off the doubled cosets of the shard. -/
def ShardView.OffZk (v : ShardView F EF D K) : Prop :=
  OffCosetsZk M sys zp.randomizerWidth v.hdr.active v.hdr.logDegrees v.ζ

/-- **The executable `v6-zk` checks pass**, for some opened values with the
flattening `values`, on a proof with one active circuit. -/
def ShardView.CheckZk (v : ShardView F EF D K) (values : Array EF) : Prop :=
  ∃ proof : Proof F EF D Unit Unit,
    proof.active = v.hdr.active ∧ proof.stage1Commit = v.hdr.stage1Commit ∧
    proof.stage2Commit = v.stage2 ∧ proof.quotientCommit = v.quot ∧
    proof.intermediateAccumulators = v.accs ∧ proof.logDegrees = v.hdr.logDegrees ∧
    shapeOkZk zp sys proof = true ∧ masked proof = false ∧
    claimValues (openingClaimsZk sys proof (rep M v.ζ)) = values ∧
    constraintsOkZk sys proof (rep M v.β) (rep M v.γ) v.acc0 (rep M v.α) (rep M v.ζ) = true ∧
    zetaOkZk sys proof (rep M v.ζ) = true

end ShardZk

/-! ## The opening protocol of a supported `v6-zk` shard -/

section PcsZk

variable {M : StarkModel F EF K} {sys : System F D} {θ : ℝ} {zp : ZkParams}

omit [Inhabited D] [DecidableEq D] in
/-- Multi-arity compiled opening parameters of a supported `v6-zk` shard. -/
noncomputable def SupportedZk.paramsMulti {v : ShardView F EF D K} (hs : SupportedZk M sys θ zp v)
    (hcap : 0 < sys.fri.maxLogArity) : Compiled.MultiParams K :=
  modelParamsMulti M.toFieldModel sys.fri (v.shapeZk M sys zp)
    (scheduleOfShape sys.fri (v.shapeZk M sys zp))
    (M.wellFormed sys.fri _ hs.two) (scheduleOfShape_pos hcap) (scheduleOfShape_sum_le hcap)

variable (M sys zp)

omit [Inhabited D] [DecidableEq D] in
/-- The 2D tensor coordinate map of a supported `v6-zk` shard. -/
def starkTensorCoordMultiZk {v : ShardView F EF D K} (hs : SupportedZk M sys θ zp v)
    (hcap : 0 < sys.fri.maxLogArity) :
    ∀ j, Fin ((hs.paramsMulti hcap).numClaims j) →
      Fin (maxOpeningsPerHeight sys.fri.logBlowup (v.shapeZk M sys zp)) ×
        Fin (maxWidth (v.shapeZk M sys zp)) :=
  tensorCoordMulti sys.fri (v.shapeZk M sys zp) (scheduleOfShape sys.fri (v.shapeZk M sys zp))

omit [Inhabited D] [DecidableEq D] in
theorem starkTensorCoordMultiZk_injective {v : ShardView F EF D K}
    (hs : SupportedZk M sys θ zp v) (hcap : 0 < sys.fri.maxLogArity) (j : ℕ) :
    Function.Injective (starkTensorCoordMultiZk M sys zp hs hcap j) :=
  tensorCoordMulti_injective sys.fri (v.shapeZk M sys zp)
    (scheduleOfShape sys.fri (v.shapeZk M sys zp)) j

variable {M sys zp}

private theorem not_claimsFailMulti_of_forall_eq_zeroZk {S : MultiLdtInstance K} {s : K} {θ : ℝ}
    (hθ : θ ≤ 1) {m : ℕ → ℕ} (hm : ∀ j, m j = 0) (claims : ∀ j, Fin (m j) → Claim K) :
    ¬ ClaimsFailMulti S s θ claims := by
  rintro ⟨j, -, hfail⟩
  refine hfail ⟨_, Finset.Subset.refl _, mul_le_of_le_one_left (Nat.cast_nonneg _) hθ, fun k => ?_⟩
  exact absurd (lt_of_lt_of_eq k.isLt (hm j)) (Nat.not_lt_zero _)

set_option maxHeartbeats 2000000 in
omit [Inhabited D] [DecidableEq D] in
/-- **Unconditional unique-decoding round-by-round soundness of multi-arity tensor-batched
FRI for every supported STARK shard.** Because `m = 2 ^ a` cancels completely in
`stepMCAArity_ud`, every round error is bounded by the exact same `pcsErrTensor sys d δ`
as binary folding! -/
theorem rbrSound_pcsTensorMultiZk_ud [Fintype K] (M : StarkModel F EF K) (sys : System F D)
    (zp : ZkParams)
    (hcap : 0 < sys.fri.maxLogArity) {δ : ℝ} (hδ : 0 ≤ δ)
    (hrate : 2 * δ + (1 / 2) ^ sys.fri.logBlowup ≤ 1) (v : ShardView F EF D K)
    (hactive : v.hdr.active.size = sys.circuits.size) (hs : SupportedZk M sys (1 - δ) zp v) :
    let P := hs.paramsMulti hcap
    RbrSound (P.rounds + 2)
      (grindDoomed (powBitsMulti sys.fri (scheduleOfShape sys.fri (v.shapeZk M sys zp)))
        (PcsRbr.doomedTensorMulti P.ldt P.shift (starkTensorCoordMultiZk M sys zp hs hcap)
          (1 - δ) P.queries))
      fun _ => pcsErrTensorZk (K := K) sys M.extData.d zp.randomizerWidth δ := by
  intro P
  let shape := v.shapeZk M sys zp
  let arities := scheduleOfShape sys.fri shape
  let W := maxWidth shape
  let Mopen := maxOpeningsPerHeight sys.fri.logBlowup shape
  rcases hfl : shape.flatten with _ | ⟨m, l⟩
  · have hnil : claimRefs sys.fri.logBlowup shape = [] := by
      have hlen : (claimRefs sys.fri.logBlowup shape).length = 0 := by
        have hlen_p : (pointRefs sys.fri.logBlowup shape).length = 0 := by
          have : (pointRefs sys.fri.logBlowup shape).length =
              (shape.flatten.map (·.numPoints)).sum := by
            have h1 : ∀ (ls : List (List MatrixShape)) (k : ℕ),
                ((ls.zipIdx k).flatMap fun (mats, batch) =>
                  mats.zipIdx.flatMap fun (m, matrix) =>
                    List.replicate m.numPoints (PointRef.mk batch matrix
                      (m.logDegree + sys.fri.logBlowup) m.width)).length =
                  (ls.flatten.map (·.numPoints)).sum := by
              intro ls
              induction ls with
              | nil => intro _; rfl
              | cons mats rest ih =>
                intro k
                rw [List.zipIdx_cons, List.flatMap_cons, List.length_append, ih (k + 1),
                  List.flatten_cons, List.map_append, List.sum_append]
                congr 1
                have h2 : ∀ (ms : List MatrixShape) (j : ℕ),
                    ((ms.zipIdx j).flatMap fun (m, matrix) =>
                      List.replicate m.numPoints (PointRef.mk k matrix
                        (m.logDegree + sys.fri.logBlowup) m.width)).length =
                      (ms.map (·.numPoints)).sum := by
                  intro ms
                  induction ms with
                  | nil => intro _; rfl
                  | cons m ms ihm =>
                    intro j
                    rw [List.zipIdx_cons, List.flatMap_cons, List.length_append,
                      List.length_replicate, ihm (j + 1), List.map_cons, List.sum_cons]
                exact h2 mats 0
            exact h1 shape 0
          rw [this, hfl]; rfl
        have hpnil : pointRefs sys.fri.logBlowup shape = [] :=
          List.eq_nil_of_length_eq_zero hlen_p
        simp [claimRefs, hpnil]
      exact List.eq_nil_of_length_eq_zero hlen
    have hzero : ∀ j, P.numClaims j = 0 := fun j => by
      show (levelClaims sys.fri.logBlowup shape _ _).length = 0
      rw [levelClaims, hnil]; rfl
    intro i hi t msg hd
    exact (FractionLE.false.mono_right (pcsErrTensorZk_nonneg sys M.extData.d zp.randomizerWidth hδ)).mono_left
      fun c hc => hc fun _ => doomedTensorMulti_of_not_claimsFail
        (not_claimsFailMulti_of_forall_eq_zeroZk (sub_le_self 1 hδ) hzero _)
  · have hne : shape.flatten ≠ [] := by rw [hfl]; exact List.cons_ne_nil _ _
    have hvalid : scheduleValid sys.fri shape arities = true :=
      scheduleValid_scheduleOfShape hcap hne hs.final
    have hsum_eq : arities.sum + sys.fri.logFinalHeight =
        logMaxHeight sys.fri.logBlowup shape :=
      (scheduleValid_iff.mp hvalid).2.1
    have hθ : (0 : ℝ) ≤ 1 - δ := by
      have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ sys.fri.logBlowup := by positivity
      linarith
    have hcard_mul : ∀ j ≤ P.rounds,
        (P.ldt.domain j).card = 2 ^ sys.fri.logBlowup * P.ldt.degree j := fun j _ => by
      rw [Compiled.MultiParams.ldt_domain, Compiled.MultiParams.ldt_degree,
        card_twoAdicDomain P.prim (P.cum_le_n j)]
      show 2 ^ (P.n - P.cum j) =
        2 ^ sys.fri.logBlowup * (2 ^ (arities.sum - P.cum j) * 2 ^ sys.fri.logFinalPolyLen)
      have hcle : cumLogArity arities j ≤ arities.sum := cumLogArity_le_sum arities j
      rw [← pow_add, ← pow_add]
      congr 1
      show logMaxHeight sys.fri.logBlowup shape - cumLogArity arities j =
        sys.fri.logBlowup + (arities.sum - cumLogArity arities j + sys.fri.logFinalPolyLen)
      unfold FriParams.logFinalHeight at hsum_eq
      omega
    have hdist_dom : ∀ j ≤ P.rounds,
        2 * (δ * (P.ldt.domain j).card) + P.ldt.degree j ≤ (P.ldt.domain j).card := fun j hj => by
      have hinv : (2 : ℝ) ^ sys.fri.logBlowup * (1 / 2 : ℝ) ^ sys.fri.logBlowup = 1 := by
        rw [← mul_pow]; norm_num
      have hdeg : (P.ldt.degree j : ℝ) = (1 / 2 : ℝ) ^ sys.fri.logBlowup * (P.ldt.domain j).card := by
        rw [hcard_mul j hj]; push_cast
        linear_combination -(P.ldt.degree j : ℝ) * hinv
      rw [hdeg]
      nlinarith [Nat.cast_nonneg (α := ℝ) (P.ldt.domain j).card]
    have hcard_le : ∀ j ≤ P.rounds, ((P.ldt.domain j).card : ℝ) ≤ (2 : ℝ) ^ P.n := fun j _ => by
      rw [Compiled.MultiParams.ldt_domain, card_twoAdicDomain P.prim (P.cum_le_n j)]
      exact_mod_cast Nat.pow_le_pow_right two_pos (Nat.sub_le P.n (P.cum j))
    have hmca : ∀ j ≤ P.rounds,
        Tensor2DMCA ((P.ldt.domain j).image (P.shift * ·)) (P.ldt.degree j) W Mopen (1 - δ)
          (((tensorNumChallenges W + tensorNumChallenges Mopen : ℕ) : ℝ) *
            (((1 + δ) * ((P.ldt.domain j).image (P.shift * ·)).card) / Fintype.card K)) := by
      intro j hj
      refine tensor2DMCA_ud _ _ W Mopen hδ ?_
      rw [Finset.card_image_of_injective _ (mul_right_injective₀ P.shift_ne)]
      exact hdist_dom j hj
    have hε₀ : ∀ j ≤ P.rounds,
        ((tensorNumChallenges W + tensorNumChallenges Mopen : ℕ) : ℝ) *
          (((1 + δ) * ((P.ldt.domain j).image (P.shift * ·)).card) / Fintype.card K) ≤
        ((tensorNumChallenges W + tensorNumChallenges Mopen : ℕ) : ℝ) *
          ((1 + δ) * (2 : ℝ) ^ P.n) / Fintype.card K := by
      intro j hj
      rw [Finset.card_image_of_injective _ (mul_right_injective₀ P.shift_ne), ← mul_div_assoc]
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hcard_le j hj) (add_nonneg zero_le_one hδ))
        (Nat.cast_nonneg _)
    have hstep : ∀ i < P.rounds,
        StepMCAArity (2 ^ P.ldt.logArity i) (P.ldt.zeta i) (P.ldt.domain i)
          (P.ldt.domain (i + 1)) (P.ldt.degree (i + 1)) (1 - δ)
          (((1 + δ) * (2 : ℝ) ^ P.n) / Fintype.card K) := by
      intro i hi
      have hps : PowStep (2 ^ P.logArity i) (P.ldt.zeta i) (P.ldt.domain i)
          (P.ldt.domain (i + 1)) := by
        rw [Compiled.MultiParams.ldt_domain, Compiled.MultiParams.ldt_domain,
          Compiled.MultiParams.ldt_zeta, P.cum_succ hi]
        exact powStep_twoAdicDomain P.prim (P.logArity_pos hi) (P.cum_succ hi ▸ P.cum_le_n (i + 1))
      have hbase := stepMCAArity_ud hps (P.ldt.degree (i + 1)) hδ (hdist_dom (i + 1) hi)
      intro ro f
      obtain ⟨bad, hbad, hgood⟩ := hbase ro f
      refine ⟨bad, hbad.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hcard_le i hi.le) (by linarith)) (Nat.cast_nonneg _))
        (Nat.cast_nonneg _)), hgood⟩
    have hrbr := rbrSound_grind_tensorMulti P.ldt P.shift_ne
      (starkTensorCoordMultiZk M sys zp hs hcap)
      (fun j _ => starkTensorCoordMultiZk_injective M sys zp hs hcap j) hθ P.queries
      (powBitsMulti sys.fri arities) hmca hε₀ hstep
    have h2n_le : (2 : ℝ) ^ P.n ≤ (2 : ℝ) ^ (sys.maxLogDegree + 1 + sys.fri.logBlowup) :=
      pow_le_pow_right₀ one_le_two hs.height
    have hk_le : ((tensorNumChallenges W + tensorNumChallenges Mopen : ℕ) : ℝ) ≤
        ((tensorNumChallenges (maxWidthBoundZk sys M.extData.d zp.randomizerWidth) +
          tensorNumChallenges (maxOpeningsBoundZk sys) : ℕ) : ℝ) := by
      exact_mod_cast Nat.add_le_add
        (tensorNumChallenges_mono (maxWidth_starkShapeZk_le sys M.extData.d zp.randomizerWidth hactive.le v.hdr.logDegrees))
        (tensorNumChallenges_mono (maxOpeningsPerHeight_starkShapeZk_le sys M.extData.d zp.randomizerWidth hactive.le
          v.hdr.logDegrees))
    have h1δ : 0 ≤ 1 + δ := add_nonneg zero_le_one hδ
    intro i hi t msg hd
    refine (hrbr i hi t msg hd).mono_right ?_
    beta_reduce
    rcases i with _ | k
    · rw [powBitsMulti_zero, pow_zero, div_one, roundErrorTensor_zero]
      refine le_trans ?_ (le_max_left _ _)
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
      exact mul_le_mul hk_le (mul_le_mul_of_nonneg_left h2n_le h1δ)
        (mul_nonneg h1δ (pow_nonneg zero_le_two _)) (Nat.cast_nonneg _)
    · rcases Nat.lt_or_ge k P.ldt.rounds with hk | hk
      · have hka : k < arities.length := hk
        rw [powBitsMulti_succ_of_lt sys.fri arities hka, roundErrorTensor_succ_of_lt hk]
        refine le_trans ?_ ((le_max_left _ _).trans (le_max_right _ _))
        refine div_le_div_of_nonneg_right (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _))
          (pow_nonneg zero_le_two _)
        exact mul_le_mul_of_nonneg_left h2n_le h1δ
      · obtain rfl : k = arities.length := by
          have hR : P.ldt.rounds = arities.length := rfl
          have hR' : P.rounds = arities.length := rfl
          omega
        rw [powBitsMulti_last, roundErrorTensor_succ_of_not_lt (Nat.not_lt.mpr hk)]
        exact (le_max_right _ _).trans (le_max_right _ _)


end PcsZk

end CertiFri.Exec.Stark

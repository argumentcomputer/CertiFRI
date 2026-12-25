import CryptixProofs.CertiFRI.Exec.Stark.FixedKey
import CryptixProofs.CertiFRI.Exec.Stark.HidingModel
import CryptixProofs.CertiFRI.Exec.Stark.JohnsonShardBall
import CryptixProofs.CertiFRI.Exec.Stark.JohnsonShardBallZk
import CryptixProofs.CertiFRI.Exec.Stark.SoundnessPinnedFixed

/-!
# The fixed traces of a hiding key, and the hiding balls they pin

A hiding key commits to its fixed traces by the root of a salted Merkle tree
(`Cryptix/CertiFRI/P3/KeygenZk.lean`): each fixed trace of `2 ^ k` rows is interpolated (degree below
`2 ^ k`, no blinding) and evaluated on the coset of `2 ^ (k + 1 + lb)` points, twice its height,
and every height group of the tree has one virtual salt matrix of width one after the real
matrices, whose rows are public salts. In the ideal model a salt enters the oracle field through
a map, so a salted tree is a plain tree over `K` whose matrices are the real ones followed by the
salt matrices (`dimsZk`, `Exec/Stark/HidingModel.lean`), and the rows the verifier reads under a
salted root are those of `unsaltCom sw (spongeCommittedRow l)`.

This file proves the tie of the hiding ball to the fixed traces: when the salted tree of the fixed
traces `T` is known to the sponge log with the root of the key and the log has no collision, every
tuple of the shard-wide hiding ball (`InShardBallZk`) has as fixed coordinates the interpolants of
`T`. The coordinates of the ball have degree at most `2 ^ (k + 1)`; the committed fixed column is
the low-degree extension of the interpolant, of degree below `2 ^ k`, so the two agree on more
than `2 ^ (k + 1)` points of the coset as soon as `1 < θ * 2 ^ lb`, and are equal.

## Contents

* `fixedTraceOkZk`: the executable shape check of the fixed traces of a hiding key (that of
  `fixedTraceOk` with the height of the doubled coset).
* `fixedMatrixZk`, `fixedMatsZk M sys T`: the real matrices of the salted tree, over `K`;
  `fixedMatsZkF`: the same over the base field.
* `FlatRel`, `root_flatMapHasher`: a hasher that hashes a row as the expansion of its entries
  computes the root of the hasher of the expanded rows.
* `saltMatsZk σ dims`, `fixedTreeZk M sys T σ`: the salt matrices, row `j` of the group of
  `2 ^ h` rows being the `sw` values `σ h j`, and the salted tree. `dimsOf_fixedTreeZk`: its
  dimensions are `dimsZk sw` of those of the real matrices.
* `saltMatsS`, `fixedTreeZkS`: the salted tree over `F ⊕ S`, the salts given by a function to
  `S`; `flatRel_fixedTreeZkS`: its entries expanded through `ι` it is `fixedTreeZk` with
  `σ h j = ι (salt h j)`. `groupAt_fixedTreeZkS`: every group row of it is a row of real entries
  followed by one salt.
* `root_congr_of_groupAt`: two hashers that compress alike and hash every group row of a nonempty
  batch alike give it the same root.
* `batchDims_zkFixedShapes`: the dimensions the hiding verifier reads for the fixed batch are
  those of `fixedMatsZk`.
* `heights_of_shapeOkZk`: `shapeOkZk` gives every active circuit with a fixed trace the height of
  that trace.
* `circWordZk_fixed_eq_eval_fixedInterp`, `inShardBallZk_fixed_eq_fixedInterp` (**main result**).
-/

namespace Cryptix.CertiFRI.Exec.Stark

universe u

open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Merkle
  Cryptix.CertiFRI.Oracle.MerkleRO Polynomial

/-! ## The shape check of the fixed traces of a hiding key -/

section Trace

variable {F D : Type} [FieldOps F] [TwoAdicOps F]

/-- The system read with the blowup of the doubled coset: a hiding commitment evaluates each
column on `2 ^ (k + 1 + lb)` points. -/
def _root_.Cryptix.CertiFRI.Stark.System.zkFixedView (sys : System F D) : System F D :=
  { sys with fri := { sys.fri with logBlowup := sys.fri.logBlowup + 1 } }

/-- **The shape check of the fixed traces of a hiding key**: `fixedTraceOk` with the height of the
doubled coset, `log₂ h + 1 + lb ≤ twoAdicity`. -/
def fixedTraceOkZk (sys : System F D) (T : FixedTrace F) : Bool :=
  fixedTraceOk sys.zkFixedView T

/-- What the shape check of a hiding key says of a circuit with a fixed trace. -/
theorem fixedTraceOkZk_spec {sys : System F D} {T : FixedTrace F}
    (hT : fixedTraceOkZk sys T = true) {ci : ℕ}
    (hfix : (sys.preprocessedIndices.getD ci none).isSome) :
    ci < sys.circuits.size ∧
      (sys.circuits.getD ci default).preprocessedHeight =
        2 ^ Nat.log2 (sys.circuits.getD ci default).preprocessedHeight ∧
      Nat.log2 (sys.circuits.getD ci default).preprocessedHeight + (sys.fri.logBlowup + 1) ≤
        TwoAdicOps.twoAdicity (F := F) ∧
      (fixedRows T ci).size = (sys.circuits.getD ci default).preprocessedHeight :=
  fixedTraceOk_spec (sys := sys.zkFixedView) hT hfix

/-- An active circuit with a fixed trace has, under the height check of `shapeOkZk`, the
log-degree of its fixed trace. -/
theorem fixedLog_eq_of_mem_zipIdxZk {sys : System F D} {T : FixedTrace F} {active : Array Bool}
    {logDegrees : Array ℕ} (hT : fixedTraceOkZk sys T = true)
    (hheights : ∀ q ∈ (activeIndices active).zipIdx,
      (sys.circuits.getD q.1 default).preprocessedHeight = 0 ∨
        2 ^ logDegrees.getD q.2 0 = (sys.circuits.getD q.1 default).preprocessedHeight)
    {p : ℕ × ℕ} (hp : p ∈ (activeIndices active).zipIdx)
    (hfix : (sys.preprocessedIndices.getD p.1 none).isSome) :
    fixedLog T p.1 = logDegrees.getD p.2 0 := by
  obtain ⟨-, hph, -, hrows⟩ := fixedTraceOkZk_spec hT hfix
  rcases hheights p hp with h0 | h2
  · rw [h0] at hph
    simp at hph
  · rw [fixedLog, hrows, ← h2, Nat.log2_two_pow]

end Trace

/-! ## The heights a hiding proof gives its fixed traces -/

section Heights

variable {F EF D : Type} [FieldOps F] [FieldOps EF] [ExtensionOps F EF]

/-- **A hiding proof that passes the shape check gives every active circuit with a fixed trace the
height of its fixed trace.** -/
theorem heights_of_shapeOkZk {InputProof CommitProof : Type} {hp : HidingParams}
    {sys : System F D} {proof : Proof F EF D InputProof CommitProof}
    (hshape : shapeOkZk hp sys proof = true) {hdr : ShardHeader F D}
    (hactive : hdr.active = proof.active) (hlogs : hdr.logDegrees = proof.logDegrees) :
    ∀ q ∈ (activeIndices hdr.active).zipIdx,
      (sys.circuits.getD q.1 default).preprocessedHeight = 0 ∨
        2 ^ hdr.logDegrees.getD q.2 0 = (sys.circuits.getD q.1 default).preprocessedHeight := by
  intro q hq
  rw [hactive] at hq
  rw [hlogs]
  simp only [shapeOkZk, Bool.and_eq_true, List.all_eq_true] at hshape
  have hq' := hshape.1.1.2 q hq
  simp only [decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at hq'
  exact hq'.1.1.1.1.2

end Heights

/-! ## The real matrices of the salted tree -/

section Matrices

variable {F EF D K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Field K]

/-- The committed matrix of the fixed trace of circuit `ci` in a hiding key, for a blowup of
`2 ^ lb` and `width` columns: row `j` holds the values of the interpolants at the point of index
`j` of the coset of `2 ^ (fixedLog T ci + 1 + lb)` points, in the order the rows are committed. -/
noncomputable def fixedMatrixZk (M : StarkModel F EF K) (lb : ℕ) (T : FixedTrace F)
    (ci width : ℕ) : Merkle.Matrix K where
  logHeight := fixedLog T ci + 1 + lb
  width := width
  row j := Array.ofFn fun c : Fin width =>
    (fixedInterp M T ci c).eval (M.cosetPoint (fixedLog T ci + 1 + lb) j)

/-- **The real matrices of the salted tree of the fixed traces**, in the order of the circuits that
have a fixed trace. -/
noncomputable def fixedMatsZk (M : StarkModel F EF K) (sys : System F D) (T : FixedTrace F) :
    List (Merkle.Matrix K) :=
  (List.range sys.circuits.size).filterMap fun ci =>
    if (sys.preprocessedIndices.getD ci none).isNone then none
    else some (fixedMatrixZk M sys.fri.logBlowup T ci
      (sys.circuits.getD ci default).preprocessedWidth)

/-- The real matrices over the base field: entrywise preimages of `fixedMatsZk`. -/
noncomputable def fixedMatsZkF (M : StarkModel F EF K) (sys : System F D) (T : FixedTrace F) :
    List (Merkle.Matrix F) :=
  (fixedMatsZk M sys T).map (matrixMap (baseOf M))

/-- Every entry of the matrix of a fixed trace is a base-field value. -/
theorem fixedMatrixZk_row_mem (M : StarkModel F EF K) (lb : ℕ) (T : FixedTrace F)
    (ci width j : ℕ) :
    ∀ x ∈ ((fixedMatrixZk M lb T ci width).row j).toList, x ∈ Set.range M.base.toModel := by
  intro x hx
  simp only [fixedMatrixZk, Array.toList_ofFn, List.mem_ofFn] at hx
  obtain ⟨c, rfl⟩ := hx
  refine mem_baseField.mp (eval_interpolate_mem (baseField M) (fun r _ => ?_)
    (fun r _ => ⟨_, rfl⟩) ?_)
  · exact (baseField M).pow_mem ⟨_, rfl⟩ r
  · exact (baseField M).mul_mem ⟨_, rfl⟩ ((baseField M).pow_mem ⟨_, rfl⟩ _)

/-- A real matrix of the salted tree is the matrix of a circuit with a fixed trace. -/
theorem mem_fixedMatsZk {M : StarkModel F EF K} {sys : System F D} {T : FixedTrace F}
    {mat : Merkle.Matrix K} (h : mat ∈ fixedMatsZk M sys T) :
    ∃ ci, mat = fixedMatrixZk M sys.fri.logBlowup T ci
      (sys.circuits.getD ci default).preprocessedWidth := by
  obtain ⟨ci, -, hci⟩ := List.mem_filterMap.mp h
  split at hci
  · cases hci
  · exact ⟨ci, (Option.some.inj hci).symm⟩

/-- **The base-field real matrices read, in `K`, as the field-level ones.** -/
theorem map_fixedMatsZkF (M : StarkModel F EF K) (sys : System F D) (T : FixedTrace F) :
    (fixedMatsZkF M sys T).map (matrixMap M.base.toModel) = fixedMatsZk M sys T := by
  rw [fixedMatsZkF, List.map_map]
  conv_rhs => rw [← List.map_id (fixedMatsZk M sys T)]
  refine List.map_congr_left fun mat hmat => ?_
  obtain ⟨ci, rfl⟩ := mem_fixedMatsZk hmat
  exact matrixMap_matrixMap fun j x hx =>
    @Function.invFun_eq F K ⟨0⟩ M.base.toModel x (fixedMatrixZk_row_mem M _ T ci _ j x hx)

/-- Sending the entries through a map keeps the dimensions. -/
theorem dimsOf_map_matrixMap {α β : Type} (g : α → β) (ms : List (Merkle.Matrix α)) :
    dimsOf (ms.map (matrixMap g)) = dimsOf ms := by
  unfold dimsOf
  rw [List.map_map]
  rfl

theorem dimsOf_fixedMatsZkF (M : StarkModel F EF K) (sys : System F D) (T : FixedTrace F) :
    dimsOf (fixedMatsZkF M sys T) = dimsOf (fixedMatsZk M sys T) :=
  dimsOf_map_matrixMap _ _

/-- The dimensions of a concatenation. -/
theorem dimsOf_append {α : Type} (a b : List (Merkle.Matrix α)) :
    dimsOf (a ++ b) = dimsOf a ++ dimsOf b := by
  apply Array.toList_inj.mp
  rw [Array.toList_append, toList_dimsOf, toList_dimsOf, toList_dimsOf, List.map_append]

/-! ### Positions -/

/-- Filtering the indices below `n` keeps as many as `g` keeps. -/
private theorem length_filterMap_rangeZk {β : Type} (g : ℕ → Option β) (P : ℕ → Bool)
    (hg : ∀ c, (g c).isSome = P c) :
    ∀ n, ((List.range n).filterMap g).length = ((List.range n).filter P).length
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ, List.filterMap_append, List.filter_append, List.length_append,
      List.length_append, length_filterMap_rangeZk g P hg n]
    congr 1
    cases hgn : g n with
    | none =>
      have hP : P n = false := by rw [← hg, hgn]; rfl
      simp [hgn, hP]
    | some b =>
      have hP : P n = true := by rw [← hg, hgn]; rfl
      simp [hgn, hP]

/-- The entry of index `#{c < ci | P c}` of the indices below `n` that `g` keeps is the one of
`ci`, for `ci < n` with `P ci`. -/
private theorem getElem?_filterMap_rangeZk {β : Type} (g : ℕ → Option β) (P : ℕ → Bool)
    (hg : ∀ c, (g c).isSome = P c) {ci : ℕ} (hP : P ci = true) :
    ∀ n, ci < n → ((List.range n).filterMap g)[((List.range ci).filter P).length]? = g ci
  | 0, h => absurd h (Nat.not_lt_zero _)
  | n + 1, h => by
    rw [List.range_succ, List.filterMap_append]
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with hlt | rfl
    · have ih := getElem?_filterMap_rangeZk g P hg hP n hlt
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp ((hg ci).trans hP)
      rw [hb] at ih
      rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp ih).1, ih, hb]
    · rw [← length_filterMap_rangeZk g P hg ci, List.getElem?_append_right le_rfl, Nat.sub_self]
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp ((hg ci).trans hP)
      simp [hb]

/-- **The real matrix of a circuit with a fixed trace sits at its rank.** -/
theorem getElem?_fixedMatsZk {M : StarkModel F EF K} {sys : System F D} {T : FixedTrace F}
    {ci : ℕ} (hci : ci < sys.circuits.size)
    (hfix : (sys.preprocessedIndices.getD ci none).isSome) :
    (fixedMatsZk M sys T)[fixedRank sys ci]? =
      some (fixedMatrixZk M sys.fri.logBlowup T ci
        (sys.circuits.getD ci default).preprocessedWidth) := by
  have hg : ∀ c, (if (sys.preprocessedIndices.getD c none).isNone then none
      else some (fixedMatrixZk M sys.fri.logBlowup T c
        (sys.circuits.getD c default).preprocessedWidth)).isSome =
      (sys.preprocessedIndices.getD c none).isSome := by
    intro c
    cases sys.preprocessedIndices.getD c none <;> rfl
  have h := getElem?_filterMap_rangeZk _ _ hg hfix _ hci
  rw [fixedMatsZk, fixedRank, h]
  have hnone : (sys.preprocessedIndices.getD ci none).isNone = false := by
    revert hfix
    cases sys.preprocessedIndices.getD ci none <;> simp
  rw [hnone]
  rfl

/-- **The dimensions the hiding verifier reads for the fixed batch** are those of the real
matrices of the salted tree, when the traces pass the shape check and every active circuit with a
fixed trace has the height of its fixed trace. -/
theorem batchDims_zkFixedShapes (M : StarkModel F EF K) {sys : System F D} {T : FixedTrace F}
    (hT : fixedTraceOkZk sys T = true) {active : Array Bool} {logDegrees : Array ℕ}
    (hheights : ∀ q ∈ (activeIndices active).zipIdx,
      (sys.circuits.getD q.1 default).preprocessedHeight = 0 ∨
        2 ^ logDegrees.getD q.2 0 = (sys.circuits.getD q.1 default).preprocessedHeight) :
    batchDims sys.fri.logBlowup (zkFixedShapes sys (activeIndices active) logDegrees) =
      dimsOf (fixedMatsZk M sys T) := by
  unfold batchDims dimsOf zkFixedShapes fixedMatsZk
  rw [List.map_filterMap, List.map_filterMap]
  congr 1
  refine List.filterMap_congr rfl fun ci _ => ?_
  by_cases hnone : (sys.preprocessedIndices.getD ci none).isNone = true
  · simp only [hnone, ↓reduceIte, Option.map_none]
  · have hfix : (sys.preprocessedIndices.getD ci none).isSome = true := by
      revert hnone
      cases sys.preprocessedIndices.getD ci none <;> simp
    obtain ⟨-, hph, -, hrows⟩ := fixedTraceOkZk_spec hT hfix
    simp only [hnone, Bool.false_eq_true, ↓reduceIte, Option.map_some]
    have hlog : fixedLog T ci = Nat.log2 (sys.circuits.getD ci default).preprocessedHeight := by
      rw [fixedLog, hrows]
    cases hidx : (activeIndices active).idxOf? ci with
    | none =>
      simp only [fixedMatrixZk, hlog]
      rfl
    | some pos =>
      simp only [fixedMatrixZk, hlog]
      rcases hheights _ (mem_zipIdx_of_idxOf? hidx) with h0 | h2
      · rw [h0] at hph
        simp at hph
      · rw [← h2, Nat.log2_two_pow]
        rfl

end Matrices

/-! ## Rows hashed through an expansion of their entries -/

section FlatRel

variable {α β D : Type}

/-- Two matrices of the same height, every row of the second the expansion through `G` of the row
of the first. -/
def FlatRel (G : α → Array β) (a : Merkle.Matrix α) (b : Merkle.Matrix β) : Prop :=
  a.logHeight = b.logHeight ∧ ∀ i, (a.row i).flatMap G = b.row i

theorem maxLogHeight_of_flatRel {G : α → Array β} :
    ∀ {ms : List (Merkle.Matrix α)} {ms' : List (Merkle.Matrix β)},
      List.Forall₂ (FlatRel G) ms ms' →
        maxLogHeight (dimsOf ms).toList = maxLogHeight (dimsOf ms').toList
  | [], [], .nil => rfl
  | _ :: ms, _ :: ms', .cons h hs => by
    have ih := maxLogHeight_of_flatRel hs
    rw [toList_dimsOf, toList_dimsOf] at ih ⊢
    simp only [List.map_cons, maxLogHeight, h.1, ih]

theorem any_of_flatRel {G : α → Array β} (h : ℕ) :
    ∀ {ms : List (Merkle.Matrix α)} {ms' : List (Merkle.Matrix β)},
      List.Forall₂ (FlatRel G) ms ms' →
        (ms'.any fun M => decide (M.logHeight = h)) = ms.any fun M => decide (M.logHeight = h)
  | [], [], .nil => rfl
  | _ :: _, _ :: _, .cons hr hs => by
    simp only [List.any_cons, hr.1, any_of_flatRel h hs]

theorem groupAt_of_flatRel {G : α → Array β} (h j : ℕ) :
    ∀ {ms : List (Merkle.Matrix α)} {ms' : List (Merkle.Matrix β)},
      List.Forall₂ (FlatRel G) ms ms' →
        Tree.groupAt ms' h j = (Tree.groupAt ms h j).flatMap fun x => (G x).toList
  | [], [], .nil => rfl
  | a :: _, b :: _, .cons hr hs => by
    have ih := groupAt_of_flatRel h j hs
    unfold Tree.groupAt at ih ⊢
    rw [List.filter_cons, List.filter_cons, hr.1]
    split
    · rw [List.flatMap_cons, List.flatMap_cons, ih, List.flatMap_append, ← hr.2 j,
        Array.toList_flatMap]
    · exact ih

/-- **A hasher that hashes a row as the concatenation of the expansions `G x` of its entries
computes, on matrices, the root of the hasher of the expanded rows** over matrices of the same
heights whose rows are the expanded rows. -/
theorem root_flatMapHasher (G : α → Array β) (H : MerkleHasher β D) (H' : MerkleHasher α D)
    (hrows : ∀ xs, H'.hashRows xs = H.hashRows (xs.flatMap G))
    (hcomp : ∀ a b, H'.compress a b = H.compress a b) {ms : List (Merkle.Matrix α)}
    {ms' : List (Merkle.Matrix β)} (hrel : List.Forall₂ (FlatRel G) ms ms') :
    Merkle.root H' ms = Merkle.root H ms' := by
  have hrow : ∀ h j, H'.hashRows (Tree.groupAt ms h j).toArray =
      H.hashRows (Tree.groupAt ms' h j).toArray := fun h j => by
    rw [hrows, groupAt_of_flatRel h j hrel]
    congr 1
    apply Array.toList_inj.mp
    simp
  have key : ∀ dist h j, Tree.nodeFrom H' ms dist h j = Tree.nodeFrom H ms' dist h j := by
    intro dist
    induction dist with
    | zero => intro h j; rw [Tree.nodeFrom, Tree.nodeFrom, hrow]
    | succ dist ih =>
      intro h j
      rw [Tree.nodeFrom, Tree.nodeFrom, ih, ih, hcomp]
      unfold Tree.injectAt
      rw [any_of_flatRel h hrel]
      split_ifs
      · rw [hcomp, hrow]
      · rfl
  unfold Merkle.root node
  rw [maxLogHeight_of_flatRel hrel]
  exact key _ 0 0

end FlatRel

/-! ## The salted tree -/

section Tree

variable {F EF D K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Field K]

/-- **The salt matrices of a salted tree over `K`**: one matrix of width `sw` per height group of
`dims`, tallest first (`saltGroups`), whose row `j` in the group of `2 ^ h` rows is the values of
`σ h j`. -/
def saltMatsZk {sw : ℕ} (σ : ℕ → ℕ → Vector K sw) (dims : Array Dimensions) :
    List (Merkle.Matrix K) :=
  (saltGroups dims.toList).map fun h =>
    ({ logHeight := h, width := sw, row := fun j => (σ h j).toArray } : Merkle.Matrix K)

/-- **The salted tree of the fixed traces over `K`**: the real matrices, then the salt matrices of
their height groups. -/
noncomputable def fixedTreeZk (M : StarkModel F EF K) (sys : System F D) (T : FixedTrace F)
    {sw : ℕ} (σ : ℕ → ℕ → Vector K sw) : List (Merkle.Matrix K) :=
  fixedMatsZk M sys T ++ saltMatsZk σ (dimsOf (fixedMatsZk M sys T))

omit [Field K] in
theorem dimsOf_saltMatsZk {sw : ℕ} (σ : ℕ → ℕ → Vector K sw) (dims : Array Dimensions) :
    dimsOf (saltMatsZk σ dims) = saltDims sw dims := by
  unfold dimsOf saltMatsZk saltDims
  rw [List.map_map]
  rfl

/-- **The salted tree has the salted dimensions of the real matrices.** -/
theorem dimsOf_fixedTreeZk (M : StarkModel F EF K) (sys : System F D) (T : FixedTrace F)
    {sw : ℕ} (σ : ℕ → ℕ → Vector K sw) :
    dimsOf (fixedTreeZk M sys T σ) = dimsZk sw (dimsOf (fixedMatsZk M sys T)) := by
  rw [fixedTreeZk, dimsOf_append, dimsOf_saltMatsZk, dimsZk]

/-- The salt matrices do not change the depth of the tree. -/
theorem maxLogHeight_fixedTreeZk (M : StarkModel F EF K) (sys : System F D) (T : FixedTrace F)
    {sw : ℕ} (σ : ℕ → ℕ → Vector K sw) :
    maxLogHeight (dimsOf (fixedTreeZk M sys T σ)).toList =
      maxLogHeight (dimsOf (fixedMatsZk M sys T)).toList := by
  rw [dimsOf_fixedTreeZk, maxLogHeight_dimsZk sw]

/-- Every row of a matrix of the salted tree has the width of the matrix. -/
theorem size_row_fixedTreeZk {M : StarkModel F EF K} {sys : System F D} {T : FixedTrace F}
    {sw : ℕ} {σ : ℕ → ℕ → Vector K sw} :
    ∀ mat ∈ fixedTreeZk M sys T σ, ∀ i < 2 ^ mat.logHeight, (mat.row i).size = mat.width := by
  intro mat hmat i _
  unfold fixedTreeZk at hmat
  rcases List.mem_append.mp hmat with h | h
  · obtain ⟨ci, rfl⟩ := mem_fixedMatsZk h
    simp only [fixedMatrixZk, Array.size_ofFn]
  · unfold saltMatsZk at h
    obtain ⟨g, -, rfl⟩ := List.mem_map.mp h
    simp

/-- The real matrix of a circuit with a fixed trace sits at its rank in the salted tree. -/
theorem getElem?_fixedTreeZk {M : StarkModel F EF K} {sys : System F D} {T : FixedTrace F}
    {sw : ℕ} {σ : ℕ → ℕ → Vector K sw} {ci : ℕ} (hci : ci < sys.circuits.size)
    (hfix : (sys.preprocessedIndices.getD ci none).isSome) :
    (fixedTreeZk M sys T σ)[fixedRank sys ci]? =
      some (fixedMatrixZk M sys.fri.logBlowup T ci
        (sys.circuits.getD ci default).preprocessedWidth) := by
  have hget := getElem?_fixedMatsZk (M := M) (T := T) hci hfix
  rw [fixedTreeZk, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hget).1, hget]

/-! ### The salted tree over the base field and the salts -/

variable {S : Type}

/-- The salt matrices of a salted tree over `F ⊕ S`: as `saltMatsZk`, the salt of row `j` in the
group of `2 ^ h` rows being `salt h j`. -/
def saltMatsS (salt : ℕ → ℕ → S) (dims : Array Dimensions) : List (Merkle.Matrix (F ⊕ S)) :=
  (saltGroups dims.toList).map fun h =>
    ({ logHeight := h, width := 1, row := fun j => #[Sum.inr (salt h j)] } :
      Merkle.Matrix (F ⊕ S))

/-- **The salted tree of the fixed traces over `F ⊕ S`**, as the leaves of the hiding commitment
scheme read it: real entries of the base field, then one salt per row. -/
noncomputable def fixedTreeZkS (M : StarkModel F EF K) (sys : System F D) (T : FixedTrace F)
    (salt : ℕ → ℕ → S) : List (Merkle.Matrix (F ⊕ S)) :=
  (fixedMatsZkF M sys T).map (matrixMap Sum.inl) ++ saltMatsS salt (dimsOf (fixedMatsZkF M sys T))

/-- **The salted tree over `F ⊕ S`, every entry expanded in `K` (a base-field value to itself, a
salt to its `sw` values `ι s`), is the salted tree over `K` with the salts `ι (salt h j)`**: the
matrices have the same heights, and every row of the second is the expansion of the row of the
first. -/
theorem flatRel_fixedTreeZkS (M : StarkModel F EF K) (sys : System F D) (T : FixedTrace F)
    {sw : ℕ} (ι : S → Vector K sw) (salt : ℕ → ℕ → S) :
    List.Forall₂ (FlatRel (Sum.elim (fun x => #[M.base.toModel x]) fun s => (ι s).toArray))
      (fixedTreeZkS M sys T salt) (fixedTreeZk M sys T (fun h j => ι (salt h j))) := by
  unfold fixedTreeZkS fixedTreeZk
  rw [dimsOf_fixedMatsZkF]
  refine List.rel_append ?_ ?_
  · conv_rhs => rw [← map_fixedMatsZkF M sys T]
    rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
    intro m _
    refine ⟨rfl, fun i => ?_⟩
    apply Array.toList_inj.mp
    have key : ∀ l : List F, l.flatMap (fun a => [M.base.toModel a]) = l.map M.base.toModel :=
      fun l => by induction l <;> simp_all
    simp [matrixMap, List.flatMap_map, key]
  · unfold saltMatsS saltMatsZk
    rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
    intro h _
    exact ⟨rfl, fun i => by simp⟩

/-- The salted tree over `F ⊕ S` has the dimensions of the salted tree over `K`. -/
theorem maxLogHeight_fixedTreeZkS (M : StarkModel F EF K) (sys : System F D) (T : FixedTrace F)
    (salt : ℕ → ℕ → S) :
    maxLogHeight (dimsOf (fixedTreeZkS M sys T salt)).toList =
      maxLogHeight (dimsOf (fixedMatsZk M sys T)).toList := by
  rw [maxLogHeight_of_flatRel (flatRel_fixedTreeZkS M sys T (sw := 0) (fun _ => #v[]) salt),
    maxLogHeight_fixedTreeZk]

/-- The group row of a list of matrices of pairwise distinct heights `mk g`, `g ∈ gs`, at a height
`h ∈ gs` is the row of `mk h`. -/
theorem groupAt_map_of_nodup {α : Type} (mk : ℕ → Merkle.Matrix α)
    (hmk : ∀ g, (mk g).logHeight = g) (j : ℕ) :
    ∀ (gs : List ℕ) (h : ℕ), gs.Nodup → h ∈ gs →
      Tree.groupAt (gs.map mk) h j = ((mk h).row j).toList
  | [], _, _, hm => by simp at hm
  | g :: gs, h, hnd, hm => by
    obtain ⟨hg, hnd'⟩ := List.nodup_cons.mp hnd
    have hrest : ∀ {h' : ℕ}, h' ∉ gs → Tree.groupAt (gs.map mk) h' j = [] := by
      intro h' hn
      have hfil : List.filter (fun M : Merkle.Matrix α => decide (M.logHeight = h'))
          (List.map mk gs) = [] := by
        refine List.filter_eq_nil_iff.mpr fun M hM hMh => ?_
        obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hM
        exact hn ((hmk g').symm.trans (of_decide_eq_true hMh) ▸ hg')
      unfold Tree.groupAt
      rw [hfil]
      rfl
    by_cases hgh : g = h
    · have hr := hrest (hgh ▸ hg)
      unfold Tree.groupAt at hr ⊢
      rw [List.map_cons, List.filter_cons, ite_eq_left (decide_eq_true ((hmk g).trans hgh)),
        List.flatMap_cons, hr, List.append_nil, hgh]
    · have hm' : h ∈ gs := (List.mem_cons.mp hm).resolve_left (Ne.symm hgh)
      have hr := groupAt_map_of_nodup mk hmk j gs h hnd' hm'
      unfold Tree.groupAt at hr ⊢
      rw [List.map_cons, List.filter_cons,
        ite_eq_right (fun hc => hgh ((hmk g).symm.trans (of_decide_eq_true hc))), hr]

/-- The height groups of a batch are distinct. -/
theorem nodup_saltGroups (dims : List Dimensions) : (saltGroups dims).Nodup :=
  (List.nodup_reverse.mpr List.nodup_range).filter _

/-- A height of the salted tree over `F ⊕ S` is a height group of its real matrices. -/
theorem mem_saltGroups_of_any {M : StarkModel F EF K} {sys : System F D} {T : FixedTrace F}
    {salt : ℕ → ℕ → S} {h : ℕ}
    (hany : ((fixedTreeZkS M sys T salt).any fun N => decide (N.logHeight = h)) = true) :
    h ∈ saltGroups (dimsOf (fixedMatsZkF M sys T)).toList := by
  obtain ⟨N, hN, hNh⟩ := List.any_eq_true.mp hany
  simp only [decide_eq_true_eq] at hNh
  unfold fixedTreeZkS at hN
  rcases List.mem_append.mp hN with hN | hN
  · obtain ⟨N', hN', rfl⟩ := List.mem_map.mp hN
    have hN'h : N'.logHeight = h := hNh
    unfold saltGroups
    refine List.mem_filter.mpr ⟨List.mem_reverse.mpr (List.mem_range.mpr ?_), ?_⟩
    · have := logHeight_le_maxLogHeight hN'
      omega
    · unfold Merkle.hasHeight
      rw [toList_dimsOf, List.any_map]
      exact List.any_eq_true.mpr ⟨N', hN', by simp [hN'h]⟩
  · unfold saltMatsS at hN
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hN
    have hgh : g = h := hNh
    rw [← hgh]
    exact hg

/-- The group rows of a concatenation. -/
theorem groupAt_append {α : Type} (a b : List (Merkle.Matrix α)) (h j : ℕ) :
    Tree.groupAt (a ++ b) h j = Tree.groupAt a h j ++ Tree.groupAt b h j := by
  unfold Tree.groupAt
  rw [List.filter_append, List.flatMap_append]

/-- **Every group row of the salted tree over `F ⊕ S` is a row of real entries followed by one
salt.** -/
theorem groupAt_fixedTreeZkS {M : StarkModel F EF K} {sys : System F D} {T : FixedTrace F}
    {salt : ℕ → ℕ → S} {h : ℕ} (j : ℕ)
    (hany : ((fixedTreeZkS M sys T salt).any fun N => decide (N.logHeight = h)) = true) :
    Tree.groupAt (fixedTreeZkS M sys T salt) h j =
      (Tree.groupAt (fixedMatsZkF M sys T) h j).map Sum.inl ++ [Sum.inr (salt h j)] := by
  have hmem := mem_saltGroups_of_any hany
  unfold fixedTreeZkS
  rw [groupAt_append, groupAt_map_matrixMap]
  congr 1
  unfold saltMatsS
  exact groupAt_map_of_nodup _ (fun _ => rfl) j _ _ (nodup_saltGroups _) hmem

end Tree

/-! ## Roots of hashers that agree on the group rows -/

section RootCongr

variable {T D : Type}

/-- **Two hashers that compress alike and hash every group row of a nonempty batch alike give it
the same root.** -/
theorem root_congr_of_groupAt {H H' : MerkleHasher T D} {ms : List (Merkle.Matrix T)}
    (hne : ms ≠ []) (hc : ∀ a b, H.compress a b = H'.compress a b)
    (hr : ∀ h j, (ms.any fun M => decide (M.logHeight = h)) = true →
      H.hashRows (Tree.groupAt ms h j).toArray = H'.hashRows (Tree.groupAt ms h j).toArray) :
    Merkle.root H ms = Merkle.root H' ms := by
  have key : ∀ dist h j, h + dist = maxLogHeight (dimsOf ms).toList →
      Tree.nodeFrom H ms dist h j = Tree.nodeFrom H' ms dist h j := by
    intro dist
    induction dist with
    | zero =>
      intro h j hh
      rw [Tree.nodeFrom, Tree.nodeFrom]
      refine hr h j ?_
      obtain ⟨M, hM, hMh⟩ := exists_logHeight_eq_maxLogHeight hne
      have hMh' : M.logHeight = h := by omega
      exact List.any_eq_true.mpr ⟨M, hM, by simp [hMh']⟩
    | succ dist ih =>
      intro h j hh
      rw [Tree.nodeFrom, Tree.nodeFrom, ih (h + 1) (2 * j) (by omega),
        ih (h + 1) (2 * j + 1) (by omega), hc]
      unfold Tree.injectAt
      split_ifs with hany
      · rw [hc, hr h j hany]
      · rfl
  unfold Merkle.root node
  exact key _ 0 0 (by omega)

end RootCongr

/-! ## The fixed coordinates of the hiding ball -/

section Ball

variable {F EF D K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Field K] [DecidableEq K]

omit [FieldOps F] [TwoAdicOps F] in
/-- The circuits of the hiding check have the fixed-trace widths of the system. -/
theorem getD_hidingView_preprocessedWidth (sys : System F D) (ci : ℕ) :
    (sys.hidingView.circuits.getD ci default).preprocessedWidth =
      (sys.circuits.getD ci default).preprocessedWidth := by
  rcases lt_or_ge ci sys.circuits.size with hlt | hge
  · have h : sys.hidingView.circuits.getD ci default =
        (sys.circuits.getD ci default).hidingView := by
      simp [System.hidingView, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hlt]
    rw [h]
    rfl
  · have h : sys.hidingView.circuits.getD ci default = default := by
      simp [System.hidingView, Array.getD_eq_getD_getElem?,
        Array.getElem?_eq_none (show sys.circuits.size ≤ ci from hge)]
    have h' : sys.circuits.getD ci default = default := by
      simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none hge]
    rw [h, h']

omit [DecidableEq K] in
/-- The generator of the subgroup of order `2 ^ h` is the `2 ^ (H - h)`-th power of the generator
of the subgroup of order `2 ^ H`, for `h ≤ H` and a height `H` that exists in the field. -/
theorem StarkModel.gen_pow_two_pow_subZk (M : StarkModel F EF K) {H h : ℕ}
    (hH : H ≤ TwoAdicOps.twoAdicity (F := F)) (hh : h ≤ H) :
    M.gen H ^ 2 ^ (H - h) = M.gen h :=
  (Domain.generator_eq_pow (g := M.gen) (fun h' hh' => M.generator_sq h' (hh'.trans_le hH))
    hh).symm

/-- **The pullback map lands in the coset.** For `h ≤ H` and a height `H` that exists in the
field, `M.shift * a ^ 2 ^ (H - h)` lies in the coset of `2 ^ h` points for every `a` of the
subgroup of order `2 ^ H`. -/
theorem shift_mul_pow_mem_cosetZk (M : StarkModel F EF K) {H h : ℕ}
    (hH : H ≤ TwoAdicOps.twoAdicity (F := F)) (hh : h ≤ H) {a : K} (ha : a ∈ M.subgroup H) :
    M.shift * a ^ 2 ^ (H - h) ∈ M.coset h := by
  obtain ⟨m, -, rfl⟩ := Finset.mem_image.mp ha
  have hprim : IsPrimitiveRoot (M.gen h) (2 ^ h) := M.generator h (hh.trans hH)
  refine Finset.mem_image.mpr ⟨m % 2 ^ h, Finset.mem_range.mpr (Nat.mod_lt _ (by positivity)), ?_⟩
  rw [pow_zero, pow_one, ← pow_mul, mul_comm m, pow_mul, M.gen_pow_two_pow_subZk hH hh]
  conv_rhs => rw [← Nat.mod_add_div m (2 ^ h), pow_add, pow_mul, hprim.pow_eq_one, one_pow,
    mul_one]

/-- **The committed fixed word of a hiding proof is the low-degree extension of the
interpolant.** Under the commitment of the key, with the salted tree of the fixed traces known to
a collision-free log, the committed word of a fixed column `col` of an active circuit `p` with a
fixed trace, read through `unsaltCom`, takes at every point of the coset of twice its height the
value of the interpolant of column `col`. -/
theorem circWordZk_fixed_eq_eval_fixedInterp {Msg : Type u} {Chal : ℕ → Type}
    [DecidableEq (SpongeQuery Msg D (HashQuery K D))] [Inhabited D] {M : StarkModel F EF K}
    {sys : System F D} {prm : HidingParams} {T : FixedTrace F} {sw : ℕ} {σ : ℕ → ℕ → Vector K sw}
    {l : Log (SpongeMerkleAnswer Msg Chal K D)} {d : D}
    {active : Array Bool} {logDegrees : Array ℕ} {stage1 stage2 quot : D}
    (hcommit : sys.preprocessedCommit = some d) (hT : fixedTraceOkZk sys T = true)
    (hknown : TreeKnown l d (fixedTreeZk M sys T σ)) (hl : ¬ LogCollision spongeHashObs l)
    (hheights : ∀ q ∈ (activeIndices active).zipIdx,
      (sys.circuits.getD q.1 default).preprocessedHeight = 0 ∨
        2 ^ logDegrees.getD q.2 0 = (sys.circuits.getD q.1 default).preprocessedHeight)
    {p : ℕ × ℕ} (hp : p ∈ (activeIndices active).zipIdx)
    (hfix : (sys.preprocessedIndices.getD p.1 none).isSome) {col : ℕ}
    (hi : col < (sys.circuits.getD p.1 default).preprocessedWidth) :
    ∀ x ∈ M.coset (logDegrees.getD p.2 0 + 1 + sys.fri.logBlowup),
      circWordZk M sys prm (M.baseRows (unsaltCom sw (spongeCommittedRow l))) active logDegrees
        stage1 stage2 quot p col x = (fixedInterp M T p.1 col).eval x := by
  obtain ⟨hci, -, htwo, hrows⟩ := fixedTraceOkZk_spec hT hfix
  set k := logDegrees.getD p.2 0 with hkdef
  set lb := sys.fri.logBlowup with hlb
  have hk : fixedLog T p.1 = k := fixedLog_eq_of_mem_zipIdxZk hT hheights hp hfix
  have hlog : Nat.log2 (sys.circuits.getD p.1 default).preprocessedHeight = k := by
    rw [← hk, fixedLog, hrows]
  have hkt : k + 1 + lb ≤ TwoAdicOps.twoAdicity (F := F) := by
    rw [hlog] at htwo
    omega
  set mat := fixedMatrixZk M lb T p.1 (sys.circuits.getD p.1 default).preprocessedWidth with hmat
  have hget := getElem?_fixedTreeZk (M := M) (T := T) (σ := σ) hci hfix
  have hlt : fixedRank sys p.1 < (fixedTreeZk M sys T σ).length :=
    (List.getElem?_eq_some_iff.mp hget).1
  have hgetE : (fixedTreeZk M sys T σ)[fixedRank sys p.1] = mat :=
    Option.some.inj ((List.getElem?_eq_getElem hlt).symm.trans hget)
  have hrow : ∀ j < 2 ^ (k + 1 + lb),
      M.baseRows (unsaltCom sw (spongeCommittedRow l)) d (dimsOf (fixedMatsZk M sys T))
        (fixedRank sys p.1) j = some (mat.row j) := by
    intro j hj
    have hj' : j < 2 ^ (fixedTreeZk M sys T σ)[fixedRank sys p.1].logHeight := by
      rw [hgetE, hmat]
      simp only [fixedMatrixZk, hk]
      exact hj
    have h := spongeCommittedRow_of_treeKnown hl hknown size_row_fixedTreeZk hlt hj'
    rw [hgetE, dimsOf_fixedTreeZk] at h
    unfold StarkModel.baseRows
    rw [unsaltCom_apply, h, Option.bind_some]
    split_ifs with hc
    · rfl
    · exact absurd (fixedMatrixZk_row_mem M lb T p.1 _ j) hc
  have hdims : batchDims lb ((hidingShape sys M.extData.d prm active logDegrees).getD 3 []) =
      dimsOf (fixedMatsZk M sys T) := by
    rw [hidingShape, hcommit]
    exact batchDims_zkFixedShapes M hT hheights
  intro x hx
  obtain ⟨j, hj, rfl⟩ := exists_cosetPoint_of_mem_coset M hx
  unfold circWordZk
  simp only [getD_hidingView_preprocessedWidth, hi, ↓reduceIte, hcommit]
  rw [← hlb, ← hkdef, hdims, StarkModel.colWord,
    Compiled.ofIndexed_apply (cosetPoint_inj M hkt) _ hj, hrow j hj]
  have hi' := hi
  rw [Array.getD_eq_getD_getElem?] at hi'
  simp only [Compiled.entry, Option.getD_some, hmat, fixedMatrixZk, hk,
    Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
  simp only [dite_eq_left hi', Option.getD_some]

/-- **The fixed coordinates of the hiding ball are the interpolants of the fixed traces.**

Let the key commit to its fixed traces under `d`, let the fixed traces `T` pass the shape check of
a hiding key, let the salted tree of their low-degree extensions be known to the sponge log `l`
with root `d` (with any salts), and let `l` have no hash collision. Let every active circuit with a
fixed trace have the height of its fixed trace (`shapeOkZk`), let the top height `H` of the hiding
shape exist in the field, and let `1 < θ * 2 ^ lb`. Then every tuple `U` of the shard-wide hiding
ball, under the base-field rows committed in `l` read through `unsaltCom`, has as coordinate `j`
of every active circuit `i` with a fixed trace the interpolant of column `j` of the fixed trace of
that circuit, for every `j` below the width of the fixed trace. -/
theorem inShardBallZk_fixed_eq_fixedInterp {Msg : Type u} {Chal : ℕ → Type}
    [DecidableEq (SpongeQuery Msg D (HashQuery K D))] [Inhabited D] {M : StarkModel F EF K}
    {sys : System F D} {prm : HidingParams} {T : FixedTrace F} {sw : ℕ} {σ : ℕ → ℕ → Vector K sw}
    {l : Log (SpongeMerkleAnswer Msg Chal K D)} {d : D}
    {active : Array Bool} {logDegrees : Array ℕ} {stage1 stage2 quot : D} {θ : ℝ}
    {W : Circuit F → ℕ}
    (hcommit : sys.preprocessedCommit = some d) (hT : fixedTraceOkZk sys T = true)
    (hknown : TreeKnown l d (fixedTreeZk M sys T σ)) (hl : ¬ LogCollision spongeHashObs l)
    (hheights : ∀ q ∈ (activeIndices active).zipIdx,
      (sys.circuits.getD q.1 default).preprocessedHeight = 0 ∨
        2 ^ logDegrees.getD q.2 0 = (sys.circuits.getD q.1 default).preprocessedHeight)
    (htwo : logMaxHeight sys.fri.logBlowup (hidingShape sys M.extData.d prm active logDegrees) ≤
      TwoAdicOps.twoAdicity (F := F))
    (hθ : 1 < θ * 2 ^ sys.fri.logBlowup) {U : ShardTuple sys active W K}
    (hU : InShardBallZk M sys prm (M.baseRows (unsaltCom sw (spongeCommittedRow l))) active
      logDegrees stage1 stage2 quot θ W U)
    (i : Fin (activeIndices active).length)
    (hfix : (sys.preprocessedIndices.getD (activeIndices active)[i] none).isSome)
    (j : Fin (W (sys.circuits.getD (activeIndices active)[i] default)))
    (hj : (j : ℕ) < (sys.circuits.getD (activeIndices active)[i] default).preprocessedWidth) :
    U i j = fixedInterp M T (activeIndices active)[i] j := by
  have hp := getElem_mem_zipIdx (activeIndices active) i
  obtain ⟨hdeg, A, hAsub, hcard, hagree⟩ := hU
  set lb := sys.fri.logBlowup with hlb
  set H := logMaxHeight lb (hidingShape sys M.extData.d prm active logDegrees) with hHdef
  set k := logDegrees.getD i.val 0 with hkdef
  have hkH : k + 1 + lb ≤ H :=
    height_le_logMaxHeight_of_memZk (prm := prm) (d := M.extData.d) hp
  set gap := H - (k + 1 + lb) with hgap
  have hk : fixedLog T (activeIndices active)[i] = k :=
    fixedLog_eq_of_mem_zipIdxZk hT hheights hp hfix
  have hkt : k + 1 + lb ≤ TwoAdicOps.twoAdicity (F := F) := hkH.trans htwo
  have hdegI := degree_fixedInterp_lt M T (activeIndices active)[i] j (by rw [hk]; omega)
  rw [hk] at hdegI
  have hsum : k + 1 + gap = H - lb := by omega
  -- the agreement set is larger than the degree of the pullbacks
  rw [M.card_subgroup htwo] at hcard
  have hAcard : 2 ^ (H - lb) + 1 ≤ A.card := by
    have h1 : ((2 ^ (H - lb) : ℕ) : ℝ) < A.card := by
      have h2 : ((2 : ℝ) ^ H) = (2 : ℝ) ^ (H - lb) * 2 ^ lb := by
        rw [← pow_add, Nat.sub_add_cancel (by omega : lb ≤ H)]
      push_cast at hcard ⊢
      rw [h2] at hcard
      have h3 : (2 : ℝ) ^ (H - lb) < θ * ((2 : ℝ) ^ (H - lb) * 2 ^ lb) := by
        have hpos : (0 : ℝ) < 2 ^ (H - lb) := by positivity
        nlinarith
      linarith
    exact_mod_cast h1
  -- the pullbacks of the coordinate and of the interpolant agree on the agreement set
  apply comp_C_mul_X_pow_injective (s := M.shift) M.shift_ne (Nat.one_le_two_pow (n := gap))
  refine Polynomial.eq_of_degree_sub_lt_of_eval_finset_eq A ?_ fun a ha => ?_
  · rw [← sub_comp]
    have hlt : ((2 ^ k : ℕ) : WithBot ℕ) < ((2 ^ (k + 1) + 1 : ℕ) : WithBot ℕ) := by
      exact_mod_cast Nat.lt_succ_of_le (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k))
    have hΔ : (U i j - fixedInterp M T (activeIndices active)[i] j).degree <
        (2 ^ (k + 1) + 1 : ℕ) :=
      (degree_sub_le _ _).trans_lt (max_lt (hdeg i j) (hdegI.trans hlt))
    calc ((U i j - fixedInterp M T (activeIndices active)[i] j).comp
          (C M.shift * X ^ 2 ^ gap)).degree
        < (2 ^ (k + 1 + gap) + 1 : ℕ) := degree_comp_C_mul_X_pow_lt hΔ
      _ ≤ (A.card : WithBot ℕ) := by rw [hsum]; exact_mod_cast hAcard
  · have hx : M.shift * a ^ 2 ^ gap ∈ M.coset (k + 1 + lb) :=
      shift_mul_pow_mem_cosetZk M htwo hkH (hAsub ha)
    have h : circWordZk M sys prm (M.baseRows (unsaltCom sw (spongeCommittedRow l))) active
        logDegrees stage1 stage2 quot ((activeIndices active)[i], i.val) j
        (M.shift * a ^ 2 ^ gap) = (U i j).eval (M.shift * a ^ 2 ^ gap) := hagree a ha i j
    rw [eval_comp, eval_comp, eval_mul, eval_C, eval_pow, eval_X, ← h,
      circWordZk_fixed_eq_eval_fixedInterp hcommit hT hknown hl hheights hp hfix hj _ hx]

end Ball

end Cryptix.CertiFRI.Exec.Stark

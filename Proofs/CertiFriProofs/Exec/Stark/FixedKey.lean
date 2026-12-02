import CertiFriProofs.Exec.Stark.JohnsonBall
import CertiFriProofs.Merkle.Tree
import CertiFriProofs.Theory.Oracle.SpongeCommitted
import CertiFriProofs.Theory.Domain.Bits

/-!
# The fixed traces of a key, and the Johnson balls they pin

The verifying key of a system carries a commitment `sys.preprocessedCommit` to its fixed
(preprocessed) traces. The Johnson ball of an active circuit (`InBall`,
`Exec/Stark/JohnsonBall.lean`) reads the fixed columns as the words committed under that root,
and nothing in the ball ties these words to the fixed traces the key was generated from. This file
proves the tie in the random-oracle model: when the Merkle tree of the low-degree extension of a
fixed trace `T` is evaluated by the hash log and the log has no collision, every tuple of the
Johnson ball has as fixed coordinates exactly the interpolants of `T`.

## Contents

* `FixedTrace`, `fixedRows`, `fixedLog`: the fixed traces, one array of rows per circuit.
  `fixedTraceOk`: the executable shape check of a fixed trace against the system.
* `fixedInterp M T ci col`: the polynomial of degree below `2 ^ fixedLog T ci` taking the value
  of row `r` of column `col` at `M.gen (fixedLog T ci) ^ r`, the point of row `r` of the trace
  domain.
* `fixedMatrix`, `fixedMats M sys T`: the field-level matrices of the fixed batch: row `j` of the
  matrix of circuit `ci` holds the values of its interpolants at `M.cosetPoint h j`, the point of
  index `j` of the coset of the committed height `h`. `fixedMatsF`: the same matrices over the
  base field, with `map_fixedMatsF` relating them.
* `batchDims_fixedShapes`: the dimensions the verifier reads for the fixed batch are those of
  `fixedMats`, under the shape check and the height check of `shapeOk`.
* `TreeKnown l d mats`: the hasher of the sponge log `l` evaluates the root of the tree over
  `mats` to the digest `d`. `TreeKnown.mono`: it stays so when the log grows.
  `spongeCommittedRow_of_treeKnown`: without a collision in the log, the rows committed under
  `d` are the rows of the matrices.
* `inBall_fixed_eq_fixedInterp` (**main result**): under the commitment of the key, with the
  tree of the fixed traces known and no collision in the log, every tuple of the Johnson ball of
  an active circuit with a fixed trace has the interpolants of its fixed trace as fixed
  coordinates, as soon as `1 < θ * 2 ^ lb`.

## Assumptions

The hash log has no collision (`¬ LogCollision spongeHashObs l`). The fixed traces pass
`fixedTraceOk`, and each active circuit with a fixed trace has the height of its fixed trace
(`shapeOk` checks `c.preprocessedHeight == 0 || 2 ^ k == c.preprocessedHeight`). The agreement
`θ` exceeds the rate: `1 < θ * 2 ^ lb`.
-/

namespace CertiFri.Exec.Stark

universe u

open CertiFri.Stark CertiFri.Stark.Model CertiFri.Fri CertiFri.Oracle CertiFri.Merkle
  CertiFri.Oracle.MerkleRO Polynomial

/-! ## Fixed traces -/

section Trace

variable {F D : Type} [FieldOps F]

/-- The fixed traces of a system: for each circuit, the rows of its fixed trace, empty when it
has none. -/
abbrev FixedTrace (F : Type) : Type := Array (Array (Array F))

/-- The rows of the fixed trace of circuit `ci`. -/
def fixedRows (T : FixedTrace F) (ci : ℕ) : Array (Array F) := T.getD ci #[]

/-- The log of the number of rows of the fixed trace of circuit `ci`. -/
def fixedLog (T : FixedTrace F) (ci : ℕ) : ℕ := Nat.log2 (fixedRows T ci).size

/-- **The shape check of fixed traces.** There is one fixed trace per circuit; a circuit has a
non-empty one exactly when it has a position under the commitment, and then it has
`preprocessedHeight` rows, a power of two whose coset, blown up, exists in the field, each of
`preprocessedWidth` entries. No circuit beyond the last has a position. -/
def fixedTraceOk [TwoAdicOps F] (sys : System F D) (T : FixedTrace F) : Bool :=
  T.size == sys.circuits.size
    && decide (sys.preprocessedIndices.size ≤ sys.circuits.size)
    && (List.range sys.circuits.size).all fun ci =>
      if (sys.preprocessedIndices.getD ci none).isSome then
        (sys.circuits.getD ci default).preprocessedHeight ==
            2 ^ Nat.log2 (sys.circuits.getD ci default).preprocessedHeight
          && decide (Nat.log2 (sys.circuits.getD ci default).preprocessedHeight +
              sys.fri.logBlowup ≤ TwoAdicOps.twoAdicity (F := F))
          && (fixedRows T ci).size == (sys.circuits.getD ci default).preprocessedHeight
          && (fixedRows T ci).all fun row =>
            row.size == (sys.circuits.getD ci default).preprocessedWidth
      else (fixedRows T ci).isEmpty

/-- What the shape check says of a circuit with a fixed trace. -/
theorem fixedTraceOk_spec [TwoAdicOps F] {sys : System F D} {T : FixedTrace F}
    (hT : fixedTraceOk sys T = true) {ci : ℕ} (hfix : (sys.preprocessedIndices.getD ci none).isSome) :
    ci < sys.circuits.size ∧
      (sys.circuits.getD ci default).preprocessedHeight =
        2 ^ Nat.log2 (sys.circuits.getD ci default).preprocessedHeight ∧
      Nat.log2 (sys.circuits.getD ci default).preprocessedHeight + sys.fri.logBlowup ≤
        TwoAdicOps.twoAdicity (F := F) ∧
      (fixedRows T ci).size = (sys.circuits.getD ci default).preprocessedHeight := by
  simp only [fixedTraceOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at hT
  obtain ⟨⟨-, hidx⟩, hall⟩ := hT
  have hci : ci < sys.circuits.size := by
    by_contra hge
    have hnone : sys.preprocessedIndices.getD ci none = none := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega), Option.getD_none]
    rw [hnone] at hfix
    exact absurd hfix (by simp)
  have h := hall ci hci
  simp only [hfix, ↓reduceIte] at h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  exact ⟨hci, h.1.1.1, h.1.1.2, h.1.2⟩

end Trace

/-! ## Interpolants and the matrices of the fixed batch -/

section Matrices

variable {F EF D K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Field K]

/-- The value, in `K`, of entry `col` of row `r` of the fixed trace of circuit `ci`. -/
def fixedVal (M : StarkModel F EF K) (T : FixedTrace F) (ci r col : ℕ) : K :=
  M.base.toModel (((fixedRows T ci).getD r #[]).getD col 0)

/-- **The interpolant of a fixed column**: the polynomial of degree below `2 ^ fixedLog T ci`
taking at `M.gen (fixedLog T ci) ^ r`, the point of row `r` of the trace domain, the value of
entry `col` of row `r` of the fixed trace of circuit `ci`. -/
noncomputable def fixedInterp (M : StarkModel F EF K) (T : FixedTrace F) (ci col : ℕ) : K[X] :=
  Lagrange.interpolate (Finset.range (2 ^ fixedLog T ci)) (fun r => M.gen (fixedLog T ci) ^ r)
    (fun r => fixedVal M T ci r col)

/-- The committed matrix of the fixed trace of circuit `ci`, for a blowup of `2 ^ lb` and
`width` columns: row `j` holds the values of the interpolants at the point of index `j` of the
coset of `2 ^ (fixedLog T ci + lb)` points, in the order the rows are committed. -/
noncomputable def fixedMatrix (M : StarkModel F EF K) (lb : ℕ) (T : FixedTrace F) (ci width : ℕ) :
    Merkle.Matrix K where
  logHeight := fixedLog T ci + lb
  width := width
  row j := Array.ofFn fun c : Fin width =>
    (fixedInterp M T ci c).eval (M.cosetPoint (fixedLog T ci + lb) j)

/-- **The matrices of the fixed batch**, in the order of the circuits that have a fixed trace:
the field-level low-degree extensions of the fixed traces. -/
noncomputable def fixedMats (M : StarkModel F EF K) (sys : System F D) (T : FixedTrace F) :
    List (Merkle.Matrix K) :=
  (List.range sys.circuits.size).filterMap fun ci =>
    if (sys.preprocessedIndices.getD ci none).isNone then none
    else some (fixedMatrix M sys.fri.logBlowup T ci (sys.circuits.getD ci default).preprocessedWidth)

/-- A matrix with every entry sent through `f`. -/
def matrixMap {α β : Type} (f : α → β) (m : Merkle.Matrix α) : Merkle.Matrix β where
  logHeight := m.logHeight
  width := m.width
  row i := (m.row i).map f

/-- A base-field element with the value `x`, when `x` is the value of one. -/
noncomputable def baseOf (M : StarkModel F EF K) (x : K) : F :=
  @Function.invFun F K ⟨0⟩ M.base.toModel x

/-- **The matrices of the fixed batch over the base field**: entrywise preimages of
`fixedMats` (`map_fixedMatsF`). -/
noncomputable def fixedMatsF (M : StarkModel F EF K) (sys : System F D) (T : FixedTrace F) :
    List (Merkle.Matrix F) :=
  (fixedMats M sys T).map (matrixMap (baseOf M))

/-- The base field, as a subfield of `K`: the values of the executable base field. -/
def baseField (M : StarkModel F EF K) : Subfield K where
  carrier := Set.range M.base.toModel
  mul_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a * b, M.base.map_mul a b⟩
  one_mem' := ⟨1, M.base.map_one⟩
  add_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a + b, M.base.map_add a b⟩
  zero_mem' := ⟨0, M.base.map_zero⟩
  neg_mem' := by
    rintro _ ⟨a, rfl⟩
    exact ⟨-a, M.base.map_neg a⟩
  inv_mem' := by
    rintro _ ⟨a, rfl⟩
    exact ⟨a⁻¹, M.base.map_inv a⟩

theorem mem_baseField {M : StarkModel F EF K} {x : K} :
    x ∈ baseField M ↔ x ∈ Set.range M.base.toModel :=
  Iff.rfl

/-- The value at a point of a subfield of the Lagrange interpolant of values of the subfield at
nodes of the subfield is in the subfield. -/
theorem eval_interpolate_mem (L : Subfield K) {s : Finset ℕ} {v r : ℕ → K}
    (hv : ∀ i ∈ s, v i ∈ L) (hr : ∀ i ∈ s, r i ∈ L) {z : K} (hz : z ∈ L) :
    (Lagrange.interpolate s v r).eval z ∈ L := by
  rw [Lagrange.interpolate_apply, eval_finsetSum]
  refine sum_mem fun i hi => ?_
  rw [eval_mul, eval_C, Lagrange.basis, eval_prod]
  refine L.mul_mem (hr i hi) (prod_mem fun j hj => ?_)
  have hj := hv j (Finset.mem_of_mem_erase hj)
  rw [Lagrange.basisDivisor, eval_mul, eval_C, eval_sub, eval_X, eval_C]
  exact L.mul_mem (L.inv_mem (L.sub_mem (hv i hi) hj)) (L.sub_mem hz hj)

/-- Every entry of the matrix of a fixed trace is a base-field value. -/
theorem fixedMatrix_row_mem (M : StarkModel F EF K) (lb : ℕ) (T : FixedTrace F) (ci width j : ℕ) :
    ∀ x ∈ ((fixedMatrix M lb T ci width).row j).toList, x ∈ Set.range M.base.toModel := by
  intro x hx
  simp only [fixedMatrix, Array.toList_ofFn, List.mem_ofFn] at hx
  obtain ⟨c, rfl⟩ := hx
  refine mem_baseField.mp (eval_interpolate_mem (baseField M) (fun r _ => ?_)
    (fun r _ => ⟨_, rfl⟩) ?_)
  · exact (baseField M).pow_mem ⟨_, rfl⟩ r
  · exact (baseField M).mul_mem ⟨_, rfl⟩ ((baseField M).pow_mem ⟨_, rfl⟩ _)

/-- A matrix of the fixed batch is the matrix of a circuit with a fixed trace. -/
theorem mem_fixedMats {M : StarkModel F EF K} {sys : System F D} {T : FixedTrace F}
    {mat : Merkle.Matrix K} (h : mat ∈ fixedMats M sys T) :
    ∃ ci, mat = fixedMatrix M sys.fri.logBlowup T ci
      (sys.circuits.getD ci default).preprocessedWidth := by
  obtain ⟨ci, -, hci⟩ := List.mem_filterMap.mp h
  split at hci
  · cases hci
  · exact ⟨ci, (Option.some.inj hci).symm⟩

/-- Every row of a matrix of the fixed batch has the width of the matrix. -/
theorem size_row_fixedMats {M : StarkModel F EF K} {sys : System F D} {T : FixedTrace F} :
    ∀ mat ∈ fixedMats M sys T, ∀ i < 2 ^ mat.logHeight, (mat.row i).size = mat.width := by
  intro mat hmat i _
  obtain ⟨ci, rfl⟩ := mem_fixedMats hmat
  simp only [fixedMatrix, Array.size_ofFn]

/-- Sending the entries of a matrix through `g` and back through `f` gives the matrix back when
`f ∘ g` fixes every entry. -/
theorem matrixMap_matrixMap {α β : Type} {f : β → α} {g : α → β} {m : Merkle.Matrix α}
    (h : ∀ i, ∀ x ∈ (m.row i).toList, f (g x) = x) : matrixMap f (matrixMap g m) = m := by
  cases m with
  | mk lh w row =>
    simp only [matrixMap, Merkle.Matrix.mk.injEq, true_and, Array.map_map]
    funext i
    apply Array.toList_inj.mp
    rw [Array.toList_map]
    calc (row i).toList.map (f ∘ g) = (row i).toList.map id :=
          List.map_congr_left fun x hx => h i x hx
      _ = (row i).toList := List.map_id _

/-- **The base-field matrices of the fixed batch read, in `K`, as the field-level ones.** -/
theorem map_fixedMatsF (M : StarkModel F EF K) (sys : System F D) (T : FixedTrace F) :
    (fixedMatsF M sys T).map (matrixMap M.base.toModel) = fixedMats M sys T := by
  rw [fixedMatsF, List.map_map]
  conv_rhs => rw [← List.map_id (fixedMats M sys T)]
  refine List.map_congr_left fun mat hmat => ?_
  obtain ⟨ci, rfl⟩ := mem_fixedMats hmat
  exact matrixMap_matrixMap fun j x hx =>
    @Function.invFun_eq F K ⟨0⟩ M.base.toModel x (fixedMatrix_row_mem M _ T ci _ j x hx)

/-! ### Positions and dimensions -/

/-- Filtering the indices below `n` keeps as many as `g` keeps. -/
private theorem length_filterMap_range {β : Type} (g : ℕ → Option β) (P : ℕ → Bool)
    (hg : ∀ c, (g c).isSome = P c) :
    ∀ n, ((List.range n).filterMap g).length = ((List.range n).filter P).length
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ, List.filterMap_append, List.filter_append, List.length_append,
      List.length_append, length_filterMap_range g P hg n]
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
private theorem getElem?_filterMap_range {β : Type} (g : ℕ → Option β) (P : ℕ → Bool)
    (hg : ∀ c, (g c).isSome = P c) {ci : ℕ} (hP : P ci = true) :
    ∀ n, ci < n → ((List.range n).filterMap g)[((List.range ci).filter P).length]? = g ci
  | 0, h => absurd h (Nat.not_lt_zero _)
  | n + 1, h => by
    rw [List.range_succ, List.filterMap_append]
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with hlt | rfl
    · have ih := getElem?_filterMap_range g P hg hP n hlt
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp ((hg ci).trans hP)
      rw [hb] at ih
      rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp ih).1, ih, hb]
    · rw [← length_filterMap_range g P hg ci, List.getElem?_append_right le_rfl, Nat.sub_self]
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp ((hg ci).trans hP)
      simp [hb]

/-- **The matrix of a circuit with a fixed trace sits at its rank** among the fixed traces. -/
theorem getElem?_fixedMats {M : StarkModel F EF K} {sys : System F D} {T : FixedTrace F}
    {ci : ℕ} (hci : ci < sys.circuits.size) (hfix : (sys.preprocessedIndices.getD ci none).isSome) :
    (fixedMats M sys T)[fixedRank sys ci]? =
      some (fixedMatrix M sys.fri.logBlowup T ci (sys.circuits.getD ci default).preprocessedWidth) := by
  have hg : ∀ c, (if (sys.preprocessedIndices.getD c none).isNone then none
      else some (fixedMatrix M sys.fri.logBlowup T c
        (sys.circuits.getD c default).preprocessedWidth)).isSome =
      (sys.preprocessedIndices.getD c none).isSome := by
    intro c
    cases sys.preprocessedIndices.getD c none <;> rfl
  have h := getElem?_filterMap_range _ _ hg hfix _ hci
  rw [fixedMats, fixedRank, h]
  have hnone : (sys.preprocessedIndices.getD ci none).isNone = false := by
    revert hfix
    cases sys.preprocessedIndices.getD ci none <;> simp
  rw [hnone]
  rfl

/-- **The dimensions the verifier reads for the fixed batch** are those of the matrices of the
fixed traces, when the traces pass the shape check and every active circuit with a fixed trace
has the height of its fixed trace. -/
theorem batchDims_fixedShapes (M : StarkModel F EF K) {sys : System F D} {T : FixedTrace F}
    (hT : fixedTraceOk sys T = true) {active : Array Bool} {logDegrees : Array ℕ}
    (hheights : ∀ q ∈ (activeIndices active).zipIdx,
      (sys.circuits.getD q.1 default).preprocessedHeight = 0 ∨
        2 ^ logDegrees.getD q.2 0 = (sys.circuits.getD q.1 default).preprocessedHeight) :
    batchDims sys.fri.logBlowup (fixedShapes sys (activeIndices active) logDegrees) =
      dimsOf (fixedMats M sys T) := by
  unfold batchDims dimsOf fixedShapes fixedMats
  rw [List.map_filterMap, List.map_filterMap]
  congr 1
  refine List.filterMap_congr fun ci _ => ?_
  by_cases hnone : (sys.preprocessedIndices.getD ci none).isNone = true
  · simp only [hnone, ↓reduceIte, Option.map_none]
  · have hfix : (sys.preprocessedIndices.getD ci none).isSome = true := by
      revert hnone
      cases sys.preprocessedIndices.getD ci none <;> simp
    obtain ⟨-, hph, -, hrows⟩ := fixedTraceOk_spec hT hfix
    simp only [hnone, Bool.false_eq_true, ↓reduceIte, Option.map_some]
    have hlog : fixedLog T ci = Nat.log2 (sys.circuits.getD ci default).preprocessedHeight := by
      rw [fixedLog, hrows]
    cases hidx : (activeIndices active).idxOf? ci with
    | none =>
      simp only [fixedMatrix, hlog]
      rfl
    | some pos =>
      simp only [fixedMatrix, hlog]
      rcases hheights _ (mem_zipIdx_of_idxOf? hidx) with h0 | h2
      · rw [h0] at hph
        simp at hph
      · rw [← h2, Nat.log2_two_pow]
        rfl

end Matrices

/-! ## Trees known to a sponge log -/

section Known

variable {Msg : Type u} {Chal : ℕ → Type} {A D : Type}
  [DecidableEq (SpongeQuery Msg D (HashQuery A D))]

/-- **The tree over `mats` is known to the log `l` with root `d`**: the hasher of the log
evaluates its root to `d`. -/
def TreeKnown (l : Log (SpongeMerkleAnswer Msg Chal A D)) (d : D) (mats : List (Merkle.Matrix A)) :
    Prop :=
  Merkle.root (spongeLogHasher l) mats = .known d

theorem spongeLogHasher_hashRows_known {l : Log (SpongeMerkleAnswer Msg Chal A D)}
    {xs : Array A} {y : D} :
    (spongeLogHasher l).hashRows xs = .known y ↔ spongeHashLookup l (.rows xs) = some y := by
  simp only [spongeLogHasher]
  cases spongeHashLookup l (.rows xs) <;> simp

theorem spongeLogHasher_compress_known {l : Log (SpongeMerkleAnswer Msg Chal A D)}
    {a b : Dig A D} {y : D} :
    (spongeLogHasher l).compress a b = .known y ↔
      ∃ a' b', a = .known a' ∧ b = .known b' ∧ spongeHashLookup l (.node a' b') = some y := by
  cases a <;> cases b <;> try simp [spongeLogHasher]
  next a' b' => cases spongeHashLookup l (.node a' b') <;> simp

/-- A compression known to a log stays known to a longer log, with the same value, when its
inputs do. -/
private theorem compress_known_mono {l l' : Log (SpongeMerkleAnswer Msg Chal A D)} (hl : l <+: l')
    {a b a' b' : Dig A D} {y : D} (h : (spongeLogHasher l).compress a b = .known y)
    (ha : ∀ z, a = .known z → a' = .known z) (hb : ∀ z, b = .known z → b' = .known z) :
    (spongeLogHasher l').compress a' b' = .known y := by
  obtain ⟨a₀, b₀, rfl, rfl, hq⟩ := spongeLogHasher_compress_known.mp h
  exact spongeLogHasher_compress_known.mpr
    ⟨a₀, b₀, ha a₀ rfl, hb b₀ rfl, spongeHashLookup_of_prefix hl hq⟩

private theorem nodeFrom_known_mono {l l' : Log (SpongeMerkleAnswer Msg Chal A D)} (hl : l <+: l')
    (ms : List (Merkle.Matrix A)) :
    ∀ dist h j y, Tree.nodeFrom (spongeLogHasher l) ms dist h j = .known y →
      Tree.nodeFrom (spongeLogHasher l') ms dist h j = .known y
  | 0, h, j, y, hy => by
    rw [Tree.nodeFrom] at hy ⊢
    exact spongeLogHasher_hashRows_known.mpr
      (spongeHashLookup_of_prefix hl (spongeLogHasher_hashRows_known.mp hy))
  | dist + 1, h, j, y, hy => by
    rw [Tree.nodeFrom] at hy ⊢
    have hc : ∀ z, (spongeLogHasher l).compress (Tree.nodeFrom (spongeLogHasher l) ms dist (h + 1)
          (2 * j)) (Tree.nodeFrom (spongeLogHasher l) ms dist (h + 1) (2 * j + 1)) = .known z →
        (spongeLogHasher l').compress (Tree.nodeFrom (spongeLogHasher l') ms dist (h + 1) (2 * j))
          (Tree.nodeFrom (spongeLogHasher l') ms dist (h + 1) (2 * j + 1)) = .known z :=
      fun z hz => compress_known_mono hl hz (nodeFrom_known_mono hl ms dist (h + 1) (2 * j))
        (nodeFrom_known_mono hl ms dist (h + 1) (2 * j + 1))
    unfold Tree.injectAt at hy ⊢
    split_ifs at hy ⊢
    · exact compress_known_mono hl hy hc fun z hz => spongeLogHasher_hashRows_known.mpr
        (spongeHashLookup_of_prefix hl (spongeLogHasher_hashRows_known.mp hz))
    · exact hc y hy

/-- **A known tree stays known when the log grows.** -/
theorem TreeKnown.mono {l l' : Log (SpongeMerkleAnswer Msg Chal A D)} (hl : l <+: l') {d : D}
    {mats : List (Merkle.Matrix A)} (h : TreeKnown l d mats) : TreeKnown l' d mats :=
  nodeFrom_known_mono hl mats _ _ _ _ h

/-- The inputs of a known compression are known. -/
private theorem compress_known_args {l : Log (SpongeMerkleAnswer Msg Chal A D)} {a b : Dig A D}
    {y : D} (h : (spongeLogHasher l).compress a b = .known y) :
    (∃ a', a = .known a') ∧ ∃ b', b = .known b' := by
  obtain ⟨a', b', rfl, rfl, -⟩ := spongeLogHasher_compress_known.mp h
  exact ⟨⟨a', rfl⟩, ⟨b', rfl⟩⟩

/-- **Every node of a known tree is known**, at every layer and every index of the layer. -/
theorem node_known_of_treeKnown {l : Log (SpongeMerkleAnswer Msg Chal A D)} {d : D}
    {ms : List (Merkle.Matrix A)} (hk : TreeKnown l d ms) :
    ∀ h, h ≤ maxLogHeight (dimsOf ms).toList → ∀ j < 2 ^ h,
      ∃ y, node (spongeLogHasher l) ms h j = .known y
  | 0, _, j, hj => by
    obtain rfl : j = 0 := by simpa using hj
    exact ⟨d, hk⟩
  | h + 1, hle, j, hj => by
    obtain ⟨y, hy⟩ := node_known_of_treeKnown hk h (Nat.le_of_succ_le hle) (j / 2)
      (by rw [Nat.pow_succ] at hj; omega)
    rw [node_of_lt _ (Nat.lt_of_succ_le hle)] at hy
    have hz : ∃ z, (spongeLogHasher l).compress (node (spongeLogHasher l) ms (h + 1) (2 * (j / 2)))
        (node (spongeLogHasher l) ms (h + 1) (2 * (j / 2) + 1)) = .known z := by
      unfold Tree.injectAt at hy
      split_ifs at hy
      · exact (compress_known_args hy).1
      · exact ⟨y, hy⟩
    obtain ⟨z, hz⟩ := hz
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := compress_known_args hz
    rcases Nat.even_or_odd j with ⟨r, hr⟩ | ⟨r, hr⟩
    · exact ⟨a, by rw [← ha]; congr 1; omega⟩
    · exact ⟨b, by rw [← hb]; congr 1; omega⟩

private theorem exists_map_known :
    ∀ ps : List (Dig A D), (∀ p ∈ ps, ∃ y, p = .known y) → ∃ ys : List D, ys.map .known = ps
  | [], _ => ⟨[], rfl⟩
  | p :: ps, h => by
    obtain ⟨y, rfl⟩ := h p List.mem_cons_self
    obtain ⟨ys, hys⟩ := exists_map_known ps fun q hq => h q (List.mem_cons_of_mem _ hq)
    exact ⟨y :: ys, by rw [List.map_cons, hys]⟩

/-- **A known tree opens in the log** every index of its tallest matrix, with its rows. -/
theorem spongeOpens_of_treeKnown {l : Log (SpongeMerkleAnswer Msg Chal A D)} {d : D}
    {ms : List (Merkle.Matrix A)} (hk : TreeKnown l d ms) (hne : ms ≠ [])
    (hwidth : ∀ M ∈ ms, ∀ i < 2 ^ M.logHeight, (M.row i).size = M.width) {index : ℕ}
    (hindex : index < 2 ^ maxLogHeight (dimsOf ms).toList) :
    SpongeOpens l d (dimsOf ms) index (rowsAt ms index) := by
  classical
  obtain ⟨ys, hys⟩ := exists_map_known (pathAt (spongeLogHasher l) ms index) fun p hp => by
    obtain ⟨level, hlevel, rfl⟩ := List.mem_map.mp hp
    have hlt := List.mem_range.mp hlevel
    refine node_known_of_treeKnown hk _ (Nat.sub_le _ _) _ (Nat.xor_lt_two_pow ?_
      (Nat.one_lt_two_pow (by omega)))
    rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add,
      Nat.sub_add_cancel hlt.le]
    exact hindex
  refine ⟨ys, ?_⟩
  rw [hys, ← hk]
  exact verifyOpening_tree _ hne hwidth hindex

/-- **The rows committed under the root of a known tree are the rows of its matrices**, when the
log has no collision. -/
theorem spongeCommittedRow_of_treeKnown {l : Log (SpongeMerkleAnswer Msg Chal A D)} {d : D}
    {ms : List (Merkle.Matrix A)} (hl : ¬ LogCollision spongeHashObs l) (hk : TreeKnown l d ms)
    (hwidth : ∀ M ∈ ms, ∀ i < 2 ^ M.logHeight, (M.row i).size = M.width) {m : ℕ}
    (hm : m < ms.length) {i : ℕ} (hi : i < 2 ^ ms[m].logHeight) :
    spongeCommittedRow l d (dimsOf ms) m i = some (ms[m].row i) := by
  have hle := logHeight_le_maxLogHeight (List.getElem_mem hm)
  set s := maxLogHeight (dimsOf ms).toList - ms[m].logHeight with hs
  have hpos : 0 < 2 ^ s := Nat.two_pow_pos _
  have hindex : i * 2 ^ s < 2 ^ maxLogHeight (dimsOf ms).toList := by
    calc i * 2 ^ s < 2 ^ ms[m].logHeight * 2 ^ s := Nat.mul_lt_mul_of_pos_right hi hpos
      _ = 2 ^ maxLogHeight (dimsOf ms).toList := by rw [← Nat.pow_add]; congr 1; omega
  have hopens := spongeOpens_of_treeKnown hk (List.ne_nil_of_length_pos (by omega)) hwidth hindex
  have hd : (dimsOf ms)[m]? = some { width := ms[m].width, logHeight := ms[m].logHeight } := by
    rw [getElem?_dimsOf, List.getElem?_eq_getElem hm, Option.map_some]
  have h := spongeCommittedRow_of_opens hl hopens hd
  have hshift : (i * 2 ^ s) >>> s = i := by
    rw [Nat.shiftRight_eq_div_pow, Nat.mul_div_cancel _ hpos]
  simp only at h
  rw [← hs, hshift] at h
  rw [h, getElem?_rowsAt, List.getElem?_eq_getElem hm, Option.map_some, ← hs, hshift]

end Known

/-! ## The fixed coordinates of a Johnson ball -/

section Ball

variable {F EF D K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Field K] [DecidableEq K]

/-- A point of the coset of `2 ^ h` points is the point of some index of it. -/
theorem exists_cosetPoint_of_mem_coset (M : StarkModel F EF K) {h : ℕ} {x : K}
    (hx : x ∈ M.coset h) : ∃ j < 2 ^ h, M.cosetPoint h j = x := by
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
  refine ⟨reverseBitsLen a h, Domain.reverseBitsLen_lt a h, ?_⟩
  rw [StarkModel.cosetPoint, Domain.reverseBitsLen_reverseBitsLen,
    Nat.mod_eq_of_lt (Finset.mem_range.mp ha)]

omit [DecidableEq K] in
/-- The indices of a coset of a height that exists in the field have distinct points. -/
theorem cosetPoint_inj (M : StarkModel F EF K) {h : ℕ}
    (hh : h ≤ TwoAdicOps.twoAdicity (F := F)) :
    ∀ i < 2 ^ h, ∀ j < 2 ^ h, M.cosetPoint h i = M.cosetPoint h j → i = j := by
  intro i hi j hj hij
  have hpow := mul_left_cancel₀ M.shift_ne hij
  exact Domain.reverseBitsLen_inj hi hj ((M.generator h hh).pow_inj
    (Domain.reverseBitsLen_lt i h) (Domain.reverseBitsLen_lt j h) hpow)

omit [DecidableEq K] in
/-- The interpolant of a fixed column of a height that exists in the field has degree below the
height. -/
theorem degree_fixedInterp_lt (M : StarkModel F EF K) (T : FixedTrace F) (ci col : ℕ)
    (hh : fixedLog T ci ≤ TwoAdicOps.twoAdicity (F := F)) :
    (fixedInterp M T ci col).degree < (2 ^ fixedLog T ci : ℕ) := by
  have h := Lagrange.degree_interpolate_lt (s := Finset.range (2 ^ fixedLog T ci))
    (v := fun r => M.gen (fixedLog T ci) ^ r) (fun r => fixedVal M T ci r col)
    (fun a ha b hb hab => (M.generator _ hh).pow_inj (Finset.mem_coe.mp ha |> Finset.mem_range.mp)
      (Finset.mem_coe.mp hb |> Finset.mem_range.mp) hab)
  rwa [Finset.card_range] at h

/-- **The fixed coordinates of a Johnson ball are the interpolants of the fixed traces.**

Let the key commit to its fixed traces under `d`, let the fixed traces `T` pass the shape check,
let the Merkle tree of their low-degree extensions be known to the sponge log `l` with root `d`,
and let `l` have no hash collision. Let every active circuit with a fixed trace have the height of
its fixed trace (`shapeOk`), and let `1 < θ * 2 ^ lb`. Then every tuple of the Johnson ball of an
active circuit with a fixed trace, under the base-field rows committed in `l`, has as coordinate
`i` the interpolant of column `i` of the fixed trace of the circuit, for every `i` below the
width of the fixed trace. -/
theorem inBall_fixed_eq_fixedInterp {Msg : Type u} {Chal : ℕ → Type}
    [DecidableEq (SpongeQuery Msg D (HashQuery K D))] {M : StarkModel F EF K}
    {sys : System F D} {T : FixedTrace F} {l : Log (SpongeMerkleAnswer Msg Chal K D)} {d : D}
    {active : Array Bool} {logDegrees : Array ℕ} {stage1 stage2 quot : D} {θ : ℝ}
    (hcommit : sys.preprocessedCommit = some d) (hT : fixedTraceOk sys T = true)
    (hknown : TreeKnown l d (fixedMats M sys T)) (hl : ¬ LogCollision spongeHashObs l)
    (hheights : ∀ q ∈ (activeIndices active).zipIdx,
      (sys.circuits.getD q.1 default).preprocessedHeight = 0 ∨
        2 ^ logDegrees.getD q.2 0 = (sys.circuits.getD q.1 default).preprocessedHeight)
    (hθ : 1 < θ * 2 ^ sys.fri.logBlowup) {p : ℕ × ℕ} (hp : p ∈ (activeIndices active).zipIdx)
    (hfix : (sys.preprocessedIndices.getD p.1 none).isSome) {m : ℕ} {v : Fin m → K[X]}
    (hv : InBall M sys (M.baseRows (spongeCommittedRow l)) active logDegrees stage1 stage2 quot θ
      p v)
    (i : Fin m) (hi : (i : ℕ) < (sys.circuits.getD p.1 default).preprocessedWidth) :
    v i = fixedInterp M T p.1 i := by
  obtain ⟨hci, hph, htwo, hrows⟩ := fixedTraceOk_spec hT hfix
  set k := logDegrees.getD p.2 0 with hkdef
  set lb := sys.fri.logBlowup with hlb
  have hk : fixedLog T p.1 = k := by
    rcases hheights p hp with h0 | h2
    · rw [h0] at hph
      simp at hph
    · rw [fixedLog, hrows, ← h2, Nat.log2_two_pow]
  have hlog : Nat.log2 (sys.circuits.getD p.1 default).preprocessedHeight = k := by
    rw [← hk, fixedLog, hrows]
  have hkt : k + lb ≤ TwoAdicOps.twoAdicity (F := F) := hlog ▸ htwo
  set mat := fixedMatrix M lb T p.1 (sys.circuits.getD p.1 default).preprocessedWidth with hmat
  have hget := getElem?_fixedMats (M := M) (T := T) hci hfix
  have hlt : fixedRank sys p.1 < (fixedMats M sys T).length :=
    (List.getElem?_eq_some_iff.mp hget).1
  have hgetE : (fixedMats M sys T)[fixedRank sys p.1] = mat :=
    Option.some.inj ((List.getElem?_eq_getElem hlt).symm.trans hget)
  -- the committed rows of the fixed batch
  have hrow : ∀ j < 2 ^ (k + lb),
      M.baseRows (spongeCommittedRow l) d (dimsOf (fixedMats M sys T)) (fixedRank sys p.1) j =
        some (mat.row j) := by
    intro j hj
    have hj' : j < 2 ^ (fixedMats M sys T)[fixedRank sys p.1].logHeight := by
      rw [hgetE, hmat]
      simp only [fixedMatrix, hk]
      exact hj
    have h := spongeCommittedRow_of_treeKnown hl hknown size_row_fixedMats hlt hj'
    rw [hgetE] at h
    unfold StarkModel.baseRows
    rw [h, Option.bind_some]
    split_ifs with hc
    · rfl
    · exact absurd (fixedMatrix_row_mem M lb T p.1 _ j) hc
  -- the fixed word of coordinate `i` is the low-degree extension of the interpolant
  have hdims : batchDims lb ((starkShape sys M.extData.d active logDegrees).getD 3 []) =
      dimsOf (fixedMats M sys T) := by
    rw [starkShape, hcommit]
    exact batchDims_fixedShapes M hT hheights
  have hword : ∀ x ∈ M.coset (k + lb),
      circWord M sys (M.baseRows (spongeCommittedRow l)) active logDegrees stage1 stage2 quot p i
        x = (fixedInterp M T p.1 i).eval x := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := exists_cosetPoint_of_mem_coset M hx
    unfold circWord
    simp only [hi, ↓reduceIte, hcommit]
    rw [← hlb, ← hkdef, hdims, StarkModel.colWord,
      Compiled.ofIndexed_apply (cosetPoint_inj M hkt) _ hj, hrow j hj]
    have hi' := hi
    rw [Array.getD_eq_getD_getElem?] at hi'
    simp only [Compiled.entry, Option.getD_some, hmat, fixedMatrix, hk,
      Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
    simp only [dite_eq_left hi', Option.getD_some]
  -- agreement on more points than the degree
  obtain ⟨hdeg, B, hBsub, hcard, hagree⟩ := hv
  rw [M.card_coset hkt] at hcard
  have hBcard : 2 ^ k + 1 ≤ B.card := by
    have h1 : ((2 ^ k : ℕ) : ℝ) < B.card := by
      have h2 : ((2 ^ (k + lb) : ℕ) : ℝ) = (2 : ℝ) ^ k * 2 ^ lb := by
        push_cast; rw [pow_add]
      rw [h2] at hcard
      have h3 : (2 : ℝ) ^ k < θ * ((2 : ℝ) ^ k * 2 ^ lb) := by
        have hpos : (0 : ℝ) < 2 ^ k := by positivity
        nlinarith
      push_cast
      linarith
    exact_mod_cast h1
  have hdegI := degree_fixedInterp_lt M T p.1 i (hk ▸ (Nat.le_add_right k lb).trans hkt)
  rw [hk] at hdegI
  refine Polynomial.eq_of_degree_sub_lt_of_eval_finset_eq B ?_ fun x hx => ?_
  · calc (v i - fixedInterp M T p.1 i).degree
        ≤ max (v i).degree (fixedInterp M T p.1 i).degree := degree_sub_le _ _
      _ < (2 ^ k + 1 : ℕ) := max_lt (hdeg i) (hdegI.trans (by exact_mod_cast Nat.lt_succ_self _))
      _ ≤ B.card := by exact_mod_cast hBcard
  · rw [← hagree x hx i, hword x (hBsub hx)]

end Ball

end CertiFri.Exec.Stark

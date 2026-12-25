import CryptixProofs.CertiFRI.Exec.Stark.FixedKey
import CryptixProofs.CertiFRI.Exec.Stark.JohnsonShardBall

/-!
# The fixed coordinates of the shard-wide Johnson ball

The shard-wide pullback ball `InShardBall` (`Exec/Stark/JohnsonShardBall.lean`) reads the fixed
columns of every active circuit as the words committed under the root of the key, pulled back to
the top subgroup `M.subgroup H` along `a ↦ M.shift * a ^ 2 ^ gap`. This file proves that, in the
random-oracle model, these coordinates are pinned by the fixed traces: when the Merkle tree of the
low-degree extensions of the fixed traces `T` is known to the hash log and the log has no
collision, every tuple of the shard ball has as fixed coordinates the interpolants of `T`.

## Contents

* `fixedLog_eq_of_mem_zipIdx`: an active circuit with a fixed trace has the log-degree of its
  fixed trace.
* `circWord_fixed_eq_eval_fixedInterp`: on the coset of an active circuit, the committed fixed
  word of a column is the evaluation of the interpolant of that column.
* `shift_mul_pow_mem_coset`: the pullback map `a ↦ M.shift * a ^ 2 ^ (H - h)` sends the subgroup
  of order `2 ^ H` into the coset of `2 ^ h` points.
* `inShardBall_fixed_eq_fixedInterp` (**main result**): every tuple of the shard ball has as
  fixed coordinates the interpolants of the fixed traces, as soon as `1 < θ * 2 ^ lb`.

## Proof idea

The difference `Δ` of a fixed coordinate and the interpolant has degree at most `2 ^ k`. Its
pullback `Δ ∘ (M.shift * X ^ 2 ^ gap)` has degree at most `2 ^ (H - lb)` and vanishes on the
agreement set `A`, of size at least `θ * 2 ^ H > 2 ^ (H - lb)`, so it is zero; the pullback is
injective, so `Δ = 0`.
-/

namespace Cryptix.CertiFRI.Exec.Stark

universe u

open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Merkle
  Cryptix.CertiFRI.Oracle.MerkleRO Polynomial

variable {F EF D K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Field K] [DecidableEq K]

/-- An active circuit with a fixed trace has, under the height check of `shapeOk`, the log-degree
of its fixed trace. -/
theorem fixedLog_eq_of_mem_zipIdx {sys : System F D} {T : FixedTrace F} {active : Array Bool}
    {logDegrees : Array ℕ} (hT : fixedTraceOk sys T = true)
    (hheights : ∀ q ∈ (activeIndices active).zipIdx,
      (sys.circuits.getD q.1 default).preprocessedHeight = 0 ∨
        2 ^ logDegrees.getD q.2 0 = (sys.circuits.getD q.1 default).preprocessedHeight)
    {p : ℕ × ℕ} (hp : p ∈ (activeIndices active).zipIdx)
    (hfix : (sys.preprocessedIndices.getD p.1 none).isSome) :
    fixedLog T p.1 = logDegrees.getD p.2 0 := by
  obtain ⟨-, hph, -, hrows⟩ := fixedTraceOk_spec hT hfix
  rcases hheights p hp with h0 | h2
  · rw [h0] at hph
    simp at hph
  · rw [fixedLog, hrows, ← h2, Nat.log2_two_pow]

/-- **The committed fixed word is the low-degree extension of the interpolant.** Under the
commitment of the key, with the tree of the fixed traces known to a collision-free log, the
committed word of a fixed column `col` of an active circuit `p` with a fixed trace takes, at every
point of the coset of its height, the value of the interpolant of column `col`. -/
theorem circWord_fixed_eq_eval_fixedInterp {Msg : Type u} {Chal : ℕ → Type}
    [DecidableEq (SpongeQuery Msg D (HashQuery K D))] {M : StarkModel F EF K}
    {sys : System F D} {T : FixedTrace F} {l : Log (SpongeMerkleAnswer Msg Chal K D)} {d : D}
    {active : Array Bool} {logDegrees : Array ℕ} {stage1 stage2 quot : D}
    (hcommit : sys.preprocessedCommit = some d) (hT : fixedTraceOk sys T = true)
    (hknown : TreeKnown l d (fixedMats M sys T)) (hl : ¬ LogCollision spongeHashObs l)
    (hheights : ∀ q ∈ (activeIndices active).zipIdx,
      (sys.circuits.getD q.1 default).preprocessedHeight = 0 ∨
        2 ^ logDegrees.getD q.2 0 = (sys.circuits.getD q.1 default).preprocessedHeight)
    {p : ℕ × ℕ} (hp : p ∈ (activeIndices active).zipIdx)
    (hfix : (sys.preprocessedIndices.getD p.1 none).isSome) {col : ℕ}
    (hi : col < (sys.circuits.getD p.1 default).preprocessedWidth) :
    ∀ x ∈ M.coset (logDegrees.getD p.2 0 + sys.fri.logBlowup),
      circWord M sys (M.baseRows (spongeCommittedRow l)) active logDegrees stage1 stage2 quot p col
        x = (fixedInterp M T p.1 col).eval x := by
  obtain ⟨hci, -, htwo, hrows⟩ := fixedTraceOk_spec hT hfix
  set k := logDegrees.getD p.2 0 with hkdef
  set lb := sys.fri.logBlowup with hlb
  have hk : fixedLog T p.1 = k := fixedLog_eq_of_mem_zipIdx hT hheights hp hfix
  have hlog : Nat.log2 (sys.circuits.getD p.1 default).preprocessedHeight = k := by
    rw [← hk, fixedLog, hrows]
  have hkt : k + lb ≤ TwoAdicOps.twoAdicity (F := F) := hlog ▸ htwo
  set mat := fixedMatrix M lb T p.1 (sys.circuits.getD p.1 default).preprocessedWidth with hmat
  have hget := getElem?_fixedMats (M := M) (T := T) hci hfix
  have hlt : fixedRank sys p.1 < (fixedMats M sys T).length :=
    (List.getElem?_eq_some_iff.mp hget).1
  have hgetE : (fixedMats M sys T)[fixedRank sys p.1] = mat :=
    Option.some.inj ((List.getElem?_eq_getElem hlt).symm.trans hget)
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
  have hdims : batchDims lb ((starkShape sys M.extData.d active logDegrees).getD 3 []) =
      dimsOf (fixedMats M sys T) := by
    rw [starkShape, hcommit]
    exact batchDims_fixedShapes M hT hheights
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

omit [DecidableEq K] in
/-- The generator of the subgroup of order `2 ^ h` is the `2 ^ (H - h)`-th power of the generator
of the subgroup of order `2 ^ H`, for `h ≤ H` and a height `H` that exists in the field. -/
theorem StarkModel.gen_pow_two_pow_sub (M : StarkModel F EF K) {H h : ℕ}
    (hH : H ≤ TwoAdicOps.twoAdicity (F := F)) (hh : h ≤ H) :
    M.gen H ^ 2 ^ (H - h) = M.gen h :=
  (Domain.generator_eq_pow (g := M.gen) (fun h' hh' => M.generator_sq h' (hh'.trans_le hH))
    hh).symm

/-- **The pullback map lands in the coset.** For `h ≤ H` and a height `H` that exists in the
field, `M.shift * a ^ 2 ^ (H - h)` lies in the coset of `2 ^ h` points for every `a` of the
subgroup of order `2 ^ H`. -/
theorem shift_mul_pow_mem_coset (M : StarkModel F EF K) {H h : ℕ}
    (hH : H ≤ TwoAdicOps.twoAdicity (F := F)) (hh : h ≤ H) {a : K} (ha : a ∈ M.subgroup H) :
    M.shift * a ^ 2 ^ (H - h) ∈ M.coset h := by
  obtain ⟨m, -, rfl⟩ := Finset.mem_image.mp ha
  have hprim : IsPrimitiveRoot (M.gen h) (2 ^ h) := M.generator h (hh.trans hH)
  refine Finset.mem_image.mpr ⟨m % 2 ^ h, Finset.mem_range.mpr (Nat.mod_lt _ (by positivity)), ?_⟩
  rw [pow_zero, pow_one, ← pow_mul, mul_comm m, pow_mul, M.gen_pow_two_pow_sub hH hh]
  conv_rhs => rw [← Nat.mod_add_div m (2 ^ h), pow_add, pow_mul, hprim.pow_eq_one, one_pow,
    mul_one]

/-- **The fixed coordinates of the shard ball are the interpolants of the fixed traces.**

Let the key commit to its fixed traces under `d`, let the fixed traces `T` pass the shape check,
let the Merkle tree of their low-degree extensions be known to the sponge log `l` with root `d`,
and let `l` have no hash collision. Let every active circuit with a fixed trace have the height of
its fixed trace (`shapeOk`), let the top height `H` exist in the field, and let
`1 < θ * 2 ^ lb`. Then every tuple `U` of the shard-wide pullback ball, under the base-field rows
committed in `l`, has as coordinate `j` of every active circuit `i` with a fixed trace the
interpolant of column `j` of the fixed trace of that circuit, for every `j` below the width of
the fixed trace. -/
theorem inShardBall_fixed_eq_fixedInterp {Msg : Type u} {Chal : ℕ → Type}
    [DecidableEq (SpongeQuery Msg D (HashQuery K D))] [Inhabited D] {M : StarkModel F EF K}
    {sys : System F D} {T : FixedTrace F} {l : Log (SpongeMerkleAnswer Msg Chal K D)} {d : D}
    {active : Array Bool} {logDegrees : Array ℕ} {stage1 stage2 quot : D} {θ : ℝ}
    {W : Circuit F → ℕ}
    (hcommit : sys.preprocessedCommit = some d) (hT : fixedTraceOk sys T = true)
    (hknown : TreeKnown l d (fixedMats M sys T)) (hl : ¬ LogCollision spongeHashObs l)
    (hheights : ∀ q ∈ (activeIndices active).zipIdx,
      (sys.circuits.getD q.1 default).preprocessedHeight = 0 ∨
        2 ^ logDegrees.getD q.2 0 = (sys.circuits.getD q.1 default).preprocessedHeight)
    (htwo : logMaxHeight sys.fri.logBlowup (starkShape sys M.extData.d active logDegrees) ≤
      TwoAdicOps.twoAdicity (F := F))
    (hθ : 1 < θ * 2 ^ sys.fri.logBlowup) {U : ShardTuple sys active W K}
    (hU : InShardBall M sys (M.baseRows (spongeCommittedRow l)) active logDegrees stage1 stage2
      quot θ W U)
    (i : Fin (activeIndices active).length)
    (hfix : (sys.preprocessedIndices.getD (activeIndices active)[i] none).isSome)
    (j : Fin (W (sys.circuits.getD (activeIndices active)[i] default)))
    (hj : (j : ℕ) < (sys.circuits.getD (activeIndices active)[i] default).preprocessedWidth) :
    U i j = fixedInterp M T (activeIndices active)[i] j := by
  have hp := getElem_mem_zipIdx (activeIndices active) i
  obtain ⟨hdeg, A, hAsub, hcard, hagree⟩ := hU
  set lb := sys.fri.logBlowup with hlb
  set H := logMaxHeight lb (starkShape sys M.extData.d active logDegrees) with hHdef
  set k := logDegrees.getD i.val 0 with hkdef
  have hkH : k + lb ≤ H := height_le_logMaxHeight_of_mem (d := M.extData.d) hp
  set gap := H - (k + lb) with hgap
  have hk : fixedLog T (activeIndices active)[i] = k :=
    fixedLog_eq_of_mem_zipIdx hT hheights hp hfix
  have hkt : k + lb ≤ TwoAdicOps.twoAdicity (F := F) := hkH.trans htwo
  have hdegI := degree_fixedInterp_lt M T (activeIndices active)[i] j
    (hk ▸ (Nat.le_add_right k lb).trans hkt)
  rw [hk] at hdegI
  have hsum : k + gap = H - lb := by omega
  -- the agreement set is larger than the degree of the pullbacks
  rw [M.card_subgroup htwo] at hcard
  have hAcard : 2 ^ (H - lb) + 1 ≤ A.card := by
    have h1 : ((2 ^ (H - lb) : ℕ) : ℝ) < A.card := by
      have h2 : ((2 : ℝ) ^ H) = (2 : ℝ) ^ (H - lb) * 2 ^ lb := by
        rw [← pow_add, Nat.sub_add_cancel ((Nat.le_add_left lb k).trans hkH)]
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
    have hΔ : (U i j - fixedInterp M T (activeIndices active)[i] j).degree <
        (2 ^ k + 1 : ℕ) :=
      (degree_sub_le _ _).trans_lt
        (max_lt (hdeg i j) (hdegI.trans (by exact_mod_cast Nat.lt_succ_self _)))
    calc ((U i j - fixedInterp M T (activeIndices active)[i] j).comp
          (C M.shift * X ^ 2 ^ gap)).degree
        < (2 ^ (k + gap) + 1 : ℕ) := degree_comp_C_mul_X_pow_lt hΔ
      _ ≤ (A.card : WithBot ℕ) := by rw [hsum]; exact_mod_cast hAcard
  · have hx : M.shift * a ^ 2 ^ gap ∈ M.coset (k + lb) :=
      shift_mul_pow_mem_coset M htwo hkH (hAsub ha)
    have h : circWord M sys (M.baseRows (spongeCommittedRow l)) active logDegrees stage1 stage2
        quot ((activeIndices active)[i], i.val) j (M.shift * a ^ 2 ^ gap) =
        (U i j).eval (M.shift * a ^ 2 ^ gap) := hagree a ha i j
    rw [eval_comp, eval_comp, eval_mul, eval_C, eval_pow, eval_X, ← h,
      circWord_fixed_eq_eval_fixedInterp hcommit hT hknown hl hheights hp hfix hj _ hx]

end Cryptix.CertiFRI.Exec.Stark

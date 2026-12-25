import CryptixProofs.CertiFRI.Exec.Stark.JohnsonZk
import CryptixProofs.CertiFRI.Exec.Stark.JohnsonShardBall

/-!
# Shard-wide Johnson balls for the hiding proof shape

Hiding counterpart of `Exec/Stark/JohnsonShardBall.lean`. Every column of a hiding proof is
committed at twice its trace height (`hidingShape`): an active circuit `i` with a trace of
`2 ^ k_i` rows has columns of degree at most `2 ^ (k_i + 1)`, read on the coset of
`2 ^ (k_i + 1 + lb)` points. Pulling every word back to the top subgroup of `2 ^ H` points,
`H = logMaxHeight lb (hidingShape …)`, along `a ↦ shift · a ^ 2 ^ (H - (k_i + 1 + lb))` maps
polynomials of degree at most `2 ^ (k_i + 1)` injectively to polynomials of degree at most
`2 ^ (H - lb)`: the rate on the top subgroup is again `2 ^ (-lb)`, and the interleaved Johnson
bound holds for the whole shard at once.

The rows of the traces are still read on the trace domains of `2 ^ k_i` points, so the lookup
messages of a tuple (`allTupleItems`) are those of `Exec/Stark/JohnsonShardBall.lean`; only the
ball changes.

## Main results

* `InShardBallZk`: the shard-wide ball of a hiding proof.
* `exists_shardBallFinsetZk`: it has at most `L` tuples in the Johnson regime.
* `fractionLE_shardBalPoly_betaZk`, `fractionLE_shardBalPoly_gammaZk`: the `β` and `γ` rounds
  over the `pre ++ main` ball (fixed by the stage-1 commitment), with factor `L`.
* `ShardCFailJZk`, `ShardAFailJZk`, `ShardZFailJZk`: shard-wide failure events of the check of
  `System.hidingView`, for every tuple of the ball.
-/

namespace Cryptix.CertiFRI.Exec.Stark

open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Oracle Polynomial

variable {F EF D K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Field K] [DecidableEq K]

/-! ## 1. The ball -/

section ShardBallZk

variable [Inhabited D] (M : StarkModel F EF K) (sys : System F D) (prm : HidingParams)

/-- **The shard-wide Johnson ball of a hiding proof**: tuples `U` of polynomials, of degree at
most `2 ^ (k_i + 1)` for active circuit `i`, agreeing jointly with the committed words of all
active circuits (`circWordZk`) on the pulled-back images `shift · a ^ 2 ^ (H - (k_i + 1 + lb))`
of one set `A` of the top subgroup holding a fraction `θ` of it. -/
def InShardBallZk (com : Compiled.Committed K D) (active : Array Bool)
    (logDegrees : Array ℕ) (stage1 stage2 quot : D) (θ : ℝ) (W : Circuit F → ℕ)
    (U : ShardTuple sys active W K) : Prop :=
  let H := logMaxHeight sys.fri.logBlowup (hidingShape sys M.extData.d prm active logDegrees)
  (∀ i j, (U i j).degree < (2 ^ (logDegrees.getD i.val 0 + 1) + 1 : ℕ)) ∧
    ∃ A ⊆ M.subgroup H,
      θ * (M.subgroup H).card ≤ A.card ∧
      ∀ a ∈ A, ∀ (i : Fin (activeIndices active).length)
        (j : Fin (W (sys.circuits.getD (activeIndices active)[i] default))),
        let gap := H - (logDegrees.getD i.val 0 + 1 + sys.fri.logBlowup)
        circWordZk M sys prm com active logDegrees stage1 stage2 quot
          ((activeIndices active)[i], i.val) j.val (M.shift * a ^ 2 ^ gap) =
          (U i j).eval (M.shift * a ^ 2 ^ gap)

variable {M sys prm}

/-- Projection preserves `InShardBallZk`. -/
theorem inShardBallZk_projShardLE {com : Compiled.Committed K D}
    {active : Array Bool} {logDegrees : Array ℕ} {stage1 stage2 quot : D} {θ : ℝ}
    {W₁ W₂ : Circuit F → ℕ} (hW : ∀ c, W₁ c ≤ W₂ c) {V : ShardTuple sys active W₂ K}
    (h : InShardBallZk M sys prm com active logDegrees stage1 stage2 quot θ W₂ V) :
    InShardBallZk M sys prm com active logDegrees stage1 stage2 quot θ W₁
      (projShardLE sys hW V) := by
  obtain ⟨hdeg, A, hA, hcard, hagree⟩ := h
  exact ⟨fun i j => hdeg i _, A, hA, hcard, fun a ha i j =>
    hagree a ha i (Fin.castLE (hW _) j)⟩

/-- The `pre ++ main` ball reads only the stage-1 and the fixed commitments. -/
theorem inShardBallZk01_congr {com com' : Compiled.Committed K D}
    {active : Array Bool} {logDegrees : Array ℕ} {stage1 stage2 stage2' quot quot' : D} {θ : ℝ}
    (h1 : com stage1 = com' stage1)
    (h3 : ∀ root, sys.preprocessedCommit = some root → com root = com' root)
    {U : ShardTuple sys active w01 K} :
    InShardBallZk M sys prm com active logDegrees stage1 stage2 quot θ w01 U ↔
      InShardBallZk M sys prm com' active logDegrees stage1 stage2' quot' θ w01 U := by
  have hw : ∀ (i : Fin (activeIndices active).length)
      (j : Fin (w01 (sys.circuits.getD (activeIndices active)[i] default))),
      circWordZk M sys prm com active logDegrees stage1 stage2 quot
          ((activeIndices active)[i], i.val) j.val =
        circWordZk M sys prm com' active logDegrees stage1 stage2' quot'
          ((activeIndices active)[i], i.val) j.val := by
    intro i j
    have hj : j.val < (sys.circuits.getD (activeIndices active)[i] default).preprocessedWidth +
        (sys.circuits.getD (activeIndices active)[i] default).mainWidth := j.isLt
    have hpw : (sys.hidingView.circuits.getD (activeIndices active)[i] default).preprocessedWidth =
        (sys.circuits.getD (activeIndices active)[i] default).preprocessedWidth := by
      simp [System.hidingView, Array.getD_eq_getD_getElem?]
      cases sys.circuits[(activeIndices active)[i]]? <;> rfl
    have hmw : (sys.hidingView.circuits.getD (activeIndices active)[i] default).mainWidth =
        (sys.circuits.getD (activeIndices active)[i] default).mainWidth := by
      simp [System.hidingView, Array.getD_eq_getD_getElem?]
      cases sys.circuits[(activeIndices active)[i]]? <;> rfl
    unfold circWordZk
    rw [hpw, hmw]
    split_ifs with ha
    · cases hpc : sys.preprocessedCommit with
      | none => rfl
      | some root => simp only; unfold StarkModel.colWord; rw [h3 root hpc]
    · unfold StarkModel.colWord; rw [h1]
  unfold InShardBallZk
  simp only [hw]

/-- The `pre ++ main ++ stage2` ball does not read the quotient commitment. -/
theorem inShardBallZk12_congr {com com' : Compiled.Committed K D}
    {active : Array Bool} {logDegrees : Array ℕ} {stage1 stage2 quot quot' : D} {θ : ℝ}
    (h1 : com stage1 = com' stage1) (h2 : com stage2 = com' stage2)
    (h3 : ∀ root, sys.preprocessedCommit = some root → com root = com' root)
    {V : ShardTuple sys active w12 K} :
    InShardBallZk M sys prm com active logDegrees stage1 stage2 quot θ w12 V ↔
      InShardBallZk M sys prm com' active logDegrees stage1 stage2 quot' θ w12 V := by
  have hw : ∀ (i : Fin (activeIndices active).length)
      (j : Fin (w12 (sys.circuits.getD (activeIndices active)[i] default))),
      circWordZk M sys prm com active logDegrees stage1 stage2 quot
          ((activeIndices active)[i], i.val) j.val =
        circWordZk M sys prm com' active logDegrees stage1 stage2 quot'
          ((activeIndices active)[i], i.val) j.val := by
    intro i j
    have hw12 : w12 (sys.hidingView.circuits.getD (activeIndices active)[i] default) =
        w12 (sys.circuits.getD (activeIndices active)[i] default) := by
      simp [System.hidingView, Array.getD_eq_getD_getElem?]
      cases sys.circuits[(activeIndices active)[i]]? <;> rfl
    have hj : j.val < w12 (sys.hidingView.circuits.getD (activeIndices active)[i] default) := by
      rw [hw12]; exact j.isLt
    unfold circWordZk
    split_ifs with ha hb
    · cases hpc : sys.preprocessedCommit with
      | none => rfl
      | some root => simp only; unfold StarkModel.colWord; rw [h3 root hpc]
    · unfold StarkModel.colWord; rw [h1]
    · unfold StarkModel.colWord; rw [h2]
  unfold InShardBallZk
  simp only [hw]

/-- **The shard-wide Johnson list bound for a hiding proof.** In the Johnson regime
`2 ^ (-lb) < θ ^ 2`, the whole shard ball, over all active circuits, widths and heights, lies in
one finset of at most `L` tuples whenever `(θ - 2 ^ (-lb)) / (θ ^ 2 - 2 ^ (-lb)) < L + 1`. -/
theorem exists_shardBallFinsetZk (com : Compiled.Committed K D)
    (active : Array Bool) (logDegrees : Array ℕ) (stage1 stage2 quot : D) {θ : ℝ}
    (W : Circuit F → ℕ) {L : ℕ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2)
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1)
    (htwo : logMaxHeight sys.fri.logBlowup (hidingShape sys M.extData.d prm active logDegrees) ≤
      TwoAdicOps.twoAdicity (F := F)) :
    ∃ S : Finset (ShardTuple sys active W K), S.card ≤ L ∧
      ∀ U : ShardTuple sys active W K,
        InShardBallZk M sys prm com active logDegrees stage1 stage2 quot θ W U → U ∈ S := by
  classical
  set lb := sys.fri.logBlowup
  set ρ : ℝ := (1 / 2 : ℝ) ^ lb
  have hLpos : 1 ≤ L := by
    have hden : 0 < θ ^ 2 - ρ := sub_pos.mpr hgap
    have hge1 : (1 : ℝ) ≤ (θ - ρ) / (θ ^ 2 - ρ) := by
      rw [le_div_iff₀ hden, one_mul]
      nlinarith
    have hlt : (1 : ℝ) < (L : ℝ) + 1 := lt_of_le_of_lt hge1 hL
    have : 0 < L := by exact_mod_cast (show (0 : ℝ) < L by linarith)
    omega
  rcases Nat.eq_zero_or_pos (activeIndices active).length with h0 | hpos
  · let U₀ : ShardTuple sys active W K := fun i => absurd (by omega : i.val < 0) (Nat.not_lt_zero _)
    refine ⟨{U₀}, by simpa using hLpos, fun U _ => Finset.mem_singleton.mpr ?_⟩
    funext i
    exact absurd (by omega : i.val < 0) (Nat.not_lt_zero _)
  set H := logMaxHeight lb (hidingShape sys M.extData.d prm active logDegrees)
  have hki_le : ∀ i : Fin (activeIndices active).length,
      logDegrees.getD i.val 0 + 1 + lb ≤ H := fun i =>
    height_le_logMaxHeight_of_memZk (prm := prm) (d := M.extData.d)
      (getElem_mem_zipIdx (activeIndices active) i)
  have hlb_le : lb ≤ H := (Nat.le_add_left _ _).trans (hki_le ⟨0, hpos⟩)
  set D₀ := M.subgroup H
  have hcard : D₀.card = 2 ^ H := M.card_subgroup htwo
  set A : ℕ := ⌈θ * (D₀.card : ℝ)⌉₊
  have hρn : ρ * (D₀.card : ℝ) = (2 : ℝ) ^ (H - lb) := by
    have hH : H = (H - lb) + lb := (Nat.sub_add_cancel hlb_le).symm
    rw [hcard]
    conv_lhs => rw [hH]
    rw [Nat.cast_pow, Nat.cast_ofNat, pow_add, ← mul_assoc, mul_comm ρ, mul_assoc]
    dsimp only [ρ]
    rw [← mul_pow, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_pow, mul_one]
  have hθA : θ * (D₀.card : ℝ) ≤ A := Nat.le_ceil _
  let Idx := Σ i : Fin (activeIndices active).length,
    Fin (W (sys.circuits.getD (activeIndices active)[i] default))
  let e : Idx ≃ Fin (Fintype.card Idx) := Fintype.equivFin Idx
  let pullback : ShardTuple sys active W K → (Fin (Fintype.card Idx) → K[X]) := fun U k =>
    let ij := e.symm k
    let gap := H - (logDegrees.getD ij.1.val 0 + 1 + lb)
    (U ij.1 ij.2).comp (C M.shift * X ^ 2 ^ gap)
  let u : Fin (Fintype.card Idx) → K → K := fun k a =>
    let ij := e.symm k
    let gap := H - (logDegrees.getD ij.1.val 0 + 1 + lb)
    circWordZk M sys prm com active logDegrees stage1 stage2 quot
      ((activeIndices active)[ij.1], ij.1.val) ij.2.val (M.shift * a ^ 2 ^ gap)
  have hinj : Function.Injective pullback := by
    intro U₁ U₂ h12
    funext i j
    have hk_aux : ∀ x : Idx, x = ⟨i, j⟩ →
        (U₁ x.1 x.2).comp (C M.shift * X ^ 2 ^ (H - (logDegrees.getD x.1.val 0 + 1 + lb))) =
        (U₂ x.1 x.2).comp (C M.shift * X ^ 2 ^ (H - (logDegrees.getD x.1.val 0 + 1 + lb))) →
        (U₁ i j).comp (C M.shift * X ^ 2 ^ (H - (logDegrees.getD i.val 0 + 1 + lb))) =
        (U₂ i j).comp (C M.shift * X ^ 2 ^ (H - (logDegrees.getD i.val 0 + 1 + lb))) := by
      rintro _ rfl h; exact h
    have hk := hk_aux (e.symm (e ⟨i, j⟩)) (Equiv.symm_apply_apply e ⟨i, j⟩)
      (congrFun h12 (e ⟨i, j⟩))
    exact comp_C_mul_X_pow_injective M.shift_ne Nat.one_le_two_pow hk
  have hsub : ∀ t : Finset (ShardTuple sys active W K),
      (∀ U ∈ t, InShardBallZk M sys prm com active logDegrees stage1 stage2 quot θ W U) →
      t.card ≤ L := by
    intro t ht
    have hJ : D₀.card * ((2 ^ (H - lb) + 1) - 1) < A ^ 2 := by
      have hA0 : (0 : ℝ) ≤ θ * D₀.card := by positivity
      have hlt : (D₀.card : ℝ) * (2 : ℝ) ^ (H - lb) < (A : ℝ) ^ 2 := by
        have h1 : (D₀.card : ℝ) * (2 : ℝ) ^ (H - lb) = ρ * (D₀.card : ℝ) ^ 2 := by
          rw [← hρn]; ring
        have h2 : ρ * (D₀.card : ℝ) ^ 2 < θ ^ 2 * (D₀.card : ℝ) ^ 2 :=
          mul_lt_mul_of_pos_right hgap (by rw [hcard]; positivity)
        have h3 : θ ^ 2 * (D₀.card : ℝ) ^ 2 ≤ (A : ℝ) ^ 2 := by
          rw [← mul_pow]; exact pow_le_pow_left₀ hA0 hθA 2
        linarith
      rw [Nat.add_sub_cancel]
      exact_mod_cast hlt
    have hj := card_correlatedTuples_le_johnson (D := D₀) (d := 2 ^ (H - lb) + 1) (A := A)
      (u := u) hJ (L := t.image pullback)
      (fun v hv k => by
        obtain ⟨U, hU, rfl⟩ := Finset.mem_image.mp hv
        have hki := hki_le (e.symm k).1
        have hdeg := degree_comp_C_mul_X_pow_lt (s := M.shift)
          (gap := H - (logDegrees.getD (e.symm k).1.val 0 + 1 + lb))
          ((ht U hU).1 (e.symm k).1 (e.symm k).2)
        have hsum : logDegrees.getD (e.symm k).1.val 0 + 1 +
            (H - (logDegrees.getD (e.symm k).1.val 0 + 1 + lb)) = H - lb := by omega
        rwa [hsum] at hdeg)
      (fun v hv => by
        obtain ⟨U, hU, rfl⟩ := Finset.mem_image.mp hv
        obtain ⟨-, B, hBD, hB, hagree⟩ := ht U hU
        have hBsub : B ⊆ tupleAgreeSet D₀ u (pullback U) := fun a ha => by
          refine Finset.mem_filter.mpr ⟨hBD ha, fun k => ?_⟩
          have h1 := hagree a ha (e.symm k).1 (e.symm k).2
          simpa [u, pullback, eval_comp, eval_mul, eval_C, eval_pow, eval_X] using h1
        exact (Nat.ceil_le.mpr hB).trans (Finset.card_le_card hBsub))
    rw [Finset.card_image_of_injective t hinj] at hj
    have hrel := johnsonListBound_le_rel' (n := D₀.card) (d := 2 ^ (H - lb) + 1) (A := A)
      (ρ := ρ) (θ := θ) (by rw [hcard]; positivity) hθ0 hθ1
      (by rw [Nat.add_sub_cancel, hρn]; push_cast; rfl) hgap hθA
    have hlt : (t.card : ℝ) < L + 1 := lt_of_le_of_lt ((Nat.cast_le.mpr hj).trans hrel) hL
    exact Nat.lt_succ_iff.mp (by exact_mod_cast hlt)
  have hfin : {U : ShardTuple sys active W K |
      InShardBallZk M sys prm com active logDegrees stage1 stage2 quot θ W U}.Finite := by
    by_contra hinf
    obtain ⟨t, ht, htc⟩ := Set.Infinite.exists_subset_card_eq hinf (L + 1)
    have := hsub t fun U hU => ht hU
    omega
  exact ⟨hfin.toFinset, hsub _ fun U hU => (Set.Finite.mem_toFinset hfin).mp hU,
    fun U hU => (Set.Finite.mem_toFinset hfin).mpr hU⟩

end ShardBallZk

/-! ## 2. The `β` and `γ` rounds over the `pre ++ main` ball -/

section ShardLookupZk

variable [Inhabited D] {M : StarkModel F EF K} {sys : System F D} {prm : HidingParams}

/-- **The `β` round of a hiding shard in the Johnson regime.** At most a fraction
`L · 2 · itemBound / |K|` of `β` make `balPoly` vanish for some unbalanced `pre ++ main` tuple of
the shard's hiding ball. -/
theorem fractionLE_shardBalPoly_betaZk [Fintype K] {θ : ℝ} {L : ℕ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2)
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1)
    {B : Bounds} {com : Compiled.Committed K D} {pre : BatchPreamble F D} (hpre : PreOk sys B pre)
    {h : ShardHeader F D} (hh : h ∈ pre.headers)
    (hH : logMaxHeight sys.fri.logBlowup (hidingShape sys M.extData.d prm h.active h.logDegrees) ≤
      TwoAdicOps.twoAdicity (F := F)) :
    FractionLE
      (fun β : K =>
        ∃ U : ShardTuple sys h.active w01 K,
          InShardBallZk M sys prm com h.active h.logDegrees h.stage1Commit default default θ w01
              U ∧
            ¬ Balanced (allTupleItems M sys pre h U) ∧
            (balPoly (allTupleItems M sys pre h U)).eval (C β) = 0)
      (L * ((2 * itemBound sys B : ℕ) / Fintype.card K)) := by
  obtain ⟨S, hS, hmemS⟩ := exists_shardBallFinsetZk (M := M) (sys := sys) (prm := prm) com
    h.active h.logDegrees h.stage1Commit default default w01 hθ0 hθ1 hgap hL hH
  have hone : ∀ U ∈ S, FractionLE (fun β : K =>
      InShardBallZk M sys prm com h.active h.logDegrees h.stage1Commit default default θ w01 U ∧
        ¬ Balanced (allTupleItems M sys pre h U) ∧
        (balPoly (allTupleItems M sys pre h U)).eval (C β) = 0)
      ((2 * itemBound sys B : ℕ) / Fintype.card K) := by
    intro U _
    by_cases hnb : ¬ Balanced (allTupleItems M sys pre h U)
    · have hle : ((2 * (allTupleItems M sys pre h U).length : ℕ) : ℝ) / Fintype.card K ≤
          ((2 * itemBound sys B : ℕ) : ℝ) / Fintype.card K :=
        div_le_div_of_nonneg_right
          (Nat.cast_le.mpr (Nat.mul_le_mul_left 2 (length_allTupleItems_le hpre hh U)))
          (Nat.cast_nonneg _)
      exact ((fractionLE_balPoly_beta hnb).mono_left fun β hβ => hβ.2.2).mono_right hle
    · exact (FractionLE.false.mono_right (by positivity)).mono_left fun β hβ => hnb hβ.2.1
  refine (fractionLE_exists_mem_finset (by positivity) hS hone).mono_left fun β hβ => ?_
  obtain ⟨U, hU, hnb, h0⟩ := hβ
  exact ⟨U, hmemS U hU, hU, hnb, h0⟩

/-- **The `γ` round of a hiding shard in the Johnson regime.** Given `β` outside the bad set of
`fractionLE_shardBalPoly_betaZk`, at most a fraction `L · 2 · itemBound · lenBound / |K|` of `γ`
make the evaluated `balPoly` vanish for some unbalanced tuple of the ball. -/
theorem fractionLE_shardBalPoly_gammaZk [Fintype K] {θ : ℝ} {L : ℕ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2)
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1)
    {B : Bounds} {com : Compiled.Committed K D} {pre : BatchPreamble F D} (hpre : PreOk sys B pre)
    {h : ShardHeader F D} (hh : h ∈ pre.headers)
    (hH : logMaxHeight sys.fri.logBlowup (hidingShape sys M.extData.d prm h.active h.logDegrees) ≤
      TwoAdicOps.twoAdicity (F := F)) {β : K}
    (hβ : ∀ U : ShardTuple sys h.active w01 K,
      InShardBallZk M sys prm com h.active h.logDegrees h.stage1Commit default default θ w01 U →
      ¬ Balanced (allTupleItems M sys pre h U) →
      (balPoly (allTupleItems M sys pre h U)).eval (C β) ≠ 0) :
    FractionLE
      (fun γ : K =>
        ∃ U : ShardTuple sys h.active w01 K,
          InShardBallZk M sys prm com h.active h.logDegrees h.stage1Commit default default θ w01
              U ∧
            ¬ Balanced (allTupleItems M sys pre h U) ∧
            ((balPoly (allTupleItems M sys pre h U)).eval (C β)).eval γ = 0)
      (L * ((2 * itemBound sys B * lenBound sys B : ℕ) / Fintype.card K)) := by
  obtain ⟨S, hS, hmemS⟩ := exists_shardBallFinsetZk (M := M) (sys := sys) (prm := prm) com
    h.active h.logDegrees h.stage1Commit default default w01 hθ0 hθ1 hgap hL hH
  have hone : ∀ U ∈ S, FractionLE (fun γ : K =>
      InShardBallZk M sys prm com h.active h.logDegrees h.stage1Commit default default θ w01 U ∧
        ¬ Balanced (allTupleItems M sys pre h U) ∧
        ((balPoly (allTupleItems M sys pre h U)).eval (C β)).eval γ = 0)
      ((2 * itemBound sys B * lenBound sys B : ℕ) / Fintype.card K) := by
    intro U _
    by_cases hcond :
        InShardBallZk M sys prm com h.active h.logDegrees h.stage1Commit default default θ w01 U ∧
          ¬ Balanced (allTupleItems M sys pre h U)
    · have hle : ((2 * (allTupleItems M sys pre h U).length * lenBound sys B : ℕ) : ℝ) /
            Fintype.card K ≤
          ((2 * itemBound sys B * lenBound sys B : ℕ) : ℝ) / Fintype.card K :=
        div_le_div_of_nonneg_right
          (Nat.cast_le.mpr (Nat.mul_le_mul_right _
            (Nat.mul_le_mul_left 2 (length_allTupleItems_le hpre hh U))))
          (Nat.cast_nonneg _)
      exact ((fractionLE_balPoly_gamma (length_args_allTupleItems_le hpre hh U)
        (hβ U hcond.1 hcond.2)).mono_left fun γ hγ => hγ.2.2).mono_right hle
    · exact (FractionLE.false.mono_right (by positivity)).mono_left fun γ hγ =>
        hcond ⟨hγ.1, hγ.2.1⟩
  refine (fractionLE_exists_mem_finset (by positivity) hS hone).mono_left fun γ hγ => ?_
  obtain ⟨U, hU, hnb, h0⟩ := hγ
  exact ⟨U, hmemS U hU, hU, hnb, h0⟩

end ShardLookupZk

/-! ## 3. Shard-wide failure events of the hiding check -/

section ShardEventsZk

variable [Inhabited D] (M : StarkModel F EF K) (sys : System F D) (prm : HidingParams)

/-- **Shard-wide constraint failure of a hiding proof.** For every `pre ++ main ++ stage2` tuple
of the hiding ball, some active circuit fails some constraint of the circuit of the hiding check
on some row. -/
def ShardCFailJZk (θ : ℝ) (com : Compiled.Committed K D) (active : Array Bool)
    (logDegrees : Array ℕ) (stage1 stage2 quot : D) (β γ acc0 : K) (accs : Array K) : Prop :=
  ∀ V : ShardTuple sys active w12 K,
    InShardBallZk M sys prm com active logDegrees stage1 stage2 quot θ w12 V →
    ∃ i : Fin (activeIndices active).length,
      CircCFail M sys.hidingView logDegrees β γ acc0 accs ((activeIndices active)[i], i.val)
        (colsOfTuple (sys.circuits.getD (activeIndices active)[i] default).hidingView
          (qwOf M (sys.circuits.getD (activeIndices active)[i] default).hidingView) (V i))

/-- **Shard-wide `α` failure of a hiding proof.** -/
def ShardAFailJZk (θ : ℝ) (com : Compiled.Committed K D) (active : Array Bool)
    (logDegrees : Array ℕ) (stage1 stage2 quot : D) (β γ acc0 : K) (accs : Array K)
    (α : K) : Prop :=
  ∀ V : ShardTuple sys active w12 K,
    InShardBallZk M sys prm com active logDegrees stage1 stage2 quot θ w12 V →
    ∃ i : Fin (activeIndices active).length,
      CircAFail M sys.hidingView logDegrees β γ acc0 accs ((activeIndices active)[i], i.val)
        (colsOfTuple (sys.circuits.getD (activeIndices active)[i] default).hidingView
          (qwOf M (sys.circuits.getD (activeIndices active)[i] default).hidingView) (V i)) α

/-- **Shard-wide `ζ` failure of a hiding proof**, over tuples with the `2 q_zk` quotient chunks
of each circuit. -/
def ShardZFailJZk (θ : ℝ) (com : Compiled.Committed K D) (active : Array Bool)
    (logDegrees : Array ℕ) (stage1 stage2 quot : D) (β γ acc0 : K) (accs : Array K)
    (α ζ : K) : Prop :=
  ∀ W : ShardTuple sys active (fun c => w12 c + qwOf M c.hidingView) K,
    InShardBallZk M sys prm com active logDegrees stage1 stage2 quot θ
        (fun c => w12 c + qwOf M c.hidingView) W →
    ∃ i : Fin (activeIndices active).length,
      CircZFail M sys.hidingView logDegrees β γ acc0 accs ((activeIndices active)[i], i.val)
        (colsOfTuple (sys.circuits.getD (activeIndices active)[i] default).hidingView
          (qwOf M (sys.circuits.getD (activeIndices active)[i] default).hidingView) (W i)) α ζ

variable {M sys prm}

/-- `ShardCFailJZk` reads only the stage-1, stage-2 and fixed commitments. -/
theorem shardCFailJZk_congr {θ : ℝ} {com com' : Compiled.Committed K D} {active : Array Bool}
    {logDegrees : Array ℕ} {stage1 stage2 quot quot' : D} {β γ acc0 : K} {accs : Array K}
    (h1 : com stage1 = com' stage1) (h2 : com stage2 = com' stage2)
    (h3 : ∀ root, sys.preprocessedCommit = some root → com root = com' root) :
    ShardCFailJZk M sys prm θ com active logDegrees stage1 stage2 quot β γ acc0 accs ↔
      ShardCFailJZk M sys prm θ com' active logDegrees stage1 stage2 quot' β γ acc0 accs :=
  forall_congr' fun _ => imp_congr_left (inShardBallZk12_congr h1 h2 h3)

/-- `ShardAFailJZk` reads only the stage-1, stage-2 and fixed commitments. -/
theorem shardAFailJZk_congr {θ : ℝ} {com com' : Compiled.Committed K D} {active : Array Bool}
    {logDegrees : Array ℕ} {stage1 stage2 quot quot' : D} {β γ acc0 : K} {accs : Array K}
    {α : K} (h1 : com stage1 = com' stage1) (h2 : com stage2 = com' stage2)
    (h3 : ∀ root, sys.preprocessedCommit = some root → com root = com' root) :
    ShardAFailJZk M sys prm θ com active logDegrees stage1 stage2 quot β γ acc0 accs α ↔
      ShardAFailJZk M sys prm θ com' active logDegrees stage1 stage2 quot' β γ acc0 accs α :=
  forall_congr' fun _ => imp_congr_left (inShardBallZk12_congr h1 h2 h3)

/-- An entry of a list of numbers is at most their maximum. -/
private theorem le_foldr_maxSZk {l : List ℕ} {a : ℕ} (h : a ∈ l) : a ≤ l.foldr max 0 := by
  induction l with
  | nil => cases h
  | cons b l ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_max_left _ _
    · exact (ih h).trans (Nat.le_max_right _ _)

/-- **The `α` round for the shard-wide hiding ball**: given `ShardCFailJZk`, at most a fraction
`L · (constraintBound - 1) / |K|` of `α` leave some tuple of the ball with every folded
constraint vanishing. -/
theorem fractionLE_shardAlphaFailJZk [Fintype K] {θ : ℝ} {L : ℕ} {com : Compiled.Committed K D}
    {active : Array Bool} {logDegrees : Array ℕ} {stage1 stage2 quot : D} {β γ acc0 : K}
    {accs : Array K} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2)
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1)
    (htwo : logMaxHeight sys.fri.logBlowup (hidingShape sys M.extData.d prm active logDegrees) ≤
      TwoAdicOps.twoAdicity (F := F))
    (hact : active.size ≤ sys.circuits.size)
    (h : ShardCFailJZk M sys prm θ com active logDegrees stage1 stage2 quot β γ acc0 accs) :
    FractionLE
      (fun α : K =>
        ¬ ShardAFailJZk M sys prm θ com active logDegrees stage1 stage2 quot β γ acc0 accs α)
      (L * ((constraintBound sys M.extData.d - 1 : ℕ) / Fintype.card K)) := by
  have hact' : active.size ≤ sys.hidingView.circuits.size := by
    rw [size_circuits_hidingView]; exact hact
  obtain ⟨S, hS, hmemS⟩ := exists_shardBallFinsetZk (M := M) (sys := sys) (prm := prm) com
    active logDegrees stage1 stage2 quot w12 hθ0 hθ1 hgap hL htwo
  have hone : ∀ V ∈ S, FractionLE (fun α : K =>
      InShardBallZk M sys prm com active logDegrees stage1 stage2 quot θ w12 V ∧
        ∀ i : Fin (activeIndices active).length,
          ¬ CircAFail M sys.hidingView logDegrees β γ acc0 accs ((activeIndices active)[i], i.val)
            (colsOfTuple (sys.circuits.getD (activeIndices active)[i] default).hidingView
              (qwOf M (sys.circuits.getD (activeIndices active)[i] default).hidingView) (V i)) α)
      ((constraintBound sys M.extData.d - 1 : ℕ) / Fintype.card K) := by
    intro V _
    by_cases hV : InShardBallZk M sys prm com active logDegrees stage1 stage2 quot θ w12 V
    · obtain ⟨i, r, hr, idx, hne⟩ := h V hV
      have hp : ((activeIndices active)[i], i.val) ∈ (activeIndices active).zipIdx :=
        getElem_mem_zipIdx (activeIndices active) i
      have hsize : (circRowVals M sys.hidingView logDegrees β γ acc0 accs
          ((activeIndices active)[i], i.val)
          (colsOfTuple (sys.circuits.getD (activeIndices active)[i] default).hidingView
            (qwOf M (sys.circuits.getD (activeIndices active)[i] default).hidingView) (V i))
          (M.gen (logDegrees.getD i.val 0) ^ r)).size ≤ constraintBound sys M.extData.d := by
        rw [circRowVals, size_constraintVals, ← constraintBound_hidingView]
        exact le_foldr_maxSZk (List.mem_map_of_mem
          (f := fun c : Circuit F =>
            c.graph.zeros.size + lookupGroups c.graph.lookups.size c.lookupGroupSize *
              M.extData.d)
          (getD_mem_circuitsJ hact' hp))
      have hle : (((circRowVals M sys.hidingView logDegrees β γ acc0 accs
          ((activeIndices active)[i], i.val)
          (colsOfTuple (sys.circuits.getD (activeIndices active)[i] default).hidingView
            (qwOf M (sys.circuits.getD (activeIndices active)[i] default).hidingView) (V i))
          (M.gen (logDegrees.getD i.val 0) ^ r)).size - 1 : ℕ) : ℝ) / Fintype.card K ≤
          ((constraintBound sys M.extData.d - 1 : ℕ) : ℝ) / Fintype.card K :=
        div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le_sub_right hsize 1))
          (Nat.cast_nonneg _)
      refine ((fractionLE_foldAlpha _ ⟨idx, hne⟩).mono_left fun α hα' => ?_).mono_right hle
      by_contra hfold
      exact hα'.2 i ⟨r, hr, hfold⟩
    · exact (FractionLE.false.mono_right (by positivity)).mono_left fun α h => hV h.1
  refine (fractionLE_exists_mem_finset (by positivity) hS hone).mono_left fun α hα => ?_
  by_contra hno
  refine hα fun V hV => ?_
  by_contra hfail
  push Not at hfail
  exact hno ⟨V, hmemS V hV, hV, hfail⟩

/-- **The `ζ` round for the shard-wide hiding ball**: given `ShardAFailJZk`, at most a fraction
`L · zetaBoundZk / |K|` of `ζ` leave some tuple (with quotient chunks) of the ball passing the
check at `ζ` for every active circuit. -/
theorem fractionLE_shardZetaFailJZk [Fintype K] {θ : ℝ} {L : ℕ} {com : Compiled.Committed K D}
    {active : Array Bool} {logDegrees : Array ℕ} {stage1 stage2 quot : D} {β γ acc0 : K}
    {accs : Array K} {α : K} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2)
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1)
    (htwo : logMaxHeight sys.fri.logBlowup (hidingShape sys M.extData.d prm active logDegrees) ≤
      TwoAdicOps.twoAdicity (F := F))
    (hact : active.size ≤ sys.circuits.size)
    (hdeg : ∀ pos, logDegrees.getD pos 0 ≤ sys.maxLogDegree)
    (h : ShardAFailJZk M sys prm θ com active logDegrees stage1 stage2 quot β γ acc0 accs α) :
    FractionLE
      (fun ζ : K =>
        ¬ ShardZFailJZk M sys prm θ com active logDegrees stage1 stage2 quot β γ acc0 accs α ζ)
      (L * (zetaBoundZk sys / Fintype.card K)) := by
  have hact' : active.size ≤ sys.hidingView.circuits.size := by
    rw [size_circuits_hidingView]; exact hact
  have hW : ∀ c : Circuit F, w12 c ≤ w12 c + qwOf M c.hidingView := fun c => Nat.le_add_right _ _
  obtain ⟨S, hS, hmemS⟩ := exists_shardBallFinsetZk (M := M) (sys := sys) (prm := prm) com
    active logDegrees stage1 stage2 quot (fun c => w12 c + qwOf M c.hidingView) hθ0 hθ1 hgap hL
    htwo
  have hone : ∀ W ∈ S, FractionLE (fun ζ : K =>
      InShardBallZk M sys prm com active logDegrees stage1 stage2 quot θ
          (fun c => w12 c + qwOf M c.hidingView) W ∧
        ∀ i : Fin (activeIndices active).length,
          ¬ CircZFail M sys.hidingView logDegrees β γ acc0 accs ((activeIndices active)[i], i.val)
            (colsOfTuple (sys.circuits.getD (activeIndices active)[i] default).hidingView
              (qwOf M (sys.circuits.getD (activeIndices active)[i] default).hidingView) (W i)) α ζ)
      (zetaBoundZk sys / Fintype.card K) := by
    intro W _
    by_cases hWb : InShardBallZk M sys prm com active logDegrees stage1 stage2 quot θ
        (fun c => w12 c + qwOf M c.hidingView) W
    · obtain ⟨i, hAi⟩ := h (projShardLE sys hW W) (inShardBallZk_projShardLE hW hWb)
      set c' := (sys.circuits.getD (activeIndices active)[i] default).hidingView
      set c := sys.hidingView.circuits.getD (activeIndices active)[i] default
      set k := logDegrees.getD i.val 0
      have hp : ((activeIndices active)[i], i.val) ∈ (activeIndices active).zipIdx :=
        getElem_mem_zipIdx (activeIndices active) i
      have hh : k + 1 + sys.fri.logBlowup ≤ TwoAdicOps.twoAdicity (F := F) :=
        (height_le_logMaxHeight_of_memZk (prm := prm) (d := M.extData.d) hp).trans htwo
      have hprim : IsPrimitiveRoot (M.gen k) (2 ^ k) := M.generator _ (by omega)
      have hbound : (c.zetaDegree (2 ^ k) (2 ^ (k + 1)) : ℝ) / Fintype.card K ≤
          zetaBoundZk sys / Fintype.card K := by
        refine div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) (Nat.cast_nonneg _)
        exact (le_foldr_maxSZk (List.mem_map_of_mem
          (f := fun k => c.zetaDegree (2 ^ k) (2 ^ (k + 1)))
          (List.mem_range.mpr (Nat.lt_succ_of_le (hdeg i.val))))).trans
          (le_foldr_maxSZk (List.mem_map_of_mem
            (f := fun c : Circuit F =>
              ((List.range (sys.maxLogDegree + 1)).map fun k =>
                c.zetaDegree (2 ^ k) (2 ^ (k + 1))).foldr max 0)
            (getD_mem_circuitsJ hact' hp)))
      obtain ⟨hpre, hmain, hs2⟩ := colsOfTuple_projTuple c' (qwOf M c') (W i)
      obtain ⟨r, -, hne⟩ := (circAFail_congr hpre hmain hs2).mp hAi
      refine ((fractionLE_zeta (n := 2 ^ k) M.base.toModel M.extData.basis M.extData.d
        M.extData.table c (M.gen k) (degLE_colsOfTuple c' (qwOf M c') (hWb.1 i))
        (shardPublics M β γ acc0 accs i.val)
        (deltaScaled M.extData.d (2 ^ k) (M.gen k) (shardPublics M β γ acc0 accs i.val)) α
        ⟨M.gen k ^ r, ?_, ?_⟩).mono_left fun ζ hζ' => ?_).mono_right hbound
      · rw [← pow_mul, mul_comm, pow_mul, hprim.pow_eq_one, one_pow]
      · rw [eval_compPoly]; exact hne
      · by_contra hfail; exact hζ'.2 i hfail
    · exact (FractionLE.false.mono_right (by positivity)).mono_left fun ζ h => hWb h.1
  refine (fractionLE_exists_mem_finset (by positivity) hS hone).mono_left fun ζ hζ => ?_
  by_contra hno
  refine hζ fun W hW => ?_
  by_contra hfail
  push Not at hfail
  exact hno ⟨W, hmemS W hW, hW, hfail⟩

end ShardEventsZk

end Cryptix.CertiFRI.Exec.Stark

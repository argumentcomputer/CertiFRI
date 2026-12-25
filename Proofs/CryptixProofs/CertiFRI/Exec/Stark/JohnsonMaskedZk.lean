import CryptixProofs.CertiFRI.Exec.Stark.MaskedZk
import CryptixProofs.CertiFRI.Exec.Stark.JohnsonShardBallZk

/-!
# Shard-wide Johnson balls with the boundary mask

With more than one active circuit, the check at `ζ` of a hiding proof reads the boundary mask
(`circuitOkMasked`): the matrix after the lookup traces under the stage-2 commitment, of
`(n - 1) * d` columns on the smallest trace domain, committed at log-height `kmin + 1`
(`hidingShape`). Its columns enter the Johnson ball of the shard as one more family of words,
read at its own height and pulled back to the top subgroup like the columns of the circuits
(`InShardBallZkMasked`). The ball of pairs (circuit tuple, mask tuple) still has at most `L`
members (`exists_shardBallMaskedFinsetZk`, an instance of the pulled-back Johnson bound
`exists_pulledBallFinset` for any finite family of words at any heights), so the rounds of `α`
and `ζ` keep the factor `L`.

The masked events quantify over the pairs of the ball: for every pair some active circuit fails
its masked check with the circuit's columns and the shared mask tuple. Their negation gives one
mask shared by all circuits, which is what the telescoping of the masks
(`lookupSum_of_forall_not_circCFailMasked`) needs.

## Contents

* `exists_pulledBallFinset`: the Johnson list bound for any finite family of words, each at a
  height at most the top height, pulled back to the top subgroup.
* `maskMinHeight`, `maskWidthZk`, `maskWordZk`: the height, the width and the committed words of
  the boundary mask.
* `InShardBallZkMasked`, `exists_shardBallMaskedFinsetZk`, `inShardBallZk_of_masked`,
  `inShardBallZkMasked_projShardLE`, `inShardBallZkMasked12_congr`.
* `ShardCFailJZkMasked`, `ShardAFailJZkMasked`, `ShardZFailJZkMasked`.
* `zetaBoundZkMasked`, `zetaBoundZk_le_zetaBoundZkMasked`.
* `fractionLE_shardAlphaFailJZkMasked`: `L * (constraintBound - 1) / |K|`;
  `fractionLE_shardZetaFailJZkMasked`: `L * zetaBoundZkMasked / |K|`.

## Hypotheses

The `ζ` round needs one trace height per active circuit (`logDegrees.size = n`, a field of
`HeaderOk`), so that the smallest trace height is at most that of every active circuit and the
mask columns have degree at most `2 ^ (k + 1)` for every active circuit.
-/

namespace Cryptix.CertiFRI.Exec.Stark

open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Oracle Polynomial

variable {F EF D K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Field K] [DecidableEq K]

/-! ## The pulled-back Johnson bound for any family of words -/

section Pulled

/-- **The Johnson list bound for a finite family of words at several heights.** Words `u i` are
read at log-heights `h i + lb ≤ H` and pulled back to the top subgroup of `2 ^ H` points along
`a ↦ shift · a ^ 2 ^ (H - (h i + lb))`. In the Johnson regime, the families of polynomials of
degree at most `2 ^ h i` agreeing with the pulled-back words on one set holding a fraction `θ` of
the top subgroup lie in a finset of at most `L` families. -/
theorem exists_pulledBallFinset (M : StarkModel F EF K) (lb H : ℕ) {ι : Type} [Fintype ι]
    (h : ι → ℕ) (hh : ∀ i, h i + lb ≤ H) (u : ι → K → K) {θ : ℝ} {L : ℕ} (hθ0 : 0 < θ)
    (hθ1 : θ ≤ 1) (hgap : (1 / 2 : ℝ) ^ lb < θ ^ 2)
    (hL : (θ - (1 / 2 : ℝ) ^ lb) / (θ ^ 2 - (1 / 2 : ℝ) ^ lb) < L + 1)
    (htwo : H ≤ TwoAdicOps.twoAdicity (F := F)) :
    ∃ S : Finset (ι → K[X]), S.card ≤ L ∧ ∀ v : ι → K[X],
      (∀ i, (v i).degree < (2 ^ h i + 1 : ℕ)) →
      (∃ A ⊆ M.subgroup H, θ * (M.subgroup H).card ≤ A.card ∧ ∀ a ∈ A, ∀ i,
        u i (M.shift * a ^ 2 ^ (H - (h i + lb))) =
          (v i).eval (M.shift * a ^ 2 ^ (H - (h i + lb)))) →
      v ∈ S := by
  classical
  set ρ : ℝ := (1 / 2 : ℝ) ^ lb
  have hLpos : 1 ≤ L := by
    have hden : 0 < θ ^ 2 - ρ := sub_pos.mpr hgap
    have hge1 : (1 : ℝ) ≤ (θ - ρ) / (θ ^ 2 - ρ) := by
      rw [le_div_iff₀ hden, one_mul]
      nlinarith
    have hlt : (1 : ℝ) < (L : ℝ) + 1 := lt_of_le_of_lt hge1 hL
    have : 0 < L := by exact_mod_cast (show (0 : ℝ) < L by linarith)
    omega
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · refine ⟨{fun i => isEmptyElim i}, by simpa using hLpos, fun v _ _ => ?_⟩
    rw [Finset.mem_singleton]
    funext i
    exact isEmptyElim i
  have hlb_le : lb ≤ H := (Nat.le_add_left _ _).trans (hh i₀)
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
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let pullback : (ι → K[X]) → (Fin (Fintype.card ι) → K[X]) := fun v k =>
    (v (e.symm k)).comp (C M.shift * X ^ 2 ^ (H - (h (e.symm k) + lb)))
  let uu : Fin (Fintype.card ι) → K → K := fun k a =>
    u (e.symm k) (M.shift * a ^ 2 ^ (H - (h (e.symm k) + lb)))
  have hinj : Function.Injective pullback := by
    intro v₁ v₂ h12
    funext i
    have hk := congrFun h12 (e i)
    simp only [pullback, Equiv.symm_apply_apply] at hk
    exact comp_C_mul_X_pow_injective M.shift_ne Nat.one_le_two_pow hk
  let Ball : (ι → K[X]) → Prop := fun v => (∀ i, (v i).degree < (2 ^ h i + 1 : ℕ)) ∧
    ∃ A ⊆ M.subgroup H, θ * (M.subgroup H).card ≤ A.card ∧ ∀ a ∈ A, ∀ i,
      u i (M.shift * a ^ 2 ^ (H - (h i + lb))) = (v i).eval (M.shift * a ^ 2 ^ (H - (h i + lb)))
  have hsub : ∀ t : Finset (ι → K[X]), (∀ v ∈ t, Ball v) → t.card ≤ L := by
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
      (u := uu) hJ (L := t.image pullback)
      (fun w hw k => by
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
        have hki := hh (e.symm k)
        have hdeg := degree_comp_C_mul_X_pow_lt (s := M.shift)
          (gap := H - (h (e.symm k) + lb)) ((ht v hv).1 (e.symm k))
        have hsum : h (e.symm k) + (H - (h (e.symm k) + lb)) = H - lb := by omega
        rwa [hsum] at hdeg)
      (fun w hw => by
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
        obtain ⟨-, B, hBD, hB, hagree⟩ := ht v hv
        have hBsub : B ⊆ tupleAgreeSet D₀ uu (pullback v) := fun a ha => by
          refine Finset.mem_filter.mpr ⟨hBD ha, fun k => ?_⟩
          have h1 := hagree a ha (e.symm k)
          simpa [uu, pullback, eval_comp, eval_mul, eval_C, eval_pow, eval_X] using h1
        exact (Nat.ceil_le.mpr hB).trans (Finset.card_le_card hBsub))
    rw [Finset.card_image_of_injective t hinj] at hj
    have hrel := johnsonListBound_le_rel' (n := D₀.card) (d := 2 ^ (H - lb) + 1) (A := A)
      (ρ := ρ) (θ := θ) (by rw [hcard]; positivity) hθ0 hθ1
      (by rw [Nat.add_sub_cancel, hρn]; push_cast; rfl) hgap hθA
    have hlt : (t.card : ℝ) < L + 1 := lt_of_le_of_lt ((Nat.cast_le.mpr hj).trans hrel) hL
    exact Nat.lt_succ_iff.mp (by exact_mod_cast hlt)
  have hfin : {v : ι → K[X] | Ball v}.Finite := by
    by_contra hinf
    obtain ⟨t, ht, htc⟩ := Set.Infinite.exists_subset_card_eq hinf (L + 1)
    have := hsub t fun v hv => ht hv
    omega
  exact ⟨hfin.toFinset, hsub _ fun v hv => (Set.Finite.mem_toFinset hfin).mp hv,
    fun v hdeg hA => (Set.Finite.mem_toFinset hfin).mpr ⟨hdeg, hA⟩⟩

end Pulled

/-! ## The ball with the boundary mask -/

section MaskBall

/-- The smallest trace height of a proof (`minLogTraceHeight`): the boundary mask is committed
at log-height `maskMinHeight + 1`. -/
def maskMinHeight (logDegrees : Array ℕ) : ℕ := logDegrees.foldl min (logDegrees.getD 0 0)

private theorem foldl_min_le_of_mem {l : List ℕ} {a x : ℕ} (hx : x ∈ l) : l.foldl min a ≤ x := by
  induction l generalizing a with
  | nil => cases hx
  | cons b l ih =>
    rw [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | hx
    · have key : ∀ (l : List ℕ) (c : ℕ), l.foldl min c ≤ c := by
        intro l
        induction l with
        | nil => exact fun c => le_rfl
        | cons y l ih' => exact fun c => (ih' _).trans (min_le_left _ _)
      exact (key l _).trans (min_le_right _ _)
    · exact ih hx

/-- The smallest trace height is at most the trace height of every position. -/
theorem maskMinHeight_le {logDegrees : Array ℕ} {pos : ℕ} (hpos : pos < logDegrees.size) :
    maskMinHeight logDegrees ≤ logDegrees.getD pos 0 := by
  unfold maskMinHeight
  have hget : logDegrees.getD pos 0 = logDegrees[pos] := by
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hpos, Option.getD_some]
  rw [← Array.foldl_toList, hget]
  exact foldl_min_le_of_mem (Array.getElem_mem_toList hpos)

variable [Inhabited D] (M : StarkModel F EF K) (sys : System F D) (prm : HidingParams)

/-- The number of columns of the boundary mask: `(n - 1) * d` for `n` active circuits. -/
def maskWidthZk (active : Array Bool) : ℕ := ((activeIndices active).length - 1) * M.extData.d

/-- **The committed word of column `j` of the boundary mask**: the matrix after the `n` lookup
traces under the stage-2 commitment, on the coset of `2 ^ (kmin + 1 + lb)` points. -/
noncomputable def maskWordZk (com : Compiled.Committed K D) (active : Array Bool)
    (logDegrees : Array ℕ) (stage2 : D) (j : ℕ) : K → K :=
  M.colWord com stage2
    (batchDims sys.fri.logBlowup ((hidingShape sys M.extData.d prm active logDegrees).getD 1 []))
    (activeIndices active).length j (maskMinHeight logDegrees + 1 + sys.fri.logBlowup)

/-- **The shard-wide Johnson ball of a hiding proof, with the boundary mask**: pairs of a shard
tuple `V` (degree at most `2 ^ (k_i + 1)` for active circuit `i`) and a mask tuple `u` (degree at
most `2 ^ (kmin + 1)`), agreeing jointly with the committed words of the circuits and of the
mask on the pulled-back images of one set `A` of the top subgroup holding a fraction `θ` of
it. -/
def InShardBallZkMasked (com : Compiled.Committed K D) (active : Array Bool)
    (logDegrees : Array ℕ) (stage1 stage2 quot : D) (θ : ℝ) (W : Circuit F → ℕ)
    (V : ShardTuple sys active W K) (u : Fin (maskWidthZk M active) → K[X]) : Prop :=
  let H := logMaxHeight sys.fri.logBlowup (hidingShape sys M.extData.d prm active logDegrees)
  (∀ i j, (V i j).degree < (2 ^ (logDegrees.getD i.val 0 + 1) + 1 : ℕ)) ∧
    (∀ j, (u j).degree < (2 ^ (maskMinHeight logDegrees + 1) + 1 : ℕ)) ∧
    ∃ A ⊆ M.subgroup H,
      θ * (M.subgroup H).card ≤ A.card ∧
      (∀ a ∈ A, ∀ (i : Fin (activeIndices active).length)
        (j : Fin (W (sys.circuits.getD (activeIndices active)[i] default))),
        let gap := H - (logDegrees.getD i.val 0 + 1 + sys.fri.logBlowup)
        circWordZk M sys prm com active logDegrees stage1 stage2 quot
          ((activeIndices active)[i], i.val) j.val (M.shift * a ^ 2 ^ gap) =
          (V i j).eval (M.shift * a ^ 2 ^ gap)) ∧
      ∀ a ∈ A, ∀ j : Fin (maskWidthZk M active),
        let gap := H - (maskMinHeight logDegrees + 1 + sys.fri.logBlowup)
        maskWordZk M sys prm com active logDegrees stage2 j.val (M.shift * a ^ 2 ^ gap) =
          (u j).eval (M.shift * a ^ 2 ^ gap)

variable {M sys prm}

/-- Forgetting the mask leaves a tuple of the shard-wide ball. -/
theorem inShardBallZk_of_masked {com : Compiled.Committed K D} {active : Array Bool}
    {logDegrees : Array ℕ} {stage1 stage2 quot : D} {θ : ℝ} {W : Circuit F → ℕ}
    {V : ShardTuple sys active W K} {u : Fin (maskWidthZk M active) → K[X]}
    (h : InShardBallZkMasked M sys prm com active logDegrees stage1 stage2 quot θ W V u) :
    InShardBallZk M sys prm com active logDegrees stage1 stage2 quot θ W V := by
  obtain ⟨hdeg, -, A, hA, hcard, hagree, -⟩ := h
  exact ⟨hdeg, A, hA, hcard, hagree⟩

/-- Projection of the circuit tuple preserves `InShardBallZkMasked`. -/
theorem inShardBallZkMasked_projShardLE {com : Compiled.Committed K D}
    {active : Array Bool} {logDegrees : Array ℕ} {stage1 stage2 quot : D} {θ : ℝ}
    {W₁ W₂ : Circuit F → ℕ} (hW : ∀ c, W₁ c ≤ W₂ c) {V : ShardTuple sys active W₂ K}
    {u : Fin (maskWidthZk M active) → K[X]}
    (h : InShardBallZkMasked M sys prm com active logDegrees stage1 stage2 quot θ W₂ V u) :
    InShardBallZkMasked M sys prm com active logDegrees stage1 stage2 quot θ W₁
      (projShardLE sys hW V) u := by
  obtain ⟨hdeg, hu, A, hA, hcard, hagree, hmask⟩ := h
  exact ⟨fun i j => hdeg i _, hu, A, hA, hcard, fun a ha i j =>
    hagree a ha i (Fin.castLE (hW _) j), hmask⟩

/-- The `pre ++ main ++ stage2` ball with the mask does not read the quotient commitment. -/
theorem inShardBallZkMasked12_congr {com com' : Compiled.Committed K D}
    {active : Array Bool} {logDegrees : Array ℕ} {stage1 stage2 quot quot' : D} {θ : ℝ}
    (h1 : com stage1 = com' stage1) (h2 : com stage2 = com' stage2)
    (h3 : ∀ root, sys.preprocessedCommit = some root → com root = com' root)
    {V : ShardTuple sys active w12 K} {u : Fin (maskWidthZk M active) → K[X]} :
    InShardBallZkMasked M sys prm com active logDegrees stage1 stage2 quot θ w12 V u ↔
      InShardBallZkMasked M sys prm com' active logDegrees stage1 stage2 quot' θ w12 V u := by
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
  have hm : ∀ j, maskWordZk M sys prm com active logDegrees stage2 j =
      maskWordZk M sys prm com' active logDegrees stage2 j := by
    intro j
    unfold maskWordZk StarkModel.colWord
    rw [h2]
  unfold InShardBallZkMasked
  simp only [hw, hm]

/-- **The Johnson list bound for the shard-wide ball with the boundary mask.** In the Johnson
regime the pairs of the ball lie in one finset of at most `L` pairs. -/
theorem exists_shardBallMaskedFinsetZk (com : Compiled.Committed K D) (active : Array Bool)
    (logDegrees : Array ℕ) (stage1 stage2 quot : D) {θ : ℝ} (W : Circuit F → ℕ) {L : ℕ}
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2)
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1)
    (htwo : logMaxHeight sys.fri.logBlowup (hidingShape sys M.extData.d prm active logDegrees) ≤
      TwoAdicOps.twoAdicity (F := F)) :
    ∃ S : Finset (ShardTuple sys active W K × (Fin (maskWidthZk M active) → K[X])),
      S.card ≤ L ∧ ∀ (V : ShardTuple sys active W K) (u : Fin (maskWidthZk M active) → K[X]),
        InShardBallZkMasked M sys prm com active logDegrees stage1 stage2 quot θ W V u →
          (V, u) ∈ S := by
  classical
  let ι := (Σ i : Fin (activeIndices active).length,
    Fin (W (sys.circuits.getD (activeIndices active)[i] default))) ⊕ Fin (maskWidthZk M active)
  let hgt : ι → ℕ := fun x => match x with
    | .inl ij => logDegrees.getD ij.1.val 0 + 1
    | .inr _ => maskMinHeight logDegrees + 1
  let word : ι → K → K := fun x => match x with
    | .inl ij => circWordZk M sys prm com active logDegrees stage1 stage2 quot
        ((activeIndices active)[ij.1], ij.1.val) ij.2.val
    | .inr j => maskWordZk M sys prm com active logDegrees stage2 j.val
  have hh : ∀ x, hgt x + sys.fri.logBlowup ≤
      logMaxHeight sys.fri.logBlowup (hidingShape sys M.extData.d prm active logDegrees) := by
    rintro (⟨i, j⟩ | j)
    · exact height_le_logMaxHeight_of_memZk (prm := prm) (d := M.extData.d)
        (getElem_mem_zipIdx (activeIndices active) i)
    · have hpos : 0 < maskWidthZk M active := lt_of_le_of_lt (Nat.zero_le _) j.isLt
      have hn : 1 < (activeIndices active).length := by
        unfold maskWidthZk at hpos
        by_contra hle
        rw [show (activeIndices active).length - 1 = 0 by omega, Nat.zero_mul] at hpos
        exact lt_irrefl 0 hpos
      have hu : usesAccMask (activeIndices active).length = true := by
        simp [usesAccMask, hn]
      have hmem : (⟨maskMinHeight logDegrees + 1, ((activeIndices active).length - 1) *
          M.extData.d, 1⟩ : MatrixShape) ∈
            (hidingShape sys M.extData.d prm active logDegrees).flatten := by
        rw [hidingShape, List.flatten_append]
        refine List.mem_append_left _ ?_
        simp only [List.flatten_cons, List.flatten_nil, List.mem_append]
        refine Or.inr (Or.inl (Or.inr ?_))
        rw [ite_eq_left hu]
        exact List.mem_singleton.mpr rfl
      exact Cryptix.CertiFRI.Exec.le_logMaxHeight hmem
  obtain ⟨S₀, hS₀, hmem₀⟩ := exists_pulledBallFinset M sys.fri.logBlowup
    (logMaxHeight sys.fri.logBlowup (hidingShape sys M.extData.d prm active logDegrees))
    hgt hh word hθ0 hθ1 hgap hL htwo
  let unflat : (ι → K[X]) → ShardTuple sys active W K × (Fin (maskWidthZk M active) → K[X]) :=
    fun f => (fun i j => f (.inl ⟨i, j⟩), fun j => f (.inr j))
  refine ⟨S₀.image unflat, Finset.card_image_le.trans hS₀, fun V u hball => ?_⟩
  obtain ⟨hdeg, hdegu, A, hA, hcard, hagree, hmask⟩ := hball
  let flat : ι → K[X] := fun x => match x with
    | .inl ij => V ij.1 ij.2
    | .inr j => u j
  refine Finset.mem_image.mpr ⟨flat, hmem₀ flat ?_ ⟨A, hA, hcard, ?_⟩, rfl⟩
  · rintro (⟨i, j⟩ | j)
    · exact hdeg i j
    · exact hdegu j
  · rintro a ha (⟨i, j⟩ | j)
    · exact hagree a ha i j
    · exact hmask a ha j

end MaskBall

/-! ## Shard-wide failure events with the boundary mask -/

section EventsMasked

variable [Inhabited D] (M : StarkModel F EF K) (sys : System F D) (prm : HidingParams)

/-- **Shard-wide masked constraint failure of a hiding proof.** For every pair of the ball with
the mask (`pre ++ main ++ stage2` tuple and mask tuple), some active circuit fails some masked
constraint on some row, with its columns and the shared mask. -/
def ShardCFailJZkMasked (θ : ℝ) (com : Compiled.Committed K D) (active : Array Bool)
    (logDegrees : Array ℕ) (stage1 stage2 quot : D) (β γ acc0 : K) (accs : Array K) : Prop :=
  ∀ (V : ShardTuple sys active w12 K) (u : Fin (maskWidthZk M active) → K[X]),
    InShardBallZkMasked M sys prm com active logDegrees stage1 stage2 quot θ w12 V u →
    ∃ i : Fin (activeIndices active).length,
      CircCFailMasked M sys.hidingView logDegrees β γ acc0 accs (activeIndices active).length
        (tupleAt u) ((activeIndices active)[i], i.val)
        (colsOfTuple (sys.circuits.getD (activeIndices active)[i] default).hidingView
          (qwOf M (sys.circuits.getD (activeIndices active)[i] default).hidingView) (V i))

/-- **Shard-wide masked `α` failure of a hiding proof.** -/
def ShardAFailJZkMasked (θ : ℝ) (com : Compiled.Committed K D) (active : Array Bool)
    (logDegrees : Array ℕ) (stage1 stage2 quot : D) (β γ acc0 : K) (accs : Array K)
    (α : K) : Prop :=
  ∀ (V : ShardTuple sys active w12 K) (u : Fin (maskWidthZk M active) → K[X]),
    InShardBallZkMasked M sys prm com active logDegrees stage1 stage2 quot θ w12 V u →
    ∃ i : Fin (activeIndices active).length,
      CircAFailMasked M sys.hidingView logDegrees β γ acc0 accs (activeIndices active).length
        (tupleAt u) ((activeIndices active)[i], i.val)
        (colsOfTuple (sys.circuits.getD (activeIndices active)[i] default).hidingView
          (qwOf M (sys.circuits.getD (activeIndices active)[i] default).hidingView) (V i)) α

/-- **Shard-wide masked `ζ` failure of a hiding proof**, over tuples with the `2 q_zk` quotient
chunks of each circuit. -/
def ShardZFailJZkMasked (θ : ℝ) (com : Compiled.Committed K D) (active : Array Bool)
    (logDegrees : Array ℕ) (stage1 stage2 quot : D) (β γ acc0 : K) (accs : Array K)
    (α ζ : K) : Prop :=
  ∀ (W : ShardTuple sys active (fun c => w12 c + qwOf M c.hidingView) K)
    (u : Fin (maskWidthZk M active) → K[X]),
    InShardBallZkMasked M sys prm com active logDegrees stage1 stage2 quot θ
        (fun c => w12 c + qwOf M c.hidingView) W u →
    ∃ i : Fin (activeIndices active).length,
      CircZFailMasked M sys.hidingView logDegrees β γ acc0 accs (activeIndices active).length
        (tupleAt u) ((activeIndices active)[i], i.val)
        (colsOfTuple (sys.circuits.getD (activeIndices active)[i] default).hidingView
          (qwOf M (sys.circuits.getD (activeIndices active)[i] default).hidingView) (W i)) α ζ

/-- The largest degree of the polynomial the masked check at `ζ` is about, over the circuits of
the hiding check and the supported trace heights: columns and masks of degree at most
`2 ^ (k + 1)` for a trace of `2 ^ k` rows. -/
def zetaBoundZkMasked (sys : System F D) : ℕ :=
  (sys.hidingView.circuits.toList.map fun c =>
    ((List.range (sys.maxLogDegree + 1)).map fun k =>
      zetaDegreeMasked c (2 ^ k) (2 ^ (k + 1)) (2 ^ (k + 1))).foldr max 0).foldr max 0

variable {M sys prm}

private theorem le_foldr_maxMZk {l : List ℕ} {a : ℕ} (h : a ∈ l) : a ≤ l.foldr max 0 := by
  induction l with
  | nil => cases h
  | cons b l ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_max_left _ _
    · exact (ih h).trans (Nat.le_max_right _ _)

private theorem foldr_max_mono {α : Type} {f g : α → ℕ} (h : ∀ a, f a ≤ g a) (l : List α) :
    (l.map f).foldr max 0 ≤ (l.map g).foldr max 0 := by
  induction l with
  | nil => exact le_rfl
  | cons a l ih => exact max_le_max (h a) ih

omit [FieldOps F] [TwoAdicOps F] [Inhabited D] in
/-- The masked bound dominates the unmasked one. -/
theorem zetaBoundZk_le_zetaBoundZkMasked (sys : System F D) :
    zetaBoundZk sys ≤ zetaBoundZkMasked sys :=
  foldr_max_mono (fun c => foldr_max_mono
    (fun k => zetaDegree_le_zetaDegreeMasked c (2 ^ k) (2 ^ (k + 1)) (2 ^ (k + 1))) _) _

omit [Inhabited D] [DecidableEq K] in
/-- The masked constraint values read the `pre`, `main` and `stage2` columns only. -/
theorem circRowValsMasked_congr {sys : System F D} {logDegrees : Array ℕ} {β γ acc0 : K}
    {accs : Array K} {nAct : ℕ} {U : ℕ → K[X]} {p : ℕ × ℕ} {cols cols' : Columns K}
    (hpre : cols.pre = cols'.pre) (hmain : cols.main = cols'.main)
    (hs2 : cols.stage2 = cols'.stage2) :
    circRowValsMasked M sys logDegrees β γ acc0 accs nAct U p cols =
      circRowValsMasked M sys logDegrees β γ acc0 accs nAct U p cols' := by
  funext x
  unfold circRowValsMasked rowValsMasked pointRow
  rw [hpre, hmain, hs2]

/-- `ShardCFailJZkMasked` reads only the stage-1, stage-2 and fixed commitments. -/
theorem shardCFailJZkMasked_congr {θ : ℝ} {com com' : Compiled.Committed K D}
    {active : Array Bool} {logDegrees : Array ℕ} {stage1 stage2 quot quot' : D} {β γ acc0 : K}
    {accs : Array K} (h1 : com stage1 = com' stage1) (h2 : com stage2 = com' stage2)
    (h3 : ∀ root, sys.preprocessedCommit = some root → com root = com' root) :
    ShardCFailJZkMasked M sys prm θ com active logDegrees stage1 stage2 quot β γ acc0 accs ↔
      ShardCFailJZkMasked M sys prm θ com' active logDegrees stage1 stage2 quot' β γ acc0
        accs :=
  forall_congr' fun _ => forall_congr' fun _ =>
    imp_congr_left (inShardBallZkMasked12_congr h1 h2 h3)

/-- `ShardAFailJZkMasked` reads only the stage-1, stage-2 and fixed commitments. -/
theorem shardAFailJZkMasked_congr {θ : ℝ} {com com' : Compiled.Committed K D}
    {active : Array Bool} {logDegrees : Array ℕ} {stage1 stage2 quot quot' : D} {β γ acc0 : K}
    {accs : Array K} {α : K} (h1 : com stage1 = com' stage1) (h2 : com stage2 = com' stage2)
    (h3 : ∀ root, sys.preprocessedCommit = some root → com root = com' root) :
    ShardAFailJZkMasked M sys prm θ com active logDegrees stage1 stage2 quot β γ acc0 accs α ↔
      ShardAFailJZkMasked M sys prm θ com' active logDegrees stage1 stage2 quot' β γ acc0
        accs α :=
  forall_congr' fun _ => forall_congr' fun _ =>
    imp_congr_left (inShardBallZkMasked12_congr h1 h2 h3)

/-- **The `α` round for the shard-wide hiding ball with the mask**: given `ShardCFailJZkMasked`,
at most a fraction `L · (constraintBound - 1) / |K|` of `α` leave some pair of the ball with every
masked folded constraint vanishing. -/
theorem fractionLE_shardAlphaFailJZkMasked [Fintype K] {θ : ℝ} {L : ℕ}
    {com : Compiled.Committed K D} {active : Array Bool} {logDegrees : Array ℕ}
    {stage1 stage2 quot : D} {β γ acc0 : K} {accs : Array K} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2)
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1)
    (htwo : logMaxHeight sys.fri.logBlowup (hidingShape sys M.extData.d prm active logDegrees) ≤
      TwoAdicOps.twoAdicity (F := F))
    (hact : active.size ≤ sys.circuits.size)
    (h : ShardCFailJZkMasked M sys prm θ com active logDegrees stage1 stage2 quot β γ acc0
      accs) :
    FractionLE
      (fun α : K => ¬ ShardAFailJZkMasked M sys prm θ com active logDegrees stage1 stage2 quot β
        γ acc0 accs α)
      (L * ((constraintBound sys M.extData.d - 1 : ℕ) / Fintype.card K)) := by
  classical
  have hact' : active.size ≤ sys.hidingView.circuits.size := by
    rw [size_circuits_hidingView]; exact hact
  obtain ⟨S, hS, hmemS⟩ := exists_shardBallMaskedFinsetZk (M := M) (sys := sys) (prm := prm) com
    active logDegrees stage1 stage2 quot w12 hθ0 hθ1 hgap hL htwo
  have hone : ∀ x ∈ S, FractionLE (fun α : K =>
      InShardBallZkMasked M sys prm com active logDegrees stage1 stage2 quot θ w12 x.1 x.2 ∧
        ∀ i : Fin (activeIndices active).length,
          ¬ CircAFailMasked M sys.hidingView logDegrees β γ acc0 accs
            (activeIndices active).length (tupleAt x.2) ((activeIndices active)[i], i.val)
            (colsOfTuple (sys.circuits.getD (activeIndices active)[i] default).hidingView
              (qwOf M (sys.circuits.getD (activeIndices active)[i] default).hidingView) (x.1 i))
            α)
      ((constraintBound sys M.extData.d - 1 : ℕ) / Fintype.card K) := by
    rintro ⟨V, u⟩ _
    by_cases hV : InShardBallZkMasked M sys prm com active logDegrees stage1 stage2 quot θ w12
      V u
    · obtain ⟨i, r, hr, idx, hne⟩ := h V u hV
      have hp : ((activeIndices active)[i], i.val) ∈ (activeIndices active).zipIdx :=
        getElem_mem_zipIdx (activeIndices active) i
      set vals := circRowValsMasked M sys.hidingView logDegrees β γ acc0 accs
        (activeIndices active).length (tupleAt u) ((activeIndices active)[i], i.val)
        (colsOfTuple (sys.circuits.getD (activeIndices active)[i] default).hidingView
          (qwOf M (sys.circuits.getD (activeIndices active)[i] default).hidingView) (V i))
        (M.gen (logDegrees.getD i.val 0) ^ r) with hvals
      have hsize : vals.size ≤ constraintBound sys M.extData.d := by
        rw [hvals, circRowValsMasked, rowValsMasked, size_constraintValsSel,
          ← constraintBound_hidingView]
        exact le_foldr_maxMZk (List.mem_map_of_mem
          (f := fun c : Circuit F =>
            c.graph.zeros.size + lookupGroups c.graph.lookups.size c.lookupGroupSize *
              M.extData.d)
          (getD_mem_circuitsJ hact' hp))
      have hle : ((vals.size - 1 : ℕ) : ℝ) / Fintype.card K ≤
          ((constraintBound sys M.extData.d - 1 : ℕ) : ℝ) / Fintype.card K :=
        div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le_sub_right hsize 1))
          (Nat.cast_nonneg _)
      refine ((fractionLE_foldAlpha vals ⟨idx, hne⟩).mono_left fun α hα' => ?_).mono_right hle
      by_contra hfold
      exact hα'.2 i ⟨r, hr, hfold⟩
    · exact (FractionLE.false.mono_right (by positivity)).mono_left fun α h => hV h.1
  refine (fractionLE_exists_mem_finset (by positivity) hS hone).mono_left fun α hα => ?_
  by_contra hno
  refine hα fun V u hV => ?_
  by_contra hfail
  push Not at hfail
  exact hno ⟨(V, u), hmemS V u hV, hV, hfail⟩

/-- **The `ζ` round for the shard-wide hiding ball with the mask**: given `ShardAFailJZkMasked`
and one trace height per active circuit, at most a fraction `L · zetaBoundZkMasked / |K|` of `ζ`
leave some pair (with quotient chunks) of the ball passing the masked check at `ζ` for every
active circuit. -/
theorem fractionLE_shardZetaFailJZkMasked [Fintype K] {θ : ℝ} {L : ℕ}
    {com : Compiled.Committed K D} {active : Array Bool} {logDegrees : Array ℕ}
    {stage1 stage2 quot : D} {β γ acc0 : K} {accs : Array K} {α : K} (hθ0 : 0 < θ)
    (hθ1 : θ ≤ 1) (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2)
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1)
    (htwo : logMaxHeight sys.fri.logBlowup (hidingShape sys M.extData.d prm active logDegrees) ≤
      TwoAdicOps.twoAdicity (F := F))
    (hact : active.size ≤ sys.circuits.size)
    (hdeg : ∀ pos, logDegrees.getD pos 0 ≤ sys.maxLogDegree)
    (hsize : logDegrees.size = (activeIndices active).length)
    (h : ShardAFailJZkMasked M sys prm θ com active logDegrees stage1 stage2 quot β γ acc0 accs
      α) :
    FractionLE
      (fun ζ : K => ¬ ShardZFailJZkMasked M sys prm θ com active logDegrees stage1 stage2 quot β
        γ acc0 accs α ζ)
      (L * (zetaBoundZkMasked sys / Fintype.card K)) := by
  classical
  have hact' : active.size ≤ sys.hidingView.circuits.size := by
    rw [size_circuits_hidingView]; exact hact
  have hW : ∀ c : Circuit F, w12 c ≤ w12 c + qwOf M c.hidingView := fun c => Nat.le_add_right _ _
  obtain ⟨S, hS, hmemS⟩ := exists_shardBallMaskedFinsetZk (M := M) (sys := sys) (prm := prm) com
    active logDegrees stage1 stage2 quot (fun c => w12 c + qwOf M c.hidingView) hθ0 hθ1 hgap hL
    htwo
  have hone : ∀ x ∈ S, FractionLE (fun ζ : K =>
      InShardBallZkMasked M sys prm com active logDegrees stage1 stage2 quot θ
          (fun c => w12 c + qwOf M c.hidingView) x.1 x.2 ∧
        ∀ i : Fin (activeIndices active).length,
          ¬ CircZFailMasked M sys.hidingView logDegrees β γ acc0 accs
            (activeIndices active).length (tupleAt x.2) ((activeIndices active)[i], i.val)
            (colsOfTuple (sys.circuits.getD (activeIndices active)[i] default).hidingView
              (qwOf M (sys.circuits.getD (activeIndices active)[i] default).hidingView) (x.1 i))
            α ζ)
      (zetaBoundZkMasked sys / Fintype.card K) := by
    rintro ⟨W, u⟩ _
    by_cases hWb : InShardBallZkMasked M sys prm com active logDegrees stage1 stage2 quot θ
        (fun c => w12 c + qwOf M c.hidingView) W u
    · obtain ⟨i, hAi⟩ := h (projShardLE sys hW W) u (inShardBallZkMasked_projShardLE hW hWb)
      set c' := (sys.circuits.getD (activeIndices active)[i] default).hidingView
      set c := sys.hidingView.circuits.getD (activeIndices active)[i] default
      set k := logDegrees.getD i.val 0
      have hp : ((activeIndices active)[i], i.val) ∈ (activeIndices active).zipIdx :=
        getElem_mem_zipIdx (activeIndices active) i
      have hh : k + 1 + sys.fri.logBlowup ≤ TwoAdicOps.twoAdicity (F := F) :=
        (height_le_logMaxHeight_of_memZk (prm := prm) (d := M.extData.d) hp).trans htwo
      have hprim : IsPrimitiveRoot (M.gen k) (2 ^ k) := M.generator _ (by omega)
      have hbound : (zetaDegreeMasked c (2 ^ k) (2 ^ (k + 1)) (2 ^ (k + 1)) : ℝ) /
          Fintype.card K ≤ zetaBoundZkMasked sys / Fintype.card K := by
        refine div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) (Nat.cast_nonneg _)
        exact (le_foldr_maxMZk (List.mem_map_of_mem
          (f := fun k => zetaDegreeMasked c (2 ^ k) (2 ^ (k + 1)) (2 ^ (k + 1)))
          (List.mem_range.mpr (Nat.lt_succ_of_le (hdeg i.val))))).trans
          (le_foldr_maxMZk (List.mem_map_of_mem
            (f := fun c : Circuit F =>
              ((List.range (sys.maxLogDegree + 1)).map fun k =>
                zetaDegreeMasked c (2 ^ k) (2 ^ (k + 1)) (2 ^ (k + 1))).foldr max 0)
            (getD_mem_circuitsJ hact' hp)))
      have hkmin : maskMinHeight logDegrees ≤ k :=
        maskMinHeight_le (by rw [hsize]; exact i.isLt)
      have hU : ∀ j, (tupleAt u j).natDegree ≤ 2 ^ (k + 1) := by
        intro j
        unfold tupleAt
        split
        · refine (natDegree_le_iff_degree_le.mpr
            (Order.le_of_lt_succ (by exact_mod_cast hWb.2.1 _))).trans ?_
          exact Nat.pow_le_pow_right (by norm_num) (by omega)
        · rw [natDegree_zero]; exact Nat.zero_le _
      obtain ⟨hpre, hmain, hs2⟩ := colsOfTuple_projTuple c' (qwOf M c') (W i)
      obtain ⟨r, -, hne⟩ := hAi
      erw [circRowValsMasked_congr hpre hmain hs2] at hne
      refine ((fractionLE_zetaMasked (n := 2 ^ k) M.base.toModel M.extData.basis M.extData.d
        M.extData.table c (M.gen k) (degLE_colsOfTuple c' (qwOf M c') (hWb.1 i))
        (shardPublics M β γ acc0 accs i.val)
        (natDegree_maskedDeltaPoly_le (dmask := 2 ^ (k + 1)) M.extData.d (2 ^ k)
          (shardPublics M β γ acc0 accs i.val) hU i.val (activeIndices active).length) α
        ⟨M.gen k ^ r, ?_, ?_⟩).mono_left fun ζ hζ' => ?_).mono_right hbound
      · rw [← pow_mul, mul_comm, pow_mul, hprim.pow_eq_one, one_pow]
      · rw [eval_compPolyMasked]; exact hne
      · by_contra hfail; exact hζ'.2 i hfail
    · exact (FractionLE.false.mono_right (by positivity)).mono_left fun ζ h => hWb h.1
  refine (fractionLE_exists_mem_finset (by positivity) hS hone).mono_left fun ζ hζ => ?_
  by_contra hno
  refine hζ fun W u hW => ?_
  by_contra hfail
  push Not at hfail
  exact hno ⟨(W, u), hmemS W u hW, hW, hfail⟩

end EventsMasked

/-! ## The LogUp residual of a shard pair with the mask -/

section ResidualMasked

variable [Inhabited D] {M : StarkModel F EF K} {sys : System F D}

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [DecidableEq K]
  [Inhabited D] in
private theorem colsOfTuple_proj01MZk (c : Circuit F) (qw : ℕ) (v : Fin (w12 c) → K[X]) :
    (colsOfTuple c 0 (fun j : Fin (w01 c) =>
        v (Fin.castLE (Nat.le_add_right (w01 c) c.stage2Width) j))).pre =
        (colsOfTuple c qw v).pre ∧
      (colsOfTuple c 0 (fun j : Fin (w01 c) =>
        v (Fin.castLE (Nat.le_add_right (w01 c) c.stage2Width) j))).main =
        (colsOfTuple c qw v).main := by
  refine ⟨funext fun j => ?_, funext fun j => ?_⟩
  · simp only [colsOfTuple]
    split_ifs with hj
    · unfold tupleAt
      rw [dite_eq_left (show j < w01 c by unfold w01; omega),
        dite_eq_left (show j < w12 c by unfold w12; omega)]
      rfl
    · rfl
  · simp only [colsOfTuple]
    split_ifs with hj
    · unfold tupleAt
      rw [dite_eq_left (show c.preprocessedWidth + j < w01 c by unfold w01; omega),
        dite_eq_left (show c.preprocessedWidth + j < w12 c by unfold w12; omega)]
      rfl
    · rfl

omit [DecidableEq K] [Inhabited D] in
/-- The messages of an active circuit of the hiding check, read off the columns of a tuple, are
those of the circuit read off the `pre ++ main` projection of the tuple. -/
theorem colsItems_hidingView_tuple {logDegrees : Array ℕ} {ci pos : ℕ}
    (hci : ci < sys.circuits.size) (hplain : (sys.circuits.getD ci default).LookupsPlain)
    (qw : ℕ) (v : Fin (w12 (sys.circuits.getD ci default)) → K[X]) :
    colsItems M sys.hidingView logDegrees (ci, pos)
        (colsOfTuple (sys.circuits.getD ci default).hidingView qw v) =
      circuitItems M.base.toModel (sys.circuits.getD ci default)
        (tuplePlainRow M sys logDegrees ci pos
          (fun j : Fin (w01 (sys.circuits.getD ci default)) =>
            v (Fin.castLE (Nat.le_add_right (w01 _) _) j)))
        (2 ^ logDegrees.getD pos 0) := by
  obtain ⟨hpre, hmain⟩ := colsOfTuple_proj01MZk (sys.circuits.getD ci default) qw v
  simp only [colsItems, colsPlainRow, getD_circuits_hidingView hci]
  refine circuitItems_congr_of_lookupsPlainM M.base.toModel hplain (fun r => ?_) _
  unfold tuplePlainRow pointRow
  refine ⟨?_, ?_, ?_, ?_, rfl, rfl, rfl⟩
  · simp only [hpre]; rfl
  · simp only [hpre]; rfl
  · simp only [hmain]; rfl
  · simp only [hmain]; rfl

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [DecidableEq K]
  [Inhabited D] in
private theorem lookupSum_flatMap_finRangeMZk (β γ : K) (a : ℕ → K)
    {n : ℕ} (f : Fin n → List (K × List K))
    (h : ∀ i : Fin n, a (i.val + 1) - a i.val = lookupSum β γ (f i)) :
    a n - a 0 = lookupSum β γ ((List.finRange n).flatMap f) := by
  induction n generalizing a with
  | zero => simp [lookupSum]
  | succ n ih =>
    rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map, lookupSum_append]
    have h0 := h (0 : Fin (n + 1))
    simp only [Fin.val_zero, zero_add] at h0
    have hrest := ih (fun k => a (k + 1)) (fun i => f i.succ) (fun i => h i.succ)
    rw [← h0, ← hrest]
    ring

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [DecidableEq K]
  [Inhabited D] in
private theorem accIn_sizeMZk (acc0 : K) (accs : Array K) :
    accIn acc0 accs accs.size = accs.back?.getD acc0 := by
  rw [accIn, Array.back?_eq_getElem?]
  split
  · next h0 => rw [Array.getElem?_eq_none (by omega)]; rfl
  · next h0 => rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega)]; rfl

/-- **The residual of a hiding proof with masked sums from a shard pair satisfying the masked
constraints.** If a shard-wide `pre ++ main ++ stage2` tuple `V` and one mask tuple `u` of a
proof passing `shapeOkZk` satisfy every masked row constraint of the hiding check for every
active circuit, every circuit has `LookupsPlain`, `(2 : K) ≠ 0`, and no lookup message of the
`pre ++ main` projection of `V` has a zero denominator at `(β, γ)`, then the residual of the
proof is the LogUp sum of those messages: the masks telescope away, and the identity is that of
`toModel_residual_of_shardTupleZk`. -/
theorem toModel_residual_of_shardTupleZkMasked [DecidableEq D]
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (h2 : (2 : K) ≠ 0)
    {InputProof CommitProof : Type} {prm : HidingParams}
    {proof : Proof F EF D InputProof CommitProof}
    {hdr : ShardHeader F D} (hshape : shapeOkZk prm sys proof = true)
    (hactive : hdr.active = proof.active) (hlogs : hdr.logDegrees = proof.logDegrees)
    (htwo : sys.maxLogDegree ≤ TwoAdicOps.twoAdicity (F := F))
    {β γ : EF} (hclaims : (claimsAccumulator β γ hdr.claims).1 = true)
    (V : ShardTuple sys proof.active w12 K) (u : Fin (maskWidthZk M proof.active) → K[X])
    (hok : ∀ i : Fin (activeIndices proof.active).length,
      ¬ CircCFailMasked M sys.hidingView proof.logDegrees (M.ext.toModel β) (M.ext.toModel γ)
          (M.ext.toModel (claimsAccumulator β γ hdr.claims).2)
          (proof.intermediateAccumulators.map M.ext.toModel)
          (activeIndices proof.active).length (tupleAt u)
          ((activeIndices proof.active)[i], i.val)
          (colsOfTuple (sys.circuits.getD (activeIndices proof.active)[i] default).hidingView
            (qwOf M (sys.circuits.getD (activeIndices proof.active)[i] default).hidingView)
            (V i)))
    (hne : ∀ it ∈ headerTupleItems M sys hdr (hactive ▸ projShard01 sys V),
      M.ext.toModel β + (fpPoly it.2).eval (M.ext.toModel γ) ≠ 0) :
    M.ext.toModel (Stark.residual proof) =
      lookupSum (M.ext.toModel β) (M.ext.toModel γ)
        (headerTupleItems M sys hdr (hactive ▸ projShard01 sys V)) := by
  obtain ⟨act, stage1, logs, claims⟩ := hdr
  dsimp only at hactive hlogs hclaims hok hne
  subst hactive hlogs
  have hfacts := shapeZkFacts_of_shapeOkZk hshape
  have hsize := hfacts.active_size
  have haccs := hfacts.accs_size
  have hactPos : 0 < (activeIndices proof.active).length :=
    List.length_pos_iff.mpr hfacts.act_ne
  obtain ⟨-, hcl⟩ := messagesAccumulator_model M β γ _ hclaims
  have hmap : ((claims.toList.map fun claim => (claim, (1 : F))).map fun msg =>
      (M.base.toModel msg.2, msg.1.toList.map M.base.toModel)) =
      claims.toList.map fun c => ((1 : K), c.toList.map M.base.toModel) := by
    rw [List.map_map]
    refine List.map_congr_left fun c _ => ?_
    show (M.base.toModel 1, _) = _
    rw [M.base.map_one]
  rw [hmap] at hcl
  set n := (activeIndices proof.active).length
  set βK := M.ext.toModel β
  set γK := M.ext.toModel γ
  set acc0K := M.ext.toModel (claimsAccumulator β γ claims).2
  set accsK := proof.intermediateAccumulators.map M.ext.toModel
  set b : ℕ → K := fun pos =>
    accIn acc0K accsK pos - (if 0 < pos ∧ pos < n then maskSum M (tupleAt u) (pos - 1) else 0)
    with hb
  have hstep : ∀ i : Fin n,
      b (i.val + 1) - b i.val =
        lookupSum βK γK
          (circuitItems M.base.toModel (sys.circuits.getD (activeIndices proof.active)[i] default)
            (tuplePlainRow M sys proof.logDegrees (activeIndices proof.active)[i] i.val
              (projShard01 sys V i))
            (2 ^ proof.logDegrees.getD i.val 0)) := by
    intro i
    have hp : ((activeIndices proof.active)[i], i.val) ∈ (activeIndices proof.active).zipIdx :=
      getElem_mem_zipIdx (activeIndices proof.active) i
    have hci : (activeIndices proof.active)[i] < sys.circuits.size :=
      hsize ▸ circuit_lt_of_mem_zipIdx hp
    have hcircMem : sys.circuits.getD (activeIndices proof.active)[i] default ∈ sys.circuits :=
      Array.mem_toList_iff.mp (getD_mem_circuitsJ hsize.le hp)
    have hpl : (sys.circuits.getD (activeIndices proof.active)[i] default).LookupsPlain :=
      hplain _ hcircMem
    have hpl' : (sys.hidingView.circuits.getD (activeIndices proof.active)[i] default).LookupsPlain
        := by
      rw [getD_circuits_hidingView hci]; exact hpl
    have hdeg_le : proof.logDegrees.getD i.val 0 ≤ TwoAdicOps.twoAdicity (F := F) :=
      (active_of_shapeOkZk hshape hp).2.1.trans htwo
    have hitems : colsItems M sys.hidingView proof.logDegrees ((activeIndices proof.active)[i], i.val)
        (colsOfTuple (sys.circuits.getD (activeIndices proof.active)[i] default).hidingView
          (qwOf M (sys.circuits.getD (activeIndices proof.active)[i] default).hidingView) (V i)) =
        circuitItems M.base.toModel (sys.circuits.getD (activeIndices proof.active)[i] default)
          (tuplePlainRow M sys proof.logDegrees (activeIndices proof.active)[i] i.val
            (projShard01 sys V i))
          (2 ^ proof.logDegrees.getD i.val 0) :=
      colsItems_hidingView_tuple hci hpl
        (qwOf M (sys.circuits.getD (activeIndices proof.active)[i] default).hidingView) (V i)
    have hcirc := lookupSum_of_not_circCFailMasked (M := M) (sys := sys.hidingView) h2 hpl'
      hdeg_le (hok i) (fun it hit => hne it ?_)
    · rw [hitems] at hcirc
      rw [← hcirc, hb]
      simp only
      have hacc : accIn acc0K accsK (i.val + 1) = accOut accsK i.val := by
        rw [accIn, ite_eq_right (Nat.succ_ne_zero _), Nat.add_sub_cancel, accOut]
      rw [hacc, Nat.add_sub_cancel]
      simp only [show 0 < i.val + 1 from Nat.succ_pos _, true_and, i.isLt, and_true]
      split_ifs <;> ring
    · rw [hitems] at hit
      rw [headerTupleItems]
      exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, hit⟩)
  have htel := lookupSum_flatMap_finRangeMZk βK γK b _ hstep
  have haccs_sz : accsK.size = n := by
    rw [Array.size_map]; exact haccs
  have hbn : b n = accsK.back?.getD acc0K := by
    rw [hb]
    simp only [lt_irrefl, and_false, ite_false, sub_zero]
    rw [← haccs_sz, accIn_sizeMZk]
  have hb0 : b 0 = acc0K := by
    rw [hb]
    simp only [lt_irrefl, false_and, ite_false, sub_zero]
    exact ite_eq_left rfl
  rw [hbn, hb0] at htel
  have hlast : accsK.back?.getD acc0K = M.ext.toModel (Stark.residual proof) := by
    rw [Stark.residual, Array.back?_eq_getElem?, Array.back?_eq_getElem?, Array.size_map,
      Array.getElem?_map, Array.getElem?_eq_getElem (by omega)]
    rfl
  rw [headerTupleItems, lookupSum_append, ← hcl]
  show M.ext.toModel (Stark.residual proof) = acc0K + lookupSum βK γK _
  rw [← hlast]
  exact eq_add_of_sub_eq' htel

end ResidualMasked

end Cryptix.CertiFRI.Exec.Stark

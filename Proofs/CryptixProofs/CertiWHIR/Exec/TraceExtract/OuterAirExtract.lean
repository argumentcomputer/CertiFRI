import CryptixProofs.CertiWHIR.Exec.TraceExtract.BaseFieldExtract
import CryptixProofs.CertiWHIR.Exec.TraceExtract.SumcheckPrimitives
import CryptixProofs.CertiWHIR.Exec.TraceExtract.ShiftBatchExtract
import CryptixProofs.CertiWHIR.Exec.TraceExtract.AirDegreeSpec
import CryptixProofs.CertiWHIR.Exec.TraceExtract.LeafDegreeSpec

/-!
# Boundary 1, Stage 1D: Outer Degree-5 AIR + 16-Leaf LogUp Sumcheck Extraction (Transparent & ZK)

Closes `Hop4Air.lean` §4.3 Step 4 (both Transparent `(m-2)`-round and ZK `(m-1)`-round with
ZOOK mask spillover cancellation) into:
1. **Exact Base-Field Algebraic Residual Vanishing** on EVERY macro-row `g ∈ Fin (2^(m-2))`:
   - `CoreChipAir` v2 (Transparent): `∀ g, ∀ r ∈ coreChipV2Residuals ..., r = Goldilocks.zero`
   - `WhirVerAir` (Transparent & ZK): `∀ g, ∀ r ∈ whirVerAirResiduals ..., r = Goldilocks.zero`
2. **Exact 16-Leaf GKR Rational LogUp Boundary Identity** at `(rSlot, rHiLu)`:
   - Transparent (`c = 1`): `vNum.toModel = mleEval leafNum (Fin.append rSlot rHiLu)` and
     `vDen.toModel = mleEval leafDen (Fin.append rSlot rHiLu)`.
   - ZK (`c = 1 - yFinal ≠ 0`):
     `vNum.toModel - yFinal.toModel * R_num = (1 - yFinal.toModel) * mleEval leafNum (Fin.append rSlot rHiLu)` and
     `vDen.toModel - yFinal.toModel * R_den = (1 - yFinal.toModel) * mleEval leafDen (Fin.append rSlot rHiLu)`.
3. **Strict Reverse-Causal Fiat-Shamir Bad-Event Soundness Bounds (`FractionLE` & `RbrSound`):**
   - Challenge sampling order is `tauHi` → `zeta` → `lamNum` → `lamDen`, peeled in strict
     reverse causal order `lamDen` (`1/p^5`) → `lamNum` (`1/p^5`) → `zeta` (`R/p^5`) → `tauHi` (`(m-2)/p^5`),
     plus sumcheck round-by-round soundness (`5/p^5` per round via `hop4_outer_air_rbr_sound`).
4. **Executable `verifyAirSection{Transparent,Zk}WithSpec` Unpacking + `Hop4ZkBatchSlotBounds` Proof:**
   - Proves `validateHop4ZkLayout_slotBounds` unconditionally from `validateHop4ZkLayout p = some layout`.
   - Unpacks `verifyAirSectionTransparentWithSpec` & `verifyAirSectionZkWithSpec` into exact
     sumcheck transcripts (`trAir`, `trSh`) and algebraic checks.
-/

set_option autoImplicit false

noncomputable section

namespace Cryptix.CertiWHIR.Exec.TraceExtract

open Polynomial Finset Cryptix.CertiFRI Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.P3
  Cryptix.CertiFRI.P3.V7 Cryptix.CertiFRI.P3.GoldilocksExt5 Cryptix.CertiWHIR
  Cryptix.CertiWHIR.Multilinear Cryptix.CertiWHIR.Sumcheck Cryptix.CertiWHIR.Ext5Air
  Cryptix.CertiWHIR.Blake2b512Air Cryptix.CertiWHIR.Hop4Air
  Cryptix.CertiWHIR.Exec.Ext5AirSound Cryptix.CertiWHIR.Exec.Hop4AirSound
  Cryptix.CertiWHIR.Exec.Refines
open scoped BigOperators

/-! ## 1. Reverse-Causal Outer AIR Peeling (`lamDen` → `lamNum` → `zeta` → `tauHi`) -/

/-- Exact finite-sum expansion of `(residualsPoly ls).eval zeta`. -/
theorem residualsPoly_eval_eq_sum : ∀ (ls : List Fp5Model) (zeta : Fp5Model),
    (residualsPoly ls).eval zeta = ∑ j : Fin ls.length, ls[j.val] * zeta ^ j.val
  | [], _ => by simp [residualsPoly]
  | a :: rest, zeta => by
    simp only [residualsPoly, eval_add, eval_C, eval_mul, eval_X, List.length_cons,
      Fin.sum_univ_succ, Fin.val_zero, pow_zero, mul_one, List.getElem_cons_zero,
      Fin.val_succ, List.getElem_cons_succ]
    rw [residualsPoly_eval_eq_sum rest zeta, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pow_succ']
    ring

/-- **Linearity Swap (`mleEval_residualsPoly_eq`):**
Summing `(residualsPoly (resRows b)).eval zeta` weighted by `eqPoly tauHi b` equals
evaluating `residualsPoly` of the `resCount`-element list of MLEs `[mleEval (row_j) tauHi]` at `zeta`! -/
theorem mleEval_residualsPoly_eq {mHi resCount : ℕ}
    (resRows : (Fin mHi → Bool) → List Fp5Model)
    (hlen : ∀ b, (resRows b).length = resCount)
    (tauHi : Fin mHi → Fp5Model) (zeta : Fp5Model) :
    Multilinear.mleEval (fun b => (residualsPoly (resRows b)).eval zeta) tauHi =
    (residualsPoly (List.ofFn fun j : Fin resCount =>
      Multilinear.mleEval (fun b => (resRows b).getD j.val 0) tauHi)).eval zeta := by
  have hL : Multilinear.mleEval (fun b => (residualsPoly (resRows b)).eval zeta) tauHi =
      ∑ b : Fin mHi → Bool, ∑ j : Fin resCount,
        ((resRows b).getD j.val 0 * Multilinear.eqPoly (fun i => bitF (b i)) tauHi) * zeta ^ j.val := by
    unfold Multilinear.mleEval
    refine Finset.sum_congr rfl fun b _ => ?_
    dsimp only
    rw [residualsPoly_eval_eq_sum (resRows b) zeta, Finset.sum_mul]
    rw [← Equiv.sum_comp (finCongr (hlen b))]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hget : (resRows b)[j.val]'j.isLt = (resRows b).getD j.val 0 :=
      (List.getD_eq_getElem (resRows b) 0 j.isLt).symm
    simp only [finCongr_apply, Fin.val_cast, hget]
    ring
  rw [hL, Finset.sum_comm, residualsPoly_eval_eq_sum]
  have hlenFn : (List.ofFn fun j : Fin resCount =>
      Multilinear.mleEval (fun b => (resRows b).getD j.val 0) tauHi).length = resCount := by
    simp
  rw [← Equiv.sum_comp (finCongr hlenFn)]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [finCongr_apply, Fin.val_cast, List.getElem_ofFn]
  unfold Multilinear.mleEval
  rw [Finset.sum_mul]

/-- The combined AIR residual sum `mleEval (fun b => (residualsPoly (resRows b)).eval zeta) tauHi`. -/
def outerAirSumM {mHi : ℕ} (resRows : (Fin mHi → Bool) → List Fp5Model)
    (tauHi : Fin mHi → Fp5Model) (zeta : Fp5Model) : Fp5Model :=
  Multilinear.mleEval (fun b => (residualsPoly (resRows b)).eval zeta) tauHi

/-- Bad event on `lamDen` (sampled LAST, `≤ 1 / p^5`): `Δ_den ≠ 0` yet linear fold vanishes. -/
def BadOuterLamDen {mHi : ℕ} (resRows : (Fin mHi → Bool) → List Fp5Model)
    (luNumRows luDenRows : (Fin mHi → Bool) → Fp5Model)
    (c vNumClean vDenClean : Fp5Model) (rHiLu tauHi : Fin mHi → Fp5Model)
    (zeta lamNum lamDen : Fp5Model) : Prop :=
  let dNum := c * Multilinear.mleEval luNumRows rHiLu - vNumClean
  let dDen := c * Multilinear.mleEval luDenRows rHiLu - vDenClean
  dDen ≠ 0 ∧ (outerAirSumM resRows tauHi zeta + lamNum * dNum) + lamDen * dDen = 0

/-- Bad event on `lamNum` (sampled 3rd, `≤ 1 / p^5`): `Δ_num ≠ 0` yet linear fold vanishes. -/
def BadOuterLamNum {mHi : ℕ} (resRows : (Fin mHi → Bool) → List Fp5Model)
    (luNumRows : (Fin mHi → Bool) → Fp5Model)
    (c vNumClean : Fp5Model) (rHiLu tauHi : Fin mHi → Fp5Model)
    (zeta lamNum : Fp5Model) : Prop :=
  let dNum := c * Multilinear.mleEval luNumRows rHiLu - vNumClean
  dNum ≠ 0 ∧ outerAirSumM resRows tauHi zeta + lamNum * dNum = 0

/-- Bad event on `zeta` (sampled 2nd, AFTER `tauHi`, `≤ resCount / p^5`):
some constraint MLE at `tauHi` is nonzero, yet `zeta`-folding vanishes. -/
def BadOuterZeta {mHi : ℕ} (resCount : ℕ) (resRows : (Fin mHi → Bool) → List Fp5Model)
    (tauHi : Fin mHi → Fp5Model) (zeta : Fp5Model) : Prop :=
  (∃ j : Fin resCount, Multilinear.mleEval (fun b => (resRows b).getD j.val 0) tauHi ≠ 0) ∧
  outerAirSumM resRows tauHi zeta = 0

/-- Bad event on `tauHi` (sampled 1st, BEFORE `zeta`, `≤ mHi / p^5`):
some `(j, b)` residual is nonzero, yet the MLE of the canonically chosen failing constraint `j*`
vanishes at `tauHi`! (Strictly independent of `tauHi`, so `mle_schwartz_zippel` bounds it directly!) -/
def BadOuterTauHi {mHi : ℕ} (resCount : ℕ) (resRows : (Fin mHi → Bool) → List Fp5Model)
    (tauHi : Fin mHi → Fp5Model) : Prop :=
  ∃ h : (∃ j : Fin resCount, ∃ b : Fin mHi → Bool, (resRows b).getD j.val 0 ≠ 0),
    Multilinear.mleEval (fun b => (resRows b).getD (Classical.choose h).val 0) tauHi = 0

/-- Combined outer AIR peeling bad event (`≤ (mHi + resCount + 2) / p^5`). -/
def BadOuterAirPeel {mHi : ℕ} (resCount : ℕ) (resRows : (Fin mHi → Bool) → List Fp5Model)
    (luNumRows luDenRows : (Fin mHi → Bool) → Fp5Model)
    (c vNumClean vDenClean : Fp5Model) (rHiLu tauHi : Fin mHi → Fp5Model)
    (zeta lamNum lamDen : Fp5Model) : Prop :=
  BadOuterLamDen resRows luNumRows luDenRows c vNumClean vDenClean rHiLu tauHi zeta lamNum lamDen ∨
  BadOuterLamNum resRows luNumRows c vNumClean rHiLu tauHi zeta lamNum ∨
  BadOuterZeta resCount resRows tauHi zeta ∨
  BadOuterTauHi resCount resRows tauHi

/-- Exact `FractionLE` bound (`≤ 1 / p^5`) for `BadOuterLamDen`. -/
theorem badOuterLamDen_bound {mHi : ℕ} (resRows : (Fin mHi → Bool) → List Fp5Model)
    (luNumRows luDenRows : (Fin mHi → Bool) → Fp5Model)
    (c vNumClean vDenClean : Fp5Model) (rHiLu tauHi : Fin mHi → Fp5Model)
    (zeta lamNum : Fp5Model) :
    FractionLE (fun lamDen => BadOuterLamDen resRows luNumRows luDenRows c vNumClean vDenClean
      rHiLu tauHi zeta lamNum lamDen) ((1 : ℝ) / (Goldilocks.order : ℝ) ^ 5) := by
  by_cases hd : c * Multilinear.mleEval luDenRows rHiLu - vDenClean = 0
  · refine ⟨∅, by positivity, fun _ h => absurd hd h.1⟩
  · exact (linear_sep_schwartz_zippel hd).mono_left fun _ h => h.2

/-- Exact `FractionLE` bound (`≤ 1 / p^5`) for `BadOuterLamNum`. -/
theorem badOuterLamNum_bound {mHi : ℕ} (resRows : (Fin mHi → Bool) → List Fp5Model)
    (luNumRows : (Fin mHi → Bool) → Fp5Model)
    (c vNumClean : Fp5Model) (rHiLu tauHi : Fin mHi → Fp5Model) (zeta : Fp5Model) :
    FractionLE (fun lamNum => BadOuterLamNum resRows luNumRows c vNumClean rHiLu tauHi zeta lamNum)
      ((1 : ℝ) / (Goldilocks.order : ℝ) ^ 5) := by
  by_cases hd : c * Multilinear.mleEval luNumRows rHiLu - vNumClean = 0
  · refine ⟨∅, by positivity, fun _ h => absurd hd h.1⟩
  · exact (linear_sep_schwartz_zippel hd).mono_left fun _ h => h.2

/-- Exact `FractionLE` bound (`≤ resCount / p^5`) for `BadOuterZeta`. -/
theorem badOuterZeta_bound {mHi resCount : ℕ} (resRows : (Fin mHi → Bool) → List Fp5Model)
    (hlen : ∀ b, (resRows b).length = resCount) (tauHi : Fin mHi → Fp5Model) :
    FractionLE (fun zeta => BadOuterZeta resCount resRows tauHi zeta)
      ((resCount : ℝ) / (Goldilocks.order : ℝ) ^ 5) := by
  let ls : List Fp5Model := List.ofFn fun j : Fin resCount =>
    Multilinear.mleEval (fun b => (resRows b).getD j.val 0) tauHi
  by_cases hne : ∃ d ∈ ls, d ≠ 0
  · have hsz := foldResiduals_schwartz_zippel hne
    have hlenLs : ls.length = resCount := by simp [ls]
    rw [hlenLs] at hsz
    refine hsz.mono_left fun zeta hz => ?_
    have heq := mleEval_residualsPoly_eq resRows hlen tauHi zeta
    unfold BadOuterZeta outerAirSumM at hz
    rw [← heq]
    exact hz.2
  · refine ⟨∅, by positivity, fun zeta hz => ?_⟩
    rcases hz.1 with ⟨j, hj⟩
    exact False.elim (hne ⟨Multilinear.mleEval (fun b => (resRows b).getD j.val 0) tauHi,
      by simp only [ls, List.mem_ofFn]; exact ⟨j, rfl⟩, hj⟩)

/-- Exact `FractionLE` bound (`≤ mHi / p^5`) for `BadOuterTauHi`. -/
theorem badOuterTauHi_bound {mHi resCount : ℕ} (resRows : (Fin mHi → Bool) → List Fp5Model) :
    FractionLE (fun tauHi => BadOuterTauHi resCount resRows tauHi)
      ((mHi : ℝ) / (Goldilocks.order : ℝ) ^ 5) := by
  by_cases h : ∃ j : Fin resCount, ∃ b : Fin mHi → Bool, (resRows b).getD j.val 0 ≠ 0
  · have hb : ∃ b : Fin mHi → Bool, (resRows b).getD (Classical.choose h).val 0 ≠ 0 :=
      Classical.choose_spec h
    exact (mle_schwartz_zippel hb).mono_left fun tauHi hbad => by
      rcases hbad with ⟨_, h0⟩; exact h0
  · refine ⟨∅, by positivity, fun _ ⟨h', _⟩ => False.elim (h h')⟩

/-- **Deterministic Outer AIR Reverse-Causal Peeling Theorem (`outer_air_peel_sound`):**
If the hypercube-sum identity holds and `¬ BadOuterAirPeel`, then:
1. EVERY residual on EVERY row `b ∈ {0, 1}^{mHi}` vanishes identically (`r = 0`), AND
2. `vNumClean = c * mleEval luNumRows rHiLu` AND `vDenClean = c * mleEval luDenRows rHiLu`! -/
theorem outer_air_peel_sound {mHi resCount : ℕ}
    {resRows : (Fin mHi → Bool) → List Fp5Model}
    (hlen : ∀ b, (resRows b).length = resCount)
    {luNumRows luDenRows : (Fin mHi → Bool) → Fp5Model}
    {c vNumClean vDenClean : Fp5Model} {rHiLu tauHi : Fin mHi → Fp5Model}
    {zeta lamNum lamDen : Fp5Model}
    (heq : lamNum * vNumClean + lamDen * vDenClean =
      outerAirSumM resRows tauHi zeta +
      c * (lamNum * Multilinear.mleEval luNumRows rHiLu +
           lamDen * Multilinear.mleEval luDenRows rHiLu))
    (hgood : ¬ BadOuterAirPeel resCount resRows luNumRows luDenRows
      c vNumClean vDenClean rHiLu tauHi zeta lamNum lamDen) :
    (∀ b : Fin mHi → Bool, ∀ r ∈ resRows b, r = 0) ∧
    vNumClean = c * Multilinear.mleEval luNumRows rHiLu ∧
    vDenClean = c * Multilinear.mleEval luDenRows rHiLu := by
  have hnotDen : ¬ BadOuterLamDen resRows luNumRows luDenRows c vNumClean vDenClean
      rHiLu tauHi zeta lamNum lamDen := fun h => hgood (Or.inl h)
  have hnotNum : ¬ BadOuterLamNum resRows luNumRows c vNumClean rHiLu tauHi zeta lamNum :=
    fun h => hgood (Or.inr (Or.inl h))
  have hnotZeta : ¬ BadOuterZeta resCount resRows tauHi zeta :=
    fun h => hgood (Or.inr (Or.inr (Or.inl h)))
  have hnotTau : ¬ BadOuterTauHi resCount resRows tauHi :=
    fun h => hgood (Or.inr (Or.inr (Or.inr h)))
  set dNum := c * Multilinear.mleEval luNumRows rHiLu - vNumClean
  set dDen := c * Multilinear.mleEval luDenRows rHiLu - vDenClean
  have hlin : (outerAirSumM resRows tauHi zeta + lamNum * dNum) + lamDen * dDen = 0 := by
    dsimp only [dNum, dDen]; linear_combination -heq
  have hdDen0 : dDen = 0 := by
    by_contra hne; exact hnotDen ⟨hne, hlin⟩
  have hlin2 : outerAirSumM resRows tauHi zeta + lamNum * dNum = 0 := by
    rw [hdDen0, mul_zero, add_zero] at hlin; exact hlin
  have hdNum0 : dNum = 0 := by
    by_contra hne; exact hnotNum ⟨hne, hlin2⟩
  have hair0 : outerAirSumM resRows tauHi zeta = 0 := by
    rw [hdNum0, mul_zero, add_zero] at hlin2; exact hlin2
  have hAllMle0 : ∀ j : Fin resCount,
      Multilinear.mleEval (fun b => (resRows b).getD j.val 0) tauHi = 0 := by
    intro j; by_contra hne; exact hnotZeta ⟨⟨j, hne⟩, hair0⟩
  have hAllZeroIdx : ∀ (j : Fin resCount) (b : Fin mHi → Bool), (resRows b).getD j.val 0 = 0 := by
    by_contra hne
    push Not at hne
    exact hnotTau ⟨hne, hAllMle0 (Classical.choose hne)⟩
  have hAllRes : ∀ b : Fin mHi → Bool, ∀ r ∈ resRows b, r = 0 := by
    intro b r hr
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hr
    have hlt : idx < resCount := by rw [← hlen b]; exact hidx
    have h0 := hAllZeroIdx ⟨idx, hlt⟩ b
    simpa [List.getD_eq_getElem, hidx] using h0
  exact ⟨hAllRes, (sub_eq_zero.mp hdNum0).symm, (sub_eq_zero.mp hdDen0).symm⟩

/-! ## 2. Generic Transparent & ZK Outer AIR Sumcheck Extraction (`HasCoordDeg 5`) -/

private theorem hasCoordDeg_add_same' {n d : ℕ} {F G : (Fin n → Fp5Model) → Fp5Model}
    (hF : HasCoordDeg d F) (hG : HasCoordDeg d G) : HasCoordDeg d (fun x => F x + G x) := by
  simpa [max_self] using hasCoordDeg_add hF hG

private theorem hasCoordDeg_eqPoly_right {n : ℕ} (a : Fin n → Fp5Model) :
    HasCoordDeg 1 (fun x => Multilinear.eqPoly a x) := by
  intro x i
  let pRest : Fp5Model := ∏ j ∈ Finset.univ.erase i,
    ((1 - a j) * (1 - x j) + a j * x j)
  refine ⟨C (pRest * (1 - a i)) + C (pRest * (2 * a i - 1)) * X, ?_, ?_⟩
  · refine (natDegree_add_le _ _).trans (max_le (by simp only [natDegree_C, zero_le]) ?_)
    refine natDegree_mul_le.trans ?_
    simp only [natDegree_C, zero_add]
    exact natDegree_X_le
  · intro t
    dsimp only
    unfold Multilinear.eqPoly
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have hrest : (∏ j ∈ Finset.univ.erase i,
        ((1 - a j) * (1 - Function.update x i t j) + a j * Function.update x i t j)) = pRest := by
      refine Finset.prod_congr rfl fun j hj => ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [hrest, Function.update_self]
    simp only [eval_add, eval_mul, eval_C, eval_X]
    ring

/-- Transparent degree-5 outer AIR + 16-leaf LogUp integrand over `x : Fin mHi → Fp5Model`. -/
def outerAirIntegrandTrans {mHi : ℕ}
    (airVal luNum luDen : (Fin mHi → Fp5Model) → Fp5Model)
    (tauHi rHiLu : Fin mHi → Fp5Model) (lamNum lamDen : Fp5Model)
    (x : Fin mHi → Fp5Model) : Fp5Model :=
  Multilinear.eqPoly tauHi x * airVal x +
  Multilinear.eqPoly rHiLu x * (lamNum * luNum x + lamDen * luDen x)

theorem outerAirIntegrandTrans_hasCoordDeg_five {mHi : ℕ}
    {airVal luNum luDen : (Fin mHi → Fp5Model) → Fp5Model}
    (hAir : HasCoordDeg 4 airVal) (hNum : HasCoordDeg 4 luNum) (hDen : HasCoordDeg 4 luDen)
    (tauHi rHiLu : Fin mHi → Fp5Model) (lamNum lamDen : Fp5Model) :
    HasCoordDeg 5 (outerAirIntegrandTrans airVal luNum luDen tauHi rHiLu lamNum lamDen) := by
  have heqT : HasCoordDeg 1 (fun x => Multilinear.eqPoly tauHi x) := hasCoordDeg_eqPoly_right tauHi
  have heqR : HasCoordDeg 1 (fun x => Multilinear.eqPoly rHiLu x) := hasCoordDeg_eqPoly_right rHiLu
  have h1 : HasCoordDeg 5 (fun x => Multilinear.eqPoly tauHi x * airVal x) :=
    hasCoordDeg_mul heqT hAir
  have hL : HasCoordDeg 4 (fun x => lamNum * luNum x + lamDen * luDen x) := by
    have hA : HasCoordDeg 4 (fun x => lamNum * luNum x) := by
      simpa using hasCoordDeg_mul (hasCoordDeg_const lamNum) hNum
    have hB : HasCoordDeg 4 (fun x => lamDen * luDen x) := by
      simpa using hasCoordDeg_mul (hasCoordDeg_const lamDen) hDen
    exact hasCoordDeg_add_same' hA hB
  have h2 : HasCoordDeg 5 (fun x => Multilinear.eqPoly rHiLu x * (lamNum * luNum x + lamDen * luDen x)) :=
    hasCoordDeg_mul heqR hL
  exact hasCoordDeg_add_same' h1 h2

theorem outerAirIntegrandTrans_hypercubeSum {mHi : ℕ}
    (airVal luNum luDen : (Fin mHi → Fp5Model) → Fp5Model)
    (tauHi rHiLu : Fin mHi → Fp5Model) (lamNum lamDen : Fp5Model) :
    (∑ b : Fin mHi → Bool,
      outerAirIntegrandTrans airVal luNum luDen tauHi rHiLu lamNum lamDen (fun i => bitF (b i))) =
    Multilinear.mleEval (fun b => airVal (fun i => bitF (b i))) tauHi +
    (lamNum * Multilinear.mleEval (fun b => luNum (fun i => bitF (b i))) rHiLu +
     lamDen * Multilinear.mleEval (fun b => luDen (fun i => bitF (b i))) rHiLu) := by
  unfold outerAirIntegrandTrans Multilinear.mleEval
  rw [Finset.sum_add_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun b _ => ?_; rw [eqPoly_comm]; ring
  · rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_; rw [eqPoly_comm]; ring

/-- Combined Transparent outer AIR bad event (`SumcheckHasFlip ∨ BadOuterAirPeel`,
total error `≤ (5 * mHi + mHi + resCount + 2) / p^5 = (6 * mHi + resCount + 2) / p^5`). -/
def BadOuterAirTrans {mHi : ℕ} (resCount : ℕ)
    (airVal luNum luDen : (Fin mHi → Fp5Model) → Fp5Model)
    (resRows : (Fin mHi → Bool) → List Fp5Model)
    (vNum vDen : Fp5Model) (rHiLu tauHi : Fin mHi → Fp5Model)
    (zeta lamNum lamDen : Fp5Model)
    (trAir : Transcript Fp5Model[X] (fun _ => Fp5Model) mHi) : Prop :=
  SumcheckHasFlip 5
    (partialHypercubeSum (outerAirIntegrandTrans airVal luNum luDen tauHi rHiLu lamNum lamDen))
    (lamNum * vNum + lamDen * vDen) trAir ∨
  BadOuterAirPeel resCount resRows
    (fun b => luNum (fun i => bitF (b i))) (fun b => luDen (fun i => bitF (b i)))
    1 vNum vDen rHiLu tauHi zeta lamNum lamDen

/-- **Generic Transparent Outer AIR Sumcheck Extraction Theorem:** -/
theorem outer_air_extract_transparent {mHi resCount : ℕ}
    {airVal luNum luDen : (Fin mHi → Fp5Model) → Fp5Model}
    {resRows : (Fin mHi → Bool) → List Fp5Model}
    (hlen : ∀ b, (resRows b).length = resCount)
    {zeta : Fp5Model}
    (hairBool : ∀ b : Fin mHi → Bool, airVal (fun i => bitF (b i)) = (residualsPoly (resRows b)).eval zeta)
    {vNum vDen : Fp5Model} {rHiLu tauHi zHi : Fin mHi → Fp5Model}
    {lamNum lamDen : Fp5Model}
    {trAir : Transcript Fp5Model[X] (fun _ => Fp5Model) mHi}
    (hchk : scChecks 5 (lamNum * vNum + lamDen * vDen) trAir)
    (hchals : scChals trAir = List.ofFn zHi)
    (hclm : scClaim (lamNum * vNum + lamDen * vDen) trAir =
      outerAirIntegrandTrans airVal luNum luDen tauHi rHiLu lamNum lamDen zHi)
    (hgood : ¬ BadOuterAirTrans resCount airVal luNum luDen resRows vNum vDen rHiLu tauHi zeta lamNum lamDen trAir) :
    (∀ b : Fin mHi → Bool, ∀ r ∈ resRows b, r = 0) ∧
    vNum = Multilinear.mleEval (fun b => luNum (fun i => bitF (b i))) rHiLu ∧
    vDen = Multilinear.mleEval (fun b => luDen (fun i => bitF (b i))) rHiLu := by
  have hnoFlip : ¬ SumcheckHasFlip 5
      (partialHypercubeSum (outerAirIntegrandTrans airVal luNum luDen tauHi rHiLu lamNum lamDen))
      (lamNum * vNum + lamDen * vDen) trAir := fun h => hgood (Or.inl h)
  have hnoPeel : ¬ BadOuterAirPeel resCount resRows
      (fun b => luNum (fun i => bitF (b i))) (fun b => luDen (fun i => bitF (b i)))
      1 vNum vDen rHiLu tauHi zeta lamNum lamDen := fun h => hgood (Or.inr h)
  have hend : scClaim (lamNum * vNum + lamDen * vDen) trAir =
      partialHypercubeSum (outerAirIntegrandTrans airVal luNum luDen tauHi rHiLu lamNum lamDen)
        (scChals trAir) := by
    rw [hchals, partialHypercubeSum_full, hclm]
  have hinit := sumcheck_no_flip_implies_initial_eq trAir hchk hend hnoFlip
  rw [partialHypercubeSum_nil, outerAirIntegrandTrans_hypercubeSum] at hinit
  have hrew : Multilinear.mleEval (fun b => airVal (fun i => bitF (b i))) tauHi =
      outerAirSumM resRows tauHi zeta := by
    unfold outerAirSumM; congr 1; funext b; exact hairBool b
  rw [hrew] at hinit
  have hinit' : lamNum * vNum + lamDen * vDen =
      outerAirSumM resRows tauHi zeta +
      1 * (lamNum * Multilinear.mleEval (fun b => luNum (fun i => bitF (b i))) rHiLu +
           lamDen * Multilinear.mleEval (fun b => luDen (fun i => bitF (b i))) rHiLu) := by
    simpa [one_mul] using hinit
  obtain ⟨hRes, hN, hD⟩ := outer_air_peel_sound hlen hinit' hnoPeel
  exact ⟨hRes, by simpa using hN, by simpa using hD⟩

/-- Per-round `RbrSound` bound (`≤ 5 / p^5` per round) for the Transparent outer AIR sumcheck. -/
theorem outer_air_trans_rbr_bound {mHi : ℕ}
    {airVal luNum luDen : (Fin mHi → Fp5Model) → Fp5Model}
    (hAir : HasCoordDeg 4 airVal) (hNum : HasCoordDeg 4 luNum) (hDen : HasCoordDeg 4 luDen)
    (vNum vDen : Fp5Model) (rHiLu tauHi : Fin mHi → Fp5Model) (lamNum lamDen : Fp5Model) :
    RbrSound mHi
      (sumcheckDoomed 5 (lamNum * vNum + lamDen * vDen)
        (partialHypercubeSum (outerAirIntegrandTrans airVal luNum luDen tauHi rHiLu lamNum lamDen)))
      (fun _ => (5 : ℝ) / (Goldilocks.order : ℝ) ^ 5) := by
  obtain ⟨_, hspec⟩ := sumcheckSpec_of_coordDeg
    (outerAirIntegrandTrans_hasCoordDeg_five hAir hNum hDen tauHi rHiLu lamNum lamDen)
  exact hop4_outer_air_rbr_sound hspec _

/-! ### ZK Outer AIR Integrand, Spillover Linear Decomposition, & Extraction -/

/-- Exact `R_num` spillover factor of `gkrSpillModel` (independent of `yCur, lamNum, lamDen`). -/
def gkrSpillRNum (g : Nat → Fp5Model) (layout : Hop4ZkMaskLayout) (k : Nat)
    (pubRat : GoldilocksExt5) (rCur : Array GoldilocksExt5) : Fp5Model :=
  if k = 0 then
    GoldilocksExt5.toModel pubRat * g 0
  else
    let prevSpec := layout.layers[k - 1]!
    let off := layout.childRandOff[k - 1]!
    if prevSpec.arity = 1 then
      let b0 := GoldilocksExt5.toModel (rCur[0]!)
      (1 - b0) * g off + b0 * g (off + 1)
    else
      let b0 := GoldilocksExt5.toModel (rCur[0]!)
      let b1 := GoldilocksExt5.toModel (rCur[1]!)
      ((1 - b0) * (1 - b1)) * g off + (b0 * (1 - b1)) * g (off + 1) +
        ((1 - b0) * b1) * g (off + 2) + (b0 * b1) * g (off + 3)

/-- Exact `R_den` spillover factor of `gkrSpillModel` (independent of `yCur, lamNum, lamDen`). -/
def gkrSpillRDen (g : Nat → Fp5Model) (layout : Hop4ZkMaskLayout) (k : Nat)
    (rCur : Array GoldilocksExt5) : Fp5Model :=
  if k = 0 then
    g 0
  else
    let prevSpec := layout.layers[k - 1]!
    let off := layout.childRandOff[k - 1]!
    if prevSpec.arity = 1 then
      let b0 := GoldilocksExt5.toModel (rCur[0]!)
      (1 - b0) * g (off + 2) + b0 * g (off + 3)
    else
      let b0 := GoldilocksExt5.toModel (rCur[0]!)
      let b1 := GoldilocksExt5.toModel (rCur[1]!)
      ((1 - b0) * (1 - b1)) * g (off + 4) + (b0 * (1 - b1)) * g (off + 5) +
        ((1 - b0) * b1) * g (off + 6) + (b0 * b1) * g (off + 7)

/-- Exact linearity identity: `gkrSpillModel = yCur * (lamNum * R_num + lamDen * R_den)`. -/
theorem gkrSpillModel_eq_linear (g : Nat → Fp5Model) (layout : Hop4ZkMaskLayout) (k : Nat)
    (pubRat : GoldilocksExt5) (rCur : Array GoldilocksExt5) (yCur lamNum lamDen : GoldilocksExt5) :
    gkrSpillModel g layout k pubRat rCur yCur lamNum lamDen =
      GoldilocksExt5.toModel yCur *
        (GoldilocksExt5.toModel lamNum * gkrSpillRNum g layout k pubRat rCur +
         GoldilocksExt5.toModel lamDen * gkrSpillRDen g layout k rCur) := by
  unfold gkrSpillModel gkrSpillRNum gkrSpillRDen
  by_cases hk : k = 0
  · simp only [hk, ↓reduceIte]; ring
  · simp only [hk, ↓reduceIte]
    by_cases ha : layout.layers[k - 1]!.arity = 1 <;> simp only [ha, ↓reduceIte]

/-- Exact `snoc 0` identity for `(1 - x_m) * eqPoly a xHi = eqPoly (Fin.snoc a 0) x`. -/
theorem oneSubLast_mul_eqPoly {mHi : ℕ} (a : Fin mHi → Fp5Model) (x : Fin (mHi + 1) → Fp5Model) :
    (1 - x (Fin.last mHi)) * Multilinear.eqPoly a (fun i => x i.castSucc) =
    Multilinear.eqPoly (Fin.snoc a 0) x := by
  unfold Multilinear.eqPoly
  rw [Fin.prod_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  ring

/-- ZK degree-5 outer AIR + 16-leaf LogUp + ZOOK mask integrand over `x : Fin (mHi + 1) → Fp5Model`. -/
def outerAirIntegrandZk {mHi : ℕ}
    (airVal luNum luDen : (Fin (mHi + 1) → Fp5Model) → Fp5Model)
    (g : Nat → Fp5Model) (airPolyOff : Nat)
    (tauHi rHiLu : Fin mHi → Fp5Model) (yFinal lamNum lamDen : Fp5Model)
    (x : Fin (mHi + 1) → Fp5Model) : Fp5Model :=
  let xHi : Fin mHi → Fp5Model := fun i => x i.castSucc
  let xM := x (Fin.last mHi)
  (1 - xM) * (Multilinear.eqPoly tauHi xHi * airVal x +
    (1 - yFinal) * Multilinear.eqPoly rHiLu xHi * (lamNum * luNum x + lamDen * luDen x)) +
  zookMaskEvalFin g airPolyOff 5 x

theorem outerAirIntegrandZk_hasCoordDeg_five {mHi : ℕ}
    {airVal luNum luDen : (Fin (mHi + 1) → Fp5Model) → Fp5Model}
    (hAir : HasCoordDeg 4 airVal) (hNum : HasCoordDeg 4 luNum) (hDen : HasCoordDeg 4 luDen)
    (g : Nat → Fp5Model) (airPolyOff : Nat)
    (tauHi rHiLu : Fin mHi → Fp5Model) (yFinal lamNum lamDen : Fp5Model) :
    HasCoordDeg 5 (outerAirIntegrandZk airVal luNum luDen g airPolyOff tauHi rHiLu yFinal lamNum lamDen) := by
  have hrew : outerAirIntegrandZk airVal luNum luDen g airPolyOff tauHi rHiLu yFinal lamNum lamDen =
      fun x =>
        Multilinear.eqPoly (Fin.snoc tauHi 0) x * airVal x +
        Multilinear.eqPoly (Fin.snoc rHiLu 0) x *
          ((1 - yFinal) * (lamNum * luNum x + lamDen * luDen x)) +
        zookMaskEvalFin g airPolyOff 5 x := by
    funext x
    unfold outerAirIntegrandZk
    rw [← oneSubLast_mul_eqPoly tauHi x, ← oneSubLast_mul_eqPoly rHiLu x]
    ring
  rw [hrew]
  have heqT : HasCoordDeg 1 (fun x => Multilinear.eqPoly (Fin.snoc tauHi 0) x) :=
    hasCoordDeg_eqPoly_right _
  have heqR : HasCoordDeg 1 (fun x => Multilinear.eqPoly (Fin.snoc rHiLu 0) x) :=
    hasCoordDeg_eqPoly_right _
  have h1 : HasCoordDeg 5 (fun x => Multilinear.eqPoly (Fin.snoc tauHi 0) x * airVal x) :=
    hasCoordDeg_mul heqT hAir
  have hL : HasCoordDeg 4 (fun x => (1 - yFinal) * (lamNum * luNum x + lamDen * luDen x)) := by
    have hA : HasCoordDeg 4 (fun x => lamNum * luNum x) := by
      simpa using hasCoordDeg_mul (hasCoordDeg_const lamNum) hNum
    have hB : HasCoordDeg 4 (fun x => lamDen * luDen x) := by
      simpa using hasCoordDeg_mul (hasCoordDeg_const lamDen) hDen
    simpa using hasCoordDeg_mul (hasCoordDeg_const (1 - yFinal)) (hasCoordDeg_add_same' hA hB)
  have h2 : HasCoordDeg 5 (fun x =>
      Multilinear.eqPoly (Fin.snoc rHiLu 0) x *
        ((1 - yFinal) * (lamNum * luNum x + lamDen * luDen x))) :=
    hasCoordDeg_mul heqR hL
  have hmask : HasCoordDeg 5 (zookMaskEvalFin g airPolyOff 5 (n := mHi + 1)) :=
    zookMaskEvalFin_hasCoordDeg g airPolyOff 5
  exact hasCoordDeg_add_same' (hasCoordDeg_add_same' h1 h2) hmask

theorem outerAirIntegrandZk_hypercubeSum {mHi : ℕ}
    (airVal luNum luDen : (Fin (mHi + 1) → Fp5Model) → Fp5Model)
    (g : Nat → Fp5Model) (airPolyOff : Nat)
    (tauHi rHiLu : Fin mHi → Fp5Model) (yFinal lamNum lamDen : Fp5Model) :
    (∑ b : Fin (mHi + 1) → Bool,
      outerAirIntegrandZk airVal luNum luDen g airPolyOff tauHi rHiLu yFinal lamNum lamDen
        (fun i => bitF (b i))) =
    Multilinear.mleEval (fun b : Fin mHi → Bool => airVal (Fin.snoc (fun i => bitF (b i)) 0)) tauHi +
    (1 - yFinal) *
      (lamNum * Multilinear.mleEval (fun b : Fin mHi → Bool => luNum (Fin.snoc (fun i => bitF (b i)) 0)) rHiLu +
       lamDen * Multilinear.mleEval (fun b : Fin mHi → Bool => luDen (Fin.snoc (fun i => bitF (b i)) 0)) rHiLu) +
    zookMaskHypercubeSum g airPolyOff (mHi + 1) 5 := by
  unfold outerAirIntegrandZk
  rw [Finset.sum_add_distrib, zookMaskEvalFin_hypercubeSum]
  congr 1
  let e : ((Fin mHi → Bool) × Bool) ≃ (Fin (mHi + 1) → Bool) :=
    { toFun := fun p => Fin.snoc p.1 p.2
      invFun := fun b => (fun i => b i.castSucc, b (Fin.last mHi))
      left_inv := fun ⟨bHi, bm⟩ => Prod.ext
        (funext fun i => Fin.snoc_castSucc (α := fun _ => Bool) bm bHi i)
        (Fin.snoc_last (α := fun _ => Bool) bm bHi)
      right_inv := fun b => funext fun i =>
        Fin.lastCases (by simp) (fun j => by simp) i }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  have hinner : ∀ bHi : Fin mHi → Bool,
      (∑ bm : Bool,
        (1 - bitF (e (bHi, bm) (Fin.last mHi))) *
          (Multilinear.eqPoly tauHi (fun i => bitF (e (bHi, bm) i.castSucc)) *
            airVal (fun i => bitF (e (bHi, bm) i)) +
           (1 - yFinal) * Multilinear.eqPoly rHiLu (fun i => bitF (e (bHi, bm) i.castSucc)) *
            (lamNum * luNum (fun i => bitF (e (bHi, bm) i)) +
             lamDen * luDen (fun i => bitF (e (bHi, bm) i))))) =
      Multilinear.eqPoly (fun i => bitF (bHi i)) tauHi * airVal (Fin.snoc (fun i => bitF (bHi i)) 0) +
      (1 - yFinal) * Multilinear.eqPoly (fun i => bitF (bHi i)) rHiLu *
        (lamNum * luNum (Fin.snoc (fun i => bitF (bHi i)) 0) +
         lamDen * luDen (Fin.snoc (fun i => bitF (bHi i)) 0)) := fun bHi => by
    rw [Fintype.sum_bool]
    have hsnoc0 : (fun i : Fin (mHi + 1) => bitF (F := Fp5Model) (e (bHi, false) i)) =
        Fin.snoc (fun i => bitF (bHi i)) 0 := by
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp [e, bitF]
      · simp [e]
    have hlast1 : bitF (F := Fp5Model) (e (bHi, true) (Fin.last mHi)) = 1 := by simp [e, bitF]
    have hlast0 : bitF (F := Fp5Model) (e (bHi, false) (Fin.last mHi)) = 0 := by simp [e, bitF]
    have hcast0 : (fun i : Fin mHi => bitF (F := Fp5Model) (e (bHi, false) i.castSucc)) =
        fun i => bitF (bHi i) := funext fun i => by simp [e]
    rw [hlast1, hlast0, hcast0, hsnoc0, sub_self, zero_mul, zero_add, sub_zero, one_mul,
        eqPoly_comm tauHi, eqPoly_comm rHiLu]
  simp_rw [hinner]
  unfold Multilinear.mleEval
  rw [Finset.sum_add_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun b _ => by ring
  · rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => by ring

/-- Combined ZK outer AIR bad event (`SumcheckHasFlip ∨ BadOuterAirPeel`,
total error `≤ (5 * (mHi + 1) + mHi + resCount + 2) / p^5`). -/
def BadOuterAirZk {mHi : ℕ} (resCount : ℕ)
    (airVal luNum luDen : (Fin (mHi + 1) → Fp5Model) → Fp5Model)
    (resRows : (Fin mHi → Bool) → List Fp5Model)
    (g : Nat → Fp5Model) (layout : Hop4ZkMaskLayout) (numRecords : Nat) (pubRat : GoldilocksExt5)
    (rLu : Array GoldilocksExt5) (yFinal vNum vDen lamNum lamDen offsetAir : GoldilocksExt5)
    (rHiLu tauHi : Fin mHi → Fp5Model) (zeta : Fp5Model)
    (trAir : Transcript Fp5Model[X] (fun _ => Fp5Model) (mHi + 1)) : Prop :=
  let vNumClean := vNum.toModel - yFinal.toModel * gkrSpillRNum g layout numRecords pubRat rLu
  let vDenClean := vDen.toModel - yFinal.toModel * gkrSpillRDen g layout numRecords rLu
  SumcheckHasFlip 5
    (partialHypercubeSum (outerAirIntegrandZk airVal luNum luDen g layout.airPolyOff
      tauHi rHiLu yFinal.toModel lamNum.toModel lamDen.toModel))
    (lamNum.toModel * vNum.toModel + lamDen.toModel * vDen.toModel + offsetAir.toModel) trAir ∨
  BadOuterAirPeel resCount resRows
    (fun b => luNum (Fin.snoc (fun i => bitF (b i)) 0))
    (fun b => luDen (Fin.snoc (fun i => bitF (b i)) 0))
    (1 - yFinal.toModel) vNumClean vDenClean rHiLu tauHi zeta lamNum.toModel lamDen.toModel

/-- **Generic ZK Outer AIR Sumcheck Extraction Theorem:**
Cancels `zookMaskHypercubeSum` and `gkrSpillModel` using the ZOOK mask equations extracted by
`shiftBatch_extract_zk`, then peels in strict reverse causal order to extract:
1. EVERY residual on EVERY lower-half trace row `b ∈ {0, 1}^{mHi}` vanishes (`r = 0`), AND
2. `vNumClean = (1 - yFinal) * mleEval leafNum rHiLu`, `vDenClean = (1 - yFinal) * mleEval leafDen rHiLu`! -/
theorem outer_air_extract_zk {mHi resCount : ℕ}
    {airVal luNum luDen : (Fin (mHi + 1) → Fp5Model) → Fp5Model}
    {resRows : (Fin mHi → Bool) → List Fp5Model}
    (hlen : ∀ b, (resRows b).length = resCount)
    {zeta : Fp5Model}
    (hairBool : ∀ b : Fin mHi → Bool,
      airVal (Fin.snoc (fun i => bitF (b i)) 0) = (residualsPoly (resRows b)).eval zeta)
    {g : Nat → Fp5Model} {layout : Hop4ZkMaskLayout} {records : Array GkrZkLayerRecord}
    {pubRat : GoldilocksExt5} {rLu : Array GoldilocksExt5}
    {yFinal vNum vDen lamNum lamDen offsetAir : GoldilocksExt5}
    {zAirExt : Array GoldilocksExt5} {maskEvalAir offsetSh : GoldilocksExt5}
    {zShExt : Array GoldilocksExt5} {maskEvalSh : GoldilocksExt5}
    {rHiLu tauHi zHi : Fin mHi → Fp5Model} {zM : Fp5Model}
    {trAir : Transcript Fp5Model[X] (fun _ => Fp5Model) (mHi + 1)}
    (hlayoutM : layout.m - 1 = mHi + 1)
    (hzAirSz : zAirExt.size = mHi + 1)
    (hzAirPt : Qrom.arrayToFinExt5 (mHi + 1) zAirExt = Fin.snoc zHi zM)
    (hdiscs0 : ∀ d ∈ hop4ZkMaskDiscrepancies g layout pubRat records rLu yFinal
      lamNum lamDen offsetAir zAirExt maskEvalAir offsetSh zShExt maskEvalSh, d = 0)
    (hchk : scChecks 5 (lamNum.toModel * vNum.toModel + lamDen.toModel * vDen.toModel + offsetAir.toModel) trAir)
    (hchals : scChals trAir = List.ofFn (Fin.snoc zHi zM))
    (hclm : scClaim (lamNum.toModel * vNum.toModel + lamDen.toModel * vDen.toModel + offsetAir.toModel) trAir =
      (1 - zM) * (Multilinear.eqPoly tauHi zHi * airVal (Fin.snoc zHi zM) +
        (1 - yFinal.toModel) * Multilinear.eqPoly rHiLu zHi *
          (lamNum.toModel * luNum (Fin.snoc zHi zM) + lamDen.toModel * luDen (Fin.snoc zHi zM))) +
      maskEvalAir.toModel)
    (hgood : ¬ BadOuterAirZk resCount airVal luNum luDen resRows g layout records.size pubRat rLu
      yFinal vNum vDen lamNum lamDen offsetAir rHiLu tauHi zeta trAir) :
    (∀ b : Fin mHi → Bool, ∀ r ∈ resRows b, r = 0) ∧
    vNum.toModel - yFinal.toModel * gkrSpillRNum g layout records.size pubRat rLu =
      (1 - yFinal.toModel) * Multilinear.mleEval (fun b => luNum (Fin.snoc (fun i => bitF (b i)) 0)) rHiLu ∧
    vDen.toModel - yFinal.toModel * gkrSpillRDen g layout records.size rLu =
      (1 - yFinal.toModel) * Multilinear.mleEval (fun b => luDen (Fin.snoc (fun i => bitF (b i)) 0)) rHiLu := by
  have hnoFlip : ¬ SumcheckHasFlip 5
      (partialHypercubeSum (outerAirIntegrandZk airVal luNum luDen g layout.airPolyOff
        tauHi rHiLu yFinal.toModel lamNum.toModel lamDen.toModel))
      (lamNum.toModel * vNum.toModel + lamDen.toModel * vDen.toModel + offsetAir.toModel) trAir :=
    fun h => hgood (Or.inl h)
  have hnoPeel : ¬ BadOuterAirPeel resCount resRows
      (fun b => luNum (Fin.snoc (fun i => bitF (b i)) 0))
      (fun b => luDen (Fin.snoc (fun i => bitF (b i)) 0))
      (1 - yFinal.toModel)
      (vNum.toModel - yFinal.toModel * gkrSpillRNum g layout records.size pubRat rLu)
      (vDen.toModel - yFinal.toModel * gkrSpillRDen g layout records.size rLu)
      rHiLu tauHi zeta lamNum.toModel lamDen.toModel :=
    fun h => hgood (Or.inr h)
  -- Pull `offsetAir` and `maskEvalAir` exact equations from `hdiscs0`
  have hoffAir : zookMaskHypercubeSum g layout.airPolyOff (mHi + 1) 5 -
      gkrSpillModel g layout records.size pubRat rLu yFinal lamNum lamDen -
      offsetAir.toModel = 0 := by
    have hmem : zookMaskHypercubeSum g layout.airPolyOff (layout.m - 1) 5 -
        gkrSpillModel g layout records.size pubRat rLu yFinal lamNum lamDen -
        GoldilocksExt5.toModel offsetAir ∈
        hop4ZkMaskDiscrepancies g layout pubRat records rLu yFinal lamNum lamDen offsetAir
          zAirExt maskEvalAir offsetSh zShExt maskEvalSh := by
      unfold hop4ZkMaskDiscrepancies; simp
    have h0 := hdiscs0 _ hmem
    rwa [hlayoutM] at h0
  have hmevAir : zookMaskEvalFin g layout.airPolyOff 5 (Fin.snoc zHi zM) = maskEvalAir.toModel := by
    have hmem : zookMaskEval g layout.airPolyOff 5 zAirExt - GoldilocksExt5.toModel maskEvalAir ∈
        hop4ZkMaskDiscrepancies g layout pubRat records rLu yFinal lamNum lamDen offsetAir
          zAirExt maskEvalAir offsetSh zShExt maskEvalSh := by
      unfold hop4ZkMaskDiscrepancies; simp
    have h0 := sub_eq_zero.mp (hdiscs0 _ hmem)
    rw [← hzAirPt, zookMaskEvalFin_eq_zookMaskEval g layout.airPolyOff 5 zAirExt hzAirSz]
    exact h0
  have hend : scClaim (lamNum.toModel * vNum.toModel + lamDen.toModel * vDen.toModel + offsetAir.toModel) trAir =
      partialHypercubeSum (outerAirIntegrandZk airVal luNum luDen g layout.airPolyOff
        tauHi rHiLu yFinal.toModel lamNum.toModel lamDen.toModel) (scChals trAir) := by
    rw [hchals, partialHypercubeSum_full, hclm]
    unfold outerAirIntegrandZk
    have hlo : (fun i : Fin mHi => (Fin.snoc zHi zM : Fin (mHi + 1) → Fp5Model) i.castSucc) = zHi :=
      funext fun i => Fin.snoc_castSucc (α := fun _ => Fp5Model) zM zHi i
    have hlast : (Fin.snoc zHi zM : Fin (mHi + 1) → Fp5Model) (Fin.last mHi) = zM :=
      Fin.snoc_last (α := fun _ => Fp5Model) zM zHi
    dsimp only
    rw [hlo, hlast, hmevAir]
  have hinit := sumcheck_no_flip_implies_initial_eq trAir hchk hend hnoFlip
  rw [partialHypercubeSum_nil, outerAirIntegrandZk_hypercubeSum] at hinit
  have hrew : Multilinear.mleEval (fun b : Fin mHi → Bool => airVal (Fin.snoc (fun i => bitF (b i)) 0)) tauHi =
      outerAirSumM resRows tauHi zeta := by
    unfold outerAirSumM; congr 1; funext b; exact hairBool b
  rw [hrew] at hinit
  have hsp := gkrSpillModel_eq_linear g layout records.size pubRat rLu yFinal lamNum lamDen
  have hpeelEq :
      lamNum.toModel * (vNum.toModel - yFinal.toModel * gkrSpillRNum g layout records.size pubRat rLu) +
      lamDen.toModel * (vDen.toModel - yFinal.toModel * gkrSpillRDen g layout records.size rLu) =
      outerAirSumM resRows tauHi zeta +
      (1 - yFinal.toModel) *
        (lamNum.toModel * Multilinear.mleEval (fun b => luNum (Fin.snoc (fun i => bitF (b i)) 0)) rHiLu +
         lamDen.toModel * Multilinear.mleEval (fun b => luDen (Fin.snoc (fun i => bitF (b i)) 0)) rHiLu) := by
    linear_combination hinit + hoffAir + hsp
  exact outer_air_peel_sound hlen hpeelEq hnoPeel

/-- Per-round `RbrSound` bound (`≤ 5 / p^5` per round) for the ZK outer AIR sumcheck. -/
theorem outer_air_zk_rbr_bound {mHi : ℕ}
    {airVal luNum luDen : (Fin (mHi + 1) → Fp5Model) → Fp5Model}
    (hAir : HasCoordDeg 4 airVal) (hNum : HasCoordDeg 4 luNum) (hDen : HasCoordDeg 4 luDen)
    (g : Nat → Fp5Model) (airPolyOff : Nat)
    (vNum vDen yFinal lamNum lamDen offsetAir : Fp5Model) (rHiLu tauHi : Fin mHi → Fp5Model) :
    RbrSound (mHi + 1)
      (sumcheckDoomed 5 (lamNum * vNum + lamDen * vDen + offsetAir)
        (partialHypercubeSum (outerAirIntegrandZk airVal luNum luDen g airPolyOff
          tauHi rHiLu yFinal lamNum lamDen)))
      (fun _ => (5 : ℝ) / (Goldilocks.order : ℝ) ^ 5) := by
  obtain ⟨_, hspec⟩ := sumcheckSpec_of_coordDeg
    (outerAirIntegrandZk_hasCoordDeg_five hAir hNum hDen g airPolyOff tauHi rHiLu yFinal lamNum lamDen)
  exact hop4_outer_air_rbr_sound hspec _

/-! ## 3. Concrete Trace Inputs & Instantiations (`CoreChipAir` v2 & `WhirVerAir`, Trans & ZK) -/

/-- Canonical `Array GoldilocksExt5` built from a coordinate vector `x : Fin mHi → Fp5Model`. -/
def xHiOfFp5 {mHi : ℕ} (x : Fin mHi → Fp5Model) : Array GoldilocksExt5 :=
  Array.ofFn fun i : Fin mHi => ext5OfFp5 (x i)

/-- Canonical `Array Goldilocks` Boolean address bits for row `b : Fin mHi → Bool`. -/
def xHiOfBool {mHi : ℕ} (b : Fin mHi → Bool) : Array Goldilocks :=
  Array.ofFn fun i : Fin mHi => if b i then Goldilocks.one else Goldilocks.zero

theorem xHiOfFp5_multilinear {mHi : ℕ} :
    XHiMultilinear (xHiOfFp5 (mHi := mHi)) mHi := by
  refine ⟨fun _ => Array.size_ofFn, fun k => ?_⟩
  have hget : (fun x : Fin mHi → Fp5Model => ((xHiOfFp5 x).getD k 0).toModel) =
      (fun x : Fin mHi → Fp5Model => if h : k < mHi then x ⟨k, h⟩ else 0) := by
    funext x
    by_cases hk : k < mHi
    · simp only [xHiOfFp5, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, hk, ↓reduceDIte,
        Option.getD_some, toModel_ext5OfFp5]
    · simp only [xHiOfFp5, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, hk, ↓reduceDIte,
        Option.getD_none]
      exact GoldilocksExt5.toModel_zero
  rw [hget]
  exact multilinearOnNat_coordOrZero k

theorem xHiOfFp5_zk_multilinear {mHi : ℕ} :
    XHiMultilinear (fun x : Fin (mHi + 1) → Fp5Model => xHiOfFp5 (fun i : Fin mHi => x i.castSucc)) mHi := by
  refine ⟨fun _ => Array.size_ofFn, fun k => ?_⟩
  by_cases hk : k < mHi
  · have hget : ∀ x : Fin (mHi + 1) → Fp5Model,
        ((xHiOfFp5 (fun i : Fin mHi => x i.castSucc)).getD k 0).toModel =
        x (⟨k, hk⟩ : Fin mHi).castSucc := fun x => by
      simp only [xHiOfFp5, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, hk, ↓reduceDIte,
        Option.getD_some, toModel_ext5OfFp5]
    simp_rw [hget]
    exact ⟨fun j hj x v => by
      have hne : j.val ≠ k := by simpa using hj
      have hfin : (⟨k, hk⟩ : Fin mHi).castSucc ≠ j := fun h => hne (congrArg Fin.val h).symm
      exact Function.update_of_ne hfin v x,
      hasCoordDeg_coord _⟩
  · have hget : ∀ x : Fin (mHi + 1) → Fp5Model,
        ((xHiOfFp5 (fun i : Fin mHi => x i.castSucc)).getD k 0).toModel = 0 := fun x => by
      simp only [xHiOfFp5, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, hk, ↓reduceDIte,
        Option.getD_none]
      exact GoldilocksExt5.toModel_zero
    simp_rw [hget]
    exact multilinearOnNat_mono (Finset.empty_subset _) (multilinearOnNat_const 0)

theorem xHiOfFp5_bool_toModel {mHi : ℕ} (b : Fin mHi → Bool) :
    (xHiOfFp5 (fun i => bitF (b i))).map GoldilocksExt5.toModel =
    (xHiOfBool b).map (fun g => Fp5Model.embedHom (Goldilocks.toZMod g)) := by
  apply Array.ext
  · simp [xHiOfFp5, xHiOfBool]
  · intro i hi1 _
    simp only [Array.getElem_map, xHiOfFp5, xHiOfBool, Array.getElem_ofFn, toModel_ext5OfFp5]
    cases b ⟨i, by simp [xHiOfFp5] at hi1; exact hi1⟩
    · simp only [bitF, Bool.false_eq_true, ↓reduceIte]
      exact (map_zero Fp5Model.embedHom).symm
    · simp only [bitF, ↓reduceIte]
      exact (map_one Fp5Model.embedHom).symm

/-- Base-field `ShiftIn` at macro-row `g : Fin (2 ^ mHi)` of trace `W`. -/
def traceShiftIn {mHi : ℕ} (W : Fin (2 ^ mHi) → MacroRow Goldilocks)
    (g : Fin (2 ^ mHi)) : ShiftIn Goldilocks :=
  shiftInAt (traceToNat W) (g.val / 4) (g.val % 4)

/-- Boolean-hypercube evaluation of `mleMacroRow`: equals embedded base-field macro-row `W g`. -/
theorem mleMacroRow_bool {m : ℕ} (W : Fin (2 ^ (m - 2)) → MacroRow Goldilocks)
    (b : Fin (m - 2) → Bool) :
    mleMacroRow W (fun i => bitF (b i)) =
    mapMacroRow (fun g => Fp5Model.embedHom (Goldilocks.toZMod g)) (W ⟨natOfBits b, natOfBits_lt b⟩) := by
  funext bank col
  unfold mleMacroRow mapMacroRow
  rw [mleEval_bool]

/-- Boolean-hypercube evaluation of `mleShiftIn`: equals embedded base-field `traceShiftIn W g`. -/
theorem mleShiftIn_bool {m : ℕ} (W : Fin (2 ^ (m - 2)) → MacroRow Goldilocks)
    (b : Fin (m - 2) → Bool) :
    mleShiftIn W (fun i => bitF (b i)) =
    mapShiftIn (fun g => Fp5Model.embedHom (Goldilocks.toZMod g))
      (traceShiftIn W ⟨natOfBits b, natOfBits_lt b⟩) := by
  unfold mleShiftIn mapShiftIn traceShiftIn shiftInAtModel
  simp only [ShiftIn.mk.injEq]
  refine ⟨funext fun j => ?_, funext fun j => ?_, funext fun j => ?_,
          funext fun j => ?_, funext fun r => ?_, funext fun r => ?_⟩
  all_goals rw [mleEval_bool]

theorem mleMacroRowZk_zero {m : ℕ} (hm : 2 ≤ m)
    (WExt : Fin (2 ^ (m - 1)) → MacroRow Goldilocks) (zHi : Fin (m - 2) → Fp5Model) :
    mleMacroRowZk hm WExt zHi 0 = mleMacroRow (lowerHalfTrace hm WExt) zHi := by
  funext bank col; unfold mleMacroRowZk; ring

theorem mleShiftInZk_zero {m : ℕ} (hm : 2 ≤ m)
    (WExt : Fin (2 ^ (m - 1)) → MacroRow Goldilocks) (zHi : Fin (m - 2) → Fp5Model) :
    mleShiftInZk hm WExt zHi 0 = mleShiftIn (lowerHalfTrace hm WExt) zHi := by
  unfold mleShiftInZk
  simp only [sub_zero, one_mul, zero_mul, add_zero]

/-- `OuterInputsDeg1` for Transparent committed base-field trace `W`. -/
theorem transInputs_outerInputsDeg1 {m : ℕ}
    (W : Fin (2 ^ (m - 2)) → MacroRow Goldilocks) :
    OuterInputsDeg1
      (xHiOfFp5 (mHi := m - 2))
      (fun x => mapMacroRow ext5OfFp5 (mleMacroRow W x))
      (fun x => mapShiftIn ext5OfFp5 (mleShiftIn W x)) (m - 2) := by
  refine ⟨xHiOfFp5_multilinear, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro b c; unfold HasDegE mapMacroRow; simp_rw [toModel_ext5OfFp5]
    exact hasCoordDeg_of_isMultilinear (mleEval_isMultilinear _)
  · intro j; unfold HasDegE mapShiftIn; simp_rw [toModel_ext5OfFp5]
    exact hasCoordDeg_of_isMultilinear (mleEval_isMultilinear _)
  · intro j; unfold HasDegE mapShiftIn; simp_rw [toModel_ext5OfFp5]
    exact hasCoordDeg_of_isMultilinear (mleEval_isMultilinear _)
  · intro j; unfold HasDegE mapShiftIn; simp_rw [toModel_ext5OfFp5]
    exact hasCoordDeg_of_isMultilinear (mleEval_isMultilinear _)
  · intro j; unfold HasDegE mapShiftIn; simp_rw [toModel_ext5OfFp5]
    exact hasCoordDeg_of_isMultilinear (mleEval_isMultilinear _)
  · intro r; unfold HasDegE mapShiftIn; simp_rw [toModel_ext5OfFp5]
    exact hasCoordDeg_of_isMultilinear (mleEval_isMultilinear _)
  · intro r; unfold HasDegE mapShiftIn; simp_rw [toModel_ext5OfFp5]
    exact hasCoordDeg_of_isMultilinear (mleEval_isMultilinear _)

private theorem hasCoordDeg_one_zkBlend {mHi : ℕ}
    (fLo fHi : (Fin mHi → Bool) → Fp5Model) :
    HasCoordDeg 1 (fun x : Fin (mHi + 1) → Fp5Model =>
      (1 - x (Fin.last mHi)) * Multilinear.mleEval fLo (fun i => x i.castSucc) +
      x (Fin.last mHi) * Multilinear.mleEval fHi (fun i => x i.castSucc)) := by
  let fExt : (Fin (mHi + 1) → Bool) → Fp5Model := fun b =>
    if b (Fin.last mHi) then fHi (fun i => b i.castSucc) else fLo (fun i => b i.castSucc)
  have heq : (fun x : Fin (mHi + 1) → Fp5Model =>
      (1 - x (Fin.last mHi)) * Multilinear.mleEval fLo (fun i => x i.castSucc) +
      x (Fin.last mHi) * Multilinear.mleEval fHi (fun i => x i.castSucc)) =
      fun x => Multilinear.mleEval fExt x := by
    funext x
    unfold Multilinear.mleEval
    let e : ((Fin mHi → Bool) × Bool) ≃ (Fin (mHi + 1) → Bool) :=
      { toFun := fun p => Fin.snoc p.1 p.2
        invFun := fun b => (fun i => b i.castSucc, b (Fin.last mHi))
        left_inv := fun ⟨bHi, bm⟩ => Prod.ext
          (funext fun i => Fin.snoc_castSucc (α := fun _ => Bool) bm bHi i)
          (Fin.snoc_last (α := fun _ => Bool) bm bHi)
        right_inv := fun b => funext fun i =>
          Fin.lastCases (by simp) (fun j => by simp) i }
    symm
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    have hinner : ∀ bHi : Fin mHi → Bool,
        (∑ bm : Bool, fExt (e (bHi, bm)) * Multilinear.eqPoly (fun i => bitF (e (bHi, bm) i)) x) =
        (1 - x (Fin.last mHi)) * (fLo bHi * Multilinear.eqPoly (fun i => bitF (bHi i)) (fun i => x i.castSucc)) +
        x (Fin.last mHi) * (fHi bHi * Multilinear.eqPoly (fun i => bitF (bHi i)) (fun i => x i.castSucc)) := fun bHi => by
      rw [Fintype.sum_bool]
      have h0 : Multilinear.eqPoly (fun i => bitF (e (bHi, false) i)) x =
          Multilinear.eqPoly (fun i => bitF (bHi i)) (fun i => x i.castSucc) * (1 - x (Fin.last mHi)) := by
        unfold Multilinear.eqPoly; rw [Fin.prod_univ_castSucc]
        simp only [e, Equiv.coe_fn_mk, Fin.snoc_castSucc, Fin.snoc_last, bitF, Bool.false_eq_true, ↓reduceIte]
        ring
      have h1 : Multilinear.eqPoly (fun i => bitF (e (bHi, true) i)) x =
          Multilinear.eqPoly (fun i => bitF (bHi i)) (fun i => x i.castSucc) * x (Fin.last mHi) := by
        unfold Multilinear.eqPoly; rw [Fin.prod_univ_castSucc]
        simp only [e, Equiv.coe_fn_mk, Fin.snoc_castSucc, Fin.snoc_last, bitF, ↓reduceIte]
        ring
      rw [h0, h1]
      simp only [fExt, e, Equiv.coe_fn_mk, Fin.snoc_last, Fin.snoc_castSucc, Bool.false_eq_true, ↓reduceIte]
      ring
    simp_rw [hinner]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [heq]
  exact hasCoordDeg_of_isMultilinear (mleEval_isMultilinear fExt)

/-- `OuterInputsDeg1` for ZK MSB-blinded committed trace `WExt`. -/
theorem zkInputs_outerInputsDeg1 {m : ℕ} (hm : 5 ≤ m)
    (WExt : Fin (2 ^ (m - 1)) → MacroRow Goldilocks) :
    OuterInputsDeg1
      (fun x : Fin ((m - 2) + 1) → Fp5Model => xHiOfFp5 (fun i : Fin (m - 2) => x i.castSucc))
      (fun x => mapMacroRow ext5OfFp5 (mleMacroRowZk (by omega) WExt (fun i => x i.castSucc) (x (Fin.last (m - 2)))))
      (fun x => mapShiftIn ext5OfFp5 (mleShiftInZk (by omega) WExt (fun i => x i.castSucc) (x (Fin.last (m - 2)))))
      (m - 2) := by
  refine ⟨xHiOfFp5_zk_multilinear, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro b c; unfold HasDegE mapMacroRow mleMacroRowZk mleMacroRow; simp_rw [toModel_ext5OfFp5]
    exact hasCoordDeg_one_zkBlend _ _
  · intro j; unfold HasDegE mapShiftIn mleShiftInZk mleShiftIn; simp_rw [toModel_ext5OfFp5]
    exact hasCoordDeg_one_zkBlend _ _
  · intro j; unfold HasDegE mapShiftIn mleShiftInZk mleShiftIn; simp_rw [toModel_ext5OfFp5]
    exact hasCoordDeg_one_zkBlend _ _
  · intro j; unfold HasDegE mapShiftIn mleShiftInZk mleShiftIn; simp_rw [toModel_ext5OfFp5]
    exact hasCoordDeg_one_zkBlend _ _
  · intro j; unfold HasDegE mapShiftIn mleShiftInZk mleShiftIn; simp_rw [toModel_ext5OfFp5]
    exact hasCoordDeg_one_zkBlend _ _
  · intro r; unfold HasDegE mapShiftIn mleShiftInZk mleShiftIn; simp_rw [toModel_ext5OfFp5]
    exact hasCoordDeg_one_zkBlend _ _
  · intro r; unfold HasDegE mapShiftIn mleShiftInZk mleShiftIn; simp_rw [toModel_ext5OfFp5]
    exact hasCoordDeg_one_zkBlend _ _

/-- Helper: injecting `Goldilocks` into `Fp5Model` via `Fp5Model.embedHom ∘ Goldilocks.toZMod`
reflects zero (`Fp5Model.embedHom g.toZMod = 0 → g = Goldilocks.zero`). -/
theorem gl_eq_zero_of_embed_eq_zero {g : Goldilocks}
    (h : Fp5Model.embedHom (Goldilocks.toZMod g) = 0) : g = Goldilocks.zero :=
  (toZMod_eq_zero_iff g).mp (congrArg Fp5Model.c0 h)

/-- Exact 16-leaf numerator table on the `(m + 2)`-bit GKR leaf hypercube for `CoreChipAir` v2. -/
def coreLeafNumTable {m : ℕ} (alphaLu betaBus : GoldilocksExt5)
    (W : Fin (2 ^ (m - 2)) → MacroRow Goldilocks)
    (bHi : Fin (m - 2) → Bool) (bSlot : Fin 4 → Bool) : Fp5Model :=
  let g : Fin (2 ^ (m - 2)) := ⟨natOfBits bHi, natOfBits_lt bHi⟩
  ((coreModes16 alphaLu betaBus
      (xHiOfFp5 (fun i => bitF (bHi i)))
      (mapMacroRow GoldilocksExt5.embed (W g))
      (embedShiftIn (traceShiftIn W g))).toList.map
    fun p => p.1.toModel * (p.2[natOfBits bSlot]!.1.toModel)).sum

/-- Exact 16-leaf denominator table on the `(m + 2)`-bit GKR leaf hypercube for `CoreChipAir` v2. -/
def coreLeafDenTable {m : ℕ} (alphaLu betaBus : GoldilocksExt5)
    (W : Fin (2 ^ (m - 2)) → MacroRow Goldilocks)
    (bHi : Fin (m - 2) → Bool) (bSlot : Fin 4 → Bool) : Fp5Model :=
  let g : Fin (2 ^ (m - 2)) := ⟨natOfBits bHi, natOfBits_lt bHi⟩
  ((coreModes16 alphaLu betaBus
      (xHiOfFp5 (fun i => bitF (bHi i)))
      (mapMacroRow GoldilocksExt5.embed (W g))
      (embedShiftIn (traceShiftIn W g))).toList.map
    fun p => p.1.toModel * (p.2[natOfBits bSlot]!.2.toModel)).sum

/-- Exact 16-leaf numerator table on the `(m + 2)`-bit GKR leaf hypercube for `WhirVerAir`. -/
def whirVerLeafNumTable {m : ℕ} (phaseTable : Array PhaseEntry)
    (alphaLu betaBus : GoldilocksExt5)
    (W : Fin (2 ^ (m - 2)) → MacroRow Goldilocks)
    (bHi : Fin (m - 2) → Bool) (bSlot : Fin 4 → Bool) : Fp5Model :=
  let g : Fin (2 ^ (m - 2)) := ⟨natOfBits bHi, natOfBits_lt bHi⟩
  ((whirVerModes16 phaseTable alphaLu betaBus
      (xHiOfFp5 (fun i => bitF (bHi i)))
      (mapMacroRow GoldilocksExt5.embed (W g))
      (embedShiftIn (traceShiftIn W g))).toList.map
    fun p => p.1.toModel * (p.2[natOfBits bSlot]!.1.toModel)).sum

/-- Exact 16-leaf denominator table on the `(m + 2)`-bit GKR leaf hypercube for `WhirVerAir`. -/
def whirVerLeafDenTable {m : ℕ} (phaseTable : Array PhaseEntry)
    (alphaLu betaBus : GoldilocksExt5)
    (W : Fin (2 ^ (m - 2)) → MacroRow Goldilocks)
    (bHi : Fin (m - 2) → Bool) (bSlot : Fin 4 → Bool) : Fp5Model :=
  let g : Fin (2 ^ (m - 2)) := ⟨natOfBits bHi, natOfBits_lt bHi⟩
  ((whirVerModes16 phaseTable alphaLu betaBus
      (xHiOfFp5 (fun i => bitF (bHi i)))
      (mapMacroRow GoldilocksExt5.embed (W g))
      (embedShiftIn (traceShiftIn W g))).toList.map
    fun p => p.1.toModel * (p.2[natOfBits bSlot]!.2.toModel)).sum

private theorem mapMacroRow_ext5OfFp5_embed {w : MacroRow Goldilocks} :
    mapMacroRow ext5OfFp5 (mapMacroRow (fun g => Fp5Model.embedHom (Goldilocks.toZMod g)) w) =
    mapMacroRow GoldilocksExt5.embed w := by
  funext b c; exact ext5OfFp5_embedHom (w b c)

private theorem mapShiftIn_ext5OfFp5_embed {s : ShiftIn Goldilocks} :
    mapShiftIn ext5OfFp5 (mapShiftIn (fun g => Fp5Model.embedHom (Goldilocks.toZMod g)) s) =
    embedShiftIn s := by
  cases s; unfold mapShiftIn embedShiftIn
  simp only [ShiftIn.mk.injEq]
  refine ⟨funext fun _ => ext5OfFp5_embedHom _, funext fun _ => ext5OfFp5_embedHom _,
          funext fun _ => ext5OfFp5_embedHom _, funext fun _ => ext5OfFp5_embedHom _,
          funext fun _ => ext5OfFp5_embedHom _, funext fun _ => ext5OfFp5_embedHom _⟩

/-- Named degree-4 `CoreChipAir` v2 residual polynomial evaluated at `x : Fin (m - 2) → Fp5Model`. -/
def coreAirEvalFn {m : ℕ} (W : Fin (2 ^ (m - 2)) → MacroRow Goldilocks) (zeta : GoldilocksExt5)
    (x : Fin (m - 2) → Fp5Model) : Fp5Model :=
  (residualsPoly (coreChipV2Residuals inv2_32Ext5.toModel inv2Ext5.toModel inv256Ext5.toModel
    ((xHiOfFp5 x).map GoldilocksExt5.toModel) (mleMacroRow W x) (mleShiftIn W x))).eval zeta.toModel

/-- Named degree-4 `CoreChipAir` v2 16-leaf LogUp numerator MLE at `x : Fin (m - 2) → Fp5Model`. -/
def coreLeafNumFn {m : ℕ} (W : Fin (2 ^ (m - 2)) → MacroRow Goldilocks)
    (alphaLu betaBus : GoldilocksExt5) (rSlot : Array GoldilocksExt5)
    (x : Fin (m - 2) → Fp5Model) : Fp5Model :=
  Multilinear.mleEval
    (fun b : Fin 4 → Bool =>
      ((coreModes16 alphaLu betaBus (xHiOfFp5 x)
        (mapMacroRow ext5OfFp5 (mleMacroRow W x)) (mapShiftIn ext5OfFp5 (mleShiftIn W x))).toList.map
        fun p => p.1.toModel * (p.2[natOfBits b]!.1.toModel)).sum)
    (fun i : Fin 4 => (rSlot[i.val]!).toModel)

/-- Named degree-4 `CoreChipAir` v2 16-leaf LogUp denominator MLE at `x : Fin (m - 2) → Fp5Model`. -/
def coreLeafDenFn {m : ℕ} (W : Fin (2 ^ (m - 2)) → MacroRow Goldilocks)
    (alphaLu betaBus : GoldilocksExt5) (rSlot : Array GoldilocksExt5)
    (x : Fin (m - 2) → Fp5Model) : Fp5Model :=
  Multilinear.mleEval
    (fun b : Fin 4 → Bool =>
      ((coreModes16 alphaLu betaBus (xHiOfFp5 x)
        (mapMacroRow ext5OfFp5 (mleMacroRow W x)) (mapShiftIn ext5OfFp5 (mleShiftIn W x))).toList.map
        fun p => p.1.toModel * (p.2[natOfBits b]!.2.toModel)).sum)
    (fun i : Fin 4 => (rSlot[i.val]!).toModel)

/-- Named `CoreChipAir` v2 residual list on Boolean hypercube row `b`. -/
def coreResRowsFn {m : ℕ} (W : Fin (2 ^ (m - 2)) → MacroRow Goldilocks)
    (b : Fin (m - 2) → Bool) : List Fp5Model :=
  coreChipV2Residuals inv2_32Ext5.toModel inv2Ext5.toModel inv256Ext5.toModel
    ((xHiOfFp5 (fun i => bitF (b i))).map GoldilocksExt5.toModel)
    (mleMacroRow W (fun i => bitF (b i))) (mleShiftIn W (fun i => bitF (b i)))

/-- Named degree-4 `WhirVerAir` residual polynomial evaluated at `x : Fin (m - 2) → Fp5Model`. -/
def whirVerAirEvalFn {m : ℕ} (W : Fin (2 ^ (m - 2)) → MacroRow Goldilocks) (zeta : GoldilocksExt5)
    (x : Fin (m - 2) → Fp5Model) : Fp5Model :=
  (residualsPoly (whirVerAirResiduals inv2_32Ext5.toModel inv2Ext5.toModel inv256Ext5.toModel
    ((xHiOfFp5 x).map GoldilocksExt5.toModel) (mleMacroRow W x) (mleShiftIn W x))).eval zeta.toModel

/-- Named degree-4 `WhirVerAir` 16-leaf LogUp numerator MLE at `x : Fin (m - 2) → Fp5Model`. -/
def whirVerLeafNumFn {m : ℕ} (phaseTable : Array PhaseEntry)
    (W : Fin (2 ^ (m - 2)) → MacroRow Goldilocks)
    (alphaLu betaBus : GoldilocksExt5) (rSlot : Array GoldilocksExt5)
    (x : Fin (m - 2) → Fp5Model) : Fp5Model :=
  Multilinear.mleEval
    (fun b : Fin 4 → Bool =>
      ((whirVerModes16 phaseTable alphaLu betaBus (xHiOfFp5 x)
        (mapMacroRow ext5OfFp5 (mleMacroRow W x)) (mapShiftIn ext5OfFp5 (mleShiftIn W x))).toList.map
        fun p => p.1.toModel * (p.2[natOfBits b]!.1.toModel)).sum)
    (fun i : Fin 4 => (rSlot[i.val]!).toModel)

/-- Named degree-4 `WhirVerAir` 16-leaf LogUp denominator MLE at `x : Fin (m - 2) → Fp5Model`. -/
def whirVerLeafDenFn {m : ℕ} (phaseTable : Array PhaseEntry)
    (W : Fin (2 ^ (m - 2)) → MacroRow Goldilocks)
    (alphaLu betaBus : GoldilocksExt5) (rSlot : Array GoldilocksExt5)
    (x : Fin (m - 2) → Fp5Model) : Fp5Model :=
  Multilinear.mleEval
    (fun b : Fin 4 → Bool =>
      ((whirVerModes16 phaseTable alphaLu betaBus (xHiOfFp5 x)
        (mapMacroRow ext5OfFp5 (mleMacroRow W x)) (mapShiftIn ext5OfFp5 (mleShiftIn W x))).toList.map
        fun p => p.1.toModel * (p.2[natOfBits b]!.2.toModel)).sum)
    (fun i : Fin 4 => (rSlot[i.val]!).toModel)

/-- Named `WhirVerAir` residual list on Boolean hypercube row `b`. -/
def whirVerResRowsFn {m : ℕ} (W : Fin (2 ^ (m - 2)) → MacroRow Goldilocks)
    (b : Fin (m - 2) → Bool) : List Fp5Model :=
  whirVerAirResiduals inv2_32Ext5.toModel inv2Ext5.toModel inv256Ext5.toModel
    ((xHiOfFp5 (fun i => bitF (b i))).map GoldilocksExt5.toModel)
    (mleMacroRow W (fun i => bitF (b i))) (mleShiftIn W (fun i => bitF (b i)))

/-- Named ZK degree-4 `WhirVerAir` residual polynomial over `(xHi, x_m)`. -/
def whirVerAirEvalZkFn {m : ℕ} (hm : 2 ≤ m)
    (WExt : Fin (2 ^ (m - 1)) → MacroRow Goldilocks) (zeta : GoldilocksExt5)
    (x : Fin ((m - 2) + 1) → Fp5Model) : Fp5Model :=
  (residualsPoly (whirVerAirResiduals inv2_32Ext5.toModel inv2Ext5.toModel inv256Ext5.toModel
    ((xHiOfFp5 (fun i => x i.castSucc)).map GoldilocksExt5.toModel)
    (mleMacroRowZk hm WExt (fun i => x i.castSucc) (x (Fin.last (m - 2))))
    (mleShiftInZk hm WExt (fun i => x i.castSucc) (x (Fin.last (m - 2)))))).eval zeta.toModel

/-- Named ZK degree-4 `WhirVerAir` 16-leaf LogUp numerator MLE over `(xHi, x_m)`. -/
def whirVerLeafNumZkFn {m : ℕ} (hm : 2 ≤ m) (phaseTable : Array PhaseEntry)
    (WExt : Fin (2 ^ (m - 1)) → MacroRow Goldilocks)
    (alphaLu betaBus : GoldilocksExt5) (rSlot : Array GoldilocksExt5)
    (x : Fin ((m - 2) + 1) → Fp5Model) : Fp5Model :=
  Multilinear.mleEval
    (fun b : Fin 4 → Bool =>
      ((whirVerModes16 phaseTable alphaLu betaBus (xHiOfFp5 (fun i => x i.castSucc))
        (mapMacroRow ext5OfFp5 (mleMacroRowZk hm WExt (fun i => x i.castSucc) (x (Fin.last (m - 2)))))
        (mapShiftIn ext5OfFp5 (mleShiftInZk hm WExt (fun i => x i.castSucc) (x (Fin.last (m - 2)))))).toList.map
        fun p => p.1.toModel * (p.2[natOfBits b]!.1.toModel)).sum)
    (fun i : Fin 4 => (rSlot[i.val]!).toModel)

/-- Named ZK degree-4 `WhirVerAir` 16-leaf LogUp denominator MLE over `(xHi, x_m)`. -/
def whirVerLeafDenZkFn {m : ℕ} (hm : 2 ≤ m) (phaseTable : Array PhaseEntry)
    (WExt : Fin (2 ^ (m - 1)) → MacroRow Goldilocks)
    (alphaLu betaBus : GoldilocksExt5) (rSlot : Array GoldilocksExt5)
    (x : Fin ((m - 2) + 1) → Fp5Model) : Fp5Model :=
  Multilinear.mleEval
    (fun b : Fin 4 → Bool =>
      ((whirVerModes16 phaseTable alphaLu betaBus (xHiOfFp5 (fun i => x i.castSucc))
        (mapMacroRow ext5OfFp5 (mleMacroRowZk hm WExt (fun i => x i.castSucc) (x (Fin.last (m - 2)))))
        (mapShiftIn ext5OfFp5 (mleShiftInZk hm WExt (fun i => x i.castSucc) (x (Fin.last (m - 2)))))).toList.map
        fun p => p.1.toModel * (p.2[natOfBits b]!.2.toModel)).sum)
    (fun i : Fin 4 => (rSlot[i.val]!).toModel)

/-- **Concrete `CoreChipAir` v2 Transparent Outer AIR Extraction Theorem:**
Given committed base-field trace `W`, shift-extracted `(wCur, wShift) = (mleMacroRow W zHi, mleShiftIn W zHi)`,
and accepting degree-5 outer AIR sumcheck with `¬ BadOuterAirTrans`, extracts:
1. **ALL `coreChipV2Residuals` vanish identically over `Goldilocks` on EVERY macro-row `g ∈ Fin (2^(m-2))`**, AND
2. **`vNum` & `vDen` equal the exact nested MLE of `coreLeafNumTable` & `coreLeafDenTable` at `(rSlot, rHiLu)`!** -/
theorem coreChipV2_outer_air_extract_transparent {m : ℕ}
    (W : Fin (2 ^ (m - 2)) → MacroRow Goldilocks)
    (alphaLu betaBus vNum vDen zeta lamNum lamDen : GoldilocksExt5)
    (rSlot : Array GoldilocksExt5) (hrSlot : rSlot.size = 4)
    (rHiLu tauHi zHi : Fin (m - 2) → Fp5Model)
    (wCur : MacroRow GoldilocksExt5) (wShift : ShiftIn GoldilocksExt5)
    (hwCur : mapMacroRow GoldilocksExt5.toModel wCur = mleMacroRow W zHi)
    (hwShift : mapShiftIn GoldilocksExt5.toModel wShift = mleShiftIn W zHi)
    (zHiArr : Array GoldilocksExt5) (hzHiSz : zHiArr.size = m - 2)
    (hzHiPt : Qrom.arrayToFinExt5 (m - 2) zHiArr = zHi)
    (luNumVal luDenVal : GoldilocksExt5)
    (hLeaves : evalCore16LogupLeaves alphaLu betaBus zHiArr rSlot wCur wShift = some (luNumVal, luDenVal))
    (trAir : Transcript Fp5Model[X] (fun _ => Fp5Model) (m - 2))
    (hchk : scChecks 5 (lamNum.toModel * vNum.toModel + lamDen.toModel * vDen.toModel) trAir)
    (hchals : scChals trAir = List.ofFn zHi)
    (hclm : scClaim (lamNum.toModel * vNum.toModel + lamDen.toModel * vDen.toModel) trAir =
      Multilinear.eqPoly tauHi zHi * (evalCoreBankedAirResidual zHiArr wCur wShift zeta).toModel +
      Multilinear.eqPoly rHiLu zHi * (lamNum.toModel * luNumVal.toModel + lamDen.toModel * luDenVal.toModel))
    (hgood : ¬ BadOuterAirTrans coreChipV2ResidualCount
      (coreAirEvalFn W zeta) (coreLeafNumFn W alphaLu betaBus rSlot)
      (coreLeafDenFn W alphaLu betaBus rSlot) (coreResRowsFn W)
      vNum.toModel vDen.toModel rHiLu tauHi zeta.toModel lamNum.toModel lamDen.toModel trAir) :
    (∀ g : Fin (2 ^ (m - 2)),
      ∀ r ∈ coreChipV2Residuals inv2_32Base inv2Base inv256Base
        (xHiOfBool (bitsOfNat (m - 2) g.val)) (W g) (traceShiftIn W g), r = Goldilocks.zero) ∧
    vNum.toModel = Multilinear.mleEval
      (fun bHi => Multilinear.mleEval (coreLeafNumTable alphaLu betaBus W bHi)
        (fun i : Fin 4 => (rSlot[i.val]!).toModel)) rHiLu ∧
    vDen.toModel = Multilinear.mleEval
      (fun bHi => Multilinear.mleEval (coreLeafDenTable alphaLu betaBus W bHi)
        (fun i : Fin 4 => (rSlot[i.val]!).toModel)) rHiLu := by
  have hzArrEq : zHiArr = xHiOfFp5 zHi := by
    apply Array.ext
    · simp [hzHiSz, xHiOfFp5]
    · intro i hi1 _
      have hi' : i < m - 2 := by omega
      have h1 : (zHiArr[i]'hi1).toModel = zHi ⟨i, hi'⟩ := by
        rw [← hzHiPt]; unfold Qrom.arrayToFinExt5; simp [getElem!_pos zHiArr i hi1]
      apply toModel_injective
      simp [xHiOfFp5, h1, toModel_ext5OfFp5]
  have hwCurEq : wCur = mapMacroRow ext5OfFp5 (mleMacroRow W zHi) := by
    funext b c; apply toModel_injective
    have h := congrFun (congrFun hwCur b) c
    simp only [mapMacroRow, toModel_ext5OfFp5] at h ⊢
    exact h
  have hwShiftEq : wShift = mapShiftIn ext5OfFp5 (mleShiftIn W zHi) := by
    have ha : ∀ j, wShift.aIn j = ext5OfFp5 ((mleShiftIn W zHi).aIn j) := fun j =>
      toModel_injective (by rw [toModel_ext5OfFp5]; exact congrFun (congrArg ShiftIn.aIn hwShift) j)
    have hc : ∀ j, wShift.cIn j = ext5OfFp5 ((mleShiftIn W zHi).cIn j) := fun j =>
      toModel_injective (by rw [toModel_ext5OfFp5]; exact congrFun (congrArg ShiftIn.cIn hwShift) j)
    have hb : ∀ j, wShift.bIn j = ext5OfFp5 ((mleShiftIn W zHi).bIn j) := fun j =>
      toModel_injective (by rw [toModel_ext5OfFp5]; exact congrFun (congrArg ShiftIn.bIn hwShift) j)
    have hd : ∀ j, wShift.dIn j = ext5OfFp5 ((mleShiftIn W zHi).dIn j) := fun j =>
      toModel_injective (by rw [toModel_ext5OfFp5]; exact congrFun (congrArg ShiftIn.dIn hwShift) j)
    have hg : ∀ r, wShift.sGPrev r = ext5OfFp5 ((mleShiftIn W zHi).sGPrev r) := fun r =>
      toModel_injective (by rw [toModel_ext5OfFp5]; exact congrFun (congrArg ShiftIn.sGPrev hwShift) r)
    have hbi : ∀ r, wShift.sBInitPrev r = ext5OfFp5 ((mleShiftIn W zHi).sBInitPrev r) := fun r =>
      toModel_injective (by rw [toModel_ext5OfFp5]; exact congrFun (congrArg ShiftIn.sBInitPrev hwShift) r)
    cases wShift; unfold mapShiftIn; simp only [ShiftIn.mk.injEq]
    exact ⟨funext ha, funext hc, funext hb, funext hd, funext hg, funext hbi⟩
  obtain ⟨nVal, dVal, hEval, hnM, hdM⟩ :=
    evalCore16LogupLeaves_toModel alphaLu betaBus zHiArr rSlot wCur wShift hrSlot
  have hpair := Option.some.inj (hLeaves.symm.trans hEval)
  rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
  have hAirPt : (evalCoreBankedAirResidual zHiArr wCur wShift zeta).toModel = coreAirEvalFn W zeta zHi := by
    rw [evalCoreBankedAirResidual_toModel, hzArrEq, hwCur, hwShift]; rfl
  have hLuNPt : luNumVal.toModel = coreLeafNumFn W alphaLu betaBus rSlot zHi := by
    rw [hnM, hzArrEq, hwCurEq, hwShiftEq]; rfl
  have hLuDPt : luDenVal.toModel = coreLeafDenFn W alphaLu betaBus rSlot zHi := by
    rw [hdM, hzArrEq, hwCurEq, hwShiftEq]; rfl
  have hclm' : scClaim (lamNum.toModel * vNum.toModel + lamDen.toModel * vDen.toModel) trAir =
      outerAirIntegrandTrans (coreAirEvalFn W zeta) (coreLeafNumFn W alphaLu betaBus rSlot)
        (coreLeafDenFn W alphaLu betaBus rSlot) tauHi rHiLu lamNum.toModel lamDen.toModel zHi := by
    unfold outerAirIntegrandTrans
    rw [hclm, hAirPt, hLuNPt, hLuDPt]
  obtain ⟨hResM, hN, hD⟩ := outer_air_extract_transparent
    (fun b => coreChipV2Residuals_length _ _ _ _ _ _) (fun _ => rfl) hchk hchals hclm' hgood
  refine ⟨?_, ?_, ?_⟩
  · intro g r hr
    let b := bitsOfNat (m - 2) g.val
    have hbg : (⟨natOfBits b, natOfBits_lt b⟩ : Fin (2 ^ (m - 2))) = g :=
      Fin.ext (natOfBits_bitsOfNat g.isLt)
    have hmap := coreChipV2Residuals_base_toModel (xHiOfBool b) (W g) (traceShiftIn W g)
    have hmem : Fp5Model.embedHom (Goldilocks.toZMod r) ∈ coreResRowsFn W b := by
      unfold coreResRowsFn
      rw [xHiOfFp5_bool_toModel, mleMacroRow_bool, mleShiftIn_bool, hbg, ← hmap]
      exact List.mem_map_of_mem hr
    exact gl_eq_zero_of_embed_eq_zero (hResM b _ hmem)
  · rw [hN]
    refine congrArg (fun f => Multilinear.mleEval f rHiLu) (funext fun bHi =>
      congrArg (fun f => Multilinear.mleEval f _) (funext fun bSlot => ?_))
    unfold coreLeafNumTable
    rw [mleMacroRow_bool, mleShiftIn_bool, mapMacroRow_ext5OfFp5_embed, mapShiftIn_ext5OfFp5_embed]
  · rw [hD]
    refine congrArg (fun f => Multilinear.mleEval f rHiLu) (funext fun bHi =>
      congrArg (fun f => Multilinear.mleEval f _) (funext fun bSlot => ?_))
    unfold coreLeafDenTable
    rw [mleMacroRow_bool, mleShiftIn_bool, mapMacroRow_ext5OfFp5_embed, mapShiftIn_ext5OfFp5_embed]

/-- **Concrete `WhirVerAir` Transparent Outer AIR Extraction Theorem:** -/
theorem whirVer_outer_air_extract_transparent {m : ℕ}
    (phaseTable : Array PhaseEntry)
    (W : Fin (2 ^ (m - 2)) → MacroRow Goldilocks)
    (alphaLu betaBus vNum vDen zeta lamNum lamDen : GoldilocksExt5)
    (rSlot : Array GoldilocksExt5) (hrSlot : rSlot.size = 4)
    (rHiLu tauHi zHi : Fin (m - 2) → Fp5Model)
    (wCur : MacroRow GoldilocksExt5) (wShift : ShiftIn GoldilocksExt5)
    (hwCur : mapMacroRow GoldilocksExt5.toModel wCur = mleMacroRow W zHi)
    (hwShift : mapShiftIn GoldilocksExt5.toModel wShift = mleShiftIn W zHi)
    (zHiArr : Array GoldilocksExt5) (hzHiSz : zHiArr.size = m - 2)
    (hzHiPt : Qrom.arrayToFinExt5 (m - 2) zHiArr = zHi)
    (luNumVal luDenVal : GoldilocksExt5)
    (hLeaves : evalWhirVer16LogupLeaves phaseTable alphaLu betaBus zHiArr rSlot wCur wShift = some (luNumVal, luDenVal))
    (trAir : Transcript Fp5Model[X] (fun _ => Fp5Model) (m - 2))
    (hchk : scChecks 5 (lamNum.toModel * vNum.toModel + lamDen.toModel * vDen.toModel) trAir)
    (hchals : scChals trAir = List.ofFn zHi)
    (hclm : scClaim (lamNum.toModel * vNum.toModel + lamDen.toModel * vDen.toModel) trAir =
      Multilinear.eqPoly tauHi zHi * (evalWhirVerBankedAirResidual zHiArr wCur wShift zeta).toModel +
      Multilinear.eqPoly rHiLu zHi * (lamNum.toModel * luNumVal.toModel + lamDen.toModel * luDenVal.toModel))
    (hgood : ¬ BadOuterAirTrans whirVerAirResidualCount
      (whirVerAirEvalFn W zeta) (whirVerLeafNumFn phaseTable W alphaLu betaBus rSlot)
      (whirVerLeafDenFn phaseTable W alphaLu betaBus rSlot) (whirVerResRowsFn W)
      vNum.toModel vDen.toModel rHiLu tauHi zeta.toModel lamNum.toModel lamDen.toModel trAir) :
    (∀ g : Fin (2 ^ (m - 2)),
      ∀ r ∈ whirVerAirResiduals inv2_32Base inv2Base inv256Base
        (xHiOfBool (bitsOfNat (m - 2) g.val)) (W g) (traceShiftIn W g), r = Goldilocks.zero) ∧
    vNum.toModel = Multilinear.mleEval
      (fun bHi => Multilinear.mleEval (whirVerLeafNumTable phaseTable alphaLu betaBus W bHi)
        (fun i : Fin 4 => (rSlot[i.val]!).toModel)) rHiLu ∧
    vDen.toModel = Multilinear.mleEval
      (fun bHi => Multilinear.mleEval (whirVerLeafDenTable phaseTable alphaLu betaBus W bHi)
        (fun i : Fin 4 => (rSlot[i.val]!).toModel)) rHiLu := by
  have hzArrEq : zHiArr = xHiOfFp5 zHi := by
    apply Array.ext
    · simp [hzHiSz, xHiOfFp5]
    · intro i hi1 _
      have hi' : i < m - 2 := by omega
      have h1 : (zHiArr[i]'hi1).toModel = zHi ⟨i, hi'⟩ := by
        rw [← hzHiPt]; unfold Qrom.arrayToFinExt5; simp [getElem!_pos zHiArr i hi1]
      apply toModel_injective
      simp [xHiOfFp5, h1, toModel_ext5OfFp5]
  have hwCurEq : wCur = mapMacroRow ext5OfFp5 (mleMacroRow W zHi) := by
    funext b c; apply toModel_injective
    have h := congrFun (congrFun hwCur b) c
    simp only [mapMacroRow, toModel_ext5OfFp5] at h ⊢; exact h
  have hwShiftEq : wShift = mapShiftIn ext5OfFp5 (mleShiftIn W zHi) := by
    have ha : ∀ j, wShift.aIn j = ext5OfFp5 ((mleShiftIn W zHi).aIn j) := fun j =>
      toModel_injective (by rw [toModel_ext5OfFp5]; exact congrFun (congrArg ShiftIn.aIn hwShift) j)
    have hc : ∀ j, wShift.cIn j = ext5OfFp5 ((mleShiftIn W zHi).cIn j) := fun j =>
      toModel_injective (by rw [toModel_ext5OfFp5]; exact congrFun (congrArg ShiftIn.cIn hwShift) j)
    have hb : ∀ j, wShift.bIn j = ext5OfFp5 ((mleShiftIn W zHi).bIn j) := fun j =>
      toModel_injective (by rw [toModel_ext5OfFp5]; exact congrFun (congrArg ShiftIn.bIn hwShift) j)
    have hd : ∀ j, wShift.dIn j = ext5OfFp5 ((mleShiftIn W zHi).dIn j) := fun j =>
      toModel_injective (by rw [toModel_ext5OfFp5]; exact congrFun (congrArg ShiftIn.dIn hwShift) j)
    have hg : ∀ r, wShift.sGPrev r = ext5OfFp5 ((mleShiftIn W zHi).sGPrev r) := fun r =>
      toModel_injective (by rw [toModel_ext5OfFp5]; exact congrFun (congrArg ShiftIn.sGPrev hwShift) r)
    have hbi : ∀ r, wShift.sBInitPrev r = ext5OfFp5 ((mleShiftIn W zHi).sBInitPrev r) := fun r =>
      toModel_injective (by rw [toModel_ext5OfFp5]; exact congrFun (congrArg ShiftIn.sBInitPrev hwShift) r)
    cases wShift; unfold mapShiftIn; simp only [ShiftIn.mk.injEq]
    exact ⟨funext ha, funext hc, funext hb, funext hd, funext hg, funext hbi⟩
  obtain ⟨nVal, dVal, hEval, hnM, hdM⟩ :=
    evalWhirVer16LogupLeaves_toModel phaseTable alphaLu betaBus zHiArr rSlot wCur wShift hrSlot
  have hpair := Option.some.inj (hLeaves.symm.trans hEval)
  rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
  have hAirPt : (evalWhirVerBankedAirResidual zHiArr wCur wShift zeta).toModel = whirVerAirEvalFn W zeta zHi := by
    rw [evalWhirVerBankedAirResidual_toModel, hzArrEq, hwCur, hwShift]; rfl
  have hLuNPt : luNumVal.toModel = whirVerLeafNumFn phaseTable W alphaLu betaBus rSlot zHi := by
    rw [hnM, hzArrEq, hwCurEq, hwShiftEq]; rfl
  have hLuDPt : luDenVal.toModel = whirVerLeafDenFn phaseTable W alphaLu betaBus rSlot zHi := by
    rw [hdM, hzArrEq, hwCurEq, hwShiftEq]; rfl
  have hclm' : scClaim (lamNum.toModel * vNum.toModel + lamDen.toModel * vDen.toModel) trAir =
      outerAirIntegrandTrans (whirVerAirEvalFn W zeta) (whirVerLeafNumFn phaseTable W alphaLu betaBus rSlot)
        (whirVerLeafDenFn phaseTable W alphaLu betaBus rSlot) tauHi rHiLu lamNum.toModel lamDen.toModel zHi := by
    unfold outerAirIntegrandTrans
    rw [hclm, hAirPt, hLuNPt, hLuDPt]
  obtain ⟨hResM, hN, hD⟩ := outer_air_extract_transparent
    (fun b => by unfold whirVerResRowsFn; exact whirVerAirResiduals_length _ _ _ _ _ _)
    (fun _ => by unfold whirVerAirEvalFn whirVerResRowsFn; rfl) hchk hchals hclm' hgood
  refine ⟨?_, ?_, ?_⟩
  · intro g r hr
    let b := bitsOfNat (m - 2) g.val
    have hbg : (⟨natOfBits b, natOfBits_lt b⟩ : Fin (2 ^ (m - 2))) = g :=
      Fin.ext (natOfBits_bitsOfNat g.isLt)
    have hmap := whirVerAirResiduals_base_toModel (xHiOfBool b) (W g) (traceShiftIn W g)
    have hmem : Fp5Model.embedHom (Goldilocks.toZMod r) ∈ whirVerResRowsFn W b := by
      unfold whirVerResRowsFn
      rw [xHiOfFp5_bool_toModel, mleMacroRow_bool, mleShiftIn_bool, hbg, ← hmap]
      exact List.mem_map_of_mem hr
    exact gl_eq_zero_of_embed_eq_zero (hResM b _ hmem)
  · rw [hN]
    refine congrArg (fun f => Multilinear.mleEval f rHiLu) (funext fun bHi =>
      congrArg (fun f => Multilinear.mleEval f _) (funext fun bSlot => ?_))
    unfold whirVerLeafNumTable
    rw [mleMacroRow_bool, mleShiftIn_bool, mapMacroRow_ext5OfFp5_embed, mapShiftIn_ext5OfFp5_embed]
  · rw [hD]
    refine congrArg (fun f => Multilinear.mleEval f rHiLu) (funext fun bHi =>
      congrArg (fun f => Multilinear.mleEval f _) (funext fun bSlot => ?_))
    unfold whirVerLeafDenTable
    rw [mleMacroRow_bool, mleShiftIn_bool, mapMacroRow_ext5OfFp5_embed, mapShiftIn_ext5OfFp5_embed]

/-- **Concrete `WhirVerAir` ZK Outer AIR Extraction Theorem:**
Extracts exact base-field residual vanishing on the unblinded lower half `W := lowerHalfTrace WExt`
AND exact `(1 - yFinal)`-scaled 16-leaf GKR boundary equations! -/
theorem whirVer_outer_air_extract_zk {m : ℕ} (hm : 5 ≤ m)
    (phaseTable : Array PhaseEntry)
    (WExt : Fin (2 ^ (m - 1)) → MacroRow Goldilocks)
    (g : Nat → Fp5Model) (layout : Hop4ZkMaskLayout) (records : Array GkrZkLayerRecord)
    (pubRat alphaLu betaBus yFinal vNum vDen zeta lamNum lamDen offsetAir : GoldilocksExt5)
    (rLu zAirExt : Array GoldilocksExt5) (maskEvalAir offsetSh : GoldilocksExt5)
    (zShExt : Array GoldilocksExt5) (maskEvalSh : GoldilocksExt5)
    (rSlot : Array GoldilocksExt5) (hrSlot : rSlot.size = 4)
    (rHiLu tauHi zHi : Fin (m - 2) → Fp5Model) (zM : Fp5Model)
    (wCur : MacroRow GoldilocksExt5) (wShift : ShiftIn GoldilocksExt5)
    (hlayoutM : layout.m = m)
    (hwCur : mapMacroRow GoldilocksExt5.toModel wCur = mleMacroRowZk (by omega) WExt zHi zM)
    (hwShift : mapShiftIn GoldilocksExt5.toModel wShift = mleShiftInZk (by omega) WExt zHi zM)
    (zHiArr : Array GoldilocksExt5) (hzHiSz : zHiArr.size = m - 2)
    (hzHiPt : Qrom.arrayToFinExt5 (m - 2) zHiArr = zHi)
    (hzAirSz : zAirExt.size = (m - 2) + 1)
    (hzAirPt : Qrom.arrayToFinExt5 ((m - 2) + 1) zAirExt = Fin.snoc zHi zM)
    (hdiscs0 : ∀ d ∈ hop4ZkMaskDiscrepancies g layout pubRat records rLu yFinal
      lamNum lamDen offsetAir zAirExt maskEvalAir offsetSh zShExt maskEvalSh, d = 0)
    (luNumVal luDenVal : GoldilocksExt5)
    (hLeaves : evalWhirVer16LogupLeaves phaseTable alphaLu betaBus zHiArr rSlot wCur wShift = some (luNumVal, luDenVal))
    (trAir : Transcript Fp5Model[X] (fun _ => Fp5Model) ((m - 2) + 1))
    (hchk : scChecks 5 (lamNum.toModel * vNum.toModel + lamDen.toModel * vDen.toModel + offsetAir.toModel) trAir)
    (hchals : scChals trAir = List.ofFn (Fin.snoc zHi zM))
    (hclm : scClaim (lamNum.toModel * vNum.toModel + lamDen.toModel * vDen.toModel + offsetAir.toModel) trAir =
      (1 - zM) * (Multilinear.eqPoly tauHi zHi * (evalWhirVerBankedAirResidual zHiArr wCur wShift zeta).toModel +
        (1 - yFinal.toModel) * Multilinear.eqPoly rHiLu zHi *
          (lamNum.toModel * luNumVal.toModel + lamDen.toModel * luDenVal.toModel)) +
      maskEvalAir.toModel)
    (hgood : ¬ BadOuterAirZk whirVerAirResidualCount
      (whirVerAirEvalZkFn (by omega) WExt zeta)
      (whirVerLeafNumZkFn (by omega) phaseTable WExt alphaLu betaBus rSlot)
      (whirVerLeafDenZkFn (by omega) phaseTable WExt alphaLu betaBus rSlot)
      (whirVerResRowsFn (lowerHalfTrace (by omega) WExt))
      g layout records.size pubRat rLu yFinal vNum vDen lamNum lamDen offsetAir rHiLu tauHi zeta.toModel trAir) :
    let W := lowerHalfTrace (by omega) WExt
    (∀ idx : Fin (2 ^ (m - 2)),
      ∀ r ∈ whirVerAirResiduals inv2_32Base inv2Base inv256Base
        (xHiOfBool (bitsOfNat (m - 2) idx.val)) (W idx) (traceShiftIn W idx), r = Goldilocks.zero) ∧
    vNum.toModel - yFinal.toModel * gkrSpillRNum g layout records.size pubRat rLu =
      (1 - yFinal.toModel) * Multilinear.mleEval
        (fun bHi => Multilinear.mleEval (whirVerLeafNumTable phaseTable alphaLu betaBus W bHi)
          (fun i : Fin 4 => (rSlot[i.val]!).toModel)) rHiLu ∧
    vDen.toModel - yFinal.toModel * gkrSpillRDen g layout records.size rLu =
      (1 - yFinal.toModel) * Multilinear.mleEval
        (fun bHi => Multilinear.mleEval (whirVerLeafDenTable phaseTable alphaLu betaBus W bHi)
          (fun i : Fin 4 => (rSlot[i.val]!).toModel)) rHiLu := by
  have hzArrEq : zHiArr = xHiOfFp5 zHi := by
    apply Array.ext
    · simp [hzHiSz, xHiOfFp5]
    · intro i hi1 _
      have hi' : i < m - 2 := by omega
      have h1 : (zHiArr[i]'hi1).toModel = zHi ⟨i, hi'⟩ := by
        rw [← hzHiPt]; unfold Qrom.arrayToFinExt5; simp [getElem!_pos zHiArr i hi1]
      apply toModel_injective; simp [xHiOfFp5, h1, toModel_ext5OfFp5]
  have hwCurEq : wCur = mapMacroRow ext5OfFp5 (mleMacroRowZk (by omega) WExt zHi zM) := by
    funext b c; apply toModel_injective
    have h := congrFun (congrFun hwCur b) c
    simp only [mapMacroRow, toModel_ext5OfFp5] at h ⊢; exact h
  have hwShiftEq : wShift = mapShiftIn ext5OfFp5 (mleShiftInZk (by omega) WExt zHi zM) := by
    have ha : ∀ j, wShift.aIn j = ext5OfFp5 ((mleShiftInZk (by omega) WExt zHi zM).aIn j) := fun j =>
      toModel_injective (by rw [toModel_ext5OfFp5]; exact congrFun (congrArg ShiftIn.aIn hwShift) j)
    have hc : ∀ j, wShift.cIn j = ext5OfFp5 ((mleShiftInZk (by omega) WExt zHi zM).cIn j) := fun j =>
      toModel_injective (by rw [toModel_ext5OfFp5]; exact congrFun (congrArg ShiftIn.cIn hwShift) j)
    have hb : ∀ j, wShift.bIn j = ext5OfFp5 ((mleShiftInZk (by omega) WExt zHi zM).bIn j) := fun j =>
      toModel_injective (by rw [toModel_ext5OfFp5]; exact congrFun (congrArg ShiftIn.bIn hwShift) j)
    have hd : ∀ j, wShift.dIn j = ext5OfFp5 ((mleShiftInZk (by omega) WExt zHi zM).dIn j) := fun j =>
      toModel_injective (by rw [toModel_ext5OfFp5]; exact congrFun (congrArg ShiftIn.dIn hwShift) j)
    have hg : ∀ r, wShift.sGPrev r = ext5OfFp5 ((mleShiftInZk (by omega) WExt zHi zM).sGPrev r) := fun r =>
      toModel_injective (by rw [toModel_ext5OfFp5]; exact congrFun (congrArg ShiftIn.sGPrev hwShift) r)
    have hbi : ∀ r, wShift.sBInitPrev r = ext5OfFp5 ((mleShiftInZk (by omega) WExt zHi zM).sBInitPrev r) := fun r =>
      toModel_injective (by rw [toModel_ext5OfFp5]; exact congrFun (congrArg ShiftIn.sBInitPrev hwShift) r)
    cases wShift; unfold mapShiftIn; simp only [ShiftIn.mk.injEq]
    exact ⟨funext ha, funext hc, funext hb, funext hd, funext hg, funext hbi⟩
  obtain ⟨nVal, dVal, hEval, hnM, hdM⟩ :=
    evalWhirVer16LogupLeaves_toModel phaseTable alphaLu betaBus zHiArr rSlot wCur wShift hrSlot
  have hpair := Option.some.inj (hLeaves.symm.trans hEval)
  rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
  let zExt : Fin ((m - 2) + 1) → Fp5Model := Fin.snoc zHi zM
  have hlo : (fun i : Fin (m - 2) => zExt i.castSucc) = zHi :=
    funext fun i => Fin.snoc_castSucc (α := fun _ => Fp5Model) zM zHi i
  have hlast : zExt (Fin.last (m - 2)) = zM :=
    Fin.snoc_last (α := fun _ => Fp5Model) zM zHi
  have hAirPt : (evalWhirVerBankedAirResidual zHiArr wCur wShift zeta).toModel =
      whirVerAirEvalZkFn (by omega) WExt zeta zExt := by
    unfold whirVerAirEvalZkFn
    rw [evalWhirVerBankedAirResidual_toModel, hzArrEq, hwCur, hwShift, hlo, hlast]
  have hLuNPt : luNumVal.toModel = whirVerLeafNumZkFn (by omega) phaseTable WExt alphaLu betaBus rSlot zExt := by
    unfold whirVerLeafNumZkFn
    rw [hnM, hzArrEq, hwCurEq, hwShiftEq, hlo, hlast]
  have hLuDPt : luDenVal.toModel = whirVerLeafDenZkFn (by omega) phaseTable WExt alphaLu betaBus rSlot zExt := by
    unfold whirVerLeafDenZkFn
    rw [hdM, hzArrEq, hwCurEq, hwShiftEq, hlo, hlast]
  have hclm' : scClaim (lamNum.toModel * vNum.toModel + lamDen.toModel * vDen.toModel + offsetAir.toModel) trAir =
      (1 - zM) * (Multilinear.eqPoly tauHi zHi * whirVerAirEvalZkFn (by omega) WExt zeta zExt +
        (1 - yFinal.toModel) * Multilinear.eqPoly rHiLu zHi *
          (lamNum.toModel * whirVerLeafNumZkFn (by omega) phaseTable WExt alphaLu betaBus rSlot zExt +
           lamDen.toModel * whirVerLeafDenZkFn (by omega) phaseTable WExt alphaLu betaBus rSlot zExt)) +
      maskEvalAir.toModel := by
    rw [hclm, hAirPt, hLuNPt, hLuDPt]
  have hairBool : ∀ b : Fin (m - 2) → Bool,
      whirVerAirEvalZkFn (by omega) WExt zeta (Fin.snoc (fun i => bitF (b i)) 0) =
      (residualsPoly (whirVerResRowsFn (lowerHalfTrace (by omega) WExt) b)).eval zeta.toModel := fun b => by
    unfold whirVerAirEvalZkFn whirVerResRowsFn
    have hloB : (fun i : Fin (m - 2) => (Fin.snoc (fun i => bitF (b i)) 0 : Fin ((m - 2) + 1) → Fp5Model) i.castSucc) =
        (fun i => bitF (b i)) := funext fun i => Fin.snoc_castSucc (α := fun _ => Fp5Model) 0 _ i
    have hlastB : (Fin.snoc (fun i => bitF (b i)) 0 : Fin ((m - 2) + 1) → Fp5Model) (Fin.last (m - 2)) = 0 :=
      Fin.snoc_last (α := fun _ => Fp5Model) 0 _
    rw [hloB, hlastB, mleMacroRowZk_zero, mleShiftInZk_zero]
  obtain ⟨hResM, hN, hD⟩ := outer_air_extract_zk
    (fun b => whirVerAirResiduals_length _ _ _ _ _ _) hairBool
    (by omega) hzAirSz hzAirPt hdiscs0 hchk hchals hclm' hgood
  set W := lowerHalfTrace (by omega) WExt
  refine ⟨?_, ?_, ?_⟩
  · intro idx r hr
    let b := bitsOfNat (m - 2) idx.val
    have hbg : (⟨natOfBits b, natOfBits_lt b⟩ : Fin (2 ^ (m - 2))) = idx :=
      Fin.ext (natOfBits_bitsOfNat idx.isLt)
    have hmap := whirVerAirResiduals_base_toModel (xHiOfBool b) (W idx) (traceShiftIn W idx)
    have hmem : Fp5Model.embedHom (Goldilocks.toZMod r) ∈ whirVerResRowsFn W b := by
      unfold whirVerResRowsFn
      rw [xHiOfFp5_bool_toModel, mleMacroRow_bool, mleShiftIn_bool, hbg, ← hmap]
      exact List.mem_map_of_mem hr
    exact gl_eq_zero_of_embed_eq_zero (hResM b _ hmem)
  · rw [hN]
    refine congrArg (fun v => (1 - yFinal.toModel) * v)
      (congrArg (fun f => Multilinear.mleEval f rHiLu) (funext fun bHi =>
        congrArg (fun f => Multilinear.mleEval f _) (funext fun bSlot => ?_)))
    unfold whirVerLeafNumTable
    have hloB : (fun i : Fin (m - 2) => (Fin.snoc (fun i => bitF (bHi i)) 0 : Fin ((m - 2) + 1) → Fp5Model) i.castSucc) =
        (fun i => bitF (bHi i)) := funext fun i => Fin.snoc_castSucc (α := fun _ => Fp5Model) 0 _ i
    have hlastB : (Fin.snoc (fun i => bitF (bHi i)) 0 : Fin ((m - 2) + 1) → Fp5Model) (Fin.last (m - 2)) = 0 :=
      Fin.snoc_last (α := fun _ => Fp5Model) 0 _
    rw [hloB, hlastB, mleMacroRowZk_zero, mleShiftInZk_zero,
        mleMacroRow_bool, mleShiftIn_bool, mapMacroRow_ext5OfFp5_embed, mapShiftIn_ext5OfFp5_embed]
  · rw [hD]
    refine congrArg (fun v => (1 - yFinal.toModel) * v)
      (congrArg (fun f => Multilinear.mleEval f rHiLu) (funext fun bHi =>
        congrArg (fun f => Multilinear.mleEval f _) (funext fun bSlot => ?_)))
    unfold whirVerLeafDenTable
    have hloB : (fun i : Fin (m - 2) => (Fin.snoc (fun i => bitF (bHi i)) 0 : Fin ((m - 2) + 1) → Fp5Model) i.castSucc) =
        (fun i => bitF (bHi i)) := funext fun i => Fin.snoc_castSucc (α := fun _ => Fp5Model) 0 _ i
    have hlastB : (Fin.snoc (fun i => bitF (bHi i)) 0 : Fin ((m - 2) + 1) → Fp5Model) (Fin.last (m - 2)) = 0 :=
      Fin.snoc_last (α := fun _ => Fp5Model) 0 _
    rw [hloB, hlastB, mleMacroRowZk_zero, mleShiftInZk_zero,
        mleMacroRow_bool, mleShiftIn_bool, mapMacroRow_ext5OfFp5_embed, mapShiftIn_ext5OfFp5_embed]

/-! ## 4. Unconditional `Hop4ZkBatchSlotBounds` Proof & Executable Verifier Unpacking -/

/-- Monotonicity and exact offset bounds for `Hop4ZkMaskLayout.build m` (`m ≥ 5`). -/
theorem hop4ZkMaskLayout_build_slotBounds {m : ℕ} (hm : 5 ≤ m)
    {records : Array GkrZkLayerRecord} {zAirExt zShExt : Array GoldilocksExt5}
    (hrecSz : records.size = (Hop4ZkMaskLayout.build m).layers.size)
    (hrecSpec : ∀ k < records.size,
      records[k]!.spec = (Hop4ZkMaskLayout.build m).layers[k]! ∧
      records[k]!.uL.size = records[k]!.spec.bitDepth)
    (hzAir : zAirExt.size = m - 1) (hzSh : zShExt.size = m + 1) :
    Hop4ZkBatchSlotBounds (Hop4ZkMaskLayout.build m) records zAirExt zShExt := by
  let layout := Hop4ZkMaskLayout.build m
  -- Prove foldl invariants for `childOffs` and `polyOffs`
  have hchildInv : ∀ (ls : List GkrLayerSpec) (off0 : ℕ) (arr0 : Array Nat),
      (∀ i < arr0.size, arr0[i]! ≤ off0) →
      let res := ls.foldl (fun (st : ℕ × Array Nat) spec =>
        (st.1 + 2 * (2 ^ spec.arity), st.2.push st.1)) (off0, arr0)
      off0 ≤ res.1 ∧
      res.2.size = arr0.size + ls.length ∧
      (∀ i < arr0.size, res.2[i]! = arr0[i]!) ∧
      (∀ k (hk : k < ls.length),
        res.2[arr0.size + k]! + 2 * (2 ^ (ls[k]'hk).arity) ≤ res.1) := by
    intro ls
    induction ls with
    | nil =>
      intro off0 arr0 _
      exact ⟨le_rfl, by simp, fun _ _ => rfl, fun _ hk => by simp at hk⟩
    | cons spec rest ih =>
      intro off0 arr0 hle
      have hle' : ∀ i < (arr0.push off0).size, (arr0.push off0)[i]! ≤ off0 + 2 * (2 ^ spec.arity) := by
        intro i hi
        by_cases hlt : i < arr0.size
        · rw [getElem!_pos (arr0.push off0) i hi, Array.getElem_push_lt hlt, ← getElem!_pos arr0 i hlt]
          have := hle i hlt; omega
        · have hieq : i = arr0.size := by simp at hi; omega
          subst hieq
          have hp := Array.getElem_push_eq (xs := arr0) (x := off0)
          rw [getElem!_pos (arr0.push off0) arr0.size hi, hp]; omega
      obtain ⟨hoff, hsz, hpre, hpost⟩ := ih (off0 + 2 * (2 ^ spec.arity)) (arr0.push off0) hle'
      simp only [List.foldl_cons, Array.size_push, List.length_cons] at hoff hsz hpre hpost ⊢
      refine ⟨by omega, by omega, ?_, ?_⟩
      · intro i hi
        rw [hpre i (by omega), getElem!_pos (arr0.push off0) i (by simp; omega),
            Array.getElem_push_lt hi, ← getElem!_pos arr0 i hi]
      · intro k hk
        cases k with
        | zero =>
          simp only [Nat.add_zero, List.getElem_cons_zero]
          rw [hpre arr0.size (by omega), getElem!_pos (arr0.push off0) arr0.size (by simp),
              Array.getElem_push_eq]
          exact hoff
        | succ k' =>
          have h1 := hpost k' (by omega)
          simp only [List.getElem_cons_succ]
          rwa [show arr0.size + 1 + k' = arr0.size + (k' + 1) by omega] at h1
  have hpolyInv : ∀ (ls : List GkrLayerSpec) (off0 : ℕ) (arr0 : Array Nat),
      let res := ls.foldl (fun (st : ℕ × Array Nat) spec =>
        (st.1 + 1 + spec.deg * (spec.bitDepth + 1), st.2.push st.1)) (off0, arr0)
      off0 ≤ res.1 ∧
      res.2.size = arr0.size + ls.length ∧
      (∀ i < arr0.size, res.2[i]! = arr0[i]!) ∧
      (∀ k (hk : k < ls.length),
        res.2[arr0.size + k]! + (ls[k]'hk).deg * ((ls[k]'hk).bitDepth + 1) < res.1) := by
    intro ls
    induction ls with
    | nil =>
      intro off0 arr0
      exact ⟨le_rfl, by simp, fun _ _ => rfl, fun _ hk => by simp at hk⟩
    | cons spec rest ih =>
      intro off0 arr0
      obtain ⟨hoff, hsz, hpre, hpost⟩ :=
        ih (off0 + 1 + spec.deg * (spec.bitDepth + 1)) (arr0.push off0)
      simp only [List.foldl_cons, Array.size_push, List.length_cons] at hoff hsz hpre hpost ⊢
      refine ⟨by omega, by omega, ?_, ?_⟩
      · intro i hi
        rw [hpre i (by omega), getElem!_pos (arr0.push off0) i (by simp; omega),
            Array.getElem_push_lt hi, ← getElem!_pos arr0 i hi]
      · intro k hk
        cases k with
        | zero =>
          simp only [Nat.add_zero, List.getElem_cons_zero]
          rw [hpre arr0.size (by omega), getElem!_pos (arr0.push off0) arr0.size (by simp),
              Array.getElem_push_eq]
          omega
        | succ k' =>
          have h1 := hpost k' (by omega)
          simp only [List.getElem_cons_succ]
          rwa [show arr0.size + 1 + k' = arr0.size + (k' + 1) by omega] at h1
  have hcSpec := hchildInv (gkrLayerSchedule (m + 2)).toList 1 #[] (fun _ h => by simp at h)
  set childSt := (gkrLayerSchedule (m + 2)).toList.foldl
    (fun (st : ℕ × Array Nat) spec => (st.1 + 2 * (2 ^ spec.arity), st.2.push st.1)) (1, #[])
  have hpSpec := hpolyInv (gkrLayerSchedule (m + 2)).toList childSt.1 #[]
  set polySt := (gkrLayerSchedule (m + 2)).toList.foldl
    (fun (st : ℕ × Array Nat) spec => (st.1 + 1 + spec.deg * (spec.bitDepth + 1), st.2.push st.1))
    (childSt.1, #[])
  have h1leC : 1 ≤ childSt.1 := hcSpec.1
  have hCleP : childSt.1 ≤ polySt.1 := hpSpec.1
  have hArityBd : ∀ (k : ℕ) (hk : k < (gkrLayerSchedule (m + 2)).size),
      ((gkrLayerSchedule (m + 2))[k]'hk).arity = 1 ∨
      ((gkrLayerSchedule (m + 2))[k]'hk).arity = 2 := by
    have h4ary : ∀ (n l : ℕ) (acc : Array GkrLayerSpec),
        (∀ i (hi : i < acc.size), acc[i].arity = 1 ∨ acc[i].arity = 2) →
        ∀ i (hi : i < (gkrLayerSchedule4Ary n l acc).size),
          (gkrLayerSchedule4Ary n l acc)[i].arity = 1 ∨ (gkrLayerSchedule4Ary n l acc)[i].arity = 2 := by
      intro n
      induction n with
      | zero => intro _ _ hacc; exact hacc
      | succ n ih =>
        intro l acc hacc
        refine ih (l + 2) (acc.push _) fun i hi => ?_
        by_cases hlt : i < acc.size
        · rw [Array.getElem_push_lt hlt]; exact hacc i hlt
        · have heq : i = acc.size := by simp at hi; omega
          subst heq; rw [Array.getElem_push_eq]; exact Or.inr rfl
    intro k hk
    unfold gkrLayerSchedule at hk ⊢
    split_ifs at hk ⊢
    · exact h4ary _ 1 _ (fun i hi => by
        have hi0 : i = 0 := by simp at hi; omega
        subst hi0; exact Or.inl rfl) k hk
    · exact h4ary _ 0 _ (fun _ hi => by simp at hi) k hk
  -- Unfold `layout` fields into `childSt` and `polySt`
  have hlayM : layout.m = m := rfl
  have hlayLayers : layout.layers = gkrLayerSchedule (m + 2) := rfl
  have hlayChild : layout.childRandOff = childSt.2 := by
    dsimp only [layout, Hop4ZkMaskLayout.build, childSt]; rw [← Array.foldl_toList]
  have hlayPoly : layout.gkrPolyOff = polySt.2 := by
    dsimp only [layout, Hop4ZkMaskLayout.build, polySt, childSt]; simp only [← Array.foldl_toList]
  have hlayAir : layout.airPolyOff = polySt.1 := by
    dsimp only [layout, Hop4ZkMaskLayout.build, polySt, childSt]; simp only [← Array.foldl_toList]
  have hlaySh : layout.shPolyOff = polySt.1 + 1 + 5 * (m - 1) := by
    dsimp only [layout, Hop4ZkMaskLayout.build, polySt, childSt]
    simp only [← Array.foldl_toList, show m ≥ 1 by omega, ↓reduceIte]
  have hlayTot : layout.totalSlots = polySt.1 + 1 + 5 * (m - 1) + 1 + 2 * (m + 1) := by
    dsimp only [layout, Hop4ZkMaskLayout.build, polySt, childSt]
    simp only [← Array.foldl_toList, show m ≥ 1 by omega, ↓reduceIte]
  have hchildBound : ∀ k (hk : k < layout.layers.size),
      layout.childRandOff[k]! + (if layout.layers[k]!.arity = 1 then 4 else 8) ≤ layout.totalSlots := by
    intro k hk
    have hk' : k < (gkrLayerSchedule (m + 2)).toList.length := by simpa [hlayLayers] using hk
    have h1 := hcSpec.2.2.2 k hk'
    simp only [Array.size_empty, Nat.zero_add] at h1
    have hget : layout.layers[k]! = (gkrLayerSchedule (m + 2)).toList[k]'hk' := by
      rw [hlayLayers, getElem!_pos (gkrLayerSchedule (m + 2)) k (by simpa [hlayLayers] using hk)]; rfl
    rw [hlayChild, hlayTot, hget]
    rcases hArityBd k (by simpa [hlayLayers] using hk) with ha1 | ha2
    · have ha1' : ((gkrLayerSchedule (m + 2)).toList[k]'hk').arity = 1 := ha1
      rw [ha1'] at h1 ⊢; norm_num at h1 ⊢; omega
    · have ha2' : ((gkrLayerSchedule (m + 2)).toList[k]'hk').arity = 2 := ha2
      rw [ha2'] at h1 ⊢; norm_num at h1 ⊢; omega
  refine ⟨by rw [hlayTot]; omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk
    obtain ⟨hspec, huSz⟩ := hrecSpec k hk
    have hkL : k < (gkrLayerSchedule (m + 2)).toList.length := by
      rw [hrecSz, hlayLayers] at hk; simpa using hk
    have hp := hpSpec.2.2.2 k hkL
    simp only [Array.size_empty, Nat.zero_add] at hp
    have hget : (Hop4ZkMaskLayout.build m).layers[k]! = (gkrLayerSchedule (m + 2)).toList[k]'hkL := by
      rw [getElem!_pos (Hop4ZkMaskLayout.build m).layers k (by rw [hlayLayers]; exact hkL)]; rfl
    have hspec' : records[k]!.spec = (gkrLayerSchedule (m + 2)).toList[k]'hkL := hspec.trans hget
    refine ⟨?_, ?_, ?_⟩
    · rw [hlayPoly, hlayTot, hspec']; omega
    · rw [hlayPoly, hlayTot, huSz, hspec']; omega
    · intro hkpos
      exact hchildBound (k - 1) (by rw [← hrecSz]; omega)
  · by_cases hr0 : records.size = 0
    · simp only [hr0, ↓reduceIte]; rw [hlayTot]; omega
    · simp only [hr0, ↓reduceIte]
      exact hchildBound (records.size - 1) (by rw [← hrecSz]; omega)
  · rw [hlayAir, hlayM, hlayTot]; omega
  · rw [hlayAir, hzAir, hlayTot]; omega
  · rw [hlaySh, hlayM, hlayTot]; omega
  · rw [hlaySh, hzSh, hlayTot]; omega

/-! ### Executable Unpacking of `verifyAirSectionTransparentWithSpec` & `verifyAirSectionZkWithSpec` -/

/-- Complete unpacked witness from an accepting transparent `air_section` (`F9 04`). -/
structure AirSectionTransWitness (H : WhirHashOracle)
    (evalAir : Array GoldilocksExt5 → MacroRow GoldilocksExt5 → ShiftIn GoldilocksExt5 →
      GoldilocksExt5 → GoldilocksExt5)
    (evalLeaves : GoldilocksExt5 → GoldilocksExt5 → Array GoldilocksExt5 → Array GoldilocksExt5 →
      MacroRow GoldilocksExt5 → ShiftIn GoldilocksExt5 → Option (GoldilocksExt5 × GoldilocksExt5))
    (p : WhirParams) (pubIoBytes : ByteArray) (signedPubEntries : Array SignedPubEntry)
    (outer : OuterAirTransparentResult) where
  hmode     : p.mode = .transparent
  hcols     : p.numCols = 20
  hm        : 5 ≤ p.logNumRows
  cur1      : TwoCursor
  ch1       : V7Challenger
  ch2       : V7Challenger
  ch3       : V7Challenger
  alphaLu   : GoldilocksExt5
  betaBus   : GoldilocksExt5
  hch2      : sampleChallengeExt5With H ch1 = some (ch2, alphaLu)
  hch3      : sampleChallengeExt5With H ch2 = some (ch3, betaBus)
  pubRat    : GoldilocksExt5
  hpubRat   : computeSignedPubRat alphaLu betaBus signedPubEntries = some pubRat
  cur2      : TwoCursor
  ch4       : V7Challenger
  rLu       : Array GoldilocksExt5
  vNum      : GoldilocksExt5
  vDen      : GoldilocksExt5
  hgkr      : verifyGkrLogupTransparentWith H (p.logNumRows + 2) pubRat cur1 ch3 =
              some (cur2, ch4, rLu, vNum, vDen)
  hrLuSz    : rLu.size = p.logNumRows + 2
  tauHi     : Array GoldilocksExt5
  htauSz    : tauHi.size = p.logNumRows - 2
  zeta      : GoldilocksExt5
  lamNum    : GoldilocksExt5
  lamDen    : GoldilocksExt5
  zHi       : Array GoldilocksExt5
  hzHiSz    : zHi.size = p.logNumRows - 2
  trAir     : Transcript Fp5Model[X] (fun _ => Fp5Model) (p.logNumRows - 2)
  hAirChk   : scChecks 5 (lamNum.toModel * vNum.toModel + lamDen.toModel * vDen.toModel) trAir
  hAirChals : scChals trAir = List.ofFn (Qrom.arrayToFinExt5 (p.logNumRows - 2) zHi)
  wCur      : MacroRow GoldilocksExt5
  wShift    : ShiftIn GoldilocksExt5
  luNum     : GoldilocksExt5
  luDen     : GoldilocksExt5
  hLeaves   : evalLeaves alphaLu betaBus zHi (rLu.extract 0 4) wCur wShift = some (luNum, luDen)
  hAirClm   : scClaim (lamNum.toModel * vNum.toModel + lamDen.toModel * vDen.toModel) trAir =
    Multilinear.eqPoly (Qrom.arrayToFinExt5 (p.logNumRows - 2) tauHi)
      (Qrom.arrayToFinExt5 (p.logNumRows - 2) zHi) * (evalAir zHi wCur wShift zeta).toModel +
    Multilinear.eqPoly (Qrom.arrayToFinExt5 (p.logNumRows - 2) (rLu.extract 4 rLu.size))
      (Qrom.arrayToFinExt5 (p.logNumRows - 2) zHi) *
      (lamNum.toModel * luNum.toModel + lamDen.toModel * luDen.toModel)
  z0        : GoldilocksExt5
  z1        : GoldilocksExt5
  muA       : GoldilocksExt5
  muB       : GoldilocksExt5
  muC       : GoldilocksExt5
  muD       : GoldilocksExt5
  gammaSh   : GoldilocksExt5
  trSh      : Transcript Fp5Model[X] (fun _ => Fp5Model) p.logNumRows
  hzWhirSz  : outer.zWhir.size = p.logNumRows
  htargSz   : outer.targets.size = 20
  hShChk    : scChecks 2 (shiftBatchInitialClaimM (macroRowToModel wCur) (shiftInToModel wShift)
    z0.toModel z1.toModel muA.toModel muB.toModel muC.toModel muD.toModel gammaSh.toModel) trSh
  hShChals  : scChals trSh = List.ofFn (Qrom.arrayToFinExt5 p.logNumRows outer.zWhir)
  hShClm    : scClaim (shiftBatchInitialClaimM (macroRowToModel wCur) (shiftInToModel wShift)
    z0.toModel z1.toModel muA.toModel muB.toModel muC.toModel muD.toModel gammaSh.toModel) trSh =
    let (wA, wB, wS, wC) := shiftBatchWeightsM hm z0.toModel z1.toModel muA.toModel muB.toModel
      muC.toModel muD.toModel (Qrom.arrayToFinExt5 (p.logNumRows - 2) zHi)
      (Qrom.arrayToFinExt5 p.logNumRows outer.zWhir)
    shiftBatchTargetM wA wB wS wC gammaSh.toModel (Qrom.arrayToFinExt5 20 outer.targets)

private theorem pushLoop_size {σ α : Type*} (f : σ → Option (σ × α)) (n : ℕ)
    {s0 sEnd : σ} {arr0 arrEnd : Array α}
    (hloop :
      forIn (m := Option) [0:n] (s0, arr0)
        (fun _ st => do
          let (s', v) ← f st.1
          pure (ForInStep.yield (s', st.2.push v))) =
      some (sEnd, arrEnd)) :
    arrEnd.size = arr0.size + n := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range'] at hloop
  have hr : List.range' [0:n].start [0:n].size [0:n].step = List.range n := by
    simp only [Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one, List.range_eq_range']
  rw [hr] at hloop
  have hgo : ∀ (l : List ℕ) (t0 t1 : σ) (a0 a1 : Array α),
      forIn (m := Option) l (t0, a0)
        (fun _ st => do let (t', v) ← f st.1; pure (ForInStep.yield (t', st.2.push v))) =
      some (t1, a1) → a1.size = a0.size + l.length := by
    intro l
    induction l with
    | nil =>
      intro t0 t1 a0 a1 h
      simp only [List.forIn_nil, pure, Option.some.injEq, Prod.mk.injEq] at h
      rw [h.2]; simp
    | cons _ rest ih =>
      intro t0 t1 a0 a1 h
      rw [List.forIn_cons] at h
      rcases Option.bind_eq_some_iff.mp h with ⟨step, hstep, hrest⟩
      rcases Option.bind_eq_some_iff.mp hstep with ⟨⟨t', v⟩, _, hsome⟩
      injection hsome with hs; subst hs
      have hih := ih t' t1 (a0.push v) a1 hrest
      simp only [Array.size_push, List.length_cons] at hih ⊢
      omega
  have hres := hgo (List.range n) s0 sEnd arr0 arrEnd hloop
  rwa [List.length_range] at hres

private theorem readExt5Loop_size (n : ℕ) {cur0 curEnd : TwoCursor} {arr0 arrEnd : Array GoldilocksExt5}
    (hloop :
      forIn (m := Option) [0:n] (cur0, arr0)
        (fun _ st => do
          let (c', v) ← st.1.readFrontExt5
          pure (ForInStep.yield (c', st.2.push v))) =
      some (curEnd, arrEnd)) :
    arrEnd.size = arr0.size + n :=
  pushLoop_size TwoCursor.readFrontExt5 n hloop

private theorem sampleExt5Loop_size (H : WhirHashOracle) (n : ℕ)
    {ch0 chEnd : V7Challenger} {arr0 arrEnd : Array GoldilocksExt5}
    (hloop :
      forIn (m := Option) [0:n] (ch0, arr0)
        (fun _ st => do
          let (t', v) ← sampleChallengeExt5With H st.1
          pure (ForInStep.yield (t', st.2.push v))) =
      some (chEnd, arrEnd)) :
    arrEnd.size = arr0.size + n :=
  pushLoop_size (sampleChallengeExt5With H) n hloop

private theorem eqEval_refines_arrayToFin {n : ℕ} {a b : Array GoldilocksExt5} {v : GoldilocksExt5}
    (heq : eqEval a b = some v) (ha : a.size = n) (hb : b.size = n) :
    v.toModel = Multilinear.eqPoly (Qrom.arrayToFinExt5 n a) (Qrom.arrayToFinExt5 n b) := by
  obtain ⟨_, hv⟩ := eqEval_refines heq
  subst ha
  rw [hv]
  congr 1
  · funext i; unfold Qrom.arrayToFinExt5; rw [getElem!_pos a i.val i.isLt]
  · funext i; unfold Qrom.arrayToFinExt5; rw [getElem!_pos b i.val (by omega)]

private theorem list_ofFn_snoc {n : ℕ} {α : Type*} (f : Fin n → α) (x : α) :
    List.ofFn f ++ [x] = List.ofFn (Fin.snoc f x) := by
  rw [List.ofFn_succ', List.concat_eq_append, Fin.snoc_last]
  simp only [Fin.snoc_castSucc]

private theorem forIn_option_map_state {α β γ : Type*} (l : List α)
    (e : β → γ) (f : α → β → Option β) (g : α → γ → Option γ)
    (hfg : ∀ a b, (f a b).map e = g a (e b))
    {b0 b1 : β}
    (h : forIn (m := Option) l b0 (fun a b => do let b' ← f a b; pure (ForInStep.yield b')) = some b1) :
    forIn (m := Option) l (e b0) (fun a c => do let c' ← g a c; pure (ForInStep.yield c')) = some (e b1) := by
  induction l generalizing b0 with
  | nil =>
    simp only [List.forIn_nil, pure, Option.some.injEq] at h ⊢
    exact congrArg e h
  | cons a rest ih =>
    rw [List.forIn_cons] at h ⊢
    rcases Option.bind_eq_some_iff.mp h with ⟨step, hstep, hrest⟩
    rcases Option.bind_eq_some_iff.mp hstep with ⟨b', hfb, hsome⟩
    injection hsome with hs; subst hs
    have hgb : g a (e b0) = some (e b') := by rw [← hfg a b0, hfb]; rfl
    simp only [bind, Option.bind, hgb, pure]
    exact ih hrest

private theorem sumcheckLoop_refines_tccz {H : WhirHashOracle} {deg : ℕ}
    (n : ℕ) {t0 tEnd : V7Challenger} {cl0 clEnd : GoldilocksExt5}
    {c0 cEnd : TwoCursor} {z0 zEnd : Array GoldilocksExt5}
    (hloop :
      forIn (m := Option) [0:n] (t0, cl0, c0, z0)
        (fun _ st => do
          let (c', t', α, nextClaim) ← recvSumcheckPolyWith H deg st.2.1 st.2.2.1 st.1
          pure (ForInStep.yield (t', nextClaim, c', st.2.2.2.push α))) =
      some (tEnd, clEnd, cEnd, zEnd)) :
    zEnd.size = z0.size + n ∧
    ∃ tr : Transcript Fp5Model[X] (fun _ => Fp5Model) n,
      scChecks deg cl0.toModel tr ∧
      scClaim cl0.toModel tr = clEnd.toModel ∧
      scChals tr = ((zEnd.extract z0.size zEnd.size).map GoldilocksExt5.toModel).toList := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range'] at hloop
  let e : (V7Challenger × GoldilocksExt5 × TwoCursor × Array GoldilocksExt5) →
      (TwoCursor × V7Challenger × GoldilocksExt5 × Array GoldilocksExt5) :=
    fun s => (s.2.2.1, s.1, s.2.1, s.2.2.2)
  have hconv := forIn_option_map_state (List.range' [0:n].start [0:n].size [0:n].step) e
    (fun _ st => do
      let (c', t', α, nextClaim) ← recvSumcheckPolyWith H deg st.2.1 st.2.2.1 st.1
      some (t', nextClaim, c', st.2.2.2.push α))
    (fun _ st => do
      let (c', t', α, nextClaim) ← recvSumcheckPolyWith H deg st.2.2.1 st.1 st.2.1
      some (c', t', nextClaim, st.2.2.2.push α))
    (fun _ ⟨t, cl, c, z⟩ => by
      dsimp only [e]
      cases recvSumcheckPolyWith H deg cl c t <;> rfl)
    (by
      have hf : (fun (_ : ℕ) (st : V7Challenger × GoldilocksExt5 × TwoCursor × Array GoldilocksExt5) => do
          let (c', t', α, nextClaim) ← recvSumcheckPolyWith H deg st.2.1 st.2.2.1 st.1
          pure (ForInStep.yield (t', nextClaim, c', st.2.2.2.push α))) =
        (fun _ st => do
          let b' ← (do let (c', t', α, nextClaim) ← recvSumcheckPolyWith H deg st.2.1 st.2.2.1 st.1
                       some (t', nextClaim, c', st.2.2.2.push α))
          pure (ForInStep.yield b')) := by
        funext _ st; cases recvSumcheckPolyWith H deg st.2.1 st.2.2.1 st.1 <;> rfl
      rw [← hf]; exact hloop)
  have hloop' :
      forIn (m := Option) [0:n] (c0, t0, cl0, z0)
        (fun _ st => do
          let (c', t', α, nextClaim) ← recvSumcheckPolyWith H deg st.2.2.1 st.1 st.2.1
          pure (ForInStep.yield (c', t', nextClaim, st.2.2.2.push α))) =
      some (cEnd, tEnd, clEnd, zEnd) := by
    rw [Std.Legacy.Range.forIn_eq_forIn_range']
    have hg : (fun (_ : ℕ) (st : TwoCursor × V7Challenger × GoldilocksExt5 × Array GoldilocksExt5) => do
        let (c', t', α, nextClaim) ← recvSumcheckPolyWith H deg st.2.2.1 st.1 st.2.1
        pure (ForInStep.yield (c', t', nextClaim, st.2.2.2.push α))) =
      (fun _ st => do
        let c' ← (do let (c', t', α, nextClaim) ← recvSumcheckPolyWith H deg st.2.2.1 st.1 st.2.1
                     some (c', t', nextClaim, st.2.2.2.push α))
        pure (ForInStep.yield c')) := by
      funext _ st; cases recvSumcheckPolyWith H deg st.2.2.1 st.1 st.2.1 <;> rfl
    rw [hg]; exact hconv
  exact sumcheckLoop_refines n hloop'

private theorem sumcheckLoop_refines_tczc {H : WhirHashOracle} {deg : ℕ}
    (n : ℕ) {t0 tEnd : V7Challenger} {c0 cEnd : TwoCursor}
    {cl0 clEnd : GoldilocksExt5} {z0 zEnd : Array GoldilocksExt5}
    (hloop :
      forIn (m := Option) [0:n] (t0, c0, cl0, z0)
        (fun _ st => do
          let (c', t', α, nextClaim) ← recvSumcheckPolyWith H deg st.2.2.1 st.2.1 st.1
          pure (ForInStep.yield (t', c', nextClaim, st.2.2.2.push α))) =
      some (tEnd, cEnd, clEnd, zEnd)) :
    zEnd.size = z0.size + n ∧
    ∃ tr : Transcript Fp5Model[X] (fun _ => Fp5Model) n,
      scChecks deg cl0.toModel tr ∧
      scClaim cl0.toModel tr = clEnd.toModel ∧
      scChals tr = ((zEnd.extract z0.size zEnd.size).map GoldilocksExt5.toModel).toList := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range'] at hloop
  let e : (V7Challenger × TwoCursor × GoldilocksExt5 × Array GoldilocksExt5) →
      (TwoCursor × V7Challenger × GoldilocksExt5 × Array GoldilocksExt5) :=
    fun s => (s.2.1, s.1, s.2.2.1, s.2.2.2)
  have hconv := forIn_option_map_state (List.range' [0:n].start [0:n].size [0:n].step) e
    (fun _ st => do
      let (c', t', α, nextClaim) ← recvSumcheckPolyWith H deg st.2.2.1 st.2.1 st.1
      some (t', c', nextClaim, st.2.2.2.push α))
    (fun _ st => do
      let (c', t', α, nextClaim) ← recvSumcheckPolyWith H deg st.2.2.1 st.1 st.2.1
      some (c', t', nextClaim, st.2.2.2.push α))
    (fun _ ⟨t, c, cl, z⟩ => by
      dsimp only [e]
      cases recvSumcheckPolyWith H deg cl c t <;> rfl)
    (by
      have hf : (fun (_ : ℕ) (st : V7Challenger × TwoCursor × GoldilocksExt5 × Array GoldilocksExt5) => do
          let (c', t', α, nextClaim) ← recvSumcheckPolyWith H deg st.2.2.1 st.2.1 st.1
          pure (ForInStep.yield (t', c', nextClaim, st.2.2.2.push α))) =
        (fun _ st => do
          let b' ← (do let (c', t', α, nextClaim) ← recvSumcheckPolyWith H deg st.2.2.1 st.2.1 st.1
                       some (t', c', nextClaim, st.2.2.2.push α))
          pure (ForInStep.yield b')) := by
        funext _ st; cases recvSumcheckPolyWith H deg st.2.2.1 st.2.1 st.1 <;> rfl
      rw [← hf]; exact hloop)
  have hloop' :
      forIn (m := Option) [0:n] (c0, t0, cl0, z0)
        (fun _ st => do
          let (c', t', α, nextClaim) ← recvSumcheckPolyWith H deg st.2.2.1 st.1 st.2.1
          pure (ForInStep.yield (c', t', nextClaim, st.2.2.2.push α))) =
      some (cEnd, tEnd, clEnd, zEnd) := by
    rw [Std.Legacy.Range.forIn_eq_forIn_range']
    have hg : (fun (_ : ℕ) (st : TwoCursor × V7Challenger × GoldilocksExt5 × Array GoldilocksExt5) => do
        let (c', t', α, nextClaim) ← recvSumcheckPolyWith H deg st.2.2.1 st.1 st.2.1
        pure (ForInStep.yield (c', t', nextClaim, st.2.2.2.push α))) =
      (fun _ st => do
        let c' ← (do let (c', t', α, nextClaim) ← recvSumcheckPolyWith H deg st.2.2.1 st.1 st.2.1
                     some (c', t', nextClaim, st.2.2.2.push α))
        pure (ForInStep.yield c')) := by
      funext _ st; cases recvSumcheckPolyWith H deg st.2.2.1 st.1 st.2.1 <;> rfl
    rw [hg]; exact hconv
  exact sumcheckLoop_refines n hloop'

private theorem size_mkEmpty_zero {α : Type*} (n : ℕ) : (Array.mkEmpty (α := α) n).size = 0 := rfl

private theorem array_map_toList_eq_ofFn {n : ℕ} (arr : Array GoldilocksExt5) (hsz : arr.size = n) :
    ((arr.extract 0 arr.size).map GoldilocksExt5.toModel).toList =
    List.ofFn (Qrom.arrayToFinExt5 n arr) := by
  have hex : arr.extract 0 arr.size = arr := Array.extract_eq_self_iff.mpr (Or.inr ⟨rfl, le_rfl⟩)
  rw [hex]
  refine List.ext_getElem (by simp [hsz]) fun i hi1 _ => ?_
  simp only [Array.toList_map, List.getElem_map, List.getElem_ofFn, Qrom.arrayToFinExt5]
  have hlt : i < arr.size := by simp only [Array.length_toList, Array.size_map] at hi1; exact hi1
  rw [getElem!_pos arr i hlt]
  rfl

/-- **Executable Unpacking of `verifyAirSectionTransparentWithSpec`:**
Whenever `verifyAirSectionTransparentWithSpec H evalAir evalLeaves p pubIoBytes signedPubEntries airBytes = some outer`,
constructs the complete `AirSectionTransWitness` connecting the GKR verifier, outer degree-5 AIR sumcheck,
and degree-2 shift-batching sumcheck! -/
theorem verifyAirSectionTransparentWithSpec_unpack (H : WhirHashOracle)
    (evalAir : Array GoldilocksExt5 → MacroRow GoldilocksExt5 → ShiftIn GoldilocksExt5 →
      GoldilocksExt5 → GoldilocksExt5)
    (evalLeaves : GoldilocksExt5 → GoldilocksExt5 → Array GoldilocksExt5 → Array GoldilocksExt5 →
      MacroRow GoldilocksExt5 → ShiftIn GoldilocksExt5 → Option (GoldilocksExt5 × GoldilocksExt5))
    (p : WhirParams) (pubIoBytes : ByteArray) (signedPubEntries : Array SignedPubEntry)
    (airBytes : ByteArray) (outer : OuterAirTransparentResult)
    (h : verifyAirSectionTransparentWithSpec H evalAir evalLeaves p pubIoBytes signedPubEntries airBytes = some outer) :
    Nonempty (AirSectionTransWitness H evalAir evalLeaves p pubIoBytes signedPubEntries outer) := by
  unfold verifyAirSectionTransparentWithSpec at h
  by_cases hg0 : p.mode != .transparent || p.numCols != 20 || p.logNumRows < 5
  · simp only [hg0, ↓reduceIte] at h; cases h
  simp only [hg0, Bool.false_eq_true, ↓reduceIte] at h
  have hmode : p.mode = .transparent := by
    simp only [Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq, not_or, not_ne_iff] at hg0; exact hg0.1.1
  have hcols : p.numCols = 20 := by
    simp only [Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq, not_or, not_ne_iff] at hg0; exact hg0.1.2
  have hm : 5 ≤ p.logNumRows := by
    simp only [Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq, not_or, not_lt] at hg0; exact hg0.2
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨mode, cur0⟩, _, h⟩
  by_cases hmd : mode != .transparent
  · simp only [hmd, ↓reduceIte] at h; cases h
  simp only [hmd, Bool.false_eq_true, ↓reduceIte] at h
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨cur1, root0⟩, _, h⟩
  set ch1 := (initAirChallengerWith H p pubIoBytes).observeDigest64 root0
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨ch2, alphaLu⟩, hch2, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨ch3, betaBus⟩, hch3, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨pubRat, hpubRat, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨cur2, ch4, rLu, vNum, vDen⟩, hgkr, h⟩
  by_cases hrLu : rLu.size != p.logNumRows + 2
  · simp only [hrLu, ↓reduceIte] at h; cases h
  simp only [hrLu, Bool.false_eq_true, ↓reduceIte] at h
  have hrLuSz : rLu.size = p.logNumRows + 2 := by simpa [bne_iff_ne] using hrLu
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨tTau, tauHi⟩, htauLoop, h⟩
  have htauSz : tauHi.size = p.logNumRows - 2 := by
    have hs := sampleExt5Loop_size H (p.logNumRows - 2) htauLoop
    simpa [size_mkEmpty_zero] using hs
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨t1, zeta⟩, _, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨t2, lamNum⟩, _, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨t3, lamDen⟩, _, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨tAir, claimAirEnd, cAir, zHi⟩, hairLoop, h⟩
  obtain ⟨hzHiSz0, trAir, hAirChk, hAirClm0, hAirChals0⟩ := sumcheckLoop_refines_tccz (p.logNumRows - 2) hairLoop
  have hzHiSz : zHi.size = p.logNumRows - 2 := by simpa [size_mkEmpty_zero] using hzHiSz0
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨c120, w120⟩, _, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨wCur, _, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨wShift, _, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨eqTauZ, heqTau, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨eqRluZ, heqRlu, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨luNum, luDen⟩, hLeaves, h⟩
  by_cases hAirEq : ((eqTauZ.mul (evalAir zHi wCur wShift zeta)).add
      (eqRluZ.mul ((lamNum.mul luNum).add (lamDen.mul luDen)))) != claimAirEnd
  · simp only [hAirEq, ↓reduceIte] at h; cases h
  simp only [hAirEq, Bool.false_eq_true, ↓reduceIte] at h
  have hAirEq' : (eqTauZ.mul (evalAir zHi wCur wShift zeta)).add
      (eqRluZ.mul ((lamNum.mul luNum).add (lamDen.mul luDen))) = claimAirEnd := by
    simpa [bne_iff_ne] using hAirEq
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨t4, z0⟩, _, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨t5, z1⟩, _, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨t6, muA⟩, _, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨t7, muB⟩, _, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨t8, muC⟩, _, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨t9, muD⟩, _, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨t10, gammaSh⟩, _, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨tSh, cSh, claimShEnd, zWhir⟩, hshLoop, h⟩
  obtain ⟨hzWhirSz0, trSh, hShChk0, hShClm0, hShChals0⟩ := sumcheckLoop_refines_tczc p.logNumRows hshLoop
  have hzWhirSz : zWhir.size = p.logNumRows := by simpa [size_mkEmpty_zero] using hzWhirSz0
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨cFin, targets⟩, htargLoop, h⟩
  have htargSz : targets.size = 20 := by
    have hs := readExt5Loop_size 20 htargLoop; simpa [size_mkEmpty_zero] using hs
  by_cases hfin : !cFin.finish
  · simp only [hfin, ↓reduceIte] at h; cases h
  simp only [hfin, Bool.false_eq_true, ↓reduceIte] at h
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨wA, wB, wS, wC⟩, hwts, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨expectedSh, hexpSh, h⟩
  by_cases hShEq : expectedSh != claimShEnd
  · simp only [hShEq, ↓reduceIte] at h; cases h
  simp only [hShEq, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
  have hShEq' : expectedSh = claimShEnd := by simpa [bne_iff_ne] using hShEq
  subst h
  -- Refine `eqTauZ`, `eqRluZ`, `evalShiftBatchWeights`, `evalShiftBatchTarget`, and initial claims
  have hrHiSz : (rLu.extract 4 rLu.size).size = p.logNumRows - 2 := by
    simp [Array.size_extract, hrLuSz]
  have heqTauM' := eqEval_refines_arrayToFin heqTau htauSz hzHiSz
  have heqRluM' := eqEval_refines_arrayToFin heqRlu hrHiSz hzHiSz
  have hinitAirM : ((lamNum.mul vNum).add (lamDen.mul vDen)).toModel =
      lamNum.toModel * vNum.toModel + lamDen.toModel * vDen.toModel := by
    rw [ext5_toModel_add, ext5_toModel_mul, ext5_toModel_mul]
  have hAirClm : scClaim (lamNum.toModel * vNum.toModel + lamDen.toModel * vDen.toModel) trAir =
      Multilinear.eqPoly (Qrom.arrayToFinExt5 (p.logNumRows - 2) tauHi)
        (Qrom.arrayToFinExt5 (p.logNumRows - 2) zHi) * (evalAir zHi wCur wShift zeta).toModel +
      Multilinear.eqPoly (Qrom.arrayToFinExt5 (p.logNumRows - 2) (rLu.extract 4 rLu.size))
        (Qrom.arrayToFinExt5 (p.logNumRows - 2) zHi) *
        (lamNum.toModel * luNum.toModel + lamDen.toModel * luDen.toModel) := by
    rw [← hinitAirM, hAirClm0, ← hAirEq', ext5_toModel_add, ext5_toModel_mul, ext5_toModel_mul,
        ext5_toModel_add, ext5_toModel_mul, ext5_toModel_mul, heqTauM', heqRluM']
  have hinitShM := shiftBatchInitialClaim_refines wCur wShift z0 z1 muA muB muC muD gammaSh
  have hwtsM := evalShiftBatchWeights_refines hm hzHiSz hzWhirSz hwts
  obtain ⟨_, htargetM⟩ := evalShiftBatchTarget_refines hexpSh
  have hShClm : scClaim (shiftBatchInitialClaimM (macroRowToModel wCur) (shiftInToModel wShift)
      z0.toModel z1.toModel muA.toModel muB.toModel muC.toModel muD.toModel gammaSh.toModel) trSh =
      let (wA, wB, wS, wC) := shiftBatchWeightsM hm z0.toModel z1.toModel muA.toModel muB.toModel
        muC.toModel muD.toModel (Qrom.arrayToFinExt5 (p.logNumRows - 2) zHi)
        (Qrom.arrayToFinExt5 p.logNumRows zWhir)
      shiftBatchTargetM wA wB wS wC gammaSh.toModel (Qrom.arrayToFinExt5 20 targets) := by
    rw [← hinitShM, hShClm0, ← hShEq', htargetM, ← hwtsM]
  exact ⟨{
    hmode, hcols, hm, cur1, ch1, ch2, ch3, alphaLu, betaBus, hch2, hch3,
    pubRat, hpubRat, cur2, ch4, rLu, vNum, vDen, hgkr,
    hrLuSz, tauHi, htauSz, zeta, lamNum, lamDen, zHi, hzHiSz, trAir
    hAirChk := by rwa [← hinitAirM]
    hAirChals := by rw [hAirChals0, size_mkEmpty_zero, array_map_toList_eq_ofFn zHi hzHiSz]
    wCur, wShift, luNum, luDen, hLeaves, hAirClm
    z0, z1, muA, muB, muC, muD, gammaSh, trSh, hzWhirSz, htargSz
    hShChk := by rwa [← hinitShM]
    hShChals := by rw [hShChals0, size_mkEmpty_zero, array_map_toList_eq_ofFn zWhir hzWhirSz]
    hShClm
  }⟩

/-- Complete unpacked witness from an accepting hiding ZK `air_section` (`F9 05`). -/
structure AirSectionZkWitness (H : WhirHashOracle)
    (evalAir : Array GoldilocksExt5 → MacroRow GoldilocksExt5 → ShiftIn GoldilocksExt5 →
      GoldilocksExt5 → GoldilocksExt5)
    (evalLeaves : GoldilocksExt5 → GoldilocksExt5 → Array GoldilocksExt5 → Array GoldilocksExt5 →
      MacroRow GoldilocksExt5 → ShiftIn GoldilocksExt5 → Option (GoldilocksExt5 × GoldilocksExt5))
    (p : WhirParams) (layout : Hop4ZkMaskLayout) (pubIoBytes : ByteArray)
    (signedPubEntries : Array SignedPubEntry) (outer : OuterAirZkResult) where
  hmode      : p.mode = .zk
  hcols      : p.numCols = 20
  hm         : 5 ≤ p.logNumRows
  cur1       : TwoCursor
  ch1        : V7Challenger
  ch2        : V7Challenger
  ch3        : V7Challenger
  alphaLu    : GoldilocksExt5
  betaBus    : GoldilocksExt5
  hch2       : sampleChallengeExt5With H ch1 = some (ch2, alphaLu)
  hch3       : sampleChallengeExt5With H ch2 = some (ch3, betaBus)
  pubRat     : GoldilocksExt5
  hpubRat    : computeSignedPubRat alphaLu betaBus signedPubEntries = some pubRat
  cur2       : TwoCursor
  ch4        : V7Challenger
  rLu        : Array GoldilocksExt5
  yFinal     : GoldilocksExt5
  vNum       : GoldilocksExt5
  vDen       : GoldilocksExt5
  gkrRecords : Array GkrZkLayerRecord
  hgkr       : verifyGkrLogupZkWith H (p.logNumRows + 2) alphaLu pubRat cur1 ch3 =
               some (cur2, ch4, rLu, yFinal, vNum, vDen, gkrRecords)
  hrLuSz     : rLu.size = p.logNumRows + 2
  tauHi      : Array GoldilocksExt5
  htauSz     : tauHi.size = p.logNumRows - 2
  zeta       : GoldilocksExt5
  lamNum     : GoldilocksExt5
  lamDen     : GoldilocksExt5
  offsetAir  : GoldilocksExt5
  zHi        : Array GoldilocksExt5
  hzHiSz     : zHi.size = p.logNumRows - 2
  zM         : GoldilocksExt5
  hzMNe1     : zM ≠ GoldilocksExt5.one
  trAir      : Transcript Fp5Model[X] (fun _ => Fp5Model) ((p.logNumRows - 2) + 1)
  hAirChk    : scChecks 5 (lamNum.toModel * vNum.toModel + lamDen.toModel * vDen.toModel + offsetAir.toModel) trAir
  hAirChals  : scChals trAir = List.ofFn (Fin.snoc (Qrom.arrayToFinExt5 (p.logNumRows - 2) zHi) zM.toModel)
  wCur       : MacroRow GoldilocksExt5
  wShift     : ShiftIn GoldilocksExt5
  luNum      : GoldilocksExt5
  luDen      : GoldilocksExt5
  hLeaves    : evalLeaves alphaLu betaBus zHi (rLu.extract 0 4) wCur wShift = some (luNum, luDen)
  maskEvalAir : GoldilocksExt5
  hAirClm    : scClaim (lamNum.toModel * vNum.toModel + lamDen.toModel * vDen.toModel + offsetAir.toModel) trAir =
    (1 - zM.toModel) *
      (Multilinear.eqPoly (Qrom.arrayToFinExt5 (p.logNumRows - 2) tauHi)
        (Qrom.arrayToFinExt5 (p.logNumRows - 2) zHi) * (evalAir zHi wCur wShift zeta).toModel +
       (1 - yFinal.toModel) *
        Multilinear.eqPoly (Qrom.arrayToFinExt5 (p.logNumRows - 2) (rLu.extract 4 rLu.size))
          (Qrom.arrayToFinExt5 (p.logNumRows - 2) zHi) *
        (lamNum.toModel * luNum.toModel + lamDen.toModel * luDen.toModel)) +
    maskEvalAir.toModel
  z0         : GoldilocksExt5
  z1         : GoldilocksExt5
  muA        : GoldilocksExt5
  muB        : GoldilocksExt5
  muC        : GoldilocksExt5
  muD        : GoldilocksExt5
  gammaSh    : GoldilocksExt5
  offsetSh   : GoldilocksExt5
  zMSh       : GoldilocksExt5
  hzMShNe1   : zMSh ≠ GoldilocksExt5.one
  trSh       : Transcript Fp5Model[X] (fun _ => Fp5Model) (p.logNumRows + 1)
  hzWhirSz   : outer.zWhir.size = p.logNumRows
  htargSz    : outer.targetsExt.size = 20
  maskEvalSh : GoldilocksExt5
  hShChk     : scChecks 2 (shiftBatchInitialClaimM (macroRowToModel wCur) (shiftInToModel wShift)
    z0.toModel z1.toModel muA.toModel muB.toModel muC.toModel muD.toModel gammaSh.toModel +
    offsetSh.toModel) trSh
  hShChals   : scChals trSh = List.ofFn (Fin.snoc (Qrom.arrayToFinExt5 p.logNumRows outer.zWhir) zMSh.toModel)
  hShClm     : scClaim (shiftBatchInitialClaimM (macroRowToModel wCur) (shiftInToModel wShift)
    z0.toModel z1.toModel muA.toModel muB.toModel muC.toModel muD.toModel gammaSh.toModel +
    offsetSh.toModel) trSh =
    let (wA, wB, wS, wC) := shiftBatchWeightsM hm z0.toModel z1.toModel muA.toModel muB.toModel
      muC.toModel muD.toModel (Qrom.arrayToFinExt5 (p.logNumRows - 2) zHi)
      (Qrom.arrayToFinExt5 p.logNumRows outer.zWhir)
    eqBitM zM.toModel zMSh.toModel *
      shiftBatchTargetM wA wB wS wC gammaSh.toModel (Qrom.arrayToFinExt5 20 outer.targetsExt) +
    maskEvalSh.toModel
  eta        : GoldilocksExt5
  hMsbCoord  : outer.extraMask.msbCoord = zMSh
  hMaskBatch :
    let res := buildHop4ZkMaskBatch layout pubRat gkrRecords rLu yFinal lamNum lamDen offsetAir
      (zHi.push zM) maskEvalAir offsetSh (outer.zWhir.push zMSh) maskEvalSh eta
    outer.extraMask.msbWeights = res.1 ∧ outer.extraMask.maskEval = res.2

/-- **Executable Unpacking of `verifyAirSectionZkWithSpec`:** -/
theorem verifyAirSectionZkWithSpec_unpack (H : WhirHashOracle)
    (evalAir : Array GoldilocksExt5 → MacroRow GoldilocksExt5 → ShiftIn GoldilocksExt5 →
      GoldilocksExt5 → GoldilocksExt5)
    (evalLeaves : GoldilocksExt5 → GoldilocksExt5 → Array GoldilocksExt5 → Array GoldilocksExt5 →
      MacroRow GoldilocksExt5 → ShiftIn GoldilocksExt5 → Option (GoldilocksExt5 × GoldilocksExt5))
    (p : WhirParams) (layout : Hop4ZkMaskLayout) (pubIoBytes : ByteArray)
    (signedPubEntries : Array SignedPubEntry) (airBytes : ByteArray) (outer : OuterAirZkResult)
    (h : verifyAirSectionZkWithSpec H evalAir evalLeaves p layout pubIoBytes signedPubEntries airBytes = some outer) :
    Nonempty (AirSectionZkWitness H evalAir evalLeaves p layout pubIoBytes signedPubEntries outer) := by
  unfold verifyAirSectionZkWithSpec at h
  by_cases hg0 : p.mode != .zk || p.numCols != 20 || p.logNumRows < 5
  · simp only [hg0, ↓reduceIte] at h; cases h
  simp only [hg0, Bool.false_eq_true, ↓reduceIte] at h
  have hmode : p.mode = .zk := by
    simp only [Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq, not_or, not_ne_iff] at hg0; exact hg0.1.1
  have hcols : p.numCols = 20 := by
    simp only [Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq, not_or, not_ne_iff] at hg0; exact hg0.1.2
  have hm : 5 ≤ p.logNumRows := by
    simp only [Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq, not_or, not_lt] at hg0; exact hg0.2
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨mode, cur0⟩, _, h⟩
  by_cases hmd : mode != .zk
  · simp only [hmd, ↓reduceIte] at h; cases h
  simp only [hmd, Bool.false_eq_true, ↓reduceIte] at h
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨cur1, root0⟩, _, h⟩
  set ch1 := (initAirChallengerWith H p pubIoBytes).observeDigest64 root0
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨ch2, alphaLu⟩, hch2, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨ch3, betaBus⟩, hch3, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨pubRat, hpubRat, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨cur2, ch4, rLu, yFinal, vNum, vDen, gkrRecords⟩, hgkr, h⟩
  by_cases hrLu : rLu.size != p.logNumRows + 2
  · simp only [hrLu, ↓reduceIte] at h; cases h
  simp only [hrLu, Bool.false_eq_true, ↓reduceIte] at h
  have hrLuSz : rLu.size = p.logNumRows + 2 := by simpa [bne_iff_ne] using hrLu
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨tTau, tauHi⟩, htauLoop, h⟩
  have htauSz : tauHi.size = p.logNumRows - 2 := by
    have hs := sampleExt5Loop_size H (p.logNumRows - 2) htauLoop; simpa [size_mkEmpty_zero] using hs
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨t1, zeta⟩, _, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨t2, lamNum⟩, _, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨t3, lamDen⟩, _, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨c0, offsetAir⟩, _, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨tAir, claimAirMid, cAir, zHi⟩, hairLoop, h⟩
  obtain ⟨hzHiSz0, trAirMid, hAirChkMid, hAirClmMid, hAirChalsMid⟩ :=
    sumcheckLoop_refines_tccz (p.logNumRows - 2) hairLoop
  have hzHiSz : zHi.size = p.logNumRows - 2 := by simpa [size_mkEmpty_zero] using hzHiSz0
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨c1, t4, zM, claimAirEnd⟩, hrecvZM, h⟩
  obtain ⟨_, qZM, haccZM, hevZM⟩ := recvSumcheckPolyWith_refines hrecvZM
  by_cases hzM1 : zM == GoldilocksExt5.one
  · simp only [hzM1, ↓reduceIte] at h; cases h
  simp only [hzM1, Bool.false_eq_true, ↓reduceIte] at h
  have hzMNe1 : zM ≠ GoldilocksExt5.one := by simpa [beq_iff_eq] using hzM1
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨c120, w120⟩, _, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨wCur, _, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨wShift, _, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨eqTauZ, heqTau, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨eqRluZ, heqRlu, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨luNum, luDen⟩, hLeaves, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨t5, z0⟩, _, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨t6, z1⟩, _, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨t7, muA⟩, _, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨t8, muB⟩, _, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨t9, muC⟩, _, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨t10, muD⟩, _, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨t11, gammaSh⟩, _, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨c2, offsetSh⟩, _, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨tSh, cSh, claimShMid, zWhir⟩, hshLoop, h⟩
  obtain ⟨hzWhirSz0, trShMid, hShChkMid, hShClmMid, hShChalsMid⟩ :=
    sumcheckLoop_refines_tczc p.logNumRows hshLoop
  have hzWhirSz : zWhir.size = p.logNumRows := by simpa [size_mkEmpty_zero] using hzWhirSz0
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨c3, t12, zMSh, claimShEnd⟩, hrecvZMSh, h⟩
  obtain ⟨_, qZMSh, haccZMSh, hevZMSh⟩ := recvSumcheckPolyWith_refines hrecvZMSh
  by_cases hzMSh1 : zMSh == GoldilocksExt5.one
  · simp only [hzMSh1, ↓reduceIte] at h; cases h
  simp only [hzMSh1, Bool.false_eq_true, ↓reduceIte] at h
  have hzMShNe1 : zMSh ≠ GoldilocksExt5.one := by simpa [beq_iff_eq] using hzMSh1
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨cTarg, targetsExt⟩, htargLoop, h⟩
  have htargSz : targetsExt.size = 20 := by
    have hs := readExt5Loop_size 20 htargLoop; simpa [size_mkEmpty_zero] using hs
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨wA, wB, wS, wC⟩, hwts, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨rawShTarget, hexpSh, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨t13, eta⟩, _, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨cFin, rDots⟩, _, h⟩
  by_cases hfin : !cFin.finish
  · simp only [hfin, ↓reduceIte] at h; cases h
  simp only [hfin, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
  subst h
  -- Refine `eqTauZ`, `eqRluZ`, `evalShiftBatchWeights`, `evalShiftBatchTarget`, and snoc transcripts
  have hrHiSz : (rLu.extract 4 rLu.size).size = p.logNumRows - 2 := by
    simp [Array.size_extract, hrLuSz]
  have heqTauM' := eqEval_refines_arrayToFin heqTau htauSz hzHiSz
  have heqRluM' := eqEval_refines_arrayToFin heqRlu hrHiSz hzHiSz
  have hinitAirM : (((lamNum.mul vNum).add (lamDen.mul vDen)).add offsetAir).toModel =
      lamNum.toModel * vNum.toModel + lamDen.toModel * vDen.toModel + offsetAir.toModel := by
    rw [ext5_toModel_add, ext5_toModel_add, ext5_toModel_mul, ext5_toModel_mul]
  let trAir := trAirMid.snoc qZM zM.toModel
  have hAirChk : scChecks 5 (lamNum.toModel * vNum.toModel + lamDen.toModel * vDen.toModel + offsetAir.toModel) trAir := by
    rw [← hinitAirM]; exact ⟨hAirChkMid, by rwa [hAirClmMid]⟩
  have hAirChals : scChals trAir = List.ofFn (Fin.snoc (Qrom.arrayToFinExt5 (p.logNumRows - 2) zHi) zM.toModel) := by
    simp only [trAir, scChals, hAirChalsMid, size_mkEmpty_zero, array_map_toList_eq_ofFn zHi hzHiSz]
    exact list_ofFn_snoc _ _
  let expectedAirNoMask := (GoldilocksExt5.one.sub zM).mul
    ((eqTauZ.mul (evalAir zHi wCur wShift zeta)).add
      (((GoldilocksExt5.one.sub yFinal).mul eqRluZ).mul
        ((lamNum.mul luNum).add (lamDen.mul luDen))))
  let maskEvalAir := claimAirEnd.sub expectedAirNoMask
  have hAirClm : scClaim (lamNum.toModel * vNum.toModel + lamDen.toModel * vDen.toModel + offsetAir.toModel) trAir =
      (1 - zM.toModel) *
        (Multilinear.eqPoly (Qrom.arrayToFinExt5 (p.logNumRows - 2) tauHi)
          (Qrom.arrayToFinExt5 (p.logNumRows - 2) zHi) * (evalAir zHi wCur wShift zeta).toModel +
         (1 - yFinal.toModel) *
          Multilinear.eqPoly (Qrom.arrayToFinExt5 (p.logNumRows - 2) (rLu.extract 4 rLu.size))
            (Qrom.arrayToFinExt5 (p.logNumRows - 2) zHi) *
          (lamNum.toModel * luNum.toModel + lamDen.toModel * luDen.toModel)) +
      maskEvalAir.toModel := by
    rw [← hinitAirM]
    change qZM.eval zM.toModel = _
    rw [hevZM]
    have hsub : maskEvalAir.toModel = claimAirEnd.toModel - expectedAirNoMask.toModel :=
      ext5_toModel_sub claimAirEnd expectedAirNoMask
    have hexpM : expectedAirNoMask.toModel =
        (1 - zM.toModel) *
          (Multilinear.eqPoly (Qrom.arrayToFinExt5 (p.logNumRows - 2) tauHi)
            (Qrom.arrayToFinExt5 (p.logNumRows - 2) zHi) * (evalAir zHi wCur wShift zeta).toModel +
           (1 - yFinal.toModel) *
            Multilinear.eqPoly (Qrom.arrayToFinExt5 (p.logNumRows - 2) (rLu.extract 4 rLu.size))
              (Qrom.arrayToFinExt5 (p.logNumRows - 2) zHi) *
            (lamNum.toModel * luNum.toModel + lamDen.toModel * luDen.toModel)) := by
      dsimp only [expectedAirNoMask]
      rw [ext5_toModel_mul, ext5_toModel_sub, ext5_toModel_one, ext5_toModel_add,
          ext5_toModel_mul, ext5_toModel_mul, ext5_toModel_mul, ext5_toModel_sub,
          ext5_toModel_one, ext5_toModel_add, ext5_toModel_mul, ext5_toModel_mul,
          heqTauM', heqRluM']
    rw [hsub, hexpM]; ring
  have hinitShM : ((shiftBatchInitialClaim wCur wShift z0 z1 muA muB muC muD gammaSh).add offsetSh).toModel =
      shiftBatchInitialClaimM (macroRowToModel wCur) (shiftInToModel wShift)
        z0.toModel z1.toModel muA.toModel muB.toModel muC.toModel muD.toModel gammaSh.toModel +
      offsetSh.toModel := by
    rw [ext5_toModel_add, shiftBatchInitialClaim_refines]
  let trSh := trShMid.snoc qZMSh zMSh.toModel
  have hShChk : scChecks 2 (shiftBatchInitialClaimM (macroRowToModel wCur) (shiftInToModel wShift)
      z0.toModel z1.toModel muA.toModel muB.toModel muC.toModel muD.toModel gammaSh.toModel +
      offsetSh.toModel) trSh := by
    rw [← hinitShM]; exact ⟨hShChkMid, by rwa [hShClmMid]⟩
  have hShChals : scChals trSh = List.ofFn (Fin.snoc (Qrom.arrayToFinExt5 p.logNumRows zWhir) zMSh.toModel) := by
    simp only [trSh, scChals, hShChalsMid, size_mkEmpty_zero, array_map_toList_eq_ofFn zWhir hzWhirSz]
    exact list_ofFn_snoc _ _
  have hwtsM := evalShiftBatchWeights_refines hm hzHiSz hzWhirSz hwts
  obtain ⟨_, htargetM⟩ := evalShiftBatchTarget_refines hexpSh
  let maskEvalSh := claimShEnd.sub ((eqBit zM zMSh).mul rawShTarget)
  have hShClm : scClaim (shiftBatchInitialClaimM (macroRowToModel wCur) (shiftInToModel wShift)
      z0.toModel z1.toModel muA.toModel muB.toModel muC.toModel muD.toModel gammaSh.toModel +
      offsetSh.toModel) trSh =
      let (wA, wB, wS, wC) := shiftBatchWeightsM hm z0.toModel z1.toModel muA.toModel muB.toModel
        muC.toModel muD.toModel (Qrom.arrayToFinExt5 (p.logNumRows - 2) zHi)
        (Qrom.arrayToFinExt5 p.logNumRows zWhir)
      eqBitM zM.toModel zMSh.toModel *
        shiftBatchTargetM wA wB wS wC gammaSh.toModel (Qrom.arrayToFinExt5 20 targetsExt) +
      maskEvalSh.toModel := by
    rw [← hinitShM]
    change qZMSh.eval zMSh.toModel = _
    rw [hevZMSh]
    have hsub : maskEvalSh.toModel = claimShEnd.toModel - ((eqBit zM zMSh).mul rawShTarget).toModel :=
      ext5_toModel_sub _ _
    rw [hsub, ext5_toModel_mul, eqBit_refines, htargetM, ← hwtsM]
    ring
  exact ⟨{
    hmode, hcols, hm, cur1, ch1, ch2, ch3, alphaLu, betaBus, hch2, hch3,
    pubRat, hpubRat, cur2, ch4, rLu, yFinal, vNum, vDen, gkrRecords, hgkr,
    hrLuSz, tauHi, htauSz, zeta, lamNum, lamDen, offsetAir, zHi, hzHiSz, zM, hzMNe1, trAir,
    hAirChk, hAirChals, wCur, wShift, luNum, luDen, hLeaves, maskEvalAir, hAirClm,
    z0, z1, muA, muB, muC, muD, gammaSh, offsetSh, zMSh, hzMShNe1, trSh, hzWhirSz, htargSz,
    maskEvalSh, hShChk, hShChals, hShClm, eta
    hMsbCoord := rfl
    hMaskBatch := ⟨rfl, rfl⟩
  }⟩

/-! ## 5. Strict Axiom Fences (`⊆ [propext, Classical.choice, Quot.sound]`) -/

/--
info: 'Cryptix.CertiWHIR.Exec.TraceExtract.outer_air_peel_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms outer_air_peel_sound

/--
info: 'Cryptix.CertiWHIR.Exec.TraceExtract.coreChipV2_outer_air_extract_transparent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms coreChipV2_outer_air_extract_transparent

/--
info: 'Cryptix.CertiWHIR.Exec.TraceExtract.whirVer_outer_air_extract_transparent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms whirVer_outer_air_extract_transparent

/--
info: 'Cryptix.CertiWHIR.Exec.TraceExtract.whirVer_outer_air_extract_zk' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms whirVer_outer_air_extract_zk

/--
info: 'Cryptix.CertiWHIR.Exec.TraceExtract.hop4ZkMaskLayout_build_slotBounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hop4ZkMaskLayout_build_slotBounds

end Cryptix.CertiWHIR.Exec.TraceExtract

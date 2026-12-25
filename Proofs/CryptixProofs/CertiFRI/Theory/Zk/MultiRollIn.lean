import Mathlib
import CryptixProofs.CertiFRI.Theory.Zk.FoldLift
import CryptixProofs.CertiFRI.Exec.Zk.HidingHvzkHeights

/-!
# Multi-height roll-in simulation for multi-arity FRI

Rounds `j = 0, …, R - 1` of the commit phase fold with arity `A_j` and challenge `β_j` and then
roll in `c_j · W_{j+1}`: `layer_0 = G`, `layer_{j+1} = fold_{A_j, β_j}(layer_j) + c_j · W_{j+1}`.
The verifier sees each layer `j < R` on its query set `Q j`, each roll-in polynomial `W_i` on its
opening set `P i`, and the final polynomial `layer_R` (`multiRollView`). The query structure is
`y ∈ Q j, j < i ≤ R ⟹ y ^ (A_j ⋯ A_{i-1}) ∈ P i`.

With `D_i = W_i - W'_i` vanishing on `P i`, the shift
`L = Σ_i (c_{i-1} D_i)(X ^ (A_0 ⋯ A_{i-1})) + (X - β_0) · E(X ^ A_0)` satisfies
`view(G + L, W') = view(G, W)` (`multiRollView_shift`): the lift of `c_{i-1} D_i` cancels the
change of the roll-in from layer `i` on and is `0` on the queried points before; the correction
`(X - β_0) E(X ^ A_0)` folds to `0` (`foldPoly_X_sub_C_mul_comp`) and vanishes on `Q 0` because
`E` vanishes on `P 1`. `E` is interpolated so that `L` vanishes at the roots of
`conjQuot F ζ`; then `L` is a multiple of `maskQuot ζ xs` of degree `< D - 1`, so `G ↦ G + L`
permutes the support `ρ + maskQuot ζ xs · K[X]_{<e}` of the top polynomial, and the two views
have the same law (`multiRoll_simulation`).
-/

namespace Cryptix.CertiFRI.Zk

open Polynomial Module
open scoped BigOperators

section Layers

variable {K : Type*} [Field K]

/-- The arity `A_j` of round `j`; `1` past the last round. -/
def mrArity (rs : List (ℕ × K)) (j : ℕ) : ℕ := (rs.getD j (1, 0)).1

/-- The challenge `β_j` of round `j`; `0` past the last round. -/
def mrChal (rs : List (ℕ × K)) (j : ℕ) : K := (rs.getD j (1, 0)).2

/-- `A_j ⋯ A_{i-1}`: the exponent sending a point of layer `j` to its descendant in layer `i`. -/
def mrSeg (rs : List (ℕ × K)) (j i : ℕ) : ℕ := ∏ k ∈ Finset.Ico j i, mrArity rs k

/-- `layer_0 = G`, `layer_{j+1} = fold_{A_j, β_j}(layer_j) + c_j · W_{j+1}`. -/
noncomputable def mrLayer (rs : List (ℕ × K)) (c : ℕ → K) (W : ℕ → K[X]) (G : K[X]) :
    ℕ → K[X]
  | 0 => G
  | j + 1 => foldPoly (mrArity rs j) (mrChal rs j) (mrLayer rs c W G j) + C (c j) * W (j + 1)

theorem mrLayer_zero (rs : List (ℕ × K)) (c : ℕ → K) (W : ℕ → K[X]) (G : K[X]) :
    mrLayer rs c W G 0 = G :=
  rfl

theorem mrLayer_succ (rs : List (ℕ × K)) (c : ℕ → K) (W : ℕ → K[X]) (G : K[X]) (j : ℕ) :
    mrLayer rs c W G (j + 1) =
      foldPoly (mrArity rs j) (mrChal rs j) (mrLayer rs c W G j) + C (c j) * W (j + 1) :=
  rfl

theorem mrArity_pos {rs : List (ℕ × K)} (hrs : ∀ p ∈ rs, 0 < p.1) (j : ℕ) :
    0 < mrArity rs j := by
  unfold mrArity
  rcases lt_or_ge j rs.length with hj | hj
  · rw [List.getD_eq_getElem (hn := hj)]
    exact hrs _ (List.getElem_mem hj)
  · rw [List.getD_eq_default (hn := hj)]
    exact Nat.one_pos

theorem mrSeg_succ_self (rs : List (ℕ × K)) (j : ℕ) : mrSeg rs j (j + 1) = mrArity rs j := by
  rw [mrSeg, Nat.Ico_succ_singleton, Finset.prod_singleton]

theorem mrSeg_eq_mul (rs : List (ℕ × K)) {j i : ℕ} (h : j < i) :
    mrSeg rs j i = mrArity rs j * mrSeg rs (j + 1) i :=
  Finset.prod_eq_prod_Ico_succ_bot h _

theorem mrLayer_add (rs : List (ℕ × K)) (c : ℕ → K) (W₁ W₂ : ℕ → K[X]) (G₁ G₂ : K[X])
    (j : ℕ) :
    mrLayer rs c (W₁ + W₂) (G₁ + G₂) j = mrLayer rs c W₁ G₁ j + mrLayer rs c W₂ G₂ j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [mrLayer_succ, mrLayer_succ, mrLayer_succ, ih, map_add, Pi.add_apply]
    ring

theorem mrLayer_zero_zero (rs : List (ℕ × K)) (c : ℕ → K) (j : ℕ) :
    mrLayer rs c 0 0 j = 0 := by
  induction j with
  | zero => rfl
  | succ j ih => rw [mrLayer_succ, ih, map_zero, Pi.zero_apply, mul_zero, add_zero]

theorem mrLayer_sum {ι : Type*} (rs : List (ℕ × K)) (c : ℕ → K) (s : Finset ι)
    (Wf : ι → ℕ → K[X]) (Gf : ι → K[X]) (j : ℕ) :
    mrLayer rs c (∑ i ∈ s, Wf i) (∑ i ∈ s, Gf i) j = ∑ i ∈ s, mrLayer rs c (Wf i) (Gf i) j := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, Finset.sum_empty]
    exact mrLayer_zero_zero rs c j
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha, mrLayer_add, ih]

/-- Layer `j` depends on the roll-in polynomials only through `W 1, …, W j`. -/
theorem mrLayer_congr (rs : List (ℕ × K)) (c : ℕ → K) {W₁ W₂ : ℕ → K[X]} (G : K[X]) {j : ℕ}
    (h : ∀ k, 1 ≤ k → k ≤ j → W₁ k = W₂ k) : mrLayer rs c W₁ G j = mrLayer rs c W₂ G j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [mrLayer_succ, mrLayer_succ, ih fun k hk hkj => h k hk (by omega),
      h (j + 1) (by omega) le_rfl]

theorem foldPoly_one {A : ℕ} (hA : 0 < A) (β : K) : foldPoly A β 1 = 1 := by
  rw [foldPoly_of_natDegree_lt β (by rw [natDegree_one]; exact hA), eval_one, map_one]

/-- `fold_{A,β}(P(X ^ A)) = P`. -/
theorem foldPoly_comp_X_pow {A : ℕ} (hA : 0 < A) (β : K) (P : K[X]) :
    foldPoly A β (P.comp (X ^ A)) = P := by
  have h := foldPoly_mul_comp_pow hA β 1 P
  rwa [one_mul, foldPoly_one hA, one_mul] at h

/-- `fold_{A,β}((X - β) · E(X ^ A)) = 0` for `A ≥ 2`. -/
theorem foldPoly_X_sub_C_mul_comp {A : ℕ} (hA : 2 ≤ A) (β : K) (E : K[X]) :
    foldPoly A β ((X - C β) * E.comp (X ^ A)) = 0 := by
  rw [foldPoly_mul_comp_pow (by omega) β,
    foldPoly_of_natDegree_lt β (by rw [natDegree_X_sub_C]; omega), eval_sub, eval_X, eval_C,
    sub_self, C_0, zero_mul]

/-- The lift of `c_{i-1} · D` to the top, rolled in against `-D` at layer `i`: its layer `j` is
`(c_{i-1} · D)(X ^ (A_j ⋯ A_{i-1}))` before layer `i` and `0` from layer `i` on. -/
theorem mrLayer_lift {rs : List (ℕ × K)} (hrs : ∀ p ∈ rs, 0 < p.1) (c : ℕ → K) {i : ℕ}
    (hi : 1 ≤ i) (D : K[X]) (j : ℕ) :
    mrLayer rs c (fun k => if k = i then -D else 0)
        ((C (c (i - 1)) * D).comp (X ^ mrSeg rs 0 i)) j =
      if j < i then (C (c (i - 1)) * D).comp (X ^ mrSeg rs j i) else 0 := by
  induction j with
  | zero => rw [ite_eq_left (by omega)]; rfl
  | succ j ih =>
    rw [mrLayer_succ, ih]
    rcases lt_trichotomy (j + 1) i with h | h | h
    · have hc : (C (c (i - 1)) * D).comp (X ^ mrSeg rs j i) =
          ((C (c (i - 1)) * D).comp (X ^ mrSeg rs (j + 1) i)).comp (X ^ mrArity rs j) := by
        rw [comp_assoc, X_pow_comp, ← pow_mul, ← mrSeg_eq_mul rs (by omega)]
      rw [ite_eq_left (by omega : j < i), ite_eq_left h, ite_eq_right (by omega : j + 1 ≠ i),
        mul_zero, add_zero, hc, foldPoly_comp_X_pow (mrArity_pos hrs j)]
    · subst h
      rw [ite_eq_left (by omega : j < j + 1), mrSeg_succ_self,
        foldPoly_comp_X_pow (mrArity_pos hrs j), ite_eq_left rfl, ite_eq_right (lt_irrefl _),
        Nat.add_sub_cancel]
      ring
    · rw [ite_eq_right (by omega : ¬ j < i), map_zero, ite_eq_right (by omega : j + 1 ≠ i),
        ite_eq_right (by omega : ¬ j + 1 < i), mul_zero, add_zero]

/-- A top polynomial folding to `0` in round `0` and with no roll-ins has zero layers from
layer `1` on. -/
theorem mrLayer_corr_succ {rs : List (ℕ × K)} (c : ℕ → K) {Gc : K[X]}
    (h : foldPoly (mrArity rs 0) (mrChal rs 0) Gc = 0) (j : ℕ) :
    mrLayer rs c 0 Gc (j + 1) = 0 := by
  induction j with
  | zero => rw [mrLayer_succ, mrLayer_zero, h, Pi.zero_apply, mul_zero, add_zero]
  | succ j ih => rw [mrLayer_succ, ih, map_zero, Pi.zero_apply, mul_zero, add_zero]

/-- The FRI view with roll-ins: layer `j < R` on `Q j`, the roll-in polynomial `W_i`
(`1 ≤ i ≤ R`) on `P i`, and the final polynomial `layer_R`. -/
noncomputable def multiRollView (rs : List (ℕ × K)) (c : ℕ → K) (Q : ℕ → Set K)
    (P : ℕ → Finset K) (W : ℕ → K[X]) (G : K[X]) :
    ((j : Fin rs.length) → Q j → K) × ((i : Fin rs.length) → P ((i : ℕ) + 1) → K) × K[X] :=
  (fun j y => (mrLayer rs c W G j).eval y.1,
    fun i y => (W ((i : ℕ) + 1)).eval y.1,
    mrLayer rs c W G rs.length)

/-- `L₀ = Σ_{1 ≤ i ≤ R} (c_{i-1} · (W_i - W'_i))(X ^ (A_0 ⋯ A_{i-1}))`. -/
noncomputable def mrLift (rs : List (ℕ × K)) (c : ℕ → K) (W W' : ℕ → K[X]) : K[X] :=
  ∑ i ∈ Finset.Icc 1 rs.length, (C (c (i - 1)) * (W i - W' i)).comp (X ^ mrSeg rs 0 i)

/-- The shift `L = L₀ + (X - β_0) · E(X ^ A_0)`. -/
noncomputable def mrShift (rs : List (ℕ × K)) (c : ℕ → K) (W W' : ℕ → K[X]) (E : K[X]) :
    K[X] :=
  mrLift rs c W W' + (X - C (mrChal rs 0)) * E.comp (X ^ mrArity rs 0)

/-- The layers of `(G + L, W')` are those of `(G, W)` plus the layers of the lifts and of the
correction. -/
theorem mrLayer_shift {rs : List (ℕ × K)} (hrs : ∀ p ∈ rs, 0 < p.1) (c : ℕ → K)
    (W W' : ℕ → K[X]) (E G : K[X]) {j : ℕ} (hj : j ≤ rs.length) :
    mrLayer rs c W' (G + mrShift rs c W W' E) j = mrLayer rs c W G j +
      ((∑ i ∈ Finset.Icc 1 rs.length,
          if j < i then (C (c (i - 1)) * (W i - W' i)).comp (X ^ mrSeg rs j i) else 0) +
        mrLayer rs c 0 ((X - C (mrChal rs 0)) * E.comp (X ^ mrArity rs 0)) j) := by
  classical
  have hW : mrLayer rs c W' (G + mrShift rs c W W' E) j =
      mrLayer rs c (W + ((∑ i ∈ Finset.Icc 1 rs.length,
          fun k => if k = i then -(W i - W' i) else 0) + 0))
        (G + ((∑ i ∈ Finset.Icc 1 rs.length,
          (C (c (i - 1)) * (W i - W' i)).comp (X ^ mrSeg rs 0 i)) +
          (X - C (mrChal rs 0)) * E.comp (X ^ mrArity rs 0))) j := by
    rw [mrShift, mrLift]
    refine mrLayer_congr rs c _ fun k hk hkj => ?_
    have hk' : k ∈ Finset.Icc 1 rs.length := Finset.mem_Icc.mpr ⟨hk, hkj.trans hj⟩
    simp only [Pi.add_apply, Finset.sum_apply, Pi.zero_apply, Finset.sum_ite_eq, ite_eq_left hk']
    ring
  rw [hW, mrLayer_add, mrLayer_add, mrLayer_sum]
  congr 2
  exact Finset.sum_congr rfl fun i hi =>
    mrLayer_lift hrs c (Finset.mem_Icc.mp hi).1 (W i - W' i) j

theorem eval_mrLayer_shift {rs : List (ℕ × K)} (hrs : ∀ p ∈ rs, 0 < p.1)
    (hA : 2 ≤ mrArity rs 0) (c : ℕ → K) (Q : ℕ → Set K) (P : ℕ → Finset K)
    (hQP : ∀ j i, j < i → i ≤ rs.length → ∀ y ∈ Q j, y ^ mrSeg rs j i ∈ P i)
    (W W' : ℕ → K[X])
    (hWW : ∀ i, 1 ≤ i → i ≤ rs.length → ∀ y ∈ P i, (W i).eval y = (W' i).eval y)
    {E : K[X]} (hE : ∀ x ∈ P 1, E.eval x = 0) (G : K[X]) {j : ℕ} (hj : j < rs.length)
    {y : K} (hy : y ∈ Q j) :
    (mrLayer rs c W' (G + mrShift rs c W W' E) j).eval y = (mrLayer rs c W G j).eval y := by
  rw [mrLayer_shift hrs c W W' E G hj.le, eval_add, eval_add, eval_finsetSum]
  have hsum : ∑ i ∈ Finset.Icc 1 rs.length,
      eval y (if j < i then (C (c (i - 1)) * (W i - W' i)).comp (X ^ mrSeg rs j i) else 0) =
        0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    obtain ⟨hi1, hi2⟩ := Finset.mem_Icc.mp hi
    split_ifs with hji
    · rw [eval_comp, eval_mul, eval_C, eval_pow, eval_X, eval_sub,
        hWW i hi1 hi2 _ (hQP j i hji hi2 y hy), sub_self, mul_zero]
    · exact eval_zero
  have hcorr : (mrLayer rs c 0 ((X - C (mrChal rs 0)) * E.comp (X ^ mrArity rs 0)) j).eval y =
      0 := by
    cases j with
    | zero =>
      have hy1 := hQP 0 1 (by omega) (by omega) y hy
      rw [mrSeg_succ_self] at hy1
      rw [mrLayer_zero, eval_mul, eval_comp, eval_pow, eval_X, hE _ hy1, mul_zero]
    | succ j =>
      rw [mrLayer_corr_succ c (foldPoly_X_sub_C_mul_comp hA _ E), eval_zero]
  rw [hsum, hcorr, add_zero, add_zero]

theorem mrLayer_shift_final {rs : List (ℕ × K)} (hrs : ∀ p ∈ rs, 0 < p.1)
    (hR : 0 < rs.length) (hA : 2 ≤ mrArity rs 0) (c : ℕ → K) (W W' : ℕ → K[X]) (E G : K[X]) :
    mrLayer rs c W' (G + mrShift rs c W W' E) rs.length = mrLayer rs c W G rs.length := by
  rw [mrLayer_shift hrs c W W' E G le_rfl]
  have hsum : ∑ i ∈ Finset.Icc 1 rs.length, (if rs.length < i then
      (C (c (i - 1)) * (W i - W' i)).comp (X ^ mrSeg rs rs.length i) else 0) = 0 :=
    Finset.sum_eq_zero fun i hi => ite_eq_right (by have := (Finset.mem_Icc.mp hi).2; omega)
  obtain ⟨R, hRe⟩ : ∃ R, rs.length = R + 1 := ⟨rs.length - 1, by omega⟩
  rw [hsum, hRe, mrLayer_corr_succ c (foldPoly_X_sub_C_mul_comp hA _ E), add_zero, add_zero]

/-- **The coupling.** Shifting `G` by `L` and replacing `W` by `W'` leaves the view unchanged. -/
theorem multiRollView_shift {rs : List (ℕ × K)} (hrs : ∀ p ∈ rs, 0 < p.1) (hR : 0 < rs.length)
    (hA : 2 ≤ mrArity rs 0) (c : ℕ → K) (Q : ℕ → Set K) (P : ℕ → Finset K)
    (hQP : ∀ j i, j < i → i ≤ rs.length → ∀ y ∈ Q j, y ^ mrSeg rs j i ∈ P i)
    (W W' : ℕ → K[X])
    (hWW : ∀ i, 1 ≤ i → i ≤ rs.length → ∀ y ∈ P i, (W i).eval y = (W' i).eval y)
    {E : K[X]} (hE : ∀ x ∈ P 1, E.eval x = 0) (G : K[X]) :
    multiRollView rs c Q P W' (G + mrShift rs c W W' E) = multiRollView rs c Q P W G := by
  refine Prod.ext (funext fun j => funext fun y => ?_)
    (Prod.ext (funext fun i => funext fun y => ?_) ?_)
  · exact eval_mrLayer_shift hrs hA c Q P hQP W W' hWW hE G j.2 y.2
  · exact (hWW ((i : ℕ) + 1) (by omega) (by omega) y.1 y.2).symm
  · exact mrLayer_shift_final hrs hR hA c W W' E G

/-! ### Interpolating the correction -/

/-- A polynomial vanishing on `S₁` with prescribed values `f ρ` at the points `ρ ^ A`,
`ρ ∈ R`. -/
theorem exists_interp_pow (S₁ R : Finset K) (A : ℕ) (f : K → K)
    (hinj : Set.InjOn (fun ρ => ρ ^ A) (R : Set K)) (hdisj : ∀ ρ ∈ R, ρ ^ A ∉ S₁) :
    ∃ E : K[X], E.natDegree ≤ R.card + S₁.card ∧ (∀ x ∈ S₁, E.eval x = 0) ∧
      ∀ ρ ∈ R, E.eval (ρ ^ A) = f ρ := by
  classical
  let r : K → K := fun x => if h : ∃ ρ ∈ R, ρ ^ A = x then f h.choose else 0
  let s : Finset K := R.image (fun ρ => ρ ^ A) ∪ S₁
  have hid : Set.InjOn (id : K → K) s := Set.injOn_id _
  refine ⟨Lagrange.interpolate s id r, ?_, ?_, ?_⟩
  · have hdeg := Lagrange.degree_interpolate_lt (r := r) hid
    have hcard : s.card ≤ R.card + S₁.card :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_right Finset.card_image_le _)
    exact natDegree_le_of_degree_le ((le_of_lt hdeg).trans (by exact_mod_cast hcard))
  · intro x hx
    have h := Lagrange.eval_interpolate_at_node r hid (Finset.mem_union_right _ hx)
    rw [id] at h
    rw [h]
    simp only [r]
    rw [dite_eq_right]
    rintro ⟨ρ, hρ, rfl⟩
    exact hdisj ρ hρ hx
  · intro ρ hρ
    have hmem : ρ ^ A ∈ s := Finset.mem_union_left _ (Finset.mem_image_of_mem _ hρ)
    have h := Lagrange.eval_interpolate_at_node r hid hmem
    have hex : ∃ ρ' ∈ R, ρ' ^ A = ρ ^ A := ⟨ρ, hρ, rfl⟩
    rw [id] at h
    rw [h]
    simp only [r]
    rw [dite_eq_left hex]
    congr 1
    exact hinj hex.choose_spec.1 hρ hex.choose_spec.2

/-- A nonzero polynomial with as many roots as its degree, all simple, divides every
polynomial vanishing at its roots. -/
theorem dvd_of_eval_roots {q L : K[X]} (hq : q ≠ 0) (hsplit : q.roots.card = q.natDegree)
    (hnodup : q.roots.Nodup) (hL : ∀ ρ ∈ q.roots, L.eval ρ = 0) : q ∣ L := by
  by_cases hL0 : L = 0
  · rw [hL0]
    exact dvd_zero _
  rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C hsplit]
  refine (IsUnit.mul_left_dvd (isUnit_C.mpr (isUnit_iff_ne_zero.mpr
    (leadingCoeff_ne_zero.mpr hq)))).mpr ?_
  exact (Multiset.prod_X_sub_C_dvd_iff_le_roots hL0 _).mpr
    ((Multiset.le_iff_subset hnodup).mpr fun ρ hρ => (mem_roots hL0).mpr (hL ρ hρ))

end Layers

/-! ### The conjugate factor over a finite field -/

section Conj

variable {F K : Type*} [Field F] [Field K] [Algebra F K] [FiniteDimensional F K]

theorem conjQuot_ne_zero (ζ : K) : conjQuot F ζ ≠ 0 := by
  intro h
  have h1 := map_minpoly_eq_mul_conjQuot F ζ
  rw [h, mul_zero, Polynomial.map_eq_zero_iff (algebraMap F K).injective] at h1
  exact minpoly.ne_zero (Algebra.IsIntegral.isIntegral ζ) h1

omit [FiniteDimensional F K] in
/-- Over a finite field, `conjQuot F ζ` divides `X ^ |K| - X`, hence splits with simple
roots. -/
theorem conjQuot_roots_card_nodup [Fintype K] (ζ : K) :
    (conjQuot F ζ).roots.card = (conjQuot F ζ).natDegree ∧ (conjQuot F ζ).roots.Nodup := by
  classical
  have hq : 1 < Fintype.card K := Fintype.one_lt_card
  have hne : (X ^ Fintype.card K - X : K[X]) ≠ 0 := Polynomial.X_pow_sub_X_ne_zero (R := K) hq
  have hdvd : conjQuot F ζ ∣ (X ^ Fintype.card K - X : K[X]) := by
    have h1 : minpoly F ζ ∣ (X ^ Fintype.card K - X : F[X]) :=
      minpoly.dvd F ζ (by simp [FiniteField.pow_card])
    have h2 := Polynomial.map_dvd (algebraMap F K) h1
    rw [map_minpoly_eq_mul_conjQuot, Polynomial.map_sub, Polynomial.map_pow, map_X] at h2
    exact (dvd_mul_left _ _).trans h2
  have hroots := FiniteField.roots_X_pow_card_sub_X K
  have hsplitq : Splits (X ^ Fintype.card K - X : K[X]) := by
    rw [splits_iff_card_roots, hroots, Polynomial.natDegree_X_pow_sub_X (R := K) hq]
    exact Finset.card_univ
  refine ⟨splits_iff_card_roots.mp (hsplitq.of_dvd hne hdvd),
    Multiset.nodup_of_le (roots.le_of_dvd hne hdvd) ?_⟩
  rw [hroots]
  exact Finset.univ.nodup

/-- `conjQuot F ζ` is coprime to `Π_i (X - xs i)` when `[F(ζ) : F] ≥ 2`. -/
theorem isCoprime_conjQuot_prod (ζ : K) {m : ℕ} (xs : Fin m → F)
    (hd : 2 ≤ (minpoly F ζ).natDegree) :
    IsCoprime (conjQuot F ζ) ((∏ i, (X - C (xs i))).map (algebraMap F K)) := by
  have hirr : Irreducible (minpoly F ζ) := minpoly.irreducible (Algebra.IsIntegral.isIntegral ζ)
  have hcop : IsCoprime (minpoly F ζ) (∏ i, (X - C (xs i))) := by
    refine IsCoprime.prod_right fun i _ => hirr.coprime_iff_not_dvd.mpr fun hdvd => ?_
    have := natDegree_le_of_dvd hdvd (X_sub_C_ne_zero (xs i))
    rw [natDegree_X_sub_C] at this
    omega
  have hmap := hcop.map (mapRingHom (algebraMap F K))
  rw [coe_mapRingHom, map_minpoly_eq_mul_conjQuot] at hmap
  exact hmap.of_mul_left_right

end Conj

/-! ### The simulation -/

section Simulation

theorem unifMass_comp_equiv_self {Ω α : Type*} [Fintype Ω] (f : Ω → α) (σ : Ω ≃ Ω) (y : α) :
    unifMass (f ∘ σ) y = unifMass f y := by
  unfold unifMass
  congr 1
  exact Fintype.sum_equiv σ _ _ fun _ => rfl

variable {F K : Type*} [Field F] [Field K] [Algebra F K] [FiniteDimensional F K]

/-- **Multi-height simulation.** For the top polynomial uniform on
`G₀ + maskQuot ζ xs · K[X]_{<e}` (`e = D - (d + m)`), the law of the view with roll-in
polynomials `W` equals the law with `W'` whenever `W_i = W'_i` on every opening set `P i`. -/
theorem multiRoll_simulation [Fintype K] {ζ : K} {m : ℕ} {xs : Fin m → F}
    (hxs : Function.Injective xs) (hζ : (minpoly F ζ).natDegree = finrank F K)
    (hd : 2 ≤ finrank F K) {rs : List (ℕ × K)} (hR : 0 < rs.length)
    (hrs : ∀ p ∈ rs, 0 < p.1) (hA : 2 ≤ mrArity rs 0) (c : ℕ → K) (Q : ℕ → Set K)
    (P : ℕ → Finset K)
    (hQP : ∀ j i, j < i → i ≤ rs.length → ∀ y ∈ Q j, y ^ mrSeg rs j i ∈ P i)
    (hxQ : ∀ k, algebraMap F K (xs k) ∈ Q 0)
    (hβ : (conjQuot F ζ).eval (mrChal rs 0) ≠ 0)
    (hinj : Set.InjOn (fun ρ => ρ ^ mrArity rs 0) {ρ | ρ ∈ (conjQuot F ζ).roots})
    (hdisj : ∀ ρ ∈ (conjQuot F ζ).roots, ρ ^ mrArity rs 0 ∉ P 1)
    {D : ℕ} (hD : finrank F K + m + 1 ≤ D)
    (hEdeg : mrArity rs 0 * (finrank F K - 1 + (P 1).card) + 1 < D - 1)
    (W W' : ℕ → K[X])
    (hW : ∀ i, 1 ≤ i → i ≤ rs.length → (W i).natDegree * mrSeg rs 0 i < D - 1)
    (hW' : ∀ i, 1 ≤ i → i ≤ rs.length → (W' i).natDegree * mrSeg rs 0 i < D - 1)
    (hWW : ∀ i, 1 ≤ i → i ≤ rs.length → ∀ y ∈ P i, (W i).eval y = (W' i).eval y)
    (G₀ : K[X])
    (v : ((j : Fin rs.length) → Q j → K) × ((i : Fin rs.length) → P ((i : ℕ) + 1) → K) ×
      K[X]) :
    unifMass (fun u : Fin (D - (finrank F K + m)) → K =>
        multiRollView rs c Q P W (G₀ + maskQuot ζ xs * polyOfFin u)) v =
      unifMass (fun u : Fin (D - (finrank F K + m)) → K =>
        multiRollView rs c Q P W' (G₀ + maskQuot ζ xs * polyOfFin u)) v := by
  classical
  set e := D - (finrank F K + m) with he
  set M' := maskQuot ζ xs with hM'
  set Rt := (conjQuot F ζ).roots.toFinset with hRt
  obtain ⟨hsplit, hnodup⟩ := conjQuot_roots_card_nodup (F := F) ζ
  have hinj' : Set.InjOn (fun ρ => ρ ^ mrArity rs 0) (Rt : Set K) := by
    rwa [hRt, Multiset.coe_toFinset]
  obtain ⟨E, hEd, hEP, hEρ⟩ := exists_interp_pow (P 1) Rt (mrArity rs 0)
    (fun ρ => -(mrLift rs c W W').eval ρ / (ρ - mrChal rs 0)) hinj'
    (fun ρ hρ => hdisj ρ (Multiset.mem_toFinset.mp hρ))
  set L := mrShift rs c W W' E with hL
  have hLx : ∀ k, L.eval (algebraMap F K (xs k)) = 0 := by
    intro k
    have h0 := eval_mrLayer_shift hrs hA c Q P hQP W W' hWW hEP 0 hR (hxQ k)
    rw [mrLayer_zero, mrLayer_zero, zero_add, eval_zero] at h0
    exact h0
  have hLρ : ∀ ρ ∈ (conjQuot F ζ).roots, L.eval ρ = 0 := by
    intro ρ hρ
    have hρβ : ρ - mrChal rs 0 ≠ 0 := sub_ne_zero.mpr fun h =>
      hβ (by rw [← h]; exact isRoot_of_mem_roots hρ)
    rw [hL, mrShift, eval_add, eval_mul, eval_comp, eval_pow, eval_X, eval_sub, eval_X, eval_C,
      hEρ ρ (Multiset.mem_toFinset.mpr hρ), mul_comm, div_mul_cancel₀ _ hρβ]
    ring
  have hdvdL : M' ∣ L := by
    rw [hM', maskQuot_eq_conjQuot_mul]
    exact (isCoprime_conjQuot_prod ζ xs (by omega)).mul_dvd
      (dvd_of_eval_roots (conjQuot_ne_zero ζ) hsplit hnodup hLρ) (map_prod_X_sub_C_dvd hxs hLx)
  have hLdeg : L.natDegree < D - 1 := by
    have h1 : (mrLift rs c W W').natDegree ≤ D - 1 - 1 := by
      refine natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
      obtain ⟨hi1, hi2⟩ := Finset.mem_Icc.mp hi
      have h1 := natDegree_comp_le (p := C (c (i - 1)) * (W i - W' i)) (q := X ^ mrSeg rs 0 i)
      rw [natDegree_X_pow] at h1
      have h2 : (C (c (i - 1)) * (W i - W' i)).natDegree ≤
          max (W i).natDegree (W' i).natDegree :=
        (natDegree_C_mul_le _ _).trans (natDegree_sub_le _ _)
      have h3 := Nat.mul_le_mul_right (mrSeg rs 0 i) h2
      have h4 : max (W i).natDegree (W' i).natDegree * mrSeg rs 0 i < D - 1 := by
        rcases le_total (W i).natDegree (W' i).natDegree with h | h
        · rw [max_eq_right h]
          exact hW' i hi1 hi2
        · rw [max_eq_left h]
          exact hW i hi1 hi2
      exact h1.trans (h3.trans (Nat.le_sub_one_of_lt h4))
    have hRt : Rt.card ≤ finrank F K - 1 := by
      have := card_roots' (conjQuot F ζ)
      rw [natDegree_conjQuot, hζ] at this
      exact (Multiset.toFinset_card_le _).trans this
    have hEB : E.natDegree * mrArity rs 0 ≤ mrArity rs 0 * (finrank F K - 1 + (P 1).card) :=
      (Nat.mul_le_mul_right _ (hEd.trans (Nat.add_le_add_right hRt _))).trans_eq
        (Nat.mul_comm _ _)
    have h2 : ((X - C (mrChal rs 0)) * E.comp (X ^ mrArity rs 0)).natDegree ≤
        1 + E.natDegree * mrArity rs 0 := by
      refine natDegree_mul_le.trans (Nat.add_le_add ?_ ?_)
      · rw [natDegree_X_sub_C]
      · exact natDegree_comp_le.trans_eq (by rw [natDegree_X_pow])
    rw [hL, mrShift]
    refine (natDegree_add_le _ _).trans_lt (max_lt ?_ ?_) <;> omega
  have hM'deg : M'.natDegree = finrank F K + m - 1 := natDegree_maskQuot xs hζ
  set T := L /ₘ M' with hT
  have hLT : L = M' * T := by
    have h := modByMonic_add_div L M'
    rw [(modByMonic_eq_zero_iff_dvd (maskQuot_monic ζ xs)).mpr hdvdL, zero_add] at h
    exact h.symm
  have hTdeg : T.degree < (e : ℕ) := by
    refine degree_lt_coe_of_natDegree_lt (by omega) ?_
    rw [hT, natDegree_divByMonic _ (maskQuot_monic ζ xs), hM'deg]
    omega
  set t : Fin e → K := fun k => T.coeff k.val with ht
  have htT : polyOfFin t = T := polyOfFin_coeff_eq hTdeg
  have hfun : (fun u : Fin e → K => multiRollView rs c Q P W (G₀ + M' * polyOfFin u)) =
      (fun u : Fin e → K => multiRollView rs c Q P W' (G₀ + M' * polyOfFin u)) ∘
        Equiv.addRight t := by
    funext u
    rw [Function.comp_apply, Equiv.coe_addRight, polyOfFin_add', htT, mul_add, ← add_assoc,
      ← hLT, hL, multiRollView_shift hrs hR hA c Q P hQP W W' hWW hEP]
  rw [hfun]
  exact unifMass_comp_equiv_self _ _ v

end Simulation

/-! ### The roll-in interface `RollSim` -/

section Interface

/-- The roll-in polynomials of the layers: layer `i = k + 1` rolls in `W_k(s_k · X)`. -/
noncomputable def mrRescale {K : Type*} [Field K] {R : ℕ} (s : Fin R → K) (Wf : Fin R → K[X]) :
    ℕ → K[X] :=
  fun i => if h : i - 1 < R then (Wf ⟨i - 1, h⟩).comp (C (s ⟨i - 1, h⟩) * X) else 0

variable {F K : Type} [Field F] [Field K] [Algebra F K] [FiniteDimensional F K]

/-- **`RollSim` for the multi-round view.** The view map
`V G Wf = multiRollView rs c Q P (mrRescale s Wf) G` has the roll-in simulation property for
the points `Pt k` at which the `k`-th roll-in polynomial is opened, provided every rescaled
opening position `s_k · y` (`y ∈ P (k + 1)`) is such a point. -/
theorem multiRoll_rollSim [Fintype K] {ζ : K} {m : ℕ} {xs : Fin m → F}
    (hxs : Function.Injective xs) (hζ : (minpoly F ζ).natDegree = finrank F K)
    (hd : 2 ≤ finrank F K) {R : ℕ} {rs : List (ℕ × K)} (hlen : rs.length = R) (hR : 0 < R)
    (hrs : ∀ p ∈ rs, 0 < p.1) (hA : 2 ≤ mrArity rs 0) (c : ℕ → K) (Q : ℕ → Set K)
    (P : ℕ → Finset K)
    (hQP : ∀ j i, j < i → i ≤ R → ∀ y ∈ Q j, y ^ mrSeg rs j i ∈ P i)
    (hxQ : ∀ k, algebraMap F K (xs k) ∈ Q 0)
    (hβ : (conjQuot F ζ).eval (mrChal rs 0) ≠ 0)
    (hinj : Set.InjOn (fun ρ => ρ ^ mrArity rs 0) {ρ | ρ ∈ (conjQuot F ζ).roots})
    (hdisj : ∀ ρ ∈ (conjQuot F ζ).roots, ρ ^ mrArity rs 0 ∉ P 1)
    {D : ℕ} (hD : finrank F K + m + 1 ≤ D)
    (hEdeg : mrArity rs 0 * (finrank F K - 1 + (P 1).card) + 1 < D - 1)
    (s : Fin R → K) (Pt : Fin R → Set K) (nW : Fin R → ℕ)
    (hPt : ∀ k : Fin R, ∀ y ∈ P ((k : ℕ) + 1), s k * y ∈ Pt k)
    (hnW : ∀ k : Fin R, (nW k - 1) * mrSeg rs 0 ((k : ℕ) + 1) < D - 1) :
    HidingHeights.RollSim (fun G Wf => multiRollView rs c Q P (mrRescale s Wf) G) Pt nW
      (maskQuot ζ xs) (D - (finrank F K + m)) := by
  unfold HidingHeights.RollSim
  intro G₀ Wf Wf' _ hWf hWf' hagree v
  subst hlen
  have hidx : ∀ i, 1 ≤ i → i ≤ rs.length → i - 1 < rs.length := fun i h1 h2 => by omega
  have hdeg : ∀ (V : Fin rs.length → K[X]), (∀ k, (V k).natDegree < nW k) →
      ∀ i, 1 ≤ i → i ≤ rs.length → (mrRescale s V i).natDegree * mrSeg rs 0 i < D - 1 := by
    intro V hV i h1 h2
    have hi : i - 1 < rs.length := hidx i h1 h2
    have hk : ((⟨i - 1, hi⟩ : Fin rs.length) : ℕ) + 1 = i := by
      show i - 1 + 1 = i
      omega
    have hc : ((V ⟨i - 1, hi⟩).comp (C (s ⟨i - 1, hi⟩) * X)).natDegree ≤
        (V ⟨i - 1, hi⟩).natDegree := by
      refine natDegree_comp_le.trans ?_
      have : (C (s ⟨i - 1, hi⟩) * X : K[X]).natDegree ≤ 1 :=
        (natDegree_C_mul_le _ _).trans natDegree_X_le
      exact (Nat.mul_le_mul_left _ this).trans_eq (mul_one _)
    have h3 : (V ⟨i - 1, hi⟩).natDegree ≤ nW ⟨i - 1, hi⟩ - 1 :=
      Nat.le_sub_one_of_lt (hV _)
    have h4 := hnW ⟨i - 1, hi⟩
    rw [hk] at h4
    simp only [mrRescale, dite_eq_left hi]
    exact (Nat.mul_le_mul_right _ (hc.trans h3)).trans_lt h4
  refine multiRoll_simulation hxs hζ hd hR hrs hA c Q P hQP hxQ hβ hinj hdisj hD hEdeg
    (mrRescale s Wf) (mrRescale s Wf') (hdeg Wf hWf) (hdeg Wf' hWf') ?_ G₀ v
  intro i h1 h2 y hy
  have hi : i - 1 < rs.length := hidx i h1 h2
  have hk : ((⟨i - 1, hi⟩ : Fin rs.length) : ℕ) + 1 = i := by
    show i - 1 + 1 = i
    omega
  have hy' : y ∈ P (((⟨i - 1, hi⟩ : Fin rs.length) : ℕ) + 1) := by rwa [hk]
  simp only [mrRescale, dite_eq_left hi, eval_comp, eval_mul, eval_C, eval_X]
  exact hagree _ _ (hPt _ y hy')

end Interface

end Cryptix.CertiFRI.Zk

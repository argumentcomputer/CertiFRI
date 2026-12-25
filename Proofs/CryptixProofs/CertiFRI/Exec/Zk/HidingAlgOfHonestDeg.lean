import CryptixProofs.CertiFRI.Exec.Zk.HidingAlgOfHonest

/-!
# The numerators fit the quotient, and the published sums

## The degree of a numerator

`numPolyM g Num f U` substitutes polynomials for the variables of a numerator (`subst`). For
`numOf`, the substituted row has columns of degree at most `dcol` (the columns `f` and the fixed
columns), selectors of degree at most `N - 1` and constant public values, and the boundary term
has degree at most `dm` (the masks `U`). The degree bounds of the masked check
(`natDegree_sweep_le_max`, `natDegree_logupValues_le_poly`) then bound every constraint value,
and so the numerator, by

  `(max groupSize 1 + 1) · max (maxNodeDeg dcol (N - 1) nodes) (max dcol (N - 1 + dm))`

(`natDegree_numPolyM_numOf_le`). With blinded columns (`dcol = 2 N - 1`) and masks of the mask
layer (`dm = 2 N_lm - 1`), `numDegOk_of_bound` gives `NumDegOk` when this is below
`(S + 1) · N` for every circuit, a check on the key alone.

## The published sums

The hiding verifier (`Cryptix/CertiFRI/Stark/VerifierZk.lean`) reads `n` intermediate lookup sums, one
leaving each active circuit, and a boundary mask of `(n - 1) · d` values: the sum leaving circuit
`p` is masked for `p + 1 < n`, and the sum leaving the last circuit is not masked and must be zero
(`residual proof == 0`). In the batch model the published sums are the masked ones, `P = n - 1`,
and the sum leaving the last circuit is `accAt A (n - 1) = 0`, as the verifier checks.
`hP_of_succ`: then every published sum enters a later circuit, the hypothesis `hP`. With `P ≥ n`
the sum `n - 1` would be published with a mask that no constraint removes, and the numerator of
the last circuit would read that mask on the boundary row: no witness meets `HHonest` for all
masks unless the lookup constraint of that row ignores its boundary term.
-/

namespace Cryptix.CertiFRI.Zk.WholeProof

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Exec.Stark
open Cryptix.CertiFRI.Zk.HidingHeights
open Polynomial

variable {n w S P R : ℕ}

/-! ## The published sums -/

/-- **With `P = n - 1` published sums every published sum enters a later circuit.** -/
theorem hP_of_succ (h : P + 1 = n) (p : Fin P) : p.val + 1 < n := by
  have := p.isLt
  omega

/-! ## Substituting polynomials -/

section Subst

/-- The substitution of the columns `f` (current and next at `g`) and the masks `U` for the
variables of a numerator. -/
noncomputable def subst (g : GoldilocksField) (f : Fin w → GoldilocksField[X])
    (U : Fin P × Fin 3 → GoldilocksField[X]) : NPoly w P →+* Fp3Model[X] :=
  MvPolynomial.eval (Sum.elim (Sum.elim (fun i => (f i).map (algebraMap GoldilocksField Fp3Model))
    (fun i => ((f i).map (algebraMap GoldilocksField Fp3Model)).comp
      (C (algebraMap GoldilocksField Fp3Model g) * X)))
    (fun l => (U l).map (algebraMap GoldilocksField Fp3Model)))

variable (g : GoldilocksField) (f : Fin w → GoldilocksField[X])
  (U : Fin P × Fin 3 → GoldilocksField[X])

theorem numPolyM_eq_subst (Num : NPoly w P) :
    HidingMulti.numPolyM g Num f U = subst g f U Num :=
  rfl

theorem subst_C (p : Fp3Model[X]) : subst g f U (MvPolynomial.C p) = p :=
  MvPolynomial.eval_C _

theorem subst_colVar (i : Fin w) :
    subst g f U (colVar i) = (f i).map (algebraMap GoldilocksField Fp3Model) :=
  MvPolynomial.eval_X _

theorem subst_nextVar (i : Fin w) :
    subst g f U (nextVar i) = ((f i).map (algebraMap GoldilocksField Fp3Model)).comp
      (C (algebraMap GoldilocksField Fp3Model g) * X) :=
  MvPolynomial.eval_X _

theorem subst_kC (a : Fp3Model) : subst g f U (kC a) = C a :=
  subst_C g f U _

/-- A read of an array whose entries have degree at most `B`. -/
theorem natDegree_getD_le {a : Array Fp3Model[X]} {B : ℕ} (h : ∀ x ∈ a, x.natDegree ≤ B)
    (i : ℕ) : (a.getD i 0).natDegree ≤ B := by
  rw [Array.getD_eq_getD_getElem?]
  by_cases hi : i < a.size
  · rw [Array.getElem?_eq_getElem hi, Option.getD_some]
    exact h _ (Array.getElem_mem hi)
  · rw [Array.getElem?_eq_none (by omega), Option.getD_none, natDegree_zero]
    exact Nat.zero_le _

theorem natDegree_mapK_le {p : GoldilocksField[X]} {B : ℕ} (h : p.natDegree ≤ B) :
    (p.map (algebraMap GoldilocksField Fp3Model)).natDegree ≤ B :=
  Polynomial.natDegree_map_le.trans h

theorem natDegree_comp_le' {p : Fp3Model[X]} {B : ℕ} (a : Fp3Model) (h : p.natDegree ≤ B) :
    (p.comp (C a * X)).natDegree ≤ B :=
  natDegree_comp_le.trans
    ((Nat.mul_le_mul h ((natDegree_C_mul_le a X).trans natDegree_X_le)).trans
      (Nat.mul_one B).le)

/-- **The substituted row** has columns of degree at most `dcol`, selectors of degree at most
`N - 1` and constant public values. -/
theorem rowDegLE_subst (circ : Circuit Goldilocks) (k : ℕ) (cl : ColLayout w)
    (fixed : ℕ → Fp3Model[X]) (β γ acc0 : Fp3Model) (A : Fin P → Fp3Model) (pos : ℕ)
    {dcol : ℕ} (hf : ∀ i, (f i).natDegree ≤ dcol) (hfix : ∀ j, (fixed j).natDegree ≤ dcol) :
    RowDegLE (mapRow (subst g f U)
      (numRow circ (algebraMap GoldilocksField Fp3Model (twoAdicGen k)) (2 ^ k) cl fixed
        (numPublics β γ acc0 A pos))) dcol (2 ^ k - 1) where
  preprocessed := natDegree_getD_le fun x hx => by
    simp only [mapRow, numRow, Array.map_ofFn, Array.mem_ofFn, Function.comp_apply,
      subst_C] at hx
    obtain ⟨j, rfl⟩ := hx
    exact hfix _
  preprocessedNext := natDegree_getD_le fun x hx => by
    simp only [mapRow, numRow, Array.map_ofFn, Array.mem_ofFn, Function.comp_apply,
      subst_C] at hx
    obtain ⟨j, rfl⟩ := hx
    exact natDegree_comp_le' _ (hfix _)
  main := natDegree_getD_le fun x hx => by
    simp only [mapRow, numRow, List.map_toArray, List.map_map, List.mem_toArray, List.mem_map,
      Function.comp_apply, subst_colVar] at hx
    obtain ⟨i, -, rfl⟩ := hx
    exact natDegree_mapK_le (hf i)
  mainNext := natDegree_getD_le fun x hx => by
    simp only [mapRow, numRow, List.map_toArray, List.map_map, List.mem_toArray, List.mem_map,
      Function.comp_apply, subst_nextVar] at hx
    obtain ⟨i, -, rfl⟩ := hx
    exact natDegree_comp_le' _ (natDegree_mapK_le (hf i))
  stage2 := natDegree_getD_le fun x hx => by
    simp only [mapRow, numRow, List.map_toArray, List.map_map, List.mem_toArray, List.mem_map,
      Function.comp_apply, subst_colVar] at hx
    obtain ⟨i, -, rfl⟩ := hx
    exact natDegree_mapK_le (hf i)
  stage2Next := natDegree_getD_le fun x hx => by
    simp only [mapRow, numRow, List.map_toArray, List.map_map, List.mem_toArray, List.mem_map,
      Function.comp_apply, subst_nextVar] at hx
    obtain ⟨i, -, rfl⟩ := hx
    exact natDegree_comp_le' _ (natDegree_mapK_le (hf i))
  publics := fun i => Nat.le_zero.mp (natDegree_getD_le (fun x hx => by
    simp only [mapRow, numRow, numPublics, List.map_toArray, List.map_map, List.mem_toArray,
      List.mem_map, Function.comp_apply, subst_kC] at hx
    obtain ⟨a, -, rfl⟩ := hx
    exact (natDegree_C a).le) i)
  isFirstRow := by
    simp only [mapRow, numRow, subst_C]
    exact natDegree_sum_le_of_forall_le _ _ fun i hi =>
      (natDegree_X_pow_le i).trans (Nat.le_sub_one_of_lt (Finset.mem_range.mp hi))
  isLastRow := by
    simp only [mapRow, numRow, subst_C]
    refine (natDegree_C_mul_le _ _).trans (natDegree_sum_le_of_forall_le _ _ fun i hi => ?_)
    refine natDegree_pow_le.trans ((Nat.mul_le_mul_left i
      ((natDegree_C_mul_le _ X).trans natDegree_X_le)).trans ?_)
    rw [Nat.mul_one]
    exact Nat.le_sub_one_of_lt (Finset.mem_range.mp hi)
  isTransition := by
    simp only [mapRow, numRow, subst_C]
    exact natDegree_X_sub_C_le _

/-- A substituted mask variable has the degree of its mask. -/
theorem natDegree_subst_maskVar_le {dm : ℕ} (hU : ∀ l, (U l).natDegree ≤ dm) (p : ℕ)
    (j : Fin 3) : (subst g f U (maskVar p j)).natDegree ≤ dm := by
  unfold maskVar
  split
  · simp only [subst, MvPolynomial.eval_X, Sum.elim_inr]
    exact natDegree_mapK_le (hU _)
  · rw [map_zero, natDegree_zero]
    exact Nat.zero_le _

/-- **The substituted boundary term** has degree at most that of the masks. -/
theorem natDegree_subst_numDelta_le {dm : ℕ} (hU : ∀ l, (U l).natDegree ≤ dm)
    (masked : Bool) (k pos n : ℕ) (g' : Fp3Model) (β γ acc0 : Fp3Model) (A : Fin P → Fp3Model)
    (i : ℕ) :
    (((numDelta masked k pos n g' (numPublics (w := w) β γ acc0 A pos)).map
      (subst g f U)).getD i 0).natDegree ≤ dm := by
  refine natDegree_getD_le (fun x hx => ?_) i
  simp only [numDelta, Array.map_ofFn, Array.mem_ofFn, Function.comp_apply] at hx
  obtain ⟨j, rfl⟩ := hx
  have hp : ∀ m, (subst g f U ((numPublics (w := w) β γ acc0 A pos).getD m 0)).natDegree = 0 :=
    fun m => by
      rw [← getD_map_hom]
      exact Nat.le_zero.mp (natDegree_getD_le (fun x hx => by
        simp only [numPublics, List.map_toArray, List.map_map, List.mem_toArray, List.mem_map,
          Function.comp_apply, subst_kC] at hx
        obtain ⟨a, -, rfl⟩ := hx
        exact (natDegree_C a).le) m)
  have hm : ∀ (q : Prop) [Decidable q] (p : ℕ),
      (subst g f U (if q then maskVar p j else 0)).natDegree ≤ dm := fun q _ p => by
    split
    · exact natDegree_subst_maskVar_le g f U hU p j
    · rw [map_zero, natDegree_zero]
      exact Nat.zero_le _
  split
  · rw [map_mul, subst_kC]
    refine (natDegree_mul_C_le _ _).trans ?_
    rw [map_add, map_sub, map_sub]
    refine (natDegree_add_le _ _).trans (max_le ((natDegree_sub_le _ _).trans (max_le
      ((natDegree_sub_le _ _).trans (max_le ?_ ?_)) (hm _ _))) (hm _ _))
    · rw [hp]; exact Nat.zero_le _
    · rw [hp]; exact Nat.zero_le _
  · rw [map_mul, subst_kC]
    refine (natDegree_mul_C_le _ _).trans ?_
    rw [map_sub]
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · rw [hp]; exact Nat.zero_le _
    · rw [hp]; exact Nat.zero_le _

/-- A fold with a constant has the degree of its values. -/
theorem natDegree_foldAlpha_C_le (α : Fp3Model) (vals : Array Fp3Model[X]) {B : ℕ}
    (h : ∀ i, (vals.getD i 0).natDegree ≤ B) : (foldAlpha (C α) vals).natDegree ≤ B := by
  rw [foldAlpha_eq_sum]
  refine natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
  rw [← C_pow]
  exact (natDegree_mul_C_le _ _).trans (h i)

/-- **The degree of a substituted numerator.** -/
theorem natDegree_numPolyM_numOf_le (circ : Circuit Goldilocks) (k pos n : ℕ)
    (cl : ColLayout w) (fixed : ℕ → Fp3Model[X]) (β γ α acc0 : Fp3Model)
    (A : Fin P → Fp3Model) {dcol dm : ℕ} (hf : ∀ i, (f i).natDegree ≤ dcol)
    (hfix : ∀ j, (fixed j).natDegree ≤ dcol) (hU : ∀ l, (U l).natDegree ≤ dm) :
    (HidingMulti.numPolyM g (numOf circ k pos n cl fixed β γ α acc0 A) f U).natDegree ≤
      (max circ.lookupGroupSize 1 + 1) *
        max (maxNodeDeg dcol (2 ^ k - 1) circ.graph.nodes) (max dcol (2 ^ k - 1 + dm)) := by
  rw [numPolyM_eq_subst, numOf_eq_fold, map_foldAlpha, subst_kC]
  refine natDegree_foldAlpha_C_le _ _ fun i => ?_
  rw [map_constraintValsSel]
  have hrow := rowDegLE_subst g f U circ k cl fixed β γ acc0 A pos hf hfix
  have hι : ∀ a, (subst g f U (numConst (w := w) (P := P) a)).natDegree = 0 := fun a => by
    rw [numConst, subst_kC, natDegree_C]
  have hbuf := natDegree_sweep_le_max _ hι circ.graph.nodes hrow
  have hcol : dcol ≤ max (maxNodeDeg dcol (2 ^ k - 1) circ.graph.nodes)
      (max dcol (2 ^ k - 1 + dm)) := (le_max_left _ _).trans (le_max_right _ _)
  have hsum : 2 ^ k - 1 + dm ≤ max (maxNodeDeg dcol (2 ^ k - 1) circ.graph.nodes)
      (max dcol (2 ^ k - 1 + dm)) := (le_max_right _ _).trans (le_max_right _ _)
  by_cases hi : i < circ.graph.zeros.size
  · rw [getD_constraintValsSel_zero _ _ _ _ _ _ _ hi]
    exact (hbuf _).trans ((le_max_left _ _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hi)
    rw [getD_constraintValsSel_logup]
    have hsel : (subst g f U (if decide (1 < n) then
        (numRow circ (algebraMap GoldilocksField Fp3Model (twoAdicGen k)) (2 ^ k) cl fixed
          (numPublics β γ acc0 A pos)).isFirstRow
      else (numRow circ (algebraMap GoldilocksField Fp3Model (twoAdicGen k)) (2 ^ k) cl fixed
          (numPublics β γ acc0 A pos)).isLastRow)).natDegree ≤ 2 ^ k - 1 := by
      split
      · exact hrow.isFirstRow
      · exact hrow.isLastRow
    refine natDegree_logupValues_le_poly 3 _ _ _ _ _ _ _ _ _ _ (2 ^ k - 1) dm
      (fun m => ?_) hrow.publics (natDegree_subst_numDelta_le g f U hU _ k pos n _ β γ acc0 A)
      (fun m => (hbuf m).trans (le_max_left _ _)) (fun m => (hrow.stage2 m).trans hcol)
      (fun m => (hrow.stage2Next m).trans hcol) hsel ((Nat.le_add_right _ _).trans hsum) hsum j
    exact Nat.le_zero.mp (natDegree_getD_le (fun x hx => by
      simp only [numTable, Array.map_map, Array.mem_map, Function.comp_apply, subst_kC] at hx
      obtain ⟨e, -, rfl⟩ := hx
      exact (natDegree_C _).le) m)

end Subst

/-! ## `NumDegOk` from the key -/

/-- **The numerators fit the quotient** when, for every circuit of log height `k`, the degree
bound with blinded columns (`2 · 2 ^ k - 1`) and masks of the mask layer is below `(S + 1) · 2 ^ k`,
and the fixed columns have degree below twice the trace height. -/
theorem numDegOk_of_bound (sh : HShape n R) (D : NumData n w)
    (hk : ∀ c, D.k c = sh.logN (sh.lay c))
    (hfix : ∀ c j, (D.fixed c j).natDegree ≤ 2 * 2 ^ D.k c - 1)
    (hb : ∀ c, (max (D.circ c).lookupGroupSize 1 + 1) *
      max (maxNodeDeg (2 * 2 ^ D.k c - 1) (2 ^ D.k c - 1) (D.circ c).graph.nodes)
        (max (2 * 2 ^ D.k c - 1) (2 ^ D.k c - 1 + (2 * 2 ^ sh.logN sh.lm - 1))) <
      (S + 1) * 2 ^ D.k c)
    (β γ α acc0 : Fp3Model) :
    NumDegOk (sh.circuit (S := S) (numAtOf (P := P) D β γ α acc0)) := by
  intro c A f U hf hU
  have hN : (sh.circuit (S := S) (numAtOf (P := P) D β γ α acc0)).N
      ((sh.circuit (S := S) (numAtOf (P := P) D β γ α acc0)).lay c) = 2 ^ D.k c := by
    rw [hk c]; rfl
  rw [hN] at hf ⊢
  have hlm : (sh.circuit (S := S) (numAtOf (P := P) D β γ α acc0)).N
      (sh.circuit (S := S) (numAtOf (P := P) D β γ α acc0)).lm = 2 ^ sh.logN sh.lm := rfl
  rw [hlm] at hU
  have hg : (sh.circuit (S := S) (numAtOf (P := P) D β γ α acc0)).g
      ((sh.circuit (S := S) (numAtOf (P := P) D β γ α acc0)).lay c) = twoAdicGen (D.k c) := by
    rw [hk c]; rfl
  rw [hg]
  exact (natDegree_numPolyM_numOf_le _ _ _ (D.circ c) (D.k c) c.val n (D.cl c) (D.fixed c)
    β γ α acc0 A (fun i => Nat.le_sub_one_of_lt (hf i)) (hfix c)
    (fun l => Nat.le_sub_one_of_lt (hU l))).trans_lt (hb c)

end Cryptix.CertiFRI.Zk.WholeProof

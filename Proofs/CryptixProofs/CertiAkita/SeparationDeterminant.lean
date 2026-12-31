import CryptixProofs.CertiAkita.SeparationRemainder

/-!
# Injectivity for every nonzero signed difference in the paired support

The permutation expansion bounds the integer determinant by 64! · 4^64.
A nontrivial kernel modulo the pinned prime would force divisibility by
the fourth power of the prime, which exceeds the bound. No assumption
about invertibility of general ring elements is needed.
-/

noncomputable section
namespace Cryptix.CertiAkita.Separation

open Matrix Fp128

theorem four_rows (A : Matrix Idx Idx ℤ)
    (h : ∀ i j, i.val < 4 → (q:ℤ) ∣ A i j) : (q:ℤ)^4 ∣ A.det := by
  let v := fun i : Idx => if i.val < 4 then (q:ℤ) else 1
  have count : (Finset.univ.filter (fun i : Idx => i.val < 4)).card = 4 := by decide +kernel
  have prod : ∏ i, v i = (q:ℤ)^4 := by
    unfold v
    rw [←Finset.prod_filter,Finset.prod_const,count]
  rw [←Matrix.det_transpose,Matrix.det_apply']
  apply Finset.dvd_sum
  intro σ _
  refine dvd_mul_of_dvd_right ?_ _
  rw [←prod]
  refine Finset.prod_dvd_prod_of_dvd _ _ fun i _ => ?_
  rw [Matrix.transpose_apply]
  unfold v
  split
  · next lo => exact h i _ lo
  · exact one_dvd _

theorem divisor {a : Idx → ℤ} {v : Idx → K}
    (hv : v ≠ 0) (zero : shift (residue a) *ᵥ v = 0) :
    (q:ℤ)^4 ∣ (shift a).det := by
  obtain ⟨p,hm,hd,cols⟩ := factor hv zero
  have d := four_rows _ (row_dvd hm hd cols)
  rwa [Matrix.det_mul,det_lift,one_mul] at d

private theorem sign_abs (z : ℤˣ) : |(z:ℤ)| = 1 := by
  rcases Int.units_eq_one_or z with rfl | rfl <;> simp

theorem estimate (A : Matrix Idx Idx ℤ) (h : ∀ i j, |A i j| ≤ 4) :
    |A.det| ≤ Nat.factorial 64 * (4:ℤ)^64 := by
  rw [Matrix.det_apply']
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  have term (σ : Equiv.Perm Idx) :
      |((Equiv.Perm.sign σ : ℤˣ) : ℤ) * ∏ i, A (σ i) i| ≤ 4^64 := by
    rw [abs_mul,sign_abs,one_mul,Finset.abs_prod]
    calc
      _ ≤ ∏ _ : Idx, (4:ℤ) := Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => h _ i
      _ = _ := by rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  simp only [Int.cast_id]
  refine (Finset.sum_le_sum (fun σ _ => term σ)).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul]

theorem numerical : Nat.factorial 64 * (4:ℤ)^64 < (q:ℤ)^4 := by decide +kernel

theorem cancel {a : Idx → ℤ} (ha : a ≠ 0) (small : ∀ i, |a i| ≤ 4)
    {v : Idx → K} (zero : shift (residue a) *ᵥ v = 0) : v = 0 := by
  by_contra hv
  have bound : |(shift a).det| ≤ Nat.factorial 64 * (4:ℤ)^64 := by
    apply estimate
    intro i j
    rw [shift,Matrix.of_apply]
    split
    · exact small _
    · rw [abs_neg]; exact small _
  exact (bound.trans_lt numerical).not_ge
    (Int.le_of_dvd (abs_pos.mpr (nonsingular ha)) ((dvd_abs ..).mpr (divisor hv zero)))

end Cryptix.CertiAkita.Separation

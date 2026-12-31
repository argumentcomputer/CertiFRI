import CryptixProofs.CertiAkita.ShellAdvantageFresh
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# A product inequality for one neighbor per index

The linear bound used below is the arithmetic-geometric mean inequality
for a product and its reciprocal factors, allowing fewer than k live
indices. An additive offset in each coordinate accounts for excluded
slots. The inequalities are finite and do not require independence
between the conditional acceptance averages.
-/

noncomputable section
namespace Cryptix.CertiAkita.Shallow.ShellAdvantage

variable {m k : ℕ}

/-- A linear minorant using reciprocals. Missing factors are padded
by one. The parameter t is chosen after averaging. -/
theorem reciprocal (r : Fin m → ℝ) (pos : ∀ i, 0 < r i)
    (width : m ≤ k) {t : ℝ} (ht : 0 < t) :
    (k+1:ℝ) * t^k ≤ (∏ i, r i) + t^(k+1) * ((k:ℝ) - m + ∑ i, (r i)⁻¹) := by
  have prodPos : 0 < ∏ i, r i := Finset.prod_pos fun i _ => pos i
  have first := Real.log_le_sub_one_of_pos (div_pos prodPos (pow_pos ht k))
  rw [Real.log_div prodPos.ne' (pow_pos ht k).ne',Real.log_prod (fun i _ => (pos i).ne'),
    Real.log_pow] at first
  have next := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Real.log_le_sub_one_of_pos (div_pos ht (pos i))
  simp only [Real.log_div ht.ne' (pos _).ne',Finset.sum_sub_distrib,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at next
  have padding := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos ht)
    (sub_nonneg.mpr (Nat.cast_le.mpr width))
  have sum : (∑ i, t / r i) = t * ∑ i, (r i)⁻¹ := by
    simp only [div_eq_mul_inv,Finset.mul_sum]
  rw [sum] at next
  have h : (k+1:ℝ) - t * ((k:ℝ)-m + ∑ i, (r i)⁻¹) ≤ (∏ i, r i) / t^k := by
    linarith only [first,next,padding]
  rw [le_div_iff₀ (pow_pos ht k)] at h
  rw [pow_succ]
  linarith only [h]

private theorem union {ι : Type} (x : ι → ℝ) (valid : ∀ i, 0 ≤ x i ∧ x i ≤ 1)
    (s : Finset ι) : 1 - ∏ i ∈ s, x i ≤ ∑ i ∈ s, (1 - x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.sum_insert hi]
    have le := Finset.prod_le_one₀ (s := s) (f := x)
      (fun j _ => (valid j).1) (fun j _ => (valid j).2)
    have dec := mul_nonneg (sub_nonneg.mpr (valid i).2) (sub_nonneg.mpr le)
    linarith only [ih,dec]

private theorem offset {δ C B T P v : ℝ}
    (pc : 0 ≤ C) (pb : 0 ≤ B) (pt : 0 ≤ T)
    (small : 0 ≤ v ∧ v ≤ 1) (adjust : 1-v ≤ δ*T) (major : C ≤ P+B*T) :
    C ≤ P*v + (C*δ+B)*T := by
  have u := mul_le_mul_of_nonneg_left adjust pc
  have a := mul_le_mul_of_nonneg_right major small.1
  have b := mul_le_of_le_one_right (mul_nonneg pb pt) small.2
  linarith only [u,a,b]

/-- The slot loss appears linearly, including for a zero observed
neighbor chance. -/
theorem shifted (c : Fin m → ℝ) (nonneg : ∀ i, 0 ≤ c i)
    {δ t : ℝ} (pos : 0 < δ) (ht : 0 < t) (width : m ≤ k) :
    (k+1:ℝ) * t^k ≤ (∏ i, c i) +
      ((k+1:ℝ)*t^k*δ + t^(k+1)) * ((k:ℝ) - m + ∑ i, (c i + δ)⁻¹) := by
  let r := fun i => c i + δ
  let x := fun i => c i / r i
  have live (i) : 0 < r i := add_pos_of_nonneg_of_pos (nonneg i) pos
  have valid (i) : 0 ≤ x i ∧ x i ≤ 1 :=
    ⟨div_nonneg (nonneg i) (live i).le,
      (div_le_one (live i)).mpr (le_add_of_nonneg_right pos.le)⟩
  have same (i) : 1 - x i = δ * (r i)⁻¹ := by
    rw [←div_eq_mul_inv]
    change 1 - c i / r i = _
    rw [one_sub_div (live i).ne']
    simp [r]
  have out : (∏ i, c i) = (∏ i, r i) * ∏ i, x i := by
    rw [←Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun i _ => (mul_div_cancel₀ _ (live i).ne').symm)
  have pad : 0 ≤ (k:ℝ) - m := sub_nonneg.mpr (Nat.cast_le.mpr width)
  have nn : 0 ≤ ∑ i, (r i)⁻¹ :=
    Finset.sum_nonneg fun i _ => (inv_pos.mpr (live i)).le
  have lost := union x valid Finset.univ
  simp only [same,←Finset.mul_sum] at lost
  rw [out]
  refine offset (by positivity) (by positivity) (add_nonneg pad nn) ⟨?_,?_⟩ ?_
    (reciprocal r live width ht)
  · exact Finset.prod_nonneg fun i _ => (valid i).1
  · exact Finset.prod_le_one₀ (fun i _ => (valid i).1) (fun i _ => (valid i).2)
  · exact lost.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left pad) pos.le)

end Cryptix.CertiAkita.Shallow.ShellAdvantage

import CryptixProofs.CertiAkita.TaggedImagesRate
import CryptixProofs.CertiAkita.RowRoots
import CryptixProofs.CertiAkita.ColumnUniform

/-!
# False agreements at the image-binding draw

The table is fixed before drawing the scalar and the two vectors.
An invalid mapped digit can disappear under multilinear evaluation.
A wrong row can also agree at the sampled scalar or survive as a
disagreement that disappears when the rows are batched. The first
disagreeing row can be chosen before the draw, so there is only one
cubic root count.
-/

namespace Cryptix.CertiAkita.OracleReplay.Tagged

open Cryptix.CertiFRI.Oracle

private theorem first_rate {A B : Type} [Fintype A] [Fintype B] {P : A → Prop} {ε : ℝ}
    (h : FractionLE P ε) : FractionLE (fun u : A × B => P u.1) ε := by
  obtain ⟨s, hs, mem⟩ := h
  refine ⟨s ×ˢ Finset.univ, ?_, fun u hu =>
    Finset.mem_product.mpr ⟨mem _ hu, Finset.mem_univ _⟩⟩
  rw [Finset.card_product, Finset.card_univ, Fintype.card_prod, Nat.cast_mul,
    Nat.cast_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg _)

/-- Uniform averaging over the first coordinate preserves a bound
that holds for every fixed choice of that coordinate. -/
private theorem product_rate {A B : Type} [Fintype A] [Fintype B] {P : A × B → Prop} {ε : ℝ}
    (each : ∀ a, FractionLE (fun b => P (a,b)) ε) : FractionLE P ε := by
  classical
  rw [fractionLE_iff_card_filter, ← Finset.sum_boole, Fintype.sum_prod_type]
  refine (Finset.sum_le_sum (fun a _ => (each a).sum_ite_le)).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod, Nat.cast_mul,
    mul_left_comm]

variable {q : ℕ} [NeZero q]

def imageHit (p : Params q) (cm op : R q) (r : Point q) (v : Fin q)
    (c : ℕ → R q) (w : ℕ → Fin q) (y : Word) : Prop :=
  let u := imageCoins q (p.tail+2) y
  fitsDraw q (p.tail+7) y.2 = true ∧
    (((∃ i < 2^(p.tail+2), mapped (w i) * (mapped (w i)-2) ≠ 0) ∧
      mle (List.ofFn u.2.1) (fun i => mapped (w i) * (mapped (w i)-2)) = 0) ∨
    ((∃ j < 9, ∃ a, p.row r c a j w ≠ Params.target cm op v a j) ∧
      p.batch r c u.1 (List.ofFn u.2.2) w = mle (List.ofFn u.2.2) (Params.target cm op v u.1)))

private theorem mle_rate (hq : Nat.Prime q) (n : ℕ) (f g : ℕ → Fin q) :
    FractionLE (fun s : Fin n → Fin q =>
      (∃ i < 2^n, f i ≠ g i) ∧ mle (List.ofFn s) f = mle (List.ofFn s) g) ((n : ℝ) / q) := by
  have field (a b : Fin q) (h : a * b = 0) : a = 0 ∨ b = 0 := by
    have hd : q ∣ a.val * b.val := Nat.dvd_of_mod_eq_zero (congrArg Fin.val h)
    rcases hq.dvd_mul.mp hd with ha | hb
    · exact Or.inl (Fin.ext (Nat.eq_zero_of_dvd_of_lt ha a.isLt))
    · exact Or.inr (Fin.ext (Nat.eq_zero_of_dvd_of_lt hb b.isLt))
  refine (ColumnBatch.uniformHit_rate field [] n f g).mono_left ?_
  rintro s ⟨⟨i, hi, diff⟩, agree⟩
  refine ⟨⟨i, hi, ?_⟩, agree⟩
  simpa only [ColumnBatch.targets, List.length_nil, pow_zero, Nat.one_mul, mle, Nat.add_zero]
    using diff

private theorem range_rate (hq : Nat.Prime q) (n : ℕ) (f : ℕ → Fin q) :
    FractionLE (fun u : ImageCoins q n =>
      (∃ i < 2^n, f i ≠ 0) ∧ mle (List.ofFn u.2.1) f = 0) ((n : ℝ) / q) := by
  apply product_rate
  intro _
  apply first_rate (P := fun s : Fin n → Fin q =>
    (∃ i < 2^n, f i ≠ 0) ∧ mle (List.ofFn s) f = 0)
  refine (mle_rate hq n f (fun _ => 0)).mono_left ?_
  rintro s ⟨diff, zero⟩
  have hz : mle (List.ofFn s) (fun _ => 0) = 0 :=
    (linear_mle _ (fun i x => x i) (fun _ _ _ _ => rfl)).zero
  exact ⟨diff, zero.trans hz.symm⟩

private theorem rows_rate (hq : Nat.Prime q) (p : Params q) (cm op : R q) (r : Point q)
    (v : Fin q) (c : ℕ → R q) (w : ℕ → Fin q) :
    FractionLE (fun u : ImageCoins q (p.tail+2) =>
      (∃ j < 9, ∃ a, p.row r c a j w ≠ Params.target cm op v a j) ∧
      p.batch r c u.1 (List.ofFn u.2.2) w = mle (List.ofFn u.2.2) (Params.target cm op v u.1))
      (3 / (q : ℝ) + 4 / q) := by
  by_cases bad : ∃ j < 9, ∃ a, p.row r c a j w ≠ Params.target cm op v a j
  · obtain ⟨j, hj, a, diff⟩ := bad
    let same := fun b => p.row r c b j w = Params.target cm op v b j
    have early : FractionLE (fun u : ImageCoins q (p.tail+2) => same u.1) (3 / (q : ℝ)) := by
      apply first_rate
      rw [fractionLE_iff_card_filter, Fintype.card_fin,
        div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne q))]
      exact_mod_cast Params.row_roots hq p cm op r v c w j hj a diff
    have late : FractionLE (fun u : ImageCoins q (p.tail+2) =>
        ¬ same u.1 ∧ p.batch r c u.1 (List.ofFn u.2.2) w =
          mle (List.ofFn u.2.2) (Params.target cm op v u.1)) (4 / (q : ℝ)) := by
      apply product_rate
      intro b
      apply product_rate
      intro _
      have rate := mle_rate hq 4 (fun i => p.row r c b i w) (Params.target cm op v b)
      rw [Nat.cast_ofNat] at rate
      exact rate.mono_left fun s h => ⟨⟨j, by omega, h.1⟩, h.2⟩
    refine (early.or late).mono_left ?_
    intro u hu
    by_cases he : same u.1
    · exact .inl he
    · exact .inr ⟨he, hu.2⟩
  · exact (FractionLE.false.mono_left (fun _ h => bad h.1)).mono_right (by positivity)

/-- The image-binding draw pays for the range MLE, one cubic row and
the four row coordinates. The rejection tail adds no accepting mass. -/
theorem imageHit_rate (hq : Nat.Prime q) (p : Params q) (cm op : R q) (r : Point q)
    (v : Fin q) (c : ℕ → R q) (w : ℕ → Fin q) :
    FractionLE (imageHit p cm op r v c w) (((p.tail : ℝ)+9) / q) := by
  have range := range_rate hq (p.tail+2) (fun i => mapped (w i) * (mapped (w i)-2))
  have rows := rows_rate hq p cm op r v c w
  have budget : (↑(p.tail+2 : ℕ) : ℝ) / q + (3 / (q : ℝ) + 4 / q) =
      ((p.tail : ℝ)+9) / q := by push_cast; ring
  rw [← budget]
  exact image_rate _ (range.or rows)

end Cryptix.CertiAkita.OracleReplay.Tagged

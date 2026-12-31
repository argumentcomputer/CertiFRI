import CryptixProofs.CertiAkita.SeparationMatrix

/-!
# A dimension-independent column bound for the signed shell

The determinant expansion selects a distinct row from each column.
Dropping that restriction after taking absolute values gives a product
of column sums. In the negacyclic multiplication matrix every column
has the same absolute sum, including the coefficients that wrap.
-/

namespace Cryptix.CertiAkita.Separation

private theorem unit_abs (z : ℤˣ) : |(z : ℤ)| = 1 := by
  rcases Int.units_eq_one_or z with rfl | rfl <;> simp

theorem det_column_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℤ) :
    |A.det| ≤ ∏ j, ∑ i, |A i j| := by
  let rows : Equiv.Perm ι ↪ (ι → ι) :=
    ⟨fun σ => σ,fun _ _ eq => Equiv.ext (congrFun eq)⟩
  let weight := fun f : ι → ι => ∏ j, |A (f j) j|
  rw [Matrix.det_apply',Fintype.prod_sum (κ := fun _ : ι => ι) (fun j i => |A i j|)]
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  calc
    _ = ∑ f ∈ Finset.univ.map rows, weight f := by
      rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [abs_mul,Int.cast_id,unit_abs,one_mul,Finset.abs_prod]
      rfl
    _ ≤ ∑ f, weight f :=
      Finset.sum_le_univ_sum_of_nonneg fun _ =>
        Finset.prod_nonneg fun _ _ => abs_nonneg _

theorem abs_shift_add {d : ℕ} (a : Fin d → ℤ) (i j : Fin d) :
    |shift a (i+j) j| = |a i| := by
  simp only [shift,Matrix.of_apply,Fin.add_def]
  by_cases h : i.val + j.val < d
  · simp only [Nat.mod_eq_of_lt h,Nat.le_add_left,dite_true,Nat.add_sub_cancel,Fin.eta]
  · have wrap : (i.val+j.val) % d = i.val+j.val-d := by
      rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
    have lo : ¬j.val ≤ (i.val+j.val)%d := by omega
    have at_i : (⟨d+(i.val+j.val)%d-j.val,by omega⟩ : Fin d) = i :=
      Fin.ext (by dsimp;omega)
    rw [dite_eq_right lo,at_i,abs_neg]

theorem column_abs_sum {d : ℕ} [NeZero d] (a : Fin d → ℤ) (j : Fin d) :
    (∑ i, |shift a i j|) = ∑ i, |a i| := by
  rw [←Equiv.sum_comp (Equiv.addRight j)]
  exact Finset.sum_congr rfl fun i _ => abs_shift_add a i j

theorem column_bound {d : ℕ} [NeZero d] (a : Fin d → ℤ) :
    |(shift a).det| ≤ (∑ i, |a i|)^d := by
  refine (det_column_sum (shift a)).trans_eq ?_
  simp only [column_abs_sum,Finset.prod_const,Finset.card_univ,Fintype.card_fin]

end Cryptix.CertiAkita.Separation

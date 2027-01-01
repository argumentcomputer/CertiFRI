import CryptixProofs.CertiAkita.LinkSign
import CryptixProofs.CertiAkita.Fp128Ext

/-!
# Power batching with an independent constant

The message at index i is the coefficient of X^(i+1).
An arbitrary fixed scalar may occupy the constant slot. Distinct
message vectors therefore give distinct polynomials for every choice
of the constants. The counting bound is over the fresh field element.
-/

noncomputable section
namespace Cryptix.CertiAkita.LinkSign


open Cryptix.CertiFRI.Oracle
open Polynomial (C X)

variable {L : Type*} [Field L] {n : ℕ}

def mix (c : L) (xs : Fin n → L) (w : L) : L :=
  c + ∑ i, w^(i.val+1) * xs i

def powerPoly (c : L) (xs : Fin n → L) : Polynomial L :=
  C c + ∑ i, C (xs i) * X^(i.val+1)

theorem power_eval (c : L) (xs : Fin n → L) (w : L) :
    (powerPoly c xs).eval w = mix c xs w := by
  simp only [powerPoly,mix,Polynomial.eval_add,Polynomial.eval_C,Polynomial.eval_finsetSum,
    Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_X]
  exact congrArg (c + ·) (Finset.sum_congr rfl fun i _ => mul_comm _ _)

theorem power_degree (c : L) (xs : Fin n → L) :
    (powerPoly c xs).natDegree ≤ n := by
  rw [powerPoly]
  refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
  exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ =>
    (Polynomial.natDegree_C_mul_X_pow_le _ (i.val+1)).trans i.isLt

theorem power_constant (c : L) (xs : Fin n → L) :
    (powerPoly c xs).coeff 0 = c := by
  simp [powerPoly]

theorem power_coeff (c : L) (xs : Fin n → L) (j : Fin n) :
    (powerPoly c xs).coeff (j.val+1) = xs j := by
  simp [powerPoly,Fin.val_inj]

theorem power_ne (c d : L) (xs ys : Fin n → L) (wrong : ∃ i, xs i ≠ ys i) :
    powerPoly c xs ≠ powerPoly d ys := by
  obtain ⟨j,ne⟩ := wrong
  intro same
  apply ne
  rw [← power_coeff c xs j,same,power_coeff]

theorem power_roots (c d : L) (xs ys : Fin n → L) (wrong : ∃ i, xs i ≠ ys i) :
    ∃ s : Finset L, s.card ≤ n ∧ ∀ w, mix c xs w = mix d ys w → w ∈ s := by
  classical
  let gap := powerPoly c xs - powerPoly d ys
  have ne : gap ≠ 0 := sub_ne_zero.mpr (power_ne c d xs ys wrong)
  have deg : gap.natDegree ≤ n :=
    (Polynomial.natDegree_sub_le _ _).trans (max_le (power_degree c xs) (power_degree d ys))
  refine ⟨gap.roots.toFinset,?_,?_⟩
  · exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans deg)
  · intro w h
    rw [Multiset.mem_toFinset,Polynomial.mem_roots ne]
    change gap.eval w = 0
    unfold gap
    rw [Polynomial.eval_sub,power_eval,power_eval,h,sub_self]

variable [Fintype L]

theorem power_rate (c d : L) (xs ys : Fin n → L) (wrong : ∃ i, xs i ≠ ys i) :
    FractionLE (fun w => mix c xs w = mix d ys w) ((n : ℝ)/Fintype.card L) := by
  obtain ⟨s,size,hit⟩ := power_roots c d xs ys wrong
  refine ⟨s,?_,hit⟩
  rw [div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
  exact Nat.cast_le.mpr size

theorem discrepancy_rate (c : L) (xs : Fin n → L) (wrong : ∃ i, xs i ≠ 0) :
    FractionLE (fun w => c + ∑ i, w^(i.val+1) * xs i = 0)
      ((n : ℝ)/Fintype.card L) := by
  apply (power_rate c 0 xs (fun _ => 0) wrong).mono_left
  intro w h
  simpa only [mix,mul_zero,Finset.sum_const_zero,add_zero] using h

end Cryptix.CertiAkita.LinkSign

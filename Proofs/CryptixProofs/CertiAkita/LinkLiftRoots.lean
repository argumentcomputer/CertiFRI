import CryptixProofs.CertiAkita.Fp128Ext
import CryptixProofs.CertiFRI.Theory.Oracle.BadEvent
import CryptixProofs.CertiFRI.Theory.Oracle.Program

/-!
# Two independent uniform tests of a fixed coefficient discrepancy

The first polynomial test may fail on a small set of first points.
At every remaining first point the second test has its own root
bound. This lemma counts pairs and requires both points to be fresh.
-/

noncomputable section
namespace Cryptix.CertiAkita.LinkLift

open Cryptix.CertiFRI.Oracle
open Cryptix.CertiFRI.Oracle.Program (avg avg_indicator avg_prod avg_mono avg_add avg_const)
open Polynomial (C X)

private theorem fraction_avg {U : Type*} [Fintype U] [Nonempty U]
    (p : U → Prop) [DecidablePred p] (ε : ℝ) :
    FractionLE p ε ↔ avg (fun x => if p x then (1 : ℝ) else 0) ≤ ε := by
  rw [avg_indicator,fractionLE_iff_card_filter,
    div_le_iff₀ (Nat.cast_pos.mpr (Fintype.card_pos (α := U)))]

theorem pair_rate {U V : Type*} [Fintype U] [Fintype V] [Nonempty U] [Nonempty V]
    {ε δ : ℝ} (bad : U → Prop) (test : U × V → Prop) (nonneg : 0 ≤ δ)
    (first : FractionLE bad ε)
    (second : ∀ x, ¬bad x → FractionLE (fun y => test (x,y)) δ) :
    FractionLE test (ε + δ) := by
  classical
  rw [fraction_avg,avg_prod]
  calc
    _ ≤ avg (fun x => (if bad x then (1 : ℝ) else 0) + δ) := by
      apply avg_mono
      intro x
      by_cases hx : bad x
      · rw [ite_eq_left hx]
        refine le_trans ?_ (le_add_of_nonneg_right nonneg)
        refine le_trans ?_ (avg_const (R := V) 1).le
        apply avg_mono
        intro y
        split <;> norm_num
      · rw [ite_eq_right hx,zero_add]
        exact (fraction_avg _ _).mp (second x hx)
    _ ≤ ε + δ := by
      rw [avg_add,avg_const]
      exact add_le_add ((fraction_avg bad ε).mp first) le_rfl

variable {L : Type*} [Field L] {n : ℕ}

private def poly (xs : Fin (n+1) → L) : Polynomial L :=
  ∑ i, C (xs i) * X^i.val

private theorem poly_eval (xs : Fin (n+1) → L) (w : L) :
    (poly xs).eval w = ∑ i, xs i * w^i.val := by
  simp only [poly,Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_C,
    Polynomial.eval_pow,Polynomial.eval_X]

private theorem poly_degree (xs : Fin (n+1) → L) :
    (poly xs).natDegree ≤ n := by
  unfold poly
  exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ =>
    (Polynomial.natDegree_C_mul_X_pow_le _ i.val).trans (Nat.le_of_lt_succ i.isLt)

private theorem poly_coeff (xs : Fin (n+1) → L) (i : Fin (n+1)) :
    (poly xs).coeff i.val = xs i := by
  simp [poly,Fin.val_inj]

/-- An explicit degree-n test including a possibly wrong constant term. -/
theorem univariate_rate [Fintype L] (xs ys : Fin (n+1) → L) (wrong : ∃ i, xs i ≠ ys i) :
    FractionLE (fun w : L => (∑ i, xs i * w^i.val) = ∑ i, ys i * w^i.val)
      ((n : ℝ)/Fintype.card L) := by
  classical
  let gap := poly xs - poly ys
  have ne : gap ≠ 0 := by
    obtain ⟨i,hi⟩ := wrong
    apply sub_ne_zero.mpr
    intro same
    exact hi ((poly_coeff xs i).symm.trans ((congrArg (fun p : Polynomial L =>
      p.coeff i.val) same).trans (poly_coeff ys i)))
  have deg : gap.natDegree ≤ n :=
    (Polynomial.natDegree_sub_le _ _).trans (max_le (poly_degree xs) (poly_degree ys))
  refine ⟨gap.roots.toFinset,?_,?_⟩
  · rw [div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
    exact Nat.cast_le.mpr ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans deg))
  · intro w h
    rw [Multiset.mem_toFinset,Polynomial.mem_roots ne]
    change gap.eval w = 0
    rw [show gap = poly xs - poly ys from rfl,Polynomial.eval_sub,poly_eval,poly_eval,h,sub_self]

end Cryptix.CertiAkita.LinkLift

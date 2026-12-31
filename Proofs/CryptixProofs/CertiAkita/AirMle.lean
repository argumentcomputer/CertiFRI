import Cryptix.CertiAkita.AirMle
import CryptixProofs.CertiAkita.OuterRound

/-!
# Row evaluation and packed column challenges for the outer AIR

The low row coordinates bind before the column coordinates. A fixed
incorrect column vector differs on a univariate restriction of the MLE.
The final rate includes the work check on the same oracle digest.
-/

namespace Cryptix.CertiAkita.OuterAir

open Fp128 Cryptix.CertiFRI.Oracle

theorem eval_congr (xs : List Ext) {f g : Values} (h : ∀ i < 2^xs.length, f i = g i) :
    eval xs f = eval xs g := by
  induction xs generalizing f g with
  | nil => exact h 0 (by simp)
  | cons x xs ih =>
    rw [eval, eval]
    apply ih
    intro i hi
    rw [List.length_cons, Nat.pow_succ] at h
    rw [h (2*i) (by omega), h (2*i+1) (by omega)]

theorem eval_linear (xs : List Ext) (a b : Ext) (f g : Values) :
    eval xs (fun i => a*f i + b*g i) = a*eval xs f + b*eval xs g := by
  induction xs generalizing f g with
  | nil => rfl
  | cons x xs ih =>
    simp only [eval]
    rw [← ih]
    apply congrArg (eval xs)
    funext i
    ring

theorem eval_affine (pre post : List Ext) (f : Values) (r : Ext) :
    eval (pre ++ r :: post) f =
      (1-r)*eval (pre ++ 0 :: post) f + r*eval (pre ++ 1 :: post) f := by
  induction pre generalizing f with
  | nil =>
    simp [eval]
    exact eval_linear post (1-r) r _ _
  | cons x pre ih =>
    simp only [List.cons_append, eval]
    exact ih _

theorem eval_append (xs ys : List Ext) (f : Values) :
    eval (xs ++ ys) f = eval ys (fun j => eval xs (fun i => f (2^xs.length * j + i))) := by
  induction xs generalizing f with
  | nil => simp [eval]
  | cons x xs ih =>
    rw [List.cons_append, eval, ih]
    simp only [List.length_cons, eval, Nat.pow_succ', Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]

/-- The row point is shared by every column, including padding. -/
theorem packed_eval (xs ys : List Ext) (t : Trace) :
    eval (xs ++ ys) (packed xs.length t) = eval ys (row xs t) := by
  rw [eval_append]
  apply congrArg (eval ys)
  funext j
  apply eval_congr
  intro i hi
  simp only [packed, Nat.mul_add_div (Nat.two_pow_pos xs.length), Nat.div_eq_of_lt hi,
    Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hi]

/-! ## Binding all column bits to successive powers of one scalar -/

open Polynomial (C X natDegree_add_le natDegree_sub_le natDegree_mul_le
  coeff_eq_zero_of_natDegree_lt coeff_mul_X_pow' coeff_add)

noncomputable section

theorem powers_snoc (n : ℕ) (r : Ext) :
    powers (n+1) r = powers n r ++ [r^(2^n : ℕ)] := by
  induction n generalizing r with
  | zero => simp [powers]
  | succ n ih =>
    rw [powers, ih, powers, List.cons_append, Nat.pow_succ', pow_mul, pow_two]

private def upper (n : ℕ) (f : Values) : Values := fun i => f (2^n+i)

/-- The most significant bit splits the table into two contiguous halves.
Shift their difference past all low-half coefficients. -/
private def restriction : ℕ → Values → Polynomial Ext
  | 0, f => C (f 0)
  | n+1, f =>
    let lo := restriction n f
    let hi := restriction n (upper n f)
    lo + (hi - lo)*X^(2^n : ℕ)

private theorem restriction_eval (n : ℕ) (f : Values) (r : Ext) :
    (restriction n f).eval r = eval (powers n r) f := by
  induction n generalizing f with
  | zero => simp [restriction, eval, powers]
  | succ n ih =>
    rw [restriction, powers_snoc, eval_append]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_X_pow, ih, eval, powers_length, Nat.mul_zero, Nat.zero_add, Nat.mul_one]
    unfold upper
    ring

private theorem restriction_degree (n : ℕ) (f : Values) :
    (restriction n f).natDegree < 2^n := by
  induction n generalizing f with
  | zero => simp [restriction]
  | succ n ih =>
    rw [restriction, Nat.pow_succ]
    refine (natDegree_add_le _ _).trans_lt (max_lt ?_ ?_)
    · have := ih f
      omega
    · refine natDegree_mul_le.trans_lt ?_
      have := (natDegree_sub_le _ _).trans_lt (max_lt (ih (upper n f)) (ih f))
      rw [Polynomial.natDegree_X_pow]
      omega

private theorem split_coefficients (m : ℕ) (a b c d : Polynomial Ext)
    (ha : a.natDegree < m) (hc : c.natDegree < m)
    (h : a + (b-a)*X^m = c + (d-c)*X^m) : a = c ∧ b = d := by
  have low : a = c := by
    ext i : 2
    by_cases hi : i < m
    · have e := congrArg (fun p : Polynomial Ext => p.coeff i) h
      simpa only [coeff_add, coeff_mul_X_pow', ite_eq_right (not_le.mpr hi), add_zero] using e
    · rw [coeff_eq_zero_of_natDegree_lt (ha.trans_le (le_of_not_gt hi)),
        coeff_eq_zero_of_natDegree_lt (hc.trans_le (le_of_not_gt hi))]
  subst c
  have high := mul_right_cancel₀ (pow_ne_zero m Polynomial.X_ne_zero) (add_left_cancel h)
  exact ⟨rfl, sub_left_inj.mp high⟩

private theorem restriction_injective (n : ℕ) (v w : Values)
    (h : restriction n v = restriction n w) (j : ℕ) (hj : j < 2^n) : v j = w j := by
  induction n generalizing v w j with
  | zero =>
    have : j = 0 := by simpa using hj
    subst j
    rw [restriction, restriction] at h
    exact Polynomial.C_injective h
  | succ n ih =>
    rw [restriction, restriction] at h
    obtain ⟨lo,hi⟩ := split_coefficients _ _ _ _ _ (restriction_degree n v)
      (restriction_degree n w) h
    by_cases lower : j < 2^n
    · exact ih _ _ lo j lower
    · rw [Nat.pow_succ] at hj
      have e := ih _ _ hi (j-2^n) (by omega)
      simpa only [upper, Nat.add_sub_of_le (le_of_not_gt lower)] using e

private theorem filter_bound {K : Type} [Field K] [Fintype K] (p : K → Prop)
    [DecidablePred p] (a b : Polynomial K) (n : ℕ)
    (degree : max a.natDegree b.natDegree < 2^n) (diff : a ≠ b)
    (agree : ∀ r, p r → a.eval r = b.eval r) :
    (Finset.univ.filter p).card ≤ 2^n-1 := by
  by_contra! many
  exact diff (Polynomial.eq_of_natDegree_lt_card_of_eval_eq' a b (Finset.univ.filter p)
    (fun r hr => agree r (Finset.mem_filter.mp hr).2) (degree.trans_le (by omega)))

/-- Even one wrong target among the live or padded columns suffices. -/
theorem powers_roots (n : ℕ) (v w : Values) (bad : ∃ j < 2^n, v j ≠ w j) :
    (Finset.univ.filter (fun r => eval (powers n r) v = eval (powers n r) w)).card ≤ 2^n-1 := by
  obtain ⟨j,hj,diff⟩ := bad
  refine filter_bound _ (restriction n v) (restriction n w) n
    (max_lt (restriction_degree n v) (restriction_degree n w))
    (fun e => diff (restriction_injective n v w e j hj)) ?_
  intro r hr
  rw [restriction_eval, restriction_eval]
  exact hr

private theorem filter_rate (p : Ext → Prop) [DecidablePred p]
    (h : (Finset.univ.filter p).card ≤ 31) :
    FractionLE (fun d => ∃ r, OuterRound.draw? d = some r ∧ p r) (31 / 2^268) := by
  have rate := OuterRound.draw_rate _ 31 h
  simpa only [Nat.cast_ofNat, Finset.mem_filter, Finset.mem_univ, true_and] using rate

/-- One 32-column packing check with two canonical fp128 residues and the
12-bit work predicate, counted over the entire 512-bit oracle answer. -/
theorem powers_rate (v w : Values) (bad : ∃ j < 32, v j ≠ w j) :
    FractionLE (fun d => ∃ r, OuterRound.draw? d = some r ∧
      eval (powers 5 r) v = eval (powers 5 r) w) (31 / 2^268) :=
  filter_rate (fun r => eval (powers 5 r) v = eval (powers 5 r) w) (powers_roots 5 v w bad)

end
end Cryptix.CertiAkita.OuterAir

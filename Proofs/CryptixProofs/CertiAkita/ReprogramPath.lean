import CryptixProofs.CertiAkita.Reprogram

/-!
# The measurement and reprogramming bound for a fixed oracle pair

The projection may test any classical output and the entire updated
oracle. The two measured branches at each query telescope with the
case of final output. Cauchy–Schwarz charges the number of slots once
here. Sampling the slot uniformly will add the second factor.
-/

noncomputable section
namespace Cryptix.CertiAkita.Qrom.Reprogram

open Cryptix.CertiFRI.Qrom
open scoped Classical

variable {Z : Type} [Fintype Z] (P : Z → Prop) [DecidablePred P]

def amplitude (s : QState Z) := normQ (proj P s)

theorem triangle (a b c : QState Z) :
    amplitude P (a + (b - c)) ≤ amplitude P a + (amplitude P b + amplitude P c) := by
  have neg : proj P (-c) = -proj P c := by
    funext z
    by_cases h : P z <;> simp [proj,h]
  unfold amplitude
  rw [sub_eq_add_neg,proj_add,proj_add,neg]
  exact (normQ_add_le ..).trans
    (add_le_add le_rfl ((normQ_add_le ..).trans_eq (by rw [normQ_neg])))

theorem squared {I : Type} [Fintype I] (s : QState Z) (f : I → QState Z)
    (h : amplitude P s ≤ ∑ i, amplitude P (f i)) :
    measProb P s ≤ Fintype.card I * ∑ i, measProb P (f i) := by
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : I => (1:ℝ))
    (fun i => amplitude P (f i))
  simp only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at cs
  simp only [measProb_eq_normQ_sq]
  exact (pow_le_pow_left₀ (normQ_nonneg _) h 2).trans cs

variable {X Y W : Type} [Fintype X] [Fintype Y] [Fintype W] [DecidableEq X]
  (A : Prover X Y W) (op : Y → Equiv.Perm Y)
  (H : X → Y) (x : X) (y : Y) (event : Space X Y W → Prop) [DecidablePred event]

def pair (Q j : ℕ) :=
  ∑ b, amplitude event (branch A op H (Function.update H x y) x j (Q-1-j) b)

theorem telescope (i n : ℕ) :
    amplitude event (finish A op (Function.update H x y) i n (before A op H i)) ≤
      amplitude event (A.step (i+n) (before A op H (i+n))) +
        ∑ j ∈ Finset.range n, pair A op H x y event (i+n) (i+j) := by
  induction n generalizing i with
  | zero => simp [finish]
  | succ n ih =>
    rw [exchange]
    refine (triangle event _ _ _).trans ?_
    refine (add_le_add (ih (i+1)) le_rfl).trans_eq ?_
    rw [Finset.sum_range_succ',show i+1+n = i+(n+1) by omega,add_assoc]
    congr 1
    congr 1
    · apply Finset.sum_congr rfl
      intro j _
      rw [show i+1+j = i+(j+1) by omega]
    · simp only [pair,Fintype.sum_bool,Nat.add_zero,show i+(n+1)-1-i = n by omega]

theorem slots (Q : ℕ) :
    amplitude event (A.step Q (before A op (Function.update H x y) Q)) ≤
      ∑ slot, amplitude event (trial A op Q H x y slot) := by
  have h := telescope A op H x y event 0 Q
  rw [show before A op H 0 = before A op (Function.update H x y) 0 from rfl,full] at h
  simp only [Nat.zero_add] at h
  rw [Fintype.sum_option,Fintype.sum_prod_type]
  rw [←Fin.sum_univ_eq_sum_range (pair A op H x y event Q)] at h
  exact h

theorem slot_count (Q : ℕ) : Fintype.card (Slot Q) = 2*Q+1 := by
  simp [Slot,Nat.mul_comm]

theorem pointwise (Q : ℕ) :
    measProb event (A.step Q (before A op (Function.update H x y) Q)) ≤
      ((2*Q+1 : ℕ) : ℝ) * ∑ slot, measProb event (trial A op Q H x y slot) := by
  rw [←slot_count]
  exact squared _ _ _ (slots A op H x y event Q)

end Cryptix.CertiAkita.Qrom.Reprogram

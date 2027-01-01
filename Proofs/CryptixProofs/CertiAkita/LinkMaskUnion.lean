import CryptixProofs.CertiAkita.LinkMaskOverlay

/-!
# Union bound across selected chain lengths

The measured output and oracle in all events are the same.
The events need not be independent or disjoint.
-/

noncomputable section
namespace Cryptix.CertiAkita.Qrom.Chain

open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Qrom
open scoped Classical


private theorem impossible {X Y W : Type} [Fintype X] [DecidableEq X]
    [Fintype Y] [Fintype W] (A : Prover X Y W) (op : Y → Equiv.Perm Y) (Q : ℕ)
    (P : W → (X → Y) → Prop) (no : ∀ w H, ¬ P w H) :
    probability A op Q P = 0 := by
  unfold probability
  apply mul_eq_zero_of_right
  refine Finset.sum_eq_zero fun H _ => ?_
  unfold measProb sqNorm
  refine Finset.sum_eq_zero fun s _ => ?_
  rw [proj,ite_eq_right (no s.2.2 H),norm_zero,zero_pow (by decide : 2 ≠ 0)]

variable {M W : Type} {k : ℕ} [Fintype M] [DecidableEq M] [Fintype W]

theorem probability_union (A : Prover (Address M k) Digest64 W) (Q : ℕ)
    (P : ℕ → W → Oracle M k → Prop) (n : ℕ) (cost : ℝ)
    (each : ∀ i, i < n → probability A xor Q (P i) ≤ cost) :
    probability A xor Q (fun w H => ∃ i, i < n ∧ P i w H) ≤ (n : ℝ) * cost := by
  induction n with
  | zero =>
    rw [impossible A xor Q (fun w H => ∃ i, i < 0 ∧ P i w H)
      (fun _ _ ⟨i,hi,_⟩ => Nat.not_lt_zero i hi),Nat.cast_zero,zero_mul]
  | succ n ih =>
    have split := probability_split A xor Q (fun w H => ∃ i, i < n+1 ∧ P i w H)
      (fun w H => ∃ i, i < n ∧ P i w H) (P n) (by
        rintro w H ⟨i,lt,hit⟩
        by_cases old : i < n
        · exact .inl ⟨i,old,hit⟩
        · obtain rfl : i = n := by omega
          exact .inr hit)
    rw [Nat.cast_succ,add_mul,one_mul]
    exact split.trans (add_le_add (ih fun i hi => each i (Nat.lt_succ_of_lt hi))
      (each n (Nat.lt_succ_self n)))

end Cryptix.CertiAkita.Qrom.Chain

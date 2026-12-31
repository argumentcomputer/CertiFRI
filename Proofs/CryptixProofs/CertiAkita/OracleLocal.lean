import CryptixProofs.CertiAkita.OracleRestriction

/-!
# Isolate the part of a query algorithm that can affect a predicate

A single fixed outside table realizes at least the average probability
of the right-hand event. The resulting algorithm retains all work
registers and measures the original output. This makes no gate-cost
claim about hardwiring the left-hand table.
-/

noncomputable section
namespace Cryptix.CertiAkita.Qrom.Local

open Cryptix.CertiFRI.Qrom
open scoped Classical

variable {X Z Y W : Type} [Fintype X] [Fintype Z] [Fintype Y] [Fintype W]
  [DecidableEq X] [DecidableEq Z] [Nonempty Y]
  (A : Prover (X ⊕ Z) Y W) (op : Y → Equiv.Perm Y) (Q : ℕ)
  (x : X) (z : Z) (P : W → (Z → Y) → Prop)

abbrev Register (X Z Y W : Type) := X × Y × JointSingle.Work X Z Y W

def isolate (H : X → Y) : Prover Z Y (Register X Z Y W) :=
  (JointSingle.simulator A x z).right op Q H

def output (u : Register X Z Y W) := u.2.2.2.2

omit [Nonempty Y] in
theorem average :
    probability A op Q (fun w H => P w (H ∘ Sum.inr)) =
      (1/(Fintype.card (X → Y):ℝ)) * ∑ H : X → Y,
        probability (isolate A op Q x z H) op Q (fun u G => P (output u) G) := by
  rw [JointSingle.probability_eq A op x z,Joint.exchange]
  rfl

theorem exists_table :
    ∃ H, probability A op Q (fun w T => P w (T ∘ Sum.inr)) ≤
      probability (isolate A op Q x z H) op Q (fun u G => P (output u) G) := by
  let score := fun H =>
    probability (isolate A op Q x z H) op Q (fun u G => P (output u) G)
  obtain ⟨h,_,top⟩ := Finset.exists_max_image Finset.univ score Finset.univ_nonempty
  refine ⟨h,?_⟩
  rw [average A op Q x z P]
  change _ * ∑ H, score H ≤ score h
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum top)
    (by positivity : (0:ℝ) ≤ 1 / (Fintype.card (X → Y) : ℝ))).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,←mul_assoc,
    div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero),one_mul]

end Cryptix.CertiAkita.Qrom.Local

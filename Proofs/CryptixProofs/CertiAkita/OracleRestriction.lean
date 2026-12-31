import CryptixProofs.CertiAkita.InputEquiv
import CryptixProofs.CertiAkita.JointSingle
import CryptixProofs.CertiAkita.JointBounds
import Mathlib.Logic.Equiv.Set

/-!
# Restriction to one injectively encoded part of a quantum oracle

The prover can query the entire ambient table in superposition. The
event reads only the embedded keys, including in the residual probability
on the right. An inequality for every prover on the smaller domain and
every measured-output map therefore holds in the larger experiment
at the same query count. This argument concerns query cost only.
Both final probabilities refer to the original ambient prover.
-/

noncomputable section
namespace Cryptix.CertiAkita.Qrom.Restriction

open Cryptix.CertiFRI.Qrom
open scoped Classical

variable {X D Y W : Type}

def Extra (e : X ↪ D) := ↥((Set.range e)ᶜ : Set D)

def partition (e : X ↪ D) : X ⊕ Extra e ≃ D :=
  (Equiv.sumCongr (Equiv.ofInjective e e.injective) (Equiv.refl _)).trans
    (Equiv.Set.sumCompl (Set.range e))

theorem active (e : X ↪ D) (x : X) : partition e (.inl x) = e x := rfl

theorem recover (e : X ↪ D) (x : X) : (partition e).symm (e x) = .inl x :=
  (partition e).symm_apply_apply (.inl x)

private theorem average {T : Type} [Fintype T] [Nonempty T] (f g : T → ℝ) (c : ℝ)
    (each : ∀ t, f t ≤ g t + c) :
    1/(Fintype.card T:ℝ) * ∑ t, f t ≤ 1/(Fintype.card T:ℝ) * ∑ t, g t + c := by
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun t _ => each t))
    (by positivity : 0 ≤ 1/(Fintype.card T:ℝ))).trans_eq ?_
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_add,
    ←mul_assoc,div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero),one_mul]

variable [Fintype X] [Fintype D] [Fintype Y] [Fintype W]
  [DecidableEq X] [DecidableEq D] [Nonempty Y]
  (e : X ↪ D) (A : Prover D Y W) (op : Y → Equiv.Perm Y) (Q : ℕ)
  (P R : W → (X → Y) → Prop) (c : ℝ)

private theorem tagged {Z : Type} [Fintype Z] [DecidableEq Z]
    (B : Prover (X ⊕ Z) Y W) (x : X) (z : Z)
    (each : ∀ (U : Type) [Fintype U] (read : U → W) (M : Prover X Y U),
      probability M op Q (fun u H => P (read u) H) ≤
        probability M op Q (fun u H => R (read u) H) + c) :
    probability B op Q (fun w H => P w (H ∘ Sum.inl)) ≤
      probability B op Q (fun w H => R w (H ∘ Sum.inl)) + c := by
  rw [JointSingle.probability_eq B op x z,JointSingle.probability_eq B op x z]
  have select : ∀ (H : X → Y) (G : Z → Y), Sum.elim H G ∘ Sum.inl = H := fun _ _ => rfl
  simp only [select]
  unfold Joint.probability₂
  refine average _ _ _ fun G => ?_
  let B' := (JointSingle.simulator B x z).left op G
  exact each (Z × Y × JointSingle.Work X Z Y W) (fun u => u.2.2.2.2) B'

theorem transfer (x : X)
    (each : ∀ (U : Type) [Fintype U] (read : U → W) (M : Prover X Y U),
      probability M op Q (fun u H => P (read u) H) ≤
        probability M op Q (fun u H => R (read u) H) + c) :
    probability A op Q (fun w H => P w (H ∘ e)) ≤
      probability A op Q (fun w H => R w (H ∘ e)) + c := by
  by_cases onto : Function.Surjective e
  · let k := Equiv.ofBijective e ⟨e.injective,onto⟩
    have eq : ∀ H : X → Y, ((H ∘ k.symm) ∘ e) = H := by
      intro H
      exact funext fun i => congrArg H (k.symm_apply_apply i)
    rw [InputEquiv.probability_eq k.symm,InputEquiv.probability_eq k.symm]
    simp only [eq]
    exact each W id _
  · obtain ⟨d,hd⟩ := not_forall.mp onto
    let z : Extra e := ⟨d,hd⟩
    let _ : Fintype (Extra e) := inferInstanceAs (Fintype ↥((Set.range e)ᶜ : Set D))
    have eq : ∀ H : X ⊕ Extra e → Y, ((H ∘ (partition e).symm) ∘ e) = H ∘ Sum.inl := by
      intro H
      exact funext fun i => congrArg H (recover e i)
    rw [InputEquiv.probability_eq (partition e).symm,InputEquiv.probability_eq (partition e).symm]
    simp only [eq]
    exact tagged op Q P R c _ x z each

end Cryptix.CertiAkita.Qrom.Restriction

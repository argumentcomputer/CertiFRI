import CryptixProofs.CertiAkita.BlindedObserver

/-!
# Stability under changes to the auxiliary state

The difference between probabilities of a fixed event is bounded by
the Euclidean distance of the two normalized states. The estimate
uses both the event and its complement, so there is no factor of two.
It is invariant under any common unitary query circuit.
-/

noncomputable section
namespace Cryptix.CertiAkita.BlindedHop.Observer

open Cryptix.CertiFRI.Qrom Cryptix.CertiFRI.Oracle
open scoped Classical

section Basis

variable {S : Type*} [Fintype S]

private theorem cross (d : QState S) {ψ : QState S} (hψ : IsUnitState ψ) :
    ∑ i, ‖d i‖ * ‖ψ i‖ ≤ normQ d := by
  have h : (∑ i, ‖d i‖ * ‖ψ i‖)^2 ≤ sqNorm d * sqNorm ψ :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖d i‖) (fun i => ‖ψ i‖)
  rw [hψ,mul_one] at h
  have nn : 0 ≤ ∑ i, ‖d i‖ * ‖ψ i‖ :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  exact (Real.sqrt_sq nn).symm.le.trans (Real.sqrt_le_sqrt h)

theorem measurement_gap (P : S → Prop) [DecidablePred P] {ψ φ : QState S}
    (hψ : IsUnitState ψ) (hφ : IsUnitState φ) :
    |measProb P ψ - measProb P φ| ≤ normQ (ψ - φ) := by
  let f (s : QState S) (i : S) := 2 * ‖proj P s i‖^2 - ‖s i‖^2
  have diff : 2 * (measProb P ψ - measProb P φ) = ∑ i, (f ψ i - f φ i) := by
    unfold f
    simp only [Finset.sum_sub_distrib,←Finset.mul_sum]
    change 2 * (measProb P ψ - measProb P φ) =
      2 * measProb P ψ - sqNorm ψ - (2 * measProb P φ - sqNorm φ)
    rw [hψ,hφ]
    ring
  have point (i : S) : |f ψ i - f φ i| ≤
      ‖(ψ - φ) i‖ * ‖ψ i‖ + ‖(ψ - φ) i‖ * ‖φ i‖ := by
    have eq : |f ψ i - f φ i| = |‖ψ i‖^2 - ‖φ i‖^2| := by
      by_cases h : P i
      · simp only [f,proj,h,ite_true,two_mul,add_sub_cancel_right]
      · rw [← abs_neg (‖ψ i‖^2 - ‖φ i‖^2)]
        congr 1
        simp only [f,proj,h,ite_false,norm_zero]
        ring
    rw [eq,sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)),
      ← mul_add,mul_comm (‖ψ i‖ + ‖φ i‖)]
    exact mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le _ _)
      (add_nonneg (norm_nonneg _) (norm_nonneg _))
  have bound : |2 * (measProb P ψ - measProb P φ)| ≤ 2 * normQ (ψ - φ) := by
    rw [diff]
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun i _ => point i).trans ?_)
    rw [Finset.sum_add_distrib,two_mul]
    exact add_le_add (cross _ hψ) (cross _ hφ)
  rw [abs_mul,abs_of_pos (by norm_num : (0 : ℝ) < 2)] at bound
  exact le_of_mul_le_mul_left bound (by norm_num)

end Basis

variable {X W Y : Type*} [Fintype X] [Fintype W]
  (obs : Strategy X W Y) (ψ φ : Aux X W) (q : ℕ) (H : X → Y)

theorem accept_gap :
    |accept obs ψ q H - accept obs φ q H| ≤ normQ (ψ.val - φ.val) := by
  have unit := obs.finish_unitary.comp (run_unitary obs q H)
  have gap := measurement_gap obs.event (unit.preserve_unit ψ.property)
    (unit.preserve_unit φ.property)
  rw [← unit.map_sub,unit.preserve_normQ] at gap
  exact gap

end Cryptix.CertiAkita.BlindedHop.Observer

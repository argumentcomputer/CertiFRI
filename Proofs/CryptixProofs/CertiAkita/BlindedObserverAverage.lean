import CryptixProofs.CertiAkita.BlindedObserverGap
import CryptixProofs.CertiAkita.BlindedHopPrivacy

/-!
# An independent uniform oracle after the classical output

First fix the classical input. The uniform average over functions H
equals the purified standard QROM measurement after the observer's
last unitary. Neither the input preparation nor the circuit description
is chosen using H.
-/

noncomputable section
namespace Cryptix.CertiAkita.BlindedHop.Observer

open Cryptix.CertiFRI.Qrom Cryptix.CertiFRI.Oracle
open scoped Classical

open Cryptix.CertiFRI.Zk

variable {X W Y : Type*} [Fintype X] [Fintype W] [Fintype Y]
  (obs : Strategy X W Y) (ψ φ : Aux X W) (q : ℕ)

def averaged := Program.avg (accept obs ψ q)

variable [Nonempty Y]

theorem averaged_bounds : 0 ≤ averaged obs ψ q ∧ averaged obs ψ q ≤ 1 :=
  ⟨(Program.avg_zero (R := X → Y)).symm.le.trans
      (Program.avg_mono fun H => (accept_bounds obs ψ q H).1),
    (Program.avg_mono fun H => (accept_bounds obs ψ q H).2).trans (Program.avg_const 1).le⟩

theorem averaged_gap : |averaged obs ψ q - averaged obs φ q| ≤ normQ (ψ.val - φ.val) :=
  Program.abs_avg_sub_le (accept_gap obs ψ φ q)

theorem purified :
    measProb (fun s => obs.event s.1)
      (liftAdvStd obs.finish (stdRun obs.steps obs.response ψ.val q)) =
    averaged obs ψ q := by
  let m : ℝ := Fintype.card (X → Y)
  have pos : 0 < m := Nat.cast_pos.mpr Fintype.card_pos
  have root : 0 < Real.sqrt m := Real.sqrt_pos.mpr pos
  let c : ℂ := (Real.sqrt m : ℂ)⁻¹
  have amplitude (H : X → Y) (p : X × W) :
      liftAdvStd obs.finish (stdRun obs.steps obs.response ψ.val q) (p,H) =
        obs.finish (runWithOracle H obs.steps obs.response ψ.val q) p / (Real.sqrt m : ℂ) := by
    have fiber : (fun a => stdRun obs.steps obs.response ψ.val q (a,H)) =
        c • runWithOracle H obs.steps obs.response ψ.val q := by
      funext a
      rw [stdRun_apply obs.steps_unitary obs.response_unitary,div_eq_inv_mul]
      rfl
    unfold liftAdvStd
    dsimp only
    rw [fiber,obs.finish_unitary.map_smul,div_eq_inv_mul]
    rfl
  rw [averaged,Program.avg,measProb,sqNorm,Fintype.sum_prod_type_right,Finset.sum_div]
  refine Finset.sum_congr rfl fun H _ => ?_
  rw [accept,measProb,sqNorm,Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : obs.event a
  · simp only [proj,h,ite_true,amplitude]
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos root,div_pow,Real.sq_sqrt pos.le]
  · simp [proj,h]

end Cryptix.CertiAkita.BlindedHop.Observer

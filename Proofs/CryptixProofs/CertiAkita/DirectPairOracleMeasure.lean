import CryptixProofs.CertiAkita.DirectPairOracle

/-!
# Measuring only the work words of two independent preparations

After each pass the control is clear. Summing over the unobserved
address and answer registers gives the probability of the selected
work word. The second pass starts afresh from the circuit's fixed
initial state and uses the same joint oracle as the first.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Product.Physical.Pair

open Cryptix.CertiFRI.Qrom
open Cryptix.CertiBlake2b (Digest64)
open Meter (Step Circuit Gate Cost)
open LinkDigest (Space)
open TraceLine (Hash)
open ExtractMeter (Reg Tape Strategy keyWidth)
open OracleSplit (join)
open scoped Classical

variable {W : Type} {mask : Space → Prop}

open ExtractRegistry (state Basis World born)

variable [Fintype W]

theorem clean_norm (ψ : QState (Reg W)) : sqNorm (clean ψ) = sqNorm ψ := by
  rw [sqNorm,← Equiv.sum_comp (Equiv.prodAssoc Bool Space (Digest64 × W)).symm,
    Fintype.sum_prod_type,Finset.sum_eq_single_of_mem false (Finset.mem_univ _)]
  · rfl
  · intro b _ ne
    cases b
    · contradiction
    · refine Finset.sum_eq_zero fun i _ => ?_
      change ‖(0 : ℂ)‖^2 = (0 : ℝ)
      rw [norm_zero,zero_pow (by decide : 2 ≠ 0)]

theorem clean_meas (ψ : QState (Reg W)) (P : W → Prop) :
    measProb (fun a => P a.2.2) (clean ψ) =
      ∑ i, if P i.2.2 then ‖ψ i‖^2 else 0 := by
  have eq : proj (fun a => P a.2.2) (clean ψ) = clean (proj (fun i => P i.2.2) ψ) := by
    funext ⟨⟨b,z⟩,d,w⟩
    cases b <;> simp [proj,clean]
  rw [measProb,eq,clean_norm,sqNorm]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hit : P i.2.2 <;> simp [proj,hit]

def measurePair (R : Selector mask) (C : Strategy W) (H J : Hash) (P : W → W → Prop) : ℝ :=
  ∑ w : W, measProb (fun a => a.2.2 = w) (firstRun C H J) *
    measProb (fun b => P w b.2.2) (secondRun R C H J)

theorem measurePair_eq (R : Selector mask) (C : Strategy W) (H J : Hash)
    (P : W → W → Prop) :
    measurePair R C H J P =
      ∑ a : Basis W, ‖state C.prover C.calls H a‖^2 *
        ∑ b : Basis W, if P a.2.2 b.2.2 then
          ‖state C.prover C.calls (OracleSplit.join mask J H) b‖^2 else 0 := by
  have select (w : W) :
      measProb (fun a => a.2.2 = w) (firstRun C H J) =
        ∑ i : Basis W, if i.2.2 = w then ‖state C.prover C.calls H i‖^2 else 0 := by
    rw [firstRun_eq]
    exact clean_meas _ (fun t => t = w)
  have second (w : W) :
      measProb (fun a => P w a.2.2) (secondRun R C H J) =
        ∑ i : Basis W, if P w i.2.2 then
          ‖state C.prover C.calls (OracleSplit.join mask J H) i‖^2 else 0 := by
    rw [secondRun_eq]
    exact clean_meas _ (P w)
  simp only [measurePair,select,second,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single_of_mem i.2.2 (Finset.mem_univ _),ite_eq_left rfl]
  intro w _ ne
  rw [ite_eq_right ne.symm,zero_mul]

end Cryptix.CertiAkita.Direct.Product.Physical.Pair

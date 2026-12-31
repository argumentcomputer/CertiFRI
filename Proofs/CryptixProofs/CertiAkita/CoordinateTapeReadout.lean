import CryptixProofs.CertiAkita.CoordinateTape
import CryptixProofs.CertiAkita.ReadoutBridge

/-!
# Operational response readout on the nine-probe tape

The response alphabet is the complete finite vector of field elements.
This includes out-of-bound coefficients. The actual row verifier rejects
them. All masses refer to one initial state, without retries. Because
the opening prefix is fixed, the accepted paths split exactly into
opened grids and failed recodings.
-/

noncomputable section
namespace Cryptix.CertiAkita.Quantum.Track

open Fp128 OuterAir
open QuadraticResponse (Response)
open scoped Classical

theorem response_injective : Function.Injective FirstFold.zCols := by
  intro z w h
  apply Vector.ext
  intro j hj
  apply Vector.ext
  intro k hk
  exact congrFun (congrFun h ⟨j,hj⟩) ⟨k,hk⟩

scoped instance responseFinite : Fintype Response :=
  Fintype.ofInjective FirstFold.zCols response_injective

variable {S : Type} [Fintype S] (pub : Prefix)
  (U : Strategy S Seed Response) (x : State S) (c : Seed)

def openMass := U.event (check pub) (probe c) x (Opened pub c)
def recodeMass := U.event (check pub) (probe c) x (Recode c)

theorem accepted_mass :
    U.mass (check pub) (probe c) x = openMass pub U x c + recodeMass pub U x c := by
  have cover := U.event_eq_mass (check pub) (probe c) x
    (fun z => Opened pub c z ∨ Recode c z) (outcome pub c)
  rw [←cover,openMass,recodeMass]
  unfold Strategy.event
  rw [←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases hit : Opened pub c z
  · have good : ¬Recode c z := disjoint pub c z hit
    simp only [hit,good,true_or,ite_true,ite_false,add_zero]
  · simp only [hit,false_or,ite_false,zero_add]

theorem mass_bounds (hx : ‖x‖^2 = 1) :
    0 ≤ openMass pub U x c ∧ 0 ≤ recodeMass pub U x c ∧
    openMass pub U x c + recodeMass pub U x c ≤ 1 := by
  rw [←accepted_mass]
  exact ⟨Finset.sum_nonneg fun _ _ => by split <;> positivity,
    Finset.sum_nonneg fun _ _ => by split <;> positivity,
    (U.mass_le _ _ _).trans_eq hx⟩

/-- A single position is sampled uniformly from the eight nonterminal
positions. The remaining calls are coherent after that decision. -/
def readout (read : Bool) := U.oneReadout (check pub) (probe c) x read

theorem identity :
    ‖U.coherent (check pub) (List.ofFn (probe c)) x‖^2 =
      (openMass pub U x c + recodeMass pub U x c) +
        8 * (readout pub U x c false - readout pub U x c true) := by
  have h := U.oneReadout_difference (check pub) (probe c) x
  rw [accepted_mass,Nat.cast_ofNat] at h
  exact (sub_eq_iff_eq_add'.mp h)

theorem fixed (hx : ‖x‖^2 = 1) :
    U.tapeBase (check pub) (probe c) x -
      8 * (readout pub U x c false - readout pub U x c true) -
      recodeMass pub U x c ≤ openMass pub U x c := by
  have h := U.tapeBase_le (check pub) (probe c) x hx
  rw [identity] at h
  linarith only [h]

end Cryptix.CertiAkita.Quantum.Track

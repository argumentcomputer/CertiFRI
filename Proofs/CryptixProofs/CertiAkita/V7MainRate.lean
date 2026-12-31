import CryptixProofs.CertiAkita.V7PhysicalThreshold
import CryptixProofs.CertiAkita.V7MainRateContext
import CryptixProofs.CertiAkita.V7Budget
import CryptixProofs.CertiAkita.V7Pinned
import CryptixProofs.CertiFRI.Exec.Stark.JohnsonShardBall

/-!
# Uniform α and ζ transition bounds for the actual capped v7 system

The two numerators retain the checked system's constraint and degree
bounds, including exclusion of the cosets in the ζ round. They agree
with entries 3 and 4 of the pinned state budget. Each estimate is for
a fixed pre-draw context and committed rows, with a single field input
varying uniformly. Applying them to a sampled transcript requires a
separate argument about its generation and prior observations.
-/

noncomputable section
namespace Cryptix.CertiAkita.V7.MainRate

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Fri
open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Exec.Stark
open GoldilocksExt5 (starkModel)
open DrawPins (Header Shard Rows)
open Oracle (FractionLE)

def alphaRate (sys : System5) : ℝ :=
  (10 * (constraintBound (Profile.capped sys) 5 - 1) : ℕ) / Fintype.card Fp5Model

def zetaRate (sys : System5) : ℝ :=
  (10 * zetaBound (Profile.capped sys) + cosetBound (Profile.capped sys) : ℕ) /
    Fintype.card Fp5Model

theorem alpha_nonneg (sys : System5) : 0 ≤ alphaRate sys := by unfold alphaRate; positivity

theorem zeta_nonneg (sys : System5) : 0 ≤ zetaRate sys := by unfold zetaRate; positivity

private theorem alpha_eq (sys : System5) :
    alphaRate sys = ((10:ℕ):ℝ) *
      ((constraintBound (Profile.capped sys) starkModel.extData.d - 1 : ℕ) /
        Fintype.card Fp5Model) := by
  unfold alphaRate
  rw [Nat.cast_mul,mul_div_assoc]
  rfl

private theorem zeta_eq (sys : System5) :
    zetaRate sys = ((10:ℕ):ℝ) * (zetaBound (Profile.capped sys) / Fintype.card Fp5Model) +
      cosetBound (Profile.capped sys) / Fintype.card Fp5Model := by
  unfold zetaRate
  rw [Nat.cast_add,Nat.cast_mul,add_div,mul_div_assoc]

theorem pinned (sys : System5) (b : BatchBounds) (ε : ℝ) :
    let e := roundErrP starkModel (Profile.capped sys) b.toBounds 10 ε
    alphaRate sys = e 3 ∧ zetaRate sys = e 4 := by
  dsimp only
  rw [alpha_eq,zeta_eq]
  exact ⟨(zero_add _).symm,(zero_add _).symm⟩

variable {sys : System5} {b : BatchBounds} {com : Rows} {c : Context}
    {q : Digest64} {α : Fp5Model}

theorem rates (prepared : Profile.prepared sys b = true) :
    alphaRate sys ≤ allowance ∧ zetaRate sys ≤ allowance := by
  have h := Budget.valid ((Profile.prepared_iff ..).mp prepared).2.2
  obtain ⟨a,z⟩ := pinned sys b allowance
  rw [a,z]
  exact ⟨h.round 3,h.round 4⟩

private theorem bounds (prepared : Profile.prepared sys b = true) :
    let s := Profile.capped sys
    let θ := (Profile.schedule sys).physicalTheta
    let ρ := (1/2:ℝ)^s.fri.logBlowup
    ρ < θ^2 ∧ (θ - ρ) / (θ^2 - ρ) < ((10:ℕ):ℝ) + 1 ∧
      s.maxLogDegree + s.fri.logBlowup ≤ TwoAdicOps.twoAdicity (F := Goldilocks) := by
  have ad := ((Profile.prepared_iff ..).mp prepared).1
  dsimp only
  rw [show (Profile.capped sys).fri.logBlowup = (Profile.schedule sys).lb from ad.1]
  refine ⟨Schedule.physical_gap _,Schedule.physical_list _,?_⟩
  change (Profile.schedule sys).maximum + (Profile.schedule sys).lb ≤ 32
  rw [Schedule.maximum_eq]
  exact Schedule.height_le _

theorem alpha_rate (prepared : Profile.prepared sys b = true)
    (key : FixedKey.check (Profile.capped sys) b = true)
    (valid : HeaderOk (Profile.capped sys) b.toBounds c.hdr) :
    FractionLE (alphaMiss (Profile.capped sys) com (Profile.schedule sys).physicalTheta c)
      (alphaRate sys) := by
  by_cases bad : failure (Profile.capped sys) com (Profile.schedule sys).physicalTheta c c.stage2
  · obtain ⟨gap,list,height⟩ := bounds prepared
    obtain ⟨pos,upper⟩ := (Profile.schedule sys).physical_range
    have cap := logMaxHeight_le_of_headerOk (M := starkModel) (FixedKey.facts _ _ key).height valid
    rw [alpha_eq]
    exact (fractionLE_alphaFailJW pos upper gap list (cap.trans height) valid.active.le bad).mono_left
      fun _ h => h.2
  · exact (FractionLE.false.mono_right (alpha_nonneg sys)).mono_left fun _ h => (bad h.1).elim

theorem zeta_rate (prepared : Profile.prepared sys b = true)
    (key : FixedKey.check (Profile.capped sys) b = true)
    (valid : HeaderOk (Profile.capped sys) b.toBounds c.hdr) :
    FractionLE (zetaMiss (Profile.capped sys) com (Profile.schedule sys).physicalTheta c q α)
      (zetaRate sys) := by
  by_cases bad : folded (Profile.capped sys) com (Profile.schedule sys).physicalTheta c q α
  · obtain ⟨gap,list,height⟩ := bounds prepared
    obtain ⟨pos,upper⟩ := (Profile.schedule sys).physical_range
    have cap := logMaxHeight_le_of_headerOk (M := starkModel) (FixedKey.facts _ _ key).height valid
    have two := cap.trans height
    rw [zeta_eq]
    refine ((fractionLE_zetaFailJW (okReads_pinOk _ _) pos upper gap list two valid.active.le
      valid.logDegree_le bad).or (fractionLE_offCosets valid.active cap two)).mono_left ?_
    intro ζ h
    by_contra hn
    rw [not_or,not_not,not_not] at hn
    exact h.2 hn
  · exact (FractionLE.false.mono_right (zeta_nonneg sys)).mono_left fun _ h => (bad h.1).elim

end Cryptix.CertiAkita.V7.MainRate

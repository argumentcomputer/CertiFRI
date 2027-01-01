import CryptixProofs.CertiAkita.LinkBits
import CryptixProofs.CertiAkita.LinkHistogram
import CryptixProofs.CertiAkita.LinkLiftMixer
import CryptixProofs.CertiAkita.LinkCubeShapeData
import CryptixProofs.CertiAkita.LinkCombinedConcrete

/-!
# Public link weights for transcripts with externally supplied draws

The weight calculation uses the point stored in the transcript.
The sign histogram still refers to the actual sign bytes at the
stored seed. Neither argument requires a concrete hash replay of the
sum-check steps or scalar draws.
-/

noncomputable section
namespace Cryptix.CertiAkita.LinkCombined

open Cryptix.CertiWHIR.Hop4Air (OuterAirTransparentResult)
open Fp128.Ext (scalar)
open LinkKernel (marginal marginal_coeffs signs_model byteValues weighted_eq weighted)
open LinkAxis (Axes Index)
open LinkWire (Transcript)

variable {axes : Axes} {o : OuterAirTransparentResult}

attribute [local irreducible] marginal BookScan.eqs weighted byteValues

theorem axis_limit (t : Transcript) (sel : t.nv = 30 ∨ t.nv = 32) :
    2^(t.nv/2) ≤ (2 : ℕ)^32 := by
  rcases sel with n | n <;> rw [n] <;> decide

theorem sample_signs_shape (t : Transcript) (sel : t.nv = 30 ∨ t.nv = 32) :
    SignBits t (sampleSigns t) := by
  have limit := axis_limit t sel
  constructor
  · intro k i
    have hit := LinkWire.sign_at t.seed (side := 0)
      ⟨by decide,i.isLt.trans_le limit⟩ k.isLt
    simp only [sampleSigns,hit,Option.getD_some]
  · intro k i
    have hit := LinkWire.sign_at t.seed (side := 1)
      ⟨by decide,i.isLt.trans_le limit⟩ k.isLt
    simp only [sampleSigns,hit,Option.getD_some]

theorem weight_exact_shape (t : Transcript) (sel : t.nv = 30 ∨ t.nv = 32)
    (size : t.point.size = t.nv) {draws : Draws t}
    (a : LinkAxis.Receipt t o axes) (bits : SignBits t draws) :
    WeightExact t axes draws := by
  obtain ⟨lo,hi⟩ := LinkCube.point_sizes_shape t sel size
  have left (i : Index t) :
      scalar ((BookScan.eqs (lowPoint t)).getD i.val 0) = lowBasis t i := by
    apply BookScan.Model.scalar_eqs
    rw [lo]
    exact i.isLt
  have right (i : Index t) :
      scalar ((BookScan.eqs (highPoint t)).getD i.val 0) = highBasis t i := by
    apply BookScan.Model.scalar_eqs
    rw [hi]
    exact i.isLt
  have limit := axis_limit t sel
  intro weight read
  obtain ⟨_,_,read⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨_,_,read⟩ := Option.bind_eq_some_iff.mp read
  obtain rfl := Option.some.inj read
  exact weighted_eq (draws := draws)
    (marginal_coeffs a.aSize left (fun _ => rfl))
    (marginal_coeffs a.bSize right (fun _ => rfl))
    (signs_model a.aSize limit (by decide) left bits.low)
    (signs_model a.bSize limit (by decide) right bits.high)

theorem weight_shape (t : Transcript) (sel : t.nv = 30 ∨ t.nv = 32)
    (size : t.point.size = t.nv) (a : LinkAxis.Receipt t o axes) :
    WeightExact t axes (sampleSigns t) :=
  weight_exact_shape t sel size a (sample_signs_shape t sel)

end Cryptix.CertiAkita.LinkCombined

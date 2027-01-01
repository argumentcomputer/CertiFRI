import CryptixProofs.CertiAkita.LinkBits
import CryptixProofs.CertiAkita.LinkHistogram
import CryptixProofs.CertiAkita.LinkLiftMixer

/-!
# The public factor in the final equality

The executable kernel uses the same point as the linked PCS verification.
For the complete byte-derived sample it evaluates the multilinear
extension of the public table, including the ordered sign batch.
-/

noncomputable section
namespace Cryptix.CertiAkita.LinkCombined

open Cryptix.CertiWHIR.Hop4Air (OuterAirTransparentResult)
open LinkKernel (marginal marginal_coeffs signs_model byteValues weighted_eq weighted)
open LinkAxis (Axes Index view)
open LinkWire (Transcript)

variable {nv : ℕ} {ctx root air wire : ByteArray} {t : Transcript} {axes : Axes}
    {o : OuterAirTransparentResult} {draws : Draws t}

attribute [local irreducible] marginal BookScan.eqs weighted byteValues

theorem weight_exact (h : LinkWire.Receipt nv ctx root air wire t)
    (a : LinkAxis.Receipt t o axes) (bits : SignBits t draws) :
    WeightExact t axes draws := by
  have limit : 2^(t.nv/2) ≤ (2:ℕ)^32 := by
    rw [h.nv_eq]
    rcases h.selected with rfl | rfl <;> decide
  intro weight read
  obtain ⟨_,_,read⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨_,_,read⟩ := Option.bind_eq_some_iff.mp read
  obtain rfl := Option.some.inj read
  exact weighted_eq (draws := draws)
    (marginal_coeffs a.aSize (lowBasis_table h) (fun _ => rfl))
    (marginal_coeffs a.bSize (highBasis_table h) (fun _ => rfl))
    (signs_model a.aSize limit (by decide) (lowBasis_table h) bits.low)
    (signs_model a.bSize limit (by decide) (highBasis_table h) bits.high)

theorem weight_from_wire (h : LinkWire.Receipt nv ctx root air wire t)
    (a : LinkAxis.Receipt t o axes) :
    WeightExact t axes (sampleSigns t) :=
  weight_exact h a (sample_signs h)

end Cryptix.CertiAkita.LinkCombined

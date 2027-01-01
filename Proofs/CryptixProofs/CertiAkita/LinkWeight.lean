import CryptixProofs.CertiAkita.LinkWeightShape

/-!
# The public factor in the final equality

The executable kernel uses the same point as the linked PCS verification.
For the complete byte-derived sample it evaluates the multilinear
extension of the public table, including the ordered sign batch.
-/

noncomputable section
namespace Cryptix.CertiAkita.LinkCombined

open Cryptix.CertiWHIR.Hop4Air (OuterAirTransparentResult)
open LinkAxis (Axes)
open LinkWire (Transcript)

variable {nv : ℕ} {ctx root air wire : ByteArray} {t : Transcript} {axes : Axes}
    {o : OuterAirTransparentResult} {draws : Draws t}

theorem weight_exact (h : LinkWire.Receipt nv ctx root air wire t)
    (a : LinkAxis.Receipt t o axes) (bits : SignBits t draws) :
    WeightExact t axes draws :=
  weight_exact_shape t (LinkCube.selected h) (LinkCube.point_length h) a bits

theorem weight_from_wire (h : LinkWire.Receipt nv ctx root air wire t)
    (a : LinkAxis.Receipt t o axes) :
    WeightExact t axes (sampleSigns t) :=
  weight_shape t (LinkCube.selected h) (LinkCube.point_length h) a

end Cryptix.CertiAkita.LinkCombined

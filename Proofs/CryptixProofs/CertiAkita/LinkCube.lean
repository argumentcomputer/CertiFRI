import CryptixProofs.CertiAkita.LinkCubeShape

/-!
# The link sum-check miss as a false claim with a true endpoint

The same product of the two multilinear extensions determines the
initial cube sum, every intermediate quadratic restriction, and the
value at the point in the parsed transcript.
-/

noncomputable section
namespace Cryptix.CertiAkita.LinkCube

open Fp128.Ext (scalar)
open LinkCombined (Matrix)
open LinkWire (Transcript)

variable {nv : ℕ} {ctx root air wire : ByteArray} {t : Transcript}

theorem miss_iff (h : LinkWire.Receipt nv ctx root air wire t) (X Y : Matrix t) :
    LinkCombined.SumcheckMiss t X Y ↔
      LinkKernel.claim t ≠ cube (product X Y) t.nv [] ∧
      ∃ last, LinkKernel.Replay t.nv t last ∧
        scalar last = product X Y (t.point.toList.map scalar) :=
  miss_shape t (selected h) (point_length h) X Y

end Cryptix.CertiAkita.LinkCube

import CryptixProofs.CertiAkita.LinkCubeDegree
import CryptixProofs.CertiAkita.LinkCubeTotal
import CryptixProofs.CertiAkita.LinkCombinedBridge

/-!
# The link miss independent of the source of challenges

This specialization uses only the variable count and point length.
The replayed quadratic history is retained in the conclusion.
-/

noncomputable section
namespace Cryptix.CertiAkita.LinkCube

open Fp128.Ext (scalar)
open LinkCombined (Matrix)
open LinkWire (Transcript)

theorem miss_shape (t : Transcript) (sel : t.nv = 30 ∨ t.nv = 32)
    (size : t.point.size = t.nv) (X Y : Matrix t) :
    LinkCombined.SumcheckMiss t X Y ↔
      LinkKernel.claim t ≠ cube (product X Y) t.nv [] ∧
      ∃ last, LinkKernel.Replay t.nv t last ∧
        scalar last = product X Y (t.point.toList.map scalar) := by
  rw [LinkCombined.SumcheckMiss,total_shape t sel,point_shape t sel size]

end Cryptix.CertiAkita.LinkCube

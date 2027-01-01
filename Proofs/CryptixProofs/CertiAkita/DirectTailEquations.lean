import CryptixProofs.CertiAkita.DirectTailUnbatch
import CryptixProofs.CertiAkita.DirectTailSystem

/-!
# Equivalence of the public weighted check and the five row families

The same live array is read at all 1,889 coefficients. All addresses
and shifts come from the public verifier's evaluation function.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Tail.Rows

open QuadField (E F K L model)
open Reduction.Projection (eqTable Grid grid powers rowDot rotate scalar scale sum)
open Product (bank cell corner)
open Product.Fold (Row Pick selectRow unpack assembleT)
open QuadTrace (convolution)
open QuadPartial (liftCarrier)
open Product.Fold (binary Probe available public_at want separates responseMap responseImage imageLift)

variable (h : Header) (s : Array F) (ch : ℕ → QuadShell.Challenge) (u : Array F)

theorem total_side (r : Row) :
    total h.a u (weight h s ch (selectRow r)) = side h s ch u r :=
  (parts h s ch u (selectRow r)).trans
    (congrArg₂ (· + ·)
      (congrArg₂ (· + ·) (response_total r h s u) (mix_total r h ch u)) (path_total r h.a s u))

theorem system_iff : Sum.MatrixHolds h s ch u ↔ System h s ch u := by
  rw [separate,← side_iff]
  refine forall_congr' fun r => ?_
  rw [total_side]

end Cryptix.CertiAkita.Direct.Tail.Rows

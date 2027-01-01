import CryptixProofs.CertiAkita.DirectFoldUnbatch
import CryptixProofs.CertiAkita.DirectFoldBinaryRows
import CryptixProofs.CertiAkita.DirectFoldResponseMap
import CryptixProofs.CertiAkita.DirectFoldImagesSelector

/-!
# Individual equations on the registered cells

The binary planes are read directly at the end of the compact main
prefix. Slot 608 is independent of those planes, the response, the
setup table and both families of signed challenges.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Product.Fold

variable {κ : Type} [ShellTape κ]

open QuadField (E F K L model)
open Reduction.Projection (eqTable powers sum scale Grid grid rowDot rotate)
open QuadSuccessor.Radix16.Fusion (transpose geometric)

open Reduction (Header Claims)
open Reduction.Projection (ones scalar)
open DigitCheck (Shape)

def side (w : ℕ → L) (t : Instance) (u : Array F) :=
  against t.layout u (mainPart w t) +
    binaryAt w (setup t) (fun j => cell u (4*t.layout.rows+j)) + bias w t

def Equations (t : Instance) (u : Array F) :=
  ∀ r : Row, side (selectRow r) t u = expected t r

theorem equations_iff (t : Instance) (u : Array F) :
    t.MatrixHolds u ↔ Equations t u := by
  rw [unbatch,Equations]
  refine forall_congr' fun r => ?_
  rw [side,← binary_against]
  simp only [weight,against,add_mul,Finset.sum_add_distrib]

def directRow : Row := .inr (.inr (.inl 0))

theorem direct_slot : selectRow directRow = spike 608 := by
  rw [selectRow,directRow,evaluation_order]

theorem compact_eval (h : Header) (s : Array F) (g : Grid) (low high : Array E) :
    compact (spike 608) h s g low high = evalImages₁ h g := by
  rw [compact,response₁_zero _ _ _ _ _ (by decide),outerImages₁_zero _ _ _ (by decide),
    foldImages₁_eval,zero_add,sub_zero]

theorem source_eval (h : Header) (c : Claims) (s u : Array F)
    (ok : Equations (.source h c s) u) :
    against (DigitCheck.shape .first h.x.profile) u
      (fun xs => model (nibble xs) * evalImages₁ h (grid (xs.drop 2))) +
      model (scalar 2184) * evalImages₁ h (ones h.x.profile) = model h.q.value := by
  have e := ok directRow
  rw [direct_slot,side,binaryAt_zero (by decide),add_zero,mainPart,bias,Instance.layout] at e
  unfold sourceWeight at e
  simp only [translation,compact_eval] at e
  exact e

theorem carried_eval (h : Second.Header) (c : Claims) (s u : Array F)
    (ok : Equations (.carried h c s) u) :
    against (DigitCheck.shape .second h.a) u (fun xs => evalImages₂ h (grid xs)) =
      model h.previous.value := by
  have e := ok directRow
  rw [direct_slot,side,binaryAt_zero (by decide),add_zero,mainPart,bias,add_zero,Instance.layout] at e
  unfold carriedWeight at e
  simp only [response₂_zero _ _ _ _ (by decide : 608 < 609),foldImages₂_eval,
    outerImages₂_zero _ _ _ (by decide : 608 ≤ 608),zero_add,sub_zero] at e
  exact e

end Cryptix.CertiAkita.Direct.Product.Fold

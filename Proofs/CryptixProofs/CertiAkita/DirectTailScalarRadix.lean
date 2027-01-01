import CryptixProofs.CertiAkita.DirectTailScalarZero

/-!
# Balanced radix-16 expansion of a zero coefficient

The affine offset consists of 32 digits equal to eight. Removing
that offset at each position gives a zero digit in every plane.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Tail

open QuadField (E F K L model)
open TraceLine (Claim Selector)

open QuadField (p scalar)
open QuadSuccessor (Columns)
open QuadSuccessor.Radix16 (planes outer)
open DigitCheck (shape)
open Product.Fold (carrierCells carrierFold signedAction)
open QuadTrace (convolution convolutionTerm)
open QuadPartial (iota)
open QuadProduct (lift)

private def midpoint := 0x88888888888888888888888888888888

private theorem midpoint_digit (i : Fin 32) : midpoint / 16^i.val % 16 = 8 :=
  by fin_cases i <;> decide +kernel

theorem radix_zero (i : Fin 32) : Gadget.balanced 8 32 (0 : F) i.val = 0 := by
  change (if i.val < 32 then
    (1 : F) * Fin.ofNat p (midpoint / 16^i.val % 16) - Fin.ofNat p 8 else 0) = 0
  rw [ite_eq_left i.isLt,midpoint_digit,Fin.one_mul,Fin.sub_self]

end Cryptix.CertiAkita.Direct.Tail

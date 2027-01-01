import CryptixProofs.CertiAkita.DirectFoldResponseTotal
import CryptixProofs.CertiAkita.DirectFoldUnbatch
import CryptixProofs.CertiAkita.DirectFoldBinaryRows
import CryptixProofs.CertiAkita.DirectFoldImagesSelector

/-!
# Splitting response and folded image terms in high rows

The first fold applies the same affine shift to both sides. The
second fold reads the registered cells without this recoding.
The outer and binary paths have no support at these positions.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Product.Fold

variable {κ : Type} [ShellTape κ]

open QuadField (E F K L model)
open Reduction.Projection (eqTable powers sum scale Grid grid rowDot rotate)
open QuadSuccessor.Radix16.Fusion (transpose geometric)
open Reduction (Claims Header)

open DigitCheck (Shape)
open Reduction.Projection (scalar ones)

def imageTotal₁ (s : Shape) (h : Header) (u : Array F) (f : Grid → L) :=
  against s u (fun xs => model (nibble xs) * f (grid (xs.drop 2))) +
    model (scalar 2184) * f (ones h.x.profile)

def imageTotal₂ (s : Shape) (u : Array F) (f : Grid → L) :=
  against s u (fun xs => f (grid xs))

private theorem minus (s : Shape) (u : Array F) (f g : List E → L) :
    against s u (fun xs => f xs - g xs) = against s u f - against s u g := by
  simp only [against,sub_mul,Finset.sum_sub_distrib]

theorem response_split₁ (h : Header) (c : Claims) (s u : Array F)
    (r : Row) (high : 609 ≤ (order r).val) (f : Grid → L)
    (hit : ∀ g, foldImages₁ (selectRow r) h g = - f g) :
    let t := Instance.source h c s
    against t.layout u (weight (selectRow r) t) + bias (selectRow r) t = 0 ↔
      responseMap₁ h s r (totalZ₁ t.layout h u) = imageTotal₁ t.layout h u f := by
  let t := Instance.source h c s
  have off (g : Grid) : outerImages₁ (selectRow r) h s g = 0 :=
    outerImages₁_zero h s g (by omega : 608 ≤ (order r).val)
  have main (g : Grid) (lo hi : Array E) :
      compact (selectRow r) h s g lo hi = response₁ (selectRow r) h s lo hi - f g := by
    rw [compact,off,hit,sub_zero,sub_eq_add_neg]
  have eq : weight (selectRow r) t =
      fun xs => responseSource (selectRow r) h s xs -
        model (nibble xs) * f (grid (xs.drop 2)) := by
    funext xs
    have bits := binary_zero (by omega : 608 ≤ (order r).val) (setup t) (bit xs t.layout.rows)
    rw [weight,show binary (selectRow r) (setup t) (bit xs t.layout.rows) = 0 from bits,add_zero]
    simp only [t,mainPart,sourceWeight,responseSource,main,mul_sub]
  have biasEq : bias (selectRow r) t = responseOffset (selectRow r) h s -
      model (scalar 2184) * f (ones h.x.profile) := by
    simp only [t,bias,translation,responseOffset,main,mul_sub]
  dsimp only
  have cancel (a b c d : L) : a-b + (c-d) = 0 ↔ a+c = b+d := by
    rw [show a-b + (c-d) = (a+c)-(b+d) by ring,sub_eq_zero]
  rw [eq,minus,biasEq,← response_total₁,imageTotal₁,cancel]

theorem response_split₂ (h : Second.Header) (c : Claims) (s u : Array F)
    (r : Row) (high : 609 ≤ (order r).val) (f : Grid → L)
    (hit : ∀ g, foldImages₂ (selectRow r) h g = - f g) :
    let t := Instance.carried h c s
    against t.layout u (weight (selectRow r) t) + bias (selectRow r) t = 0 ↔
      responseMap₂ h s r (totalZ₂ t.layout u) = imageTotal₂ t.layout u f := by
  let t := Instance.carried h c s
  have off (g : Grid) : outerImages₂ (selectRow r) h s g = 0 :=
    outerImages₂_zero h s g (by omega : 608 ≤ (order r).val)
  have eq : weight (selectRow r) t =
      fun xs => response₂ (selectRow r) h s xs - f (grid xs) := by
    funext xs
    have bits := binary_zero (by omega : 608 ≤ (order r).val) (setup t) (bit xs t.layout.rows)
    rw [weight,show binary (selectRow r) (setup t) (bit xs t.layout.rows) = 0 from bits,add_zero]
    simp only [t,mainPart,carriedWeight,off,hit,neg_zero,add_zero,sub_eq_add_neg]
  dsimp only
  rw [eq,minus,bias,add_zero,sub_eq_zero,response_total₂]
  rfl

end Cryptix.CertiAkita.Direct.Product.Fold

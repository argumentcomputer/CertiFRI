import CryptixProofs.CertiAkita.DirectSignedImage
import CryptixProofs.CertiAkita.DirectSignedImageCanonical
import CryptixProofs.CertiAkita.DirectSignedHonest

/-!
# Canonical signed image equations over the base field

Once the corresponding image path is canonical, all terms of the
signed convolution belong to the base field. This holds for every
choice of lanes, including the two families in the actual headers.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Product.Fold

variable {κ : Type} [ShellTape κ]

open QuadField (F K L scalar)
open QuadTrace (convolution convolutionTerm)
open QuadPartial (iota)
open QuadProduct (lift)
open Reduction (Header)
open Reduction.Projection (powers)
open DigitCheck (shape)

theorem imageConvolution_base (v : QuadShell.Challenge) (x : Fin 1024 → L)
    (y : Fin 1024 → K) (same : ∀ k, x k = algebraMap K L (y k)) (j : Fin 1024) :
    convolution (imageLift v) x j =
      algebraMap K L (convolution (iota (lift v.get)) y j) := by
  rw [convolution,convolution,map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold convolutionTerm
  split <;> simp only [same,imageLift,map_neg,map_mul]

theorem imageTotal₁_base_lanes (h : Header) (s cells u : Array F)
    (same : sourceF h.x.profile u = initialF h.x.profile s cells)
    (ch : ℕ → QuadShell.Challenge) (j : Fin 1024) :
    imageTotal₁ (shape .first h.x.profile) h u (fun g =>
      imageRows (by decide : 4*256 ≤ 1024) h.x.profile.width 8 (112*h.x.profile.width)
        (powers (Reduction.Projection.scalar 65536) 8) ch g.lo g.hi j) =
      algebraMap K L (∑ b : Fin h.x.profile.width, convolution (iota (lift (ch b.val).get))
        (fun k => scalar (QuadMatrixCommit.inner s cells h.x.profile.width b.val)[k.val]) j) := by
  rw [imageTotal₁_lanes,map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  exact imageConvolution_base _ _ _ (decodedT₁_eq _ _ _ _ same b) j

theorem imageTotal₂_base_lanes (h : Second.Header) (s u v : Array F)
    (same : childF h.a v = previousF h.a s u)
    (ch : ℕ → QuadShell.Challenge) (j : Fin 1024) :
    imageTotal₂ (shape .second h.a) v (fun g =>
      imageRows (by decide : 4*256 ≤ 1024) (Second.blocks h.a) 32
        (5*1024*4+64*Second.blocks h.a) (powers (Reduction.Projection.scalar 16) 32)
        ch g.lo g.hi j) =
      algebraMap K L (∑ b : Fin (Second.blocks h.a), convolution (iota (lift (ch b.val).get))
        (fun k => scalar (carriedProduct s u b.val k)) j) := by
  rw [imageTotal₂_lanes,map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  exact imageConvolution_base _ _ _ (decodedT₂_eq _ _ _ _ same b) j

theorem imageTotal₁_base (h : Header) (s cells u : Array F)
    (same : sourceF h.x.profile u = initialF h.x.profile s cells) (j : Fin 1024) :
    imageTotal₁ (shape .first h.x.profile) h u (fun g => imageRows₁ h g j) =
      algebraMap K L (∑ b : Fin h.x.profile.width, convolution (iota (challenges₁ h b))
        (fun k => scalar (QuadMatrixCommit.inner s cells h.x.profile.width b.val)[k.val]) j) := by
  unfold imageRows₁
  rw [imageTotal₁_base_lanes h s cells u same]
  apply congrArg (algebraMap K L)
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [carrierLane_map,challenges₁]

theorem imageTotal₂_base (h : Second.Header) (s u v : Array F)
    (same : childF h.a v = previousF h.a s u) (j : Fin 1024) :
    imageTotal₂ (shape .second h.a) v (fun g => imageRows₂ h g j) =
      algebraMap K L (∑ b : Fin (Second.blocks h.a), convolution (iota (challenges₂ h b))
        (fun k => scalar (carriedProduct s u b.val k)) j) :=
  imageTotal₂_base_lanes h s u v same (readLane .second (Second.seed h)) j

end Cryptix.CertiAkita.Direct.Product.Fold

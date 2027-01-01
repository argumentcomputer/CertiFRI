import CryptixProofs.CertiAkita.DirectSignedImageDigits
import CryptixProofs.CertiAkita.DirectSignedCarrierGeneral
import CryptixProofs.CertiAkita.DirectFoldResponseEquations

/-!
# Signed image identities for the two fold headers

The lane-independent statements apply to arbitrary challenge families.
The concrete statements instantiate these identities with the cached
first-header lanes and the directly derived second-header lanes. A
matrix identity then supplies the response side on the same array.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Product.Fold

variable {κ : Type} [ShellTape κ]

open QuadField (E F L)
open QuadTrace (convolution)
open Reduction (Header Claims)
open Reduction.Projection (powers scalar)
open DigitCheck (Shape shape)

theorem signedImageAction_compact (count digits start : ℕ) (radix : Array E)
    (ch : ℕ → QuadShell.Challenge) (j : Fin 1024) (t : Shape) (h : Header) (u : Array F) :
    imageTotal₁ t h u (fun g =>
      imageRows (by decide : 4*256 ≤ 1024) count digits start radix ch g.lo g.hi j) =
      signedImageAction count digits start radix ch j (compactPanel t h.x.profile u) := by
  simp only [compactPanel,map_add,map_sum,map_smul,smul_eq_mul,signedImageAction_grid,
    imageTotal₁,against]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ac_rfl

theorem signedImageAction_plain (count digits start : ℕ) (radix : Array E)
    (ch : ℕ → QuadShell.Challenge) (j : Fin 1024) (t : Shape) (u : Array F) :
    imageTotal₂ t u (fun g =>
      imageRows (by decide : 4*256 ≤ 1024) count digits start radix ch g.lo g.hi j) =
      signedImageAction count digits start radix ch j (plainPanel t u) := by
  simp only [plainPanel,map_sum,map_smul,smul_eq_mul,signedImageAction_grid,imageTotal₂,against]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem imageTotal₁_lanes (h : Header) (u : Array F) (ch : ℕ → QuadShell.Challenge)
    (j : Fin 1024) :
    imageTotal₁ (shape .first h.x.profile) h u (fun g =>
      imageRows (by decide : 4*256 ≤ 1024) h.x.profile.width 8 (112*h.x.profile.width)
        (powers (scalar 65536) 8) ch g.lo g.hi j) =
      ∑ b : Fin h.x.profile.width, convolution (imageLift (ch b.val))
        (decodedT₁ h.x.profile u b) j := by
  rw [signedImageAction_compact,signedImageAction_apply]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [decodedT₁_exact _ _ b]

theorem imageTotal₂_lanes (h : Second.Header) (u : Array F) (ch : ℕ → QuadShell.Challenge)
    (j : Fin 1024) :
    imageTotal₂ (shape .second h.a) u (fun g =>
      imageRows (by decide : 4*256 ≤ 1024) (Second.blocks h.a) 32
        (5*1024*4+64*Second.blocks h.a) (powers (scalar 16) 32) ch g.lo g.hi j) =
      ∑ b : Fin (Second.blocks h.a), convolution (imageLift (ch b.val))
        (decodedT₂ h.a u b) j := by
  rw [signedImageAction_plain,signedImageAction_apply]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [decodedT₂_exact _ _ b]

theorem imageTotal₁_eq (h : Header) (u : Array F) (j : Fin 1024) :
    imageTotal₁ (shape .first h.x.profile) h u (fun g => imageRows₁ h g j) =
      ∑ b : Fin h.x.profile.width,
        convolution (imageLift (readLane .first (seed h.x h.q h.opening) b.val))
          (decodedT₁ h.x.profile u b) j := by
  unfold imageRows₁
  rw [imageTotal₁_lanes]
  exact Finset.sum_congr rfl fun b _ => by rw [carrierLane_map]

theorem imageTotal₂_eq (h : Second.Header) (u : Array F) (j : Fin 1024) :
    imageTotal₂ (shape .second h.a) u (fun g => imageRows₂ h g j) =
      ∑ b : Fin (Second.blocks h.a),
        convolution (imageLift (readLane .second (Second.seed h) b.val)) (decodedT₂ h.a u b) j :=
  imageTotal₂_lanes h u (readLane .second (Second.seed h)) j

theorem response_image₁ (h : Header) (c : Claims) (s u : Array F)
    (ok : (Instance.source h c s).MatrixHolds u) (j : Fin 1024) :
    responseImage s (totalZ₁ (shape .first h.x.profile) h u) j =
      ∑ b : Fin h.x.profile.width,
        convolution (imageLift (readLane .first (seed h.x h.q h.opening) b.val))
          (decodedT₁ h.x.profile u b) j :=
  ((response_equations₁ h c s u ok).1 j).trans (imageTotal₁_eq h u j)

theorem response_image₂ (h : Second.Header) (c : Claims) (s u : Array F)
    (ok : (Instance.carried h c s).MatrixHolds u) (j : Fin 1024) :
    responseImage s (totalZ₂ (shape .second h.a) u) j =
      ∑ b : Fin (Second.blocks h.a),
        convolution (imageLift (readLane .second (Second.seed h) b.val)) (decodedT₂ h.a u b) j :=
  ((response_equations₂ h c s u ok).1 j).trans (imageTotal₂_eq h u j)

end Cryptix.CertiAkita.Direct.Product.Fold

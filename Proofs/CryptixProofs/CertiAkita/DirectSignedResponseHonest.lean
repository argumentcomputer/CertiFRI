import CryptixProofs.CertiAkita.DirectSignedHonest
import CryptixProofs.CertiAkita.DirectSignedResponseBound
import CryptixProofs.CertiAkita.QuadPartialBoundRing

/-!
# Centered bounds against the actual signed challenge draws

The first tape starts from balanced decomposition of field elements.
The second reads the previous array under its weak radius-eight
bound, before the first product has established a range result.
The first array's range and length checks suffice independently for
this bound, including binary path cells and zero padding.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Product.Fold

variable {κ : Type} [ShellTape κ]

open QuadField (E F K L model)
open Reduction.Projection (eqTable powers sum scale Grid grid rowDot rotate)
open QuadSuccessor.Radix16.Fusion (transpose geometric)
open Reduction (Claims Header)

open DigitCheck (Shape shape Ranged)
open QuadField (scalar p)
open QuadSuccessor (balanced sum3 span)

open QuadPartial (center_sum stride_height)
open QuadSuccessor.Radix16 (small_bound)
open ExtractRegistry (Bounded)

theorem ranged_bounded {t : Shape} {u : Array F}
    (size : u.size = t.active) (ok : Ranged t u) : Bounded 8 u := by
  intro j
  by_cases head : j < 4*t.rows
  · have short := small_bound ((QuadSuccessor.Radix16.small_iff _).mpr (ok.1 j head))
    omega
  unfold Shape.active at size
  by_cases tail : j < u.size
  · have bit := ok.2 (j-4*t.rows) (by omega)
    rw [Nat.add_sub_of_le (by omega : 4*t.rows ≤ j)] at bit
    rcases (QuadSuccessor.negativeBit_iff _).mp bit with h|h <;> rw [h] <;> decide +kernel
  · rw [Array.getD_eq_getD_getElem?,Array.getElem?_eq_none (by omega),Option.getD_none,
      QuadField.scalar_zero,ZMod.valMinAbs_zero]
    exact Nat.zero_le _

theorem honest₁_bound (h : Header) (cells : Array F)
    (i : Fin (8*h.x.profile.width)) (k : Fin 1024) :
    (honest₁ h cells i k).valMinAbs.natAbs ≤ h.x.profile.width * 64 * 32768 := by
  unfold honest₁
  refine (center_sum _).trans ?_
  calc
    _ ≤ ∑ _b : Fin h.x.profile.width, (64*32768 : ℕ) := by
      refine Finset.sum_le_sum fun b _ => ?_
      apply stride_height (QuadShell.draw_valid _)
      intro j
      have range := QuadMatrixCommit.digits_bound (w:=h.x.profile.width)
        cells (b.val*h.x.profile.width) i j
      unfold QuadProduct.lift
      omega
    _ = _ := by simp [Nat.mul_assoc]

theorem honest₂_bound (h : Second.Header) (u : Array F) (weak : Bounded 8 u)
    (i k : Fin 1024) :
    (honest₂ h u i k).valMinAbs.natAbs ≤ Second.blocks h.a * 64 * 8 := by
  unfold honest₂
  refine (center_sum _).trans ?_
  calc
    _ ≤ ∑ _b : Fin (Second.blocks h.a), (64*8 : ℕ) := by
      refine Finset.sum_le_sum fun b _ => ?_
      exact stride_height (QuadShell.draw_valid _) _ (fun j => weak _) k
    _ = _ := by simp [Nat.mul_assoc]

theorem signed_honest₁_exact (h : Header) (cells u : Array F)
    (ok : Ranged (shape .first h.x.profile) u) (i : Fin (8*h.x.profile.width)) (k : Fin 1024) :
    (signedZ₁ h.x.profile u i k - honest₁ h cells i k).valMinAbs.natAbs ≤
      32768*span + h.x.profile.width*64*32768 := by
  have left := signedZ₁_bound ok i k
  have right := honest₁_bound h cells i k
  have room (a : Profile) : 2*(32768*span + a.width*64*32768) < p := by
    cases a <;> decide +kernel
  apply QuadSuccessor.diff_le (room h.x.profile)
  omega

theorem signed_honest₂_exact (h : Second.Header) (u v : Array F)
    (weak : Bounded 8 u) (range : Ranged (shape .second h.a) v) (i k : Fin 1024) :
    (signedZ₂ v i k - honest₂ h u i k).valMinAbs.natAbs ≤
      8*span5 + Second.blocks h.a*64*8 := by
  have left := signedZ₂_bound range i k
  have right := honest₂_bound h u weak i k
  have room (a : Profile) : 2*(8*span5 + Second.blocks a*64*8) < p := by
    cases a <;> decide +kernel
  apply QuadSuccessor.diff_le (room h.a)
  omega

theorem signed_honest₁_difference (h : Header) (cells u : Array F)
    (ok : Ranged (shape .first h.x.profile) u) (i : Fin (8*h.x.profile.width)) (k : Fin 1024) :
    (signedZ₁ h.x.profile u i k - honest₁ h cells i k).valMinAbs.natAbs ≤ 2^48-1 := by
  have fit (a : Profile) : 32768*span + a.width*64*32768 ≤ 2^48-1 := by
    cases a <;> decide +kernel
  exact (signed_honest₁_exact h cells u ok i k).trans (fit h.x.profile)

theorem signed_honest₂_difference (h : Second.Header) (u v : Array F)
    (weak : Bounded 8 u) (range : Ranged (shape .second h.a) v) (i k : Fin 1024) :
    (signedZ₂ v i k - honest₂ h u i k).valMinAbs.natAbs ≤ 2^20-1 := by
  have fit (a : Profile) : 8*span5 + Second.blocks a*64*8 ≤ 2^20-1 := by
    cases a <;> decide +kernel
  exact (signed_honest₂_exact h u v weak range i k).trans (fit h.a)

end Cryptix.CertiAkita.Direct.Product.Fold

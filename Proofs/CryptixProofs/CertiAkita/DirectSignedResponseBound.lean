import CryptixProofs.CertiAkita.DirectFoldPhysical

/-!
# Physical response coefficients at both signed folds

The first fold combines three signed words per coefficient. Each
word is the affine projection of four consecutive nibbles. The
second combines five nibbles without a word projection. Keeping
the asymmetric centered endpoints gives tight bounds on differences.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Product.Fold

open QuadField (E F K L model)
open Reduction.Projection (eqTable powers sum scale Grid grid rowDot rotate)
open QuadSuccessor.Radix16.Fusion (transpose geometric)
open Reduction (Claims Header)

open DigitCheck (Shape shape Ranged)
open QuadField (scalar p)
open QuadSuccessor (balanced sum3 span)

open QuadSuccessor.Radix16 (small small_bound)

def signedZ₁ (a : Profile) (u : Array F) (i : Fin (8*a.width)) (k : Fin 1024) : K :=
  sum3 fun j => (packedWords (shape .first a) u).getD ((3*i.val+j.val)*1024+k.val) 0

def sum5 (d : Fin 5 → F) : K := ∑ j, (16 : K)^j.val * scalar (d j)

def signedZ₂ (u : Array F) (i k : Fin 1024) : K :=
  sum5 fun j => u.getD ((5*i.val+j.val)*1024+k.val) 0

abbrev span5 : ℕ := 1 + 16 + 16^2 + 16^3 + 16^4

theorem sum5_bound (d : Fin 5 → F) (ok : ∀ j, small (d j) = true) :
    -8 * (span5 : ℤ) ≤ (sum5 d).valMinAbs ∧ (sum5 d).valMinAbs ≤ 7 * (span5 : ℤ) := by
  let z := fun j => (scalar (d j)).valMinAbs
  let v := ∑ j : Fin 5, (16 : ℤ)^j.val * z j
  have powers : (span5 : ℤ) = ∑ j : Fin 5, (16 : ℤ)^j.val := by
    norm_num [span5,Fin.sum_univ_succ]
  have interval : -8 * (span5 : ℤ) ≤ v ∧ v ≤ 7 * (span5 : ℤ) := by
    rw [powers,mul_comm (-8),mul_comm (7 : ℤ),Finset.sum_mul,Finset.sum_mul]
    constructor
    · exact Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (small_bound (ok i)).1 (by positivity)
    · exact Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (small_bound (ok i)).2 (by positivity)
  have e : (sum5 d).valMinAbs = v := by
    apply (ZMod.valMinAbs_spec _ _).mpr
    constructor
    · simp only [v,z,Int.cast_sum,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,ZMod.coe_valMinAbs,sum5]
    · have wide : 2*8*span5 < p := by decide +kernel
      constructor <;> omega
  rwa [e]

theorem signedZ₁_address (a : Profile) (i : Fin (8*a.width)) (j : Fin 3) (k : Fin 1024) :
    (3*i.val+j.val)*1024+k.val < (shape .first a).rows := by
  rw [(DigitCheck.first_shape a).2.2.2.1]
  omega

theorem signedZ₂_address (a : Profile) (i : Fin 1024) (j : Fin 5) (k : Fin 1024) :
    (5*i.val+j.val)*1024+k.val < 4*(shape .second a).rows := by
  have fit : 5*1024*1024 ≤ 4*(shape .second a).rows := by cases a <;> decide +kernel
  omega

variable {a : Profile} {u v : Array F}

theorem signedZ₁_bound (ok : Ranged (shape .first a) u) (i : Fin (8*a.width)) (k : Fin 1024) :
    -32768 * (span : ℤ) ≤ (signedZ₁ a u i k).valMinAbs ∧
      (signedZ₁ a u i k).valMinAbs ≤ 32767 * (span : ℤ) :=
  QuadSuccessor.sum3_bound _ (fun j => packed_range ok (signedZ₁_address a i j k))

theorem signedZ₂_bound (ok : Ranged (shape .second a) u) (i k : Fin 1024) :
    -8 * (span5 : ℤ) ≤ (signedZ₂ u i k).valMinAbs ∧ (signedZ₂ u i k).valMinAbs ≤ 7 * (span5 : ℤ) :=
  sum5_bound _ (fun j => (QuadSuccessor.Radix16.small_iff _).mpr (ok.1 _ (signedZ₂_address a i j k)))

theorem signedZ₁_difference (hu : Ranged (shape .first a) u) (hv : Ranged (shape .first a) v)
    (i : Fin (8*a.width)) (k : Fin 1024) :
    (signedZ₁ a u i k - signedZ₁ a v i k).valMinAbs.natAbs ≤ 2^48-1 := by
  have h := signedZ₁_bound hu i k
  have g := signedZ₁_bound hv i k
  apply QuadSuccessor.diff_le (by decide +kernel)
  unfold span at h g
  omega

theorem signedZ₂_difference (hu : Ranged (shape .second a) u) (hv : Ranged (shape .second a) v)
    (i k : Fin 1024) :
    (signedZ₂ u i k - signedZ₂ v i k).valMinAbs.natAbs ≤ 2^20-1 := by
  have h := signedZ₂_bound hu i k
  have g := signedZ₂_bound hv i k
  apply QuadSuccessor.diff_le (by decide +kernel)
  unfold span5 at h g
  omega

end Cryptix.CertiAkita.Direct.Product.Fold

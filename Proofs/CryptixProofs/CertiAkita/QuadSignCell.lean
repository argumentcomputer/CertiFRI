import CryptixProofs.CertiAkita.QuadField
import CryptixProofs.CertiAkita.LinkSignJoint

/-!
# Centered sign probes in the quadratic candidate's base field

Flipping one row sign and one column sign isolates four times the
selected entry. The signed lift is performed on this scaled value.
The entry itself need not have a small centered representative.
-/

noncomputable section
namespace Cryptix.CertiAkita.QuadSign

open QuadField (p K)
open LinkSign (Draw Signs toggle)

def sign (b : Bool) : K := if b then 1 else -1

theorem sign_not (b : Bool) : sign (!b) = -sign b := by
  cases b <;> simp [sign]

def Small (x : K) : Prop := ∃ z : ℤ, z.natAbs ≤ 2^85 ∧ (z : K) = x

theorem centered {x : K} {z : ℤ} (hz : z.natAbs ≤ 2^85) (value : (z : K) = x) :
    x.valMinAbs = z := by
  apply (ZMod.valMinAbs_spec x z).mpr
  have width : (2^85 : ℤ) * 2 < (p : ℤ) := by decide +kernel
  exact ⟨value.symm,by constructor <;> omega⟩

theorem small_iff (x : K) : Small x ↔ x.valMinAbs.natAbs ≤ 2^85 := by
  constructor
  · rintro ⟨z,hz,value⟩
    rw [centered hz value]
    exact hz
  · exact fun h => ⟨_,h,ZMod.coe_valMinAbs x⟩

private theorem small_sign (x : K) (b : Bool) : Small (x * sign b) ↔ Small x := by
  cases b <;> simp [sign,small_iff,ZMod.natAbs_valMinAbs_neg]

private theorem four_small {w x y z : K}
    (hw : w.valMinAbs.natAbs ≤ 2^83) (hx : x.valMinAbs.natAbs ≤ 2^83)
    (hy : y.valMinAbs.natAbs ≤ 2^83) (hz : z.valMinAbs.natAbs ≤ 2^83) :
    Small (w - x - y + z) := by
  refine ⟨w.valMinAbs - x.valMinAbs - y.valMinAbs + z.valMinAbs,by omega,?_⟩
  simp only [Int.cast_add,Int.cast_sub,ZMod.coe_valMinAbs]

variable {I J : Type}

def Bad (X : I → J → K) := ∃ i j, ¬ Small (4 * X i j)

theorem all_centered {X : I → J → K} (ok : ¬ Bad X) (i : I) (j : J) :
    (4 * X i j).valMinAbs.natAbs ≤ 2^85 := by
  rw [← small_iff]
  by_contra outside
  exact ok ⟨i,j,outside⟩

variable [Fintype I] [Fintype J]

def probe (X : I → J → K) (a : I → Bool) (b : J → Bool) : K :=
  ∑ i, ∑ j, X i j * sign (a i) * sign (b j)

def actual (X : I → J → K) (d : Signs I J) : Fin 704 → K :=
  fun k => probe X (d k).1 (d k).2

def Good (X : I → J → K) (u : Draw I J) : Prop :=
  (probe X u.1 u.2).valMinAbs.natAbs ≤ 2^83

def SignMiss (X : I → J → K) (d : Signs I J) : Prop :=
  Bad X ∧ ∀ k, (actual X d k).valMinAbs.natAbs ≤ 2^83

theorem good_iff (X : I → J → K) (u : Draw I J) :
    Good X u ↔ ∃ s : ℤ, s.natAbs ≤ 2^83 ∧ (s : K) = probe X u.1 u.2 := by
  refine ⟨fun h => ⟨_,h,ZMod.coe_valMinAbs _⟩,?_⟩
  rintro ⟨s,small,value⟩
  rw [Good,centered (by omega : s.natAbs ≤ 2^85) value]
  exact small

variable [DecidableEq I] [DecidableEq J]

theorem alternating (X : I → J → K) (i : I) (j : J) (a : I → Bool) (b : J → Bool) :
    probe X a b - probe X (toggle i a) b - probe X a (toggle j b) +
      probe X (toggle i a) (toggle j b) =
    4 * X i j * sign (a i) * sign (b j) := by
  unfold probe
  simp only [← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp only [toggle,↓reduceIte,sign_not]
      ring
    · intro k _ ne
      simp only [toggle,ite_eq_right ne]
      ring
    · simp
  · intro k _ ne
    apply Finset.sum_eq_zero
    intro l _
    simp only [toggle,ite_eq_right ne]
    ring
  · simp

theorem four (X : I → J → K) (i : I) (j : J) (a : I → Bool) (b : J → Bool)
    (base : Good X (a,b)) (left : Good X (toggle i a,b))
    (right : Good X (a,toggle j b)) (both : Good X (toggle i a,toggle j b)) :
    Small (4 * X i j) := by
  unfold Good at base left right both
  dsimp only at base left right both
  have h := four_small base left right both
  rw [alternating,small_sign,small_sign] at h
  exact h

end Cryptix.CertiAkita.QuadSign

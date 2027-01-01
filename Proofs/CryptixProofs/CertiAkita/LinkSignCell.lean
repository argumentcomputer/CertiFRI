import Cryptix.CertiAkita.Fp128
import Mathlib.Data.ZMod.ValMinAbs
import Mathlib.Tactic.Ring

/-!
# Centered range witnesses from rank-one sign probes

The alternating difference of the four probes obtained by changing
one row sign and one column sign isolates four times the selected
cell. The conclusion is about the scaled cell, without division of
the signed representative by four.
-/

noncomputable section
namespace Cryptix.CertiAkita.LinkSign


abbrev K := ZMod Fp128.q

abbrev Draw (I J : Type*) := (I → Bool) × (J → Bool)

def sign (b : Bool) : K := if b then 1 else -1

theorem sign_not (b : Bool) : sign (!b) = -sign b := by
  cases b <;> simp [sign]

/-- A signed representative of the scaled cell within the permitted interval. -/
def Small (x : K) : Prop := ∃ z : ℤ, z.natAbs ≤ 2^85 ∧ (z : K) = x

theorem centered {x : K} {z : ℤ} (hz : z.natAbs ≤ 2^85) (value : (z : K) = x) :
    x.valMinAbs = z := by
  apply (ZMod.valMinAbs_spec x z).mpr
  have width : (2^85 : ℤ) * 2 < (Fp128.q : ℤ) := by decide +kernel
  exact ⟨value.symm,by constructor <;> omega⟩

theorem small_iff (x : K) : Small x ↔ x.valMinAbs.natAbs ≤ 2^85 := by
  constructor
  · rintro ⟨z,hz,value⟩
    rw [centered hz value]
    exact hz
  · exact fun h => ⟨_,h,ZMod.coe_valMinAbs x⟩

theorem small_sign (x : K) (b : Bool) : Small (x * sign b) ↔ Small x := by
  cases b <;> simp [sign,small_iff,ZMod.natAbs_valMinAbs_neg]

theorem four_small {w x y z : K}
    (hw : w.valMinAbs.natAbs ≤ 2^83) (hx : x.valMinAbs.natAbs ≤ 2^83)
    (hy : y.valMinAbs.natAbs ≤ 2^83) (hz : z.valMinAbs.natAbs ≤ 2^83) :
    Small (w - x - y + z) := by
  refine ⟨w.valMinAbs - x.valMinAbs - y.valMinAbs + z.valMinAbs,by omega,?_⟩
  simp only [Int.cast_add,Int.cast_sub,ZMod.coe_valMinAbs]

variable {I J : Type*}

def Bad (X : I → J → K) := ∃ i j, ¬ Small (4 * X i j)

def toggle [DecidableEq I] (i : I) (a : I → Bool) (k : I) :=
  if k = i then !(a k) else a k

theorem toggle_twice [DecidableEq I] (i : I) (a : I → Bool) :
    toggle i (toggle i a) = a := by
  funext k
  by_cases h : k = i <;> simp [toggle,h]

variable [Fintype I] [Fintype J]

def probe (X : I → J → K) (a : I → Bool) (b : J → Bool) : K :=
  ∑ i, ∑ j, X i j * sign (a i) * sign (b j)

def Good (X : I → J → K) (u : Draw I J) : Prop :=
  (probe X u.1 u.2).valMinAbs.natAbs ≤ 2^83

theorem good_of_cast {X : I → J → K} {u : Draw I J} {s : ℤ}
    (small : s.natAbs ≤ 2^83) (value : (s : K) = probe X u.1 u.2) :
    Good X u := by
  unfold Good
  rw [centered (by omega : s.natAbs ≤ 2^85) value]
  exact small

theorem good_iff (X : I → J → K) (u : Draw I J) :
    Good X u ↔ ∃ s : ℤ, s.natAbs ≤ 2^83 ∧ (s : K) = probe X u.1 u.2 :=
  ⟨fun h => ⟨_,h,ZMod.coe_valMinAbs _⟩,fun ⟨_,small,value⟩ => good_of_cast small value⟩

omit [Fintype I] [Fintype J] in
theorem all_centered {X : I → J → K} (ok : ¬ Bad X) (i : I) (j : J) :
    (4 * X i j).valMinAbs.natAbs ≤ 2^85 := by
  rw [← small_iff]
  by_contra outside
  exact ok ⟨i,j,outside⟩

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

end Cryptix.CertiAkita.LinkSign

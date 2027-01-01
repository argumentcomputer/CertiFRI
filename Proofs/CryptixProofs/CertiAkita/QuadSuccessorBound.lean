import Cryptix.CertiAkita.QuadSuccessorRange
import CryptixProofs.CertiAkita.QuadFoldHonest

/-!
# Certified response interval at the first p275 fold

The honest bound is used for encoding only. For arbitrary carried
digits the asymmetric endpoints in §5.5 give a sharp difference
bound of 2^48 − 1. All bounds are on the centered integer lifts.
-/

noncomputable section
namespace Cryptix.CertiAkita.QuadSuccessor

open QuadField (p F K L scalar model)
open QuadRoot (Profile Key Row Packet)
open QuadPartial (Response Partial)

variable {a : Profile}

theorem balanced_iff (x : F) :
    balanced x = true ↔ -32768 ≤ (scalar x).valMinAbs ∧ (scalar x).valMinAbs ≤ 32767 := by
  have wide : 65536 < p := by decide +kernel
  have eq : (scalar x).val = x.val := rfl
  rw [balanced,decide_eq_true_eq,ZMod.valMinAbs_def_pos,eq]
  split_ifs <;> omega

theorem negativeBit_iff (x : F) : negativeBit x = true ↔ x = 0 ∨ x = -1 := by
  simp [negativeBit]

def sum3 (u : Fin 3 → F) : K :=
  ∑ i : Fin 3, (65536 : K)^i.val * scalar (u i)

abbrev span : ℕ := 1 + 65536 + 65536^2

theorem sum3_bound (u : Fin 3 → F) (h : ∀ i, balanced (u i) = true) :
    -32768 * (span : ℤ) ≤ (sum3 u).valMinAbs ∧ (sum3 u).valMinAbs ≤ 32767 * (span : ℤ) := by
  let z : Fin 3 → ℤ := fun i => (scalar (u i)).valMinAbs
  let v := ∑ i : Fin 3, (65536 : ℤ)^i.val * z i
  have interval : -32768 * (span : ℤ) ≤ v ∧ v ≤ 32767 * (span : ℤ) := by
    have ok (i : Fin 3) : -32768 ≤ z i ∧ z i ≤ 32767 := (balanced_iff _).mp (h i)
    have h₀ := ok 0
    have h₁ := ok 1
    have h₂ := ok 2
    have eq : v = z 0 + 65536 * z 1 + 4294967296 * z 2 := by
      unfold v
      rw [Fin.sum_univ_three]
      change 1 * z 0 + 65536 * z 1 + 4294967296 * z 2 = _
      rw [one_mul]
    rw [eq]
    unfold span
    omega
  have e : (sum3 u).valMinAbs = v := by
    apply (ZMod.valMinAbs_spec _ _).mpr
    constructor
    · simp only [v,z,Int.cast_sum,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,ZMod.coe_valMinAbs,sum3]
    · have wide : 2*32768*span < p := by decide +kernel
      constructor <;> omega
  rwa [e]

def decodeZ (c : Columns 1024 (3*(8*a.width))) : Response a :=
  fun j k => sum3 (fun i => c (limb j i) k)

def encodeZ (z : Response a) : Columns 1024 (3*(8*a.width)) :=
  fun j k => QuadPartial.shortDigit (z ⟨j.val/3,by omega⟩ k) ⟨j.val%3,by omega⟩

theorem encodeZ_at (z : Response a) (j : Fin (8*a.width)) (i : Fin 3) (k : Fin 1024) :
    encodeZ z (limb j i) k = QuadPartial.shortDigit (z j k) i := by
  have q : (⟨(limb j i).val / 3,by simp only [limb];omega⟩ : Fin (8*a.width)) = j :=
    Fin.ext (by change (3*j.val+i.val)/3 = j.val;omega)
  have r : (⟨(limb j i).val % 3,by omega⟩ : Fin 3) = i :=
    Fin.ext (by change (3*j.val+i.val)%3 = i.val;omega)
  rw [encodeZ,q,r]

theorem encodeZ_ranged (z : Response a) : Each balanced (encodeZ z) := by
  intro j k
  rw [balanced_iff,encodeZ,QuadPartial.short_centered]
  exact QuadPartial.short_bound ..

theorem encodeZ_recompose (z : Response a)
    (small : ∀ j k, (z j k).valMinAbs.natAbs ≤ 2^32) : decodeZ (a:=a) (encodeZ z) = z := by
  funext j k
  simp only [decodeZ,sum3,encodeZ_at]
  exact QuadPartial.short_recompose _ (small j k)

def Certified (z : Response a) :=
  ∀ j k, -32768 * (span : ℤ) ≤ (z j k).valMinAbs ∧ (z j k).valMinAbs ≤ 32767 * (span : ℤ)

theorem certified {c : Columns 1024 (3*(8*a.width))} (ok : Each balanced c) :
    Certified (a:=a) (decodeZ c) :=
  fun j k => sum3_bound _ (fun i => ok (limb j i) k)

theorem diff_le {u v : K} {m : ℕ} (fit : 2*m < p)
    (bound : (u.valMinAbs - v.valMinAbs).natAbs ≤ m) : (u-v).valMinAbs.natAbs ≤ m := by
  have eq : (u-v).valMinAbs = u.valMinAbs - v.valMinAbs := by
    apply (ZMod.valMinAbs_spec _ _).mpr
    rw [Int.cast_sub,ZMod.coe_valMinAbs,ZMod.coe_valMinAbs]
    exact ⟨rfl,by constructor <;> omega⟩
  rwa [eq]

theorem difference {z y : Response a} (hz : Certified z) (hy : Certified y)
    (j : Fin (8*a.width)) (k : Fin 1024) :
    (z j k - y j k).valMinAbs.natAbs ≤ 2^48-1 := by
  have h := hz j k
  have g := hy j k
  apply diff_le (by decide +kernel)
  unfold span at h g
  omega

end Cryptix.CertiAkita.QuadSuccessor

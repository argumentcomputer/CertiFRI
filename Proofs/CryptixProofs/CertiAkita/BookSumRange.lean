import Cryptix.CertiAkita.BookSumRange
import CryptixProofs.CertiAkita.BookSum

/-!
# Basis-eight terminal range equation

The low coefficient coordinates are moved before the column
coordinates. No challenge is dropped. The terminal condition is
the fp128 polynomial with the four roots k(k+1) for k < 4.
-/

noncomputable section
namespace Cryptix.CertiAkita.BookSum

open Fp128 (F q)
open Fp128.Ext (scalar)

variable {n low : ℕ} {tau0 tau rs : Array F} {bs : Array (Array F)} {image : F}

theorem point_iff :
    point? low tau0 = some tau ↔ low ≤ tau0.size ∧
      tau = tau0.extract (tau0.size - low) tau0.size ++ tau0.extract 0 (tau0.size - low) := by
  by_cases h : low ≤ tau0.size <;> simp [point?,h,eq_comm]

theorem point_size (h : point? low tau0 = some tau) : tau.size = tau0.size := by
  obtain ⟨le,rfl⟩ := point_iff.mp h
  rw [Array.size_append,Array.size_extract,Array.size_extract]
  omega

def range8 (x : K) := x * (x-2) * (x-6) * (x-12)

theorem quartic_eq (x : F) : scalar (quartic x) = range8 (scalar x) := by
  rw [quartic,scalar_mul,scalar_mul,scalar_mul,scalar_sub,scalar_sub,scalar_sub]
  rfl

theorem range8_roots (x : K) :
    range8 x = 0 ↔ x = 0 ∨ x = 2 ∨ x = 6 ∨ x = 12 := by
  simp only [range8,mul_eq_zero,sub_eq_zero,or_assoc]

theorem leaf8_iff :
    leaf8 n tau bs rs image = true ↔
    ∃ last, Accepted n 4 0 (some tau) bs rs last ∧ scalar last = range8 (scalar image) := by
  rw [leaf8,verify_iff]
  constructor
  · intro ok
    exact ⟨_,ok,quartic_eq image⟩
  · rintro ⟨last,ok,eq⟩
    have same := scalar_injective (eq.trans (quartic_eq image).symm)
    exact same ▸ ok

theorem root_iff :
    root n low tau0 bs rs image = true ↔
      ∃ t last, point? low tau0 = some t ∧
        Accepted n 4 0 (some t) bs rs last ∧ scalar last = range8 (scalar image) := by
  rw [root]
  cases h : point? low tau0 with
  | none => simp
  | some t =>
    change leaf8 n t bs rs image = true ↔ _
    rw [leaf8_iff]
    constructor
    · rintro ⟨last,ok,endEq⟩
      exact ⟨t,last,rfl,ok,endEq⟩
    · rintro ⟨_,last,eq,ok,endEq⟩
      obtain rfl := Option.some.inj eq
      exact ⟨last,ok,endEq⟩

theorem root_shape (h : root n low tau0 bs rs image = true) :
    0 < n ∧ low ≤ n ∧ tau0.size = n ∧ bs.size = n ∧ rs.size = n := by
  obtain ⟨t,_,read,ok,_⟩ := root_iff.mp h
  have fit : 0 < n ∧ t.size = n := ok.1.2
  have size := (point_size read).symm.trans fit.2
  exact ⟨fit.1,(point_iff.mp read).1.trans_eq size,size,ok.2.1,ok.2.2.1⟩

end Cryptix.CertiAkita.BookSum

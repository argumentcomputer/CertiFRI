import CryptixProofs.CertiAkita.QuadShellCancelRows
import CryptixProofs.CertiAkita.ShellDeterminant

/-!
# Nonzero determinant of the signed difference map

An integer difference of two signed-unit rows has absolute sum at
most 512 even before using their support sizes. Its nonzero integer
determinant has magnitude below p¹²⁸. The base-field determinant
therefore survives reduction and also the quadratic embedding.
-/

noncomputable section
namespace Cryptix.CertiAkita.QuadShell.Cancel

open Matrix
open QuadField (p K L)
open Separation (shift column_bound)

theorem cap : (512 : ℤ)^256 < (p : ℤ)^128 := by
  rw [show 256 = 2*128 by decide,pow_mul]
  exact pow_lt_pow_left₀ (by decide +kernel : (512 : ℤ)^2 < p)
    (by positivity) (by decide)

theorem divisor {a : Fin 256 → ℤ} {v : Fin 256 → K}
    (hv : v ≠ 0) (zero : shift (fun i => (a i : K)) *ᵥ v = 0) :
    (p : ℤ)^128 ∣ (shift a).det := by
  obtain ⟨g,monic,dg,cols⟩ := factor hv zero
  have lt : g.natDegree < 256 := by omega
  rw [← dg]
  apply divides monic lt
  intro j
  have eq : (fun i => ((shift a i j : ℤ) : K)) = fun i => shift (fun k => (a k : K)) i j := by
    funext i
    rw [shift,shift,Matrix.of_apply,Matrix.of_apply]
    split <;> simp
  rw [eq]
  exact cols j

theorem base_det {a : Fin 256 → ℤ} (ne : a ≠ 0) (small : (∑ i, |a i|) ≤ 512) :
    (shift (fun i => (a i : K))).det ≠ 0 := by
  intro bad
  obtain ⟨v,hv,zero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr bad
  have nonzero : (shift a).det ≠ 0 := Separation.Shell.nonsingular .d256 ne
  have short : |(shift a).det| < (p : ℤ)^128 :=
    (column_bound a).trans_lt ((pow_le_pow_left₀
      (Finset.sum_nonneg fun _ _ => abs_nonneg _) small _).trans_lt cap)
  exact short.not_ge (Int.le_of_dvd (abs_pos.mpr nonzero)
    ((dvd_abs ..).mpr (divisor hv zero)))

private theorem shift_map {d : ℕ} (a : Fin d → K) :
    (algebraMap K L).mapMatrix (shift a) = shift (fun i => algebraMap K L (a i)) := by
  apply Matrix.ext
  intro i j
  rw [RingHom.mapMatrix_apply,Matrix.map_apply,shift,shift,Matrix.of_apply,Matrix.of_apply]
  split
  · rfl
  · exact map_neg _ _

theorem lift_det {a : Fin 256 → K} (base : (shift a).det ≠ 0) :
    (shift (fun i => algebraMap K L (a i))).det ≠ 0 := by
  rw [← shift_map,← RingHom.map_det]
  intro bad
  apply base
  apply (algebraMap K L).injective
  rw [map_zero]
  exact bad

end Cryptix.CertiAkita.QuadShell.Cancel

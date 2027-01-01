import CryptixProofs.CertiAkita.ShellFactors
import CryptixProofs.CertiAkita.QuadField

/-!
# Factor degree for the p275 carrier

In the specified base field every irreducible factor of X²⁵⁶ + 1 has
degree 128. A multiplication matrix with a nonzero kernel therefore
has all columns divisible by a common monic degree-128 factor.
-/

noncomputable section
namespace Cryptix.CertiAkita.QuadShell.Cancel

open Polynomial Matrix
open QuadField (p K)
open Separation (modulus shift proper kills column)

theorem order_root :
    orderOf (ZMod.unitOfCoprime (p^1) (by decide +kernel : Nat.Coprime (p^1) 512)) = 128 := by
  apply orderOf_eq_prime_pow (n := 6) (p := 2)
  · intro eq
    have h := congrArg (fun a : (ZMod 512)ˣ => (a : ZMod 512)) eq
    exact absurd h (by decide +kernel)
  · apply Units.ext
    decide +kernel

theorem factor_degree {g : K[X]} (h : g ∣ modulus 256 K) (irr : Irreducible g) :
    g.natDegree = 128 := by
  have cyclo : modulus 256 K = cyclotomic 512 K := Separation.Shell.cyclotomic_eq .d256 K
  rw [cyclo] at h
  exact (natDegree_of_dvd_cyclotomic_of_irreducible (p := p) (f := 1)
    (by simp [K]) (by decide +kernel) h irr).trans order_root

theorem factor {a v : Fin 256 → K} (hv : v ≠ 0) (zero : shift a *ᵥ v = 0) :
    ∃ g : K[X], g.Monic ∧ g.natDegree = 128 ∧
      ∀ j, g ∣ Separation.encode (fun i => shift a i j) := by
  have nonunit : ¬ IsUnit (gcd (modulus 256 K) (Separation.encode a)) :=
    fun h => proper hv (((gcd_isUnit_iff _ _).mp h).dvd_of_dvd_mul_left (kills zero))
  obtain ⟨g,monic,irr,hg⟩ := exists_monic_irreducible_factor _ nonunit
  have left := hg.trans (gcd_dvd_left _ _)
  have right := hg.trans (gcd_dvd_right _ _)
  refine ⟨g,monic,factor_degree left irr,fun j => ?_⟩
  have hsub : g ∣ Separation.encode (fun i => shift a i j) - Separation.encode a * X^j.val := by
    refine left.trans (AdjoinRoot.mk_eq_mk.mp ?_)
    rw [map_mul,map_pow,AdjoinRoot.mk_X]
    exact column a j
  exact (dvd_sub_left (dvd_mul_of_dvd_left right (X^j.val))).mp hsub

end Cryptix.CertiAkita.QuadShell.Cancel

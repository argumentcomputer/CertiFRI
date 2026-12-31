import CryptixProofs.CertiAkita.SeparationMatrix
import CryptixProofs.CertiAkita.Fp128Ext

/-!
# Four independent conditions for a vanishing negacyclic product

In the deployed fp128 field, every irreducible factor of X^64+1
has degree four. If multiplication kills a nonzero vector then such
a monic factor divides every column polynomial.
-/

noncomputable section
namespace Cryptix.CertiAkita.Separation

open Polynomial Matrix Fp128

abbrev K := ZMod q
abbrev Idx := Fin 64

theorem order :
    orderOf (ZMod.unitOfCoprime (q^1) (by decide : Nat.Coprime (q^1) 128)) = 4 := by
  apply orderOf_eq_prime_pow (n := 1) (p := 2)
  · intro e
    have h := congrArg (fun a : (ZMod 128)ˣ => (a : ZMod 128)) e
    exact absurd h (by decide)
  · apply Units.ext
    decide

theorem quartic {p : K[X]} (hp : p ∣ modulus 64 K) (irr : Irreducible p) :
    p.natDegree = 4 := by
  rw [cyclo] at hp
  exact (natDegree_of_dvd_cyclotomic_of_irreducible (p := q) (f := 1)
    (by simp [K]) (by decide) hp irr).trans order

theorem column_divides {p : K[X]} {a : Idx → K}
    (hp : p ∣ modulus 64 K) (h : p ∣ encode a) (j : Idx) :
    p ∣ encode (fun i => shift a i j) := by
  have eq := column a j
  have hsub : p ∣ encode (fun i => shift a i j) - encode a * X^j.val := by
    refine hp.trans (AdjoinRoot.mk_eq_mk.mp ?_)
    rw [map_mul,map_pow,AdjoinRoot.mk_X]
    exact eq
  exact (dvd_sub_left (dvd_mul_of_dvd_left h (X^j.val))).mp hsub

theorem factor {a v : Idx → K} (hv : v ≠ 0) (zero : shift a *ᵥ v = 0) :
    ∃ p : K[X], p.Monic ∧ p.natDegree = 4 ∧
      ∀ j, p ∣ encode (fun i => shift a i j) := by
  have nonunit : ¬IsUnit (gcd (modulus 64 K) (encode a)) :=
    fun h => proper hv (((gcd_isUnit_iff _ _).mp h).dvd_of_dvd_mul_left (kills zero))
  obtain ⟨p,monic,irr,hp⟩ := exists_monic_irreducible_factor _ nonunit
  have left := hp.trans (gcd_dvd_left _ _)
  exact ⟨p,monic,quartic left irr,column_divides left (hp.trans (gcd_dvd_right _ _))⟩

end Cryptix.CertiAkita.Separation

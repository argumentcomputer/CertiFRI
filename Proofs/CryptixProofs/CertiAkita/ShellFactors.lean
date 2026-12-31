import Cryptix.CertiAkita.ShellProfile
import CryptixProofs.CertiAkita.SeparationFactor

/-!
# Irreducible factors for the four signed-unit challenge rings

The order computations use the actual prime and the power of two
above each challenge dimension. They apply to all four candidate
profiles, without assumptions about the commitment matrices.
-/

noncomputable section
namespace Cryptix.CertiAkita.Separation.Shell

open Polynomial Matrix Fp128
open Fp128.UnitShell (Profile)

def height : Profile → ℕ
  | .d256 => 3
  | .d512 => 4
  | .d1024 => 5
  | .d2048 => 6

def factorSize (p : Profile) := 2 ^ (height p + 1)

theorem dimension (p : Profile) : p.d = 16 * factorSize p := by cases p <;> rfl

instance (p : Profile) : NeZero p.d := ⟨by cases p <;> decide⟩

theorem cyclotomic_eq (p : Profile) (R : Type) [CommRing R] :
    modulus p.d R = cyclotomic (2*p.d) R := by
  have d : p.d = 2^(height p + 5) := by cases p <;> rfl
  rw [d,←Nat.pow_succ',cyclotomic_prime_pow_eq_geom_sum Nat.prime_two]
  simp [modulus, Finset.sum_range_succ,add_comm]

theorem coprime (p : Profile) : Nat.Coprime q (2*p.d) := by cases p <;> decide +kernel

def root (p : Profile) := ZMod.unitOfCoprime (q^1) ((coprime p).pow_left 1)

theorem order_root (p : Profile) : orderOf (root p) = factorSize p := by
  apply orderOf_eq_prime_pow (p := 2) (n := height p)
  · intro h
    have h' := congrArg (fun a : (ZMod (2*p.d))ˣ => (a : ZMod (2*p.d))) h
    exact absurd h' (by cases p <;> decide +kernel)
  · apply Units.ext
    cases p <;> decide +kernel

theorem factor_degree (p : Profile) {g : K[X]} (h : g ∣ modulus p.d K)
    (irr : Irreducible g) : g.natDegree = factorSize p := by
  rw [cyclotomic_eq] at h
  exact (natDegree_of_dvd_cyclotomic_of_irreducible (p := q) (f := 1)
    (by simp [K]) (coprime p) h irr).trans (order_root p)

theorem nonsingular (p : Profile) {a : Fin p.d → ℤ} (ha : a ≠ 0) : (shift a).det ≠ 0 := by
  intro bad
  obtain ⟨v,hv,zero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr bad
  have prime : Prime (modulus p.d ℤ) := by
    rw [cyclotomic_eq]
    exact (cyclotomic.irreducible (by cases p <;> decide : 0 < 2*p.d)).prime
  exact (prime.dvd_or_dvd (kills zero)).elim (proper ha) (proper hv)

theorem factor (p : Profile) {a v : Fin p.d → K}
    (hv : v ≠ 0) (zero : shift a *ᵥ v = 0) :
    ∃ g : K[X], g.Monic ∧ g.natDegree = factorSize p ∧
      ∀ j, g ∣ encode (fun i => shift a i j) := by
  have nonunit : ¬IsUnit (gcd (modulus p.d K) (encode a)) :=
    fun h => proper hv (((gcd_isUnit_iff _ _).mp h).dvd_of_dvd_mul_left (kills zero))
  obtain ⟨g,monic,irr,hg⟩ := exists_monic_irreducible_factor _ nonunit
  have left := hg.trans (gcd_dvd_left _ _)
  have right := hg.trans (gcd_dvd_right _ _)
  refine ⟨g,monic,factor_degree p left irr,fun j => ?_⟩
  have hsub : g ∣ encode (fun i => shift a i j) - encode a * X^j.val := by
    refine left.trans (AdjoinRoot.mk_eq_mk.mp ?_)
    rw [map_mul,map_pow,AdjoinRoot.mk_X]
    exact column a j
  exact (dvd_sub_left (dvd_mul_of_dvd_left right (X^j.val))).mp hsub

end Cryptix.CertiAkita.Separation.Shell

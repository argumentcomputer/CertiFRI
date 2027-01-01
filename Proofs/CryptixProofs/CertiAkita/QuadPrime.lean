import Cryptix.CertiAkita.QuadField
import Mathlib.Tactic.Primality
import Mathlib.NumberTheory.LegendreSymbol.Basic

/-!
# Primality and the TwoNr basis for the candidate opening field

The Lucas witnesses and Euler's criterion are both checked in Lean.
The selected base has residue 5 modulo 8, as required by this basis.
-/

namespace Cryptix.CertiAkita.QuadField

theorem p_prime : Nat.Prime p := by
  unfold p
  primality (cert := .witnesses [
    .lucas { root := 2, primeFactors := [2, 5, 1051, 16188504610891458775612493217496109] },
    .lucas { root := 7, primeFactors := [2, 3, 5, 7] },
    .lucas { root := 2, primeFactors := [2, 347, 19449893, 599653055161190634931837] },
    .lucas { root := 2, primeFactors := [2, 173] },
    .lucas { root := 3, primeFactors := [2, 7, 11, 63149] },
    .lucas { root := 5, primeFactors := [2, 3, 23, 229, 3162526924251580253] },
    .lucas { root := 2, primeFactors := [2, 43] },
    .lucas { root := 2, primeFactors := [2, 15787] },
    .lucas { root := 6, primeFactors := [2, 3, 19] },
    .lucas { root := 2, primeFactors := [2, 23, 43, 799425410579267] },
    .lucas { root := 2, primeFactors := [2, 3, 877] },
    .lucas { root := 2, primeFactors := [2, 37, 694609, 15552701] },
    .lucas { root := 2, primeFactors := [2, 3, 73] },
    .lucas { root := 13, primeFactors := [2, 3, 29, 499] },
    .lucas { root := 2, primeFactors := [2, 5, 29, 31, 173] },
    .lucas { root := 7, primeFactors := [2, 3, 83] }])

instance primeFact : Fact (Nat.Prime p) := ⟨p_prime⟩

abbrev K := ZMod p

theorem two_ne : (2 : K) ≠ 0 := by decide +kernel

theorem two_not_square : ¬ IsSquare (2 : K) := by
  have h : ((2 : ℕ) : K) ≠ 0 := by exact_mod_cast two_ne
  have hs : ¬ IsSquare ((2 : ℕ) : ZMod p) := by
    rw [ZMod.euler_criterion p h, ← Nat.cast_pow, ← Nat.cast_one (R := ZMod p),
      ZMod.natCast_eq_natCast_iff', ← Mathlib.Tactic.Primality.powMod_def]
    decide +kernel
  exact_mod_cast hs

instance nonsquareFact : Fact (¬ IsSquare (2 : K)) := ⟨two_not_square⟩

end Cryptix.CertiAkita.QuadField

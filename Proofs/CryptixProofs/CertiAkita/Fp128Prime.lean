import Cryptix.CertiAkita.Fp128
import Mathlib.Tactic.Primality

/-!
# Primality of the pinned Akita field

The Lucas certificate targets the modulus used by the executable fp128
decoder. Each entry supplies a primitive root and the distinct prime
factors of the corresponding predecessor. Mathlib verifies the powers
and multiplicities and proves the small prime leaves.
-/

namespace Cryptix.CertiAkita.Fp128

/-- The modulus for the fp128 schedules is prime. -/
theorem q_prime : Nat.Prime q := by
  unfold q
  primality (cert := .witnesses [
    .lucas { root := 7, primeFactors := [2, 3, 5, 6635108027, 151955935914427270231] },
    .lucas { root := 2, primeFactors := [2, 3317554013] },
    .lucas { root := 2, primeFactors := [2, 17, 48787559] },
    .lucas { root := 7, primeFactors := [2, 127, 241, 797] },
    .lucas { root := 3, primeFactors := [2, 3, 5, 11, 7013, 5306461, 12373567] },
    .lucas { root := 2, primeFactors := [2, 1753] },
    .lucas { root := 7, primeFactors := [2, 3, 73] },
    .lucas { root := 2, primeFactors := [2, 3, 5, 59, 1499] },
    .lucas { root := 2, primeFactors := [2, 7, 107] },
    .lucas { root := 13, primeFactors := [2, 3, 137, 15053] },
    .lucas { root := 2, primeFactors := [2, 53, 71] }])

/-- The zero-product law used by the column-opening bound, directly
on the verifier's canonical residues. -/
theorem mul_eq_zero (a b : F) (h : a * b = 0) : a = 0 ∨ b = 0 := by
  have hd : q ∣ a.val * b.val :=
    Nat.dvd_of_mod_eq_zero (congrArg Fin.val h)
  rcases q_prime.dvd_mul.mp hd with ha | hb
  · exact Or.inl (Fin.ext (Nat.eq_zero_of_dvd_of_lt ha a.isLt))
  · exact Or.inr (Fin.ext (Nat.eq_zero_of_dvd_of_lt hb b.isLt))

end Cryptix.CertiAkita.Fp128

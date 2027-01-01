import CryptixProofs.CertiAkita.LinkSignRate

/-!
# Concrete sign-probe failure budget

These are fractions of independent uniform sign vectors for a fixed
matrix. No claim about transcript generation or authentication of a
claimed probe value is needed for this calculation.
-/

noncomputable section
namespace Cryptix.CertiAkita.LinkSign


open Cryptix.CertiFRI.Oracle

theorem eps_704 : (3/4 : ℝ)^704 ≤ 1/2^290 := by
  rw [div_pow,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  have bound : (3 : ℕ)^704 * 2^290 ≤ 4^704 := by decide +kernel
  exact_mod_cast bound

variable {I J : Type*} [DecidableEq I] [DecidableEq J] [Fintype I] [Fintype J]

theorem rate_704 (X : I → J → K) (bad : Bad X) :
    FractionLE (fun draws : Fin 704 → Draw I J => ∀ j, Good X (draws j)) (1/2^290) :=
  (many_rate X bad 704).mono_right eps_704

theorem false_accept_704 (X : I → J → K) :
    FractionLE (fun draws : Fin 704 → Draw I J =>
      Bad X ∧ ∀ j, Good X (draws j)) (1/2^290) := by
  by_cases bad : Bad X
  · exact (rate_704 X bad).mono_left fun _ ok => ok.2
  · exact (FractionLE.false.mono_right (by positivity : (0 : ℝ) ≤ 1/2^290)).mono_left
      fun _ ok => bad ok.1

/-- Signed claims must be bounded and equal the field probe on each draw.
Their choice may depend on the entire draw vector. -/
theorem reported_rate (X : I → J → K)
    (report : (Fin 704 → Draw I J) → Fin 704 → ℤ) :
    FractionLE (fun draws : Fin 704 → Draw I J =>
      Bad X ∧ ∀ j, (report draws j).natAbs ≤ 2^83 ∧
        (report draws j : K) = probe X (draws j).1 (draws j).2) (1/2^290) := by
  apply (false_accept_704 X).mono_left
  rintro draws ⟨bad,ok⟩
  exact ⟨bad,fun j => good_of_cast (ok j).1 (ok j).2⟩

end Cryptix.CertiAkita.LinkSign

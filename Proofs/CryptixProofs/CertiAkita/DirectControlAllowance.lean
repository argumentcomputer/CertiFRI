import CryptixProofs.CertiAkita.DirectControlSplit

/-!
# Size of the full-digest recording term

The additional classical verifier may spend up to 105,000
queries for one family. In the stated range the cubic term and
the loss for recording all those queries together contribute at
most 2⁻⁹⁶ times the existing squared scale.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Control

open Fork.Tail (scale oracleFactor)

def recording (b m : ℕ) :=
  8 * ((b+1+m : ℕ) : ℝ)^3 / 2^512 + 2 * (m : ℝ)/2^512

private theorem comparison (N m z : ℝ) (nz : 1 ≤ N) (le : m ≤ N)
    (high : N ≤ 2^129) (close : N ≤ 2048*z) :
    8*N^3 / 2^512 + 2*m / 2^512 ≤ 1/2^96 * (z / 2^128)^2 := by
  have pos : 0 ≤ N := zero_le_one.trans nz
  have small : m ≤ N^3 := le.trans (by
    simpa using (pow_le_pow_right₀ nz (show 1 ≤ 3 by decide)))
  have square := pow_le_pow_left₀ pos close 2
  calc
    _ ≤ 10*N^3/2^512 := by rw [← add_div];gcongr;linarith only [small]
    _ ≤ 10*(2^129 * (2048*z)^2)/2^512 := by
      rw [show N^3 = N*N^2 by ring]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (mul_le_mul high square (sq_nonneg _) (by positivity))
          (by norm_num)) (by positivity)
    _ ≤ _ := by
      rw [show (2:ℝ)^512 = (2^256)^2 by rw [← pow_mul],mul_pow,div_pow]
      norm_num
      linarith only [sq_nonneg z]

theorem recording_small (b m : ℕ) (cap : b ≤ 2^128) (queries : m ≤ 105000) :
    recording b m ≤ 1/2^96 * scale b := by
  exact comparison _ _ _ (by exact_mod_cast (show 1 ≤ b+1+m by omega))
    (by exact_mod_cast (show m ≤ b+1+m by omega))
    (by exact_mod_cast (show b+1+m ≤ 2^129 by omega))
    (by exact_mod_cast (show b+1+m ≤ 2048*(b+81) by omega))

theorem recording_factor (a : Profile) : oracleFactor a + 1/2^96 ≤ 3/20 := by
  obtain ⟨a26,a27,c30⟩ := Fork.Tail.coefficients
  cases a <;> norm_num [a26,a27,c30]

private theorem absorb (z b : ℝ) (pos : 0 ≤ z) (le : 19*z ≤ 20*b) :
    3/20*(z/2^128)^2 ≤ 1/6*(b/2^128)^2 := by
  have square := pow_le_pow_left₀ (by positivity) le 2
  rw [mul_pow,mul_pow] at square
  rw [div_pow,div_pow]
  norm_num at square ⊢
  linarith only [square,sq_nonneg b]

def slice (b : ℕ) : ℝ := 1/6 * ((b : ℝ)/2^128)^2

theorem recording_price (a : Profile) (b m : ℕ) (lower : 1592 ≤ b)
    (cap : b ≤ 2^128) (queries : m ≤ 105000) :
    recording b m + oracleFactor a * scale b ≤ slice b := by
  refine (add_le_add (recording_small b m cap queries) le_rfl).trans ?_
  rw [← add_mul,add_comm (1/2^96 : ℝ)]
  refine (mul_le_mul_of_nonneg_right (recording_factor a) (sq_nonneg _)).trans ?_
  exact absorb _ _ (by positivity) (by
    exact_mod_cast (show 19*(b+81) ≤ 20*b by omega))

theorem enough {W : Type} (C : ExtractMeter.Strategy W) (R L : ℕ) :
    1592 ≤ reserved C R L := by
  rw [reserved_eq,Nat.add_mul,Nat.one_mul]
  omega

end Cryptix.CertiAkita.Direct.Control

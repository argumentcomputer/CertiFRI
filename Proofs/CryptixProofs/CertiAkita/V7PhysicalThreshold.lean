import CryptixProofs.CertiAkita.V7Price
import CryptixProofs.CertiAkita.V7Coeff

/-!
# Johnson agreement for the variable-length physical transcript

A measured opening can choose a fold count. To cover all 33 candidate
counter rounds we use a slightly smaller agreement threshold in the
blowup-eight physical analysis. This affects only proof events and
prices. The byte verifier and independently indexed bank theorem keep
their original parameters. The increased curve coefficient is explicit.
-/

noncomputable section
namespace Cryptix.CertiAkita.V7.Schedule

open Cryptix.CertiFRI Cryptix.CertiFRI.CurveListCAProof
open Cryptix.CertiFRI.P3.Exec (curveListRatioBound)

set_option exponentiation.threshold 1024

def physicalTheta : Schedule → ℝ
  | .inner => 105 / 256
  | .wide => 5 / 16
  | .ep1 => 19 / 64

def physicalPrice : Schedule → ℕ
  | .inner => 5400000
  | .wide => 3000000
  | .ep1 => 6000000

theorem physical_range (s : Schedule) : 0 < s.physicalTheta ∧ s.physicalTheta ≤ 1 := by
  cases s <;> norm_num [physicalTheta]

theorem physical_gap (s : Schedule) : (1/2:ℝ)^s.lb < s.physicalTheta^2 := by
  cases s <;> norm_num [physicalTheta,lb]

theorem physical_list (s : Schedule) :
    (s.physicalTheta - (1/2:ℝ)^s.lb) /
      (s.physicalTheta^2 - (1/2:ℝ)^s.lb) < ((10:ℕ):ℝ) + 1 := by
  cases s <;> norm_num [physicalTheta,lb]

theorem physical_coeff (s : Schedule) {n d : ℕ} (hd : 256 ≤ d) (hn : n = 2^s.lb*d) :
    curveListCoeff n d ⌈s.physicalTheta * (n:ℝ)⌉₊ ≤ s.physicalPrice*n := by
  have scale {x B : ℕ} (le : x ≤ s.physicalPrice * B) (eq : n = B*d) :
      x*d ≤ s.physicalPrice*n := by rw [eq,← Nat.mul_assoc];exact Nat.mul_le_mul_right d le
  cases s with
  | inner =>
    have h : curveListCoeff n d ⌈((105:ℝ)/256)*(n:ℝ)⌉₊ ≤ curveListRatioBound 8 6 19 * d := by
      simpa only [Nat.cast_ofNat] using coeff_ceil (p := 105) (q := 256) (R := 6) (L := 19)
        (B := 8) hd (by decide) hn (by decide) (by decide) (by decide) (by decide)
    exact h.trans (scale (B := 8) (by decide) hn)
  | wide => exact (coeff_lb4_ceil hd hn).trans (scale (B := 16) (by decide) hn)
  | ep1 => exact (coeff_ep1_ceil hd hn).trans (scale (B := 16) (by decide) hn)

def terminalRate : ℝ := (3/4) / 2^268

theorem terminal_rate (s : Schedule) : s.physicalTheta^187 / 2^28 ≤ terminalRate := by
  cases s <;> norm_num [physicalTheta,terminalRate]

theorem terminal_le : terminalRate ≤ allowance := by norm_num [terminalRate,allowance]

end Cryptix.CertiAkita.V7.Schedule

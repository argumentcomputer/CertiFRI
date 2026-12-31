import CryptixProofs.CertiAkita.V7Coeff
import CryptixProofs.CertiAkita.V7Arity

/-!
# Actual layout-8 tensor transcripts and multi-arity Johnson soundness

The numerical floor is the one implemented by the Ix decoder. There
is no replacement of its query count, maximum arity or final degree.
All schedule premises are explicit in this shape-level statement.
-/

noncomputable section
namespace Cryptix.CertiAkita.V7.Schedule

open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Exec
open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Exec.Stark
open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.PcsRbr Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.P3.Exec Cryptix.CertiFRI.P3.GoldilocksExt5

theorem coefficient (s : Schedule) : s.Coeff := by
  intro n d hd hn
  have scale {x B : ℕ} (le : x ≤ s.price * B) (eq : n = B*d) :
      x*d ≤ s.price*n := by rw [eq,← Nat.mul_assoc];exact Nat.mul_le_mul_right d le
  cases s with
  | inner => exact (coeff_lb3_ceil hd hn).trans (scale (B := 8) (by decide) hn)
  | wide => exact (coeff_lb4_ceil hd hn).trans (scale (B := 16) (by decide) hn)
  | ep1 => exact (coeff_ep1_ceil hd hn).trans (scale (B := 16) (by decide) hn)

theorem pcs {s : Schedule} {p : FriParams} (ad : s.Admits p)
    (shape : ClaimShape) (arities : List ℕ)
    (height : logMaxHeight p.logBlowup shape ≤ s.height)
    (pos : ∀ a ∈ arities, 0 < a)
    (full : arities.sum + p.logFinalHeight = logMaxHeight p.logBlowup shape)
    (width : tensorNumChallenges (maxWidth shape) +
      tensorNumChallenges (maxOpeningsPerHeight p.logBlowup shape) ≤ 32) :
    let wf := goldilocksExt5_wellFormed p shape (height.trans s.height_le)
    let le : arities.sum ≤ logMaxHeight p.logBlowup shape := by omega
    let m := modelParamsMulti goldilocksExt5_fieldModel p shape arities wf pos le
    RbrSound (m.rounds + 2)
      (grindDoomed (powBitsMulti p arities)
        (PcsRbr.doomedTensorMulti m.ldt m.shift (tensorCoordMulti p shape arities) s.theta m.queries))
      (fun _ => allowance) := by
  intro wf le m
  have gap' : (1/2:ℝ)^p.logBlowup < s.theta^2 := by rw [ad.1];exact s.gap
  refine rbrSound_pcsTensorMulti_johnson_log_of_curveListCA goldilocksExt5_fieldModel p
    shape arities wf pos le curveListCA_fp5 full s.theta_range.1 s.theta_range.2 gap'
    (s.ceiling_nonneg (logMaxHeight p.logBlowup shape)) (batch ad full s.coefficient)
    (fold ad full s.coefficient) ?_ ?_ ?_ ad.query
  · simpa only [loss,lj,ad.1] using s.capacity _ _ height width
  · simpa only [loss,lj,ad.1,mul_assoc] using s.alpha _ _ height width
  · rw [ad.2.2.1,pow_zero,div_one]
    simpa only [loss,lj,ad.1] using s.beta _ height

end Cryptix.CertiAkita.V7.Schedule

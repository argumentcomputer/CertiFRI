import CryptixProofs.CertiAkita.V7TensorLawShape
import CryptixProofs.CertiAkita.V7PhysicalCurve

/-!
# Fixed-input tensor challenge law at the physical Johnson threshold

The model claims and their committed rows are fixed. The tensor
argument alone varies. The rate applies when the claims already
fail, and hence also to the event which explicitly tests that failure.
-/

noncomputable section
namespace Cryptix.CertiAkita.V7.TensorLaw

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Exec
open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.PcsRbr
open Cryptix.CertiFRI.P3.Exec Cryptix.CertiFRI.P3.GoldilocksExt5
open Oracle (FractionLE)
open DrawPins (Rows)
open PcsStep (Run)
open PhysicalCurve (ceiling loss)
open CurveListCAProof (curveListThreshold)

def event (s : Schedule) (u : Run) (com : Rows) (r : TensorChal Fp5Model u.W u.M) :=
  u.BadClaims com s.physicalTheta ∧ ({u with r} : Run).TensorMiss com s.physicalTheta

def batch (s : Schedule) (u : Run) : ℝ :=
  ((tensorNumChallenges u.W + tensorNumChallenges u.M : ℕ) : ℝ) *
    ((ceiling s u.P.n + 2 * loss s u.P.n) / Fintype.card Fp5Model)

variable {s : Schedule} {u : Run} {com : Rows} (g : Geometry u s)

include g

theorem batch_le : batch s u ≤ RecoverPrice.tensorRate s := by
  rw [batch,←mul_div_assoc]
  exact PhysicalCurve.alpha s _ _ g.height g.width

theorem shifted (j : ℕ) (hj : j ≤ u.P.rounds) :
    Tensor2DMCA ((u.P.ldt.domain j).image (u.P.shift * ·)) (u.P.ldt.degree j)
      u.W u.M s.physicalTheta (batch s u) := by
  have eq := Finset.card_image_of_injective (u.P.ldt.domain j)
    (mul_right_injective₀ u.P.shift_ne)
  have ne : ((u.P.ldt.domain j).image (u.P.shift * ·)).Nonempty :=
    Finset.card_pos.mp (by rw [eq,Geometry.size]; exact pow_pos two_pos _)
  have threshold : (curveListThreshold (u.P.ldt.domain j).card (u.P.ldt.degree j)
      ⌈s.physicalTheta * ((u.P.ldt.domain j).card : ℝ)⌉₊ 2 : ℝ) ≤ ceiling s u.P.n := by
    rw [Geometry.size,Compiled.MultiParams.ldt_degree,g.degree,Nat.cast_pow,Nat.cast_ofNat]
    exact PhysicalCurve.batch g.blowup j hj
  have h := tensor2DMCA_johnson_of_curveListCA_of_card_le curveListCA_fp5 _ ne _ u.W u.M
    s.physical_range.1 s.physical_range.2 (by rw [eq]; exact g.rate j) s.physical_gap
    (by rw [eq]; exact threshold) (by rw [eq]; exact Geometry.size_le u j)
    (PhysicalCurve.capacity s _ _ g.height g.width)
  simpa only [batch,loss,PhysicalCurve.lj,mul_assoc] using h

theorem rate_of_bad (bad : u.BadClaims com s.physicalTheta) :
    FractionLE (fun r => ({u with r} : Run).TensorMiss com s.physicalTheta)
      (RecoverPrice.tensorRate s) := by
  exact ClaimsFailMulti.fractionLE_close_tensor (coord := u.coord) (εα := fun _ => batch s u)
    bad u.P.shift_ne (fun j _ => g.inj j) (shifted g) (fun _ _ => batch_le g)

theorem rate : FractionLE (event s u com) (RecoverPrice.tensorRate s) := by
  by_cases bad : u.BadClaims com s.physicalTheta
  · exact (rate_of_bad g bad).mono_left fun _ h => h.2
  · exact (FractionLE.false.mono_right (RecoverPrice.tensor_nonneg s)).mono_left
      fun _ h => bad h.1

end Cryptix.CertiAkita.V7.TensorLaw

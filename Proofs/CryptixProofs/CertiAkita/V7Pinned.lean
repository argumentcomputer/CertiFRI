import CryptixProofs.CertiAkita.V7Multi
import CryptixProofs.CertiFRI.P3.GoldilocksExt3JohnsonPinnedMulti

/-!
# Multi-arity soundness for the pinned Fp5 batch

The proof uses the shape of each supported pinned view, with the
correct height budget for its branch of the verifier. The empty-shape
helper is polymorphic in the field model. The instance below uses
GoldilocksExt5, including for the special 136-query case.
-/

noncomputable section
namespace Cryptix.CertiAkita.V7

open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Exec
open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Exec.Stark
open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.PcsRbr Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.P3.Exec Cryptix.CertiFRI.P3.GoldilocksExt5
open Cryptix.CertiFRI.Qrom

variable {s : Schedule} {sys : System Goldilocks Digest64}
  (ad : s.Admits sys.fri) (degree : sys.maxLogDegree ≤ s.maximum)

theorem Schedule.list (s : Schedule) : s.lj < ((10:ℕ):ℝ) + 1 := by
  cases s <;> norm_num [Schedule.lj,Schedule.theta,Schedule.lb]

include ad degree

theorem pinned (hcap : 0 < sys.fri.maxLogArity)
    (v : ShardView Goldilocks GoldilocksExt5 Digest64 Fp5Model) (hs : SupportedP starkModel sys v) :
    RbrSound ((hs.paramsMulti hcap).rounds + 2)
      (grindDoomed (powBitsMulti sys.fri (scheduleOfShape sys.fri (v.pshape starkModel sys)))
        (PcsRbr.doomedTensorMulti (hs.paramsMulti hcap).ldt (hs.paramsMulti hcap).shift
          (pinTensorCoordMulti starkModel sys hs hcap) s.theta (hs.paramsMulti hcap).queries))
      (fun _ => allowance) := by
  refine GoldilocksExt3.rbrSound_pcsTensorPMulti_of_nonempty hcap
    (by unfold allowance;positivity) s.theta_range.2 v hs fun hne => ?_
  have valid := scheduleValid_scheduleOfShape hcap hne hs.final
  have height := hs.height
  have upper : sys.maxLogDegree + sys.fri.logBlowup ≤ s.height :=
    (Nat.add_le_add degree ad.1.le).trans_eq s.maximum_eq
  exact Schedule.pcs ad _ _ (height.trans upper) (scheduleOfShape_pos hcap)
    (scheduleValid_iff.mp valid).2.1 hs.cap

theorem step {fslots slots width : ℕ} (f : 32 ≤ fslots) (q : sys.fri.numQueries + 1 ≤ slots)
    (w : 32 ≤ width) :
    PinPcsStep (pinPcsMulti (fslots := fslots) (slots := slots) (width := width)
      starkModel sys s.theta) allowance := by
  have cap : 0 < sys.fri.maxLogArity := Nat.lt_trans (by decide) ad.multi
  exact pinPcsStep_multi cap (by unfold allowance;positivity) f q w
    (by rw [ad.2.2.1];exact Nat.zero_le _)
    (by rw [ad.2.2.2.1];omega) (pinned ad degree cap)

end Cryptix.CertiAkita.V7

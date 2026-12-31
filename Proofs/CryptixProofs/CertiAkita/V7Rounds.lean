import CryptixProofs.CertiAkita.V7Pinned

/-!
# Round error for the pinned v7 interaction

The message and challenge lists come from the same transcript. The
separate premise on the five numerical STARK terms will be discharged
by the executable bound checker for a fixed system and batch limits.
-/

noncomputable section
namespace Cryptix.CertiAkita.V7

open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Exec
open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Exec.Stark
open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.PcsRbr Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.P3.Exec Cryptix.CertiFRI.P3.GoldilocksExt5
open Cryptix.CertiFRI.Qrom

abbrev Msg := IMsg Goldilocks GoldilocksExt5 Digest64 Fp5Model
abbrev Coins (fslots slots width : ℕ) := UTensorAns Fp5Model fslots slots width
abbrev System5 := System Goldilocks Digest64
abbrev Variant5 := Variant Goldilocks GoldilocksExt5 Digest64

def doomed (s : Schedule) (sys : System5) (v : Variant5) (b : Bounds)
    {fslots slots width : ℕ} (i : ℕ)
    (t : Transcript Msg (fun _ => Coins fslots slots width) i) :=
  sdoomedPinnedL starkModel sys v s.theta b
    (pinPcsMulti starkModel sys s.theta) (transcriptMsgs t) (transcriptChals t)

private theorem same_length {C M : Type} {i : ℕ} (t : Transcript M (fun _ => C) i) :
    (transcriptChals t).length = (transcriptMsgs t).length := by
  induction t with
  | nil => rfl
  | snoc t m c ih =>
    simp only [transcriptChals,transcriptMsgs,List.length_append,List.length_singleton,ih]

def RoundBudget (sys : System5) (b : Bounds) :=
  ∀ i, roundErrP starkModel sys b 10 allowance i ≤ allowance

variable {s : Schedule} {sys : System5} {b : Bounds} {fslots slots width : ℕ}

theorem batch (ad : s.Admits sys.fri) (degree : sys.maxLogDegree ≤ s.maximum)
    (limits : RoundBudget sys b) (f : 32 ≤ fslots) (q : sys.fri.numQueries+1 ≤ slots)
    (w : 32 ≤ width) (v : Variant5) (r : ℕ) :
    RbrSound r (doomed s sys v b (fslots := fslots) (slots := slots) (width := width))
      (fun _ => allowance) := by
  have hg : (1/2:ℝ)^sys.fri.logBlowup < s.theta^2 := by rw [ad.1];exact s.gap
  have hl : (s.theta - (1/2:ℝ)^sys.fri.logBlowup) /
      (s.theta^2 - (1/2:ℝ)^sys.fri.logBlowup) < ((10:ℕ):ℝ) + 1 := by
    rw [ad.1];exact s.list
  intro i _ t m hd
  have bound := fractionLE_sdoomedPinnedL (by unfold allowance;positivity)
    s.theta_range.1 s.theta_range.2 hg hl f (step ad degree f q w) (same_length t) m hd
  exact bound.mono_right (limits _)

end Cryptix.CertiAkita.V7

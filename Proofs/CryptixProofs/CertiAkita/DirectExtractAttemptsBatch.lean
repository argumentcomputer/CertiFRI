import CryptixProofs.CertiAkita.DirectExtractAttemptsWindow

/-!
# Sequential ragged accounting for a shared attempt cap

The number of executions is determined by the realized history. No
product of the global cap and the number of coordinates is charged.
Widths here are reusable workspace. Persistent buffers are added
separately at the site level.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Attempts

open Cryptix.CertiFRI.Qrom
open Cryptix.CertiBlake2b (Digest64)
open Meter (Step Cost Word)
open LinkDigest (Space)
open TraceLine (Hash)
open ExtractMeter (Strategy keyWidth refreshTicks)
open Extract (Site Draw Replies)
open Shallow.ShellAdvantage.Shared (Delays count)
open scoped Classical

variable {m : ℕ}

def repeatCost (cap : Cost) (n : ℕ) : Cost :=
  ⟨n*cap.time,cap.width,n*cap.calls⟩

def batch (used : Fin m → ℕ) (run : ∀ i, Fin (used i) → Cost) : Cost :=
  ⟨∑ i, ∑ j, (run i j).time,
   Finset.univ.sup fun i => Finset.univ.sup fun j => (run i j).width,
   ∑ i, ∑ j, (run i j).calls⟩

private theorem sum_le {R limit : ℕ} {used : Fin m → ℕ}
    (fit : ∑ i, used i ≤ R) (f : ∀ i, Fin (used i) → ℕ)
    (le : ∀ i j, f i j ≤ limit) : (∑ i, ∑ j, f i j) ≤ R*limit := by
  refine le_trans ?_ (Nat.mul_le_mul_right _ fit)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  have h := Finset.sum_le_sum (s := Finset.univ) fun j _ => le i j
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] using h

theorem fits_batch {R : ℕ} {used : Fin m → ℕ} {cap : Cost}
    {run : ∀ i, Fin (used i) → Cost}
    (fit : ∑ i, used i ≤ R) (each : ∀ i j, (run i j).Fits cap) :
    (batch used run).Fits (repeatCost cap R) :=
  ⟨sum_le fit (fun i j => (run i j).time) (fun i j => (each i j).1),
    by
      simp only [batch,repeatCost]
      apply Finset.sup_le
      intro i _
      apply Finset.sup_le
      intro j _
      exact (each i j).2.1,
    sum_le fit (fun i j => (run i j).calls) (fun i j => (each i j).2.2)⟩

def hold (bits : ℕ) (c : Cost) : Cost :=
  ⟨c.time,bits + c.width,c.calls⟩

theorem hold_mono {a b : Cost} (h : a.Fits b) (bits : ℕ) :
    (hold bits a).Fits (hold bits b) :=
  ⟨h.1,Nat.add_le_add_left h.2.1 bits,h.2.2⟩

variable {W : Type} [Fintype W] (A : Strategy W) (C : Callback W)

/-- The anchor has no refreshed bus or measured-slot prefetch. -/
def anchor (w : W) (H : Hash) : Cost :=
  (A.portCost C.format).seq (C.compiled.plan.actual C.cap (C.trail w H))

def anchorCap := (A.portCost C.format).seq (C.compiled.plan.reserve C.cap)

theorem anchor_fits (w : W) (H : Hash) :
    (anchor A C w H).Fits (anchorCap A C) :=
  Cost.Fits.seq ⟨le_rfl,le_rfl,le_rfl⟩
    (C.compiled.plan.fits (C.actual w H) (C.records w H).2.2)

theorem anchor_calls (w : W) (H : Hash) :
    (anchor A C w H).calls = A.calls + (C.trail w H).log.length := by
  change A.calls + (0 + (C.trail w H).log.length) = _
  rw [Nat.zero_add]

/-- One stored record per axis for the original labels and answers,
one anchor and one successful reply per axis. The retained reply words
are separate from the later attempts' reused workspace. -/
def storage (v : Site) (W : Type) [Fintype W] :=
  v.width * (keyWidth + 512) + Meter.bits W + v.width * (512 + Meter.bits W)

/-- Fixed labels supplied by the selected parent. Load each address
and a blank digest, issue one call and copy the answer to the cache. -/
def cacheCost (v : Site) : Cost :=
  ⟨v.width * (keyWidth + 512 + 1 + 512),keyWidth+512,v.width⟩

/-- The per-attempt control registers hold a copy of the cached
address, its old answer, the external random digest, and clean
scratch. The 267-bit slot comparison uses the same scratch before
the quantum tape runs. Include the decision bit and conservatively
copy the candidate into its retained slot only after success. -/
def control (W : Type) [Fintype W] : Cost :=
  ⟨keyWidth + 2*512 + (keyWidth+1) + 2*267 + 1 + 512 + Meter.bits W,
    keyWidth + 2*512 + (keyWidth+1) + 1, 0⟩

/-- A new preparation is paid even when the slot repeats. -/
def prepared : Cost :=
  let p := A.portCost C.format
  ⟨keyWidth + 512 + Meter.bits W + ExtractMeter.ticks keyWidth A.tape + Meter.bits W,
    p.width + (control W).width,A.calls⟩

theorem prepared_time :
    (prepared A C).time = keyWidth + 512 + Meter.bits W +
      (A.tape.length + A.calls * (2*keyWidth + 2*512)) + Meter.bits W := by
  rw [prepared,ExtractMeter.timing,A.tape_calls]

def execution (w : W) (G : Hash) :=
  ((control W).seq (prepared A C)).seq
    (ExtractMeter.padded (C.compiled.plan.actual C.cap (C.trail w G)))

def attemptCap :=
  ((control W).seq (prepared A C)).seq (ExtractMeter.padded (C.compiled.plan.reserve C.cap))

theorem attempt_fits (w : W) (G : Hash) :
    (execution A C w G).Fits (attemptCap A C) :=
  Cost.Fits.seq ⟨le_rfl,le_rfl,le_rfl⟩
    (ExtractMeter.padded_mono (C.compiled.plan.fits (C.actual w G) (C.records w G).2.2))

theorem execution_calls (w : W) (G : Hash) :
    (execution A C w G).calls = A.calls + (C.trail w G).log.length := by
  change 0 + A.calls + (0 + (C.trail w G).log.length) = _
  rw [Nat.zero_add,Nat.zero_add]

theorem attemptCap_calls : (attemptCap A C).calls = A.calls + C.cap := by
  change 0 + A.calls + (0 + C.cap) = _
  rw [Nat.zero_add,Nat.zero_add]

theorem anchorCap_calls : (anchorCap A C).calls = A.calls + C.cap := by
  change A.calls + (0 + C.cap) = _
  rw [Nat.zero_add]

end Cryptix.CertiAkita.Direct.Attempts

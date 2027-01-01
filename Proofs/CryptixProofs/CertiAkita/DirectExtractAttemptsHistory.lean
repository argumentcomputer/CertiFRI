import CryptixProofs.CertiAkita.DirectExtractAttemptsBatch
import CryptixProofs.CertiAkita.DirectExtractAttemptsLaw

/-!
# All histories under the shared stopping budget

There is one ordinary anchor. On rejection no coordinate is prefetched
and no neighbor is prepared. Otherwise a single lane window serves the
entire site, including failed attempts on an exhausted coordinate.
The controller supplies an attempt history with the stated total cap.
Its own resource allowance can be composed separately.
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


structure History (W : Type) (v : Site) where
  used : Fin v.width → ℕ
  attempts : ∀ i, Fin (used i) → Draw W

variable {W : Type} [Fintype W] (v : Site) (A : Strategy W) (C : Callback W)
  (H : Hash) (w : W) (z : History W v)

def candidate (i : Fin v.width) (j : Fin (z.used i)) :=
  let y := z.attempts i j
  execution A C y.2 (adjusted v H (fill v H) i y.1)

/-- Hold the cached original answers, the successful measurements and
the one-bit slot comparison until a callback returns. No success flag
is used to filter the cost sum. -/
def afterCache :=
  let save : Cost := ⟨Meter.bits W,Meter.bits W,0⟩
  hold (storage v W + 1)
    ((save.seq (cacheCost v)).seq (batch z.used (candidate v A C H z)))

def afterCap (R : ℕ) :=
  let save : Cost := ⟨Meter.bits W,Meter.bits W,0⟩
  hold (storage v W + 1)
    ((save.seq (cacheCost v)).seq (repeatCost (attemptCap A C) R))

def session :=
  ((anchor A C w H).seq ⟨1,1,0⟩).seq
    (if C.result w H then afterCache v A C H z else ⟨0,0,0⟩)

def reserve (R : ℕ) :=
  ((anchorCap A C).seq ⟨1,1,0⟩).seq (afterCap v A C R)

theorem fits {R : ℕ} (total : ∑ i, z.used i ≤ R) :
    (session v A C H w z).Fits (reserve v A C R) := by
  refine Cost.Fits.seq (Cost.Fits.seq (anchor_fits ..) ⟨le_rfl,le_rfl,le_rfl⟩) ?_
  split
  · refine hold_mono (Cost.Fits.seq ⟨le_rfl,le_rfl,le_rfl⟩ (fits_batch total ?_)) _
    intro i j
    exact attempt_fits ..
  · exact ⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩

theorem rejected (bad : ¬ C.pass w H) :
    session v A C H w z = (anchor A C w H).seq ⟨1,1,0⟩ := by
  have no : ¬ C.result w H = true := by rwa [C.result_eq]
  rw [session,ite_eq_right no]
  simp only [Cost.seq,Nat.add_zero,max_eq_left (Nat.zero_le _)]

def active (i : Fin v.width) (j : Fin (z.used i)) :=
  let y := z.attempts i j
  (C.trail y.2 (Function.update H (v.addr i) y.1)).log.length

theorem active_bound (i : Fin v.width) (j : Fin (z.used i)) :
    active v C H z i j ≤ C.cap := (C.records ..).2.2

theorem exact_calls :
    (session v A C H w z).calls =
      A.calls + (C.trail w H).log.length +
        if C.result w H then
          v.width + ∑ i, ∑ j, (A.calls + active v C H z i j) else 0 := by
  rw [session]
  split
  · change (anchor A C w H).calls + 0 +
        (0 + v.width + (∑ i, ∑ j, (candidate v A C H z i j).calls)) = _
    rw [anchor_calls,Nat.add_zero,Nat.zero_add]
    apply congrArg (A.calls + (C.trail w H).log.length + ·)
    apply congrArg (v.width + ·)
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [candidate,execution_calls,adjusted_eq]
    rfl
  · change (anchor A C w H).calls + 0 + 0 = _
    rw [anchor_calls,Nat.add_zero]

theorem reserved_calls (R : ℕ) :
    (reserve v A C R).calls = (1+R)*(A.calls+C.cap) + v.width := by
  change (anchorCap A C).calls + 0 + (0+v.width+R*(attemptCap A C).calls) = _
  rw [anchorCap_calls,attemptCap_calls,add_mul,one_mul]
  omega

theorem shared_calls {R : ℕ} (total : ∑ i, z.used i ≤ R) :
    (session v A C H w z).calls ≤ (1+R)*(A.calls+C.cap) + v.width :=
  (fits v A C H w z total).2.2.trans_eq (reserved_calls v A C R)

/-- Explicit credit for a separate preceding measured slot. Any
additional preparation or controller code and all still-live wires
remain on the bill. No measured prelude is needed for a fixed site. -/
theorem with_prefix {U : Type} [Fintype U] (R₀ : ExtractMeter.Reader U)
    (A₀ : Strategy U) (slot : Qrom.Reprogram.Slot A₀.calls) (other : Cost)
    (live : ℕ) {R : ℕ} (total : ∑ i, z.used i ≤ R) :
    let actual := ((ExtractMeter.charged R₀ A₀ slot).seq other).seq
      (hold live (session v A C H w z))
    let cap := ((ExtractMeter.reserve R₀ A₀).seq other).seq
      (hold live (reserve v A C R))
    actual.Fits cap ∧ cap.calls =
      1 + A₀.calls + other.calls + ((1+R)*(A.calls+C.cap) + v.width) := by
  constructor
  · exact Cost.Fits.seq (Cost.Fits.seq (ExtractMeter.fits ..) ⟨le_rfl,le_rfl,le_rfl⟩)
      (hold_mono (fits v A C H w z total) live)
  · change 1 + A₀.calls + other.calls + (reserve v A C R).calls = _
    rw [reserved_calls]

end Cryptix.CertiAkita.Direct.Attempts

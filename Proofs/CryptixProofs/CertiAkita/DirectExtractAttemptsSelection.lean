import CryptixProofs.CertiAkita.DirectExtractAttemptsStopped

/-!
# One measured selector and one shared site window

The selector returns an optional site index. Its one-time preparation
and callback replace the ordinary fixed-site anchor, even when there
are many possible sites. Only the selected site's window is fetched.
The callback for a fresh run must recognize exactly that same site.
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

open Cryptix.CertiFRI.Oracle.Program (avg)

structure Selector (W J : Type) [Fintype W] where
  format : Meter.Format Space Digest64 W (Option J)
  packet : W → ByteArray
  script : Meter.Script Space Digest64 (Option J)
  cap : ℕ
  compiled : Meter.Realization format packet script cap
  reader : ExtractMeter.Reader W
  compatible : ExtractMeter.Compatible reader format

namespace Selector

variable {W J : Type} [Fintype W] (S : Selector W J)
    (A : Strategy W) (sites : J → Site) (tests : J → Callback W)

def pick (w : W) (G : Hash) := (S.script (S.packet w)).run G

theorem emitted (w : W) (G : Hash) (j : J) :
    S.compiled.plan.success (· = some j) w G ↔ S.pick w G = some j :=
  S.compiled.success_iff (· = some j) ..

def Agrees :=
  ∀ j, (tests j).format.work = S.format.work ∧
    (tests j).pass = Extract.indexed S.pick j

variable (H : Hash) (w : W)

def trail :=
  (S.compiled.plan.run w H).getD ⟨fun _ => false,[],0⟩

theorem actual : S.compiled.plan.run w H = some (S.trail H w) := by
  obtain ⟨t,h,_⟩ := S.compiled.executes w H
  rw [trail,h,Option.getD_some]

theorem recorded :
    (S.trail H w).log = OracleReplay.trace H (S.script (S.packet w)) ∧
    (S.trail H w).ticks = S.compiled.plan.code.length +
      (S.trail H w).log.length * Meter.ioTicks S.format.keyWidth Digest64 ∧
    (S.trail H w).log.length ≤ S.cap := by
  obtain ⟨t,h,log,_⟩ := S.compiled.executes w H
  have eq := Option.some.inj ((S.actual H w).symm.trans h)
  have cost := (Meter.Command.timing S.format _ H h).1
  have limit : t.log.length ≤ S.cap := log ▸ OracleReplay.trace_length_le _ _ (S.compiled.bounded _)
  exact eq.symm ▸ ⟨log,cost,limit⟩

def selection :=
  (A.portCost S.format).seq (S.compiled.plan.actual S.cap (S.trail H w))

def selectionCap :=
  (A.portCost S.format).seq (S.compiled.plan.reserve S.cap)

/-- This is an extra live bit allowance for the anchor selector
result while the neighbor loop runs. -/
def chosen (j : J) (z : History W (sites j)) :=
  (S.selection A H w).seq
    (hold S.format.result.width (afterCache (sites j) A (tests j) H z))

def capAt (j : J) (R : ℕ) :=
  S.selectionCap A |>.seq (hold S.format.result.width (afterCap (sites j) A (tests j) R))

theorem chosen_fits (j : J) (z : History W (sites j)) {R : ℕ}
    (fit : ∑ i, z.used i ≤ R) :
    (S.chosen A sites tests H w j z).Fits (S.capAt A sites tests j R) := by
  refine Cost.Fits.seq (Cost.Fits.seq ⟨le_rfl,le_rfl,le_rfl⟩
    (S.compiled.plan.fits (S.actual H w) (S.recorded H w).2.2)) ?_
  refine hold_mono (hold_mono (Cost.Fits.seq ⟨le_rfl,le_rfl,le_rfl⟩ (fits_batch fit ?_)) _) _
  intro i k
  exact attempt_fits ..

theorem cap_calls (j : J) (R : ℕ) :
    (S.capAt A sites tests j R).calls =
      A.calls + S.cap + ((sites j).width + R*(A.calls + (tests j).cap)) := by
  change A.calls+(0+S.cap)+(0+(sites j).width+R*(attemptCap A (tests j)).calls) = _
  rw [attemptCap_calls,Nat.zero_add,Nat.zero_add]

theorem chosen_calls (j : J) (z : History W (sites j)) :
    (S.chosen A sites tests H w j z).calls =
      A.calls + (S.trail H w).log.length +
        ((sites j).width + ∑ i, ∑ k, (A.calls + active (sites j) (tests j) H z i k)) := by
  change A.calls + (0+(S.trail H w).log.length) +
    (0+(sites j).width + (∑ i, ∑ k, (candidate (sites j) A (tests j) H z i k).calls)) = _
  rw [Nat.zero_add,Nat.zero_add]
  apply congrArg (A.calls + (S.trail H w).log.length + ·)
  apply congrArg ((sites j).width + ·)
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  rw [candidate,execution_calls,adjusted_eq]
  rfl

variable [Fintype J]

/-- Worst-case bill for a single parent. The resources are maximized
over reachable or unreachable sites, never summed over alternative
outcomes of the same initial measurement. -/
def reserve (R : ℕ) :=
  let caps := S.capAt A sites tests
  let a := S.selectionCap A
  Cost.mk (max a.time (Finset.univ.sup fun j => (caps j R).time))
    (max a.width (Finset.univ.sup fun j => (caps j R).width))
    (max a.calls (Finset.univ.sup fun j => (caps j R).calls))

theorem cap_fits (j : J) (R : ℕ) :
    (S.capAt A sites tests j R).Fits (S.reserve A sites tests R) := by
  simp only [Cost.Fits,reserve]
  exact ⟨le_max_of_le_right (Finset.le_sup (f:=fun k => (S.capAt A sites tests k R).time)
      (Finset.mem_univ j)),
    le_max_of_le_right (Finset.le_sup (f:=fun k => (S.capAt A sites tests k R).width)
      (Finset.mem_univ j)),
    le_max_of_le_right (Finset.le_sup (f:=fun k => (S.capAt A sites tests k R).calls)
      (Finset.mem_univ j))⟩

theorem rejected_fits (R : ℕ) :
    (S.selection A H w).Fits (S.reserve A sites tests R) := by
  have start : (S.selection A H w).Fits (S.selectionCap A) :=
    Cost.Fits.seq ⟨le_rfl,le_rfl,le_rfl⟩
      (S.compiled.plan.fits (S.actual H w) (S.recorded H w).2.2)
  exact start.trans ⟨le_max_left _ _,le_max_left _ _,le_max_left _ _⟩

end Selector
end Cryptix.CertiAkita.Direct.Attempts

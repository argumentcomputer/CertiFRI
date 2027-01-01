import CryptixProofs.CertiAkita.DirectControlAttempt
import CryptixProofs.CertiAkita.DirectControlFixed
import CryptixProofs.CertiAkita.DirectControlLoop
import CryptixProofs.CertiAkita.DirectControlWait

/-!
# Exact joint law of all retained replies

Compile one draw, preparation, and conditional check, then repeat
the same transition under one shared retry cap. Only the true
anchor cache must satisfy the equations for a particular oracle.
Every branch, including an unused one, pays its query budget.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Control

open Cryptix.CertiFRI.Qrom (QState IsUnitary permUnitary stdOraclePerm)
open Cryptix.CertiBlake2b (Digest64)
open Meter (Step Circuit Gate)
open LinkDigest (Space)
open TraceLine (Hash)
open ExtractMeter (Reg Strategy)
open Qrom (xor Prover probability)
open Fork.Tail (observed)
open scoped Classical
open Fork.Tail (Index width Output Replies Cache Calls Selector Accepted cacheOf cache_lane
  controllerMass pack atSeed chance fresh addr replace)
open Direct.Tail.Replay (Route)
open Fork.Tail.Budget (atom failed accepted)
open QuadField (F)

open Cryptix.CertiFRI.Oracle.Program (avg)

variable {W : Type} {a : Profile} {seed : Selector W} {P : W → Hash → Prop} {q : ℕ}
    (j : Judge a seed P q)

variable [Fintype W] (C : Strategy W)

def key (i : Pick a) := addr i.1.1.1 i.1.2

def old (i : Pick a) := i.1.1.2 i.1.2

def RunStep (seed : Selector W) (P : W → Hash → Prop) (T : Law (Site a) (Option (Reply W))) : Prop :=
  ∀ (H : Hash) (d : Digest64) (i : Index a) (f : Option (Reply W) → ℝ),
    T (siteAt H d i) H f =
      miss C seed P H d i * f none + ∑ z, take C seed P H d i z * f (some z)

def RunFamily (seed : Selector W) (P : W → Hash → Prop) (R : ℕ)
    (T : Law (Ticket a) (Option (Replies W a))) :=
  ∀ H d (zs : Replies W a),
    T (ticket a H d) H (fun out => if out = some zs then 1 else 0) =
      wait (miss C seed P H d) (fun i => take C seed P H d i (zs i)) R

theorem trial_avg (i : Site a) (H : Hash) (f : Digest64 → ℝ) :
    trial a i H f = avg f := by
  rw [trial_run,← Finset.mul_sum,one_div,inv_mul_eq_div,avg]

include j in
theorem split_step :
    ∃ S : Law (Pick a) (Option (Reply W)), Can (C.calls+q) S ∧
      Can (C.calls+q) (meanStep S) ∧ RunStep C seed P (meanStep S) := by
  obtain ⟨T,can,exactly⟩ := (can_issue j C).route (fun _ : Pick a => ()) key old Prod.snd
  let select := fun i : Pick a => keep (W:=W) i.1 i.2
  have fixed := can.map id select
  have both := (trial_can a).thenDo fixed
  rw [Nat.zero_add] at both
  refine ⟨_,fixed,both.congr (fun i H f => trial_avg i H _),?_⟩
  intro H d i f
  refine Eq.trans ?_ (step_eq j C H d i f)
  rw [trial_avg]
  apply congrArg avg
  funext y
  exact exactly (siteAt H d i,y) H rfl (f ∘ keep (siteAt H d i) y)


end Cryptix.CertiAkita.Direct.Control

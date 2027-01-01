import CryptixProofs.CertiAkita.DirectControlReject
import CryptixProofs.CertiAkita.DirectControlController

/-!
# Two realizations of the same retry experiment

The reference controller is used to establish the output law.
The second realization runs at a fixed classical tape. Its average
reproduces the reference controller for every test on the result,
including tests for empty or inconsistent output. A computational
bound may therefore be charged only on the fixed-tape machines.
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

open Cryptix.CertiFRI.Oracle.Program (avg avg_add avg_mono avg_const avg_prod)

variable {W : Type} {a : Profile} {seed : Selector W} {P : W → Hash → Prop} {q : ℕ}
    (j : Judge a seed P q)
variable [Fintype W] (C : Strategy W)

def attached {R : ℕ} (U : Law (Ticket a × Coins R) (Option (Replies W a))) :
    Law (Coins R) (Option (Output W a)) :=
  fun t H f => issued j C () H fun v => U (useTicket v,t) H (f ∘ release v)

theorem attach_can {R n : ℕ} {U : Law (Ticket a × Coins R) (Option (Replies W a))}
    (has : Can n U) : Can (C.calls+q+n) (attached j C U) :=
  ((can_issue j C).map (fun _ : Coins R => ()) (fun _ v => v)).thenDo
    (has.map (fun i : Coins R × Verdict a W => (useTicket i.2,i.1)) (fun i => release i.2))

theorem attach_eq {R : ℕ} {T : Law (Ticket a) (Option (Replies W a))}
    {U : Law (Ticket a × Coins R) (Option (Replies W a))}
    (same : ∀ i H f, avg (fun t => U (i,t) H f) = T i H f)
    (H : Hash) (f : Option (Output W a) → ℝ) :
    avg (fun t => attached j C U t H f) = assemble j C T () H f := by
  unfold attached assemble
  rw [← (can_issue j C).average () H (fun t v => U (useTicket v,t) H (f ∘ release v))]
  exact congrArg (issued j C () H) (funext fun v => same _ _ _)

open Direct.Tail.Sign (atSeed)
open Fork.Tail (Later programMass)

variable (r : Route W) (x : Input) (s : Array F) (R L : ℕ)

structure Tapes (r : Route W) (x : Input) (s : Array F) (C : Strategy W) (R L : ℕ) where
  ref : Controller r x s C R L
  run : Machine (Coins R) (Option (Output W x.profile)) (reserved C R L)
  same : ∀ H f, avg (fun t => run.law t H f) = expect ref.strategy H (f ∘ ref.decode)
  full : ∀ H, expect ref.strategy H (accounted x.profile (atSeed r) H ∘ ref.decode) = 1

variable (later : Later W)
    (accept : ∀ w p H, (later w p).run H = true ↔ r.later w H p)
    (bound : ∀ w p, (later w p).QueryBound L)

include accept bound in
theorem both_available : Nonempty (Tapes r x s C R L) := by
  let check := reader r x s later L accept bound
  obtain ⟨T,U,can,fixed,same,rates⟩ := split_family check C R
  have both := assemble_can check C can
  have tapes := attach_can check C fixed
  have eq : C.calls+(1592+L)+R*(C.calls+(1592+L)) = reserved C R L := by
    rw [reserved,Nat.add_mul,Nat.one_mul]
  rw [eq] at both tapes
  obtain ⟨A,refLaw⟩ := both
  obtain ⟨B,tapeLaw⟩ := tapes
  have exactLaw : Exact C (atSeed r) (Accepted r x s) R A.mem (A.circuit ()) (A.read ()) := by
    intro H w zs
    rw [← assemble_exact check C can R rates H w zs,← refLaw]
    rfl
  refine ⟨⟨⟨A.mem,A.finite,A.circuit (),A.read (),A.calls (),exactLaw⟩,B,?_,?_⟩⟩
  · intro H f
    change avg (fun t => B.law t H f) = A.law () H f
    rw [tapeLaw,refLaw,attach_eq check C same]
  · intro H
    change A.law () H (accounted x.profile (atSeed r) H) = 1
    rw [refLaw]
    exact assemble_total check C can H

def fixCoins (accept : ∀ w p H, (later w p).run H = true ↔ r.later w H p)
    (bound : ∀ w p, (later w p).QueryBound L) : Tapes r x s C R L :=
  Classical.choice (both_available C r x s R L later accept bound)

namespace Tapes

variable {C r x s R L} (M : Tapes r x s C R L)

theorem success (H : Hash) (w : W) (zs : Replies W x.profile) :
    avg (fun t => M.run.law t H (indicator (some (pack x.profile (atSeed r w H) H w zs)))) =
      controllerMass C.prover C.calls x.profile (atSeed r) (Accepted r x s) R H w zs :=
  (M.same H _).trans (M.ref.law H w zs)

theorem normalized (H : Hash) :
    avg (fun t => M.run.law t H (indicator none)) +
      (∑ w, ∑ zs, controllerMass C.prover C.calls x.profile (atSeed r) (Accepted r x s)
        R H w zs) = 1 := by
  rw [M.same]
  exact total_mass C M.ref.strategy M.ref.decode R M.ref.law H (M.full H)

end Tapes

end Cryptix.CertiAkita.Direct.Control

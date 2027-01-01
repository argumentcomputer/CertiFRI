import CryptixProofs.CertiAkita.DirectControlClassical
import CryptixProofs.CertiAkita.DirectControlBoundary
import CryptixProofs.CertiAkita.DirectTailSignMachine

/-!
# Charging a comparison on one retained response family

A classical program may inspect all replies from one measured
family. The reduction pays for preparation, the full measured
port and the program's own oracle queries, space and run time.
The CPU must implement the comparison after the work projection
and must match its exact oracle trace.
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
open Extract (anchor anchor_ok anchor_sum average_accept)
open Cryptix.CertiAkita.Direct.Sequential (Public)
open Direct.Tail.Sign (atSeed)
open Fork.Tail (missing reportEvent Later recoveryCosts oracleCost oracleFactor scale)
open Direct.Tail.Replay.Comparison (Decoder RowLimit)
open Product.Physical.Pair (Programs)
open Product.Physical.Pair.Games (KernelLimit DigestLimit)
open Meter (Cost)

variable {W : Type} [Fintype W] {r : Route W} {x : Input} {s : Array F}
    {C : Strategy W} {R L : ℕ}

open Direct.Tail.Sign (OneProgram OneScore OneLimit OneComputed oneCost one_bound one_resources)
open Product.Physical
open Fork.Tail (SelectedEvent Conflict Rejected Changed Observed collision)

namespace Tapes

variable (M : Tapes r x s C R L) (program : OneProgram (Output W x.profile))
    (E : Coins R → Pair.Solo M.run.mem) (m : ℕ) (rate : Cost → ℝ)

def Executes := ∀ t, OneComputed (E t) (program ∘ M.projection t)

def expense : ℝ := avg fun t => rate (oneCost (M.run.circuit t) (E t) m)

theorem comparison_calls (t : Coins R) : (oneCost (M.run.circuit t) (E t) m).calls =
    (1+R)*(C.calls+1592+L) + m := by
  rw [(one_resources _ _ _).1,M.run.calls,reserved_eq]

theorem selected (test : SelectedEvent W x.profile) (event : Output W x.profile → Hash → Prop)
    (send : ∀ H w zs, test (atSeed r w H) H w zs →
      event (pack x.profile (atSeed r w H) H w zs) H) :
    Fork.Tail.Transfer.reports r x s C.prover C.calls R test ≤
      avg fun t => probability (M.run.circuit t).prover xor (M.run.circuit t).calls
        (fun z H => event (M.projection t z) H) := by
  rw [← M.event,Fork.Tail.Transfer.reports,← M.ref.reports_law test]
  unfold probability
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun H _ =>
    Cryptix.CertiFRI.Qrom.measProb_mono ?_ _) (by positivity)
  rintro z ⟨w,zs,ok,e⟩
  have eq : M.ref.projection z.2.2 = pack x.profile (atSeed r w H) H w zs := by
    rw [Controller.projection,e]
    rfl
  rw [eq]
  exact send H w zs ok

theorem charge (bound : ∀ v, (program v).QueryBound m)
    (cpu : M.Executes program E) (score : OneScore) (limit : OneLimit score rate)
    (test : SelectedEvent W x.profile)
    (send : ∀ H w zs, test (atSeed r w H) H w zs →
      score H ((program (pack x.profile (atSeed r w H) H w zs)).run H)) :
    Fork.Tail.Transfer.reports r x s C.prover C.calls R test ≤ M.expense E m rate := by
  refine (M.selected test (fun v H => score H ((program v).run H)) send).trans ?_
  exact avg_mono fun t => one_bound (M.run.circuit t) (E t) (program ∘ M.projection t) m
    (fun z => bound (M.projection t z)) (cpu t) score rate limit

end Tapes

end Cryptix.CertiAkita.Direct.Control

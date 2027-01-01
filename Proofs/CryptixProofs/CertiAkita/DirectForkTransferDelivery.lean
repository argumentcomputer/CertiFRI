import CryptixProofs.CertiAkita.DirectForkTransferCover
import CryptixProofs.CertiAkita.DirectForkDelivery
import CryptixProofs.CertiAkita.DirectForkBad

/-!
# Transferring the measured third-column failure to actual delivery

The target property B restricts only the anchor. Every retained
member must be observed at its own measured word and oracle. Once
those missing events have been paid, failure of predecessor delivery
is contained in the concrete disagreement and rejection events.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Fork.Tail

open Cryptix.CertiBlake2b (Digest64)
open LinkDigest (Space)
open TraceLine (Hash)
open Shallow.ShellAdvantage.Shared (count timeMass waitMass within exposure)
open Cryptix.CertiFRI.Oracle.Program (avg avg_add avg_mono avg_const avg_zero)
open Qrom (Prover probability xor)
open scoped Classical

open Shallow.ShellJoint (fiber)
open Shallow.ShellAdvantage.Shared
  (occupation average_fiber spent spent_geometric exchange_sum unrestricted delay_nonneg)
open Shallow.ShellTicket (avg_scale)
open Extract.Tree (spent_nn limited lost_mass usable)
open Extract (anchor acceptAt)

open QuadField (F)
open Direct.Tail.Replay (Route)
open Direct.Tail.Replay.Comparison (Decoder RowLimit)
open ExtractMeter (Strategy)
open Meter (Cost)

namespace Transfer

variable {W : Type} [Fintype W] (r : Route W) (x : Input) (s : Array F)
    (read : W → Array F) (A : Prover Space Digest64 W) (Q R : ℕ) (B : W → Hash → Prop)

def keptEvent : SelectedEvent W x.profile :=
  fun d H w zs => B w H ∧ Delivered r x s read d H w zs

def reports (test : SelectedEvent W x.profile) :=
  selectedMass A Q x.profile (Direct.Tail.Sign.atSeed r) (Accepted r x s) R test

def attempts :=
  selectedAllowance A Q x.profile (Direct.Tail.Sign.atSeed r) (Accepted r x s) R

theorem delivery (pos : 0 < R) (pin : QuadSetup.Receipt x.profile.capacity s) :
    probability A xor Q (fun w H => Accepted r x s w H ∧ B w H) ≤
      reports r x s A Q R (keptEvent r x s read B) +
        (reports r x s A Q R (Conflict r x s read) +
          reports r x s A Q R (Rejected x.profile read)) +
        (((width x.profile : ℝ)+1) * probability A xor Q (bad r x s read) +
          attempts r x s A Q R) := by
  let issue : SelectedEvent W x.profile :=
    fun d H w zs => Conflict r x s read d H w zs ∨ Rejected x.profile read d H w zs
  have split := transfer_union A Q x.profile (Direct.Tail.Sign.atSeed r) (Accepted r x s) R
    issue (Conflict r x s read) (Rejected x.profile read) (fun _ _ _ _ _ _ hit => hit)
  refine (transfer_outcomes A Q x.profile (Direct.Tail.Sign.atSeed r) (Accepted r x s) R
    (bad r x s read) B (keptEvent r x s read B) issue pos ?_).trans
      (add_le_add (add_le_add le_rfl split) le_rfl)
  intro d H w zs ok key yes complete
  by_cases problem : issue d H w zs
  · exact .inr problem
  refine .inl ⟨yes,deliver r x s read pin ok key ?_⟩
  refine ⟨?_,?_,(not_or.mp problem).1,(not_or.mp problem).2⟩
  · exact Classical.byContradiction fun no => complete (.inl ⟨ok.1,no⟩)
  · exact fun i => Classical.byContradiction fun no =>
      complete (.inr ⟨i,(ok.2 i).1,no⟩)

theorem delivery_cost (C : Strategy W) (D : Decoder x.profile W) (rate : Cost → ℝ)
    (pos : 0 < R) (pin : QuadSetup.Receipt x.profile.capacity s)
    (cpu : D.Computed read) (limit : RowLimit x.profile s rate) :
    probability C.prover xor C.calls (fun w H => Accepted r x s w H ∧ B w H) ≤
      reports r x s C.prover C.calls R (keptEvent r x s read B) +
        (reports r x s C.prover C.calls R (Conflict r x s read) +
          reports r x s C.prover C.calls R (Rejected x.profile read)) +
        (((width x.profile : ℝ)+1) *
          (probability C.prover xor C.calls (diagnostic r x s read) +
           Real.sqrt (r.overlap x s (Route.fromWork read) C.prover C.calls * rate (D.cost C)) +
           Direct.Tail.Replay.price C.calls) +
          attempts r x s C.prover C.calls R) :=
  (delivery r x s read C.prover C.calls R B pos pin).trans
    (add_le_add le_rfl (add_le_add (mul_le_mul_of_nonneg_left
      (bad_bound r x s read C D rate pin cpu limit) (by positivity)) le_rfl))

end Transfer
end Cryptix.CertiAkita.Direct.Fork.Tail

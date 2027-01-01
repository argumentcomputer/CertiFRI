import CryptixProofs.CertiAkita.DirectControlScan

/-!
# Separating the two causes of a conflicting family

Each subevent is tested on the entire family. The union only
has two summands, regardless of the number of lanes. The row
and digest costs can therefore each be evaluated on a single
preparation followed by a scan.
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

open Fork.Tail (diagnostic earlier transfer_union)
open Direct.Tail.Replay.Route (fromWork)

variable (r : Route W) (x : Input) (s : Array F) (read cells left : W → Array F)
    (C : Strategy W) (D : Decoder x.profile W) (rate : Cost → ℝ) (R : ℕ)

def rowIssue : SelectedEvent W x.profile := fun _ _ w zs =>
  ∃ i, Changed x.profile s (read w) (read (zs i).2)

def digestIssue : SelectedEvent W x.profile := fun d H w zs =>
  ∃ i : Index x.profile, ∃ h k, Observed r x s read w H h ∧
    Observed r x s read (zs i).2 (replace H d i (zs i).1) k ∧ collision H h k

theorem split_conflict :
    Fork.Tail.Transfer.reports r x s C.prover C.calls R (Conflict r x s read) ≤
      Fork.Tail.Transfer.reports r x s C.prover C.calls R (rowIssue x s read) +
      Fork.Tail.Transfer.reports r x s C.prover C.calls R (digestIssue r x s read) := by
  apply transfer_union
  rintro d H w zs _ _ ⟨i,h,k,anchor,other,conflict⟩
  rcases conflict with hash|diff
  · exact .inr ⟨i,h,k,anchor,other,hash⟩
  · exact .inl ⟨i,diff⟩

def residual :=
  probability C.prover xor C.calls (fun w H => Accepted r x s w H ∧ ¬earlier r s cells left w) +
  Fork.Tail.Transfer.reports r x s C.prover C.calls R (Rejected x.profile read) +
  (((width x.profile : ℝ)+1) *
    (probability C.prover xor C.calls (diagnostic r x s read) +
      Real.sqrt (r.overlap x s (fromWork read) C.prover C.calls * rate (D.cost C))) +
    Fork.Tail.Transfer.attempts r x s C.prover C.calls R)

private theorem separate (a p b q u : ℝ) (le : p ≤ u) :
    a + (p+b) + q ≤ u + (a+b+q) := by
  linarith only [le]

theorem residual_bound (m h : ℝ)
    (rows : Fork.Tail.Transfer.reports r x s C.prover C.calls R (rowIssue x s read) ≤ m)
    (hash : Fork.Tail.Transfer.reports r x s C.prover C.calls R (digestIssue r x s read) ≤ h) :
    recoveryCosts r x s read cells left C D rate R ≤
      m + h + residual r x s read cells left C D rate R := by
  have price := (split_conflict r x s read C R).trans (add_le_add rows hash)
  exact separate _ _ _ _ _ price

end Cryptix.CertiAkita.Direct.Control

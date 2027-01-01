import CryptixProofs.CertiAkita.DirectControlBoundaryReport

/-!
# Retry boundaries for the measured controller

A counted output is a complete record with the correct anchor cache.
Fewer attempts than live lanes cannot produce one. At equality all
lanes must succeed on their first draw. One extra attempt allows one
miss at any lane. The measured probability of every such event is
monotone in the shared retry budget.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Control

open Cryptix.CertiBlake2b (Digest64)
open LinkDigest (Space)
open TraceLine (Hash)
open Shallow.ShellAdvantage.Shared (count Delays within)
open Fork.Tail (width Index Replies Selector Output Accepted pack atSeed chance chance_bounds fresh
  controllerMass selectedMass SelectedEvent by_label)
open Qrom (xor Prover probability)
open Cryptix.CertiFRI.Oracle.Program (avg avg_mono)
open scoped Classical

open QuadField (F)
open Direct.Tail.Replay (Route)
open ExtractMeter (Strategy)
open Fork.Tail (observed)

open Fork.Tail (selectedNeighbors)
open Extract (anchor acceptAt average_accept)
open Cryptix.CertiFRI.Oracle.Program (avg_zero)

variable {W : Type} [Fintype W] {r : Route W} {x : Input} {s : Array F}
    {C : Strategy W} {R L : ℕ}

def laneRate (r : Route W) (x : Input) (s : Array F) (C : Strategy W) (H : Hash) (w : W) :=
  let seed := Direct.Tail.Sign.atSeed r
  chance C.prover C.calls x.profile (seed w H) (atSeed seed (Accepted r x s) (seed w H)) H

namespace Controller

variable (M : Controller r x s C R L)

theorem produced_law :
    probability M.strategy.prover xor M.strategy.calls M.Produced =
      selectedNeighbors C.prover C.calls x.profile (Direct.Tail.Sign.atSeed r)
        (Accepted r x s) R := by
  have eq : M.Produced = M.Reports (fun _ _ _ _ => True) := by simp [funext_iff,Produced,Reports]
  rw [eq,M.reports_law,selectedMass,selectedNeighbors]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Fork.Tail.mass,Fork.Tail.law]
  simp only [ite_true]

theorem reports_short (short : R < width x.profile) (test : SelectedEvent W x.profile) :
    probability M.strategy.prover xor M.strategy.calls (M.Reports test) = 0 := by
  rw [M.reports_law,by_label]
  simp only [controller_short _ _ _ _ _ R _ _ _ short,ite_self,Finset.sum_const_zero,avg_zero]

theorem reports_exact (B : Controller r x s C (width x.profile) L)
    (test : SelectedEvent W x.profile) :
    probability B.strategy.prover xor B.strategy.calls (B.Reports test) =
      let seed := Direct.Tail.Sign.atSeed r
      let P := Accepted r x s
      avg fun H => ∑ w, ∑ zs, if test (seed w H) H w zs then
        anchor C.prover C.calls P H w *
          ∏ i, fresh C.prover C.calls x.profile (seed w H) (atSeed seed P (seed w H)) H i (zs i)
        else 0 := by
  rw [B.reports_law,by_label]
  simp only [controller_exact]

theorem produced_short (short : R < width x.profile) :
    probability M.strategy.prover xor M.strategy.calls M.Produced = 0 := by
  rw [← average_accept]
  have none : acceptAt M.strategy.prover M.strategy.calls M.Produced = fun _ => 0 := by
    funext H
    rw [M.produced_at]
    exact Finset.sum_eq_zero fun w _ => controller_total_short _ _ _ _ _ _ w short
  rw [none,avg_zero]

theorem produced_exact (B : Controller r x s C (width x.profile) L) :
    probability B.strategy.prover xor B.strategy.calls B.Produced =
      avg fun H => ∑ w, anchor C.prover C.calls (Accepted r x s) H w *
        ∏ i, laneRate r x s C H w i := by
  rw [← average_accept]
  refine congrArg avg (funext fun H => ?_)
  rw [B.produced_at]
  exact Finset.sum_congr rfl fun w _ => controller_total_exact _ _ _ _ _ _ w

theorem produced_one_extra (B : Controller r x s C (width x.profile + 1) L) :
    probability B.strategy.prover xor B.strategy.calls B.Produced =
      avg fun H => ∑ w, anchor C.prover C.calls (Accepted r x s) H w *
        ((1 + ∑ i, (1 - laneRate r x s C H w i)) * ∏ i, laneRate r x s C H w i) := by
  rw [← average_accept]
  refine congrArg avg (funext fun H => ?_)
  rw [B.produced_at]
  exact Finset.sum_congr rfl fun w _ => controller_total_one_extra _ _ _ _ _ _ w

theorem exhaustion_bound (pos : 0 < R) :
    let deficit := probability C.prover xor C.calls (Accepted r x s) -
      probability M.strategy.prover xor M.strategy.calls M.Produced
    0 ≤ deficit ∧ deficit ≤ Fork.Tail.selectedAllowance C.prover C.calls x.profile
      (Direct.Tail.Sign.atSeed r) (Accepted r x s) R := by
  rw [M.produced_law]
  exact ⟨sub_nonneg.mpr (Fork.Tail.selected_neighbors_le ..),
    sub_le_iff_le_add'.mpr (Fork.Tail.selected_finite _ _ _ _ _ _ pos)⟩

theorem reports_mono {T K : ℕ} (B : Controller r x s C T K) (budget : R ≤ T)
    (test : SelectedEvent W x.profile) :
    probability M.strategy.prover xor M.strategy.calls (M.Reports test) ≤
    probability B.strategy.prover xor B.strategy.calls (B.Reports test) := by
  rw [M.reports_law,B.reports_law]
  exact selectedMass_mono C.prover C.calls x.profile (Direct.Tail.Sign.atSeed r)
    (Accepted r x s) test budget

theorem produced_mono {T K : ℕ} (B : Controller r x s C T K) (budget : R ≤ T) :
    probability M.strategy.prover xor M.strategy.calls M.Produced ≤
    probability B.strategy.prover xor B.strategy.calls B.Produced := by
  have eq : M.Produced = M.Reports (fun _ _ _ _ => True) := by simp [funext_iff,Produced,Reports]
  have eq' : B.Produced = B.Reports (fun _ _ _ _ => True) := by simp [funext_iff,Produced,Reports]
  rw [eq,eq']
  exact M.reports_mono B budget _

end Controller

end Cryptix.CertiAkita.Direct.Control

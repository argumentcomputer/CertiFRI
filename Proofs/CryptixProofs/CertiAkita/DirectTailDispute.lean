import CryptixProofs.CertiAkita.DirectTailRecovery

/-!
# Fresh comparisons for the hidden tail vector

Conditioning on identical values of the hidden product oracle would
change the comparison. Keep only the public commitment and the
outside table fixed. The overlap is weighted by actual disagreements.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Tail.Replay

open QuadField (E F L model)
open QuadCube (cube)
open QuadRound (Wrong beginAt Hit)
open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiFRI.Oracle (OracleComp FractionLE)
open Reduction (Pending Cursor)
open LinkDigest (Space blake)
open TraceLine (Hash Register)
open Product (Query cursor cursor_advance)
open DigitCheck (Program andThen? run_next)
open Qrom (Prover xor probability)
open OracleSplit (hide join)
open OracleReplay (trace)
open scoped Classical

open Cryptix.CertiAkita.Direct.Sequential (Packet Public)
open Product.Physical (reader)
open Product.Physical (failed failure)
open ExtractRegistry (Basis World Samples mass marginal born born_nonneg disturbance)
open Product.Physical
open ExtractMeter (Strategy)
open Meter (Cost Word bits)

namespace Route

variable {W : Type} [Fintype W] (r : Route W) (x : Input) (s : Array F)
    (read : Basis W → Array F) (A : Prover Space Digest64 W) (Q : ℕ)

def dispute (a b : World W) :=
  r.Seen x s read a ∧ r.Seen x s read b ∧ read b.2 ≠ read a.2

theorem conditional :
    (r.samples x s read A Q).pairLoss =
      Refresh.conditional (r.samples x s read A Q) (r.dispute x s read) := by
  unfold Samples.pairLoss Refresh.conditional
  refine Finset.sum_congr rfl fun k _ => ?_
  apply congrArg (· / (r.samples x s read A Q).total k)
  rw [Samples.disagree,Refresh.numerator]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Samples.miss,Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases l : r.Seen x s read a <;> by_cases t : r.Seen x s read b <;>
    by_cases d : read b.2 ≠ read a.2 <;> simp [samples,dispute,l,t,d]

def overlap :=
  Pair.Overlap.spread region (r.samples x s read A Q) (r.dispute x s read)

def fresh :=
  Refresh.fresh region (r.samples x s read A Q) (r.dispute x s read)

theorem overlap_bound {rate : ℝ} (upper : r.fresh x s read A Q ≤ rate) :
    (r.samples x s read A Q).pairLoss ≤ Real.sqrt (r.overlap x s read A Q * rate) := by
  rw [r.conditional]
  exact Pair.Overlap.bound region _ _ (fun _ => rfl) upper

theorem cutoff {rate t : ℝ} (positive : 0 < t) (upper : r.fresh x s read A Q ≤ rate) :
    (r.samples x s read A Q).pairLoss ≤
      Refresh.rare region (r.samples x s read A Q) t + rate/t := by
  rw [r.conditional]
  exact (Refresh.cap region _ _ (fun _ => rfl) t positive).trans
    (add_le_add le_rfl (div_le_div_of_nonneg_right upper positive.le))

end Route

end Cryptix.CertiAkita.Direct.Tail.Replay

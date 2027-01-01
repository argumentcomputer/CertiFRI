import CryptixProofs.CertiAkita.DirectPairOverlap

/-!
# Paying only for disputed output keys

The four pair programs are the same as in the threshold estimate.
Here the probability factors use the measured distributions themselves.
They do not require a per-key cutoff.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Product.Physical.Pair

open QuadField (E F K L model)
open Reduction.Projection (eqTable powers sum scale Grid grid rowDot rotate)
open QuadSuccessor.Radix16.Fusion (transpose geometric)

open Reduction (Header Claims Pending)
open DigitCheck (Shape shape Edge Ticket Ranged Opened)
open Cryptix.CertiAkita.Direct.Sequential (Packet Book Record Ran start firstTicket secondTicket)
open TraceLine (Hash)
open LinkDigest (Space blake)
open Cryptix.CertiBlake2b (Digest64)
open Qrom (Prover xor probability)
open scoped Classical

open OracleSplit (hide join)
open Cryptix.CertiAkita.Direct.Sequential (Surround reserved outside select last)

open Fold
open QuadTrace (convolution)
open QuadPartial (liftCarrier)
open ExtractRegistry (Bounded)

open ExtractRegistry (World Trial Samples born mass marginal born_nonneg disturbance)
open ExtractRegistry.Observation (Plan forget)
open SignedMask (Problem rest)

open ExtractRegistry (Basis)
open Meter (Cost Circuit)

open Cryptix.CertiFRI.Oracle (OracleComp)
open DigitCheck (Program andThen? run_next bound_next)

open ExtractMeter (Strategy keyWidth)
open Meter (Word bits Format)
open Refresh (Threshold)
open OracleReplay (trace trace_length_le)


variable {W : Type} [Fintype W] (T : Trial W) (front : Front) (x : Input) (cells : W → Array F)

def factor : Job → ℝ
  | .digit e => Overlap.spread (Refresh.digits e) (Readout.samples T e) (Readout.disputed T e)
  | .signed e => Overlap.spread (SignedMask.lanes e) (Selection.data T x front cells e)
      (Selection.dispute T x front cells e)

theorem factor_nonneg (j : Job) : 0 ≤ factor T front x cells j := by
  cases j <;> exact Overlap.nonneg ..

def charge (rates : Job → ℝ) :=
  let term := fun j => Real.sqrt (factor T front x cells j * rates j)
  term (.digit .first) + term (.digit .second) + term (.signed .first) + term (.signed .second)

theorem charge_mono {r u : Job → ℝ} (le : ∀ j, r j ≤ u j) :
    charge T front x cells r ≤ charge T front x cells u := by
  have mono (j) := Real.sqrt_le_sqrt
    (mul_le_mul_of_nonneg_left (le j) (factor_nonneg T front x cells j))
  exact add_le_add (add_le_add (add_le_add (mono _) (mono _)) (mono _)) (mono _)

variable {T x cells} {C : Strategy W} {data : W → Observation}

theorem Run.digit_sq (run : Run T x cells C data) (e : Edge) :
    Readout.conflicts T e ≤ Real.sqrt
      (factor T front x cells (.digit e) * experiment C front x T.setup data (.digit e)) := by
  rw [← Refresh.digit_eq]
  exact Overlap.bound _ _ _ (Refresh.digit_alignment T e) (run.digit front e)

theorem Run.signed_sq (run : Run T x cells C data) (e : Edge) :
    Selection.bill T x front cells e ≤ Real.sqrt
      (factor T front x cells (.signed e) * experiment C front x T.setup data (.signed e)) := by
  rw [← Refresh.signed_eq]
  exact Overlap.bound _ _ _ (Refresh.signed_alignment T front x cells e) (run.signed front e)

theorem Run.spread_le (run : Run T x cells C data) :
    jointPairs T front x cells ≤ charge T front x cells (experiment C front x T.setup data) :=
  add_le_add (add_le_add (add_le_add (run.digit_sq front .first) (run.digit_sq front .second))
    (run.signed_sq front .first)) (run.signed_sq front .second)

theorem Run.processed (run : Run T x cells C data) :
    residual T front x cells ≤
      mass T.prover T.queries (unfinished T front x cells) +
      single C T.setup front data + charge T front x cells (award C front x T.setup data) := by
  have pairs := (run.spread_le front).trans (charge_mono T front x cells fun j =>
    experiment_le C front x T.setup data j (setup_ok T x run.width))
  exact (residual_cost T front x cells).trans
    (add_le_add (add_le_add le_rfl (run.single_le front)) pairs)

theorem Run.metered (run : Run T x cells C data)
    (p : Programs W) (compiled : p.Implements front x T.setup data) (one two : Cost → ℝ)
    (first : SingleLimit T.setup one) (pairs : PairLimit T.setup two) :
    residual T front x cells ≤ mass T.prover T.queries (unfinished T front x cells) +
      one (p.one.cost C) + charge T front x cells (fun j => two (p.pairBill C j)) := by
  refine (run.processed front).trans (add_le_add (add_le_add le_rfl ?_) ?_)
  · exact single_bound C _ compiled.single one first
  · apply charge_mono
    intro j
    rw [← (compiled.pair j).probability C]
    exact pairs W C j (p.two j) _ ((compiled.pair j).bounded C)

end Cryptix.CertiAkita.Direct.Product.Physical.Pair

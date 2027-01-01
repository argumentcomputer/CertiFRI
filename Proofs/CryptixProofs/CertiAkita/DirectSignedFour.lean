import CryptixProofs.CertiAkita.DirectSignedResample

/-!
# Four fresh-run experiments on the physical verifier

The digit comparisons replace their range, line and product
addresses. A signed comparison replaces only the signed lanes of
its own fold. All other answers are identical in the two runs.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Product.Physical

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

namespace Refresh

def digits (e : Edge) (z : Space) :=
  region e z ∨ DigitCheck.localTo e z ∨ z.personal = TraceLine.tag

theorem digit_key (e : Edge) (H : Hash) :
    omitProduct e (Sequential.omitEdge e (TraceLine.view H)) = hide (digits e) H := by
  funext z
  by_cases p : region e z <;> by_cases q : DigitCheck.localTo e z <;>
    by_cases r : z.personal = TraceLine.tag <;>
    simp [omitProduct,Sequential.omitEdge,TraceLine.view,hide,digits,p,q,r]

variable {W : Type} [Fintype W] (T : Trial W) (front : Front) (x : Input)
    (cells : W → Array F) (e : Edge)

theorem digit_alignment : Aligned (digits e) (Readout.samples T e) := fun z => digit_key e z.1

theorem signed_alignment :
    Aligned (SignedMask.lanes e) (Selection.data T x front cells e) := fun _ => rfl

theorem digit_eq :
    conditional (Readout.samples T e) (Readout.disputed T e) = Readout.conflicts T e := by
  unfold conditional Readout.conflicts
  refine Finset.sum_congr rfl fun k _ => ?_
  apply congrArg (· / (Readout.samples T e).total k)
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  split
  · next yes =>
    change (if T.held e a then born T.prover T.queries a else 0) *
      (if T.held e b then born T.prover T.queries b else 0) = _
    rw [ite_eq_left yes.1,ite_eq_left yes.2.1]
  · rfl

theorem signed_eq :
    conditional (Selection.data T x front cells e) (Selection.dispute T x front cells e) =
      Selection.bill T x front cells e := by
  unfold conditional Selection.bill
  refine Finset.sum_congr rfl fun k _ => ?_
  apply congrArg (· / (Selection.data T x front cells e).total k)
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  split
  · next yes =>
    change (if Selection.eligible T x front cells e a then born T.prover T.queries a else 0) *
      (if Selection.eligible T x front cells e b then born T.prover T.queries b else 0) = _
    rw [ite_eq_left yes.1,ite_eq_left yes.2.1]
  · rfl

structure Threshold where
  digit : Edge → ℝ
  signed : Edge → ℝ
  dpos : ∀ j, 0 < digit j
  spos : ∀ j, 0 < signed j

variable (p : Threshold)

def digitRun :=
  rare (digits e) (Readout.samples T e) (p.digit e) +
    fresh (digits e) (Readout.samples T e) (Readout.disputed T e) / p.digit e

def signedRun :=
  rare (SignedMask.lanes e) (Selection.data T x front cells e) (p.signed e) +
    fresh (SignedMask.lanes e) (Selection.data T x front cells e)
      (Selection.dispute T x front cells e) / p.signed e

theorem digit_cap : Readout.conflicts T e ≤ digitRun T e p := by
  rw [← digit_eq]
  exact cap _ _ _ (digit_alignment T e) _ (p.dpos e)

theorem signed_cap : Selection.bill T x front cells e ≤ signedRun T front x cells e p := by
  rw [← signed_eq]
  exact cap _ _ _ (signed_alignment T front x cells e) _ (p.spos e)

def four :=
  digitRun T .first p + digitRun T .second p +
    signedRun T front x cells .first p + signedRun T front x cells .second p

theorem paths : jointPairs T front x cells ≤ four T front x cells p :=
  add_le_add (add_le_add (add_le_add (digit_cap T .first p) (digit_cap T .second p))
    (signed_cap T front x cells .first p)) (signed_cap T front x cells .second p)

end Refresh

end Cryptix.CertiAkita.Direct.Product.Physical

import CryptixProofs.CertiAkita.DirectPairPorts
import CryptixProofs.CertiAkita.DirectPairMaskTape

/-!
# Explicit pair budgets and the remaining small-key mass

Each of the four cost terms comes from two physical preparations of
the same recorded strategy. The rare-key terms remain explicit and
are scaled relative to their own outside-oracle probabilities.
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

open ExtractMeter (Strategy)
open Refresh (Threshold)

variable {W : Type} [Fintype W] (T : Trial W) (front : Front) (x : Input) (cells : W → Array F)
    (threshold : Threshold)

def smallDigit (e : Edge) :=
  Refresh.rare (Refresh.digits e) (Readout.samples T e) (threshold.digit e)

def smallSigned (e : Edge) :=
  Refresh.rare (SignedMask.lanes e) (Selection.data T x front cells e) (threshold.signed e)

def rareKeys :=
  smallDigit T threshold .first + smallDigit T threshold .second +
    smallSigned T front x cells threshold .first + smallSigned T front x cells threshold .second

def paid (rates : Job → ℝ) :=
  rates (.digit .first) / threshold.digit .first + rates (.digit .second) / threshold.digit .second +
    rates (.signed .first) / threshold.signed .first + rates (.signed .second) / threshold.signed .second

theorem paid_mono {r s : Job → ℝ} (le : ∀ j, r j ≤ s j) : paid threshold r ≤ paid threshold s :=
  add_le_add (add_le_add (add_le_add
    (div_le_div_of_nonneg_right (le _) (threshold.dpos _).le)
    (div_le_div_of_nonneg_right (le _) (threshold.dpos _).le))
    (div_le_div_of_nonneg_right (le _) (threshold.spos _).le))
    (div_le_div_of_nonneg_right (le _) (threshold.spos _).le)

private theorem charges (a b c d e f g h : ℝ) :
    a+b+(c+d)+(e+f)+(g+h) = (a+c+e+g)+(b+d+f+h) := by ring

variable {T x cells} {C : Strategy W} {data : W → Observation}

theorem Run.upper (run : Run T x cells C data) :
    Refresh.four T front x cells threshold ≤
      rareKeys T front x cells threshold + paid threshold (experiment C front x T.setup data) := by
  have a (e : Edge) : Refresh.digitRun T e threshold ≤ smallDigit T threshold e +
      experiment C front x T.setup data (.digit e) / threshold.digit e :=
    add_le_add le_rfl (div_le_div_of_nonneg_right (run.digit front e) (threshold.dpos e).le)
  have b (e : Edge) : Refresh.signedRun T front x cells e threshold ≤
      smallSigned T front x cells threshold e +
        experiment C front x T.setup data (.signed e) / threshold.signed e :=
    add_le_add le_rfl (div_le_div_of_nonneg_right (run.signed front e) (threshold.spos e).le)
  exact (add_le_add (add_le_add (add_le_add (a .first) (a .second))
    (b .first)) (b .second)).trans_eq (charges ..)

def preparation (C : Strategy W) (j : Job) := pairCost j.router C

theorem preparation_queries (C : Strategy W) (j : Job) :
    (preparation C j).calls = 2*C.calls :=
  pairCost_calls _ _

theorem digit_time (C : Strategy W) (e : Edge) :
    (preparation C (.digit e)).time =
      2*(portWidth W + C.tape.length + Meter.bits W) + 289 + C.calls*4056 :=
  pairCost_time (digitSelector e) C

theorem lane_time (C : Strategy W) (e : Edge) :
    (preparation C (.signed e)).time =
      2*(portWidth W + C.tape.length + Meter.bits W) + 145 + C.calls*582 :=
  pairCost_time (laneSelector e) C

theorem digit_width (C : Strategy W) (e : Edge) :
    (preparation C (.digit e)).width = portWidth W + 289 + Meter.bits W :=
  pairCost_width (digitSelector e) C

theorem lane_width (C : Strategy W) (e : Edge) :
    (preparation C (.signed e)).width = portWidth W + 145 + Meter.bits W :=
  pairCost_width (laneSelector e) C

end Cryptix.CertiAkita.Direct.Product.Physical.Pair

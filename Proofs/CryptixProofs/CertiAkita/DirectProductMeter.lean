import CryptixProofs.CertiAkita.DirectProductNative
import CryptixProofs.CertiAkita.DirectExtractMeterJoint

/-!
# Resource gate on the residual product event

Charge the information-theoretic argument once. Only the failure of
the registered lengths or endpoint evaluations enters the refreshed
experiment. Any further computational bound must account for its
actual reader, reversible tape, callbacks and final conversion.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Product

variable {κ : Type} [ShellTape κ]

open QuadField (E F K L model)
open QuadCube (basis)
open Reduction (Claims)
open Reduction.Projection (eqTable powers sum scale Grid grid rowDot)
open Polynomial (C X)

open DigitCheck (Shape shape lanes Opened)
open QuadCube (cube LowDegree)
open QuadRound (Wrong beginAt)
open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiFRI.Oracle (FractionLE)

open Fp128 (le le_size)
open DigitCheck (Edge Ready frame_size frame_nil frame_inj)
open Reduction (Pending Cursor)
open LinkDigest (Space blake)
open TraceLine (Hash)
open Qrom (Prover xor probability)
open OracleSplit (hide join)
open Cryptix.CertiFRI.Oracle (OracleComp)
open OracleReplay (trace)
open scoped Classical

open DigitCheck (Program andThen? run_next)

open Cryptix.CertiAkita.Direct.Sequential (Packet Surround Evaluation Book Record Ran select start middle last firstTicket
  secondTicket nextHeader lineTicket afterFirst afterSecond outside lookup enter)

open ExtractMeter (Strategy Reader Compatible Limit bill loss)
open Meter (Format Script Realization Cost)

variable {W Z : Type} [Fintype W]
    {F : Format Space Digest64 W Z} {pack : W → ByteArray}
    {process : Script Space Digest64 Z} {N : ℕ}

theorem metered (x : Input) (f : Front) (B : Book) (input : W → Packet)
    (later : W → Hash → TraceLine.Claim → Prop) (R : Reader W) (A : Strategy W)
    (M : Realization F pack process N) (format : Compatible R F)
    (score : Z → Prop) (adv : Cost → ℝ)
    (convert : ∀ w H, Event x f input later (Required f B) w H →
      score ((process (pack w)).run H))
    (paid : Limit F score adv) :
    A.probability xor (Event x f input later (Recovered f B)) ≤
      loss A * adv (bill R A M.plan N) + budget A.calls := by
  refine (reduction x f B input A.prover A.calls later).trans (add_le_add ?_ le_rfl)
  refine (ExtractMeter.reduce R A _).trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  refine le_trans ?_ (paid R A M.plan _ (ExtractMeter.within R A M format))
  exact ExtractMeter.success_mono R A fun w H h => (M.success_iff score w H).mpr (convert w H h)

/-- Number of calls in the two ranges, both product proofs and
the single conjugate switch. No root, seed, lane, arithmetic,
next-session or upcoming terminal calls are included. -/
def pricedCalls (a : Profile) :=
  Sequential.probes a + (Reduction.axes a + 1) + (Second.variables a + 3)

theorem counts : pricedCalls .a26 = 199 ∧ pricedCalls .a27 = 199 ∧
    pricedCalls .c30 = 207 := by decide +kernel

end Cryptix.CertiAkita.Direct.Product

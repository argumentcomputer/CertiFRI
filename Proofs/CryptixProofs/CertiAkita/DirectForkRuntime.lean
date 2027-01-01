import CryptixProofs.CertiAkita.DirectForkPrice
import CryptixProofs.CertiAkita.DirectForkBudget
import CryptixProofs.CertiAkita.DirectForkAdmissionTrace

/-!
# Pricing actual selected histories for the pinned route

The anchor and every retry use the same physical admission program.
An accepted retry must return the same seed. The recorded law sums
over all failed words at their own corrected-oracle probabilities.
An implementation must still realize these label masses and the
reservation that includes its own controller overhead.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Fork.Tail

open QuadField (p F E K L scalar model)
open QuadShell (Challenge)
open QuadSuccessor (Columns)
open QuadProduct (lift multiply)
open QuadPartial (iota liftCarrier coefficient)
open QuadTrace (convolution convolutionTerm)
open Direct.Tail (Header blocks imageTerms laneValues tape seedFrom)
open Direct.Tail.Rows (pathF pathH decodedT decodedE rawZ)
open Reduction.Projection (eqTable)
open Product.Fold (signedAction responseImage responseImage_base imageConvolution_base)
open TraceLine (Claim Hash)
open LinkDigest (Space blake)
open Cryptix.CertiBlake2b (Digest64)
open Direct.Tail.Replay (Route Before Done Explained)
open Direct.Tail.Sign (Prior)
open Qrom (Prover probability xor)
open scoped Classical
open Direct.Tail (seedMessage seedAddress parsed_seed_room header_exact header?)
open Direct.Tail.Rows (path_compare pathH_compare path_capacity loaded_bound PathDisagreement)
open Direct.Tail.Sign (pick_equiv tag)
open Product.Physical (failed)
open Direct.Tail.Check (verify_iff)
open Cryptix.CertiAkita.Direct.Sequential (Public Packet)
open Transfer (reports)
open Product.Physical.Pair (Programs)
open Product.Physical.Pair.Games (KernelLimit DigestLimit)
open Direct.Tail.Replay.Comparison (Decoder RowLimit)
open ExtractMeter (Strategy)
open Meter (Cost)

variable {W : Type} [Fintype W] (r : Route W) (x : Input) (s : Array F)
    (read : W → Array F)

variable (cells left : W → Array F) (C : Strategy W)
    (D : Decoder x.profile W) (rate : Cost → ℝ) (R : ℕ)
    (B : Strategy (Output W x.profile))


open Cryptix.CertiAkita.Direct.Fork.Tail.Budget (recordedWeight)
variable (later : Later W) (L : ℕ)

def programMass (H : Hash) (w : W) (zs : Replies W x.profile) :=
  ∑ t : Delays x.profile R,
    recordedWeight C x.profile (Direct.Tail.Sign.atSeed r) (Accepted r x s) R L
      (fun _ => admission r x s later) (fun d _ out => out = some d) H t w zs

def Runtime :=
  ∀ H w zs, programMass r x s C R later L H w zs ≤ observed B.prover B.calls H
    (pack x.profile (Direct.Tail.Sign.atSeed r w H) H w zs)

variable (accept : ∀ w q H, (later w q).run H = true ↔ r.later w H q)
    (bound : ∀ w q, (later w q).QueryBound L)
include accept bound

theorem program_exact (H : Hash) (w : W) (zs : Replies W x.profile) :
    programMass r x s C R later L H w zs =
      controllerMass C.prover C.calls x.profile (Direct.Tail.Sign.atSeed r)
        (Accepted r x s) R H w zs := by
  refine Finset.sum_congr rfl fun t _ => ?_
  exact Budget.recorded_eq C x.profile (Direct.Tail.Sign.atSeed r) (Accepted r x s)
    R L (fun _ => admission r x s later) (fun d _ out => out = some d)
    (fun d v G => (admission_iff r x s later accept v G d).symm)
    (fun _ => admission_bound r x s later bound) H t w zs

theorem runtime_iff : Runtime r x s C R B later L ↔ Controller r x s C R B := by
  simp only [Runtime,program_exact r x s C R later L accept bound]
  rfl

theorem pinned_history {pin : Public}
    (valid : pin.input = some x) (setup : QuadSetup.derive? x.profile.capacity = some s)
    (pos : 0 < R) (cpu : D.Computed read) (limit : RowLimit x.profile s rate)
    (law : Runtime r x s C R B later L)
    (calls : B.calls ≤ Budget.queryCap C x.profile R L)
    (progs : Programs (Output W x.profile))
    (exec : progs.Implements r.front x s (reportData r x read cells left))
    (kernel hash : Cost → ℝ) (rows : KernelLimit s kernel) (hashes : DigestLimit hash) :
    probability C.prover xor C.calls (r.bad pin) ≤
      earlierCosts r x s read cells left B (QuadSetup.derive_receipt setup) progs kernel hash +
      recoveryCosts r x s read cells left C D rate R +
      oracleFactor x.profile * scale (Budget.queryCap C x.profile R L) := by
  have self : C.calls ≤ Budget.queryCap C x.profile R L := by
    unfold Budget.queryCap
    rw [Nat.add_mul,Nat.one_mul]
    omega
  exact bounded_queries r x s read cells left C D rate R B valid setup pos cpu limit
    ((runtime_iff r x s C R B later L accept bound).mp law) progs exec
    kernel hash rows hashes _ self calls

end Cryptix.CertiAkita.Direct.Fork.Tail

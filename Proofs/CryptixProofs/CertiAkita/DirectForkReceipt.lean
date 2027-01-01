import CryptixProofs.CertiAkita.DirectForkReadout
import CryptixProofs.CertiAkita.DirectForkTransferDelivery

/-!
# Probability of an actual passing private audit

Only the original live array, the first carry and the third readout
are inputs. The second carry is reconstructed by the checked block
decoder. The event B may restrict the anchor, but it is never tested
on the substituted preparations.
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
open Direct.Tail.Replay.Route (fromWork)
open Direct.Tail.Replay.Comparison (Decoder RowLimit)
open ExtractMeter (Strategy)
open Meter (Cost)

variable {W : Type} [Fintype W] (r : Route W) (x : Input) (s : Array F)
    (read : W → Array F)
open Direct.Tail.Check (verify verify_iff initial stored audit?)
open Direct.Tail.Sign (output_cm)

variable (cells left : W → Array F)
open Transfer (reports keptEvent attempts)
variable (C : Strategy W) (D : Decoder x.profile W) (rate : Cost → ℝ)
    (R : ℕ) (B : W → Hash → Prop)

def completed : SelectedEvent W x.profile :=
  fun d H w zs => B w H ∧ Complete r x s read cells left d H w zs

def paid :=
  probability C.prover xor C.calls (fun w H => Accepted r x s w H ∧ ¬earlier r s cells left w) +
  (reports r x s C.prover C.calls R (Conflict r x s read) +
    reports r x s C.prover C.calls R (Rejected x.profile read)) +
  (((width x.profile : ℝ)+1) *
    (probability C.prover xor C.calls (diagnostic r x s read) +
      Real.sqrt (r.overlap x s (fromWork read) C.prover C.calls * rate (D.cost C)) +
      Direct.Tail.Replay.price C.calls) +
    attempts r x s C.prover C.calls R)

theorem retained :
    reports r x s C.prover C.calls R (keptEvent r x s read B) ≤
    reports r x s C.prover C.calls R (completed r x s read cells left B) +
      probability C.prover xor C.calls (fun w H => Accepted r x s w H ∧ ¬earlier r s cells left w) := by
  let test := fun w (_ : Hash) => ¬earlier r s cells left w
  have only := selected_anchor C.prover C.calls x.profile (Direct.Tail.Sign.atSeed r)
    (Accepted r x s) R test
  refine le_trans ?_ (add_le_add le_rfl only)
  apply transfer_union
  rintro d H w zs _ _ ⟨target,ok⟩
  by_cases pre : earlier r s cells left w
  · exact .inl ⟨target,finish pre ok⟩
  · exact .inr pre

private theorem cost (a b c d e f : ℝ) (all : a ≤ b+c+d) (initial : b ≤ e+f) :
    a ≤ e + (f+c+d) := by linarith only [all,initial]

theorem audit_cost (pos : 0 < R) (pin : QuadSetup.Receipt x.profile.capacity s)
    (cpu : D.Computed read) (limit : RowLimit x.profile s rate) :
    probability C.prover xor C.calls (fun w H => Accepted r x s w H ∧ B w H) ≤
      reports r x s C.prover C.calls R (completed r x s read cells left B) +
        paid r x s read cells left C D rate R :=
  cost _ _ _ _ _ _ (Transfer.delivery_cost r x s read R B C D rate pos pin cpu limit)
    (retained r x s read cells left C R B)

end Cryptix.CertiAkita.Direct.Fork.Tail

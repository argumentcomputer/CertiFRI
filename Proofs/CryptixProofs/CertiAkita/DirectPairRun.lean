import CryptixProofs.CertiAkita.DirectPairObserved
import CryptixProofs.CertiAkita.DirectPairOracleLaw
import CryptixProofs.CertiAkita.DirectPairMaskSelectors

/-!
# From disagreement mass to a pair of measured work words

Each fresh comparison is bounded by a program that reads just the
two measured words and the primary oracle. The second preparation
performs its calls through a reversible branch selector. The
comparison does not take either oracle table as a data argument.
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

def Job.router : (j : Job) → Selector j.mask
  | .digit e => digitSelector e
  | .signed e => laneSelector e

def Job.implementation : (j : Job) → j.router.Implementation
  | .digit e => digitCircuit e
  | .signed e => laneCircuit e

theorem Job.models (j : Job) : j.router.Models := ⟨j.implementation⟩

abbrev Joint := (Bool × Space) → Digest64
def original (G : Joint) : Hash := fun z => G (false,z)

theorem original_eq (H J : Hash) : original (joint H J) = H := rfl

variable {W : Type} [Fintype W]

theorem covered {K Y : Type} (S : Samples (World W) (Hash × K) Y)
    (D : World W → World W → Prop) {mask : Space → Prop} (R : Selector mask)
    (C : Strategy W) (win : W → W → Joint → Prop)
    (upper : ∀ a, S.mass a ≤ born C.prover C.calls a)
    (success : ∀ a J i, let b : World W := (join mask J a.1,i)
      S.key b = S.key a → D a b → win a.2.2.2 i.2.2 (joint a.1 J)) :
    Refresh.fresh mask S D ≤ pairRun R C win := by
  rw [pairRun_eq,Refresh.fresh]
  refine Finset.sum_le_sum fun a _ => ?_
  refine mul_le_mul (upper a) ?_ ?_ (born_nonneg ..)
  · refine Finset.sum_le_sum fun J _ => Finset.sum_le_sum fun i _ => ?_
    rw [Refresh.second]
    split
    · next yes =>
      rw [ite_eq_left (success a J i yes.1 yes.2)]
      exact upper _
    · split <;> first | exact born_nonneg .. | exact le_rfl
  · refine Finset.sum_nonneg fun J _ => Finset.sum_nonneg fun i _ => ?_
    unfold Refresh.second
    split <;> first | exact S.nonneg _ | exact le_rfl

def win (front : Front) (x : Input) (s : Array F) (data : W → Observation) (j : Job)
    (w t : W) (G : Joint) := accepts x s ((compare front (data t) (data w) j).run (original G))

def experiment (C : Strategy W) (front : Front) (x : Input) (s : Array F)
    (data : W → Observation) (j : Job) :=
  pairRun j.router C (win front x s data j)

structure Run (T : Trial W) (x : Input) (cells : W → Array F) (C : Strategy W)
    (data : W → Observation) : Prop where
  width : aligned T x
  radius : T.radius ≤ 8
  state : C.prover = T.prover
  calls : C.calls = T.queries
  read : ∀ z : World W, data z.2.2.2 = observed T cells z

variable {T : Trial W} {x : Input} {cells : W → Array F} {C : Strategy W}
    {data : W → Observation}

theorem Run.digit (run : Run T x cells C data) (front : Front) (e : Edge) :
    Refresh.fresh (Refresh.digits e) (Readout.samples T e) (Readout.disputed T e) ≤
      experiment C front x T.setup data (.digit e) := by
  apply covered
  · intro a
    rw [run.state,run.calls]
    simp only [Readout.samples]
    split <;> first | exact le_rfl | exact born_nonneg ..
  · intro a J i b _ hit
    change win front x T.setup data (.digit e) a.2.2.2 b.2.2.2 (joint a.1 J)
    rw [win,original_eq,run.read a,run.read b]
    exact digit_hit T front x cells run.width run.radius e a b a.1 hit

theorem Run.signed (run : Run T x cells C data) (front : Front) (e : Edge) :
    Refresh.fresh (SignedMask.lanes e) (Selection.data T x front cells e)
      (Selection.dispute T x front cells e) ≤ experiment C front x T.setup data (.signed e) := by
  apply covered
  · intro a
    rw [run.state,run.calls]
    simp only [Selection.data]
    split <;> first | exact le_rfl | exact born_nonneg ..
  · intro a J i b same hit
    change win front x T.setup data (.signed e) a.2.2.2 b.2.2.2 (joint a.1 J)
    rw [win,original_eq,run.read a,run.read b]
    cases e
    · exact initial_hit T front x cells run.width a b a.1 same hit
    · exact carried_hit T front x cells run.width a b J rfl same hit

end Cryptix.CertiAkita.Direct.Product.Physical.Pair

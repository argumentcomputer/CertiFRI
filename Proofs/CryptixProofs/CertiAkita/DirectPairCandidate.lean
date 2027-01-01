import CryptixProofs.CertiAkita.DirectPairReplay
import CryptixProofs.CertiAkita.DirectPairReportBounded

/-!
# A concrete pair of observations and its comparison output

The postprocessor receives just the two measured work words. A
carried signed comparison reconstructs both first endpoints. Every
query in this reconstruction can use the first oracle because the
second preparation changes only the second signed domain.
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

inductive Job where
  | digit (e : Edge)
  | signed (e : Edge)

def Job.mask : Job → Space → Prop
  | .digit e => Refresh.digits e
  | .signed e => SignedMask.lanes e

def Job.calls : Job → ℕ
  | .signed .second => 2266
  | _ => 0

structure Observation where
  packet : Packet
  cells : Array F
  u : Array F
  v : Array F

def Observation.digits (a : Observation) : Edge → Array F
  | .first => a.u
  | .second => a.v

inductive Candidate where
  | digit (e : Edge) (u v : Array F)
  | source (h k : Header) (cells u cells' u' : Array F)
  | child (h k : Second.Header) (u v u' v' : Array F)

def accepts (x : Input) (s : Array F) : Option Candidate → Prop
  | none => False
  | some (.digit e u v) => ExtractRegistry.Conflict (shape e x.profile) s 8 u v
  | some (.source h k cells u cells' u') =>
    parentSeed h = parentSeed k ∧ initialBad x s h k cells u cells' u'
  | some (.child h k u v u' v') => Second.seed h = Second.seed k ∧ childBad x s h k u v u' v'

def source? (front : Front) (a b : Observation) : Option Candidate := do
  let h ← head? front a.packet
  let k ← head? front b.packet
  return .source h k a.cells a.u b.cells b.u

def child? (front : Front) (a b : Observation) : Program Candidate :=
  andThen? (replay front a.packet) fun h =>
    andThen? (replay front b.packet) fun k => .pure (some (.child h k a.u a.v b.u b.v))

def compare (front : Front) (a b : Observation) : Job → Program Candidate
  | .digit e => .pure (some (.digit e (a.digits e) (b.digits e)))
  | .signed .first => .pure (source? front a b)
  | .signed .second => child? front a b

theorem uniform (f : Front) (b : Packet) : (replay f b).QueryBound 1133 :=
  (replay_bound f b).mono (by cases b.x.profile <;> decide +kernel)

theorem compare_bound (f : Front) (a b : Observation) (j : Job) :
    (compare f a b j).QueryBound j.calls := by
  rcases j with e|e
  · trivial
  cases e
  · trivial
  · exact bound_next (uniform f a.packet) fun _ =>
      bound_next (m:=0) (uniform f b.packet) fun _ => by trivial

theorem shared_prior (f : Front) (b : Packet) (H J : Hash) :
    Sequential.middle (frozen f (join (SignedMask.lanes .second) J H)) b
        (join (SignedMask.lanes .second) J H) = Sequential.middle (frozen f H) b H := by
  rw [← middle_eq,← middle_eq,Sequential.middle,Sequential.middle,
    ← first_stable,← first_stable f b H,SignedMask.rest,OracleSplit.fixed_view]

theorem child_run (f : Front) (a b : Observation) (H : Hash) :
    (child? f a b).run H =
      (Sequential.middle (frozen f H) a.packet H).bind fun h =>
        (Sequential.middle (frozen f H) b.packet H).bind fun k =>
          some (.child h k a.u a.v b.u b.v) := by
  simp only [child?,run_next,replay_exact,OracleComp.run_pure]

end Cryptix.CertiAkita.Direct.Product.Physical.Pair

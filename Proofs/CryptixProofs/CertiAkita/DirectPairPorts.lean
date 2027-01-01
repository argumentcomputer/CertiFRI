import CryptixProofs.CertiAkita.DirectPairRun
import CryptixProofs.CertiAkita.MeterPorts

/-!
# Fixed wire order on both sides of a paired computation

The first and the second work words occupy consecutive disjoint
blocks, preserving the original basis encodings. The joint address
port has a table-select bit followed by the normal physical address.
The response is a 512-bit digest in the existing byte convention.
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

open Meter (bits Word Format)
open Meter.Matrix (word_width answer_width answerBits answerBits_injective portCast)
open ExtractMeter (keyWidth)

abbrev Two (W : Type) [Fintype W] := Word (bits W + bits W)

variable {W : Type} [Fintype W]

def wire (labels : W ↪ Word (bits W)) (a b : W) : Two W :=
  Fin.append (labels a) (labels b)

theorem wire_left (labels : W ↪ Word (bits W)) (a b : W) (i : Fin (bits W)) :
    wire labels a b (i.castAdd (bits W)) = labels a i := by
  rw [wire,Fin.append_left]

theorem wire_right (labels : W ↪ Word (bits W)) (a b : W) (i : Fin (bits W)) :
    wire labels a b (Fin.natAdd (bits W) i) = labels b i := by
  rw [wire,Fin.append_right]

theorem wire_injective (labels : W ↪ Word (bits W)) {a b c d : W}
    (same : wire labels a b = wire labels c d) : a = c ∧ b = d := by
  constructor
  · apply labels.injective
    funext i
    rw [← wire_left labels a b,← wire_left labels c d,same]
  · apply labels.injective
    funext i
    rw [← wire_right labels a b,← wire_right labels c d,same]

def ports (W : Type) [Fintype W] {Z : Type} (out : Meter.Output Z) :
    Format (Bool × Space) Digest64 (Two W) Z where
  keyWidth := keyWidth+1
  key := ⟨encodeJoint,encodeJoint_injective⟩
  answer := (⟨answerBits,answerBits_injective⟩ : Digest64 ↪ Word 512).trans
    (portCast answer_width.symm).toEmbedding
  work := (portCast (word_width (bits W+bits W)).symm).toEmbedding
  result := out

theorem ports_input {Z : Type} (out : Meter.Output Z) (w : Two W) (i : Fin (bits (Two W))) :
    (ports W out).work w i = w (i.cast (word_width _)) := rfl

theorem ports_key {Z : Type} (out : Meter.Output Z) (z : Bool × Space) :
    (ports W out).key z = encodeJoint z := rfl

theorem ports_answer {Z : Type} (out : Meter.Output Z) (digest : Digest64)
    (i : Fin (bits Digest64)) :
    (ports W out).answer digest i = answerBits digest (i.cast answer_width) := rfl

abbrev JointProgram (Z : Type) := OracleComp (fun _ : Bool × Space => Digest64) Z

variable {Z : Type}

/-- The public comparison always queries the primary table. -/
def primary : Calls Z → JointProgram Z
  | .pure v => .pure v
  | .queryBind x k => .queryBind (false,x) (fun d => primary (k d))

theorem primary_run (G : Joint) (p : Calls Z) :
    (primary p).run G = p.run (original G) := by
  induction p with
  | pure => rfl
  | queryBind z k ih =>
    rw [primary,OracleComp.run_queryBind,OracleComp.run_queryBind,ih]
    rfl

theorem primary_bound (p : Calls Z) (n : ℕ) (ok : p.QueryBound n) :
    (primary p).QueryBound n := by
  induction p generalizing n with
  | pure => trivial
  | queryBind z k ih =>
    cases n with
    | zero => exact False.elim ok
    | succ n =>
      rw [primary,OracleComp.queryBound_queryBind_succ]
      exact fun d => ih d n (ok d)

end Cryptix.CertiAkita.Direct.Product.Physical.Pair

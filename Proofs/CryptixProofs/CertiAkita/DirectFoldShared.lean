import CryptixProofs.CertiAkita.DirectFoldComparison
import CryptixProofs.CertiAkita.DirectFoldReadout

/-!
# The measured first opening and the carried F row share their setup

On the matched active length, the first label selects exactly the
width of the native packet. Its pinned setup must therefore be the
unique setup derived in the run. This removes the prior-commitment
exception from the measured child failure.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Product.Fold

variable {κ : Type} [ShellTape κ]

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

open ExtractRegistry (World Trial Samples born mass marginal born_nonneg disturbance)
open Readout (book samples conflicts recordBoth)
open ExtractRegistry.Observation (Plan forget)

theorem first_length {a : Profile} {wide : Bool}
    (same : (Shape.mk .first wide).active = (shape .first a).active) :
    (⟨.first,wide⟩ : Shape) = shape .first a ∧
    (if wide then 8388608 else 4194304) = a.capacity := by
  cases a <;> cases wide <;> first | exact ⟨rfl,rfl⟩ | contradiction

variable {W : Type} [Fintype W] (T : Trial W)
    {front : Front} {ω : World W} {r : Record}

theorem prior_measured (checked : T.verifier = pipeline front)
    (taken : T.takes ω r) (held : T.held .first ω)
    (live : Endpoint r (T.read .first ω) (T.read .second ω))
    (g : Frame front (T.input ω.2.2.2) ω.1 r) :
    PriorOK g (T.read .first ω) := by
  have run := taken.1
  rw [checked] at run
  have schema := g.left_shape run
  rw [← g.aligned] at schema
  have size := held.1.symm.trans live.1
  rw [schema] at size
  obtain ⟨shapeEq,capacity⟩ := first_length size
  have der := (QuadSetup.receipt_iff ..).mpr T.pinned
  rw [capacity,g.profile] at der
  have same := Option.some.inj (der.symm.trans g.setup)
  have ok := held.2.2
  rw [shapeEq,same,(Readout.image_choice T taken).1] at ok
  rw [PriorOK,g.parent_child,g.leftImage]
  exact ok

def PhysicalGap {b : Packet} {H : Hash} (g : Frame front b H r) (cells u v : Array F) :=
  (ChildReport g v ∧ ¬Explains₂ g.child u v ∧ ChildDispute g u v) ∨
    ParentFailure g cells u v

theorem gap_measured (checked : T.verifier = pipeline front)
    (taken : T.takes ω r) (held : T.held .first ω)
    (live : Endpoint r (T.read .first ω) (T.read .second ω)) (cells : Array F) :
    Gap front (T.input ω.2.2.2) ω.1 r cells (T.read .first ω) (T.read .second ω) ↔
      ∃ g : Frame front (T.input ω.2.2.2) ω.1 r,
        PhysicalGap g cells (T.read .first ω) (T.read .second ω) := by
  have run := taken.1
  rw [checked] at run
  rw [gap_iff run,Remaining,or_iff_right (not_not.mpr live)]
  refine exists_congr fun g => or_congr_left ?_
  have ok := prior_measured T checked taken held live g
  simp only [ChildFailure,ok,not_true,false_or]

def PhysicalMiss (pin : Sequential.Public) (front : Front) (decode : W → Array F) (ω : World W) :=
  let w := ω.2.2.2
  let u := T.read .first ω
  let v := T.read .second ω
  pin.input = some (T.input w).x ∧ ∃ r, T.takes ω r ∧
    (¬T.held .first ω ∨ ¬T.held .second ω ∨ ¬Endpoint r u v ∨
      ∃ g : Frame front (T.input w) ω.1 r, PhysicalGap g (decode w) u v)

theorem physical_miss (pin : Sequential.Public) (decode : W → Array F)
    (checked : T.verifier = pipeline front) :
    Miss T pin front decode = PhysicalMiss T pin front decode := by
  funext z
  apply propext
  unfold Miss PhysicalMiss
  dsimp only
  apply and_congr_right
  intro _
  refine exists_congr fun record => and_congr_right fun taken => ?_
  by_cases left : T.held .first z
  · by_cases ok : Endpoint record (T.read .first z) (T.read .second z)
    · rw [gap_measured T checked taken left ok,or_iff_right (not_not.mpr ok)]
    · simp only [Gap,ok,not_false_eq_true,true_or,or_true]
  · simp only [left,not_false_eq_true,true_or]

end Cryptix.CertiAkita.Direct.Product.Fold

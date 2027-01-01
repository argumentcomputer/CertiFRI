import CryptixProofs.CertiAkita.DirectSignedBranches

/-!
# From measured openings to the remaining physical cases

The trial records the two candidate arrays in order. No caller
supplies a first opening scalar. For radii at most eight, the
measured prior opening supplies the weak input bound needed by
the child response before the source range has been recovered.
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

open Readout (book samples conflicts)

variable {W : Type} [Fintype W] (T : Trial W) (front : Front)

theorem prior {ω : World W} {r : Record} (implementation : T.verifier = reader front)
    (taken : T.takes ω r) (held : T.held .first ω)
    (live : Endpoint r (T.read .first ω) (T.read .second ω)) :
    letI := tape ω.1
    ∀ g : Frame front (T.input ω.2.2.2) ω.1 r, PriorOK g (T.read .first ω) := by
  let inst : ShellTape Space := tape ω.1
  intro g
  have executed := taken.1
  rw [implementation,ran_eq] at executed
  have schema := g.left_shape executed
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

def defective (b : Packet) (H : Hash) (r : Record) (cells u v : Array F) :=
  letI := tape H
  ∃ g : Frame front b H r, Defect g cells u v

def missing (x : Input) (cells : W → Array F) (ω : World W) :=
  let w := ω.2.2.2
  let u := T.read .first ω
  let v := T.read .second ω
  (T.input w).x = x ∧ ∃ r, T.takes ω r ∧
    (¬T.held .first ω ∨ ¬T.held .second ω ∨ ¬Endpoint r u v ∨
      defective front (T.input w) ω.1 r (cells w) u v)

variable {x : Input} {ω : World W} {r : Record} {cells : W → Array F}

theorem from_gap (implementation : T.verifier = reader front) (radius : T.radius ≤ 8)
    (fixed : (T.input ω.2.2.2).x = x) (taken : T.takes ω r)
    (held : T.held .first ω) (live : Endpoint r (T.read .first ω) (T.read .second ω))
    (clear : ¬missing T front x cells ω) :
    letI := tape ω.1
    Gap front (T.input ω.2.2.2) ω.1 r (cells ω.2.2.2) (T.read .first ω) (T.read .second ω) →
      Selection.eligible T x front cells .first ω ∨ Selection.eligible T x front cells .second ω := by
  let inst : ShellTape Space := tape ω.1
  intro gap
  have executed := taken.1
  rw [implementation,ran_eq] at executed
  have weak : Bounded 8 (T.read .first ω) := fun i => (held.2.1 i).trans radius
  have ruled : ¬defective front (T.input ω.2.2.2) ω.1 r
      (cells ω.2.2.2) (T.read .first ω) (T.read .second ω) :=
    fun bad => clear ⟨fixed,r,taken,.inr (.inr (.inr bad))⟩
  rcases gap with bad|⟨g,bad|bad⟩
  · exact (bad live).elim
  · obtain ⟨report,wrong⟩ := bad
    have prev := prior T front implementation taken held live g
    rcases child_branch executed (cells ω.2.2.2) _ _ weak live.1 g prev report wrong with cf|hit
    · exact (ruled ⟨g,report,.inl ⟨wrong,cf⟩⟩).elim
    · exact .inr ⟨fixed,hit⟩
  · obtain ⟨childOK,link,report,wrong⟩ := bad
    by_cases valid : InitialOK g (cells ω.2.2.2)
    · have ne : ¬Explains₁ g.parent (cells ω.2.2.2) (T.read .first ω) :=
        fun eq => wrong ((source_iff ..).mpr ⟨valid,eq⟩)
      rcases parent_branch executed _ _ (T.read .second ω) g valid report ne with cf|hit
      · exact (ruled ⟨g,childOK,.inr ⟨link,report,.inr ⟨ne,cf⟩⟩⟩).elim
      · exact .inl ⟨fixed,hit⟩
    · exact (ruled ⟨g,childOK,.inr ⟨link,report,.inl valid⟩⟩).elim

end Cryptix.CertiAkita.Direct.Product.Physical

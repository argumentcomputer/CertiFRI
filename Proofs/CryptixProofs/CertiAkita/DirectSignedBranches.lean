import CryptixProofs.CertiAkita.DirectSignedSelection

/-!
# Accounting for all partial mismatches on the physical reader

An equal canonical F path with a wrong H is no longer an open
case by itself. There must be a response conflict or a live
signed prediction event at the actual seed for that fold.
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

variable {front : Front} {b : Packet} {H : Hash} {r : Record}

section
variable {κ : Type} [ShellTape κ]

def ChildCollision (g : Frame front b H r) (u v : Array F) :=
  let h := g.child
  let s := g.table
  NarrowConflict s (childH h.a v) (canonical₂ s h u) ∨
    NarrowConflict s (childF h.a v) (previousF h.a s u) ∨ ResponseConflict₂ h s u v

def ParentCollision (g : Frame front b H r) (cells u : Array F) :=
  let h := g.parent
  let s := g.table
  QuadSuccessor.Path.Conflict s (sourceH h.x.profile u) (canonical₁ s h cells) ∨
    QuadSuccessor.Path.Conflict s (sourceF h.x.profile u) (initialF h.x.profile s cells) ∨
    ResponseConflict₁ h s cells u

def Defect (g : Frame front b H r) (cells u v : Array F) :=
  ChildReport g v ∧
    ((¬Explains₂ g.child u v ∧ ChildCollision g u v) ∨
      (Explains₂ g.child u v ∧ ParentReport g u ∧
        (¬InitialOK g cells ∨ (¬Explains₁ g.parent cells u ∧ ParentCollision g cells u))))

end

theorem child_branch (run : Ran (frozen front H) b H r) (cells u v : Array F)
    (weak : Bounded 8 u) (size : u.size = r.left.schema.active) :
    letI := tape H
    ∀ g : Frame front b H r, PriorOK g u → ChildReport g v → ¬Explains₂ g.child u v →
      ChildCollision g u v ∨ Live front b H cells u v .second := by
  let inst : ShellTape Space := tape H
  intro g prior report ne
  rcases child_comparison run report prior ne with collision|⟨_,collision|same⟩
  · exact .inl (.inl collision)
  · exact .inl (.inr (.inl collision))
  have ranged := report.values.signed
  rw [g.right_shape run] at ranged
  rcases response₂ g.child r.secondValues g.table u v report.equations g.previousLength weak
      ranged same with collision|ok
  · exact .inl (.inr (.inr collision))
  right
  have schema := g.left_shape run
  rw [← g.aligned] at schema
  rw [schema] at size
  let pair : CarriedPair b.x :=
    ⟨g.child,u,v,g.table,g.profile,g.previousLength,g.setup,⟨size,weak,prior⟩,
      (report.checked run).2,ranged⟩
  unfold Live
  rw [seed_child _ g.joined,label_second g.joined]
  refine ⟨⟨pair,rfl,rfl,g.joined,rfl,rfl⟩,?_,child_match H g.child u v ok⟩
  simp only [carried]
  exact ne

theorem parent_branch (run : Ran (frozen front H) b H r) (cells u v : Array F) :
    letI := tape H
    ∀ g : Frame front b H r, InitialOK g cells → ParentReport g u → ¬Explains₁ g.parent cells u →
      ParentCollision g cells u ∨ Live front b H cells u v .first := by
  let inst : ShellTape Space := tape H
  intro g prior report ne
  rcases source_comparison run report prior ne with collision|⟨_,collision|same⟩
  · exact .inl (.inl collision)
  · exact .inl (.inr (.inl collision))
  have ranged := report.values.signed
  rw [g.left_shape run] at ranged
  rcases response₁ g.parent r.firstValues g.table cells u report.equations g.root.2.2 ranged
      same with collision|ok
  · exact .inl (.inr (.inr collision))
  right
  let pair : SourcePair b.x :=
    ⟨g.parent,cells,u,g.table,g.bound,g.root,g.setup,prior,(report.checked run).2⟩
  unfold Live
  rw [seed_parent _ g.entered,label_first g.entered]
  exact ⟨⟨pair,rfl,rfl,g.entered,rfl,rfl⟩,ne,parent_match H g.parent cells u ok⟩

end Cryptix.CertiAkita.Direct.Product.Physical

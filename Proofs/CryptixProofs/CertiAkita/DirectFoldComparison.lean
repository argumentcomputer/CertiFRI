import CryptixProofs.CertiAkita.DirectFoldDisputes
import CryptixProofs.CertiAkita.DirectFoldObligations

/-!
# Where consistency can still fail

First compare the partial payload H with the commitment recomputed
from the predecessor. An equal payload and different decoded image
yield a short row disagreement. For a different payload, compare F
as well. This leaves the wrong partial commitment on branches where
the entire carried F path is already the canonical one.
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

open QuadSuccessor (Columns balanced negativeBit decodeBits load Each)
open QuadSuccessor.Radix16 (part project scalar_project small small_iff)
open QuadField (scalar)

open QuadSuccessor.Radix16 (planes_small)
open ExtractRegistry (images blocks)

variable {front : Front} {b : Packet} {H : Hash} {r : Record}
    {g : Frame front b H r} {u v cells : Array F}

def PriorOK (g : Frame front b H r) (u : Array F) :=
  ExtractRegistry.commit (shape .first g.child.a) g.table u = g.child.previous.cm

def InitialOK (g : Frame front b H r) (cells : Array F) :=
  commit? g.parent.x g.table cells = some g.parent.cm

def ChildDispute (g : Frame front b H r) (u v : Array F) :=
  let h := g.child
  let s := g.table
  NarrowConflict s (childH h.a v) (canonical₂ s h u) ∨
  (h.opening ≠ payload₂ s h u ∧
    (NarrowConflict s (childF h.a v) (previousF h.a s u) ∨ childF h.a v = previousF h.a s u))

def ParentDispute (g : Frame front b H r) (cells u : Array F) :=
  let h := g.parent
  let s := g.table
  QuadSuccessor.Path.Conflict s (sourceH h.x.profile u) (canonical₁ s h cells) ∨
  (h.opening ≠ payload₁ s h cells ∧
    (QuadSuccessor.Path.Conflict s (sourceF h.x.profile u) (initialF h.x.profile s cells) ∨
      sourceF h.x.profile u = initialF h.x.profile s cells))

theorem child_comparison (run : Ran (pipeline front) b H r) (verified : ChildReport g v)
    (prior : PriorOK g u) (bad : ¬Explains₂ g.child u v) :
    ChildDispute g u v := by
  obtain ⟨src,op⟩ := verified.checked run
  obtain ⟨a,c⟩ := child_main_small g.child.a v (g.right_shape run ▸ verified.values.signed)
  by_cases eq : g.child.opening = payload₂ g.table g.child u
  · left
    rw [eq] at op
    rcases op.narrow (valid₂ g.table g.child u) c (planes_small _ _) with same|hit
    · exact (bad (explains₂ _ _ _ _ same)).elim
    · exact hit
  · exact .inr ⟨eq,(src.narrow (previous_checked _ prior) a (planes_small _ _)).symm⟩

theorem source_comparison (run : Ran (pipeline front) b H r) (verified : ParentReport g u)
    (prior : InitialOK g cells) (bad : ¬Explains₁ g.parent cells u) :
    ParentDispute g cells u := by
  obtain ⟨src,op⟩ := verified.checked run
  by_cases eq : g.parent.opening = payload₁ g.table g.parent cells
  · left
    rw [eq] at op
    rcases op.compare (valid₁ g.table g.parent cells) with same|hit
    · exact (bad (explains₁ _ _ _ _ same)).elim
    · exact hit
  · exact .inr ⟨eq,(src.compare (initial_checked prior)).symm⟩

theorem source_iff (g : Frame front b H r) (cells u : Array F) :
    Source g cells u ↔ InitialOK g cells ∧ Explains₁ g.parent cells u := by
  unfold Source InitialOK
  rw [g.bound]

def ChildFailure (g : Frame front b H r) (u v : Array F) :=
  ChildReport g v ∧ ¬Explains₂ g.child u v ∧ (¬PriorOK g u ∨ ChildDispute g u v)

def ParentFailure (g : Frame front b H r) (cells u v : Array F) :=
  ChildReport g v ∧ Explains₂ g.child u v ∧ ParentReport g u ∧
    (¬InitialOK g cells ∨ (¬Explains₁ g.parent cells u ∧ ParentDispute g cells u))

def Remaining (front : Front) (b : Packet) (H : Hash) (r : Record) (cells u v : Array F) :=
  ¬Endpoint r u v ∨ ∃ g : Frame front b H r, ChildFailure g u v ∨ ParentFailure g cells u v

theorem gap_iff (run : Ran (pipeline front) b H r) (cells u v : Array F) :
    Gap front b H r cells u v ↔ Remaining front b H r cells u v := by
  unfold Gap Remaining
  apply or_congr_right
  refine exists_congr fun g => or_congr ?_ ?_
  · constructor
    · rintro ⟨ok,ne⟩
      refine ⟨ok,ne,or_iff_not_imp_left.mpr fun yes => ?_⟩
      exact child_comparison run ok (not_not.mp yes) ne
    · exact fun ⟨ok,ne,_⟩ => ⟨ok,ne⟩
  · constructor
    · rintro ⟨right,link,left,bad⟩
      refine ⟨right,link,left,?_⟩
      by_cases yes : InitialOK g cells
      · have ne : ¬Explains₁ g.parent cells u := fun eq =>
          bad ((source_iff g cells u).mpr ⟨yes,eq⟩)
        exact .inr ⟨ne,source_comparison run left yes ne⟩
      · exact .inl yes
    · rintro ⟨right,link,left,bad⟩
      refine ⟨right,link,left,fun ok => ?_⟩
      obtain ⟨initial,correct⟩ := (source_iff g cells u).mp ok
      exact bad.elim (· initial) (fun h => h.1 correct)

end Cryptix.CertiAkita.Direct.Product.Fold

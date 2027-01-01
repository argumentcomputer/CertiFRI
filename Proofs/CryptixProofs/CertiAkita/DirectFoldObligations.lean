import CryptixProofs.CertiAkita.DirectFoldReport

/-!
# Separating terminal, inter-fold and original-column obligations

These are predicates on one run and three candidate arrays. An
inter-fold disagreement is charged only after the child's digit,
image and response equations have been recovered. An original
column disagreement requires both reports and matching child
partials. The discharged first scalar is absent from the inputs.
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

variable {front : Front} {b : Packet} {H : Hash} {r : Record} {B : Book}

def Endpoint (r : Record) (u v : Array F) :=
  u.size = r.left.schema.active ∧ v.size = r.right.schema.active ∧ TraceLine.Correct v r.output

def Source (g : Frame front b H r) (cells u : Array F) :=
  commit? b.x g.table cells = some g.parent.cm ∧ Explains₁ g.parent cells u

def ChildGap (g : Frame front b H r) (u v : Array F) :=
  ChildReport g v ∧ ¬Explains₂ g.child u v

def SourceGap (g : Frame front b H r) (cells u v : Array F) :=
  ChildReport g v ∧ Explains₂ g.child u v ∧ ParentReport g u ∧ ¬Source g cells u

def Gap (front : Front) (b : Packet) (H : Hash) (r : Record) (cells u v : Array F) :=
  ¬Endpoint r u v ∨ ∃ g : Frame front b H r, ChildGap g u v ∨ SourceGap g cells u v

structure Consistent (g : Frame front b H r) (cells u v : Array F) : Prop where
  right : ChildReport g v
  joined : Explains₂ g.child u v
  left : ParentReport g u
  source : Source g cells u
  parentImage : g.child.previous.cm = g.parent.next
  childImage : r.ticket.prev.cm = g.child.next
  application : Application front b cells

def Witness (front : Front) (b : Packet) (H : Hash) (r : Record) (cells u v : Array F) :=
  ∃ g : Frame front b H r, Consistent g cells u v

theorem recovered (cells : Array F) (run : Ran (pipeline front) b H r)
    (safe : ¬Lost b.x front B b H)
    (good : ¬Gap front b H r cells (firstArray B H r) (secondArray B H r)) :
    Witness front b H r cells (firstArray B H r) (secondArray B H r) := by
  obtain ⟨g⟩ := frame run
  have endpoints : Endpoint r (firstArray B H r) (secondArray B H r) :=
    Classical.byContradiction fun bad => good (.inl bad)
  obtain ⟨sz,len,last⟩ := endpoints
  have childOk := child g run safe len last
  have link : Explains₂ g.child (firstArray B H r) (secondArray B H r) :=
    Classical.byContradiction fun bad => good (.inr ⟨g,.inl ⟨childOk,bad⟩⟩)
  have parentOk := parent g run safe sz childOk link
  have live : Source g cells (firstArray B H r) :=
    Classical.byContradiction fun bad => good (.inr ⟨g,.inr ⟨childOk,link,parentOk,bad⟩⟩)
  exact ⟨g,childOk,link,parentOk,live,g.parent_child,g.child_line run,
    g.application cells _ live.1 parentOk.equations live.2⟩

theorem Witness.application {cells u v : Array F} (ok : Witness front b H r cells u v) :
    Application front b cells := by
  obtain ⟨_,data⟩ := ok
  exact data.application

theorem Witness.opening {cells u v : Array F} (ok : Witness front b H r cells u v) :
    ∃ cm q, b.cm = QuadProduct.encodeRow cm ∧
      Direct.derive? front b.x b.cm b.arithmetic = some q ∧
      q.root = root b.x cm ∧ cells.size = b.x.live ∧
      front b.x b.arithmetic (root b.x cm) = some q ∧
      model q.value = MLE.value b.x.profile cells (q.point.map model) := by
  obtain ⟨_,cm,q,_,enc,_,d,rt,act,_,sz,eq⟩ := ok.application
  exact ⟨cm,q,enc,d,rt,sz,act,eq⟩

end Cryptix.CertiAkita.Direct.Product.Fold

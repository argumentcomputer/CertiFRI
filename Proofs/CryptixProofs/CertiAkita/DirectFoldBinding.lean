import CryptixProofs.CertiAkita.DirectFoldFrame
import CryptixProofs.CertiAkita.DirectCommit

/-!
# Which predecessor is opened at each direct fold

Both selected requests come from one run. Each image handed to the
next stage is the exact image read for that run, and both folds use
one setup. The application clause refers to the same committed cells
as the public 256-byte commitment.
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

variable {front : Front} {b : Packet} {H : Hash} {r : Record}

def Application (front : Front) (b : Packet) (cells : Array F) :=
  ∃ s cm q, QuadSetup.derive? b.x.profile.capacity = some s ∧
    b.cm = QuadProduct.encodeRow cm ∧ commit? b.x s cells = some cm ∧
    Direct.derive? front b.x b.cm b.arithmetic = some q ∧ q.root = root b.x cm ∧
    front b.x b.arithmetic (root b.x cm) = some q ∧
    q.point.length = b.x.profile.nv ∧ cells.size = b.x.live ∧
    model q.value = MLE.value b.x.profile cells (q.point.map model)

namespace Frame

variable (g : Frame front b H r)

theorem parent_child : g.child.previous.cm = g.parent.next := by
  have eq := g.previous
  rw [Sequential.first,g.entered,Option.bind_some] at eq
  obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp eq
  obtain ⟨e,_,done⟩ := Option.bind_eq_some_iff.mp eq
  exact congrArg Reduction.Pending.cm (Option.some.inj done).symm

theorem child_line (ran : Ran (pipeline front) b H r) :
    r.ticket.prev.cm = g.child.next := ran.2.2.2.2.2.1.trans g.rightImage.symm

theorem aligned : g.child.a = g.parent.x.profile := by rw [g.bound,g.profile]

def parentProblem := Instance.source g.parent r.firstValues g.table
def childProblem := Instance.carried g.child r.secondValues g.table

theorem application (cells u : Array F)
    (bound : commit? b.x g.table cells = some g.parent.cm)
    (ok : Equations g.parentProblem u) (explain : Explains₁ g.parent cells u) :
    Application front b cells := by
  have enc := (image_iff ..).mp g.commitment
  have d := g.derived
  rw [enc] at d
  obtain ⟨rt,len,act,_⟩ := derived_receipt bound d
  have scalar := original₁ g.parent r.firstValues g.table cells u g.root.2.2 ok explain
  rw [g.bound] at scalar
  exact ⟨g.table,g.parent.cm,g.parent.q,g.setup,enc,bound,g.derived,rt,act,len,
    (commit_iff.mp bound).2.2.1,scalar⟩

variable {B : Book}

theorem parent_blocks (ok : Blocks front B b H .first) :
    Equations g.parentProblem (register B .first H r.left.header.next) := by
  obtain ⟨req,hit,holds⟩ := ok
  obtain ⟨other,selected,eq⟩ := g.initial
  obtain rfl := Option.some.inj (hit.symm.trans selected)
  rw [eq,Instance.image,g.leftImage] at holds
  exact (equations_iff ..).mp holds

theorem child_blocks (ok : Blocks front B b H .second) :
    Equations g.childProblem (register B .second H r.right.header.next) := by
  obtain ⟨req,hit,holds⟩ := ok
  obtain ⟨other,selected,eq⟩ := g.carried
  obtain rfl := Option.some.inj (hit.symm.trans selected)
  rw [eq,Instance.image,g.rightImage] at holds
  exact (equations_iff ..).mp holds

end Frame

end Cryptix.CertiAkita.Direct.Product.Fold

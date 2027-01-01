import CryptixProofs.CertiAkita.DirectFoldBinding
import CryptixProofs.CertiAkita.DirectFoldCompression
import CryptixProofs.CertiAkita.DirectFoldResponseEquations

/-!
# Recovered data for the two concrete folds

A child report precedes any use of the first product opening.
The parent report follows only once the child's partial image
has been related to the first array. Both reports retain their
exact setups, headers, image paths, response rows and digit claims.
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

structure Digits {e : Edge} (t : Ticket e) (v : Array F) (c : Claims) : Prop where
  size : v.size = t.schema.active
  signed : Ranged t.schema v
  lanes : Opened t.schema v c
  first : BinaryRanged t.schema v 0 65536
  second : BinaryRanged t.schema v 32768 69632

theorem digits {e : Edge} (t : Ticket e) (v : Array F) (c : Claims)
    (size : v.size = t.schema.active) (signed : Ranged t.schema v) (lanes : Opened t.schema v c) :
    Digits t v c := ⟨size,signed,lanes,(binary_ranges signed).1,(binary_ranges signed).2⟩

structure ChildReport (g : Frame front b H r) (v : Array F) : Prop where
  values : Digits r.right v r.secondValues
  terminal : TraceLine.Correct v r.output
  packed : TraceLine.Original v r.ticket.prev
  equations : Equations g.childProblem v
  paths : ChildPaths g.child g.table v
  partials : model g.child.previous.value =
    previousRecover g.child.a (g.child.previous.point.map model) (decoded₂ g.child.a v)
  images : ∀ j, responseImage g.table (totalZ₂ (shape .second g.child.a) v) j =
    imageTotal₂ (shape .second g.child.a) v (fun grid => imageRows₂ g.child grid j)
  contractions : ∀ j, responseContract₂ g.child (totalZ₂ (shape .second g.child.a) v) j =
    imageTotal₂ (shape .second g.child.a) v (fun grid => carrierRows₂ g.child grid j)

structure ParentReport (g : Frame front b H r) (u : Array F) : Prop where
  values : Digits r.left u r.firstValues
  previous : TraceLine.Original u g.child.previous
  equations : Equations g.parentProblem u
  paths : SourcePaths g.parent g.table u
  partials : model g.parent.q.value =
    MLE.recover g.parent.x.profile (g.parent.q.point.map model) (decoded₁ g.parent.x.profile u)
  images : ∀ j, responseImage g.table (totalZ₁ (shape .first g.parent.x.profile) g.parent u) j =
    imageTotal₁ (shape .first g.parent.x.profile) g.parent u (fun grid => imageRows₁ g.parent grid j)
  contractions : ∀ j, responseContract₁ g.parent (totalZ₁ (shape .first g.parent.x.profile) g.parent u) j =
    imageTotal₁ (shape .first g.parent.x.profile) g.parent u (fun grid => carrierRows₁ g.parent grid j)

theorem child_report (g : Frame front b H r) (v : Array F) (values : Digits r.right v r.secondValues)
    (last : TraceLine.Correct v r.output) (packed : TraceLine.Original v r.ticket.prev)
    (eq : Equations g.childProblem v) : ChildReport g v := by
  obtain ⟨im,co⟩ := response_equations₂ g.child r.secondValues g.table v
    ((equations_iff ..).mpr eq)
  exact ⟨values,last,packed,eq,child_paths _ _ _ _ eq,partial₂ _ _ _ _ g.previousLength eq,im,co⟩

theorem parent_report (g : Frame front b H r) (u : Array F) (values : Digits r.left u r.firstValues)
    (previous : TraceLine.Original u g.child.previous)
    (eq : Equations g.parentProblem u) : ParentReport g u := by
  obtain ⟨im,co⟩ := response_equations₁ g.parent r.firstValues g.table u
    ((equations_iff ..).mpr eq)
  exact ⟨values,previous,eq,source_paths _ _ _ _ eq,partial₁ _ _ _ _ g.root.2.2 eq,im,co⟩

def firstArray (B : Book) (H : Hash) (r : Record) := register B .first H r.left.header.next
def secondArray (B : Book) (H : Hash) (r : Record) := register B .second H r.right.header.next

theorem before_line (run : Ran (pipeline front) b H r)
    (safe : ¬Lost b.x front B b H) (last : TraceLine.Correct (secondArray B H r) r.output) :
    TraceLine.Original (secondArray B H r) r.ticket.prev := by
  obtain ⟨_,_,_,_,line,key,yes⟩ := run
  by_contra wrong
  apply safe
  left;right;right
  rw [Sequential.LineLoss,line]
  unfold secondArray at wrong last
  rw [← key] at wrong last
  exact ⟨r.ticket,rfl,wrong,r.output,yes,last⟩

theorem child (g : Frame front b H r) (run : Ran (pipeline front) b H r)
    (safe : ¬Lost b.x front B b H)
    (length : (secondArray B H r).size = r.right.schema.active)
    (last : TraceLine.Correct (secondArray B H r) r.output) :
    ChildReport g (secondArray B H r) := by
  have original := before_line run safe last
  obtain ⟨_,_,_,link⟩ := chain run
  obtain ⟨⟨_,opened⟩,ok⟩ := link.holds length original (fun bad => safe (.inr (.inr bad)))
  have ranged : Ranged r.right.schema (secondArray B H r) := by
    by_contra fail
    exact safe (.inl (.inr (.inl ⟨r.right,run.2.2.1,length,fail,r.secondValues,run.2.2.2.1,opened⟩)))
  exact child_report g _ (digits _ _ _ length ranged opened) last original (g.child_blocks ok)

theorem parent (g : Frame front b H r) (run : Ran (pipeline front) b H r)
    (safe : ¬Lost b.x front B b H)
    (length : (firstArray B H r).size = r.left.schema.active)
    (right : ChildReport g (secondArray B H r))
    (linked : Explains₂ g.child (firstArray B H r) (secondArray B H r)) :
    ParentReport g (firstArray B H r) := by
  have original := original₂ g.child r.secondValues g.table _ _ g.previousLength right.equations linked
  have old : Required front B b H r :=
    ⟨length,right.values.size,⟨_,g.previous,original⟩,right.terminal⟩
  obtain ⟨⟨ranged,_,_⟩,⟨⟨_,opened⟩,_,_⟩,both⟩ := Product.clean run old safe
  exact parent_report g _ (digits _ _ _ length ranged opened) original (g.parent_blocks (both .first))

end Cryptix.CertiAkita.Direct.Product.Fold

import CryptixProofs.CertiAkita.DirectSignedSeeds

/-!
# Same-key comparisons for the signed prediction tables

The comparison uses the actual pairs occurring at the same seed.
A difference of admitted labels gives a hash event, a disagreement
on the predecessor commitment, or a disagreement in the path for
the partials. No injectivity or uniqueness assumption is used.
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

open SignedMask (Problem)
variable {x : Input}

private def firstLabel (a : Profile) (q : OpeningRequestV1) (v : MLE.Partial a) (cells : Array F) :
    Problem := ⟨a.width,first_room _,v,MLE.planes a cells (q.point.map model)⟩

private def secondLabel (a : Profile) (h : Pending) (v : Previous a) (cells : Array F) :
    Problem := ⟨Second.blocks a,second_room _,v,previousPlanes a cells (h.point.map model)⟩

def SourceConflict (p q : SourcePair x) :=
  SourceHash p q ∨ Disagreement x.profile p.s p.cells q.cells ∨
    QuadSuccessor.Path.Conflict p.s (sourceH x.profile p.u) (sourceH x.profile q.u)

def CarriedConflict (p q : CarriedPair x) :=
  CarriedHash p q ∨ ExtractRegistry.Conflict (shape .first x.profile) p.s 8 p.u q.u ∨
    NarrowConflict p.s (childH x.profile p.v) (childH x.profile q.v)

theorem source_pair (p q : SourcePair x) (key : parentSeed p.h = parentSeed q.h)
    (ne : initial p.h p.cells p.u ≠ initial q.h q.cells q.u) : SourceConflict p q := by
  by_cases bad : SourceHash p q
  · exact .inl bad
  obtain ⟨cm,request,op⟩ := prior_source p q key bad
  have setup := Option.some.inj (p.setup.symm.trans q.setup)
  by_cases unequal : p.cells ≠ q.cells
  · have left := p.prev
    have right := q.prev
    rw [p.bound] at left
    rw [q.bound,← setup,← cm] at right
    exact .inr (.inl (commitment_binding left right unequal))
  have a := p.op
  have b := q.op
  rw [p.bound] at a
  rw [q.bound,← setup,← op] at b
  rcases a.compare b with eq|hit
  · apply (ne _).elim
    change firstLabel p.h.x.profile p.h.q (decoded₁ p.h.x.profile p.u) p.cells =
      firstLabel q.h.x.profile q.h.q (decoded₁ q.h.x.profile q.u) q.cells
    rw [p.bound,q.bound,request,not_not.mp unequal,same₁ _ _ _ eq]
  · exact .inr (.inr hit)

theorem child_pair (p q : CarriedPair x) (key : Second.seed p.h = Second.seed q.h)
    (ne : carried p.h p.u p.v ≠ carried q.h q.u q.v) : CarriedConflict p q := by
  by_cases bad : CarriedHash p q
  · exact .inl bad
  obtain ⟨prev,op⟩ := prior_child p q key bad
  have setup := Option.some.inj (p.setup.symm.trans q.setup)
  by_cases unequal : p.u ≠ q.u
  · have left := p.prev
    have right := q.prev
    rw [p.bound] at left
    rw [q.bound,← setup,← prev] at right
    exact .inr (.inl (ExtractRegistry.binding (by decide +kernel) left right unequal))
  have a := p.op
  have b := q.op
  have ap := (child_main_small _ _ p.range).2
  have bq := (child_main_small _ _ q.range).2
  rw [p.bound] at a ap
  rw [q.bound] at bq
  rw [q.bound,← setup,← op] at b
  rcases a.narrow b ap bq with eq|hit
  · apply (ne _).elim
    change secondLabel p.h.a p.h.previous (decoded₂ p.h.a p.v) p.u =
      secondLabel q.h.a q.h.previous (decoded₂ q.h.a q.v) q.u
    rw [p.bound,q.bound,prev,not_not.mp unequal,same₂ _ _ _ eq]
  · exact .inr (.inr hit)

def Clash (x : Input) (e : Edge) (d : Digest64) (p q : Problem) :=
  match e with
  | .first => ∃ l r : SourcePair x, parentSeed l.h = d ∧ parentSeed r.h = d ∧
      initial l.h l.cells l.u = p ∧ initial r.h r.cells r.u = q ∧ SourceConflict l r
  | .second => ∃ l r : CarriedPair x, Second.seed l.h = d ∧ Second.seed r.h = d ∧
      carried l.h l.u l.v = p ∧ carried r.h r.u r.v = q ∧ CarriedConflict l r

theorem clash {e : Edge} {d : Digest64} {p q : Problem}
    (a : Admitted x e d p) (b : Admitted x e d q) (ne : p ≠ q) : Clash x e d p q := by
  cases e
  · obtain ⟨l,ld,rfl⟩ := a
    obtain ⟨r,rd,rfl⟩ := b
    exact ⟨l,r,ld,rd,rfl,rfl,source_pair l r (ld.trans rd.symm) ne⟩
  · obtain ⟨l,ld,rfl⟩ := a
    obtain ⟨r,rd,rfl⟩ := b
    exact ⟨l,r,ld,rd,rfl,rfl,child_pair l r (ld.trans rd.symm) ne⟩

end Cryptix.CertiAkita.Direct.Product.Physical

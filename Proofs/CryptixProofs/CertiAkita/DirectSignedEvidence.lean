import CryptixProofs.CertiAkita.DirectSignedPinned

/-!
# Isolating the computational evidence

The cost of a missing readout, wrong packed value or absent live
predecessor stays outside the computational limit. Only continued
outcomes carrying an actual bounded path or response disagreement
can enter the single-outcome computational game. Conditional pair
terms are accounted for separately.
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

variable {W : Type} [Fintype W] (T : Trial W) (front : Front) (x : Input)
    (cells : W → Array F)

def unfinished (ω : World W) :=
  letI := tape ω.1
  let w := ω.2.2.2
  let u := T.read .first ω
  let v := T.read .second ω
  (T.input w).x = x ∧ ∃ r, T.takes ω r ∧
    (¬T.held .first ω ∨ ¬T.held .second ω ∨ ¬Endpoint r u v ∨
      ∃ g : Frame front (T.input w) ω.1 r,
        ChildReport g v ∧ Explains₂ g.child u v ∧ ParentReport g u ∧ ¬InitialOK g (cells w))

def evidence (ω : World W) :=
  letI := tape ω.1
  let w := ω.2.2.2
  let u := T.read .first ω
  let v := T.read .second ω
  (T.input w).x = x ∧ ∃ r, T.takes ω r ∧ T.held .first ω ∧ T.held .second ω ∧
    Endpoint r u v ∧ ∃ g : Frame front (T.input w) ω.1 r, ChildReport g v ∧
      ((¬Explains₂ g.child u v ∧ ChildCollision g u v) ∨
        (Explains₂ g.child u v ∧ ParentReport g u ∧ InitialOK g (cells w) ∧
          ¬Explains₁ g.parent (cells w) u ∧ ParentCollision g (cells w) u))

theorem isolate (ω : World W) (hit : missing T front x cells ω)
    (ok : ¬unfinished T front x cells ω) : evidence T front x cells ω := by
  let inst : ShellTape Space := tape ω.1
  obtain ⟨fixed,r,taken,rest⟩ := hit
  have exclude := fun bad => ok ⟨fixed,r,taken,bad⟩
  have left := Classical.byContradiction fun no => exclude (.inl no)
  have right := Classical.byContradiction fun no => exclude (.inr (.inl no))
  have last := Classical.byContradiction fun no => exclude (.inr (.inr (.inl no)))
  refine ⟨fixed,r,taken,left,right,last,?_⟩
  obtain ⟨g,child,fail⟩ := ((rest.resolve_left (not_not.mpr left)).resolve_left
    (not_not.mpr right)).resolve_left (not_not.mpr last)
  refine ⟨g,child,?_⟩
  rcases fail with collision|⟨link,report,tail⟩
  · exact .inl collision
  · have valid : InitialOK g (cells ω.2.2.2) := Classical.byContradiction fun no =>
      exclude (.inr (.inr (.inr ⟨g,child,link,report,no⟩)))
    exact .inr ⟨link,report,valid,tail.resolve_left (not_not.mpr valid)⟩

theorem evidence_cost :
    mass T.prover T.queries (missing T front x cells) ≤
      mass T.prover T.queries (unfinished T front x cells) +
      mass T.prover T.queries (evidence T front x cells) := by
  unfold mass
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun ω _ => ?_
  have nn := born_nonneg T.prover T.queries ω
  split
  · next yes =>
    split
    · split <;> linarith only [nn]
    · next ready =>
      rw [ite_eq_left (isolate T front x cells ω yes ready),zero_add]
  · split_ifs <;> linarith only [nn]

def jointPairs := Readout.conflicts T .first + Readout.conflicts T .second +
  Selection.bill T x front cells .first + Selection.bill T x front cells .second

theorem residual_cost :
    residual T front x cells ≤ mass T.prover T.queries (unfinished T front x cells) +
      mass T.prover T.queries (evidence T front x cells) + jointPairs T front x cells := by
  have step (a b c d e f : ℝ) (h : a ≤ b) : a+c+d+e+f ≤ b+(c+d+e+f) := by linarith
  exact step _ _ _ _ _ _ (evidence_cost T front x cells)

end Cryptix.CertiAkita.Direct.Product.Physical

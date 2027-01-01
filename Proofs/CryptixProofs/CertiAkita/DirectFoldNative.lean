import CryptixProofs.CertiAkita.DirectFoldReadout

/-!
# Pinned PCS soundness with two observed registers

The input to the live-column decoder consists only of the two
recorded labels. The event being bounded is defined on the
original prover. It quantifies over no auxiliary registry.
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

open ExtractRegistry (Basis)
open ExtractRegistry.Observation (record layout omission miss conditionalMiss firstBranch
  conditional_miss two_tail_bound commutatorCost suffix_bound)
open Cryptix.CertiFRI.Qrom (measProb)

variable {W U V : Type} [Fintype W] [Fintype U] [Fintype V] (P : Plan W U V)
    (A : Prover Space Digest64 W) (Q : ℕ) (pin : Sequential.Public) (front : Front)
    (input : W → Packet) (later : W → Hash → TraceLine.Claim → Prop)
    (live : U → V → Array F)

def observedCost :=
  cost (recordBoth P A Q front input later) pin front (fun w => live w.1.2 w.2)

theorem native_sound {x : Input} (valid : pin.input = some x)
    (room : 2*(2*P.radius) < QuadField.p) :
    let T := recordBoth P A Q front input later
    probability A xor Q (Unexplained pin front input later) ≤
      observedCost P A Q pin front input later live + disturbance A Q T.prover Q forget := by
  intro T
  refine (ExtractRegistry.compare A Q T.prover Q forget (Unexplained pin front input later)).trans ?_
  exact add_le_add (measured_unexplained T pin front (fun w => live w.1.2 w.2) valid rfl room) le_rfl

theorem native_predicted {x : Input} (valid : pin.input = some x)
    (after : P.second.round ≤ Q) (room : 2*(2*P.radius) < QuadField.p)
    (g : Hash → U) (k : Hash → U → V) {ε₁ ε₂ : ℝ}
    (left : omission (fun G => miss A P.first G (g G)) ≤ ε₁)
    (right : omission (fun G => ∑ l,
      measProb (fun i => P.second.label ((layout W U).symm (i,l)) ≠ k G l)
        (firstBranch A P.first P.second G l)) ≤ ε₂) :
    probability A xor Q (Unexplained pin front input later) ≤
      observedCost P A Q pin front input later live + (2*Real.sqrt ε₁ + 2*Real.sqrt ε₂) := by
  have tail : omission (fun G => conditionalMiss A P.first P.second G (k G)) ≤ ε₂ := by
    simpa only [conditional_miss A P.first P.second _ P.order] using right
  exact (native_sound P A Q pin front input later live valid room).trans (add_le_add le_rfl
    (two_tail_bound A P.first P.second Q g k P.order after left tail))

theorem native_transported {x : Input} (valid : pin.input = some x)
    (after : P.second.round ≤ Q) (room : 2*(2*P.radius) < QuadField.p)
    (f : Hash → ℕ → Basis W → U) (g : Hash → ℕ → Basis (W × U) → V)
    (firstLabel : ∀ H, f H P.first.round = P.first.label)
    (secondLabel : ∀ H, g H P.second.round = P.second.label) :
    probability A xor Q (Unexplained pin front input later) ≤
      observedCost P A Q pin front input later live +
        (commutatorCost A P.first Q f + commutatorCost (record P.first A) P.second Q g) :=
  (native_sound P A Q pin front input later live valid room).trans (add_le_add le_rfl
    (suffix_bound A P.first Q P.second P.order after f g firstLabel secondLabel))

end Cryptix.CertiAkita.Direct.Product.Fold

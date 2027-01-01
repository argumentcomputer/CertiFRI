import CryptixProofs.CertiAkita.DirectSignedBudget

/-!
# The pinned direct PCS bound with both physical signed challenge tapes

The event under the original prover uses neither a registry nor
supplied opening scalars. Its byte specialization is the native
CheckEnv reader at BLAKE2b-512. The bound includes the errors from
the two-readout experiment and both conditional pair comparisons.
No bound for hiding, computational hardness, the remaining terminal
opening or the arithmetic relation is asserted here.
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

open ExtractRegistry (Basis)
open ExtractRegistry.Observation (record layout omission miss conditionalMiss firstBranch
  conditional_miss two_tail_bound commutatorCost suffix_bound)
open Cryptix.CertiFRI.Qrom (measProb)

variable {W : Type} (pin : Sequential.Public) (front : Front) (input : W → Packet)
    (later : W → Hash → TraceLine.Claim → Prop)

def failed (w : W) (H : Hash) :=
  pin.input = some (input w).x ∧
    (∃ c, Sequential.execute (reader front) (input w) H = some c ∧ later w H c) ∧
    ¬Relation pin front (input w)

theorem byte_event (w : W) :
    failed pin front input later w blake ↔ pin.input = some (input w).x ∧
      (∃ c, pin.native front (input w) = some c ∧ later w blake c) ∧
      ¬Relation pin front (input w) := by
  unfold failed
  apply and_congr_right
  intro valid
  rw [native,← Sequential.native_blake valid,Sequential.execute_blake]

theorem with_pin {x : Input} (valid : pin.input = some x) :
    failed pin front input later = failure front x input later := by
  funext w H
  apply propext
  unfold failed failure
  dsimp only
  rw [valid,Option.some.injEq,eq_comm (a:=x)]
  apply and_congr_right
  intro eq
  have stmt := statement (show pin.input = some (input w).x by rw [valid,eq])
  rw [Relation,and_iff_right stmt]
  apply and_congr_left
  rintro _
  constructor
  · rintro ⟨c,exec,act⟩
    obtain ⟨r,ran,rfl⟩ := Sequential.ran_iff.mp exec
    exact ⟨r,ran,act⟩
  · rintro ⟨r,ran,act⟩
    exact ⟨r.output,Sequential.ran_iff.mpr ⟨r,ran,rfl⟩,act⟩

variable {U V : Type} [Fintype W] [Fintype U] [Fintype V] (P : Plan W U V)
    (live : U → V → Array F) (A : Prover Space Digest64 W) (Q : ℕ)

open scoped NativeTape in
def recorded : Trial ((W × U) × V) :=
  { Readout.recordBoth P A Q front input later with verifier := reader front }

def remaining (x : Input) :=
  residual (recorded front input later P A Q) front x (fun w => live w.1.2 w.2)

theorem pinned_reduction {x : Input} (valid : pin.input = some x) (radius : P.radius ≤ 8) :
    let T := recorded front input later P A Q
    probability A xor Q (failed pin front input later) ≤
      remaining front input later P live A Q x + signedPrice Q +
        disturbance A Q T.prover Q forget := by
  intro T
  rw [with_pin pin front input later valid]
  refine (ExtractRegistry.compare A Q T.prover Q forget (failure front x input later)).trans ?_
  exact add_le_add (measured T front x (fun w => live w.1.2 w.2) rfl radius) le_rfl

theorem pinned_curve {x : Input} (valid : pin.input = some x) (radius : P.radius ≤ 8) :
    let T := recorded front input later P A Q
    probability A xor Q (failed pin front input later) ≤
      remaining front input later P live A Q x + allowance Q +
        disturbance A Q T.prover Q forget :=
  (pinned_reduction pin front input later P live A Q valid radius).trans
    (add_le_add (add_le_add le_rfl (signed_le Q)) le_rfl)

theorem predicted {x : Input} (valid : pin.input = some x)
    (after : P.second.round ≤ Q) (radius : P.radius ≤ 8)
    (g : Hash → U) (k : Hash → U → V) {ε₁ ε₂ : ℝ}
    (firstMiss : omission (fun G => miss A P.first G (g G)) ≤ ε₁)
    (secondMiss : omission (fun G => ∑ l,
      measProb (fun i => P.second.label ((layout W U).symm (i,l)) ≠ k G l)
        (firstBranch A P.first P.second G l)) ≤ ε₂) :
    probability A xor Q (failed pin front input later) ≤
      remaining front input later P live A Q x + allowance Q +
        (2*Real.sqrt ε₁ + 2*Real.sqrt ε₂) := by
  have second : omission (fun G => conditionalMiss A P.first P.second G (k G)) ≤ ε₂ := by
    simpa only [conditional_miss A P.first P.second _ P.order] using secondMiss
  exact (pinned_curve pin front input later P live A Q valid radius).trans (add_le_add le_rfl
    (two_tail_bound A P.first P.second Q g k P.order after firstMiss second))

theorem transported {x : Input} (valid : pin.input = some x)
    (after : P.second.round ≤ Q) (radius : P.radius ≤ 8)
    (f : Hash → ℕ → Basis W → U) (g : Hash → ℕ → Basis (W × U) → V)
    (firstLabel : ∀ H, f H P.first.round = P.first.label)
    (secondLabel : ∀ H, g H P.second.round = P.second.label) :
    probability A xor Q (failed pin front input later) ≤
      remaining front input later P live A Q x + allowance Q +
        (commutatorCost A P.first Q f + commutatorCost (record P.first A) P.second Q g) :=
  (pinned_curve pin front input later P live A Q valid radius).trans (add_le_add le_rfl
    (suffix_bound A P.first Q P.second P.order after f g firstLabel secondLabel))

end Cryptix.CertiAkita.Direct.Product.Physical

import CryptixProofs.CertiAkita.DirectProductObserved
import CryptixProofs.CertiAkita.DirectExtractDisturbanceBranches

/-!
# Native two-readout recovery including both product arguments

This transformation copies two labels by explicit unitaries. The
joint oracle is unchanged and there is no postselection. Both
recovered digit arrays come from these labels. The local check
still requires weak bounded openings, the first successor value
and the final packed trace claim. No numerical disturbance or
computational hardness bound is asserted.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Product.Readout

open QuadField (E F L)
open DigitCheck (Edge Shape Ready Ticket Register)
open Cryptix.CertiAkita.Direct.Sequential (Packet Surround Record Book Ran)
open ExtractRegistry (World Trial Samples Matches Conflict born mass marginal born_nonneg)
open TraceLine (Hash)
open Qrom (Prover probability xor)
open LinkDigest (Space blake)
open Cryptix.CertiBlake2b (Digest64)
open scoped Classical

open ExtractRegistry (Basis disturbance)
open ExtractRegistry.Observation (Plan record forget layout omission miss conditionalMiss
  firstBranch conditional_miss two_tail_bound commutatorCost suffix_bound)
open Cryptix.CertiFRI.Qrom (measProb)

variable {W U V : Type} [Fintype W] [Fintype U] [Fintype V] (P : Plan W U V)
    (A : Prover Space Digest64 W) (Q : ℕ) (pin : Sequential.Public) (front : Front)
    (input : W → Packet) (later : W → Hash → TraceLine.Claim → Prop)

section
variable {κ : Type} [ShellTape κ]

def recordBoth : Trial ((W × U) × V) where
  verifier := pipeline front
  input w := input (forget w)
  later w := later (forget w)
  decode e i :=
    let w := i.2.2
    match e with
    | .first => P.left w.1.2
    | .second => P.right w.1.2 w.2
  wide := P.wide
  setup := P.setup
  pinned := P.pinned
  radius := P.radius
  prover := record P.second (record P.first A)
  queries := Q

def continued (w : W) (H : Hash) :=
  pin.input = some (input w).x ∧
  ∃ c, Sequential.execute (pipeline front) (input w) H = some c ∧ later w H c

end

open scoped NativeTape in
omit [Fintype W] in
theorem concrete_event (w : W) :
    continued pin front input later w blake ↔
      pin.input = some (input w).x ∧ ∃ c, pin.native front (input w) = some c ∧ later w blake c := by
  apply and_congr_right
  intro ok
  simp only [native_iff ok,Sequential.ran_iff]

variable {κ : Type} [ShellTape κ]

theorem native_recovery {x : Input} (valid : pin.input = some x)
    (room : 2*(2*P.radius) < QuadField.p) :
    let T := recordBoth P A Q front input later
    probability A xor Q (continued pin front input later) ≤
      mass T.prover Q (recovered T front x) + penalty T front x +
      disturbance A Q T.prover Q forget := by
  intro T
  have eq : continued pin front input later = fun w H => (input w).x = x ∧
      ∃ c, Sequential.execute (pipeline front) (input w) H = some c ∧ later w H c := by
    funext w H
    simp only [continued,valid,Option.some.injEq,eq_comm (a:=x)]
  rw [eq]
  exact transfer T front x rfl room A Q forget input later (fun _ => rfl) (fun _ => rfl)

theorem predicted {x : Input} (valid : pin.input = some x)
    (after : P.second.round ≤ Q) (room : 2*(2*P.radius) < QuadField.p)
    (g : Hash → U) (k : Hash → U → V) {ε₁ ε₂ : ℝ}
    (firstTail : omission (fun G => miss A P.first G (g G)) ≤ ε₁)
    (secondTail : omission (fun G => ∑ l,
      measProb (fun i => P.second.label ((layout W U).symm (i,l)) ≠ k G l)
        (firstBranch A P.first P.second G l)) ≤ ε₂) :
    let T := recordBoth P A Q front input later
    probability A xor Q (continued pin front input later) ≤
      mass T.prover Q (recovered T front x) + penalty T front x +
      (2*Real.sqrt ε₁ + 2*Real.sqrt ε₂) := by
  have second : omission (fun G => conditionalMiss A P.first P.second G (k G)) ≤ ε₂ := by
    simpa only [conditional_miss A P.first P.second _ P.order] using secondTail
  exact (native_recovery P A Q pin front input later valid room).trans (add_le_add le_rfl
    (two_tail_bound A P.first P.second Q g k P.order after firstTail second))

theorem transported {x : Input} (valid : pin.input = some x)
    (after : P.second.round ≤ Q) (room : 2*(2*P.radius) < QuadField.p)
    (f : Hash → ℕ → Basis W → U) (g : Hash → ℕ → Basis (W × U) → V)
    (start : ∀ H, f H P.first.round = P.first.label)
    (start' : ∀ H, g H P.second.round = P.second.label) :
    let T := recordBoth P A Q front input later
    probability A xor Q (continued pin front input later) ≤
      mass T.prover Q (recovered T front x) + penalty T front x +
      (commutatorCost A P.first Q f + commutatorCost (record P.first A) P.second Q g) := by
  exact (native_recovery P A Q pin front input later valid room).trans (add_le_add le_rfl
    (suffix_bound A P.first Q P.second P.order after f g start start'))

end Cryptix.CertiAkita.Direct.Product.Readout

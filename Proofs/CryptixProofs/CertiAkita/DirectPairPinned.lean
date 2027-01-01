import CryptixProofs.CertiAkita.DirectPairSpread

/-!
# Pinned verifier, explicit output scores and no key cutoff

These bounds hold on the original adaptive prover. The operations
of all five comparisons are specified. The metered version needs
concrete realizations and resource-indexed game bounds. The final
readout specialization shows zero disturbance, without claiming
that arbitrary terminal labels can recover the hidden arrays.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Product.Physical.Pair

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
open Meter (Cost Circuit)

open Cryptix.CertiFRI.Oracle (OracleComp)
open DigitCheck (Program andThen? run_next bound_next)

open ExtractMeter (Strategy keyWidth)
open Meter (Word bits Format)
open Refresh (Threshold)
open OracleReplay (trace trace_length_le)

open ExtractRegistry.Observation (record commutatorCost suffix_bound terminal_cost)

variable {W U V : Type} [Fintype W] [Fintype U] [Fintype V]
    (pin : Sequential.Public) {front : Front} {input : W → Packet}
    {later : W → Hash → TraceLine.Claim → Prop} {P : Plan W U V}
    (live : U → V → Array F) {A : Prover Space Digest64 W} {Q : ℕ}
    {C : Strategy ((W × U) × V)} {x : Input}

theorem pinned_scored (ok : pin.input = some x)
    (same : Aligned front input later P A Q C x) :
    let T := recorded front input later P A Q
    let inspect := work input P live
    probability A xor Q (failed pin front input later) ≤
      mass T.prover Q (unfinished T front x (recover live)) +
      single C P.setup front inspect +
      charge T front x (recover live) (award C front x P.setup inspect) +
      allowance Q + disturbance A Q T.prover Q forget := by
  intro T inspect
  refine (pinned_curve pin front input later P live A Q ok same.radius).trans ?_
  exact add_le_add (add_le_add ((same.run live).processed front) le_rfl) le_rfl

def ledger (T : Trial ((W × U) × V)) (front : Front) (x : Input)
    (C : Strategy ((W × U) × V)) (p : Programs ((W × U) × V)) (one two : Cost → ℝ) :=
  mass T.prover T.queries (unfinished T front x (recover live)) +
    one (p.one.cost C) +
    charge T front x (recover live) (fun j => two (p.pairBill C j))

theorem pinned_resources (ok : pin.input = some x)
    (same : Aligned front input later P A Q C x)
    (p : Programs ((W × U) × V)) (implemented : p.Implements front x P.setup (work input P live))
    (one two : Cost → ℝ) (a : SingleLimit P.setup one) (b : PairLimit P.setup two) :
    let T := recorded front input later P A Q
    probability A xor Q (failed pin front input later) ≤
      ledger live T front x C p one two + allowance Q + disturbance A Q T.prover Q forget := by
  intro T
  refine (pinned_curve pin front input later P live A Q ok same.radius).trans ?_
  exact add_le_add (add_le_add ((same.run live).metered front p implemented one two a b)
    le_rfl) le_rfl

theorem pinned_transport (ok : pin.input = some x)
    (same : Aligned front input later P A Q C x)
    (p : Programs ((W × U) × V)) (implemented : p.Implements front x P.setup (work input P live))
    (one two : Cost → ℝ) (a : SingleLimit P.setup one) (b : PairLimit P.setup two)
    (after : P.second.round ≤ Q) (f : Hash → ℕ → Basis W → U)
    (g : Hash → ℕ → Basis (W × U) → V)
    (fst : ∀ H, f H P.first.round = P.first.label)
    (snd : ∀ H, g H P.second.round = P.second.label) :
    let T := recorded front input later P A Q
    probability A xor Q (failed pin front input later) ≤
      ledger live T front x C p one two + allowance Q +
        (commutatorCost A P.first Q f + commutatorCost (record P.first A) P.second Q g) :=
  (pinned_resources pin live ok same p implemented one two a b).trans
    (add_le_add le_rfl (suffix_bound A P.first Q P.second P.order after f g fst snd))

theorem pinned_terminal (ok : pin.input = some x)
    (same : Aligned front input later P A Q C x)
    (p : Programs ((W × U) × V)) (implemented : p.Implements front x P.setup (work input P live))
    (one two : Cost → ℝ) (a : SingleLimit P.setup one) (b : PairLimit P.setup two)
    (fst : P.first.round = Q) (snd : P.second.round = Q) :
    let T := recorded front input later P A Q
    probability A xor Q (failed pin front input later) ≤
      ledger live T front x C p one two + allowance Q := by
  have h := pinned_transport pin live ok same p implemented one two a b snd.le
    (fun _ _ => P.first.label) (fun _ _ => P.second.label) (fun _ => rfl) (fun _ => rfl)
  have firstCost := terminal_cost A P.first (fun _ _ => P.first.label)
  have lastCost := terminal_cost (record P.first A) P.second (fun _ _ => P.second.label)
  rw [fst] at firstCost
  rw [snd] at lastCost
  simpa only [firstCost,lastCost,add_zero] using h

end Cryptix.CertiAkita.Direct.Product.Physical.Pair

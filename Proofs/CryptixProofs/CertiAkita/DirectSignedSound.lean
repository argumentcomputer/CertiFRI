import CryptixProofs.CertiAkita.DirectSignedFour

/-!
# Pinned signed-fold reduction with fresh pair preparations

The arithmetic request, the live commitment and the original
multilinear value are all part of the failure event at the public
input. All four conditional key charges are replaced by fresh
preparations and explicit small-key mass. The available quantitative
term covers the range, product, line and signed-lane draws only.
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

open Refresh (Threshold four)
open ExtractMeter (Strategy Reader Compatible Limit bill loss)
open Meter (Format Script Realization Cost)

variable {W U V : Type} [Fintype W] [Fintype U] [Fintype V]
    (pin : Sequential.Public) (front : Front) (input : W → Packet)
    (later : W → Hash → TraceLine.Claim → Prop) (P : Plan W U V)
    (live : U → V → Array F) (A : Prover Space Digest64 W) (Q : ℕ) (threshold : Threshold)

theorem pinned_fresh {x : Input} (valid : pin.input = some x) (radius : P.radius ≤ 8) :
    let T := recorded front input later P A Q
    let cells := fun w : (W × U) × V => live w.1.2 w.2
    probability A xor Q (failed pin front input later) ≤
      mass T.prover Q (unfinished T front x cells) + mass T.prover Q (evidence T front x cells) +
      four T front x cells threshold + allowance Q + disturbance A Q T.prover Q forget := by
  intro T cells
  refine (pinned_curve pin front input later P live A Q valid radius).trans
    (add_le_add (add_le_add ?_ le_rfl) le_rfl)
  exact (residual_cost T front x cells).trans
    (add_le_add le_rfl (Refresh.paths T front x cells threshold))

theorem pinned_charged {Z : Type} {x : Input} {fmt : Format Space Digest64 ((W × U) × V) Z}
    {pack : ((W × U) × V) → ByteArray} {process : Script Space Digest64 Z} {N : ℕ}
    (valid : pin.input = some x) (radius : P.radius ≤ 8)
    (R : Reader ((W × U) × V)) (C : Strategy ((W × U) × V))
    (matchProver : C.prover = (recorded front input later P A Q).prover)
    (matchCalls : C.calls = Q) (M : Realization fmt pack process N)
    (format : Compatible R fmt) (score : Z → Prop) (adv : Cost → ℝ)
    (convert : ∀ ω, evidence (recorded front input later P A Q) front x
      (fun w => live w.1.2 w.2) ω → score ((process (pack ω.2.2.2)).run ω.1))
    (limit : Limit fmt score adv) :
    let T := recorded front input later P A Q
    let cells := fun w : (W × U) × V => live w.1.2 w.2
    probability A xor Q (failed pin front input later) ≤
      mass T.prover Q (unfinished T front x cells) +
      loss C * adv (bill R C M.plan N) +
      four T front x cells threshold + allowance Q + disturbance A Q T.prover Q forget := by
  intro T cells
  refine (pinned_fresh pin front input later P live A Q threshold valid radius).trans
    (add_le_add (add_le_add (add_le_add (add_le_add le_rfl ?_) le_rfl) le_rfl) le_rfl)
  exact costed T front x cells R C matchProver matchCalls M format score adv convert limit

end Cryptix.CertiAkita.Direct.Product.Physical

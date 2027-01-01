import CryptixProofs.CertiAkita.DirectPairPayments

/-!
# Fresh comparison costs on the recorded direct verifier

The two measured labels and the original packet supply every input
to the comparison. In particular the second measurement has no
separate oracle access in its decoder. The initial width assumption
selects the same public setup for all four comparisons.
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

open ExtractMeter (Strategy)
open Refresh (Threshold)

variable {W U V : Type} [Fintype W] [Fintype U] [Fintype V]
    (pin : Sequential.Public) (front : Front) (input : W → Packet)
    (later : W → Hash → TraceLine.Claim → Prop) (P : Plan W U V)
    (live : U → V → Array F) (A : Prover Space Digest64 W) (Q : ℕ)
    (t : Threshold) (C : Strategy ((W × U) × V))

def work (w : (W × U) × V) : Observation :=
  ⟨input w.1.1,live w.1.2 w.2,P.left w.1.2,P.right w.1.2 w.2⟩

def recover (w : (W × U) × V) := live w.1.2 w.2

structure Aligned (x : Input) : Prop where
  width : P.wide = (shape .first x.profile).wide
  radius : P.radius ≤ 8
  state : C.prover = (recorded front input later P A Q).prover
  queries : C.calls = Q

variable {front input later P A Q C} {x : Input}

theorem Aligned.run (same : Aligned front input later P A Q C x) :
    Run (recorded front input later P A Q) x (recover (W:=W) live) C (work input P live) :=
  ⟨same.width,same.radius,same.state,same.queries,fun _ => rfl⟩

theorem Aligned.setup (same : Aligned front input later P A Q C x) :
    QuadSetup.derive? x.profile.capacity = some P.setup :=
  setup_ok (recorded front input later P A Q) x same.width

theorem Aligned.pairs (same : Aligned front input later P A Q C x) :
    let T := recorded front input later P A Q
    Refresh.four T front x (recover live) t ≤
      rareKeys T front x (recover live) t +
      paid t (experiment C front x P.setup (work input P live)) :=
  (same.run live).upper front t

theorem pinned_runs (valid : pin.input = some x)
    (same : Aligned front input later P A Q C x) :
    let T := recorded front input later P A Q
    probability A xor Q (failed pin front input later) ≤
      mass T.prover Q (unfinished T front x (recover live)) +
      mass T.prover Q (evidence T front x (recover live)) +
      (rareKeys T front x (recover live) t +
        paid t (experiment C front x P.setup (work input P live))) +
      allowance Q + disturbance A Q T.prover Q forget :=
  (pinned_fresh pin front input later P live A Q t valid same.radius).trans
    (add_le_add (add_le_add (add_le_add le_rfl (same.pairs live t)) le_rfl) le_rfl)

end Cryptix.CertiAkita.Direct.Product.Physical.Pair

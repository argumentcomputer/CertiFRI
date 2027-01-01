import CryptixProofs.CertiAkita.DirectPairGames

/-!
# Pinned physical PCS bound with separate computational games

The five resource budgets refer to executable witness checks
over the same fixed setup. The factor for a fresh comparison is
determined by actual conditional disagreements on the recorded
prover, with zero weight at every uncontested key.

The theorem still requires a measured strategy, the computation
proofs for its five classical programs, game limits at the indicated
budgets and bounds for the opening, overlap and disturbance terms.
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

open Games (KernelLimit DigestLimit)

variable {W : Type} [Fintype W]

def rates (p : Programs W) (C : Strategy W) (kernel digest : Cost → ℝ) (j : Job) :=
  let cap := p.pairBill C j
  match j with
  | .digit _ => kernel cap
  | .signed _ => kernel cap + digest cap

theorem job_limit {front : Front} {x : Input} {s : Array F} {data : W → Observation}
    (pin : QuadSetup.Receipt x.profile.capacity s) (C : Strategy W)
    (p : Programs W) (ok : p.Implements front x s data)
    (kernel digest : Cost → ℝ) (rows : KernelLimit s kernel) (hashes : DigestLimit digest)
    (j : Job) : award C front x s data j ≤ rates p C kernel digest j := by
  cases j with
  | digit e =>
    have cpu := ok.pair (.digit e)
    exact (Games.digit C pin e _ cpu).trans (rows.pair _ _ _ _ (cpu.bounded C))
  | signed e =>
    have cpu := ok.pair (.signed e)
    have run := cpu.bounded C
    exact (Games.signed C e _ cpu).trans
      (add_le_add (rows.pair _ _ _ _ run) (hashes e _ _ _ run))

variable {U V : Type} [Fintype U] [Fintype V]
    (pin : Sequential.Public) {front : Front} {input : W → Packet}
    {later : W → Hash → TraceLine.Claim → Prop} {P : Plan W U V}
    (live : U → V → Array F) {A : Prover Space Digest64 W} {Q : ℕ}
    {C : Strategy ((W × U) × V)} {x : Input}

theorem pinned_sound (ok : pin.input = some x)
    (same : Aligned front input later P A Q C x)
    (p : Programs ((W × U) × V)) (verified : p.Implements front x P.setup (work input P live))
    (kernel digest : Cost → ℝ) (rows : KernelLimit P.setup kernel) (hashes : DigestLimit digest) :
    let T := recorded front input later P A Q
    probability A xor Q (failed pin front input later) ≤
      mass T.prover Q (unfinished T front x (recover live)) +
      kernel (p.one.cost C) +
      charge T front x (recover live) (rates p C kernel digest) +
      allowance Q + disturbance A Q T.prover Q forget := by
  intro T
  have receipt := QuadSetup.derive_receipt same.setup
  have singleCost := (Games.one C receipt p.one verified.single).trans
    (rows.single C p.one _ (verified.single.bounded C))
  have pairs := charge_mono T front x (recover live)
    (job_limit receipt C p verified kernel digest rows hashes)
  exact (pinned_scored pin live ok same).trans
    (add_le_add (add_le_add (add_le_add (add_le_add le_rfl singleCost) pairs) le_rfl) le_rfl)

theorem pinned_cutoff (ok : pin.input = some x)
    (same : Aligned front input later P A Q C x)
    (p : Programs ((W × U) × V)) (verified : p.Implements front x P.setup (work input P live))
    (kernel digest : Cost → ℝ) (rows : KernelLimit P.setup kernel) (hashes : DigestLimit digest)
    (t : Threshold) :
    let T := recorded front input later P A Q
    probability A xor Q (failed pin front input later) ≤
      mass T.prover Q (unfinished T front x (recover live)) +
      kernel (p.one.cost C) +
      (rareKeys T front x (recover live) t + paid t (rates p C kernel digest)) +
      allowance Q + disturbance A Q T.prover Q forget := by
  have receipt := QuadSetup.derive_receipt same.setup
  have singleCost := (Games.one C receipt p.one verified.single).trans
    (rows.single C p.one _ (verified.single.bounded C))
  have pairs := paid_mono t (job_limit receipt C p verified kernel digest rows hashes)
  exact (pinned_outputs pin live t ok same).trans
    (add_le_add (add_le_add (add_le_add (add_le_add le_rfl singleCost)
      (add_le_add le_rfl pairs)) le_rfl) le_rfl)

end Cryptix.CertiAkita.Direct.Product.Physical.Pair

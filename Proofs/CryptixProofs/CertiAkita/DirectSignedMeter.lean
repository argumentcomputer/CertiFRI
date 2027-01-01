import CryptixProofs.CertiAkita.DirectSignedEvidence

/-!
# Metered single-outcome disagreement for the signed PCS reduction

The circuit must realize the actual recorded strategy, including
both label copies. Its postprocessor must turn each single-outcome
collision into the scored computation. The paired worlds have
their own explicit charge. No efficient pair sampler is assumed.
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

open ExtractMeter (Strategy Reader Compatible Limit bill loss)
open Meter (Format Script Realization Cost)

variable {W Z : Type} [Fintype W] (T : Trial W) (front : Front) (x : Input)
    (cells : W → Array F)

theorem costed {fmt : Format Space Digest64 W Z} {pack : W → ByteArray}
    {process : Script Space Digest64 Z} {N : ℕ}
    (R : Reader W) (C : Strategy W) (matchProver : C.prover = T.prover)
    (matchCalls : C.calls = T.queries)
    (M : Realization fmt pack process N) (format : Compatible R fmt)
    (score : Z → Prop) (adv : Cost → ℝ)
    (convert : ∀ ω, evidence T front x cells ω → score ((process (pack ω.2.2.2)).run ω.1))
    (limit : Limit fmt score adv) :
    mass T.prover T.queries (evidence T front x cells) ≤
      loss C * adv (bill R C M.plan N) := by
  let goal := fun w H => score ((process (pack w)).run H)
  have live : mass T.prover T.queries (evidence T front x cells) ≤
      probability T.prover xor T.queries goal := by
    rw [marginal]
    refine Finset.sum_le_sum fun ω _ => ?_
    split
    · next h => rw [ite_eq_left (show goal _ _ from convert ω h)]
    · split <;> first | exact born_nonneg .. | exact le_rfl
  refine live.trans ?_
  rw [← matchProver,← matchCalls]
  refine (ExtractMeter.reduce R C goal).trans
    (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  refine le_trans ?_ (limit R C M.plan _ (ExtractMeter.within R C M format))
  exact ExtractMeter.success_mono R C fun w H h => (M.success_iff score w H).mpr h

theorem metered_residual {fmt : Format Space Digest64 W Z} {pack : W → ByteArray}
    {process : Script Space Digest64 Z} {N : ℕ}
    (R : Reader W) (C : Strategy W) (matchProver : C.prover = T.prover)
    (matchCalls : C.calls = T.queries)
    (M : Realization fmt pack process N) (format : Compatible R fmt)
    (score : Z → Prop) (adv : Cost → ℝ)
    (convert : ∀ ω, evidence T front x cells ω → score ((process (pack ω.2.2.2)).run ω.1))
    (limit : Limit fmt score adv) :
    residual T front x cells ≤ mass T.prover T.queries (unfinished T front x cells) +
      loss C * adv (bill R C M.plan N) + jointPairs T front x cells :=
  (residual_cost T front x cells).trans
    (add_le_add (add_le_add le_rfl (costed T front x cells R C matchProver matchCalls M
      format score adv convert limit)) le_rfl)

variable {U V : Type} [Fintype U] [Fintype V] (pin : Sequential.Public)
    (input : W → Packet) (later : W → Hash → TraceLine.Claim → Prop)
    (P : Plan W U V) (live : U → V → Array F) (A : Prover Space Digest64 W) (Q : ℕ)

theorem pinned_metered {fmt : Format Space Digest64 ((W × U) × V) Z}
    {pack : ((W × U) × V) → ByteArray} {process : Script Space Digest64 Z} {N : ℕ}
    (valid : pin.input = some x) (radius : P.radius ≤ 8)
    (R : Reader ((W × U) × V)) (C : Strategy ((W × U) × V))
    (matchProver : C.prover = (recorded front input later P A Q).prover)
    (matchCalls : C.calls = Q) (M : Realization fmt pack process N)
    (format : Compatible R fmt) (score : Z → Prop) (adv : Cost → ℝ)
    (convert : ∀ ω, evidence (recorded front input later P A Q) front x
      (fun w => live w.1.2 w.2) ω → score ((process (pack ω.2.2.2)).run ω.1))
    (limit : Limit fmt score adv) :
    let trial := recorded front input later P A Q
    let unpack := fun w : (W × U) × V => live w.1.2 w.2
    probability A xor Q (failed pin front input later) ≤
      mass trial.prover Q (unfinished trial front x unpack) +
      loss C * adv (bill R C M.plan N) + jointPairs trial front x unpack +
      allowance Q + disturbance A Q trial.prover Q forget := by
  intro trial unpack
  refine (pinned_curve pin front input later P live A Q valid radius).trans
    (add_le_add (add_le_add ?_ le_rfl) le_rfl)
  exact metered_residual trial front x unpack R C matchProver matchCalls M format score adv
    convert limit

end Cryptix.CertiAkita.Direct.Product.Physical

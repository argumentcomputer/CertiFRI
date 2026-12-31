import CryptixProofs.CertiAkita.PairedPublicRelation
import CryptixProofs.CertiAkita.MeterMatrixFormat

/-!
# Circuit costs of the authorized APQ2 reduction

The information term concerns all finite quantum strategies. Charging
the other event to a bounded computational experiment requires a verified
realization of the recorded script and the corresponding computational
assumption for the fixed public setup and the stated resources.
-/

noncomputable section
namespace Cryptix.CertiAkita.OuterAir.Paired.Public

open Cryptix.CertiBlake2b (Digest64)
open FirstFold (Setup)
open Pinned.MatrixWitness (Witness Success)
open Meter (Circuit Cost Word Realization)
open scoped Classical
open Meter.Matrix (publicPorts Limit)

variable {n : ℕ} {s : Setup} {context : Digest64 → OuterGkr.Context}
  {table : Resolver} (permit : Statement → Bool) {frame : Word n → ByteArray}
  (M : Realization (publicPorts n) frame (extract s context table) 100)
  (A : Circuit Domain Digest64 (Word n))

theorem measured :
    A.probability Qrom.xor (M.plan.success (Success s)) =
      A.probability Qrom.xor (found s context table frame) :=
  M.probability_eq A Qrom.xor (Success s)

theorem metered (assigned : Assigned permit s table) :
    A.probability Qrom.xor (unsound permit s context frame) ≤
      A.probability Qrom.xor (M.plan.success (Success s)) + 21/256 * Pinned.target A.calls := by
  rw [measured]
  exact relation_bound permit s context table frame A.prover A.calls assigned

theorem with_limit (assigned : Assigned permit s table) {cap : Cost} {ε : ℝ}
    (fits : (M.cost A).Fits cap) (paid : Limit (publicPorts n) s cap ε) :
    A.probability Qrom.xor (unsound permit s context frame) ≤
      ε + 21/256 * Pinned.target A.calls :=
  (metered permit M A assigned).trans (add_le_add
    (paid A M.plan (Meter.Matrix.within M A fits)) le_rfl)

theorem at_64 (assigned : Assigned permit s table) {cap : Cost}
    (fits : (M.cost A).Fits cap) (range : A.calls + 101 ≤ 2^64)
    (paid : Limit (publicPorts n) s cap (235/256 * Pinned.target A.calls)) :
    A.probability Qrom.xor (unsound permit s context frame) ≤ Pinned.target A.calls ∧
      Pinned.target A.calls ≤ 1/2^128 :=
  ⟨(with_limit permit M A assigned fits paid).trans (le_of_eq (by ring)),
    Pinned.target_le _ range⟩

/-- A release statement for this public relation has two distinct
quantifiers. The first charges the explicit success event at every
oracle budget. The second uses a supplied, correct bit program within
the exact resource cap. Both specify the original verifier event. -/
def Security (s : Setup) (context : Digest64 → OuterGkr.Context) (table : Resolver) : Prop :=
  (∀ (W : Type) [Fintype W] (input : W → ByteArray)
    (adv : Qrom.Prover Domain Digest64 W) (Q : ℕ),
    Qrom.probability adv Qrom.xor Q (unsound permit s context input) ≤
      Qrom.probability adv Qrom.xor Q (found s context table input) +
        21/256 * Pinned.target Q) ∧
  (∀ (m : ℕ) (input : Word m → ByteArray)
    (implementation : Realization (publicPorts m) input (extract s context table) 100)
    (adv : Circuit Domain Digest64 (Word m)) (cap : Cost),
    (implementation.cost adv).Fits cap → adv.calls + 101 ≤ 2^64 →
    Limit (publicPorts m) s cap (235/256 * Pinned.target adv.calls) →
    adv.probability Qrom.xor (unsound permit s context input) ≤ Pinned.target adv.calls ∧
      Pinned.target adv.calls ≤ 1/2^128)

theorem security (assigned : Assigned permit s table) : Security permit s context table := by
  constructor
  · intro W _ input adv Q
    exact relation_bound permit s context table input adv Q assigned
  · intro m input implementation adv cap fits range paid
    exact at_64 permit implementation adv assigned fits range paid

end Cryptix.CertiAkita.OuterAir.Paired.Public

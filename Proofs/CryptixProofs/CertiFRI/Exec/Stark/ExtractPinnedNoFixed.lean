import CryptixProofs.CertiFRI.Exec.Stark.ExtractPinnedField
import CryptixProofs.CertiFRI.Exec.Stark.SoundnessPinnedSq

/-!
# Straight-line extraction for a key without fixed traces

`Exec/Stark/ExtractPinnedField.lean` covers keys generated from fixed traces inside the
experiment. A key without fixed traces has no commitment to open and nothing to generate: it is a
constant of the experiment `batchExperimentPinnedSponge` of the pinned batch verifier, and the
fixed conjunct of `FieldWitness` is vacuous for it. This file states knowledge soundness for such
a key, with lookup balance in the field, at the bound of
`soundness_verifyBatchPinnedPrunedSpongeJ_sq`.

## Results

* `AllCandValidFieldNF`, `GoodValidFieldNF`: every candidate family under the log, at the
  challenges of an oracle that agrees with it and accepts, is a field witness with unique pinned
  stage-1 tuples; and the log has no joint hit.
* `knowledge_pinnedFieldNF_all_sq`: the probability that the verifier accepts a batch within the
  bounds while the log is not `GoodValidFieldNF` is at most the bound of
  `soundness_verifyBatchPinnedPrunedSpongeJ_sq`, for a system without preprocessed indices.
-/

namespace Cryptix.CertiFRI.Exec.Stark

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Oracle
  Cryptix.CertiFRI.Merkle Cryptix.CertiFRI.Oracle.MerkleRO Cryptix.CertiFRI.PcsRbr OracleComp Polynomial

variable {F EF D K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Field K] [DecidableEq K] [Inhabited D] [DecidableEq D] [DecidableEq F] [DecidableEq EF]
  {fslots slots width : ℕ}

section Defs

variable (s₀ : D) (M : StarkModel F EF K) (sys : System F D) (T : FixedTrace F) (θ : ℝ)
  (B : BatchBounds) (multiArity : Bool)

/-- **Every candidate family under the log `l` is a field witness, for a key fixed in advance**:
for every oracle `f` that agrees with `l` and accepts the pinned batch `a`, at the challenges of
`f`, the proof has one shard proof per header with the header's stage-1 commitment, every pair
has a candidate under the committed rows of `l`, and every family of candidates is a
`FieldWitness` whose stage-1 tuples are the only members of their stage-1 balls taking the pinned
values at `z₀`. -/
def AllCandValidFieldNF (l : Log (STAnsSponge F EF D K fslots slots width))
    (a : PAttemptPruned F EF D) : Prop :=
  ∀ f : ∀ x, STAnsSponge F EF D K fslots slots width x,
    (∀ x y, l.dlookup x = some y → f x = y) →
    batchPinnedPrunedSpongeAccepts s₀ M sys multiArity f a = true →
    a.batch.preamble.headers.size = a.batch.proofs.size ∧
    (∀ (i : ℕ) (hdr : ShardHeader F D) (proof : Proof F EF D (PrunedPaths D) (PrunedPaths D)),
      a.batch.preamble.headers[i]? = some hdr → a.batch.proofs[i]? = some proof →
        hdr.stage1Commit = proof.stage1Commit) ∧
    (∀ q ∈ shardPairs a.batch.preamble, ∃ v,
      PinnedCand M sys (M.baseRows (spongeCommittedRow l)) θ a.batch.proofs a.pinned
        (pinnedChalsOf s₀ M sys f a).1 (pinnedChalsOf s₀ M sys f a).2.1
        (pinnedChalsOf s₀ M sys f a).2.2 q v) ∧
    ∀ w : ℕ → (p : ℕ × ℕ) → Fin (w12 (sys.circuits.getD p.1 default)) → K[X],
      (∀ q ∈ shardPairs a.batch.preamble,
        PinnedCand M sys (M.baseRows (spongeCommittedRow l)) θ a.batch.proofs a.pinned
          (pinnedChalsOf s₀ M sys f a).1 (pinnedChalsOf s₀ M sys f a).2.1
          (pinnedChalsOf s₀ M sys f a).2.2 q (w q.1 q.2.2)) →
      FieldWitness M sys T B a.batch.preamble w ∧
        StageOneUnique M sys θ (M.baseRows (spongeCommittedRow l)) a.batch.preamble
          (M.ext.toModel (pinnedChalsOf s₀ M sys f a).1) (batchPinVals M a.pinned) w

/-- **A good log with every candidate family a field witness, for a key fixed in advance.** -/
def GoodValidFieldNF (l : Log (STAnsSponge F EF D K fslots slots width))
    (a : PAttemptPruned F EF D) : Prop :=
  ¬ HasBad (JointHit s₀ (spongeStepDigests (F := F) (EF := EF))
    (pinnedSpongeMaxSteps B.toBounds (TwoAdicOps.twoAdicity (F := F)))) l ∧
    AllCandValidFieldNF s₀ M sys T θ B multiArity l a

end Defs

section Main

variable (s₀ : D) (M : StarkModel F EF K) (sys : System F D) (T : FixedTrace F) (θ : ℝ)
  (B : BatchBounds)

/-- **Every candidate family is a field witness, for a key without fixed traces.** Under the
hypotheses of `soundness_verifyBatchPinnedPrunedSpongeJ_sq`, for a system without preprocessed
indices (`hnf`), the probability that the pinned batch verifier accepts a batch within the bounds
while the final log is not `GoodValidFieldNF` is at most the bound of
`soundness_verifyBatchPinnedPrunedSpongeJ_sq`. The fixed traces `T` enter only the vacuous fixed
conjunct of `FieldWitness`. -/
theorem knowledge_pinnedFieldNF_all_sq [Fintype K] [Fintype D] [Nonempty D]
    (multiArity : Bool)
    (hnf : ∀ ci, sys.preprocessedIndices.getD ci none = none)
    (hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain) (h2 : (2 : K) ≠ 0)
    (hmainW : ∀ c ∈ sys.circuits.toList, 0 < c.mainWidth)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk) {N : ℕ}
    (hN : BoundsLE sys B.toBounds N)
    (hcast : ∀ a b : ℕ, a ≤ N → b ≤ N → (a : K) = (b : K) → a = b)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2) {L : ℕ}
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1) {εpcs εmax : ℝ} (hεpcs : 0 ≤ εpcs)
    (hfslots : defaultTensorChallengeCap ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (hcommit : sys.fri.commitPowBits ≤ width)
    (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : TwoAdicOps.twoAdicity (F := F) ≤ width)
    (hpcs : PinnedPcsRbr multiArity M sys θ εpcs)
    (hε : ∀ i, roundErrP M sys B.toBounds L εpcs i ≤ εmax) (h0 : 0 ≤ εmax) {A : Type}
    {adv : OracleComp (STAnsSponge F EF D K fslots slots width) A} {Q Qs : ℕ}
    (hadv : adv.QueryBound Q) (hadvS : adv.QueryBoundOn IsSqueezeQ Qs)
    (attempt : A → PAttemptPruned F EF D) :
    prob (fun out l =>
        (∃ f : ∀ x, STAnsSponge F EF D K fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            batchPinnedPrunedSpongeAccepts s₀ M sys multiArity f (attempt out.1) = true) ∧
          BatchCoveredPinned sys B.toBounds (attempt out.1) ∧
          ¬ GoodValidFieldNF s₀ M sys T θ B multiArity l (attempt out.1))
      (batchExperimentPinnedSponge s₀ M sys B.toBounds multiArity adv attempt) [] ≤
      (Qs + B.shards * shardQueriesPinnedSponge sys B.toBounds (TwoAdicOps.twoAdicity (F := F)) :
          ℕ) * εmax +
        3 * ((Q + B.shards * shardQueriesPinnedSponge sys B.toBounds
          (TwoAdicOps.twoAdicity (F := F)) : ℕ) : ℝ) ^ 2 / (2 * Fintype.card D) := by
  have hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ :=
    hgap.trans_le (pow_le_of_le_one hθ0.le hθ1 two_ne_zero)
  have hstep := pinPcsStep hεpcs hfslots hslots hwidth hcommit hquery hpcs
  refine (prob_mono_of_outcome ?_).trans
    (prob_not_goodLogSponge_le_sq (s₀ := s₀)
      (doomedL := sdoomedPinnedL M sys (batchVariant sys B.toBounds N) θ B.toBounds
        (pinPcs multiArity M sys θ))
      (r := pinnedSpongeMaxSteps B.toBounds (TwoAdicOps.twoAdicity (F := F))) h0
      (fun msgs _ hlen hd m =>
        (fractionLE_sdoomedPinnedL hεpcs hθ0 hθ1 hgap hL hfslots hstep hlen m hd).mono_right
          (hε msgs.length))
      (queryBound_batchExperimentPinnedSponge s₀ M sys B.toBounds multiArity hadv attempt)
      (queryBoundOn_batchExperimentPinnedSponge s₀ M sys B.toBounds IsSqueezeQ multiArity hadvS
        attempt))
  intro out l hout hE hgood
  obtain ⟨a, l₀, -, hout⟩ := outcome_bind.mp hout
  obtain ⟨b, l₁, hcomp, hpure⟩ := outcome_bind.mp hout
  obtain ⟨rfl, rfl⟩ := hpure
  obtain ⟨-, hcov, hnot⟩ := hE
  set pa := attempt a with hpa
  refine hnot ⟨hgood.2, fun f hf hacc => ?_⟩
  have hfacts := pinnedBatchFacts_of_good s₀ M sys θ B.toBounds multiArity
    hpcs.hcap hfixed hheightOk hN hcast hmainW hθρ hθ1 hgood hf pa hcomp hacc hcov
  refine ⟨hfacts.size, fun i hdr proof hh hp => (hfacts.shards i hdr proof hh hp).2.2.1,
    exists_pinnedCand hfacts.size hfacts.shards, fun w hwc => ⟨?_,
      stageOneUnique_of_pinnedCand hfacts.doomed.1 hwc⟩⟩
  have hbal := balanced_of_pinnedCand (sys := sys) h2 hplain hfacts w hwc
  have hpre : PreOk sys B.toBounds pa.batch.preamble := preOk_of_accepts hacc hcov
  refine ⟨fun q hq i => ?_, fun q _ hfix => ?_,
    ⟨_, _, _, _, fun q hq => (hwc q hq).2.1⟩,
    senderBound_of_not_circCFail (sys := sys) hpre ⟨hcov.rows.rows, hcov.rows.lookupRows⟩
      (fun q hq => (hwc q hq).2.1), hbal⟩
  · exact natDegree_le_iff_degree_le.mpr
      (Order.le_of_lt_succ (by exact_mod_cast (hwc q hq).1.1 i))
  · rw [hnf] at hfix
    exact absurd hfix (by simp)

end Main

end Cryptix.CertiFRI.Exec.Stark

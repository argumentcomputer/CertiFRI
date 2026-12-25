import CryptixProofs.CertiFRI.Exec.Stark.HidingUnpruneBatch
import CryptixProofs.CertiFRI.Exec.Stark.SoundnessTensorJohnsonLogupZk

/-!
# Ideal-model soundness of the hiding batch verifier, without the unpruning hypothesis

The soundness theorems of the hiding batch verifier take the unpruning of accepted hiding checks
(`UnpruneZk`) as a hypothesis; it holds for every oracle (`unpruneZk`). This file states them
without it.

## Main results

* `soundness_verifyBatchTensorMultiArityPrunedSpongeJZk_closed`: constraints, any number of
  circuits, active circuits and shards.
* `soundness_verifyBatchTensorMultiArityPrunedSpongeJ1Zk_closed`: constraints and LogUp balance,
  one shard, any number of circuits and active circuits.
-/

namespace Cryptix.CertiFRI.Exec.Stark

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.PcsRbr
  OracleComp

variable {F EF D K S : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Field K] [DecidableEq K] [Inhabited D] [DecidableEq D] [DecidableEq F] [DecidableEq EF]
  {fslots slots width : ℕ}
  (s₀ : D) (M : StarkModel F EF K) (sys : System F D) (prm : HidingParams) {sw : ℕ} (ι : S → Vector K sw)
  (hcap : 0 < sys.fri.maxLogArity) (θ : ℝ) (B : Bounds)

/-- **Ideal-model constraint soundness of the hiding batch verifier**, for any number of
circuits, active circuits and shards, beyond the unique-decoding radius (`2 ^ (-lb) < θ ^ 2`),
under any bound `εpcs` on the round errors of the joint opening protocol at the hiding shapes:
an adversary making `Q` oracle queries produces, with probability at most
`N * εmax + 3 N ^ 2 / (2 |D|)` (`N = Q + B.shards * shardQueriesPrunedSponge sys B twoAdicity`),
a covered hiding batch that the verifier accepts and in which the active circuits of some shard
have no member of their joint Johnson ball satisfying their constraints (`CFailJMZk`). -/
theorem soundness_verifyBatchTensorMultiArityPrunedSpongeJZk_closed [Fintype K] [Fintype D]
    [Nonempty D] (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk) {N : ℕ}
    (hN : BoundsLE sys B N) (hcast : ∀ a b : ℕ, a ≤ N → b ≤ N → (a : K) = (b : K) → a = b)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2) {L : ℕ}
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1) {εpcs εmax : ℝ} (hεpcs : 0 ≤ εpcs)
    (hfslots : defaultTensorChallengeCap ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (hcommit : sys.fri.commitPowBits ≤ width)
    (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : TwoAdicOps.twoAdicity (F := F) ≤ width)
    (hpcs : ∀ (v : ShardView F EF D K) (hs : SupportedZk M sys prm v),
      RbrSound ((hs.paramsMulti hcap).rounds + 2)
        (grindDoomed (powBitsMulti sys.fri (scheduleOfShape sys.fri (v.shapeZk M sys prm)))
          (PcsRbr.doomedTensorMultiJoint (hs.paramsMulti hcap).ldt (hs.paramsMulti hcap).shift
            (starkTensorCoordMultiZk M sys prm hs hcap) θ (hs.paramsMulti hcap).queries))
        fun _ => εpcs)
    (hε : ∀ i, roundErrJMZk M sys L εpcs i ≤ εmax) (h0 : 0 ≤ εmax)
    {A : Type} {adv : OracleComp (STAnsSponge F EF D K fslots slots width) A} {Q : ℕ}
    (hadv : adv.QueryBound Q) (attempt : A → BAttemptPrunedZk F EF D S) :
    prob (fun out l => ∃ f : ∀ x, STAnsSponge F EF D K fslots slots width x,
        (∀ x y, l.dlookup x = some y → f x = y) ∧
          batchTensorMultiArityPrunedSpongeAcceptsZk s₀ M sys prm ι f (attempt out.1) = true ∧
          BatchCoveredZk B (attempt out.1) ∧
          BatchViolatesTensorPrunedSpongeJZk s₀ M sys prm θ sw l f (attempt out.1))
      (batchExperimentTensorMultiStarkPrunedSpongeZk s₀ M sys prm ι hcap B adv attempt) [] ≤
      (Q + B.shards * shardQueriesPrunedSponge sys B (TwoAdicOps.twoAdicity (F := F)) : ℕ) *
          εmax +
        3 * ((Q + B.shards * shardQueriesPrunedSponge sys B
          (TwoAdicOps.twoAdicity (F := F)) : ℕ) : ℝ) ^ 2 / (2 * Fintype.card D) :=
  soundness_verifyBatchTensorMultiArityPrunedSpongeJZk s₀ M sys prm ι hcap θ B hfixed hheightOk
    hN hcast hθ0 hθ1 hgap hL hεpcs hfslots hslots hcommit hquery hwidth hpcs hε h0
    (unpruneZk s₀ M sys prm ι hcap) hadv attempt

/-- **One-shard (`B.shards = 1`) ideal-model soundness of the hiding batch verifier with LogUp
balance**, any number of circuits and active circuits:
`soundness_verifyBatchTensorMultiArityPrunedSpongeJ1Zk`
without the unpruning hypothesis. -/
theorem soundness_verifyBatchTensorMultiArityPrunedSpongeJ1Zk_closed [Fintype K] [Fintype D]
    [Nonempty D] (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (h2 : (2 : K) ≠ 0)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    (htwo : sys.maxLogDegree + 1 + sys.fri.logBlowup ≤ TwoAdicOps.twoAdicity (F := F))
    (hshards1 : B.shards = 1) {N : ℕ} (hN : BoundsLE sys B N)
    (hcast : ∀ a b : ℕ, a ≤ N → b ≤ N → (a : K) = (b : K) → a = b)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2) {L : ℕ}
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1) {εpcs εmax : ℝ} (hεpcs : 0 ≤ εpcs)
    (hfslots : defaultTensorChallengeCap ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (hcommit : sys.fri.commitPowBits ≤ width)
    (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : TwoAdicOps.twoAdicity (F := F) ≤ width)
    (hpcs : ∀ (v : ShardView F EF D K) (hs : SupportedZk M sys prm v),
      RbrSound ((hs.paramsMulti hcap).rounds + 2)
        (grindDoomed (powBitsMulti sys.fri (scheduleOfShape sys.fri (v.shapeZk M sys prm)))
          (PcsRbr.doomedTensorMultiJoint (hs.paramsMulti hcap).ldt (hs.paramsMulti hcap).shift
            (starkTensorCoordMultiZk M sys prm hs hcap) θ (hs.paramsMulti hcap).queries))
        fun _ => εpcs)
    (hε : ∀ i, roundErrJ1Zk M sys B L (zetaBoundZkMasked sys) εpcs i ≤ εmax) (h0 : 0 ≤ εmax)
    {A : Type} {adv : OracleComp (STAnsSponge F EF D K fslots slots width) A} {Q : ℕ}
    (hadv : adv.QueryBound Q) (attempt : A → BAttemptPrunedZk F EF D S) :
    prob (fun out l => ∃ f : ∀ x, STAnsSponge F EF D K fslots slots width x,
        (∀ x y, l.dlookup x = some y → f x = y) ∧
          batchTensorMultiArityPrunedSpongeAcceptsZk s₀ M sys prm ι f (attempt out.1) = true ∧
          BatchCoveredZk B (attempt out.1) ∧
          BatchViolatesOrUnbalancedTensorPrunedSpongeJ1Zk s₀ M sys prm θ sw l f (attempt out.1))
      (batchExperimentTensorMultiStarkPrunedSpongeZk s₀ M sys prm ι hcap B adv attempt) [] ≤
      (Q + B.shards * shardQueriesPrunedSponge sys B (TwoAdicOps.twoAdicity (F := F)) : ℕ) *
          εmax +
        3 * ((Q + B.shards * shardQueriesPrunedSponge sys B
          (TwoAdicOps.twoAdicity (F := F)) : ℕ) : ℝ) ^ 2 / (2 * Fintype.card D) :=
  soundness_verifyBatchTensorMultiArityPrunedSpongeJ1Zk s₀ M sys prm ι hcap θ B hplain h2 hfixed
    hheightOk htwo hshards1 hN hcast hθ0 hθ1 hgap hL hεpcs hfslots hslots hcommit hquery hwidth
    hpcs hε h0 (unpruneZk s₀ M sys prm ι hcap) hadv attempt

end Cryptix.CertiFRI.Exec.Stark

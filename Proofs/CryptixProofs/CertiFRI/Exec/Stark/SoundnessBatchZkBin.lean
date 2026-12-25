import CryptixProofs.CertiFRI.Exec.Stark.VerifierZkBin
import CryptixProofs.CertiFRI.Exec.Stark.SoundnessBatchZkClosed

/-!
# Ideal-model soundness of the binary hiding batch verifier

The binary hiding batch verifier `Stark.verifyBatchTensorZk` folds by two in every round. At
`maxLogArity = 1` it is the multi-arity hiding batch verifier `Stark.verifyBatchTensorMultiArityZk`
(`batchTensorPrunedSpongeAcceptsZk_eq_multiArity`), whose canonical schedule is then the binary
one, `List.replicate (numRounds params shape) 1` (`scheduleOfShape_binary`). So the oracle queries
of verifying a binary hiding batch are those of `shardCompTensorMultiPrunedSpongeZk` on that
schedule, and the multi-arity chain (the salted runs and their unpruning, `HidingRun*.lean`,
`HidingUnprune*.lean`; the state functions `sdoomedTensorMultiJMZk` and
`sdoomedTensorMultiJ1Zk`; the soundness theorems of `SoundnessBatchZkClosed.lean`) is the binary
chain, with the opening protocol of the binary schedule as its opening protocol.

The reduction needs `fieldOfNat 1 = 1` in the base field: after the final polynomial the
multi-arity verifier absorbs `Val::from_usize(log_arity)` for every round, the binary one the
field's `1`.

## Main definitions

* `batchExperimentTensorStarkPrunedSpongeZkBin`: the soundness experiment of the binary hiding
  batch verifier on a sponge oracle.

## Main results

* `soundness_verifyBatchTensorPrunedSpongeJZkBin_closed`: constraints, any number of circuits,
  active circuits and shards.
* `soundness_verifyBatchTensorPrunedSpongeJ1ZkBin_closed`: constraints and LogUp balance, one
  shard.
-/

namespace Cryptix.CertiFRI.Exec.Stark

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.PcsRbr
  OracleComp

/-- A system whose folding rounds are binary folds at least once per round. -/
theorem hcap_of_maxLogArity_eq_one {F D : Type} {sys : System F D}
    (hbin : sys.fri.maxLogArity = 1) : 0 < sys.fri.maxLogArity := by
  omega

variable {F EF D K S : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Field K] [DecidableEq K] [Inhabited D] [DecidableEq D] [DecidableEq F] [DecidableEq EF]
  {fslots slots width : ℕ}
  (s₀ : D) (M : StarkModel F EF K) (sys : System F D) (prm : HidingParams) {sw : ℕ} (ι : S → Vector K sw)
  (θ : ℝ) (B : Bounds)

/-- **The soundness experiment of the binary hiding batch verifier on a sponge oracle**: the
adversary, then the oracle queries of verifying its batch. At `maxLogArity = 1` these are the
queries of the multi-arity verifier on the binary schedule. -/
noncomputable def batchExperimentTensorStarkPrunedSpongeZkBin
    (hbin : sys.fri.maxLogArity = 1) {A : Type}
    (adv : OracleComp (STAnsSponge F EF D K fslots slots width) A)
    (attempt : A → BAttemptPrunedZk F EF D S) :
    OracleComp (STAnsSponge F EF D K fslots slots width) (A × Bool) :=
  batchExperimentTensorMultiStarkPrunedSpongeZk s₀ M sys prm ι (hcap_of_maxLogArity_eq_one hbin)
    B adv attempt

omit [DecidableEq F] [DecidableEq EF] in
/-- The binary experiment makes at most `Q + B.shards * shardQueriesPrunedSponge` queries. -/
theorem queryBound_batchExperimentTensorStarkPrunedSpongeZkBin (hbin : sys.fri.maxLogArity = 1)
    {A : Type} {adv : OracleComp (STAnsSponge F EF D K fslots slots width) A} {Q : ℕ}
    (hadv : adv.QueryBound Q) (attempt : A → BAttemptPrunedZk F EF D S) :
    (batchExperimentTensorStarkPrunedSpongeZkBin s₀ M sys prm ι B hbin adv attempt).QueryBound
      (Q + B.shards * shardQueriesPrunedSponge sys B (TwoAdicOps.twoAdicity (F := F))) :=
  queryBound_batchExperimentTensorMultiStarkPrunedSpongeZk s₀ M sys prm ι
    (hcap_of_maxLogArity_eq_one hbin) B hadv attempt

/-- **Ideal-model constraint soundness of the binary hiding batch verifier**, for any number of
circuits, active circuits and shards, beyond the unique-decoding radius (`2 ^ (-lb) < θ ^ 2`),
under any bound `εpcs` on the round errors of the joint opening protocol of the binary schedule at
the hiding shapes: for a system with `maxLogArity = 1` over a base field with
`fieldOfNat 1 = 1`, an adversary making `Q` oracle queries produces, with probability at most
`N * εmax + 3 N ^ 2 / (2 |D|)` (`N = Q + B.shards * shardQueriesPrunedSponge sys B twoAdicity`),
a covered hiding batch that the binary verifier accepts and in which the active circuits of some
shard have no member of their joint Johnson ball satisfying their constraints. -/
theorem soundness_verifyBatchTensorPrunedSpongeJZkBin_closed [Fintype K] [Fintype D]
    [Nonempty D] (hbin : sys.fri.maxLogArity = 1) (hone : (fieldOfNat 1 : F) = 1)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk) {N : ℕ}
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
      RbrSound ((hs.paramsMulti (hcap_of_maxLogArity_eq_one hbin)).rounds + 2)
        (grindDoomed (powBitsMulti sys.fri (scheduleOfShape sys.fri (v.shapeZk M sys prm)))
          (PcsRbr.doomedTensorMultiJoint (hs.paramsMulti (hcap_of_maxLogArity_eq_one hbin)).ldt
            (hs.paramsMulti (hcap_of_maxLogArity_eq_one hbin)).shift
            (starkTensorCoordMultiZk M sys prm hs (hcap_of_maxLogArity_eq_one hbin)) θ
            (hs.paramsMulti (hcap_of_maxLogArity_eq_one hbin)).queries))
        fun _ => εpcs)
    (hε : ∀ i, roundErrJMZk M sys L εpcs i ≤ εmax) (h0 : 0 ≤ εmax)
    {A : Type} {adv : OracleComp (STAnsSponge F EF D K fslots slots width) A} {Q : ℕ}
    (hadv : adv.QueryBound Q) (attempt : A → BAttemptPrunedZk F EF D S) :
    prob (fun out l => ∃ f : ∀ x, STAnsSponge F EF D K fslots slots width x,
        (∀ x y, l.dlookup x = some y → f x = y) ∧
          batchTensorPrunedSpongeAcceptsZk s₀ M sys prm ι f (attempt out.1) = true ∧
          BatchCoveredZk B (attempt out.1) ∧
          BatchViolatesTensorPrunedSpongeJZk s₀ M sys prm θ sw l f (attempt out.1))
      (batchExperimentTensorStarkPrunedSpongeZkBin s₀ M sys prm ι B hbin adv attempt) [] ≤
      (Q + B.shards * shardQueriesPrunedSponge sys B (TwoAdicOps.twoAdicity (F := F)) : ℕ) *
          εmax +
        3 * ((Q + B.shards * shardQueriesPrunedSponge sys B
          (TwoAdicOps.twoAdicity (F := F)) : ℕ) : ℝ) ^ 2 / (2 * Fintype.card D) := by
  simp only [batchTensorPrunedSpongeAcceptsZk_eq_multiArity s₀ M sys prm ι hbin hone]
  exact soundness_verifyBatchTensorMultiArityPrunedSpongeJZk_closed s₀ M sys prm ι
    (hcap_of_maxLogArity_eq_one hbin) θ B hfixed hheightOk hN hcast hθ0 hθ1 hgap hL hεpcs
    hfslots hslots hcommit hquery hwidth hpcs hε h0 hadv attempt

/-- **One-shard (`B.shards = 1`) ideal-model soundness of the binary hiding batch verifier with
LogUp balance**, any number of circuits and active circuits: as
`soundness_verifyBatchTensorMultiArityPrunedSpongeJ1Zk_closed`, for the binary verifier of a
system with `maxLogArity = 1` over a base field with `fieldOfNat 1 = 1`. -/
theorem soundness_verifyBatchTensorPrunedSpongeJ1ZkBin_closed [Fintype K] [Fintype D]
    [Nonempty D] (hbin : sys.fri.maxLogArity = 1) (hone : (fieldOfNat 1 : F) = 1)
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (h2 : (2 : K) ≠ 0)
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
      RbrSound ((hs.paramsMulti (hcap_of_maxLogArity_eq_one hbin)).rounds + 2)
        (grindDoomed (powBitsMulti sys.fri (scheduleOfShape sys.fri (v.shapeZk M sys prm)))
          (PcsRbr.doomedTensorMultiJoint (hs.paramsMulti (hcap_of_maxLogArity_eq_one hbin)).ldt
            (hs.paramsMulti (hcap_of_maxLogArity_eq_one hbin)).shift
            (starkTensorCoordMultiZk M sys prm hs (hcap_of_maxLogArity_eq_one hbin)) θ
            (hs.paramsMulti (hcap_of_maxLogArity_eq_one hbin)).queries))
        fun _ => εpcs)
    (hε : ∀ i, roundErrJ1Zk M sys B L (zetaBoundZkMasked sys) εpcs i ≤ εmax) (h0 : 0 ≤ εmax)
    {A : Type} {adv : OracleComp (STAnsSponge F EF D K fslots slots width) A} {Q : ℕ}
    (hadv : adv.QueryBound Q) (attempt : A → BAttemptPrunedZk F EF D S) :
    prob (fun out l => ∃ f : ∀ x, STAnsSponge F EF D K fslots slots width x,
        (∀ x y, l.dlookup x = some y → f x = y) ∧
          batchTensorPrunedSpongeAcceptsZk s₀ M sys prm ι f (attempt out.1) = true ∧
          BatchCoveredZk B (attempt out.1) ∧
          BatchViolatesOrUnbalancedTensorPrunedSpongeJ1Zk s₀ M sys prm θ sw l f (attempt out.1))
      (batchExperimentTensorStarkPrunedSpongeZkBin s₀ M sys prm ι B hbin adv attempt) [] ≤
      (Q + B.shards * shardQueriesPrunedSponge sys B (TwoAdicOps.twoAdicity (F := F)) : ℕ) *
          εmax +
        3 * ((Q + B.shards * shardQueriesPrunedSponge sys B
          (TwoAdicOps.twoAdicity (F := F)) : ℕ) : ℝ) ^ 2 / (2 * Fintype.card D) := by
  simp only [batchTensorPrunedSpongeAcceptsZk_eq_multiArity s₀ M sys prm ι hbin hone]
  exact soundness_verifyBatchTensorMultiArityPrunedSpongeJ1Zk_closed s₀ M sys prm ι
    (hcap_of_maxLogArity_eq_one hbin) θ B hplain h2 hfixed hheightOk htwo hshards1 hN hcast
    hθ0 hθ1 hgap hL hεpcs hfslots hslots hcommit hquery hwidth hpcs hε h0 hadv attempt

end Cryptix.CertiFRI.Exec.Stark

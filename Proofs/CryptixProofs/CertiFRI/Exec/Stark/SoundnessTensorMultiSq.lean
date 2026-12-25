import CryptixProofs.CertiFRI.Exec.Stark.OneShardFamilyMulti

/-!
# Soundness of the variable-arity tensor batch verifier, charging the squeeze queries only

The counterpart of `Exec/Stark/SoundnessTensorSq.lean` for `Stark.verifyBatchTensorMultiArity`:
only a squeeze query of the incremental sponge can flip the state function of the verifier, so
the bad-log bound `prob_not_goodLogSponge_le_sq` charges the round error `εmax` to the squeeze
queries only, while the collision term keeps the count of all queries.

## Main results

* `queryBoundOn_batchExperimentTensorMultiStarkPrunedSponge`: the experiment of the
  variable-arity tensor batch verifier adds at most `B.shards * shardQueriesPrunedSponge` queries
  of any kind to those of the adversary.
* `soundness_verifyBatchTensorMultiArityPrunedSpongeJ_sq`:
  `soundness_verifyBatchTensorMultiArityPrunedSpongeJ` with the bound
  `(Qs + B.shards * shardQueriesPrunedSponge) * εmax + 3 * N' ^ 2 / (2 * |D|)`, for an adversary
  with at most `Q` queries of which at most `Qs` are squeeze queries,
  `N' = Q + B.shards * shardQueriesPrunedSponge`, for any number of shards.
-/

namespace Cryptix.CertiFRI.Exec.Stark

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Oracle
  Cryptix.CertiFRI.Oracle.MerkleRO Cryptix.CertiFRI.PcsRbr OracleComp

variable {F EF D K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Field K] [DecidableEq K] [Inhabited D] [DecidableEq D] [DecidableEq F] [DecidableEq EF]
  {fslots slots width : ℕ}

variable (s₀ : D) (M : StarkModel F EF K) (sys : System F D) (hcap : 0 < sys.fri.maxLogArity)
  (θ : ℝ) (B : Bounds)

omit [DecidableEq F] [DecidableEq EF] in
/-- **The queries of a kind in the experiment of the variable-arity tensor batch verifier**:
those of the adversary, and at most `B.shards * shardQueriesPrunedSponge` for the verifier. -/
theorem queryBoundOn_batchExperimentTensorMultiStarkPrunedSponge
    (P : SpongeQuery (SpongeStarkMsg F EF D) D (HashQuery K D) → Prop)
    {A : Type} {adv : OracleComp (STAnsSponge F EF D K fslots slots width) A} {Qs : ℕ}
    (hadv : adv.QueryBoundOn P Qs) (attempt : A → BAttemptPruned F EF D) :
    (batchExperimentTensorMultiStarkPrunedSponge s₀ M sys hcap B adv attempt).QueryBoundOn P
      (Qs + B.shards * shardQueriesPrunedSponge sys B (TwoAdicOps.twoAdicity (F := F))) :=
  hadv.bind fun _ =>
    ((queryBound_shardsCompTensorMultiPrunedSponge_sq s₀ M B sys hcap _ _ 0).mono
      (Nat.mul_le_mul_right _ (List.length_take_le _ _))).queryBoundOn.bind
      fun _ => queryBoundOn_pure _ 0

/-- **`soundness_verifyBatchTensorMultiArityPrunedSpongeJ`, charging the squeeze queries.** For an
adversary with at most `Q` queries, at most `Qs` of them squeeze queries, the probability that the
variable-arity tensor batch verifier accepts a batch within the bounds with a shard whose active
circuit fails some constraint for every tuple of its Johnson ball is at most
`(Qs + B.shards * shardQueriesPrunedSponge) * εmax + 3 * N' ^ 2 / (2 * |D|)`,
`N' = Q + B.shards * shardQueriesPrunedSponge`. -/
theorem soundness_verifyBatchTensorMultiArityPrunedSpongeJ_sq [Fintype K] [Fintype D] [Nonempty D]
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk) {N : ℕ} (hN : BoundsLE sys B N)
    (hcast : ∀ a b : ℕ, a ≤ N → b ≤ N → (a : K) = (b : K) → a = b)
    (hlb : 1 ≤ sys.fri.logBlowup) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2) {L : ℕ}
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1) {εpcs εmax : ℝ}
    (hεpcs : 0 ≤ εpcs)
    (hfslots : fslotsBound sys M.extData.d ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (hcommit : sys.fri.commitPowBits ≤ width)
    (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : TwoAdicOps.twoAdicity (F := F) ≤ width)
    (hpcs : ∀ (v : ShardView F EF D K) (hs : SupportedJ M sys v),
      RbrSound ((hs.sup.paramsMulti hcap).rounds + 2)
        (grindDoomed (powBitsMulti sys.fri (scheduleOfShape sys.fri (v.shape M sys)))
          (PcsRbr.doomedTensorMulti (hs.sup.paramsMulti hcap).ldt (hs.sup.paramsMulti hcap).shift
            (starkTensorCoordMulti M sys hs.sup hcap) θ (hs.sup.paramsMulti hcap).queries))
        fun _ => εpcs)
    (hε : ∀ i, roundErrJ M sys L εpcs i ≤ εmax) (h0 : 0 ≤ εmax) {A : Type}
    {adv : OracleComp (STAnsSponge F EF D K fslots slots width) A} {Q Qs : ℕ}
    (hadv : adv.QueryBound Q) (hadvS : adv.QueryBoundOn IsSqueezeQ Qs)
    (attempt : A → BAttemptPruned F EF D) :
    prob (fun out l => ∃ f : ∀ x, STAnsSponge F EF D K fslots slots width x,
        (∀ x y, l.dlookup x = some y → f x = y) ∧
          batchTensorMultiArityPrunedSpongeAccepts s₀ M sys f (attempt out.1) = true ∧
          BatchCoveredPruned B (attempt out.1) ∧
          BatchViolatesTensorPrunedSpongeJ s₀ M sys θ l f (attempt out.1))
      (batchExperimentTensorMultiStarkPrunedSponge s₀ M sys hcap B adv attempt) [] ≤
      (Qs + B.shards * shardQueriesPrunedSponge sys B (TwoAdicOps.twoAdicity (F := F)) : ℕ) *
          εmax +
        3 * ((Q + B.shards * shardQueriesPrunedSponge sys B (TwoAdicOps.twoAdicity (F := F)) :
          ℕ) : ℝ) ^ 2 / (2 * Fintype.card D) := by
  have hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ :=
    hgap.trans_le (pow_le_of_le_one hθ0.le hθ1 two_ne_zero)
  refine (prob_mono_of_outcome ?_).trans
    (prob_not_goodLogSponge_le_sq (s₀ := s₀)
      (doomedL := sdoomedTensorMultiJL M sys hcap (batchVariant sys B N) θ B)
      (r := starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F))) h0
      (fun msgs _ hlen hd m =>
        (fractionLE_sdoomedTensorMultiJL hεpcs hθ0 hθ1 hgap hL hfslots hslots hcommit hquery
          hwidth hpcs hlen m hd).mono_right (hε msgs.length))
      (queryBound_batchExperimentTensorMultiStarkPrunedSponge s₀ M sys hcap B hadv attempt)
      (queryBoundOn_batchExperimentTensorMultiStarkPrunedSponge s₀ M sys hcap B IsSqueezeQ hadvS
        attempt))
  rintro out l hout ⟨f, hf, hacc, hcov, i, hdr, proof, hhdr, hproof, hfail⟩ hgood
  obtain ⟨a, l₀, -, hout⟩ := outcome_bind.mp hout
  obtain ⟨b, l₁, hcomp, hpure⟩ := outcome_bind.mp hout
  obtain ⟨rfl, rfl⟩ := hpure
  exact (verifyBatchTensorMultiArityPrunedSpongeJ_good s₀ M sys hcap θ B hfixed hheightOk hN hcast
    hlb hθρ hθ1 (fun _ _ h => h) sdoomedTensorMultiJL_nil hgood hf (attempt a)
    hcomp hacc hcov hhdr hproof).1 hfail

end Cryptix.CertiFRI.Exec.Stark

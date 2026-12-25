import CryptixProofs.CertiFRI.Exec.Stark.SoundnessTensorSponge
import CryptixProofs.CertiFRI.Exec.Stark.SoundnessPinnedSq

/-!
# Soundness of the tensor batch verifier, charging the squeeze queries only

Only a squeeze query of the incremental sponge can flip the state function of the verifier
(`not_spongeInterpFlips_of_not_isSqueezeQ`, `Exec/Stark/SoundnessPinnedSq.lean`), so the bad-log
bound `prob_not_goodLogSponge_le_sq` charges the round error `εmax` to the squeeze queries only,
while the collision term keeps the count of all queries. This file applies it to the unpinned
tensor batch verifier in the Johnson regime.

## Main results

* `queryBoundOn_batchExperimentTensorStarkPrunedSponge`: the experiment of the tensor batch
  verifier adds at most `B.shards * shardQueriesPrunedSponge` queries of any kind to those of the
  adversary.
* `soundness_verifyBatchTensorPrunedSpongeJ_sq`: `soundness_verifyBatchTensorPrunedSpongeJ` with
  the bound `(Qs + B.shards * shardQueriesPrunedSponge) * εmax + 3 * N' ^ 2 / (2 * |D|)`, for an
  adversary with at most `Q` queries of which at most `Qs` are squeeze queries,
  `N' = Q + B.shards * shardQueriesPrunedSponge`.
-/

namespace Cryptix.CertiFRI.Exec.Stark

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Oracle
  Cryptix.CertiFRI.Oracle.MerkleRO Cryptix.CertiFRI.PcsRbr OracleComp

variable {F EF D K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Field K] [DecidableEq K] [Inhabited D] [DecidableEq D] [DecidableEq F] [DecidableEq EF]
  {fslots slots width : ℕ}

/-! ## The experiment -/

section Comp

variable (s₀ : D) (M : StarkModel F EF K) (sys : System F D) (B : Bounds)

omit [DecidableEq F] [DecidableEq EF] in
theorem queryBound_shardsCompTensorPrunedSponge_sq (m0 : RawMsg F EF D)
    (proofs : List (Proof F EF D (PrunedPaths D) (PrunedPaths D))) (i : ℕ) :
    (shardsCompTensorPrunedSponge (fslots := fslots) (slots := slots) (width := width)
      s₀ M sys B m0 proofs i).QueryBound
      (proofs.length * shardQueriesPrunedSponge sys B (TwoAdicOps.twoAdicity (F := F))) := by
  induction proofs generalizing i with
  | nil => exact queryBound_pure _ _
  | cons pproof rest ih =>
    have h : (shardsCompTensorPrunedSponge (fslots := fslots) (slots := slots) (width := width)
        s₀ M sys B m0 (pproof :: rest) i).QueryBound
        (shardQueriesPrunedSponge sys B (TwoAdicOps.twoAdicity (F := F)) +
          (rest.length * shardQueriesPrunedSponge sys B (TwoAdicOps.twoAdicity (F := F)) + 0)) :=
      (queryBound_shardCompTensorPrunedSponge s₀ M sys B pproof m0 _).bind fun _ =>
        (ih (i + 1)).bind fun _ => queryBound_pure _ _
    exact h.mono (by rw [List.length_cons, Nat.succ_mul]; omega)

omit [DecidableEq F] [DecidableEq EF] in
/-- **The queries of a kind in the experiment of the tensor batch verifier**: those of the
adversary, and at most `B.shards * shardQueriesPrunedSponge` for the verifier. -/
theorem queryBoundOn_batchExperimentTensorStarkPrunedSponge
    (P : SpongeQuery (SpongeStarkMsg F EF D) D (HashQuery K D) → Prop)
    {A : Type} {adv : OracleComp (STAnsSponge F EF D K fslots slots width) A} {Qs : ℕ}
    (hadv : adv.QueryBoundOn P Qs) (attempt : A → BAttemptPruned F EF D) :
    (batchExperimentTensorStarkPrunedSponge s₀ M sys B adv attempt).QueryBoundOn P
      (Qs + B.shards * shardQueriesPrunedSponge sys B (TwoAdicOps.twoAdicity (F := F))) :=
  hadv.bind fun _ =>
    ((queryBound_shardsCompTensorPrunedSponge_sq s₀ M sys B _ _ 0).mono
      (Nat.mul_le_mul_right _ (List.length_take_le _ _))).queryBoundOn.bind
      fun _ => queryBoundOn_pure _ 0

end Comp

/-! ## The batch -/

section Batch

variable (s₀ : D) (M : StarkModel F EF K) (sys : System F D) (θ : ℝ) (B : Bounds)

/-- **`soundness_verifyBatchTensorPrunedSpongeJ`, charging the squeeze queries.** For an
adversary with at most `Q` queries, at most `Qs` of them squeeze queries, the probability that
the tensor batch verifier accepts a batch within the bounds with a shard whose active circuit
fails some constraint for every tuple of its Johnson ball is at most
`(Qs + B.shards * shardQueriesPrunedSponge) * εmax + 3 * N' ^ 2 / (2 * |D|)`,
`N' = Q + B.shards * shardQueriesPrunedSponge`. -/
theorem soundness_verifyBatchTensorPrunedSpongeJ_sq [Fintype K] [Fintype D] [Nonempty D]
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
      RbrSound (hs.sup.params.rounds + 2)
        (grindDoomed (powBits sys.fri (v.shape M sys))
          (PcsRbr.doomedTensor hs.sup.params.ldt hs.sup.params.shift
            (starkTensorCoord M sys hs.sup) θ hs.sup.params.queries))
        fun _ => εpcs)
    (hε : ∀ i, roundErrJ M sys L εpcs i ≤ εmax) (h0 : 0 ≤ εmax) {A : Type}
    {adv : OracleComp (STAnsSponge F EF D K fslots slots width) A} {Q Qs : ℕ}
    (hadv : adv.QueryBound Q) (hadvS : adv.QueryBoundOn IsSqueezeQ Qs)
    (attempt : A → BAttemptPruned F EF D) :
    prob (fun out l => ∃ f : ∀ x, STAnsSponge F EF D K fslots slots width x,
        (∀ x y, l.dlookup x = some y → f x = y) ∧
          batchTensorPrunedSpongeAccepts s₀ M sys f (attempt out.1) = true ∧
          BatchCoveredPruned B (attempt out.1) ∧
          BatchViolatesTensorPrunedSpongeJ s₀ M sys θ l f (attempt out.1))
      (batchExperimentTensorStarkPrunedSponge s₀ M sys B adv attempt) [] ≤
      (Qs + B.shards * shardQueriesPrunedSponge sys B (TwoAdicOps.twoAdicity (F := F)) : ℕ) *
          εmax +
        3 * ((Q + B.shards * shardQueriesPrunedSponge sys B (TwoAdicOps.twoAdicity (F := F)) :
          ℕ) : ℝ) ^ 2 / (2 * Fintype.card D) := by
  have hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ :=
    hgap.trans_le (pow_le_of_le_one hθ0.le hθ1 two_ne_zero)
  refine (prob_mono_of_outcome ?_).trans
    (prob_not_goodLogSponge_le_sq (s₀ := s₀)
      (doomedL := sdoomedTensorJL M sys (batchVariant sys B N) θ B)
      (r := starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F))) h0
      (fun msgs _ hlen hd m =>
        (fractionLE_sdoomedTensorJL hεpcs hθ0 hθ1 hgap hL hfslots hslots hcommit hquery hwidth
          hpcs hlen m hd).mono_right (hε msgs.length))
      (queryBound_batchExperimentTensorStarkPrunedSponge s₀ M sys B hadv attempt)
      (queryBoundOn_batchExperimentTensorStarkPrunedSponge s₀ M sys B IsSqueezeQ hadvS attempt))
  rintro out l hout ⟨f, hf, hacc, hcov, i, hdr, proof, hhdr, hproof, hfail⟩ hgood
  obtain ⟨a, l₀, -, hout⟩ := outcome_bind.mp hout
  obtain ⟨b, l₁, hcomp, hpure⟩ := outcome_bind.mp hout
  obtain ⟨rfl, rfl⟩ := hpure
  exact (verifyBatchTensorPrunedSpongeJ_good s₀ M sys θ B hfixed hheightOk hN hcast hlb hθρ hθ1
    (fun _ _ h => h) sdoomedTensorJL_nil hgood hf (attempt a) hcomp hacc hcov hhdr
    hproof).1 hfail

end Batch

end Cryptix.CertiFRI.Exec.Stark

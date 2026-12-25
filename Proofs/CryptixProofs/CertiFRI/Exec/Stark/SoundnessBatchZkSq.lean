import CryptixProofs.CertiFRI.Exec.Stark.HidingUnpruneBatch
import CryptixProofs.CertiFRI.Exec.Stark.SoundnessTensorJohnsonLogupZk
import CryptixProofs.CertiFRI.Exec.Stark.SoundnessPinnedSq

/-!
# Soundness of the hiding batch verifier, charging the squeeze queries only

Only a squeeze query of the incremental sponge can flip the state function of the verifier
(`not_spongeInterpFlips_of_not_isSqueezeQ`, `Exec/Stark/SoundnessPinnedSq.lean`), so the bad-log
bound `prob_not_goodLogSponge_le_sq` charges the round error `εmax` to the squeeze queries only,
while the collision term keeps the count of all queries. This file applies it to the hiding batch
verifier `Stark.verifyBatchTensorMultiArityZk` with salted pruned openings, as
`Exec/Stark/SoundnessTensorSq.lean` does for the tensor batch verifier.

## Main results

* `queryBoundOn_batchExperimentTensorMultiStarkPrunedSpongeZk`: the experiment of the hiding batch
  verifier adds at most `B.shards * shardQueriesPrunedSponge` queries of any kind to those of the
  adversary.
* `prob_not_goodLogTensorMultiSpongeJMZkU_le_sq`, `prob_not_goodLogTensorMultiSpongeJ1ZkU_le_sq`:
  the bad-log bounds of the hiding state functions, charging the squeeze queries.
* `soundness_verifyBatchTensorMultiArityPrunedSpongeJZk_sq`,
  `soundness_verifyBatchTensorMultiArityPrunedSpongeJ1Zk_of_events_sq`,
  `soundness_verifyBatchTensorMultiArityPrunedSpongeJ1Zk_sq`: the soundness theorems of
  `Exec/Stark/SoundnessBatchZk.lean` and `Exec/Stark/SoundnessTensorJohnsonLogupZk.lean` with the
  bound `(Qs + B.shards * shardQueriesPrunedSponge) * εmax + 3 * N' ^ 2 / (2 * |D|)`, for an
  adversary with at most `Q` queries of which at most `Qs` are squeeze queries,
  `N' = Q + B.shards * shardQueriesPrunedSponge`.
* `soundness_verifyBatchTensorMultiArityPrunedSpongeJZk_closed_sq`,
  `soundness_verifyBatchTensorMultiArityPrunedSpongeJ1Zk_closed_sq`: the same without the
  unpruning hypothesis (`unpruneZk`).
-/

namespace Cryptix.CertiFRI.Exec.Stark

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri
  Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.MerkleRO Cryptix.CertiFRI.PcsRbr OracleComp Polynomial

variable {F EF D K S : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Field K] [DecidableEq K] [Inhabited D] [DecidableEq D] [DecidableEq F] [DecidableEq EF]
  {fslots slots width : ℕ}

/-! ## The experiment -/

section Comp

variable (s₀ : D) (M : StarkModel F EF K) (sys : System F D) (prm : HidingParams) {sw : ℕ} (ι : S → Vector K sw)
  (hcap : 0 < sys.fri.maxLogArity) (B : Bounds)

omit [DecidableEq F] [DecidableEq EF] in
/-- The shards of a hiding batch make at most `shardQueriesPrunedSponge` queries each. -/
theorem queryBound_shardsCompTensorMultiPrunedSpongeZk_sq (m0 : RawMsg F EF D)
    (proofs : List (Proof F EF D (HidingMultiProof S (PrunedPaths D))
      (HidingMultiProof S (PrunedPaths D)))) (i : ℕ) :
    (shardsCompTensorMultiPrunedSpongeZk (fslots := fslots) (slots := slots) (width := width)
      s₀ M sys prm ι hcap B m0 proofs i).QueryBound
      (proofs.length * shardQueriesPrunedSponge sys B (TwoAdicOps.twoAdicity (F := F))) := by
  induction proofs generalizing i with
  | nil => exact queryBound_pure _ _
  | cons pproof rest ih =>
    have h : (shardsCompTensorMultiPrunedSpongeZk (fslots := fslots) (slots := slots)
        (width := width) s₀ M sys prm ι hcap B m0 (pproof :: rest) i).QueryBound
        (shardQueriesPrunedSponge sys B (TwoAdicOps.twoAdicity (F := F)) +
          (rest.length * shardQueriesPrunedSponge sys B (TwoAdicOps.twoAdicity (F := F)) + 0)) :=
      (queryBound_shardCompTensorMultiPrunedSpongeZk s₀ M sys prm ι hcap B pproof m0 _).bind
        fun _ => (ih (i + 1)).bind fun _ => queryBound_pure _ _
    exact h.mono (by rw [List.length_cons, Nat.succ_mul]; omega)

omit [DecidableEq F] [DecidableEq EF] in
/-- **The queries of a kind in the experiment of the hiding batch verifier**: those of the
adversary, and at most `B.shards * shardQueriesPrunedSponge` for the verifier. -/
theorem queryBoundOn_batchExperimentTensorMultiStarkPrunedSpongeZk
    (P : SpongeQuery (SpongeStarkMsg F EF D) D (HashQuery K D) → Prop)
    {A : Type} {adv : OracleComp (STAnsSponge F EF D K fslots slots width) A} {Qs : ℕ}
    (hadv : adv.QueryBoundOn P Qs) (attempt : A → BAttemptPrunedZk F EF D S) :
    (batchExperimentTensorMultiStarkPrunedSpongeZk s₀ M sys prm ι hcap B adv attempt).QueryBoundOn
      P (Qs + B.shards * shardQueriesPrunedSponge sys B (TwoAdicOps.twoAdicity (F := F))) :=
  hadv.bind fun _ =>
    ((queryBound_shardsCompTensorMultiPrunedSpongeZk_sq s₀ M sys prm ι hcap B _ _ 0).mono
      (Nat.mul_le_mul_right _ (List.length_take_le _ _))).queryBoundOn.bind
      fun _ => queryBoundOn_pure _ 0

end Comp

/-! ## The bad-log bounds -/

section BadLog

variable (s₀ : D) (M : StarkModel F EF K) (sys : System F D) (prm : HidingParams)
  (hcap : 0 < sys.fri.maxLogArity) (sw : ℕ) (θ : ℝ) (B : Bounds)

/-- **`prob_not_goodLogTensorMultiSpongeJMZkU_le`, charging the squeeze queries**: at most
`Ns * εmax + 3 N ^ 2 / (2 |D|)` for a computation with at most `N` queries, at most `Ns` of them
squeeze queries. -/
theorem prob_not_goodLogTensorMultiSpongeJMZkU_le_sq [Fintype K] [Fintype D] [Nonempty D]
    (V : Variant F EF D) (r : ℕ) {εpcs εmax : ℝ} (hεpcs : 0 ≤ εpcs)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2) {L : ℕ}
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1)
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
    {α : Type} {c : OracleComp (STAnsSponge F EF D K fslots slots width) α} {N Ns : ℕ}
    (hc : c.QueryBound N) (hcs : c.QueryBoundOn IsSqueezeQ Ns) :
    prob (fun _ l => ¬ GoodLogSponge (sdoomedTensorMultiJMZkU M sys prm hcap θ B sw V) s₀ r l) c []
      ≤ Ns * εmax + 3 * (N : ℝ) ^ 2 / (2 * Fintype.card D) :=
  prob_not_goodLogSponge_le_sq h0
    (fun msgs _ hlen hd m => by
      have h := (fractionLE_sdoomedTensorMultiJMZk hεpcs hθ0 hθ1 hgap hL hfslots hslots hcommit
        hquery hwidth hpcs (msgs := unsaltMsgs sw msgs) (by rw [length_unsaltMsgs]; exact hlen)
        (m.1, unsaltCom sw m.2) hd).mono_right (hε (unsaltMsgs sw msgs).length)
      unfold sdoomedTensorMultiJMZkU
      simpa only [unsaltMsgs_append] using h)
    hc hcs

/-- **`prob_not_goodLogTensorMultiSpongeJ1ZkU_le`, charging the squeeze queries**: at most
`Ns * εmax + 3 N ^ 2 / (2 |D|)` for a computation with at most `N` queries, at most `Ns` of them
squeeze queries. -/
theorem prob_not_goodLogTensorMultiSpongeJ1ZkU_le_sq [Fintype K] [Fintype D] [Nonempty D]
    (V : Variant F EF D) (E : JEventsZk F EF D K) (r : ℕ)
    (hheightOk : sys.HeightOk)
    (htwo : sys.maxLogDegree + 1 + sys.fri.logBlowup ≤ TwoAdicOps.twoAdicity (F := F))
    {L zb : ℕ} (hE : E.GoodOn M sys prm (fun _ => True) θ L zb)
    {εpcs εmax : ℝ} (hεpcs : 0 ≤ εpcs) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2)
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1)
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
    (hε : ∀ i, roundErrJ1Zk M sys B L zb εpcs i ≤ εmax) (h0 : 0 ≤ εmax)
    {α : Type} {c : OracleComp (STAnsSponge F EF D K fslots slots width) α} {N Ns : ℕ}
    (hc : c.QueryBound N) (hcs : c.QueryBoundOn IsSqueezeQ Ns) :
    prob (fun _ l => ¬ GoodLogSponge (sdoomedTensorMultiJ1LZkU M sys prm hcap sw V θ B E) s₀ r l)
      c [] ≤ Ns * εmax + 3 * (N : ℝ) ^ 2 / (2 * Fintype.card D) :=
  prob_not_goodLogSponge_le_sq h0
    (fun msgs _ hlen hd m => by
      have h := (fractionLE_sdoomedTensorMultiJ1LZk hheightOk htwo hE hεpcs hθ0 hθ1 hgap hL
        hfslots hslots hcommit hquery hwidth hpcs (msgs := unsaltMsgs sw msgs)
        (by rw [length_unsaltMsgs]; exact hlen) (m.1, unsaltCom sw m.2) hd).mono_right
        (hε (unsaltMsgs sw msgs).length)
      unfold sdoomedTensorMultiJ1LZkU
      simpa only [unsaltMsgs_append] using h)
    hc hcs

end BadLog

/-! ## Soundness, charging the squeeze queries -/

section Sound

variable (s₀ : D) (M : StarkModel F EF K) (sys : System F D) (prm : HidingParams) {sw : ℕ} (ι : S → Vector K sw)
  (hcap : 0 < sys.fri.maxLogArity) (θ : ℝ) (B : Bounds)

/-- **`soundness_verifyBatchTensorMultiArityPrunedSpongeJZk`, charging the squeeze queries.** For
an adversary with at most `Q` queries, at most `Qs` of them squeeze queries, the probability that
the hiding batch verifier accepts a covered batch in which the active circuits of some shard have
no member of their joint Johnson ball satisfying their constraints is at most
`(Qs + B.shards * shardQueriesPrunedSponge) * εmax + 3 * N' ^ 2 / (2 * |D|)`,
`N' = Q + B.shards * shardQueriesPrunedSponge`. -/
theorem soundness_verifyBatchTensorMultiArityPrunedSpongeJZk_sq [Fintype K] [Fintype D]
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
    (hunp : ∀ f : ∀ x, STAnsSponge F EF D K fslots slots width x, UnpruneZk s₀ M sys prm ι hcap f)
    {A : Type} {adv : OracleComp (STAnsSponge F EF D K fslots slots width) A} {Q Qs : ℕ}
    (hadv : adv.QueryBound Q) (hadvS : adv.QueryBoundOn IsSqueezeQ Qs)
    (attempt : A → BAttemptPrunedZk F EF D S) :
    prob (fun out l => ∃ f : ∀ x, STAnsSponge F EF D K fslots slots width x,
        (∀ x y, l.dlookup x = some y → f x = y) ∧
          batchTensorMultiArityPrunedSpongeAcceptsZk s₀ M sys prm ι f (attempt out.1) = true ∧
          BatchCoveredZk B (attempt out.1) ∧
          BatchViolatesTensorPrunedSpongeJZk s₀ M sys prm θ sw l f (attempt out.1))
      (batchExperimentTensorMultiStarkPrunedSpongeZk s₀ M sys prm ι hcap B adv attempt) [] ≤
      (Qs + B.shards * shardQueriesPrunedSponge sys B (TwoAdicOps.twoAdicity (F := F)) : ℕ) *
          εmax +
        3 * ((Q + B.shards * shardQueriesPrunedSponge sys B
          (TwoAdicOps.twoAdicity (F := F)) : ℕ) : ℝ) ^ 2 / (2 * Fintype.card D) := by
  have hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ :=
    hgap.trans_le (pow_le_of_le_one hθ0.le hθ1 two_ne_zero)
  refine (prob_mono_of_outcome ?_).trans
    (prob_not_goodLogTensorMultiSpongeJMZkU_le_sq s₀ M sys prm hcap sw θ B (batchVariant sys B N)
      (starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F))) hεpcs hθ0 hθ1 hgap hL hfslots
      hslots hcommit hquery hwidth hpcs hε h0
      (queryBound_batchExperimentTensorMultiStarkPrunedSpongeZk s₀ M sys prm ι hcap B hadv
        attempt)
      (queryBoundOn_batchExperimentTensorMultiStarkPrunedSpongeZk s₀ M sys prm ι hcap B
        IsSqueezeQ hadvS attempt))
  rintro out l hout ⟨f, hf, hacc, hcov, i, hdr, proof, hhdr, hproof, hfail⟩ hgood
  obtain ⟨a, l₀, -, hout⟩ := outcome_bind.mp hout
  obtain ⟨b, l₁, hcomp, hpure⟩ := outcome_bind.mp hout
  obtain ⟨rfl, rfl⟩ := hpure
  obtain ⟨⟨α, ζ, hno⟩, -, -⟩ := verifyBatchTensorMultiArityPrunedSpongeJZk_good s₀ M sys prm ι
    hcap B hN hcast (goodOfDoomedZk_sdoomedTensorMultiJMZk hfixed hθρ)
    failCongrZk_cFailJMZk hheightOk (fun _ _ h => h)
    (sdoomedTensorMultiJMZkU_nil M sys prm hcap θ B sw _) hgood hf (hunp f) (attempt a) hcomp
    hacc hcov hhdr hproof
  exact hno hfail

/-- **`soundness_verifyBatchTensorMultiArityPrunedSpongeJ1Zk_of_events`, charging the squeeze
queries.** For shard events good on every header, with the residual property for `Ok` on the
headers satisfying `G`, and an adversary with at most `Q` queries, at most `Qs` of them squeeze
queries, the probability that the hiding batch verifier accepts a covered one-shard batch whose
shard, with a header satisfying `G`, has no tuple of its hiding ball satisfying `Ok` with balanced
lookup messages is at most
`(Qs + B.shards * shardQueriesPrunedSponge) * εmax + 3 * N' ^ 2 / (2 * |D|)`,
`N' = Q + B.shards * shardQueriesPrunedSponge`. -/
theorem soundness_verifyBatchTensorMultiArityPrunedSpongeJ1Zk_of_events_sq [Fintype K]
    [Fintype D] [Nonempty D] (hheightOk : sys.HeightOk)
    (htwo : sys.maxLogDegree + 1 + sys.fri.logBlowup ≤ TwoAdicOps.twoAdicity (F := F))
    (hshards1 : B.shards = 1) {N : ℕ} (hN : BoundsLE sys B N)
    (hcast : ∀ a b : ℕ, a ≤ N → b ≤ N → (a : K) = (b : K) → a = b)
    {E : JEventsZk F EF D K} {L zb : ℕ} (hE : E.GoodOn M sys prm (fun _ => True) θ L zb)
    {Ok : (v : ShardView F EF D K) → Compiled.Committed K D → ShardTuple sys v.hdr.active w12 K →
      Prop} {G : ShardHeader F D → Prop} (hR : E.ResidualOn M sys prm Ok G θ)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2)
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
    (hε : ∀ i, roundErrJ1Zk M sys B L zb εpcs i ≤ εmax) (h0 : 0 ≤ εmax)
    (hunp : ∀ f : ∀ x, STAnsSponge F EF D K fslots slots width x, UnpruneZk s₀ M sys prm ι hcap f)
    {A : Type} {adv : OracleComp (STAnsSponge F EF D K fslots slots width) A} {Q Qs : ℕ}
    (hadv : adv.QueryBound Q) (hadvS : adv.QueryBoundOn IsSqueezeQ Qs)
    (attempt : A → BAttemptPrunedZk F EF D S) :
    prob (fun out l => ∃ f : ∀ x, STAnsSponge F EF D K fslots slots width x,
        (∀ x y, l.dlookup x = some y → f x = y) ∧
          batchTensorMultiArityPrunedSpongeAcceptsZk s₀ M sys prm ι f (attempt out.1) = true ∧
          BatchCoveredZk B (attempt out.1) ∧
          BatchViolatesOrUnbalancedJ1Zk s₀ M sys prm θ sw Ok G l f (attempt out.1))
      (batchExperimentTensorMultiStarkPrunedSpongeZk s₀ M sys prm ι hcap B adv attempt) [] ≤
      (Qs + B.shards * shardQueriesPrunedSponge sys B (TwoAdicOps.twoAdicity (F := F)) : ℕ) *
          εmax +
        3 * ((Q + B.shards * shardQueriesPrunedSponge sys B
          (TwoAdicOps.twoAdicity (F := F)) : ℕ) : ℝ) ^ 2 / (2 * Fintype.card D) := by
  refine (prob_mono_of_outcome ?_).trans
    (prob_not_goodLogTensorMultiSpongeJ1ZkU_le_sq s₀ M sys prm hcap sw θ B (batchVariant sys B N) E
      (starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F))) hheightOk htwo hE hεpcs hθ0 hθ1
      hgap hL hfslots hslots hcommit hquery hwidth hpcs hε h0
      (queryBound_batchExperimentTensorMultiStarkPrunedSpongeZk s₀ M sys prm ι hcap B hadv
        attempt)
      (queryBoundOn_batchExperimentTensorMultiStarkPrunedSpongeZk s₀ M sys prm ι hcap B
        IsSqueezeQ hadvS attempt))
  rintro out l hout ⟨f, hf, hacc, hcov, hviol⟩ hgood
  obtain ⟨a, l₀, -, hout⟩ := outcome_bind.mp hout
  obtain ⟨b, l₁, hcomp, hpure⟩ := outcome_bind.mp hout
  obtain ⟨rfl, rfl⟩ := hpure
  exact verifyBatchTensorMultiArityPrunedSpongeJ1Zk_good s₀ M sys prm ι hcap θ B hheightOk
    hshards1 hN hcast hE hR hgood hf (hunp f) (attempt a) hcomp hacc hcov hviol

/-- **`soundness_verifyBatchTensorMultiArityPrunedSpongeJ1Zk`, charging the squeeze queries**:
the events of the hiding check (`JEventsZk.hidingZk`, the masked check with more than one active
circuit) with `tupleOkZk`, any number of circuits and of active circuits. -/
theorem soundness_verifyBatchTensorMultiArityPrunedSpongeJ1Zk_sq [Fintype K] [Fintype D]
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
    (hunp : ∀ f : ∀ x, STAnsSponge F EF D K fslots slots width x, UnpruneZk s₀ M sys prm ι hcap f)
    {A : Type} {adv : OracleComp (STAnsSponge F EF D K fslots slots width) A} {Q Qs : ℕ}
    (hadv : adv.QueryBound Q) (hadvS : adv.QueryBoundOn IsSqueezeQ Qs)
    (attempt : A → BAttemptPrunedZk F EF D S) :
    prob (fun out l => ∃ f : ∀ x, STAnsSponge F EF D K fslots slots width x,
        (∀ x y, l.dlookup x = some y → f x = y) ∧
          batchTensorMultiArityPrunedSpongeAcceptsZk s₀ M sys prm ι f (attempt out.1) = true ∧
          BatchCoveredZk B (attempt out.1) ∧
          BatchViolatesOrUnbalancedTensorPrunedSpongeJ1Zk s₀ M sys prm θ sw l f (attempt out.1))
      (batchExperimentTensorMultiStarkPrunedSpongeZk s₀ M sys prm ι hcap B adv attempt) [] ≤
      (Qs + B.shards * shardQueriesPrunedSponge sys B (TwoAdicOps.twoAdicity (F := F)) : ℕ) *
          εmax +
        3 * ((Q + B.shards * shardQueriesPrunedSponge sys B
          (TwoAdicOps.twoAdicity (F := F)) : ℕ) : ℝ) ^ 2 / (2 * Fintype.card D) := by
  have hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ :=
    hgap.trans_le (pow_le_of_le_one hθ0.le hθ1 two_ne_zero)
  exact soundness_verifyBatchTensorMultiArityPrunedSpongeJ1Zk_of_events_sq s₀ M sys prm ι hcap θ
    B hheightOk htwo hshards1 hN hcast (JEventsZk.goodOn_hidingZk hfixed hθ0 hθ1 hgap hL hθρ)
    (residualOn_hidingZk hplain h2 (by omega) θ) hθ0 hθ1 hgap hL hεpcs hfslots hslots hcommit
    hquery hwidth hpcs hε h0 hunp hadv hadvS attempt

/-- **`soundness_verifyBatchTensorMultiArityPrunedSpongeJZk_sq` without the unpruning
hypothesis.** -/
theorem soundness_verifyBatchTensorMultiArityPrunedSpongeJZk_closed_sq [Fintype K] [Fintype D]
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
    {A : Type} {adv : OracleComp (STAnsSponge F EF D K fslots slots width) A} {Q Qs : ℕ}
    (hadv : adv.QueryBound Q) (hadvS : adv.QueryBoundOn IsSqueezeQ Qs)
    (attempt : A → BAttemptPrunedZk F EF D S) :
    prob (fun out l => ∃ f : ∀ x, STAnsSponge F EF D K fslots slots width x,
        (∀ x y, l.dlookup x = some y → f x = y) ∧
          batchTensorMultiArityPrunedSpongeAcceptsZk s₀ M sys prm ι f (attempt out.1) = true ∧
          BatchCoveredZk B (attempt out.1) ∧
          BatchViolatesTensorPrunedSpongeJZk s₀ M sys prm θ sw l f (attempt out.1))
      (batchExperimentTensorMultiStarkPrunedSpongeZk s₀ M sys prm ι hcap B adv attempt) [] ≤
      (Qs + B.shards * shardQueriesPrunedSponge sys B (TwoAdicOps.twoAdicity (F := F)) : ℕ) *
          εmax +
        3 * ((Q + B.shards * shardQueriesPrunedSponge sys B
          (TwoAdicOps.twoAdicity (F := F)) : ℕ) : ℝ) ^ 2 / (2 * Fintype.card D) :=
  soundness_verifyBatchTensorMultiArityPrunedSpongeJZk_sq s₀ M sys prm ι hcap θ B hfixed
    hheightOk hN hcast hθ0 hθ1 hgap hL hεpcs hfslots hslots hcommit hquery hwidth hpcs hε h0
    (unpruneZk s₀ M sys prm ι hcap) hadv hadvS attempt

/-- **`soundness_verifyBatchTensorMultiArityPrunedSpongeJ1Zk_sq` without the unpruning
hypothesis.** -/
theorem soundness_verifyBatchTensorMultiArityPrunedSpongeJ1Zk_closed_sq [Fintype K] [Fintype D]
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
    {A : Type} {adv : OracleComp (STAnsSponge F EF D K fslots slots width) A} {Q Qs : ℕ}
    (hadv : adv.QueryBound Q) (hadvS : adv.QueryBoundOn IsSqueezeQ Qs)
    (attempt : A → BAttemptPrunedZk F EF D S) :
    prob (fun out l => ∃ f : ∀ x, STAnsSponge F EF D K fslots slots width x,
        (∀ x y, l.dlookup x = some y → f x = y) ∧
          batchTensorMultiArityPrunedSpongeAcceptsZk s₀ M sys prm ι f (attempt out.1) = true ∧
          BatchCoveredZk B (attempt out.1) ∧
          BatchViolatesOrUnbalancedTensorPrunedSpongeJ1Zk s₀ M sys prm θ sw l f (attempt out.1))
      (batchExperimentTensorMultiStarkPrunedSpongeZk s₀ M sys prm ι hcap B adv attempt) [] ≤
      (Qs + B.shards * shardQueriesPrunedSponge sys B (TwoAdicOps.twoAdicity (F := F)) : ℕ) *
          εmax +
        3 * ((Q + B.shards * shardQueriesPrunedSponge sys B
          (TwoAdicOps.twoAdicity (F := F)) : ℕ) : ℝ) ^ 2 / (2 * Fintype.card D) :=
  soundness_verifyBatchTensorMultiArityPrunedSpongeJ1Zk_sq s₀ M sys prm ι hcap θ B hplain h2
    hfixed hheightOk htwo hshards1 hN hcast hθ0 hθ1 hgap hL hεpcs hfslots hslots hcommit hquery
    hwidth hpcs hε h0 (unpruneZk s₀ M sys prm ι hcap) hadv hadvS attempt

end Sound

end Cryptix.CertiFRI.Exec.Stark

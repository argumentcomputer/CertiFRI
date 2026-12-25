import CryptixProofs.CertiFRI.Exec.Stark.SoundnessSingleZk
import CryptixProofs.CertiFRI.Exec.Stark.SoundnessBatchZkSq

/-!
# Soundness of the hiding single-proof verifier, charging the squeeze queries only

The single-proof counterparts of `Exec/Stark/SoundnessBatchZkSq.lean`: only a squeeze query of
the incremental sponge can flip the state function of the verifier, so the bad-log bounds
`prob_not_goodLogTensorMultiSpongeJMZkU_le_sq` and `prob_not_goodLogTensorMultiSpongeJ1ZkU_le_sq`
(at the variant `singleVariant`) charge the round error `εmax` to the squeeze queries only, while
the collision term keeps the count of all queries.

## Main results

* `queryBoundOn_experimentTensorMultiStarkPrunedSpongeZk`: the experiment of the hiding
  single-proof verifier adds at most `shardQueriesPrunedSponge` queries of any kind to those of
  the adversary.
* `soundness_verifyTensorMultiArityPrunedSpongeJZk_closed_sq`: constraints, any number of circuits
  and active circuits;
* `soundness_verifyTensorMultiArityPrunedSpongeJ1Zk_closed_sq`: constraints and lookup balance,
  any number of circuits and active circuits.

Both are bounded by `(Qs + shardQueriesPrunedSponge) * εmax + 3 * N' ^ 2 / (2 * |D|)` for an
adversary with at most `Q` queries, at most `Qs` of them squeeze queries,
`N' = Q + shardQueriesPrunedSponge`: the bound of the batch theorems at `B.shards = 1`.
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
/-- **The queries of a kind in the experiment of the hiding single-proof verifier**: those of the
adversary, and at most `shardQueriesPrunedSponge` for the verifier. -/
theorem queryBoundOn_experimentTensorMultiStarkPrunedSpongeZk
    (P : SpongeQuery (SpongeStarkMsg F EF D) D (HashQuery K D) → Prop)
    {A : Type} {adv : OracleComp (STAnsSponge F EF D K fslots slots width) A} {Qs : ℕ}
    (hadv : adv.QueryBoundOn P Qs) (attempt : A → SAttemptPrunedZk F EF D S) :
    (experimentTensorMultiStarkPrunedSpongeZk s₀ M sys prm ι hcap B adv attempt).QueryBoundOn
      P (Qs + shardQueriesPrunedSponge sys B (TwoAdicOps.twoAdicity (F := F))) :=
  hadv.bind fun _ =>
    (queryBound_shardCompTensorMultiPrunedSpongeZk s₀ M sys prm ι hcap B _ _ _).queryBoundOn.bind
      fun _ => queryBoundOn_pure _ 0

end Comp

/-! ## Soundness, charging the squeeze queries -/

section Sound

variable (s₀ : D) (M : StarkModel F EF K) (sys : System F D) (prm : HidingParams) {sw : ℕ} (ι : S → Vector K sw)
  (hcap : 0 < sys.fri.maxLogArity) (θ : ℝ) (B : Bounds)

/-- **`soundness_verifyTensorMultiArityPrunedSpongeJZk_closed`, charging the squeeze queries.**
For an adversary with at most `Q` queries, at most `Qs` of them squeeze queries, the probability
that the hiding single-proof verifier accepts a covered proof whose active circuits have no member
of their joint Johnson ball satisfying their constraints is at most
`(Qs + shardQueriesPrunedSponge) * εmax + 3 * N' ^ 2 / (2 * |D|)`,
`N' = Q + shardQueriesPrunedSponge`. -/
theorem soundness_verifyTensorMultiArityPrunedSpongeJZk_closed_sq [Fintype K] [Fintype D]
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
    (attempt : A → SAttemptPrunedZk F EF D S) :
    prob (fun out l => ∃ f : ∀ x, STAnsSponge F EF D K fslots slots width x,
        (∀ x y, l.dlookup x = some y → f x = y) ∧
          verifyTensorMultiArityPrunedSpongeAcceptsZk s₀ M sys prm ι f (attempt out.1) = true ∧
          SingleCoveredZk B (attempt out.1) ∧
          SingleViolatesTensorPrunedSpongeJZk s₀ M sys prm θ sw l f (attempt out.1))
      (experimentTensorMultiStarkPrunedSpongeZk s₀ M sys prm ι hcap B adv attempt) [] ≤
      (Qs + shardQueriesPrunedSponge sys B (TwoAdicOps.twoAdicity (F := F)) : ℕ) * εmax +
        3 * ((Q + shardQueriesPrunedSponge sys B
          (TwoAdicOps.twoAdicity (F := F)) : ℕ) : ℝ) ^ 2 / (2 * Fintype.card D) := by
  have hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ :=
    hgap.trans_le (pow_le_of_le_one hθ0.le hθ1 two_ne_zero)
  refine (prob_mono_of_outcome ?_).trans
    (prob_not_goodLogTensorMultiSpongeJMZkU_le_sq s₀ M sys prm hcap sw θ B (singleVariant sys B)
      (starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F))) hεpcs hθ0 hθ1 hgap hL hfslots
      hslots hcommit hquery hwidth hpcs hε h0
      (queryBound_experimentTensorMultiStarkPrunedSpongeZk s₀ M sys prm ι hcap B hadv attempt)
      (queryBoundOn_experimentTensorMultiStarkPrunedSpongeZk s₀ M sys prm ι hcap B IsSqueezeQ
        hadvS attempt))
  rintro out l hout ⟨f, hf, hacc, hcov, hfail⟩ hgood
  obtain ⟨a, l₀, -, hout⟩ := outcome_bind.mp hout
  obtain ⟨b, l₁, hcomp, hpure⟩ := outcome_bind.mp hout
  obtain ⟨rfl, rfl⟩ := hpure
  obtain ⟨⟨α, ζ, hno⟩, -, -⟩ := verifyTensorMultiArityPrunedSpongeJZk_good s₀ M sys prm ι
    hcap B hN hcast (goodOfDoomedZk_sdoomedTensorMultiJMZk hfixed hθρ)
    failCongrZk_cFailJMZk hheightOk (fun _ _ h => h)
    (sdoomedTensorMultiJMZkU_nil M sys prm hcap θ B sw _) hgood hf
    (unpruneZk s₀ M sys prm ι hcap f) (attempt a) hcomp hacc hcov
  exact hno hfail

/-- **`soundness_verifyTensorMultiArityPrunedSpongeJ1Zk_closed`, charging the squeeze queries**,
any number of circuits and of active circuits: for an adversary with at most `Q` queries, at most
`Qs` of them squeeze queries, the probability that the hiding single-proof verifier accepts a
covered proof which has no tuple of its hiding ball satisfying the constraints of the hiding check
with balanced lookup messages is at most
`(Qs + shardQueriesPrunedSponge) * εmax + 3 * N' ^ 2 / (2 * |D|)`,
`N' = Q + shardQueriesPrunedSponge`. -/
theorem soundness_verifyTensorMultiArityPrunedSpongeJ1Zk_closed_sq [Fintype K] [Fintype D]
    [Nonempty D] (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (h2 : (2 : K) ≠ 0)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    (htwo : sys.maxLogDegree + 1 + sys.fri.logBlowup ≤ TwoAdicOps.twoAdicity (F := F))
    {N : ℕ} (hN : BoundsLE sys B N)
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
    (attempt : A → SAttemptPrunedZk F EF D S) :
    prob (fun out l => ∃ f : ∀ x, STAnsSponge F EF D K fslots slots width x,
        (∀ x y, l.dlookup x = some y → f x = y) ∧
          verifyTensorMultiArityPrunedSpongeAcceptsZk s₀ M sys prm ι f (attempt out.1) = true ∧
          SingleCoveredZk B (attempt out.1) ∧
          SingleViolatesOrUnbalancedTensorPrunedSpongeJ1Zk s₀ M sys prm θ sw l f (attempt out.1))
      (experimentTensorMultiStarkPrunedSpongeZk s₀ M sys prm ι hcap B adv attempt) [] ≤
      (Qs + shardQueriesPrunedSponge sys B (TwoAdicOps.twoAdicity (F := F)) : ℕ) * εmax +
        3 * ((Q + shardQueriesPrunedSponge sys B
          (TwoAdicOps.twoAdicity (F := F)) : ℕ) : ℝ) ^ 2 / (2 * Fintype.card D) := by
  have hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ :=
    hgap.trans_le (pow_le_of_le_one hθ0.le hθ1 two_ne_zero)
  refine (prob_mono_of_outcome ?_).trans
    (prob_not_goodLogTensorMultiSpongeJ1ZkU_le_sq s₀ M sys prm hcap sw θ B (singleVariant sys B)
      (JEventsZk.hidingZk M sys prm θ) (starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F)))
      hheightOk htwo (JEventsZk.goodOn_hidingZk hfixed hθ0 hθ1 hgap hL hθρ) hεpcs hθ0 hθ1
      hgap hL hfslots hslots hcommit hquery hwidth hpcs hε h0
      (queryBound_experimentTensorMultiStarkPrunedSpongeZk s₀ M sys prm ι hcap B hadv attempt)
      (queryBoundOn_experimentTensorMultiStarkPrunedSpongeZk s₀ M sys prm ι hcap B IsSqueezeQ
        hadvS attempt))
  rintro out l hout ⟨f, hf, hacc, hcov, hviol⟩ hgood
  obtain ⟨a, l₀, -, hout⟩ := outcome_bind.mp hout
  obtain ⟨b, l₁, hcomp, hpure⟩ := outcome_bind.mp hout
  obtain ⟨rfl, rfl⟩ := hpure
  exact verifyTensorMultiArityPrunedSpongeJ1Zk_good s₀ M sys prm ι hcap θ B hheightOk hN hcast
    (JEventsZk.goodOn_hidingZk hfixed hθ0 hθ1 hgap hL hθρ)
    (residualOn_hidingZk hplain h2 (by omega) θ) hgood hf (unpruneZk s₀ M sys prm ι hcap f)
    (attempt a) hcomp hacc hcov hviol

end Sound

end Cryptix.CertiFRI.Exec.Stark

import CryptixProofs.CertiFRI.Exec.Stark.SoundnessPinnedBatch
import CryptixProofs.CertiFRI.Theory.Oracle.QueryCount

/-!
# Soundness of the pinned batch verifier, charging the squeeze queries only

In the incremental sponge (`Exec/Stark/SpongeGoodLogTensor.lean`) a logical round of the STARK
transcript is absorbed by `.absorb` steps and closed by one `.squeeze` step, which samples the
challenges of the round. An absorb step leaves the logical transcript unchanged
(`collapseSpongeStep`), so no answer to an absorb query flips the state function: the flip event
`SpongeInterpFlips` is impossible at an absorb query and at a Merkle query
(`not_spongeInterpFlips_of_not_isSqueezeQ`).

The bad-event theorem counting the queries of one kind (`prob_hasBad_le_on`,
`Theory/Oracle/QueryCount.lean`) then charges the round error `εmax` to the squeeze queries only,
while the collision term keeps the count of all queries.

## Main results

* `IsSqueezeQ`: a sponge query whose message is a squeeze step.
* `prob_not_goodLogSponge_le_sq`: for a computation with at most `N` queries, at most `Ns` of them
  squeeze queries, a bad sponge log has probability at most
  `Ns * εmax + 3 * N ^ 2 / (2 * |D|)`.
* `queryBoundOn_batchExperimentPinnedSponge`: the experiment of the pinned batch verifier adds at
  most `B.shards * shardQueriesPinnedSponge` queries of any kind to those of the adversary.
* `soundness_verifyBatchPinnedPrunedSpongeJ_sq`: `soundness_verifyBatchPinnedPrunedSpongeJ` with
  the bound `(Qs + B.shards * shardQueriesPinnedSponge) * εmax + 3 * N' ^ 2 / (2 * |D|)`, for an
  adversary with at most `Q` queries of which at most `Qs` are squeeze queries,
  `N' = Q + B.shards * shardQueriesPinnedSponge`.
-/

namespace Cryptix.CertiFRI.Exec.Stark

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Oracle
  Cryptix.CertiFRI.Oracle.MerkleRO Cryptix.CertiFRI.PcsRbr OracleComp

/-! ## Squeeze queries -/

/-- A sponge step that squeezes: it closes a logical round and samples its challenges. -/
def SpongeStarkMsg.IsSqueeze {F EF D : Type} : SpongeStarkMsg F EF D → Prop
  | .absorb _ => False
  | .squeeze _ => True

/-- A query of the sponge oracle whose message squeezes. -/
def IsSqueezeQ {F EF D X' : Type} : SpongeQuery (SpongeStarkMsg F EF D) D X' → Prop
  | .chal _ _ m => m.IsSqueeze
  | .other _ => False

variable {F EF D K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Field K] [DecidableEq K] [Inhabited D] [DecidableEq D] [DecidableEq F] [DecidableEq EF]
  {fslots slots width : ℕ}

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [Inhabited D] in
/-- **Only a squeeze query flips the state function.** An absorb step leaves the logical
transcript, hence the state, unchanged, and a Merkle query is no step of the sponge. -/
theorem not_spongeInterpFlips_of_not_isSqueezeQ
    {doomedL : List (IMsg F EF D K) → List (UTensorAns K fslots slots width) → Prop}
    {s₀ : D} {r : ℕ} (l : Log (STAnsSponge F EF D K fslots slots width))
    (x : SpongeQuery (SpongeStarkMsg F EF D) D (HashQuery K D))
    (y : STAnsSponge F EF D K fslots slots width x) (hx : ¬ IsSqueezeQ x) :
    ¬ SpongeInterpFlips s₀ r (collapseDoomed doomedL) (interpTensorSponge r) l x y := by
  cases x with
  | other q => exact id
  | chal i prev m =>
    cases m with
    | squeeze ch => exact absurd trivial hx
    | absorb ch =>
      obtain ⟨y₁, c⟩ := y
      rintro ⟨-, t, -, -, hd, hnd⟩
      exact hnd hd

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Inhabited D] in
/-- **Bad sponge logs, charging the squeeze queries.** For any logical STARK predicate `doomedL`
with round error at most `εmax`, a computation with at most `N` queries, at most `Ns` of them
squeeze queries, fails `GoodLogSponge` with probability at most
`Ns * εmax + 3 * N ^ 2 / (2 * |D|)`. -/
theorem prob_not_goodLogSponge_le_sq [Fintype K] [Fintype D] [Nonempty D]
    {doomedL : List (IMsg F EF D K) → List (UTensorAns K fslots slots width) → Prop}
    {s₀ : D} {r : ℕ} {εmax : ℝ} (h0 : 0 ≤ εmax)
    (hstep : ∀ msgs chals, chals.length = msgs.length → doomedL msgs chals →
      ∀ m : IMsg F EF D K,
        FractionLE (fun u : UTensorAns K fslots slots width =>
          ¬ doomedL (msgs ++ [m]) (chals ++ [u])) εmax)
    {α : Type} {c : OracleComp (STAnsSponge F EF D K fslots slots width) α} {N Ns : ℕ}
    (hc : c.QueryBound N) (hcs : c.QueryBoundOn IsSqueezeQ Ns) :
    prob (fun _ l => ¬ GoodLogSponge doomedL s₀ r l) c []
      ≤ Ns * εmax + 3 * (N : ℝ) ^ 2 / (2 * Fintype.card D) := by
  have : ∀ x : SpongeQuery (SpongeStarkMsg F EF D) D (HashQuery K D),
      Nonempty (STAnsSponge F EF D K fslots slots width x) := fun x => by
    cases x with
    | chal i prev m => exact ⟨(Classical.ofNonempty, fun _ => 0, fun _ => ⟨0, Nat.two_pow_pos _⟩)⟩
    | other q => exact inferInstanceAs (Nonempty D)
  have hflip := prob_hasBad_le_on (P := IsSqueezeQ)
    (bad := SpongeInterpFlips s₀ r (collapseDoomed doomedL) (interpTensorSponge r)) h0
    (fun l x y hx => not_spongeInterpFlips_of_not_isSqueezeQ l x y hx)
    (fun l x _ _ => fractionLE_spongeInterpFlips (rbrSound_collapseDoomed h0 hstep r)
      (fun _ _ => le_rfl) h0 l x) hcs
  have hhit := prob_hasBad_jointHit_le (s₀ := s₀)
    (stepDigestsOf := spongeStepDigests (F := F) (EF := EF)) (r := r) (M := 1)
    (by decide : 1 ≤ 3) (fun i _ m => length_spongeStepDigests_le_one i m) hc
  refine le_trans (prob_le_add_of_outcome fun _ l _ hbad => ?_) (add_le_add hflip hhit)
  by_contra hno
  exact hbad ⟨fun h => hno (.inl h), fun h => hno (.inr h)⟩

/-! ## The experiment -/

section Comp

variable (s₀ : D) (M : StarkModel F EF K) (sys : System F D) (B : Bounds)

omit [DecidableEq F] [DecidableEq EF] in
theorem queryBound_shardsCompPinnedSponge_sq (multiArity : Bool) (m0 pm : RawMsg F EF D)
    (pinned : Array (Array (Array EF)))
    (proofs : List (Proof F EF D (PrunedPaths D) (PrunedPaths D))) (i : ℕ) :
    (shardsCompPinnedSponge (fslots := fslots) (slots := slots) (width := width)
      s₀ M sys B multiArity m0 pm pinned proofs i).QueryBound
      (proofs.length * shardQueriesPinnedSponge sys B (TwoAdicOps.twoAdicity (F := F))) := by
  induction proofs generalizing i with
  | nil => exact queryBound_pure _ _
  | cons pproof rest ih =>
    have h : (shardsCompPinnedSponge (fslots := fslots) (slots := slots) (width := width)
        s₀ M sys B multiArity m0 pm pinned (pproof :: rest) i).QueryBound
        (shardQueriesPinnedSponge sys B (TwoAdicOps.twoAdicity (F := F)) +
          (rest.length * shardQueriesPinnedSponge sys B (TwoAdicOps.twoAdicity (F := F)) + 0)) :=
      (queryBound_shardCompPinnedSponge s₀ M sys B multiArity pproof m0 pm _ _).bind fun _ =>
        (ih (i + 1)).bind fun _ => queryBound_pure _ _
    exact h.mono (by rw [List.length_cons, Nat.succ_mul]; omega)

omit [DecidableEq F] [DecidableEq EF] in
/-- **The queries of a kind in the experiment of the pinned batch verifier**: those of the
adversary, and at most `B.shards * shardQueriesPinnedSponge` for the verifier. -/
theorem queryBoundOn_batchExperimentPinnedSponge
    (P : SpongeQuery (SpongeStarkMsg F EF D) D (HashQuery K D) → Prop) (multiArity : Bool)
    {A : Type} {adv : OracleComp (STAnsSponge F EF D K fslots slots width) A} {Qs : ℕ}
    (hadv : adv.QueryBoundOn P Qs) (attempt : A → PAttemptPruned F EF D) :
    (batchExperimentPinnedSponge s₀ M sys B multiArity adv attempt).QueryBoundOn P
      (Qs + B.shards * shardQueriesPinnedSponge sys B (TwoAdicOps.twoAdicity (F := F))) :=
  hadv.bind fun _ =>
    ((queryBound_shardsCompPinnedSponge_sq s₀ M sys B multiArity _ _ _ _ 0).mono
      (Nat.mul_le_mul_right _ (List.length_take_le _ _))).queryBoundOn.bind
      fun _ => queryBoundOn_pure _ 0

end Comp

/-! ## The batch -/

section Batch

variable (s₀ : D) (M : StarkModel F EF K) (sys : System F D) (θ : ℝ) (B : Bounds)

/-- `soundness_verifyBatchPinnedPrunedSpongeJ_sq`, for the shape check with any quotient-domain bound
`qlog` (`Stark.shapeOkWith`). -/
theorem soundness_verifyBatchPinnedPrunedSpongeJ_sqWith {qlog : Circuit F → ℕ}
    [Fintype K] [Fintype D] [Nonempty D]
    (multiArity : Bool)
    (hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain) (h2 : (2 : K) ≠ 0)
    (hmainW : ∀ c ∈ sys.circuits.toList, 0 < c.mainWidth)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk) {N : ℕ}
    (hN : BoundsLE sys B N) (hcast : ∀ a b : ℕ, a ≤ N → b ≤ N → (a : K) = (b : K) → a = b)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2) {L : ℕ}
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1) {εpcs εmax : ℝ} (hεpcs : 0 ≤ εpcs)
    (hfslots : defaultTensorChallengeCap ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (hcommit : sys.fri.commitPowBits ≤ width)
    (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : TwoAdicOps.twoAdicity (F := F) ≤ width)
    (hpcs : PinnedPcsRbr multiArity M sys θ εpcs)
    (hε : ∀ i, roundErrP M sys B L εpcs i ≤ εmax) (h0 : 0 ≤ εmax) {A : Type}
    {adv : OracleComp (STAnsSponge F EF D K fslots slots width) A} {Q Qs : ℕ}
    (hadv : adv.QueryBound Q) (hadvS : adv.QueryBoundOn IsSqueezeQ Qs)
    (attempt : A → PAttemptPruned F EF D) :
    prob (fun out l => ∃ f : ∀ x, STAnsSponge F EF D K fslots slots width x,
        (∀ x y, l.dlookup x = some y → f x = y) ∧
          batchPinnedPrunedSpongeAcceptsWith qlog s₀ M sys multiArity f (attempt out.1) = true ∧
          BatchCoveredPinned sys B (attempt out.1) ∧
          BatchViolatesPinnedJ s₀ M sys θ l f (attempt out.1))
      (batchExperimentPinnedSponge s₀ M sys B multiArity adv attempt) [] ≤
      (Qs + B.shards * shardQueriesPinnedSponge sys B (TwoAdicOps.twoAdicity (F := F)) : ℕ) *
          εmax +
        3 * ((Q + B.shards * shardQueriesPinnedSponge sys B (TwoAdicOps.twoAdicity (F := F)) :
          ℕ) : ℝ) ^ 2 / (2 * Fintype.card D) := by
  have hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ :=
    hgap.trans_le (pow_le_of_le_one hθ0.le hθ1 two_ne_zero)
  have hstep := pinPcsStep hεpcs hfslots hslots hwidth hcommit hquery hpcs
  refine (prob_mono_of_outcome ?_).trans
    (prob_not_goodLogSponge_le_sq (s₀ := s₀)
      (doomedL := sdoomedPinnedLWith qlog M sys (batchVariant sys B N) θ B (pinPcs multiArity M sys θ))
      (r := pinnedSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F))) h0
      (fun msgs _ hlen hd m =>
        (fractionLE_sdoomedPinnedLWith (qlog := qlog) hεpcs hθ0 hθ1 hgap hL hfslots hstep hlen m hd).mono_right
          (hε msgs.length))
      (queryBound_batchExperimentPinnedSponge s₀ M sys B multiArity hadv attempt)
      (queryBoundOn_batchExperimentPinnedSponge s₀ M sys B IsSqueezeQ multiArity hadvS attempt))
  rintro out l hout ⟨f, hf, hacc, hcov, hviol⟩ hgood
  obtain ⟨a, l₀, -, hout⟩ := outcome_bind.mp hout
  obtain ⟨b, l₁, hcomp, hpure⟩ := outcome_bind.mp hout
  obtain ⟨rfl, rfl⟩ := hpure
  exact verifyBatchPinnedPrunedSpongeJ_goodWith (qlog := qlog) s₀ M sys θ B multiArity hpcs.hcap hplain h2 hfixed
    hheightOk hN hcast hmainW hθρ hθ1 hgood hf (attempt a) hcomp hacc hcov hviol

/-- **`soundness_verifyBatchPinnedPrunedSpongeJ`, charging the squeeze queries.** For an
adversary with at most `Q` queries, at most `Qs` of them squeeze queries, the probability that
the pinned batch verifier accepts a batch within the bounds for which the joint violation event
holds is at most `(Qs + B.shards * shardQueriesPinnedSponge) * εmax + 3 * N' ^ 2 / (2 * |D|)`,
`N' = Q + B.shards * shardQueriesPinnedSponge`. -/
theorem soundness_verifyBatchPinnedPrunedSpongeJ_sq [Fintype K] [Fintype D] [Nonempty D]
    (multiArity : Bool)
    (hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain) (h2 : (2 : K) ≠ 0)
    (hmainW : ∀ c ∈ sys.circuits.toList, 0 < c.mainWidth)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk) {N : ℕ}
    (hN : BoundsLE sys B N) (hcast : ∀ a b : ℕ, a ≤ N → b ≤ N → (a : K) = (b : K) → a = b)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2) {L : ℕ}
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1) {εpcs εmax : ℝ} (hεpcs : 0 ≤ εpcs)
    (hfslots : defaultTensorChallengeCap ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (hcommit : sys.fri.commitPowBits ≤ width)
    (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : TwoAdicOps.twoAdicity (F := F) ≤ width)
    (hpcs : PinnedPcsRbr multiArity M sys θ εpcs)
    (hε : ∀ i, roundErrP M sys B L εpcs i ≤ εmax) (h0 : 0 ≤ εmax) {A : Type}
    {adv : OracleComp (STAnsSponge F EF D K fslots slots width) A} {Q Qs : ℕ}
    (hadv : adv.QueryBound Q) (hadvS : adv.QueryBoundOn IsSqueezeQ Qs)
    (attempt : A → PAttemptPruned F EF D) :
    prob (fun out l => ∃ f : ∀ x, STAnsSponge F EF D K fslots slots width x,
        (∀ x y, l.dlookup x = some y → f x = y) ∧
          batchPinnedPrunedSpongeAccepts s₀ M sys multiArity f (attempt out.1) = true ∧
          BatchCoveredPinned sys B (attempt out.1) ∧
          BatchViolatesPinnedJ s₀ M sys θ l f (attempt out.1))
      (batchExperimentPinnedSponge s₀ M sys B multiArity adv attempt) [] ≤
      (Qs + B.shards * shardQueriesPinnedSponge sys B (TwoAdicOps.twoAdicity (F := F)) : ℕ) *
          εmax +
        3 * ((Q + B.shards * shardQueriesPinnedSponge sys B (TwoAdicOps.twoAdicity (F := F)) :
          ℕ) : ℝ) ^ 2 / (2 * Fintype.card D) :=
  soundness_verifyBatchPinnedPrunedSpongeJ_sqWith (qlog := Stark.quotientLog)
    (multiArity := multiArity) (hplain := hplain) (h2 := h2) (hmainW := hmainW) (hfixed := hfixed)
    (hheightOk := hheightOk) (hN := hN) (hcast := hcast) (hθ0 := hθ0) (hθ1 := hθ1) (hgap := hgap)
    (hL := hL) (hεpcs := hεpcs) (hfslots := hfslots) (hslots := hslots) (hcommit := hcommit)
    (hquery := hquery) (hwidth := hwidth) (hpcs := hpcs) (hε := hε) (h0 := h0) (hadv := hadv)
    (hadvS := hadvS) (attempt := attempt) ..

end Batch

end Cryptix.CertiFRI.Exec.Stark

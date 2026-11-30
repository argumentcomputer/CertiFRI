import CertiFriProofs.P3.GoldilocksExt3JohnsonPinned

/-!
# Soundness of the variable-arity pinned batch verifier over `GoldilocksExt3`

Concrete instances of `soundness_verifyBatchTensorMultiArityPinnedPrunedSpongeJ`
(`Exec/Stark/SoundnessPinnedBatch.lean`), the pinned batch verifier with variable-arity folding
(`verifyBatchTensorMultiArityPinned`), over `GoldilocksExt3` (`|K| = p ^ 3`), with per-query
error `(3 / 4) / 2 ^ 128`, for the two multi-arity `EP1` presets whose multi-arity Johnson PCS
bound is proved for every valid schedule and every shape within the tensor cap:

* `FriParams.compact400KBBalanced`: blowup `16` (`logBlowup = 4`), `58` queries, query proof of
  work `28`, folding arity up to `8`; agreement `θ = 77 / 256`, Johnson list bound `L = 8`.
* `FriParams.ultraCompact400KBZk`: blowup `16`, `55` queries, query proof of work `30`, folding
  arity up to `8`; agreement `θ = 37 / 128`, Johnson list bound `L = 10`. These are the FRI
  parameters of the zero-knowledge profile applied to the ordinary (non-hiding) proof shape that
  `verifyBatchTensorMultiArityPinned` accepts; the hiding shape (`CertiFri/Stark/VerifierZk.lean`)
  is not covered.

There is no variable-arity instance at the `v6` parameters (`logBlowup = 2`, `128` queries,
`θ = 569 / 1024`): no multi-arity Johnson PCS bound is proved at those parameters.

## Contents

* `rbrSound_pcsTensorPMulti_compact400KBBalanced`, `rbrSound_pcsTensorPMulti_ultraCompact400KBZk`:
  the multi-arity tensor PCS bound at the pinned shape, with its schedule, of every shard the
  pinned verifier accepts (the runtime cap `tensorCapOk` is part of `SupportedP`).
* `soundness_verifyBatchTensorMultiArityPinnedPrunedSpongeJ_compact400KBBalanced` and
  `_ultraCompact400KBZk`: the probability bound `N · (3 / 4) / 2 ^ 128 + 3 N ^ 2 / (2 |D|)`.
* `_digest32`: with the 32-byte digest, the literal `N / 2 ^ 128` for `6 N ≤ 2 ^ 128`.
* `_checked`, `_digest32_checked`: the same with the `Bool` checks of
  `CertiFri/Stark/Admissible.lean` (`System.admissible`, `Admissible.numericOk`,
  `Admissible.pinningOk`, `Admissible.mainWidthOk`) at `L = 8` or `L = 10` in place of the
  hypotheses on the system and the bounds.
-/

namespace CertiFri.P3.GoldilocksExt3

open CertiFri.Stark CertiFri.Stark.Model CertiFri.Fri CertiFri.Exec CertiFri.Exec.Stark
  CertiFri.Oracle CertiFri.PcsRbr OracleComp CertiFri.P3.Exec

section PinnedMultiPcs

variable {D : Type} [Inhabited D] [DecidableEq D]

omit [Inhabited D] [DecidableEq D] in
/-- **Reduction to non-empty shapes under pinning, variable arity.** A multi-arity tensor PCS
`RbrSound` bound for shards of the pinned verifier needs only be proved for shards with at least
one committed matrix: with no committed matrix, the opening protocol has no claim and is never
doomed. -/
theorem rbrSound_pcsTensorPMulti_of_nonempty {F EF K : Type} [FieldOps F] [FieldOps EF]
    [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K] [Fintype K]
    {M : StarkModel F EF K} {sys : System F D} (hcap : 0 < sys.fri.maxLogArity) {θ : ℝ}
    {εpcs : ℝ} (hεpcs : 0 ≤ εpcs) (hθ1 : θ ≤ 1) (v : ShardView F EF D K) (hs : SupportedP M sys v)
    (h : (v.pshape M sys).flatten ≠ [] →
      RbrSound ((hs.paramsMulti hcap).rounds + 2)
        (grindDoomed (powBitsMulti sys.fri (scheduleOfShape sys.fri (v.pshape M sys)))
          (PcsRbr.doomedTensorMulti (hs.paramsMulti hcap).ldt (hs.paramsMulti hcap).shift
            (pinTensorCoordMulti M sys hs hcap) θ (hs.paramsMulti hcap).queries))
        fun _ => εpcs) :
    RbrSound ((hs.paramsMulti hcap).rounds + 2)
      (grindDoomed (powBitsMulti sys.fri (scheduleOfShape sys.fri (v.pshape M sys)))
        (PcsRbr.doomedTensorMulti (hs.paramsMulti hcap).ldt (hs.paramsMulti hcap).shift
          (pinTensorCoordMulti M sys hs hcap) θ (hs.paramsMulti hcap).queries))
      fun _ => εpcs := by
  by_cases hne : (v.pshape M sys).flatten = []
  swap
  · exact h hne
  have hnil : claimRefs sys.fri.logBlowup (v.pshape M sys) = [] := by
    have hlen_p : (pointRefs sys.fri.logBlowup (v.pshape M sys)).length = 0 := by
      rw [length_pointRefs_eq, hne]; rfl
    have hpnil : pointRefs sys.fri.logBlowup (v.pshape M sys) = [] :=
      List.eq_nil_of_length_eq_zero hlen_p
    simp [claimRefs, hpnil]
  have hzero : ∀ j, (hs.paramsMulti hcap).numClaims j = 0 := fun j => by
    show (levelClaims sys.fri.logBlowup (v.pshape M sys) _ _).length = 0
    rw [levelClaims, hnil]; rfl
  intro i hi t msg hd
  refine (FractionLE.false.mono_right hεpcs).mono_left fun c hc => hc fun _ =>
    doomedTensorMulti_of_not_claimsFail ?_
  rintro ⟨j, -, hfail⟩
  refine hfail ⟨_, Finset.Subset.refl _, mul_le_of_le_one_left (Nat.cast_nonneg _) hθ1,
    fun k => ?_⟩
  exact absurd (lt_of_lt_of_eq k.isLt (hzero j)) (Nat.not_lt_zero _)

omit [Inhabited D] [DecidableEq D] in
/-- **The multi-arity tensor PCS bound at the pinned shape for `FriParams.compact400KBBalanced`
(`θ = 77 / 256`)**, for every shard the pinned verifier accepts: the full-Goldilocks multi-arity
Johnson theorem applies to every valid schedule and every shape with a first domain of at most
`2 ^ 32` points and `kCol + kOpen ≤ 32`, which `SupportedP` carries. -/
theorem rbrSound_pcsTensorPMulti_compact400KBBalanced (sys : System Goldilocks D)
    (hfri : sys.fri = FriParams.compact400KBBalanced) (hcap : 0 < sys.fri.maxLogArity)
    (v : ShardView Goldilocks GoldilocksExt3 D Fp3Model) (hs : SupportedP starkModel sys v) :
    RbrSound ((hs.paramsMulti hcap).rounds + 2)
      (grindDoomed (powBitsMulti sys.fri (scheduleOfShape sys.fri (v.pshape starkModel sys)))
        (PcsRbr.doomedTensorMulti (hs.paramsMulti hcap).ldt (hs.paramsMulti hcap).shift
          (pinTensorCoordMulti starkModel sys hs hcap) (77 / 256)
          (hs.paramsMulti hcap).queries))
      fun _ => (3 / 4 : ℝ) / 2 ^ 128 := by
  refine rbrSound_pcsTensorPMulti_of_nonempty hcap (by positivity) (by norm_num) v hs
    fun hne => ?_
  have hvalid := scheduleValid_scheduleOfShape hcap hne hs.final
  have hsum_eq := (scheduleValid_iff.mp hvalid).2.1
  have hmax : logMaxHeight sys.fri.logBlowup (v.pshape starkModel sys) ≤ 32 := hs.two
  have hk := hs.cap
  cases sys
  dsimp only at hfri
  subst hfri
  exact rbrSound_pcsTensorMulti_compact400KBBalanced_full _ _ hmax (scheduleOfShape_pos hcap)
    hsum_eq hk

omit [Inhabited D] [DecidableEq D] in
/-- **The multi-arity tensor PCS bound at the pinned shape for `FriParams.ultraCompact400KBZk`
(`θ = 37 / 128`)**, for every shard the pinned verifier accepts. The FRI parameters of the
zero-knowledge profile are applied to the ordinary (non-hiding) proof shape. -/
theorem rbrSound_pcsTensorPMulti_ultraCompact400KBZk (sys : System Goldilocks D)
    (hfri : sys.fri = FriParams.ultraCompact400KBZk) (hcap : 0 < sys.fri.maxLogArity)
    (v : ShardView Goldilocks GoldilocksExt3 D Fp3Model) (hs : SupportedP starkModel sys v) :
    RbrSound ((hs.paramsMulti hcap).rounds + 2)
      (grindDoomed (powBitsMulti sys.fri (scheduleOfShape sys.fri (v.pshape starkModel sys)))
        (PcsRbr.doomedTensorMulti (hs.paramsMulti hcap).ldt (hs.paramsMulti hcap).shift
          (pinTensorCoordMulti starkModel sys hs hcap) (37 / 128)
          (hs.paramsMulti hcap).queries))
      fun _ => (3 / 4 : ℝ) / 2 ^ 128 := by
  refine rbrSound_pcsTensorPMulti_of_nonempty hcap (by positivity) (by norm_num) v hs
    fun hne => ?_
  have hvalid := scheduleValid_scheduleOfShape hcap hne hs.final
  have hsum_eq := (scheduleValid_iff.mp hvalid).2.1
  have hmax : logMaxHeight sys.fri.logBlowup (v.pshape starkModel sys) ≤ 32 := hs.two
  have hk := hs.cap
  cases sys
  dsimp only at hfri
  subst hfri
  exact rbrSound_pcsTensorMulti_ultraCompact400KBZk_full _ _ hmax (scheduleOfShape_pos hcap)
    hsum_eq hk

end PinnedMultiPcs

section PinnedMultiStark

variable {D : Type} [Inhabited D] [DecidableEq D] [Fintype D] [Nonempty D]
  {fslots slots width : ℕ} (B : Bounds)

/-- **Constraints, pinning and lookup balance for the variable-arity pinned batch verifier at
`FriParams.compact400KBBalanced` (`θ = 77 / 256`, `L = 8`) over `GoldilocksExt3`**, for any
number of circuits and shards within the bounds, with per-query error `(3 / 4) / 2 ^ 128`: the
probability that `verifyBatchTensorMultiArityPinned` (pruned paths, incremental sponge) accepts
a batch within the bounds for which no choice of one tuple per pair (shard, active circuit), each
in its Johnson ball, satisfying every constraint and taking at `z₀` the values the verifier
absorbed, has balanced lookup messages over the whole batch is at most
`N · (3 / 4) / 2 ^ 128 + 3 N ^ 2 / (2 |D|)`. -/
theorem soundness_verifyBatchTensorMultiArityPinnedPrunedSpongeJ_compact400KBBalanced (s₀ : D)
    (sys : System Goldilocks D) (hfri : sys.fri = FriParams.compact400KBBalanced)
    (hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain)
    (hmainW : ∀ c ∈ sys.circuits.toList, 0 < c.mainWidth)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    {N : ℕ} (hN : BoundsLE sys B N) (hNp : N < Goldilocks.order)
    (hC : 4 * 2 ^ 128 * (8 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (8 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 3)
    (hβ : 4 * 2 ^ 128 * (2 * itemBound sys B) ≤ 3 * Goldilocks.order ^ 3)
    (hγ : 4 * 2 ^ 128 * (2 * itemBound sys B * lenBound sys B) ≤ 3 * Goldilocks.order ^ 3)
    (hpin : 4 * 2 ^ 128 * (B.shards * sys.circuits.size * (28 * 2 ^ sys.maxLogDegree)) ≤
      3 * Goldilocks.order ^ 3)
    (hfslots : 32 ≤ fslots) (hslots : 59 ≤ slots) (hwidth : 32 ≤ width) {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width) A}
    {Q : ℕ} (hadv : adv.QueryBound Q) (attempt : A → PAttemptPruned Goldilocks GoldilocksExt3 D) :
    prob (fun out l =>
        ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            batchPinnedPrunedSpongeAccepts s₀ starkModel sys true f (attempt out.1) = true ∧
            BatchCoveredPinned B (attempt out.1) ∧
            BatchViolatesPinnedJ s₀ starkModel sys (77 / 256) l f (attempt out.1))
      (batchExperimentPinnedSponge s₀ starkModel sys B true adv attempt) [] ≤
      (Q + B.shards * shardQueriesPinnedSponge sys B 32 : ℕ) * ((3 / 4 : ℝ) / 2 ^ 128) +
        3 * ((Q + B.shards * shardQueriesPinnedSponge sys B 32 : ℕ) : ℝ) ^ 2 /
          (2 * Fintype.card D) := by
  have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
  have hlb : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
  exact soundness_verifyBatchTensorMultiArityPinnedPrunedSpongeJ s₀ starkModel sys (77 / 256) B
    hcap hplain Fp3Model.two_ne_zero hmainW hfixed hheightOk hN (Fp3Model.natCast_inj_le hNp)
    (by norm_num) (by norm_num) (by rw [hlb]; norm_num) (L := 8) (by rw [hlb]; norm_num)
    (by positivity) hfslots (by rw [hfri]; exact hslots) (by rw [hfri]; exact Nat.zero_le _)
    (by rw [hfri]; dsimp only [FriParams.compact400KBBalanced]; omega) hwidth
    (fun v hs => rbrSound_pcsTensorPMulti_compact400KBBalanced sys hfri hcap v hs)
    (roundErrP_le_128 sys B 8 hC hZ hβ hγ (by rw [show Nat.choose 8 2 = 28 by decide]; exact hpin))
    (by positivity) hadv attempt

/-- **Constraints, pinning and lookup balance for the variable-arity pinned batch verifier at
`FriParams.ultraCompact400KBZk` (`θ = 37 / 128`, `L = 10`) over `GoldilocksExt3`**, as
`soundness_verifyBatchTensorMultiArityPinnedPrunedSpongeJ_compact400KBBalanced`. The FRI
parameters of the zero-knowledge profile are applied to the ordinary (non-hiding) proof shape
that `verifyBatchTensorMultiArityPinned` accepts; the hiding-shape verifier is not covered. -/
theorem soundness_verifyBatchTensorMultiArityPinnedPrunedSpongeJ_ultraCompact400KBZk (s₀ : D)
    (sys : System Goldilocks D) (hfri : sys.fri = FriParams.ultraCompact400KBZk)
    (hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain)
    (hmainW : ∀ c ∈ sys.circuits.toList, 0 < c.mainWidth)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    {N : ℕ} (hN : BoundsLE sys B N) (hNp : N < Goldilocks.order)
    (hC : 4 * 2 ^ 128 * (10 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (10 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 3)
    (hβ : 4 * 2 ^ 128 * (2 * itemBound sys B) ≤ 3 * Goldilocks.order ^ 3)
    (hγ : 4 * 2 ^ 128 * (2 * itemBound sys B * lenBound sys B) ≤ 3 * Goldilocks.order ^ 3)
    (hpin : 4 * 2 ^ 128 * (B.shards * sys.circuits.size * (45 * 2 ^ sys.maxLogDegree)) ≤
      3 * Goldilocks.order ^ 3)
    (hfslots : 32 ≤ fslots) (hslots : 56 ≤ slots) (hwidth : 32 ≤ width) {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width) A}
    {Q : ℕ} (hadv : adv.QueryBound Q) (attempt : A → PAttemptPruned Goldilocks GoldilocksExt3 D) :
    prob (fun out l =>
        ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            batchPinnedPrunedSpongeAccepts s₀ starkModel sys true f (attempt out.1) = true ∧
            BatchCoveredPinned B (attempt out.1) ∧
            BatchViolatesPinnedJ s₀ starkModel sys (37 / 128) l f (attempt out.1))
      (batchExperimentPinnedSponge s₀ starkModel sys B true adv attempt) [] ≤
      (Q + B.shards * shardQueriesPinnedSponge sys B 32 : ℕ) * ((3 / 4 : ℝ) / 2 ^ 128) +
        3 * ((Q + B.shards * shardQueriesPinnedSponge sys B 32 : ℕ) : ℝ) ^ 2 /
          (2 * Fintype.card D) := by
  have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
  have hlb : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
  exact soundness_verifyBatchTensorMultiArityPinnedPrunedSpongeJ s₀ starkModel sys (37 / 128) B
    hcap hplain Fp3Model.two_ne_zero hmainW hfixed hheightOk hN (Fp3Model.natCast_inj_le hNp)
    (by norm_num) (by norm_num) (by rw [hlb]; norm_num) (L := 10) (by rw [hlb]; norm_num)
    (by positivity) hfslots (by rw [hfri]; exact hslots) (by rw [hfri]; exact Nat.zero_le _)
    (by rw [hfri]; dsimp only [FriParams.ultraCompact400KBZk]; omega) hwidth
    (fun v hs => rbrSound_pcsTensorPMulti_ultraCompact400KBZk sys hfri hcap v hs)
    (roundErrP_le_128 sys B 10 hC hZ hβ hγ
      (by rw [show Nat.choose 10 2 = 45 by decide]; exact hpin))
    (by positivity) hadv attempt

/-- **The variable-arity pinned batch verifier at `FriParams.compact400KBBalanced` with the
32-byte digest (`Digest`), literal bound**: `≤ N / 2 ^ 128` for
`N = Q + S_max · shardQueries` with `6 N ≤ 2 ^ 128`. -/
theorem soundness_verifyBatchTensorMultiArityPinnedPrunedSpongeJ_compact400KBBalanced_digest32
    (s₀ : Digest) (sys : System Goldilocks Digest)
    (hfri : sys.fri = FriParams.compact400KBBalanced)
    (hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain)
    (hmainW : ∀ c ∈ sys.circuits.toList, 0 < c.mainWidth)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    {N : ℕ} (hN : BoundsLE sys B N) (hNp : N < Goldilocks.order)
    (hC : 4 * 2 ^ 128 * (8 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (8 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 3)
    (hβ : 4 * 2 ^ 128 * (2 * itemBound sys B) ≤ 3 * Goldilocks.order ^ 3)
    (hγ : 4 * 2 ^ 128 * (2 * itemBound sys B * lenBound sys B) ≤ 3 * Goldilocks.order ^ 3)
    (hpin : 4 * 2 ^ 128 * (B.shards * sys.circuits.size * (28 * 2 ^ sys.maxLogDegree)) ≤
      3 * Goldilocks.order ^ 3)
    (hfslots : 32 ≤ fslots) (hslots : 59 ≤ slots) (hwidth : 32 ≤ width) {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width) A}
    {Q : ℕ} (hadv : adv.QueryBound Q)
    (hQ : 6 * (Q + B.shards * shardQueriesPinnedSponge sys B 32) ≤ 2 ^ 128)
    (attempt : A → PAttemptPruned Goldilocks GoldilocksExt3 Digest) :
    prob (fun out l =>
        ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            batchPinnedPrunedSpongeAccepts s₀ starkModel sys true f (attempt out.1) = true ∧
            BatchCoveredPinned B (attempt out.1) ∧
            BatchViolatesPinnedJ s₀ starkModel sys (77 / 256) l f (attempt out.1))
      (batchExperimentPinnedSponge s₀ starkModel sys B true adv attempt) [] ≤
      ((Q + B.shards * shardQueriesPinnedSponge sys B 32 : ℕ) : ℝ) / 2 ^ 128 := by
  refine le_trans (soundness_verifyBatchTensorMultiArityPinnedPrunedSpongeJ_compact400KBBalanced B
    s₀ sys hfri hplain hmainW hfixed hheightOk hN hNp hC hZ hβ hγ hpin hfslots hslots hwidth hadv
    attempt) ?_
  rw [card_digest, Nat.cast_pow, Nat.cast_ofNat]
  exact Budget128.digest32_budget_nat hQ

/-- **The variable-arity pinned batch verifier at `FriParams.ultraCompact400KBZk` with the
32-byte digest (`Digest`), literal bound**: `≤ N / 2 ^ 128` for
`N = Q + S_max · shardQueries` with `6 N ≤ 2 ^ 128`. -/
theorem soundness_verifyBatchTensorMultiArityPinnedPrunedSpongeJ_ultraCompact400KBZk_digest32
    (s₀ : Digest) (sys : System Goldilocks Digest)
    (hfri : sys.fri = FriParams.ultraCompact400KBZk)
    (hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain)
    (hmainW : ∀ c ∈ sys.circuits.toList, 0 < c.mainWidth)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    {N : ℕ} (hN : BoundsLE sys B N) (hNp : N < Goldilocks.order)
    (hC : 4 * 2 ^ 128 * (10 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (10 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 3)
    (hβ : 4 * 2 ^ 128 * (2 * itemBound sys B) ≤ 3 * Goldilocks.order ^ 3)
    (hγ : 4 * 2 ^ 128 * (2 * itemBound sys B * lenBound sys B) ≤ 3 * Goldilocks.order ^ 3)
    (hpin : 4 * 2 ^ 128 * (B.shards * sys.circuits.size * (45 * 2 ^ sys.maxLogDegree)) ≤
      3 * Goldilocks.order ^ 3)
    (hfslots : 32 ≤ fslots) (hslots : 56 ≤ slots) (hwidth : 32 ≤ width) {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width) A}
    {Q : ℕ} (hadv : adv.QueryBound Q)
    (hQ : 6 * (Q + B.shards * shardQueriesPinnedSponge sys B 32) ≤ 2 ^ 128)
    (attempt : A → PAttemptPruned Goldilocks GoldilocksExt3 Digest) :
    prob (fun out l =>
        ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            batchPinnedPrunedSpongeAccepts s₀ starkModel sys true f (attempt out.1) = true ∧
            BatchCoveredPinned B (attempt out.1) ∧
            BatchViolatesPinnedJ s₀ starkModel sys (37 / 128) l f (attempt out.1))
      (batchExperimentPinnedSponge s₀ starkModel sys B true adv attempt) [] ≤
      ((Q + B.shards * shardQueriesPinnedSponge sys B 32 : ℕ) : ℝ) / 2 ^ 128 := by
  refine le_trans (soundness_verifyBatchTensorMultiArityPinnedPrunedSpongeJ_ultraCompact400KBZk B
    s₀ sys hfri hplain hmainW hfixed hheightOk hN hNp hC hZ hβ hγ hpin hfslots hslots hwidth hadv
    attempt) ?_
  rw [card_digest, Nat.cast_pow, Nat.cast_ofNat]
  exact Budget128.digest32_budget_nat hQ

end PinnedMultiStark

section PinnedMultiChecked

variable {D : Type} [Inhabited D] [DecidableEq D] [Fintype D] [Nonempty D]
  {fslots slots width : ℕ} (B : BatchBounds)

/-- `soundness_verifyBatchTensorMultiArityPinnedPrunedSpongeJ_compact400KBBalanced` with the
checks of an admissible key, the numeric check at `L = 8` (whose lookup rounds carry the factor
`L`, so they imply the unique-decoding ones), the pinning check at `L = 8` and the main-width check
in place of its hypotheses on the system and the bounds. -/
theorem soundness_verifyBatchTensorMultiArityPinnedPrunedSpongeJ_compact400KBBalanced_checked
    (s₀ : D) (sys : System Goldilocks D) (hfri : sys.fri = FriParams.compact400KBBalanced)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 B sys = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 8 B sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hfslots : 32 ≤ fslots) (hslots : 59 ≤ slots) (hwidth : 32 ≤ width) {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width) A}
    {Q : ℕ} (hadv : adv.QueryBound Q) (attempt : A → PAttemptPruned Goldilocks GoldilocksExt3 D) :
    prob (fun out l =>
        ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            batchPinnedPrunedSpongeAccepts s₀ starkModel sys true f (attempt out.1) = true ∧
            BatchCoveredPinned B.toBounds (attempt out.1) ∧
            BatchViolatesPinnedJ s₀ starkModel sys (77 / 256) l f (attempt out.1))
      (batchExperimentPinnedSponge s₀ starkModel sys B.toBounds true adv attempt) [] ≤
      (Q + B.shards * shardQueriesPinnedSponge sys B.toBounds 32 : ℕ) * ((3 / 4 : ℝ) / 2 ^ 128) +
        3 * ((Q + B.shards * shardQueriesPinnedSponge sys B.toBounds 32 : ℕ) : ℝ) ^ 2 /
          (2 * Fintype.card D) := by
  obtain ⟨hC, hZ, h0, h1, hN, hNp⟩ := Admissible.numericOk_sound hnum
  obtain ⟨hfixed, hheightOk, hplain⟩ := CertiFri.Stark.System.admissible_sound hadm
  have hpin := Admissible.pinningOk_sound hpinOk
  exact soundness_verifyBatchTensorMultiArityPinnedPrunedSpongeJ_compact400KBBalanced B.toBounds s₀
    sys hfri (fun c hc => hplain c (Array.mem_toList_iff.mp hc))
    (Admissible.mainWidthOk_sound hmainOk) hfixed hheightOk hN hNp hC hZ
    (le_trans (by omega) h0) (le_trans (by omega) h1)
    (by rw [show Nat.choose 8 2 = 28 by decide] at hpin; exact hpin) hfslots hslots hwidth hadv
    attempt

/-- `soundness_verifyBatchTensorMultiArityPinnedPrunedSpongeJ_ultraCompact400KBZk` with the
checks of an admissible key, the numeric check at `L = 10`, the pinning check at `L = 10` and the
main-width check in place of its hypotheses on the system and the bounds. -/
theorem soundness_verifyBatchTensorMultiArityPinnedPrunedSpongeJ_ultraCompact400KBZk_checked
    (s₀ : D) (sys : System Goldilocks D) (hfri : sys.fri = FriParams.ultraCompact400KBZk)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 10 B sys = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 10 B sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hfslots : 32 ≤ fslots) (hslots : 56 ≤ slots) (hwidth : 32 ≤ width) {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width) A}
    {Q : ℕ} (hadv : adv.QueryBound Q) (attempt : A → PAttemptPruned Goldilocks GoldilocksExt3 D) :
    prob (fun out l =>
        ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            batchPinnedPrunedSpongeAccepts s₀ starkModel sys true f (attempt out.1) = true ∧
            BatchCoveredPinned B.toBounds (attempt out.1) ∧
            BatchViolatesPinnedJ s₀ starkModel sys (37 / 128) l f (attempt out.1))
      (batchExperimentPinnedSponge s₀ starkModel sys B.toBounds true adv attempt) [] ≤
      (Q + B.shards * shardQueriesPinnedSponge sys B.toBounds 32 : ℕ) * ((3 / 4 : ℝ) / 2 ^ 128) +
        3 * ((Q + B.shards * shardQueriesPinnedSponge sys B.toBounds 32 : ℕ) : ℝ) ^ 2 /
          (2 * Fintype.card D) := by
  obtain ⟨hC, hZ, h0, h1, hN, hNp⟩ := Admissible.numericOk_sound hnum
  obtain ⟨hfixed, hheightOk, hplain⟩ := CertiFri.Stark.System.admissible_sound hadm
  have hpin := Admissible.pinningOk_sound hpinOk
  exact soundness_verifyBatchTensorMultiArityPinnedPrunedSpongeJ_ultraCompact400KBZk B.toBounds s₀
    sys hfri (fun c hc => hplain c (Array.mem_toList_iff.mp hc))
    (Admissible.mainWidthOk_sound hmainOk) hfixed hheightOk hN hNp hC hZ
    (le_trans (by omega) h0) (le_trans (by omega) h1)
    (by rw [show Nat.choose 10 2 = 45 by decide] at hpin; exact hpin) hfslots hslots hwidth hadv
    attempt

/-- `soundness_verifyBatchTensorMultiArityPinnedPrunedSpongeJ_compact400KBBalanced_digest32` with
the checks of an admissible key, the numeric check, the pinning check and the main-width check in
place of its hypotheses on the system and the bounds: `≤ N / 2 ^ 128` for `6 N ≤ 2 ^ 128`. -/
theorem
    soundness_verifyBatchTensorMultiArityPinnedPrunedSpongeJ_compact400KBBalanced_digest32_checked
    (s₀ : Digest) (sys : System Goldilocks Digest)
    (hfri : sys.fri = FriParams.compact400KBBalanced) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 B sys = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 8 B sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hfslots : 32 ≤ fslots) (hslots : 59 ≤ slots) (hwidth : 32 ≤ width) {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width) A}
    {Q : ℕ} (hadv : adv.QueryBound Q)
    (hQ : 6 * (Q + B.shards * shardQueriesPinnedSponge sys B.toBounds 32) ≤ 2 ^ 128)
    (attempt : A → PAttemptPruned Goldilocks GoldilocksExt3 Digest) :
    prob (fun out l =>
        ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            batchPinnedPrunedSpongeAccepts s₀ starkModel sys true f (attempt out.1) = true ∧
            BatchCoveredPinned B.toBounds (attempt out.1) ∧
            BatchViolatesPinnedJ s₀ starkModel sys (77 / 256) l f (attempt out.1))
      (batchExperimentPinnedSponge s₀ starkModel sys B.toBounds true adv attempt) [] ≤
      ((Q + B.shards * shardQueriesPinnedSponge sys B.toBounds 32 : ℕ) : ℝ) / 2 ^ 128 := by
  obtain ⟨hC, hZ, h0, h1, hN, hNp⟩ := Admissible.numericOk_sound hnum
  obtain ⟨hfixed, hheightOk, hplain⟩ := CertiFri.Stark.System.admissible_sound hadm
  have hpin := Admissible.pinningOk_sound hpinOk
  exact soundness_verifyBatchTensorMultiArityPinnedPrunedSpongeJ_compact400KBBalanced_digest32
    B.toBounds s₀ sys hfri (fun c hc => hplain c (Array.mem_toList_iff.mp hc))
    (Admissible.mainWidthOk_sound hmainOk) hfixed hheightOk hN hNp hC hZ
    (le_trans (by omega) h0) (le_trans (by omega) h1)
    (by rw [show Nat.choose 8 2 = 28 by decide] at hpin; exact hpin) hfslots hslots hwidth hadv hQ
    attempt

/-- `soundness_verifyBatchTensorMultiArityPinnedPrunedSpongeJ_ultraCompact400KBZk_digest32` with
the checks of an admissible key, the numeric check, the pinning check and the main-width check in
place of its hypotheses on the system and the bounds: `≤ N / 2 ^ 128` for `6 N ≤ 2 ^ 128`. -/
theorem
    soundness_verifyBatchTensorMultiArityPinnedPrunedSpongeJ_ultraCompact400KBZk_digest32_checked
    (s₀ : Digest) (sys : System Goldilocks Digest)
    (hfri : sys.fri = FriParams.ultraCompact400KBZk) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 10 B sys = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 10 B sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hfslots : 32 ≤ fslots) (hslots : 56 ≤ slots) (hwidth : 32 ≤ width) {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width) A}
    {Q : ℕ} (hadv : adv.QueryBound Q)
    (hQ : 6 * (Q + B.shards * shardQueriesPinnedSponge sys B.toBounds 32) ≤ 2 ^ 128)
    (attempt : A → PAttemptPruned Goldilocks GoldilocksExt3 Digest) :
    prob (fun out l =>
        ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            batchPinnedPrunedSpongeAccepts s₀ starkModel sys true f (attempt out.1) = true ∧
            BatchCoveredPinned B.toBounds (attempt out.1) ∧
            BatchViolatesPinnedJ s₀ starkModel sys (37 / 128) l f (attempt out.1))
      (batchExperimentPinnedSponge s₀ starkModel sys B.toBounds true adv attempt) [] ≤
      ((Q + B.shards * shardQueriesPinnedSponge sys B.toBounds 32 : ℕ) : ℝ) / 2 ^ 128 := by
  obtain ⟨hC, hZ, h0, h1, hN, hNp⟩ := Admissible.numericOk_sound hnum
  obtain ⟨hfixed, hheightOk, hplain⟩ := CertiFri.Stark.System.admissible_sound hadm
  have hpin := Admissible.pinningOk_sound hpinOk
  exact soundness_verifyBatchTensorMultiArityPinnedPrunedSpongeJ_ultraCompact400KBZk_digest32
    B.toBounds s₀ sys hfri (fun c hc => hplain c (Array.mem_toList_iff.mp hc))
    (Admissible.mainWidthOk_sound hmainOk) hfixed hheightOk hN hNp hC hZ
    (le_trans (by omega) h0) (le_trans (by omega) h1)
    (by rw [show Nat.choose 10 2 = 45 by decide] at hpin; exact hpin) hfslots hslots hwidth hadv hQ
    attempt

end PinnedMultiChecked

end CertiFri.P3.GoldilocksExt3

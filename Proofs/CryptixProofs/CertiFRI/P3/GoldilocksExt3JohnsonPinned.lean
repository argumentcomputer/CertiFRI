import CryptixProofs.CertiFRI.Exec.Stark.SoundnessPinnedBatch
import CryptixProofs.CertiFRI.P3.GoldilocksExt3Checked

/-!
# Soundness of the pinned batch verifier over `GoldilocksExt3`

Concrete instance of `soundness_verifyBatchTensorPinnedPrunedSpongeJ`
(`Exec/Stark/SoundnessPinnedBatch.lean`), binary arity, at the `v6` multi-circuit parameters:
blowup `4` (`logBlowup = 2`), at least `128` queries, query proof of work `20`, agreement
`θ = 569 / 1024`, Johnson list bound `L = 5`, over `GoldilocksExt3` (`|K| = p ^ 3`), with
per-query error `(3 / 4) / 2 ^ 128`. The variable-arity instances are in
`P3/GoldilocksExt3JohnsonPinnedMulti.lean`.

## Contents

* `roundErrP_le_128`: every round error of the pinned state function is at most
  `(3 / 4) / 2 ^ 128` under the numeric hypotheses: `hC`, `hZ` of the Johnson theorem, the
  unique-decoding lookup rounds `hβ`, `hγ` (no factor `L`) and the pinning round `hpin`, the
  three bounded through the row budgets of the bounds.
* `rbrSound_pcsTensorP_v6_569`: the tensor PCS bound at the pinned shape of every shard the
  pinned verifier accepts (the runtime cap `tensorCapOk` is part of `SupportedP`).
* `soundness_verifyBatchPinnedPrunedSpongeJ_v6_569`: the probability bound
  `N · (3 / 4) / 2 ^ 128 + 3 N ^ 2 / (2 |D|)`.
* `soundness_verifyBatchPinnedPrunedSpongeJ_v6_569_digest32`: with the 32-byte digest, the
  literal `N / 2 ^ 128` for `6 N ≤ 2 ^ 128`.
* `soundness_verifyBatchPinnedPrunedSpongeJ_v6_569_checked`,
  `_digest32_checked`: the same with the `Bool` checks of `Cryptix/CertiFRI/Stark/Admissible.lean`
  (`System.admissible`, `Admissible.pinningOk`, `Admissible.mainWidthOk`) in place of the
  hypotheses on the system and the bounds.
-/

namespace Cryptix.CertiFRI.P3.GoldilocksExt3

open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark
  Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.PcsRbr OracleComp Cryptix.CertiFRI.P3.Exec

section PinnedErr

variable {D : Type} [Inhabited D] [DecidableEq D]

omit [Inhabited D] [DecidableEq D] in
/-- **The round errors of the pinned state function over `GoldilocksExt3`.** Every round error
`roundErrP` is at most `(3 / 4) / 2 ^ 128`, provided the pinning round (`C(L, 2) · rows` points),
the two unique-decoding lookup rounds under the row budget (`2 · rowItemBound` and
`2 · rowItemBound · lenBound` points), and the Johnson constraint and out-of-domain rounds fit
under `(3 / 4) · p ^ 3 / 2 ^ 128`. -/
theorem roundErrP_le_128 (sys : System Goldilocks D) (B : Bounds) (L : ℕ)
    (hC : 4 * 2 ^ 128 * (L * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (L * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 3)
    (hβ : 4 * 2 ^ 128 * (2 * rowItemBound B) ≤ 3 * Goldilocks.order ^ 3)
    (hγ : 4 * 2 ^ 128 * (2 * rowItemBound B * lenBound sys B) ≤ 3 * Goldilocks.order ^ 3)
    (hpin : 4 * 2 ^ 128 * (L.choose 2 * B.rows) ≤ 3 * Goldilocks.order ^ 3)
    (i : ℕ) :
    roundErrP starkModel sys B L ((3 / 4 : ℝ) / 2 ^ 128) i ≤ (3 / 4 : ℝ) / 2 ^ 128 := by
  have hpos : 0 < Fintype.card Fp3Model := Fintype.card_pos
  have hJ0 : ∀ j < 2, roundErrJ starkModel sys L ((3 / 4 : ℝ) / 2 ^ 128) j = 0 := fun j hj => by
    unfold roundErrJ; exact ite_eq_left hj
  unfold roundErrP pinPrefixErr
  split_ifs with h0 h1 h2
  · subst h0
    rw [hJ0 _ (by omega), add_zero]
    exact div_card_le_128 hpin Fp3Model.card_fp3Model hpos
  · subst h1
    rw [hJ0 _ (by omega), add_zero]
    exact div_card_le_128 hβ Fp3Model.card_fp3Model hpos
  · subst h2
    rw [hJ0 _ (by omega), add_zero]
    exact div_card_le_128 hγ Fp3Model.card_fp3Model hpos
  · rw [zero_add]
    exact roundErrJ_le_128 sys L hC hZ (i - 1)

end PinnedErr

section PinnedPcs

variable {D : Type} [Inhabited D] [DecidableEq D]

omit [Inhabited D] [DecidableEq D] in
/-- **Reduction to non-empty shapes under pinning.** A tensor PCS `RbrSound` bound for shards of
the pinned verifier needs only be proved for shards with at least one committed matrix: with no
committed matrix, the opening protocol has no claim and is never doomed. -/
theorem rbrSound_pcsTensorP_of_nonempty {F EF K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F]
    [ExtensionOps F EF] [Field K] [DecidableEq K] [Fintype K] {M : StarkModel F EF K}
    {sys : System F D} {θ : ℝ} {εpcs : ℝ} (hεpcs : 0 ≤ εpcs) (hθ1 : θ ≤ 1)
    (v : ShardView F EF D K) (hs : SupportedP M sys v)
    (h : (v.pshape M sys).flatten ≠ [] →
      RbrSound (hs.params.rounds + 2)
        (grindDoomed (powBits sys.fri (v.pshape M sys))
          (PcsRbr.doomedTensor hs.params.ldt hs.params.shift (pinTensorCoord M sys hs) θ
            hs.params.queries))
        fun _ => εpcs) :
    RbrSound (hs.params.rounds + 2)
      (grindDoomed (powBits sys.fri (v.pshape M sys))
        (PcsRbr.doomedTensor hs.params.ldt hs.params.shift (pinTensorCoord M sys hs) θ
          hs.params.queries))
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
  have hzero : ∀ j, hs.params.numClaims j = 0 := fun j => by
    show (levelClaims sys.fri.logBlowup (v.pshape M sys) _ j).length = 0
    rw [levelClaims, hnil]; rfl
  intro i hi t msg hd
  refine (FractionLE.false.mono_right hεpcs).mono_left fun c hc => hc fun _ =>
    doomedTensor_of_not_claimsFail ?_
  rintro ⟨j, -, hfail⟩
  refine hfail ⟨_, Finset.Subset.refl _, mul_le_of_le_one_left (Nat.cast_nonneg _) hθ1,
    fun k => ?_⟩
  exact absurd (lt_of_lt_of_eq k.isLt (hzero j)) (Nat.not_lt_zero _)

omit [Inhabited D] [DecidableEq D] in
/-- **The tensor PCS bound at the pinned shape, for every shard of a `v6` system the pinned
verifier accepts (`θ = 569 / 1024`)**: the shape-generic full-Goldilocks Johnson theorem applies,
since `SupportedP` carries the runtime cap `kCol + kOpen ≤ 32` and a first domain of at most
`2 ^ 32` points. -/
theorem rbrSound_pcsTensorP_v6_569 (sys : System Goldilocks D) (hbl : sys.fri.logBlowup = 2)
    (hqn : 128 ≤ sys.fri.numQueries) (hqpow : sys.fri.queryPowBits = 20)
    (v : ShardView Goldilocks GoldilocksExt3 D Fp3Model) (hs : SupportedP starkModel sys v) :
    RbrSound (hs.params.rounds + 2)
      (grindDoomed (powBits sys.fri (v.pshape starkModel sys))
        (PcsRbr.doomedTensor hs.params.ldt hs.params.shift (pinTensorCoord starkModel sys hs)
          (569 / 1024) hs.params.queries))
      fun _ => (3 / 4 : ℝ) / 2 ^ 128 := by
  refine rbrSound_pcsTensorP_of_nonempty (by positivity) (by norm_num) v hs fun hne => ?_
  obtain ⟨m, hm⟩ := List.exists_mem_of_ne_nil _ hne
  have hmax : logMaxHeight sys.fri.logBlowup (v.pshape starkModel sys) ≤ 32 := hs.two
  have hheight : sys.fri.logFinalHeight ≤
      logMaxHeight sys.fri.logBlowup (v.pshape starkModel sys) :=
    (hs.final m hm).trans (Cryptix.CertiFRI.Exec.le_logMaxHeight hm)
  exact rbrSound_pcsTensor_johnson_v6_569_1024_full sys.fri (v.pshape starkModel sys) hbl hqn
    hqpow hmax hheight hs.cap

end PinnedPcs

section PinnedStark

variable {D : Type} [Inhabited D] [DecidableEq D] [Fintype D] [Nonempty D]
  {fslots slots width : ℕ} (B : Bounds)

/-- `soundness_verifyBatchPinnedPrunedSpongeJ_v6_569`, for the shape check with any quotient-domain bound
`qlog` (`Stark.shapeOkWith`). -/
theorem soundness_verifyBatchPinnedPrunedSpongeJ_v6_569With
    {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → ℕ}
    (s₀ : D) (sys : System Goldilocks D)
    (hbl : sys.fri.logBlowup = 2) (hqn : 128 ≤ sys.fri.numQueries)
    (hqpow : sys.fri.queryPowBits = 20)
    (hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain)
    (hmainW : ∀ c ∈ sys.circuits.toList, 0 < c.mainWidth)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    {N : ℕ} (hN : BoundsLE sys B N) (hNp : N < Goldilocks.order)
    (hC : 4 * 2 ^ 128 * (5 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (5 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 3)
    (hβ : 4 * 2 ^ 128 * (2 * rowItemBound B) ≤ 3 * Goldilocks.order ^ 3)
    (hγ : 4 * 2 ^ 128 * (2 * rowItemBound B * lenBound sys B) ≤ 3 * Goldilocks.order ^ 3)
    (hpin : 4 * 2 ^ 128 * (10 * B.rows) ≤ 3 * Goldilocks.order ^ 3)
    (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hcommit : sys.fri.commitPowBits ≤ width) (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : 32 ≤ width) {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width) A}
    {Q : ℕ} (hadv : adv.QueryBound Q) (attempt : A → PAttemptPruned Goldilocks GoldilocksExt3 D) :
    prob (fun out l =>
        ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            batchPinnedPrunedSpongeAcceptsWith qlog s₀ starkModel sys false f
            (attempt out.1) = true ∧
            BatchCoveredPinned sys B (attempt out.1) ∧
            BatchViolatesPinnedJ s₀ starkModel sys (569 / 1024) l f (attempt out.1))
      (batchExperimentPinnedSponge s₀ starkModel sys B false adv attempt) [] ≤
      (Q + B.shards * shardQueriesPinnedSponge sys B 32 : ℕ) * ((3 / 4 : ℝ) / 2 ^ 128) +
        3 * ((Q + B.shards * shardQueriesPinnedSponge sys B 32 : ℕ) : ℝ) ^ 2 /
          (2 * Fintype.card D) :=
  soundness_verifyBatchTensorPinnedPrunedSpongeJWith (qlog := qlog) s₀ starkModel sys (569 / 1024) B hplain
    Fp3Model.two_ne_zero hmainW hfixed hheightOk hN (Fp3Model.natCast_inj_le hNp) (by norm_num)
    (by norm_num) (by rw [hbl]; norm_num) (L := 5) (by rw [hbl]; norm_num) (by positivity)
    hfslots hslots hcommit hquery hwidth
    (fun v hs => rbrSound_pcsTensorP_v6_569 sys hbl hqn hqpow v hs)
    (roundErrP_le_128 sys B 5 hC hZ hβ hγ (by rw [show Nat.choose 5 2 = 10 by decide]; exact hpin))
    (by positivity) hadv attempt

/-- **Constraints, pinning and lookup balance for the pinned batch verifier at `v6`
(`θ = 569 / 1024`, `L = 5`) over `GoldilocksExt3`**, for any number of circuits and shards within
the bounds, with per-query error `(3 / 4) / 2 ^ 128`: the probability that
`verifyBatchTensorPinned` (pruned paths, incremental sponge) accepts a batch within the bounds
for which no choice of one tuple per pair (shard, active circuit), each in its Johnson ball,
satisfying every constraint and taking at `z₀` the values the verifier absorbed, has balanced
lookup messages over the whole batch is at most `N · (3 / 4) / 2 ^ 128 + 3 N ^ 2 / (2 |D|)`. -/
theorem soundness_verifyBatchPinnedPrunedSpongeJ_v6_569 (s₀ : D) (sys : System Goldilocks D)
    (hbl : sys.fri.logBlowup = 2) (hqn : 128 ≤ sys.fri.numQueries)
    (hqpow : sys.fri.queryPowBits = 20)
    (hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain)
    (hmainW : ∀ c ∈ sys.circuits.toList, 0 < c.mainWidth)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    {N : ℕ} (hN : BoundsLE sys B N) (hNp : N < Goldilocks.order)
    (hC : 4 * 2 ^ 128 * (5 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (5 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 3)
    (hβ : 4 * 2 ^ 128 * (2 * rowItemBound B) ≤ 3 * Goldilocks.order ^ 3)
    (hγ : 4 * 2 ^ 128 * (2 * rowItemBound B * lenBound sys B) ≤ 3 * Goldilocks.order ^ 3)
    (hpin : 4 * 2 ^ 128 * (10 * B.rows) ≤ 3 * Goldilocks.order ^ 3)
    (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hcommit : sys.fri.commitPowBits ≤ width) (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : 32 ≤ width) {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width) A}
    {Q : ℕ} (hadv : adv.QueryBound Q) (attempt : A → PAttemptPruned Goldilocks GoldilocksExt3 D) :
    prob (fun out l =>
        ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            batchPinnedPrunedSpongeAccepts s₀ starkModel sys false f (attempt out.1) = true ∧
            BatchCoveredPinned sys B (attempt out.1) ∧
            BatchViolatesPinnedJ s₀ starkModel sys (569 / 1024) l f (attempt out.1))
      (batchExperimentPinnedSponge s₀ starkModel sys B false adv attempt) [] ≤
      (Q + B.shards * shardQueriesPinnedSponge sys B 32 : ℕ) * ((3 / 4 : ℝ) / 2 ^ 128) +
        3 * ((Q + B.shards * shardQueriesPinnedSponge sys B 32 : ℕ) : ℝ) ^ 2 /
          (2 * Fintype.card D) :=
  soundness_verifyBatchPinnedPrunedSpongeJ_v6_569With (qlog := Stark.quotientLog) (s₀ := s₀)
    (sys := sys) (hbl := hbl) (hqn := hqn) (hqpow := hqpow) (hplain := hplain) (hmainW := hmainW)
    (hfixed := hfixed) (hheightOk := hheightOk) (hN := hN) (hNp := hNp) (hC := hC) (hZ := hZ)
    (hβ := hβ) (hγ := hγ) (hpin := hpin) (hfslots := hfslots) (hslots := hslots)
    (hcommit := hcommit) (hquery := hquery) (hwidth := hwidth) (hadv := hadv) (attempt := attempt)
    ..

/-- `soundness_verifyBatchPinnedPrunedSpongeJ_v6_569_digest32`, for the shape check with any quotient-domain bound
`qlog` (`Stark.shapeOkWith`). -/
theorem soundness_verifyBatchPinnedPrunedSpongeJ_v6_569_digest32With
    {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → ℕ}
    (s₀ : Digest)
    (sys : System Goldilocks Digest)
    (hbl : sys.fri.logBlowup = 2) (hqn : 128 ≤ sys.fri.numQueries)
    (hqpow : sys.fri.queryPowBits = 20)
    (hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain)
    (hmainW : ∀ c ∈ sys.circuits.toList, 0 < c.mainWidth)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    {N : ℕ} (hN : BoundsLE sys B N) (hNp : N < Goldilocks.order)
    (hC : 4 * 2 ^ 128 * (5 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (5 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 3)
    (hβ : 4 * 2 ^ 128 * (2 * rowItemBound B) ≤ 3 * Goldilocks.order ^ 3)
    (hγ : 4 * 2 ^ 128 * (2 * rowItemBound B * lenBound sys B) ≤ 3 * Goldilocks.order ^ 3)
    (hpin : 4 * 2 ^ 128 * (10 * B.rows) ≤ 3 * Goldilocks.order ^ 3)
    (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hcommit : sys.fri.commitPowBits ≤ width) (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : 32 ≤ width) {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width) A}
    {Q : ℕ} (hadv : adv.QueryBound Q)
    (hQ : 6 * (Q + B.shards * shardQueriesPinnedSponge sys B 32) ≤ 2 ^ 128)
    (attempt : A → PAttemptPruned Goldilocks GoldilocksExt3 Digest) :
    prob (fun out l =>
        ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            batchPinnedPrunedSpongeAcceptsWith qlog s₀ starkModel sys false f
            (attempt out.1) = true ∧
            BatchCoveredPinned sys B (attempt out.1) ∧
            BatchViolatesPinnedJ s₀ starkModel sys (569 / 1024) l f (attempt out.1))
      (batchExperimentPinnedSponge s₀ starkModel sys B false adv attempt) [] ≤
      ((Q + B.shards * shardQueriesPinnedSponge sys B 32 : ℕ) : ℝ) / 2 ^ 128 := by
  refine le_trans (soundness_verifyBatchPinnedPrunedSpongeJ_v6_569With (qlog := qlog) B s₀ sys hbl hqn hqpow hplain
    hmainW hfixed hheightOk hN hNp hC hZ hβ hγ hpin hfslots hslots hcommit hquery hwidth hadv
    attempt) ?_
  rw [card_digest, Nat.cast_pow, Nat.cast_ofNat]
  exact Budget128.digest32_budget_nat hQ

/-- **The pinned batch verifier at `v6` with the 32-byte digest (`Digest`), literal bound**:
`≤ N / 2 ^ 128` for `N = Q + S_max · shardQueries` with `6 N ≤ 2 ^ 128`. -/
theorem soundness_verifyBatchPinnedPrunedSpongeJ_v6_569_digest32 (s₀ : Digest)
    (sys : System Goldilocks Digest)
    (hbl : sys.fri.logBlowup = 2) (hqn : 128 ≤ sys.fri.numQueries)
    (hqpow : sys.fri.queryPowBits = 20)
    (hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain)
    (hmainW : ∀ c ∈ sys.circuits.toList, 0 < c.mainWidth)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    {N : ℕ} (hN : BoundsLE sys B N) (hNp : N < Goldilocks.order)
    (hC : 4 * 2 ^ 128 * (5 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (5 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 3)
    (hβ : 4 * 2 ^ 128 * (2 * rowItemBound B) ≤ 3 * Goldilocks.order ^ 3)
    (hγ : 4 * 2 ^ 128 * (2 * rowItemBound B * lenBound sys B) ≤ 3 * Goldilocks.order ^ 3)
    (hpin : 4 * 2 ^ 128 * (10 * B.rows) ≤ 3 * Goldilocks.order ^ 3)
    (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hcommit : sys.fri.commitPowBits ≤ width) (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : 32 ≤ width) {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width) A}
    {Q : ℕ} (hadv : adv.QueryBound Q)
    (hQ : 6 * (Q + B.shards * shardQueriesPinnedSponge sys B 32) ≤ 2 ^ 128)
    (attempt : A → PAttemptPruned Goldilocks GoldilocksExt3 Digest) :
    prob (fun out l =>
        ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            batchPinnedPrunedSpongeAccepts s₀ starkModel sys false f (attempt out.1) = true ∧
            BatchCoveredPinned sys B (attempt out.1) ∧
            BatchViolatesPinnedJ s₀ starkModel sys (569 / 1024) l f (attempt out.1))
      (batchExperimentPinnedSponge s₀ starkModel sys B false adv attempt) [] ≤
      ((Q + B.shards * shardQueriesPinnedSponge sys B 32 : ℕ) : ℝ) / 2 ^ 128 :=
  soundness_verifyBatchPinnedPrunedSpongeJ_v6_569_digest32With (qlog := Stark.quotientLog)
    (s₀ := s₀) (sys := sys) (hbl := hbl) (hqn := hqn) (hqpow := hqpow) (hplain := hplain)
    (hmainW := hmainW) (hfixed := hfixed) (hheightOk := hheightOk) (hN := hN) (hNp := hNp)
    (hC := hC) (hZ := hZ) (hβ := hβ) (hγ := hγ) (hpin := hpin) (hfslots := hfslots)
    (hslots := hslots) (hcommit := hcommit) (hquery := hquery) (hwidth := hwidth) (hadv := hadv)
    (hQ := hQ) (attempt := attempt) ..

end PinnedStark

section PinnedChecked

variable {D : Type} [Inhabited D] [DecidableEq D] [Fintype D] [Nonempty D]
  {fslots slots width : ℕ} (B : BatchBounds)

/-- `soundness_verifyBatchPinnedPrunedSpongeJ_v6_569` with the checks of an admissible key, the
numeric check of the pinned verifier at `L = 5` (`Admissible.pinningOk`) and the main-width check
in place of its hypotheses on the system and the bounds. -/
theorem soundness_verifyBatchPinnedPrunedSpongeJ_v6_569_checked (s₀ : D)
    (sys : System Goldilocks D)
    (hbl : sys.fri.logBlowup = 2) (hqn : 128 ≤ sys.fri.numQueries)
    (hqpow : sys.fri.queryPowBits = 20) (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 B sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hcommit : sys.fri.commitPowBits ≤ width) (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : 32 ≤ width) {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width) A}
    {Q : ℕ} (hadv : adv.QueryBound Q) (attempt : A → PAttemptPruned Goldilocks GoldilocksExt3 D) :
    prob (fun out l =>
        ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            batchPinnedPrunedSpongeAccepts s₀ starkModel sys false f (attempt out.1) = true ∧
            BatchCoveredPinned sys B.toBounds (attempt out.1) ∧
            BatchViolatesPinnedJ s₀ starkModel sys (569 / 1024) l f (attempt out.1))
      (batchExperimentPinnedSponge s₀ starkModel sys B.toBounds false adv attempt) [] ≤
      (Q + B.shards * shardQueriesPinnedSponge sys B.toBounds 32 : ℕ) * ((3 / 4 : ℝ) / 2 ^ 128) +
        3 * ((Q + B.shards * shardQueriesPinnedSponge sys B.toBounds 32 : ℕ) : ℝ) ^ 2 /
          (2 * Fintype.card D) := by
  obtain ⟨hC, hZ, hpin, hβ, hγ, hN, hNp⟩ := Admissible.pinningOk_sound hpinOk
  obtain ⟨hfixed, hheightOk, hplain⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
  exact soundness_verifyBatchPinnedPrunedSpongeJ_v6_569 B.toBounds s₀ sys hbl hqn hqpow
    (fun c hc => hplain c (Array.mem_toList_iff.mp hc)) (Admissible.mainWidthOk_sound hmainOk)
    hfixed hheightOk hN hNp hC hZ hβ hγ
    (by rw [show Nat.choose 5 2 = 10 by decide] at hpin; exact hpin) hfslots hslots hcommit hquery
    hwidth hadv attempt

/-- `soundness_verifyBatchPinnedPrunedSpongeJ_v6_569_digest32_checked`, for the shape check with any quotient-domain bound
`qlog` (`Stark.shapeOkWith`). -/
theorem soundness_verifyBatchPinnedPrunedSpongeJ_v6_569_digest32_checkedWith
    {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → ℕ}
    (s₀ : Digest)
    (sys : System Goldilocks Digest)
    (hbl : sys.fri.logBlowup = 2) (hqn : 128 ≤ sys.fri.numQueries)
    (hqpow : sys.fri.queryPowBits = 20) (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 B sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hcommit : sys.fri.commitPowBits ≤ width) (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : 32 ≤ width) {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width) A}
    {Q : ℕ} (hadv : adv.QueryBound Q)
    (hQ : 6 * (Q + B.shards * shardQueriesPinnedSponge sys B.toBounds 32) ≤ 2 ^ 128)
    (attempt : A → PAttemptPruned Goldilocks GoldilocksExt3 Digest) :
    prob (fun out l =>
        ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            batchPinnedPrunedSpongeAcceptsWith qlog s₀ starkModel sys false f
            (attempt out.1) = true ∧
            BatchCoveredPinned sys B.toBounds (attempt out.1) ∧
            BatchViolatesPinnedJ s₀ starkModel sys (569 / 1024) l f (attempt out.1))
      (batchExperimentPinnedSponge s₀ starkModel sys B.toBounds false adv attempt) [] ≤
      ((Q + B.shards * shardQueriesPinnedSponge sys B.toBounds 32 : ℕ) : ℝ) / 2 ^ 128 := by
  obtain ⟨hC, hZ, hpin, hβ, hγ, hN, hNp⟩ := Admissible.pinningOk_sound hpinOk
  obtain ⟨hfixed, hheightOk, hplain⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
  exact soundness_verifyBatchPinnedPrunedSpongeJ_v6_569_digest32With (qlog := qlog) B.toBounds s₀ sys hbl hqn hqpow
    (fun c hc => hplain c (Array.mem_toList_iff.mp hc)) (Admissible.mainWidthOk_sound hmainOk)
    hfixed hheightOk hN hNp hC hZ hβ hγ
    (by rw [show Nat.choose 5 2 = 10 by decide] at hpin; exact hpin) hfslots hslots hcommit hquery
    hwidth hadv hQ attempt

/-- `soundness_verifyBatchPinnedPrunedSpongeJ_v6_569_digest32` with the checks of an admissible
key, the numeric check of the pinned verifier and the main-width check in place of its hypotheses on
the system and the bounds: `≤ N / 2 ^ 128` for `6 N ≤ 2 ^ 128`. -/
theorem soundness_verifyBatchPinnedPrunedSpongeJ_v6_569_digest32_checked (s₀ : Digest)
    (sys : System Goldilocks Digest)
    (hbl : sys.fri.logBlowup = 2) (hqn : 128 ≤ sys.fri.numQueries)
    (hqpow : sys.fri.queryPowBits = 20) (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 B sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hcommit : sys.fri.commitPowBits ≤ width) (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : 32 ≤ width) {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width) A}
    {Q : ℕ} (hadv : adv.QueryBound Q)
    (hQ : 6 * (Q + B.shards * shardQueriesPinnedSponge sys B.toBounds 32) ≤ 2 ^ 128)
    (attempt : A → PAttemptPruned Goldilocks GoldilocksExt3 Digest) :
    prob (fun out l =>
        ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            batchPinnedPrunedSpongeAccepts s₀ starkModel sys false f (attempt out.1) = true ∧
            BatchCoveredPinned sys B.toBounds (attempt out.1) ∧
            BatchViolatesPinnedJ s₀ starkModel sys (569 / 1024) l f (attempt out.1))
      (batchExperimentPinnedSponge s₀ starkModel sys B.toBounds false adv attempt) [] ≤
      ((Q + B.shards * shardQueriesPinnedSponge sys B.toBounds 32 : ℕ) : ℝ) / 2 ^ 128 :=
  soundness_verifyBatchPinnedPrunedSpongeJ_v6_569_digest32_checkedWith (qlog := Stark.quotientLog)
    (s₀ := s₀) (sys := sys) (hbl := hbl) (hqn := hqn) (hqpow := hqpow) (hadm := hadm)
    (hpinOk := hpinOk) (hmainOk := hmainOk) (hfslots := hfslots) (hslots := hslots)
    (hcommit := hcommit) (hquery := hquery) (hwidth := hwidth) (hadv := hadv) (hQ := hQ)
    (attempt := attempt) ..

end PinnedChecked

end Cryptix.CertiFRI.P3.GoldilocksExt3

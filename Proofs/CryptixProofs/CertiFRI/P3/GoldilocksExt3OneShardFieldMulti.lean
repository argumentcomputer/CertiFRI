import CryptixProofs.CertiFRI.Exec.Stark.OneShardFieldMulti
import CryptixProofs.CertiFRI.P3.UnpinnedMultiFast

/-!
# The one-shard variable-arity tensor verifier over `GoldilocksExt3` with balance in the field

Concrete instances of the theorems of `Exec/Stark/OneShardFieldMulti.lean` at the three 8-ary
presets (`compact400KBBalanced`: `θ = 77 / 256`, `L = 8`, height `2 ^ 28`;
`ultraCompact400KBZk`: `θ = 37 / 128`, `L = 10`, height `2 ^ 27`; `compact400KBFast`:
`θ = 79 / 256`, `L = 8`, height `2 ^ 28`), per-round error `(3 / 4) / 2 ^ 128`. The hypotheses on
the system are the `Bool` checks `System.admissible` and `Admissible.numericOk`, one shard, and
the height cap `sys.maxLogDegree + 4 ≤ 32` (`≤ 31`); there is no check of integer balance.

## Main results

* `soundness_tensorFixedMultiField_*_checked_sq`: for a key generated from fixed traces, the event
  that an accepted attempt fails `OneShardStatementHoldsField`.
* `soundness_verifyBatchTensorMultiArityPrunedSpongeJ1_*_checked_sq`: for a fixed system, the event
  that an accepted batch has no tuple of the Johnson ball satisfying the constraints and balance
  in the field (`BatchViolatesOrUnbalancedTensorPrunedSpongeJ1`).
-/

namespace Cryptix.CertiFRI.P3.GoldilocksExt3

open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark
  Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.PcsRbr OracleComp Cryptix.CertiFRI.P3.Exec

variable {D : Type} [Inhabited D] [DecidableEq D] [Fintype D] [Nonempty D]
  {fslots slots width : ℕ}

/-- **The one-shard variable-arity tensor batch verifier at `FriParams.compact400KBBalanced` over
`GoldilocksExt3`, for a key generated from the fixed traces `T`, with lookup balance in the field,
charging the squeeze queries.** The hypotheses of `soundness_tensorFixedMulti_compact400KBBalanced_checked_sq`
without `oneShardBalanceKeyOk`; the event is that an attempt `(d, a)` with `a` within the bounds
is accepted while `OneShardStatementHoldsField` fails. -/
theorem soundness_tensorFixedMultiField_compact400KBBalanced_checked_sq (s₀ : D)
    (sys : System Goldilocks D) (T : FixedTrace Goldilocks) (B : BatchBounds)
    (hfri : sys.fri = FriParams.compact400KBBalanced) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 B sys = true)
    (hT : fixedTraceOk sys T = true) (hshards1 : B.shards = 1)
    (htwo : sys.maxLogDegree + 4 ≤ 32)
    (hfslots : fslotsBound sys 3 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hwidth : 32 ≤ width) {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width) A}
    {Q Qs : ℕ} (hadv : adv.QueryBound Q) (hadvS : adv.QueryBoundOn IsSqueezeQ Qs)
    (attempt : A → D × BAttemptPruned Goldilocks GoldilocksExt3 D) :
    have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
    prob (fun out l =>
        ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            tensorFixedMultiAccepts s₀ starkModel sys T f (attempt out.1) = true ∧
            BatchCoveredPruned B.toBounds (attempt out.1).2 ∧
            ¬ OneShardStatementHoldsField starkModel sys T B (attempt out.1).2.preamble)
      (batchExperimentTensorMultiFixed s₀ starkModel sys T hcap B.toBounds adv attempt) [] ≤
      (Qs + B.shards * shardQueriesPrunedSponge sys B.toBounds 32 : ℕ) * ((3 / 4 : ℝ) / 2 ^ 128) +
        3 * ((Q + B.shards * shardQueriesPrunedSponge sys B.toBounds 32 +
          fixedRootQueries starkModel sys T : ℕ) : ℝ) ^ 2 / (2 * Fintype.card D) := by
  intro hcap
  obtain ⟨hC, hZ, hB, hG, hN, hNp⟩ := Admissible.numericOk_sound hnum
  obtain ⟨hfixed, hheightOk, hplain⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
  have hlb : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
  exact soundness_tensorFixedMultiField_sq s₀ starkModel sys T (77 / 256) hcap B hplain
    Fp3Model.two_ne_zero hfixed hheightOk (by rw [hlb]; exact htwo) hshards1 hN
    (Fp3Model.natCast_inj_le hNp) (by omega) (by norm_num) (by norm_num) (by rw [hlb]; norm_num)
    (L := 8) (by rw [hlb]; norm_num) (by positivity) hfslots hslots
    (by rw [hfri]; exact Nat.zero_le _)
    (by rw [hfri]; dsimp only [FriParams.compact400KBBalanced]; omega) hwidth
    (fun d v hs => rbrSound_pcsTensorMultiJointJ_compact400KBBalanced (sys.withFixedCommit d) hfri
      hcap v hs)
    (roundErrJ1_le_128 sys B.toBounds 8 hB hG hC hZ) (by positivity) hT hadv hadvS attempt

/-- **The one-shard variable-arity tensor batch verifier at `FriParams.compact400KBBalanced` over
`GoldilocksExt3`, for a fixed system, with constraints and lookup balance in the field, charging
the squeeze queries.** -/
theorem soundness_verifyBatchTensorMultiArityPrunedSpongeJ1_compact400KBBalanced_checked_sq (s₀ : D)
    (sys : System Goldilocks D) (B : BatchBounds)
    (hfri : sys.fri = FriParams.compact400KBBalanced) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 B sys = true) (hshards1 : B.shards = 1)
    (htwo : sys.maxLogDegree + 4 ≤ 32)
    (hfslots : fslotsBound sys 3 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hwidth : 32 ≤ width) {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width) A}
    {Q Qs : ℕ} (hadv : adv.QueryBound Q) (hadvS : adv.QueryBoundOn IsSqueezeQ Qs)
    (attempt : A → BAttemptPruned Goldilocks GoldilocksExt3 D) :
    have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
    prob (fun out l =>
        ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            batchTensorMultiArityPrunedSpongeAccepts s₀ starkModel sys f (attempt out.1) = true ∧
            BatchCoveredPruned B.toBounds (attempt out.1) ∧
            BatchViolatesOrUnbalancedTensorPrunedSpongeJ1 s₀ starkModel sys (77 / 256) l f
              (attempt out.1))
      (batchExperimentTensorMultiStarkPrunedSponge s₀ starkModel sys hcap B.toBounds adv
        attempt) [] ≤
      (Qs + B.shards * shardQueriesPrunedSponge sys B.toBounds 32 : ℕ) * ((3 / 4 : ℝ) / 2 ^ 128) +
        3 * ((Q + B.shards * shardQueriesPrunedSponge sys B.toBounds 32 : ℕ) : ℝ) ^ 2 /
          (2 * Fintype.card D) := by
  intro hcap
  obtain ⟨hC, hZ, hB, hG, hN, hNp⟩ := Admissible.numericOk_sound hnum
  obtain ⟨hfixed, hheightOk, hplain⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
  have hlb : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
  exact soundness_verifyBatchTensorMultiArityPrunedSpongeJ1_sq s₀ starkModel sys hcap (77 / 256)
    B.toBounds hplain Fp3Model.two_ne_zero hfixed hheightOk (by rw [hlb]; exact htwo)
    hshards1 hN (Fp3Model.natCast_inj_le hNp) (by omega) (by norm_num) (by norm_num)
    (by rw [hlb]; norm_num) (L := 8) (by rw [hlb]; norm_num) (by positivity) hfslots hslots
    (by rw [hfri]; exact Nat.zero_le _)
    (by rw [hfri]; dsimp only [FriParams.compact400KBBalanced]; omega) hwidth
    (fun v hs => rbrSound_pcsTensorMultiJointJ_compact400KBBalanced sys hfri hcap v hs)
    (roundErrJ1_le_128 sys B.toBounds 8 hB hG hC hZ) (by positivity) hadv hadvS attempt

/-- **The one-shard variable-arity tensor batch verifier at `FriParams.ultraCompact400KBZk` over
`GoldilocksExt3`, for a key generated from the fixed traces `T`, with lookup balance in the field,
charging the squeeze queries.** The hypotheses of `soundness_tensorFixedMulti_ultraCompact400KBZk_checked_sq`
without `oneShardBalanceKeyOk`; the event is that an attempt `(d, a)` with `a` within the bounds
is accepted while `OneShardStatementHoldsField` fails. -/
theorem soundness_tensorFixedMultiField_ultraCompact400KBZk_checked_sq (s₀ : D)
    (sys : System Goldilocks D) (T : FixedTrace Goldilocks) (B : BatchBounds)
    (hfri : sys.fri = FriParams.ultraCompact400KBZk) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 10 B sys = true)
    (hT : fixedTraceOk sys T = true) (hshards1 : B.shards = 1)
    (htwo : sys.maxLogDegree + 4 ≤ 31)
    (hfslots : fslotsBound sys 3 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hwidth : 32 ≤ width) {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width) A}
    {Q Qs : ℕ} (hadv : adv.QueryBound Q) (hadvS : adv.QueryBoundOn IsSqueezeQ Qs)
    (attempt : A → D × BAttemptPruned Goldilocks GoldilocksExt3 D) :
    have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
    prob (fun out l =>
        ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            tensorFixedMultiAccepts s₀ starkModel sys T f (attempt out.1) = true ∧
            BatchCoveredPruned B.toBounds (attempt out.1).2 ∧
            ¬ OneShardStatementHoldsField starkModel sys T B (attempt out.1).2.preamble)
      (batchExperimentTensorMultiFixed s₀ starkModel sys T hcap B.toBounds adv attempt) [] ≤
      (Qs + B.shards * shardQueriesPrunedSponge sys B.toBounds 32 : ℕ) * ((3 / 4 : ℝ) / 2 ^ 128) +
        3 * ((Q + B.shards * shardQueriesPrunedSponge sys B.toBounds 32 +
          fixedRootQueries starkModel sys T : ℕ) : ℝ) ^ 2 / (2 * Fintype.card D) := by
  intro hcap
  obtain ⟨hC, hZ, hB, hG, hN, hNp⟩ := Admissible.numericOk_sound hnum
  obtain ⟨hfixed, hheightOk, hplain⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
  have hlb : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
  exact soundness_tensorFixedMultiField_sq s₀ starkModel sys T (37 / 128) hcap B hplain
    Fp3Model.two_ne_zero hfixed hheightOk (by rw [hlb]; exact htwo.trans (by decide)) hshards1 hN
    (Fp3Model.natCast_inj_le hNp) (by omega) (by norm_num) (by norm_num) (by rw [hlb]; norm_num)
    (L := 10) (by rw [hlb]; norm_num) (by positivity) hfslots hslots
    (by rw [hfri]; exact Nat.zero_le _)
    (by rw [hfri]; dsimp only [FriParams.ultraCompact400KBZk]; omega) hwidth
    (fun d v hs => rbrSound_pcsTensorMultiJointJ_ultraCompact400KBZk (sys.withFixedCommit d) hfri
      hcap htwo v hs)
    (roundErrJ1_le_128 sys B.toBounds 10 hB hG hC hZ) (by positivity) hT hadv hadvS attempt

/-- **The one-shard variable-arity tensor batch verifier at `FriParams.ultraCompact400KBZk` over
`GoldilocksExt3`, for a fixed system, with constraints and lookup balance in the field, charging
the squeeze queries.** -/
theorem soundness_verifyBatchTensorMultiArityPrunedSpongeJ1_ultraCompact400KBZk_checked_sq (s₀ : D)
    (sys : System Goldilocks D) (B : BatchBounds)
    (hfri : sys.fri = FriParams.ultraCompact400KBZk) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 10 B sys = true) (hshards1 : B.shards = 1)
    (htwo : sys.maxLogDegree + 4 ≤ 31)
    (hfslots : fslotsBound sys 3 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hwidth : 32 ≤ width) {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width) A}
    {Q Qs : ℕ} (hadv : adv.QueryBound Q) (hadvS : adv.QueryBoundOn IsSqueezeQ Qs)
    (attempt : A → BAttemptPruned Goldilocks GoldilocksExt3 D) :
    have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
    prob (fun out l =>
        ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            batchTensorMultiArityPrunedSpongeAccepts s₀ starkModel sys f (attempt out.1) = true ∧
            BatchCoveredPruned B.toBounds (attempt out.1) ∧
            BatchViolatesOrUnbalancedTensorPrunedSpongeJ1 s₀ starkModel sys (37 / 128) l f
              (attempt out.1))
      (batchExperimentTensorMultiStarkPrunedSponge s₀ starkModel sys hcap B.toBounds adv
        attempt) [] ≤
      (Qs + B.shards * shardQueriesPrunedSponge sys B.toBounds 32 : ℕ) * ((3 / 4 : ℝ) / 2 ^ 128) +
        3 * ((Q + B.shards * shardQueriesPrunedSponge sys B.toBounds 32 : ℕ) : ℝ) ^ 2 /
          (2 * Fintype.card D) := by
  intro hcap
  obtain ⟨hC, hZ, hB, hG, hN, hNp⟩ := Admissible.numericOk_sound hnum
  obtain ⟨hfixed, hheightOk, hplain⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
  have hlb : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
  exact soundness_verifyBatchTensorMultiArityPrunedSpongeJ1_sq s₀ starkModel sys hcap (37 / 128)
    B.toBounds hplain Fp3Model.two_ne_zero hfixed hheightOk (by rw [hlb]; exact htwo.trans (by decide))
    hshards1 hN (Fp3Model.natCast_inj_le hNp) (by omega) (by norm_num) (by norm_num)
    (by rw [hlb]; norm_num) (L := 10) (by rw [hlb]; norm_num) (by positivity) hfslots hslots
    (by rw [hfri]; exact Nat.zero_le _)
    (by rw [hfri]; dsimp only [FriParams.ultraCompact400KBZk]; omega) hwidth
    (fun v hs => rbrSound_pcsTensorMultiJointJ_ultraCompact400KBZk sys hfri hcap htwo v hs)
    (roundErrJ1_le_128 sys B.toBounds 10 hB hG hC hZ) (by positivity) hadv hadvS attempt

/-- **The one-shard variable-arity tensor batch verifier at `FriParams.compact400KBFast` over
`GoldilocksExt3`, for a key generated from the fixed traces `T`, with lookup balance in the field,
charging the squeeze queries.** The hypotheses of `soundness_tensorFixedMulti_compact400KBFast_checked_sq`
without `oneShardBalanceKeyOk`; the event is that an attempt `(d, a)` with `a` within the bounds
is accepted while `OneShardStatementHoldsField` fails. -/
theorem soundness_tensorFixedMultiField_compact400KBFast_checked_sq (s₀ : D)
    (sys : System Goldilocks D) (T : FixedTrace Goldilocks) (B : BatchBounds)
    (hfri : sys.fri = FriParams.compact400KBFast) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 B sys = true)
    (hT : fixedTraceOk sys T = true) (hshards1 : B.shards = 1)
    (htwo : sys.maxLogDegree + 4 ≤ 32)
    (hfslots : fslotsBound sys 3 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hwidth : 32 ≤ width) {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width) A}
    {Q Qs : ℕ} (hadv : adv.QueryBound Q) (hadvS : adv.QueryBoundOn IsSqueezeQ Qs)
    (attempt : A → D × BAttemptPruned Goldilocks GoldilocksExt3 D) :
    have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
    prob (fun out l =>
        ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            tensorFixedMultiAccepts s₀ starkModel sys T f (attempt out.1) = true ∧
            BatchCoveredPruned B.toBounds (attempt out.1).2 ∧
            ¬ OneShardStatementHoldsField starkModel sys T B (attempt out.1).2.preamble)
      (batchExperimentTensorMultiFixed s₀ starkModel sys T hcap B.toBounds adv attempt) [] ≤
      (Qs + B.shards * shardQueriesPrunedSponge sys B.toBounds 32 : ℕ) * ((3 / 4 : ℝ) / 2 ^ 128) +
        3 * ((Q + B.shards * shardQueriesPrunedSponge sys B.toBounds 32 +
          fixedRootQueries starkModel sys T : ℕ) : ℝ) ^ 2 / (2 * Fintype.card D) := by
  intro hcap
  obtain ⟨hC, hZ, hB, hG, hN, hNp⟩ := Admissible.numericOk_sound hnum
  obtain ⟨hfixed, hheightOk, hplain⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
  have hlb : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
  exact soundness_tensorFixedMultiField_sq s₀ starkModel sys T (79 / 256) hcap B hplain
    Fp3Model.two_ne_zero hfixed hheightOk (by rw [hlb]; exact htwo) hshards1 hN
    (Fp3Model.natCast_inj_le hNp) (by omega) (by norm_num) (by norm_num) (by rw [hlb]; norm_num)
    (L := 8) (by rw [hlb]; norm_num) (by positivity) hfslots hslots
    (by rw [hfri]; exact Nat.zero_le _)
    (by rw [hfri]; dsimp only [FriParams.compact400KBFast]; omega) hwidth
    (fun d v hs => rbrSound_pcsTensorMultiJointJ_compact400KBFast (sys.withFixedCommit d) hfri
      hcap v hs)
    (roundErrJ1_le_128 sys B.toBounds 8 hB hG hC hZ) (by positivity) hT hadv hadvS attempt

/-- **The one-shard variable-arity tensor batch verifier at `FriParams.compact400KBFast` over
`GoldilocksExt3`, for a fixed system, with constraints and lookup balance in the field, charging
the squeeze queries.** -/
theorem soundness_verifyBatchTensorMultiArityPrunedSpongeJ1_compact400KBFast_checked_sq (s₀ : D)
    (sys : System Goldilocks D) (B : BatchBounds)
    (hfri : sys.fri = FriParams.compact400KBFast) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 B sys = true) (hshards1 : B.shards = 1)
    (htwo : sys.maxLogDegree + 4 ≤ 32)
    (hfslots : fslotsBound sys 3 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hwidth : 32 ≤ width) {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width) A}
    {Q Qs : ℕ} (hadv : adv.QueryBound Q) (hadvS : adv.QueryBoundOn IsSqueezeQ Qs)
    (attempt : A → BAttemptPruned Goldilocks GoldilocksExt3 D) :
    have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
    prob (fun out l =>
        ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            batchTensorMultiArityPrunedSpongeAccepts s₀ starkModel sys f (attempt out.1) = true ∧
            BatchCoveredPruned B.toBounds (attempt out.1) ∧
            BatchViolatesOrUnbalancedTensorPrunedSpongeJ1 s₀ starkModel sys (79 / 256) l f
              (attempt out.1))
      (batchExperimentTensorMultiStarkPrunedSponge s₀ starkModel sys hcap B.toBounds adv
        attempt) [] ≤
      (Qs + B.shards * shardQueriesPrunedSponge sys B.toBounds 32 : ℕ) * ((3 / 4 : ℝ) / 2 ^ 128) +
        3 * ((Q + B.shards * shardQueriesPrunedSponge sys B.toBounds 32 : ℕ) : ℝ) ^ 2 /
          (2 * Fintype.card D) := by
  intro hcap
  obtain ⟨hC, hZ, hB, hG, hN, hNp⟩ := Admissible.numericOk_sound hnum
  obtain ⟨hfixed, hheightOk, hplain⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
  have hlb : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
  exact soundness_verifyBatchTensorMultiArityPrunedSpongeJ1_sq s₀ starkModel sys hcap (79 / 256)
    B.toBounds hplain Fp3Model.two_ne_zero hfixed hheightOk (by rw [hlb]; exact htwo)
    hshards1 hN (Fp3Model.natCast_inj_le hNp) (by omega) (by norm_num) (by norm_num)
    (by rw [hlb]; norm_num) (L := 8) (by rw [hlb]; norm_num) (by positivity) hfslots hslots
    (by rw [hfri]; exact Nat.zero_le _)
    (by rw [hfri]; dsimp only [FriParams.compact400KBFast]; omega) hwidth
    (fun v hs => rbrSound_pcsTensorMultiJointJ_compact400KBFast sys hfri hcap v hs)
    (roundErrJ1_le_128 sys B.toBounds 8 hB hG hC hZ) (by positivity) hadv hadvS attempt

end Cryptix.CertiFRI.P3.GoldilocksExt3

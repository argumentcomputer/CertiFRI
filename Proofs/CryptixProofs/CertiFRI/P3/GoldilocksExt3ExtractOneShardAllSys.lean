import CryptixProofs.CertiFRI.Exec.Stark.ExtractOneShardAllSys
import CryptixProofs.CertiFRI.P3.GoldilocksExt3ExtractOneShardAllMulti
import CryptixProofs.CertiFRI.P3.GoldilocksExt3ExtractOneShardAll
import CryptixProofs.CertiFRI.P3.UnpinnedMultiFast

/-!
# Every member that opens to the proof is a witness, over `GoldilocksExt3`: the remaining presets

Concrete instances of the strong forms of knowledge soundness:

* `knowledge_tensorFixedMulti_compact400KBFast_all_sq`: `knowledge_tensorFixedMulti_all_sq`
  (`Exec/Stark/ExtractOneShardAllMulti.lean`) at `FriParams.compact400KBFast`, agreement
  `θ = 79 / 256`, list bound `L = 8`, traces of height at most `2 ^ 28`, for a key generated from
  fixed traces;
* `knowledge_tensorSys_v6_569_all_sq`: `knowledge_tensorSys_all_sq`
  (`Exec/Stark/ExtractOneShardAllSys.lean`) at the `v6` parameters (`θ = 569 / 1024`, `L = 5`),
  for a system without fixed columns;
* `knowledge_tensorSysMulti_compact400KBBalanced_all_sq`,
  `knowledge_tensorSysMulti_ultraCompact400KBZk_all_sq`,
  `knowledge_tensorSysMulti_compact400KBFast_all_sq`: `knowledge_tensorSysMulti_all_sq` at the
  three 8-ary presets, for a system without fixed columns.

Every per-round error is `(3 / 4) / 2 ^ 128 + 1 / 2 ^ 150`: the error of the opening protocol and
the separation of the stage-1 ball at the out-of-domain point.
-/

namespace Cryptix.CertiFRI.P3.GoldilocksExt3

open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark
  Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.PcsRbr OracleComp Cryptix.CertiFRI.P3.Exec

variable {D : Type} [Inhabited D] [DecidableEq D] [Fintype D] [Nonempty D]
  {fslots slots width : ℕ}

/-- **Every member that opens to the proof is a witness, at `FriParams.compact400KBFast` over
`GoldilocksExt3`, for a key generated from the fixed traces `T`**: the probability that the
one-shard variable-arity verifier accepts an attempt within the bounds while the final log is not
`GoodValidUMulti` at `θ = 79 / 256` is at most
`(Qs + S · shardQ) · ((3 / 4) / 2 ^ 128 + 1 / 2 ^ 150) + 3 (Q + S · shardQ + fixedRootQueries) ^ 2
/ (2 |D|)`, `S = 1`. -/
theorem knowledge_tensorFixedMulti_compact400KBFast_all_sq (s₀ : D)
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
        (∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            tensorFixedMultiAccepts s₀ starkModel sys T f (attempt out.1) = true) ∧
          BatchCoveredPruned B.toBounds (attempt out.1).2 ∧
          ¬ GoodValidUMulti s₀ starkModel sys T (79 / 256) B.toBounds l (attempt out.1))
      (batchExperimentTensorMultiFixed s₀ starkModel sys T hcap B.toBounds adv attempt) [] ≤
      (Qs + B.shards * shardQueriesPrunedSponge sys B.toBounds 32 : ℕ) *
          ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) +
        3 * ((Q + B.shards * shardQueriesPrunedSponge sys B.toBounds 32 +
          fixedRootQueries starkModel sys T : ℕ) : ℝ) ^ 2 / (2 * Fintype.card D) := by
  intro hcap
  obtain ⟨hC, hZ, hB, hG, hN, hNp⟩ := Admissible.numericOk_sound hnum
  obtain ⟨hfixed, hheightOk, hplain⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
  have hlb : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
  exact knowledge_tensorFixedMulti_all_sq s₀ starkModel sys T hcap (79 / 256)
    B.toBounds hplain Fp3Model.two_ne_zero hfixed hheightOk (by rw [hlb]; exact htwo) hshards1 hN
    (Fp3Model.natCast_inj_le hNp) (by omega) (by norm_num) (by norm_num) (by rw [hlb]; norm_num)
    (L := 8) (by rw [hlb]; norm_num) (by positivity) hfslots hslots
    (by rw [hfri]; exact Nat.zero_le _)
    (by rw [hfri]; dsimp only [FriParams.compact400KBFast]; omega) hwidth
    (fun d v hs => rbrSound_pcsTensorMultiJointJ_compact400KBFast (sys.withFixedCommit d) hfri
      hcap v hs)
    (roundErrJ1O_le_128_of sys B.toBounds 8 hB hG hC hZ
      (sepBound_of_le (m := 28) (by omega) (by norm_num [Goldilocks.order])))
    (by positivity) hT hadv hadvS attempt

/-- **Every member that opens to the proof is a witness, at `v6` over `GoldilocksExt3`, for a
system without fixed columns**: the probability that the one-shard binary verifier of `sys`
accepts a batch within the bounds while the final log is not `GoodValidUSys` at
`θ = 569 / 1024` is at most
`(Qs + S · shardQ) · ((3 / 4) / 2 ^ 128 + 1 / 2 ^ 150) + 3 (Q + S · shardQ) ^ 2 / (2 |D|)`,
`S = 1`. -/
theorem knowledge_tensorSys_v6_569_all_sq (s₀ : D) (sys : System Goldilocks D)
    (T : FixedTrace Goldilocks) (B : BatchBounds)
    (hbl : sys.fri.logBlowup = 2) (hqn : 128 ≤ sys.fri.numQueries)
    (hqpow : sys.fri.queryPowBits = 20) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 5 B sys = true) (hshards1 : B.shards = 1)
    (htwo : sys.maxLogDegree + 2 ≤ 31)
    (hnf : ∀ ci, sys.preprocessedIndices.getD ci none = none)
    (hfslots : fslotsBound sys 3 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hcommit : sys.fri.commitPowBits ≤ width) (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : 32 ≤ width) {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width) A}
    {Q Qs : ℕ} (hadv : adv.QueryBound Q) (hadvS : adv.QueryBoundOn IsSqueezeQ Qs)
    (attempt : A → BAttemptPruned Goldilocks GoldilocksExt3 D) :
    prob (fun out l =>
        (∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            batchTensorPrunedSpongeAccepts s₀ starkModel sys f (attempt out.1) = true) ∧
          BatchCoveredPruned B.toBounds (attempt out.1) ∧
          ¬ GoodValidUSys s₀ starkModel sys T (569 / 1024) B.toBounds l (attempt out.1))
      (batchExperimentTensorStarkPrunedSponge s₀ starkModel sys B.toBounds adv attempt) [] ≤
      (Qs + B.shards * shardQueriesPrunedSponge sys B.toBounds 32 : ℕ) *
          ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) +
        3 * ((Q + B.shards * shardQueriesPrunedSponge sys B.toBounds 32 : ℕ) : ℝ) ^ 2 /
          (2 * Fintype.card D) := by
  obtain ⟨hC, hZ, hB, hG, hN, hNp⟩ := Admissible.numericOk_sound hnum
  obtain ⟨hfixed, hheightOk, hplain⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
  exact knowledge_tensorSys_all_sq s₀ starkModel sys T (569 / 1024) B.toBounds hplain
    Fp3Model.two_ne_zero hfixed hheightOk (by rw [hbl]; exact htwo.trans (by decide)) hshards1 hN
    (Fp3Model.natCast_inj_le hNp) (by omega) (by norm_num) (by norm_num) (by rw [hbl]; norm_num)
    (L := 5) (by rw [hbl]; norm_num) (by positivity) hfslots hslots hcommit hquery hwidth
    (fun v hs => rbrSound_pcsTensorJointJ_v6_569 sys hbl hqn hqpow htwo v hs)
    (roundErrJ1O_le_128 sys B.toBounds hB hG hC hZ (by omega)) (by positivity) hnf hadv hadvS
    attempt

/-- **Every member that opens to the proof is a witness, at `FriParams.compact400KBBalanced` over
`GoldilocksExt3`, for a system without fixed columns**: the probability that the one-shard
variable-arity verifier of `sys` accepts a batch within the bounds while the final log is not
`GoodValidUSysMulti` at `θ = 77 / 256` is at most
`(Qs + S · shardQ) · ((3 / 4) / 2 ^ 128 + 1 / 2 ^ 150) + 3 (Q + S · shardQ) ^ 2 / (2 |D|)`,
`S = 1`. -/
theorem knowledge_tensorSysMulti_compact400KBBalanced_all_sq (s₀ : D)
    (sys : System Goldilocks D) (T : FixedTrace Goldilocks) (B : BatchBounds)
    (hfri : sys.fri = FriParams.compact400KBBalanced) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 B sys = true) (hshards1 : B.shards = 1)
    (htwo : sys.maxLogDegree + 4 ≤ 32)
    (hnf : ∀ ci, sys.preprocessedIndices.getD ci none = none)
    (hfslots : fslotsBound sys 3 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hwidth : 32 ≤ width) {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width) A}
    {Q Qs : ℕ} (hadv : adv.QueryBound Q) (hadvS : adv.QueryBoundOn IsSqueezeQ Qs)
    (attempt : A → BAttemptPruned Goldilocks GoldilocksExt3 D) :
    have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
    prob (fun out l =>
        (∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            batchTensorMultiArityPrunedSpongeAccepts s₀ starkModel sys f (attempt out.1) =
              true) ∧
          BatchCoveredPruned B.toBounds (attempt out.1) ∧
          ¬ GoodValidUSysMulti s₀ starkModel sys T (77 / 256) B.toBounds l (attempt out.1))
      (batchExperimentTensorMultiStarkPrunedSponge s₀ starkModel sys hcap B.toBounds adv
        attempt) [] ≤
      (Qs + B.shards * shardQueriesPrunedSponge sys B.toBounds 32 : ℕ) *
          ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) +
        3 * ((Q + B.shards * shardQueriesPrunedSponge sys B.toBounds 32 : ℕ) : ℝ) ^ 2 /
          (2 * Fintype.card D) := by
  intro hcap
  obtain ⟨hC, hZ, hB, hG, hN, hNp⟩ := Admissible.numericOk_sound hnum
  obtain ⟨hfixed, hheightOk, hplain⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
  have hlb : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
  exact knowledge_tensorSysMulti_all_sq s₀ starkModel sys T (77 / 256) hcap B.toBounds hplain
    Fp3Model.two_ne_zero hfixed hheightOk (by rw [hlb]; exact htwo.trans (by decide)) hshards1 hN
    (Fp3Model.natCast_inj_le hNp) (by omega) (by norm_num) (by norm_num) (by rw [hlb]; norm_num)
    (L := 8) (by rw [hlb]; norm_num) (by positivity) hfslots hslots
    (by rw [hfri]; exact Nat.zero_le _)
    (by rw [hfri]; dsimp only [FriParams.compact400KBBalanced]; omega) hwidth
    (fun v hs => rbrSound_pcsTensorMultiJointJ_compact400KBBalanced sys hfri hcap v hs)
    (roundErrJ1O_le_128_of sys B.toBounds 8 hB hG hC hZ
      (sepBound_of_le (m := 28) (by omega) (by norm_num [Goldilocks.order])))
    (by positivity) hnf hadv hadvS attempt

/-- **Every member that opens to the proof is a witness, at `FriParams.ultraCompact400KBZk` over
`GoldilocksExt3`, for a system without fixed columns**: the probability that the one-shard
variable-arity verifier of `sys` accepts a batch within the bounds while the final log is not
`GoodValidUSysMulti` at `θ = 37 / 128` is at most
`(Qs + S · shardQ) · ((3 / 4) / 2 ^ 128 + 1 / 2 ^ 150) + 3 (Q + S · shardQ) ^ 2 / (2 |D|)`,
`S = 1`. -/
theorem knowledge_tensorSysMulti_ultraCompact400KBZk_all_sq (s₀ : D)
    (sys : System Goldilocks D) (T : FixedTrace Goldilocks) (B : BatchBounds)
    (hfri : sys.fri = FriParams.ultraCompact400KBZk) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 10 B sys = true) (hshards1 : B.shards = 1)
    (htwo : sys.maxLogDegree + 4 ≤ 31)
    (hnf : ∀ ci, sys.preprocessedIndices.getD ci none = none)
    (hfslots : fslotsBound sys 3 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hwidth : 32 ≤ width) {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width) A}
    {Q Qs : ℕ} (hadv : adv.QueryBound Q) (hadvS : adv.QueryBoundOn IsSqueezeQ Qs)
    (attempt : A → BAttemptPruned Goldilocks GoldilocksExt3 D) :
    have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
    prob (fun out l =>
        (∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            batchTensorMultiArityPrunedSpongeAccepts s₀ starkModel sys f (attempt out.1) =
              true) ∧
          BatchCoveredPruned B.toBounds (attempt out.1) ∧
          ¬ GoodValidUSysMulti s₀ starkModel sys T (37 / 128) B.toBounds l (attempt out.1))
      (batchExperimentTensorMultiStarkPrunedSponge s₀ starkModel sys hcap B.toBounds adv
        attempt) [] ≤
      (Qs + B.shards * shardQueriesPrunedSponge sys B.toBounds 32 : ℕ) *
          ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) +
        3 * ((Q + B.shards * shardQueriesPrunedSponge sys B.toBounds 32 : ℕ) : ℝ) ^ 2 /
          (2 * Fintype.card D) := by
  intro hcap
  obtain ⟨hC, hZ, hB, hG, hN, hNp⟩ := Admissible.numericOk_sound hnum
  obtain ⟨hfixed, hheightOk, hplain⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
  have hlb : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
  exact knowledge_tensorSysMulti_all_sq s₀ starkModel sys T (37 / 128) hcap B.toBounds hplain
    Fp3Model.two_ne_zero hfixed hheightOk (by rw [hlb]; exact htwo.trans (by decide)) hshards1 hN
    (Fp3Model.natCast_inj_le hNp) (by omega) (by norm_num) (by norm_num) (by rw [hlb]; norm_num)
    (L := 10) (by rw [hlb]; norm_num) (by positivity) hfslots hslots
    (by rw [hfri]; exact Nat.zero_le _)
    (by rw [hfri]; dsimp only [FriParams.ultraCompact400KBZk]; omega) hwidth
    (fun v hs => rbrSound_pcsTensorMultiJointJ_ultraCompact400KBZk sys hfri hcap htwo v hs)
    (roundErrJ1O_le_128_of sys B.toBounds 10 hB hG hC hZ
      (sepBound_of_le (m := 27) (by omega) (by norm_num [Goldilocks.order])))
    (by positivity) hnf hadv hadvS attempt

/-- **Every member that opens to the proof is a witness, at `FriParams.compact400KBFast` over
`GoldilocksExt3`, for a system without fixed columns**: the probability that the one-shard
variable-arity verifier of `sys` accepts a batch within the bounds while the final log is not
`GoodValidUSysMulti` at `θ = 79 / 256` is at most
`(Qs + S · shardQ) · ((3 / 4) / 2 ^ 128 + 1 / 2 ^ 150) + 3 (Q + S · shardQ) ^ 2 / (2 |D|)`,
`S = 1`. -/
theorem knowledge_tensorSysMulti_compact400KBFast_all_sq (s₀ : D)
    (sys : System Goldilocks D) (T : FixedTrace Goldilocks) (B : BatchBounds)
    (hfri : sys.fri = FriParams.compact400KBFast) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 B sys = true) (hshards1 : B.shards = 1)
    (htwo : sys.maxLogDegree + 4 ≤ 32)
    (hnf : ∀ ci, sys.preprocessedIndices.getD ci none = none)
    (hfslots : fslotsBound sys 3 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hwidth : 32 ≤ width) {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width) A}
    {Q Qs : ℕ} (hadv : adv.QueryBound Q) (hadvS : adv.QueryBoundOn IsSqueezeQ Qs)
    (attempt : A → BAttemptPruned Goldilocks GoldilocksExt3 D) :
    have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
    prob (fun out l =>
        (∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            batchTensorMultiArityPrunedSpongeAccepts s₀ starkModel sys f (attempt out.1) =
              true) ∧
          BatchCoveredPruned B.toBounds (attempt out.1) ∧
          ¬ GoodValidUSysMulti s₀ starkModel sys T (79 / 256) B.toBounds l (attempt out.1))
      (batchExperimentTensorMultiStarkPrunedSponge s₀ starkModel sys hcap B.toBounds adv
        attempt) [] ≤
      (Qs + B.shards * shardQueriesPrunedSponge sys B.toBounds 32 : ℕ) *
          ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) +
        3 * ((Q + B.shards * shardQueriesPrunedSponge sys B.toBounds 32 : ℕ) : ℝ) ^ 2 /
          (2 * Fintype.card D) := by
  intro hcap
  obtain ⟨hC, hZ, hB, hG, hN, hNp⟩ := Admissible.numericOk_sound hnum
  obtain ⟨hfixed, hheightOk, hplain⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
  have hlb : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
  exact knowledge_tensorSysMulti_all_sq s₀ starkModel sys T (79 / 256) hcap B.toBounds hplain
    Fp3Model.two_ne_zero hfixed hheightOk (by rw [hlb]; exact htwo.trans (by decide)) hshards1 hN
    (Fp3Model.natCast_inj_le hNp) (by omega) (by norm_num) (by norm_num) (by rw [hlb]; norm_num)
    (L := 8) (by rw [hlb]; norm_num) (by positivity) hfslots hslots
    (by rw [hfri]; exact Nat.zero_le _)
    (by rw [hfri]; dsimp only [FriParams.compact400KBFast]; omega) hwidth
    (fun v hs => rbrSound_pcsTensorMultiJointJ_compact400KBFast sys hfri hcap v hs)
    (roundErrJ1O_le_128_of sys B.toBounds 8 hB hG hC hZ
      (sepBound_of_le (m := 28) (by omega) (by norm_num [Goldilocks.order])))
    (by positivity) hnf hadv hadvS attempt

end Cryptix.CertiFRI.P3.GoldilocksExt3

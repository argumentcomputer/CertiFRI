import CryptixProofs.CertiFRI.P3.VerifyBytesUnpinnedMultiBase
import CryptixProofs.CertiFRI.P3.VerifyBytesUnpinnedImportedField
import CryptixProofs.CertiFRI.P3.VerifyBytesUnpinnedExtractPlain
import CryptixProofs.CertiFRI.P3.GoldilocksExt3ExtractOneShardAllSys

/-!
# The `logBlowup = 5` (blowup 32) 8-ary one-shard presets

Instantiates the one-shard variable-arity soundness, extraction and base-field soundness chains
(`P3/GoldilocksExt3OneShardFieldMulti.lean`, `P3/GoldilocksExt3OneShardFieldBase.lean`,
`P3/GoldilocksExt3ExtractOneShardAllSys.lean`, `P3/VerifyBytesUnpinnedMultiKeyed.lean`,
`P3/VerifyBytesUnpinnedMultiField.lean`, `P3/VerifyBytesUnpinnedMultiBase.lean`,
`P3/VerifyBytesUnpinnedImportedField.lean`, `P3/VerifyBytesUnpinnedExtractPlain.lean`) at the
three `logBlowup = 5` terminal-hop presets (`Hmax = 31`, `Kmax = 32`):

| Preset | Queries | Query PoW | `θ` | `L` |
|---|---|---|---|---|
| `compact400KBBalancedLb5` | 45 | 28 | `109 / 512` | 12 |
| `ultraCompact400KBZkLb5` | 44 | 30 | `27 / 128` | 13 |
| `compact400KBFastLb5` | 47 | 24 | `109 / 512` | 12 |
-/

namespace Cryptix.CertiFRI.P3.GoldilocksExt3

open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark
  Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.PcsRbr OracleComp Cryptix.CertiFRI.P3.Exec

/-- **A `logBlowup = 5` one-shard variable-arity preset**: FRI parameters with `logBlowup = 5`,
no commit proof of work, query proof of work at most `32`, folding arity above two, an agreement
`θ` in the Johnson regime with list bound `L`, `1 < θ · 2 ^ 5`, separation of the stage-1 ball up
to `maxLogDegree ≤ 26`, and round errors `(3 / 4) / 2 ^ 128` of the joint opening protocol of
every supported shard (`maxLogDegree + 5 ≤ 31`). -/
structure Lb5OneShardPreset where
  fri : FriParams
  θ : ℝ
  L : ℕ
  lb : fri.logBlowup = 5
  cap : 0 < fri.maxLogArity
  qn_pos : 0 < fri.numQueries
  commitPow : fri.commitPowBits = 0
  queryPow : fri.queryPowBits ≤ 32
  arity : 1 < fri.maxLogArity
  θ_pos : 0 < θ
  θ_le_one : θ ≤ 1
  gap : (1 / 2 : ℝ) ^ 5 < θ ^ 2
  list : (θ - (1 / 2 : ℝ) ^ 5) / (θ ^ 2 - (1 / 2 : ℝ) ^ 5) < L + 1
  agree : 1 < θ * 2 ^ 5
  sep : L * L * 2 ^ 26 * 2 ^ 150 ≤ Goldilocks.order ^ 3
  rbr : ∀ {D : Type} [Inhabited D] [DecidableEq D] (sys : System Goldilocks D)
    (_ : sys.fri = fri) (hcap : 0 < sys.fri.maxLogArity)
    (_ : sys.maxLogDegree + 5 ≤ 31)
    (v : ShardView Goldilocks GoldilocksExt3 D Fp3Model)
    (hs : SupportedJ starkModel sys v),
    RbrSound ((hs.sup.paramsMulti hcap).rounds + 2)
      (grindDoomed (powBitsMulti sys.fri (scheduleOfShape sys.fri (v.shape starkModel sys)))
        (PcsRbr.doomedTensorMultiJoint (hs.sup.paramsMulti hcap).ldt
          (hs.sup.paramsMulti hcap).shift (starkTensorCoordMulti starkModel sys hs.sup hcap)
          θ (hs.sup.paramsMulti hcap).queries))
      fun _ => (3 / 4 : ℝ) / 2 ^ 128

/-- `compact400KBBalancedLb5` (`lb = 5`, `45` queries, `28`-bit query PoW) at `θ = 109 / 512`,
`L = 12`. -/
noncomputable def Lb5OneShardPreset.balancedLb5 : Lb5OneShardPreset where
  fri := FriParams.compact400KBBalancedLb5
  θ := 109 / 512
  L := 12
  lb := rfl
  cap := by decide
  qn_pos := by decide
  commitPow := rfl
  queryPow := by decide
  arity := by decide
  θ_pos := by norm_num
  θ_le_one := by norm_num
  gap := by norm_num
  list := by norm_num
  agree := by norm_num
  sep := by norm_num [Goldilocks.order]
  rbr := fun sys hfri hcap htwo v hs =>
    rbrSound_pcsTensorMultiJointJ_compact400KBBalancedLb5 sys hfri hcap htwo v hs

/-- `ultraCompact400KBZkLb5` (`lb = 5`, `44` queries, `30`-bit query PoW) at `θ = 27 / 128`,
`L = 13`. -/
noncomputable def Lb5OneShardPreset.ultraZkLb5 : Lb5OneShardPreset where
  fri := FriParams.ultraCompact400KBZkLb5
  θ := 27 / 128
  L := 13
  lb := rfl
  cap := by decide
  qn_pos := by decide
  commitPow := rfl
  queryPow := by decide
  arity := by decide
  θ_pos := by norm_num
  θ_le_one := by norm_num
  gap := by norm_num
  list := by norm_num
  agree := by norm_num
  sep := by norm_num [Goldilocks.order]
  rbr := fun sys hfri hcap htwo v hs =>
    rbrSound_pcsTensorMultiJointJ_ultraCompact400KBZkLb5 sys hfri hcap htwo v hs

/-- `compact400KBFastLb5` (`lb = 5`, `47` queries, `24`-bit query PoW) at `θ = 109 / 512`,
`L = 12`. -/
noncomputable def Lb5OneShardPreset.fastLb5 : Lb5OneShardPreset where
  fri := FriParams.compact400KBFastLb5
  θ := 109 / 512
  L := 12
  lb := rfl
  cap := by decide
  qn_pos := by decide
  commitPow := rfl
  queryPow := by decide
  arity := by decide
  θ_pos := by norm_num
  θ_le_one := by norm_num
  gap := by norm_num
  list := by norm_num
  agree := by norm_num
  sep := by norm_num [Goldilocks.order]
  rbr := fun sys hfri hcap htwo v hs =>
    rbrSound_pcsTensorMultiJointJ_compact400KBFastLb5 sys hfri hcap htwo v hs

/-- A profile with the FRI parameters of a `logBlowup = 5` preset folds with variable arity. -/
theorem Lb5OneShardPreset.multiArity (pr : Lb5OneShardPreset) {P : Profile} (hfri : P.fri = pr.fri) :
    P.multiArity = true := by
  rw [Profile.multiArity, hfri]
  exact decide_eq_true pr.arity

section Ideal

variable {D : Type} [Inhabited D] [DecidableEq D] [Fintype D] [Nonempty D]
  {fslots slots width : ℕ}

theorem soundness_tensorFixedMulti_lb5_checked_sq (pr : Lb5OneShardPreset) (s₀ : D)
    (sys : System Goldilocks D) (T : FixedTrace Goldilocks) (B : BatchBounds)
    (hfri : sys.fri = pr.fri) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 pr.L B sys = true)
    (hkey : oneShardBalanceKeyOk Goldilocks.order B sys = true)
    (hT : fixedTraceOk sys T = true) (hshards1 : B.shards = 1)
    (htwo : sys.maxLogDegree + 5 ≤ 31)
    (hfslots : fslotsBound sys 3 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hwidth : 32 ≤ width) {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width) A}
    {Q Qs : ℕ} (hadv : adv.QueryBound Q) (hadvS : adv.QueryBoundOn IsSqueezeQ Qs)
    (attempt : A → D × BAttemptPruned Goldilocks GoldilocksExt3 D) :
    have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; exact pr.cap
    prob (fun out l =>
        ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            tensorFixedMultiAccepts s₀ starkModel sys T f (attempt out.1) = true ∧
            BatchCoveredPruned B.toBounds (attempt out.1).2 ∧
            statementOk sys (preambleClaims (attempt out.1).2.preamble)
              (attempt out.1).2.preamble.messages = true ∧
            ¬ OneShardStatementHolds starkModel sys T B (attempt out.1).2.preamble)
      (batchExperimentTensorMultiFixed s₀ starkModel sys T hcap B.toBounds adv attempt) [] ≤
      (Qs + B.shards * shardQueriesPrunedSponge sys B.toBounds 32 : ℕ) * ((3 / 4 : ℝ) / 2 ^ 128) +
        3 * ((Q + B.shards * shardQueriesPrunedSponge sys B.toBounds 32 +
          fixedRootQueries starkModel sys T : ℕ) : ℝ) ^ 2 / (2 * Fintype.card D) := by
  intro hcap
  obtain ⟨hC, hZ, hB, hG, hN, hNp⟩ := Admissible.numericOk_sound hnum
  obtain ⟨hfixed, hheightOk, hplain⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
  have := fp3Model_charP
  have hlb : sys.fri.logBlowup = 5 := by rw [hfri, pr.lb]
  exact soundness_tensorFixedMulti_sq s₀ starkModel sys T pr.θ hcap B hplain
    Fp3Model.two_ne_zero hfixed hheightOk (by rw [hlb]; exact htwo.trans (by decide)) hshards1 hN
    (Fp3Model.natCast_inj_le hNp) (by omega) pr.θ_pos pr.θ_le_one (by rw [hlb]; exact pr.gap)
    (L := pr.L) (by rw [hlb]; exact pr.list) (by positivity) hfslots hslots
    (by rw [hfri, pr.commitPow]; exact Nat.zero_le _)
    (by rw [hfri]; have := pr.queryPow; omega) hwidth
    (fun d v hs => pr.rbr (sys.withFixedCommit d) hfri hcap htwo v hs)
    (roundErrJ1_le_128 sys B.toBounds pr.L hB hG hC hZ) (by positivity) hkey hT hadv hadvS attempt

theorem soundness_tensorFixedMultiField_lb5_checked_sq (pr : Lb5OneShardPreset) (s₀ : D)
    (sys : System Goldilocks D) (T : FixedTrace Goldilocks) (B : BatchBounds)
    (hfri : sys.fri = pr.fri) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 pr.L B sys = true)
    (hT : fixedTraceOk sys T = true) (hshards1 : B.shards = 1)
    (htwo : sys.maxLogDegree + 5 ≤ 31)
    (hfslots : fslotsBound sys 3 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hwidth : 32 ≤ width) {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width) A}
    {Q Qs : ℕ} (hadv : adv.QueryBound Q) (hadvS : adv.QueryBoundOn IsSqueezeQ Qs)
    (attempt : A → D × BAttemptPruned Goldilocks GoldilocksExt3 D) :
    have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; exact pr.cap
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
  have hlb : sys.fri.logBlowup = 5 := by rw [hfri, pr.lb]
  exact soundness_tensorFixedMultiField_sq s₀ starkModel sys T pr.θ hcap B hplain
    Fp3Model.two_ne_zero hfixed hheightOk (by rw [hlb]; exact htwo.trans (by decide)) hshards1 hN
    (Fp3Model.natCast_inj_le hNp) (by omega) pr.θ_pos pr.θ_le_one (by rw [hlb]; exact pr.gap)
    (L := pr.L) (by rw [hlb]; exact pr.list) (by positivity) hfslots hslots
    (by rw [hfri, pr.commitPow]; exact Nat.zero_le _)
    (by rw [hfri]; have := pr.queryPow; omega) hwidth
    (fun d v hs => pr.rbr (sys.withFixedCommit d) hfri hcap htwo v hs)
    (roundErrJ1_le_128 sys B.toBounds pr.L hB hG hC hZ) (by positivity) hT hadv hadvS attempt

theorem soundness_verifyBatchTensorMultiArityPrunedSpongeJ1_lb5_checked_sq
    (pr : Lb5OneShardPreset) (s₀ : D) (sys : System Goldilocks D) (B : BatchBounds)
    (hfri : sys.fri = pr.fri) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 pr.L B sys = true) (hshards1 : B.shards = 1)
    (htwo : sys.maxLogDegree + 5 ≤ 31)
    (hfslots : fslotsBound sys 3 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hwidth : 32 ≤ width) {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width) A}
    {Q Qs : ℕ} (hadv : adv.QueryBound Q) (hadvS : adv.QueryBoundOn IsSqueezeQ Qs)
    (attempt : A → BAttemptPruned Goldilocks GoldilocksExt3 D) :
    have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; exact pr.cap
    prob (fun out l =>
        ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            batchTensorMultiArityPrunedSpongeAccepts s₀ starkModel sys f (attempt out.1) = true ∧
            BatchCoveredPruned B.toBounds (attempt out.1) ∧
            BatchViolatesOrUnbalancedTensorPrunedSpongeJ1 s₀ starkModel sys pr.θ l f
              (attempt out.1))
      (batchExperimentTensorMultiStarkPrunedSponge s₀ starkModel sys hcap B.toBounds adv
        attempt) [] ≤
      (Qs + B.shards * shardQueriesPrunedSponge sys B.toBounds 32 : ℕ) * ((3 / 4 : ℝ) / 2 ^ 128) +
        3 * ((Q + B.shards * shardQueriesPrunedSponge sys B.toBounds 32 : ℕ) : ℝ) ^ 2 /
          (2 * Fintype.card D) := by
  intro hcap
  obtain ⟨hC, hZ, hB, hG, hN, hNp⟩ := Admissible.numericOk_sound hnum
  obtain ⟨hfixed, hheightOk, hplain⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
  have hlb : sys.fri.logBlowup = 5 := by rw [hfri, pr.lb]
  exact soundness_verifyBatchTensorMultiArityPrunedSpongeJ1_sq s₀ starkModel sys hcap pr.θ
    B.toBounds hplain Fp3Model.two_ne_zero hfixed hheightOk (by rw [hlb]; exact htwo.trans (by decide)) hshards1 hN
    (Fp3Model.natCast_inj_le hNp) (by omega) pr.θ_pos pr.θ_le_one (by rw [hlb]; exact pr.gap)
    (L := pr.L) (by rw [hlb]; exact pr.list) (by positivity) hfslots hslots
    (by rw [hfri, pr.commitPow]; exact Nat.zero_le _)
    (by rw [hfri]; have := pr.queryPow; omega) hwidth
    (fun v hs => pr.rbr sys hfri hcap htwo v hs)
    (roundErrJ1_le_128 sys B.toBounds pr.L hB hG hC hZ) (by positivity) hadv hadvS attempt

theorem soundness_tensorFixedMultiFieldBase_lb5_checked_sqWith
    {qlog : Stark.Circuit Goldilocks → ℕ} (pr : Lb5OneShardPreset) (s₀ : D)
    (sys : System Goldilocks D) (T : FixedTrace Goldilocks) (B : BatchBounds)
    (hfri : sys.fri = pr.fri) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 pr.L B sys = true)
    (hT : fixedTraceOk sys T = true) (hshards1 : B.shards = 1)
    (htwo : sys.maxLogDegree + 5 ≤ 31)
    (hfslots : fslotsBound sys 3 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hwidth : 32 ≤ width) {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width) A}
    {Q Qs : ℕ} (hadv : adv.QueryBound Q) (hadvS : adv.QueryBoundOn IsSqueezeQ Qs)
    (attempt : A → D × BAttemptPruned Goldilocks GoldilocksExt3 D) :
    have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; exact pr.cap
    prob (fun out l =>
        ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            tensorFixedMultiAcceptsWith (qlog := qlog) s₀ starkModel sys T f (attempt out.1) = true ∧
            BatchCoveredPruned B.toBounds (attempt out.1).2 ∧
            ¬ OneShardStatementHoldsFieldBase starkModel sys T B (attempt out.1).2.preamble)
      (batchExperimentTensorMultiFixed s₀ starkModel sys T hcap B.toBounds adv attempt) [] ≤
      (Qs + B.shards * shardQueriesPrunedSponge sys B.toBounds 32 : ℕ) * ((3 / 4 : ℝ) / 2 ^ 128) +
        3 * ((Q + B.shards * shardQueriesPrunedSponge sys B.toBounds 32 +
          fixedRootQueries starkModel sys T : ℕ) : ℝ) ^ 2 / (2 * Fintype.card D) := by
  intro hcap
  obtain ⟨hC, hZ, hB, hG, hN, hNp⟩ := Admissible.numericOk_sound hnum
  obtain ⟨hfixed, hheightOk, hplain⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
  have hlb : sys.fri.logBlowup = 5 := by rw [hfri, pr.lb]
  exact (soundness_tensorFixedMultiFieldBase_sqWith (qlog := qlog)) s₀ starkModel sys T pr.θ
    hcap B hplain Fp3Model.two_ne_zero hfixed hheightOk (by rw [hlb]; exact htwo.trans (by decide)) hshards1 hN
    (Fp3Model.natCast_inj_le hNp) (by omega) pr.θ_pos pr.θ_le_one (by rw [hlb]; exact pr.gap)
    (L := pr.L) (by rw [hlb]; exact pr.list) (by positivity) hfslots hslots
    (by rw [hfri, pr.commitPow]; exact Nat.zero_le _)
    (by rw [hfri]; have := pr.queryPow; omega) hwidth
    (fun d v hs => pr.rbr (sys.withFixedCommit d) hfri hcap htwo v hs)
    (roundErrJ1_le_128 sys B.toBounds pr.L hB hG hC hZ) (by positivity) hT hadv hadvS attempt

theorem knowledge_tensorFixedMulti_lb5_all_sq (pr : Lb5OneShardPreset) (s₀ : D)
    (sys : System Goldilocks D) (T : FixedTrace Goldilocks) (B : BatchBounds)
    (hfri : sys.fri = pr.fri) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 pr.L B sys = true)
    (hT : fixedTraceOk sys T = true) (hshards1 : B.shards = 1)
    (htwo : sys.maxLogDegree + 5 ≤ 31)
    (hfslots : fslotsBound sys 3 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hwidth : 32 ≤ width) {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width) A}
    {Q Qs : ℕ} (hadv : adv.QueryBound Q) (hadvS : adv.QueryBoundOn IsSqueezeQ Qs)
    (attempt : A → D × BAttemptPruned Goldilocks GoldilocksExt3 D) :
    have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; exact pr.cap
    prob (fun out l =>
        (∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            tensorFixedMultiAccepts s₀ starkModel sys T f (attempt out.1) = true) ∧
          BatchCoveredPruned B.toBounds (attempt out.1).2 ∧
          ¬ GoodValidUMulti s₀ starkModel sys T pr.θ B.toBounds l (attempt out.1))
      (batchExperimentTensorMultiFixed s₀ starkModel sys T hcap B.toBounds adv attempt) [] ≤
      (Qs + B.shards * shardQueriesPrunedSponge sys B.toBounds 32 : ℕ) *
          ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) +
        3 * ((Q + B.shards * shardQueriesPrunedSponge sys B.toBounds 32 +
          fixedRootQueries starkModel sys T : ℕ) : ℝ) ^ 2 / (2 * Fintype.card D) := by
  intro hcap
  obtain ⟨hC, hZ, hB, hG, hN, hNp⟩ := Admissible.numericOk_sound hnum
  obtain ⟨hfixed, hheightOk, hplain⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
  have hlb : sys.fri.logBlowup = 5 := by rw [hfri, pr.lb]
  exact knowledge_tensorFixedMulti_all_sq s₀ starkModel sys T hcap pr.θ
    B.toBounds hplain Fp3Model.two_ne_zero hfixed hheightOk (by rw [hlb]; exact htwo.trans (by decide)) hshards1 hN
    (Fp3Model.natCast_inj_le hNp) (by omega) pr.θ_pos pr.θ_le_one (by rw [hlb]; exact pr.gap)
    (L := pr.L) (by rw [hlb]; exact pr.list) (by positivity) hfslots hslots
    (by rw [hfri, pr.commitPow]; exact Nat.zero_le _)
    (by rw [hfri]; have := pr.queryPow; omega) hwidth
    (fun d v hs => pr.rbr (sys.withFixedCommit d) hfri hcap htwo v hs)
    (roundErrJ1O_le_128_of sys B.toBounds pr.L hB hG hC hZ
      (sepBound_of_le (m := 26) (by omega) pr.sep))
    (by positivity) hT hadv hadvS attempt

theorem knowledge_tensorSysMulti_lb5_all_sq (pr : Lb5OneShardPreset) (s₀ : D)
    (sys : System Goldilocks D) (T : FixedTrace Goldilocks) (B : BatchBounds)
    (hfri : sys.fri = pr.fri) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 pr.L B sys = true) (hshards1 : B.shards = 1)
    (htwo : sys.maxLogDegree + 5 ≤ 31)
    (hnf : ∀ ci, sys.preprocessedIndices.getD ci none = none)
    (hfslots : fslotsBound sys 3 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hwidth : 32 ≤ width) {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width) A}
    {Q Qs : ℕ} (hadv : adv.QueryBound Q) (hadvS : adv.QueryBoundOn IsSqueezeQ Qs)
    (attempt : A → BAttemptPruned Goldilocks GoldilocksExt3 D) :
    have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; exact pr.cap
    prob (fun out l =>
        (∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            batchTensorMultiArityPrunedSpongeAccepts s₀ starkModel sys f (attempt out.1) =
              true) ∧
          BatchCoveredPruned B.toBounds (attempt out.1) ∧
          ¬ GoodValidUSysMulti s₀ starkModel sys T pr.θ B.toBounds l (attempt out.1))
      (batchExperimentTensorMultiStarkPrunedSponge s₀ starkModel sys hcap B.toBounds adv
        attempt) [] ≤
      (Qs + B.shards * shardQueriesPrunedSponge sys B.toBounds 32 : ℕ) *
          ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) +
        3 * ((Q + B.shards * shardQueriesPrunedSponge sys B.toBounds 32 : ℕ) : ℝ) ^ 2 /
          (2 * Fintype.card D) := by
  intro hcap
  obtain ⟨hC, hZ, hB, hG, hN, hNp⟩ := Admissible.numericOk_sound hnum
  obtain ⟨hfixed, hheightOk, hplain⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
  have hlb : sys.fri.logBlowup = 5 := by rw [hfri, pr.lb]
  exact knowledge_tensorSysMulti_all_sq s₀ starkModel sys T pr.θ hcap B.toBounds hplain
    Fp3Model.two_ne_zero hfixed hheightOk (by rw [hlb]; exact htwo.trans (by decide)) hshards1 hN
    (Fp3Model.natCast_inj_le hNp) (by omega) pr.θ_pos pr.θ_le_one (by rw [hlb]; exact pr.gap)
    (L := pr.L) (by rw [hlb]; exact pr.list) (by positivity) hfslots hslots
    (by rw [hfri, pr.commitPow]; exact Nat.zero_le _)
    (by rw [hfri]; have := pr.queryPow; omega) hwidth
    (fun v hs => pr.rbr sys hfri hcap htwo v hs)
    (roundErrJ1O_le_128_of sys B.toBounds pr.L hB hG hC hZ
      (sepBound_of_le (m := 26) (by omega) pr.sep))
    (by positivity) hnf hadv hadvS attempt

end Ideal

end Cryptix.CertiFRI.P3.GoldilocksExt3

namespace Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiKeyed

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Encoding ByteOracle ByteLink ByteLinkHybrid ByteLinkSoundness Cryptix.CertiFRI.P3.Wire GoldilocksExt3
  ByteLinkPinnedFixed ByteLinkUnpinnedFixed VerifyBytesPinnedKeyed VerifyBytesPinnedNoFixed
  UnpinnedWalk

theorem verifyBytes_oneShard_soundness_lb5_keyed (pr : Lb5OneShardPreset) {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hshards1 : P.bounds.shards = 1) (hfri : P.fri = pr.fri)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 pr.L P.bounds sys = true)
    (hkey : oneShardBalanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ OneShardStatementHolds starkModel sys T P.bounds
                (batchOf (output out.1.2).2.2).preamble)
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, batchOf (output p.2).2.2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              ((((NT + Q) + (NT + N) : ℕ) : ℝ) * (((NT + Q) + (NT + N) : ℕ) - 1) +
                  ((NT + Q) + (NT + N) : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) *
                  (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2 :=
  verifyBytesUnpinnedMulti_keyed_of_ideal (Key.wireOk_spec hw) hck hks
    (pr.multiArity hfri) (by rw [hfri]; exact pr.cap) hnum hstmt s₀
    fun hf _ _ _ _ hadv hadvS attempt =>
      soundness_tensorFixedMulti_lb5_checked_sq pr s₀ sys T P.bounds
        (hf.trans hfri) hadm hnum hkey hT hshards1
        (by rw [Key.toSystem_maxLogDegree hks, hf, hfri, pr.lb]; decide) (le_max_right _ _)
        le_rfl (by norm_num) hadv hadvS attempt

theorem verifyBytes_oneShard_soundness_lb5_keyed_field (pr : Lb5OneShardPreset) {P : Profile}
    {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hshards1 : P.bounds.shards = 1) (hfri : P.fri = pr.fri)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 pr.L P.bounds sys = true)
    (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ OneShardStatementHoldsField starkModel sys T P.bounds
                (batchOf (output out.1.2).2.2).preamble)
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, batchOf (output p.2).2.2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              ((((NT + Q) + (NT + N) : ℕ) : ℝ) * (((NT + Q) + (NT + N) : ℕ) - 1) +
                  ((NT + Q) + (NT + N) : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) *
                  (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2 :=
  verifyBytesUnpinnedMulti_keyed_field_of_ideal (Key.wireOk_spec hw) hck hks
    (pr.multiArity hfri) (by rw [hfri]; exact pr.cap) hnum s₀
    fun hf _ _ _ _ hadv hadvS attempt =>
      soundness_tensorFixedMultiField_lb5_checked_sq pr s₀ sys T P.bounds (hf.trans hfri) hadm
        hnum hT hshards1
        (by rw [Key.toSystem_maxLogDegree hks, hf, hfri, pr.lb]; decide) (le_max_right _ _)
        le_rfl (by norm_num) hadv hadvS attempt

theorem verifyBytes_oneShard_soundness_lb5_keyed_plain_field (pr : Lb5OneShardPreset) {P : Profile}
    {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hshards1 : P.bounds.shards = 1) (hfri : P.fri = pr.fri)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 pr.L P.bounds sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlain starkModel sys T P.bounds
                (batchOf (output out.1.2).2.2).preamble)
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, batchOf (output p.2).2.2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              ((((NT + Q) + (NT + N) : ℕ) : ℝ) * (((NT + Q) + (NT + N) : ℕ) - 1) +
                  ((NT + Q) + (NT + N) : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) *
                  (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2 := by
  obtain ⟨verifyM, hcomp, hbound⟩ := verifyBytes_oneShard_soundness_lb5_keyed_field pr hw hck
    hks hT hshards1 hfri hadm hnum s₀
  have hdec := decodeKey_keyWith (Key.wireOk_spec hw) hck
  have hsys := keyWith_toSystem hks
  exact ⟨verifyM, hcomp, fun A adv Q hadv output =>
    (prob_mono (fun _ _ hE => ⟨hE.1, fun hS => hE.2 (hE.1.elim fun _ hG =>
      OneShardStatementHoldsField.plain hS hplainC hT
        (heights_of_verifyBytesOfM (pr.multiArity hfri) hdec hsys hG.2))⟩)
      _ _).trans (hbound A adv Q hadv output)⟩

theorem verifyBytes_oneShard_soundness_lb5_noFixed_field (pr : Lb5OneShardPreset) {P : Profile}
    {k : Key} {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true) (hshards1 : P.bounds.shards = 1)
    (hfri : P.fri = pr.fri) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 pr.L P.bounds sys = true)
    (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fun G b => P.batchCheckOf k sys G b) N verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesOf G (encodeKey k) (output out.1).1 (output out.1).2.1
                  (output out.1).2.2 = true) ∧
              ¬ OneShardStatementHoldsField starkModel sys (emptyTrace sys) P.bounds
                (batchOf (output out.1).2.2).preamble)
            (byteExperiment verifyM (adv (encodeKey k)) fun a => batchOf (output a).2.2)
              [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              (((Q + N : ℕ) : ℝ) * ((Q + N : ℕ) - 1) + (Q + N : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * (Q + N) : ℕ) : ℝ) * (((c * (Q + N) : ℕ) : ℝ) + 1) / 2 :=
  verifyBytesUnpinnedMulti_noFixed_field_of_ideal hw hck hks hnf hshards1
    (pr.multiArity hfri) (by rw [hfri]; exact pr.cap) hnum s₀
    fun hf _ _ _ _ hadv hadvS attempt =>
      soundness_verifyBatchTensorMultiArityPrunedSpongeJ1_lb5_checked_sq pr s₀ sys P.bounds
        (hf.trans hfri) hadm hnum hshards1
        (by rw [Key.toSystem_maxLogDegree hks, hf, hfri, pr.lb]; decide) (le_max_right _ _)
        le_rfl (by norm_num) hadv hadvS attempt

theorem verifyBytes_oneShard_soundness_lb5_noFixed_plain_field (pr : Lb5OneShardPreset)
    {P : Profile} {k : Key} {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true) (hshards1 : P.bounds.shards = 1)
    (hfri : P.fri = pr.fri) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 pr.L P.bounds sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fun G b => P.batchCheckOf k sys G b) N verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesOf G (encodeKey k) (output out.1).1 (output out.1).2.1
                  (output out.1).2.2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlain starkModel sys (emptyTrace sys) P.bounds
                (batchOf (output out.1).2.2).preamble)
            (byteExperiment verifyM (adv (encodeKey k)) fun a => batchOf (output a).2.2)
              [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              (((Q + N : ℕ) : ℝ) * ((Q + N : ℕ) - 1) + (Q + N : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * (Q + N) : ℕ) : ℝ) * (((c * (Q + N) : ℕ) : ℝ) + 1) / 2 := by
  obtain ⟨verifyM, hcomp, hbound⟩ := verifyBytes_oneShard_soundness_lb5_noFixed_field pr hw hck
    hks hnf hshards1 hfri hadm hnum s₀
  have hdec : decodeKey (encodeKey k) = some k := decodeKey_encodeKey k (Key.wireOk_spec hw) hck
  have hT := VerifyBytesUnpinnedNoFixed.fixedTraceOk_emptyTrace_of_toSystem hw hks hnf
  refine ⟨verifyM, hcomp, fun A adv Q hadv output =>
    (prob_mono (fun out _ hE => ⟨hE.1, fun hS => hE.2 ?_⟩) _ _).trans
      (hbound A adv Q hadv output)⟩
  obtain ⟨G, -, hacc⟩ := hE.1
  obtain ⟨-, key', sys', -, -, b, hk', hs', -, -, -, hb, -, hchk, -⟩ :=
    Profile.verifyBytesOf_batchCheck hacc
  rw [hdec] at hk'
  cases hk'
  rw [hks] at hs'
  cases hs'
  have hbo : batchOf (output out.1).2.2 = b := by simp [batchOf, hb]
  rw [hbo] at hS ⊢
  exact OneShardStatementHoldsField.plain hS hplainC hT
    (heights_of_batchCheckOfM (pr.multiArity hfri) hchk)

end Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiKeyed

namespace Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiBase

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Encoding ByteOracle ByteLink ByteLinkHybrid ByteLinkSoundness Cryptix.CertiFRI.P3.Wire GoldilocksExt3
  ByteLinkPinnedFixed ByteLinkUnpinnedFixed VerifyBytesPinnedKeyed VerifyBytesPinnedNoFixed
  UnpinnedWalk VerifyBytesUnpinnedNoFixed VerifyBytesUnpinnedMultiKeyed VerifyBytesUnpinnedBase

theorem verifyBytes_oneShard_soundness_lb5_keyed_field_baseWith
    {qlog : Stark.Circuit Goldilocks → ℕ} (pr : Lb5OneShardPreset) {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hshards1 : P.bounds.shards = 1) (hfri : P.fri = pr.fri)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 pr.L P.bounds sys = true)
    (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckOfWith (qlog := qlog) P k₀ sys T) (NT + N)
        verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesOfWith (qlog := qlog) G (encodeKey (keyWith k₀ out.1.1))
                  (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ OneShardStatementHoldsFieldBase starkModel sys T P.bounds
                (batchOf (output out.1.2).2.2).preamble)
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, batchOf (output p.2).2.2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              ((((NT + Q) + (NT + N) : ℕ) : ℝ) * (((NT + Q) + (NT + N) : ℕ) - 1) +
                  ((NT + Q) + (NT + N) : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) *
                  (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2 :=
  (verifyBytesUnpinnedMulti_keyed_good_of_idealWith (qlog := qlog))
    (fun pre => OneShardStatementHoldsFieldBase starkModel sys T P.bounds pre)
    (Key.wireOk_spec hw) hck hks (pr.multiArity hfri) (by rw [hfri]; exact pr.cap)
    hnum s₀
    fun hf _ _ _ _ hadv hadvS attempt =>
      (soundness_tensorFixedMultiFieldBase_lb5_checked_sqWith (qlog := qlog)) pr s₀ sys T P.bounds
        (hf.trans hfri) hadm hnum hT hshards1
        (by rw [Key.toSystem_maxLogDegree hks, hf, hfri, pr.lb]; decide) (le_max_right _ _)
        le_rfl (by norm_num) hadv hadvS attempt

theorem verifyBytes_oneShard_soundness_lb5_keyed_plain_field_baseWith
    {qlog : Stark.Circuit Goldilocks → ℕ} (pr : Lb5OneShardPreset) {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hshards1 : P.bounds.shards = 1) (hfri : P.fri = pr.fri)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 pr.L P.bounds sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckOfWith (qlog := qlog) P k₀ sys T) (NT + N)
        verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesOfWith (qlog := qlog) G (encodeKey (keyWith k₀ out.1.1))
                  (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlainBase starkModel sys T Goldilocks.toZMod P.bounds
                (batchOf (output out.1.2).2.2).preamble)
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, batchOf (output p.2).2.2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              ((((NT + Q) + (NT + N) : ℕ) : ℝ) * (((NT + Q) + (NT + N) : ℕ) - 1) +
                  ((NT + Q) + (NT + N) : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) *
                  (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2 := by
  obtain ⟨verifyM, hcomp, hbound⟩ :=
    (verifyBytes_oneShard_soundness_lb5_keyed_field_baseWith (qlog := qlog)) pr hw hck
      hks hT hshards1 hfri hadm hnum s₀
  have hdec := decodeKey_keyWith (Key.wireOk_spec hw) hck
  have hsys := keyWith_toSystem hks
  exact ⟨verifyM, hcomp, fun A adv Q hadv output =>
    (prob_mono (fun _ _ hE => ⟨hE.1, fun hS => hE.2 (hE.1.elim fun _ hG =>
      (oneShardStatementHoldsFieldPlainBase_of_verifyBytesOfMWith (qlog := qlog)) hshards1
        (pr.multiArity hfri) hdec hsys hT hplainC hG.2 hS)⟩)
      _ _).trans (hbound A adv Q hadv output)⟩

end Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiBase

namespace Cryptix.CertiFRI.P3.VerifyBytesUnpinnedBase

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Encoding ByteOracle ByteLink ByteLinkHybrid ByteLinkSoundness Cryptix.CertiFRI.P3.Wire GoldilocksExt3
  ByteLinkPinnedFixed ByteLinkUnpinnedFixed VerifyBytesPinnedKeyed VerifyBytesPinnedNoFixed
  UnpinnedWalk VerifyBytesUnpinnedNoFixed VerifyBytesUnpinnedMultiKeyed

theorem verifyBytes_oneShard_soundness_lb5_imported_plain_field_baseWith
    {qlog : Stark.Circuit Goldilocks → ℕ} (pr : Lb5OneShardPreset) {P : Profile}
    {vkBytes : ByteArray} {k : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hdec : decodeKey vkBytes = some k) (hw : k.wireOk = true) (hck : k.check = true)
    (hks : k.toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hroot : k.preprocessedCommit = some #[FixedKeygen.fixedRoot sys T])
    (hshards1 : P.bounds.shards = 1) (hfri : P.fri = pr.fri)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 pr.L P.bounds sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    keyWith k (FixedKeygen.fixedRoot sys T) = k ∧
    (keygenBytes k sys T).run keyedDigest = encodeKey k ∧
    (∀ {A Att : Type} (verifyM : Att → OracleComp ByteAns Bool)
        (adv : ByteArray → OracleComp ByteAns A) (attempt : Digest × A → Att)
        (out : (Digest × A) × Bool) (l : Log ByteAns),
      Outcome (byteExperiment verifyM (keyedAdversary k sys T adv) attempt) [] out l →
      (∀ x y, l.dlookup x = some y → keyedDigest x = y) → keyWith k out.1.1 = k) ∧
    (∀ (G : DomainSep.KeyedInput → Digest) (claimsBytes messagesBytes proofBytes : ByteArray),
      P.verifyBytesOfWith (qlog := qlog) G vkBytes claimsBytes messagesBytes proofBytes =
        P.verifyBytesOfWith (qlog := qlog) G (encodeKey k) claimsBytes messagesBytes proofBytes) ∧
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckOfWith (qlog := qlog) P k sys T) (NT + N)
        verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesOfWith (qlog := qlog) G (encodeKey (keyWith k out.1.1))
                  (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlainBase starkModel sys T Goldilocks.toZMod P.bounds
                (batchOf (output out.1.2).2.2).preamble)
            (byteExperiment verifyM (keyedAdversary k sys T adv)
              fun p => (p.1, batchOf (output p.2).2.2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              ((((NT + Q) + (NT + N) : ℕ) : ℝ) * (((NT + Q) + (NT + N) : ℕ) - 1) +
                  ((NT + Q) + (NT + N) : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) *
                  (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2 := by
  have hkd : keyWith k (FixedKeygen.fixedRoot sys T) = k := keyWith_eq_self hroot
  have hsys := toSystem_keyWith hks hroot
  have hck' : (keyWith k default).check = true := by
    rw [keyWith_check k default (FixedKeygen.fixedRoot sys T), hkd]
    exact hck
  have hdec' : decodeKey (encodeKey k) = some k := decodeKey_encodeKey k (Key.wireOk_spec hw) hck
  refine ⟨hkd, ?_, fun verifyM adv attempt out l hout hG => ?_, fun G c m p =>
    (verifyBytesOf_congr_keyWith (qlog := qlog)) (hdec.trans hdec'.symm) c m p, ?_⟩
  · rw [FixedKeygenEq.run_keygenBytes, hkd]
  · rw [FixedKeygenEq.keyedExperiment_root_eq_fixedRoot k sys T hout hG, hkd]
  · exact
      VerifyBytesUnpinnedMultiBase.verifyBytes_oneShard_soundness_lb5_keyed_plain_field_baseWith
        (qlog := qlog) pr (sys := sys.withFixedCommit default) hw hck' (hsys default) hT
        hshards1 hfri hadm hnum hplainC s₀

end Cryptix.CertiFRI.P3.VerifyBytesUnpinnedBase

namespace Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Encoding ByteOracle ByteLink ByteLinkHybrid ByteLinkSoundness Cryptix.CertiFRI.P3.Wire GoldilocksExt3
  ByteLinkPinnedFixed ByteLinkUnpinnedFixed VerifyBytesPinnedKeyed VerifyBytesPinnedNoFixed
  UnpinnedWalk VerifyBytesUnpinnedKeyed VerifyBytesUnpinnedMultiKeyed
open Polynomial

theorem verifyBytes_oneShard_knowledge_lb5_keyed_field (pr : Lb5OneShardPreset) {P : Profile}
    {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hshards1 : P.bounds.shards = 1) (hfri : P.fri = pr.fri)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 pr.L P.bounds sys = true)
    (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ ExtractedFieldValidBytesU k₀ sys T P.bounds pr.θ l out.1.1
                (batchOf (output out.1.2).2.2))
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, batchOf (output p.2).2.2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) +
              3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              ((((NT + Q) + (NT + N) : ℕ) : ℝ) * (((NT + Q) + (NT + N) : ℕ) - 1) +
                  ((NT + Q) + (NT + N) : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) *
                  (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2 :=
  verifyBytesUnpinnedMulti_knowledge_keyed_field_of_ideal (Key.wireOk_spec hw) hck hks
    (pr.multiArity hfri) (by rw [hfri]; exact pr.cap) (by rw [hfri]; exact pr.qn_pos) hnum s₀
    fun hf _ _ _ _ hadv hadvS attempt =>
      knowledge_tensorFixedMulti_lb5_all_sq pr s₀ sys T P.bounds
        (hf.trans hfri) hadm hnum hT hshards1
        (by rw [Key.toSystem_maxLogDegree hks, hf, hfri, pr.lb]; decide) (le_max_right _ _) le_rfl
        (by norm_num) hadv hadvS attempt

theorem verifyBytes_oneShard_knowledge_lb5_keyed_plain_field (pr : Lb5OneShardPreset) {P : Profile}
    {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hshards1 : P.bounds.shards = 1) (hfri : P.fri = pr.fri)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 pr.L P.bounds sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ ExtractedFieldPlainValidBytesU k₀ sys T P.bounds pr.θ l out.1.1
                (batchOf (output out.1.2).2.2))
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, batchOf (output p.2).2.2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) +
              3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              ((((NT + Q) + (NT + N) : ℕ) : ℝ) * (((NT + Q) + (NT + N) : ℕ) - 1) +
                  ((NT + Q) + (NT + N) : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) *
                  (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2 := by
  obtain ⟨verifyM, hcomp, hbound⟩ := verifyBytes_oneShard_knowledge_lb5_keyed_field pr hw hck hks
    hT hshards1 hfri hadm hnum s₀
  have hdec := decodeKey_keyWith (Key.wireOk_spec hw) hck
  have hsys := keyWith_toSystem hks
  exact ⟨verifyM, hcomp, fun A adv Q hadv output =>
    (prob_mono (fun _ _ hE => ⟨hE.1, fun hv => hE.2 (hE.1.elim fun _ hG =>
      ⟨hv.1.plain hplainC hT (heights_of_verifyBytesOfM (pr.multiArity hfri) hdec hsys hG.2), hv.2⟩)⟩)
      _ _).trans (hbound A adv Q hadv output)⟩

theorem verifyBytes_oneShard_knowledge_lb5_noFixed_field (pr : Lb5OneShardPreset) {P : Profile}
    {k : Key} {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true) (hshards1 : P.bounds.shards = 1)
    (hfri : P.fri = pr.fri) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 pr.L P.bounds sys = true)
    (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fun G b => P.batchCheckOf k sys G b) N verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesOf G (encodeKey k) (output out.1).1 (output out.1).2.1
                  (output out.1).2.2 = true) ∧
              ¬ ExtractedFieldValidBytesK k sys (emptyTrace sys) P.bounds pr.θ l
                (batchOf (output out.1).2.2))
            (byteExperiment verifyM (adv (encodeKey k)) fun a => batchOf (output a).2.2)
              [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) +
              3 * ((c * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              (((Q + N : ℕ) : ℝ) * ((Q + N : ℕ) - 1) + (Q + N : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * (Q + N) : ℕ) : ℝ) * (((c * (Q + N) : ℕ) : ℝ) + 1) / 2 :=
  verifyBytesUnpinnedMulti_knowledge_noFixed_field_of_ideal hw hck hks
    (pr.multiArity hfri) (by rw [hfri]; exact pr.cap) (by rw [hfri]; exact pr.qn_pos) hnum s₀
    fun hf _ _ _ _ hadv hadvS attempt =>
      knowledge_tensorSysMulti_lb5_all_sq pr s₀ sys (emptyTrace sys)
        P.bounds (hf.trans hfri) hadm hnum hshards1
        (by rw [Key.toSystem_maxLogDegree hks, hf, hfri, pr.lb]; decide)
        (preprocessedIndices_getD_eq_none hnf)
        (le_max_right _ _) le_rfl (by norm_num) hadv hadvS attempt

theorem verifyBytes_oneShard_knowledge_lb5_noFixed_plain_field (pr : Lb5OneShardPreset)
    {P : Profile} {k : Key} {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true) (hshards1 : P.bounds.shards = 1)
    (hfri : P.fri = pr.fri) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 pr.L P.bounds sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fun G b => P.batchCheckOf k sys G b) N verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesOf G (encodeKey k) (output out.1).1 (output out.1).2.1
                  (output out.1).2.2 = true) ∧
              ¬ ExtractedFieldPlainValidBytesK k sys (emptyTrace sys) P.bounds pr.θ l
                (batchOf (output out.1).2.2))
            (byteExperiment verifyM (adv (encodeKey k)) fun a => batchOf (output a).2.2)
              [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) +
              3 * ((c * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              (((Q + N : ℕ) : ℝ) * ((Q + N : ℕ) - 1) + (Q + N : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * (Q + N) : ℕ) : ℝ) * (((c * (Q + N) : ℕ) : ℝ) + 1) / 2 := by
  obtain ⟨verifyM, hcomp, hbound⟩ := verifyBytes_oneShard_knowledge_lb5_noFixed_field pr hw hck
    hks hnf hshards1 hfri hadm hnum s₀
  have hdec : decodeKey (encodeKey k) = some k := decodeKey_encodeKey k (Key.wireOk_spec hw) hck
  have hT := VerifyBytesUnpinnedNoFixed.fixedTraceOk_emptyTrace_of_toSystem hw hks hnf
  refine ⟨verifyM, hcomp, fun A adv Q hadv output =>
    (prob_mono (fun out _ hE => ⟨hE.1, fun hv => hE.2 ?_⟩) _ _).trans
      (hbound A adv Q hadv output)⟩
  obtain ⟨G, -, hacc⟩ := hE.1
  obtain ⟨-, key', sys', -, -, b, hk', hs', -, -, -, hb, -, hchk, -⟩ :=
    Profile.verifyBytesOf_batchCheck hacc
  rw [hdec] at hk'
  cases hk'
  rw [hks] at hs'
  cases hs'
  have hbo : batchOf (output out.1).2.2 = b := by simp [batchOf, hb]
  rw [hbo] at hv ⊢
  exact ⟨hv.1.plain hplainC hT (heights_of_batchCheckOfM (pr.multiArity hfri) hchk), hv.2⟩

end Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract

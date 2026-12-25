import CryptixProofs.CertiFRI.P3.GoldilocksExt3ZkPresets
import CryptixProofs.CertiFRI.P3.GoldilocksExt3FixedZkBase

/-!
# The hiding presets as one parameter

The three 8-ary hiding presets of Endpoint 1 differ only in their FRI parameters, the agreement
`θ` of the Johnson regime, the Johnson list bound `L` and the joint opening bound at that `θ`:

| preset | queries | query PoW | `θ` | `L` |
|---|---|---|---|---|
| `ultraCompact400KBZk` | 55 | 30 | `37/128` | 10 |
| `compact400KBBalanced` | 58 | 28 | `77/256` | 8 |
| `compact400KBFast` | 62 | 24 | `79/256` | 8 |

All three have blowup `2 ^ 4`, no commit proof of work and folding arity above two. `ZkPreset`
carries these data with the numeric facts the ideal theorems use: `0 < θ ≤ 1`,
`2 ^ (-4) < θ ^ 2` (beyond the unique-decoding radius, within the Johnson regime), the Johnson
list bound `(θ - 2 ^ (-4)) / (θ ^ 2 - 2 ^ (-4)) < L + 1`, `1 < θ · 2 ^ 4` (more agreement points
than the degree bound, which ties the hiding ball to the committed base-field words), and the
round errors `(3 / 4) / 2 ^ 128` of the joint opening protocol of every supported hiding shard at
agreement `θ`, for first domains within the two-adic subgroup.

The ideal theorems of this file are those of `P3/GoldilocksExt3ZkPresets.lean` and
`P3/GoldilocksExt3FixedZkBase.lean` for any `ZkPreset`, with the round error bound
`roundErrJ1Zk_le_128` at the list bound `L` of the preset:

* `soundness_verifyBatchTensorMultiArityPrunedSpongeJ1Zk_preset_closed_sq`,
  `soundness_verifyTensorMultiArityPrunedSpongeJ1Zk_preset_closed_sq`: one-shard batches and single
  proofs, constraints and lookup balance;
* `soundness_fixedZkBase_preset_sq`, `soundness_fixedZkSingleBase_preset_sq`: keys generated from
  fixed traces, with base-field tuples (`OneShardStatementHoldsFieldFixedBaseZk`).

Each is bounded by
`(Qs + S · shardQ) · (3 / 4) / 2 ^ 128 + 3 (Q + S · shardQ [+ N_T]) ^ 2 / (2 |D|)`.
-/

namespace Cryptix.CertiFRI.P3.GoldilocksExt3

open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark
  Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.PcsRbr OracleComp Cryptix.CertiFRI.P3.Exec

/-- **A hiding preset**: FRI parameters with `1 ≤ logBlowup ≤ 30`, no commit proof of work, query
proof of work at most `32` and folding arity above two; an agreement `θ` in the Johnson regime
with list bound `L` and `1 < θ · 2 ^ lb`; and round errors `(3 / 4) / 2 ^ 128` of the joint
opening protocol of every supported hiding shard at agreement `θ`, for systems with these FRI
parameters whose doubled traces stay within `2 ^ 31`. -/
structure ZkPreset where
  /-- The FRI parameters. -/
  fri : FriParams
  /-- The agreement of the Johnson regime. -/
  θ : ℝ
  /-- The Johnson list bound. -/
  L : ℕ
  lb_pos : 1 ≤ fri.logBlowup
  lb_le : fri.logBlowup ≤ 30
  commitPow : fri.commitPowBits = 0
  queryPow : fri.queryPowBits ≤ 32
  arity : 1 < fri.maxLogArity
  θ_pos : 0 < θ
  θ_le_one : θ ≤ 1
  gap : (1 / 2 : ℝ) ^ fri.logBlowup < θ ^ 2
  list : (θ - (1 / 2 : ℝ) ^ fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ fri.logBlowup) < L + 1
  agree : 1 < θ * 2 ^ fri.logBlowup
  rbr : ∀ {D : Type} (sys : System Goldilocks D) (_ : sys.fri = fri)
    (hcap : 0 < sys.fri.maxLogArity) (_ : sys.maxLogDegree + 1 + fri.logBlowup ≤ 31)
    (prm : HidingParams) (v : ShardView Goldilocks GoldilocksExt3 D Fp3Model)
    (hs : SupportedZk starkModel sys prm v),
    RbrSound ((hs.paramsMulti hcap).rounds + 2)
      (grindDoomed (powBitsMulti sys.fri (scheduleOfShape sys.fri (v.shapeZk starkModel sys prm)))
        (PcsRbr.doomedTensorMultiJoint (hs.paramsMulti hcap).ldt (hs.paramsMulti hcap).shift
          (starkTensorCoordMultiZk starkModel sys prm hs hcap) θ (hs.paramsMulti hcap).queries))
      fun _ => (3 / 4 : ℝ) / 2 ^ 128

/-- `ultraCompact400KBZk` at `θ = 37 / 128`, `L = 10`. -/
noncomputable def ZkPreset.ultra : ZkPreset where
  fri := FriParams.ultraCompact400KBZk
  θ := 37 / 128
  L := 10
  lb_pos := by decide
  lb_le := by decide
  commitPow := rfl
  queryPow := by decide
  arity := by decide
  θ_pos := by norm_num
  θ_le_one := by norm_num
  gap := by norm_num [FriParams.ultraCompact400KBZk]
  list := by norm_num [FriParams.ultraCompact400KBZk]
  agree := by norm_num [FriParams.ultraCompact400KBZk]
  rbr := fun sys hfri hcap htwo prm v hs =>
    rbrSound_pcsTensorMultiJointJZk_ultraCompact400KBZk sys hfri hcap htwo prm v hs

/-- `compact400KBBalanced` at `θ = 77 / 256`, `L = 8`. -/
noncomputable def ZkPreset.balanced : ZkPreset where
  fri := FriParams.compact400KBBalanced
  θ := 77 / 256
  L := 8
  lb_pos := by decide
  lb_le := by decide
  commitPow := rfl
  queryPow := by decide
  arity := by decide
  θ_pos := by norm_num
  θ_le_one := by norm_num
  gap := by norm_num [FriParams.compact400KBBalanced]
  list := by norm_num [FriParams.compact400KBBalanced]
  agree := by norm_num [FriParams.compact400KBBalanced]
  rbr := fun sys hfri hcap htwo prm v hs =>
    rbrSound_pcsTensorMultiJointJZk_compact400KBBalanced sys hfri hcap (htwo.trans (by norm_num))
      prm v hs

/-- `compact400KBFast` at `θ = 79 / 256`, `L = 8`. -/
noncomputable def ZkPreset.fast : ZkPreset where
  fri := FriParams.compact400KBFast
  θ := 79 / 256
  L := 8
  lb_pos := by decide
  lb_le := by decide
  commitPow := rfl
  queryPow := by decide
  arity := by decide
  θ_pos := by norm_num
  θ_le_one := by norm_num
  gap := by norm_num [FriParams.compact400KBFast]
  list := by norm_num [FriParams.compact400KBFast]
  agree := by norm_num [FriParams.compact400KBFast]
  rbr := fun sys hfri hcap htwo prm v hs =>
    rbrSound_pcsTensorMultiJointJZk_compact400KBFast sys hfri hcap (htwo.trans (by norm_num))
      prm v hs

/-- `ultraCompact400KBZkLb5` (`lb = 5`, `44` queries, `30`-bit query PoW) at `θ = 27 / 128`,
`L = 13`. -/
noncomputable def ZkPreset.ultraLb5 : ZkPreset where
  fri := FriParams.ultraCompact400KBZkLb5
  θ := 27 / 128
  L := 13
  lb_pos := by decide
  lb_le := by decide
  commitPow := rfl
  queryPow := by decide
  arity := by decide
  θ_pos := by norm_num
  θ_le_one := by norm_num
  gap := by norm_num [FriParams.ultraCompact400KBZkLb5]
  list := by norm_num [FriParams.ultraCompact400KBZkLb5]
  agree := by norm_num [FriParams.ultraCompact400KBZkLb5]
  rbr := fun sys hfri hcap htwo prm v hs =>
    rbrSound_pcsTensorMultiJointJZk_ultraCompact400KBZkLb5 sys hfri hcap htwo prm v hs

/-- `compact400KBBalancedLb5` (`lb = 5`, `45` queries, `28`-bit query PoW) at `θ = 109 / 512`,
`L = 12`. -/
noncomputable def ZkPreset.balancedLb5 : ZkPreset where
  fri := FriParams.compact400KBBalancedLb5
  θ := 109 / 512
  L := 12
  lb_pos := by decide
  lb_le := by decide
  commitPow := rfl
  queryPow := by decide
  arity := by decide
  θ_pos := by norm_num
  θ_le_one := by norm_num
  gap := by norm_num [FriParams.compact400KBBalancedLb5]
  list := by norm_num [FriParams.compact400KBBalancedLb5]
  agree := by norm_num [FriParams.compact400KBBalancedLb5]
  rbr := fun sys hfri hcap htwo prm v hs =>
    rbrSound_pcsTensorMultiJointJZk_compact400KBBalancedLb5 sys hfri hcap htwo prm v hs

/-- `compact400KBFastLb5` (`lb = 5`, `47` queries, `24`-bit query PoW) at `θ = 109 / 512`,
`L = 12`. -/
noncomputable def ZkPreset.fastLb5 : ZkPreset where
  fri := FriParams.compact400KBFastLb5
  θ := 109 / 512
  L := 12
  lb_pos := by decide
  lb_le := by decide
  commitPow := rfl
  queryPow := by decide
  arity := by decide
  θ_pos := by norm_num
  θ_le_one := by norm_num
  gap := by norm_num [FriParams.compact400KBFastLb5]
  list := by norm_num [FriParams.compact400KBFastLb5]
  agree := by norm_num [FriParams.compact400KBFastLb5]
  rbr := fun sys hfri hcap htwo prm v hs =>
    rbrSound_pcsTensorMultiJointJZk_compact400KBFastLb5 sys hfri hcap htwo prm v hs

/-- A profile with the FRI parameters of a preset folds with variable arity. -/
theorem ZkPreset.multiArity (pr : ZkPreset) {P : Profile} (hfri : P.fri = pr.fri) :
    P.multiArity = true := by
  rw [Profile.multiArity, hfri]
  exact decide_eq_true pr.arity

/-- For a system with the FRI parameters of a preset and `maxLogDegree + 1 + lb ≤ 31`, the first
domain of every trace doubled for hiding, with its blowup, is within the two-adic subgroup of
Goldilocks, and `1 < θ · 2 ^ lb`. -/
theorem ZkPreset.heights (pr : ZkPreset) {D : Type} {sys : System Goldilocks D}
    (hfri : sys.fri = pr.fri) (htwo : sys.maxLogDegree + 1 + pr.fri.logBlowup ≤ 31) :
    sys.maxLogDegree + 1 + sys.fri.logBlowup ≤ TwoAdicOps.twoAdicity (F := Goldilocks) ∧
      1 < pr.θ * 2 ^ sys.fri.logBlowup := by
  rw [hfri]
  refine ⟨?_, pr.agree⟩
  show sys.maxLogDegree + 1 + pr.fri.logBlowup ≤ 32
  omega

section Ideal

variable {D S : Type} [Inhabited D] [DecidableEq D] [Fintype D] [Nonempty D]
  {fslots slots width : ℕ} (B : Bounds)

/-- **One-shard soundness of the hiding batch verifier with lookup balance at a preset, charging
the squeeze queries**: `soundness_verifyBatchTensorMultiArityPrunedSpongeJ1Zk_closed_sq` at the
agreement, list bound and opening bound of the preset. -/
theorem soundness_verifyBatchTensorMultiArityPrunedSpongeJ1Zk_preset_closed_sq
    (pr : ZkPreset) (s₀ : D) (sys : System Goldilocks D) (hfri : sys.fri = pr.fri)
    (prm : HidingParams) {sw : ℕ} (ι : S → Vector Fp3Model sw)
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk) (htwo : sys.maxLogDegree + 1 + pr.fri.logBlowup ≤ 31)
    (hshards1 : B.shards = 1) {N : ℕ} (hN : BoundsLE sys B N) (hNp : N < Goldilocks.order)
    (hB : 4 * 2 ^ 128 * (pr.L * (2 * itemBound sys B)) ≤ 3 * Goldilocks.order ^ 3)
    (hG : 4 * 2 ^ 128 * (pr.L * (2 * itemBound sys B * lenBound sys B)) ≤ 3 * Goldilocks.order ^ 3)
    (hC : 4 * 2 ^ 128 * (pr.L * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (pr.L * zetaBoundZkMasked sys + cosetBoundZk sys) ≤
      3 * Goldilocks.order ^ 3)
    (hfslots : 32 ≤ fslots) (hslots : pr.fri.numQueries + 1 ≤ slots) (hwidth : 32 ≤ width)
    (hcap : 0 < sys.fri.maxLogArity) {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width) A}
    {Q Qs : ℕ} (hadv : adv.QueryBound Q) (hadvS : adv.QueryBoundOn IsSqueezeQ Qs)
    (attempt : A → BAttemptPrunedZk Goldilocks GoldilocksExt3 D S) :
    prob (fun out l =>
        ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            batchTensorMultiArityPrunedSpongeAcceptsZk s₀ starkModel sys prm ι f (attempt out.1) =
              true ∧
            BatchCoveredZk B (attempt out.1) ∧
            BatchViolatesOrUnbalancedTensorPrunedSpongeJ1Zk s₀ starkModel sys prm pr.θ sw l f
              (attempt out.1))
      (batchExperimentTensorMultiStarkPrunedSpongeZk s₀ starkModel sys prm ι hcap B adv attempt)
        [] ≤
      (Qs + B.shards * shardQueriesPrunedSponge sys B 32 : ℕ) * ((3 / 4 : ℝ) / 2 ^ 128) +
        3 * ((Q + B.shards * shardQueriesPrunedSponge sys B 32 : ℕ) : ℝ) ^ 2 /
          (2 * Fintype.card D) := by
  exact soundness_verifyBatchTensorMultiArityPrunedSpongeJ1Zk_closed_sq s₀ starkModel sys prm ι
    hcap pr.θ B hplain
    Fp3Model.two_ne_zero hfixed hheightOk (by rw [hfri]; exact htwo.trans (by decide)) hshards1
    hN (Fp3Model.natCast_inj_le hNp) pr.θ_pos pr.θ_le_one (by rw [hfri]; exact pr.gap)
    (L := pr.L) (by rw [hfri]; exact pr.list) (by positivity) hfslots
    (by rw [hfri]; exact hslots) (by rw [hfri, pr.commitPow]; exact Nat.zero_le _)
    (by rw [hfri]; exact pr.queryPow.trans hwidth) hwidth
    (fun v hs => pr.rbr sys hfri hcap htwo prm v hs)
    (roundErrJ1Zk_le_128 sys B pr.L hB hG hC hZ) (by positivity) hadv hadvS attempt

/-- **Soundness of the hiding single-proof verifier with lookup balance at a preset, charging the
squeeze queries.** -/
theorem soundness_verifyTensorMultiArityPrunedSpongeJ1Zk_preset_closed_sq (pr : ZkPreset) (s₀ : D)
    (sys : System Goldilocks D) (hfri : sys.fri = pr.fri)
    (prm : HidingParams) {sw : ℕ} (ι : S → Vector Fp3Model sw)
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk) (htwo : sys.maxLogDegree + 1 + pr.fri.logBlowup ≤ 31)
    {N : ℕ} (hN : BoundsLE sys B N) (hNp : N < Goldilocks.order)
    (hB : 4 * 2 ^ 128 * (pr.L * (2 * itemBound sys B)) ≤ 3 * Goldilocks.order ^ 3)
    (hG : 4 * 2 ^ 128 * (pr.L * (2 * itemBound sys B * lenBound sys B)) ≤ 3 * Goldilocks.order ^ 3)
    (hC : 4 * 2 ^ 128 * (pr.L * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (pr.L * zetaBoundZkMasked sys + cosetBoundZk sys) ≤
      3 * Goldilocks.order ^ 3)
    (hfslots : 32 ≤ fslots) (hslots : pr.fri.numQueries + 1 ≤ slots) (hwidth : 32 ≤ width)
    (hcap : 0 < sys.fri.maxLogArity) {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width) A}
    {Q Qs : ℕ} (hadv : adv.QueryBound Q) (hadvS : adv.QueryBoundOn IsSqueezeQ Qs)
    (attempt : A → SAttemptPrunedZk Goldilocks GoldilocksExt3 D S) :
    prob (fun out l =>
        ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            verifyTensorMultiArityPrunedSpongeAcceptsZk s₀ starkModel sys prm ι f
              (attempt out.1) = true ∧
            SingleCoveredZk B (attempt out.1) ∧
            SingleViolatesOrUnbalancedTensorPrunedSpongeJ1Zk s₀ starkModel sys prm pr.θ sw l f
              (attempt out.1))
      (experimentTensorMultiStarkPrunedSpongeZk s₀ starkModel sys prm ι hcap B adv attempt)
        [] ≤
      (Qs + shardQueriesPrunedSponge sys B 32 : ℕ) * ((3 / 4 : ℝ) / 2 ^ 128) +
        3 * ((Q + shardQueriesPrunedSponge sys B 32 : ℕ) : ℝ) ^ 2 /
          (2 * Fintype.card D) := by
  exact soundness_verifyTensorMultiArityPrunedSpongeJ1Zk_closed_sq s₀ starkModel sys prm ι
    hcap pr.θ B hplain
    Fp3Model.two_ne_zero hfixed hheightOk (by rw [hfri]; exact htwo.trans (by decide))
    hN (Fp3Model.natCast_inj_le hNp) pr.θ_pos pr.θ_le_one (by rw [hfri]; exact pr.gap)
    (L := pr.L) (by rw [hfri]; exact pr.list) (by positivity) hfslots
    (by rw [hfri]; exact hslots) (by rw [hfri, pr.commitPow]; exact Nat.zero_le _)
    (by rw [hfri]; exact pr.queryPow.trans hwidth) hwidth
    (fun v hs => pr.rbr sys hfri hcap htwo prm v hs)
    (roundErrJ1Zk_le_128 sys B pr.L hB hG hC hZ) (by positivity) hadv hadvS attempt

/-- **The one-shard hiding batch verifier at a preset for a key generated from the fixed traces
`T`, with base-field tuples, charging the squeeze queries.** -/
theorem soundness_fixedZkBase_preset_sq (pr : ZkPreset) (s₀ : D) (sys : System Goldilocks D)
    (hfri : sys.fri = pr.fri) (prm : HidingParams) {sw : ℕ} (ι : S → Vector Fp3Model sw)
    (T : FixedTrace Goldilocks) (σ : ℕ → ℕ → Vector Fp3Model sw)
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk) (htwo : sys.maxLogDegree + 1 + pr.fri.logBlowup ≤ 31)
    (hshards1 : B.shards = 1) {N : ℕ} (hN : BoundsLE sys B N) (hNp : N < Goldilocks.order)
    (hB : 4 * 2 ^ 128 * (pr.L * (2 * itemBound sys B)) ≤ 3 * Goldilocks.order ^ 3)
    (hG : 4 * 2 ^ 128 * (pr.L * (2 * itemBound sys B * lenBound sys B)) ≤ 3 * Goldilocks.order ^ 3)
    (hC : 4 * 2 ^ 128 * (pr.L * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (pr.L * zetaBoundZkMasked sys + cosetBoundZk sys) ≤
      3 * Goldilocks.order ^ 3)
    (hT : fixedTraceOkZk sys T = true)
    (hfslots : 32 ≤ fslots) (hslots : pr.fri.numQueries + 1 ≤ slots) (hwidth : 32 ≤ width)
    (hcap : 0 < sys.fri.maxLogArity) {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width) A}
    {Q Qs : ℕ} (hadv : adv.QueryBound Q) (hadvS : adv.QueryBoundOn IsSqueezeQ Qs)
    (attempt : A → D × BAttemptPrunedZk Goldilocks GoldilocksExt3 D S) :
    prob (fun out l =>
        ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            tensorFixedAcceptsZk s₀ starkModel sys prm ι T σ f (attempt out.1) = true ∧
            BatchCoveredZk B (attempt out.1).2 ∧
            ¬ OneShardStatementHoldsFieldFixedBaseZk starkModel sys T (attempt out.1).2.preamble)
      (batchExperimentFixedZk s₀ starkModel sys prm ι hcap T σ B adv attempt) [] ≤
      (Qs + B.shards * shardQueriesPrunedSponge sys B 32 : ℕ) * ((3 / 4 : ℝ) / 2 ^ 128) +
        3 * ((Q + B.shards * shardQueriesPrunedSponge sys B 32 +
          fixedRootQueriesZk starkModel sys T : ℕ) : ℝ) ^ 2 / (2 * Fintype.card D) := by
  exact soundness_fixedZkBase_sq s₀ starkModel sys prm ι hcap T σ pr.θ B hplain
    Fp3Model.two_ne_zero hfixed hheightOk (by rw [hfri]; exact htwo.trans (by decide)) hshards1
    hN (Fp3Model.natCast_inj_le hNp) pr.θ_pos pr.θ_le_one (by rw [hfri]; exact pr.gap)
    (L := pr.L) (by rw [hfri]; exact pr.list) (by positivity) hfslots
    (by rw [hfri]; exact hslots) (by rw [hfri, pr.commitPow]; exact Nat.zero_le _)
    (by rw [hfri]; exact pr.queryPow.trans hwidth) hwidth
    (fun d v hs => pr.rbr (sys.withFixedCommit d) hfri hcap htwo prm v hs)
    (roundErrJ1Zk_le_128 sys B pr.L hB hG hC hZ) (by positivity) hT hadv hadvS attempt

/-- **The hiding single-proof verifier at a preset for a key generated from the fixed traces `T`,
with base-field tuples, charging the squeeze queries.** -/
theorem soundness_fixedZkSingleBase_preset_sq (pr : ZkPreset) (s₀ : D) (sys : System Goldilocks D)
    (hfri : sys.fri = pr.fri) (prm : HidingParams) {sw : ℕ} (ι : S → Vector Fp3Model sw)
    (T : FixedTrace Goldilocks) (σ : ℕ → ℕ → Vector Fp3Model sw)
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk) (htwo : sys.maxLogDegree + 1 + pr.fri.logBlowup ≤ 31)
    {N : ℕ} (hN : BoundsLE sys B N) (hNp : N < Goldilocks.order)
    (hB : 4 * 2 ^ 128 * (pr.L * (2 * itemBound sys B)) ≤ 3 * Goldilocks.order ^ 3)
    (hG : 4 * 2 ^ 128 * (pr.L * (2 * itemBound sys B * lenBound sys B)) ≤ 3 * Goldilocks.order ^ 3)
    (hC : 4 * 2 ^ 128 * (pr.L * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (pr.L * zetaBoundZkMasked sys + cosetBoundZk sys) ≤
      3 * Goldilocks.order ^ 3)
    (hT : fixedTraceOkZk sys T = true)
    (hfslots : 32 ≤ fslots) (hslots : pr.fri.numQueries + 1 ≤ slots) (hwidth : 32 ≤ width)
    (hcap : 0 < sys.fri.maxLogArity) {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width) A}
    {Q Qs : ℕ} (hadv : adv.QueryBound Q) (hadvS : adv.QueryBoundOn IsSqueezeQ Qs)
    (attempt : A → D × SAttemptPrunedZk Goldilocks GoldilocksExt3 D S) :
    prob (fun out l =>
        ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            singleFixedAcceptsZk s₀ starkModel sys prm ι T σ f (attempt out.1) = true ∧
            SingleCoveredZk B (attempt out.1).2 ∧
            ¬ OneShardStatementHoldsFieldFixedBaseZk starkModel sys T (attempt out.1).2.preamble)
      (experimentFixedZkSingle s₀ starkModel sys prm ι hcap T σ B adv attempt) [] ≤
      (Qs + shardQueriesPrunedSponge sys B 32 : ℕ) * ((3 / 4 : ℝ) / 2 ^ 128) +
        3 * ((Q + shardQueriesPrunedSponge sys B 32 +
          fixedRootQueriesZk starkModel sys T : ℕ) : ℝ) ^ 2 / (2 * Fintype.card D) := by
  exact soundness_fixedZkSingleBase_sq s₀ starkModel sys prm ι hcap T σ pr.θ B hplain
    Fp3Model.two_ne_zero hfixed hheightOk (by rw [hfri]; exact htwo.trans (by decide))
    hN (Fp3Model.natCast_inj_le hNp) pr.θ_pos pr.θ_le_one (by rw [hfri]; exact pr.gap)
    (L := pr.L) (by rw [hfri]; exact pr.list) (by positivity) hfslots
    (by rw [hfri]; exact hslots) (by rw [hfri, pr.commitPow]; exact Nat.zero_le _)
    (by rw [hfri]; exact pr.queryPow.trans hwidth) hwidth
    (fun d v hs => pr.rbr (sys.withFixedCommit d) hfri hcap htwo prm v hs)
    (roundErrJ1Zk_le_128 sys B pr.L hB hG hC hZ) (by positivity) hT hadv hadvS attempt

end Ideal

end Cryptix.CertiFRI.P3.GoldilocksExt3

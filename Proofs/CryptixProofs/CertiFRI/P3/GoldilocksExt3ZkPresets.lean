import CryptixProofs.CertiFRI.P3.GoldilocksExt3ZkSingleSq
import CryptixProofs.CertiFRI.P3.UnpinnedMultiFast

/-!
# Ideal-model soundness of the hiding verifiers at the other `EP1` presets

The hiding theorems of `P3/GoldilocksExt3ZkSq.lean` and `P3/GoldilocksExt3ZkSingleSq.lean`
(charging the squeeze queries) at the two other 8-ary presets with a final polynomial of `256`
coefficients and blowup `16`:

* `FriParams.compact400KBBalanced` (`58` queries, query proof of work `28`), at agreement
  `θ = 77 / 256` and Johnson list bound `L = 8`;
* `FriParams.compact400KBFast` (`62` queries, query proof of work `24`), at `θ = 79 / 256` and
  `L = 8`.

Their joint opening bounds (`rbrSound_pcsTensorMultiJoint_compact400KBBalanced_full`,
`rbrSound_pcsTensorMultiJoint_compact400KBFast_full`) hold for first domains of up to `2 ^ 32`
points, one more bit than that of `ultraCompact400KBZk`; a hiding first domain has
`2 ^ (maxLogDegree + 1 + 4)` points, so the height hypothesis is `maxLogDegree + 5 ≤ 32`, which
every hiding key satisfies with a bit to spare (`ZkKey.toSystem`, `maxLogDegree = 26`).

For each preset:

* `rbrSound_pcsTensorMultiJointJZk_<preset>`: the joint opening protocol of every supported hiding
  shard has round errors `(3 / 4) / 2 ^ 128`;
* `soundness_verifyBatchTensorMultiArityPrunedSpongeJZk_<preset>_closed_sq` and
  `…J1Zk_<preset>_closed_sq`: the batch verifier, constraints for any number of shards, and
  constraints with LogUp balance for one shard;
* `soundness_verifyTensorMultiArityPrunedSpongeJZk_<preset>_closed_sq` and
  `…J1Zk_<preset>_closed_sq`: the single-proof verifier, constraints, and constraints with LogUp
  balance;

each bounded by `(Qs + S · shardQ) · (3 / 4) / 2 ^ 128 + 3 (Q + S · shardQ) ^ 2 / (2 |D|)` for an
adversary with at most `Q` queries, `Qs` of them squeeze queries (`S = 1` for a single proof).
-/

namespace Cryptix.CertiFRI.P3.GoldilocksExt3

open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark
  Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.PcsRbr OracleComp Cryptix.CertiFRI.P3.Exec

section PcsPresets

variable {D : Type} [Inhabited D] [DecidableEq D]

omit [Inhabited D] [DecidableEq D] in
/-- **The joint opening protocol of every supported hiding shard of an
`FriParams.compact400KBBalanced` system (`θ = 77 / 256`)** has round errors
`(3 / 4) / 2 ^ 128`, when the doubled traces stay within the two-adicity
(`maxLogDegree + 5 ≤ 32`). -/
theorem rbrSound_pcsTensorMultiJointJZk_compact400KBBalanced (sys : System Goldilocks D)
    (hfri : sys.fri = FriParams.compact400KBBalanced) (hcap : 0 < sys.fri.maxLogArity)
    (htwo : sys.maxLogDegree + 5 ≤ 32) (prm : HidingParams)
    (v : ShardView Goldilocks GoldilocksExt3 D Fp3Model) (hs : SupportedZk starkModel sys prm v) :
    RbrSound ((hs.paramsMulti hcap).rounds + 2)
      (grindDoomed (powBitsMulti sys.fri (scheduleOfShape sys.fri (v.shapeZk starkModel sys prm)))
        (PcsRbr.doomedTensorMultiJoint (hs.paramsMulti hcap).ldt (hs.paramsMulti hcap).shift
          (starkTensorCoordMultiZk starkModel sys prm hs hcap) (77 / 256)
          (hs.paramsMulti hcap).queries))
      fun _ => (3 / 4 : ℝ) / 2 ^ 128 := by
  refine rbrSound_pcsTensorMultiJointJZk_of_nonempty (hcap := hcap) (by positivity) (by norm_num)
    v hs fun hne => ?_
  have hvalid := scheduleValid_scheduleOfShape hcap hne hs.final
  have hsum_eq := (scheduleValid_iff.mp hvalid).2.1
  have hlb : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
  have hmax : logMaxHeight sys.fri.logBlowup (v.shapeZk starkModel sys prm) ≤ 32 :=
    hs.height.trans (by rw [hlb]; omega)
  have hk := hs.cap
  cases sys
  dsimp only at hfri
  subst hfri
  exact rbrSound_pcsTensorMultiJoint_compact400KBBalanced_full _ _ hmax (scheduleOfShape_pos hcap)
    hsum_eq hk

omit [Inhabited D] [DecidableEq D] in
/-- **The joint opening protocol of every supported hiding shard of an
`FriParams.compact400KBFast` system (`θ = 79 / 256`)** has round errors
`(3 / 4) / 2 ^ 128`, when the doubled traces stay within the two-adicity
(`maxLogDegree + 5 ≤ 32`). -/
theorem rbrSound_pcsTensorMultiJointJZk_compact400KBFast (sys : System Goldilocks D)
    (hfri : sys.fri = FriParams.compact400KBFast) (hcap : 0 < sys.fri.maxLogArity)
    (htwo : sys.maxLogDegree + 5 ≤ 32) (prm : HidingParams)
    (v : ShardView Goldilocks GoldilocksExt3 D Fp3Model) (hs : SupportedZk starkModel sys prm v) :
    RbrSound ((hs.paramsMulti hcap).rounds + 2)
      (grindDoomed (powBitsMulti sys.fri (scheduleOfShape sys.fri (v.shapeZk starkModel sys prm)))
        (PcsRbr.doomedTensorMultiJoint (hs.paramsMulti hcap).ldt (hs.paramsMulti hcap).shift
          (starkTensorCoordMultiZk starkModel sys prm hs hcap) (79 / 256)
          (hs.paramsMulti hcap).queries))
      fun _ => (3 / 4 : ℝ) / 2 ^ 128 := by
  refine rbrSound_pcsTensorMultiJointJZk_of_nonempty (hcap := hcap) (by positivity) (by norm_num)
    v hs fun hne => ?_
  have hvalid := scheduleValid_scheduleOfShape hcap hne hs.final
  have hsum_eq := (scheduleValid_iff.mp hvalid).2.1
  have hlb : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
  have hmax : logMaxHeight sys.fri.logBlowup (v.shapeZk starkModel sys prm) ≤ 32 :=
    hs.height.trans (by rw [hlb]; omega)
  have hk := hs.cap
  cases sys
  dsimp only at hfri
  subst hfri
  exact rbrSound_pcsTensorMultiJoint_compact400KBFast_full _ _ hmax (scheduleOfShape_pos hcap)
    hsum_eq hk

end PcsPresets

section ClosedSqBalanced

variable {D S : Type} [Inhabited D] [DecidableEq D] [Fintype D] [Nonempty D]
  {fslots slots width : ℕ} (B : Bounds)

/-- **Ideal-model constraint soundness of the hiding batch verifier at `compact400KBBalanced`,
charging the squeeze queries**, for any number of circuits, active circuits and shards: at most
`(Qs + S · shardQ) · (3 / 4) / 2 ^ 128 + 3 (Q + S · shardQ) ^ 2 / (2 |D|)`. -/
theorem soundness_verifyBatchTensorMultiArityPrunedSpongeJZk_compact400KBBalanced_closed_sq
    (s₀ : D) (sys : System Goldilocks D) (hfri : sys.fri = FriParams.compact400KBBalanced)
    (prm : HidingParams) {sw : ℕ} (ι : S → Vector Fp3Model sw)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk) (htwo : sys.maxLogDegree + 5 ≤ 32) {N : ℕ}
    (hN : BoundsLE sys B N) (hNp : N < Goldilocks.order)
    (hC : 4 * 2 ^ 128 * (8 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (8 * zetaBoundZkMasked sys + cosetBoundZk sys) ≤
      3 * Goldilocks.order ^ 3)
    (hfslots : 32 ≤ fslots) (hslots : 59 ≤ slots) (hwidth : 32 ≤ width)
    (hcap : 0 < sys.fri.maxLogArity) {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width) A}
    {Q Qs : ℕ} (hadv : adv.QueryBound Q) (hadvS : adv.QueryBoundOn IsSqueezeQ Qs)
    (attempt : A → BAttemptPrunedZk Goldilocks GoldilocksExt3 D S) :
    prob (fun out l =>
        ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            batchTensorMultiArityPrunedSpongeAcceptsZk s₀ starkModel sys prm ι f
              (attempt out.1) = true ∧
            BatchCoveredZk B (attempt out.1) ∧
            BatchViolatesTensorPrunedSpongeJZk s₀ starkModel sys prm (77 / 256) sw l f
              (attempt out.1))
      (batchExperimentTensorMultiStarkPrunedSpongeZk s₀ starkModel sys prm ι hcap B adv
        attempt) [] ≤
      (Qs + B.shards * shardQueriesPrunedSponge sys B 32 : ℕ) * ((3 / 4 : ℝ) / 2 ^ 128) +
        3 * ((Q + B.shards * shardQueriesPrunedSponge sys B 32 : ℕ) : ℝ) ^ 2 /
          (2 * Fintype.card D) := by
  have hlb : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
  exact soundness_verifyBatchTensorMultiArityPrunedSpongeJZk_closed_sq s₀ starkModel sys prm ι
    hcap (77 / 256) B hfixed hheightOk hN (Fp3Model.natCast_inj_le hNp) (by norm_num)
    (by norm_num) (by rw [hlb]; norm_num) (L := 8) (by rw [hlb]; norm_num) (by positivity)
    hfslots (by rw [hfri]; exact hslots) (by rw [hfri]; exact Nat.zero_le _)
    (by rw [hfri]; dsimp only [FriParams.compact400KBBalanced]; omega) hwidth
    (fun v hs =>
      rbrSound_pcsTensorMultiJointJZk_compact400KBBalanced sys hfri hcap htwo prm v hs)
    (roundErrJMZk_le_128 sys 8 hC hZ) (by positivity) hadv hadvS attempt

/-- **One-shard (`B.shards = 1`) soundness of the hiding batch verifier with LogUp balance at
`compact400KBBalanced`, charging the squeeze queries**, any number of circuits and of active
circuits: at most `(Qs + S · shardQ) · (3 / 4) / 2 ^ 128 + 3 (Q + S · shardQ) ^ 2 / (2 |D|)`. -/
theorem soundness_verifyBatchTensorMultiArityPrunedSpongeJ1Zk_compact400KBBalanced_closed_sq
    (s₀ : D) (sys : System Goldilocks D) (hfri : sys.fri = FriParams.compact400KBBalanced)
    (prm : HidingParams) {sw : ℕ} (ι : S → Vector Fp3Model sw)
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk) (htwo : sys.maxLogDegree + 5 ≤ 32)
    (hshards1 : B.shards = 1) {N : ℕ} (hN : BoundsLE sys B N) (hNp : N < Goldilocks.order)
    (hB : 4 * 2 ^ 128 * (8 * (2 * itemBound sys B)) ≤ 3 * Goldilocks.order ^ 3)
    (hG : 4 * 2 ^ 128 * (8 * (2 * itemBound sys B * lenBound sys B)) ≤ 3 * Goldilocks.order ^ 3)
    (hC : 4 * 2 ^ 128 * (8 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (8 * zetaBoundZkMasked sys + cosetBoundZk sys) ≤
      3 * Goldilocks.order ^ 3)
    (hfslots : 32 ≤ fslots) (hslots : 59 ≤ slots) (hwidth : 32 ≤ width)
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
            BatchViolatesOrUnbalancedTensorPrunedSpongeJ1Zk s₀ starkModel sys prm (77 / 256) sw l f
              (attempt out.1))
      (batchExperimentTensorMultiStarkPrunedSpongeZk s₀ starkModel sys prm ι hcap B adv attempt)
        [] ≤
      (Qs + B.shards * shardQueriesPrunedSponge sys B 32 : ℕ) * ((3 / 4 : ℝ) / 2 ^ 128) +
        3 * ((Q + B.shards * shardQueriesPrunedSponge sys B 32 : ℕ) : ℝ) ^ 2 /
          (2 * Fintype.card D) := by
  have hlb : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
  exact soundness_verifyBatchTensorMultiArityPrunedSpongeJ1Zk_closed_sq s₀ starkModel sys prm ι
    hcap (77 / 256) B hplain Fp3Model.two_ne_zero hfixed hheightOk
    (by rw [hlb]; exact htwo.trans (by decide)) hshards1 hN (Fp3Model.natCast_inj_le hNp)
    (by norm_num) (by norm_num) (by rw [hlb]; norm_num) (L := 8) (by rw [hlb]; norm_num)
    (by positivity) hfslots (by rw [hfri]; exact hslots) (by rw [hfri]; exact Nat.zero_le _)
    (by rw [hfri]; dsimp only [FriParams.compact400KBBalanced]; omega) hwidth
    (fun v hs => rbrSound_pcsTensorMultiJointJZk_compact400KBBalanced sys hfri hcap htwo prm v hs)
    (roundErrJ1Zk_le_128 sys B 8 hB hG hC hZ) (by positivity) hadv hadvS attempt

/-- **Ideal-model constraint soundness of the hiding single-proof verifier at
`compact400KBBalanced`, charging the squeeze queries**, any number of circuits and active circuits:
at most `(Qs + shardQ) · (3 / 4) / 2 ^ 128 + 3 (Q + shardQ) ^ 2 / (2 |D|)`. -/
theorem soundness_verifyTensorMultiArityPrunedSpongeJZk_compact400KBBalanced_closed_sq (s₀ : D)
    (sys : System Goldilocks D) (hfri : sys.fri = FriParams.compact400KBBalanced)
    (prm : HidingParams) {sw : ℕ} (ι : S → Vector Fp3Model sw)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk) (htwo : sys.maxLogDegree + 5 ≤ 32) {N : ℕ}
    (hN : BoundsLE sys B N) (hNp : N < Goldilocks.order)
    (hC : 4 * 2 ^ 128 * (8 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (8 * zetaBoundZkMasked sys + cosetBoundZk sys) ≤
      3 * Goldilocks.order ^ 3)
    (hfslots : 32 ≤ fslots) (hslots : 59 ≤ slots) (hwidth : 32 ≤ width)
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
            SingleViolatesTensorPrunedSpongeJZk s₀ starkModel sys prm (77 / 256) sw l f
              (attempt out.1))
      (experimentTensorMultiStarkPrunedSpongeZk s₀ starkModel sys prm ι hcap B adv attempt)
        [] ≤
      (Qs + shardQueriesPrunedSponge sys B 32 : ℕ) * ((3 / 4 : ℝ) / 2 ^ 128) +
        3 * ((Q + shardQueriesPrunedSponge sys B 32 : ℕ) : ℝ) ^ 2 /
          (2 * Fintype.card D) := by
  have hlb : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
  exact soundness_verifyTensorMultiArityPrunedSpongeJZk_closed_sq s₀ starkModel sys prm ι hcap
    (77 / 256) B hfixed hheightOk hN (Fp3Model.natCast_inj_le hNp) (by norm_num)
    (by norm_num) (by rw [hlb]; norm_num) (L := 8) (by rw [hlb]; norm_num) (by positivity)
    hfslots (by rw [hfri]; exact hslots) (by rw [hfri]; exact Nat.zero_le _)
    (by rw [hfri]; dsimp only [FriParams.compact400KBBalanced]; omega) hwidth
    (fun v hs =>
      rbrSound_pcsTensorMultiJointJZk_compact400KBBalanced sys hfri hcap htwo prm v hs)
    (roundErrJMZk_le_128 sys 8 hC hZ) (by positivity) hadv hadvS attempt

/-- **Ideal-model soundness of the hiding single-proof verifier with LogUp balance at
`compact400KBBalanced`, charging the squeeze queries**, any number of circuits and active circuits:
at most `(Qs + shardQ) · (3 / 4) / 2 ^ 128 + 3 (Q + shardQ) ^ 2 / (2 |D|)`. -/
theorem soundness_verifyTensorMultiArityPrunedSpongeJ1Zk_compact400KBBalanced_closed_sq (s₀ : D)
    (sys : System Goldilocks D) (hfri : sys.fri = FriParams.compact400KBBalanced)
    (prm : HidingParams) {sw : ℕ} (ι : S → Vector Fp3Model sw)
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk) (htwo : sys.maxLogDegree + 5 ≤ 32)
    {N : ℕ} (hN : BoundsLE sys B N) (hNp : N < Goldilocks.order)
    (hB : 4 * 2 ^ 128 * (8 * (2 * itemBound sys B)) ≤ 3 * Goldilocks.order ^ 3)
    (hG : 4 * 2 ^ 128 * (8 * (2 * itemBound sys B * lenBound sys B)) ≤ 3 * Goldilocks.order ^ 3)
    (hC : 4 * 2 ^ 128 * (8 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (8 * zetaBoundZkMasked sys + cosetBoundZk sys) ≤
      3 * Goldilocks.order ^ 3)
    (hfslots : 32 ≤ fslots) (hslots : 59 ≤ slots) (hwidth : 32 ≤ width)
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
            SingleViolatesOrUnbalancedTensorPrunedSpongeJ1Zk s₀ starkModel sys prm (77 / 256) sw l f
              (attempt out.1))
      (experimentTensorMultiStarkPrunedSpongeZk s₀ starkModel sys prm ι hcap B adv attempt)
        [] ≤
      (Qs + shardQueriesPrunedSponge sys B 32 : ℕ) * ((3 / 4 : ℝ) / 2 ^ 128) +
        3 * ((Q + shardQueriesPrunedSponge sys B 32 : ℕ) : ℝ) ^ 2 /
          (2 * Fintype.card D) := by
  have hlb : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
  exact soundness_verifyTensorMultiArityPrunedSpongeJ1Zk_closed_sq s₀ starkModel sys prm ι hcap
    (77 / 256) B hplain Fp3Model.two_ne_zero hfixed hheightOk
    (by rw [hlb]; exact htwo.trans (by decide)) hN (Fp3Model.natCast_inj_le hNp)
    (by norm_num) (by norm_num) (by rw [hlb]; norm_num) (L := 8) (by rw [hlb]; norm_num)
    (by positivity) hfslots (by rw [hfri]; exact hslots) (by rw [hfri]; exact Nat.zero_le _)
    (by rw [hfri]; dsimp only [FriParams.compact400KBBalanced]; omega) hwidth
    (fun v hs => rbrSound_pcsTensorMultiJointJZk_compact400KBBalanced sys hfri hcap htwo prm v hs)
    (roundErrJ1Zk_le_128 sys B 8 hB hG hC hZ) (by positivity) hadv hadvS attempt

end ClosedSqBalanced

section ClosedSqFast

variable {D S : Type} [Inhabited D] [DecidableEq D] [Fintype D] [Nonempty D]
  {fslots slots width : ℕ} (B : Bounds)

/-- **Ideal-model constraint soundness of the hiding batch verifier at `compact400KBFast`,
charging the squeeze queries**, for any number of circuits, active circuits and shards: at most
`(Qs + S · shardQ) · (3 / 4) / 2 ^ 128 + 3 (Q + S · shardQ) ^ 2 / (2 |D|)`. -/
theorem soundness_verifyBatchTensorMultiArityPrunedSpongeJZk_compact400KBFast_closed_sq
    (s₀ : D) (sys : System Goldilocks D) (hfri : sys.fri = FriParams.compact400KBFast)
    (prm : HidingParams) {sw : ℕ} (ι : S → Vector Fp3Model sw)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk) (htwo : sys.maxLogDegree + 5 ≤ 32) {N : ℕ}
    (hN : BoundsLE sys B N) (hNp : N < Goldilocks.order)
    (hC : 4 * 2 ^ 128 * (8 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (8 * zetaBoundZkMasked sys + cosetBoundZk sys) ≤
      3 * Goldilocks.order ^ 3)
    (hfslots : 32 ≤ fslots) (hslots : 63 ≤ slots) (hwidth : 32 ≤ width)
    (hcap : 0 < sys.fri.maxLogArity) {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width) A}
    {Q Qs : ℕ} (hadv : adv.QueryBound Q) (hadvS : adv.QueryBoundOn IsSqueezeQ Qs)
    (attempt : A → BAttemptPrunedZk Goldilocks GoldilocksExt3 D S) :
    prob (fun out l =>
        ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            batchTensorMultiArityPrunedSpongeAcceptsZk s₀ starkModel sys prm ι f
              (attempt out.1) = true ∧
            BatchCoveredZk B (attempt out.1) ∧
            BatchViolatesTensorPrunedSpongeJZk s₀ starkModel sys prm (79 / 256) sw l f
              (attempt out.1))
      (batchExperimentTensorMultiStarkPrunedSpongeZk s₀ starkModel sys prm ι hcap B adv
        attempt) [] ≤
      (Qs + B.shards * shardQueriesPrunedSponge sys B 32 : ℕ) * ((3 / 4 : ℝ) / 2 ^ 128) +
        3 * ((Q + B.shards * shardQueriesPrunedSponge sys B 32 : ℕ) : ℝ) ^ 2 /
          (2 * Fintype.card D) := by
  have hlb : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
  exact soundness_verifyBatchTensorMultiArityPrunedSpongeJZk_closed_sq s₀ starkModel sys prm ι
    hcap (79 / 256) B hfixed hheightOk hN (Fp3Model.natCast_inj_le hNp) (by norm_num)
    (by norm_num) (by rw [hlb]; norm_num) (L := 8) (by rw [hlb]; norm_num) (by positivity)
    hfslots (by rw [hfri]; exact hslots) (by rw [hfri]; exact Nat.zero_le _)
    (by rw [hfri]; dsimp only [FriParams.compact400KBFast]; omega) hwidth
    (fun v hs =>
      rbrSound_pcsTensorMultiJointJZk_compact400KBFast sys hfri hcap htwo prm v hs)
    (roundErrJMZk_le_128 sys 8 hC hZ) (by positivity) hadv hadvS attempt

/-- **One-shard (`B.shards = 1`) soundness of the hiding batch verifier with LogUp balance at
`compact400KBFast`, charging the squeeze queries**, any number of circuits and of active
circuits: at most `(Qs + S · shardQ) · (3 / 4) / 2 ^ 128 + 3 (Q + S · shardQ) ^ 2 / (2 |D|)`. -/
theorem soundness_verifyBatchTensorMultiArityPrunedSpongeJ1Zk_compact400KBFast_closed_sq
    (s₀ : D) (sys : System Goldilocks D) (hfri : sys.fri = FriParams.compact400KBFast)
    (prm : HidingParams) {sw : ℕ} (ι : S → Vector Fp3Model sw)
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk) (htwo : sys.maxLogDegree + 5 ≤ 32)
    (hshards1 : B.shards = 1) {N : ℕ} (hN : BoundsLE sys B N) (hNp : N < Goldilocks.order)
    (hB : 4 * 2 ^ 128 * (8 * (2 * itemBound sys B)) ≤ 3 * Goldilocks.order ^ 3)
    (hG : 4 * 2 ^ 128 * (8 * (2 * itemBound sys B * lenBound sys B)) ≤ 3 * Goldilocks.order ^ 3)
    (hC : 4 * 2 ^ 128 * (8 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (8 * zetaBoundZkMasked sys + cosetBoundZk sys) ≤
      3 * Goldilocks.order ^ 3)
    (hfslots : 32 ≤ fslots) (hslots : 63 ≤ slots) (hwidth : 32 ≤ width)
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
            BatchViolatesOrUnbalancedTensorPrunedSpongeJ1Zk s₀ starkModel sys prm (79 / 256) sw l f
              (attempt out.1))
      (batchExperimentTensorMultiStarkPrunedSpongeZk s₀ starkModel sys prm ι hcap B adv attempt)
        [] ≤
      (Qs + B.shards * shardQueriesPrunedSponge sys B 32 : ℕ) * ((3 / 4 : ℝ) / 2 ^ 128) +
        3 * ((Q + B.shards * shardQueriesPrunedSponge sys B 32 : ℕ) : ℝ) ^ 2 /
          (2 * Fintype.card D) := by
  have hlb : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
  exact soundness_verifyBatchTensorMultiArityPrunedSpongeJ1Zk_closed_sq s₀ starkModel sys prm ι
    hcap (79 / 256) B hplain Fp3Model.two_ne_zero hfixed hheightOk
    (by rw [hlb]; exact htwo.trans (by decide)) hshards1 hN (Fp3Model.natCast_inj_le hNp)
    (by norm_num) (by norm_num) (by rw [hlb]; norm_num) (L := 8) (by rw [hlb]; norm_num)
    (by positivity) hfslots (by rw [hfri]; exact hslots) (by rw [hfri]; exact Nat.zero_le _)
    (by rw [hfri]; dsimp only [FriParams.compact400KBFast]; omega) hwidth
    (fun v hs => rbrSound_pcsTensorMultiJointJZk_compact400KBFast sys hfri hcap htwo prm v hs)
    (roundErrJ1Zk_le_128 sys B 8 hB hG hC hZ) (by positivity) hadv hadvS attempt

/-- **Ideal-model constraint soundness of the hiding single-proof verifier at
`compact400KBFast`, charging the squeeze queries**, any number of circuits and active circuits:
at most `(Qs + shardQ) · (3 / 4) / 2 ^ 128 + 3 (Q + shardQ) ^ 2 / (2 |D|)`. -/
theorem soundness_verifyTensorMultiArityPrunedSpongeJZk_compact400KBFast_closed_sq (s₀ : D)
    (sys : System Goldilocks D) (hfri : sys.fri = FriParams.compact400KBFast)
    (prm : HidingParams) {sw : ℕ} (ι : S → Vector Fp3Model sw)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk) (htwo : sys.maxLogDegree + 5 ≤ 32) {N : ℕ}
    (hN : BoundsLE sys B N) (hNp : N < Goldilocks.order)
    (hC : 4 * 2 ^ 128 * (8 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (8 * zetaBoundZkMasked sys + cosetBoundZk sys) ≤
      3 * Goldilocks.order ^ 3)
    (hfslots : 32 ≤ fslots) (hslots : 63 ≤ slots) (hwidth : 32 ≤ width)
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
            SingleViolatesTensorPrunedSpongeJZk s₀ starkModel sys prm (79 / 256) sw l f
              (attempt out.1))
      (experimentTensorMultiStarkPrunedSpongeZk s₀ starkModel sys prm ι hcap B adv attempt)
        [] ≤
      (Qs + shardQueriesPrunedSponge sys B 32 : ℕ) * ((3 / 4 : ℝ) / 2 ^ 128) +
        3 * ((Q + shardQueriesPrunedSponge sys B 32 : ℕ) : ℝ) ^ 2 /
          (2 * Fintype.card D) := by
  have hlb : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
  exact soundness_verifyTensorMultiArityPrunedSpongeJZk_closed_sq s₀ starkModel sys prm ι hcap
    (79 / 256) B hfixed hheightOk hN (Fp3Model.natCast_inj_le hNp) (by norm_num)
    (by norm_num) (by rw [hlb]; norm_num) (L := 8) (by rw [hlb]; norm_num) (by positivity)
    hfslots (by rw [hfri]; exact hslots) (by rw [hfri]; exact Nat.zero_le _)
    (by rw [hfri]; dsimp only [FriParams.compact400KBFast]; omega) hwidth
    (fun v hs =>
      rbrSound_pcsTensorMultiJointJZk_compact400KBFast sys hfri hcap htwo prm v hs)
    (roundErrJMZk_le_128 sys 8 hC hZ) (by positivity) hadv hadvS attempt

/-- **Ideal-model soundness of the hiding single-proof verifier with LogUp balance at
`compact400KBFast`, charging the squeeze queries**, any number of circuits and active circuits:
at most `(Qs + shardQ) · (3 / 4) / 2 ^ 128 + 3 (Q + shardQ) ^ 2 / (2 |D|)`. -/
theorem soundness_verifyTensorMultiArityPrunedSpongeJ1Zk_compact400KBFast_closed_sq (s₀ : D)
    (sys : System Goldilocks D) (hfri : sys.fri = FriParams.compact400KBFast)
    (prm : HidingParams) {sw : ℕ} (ι : S → Vector Fp3Model sw)
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk) (htwo : sys.maxLogDegree + 5 ≤ 32)
    {N : ℕ} (hN : BoundsLE sys B N) (hNp : N < Goldilocks.order)
    (hB : 4 * 2 ^ 128 * (8 * (2 * itemBound sys B)) ≤ 3 * Goldilocks.order ^ 3)
    (hG : 4 * 2 ^ 128 * (8 * (2 * itemBound sys B * lenBound sys B)) ≤ 3 * Goldilocks.order ^ 3)
    (hC : 4 * 2 ^ 128 * (8 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (8 * zetaBoundZkMasked sys + cosetBoundZk sys) ≤
      3 * Goldilocks.order ^ 3)
    (hfslots : 32 ≤ fslots) (hslots : 63 ≤ slots) (hwidth : 32 ≤ width)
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
            SingleViolatesOrUnbalancedTensorPrunedSpongeJ1Zk s₀ starkModel sys prm (79 / 256) sw l f
              (attempt out.1))
      (experimentTensorMultiStarkPrunedSpongeZk s₀ starkModel sys prm ι hcap B adv attempt)
        [] ≤
      (Qs + shardQueriesPrunedSponge sys B 32 : ℕ) * ((3 / 4 : ℝ) / 2 ^ 128) +
        3 * ((Q + shardQueriesPrunedSponge sys B 32 : ℕ) : ℝ) ^ 2 /
          (2 * Fintype.card D) := by
  have hlb : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
  exact soundness_verifyTensorMultiArityPrunedSpongeJ1Zk_closed_sq s₀ starkModel sys prm ι hcap
    (79 / 256) B hplain Fp3Model.two_ne_zero hfixed hheightOk
    (by rw [hlb]; exact htwo.trans (by decide)) hN (Fp3Model.natCast_inj_le hNp)
    (by norm_num) (by norm_num) (by rw [hlb]; norm_num) (L := 8) (by rw [hlb]; norm_num)
    (by positivity) hfslots (by rw [hfri]; exact hslots) (by rw [hfri]; exact Nat.zero_le _)
    (by rw [hfri]; dsimp only [FriParams.compact400KBFast]; omega) hwidth
    (fun v hs => rbrSound_pcsTensorMultiJointJZk_compact400KBFast sys hfri hcap htwo prm v hs)
    (roundErrJ1Zk_le_128 sys B 8 hB hG hC hZ) (by positivity) hadv hadvS attempt

end ClosedSqFast

end Cryptix.CertiFRI.P3.GoldilocksExt3

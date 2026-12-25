import CryptixProofs.CertiFRI.Exec.Stark.FixedFamilyZkBase
import CryptixProofs.CertiFRI.P3.GoldilocksExt3FixedZkSingle

/-!
# Generated hiding keys at `ultraCompact400KBZk`, with base-field tuples

`soundness_fixedZkBase_sq` and `soundness_fixedZkSingleBase_sq` at `ultraCompact400KBZk`, with the
instances of `soundness_fixedZk_ultraCompact400KBZk_sq` and
`soundness_fixedZkSingle_ultraCompact400KBZk_sq`: same hypotheses, same bounds, the event that an
accepted attempt fails `OneShardStatementHoldsFieldFixedBaseZk`.
-/

namespace Cryptix.CertiFRI.P3.GoldilocksExt3

open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark
  Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.PcsRbr OracleComp Cryptix.CertiFRI.P3.Exec

variable {D S : Type} [Inhabited D] [DecidableEq D] [Fintype D] [Nonempty D]
  {fslots slots width : ℕ} (B : Bounds)

/-- **The one-shard hiding batch verifier at `ultraCompact400KBZk` for a key generated from `T`,
with base-field tuples, charging the squeeze queries.** The bound of
`soundness_fixedZk_ultraCompact400KBZk_sq`. -/
theorem soundness_fixedZkBase_ultraCompact400KBZk_sq (s₀ : D) (sys : System Goldilocks D)
    (hfri : sys.fri = FriParams.ultraCompact400KBZk) (prm : HidingParams) {sw : ℕ} (ι : S → Vector Fp3Model sw)
    (T : FixedTrace Goldilocks) (σ : ℕ → ℕ → Vector Fp3Model sw)
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk) (htwo : sys.maxLogDegree + 5 ≤ 31)
    (hshards1 : B.shards = 1) {N : ℕ} (hN : BoundsLE sys B N) (hNp : N < Goldilocks.order)
    (hB : 4 * 2 ^ 128 * (10 * (2 * itemBound sys B)) ≤ 3 * Goldilocks.order ^ 3)
    (hG : 4 * 2 ^ 128 * (10 * (2 * itemBound sys B * lenBound sys B)) ≤ 3 * Goldilocks.order ^ 3)
    (hC : 4 * 2 ^ 128 * (10 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (10 * zetaBoundZkMasked sys + cosetBoundZk sys) ≤
      3 * Goldilocks.order ^ 3)
    (hT : fixedTraceOkZk sys T = true)
    (hfslots : 32 ≤ fslots) (hslots : 56 ≤ slots) (hwidth : 32 ≤ width)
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
  have hlb : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
  exact soundness_fixedZkBase_sq s₀ starkModel sys prm ι hcap T σ (37 / 128) B hplain
    Fp3Model.two_ne_zero hfixed hheightOk (by rw [hlb]; exact htwo.trans (by decide)) hshards1
    hN (Fp3Model.natCast_inj_le hNp) (by norm_num) (by norm_num) (by rw [hlb]; norm_num)
    (L := 10) (by rw [hlb]; norm_num) (by positivity) hfslots (by rw [hfri]; exact hslots)
    (by rw [hfri]; exact Nat.zero_le _)
    (by rw [hfri]; dsimp only [FriParams.ultraCompact400KBZk]; omega) hwidth
    (fun d v hs =>
      rbrSound_pcsTensorMultiJointJZk_ultraCompact400KBZk (sys.withFixedCommit d) hfri hcap htwo
        prm v hs)
    (roundErrJ1Zk_le_128 sys B 10 hB hG hC hZ) (by positivity) hT hadv hadvS attempt

/-- **The hiding single-proof verifier at `ultraCompact400KBZk` for a key generated from `T`,
with base-field tuples, charging the squeeze queries.** The bound of
`soundness_fixedZkSingle_ultraCompact400KBZk_sq`. -/
theorem soundness_fixedZkSingleBase_ultraCompact400KBZk_sq (s₀ : D) (sys : System Goldilocks D)
    (hfri : sys.fri = FriParams.ultraCompact400KBZk) (prm : HidingParams) {sw : ℕ} (ι : S → Vector Fp3Model sw)
    (T : FixedTrace Goldilocks) (σ : ℕ → ℕ → Vector Fp3Model sw)
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk) (htwo : sys.maxLogDegree + 5 ≤ 31)
    {N : ℕ} (hN : BoundsLE sys B N) (hNp : N < Goldilocks.order)
    (hB : 4 * 2 ^ 128 * (10 * (2 * itemBound sys B)) ≤ 3 * Goldilocks.order ^ 3)
    (hG : 4 * 2 ^ 128 * (10 * (2 * itemBound sys B * lenBound sys B)) ≤ 3 * Goldilocks.order ^ 3)
    (hC : 4 * 2 ^ 128 * (10 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (10 * zetaBoundZkMasked sys + cosetBoundZk sys) ≤
      3 * Goldilocks.order ^ 3)
    (hT : fixedTraceOkZk sys T = true)
    (hfslots : 32 ≤ fslots) (hslots : 56 ≤ slots) (hwidth : 32 ≤ width)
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
  have hlb : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
  exact soundness_fixedZkSingleBase_sq s₀ starkModel sys prm ι hcap T σ (37 / 128) B hplain
    Fp3Model.two_ne_zero hfixed hheightOk (by rw [hlb]; exact htwo.trans (by decide))
    hN (Fp3Model.natCast_inj_le hNp) (by norm_num) (by norm_num) (by rw [hlb]; norm_num)
    (L := 10) (by rw [hlb]; norm_num) (by positivity) hfslots (by rw [hfri]; exact hslots)
    (by rw [hfri]; exact Nat.zero_le _)
    (by rw [hfri]; dsimp only [FriParams.ultraCompact400KBZk]; omega) hwidth
    (fun d v hs =>
      rbrSound_pcsTensorMultiJointJZk_ultraCompact400KBZk (sys.withFixedCommit d) hfri hcap htwo
        prm v hs)
    (roundErrJ1Zk_le_128 sys B 10 hB hG hC hZ) (by positivity) hT hadv hadvS attempt

end Cryptix.CertiFRI.P3.GoldilocksExt3

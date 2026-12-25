import CryptixProofs.CertiFRI.P3.GoldilocksExt3JohnsonZkSingle
import CryptixProofs.CertiFRI.P3.GoldilocksExt3ZkSq
import CryptixProofs.CertiFRI.Exec.Stark.SoundnessSingleZkSq

/-!
# Ideal-model soundness of the hiding single-proof verifier at `ultraCompact400KBZk`, charging
the squeeze queries

The theorems of `P3/GoldilocksExt3JohnsonZkSingle.lean` (`θ = 37 / 128`, `L = 10`, per-query
error `(3 / 4) / 2 ^ 128`) with the round error charged to the squeeze queries only
(`Exec/Stark/SoundnessSingleZkSq.lean`): for an adversary with at most `Q` queries, at most `Qs` of
them squeeze queries, the bound is
`(Qs + shardQ) · (3 / 4) / 2 ^ 128 + 3 (Q + shardQ) ^ 2 / (2 |D|)`,
`shardQ = shardQueriesPrunedSponge sys B 32`.

* `soundness_verifyTensorMultiArityPrunedSpongeJZk_ultraCompact400KBZk_closed_sq`: constraints,
  any number of circuits and active circuits.
* `soundness_verifyTensorMultiArityPrunedSpongeJ1Zk_ultraCompact400KBZk_closed_sq`: constraints
  and LogUp balance, any number of circuits and active circuits.
-/

namespace Cryptix.CertiFRI.P3.GoldilocksExt3

open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark
  Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.PcsRbr OracleComp Cryptix.CertiFRI.P3.Exec

section ClosedSingleSq

variable {D S : Type} [Inhabited D] [DecidableEq D] [Fintype D] [Nonempty D]
  {fslots slots width : ℕ} (B : Bounds)

/-- **Ideal-model constraint soundness of the hiding single-proof verifier at
`ultraCompact400KBZk`, charging the squeeze queries**, any number of circuits and active circuits:
at most `(Qs + shardQ) · (3 / 4) / 2 ^ 128 + 3 (Q + shardQ) ^ 2 / (2 |D|)`. -/
theorem soundness_verifyTensorMultiArityPrunedSpongeJZk_ultraCompact400KBZk_closed_sq (s₀ : D)
    (sys : System Goldilocks D) (hfri : sys.fri = FriParams.ultraCompact400KBZk)
    (prm : HidingParams) {sw : ℕ} (ι : S → Vector Fp3Model sw)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk) (htwo : sys.maxLogDegree + 5 ≤ 31) {N : ℕ}
    (hN : BoundsLE sys B N) (hNp : N < Goldilocks.order)
    (hC : 4 * 2 ^ 128 * (10 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (10 * zetaBoundZkMasked sys + cosetBoundZk sys) ≤
      3 * Goldilocks.order ^ 3)
    (hfslots : 32 ≤ fslots) (hslots : 56 ≤ slots) (hwidth : 32 ≤ width)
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
            SingleViolatesTensorPrunedSpongeJZk s₀ starkModel sys prm (37 / 128) sw l f
              (attempt out.1))
      (experimentTensorMultiStarkPrunedSpongeZk s₀ starkModel sys prm ι hcap B adv attempt)
        [] ≤
      (Qs + shardQueriesPrunedSponge sys B 32 : ℕ) * ((3 / 4 : ℝ) / 2 ^ 128) +
        3 * ((Q + shardQueriesPrunedSponge sys B 32 : ℕ) : ℝ) ^ 2 /
          (2 * Fintype.card D) := by
  have hlb : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
  exact soundness_verifyTensorMultiArityPrunedSpongeJZk_closed_sq s₀ starkModel sys prm ι hcap
    (37 / 128) B hfixed hheightOk hN (Fp3Model.natCast_inj_le hNp) (by norm_num)
    (by norm_num) (by rw [hlb]; norm_num) (L := 10) (by rw [hlb]; norm_num) (by positivity)
    hfslots (by rw [hfri]; exact hslots) (by rw [hfri]; exact Nat.zero_le _)
    (by rw [hfri]; dsimp only [FriParams.ultraCompact400KBZk]; omega) hwidth
    (fun v hs =>
      rbrSound_pcsTensorMultiJointJZk_ultraCompact400KBZk sys hfri hcap htwo prm v hs)
    (roundErrJMZk_le_128 sys 10 hC hZ) (by positivity) hadv hadvS attempt

/-- **Ideal-model soundness of the hiding single-proof verifier with LogUp balance at
`ultraCompact400KBZk`, charging the squeeze queries**, any number of circuits and active circuits:
at most `(Qs + shardQ) · (3 / 4) / 2 ^ 128 + 3 (Q + shardQ) ^ 2 / (2 |D|)`. -/
theorem soundness_verifyTensorMultiArityPrunedSpongeJ1Zk_ultraCompact400KBZk_closed_sq (s₀ : D)
    (sys : System Goldilocks D) (hfri : sys.fri = FriParams.ultraCompact400KBZk)
    (prm : HidingParams) {sw : ℕ} (ι : S → Vector Fp3Model sw)
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk) (htwo : sys.maxLogDegree + 5 ≤ 31)
    {N : ℕ} (hN : BoundsLE sys B N) (hNp : N < Goldilocks.order)
    (hB : 4 * 2 ^ 128 * (10 * (2 * itemBound sys B)) ≤ 3 * Goldilocks.order ^ 3)
    (hG : 4 * 2 ^ 128 * (10 * (2 * itemBound sys B * lenBound sys B)) ≤ 3 * Goldilocks.order ^ 3)
    (hC : 4 * 2 ^ 128 * (10 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (10 * zetaBoundZkMasked sys + cosetBoundZk sys) ≤
      3 * Goldilocks.order ^ 3)
    (hfslots : 32 ≤ fslots) (hslots : 56 ≤ slots) (hwidth : 32 ≤ width)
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
            SingleViolatesOrUnbalancedTensorPrunedSpongeJ1Zk s₀ starkModel sys prm (37 / 128) sw l f
              (attempt out.1))
      (experimentTensorMultiStarkPrunedSpongeZk s₀ starkModel sys prm ι hcap B adv attempt)
        [] ≤
      (Qs + shardQueriesPrunedSponge sys B 32 : ℕ) * ((3 / 4 : ℝ) / 2 ^ 128) +
        3 * ((Q + shardQueriesPrunedSponge sys B 32 : ℕ) : ℝ) ^ 2 /
          (2 * Fintype.card D) := by
  have hlb : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
  exact soundness_verifyTensorMultiArityPrunedSpongeJ1Zk_closed_sq s₀ starkModel sys prm ι hcap
    (37 / 128) B hplain Fp3Model.two_ne_zero hfixed hheightOk
    (by rw [hlb]; exact htwo.trans (by decide)) hN (Fp3Model.natCast_inj_le hNp)
    (by norm_num) (by norm_num) (by rw [hlb]; norm_num) (L := 10) (by rw [hlb]; norm_num)
    (by positivity) hfslots (by rw [hfri]; exact hslots) (by rw [hfri]; exact Nat.zero_le _)
    (by rw [hfri]; dsimp only [FriParams.ultraCompact400KBZk]; omega) hwidth
    (fun v hs => rbrSound_pcsTensorMultiJointJZk_ultraCompact400KBZk sys hfri hcap htwo prm v hs)
    (roundErrJ1Zk_le_128 sys B 10 hB hG hC hZ) (by positivity) hadv hadvS attempt

end ClosedSingleSq

end Cryptix.CertiFRI.P3.GoldilocksExt3

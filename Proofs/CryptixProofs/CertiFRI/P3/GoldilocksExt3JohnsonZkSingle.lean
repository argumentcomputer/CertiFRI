import CryptixProofs.CertiFRI.Exec.Stark.SoundnessSingleZk
import CryptixProofs.CertiFRI.P3.GoldilocksExt3JohnsonZkClosed

/-!
# Ideal-model soundness of the hiding single-proof verifier at `ultraCompact400KBZk`

The single-proof theorems of `Exec/Stark/SoundnessSingleZk.lean` over `GoldilocksExt3`
(`Fp3Model`, `|K| = p ^ 3`) for `FriParams.ultraCompact400KBZk` (`θ = 37 / 128`, `L = 10`,
per-query error `(3 / 4) / 2 ^ 128`), with the unpruning of accepted hiding checks discharged:

* `soundness_verifyTensorMultiArityPrunedSpongeJZk_ultraCompact400KBZk_closed`: constraints, any
  number of circuits and active circuits;
* `soundness_verifyTensorMultiArityPrunedSpongeJ1Zk_ultraCompact400KBZk_closed`: constraints and
  LogUp balance, any number of circuits and active circuits.

Both are bounded by `N · (3 / 4) / 2 ^ 128 + 3 N ^ 2 / (2 |D|)`,
`N = Q + shardQueriesPrunedSponge sys B 32`, the bound of the batch theorems of
`P3/GoldilocksExt3JohnsonZkClosed.lean` at one shard. The size hypotheses (`hB`, `hG`, `hC`,
`hZ`) and the height hypothesis (`maxLogDegree + 5 ≤ 31`, a fact of every hiding key at
`logBlowup = 4`, `ZkKey.maxLogDegree_add_five_le_of_toSystem`) are those of the batch theorems:
the round errors of the single proof are those of a shard.
-/

namespace Cryptix.CertiFRI.P3.GoldilocksExt3

open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark
  Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.PcsRbr OracleComp Cryptix.CertiFRI.P3.Exec

section ClosedSingle

variable {D S : Type} [Inhabited D] [DecidableEq D] [Fintype D] [Nonempty D]
  {fslots slots width : ℕ} (B : Bounds)

/-- **Ideal-model constraint soundness of the hiding single-proof verifier, Endpoint 1
zero-knowledge profile**, any number of circuits and active circuits: the hiding single-proof
verifier accepts a covered proof whose active circuits have no member of their joint Johnson
ball satisfying their constraints with probability at most
`N · (3 / 4) / 2 ^ 128 + 3 N ^ 2 / (2 |D|)`, `N = Q + shardQueriesPrunedSponge sys B 32`. -/
theorem soundness_verifyTensorMultiArityPrunedSpongeJZk_ultraCompact400KBZk_closed (s₀ : D)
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
    {Q : ℕ} (hadv : adv.QueryBound Q)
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
      (Q + shardQueriesPrunedSponge sys B 32 : ℕ) * ((3 / 4 : ℝ) / 2 ^ 128) +
        3 * ((Q + shardQueriesPrunedSponge sys B 32 : ℕ) : ℝ) ^ 2 /
          (2 * Fintype.card D) := by
  have hlb : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
  exact soundness_verifyTensorMultiArityPrunedSpongeJZk_closed s₀ starkModel sys prm ι hcap
    (37 / 128) B hfixed hheightOk hN (Fp3Model.natCast_inj_le hNp) (by norm_num)
    (by norm_num) (by rw [hlb]; norm_num) (L := 10) (by rw [hlb]; norm_num) (by positivity)
    hfslots (by rw [hfri]; exact hslots) (by rw [hfri]; exact Nat.zero_le _)
    (by rw [hfri]; dsimp only [FriParams.ultraCompact400KBZk]; omega) hwidth
    (fun v hs =>
      rbrSound_pcsTensorMultiJointJZk_ultraCompact400KBZk sys hfri hcap htwo prm v hs)
    (roundErrJMZk_le_128 sys 10 hC hZ) (by positivity) hadv attempt

/-- **Ideal-model soundness of the hiding single-proof verifier with LogUp balance, Endpoint 1
zero-knowledge profile**, any number of circuits and active circuits: the hiding single-proof
verifier accepts a covered proof which has no tuple of its hiding ball satisfying the
constraints of the hiding check with balanced lookup messages with probability at most
`N · (3 / 4) / 2 ^ 128 + 3 N ^ 2 / (2 |D|)`, `N = Q + shardQueriesPrunedSponge sys B 32`. -/
theorem soundness_verifyTensorMultiArityPrunedSpongeJ1Zk_ultraCompact400KBZk_closed (s₀ : D)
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
    (hfslots : 32 ≤ fslots) (hslots : 56 ≤ slots) (hwidth : 32 ≤ width) {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width) A}
    {Q : ℕ} (hadv : adv.QueryBound Q)
    (attempt : A → SAttemptPrunedZk Goldilocks GoldilocksExt3 D S) :
    have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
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
      (Q + shardQueriesPrunedSponge sys B 32 : ℕ) * ((3 / 4 : ℝ) / 2 ^ 128) +
        3 * ((Q + shardQueriesPrunedSponge sys B 32 : ℕ) : ℝ) ^ 2 /
          (2 * Fintype.card D) := by
  intro hcap
  have hlb : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
  exact soundness_verifyTensorMultiArityPrunedSpongeJ1Zk_closed s₀ starkModel sys prm ι hcap
    (37 / 128) B hplain Fp3Model.two_ne_zero hfixed hheightOk
    (by rw [hlb]; exact htwo.trans (by decide)) hN (Fp3Model.natCast_inj_le hNp)
    (by norm_num) (by norm_num) (by rw [hlb]; norm_num) (L := 10) (by rw [hlb]; norm_num)
    (by positivity) hfslots (by rw [hfri]; exact hslots) (by rw [hfri]; exact Nat.zero_le _)
    (by rw [hfri]; dsimp only [FriParams.ultraCompact400KBZk]; omega) hwidth
    (fun v hs => rbrSound_pcsTensorMultiJointJZk_ultraCompact400KBZk sys hfri hcap htwo prm v hs)
    (roundErrJ1Zk_le_128 sys B 10 hB hG hC hZ) (by positivity) hadv attempt

end ClosedSingle

end Cryptix.CertiFRI.P3.GoldilocksExt3

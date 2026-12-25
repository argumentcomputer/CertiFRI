import CryptixProofs.CertiFRI.P3.GoldilocksExt3JohnsonStarkZkJoint
import CryptixProofs.CertiFRI.P3.GoldilocksExt3JohnsonLogupZk
import CryptixProofs.CertiFRI.Exec.Stark.SoundnessBatchZk

/-!
# Ideal-model soundness of the hiding verifier over `GoldilocksExt3`, Endpoint 1 zero-knowledge
profile

Concrete instance of `soundness_verifyBatchTensorMultiArityPrunedSpongeJZk`
(`Exec/Stark/SoundnessBatchZk.lean`) over `GoldilocksExt3` (`Fp3Model`, `|K| = p ^ 3`) for
`FriParams.ultraCompact400KBZk` (`logBlowup = 4`, 8-ary folding, 55 queries, query proof of work
`30`) at `θ = 37 / 128`, Johnson list bound `L = 10`, with the round errors of
`roundErrJMZk_le_128` and the joint opening protocol bound
`rbrSound_pcsTensorMultiJointJZk_ultraCompact400KBZk`.

* `soundness_verifyBatchTensorMultiArityPrunedSpongeJZk_ultraCompact400KBZk`: for a system whose
  sizes satisfy `hC` and `hZ`, the hiding batch verifier `Stark.verifyBatchTensorMultiArityZk`
  with salted pruned openings accepts a covered batch in which the active circuits of some shard
  have no member of their joint Johnson ball satisfying their constraints with probability at
  most `N · (3 / 4) / 2 ^ 128 + 3 N ^ 2 / (2 |D|)`,
  `N = Q + B.shards * shardQueriesPrunedSponge sys B 32`, for any number of circuits, active
  circuits and shards.
-/

namespace Cryptix.CertiFRI.P3.GoldilocksExt3

open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark
  Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.PcsRbr OracleComp Cryptix.CertiFRI.P3.Exec

section JohnsonStarkZkSound

variable {D S : Type} [Inhabited D] [DecidableEq D] [Fintype D] [Nonempty D]
  {fslots slots width : ℕ} (B : Bounds)

/-- **Ideal-model constraint soundness of the hiding batch verifier, Endpoint 1 zero-knowledge
profile** (`FriParams.ultraCompact400KBZk`, `θ = 37 / 128`, `L = 10`), for any number of
circuits, active circuits and shards, with per-query error `(3 / 4) / 2 ^ 128`. -/
theorem soundness_verifyBatchTensorMultiArityPrunedSpongeJZk_ultraCompact400KBZk (s₀ : D)
    (sys : System Goldilocks D) (hfri : sys.fri = FriParams.ultraCompact400KBZk)
    (prm : HidingParams) {sw : ℕ} (ι : S → Vector Fp3Model sw)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk) (htwo : sys.maxLogDegree + 5 ≤ 31) {N : ℕ}
    (hN : BoundsLE sys B N) (hNp : N < Goldilocks.order)
    (hC : 4 * 2 ^ 128 * (10 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (10 * zetaBoundZkMasked sys + cosetBoundZk sys) ≤
      3 * Goldilocks.order ^ 3)
    (hfslots : 32 ≤ fslots) (hslots : 56 ≤ slots) (hwidth : 32 ≤ width)
    (hcap : 0 < sys.fri.maxLogArity)
    (hunp : ∀ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width x,
      UnpruneZk s₀ starkModel sys prm ι hcap f)
    {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width) A}
    {Q : ℕ} (hadv : adv.QueryBound Q)
    (attempt : A → BAttemptPrunedZk Goldilocks GoldilocksExt3 D S) :
    prob (fun out l =>
        ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            batchTensorMultiArityPrunedSpongeAcceptsZk s₀ starkModel sys prm ι f
              (attempt out.1) = true ∧
            BatchCoveredZk B (attempt out.1) ∧
            BatchViolatesTensorPrunedSpongeJZk s₀ starkModel sys prm (37 / 128) sw l f
              (attempt out.1))
      (batchExperimentTensorMultiStarkPrunedSpongeZk s₀ starkModel sys prm ι hcap B adv
        attempt) [] ≤
      (Q + B.shards * shardQueriesPrunedSponge sys B 32 : ℕ) * ((3 / 4 : ℝ) / 2 ^ 128) +
        3 * ((Q + B.shards * shardQueriesPrunedSponge sys B 32 : ℕ) : ℝ) ^ 2 /
          (2 * Fintype.card D) := by
  have hlb : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
  exact soundness_verifyBatchTensorMultiArityPrunedSpongeJZk s₀ starkModel sys prm ι hcap
    (37 / 128) B hfixed hheightOk hN (Fp3Model.natCast_inj_le hNp) (by norm_num)
    (by norm_num) (by rw [hlb]; norm_num) (L := 10) (by rw [hlb]; norm_num) (by positivity)
    hfslots (by rw [hfri]; exact hslots) (by rw [hfri]; exact Nat.zero_le _)
    (by rw [hfri]; dsimp only [FriParams.ultraCompact400KBZk]; omega) hwidth
    (fun v hs =>
      rbrSound_pcsTensorMultiJointJZk_ultraCompact400KBZk sys hfri hcap htwo prm v hs)
    (roundErrJMZk_le_128 sys 10 hC hZ) (by positivity) hunp hadv attempt

end JohnsonStarkZkSound

end Cryptix.CertiFRI.P3.GoldilocksExt3

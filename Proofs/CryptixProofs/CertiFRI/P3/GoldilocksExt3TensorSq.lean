import CryptixProofs.CertiFRI.Exec.Stark.SoundnessTensorSq
import CryptixProofs.CertiFRI.P3.GoldilocksExt3Checked

/-!
# The tensor batch verifier over `GoldilocksExt3`, charging the squeeze queries

The Johnson-regime constraint soundness of the unpinned tensor batch verifier at `v6`
(`θ = 569 / 1024`, `L = 5`) over `GoldilocksExt3`, with the checks of an admissible key, where the
round error `(3 / 4) / 2 ^ 128` is charged to the squeeze queries only
(`Exec/Stark/SoundnessTensorSq.lean`).

## Main results

* `soundness_verifyBatchTensorPrunedSpongeJ_v6_569_checked_sq`: for an adversary with at most `Q`
  queries, at most `Qs` of them squeeze queries, the bound
  `(Qs + S · shardQ) · (3 / 4) / 2 ^ 128 + 3 (Q + S · shardQ) ^ 2 / (2 |D|)`.
-/

namespace Cryptix.CertiFRI.P3.GoldilocksExt3

open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark
  Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.PcsRbr OracleComp Cryptix.CertiFRI.P3.Exec

variable {D : Type} [Inhabited D] [DecidableEq D] [Fintype D] [Nonempty D]
  {fslots slots width : ℕ} (B : BatchBounds)

/-- **The tensor batch verifier at `v6` over `GoldilocksExt3`, charging the squeeze queries**,
with the checks of an admissible key and the numeric check at `L = 5`: for an adversary with at
most `Q` queries, at most `Qs` of them squeeze queries, an accepted batch within the bounds has a
shard whose active circuit fails some constraint for every tuple of its Johnson ball with
probability at most `(Qs + S · shardQ) · (3 / 4) / 2 ^ 128 + 3 (Q + S · shardQ) ^ 2 / (2 |D|)`. -/
theorem soundness_verifyBatchTensorPrunedSpongeJ_v6_569_checked_sq (s₀ : D)
    (sys : System Goldilocks D)
    (hbl : sys.fri.logBlowup = 2) (hqn : 128 ≤ sys.fri.numQueries)
    (hqpow : sys.fri.queryPowBits = 20) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 5 B sys = true)
    (hfslots : fslotsBound sys 3 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hcommit : sys.fri.commitPowBits ≤ width) (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : 32 ≤ width) {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width) A}
    {Q Qs : ℕ} (hadv : adv.QueryBound Q) (hadvS : adv.QueryBoundOn IsSqueezeQ Qs)
    (attempt : A → BAttemptPruned Goldilocks GoldilocksExt3 D) :
    prob (fun out l =>
        ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            batchTensorPrunedSpongeAccepts s₀ starkModel sys f (attempt out.1) = true ∧
            BatchCoveredPruned B.toBounds (attempt out.1) ∧
            BatchViolatesTensorPrunedSpongeJ s₀ starkModel sys (569 / 1024) l f (attempt out.1))
      (batchExperimentTensorStarkPrunedSponge s₀ starkModel sys B.toBounds adv attempt) [] ≤
      (Qs + B.shards * shardQueriesPrunedSponge sys B.toBounds 32 : ℕ) * ((3 / 4 : ℝ) / 2 ^ 128) +
        3 * ((Q + B.shards * shardQueriesPrunedSponge sys B.toBounds 32 : ℕ) : ℝ) ^ 2 /
          (2 * Fintype.card D) := by
  obtain ⟨hC, hZ, -, -, hN, hNp⟩ := Admissible.numericOk_sound hnum
  obtain ⟨hfixed, hheightOk, -⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
  exact soundness_verifyBatchTensorPrunedSpongeJ_sq s₀ starkModel sys (569 / 1024) B.toBounds
    hfixed hheightOk hN (Fp3Model.natCast_inj_le hNp) (by omega) (by norm_num) (by norm_num)
    (by rw [hbl]; norm_num) (L := 5) (by rw [hbl]; norm_num) (by positivity) hfslots hslots
    hcommit hquery hwidth (fun v hs => rbrSound_pcsTensorJ_v6_569 sys hbl hqn hqpow v hs)
    (roundErrJ_le_128 sys 5 hC hZ) (by positivity) hadv hadvS attempt

end Cryptix.CertiFRI.P3.GoldilocksExt3

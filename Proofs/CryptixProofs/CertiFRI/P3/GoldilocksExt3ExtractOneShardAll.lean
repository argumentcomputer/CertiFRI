import CryptixProofs.CertiFRI.Exec.Stark.ExtractOneShardAll
import CryptixProofs.CertiFRI.P3.GoldilocksExt3ExtractOneShard

/-!
# Every member that opens to the proof is a witness, over `GoldilocksExt3` at `v6`

Concrete instance of `knowledge_tensorFixed_all_sq` (`Exec/Stark/ExtractOneShardAll.lean`) at the
parameters of `knowledge_tensorFixed_v6_569_field_unique_sq`, with its hypotheses and its bound:
per-round error `(3 / 4) / 2 ^ 128 + 1 / 2 ^ 150`.
-/

namespace Cryptix.CertiFRI.P3.GoldilocksExt3

open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark
  Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.PcsRbr OracleComp Cryptix.CertiFRI.P3.Exec

variable {D : Type} [Inhabited D] [DecidableEq D] [Fintype D] [Nonempty D]
  {fslots slots width : ℕ}

/-- **Every member that opens to the proof is a witness, at `v6` over `GoldilocksExt3`, for a key
generated from the fixed traces `T`**: the probability that the one-shard verifier accepts an
attempt within the bounds while the final log is not `GoodValidU` at `θ = 569 / 1024` is at most
`(Qs + S · shardQ) · ((3 / 4) / 2 ^ 128 + 1 / 2 ^ 150) + 3 (Q + S · shardQ + fixedRootQueries) ^ 2
/ (2 |D|)`, `S = 1`. -/
theorem knowledge_tensorFixed_v6_569_all_sq (s₀ : D) (sys : System Goldilocks D)
    (T : FixedTrace Goldilocks) (B : BatchBounds)
    (hbl : sys.fri.logBlowup = 2) (hqn : 128 ≤ sys.fri.numQueries)
    (hqpow : sys.fri.queryPowBits = 20) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 5 B sys = true)
    (hT : fixedTraceOk sys T = true) (hshards1 : B.shards = 1)
    (htwo : sys.maxLogDegree + 2 ≤ 31)
    (hfslots : fslotsBound sys 3 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hcommit : sys.fri.commitPowBits ≤ width) (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : 32 ≤ width) {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width) A}
    {Q Qs : ℕ} (hadv : adv.QueryBound Q) (hadvS : adv.QueryBoundOn IsSqueezeQ Qs)
    (attempt : A → D × BAttemptPruned Goldilocks GoldilocksExt3 D) :
    prob (fun out l =>
        (∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            tensorFixedAccepts s₀ starkModel sys T f (attempt out.1) = true) ∧
          BatchCoveredPruned B.toBounds (attempt out.1).2 ∧
          ¬ GoodValidU s₀ starkModel sys T (569 / 1024) B.toBounds l (attempt out.1))
      (batchExperimentTensorFixed s₀ starkModel sys T B.toBounds adv attempt) [] ≤
      (Qs + B.shards * shardQueriesPrunedSponge sys B.toBounds 32 : ℕ) *
          ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) +
        3 * ((Q + B.shards * shardQueriesPrunedSponge sys B.toBounds 32 +
          fixedRootQueries starkModel sys T : ℕ) : ℝ) ^ 2 / (2 * Fintype.card D) := by
  obtain ⟨hC, hZ, hB, hG, hN, hNp⟩ := Admissible.numericOk_sound hnum
  obtain ⟨hfixed, hheightOk, hplain⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
  exact knowledge_tensorFixed_all_sq s₀ starkModel sys T (569 / 1024) B.toBounds hplain
    Fp3Model.two_ne_zero hfixed hheightOk (by rw [hbl]; exact htwo.trans (by decide)) hshards1 hN
    (Fp3Model.natCast_inj_le hNp) (by omega) (by norm_num) (by norm_num) (by rw [hbl]; norm_num)
    (L := 5) (by rw [hbl]; norm_num) (by positivity) hfslots hslots hcommit hquery hwidth
    (fun d v hs => rbrSound_pcsTensorJointJ_v6_569 (sys.withFixedCommit d) hbl hqn hqpow htwo v hs)
    (roundErrJ1O_le_128 sys B.toBounds hB hG hC hZ (by omega)) (by positivity) hT hadv hadvS
    attempt

end Cryptix.CertiFRI.P3.GoldilocksExt3

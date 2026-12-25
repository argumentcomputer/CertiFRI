import CryptixProofs.CertiFRI.Exec.Stark.ExtractPinnedAll
import CryptixProofs.CertiFRI.P3.GoldilocksExt3PinnedFixed

/-!
# Every candidate family is a witness, over `GoldilocksExt3` at `v6`

Concrete instance of `knowledge_pinnedFixed_all_sq` (`Exec/Stark/ExtractPinnedAll.lean`) at the
parameters of `soundness_pinnedFixed_v6_569_checked_sq`, with its hypotheses and its bound.
-/

namespace Cryptix.CertiFRI.P3.GoldilocksExt3

open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark
  Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.PcsRbr OracleComp Cryptix.CertiFRI.P3.Exec

variable {D : Type} [Inhabited D] [DecidableEq D] [Fintype D] [Nonempty D]
  {fslots slots width : ℕ}

/-- **Every candidate family is a witness, at `v6` over `GoldilocksExt3`, for a key generated
from the fixed traces `T`**: the probability that the verifier accepts while the final log is not
`GoodValid` at `θ = 569 / 1024` is at most the bound of
`soundness_pinnedFixed_v6_569_checked_sq`. -/
theorem knowledge_pinnedFixed_v6_569_all_sq (s₀ : D) (sys : System Goldilocks D)
    (T : FixedTrace Goldilocks) (B : BatchBounds)
    (hbl : sys.fri.logBlowup = 2) (hqn : 128 ≤ sys.fri.numQueries)
    (hqpow : sys.fri.queryPowBits = 20) (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 B sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hkey : balanceKeyOk Goldilocks.order B sys = true) (hT : fixedTraceOk sys T = true)
    (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hcommit : sys.fri.commitPowBits ≤ width) (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : 32 ≤ width) {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width) A}
    {Q Qs : ℕ} (hadv : adv.QueryBound Q) (hadvS : adv.QueryBoundOn IsSqueezeQ Qs)
    (attempt : A → D × PAttemptPruned Goldilocks GoldilocksExt3 D) :
    prob (fun out l =>
        (∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            pinnedFixedAccepts s₀ starkModel sys T false f (attempt out.1) = true) ∧
          BatchCoveredPinned (sys.withFixedCommit (attempt out.1).1) B.toBounds
            (attempt out.1).2 ∧
          statementOk sys (preambleClaims (attempt out.1).2.batch.preamble)
            (attempt out.1).2.batch.preamble.messages = true ∧
          ¬ GoodValid s₀ starkModel sys T (569 / 1024) B false l (attempt out.1))
      (batchExperimentPinnedFixed s₀ starkModel sys T B.toBounds false adv attempt) [] ≤
      (Qs + B.shards * shardQueriesPinnedSponge sys B.toBounds 32 : ℕ) * ((3 / 4 : ℝ) / 2 ^ 128) +
        3 * ((Q + B.shards * shardQueriesPinnedSponge sys B.toBounds 32 +
          fixedRootQueries starkModel sys T : ℕ) : ℝ) ^ 2 / (2 * Fintype.card D) := by
  obtain ⟨hC, hZ, hpin, hβ, hγ, hN, hNp⟩ := Admissible.pinningOk_sound hpinOk
  obtain ⟨hfixed, hheightOk, hplain⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
  have := fp3Model_charP
  exact knowledge_pinnedFixed_all_sq s₀ starkModel sys T (569 / 1024) B false
    (fun c hc => hplain c (Array.mem_toList_iff.mp hc)) Fp3Model.two_ne_zero
    (Admissible.mainWidthOk_sound hmainOk) hfixed hheightOk hN (Fp3Model.natCast_inj_le hNp)
    (by norm_num) (by norm_num) (by rw [hbl]; norm_num) (L := 5) (by rw [hbl]; norm_num)
    (by positivity) hfslots hslots hcommit hquery hwidth
    (fun d v hs => rbrSound_pcsTensorP_v6_569 (sys.withFixedCommit d) hbl hqn hqpow v hs)
    (fun d => roundErrP_le_128 (sys.withFixedCommit d) B.toBounds 5 hC hZ hβ hγ hpin)
    (by positivity) hkey hT hadv hadvS attempt

end Cryptix.CertiFRI.P3.GoldilocksExt3

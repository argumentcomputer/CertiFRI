import CryptixProofs.CertiFRI.P3.GoldilocksExt3PinnedFixed
import CryptixProofs.CertiFRI.P3.GoldilocksExt3JohnsonPinnedMulti

/-!
# The variable-arity pinned batch verifier over `GoldilocksExt3` for a key generated from fixed traces

Concrete instances of `soundness_pinnedFixed_sq` (`Exec/Stark/SoundnessPinnedFixed.lean`) with
variable-arity folding (`multiArity = true`), at the two multi-arity `EP1` presets of
`P3/GoldilocksExt3JohnsonPinnedMulti.lean`, per-round error `(3 / 4) / 2 ^ 128`:

* `FriParams.compact400KBBalanced`: blowup `16`, `58` queries, query proof of work `28`, arity up
  to `8`, final polynomial of length `256`; `θ = 77 / 256`, `L = 8`;
* `FriParams.ultraCompact400KBZk`: blowup `16`, `55` queries, query proof of work `30`, arity up
  to `8`, final polynomial of length `256`; `θ = 37 / 128`, `L = 10`. These are the FRI
  parameters of the zero-knowledge profile on the ordinary (non-hiding) proof shape.

The hypotheses on the system are the `Bool` checks of a key and a profile (`System.admissible`,
`Admissible.pinningOk` at `L`, `Admissible.mainWidthOk`, `balanceKeyOk`) and the shape check of
the fixed traces (`fixedTraceOk`); none of them reads the commitment to the fixed traces, and the
FRI parameters of `sys.withFixedCommit d` are those of `sys`.

## Main results

`soundness_pinnedFixed_compact400KBBalanced_checked_sq`,
`soundness_pinnedFixed_ultraCompact400KBZk_checked_sq`: for an adversary with at most `Q` queries,
at most `Qs` of them squeeze queries, an attempt is accepted with a statement that does not hold
(`BatchStatementHolds`) with probability at most
`(Qs + S · shardQ) · (3 / 4) / 2 ^ 128 + 3 (Q + S · shardQ + fixedRootQueries) ^ 2 / (2 |D|)`.
-/

namespace Cryptix.CertiFRI.P3.GoldilocksExt3

open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark
  Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.PcsRbr OracleComp Cryptix.CertiFRI.P3.Exec

variable {D : Type} [Inhabited D] [DecidableEq D] [Fintype D] [Nonempty D]
  {fslots slots width : ℕ}

/-- **The variable-arity pinned batch verifier at `FriParams.compact400KBBalanced` over
`GoldilocksExt3`, for a key generated from the fixed traces `T`, charging the squeeze queries**,
with the checks of an admissible key at `L = 8`, of integer balance and of the shape of the fixed
traces. -/
theorem soundness_pinnedFixed_compact400KBBalanced_checked_sq (s₀ : D) (sys : System Goldilocks D)
    (T : FixedTrace Goldilocks) (B : BatchBounds)
    (hfri : sys.fri = FriParams.compact400KBBalanced) (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 8 B sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hkey : balanceKeyOk Goldilocks.order B sys = true) (hT : fixedTraceOk sys T = true)
    (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hwidth : 32 ≤ width) {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width) A}
    {Q Qs : ℕ} (hadv : adv.QueryBound Q) (hadvS : adv.QueryBoundOn IsSqueezeQ Qs)
    (attempt : A → D × PAttemptPruned Goldilocks GoldilocksExt3 D) :
    prob (fun out l =>
        ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            pinnedFixedAccepts s₀ starkModel sys T true f (attempt out.1) = true ∧
            BatchCoveredPinned (sys.withFixedCommit (attempt out.1).1) B.toBounds
              (attempt out.1).2 ∧
            statementOk sys (preambleClaims (attempt out.1).2.batch.preamble)
              (attempt out.1).2.batch.preamble.messages = true ∧
            ¬ BatchStatementHolds starkModel sys T B (attempt out.1).2.batch.preamble)
      (batchExperimentPinnedFixed s₀ starkModel sys T B.toBounds true adv attempt) [] ≤
      (Qs + B.shards * shardQueriesPinnedSponge sys B.toBounds 32 : ℕ) * ((3 / 4 : ℝ) / 2 ^ 128) +
        3 * ((Q + B.shards * shardQueriesPinnedSponge sys B.toBounds 32 +
          fixedRootQueries starkModel sys T : ℕ) : ℝ) ^ 2 / (2 * Fintype.card D) := by
  obtain ⟨hC, hZ, hpin, hβ, hγ, hN, hNp⟩ := Admissible.pinningOk_sound hpinOk
  obtain ⟨hfixed, hheightOk, hplain⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
  have := fp3Model_charP
  have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
  have hlb : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
  exact soundness_pinnedFixed_sq s₀ starkModel sys T (77 / 256) B true
    (fun c hc => hplain c (Array.mem_toList_iff.mp hc)) Fp3Model.two_ne_zero
    (Admissible.mainWidthOk_sound hmainOk) hfixed hheightOk hN (Fp3Model.natCast_inj_le hNp)
    (by norm_num) (by norm_num) (by rw [hlb]; norm_num) (L := 8) (by rw [hlb]; norm_num)
    (by positivity) hfslots hslots (by rw [hfri]; exact Nat.zero_le _)
    (by rw [hfri]; dsimp only [FriParams.compact400KBBalanced]; omega) hwidth
    (fun d => ⟨hcap, fun v hs =>
      rbrSound_pcsTensorPMulti_compact400KBBalanced (sys.withFixedCommit d) hfri hcap v hs⟩)
    (fun d => roundErrP_le_128 (sys.withFixedCommit d) B.toBounds 8 hC hZ hβ hγ hpin)
    (by positivity) hkey hT hadv hadvS attempt

/-- **The variable-arity pinned batch verifier at `FriParams.ultraCompact400KBZk` over
`GoldilocksExt3`, for a key generated from the fixed traces `T`, charging the squeeze queries**,
with the checks of an admissible key at `L = 10`, of integer balance and of the shape of the fixed
traces. The FRI parameters of the zero-knowledge profile are applied to the ordinary (non-hiding)
proof shape. -/
theorem soundness_pinnedFixed_ultraCompact400KBZk_checked_sq (s₀ : D) (sys : System Goldilocks D)
    (T : FixedTrace Goldilocks) (B : BatchBounds)
    (hfri : sys.fri = FriParams.ultraCompact400KBZk) (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 10 B sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hkey : balanceKeyOk Goldilocks.order B sys = true) (hT : fixedTraceOk sys T = true)
    (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hwidth : 32 ≤ width) {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width) A}
    {Q Qs : ℕ} (hadv : adv.QueryBound Q) (hadvS : adv.QueryBoundOn IsSqueezeQ Qs)
    (attempt : A → D × PAttemptPruned Goldilocks GoldilocksExt3 D) :
    prob (fun out l =>
        ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            pinnedFixedAccepts s₀ starkModel sys T true f (attempt out.1) = true ∧
            BatchCoveredPinned (sys.withFixedCommit (attempt out.1).1) B.toBounds
              (attempt out.1).2 ∧
            statementOk sys (preambleClaims (attempt out.1).2.batch.preamble)
              (attempt out.1).2.batch.preamble.messages = true ∧
            ¬ BatchStatementHolds starkModel sys T B (attempt out.1).2.batch.preamble)
      (batchExperimentPinnedFixed s₀ starkModel sys T B.toBounds true adv attempt) [] ≤
      (Qs + B.shards * shardQueriesPinnedSponge sys B.toBounds 32 : ℕ) * ((3 / 4 : ℝ) / 2 ^ 128) +
        3 * ((Q + B.shards * shardQueriesPinnedSponge sys B.toBounds 32 +
          fixedRootQueries starkModel sys T : ℕ) : ℝ) ^ 2 / (2 * Fintype.card D) := by
  obtain ⟨hC, hZ, hpin, hβ, hγ, hN, hNp⟩ := Admissible.pinningOk_sound hpinOk
  obtain ⟨hfixed, hheightOk, hplain⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
  have := fp3Model_charP
  have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
  have hlb : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
  exact soundness_pinnedFixed_sq s₀ starkModel sys T (37 / 128) B true
    (fun c hc => hplain c (Array.mem_toList_iff.mp hc)) Fp3Model.two_ne_zero
    (Admissible.mainWidthOk_sound hmainOk) hfixed hheightOk hN (Fp3Model.natCast_inj_le hNp)
    (by norm_num) (by norm_num) (by rw [hlb]; norm_num) (L := 10) (by rw [hlb]; norm_num)
    (by positivity) hfslots hslots (by rw [hfri]; exact Nat.zero_le _)
    (by rw [hfri]; dsimp only [FriParams.ultraCompact400KBZk]; omega) hwidth
    (fun d => ⟨hcap, fun v hs =>
      rbrSound_pcsTensorPMulti_ultraCompact400KBZk (sys.withFixedCommit d) hfri hcap v hs⟩)
    (fun d => roundErrP_le_128 (sys.withFixedCommit d) B.toBounds 10 hC hZ hβ hγ hpin)
    (by positivity) hkey hT hadv hadvS attempt

end Cryptix.CertiFRI.P3.GoldilocksExt3

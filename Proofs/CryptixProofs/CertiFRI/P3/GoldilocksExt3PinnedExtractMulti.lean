import CryptixProofs.CertiFRI.Exec.Stark.ExtractPinned
import CryptixProofs.CertiFRI.Exec.Stark.ExtractPinnedAll
import CryptixProofs.CertiFRI.P3.GoldilocksExt3PinnedFixedMulti

/-!
# Straight-line extraction for the variable-arity pinned batch verifier over `GoldilocksExt3`

Concrete instances of `knowledge_pinnedFixed_unique_sq`, `knowledge_pinnedFixed_sq`
(`Exec/Stark/ExtractPinned.lean`) and `knowledge_pinnedFixed_all_sq`
(`Exec/Stark/ExtractPinnedAll.lean`) with variable-arity folding (`multiArity = true`), at the two
`EP1` presets of `P3/GoldilocksExt3PinnedFixedMulti.lean`, per-round error `(3 / 4) / 2 ^ 128`:

* `FriParams.compact400KBBalanced`: blowup `16`, `58` queries, query proof of work `28`, arity up
  to `8`; agreement `θ = 77 / 256`, Johnson list bound `L = 8`;
* `FriParams.ultraCompact400KBZk`: blowup `16`, `55` queries, query proof of work `30`, arity up
  to `8`; agreement `θ = 37 / 128`, `L = 10`, on the ordinary (non-hiding) proof shape.

The hypotheses are those of `soundness_pinnedFixed_compact400KBBalanced_checked_sq` and
`soundness_pinnedFixed_ultraCompact400KBZk_checked_sq`: `Bool` checks of a key and a profile, and
the shape check of the fixed traces. The bound is the soundness bound unchanged.

The extractor `extractPinnedFixed … θ true` is the one of the binary case run with the
variable-arity verifier: it reads the challenges `z₀`, `β`, `γ` of an accepting oracle that agrees
with the log (`extractChalsFixed`), and selects, for every pair (shard, active circuit), a tuple of
the Johnson ball at `θ` of the committed rows of the log that takes the pinned values at `z₀` and
satisfies the constraints at `β`, `γ` (`pinnedSelect`).

## Main results

* `knowledge_pinnedFixed_compact400KBBalanced_unique_sq`,
  `knowledge_pinnedFixed_ultraCompact400KBZk_unique_sq`: the extracted family is valid
  (`ExtractedValid`) except with probability the soundness bound.
* `knowledge_pinnedFixed_compact400KBBalanced_sq`, `knowledge_pinnedFixed_ultraCompact400KBZk_sq`:
  the same with `StatementWitness`.
* `knowledge_pinnedFixed_compact400KBBalanced_all_sq`,
  `knowledge_pinnedFixed_ultraCompact400KBZk_all_sq`: every candidate family is a witness
  (`GoodValid`), with the same bound.
-/

namespace Cryptix.CertiFRI.P3.GoldilocksExt3

open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark
  Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.PcsRbr OracleComp Cryptix.CertiFRI.P3.Exec

variable {D : Type} [Inhabited D] [DecidableEq D] [Fintype D] [Nonempty D]
  {fslots slots width : ℕ}

/-! ## `FriParams.compact400KBBalanced`, `θ = 77 / 256`, `L = 8` -/

/-- **Knowledge soundness of the variable-arity pinned batch verifier at
`FriParams.compact400KBBalanced` over `GoldilocksExt3`, for a key generated from the fixed traces
`T`, with uniqueness of the extracted stage-1 tuples.** -/
theorem knowledge_pinnedFixed_compact400KBBalanced_unique_sq (s₀ : D) (sys : System Goldilocks D)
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
        (∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            pinnedFixedAccepts s₀ starkModel sys T true f (attempt out.1) = true) ∧
          BatchCoveredPinned (sys.withFixedCommit (attempt out.1).1) B.toBounds
            (attempt out.1).2 ∧
          statementOk sys (preambleClaims (attempt out.1).2.batch.preamble)
            (attempt out.1).2.batch.preamble.messages = true ∧
          ¬ ExtractedValid s₀ starkModel sys T (77 / 256) B true l (attempt out.1))
      (batchExperimentPinnedFixed s₀ starkModel sys T B.toBounds true adv attempt) [] ≤
      (Qs + B.shards * shardQueriesPinnedSponge sys B.toBounds 32 : ℕ) * ((3 / 4 : ℝ) / 2 ^ 128) +
        3 * ((Q + B.shards * shardQueriesPinnedSponge sys B.toBounds 32 +
          fixedRootQueries starkModel sys T : ℕ) : ℝ) ^ 2 / (2 * Fintype.card D) := by
  obtain ⟨hC, hZ, hpin, hβ, hγ, hN, hNp⟩ := Admissible.pinningOk_sound hpinOk
  obtain ⟨hfixed, hheightOk, hplain⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
  have := fp3Model_charP
  have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
  have hlb : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
  exact knowledge_pinnedFixed_unique_sq s₀ starkModel sys T (77 / 256) B true
    (fun c hc => hplain c (Array.mem_toList_iff.mp hc)) Fp3Model.two_ne_zero
    (Admissible.mainWidthOk_sound hmainOk) hfixed hheightOk hN (Fp3Model.natCast_inj_le hNp)
    (by norm_num) (by norm_num) (by rw [hlb]; norm_num) (L := 8) (by rw [hlb]; norm_num)
    (by positivity) hfslots hslots (by rw [hfri]; exact Nat.zero_le _)
    (by rw [hfri]; dsimp only [FriParams.compact400KBBalanced]; omega) hwidth
    (fun d => ⟨hcap, fun v hs =>
      rbrSound_pcsTensorPMulti_compact400KBBalanced (sys.withFixedCommit d) hfri hcap v hs⟩)
    (fun d => roundErrP_le_128 (sys.withFixedCommit d) B.toBounds 8 hC hZ hβ hγ hpin)
    (by positivity) hkey hT hadv hadvS attempt

/-- **Knowledge soundness of the variable-arity pinned batch verifier at
`FriParams.compact400KBBalanced` over `GoldilocksExt3`, for a key generated from the fixed traces
`T`**: the bound of `soundness_pinnedFixed_compact400KBBalanced_checked_sq` for the event that the
verifier accepts while the extracted family does not witness the statement. -/
theorem knowledge_pinnedFixed_compact400KBBalanced_sq (s₀ : D) (sys : System Goldilocks D)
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
        (∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            pinnedFixedAccepts s₀ starkModel sys T true f (attempt out.1) = true) ∧
          BatchCoveredPinned (sys.withFixedCommit (attempt out.1).1) B.toBounds
            (attempt out.1).2 ∧
          statementOk sys (preambleClaims (attempt out.1).2.batch.preamble)
            (attempt out.1).2.batch.preamble.messages = true ∧
          ¬ StatementWitness starkModel sys T B (attempt out.1).2.batch.preamble
            (extractPinnedFixed s₀ starkModel sys T (77 / 256) true l (attempt out.1)))
      (batchExperimentPinnedFixed s₀ starkModel sys T B.toBounds true adv attempt) [] ≤
      (Qs + B.shards * shardQueriesPinnedSponge sys B.toBounds 32 : ℕ) * ((3 / 4 : ℝ) / 2 ^ 128) +
        3 * ((Q + B.shards * shardQueriesPinnedSponge sys B.toBounds 32 +
          fixedRootQueries starkModel sys T : ℕ) : ℝ) ^ 2 / (2 * Fintype.card D) :=
  (prob_mono (fun _ _ ⟨hacc, hcov, hstmt, hnot⟩ => ⟨hacc, hcov, hstmt, fun h => hnot h.1⟩) _ _).trans
    (knowledge_pinnedFixed_compact400KBBalanced_unique_sq s₀ sys T B hfri hadm hpinOk hmainOk hkey
      hT hfslots hslots hwidth hadv hadvS attempt)

/-- **Every candidate family is a witness, at `FriParams.compact400KBBalanced` over
`GoldilocksExt3`, for a key generated from the fixed traces `T`**: the probability that the
variable-arity verifier accepts while the final log is not `GoodValid` at `θ = 77 / 256` is at
most the bound of `soundness_pinnedFixed_compact400KBBalanced_checked_sq`. -/
theorem knowledge_pinnedFixed_compact400KBBalanced_all_sq (s₀ : D) (sys : System Goldilocks D)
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
        (∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            pinnedFixedAccepts s₀ starkModel sys T true f (attempt out.1) = true) ∧
          BatchCoveredPinned (sys.withFixedCommit (attempt out.1).1) B.toBounds
            (attempt out.1).2 ∧
          statementOk sys (preambleClaims (attempt out.1).2.batch.preamble)
            (attempt out.1).2.batch.preamble.messages = true ∧
          ¬ GoodValid s₀ starkModel sys T (77 / 256) B true l (attempt out.1))
      (batchExperimentPinnedFixed s₀ starkModel sys T B.toBounds true adv attempt) [] ≤
      (Qs + B.shards * shardQueriesPinnedSponge sys B.toBounds 32 : ℕ) * ((3 / 4 : ℝ) / 2 ^ 128) +
        3 * ((Q + B.shards * shardQueriesPinnedSponge sys B.toBounds 32 +
          fixedRootQueries starkModel sys T : ℕ) : ℝ) ^ 2 / (2 * Fintype.card D) := by
  obtain ⟨hC, hZ, hpin, hβ, hγ, hN, hNp⟩ := Admissible.pinningOk_sound hpinOk
  obtain ⟨hfixed, hheightOk, hplain⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
  have := fp3Model_charP
  have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
  have hlb : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
  exact knowledge_pinnedFixed_all_sq s₀ starkModel sys T (77 / 256) B true
    (fun c hc => hplain c (Array.mem_toList_iff.mp hc)) Fp3Model.two_ne_zero
    (Admissible.mainWidthOk_sound hmainOk) hfixed hheightOk hN (Fp3Model.natCast_inj_le hNp)
    (by norm_num) (by norm_num) (by rw [hlb]; norm_num) (L := 8) (by rw [hlb]; norm_num)
    (by positivity) hfslots hslots (by rw [hfri]; exact Nat.zero_le _)
    (by rw [hfri]; dsimp only [FriParams.compact400KBBalanced]; omega) hwidth
    (fun d => ⟨hcap, fun v hs =>
      rbrSound_pcsTensorPMulti_compact400KBBalanced (sys.withFixedCommit d) hfri hcap v hs⟩)
    (fun d => roundErrP_le_128 (sys.withFixedCommit d) B.toBounds 8 hC hZ hβ hγ hpin)
    (by positivity) hkey hT hadv hadvS attempt

/-! ## `FriParams.ultraCompact400KBZk`, `θ = 37 / 128`, `L = 10` -/

/-- **Knowledge soundness of the variable-arity pinned batch verifier at
`FriParams.ultraCompact400KBZk` over `GoldilocksExt3`, for a key generated from the fixed traces
`T`, with uniqueness of the extracted stage-1 tuples.** The FRI parameters of the zero-knowledge
profile on the ordinary (non-hiding) proof shape. -/
theorem knowledge_pinnedFixed_ultraCompact400KBZk_unique_sq (s₀ : D) (sys : System Goldilocks D)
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
        (∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            pinnedFixedAccepts s₀ starkModel sys T true f (attempt out.1) = true) ∧
          BatchCoveredPinned (sys.withFixedCommit (attempt out.1).1) B.toBounds
            (attempt out.1).2 ∧
          statementOk sys (preambleClaims (attempt out.1).2.batch.preamble)
            (attempt out.1).2.batch.preamble.messages = true ∧
          ¬ ExtractedValid s₀ starkModel sys T (37 / 128) B true l (attempt out.1))
      (batchExperimentPinnedFixed s₀ starkModel sys T B.toBounds true adv attempt) [] ≤
      (Qs + B.shards * shardQueriesPinnedSponge sys B.toBounds 32 : ℕ) * ((3 / 4 : ℝ) / 2 ^ 128) +
        3 * ((Q + B.shards * shardQueriesPinnedSponge sys B.toBounds 32 +
          fixedRootQueries starkModel sys T : ℕ) : ℝ) ^ 2 / (2 * Fintype.card D) := by
  obtain ⟨hC, hZ, hpin, hβ, hγ, hN, hNp⟩ := Admissible.pinningOk_sound hpinOk
  obtain ⟨hfixed, hheightOk, hplain⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
  have := fp3Model_charP
  have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
  have hlb : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
  exact knowledge_pinnedFixed_unique_sq s₀ starkModel sys T (37 / 128) B true
    (fun c hc => hplain c (Array.mem_toList_iff.mp hc)) Fp3Model.two_ne_zero
    (Admissible.mainWidthOk_sound hmainOk) hfixed hheightOk hN (Fp3Model.natCast_inj_le hNp)
    (by norm_num) (by norm_num) (by rw [hlb]; norm_num) (L := 10) (by rw [hlb]; norm_num)
    (by positivity) hfslots hslots (by rw [hfri]; exact Nat.zero_le _)
    (by rw [hfri]; dsimp only [FriParams.ultraCompact400KBZk]; omega) hwidth
    (fun d => ⟨hcap, fun v hs =>
      rbrSound_pcsTensorPMulti_ultraCompact400KBZk (sys.withFixedCommit d) hfri hcap v hs⟩)
    (fun d => roundErrP_le_128 (sys.withFixedCommit d) B.toBounds 10 hC hZ hβ hγ hpin)
    (by positivity) hkey hT hadv hadvS attempt

/-- **Knowledge soundness of the variable-arity pinned batch verifier at
`FriParams.ultraCompact400KBZk` over `GoldilocksExt3`, for a key generated from the fixed traces
`T`**: the bound of `soundness_pinnedFixed_ultraCompact400KBZk_checked_sq` for the event that the
verifier accepts while the extracted family does not witness the statement. Non-hiding proof
shape. -/
theorem knowledge_pinnedFixed_ultraCompact400KBZk_sq (s₀ : D) (sys : System Goldilocks D)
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
        (∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            pinnedFixedAccepts s₀ starkModel sys T true f (attempt out.1) = true) ∧
          BatchCoveredPinned (sys.withFixedCommit (attempt out.1).1) B.toBounds
            (attempt out.1).2 ∧
          statementOk sys (preambleClaims (attempt out.1).2.batch.preamble)
            (attempt out.1).2.batch.preamble.messages = true ∧
          ¬ StatementWitness starkModel sys T B (attempt out.1).2.batch.preamble
            (extractPinnedFixed s₀ starkModel sys T (37 / 128) true l (attempt out.1)))
      (batchExperimentPinnedFixed s₀ starkModel sys T B.toBounds true adv attempt) [] ≤
      (Qs + B.shards * shardQueriesPinnedSponge sys B.toBounds 32 : ℕ) * ((3 / 4 : ℝ) / 2 ^ 128) +
        3 * ((Q + B.shards * shardQueriesPinnedSponge sys B.toBounds 32 +
          fixedRootQueries starkModel sys T : ℕ) : ℝ) ^ 2 / (2 * Fintype.card D) :=
  (prob_mono (fun _ _ ⟨hacc, hcov, hstmt, hnot⟩ => ⟨hacc, hcov, hstmt, fun h => hnot h.1⟩) _ _).trans
    (knowledge_pinnedFixed_ultraCompact400KBZk_unique_sq s₀ sys T B hfri hadm hpinOk hmainOk hkey
      hT hfslots hslots hwidth hadv hadvS attempt)

/-- **Every candidate family is a witness, at `FriParams.ultraCompact400KBZk` over
`GoldilocksExt3`, for a key generated from the fixed traces `T`**: the probability that the
variable-arity verifier accepts while the final log is not `GoodValid` at `θ = 37 / 128` is at
most the bound of `soundness_pinnedFixed_ultraCompact400KBZk_checked_sq`. -/
theorem knowledge_pinnedFixed_ultraCompact400KBZk_all_sq (s₀ : D) (sys : System Goldilocks D)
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
        (∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            pinnedFixedAccepts s₀ starkModel sys T true f (attempt out.1) = true) ∧
          BatchCoveredPinned (sys.withFixedCommit (attempt out.1).1) B.toBounds
            (attempt out.1).2 ∧
          statementOk sys (preambleClaims (attempt out.1).2.batch.preamble)
            (attempt out.1).2.batch.preamble.messages = true ∧
          ¬ GoodValid s₀ starkModel sys T (37 / 128) B true l (attempt out.1))
      (batchExperimentPinnedFixed s₀ starkModel sys T B.toBounds true adv attempt) [] ≤
      (Qs + B.shards * shardQueriesPinnedSponge sys B.toBounds 32 : ℕ) * ((3 / 4 : ℝ) / 2 ^ 128) +
        3 * ((Q + B.shards * shardQueriesPinnedSponge sys B.toBounds 32 +
          fixedRootQueries starkModel sys T : ℕ) : ℝ) ^ 2 / (2 * Fintype.card D) := by
  obtain ⟨hC, hZ, hpin, hβ, hγ, hN, hNp⟩ := Admissible.pinningOk_sound hpinOk
  obtain ⟨hfixed, hheightOk, hplain⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
  have := fp3Model_charP
  have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
  have hlb : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
  exact knowledge_pinnedFixed_all_sq s₀ starkModel sys T (37 / 128) B true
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

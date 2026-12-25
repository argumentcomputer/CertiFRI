import CryptixProofs.CertiFRI.Exec.Stark.SingleMulti
import CryptixProofs.CertiFRI.P3.GoldilocksExt3OneShardFieldMulti
import CryptixProofs.CertiFRI.P3.VerifyBytesPinnedNoFixed

/-!
# The variable-arity single-proof verifier over `GoldilocksExt3`

Concrete instances of the theorems of `Exec/Stark/SingleMulti.lean` at the three 8-ary presets
(`compact400KBBalanced`: `θ = 77 / 256`, `L = 8`, height `2 ^ 28`; `ultraCompact400KBZk`:
`θ = 37 / 128`, `L = 10`, height `2 ^ 27`; `compact400KBFast`: `θ = 79 / 256`, `L = 8`, height
`2 ^ 28`), per-round error `(3 / 4) / 2 ^ 128`. The hypotheses are those of the one-shard batch
instances (`P3/GoldilocksExt3OneShardFixedMulti.lean`, `P3/GoldilocksExt3OneShardFieldMulti.lean`,
`P3/UnpinnedMultiFast.lean`): the `Bool` checks `System.admissible` and `Admissible.numericOk`,
one shard, and the height cap. The bounds are those of the batch instances at `B.shards = 1`.

## Main results

For each preset `P`:

* `soundness_singleTensorFixedMulti_P_checked_sq`: a key generated from fixed traces, with the
  key check of integer balance; the event that an accepted attempt whose claims pass
  `statementOk` fails `OneShardStatementHolds`.
* `soundness_singleTensorFixedMultiField_P_checked_sq`: a key generated from fixed traces; the
  event that an accepted attempt fails `OneShardStatementHoldsField`.
* `soundness_verifyTensorMultiArityPrunedSpongeJ1_P_checked_sq`: a fixed system; the event that an
  accepted proof has no tuple of its Johnson ball satisfying the constraints and balance in the
  field (`ViolatesOrUnbalancedTensorPrunedSpongeJ1`).
* `soundness_singleNoFixedField_P_checked_sq`: a fixed system without preprocessed indices; the
  event that an accepted proof fails `OneShardStatementHoldsField` for the empty fixed traces.
-/

namespace Cryptix.CertiFRI.P3.GoldilocksExt3

open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark
  Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.PcsRbr OracleComp Cryptix.CertiFRI.P3.Exec

/-! ## Systems without preprocessed indices -/

section NoFixed

open Cryptix.CertiFRI.P3.VerifyBytesPinnedNoFixed

/-- **Outside the single-proof violation event, the field statement holds**, for a system without
preprocessed indices: a tuple of the Johnson ball of the proof satisfying the constraints and
balance in the field gives `OneShardStatementHoldsField` for the empty fixed traces, whose fixed
conjunct is vacuous. -/
theorem oneShardStatementHoldsField_of_not_violatesSingle {B : BatchBounds}
    {sys : System Goldilocks Digest}
    (hnf : sys.preprocessedIndices.all Option.isNone = true)
    {a : SAttemptPruned Goldilocks GoldilocksExt3 Digest}
    (hpre : PreOk sys B.toBounds a.preamble)
    {s₀ : Digest} {θ : ℝ} {fslots slots width : ℕ}
    {l : Log (STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width)}
    {f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width x}
    (h : ¬ ViolatesOrUnbalancedTensorPrunedSpongeJ1 s₀ starkModel sys θ l f a) :
    OneShardStatementHoldsField starkModel sys (emptyTrace sys) B a.preamble := by
  obtain ⟨V, hVball, hVok, hVbal⟩ := Classical.not_not.mp h
  exact ⟨_, fieldWitness_oneShardTuple hpre rfl (fun i j => hVball.1 i j)
    (fun i hfix => by
      rw [preprocessedIndices_getD_eq_none hnf] at hfix
      exact absurd hfix (by simp)) hVok hVbal⟩

end NoFixed

variable {D : Type} [Inhabited D] [DecidableEq D] [Fintype D] [Nonempty D]
  {fslots slots width : ℕ}

/-! ## `FriParams.compact400KBBalanced` -/

/-- **The variable-arity single-proof verifier at `FriParams.compact400KBBalanced` over
`GoldilocksExt3`, for a key generated from the fixed traces `T`, charging the squeeze queries.**
With the checks of an admissible key, of the numeric bounds at `L = 8`, of integer balance for one
shard, of the shape of the fixed traces and traces of height at most `2 ^ 28`: for an adversary
with at most `Q` queries, at most `Qs` of them squeeze queries, the probability that the verifier
accepts an attempt `(d, a)` with `a` within the bounds and claims that pass `statementOk`, whose
statement does not hold, is at most
`(Qs + shardQ) · (3 / 4) / 2 ^ 128 + 3 (Q + shardQ + fixedRootQueries) ^ 2 / (2 |D|)`. -/
theorem soundness_singleTensorFixedMulti_compact400KBBalanced_checked_sq (s₀ : D)
    (sys : System Goldilocks D) (T : FixedTrace Goldilocks) (B : BatchBounds)
    (hfri : sys.fri = FriParams.compact400KBBalanced) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 B sys = true)
    (hkey : oneShardBalanceKeyOk Goldilocks.order B sys = true)
    (hT : fixedTraceOk sys T = true) (hshards1 : B.shards = 1)
    (htwo : sys.maxLogDegree + 4 ≤ 32)
    (hfslots : fslotsBound sys 3 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hwidth : 32 ≤ width) {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width) A}
    {Q Qs : ℕ} (hadv : adv.QueryBound Q) (hadvS : adv.QueryBoundOn IsSqueezeQ Qs)
    (attempt : A → D × SAttemptPruned Goldilocks GoldilocksExt3 D) :
    have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
    prob (fun out l =>
        ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            singleTensorFixedMultiAccepts s₀ starkModel sys T f (attempt out.1) = true ∧
            CoveredPruned B.toBounds (attempt out.1).2 ∧
            statementOk sys (preambleClaims (attempt out.1).2.preamble)
              (attempt out.1).2.preamble.messages = true ∧
            ¬ OneShardStatementHolds starkModel sys T B (attempt out.1).2.preamble)
      (experimentTensorMultiFixedSingle s₀ starkModel sys T hcap B.toBounds adv attempt) [] ≤
      (Qs + shardQueriesPrunedSponge sys B.toBounds 32 : ℕ) * ((3 / 4 : ℝ) / 2 ^ 128) +
        3 * ((Q + shardQueriesPrunedSponge sys B.toBounds 32 +
          fixedRootQueries starkModel sys T : ℕ) : ℝ) ^ 2 / (2 * Fintype.card D) := by
  intro hcap
  obtain ⟨hC, hZ, hB, hG, hN, hNp⟩ := Admissible.numericOk_sound hnum
  obtain ⟨hfixed, hheightOk, hplain⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
  have := fp3Model_charP
  have hlb : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
  exact soundness_singleTensorFixedMulti_sq s₀ starkModel sys T (77 / 256) hcap B hplain
    Fp3Model.two_ne_zero hfixed hheightOk (by rw [hlb]; exact htwo) hshards1.ge hN
    (Fp3Model.natCast_inj_le hNp) (by omega) (by norm_num) (by norm_num) (by rw [hlb]; norm_num)
    (L := 8) (by rw [hlb]; norm_num) (by positivity) hfslots hslots
    (by rw [hfri]; exact Nat.zero_le _)
    (by rw [hfri]; dsimp only [FriParams.compact400KBBalanced]; omega) hwidth
    (fun d v hs => rbrSound_pcsTensorMultiJointJ_compact400KBBalanced (sys.withFixedCommit d) hfri
      hcap v hs)
    (roundErrJ1_le_128 sys B.toBounds 8 hB hG hC hZ) (by positivity) hkey hT hadv hadvS attempt

/-- **The variable-arity single-proof verifier at `FriParams.compact400KBBalanced` over
`GoldilocksExt3`, for a key generated from the fixed traces `T`, with lookup balance in the field,
charging the squeeze queries.** The hypotheses of
`soundness_singleTensorFixedMulti_compact400KBBalanced_checked_sq` without `oneShardBalanceKeyOk`;
the event is that an attempt `(d, a)` with `a` within the bounds is accepted while
`OneShardStatementHoldsField` fails. Same bound. -/
theorem soundness_singleTensorFixedMultiField_compact400KBBalanced_checked_sq (s₀ : D)
    (sys : System Goldilocks D) (T : FixedTrace Goldilocks) (B : BatchBounds)
    (hfri : sys.fri = FriParams.compact400KBBalanced) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 B sys = true)
    (hT : fixedTraceOk sys T = true) (hshards1 : B.shards = 1)
    (htwo : sys.maxLogDegree + 4 ≤ 32)
    (hfslots : fslotsBound sys 3 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hwidth : 32 ≤ width) {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width) A}
    {Q Qs : ℕ} (hadv : adv.QueryBound Q) (hadvS : adv.QueryBoundOn IsSqueezeQ Qs)
    (attempt : A → D × SAttemptPruned Goldilocks GoldilocksExt3 D) :
    have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
    prob (fun out l =>
        ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            singleTensorFixedMultiAccepts s₀ starkModel sys T f (attempt out.1) = true ∧
            CoveredPruned B.toBounds (attempt out.1).2 ∧
            ¬ OneShardStatementHoldsField starkModel sys T B (attempt out.1).2.preamble)
      (experimentTensorMultiFixedSingle s₀ starkModel sys T hcap B.toBounds adv attempt) [] ≤
      (Qs + shardQueriesPrunedSponge sys B.toBounds 32 : ℕ) * ((3 / 4 : ℝ) / 2 ^ 128) +
        3 * ((Q + shardQueriesPrunedSponge sys B.toBounds 32 +
          fixedRootQueries starkModel sys T : ℕ) : ℝ) ^ 2 / (2 * Fintype.card D) := by
  intro hcap
  obtain ⟨hC, hZ, hB, hG, hN, hNp⟩ := Admissible.numericOk_sound hnum
  obtain ⟨hfixed, hheightOk, hplain⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
  have hlb : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
  exact soundness_singleTensorFixedMultiField_sq s₀ starkModel sys T (77 / 256) hcap B hplain
    Fp3Model.two_ne_zero hfixed hheightOk (by rw [hlb]; exact htwo) hshards1.ge hN
    (Fp3Model.natCast_inj_le hNp) (by omega) (by norm_num) (by norm_num) (by rw [hlb]; norm_num)
    (L := 8) (by rw [hlb]; norm_num) (by positivity) hfslots hslots
    (by rw [hfri]; exact Nat.zero_le _)
    (by rw [hfri]; dsimp only [FriParams.compact400KBBalanced]; omega) hwidth
    (fun d v hs => rbrSound_pcsTensorMultiJointJ_compact400KBBalanced (sys.withFixedCommit d) hfri
      hcap v hs)
    (roundErrJ1_le_128 sys B.toBounds 8 hB hG hC hZ) (by positivity) hT hadv hadvS attempt

/-- `soundness_verifyTensorMultiArityPrunedSpongeJ1_compact400KBBalanced_checked_sq`, for the shape check with any quotient-domain bound `qlog` (`Stark.shapeOkWith`). -/
theorem soundness_verifyTensorMultiArityPrunedSpongeJ1_compact400KBBalanced_checked_sqWith {qlog : Stark.Circuit Goldilocks → ℕ} (s₀ : D)
    (sys : System Goldilocks D) (B : BatchBounds)
    (hfri : sys.fri = FriParams.compact400KBBalanced) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 B sys = true) (hshards1 : B.shards = 1)
    (htwo : sys.maxLogDegree + 4 ≤ 32)
    (hfslots : fslotsBound sys 3 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hwidth : 32 ≤ width) {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width) A}
    {Q Qs : ℕ} (hadv : adv.QueryBound Q) (hadvS : adv.QueryBoundOn IsSqueezeQ Qs)
    (attempt : A → SAttemptPruned Goldilocks GoldilocksExt3 D) :
    have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
    prob (fun out l =>
        ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            verifyTensorMultiArityPrunedSpongeAcceptsWith (qlog := qlog) s₀ starkModel sys f (attempt out.1) = true ∧
            CoveredPruned B.toBounds (attempt out.1) ∧
            ViolatesOrUnbalancedTensorPrunedSpongeJ1 s₀ starkModel sys (77 / 256) l f
              (attempt out.1))
      (experimentTensorMultiStarkPrunedSponge s₀ starkModel sys hcap B.toBounds adv attempt) [] ≤
      (Qs + shardQueriesPrunedSponge sys B.toBounds 32 : ℕ) * ((3 / 4 : ℝ) / 2 ^ 128) +
        3 * ((Q + shardQueriesPrunedSponge sys B.toBounds 32 : ℕ) : ℝ) ^ 2 /
          (2 * Fintype.card D) := by
  intro hcap
  obtain ⟨hC, hZ, hB, hG, hN, hNp⟩ := Admissible.numericOk_sound hnum
  obtain ⟨hfixed, hheightOk, hplain⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
  have hlb : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
  exact (soundness_verifyTensorMultiArityPrunedSpongeJ1_sqWith (qlog := qlog)) s₀ starkModel sys hcap (77 / 256)
    B.toBounds hplain Fp3Model.two_ne_zero hfixed hheightOk (by rw [hlb]; exact htwo)
    hshards1.ge hN (Fp3Model.natCast_inj_le hNp) (by omega) (by norm_num) (by norm_num)
    (by rw [hlb]; norm_num) (L := 8) (by rw [hlb]; norm_num) (by positivity) hfslots hslots
    (by rw [hfri]; exact Nat.zero_le _)
    (by rw [hfri]; dsimp only [FriParams.compact400KBBalanced]; omega) hwidth
    (fun v hs => rbrSound_pcsTensorMultiJointJ_compact400KBBalanced sys hfri hcap v hs)
    (roundErrJ1_le_128 sys B.toBounds 8 hB hG hC hZ) (by positivity) hadv hadvS attempt

/-- **The variable-arity single-proof verifier at `FriParams.compact400KBBalanced` over
`GoldilocksExt3`, for a fixed system, with constraints and lookup balance in the field, charging
the squeeze queries.** The bound is
`(Qs + shardQ) · (3 / 4) / 2 ^ 128 + 3 (Q + shardQ) ^ 2 / (2 |D|)`. -/
theorem soundness_verifyTensorMultiArityPrunedSpongeJ1_compact400KBBalanced_checked_sq (s₀ : D)
    (sys : System Goldilocks D) (B : BatchBounds)
    (hfri : sys.fri = FriParams.compact400KBBalanced) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 B sys = true) (hshards1 : B.shards = 1)
    (htwo : sys.maxLogDegree + 4 ≤ 32)
    (hfslots : fslotsBound sys 3 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hwidth : 32 ≤ width) {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width) A}
    {Q Qs : ℕ} (hadv : adv.QueryBound Q) (hadvS : adv.QueryBoundOn IsSqueezeQ Qs)
    (attempt : A → SAttemptPruned Goldilocks GoldilocksExt3 D) :
    have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
    prob (fun out l =>
        ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            verifyTensorMultiArityPrunedSpongeAccepts s₀ starkModel sys f (attempt out.1) = true ∧
            CoveredPruned B.toBounds (attempt out.1) ∧
            ViolatesOrUnbalancedTensorPrunedSpongeJ1 s₀ starkModel sys (77 / 256) l f
              (attempt out.1))
      (experimentTensorMultiStarkPrunedSponge s₀ starkModel sys hcap B.toBounds adv attempt) [] ≤
      (Qs + shardQueriesPrunedSponge sys B.toBounds 32 : ℕ) * ((3 / 4 : ℝ) / 2 ^ 128) +
        3 * ((Q + shardQueriesPrunedSponge sys B.toBounds 32 : ℕ) : ℝ) ^ 2 /
          (2 * Fintype.card D) :=
  soundness_verifyTensorMultiArityPrunedSpongeJ1_compact400KBBalanced_checked_sqWith (qlog := Stark.quotientLog) (s₀ := s₀) (sys := sys) (B := B) (hfri := hfri) (hadm := hadm) (hnum := hnum) (hshards1 := hshards1) (htwo := htwo) (hfslots := hfslots) (hslots := hslots) (hwidth := hwidth) (hadv := hadv) (hadvS := hadvS) (attempt := attempt)

/-! ## `FriParams.ultraCompact400KBZk` -/

/-- **The variable-arity single-proof verifier at `FriParams.ultraCompact400KBZk` over
`GoldilocksExt3`, for a key generated from the fixed traces `T`, charging the squeeze queries.**
As `soundness_singleTensorFixedMulti_compact400KBBalanced_checked_sq`, with the numeric bounds at
`L = 10` and traces of height at most `2 ^ 27`. -/
theorem soundness_singleTensorFixedMulti_ultraCompact400KBZk_checked_sq (s₀ : D)
    (sys : System Goldilocks D) (T : FixedTrace Goldilocks) (B : BatchBounds)
    (hfri : sys.fri = FriParams.ultraCompact400KBZk) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 10 B sys = true)
    (hkey : oneShardBalanceKeyOk Goldilocks.order B sys = true)
    (hT : fixedTraceOk sys T = true) (hshards1 : B.shards = 1)
    (htwo : sys.maxLogDegree + 4 ≤ 31)
    (hfslots : fslotsBound sys 3 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hwidth : 32 ≤ width) {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width) A}
    {Q Qs : ℕ} (hadv : adv.QueryBound Q) (hadvS : adv.QueryBoundOn IsSqueezeQ Qs)
    (attempt : A → D × SAttemptPruned Goldilocks GoldilocksExt3 D) :
    have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
    prob (fun out l =>
        ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            singleTensorFixedMultiAccepts s₀ starkModel sys T f (attempt out.1) = true ∧
            CoveredPruned B.toBounds (attempt out.1).2 ∧
            statementOk sys (preambleClaims (attempt out.1).2.preamble)
              (attempt out.1).2.preamble.messages = true ∧
            ¬ OneShardStatementHolds starkModel sys T B (attempt out.1).2.preamble)
      (experimentTensorMultiFixedSingle s₀ starkModel sys T hcap B.toBounds adv attempt) [] ≤
      (Qs + shardQueriesPrunedSponge sys B.toBounds 32 : ℕ) * ((3 / 4 : ℝ) / 2 ^ 128) +
        3 * ((Q + shardQueriesPrunedSponge sys B.toBounds 32 +
          fixedRootQueries starkModel sys T : ℕ) : ℝ) ^ 2 / (2 * Fintype.card D) := by
  intro hcap
  obtain ⟨hC, hZ, hB, hG, hN, hNp⟩ := Admissible.numericOk_sound hnum
  obtain ⟨hfixed, hheightOk, hplain⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
  have := fp3Model_charP
  have hlb : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
  exact soundness_singleTensorFixedMulti_sq s₀ starkModel sys T (37 / 128) hcap B hplain
    Fp3Model.two_ne_zero hfixed hheightOk (by rw [hlb]; exact htwo.trans (by decide)) hshards1.ge
    hN (Fp3Model.natCast_inj_le hNp) (by omega) (by norm_num) (by norm_num)
    (by rw [hlb]; norm_num) (L := 10) (by rw [hlb]; norm_num) (by positivity) hfslots hslots
    (by rw [hfri]; exact Nat.zero_le _)
    (by rw [hfri]; dsimp only [FriParams.ultraCompact400KBZk]; omega) hwidth
    (fun d v hs => rbrSound_pcsTensorMultiJointJ_ultraCompact400KBZk (sys.withFixedCommit d) hfri
      hcap htwo v hs)
    (roundErrJ1_le_128 sys B.toBounds 10 hB hG hC hZ) (by positivity) hkey hT hadv hadvS attempt

/-- **The variable-arity single-proof verifier at `FriParams.ultraCompact400KBZk` over
`GoldilocksExt3`, for a key generated from the fixed traces `T`, with lookup balance in the field,
charging the squeeze queries.** The hypotheses of
`soundness_singleTensorFixedMulti_ultraCompact400KBZk_checked_sq` without `oneShardBalanceKeyOk`;
the event is that an attempt `(d, a)` with `a` within the bounds is accepted while
`OneShardStatementHoldsField` fails. Same bound. -/
theorem soundness_singleTensorFixedMultiField_ultraCompact400KBZk_checked_sq (s₀ : D)
    (sys : System Goldilocks D) (T : FixedTrace Goldilocks) (B : BatchBounds)
    (hfri : sys.fri = FriParams.ultraCompact400KBZk) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 10 B sys = true)
    (hT : fixedTraceOk sys T = true) (hshards1 : B.shards = 1)
    (htwo : sys.maxLogDegree + 4 ≤ 31)
    (hfslots : fslotsBound sys 3 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hwidth : 32 ≤ width) {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width) A}
    {Q Qs : ℕ} (hadv : adv.QueryBound Q) (hadvS : adv.QueryBoundOn IsSqueezeQ Qs)
    (attempt : A → D × SAttemptPruned Goldilocks GoldilocksExt3 D) :
    have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
    prob (fun out l =>
        ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            singleTensorFixedMultiAccepts s₀ starkModel sys T f (attempt out.1) = true ∧
            CoveredPruned B.toBounds (attempt out.1).2 ∧
            ¬ OneShardStatementHoldsField starkModel sys T B (attempt out.1).2.preamble)
      (experimentTensorMultiFixedSingle s₀ starkModel sys T hcap B.toBounds adv attempt) [] ≤
      (Qs + shardQueriesPrunedSponge sys B.toBounds 32 : ℕ) * ((3 / 4 : ℝ) / 2 ^ 128) +
        3 * ((Q + shardQueriesPrunedSponge sys B.toBounds 32 +
          fixedRootQueries starkModel sys T : ℕ) : ℝ) ^ 2 / (2 * Fintype.card D) := by
  intro hcap
  obtain ⟨hC, hZ, hB, hG, hN, hNp⟩ := Admissible.numericOk_sound hnum
  obtain ⟨hfixed, hheightOk, hplain⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
  have hlb : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
  exact soundness_singleTensorFixedMultiField_sq s₀ starkModel sys T (37 / 128) hcap B hplain
    Fp3Model.two_ne_zero hfixed hheightOk (by rw [hlb]; exact htwo.trans (by decide)) hshards1.ge
    hN (Fp3Model.natCast_inj_le hNp) (by omega) (by norm_num) (by norm_num)
    (by rw [hlb]; norm_num) (L := 10) (by rw [hlb]; norm_num) (by positivity) hfslots hslots
    (by rw [hfri]; exact Nat.zero_le _)
    (by rw [hfri]; dsimp only [FriParams.ultraCompact400KBZk]; omega) hwidth
    (fun d v hs => rbrSound_pcsTensorMultiJointJ_ultraCompact400KBZk (sys.withFixedCommit d) hfri
      hcap htwo v hs)
    (roundErrJ1_le_128 sys B.toBounds 10 hB hG hC hZ) (by positivity) hT hadv hadvS attempt

/-- `soundness_verifyTensorMultiArityPrunedSpongeJ1_ultraCompact400KBZk_checked_sq`, for the shape check with any quotient-domain bound `qlog` (`Stark.shapeOkWith`). -/
theorem soundness_verifyTensorMultiArityPrunedSpongeJ1_ultraCompact400KBZk_checked_sqWith {qlog : Stark.Circuit Goldilocks → ℕ} (s₀ : D)
    (sys : System Goldilocks D) (B : BatchBounds)
    (hfri : sys.fri = FriParams.ultraCompact400KBZk) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 10 B sys = true) (hshards1 : B.shards = 1)
    (htwo : sys.maxLogDegree + 4 ≤ 31)
    (hfslots : fslotsBound sys 3 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hwidth : 32 ≤ width) {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width) A}
    {Q Qs : ℕ} (hadv : adv.QueryBound Q) (hadvS : adv.QueryBoundOn IsSqueezeQ Qs)
    (attempt : A → SAttemptPruned Goldilocks GoldilocksExt3 D) :
    have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
    prob (fun out l =>
        ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            verifyTensorMultiArityPrunedSpongeAcceptsWith (qlog := qlog) s₀ starkModel sys f (attempt out.1) = true ∧
            CoveredPruned B.toBounds (attempt out.1) ∧
            ViolatesOrUnbalancedTensorPrunedSpongeJ1 s₀ starkModel sys (37 / 128) l f
              (attempt out.1))
      (experimentTensorMultiStarkPrunedSponge s₀ starkModel sys hcap B.toBounds adv attempt) [] ≤
      (Qs + shardQueriesPrunedSponge sys B.toBounds 32 : ℕ) * ((3 / 4 : ℝ) / 2 ^ 128) +
        3 * ((Q + shardQueriesPrunedSponge sys B.toBounds 32 : ℕ) : ℝ) ^ 2 /
          (2 * Fintype.card D) := by
  intro hcap
  obtain ⟨hC, hZ, hB, hG, hN, hNp⟩ := Admissible.numericOk_sound hnum
  obtain ⟨hfixed, hheightOk, hplain⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
  have hlb : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
  exact (soundness_verifyTensorMultiArityPrunedSpongeJ1_sqWith (qlog := qlog)) s₀ starkModel sys hcap (37 / 128)
    B.toBounds hplain Fp3Model.two_ne_zero hfixed hheightOk
    (by rw [hlb]; exact htwo.trans (by decide)) hshards1.ge hN (Fp3Model.natCast_inj_le hNp)
    (by omega) (by norm_num) (by norm_num) (by rw [hlb]; norm_num) (L := 10)
    (by rw [hlb]; norm_num) (by positivity) hfslots hslots
    (by rw [hfri]; exact Nat.zero_le _)
    (by rw [hfri]; dsimp only [FriParams.ultraCompact400KBZk]; omega) hwidth
    (fun v hs => rbrSound_pcsTensorMultiJointJ_ultraCompact400KBZk sys hfri hcap htwo v hs)
    (roundErrJ1_le_128 sys B.toBounds 10 hB hG hC hZ) (by positivity) hadv hadvS attempt

/-- **The variable-arity single-proof verifier at `FriParams.ultraCompact400KBZk` over
`GoldilocksExt3`, for a fixed system, with constraints and lookup balance in the field, charging
the squeeze queries.** -/
theorem soundness_verifyTensorMultiArityPrunedSpongeJ1_ultraCompact400KBZk_checked_sq (s₀ : D)
    (sys : System Goldilocks D) (B : BatchBounds)
    (hfri : sys.fri = FriParams.ultraCompact400KBZk) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 10 B sys = true) (hshards1 : B.shards = 1)
    (htwo : sys.maxLogDegree + 4 ≤ 31)
    (hfslots : fslotsBound sys 3 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hwidth : 32 ≤ width) {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width) A}
    {Q Qs : ℕ} (hadv : adv.QueryBound Q) (hadvS : adv.QueryBoundOn IsSqueezeQ Qs)
    (attempt : A → SAttemptPruned Goldilocks GoldilocksExt3 D) :
    have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
    prob (fun out l =>
        ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            verifyTensorMultiArityPrunedSpongeAccepts s₀ starkModel sys f (attempt out.1) = true ∧
            CoveredPruned B.toBounds (attempt out.1) ∧
            ViolatesOrUnbalancedTensorPrunedSpongeJ1 s₀ starkModel sys (37 / 128) l f
              (attempt out.1))
      (experimentTensorMultiStarkPrunedSponge s₀ starkModel sys hcap B.toBounds adv attempt) [] ≤
      (Qs + shardQueriesPrunedSponge sys B.toBounds 32 : ℕ) * ((3 / 4 : ℝ) / 2 ^ 128) +
        3 * ((Q + shardQueriesPrunedSponge sys B.toBounds 32 : ℕ) : ℝ) ^ 2 /
          (2 * Fintype.card D) :=
  soundness_verifyTensorMultiArityPrunedSpongeJ1_ultraCompact400KBZk_checked_sqWith (qlog := Stark.quotientLog) (s₀ := s₀) (sys := sys) (B := B) (hfri := hfri) (hadm := hadm) (hnum := hnum) (hshards1 := hshards1) (htwo := htwo) (hfslots := hfslots) (hslots := hslots) (hwidth := hwidth) (hadv := hadv) (hadvS := hadvS) (attempt := attempt)

/-! ## `FriParams.compact400KBFast` -/

/-- **The variable-arity single-proof verifier at `FriParams.compact400KBFast` over
`GoldilocksExt3`, for a key generated from the fixed traces `T`, charging the squeeze queries.**
As `soundness_singleTensorFixedMulti_compact400KBBalanced_checked_sq`: the numeric bounds at
`L = 8` and traces of height at most `2 ^ 28`. -/
theorem soundness_singleTensorFixedMulti_compact400KBFast_checked_sq (s₀ : D)
    (sys : System Goldilocks D) (T : FixedTrace Goldilocks) (B : BatchBounds)
    (hfri : sys.fri = FriParams.compact400KBFast) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 B sys = true)
    (hkey : oneShardBalanceKeyOk Goldilocks.order B sys = true)
    (hT : fixedTraceOk sys T = true) (hshards1 : B.shards = 1)
    (htwo : sys.maxLogDegree + 4 ≤ 32)
    (hfslots : fslotsBound sys 3 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hwidth : 32 ≤ width) {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width) A}
    {Q Qs : ℕ} (hadv : adv.QueryBound Q) (hadvS : adv.QueryBoundOn IsSqueezeQ Qs)
    (attempt : A → D × SAttemptPruned Goldilocks GoldilocksExt3 D) :
    have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
    prob (fun out l =>
        ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            singleTensorFixedMultiAccepts s₀ starkModel sys T f (attempt out.1) = true ∧
            CoveredPruned B.toBounds (attempt out.1).2 ∧
            statementOk sys (preambleClaims (attempt out.1).2.preamble)
              (attempt out.1).2.preamble.messages = true ∧
            ¬ OneShardStatementHolds starkModel sys T B (attempt out.1).2.preamble)
      (experimentTensorMultiFixedSingle s₀ starkModel sys T hcap B.toBounds adv attempt) [] ≤
      (Qs + shardQueriesPrunedSponge sys B.toBounds 32 : ℕ) * ((3 / 4 : ℝ) / 2 ^ 128) +
        3 * ((Q + shardQueriesPrunedSponge sys B.toBounds 32 +
          fixedRootQueries starkModel sys T : ℕ) : ℝ) ^ 2 / (2 * Fintype.card D) := by
  intro hcap
  obtain ⟨hC, hZ, hB, hG, hN, hNp⟩ := Admissible.numericOk_sound hnum
  obtain ⟨hfixed, hheightOk, hplain⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
  have := fp3Model_charP
  have hlb : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
  exact soundness_singleTensorFixedMulti_sq s₀ starkModel sys T (79 / 256) hcap B hplain
    Fp3Model.two_ne_zero hfixed hheightOk (by rw [hlb]; exact htwo) hshards1.ge hN
    (Fp3Model.natCast_inj_le hNp) (by omega) (by norm_num) (by norm_num) (by rw [hlb]; norm_num)
    (L := 8) (by rw [hlb]; norm_num) (by positivity) hfslots hslots
    (by rw [hfri]; exact Nat.zero_le _)
    (by rw [hfri]; dsimp only [FriParams.compact400KBFast]; omega) hwidth
    (fun d v hs => rbrSound_pcsTensorMultiJointJ_compact400KBFast (sys.withFixedCommit d) hfri
      hcap v hs)
    (roundErrJ1_le_128 sys B.toBounds 8 hB hG hC hZ) (by positivity) hkey hT hadv hadvS attempt

/-- **The variable-arity single-proof verifier at `FriParams.compact400KBFast` over
`GoldilocksExt3`, for a key generated from the fixed traces `T`, with lookup balance in the field,
charging the squeeze queries.** The hypotheses of
`soundness_singleTensorFixedMulti_compact400KBFast_checked_sq` without `oneShardBalanceKeyOk`; the
event is that an attempt `(d, a)` with `a` within the bounds is accepted while
`OneShardStatementHoldsField` fails. Same bound. -/
theorem soundness_singleTensorFixedMultiField_compact400KBFast_checked_sq (s₀ : D)
    (sys : System Goldilocks D) (T : FixedTrace Goldilocks) (B : BatchBounds)
    (hfri : sys.fri = FriParams.compact400KBFast) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 B sys = true)
    (hT : fixedTraceOk sys T = true) (hshards1 : B.shards = 1)
    (htwo : sys.maxLogDegree + 4 ≤ 32)
    (hfslots : fslotsBound sys 3 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hwidth : 32 ≤ width) {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width) A}
    {Q Qs : ℕ} (hadv : adv.QueryBound Q) (hadvS : adv.QueryBoundOn IsSqueezeQ Qs)
    (attempt : A → D × SAttemptPruned Goldilocks GoldilocksExt3 D) :
    have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
    prob (fun out l =>
        ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            singleTensorFixedMultiAccepts s₀ starkModel sys T f (attempt out.1) = true ∧
            CoveredPruned B.toBounds (attempt out.1).2 ∧
            ¬ OneShardStatementHoldsField starkModel sys T B (attempt out.1).2.preamble)
      (experimentTensorMultiFixedSingle s₀ starkModel sys T hcap B.toBounds adv attempt) [] ≤
      (Qs + shardQueriesPrunedSponge sys B.toBounds 32 : ℕ) * ((3 / 4 : ℝ) / 2 ^ 128) +
        3 * ((Q + shardQueriesPrunedSponge sys B.toBounds 32 +
          fixedRootQueries starkModel sys T : ℕ) : ℝ) ^ 2 / (2 * Fintype.card D) := by
  intro hcap
  obtain ⟨hC, hZ, hB, hG, hN, hNp⟩ := Admissible.numericOk_sound hnum
  obtain ⟨hfixed, hheightOk, hplain⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
  have hlb : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
  exact soundness_singleTensorFixedMultiField_sq s₀ starkModel sys T (79 / 256) hcap B hplain
    Fp3Model.two_ne_zero hfixed hheightOk (by rw [hlb]; exact htwo) hshards1.ge hN
    (Fp3Model.natCast_inj_le hNp) (by omega) (by norm_num) (by norm_num) (by rw [hlb]; norm_num)
    (L := 8) (by rw [hlb]; norm_num) (by positivity) hfslots hslots
    (by rw [hfri]; exact Nat.zero_le _)
    (by rw [hfri]; dsimp only [FriParams.compact400KBFast]; omega) hwidth
    (fun d v hs => rbrSound_pcsTensorMultiJointJ_compact400KBFast (sys.withFixedCommit d) hfri
      hcap v hs)
    (roundErrJ1_le_128 sys B.toBounds 8 hB hG hC hZ) (by positivity) hT hadv hadvS attempt

/-- `soundness_verifyTensorMultiArityPrunedSpongeJ1_compact400KBFast_checked_sq`, for the shape check with any quotient-domain bound `qlog` (`Stark.shapeOkWith`). -/
theorem soundness_verifyTensorMultiArityPrunedSpongeJ1_compact400KBFast_checked_sqWith {qlog : Stark.Circuit Goldilocks → ℕ} (s₀ : D)
    (sys : System Goldilocks D) (B : BatchBounds)
    (hfri : sys.fri = FriParams.compact400KBFast) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 B sys = true) (hshards1 : B.shards = 1)
    (htwo : sys.maxLogDegree + 4 ≤ 32)
    (hfslots : fslotsBound sys 3 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hwidth : 32 ≤ width) {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width) A}
    {Q Qs : ℕ} (hadv : adv.QueryBound Q) (hadvS : adv.QueryBoundOn IsSqueezeQ Qs)
    (attempt : A → SAttemptPruned Goldilocks GoldilocksExt3 D) :
    have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
    prob (fun out l =>
        ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            verifyTensorMultiArityPrunedSpongeAcceptsWith (qlog := qlog) s₀ starkModel sys f (attempt out.1) = true ∧
            CoveredPruned B.toBounds (attempt out.1) ∧
            ViolatesOrUnbalancedTensorPrunedSpongeJ1 s₀ starkModel sys (79 / 256) l f
              (attempt out.1))
      (experimentTensorMultiStarkPrunedSponge s₀ starkModel sys hcap B.toBounds adv attempt) [] ≤
      (Qs + shardQueriesPrunedSponge sys B.toBounds 32 : ℕ) * ((3 / 4 : ℝ) / 2 ^ 128) +
        3 * ((Q + shardQueriesPrunedSponge sys B.toBounds 32 : ℕ) : ℝ) ^ 2 /
          (2 * Fintype.card D) := by
  intro hcap
  obtain ⟨hC, hZ, hB, hG, hN, hNp⟩ := Admissible.numericOk_sound hnum
  obtain ⟨hfixed, hheightOk, hplain⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
  have hlb : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
  exact (soundness_verifyTensorMultiArityPrunedSpongeJ1_sqWith (qlog := qlog)) s₀ starkModel sys hcap (79 / 256)
    B.toBounds hplain Fp3Model.two_ne_zero hfixed hheightOk (by rw [hlb]; exact htwo)
    hshards1.ge hN (Fp3Model.natCast_inj_le hNp) (by omega) (by norm_num) (by norm_num)
    (by rw [hlb]; norm_num) (L := 8) (by rw [hlb]; norm_num) (by positivity) hfslots hslots
    (by rw [hfri]; exact Nat.zero_le _)
    (by rw [hfri]; dsimp only [FriParams.compact400KBFast]; omega) hwidth
    (fun v hs => rbrSound_pcsTensorMultiJointJ_compact400KBFast sys hfri hcap v hs)
    (roundErrJ1_le_128 sys B.toBounds 8 hB hG hC hZ) (by positivity) hadv hadvS attempt

/-- **The variable-arity single-proof verifier at `FriParams.compact400KBFast` over
`GoldilocksExt3`, for a fixed system, with constraints and lookup balance in the field, charging
the squeeze queries.** -/
theorem soundness_verifyTensorMultiArityPrunedSpongeJ1_compact400KBFast_checked_sq (s₀ : D)
    (sys : System Goldilocks D) (B : BatchBounds)
    (hfri : sys.fri = FriParams.compact400KBFast) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 B sys = true) (hshards1 : B.shards = 1)
    (htwo : sys.maxLogDegree + 4 ≤ 32)
    (hfslots : fslotsBound sys 3 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hwidth : 32 ≤ width) {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width) A}
    {Q Qs : ℕ} (hadv : adv.QueryBound Q) (hadvS : adv.QueryBoundOn IsSqueezeQ Qs)
    (attempt : A → SAttemptPruned Goldilocks GoldilocksExt3 D) :
    have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
    prob (fun out l =>
        ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            verifyTensorMultiArityPrunedSpongeAccepts s₀ starkModel sys f (attempt out.1) = true ∧
            CoveredPruned B.toBounds (attempt out.1) ∧
            ViolatesOrUnbalancedTensorPrunedSpongeJ1 s₀ starkModel sys (79 / 256) l f
              (attempt out.1))
      (experimentTensorMultiStarkPrunedSponge s₀ starkModel sys hcap B.toBounds adv attempt) [] ≤
      (Qs + shardQueriesPrunedSponge sys B.toBounds 32 : ℕ) * ((3 / 4 : ℝ) / 2 ^ 128) +
        3 * ((Q + shardQueriesPrunedSponge sys B.toBounds 32 : ℕ) : ℝ) ^ 2 /
          (2 * Fintype.card D) :=
  soundness_verifyTensorMultiArityPrunedSpongeJ1_compact400KBFast_checked_sqWith (qlog := Stark.quotientLog) (s₀ := s₀) (sys := sys) (B := B) (hfri := hfri) (hadm := hadm) (hnum := hnum) (hshards1 := hshards1) (htwo := htwo) (hfslots := hfslots) (hslots := hslots) (hwidth := hwidth) (hadv := hadv) (hadvS := hadvS) (attempt := attempt)

/-! ## Systems without preprocessed indices, at the three presets -/

section NoFixedPresets

open Cryptix.CertiFRI.P3.VerifyBytesPinnedNoFixed

/-- **The variable-arity single-proof verifier at `FriParams.compact400KBBalanced` over
`GoldilocksExt3`, for a system without preprocessed indices, with lookup balance in the field,
charging the squeeze queries.** The event is that a proof within the bounds is accepted while its
preamble fails `OneShardStatementHoldsField` for the empty fixed traces. The bound is
`(Qs + shardQ) · (3 / 4) / 2 ^ 128 + 3 (Q + shardQ) ^ 2 / (2 |D|)`. -/
theorem soundness_singleNoFixedField_compact400KBBalanced_checked_sq (s₀ : Digest)
    (sys : System Goldilocks Digest) (B : BatchBounds)
    (hfri : sys.fri = FriParams.compact400KBBalanced) (hadm : sys.admissible = true)
    (hnf : sys.preprocessedIndices.all Option.isNone = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 B sys = true) (hshards1 : B.shards = 1)
    (htwo : sys.maxLogDegree + 4 ≤ 32)
    (hfslots : fslotsBound sys 3 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hwidth : 32 ≤ width) {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width)
      A}
    {Q Qs : ℕ} (hadv : adv.QueryBound Q) (hadvS : adv.QueryBoundOn IsSqueezeQ Qs)
    (attempt : A → SAttemptPruned Goldilocks GoldilocksExt3 Digest) :
    have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
    prob (fun out l =>
        ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            verifyTensorMultiArityPrunedSpongeAccepts s₀ starkModel sys f (attempt out.1) = true ∧
            CoveredPruned B.toBounds (attempt out.1) ∧
            ¬ OneShardStatementHoldsField starkModel sys (emptyTrace sys) B
              (attempt out.1).preamble)
      (experimentTensorMultiStarkPrunedSponge s₀ starkModel sys hcap B.toBounds adv attempt) [] ≤
      (Qs + shardQueriesPrunedSponge sys B.toBounds 32 : ℕ) * ((3 / 4 : ℝ) / 2 ^ 128) +
        3 * ((Q + shardQueriesPrunedSponge sys B.toBounds 32 : ℕ) : ℝ) ^ 2 /
          (2 * Fintype.card Digest) := by
  intro hcap
  refine (prob_mono ?_ _ _).trans (soundness_verifyTensorMultiArityPrunedSpongeJ1_compact400KBBalanced_checked_sq s₀ sys B
    hfri hadm hnum hshards1 htwo hfslots hslots hwidth hadv hadvS attempt)
  rintro out l ⟨f, hf, hacc, hcov, hnot⟩
  exact ⟨f, hf, hacc, hcov, fun hv =>
    hnot (oneShardStatementHoldsField_of_not_violatesSingle hnf
      (preOk_of_verifyTensorMultiArityPrunedSpongeAccepts s₀ starkModel sys B.toBounds hacc hcov
        hshards1.ge) (fun h => h hv))⟩

/-- **The variable-arity single-proof verifier at `FriParams.ultraCompact400KBZk` over
`GoldilocksExt3`, for a system without preprocessed indices, with lookup balance in the field,
charging the squeeze queries.** As
`soundness_singleNoFixedField_compact400KBBalanced_checked_sq`, at `L = 10` and traces of height at
most `2 ^ 27`. -/
theorem soundness_singleNoFixedField_ultraCompact400KBZk_checked_sq (s₀ : Digest)
    (sys : System Goldilocks Digest) (B : BatchBounds)
    (hfri : sys.fri = FriParams.ultraCompact400KBZk) (hadm : sys.admissible = true)
    (hnf : sys.preprocessedIndices.all Option.isNone = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 10 B sys = true) (hshards1 : B.shards = 1)
    (htwo : sys.maxLogDegree + 4 ≤ 31)
    (hfslots : fslotsBound sys 3 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hwidth : 32 ≤ width) {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width)
      A}
    {Q Qs : ℕ} (hadv : adv.QueryBound Q) (hadvS : adv.QueryBoundOn IsSqueezeQ Qs)
    (attempt : A → SAttemptPruned Goldilocks GoldilocksExt3 Digest) :
    have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
    prob (fun out l =>
        ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            verifyTensorMultiArityPrunedSpongeAccepts s₀ starkModel sys f (attempt out.1) = true ∧
            CoveredPruned B.toBounds (attempt out.1) ∧
            ¬ OneShardStatementHoldsField starkModel sys (emptyTrace sys) B
              (attempt out.1).preamble)
      (experimentTensorMultiStarkPrunedSponge s₀ starkModel sys hcap B.toBounds adv attempt) [] ≤
      (Qs + shardQueriesPrunedSponge sys B.toBounds 32 : ℕ) * ((3 / 4 : ℝ) / 2 ^ 128) +
        3 * ((Q + shardQueriesPrunedSponge sys B.toBounds 32 : ℕ) : ℝ) ^ 2 /
          (2 * Fintype.card Digest) := by
  intro hcap
  refine (prob_mono ?_ _ _).trans (soundness_verifyTensorMultiArityPrunedSpongeJ1_ultraCompact400KBZk_checked_sq s₀ sys B
    hfri hadm hnum hshards1 htwo hfslots hslots hwidth hadv hadvS attempt)
  rintro out l ⟨f, hf, hacc, hcov, hnot⟩
  exact ⟨f, hf, hacc, hcov, fun hv =>
    hnot (oneShardStatementHoldsField_of_not_violatesSingle hnf
      (preOk_of_verifyTensorMultiArityPrunedSpongeAccepts s₀ starkModel sys B.toBounds hacc hcov
        hshards1.ge) (fun h => h hv))⟩

/-- **The variable-arity single-proof verifier at `FriParams.compact400KBFast` over
`GoldilocksExt3`, for a system without preprocessed indices, with lookup balance in the field,
charging the squeeze queries.** As
`soundness_singleNoFixedField_compact400KBBalanced_checked_sq`, at `θ = 79 / 256`. -/
theorem soundness_singleNoFixedField_compact400KBFast_checked_sq (s₀ : Digest)
    (sys : System Goldilocks Digest) (B : BatchBounds)
    (hfri : sys.fri = FriParams.compact400KBFast) (hadm : sys.admissible = true)
    (hnf : sys.preprocessedIndices.all Option.isNone = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 B sys = true) (hshards1 : B.shards = 1)
    (htwo : sys.maxLogDegree + 4 ≤ 32)
    (hfslots : fslotsBound sys 3 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hwidth : 32 ≤ width) {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width)
      A}
    {Q Qs : ℕ} (hadv : adv.QueryBound Q) (hadvS : adv.QueryBoundOn IsSqueezeQ Qs)
    (attempt : A → SAttemptPruned Goldilocks GoldilocksExt3 Digest) :
    have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
    prob (fun out l =>
        ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            verifyTensorMultiArityPrunedSpongeAccepts s₀ starkModel sys f (attempt out.1) = true ∧
            CoveredPruned B.toBounds (attempt out.1) ∧
            ¬ OneShardStatementHoldsField starkModel sys (emptyTrace sys) B
              (attempt out.1).preamble)
      (experimentTensorMultiStarkPrunedSponge s₀ starkModel sys hcap B.toBounds adv attempt) [] ≤
      (Qs + shardQueriesPrunedSponge sys B.toBounds 32 : ℕ) * ((3 / 4 : ℝ) / 2 ^ 128) +
        3 * ((Q + shardQueriesPrunedSponge sys B.toBounds 32 : ℕ) : ℝ) ^ 2 /
          (2 * Fintype.card Digest) := by
  intro hcap
  refine (prob_mono ?_ _ _).trans (soundness_verifyTensorMultiArityPrunedSpongeJ1_compact400KBFast_checked_sq s₀ sys B
    hfri hadm hnum hshards1 htwo hfslots hslots hwidth hadv hadvS attempt)
  rintro out l ⟨f, hf, hacc, hcov, hnot⟩
  exact ⟨f, hf, hacc, hcov, fun hv =>
    hnot (oneShardStatementHoldsField_of_not_violatesSingle hnf
      (preOk_of_verifyTensorMultiArityPrunedSpongeAccepts s₀ starkModel sys B.toBounds hacc hcov
        hshards1.ge) (fun h => h hv))⟩

end NoFixedPresets

end Cryptix.CertiFRI.P3.GoldilocksExt3

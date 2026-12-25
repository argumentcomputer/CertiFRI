import CryptixProofs.CertiFRI.Exec.Stark.AdmissibleSound
import CryptixProofs.CertiFRI.P3.GoldilocksExt3JohnsonLookups
import CryptixProofs.CertiFRI.P3.GoldilocksExt3Ud160
import CryptixProofs.CertiFRI.P3.Digest32Budget

/-!
# The `GoldilocksExt3` instances over the executable checks

The concrete soundness theorems over `GoldilocksExt3` take numeric and
structural hypotheses about the system and the size bounds. This file restates
them with the `Bool` checks of `Cryptix/CertiFRI/Stark/Admissible.lean` in their place,
through the soundness of the checks (`Exec/Stark/AdmissibleSound.lean`). What
remains are parameter equations (`hfri`, `hbl`, `hqn`, `hqpow`), the shape of
the answer type of the oracle (`hfslots`, `hslots`, `hcommit`, `hquery`,
`hwidth`), and the query bound of the adversary.

## Contents

* `lookupRoundErr_le_128`: over `GoldilocksExt3`, the two lookup rounds of
  `roundErr`, multiplied by `L`, are within `(3 / 4) / 2 ^ 128`.
* `soundness_verifyBatchTensorPrunedSpongeJ_v6_569_checked`, `_v6_71_checked`,
  `_v6_569_digest64_checked`, and the multi-arity
  `soundness_verifyBatchTensorMultiArityPrunedSpongeJ_*_checked`: constraint
  soundness in the Johnson regime, with `System.admissible` and
  `Admissible.numericOk` in place of `hfixed`, `hheightOk`, `hN`, `hNp`, `hC`
  and `hZ`.
* `soundness_verifyBatchTensorMultiArityPrunedSpongeJBL_compact400KBBalanced_checked`
  and `_ultraCompact400KBZk_checked`: constraints and lookup balance with one
  witness, with `System.admissible`, `Admissible.numericOk` (whose lookup
  rounds carry the factor `L`) and `Admissible.singleOk` in place of `hone`,
  `hplain`, `hshards`, `hfixed`, `hheightOk`, `hN`, `hNp`, `hC`, `hZ`, `hβ` and
  `hγ`; and their `_digest32_checked` forms with the literal `N / 2 ^ 128`
  bound under `6 N ≤ 2 ^ 128`.
* `soundness_verifyBatchTensorPrunedSponge_ud160_checked` and
  `soundness_verifyBatchTensorPrunedSponge_lookups_ud160_checked`: unique
  decoding at `(lb 2, q ≥ 160, pow 20)`, with `System.admissible`,
  `Admissible.numericOk` at `L = 1` and `Admissible.openingOk` in place of
  every hypothesis on the system and the bounds.
-/

namespace Cryptix.CertiFRI.P3.GoldilocksExt3

open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark
  Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.PcsRbr OracleComp Cryptix.CertiFRI.P3.Exec

section LookupRounds

variable {D : Type}

/-- **The lookup rounds over `GoldilocksExt3`**: under the numeric check with
list size `L`, the errors of the two lookup rounds of the STARK (`β` and `γ`),
multiplied by `L`, are at most `(3 / 4) / 2 ^ 128`. -/
theorem lookupRoundErr_le_128 (sys : System Goldilocks D) {L : ℕ} {B : BatchBounds}
    (hnum : Admissible.numericOk Goldilocks.order 3 L B sys = true) (εpcs : ℝ) {i : ℕ}
    (hi : i < 2) :
    (L : ℝ) * roundErr starkModel sys B.toBounds εpcs i ≤ (3 / 4 : ℝ) / 2 ^ 128 := by
  obtain ⟨-, -, h0, h1, -, -⟩ := Admissible.numericOk_sound hnum
  have hpos : 0 < Fintype.card Fp3Model := Fintype.card_pos
  unfold roundErr
  split_ifs with hi0 hi1
  · exact mul_div_card_le_128 h0 Fp3Model.card_fp3Model hpos
  · exact mul_div_card_le_128 h1 Fp3Model.card_fp3Model hpos
  all_goals exact absurd hi (by omega)

end LookupRounds

section JohnsonStark

variable {D : Type} [Inhabited D] [DecidableEq D] [Fintype D] [Nonempty D]
  {fslots slots width : ℕ} (B : BatchBounds)

/-- `soundness_verifyBatchTensorPrunedSpongeJ_v6_569` with the checks of an
admissible key and the numeric check at `L = 5` in place of its structural and
numeric hypotheses. -/
theorem soundness_verifyBatchTensorPrunedSpongeJ_v6_569_checked (s₀ : D)
    (sys : System Goldilocks D)
    (hbl : sys.fri.logBlowup = 2) (hqn : 128 ≤ sys.fri.numQueries)
    (hqpow : sys.fri.queryPowBits = 20) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 5 B sys = true)
    (hfslots : fslotsBound sys 3 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hcommit : sys.fri.commitPowBits ≤ width) (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : 32 ≤ width) {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width) A}
    {Q : ℕ} (hadv : adv.QueryBound Q) (attempt : A → BAttemptPruned Goldilocks GoldilocksExt3 D) :
    prob (fun out l =>
        ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            batchTensorPrunedSpongeAccepts s₀ starkModel sys f (attempt out.1) = true ∧
            BatchCoveredPruned B.toBounds (attempt out.1) ∧
            BatchViolatesTensorPrunedSpongeJ s₀ starkModel sys (569 / 1024) l f (attempt out.1))
      (batchExperimentTensorStarkPrunedSponge s₀ starkModel sys B.toBounds adv attempt) [] ≤
      (Q + B.shards * shardQueriesPrunedSponge sys B.toBounds 32 : ℕ) * ((3 / 4 : ℝ) / 2 ^ 128) +
        3 * ((Q + B.shards * shardQueriesPrunedSponge sys B.toBounds 32 : ℕ) : ℝ) ^ 2 /
          (2 * Fintype.card D) := by
  obtain ⟨hC, hZ, -, -, hN, hNp⟩ := Admissible.numericOk_sound hnum
  obtain ⟨hfixed, hheightOk, -⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
  exact soundness_verifyBatchTensorPrunedSpongeJ_v6_569 B.toBounds s₀ sys hbl hqn hqpow hfixed
    hheightOk hN hNp hC hZ hfslots hslots hcommit hquery hwidth hadv attempt

/-- `soundness_verifyBatchTensorPrunedSpongeJ_v6_569_digest64` with the checks
of an admissible key and the numeric check at `L = 5` in place of its
structural and numeric hypotheses. -/
theorem soundness_verifyBatchTensorPrunedSpongeJ_v6_569_digest64_checked (s₀ : Digest64)
    (sys : System Goldilocks Digest64)
    (hbl : sys.fri.logBlowup = 2) (hqn : 128 ≤ sys.fri.numQueries)
    (hqpow : sys.fri.queryPowBits = 20) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 5 B sys = true)
    (hfslots : fslotsBound sys 3 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hcommit : sys.fri.commitPowBits ≤ width) (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : 32 ≤ width) {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 Digest64 Fp3Model fslots slots width) A}
    {Q : ℕ} (hadv : adv.QueryBound Q)
    (hQ : Q + B.shards * shardQueriesPrunedSponge sys B.toBounds 32 ≤ 2 ^ 128)
    (attempt : A → BAttemptPruned Goldilocks GoldilocksExt3 Digest64) :
    prob (fun out l =>
        ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 Digest64 Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            batchTensorPrunedSpongeAccepts s₀ starkModel sys f (attempt out.1) = true ∧
            BatchCoveredPruned B.toBounds (attempt out.1) ∧
            BatchViolatesTensorPrunedSpongeJ s₀ starkModel sys (569 / 1024) l f (attempt out.1))
      (batchExperimentTensorStarkPrunedSponge s₀ starkModel sys B.toBounds adv attempt) [] ≤
      ((Q + B.shards * shardQueriesPrunedSponge sys B.toBounds 32 : ℕ) : ℝ) / 2 ^ 128 := by
  obtain ⟨hC, hZ, -, -, hN, hNp⟩ := Admissible.numericOk_sound hnum
  obtain ⟨hfixed, hheightOk, -⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
  exact soundness_verifyBatchTensorPrunedSpongeJ_v6_569_digest64 B.toBounds s₀ sys hbl hqn hqpow
    hfixed hheightOk hN hNp hC hZ hfslots hslots hcommit hquery hwidth hadv hQ attempt

/-- `soundness_verifyBatchTensorPrunedSpongeJ_v6_71` with the checks of an
admissible key and the numeric check at `L = 5` in place of its structural and
numeric hypotheses. -/
theorem soundness_verifyBatchTensorPrunedSpongeJ_v6_71_checked (s₀ : D)
    (sys : System Goldilocks D)
    (hbl : sys.fri.logBlowup = 2) (hqn : 128 ≤ sys.fri.numQueries)
    (hqpow : sys.fri.queryPowBits = 20) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 5 B sys = true)
    (hfslots : fslotsBound sys 3 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hcommit : sys.fri.commitPowBits ≤ width) (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : 32 ≤ width) {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width) A}
    {Q : ℕ} (hadv : adv.QueryBound Q) (attempt : A → BAttemptPruned Goldilocks GoldilocksExt3 D) :
    prob (fun out l =>
        ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            batchTensorPrunedSpongeAccepts s₀ starkModel sys f (attempt out.1) = true ∧
            BatchCoveredPruned B.toBounds (attempt out.1) ∧
            BatchViolatesTensorPrunedSpongeJ s₀ starkModel sys (71 / 128) l f (attempt out.1))
      (batchExperimentTensorStarkPrunedSponge s₀ starkModel sys B.toBounds adv attempt) [] ≤
      (Q + B.shards * shardQueriesPrunedSponge sys B.toBounds 32 : ℕ) * ((3 / 4 : ℝ) / 2 ^ 128) +
        3 * ((Q + B.shards * shardQueriesPrunedSponge sys B.toBounds 32 : ℕ) : ℝ) ^ 2 /
          (2 * Fintype.card D) := by
  obtain ⟨hC, hZ, -, -, hN, hNp⟩ := Admissible.numericOk_sound hnum
  obtain ⟨hfixed, hheightOk, -⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
  exact soundness_verifyBatchTensorPrunedSpongeJ_v6_71 B.toBounds s₀ sys hbl hqn hqpow hfixed
    hheightOk hN hNp hC hZ hfslots hslots hcommit hquery hwidth hadv attempt

/-- `soundness_verifyBatchTensorMultiArityPrunedSpongeJ_compact400KBBalanced`
with the checks of an admissible key and the numeric check at `L = 8` in place
of its structural and numeric hypotheses. -/
theorem soundness_verifyBatchTensorMultiArityPrunedSpongeJ_compact400KBBalanced_checked (s₀ : D)
    (sys : System Goldilocks D) (hfri : sys.fri = FriParams.compact400KBBalanced)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 B sys = true)
    (hfslots : fslotsBound sys 3 ≤ fslots) (hslots : 59 ≤ slots) (hwidth : 32 ≤ width)
    {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width) A}
    {Q : ℕ} (hadv : adv.QueryBound Q) (attempt : A → BAttemptPruned Goldilocks GoldilocksExt3 D) :
    have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
    prob (fun out l =>
        ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            batchTensorMultiArityPrunedSpongeAccepts s₀ starkModel sys f (attempt out.1) = true ∧
            BatchCoveredPruned B.toBounds (attempt out.1) ∧
            BatchViolatesTensorPrunedSpongeJ s₀ starkModel sys (77 / 256) l f (attempt out.1))
      (batchExperimentTensorMultiStarkPrunedSponge s₀ starkModel sys hcap B.toBounds adv
        attempt) [] ≤
      (Q + B.shards * shardQueriesPrunedSponge sys B.toBounds 32 : ℕ) * ((3 / 4 : ℝ) / 2 ^ 128) +
        3 * ((Q + B.shards * shardQueriesPrunedSponge sys B.toBounds 32 : ℕ) : ℝ) ^ 2 /
          (2 * Fintype.card D) := by
  obtain ⟨hC, hZ, -, -, hN, hNp⟩ := Admissible.numericOk_sound hnum
  obtain ⟨hfixed, hheightOk, -⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
  exact soundness_verifyBatchTensorMultiArityPrunedSpongeJ_compact400KBBalanced B.toBounds s₀ sys
    hfri hfixed hheightOk hN hNp hC hZ hfslots hslots hwidth hadv attempt

/-- `soundness_verifyBatchTensorMultiArityPrunedSpongeJ_ultraCompact400KBZk`
with the checks of an admissible key and the numeric check at `L = 10` in place
of its structural and numeric hypotheses. -/
theorem soundness_verifyBatchTensorMultiArityPrunedSpongeJ_ultraCompact400KBZk_checked (s₀ : D)
    (sys : System Goldilocks D) (hfri : sys.fri = FriParams.ultraCompact400KBZk)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 10 B sys = true)
    (hfslots : fslotsBound sys 3 ≤ fslots) (hslots : 56 ≤ slots) (hwidth : 32 ≤ width)
    {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width) A}
    {Q : ℕ} (hadv : adv.QueryBound Q) (attempt : A → BAttemptPruned Goldilocks GoldilocksExt3 D) :
    have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
    prob (fun out l =>
        ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            batchTensorMultiArityPrunedSpongeAccepts s₀ starkModel sys f (attempt out.1) = true ∧
            BatchCoveredPruned B.toBounds (attempt out.1) ∧
            BatchViolatesTensorPrunedSpongeJ s₀ starkModel sys (37 / 128) l f (attempt out.1))
      (batchExperimentTensorMultiStarkPrunedSponge s₀ starkModel sys hcap B.toBounds adv
        attempt) [] ≤
      (Q + B.shards * shardQueriesPrunedSponge sys B.toBounds 32 : ℕ) * ((3 / 4 : ℝ) / 2 ^ 128) +
        3 * ((Q + B.shards * shardQueriesPrunedSponge sys B.toBounds 32 : ℕ) : ℝ) ^ 2 /
          (2 * Fintype.card D) := by
  obtain ⟨hC, hZ, -, -, hN, hNp⟩ := Admissible.numericOk_sound hnum
  obtain ⟨hfixed, hheightOk, -⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
  exact soundness_verifyBatchTensorMultiArityPrunedSpongeJ_ultraCompact400KBZk B.toBounds s₀ sys
    hfri hfixed hheightOk hN hNp hC hZ hfslots hslots hwidth hadv attempt

end JohnsonStark

section JohnsonLookupStark

variable {D : Type} [Inhabited D] [DecidableEq D] [Fintype D] [Nonempty D]
  {fslots slots width : ℕ} (B : BatchBounds)

/-- `soundness_verifyBatchTensorMultiArityPrunedSpongeJBL_compact400KBBalanced`
with the checks of an admissible key, the numeric check at `L = 8` and the
check of one circuit and one shard in place of its structural and numeric
hypotheses. -/
theorem soundness_verifyBatchTensorMultiArityPrunedSpongeJBL_compact400KBBalanced_checked
    (s₀ : D) (sys : System Goldilocks D) (hfri : sys.fri = FriParams.compact400KBBalanced)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 B sys = true)
    (hsingle : Admissible.singleOk B sys = true)
    (hfslots : fslotsBound sys 3 ≤ fslots) (hslots : 59 ≤ slots) (hwidth : 32 ≤ width)
    {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width) A}
    {Q : ℕ} (hadv : adv.QueryBound Q) (attempt : A → BAttemptPruned Goldilocks GoldilocksExt3 D) :
    have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
    prob (fun out l =>
        ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            batchTensorMultiArityPrunedSpongeAccepts s₀ starkModel sys f (attempt out.1) = true ∧
            BatchCoveredPruned B.toBounds (attempt out.1) ∧
            BatchViolatesBalancedTensorPrunedSpongeJ s₀ starkModel sys (77 / 256) l f
              (attempt out.1))
      (batchExperimentTensorMultiStarkPrunedSponge s₀ starkModel sys hcap B.toBounds adv
        attempt) [] ≤
      (Q + B.shards * shardQueriesPrunedSponge sys B.toBounds 32 : ℕ) * ((3 / 4 : ℝ) / 2 ^ 128) +
        3 * ((Q + B.shards * shardQueriesPrunedSponge sys B.toBounds 32 : ℕ) : ℝ) ^ 2 /
          (2 * Fintype.card D) := by
  obtain ⟨hC, hZ, hβ, hγ, hN, hNp⟩ := Admissible.numericOk_sound hnum
  obtain ⟨hfixed, hheightOk, -⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
  obtain ⟨hone, hplain, hshards⟩ := Admissible.singleOk_sound hadm hsingle
  exact soundness_verifyBatchTensorMultiArityPrunedSpongeJBL_compact400KBBalanced B.toBounds s₀
    sys hfri hone hplain hshards hfixed hheightOk hN hNp hC hZ hβ hγ hfslots hslots hwidth hadv
    attempt

/-- `soundness_verifyBatchTensorMultiArityPrunedSpongeJBL_ultraCompact400KBZk`
with the checks of an admissible key, the numeric check at `L = 10` and the
check of one circuit and one shard in place of its structural and numeric
hypotheses. Like that theorem, it is about the ordinary (non-hiding) proof
shape with the FRI parameters of the zero-knowledge profile, not about the
hiding-shape verifier (`Cryptix/CertiFRI/Stark/VerifierZk.lean`). -/
theorem soundness_verifyBatchTensorMultiArityPrunedSpongeJBL_ultraCompact400KBZk_checked
    (s₀ : D) (sys : System Goldilocks D) (hfri : sys.fri = FriParams.ultraCompact400KBZk)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 10 B sys = true)
    (hsingle : Admissible.singleOk B sys = true)
    (hfslots : fslotsBound sys 3 ≤ fslots) (hslots : 56 ≤ slots) (hwidth : 32 ≤ width)
    {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width) A}
    {Q : ℕ} (hadv : adv.QueryBound Q) (attempt : A → BAttemptPruned Goldilocks GoldilocksExt3 D) :
    have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
    prob (fun out l =>
        ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            batchTensorMultiArityPrunedSpongeAccepts s₀ starkModel sys f (attempt out.1) = true ∧
            BatchCoveredPruned B.toBounds (attempt out.1) ∧
            BatchViolatesBalancedTensorPrunedSpongeJ s₀ starkModel sys (37 / 128) l f
              (attempt out.1))
      (batchExperimentTensorMultiStarkPrunedSponge s₀ starkModel sys hcap B.toBounds adv
        attempt) [] ≤
      (Q + B.shards * shardQueriesPrunedSponge sys B.toBounds 32 : ℕ) * ((3 / 4 : ℝ) / 2 ^ 128) +
        3 * ((Q + B.shards * shardQueriesPrunedSponge sys B.toBounds 32 : ℕ) : ℝ) ^ 2 /
          (2 * Fintype.card D) := by
  obtain ⟨hC, hZ, hβ, hγ, hN, hNp⟩ := Admissible.numericOk_sound hnum
  obtain ⟨hfixed, hheightOk, -⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
  obtain ⟨hone, hplain, hshards⟩ := Admissible.singleOk_sound hadm hsingle
  exact soundness_verifyBatchTensorMultiArityPrunedSpongeJBL_ultraCompact400KBZk B.toBounds s₀
    sys hfri hone hplain hshards hfixed hheightOk hN hNp hC hZ hβ hγ hfslots hslots hwidth hadv
    attempt

end JohnsonLookupStark

section JohnsonLookupDigest32

variable {fslots slots width : ℕ} (B : BatchBounds)

/-- `soundness_verifyBatchTensorMultiArityPrunedSpongeJBL_compact400KBBalanced_digest32`
with the checks in place of its structural and numeric hypotheses: for the
32-byte digest, `≤ N / 2 ^ 128` whenever `6 N ≤ 2 ^ 128`. -/
theorem soundness_verifyBatchTensorMultiArityPrunedSpongeJBL_compact400KBBalanced_digest32_checked
    (s₀ : Digest) (sys : System Goldilocks Digest)
    (hfri : sys.fri = FriParams.compact400KBBalanced) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 B sys = true)
    (hsingle : Admissible.singleOk B sys = true)
    (hfslots : fslotsBound sys 3 ≤ fslots) (hslots : 59 ≤ slots) (hwidth : 32 ≤ width)
    {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width) A}
    {Q : ℕ} (hadv : adv.QueryBound Q)
    (hQ : 6 * (Q + B.shards * shardQueriesPrunedSponge sys B.toBounds 32) ≤ 2 ^ 128)
    (attempt : A → BAttemptPruned Goldilocks GoldilocksExt3 Digest) :
    have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
    prob (fun out l =>
        ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            batchTensorMultiArityPrunedSpongeAccepts s₀ starkModel sys f (attempt out.1) = true ∧
            BatchCoveredPruned B.toBounds (attempt out.1) ∧
            BatchViolatesBalancedTensorPrunedSpongeJ s₀ starkModel sys (77 / 256) l f
              (attempt out.1))
      (batchExperimentTensorMultiStarkPrunedSponge s₀ starkModel sys hcap B.toBounds adv
        attempt) [] ≤
      ((Q + B.shards * shardQueriesPrunedSponge sys B.toBounds 32 : ℕ) : ℝ) / 2 ^ 128 := by
  intro hcap
  refine le_trans (soundness_verifyBatchTensorMultiArityPrunedSpongeJBL_compact400KBBalanced_checked
    B s₀ sys hfri hadm hnum hsingle hfslots hslots hwidth hadv attempt) ?_
  rw [card_digest, Nat.cast_pow, Nat.cast_ofNat]
  exact Budget128.digest32_budget_nat hQ

/-- `soundness_verifyBatchTensorMultiArityPrunedSpongeJBL_ultraCompact400KBZk_digest32`
with the checks in place of its structural and numeric hypotheses: for the
32-byte digest, `≤ N / 2 ^ 128` whenever `6 N ≤ 2 ^ 128`. It is about the
ordinary (non-hiding) proof shape, not the hiding-shape verifier. -/
theorem soundness_verifyBatchTensorMultiArityPrunedSpongeJBL_ultraCompact400KBZk_digest32_checked
    (s₀ : Digest) (sys : System Goldilocks Digest)
    (hfri : sys.fri = FriParams.ultraCompact400KBZk) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 10 B sys = true)
    (hsingle : Admissible.singleOk B sys = true)
    (hfslots : fslotsBound sys 3 ≤ fslots) (hslots : 56 ≤ slots) (hwidth : 32 ≤ width)
    {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width) A}
    {Q : ℕ} (hadv : adv.QueryBound Q)
    (hQ : 6 * (Q + B.shards * shardQueriesPrunedSponge sys B.toBounds 32) ≤ 2 ^ 128)
    (attempt : A → BAttemptPruned Goldilocks GoldilocksExt3 Digest) :
    have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
    prob (fun out l =>
        ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            batchTensorMultiArityPrunedSpongeAccepts s₀ starkModel sys f (attempt out.1) = true ∧
            BatchCoveredPruned B.toBounds (attempt out.1) ∧
            BatchViolatesBalancedTensorPrunedSpongeJ s₀ starkModel sys (37 / 128) l f
              (attempt out.1))
      (batchExperimentTensorMultiStarkPrunedSponge s₀ starkModel sys hcap B.toBounds adv
        attempt) [] ≤
      ((Q + B.shards * shardQueriesPrunedSponge sys B.toBounds 32 : ℕ) : ℝ) / 2 ^ 128 := by
  intro hcap
  refine le_trans (soundness_verifyBatchTensorMultiArityPrunedSpongeJBL_ultraCompact400KBZk_checked
    B s₀ sys hfri hadm hnum hsingle hfslots hslots hwidth hadv attempt) ?_
  rw [card_digest, Nat.cast_pow, Nat.cast_ofNat]
  exact Budget128.digest32_budget_nat hQ

end JohnsonLookupDigest32

section Ud160

variable {D : Type} [Inhabited D] [DecidableEq D] [Fintype D] [Nonempty D]
  {fslots slots width : ℕ} (B : BatchBounds)

/-- `soundness_verifyBatchTensorPrunedSponge_ud160` with the checks of an
admissible key, the numeric check at `L = 1` and the opening check in place
of its structural and numeric hypotheses. -/
theorem soundness_verifyBatchTensorPrunedSponge_ud160_checked (s₀ : D) (sys : System Goldilocks D)
    (hbl : sys.fri.logBlowup = 2) (hqn : 160 ≤ sys.fri.numQueries)
    (hqpow : sys.fri.queryPowBits = 20) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 1 B sys = true)
    (hopen : Admissible.openingOk 3 sys = true)
    (hfslots : fslotsBound sys 3 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hcommit : sys.fri.commitPowBits ≤ width) (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : 32 ≤ width) {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width) A}
    {Q : ℕ} (hadv : adv.QueryBound Q) (attempt : A → BAttemptPruned Goldilocks GoldilocksExt3 D) :
    prob (fun out l =>
        ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            batchTensorPrunedSpongeAccepts s₀ starkModel sys f (attempt out.1) = true ∧
            BatchCoveredPruned B.toBounds (attempt out.1) ∧
            BatchViolatesTensorPrunedSponge s₀ starkModel sys (1 - 3071 / 8192) l f
              (attempt out.1))
      (batchExperimentTensorStarkPrunedSponge s₀ starkModel sys B.toBounds adv attempt) [] ≤
      (Q + B.shards * shardQueriesPrunedSponge sys B.toBounds 32 : ℕ) * ((3 / 4 : ℝ) / 2 ^ 128) +
        3 * ((Q + B.shards * shardQueriesPrunedSponge sys B.toBounds 32 : ℕ) : ℝ) ^ 2 /
          (2 * Fintype.card D) := by
  obtain ⟨hC, hZ, hI, hL, hN, hNp⟩ := Admissible.numericOk_sound hnum
  obtain ⟨hW, hO, htwo⟩ := Admissible.openingOk_sound hopen
  obtain ⟨hfixed, hheightOk, -⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
  rw [one_mul] at hC hI hL
  rw [one_mul] at hZ
  exact soundness_verifyBatchTensorPrunedSponge_ud160 B.toBounds s₀ sys hbl hqn hqpow hfixed
    hheightOk hN hNp htwo hI hL hC hZ hW hO hfslots hslots hcommit hquery hwidth hadv attempt

/-- `soundness_verifyBatchTensorPrunedSponge_lookups_ud160` with the checks of
an admissible key, the numeric check at `L = 1` and the opening check in place
of its structural and numeric hypotheses. -/
theorem soundness_verifyBatchTensorPrunedSponge_lookups_ud160_checked (s₀ : D)
    (sys : System Goldilocks D) (hbl : sys.fri.logBlowup = 2) (hqn : 160 ≤ sys.fri.numQueries)
    (hqpow : sys.fri.queryPowBits = 20) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 1 B sys = true)
    (hopen : Admissible.openingOk 3 sys = true)
    (hfslots : fslotsBound sys 3 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hcommit : sys.fri.commitPowBits ≤ width) (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : 32 ≤ width) {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width) A}
    {Q : ℕ} (hadv : adv.QueryBound Q) (attempt : A → BAttemptPruned Goldilocks GoldilocksExt3 D) :
    prob (fun out l =>
        ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            batchTensorPrunedSpongeAccepts s₀ starkModel sys f (attempt out.1) = true ∧
            BatchCoveredPruned B.toBounds (attempt out.1) ∧
            ¬ BatchLookupsBalancedTensorPrunedSponge starkModel sys (1 - 3071 / 8192) B.toBounds l
              (attempt out.1))
      (batchExperimentTensorStarkPrunedSponge s₀ starkModel sys B.toBounds adv attempt) [] ≤
      (Q + B.shards * shardQueriesPrunedSponge sys B.toBounds 32 : ℕ) * ((3 / 4 : ℝ) / 2 ^ 128) +
        3 * ((Q + B.shards * shardQueriesPrunedSponge sys B.toBounds 32 : ℕ) : ℝ) ^ 2 /
          (2 * Fintype.card D) := by
  obtain ⟨hC, hZ, hI, hL, hN, hNp⟩ := Admissible.numericOk_sound hnum
  obtain ⟨hW, hO, htwo⟩ := Admissible.openingOk_sound hopen
  obtain ⟨hfixed, hheightOk, hplain⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
  rw [one_mul] at hC hI hL
  rw [one_mul] at hZ
  exact soundness_verifyBatchTensorPrunedSponge_lookups_ud160 B.toBounds s₀ sys hbl hqn hqpow
    hplain hfixed hheightOk hN hNp htwo hI hL hC hZ hW hO hfslots hslots hcommit hquery hwidth hadv
    attempt

end Ud160

end Cryptix.CertiFRI.P3.GoldilocksExt3

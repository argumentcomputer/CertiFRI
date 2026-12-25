import CryptixProofs.CertiFRI.P3.TightBoundBits
import CryptixProofs.CertiFRI.P3.ByteQueriesPinned
import CryptixProofs.CertiFRI.P3.KeyChecksProfile
import CryptixProofs.CertiFRI.Exec.Stark.SoundnessPinnedSponge
import CryptixProofs.CertiFRI.Exec.Stark.SoundnessTensorSponge
import CryptixProofs.CertiFRI.Exec.Stark.SoundnessPinnedFixed

/-!
# Query-count discharge and simultaneous tight-bound security levels

Connects the concrete query counts of the byte-level verifiers (`pinnedBatchQueries`,
`byteBatchQueries`, `fixedRootQueries`, `shardQueriesPinnedSponge`, `shardQueriesPrunedSponge`)
to the arithmetic hypotheses of `P3/TightBoundBits.lean`, and proves the corresponding security
levels for the simultaneous tight bound `simBound`.

## Main results

* `prob_le_of_min_le`: drop `min 1` from a security-level bound using `prob_le_one`.
* `fixedRootQueries_le_of_fixedTraceOk`, `numQueries_lt_of_toPinnedSystem`,
  `numQueries_lt_of_toSystem`: key and fixed-trace query bounds.
* `two_nt_add_pinnedBatchQueries_le_pow48`, `two_nt_add_pinnedBatchQueries_le_pow48_of_q`,
  `two_nt_add_byteBatchQueries_le_pow48`: discharge `2 * NT + N ≤ 2 ^ 48`.
* `pinnedSQ_le_two_mul_16`, `pinnedSQ_le_binary_24`, `pinnedSQ_le_ep1_24`,
  `unpinnedSQ_le_two_mul`: discharge the `SQ` ratio per preset.
* `simBound`, `simBound_le_tightBound`, `simBound_bits_124_of_work`,
  `simBound_setup_bits_124`, `simBound_setup_bits_123_4`, `simBound_setup_bits_122_5`,
  `simBound_setup_le_six_of_le_120_6`, `simBound_bits_124_of_tight`: security levels of the
  simultaneous tight bound.
* `add_div_two_pow_124_le_123`, `div_two_pow_le_of_le`: two-key sum and fixed-budget corollaries.
-/

namespace Cryptix.CertiFRI.P3.TightBound

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire Cryptix.CertiFRI.P3.ByteLinkHybrid Cryptix.CertiFRI.P3.ByteLinkPinnedFixed
open Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.KeyChecksProfile

set_option exponentiation.threshold 1300

/-! ## Probability helper and fixed-budget arithmetic -/

/-- Drop `min 1` when bounding `prob` by a security-level expression. -/
theorem prob_le_of_min_le {X : Type*} {Y : X → Type} [DecidableEq X]
    [∀ x, Fintype (Y x)] [∀ x, Nonempty (Y x)] {α : Type}
    {E : α → Log Y → Prop} {c : OracleComp Y α} {l : Log Y} {ε B : ℝ}
    (h : prob E c l ≤ ε) (hmin : min 1 ε ≤ B) : prob E c l ≤ B :=
  (le_min (prob_le_one E c l) h).trans hmin

/-- Combining two `T / 2 ^ 124` bounds gives `T / 2 ^ 123`. -/
theorem add_div_two_pow_124_le_123 {p₁ p₂ T : ℝ}
    (h₁ : p₁ ≤ T / 2 ^ 124) (h₂ : p₂ ≤ T / 2 ^ 124) :
    p₁ + p₂ ≤ T / 2 ^ 123 := by
  have e : T / (2 : ℝ) ^ 124 + T / 2 ^ 124 = T / 2 ^ 123 := by ring
  linarith

/-- Fixed-budget specialization: `T / 2 ^ λ ≤ 1 / 2 ^ (λ - k)` whenever `T ≤ 2 ^ k`. -/
theorem div_two_pow_le_of_le {T : ℝ} {k lam : ℕ} (hk : k ≤ lam) (hT : T ≤ 2 ^ k) :
    T / (2 : ℝ) ^ lam ≤ 1 / (2 : ℝ) ^ (lam - k) := by
  have h1 : T / (2 : ℝ) ^ lam ≤ (2 : ℝ) ^ k / 2 ^ lam :=
    div_le_div_of_nonneg_right hT (by positivity)
  refine h1.trans (le_of_eq ?_)
  have hpow : (2 : ℝ) ^ lam = 2 ^ k * 2 ^ (lam - k) := by
    rw [← pow_add, Nat.add_sub_cancel' hk]
  rw [hpow, div_mul_eq_div_div, div_self (by positivity)]

/-! ## Concrete query-count formulas and bounds -/

/-- Exact closed form for `nodeFromQueries d`. -/
theorem nodeFromQueries_eq (d : ℕ) : nodeFromQueries d + 3 = 2 ^ (d + 2) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [nodeFromQueries, show d + 1 + 2 = (d + 2) + 1 by omega, pow_succ]
    omega

/-- Monotonicity of `nodeFromQueries`. -/
theorem nodeFromQueries_mono {a b : ℕ} (h : a ≤ b) :
    nodeFromQueries a ≤ nodeFromQueries b := by
  have ha := nodeFromQueries_eq a
  have hb := nodeFromQueries_eq b
  have hp : 2 ^ (a + 2) ≤ 2 ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  omega

private theorem maxLogHeight_le_of_forall {dims : List Cryptix.CertiFRI.Dimensions} {M : ℕ}
    (h : ∀ d ∈ dims, d.logHeight ≤ M) : Cryptix.CertiFRI.Merkle.maxLogHeight dims ≤ M := by
  induction dims with
  | nil => exact Nat.zero_le _
  | cons d ds ih =>
    simp only [Cryptix.CertiFRI.Merkle.maxLogHeight, Nat.max_le]
    exact ⟨h d (by simp), ih fun x hx => h x (by simp [hx])⟩

/-- Under `fixedTraceOk sys T = true` over Goldilocks (`twoAdicity = 32`), the fixed-trace
Merkle tree has depth at most `32`, so `fixedRootQueries starkModel sys T ≤ 2 ^ 34`. -/
theorem fixedRootQueries_le_of_fixedTraceOk {sys : System Goldilocks Digest}
    {T : FixedTrace Goldilocks} (hT : fixedTraceOk sys T = true) :
    fixedRootQueries starkModel sys T ≤ 2 ^ 34 := by
  have hdepth :
      Cryptix.CertiFRI.Merkle.maxLogHeight (Cryptix.CertiFRI.Merkle.dimsOf (fixedMats starkModel sys T)).toList ≤
        32 := by
    refine maxLogHeight_le_of_forall fun d hd => ?_
    simp only [Cryptix.CertiFRI.Merkle.dimsOf, List.mem_map] at hd
    obtain ⟨mat, hmat, rfl⟩ := hd
    simp only [fixedMats, List.mem_filterMap, List.mem_range] at hmat
    obtain ⟨ci, -, hci⟩ := hmat
    cases hnone : (sys.preprocessedIndices.getD ci none).isNone
    · simp only [hnone, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hci
      subst hci
      have hsome : (sys.preprocessedIndices.getD ci none).isSome = true := by
        cases hopt : sys.preprocessedIndices.getD ci none <;> simp_all
      obtain ⟨-, -, hlog, hsz⟩ := fixedTraceOk_spec hT hsome
      simp only [fixedMatrix, fixedLog, hsz]
      exact hlog
    · simp only [hnone, ↓reduceIte, reduceCtorEq] at hci
  have hmono := nodeFromQueries_mono hdepth
  have h32 := nodeFromQueries_eq 32
  unfold fixedRootQueries
  omega

/-- Wire-valid keys have strictly fewer than `2 ^ 16` FRI queries. -/
theorem numQueries_lt_of_wireOk {k : Key} (hw : k.wireOk = true) :
    k.params.numQueries < 2 ^ 16 := by
  simp only [Key.wireOk, KeyParams.wireOk, Bool.and_eq_true, decide_eq_true_eq] at hw
  omega

/-- A pinned system built from a wire-valid key has `sys.fri.numQueries < 2 ^ 16`. -/
theorem numQueries_lt_of_toPinnedSystem {k : Key} {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hks : k.toPinnedSystem = some sys) :
    sys.fri.numQueries < 2 ^ 16 := by
  have hfri := (toPinnedSystem_params hks).2.2
  rw [hfri]
  exact numQueries_lt_of_wireOk hw

/-- A pinned system built from `keyWith k₀ default` for wire-valid `k₀` has
`sys.fri.numQueries < 2 ^ 16`. -/
theorem numQueries_lt_of_keyWith_toPinnedSystem {k₀ : Key} {sys : System Goldilocks Digest}
    (hw : k₀.wireOk = true) (hks : (keyWith k₀ default).toPinnedSystem = some sys) :
    sys.fri.numQueries < 2 ^ 16 := by
  have hfri := (toPinnedSystem_params hks).2.2
  rw [hfri]
  exact numQueries_lt_of_wireOk (k := k₀) hw

/-- An unpinned system built from a wire-valid key has `sys.fri.numQueries < 2 ^ 16`. -/
theorem numQueries_lt_of_toSystem {k : Key} {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hks : k.toSystem = some sys) :
    sys.fri.numQueries < 2 ^ 16 := by
  have hfri := (toSystem_params hks).2.2
  rw [hfri]
  exact numQueries_lt_of_wireOk hw

/-- An unpinned system built from `keyWith k₀ default` for wire-valid `k₀` has
`sys.fri.numQueries < 2 ^ 16`. -/
theorem numQueries_lt_of_keyWith_toSystem {k₀ : Key} {sys : System Goldilocks Digest}
    (hw : k₀.wireOk = true) (hks : (keyWith k₀ default).toSystem = some sys) :
    sys.fri.numQueries < 2 ^ 16 := by
  have hfri := (toSystem_params hks).2.2
  rw [hfri]
  exact numQueries_lt_of_wireOk (k := k₀) hw

private theorem deriveSpongeQueries_const (digCap : ℕ → ℕ) (n₀ c : ℕ)
    (h : ∀ j, n₀ ≤ j → digCap j = c) :
    ∀ k, deriveSpongeQueries digCap (n₀ + k) = deriveSpongeQueries digCap n₀ + k * (c + 1)
  | 0 => by simp
  | k + 1 => by
    rw [show n₀ + (k + 1) = (n₀ + k) + 1 by omega, deriveSpongeQueries,
      deriveSpongeQueries_const digCap n₀ c h k, h (n₀ + k) (by omega)]
    ring

/-- Exact sponge step count at `n = 32` for the unpinned verifier. -/
theorem starkSpongeMaxSteps_32 (B : Bounds) :
    starkSpongeMaxSteps B 32 = B.shards + 74 := by
  unfold starkSpongeMaxSteps
  have htail := deriveSpongeQueries_const (starkSpongeDigCap B) 5 1 (fun j hj => by
    rcases j with _ | _ | _ | _ | _ | j <;> first | omega | rfl) 33
  rw [show 4 + (32 + 2) = 5 + 33 by rfl, htail]
  simp only [deriveSpongeQueries, starkSpongeDigCap]
  omega

/-- Exact sponge step count at `n = 32` for the pinned verifier. -/
theorem pinnedSpongeMaxSteps_32 (B : Bounds) :
    pinnedSpongeMaxSteps B 32 = B.shards + 75 := by
  unfold pinnedSpongeMaxSteps
  have htail := deriveSpongeQueries_const (pinnedSpongeDigCap B) 6 1 (fun j hj => by
    unfold pinnedSpongeDigCap
    have hne : j ≠ 1 := by omega
    simp only [hne, ↓reduceIte]
    rcases j with _ | _ | _ | _ | _ | _ | j <;> first | omega | rfl) 33
  rw [show 5 + (32 + 2) = 6 + 33 by rfl, htail]
  simp only [deriveSpongeQueries, pinnedSpongeDigCap, starkSpongeDigCap, Nat.reduceSub,
    ↓reduceIte, Nat.reduceEqDiff]
  omega

/-- Exact field-level verifier queries per shard at `n = 32` for the unpinned verifier. -/
theorem shardQueriesPrunedSponge_32 (sys : System Goldilocks Digest) (B : Bounds) :
    shardQueriesPrunedSponge sys B 32 = B.shards + 74 + 6984 * sys.fri.numQueries := by
  unfold shardQueriesPrunedSponge
  rw [starkSpongeMaxSteps_32]
  omega

/-- Exact field-level verifier queries per shard at `n = 32` for the pinned verifier. -/
theorem shardQueriesPinnedSponge_32 (sys : System Goldilocks Digest) (B : Bounds) :
    shardQueriesPinnedSponge sys B 32 = B.shards + 75 + 6984 * sys.fri.numQueries := by
  unfold shardQueriesPinnedSponge
  rw [pinnedSpongeMaxSteps_32]
  omega

/-! ## Discharging `2 * NT + N ≤ 2 ^ 48` -/

/-- For `NT ≤ 2 ^ 34`, `S ≤ 2 ^ 16`, and `q < 2 ^ 16`, `2 * NT + pinnedBatchQueries q S ≤ 2 ^ 48`. -/
theorem two_nt_add_pinnedBatchQueries_le_pow48 {NT q S : ℕ}
    (hNT : NT ≤ 2 ^ 34) (hS : S ≤ 2 ^ 16) (hq : q < 2 ^ 16) :
    NT + (NT + ByteQueries.pinnedBatchQueries q S) ≤ 2 ^ 48 := by
  rw [ByteQueries.pinnedBatchQueries_eq]
  have hmul : S * (50721 + 6985 * q) ≤ 2 ^ 16 * (50721 + 6985 * 2 ^ 16) :=
    Nat.mul_le_mul hS (by omega)
  omega

/-- For `NT ≤ 2 ^ 34`, `S ≤ 2 ^ 24`, and `q ≤ 2048` (covering all EP1 presets and binary presets
up to 2048 queries), `2 * NT + pinnedBatchQueries q S ≤ 2 ^ 48`. -/
theorem two_nt_add_pinnedBatchQueries_le_pow48_of_q {NT q S : ℕ}
    (hNT : NT ≤ 2 ^ 34) (hS : S ≤ 2 ^ 24) (hq : q ≤ 2048) :
    NT + (NT + ByteQueries.pinnedBatchQueries q S) ≤ 2 ^ 48 := by
  rw [ByteQueries.pinnedBatchQueries_eq]
  have hmul : S * (50721 + 6985 * q) ≤ 2 ^ 24 * (50721 + 6985 * 2048) :=
    Nat.mul_le_mul hS (by omega)
  omega

/-- For `NT ≤ 2 ^ 34`, `S ≤ 2 ^ 16`, and `q < 2 ^ 16`, `2 * NT + byteBatchQueries q S ≤ 2 ^ 48`. -/
theorem two_nt_add_byteBatchQueries_le_pow48 {NT q S : ℕ}
    (hNT : NT ≤ 2 ^ 34) (hS : S ≤ 2 ^ 16) (hq : q < 2 ^ 16) :
    NT + (NT + ByteQueries.byteBatchQueries q S) ≤ 2 ^ 48 := by
  rw [ByteQueries.byteBatchQueries_eq]
  have hmul : S * (50721 + 6985 * q) ≤ 2 ^ 16 * (50721 + 6985 * 2 ^ 16) :=
    Nat.mul_le_mul hS (by omega)
  omega

/-! ## Discharging the `SQ` ratio per preset -/

/-- For the pinned verifier with `S ≤ 2 ^ 16`, `SQ ≤ 2 * (2 * NT + N)` for all `NT` and `q`. -/
theorem pinnedSQ_le_two_mul_16 (sys : System Goldilocks Digest) (B : BatchBounds) (NT : ℕ)
    (hS : B.shards ≤ 2 ^ 16) :
    B.shards * shardQueriesPinnedSponge sys B.toBounds 32 ≤
      2 * (NT + (NT + ByteQueries.pinnedBatchQueries sys.fri.numQueries B.shards)) := by
  rw [shardQueriesPinnedSponge_32, ByteQueries.pinnedBatchQueries_eq]
  have hto : B.toBounds.shards = B.shards := rfl
  rw [hto]
  have h1 : B.shards + 75 + 6984 * sys.fri.numQueries ≤ 2 * (50721 + 6985 * sys.fri.numQueries) := by
    omega
  have h2 : B.shards * (B.shards + 75 + 6984 * sys.fri.numQueries) ≤
      B.shards * (2 * (50721 + 6985 * sys.fri.numQueries)) :=
    Nat.mul_le_mul_left B.shards h1
  have h3 : B.shards * (2 * (50721 + 6985 * sys.fri.numQueries)) =
      2 * (B.shards * (50721 + 6985 * sys.fri.numQueries)) := by ring
  omega

/-- For the pinned binary verifier (`128 ≤ q`) with `S ≤ 2 ^ 24`,
`4 * SQ ≤ 75 * (2 * NT + N)`. -/
theorem pinnedSQ_le_binary_24 (sys : System Goldilocks Digest) (B : BatchBounds) (NT : ℕ)
    (hS : B.shards ≤ 2 ^ 24) (hq : 128 ≤ sys.fri.numQueries) :
    4 * (B.shards * shardQueriesPinnedSponge sys B.toBounds 32) ≤
      75 * (NT + (NT + ByteQueries.pinnedBatchQueries sys.fri.numQueries B.shards)) := by
  rw [shardQueriesPinnedSponge_32, ByteQueries.pinnedBatchQueries_eq]
  have hto : B.toBounds.shards = B.shards := rfl
  rw [hto]
  have h1 : 4 * (B.shards + 75 + 6984 * sys.fri.numQueries) ≤
      75 * (50721 + 6985 * sys.fri.numQueries) := by
    omega
  have h2 : B.shards * (4 * (B.shards + 75 + 6984 * sys.fri.numQueries)) ≤
      B.shards * (75 * (50721 + 6985 * sys.fri.numQueries)) :=
    Nat.mul_le_mul_left B.shards h1
  have hl : 4 * (B.shards * (B.shards + 75 + 6984 * sys.fri.numQueries)) =
      B.shards * (4 * (B.shards + 75 + 6984 * sys.fri.numQueries)) := by ring
  have hr : 75 * (B.shards * (50721 + 6985 * sys.fri.numQueries)) =
      B.shards * (75 * (50721 + 6985 * sys.fri.numQueries)) := by ring
  omega

/-- For the pinned EP1 verifiers (`55 ≤ q`, covering `compact400KBBalanced` with `q = 58` and
`ultraCompact400KBZk` with `q = 55`) with `S ≤ 2 ^ 24`, `SQ ≤ 40 * (2 * NT + N)`. -/
theorem pinnedSQ_le_ep1_24 (sys : System Goldilocks Digest) (B : BatchBounds) (NT : ℕ)
    (hS : B.shards ≤ 2 ^ 24) (hq : 55 ≤ sys.fri.numQueries) :
    B.shards * shardQueriesPinnedSponge sys B.toBounds 32 ≤
      40 * (NT + (NT + ByteQueries.pinnedBatchQueries sys.fri.numQueries B.shards)) := by
  rw [shardQueriesPinnedSponge_32, ByteQueries.pinnedBatchQueries_eq]
  have hto : B.toBounds.shards = B.shards := rfl
  rw [hto]
  have h1 : B.shards + 75 + 6984 * sys.fri.numQueries ≤
      40 * (50721 + 6985 * sys.fri.numQueries) := by
    omega
  have h2 : B.shards * (B.shards + 75 + 6984 * sys.fri.numQueries) ≤
      B.shards * (40 * (50721 + 6985 * sys.fri.numQueries)) :=
    Nat.mul_le_mul_left B.shards h1
  have hr : 40 * (B.shards * (50721 + 6985 * sys.fri.numQueries)) =
      B.shards * (40 * (50721 + 6985 * sys.fri.numQueries)) := by ring
  omega

/-- For the unpinned verifier with `S ≤ 2 ^ 16` (in particular `S = 1`),
`SQ ≤ 2 * (2 * NT + N)` for all `NT` and `q`. -/
theorem unpinnedSQ_le_two_mul (sys : System Goldilocks Digest) (B : BatchBounds) (NT : ℕ)
    (hS : B.shards ≤ 2 ^ 16) :
    B.shards * shardQueriesPrunedSponge sys B.toBounds 32 ≤
      2 * (NT + (NT + ByteQueries.byteBatchQueries sys.fri.numQueries B.shards)) := by
  rw [shardQueriesPrunedSponge_32, ByteQueries.byteBatchQueries_eq]
  have hto : B.toBounds.shards = B.shards := rfl
  rw [hto]
  have h1 : B.shards + 74 + 6984 * sys.fri.numQueries ≤ 2 * (50721 + 6985 * sys.fri.numQueries) := by
    omega
  have h2 : B.shards * (B.shards + 74 + 6984 * sys.fri.numQueries) ≤
      B.shards * (2 * (50721 + 6985 * sys.fri.numQueries)) :=
    Nat.mul_le_mul_left B.shards h1
  have hr : 2 * (B.shards * (50721 + 6985 * sys.fri.numQueries)) =
      B.shards * (2 * (50721 + 6985 * sys.fri.numQueries)) := by ring
  omega

/-! ## Security levels of the simultaneous tight bound (`simBound`) -/

/-- **Simultaneous tight bound** for a byte-level computation with at most `Qc` queries and
transcript load at most `Wc`, root queries `NT`, and field-level verifier queries `SQ`. Matches
the right-hand side of `verifyBytesPinned_knowledgeField_v6_569_sim_checked_unique_plain_field_base_tight`. -/
noncomputable def simBound (NT SQ Qc Wc : ℕ) : ℝ :=
  ((5 * Qc + SQ : ℕ) : ℝ) / 2 ^ 128 +
    3 * ((Wc + Qc * 9 + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
    hybridLossCost (Wc + Qc * 9) Qc

theorem simBound_eq (NT SQ Qc Wc : ℕ) :
    simBound NT SQ Qc Wc =
      (5 * (Qc : ℝ) + SQ) * (1 / 2 ^ 128) +
        3 * ((Wc + Qc * 9 : ℕ) + (SQ : ℝ) + NT) ^ 2 / 2 ^ 257 +
        ((Qc : ℝ) * ((Qc : ℝ) - 1) + (Qc : ℝ)) / 2 ^ 256 +
        ((Wc + Qc * 9 : ℕ) : ℝ) * (((Wc + Qc * 9 : ℕ) : ℝ) + 1) / 2 ^ 257 := by
  unfold simBound hybridLossCost
  push_cast
  ring

theorem hybridLossCost_mono_right (M : ℕ) {a b : ℕ} (h : a ≤ b) :
    hybridLossCost M a ≤ hybridLossCost M b := by
  unfold hybridLossCost
  have hab : (a : ℝ) ≤ b := by exact_mod_cast h
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg _
  have h1 : (a : ℝ) * ((a : ℝ) - 1) + a ≤ (b : ℝ) * ((b : ℝ) - 1) + b := by nlinarith
  have h2 : ((a : ℝ) * ((a : ℝ) - 1) + a) / 2 ^ 256 ≤
      ((b : ℝ) * ((b : ℝ) - 1) + b) / 2 ^ 256 :=
    div_le_div_of_nonneg_right h1 (by positivity)
  linarith

/-- `simBound` is bounded by `tightBound` whenever `Qc ≤ M₀` and `Wc + 9 Qc ≤ tightQueries`. -/
theorem simBound_le_tightBound {S NT N SQ Qc Wc X W' : ℕ}
    (hQ : Qc ≤ (NT + X) + (NT + N))
    (hM : Wc + Qc * 9 ≤ tightQueries S NT N X W') :
    simBound NT SQ Qc Wc ≤ tightBound S NT N SQ X W' := by
  unfold simBound tightBound
  have h1 : ((5 * Qc + SQ : ℕ) : ℝ) / 2 ^ 128 ≤
      ((5 * ((NT + X) + (NT + N)) + SQ : ℕ) : ℝ) / 2 ^ 128 :=
    div_le_div_of_nonneg_right (by exact_mod_cast (by omega)) (by positivity)
  have h2 : 3 * ((Wc + Qc * 9 + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 ≤
      3 * ((tightQueries S NT N X W' + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 := by
    have : ((Wc + Qc * 9 + SQ + NT : ℕ) : ℝ) ≤
        ((tightQueries S NT N X W' + SQ + NT : ℕ) : ℝ) := by
      exact_mod_cast (by omega)
    gcongr
  have h3 := (hybridLossCost_mono hM Qc).trans
    (hybridLossCost_mono_right (tightQueries S NT N X W') hQ)
  linarith

/-- **124 bits in the work for `simBound`** when the computation's work `Qc + Wc` is at least a
baseline `X0 ≤ 2 ^ 48` with `NT ≤ X0` and `SQ ≤ 2 * X0`. -/
theorem simBound_bits_124_of_work (NT SQ Qc Wc X0 : ℕ)
    (hX0 : X0 ≤ Qc + Wc) (hB : X0 ≤ 2 ^ 48) (hNT : NT ≤ X0) (hSQ : SQ ≤ 2 * X0) :
    min 1 (simBound NT SQ Qc Wc) ≤ ((Qc + Wc : ℕ) : ℝ) / 2 ^ 124 := by
  rw [simBound_eq]
  have hcore := bitsCore_min (ε := 1 / 2 ^ 128) (a := 9) (ρ := 3) (B := 2 ^ 48)
    (X := ((Qc + Wc : ℕ) : ℝ)) (X0 := (X0 : ℝ)) (m0 := (Qc : ℝ))
    (m := ((Wc + Qc * 9 : ℕ) : ℝ)) (sq := (SQ : ℝ)) (nt := (NT : ℝ)) (K := 0)
    (d := 16) (r := 2) (G := 2 ^ 100)
    (by positivity) (by norm_num) (by norm_num) (Nat.cast_nonneg _)
    (by exact_mod_cast hX0) (by exact_mod_cast hB) (Nat.cast_nonneg _)
    (by exact_mod_cast (by omega : Qc ≤ Qc + Wc)) (Nat.cast_nonneg _)
    (by push_cast; linarith) (Nat.cast_nonneg _) (Nat.cast_nonneg _) le_rfl
    (by
      have hNT' : (NT : ℝ) ≤ X0 := by exact_mod_cast hNT
      have hSQ' : (SQ : ℝ) ≤ 2 * X0 := by exact_mod_cast hSQ
      linarith)
    (by norm_num) (by positivity) (by norm_num) (by exact_mod_cast hSQ)
    (by norm_num) (by norm_num)
  refine hcore.trans (le_of_eq ?_)
  ring

/-- **124 bits in the work for `simBound` after setup and verification**, the shape of
`twoKeyTightErr`: `Qc = (NS + Q) + ND` and `Wc = NS * (S + 1) + W + ND * (S + 1)`, with true work
`T = (NS + Q) + ND + W`, up to `S ≤ 2 ^ 16`, `NS + ND ≤ 2 ^ 48`, `NT ≤ NS + ND`,
`SQ ≤ 2 * (NS + ND)`. -/
theorem simBound_setup_bits_124 (S NT SQ NS ND Q W : ℕ)
    (hS : S ≤ 2 ^ 16) (hB : NS + ND ≤ 2 ^ 48) (hNT : NT ≤ NS + ND)
    (hSQ : SQ ≤ 2 * (NS + ND)) :
    min 1 (simBound NT SQ ((NS + Q) + ND) (NS * (S + 1) + W + ND * (S + 1))) ≤
      (((NS + Q) + ND + W : ℕ) : ℝ) / 2 ^ 124 := by
  rw [simBound_eq]
  have hS' : (S : ℝ) ≤ 2 ^ 16 := by exact_mod_cast hS
  have hX0 : (0 : ℝ) ≤ ((NS + ND : ℕ) : ℝ) := Nat.cast_nonneg _
  have hcore := bitsCore_min (ε := 1 / 2 ^ 128) (a := 9) (ρ := 2 ^ 16 + 4) (B := 2 ^ 48)
    (X := (((NS + Q) + ND + W : ℕ) : ℝ)) (X0 := ((NS + ND : ℕ) : ℝ))
    (m0 := (((NS + Q) + ND : ℕ) : ℝ))
    (m := ((NS * (S + 1) + W + ND * (S + 1) + ((NS + Q) + ND) * 9 : ℕ) : ℝ))
    (sq := (SQ : ℝ)) (nt := (NT : ℝ)) (K := ((NS + ND : ℕ) : ℝ) * ((S : ℝ) + 1))
    (d := 16) (r := 2) (G := 2 ^ 100)
    (by positivity) (by norm_num) (by norm_num) hX0
    (by exact_mod_cast (by omega : NS + ND ≤ (NS + Q) + ND + W))
    (by exact_mod_cast hB) (Nat.cast_nonneg _)
    (by exact_mod_cast (by omega : (NS + Q) + ND ≤ (NS + Q) + ND + W))
    (Nat.cast_nonneg _)
    (by push_cast; nlinarith)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by positivity)
    (by
      have h1 : ((NS + ND : ℕ) : ℝ) * ((S : ℝ) + 4) ≤ ((NS + ND : ℕ) : ℝ) * (2 ^ 16 + 4) :=
        mul_le_mul_of_nonneg_left (by linarith) hX0
      have hNT' : (NT : ℝ) ≤ ((NS + ND : ℕ) : ℝ) := by exact_mod_cast hNT
      have hSQ' : (SQ : ℝ) ≤ 2 * ((NS + ND : ℕ) : ℝ) := by exact_mod_cast hSQ
      nlinarith)
    (by norm_num) (by positivity) (by norm_num) (by exact_mod_cast hSQ)
    (by norm_num) (by norm_num)
  refine hcore.trans (le_of_eq ?_)
  ring

/-- **123.4 bits in the work for `simBound` after setup and verification**, up to `S ≤ 2 ^ 24`
when `4 * SQ ≤ 75 * (NS + ND)`. -/
theorem simBound_setup_bits_123_4 (S NT SQ NS ND Q W : ℕ)
    (hS : S ≤ 2 ^ 24) (hB : NS + ND ≤ 2 ^ 48) (hNT : NT ≤ NS + ND)
    (hSQ : 4 * SQ ≤ 75 * (NS + ND)) :
    min 1 (simBound NT SQ ((NS + Q) + ND) (NS * (S + 1) + W + ND * (S + 1))) ≤
      (((NS + Q) + ND + W : ℕ) : ℝ) / 2 ^ (123.4 : ℝ) := by
  rw [simBound_eq]
  have hS' : (S : ℝ) ≤ 2 ^ 24 := by exact_mod_cast hS
  have hX0 : (0 : ℝ) ≤ ((NS + ND : ℕ) : ℝ) := Nat.cast_nonneg _
  have hSQ' : (SQ : ℝ) ≤ (75 / 4 : ℝ) * ((NS + ND : ℕ) : ℝ) := by
    have : ((4 * SQ : ℕ) : ℝ) ≤ ((75 * (NS + ND) : ℕ) : ℝ) := by exact_mod_cast hSQ
    push_cast at this ⊢
    linarith
  have hcore := bitsCore_min (ε := 1 / 2 ^ 128) (a := 9) (ρ := 2 ^ 24 + 2 + 75 / 4) (B := 2 ^ 48)
    (X := (((NS + Q) + ND + W : ℕ) : ℝ)) (X0 := ((NS + ND : ℕ) : ℝ))
    (m0 := (((NS + Q) + ND : ℕ) : ℝ))
    (m := ((NS * (S + 1) + W + ND * (S + 1) + ((NS + Q) + ND) * 9 : ℕ) : ℝ))
    (sq := (SQ : ℝ)) (nt := (NT : ℝ)) (K := ((NS + ND : ℕ) : ℝ) * ((S : ℝ) + 1))
    (d := 97 / 4) (r := 75 / 4) (G := 2 ^ 100)
    (by positivity) (by norm_num) (by norm_num) hX0
    (by exact_mod_cast (by omega : NS + ND ≤ (NS + Q) + ND + W))
    (by exact_mod_cast hB) (Nat.cast_nonneg _)
    (by exact_mod_cast (by omega : (NS + Q) + ND ≤ (NS + Q) + ND + W))
    (Nat.cast_nonneg _)
    (by push_cast; nlinarith)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by positivity)
    (by
      have h1 : ((NS + ND : ℕ) : ℝ) * ((S : ℝ) + 2 + 75 / 4) ≤
          ((NS + ND : ℕ) : ℝ) * (2 ^ 24 + 2 + 75 / 4) :=
        mul_le_mul_of_nonneg_left (by linarith) hX0
      have hNT' : (NT : ℝ) ≤ ((NS + ND : ℕ) : ℝ) := by exact_mod_cast hNT
      nlinarith)
    (by norm_num) (by positivity) (by norm_num) hSQ'
    (by norm_num) (by norm_num)
  exact hcore.trans (mul_div_le_div_two_rpow (lam := 123.4) 5 617 (by norm_num) (Nat.cast_nonneg _)
    (by norm_num) (by norm_num) (by norm_num))

/-- **122.5 bits in the work for `simBound` after setup and verification**, up to `S ≤ 2 ^ 24`
when `SQ ≤ 40 * (NS + ND)`. -/
theorem simBound_setup_bits_122_5 (S NT SQ NS ND Q W : ℕ)
    (hS : S ≤ 2 ^ 24) (hB : NS + ND ≤ 2 ^ 48) (hNT : NT ≤ NS + ND)
    (hSQ : SQ ≤ 40 * (NS + ND)) :
    min 1 (simBound NT SQ ((NS + Q) + ND) (NS * (S + 1) + W + ND * (S + 1))) ≤
      (((NS + Q) + ND + W : ℕ) : ℝ) / 2 ^ (122.5 : ℝ) := by
  rw [simBound_eq]
  have hS' : (S : ℝ) ≤ 2 ^ 24 := by exact_mod_cast hS
  have hX0 : (0 : ℝ) ≤ ((NS + ND : ℕ) : ℝ) := Nat.cast_nonneg _
  have hcore := bitsCore_min (ε := 1 / 2 ^ 128) (a := 9) (ρ := 2 ^ 24 + 42) (B := 2 ^ 48)
    (X := (((NS + Q) + ND + W : ℕ) : ℝ)) (X0 := ((NS + ND : ℕ) : ℝ))
    (m0 := (((NS + Q) + ND : ℕ) : ℝ))
    (m := ((NS * (S + 1) + W + ND * (S + 1) + ((NS + Q) + ND) * 9 : ℕ) : ℝ))
    (sq := (SQ : ℝ)) (nt := (NT : ℝ)) (K := ((NS + ND : ℕ) : ℝ) * ((S : ℝ) + 1))
    (d := 181 / 4) (r := 40) (G := 2 ^ 100)
    (by positivity) (by norm_num) (by norm_num) hX0
    (by exact_mod_cast (by omega : NS + ND ≤ (NS + Q) + ND + W))
    (by exact_mod_cast hB) (Nat.cast_nonneg _)
    (by exact_mod_cast (by omega : (NS + Q) + ND ≤ (NS + Q) + ND + W))
    (Nat.cast_nonneg _)
    (by push_cast; nlinarith)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by positivity)
    (by
      have h1 : ((NS + ND : ℕ) : ℝ) * ((S : ℝ) + 42) ≤ ((NS + ND : ℕ) : ℝ) * (2 ^ 24 + 42) :=
        mul_le_mul_of_nonneg_left (by linarith) hX0
      have hNT' : (NT : ℝ) ≤ ((NS + ND : ℕ) : ℝ) := by exact_mod_cast hNT
      have hSQ' : (SQ : ℝ) ≤ 40 * ((NS + ND : ℕ) : ℝ) := by exact_mod_cast hSQ
      nlinarith)
    (by norm_num) (by positivity) (by norm_num) (by exact_mod_cast hSQ)
    (by norm_num) (by norm_num)
  exact hcore.trans (mul_div_le_div_two_rpow (lam := 122.5) 2 245 (by norm_num) (Nat.cast_nonneg _)
    (by norm_num) (by norm_num) (by norm_num))

/-- **Linear regime of `simBound` after setup and verification** below `2 ^ 120.6`. -/
theorem simBound_setup_le_six_of_le_120_6 (S NT SQ NS ND Q W : ℕ)
    (hS : S ≤ 2 ^ 24) (hB : NS + ND ≤ 2 ^ 48) (hNT : NT ≤ NS + ND)
    (hSQ : SQ ≤ 40 * (NS + ND))
    (hT : (((NS + Q) + ND + W : ℕ) : ℝ) ≤ 2 ^ (120.6 : ℝ)) :
    simBound NT SQ ((NS + Q) + ND) (NS * (S + 1) + W + ND * (S + 1)) ≤
      (6 * (((NS + Q) + ND + W : ℕ) : ℝ) + SQ) / 2 ^ 128 := by
  rw [simBound_eq]
  have hS' : (S : ℝ) ≤ 2 ^ 24 := by exact_mod_cast hS
  have hX0 : (0 : ℝ) ≤ ((NS + ND : ℕ) : ℝ) := Nat.cast_nonneg _
  have hk : (2 : ℝ) ^ (120.6 : ℝ) ≤ 152 / 100 * 2 ^ 120 :=
    two_rpow_le_mul (k := 120.6) 5 603 120 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hcore := bitsCore_six (ε := 1 / 2 ^ 128) (a := 9) (ρ := 2 ^ 24 + 42) (B := 2 ^ 48)
    (X := (((NS + Q) + ND + W : ℕ) : ℝ)) (X0 := ((NS + ND : ℕ) : ℝ))
    (m0 := (((NS + Q) + ND : ℕ) : ℝ))
    (m := ((NS * (S + 1) + W + ND * (S + 1) + ((NS + Q) + ND) * 9 : ℕ) : ℝ))
    (sq := (SQ : ℝ)) (nt := (NT : ℝ)) (K := ((NS + ND : ℕ) : ℝ) * ((S : ℝ) + 1))
    (Xk := 152 / 100 * 2 ^ 120)
    (by positivity) (by norm_num) (by norm_num) hX0
    (by exact_mod_cast (by omega : NS + ND ≤ (NS + Q) + ND + W))
    (by exact_mod_cast hB) (Nat.cast_nonneg _)
    (by exact_mod_cast (by omega : (NS + Q) + ND ≤ (NS + Q) + ND + W))
    (Nat.cast_nonneg _)
    (by push_cast; nlinarith)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by positivity)
    (by
      have h1 : ((NS + ND : ℕ) : ℝ) * ((S : ℝ) + 42) ≤ ((NS + ND : ℕ) : ℝ) * (2 ^ 24 + 42) :=
        mul_le_mul_of_nonneg_left (by linarith) hX0
      have hNT' : (NT : ℝ) ≤ ((NS + ND : ℕ) : ℝ) := by exact_mod_cast hNT
      have hSQ' : (SQ : ℝ) ≤ 40 * ((NS + ND : ℕ) : ℝ) := by exact_mod_cast hSQ
      nlinarith)
    (hT.trans hk) (by norm_num)
  refine hcore.trans (le_of_eq ?_)
  ring

/-- **124 bits for arbitrary `simBound`** (without any lower bound on `Qc`), charging the baseline
work `2 * NT + N`. -/
theorem simBound_bits_124_of_tight (S NT N SQ Qc Wc : ℕ)
    (hS : S ≤ 2 ^ 16) (hN : NT + (NT + N) ≤ 2 ^ 48) (hSQ : SQ ≤ 2 * (NT + (NT + N))) :
    min 1 (simBound NT SQ Qc Wc) ≤ (((NT + Qc) + (NT + N) + Wc : ℕ) : ℝ) / 2 ^ 124 := by
  refine (min_le_min_left 1 (simBound_le_tightBound (S := S) (N := N) (X := Qc) (W' := Wc)
    (by omega) (by unfold tightQueries; exact Nat.le_add_left _ _))).trans ?_
  exact tightBound_bits_124 S NT N SQ Qc Wc hS hN hSQ

end Cryptix.CertiFRI.P3.TightBound

import CryptixProofs.CertiFRI.P3.GoldilocksExt3JohnsonPinned
import CryptixProofs.CertiFRI.P3.GoldilocksExt3JohnsonPinnedMulti
import CryptixProofs.CertiFRI.P3.GoldilocksExt3JohnsonPinnedMultiFast133
import CryptixProofs.CertiFRI.P3.GoldilocksExt3Qrom64
import CryptixProofs.CertiFRI.Qrom.ConcreteBridge

/-!
# Unconditional Full-Cap (`~61.7`-Bit) & Concrete-Bridge `64.0`-Bit Standard-QRO Soundness

Packages the concrete-bridge (`ConcreteBridge.lean`) unconditional standard-QRO soundness stack
over `Goldilocks^3` (`Fp3Model`) and 32-byte `Cryptix.CertiFRI.P3.Digest` (`|Digest| = 2 ^ 256`) with:
* **ZERO abstract `SpongeDbBridge`**, **ZERO abstract `encQuery`**, **ZERO `CompInDomain`**,
  and **ZERO `hAcc`** (explicit finite ideal-sponge domain `PinnedSpongeQuery sys B`, explicit
  finite answer space `PinnedSpongeAns fslots slots width`, reversible XOR/additive oracle
  `pinnedOpY`, and automatic `CompInDomain` discharge from verifier acceptance).
* **Full-cap (`logMaxHeight ≤ 32`, `2 ^ 30` inner / `2 ^ 28` EP1) theorems (~61.7 bits, Sections 1–4)**:
  plugs the full-Goldilocks `ε_rbr ≤ (3 / 4) / 2 ^ 128` RBR theorems (`rbrSound_pcsTensorP_v6_569`,
  `rbrSound_pcsTensorPMulti_compact400KBBalanced`, `rbrSound_pcsTensorPMulti_compact400KBFast`,
  `rbrSound_pcsTensorPMulti_ultraCompact400KBZk`) directly into
  `stdQro_verifyBatchPinned_concrete_uncond_of_pinPcsStep`, yielding:
  `24 * (Q + Nv)^2 / 2^128 + 96 * (Q + Nv)^3 / 2^256 + 2 * Nv / |Y|`
  (cleanly `≤ (7 / 8) * ((Q + Nv)^2 / 2^123)` and `< 1` for `(Q + Nv)^2 ≤ 2^123`, and
  `≤ ((Q + Nv) / 2^61)^2` for `Q + Nv ≤ 2^61`) with **ZERO `BatchLogDegLE 23` restriction,
  ZERO `hk` restriction, ZERO `hpreH` restriction, and exact match to `Admissible.pinningOk` at
  `L = 5, 8, 7, 10` (`2 ^ 128`)**.
* **Tightened `64.0`-bit concrete-bridge theorems (Section 5)**:
  specializes all four `BatchLogDegLE 23` / `21` + `(3 / 4) / 2 ^ 133` unconditional theorems
  from `GoldilocksExt3Qrom64.lean` onto the same concrete `PinnedSpongeQuery`/`PinnedSpongeAns`
  oracle (zero abstract bridge, zero `CompInDomain`), yielding `≤ ((Q + Nv) / 2 ^ 64) ^ 2` and `< 1`
  for `Q + Nv ≤ 2 ^ 64`.

All theorems depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

namespace Cryptix.CertiFRI.P3.GoldilocksExt3

open Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Stark
  Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Qrom

section Helpers

private theorem measProb_drop_true {S : Type*} [Fintype S] {A B C : S → Prop}
    [DecidablePred fun s => A s ∧ B s ∧ C s]
    [DecidablePred fun s => A s ∧ B s ∧ True ∧ C s] (ψ : QState S) :
    measProb (fun s => A s ∧ B s ∧ C s) ψ =
      measProb (fun s => A s ∧ B s ∧ True ∧ C s) ψ := by
  unfold measProb sqNorm
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases h : A s ∧ B s ∧ C s
  · simp [proj, h]
  · simp [proj, h]

/-- Core concrete full-cap unconditional standard-QRO theorem (drops `True` from `P_att`). -/
private theorem stdQroFull_concrete_core
    {fslots slots width : ℕ} {W_aux : Type} [Fintype W_aux]
    (s₀ : Digest) (sys : System Goldilocks Digest) (θ : ℝ) (B : Bounds)
    (multiArity : Bool) (hcap : multiArity = true → 0 < sys.fri.maxLogArity)
    (hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain)
    (hmainW : ∀ c ∈ sys.circuits.toList, 0 < c.mainWidth)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    {N : ℕ} (hN : BoundsLE sys B N) (hNp : N < Goldilocks.order)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2) {L : ℕ}
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1)
    (hfslots : 32 ≤ fslots)
    (hstep : PinPcsStep (pinPcs (fslots := fslots) (slots := slots) (width := width)
      multiArity starkModel sys θ) ((3 / 4 : ℝ) / 2 ^ 128))
    (hε : ∀ i, roundErrP starkModel sys B L ((3 / 4 : ℝ) / 2 ^ 128) i ≤ (3 / 4 : ℝ) / 2 ^ 128)
    {advU : ℕ →
      QState (PinnedSpongeQuery sys B × (PinnedSpongeAns fslots slots width × W_aux)) →
      QState (PinnedSpongeQuery sys B × (PinnedSpongeAns fslots slots width × W_aux))}
    (hAdvU : ∀ k, IsUnitary (advU k))
    {ψ0 : QState (PinnedSpongeQuery sys B × (PinnedSpongeAns fslots slots width × W_aux))}
    (hψ0 : IsUnitState ψ0)
    (Q Nv : ℕ)
    (hNv : B.shards * shardQueriesPinnedSponge sys B 32 ≤ Nv)
    (attempt : PinnedSpongeQuery sys B × (PinnedSpongeAns fslots slots width × W_aux) →
      PAttemptPruned Goldilocks GoldilocksExt3 Digest)
    [∀ H : PinnedSpongeQuery sys B → PinnedSpongeAns fslots slots width,
      DecidablePred (fun a : PinnedSpongeQuery sys B × (PinnedSpongeAns fslots slots width × W_aux) =>
      batchPinnedPrunedSpongeAccepts s₀ starkModel sys multiArity
        (pinnedSpongeOracle sys B H) (attempt a) = true ∧
      BatchCoveredPinned sys B (attempt a) ∧
      ¬ BatchHasWitness starkModel sys (attempt a))] :
    (1 / (Fintype.card (PinnedSpongeQuery sys B → PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H : PinnedSpongeQuery sys B → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          batchPinnedPrunedSpongeAccepts s₀ starkModel sys multiArity
            (pinnedSpongeOracle sys B H) (attempt a) = true ∧
          BatchCoveredPinned sys B (attempt a) ∧
          ¬ BatchHasWitness starkModel sys (attempt a))
        (runWithOracle H advU (permOracleV pinnedOpY) ψ0 Q) ≤
      24 * ((Q + Nv : ℕ) : ℝ) ^ 2 / (2 : ℝ) ^ 128 +
        96 * ((Q + Nv : ℕ) : ℝ) ^ 3 / (2 : ℝ) ^ 256 +
        2 * (Nv : ℝ) / (Fintype.card (PinnedSpongeAns fslots slots width) : ℝ) := by
  classical
  have hmain := stdQro_verifyBatchPinned_concrete_uncond_of_pinPcsStep
    s₀ sys θ B multiArity hcap (batchVariant sys B N)
    (pinPcs multiArity starkModel sys θ) (fun _ _ h => h) (fun _ => True)
    (fun a _ _ hpre => batchVariant_dec0 (EF := GoldilocksExt3) starkModel.base hN
      (Fp3Model.natCast_inj_le hNp) hpre)
    (fun γ i proof hi => batchVariant_shard starkModel.base sys B (Fp3Model.natCast_inj_le hNp) γ
      (hi.le.trans hN.shards) (secondMessage proof))
    hplain hmainW hfixed hheightOk hθ0 hθ1 hgap hL (by positivity) hfslots hstep hε (by positivity)
    hAdvU hψ0 Q Nv hNv attempt
  have heq :
      (∑ H : PinnedSpongeQuery sys B → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          batchPinnedPrunedSpongeAccepts s₀ starkModel sys multiArity
            (pinnedSpongeOracle sys B H) (attempt a) = true ∧
          BatchCoveredPinned sys B (attempt a) ∧
          ¬ BatchHasWitness starkModel sys (attempt a))
        (runWithOracle H advU (permOracleV pinnedOpY) ψ0 Q)) =
      (∑ H : PinnedSpongeQuery sys B → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          batchPinnedPrunedSpongeAccepts s₀ starkModel sys multiArity
            (pinnedSpongeOracle sys B H) (attempt a) = true ∧
          BatchCoveredPinned sys B (attempt a) ∧
          True ∧
          ¬ BatchHasWitness starkModel sys (attempt a))
        (runWithOracle H advU (permOracleV pinnedOpY) ψ0 Q)) :=
    Finset.sum_congr rfl fun H _ => measProb_drop_true _
  rw [heq]
  refine hmain.trans_eq ?_
  ring

private theorem bound_61_of_61_5 {Q Nv : ℕ} (hQ : Q + Nv ≤ 2 ^ 61) :
    (Q + Nv) ^ 2 ≤ 2 ^ 123 ∧
    (7 / 8 : ℝ) * (((Q + Nv : ℝ) ^ 2) / (2 : ℝ) ^ 123) ≤ ((Q + Nv : ℝ) / 2 ^ 61) ^ 2 := by
  constructor
  · calc (Q + Nv) ^ 2 ≤ (2 ^ 61) ^ 2 := Nat.pow_le_pow_left hQ 2
      _ = 2 ^ 122 := by norm_num
      _ ≤ 2 ^ 123 := by norm_num
  · have hnn : 0 ≤ ((Q + Nv : ℝ) ^ 2) := sq_nonneg _
    have heq : ((Q + Nv : ℝ) / 2 ^ 61) ^ 2 = 2 * (((Q + Nv : ℝ) ^ 2) / (2 : ℝ) ^ 123) := by ring
    rw [heq]
    nlinarith [div_nonneg hnn (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ 123)]

set_option maxRecDepth 8000 in
private theorem sub_one_of_61_5 {Q Nv : ℕ} (hQ : (Q + Nv) ^ 2 ≤ 2 ^ 123) :
    (7 / 8 : ℝ) * (((Q + Nv : ℝ) ^ 2) / (2 : ℝ) ^ 123) < 1 := by
  have hle : ((Q + Nv : ℝ) ^ 2) / (2 : ℝ) ^ 123 ≤ 1 := by
    rw [div_le_one (by positivity)]
    have : (((Q + Nv) ^ 2 : ℕ) : ℝ) ≤ ((2 ^ 123 : ℕ) : ℝ) := by exact_mod_cast hQ
    simpa only [Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat] using this
  linarith

end Helpers

/-! ## 1. Full-Cap Inner `v6` Binary-Arity (`logMaxHeight ≤ 32`, `θ = 569 / 1024`, `L = 5`) -/

section FullV6Binary

variable {fslots slots width : ℕ} {W_aux : Type} [Fintype W_aux]

/-- **Unconditional full-cap (`logMaxHeight ≤ 32`, `2 ^ 30` rows) standard-QRO soundness for inner
`v6` binary-arity `verifyBatchTensorPinned`** (`θ = 569 / 1024`, `L = 5`, `ε_rbr = (3 / 4) / 2 ^ 128`,
`~61.7` bits): ZERO `BatchLogDegLE` restriction, ZERO `hk`, ZERO `hpreH`, ZERO `hAcc`, ZERO
`CompInDomain`, and concrete `PinnedSpongeQuery`/`PinnedSpongeAns` oracle. -/
theorem stdQroFull_verifyBatchTensorPinned_v6_uncond
    (s₀ : Digest) (sys : System Goldilocks Digest) (B : Bounds)
    (hbl : sys.fri.logBlowup = 2) (hqn : 128 ≤ sys.fri.numQueries)
    (hqpow : sys.fri.queryPowBits = 20)
    (hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain)
    (hmainW : ∀ c ∈ sys.circuits.toList, 0 < c.mainWidth)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    {N : ℕ} (hN : BoundsLE sys B N) (hNp : N < Goldilocks.order)
    (hC : 4 * 2 ^ 128 * (5 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (5 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 3)
    (hβ : 4 * 2 ^ 128 * (2 * rowItemBound B) ≤ 3 * Goldilocks.order ^ 3)
    (hγ : 4 * 2 ^ 128 * (2 * rowItemBound B * lenBound sys B) ≤ 3 * Goldilocks.order ^ 3)
    (hpin : 4 * 2 ^ 128 * (10 * B.rows) ≤ 3 * Goldilocks.order ^ 3)
    (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hcommit : sys.fri.commitPowBits ≤ width) (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : 32 ≤ width)
    {advU : ℕ →
      QState (PinnedSpongeQuery sys B × (PinnedSpongeAns fslots slots width × W_aux)) →
      QState (PinnedSpongeQuery sys B × (PinnedSpongeAns fslots slots width × W_aux))}
    (hAdvU : ∀ k, IsUnitary (advU k))
    {ψ0 : QState (PinnedSpongeQuery sys B × (PinnedSpongeAns fslots slots width × W_aux))}
    (hψ0 : IsUnitState ψ0)
    (Q Nv : ℕ)
    (hNv : B.shards * shardQueriesPinnedSponge sys B 32 ≤ Nv)
    (attempt : PinnedSpongeQuery sys B × (PinnedSpongeAns fslots slots width × W_aux) →
      PAttemptPruned Goldilocks GoldilocksExt3 Digest)
    [∀ H : PinnedSpongeQuery sys B → PinnedSpongeAns fslots slots width,
      DecidablePred (fun a =>
      batchPinnedPrunedSpongeAccepts s₀ starkModel sys false
        (pinnedSpongeOracle sys B H) (attempt a) = true ∧
      BatchCoveredPinned sys B (attempt a) ∧
      ¬ BatchHasWitness starkModel sys (attempt a))] :
    (1 / (Fintype.card (PinnedSpongeQuery sys B → PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H : PinnedSpongeQuery sys B → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          batchPinnedPrunedSpongeAccepts s₀ starkModel sys false
            (pinnedSpongeOracle sys B H) (attempt a) = true ∧
          BatchCoveredPinned sys B (attempt a) ∧
          ¬ BatchHasWitness starkModel sys (attempt a))
        (runWithOracle H advU (permOracleV pinnedOpY) ψ0 Q) ≤
      24 * ((Q + Nv : ℕ) : ℝ) ^ 2 / (2 : ℝ) ^ 128 +
        96 * ((Q + Nv : ℕ) : ℝ) ^ 3 / (2 : ℝ) ^ 256 +
        2 * (Nv : ℝ) / (Fintype.card (PinnedSpongeAns fslots slots width) : ℝ) :=
  stdQroFull_concrete_core s₀ sys (569 / 1024) B false (fun h => absurd h Bool.false_ne_true)
    hplain hmainW hfixed hheightOk hN hNp (by norm_num) (by norm_num) (by rw [hbl]; norm_num)
    (L := 5) (by rw [hbl]; norm_num) hfslots
    (pinPcsStep_bin (by positivity) hfslots hslots hwidth hcommit hquery
      (fun v hs => rbrSound_pcsTensorP_v6_569 sys hbl hqn hqpow v hs))
    (roundErrP_le_128 sys B 5 hC hZ hβ hγ (by rw [show Nat.choose 5 2 = 10 by decide]; exact hpin))
    hAdvU hψ0 Q Nv hNv attempt

/-- **Checked full-cap unconditional standard-QRO soundness for inner `v6`**: exact match to
`Pinned.keyAdmissionOk` (`sys.admissible`, `Admissible.pinningOk Goldilocks.order 3 5 B sys`,
`Admissible.mainWidthOk sys`). -/
theorem stdQroFull_verifyBatchTensorPinned_v6_uncond_checked
    (s₀ : Digest) (sys : System Goldilocks Digest) (B : BatchBounds)
    (hbl : sys.fri.logBlowup = 2) (hqn : 128 ≤ sys.fri.numQueries)
    (hqpow : sys.fri.queryPowBits = 20)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 B sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hcommit : sys.fri.commitPowBits ≤ width) (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : 32 ≤ width)
    {advU : ℕ →
      QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux)) →
      QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
    (hAdvU : ∀ k, IsUnitary (advU k))
    {ψ0 : QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
    (hψ0 : IsUnitState ψ0)
    (Q Nv : ℕ)
    (hNv : B.toBounds.shards * shardQueriesPinnedSponge sys B.toBounds 32 ≤ Nv)
    (attempt : PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux) →
      PAttemptPruned Goldilocks GoldilocksExt3 Digest)
    [∀ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
      DecidablePred (fun a =>
      batchPinnedPrunedSpongeAccepts s₀ starkModel sys false
        (pinnedSpongeOracle sys B.toBounds H) (attempt a) = true ∧
      BatchCoveredPinned sys B.toBounds (attempt a) ∧
      ¬ BatchHasWitness starkModel sys (attempt a))] :
    (1 / (Fintype.card (PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          batchPinnedPrunedSpongeAccepts s₀ starkModel sys false
            (pinnedSpongeOracle sys B.toBounds H) (attempt a) = true ∧
          BatchCoveredPinned sys B.toBounds (attempt a) ∧
          ¬ BatchHasWitness starkModel sys (attempt a))
        (runWithOracle H advU (permOracleV pinnedOpY) ψ0 Q) ≤
      24 * ((Q + Nv : ℕ) : ℝ) ^ 2 / (2 : ℝ) ^ 128 +
        96 * ((Q + Nv : ℕ) : ℝ) ^ 3 / (2 : ℝ) ^ 256 +
        2 * (Nv : ℝ) / (Fintype.card (PinnedSpongeAns fslots slots width) : ℝ) := by
  obtain ⟨hC, hZ, hpin, hβ, hγ, hN, hNp⟩ := Admissible.pinningOk_sound hpinOk
  obtain ⟨hfixed, hheightOk, hplain⟩ := System.admissible_sound hadm
  exact stdQroFull_verifyBatchTensorPinned_v6_uncond s₀ sys B.toBounds hbl hqn hqpow
    (fun c hc => hplain c (Array.mem_toList_iff.mp hc)) (Admissible.mainWidthOk_sound hmainOk)
    hfixed hheightOk hN hNp hC hZ hβ hγ
    (by rw [show Nat.choose 5 2 = 10 by decide] at hpin; exact hpin)
    hfslots hslots hcommit hquery hwidth hAdvU hψ0 Q Nv hNv attempt

/-- **Clean `61.5`-bit corollary (`≤ (7 / 8) * ((Q + Nv)^2 / 2 ^ 123)`) for full-cap inner `v6`**. -/
theorem stdQro61_5_verifyBatchTensorPinned_v6_uncond_checked
    (s₀ : Digest) (sys : System Goldilocks Digest) (B : BatchBounds)
    (hbl : sys.fri.logBlowup = 2) (hqn : 128 ≤ sys.fri.numQueries)
    (hqpow : sys.fri.queryPowBits = 20)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 B sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hcommit : sys.fri.commitPowBits ≤ width) (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : 32 ≤ width)
    {advU : ℕ →
      QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux)) →
      QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
    (hAdvU : ∀ k, IsUnitary (advU k))
    {ψ0 : QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
    (hψ0 : IsUnitState ψ0)
    {Q Nv : ℕ} (hQ : (Q + Nv) ^ 2 ≤ 2 ^ 123)
    (hNv : B.toBounds.shards * shardQueriesPinnedSponge sys B.toBounds 32 ≤ Nv)
    (attempt : PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux) →
      PAttemptPruned Goldilocks GoldilocksExt3 Digest)
    [∀ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
      DecidablePred (fun a =>
      batchPinnedPrunedSpongeAccepts s₀ starkModel sys false
        (pinnedSpongeOracle sys B.toBounds H) (attempt a) = true ∧
      BatchCoveredPinned sys B.toBounds (attempt a) ∧
      ¬ BatchHasWitness starkModel sys (attempt a))] :
    (1 / (Fintype.card (PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          batchPinnedPrunedSpongeAccepts s₀ starkModel sys false
            (pinnedSpongeOracle sys B.toBounds H) (attempt a) = true ∧
          BatchCoveredPinned sys B.toBounds (attempt a) ∧
          ¬ BatchHasWitness starkModel sys (attempt a))
        (runWithOracle H advU (permOracleV pinnedOpY) ψ0 Q) ≤
      (7 / 8 : ℝ) * (((Q + Nv : ℝ) ^ 2) / (2 : ℝ) ^ 123) :=
  (stdQroFull_verifyBatchTensorPinned_v6_uncond_checked s₀ sys B hbl hqn hqpow hadm hpinOk hmainOk
    hfslots hslots hcommit hquery hwidth hAdvU hψ0 Q Nv hNv attempt).trans
    (fullCap_qrom_bound_61_5 hQ (card_pinnedSpongeAns_ge fslots slots width))

set_option maxRecDepth 8000 in
/-- **Clean `61`-bit corollary (`≤ ((Q + Nv) / 2 ^ 61) ^ 2`) for full-cap inner `v6`**. -/
theorem stdQro61_verifyBatchTensorPinned_v6_uncond_checked
    (s₀ : Digest) (sys : System Goldilocks Digest) (B : BatchBounds)
    (hbl : sys.fri.logBlowup = 2) (hqn : 128 ≤ sys.fri.numQueries)
    (hqpow : sys.fri.queryPowBits = 20)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 B sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hcommit : sys.fri.commitPowBits ≤ width) (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : 32 ≤ width)
    {advU : ℕ →
      QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux)) →
      QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
    (hAdvU : ∀ k, IsUnitary (advU k))
    {ψ0 : QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
    (hψ0 : IsUnitState ψ0)
    {Q Nv : ℕ} (hQ : Q + Nv ≤ 2 ^ 61)
    (hNv : B.toBounds.shards * shardQueriesPinnedSponge sys B.toBounds 32 ≤ Nv)
    (attempt : PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux) →
      PAttemptPruned Goldilocks GoldilocksExt3 Digest)
    [∀ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
      DecidablePred (fun a =>
      batchPinnedPrunedSpongeAccepts s₀ starkModel sys false
        (pinnedSpongeOracle sys B.toBounds H) (attempt a) = true ∧
      BatchCoveredPinned sys B.toBounds (attempt a) ∧
      ¬ BatchHasWitness starkModel sys (attempt a))] :
    (1 / (Fintype.card (PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          batchPinnedPrunedSpongeAccepts s₀ starkModel sys false
            (pinnedSpongeOracle sys B.toBounds H) (attempt a) = true ∧
          BatchCoveredPinned sys B.toBounds (attempt a) ∧
          ¬ BatchHasWitness starkModel sys (attempt a))
        (runWithOracle H advU (permOracleV pinnedOpY) ψ0 Q) ≤
      ((Q + Nv : ℝ) / 2 ^ 61) ^ 2 :=
  (stdQro61_5_verifyBatchTensorPinned_v6_uncond_checked s₀ sys B hbl hqn hqpow hadm hpinOk hmainOk
    hfslots hslots hcommit hquery hwidth hAdvU hψ0 (bound_61_of_61_5 hQ).1 hNv attempt).trans
    (bound_61_of_61_5 hQ).2

set_option maxRecDepth 4000 in
/-- Strict sub-unit (`< 1`) `61.5`-bit corollary for full-cap inner `v6`. -/
theorem stdQro61_5_verifyBatchTensorPinned_v6_uncond_checked_sub_one
    (s₀ : Digest) (sys : System Goldilocks Digest) (B : BatchBounds)
    (hbl : sys.fri.logBlowup = 2) (hqn : 128 ≤ sys.fri.numQueries)
    (hqpow : sys.fri.queryPowBits = 20)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 B sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hcommit : sys.fri.commitPowBits ≤ width) (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : 32 ≤ width)
    {advU : ℕ →
      QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux)) →
      QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
    (hAdvU : ∀ k, IsUnitary (advU k))
    {ψ0 : QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
    (hψ0 : IsUnitState ψ0)
    {Q Nv : ℕ} (hQ : (Q + Nv) ^ 2 ≤ 2 ^ 123)
    (hNv : B.toBounds.shards * shardQueriesPinnedSponge sys B.toBounds 32 ≤ Nv)
    (attempt : PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux) →
      PAttemptPruned Goldilocks GoldilocksExt3 Digest)
    [∀ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
      DecidablePred (fun a =>
      batchPinnedPrunedSpongeAccepts s₀ starkModel sys false
        (pinnedSpongeOracle sys B.toBounds H) (attempt a) = true ∧
      BatchCoveredPinned sys B.toBounds (attempt a) ∧
      ¬ BatchHasWitness starkModel sys (attempt a))] :
    (1 / (Fintype.card (PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          batchPinnedPrunedSpongeAccepts s₀ starkModel sys false
            (pinnedSpongeOracle sys B.toBounds H) (attempt a) = true ∧
          BatchCoveredPinned sys B.toBounds (attempt a) ∧
          ¬ BatchHasWitness starkModel sys (attempt a))
        (runWithOracle H advU (permOracleV pinnedOpY) ψ0 Q) < 1 :=
  lt_of_le_of_lt
    (stdQro61_5_verifyBatchTensorPinned_v6_uncond_checked s₀ sys B hbl hqn hqpow hadm hpinOk hmainOk
      hfslots hslots hcommit hquery hwidth hAdvU hψ0 hQ hNv attempt)
    (sub_one_of_61_5 hQ)

end FullV6Binary

/-! ## 2. Full-Cap Endpoint 1 `compact400KBBalanced` (`θ = 77 / 256`, `L = 8`) -/

section FullEp1Balanced

variable {fslots slots width : ℕ} {W_aux : Type} [Fintype W_aux]

/-- **Unconditional full-cap (`logMaxHeight ≤ 32`, `2 ^ 28` rows) standard-QRO soundness for
Endpoint 1 `compact400KBBalanced`** (`θ = 77 / 256`, `L = 8`, `ε_rbr = (3 / 4) / 2 ^ 128`,
`~61.7` bits): ZERO `BatchLogDegLE`, ZERO `hk`, ZERO `hpreH`, ZERO `hAcc`, ZERO `CompInDomain`. -/
theorem stdQroFull_verifyBatchTensorMultiArityPinned_ep1_uncond
    (s₀ : Digest) (sys : System Goldilocks Digest) (B : Bounds)
    (hfri : sys.fri = FriParams.compact400KBBalanced)
    (hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain)
    (hmainW : ∀ c ∈ sys.circuits.toList, 0 < c.mainWidth)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    {N : ℕ} (hN : BoundsLE sys B N) (hNp : N < Goldilocks.order)
    (hC : 4 * 2 ^ 128 * (8 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (8 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 3)
    (hβ : 4 * 2 ^ 128 * (2 * rowItemBound B) ≤ 3 * Goldilocks.order ^ 3)
    (hγ : 4 * 2 ^ 128 * (2 * rowItemBound B * lenBound sys B) ≤ 3 * Goldilocks.order ^ 3)
    (hpin : 4 * 2 ^ 128 * (28 * B.rows) ≤ 3 * Goldilocks.order ^ 3)
    (hfslots : 32 ≤ fslots) (hslots : 59 ≤ slots) (hwidth : 32 ≤ width)
    {advU : ℕ →
      QState (PinnedSpongeQuery sys B × (PinnedSpongeAns fslots slots width × W_aux)) →
      QState (PinnedSpongeQuery sys B × (PinnedSpongeAns fslots slots width × W_aux))}
    (hAdvU : ∀ k, IsUnitary (advU k))
    {ψ0 : QState (PinnedSpongeQuery sys B × (PinnedSpongeAns fslots slots width × W_aux))}
    (hψ0 : IsUnitState ψ0)
    (Q Nv : ℕ)
    (hNv : B.shards * shardQueriesPinnedSponge sys B 32 ≤ Nv)
    (attempt : PinnedSpongeQuery sys B × (PinnedSpongeAns fslots slots width × W_aux) →
      PAttemptPruned Goldilocks GoldilocksExt3 Digest)
    [∀ H : PinnedSpongeQuery sys B → PinnedSpongeAns fslots slots width,
      DecidablePred (fun a =>
      batchPinnedPrunedSpongeAccepts s₀ starkModel sys true
        (pinnedSpongeOracle sys B H) (attempt a) = true ∧
      BatchCoveredPinned sys B (attempt a) ∧
      ¬ BatchHasWitness starkModel sys (attempt a))] :
    (1 / (Fintype.card (PinnedSpongeQuery sys B → PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H : PinnedSpongeQuery sys B → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          batchPinnedPrunedSpongeAccepts s₀ starkModel sys true
            (pinnedSpongeOracle sys B H) (attempt a) = true ∧
          BatchCoveredPinned sys B (attempt a) ∧
          ¬ BatchHasWitness starkModel sys (attempt a))
        (runWithOracle H advU (permOracleV pinnedOpY) ψ0 Q) ≤
      24 * ((Q + Nv : ℕ) : ℝ) ^ 2 / (2 : ℝ) ^ 128 +
        96 * ((Q + Nv : ℕ) : ℝ) ^ 3 / (2 : ℝ) ^ 256 +
        2 * (Nv : ℝ) / (Fintype.card (PinnedSpongeAns fslots slots width) : ℝ) := by
  have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
  have hlb : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
  exact stdQroFull_concrete_core s₀ sys (77 / 256) B true (fun _ => hcap)
    hplain hmainW hfixed hheightOk hN hNp (by norm_num) (by norm_num) (by rw [hlb]; norm_num)
    (L := 8) (by rw [hlb]; norm_num) hfslots
    (pinPcsStep_multi hcap (by positivity) hfslots (by rw [hfri]; exact hslots) hwidth
      (by rw [hfri]; exact Nat.zero_le _)
      (by rw [hfri]; dsimp only [FriParams.compact400KBBalanced]; omega)
      (fun v hs => rbrSound_pcsTensorPMulti_compact400KBBalanced sys hfri hcap v hs))
    (roundErrP_le_128 sys B 8 hC hZ hβ hγ (by rw [show Nat.choose 8 2 = 28 by decide]; exact hpin))
    hAdvU hψ0 Q Nv hNv attempt

/-- **Checked full-cap unconditional standard-QRO soundness for Endpoint 1 `compact400KBBalanced`**
(`Admissible.pinningOk Goldilocks.order 3 8 B sys`). -/
theorem stdQroFull_verifyBatchTensorMultiArityPinned_ep1_uncond_checked
    (s₀ : Digest) (sys : System Goldilocks Digest) (B : BatchBounds)
    (hfri : sys.fri = FriParams.compact400KBBalanced)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 8 B sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hfslots : 32 ≤ fslots) (hslots : 59 ≤ slots) (hwidth : 32 ≤ width)
    {advU : ℕ →
      QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux)) →
      QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
    (hAdvU : ∀ k, IsUnitary (advU k))
    {ψ0 : QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
    (hψ0 : IsUnitState ψ0)
    (Q Nv : ℕ)
    (hNv : B.toBounds.shards * shardQueriesPinnedSponge sys B.toBounds 32 ≤ Nv)
    (attempt : PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux) →
      PAttemptPruned Goldilocks GoldilocksExt3 Digest)
    [∀ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
      DecidablePred (fun a =>
      batchPinnedPrunedSpongeAccepts s₀ starkModel sys true
        (pinnedSpongeOracle sys B.toBounds H) (attempt a) = true ∧
      BatchCoveredPinned sys B.toBounds (attempt a) ∧
      ¬ BatchHasWitness starkModel sys (attempt a))] :
    (1 / (Fintype.card (PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          batchPinnedPrunedSpongeAccepts s₀ starkModel sys true
            (pinnedSpongeOracle sys B.toBounds H) (attempt a) = true ∧
          BatchCoveredPinned sys B.toBounds (attempt a) ∧
          ¬ BatchHasWitness starkModel sys (attempt a))
        (runWithOracle H advU (permOracleV pinnedOpY) ψ0 Q) ≤
      24 * ((Q + Nv : ℕ) : ℝ) ^ 2 / (2 : ℝ) ^ 128 +
        96 * ((Q + Nv : ℕ) : ℝ) ^ 3 / (2 : ℝ) ^ 256 +
        2 * (Nv : ℝ) / (Fintype.card (PinnedSpongeAns fslots slots width) : ℝ) := by
  obtain ⟨hC, hZ, hpin, hβ, hγ, hN, hNp⟩ := Admissible.pinningOk_sound hpinOk
  obtain ⟨hfixed, hheightOk, hplain⟩ := System.admissible_sound hadm
  exact stdQroFull_verifyBatchTensorMultiArityPinned_ep1_uncond s₀ sys B.toBounds hfri
    (fun c hc => hplain c (Array.mem_toList_iff.mp hc)) (Admissible.mainWidthOk_sound hmainOk)
    hfixed hheightOk hN hNp hC hZ hβ hγ
    (by rw [show Nat.choose 8 2 = 28 by decide] at hpin; exact hpin)
    hfslots hslots hwidth hAdvU hψ0 Q Nv hNv attempt

/-- **Clean `61.5`-bit corollary (`≤ (7 / 8) * ((Q + Nv)^2 / 2 ^ 123)`) for full-cap EP1 Balanced**. -/
theorem stdQro61_5_verifyBatchTensorMultiArityPinned_ep1_uncond_checked
    (s₀ : Digest) (sys : System Goldilocks Digest) (B : BatchBounds)
    (hfri : sys.fri = FriParams.compact400KBBalanced)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 8 B sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hfslots : 32 ≤ fslots) (hslots : 59 ≤ slots) (hwidth : 32 ≤ width)
    {advU : ℕ →
      QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux)) →
      QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
    (hAdvU : ∀ k, IsUnitary (advU k))
    {ψ0 : QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
    (hψ0 : IsUnitState ψ0)
    {Q Nv : ℕ} (hQ : (Q + Nv) ^ 2 ≤ 2 ^ 123)
    (hNv : B.toBounds.shards * shardQueriesPinnedSponge sys B.toBounds 32 ≤ Nv)
    (attempt : PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux) →
      PAttemptPruned Goldilocks GoldilocksExt3 Digest)
    [∀ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
      DecidablePred (fun a =>
      batchPinnedPrunedSpongeAccepts s₀ starkModel sys true
        (pinnedSpongeOracle sys B.toBounds H) (attempt a) = true ∧
      BatchCoveredPinned sys B.toBounds (attempt a) ∧
      ¬ BatchHasWitness starkModel sys (attempt a))] :
    (1 / (Fintype.card (PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          batchPinnedPrunedSpongeAccepts s₀ starkModel sys true
            (pinnedSpongeOracle sys B.toBounds H) (attempt a) = true ∧
          BatchCoveredPinned sys B.toBounds (attempt a) ∧
          ¬ BatchHasWitness starkModel sys (attempt a))
        (runWithOracle H advU (permOracleV pinnedOpY) ψ0 Q) ≤
      (7 / 8 : ℝ) * (((Q + Nv : ℝ) ^ 2) / (2 : ℝ) ^ 123) :=
  (stdQroFull_verifyBatchTensorMultiArityPinned_ep1_uncond_checked s₀ sys B hfri hadm hpinOk hmainOk
    hfslots hslots hwidth hAdvU hψ0 Q Nv hNv attempt).trans
    (fullCap_qrom_bound_61_5 hQ (card_pinnedSpongeAns_ge fslots slots width))

set_option maxRecDepth 8000 in
/-- **Clean `61`-bit corollary (`≤ ((Q + Nv) / 2 ^ 61) ^ 2`) for full-cap EP1 Balanced**. -/
theorem stdQro61_verifyBatchTensorMultiArityPinned_ep1_uncond_checked
    (s₀ : Digest) (sys : System Goldilocks Digest) (B : BatchBounds)
    (hfri : sys.fri = FriParams.compact400KBBalanced)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 8 B sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hfslots : 32 ≤ fslots) (hslots : 59 ≤ slots) (hwidth : 32 ≤ width)
    {advU : ℕ →
      QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux)) →
      QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
    (hAdvU : ∀ k, IsUnitary (advU k))
    {ψ0 : QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
    (hψ0 : IsUnitState ψ0)
    {Q Nv : ℕ} (hQ : Q + Nv ≤ 2 ^ 61)
    (hNv : B.toBounds.shards * shardQueriesPinnedSponge sys B.toBounds 32 ≤ Nv)
    (attempt : PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux) →
      PAttemptPruned Goldilocks GoldilocksExt3 Digest)
    [∀ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
      DecidablePred (fun a =>
      batchPinnedPrunedSpongeAccepts s₀ starkModel sys true
        (pinnedSpongeOracle sys B.toBounds H) (attempt a) = true ∧
      BatchCoveredPinned sys B.toBounds (attempt a) ∧
      ¬ BatchHasWitness starkModel sys (attempt a))] :
    (1 / (Fintype.card (PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          batchPinnedPrunedSpongeAccepts s₀ starkModel sys true
            (pinnedSpongeOracle sys B.toBounds H) (attempt a) = true ∧
          BatchCoveredPinned sys B.toBounds (attempt a) ∧
          ¬ BatchHasWitness starkModel sys (attempt a))
        (runWithOracle H advU (permOracleV pinnedOpY) ψ0 Q) ≤
      ((Q + Nv : ℝ) / 2 ^ 61) ^ 2 :=
  (stdQro61_5_verifyBatchTensorMultiArityPinned_ep1_uncond_checked s₀ sys B hfri hadm hpinOk hmainOk
    hfslots hslots hwidth hAdvU hψ0 (bound_61_of_61_5 hQ).1 hNv attempt).trans
    (bound_61_of_61_5 hQ).2

set_option maxRecDepth 4000 in
/-- Strict sub-unit (`< 1`) `61.5`-bit corollary for full-cap EP1 Balanced. -/
theorem stdQro61_5_verifyBatchTensorMultiArityPinned_ep1_uncond_checked_sub_one
    (s₀ : Digest) (sys : System Goldilocks Digest) (B : BatchBounds)
    (hfri : sys.fri = FriParams.compact400KBBalanced)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 8 B sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hfslots : 32 ≤ fslots) (hslots : 59 ≤ slots) (hwidth : 32 ≤ width)
    {advU : ℕ →
      QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux)) →
      QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
    (hAdvU : ∀ k, IsUnitary (advU k))
    {ψ0 : QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
    (hψ0 : IsUnitState ψ0)
    {Q Nv : ℕ} (hQ : (Q + Nv) ^ 2 ≤ 2 ^ 123)
    (hNv : B.toBounds.shards * shardQueriesPinnedSponge sys B.toBounds 32 ≤ Nv)
    (attempt : PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux) →
      PAttemptPruned Goldilocks GoldilocksExt3 Digest)
    [∀ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
      DecidablePred (fun a =>
      batchPinnedPrunedSpongeAccepts s₀ starkModel sys true
        (pinnedSpongeOracle sys B.toBounds H) (attempt a) = true ∧
      BatchCoveredPinned sys B.toBounds (attempt a) ∧
      ¬ BatchHasWitness starkModel sys (attempt a))] :
    (1 / (Fintype.card (PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          batchPinnedPrunedSpongeAccepts s₀ starkModel sys true
            (pinnedSpongeOracle sys B.toBounds H) (attempt a) = true ∧
          BatchCoveredPinned sys B.toBounds (attempt a) ∧
          ¬ BatchHasWitness starkModel sys (attempt a))
        (runWithOracle H advU (permOracleV pinnedOpY) ψ0 Q) < 1 :=
  lt_of_le_of_lt
    (stdQro61_5_verifyBatchTensorMultiArityPinned_ep1_uncond_checked s₀ sys B hfri hadm hpinOk
      hmainOk hfslots hslots hwidth hAdvU hψ0 hQ hNv attempt)
    (sub_one_of_61_5 hQ)

end FullEp1Balanced

/-! ## 3. Full-Cap Endpoint 1 `compact400KBFast` (`θ = 79 / 256`, `L = 7`) -/

section FullEp1Fast

variable {fslots slots width : ℕ} {W_aux : Type} [Fintype W_aux]

/-- **Unconditional full-cap standard-QRO soundness for Endpoint 1 `compact400KBFast`**
(`θ = 79 / 256`, `L = 7`, `ε_rbr = (3 / 4) / 2 ^ 128`, `~61.7` bits). -/
theorem stdQroFull_verifyBatchTensorMultiArityPinned_ep1Fast_uncond
    (s₀ : Digest) (sys : System Goldilocks Digest) (B : Bounds)
    (hfri : sys.fri = FriParams.compact400KBFast)
    (hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain)
    (hmainW : ∀ c ∈ sys.circuits.toList, 0 < c.mainWidth)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    {N : ℕ} (hN : BoundsLE sys B N) (hNp : N < Goldilocks.order)
    (hC : 4 * 2 ^ 128 * (7 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (7 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 3)
    (hβ : 4 * 2 ^ 128 * (2 * rowItemBound B) ≤ 3 * Goldilocks.order ^ 3)
    (hγ : 4 * 2 ^ 128 * (2 * rowItemBound B * lenBound sys B) ≤ 3 * Goldilocks.order ^ 3)
    (hpin : 4 * 2 ^ 128 * (21 * B.rows) ≤ 3 * Goldilocks.order ^ 3)
    (hfslots : 32 ≤ fslots) (hslots : 63 ≤ slots) (hwidth : 32 ≤ width)
    {advU : ℕ →
      QState (PinnedSpongeQuery sys B × (PinnedSpongeAns fslots slots width × W_aux)) →
      QState (PinnedSpongeQuery sys B × (PinnedSpongeAns fslots slots width × W_aux))}
    (hAdvU : ∀ k, IsUnitary (advU k))
    {ψ0 : QState (PinnedSpongeQuery sys B × (PinnedSpongeAns fslots slots width × W_aux))}
    (hψ0 : IsUnitState ψ0)
    (Q Nv : ℕ)
    (hNv : B.shards * shardQueriesPinnedSponge sys B 32 ≤ Nv)
    (attempt : PinnedSpongeQuery sys B × (PinnedSpongeAns fslots slots width × W_aux) →
      PAttemptPruned Goldilocks GoldilocksExt3 Digest)
    [∀ H : PinnedSpongeQuery sys B → PinnedSpongeAns fslots slots width,
      DecidablePred (fun a =>
      batchPinnedPrunedSpongeAccepts s₀ starkModel sys true
        (pinnedSpongeOracle sys B H) (attempt a) = true ∧
      BatchCoveredPinned sys B (attempt a) ∧
      ¬ BatchHasWitness starkModel sys (attempt a))] :
    (1 / (Fintype.card (PinnedSpongeQuery sys B → PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H : PinnedSpongeQuery sys B → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          batchPinnedPrunedSpongeAccepts s₀ starkModel sys true
            (pinnedSpongeOracle sys B H) (attempt a) = true ∧
          BatchCoveredPinned sys B (attempt a) ∧
          ¬ BatchHasWitness starkModel sys (attempt a))
        (runWithOracle H advU (permOracleV pinnedOpY) ψ0 Q) ≤
      24 * ((Q + Nv : ℕ) : ℝ) ^ 2 / (2 : ℝ) ^ 128 +
        96 * ((Q + Nv : ℕ) : ℝ) ^ 3 / (2 : ℝ) ^ 256 +
        2 * (Nv : ℝ) / (Fintype.card (PinnedSpongeAns fslots slots width) : ℝ) := by
  have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
  have hlb : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
  exact stdQroFull_concrete_core s₀ sys (79 / 256) B true (fun _ => hcap)
    hplain hmainW hfixed hheightOk hN hNp (by norm_num) (by norm_num) (by rw [hlb]; norm_num)
    (L := 7) (by rw [hlb]; norm_num) hfslots
    (pinPcsStep_multi hcap (by positivity) hfslots (by rw [hfri]; exact hslots) hwidth
      (by rw [hfri]; exact Nat.zero_le _)
      (by rw [hfri]; dsimp only [FriParams.compact400KBFast]; omega)
      (fun v hs => rbrSound_pcsTensorPMulti_compact400KBFast sys hfri hcap v hs))
    (roundErrP_le_128 sys B 7 hC hZ hβ hγ (by rw [show Nat.choose 7 2 = 21 by decide]; exact hpin))
    hAdvU hψ0 Q Nv hNv attempt

/-- **Checked full-cap unconditional standard-QRO soundness for Endpoint 1 `compact400KBFast`**
(`Admissible.pinningOk Goldilocks.order 3 7 B sys`). -/
theorem stdQroFull_verifyBatchTensorMultiArityPinned_ep1Fast_uncond_checked
    (s₀ : Digest) (sys : System Goldilocks Digest) (B : BatchBounds)
    (hfri : sys.fri = FriParams.compact400KBFast)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 7 B sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hfslots : 32 ≤ fslots) (hslots : 63 ≤ slots) (hwidth : 32 ≤ width)
    {advU : ℕ →
      QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux)) →
      QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
    (hAdvU : ∀ k, IsUnitary (advU k))
    {ψ0 : QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
    (hψ0 : IsUnitState ψ0)
    (Q Nv : ℕ)
    (hNv : B.toBounds.shards * shardQueriesPinnedSponge sys B.toBounds 32 ≤ Nv)
    (attempt : PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux) →
      PAttemptPruned Goldilocks GoldilocksExt3 Digest)
    [∀ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
      DecidablePred (fun a =>
      batchPinnedPrunedSpongeAccepts s₀ starkModel sys true
        (pinnedSpongeOracle sys B.toBounds H) (attempt a) = true ∧
      BatchCoveredPinned sys B.toBounds (attempt a) ∧
      ¬ BatchHasWitness starkModel sys (attempt a))] :
    (1 / (Fintype.card (PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          batchPinnedPrunedSpongeAccepts s₀ starkModel sys true
            (pinnedSpongeOracle sys B.toBounds H) (attempt a) = true ∧
          BatchCoveredPinned sys B.toBounds (attempt a) ∧
          ¬ BatchHasWitness starkModel sys (attempt a))
        (runWithOracle H advU (permOracleV pinnedOpY) ψ0 Q) ≤
      24 * ((Q + Nv : ℕ) : ℝ) ^ 2 / (2 : ℝ) ^ 128 +
        96 * ((Q + Nv : ℕ) : ℝ) ^ 3 / (2 : ℝ) ^ 256 +
        2 * (Nv : ℝ) / (Fintype.card (PinnedSpongeAns fslots slots width) : ℝ) := by
  obtain ⟨hC, hZ, hpin, hβ, hγ, hN, hNp⟩ := Admissible.pinningOk_sound hpinOk
  obtain ⟨hfixed, hheightOk, hplain⟩ := System.admissible_sound hadm
  exact stdQroFull_verifyBatchTensorMultiArityPinned_ep1Fast_uncond s₀ sys B.toBounds hfri
    (fun c hc => hplain c (Array.mem_toList_iff.mp hc)) (Admissible.mainWidthOk_sound hmainOk)
    hfixed hheightOk hN hNp hC hZ hβ hγ
    (by rw [show Nat.choose 7 2 = 21 by decide] at hpin; exact hpin)
    hfslots hslots hwidth hAdvU hψ0 Q Nv hNv attempt

/-- **Clean `61`-bit corollary (`≤ ((Q + Nv) / 2 ^ 61) ^ 2`) for full-cap EP1 Fast**. -/
theorem stdQro61_verifyBatchTensorMultiArityPinned_ep1Fast_uncond_checked
    (s₀ : Digest) (sys : System Goldilocks Digest) (B : BatchBounds)
    (hfri : sys.fri = FriParams.compact400KBFast)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 7 B sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hfslots : 32 ≤ fslots) (hslots : 63 ≤ slots) (hwidth : 32 ≤ width)
    {advU : ℕ →
      QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux)) →
      QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
    (hAdvU : ∀ k, IsUnitary (advU k))
    {ψ0 : QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
    (hψ0 : IsUnitState ψ0)
    {Q Nv : ℕ} (hQ : Q + Nv ≤ 2 ^ 61)
    (hNv : B.toBounds.shards * shardQueriesPinnedSponge sys B.toBounds 32 ≤ Nv)
    (attempt : PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux) →
      PAttemptPruned Goldilocks GoldilocksExt3 Digest)
    [∀ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
      DecidablePred (fun a =>
      batchPinnedPrunedSpongeAccepts s₀ starkModel sys true
        (pinnedSpongeOracle sys B.toBounds H) (attempt a) = true ∧
      BatchCoveredPinned sys B.toBounds (attempt a) ∧
      ¬ BatchHasWitness starkModel sys (attempt a))] :
    (1 / (Fintype.card (PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          batchPinnedPrunedSpongeAccepts s₀ starkModel sys true
            (pinnedSpongeOracle sys B.toBounds H) (attempt a) = true ∧
          BatchCoveredPinned sys B.toBounds (attempt a) ∧
          ¬ BatchHasWitness starkModel sys (attempt a))
        (runWithOracle H advU (permOracleV pinnedOpY) ψ0 Q) ≤
      ((Q + Nv : ℝ) / 2 ^ 61) ^ 2 :=
  ((stdQroFull_verifyBatchTensorMultiArityPinned_ep1Fast_uncond_checked s₀ sys B hfri hadm hpinOk
      hmainOk hfslots hslots hwidth hAdvU hψ0 Q Nv hNv attempt).trans
    (fullCap_qrom_bound_61_5 (bound_61_of_61_5 hQ).1
      (card_pinnedSpongeAns_ge fslots slots width))).trans
    (bound_61_of_61_5 hQ).2

end FullEp1Fast

/-! ## 4. Full-Cap Endpoint 1 `ultraCompact400KBZk` (`θ = 37 / 128`, `L = 10`) -/

section FullEp1Compact

variable {fslots slots width : ℕ} {W_aux : Type} [Fintype W_aux]

/-- **Unconditional full-cap standard-QRO soundness for Endpoint 1 `ultraCompact400KBZk`**
(`θ = 37 / 128`, `L = 10`, `ε_rbr = (3 / 4) / 2 ^ 128`, `~61.7` bits; ordinary non-hiding shape). -/
theorem stdQroFull_verifyBatchTensorMultiArityPinned_ep1Compact_uncond
    (s₀ : Digest) (sys : System Goldilocks Digest) (B : Bounds)
    (hfri : sys.fri = FriParams.ultraCompact400KBZk)
    (hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain)
    (hmainW : ∀ c ∈ sys.circuits.toList, 0 < c.mainWidth)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    {N : ℕ} (hN : BoundsLE sys B N) (hNp : N < Goldilocks.order)
    (hC : 4 * 2 ^ 128 * (10 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (10 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 3)
    (hβ : 4 * 2 ^ 128 * (2 * rowItemBound B) ≤ 3 * Goldilocks.order ^ 3)
    (hγ : 4 * 2 ^ 128 * (2 * rowItemBound B * lenBound sys B) ≤ 3 * Goldilocks.order ^ 3)
    (hpin : 4 * 2 ^ 128 * (45 * B.rows) ≤ 3 * Goldilocks.order ^ 3)
    (hfslots : 32 ≤ fslots) (hslots : 56 ≤ slots) (hwidth : 32 ≤ width)
    {advU : ℕ →
      QState (PinnedSpongeQuery sys B × (PinnedSpongeAns fslots slots width × W_aux)) →
      QState (PinnedSpongeQuery sys B × (PinnedSpongeAns fslots slots width × W_aux))}
    (hAdvU : ∀ k, IsUnitary (advU k))
    {ψ0 : QState (PinnedSpongeQuery sys B × (PinnedSpongeAns fslots slots width × W_aux))}
    (hψ0 : IsUnitState ψ0)
    (Q Nv : ℕ)
    (hNv : B.shards * shardQueriesPinnedSponge sys B 32 ≤ Nv)
    (attempt : PinnedSpongeQuery sys B × (PinnedSpongeAns fslots slots width × W_aux) →
      PAttemptPruned Goldilocks GoldilocksExt3 Digest)
    [∀ H : PinnedSpongeQuery sys B → PinnedSpongeAns fslots slots width,
      DecidablePred (fun a =>
      batchPinnedPrunedSpongeAccepts s₀ starkModel sys true
        (pinnedSpongeOracle sys B H) (attempt a) = true ∧
      BatchCoveredPinned sys B (attempt a) ∧
      ¬ BatchHasWitness starkModel sys (attempt a))] :
    (1 / (Fintype.card (PinnedSpongeQuery sys B → PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H : PinnedSpongeQuery sys B → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          batchPinnedPrunedSpongeAccepts s₀ starkModel sys true
            (pinnedSpongeOracle sys B H) (attempt a) = true ∧
          BatchCoveredPinned sys B (attempt a) ∧
          ¬ BatchHasWitness starkModel sys (attempt a))
        (runWithOracle H advU (permOracleV pinnedOpY) ψ0 Q) ≤
      24 * ((Q + Nv : ℕ) : ℝ) ^ 2 / (2 : ℝ) ^ 128 +
        96 * ((Q + Nv : ℕ) : ℝ) ^ 3 / (2 : ℝ) ^ 256 +
        2 * (Nv : ℝ) / (Fintype.card (PinnedSpongeAns fslots slots width) : ℝ) := by
  have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
  have hlb : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
  exact stdQroFull_concrete_core s₀ sys (37 / 128) B true (fun _ => hcap)
    hplain hmainW hfixed hheightOk hN hNp (by norm_num) (by norm_num) (by rw [hlb]; norm_num)
    (L := 10) (by rw [hlb]; norm_num) hfslots
    (pinPcsStep_multi hcap (by positivity) hfslots (by rw [hfri]; exact hslots) hwidth
      (by rw [hfri]; exact Nat.zero_le _)
      (by rw [hfri]; dsimp only [FriParams.ultraCompact400KBZk]; omega)
      (fun v hs => rbrSound_pcsTensorPMulti_ultraCompact400KBZk sys hfri hcap v hs))
    (roundErrP_le_128 sys B 10 hC hZ hβ hγ (by rw [show Nat.choose 10 2 = 45 by decide]; exact hpin))
    hAdvU hψ0 Q Nv hNv attempt

/-- **Checked full-cap unconditional standard-QRO soundness for Endpoint 1 `ultraCompact400KBZk`**
(`Admissible.pinningOk Goldilocks.order 3 10 B sys`). -/
theorem stdQroFull_verifyBatchTensorMultiArityPinned_ep1Compact_uncond_checked
    (s₀ : Digest) (sys : System Goldilocks Digest) (B : BatchBounds)
    (hfri : sys.fri = FriParams.ultraCompact400KBZk)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 10 B sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hfslots : 32 ≤ fslots) (hslots : 56 ≤ slots) (hwidth : 32 ≤ width)
    {advU : ℕ →
      QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux)) →
      QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
    (hAdvU : ∀ k, IsUnitary (advU k))
    {ψ0 : QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
    (hψ0 : IsUnitState ψ0)
    (Q Nv : ℕ)
    (hNv : B.toBounds.shards * shardQueriesPinnedSponge sys B.toBounds 32 ≤ Nv)
    (attempt : PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux) →
      PAttemptPruned Goldilocks GoldilocksExt3 Digest)
    [∀ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
      DecidablePred (fun a =>
      batchPinnedPrunedSpongeAccepts s₀ starkModel sys true
        (pinnedSpongeOracle sys B.toBounds H) (attempt a) = true ∧
      BatchCoveredPinned sys B.toBounds (attempt a) ∧
      ¬ BatchHasWitness starkModel sys (attempt a))] :
    (1 / (Fintype.card (PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          batchPinnedPrunedSpongeAccepts s₀ starkModel sys true
            (pinnedSpongeOracle sys B.toBounds H) (attempt a) = true ∧
          BatchCoveredPinned sys B.toBounds (attempt a) ∧
          ¬ BatchHasWitness starkModel sys (attempt a))
        (runWithOracle H advU (permOracleV pinnedOpY) ψ0 Q) ≤
      24 * ((Q + Nv : ℕ) : ℝ) ^ 2 / (2 : ℝ) ^ 128 +
        96 * ((Q + Nv : ℕ) : ℝ) ^ 3 / (2 : ℝ) ^ 256 +
        2 * (Nv : ℝ) / (Fintype.card (PinnedSpongeAns fslots slots width) : ℝ) := by
  obtain ⟨hC, hZ, hpin, hβ, hγ, hN, hNp⟩ := Admissible.pinningOk_sound hpinOk
  obtain ⟨hfixed, hheightOk, hplain⟩ := System.admissible_sound hadm
  exact stdQroFull_verifyBatchTensorMultiArityPinned_ep1Compact_uncond s₀ sys B.toBounds hfri
    (fun c hc => hplain c (Array.mem_toList_iff.mp hc)) (Admissible.mainWidthOk_sound hmainOk)
    hfixed hheightOk hN hNp hC hZ hβ hγ
    (by rw [show Nat.choose 10 2 = 45 by decide] at hpin; exact hpin)
    hfslots hslots hwidth hAdvU hψ0 Q Nv hNv attempt

/-- **Clean `61`-bit corollary (`≤ ((Q + Nv) / 2 ^ 61) ^ 2`) for full-cap EP1 Compact**. -/
theorem stdQro61_verifyBatchTensorMultiArityPinned_ep1Compact_uncond_checked
    (s₀ : Digest) (sys : System Goldilocks Digest) (B : BatchBounds)
    (hfri : sys.fri = FriParams.ultraCompact400KBZk)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 10 B sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hfslots : 32 ≤ fslots) (hslots : 56 ≤ slots) (hwidth : 32 ≤ width)
    {advU : ℕ →
      QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux)) →
      QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
    (hAdvU : ∀ k, IsUnitary (advU k))
    {ψ0 : QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
    (hψ0 : IsUnitState ψ0)
    {Q Nv : ℕ} (hQ : Q + Nv ≤ 2 ^ 61)
    (hNv : B.toBounds.shards * shardQueriesPinnedSponge sys B.toBounds 32 ≤ Nv)
    (attempt : PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux) →
      PAttemptPruned Goldilocks GoldilocksExt3 Digest)
    [∀ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
      DecidablePred (fun a =>
      batchPinnedPrunedSpongeAccepts s₀ starkModel sys true
        (pinnedSpongeOracle sys B.toBounds H) (attempt a) = true ∧
      BatchCoveredPinned sys B.toBounds (attempt a) ∧
      ¬ BatchHasWitness starkModel sys (attempt a))] :
    (1 / (Fintype.card (PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          batchPinnedPrunedSpongeAccepts s₀ starkModel sys true
            (pinnedSpongeOracle sys B.toBounds H) (attempt a) = true ∧
          BatchCoveredPinned sys B.toBounds (attempt a) ∧
          ¬ BatchHasWitness starkModel sys (attempt a))
        (runWithOracle H advU (permOracleV pinnedOpY) ψ0 Q) ≤
      ((Q + Nv : ℝ) / 2 ^ 61) ^ 2 :=
  ((stdQroFull_verifyBatchTensorMultiArityPinned_ep1Compact_uncond_checked s₀ sys B hfri hadm hpinOk
      hmainOk hfslots hslots hwidth hAdvU hψ0 Q Nv hNv attempt).trans
    (fullCap_qrom_bound_61_5 (bound_61_of_61_5 hQ).1
      (card_pinnedSpongeAns_ge fslots slots width))).trans
    (bound_61_of_61_5 hQ).2

end FullEp1Compact

/-! ## 5. Concrete-Bridge `64.0`-Bit Unconditional Standard-QRO (`BatchLogDegLE 23` / `21` + `2 ^ 133`) -/

section ConcreteQrom64

variable {fslots slots width : ℕ} {W_aux : Type} [Fintype W_aux]

private theorem measProb_insert_compInDomain {S : Type*} [Fintype S]
    {A B C D E : S → Prop}
    [DecidablePred fun s => A s ∧ B s ∧ C s ∧ E s]
    [DecidablePred fun s => A s ∧ B s ∧ C s ∧ D s ∧ E s]
    (hD : ∀ s, A s → B s → D s) (ψ : QState S) :
    measProb (fun s => A s ∧ B s ∧ C s ∧ E s) ψ =
      measProb (fun s => A s ∧ B s ∧ C s ∧ D s ∧ E s) ψ := by
  unfold measProb sqNorm
  refine Finset.sum_congr rfl fun s _ => ?_
  have hiff : (A s ∧ B s ∧ C s ∧ E s) ↔ (A s ∧ B s ∧ C s ∧ D s ∧ E s) :=
    ⟨fun ⟨hA, hB, hC, hE⟩ => ⟨hA, hB, hC, hD s hA hB, hE⟩,
     fun ⟨hA, hB, hC, _, hE⟩ => ⟨hA, hB, hC, hE⟩⟩
  by_cases h : A s ∧ B s ∧ C s ∧ E s
  · simp [proj, h, hiff.mp h]
  · have h' : ¬ (A s ∧ B s ∧ C s ∧ D s ∧ E s) := fun x => h (hiff.mpr x)
    simp [proj, h, h']

/-- **Concrete-bridge unconditional `64.0`-bit standard-QRO soundness for inner `v6`**
(`BatchLogDegLE 23`, `ε_rbr ≤ (3 / 4) / 2 ^ 133`, `Q + Nv ≤ 2 ^ 64`): zero abstract bridge,
zero `CompInDomain`, zero `hAcc`, arbitrary `sys.maxLogDegree`. -/
theorem stdQro64_verifyBatchTensorPinned_v6_concrete_uncond_checked
    (s₀ : Digest) (sys : System Goldilocks Digest) (B : BatchBounds)
    (hbl : sys.fri.logBlowup = 2) (hqn : 128 ≤ sys.fri.numQueries)
    (hqpow : sys.fri.queryPowBits = 20)
    (hadm : sys.admissible = true) (hmainOk : Admissible.mainWidthOk sys = true)
    (hpreH : ∀ ci, Nat.log2 (sys.circuits.getD ci default).preprocessedHeight ≤ 23)
    (hk : tensorNumChallenges (maxWidthBound sys 3) +
        tensorNumChallenges (9 * sys.circuits.size) ≤ 26)
    (hC : 4 * 2 ^ 133 * (7 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 133 * (7 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 3)
    (hβ : 4 * 2 ^ 133 * (2 * rowItemBound B.toBounds) ≤ 3 * Goldilocks.order ^ 3)
    (hγ : 4 * 2 ^ 133 * (2 * rowItemBound B.toBounds * lenBound sys B.toBounds) ≤
      3 * Goldilocks.order ^ 3)
    (hpin : 4 * 2 ^ 133 * (21 * B.toBounds.rows) ≤ 3 * Goldilocks.order ^ 3)
    (hNp : Admissible.boundsMax sys B < Goldilocks.order)
    (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hcommit : sys.fri.commitPowBits ≤ width) (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : 32 ≤ width)
    {advU : ℕ →
      QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux)) →
      QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
    (hAdvU : ∀ k, IsUnitary (advU k))
    {ψ0 : QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
    (hψ0 : IsUnitState ψ0)
    {Q Nv : ℕ} (hQ : Q + Nv ≤ 2 ^ 64)
    (hNv : B.toBounds.shards * shardQueriesPinnedSponge sys B.toBounds 32 ≤ Nv)
    (attempt : PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux) →
      PAttemptPruned Goldilocks GoldilocksExt3 Digest)
    [∀ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
      DecidablePred (fun a =>
      batchPinnedPrunedSpongeAccepts s₀ starkModel sys false
        (pinnedSpongeOracle sys B.toBounds H) (attempt a) = true ∧
      BatchCoveredPinned sys B.toBounds (attempt a) ∧
      BatchLogDegLE 23 (attempt a) ∧
      ¬ BatchHasWitness starkModel sys (attempt a))] :
    (1 / (Fintype.card (PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          batchPinnedPrunedSpongeAccepts s₀ starkModel sys false
            (pinnedSpongeOracle sys B.toBounds H) (attempt a) = true ∧
          BatchCoveredPinned sys B.toBounds (attempt a) ∧
          BatchLogDegLE 23 (attempt a) ∧
          ¬ BatchHasWitness starkModel sys (attempt a))
        (runWithOracle H advU (permOracleV pinnedOpY) ψ0 Q) ≤
      ((Q + Nv : ℝ) / 2 ^ 64) ^ 2 := by
  classical
  obtain ⟨hfixed, _, _⟩ := System.admissible_sound hadm
  have heq :
      (∑ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          batchPinnedPrunedSpongeAccepts s₀ starkModel sys false
            (pinnedSpongeOracle sys B.toBounds H) (attempt a) = true ∧
          BatchCoveredPinned sys B.toBounds (attempt a) ∧
          BatchLogDegLE 23 (attempt a) ∧
          ¬ BatchHasWitness starkModel sys (attempt a))
        (runWithOracle H advU (permOracleV pinnedOpY) ψ0 Q)) =
      (∑ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          batchPinnedPrunedSpongeAccepts s₀ starkModel sys false
            (pinnedSpongeOracle sys B.toBounds H) (attempt a) = true ∧
          BatchCoveredPinned sys B.toBounds (attempt a) ∧
          BatchLogDegLE 23 (attempt a) ∧
          CompInDomain (concreteEncQuery Goldilocks GoldilocksExt3 Digest Fp3Model
              (pinnedSpongeMaxSteps B.toBounds 32) (pinnedSpongeChunkMax sys B.toBounds 3 32)
              (pinnedSpongeRowMax sys 3 3))
            (batchComp s₀ starkModel sys B.toBounds false (attempt a))
            (pinnedSpongeOracle sys B.toBounds H) ∧
          ¬ BatchHasWitness starkModel sys (attempt a))
        (runWithOracle H advU (permOracleV pinnedOpY) ψ0 Q)) :=
    Finset.sum_congr rfl fun H _ => measProb_insert_compInDomain (fun a hacc hcov =>
      compInDomain_batchComp_of_accepts s₀ starkModel sys B.toBounds false
        (fun h => absurd h Bool.false_ne_true) hfixed (pinnedSpongeOracle sys B.toBounds H)
        (attempt a) hacc hcov) _
  rw [heq]
  exact stdQro64_verifyBatchTensorPinned_v6_uncond_checked
    (concreteSpongeBridge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width
      (pinnedSpongeMaxSteps B.toBounds 32) (pinnedSpongeChunkMax sys B.toBounds 3 32)
      (pinnedSpongeRowMax sys 3 3))
    (concreteEncQuery Goldilocks GoldilocksExt3 Digest Fp3Model
      (pinnedSpongeMaxSteps B.toBounds 32) (pinnedSpongeChunkMax sys B.toBounds 3 32)
      (pinnedSpongeRowMax sys 3 3))
    (concreteSpongeBridge_hEnc _ _ _ _ _ _ _ _ _ _)
    (concreteSpongeBridge_hObs _ _ _ _ _ _ _ _ _ _)
    (concreteSpongeBridge_hObsSome _ _ _ _ _ _ _ _ _ _)
    (concreteSpongeBridge_hExtract _ _ _ _ _ _ _ _ _ _)
    s₀ sys B hbl hqn hqpow hadm hmainOk hpreH hk hC hZ hβ hγ hpin hNp
    hfslots hslots hcommit hquery hwidth pinnedOpY pinnedY0 concreteOpY_y0
    hAdvU hψ0 hQ hNv attempt

/-- Strict sub-unit (`< 1`) concrete-bridge unconditional `64.0`-bit standard-QRO corollary for
inner `v6` (`BatchLogDegLE 23`, `Q + Nv ≤ 2 ^ 64`). -/
theorem stdQro64_verifyBatchTensorPinned_v6_concrete_uncond_checked_sub_one
    (s₀ : Digest) (sys : System Goldilocks Digest) (B : BatchBounds)
    (hbl : sys.fri.logBlowup = 2) (hqn : 128 ≤ sys.fri.numQueries)
    (hqpow : sys.fri.queryPowBits = 20)
    (hadm : sys.admissible = true) (hmainOk : Admissible.mainWidthOk sys = true)
    (hpreH : ∀ ci, Nat.log2 (sys.circuits.getD ci default).preprocessedHeight ≤ 23)
    (hk : tensorNumChallenges (maxWidthBound sys 3) +
        tensorNumChallenges (9 * sys.circuits.size) ≤ 26)
    (hC : 4 * 2 ^ 133 * (7 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 133 * (7 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 3)
    (hβ : 4 * 2 ^ 133 * (2 * rowItemBound B.toBounds) ≤ 3 * Goldilocks.order ^ 3)
    (hγ : 4 * 2 ^ 133 * (2 * rowItemBound B.toBounds * lenBound sys B.toBounds) ≤
      3 * Goldilocks.order ^ 3)
    (hpin : 4 * 2 ^ 133 * (21 * B.toBounds.rows) ≤ 3 * Goldilocks.order ^ 3)
    (hNp : Admissible.boundsMax sys B < Goldilocks.order)
    (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hcommit : sys.fri.commitPowBits ≤ width) (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : 32 ≤ width)
    {advU : ℕ →
      QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux)) →
      QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
    (hAdvU : ∀ k, IsUnitary (advU k))
    {ψ0 : QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
    (hψ0 : IsUnitState ψ0)
    {Q Nv : ℕ} (hQ : Q + Nv ≤ 2 ^ 64)
    (hNv : B.toBounds.shards * shardQueriesPinnedSponge sys B.toBounds 32 ≤ Nv)
    (attempt : PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux) →
      PAttemptPruned Goldilocks GoldilocksExt3 Digest)
    [∀ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
      DecidablePred (fun a =>
      batchPinnedPrunedSpongeAccepts s₀ starkModel sys false
        (pinnedSpongeOracle sys B.toBounds H) (attempt a) = true ∧
      BatchCoveredPinned sys B.toBounds (attempt a) ∧
      BatchLogDegLE 23 (attempt a) ∧
      ¬ BatchHasWitness starkModel sys (attempt a))] :
    (1 / (Fintype.card (PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          batchPinnedPrunedSpongeAccepts s₀ starkModel sys false
            (pinnedSpongeOracle sys B.toBounds H) (attempt a) = true ∧
          BatchCoveredPinned sys B.toBounds (attempt a) ∧
          BatchLogDegLE 23 (attempt a) ∧
          ¬ BatchHasWitness starkModel sys (attempt a))
        (runWithOracle H advU (permOracleV pinnedOpY) ψ0 Q) < 1 := by
  classical
  obtain ⟨hfixed, hheightOk, hplainArr⟩ := System.admissible_sound hadm
  have hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain :=
    fun c hc => hplainArr c (Array.mem_toList_iff.mp hc)
  have hmainW : ∀ c ∈ sys.circuits.toList, 0 < c.mainWidth :=
    Admissible.mainWidthOk_sound hmainOk
  obtain ⟨hc, hl, hs, hcl, hm, hlen⟩ := Admissible.le_boundsMax sys B
  have hN : BoundsLE sys B.toBounds (Admissible.boundsMax sys B) := ⟨hc, hl, hs, hcl, hm, hlen⟩
  have heq :
      (∑ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          batchPinnedPrunedSpongeAccepts s₀ starkModel sys false
            (pinnedSpongeOracle sys B.toBounds H) (attempt a) = true ∧
          BatchCoveredPinned sys B.toBounds (attempt a) ∧
          BatchLogDegLE 23 (attempt a) ∧
          ¬ BatchHasWitness starkModel sys (attempt a))
        (runWithOracle H advU (permOracleV pinnedOpY) ψ0 Q)) =
      (∑ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          batchPinnedPrunedSpongeAccepts s₀ starkModel sys false
            (pinnedSpongeOracle sys B.toBounds H) (attempt a) = true ∧
          BatchCoveredPinned sys B.toBounds (attempt a) ∧
          BatchLogDegLE 23 (attempt a) ∧
          CompInDomain (concreteEncQuery Goldilocks GoldilocksExt3 Digest Fp3Model
              (pinnedSpongeMaxSteps B.toBounds 32) (pinnedSpongeChunkMax sys B.toBounds 3 32)
              (pinnedSpongeRowMax sys 3 3))
            (batchComp s₀ starkModel sys B.toBounds false (attempt a))
            (pinnedSpongeOracle sys B.toBounds H) ∧
          ¬ BatchHasWitness starkModel sys (attempt a))
        (runWithOracle H advU (permOracleV pinnedOpY) ψ0 Q)) :=
    Finset.sum_congr rfl fun H _ => measProb_insert_compInDomain (fun a hacc hcov =>
      compInDomain_batchComp_of_accepts s₀ starkModel sys B.toBounds false
        (fun h => absurd h Bool.false_ne_true) hfixed (pinnedSpongeOracle sys B.toBounds H)
        (attempt a) hacc hcov) _
  rw [heq]
  exact stdQro64_verifyBatchTensorPinned_v6_uncond_sub_one
    (concreteSpongeBridge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width
      (pinnedSpongeMaxSteps B.toBounds 32) (pinnedSpongeChunkMax sys B.toBounds 3 32)
      (pinnedSpongeRowMax sys 3 3))
    (concreteEncQuery Goldilocks GoldilocksExt3 Digest Fp3Model
      (pinnedSpongeMaxSteps B.toBounds 32) (pinnedSpongeChunkMax sys B.toBounds 3 32)
      (pinnedSpongeRowMax sys 3 3))
    (concreteSpongeBridge_hEnc _ _ _ _ _ _ _ _ _ _)
    (concreteSpongeBridge_hObs _ _ _ _ _ _ _ _ _ _)
    (concreteSpongeBridge_hObsSome _ _ _ _ _ _ _ _ _ _)
    (concreteSpongeBridge_hExtract _ _ _ _ _ _ _ _ _ _)
    s₀ sys B.toBounds hbl hqn hqpow hpreH hk hplain hmainW hfixed hheightOk hN hNp
    hC hZ hβ hγ hpin hfslots hslots hcommit hquery hwidth pinnedOpY pinnedY0 concreteOpY_y0
    hAdvU hψ0 hQ hNv attempt

/-- **Concrete-bridge unconditional `64.0`-bit standard-QRO soundness for EP1 `compact400KBBalanced`**
(`BatchLogDegLE 23`, `ε_rbr ≤ (3 / 4) / 2 ^ 133`, `Q + Nv ≤ 2 ^ 64`). -/
theorem stdQro64_verifyBatchTensorMultiArityPinned_ep1_concrete_uncond_checked
    (s₀ : Digest) (sys : System Goldilocks Digest) (B : BatchBounds)
    (hfri : sys.fri = FriParams.compact400KBBalanced)
    (hadm : sys.admissible = true) (hmainOk : Admissible.mainWidthOk sys = true)
    (hpreH : ∀ ci, Nat.log2 (sys.circuits.getD ci default).preprocessedHeight ≤ 23)
    (hC : 4 * 2 ^ 133 * (13 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 133 * (13 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 3)
    (hβ : 4 * 2 ^ 133 * (2 * rowItemBound B.toBounds) ≤ 3 * Goldilocks.order ^ 3)
    (hγ : 4 * 2 ^ 133 * (2 * rowItemBound B.toBounds * lenBound sys B.toBounds) ≤
      3 * Goldilocks.order ^ 3)
    (hpin : 4 * 2 ^ 133 * (78 * B.toBounds.rows) ≤ 3 * Goldilocks.order ^ 3)
    (hNp : Admissible.boundsMax sys B < Goldilocks.order)
    (hfslots : 32 ≤ fslots) (hslots : 59 ≤ slots) (hwidth : 32 ≤ width)
    {advU : ℕ →
      QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux)) →
      QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
    (hAdvU : ∀ k, IsUnitary (advU k))
    {ψ0 : QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
    (hψ0 : IsUnitState ψ0)
    {Q Nv : ℕ} (hQ : Q + Nv ≤ 2 ^ 64)
    (hNv : B.toBounds.shards * shardQueriesPinnedSponge sys B.toBounds 32 ≤ Nv)
    (attempt : PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux) →
      PAttemptPruned Goldilocks GoldilocksExt3 Digest)
    [∀ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
      DecidablePred (fun a =>
      batchPinnedPrunedSpongeAccepts s₀ starkModel sys true
        (pinnedSpongeOracle sys B.toBounds H) (attempt a) = true ∧
      BatchCoveredPinned sys B.toBounds (attempt a) ∧
      BatchLogDegLE 23 (attempt a) ∧
      ¬ BatchHasWitness starkModel sys (attempt a))] :
    (1 / (Fintype.card (PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          batchPinnedPrunedSpongeAccepts s₀ starkModel sys true
            (pinnedSpongeOracle sys B.toBounds H) (attempt a) = true ∧
          BatchCoveredPinned sys B.toBounds (attempt a) ∧
          BatchLogDegLE 23 (attempt a) ∧
          ¬ BatchHasWitness starkModel sys (attempt a))
        (runWithOracle H advU (permOracleV pinnedOpY) ψ0 Q) ≤
      ((Q + Nv : ℝ) / 2 ^ 64) ^ 2 := by
  classical
  obtain ⟨hfixed, _, _⟩ := System.admissible_sound hadm
  have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
  have heq :
      (∑ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          batchPinnedPrunedSpongeAccepts s₀ starkModel sys true
            (pinnedSpongeOracle sys B.toBounds H) (attempt a) = true ∧
          BatchCoveredPinned sys B.toBounds (attempt a) ∧
          BatchLogDegLE 23 (attempt a) ∧
          ¬ BatchHasWitness starkModel sys (attempt a))
        (runWithOracle H advU (permOracleV pinnedOpY) ψ0 Q)) =
      (∑ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          batchPinnedPrunedSpongeAccepts s₀ starkModel sys true
            (pinnedSpongeOracle sys B.toBounds H) (attempt a) = true ∧
          BatchCoveredPinned sys B.toBounds (attempt a) ∧
          BatchLogDegLE 23 (attempt a) ∧
          CompInDomain (concreteEncQuery Goldilocks GoldilocksExt3 Digest Fp3Model
              (pinnedSpongeMaxSteps B.toBounds 32) (pinnedSpongeChunkMax sys B.toBounds 3 32)
              (pinnedSpongeRowMax sys 3 3))
            (batchComp s₀ starkModel sys B.toBounds true (attempt a))
            (pinnedSpongeOracle sys B.toBounds H) ∧
          ¬ BatchHasWitness starkModel sys (attempt a))
        (runWithOracle H advU (permOracleV pinnedOpY) ψ0 Q)) :=
    Finset.sum_congr rfl fun H _ => measProb_insert_compInDomain (fun a hacc hcov =>
      compInDomain_batchComp_of_accepts s₀ starkModel sys B.toBounds true (fun _ => hcap)
        hfixed (pinnedSpongeOracle sys B.toBounds H) (attempt a) hacc hcov) _
  rw [heq]
  exact stdQro64_verifyBatchTensorMultiArityPinned_ep1_uncond_checked
    (concreteSpongeBridge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width
      (pinnedSpongeMaxSteps B.toBounds 32) (pinnedSpongeChunkMax sys B.toBounds 3 32)
      (pinnedSpongeRowMax sys 3 3))
    (concreteEncQuery Goldilocks GoldilocksExt3 Digest Fp3Model
      (pinnedSpongeMaxSteps B.toBounds 32) (pinnedSpongeChunkMax sys B.toBounds 3 32)
      (pinnedSpongeRowMax sys 3 3))
    (concreteSpongeBridge_hEnc _ _ _ _ _ _ _ _ _ _)
    (concreteSpongeBridge_hObs _ _ _ _ _ _ _ _ _ _)
    (concreteSpongeBridge_hObsSome _ _ _ _ _ _ _ _ _ _)
    (concreteSpongeBridge_hExtract _ _ _ _ _ _ _ _ _ _)
    s₀ sys B hfri hadm hmainOk hpreH hC hZ hβ hγ hpin hNp
    hfslots hslots hwidth pinnedOpY pinnedY0 concreteOpY_y0
    hAdvU hψ0 hQ hNv attempt

/-- Strict sub-unit (`< 1`) concrete-bridge unconditional `64.0`-bit standard-QRO corollary for
EP1 `compact400KBBalanced` (`BatchLogDegLE 23`, `Q + Nv ≤ 2 ^ 64`). -/
theorem stdQro64_verifyBatchTensorMultiArityPinned_ep1_concrete_uncond_checked_sub_one
    (s₀ : Digest) (sys : System Goldilocks Digest) (B : BatchBounds)
    (hfri : sys.fri = FriParams.compact400KBBalanced)
    (hadm : sys.admissible = true) (hmainOk : Admissible.mainWidthOk sys = true)
    (hpreH : ∀ ci, Nat.log2 (sys.circuits.getD ci default).preprocessedHeight ≤ 23)
    (hC : 4 * 2 ^ 133 * (13 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 133 * (13 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 3)
    (hβ : 4 * 2 ^ 133 * (2 * rowItemBound B.toBounds) ≤ 3 * Goldilocks.order ^ 3)
    (hγ : 4 * 2 ^ 133 * (2 * rowItemBound B.toBounds * lenBound sys B.toBounds) ≤
      3 * Goldilocks.order ^ 3)
    (hpin : 4 * 2 ^ 133 * (78 * B.toBounds.rows) ≤ 3 * Goldilocks.order ^ 3)
    (hNp : Admissible.boundsMax sys B < Goldilocks.order)
    (hfslots : 32 ≤ fslots) (hslots : 59 ≤ slots) (hwidth : 32 ≤ width)
    {advU : ℕ →
      QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux)) →
      QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
    (hAdvU : ∀ k, IsUnitary (advU k))
    {ψ0 : QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
    (hψ0 : IsUnitState ψ0)
    {Q Nv : ℕ} (hQ : Q + Nv ≤ 2 ^ 64)
    (hNv : B.toBounds.shards * shardQueriesPinnedSponge sys B.toBounds 32 ≤ Nv)
    (attempt : PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux) →
      PAttemptPruned Goldilocks GoldilocksExt3 Digest)
    [∀ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
      DecidablePred (fun a =>
      batchPinnedPrunedSpongeAccepts s₀ starkModel sys true
        (pinnedSpongeOracle sys B.toBounds H) (attempt a) = true ∧
      BatchCoveredPinned sys B.toBounds (attempt a) ∧
      BatchLogDegLE 23 (attempt a) ∧
      ¬ BatchHasWitness starkModel sys (attempt a))] :
    (1 / (Fintype.card (PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          batchPinnedPrunedSpongeAccepts s₀ starkModel sys true
            (pinnedSpongeOracle sys B.toBounds H) (attempt a) = true ∧
          BatchCoveredPinned sys B.toBounds (attempt a) ∧
          BatchLogDegLE 23 (attempt a) ∧
          ¬ BatchHasWitness starkModel sys (attempt a))
        (runWithOracle H advU (permOracleV pinnedOpY) ψ0 Q) < 1 := by
  classical
  obtain ⟨hfixed, hheightOk, hplainArr⟩ := System.admissible_sound hadm
  have hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain :=
    fun c hc => hplainArr c (Array.mem_toList_iff.mp hc)
  have hmainW : ∀ c ∈ sys.circuits.toList, 0 < c.mainWidth :=
    Admissible.mainWidthOk_sound hmainOk
  obtain ⟨hc, hl, hs, hcl, hm, hlen⟩ := Admissible.le_boundsMax sys B
  have hN : BoundsLE sys B.toBounds (Admissible.boundsMax sys B) := ⟨hc, hl, hs, hcl, hm, hlen⟩
  have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
  have heq :
      (∑ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          batchPinnedPrunedSpongeAccepts s₀ starkModel sys true
            (pinnedSpongeOracle sys B.toBounds H) (attempt a) = true ∧
          BatchCoveredPinned sys B.toBounds (attempt a) ∧
          BatchLogDegLE 23 (attempt a) ∧
          ¬ BatchHasWitness starkModel sys (attempt a))
        (runWithOracle H advU (permOracleV pinnedOpY) ψ0 Q)) =
      (∑ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          batchPinnedPrunedSpongeAccepts s₀ starkModel sys true
            (pinnedSpongeOracle sys B.toBounds H) (attempt a) = true ∧
          BatchCoveredPinned sys B.toBounds (attempt a) ∧
          BatchLogDegLE 23 (attempt a) ∧
          CompInDomain (concreteEncQuery Goldilocks GoldilocksExt3 Digest Fp3Model
              (pinnedSpongeMaxSteps B.toBounds 32) (pinnedSpongeChunkMax sys B.toBounds 3 32)
              (pinnedSpongeRowMax sys 3 3))
            (batchComp s₀ starkModel sys B.toBounds true (attempt a))
            (pinnedSpongeOracle sys B.toBounds H) ∧
          ¬ BatchHasWitness starkModel sys (attempt a))
        (runWithOracle H advU (permOracleV pinnedOpY) ψ0 Q)) :=
    Finset.sum_congr rfl fun H _ => measProb_insert_compInDomain (fun a hacc hcov =>
      compInDomain_batchComp_of_accepts s₀ starkModel sys B.toBounds true (fun _ => hcap)
        hfixed (pinnedSpongeOracle sys B.toBounds H) (attempt a) hacc hcov) _
  rw [heq]
  exact stdQro64_verifyBatchTensorMultiArityPinned_ep1_uncond_sub_one
    (concreteSpongeBridge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width
      (pinnedSpongeMaxSteps B.toBounds 32) (pinnedSpongeChunkMax sys B.toBounds 3 32)
      (pinnedSpongeRowMax sys 3 3))
    (concreteEncQuery Goldilocks GoldilocksExt3 Digest Fp3Model
      (pinnedSpongeMaxSteps B.toBounds 32) (pinnedSpongeChunkMax sys B.toBounds 3 32)
      (pinnedSpongeRowMax sys 3 3))
    (concreteSpongeBridge_hEnc _ _ _ _ _ _ _ _ _ _)
    (concreteSpongeBridge_hObs _ _ _ _ _ _ _ _ _ _)
    (concreteSpongeBridge_hObsSome _ _ _ _ _ _ _ _ _ _)
    (concreteSpongeBridge_hExtract _ _ _ _ _ _ _ _ _ _)
    s₀ sys B.toBounds hfri hpreH hplain hmainW hfixed hheightOk hN hNp
    hC hZ hβ hγ hpin hfslots hslots hwidth pinnedOpY pinnedY0 concreteOpY_y0
    hAdvU hψ0 hQ hNv attempt

/-- **Concrete-bridge unconditional `64.0`-bit standard-QRO soundness for EP1 `compact400KBFast`**
(`BatchLogDegLE 23`, `ε_rbr ≤ (3 / 4) / 2 ^ 133`, `Q + Nv ≤ 2 ^ 64`). -/
theorem stdQro64_verifyBatchTensorMultiArityPinned_ep1Fast_concrete_uncond_checked
    (s₀ : Digest) (sys : System Goldilocks Digest) (B : BatchBounds)
    (hfri : sys.fri = FriParams.compact400KBFast)
    (hadm : sys.admissible = true) (hmainOk : Admissible.mainWidthOk sys = true)
    (hpreH : ∀ ci, Nat.log2 (sys.circuits.getD ci default).preprocessedHeight ≤ 23)
    (hC : 4 * 2 ^ 133 * (9 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 133 * (9 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 3)
    (hβ : 4 * 2 ^ 133 * (2 * rowItemBound B.toBounds) ≤ 3 * Goldilocks.order ^ 3)
    (hγ : 4 * 2 ^ 133 * (2 * rowItemBound B.toBounds * lenBound sys B.toBounds) ≤
      3 * Goldilocks.order ^ 3)
    (hpin : 4 * 2 ^ 133 * (36 * B.toBounds.rows) ≤ 3 * Goldilocks.order ^ 3)
    (hNp : Admissible.boundsMax sys B < Goldilocks.order)
    (hfslots : 32 ≤ fslots) (hslots : 63 ≤ slots) (hwidth : 32 ≤ width)
    {advU : ℕ →
      QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux)) →
      QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
    (hAdvU : ∀ k, IsUnitary (advU k))
    {ψ0 : QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
    (hψ0 : IsUnitState ψ0)
    {Q Nv : ℕ} (hQ : Q + Nv ≤ 2 ^ 64)
    (hNv : B.toBounds.shards * shardQueriesPinnedSponge sys B.toBounds 32 ≤ Nv)
    (attempt : PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux) →
      PAttemptPruned Goldilocks GoldilocksExt3 Digest)
    [∀ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
      DecidablePred (fun a =>
      batchPinnedPrunedSpongeAccepts s₀ starkModel sys true
        (pinnedSpongeOracle sys B.toBounds H) (attempt a) = true ∧
      BatchCoveredPinned sys B.toBounds (attempt a) ∧
      BatchLogDegLE 23 (attempt a) ∧
      ¬ BatchHasWitness starkModel sys (attempt a))] :
    (1 / (Fintype.card (PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          batchPinnedPrunedSpongeAccepts s₀ starkModel sys true
            (pinnedSpongeOracle sys B.toBounds H) (attempt a) = true ∧
          BatchCoveredPinned sys B.toBounds (attempt a) ∧
          BatchLogDegLE 23 (attempt a) ∧
          ¬ BatchHasWitness starkModel sys (attempt a))
        (runWithOracle H advU (permOracleV pinnedOpY) ψ0 Q) ≤
      ((Q + Nv : ℝ) / 2 ^ 64) ^ 2 := by
  classical
  obtain ⟨hfixed, _, _⟩ := System.admissible_sound hadm
  have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
  have heq :
      (∑ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          batchPinnedPrunedSpongeAccepts s₀ starkModel sys true
            (pinnedSpongeOracle sys B.toBounds H) (attempt a) = true ∧
          BatchCoveredPinned sys B.toBounds (attempt a) ∧
          BatchLogDegLE 23 (attempt a) ∧
          ¬ BatchHasWitness starkModel sys (attempt a))
        (runWithOracle H advU (permOracleV pinnedOpY) ψ0 Q)) =
      (∑ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          batchPinnedPrunedSpongeAccepts s₀ starkModel sys true
            (pinnedSpongeOracle sys B.toBounds H) (attempt a) = true ∧
          BatchCoveredPinned sys B.toBounds (attempt a) ∧
          BatchLogDegLE 23 (attempt a) ∧
          CompInDomain (concreteEncQuery Goldilocks GoldilocksExt3 Digest Fp3Model
              (pinnedSpongeMaxSteps B.toBounds 32) (pinnedSpongeChunkMax sys B.toBounds 3 32)
              (pinnedSpongeRowMax sys 3 3))
            (batchComp s₀ starkModel sys B.toBounds true (attempt a))
            (pinnedSpongeOracle sys B.toBounds H) ∧
          ¬ BatchHasWitness starkModel sys (attempt a))
        (runWithOracle H advU (permOracleV pinnedOpY) ψ0 Q)) :=
    Finset.sum_congr rfl fun H _ => measProb_insert_compInDomain (fun a hacc hcov =>
      compInDomain_batchComp_of_accepts s₀ starkModel sys B.toBounds true (fun _ => hcap)
        hfixed (pinnedSpongeOracle sys B.toBounds H) (attempt a) hacc hcov) _
  rw [heq]
  exact stdQro64_verifyBatchTensorMultiArityPinned_ep1Fast_uncond_checked
    (concreteSpongeBridge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width
      (pinnedSpongeMaxSteps B.toBounds 32) (pinnedSpongeChunkMax sys B.toBounds 3 32)
      (pinnedSpongeRowMax sys 3 3))
    (concreteEncQuery Goldilocks GoldilocksExt3 Digest Fp3Model
      (pinnedSpongeMaxSteps B.toBounds 32) (pinnedSpongeChunkMax sys B.toBounds 3 32)
      (pinnedSpongeRowMax sys 3 3))
    (concreteSpongeBridge_hEnc _ _ _ _ _ _ _ _ _ _)
    (concreteSpongeBridge_hObs _ _ _ _ _ _ _ _ _ _)
    (concreteSpongeBridge_hObsSome _ _ _ _ _ _ _ _ _ _)
    (concreteSpongeBridge_hExtract _ _ _ _ _ _ _ _ _ _)
    s₀ sys B hfri hadm hmainOk hpreH hC hZ hβ hγ hpin hNp
    hfslots hslots hwidth pinnedOpY pinnedY0 concreteOpY_y0
    hAdvU hψ0 hQ hNv attempt

/-- **Concrete-bridge unconditional `64.0`-bit standard-QRO soundness for EP1 `ultraCompact400KBZk`**
(`BatchLogDegLE 21`, `ε_rbr ≤ (3 / 4) / 2 ^ 133`, `Q + Nv ≤ 2 ^ 64`). -/
theorem stdQro64_verifyBatchTensorMultiArityPinned_ep1Compact_concrete_uncond_checked
    (s₀ : Digest) (sys : System Goldilocks Digest) (B : BatchBounds)
    (hfri : sys.fri = FriParams.ultraCompact400KBZk)
    (hadm : sys.admissible = true) (hmainOk : Admissible.mainWidthOk sys = true)
    (hpreH : ∀ ci, Nat.log2 (sys.circuits.getD ci default).preprocessedHeight ≤ 21)
    (hk : tensorNumChallenges (maxWidthBound sys 3) +
        tensorNumChallenges (9 * sys.circuits.size) ≤ 19)
    (hC : 4 * 2 ^ 133 * (18 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 133 * (18 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 3)
    (hβ : 4 * 2 ^ 133 * (2 * rowItemBound B.toBounds) ≤ 3 * Goldilocks.order ^ 3)
    (hγ : 4 * 2 ^ 133 * (2 * rowItemBound B.toBounds * lenBound sys B.toBounds) ≤
      3 * Goldilocks.order ^ 3)
    (hpin : 4 * 2 ^ 133 * (153 * B.toBounds.rows) ≤ 3 * Goldilocks.order ^ 3)
    (hNp : Admissible.boundsMax sys B < Goldilocks.order)
    (hfslots : 32 ≤ fslots) (hslots : 56 ≤ slots) (hwidth : 32 ≤ width)
    {advU : ℕ →
      QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux)) →
      QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
    (hAdvU : ∀ k, IsUnitary (advU k))
    {ψ0 : QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
    (hψ0 : IsUnitState ψ0)
    {Q Nv : ℕ} (hQ : Q + Nv ≤ 2 ^ 64)
    (hNv : B.toBounds.shards * shardQueriesPinnedSponge sys B.toBounds 32 ≤ Nv)
    (attempt : PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux) →
      PAttemptPruned Goldilocks GoldilocksExt3 Digest)
    [∀ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
      DecidablePred (fun a =>
      batchPinnedPrunedSpongeAccepts s₀ starkModel sys true
        (pinnedSpongeOracle sys B.toBounds H) (attempt a) = true ∧
      BatchCoveredPinned sys B.toBounds (attempt a) ∧
      BatchLogDegLE 21 (attempt a) ∧
      ¬ BatchHasWitness starkModel sys (attempt a))] :
    (1 / (Fintype.card (PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          batchPinnedPrunedSpongeAccepts s₀ starkModel sys true
            (pinnedSpongeOracle sys B.toBounds H) (attempt a) = true ∧
          BatchCoveredPinned sys B.toBounds (attempt a) ∧
          BatchLogDegLE 21 (attempt a) ∧
          ¬ BatchHasWitness starkModel sys (attempt a))
        (runWithOracle H advU (permOracleV pinnedOpY) ψ0 Q) ≤
      ((Q + Nv : ℝ) / 2 ^ 64) ^ 2 := by
  classical
  obtain ⟨hfixed, _, _⟩ := System.admissible_sound hadm
  have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
  have heq :
      (∑ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          batchPinnedPrunedSpongeAccepts s₀ starkModel sys true
            (pinnedSpongeOracle sys B.toBounds H) (attempt a) = true ∧
          BatchCoveredPinned sys B.toBounds (attempt a) ∧
          BatchLogDegLE 21 (attempt a) ∧
          ¬ BatchHasWitness starkModel sys (attempt a))
        (runWithOracle H advU (permOracleV pinnedOpY) ψ0 Q)) =
      (∑ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          batchPinnedPrunedSpongeAccepts s₀ starkModel sys true
            (pinnedSpongeOracle sys B.toBounds H) (attempt a) = true ∧
          BatchCoveredPinned sys B.toBounds (attempt a) ∧
          BatchLogDegLE 21 (attempt a) ∧
          CompInDomain (concreteEncQuery Goldilocks GoldilocksExt3 Digest Fp3Model
              (pinnedSpongeMaxSteps B.toBounds 32) (pinnedSpongeChunkMax sys B.toBounds 3 32)
              (pinnedSpongeRowMax sys 3 3))
            (batchComp s₀ starkModel sys B.toBounds true (attempt a))
            (pinnedSpongeOracle sys B.toBounds H) ∧
          ¬ BatchHasWitness starkModel sys (attempt a))
        (runWithOracle H advU (permOracleV pinnedOpY) ψ0 Q)) :=
    Finset.sum_congr rfl fun H _ => measProb_insert_compInDomain (fun a hacc hcov =>
      compInDomain_batchComp_of_accepts s₀ starkModel sys B.toBounds true (fun _ => hcap)
        hfixed (pinnedSpongeOracle sys B.toBounds H) (attempt a) hacc hcov) _
  rw [heq]
  exact stdQro64_verifyBatchTensorMultiArityPinned_ep1Compact_uncond_checked
    (concreteSpongeBridge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width
      (pinnedSpongeMaxSteps B.toBounds 32) (pinnedSpongeChunkMax sys B.toBounds 3 32)
      (pinnedSpongeRowMax sys 3 3))
    (concreteEncQuery Goldilocks GoldilocksExt3 Digest Fp3Model
      (pinnedSpongeMaxSteps B.toBounds 32) (pinnedSpongeChunkMax sys B.toBounds 3 32)
      (pinnedSpongeRowMax sys 3 3))
    (concreteSpongeBridge_hEnc _ _ _ _ _ _ _ _ _ _)
    (concreteSpongeBridge_hObs _ _ _ _ _ _ _ _ _ _)
    (concreteSpongeBridge_hObsSome _ _ _ _ _ _ _ _ _ _)
    (concreteSpongeBridge_hExtract _ _ _ _ _ _ _ _ _ _)
    s₀ sys B hfri hadm hmainOk hpreH hk hC hZ hβ hγ hpin hNp
    hfslots hslots hwidth pinnedOpY pinnedY0 concreteOpY_y0
    hAdvU hψ0 hQ hNv attempt

end ConcreteQrom64

end Cryptix.CertiFRI.P3.GoldilocksExt3

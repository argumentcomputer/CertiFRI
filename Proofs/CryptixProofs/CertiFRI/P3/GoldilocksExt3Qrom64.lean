import CryptixProofs.CertiFRI.P3.GoldilocksExt3JohnsonPinned133
import CryptixProofs.CertiFRI.P3.GoldilocksExt3JohnsonPinnedMulti133
import CryptixProofs.CertiFRI.P3.GoldilocksExt3JohnsonPinnedMultiFast133
import CryptixProofs.CertiFRI.P3.GoldilocksExt3JohnsonPinnedMultiCompact133
import CryptixProofs.CertiFRI.Qrom.StarkPinnedQrom
import CryptixProofs.CertiFRI.Qrom.StdEquiv

/-!
# End-to-End 64-Bit QROM Soundness for Shipped `v6` (`Goldilocks^3` + 32-Byte `Digest`)

Packages the full Ix Release `0.5` post-quantum soundness stack with zero custom axioms,
zero `sorry`, and zero abstract forgery predicates:

1. **Inner `v6` binary-arity pinned STARK** (`logBlowup = 2`, `numQueries ≥ 128`,
   `queryPowBits = 20`, `maxLogDegree ≤ 23`, `kCol + kOpen ≤ 26`, `θ = 553 / 1024`, `L = 7`):
   * `qrom64_verifyBatchTensorPinned_v6` (and `_sub_one`, `_decay`, `_checked`):
     concrete `ForgePinned` bound `≤ ((Q + Nv) / 2 ^ 64) ^ 2` (and `< 1`) after `Q + Nv ≤ 2 ^ 64`
     compressed-oracle queries over 32-byte `Cryptix.CertiFRI.P3.Digest` (`|Digest| = 2 ^ 256`).
   * `stdQro64_verifyBatchTensorPinned_v6`: standard-QRO corollary via Zhandry's Lemma 5
     (`StdEquiv.stdQro_verifier_eq_compressedOracle`), bounding the uniform average acceptance
     probability over all classical random oracles `H : X → Y`.

2. **Endpoint 1 `compact400KBBalanced` multi-arity pinned STARK** (`logBlowup = 4`,
   `numQueries = 58`, `queryPowBits = 28`, `maxLogArity = 3`, `logFinalPolyLen = 8`,
   `maxLogDegree ≤ 23`, `kCol + kOpen ≤ 14`, `θ = 289 / 1024`, `L = 13`):
   * `qrom64_verifyBatchTensorMultiArityPinned_ep1` (and `_sub_one`, `_decay`, `_checked`).
   * `stdQro64_verifyBatchTensorMultiArityPinned_ep1`: standard-QRO corollary via Zhandry's Lemma 5.

All theorems depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

namespace Cryptix.CertiFRI.P3.GoldilocksExt3

open Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Qrom

private theorem measProb_le_of_support {S : Type*} [Fintype S]
    {P Q : S → Prop} [DecidablePred P] [DecidablePred Q]
    {ψ : QState S} (h : ∀ s, ψ s ≠ 0 → P s → Q s) :
    measProb P ψ ≤ measProb Q ψ := by
  unfold measProb sqNorm
  refine Finset.sum_le_sum fun s _ => ?_
  by_cases hψ : ψ s = 0
  · simp [proj, hψ]
  · by_cases hP : P s
    · have hQ : Q s := h s hψ hP
      simp [proj, hP, hQ]
    · simp only [proj, hP, ↓reduceIte, norm_zero, zero_pow two_ne_zero]
      exact sq_nonneg _

/-! ## 1. Inner `v6` Binary-Arity Pinned 64-Bit QROM (`θ = 553 / 1024`, `L = 7`) -/

section V6BinaryQrom64

variable {fslots slots width : ℕ}
  {W X Y : Type} [Fintype W] [Fintype X] [DecidableEq X] [Fintype Y] [Nonempty Y]

/-- **End-to-end 64-bit QROM soundness for inner `v6` binary-arity `verifyBatchTensorPinned`**
over `GoldilocksExt3` and 32-byte `Cryptix.CertiFRI.P3.Digest` (`θ = 553 / 1024`, `L = 7`, `C(7, 2) = 21`,
`ε_rbr ≤ (3 / 4) / 2 ^ 133`, `C₁ = 32`, `C₂ = 96`):
for all `Q + Nv ≤ 2 ^ 64`,
`measProb (ForgePinned ...) (runAlg alg (Q + Nv)) ≤ ((Q + Nv) / 2 ^ 64) ^ 2`. -/
theorem qrom64_verifyBatchTensorPinned_v6
    (bridge : SpongeDbBridge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width X Y)
    (hObs : ∀ (x : X) (z : Digest),
      FractionLE (fun y : Y => bridge.obs x y = some z) (1 / (Fintype.card Digest : ℝ)))
    (hExtract : ∀ (p : UTensorAns Fp3Model fslots slots width → Prop) (e : ℝ),
      FractionLE p e → FractionLE (fun y : Y => p (bridge.extractChal y)) e)
    (s₀ : Digest) (sys : System Goldilocks Digest) (B : Bounds)
    (hbl : sys.fri.logBlowup = 2) (hqn : 128 ≤ sys.fri.numQueries)
    (hqpow : sys.fri.queryPowBits = 20) (hdeg : sys.maxLogDegree ≤ 23)
    (hk : ∀ v : ShardView Goldilocks GoldilocksExt3 Digest Fp3Model, SupportedP starkModel sys v →
      tensorNumChallenges (maxWidth (v.pshape starkModel sys)) +
        tensorNumChallenges (maxOpeningsPerHeight 2 (v.pshape starkModel sys)) ≤ 26)
    (hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain)
    (hmainW : ∀ c ∈ sys.circuits.toList, 0 < c.mainWidth)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    {N : ℕ} (hN : BoundsLE sys B N) (hNp : N < Goldilocks.order)
    (hC : 4 * 2 ^ 133 * (7 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 133 * (7 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 3)
    (hβ : 4 * 2 ^ 133 * (2 * rowItemBound B) ≤ 3 * Goldilocks.order ^ 3)
    (hγ : 4 * 2 ^ 133 * (2 * rowItemBound B * lenBound sys B) ≤ 3 * Goldilocks.order ^ 3)
    (hpin : 4 * 2 ^ 133 * (21 * B.rows) ≤ 3 * Goldilocks.order ^ 3)
    (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hcommit : sys.fri.commitPowBits ≤ width) (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : 32 ≤ width)
    {V : X → Y → QState W → QState W} (hV : ∀ x u, IsUnitary (V x u))
    (alg : QQueryAlgorithm (X × W) X Y)
    (hO : ∀ k, alg.oracleU k = compressedOracle V)
    {Q Nv : ℕ} (hQ : Q + Nv ≤ 2 ^ 64)
    (attempt : X × W → PAttemptPruned Goldilocks GoldilocksExt3 Digest)
    [DecidablePred (ForgePinned bridge s₀ starkModel sys (553 / 1024) B false attempt)] :
    measProb (ForgePinned bridge s₀ starkModel sys (553 / 1024) B false attempt)
        (runAlg alg (Q + Nv)) ≤
      ((Q + Nv : ℝ) / 2 ^ 64) ^ 2 :=
  qrom64_verifyBatchTensorPinned_digest32 bridge hObs hExtract s₀ starkModel sys (553 / 1024) B
    hplain Fp3Model.two_ne_zero hmainW hfixed hheightOk hN (Fp3Model.natCast_inj_le hNp)
    (by norm_num) (by norm_num) (by rw [hbl]; norm_num) (L := 7) (by rw [hbl]; norm_num)
    (by positivity) hfslots hslots hcommit hquery hwidth
    (fun v hs => rbrSound_pcsTensorP_v6_553_133 sys hbl hqn hqpow hdeg hk v hs)
    (roundErrP_le_133 sys B 7 hC hZ hβ hγ (by rw [show Nat.choose 7 2 = 21 by decide]; exact hpin))
    (by positivity) le_rfl hV alg hO hQ attempt

/-- Strict sub-unit 64-bit QROM corollary for inner `v6`: `< 1` for all `Q + Nv ≤ 2 ^ 64`. -/
theorem qrom64_verifyBatchTensorPinned_v6_sub_one
    (bridge : SpongeDbBridge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width X Y)
    (hObs : ∀ (x : X) (z : Digest),
      FractionLE (fun y : Y => bridge.obs x y = some z) (1 / (Fintype.card Digest : ℝ)))
    (hExtract : ∀ (p : UTensorAns Fp3Model fslots slots width → Prop) (e : ℝ),
      FractionLE p e → FractionLE (fun y : Y => p (bridge.extractChal y)) e)
    (s₀ : Digest) (sys : System Goldilocks Digest) (B : Bounds)
    (hbl : sys.fri.logBlowup = 2) (hqn : 128 ≤ sys.fri.numQueries)
    (hqpow : sys.fri.queryPowBits = 20) (hdeg : sys.maxLogDegree ≤ 23)
    (hk : ∀ v : ShardView Goldilocks GoldilocksExt3 Digest Fp3Model, SupportedP starkModel sys v →
      tensorNumChallenges (maxWidth (v.pshape starkModel sys)) +
        tensorNumChallenges (maxOpeningsPerHeight 2 (v.pshape starkModel sys)) ≤ 26)
    (hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain)
    (hmainW : ∀ c ∈ sys.circuits.toList, 0 < c.mainWidth)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    {N : ℕ} (hN : BoundsLE sys B N) (hNp : N < Goldilocks.order)
    (hC : 4 * 2 ^ 133 * (7 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 133 * (7 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 3)
    (hβ : 4 * 2 ^ 133 * (2 * rowItemBound B) ≤ 3 * Goldilocks.order ^ 3)
    (hγ : 4 * 2 ^ 133 * (2 * rowItemBound B * lenBound sys B) ≤ 3 * Goldilocks.order ^ 3)
    (hpin : 4 * 2 ^ 133 * (21 * B.rows) ≤ 3 * Goldilocks.order ^ 3)
    (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hcommit : sys.fri.commitPowBits ≤ width) (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : 32 ≤ width)
    {V : X → Y → QState W → QState W} (hV : ∀ x u, IsUnitary (V x u))
    (alg : QQueryAlgorithm (X × W) X Y)
    (hO : ∀ k, alg.oracleU k = compressedOracle V)
    {Q Nv : ℕ} (hQ : Q + Nv ≤ 2 ^ 64)
    (attempt : X × W → PAttemptPruned Goldilocks GoldilocksExt3 Digest)
    [DecidablePred (ForgePinned bridge s₀ starkModel sys (553 / 1024) B false attempt)] :
    measProb (ForgePinned bridge s₀ starkModel sys (553 / 1024) B false attempt)
      (runAlg alg (Q + Nv)) < 1 :=
  qrom64_verifyBatchPinned_digest32_sub_one bridge hObs hExtract s₀ starkModel sys (553 / 1024) B
    false hplain Fp3Model.two_ne_zero hmainW hfixed hheightOk hN (Fp3Model.natCast_inj_le hNp)
    (by norm_num) (by norm_num) (by rw [hbl]; norm_num) (L := 7) (by rw [hbl]; norm_num)
    (by positivity) hfslots hslots hcommit hquery hwidth
    (fun v hs => rbrSound_pcsTensorP_v6_553_133 sys hbl hqn hqpow hdeg hk v hs)
    (roundErrP_le_133 sys B 7 hC hZ hβ hγ (by rw [show Nat.choose 7 2 = 21 by decide]; exact hpin))
    (by positivity) le_rfl hV alg hO hQ attempt

/-- Quadratic advantage decay corollary for inner `v6`: for any `s ≤ 64` and `Q + Nv ≤ 2 ^ (64 - s)`,
`measProb (ForgePinned ...) (runAlg alg (Q + Nv)) ≤ 1 / 2 ^ (2 * s)`. -/
theorem qrom64_verifyBatchTensorPinned_v6_decay
    (bridge : SpongeDbBridge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width X Y)
    (hObs : ∀ (x : X) (z : Digest),
      FractionLE (fun y : Y => bridge.obs x y = some z) (1 / (Fintype.card Digest : ℝ)))
    (hExtract : ∀ (p : UTensorAns Fp3Model fslots slots width → Prop) (e : ℝ),
      FractionLE p e → FractionLE (fun y : Y => p (bridge.extractChal y)) e)
    (s₀ : Digest) (sys : System Goldilocks Digest) (B : Bounds)
    (hbl : sys.fri.logBlowup = 2) (hqn : 128 ≤ sys.fri.numQueries)
    (hqpow : sys.fri.queryPowBits = 20) (hdeg : sys.maxLogDegree ≤ 23)
    (hk : ∀ v : ShardView Goldilocks GoldilocksExt3 Digest Fp3Model, SupportedP starkModel sys v →
      tensorNumChallenges (maxWidth (v.pshape starkModel sys)) +
        tensorNumChallenges (maxOpeningsPerHeight 2 (v.pshape starkModel sys)) ≤ 26)
    (hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain)
    (hmainW : ∀ c ∈ sys.circuits.toList, 0 < c.mainWidth)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    {N : ℕ} (hN : BoundsLE sys B N) (hNp : N < Goldilocks.order)
    (hC : 4 * 2 ^ 133 * (7 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 133 * (7 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 3)
    (hβ : 4 * 2 ^ 133 * (2 * rowItemBound B) ≤ 3 * Goldilocks.order ^ 3)
    (hγ : 4 * 2 ^ 133 * (2 * rowItemBound B * lenBound sys B) ≤ 3 * Goldilocks.order ^ 3)
    (hpin : 4 * 2 ^ 133 * (21 * B.rows) ≤ 3 * Goldilocks.order ^ 3)
    (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hcommit : sys.fri.commitPowBits ≤ width) (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : 32 ≤ width)
    {V : X → Y → QState W → QState W} (hV : ∀ x u, IsUnitary (V x u))
    (alg : QQueryAlgorithm (X × W) X Y)
    (hO : ∀ k, alg.oracleU k = compressedOracle V)
    {s Q Nv : ℕ} (hs : s ≤ 64) (hQ : Q + Nv ≤ 2 ^ (64 - s))
    (attempt : X × W → PAttemptPruned Goldilocks GoldilocksExt3 Digest)
    [DecidablePred (ForgePinned bridge s₀ starkModel sys (553 / 1024) B false attempt)] :
    measProb (ForgePinned bridge s₀ starkModel sys (553 / 1024) B false attempt)
        (runAlg alg (Q + Nv)) ≤
      1 / (2 : ℝ) ^ (2 * s) :=
  qrom64_verifyBatchPinned_digest32_decay bridge hObs hExtract s₀ starkModel sys (553 / 1024) B
    false hplain Fp3Model.two_ne_zero hmainW hfixed hheightOk hN (Fp3Model.natCast_inj_le hNp)
    (by norm_num) (by norm_num) (by rw [hbl]; norm_num) (L := 7) (by rw [hbl]; norm_num)
    (by positivity) hfslots hslots hcommit hquery hwidth
    (fun v hs => rbrSound_pcsTensorP_v6_553_133 sys hbl hqn hqpow hdeg hk v hs)
    (roundErrP_le_133 sys B 7 hC hZ hβ hγ (by rw [show Nat.choose 7 2 = 21 by decide]; exact hpin))
    (by positivity) le_rfl hV alg hO hs hQ attempt

/-- **Checked 64-bit QROM soundness for inner `v6`**: discharges `hplain`, `hfixed`, `hheightOk`,
`hmainW`, `hk`, and `BoundsLE` directly from executable `System.admissible`,
`Admissible.mainWidthOk`, static width/circuit challenge ceiling, and `Admissible.boundsMax`. -/
theorem qrom64_verifyBatchTensorPinned_v6_checked
    (bridge : SpongeDbBridge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width X Y)
    (hObs : ∀ (x : X) (z : Digest),
      FractionLE (fun y : Y => bridge.obs x y = some z) (1 / (Fintype.card Digest : ℝ)))
    (hExtract : ∀ (p : UTensorAns Fp3Model fslots slots width → Prop) (e : ℝ),
      FractionLE p e → FractionLE (fun y : Y => p (bridge.extractChal y)) e)
    (s₀ : Digest) (sys : System Goldilocks Digest) (B : BatchBounds)
    (hbl : sys.fri.logBlowup = 2) (hqn : 128 ≤ sys.fri.numQueries)
    (hqpow : sys.fri.queryPowBits = 20) (hdeg : sys.maxLogDegree ≤ 23)
    (hadm : sys.admissible = true) (hmainOk : Admissible.mainWidthOk sys = true)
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
    {V : X → Y → QState W → QState W} (hV : ∀ x u, IsUnitary (V x u))
    (alg : QQueryAlgorithm (X × W) X Y)
    (hO : ∀ k, alg.oracleU k = compressedOracle V)
    {Q Nv : ℕ} (hQ : Q + Nv ≤ 2 ^ 64)
    (attempt : X × W → PAttemptPruned Goldilocks GoldilocksExt3 Digest)
    [DecidablePred (ForgePinned bridge s₀ starkModel sys (553 / 1024) B.toBounds false attempt)] :
    measProb (ForgePinned bridge s₀ starkModel sys (553 / 1024) B.toBounds false attempt)
        (runAlg alg (Q + Nv)) ≤
      ((Q + Nv : ℝ) / 2 ^ 64) ^ 2 := by
  obtain ⟨hfixed, hheightOk, hplainArr⟩ := System.admissible_sound hadm
  have hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain :=
    fun c hc => hplainArr c (Array.mem_toList_iff.mp hc)
  have hmainW : ∀ c ∈ sys.circuits.toList, 0 < c.mainWidth :=
    Admissible.mainWidthOk_sound hmainOk
  obtain ⟨hc, hl, hs, hcl, hm, hlen⟩ := Admissible.le_boundsMax sys B
  have hN : BoundsLE sys B.toBounds (Admissible.boundsMax sys B) := ⟨hc, hl, hs, hcl, hm, hlen⟩
  have hk' : ∀ v : ShardView Goldilocks GoldilocksExt3 Digest Fp3Model, SupportedP starkModel sys v →
      tensorNumChallenges (maxWidth (v.pshape starkModel sys)) +
        tensorNumChallenges (maxOpeningsPerHeight 2 (v.pshape starkModel sys)) ≤ 26 := by
    intro v hv
    rw [← hbl]
    exact tensorChallenges_pshape_le_of_bounds sys hk v hv
  exact qrom64_verifyBatchTensorPinned_v6 bridge hObs hExtract s₀ sys B.toBounds hbl hqn hqpow hdeg
    hk' hplain hmainW hfixed hheightOk hN hNp hC hZ hβ hγ hpin hfslots hslots hcommit hquery hwidth
    hV alg hO hQ attempt

/-- **Standard-QRO (Zhandry Lemma 5) 64-bit QROM soundness for inner `v6`**:
for any `Q`-query quantum adversary `advU` followed by an `Nv`-query verifier `verU` against a
uniform classical random oracle `H : X → Y`, if the verifier's acceptance event `Accept` implies
`ForgePinned` on the support of the corresponding compressed-oracle run `coAlg`, then the average
acceptance probability over uniform `H : X → Y` is at most `((Q + Nv) / 2 ^ 64) ^ 2`. -/
theorem stdQro64_verifyBatchTensorPinned_v6
    (bridge : SpongeDbBridge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width X Y)
    (hObs : ∀ (x : X) (z : Digest),
      FractionLE (fun y : Y => bridge.obs x y = some z) (1 / (Fintype.card Digest : ℝ)))
    (hExtract : ∀ (p : UTensorAns Fp3Model fslots slots width → Prop) (e : ℝ),
      FractionLE p e → FractionLE (fun y : Y => p (bridge.extractChal y)) e)
    (s₀ : Digest) (sys : System Goldilocks Digest) (B : Bounds)
    (hbl : sys.fri.logBlowup = 2) (hqn : 128 ≤ sys.fri.numQueries)
    (hqpow : sys.fri.queryPowBits = 20) (hdeg : sys.maxLogDegree ≤ 23)
    (hk : ∀ v : ShardView Goldilocks GoldilocksExt3 Digest Fp3Model, SupportedP starkModel sys v →
      tensorNumChallenges (maxWidth (v.pshape starkModel sys)) +
        tensorNumChallenges (maxOpeningsPerHeight 2 (v.pshape starkModel sys)) ≤ 26)
    (hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain)
    (hmainW : ∀ c ∈ sys.circuits.toList, 0 < c.mainWidth)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    {N : ℕ} (hN : BoundsLE sys B N) (hNp : N < Goldilocks.order)
    (hC : 4 * 2 ^ 133 * (7 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 133 * (7 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 3)
    (hβ : 4 * 2 ^ 133 * (2 * rowItemBound B) ≤ 3 * Goldilocks.order ^ 3)
    (hγ : 4 * 2 ^ 133 * (2 * rowItemBound B * lenBound sys B) ≤ 3 * Goldilocks.order ^ 3)
    (hpin : 4 * 2 ^ 133 * (21 * B.rows) ≤ 3 * Goldilocks.order ^ 3)
    (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hcommit : sys.fri.commitPowBits ≤ width) (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : 32 ≤ width)
    {V : X → Y → QState W → QState W} (hV : ∀ x u, IsUnitary (V x u))
    {advU verU : ℕ → QState (X × W) → QState (X × W)}
    (hAdvU : ∀ k, IsUnitary (advU k)) (hVerU : ∀ k, IsUnitary (verU k))
    {ψ0 : QState (X × W)} (hψ0 : IsUnitState ψ0)
    {Q Nv : ℕ} (hQ : Q + Nv ≤ 2 ^ 64)
    (attempt : X × W → PAttemptPruned Goldilocks GoldilocksExt3 Digest)
    (Accept : X × W → Prop) [DecidablePred Accept]
    [DecidablePred (ForgePinned bridge s₀ starkModel sys (553 / 1024) B false attempt)]
    (hAcc : ∀ s,
      runAlg (mkCOAlg hV (isUnitary_combinedSteps Q hAdvU hVerU) hψ0) (Q + Nv) s ≠ 0 →
      Accept s.1 → ForgePinned bridge s₀ starkModel sys (553 / 1024) B false attempt s) :
    (1 / (Fintype.card (X → Y) : ℝ)) *
      ∑ H : X → Y, measProb Accept
        (runWithOracle H verU V (runWithOracle H advU V ψ0 Q) Nv) ≤
      ((Q + Nv : ℝ) / 2 ^ 64) ^ 2 := by
  rw [stdQro_verifier_eq_compressedOracle hV hAdvU hVerU hψ0 Q Nv Accept]
  exact (measProb_le_of_support hAcc).trans
    (qrom64_verifyBatchTensorPinned_v6 bridge hObs hExtract s₀ sys B hbl hqn hqpow hdeg hk hplain
      hmainW hfixed hheightOk hN hNp hC hZ hβ hγ hpin hfslots hslots hcommit hquery hwidth hV
      (mkCOAlg hV (isUnitary_combinedSteps Q hAdvU hVerU) hψ0) (fun _ => rfl) hQ attempt)

end V6BinaryQrom64

/-! ## 2. Endpoint 1 `compact400KBBalanced` Multi-Arity Pinned 64-Bit QROM (`θ = 289 / 1024`, `L = 13`) -/

section Ep1MultiQrom64

variable {fslots slots width : ℕ}
  {W X Y : Type} [Fintype W] [Fintype X] [DecidableEq X] [Fintype Y] [Nonempty Y]

/-- **End-to-end 64-bit QROM soundness for Endpoint 1 `compact400KBBalanced` variable-arity
`verifyBatchTensorMultiArityPinned`** over `GoldilocksExt3` and 32-byte `Cryptix.CertiFRI.P3.Digest`
(`θ = 289 / 1024`, `L = 13`, `C(13, 2) = 78`, `ε_rbr ≤ (3 / 4) / 2 ^ 133`, `C₁ = 32`, `C₂ = 96`):
for all `Q + Nv ≤ 2 ^ 64`,
`measProb (ForgePinned ...) (runAlg alg (Q + Nv)) ≤ ((Q + Nv) / 2 ^ 64) ^ 2`. -/
theorem qrom64_verifyBatchTensorMultiArityPinned_ep1
    (bridge : SpongeDbBridge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width X Y)
    (hObs : ∀ (x : X) (z : Digest),
      FractionLE (fun y : Y => bridge.obs x y = some z) (1 / (Fintype.card Digest : ℝ)))
    (hExtract : ∀ (p : UTensorAns Fp3Model fslots slots width → Prop) (e : ℝ),
      FractionLE p e → FractionLE (fun y : Y => p (bridge.extractChal y)) e)
    (s₀ : Digest) (sys : System Goldilocks Digest) (B : Bounds)
    (hfri : sys.fri = FriParams.compact400KBBalanced)
    (hdeg : sys.maxLogDegree ≤ 23)
    (hk : ∀ v : ShardView Goldilocks GoldilocksExt3 Digest Fp3Model, SupportedP starkModel sys v →
      tensorNumChallenges (maxWidth (v.pshape starkModel sys)) +
        tensorNumChallenges (maxOpeningsPerHeight 4 (v.pshape starkModel sys)) ≤ 14)
    (hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain)
    (hmainW : ∀ c ∈ sys.circuits.toList, 0 < c.mainWidth)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    {N : ℕ} (hN : BoundsLE sys B N) (hNp : N < Goldilocks.order)
    (hC : 4 * 2 ^ 133 * (13 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 133 * (13 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 3)
    (hβ : 4 * 2 ^ 133 * (2 * rowItemBound B) ≤ 3 * Goldilocks.order ^ 3)
    (hγ : 4 * 2 ^ 133 * (2 * rowItemBound B * lenBound sys B) ≤ 3 * Goldilocks.order ^ 3)
    (hpin : 4 * 2 ^ 133 * (78 * B.rows) ≤ 3 * Goldilocks.order ^ 3)
    (hfslots : 32 ≤ fslots) (hslots : 59 ≤ slots) (hwidth : 32 ≤ width)
    {V : X → Y → QState W → QState W} (hV : ∀ x u, IsUnitary (V x u))
    (alg : QQueryAlgorithm (X × W) X Y)
    (hO : ∀ k, alg.oracleU k = compressedOracle V)
    {Q Nv : ℕ} (hQ : Q + Nv ≤ 2 ^ 64)
    (attempt : X × W → PAttemptPruned Goldilocks GoldilocksExt3 Digest)
    [DecidablePred (ForgePinned bridge s₀ starkModel sys (289 / 1024) B true attempt)] :
    measProb (ForgePinned bridge s₀ starkModel sys (289 / 1024) B true attempt)
        (runAlg alg (Q + Nv)) ≤
      ((Q + Nv : ℝ) / 2 ^ 64) ^ 2 := by
  have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
  have hlb : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
  exact qrom64_verifyBatchTensorMultiArityPinned_digest32 bridge hObs hExtract s₀ starkModel sys
    (289 / 1024) B hcap hplain Fp3Model.two_ne_zero hmainW hfixed hheightOk hN
    (Fp3Model.natCast_inj_le hNp) (by norm_num) (by norm_num) (by rw [hlb]; norm_num) (L := 13)
    (by rw [hlb]; norm_num) (by positivity) hfslots (by rw [hfri]; exact hslots)
    (by rw [hfri]; exact Nat.zero_le _)
    (by rw [hfri]; dsimp only [FriParams.compact400KBBalanced]; omega) hwidth
    (fun v hs => rbrSound_pcsTensorPMulti_compact400KBBalanced_289_133 sys hfri hcap hdeg hk v hs)
    (roundErrP_ep1_le_133 sys B hC hZ hβ hγ hpin) (by positivity) le_rfl hV alg hO hQ attempt

/-- Strict sub-unit 64-bit QROM corollary for Endpoint 1 `compact400KBBalanced`:
`< 1` for all `Q + Nv ≤ 2 ^ 64`. -/
theorem qrom64_verifyBatchTensorMultiArityPinned_ep1_sub_one
    (bridge : SpongeDbBridge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width X Y)
    (hObs : ∀ (x : X) (z : Digest),
      FractionLE (fun y : Y => bridge.obs x y = some z) (1 / (Fintype.card Digest : ℝ)))
    (hExtract : ∀ (p : UTensorAns Fp3Model fslots slots width → Prop) (e : ℝ),
      FractionLE p e → FractionLE (fun y : Y => p (bridge.extractChal y)) e)
    (s₀ : Digest) (sys : System Goldilocks Digest) (B : Bounds)
    (hfri : sys.fri = FriParams.compact400KBBalanced)
    (hdeg : sys.maxLogDegree ≤ 23)
    (hk : ∀ v : ShardView Goldilocks GoldilocksExt3 Digest Fp3Model, SupportedP starkModel sys v →
      tensorNumChallenges (maxWidth (v.pshape starkModel sys)) +
        tensorNumChallenges (maxOpeningsPerHeight 4 (v.pshape starkModel sys)) ≤ 14)
    (hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain)
    (hmainW : ∀ c ∈ sys.circuits.toList, 0 < c.mainWidth)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    {N : ℕ} (hN : BoundsLE sys B N) (hNp : N < Goldilocks.order)
    (hC : 4 * 2 ^ 133 * (13 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 133 * (13 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 3)
    (hβ : 4 * 2 ^ 133 * (2 * rowItemBound B) ≤ 3 * Goldilocks.order ^ 3)
    (hγ : 4 * 2 ^ 133 * (2 * rowItemBound B * lenBound sys B) ≤ 3 * Goldilocks.order ^ 3)
    (hpin : 4 * 2 ^ 133 * (78 * B.rows) ≤ 3 * Goldilocks.order ^ 3)
    (hfslots : 32 ≤ fslots) (hslots : 59 ≤ slots) (hwidth : 32 ≤ width)
    {V : X → Y → QState W → QState W} (hV : ∀ x u, IsUnitary (V x u))
    (alg : QQueryAlgorithm (X × W) X Y)
    (hO : ∀ k, alg.oracleU k = compressedOracle V)
    {Q Nv : ℕ} (hQ : Q + Nv ≤ 2 ^ 64)
    (attempt : X × W → PAttemptPruned Goldilocks GoldilocksExt3 Digest)
    [DecidablePred (ForgePinned bridge s₀ starkModel sys (289 / 1024) B true attempt)] :
    measProb (ForgePinned bridge s₀ starkModel sys (289 / 1024) B true attempt)
      (runAlg alg (Q + Nv)) < 1 := by
  have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
  have hlb : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
  exact qrom64_verifyBatchPinned_digest32_sub_one bridge hObs hExtract s₀ starkModel sys
    (289 / 1024) B true hplain Fp3Model.two_ne_zero hmainW hfixed hheightOk hN
    (Fp3Model.natCast_inj_le hNp) (by norm_num) (by norm_num) (by rw [hlb]; norm_num) (L := 13)
    (by rw [hlb]; norm_num) (by positivity) hfslots (by rw [hfri]; exact hslots)
    (by rw [hfri]; exact Nat.zero_le _)
    (by rw [hfri]; dsimp only [FriParams.compact400KBBalanced]; omega) hwidth
    ⟨hcap, fun v hs => rbrSound_pcsTensorPMulti_compact400KBBalanced_289_133 sys hfri hcap hdeg hk
      v hs⟩
    (roundErrP_ep1_le_133 sys B hC hZ hβ hγ hpin) (by positivity) le_rfl hV alg hO hQ attempt

/-- Quadratic advantage decay corollary for Endpoint 1 `compact400KBBalanced`: for any `s ≤ 64`
and `Q + Nv ≤ 2 ^ (64 - s)`,
`measProb (ForgePinned ...) (runAlg alg (Q + Nv)) ≤ 1 / 2 ^ (2 * s)`. -/
theorem qrom64_verifyBatchTensorMultiArityPinned_ep1_decay
    (bridge : SpongeDbBridge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width X Y)
    (hObs : ∀ (x : X) (z : Digest),
      FractionLE (fun y : Y => bridge.obs x y = some z) (1 / (Fintype.card Digest : ℝ)))
    (hExtract : ∀ (p : UTensorAns Fp3Model fslots slots width → Prop) (e : ℝ),
      FractionLE p e → FractionLE (fun y : Y => p (bridge.extractChal y)) e)
    (s₀ : Digest) (sys : System Goldilocks Digest) (B : Bounds)
    (hfri : sys.fri = FriParams.compact400KBBalanced)
    (hdeg : sys.maxLogDegree ≤ 23)
    (hk : ∀ v : ShardView Goldilocks GoldilocksExt3 Digest Fp3Model, SupportedP starkModel sys v →
      tensorNumChallenges (maxWidth (v.pshape starkModel sys)) +
        tensorNumChallenges (maxOpeningsPerHeight 4 (v.pshape starkModel sys)) ≤ 14)
    (hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain)
    (hmainW : ∀ c ∈ sys.circuits.toList, 0 < c.mainWidth)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    {N : ℕ} (hN : BoundsLE sys B N) (hNp : N < Goldilocks.order)
    (hC : 4 * 2 ^ 133 * (13 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 133 * (13 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 3)
    (hβ : 4 * 2 ^ 133 * (2 * rowItemBound B) ≤ 3 * Goldilocks.order ^ 3)
    (hγ : 4 * 2 ^ 133 * (2 * rowItemBound B * lenBound sys B) ≤ 3 * Goldilocks.order ^ 3)
    (hpin : 4 * 2 ^ 133 * (78 * B.rows) ≤ 3 * Goldilocks.order ^ 3)
    (hfslots : 32 ≤ fslots) (hslots : 59 ≤ slots) (hwidth : 32 ≤ width)
    {V : X → Y → QState W → QState W} (hV : ∀ x u, IsUnitary (V x u))
    (alg : QQueryAlgorithm (X × W) X Y)
    (hO : ∀ k, alg.oracleU k = compressedOracle V)
    {s Q Nv : ℕ} (hs : s ≤ 64) (hQ : Q + Nv ≤ 2 ^ (64 - s))
    (attempt : X × W → PAttemptPruned Goldilocks GoldilocksExt3 Digest)
    [DecidablePred (ForgePinned bridge s₀ starkModel sys (289 / 1024) B true attempt)] :
    measProb (ForgePinned bridge s₀ starkModel sys (289 / 1024) B true attempt)
        (runAlg alg (Q + Nv)) ≤
      1 / (2 : ℝ) ^ (2 * s) := by
  have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
  have hlb : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
  exact qrom64_verifyBatchPinned_digest32_decay bridge hObs hExtract s₀ starkModel sys
    (289 / 1024) B true hplain Fp3Model.two_ne_zero hmainW hfixed hheightOk hN
    (Fp3Model.natCast_inj_le hNp) (by norm_num) (by norm_num) (by rw [hlb]; norm_num) (L := 13)
    (by rw [hlb]; norm_num) (by positivity) hfslots (by rw [hfri]; exact hslots)
    (by rw [hfri]; exact Nat.zero_le _)
    (by rw [hfri]; dsimp only [FriParams.compact400KBBalanced]; omega) hwidth
    ⟨hcap, fun v hs => rbrSound_pcsTensorPMulti_compact400KBBalanced_289_133 sys hfri hcap hdeg hk
      v hs⟩
    (roundErrP_ep1_le_133 sys B hC hZ hβ hγ hpin) (by positivity) le_rfl hV alg hO hs hQ attempt

/-- **Checked 64-bit QROM soundness for Endpoint 1 `compact400KBBalanced`**: discharges `hplain`,
`hfixed`, `hheightOk`, `hmainW`, `hk`, and `BoundsLE` directly from executable checks. -/
theorem qrom64_verifyBatchTensorMultiArityPinned_ep1_checked
    (bridge : SpongeDbBridge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width X Y)
    (hObs : ∀ (x : X) (z : Digest),
      FractionLE (fun y : Y => bridge.obs x y = some z) (1 / (Fintype.card Digest : ℝ)))
    (hExtract : ∀ (p : UTensorAns Fp3Model fslots slots width → Prop) (e : ℝ),
      FractionLE p e → FractionLE (fun y : Y => p (bridge.extractChal y)) e)
    (s₀ : Digest) (sys : System Goldilocks Digest) (B : BatchBounds)
    (hfri : sys.fri = FriParams.compact400KBBalanced)
    (hdeg : sys.maxLogDegree ≤ 23)
    (hadm : sys.admissible = true) (hmainOk : Admissible.mainWidthOk sys = true)
    (hk : tensorNumChallenges (maxWidthBound sys 3) +
        tensorNumChallenges (9 * sys.circuits.size) ≤ 14)
    (hC : 4 * 2 ^ 133 * (13 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 133 * (13 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 3)
    (hβ : 4 * 2 ^ 133 * (2 * rowItemBound B.toBounds) ≤ 3 * Goldilocks.order ^ 3)
    (hγ : 4 * 2 ^ 133 * (2 * rowItemBound B.toBounds * lenBound sys B.toBounds) ≤
      3 * Goldilocks.order ^ 3)
    (hpin : 4 * 2 ^ 133 * (78 * B.toBounds.rows) ≤ 3 * Goldilocks.order ^ 3)
    (hNp : Admissible.boundsMax sys B < Goldilocks.order)
    (hfslots : 32 ≤ fslots) (hslots : 59 ≤ slots) (hwidth : 32 ≤ width)
    {V : X → Y → QState W → QState W} (hV : ∀ x u, IsUnitary (V x u))
    (alg : QQueryAlgorithm (X × W) X Y)
    (hO : ∀ k, alg.oracleU k = compressedOracle V)
    {Q Nv : ℕ} (hQ : Q + Nv ≤ 2 ^ 64)
    (attempt : X × W → PAttemptPruned Goldilocks GoldilocksExt3 Digest)
    [DecidablePred (ForgePinned bridge s₀ starkModel sys (289 / 1024) B.toBounds true attempt)] :
    measProb (ForgePinned bridge s₀ starkModel sys (289 / 1024) B.toBounds true attempt)
        (runAlg alg (Q + Nv)) ≤
      ((Q + Nv : ℝ) / 2 ^ 64) ^ 2 := by
  obtain ⟨hfixed, hheightOk, hplainArr⟩ := System.admissible_sound hadm
  have hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain :=
    fun c hc => hplainArr c (Array.mem_toList_iff.mp hc)
  have hmainW : ∀ c ∈ sys.circuits.toList, 0 < c.mainWidth :=
    Admissible.mainWidthOk_sound hmainOk
  obtain ⟨hc, hl, hs, hcl, hm, hlen⟩ := Admissible.le_boundsMax sys B
  have hN : BoundsLE sys B.toBounds (Admissible.boundsMax sys B) := ⟨hc, hl, hs, hcl, hm, hlen⟩
  have hlb : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
  have hk' : ∀ v : ShardView Goldilocks GoldilocksExt3 Digest Fp3Model, SupportedP starkModel sys v →
      tensorNumChallenges (maxWidth (v.pshape starkModel sys)) +
        tensorNumChallenges (maxOpeningsPerHeight 4 (v.pshape starkModel sys)) ≤ 14 := by
    intro v hv
    rw [← hlb]
    exact tensorChallenges_pshape_le_of_bounds sys hk v hv
  exact qrom64_verifyBatchTensorMultiArityPinned_ep1 bridge hObs hExtract s₀ sys B.toBounds hfri
    hdeg hk' hplain hmainW hfixed hheightOk hN hNp hC hZ hβ hγ hpin hfslots hslots hwidth
    hV alg hO hQ attempt

/-- **Standard-QRO (Zhandry Lemma 5) 64-bit QROM soundness for Endpoint 1
`compact400KBBalanced`**: average acceptance probability over a uniform classical random oracle
`H : X → Y` is at most `((Q + Nv) / 2 ^ 64) ^ 2`. -/
theorem stdQro64_verifyBatchTensorMultiArityPinned_ep1
    (bridge : SpongeDbBridge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width X Y)
    (hObs : ∀ (x : X) (z : Digest),
      FractionLE (fun y : Y => bridge.obs x y = some z) (1 / (Fintype.card Digest : ℝ)))
    (hExtract : ∀ (p : UTensorAns Fp3Model fslots slots width → Prop) (e : ℝ),
      FractionLE p e → FractionLE (fun y : Y => p (bridge.extractChal y)) e)
    (s₀ : Digest) (sys : System Goldilocks Digest) (B : Bounds)
    (hfri : sys.fri = FriParams.compact400KBBalanced)
    (hdeg : sys.maxLogDegree ≤ 23)
    (hk : ∀ v : ShardView Goldilocks GoldilocksExt3 Digest Fp3Model, SupportedP starkModel sys v →
      tensorNumChallenges (maxWidth (v.pshape starkModel sys)) +
        tensorNumChallenges (maxOpeningsPerHeight 4 (v.pshape starkModel sys)) ≤ 14)
    (hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain)
    (hmainW : ∀ c ∈ sys.circuits.toList, 0 < c.mainWidth)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    {N : ℕ} (hN : BoundsLE sys B N) (hNp : N < Goldilocks.order)
    (hC : 4 * 2 ^ 133 * (13 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 133 * (13 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 3)
    (hβ : 4 * 2 ^ 133 * (2 * rowItemBound B) ≤ 3 * Goldilocks.order ^ 3)
    (hγ : 4 * 2 ^ 133 * (2 * rowItemBound B * lenBound sys B) ≤ 3 * Goldilocks.order ^ 3)
    (hpin : 4 * 2 ^ 133 * (78 * B.rows) ≤ 3 * Goldilocks.order ^ 3)
    (hfslots : 32 ≤ fslots) (hslots : 59 ≤ slots) (hwidth : 32 ≤ width)
    {V : X → Y → QState W → QState W} (hV : ∀ x u, IsUnitary (V x u))
    {advU verU : ℕ → QState (X × W) → QState (X × W)}
    (hAdvU : ∀ k, IsUnitary (advU k)) (hVerU : ∀ k, IsUnitary (verU k))
    {ψ0 : QState (X × W)} (hψ0 : IsUnitState ψ0)
    {Q Nv : ℕ} (hQ : Q + Nv ≤ 2 ^ 64)
    (attempt : X × W → PAttemptPruned Goldilocks GoldilocksExt3 Digest)
    (Accept : X × W → Prop) [DecidablePred Accept]
    [DecidablePred (ForgePinned bridge s₀ starkModel sys (289 / 1024) B true attempt)]
    (hAcc : ∀ s,
      runAlg (mkCOAlg hV (isUnitary_combinedSteps Q hAdvU hVerU) hψ0) (Q + Nv) s ≠ 0 →
      Accept s.1 → ForgePinned bridge s₀ starkModel sys (289 / 1024) B true attempt s) :
    (1 / (Fintype.card (X → Y) : ℝ)) *
      ∑ H : X → Y, measProb Accept
        (runWithOracle H verU V (runWithOracle H advU V ψ0 Q) Nv) ≤
      ((Q + Nv : ℝ) / 2 ^ 64) ^ 2 := by
  rw [stdQro_verifier_eq_compressedOracle hV hAdvU hVerU hψ0 Q Nv Accept]
  exact (measProb_le_of_support hAcc).trans
    (qrom64_verifyBatchTensorMultiArityPinned_ep1 bridge hObs hExtract s₀ sys B hfri hdeg hk hplain
      hmainW hfixed hheightOk hN hNp hC hZ hβ hγ hpin hfslots hslots hwidth hV
      (mkCOAlg hV (isUnitary_combinedSteps Q hAdvU hVerU) hψ0) (fun _ => rfl) hQ attempt)

end Ep1MultiQrom64

/-! ## 3. Decoded Production Keys (`sys.maxLogDegree` Arbitrary) & Unconditional Standard-QRO
(Zero Assumed `hAcc`) for All Four Shipped Release `0.5` Profiles

Closes both remaining Release `0.5` QROM soundness gaps across all four shipped transparent
Protocol `v6` profiles:

1. **Zero assumed `hAcc` (`stdQro64_*_uncond`):** eliminates the open `Accept s.1 → ForgePinned s`
   hypothesis completely via Zhandry's recording lemma (`stdQro_classicalVerifier_recording_bound`,
   sharp error `2 * Nv / |Y|` absorbed cleanly into `((Q + Nv) / 2 ^ 64) ^ 2` and `< 1` at
   `Q + Nv ≤ 2 ^ 64`), query-completeness congruence (`batchPinnedPrunedSpongeAccepts_congr_of_outcome`),
   and the purely classical, oracle-independent false-statement event
   `¬ BatchHasWitness starkModel sys (attempt a)`.
2. **Real decoded production keys (`sys.maxLogDegree` arbitrary):** eliminates the static
   `sys.maxLogDegree ≤ 23` exclusion of decoded keys (`Key.toPinnedSystem` sets `maxLogDegree = 30`
   for inner `v6` and `28` for EP1), using `maxLogDegVariant` + `pinPcsBinH` / `pinPcsMultiH`
   guarded on per-shard active trace log-degrees (`BatchLogDegLE 23` / `BatchLogDegLE 21`) and
   preprocessed fixed-trace height (`hpreH`), across all four profiles:
   * **3A. Inner `v6` binary-arity** (`logBlowup = 2`, `numQueries ≥ 128`, `queryPowBits = 20`,
     `θ = 553 / 1024`, `L = 7`, `Dmax = 23`, `Kmax = 26`).
   * **3B. Endpoint 1 `compact400KBBalanced`** (`θ = 289 / 1024`, `L = 13`, `Dmax = 23`,
     `Kmax = 32` — zero static `hk` needed).
   * **3C. Endpoint 1 `compact400KBFast`** (`θ = 75 / 256`, `L = 9`, `Dmax = 23`,
     `Kmax = 32` — zero static `hk` needed).
   * **3D. Endpoint 1 `ultraCompact400KBZk`** (`θ = 139 / 512`, `L = 18`, `Dmax = 21`,
     `Kmax = 19`). -/

section DecodedProdAndUncondQrom64

private theorem maxLogDegVariant_dec0_of_batchLogDeg {sys : System Goldilocks Digest}
    {B : Bounds} {N Dmax : ℕ} (hN : BoundsLE sys B N) (hNp : N < Goldilocks.order)
    (a : PAttemptPruned Goldilocks GoldilocksExt3 Digest)
    (hdeg : BatchLogDegLE Dmax a) (hpre : PreOk sys B a.batch.preamble) :
    (maxLogDegVariant sys B N Dmax).dec0 (batchFirstMessage sys a.batch.preamble) =
      some a.batch.preamble := by
  have hbv := batchVariant_dec0 (EF := GoldilocksExt3) starkModel.base hN
    (Fp3Model.natCast_inj_le hNp) hpre
  unfold maxLogDegVariant
  simp only [hbv]
  exact ite_eq_left hdeg

private theorem maxLogDegVariant_shard_of_bounds {sys : System Goldilocks Digest}
    {B : Bounds} {N Dmax : ℕ} (hN : BoundsLE sys B N) (hNp : N < Goldilocks.order)
    (γ : GoldilocksExt3) (i : ℕ)
    (proof : Proof Goldilocks GoldilocksExt3 Digest (PrunedPaths Digest) (PrunedPaths Digest))
    (hi : i < B.shards) :
    (maxLogDegVariant sys B N Dmax).shard (.ext γ :: ([observeNat i] ++ secondMessage proof)) = i :=
  batchVariant_shard starkModel.base sys B (Fp3Model.natCast_inj_le hNp) γ
    (hi.le.trans hN.shards) (secondMessage proof)

/-! ### 3A. Inner `v6` Binary-Arity — Decoded Production Keys (`maxLogDegree` Arbitrary) &
Unconditional Standard-QRO (`θ = 553 / 1024`, `L = 7`, `Dmax = 23`, `Kmax = 26`) -/

section V6BinaryProdUncond64

variable {fslots slots width : ℕ}
  {W W_aux X Y : Type} [Fintype W] [Fintype W_aux] [Fintype X] [DecidableEq X]
  [Fintype Y] [Nonempty Y]

/-- **Decoded-key 64-bit QROM soundness for inner `v6` binary-arity `verifyBatchTensorPinned`**
for ANY `sys.maxLogDegree` (including real decoded production keys with `sys.maxLogDegree = 30`):
`measProb (ForgePinnedWith ... (BatchLogDegLE 23) ...) (runAlg alg (Q + Nv)) ≤ ((Q + Nv) / 2 ^ 64) ^ 2`. -/
theorem qrom64_verifyBatchTensorPinned_v6_prod
    (bridge : SpongeDbBridge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width X Y)
    (hObs : ∀ (x : X) (z : Digest),
      FractionLE (fun y : Y => bridge.obs x y = some z) (1 / (Fintype.card Digest : ℝ)))
    (hExtract : ∀ (p : UTensorAns Fp3Model fslots slots width → Prop) (e : ℝ),
      FractionLE p e → FractionLE (fun y : Y => p (bridge.extractChal y)) e)
    (s₀ : Digest) (sys : System Goldilocks Digest) (B : Bounds)
    (hbl : sys.fri.logBlowup = 2) (hqn : 128 ≤ sys.fri.numQueries)
    (hqpow : sys.fri.queryPowBits = 20)
    (hpreH : ∀ ci, Nat.log2 (sys.circuits.getD ci default).preprocessedHeight ≤ 23)
    (hk : tensorNumChallenges (maxWidthBound sys 3) +
        tensorNumChallenges (9 * sys.circuits.size) ≤ 26)
    (hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain)
    (hmainW : ∀ c ∈ sys.circuits.toList, 0 < c.mainWidth)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    {N : ℕ} (hN : BoundsLE sys B N) (hNp : N < Goldilocks.order)
    (hC : 4 * 2 ^ 133 * (7 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 133 * (7 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 3)
    (hβ : 4 * 2 ^ 133 * (2 * rowItemBound B) ≤ 3 * Goldilocks.order ^ 3)
    (hγ : 4 * 2 ^ 133 * (2 * rowItemBound B * lenBound sys B) ≤ 3 * Goldilocks.order ^ 3)
    (hpin : 4 * 2 ^ 133 * (21 * B.rows) ≤ 3 * Goldilocks.order ^ 3)
    (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hcommit : sys.fri.commitPowBits ≤ width) (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : 32 ≤ width)
    {V : X → Y → QState W → QState W} (hV : ∀ x u, IsUnitary (V x u))
    (alg : QQueryAlgorithm (X × W) X Y)
    (hO : ∀ k, alg.oracleU k = compressedOracle V)
    {Q Nv : ℕ} (hQ : Q + Nv ≤ 2 ^ 64)
    (attempt : X × W → PAttemptPruned Goldilocks GoldilocksExt3 Digest)
    [DecidablePred (ForgePinnedWith bridge s₀ starkModel sys (553 / 1024) B false
      (BatchLogDegLE 23) attempt)] :
    measProb (ForgePinnedWith bridge s₀ starkModel sys (553 / 1024) B false
        (BatchLogDegLE 23) attempt) (runAlg alg (Q + Nv)) ≤
      ((Q + Nv : ℝ) / 2 ^ 64) ^ 2 :=
  qrom64_verifyBatchPinned_digest32_of_pinPcsStep bridge hObs hExtract s₀ starkModel sys
    (553 / 1024) B false (fun h => absurd h Bool.false_ne_true)
    (maxLogDegVariant sys B N 23) (pinPcsBinH sys 25 26 (553 / 1024))
    (sdoomedPinnedL_pinPcsBin_of_pinPcsBinH sys B N (553 / 1024) hbl hpreH hk)
    (BatchLogDegLE 23)
    (fun a _ hdeg hpre => maxLogDegVariant_dec0_of_batchLogDeg hN hNp a hdeg hpre)
    (maxLogDegVariant_shard_of_bounds hN hNp)
    hplain Fp3Model.two_ne_zero hmainW hfixed hheightOk
    (by norm_num) (by norm_num) (by rw [hbl]; norm_num) (L := 7) (by rw [hbl]; norm_num)
    (by positivity) hfslots
    (pinPcsStep_binH_v6_553_133 sys hbl hqn hqpow hfslots hslots hwidth hcommit hquery)
    (roundErrP_le_133 sys B 7 hC hZ hβ hγ (by rw [show Nat.choose 7 2 = 21 by decide]; exact hpin))
    (by positivity) le_rfl hV alg hO hQ attempt

/-- Strict sub-unit (`< 1`) decoded-key 64-bit QROM corollary for inner `v6`. -/
theorem qrom64_verifyBatchTensorPinned_v6_prod_sub_one
    (bridge : SpongeDbBridge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width X Y)
    (hObs : ∀ (x : X) (z : Digest),
      FractionLE (fun y : Y => bridge.obs x y = some z) (1 / (Fintype.card Digest : ℝ)))
    (hExtract : ∀ (p : UTensorAns Fp3Model fslots slots width → Prop) (e : ℝ),
      FractionLE p e → FractionLE (fun y : Y => p (bridge.extractChal y)) e)
    (s₀ : Digest) (sys : System Goldilocks Digest) (B : Bounds)
    (hbl : sys.fri.logBlowup = 2) (hqn : 128 ≤ sys.fri.numQueries)
    (hqpow : sys.fri.queryPowBits = 20)
    (hpreH : ∀ ci, Nat.log2 (sys.circuits.getD ci default).preprocessedHeight ≤ 23)
    (hk : tensorNumChallenges (maxWidthBound sys 3) +
        tensorNumChallenges (9 * sys.circuits.size) ≤ 26)
    (hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain)
    (hmainW : ∀ c ∈ sys.circuits.toList, 0 < c.mainWidth)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    {N : ℕ} (hN : BoundsLE sys B N) (hNp : N < Goldilocks.order)
    (hC : 4 * 2 ^ 133 * (7 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 133 * (7 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 3)
    (hβ : 4 * 2 ^ 133 * (2 * rowItemBound B) ≤ 3 * Goldilocks.order ^ 3)
    (hγ : 4 * 2 ^ 133 * (2 * rowItemBound B * lenBound sys B) ≤ 3 * Goldilocks.order ^ 3)
    (hpin : 4 * 2 ^ 133 * (21 * B.rows) ≤ 3 * Goldilocks.order ^ 3)
    (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hcommit : sys.fri.commitPowBits ≤ width) (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : 32 ≤ width)
    {V : X → Y → QState W → QState W} (hV : ∀ x u, IsUnitary (V x u))
    (alg : QQueryAlgorithm (X × W) X Y)
    (hO : ∀ k, alg.oracleU k = compressedOracle V)
    {Q Nv : ℕ} (hQ : Q + Nv ≤ 2 ^ 64)
    (attempt : X × W → PAttemptPruned Goldilocks GoldilocksExt3 Digest)
    [DecidablePred (ForgePinnedWith bridge s₀ starkModel sys (553 / 1024) B false
      (BatchLogDegLE 23) attempt)] :
    measProb (ForgePinnedWith bridge s₀ starkModel sys (553 / 1024) B false
        (BatchLogDegLE 23) attempt) (runAlg alg (Q + Nv)) < 1 :=
  qrom64_verifyBatchPinned_digest32_of_pinPcsStep_sub_one bridge hObs hExtract s₀ starkModel sys
    (553 / 1024) B false (fun h => absurd h Bool.false_ne_true)
    (maxLogDegVariant sys B N 23) (pinPcsBinH sys 25 26 (553 / 1024))
    (sdoomedPinnedL_pinPcsBin_of_pinPcsBinH sys B N (553 / 1024) hbl hpreH hk)
    (BatchLogDegLE 23)
    (fun a _ hdeg hpre => maxLogDegVariant_dec0_of_batchLogDeg hN hNp a hdeg hpre)
    (maxLogDegVariant_shard_of_bounds hN hNp)
    hplain Fp3Model.two_ne_zero hmainW hfixed hheightOk
    (by norm_num) (by norm_num) (by rw [hbl]; norm_num) (L := 7) (by rw [hbl]; norm_num)
    (by positivity) hfslots
    (pinPcsStep_binH_v6_553_133 sys hbl hqn hqpow hfslots hslots hwidth hcommit hquery)
    (roundErrP_le_133 sys B 7 hC hZ hβ hγ (by rw [show Nat.choose 7 2 = 21 by decide]; exact hpin))
    (by positivity) le_rfl hV alg hO hQ attempt

/-- Quadratic advantage decay (`≤ 1 / 2 ^ (2 * s)`) decoded-key 64-bit QROM corollary for inner `v6`. -/
theorem qrom64_verifyBatchTensorPinned_v6_prod_decay
    (bridge : SpongeDbBridge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width X Y)
    (hObs : ∀ (x : X) (z : Digest),
      FractionLE (fun y : Y => bridge.obs x y = some z) (1 / (Fintype.card Digest : ℝ)))
    (hExtract : ∀ (p : UTensorAns Fp3Model fslots slots width → Prop) (e : ℝ),
      FractionLE p e → FractionLE (fun y : Y => p (bridge.extractChal y)) e)
    (s₀ : Digest) (sys : System Goldilocks Digest) (B : Bounds)
    (hbl : sys.fri.logBlowup = 2) (hqn : 128 ≤ sys.fri.numQueries)
    (hqpow : sys.fri.queryPowBits = 20)
    (hpreH : ∀ ci, Nat.log2 (sys.circuits.getD ci default).preprocessedHeight ≤ 23)
    (hk : tensorNumChallenges (maxWidthBound sys 3) +
        tensorNumChallenges (9 * sys.circuits.size) ≤ 26)
    (hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain)
    (hmainW : ∀ c ∈ sys.circuits.toList, 0 < c.mainWidth)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    {N : ℕ} (hN : BoundsLE sys B N) (hNp : N < Goldilocks.order)
    (hC : 4 * 2 ^ 133 * (7 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 133 * (7 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 3)
    (hβ : 4 * 2 ^ 133 * (2 * rowItemBound B) ≤ 3 * Goldilocks.order ^ 3)
    (hγ : 4 * 2 ^ 133 * (2 * rowItemBound B * lenBound sys B) ≤ 3 * Goldilocks.order ^ 3)
    (hpin : 4 * 2 ^ 133 * (21 * B.rows) ≤ 3 * Goldilocks.order ^ 3)
    (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hcommit : sys.fri.commitPowBits ≤ width) (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : 32 ≤ width)
    {V : X → Y → QState W → QState W} (hV : ∀ x u, IsUnitary (V x u))
    (alg : QQueryAlgorithm (X × W) X Y)
    (hO : ∀ k, alg.oracleU k = compressedOracle V)
    {s Q Nv : ℕ} (hs : s ≤ 64) (hQ : Q + Nv ≤ 2 ^ (64 - s))
    (attempt : X × W → PAttemptPruned Goldilocks GoldilocksExt3 Digest)
    [DecidablePred (ForgePinnedWith bridge s₀ starkModel sys (553 / 1024) B false
      (BatchLogDegLE 23) attempt)] :
    measProb (ForgePinnedWith bridge s₀ starkModel sys (553 / 1024) B false
        (BatchLogDegLE 23) attempt) (runAlg alg (Q + Nv)) ≤
      1 / (2 : ℝ) ^ (2 * s) :=
  qrom64_verifyBatchPinned_digest32_of_pinPcsStep_decay bridge hObs hExtract s₀ starkModel sys
    (553 / 1024) B false (fun h => absurd h Bool.false_ne_true)
    (maxLogDegVariant sys B N 23) (pinPcsBinH sys 25 26 (553 / 1024))
    (sdoomedPinnedL_pinPcsBin_of_pinPcsBinH sys B N (553 / 1024) hbl hpreH hk)
    (BatchLogDegLE 23)
    (fun a _ hdeg hpre => maxLogDegVariant_dec0_of_batchLogDeg hN hNp a hdeg hpre)
    (maxLogDegVariant_shard_of_bounds hN hNp)
    hplain Fp3Model.two_ne_zero hmainW hfixed hheightOk
    (by norm_num) (by norm_num) (by rw [hbl]; norm_num) (L := 7) (by rw [hbl]; norm_num)
    (by positivity) hfslots
    (pinPcsStep_binH_v6_553_133 sys hbl hqn hqpow hfslots hslots hwidth hcommit hquery)
    (roundErrP_le_133 sys B 7 hC hZ hβ hγ (by rw [show Nat.choose 7 2 = 21 by decide]; exact hpin))
    (by positivity) le_rfl hV alg hO hs hQ attempt

/-- Checked decoded-key 64-bit QROM soundness for inner `v6` (discharges `hplain`, `hfixed`,
`hheightOk`, `hmainW`, `BoundsLE` directly from executable checks; arbitrary `sys.maxLogDegree`). -/
theorem qrom64_verifyBatchTensorPinned_v6_prod_checked
    (bridge : SpongeDbBridge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width X Y)
    (hObs : ∀ (x : X) (z : Digest),
      FractionLE (fun y : Y => bridge.obs x y = some z) (1 / (Fintype.card Digest : ℝ)))
    (hExtract : ∀ (p : UTensorAns Fp3Model fslots slots width → Prop) (e : ℝ),
      FractionLE p e → FractionLE (fun y : Y => p (bridge.extractChal y)) e)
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
    {V : X → Y → QState W → QState W} (hV : ∀ x u, IsUnitary (V x u))
    (alg : QQueryAlgorithm (X × W) X Y)
    (hO : ∀ k, alg.oracleU k = compressedOracle V)
    {Q Nv : ℕ} (hQ : Q + Nv ≤ 2 ^ 64)
    (attempt : X × W → PAttemptPruned Goldilocks GoldilocksExt3 Digest)
    [DecidablePred (ForgePinnedWith bridge s₀ starkModel sys (553 / 1024) B.toBounds false
      (BatchLogDegLE 23) attempt)] :
    measProb (ForgePinnedWith bridge s₀ starkModel sys (553 / 1024) B.toBounds false
        (BatchLogDegLE 23) attempt) (runAlg alg (Q + Nv)) ≤
      ((Q + Nv : ℝ) / 2 ^ 64) ^ 2 := by
  obtain ⟨hfixed, hheightOk, hplainArr⟩ := System.admissible_sound hadm
  have hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain :=
    fun c hc => hplainArr c (Array.mem_toList_iff.mp hc)
  have hmainW : ∀ c ∈ sys.circuits.toList, 0 < c.mainWidth :=
    Admissible.mainWidthOk_sound hmainOk
  obtain ⟨hc, hl, hs, hcl, hm, hlen⟩ := Admissible.le_boundsMax sys B
  have hN : BoundsLE sys B.toBounds (Admissible.boundsMax sys B) := ⟨hc, hl, hs, hcl, hm, hlen⟩
  exact qrom64_verifyBatchTensorPinned_v6_prod bridge hObs hExtract s₀ sys B.toBounds hbl hqn hqpow
    hpreH hk hplain hmainW hfixed hheightOk hN hNp hC hZ hβ hγ hpin hfslots hslots hcommit hquery
    hwidth hV alg hO hQ attempt

/-- **Unconditional 64-Bit Standard-QRO Soundness for Inner `v6` Binary-Arity
`verifyBatchTensorPinned`** — ZERO assumed `hAcc`, ZERO `sys.maxLogDegree ≤ 23` restriction
(admits real decoded production keys with `sys.maxLogDegree = 30`).

For any `Q`-query quantum adversary `advU` interacting with a uniform classical random oracle
`H : X → Y` via `permOracleV opY` (including `xorOracleV`), the uniform average probability that
`advU` outputs a covered attempt `a` (with active trace log-degrees `≤ 23`, verifier queries in
`encQuery`'s domain, and no valid classical witness `¬ BatchHasWitness starkModel sys a`) accepted
by CertiFRI's concrete executable verifier `batchPinnedPrunedSpongeAccepts` is at most
`((Q + Nv) / 2 ^ 64) ^ 2` for all `Q + Nv ≤ 2 ^ 64` (with `Nv ≥ B.shards * shardQueriesPinnedSponge sys B 32`). -/
theorem stdQro64_verifyBatchTensorPinned_v6_uncond [DecidableEq Y]
    (bridge : SpongeDbBridge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width X Y)
    (encQuery : SpongeQuery (SpongeStarkMsg Goldilocks GoldilocksExt3 Digest) Digest
      (HashQuery Fp3Model Digest) → Option X)
    (hEnc : ∀ q x, encQuery q = some x → bridge.decQuery x = some q)
    (hObs : ∀ (x : X) (z : Digest),
      FractionLE (fun y : Y => bridge.obs x y = some z) (1 / (Fintype.card Digest : ℝ)))
    (hObsSome : ∀ x y, (bridge.decQuery x).isSome → (bridge.obs x y).isSome)
    (hExtract : ∀ (p : UTensorAns Fp3Model fslots slots width → Prop) (e : ℝ),
      FractionLE p e → FractionLE (fun y : Y => p (bridge.extractChal y)) e)
    (s₀ : Digest) (sys : System Goldilocks Digest) (B : Bounds)
    (hbl : sys.fri.logBlowup = 2) (hqn : 128 ≤ sys.fri.numQueries)
    (hqpow : sys.fri.queryPowBits = 20)
    (hpreH : ∀ ci, Nat.log2 (sys.circuits.getD ci default).preprocessedHeight ≤ 23)
    (hk : tensorNumChallenges (maxWidthBound sys 3) +
        tensorNumChallenges (9 * sys.circuits.size) ≤ 26)
    (hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain)
    (hmainW : ∀ c ∈ sys.circuits.toList, 0 < c.mainWidth)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    {N : ℕ} (hN : BoundsLE sys B N) (hNp : N < Goldilocks.order)
    (hC : 4 * 2 ^ 133 * (7 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 133 * (7 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 3)
    (hβ : 4 * 2 ^ 133 * (2 * rowItemBound B) ≤ 3 * Goldilocks.order ^ 3)
    (hγ : 4 * 2 ^ 133 * (2 * rowItemBound B * lenBound sys B) ≤ 3 * Goldilocks.order ^ 3)
    (hpin : 4 * 2 ^ 133 * (21 * B.rows) ≤ 3 * Goldilocks.order ^ 3)
    (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hcommit : sys.fri.commitPowBits ≤ width) (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : 32 ≤ width)
    (opY : Y → Equiv.Perm Y) (y0 : Y) (hopY : ∀ u, opY u y0 = u)
    {advU : ℕ → QState (X × (Y × W_aux)) → QState (X × (Y × W_aux))}
    (hAdvU : ∀ k, IsUnitary (advU k))
    {ψ0 : QState (X × (Y × W_aux))} (hψ0 : IsUnitState ψ0)
    {Q Nv : ℕ} (hQ : Q + Nv ≤ 2 ^ 64)
    (hNv : B.shards * shardQueriesPinnedSponge sys B 32 ≤ Nv)
    (attempt : X × (Y × W_aux) → PAttemptPruned Goldilocks GoldilocksExt3 Digest)
    [∀ H, DecidablePred (fun a : X × (Y × W_aux) =>
      batchPinnedPrunedSpongeAccepts s₀ starkModel sys false (bridge.oracleOf encQuery H)
        (attempt a) = true ∧
      BatchCoveredPinned sys B (attempt a) ∧
      BatchLogDegLE 23 (attempt a) ∧
      CompInDomain encQuery (batchComp s₀ starkModel sys B false (attempt a))
        (bridge.oracleOf encQuery H) ∧
      ¬ BatchHasWitness starkModel sys (attempt a))] :
    (1 / (Fintype.card (X → Y) : ℝ)) *
      ∑ H : X → Y,
        measProb (fun a : X × (Y × W_aux) =>
          batchPinnedPrunedSpongeAccepts s₀ starkModel sys false (bridge.oracleOf encQuery H)
            (attempt a) = true ∧
          BatchCoveredPinned sys B (attempt a) ∧
          BatchLogDegLE 23 (attempt a) ∧
          CompInDomain encQuery (batchComp s₀ starkModel sys B false (attempt a))
            (bridge.oracleOf encQuery H) ∧
          ¬ BatchHasWitness starkModel sys (attempt a))
        (runWithOracle H advU (permOracleV opY) ψ0 Q) ≤
      ((Q + Nv : ℝ) / 2 ^ 64) ^ 2 :=
  stdQro64_verifyBatchPinned_digest32_uncond_of_pinPcsStep bridge encQuery hEnc hObs hObsSome
    hExtract s₀ starkModel sys (553 / 1024) B false (fun h => absurd h Bool.false_ne_true)
    (maxLogDegVariant sys B N 23) (pinPcsBinH sys 25 26 (553 / 1024))
    (sdoomedPinnedL_pinPcsBin_of_pinPcsBinH sys B N (553 / 1024) hbl hpreH hk)
    (BatchLogDegLE 23)
    (fun a _ hdeg hpre => maxLogDegVariant_dec0_of_batchLogDeg hN hNp a hdeg hpre)
    (maxLogDegVariant_shard_of_bounds hN hNp)
    hplain Fp3Model.two_ne_zero hmainW hfixed hheightOk
    (by norm_num) (by norm_num) (by rw [hbl]; norm_num) (L := 7) (by rw [hbl]; norm_num)
    (by positivity) hfslots
    (pinPcsStep_binH_v6_553_133 sys hbl hqn hqpow hfslots hslots hwidth hcommit hquery)
    (roundErrP_le_133 sys B 7 hC hZ hβ hγ (by rw [show Nat.choose 7 2 = 21 by decide]; exact hpin))
    (by positivity) le_rfl opY y0 hopY hAdvU hψ0 hQ hNv attempt
    (fun a => ¬ BatchHasWitness starkModel sys a)
    (fun l f a => batchViolatesPinnedJ_of_not_batchHasWitness s₀ starkModel sys (553 / 1024) l f a)

/-- Strict sub-unit (`< 1`) unconditional standard-QRO corollary for inner `v6` (`Q + Nv ≤ 2 ^ 64`). -/
theorem stdQro64_verifyBatchTensorPinned_v6_uncond_sub_one [DecidableEq Y]
    (bridge : SpongeDbBridge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width X Y)
    (encQuery : SpongeQuery (SpongeStarkMsg Goldilocks GoldilocksExt3 Digest) Digest
      (HashQuery Fp3Model Digest) → Option X)
    (hEnc : ∀ q x, encQuery q = some x → bridge.decQuery x = some q)
    (hObs : ∀ (x : X) (z : Digest),
      FractionLE (fun y : Y => bridge.obs x y = some z) (1 / (Fintype.card Digest : ℝ)))
    (hObsSome : ∀ x y, (bridge.decQuery x).isSome → (bridge.obs x y).isSome)
    (hExtract : ∀ (p : UTensorAns Fp3Model fslots slots width → Prop) (e : ℝ),
      FractionLE p e → FractionLE (fun y : Y => p (bridge.extractChal y)) e)
    (s₀ : Digest) (sys : System Goldilocks Digest) (B : Bounds)
    (hbl : sys.fri.logBlowup = 2) (hqn : 128 ≤ sys.fri.numQueries)
    (hqpow : sys.fri.queryPowBits = 20)
    (hpreH : ∀ ci, Nat.log2 (sys.circuits.getD ci default).preprocessedHeight ≤ 23)
    (hk : tensorNumChallenges (maxWidthBound sys 3) +
        tensorNumChallenges (9 * sys.circuits.size) ≤ 26)
    (hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain)
    (hmainW : ∀ c ∈ sys.circuits.toList, 0 < c.mainWidth)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    {N : ℕ} (hN : BoundsLE sys B N) (hNp : N < Goldilocks.order)
    (hC : 4 * 2 ^ 133 * (7 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 133 * (7 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 3)
    (hβ : 4 * 2 ^ 133 * (2 * rowItemBound B) ≤ 3 * Goldilocks.order ^ 3)
    (hγ : 4 * 2 ^ 133 * (2 * rowItemBound B * lenBound sys B) ≤ 3 * Goldilocks.order ^ 3)
    (hpin : 4 * 2 ^ 133 * (21 * B.rows) ≤ 3 * Goldilocks.order ^ 3)
    (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hcommit : sys.fri.commitPowBits ≤ width) (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : 32 ≤ width)
    (opY : Y → Equiv.Perm Y) (y0 : Y) (hopY : ∀ u, opY u y0 = u)
    {advU : ℕ → QState (X × (Y × W_aux)) → QState (X × (Y × W_aux))}
    (hAdvU : ∀ k, IsUnitary (advU k))
    {ψ0 : QState (X × (Y × W_aux))} (hψ0 : IsUnitState ψ0)
    {Q Nv : ℕ} (hQ : Q + Nv ≤ 2 ^ 64)
    (hNv : B.shards * shardQueriesPinnedSponge sys B 32 ≤ Nv)
    (attempt : X × (Y × W_aux) → PAttemptPruned Goldilocks GoldilocksExt3 Digest)
    [∀ H, DecidablePred (fun a : X × (Y × W_aux) =>
      batchPinnedPrunedSpongeAccepts s₀ starkModel sys false (bridge.oracleOf encQuery H)
        (attempt a) = true ∧
      BatchCoveredPinned sys B (attempt a) ∧
      BatchLogDegLE 23 (attempt a) ∧
      CompInDomain encQuery (batchComp s₀ starkModel sys B false (attempt a))
        (bridge.oracleOf encQuery H) ∧
      ¬ BatchHasWitness starkModel sys (attempt a))] :
    (1 / (Fintype.card (X → Y) : ℝ)) *
      ∑ H : X → Y,
        measProb (fun a : X × (Y × W_aux) =>
          batchPinnedPrunedSpongeAccepts s₀ starkModel sys false (bridge.oracleOf encQuery H)
            (attempt a) = true ∧
          BatchCoveredPinned sys B (attempt a) ∧
          BatchLogDegLE 23 (attempt a) ∧
          CompInDomain encQuery (batchComp s₀ starkModel sys B false (attempt a))
            (bridge.oracleOf encQuery H) ∧
          ¬ BatchHasWitness starkModel sys (attempt a))
        (runWithOracle H advU (permOracleV opY) ψ0 Q) < 1 :=
  stdQro64_verifyBatchPinned_digest32_uncond_of_pinPcsStep_sub_one bridge encQuery hEnc hObs
    hObsSome hExtract s₀ starkModel sys (553 / 1024) B false (fun h => absurd h Bool.false_ne_true)
    (maxLogDegVariant sys B N 23) (pinPcsBinH sys 25 26 (553 / 1024))
    (sdoomedPinnedL_pinPcsBin_of_pinPcsBinH sys B N (553 / 1024) hbl hpreH hk)
    (BatchLogDegLE 23)
    (fun a _ hdeg hpre => maxLogDegVariant_dec0_of_batchLogDeg hN hNp a hdeg hpre)
    (maxLogDegVariant_shard_of_bounds hN hNp)
    hplain Fp3Model.two_ne_zero hmainW hfixed hheightOk
    (by norm_num) (by norm_num) (by rw [hbl]; norm_num) (L := 7) (by rw [hbl]; norm_num)
    (by positivity) hfslots
    (pinPcsStep_binH_v6_553_133 sys hbl hqn hqpow hfslots hslots hwidth hcommit hquery)
    (roundErrP_le_133 sys B 7 hC hZ hβ hγ (by rw [show Nat.choose 7 2 = 21 by decide]; exact hpin))
    (by positivity) le_rfl opY y0 hopY hAdvU hψ0 hQ hNv attempt
    (fun a => ¬ BatchHasWitness starkModel sys a)
    (fun l f a => batchViolatesPinnedJ_of_not_batchHasWitness s₀ starkModel sys (553 / 1024) l f a)

/-- Quadratic advantage decay (`≤ 1 / 2 ^ (2 * s)`) unconditional standard-QRO corollary for inner `v6`. -/
theorem stdQro64_verifyBatchTensorPinned_v6_uncond_decay [DecidableEq Y]
    (bridge : SpongeDbBridge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width X Y)
    (encQuery : SpongeQuery (SpongeStarkMsg Goldilocks GoldilocksExt3 Digest) Digest
      (HashQuery Fp3Model Digest) → Option X)
    (hEnc : ∀ q x, encQuery q = some x → bridge.decQuery x = some q)
    (hObs : ∀ (x : X) (z : Digest),
      FractionLE (fun y : Y => bridge.obs x y = some z) (1 / (Fintype.card Digest : ℝ)))
    (hObsSome : ∀ x y, (bridge.decQuery x).isSome → (bridge.obs x y).isSome)
    (hExtract : ∀ (p : UTensorAns Fp3Model fslots slots width → Prop) (e : ℝ),
      FractionLE p e → FractionLE (fun y : Y => p (bridge.extractChal y)) e)
    (s₀ : Digest) (sys : System Goldilocks Digest) (B : Bounds)
    (hbl : sys.fri.logBlowup = 2) (hqn : 128 ≤ sys.fri.numQueries)
    (hqpow : sys.fri.queryPowBits = 20)
    (hpreH : ∀ ci, Nat.log2 (sys.circuits.getD ci default).preprocessedHeight ≤ 23)
    (hk : tensorNumChallenges (maxWidthBound sys 3) +
        tensorNumChallenges (9 * sys.circuits.size) ≤ 26)
    (hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain)
    (hmainW : ∀ c ∈ sys.circuits.toList, 0 < c.mainWidth)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    {N : ℕ} (hN : BoundsLE sys B N) (hNp : N < Goldilocks.order)
    (hC : 4 * 2 ^ 133 * (7 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 133 * (7 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 3)
    (hβ : 4 * 2 ^ 133 * (2 * rowItemBound B) ≤ 3 * Goldilocks.order ^ 3)
    (hγ : 4 * 2 ^ 133 * (2 * rowItemBound B * lenBound sys B) ≤ 3 * Goldilocks.order ^ 3)
    (hpin : 4 * 2 ^ 133 * (21 * B.rows) ≤ 3 * Goldilocks.order ^ 3)
    (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hcommit : sys.fri.commitPowBits ≤ width) (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : 32 ≤ width)
    (opY : Y → Equiv.Perm Y) (y0 : Y) (hopY : ∀ u, opY u y0 = u)
    {advU : ℕ → QState (X × (Y × W_aux)) → QState (X × (Y × W_aux))}
    (hAdvU : ∀ k, IsUnitary (advU k))
    {ψ0 : QState (X × (Y × W_aux))} (hψ0 : IsUnitState ψ0)
    {s Q Nv : ℕ} (hs : s ≤ 64) (hQ : Q + Nv ≤ 2 ^ (64 - s))
    (hNv : B.shards * shardQueriesPinnedSponge sys B 32 ≤ Nv)
    (attempt : X × (Y × W_aux) → PAttemptPruned Goldilocks GoldilocksExt3 Digest)
    [∀ H, DecidablePred (fun a : X × (Y × W_aux) =>
      batchPinnedPrunedSpongeAccepts s₀ starkModel sys false (bridge.oracleOf encQuery H)
        (attempt a) = true ∧
      BatchCoveredPinned sys B (attempt a) ∧
      BatchLogDegLE 23 (attempt a) ∧
      CompInDomain encQuery (batchComp s₀ starkModel sys B false (attempt a))
        (bridge.oracleOf encQuery H) ∧
      ¬ BatchHasWitness starkModel sys (attempt a))] :
    (1 / (Fintype.card (X → Y) : ℝ)) *
      ∑ H : X → Y,
        measProb (fun a : X × (Y × W_aux) =>
          batchPinnedPrunedSpongeAccepts s₀ starkModel sys false (bridge.oracleOf encQuery H)
            (attempt a) = true ∧
          BatchCoveredPinned sys B (attempt a) ∧
          BatchLogDegLE 23 (attempt a) ∧
          CompInDomain encQuery (batchComp s₀ starkModel sys B false (attempt a))
            (bridge.oracleOf encQuery H) ∧
          ¬ BatchHasWitness starkModel sys (attempt a))
        (runWithOracle H advU (permOracleV opY) ψ0 Q) ≤
      1 / (2 : ℝ) ^ (2 * s) :=
  stdQro64_verifyBatchPinned_digest32_uncond_of_pinPcsStep_decay bridge encQuery hEnc hObs hObsSome
    hExtract s₀ starkModel sys (553 / 1024) B false (fun h => absurd h Bool.false_ne_true)
    (maxLogDegVariant sys B N 23) (pinPcsBinH sys 25 26 (553 / 1024))
    (sdoomedPinnedL_pinPcsBin_of_pinPcsBinH sys B N (553 / 1024) hbl hpreH hk)
    (BatchLogDegLE 23)
    (fun a _ hdeg hpre => maxLogDegVariant_dec0_of_batchLogDeg hN hNp a hdeg hpre)
    (maxLogDegVariant_shard_of_bounds hN hNp)
    hplain Fp3Model.two_ne_zero hmainW hfixed hheightOk
    (by norm_num) (by norm_num) (by rw [hbl]; norm_num) (L := 7) (by rw [hbl]; norm_num)
    (by positivity) hfslots
    (pinPcsStep_binH_v6_553_133 sys hbl hqn hqpow hfslots hslots hwidth hcommit hquery)
    (roundErrP_le_133 sys B 7 hC hZ hβ hγ (by rw [show Nat.choose 7 2 = 21 by decide]; exact hpin))
    (by positivity) le_rfl opY y0 hopY hAdvU hψ0 hs hQ hNv attempt
    (fun a => ¬ BatchHasWitness starkModel sys a)
    (fun l f a => batchViolatesPinnedJ_of_not_batchHasWitness s₀ starkModel sys (553 / 1024) l f a)

/-- Checked unconditional 64-bit standard-QRO soundness for inner `v6` (discharges `hplain`,
`hfixed`, `hheightOk`, `hmainW`, `BoundsLE` from executable checks; zero `hAcc`; arbitrary
`sys.maxLogDegree`). -/
theorem stdQro64_verifyBatchTensorPinned_v6_uncond_checked [DecidableEq Y]
    (bridge : SpongeDbBridge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width X Y)
    (encQuery : SpongeQuery (SpongeStarkMsg Goldilocks GoldilocksExt3 Digest) Digest
      (HashQuery Fp3Model Digest) → Option X)
    (hEnc : ∀ q x, encQuery q = some x → bridge.decQuery x = some q)
    (hObs : ∀ (x : X) (z : Digest),
      FractionLE (fun y : Y => bridge.obs x y = some z) (1 / (Fintype.card Digest : ℝ)))
    (hObsSome : ∀ x y, (bridge.decQuery x).isSome → (bridge.obs x y).isSome)
    (hExtract : ∀ (p : UTensorAns Fp3Model fslots slots width → Prop) (e : ℝ),
      FractionLE p e → FractionLE (fun y : Y => p (bridge.extractChal y)) e)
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
    (opY : Y → Equiv.Perm Y) (y0 : Y) (hopY : ∀ u, opY u y0 = u)
    {advU : ℕ → QState (X × (Y × W_aux)) → QState (X × (Y × W_aux))}
    (hAdvU : ∀ k, IsUnitary (advU k))
    {ψ0 : QState (X × (Y × W_aux))} (hψ0 : IsUnitState ψ0)
    {Q Nv : ℕ} (hQ : Q + Nv ≤ 2 ^ 64)
    (hNv : B.toBounds.shards * shardQueriesPinnedSponge sys B.toBounds 32 ≤ Nv)
    (attempt : X × (Y × W_aux) → PAttemptPruned Goldilocks GoldilocksExt3 Digest)
    [∀ H, DecidablePred (fun a : X × (Y × W_aux) =>
      batchPinnedPrunedSpongeAccepts s₀ starkModel sys false (bridge.oracleOf encQuery H)
        (attempt a) = true ∧
      BatchCoveredPinned sys B.toBounds (attempt a) ∧
      BatchLogDegLE 23 (attempt a) ∧
      CompInDomain encQuery (batchComp s₀ starkModel sys B.toBounds false (attempt a))
        (bridge.oracleOf encQuery H) ∧
      ¬ BatchHasWitness starkModel sys (attempt a))] :
    (1 / (Fintype.card (X → Y) : ℝ)) *
      ∑ H : X → Y,
        measProb (fun a : X × (Y × W_aux) =>
          batchPinnedPrunedSpongeAccepts s₀ starkModel sys false (bridge.oracleOf encQuery H)
            (attempt a) = true ∧
          BatchCoveredPinned sys B.toBounds (attempt a) ∧
          BatchLogDegLE 23 (attempt a) ∧
          CompInDomain encQuery (batchComp s₀ starkModel sys B.toBounds false (attempt a))
            (bridge.oracleOf encQuery H) ∧
          ¬ BatchHasWitness starkModel sys (attempt a))
        (runWithOracle H advU (permOracleV opY) ψ0 Q) ≤
      ((Q + Nv : ℝ) / 2 ^ 64) ^ 2 := by
  obtain ⟨hfixed, hheightOk, hplainArr⟩ := System.admissible_sound hadm
  have hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain :=
    fun c hc => hplainArr c (Array.mem_toList_iff.mp hc)
  have hmainW : ∀ c ∈ sys.circuits.toList, 0 < c.mainWidth :=
    Admissible.mainWidthOk_sound hmainOk
  obtain ⟨hc, hl, hs, hcl, hm, hlen⟩ := Admissible.le_boundsMax sys B
  have hN : BoundsLE sys B.toBounds (Admissible.boundsMax sys B) := ⟨hc, hl, hs, hcl, hm, hlen⟩
  exact stdQro64_verifyBatchTensorPinned_v6_uncond bridge encQuery hEnc hObs hObsSome hExtract
    s₀ sys B.toBounds hbl hqn hqpow hpreH hk hplain hmainW hfixed hheightOk hN hNp hC hZ hβ hγ
    hpin hfslots hslots hcommit hquery hwidth opY y0 hopY hAdvU hψ0 hQ hNv attempt

end V6BinaryProdUncond64

/-! ### 3B. Endpoint 1 `compact400KBBalanced` — Decoded Production Keys (`maxLogDegree` Arbitrary,
No Static `hk`) & Unconditional Standard-QRO (`θ = 289 / 1024`, `L = 13`, `Dmax = 23`, `Kmax = 32`) -/

section Ep1BalancedProdUncond64

variable {fslots slots width : ℕ}
  {W W_aux X Y : Type} [Fintype W] [Fintype W_aux] [Fintype X] [DecidableEq X]
  [Fintype Y] [Nonempty Y]

/-- **Decoded-key 64-bit QROM soundness for Endpoint 1 `compact400KBBalanced`** for ANY
`sys.maxLogDegree` (including real decoded EP1 keys with `sys.maxLogDegree = 28`) and ZERO static
`hk` hypothesis (`kCol + kOpen ≤ 32` is enforced automatically via `SupportedP.cap`). -/
theorem qrom64_verifyBatchTensorMultiArityPinned_ep1_prod
    (bridge : SpongeDbBridge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width X Y)
    (hObs : ∀ (x : X) (z : Digest),
      FractionLE (fun y : Y => bridge.obs x y = some z) (1 / (Fintype.card Digest : ℝ)))
    (hExtract : ∀ (p : UTensorAns Fp3Model fslots slots width → Prop) (e : ℝ),
      FractionLE p e → FractionLE (fun y : Y => p (bridge.extractChal y)) e)
    (s₀ : Digest) (sys : System Goldilocks Digest) (B : Bounds)
    (hfri : sys.fri = FriParams.compact400KBBalanced)
    (hpreH : ∀ ci, Nat.log2 (sys.circuits.getD ci default).preprocessedHeight ≤ 23)
    (hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain)
    (hmainW : ∀ c ∈ sys.circuits.toList, 0 < c.mainWidth)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    {N : ℕ} (hN : BoundsLE sys B N) (hNp : N < Goldilocks.order)
    (hC : 4 * 2 ^ 133 * (13 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 133 * (13 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 3)
    (hβ : 4 * 2 ^ 133 * (2 * rowItemBound B) ≤ 3 * Goldilocks.order ^ 3)
    (hγ : 4 * 2 ^ 133 * (2 * rowItemBound B * lenBound sys B) ≤ 3 * Goldilocks.order ^ 3)
    (hpin : 4 * 2 ^ 133 * (78 * B.rows) ≤ 3 * Goldilocks.order ^ 3)
    (hfslots : 32 ≤ fslots) (hslots : 59 ≤ slots) (hwidth : 32 ≤ width)
    {V : X → Y → QState W → QState W} (hV : ∀ x u, IsUnitary (V x u))
    (alg : QQueryAlgorithm (X × W) X Y)
    (hO : ∀ k, alg.oracleU k = compressedOracle V)
    {Q Nv : ℕ} (hQ : Q + Nv ≤ 2 ^ 64)
    (attempt : X × W → PAttemptPruned Goldilocks GoldilocksExt3 Digest)
    [DecidablePred (ForgePinnedWith bridge s₀ starkModel sys (289 / 1024) B true
      (BatchLogDegLE 23) attempt)] :
    measProb (ForgePinnedWith bridge s₀ starkModel sys (289 / 1024) B true
        (BatchLogDegLE 23) attempt) (runAlg alg (Q + Nv)) ≤
      ((Q + Nv : ℝ) / 2 ^ 64) ^ 2 := by
  have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
  have hlb : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
  have h27 : 23 + sys.fri.logBlowup = 27 := by rw [hlb]
  exact qrom64_verifyBatchPinned_digest32_of_pinPcsStep bridge hObs hExtract s₀ starkModel sys
    (289 / 1024) B true (fun _ => hcap)
    (maxLogDegVariant sys B N 23) (pinPcsMultiH sys 27 32 (289 / 1024))
    (fun msgs chals h => sdoomedPinnedL_pinPcsMulti_of_pinPcsMultiH_k32 sys B N 23 (289 / 1024)
      hpreH msgs chals (by rw [h27]; exact h))
    (BatchLogDegLE 23)
    (fun a _ hdeg hpre => maxLogDegVariant_dec0_of_batchLogDeg hN hNp a hdeg hpre)
    (maxLogDegVariant_shard_of_bounds hN hNp)
    hplain Fp3Model.two_ne_zero hmainW hfixed hheightOk
    (by norm_num) (by norm_num) (by rw [hlb]; norm_num) (L := 13) (by rw [hlb]; norm_num)
    (by positivity) hfslots
    (pinPcsStep_multiH_ep1Balanced_289_133_k sys hfri le_rfl hfslots hslots hwidth)
    (roundErrP_ep1_le_133 sys B hC hZ hβ hγ hpin) (by positivity) le_rfl hV alg hO hQ attempt

/-- Strict sub-unit (`< 1`) decoded-key 64-bit QROM corollary for Endpoint 1 `compact400KBBalanced`. -/
theorem qrom64_verifyBatchTensorMultiArityPinned_ep1_prod_sub_one
    (bridge : SpongeDbBridge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width X Y)
    (hObs : ∀ (x : X) (z : Digest),
      FractionLE (fun y : Y => bridge.obs x y = some z) (1 / (Fintype.card Digest : ℝ)))
    (hExtract : ∀ (p : UTensorAns Fp3Model fslots slots width → Prop) (e : ℝ),
      FractionLE p e → FractionLE (fun y : Y => p (bridge.extractChal y)) e)
    (s₀ : Digest) (sys : System Goldilocks Digest) (B : Bounds)
    (hfri : sys.fri = FriParams.compact400KBBalanced)
    (hpreH : ∀ ci, Nat.log2 (sys.circuits.getD ci default).preprocessedHeight ≤ 23)
    (hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain)
    (hmainW : ∀ c ∈ sys.circuits.toList, 0 < c.mainWidth)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    {N : ℕ} (hN : BoundsLE sys B N) (hNp : N < Goldilocks.order)
    (hC : 4 * 2 ^ 133 * (13 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 133 * (13 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 3)
    (hβ : 4 * 2 ^ 133 * (2 * rowItemBound B) ≤ 3 * Goldilocks.order ^ 3)
    (hγ : 4 * 2 ^ 133 * (2 * rowItemBound B * lenBound sys B) ≤ 3 * Goldilocks.order ^ 3)
    (hpin : 4 * 2 ^ 133 * (78 * B.rows) ≤ 3 * Goldilocks.order ^ 3)
    (hfslots : 32 ≤ fslots) (hslots : 59 ≤ slots) (hwidth : 32 ≤ width)
    {V : X → Y → QState W → QState W} (hV : ∀ x u, IsUnitary (V x u))
    (alg : QQueryAlgorithm (X × W) X Y)
    (hO : ∀ k, alg.oracleU k = compressedOracle V)
    {Q Nv : ℕ} (hQ : Q + Nv ≤ 2 ^ 64)
    (attempt : X × W → PAttemptPruned Goldilocks GoldilocksExt3 Digest)
    [DecidablePred (ForgePinnedWith bridge s₀ starkModel sys (289 / 1024) B true
      (BatchLogDegLE 23) attempt)] :
    measProb (ForgePinnedWith bridge s₀ starkModel sys (289 / 1024) B true
        (BatchLogDegLE 23) attempt) (runAlg alg (Q + Nv)) < 1 := by
  have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
  have hlb : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
  have h27 : 23 + sys.fri.logBlowup = 27 := by rw [hlb]
  exact qrom64_verifyBatchPinned_digest32_of_pinPcsStep_sub_one bridge hObs hExtract s₀ starkModel
    sys (289 / 1024) B true (fun _ => hcap)
    (maxLogDegVariant sys B N 23) (pinPcsMultiH sys 27 32 (289 / 1024))
    (fun msgs chals h => sdoomedPinnedL_pinPcsMulti_of_pinPcsMultiH_k32 sys B N 23 (289 / 1024)
      hpreH msgs chals (by rw [h27]; exact h))
    (BatchLogDegLE 23)
    (fun a _ hdeg hpre => maxLogDegVariant_dec0_of_batchLogDeg hN hNp a hdeg hpre)
    (maxLogDegVariant_shard_of_bounds hN hNp)
    hplain Fp3Model.two_ne_zero hmainW hfixed hheightOk
    (by norm_num) (by norm_num) (by rw [hlb]; norm_num) (L := 13) (by rw [hlb]; norm_num)
    (by positivity) hfslots
    (pinPcsStep_multiH_ep1Balanced_289_133_k sys hfri le_rfl hfslots hslots hwidth)
    (roundErrP_ep1_le_133 sys B hC hZ hβ hγ hpin) (by positivity) le_rfl hV alg hO hQ attempt

/-- Quadratic advantage decay (`≤ 1 / 2 ^ (2 * s)`) decoded-key 64-bit QROM corollary for
Endpoint 1 `compact400KBBalanced`. -/
theorem qrom64_verifyBatchTensorMultiArityPinned_ep1_prod_decay
    (bridge : SpongeDbBridge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width X Y)
    (hObs : ∀ (x : X) (z : Digest),
      FractionLE (fun y : Y => bridge.obs x y = some z) (1 / (Fintype.card Digest : ℝ)))
    (hExtract : ∀ (p : UTensorAns Fp3Model fslots slots width → Prop) (e : ℝ),
      FractionLE p e → FractionLE (fun y : Y => p (bridge.extractChal y)) e)
    (s₀ : Digest) (sys : System Goldilocks Digest) (B : Bounds)
    (hfri : sys.fri = FriParams.compact400KBBalanced)
    (hpreH : ∀ ci, Nat.log2 (sys.circuits.getD ci default).preprocessedHeight ≤ 23)
    (hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain)
    (hmainW : ∀ c ∈ sys.circuits.toList, 0 < c.mainWidth)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    {N : ℕ} (hN : BoundsLE sys B N) (hNp : N < Goldilocks.order)
    (hC : 4 * 2 ^ 133 * (13 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 133 * (13 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 3)
    (hβ : 4 * 2 ^ 133 * (2 * rowItemBound B) ≤ 3 * Goldilocks.order ^ 3)
    (hγ : 4 * 2 ^ 133 * (2 * rowItemBound B * lenBound sys B) ≤ 3 * Goldilocks.order ^ 3)
    (hpin : 4 * 2 ^ 133 * (78 * B.rows) ≤ 3 * Goldilocks.order ^ 3)
    (hfslots : 32 ≤ fslots) (hslots : 59 ≤ slots) (hwidth : 32 ≤ width)
    {V : X → Y → QState W → QState W} (hV : ∀ x u, IsUnitary (V x u))
    (alg : QQueryAlgorithm (X × W) X Y)
    (hO : ∀ k, alg.oracleU k = compressedOracle V)
    {s Q Nv : ℕ} (hs : s ≤ 64) (hQ : Q + Nv ≤ 2 ^ (64 - s))
    (attempt : X × W → PAttemptPruned Goldilocks GoldilocksExt3 Digest)
    [DecidablePred (ForgePinnedWith bridge s₀ starkModel sys (289 / 1024) B true
      (BatchLogDegLE 23) attempt)] :
    measProb (ForgePinnedWith bridge s₀ starkModel sys (289 / 1024) B true
        (BatchLogDegLE 23) attempt) (runAlg alg (Q + Nv)) ≤
      1 / (2 : ℝ) ^ (2 * s) := by
  have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
  have hlb : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
  have h27 : 23 + sys.fri.logBlowup = 27 := by rw [hlb]
  exact qrom64_verifyBatchPinned_digest32_of_pinPcsStep_decay bridge hObs hExtract s₀ starkModel
    sys (289 / 1024) B true (fun _ => hcap)
    (maxLogDegVariant sys B N 23) (pinPcsMultiH sys 27 32 (289 / 1024))
    (fun msgs chals h => sdoomedPinnedL_pinPcsMulti_of_pinPcsMultiH_k32 sys B N 23 (289 / 1024)
      hpreH msgs chals (by rw [h27]; exact h))
    (BatchLogDegLE 23)
    (fun a _ hdeg hpre => maxLogDegVariant_dec0_of_batchLogDeg hN hNp a hdeg hpre)
    (maxLogDegVariant_shard_of_bounds hN hNp)
    hplain Fp3Model.two_ne_zero hmainW hfixed hheightOk
    (by norm_num) (by norm_num) (by rw [hlb]; norm_num) (L := 13) (by rw [hlb]; norm_num)
    (by positivity) hfslots
    (pinPcsStep_multiH_ep1Balanced_289_133_k sys hfri le_rfl hfslots hslots hwidth)
    (roundErrP_ep1_le_133 sys B hC hZ hβ hγ hpin) (by positivity) le_rfl hV alg hO hs hQ attempt

/-- Checked decoded-key 64-bit QROM soundness for Endpoint 1 `compact400KBBalanced` (no static `hk`,
arbitrary `sys.maxLogDegree`). -/
theorem qrom64_verifyBatchTensorMultiArityPinned_ep1_prod_checked
    (bridge : SpongeDbBridge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width X Y)
    (hObs : ∀ (x : X) (z : Digest),
      FractionLE (fun y : Y => bridge.obs x y = some z) (1 / (Fintype.card Digest : ℝ)))
    (hExtract : ∀ (p : UTensorAns Fp3Model fslots slots width → Prop) (e : ℝ),
      FractionLE p e → FractionLE (fun y : Y => p (bridge.extractChal y)) e)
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
    {V : X → Y → QState W → QState W} (hV : ∀ x u, IsUnitary (V x u))
    (alg : QQueryAlgorithm (X × W) X Y)
    (hO : ∀ k, alg.oracleU k = compressedOracle V)
    {Q Nv : ℕ} (hQ : Q + Nv ≤ 2 ^ 64)
    (attempt : X × W → PAttemptPruned Goldilocks GoldilocksExt3 Digest)
    [DecidablePred (ForgePinnedWith bridge s₀ starkModel sys (289 / 1024) B.toBounds true
      (BatchLogDegLE 23) attempt)] :
    measProb (ForgePinnedWith bridge s₀ starkModel sys (289 / 1024) B.toBounds true
        (BatchLogDegLE 23) attempt) (runAlg alg (Q + Nv)) ≤
      ((Q + Nv : ℝ) / 2 ^ 64) ^ 2 := by
  obtain ⟨hfixed, hheightOk, hplainArr⟩ := System.admissible_sound hadm
  have hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain :=
    fun c hc => hplainArr c (Array.mem_toList_iff.mp hc)
  have hmainW : ∀ c ∈ sys.circuits.toList, 0 < c.mainWidth :=
    Admissible.mainWidthOk_sound hmainOk
  obtain ⟨hc, hl, hs, hcl, hm, hlen⟩ := Admissible.le_boundsMax sys B
  have hN : BoundsLE sys B.toBounds (Admissible.boundsMax sys B) := ⟨hc, hl, hs, hcl, hm, hlen⟩
  exact qrom64_verifyBatchTensorMultiArityPinned_ep1_prod bridge hObs hExtract s₀ sys B.toBounds
    hfri hpreH hplain hmainW hfixed hheightOk hN hNp hC hZ hβ hγ hpin hfslots hslots hwidth
    hV alg hO hQ attempt

/-- **Unconditional 64-Bit Standard-QRO Soundness for Endpoint 1 `compact400KBBalanced`** —
ZERO assumed `hAcc`, ZERO `sys.maxLogDegree ≤ 23` restriction (admits real decoded EP1 keys with
`sys.maxLogDegree = 28`), and ZERO static `hk` hypothesis. -/
theorem stdQro64_verifyBatchTensorMultiArityPinned_ep1_uncond [DecidableEq Y]
    (bridge : SpongeDbBridge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width X Y)
    (encQuery : SpongeQuery (SpongeStarkMsg Goldilocks GoldilocksExt3 Digest) Digest
      (HashQuery Fp3Model Digest) → Option X)
    (hEnc : ∀ q x, encQuery q = some x → bridge.decQuery x = some q)
    (hObs : ∀ (x : X) (z : Digest),
      FractionLE (fun y : Y => bridge.obs x y = some z) (1 / (Fintype.card Digest : ℝ)))
    (hObsSome : ∀ x y, (bridge.decQuery x).isSome → (bridge.obs x y).isSome)
    (hExtract : ∀ (p : UTensorAns Fp3Model fslots slots width → Prop) (e : ℝ),
      FractionLE p e → FractionLE (fun y : Y => p (bridge.extractChal y)) e)
    (s₀ : Digest) (sys : System Goldilocks Digest) (B : Bounds)
    (hfri : sys.fri = FriParams.compact400KBBalanced)
    (hpreH : ∀ ci, Nat.log2 (sys.circuits.getD ci default).preprocessedHeight ≤ 23)
    (hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain)
    (hmainW : ∀ c ∈ sys.circuits.toList, 0 < c.mainWidth)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    {N : ℕ} (hN : BoundsLE sys B N) (hNp : N < Goldilocks.order)
    (hC : 4 * 2 ^ 133 * (13 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 133 * (13 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 3)
    (hβ : 4 * 2 ^ 133 * (2 * rowItemBound B) ≤ 3 * Goldilocks.order ^ 3)
    (hγ : 4 * 2 ^ 133 * (2 * rowItemBound B * lenBound sys B) ≤ 3 * Goldilocks.order ^ 3)
    (hpin : 4 * 2 ^ 133 * (78 * B.rows) ≤ 3 * Goldilocks.order ^ 3)
    (hfslots : 32 ≤ fslots) (hslots : 59 ≤ slots) (hwidth : 32 ≤ width)
    (opY : Y → Equiv.Perm Y) (y0 : Y) (hopY : ∀ u, opY u y0 = u)
    {advU : ℕ → QState (X × (Y × W_aux)) → QState (X × (Y × W_aux))}
    (hAdvU : ∀ k, IsUnitary (advU k))
    {ψ0 : QState (X × (Y × W_aux))} (hψ0 : IsUnitState ψ0)
    {Q Nv : ℕ} (hQ : Q + Nv ≤ 2 ^ 64)
    (hNv : B.shards * shardQueriesPinnedSponge sys B 32 ≤ Nv)
    (attempt : X × (Y × W_aux) → PAttemptPruned Goldilocks GoldilocksExt3 Digest)
    [∀ H, DecidablePred (fun a : X × (Y × W_aux) =>
      batchPinnedPrunedSpongeAccepts s₀ starkModel sys true (bridge.oracleOf encQuery H)
        (attempt a) = true ∧
      BatchCoveredPinned sys B (attempt a) ∧
      BatchLogDegLE 23 (attempt a) ∧
      CompInDomain encQuery (batchComp s₀ starkModel sys B true (attempt a))
        (bridge.oracleOf encQuery H) ∧
      ¬ BatchHasWitness starkModel sys (attempt a))] :
    (1 / (Fintype.card (X → Y) : ℝ)) *
      ∑ H : X → Y,
        measProb (fun a : X × (Y × W_aux) =>
          batchPinnedPrunedSpongeAccepts s₀ starkModel sys true (bridge.oracleOf encQuery H)
            (attempt a) = true ∧
          BatchCoveredPinned sys B (attempt a) ∧
          BatchLogDegLE 23 (attempt a) ∧
          CompInDomain encQuery (batchComp s₀ starkModel sys B true (attempt a))
            (bridge.oracleOf encQuery H) ∧
          ¬ BatchHasWitness starkModel sys (attempt a))
        (runWithOracle H advU (permOracleV opY) ψ0 Q) ≤
      ((Q + Nv : ℝ) / 2 ^ 64) ^ 2 := by
  have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
  have hlb : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
  have h27 : 23 + sys.fri.logBlowup = 27 := by rw [hlb]
  exact stdQro64_verifyBatchPinned_digest32_uncond_of_pinPcsStep bridge encQuery hEnc hObs hObsSome
    hExtract s₀ starkModel sys (289 / 1024) B true (fun _ => hcap)
    (maxLogDegVariant sys B N 23) (pinPcsMultiH sys 27 32 (289 / 1024))
    (fun msgs chals h => sdoomedPinnedL_pinPcsMulti_of_pinPcsMultiH_k32 sys B N 23 (289 / 1024)
      hpreH msgs chals (by rw [h27]; exact h))
    (BatchLogDegLE 23)
    (fun a _ hdeg hpre => maxLogDegVariant_dec0_of_batchLogDeg hN hNp a hdeg hpre)
    (maxLogDegVariant_shard_of_bounds hN hNp)
    hplain Fp3Model.two_ne_zero hmainW hfixed hheightOk
    (by norm_num) (by norm_num) (by rw [hlb]; norm_num) (L := 13) (by rw [hlb]; norm_num)
    (by positivity) hfslots
    (pinPcsStep_multiH_ep1Balanced_289_133_k sys hfri le_rfl hfslots hslots hwidth)
    (roundErrP_ep1_le_133 sys B hC hZ hβ hγ hpin) (by positivity) le_rfl
    opY y0 hopY hAdvU hψ0 hQ hNv attempt
    (fun a => ¬ BatchHasWitness starkModel sys a)
    (fun l f a => batchViolatesPinnedJ_of_not_batchHasWitness s₀ starkModel sys (289 / 1024) l f a)

/-- Strict sub-unit (`< 1`) unconditional standard-QRO corollary for Endpoint 1
`compact400KBBalanced` (`Q + Nv ≤ 2 ^ 64`). -/
theorem stdQro64_verifyBatchTensorMultiArityPinned_ep1_uncond_sub_one [DecidableEq Y]
    (bridge : SpongeDbBridge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width X Y)
    (encQuery : SpongeQuery (SpongeStarkMsg Goldilocks GoldilocksExt3 Digest) Digest
      (HashQuery Fp3Model Digest) → Option X)
    (hEnc : ∀ q x, encQuery q = some x → bridge.decQuery x = some q)
    (hObs : ∀ (x : X) (z : Digest),
      FractionLE (fun y : Y => bridge.obs x y = some z) (1 / (Fintype.card Digest : ℝ)))
    (hObsSome : ∀ x y, (bridge.decQuery x).isSome → (bridge.obs x y).isSome)
    (hExtract : ∀ (p : UTensorAns Fp3Model fslots slots width → Prop) (e : ℝ),
      FractionLE p e → FractionLE (fun y : Y => p (bridge.extractChal y)) e)
    (s₀ : Digest) (sys : System Goldilocks Digest) (B : Bounds)
    (hfri : sys.fri = FriParams.compact400KBBalanced)
    (hpreH : ∀ ci, Nat.log2 (sys.circuits.getD ci default).preprocessedHeight ≤ 23)
    (hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain)
    (hmainW : ∀ c ∈ sys.circuits.toList, 0 < c.mainWidth)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    {N : ℕ} (hN : BoundsLE sys B N) (hNp : N < Goldilocks.order)
    (hC : 4 * 2 ^ 133 * (13 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 133 * (13 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 3)
    (hβ : 4 * 2 ^ 133 * (2 * rowItemBound B) ≤ 3 * Goldilocks.order ^ 3)
    (hγ : 4 * 2 ^ 133 * (2 * rowItemBound B * lenBound sys B) ≤ 3 * Goldilocks.order ^ 3)
    (hpin : 4 * 2 ^ 133 * (78 * B.rows) ≤ 3 * Goldilocks.order ^ 3)
    (hfslots : 32 ≤ fslots) (hslots : 59 ≤ slots) (hwidth : 32 ≤ width)
    (opY : Y → Equiv.Perm Y) (y0 : Y) (hopY : ∀ u, opY u y0 = u)
    {advU : ℕ → QState (X × (Y × W_aux)) → QState (X × (Y × W_aux))}
    (hAdvU : ∀ k, IsUnitary (advU k))
    {ψ0 : QState (X × (Y × W_aux))} (hψ0 : IsUnitState ψ0)
    {Q Nv : ℕ} (hQ : Q + Nv ≤ 2 ^ 64)
    (hNv : B.shards * shardQueriesPinnedSponge sys B 32 ≤ Nv)
    (attempt : X × (Y × W_aux) → PAttemptPruned Goldilocks GoldilocksExt3 Digest)
    [∀ H, DecidablePred (fun a : X × (Y × W_aux) =>
      batchPinnedPrunedSpongeAccepts s₀ starkModel sys true (bridge.oracleOf encQuery H)
        (attempt a) = true ∧
      BatchCoveredPinned sys B (attempt a) ∧
      BatchLogDegLE 23 (attempt a) ∧
      CompInDomain encQuery (batchComp s₀ starkModel sys B true (attempt a))
        (bridge.oracleOf encQuery H) ∧
      ¬ BatchHasWitness starkModel sys (attempt a))] :
    (1 / (Fintype.card (X → Y) : ℝ)) *
      ∑ H : X → Y,
        measProb (fun a : X × (Y × W_aux) =>
          batchPinnedPrunedSpongeAccepts s₀ starkModel sys true (bridge.oracleOf encQuery H)
            (attempt a) = true ∧
          BatchCoveredPinned sys B (attempt a) ∧
          BatchLogDegLE 23 (attempt a) ∧
          CompInDomain encQuery (batchComp s₀ starkModel sys B true (attempt a))
            (bridge.oracleOf encQuery H) ∧
          ¬ BatchHasWitness starkModel sys (attempt a))
        (runWithOracle H advU (permOracleV opY) ψ0 Q) < 1 := by
  have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
  have hlb : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
  have h27 : 23 + sys.fri.logBlowup = 27 := by rw [hlb]
  exact stdQro64_verifyBatchPinned_digest32_uncond_of_pinPcsStep_sub_one bridge encQuery hEnc hObs
    hObsSome hExtract s₀ starkModel sys (289 / 1024) B true (fun _ => hcap)
    (maxLogDegVariant sys B N 23) (pinPcsMultiH sys 27 32 (289 / 1024))
    (fun msgs chals h => sdoomedPinnedL_pinPcsMulti_of_pinPcsMultiH_k32 sys B N 23 (289 / 1024)
      hpreH msgs chals (by rw [h27]; exact h))
    (BatchLogDegLE 23)
    (fun a _ hdeg hpre => maxLogDegVariant_dec0_of_batchLogDeg hN hNp a hdeg hpre)
    (maxLogDegVariant_shard_of_bounds hN hNp)
    hplain Fp3Model.two_ne_zero hmainW hfixed hheightOk
    (by norm_num) (by norm_num) (by rw [hlb]; norm_num) (L := 13) (by rw [hlb]; norm_num)
    (by positivity) hfslots
    (pinPcsStep_multiH_ep1Balanced_289_133_k sys hfri le_rfl hfslots hslots hwidth)
    (roundErrP_ep1_le_133 sys B hC hZ hβ hγ hpin) (by positivity) le_rfl
    opY y0 hopY hAdvU hψ0 hQ hNv attempt
    (fun a => ¬ BatchHasWitness starkModel sys a)
    (fun l f a => batchViolatesPinnedJ_of_not_batchHasWitness s₀ starkModel sys (289 / 1024) l f a)

/-- Quadratic advantage decay (`≤ 1 / 2 ^ (2 * s)`) unconditional standard-QRO corollary for
Endpoint 1 `compact400KBBalanced`. -/
theorem stdQro64_verifyBatchTensorMultiArityPinned_ep1_uncond_decay [DecidableEq Y]
    (bridge : SpongeDbBridge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width X Y)
    (encQuery : SpongeQuery (SpongeStarkMsg Goldilocks GoldilocksExt3 Digest) Digest
      (HashQuery Fp3Model Digest) → Option X)
    (hEnc : ∀ q x, encQuery q = some x → bridge.decQuery x = some q)
    (hObs : ∀ (x : X) (z : Digest),
      FractionLE (fun y : Y => bridge.obs x y = some z) (1 / (Fintype.card Digest : ℝ)))
    (hObsSome : ∀ x y, (bridge.decQuery x).isSome → (bridge.obs x y).isSome)
    (hExtract : ∀ (p : UTensorAns Fp3Model fslots slots width → Prop) (e : ℝ),
      FractionLE p e → FractionLE (fun y : Y => p (bridge.extractChal y)) e)
    (s₀ : Digest) (sys : System Goldilocks Digest) (B : Bounds)
    (hfri : sys.fri = FriParams.compact400KBBalanced)
    (hpreH : ∀ ci, Nat.log2 (sys.circuits.getD ci default).preprocessedHeight ≤ 23)
    (hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain)
    (hmainW : ∀ c ∈ sys.circuits.toList, 0 < c.mainWidth)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    {N : ℕ} (hN : BoundsLE sys B N) (hNp : N < Goldilocks.order)
    (hC : 4 * 2 ^ 133 * (13 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 133 * (13 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 3)
    (hβ : 4 * 2 ^ 133 * (2 * rowItemBound B) ≤ 3 * Goldilocks.order ^ 3)
    (hγ : 4 * 2 ^ 133 * (2 * rowItemBound B * lenBound sys B) ≤ 3 * Goldilocks.order ^ 3)
    (hpin : 4 * 2 ^ 133 * (78 * B.rows) ≤ 3 * Goldilocks.order ^ 3)
    (hfslots : 32 ≤ fslots) (hslots : 59 ≤ slots) (hwidth : 32 ≤ width)
    (opY : Y → Equiv.Perm Y) (y0 : Y) (hopY : ∀ u, opY u y0 = u)
    {advU : ℕ → QState (X × (Y × W_aux)) → QState (X × (Y × W_aux))}
    (hAdvU : ∀ k, IsUnitary (advU k))
    {ψ0 : QState (X × (Y × W_aux))} (hψ0 : IsUnitState ψ0)
    {s Q Nv : ℕ} (hs : s ≤ 64) (hQ : Q + Nv ≤ 2 ^ (64 - s))
    (hNv : B.shards * shardQueriesPinnedSponge sys B 32 ≤ Nv)
    (attempt : X × (Y × W_aux) → PAttemptPruned Goldilocks GoldilocksExt3 Digest)
    [∀ H, DecidablePred (fun a : X × (Y × W_aux) =>
      batchPinnedPrunedSpongeAccepts s₀ starkModel sys true (bridge.oracleOf encQuery H)
        (attempt a) = true ∧
      BatchCoveredPinned sys B (attempt a) ∧
      BatchLogDegLE 23 (attempt a) ∧
      CompInDomain encQuery (batchComp s₀ starkModel sys B true (attempt a))
        (bridge.oracleOf encQuery H) ∧
      ¬ BatchHasWitness starkModel sys (attempt a))] :
    (1 / (Fintype.card (X → Y) : ℝ)) *
      ∑ H : X → Y,
        measProb (fun a : X × (Y × W_aux) =>
          batchPinnedPrunedSpongeAccepts s₀ starkModel sys true (bridge.oracleOf encQuery H)
            (attempt a) = true ∧
          BatchCoveredPinned sys B (attempt a) ∧
          BatchLogDegLE 23 (attempt a) ∧
          CompInDomain encQuery (batchComp s₀ starkModel sys B true (attempt a))
            (bridge.oracleOf encQuery H) ∧
          ¬ BatchHasWitness starkModel sys (attempt a))
        (runWithOracle H advU (permOracleV opY) ψ0 Q) ≤
      1 / (2 : ℝ) ^ (2 * s) := by
  have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
  have hlb : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
  have h27 : 23 + sys.fri.logBlowup = 27 := by rw [hlb]
  exact stdQro64_verifyBatchPinned_digest32_uncond_of_pinPcsStep_decay bridge encQuery hEnc hObs
    hObsSome hExtract s₀ starkModel sys (289 / 1024) B true (fun _ => hcap)
    (maxLogDegVariant sys B N 23) (pinPcsMultiH sys 27 32 (289 / 1024))
    (fun msgs chals h => sdoomedPinnedL_pinPcsMulti_of_pinPcsMultiH_k32 sys B N 23 (289 / 1024)
      hpreH msgs chals (by rw [h27]; exact h))
    (BatchLogDegLE 23)
    (fun a _ hdeg hpre => maxLogDegVariant_dec0_of_batchLogDeg hN hNp a hdeg hpre)
    (maxLogDegVariant_shard_of_bounds hN hNp)
    hplain Fp3Model.two_ne_zero hmainW hfixed hheightOk
    (by norm_num) (by norm_num) (by rw [hlb]; norm_num) (L := 13) (by rw [hlb]; norm_num)
    (by positivity) hfslots
    (pinPcsStep_multiH_ep1Balanced_289_133_k sys hfri le_rfl hfslots hslots hwidth)
    (roundErrP_ep1_le_133 sys B hC hZ hβ hγ hpin) (by positivity) le_rfl
    opY y0 hopY hAdvU hψ0 hs hQ hNv attempt
    (fun a => ¬ BatchHasWitness starkModel sys a)
    (fun l f a => batchViolatesPinnedJ_of_not_batchHasWitness s₀ starkModel sys (289 / 1024) l f a)

/-- Checked unconditional 64-bit standard-QRO soundness for Endpoint 1 `compact400KBBalanced`
(zero `hAcc`, arbitrary `sys.maxLogDegree`, no static `hk`). -/
theorem stdQro64_verifyBatchTensorMultiArityPinned_ep1_uncond_checked [DecidableEq Y]
    (bridge : SpongeDbBridge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width X Y)
    (encQuery : SpongeQuery (SpongeStarkMsg Goldilocks GoldilocksExt3 Digest) Digest
      (HashQuery Fp3Model Digest) → Option X)
    (hEnc : ∀ q x, encQuery q = some x → bridge.decQuery x = some q)
    (hObs : ∀ (x : X) (z : Digest),
      FractionLE (fun y : Y => bridge.obs x y = some z) (1 / (Fintype.card Digest : ℝ)))
    (hObsSome : ∀ x y, (bridge.decQuery x).isSome → (bridge.obs x y).isSome)
    (hExtract : ∀ (p : UTensorAns Fp3Model fslots slots width → Prop) (e : ℝ),
      FractionLE p e → FractionLE (fun y : Y => p (bridge.extractChal y)) e)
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
    (opY : Y → Equiv.Perm Y) (y0 : Y) (hopY : ∀ u, opY u y0 = u)
    {advU : ℕ → QState (X × (Y × W_aux)) → QState (X × (Y × W_aux))}
    (hAdvU : ∀ k, IsUnitary (advU k))
    {ψ0 : QState (X × (Y × W_aux))} (hψ0 : IsUnitState ψ0)
    {Q Nv : ℕ} (hQ : Q + Nv ≤ 2 ^ 64)
    (hNv : B.toBounds.shards * shardQueriesPinnedSponge sys B.toBounds 32 ≤ Nv)
    (attempt : X × (Y × W_aux) → PAttemptPruned Goldilocks GoldilocksExt3 Digest)
    [∀ H, DecidablePred (fun a : X × (Y × W_aux) =>
      batchPinnedPrunedSpongeAccepts s₀ starkModel sys true (bridge.oracleOf encQuery H)
        (attempt a) = true ∧
      BatchCoveredPinned sys B.toBounds (attempt a) ∧
      BatchLogDegLE 23 (attempt a) ∧
      CompInDomain encQuery (batchComp s₀ starkModel sys B.toBounds true (attempt a))
        (bridge.oracleOf encQuery H) ∧
      ¬ BatchHasWitness starkModel sys (attempt a))] :
    (1 / (Fintype.card (X → Y) : ℝ)) *
      ∑ H : X → Y,
        measProb (fun a : X × (Y × W_aux) =>
          batchPinnedPrunedSpongeAccepts s₀ starkModel sys true (bridge.oracleOf encQuery H)
            (attempt a) = true ∧
          BatchCoveredPinned sys B.toBounds (attempt a) ∧
          BatchLogDegLE 23 (attempt a) ∧
          CompInDomain encQuery (batchComp s₀ starkModel sys B.toBounds true (attempt a))
            (bridge.oracleOf encQuery H) ∧
          ¬ BatchHasWitness starkModel sys (attempt a))
        (runWithOracle H advU (permOracleV opY) ψ0 Q) ≤
      ((Q + Nv : ℝ) / 2 ^ 64) ^ 2 := by
  obtain ⟨hfixed, hheightOk, hplainArr⟩ := System.admissible_sound hadm
  have hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain :=
    fun c hc => hplainArr c (Array.mem_toList_iff.mp hc)
  have hmainW : ∀ c ∈ sys.circuits.toList, 0 < c.mainWidth :=
    Admissible.mainWidthOk_sound hmainOk
  obtain ⟨hc, hl, hs, hcl, hm, hlen⟩ := Admissible.le_boundsMax sys B
  have hN : BoundsLE sys B.toBounds (Admissible.boundsMax sys B) := ⟨hc, hl, hs, hcl, hm, hlen⟩
  exact stdQro64_verifyBatchTensorMultiArityPinned_ep1_uncond bridge encQuery hEnc hObs hObsSome
    hExtract s₀ sys B.toBounds hfri hpreH hplain hmainW hfixed hheightOk hN hNp hC hZ hβ hγ hpin
    hfslots hslots hwidth opY y0 hopY hAdvU hψ0 hQ hNv attempt

end Ep1BalancedProdUncond64

/-! ### 3C. Endpoint 1 `compact400KBFast` — Decoded Production Keys (`maxLogDegree` Arbitrary,
No Static `hk`) & Unconditional Standard-QRO (`θ = 75 / 256`, `L = 9`, `Dmax = 23`, `Kmax = 32`) -/

section Ep1FastProdUncond64

variable {fslots slots width : ℕ}
  {W W_aux X Y : Type} [Fintype W] [Fintype W_aux] [Fintype X] [DecidableEq X]
  [Fintype Y] [Nonempty Y]

/-- **Decoded-key 64-bit QROM soundness for Endpoint 1 `compact400KBFast`** for ANY
`sys.maxLogDegree` (including real decoded EP1 keys with `sys.maxLogDegree = 28`) and ZERO static
`hk` hypothesis. -/
theorem qrom64_verifyBatchTensorMultiArityPinned_ep1Fast_prod
    (bridge : SpongeDbBridge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width X Y)
    (hObs : ∀ (x : X) (z : Digest),
      FractionLE (fun y : Y => bridge.obs x y = some z) (1 / (Fintype.card Digest : ℝ)))
    (hExtract : ∀ (p : UTensorAns Fp3Model fslots slots width → Prop) (e : ℝ),
      FractionLE p e → FractionLE (fun y : Y => p (bridge.extractChal y)) e)
    (s₀ : Digest) (sys : System Goldilocks Digest) (B : Bounds)
    (hfri : sys.fri = FriParams.compact400KBFast)
    (hpreH : ∀ ci, Nat.log2 (sys.circuits.getD ci default).preprocessedHeight ≤ 23)
    (hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain)
    (hmainW : ∀ c ∈ sys.circuits.toList, 0 < c.mainWidth)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    {N : ℕ} (hN : BoundsLE sys B N) (hNp : N < Goldilocks.order)
    (hC : 4 * 2 ^ 133 * (9 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 133 * (9 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 3)
    (hβ : 4 * 2 ^ 133 * (2 * rowItemBound B) ≤ 3 * Goldilocks.order ^ 3)
    (hγ : 4 * 2 ^ 133 * (2 * rowItemBound B * lenBound sys B) ≤ 3 * Goldilocks.order ^ 3)
    (hpin : 4 * 2 ^ 133 * (36 * B.rows) ≤ 3 * Goldilocks.order ^ 3)
    (hfslots : 32 ≤ fslots) (hslots : 63 ≤ slots) (hwidth : 32 ≤ width)
    {V : X → Y → QState W → QState W} (hV : ∀ x u, IsUnitary (V x u))
    (alg : QQueryAlgorithm (X × W) X Y)
    (hO : ∀ k, alg.oracleU k = compressedOracle V)
    {Q Nv : ℕ} (hQ : Q + Nv ≤ 2 ^ 64)
    (attempt : X × W → PAttemptPruned Goldilocks GoldilocksExt3 Digest)
    [DecidablePred (ForgePinnedWith bridge s₀ starkModel sys (75 / 256) B true
      (BatchLogDegLE 23) attempt)] :
    measProb (ForgePinnedWith bridge s₀ starkModel sys (75 / 256) B true
        (BatchLogDegLE 23) attempt) (runAlg alg (Q + Nv)) ≤
      ((Q + Nv : ℝ) / 2 ^ 64) ^ 2 := by
  have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
  have hlb : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
  have h27 : 23 + sys.fri.logBlowup = 27 := by rw [hlb]
  exact qrom64_verifyBatchPinned_digest32_of_pinPcsStep bridge hObs hExtract s₀ starkModel sys
    (75 / 256) B true (fun _ => hcap)
    (maxLogDegVariant sys B N 23) (pinPcsMultiH sys 27 32 (75 / 256))
    (fun msgs chals h => sdoomedPinnedL_pinPcsMulti_of_pinPcsMultiH_k32 sys B N 23 (75 / 256)
      hpreH msgs chals (by rw [h27]; exact h))
    (BatchLogDegLE 23)
    (fun a _ hdeg hpre => maxLogDegVariant_dec0_of_batchLogDeg hN hNp a hdeg hpre)
    (maxLogDegVariant_shard_of_bounds hN hNp)
    hplain Fp3Model.two_ne_zero hmainW hfixed hheightOk
    (by norm_num) (by norm_num) (by rw [hlb]; norm_num) (L := 9) (by rw [hlb]; norm_num)
    (by positivity) hfslots
    (pinPcsStep_multiH_ep1Fast_75_133_k sys hfri le_rfl hfslots hslots hwidth)
    (roundErrP_ep1Fast_le_133 sys B hC hZ hβ hγ hpin) (by positivity) le_rfl hV alg hO hQ attempt

/-- Strict sub-unit (`< 1`) decoded-key 64-bit QROM corollary for Endpoint 1 `compact400KBFast`. -/
theorem qrom64_verifyBatchTensorMultiArityPinned_ep1Fast_prod_sub_one
    (bridge : SpongeDbBridge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width X Y)
    (hObs : ∀ (x : X) (z : Digest),
      FractionLE (fun y : Y => bridge.obs x y = some z) (1 / (Fintype.card Digest : ℝ)))
    (hExtract : ∀ (p : UTensorAns Fp3Model fslots slots width → Prop) (e : ℝ),
      FractionLE p e → FractionLE (fun y : Y => p (bridge.extractChal y)) e)
    (s₀ : Digest) (sys : System Goldilocks Digest) (B : Bounds)
    (hfri : sys.fri = FriParams.compact400KBFast)
    (hpreH : ∀ ci, Nat.log2 (sys.circuits.getD ci default).preprocessedHeight ≤ 23)
    (hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain)
    (hmainW : ∀ c ∈ sys.circuits.toList, 0 < c.mainWidth)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    {N : ℕ} (hN : BoundsLE sys B N) (hNp : N < Goldilocks.order)
    (hC : 4 * 2 ^ 133 * (9 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 133 * (9 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 3)
    (hβ : 4 * 2 ^ 133 * (2 * rowItemBound B) ≤ 3 * Goldilocks.order ^ 3)
    (hγ : 4 * 2 ^ 133 * (2 * rowItemBound B * lenBound sys B) ≤ 3 * Goldilocks.order ^ 3)
    (hpin : 4 * 2 ^ 133 * (36 * B.rows) ≤ 3 * Goldilocks.order ^ 3)
    (hfslots : 32 ≤ fslots) (hslots : 63 ≤ slots) (hwidth : 32 ≤ width)
    {V : X → Y → QState W → QState W} (hV : ∀ x u, IsUnitary (V x u))
    (alg : QQueryAlgorithm (X × W) X Y)
    (hO : ∀ k, alg.oracleU k = compressedOracle V)
    {Q Nv : ℕ} (hQ : Q + Nv ≤ 2 ^ 64)
    (attempt : X × W → PAttemptPruned Goldilocks GoldilocksExt3 Digest)
    [DecidablePred (ForgePinnedWith bridge s₀ starkModel sys (75 / 256) B true
      (BatchLogDegLE 23) attempt)] :
    measProb (ForgePinnedWith bridge s₀ starkModel sys (75 / 256) B true
        (BatchLogDegLE 23) attempt) (runAlg alg (Q + Nv)) < 1 := by
  have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
  have hlb : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
  have h27 : 23 + sys.fri.logBlowup = 27 := by rw [hlb]
  exact qrom64_verifyBatchPinned_digest32_of_pinPcsStep_sub_one bridge hObs hExtract s₀ starkModel
    sys (75 / 256) B true (fun _ => hcap)
    (maxLogDegVariant sys B N 23) (pinPcsMultiH sys 27 32 (75 / 256))
    (fun msgs chals h => sdoomedPinnedL_pinPcsMulti_of_pinPcsMultiH_k32 sys B N 23 (75 / 256)
      hpreH msgs chals (by rw [h27]; exact h))
    (BatchLogDegLE 23)
    (fun a _ hdeg hpre => maxLogDegVariant_dec0_of_batchLogDeg hN hNp a hdeg hpre)
    (maxLogDegVariant_shard_of_bounds hN hNp)
    hplain Fp3Model.two_ne_zero hmainW hfixed hheightOk
    (by norm_num) (by norm_num) (by rw [hlb]; norm_num) (L := 9) (by rw [hlb]; norm_num)
    (by positivity) hfslots
    (pinPcsStep_multiH_ep1Fast_75_133_k sys hfri le_rfl hfslots hslots hwidth)
    (roundErrP_ep1Fast_le_133 sys B hC hZ hβ hγ hpin) (by positivity) le_rfl hV alg hO hQ attempt

/-- Quadratic advantage decay (`≤ 1 / 2 ^ (2 * s)`) decoded-key 64-bit QROM corollary for
Endpoint 1 `compact400KBFast`. -/
theorem qrom64_verifyBatchTensorMultiArityPinned_ep1Fast_prod_decay
    (bridge : SpongeDbBridge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width X Y)
    (hObs : ∀ (x : X) (z : Digest),
      FractionLE (fun y : Y => bridge.obs x y = some z) (1 / (Fintype.card Digest : ℝ)))
    (hExtract : ∀ (p : UTensorAns Fp3Model fslots slots width → Prop) (e : ℝ),
      FractionLE p e → FractionLE (fun y : Y => p (bridge.extractChal y)) e)
    (s₀ : Digest) (sys : System Goldilocks Digest) (B : Bounds)
    (hfri : sys.fri = FriParams.compact400KBFast)
    (hpreH : ∀ ci, Nat.log2 (sys.circuits.getD ci default).preprocessedHeight ≤ 23)
    (hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain)
    (hmainW : ∀ c ∈ sys.circuits.toList, 0 < c.mainWidth)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    {N : ℕ} (hN : BoundsLE sys B N) (hNp : N < Goldilocks.order)
    (hC : 4 * 2 ^ 133 * (9 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 133 * (9 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 3)
    (hβ : 4 * 2 ^ 133 * (2 * rowItemBound B) ≤ 3 * Goldilocks.order ^ 3)
    (hγ : 4 * 2 ^ 133 * (2 * rowItemBound B * lenBound sys B) ≤ 3 * Goldilocks.order ^ 3)
    (hpin : 4 * 2 ^ 133 * (36 * B.rows) ≤ 3 * Goldilocks.order ^ 3)
    (hfslots : 32 ≤ fslots) (hslots : 63 ≤ slots) (hwidth : 32 ≤ width)
    {V : X → Y → QState W → QState W} (hV : ∀ x u, IsUnitary (V x u))
    (alg : QQueryAlgorithm (X × W) X Y)
    (hO : ∀ k, alg.oracleU k = compressedOracle V)
    {s Q Nv : ℕ} (hs : s ≤ 64) (hQ : Q + Nv ≤ 2 ^ (64 - s))
    (attempt : X × W → PAttemptPruned Goldilocks GoldilocksExt3 Digest)
    [DecidablePred (ForgePinnedWith bridge s₀ starkModel sys (75 / 256) B true
      (BatchLogDegLE 23) attempt)] :
    measProb (ForgePinnedWith bridge s₀ starkModel sys (75 / 256) B true
        (BatchLogDegLE 23) attempt) (runAlg alg (Q + Nv)) ≤
      1 / (2 : ℝ) ^ (2 * s) := by
  have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
  have hlb : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
  have h27 : 23 + sys.fri.logBlowup = 27 := by rw [hlb]
  exact qrom64_verifyBatchPinned_digest32_of_pinPcsStep_decay bridge hObs hExtract s₀ starkModel
    sys (75 / 256) B true (fun _ => hcap)
    (maxLogDegVariant sys B N 23) (pinPcsMultiH sys 27 32 (75 / 256))
    (fun msgs chals h => sdoomedPinnedL_pinPcsMulti_of_pinPcsMultiH_k32 sys B N 23 (75 / 256)
      hpreH msgs chals (by rw [h27]; exact h))
    (BatchLogDegLE 23)
    (fun a _ hdeg hpre => maxLogDegVariant_dec0_of_batchLogDeg hN hNp a hdeg hpre)
    (maxLogDegVariant_shard_of_bounds hN hNp)
    hplain Fp3Model.two_ne_zero hmainW hfixed hheightOk
    (by norm_num) (by norm_num) (by rw [hlb]; norm_num) (L := 9) (by rw [hlb]; norm_num)
    (by positivity) hfslots
    (pinPcsStep_multiH_ep1Fast_75_133_k sys hfri le_rfl hfslots hslots hwidth)
    (roundErrP_ep1Fast_le_133 sys B hC hZ hβ hγ hpin) (by positivity) le_rfl hV alg hO hs hQ attempt

/-- Checked decoded-key 64-bit QROM soundness for Endpoint 1 `compact400KBFast` (no static `hk`,
arbitrary `sys.maxLogDegree`). -/
theorem qrom64_verifyBatchTensorMultiArityPinned_ep1Fast_prod_checked
    (bridge : SpongeDbBridge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width X Y)
    (hObs : ∀ (x : X) (z : Digest),
      FractionLE (fun y : Y => bridge.obs x y = some z) (1 / (Fintype.card Digest : ℝ)))
    (hExtract : ∀ (p : UTensorAns Fp3Model fslots slots width → Prop) (e : ℝ),
      FractionLE p e → FractionLE (fun y : Y => p (bridge.extractChal y)) e)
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
    {V : X → Y → QState W → QState W} (hV : ∀ x u, IsUnitary (V x u))
    (alg : QQueryAlgorithm (X × W) X Y)
    (hO : ∀ k, alg.oracleU k = compressedOracle V)
    {Q Nv : ℕ} (hQ : Q + Nv ≤ 2 ^ 64)
    (attempt : X × W → PAttemptPruned Goldilocks GoldilocksExt3 Digest)
    [DecidablePred (ForgePinnedWith bridge s₀ starkModel sys (75 / 256) B.toBounds true
      (BatchLogDegLE 23) attempt)] :
    measProb (ForgePinnedWith bridge s₀ starkModel sys (75 / 256) B.toBounds true
        (BatchLogDegLE 23) attempt) (runAlg alg (Q + Nv)) ≤
      ((Q + Nv : ℝ) / 2 ^ 64) ^ 2 := by
  obtain ⟨hfixed, hheightOk, hplainArr⟩ := System.admissible_sound hadm
  have hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain :=
    fun c hc => hplainArr c (Array.mem_toList_iff.mp hc)
  have hmainW : ∀ c ∈ sys.circuits.toList, 0 < c.mainWidth :=
    Admissible.mainWidthOk_sound hmainOk
  obtain ⟨hc, hl, hs, hcl, hm, hlen⟩ := Admissible.le_boundsMax sys B
  have hN : BoundsLE sys B.toBounds (Admissible.boundsMax sys B) := ⟨hc, hl, hs, hcl, hm, hlen⟩
  exact qrom64_verifyBatchTensorMultiArityPinned_ep1Fast_prod bridge hObs hExtract s₀ sys B.toBounds
    hfri hpreH hplain hmainW hfixed hheightOk hN hNp hC hZ hβ hγ hpin hfslots hslots hwidth
    hV alg hO hQ attempt

/-- **Unconditional 64-Bit Standard-QRO Soundness for Endpoint 1 `compact400KBFast`** —
ZERO assumed `hAcc`, ZERO `sys.maxLogDegree ≤ 23` restriction (admits real decoded EP1 keys with
`sys.maxLogDegree = 28`), and ZERO static `hk` hypothesis. -/
theorem stdQro64_verifyBatchTensorMultiArityPinned_ep1Fast_uncond [DecidableEq Y]
    (bridge : SpongeDbBridge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width X Y)
    (encQuery : SpongeQuery (SpongeStarkMsg Goldilocks GoldilocksExt3 Digest) Digest
      (HashQuery Fp3Model Digest) → Option X)
    (hEnc : ∀ q x, encQuery q = some x → bridge.decQuery x = some q)
    (hObs : ∀ (x : X) (z : Digest),
      FractionLE (fun y : Y => bridge.obs x y = some z) (1 / (Fintype.card Digest : ℝ)))
    (hObsSome : ∀ x y, (bridge.decQuery x).isSome → (bridge.obs x y).isSome)
    (hExtract : ∀ (p : UTensorAns Fp3Model fslots slots width → Prop) (e : ℝ),
      FractionLE p e → FractionLE (fun y : Y => p (bridge.extractChal y)) e)
    (s₀ : Digest) (sys : System Goldilocks Digest) (B : Bounds)
    (hfri : sys.fri = FriParams.compact400KBFast)
    (hpreH : ∀ ci, Nat.log2 (sys.circuits.getD ci default).preprocessedHeight ≤ 23)
    (hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain)
    (hmainW : ∀ c ∈ sys.circuits.toList, 0 < c.mainWidth)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    {N : ℕ} (hN : BoundsLE sys B N) (hNp : N < Goldilocks.order)
    (hC : 4 * 2 ^ 133 * (9 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 133 * (9 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 3)
    (hβ : 4 * 2 ^ 133 * (2 * rowItemBound B) ≤ 3 * Goldilocks.order ^ 3)
    (hγ : 4 * 2 ^ 133 * (2 * rowItemBound B * lenBound sys B) ≤ 3 * Goldilocks.order ^ 3)
    (hpin : 4 * 2 ^ 133 * (36 * B.rows) ≤ 3 * Goldilocks.order ^ 3)
    (hfslots : 32 ≤ fslots) (hslots : 63 ≤ slots) (hwidth : 32 ≤ width)
    (opY : Y → Equiv.Perm Y) (y0 : Y) (hopY : ∀ u, opY u y0 = u)
    {advU : ℕ → QState (X × (Y × W_aux)) → QState (X × (Y × W_aux))}
    (hAdvU : ∀ k, IsUnitary (advU k))
    {ψ0 : QState (X × (Y × W_aux))} (hψ0 : IsUnitState ψ0)
    {Q Nv : ℕ} (hQ : Q + Nv ≤ 2 ^ 64)
    (hNv : B.shards * shardQueriesPinnedSponge sys B 32 ≤ Nv)
    (attempt : X × (Y × W_aux) → PAttemptPruned Goldilocks GoldilocksExt3 Digest)
    [∀ H, DecidablePred (fun a : X × (Y × W_aux) =>
      batchPinnedPrunedSpongeAccepts s₀ starkModel sys true (bridge.oracleOf encQuery H)
        (attempt a) = true ∧
      BatchCoveredPinned sys B (attempt a) ∧
      BatchLogDegLE 23 (attempt a) ∧
      CompInDomain encQuery (batchComp s₀ starkModel sys B true (attempt a))
        (bridge.oracleOf encQuery H) ∧
      ¬ BatchHasWitness starkModel sys (attempt a))] :
    (1 / (Fintype.card (X → Y) : ℝ)) *
      ∑ H : X → Y,
        measProb (fun a : X × (Y × W_aux) =>
          batchPinnedPrunedSpongeAccepts s₀ starkModel sys true (bridge.oracleOf encQuery H)
            (attempt a) = true ∧
          BatchCoveredPinned sys B (attempt a) ∧
          BatchLogDegLE 23 (attempt a) ∧
          CompInDomain encQuery (batchComp s₀ starkModel sys B true (attempt a))
            (bridge.oracleOf encQuery H) ∧
          ¬ BatchHasWitness starkModel sys (attempt a))
        (runWithOracle H advU (permOracleV opY) ψ0 Q) ≤
      ((Q + Nv : ℝ) / 2 ^ 64) ^ 2 := by
  have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
  have hlb : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
  have h27 : 23 + sys.fri.logBlowup = 27 := by rw [hlb]
  exact stdQro64_verifyBatchPinned_digest32_uncond_of_pinPcsStep bridge encQuery hEnc hObs hObsSome
    hExtract s₀ starkModel sys (75 / 256) B true (fun _ => hcap)
    (maxLogDegVariant sys B N 23) (pinPcsMultiH sys 27 32 (75 / 256))
    (fun msgs chals h => sdoomedPinnedL_pinPcsMulti_of_pinPcsMultiH_k32 sys B N 23 (75 / 256)
      hpreH msgs chals (by rw [h27]; exact h))
    (BatchLogDegLE 23)
    (fun a _ hdeg hpre => maxLogDegVariant_dec0_of_batchLogDeg hN hNp a hdeg hpre)
    (maxLogDegVariant_shard_of_bounds hN hNp)
    hplain Fp3Model.two_ne_zero hmainW hfixed hheightOk
    (by norm_num) (by norm_num) (by rw [hlb]; norm_num) (L := 9) (by rw [hlb]; norm_num)
    (by positivity) hfslots
    (pinPcsStep_multiH_ep1Fast_75_133_k sys hfri le_rfl hfslots hslots hwidth)
    (roundErrP_ep1Fast_le_133 sys B hC hZ hβ hγ hpin) (by positivity) le_rfl
    opY y0 hopY hAdvU hψ0 hQ hNv attempt
    (fun a => ¬ BatchHasWitness starkModel sys a)
    (fun l f a => batchViolatesPinnedJ_of_not_batchHasWitness s₀ starkModel sys (75 / 256) l f a)

/-- Strict sub-unit (`< 1`) unconditional standard-QRO corollary for Endpoint 1 `compact400KBFast`. -/
theorem stdQro64_verifyBatchTensorMultiArityPinned_ep1Fast_uncond_sub_one [DecidableEq Y]
    (bridge : SpongeDbBridge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width X Y)
    (encQuery : SpongeQuery (SpongeStarkMsg Goldilocks GoldilocksExt3 Digest) Digest
      (HashQuery Fp3Model Digest) → Option X)
    (hEnc : ∀ q x, encQuery q = some x → bridge.decQuery x = some q)
    (hObs : ∀ (x : X) (z : Digest),
      FractionLE (fun y : Y => bridge.obs x y = some z) (1 / (Fintype.card Digest : ℝ)))
    (hObsSome : ∀ x y, (bridge.decQuery x).isSome → (bridge.obs x y).isSome)
    (hExtract : ∀ (p : UTensorAns Fp3Model fslots slots width → Prop) (e : ℝ),
      FractionLE p e → FractionLE (fun y : Y => p (bridge.extractChal y)) e)
    (s₀ : Digest) (sys : System Goldilocks Digest) (B : Bounds)
    (hfri : sys.fri = FriParams.compact400KBFast)
    (hpreH : ∀ ci, Nat.log2 (sys.circuits.getD ci default).preprocessedHeight ≤ 23)
    (hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain)
    (hmainW : ∀ c ∈ sys.circuits.toList, 0 < c.mainWidth)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    {N : ℕ} (hN : BoundsLE sys B N) (hNp : N < Goldilocks.order)
    (hC : 4 * 2 ^ 133 * (9 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 133 * (9 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 3)
    (hβ : 4 * 2 ^ 133 * (2 * rowItemBound B) ≤ 3 * Goldilocks.order ^ 3)
    (hγ : 4 * 2 ^ 133 * (2 * rowItemBound B * lenBound sys B) ≤ 3 * Goldilocks.order ^ 3)
    (hpin : 4 * 2 ^ 133 * (36 * B.rows) ≤ 3 * Goldilocks.order ^ 3)
    (hfslots : 32 ≤ fslots) (hslots : 63 ≤ slots) (hwidth : 32 ≤ width)
    (opY : Y → Equiv.Perm Y) (y0 : Y) (hopY : ∀ u, opY u y0 = u)
    {advU : ℕ → QState (X × (Y × W_aux)) → QState (X × (Y × W_aux))}
    (hAdvU : ∀ k, IsUnitary (advU k))
    {ψ0 : QState (X × (Y × W_aux))} (hψ0 : IsUnitState ψ0)
    {Q Nv : ℕ} (hQ : Q + Nv ≤ 2 ^ 64)
    (hNv : B.shards * shardQueriesPinnedSponge sys B 32 ≤ Nv)
    (attempt : X × (Y × W_aux) → PAttemptPruned Goldilocks GoldilocksExt3 Digest)
    [∀ H, DecidablePred (fun a : X × (Y × W_aux) =>
      batchPinnedPrunedSpongeAccepts s₀ starkModel sys true (bridge.oracleOf encQuery H)
        (attempt a) = true ∧
      BatchCoveredPinned sys B (attempt a) ∧
      BatchLogDegLE 23 (attempt a) ∧
      CompInDomain encQuery (batchComp s₀ starkModel sys B true (attempt a))
        (bridge.oracleOf encQuery H) ∧
      ¬ BatchHasWitness starkModel sys (attempt a))] :
    (1 / (Fintype.card (X → Y) : ℝ)) *
      ∑ H : X → Y,
        measProb (fun a : X × (Y × W_aux) =>
          batchPinnedPrunedSpongeAccepts s₀ starkModel sys true (bridge.oracleOf encQuery H)
            (attempt a) = true ∧
          BatchCoveredPinned sys B (attempt a) ∧
          BatchLogDegLE 23 (attempt a) ∧
          CompInDomain encQuery (batchComp s₀ starkModel sys B true (attempt a))
            (bridge.oracleOf encQuery H) ∧
          ¬ BatchHasWitness starkModel sys (attempt a))
        (runWithOracle H advU (permOracleV opY) ψ0 Q) < 1 := by
  have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
  have hlb : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
  have h27 : 23 + sys.fri.logBlowup = 27 := by rw [hlb]
  exact stdQro64_verifyBatchPinned_digest32_uncond_of_pinPcsStep_sub_one bridge encQuery hEnc hObs
    hObsSome hExtract s₀ starkModel sys (75 / 256) B true (fun _ => hcap)
    (maxLogDegVariant sys B N 23) (pinPcsMultiH sys 27 32 (75 / 256))
    (fun msgs chals h => sdoomedPinnedL_pinPcsMulti_of_pinPcsMultiH_k32 sys B N 23 (75 / 256)
      hpreH msgs chals (by rw [h27]; exact h))
    (BatchLogDegLE 23)
    (fun a _ hdeg hpre => maxLogDegVariant_dec0_of_batchLogDeg hN hNp a hdeg hpre)
    (maxLogDegVariant_shard_of_bounds hN hNp)
    hplain Fp3Model.two_ne_zero hmainW hfixed hheightOk
    (by norm_num) (by norm_num) (by rw [hlb]; norm_num) (L := 9) (by rw [hlb]; norm_num)
    (by positivity) hfslots
    (pinPcsStep_multiH_ep1Fast_75_133_k sys hfri le_rfl hfslots hslots hwidth)
    (roundErrP_ep1Fast_le_133 sys B hC hZ hβ hγ hpin) (by positivity) le_rfl
    opY y0 hopY hAdvU hψ0 hQ hNv attempt
    (fun a => ¬ BatchHasWitness starkModel sys a)
    (fun l f a => batchViolatesPinnedJ_of_not_batchHasWitness s₀ starkModel sys (75 / 256) l f a)

/-- Quadratic advantage decay (`≤ 1 / 2 ^ (2 * s)`) unconditional standard-QRO corollary for
Endpoint 1 `compact400KBFast`. -/
theorem stdQro64_verifyBatchTensorMultiArityPinned_ep1Fast_uncond_decay [DecidableEq Y]
    (bridge : SpongeDbBridge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width X Y)
    (encQuery : SpongeQuery (SpongeStarkMsg Goldilocks GoldilocksExt3 Digest) Digest
      (HashQuery Fp3Model Digest) → Option X)
    (hEnc : ∀ q x, encQuery q = some x → bridge.decQuery x = some q)
    (hObs : ∀ (x : X) (z : Digest),
      FractionLE (fun y : Y => bridge.obs x y = some z) (1 / (Fintype.card Digest : ℝ)))
    (hObsSome : ∀ x y, (bridge.decQuery x).isSome → (bridge.obs x y).isSome)
    (hExtract : ∀ (p : UTensorAns Fp3Model fslots slots width → Prop) (e : ℝ),
      FractionLE p e → FractionLE (fun y : Y => p (bridge.extractChal y)) e)
    (s₀ : Digest) (sys : System Goldilocks Digest) (B : Bounds)
    (hfri : sys.fri = FriParams.compact400KBFast)
    (hpreH : ∀ ci, Nat.log2 (sys.circuits.getD ci default).preprocessedHeight ≤ 23)
    (hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain)
    (hmainW : ∀ c ∈ sys.circuits.toList, 0 < c.mainWidth)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    {N : ℕ} (hN : BoundsLE sys B N) (hNp : N < Goldilocks.order)
    (hC : 4 * 2 ^ 133 * (9 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 133 * (9 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 3)
    (hβ : 4 * 2 ^ 133 * (2 * rowItemBound B) ≤ 3 * Goldilocks.order ^ 3)
    (hγ : 4 * 2 ^ 133 * (2 * rowItemBound B * lenBound sys B) ≤ 3 * Goldilocks.order ^ 3)
    (hpin : 4 * 2 ^ 133 * (36 * B.rows) ≤ 3 * Goldilocks.order ^ 3)
    (hfslots : 32 ≤ fslots) (hslots : 63 ≤ slots) (hwidth : 32 ≤ width)
    (opY : Y → Equiv.Perm Y) (y0 : Y) (hopY : ∀ u, opY u y0 = u)
    {advU : ℕ → QState (X × (Y × W_aux)) → QState (X × (Y × W_aux))}
    (hAdvU : ∀ k, IsUnitary (advU k))
    {ψ0 : QState (X × (Y × W_aux))} (hψ0 : IsUnitState ψ0)
    {s Q Nv : ℕ} (hs : s ≤ 64) (hQ : Q + Nv ≤ 2 ^ (64 - s))
    (hNv : B.shards * shardQueriesPinnedSponge sys B 32 ≤ Nv)
    (attempt : X × (Y × W_aux) → PAttemptPruned Goldilocks GoldilocksExt3 Digest)
    [∀ H, DecidablePred (fun a : X × (Y × W_aux) =>
      batchPinnedPrunedSpongeAccepts s₀ starkModel sys true (bridge.oracleOf encQuery H)
        (attempt a) = true ∧
      BatchCoveredPinned sys B (attempt a) ∧
      BatchLogDegLE 23 (attempt a) ∧
      CompInDomain encQuery (batchComp s₀ starkModel sys B true (attempt a))
        (bridge.oracleOf encQuery H) ∧
      ¬ BatchHasWitness starkModel sys (attempt a))] :
    (1 / (Fintype.card (X → Y) : ℝ)) *
      ∑ H : X → Y,
        measProb (fun a : X × (Y × W_aux) =>
          batchPinnedPrunedSpongeAccepts s₀ starkModel sys true (bridge.oracleOf encQuery H)
            (attempt a) = true ∧
          BatchCoveredPinned sys B (attempt a) ∧
          BatchLogDegLE 23 (attempt a) ∧
          CompInDomain encQuery (batchComp s₀ starkModel sys B true (attempt a))
            (bridge.oracleOf encQuery H) ∧
          ¬ BatchHasWitness starkModel sys (attempt a))
        (runWithOracle H advU (permOracleV opY) ψ0 Q) ≤
      1 / (2 : ℝ) ^ (2 * s) := by
  have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
  have hlb : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
  have h27 : 23 + sys.fri.logBlowup = 27 := by rw [hlb]
  exact stdQro64_verifyBatchPinned_digest32_uncond_of_pinPcsStep_decay bridge encQuery hEnc hObs
    hObsSome hExtract s₀ starkModel sys (75 / 256) B true (fun _ => hcap)
    (maxLogDegVariant sys B N 23) (pinPcsMultiH sys 27 32 (75 / 256))
    (fun msgs chals h => sdoomedPinnedL_pinPcsMulti_of_pinPcsMultiH_k32 sys B N 23 (75 / 256)
      hpreH msgs chals (by rw [h27]; exact h))
    (BatchLogDegLE 23)
    (fun a _ hdeg hpre => maxLogDegVariant_dec0_of_batchLogDeg hN hNp a hdeg hpre)
    (maxLogDegVariant_shard_of_bounds hN hNp)
    hplain Fp3Model.two_ne_zero hmainW hfixed hheightOk
    (by norm_num) (by norm_num) (by rw [hlb]; norm_num) (L := 9) (by rw [hlb]; norm_num)
    (by positivity) hfslots
    (pinPcsStep_multiH_ep1Fast_75_133_k sys hfri le_rfl hfslots hslots hwidth)
    (roundErrP_ep1Fast_le_133 sys B hC hZ hβ hγ hpin) (by positivity) le_rfl
    opY y0 hopY hAdvU hψ0 hs hQ hNv attempt
    (fun a => ¬ BatchHasWitness starkModel sys a)
    (fun l f a => batchViolatesPinnedJ_of_not_batchHasWitness s₀ starkModel sys (75 / 256) l f a)

/-- Checked unconditional 64-bit standard-QRO soundness for Endpoint 1 `compact400KBFast`
(zero `hAcc`, arbitrary `sys.maxLogDegree`, no static `hk`). -/
theorem stdQro64_verifyBatchTensorMultiArityPinned_ep1Fast_uncond_checked [DecidableEq Y]
    (bridge : SpongeDbBridge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width X Y)
    (encQuery : SpongeQuery (SpongeStarkMsg Goldilocks GoldilocksExt3 Digest) Digest
      (HashQuery Fp3Model Digest) → Option X)
    (hEnc : ∀ q x, encQuery q = some x → bridge.decQuery x = some q)
    (hObs : ∀ (x : X) (z : Digest),
      FractionLE (fun y : Y => bridge.obs x y = some z) (1 / (Fintype.card Digest : ℝ)))
    (hObsSome : ∀ x y, (bridge.decQuery x).isSome → (bridge.obs x y).isSome)
    (hExtract : ∀ (p : UTensorAns Fp3Model fslots slots width → Prop) (e : ℝ),
      FractionLE p e → FractionLE (fun y : Y => p (bridge.extractChal y)) e)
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
    (opY : Y → Equiv.Perm Y) (y0 : Y) (hopY : ∀ u, opY u y0 = u)
    {advU : ℕ → QState (X × (Y × W_aux)) → QState (X × (Y × W_aux))}
    (hAdvU : ∀ k, IsUnitary (advU k))
    {ψ0 : QState (X × (Y × W_aux))} (hψ0 : IsUnitState ψ0)
    {Q Nv : ℕ} (hQ : Q + Nv ≤ 2 ^ 64)
    (hNv : B.toBounds.shards * shardQueriesPinnedSponge sys B.toBounds 32 ≤ Nv)
    (attempt : X × (Y × W_aux) → PAttemptPruned Goldilocks GoldilocksExt3 Digest)
    [∀ H, DecidablePred (fun a : X × (Y × W_aux) =>
      batchPinnedPrunedSpongeAccepts s₀ starkModel sys true (bridge.oracleOf encQuery H)
        (attempt a) = true ∧
      BatchCoveredPinned sys B.toBounds (attempt a) ∧
      BatchLogDegLE 23 (attempt a) ∧
      CompInDomain encQuery (batchComp s₀ starkModel sys B.toBounds true (attempt a))
        (bridge.oracleOf encQuery H) ∧
      ¬ BatchHasWitness starkModel sys (attempt a))] :
    (1 / (Fintype.card (X → Y) : ℝ)) *
      ∑ H : X → Y,
        measProb (fun a : X × (Y × W_aux) =>
          batchPinnedPrunedSpongeAccepts s₀ starkModel sys true (bridge.oracleOf encQuery H)
            (attempt a) = true ∧
          BatchCoveredPinned sys B.toBounds (attempt a) ∧
          BatchLogDegLE 23 (attempt a) ∧
          CompInDomain encQuery (batchComp s₀ starkModel sys B.toBounds true (attempt a))
            (bridge.oracleOf encQuery H) ∧
          ¬ BatchHasWitness starkModel sys (attempt a))
        (runWithOracle H advU (permOracleV opY) ψ0 Q) ≤
      ((Q + Nv : ℝ) / 2 ^ 64) ^ 2 := by
  obtain ⟨hfixed, hheightOk, hplainArr⟩ := System.admissible_sound hadm
  have hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain :=
    fun c hc => hplainArr c (Array.mem_toList_iff.mp hc)
  have hmainW : ∀ c ∈ sys.circuits.toList, 0 < c.mainWidth :=
    Admissible.mainWidthOk_sound hmainOk
  obtain ⟨hc, hl, hs, hcl, hm, hlen⟩ := Admissible.le_boundsMax sys B
  have hN : BoundsLE sys B.toBounds (Admissible.boundsMax sys B) := ⟨hc, hl, hs, hcl, hm, hlen⟩
  exact stdQro64_verifyBatchTensorMultiArityPinned_ep1Fast_uncond bridge encQuery hEnc hObs hObsSome
    hExtract s₀ sys B.toBounds hfri hpreH hplain hmainW hfixed hheightOk hN hNp hC hZ hβ hγ hpin
    hfslots hslots hwidth opY y0 hopY hAdvU hψ0 hQ hNv attempt

end Ep1FastProdUncond64

/-! ### 3D. Endpoint 1 `ultraCompact400KBZk` — Decoded Production Keys (`maxLogDegree` Arbitrary) &
Unconditional Standard-QRO (`θ = 139 / 512`, `L = 18`, `Dmax = 21`, `Kmax = 19`) -/

section Ep1CompactProdUncond64

variable {fslots slots width : ℕ}
  {W W_aux X Y : Type} [Fintype W] [Fintype W_aux] [Fintype X] [DecidableEq X]
  [Fintype Y] [Nonempty Y]

/-- **Decoded-key 64-bit QROM soundness for Endpoint 1 `ultraCompact400KBZk`** for ANY
`sys.maxLogDegree` (including real decoded EP1 keys with `sys.maxLogDegree = 28`), over batches
with active trace log-degrees `≤ 21` and `kCol + kOpen ≤ 19`. -/
theorem qrom64_verifyBatchTensorMultiArityPinned_ep1Compact_prod
    (bridge : SpongeDbBridge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width X Y)
    (hObs : ∀ (x : X) (z : Digest),
      FractionLE (fun y : Y => bridge.obs x y = some z) (1 / (Fintype.card Digest : ℝ)))
    (hExtract : ∀ (p : UTensorAns Fp3Model fslots slots width → Prop) (e : ℝ),
      FractionLE p e → FractionLE (fun y : Y => p (bridge.extractChal y)) e)
    (s₀ : Digest) (sys : System Goldilocks Digest) (B : Bounds)
    (hfri : sys.fri = FriParams.ultraCompact400KBZk)
    (hpreH : ∀ ci, Nat.log2 (sys.circuits.getD ci default).preprocessedHeight ≤ 21)
    (hk : tensorNumChallenges (maxWidthBound sys 3) +
        tensorNumChallenges (9 * sys.circuits.size) ≤ 19)
    (hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain)
    (hmainW : ∀ c ∈ sys.circuits.toList, 0 < c.mainWidth)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    {N : ℕ} (hN : BoundsLE sys B N) (hNp : N < Goldilocks.order)
    (hC : 4 * 2 ^ 133 * (18 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 133 * (18 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 3)
    (hβ : 4 * 2 ^ 133 * (2 * rowItemBound B) ≤ 3 * Goldilocks.order ^ 3)
    (hγ : 4 * 2 ^ 133 * (2 * rowItemBound B * lenBound sys B) ≤ 3 * Goldilocks.order ^ 3)
    (hpin : 4 * 2 ^ 133 * (153 * B.rows) ≤ 3 * Goldilocks.order ^ 3)
    (hfslots : 32 ≤ fslots) (hslots : 56 ≤ slots) (hwidth : 32 ≤ width)
    {V : X → Y → QState W → QState W} (hV : ∀ x u, IsUnitary (V x u))
    (alg : QQueryAlgorithm (X × W) X Y)
    (hO : ∀ k, alg.oracleU k = compressedOracle V)
    {Q Nv : ℕ} (hQ : Q + Nv ≤ 2 ^ 64)
    (attempt : X × W → PAttemptPruned Goldilocks GoldilocksExt3 Digest)
    [DecidablePred (ForgePinnedWith bridge s₀ starkModel sys (139 / 512) B true
      (BatchLogDegLE 21) attempt)] :
    measProb (ForgePinnedWith bridge s₀ starkModel sys (139 / 512) B true
        (BatchLogDegLE 21) attempt) (runAlg alg (Q + Nv)) ≤
      ((Q + Nv : ℝ) / 2 ^ 64) ^ 2 := by
  have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
  have hlb : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
  have h25 : 21 + sys.fri.logBlowup = 25 := by rw [hlb]
  exact qrom64_verifyBatchPinned_digest32_of_pinPcsStep bridge hObs hExtract s₀ starkModel sys
    (139 / 512) B true (fun _ => hcap)
    (maxLogDegVariant sys B N 21) (pinPcsMultiH sys 25 19 (139 / 512))
    (fun msgs chals h => sdoomedPinnedL_pinPcsMulti_of_pinPcsMultiH sys B N 21 19 (139 / 512)
      hpreH hk msgs chals (by rw [h25]; exact h))
    (BatchLogDegLE 21)
    (fun a _ hdeg hpre => maxLogDegVariant_dec0_of_batchLogDeg hN hNp a hdeg hpre)
    (maxLogDegVariant_shard_of_bounds hN hNp)
    hplain Fp3Model.two_ne_zero hmainW hfixed hheightOk
    (by norm_num) (by norm_num) (by rw [hlb]; norm_num) (L := 18) (by rw [hlb]; norm_num)
    (by positivity) hfslots
    (pinPcsStep_multiH_ep1Compact_139_133_k sys hfri le_rfl hfslots hslots hwidth)
    (roundErrP_ep1Compact_le_133 sys B hC hZ hβ hγ hpin) (by positivity) le_rfl hV alg hO hQ
    attempt

/-- Strict sub-unit (`< 1`) decoded-key 64-bit QROM corollary for Endpoint 1 `ultraCompact400KBZk`. -/
theorem qrom64_verifyBatchTensorMultiArityPinned_ep1Compact_prod_sub_one
    (bridge : SpongeDbBridge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width X Y)
    (hObs : ∀ (x : X) (z : Digest),
      FractionLE (fun y : Y => bridge.obs x y = some z) (1 / (Fintype.card Digest : ℝ)))
    (hExtract : ∀ (p : UTensorAns Fp3Model fslots slots width → Prop) (e : ℝ),
      FractionLE p e → FractionLE (fun y : Y => p (bridge.extractChal y)) e)
    (s₀ : Digest) (sys : System Goldilocks Digest) (B : Bounds)
    (hfri : sys.fri = FriParams.ultraCompact400KBZk)
    (hpreH : ∀ ci, Nat.log2 (sys.circuits.getD ci default).preprocessedHeight ≤ 21)
    (hk : tensorNumChallenges (maxWidthBound sys 3) +
        tensorNumChallenges (9 * sys.circuits.size) ≤ 19)
    (hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain)
    (hmainW : ∀ c ∈ sys.circuits.toList, 0 < c.mainWidth)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    {N : ℕ} (hN : BoundsLE sys B N) (hNp : N < Goldilocks.order)
    (hC : 4 * 2 ^ 133 * (18 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 133 * (18 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 3)
    (hβ : 4 * 2 ^ 133 * (2 * rowItemBound B) ≤ 3 * Goldilocks.order ^ 3)
    (hγ : 4 * 2 ^ 133 * (2 * rowItemBound B * lenBound sys B) ≤ 3 * Goldilocks.order ^ 3)
    (hpin : 4 * 2 ^ 133 * (153 * B.rows) ≤ 3 * Goldilocks.order ^ 3)
    (hfslots : 32 ≤ fslots) (hslots : 56 ≤ slots) (hwidth : 32 ≤ width)
    {V : X → Y → QState W → QState W} (hV : ∀ x u, IsUnitary (V x u))
    (alg : QQueryAlgorithm (X × W) X Y)
    (hO : ∀ k, alg.oracleU k = compressedOracle V)
    {Q Nv : ℕ} (hQ : Q + Nv ≤ 2 ^ 64)
    (attempt : X × W → PAttemptPruned Goldilocks GoldilocksExt3 Digest)
    [DecidablePred (ForgePinnedWith bridge s₀ starkModel sys (139 / 512) B true
      (BatchLogDegLE 21) attempt)] :
    measProb (ForgePinnedWith bridge s₀ starkModel sys (139 / 512) B true
        (BatchLogDegLE 21) attempt) (runAlg alg (Q + Nv)) < 1 := by
  have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
  have hlb : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
  have h25 : 21 + sys.fri.logBlowup = 25 := by rw [hlb]
  exact qrom64_verifyBatchPinned_digest32_of_pinPcsStep_sub_one bridge hObs hExtract s₀ starkModel
    sys (139 / 512) B true (fun _ => hcap)
    (maxLogDegVariant sys B N 21) (pinPcsMultiH sys 25 19 (139 / 512))
    (fun msgs chals h => sdoomedPinnedL_pinPcsMulti_of_pinPcsMultiH sys B N 21 19 (139 / 512)
      hpreH hk msgs chals (by rw [h25]; exact h))
    (BatchLogDegLE 21)
    (fun a _ hdeg hpre => maxLogDegVariant_dec0_of_batchLogDeg hN hNp a hdeg hpre)
    (maxLogDegVariant_shard_of_bounds hN hNp)
    hplain Fp3Model.two_ne_zero hmainW hfixed hheightOk
    (by norm_num) (by norm_num) (by rw [hlb]; norm_num) (L := 18) (by rw [hlb]; norm_num)
    (by positivity) hfslots
    (pinPcsStep_multiH_ep1Compact_139_133_k sys hfri le_rfl hfslots hslots hwidth)
    (roundErrP_ep1Compact_le_133 sys B hC hZ hβ hγ hpin) (by positivity) le_rfl hV alg hO hQ
    attempt

/-- Quadratic advantage decay (`≤ 1 / 2 ^ (2 * s)`) decoded-key 64-bit QROM corollary for
Endpoint 1 `ultraCompact400KBZk`. -/
theorem qrom64_verifyBatchTensorMultiArityPinned_ep1Compact_prod_decay
    (bridge : SpongeDbBridge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width X Y)
    (hObs : ∀ (x : X) (z : Digest),
      FractionLE (fun y : Y => bridge.obs x y = some z) (1 / (Fintype.card Digest : ℝ)))
    (hExtract : ∀ (p : UTensorAns Fp3Model fslots slots width → Prop) (e : ℝ),
      FractionLE p e → FractionLE (fun y : Y => p (bridge.extractChal y)) e)
    (s₀ : Digest) (sys : System Goldilocks Digest) (B : Bounds)
    (hfri : sys.fri = FriParams.ultraCompact400KBZk)
    (hpreH : ∀ ci, Nat.log2 (sys.circuits.getD ci default).preprocessedHeight ≤ 21)
    (hk : tensorNumChallenges (maxWidthBound sys 3) +
        tensorNumChallenges (9 * sys.circuits.size) ≤ 19)
    (hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain)
    (hmainW : ∀ c ∈ sys.circuits.toList, 0 < c.mainWidth)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    {N : ℕ} (hN : BoundsLE sys B N) (hNp : N < Goldilocks.order)
    (hC : 4 * 2 ^ 133 * (18 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 133 * (18 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 3)
    (hβ : 4 * 2 ^ 133 * (2 * rowItemBound B) ≤ 3 * Goldilocks.order ^ 3)
    (hγ : 4 * 2 ^ 133 * (2 * rowItemBound B * lenBound sys B) ≤ 3 * Goldilocks.order ^ 3)
    (hpin : 4 * 2 ^ 133 * (153 * B.rows) ≤ 3 * Goldilocks.order ^ 3)
    (hfslots : 32 ≤ fslots) (hslots : 56 ≤ slots) (hwidth : 32 ≤ width)
    {V : X → Y → QState W → QState W} (hV : ∀ x u, IsUnitary (V x u))
    (alg : QQueryAlgorithm (X × W) X Y)
    (hO : ∀ k, alg.oracleU k = compressedOracle V)
    {s Q Nv : ℕ} (hs : s ≤ 64) (hQ : Q + Nv ≤ 2 ^ (64 - s))
    (attempt : X × W → PAttemptPruned Goldilocks GoldilocksExt3 Digest)
    [DecidablePred (ForgePinnedWith bridge s₀ starkModel sys (139 / 512) B true
      (BatchLogDegLE 21) attempt)] :
    measProb (ForgePinnedWith bridge s₀ starkModel sys (139 / 512) B true
        (BatchLogDegLE 21) attempt) (runAlg alg (Q + Nv)) ≤
      1 / (2 : ℝ) ^ (2 * s) := by
  have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
  have hlb : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
  have h25 : 21 + sys.fri.logBlowup = 25 := by rw [hlb]
  exact qrom64_verifyBatchPinned_digest32_of_pinPcsStep_decay bridge hObs hExtract s₀ starkModel
    sys (139 / 512) B true (fun _ => hcap)
    (maxLogDegVariant sys B N 21) (pinPcsMultiH sys 25 19 (139 / 512))
    (fun msgs chals h => sdoomedPinnedL_pinPcsMulti_of_pinPcsMultiH sys B N 21 19 (139 / 512)
      hpreH hk msgs chals (by rw [h25]; exact h))
    (BatchLogDegLE 21)
    (fun a _ hdeg hpre => maxLogDegVariant_dec0_of_batchLogDeg hN hNp a hdeg hpre)
    (maxLogDegVariant_shard_of_bounds hN hNp)
    hplain Fp3Model.two_ne_zero hmainW hfixed hheightOk
    (by norm_num) (by norm_num) (by rw [hlb]; norm_num) (L := 18) (by rw [hlb]; norm_num)
    (by positivity) hfslots
    (pinPcsStep_multiH_ep1Compact_139_133_k sys hfri le_rfl hfslots hslots hwidth)
    (roundErrP_ep1Compact_le_133 sys B hC hZ hβ hγ hpin) (by positivity) le_rfl hV alg hO hs hQ
    attempt

/-- Checked decoded-key 64-bit QROM soundness for Endpoint 1 `ultraCompact400KBZk` (arbitrary
`sys.maxLogDegree`). -/
theorem qrom64_verifyBatchTensorMultiArityPinned_ep1Compact_prod_checked
    (bridge : SpongeDbBridge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width X Y)
    (hObs : ∀ (x : X) (z : Digest),
      FractionLE (fun y : Y => bridge.obs x y = some z) (1 / (Fintype.card Digest : ℝ)))
    (hExtract : ∀ (p : UTensorAns Fp3Model fslots slots width → Prop) (e : ℝ),
      FractionLE p e → FractionLE (fun y : Y => p (bridge.extractChal y)) e)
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
    {V : X → Y → QState W → QState W} (hV : ∀ x u, IsUnitary (V x u))
    (alg : QQueryAlgorithm (X × W) X Y)
    (hO : ∀ k, alg.oracleU k = compressedOracle V)
    {Q Nv : ℕ} (hQ : Q + Nv ≤ 2 ^ 64)
    (attempt : X × W → PAttemptPruned Goldilocks GoldilocksExt3 Digest)
    [DecidablePred (ForgePinnedWith bridge s₀ starkModel sys (139 / 512) B.toBounds true
      (BatchLogDegLE 21) attempt)] :
    measProb (ForgePinnedWith bridge s₀ starkModel sys (139 / 512) B.toBounds true
        (BatchLogDegLE 21) attempt) (runAlg alg (Q + Nv)) ≤
      ((Q + Nv : ℝ) / 2 ^ 64) ^ 2 := by
  obtain ⟨hfixed, hheightOk, hplainArr⟩ := System.admissible_sound hadm
  have hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain :=
    fun c hc => hplainArr c (Array.mem_toList_iff.mp hc)
  have hmainW : ∀ c ∈ sys.circuits.toList, 0 < c.mainWidth :=
    Admissible.mainWidthOk_sound hmainOk
  obtain ⟨hc, hl, hs, hcl, hm, hlen⟩ := Admissible.le_boundsMax sys B
  have hN : BoundsLE sys B.toBounds (Admissible.boundsMax sys B) := ⟨hc, hl, hs, hcl, hm, hlen⟩
  exact qrom64_verifyBatchTensorMultiArityPinned_ep1Compact_prod bridge hObs hExtract s₀ sys
    B.toBounds hfri hpreH hk hplain hmainW hfixed hheightOk hN hNp hC hZ hβ hγ hpin hfslots hslots
    hwidth hV alg hO hQ attempt

/-- **Unconditional 64-Bit Standard-QRO Soundness for Endpoint 1 `ultraCompact400KBZk`** —
ZERO assumed `hAcc`, ZERO `sys.maxLogDegree ≤ 21` restriction (admits real decoded EP1 keys with
`sys.maxLogDegree = 28`), over batches with active trace log-degrees `≤ 21` and
`kCol + kOpen ≤ 19`. -/
theorem stdQro64_verifyBatchTensorMultiArityPinned_ep1Compact_uncond [DecidableEq Y]
    (bridge : SpongeDbBridge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width X Y)
    (encQuery : SpongeQuery (SpongeStarkMsg Goldilocks GoldilocksExt3 Digest) Digest
      (HashQuery Fp3Model Digest) → Option X)
    (hEnc : ∀ q x, encQuery q = some x → bridge.decQuery x = some q)
    (hObs : ∀ (x : X) (z : Digest),
      FractionLE (fun y : Y => bridge.obs x y = some z) (1 / (Fintype.card Digest : ℝ)))
    (hObsSome : ∀ x y, (bridge.decQuery x).isSome → (bridge.obs x y).isSome)
    (hExtract : ∀ (p : UTensorAns Fp3Model fslots slots width → Prop) (e : ℝ),
      FractionLE p e → FractionLE (fun y : Y => p (bridge.extractChal y)) e)
    (s₀ : Digest) (sys : System Goldilocks Digest) (B : Bounds)
    (hfri : sys.fri = FriParams.ultraCompact400KBZk)
    (hpreH : ∀ ci, Nat.log2 (sys.circuits.getD ci default).preprocessedHeight ≤ 21)
    (hk : tensorNumChallenges (maxWidthBound sys 3) +
        tensorNumChallenges (9 * sys.circuits.size) ≤ 19)
    (hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain)
    (hmainW : ∀ c ∈ sys.circuits.toList, 0 < c.mainWidth)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    {N : ℕ} (hN : BoundsLE sys B N) (hNp : N < Goldilocks.order)
    (hC : 4 * 2 ^ 133 * (18 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 133 * (18 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 3)
    (hβ : 4 * 2 ^ 133 * (2 * rowItemBound B) ≤ 3 * Goldilocks.order ^ 3)
    (hγ : 4 * 2 ^ 133 * (2 * rowItemBound B * lenBound sys B) ≤ 3 * Goldilocks.order ^ 3)
    (hpin : 4 * 2 ^ 133 * (153 * B.rows) ≤ 3 * Goldilocks.order ^ 3)
    (hfslots : 32 ≤ fslots) (hslots : 56 ≤ slots) (hwidth : 32 ≤ width)
    (opY : Y → Equiv.Perm Y) (y0 : Y) (hopY : ∀ u, opY u y0 = u)
    {advU : ℕ → QState (X × (Y × W_aux)) → QState (X × (Y × W_aux))}
    (hAdvU : ∀ k, IsUnitary (advU k))
    {ψ0 : QState (X × (Y × W_aux))} (hψ0 : IsUnitState ψ0)
    {Q Nv : ℕ} (hQ : Q + Nv ≤ 2 ^ 64)
    (hNv : B.shards * shardQueriesPinnedSponge sys B 32 ≤ Nv)
    (attempt : X × (Y × W_aux) → PAttemptPruned Goldilocks GoldilocksExt3 Digest)
    [∀ H, DecidablePred (fun a : X × (Y × W_aux) =>
      batchPinnedPrunedSpongeAccepts s₀ starkModel sys true (bridge.oracleOf encQuery H)
        (attempt a) = true ∧
      BatchCoveredPinned sys B (attempt a) ∧
      BatchLogDegLE 21 (attempt a) ∧
      CompInDomain encQuery (batchComp s₀ starkModel sys B true (attempt a))
        (bridge.oracleOf encQuery H) ∧
      ¬ BatchHasWitness starkModel sys (attempt a))] :
    (1 / (Fintype.card (X → Y) : ℝ)) *
      ∑ H : X → Y,
        measProb (fun a : X × (Y × W_aux) =>
          batchPinnedPrunedSpongeAccepts s₀ starkModel sys true (bridge.oracleOf encQuery H)
            (attempt a) = true ∧
          BatchCoveredPinned sys B (attempt a) ∧
          BatchLogDegLE 21 (attempt a) ∧
          CompInDomain encQuery (batchComp s₀ starkModel sys B true (attempt a))
            (bridge.oracleOf encQuery H) ∧
          ¬ BatchHasWitness starkModel sys (attempt a))
        (runWithOracle H advU (permOracleV opY) ψ0 Q) ≤
      ((Q + Nv : ℝ) / 2 ^ 64) ^ 2 := by
  have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
  have hlb : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
  have h25 : 21 + sys.fri.logBlowup = 25 := by rw [hlb]
  exact stdQro64_verifyBatchPinned_digest32_uncond_of_pinPcsStep bridge encQuery hEnc hObs hObsSome
    hExtract s₀ starkModel sys (139 / 512) B true (fun _ => hcap)
    (maxLogDegVariant sys B N 21) (pinPcsMultiH sys 25 19 (139 / 512))
    (fun msgs chals h => sdoomedPinnedL_pinPcsMulti_of_pinPcsMultiH sys B N 21 19 (139 / 512)
      hpreH hk msgs chals (by rw [h25]; exact h))
    (BatchLogDegLE 21)
    (fun a _ hdeg hpre => maxLogDegVariant_dec0_of_batchLogDeg hN hNp a hdeg hpre)
    (maxLogDegVariant_shard_of_bounds hN hNp)
    hplain Fp3Model.two_ne_zero hmainW hfixed hheightOk
    (by norm_num) (by norm_num) (by rw [hlb]; norm_num) (L := 18) (by rw [hlb]; norm_num)
    (by positivity) hfslots
    (pinPcsStep_multiH_ep1Compact_139_133_k sys hfri le_rfl hfslots hslots hwidth)
    (roundErrP_ep1Compact_le_133 sys B hC hZ hβ hγ hpin) (by positivity) le_rfl
    opY y0 hopY hAdvU hψ0 hQ hNv attempt
    (fun a => ¬ BatchHasWitness starkModel sys a)
    (fun l f a => batchViolatesPinnedJ_of_not_batchHasWitness s₀ starkModel sys (139 / 512) l f a)

/-- Strict sub-unit (`< 1`) unconditional standard-QRO corollary for Endpoint 1
`ultraCompact400KBZk`. -/
theorem stdQro64_verifyBatchTensorMultiArityPinned_ep1Compact_uncond_sub_one [DecidableEq Y]
    (bridge : SpongeDbBridge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width X Y)
    (encQuery : SpongeQuery (SpongeStarkMsg Goldilocks GoldilocksExt3 Digest) Digest
      (HashQuery Fp3Model Digest) → Option X)
    (hEnc : ∀ q x, encQuery q = some x → bridge.decQuery x = some q)
    (hObs : ∀ (x : X) (z : Digest),
      FractionLE (fun y : Y => bridge.obs x y = some z) (1 / (Fintype.card Digest : ℝ)))
    (hObsSome : ∀ x y, (bridge.decQuery x).isSome → (bridge.obs x y).isSome)
    (hExtract : ∀ (p : UTensorAns Fp3Model fslots slots width → Prop) (e : ℝ),
      FractionLE p e → FractionLE (fun y : Y => p (bridge.extractChal y)) e)
    (s₀ : Digest) (sys : System Goldilocks Digest) (B : Bounds)
    (hfri : sys.fri = FriParams.ultraCompact400KBZk)
    (hpreH : ∀ ci, Nat.log2 (sys.circuits.getD ci default).preprocessedHeight ≤ 21)
    (hk : tensorNumChallenges (maxWidthBound sys 3) +
        tensorNumChallenges (9 * sys.circuits.size) ≤ 19)
    (hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain)
    (hmainW : ∀ c ∈ sys.circuits.toList, 0 < c.mainWidth)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    {N : ℕ} (hN : BoundsLE sys B N) (hNp : N < Goldilocks.order)
    (hC : 4 * 2 ^ 133 * (18 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 133 * (18 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 3)
    (hβ : 4 * 2 ^ 133 * (2 * rowItemBound B) ≤ 3 * Goldilocks.order ^ 3)
    (hγ : 4 * 2 ^ 133 * (2 * rowItemBound B * lenBound sys B) ≤ 3 * Goldilocks.order ^ 3)
    (hpin : 4 * 2 ^ 133 * (153 * B.rows) ≤ 3 * Goldilocks.order ^ 3)
    (hfslots : 32 ≤ fslots) (hslots : 56 ≤ slots) (hwidth : 32 ≤ width)
    (opY : Y → Equiv.Perm Y) (y0 : Y) (hopY : ∀ u, opY u y0 = u)
    {advU : ℕ → QState (X × (Y × W_aux)) → QState (X × (Y × W_aux))}
    (hAdvU : ∀ k, IsUnitary (advU k))
    {ψ0 : QState (X × (Y × W_aux))} (hψ0 : IsUnitState ψ0)
    {Q Nv : ℕ} (hQ : Q + Nv ≤ 2 ^ 64)
    (hNv : B.shards * shardQueriesPinnedSponge sys B 32 ≤ Nv)
    (attempt : X × (Y × W_aux) → PAttemptPruned Goldilocks GoldilocksExt3 Digest)
    [∀ H, DecidablePred (fun a : X × (Y × W_aux) =>
      batchPinnedPrunedSpongeAccepts s₀ starkModel sys true (bridge.oracleOf encQuery H)
        (attempt a) = true ∧
      BatchCoveredPinned sys B (attempt a) ∧
      BatchLogDegLE 21 (attempt a) ∧
      CompInDomain encQuery (batchComp s₀ starkModel sys B true (attempt a))
        (bridge.oracleOf encQuery H) ∧
      ¬ BatchHasWitness starkModel sys (attempt a))] :
    (1 / (Fintype.card (X → Y) : ℝ)) *
      ∑ H : X → Y,
        measProb (fun a : X × (Y × W_aux) =>
          batchPinnedPrunedSpongeAccepts s₀ starkModel sys true (bridge.oracleOf encQuery H)
            (attempt a) = true ∧
          BatchCoveredPinned sys B (attempt a) ∧
          BatchLogDegLE 21 (attempt a) ∧
          CompInDomain encQuery (batchComp s₀ starkModel sys B true (attempt a))
            (bridge.oracleOf encQuery H) ∧
          ¬ BatchHasWitness starkModel sys (attempt a))
        (runWithOracle H advU (permOracleV opY) ψ0 Q) < 1 := by
  have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
  have hlb : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
  have h25 : 21 + sys.fri.logBlowup = 25 := by rw [hlb]
  exact stdQro64_verifyBatchPinned_digest32_uncond_of_pinPcsStep_sub_one bridge encQuery hEnc hObs
    hObsSome hExtract s₀ starkModel sys (139 / 512) B true (fun _ => hcap)
    (maxLogDegVariant sys B N 21) (pinPcsMultiH sys 25 19 (139 / 512))
    (fun msgs chals h => sdoomedPinnedL_pinPcsMulti_of_pinPcsMultiH sys B N 21 19 (139 / 512)
      hpreH hk msgs chals (by rw [h25]; exact h))
    (BatchLogDegLE 21)
    (fun a _ hdeg hpre => maxLogDegVariant_dec0_of_batchLogDeg hN hNp a hdeg hpre)
    (maxLogDegVariant_shard_of_bounds hN hNp)
    hplain Fp3Model.two_ne_zero hmainW hfixed hheightOk
    (by norm_num) (by norm_num) (by rw [hlb]; norm_num) (L := 18) (by rw [hlb]; norm_num)
    (by positivity) hfslots
    (pinPcsStep_multiH_ep1Compact_139_133_k sys hfri le_rfl hfslots hslots hwidth)
    (roundErrP_ep1Compact_le_133 sys B hC hZ hβ hγ hpin) (by positivity) le_rfl
    opY y0 hopY hAdvU hψ0 hQ hNv attempt
    (fun a => ¬ BatchHasWitness starkModel sys a)
    (fun l f a => batchViolatesPinnedJ_of_not_batchHasWitness s₀ starkModel sys (139 / 512) l f a)

/-- Quadratic advantage decay (`≤ 1 / 2 ^ (2 * s)`) unconditional standard-QRO corollary for
Endpoint 1 `ultraCompact400KBZk`. -/
theorem stdQro64_verifyBatchTensorMultiArityPinned_ep1Compact_uncond_decay [DecidableEq Y]
    (bridge : SpongeDbBridge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width X Y)
    (encQuery : SpongeQuery (SpongeStarkMsg Goldilocks GoldilocksExt3 Digest) Digest
      (HashQuery Fp3Model Digest) → Option X)
    (hEnc : ∀ q x, encQuery q = some x → bridge.decQuery x = some q)
    (hObs : ∀ (x : X) (z : Digest),
      FractionLE (fun y : Y => bridge.obs x y = some z) (1 / (Fintype.card Digest : ℝ)))
    (hObsSome : ∀ x y, (bridge.decQuery x).isSome → (bridge.obs x y).isSome)
    (hExtract : ∀ (p : UTensorAns Fp3Model fslots slots width → Prop) (e : ℝ),
      FractionLE p e → FractionLE (fun y : Y => p (bridge.extractChal y)) e)
    (s₀ : Digest) (sys : System Goldilocks Digest) (B : Bounds)
    (hfri : sys.fri = FriParams.ultraCompact400KBZk)
    (hpreH : ∀ ci, Nat.log2 (sys.circuits.getD ci default).preprocessedHeight ≤ 21)
    (hk : tensorNumChallenges (maxWidthBound sys 3) +
        tensorNumChallenges (9 * sys.circuits.size) ≤ 19)
    (hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain)
    (hmainW : ∀ c ∈ sys.circuits.toList, 0 < c.mainWidth)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    {N : ℕ} (hN : BoundsLE sys B N) (hNp : N < Goldilocks.order)
    (hC : 4 * 2 ^ 133 * (18 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 133 * (18 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 3)
    (hβ : 4 * 2 ^ 133 * (2 * rowItemBound B) ≤ 3 * Goldilocks.order ^ 3)
    (hγ : 4 * 2 ^ 133 * (2 * rowItemBound B * lenBound sys B) ≤ 3 * Goldilocks.order ^ 3)
    (hpin : 4 * 2 ^ 133 * (153 * B.rows) ≤ 3 * Goldilocks.order ^ 3)
    (hfslots : 32 ≤ fslots) (hslots : 56 ≤ slots) (hwidth : 32 ≤ width)
    (opY : Y → Equiv.Perm Y) (y0 : Y) (hopY : ∀ u, opY u y0 = u)
    {advU : ℕ → QState (X × (Y × W_aux)) → QState (X × (Y × W_aux))}
    (hAdvU : ∀ k, IsUnitary (advU k))
    {ψ0 : QState (X × (Y × W_aux))} (hψ0 : IsUnitState ψ0)
    {s Q Nv : ℕ} (hs : s ≤ 64) (hQ : Q + Nv ≤ 2 ^ (64 - s))
    (hNv : B.shards * shardQueriesPinnedSponge sys B 32 ≤ Nv)
    (attempt : X × (Y × W_aux) → PAttemptPruned Goldilocks GoldilocksExt3 Digest)
    [∀ H, DecidablePred (fun a : X × (Y × W_aux) =>
      batchPinnedPrunedSpongeAccepts s₀ starkModel sys true (bridge.oracleOf encQuery H)
        (attempt a) = true ∧
      BatchCoveredPinned sys B (attempt a) ∧
      BatchLogDegLE 21 (attempt a) ∧
      CompInDomain encQuery (batchComp s₀ starkModel sys B true (attempt a))
        (bridge.oracleOf encQuery H) ∧
      ¬ BatchHasWitness starkModel sys (attempt a))] :
    (1 / (Fintype.card (X → Y) : ℝ)) *
      ∑ H : X → Y,
        measProb (fun a : X × (Y × W_aux) =>
          batchPinnedPrunedSpongeAccepts s₀ starkModel sys true (bridge.oracleOf encQuery H)
            (attempt a) = true ∧
          BatchCoveredPinned sys B (attempt a) ∧
          BatchLogDegLE 21 (attempt a) ∧
          CompInDomain encQuery (batchComp s₀ starkModel sys B true (attempt a))
            (bridge.oracleOf encQuery H) ∧
          ¬ BatchHasWitness starkModel sys (attempt a))
        (runWithOracle H advU (permOracleV opY) ψ0 Q) ≤
      1 / (2 : ℝ) ^ (2 * s) := by
  have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
  have hlb : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
  have h25 : 21 + sys.fri.logBlowup = 25 := by rw [hlb]
  exact stdQro64_verifyBatchPinned_digest32_uncond_of_pinPcsStep_decay bridge encQuery hEnc hObs
    hObsSome hExtract s₀ starkModel sys (139 / 512) B true (fun _ => hcap)
    (maxLogDegVariant sys B N 21) (pinPcsMultiH sys 25 19 (139 / 512))
    (fun msgs chals h => sdoomedPinnedL_pinPcsMulti_of_pinPcsMultiH sys B N 21 19 (139 / 512)
      hpreH hk msgs chals (by rw [h25]; exact h))
    (BatchLogDegLE 21)
    (fun a _ hdeg hpre => maxLogDegVariant_dec0_of_batchLogDeg hN hNp a hdeg hpre)
    (maxLogDegVariant_shard_of_bounds hN hNp)
    hplain Fp3Model.two_ne_zero hmainW hfixed hheightOk
    (by norm_num) (by norm_num) (by rw [hlb]; norm_num) (L := 18) (by rw [hlb]; norm_num)
    (by positivity) hfslots
    (pinPcsStep_multiH_ep1Compact_139_133_k sys hfri le_rfl hfslots hslots hwidth)
    (roundErrP_ep1Compact_le_133 sys B hC hZ hβ hγ hpin) (by positivity) le_rfl
    opY y0 hopY hAdvU hψ0 hs hQ hNv attempt
    (fun a => ¬ BatchHasWitness starkModel sys a)
    (fun l f a => batchViolatesPinnedJ_of_not_batchHasWitness s₀ starkModel sys (139 / 512) l f a)

/-- Checked unconditional 64-bit standard-QRO soundness for Endpoint 1 `ultraCompact400KBZk`
(zero `hAcc`, arbitrary `sys.maxLogDegree`). -/
theorem stdQro64_verifyBatchTensorMultiArityPinned_ep1Compact_uncond_checked [DecidableEq Y]
    (bridge : SpongeDbBridge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width X Y)
    (encQuery : SpongeQuery (SpongeStarkMsg Goldilocks GoldilocksExt3 Digest) Digest
      (HashQuery Fp3Model Digest) → Option X)
    (hEnc : ∀ q x, encQuery q = some x → bridge.decQuery x = some q)
    (hObs : ∀ (x : X) (z : Digest),
      FractionLE (fun y : Y => bridge.obs x y = some z) (1 / (Fintype.card Digest : ℝ)))
    (hObsSome : ∀ x y, (bridge.decQuery x).isSome → (bridge.obs x y).isSome)
    (hExtract : ∀ (p : UTensorAns Fp3Model fslots slots width → Prop) (e : ℝ),
      FractionLE p e → FractionLE (fun y : Y => p (bridge.extractChal y)) e)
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
    (opY : Y → Equiv.Perm Y) (y0 : Y) (hopY : ∀ u, opY u y0 = u)
    {advU : ℕ → QState (X × (Y × W_aux)) → QState (X × (Y × W_aux))}
    (hAdvU : ∀ k, IsUnitary (advU k))
    {ψ0 : QState (X × (Y × W_aux))} (hψ0 : IsUnitState ψ0)
    {Q Nv : ℕ} (hQ : Q + Nv ≤ 2 ^ 64)
    (hNv : B.toBounds.shards * shardQueriesPinnedSponge sys B.toBounds 32 ≤ Nv)
    (attempt : X × (Y × W_aux) → PAttemptPruned Goldilocks GoldilocksExt3 Digest)
    [∀ H, DecidablePred (fun a : X × (Y × W_aux) =>
      batchPinnedPrunedSpongeAccepts s₀ starkModel sys true (bridge.oracleOf encQuery H)
        (attempt a) = true ∧
      BatchCoveredPinned sys B.toBounds (attempt a) ∧
      BatchLogDegLE 21 (attempt a) ∧
      CompInDomain encQuery (batchComp s₀ starkModel sys B.toBounds true (attempt a))
        (bridge.oracleOf encQuery H) ∧
      ¬ BatchHasWitness starkModel sys (attempt a))] :
    (1 / (Fintype.card (X → Y) : ℝ)) *
      ∑ H : X → Y,
        measProb (fun a : X × (Y × W_aux) =>
          batchPinnedPrunedSpongeAccepts s₀ starkModel sys true (bridge.oracleOf encQuery H)
            (attempt a) = true ∧
          BatchCoveredPinned sys B.toBounds (attempt a) ∧
          BatchLogDegLE 21 (attempt a) ∧
          CompInDomain encQuery (batchComp s₀ starkModel sys B.toBounds true (attempt a))
            (bridge.oracleOf encQuery H) ∧
          ¬ BatchHasWitness starkModel sys (attempt a))
        (runWithOracle H advU (permOracleV opY) ψ0 Q) ≤
      ((Q + Nv : ℝ) / 2 ^ 64) ^ 2 := by
  obtain ⟨hfixed, hheightOk, hplainArr⟩ := System.admissible_sound hadm
  have hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain :=
    fun c hc => hplainArr c (Array.mem_toList_iff.mp hc)
  have hmainW : ∀ c ∈ sys.circuits.toList, 0 < c.mainWidth :=
    Admissible.mainWidthOk_sound hmainOk
  obtain ⟨hc, hl, hs, hcl, hm, hlen⟩ := Admissible.le_boundsMax sys B
  have hN : BoundsLE sys B.toBounds (Admissible.boundsMax sys B) := ⟨hc, hl, hs, hcl, hm, hlen⟩
  exact stdQro64_verifyBatchTensorMultiArityPinned_ep1Compact_uncond bridge encQuery hEnc hObs
    hObsSome hExtract s₀ sys B.toBounds hfri hpreH hk hplain hmainW hfixed hheightOk hN hNp hC hZ
    hβ hγ hpin hfslots hslots hwidth opY y0 hopY hAdvU hψ0 hQ hNv attempt

end Ep1CompactProdUncond64

end DecodedProdAndUncondQrom64

end Cryptix.CertiFRI.P3.GoldilocksExt3

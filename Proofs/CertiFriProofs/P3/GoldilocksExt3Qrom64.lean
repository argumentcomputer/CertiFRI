import CertiFriProofs.P3.GoldilocksExt3JohnsonPinned133
import CertiFriProofs.P3.GoldilocksExt3JohnsonPinnedMulti133
import CertiFriProofs.Qrom.StarkPinnedQrom
import CertiFriProofs.Qrom.StdEquiv

/-!
# End-to-End 64-Bit QROM Soundness for Shipped `v6` (`Goldilocks^3` + 32-Byte `Digest`)

Packages the full Ix Release `0.5` post-quantum soundness stack with zero custom axioms,
zero `sorry`, and zero abstract forgery predicates:

1. **Inner `v6` binary-arity pinned STARK** (`logBlowup = 2`, `numQueries ≥ 128`,
   `queryPowBits = 20`, `maxLogDegree ≤ 23`, `kCol + kOpen ≤ 26`, `θ = 553 / 1024`, `L = 7`):
   * `qrom64_verifyBatchTensorPinned_v6` (and `_sub_one`, `_decay`, `_checked`):
     concrete `ForgePinned` bound `≤ ((Q + Nv) / 2 ^ 64) ^ 2` (and `< 1`) after `Q + Nv ≤ 2 ^ 64`
     compressed-oracle queries over 32-byte `CertiFri.P3.Digest` (`|Digest| = 2 ^ 256`).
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

namespace CertiFri.P3.GoldilocksExt3

open CertiFri.Fri CertiFri.Oracle CertiFri.Stark CertiFri.Stark.Model CertiFri.Exec.Stark CertiFri.Qrom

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
over `GoldilocksExt3` and 32-byte `CertiFri.P3.Digest` (`θ = 553 / 1024`, `L = 7`, `C(7, 2) = 21`,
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
`verifyBatchTensorMultiArityPinned`** over `GoldilocksExt3` and 32-byte `CertiFri.P3.Digest`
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

end CertiFri.P3.GoldilocksExt3

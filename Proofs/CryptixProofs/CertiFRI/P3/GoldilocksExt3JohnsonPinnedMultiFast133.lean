import CryptixProofs.CertiFRI.P3.GoldilocksExt3JohnsonPinnedMulti133

/-!
# Tight `(3 / 4) / 2 ^ 133` & Full-Goldilocks `(3 / 4) / 2 ^ 128` Multi-Arity Pinned Soundness
# for Endpoint 1 `fast` (`FriParams.compact400KBFast`) over `GoldilocksExt3`

Formalizes the shipped Endpoint 1 `fast` outer FRI profile (`FriParams.compact400KBFast`:
`logBlowup = 4`, `logFinalPolyLen = 8`, `maxLogArity = 3`, `numQueries = 62`, `commitPowBits = 0`,
`queryPowBits = 24`, matching `OuterFriParams::COMPACT_400KB_FAST` in `ix`) over `GoldilocksExt3`
(`|Fp3Model| = Goldilocks.order ^ 3`), using the sharp `d ≥ 256` (`logFinalPolyLen = 8`)
Guruswami–Sudan bound (`rbrSound_pcsTensorMulti_johnson_log_of_profile_bits_minDeg`).

## Agreement & Bounds

1. **`133`-bit regime (`(3 / 4) / 2 ^ 133`, unlocking 64-bit QROM-Q1 over 32-byte `Digest`):**
   * Agreement `θ = 75 / 256`, blowup `B = 16`:
     * Exact Johnson list size `(75 / 256 - 1 / 16) / ((75 / 256) ^ 2 - 1 / 16) < 10`, so
       `L = 9` (`Nat.choose 9 2 = 36`).
     * Query error `(75 / 256) ^ 62 / 2 ^ 24 ≤ (3 / 4) / 2 ^ 133`.
     * Tier-2 logarithmic-scaling batching/folding bounds with `D0 = 256` (`Rmax = 6`, `Lmax = 29`,
       `LJ_ub = 7`) hold for **`Hmax = 27` (`traceLogDeg ≤ 23`) and every `Kmax ≤ 32`** (including
       `Kmax = 14`, and automatically satisfied by `SupportedP.cap` for every accepted shard).
2. **`128`-bit full-Goldilocks regime (`(3 / 4) / 2 ^ 128`, matching `compact400KBBalanced`):**
   * Agreement `θ = 79 / 256`, blowup `B = 16`:
     * Exact Johnson list size `(79 / 256 - 1 / 16) / ((79 / 256) ^ 2 - 1 / 16) < 8`, so
       `L = 7` (`Nat.choose 7 2 = 21`).
     * Query error `(79 / 256) ^ 62 / 2 ^ 24 ≤ (3 / 4) / 2 ^ 128`.
     * Tier-2 bounds with `D0 = 256` (`Rmax = 4`, `Lmax = 23`, `LJ_ub = 6`) hold for the full
       Goldilocks domain **`Hmax = 32`, `Kmax = 32`** (no degree restriction beyond `SupportedP`).

## Contents

1. **133-bit multi-arity PCS & pinned batch soundness (`θ = 75 / 256`, `L = 9`):**
   * `rbrSound_pcsTensorMulti_compact400KBFast_75_133`
   * `roundErrP_ep1Fast_le_133`
   * `rbrSound_pcsTensorPMulti_compact400KBFast_75_133`
   * `rbrSound_sdoomedPinnedMulti_ep1Fast_75_133`
   * `soundness_verifyBatchTensorMultiArityPinnedPrunedSpongeJ_ep1Fast_75_133`
   * `soundness_verifyBatchTensorMultiArityPinnedPrunedSpongeJ_ep1Fast_75_133_digest32`
2. **Height/challenge-guarded `pinPcsMultiH` & decoded-key 133-bit soundness (`sys.maxLogDegree`
   arbitrary, including decoded EP1 keys with `sys.maxLogDegree = 28`):**
   * `pinPcsStep_multiH_ep1Fast_75_133_k`, `pinPcsStep_multiH_ep1Fast_75_133`
   * `soundness_pinnedFixed_ep1Fast_75_133_sq`
3. **Full-Goldilocks 128-bit multi-arity PCS & fixed-trace soundness (`θ = 79 / 256`, `L = 7`):**
   * `rbrSound_pcsTensorMulti_compact400KBFast_full`
   * `rbrSound_pcsTensorPMulti_compact400KBFast`
   * `soundness_verifyBatchTensorMultiArityPinnedPrunedSpongeJ_compact400KBFast`
   * `soundness_verifyBatchTensorMultiArityPinnedPrunedSpongeJ_compact400KBFast_digest32`
   * `soundness_pinnedFixed_compact400KBFast_checked_sq`
-/

namespace Cryptix.CertiFRI.P3.GoldilocksExt3

open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark
  Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.PcsRbr OracleComp Cryptix.CertiFRI.P3.Exec

/-! ## 1. 133-Bit Multi-Arity PCS & Pinned Batch Soundness (`θ = 75 / 256`, `L = 9`) -/

section MultiPcsFast133

/-- Query-phase bound at `θ = 75 / 256`, `62` queries, and `24`-bit query PoW:
`(75 / 256) ^ 62 / 2 ^ 24 ≤ (3 / 4) / 2 ^ 133`. -/
private theorem johnson_75_256_compact400KBFast_le_133 :
    ((75 : ℝ) / 256) ^ FriParams.compact400KBFast.numQueries /
      2 ^ FriParams.compact400KBFast.queryPowBits ≤ (3 / 4 : ℝ) / (2 : ℝ) ^ 133 := by
  dsimp only [FriParams.compact400KBFast]
  rw [div_pow, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  norm_num

/-- **100% Unconditional `133`-Bit Johnson `RbrSound` for `FriParams.compact400KBFast`**
(`θ = 75 / 256`, `logMaxHeight 4 shape ≤ 27`, `kCol + kOpen ≤ 32`) for ANY valid variable-arity
folding schedule `arities`, with round error literally `(3 / 4) / 2 ^ 133` and ZERO unproven
assumptions. -/
theorem rbrSound_pcsTensorMulti_compact400KBFast_75_133 (shape : ClaimShape)
    (arities : List ℕ)
    (hmax : logMaxHeight FriParams.compact400KBFast.logBlowup shape ≤ 27)
    (hpos : ∀ a ∈ arities, 0 < a)
    (hsum_eq : arities.sum + FriParams.compact400KBFast.logFinalHeight =
      logMaxHeight FriParams.compact400KBFast.logBlowup shape)
    (hk : tensorNumChallenges (maxWidth shape) +
        tensorNumChallenges (maxOpeningsPerHeight
          FriParams.compact400KBFast.logBlowup shape) ≤ 32) :
    let wf := goldilocksExt3_wellFormed FriParams.compact400KBFast shape
      (hmax.trans (by decide))
    let hsum : arities.sum ≤ logMaxHeight FriParams.compact400KBFast.logBlowup shape := by omega
    let P := modelParamsMulti goldilocksExt3_fieldModel FriParams.compact400KBFast shape
      arities wf hpos hsum
    RbrSound (P.rounds + 2)
      (grindDoomed (powBitsMulti FriParams.compact400KBFast arities)
        (PcsRbr.doomedTensorMulti P.ldt P.shift
          (tensorCoordMulti FriParams.compact400KBFast shape arities)
          (75 / 256) P.queries))
      (fun _ => (3 / 4 : ℝ) / (2 : ℝ) ^ 133) := by
  simpa only [Nat.cast_ofNat] using
    rbrSound_pcsTensorMulti_johnson_log_of_profile_bits_minDeg 133 4 256 75 256 6 29 7 27 32
      FriParams.compact400KBFast shape arities rfl (by decide) (by decide) (by decide)
      hmax (by decide) hpos hsum_eq hk (by decide) johnson_75_256_compact400KBFast_le_133
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by norm_num)
      (by unfold curveListRatioBound Goldilocks.order; norm_num)
      (by unfold curveListRatioBound Goldilocks.order; norm_num)

end MultiPcsFast133

section PinnedMultiFast133

variable {D : Type} [Inhabited D] [DecidableEq D] {fslots slots width : ℕ}

omit [Inhabited D] [DecidableEq D] in
/-- **Endpoint 1 `fast` (`L = 9`, `C(9, 2) = 36`) round errors of the pinned state function at
`(3 / 4) / 2 ^ 133`.** -/
theorem roundErrP_ep1Fast_le_133 (sys : System Goldilocks D) (B : Bounds)
    (hC : 4 * 2 ^ 133 * (9 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 133 * (9 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 3)
    (hβ : 4 * 2 ^ 133 * (2 * rowItemBound B) ≤ 3 * Goldilocks.order ^ 3)
    (hγ : 4 * 2 ^ 133 * (2 * rowItemBound B * lenBound sys B) ≤ 3 * Goldilocks.order ^ 3)
    (hpin : 4 * 2 ^ 133 * (36 * B.rows) ≤ 3 * Goldilocks.order ^ 3)
    (i : ℕ) :
    roundErrP starkModel sys B 9 ((3 / 4 : ℝ) / 2 ^ 133) i ≤ (3 / 4 : ℝ) / 2 ^ 133 :=
  roundErrP_le_133 sys B 9 hC hZ hβ hγ (by rw [show Nat.choose 9 2 = 36 by decide]; exact hpin) i

omit [Inhabited D] [DecidableEq D] in
/-- **The `133`-bit multi-arity tensor PCS bound at the pinned shape for
`FriParams.compact400KBFast` (`θ = 75 / 256`)**, for every supported shard of a system with
`sys.maxLogDegree ≤ 23` (so `logMaxHeight ≤ 27`; `kCol + kOpen ≤ 32` is carried automatically by
`SupportedP.cap`). -/
theorem rbrSound_pcsTensorPMulti_compact400KBFast_75_133 (sys : System Goldilocks D)
    (hfri : sys.fri = FriParams.compact400KBFast) (hcap : 0 < sys.fri.maxLogArity)
    (hdeg : sys.maxLogDegree ≤ 23)
    (v : ShardView Goldilocks GoldilocksExt3 D Fp3Model) (hs : SupportedP starkModel sys v) :
    RbrSound ((hs.paramsMulti hcap).rounds + 2)
      (grindDoomed (powBitsMulti sys.fri (scheduleOfShape sys.fri (v.pshape starkModel sys)))
        (PcsRbr.doomedTensorMulti (hs.paramsMulti hcap).ldt (hs.paramsMulti hcap).shift
          (pinTensorCoordMulti starkModel sys hs hcap) (75 / 256)
          (hs.paramsMulti hcap).queries))
      fun _ => (3 / 4 : ℝ) / 2 ^ 133 := by
  refine rbrSound_pcsTensorPMulti_of_nonempty hcap (by positivity) (by norm_num) v hs
    fun hne => ?_
  have hvalid := scheduleValid_scheduleOfShape hcap hne hs.final
  have hsum_eq := (scheduleValid_iff.mp hvalid).2.1
  have hlb : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
  have hmax : logMaxHeight sys.fri.logBlowup (v.pshape starkModel sys) ≤ 27 := by
    have hh := hs.height
    omega
  have hk := hs.cap
  cases sys
  dsimp only at hfri
  subst hfri
  exact rbrSound_pcsTensorMulti_compact400KBFast_75_133 _ _ hmax (scheduleOfShape_pos hcap)
    hsum_eq hk

/-- **Direct `133`-bit `RbrSound` of the full pinned multi-arity batch state function**
`sdoomedPinnedL ... (75 / 256) ... (pinPcs true ...)` over `GoldilocksExt3` for Endpoint 1 `fast`
(`FriParams.compact400KBFast`, `L = 9`), with uniform round error `(3 / 4) / 2 ^ 133`. -/
theorem rbrSound_sdoomedPinnedMulti_ep1Fast_75_133 (sys : System Goldilocks D)
    (hfri : sys.fri = FriParams.compact400KBFast)
    (hdeg : sys.maxLogDegree ≤ 23)
    (V : Variant Goldilocks GoldilocksExt3 D) (B : Bounds)
    (hC : 4 * 2 ^ 133 * (9 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 133 * (9 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 3)
    (hβ : 4 * 2 ^ 133 * (2 * rowItemBound B) ≤ 3 * Goldilocks.order ^ 3)
    (hγ : 4 * 2 ^ 133 * (2 * rowItemBound B * lenBound sys B) ≤ 3 * Goldilocks.order ^ 3)
    (hpin : 4 * 2 ^ 133 * (36 * B.rows) ≤ 3 * Goldilocks.order ^ 3)
    (hfslots : 32 ≤ fslots) (hslots : 63 ≤ slots) (hwidth : 32 ≤ width) (r : ℕ) :
    RbrSound r
      (fun (i : ℕ)
          (t : Transcript (IMsg Goldilocks GoldilocksExt3 D Fp3Model)
            (UTensorChal Fp3Model fslots slots width) i) =>
        sdoomedPinnedL starkModel sys V (75 / 256) B
          (pinPcs true starkModel sys (75 / 256)) t.msgs (chalsOf t))
      (fun _ => (3 / 4 : ℝ) / 2 ^ 133) := by
  have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
  have hlb : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
  have hstep : PinPcsStep
      (pinPcs (fslots := fslots) (slots := slots) (width := width) true starkModel sys (75 / 256))
      ((3 / 4 : ℝ) / 2 ^ 133) :=
    pinPcsStep (multiArity := true) (by positivity) hfslots
      (by rw [hfri]; exact hslots) hwidth (by rw [hfri]; exact Nat.zero_le _)
      (by rw [hfri]; dsimp only [FriParams.compact400KBFast]; omega)
      ⟨hcap, fun v hs =>
        rbrSound_pcsTensorPMulti_compact400KBFast_75_133 sys hfri hcap hdeg v hs⟩
  intro i _ t m hd
  have h := fractionLE_sdoomedPinnedL (M := starkModel) (sys := sys) (V := V) (θ := 75 / 256)
    (B := B) (L := 9) (by positivity) (by norm_num) (by norm_num)
    (by rw [hlb]; norm_num) (by rw [hlb]; norm_num) hfslots hstep
    ((length_chalsOfT t).trans t.length_msgs.symm) m hd
  exact h.mono_right (roundErrP_ep1Fast_le_133 sys B hC hZ hβ hγ hpin t.msgs.length)

/-- **Constraints, pinning and lookup balance for the variable-arity pinned batch verifier at
Endpoint 1 `fast` (`FriParams.compact400KBFast`, `θ = 75 / 256`, `L = 9`) over `GoldilocksExt3`**,
with tightened per-query error `(3 / 4) / 2 ^ 133`. -/
theorem soundness_verifyBatchTensorMultiArityPinnedPrunedSpongeJ_ep1Fast_75_133
    [Fintype D] [Nonempty D] (B : Bounds) (s₀ : D)
    (sys : System Goldilocks D) (hfri : sys.fri = FriParams.compact400KBFast)
    (hdeg : sys.maxLogDegree ≤ 23)
    (hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain)
    (hmainW : ∀ c ∈ sys.circuits.toList, 0 < c.mainWidth)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    {N : ℕ} (hN : BoundsLE sys B N) (hNp : N < Goldilocks.order)
    (hC : 4 * 2 ^ 133 * (9 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 133 * (9 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 3)
    (hβ : 4 * 2 ^ 133 * (2 * rowItemBound B) ≤ 3 * Goldilocks.order ^ 3)
    (hγ : 4 * 2 ^ 133 * (2 * rowItemBound B * lenBound sys B) ≤ 3 * Goldilocks.order ^ 3)
    (hpin : 4 * 2 ^ 133 * (36 * B.rows) ≤ 3 * Goldilocks.order ^ 3)
    (hfslots : 32 ≤ fslots) (hslots : 63 ≤ slots) (hwidth : 32 ≤ width) {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width) A}
    {Q : ℕ} (hadv : adv.QueryBound Q) (attempt : A → PAttemptPruned Goldilocks GoldilocksExt3 D) :
    prob (fun out l =>
        ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            batchPinnedPrunedSpongeAccepts s₀ starkModel sys true f (attempt out.1) = true ∧
            BatchCoveredPinned sys B (attempt out.1) ∧
            BatchViolatesPinnedJ s₀ starkModel sys (75 / 256) l f (attempt out.1))
      (batchExperimentPinnedSponge s₀ starkModel sys B true adv attempt) [] ≤
      (Q + B.shards * shardQueriesPinnedSponge sys B 32 : ℕ) * ((3 / 4 : ℝ) / 2 ^ 133) +
        3 * ((Q + B.shards * shardQueriesPinnedSponge sys B 32 : ℕ) : ℝ) ^ 2 /
          (2 * Fintype.card D) := by
  have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
  have hlb : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
  exact soundness_verifyBatchTensorMultiArityPinnedPrunedSpongeJ s₀ starkModel sys (75 / 256) B
    hcap hplain Fp3Model.two_ne_zero hmainW hfixed hheightOk hN (Fp3Model.natCast_inj_le hNp)
    (by norm_num) (by norm_num) (by rw [hlb]; norm_num) (L := 9) (by rw [hlb]; norm_num)
    (by positivity) hfslots (by rw [hfri]; exact hslots) (by rw [hfri]; exact Nat.zero_le _)
    (by rw [hfri]; dsimp only [FriParams.compact400KBFast]; omega) hwidth
    (fun v hs => rbrSound_pcsTensorPMulti_compact400KBFast_75_133 sys hfri hcap hdeg v hs)
    (roundErrP_ep1Fast_le_133 sys B hC hZ hβ hγ hpin)
    (by positivity) hadv attempt

/-- **The `133`-bit variable-arity pinned batch verifier at Endpoint 1 `fast`
(`FriParams.compact400KBFast`, `θ = 75 / 256`, `L = 9`) with the 32-byte digest (`Digest`),
literal 128-bit bound**: `≤ N / 2 ^ 128` for `N = Q + S_max · shardQueries` with
`6 N ≤ 2 ^ 128`. -/
theorem soundness_verifyBatchTensorMultiArityPinnedPrunedSpongeJ_ep1Fast_75_133_digest32
    (B : Bounds) (s₀ : Digest) (sys : System Goldilocks Digest)
    (hfri : sys.fri = FriParams.compact400KBFast)
    (hdeg : sys.maxLogDegree ≤ 23)
    (hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain)
    (hmainW : ∀ c ∈ sys.circuits.toList, 0 < c.mainWidth)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    {N : ℕ} (hN : BoundsLE sys B N) (hNp : N < Goldilocks.order)
    (hC : 4 * 2 ^ 133 * (9 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 133 * (9 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 3)
    (hβ : 4 * 2 ^ 133 * (2 * rowItemBound B) ≤ 3 * Goldilocks.order ^ 3)
    (hγ : 4 * 2 ^ 133 * (2 * rowItemBound B * lenBound sys B) ≤ 3 * Goldilocks.order ^ 3)
    (hpin : 4 * 2 ^ 133 * (36 * B.rows) ≤ 3 * Goldilocks.order ^ 3)
    (hfslots : 32 ≤ fslots) (hslots : 63 ≤ slots) (hwidth : 32 ≤ width) {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width) A}
    {Q : ℕ} (hadv : adv.QueryBound Q)
    (hQ : 6 * (Q + B.shards * shardQueriesPinnedSponge sys B 32) ≤ 2 ^ 128)
    (attempt : A → PAttemptPruned Goldilocks GoldilocksExt3 Digest) :
    prob (fun out l =>
        ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            batchPinnedPrunedSpongeAccepts s₀ starkModel sys true f (attempt out.1) = true ∧
            BatchCoveredPinned sys B (attempt out.1) ∧
            BatchViolatesPinnedJ s₀ starkModel sys (75 / 256) l f (attempt out.1))
      (batchExperimentPinnedSponge s₀ starkModel sys B true adv attempt) [] ≤
      ((Q + B.shards * shardQueriesPinnedSponge sys B 32 : ℕ) : ℝ) / 2 ^ 128 := by
  refine le_trans
    (soundness_verifyBatchTensorMultiArityPinnedPrunedSpongeJ_ep1Fast_75_133 B s₀ sys hfri hdeg
      hplain hmainW hfixed hheightOk hN hNp hC hZ hβ hγ hpin hfslots hslots hwidth hadv attempt) ?_
  rw [card_digest, Nat.cast_pow, Nat.cast_ofNat]
  refine (Budget128.mul_add_le_mul_add (Nat.cast_nonneg _) ?_).trans
    (Budget128.digest32_budget_nat hQ)
  norm_num

end PinnedMultiFast133

/-! ## 2. Height/Challenge-Guarded `pinPcsMultiH` & Decoded-Key 133-Bit Soundness (`fast`) -/

section KeyedMultiFast133

variable {D : Type} [Inhabited D] [DecidableEq D]

/-- **One round of `pinPcsMultiH` for Endpoint 1 `fast` (`FriParams.compact400KBFast`)**
(`θ = 75 / 256`, `Hmax = 27`, any `Kmax ≤ 32`) has error at most `(3 / 4) / 2 ^ 133` for EVERY
system with `sys.fri = FriParams.compact400KBFast` (regardless of `sys.maxLogDegree`, including
real decoded EP1 keys with `sys.maxLogDegree = 28`). -/
theorem pinPcsStep_multiH_ep1Fast_75_133_k {fslots slots width : ℕ}
    (sys : System Goldilocks D) (hfri : sys.fri = FriParams.compact400KBFast)
    {Kmax : ℕ} (hK : Kmax ≤ 32)
    (hfslots : defaultTensorChallengeCap ≤ fslots) (hslots : 63 ≤ slots)
    (hwidth : 32 ≤ width) :
    PinPcsStep
      (pinPcsMultiH (fslots := fslots) (slots := slots) (width := width) sys 27 Kmax (75 / 256))
      ((3 / 4 : ℝ) / 2 ^ 133) := by
  have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
  refine pinPcsStep_multiH_of_pcs sys 27 Kmax hcap (by positivity) hfslots
    (by rw [hfri]; exact hslots) hwidth (by rw [hfri]; exact Nat.zero_le _)
    (by rw [hfri]; dsimp only [FriParams.compact400KBFast]; omega)
    fun v hs hH hKv => ?_
  refine rbrSound_pcsTensorPMulti_of_nonempty hcap (by positivity) (by norm_num) v hs fun hne => ?_
  have hvalid := scheduleValid_scheduleOfShape hcap hne hs.final
  have hsum_eq := (scheduleValid_iff.mp hvalid).2.1
  have hKv32 : tensorNumChallenges (maxWidth (v.pshape starkModel sys)) +
      tensorNumChallenges (maxOpeningsPerHeight sys.fri.logBlowup (v.pshape starkModel sys)) ≤
        32 := hKv.trans hK
  cases sys
  dsimp only at hfri
  subst hfri
  exact rbrSound_pcsTensorMulti_compact400KBFast_75_133 _ _ hH (scheduleOfShape_pos hcap)
    hsum_eq hKv32

/-- **One round of `pinPcsMultiH` for Endpoint 1 `fast` (`FriParams.compact400KBFast`)**
(`θ = 75 / 256`, `Hmax = 27`, `Kmax = 14`) has error at most `(3 / 4) / 2 ^ 133` for EVERY
system with `sys.fri = FriParams.compact400KBFast` (regardless of `sys.maxLogDegree`, including
real decoded EP1 keys with `sys.maxLogDegree = 28`). -/
theorem pinPcsStep_multiH_ep1Fast_75_133 {fslots slots width : ℕ}
    (sys : System Goldilocks D) (hfri : sys.fri = FriParams.compact400KBFast)
    (hfslots : defaultTensorChallengeCap ≤ fslots) (hslots : 63 ≤ slots)
    (hwidth : 32 ≤ width) :
    PinPcsStep
      (pinPcsMultiH (fslots := fslots) (slots := slots) (width := width) sys 27 14 (75 / 256))
      ((3 / 4 : ℝ) / 2 ^ 133) :=
  pinPcsStep_multiH_ep1Fast_75_133_k sys hfri (by decide) hfslots hslots hwidth

/-- **Fixed-trace keyed variable-arity pinned batch soundness at Endpoint 1 `fast`
(`FriParams.compact400KBFast`, `θ = 75 / 256`, `L = 9`, `(3 / 4) / 2 ^ 133`), charging
squeeze queries**, for any `sys` (including real decoded EP1 keys with `sys.maxLogDegree = 28`),
over all batches whose active trace log-degrees are at most `23` (`kCol + kOpen ≤ 32` is enforced
automatically by `SupportedP.cap`, so no static `hk` hypothesis is needed). -/
theorem soundness_pinnedFixed_ep1Fast_75_133_sq [Fintype D] [Nonempty D]
    {fslots slots width : ℕ} (s₀ : D) (sys : System Goldilocks D) (T : FixedTrace Goldilocks)
    (B : BatchBounds) (hfri : sys.fri = FriParams.compact400KBFast)
    (hadm : sys.admissible = true) (hmainOk : Admissible.mainWidthOk sys = true)
    (hkey : balanceKeyOk Goldilocks.order B sys = true) (hT : fixedTraceOk sys T = true)
    (hpreH : ∀ ci, Nat.log2 (sys.circuits.getD ci default).preprocessedHeight ≤ 23)
    (hC : 4 * 2 ^ 133 * (9 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 133 * (9 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 3)
    (hβ : 4 * 2 ^ 133 * (2 * rowItemBound B.toBounds) ≤ 3 * Goldilocks.order ^ 3)
    (hγ : 4 * 2 ^ 133 * (2 * rowItemBound B.toBounds * lenBound sys B.toBounds) ≤
      3 * Goldilocks.order ^ 3)
    (hpin : 4 * 2 ^ 133 * (36 * B.toBounds.rows) ≤ 3 * Goldilocks.order ^ 3)
    {N : ℕ} (hN : BoundsLE sys B.toBounds N) (hNp : N < Goldilocks.order)
    (hfslots : 32 ≤ fslots) (hslots : 63 ≤ slots) (hwidth : 32 ≤ width) {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width) A}
    {Q Qs : ℕ} (hadv : adv.QueryBound Q) (hadvS : adv.QueryBoundOn IsSqueezeQ Qs)
    (attempt : A → D × PAttemptPruned Goldilocks GoldilocksExt3 D) :
    prob (fun out l =>
        ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            pinnedFixedAccepts s₀ starkModel sys T true f (attempt out.1) = true ∧
            BatchCoveredPinned (sys.withFixedCommit (attempt out.1).1) B.toBounds
              (attempt out.1).2 ∧
            (∀ hdr ∈ (attempt out.1).2.batch.preamble.headers,
              ∀ pos < (activeIndices hdr.active).length, hdr.logDegrees.getD pos 0 ≤ 23) ∧
            statementOk sys (preambleClaims (attempt out.1).2.batch.preamble)
              (attempt out.1).2.batch.preamble.messages = true ∧
            ¬ BatchStatementHolds starkModel sys T B (attempt out.1).2.batch.preamble)
      (batchExperimentPinnedFixed s₀ starkModel sys T B.toBounds true adv attempt) [] ≤
      (Qs + B.shards * shardQueriesPinnedSponge sys B.toBounds 32 : ℕ) * ((3 / 4 : ℝ) / 2 ^ 133) +
        3 * ((Q + B.shards * shardQueriesPinnedSponge sys B.toBounds 32 +
          fixedRootQueries starkModel sys T : ℕ) : ℝ) ^ 2 / (2 * Fintype.card D) := by
  have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
  have hlb : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
  exact soundness_pinnedFixed_multi_133_sq_k32 s₀ sys T B 23 9 (75 / 256) hcap
    (by positivity) (by norm_num) (by rw [hlb]; norm_num) (by rw [hlb]; norm_num)
    (fun d => by
      have h27 : 23 + sys.fri.logBlowup = 27 := by omega
      rw [h27]
      exact pinPcsStep_multiH_ep1Fast_75_133_k (sys.withFixedCommit d) hfri le_rfl
        hfslots hslots hwidth)
    hadm hmainOk hkey hT hpreH hC hZ hβ hγ
    (by rw [show Nat.choose 9 2 = 36 by decide]; exact hpin) hN hNp hfslots hadv hadvS attempt

end KeyedMultiFast133

/-! ## 3. Full-Goldilocks 128-Bit Multi-Arity PCS & Fixed-Trace Soundness (`θ = 79 / 256`, `L = 7`) -/

section MultiPcsFast128

/-- Query-phase bound at `θ = 79 / 256`, `62` queries, and `24`-bit query PoW:
`(79 / 256) ^ 62 / 2 ^ 24 ≤ (3 / 4) / 2 ^ 128`. -/
private theorem johnson_79_256_compact400KBFast_le_128 :
    ((79 : ℝ) / 256) ^ FriParams.compact400KBFast.numQueries /
      2 ^ FriParams.compact400KBFast.queryPowBits ≤ (3 / 4 : ℝ) / (2 : ℝ) ^ 128 := by
  dsimp only [FriParams.compact400KBFast]
  rw [div_pow, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  norm_num

/-- **Full-Goldilocks `128`-Bit Johnson `RbrSound` for `FriParams.compact400KBFast`**
(`θ = 79 / 256`, `logMaxHeight 4 shape ≤ 32`, `kCol + kOpen ≤ 32`) for ANY valid variable-arity
folding schedule `arities`, matching `rbrSound_pcsTensorMulti_compact400KBBalanced_full`. -/
theorem rbrSound_pcsTensorMulti_compact400KBFast_full (shape : ClaimShape)
    (arities : List ℕ)
    (hmax : logMaxHeight FriParams.compact400KBFast.logBlowup shape ≤ 32)
    (hpos : ∀ a ∈ arities, 0 < a)
    (hsum_eq : arities.sum + FriParams.compact400KBFast.logFinalHeight =
      logMaxHeight FriParams.compact400KBFast.logBlowup shape)
    (hk : tensorNumChallenges (maxWidth shape) +
        tensorNumChallenges (maxOpeningsPerHeight
          FriParams.compact400KBFast.logBlowup shape) ≤ 32) :
    let wf := goldilocksExt3_wellFormed FriParams.compact400KBFast shape hmax
    let hsum : arities.sum ≤ logMaxHeight FriParams.compact400KBFast.logBlowup shape := by omega
    let P := modelParamsMulti goldilocksExt3_fieldModel FriParams.compact400KBFast shape
      arities wf hpos hsum
    RbrSound (P.rounds + 2)
      (grindDoomed (powBitsMulti FriParams.compact400KBFast arities)
        (PcsRbr.doomedTensorMulti P.ldt P.shift
          (tensorCoordMulti FriParams.compact400KBFast shape arities)
          (79 / 256) P.queries))
      (fun _ => (3 / 4 : ℝ) / (2 : ℝ) ^ 128) := by
  simpa only [Nat.cast_ofNat] using
    rbrSound_pcsTensorMulti_johnson_log_of_profile_bits_minDeg 128 4 256 79 256 4 23 6 32 32
      FriParams.compact400KBFast shape arities rfl (by decide) (by decide) (by decide)
      hmax le_rfl hpos hsum_eq hk (by decide) johnson_79_256_compact400KBFast_le_128
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by norm_num)
      (by unfold curveListRatioBound Goldilocks.order; norm_num)
      (by unfold curveListRatioBound Goldilocks.order; norm_num)

variable {D : Type} [Inhabited D] [DecidableEq D] {fslots slots width : ℕ}

omit [Inhabited D] [DecidableEq D] in
/-- **Full-Goldilocks `128`-bit multi-arity tensor PCS bound at the pinned shape for
`FriParams.compact400KBFast` (`θ = 79 / 256`)**, for every shard the pinned verifier accepts
(matching `rbrSound_pcsTensorPMulti_compact400KBBalanced`). -/
theorem rbrSound_pcsTensorPMulti_compact400KBFast (sys : System Goldilocks D)
    (hfri : sys.fri = FriParams.compact400KBFast) (hcap : 0 < sys.fri.maxLogArity)
    (v : ShardView Goldilocks GoldilocksExt3 D Fp3Model) (hs : SupportedP starkModel sys v) :
    RbrSound ((hs.paramsMulti hcap).rounds + 2)
      (grindDoomed (powBitsMulti sys.fri (scheduleOfShape sys.fri (v.pshape starkModel sys)))
        (PcsRbr.doomedTensorMulti (hs.paramsMulti hcap).ldt (hs.paramsMulti hcap).shift
          (pinTensorCoordMulti starkModel sys hs hcap) (79 / 256)
          (hs.paramsMulti hcap).queries))
      fun _ => (3 / 4 : ℝ) / 2 ^ 128 := by
  refine rbrSound_pcsTensorPMulti_of_nonempty hcap (by positivity) (by norm_num) v hs
    fun hne => ?_
  have hvalid := scheduleValid_scheduleOfShape hcap hne hs.final
  have hsum_eq := (scheduleValid_iff.mp hvalid).2.1
  have hmax : logMaxHeight sys.fri.logBlowup (v.pshape starkModel sys) ≤ 32 := hs.two
  have hk := hs.cap
  cases sys
  dsimp only at hfri
  subst hfri
  exact rbrSound_pcsTensorMulti_compact400KBFast_full _ _ hmax (scheduleOfShape_pos hcap)
    hsum_eq hk

/-- **Constraints, pinning and lookup balance for the variable-arity pinned batch verifier at
`FriParams.compact400KBFast` (`θ = 79 / 256`, `L = 7`) over `GoldilocksExt3`**, with per-query
error `(3 / 4) / 2 ^ 128`. -/
theorem soundness_verifyBatchTensorMultiArityPinnedPrunedSpongeJ_compact400KBFast
    [Fintype D] [Nonempty D] (B : Bounds) (s₀ : D)
    (sys : System Goldilocks D) (hfri : sys.fri = FriParams.compact400KBFast)
    (hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain)
    (hmainW : ∀ c ∈ sys.circuits.toList, 0 < c.mainWidth)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    {N : ℕ} (hN : BoundsLE sys B N) (hNp : N < Goldilocks.order)
    (hC : 4 * 2 ^ 128 * (7 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (7 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 3)
    (hβ : 4 * 2 ^ 128 * (2 * rowItemBound B) ≤ 3 * Goldilocks.order ^ 3)
    (hγ : 4 * 2 ^ 128 * (2 * rowItemBound B * lenBound sys B) ≤ 3 * Goldilocks.order ^ 3)
    (hpin : 4 * 2 ^ 128 * (21 * B.rows) ≤ 3 * Goldilocks.order ^ 3)
    (hfslots : 32 ≤ fslots) (hslots : 63 ≤ slots) (hwidth : 32 ≤ width) {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width) A}
    {Q : ℕ} (hadv : adv.QueryBound Q) (attempt : A → PAttemptPruned Goldilocks GoldilocksExt3 D) :
    prob (fun out l =>
        ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            batchPinnedPrunedSpongeAccepts s₀ starkModel sys true f (attempt out.1) = true ∧
            BatchCoveredPinned sys B (attempt out.1) ∧
            BatchViolatesPinnedJ s₀ starkModel sys (79 / 256) l f (attempt out.1))
      (batchExperimentPinnedSponge s₀ starkModel sys B true adv attempt) [] ≤
      (Q + B.shards * shardQueriesPinnedSponge sys B 32 : ℕ) * ((3 / 4 : ℝ) / 2 ^ 128) +
        3 * ((Q + B.shards * shardQueriesPinnedSponge sys B 32 : ℕ) : ℝ) ^ 2 /
          (2 * Fintype.card D) := by
  have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
  have hlb : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
  exact soundness_verifyBatchTensorMultiArityPinnedPrunedSpongeJ s₀ starkModel sys (79 / 256) B
    hcap hplain Fp3Model.two_ne_zero hmainW hfixed hheightOk hN (Fp3Model.natCast_inj_le hNp)
    (by norm_num) (by norm_num) (by rw [hlb]; norm_num) (L := 7) (by rw [hlb]; norm_num)
    (by positivity) hfslots (by rw [hfri]; exact hslots) (by rw [hfri]; exact Nat.zero_le _)
    (by rw [hfri]; dsimp only [FriParams.compact400KBFast]; omega) hwidth
    (fun v hs => rbrSound_pcsTensorPMulti_compact400KBFast sys hfri hcap v hs)
    (roundErrP_le_128 sys B 7 hC hZ hβ hγ (by rw [show Nat.choose 7 2 = 21 by decide]; exact hpin))
    (by positivity) hadv attempt

/-- **The variable-arity pinned batch verifier at `FriParams.compact400KBFast` with the
32-byte digest (`Digest`), literal 128-bit bound**: `≤ N / 2 ^ 128` for
`N = Q + S_max · shardQueries` with `6 N ≤ 2 ^ 128`. -/
theorem soundness_verifyBatchTensorMultiArityPinnedPrunedSpongeJ_compact400KBFast_digest32
    (B : Bounds) (s₀ : Digest) (sys : System Goldilocks Digest)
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
    (hfslots : 32 ≤ fslots) (hslots : 63 ≤ slots) (hwidth : 32 ≤ width) {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width) A}
    {Q : ℕ} (hadv : adv.QueryBound Q)
    (hQ : 6 * (Q + B.shards * shardQueriesPinnedSponge sys B 32) ≤ 2 ^ 128)
    (attempt : A → PAttemptPruned Goldilocks GoldilocksExt3 Digest) :
    prob (fun out l =>
        ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            batchPinnedPrunedSpongeAccepts s₀ starkModel sys true f (attempt out.1) = true ∧
            BatchCoveredPinned sys B (attempt out.1) ∧
            BatchViolatesPinnedJ s₀ starkModel sys (79 / 256) l f (attempt out.1))
      (batchExperimentPinnedSponge s₀ starkModel sys B true adv attempt) [] ≤
      ((Q + B.shards * shardQueriesPinnedSponge sys B 32 : ℕ) : ℝ) / 2 ^ 128 := by
  refine le_trans (soundness_verifyBatchTensorMultiArityPinnedPrunedSpongeJ_compact400KBFast B
    s₀ sys hfri hplain hmainW hfixed hheightOk hN hNp hC hZ hβ hγ hpin hfslots hslots hwidth hadv
    attempt) ?_
  rw [card_digest, Nat.cast_pow, Nat.cast_ofNat]
  exact Budget128.digest32_budget_nat hQ

/-- **The variable-arity pinned batch verifier at `FriParams.compact400KBFast` over
`GoldilocksExt3`, for a key generated from the fixed traces `T`, charging the squeeze queries**,
with the checks of an admissible key at `L = 7`, of integer balance and of the shape of the fixed
traces (matching `soundness_pinnedFixed_compact400KBBalanced_checked_sq`). -/
theorem soundness_pinnedFixed_compact400KBFast_checked_sq [Fintype D] [Nonempty D]
    (s₀ : D) (sys : System Goldilocks D) (T : FixedTrace Goldilocks) (B : BatchBounds)
    (hfri : sys.fri = FriParams.compact400KBFast) (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 7 B sys = true)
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
  exact soundness_pinnedFixed_sq s₀ starkModel sys T (79 / 256) B true
    (fun c hc => hplain c (Array.mem_toList_iff.mp hc)) Fp3Model.two_ne_zero
    (Admissible.mainWidthOk_sound hmainOk) hfixed hheightOk hN (Fp3Model.natCast_inj_le hNp)
    (by norm_num) (by norm_num) (by rw [hlb]; norm_num) (L := 7) (by rw [hlb]; norm_num)
    (by positivity) hfslots hslots (by rw [hfri]; exact Nat.zero_le _)
    (by rw [hfri]; dsimp only [FriParams.compact400KBFast]; omega) hwidth
    (fun d => ⟨hcap, fun v hs =>
      rbrSound_pcsTensorPMulti_compact400KBFast (sys.withFixedCommit d) hfri hcap v hs⟩)
    (fun d => roundErrP_le_128 (sys.withFixedCommit d) B.toBounds 7 hC hZ hβ hγ hpin)
    (by positivity) hkey hT hadv hadvS attempt

end MultiPcsFast128

end Cryptix.CertiFRI.P3.GoldilocksExt3

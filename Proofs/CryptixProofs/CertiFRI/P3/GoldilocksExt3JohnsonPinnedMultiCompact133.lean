import CryptixProofs.CertiFRI.P3.GoldilocksExt3JohnsonPinnedMulti133

/-!
# Tight `(3 / 4) / 2 ^ 133` Multi-Arity Pinned Soundness for Endpoint 1 `compact`
# (`FriParams.ultraCompact400KBZk`) over `GoldilocksExt3`

Tightens the variable-arity pinned batch verifier soundness for the shipped Endpoint 1 `compact`
outer FRI profile (`FriParams.ultraCompact400KBZk`: `logBlowup = 4`, `logFinalPolyLen = 8`,
`maxLogArity = 3`, `numQueries = 55`, `commitPowBits = 0`, `queryPowBits = 30`, matching
`OuterFriParams::ULTRA_COMPACT_400KB_ZK` applied to the ordinary non-hiding proof shape in `ix`)
over `GoldilocksExt3` (`|Fp3Model| = Goldilocks.order ^ 3`) from `(3 / 4) / 2 ^ 128` to
`(3 / 4) / 2 ^ 133`, unlocking 64-bit QROM-Q1 post-quantum security over 32-byte `Digest`
(`|Digest| = 2 ^ 256`).

## Agreement & Exact Domain Ceiling (`traceLogDeg ≤ 21`)

* Agreement `θ = 139 / 512`, blowup `B = 16`:
  * Exact Johnson list size `(139 / 512 - 1 / 16) / ((139 / 512) ^ 2 - 1 / 16) < 19`, so
    `L = 18` (`Nat.choose 18 2 = 153`).
  * Query error `(139 / 512) ^ 55 / 2 ^ 30 ≤ (3 / 4) / 2 ^ 133`.
  * Using the sharp `d ≥ 256` (`logFinalPolyLen = 8`) Guruswami–Sudan bound (`Rmax = 12`,
    `Lmax = 52`, `LJ_ub = 14`), the Tier-2 logarithmic-scaling batching/folding bounds clear
    `(3 / 4) / 2 ^ 133` for:
    * **`Hmax = 25` (`traceLogDeg ≤ 21`) and every `Kmax ≤ 19`** (covering `Kmax = 14` and all
      shipped EP1 outer shrinker circuits: `Blake3Air` final outer circuits with
      `BLAKE3_AIR_FINAL_MAX_HEIGHT = 2 ^ 21`, `BLAKE3_AIR_MULTI_HOP_FINAL_MAX_HEIGHT = 2 ^ 20`,
      and `StarkShrink` circuits with `rom_log ≤ 21`);
    * **`Hmax = 26` (`traceLogDeg ≤ 22`) and `Kmax ≤ 9`**.
  * **Domain ceiling note:** Because `q = 55, qpow = 30` forces `θ ≤ 0.271632` to satisfy
    `θ ^ 55 / 2 ^ 30 ≤ (3 / 4) / 2 ^ 133` (close to the Johnson threshold `1 / 4 = 0.25`), the
    explicit `CurveListCAProof.curveListCoeff` constant (`≈ 10.65 × 10 ^ 9 · d` at `θ = 139 / 512`)
    mathematically caps `Hmax = 27` (`traceLogDeg ≤ 23`) at `Kmax = 4`. Thus the 133-bit
    multi-arity `compact` theorem operates at **`traceLogDeg ≤ 21` (`Hmax = 25`, `Kmax ≤ 19`)**
    (while the 128-bit `compact` theorem in `GoldilocksExt3JohnsonPinnedMulti.lean` at
    `θ = 37 / 128, L = 10` covers the full Goldilocks domain `Hmax = 32, Kmax = 32`).

## Contents

1. **133-bit multi-arity PCS & pinned batch soundness (`θ = 139 / 512`, `L = 18`):**
   * `rbrSound_pcsTensorMulti_ultraCompact400KB_139_133` (`Hmax = 25`, `Kmax = 19`)
   * `rbrSound_pcsTensorMulti_ultraCompact400KB_139_133_h26` (`Hmax = 26`, `Kmax = 9`)
   * `roundErrP_ep1Compact_le_133`
   * `rbrSound_pcsTensorPMulti_ultraCompact400KB_139_133` (`sys.maxLogDegree ≤ 21`, `kCol + kOpen ≤ 19`)
   * `rbrSound_sdoomedPinnedMulti_ep1Compact_139_133`
   * `soundness_verifyBatchTensorMultiArityPinnedPrunedSpongeJ_ep1Compact_139_133`
   * `soundness_verifyBatchTensorMultiArityPinnedPrunedSpongeJ_ep1Compact_139_133_digest32`
2. **Height/challenge-guarded `pinPcsMultiH` & decoded-key 133-bit soundness (`sys.maxLogDegree`
   arbitrary, including decoded EP1 keys with `sys.maxLogDegree = 28`):**
   * `pinPcsStep_multiH_ep1Compact_139_133_k`, `pinPcsStep_multiH_ep1Compact_139_133`,
     `pinPcsStep_multiH_ep1Compact_139_133_h26`
   * `soundness_pinnedFixed_ep1Compact_139_133_sq` (`Dmax = 21`, `Kmax = 19`, `L = 18`)
-/

namespace Cryptix.CertiFRI.P3.GoldilocksExt3

open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark
  Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.PcsRbr OracleComp Cryptix.CertiFRI.P3.Exec

/-! ## 1. 133-Bit Multi-Arity PCS & Pinned Batch Soundness (`θ = 139 / 512`, `L = 18`) -/

section MultiPcsCompact133

/-- Query-phase bound at `θ = 139 / 512`, `55` queries, and `30`-bit query PoW:
`(139 / 512) ^ 55 / 2 ^ 30 ≤ (3 / 4) / 2 ^ 133`. -/
private theorem johnson_139_512_ultraCompact400KB_le_133 :
    ((139 : ℝ) / 512) ^ FriParams.ultraCompact400KBZk.numQueries /
      2 ^ FriParams.ultraCompact400KBZk.queryPowBits ≤ (3 / 4 : ℝ) / (2 : ℝ) ^ 133 := by
  dsimp only [FriParams.ultraCompact400KBZk]
  rw [div_pow, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  norm_num

/-- **100% Unconditional `133`-Bit Johnson `RbrSound` for `FriParams.ultraCompact400KBZk`**
(`θ = 139 / 512`, `logMaxHeight 4 shape ≤ 25` i.e. `traceLogDeg ≤ 21`, `kCol + kOpen ≤ 19`) for ANY
valid variable-arity folding schedule `arities`, with round error literally `(3 / 4) / 2 ^ 133` and
ZERO unproven assumptions. -/
theorem rbrSound_pcsTensorMulti_ultraCompact400KB_139_133 (shape : ClaimShape)
    (arities : List ℕ)
    (hmax : logMaxHeight FriParams.ultraCompact400KBZk.logBlowup shape ≤ 25)
    (hpos : ∀ a ∈ arities, 0 < a)
    (hsum_eq : arities.sum + FriParams.ultraCompact400KBZk.logFinalHeight =
      logMaxHeight FriParams.ultraCompact400KBZk.logBlowup shape)
    (hk : tensorNumChallenges (maxWidth shape) +
        tensorNumChallenges (maxOpeningsPerHeight
          FriParams.ultraCompact400KBZk.logBlowup shape) ≤ 19) :
    let wf := goldilocksExt3_wellFormed FriParams.ultraCompact400KBZk shape
      (hmax.trans (by decide))
    let hsum : arities.sum ≤ logMaxHeight FriParams.ultraCompact400KBZk.logBlowup shape := by omega
    let P := modelParamsMulti goldilocksExt3_fieldModel FriParams.ultraCompact400KBZk shape
      arities wf hpos hsum
    RbrSound (P.rounds + 2)
      (grindDoomed (powBitsMulti FriParams.ultraCompact400KBZk arities)
        (PcsRbr.doomedTensorMulti P.ldt P.shift
          (tensorCoordMulti FriParams.ultraCompact400KBZk shape arities)
          (139 / 512) P.queries))
      (fun _ => (3 / 4 : ℝ) / (2 : ℝ) ^ 133) := by
  simpa only [Nat.cast_ofNat] using
    rbrSound_pcsTensorMulti_johnson_log_of_profile_bits_minDeg 133 4 256 139 512 12 52 14 25 19
      FriParams.ultraCompact400KBZk shape arities rfl (by decide) (by decide) (by decide)
      hmax (by decide) hpos hsum_eq hk (by decide) johnson_139_512_ultraCompact400KB_le_133
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by norm_num)
      (by unfold curveListRatioBound Goldilocks.order; norm_num)
      (by unfold curveListRatioBound Goldilocks.order; norm_num)

/-- **100% Unconditional `133`-Bit Johnson `RbrSound` for `FriParams.ultraCompact400KBZk`** at the
narrow-circuit `Hmax = 26` (`traceLogDeg ≤ 22`), `kCol + kOpen ≤ 9` operating point. -/
theorem rbrSound_pcsTensorMulti_ultraCompact400KB_139_133_h26 (shape : ClaimShape)
    (arities : List ℕ)
    (hmax : logMaxHeight FriParams.ultraCompact400KBZk.logBlowup shape ≤ 26)
    (hpos : ∀ a ∈ arities, 0 < a)
    (hsum_eq : arities.sum + FriParams.ultraCompact400KBZk.logFinalHeight =
      logMaxHeight FriParams.ultraCompact400KBZk.logBlowup shape)
    (hk : tensorNumChallenges (maxWidth shape) +
        tensorNumChallenges (maxOpeningsPerHeight
          FriParams.ultraCompact400KBZk.logBlowup shape) ≤ 9) :
    let wf := goldilocksExt3_wellFormed FriParams.ultraCompact400KBZk shape
      (hmax.trans (by decide))
    let hsum : arities.sum ≤ logMaxHeight FriParams.ultraCompact400KBZk.logBlowup shape := by omega
    let P := modelParamsMulti goldilocksExt3_fieldModel FriParams.ultraCompact400KBZk shape
      arities wf hpos hsum
    RbrSound (P.rounds + 2)
      (grindDoomed (powBitsMulti FriParams.ultraCompact400KBZk arities)
        (PcsRbr.doomedTensorMulti P.ldt P.shift
          (tensorCoordMulti FriParams.ultraCompact400KBZk shape arities)
          (139 / 512) P.queries))
      (fun _ => (3 / 4 : ℝ) / (2 : ℝ) ^ 133) := by
  simpa only [Nat.cast_ofNat] using
    rbrSound_pcsTensorMulti_johnson_log_of_profile_bits_minDeg 133 4 256 139 512 12 52 14 26 9
      FriParams.ultraCompact400KBZk shape arities rfl (by decide) (by decide) (by decide)
      hmax (by decide) hpos hsum_eq hk (by decide) johnson_139_512_ultraCompact400KB_le_133
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by norm_num)
      (by unfold curveListRatioBound Goldilocks.order; norm_num)
      (by unfold curveListRatioBound Goldilocks.order; norm_num)

end MultiPcsCompact133

section PinnedMultiCompact133

variable {D : Type} [Inhabited D] [DecidableEq D] {fslots slots width : ℕ}

omit [Inhabited D] [DecidableEq D] in
/-- **Endpoint 1 `compact` (`L = 18`, `C(18, 2) = 153`) round errors of the pinned state function at
`(3 / 4) / 2 ^ 133`.** -/
theorem roundErrP_ep1Compact_le_133 (sys : System Goldilocks D) (B : Bounds)
    (hC : 4 * 2 ^ 133 * (18 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 133 * (18 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 3)
    (hβ : 4 * 2 ^ 133 * (2 * rowItemBound B) ≤ 3 * Goldilocks.order ^ 3)
    (hγ : 4 * 2 ^ 133 * (2 * rowItemBound B * lenBound sys B) ≤ 3 * Goldilocks.order ^ 3)
    (hpin : 4 * 2 ^ 133 * (153 * B.rows) ≤ 3 * Goldilocks.order ^ 3)
    (i : ℕ) :
    roundErrP starkModel sys B 18 ((3 / 4 : ℝ) / 2 ^ 133) i ≤ (3 / 4 : ℝ) / 2 ^ 133 :=
  roundErrP_le_133 sys B 18 hC hZ hβ hγ (by rw [show Nat.choose 18 2 = 153 by decide]; exact hpin) i

omit [Inhabited D] [DecidableEq D] in
/-- **The `133`-bit multi-arity tensor PCS bound at the pinned shape for
`FriParams.ultraCompact400KBZk` (`θ = 139 / 512`)**, for every supported shard of a system with
`sys.maxLogDegree ≤ 21` (so `logMaxHeight ≤ 25`) and `kCol + kOpen ≤ 19` on supported pinned
shapes. -/
theorem rbrSound_pcsTensorPMulti_ultraCompact400KB_139_133 (sys : System Goldilocks D)
    (hfri : sys.fri = FriParams.ultraCompact400KBZk) (hcap : 0 < sys.fri.maxLogArity)
    (hdeg : sys.maxLogDegree ≤ 21)
    (hk : ∀ (v : ShardView Goldilocks GoldilocksExt3 D Fp3Model), SupportedP starkModel sys v →
      tensorNumChallenges (maxWidth (v.pshape starkModel sys)) +
        tensorNumChallenges (maxOpeningsPerHeight 4 (v.pshape starkModel sys)) ≤ 19)
    (v : ShardView Goldilocks GoldilocksExt3 D Fp3Model) (hs : SupportedP starkModel sys v) :
    RbrSound ((hs.paramsMulti hcap).rounds + 2)
      (grindDoomed (powBitsMulti sys.fri (scheduleOfShape sys.fri (v.pshape starkModel sys)))
        (PcsRbr.doomedTensorMulti (hs.paramsMulti hcap).ldt (hs.paramsMulti hcap).shift
          (pinTensorCoordMulti starkModel sys hs hcap) (139 / 512)
          (hs.paramsMulti hcap).queries))
      fun _ => (3 / 4 : ℝ) / 2 ^ 133 := by
  refine rbrSound_pcsTensorPMulti_of_nonempty hcap (by positivity) (by norm_num) v hs
    fun hne => ?_
  have hvalid := scheduleValid_scheduleOfShape hcap hne hs.final
  have hsum_eq := (scheduleValid_iff.mp hvalid).2.1
  have hlb : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
  have hmax : logMaxHeight sys.fri.logBlowup (v.pshape starkModel sys) ≤ 25 := by
    have hh := hs.height
    omega
  have hkv : tensorNumChallenges (maxWidth (v.pshape starkModel sys)) +
      tensorNumChallenges (maxOpeningsPerHeight sys.fri.logBlowup (v.pshape starkModel sys)) ≤ 19 := by
    rw [hlb]; exact hk v hs
  cases sys
  dsimp only at hfri
  subst hfri
  exact rbrSound_pcsTensorMulti_ultraCompact400KB_139_133 _ _ hmax (scheduleOfShape_pos hcap)
    hsum_eq hkv

/-- **Direct `133`-bit `RbrSound` of the full pinned multi-arity batch state function**
`sdoomedPinnedL ... (139 / 512) ... (pinPcs true ...)` over `GoldilocksExt3` for Endpoint 1
`compact` (`FriParams.ultraCompact400KBZk`, `L = 18`, `traceLogDeg ≤ 21`, `kCol + kOpen ≤ 19`),
with uniform round error `(3 / 4) / 2 ^ 133`. -/
theorem rbrSound_sdoomedPinnedMulti_ep1Compact_139_133 (sys : System Goldilocks D)
    (hfri : sys.fri = FriParams.ultraCompact400KBZk)
    (hdeg : sys.maxLogDegree ≤ 21)
    (hk : ∀ (v : ShardView Goldilocks GoldilocksExt3 D Fp3Model), SupportedP starkModel sys v →
      tensorNumChallenges (maxWidth (v.pshape starkModel sys)) +
        tensorNumChallenges (maxOpeningsPerHeight 4 (v.pshape starkModel sys)) ≤ 19)
    (V : Variant Goldilocks GoldilocksExt3 D) (B : Bounds)
    (hC : 4 * 2 ^ 133 * (18 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 133 * (18 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 3)
    (hβ : 4 * 2 ^ 133 * (2 * rowItemBound B) ≤ 3 * Goldilocks.order ^ 3)
    (hγ : 4 * 2 ^ 133 * (2 * rowItemBound B * lenBound sys B) ≤ 3 * Goldilocks.order ^ 3)
    (hpin : 4 * 2 ^ 133 * (153 * B.rows) ≤ 3 * Goldilocks.order ^ 3)
    (hfslots : 32 ≤ fslots) (hslots : 56 ≤ slots) (hwidth : 32 ≤ width) (r : ℕ) :
    RbrSound r
      (fun (i : ℕ)
          (t : Transcript (IMsg Goldilocks GoldilocksExt3 D Fp3Model)
            (UTensorChal Fp3Model fslots slots width) i) =>
        sdoomedPinnedL starkModel sys V (139 / 512) B
          (pinPcs true starkModel sys (139 / 512)) t.msgs (chalsOf t))
      (fun _ => (3 / 4 : ℝ) / 2 ^ 133) := by
  have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
  have hlb : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
  have hstep : PinPcsStep
      (pinPcs (fslots := fslots) (slots := slots) (width := width) true starkModel sys (139 / 512))
      ((3 / 4 : ℝ) / 2 ^ 133) :=
    pinPcsStep (multiArity := true) (by positivity) hfslots
      (by rw [hfri]; exact hslots) hwidth (by rw [hfri]; exact Nat.zero_le _)
      (by rw [hfri]; dsimp only [FriParams.ultraCompact400KBZk]; omega)
      ⟨hcap, fun v hs =>
        rbrSound_pcsTensorPMulti_ultraCompact400KB_139_133 sys hfri hcap hdeg hk v hs⟩
  intro i _ t m hd
  have h := fractionLE_sdoomedPinnedL (M := starkModel) (sys := sys) (V := V) (θ := 139 / 512)
    (B := B) (L := 18) (by positivity) (by norm_num) (by norm_num)
    (by rw [hlb]; norm_num) (by rw [hlb]; norm_num) hfslots hstep
    ((length_chalsOfT t).trans t.length_msgs.symm) m hd
  exact h.mono_right (roundErrP_ep1Compact_le_133 sys B hC hZ hβ hγ hpin t.msgs.length)

/-- **Constraints, pinning and lookup balance for the variable-arity pinned batch verifier at
Endpoint 1 `compact` (`FriParams.ultraCompact400KBZk`, `θ = 139 / 512`, `L = 18`,
`traceLogDeg ≤ 21`, `kCol + kOpen ≤ 19`) over `GoldilocksExt3`**, with tightened per-query error
`(3 / 4) / 2 ^ 133`. -/
theorem soundness_verifyBatchTensorMultiArityPinnedPrunedSpongeJ_ep1Compact_139_133
    [Fintype D] [Nonempty D] (B : Bounds) (s₀ : D)
    (sys : System Goldilocks D) (hfri : sys.fri = FriParams.ultraCompact400KBZk)
    (hdeg : sys.maxLogDegree ≤ 21)
    (hk : ∀ (v : ShardView Goldilocks GoldilocksExt3 D Fp3Model), SupportedP starkModel sys v →
      tensorNumChallenges (maxWidth (v.pshape starkModel sys)) +
        tensorNumChallenges (maxOpeningsPerHeight 4 (v.pshape starkModel sys)) ≤ 19)
    (hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain)
    (hmainW : ∀ c ∈ sys.circuits.toList, 0 < c.mainWidth)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    {N : ℕ} (hN : BoundsLE sys B N) (hNp : N < Goldilocks.order)
    (hC : 4 * 2 ^ 133 * (18 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 133 * (18 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 3)
    (hβ : 4 * 2 ^ 133 * (2 * rowItemBound B) ≤ 3 * Goldilocks.order ^ 3)
    (hγ : 4 * 2 ^ 133 * (2 * rowItemBound B * lenBound sys B) ≤ 3 * Goldilocks.order ^ 3)
    (hpin : 4 * 2 ^ 133 * (153 * B.rows) ≤ 3 * Goldilocks.order ^ 3)
    (hfslots : 32 ≤ fslots) (hslots : 56 ≤ slots) (hwidth : 32 ≤ width) {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width) A}
    {Q : ℕ} (hadv : adv.QueryBound Q) (attempt : A → PAttemptPruned Goldilocks GoldilocksExt3 D) :
    prob (fun out l =>
        ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            batchPinnedPrunedSpongeAccepts s₀ starkModel sys true f (attempt out.1) = true ∧
            BatchCoveredPinned sys B (attempt out.1) ∧
            BatchViolatesPinnedJ s₀ starkModel sys (139 / 512) l f (attempt out.1))
      (batchExperimentPinnedSponge s₀ starkModel sys B true adv attempt) [] ≤
      (Q + B.shards * shardQueriesPinnedSponge sys B 32 : ℕ) * ((3 / 4 : ℝ) / 2 ^ 133) +
        3 * ((Q + B.shards * shardQueriesPinnedSponge sys B 32 : ℕ) : ℝ) ^ 2 /
          (2 * Fintype.card D) := by
  have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
  have hlb : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
  exact soundness_verifyBatchTensorMultiArityPinnedPrunedSpongeJ s₀ starkModel sys (139 / 512) B
    hcap hplain Fp3Model.two_ne_zero hmainW hfixed hheightOk hN (Fp3Model.natCast_inj_le hNp)
    (by norm_num) (by norm_num) (by rw [hlb]; norm_num) (L := 18) (by rw [hlb]; norm_num)
    (by positivity) hfslots (by rw [hfri]; exact hslots) (by rw [hfri]; exact Nat.zero_le _)
    (by rw [hfri]; dsimp only [FriParams.ultraCompact400KBZk]; omega) hwidth
    (fun v hs => rbrSound_pcsTensorPMulti_ultraCompact400KB_139_133 sys hfri hcap hdeg hk v hs)
    (roundErrP_ep1Compact_le_133 sys B hC hZ hβ hγ hpin)
    (by positivity) hadv attempt

/-- **The `133`-bit variable-arity pinned batch verifier at Endpoint 1 `compact`
(`FriParams.ultraCompact400KBZk`, `θ = 139 / 512`, `L = 18`, `traceLogDeg ≤ 21`) with the 32-byte
digest (`Digest`), literal 128-bit bound**: `≤ N / 2 ^ 128` for `N = Q + S_max · shardQueries`
with `6 N ≤ 2 ^ 128`. -/
theorem soundness_verifyBatchTensorMultiArityPinnedPrunedSpongeJ_ep1Compact_139_133_digest32
    (B : Bounds) (s₀ : Digest) (sys : System Goldilocks Digest)
    (hfri : sys.fri = FriParams.ultraCompact400KBZk)
    (hdeg : sys.maxLogDegree ≤ 21)
    (hk : ∀ (v : ShardView Goldilocks GoldilocksExt3 Digest Fp3Model), SupportedP starkModel sys v →
      tensorNumChallenges (maxWidth (v.pshape starkModel sys)) +
        tensorNumChallenges (maxOpeningsPerHeight 4 (v.pshape starkModel sys)) ≤ 19)
    (hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain)
    (hmainW : ∀ c ∈ sys.circuits.toList, 0 < c.mainWidth)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    {N : ℕ} (hN : BoundsLE sys B N) (hNp : N < Goldilocks.order)
    (hC : 4 * 2 ^ 133 * (18 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 133 * (18 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 3)
    (hβ : 4 * 2 ^ 133 * (2 * rowItemBound B) ≤ 3 * Goldilocks.order ^ 3)
    (hγ : 4 * 2 ^ 133 * (2 * rowItemBound B * lenBound sys B) ≤ 3 * Goldilocks.order ^ 3)
    (hpin : 4 * 2 ^ 133 * (153 * B.rows) ≤ 3 * Goldilocks.order ^ 3)
    (hfslots : 32 ≤ fslots) (hslots : 56 ≤ slots) (hwidth : 32 ≤ width) {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width) A}
    {Q : ℕ} (hadv : adv.QueryBound Q)
    (hQ : 6 * (Q + B.shards * shardQueriesPinnedSponge sys B 32) ≤ 2 ^ 128)
    (attempt : A → PAttemptPruned Goldilocks GoldilocksExt3 Digest) :
    prob (fun out l =>
        ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            batchPinnedPrunedSpongeAccepts s₀ starkModel sys true f (attempt out.1) = true ∧
            BatchCoveredPinned sys B (attempt out.1) ∧
            BatchViolatesPinnedJ s₀ starkModel sys (139 / 512) l f (attempt out.1))
      (batchExperimentPinnedSponge s₀ starkModel sys B true adv attempt) [] ≤
      ((Q + B.shards * shardQueriesPinnedSponge sys B 32 : ℕ) : ℝ) / 2 ^ 128 := by
  refine le_trans
    (soundness_verifyBatchTensorMultiArityPinnedPrunedSpongeJ_ep1Compact_139_133 B s₀ sys hfri hdeg
      hk hplain hmainW hfixed hheightOk hN hNp hC hZ hβ hγ hpin hfslots hslots hwidth hadv
      attempt) ?_
  rw [card_digest, Nat.cast_pow, Nat.cast_ofNat]
  refine (Budget128.mul_add_le_mul_add (Nat.cast_nonneg _) ?_).trans
    (Budget128.digest32_budget_nat hQ)
  norm_num

end PinnedMultiCompact133

/-! ## 2. Height/Challenge-Guarded `pinPcsMultiH` & Decoded-Key 133-Bit Soundness (`compact`) -/

section KeyedMultiCompact133

variable {D : Type} [Inhabited D] [DecidableEq D]

/-- **One round of `pinPcsMultiH` for Endpoint 1 `compact` (`FriParams.ultraCompact400KBZk`)**
(`θ = 139 / 512`, `Hmax = 25` i.e. `traceLogDeg ≤ 21`, any `Kmax ≤ 19`) has error at most
`(3 / 4) / 2 ^ 133` for EVERY system with `sys.fri = FriParams.ultraCompact400KBZk` (regardless of
`sys.maxLogDegree`, including real decoded EP1 keys with `sys.maxLogDegree = 28`). -/
theorem pinPcsStep_multiH_ep1Compact_139_133_k {fslots slots width : ℕ}
    (sys : System Goldilocks D) (hfri : sys.fri = FriParams.ultraCompact400KBZk)
    {Kmax : ℕ} (hK : Kmax ≤ 19)
    (hfslots : defaultTensorChallengeCap ≤ fslots) (hslots : 56 ≤ slots)
    (hwidth : 32 ≤ width) :
    PinPcsStep
      (pinPcsMultiH (fslots := fslots) (slots := slots) (width := width) sys 25 Kmax (139 / 512))
      ((3 / 4 : ℝ) / 2 ^ 133) := by
  have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
  refine pinPcsStep_multiH_of_pcs sys 25 Kmax hcap (by positivity) hfslots
    (by rw [hfri]; exact hslots) hwidth (by rw [hfri]; exact Nat.zero_le _)
    (by rw [hfri]; dsimp only [FriParams.ultraCompact400KBZk]; omega)
    fun v hs hH hKv => ?_
  refine rbrSound_pcsTensorPMulti_of_nonempty hcap (by positivity) (by norm_num) v hs fun hne => ?_
  have hvalid := scheduleValid_scheduleOfShape hcap hne hs.final
  have hsum_eq := (scheduleValid_iff.mp hvalid).2.1
  have hKv19 : tensorNumChallenges (maxWidth (v.pshape starkModel sys)) +
      tensorNumChallenges (maxOpeningsPerHeight sys.fri.logBlowup (v.pshape starkModel sys)) ≤
        19 := hKv.trans hK
  cases sys
  dsimp only at hfri
  subst hfri
  exact rbrSound_pcsTensorMulti_ultraCompact400KB_139_133 _ _ hH (scheduleOfShape_pos hcap)
    hsum_eq hKv19

/-- **One round of `pinPcsMultiH` for Endpoint 1 `compact` (`FriParams.ultraCompact400KBZk`)**
(`θ = 139 / 512`, `Hmax = 25` i.e. `traceLogDeg ≤ 21`, `Kmax = 14`) has error at most
`(3 / 4) / 2 ^ 133` for EVERY system with `sys.fri = FriParams.ultraCompact400KBZk` (regardless of
`sys.maxLogDegree`, including real decoded EP1 keys with `sys.maxLogDegree = 28`). -/
theorem pinPcsStep_multiH_ep1Compact_139_133 {fslots slots width : ℕ}
    (sys : System Goldilocks D) (hfri : sys.fri = FriParams.ultraCompact400KBZk)
    (hfslots : defaultTensorChallengeCap ≤ fslots) (hslots : 56 ≤ slots)
    (hwidth : 32 ≤ width) :
    PinPcsStep
      (pinPcsMultiH (fslots := fslots) (slots := slots) (width := width) sys 25 14 (139 / 512))
      ((3 / 4 : ℝ) / 2 ^ 133) :=
  pinPcsStep_multiH_ep1Compact_139_133_k sys hfri (by decide) hfslots hslots hwidth

/-- **One round of `pinPcsMultiH` for Endpoint 1 `compact` (`FriParams.ultraCompact400KBZk`)** at
the narrow-circuit `Hmax = 26` (`traceLogDeg ≤ 22`), `Kmax = 9` operating point. -/
theorem pinPcsStep_multiH_ep1Compact_139_133_h26 {fslots slots width : ℕ}
    (sys : System Goldilocks D) (hfri : sys.fri = FriParams.ultraCompact400KBZk)
    (hfslots : defaultTensorChallengeCap ≤ fslots) (hslots : 56 ≤ slots)
    (hwidth : 32 ≤ width) :
    PinPcsStep
      (pinPcsMultiH (fslots := fslots) (slots := slots) (width := width) sys 26 9 (139 / 512))
      ((3 / 4 : ℝ) / 2 ^ 133) := by
  have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
  refine pinPcsStep_multiH_of_pcs sys 26 9 hcap (by positivity) hfslots
    (by rw [hfri]; exact hslots) hwidth (by rw [hfri]; exact Nat.zero_le _)
    (by rw [hfri]; dsimp only [FriParams.ultraCompact400KBZk]; omega)
    fun v hs hH hKv => ?_
  refine rbrSound_pcsTensorPMulti_of_nonempty hcap (by positivity) (by norm_num) v hs fun hne => ?_
  have hvalid := scheduleValid_scheduleOfShape hcap hne hs.final
  have hsum_eq := (scheduleValid_iff.mp hvalid).2.1
  cases sys
  dsimp only at hfri
  subst hfri
  exact rbrSound_pcsTensorMulti_ultraCompact400KB_139_133_h26 _ _ hH (scheduleOfShape_pos hcap)
    hsum_eq hKv

/-- **Fixed-trace keyed variable-arity pinned batch soundness at Endpoint 1 `compact`
(`FriParams.ultraCompact400KBZk`, `θ = 139 / 512`, `L = 18`, `(3 / 4) / 2 ^ 133`), charging
squeeze queries**, for any `sys` (including real decoded EP1 keys with `sys.maxLogDegree = 28`),
over all batches whose active trace log-degrees are at most `21` (`Hmax = 25`) and static tensor
challenge count is at most `19`. -/
theorem soundness_pinnedFixed_ep1Compact_139_133_sq [Fintype D] [Nonempty D]
    {fslots slots width : ℕ} (s₀ : D) (sys : System Goldilocks D) (T : FixedTrace Goldilocks)
    (B : BatchBounds) (hfri : sys.fri = FriParams.ultraCompact400KBZk)
    (hadm : sys.admissible = true) (hmainOk : Admissible.mainWidthOk sys = true)
    (hkey : balanceKeyOk Goldilocks.order B sys = true) (hT : fixedTraceOk sys T = true)
    (hpreH : ∀ ci, Nat.log2 (sys.circuits.getD ci default).preprocessedHeight ≤ 21)
    (hk : tensorNumChallenges (maxWidthBound sys 3) +
        tensorNumChallenges (9 * sys.circuits.size) ≤ 19)
    (hC : 4 * 2 ^ 133 * (18 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 133 * (18 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 3)
    (hβ : 4 * 2 ^ 133 * (2 * rowItemBound B.toBounds) ≤ 3 * Goldilocks.order ^ 3)
    (hγ : 4 * 2 ^ 133 * (2 * rowItemBound B.toBounds * lenBound sys B.toBounds) ≤
      3 * Goldilocks.order ^ 3)
    (hpin : 4 * 2 ^ 133 * (153 * B.toBounds.rows) ≤ 3 * Goldilocks.order ^ 3)
    {N : ℕ} (hN : BoundsLE sys B.toBounds N) (hNp : N < Goldilocks.order)
    (hfslots : 32 ≤ fslots) (hslots : 56 ≤ slots) (hwidth : 32 ≤ width) {A : Type}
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
              ∀ pos < (activeIndices hdr.active).length, hdr.logDegrees.getD pos 0 ≤ 21) ∧
            statementOk sys (preambleClaims (attempt out.1).2.batch.preamble)
              (attempt out.1).2.batch.preamble.messages = true ∧
            ¬ BatchStatementHolds starkModel sys T B (attempt out.1).2.batch.preamble)
      (batchExperimentPinnedFixed s₀ starkModel sys T B.toBounds true adv attempt) [] ≤
      (Qs + B.shards * shardQueriesPinnedSponge sys B.toBounds 32 : ℕ) * ((3 / 4 : ℝ) / 2 ^ 133) +
        3 * ((Q + B.shards * shardQueriesPinnedSponge sys B.toBounds 32 +
          fixedRootQueries starkModel sys T : ℕ) : ℝ) ^ 2 / (2 * Fintype.card D) := by
  have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
  have hlb : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
  exact soundness_pinnedFixed_multi_133_sq s₀ sys T B 21 19 18 (139 / 512) hcap
    (by positivity) (by norm_num) (by rw [hlb]; norm_num) (by rw [hlb]; norm_num)
    (fun d => by
      have h25 : 21 + sys.fri.logBlowup = 25 := by omega
      rw [h25]
      exact pinPcsStep_multiH_ep1Compact_139_133_k (sys.withFixedCommit d) hfri le_rfl
        hfslots hslots hwidth)
    hadm hmainOk hkey hT hpreH hk hC hZ hβ hγ
    (by rw [show Nat.choose 18 2 = 153 by decide]; exact hpin) hN hNp hfslots hadv hadvS attempt

end KeyedMultiCompact133

end Cryptix.CertiFRI.P3.GoldilocksExt3

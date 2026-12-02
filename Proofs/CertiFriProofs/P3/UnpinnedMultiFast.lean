import CertiFriProofs.P3.VerifyBytesUnpinnedMultiKeyed

/-!
# The fast 8-ary profile: `(logBlowup 4, 62 queries, query proof of work 24)`

`FriParams.compact400KBFast` folds with arity up to `8` (`maxLogArity = 3`) down to a final
polynomial of length `256` (`logFinalPolyLen = 8`), with blowup `16`, `62` queries, no
commit-phase proof of work and a `24`-bit query proof of work. This file carries the chain of the
two `EP1` presets (`P3/GoldilocksExt3JohnsonLogup.lean`, `P3/GoldilocksExt3OneShardFixedMulti.lean`,
`P3/VerifyBytesUnpinnedMultiKeyed.lean`) to it, at agreement `θ = 79 / 256`:

* the query error: `(79 / 256) ^ 62 / 2 ^ 24 ≤ (3 / 4) / 2 ^ 128` (`johnson_79_256_fast_le`);
* `rbrSound_pcsTensorMultiJoint_compact400KBFast_full`, `rbrSound_pcsTensorMultiJointJ_compact400KBFast`:
  the joint variable-arity tensor PCS is round-by-round sound with error `(3 / 4) / 2 ^ 128` per
  round, for traces of height at most `2 ^ 28` (`logMaxHeight ≤ 32`), with the curve-list
  constants of `compact400KBBalanced` (`Rmax = 5`, `Lmax = 33`, `LJ_ub = 6`), which bound those of
  `θ = 79 / 256`;
* `soundness_tensorFixedMulti_compact400KBFast_checked_sq`: the ideal-model one-shard theorem for a
  key generated from fixed traces, with the numeric check at Johnson list bound `L = 8`;
* `verifyBytes_oneShard_soundness_ep1Fast_keyed`: the byte-level theorem, with the statement and
  bound of `verifyBytes_oneShard_soundness_ep1Balanced_keyed`.
-/

namespace CertiFri.FriParams

/-- Fast 400KB multi-arity FRI parameters: blowup `16` (`logBlowup = 4`), up to 8-ary folding
(`maxLogArity = 3`), final polynomial length `256` (`logFinalPolyLen = 8`), `62` queries, no
commit-phase proof of work and a `24`-bit query proof of work. -/
def compact400KBFast : FriParams where
  logBlowup := 4
  logFinalPolyLen := 8
  maxLogArity := 3
  numQueries := 62
  commitPowBits := 0
  queryPowBits := 24

end CertiFri.FriParams

namespace CertiFri.P3.GoldilocksExt3

open CertiFri.Stark CertiFri.Stark.Model CertiFri.Fri CertiFri.Exec CertiFri.Exec.Stark
  CertiFri.Oracle CertiFri.PcsRbr OracleComp CertiFri.P3.Exec

/-- **The query error of the fast profile at `θ = 79 / 256`.** -/
theorem johnson_79_256_fast_le :
    ((79 / 256 : ℝ) ^ 62) / (2 : ℝ) ^ 24 ≤ (3 / 4 : ℝ) / (2 : ℝ) ^ 128 := by
  norm_num

/-- **Joint-agreement variable-arity Johnson `RbrSound` for `FriParams.compact400KBFast`**
(`θ = 79 / 256`, `kCol + kOpen ≤ 32`, full Goldilocks two-adicity `logMaxHeight ≤ 32`). -/
theorem rbrSound_pcsTensorMultiJoint_compact400KBFast_full (shape : ClaimShape)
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
        (PcsRbr.doomedTensorMultiJoint P.ldt P.shift
          (tensorCoordMulti FriParams.compact400KBFast shape arities)
          (79 / 256) P.queries))
      (fun _ => (3 / 4 : ℝ) / (2 : ℝ) ^ 128) := by
  simpa only [Nat.cast_ofNat] using
    rbrSound_pcsTensorMultiJoint_johnson_log_of_profile 4 79 256 5 33 6 32 32
      FriParams.compact400KBFast shape arities rfl (by decide) hmax le_rfl hpos hsum_eq
      hk (by decide)
      (by simp only [FriParams.compact400KBFast, Nat.cast_ofNat]; exact johnson_79_256_fast_le)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by norm_num)
      (by unfold curveListRatioBound Goldilocks.order; norm_num)
      (by unfold curveListRatioBound Goldilocks.order; norm_num)

section Shard

variable {D : Type} [Inhabited D] [DecidableEq D]

omit [Inhabited D] [DecidableEq D] in
/-- Joint variable-arity tensor PCS bound for every Johnson-supported `FriParams.compact400KBFast`
shard (`θ = 79 / 256`, full Goldilocks two-adicity `maxLogDegree + 4 ≤ 32`). -/
theorem rbrSound_pcsTensorMultiJointJ_compact400KBFast (sys : System Goldilocks D)
    (hfri : sys.fri = FriParams.compact400KBFast) (hcap : 0 < sys.fri.maxLogArity)
    (v : ShardView Goldilocks GoldilocksExt3 D Fp3Model) (hs : SupportedJ starkModel sys v) :
    RbrSound ((hs.sup.paramsMulti hcap).rounds + 2)
      (grindDoomed (powBitsMulti sys.fri (scheduleOfShape sys.fri (v.shape starkModel sys)))
        (PcsRbr.doomedTensorMultiJoint (hs.sup.paramsMulti hcap).ldt
          (hs.sup.paramsMulti hcap).shift (starkTensorCoordMulti starkModel sys hs.sup hcap)
          (79 / 256) (hs.sup.paramsMulti hcap).queries))
      fun _ => (3 / 4 : ℝ) / 2 ^ 128 := by
  refine rbrSound_pcsTensorMultiJointJ_of_nonempty (hcap := hcap) (by positivity) (by norm_num) v hs
    fun hne => ?_
  have hvalid := scheduleValid_scheduleOfShape hcap hne hs.sup.final
  have hsum_eq := (scheduleValid_iff.mp hvalid).2.1
  have hmax : logMaxHeight sys.fri.logBlowup (v.shape starkModel sys) ≤ 32 := hs.sup.two
  have hk := hs.cap
  cases sys
  dsimp only at hfri
  subst hfri
  exact rbrSound_pcsTensorMultiJoint_compact400KBFast_full _ _ hmax (scheduleOfShape_pos hcap)
    hsum_eq hk

end Shard

section Ideal

variable {D : Type} [Inhabited D] [DecidableEq D] [Fintype D] [Nonempty D]
  {fslots slots width : ℕ}

/-- **The one-shard variable-arity tensor batch verifier at `FriParams.compact400KBFast` over
`GoldilocksExt3`, for a key generated from the fixed traces `T`, charging the squeeze queries.**
As `soundness_tensorFixedMulti_compact400KBBalanced_checked_sq`: the numeric bounds at `L = 8`
and traces of height at most `2 ^ 28`. -/
theorem soundness_tensorFixedMulti_compact400KBFast_checked_sq (s₀ : D)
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
    (attempt : A → D × BAttemptPruned Goldilocks GoldilocksExt3 D) :
    have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
    prob (fun out l =>
        ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            tensorFixedMultiAccepts s₀ starkModel sys T f (attempt out.1) = true ∧
            BatchCoveredPruned B.toBounds (attempt out.1).2 ∧
            statementOk sys (preambleClaims (attempt out.1).2.preamble)
              (attempt out.1).2.preamble.messages = true ∧
            ¬ OneShardStatementHolds starkModel sys T B (attempt out.1).2.preamble)
      (batchExperimentTensorMultiFixed s₀ starkModel sys T hcap B.toBounds adv attempt) [] ≤
      (Qs + B.shards * shardQueriesPrunedSponge sys B.toBounds 32 : ℕ) * ((3 / 4 : ℝ) / 2 ^ 128) +
        3 * ((Q + B.shards * shardQueriesPrunedSponge sys B.toBounds 32 +
          fixedRootQueries starkModel sys T : ℕ) : ℝ) ^ 2 / (2 * Fintype.card D) := by
  intro hcap
  obtain ⟨hC, hZ, hB, hG, hN, hNp⟩ := Admissible.numericOk_sound hnum
  obtain ⟨hfixed, hheightOk, hplain⟩ := CertiFri.Stark.System.admissible_sound hadm
  have := fp3Model_charP
  have hlb : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
  exact soundness_tensorFixedMulti_sq s₀ starkModel sys T (79 / 256) hcap B hplain
    Fp3Model.two_ne_zero hfixed hheightOk (by rw [hlb]; exact htwo) hshards1 hN
    (Fp3Model.natCast_inj_le hNp) (by omega) (by norm_num) (by norm_num) (by rw [hlb]; norm_num)
    (L := 8) (by rw [hlb]; norm_num) (by positivity) hfslots hslots
    (by rw [hfri]; exact Nat.zero_le _)
    (by rw [hfri]; dsimp only [FriParams.compact400KBFast]; omega) hwidth
    (fun d v hs => rbrSound_pcsTensorMultiJointJ_compact400KBFast (sys.withFixedCommit d) hfri
      hcap v hs)
    (roundErrJ1_le_128 sys B.toBounds 8 hB hG hC hZ) (by positivity) hkey hT hadv hadvS attempt

end Ideal

end CertiFri.P3.GoldilocksExt3

namespace CertiFri.P3.VerifyBytesUnpinnedMultiKeyed

open CertiFri.Oracle CertiFri.Oracle.OracleComp CertiFri.Exec CertiFri.Exec.Stark CertiFri.Stark
open Encoding ByteOracle ByteLink ByteLinkHybrid ByteLinkSoundness CertiFri.P3.Wire GoldilocksExt3
  ByteLinkPinnedFixed ByteLinkUnpinnedFixed VerifyBytesPinnedKeyed

theorem multiArity_of_compact400KBFast {P : Profile}
    (hfri : P.fri = FriParams.compact400KBFast) : P.multiArity = true := by
  rw [Profile.multiArity, hfri]
  decide

/-- **Random-oracle soundness of `Profile.verifyBytes` for one shard and keys generated from fixed
traces, at `FriParams.compact400KBFast`** (`logBlowup 4`, `62` queries, query proof of work `24`,
arity up to `8`, final polynomial of length `256`), with the numeric check at `L = 8` and
traces of height at most `2 ^ 27` (`Key.toSystem_maxLogDegree`); otherwise as
`verifyBytes_oneShard_soundness_ep1Balanced_keyed`. -/
theorem verifyBytes_oneShard_soundness_ep1Fast_keyed {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hshards1 : P.bounds.shards = 1) (hfri : P.fri = FriParams.compact400KBFast)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
    (hkey : oneShardBalanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ OneShardStatementHolds starkModel sys T P.bounds
                (batchOf (output out.1.2).2.2).preamble)
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, batchOf (output p.2).2.2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              ((((NT + Q) + (NT + N) : ℕ) : ℝ) * (((NT + Q) + (NT + N) : ℕ) - 1) +
                  ((NT + Q) + (NT + N) : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) *
                  (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2 :=
  verifyBytesUnpinnedMulti_keyed_of_ideal (Key.wireOk_spec hw) hck hks
    (multiArity_of_compact400KBFast hfri) (by rw [hfri]; decide) hnum hstmt s₀
    fun hf _ _ _ _ hadv hadvS attempt =>
      soundness_tensorFixedMulti_compact400KBFast_checked_sq s₀ sys T P.bounds
        (hf.trans hfri) hadm hnum hkey hT hshards1
        (by rw [Key.toSystem_maxLogDegree hks, hf.trans hfri]; decide) (le_max_right _ _)
        le_rfl (by norm_num) hadv hadvS attempt

end CertiFri.P3.VerifyBytesUnpinnedMultiKeyed

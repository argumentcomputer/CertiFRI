import CryptixProofs.CertiFRI.Exec.Stark.SoundnessTensorJohnsonLogupZk
import CryptixProofs.CertiFRI.P3.GoldilocksExt3JohnsonLogup
import Cryptix.CertiFRI.P3.WireZk

/-!
# One-shard soundness of the hiding verifier with LogUp balance over `GoldilocksExt3`

Concrete instance of `soundness_verifyBatchTensorMultiArityPrunedSpongeJ1Zk`
(`Exec/Stark/SoundnessTensorJohnsonLogupZk.lean`) over `GoldilocksExt3` (`Fp3Model`,
`|K| = p ^ 3`) for `FriParams.ultraCompact400KBZk` (`logBlowup = 4`, 8-ary folding, 55 queries,
query proof of work `30`) at `θ = 37 / 128`, Johnson list bound `L = 10`:

* `roundErrJ1Zk_le_128`: every round error of the one-shard hiding state function with LogUp
  balance is at most `(3 / 4) / 2 ^ 128`, under explicit size hypotheses on the lookup bounds,
  on `L * (constraintBound - 1)` and on `L * zetaBoundZkMasked + cosetBoundZk`.
* `rbrSound_pcsTensorMultiJointJZk_ultraCompact400KBZk`: the joint opening protocol of every
  supported hiding shard has round errors `(3 / 4) / 2 ^ 128`, for systems whose doubled traces
  stay within the profile (`maxLogDegree + 5 ≤ 31`).
* `soundness_verifyBatchTensorMultiArityPrunedSpongeJ1Zk_ultraCompact400KBZk`: **an adversary
  making `Q` oracle queries makes the hiding batch verifier accept a covered one-shard batch
  whose shard has no tuple of its hiding ball satisfying the constraints of the hiding check
  with balanced lookup messages with probability at most
  `N · (3 / 4) / 2 ^ 128 + 3 N ^ 2 / (2 |D|)`**, any number of circuits and of active circuits,
  given the unpruning of accepted hiding checks (`UnpruneZk`).

## The size hypotheses

The lookup rounds are those of the ordinary shape (`hB`, `hG`, unchanged), the constraint round
is unchanged (`hC`), and the round of `ζ` reads the masked bound and the cosets of the hiding
shape: `4 · 2 ^ 128 · (10 · zetaBoundZkMasked + cosetBoundZk) ≤ 3 p ^ 3`. Every column of a
hiding proof has twice the height of its trace, so the first domain is at most
`maxLogDegree + 1 + 4`; the joint tensor PCS theorem of the profile needs it at most `31`
(at `32` its `α` condition fails for 32 tensor challenges). The system of a hiding key
(`ZkKey.toSystem`) has `maxLogDegree = twoAdicity - 2 - logBlowup = 26`, so
`maxLogDegree + 5 ≤ 31` holds for every hiding key at `logBlowup = 4`
(`ZkKey.maxLogDegree_add_five_le_of_toSystem`).
-/

namespace Cryptix.CertiFRI.P3.GoldilocksExt3

open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark
  Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.PcsRbr OracleComp Cryptix.CertiFRI.P3.Exec

section JohnsonLogupZk

variable {D : Type} [Inhabited D] [DecidableEq D]

set_option maxRecDepth 4000 in
omit [Inhabited D] [DecidableEq D] in
/-- **Every round error of the one-shard hiding state function with LogUp balance is at most
`(3 / 4) / 2 ^ 128`** over `GoldilocksExt3`, with the `ζ` bound `zetaBoundZkMasked`. -/
theorem roundErrJ1Zk_le_128 (sys : System Goldilocks D) (B : Bounds) (L : ℕ)
    (hB : 4 * 2 ^ 128 * (L * (2 * itemBound sys B)) ≤ 3 * Goldilocks.order ^ 3)
    (hG : 4 * 2 ^ 128 * (L * (2 * itemBound sys B * lenBound sys B)) ≤ 3 * Goldilocks.order ^ 3)
    (hC : 4 * 2 ^ 128 * (L * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (L * zetaBoundZkMasked sys + cosetBoundZk sys) ≤
      3 * Goldilocks.order ^ 3)
    (i : ℕ) :
    roundErrJ1Zk starkModel sys B L (zetaBoundZkMasked sys) ((3 / 4 : ℝ) / 2 ^ 128) i ≤
      (3 / 4 : ℝ) / 2 ^ 128 := by
  have hcard : (Fintype.card Fp3Model : ℝ) = (Goldilocks.order : ℝ) ^ 3 := by
    rw [Fp3Model.card_fp3Model, Nat.cast_pow]
  have hP : (0 : ℝ) < (Goldilocks.order : ℝ) ^ 3 := by
    rw [← hcard]; exact_mod_cast Fintype.card_pos
  have hT : (0 : ℝ) < (2 : ℝ) ^ 128 := by positivity
  unfold roundErrJ1Zk
  split_ifs with h0 h1 h2 h3
  · rw [hcard, mul_div_assoc', div_le_div_iff₀ hP hT]
    have h : ((4 * 2 ^ 128 * (L * (2 * itemBound sys B)) : ℕ) : ℝ) ≤
        ((3 * Goldilocks.order ^ 3 : ℕ) : ℝ) := by exact_mod_cast hB
    push_cast at h ⊢; linarith
  · rw [hcard, mul_div_assoc', div_le_div_iff₀ hP hT]
    have h : ((4 * 2 ^ 128 * (L * (2 * itemBound sys B * lenBound sys B)) : ℕ) : ℝ) ≤
        ((3 * Goldilocks.order ^ 3 : ℕ) : ℝ) := by exact_mod_cast hG
    push_cast at h ⊢; linarith
  · rw [starkModel_extData_d, hcard, mul_div_assoc', div_le_div_iff₀ hP hT]
    have h : ((4 * 2 ^ 128 * (L * (constraintBound sys 3 - 1)) : ℕ) : ℝ) ≤
        ((3 * Goldilocks.order ^ 3 : ℕ) : ℝ) := by exact_mod_cast hC
    push_cast at h ⊢; linarith
  · rw [hcard, mul_div_assoc', ← add_div, div_le_div_iff₀ hP hT]
    have h : ((4 * 2 ^ 128 * (L * zetaBoundZkMasked sys + cosetBoundZk sys) : ℕ) : ℝ) ≤
        ((3 * Goldilocks.order ^ 3 : ℕ) : ℝ) := by exact_mod_cast hZ
    push_cast at h ⊢; linarith
  · exact le_rfl

omit [Inhabited D] [DecidableEq D] in
/-- **The joint opening protocol of every supported hiding shard of an
`FriParams.ultraCompact400KBZk` system (`θ = 37 / 128`)** has round errors `(3 / 4) / 2 ^ 128`,
when the doubled traces stay within the profile (`maxLogDegree + 5 ≤ 31`). -/
theorem rbrSound_pcsTensorMultiJointJZk_ultraCompact400KBZk (sys : System Goldilocks D)
    (hfri : sys.fri = FriParams.ultraCompact400KBZk) (hcap : 0 < sys.fri.maxLogArity)
    (htwo : sys.maxLogDegree + 5 ≤ 31) (prm : HidingParams)
    (v : ShardView Goldilocks GoldilocksExt3 D Fp3Model) (hs : SupportedZk starkModel sys prm v) :
    RbrSound ((hs.paramsMulti hcap).rounds + 2)
      (grindDoomed (powBitsMulti sys.fri (scheduleOfShape sys.fri (v.shapeZk starkModel sys prm)))
        (PcsRbr.doomedTensorMultiJoint (hs.paramsMulti hcap).ldt (hs.paramsMulti hcap).shift
          (starkTensorCoordMultiZk starkModel sys prm hs hcap) (37 / 128)
          (hs.paramsMulti hcap).queries))
      fun _ => (3 / 4 : ℝ) / 2 ^ 128 := by
  refine rbrSound_pcsTensorMultiJointJZk_of_nonempty (hcap := hcap) (by positivity) (by norm_num)
    v hs fun hne => ?_
  have hvalid := scheduleValid_scheduleOfShape hcap hne hs.final
  have hsum_eq := (scheduleValid_iff.mp hvalid).2.1
  have hlb : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
  have hmax : logMaxHeight sys.fri.logBlowup (v.shapeZk starkModel sys prm) ≤ 31 :=
    hs.height.trans (by rw [hlb]; omega)
  have hk := hs.cap
  cases sys
  dsimp only at hfri
  subst hfri
  exact rbrSound_pcsTensorMultiJoint_ultraCompact400KBZk_full _ _ hmax (scheduleOfShape_pos hcap)
    hsum_eq hk

omit [Inhabited D] [DecidableEq D] in
/-- **The joint opening protocol of every supported hiding shard of an
`FriParams.ultraCompact400KBZkLb5` system (`lb = 5`, `θ = 27 / 128`)** has round errors
`(3 / 4) / 2 ^ 128`, when the doubled traces stay within the profile (`maxLogDegree + 6 ≤ 31`). -/
theorem rbrSound_pcsTensorMultiJointJZk_ultraCompact400KBZkLb5 (sys : System Goldilocks D)
    (hfri : sys.fri = FriParams.ultraCompact400KBZkLb5) (hcap : 0 < sys.fri.maxLogArity)
    (htwo : sys.maxLogDegree + 1 + 5 ≤ 31) (prm : HidingParams)
    (v : ShardView Goldilocks GoldilocksExt3 D Fp3Model) (hs : SupportedZk starkModel sys prm v) :
    RbrSound ((hs.paramsMulti hcap).rounds + 2)
      (grindDoomed (powBitsMulti sys.fri (scheduleOfShape sys.fri (v.shapeZk starkModel sys prm)))
        (PcsRbr.doomedTensorMultiJoint (hs.paramsMulti hcap).ldt (hs.paramsMulti hcap).shift
          (starkTensorCoordMultiZk starkModel sys prm hs hcap) (27 / 128)
          (hs.paramsMulti hcap).queries))
      fun _ => (3 / 4 : ℝ) / 2 ^ 128 := by
  refine rbrSound_pcsTensorMultiJointJZk_of_nonempty (hcap := hcap) (by positivity) (by norm_num)
    v hs fun hne => ?_
  have hvalid := scheduleValid_scheduleOfShape hcap hne hs.final
  have hsum_eq := (scheduleValid_iff.mp hvalid).2.1
  have hlb : sys.fri.logBlowup = 5 := by rw [hfri]; rfl
  have hmax : logMaxHeight sys.fri.logBlowup (v.shapeZk starkModel sys prm) ≤ 31 :=
    hs.height.trans (by rw [hlb]; omega)
  have hk := hs.cap
  cases sys
  dsimp only at hfri
  subst hfri
  exact rbrSound_pcsTensorMultiJoint_ultraCompact400KBZkLb5_full _ _ hmax (scheduleOfShape_pos hcap)
    hsum_eq hk

omit [Inhabited D] [DecidableEq D] in
/-- **The joint opening protocol of every supported hiding shard of a
`FriParams.compact400KBBalancedLb5` system (`lb = 5`, `θ = 109 / 512`)** has round errors
`(3 / 4) / 2 ^ 128`, when the doubled traces stay within the profile (`maxLogDegree + 6 ≤ 31`). -/
theorem rbrSound_pcsTensorMultiJointJZk_compact400KBBalancedLb5 (sys : System Goldilocks D)
    (hfri : sys.fri = FriParams.compact400KBBalancedLb5) (hcap : 0 < sys.fri.maxLogArity)
    (htwo : sys.maxLogDegree + 1 + 5 ≤ 31) (prm : HidingParams)
    (v : ShardView Goldilocks GoldilocksExt3 D Fp3Model) (hs : SupportedZk starkModel sys prm v) :
    RbrSound ((hs.paramsMulti hcap).rounds + 2)
      (grindDoomed (powBitsMulti sys.fri (scheduleOfShape sys.fri (v.shapeZk starkModel sys prm)))
        (PcsRbr.doomedTensorMultiJoint (hs.paramsMulti hcap).ldt (hs.paramsMulti hcap).shift
          (starkTensorCoordMultiZk starkModel sys prm hs hcap) (109 / 512)
          (hs.paramsMulti hcap).queries))
      fun _ => (3 / 4 : ℝ) / 2 ^ 128 := by
  refine rbrSound_pcsTensorMultiJointJZk_of_nonempty (hcap := hcap) (by positivity) (by norm_num)
    v hs fun hne => ?_
  have hvalid := scheduleValid_scheduleOfShape hcap hne hs.final
  have hsum_eq := (scheduleValid_iff.mp hvalid).2.1
  have hlb : sys.fri.logBlowup = 5 := by rw [hfri]; rfl
  have hmax : logMaxHeight sys.fri.logBlowup (v.shapeZk starkModel sys prm) ≤ 31 :=
    hs.height.trans (by rw [hlb]; omega)
  have hk := hs.cap
  cases sys
  dsimp only at hfri
  subst hfri
  exact rbrSound_pcsTensorMultiJoint_compact400KBBalancedLb5_full _ _ hmax
    (scheduleOfShape_pos hcap) hsum_eq hk

omit [Inhabited D] [DecidableEq D] in
/-- **The joint opening protocol of every supported hiding shard of a
`FriParams.compact400KBFastLb5` system (`lb = 5`, `θ = 109 / 512`)** has round errors
`(3 / 4) / 2 ^ 128`, when the doubled traces stay within the profile (`maxLogDegree + 6 ≤ 31`). -/
theorem rbrSound_pcsTensorMultiJointJZk_compact400KBFastLb5 (sys : System Goldilocks D)
    (hfri : sys.fri = FriParams.compact400KBFastLb5) (hcap : 0 < sys.fri.maxLogArity)
    (htwo : sys.maxLogDegree + 1 + 5 ≤ 31) (prm : HidingParams)
    (v : ShardView Goldilocks GoldilocksExt3 D Fp3Model) (hs : SupportedZk starkModel sys prm v) :
    RbrSound ((hs.paramsMulti hcap).rounds + 2)
      (grindDoomed (powBitsMulti sys.fri (scheduleOfShape sys.fri (v.shapeZk starkModel sys prm)))
        (PcsRbr.doomedTensorMultiJoint (hs.paramsMulti hcap).ldt (hs.paramsMulti hcap).shift
          (starkTensorCoordMultiZk starkModel sys prm hs hcap) (109 / 512)
          (hs.paramsMulti hcap).queries))
      fun _ => (3 / 4 : ℝ) / 2 ^ 128 := by
  refine rbrSound_pcsTensorMultiJointJZk_of_nonempty (hcap := hcap) (by positivity) (by norm_num)
    v hs fun hne => ?_
  have hvalid := scheduleValid_scheduleOfShape hcap hne hs.final
  have hsum_eq := (scheduleValid_iff.mp hvalid).2.1
  have hlb : sys.fri.logBlowup = 5 := by rw [hfri]; rfl
  have hmax : logMaxHeight sys.fri.logBlowup (v.shapeZk starkModel sys prm) ≤ 31 :=
    hs.height.trans (by rw [hlb]; omega)
  have hk := hs.cap
  cases sys
  dsimp only at hfri
  subst hfri
  exact rbrSound_pcsTensorMultiJoint_compact400KBFastLb5_full _ _ hmax
    (scheduleOfShape_pos hcap) hsum_eq hk

/-- **The system of a hiding key at `logBlowup = lb ≤ 30` satisfies the height hypothesis**
`maxLogDegree + 1 + lb ≤ 31`: `ZkKey.toSystem` sets
`maxLogDegree = twoAdicity - 2 - logBlowup`. -/
theorem ZkKey.maxLogDegree_add_succ_lb_le_of_toSystem {k : Cryptix.CertiFRI.P3.Wire.ZkKey}
    {sys : System Goldilocks Cryptix.CertiFRI.P3.Digest} {lb : ℕ} (hs : k.toSystem = some sys)
    (hlb : k.key.params.logBlowup = lb) (hlb30 : lb ≤ 30) :
    sys.maxLogDegree + 1 + lb ≤ 31 := by
  unfold Cryptix.CertiFRI.P3.Wire.ZkKey.toSystem Cryptix.CertiFRI.P3.Wire.Key.buildSystem at hs
  split_ifs at hs
  obtain ⟨s, -, rfl⟩ := Option.map_eq_some_iff.mp hs
  simp only [hlb, Cryptix.CertiFRI.P3.Wire.twoAdicity]
  omega

/-- **The system of a hiding key at `logBlowup = 4` satisfies the height hypothesis**
`maxLogDegree + 5 ≤ 31`: `ZkKey.toSystem` sets `maxLogDegree = twoAdicity - 2 - logBlowup`. -/
theorem ZkKey.maxLogDegree_add_five_le_of_toSystem {k : Cryptix.CertiFRI.P3.Wire.ZkKey}
    {sys : System Goldilocks Cryptix.CertiFRI.P3.Digest} (hs : k.toSystem = some sys)
    (hlb : k.key.params.logBlowup = 4) : sys.maxLogDegree + 5 ≤ 31 := by
  unfold Cryptix.CertiFRI.P3.Wire.ZkKey.toSystem Cryptix.CertiFRI.P3.Wire.Key.buildSystem at hs
  split_ifs at hs
  obtain ⟨s, -, rfl⟩ := Option.map_eq_some_iff.mp hs
  simp [hlb, Cryptix.CertiFRI.P3.Wire.twoAdicity]
end JohnsonLogupZk

section ConcreteJohnsonLogupZk

variable {D : Type} [Inhabited D] [DecidableEq D] [Fintype D] [Nonempty D]
  {fslots slots width : ℕ} {S : Type}

/-- **One-shard (`B.shards = 1`) soundness of the hiding batch verifier with LogUp balance,
Endpoint 1 zero-knowledge profile** (`FriParams.ultraCompact400KBZk`, `θ = 37 / 128`, `L = 10`),
any number of circuits and of active circuits: an adversary making `Q` oracle queries makes the
hiding batch verifier accept a covered one-shard batch whose shard has no tuple of its hiding ball
satisfying the constraints of the hiding check with balanced lookup messages with probability at
most `N · (3 / 4) / 2 ^ 128 + 3 N ^ 2 / (2 |D|)`, `N = Q + B.shards · shardQueriesPrunedSponge`,
given the unpruning of accepted hiding checks against every oracle (`UnpruneZk`). -/
theorem soundness_verifyBatchTensorMultiArityPrunedSpongeJ1Zk_ultraCompact400KBZk (s₀ : D)
    (sys : System Goldilocks D) (hfri : sys.fri = FriParams.ultraCompact400KBZk)
    (prm : HidingParams) {sw : ℕ} (ι : S → Vector Fp3Model sw) (B : Bounds)
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk) (htwo : sys.maxLogDegree + 5 ≤ 31)
    (hshards1 : B.shards = 1) {N : ℕ} (hN : BoundsLE sys B N) (hNp : N < Goldilocks.order)
    (hB : 4 * 2 ^ 128 * (10 * (2 * itemBound sys B)) ≤ 3 * Goldilocks.order ^ 3)
    (hG : 4 * 2 ^ 128 * (10 * (2 * itemBound sys B * lenBound sys B)) ≤ 3 * Goldilocks.order ^ 3)
    (hC : 4 * 2 ^ 128 * (10 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (10 * zetaBoundZkMasked sys + cosetBoundZk sys) ≤
      3 * Goldilocks.order ^ 3)
    (hfslots : 32 ≤ fslots) (hslots : 56 ≤ slots) (hwidth : 32 ≤ width)
    (hunp : ∀ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width x,
      have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
      UnpruneZk s₀ starkModel sys prm ι hcap f)
    {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width) A}
    {Q : ℕ} (hadv : adv.QueryBound Q) (attempt : A → BAttemptPrunedZk Goldilocks GoldilocksExt3 D S) :
    have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
    prob (fun out l =>
        ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            batchTensorMultiArityPrunedSpongeAcceptsZk s₀ starkModel sys prm ι f (attempt out.1) =
              true ∧
            BatchCoveredZk B (attempt out.1) ∧
            BatchViolatesOrUnbalancedTensorPrunedSpongeJ1Zk s₀ starkModel sys prm (37 / 128) sw l f
              (attempt out.1))
      (batchExperimentTensorMultiStarkPrunedSpongeZk s₀ starkModel sys prm ι hcap B adv attempt)
        [] ≤
      (Q + B.shards * shardQueriesPrunedSponge sys B 32 : ℕ) * ((3 / 4 : ℝ) / 2 ^ 128) +
        3 * ((Q + B.shards * shardQueriesPrunedSponge sys B 32 : ℕ) : ℝ) ^ 2 /
          (2 * Fintype.card D) := by
  intro hcap
  have hlb : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
  exact soundness_verifyBatchTensorMultiArityPrunedSpongeJ1Zk s₀ starkModel sys prm ι hcap
    (37 / 128) B hplain Fp3Model.two_ne_zero hfixed hheightOk
    (by rw [hlb]; exact htwo.trans (by decide)) hshards1 hN (Fp3Model.natCast_inj_le hNp)
    (by norm_num) (by norm_num) (by rw [hlb]; norm_num) (L := 10) (by rw [hlb]; norm_num)
    (by positivity) hfslots (by rw [hfri]; exact hslots) (by rw [hfri]; exact Nat.zero_le _)
    (by rw [hfri]; dsimp only [FriParams.ultraCompact400KBZk]; omega) hwidth
    (fun v hs => rbrSound_pcsTensorMultiJointJZk_ultraCompact400KBZk sys hfri hcap htwo prm v hs)
    (roundErrJ1Zk_le_128 sys B 10 hB hG hC hZ) (by positivity) hunp hadv attempt

end ConcreteJohnsonLogupZk

end Cryptix.CertiFRI.P3.GoldilocksExt3

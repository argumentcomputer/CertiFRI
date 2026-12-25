import CryptixProofs.CertiFRI.Exec.Stark.JohnsonZk
import CryptixProofs.CertiFRI.Exec.MultiArity.StarkState
import CryptixProofs.CertiFRI.Exec.Stark.SpongeGoodLogTensor

/-!
# The Johnson-regime state function of the hiding STARK, multi-arity

Hiding counterpart of the Johnson-regime multi-arity state function `sdoomedTensorMultiJL`
(`Exec/MultiArity/StarkState.lean`), for proofs of the hiding shape checked by
`checkAfterChallengesTensorMultiArityZk` with one active circuit. The transcript of a hiding
shard is that of an ordinary one (the first message, `β`, `γ` with the lookup commitment and
sums, the quotient commitment, the opened values, then the rounds of the opening protocol), so
the view of a chain is `tViewOf`. What changes is what the view is checked against:

* the opening claims have the shape `hidingShape` (`ShardView.shapeZk`): every matrix at twice
  its trace height, a randomizer matrix under the quotient commitment;
* the opening points are `ζ` and the successor of `ζ` on the trace domain, of half the committed
  height (`shapePointsZk`);
* the shard events are the hiding Johnson-ball events of `Exec/Stark/JohnsonZk.lean`, and the
  executable checks those of the hiding verifier (`ShardView.CheckZk`).

## Main results

* `fractionLE_sdoomedTensorMultiJLZk`: round-by-round soundness with errors `0, 0` (no lookup
  claim), `L * (constraintBound - 1) / |K|` (`α`), `L * zetaBoundZk / |K| + cosetBoundZk / |K|`
  (`ζ`), and `εpcs`, a bound on the errors of the opening protocol at the hiding claim shape.
* `prob_not_goodLogTensorMultiSpongeJZk_le`: in any computation of `N` oracle queries of the
  incremental-sponge oracle, a log that is not good for the hiding state function has probability
  at most `N * εmax + 3 N ^ 2 / (2 |D|)`.
* `good_of_sdoomedTensorMultiJLZk`: **in a doomed full transcript of a system with one circuit on
  which the hiding executable checks pass, the proof-of-work checks pass and the opening protocol
  accepts, the active circuit has a tuple of its Johnson ball satisfying every constraint.**
-/

namespace Cryptix.CertiFRI.Exec.Stark

open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.PcsRbr
  OracleComp Polynomial

variable {F EF D K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Field K] [DecidableEq K] [Inhabited D] [DecidableEq D]

/-! ## The opening points of a hiding proof -/

section PointsZk

/-- The opening points of a hiding claim shape: for every matrix committed at log-height `h`, `ζ`
and, if it is opened at two points, the successor of `ζ` on the domain of `2 ^ (h - 1)` points. -/
def shapePointsZk (shape : ClaimShape) (ζ : EF) : Array EF :=
  (shape.flatMap fun mats => mats.flatMap fun m =>
    (List.range m.numPoints).map fun p =>
      if p = 0 then ζ else nextPoint (F := F) (m.logDegree - 1) ζ).toArray
omit [Field K] [DecidableEq K] [Inhabited D] [DecidableEq D] in
/-- Nested claims whose every matrix is opened at `ζ` and the successor of `ζ` on the domain of
omit [Field K] [DecidableEq K] [Inhabited D] [DecidableEq D] in
half its committed height have the opening points of their shape. -/
theorem claimPoints_eq_shapePointsZk (claims : Array (CommitmentOpening EF D)) (ζ : EF)
    (h : ∀ c ∈ claims, ∀ m ∈ c.matrices, m.points.toList.map (·.point) =
      (List.range m.points.size).map fun p =>
        if p = 0 then ζ else nextPoint (F := F) (m.logDegree - 1) ζ) :
    claimPoints claims = shapePointsZk (F := F) (claimShape claims) ζ := by
  unfold claimPoints shapePointsZk claimShape
  congr 1
  rw [List.flatMap_map]
  refine List.flatMap_congr fun c hc => ?_
  rw [List.flatMap_map]
  refine List.flatMap_congr fun m hm => ?_
  exact h c (Array.mem_toList_iff.mp hc) m (Array.mem_toList_iff.mp hm)

omit [Field K] [DecidableEq K] [Inhabited D] [DecidableEq D] in
private theorem points_matrixOpeningZk (k : ℕ) (ζ : EF) {pts : List EF} {rows : Array (Array EF)}
    {w : ℕ} (hrows : rowsOk rows pts.length w = true)
    (hpts : pts = [ζ, nextPoint (F := F) k ζ] ∨ pts = [ζ]) :
    (matrixOpening (k + 1) pts rows).points.toList.map (·.point) =
      (List.range (matrixOpening (k + 1) pts rows).points.size).map fun p =>
        if p = 0 then ζ else
          nextPoint (F := F) ((matrixOpening (k + 1) pts rows).logDegree - 1) ζ := by
  have hsize : rows.size = pts.length := by
    simp only [rowsOk, Bool.and_eq_true, beq_iff_eq] at hrows
    exact hrows.1
  have hpts' : (matrixOpening (k + 1) pts rows).points.toList.map (·.point) = pts := by
    simp only [matrixOpening, List.map_map]
    exact (List.map_congr_left fun _ _ => rfl).trans (List.map_fst_zip (by simp [hsize]))
  have hlen : (matrixOpening (k + 1) pts rows).points.size = pts.length := by
    simp [matrixOpening, hsize]
  rw [hpts', hlen]
  show pts = (List.range pts.length).map fun p =>
    if p = 0 then ζ else nextPoint (F := F) (k + 1 - 1) ζ
  rw [Nat.add_sub_cancel]
  rcases hpts with rfl | rfl <;> rfl

omit [Field K] [DecidableEq K] [Inhabited D] [DecidableEq D] in
/-- **The opening points of a hiding proof that passes `shapeOkZk` are those of its shape.** -/
theorem claimPoints_openingClaimsZk {InputProof CommitProof : Type} (prm : HidingParams)
    (sys : System F D) (proof : Proof F EF D InputProof CommitProof)
    (h : shapeOkZk prm sys proof = true) (ζ : EF) :
    claimPoints (openingClaimsZk sys proof ζ) =
      shapePointsZk (F := F) (hidingShape sys (ExtensionOps.degree (F := F) (EF := EF)) prm
        proof.active proof.logDegrees) ζ := by
  rw [← claimShape_openingClaimsZk prm sys proof h ζ]
  refine claimPoints_eq_shapePointsZk _ ζ fun c hc m hm => ?_
  have hf := shapeZkFacts_of_shapeOkZk h
  simp only [openingClaimsZk, Array.mem_append, List.mem_toArray, List.mem_cons,
    List.not_mem_nil, or_false] at hc
  rcases hc with (rfl | rfl | rfl) | hc
  · simp only [List.mem_toArray, List.mem_map] at hm
    obtain ⟨p, hp', rfl⟩ := hm
    exact points_matrixOpeningZk _ ζ (active_of_shapeOkZk h hp').2.2.2.2.1 (.inl rfl)
  · simp only [Array.mem_append, List.mem_toArray, List.mem_map] at hm
    rcases hm with ⟨p, hp', rfl⟩ | hm
    · exact points_matrixOpeningZk _ ζ (active_of_shapeOkZk h hp').2.2.2.2.2.1 (.inl rfl)
    · split at hm
      · next hu =>
        simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hm
        subst hm
        exact points_matrixOpeningZk _ ζ (hf.mask hu) (.inr rfl)
      · exact absurd hm (Array.not_mem_empty m)
  · simp only [Array.mem_append, List.mem_toArray, List.mem_map, List.mem_cons,
      List.not_mem_nil, or_false] at hm
    rcases hm with ⟨p, hp', rfl⟩ | rfl
    · exact points_matrixOpeningZk _ ζ (active_of_shapeOkZk h hp').2.2.2.2.2.2.1 (.inr rfl)
    · exact points_matrixOpeningZk _ ζ hf.randomizer (.inr rfl)
  · split at hc
    · simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hc
      subst hc
      simp only [List.mem_toArray, List.mem_filterMap, List.mem_range] at hm
      obtain ⟨ci, hci, hm⟩ := hm
      by_cases hn : (sys.preprocessedIndices.getD ci none).isNone = true
      · rw [ite_eq_left hn] at hm
        cases hm
      · rw [ite_eq_right hn] at hm
        rw [Bool.not_eq_true] at hn
        cases hidx : (activeIndices proof.active).idxOf? ci with
        | some pos =>
          rw [hidx, Option.some.injEq] at hm
          subst hm
          exact points_matrixOpeningZk _ ζ
            ((active_of_shapeOkZk h (mem_zipIdx_of_idxOf?_zk hidx)).2.2.2.2.2.2.2 hn) (.inl rfl)
        | none =>
          rw [hidx, Option.some.injEq] at hm
          subst hm
          exact points_matrixOpeningZk _ ζ
            (rowsOk_fixed_of_shapeOkZk h hci (List.idxOf?_eq_none_iff.mp hidx) hn) (.inr rfl)
    · exact absurd hc (Array.not_mem_empty c)

end PointsZk

/-! ## One shard of a hiding batch -/

section ShardZk

variable (M : StarkModel F EF K) (sys : System F D) (prm : HidingParams)

/-- The shape of the opening claims of a hiding shard. -/
def ShardView.shapeZk (v : ShardView F EF D K) : ClaimShape :=
  hidingShape sys M.extData.d prm v.hdr.active v.hdr.logDegrees

/-- **The shape of a hiding shard is supported**: its first domain exists in the field, no
committed column is shorter than the final height, its header has one activation bit per
circuit, its first domain is no larger than twice the largest trace the system supports, times the
blowup, and it is within the runtime tensor cap of the executable verifier (`tensorCapOk`). -/
structure SupportedZk (v : ShardView F EF D K) : Prop where
  /-- The first domain exists in the field. -/
  two : logMaxHeight sys.fri.logBlowup (v.shapeZk M sys prm) ≤ TwoAdicOps.twoAdicity (F := F)
  /-- No committed column is shorter than the final height. -/
  final : ∀ m ∈ (v.shapeZk M sys prm).flatten,
    sys.fri.logFinalHeight ≤ m.logDegree + sys.fri.logBlowup
  /-- The header has one activation bit per circuit. -/
  active : v.hdr.active.size = sys.circuits.size
  /-- The first domain is no larger than twice the largest supported trace, times the blowup. -/
  height : logMaxHeight sys.fri.logBlowup (v.shapeZk M sys prm) ≤
    sys.maxLogDegree + 1 + sys.fri.logBlowup
  /-- The runtime tensor cap enforced by `tensorCapOk`. -/
  cap : tensorNumChallenges (maxWidth (v.shapeZk M sys prm)) +
      tensorNumChallenges (maxOpeningsPerHeight sys.fri.logBlowup (v.shapeZk M sys prm)) ≤
    defaultTensorChallengeCap

variable {M sys prm}

/-- The multi-arity opening parameters of a supported hiding shard. -/
noncomputable def SupportedZk.paramsMulti {v : ShardView F EF D K} (hs : SupportedZk M sys prm v)
    (hcap : 0 < sys.fri.maxLogArity) : Compiled.MultiParams K :=
  modelParamsMulti M.toFieldModel sys.fri (v.shapeZk M sys prm)
    (scheduleOfShape sys.fri (v.shapeZk M sys prm)) (M.wellFormed sys.fri _ hs.two)
    (scheduleOfShape_pos hcap) (scheduleOfShape_sum_le hcap)

variable (M sys prm)

/-- The tensor coordinates of the claims of a supported hiding shard. -/
def starkTensorCoordMultiZk {v : ShardView F EF D K} (hs : SupportedZk M sys prm v)
    (hcap : 0 < sys.fri.maxLogArity) :
    ∀ j, Fin ((hs.paramsMulti hcap).numClaims j) →
      Fin (maxOpeningsPerHeight sys.fri.logBlowup (v.shapeZk M sys prm)) ×
        Fin (maxWidth (v.shapeZk M sys prm)) :=
  tensorCoordMulti sys.fri (v.shapeZk M sys prm) (scheduleOfShape sys.fri (v.shapeZk M sys prm))

/-- Some active circuit of the hiding shard fails some constraint for every tuple of its Johnson
ball. -/
def ShardView.CFailJZk (θ : ℝ) (v : ShardView F EF D K) (com : Compiled.Committed K D) : Prop :=
  ConstraintFailJZk M sys prm θ com v.hdr.active v.hdr.logDegrees v.hdr.stage1Commit v.stage2
    v.quot v.β v.γ (M.ext.toModel v.acc0) (v.accs.map M.ext.toModel)

/-- Some active circuit of the hiding shard has a non-zero folded constraint for every tuple of
its Johnson ball. -/
def ShardView.AFailJZk (θ : ℝ) (v : ShardView F EF D K) (com : Compiled.Committed K D) : Prop :=
  AlphaFailJZk M sys prm θ com v.hdr.active v.hdr.logDegrees v.hdr.stage1Commit v.stage2 v.quot
    v.β v.γ (M.ext.toModel v.acc0) (v.accs.map M.ext.toModel) v.α

/-- Some active circuit of the hiding shard fails the check at `ζ` for every tuple of its Johnson
ball. -/
def ShardView.ZFailJZk (θ : ℝ) (v : ShardView F EF D K) (com : Compiled.Committed K D) : Prop :=
  ZetaFailJZk M sys prm θ com v.hdr.active v.hdr.logDegrees v.hdr.stage1Commit v.stage2 v.quot
    v.β v.γ (M.ext.toModel v.acc0) (v.accs.map M.ext.toModel) v.α v.ζ

/-- The out-of-domain point of the hiding shard is off its cosets. -/
def ShardView.OffZk (v : ShardView F EF D K) : Prop :=
  OffCosetsZk M sys prm v.hdr.active v.hdr.logDegrees v.ζ

/-- **The executable checks of the hiding verifier pass**, for some opened values with the
flattening `values`: there is a proof with the header, the commitments and the lookup sums of the
shard that passes `shapeOkZk`, whose opened values flatten to `values` under the hiding claims,
and on which `constraintsOkZk` and `zetaOkZk` pass for representations of the challenges. -/
def ShardView.CheckZk (v : ShardView F EF D K) (values : Array EF) : Prop :=
  ∃ proof : Proof F EF D Unit Unit,
    proof.active = v.hdr.active ∧ proof.stage1Commit = v.hdr.stage1Commit ∧
    proof.stage2Commit = v.stage2 ∧ proof.quotientCommit = v.quot ∧
    proof.intermediateAccumulators = v.accs ∧ proof.logDegrees = v.hdr.logDegrees ∧
    shapeOkZk prm sys proof = true ∧
    claimValues (openingClaimsZk sys proof (rep M v.ζ)) = values ∧
    constraintsOkZk sys proof (rep M v.β) (rep M v.γ) v.acc0 (rep M v.α) (rep M v.ζ) = true ∧
    zetaOkZk sys proof (rep M v.ζ) = true

end ShardZk

/-! ## The state function -/

section StateZk

variable {fslots slots width : ℕ} (msgs : List (IMsg F EF D K))
  (chals : List (UTensorAns K fslots slots width))

variable {M : StarkModel F EF K} {sys : System F D} {prm : HidingParams}

/-- Round `k` of the multi-arity opening protocol of a hiding shard, read off a chain. -/
noncomputable def pcsMsgMultiZk {v : ShardView F EF D K} (hs : SupportedZk M sys prm v)
    (hcap : 0 < sys.fri.maxLogArity) : ℕ → PcsRbr.Msg K (hs.paramsMulti hcap).numClaims
  | 0 => (hs.paramsMulti hcap).read 0
      (viewMulti M.toFieldModel sys.fri (v.shapeZk M sys prm)
        (scheduleOfShape sys.fri (v.shapeZk M sys prm))
        (firstMessage (v.commitments sys)
          (shapePointsZk (F := F) (v.shapeZk M sys prm) (rep M v.ζ)) (valuesOf msgs)))
      (M.baseRows (comOf sys v msgs))
  | k + 1 => (hs.paramsMulti hcap).read (k + 1)
      (viewMulti M.toFieldModel sys.fri (v.shapeZk M sys prm)
        (scheduleOfShape sys.fri (v.shapeZk M sys prm)) (rawAt msgs (4 + (k + 1))))
      (comAt msgs (4 + (k + 1)))

/-- The first `j` rounds of the multi-arity opening protocol of a hiding shard. -/
noncomputable def pcsTTensorMultiZk {v : ShardView F EF D K} (hs : SupportedZk M sys prm v)
    (hcap : 0 < sys.fri.maxLogArity) :
    (j : ℕ) → Transcript (PcsRbr.Msg K (hs.paramsMulti hcap).numClaims)
      (GrindChal (powBitsMulti sys.fri (scheduleOfShape sys.fri (v.shapeZk M sys prm)))
        (ChalTensorMulti (hs.paramsMulti hcap).ldt (maxWidth (v.shapeZk M sys prm))
          (maxOpeningsPerHeight sys.fri.logBlowup (v.shapeZk M sys prm))
          (hs.paramsMulti hcap).queries)) j
  | 0 => .nil
  | j + 1 => (pcsTTensorMultiZk hs hcap j).snoc (pcsMsgMultiZk msgs hs hcap j)
      (pcsChalTensorMulti (hs.paramsMulti hcap) (maxWidth (v.shapeZk M sys prm))
        (maxOpeningsPerHeight sys.fri.logBlowup (v.shapeZk M sys prm))
        (powBitsMulti sys.fri (scheduleOfShape sys.fri (v.shapeZk M sys prm))) j
        (tAnsAt chals (4 + j)))

/-- The opening protocol of a hiding shard is in its doomed state at agreement `θ`. -/
def PcsDoomedTensorMultiJZk (θ : ℝ) {v : ShardView F EF D K} (hs : SupportedZk M sys prm v)
    (hcap : 0 < sys.fri.maxLogArity) : Prop :=
  grindDoomed (powBitsMulti sys.fri (scheduleOfShape sys.fri (v.shapeZk M sys prm)))
    (PcsRbr.doomedTensorMulti (hs.paramsMulti hcap).ldt (hs.paramsMulti hcap).shift
      (starkTensorCoordMultiZk M sys prm hs hcap) θ (hs.paramsMulti hcap).queries)
    (min (msgs.length - 4) ((hs.paramsMulti hcap).rounds + 2))
    (pcsTTensorMultiZk msgs chals hs hcap (min (msgs.length - 4) ((hs.paramsMulti hcap).rounds + 2)))

/-- The part of the hiding state function about one shard. -/
def shardDoomedTensorMultiJZk (θ : ℝ) {v : ShardView F EF D K} (hs : SupportedZk M sys prm v)
    (hcap : 0 < sys.fri.maxLogArity) : Prop :=
  v.CFailJZk M sys prm θ (M.baseRows (comOf sys v msgs)) →
    (msgs.length = 3 → v.AFailJZk M sys prm θ (M.baseRows (comOf sys v msgs))) ∧
    (4 ≤ msgs.length → (v.ZFailJZk M sys prm θ (M.baseRows (comOf sys v msgs)) ∧
        v.OffZk M sys prm) ∧
      (5 ≤ msgs.length → v.CheckZk M sys prm (valuesOf msgs) →
        PcsDoomedTensorMultiJZk msgs chals θ hs hcap))

variable (M sys prm)

/-- **The Johnson-regime multi-arity state function of the hiding STARK**, on messages and
challenges. -/
def sdoomedTensorMultiJLZk (hcap : 0 < sys.fri.maxLogArity) (V : Variant F EF D) (θ : ℝ)
    (B : Bounds) (msgs : List (IMsg F EF D K)) (chals : List (UTensorAns K fslots slots width)) :
    Prop :=
  ∀ pre, V.dec0 (rawAt msgs 0) = some pre → PreOk sys B pre →
    (3 ≤ msgs.length → ∀ hdr, pre.headers[V.shard (rawAt msgs 2)]? = some hdr →
      ∀ hs : SupportedZk M sys prm (tViewOf M msgs chals hdr),
        shardDoomedTensorMultiJZk msgs chals θ hs hcap)

/-- The round errors of the hiding state function: no lookup claim (`0, 0`), the Johnson factor
`L` on the constraint and out-of-domain challenges with the hiding bounds, and the error of the
opening protocol. -/
noncomputable def roundErrJZk [Fintype K] (L : ℕ) (εpcs : ℝ) (i : ℕ) : ℝ :=
  if i < 2 then 0
  else if i = 2 then L * ((constraintBound sys M.extData.d - 1 : ℕ) / Fintype.card K)
  else if i = 3 then L * (zetaBoundZk sys / Fintype.card K) + cosetBoundZk sys / Fintype.card K
  else εpcs

variable {M sys prm} {hcap : 0 < sys.fri.maxLogArity} {V : Variant F EF D} {θ : ℝ} {B : Bounds}
  {msgs : List (IMsg F EF D K)} {chals : List (UTensorAns K fslots slots width)}

omit [DecidableEq K] [Inhabited D] [DecidableEq D] in
/-- `SupportedZk` only depends on the header of the view. -/
theorem supportedZk_congr {v v' : ShardView F EF D K} (h : v.hdr = v'.hdr)
    (hs : SupportedZk M sys prm v) : SupportedZk M sys prm v' := by
  have hsh : v'.shapeZk M sys prm = v.shapeZk M sys prm := by unfold ShardView.shapeZk; rw [h]
  obtain ⟨htwo, hfinal, hact, hheight, hcap'⟩ := hs
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hsh]; exact htwo
  · rw [hsh]; exact hfinal
  · rw [← h]; exact hact
  · rw [hsh]; exact hheight
  · rw [hsh]; exact hcap'

private theorem pcsMsgMultiZk_append {v : ShardView F EF D K} (hs : SupportedZk M sys prm v)
    (m : IMsg F EF D K) {k : ℕ} (hk : 4 + k < msgs.length) :
    pcsMsgMultiZk (msgs ++ [m]) hs hcap k = pcsMsgMultiZk msgs hs hcap k := by
  rcases k with _ | k
  · simp only [pcsMsgMultiZk, valuesOf_appendT (show 5 ≤ msgs.length by omega) m,
      comOf_appendT sys v (show 4 ≤ msgs.length by omega) m]
  · simp only [pcsMsgMultiZk, rawAt_append_of_ltT (msgs := msgs) m hk,
      comAt_append_of_ltT (msgs := msgs) m hk]

private theorem pcsTTensorMultiZk_append {v : ShardView F EF D K} (hs : SupportedZk M sys prm v)
    (m : IMsg F EF D K) (c : UTensorAns K fslots slots width) :
    ∀ j, 4 + j ≤ msgs.length → 4 + j ≤ chals.length →
      pcsTTensorMultiZk (msgs ++ [m]) (chals ++ [c]) hs hcap j =
        pcsTTensorMultiZk msgs chals hs hcap j
  | 0, _, _ => rfl
  | j + 1, hm, hc => by
    simp only [pcsTTensorMultiZk, pcsTTensorMultiZk_append hs m c j (by omega) (by omega),
      pcsMsgMultiZk_append hs m (show 4 + j < msgs.length by omega),
      tAnsAt_append_of_lt chals c (show 4 + j < chals.length by omega)]

private theorem pcsTTensorMultiZk_append_succ {v : ShardView F EF D K}
    (hs : SupportedZk M sys prm v) (m : IMsg F EF D K) (c : UTensorAns K fslots slots width)
    {j : ℕ} (hm : msgs.length = 4 + j) (hc : chals.length = 4 + j) :
    pcsTTensorMultiZk (msgs ++ [m]) (chals ++ [c]) hs hcap (j + 1) =
      (pcsTTensorMultiZk msgs chals hs hcap j).snoc (pcsMsgMultiZk (msgs ++ [m]) hs hcap j)
        (pcsChalTensorMulti (hs.paramsMulti hcap) (maxWidth (v.shapeZk M sys prm))
          (maxOpeningsPerHeight sys.fri.logBlowup (v.shapeZk M sys prm))
          (powBitsMulti sys.fri (scheduleOfShape sys.fri (v.shapeZk M sys prm))) j c) := by
  have hans : tAnsAt (chals ++ [c]) (4 + j) = c := by
    have h := tAnsAt_append_length chals c; rwa [hc] at h
  simp only [pcsTTensorMultiZk, pcsTTensorMultiZk_append (msgs := msgs) (chals := chals) hs m c j
    (by omega) (by omega), hans]

private theorem pcsDoomedTensorMultiJZk_iff {v : ShardView F EF D K}
    {hs : SupportedZk M sys prm v} {n : ℕ}
    (hn : min (msgs.length - 4) ((hs.paramsMulti hcap).rounds + 2) = n) :
    PcsDoomedTensorMultiJZk msgs chals θ hs hcap ↔
      grindDoomed (powBitsMulti sys.fri (scheduleOfShape sys.fri (v.shapeZk M sys prm)))
        (PcsRbr.doomedTensorMulti (hs.paramsMulti hcap).ldt (hs.paramsMulti hcap).shift
          (starkTensorCoordMultiZk M sys prm hs hcap) θ (hs.paramsMulti hcap).queries) n
        (pcsTTensorMultiZk msgs chals hs hcap n) := by
  subst hn; rfl

private theorem shardDoomedTensorMultiJZk_three {v : ShardView F EF D K}
    {hs : SupportedZk M sys prm v} (hm : msgs.length = 3) :
    shardDoomedTensorMultiJZk msgs chals θ hs hcap ↔
      (v.CFailJZk M sys prm θ (M.baseRows (comOf sys v msgs)) →
        v.AFailJZk M sys prm θ (M.baseRows (comOf sys v msgs))) := by
  unfold shardDoomedTensorMultiJZk
  exact ⟨fun h hcf => (h hcf).1 hm,
    fun h hcf => ⟨fun _ => h hcf, fun h4 => absurd h4 (by omega)⟩⟩

private theorem shardDoomedTensorMultiJZk_four {v : ShardView F EF D K}
    {hs : SupportedZk M sys prm v} (hm : msgs.length = 4) :
    shardDoomedTensorMultiJZk msgs chals θ hs hcap ↔
      (v.CFailJZk M sys prm θ (M.baseRows (comOf sys v msgs)) →
        v.ZFailJZk M sys prm θ (M.baseRows (comOf sys v msgs)) ∧ v.OffZk M sys prm) := by
  unfold shardDoomedTensorMultiJZk
  exact ⟨fun h hcf => ((h hcf).2 (by omega)).1,
    fun h hcf => ⟨fun h3 => absurd h3 (by omega),
      fun _ => ⟨h hcf, fun h5 => absurd h5 (by omega)⟩⟩⟩

private theorem shardDoomedTensorMultiJZk_of_five_le {v : ShardView F EF D K}
    {hs : SupportedZk M sys prm v} (hm : 5 ≤ msgs.length) :
    shardDoomedTensorMultiJZk msgs chals θ hs hcap ↔
      (v.CFailJZk M sys prm θ (M.baseRows (comOf sys v msgs)) →
        (v.ZFailJZk M sys prm θ (M.baseRows (comOf sys v msgs)) ∧ v.OffZk M sys prm) ∧
          (v.CheckZk M sys prm (valuesOf msgs) → PcsDoomedTensorMultiJZk msgs chals θ hs hcap)) := by
  unfold shardDoomedTensorMultiJZk
  exact ⟨fun h hcf => ⟨((h hcf).2 (by omega)).1, ((h hcf).2 (by omega)).2 hm⟩,
    fun h hcf => ⟨fun h3 => absurd h3 (by omega), fun _ => ⟨(h hcf).1, fun _ => (h hcf).2⟩⟩⟩

private theorem sdoomedTensorMultiJLZk_short (hm : msgs.length < 3) :
    sdoomedTensorMultiJLZk M sys prm hcap V θ B msgs chals :=
  fun _ _ _ h => absurd h (by omega)

private theorem fractionLE_of_shardZk [Fintype K] {ε : ℝ} (h0 : 0 ≤ ε) (hm : 1 ≤ msgs.length)
    (m : IMsg F EF D K)
    (h : ∀ pre, V.dec0 (rawAt msgs 0) = some pre → PreOk sys B pre →
      ∀ hdr, pre.headers[V.shard (rawAt (msgs ++ [m]) 2)]? = some hdr →
        FractionLE
          (fun c : UTensorAns K fslots slots width =>
            ¬ ∀ hs : SupportedZk M sys prm (tViewOf M (msgs ++ [m]) (chals ++ [c]) hdr),
              shardDoomedTensorMultiJZk (msgs ++ [m]) (chals ++ [c]) θ hs hcap) ε) :
    FractionLE
      (fun c : UTensorAns K fslots slots width =>
        ¬ sdoomedTensorMultiJLZk M sys prm hcap V θ B (msgs ++ [m]) (chals ++ [c])) ε := by
  have hraw : rawAt (msgs ++ [m]) 0 = rawAt msgs 0 := rawAt_append_of_ltT m (by omega)
  have hnone : FractionLE (fun _ : UTensorAns K fslots slots width => False) ε :=
    FractionLE.false.mono_right h0
  rcases hdec : V.dec0 (rawAt msgs 0) with _ | pre
  · refine hnone.mono_left fun c hc => hc fun pre' hdec' => ?_
    rw [hraw, hdec] at hdec'; cases hdec'
  by_cases hpre : PreOk sys B pre
  swap
  · refine hnone.mono_left fun c hc => hc fun pre' hdec' hpre' => ?_
    rw [hraw, hdec] at hdec'; cases hdec'
    exact absurd hpre' hpre
  rcases hh : pre.headers[V.shard (rawAt (msgs ++ [m]) 2)]? with _ | hdr
  · refine hnone.mono_left fun c hc => hc fun pre' hdec' _ _ hdr' hh' => ?_
    rw [hraw, hdec] at hdec'; cases hdec'
    rw [hh] at hh'; cases hh'
  · refine (h pre hdec hpre hdr hh).mono_left fun c hc hgood => hc fun pre' hdec' _ _ hdr' hh' => ?_
    rw [hraw, hdec] at hdec'; cases hdec'
    rw [hh] at hh'; cases hh'
    exact hgood

omit [Inhabited D] [DecidableEq D] in
/-- `CFailJZk` reads the commitments to the main, fixed and lookup traces only. -/
theorem cFailJZk_congr {v : ShardView F EF D K} {com com' : Compiled.Committed K D}
    (q : D) (h1 : com v.hdr.stage1Commit = com' v.hdr.stage1Commit)
    (h2 : com v.stage2 = com' v.stage2)
    (h3 : ∀ root, sys.preprocessedCommit = some root → com root = com' root) :
    v.CFailJZk M sys prm θ com ↔
      ({ v with quot := q } : ShardView F EF D K).CFailJZk M sys prm θ com' := by
  unfold ShardView.CFailJZk ConstraintFailJZk
  exact exists_congr fun p => and_congr_right fun _ => forall_congr' fun w =>
    imp_congr_left (inBallZk_quot_congr h1 h2 h3)

omit [Inhabited D] [DecidableEq D] in
/-- `AFailJZk` reads the commitments to the main, fixed and lookup traces only. -/
theorem aFailJZk_congr {v : ShardView F EF D K} {com com' : Compiled.Committed K D}
    (q : D) (ζ : K) (h1 : com v.hdr.stage1Commit = com' v.hdr.stage1Commit)
    (h2 : com v.stage2 = com' v.stage2)
    (h3 : ∀ root, sys.preprocessedCommit = some root → com root = com' root) :
    v.AFailJZk M sys prm θ com ↔
      ({ v with quot := q, ζ := ζ } : ShardView F EF D K).AFailJZk M sys prm θ com' := by
  unfold ShardView.AFailJZk AlphaFailJZk
  exact exists_congr fun p => and_congr_right fun _ => forall_congr' fun w =>
    imp_congr_left (inBallZk_quot_congr h1 h2 h3)

private theorem fractionLE_alpha_roundZk [Fintype K] (hfpos : 0 < fslots) {L : ℕ}
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2)
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1)
    {v : ShardView F EF D K} (hact : v.hdr.active.size ≤ sys.circuits.size)
    (hm : msgs.length = 3) :
    FractionLE
      (fun c : UTensorAns K fslots slots width =>
        ¬ ∀ hs : SupportedZk M sys prm { v with α := c.field },
          shardDoomedTensorMultiJZk msgs (chals ++ [c]) θ hs hcap)
      (L * ((constraintBound sys M.extData.d - 1 : ℕ) / Fintype.card K)) := by
  have hnone : FractionLE (fun _ : UTensorAns K fslots slots width => False)
      (L * ((constraintBound sys M.extData.d - 1 : ℕ) / Fintype.card K)) :=
    FractionLE.false.mono_right (by positivity)
  by_cases htwo : logMaxHeight sys.fri.logBlowup (v.shapeZk M sys prm) ≤
      TwoAdicOps.twoAdicity (F := F)
  swap
  · exact hnone.mono_left fun c hc => hc fun hs => absurd hs.two htwo
  by_cases hCF : v.CFailJZk M sys prm θ (M.baseRows (comOf sys v msgs))
  · refine (fractionLE_tensorField hfpos
      (fractionLE_alphaFailJZk hθ0 hθ1 hgap hL htwo hact hCF)).mono_left
      fun c hc hAF => hc fun hs => ?_
    exact (shardDoomedTensorMultiJZk_three hm).mpr fun _ => hAF
  · exact hnone.mono_left fun c hc => hc fun hs =>
      (shardDoomedTensorMultiJZk_three hm).mpr fun hcf => absurd hcf hCF

private theorem fractionLE_zeta_roundZk [Fintype K] (hfpos : 0 < fslots) {L : ℕ}
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2)
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1)
    {v : ShardView F EF D K} (hact : v.hdr.active.size ≤ sys.circuits.size)
    (hdeg : ∀ pos, v.hdr.logDegrees.getD pos 0 ≤ sys.maxLogDegree) (hm : msgs.length = 3)
    (m : IMsg F EF D K) (q : D)
    (hd : ∀ hs : SupportedZk M sys prm v, shardDoomedTensorMultiJZk msgs chals θ hs hcap) :
    FractionLE
      (fun c : UTensorAns K fslots slots width =>
        ¬ ∀ hs : SupportedZk M sys prm { v with quot := q, ζ := c.field },
          shardDoomedTensorMultiJZk (msgs ++ [m]) (chals ++ [c]) θ hs hcap)
      (L * (zetaBoundZk sys / Fintype.card K) + cosetBoundZk sys / Fintype.card K) := by
  have hnone : FractionLE (fun _ : UTensorAns K fslots slots width => False)
      (L * (zetaBoundZk sys / Fintype.card K) + cosetBoundZk sys / Fintype.card K) :=
    FractionLE.false.mono_right (by positivity)
  have hlen : (msgs ++ [m]).length = 4 := by rw [List.length_append, hm, List.length_singleton]
  have h1 := baseRows_comOf_appendT (msgs := msgs) M sys v (le_of_eq hm.symm) m (.inl rfl)
  have h2 := baseRows_comOf_appendT (msgs := msgs) M sys v (le_of_eq hm.symm) m
    (.inr (.inr rfl))
  have h3 : ∀ root, sys.preprocessedCommit = some root →
      M.baseRows (comOf sys v (msgs ++ [m])) root = M.baseRows (comOf sys v msgs) root :=
    fun root hroot => baseRows_comOf_appendT (msgs := msgs) M sys v (le_of_eq hm.symm) m
      (.inr (.inl hroot))
  by_cases hsup : SupportedZk M sys prm v
  swap
  · exact hnone.mono_left fun c hc => hc fun hs =>
      absurd (supportedZk_congr (v' := v) (v := { v with quot := q, ζ := c.field }) rfl hs) hsup
  by_cases hCF : v.CFailJZk M sys prm θ (M.baseRows (comOf sys v msgs))
  swap
  · refine hnone.mono_left fun c hc => hc fun hs => ?_
    refine (shardDoomedTensorMultiJZk_four hlen).mpr fun hcf => ?_
    exact absurd ((cFailJZk_congr (θ := θ) (v := v) q h1.symm h2.symm
      fun root hroot => (h3 root hroot).symm).mpr hcf) hCF
  have hAF0 := (shardDoomedTensorMultiJZk_three hm).mp (hd hsup) hCF
  have htwo := hsup.two
  refine ((fractionLE_tensorField hfpos
    ((fractionLE_zetaFailJZk (com := M.baseRows (comOf sys v (msgs ++ [m]))) (quot := q)
      (α := v.α) hθ0 hθ1 hgap hL htwo hact hdeg
      ((aFailJZk_congr (v := v) q v.ζ h1.symm h2.symm
        fun root hroot => (h3 root hroot).symm).mp hAF0)).or
    (fractionLE_offCosetsZk hsup.active hsup.height hsup.two))).mono_left
    fun c hc => ?_).mono_right (le_of_eq rfl)
  by_contra hno
  rw [not_or, not_not, not_not] at hno
  exact hc fun hs => (shardDoomedTensorMultiJZk_four hlen).mpr fun _ => hno

private theorem fractionLE_pcs_roundZk [Fintype K] {εpcs : ℝ} (hεpcs : 0 ≤ εpcs)
    (hfslots : defaultTensorChallengeCap ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (hcommit : sys.fri.commitPowBits ≤ width)
    (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : TwoAdicOps.twoAdicity (F := F) ≤ width) {v : ShardView F EF D K}
    (hs : SupportedZk M sys prm v)
    (hpcs : RbrSound ((hs.paramsMulti hcap).rounds + 2)
      (grindDoomed (powBitsMulti sys.fri (scheduleOfShape sys.fri (v.shapeZk M sys prm)))
        (PcsRbr.doomedTensorMulti (hs.paramsMulti hcap).ldt (hs.paramsMulti hcap).shift
          (starkTensorCoordMultiZk M sys prm hs hcap) θ (hs.paramsMulti hcap).queries))
      fun _ => εpcs)
    (hm : 4 ≤ msgs.length) (hc : chals.length = msgs.length) (m : IMsg F EF D K)
    (hd : shardDoomedTensorMultiJZk msgs chals θ hs hcap) :
    FractionLE
      (fun c : UTensorAns K fslots slots width =>
        ¬ shardDoomedTensorMultiJZk (msgs ++ [m]) (chals ++ [c]) θ hs hcap) εpcs := by
  have hnone : FractionLE (fun _ : UTensorAns K fslots slots width => False) εpcs :=
    FractionLE.false.mono_right hεpcs
  have hcom : comOf sys v (msgs ++ [m]) = comOf sys v msgs := comOf_appendT sys v hm m
  by_cases hCF : v.CFailJZk M sys prm θ (M.baseRows (comOf sys v msgs))
  swap
  · refine hnone.mono_left fun c hc' => hc' fun hcf => ?_
    rw [hcom] at hcf; exact absurd hcf hCF
  obtain ⟨hZF, hP⟩ := (hd hCF).2 hm
  have hZF' : v.ZFailJZk M sys prm θ (M.baseRows (comOf sys v (msgs ++ [m]))) ∧
      v.OffZk M sys prm := by
    rw [hcom]; exact hZF
  by_cases hCk : v.CheckZk M sys prm (valuesOf (msgs ++ [m]))
  swap
  · exact hnone.mono_left fun c hc' => hc' ((shardDoomedTensorMultiJZk_of_five_le (by
      rw [List.length_append, List.length_singleton]; omega)).mpr
      fun _ => ⟨hZF', fun hck => absurd hck hCk⟩)
  rcases Nat.lt_or_ge (msgs.length - 4) ((hs.paramsMulti hcap).rounds + 2) with hj | hj
  · obtain ⟨j, hj'⟩ : ∃ j, msgs.length = 4 + j := ⟨msgs.length - 4, by omega⟩
    have hdoom : grindDoomed (powBitsMulti sys.fri (scheduleOfShape sys.fri (v.shapeZk M sys prm)))
        (PcsRbr.doomedTensorMulti (hs.paramsMulti hcap).ldt (hs.paramsMulti hcap).shift
          (starkTensorCoordMultiZk M sys prm hs hcap) θ (hs.paramsMulti hcap).queries) j
        (pcsTTensorMultiZk msgs chals hs hcap j) := by
      rcases Nat.eq_zero_or_pos j with rfl | hpos
      · exact grindDoomed_nil (doomedTensorMulti_zero _ _ _ _ _ _)
      · have h5 : 5 ≤ msgs.length := by omega
        rw [valuesOf_appendT h5 m] at hCk
        exact (pcsDoomedTensorMultiJZk_iff (by omega)).mp (hP h5 hCk)
    have hbits : powBitsMulti sys.fri (scheduleOfShape sys.fri (v.shapeZk M sys prm)) j ≤
        width := by
      unfold powBitsMulti; split_ifs <;> omega
    have hfslots_v : tensorNumChallenges (maxWidth (v.shapeZk M sys prm)) +
        tensorNumChallenges (maxOpeningsPerHeight sys.fri.logBlowup (v.shapeZk M sys prm)) ≤
          fslots :=
      hs.cap.trans hfslots
    have hfpos : 0 < fslots := lt_of_lt_of_le (by decide) hfslots
    have hbound := fractionLE_pcsChalTensorMulti (fslots := fslots) (slots := slots)
      (width := width) (hs.paramsMulti hcap) (maxWidth (v.shapeZk M sys prm))
      (maxOpeningsPerHeight sys.fri.logBlowup (v.shapeZk M sys prm))
      (powBitsMulti sys.fri (scheduleOfShape sys.fri (v.shapeZk M sys prm))) j hfslots_v hfpos
      hslots hbits (hs.two.trans hwidth)
      (hpcs j (by omega) (pcsTTensorMultiZk msgs chals hs hcap j)
        (pcsMsgMultiZk (msgs ++ [m]) hs hcap j) hdoom)
    refine hbound.mono_left fun c hc' hgd => hc' ?_
    refine (shardDoomedTensorMultiJZk_of_five_le (by
      rw [List.length_append, List.length_singleton]; omega)).mpr fun _ => ⟨hZF', fun _ => ?_⟩
    refine (pcsDoomedTensorMultiJZk_iff (n := j + 1) (by
      rw [List.length_append, List.length_singleton]; omega)).mpr ?_
    rw [pcsTTensorMultiZk_append_succ hs m c hj' (hc.trans hj')]
    exact hgd
  · have h5 : 5 ≤ msgs.length := by omega
    refine hnone.mono_left fun c hc' => hc' ?_
    refine (shardDoomedTensorMultiJZk_of_five_le (by
      rw [List.length_append, List.length_singleton]; omega)).mpr fun _ => ⟨hZF', fun hck => ?_⟩
    rw [valuesOf_appendT h5 m] at hck
    refine (pcsDoomedTensorMultiJZk_iff (n := (hs.paramsMulti hcap).rounds + 2) (by
      rw [List.length_append, List.length_singleton]; omega)).mpr ?_
    rw [pcsTTensorMultiZk_append hs m c ((hs.paramsMulti hcap).rounds + 2) (by omega)
      (by omega)]
    exact (pcsDoomedTensorMultiJZk_iff (by omega)).mp (hP h5 hck)

/-- **One round of the Johnson-regime multi-arity state function of the hiding STARK.** -/
theorem fractionLE_sdoomedTensorMultiJLZk [Fintype K] {L : ℕ} {εpcs : ℝ} (hεpcs : 0 ≤ εpcs)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2)
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1)
    (hfslots : defaultTensorChallengeCap ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (hcommit : sys.fri.commitPowBits ≤ width)
    (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : TwoAdicOps.twoAdicity (F := F) ≤ width)
    (hpcs : ∀ (v : ShardView F EF D K) (hs : SupportedZk M sys prm v),
      RbrSound ((hs.paramsMulti hcap).rounds + 2)
        (grindDoomed (powBitsMulti sys.fri (scheduleOfShape sys.fri (v.shapeZk M sys prm)))
          (PcsRbr.doomedTensorMulti (hs.paramsMulti hcap).ldt (hs.paramsMulti hcap).shift
            (starkTensorCoordMultiZk M sys prm hs hcap) θ (hs.paramsMulti hcap).queries))
        fun _ => εpcs)
    (hlen : chals.length = msgs.length) (m : IMsg F EF D K)
    (hd : sdoomedTensorMultiJLZk M sys prm hcap V θ B msgs chals) :
    FractionLE
      (fun c : UTensorAns K fslots slots width =>
        ¬ sdoomedTensorMultiJLZk M sys prm hcap V θ B (msgs ++ [m]) (chals ++ [c]))
      (roundErrJZk M sys L εpcs msgs.length) := by
  have hfpos : 0 < fslots := lt_of_lt_of_le (by decide) hfslots
  unfold roundErrJZk
  split_ifs with h01 h2 h3
  · refine (FractionLE.false.mono_right le_rfl).mono_left fun c hc => hc ?_
    exact sdoomedTensorMultiJLZk_short (by rw [List.length_append, List.length_singleton]; omega)
  · refine fractionLE_of_shardZk (by positivity) (by omega) m
      fun pre hdec hpre hdr hh => ?_
    have hok := hpre.header hdr (Array.mem_of_getElem? hh)
    refine (fractionLE_alpha_roundZk (prm := prm) (hcap := hcap) (θ := θ) (msgs := msgs ++ [m])
      (chals := chals) hfpos hθ0 hθ1 hgap hL (v := tViewOf M (msgs ++ [m]) chals hdr)
      hok.active.le (by rw [List.length_append, h2, List.length_singleton])).mono_left
      fun c hc hgood => hc ?_
    rw [tViewOf_append_two hdr (hlen.trans h2) c]
    exact hgood
  · refine fractionLE_of_shardZk (by positivity) (by omega) m
      fun pre hdec hpre hdr hh => ?_
    rw [rawAt_append_of_ltT m (by omega)] at hh
    have hok := hpre.header hdr (Array.mem_of_getElem? hh)
    refine (fractionLE_zeta_roundZk hfpos hθ0 hθ1 hgap hL (v := tViewOf M msgs chals hdr)
      hok.active.le hok.logDegree_le h3 m ((digestsIn m.1).getD 0 default)
      ((hd pre hdec hpre) (by omega) hdr hh)).mono_left fun c hc hgood => hc ?_
    rw [tViewOf_append_three hdr h3 (hlen.trans h3) m c]
    exact hgood
  · have h4 : 4 ≤ msgs.length := by omega
    refine fractionLE_of_shardZk hεpcs (by omega) m fun pre hdec hpre hdr hh => ?_
    rw [rawAt_append_of_ltT m (by omega)] at hh
    have hv := fun c : UTensorAns K fslots slots width =>
      tViewOf_append (M := M) (chals := chals) hdr h4 (by omega) m c
    by_cases hsup : SupportedZk M sys prm (tViewOf M msgs chals hdr)
    · refine (fractionLE_pcs_roundZk hεpcs hfslots hslots hcommit hquery hwidth hsup
        (hpcs _ hsup) h4 hlen m ((hd pre hdec hpre) (by omega) hdr hh hsup)).mono_left
        fun c hc hgood => hc ?_
      rw [hv c]
      exact fun _ => hgood
    · refine (FractionLE.false.mono_right hεpcs).mono_left fun c hc => hc ?_
      rw [hv c]
      exact fun hs => absurd hs hsup

/-- The empty transcript is in the hiding state. -/
theorem sdoomedTensorMultiJLZk_nil :
    sdoomedTensorMultiJLZk (fslots := fslots) (slots := slots) (width := width)
      M sys prm hcap V θ B [] [] :=
  sdoomedTensorMultiJLZk_short (by simp)

private theorem claimsOf_ungrind_pcsTTensorMultiZk {v : ShardView F EF D K}
    (hs : SupportedZk M sys prm v) :
    ∀ j, claimsOf (ungrind (pcsTTensorMultiZk msgs chals hs hcap (j + 1))) =
      (pcsMsgMultiZk msgs hs hcap 0).claims
  | 0 => rfl
  | j + 1 => claimsOf_ungrind_pcsTTensorMultiZk hs j

omit [Field K] [DecidableEq K] [Inhabited D] [DecidableEq D] in
private theorem map_commitment_openingClaimsZk (v : ShardView F EF D K)
    (proof : Proof F EF D Unit Unit) (ζ : EF) (h1 : proof.stage1Commit = v.hdr.stage1Commit)
    (h2 : proof.stage2Commit = v.stage2) (h3 : proof.quotientCommit = v.quot) :
    (openingClaimsZk sys proof ζ).map (·.commitment) = v.commitments sys := by
  unfold openingClaimsZk ShardView.commitments
  rw [h1, h2, h3]
  cases sys.preprocessedCommit <;> simp

omit [FieldOps F] [TwoAdicOps F] [Inhabited D] [DecidableEq D] in
/-- A hiding shape with an active circuit has a matrix. -/
theorem hidingShape_flatten_ne_nil (sys : System F D) (d : ℕ) (prm : HidingParams)
    {active : Array Bool} (hne : activeIndices active ≠ []) (logDegrees : Array ℕ) :
    (hidingShape sys d prm active logDegrees).flatten ≠ [] := by
  obtain ⟨ci, hci⟩ := List.exists_mem_of_ne_nil _ hne
  obtain ⟨i, hi⟩ := List.getElem?_of_mem hci
  have hp : (ci, i) ∈ (activeIndices active).zipIdx := by
    rw [List.mem_zipIdx_iff_getElem?]; exact hi
  have hmem : (⟨logDegrees.getD i 0 + 1, (sys.circuits.getD ci default).mainWidth, 2⟩ :
      MatrixShape) ∈ (hidingShape sys d prm active logDegrees).flatten := by
    rw [hidingShape, List.flatten_append, List.flatten_cons]
    exact List.mem_append_left _ (List.mem_append_left _
      (List.mem_map.mpr ⟨(ci, i), hp, rfl⟩))
  exact List.ne_nil_of_mem hmem

private theorem not_claimsFailMulti_of_forall_eq_zeroZk {S : MultiLdtInstance K} {s : K} {θ : ℝ}
    (hθ : θ ≤ 1) {m : ℕ → ℕ} (hm : ∀ j, m j = 0) (claims : ∀ j, Fin (m j) → Claim K) :
    ¬ ClaimsFailMulti S s θ claims := by
  rintro ⟨j, -, hfail⟩
  refine hfail ⟨_, Finset.Subset.refl _, mul_le_of_le_one_left (Nat.cast_nonneg _) hθ, fun k => ?_⟩
  exact absurd (lt_of_lt_of_eq k.isLt (hm j)) (Nat.not_lt_zero _)

private theorem claimsFailMulti_pcsMsgMultiJZk (hfixed : sys.FixedOk)
    (hone : sys.circuits.size ≤ 1)
    (hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ) (hθ1 : θ ≤ 1) {v : ShardView F EF D K}
    (hs : SupportedZk M sys prm v) (hcheck : v.CheckZk M sys prm (valuesOf msgs))
    (hZF : v.ZFailJZk M sys prm θ (M.baseRows (comOf sys v msgs))) (hoff : v.OffZk M sys prm) :
    ClaimsFailMulti (hs.paramsMulti hcap).ldt (hs.paramsMulti hcap).shift θ
      (pcsMsgMultiZk msgs hs hcap 0).claims := by
  obtain ⟨proof, hact, hst1, hst2, hq, haccs, hlog, hshape, hvals, hcons, hzeta⟩ := hcheck
  have hrep : ∀ x : K, M.ext.toModel (rep M x) = x := fun x => Function.surjInv_eq M.surj x
  have hf := shapeZkFacts_of_shapeOkZk hshape
  have heq : hidingShape sys M.extData.d prm proof.active proof.logDegrees =
      v.shapeZk M sys prm := by
    unfold ShardView.shapeZk; rw [hact, hlog]
  have hfl_ne : (v.shapeZk M sys prm).flatten ≠ [] := by
    rw [← heq]
    exact hidingShape_flatten_ne_nil sys M.extData.d prm hf.act_ne proof.logDegrees
  have hvalid : scheduleValid sys.fri (v.shapeZk M sys prm)
      (scheduleOfShape sys.fri (v.shapeZk M sys prm)) = true :=
    scheduleValid_scheduleOfShape hcap hfl_ne hs.final
  -- One active circuit: the hiding check at `ζ` is the ordinary one for the hiding view.
  have hlen1 : (activeIndices proof.active).length ≤ 1 :=
    ((List.length_filter_le _ _).trans (by rw [List.length_range, hf.active_size])).trans hone
  have hcons' := hcons
  rw [constraintsOkZk_of_not_usesAccMask _ _ _ _ _ _ _
    (not_usesAccMask_of_length_le_one hlen1)] at hcons'
  have hzeta' : zetaOk proof (rep M v.ζ) = true := by
    simp only [zetaOkZk, Bool.and_eq_true] at hzeta
    exact hzeta.1
  have hbin : ClaimsFail
      (modelParams M.toFieldModel sys.fri (v.shapeZk M sys prm) (M.wellFormed sys.fri _ hs.two)).ldt
      (modelParams M.toFieldModel sys.fri (v.shapeZk M sys prm)
        (M.wellFormed sys.fri _ hs.two)).shift θ
      ((modelParams M.toFieldModel sys.fri (v.shapeZk M sys prm)
        (M.wellFormed sys.fri _ hs.two)).claims (view M.toFieldModel sys.fri (v.shapeZk M sys prm)
        (firstMessage (v.commitments sys)
          (shapePointsZk (F := F) (v.shapeZk M sys prm) (rep M v.ζ)) (valuesOf msgs)))
        (M.baseRows (comOf sys v msgs))) := by
    have key : ∀ (shape : ClaimShape)
        (htwo : logMaxHeight sys.fri.logBlowup shape ≤ TwoAdicOps.twoAdicity (F := F)),
        shape = v.shapeZk M sys prm →
        ClaimsFail (modelParams M.toFieldModel sys.fri shape (M.wellFormed sys.fri _ htwo)).ldt
          (modelParams M.toFieldModel sys.fri shape (M.wellFormed sys.fri _ htwo)).shift θ
          ((modelParams M.toFieldModel sys.fri shape (M.wellFormed sys.fri _ htwo)).claims
            (view M.toFieldModel sys.fri shape
              (firstMessage (v.commitments sys) (shapePointsZk (F := F) shape (rep M v.ζ))
                (valuesOf msgs)))
            (M.baseRows (comOf sys v msgs))) →
        ClaimsFail
          (modelParams M.toFieldModel sys.fri (v.shapeZk M sys prm)
            (M.wellFormed sys.fri _ hs.two)).ldt
          (modelParams M.toFieldModel sys.fri (v.shapeZk M sys prm)
            (M.wellFormed sys.fri _ hs.two)).shift θ
          ((modelParams M.toFieldModel sys.fri (v.shapeZk M sys prm)
            (M.wellFormed sys.fri _ hs.two)).claims
            (view M.toFieldModel sys.fri (v.shapeZk M sys prm)
              (firstMessage (v.commitments sys)
                (shapePointsZk (F := F) (v.shapeZk M sys prm) (rep M v.ζ)) (valuesOf msgs)))
            (M.baseRows (comOf sys v msgs))) := by
      intro shape htwo h; subst h; exact id
    have hZF' : ZetaFailJZk M sys prm θ (M.baseRows (comOf sys v msgs)) proof.active
        proof.logDegrees proof.stage1Commit proof.stage2Commit proof.quotientCommit
        (M.ext.toModel (rep M v.β)) (M.ext.toModel (rep M v.γ)) (M.ext.toModel v.acc0)
        (proof.intermediateAccumulators.map M.ext.toModel) (M.ext.toModel (rep M v.α))
        (M.ext.toModel (rep M v.ζ)) := by
      rw [hact, hlog, hst1, hst2, hq, haccs]; simp only [hrep]; exact hZF
    have hoff' : OffCosetsZk M sys prm proof.active proof.logDegrees
        (M.ext.toModel (rep M v.ζ)) := by
      rw [hact, hlog, hrep]; exact hoff
    have hcf := claimsFail_of_zetaFailJZk hfixed proof hshape (rep M v.β) (rep M v.γ) v.acc0
      (rep M v.α) (rep M v.ζ) hcons' hzeta' (by rw [heq]; exact hs.two)
      (by rw [heq]; exact hs.final) hθρ hθ1 hoff' hZF'
    rw [map_commitment_openingClaimsZk v proof _ hst1 hst2 hq,
      claimPoints_openingClaimsZk prm sys proof hshape, ← M.degree_eq, hvals] at hcf
    exact key _ (by rw [heq]; exact hs.two) heq hcf
  exact claimsFailMulti_of_claimsFail M.toFieldModel sys.fri (v.shapeZk M sys prm)
    (scheduleOfShape sys.fri (v.shapeZk M sys prm)) (M.wellFormed sys.fri _ hs.two) hvalid _ _
    (scheduleOfShape_pos hcap) (scheduleOfShape_sum_le hcap) hbin

/-- **An accepted hiding transcript that is doomed has a tuple of the Johnson ball of its active
circuit satisfying every constraint.** For a system with one circuit: in a doomed full transcript
of the hiding state function on which the executable checks of the hiding verifier pass
(`CheckZk`), the proof-of-work checks pass and the opening protocol accepts, no active circuit
fails some constraint for every tuple of its Johnson ball. -/
theorem good_of_sdoomedTensorMultiJLZk (hfixed : sys.FixedOk) (hone : sys.circuits.size ≤ 1)
    (hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ) (hθ1 : θ ≤ 1)
    (hd : sdoomedTensorMultiJLZk M sys prm hcap V θ B msgs chals)
    {pre : BatchPreamble F D} (hdec : V.dec0 (rawAt msgs 0) = some pre) (hpre : PreOk sys B pre)
    {hdr : ShardHeader F D} (hhdr : pre.headers[V.shard (rawAt msgs 2)]? = some hdr)
    (hs : SupportedZk M sys prm (tViewOf M msgs chals hdr))
    (hlen : msgs.length = 4 + ((hs.paramsMulti hcap).rounds + 2))
    (hcheck : (tViewOf M msgs chals hdr).CheckZk M sys prm (valuesOf msgs))
    (hpow : PowPasses (pcsTTensorMultiZk msgs chals hs hcap ((hs.paramsMulti hcap).rounds + 2)))
    (hacc : AcceptsTensorMulti (hs.paramsMulti hcap).ldt (hs.paramsMulti hcap).shift
      (starkTensorCoordMultiZk M sys prm hs hcap)
      (ungrind (pcsTTensorMultiZk msgs chals hs hcap ((hs.paramsMulti hcap).rounds + 2)))) :
    ¬ (tViewOf M msgs chals hdr).CFailJZk M sys prm θ
      (M.baseRows (comOf sys (tViewOf M msgs chals hdr) msgs)) := by
  intro hCF
  obtain ⟨hZF, hP⟩ := ((hd pre hdec hpre) (by omega) hdr hhdr hs hCF).2 (by omega)
  have hgd := (pcsDoomedTensorMultiJZk_iff (n := (hs.paramsMulti hcap).rounds + 2)
    (by omega)).mp (hP (by omega) hcheck)
  have hfail : ClaimsFailMulti (hs.paramsMulti hcap).ldt (hs.paramsMulti hcap).shift θ
      (claimsOf (ungrind (pcsTTensorMultiZk msgs chals hs hcap
        ((hs.paramsMulti hcap).rounds + 2)))) := by
    rw [claimsOf_ungrind_pcsTTensorMultiZk hs ((hs.paramsMulti hcap).rounds + 1)]
    exact claimsFailMulti_pcsMsgMultiJZk hfixed hone hθρ hθ1 hs hcheck hZF.1 hZF.2
  exact not_grindDoomedTensorMulti_of_accepts _ hpow hfail hacc hgd

omit [Inhabited D] [DecidableEq D] in
/-- **Reduction to non-empty shapes.** A bound on the opening protocol of supported hiding shards
needs only be proved for shards with at least one committed matrix. -/
theorem rbrSound_pcsTensorMultiJZk_of_nonempty [Fintype K] {εpcs : ℝ} (hεpcs : 0 ≤ εpcs)
    (hθ1 : θ ≤ 1) (v : ShardView F EF D K) (hs : SupportedZk M sys prm v)
    (h : (v.shapeZk M sys prm).flatten ≠ [] →
      RbrSound ((hs.paramsMulti hcap).rounds + 2)
        (grindDoomed (powBitsMulti sys.fri (scheduleOfShape sys.fri (v.shapeZk M sys prm)))
          (PcsRbr.doomedTensorMulti (hs.paramsMulti hcap).ldt (hs.paramsMulti hcap).shift
            (starkTensorCoordMultiZk M sys prm hs hcap) θ (hs.paramsMulti hcap).queries))
        fun _ => εpcs) :
    RbrSound ((hs.paramsMulti hcap).rounds + 2)
      (grindDoomed (powBitsMulti sys.fri (scheduleOfShape sys.fri (v.shapeZk M sys prm)))
        (PcsRbr.doomedTensorMulti (hs.paramsMulti hcap).ldt (hs.paramsMulti hcap).shift
          (starkTensorCoordMultiZk M sys prm hs hcap) θ (hs.paramsMulti hcap).queries))
      fun _ => εpcs := by
  by_cases hne : (v.shapeZk M sys prm).flatten = []
  swap
  · exact h hne
  have hnil : claimRefs sys.fri.logBlowup (v.shapeZk M sys prm) = [] := by
    have hlen_p : (pointRefs sys.fri.logBlowup (v.shapeZk M sys prm)).length = 0 := by
      rw [length_pointRefs_eq, hne]; rfl
    have hpnil : pointRefs sys.fri.logBlowup (v.shapeZk M sys prm) = [] :=
      List.eq_nil_of_length_eq_zero hlen_p
    simp [claimRefs, hpnil]
  have hzero : ∀ j, (hs.paramsMulti hcap).numClaims j = 0 := fun j => by
    show (levelClaims sys.fri.logBlowup (v.shapeZk M sys prm) _ _).length = 0
    rw [levelClaims, hnil]; rfl
  intro i hi t msg hd
  exact (FractionLE.false.mono_right hεpcs).mono_left fun c hc => hc fun _ =>
    doomedTensorMulti_of_not_claimsFail (not_claimsFailMulti_of_forall_eq_zeroZk hθ1 hzero _)

end StateZk

/-! ## Good logs -/

section GoodLogZk

variable [DecidableEq F] [DecidableEq EF] {fslots slots width : ℕ} (s₀ : D)
  (M : StarkModel F EF K) (sys : System F D) (prm : HidingParams)
  (hcap : 0 < sys.fri.maxLogArity) (θ : ℝ) (B : Bounds)

/-- **The probability of a bad log for the hiding state function.** In any computation of `N`
queries to the incremental-sponge oracle, the log fails `GoodLogSponge` for the hiding state
function with probability at most `N * εmax + 3 N ^ 2 / (2 |D|)`, when every round error is at
most `εmax` and the opening protocol of every supported hiding shard has round errors `εpcs`. -/
theorem prob_not_goodLogTensorMultiSpongeJZk_le [Fintype K] [Fintype D] [Nonempty D]
    (V : Variant F EF D) (r : ℕ) {εpcs εmax : ℝ} (hεpcs : 0 ≤ εpcs) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2) {L : ℕ}
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1)
    (hfslots : defaultTensorChallengeCap ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (hcommit : sys.fri.commitPowBits ≤ width)
    (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : TwoAdicOps.twoAdicity (F := F) ≤ width)
    (hpcs : ∀ (v : ShardView F EF D K) (hs : SupportedZk M sys prm v),
      RbrSound ((hs.paramsMulti hcap).rounds + 2)
        (grindDoomed (powBitsMulti sys.fri (scheduleOfShape sys.fri (v.shapeZk M sys prm)))
          (PcsRbr.doomedTensorMulti (hs.paramsMulti hcap).ldt (hs.paramsMulti hcap).shift
            (starkTensorCoordMultiZk M sys prm hs hcap) θ (hs.paramsMulti hcap).queries))
        fun _ => εpcs)
    (hε : ∀ i, roundErrJZk M sys L εpcs i ≤ εmax) (h0 : 0 ≤ εmax)
    {α : Type} {c : OracleComp (STAnsSponge F EF D K fslots slots width) α} {N : ℕ}
    (hc : c.QueryBound N) :
    prob (fun _ l => ¬ GoodLogSponge (sdoomedTensorMultiJLZk M sys prm hcap V θ B) s₀ r l) c []
      ≤ N * εmax + 3 * (N : ℝ) ^ 2 / (2 * Fintype.card D) :=
  prob_not_goodLogSponge_le h0
    (fun msgs _ hlen hd m =>
      (fractionLE_sdoomedTensorMultiJLZk hεpcs hθ0 hθ1 hgap hL hfslots hslots hcommit hquery
        hwidth hpcs hlen m hd).mono_right (hε msgs.length))
    hc

end GoodLogZk

end Cryptix.CertiFRI.Exec.Stark

import CryptixProofs.CertiFRI.Exec.Stark.JohnsonMaskedLinkZk
import CryptixProofs.CertiFRI.Exec.Stark.JohnsonShardLinkZk
import CryptixProofs.CertiFRI.Exec.Stark.ShardGoodZk

/-!
# The hiding state function for any number of circuits and of active circuits

`sdoomedTensorMultiJLZk` (`Exec/Stark/StateZk.lean`) rules out a constraint failure only for a
system with one circuit: its events are those of `System.hidingView` and its link
(`claimsFail_of_zetaFailJZk`) reads the check at `ζ` as `constraintsOk sys.hidingView`, which is
`constraintsOkZk` only when at most one circuit is active. This file gives the hiding state
function for any system and any number `n ≥ 1` of active circuits, with the shard-wide joint
Johnson ball: the shard events are

* for `n ≤ 1`, the joint events of the hiding check `ShardCFailJZk`, `ShardAFailJZk`,
  `ShardZFailJZk` (`Exec/Stark/JohnsonShardBallZk.lean`), linked by
  `claimsFailJoint_of_shardZFailJZk`;
* for `n > 1` (`usesAccMask n`), the joint masked events `ShardCFailJZkMasked`,
  `ShardAFailJZkMasked`, `ShardZFailJZkMasked` (`Exec/Stark/JohnsonMaskedZk.lean`), over pairs of
  a shard tuple and a mask tuple, linked by `claimsFailJoint_of_shardZFailJZkMasked`;

and the opening protocol is in its joint doomed state (`PcsRbr.doomedTensorMultiJoint`).

## Main results

* `fractionLE_sdoomedTensorMultiJMZk`: round-by-round soundness with errors `0, 0` (no lookup
  claim), `L * (constraintBound - 1) / |K|` (`α`), `L * zetaBoundZkMasked / |K| +
  cosetBoundZk / |K|` (`ζ`), and `εpcs`, a bound on the errors of the joint opening protocol at
  every supported hiding shape (`roundErrJMZk`).
* `prob_not_goodLogTensorMultiSpongeJMZk_le`: a bad sponge log has probability at most
  `N * εmax + 3 N ^ 2 / (2 |D|)`.
* `good_of_sdoomedTensorMultiJMZk`: in a doomed full transcript on which the hiding executable
  checks pass, the proof-of-work checks pass and the joint opening protocol accepts, the shard
  does not fail (`ShardView.CFailJMZk`).
* `goodOfDoomedZk_sdoomedTensorMultiJMZk`, `failCongrZk_cFailJMZk`: the plug-in for
  `Exec/Stark/ShardGoodZk.lean`.

## Hypotheses

`sys.FixedOk` (a circuit without a fixed trace has fixed width zero) and the Johnson regime
`2 ^ (-lb) < θ ^ 2 ≤ θ ≤ 1` with `L` above the Johnson bound; the round errors of the joint
opening protocol at every supported hiding shape are a hypothesis (`hpcs`), as in `StateZk.lean`.
The header facts `HeaderOk` (one activation bit per circuit, one trace height per active
circuit, heights at most `maxLogDegree`) come from `PreOk`.
-/

namespace Cryptix.CertiFRI.Exec.Stark

open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.PcsRbr
  OracleComp Polynomial

variable {F EF D K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Field K] [DecidableEq K] [Inhabited D] [DecidableEq D]

/-! ## Shard events for any number of active circuits -/

section EventsJM

variable (M : StarkModel F EF K) (sys : System F D) (prm : HidingParams)

/-- **The shard fails some constraint for every member of its joint ball**: the masked joint
event with more than one active circuit, the joint event of the hiding check otherwise. -/
def ShardView.CFailJMZk (θ : ℝ) (v : ShardView F EF D K) (com : Compiled.Committed K D) : Prop :=
  if usesAccMask (activeIndices v.hdr.active).length then
    ShardCFailJZkMasked M sys prm θ com v.hdr.active v.hdr.logDegrees v.hdr.stage1Commit v.stage2
      v.quot v.β v.γ (M.ext.toModel v.acc0) (v.accs.map M.ext.toModel)
  else
    ShardCFailJZk M sys prm θ com v.hdr.active v.hdr.logDegrees v.hdr.stage1Commit v.stage2
      v.quot v.β v.γ (M.ext.toModel v.acc0) (v.accs.map M.ext.toModel)

/-- The shard has a non-zero folded constraint for every member of its joint ball. -/
def ShardView.AFailJMZk (θ : ℝ) (v : ShardView F EF D K) (com : Compiled.Committed K D) : Prop :=
  if usesAccMask (activeIndices v.hdr.active).length then
    ShardAFailJZkMasked M sys prm θ com v.hdr.active v.hdr.logDegrees v.hdr.stage1Commit v.stage2
      v.quot v.β v.γ (M.ext.toModel v.acc0) (v.accs.map M.ext.toModel) v.α
  else
    ShardAFailJZk M sys prm θ com v.hdr.active v.hdr.logDegrees v.hdr.stage1Commit v.stage2
      v.quot v.β v.γ (M.ext.toModel v.acc0) (v.accs.map M.ext.toModel) v.α

/-- The shard fails the check at `ζ` for every member (with quotient) of its joint ball. -/
def ShardView.ZFailJMZk (θ : ℝ) (v : ShardView F EF D K) (com : Compiled.Committed K D) : Prop :=
  if usesAccMask (activeIndices v.hdr.active).length then
    ShardZFailJZkMasked M sys prm θ com v.hdr.active v.hdr.logDegrees v.hdr.stage1Commit v.stage2
      v.quot v.β v.γ (M.ext.toModel v.acc0) (v.accs.map M.ext.toModel) v.α v.ζ
  else
    ShardZFailJZk M sys prm θ com v.hdr.active v.hdr.logDegrees v.hdr.stage1Commit v.stage2
      v.quot v.β v.γ (M.ext.toModel v.acc0) (v.accs.map M.ext.toModel) v.α v.ζ

variable {M sys prm}

omit [DecidableEq D] in
/-- `CFailJMZk` reads the commitments to the main, fixed and lookup traces only. -/
theorem cFailJMZk_congr {θ : ℝ} {v : ShardView F EF D K} {com com' : Compiled.Committed K D}
    (q : D) (h1 : com v.hdr.stage1Commit = com' v.hdr.stage1Commit)
    (h2 : com v.stage2 = com' v.stage2)
    (h3 : ∀ root, sys.preprocessedCommit = some root → com root = com' root) :
    v.CFailJMZk M sys prm θ com ↔
      ({ v with quot := q } : ShardView F EF D K).CFailJMZk M sys prm θ com' := by
  unfold ShardView.CFailJMZk
  split_ifs
  · exact shardCFailJZkMasked_congr h1 h2 h3
  · exact shardCFailJZk_congr h1 h2 h3

omit [DecidableEq D] in
/-- `AFailJMZk` reads the commitments to the main, fixed and lookup traces only. -/
theorem aFailJMZk_congr {θ : ℝ} {v : ShardView F EF D K} {com com' : Compiled.Committed K D}
    (q : D) (ζ : K) (h1 : com v.hdr.stage1Commit = com' v.hdr.stage1Commit)
    (h2 : com v.stage2 = com' v.stage2)
    (h3 : ∀ root, sys.preprocessedCommit = some root → com root = com' root) :
    v.AFailJMZk M sys prm θ com ↔
      ({ v with quot := q, ζ := ζ } : ShardView F EF D K).AFailJMZk M sys prm θ com' := by
  unfold ShardView.AFailJMZk
  split_ifs
  · exact shardAFailJZkMasked_congr h1 h2 h3
  · exact shardAFailJZk_congr h1 h2 h3

end EventsJM

/-! ## The state function -/

section StateJM

variable {fslots slots width : ℕ} (msgs : List (IMsg F EF D K))
  (chals : List (UTensorAns K fslots slots width))

variable {M : StarkModel F EF K} {sys : System F D} {prm : HidingParams}

/-- The joint opening protocol of a hiding shard is in its doomed state at agreement `θ`. -/
def PcsDoomedTensorMultiJointZk (θ : ℝ) {v : ShardView F EF D K} (hs : SupportedZk M sys prm v)
    (hcap : 0 < sys.fri.maxLogArity) : Prop :=
  grindDoomed (powBitsMulti sys.fri (scheduleOfShape sys.fri (v.shapeZk M sys prm)))
    (PcsRbr.doomedTensorMultiJoint (hs.paramsMulti hcap).ldt (hs.paramsMulti hcap).shift
      (starkTensorCoordMultiZk M sys prm hs hcap) θ (hs.paramsMulti hcap).queries)
    (min (msgs.length - 4) ((hs.paramsMulti hcap).rounds + 2))
    (pcsTTensorMultiZk msgs chals hs hcap (min (msgs.length - 4) ((hs.paramsMulti hcap).rounds + 2)))

/-- The part of the state function about one shard. -/
def shardDoomedTensorMultiJMZk (θ : ℝ) {v : ShardView F EF D K} (hs : SupportedZk M sys prm v)
    (hcap : 0 < sys.fri.maxLogArity) : Prop :=
  v.CFailJMZk M sys prm θ (M.baseRows (comOf sys v msgs)) →
    (msgs.length = 3 → v.AFailJMZk M sys prm θ (M.baseRows (comOf sys v msgs))) ∧
    (4 ≤ msgs.length → (v.ZFailJMZk M sys prm θ (M.baseRows (comOf sys v msgs)) ∧
        v.OffZk M sys prm) ∧
      (5 ≤ msgs.length → v.CheckZk M sys prm (valuesOf msgs) →
        PcsDoomedTensorMultiJointZk msgs chals θ hs hcap))

variable (M sys prm)

/-- **The joint-ball state function of the hiding STARK for any number of circuits**, on
messages and challenges. -/
def sdoomedTensorMultiJMZk (hcap : 0 < sys.fri.maxLogArity) (V : Variant F EF D) (θ : ℝ)
    (B : Bounds) (msgs : List (IMsg F EF D K)) (chals : List (UTensorAns K fslots slots width)) :
    Prop :=
  ∀ pre, V.dec0 (rawAt msgs 0) = some pre → PreOk sys B pre →
    (3 ≤ msgs.length → ∀ hdr, pre.headers[V.shard (rawAt msgs 2)]? = some hdr →
      ∀ hs : SupportedZk M sys prm (tViewOf M msgs chals hdr),
        shardDoomedTensorMultiJMZk msgs chals θ hs hcap)

/-- The round errors of the state function: no lookup claim (`0, 0`), the Johnson factor `L` on
the constraint and out-of-domain challenges, the masked bound at `ζ` (which dominates the
unmasked one, `zetaBoundZk_le_zetaBoundZkMasked`), and the error of the opening protocol. -/
noncomputable def roundErrJMZk [Fintype K] (L : ℕ) (εpcs : ℝ) (i : ℕ) : ℝ :=
  if i < 2 then 0
  else if i = 2 then L * ((constraintBound sys M.extData.d - 1 : ℕ) / Fintype.card K)
  else if i = 3 then
    L * (zetaBoundZkMasked sys / Fintype.card K) + cosetBoundZk sys / Fintype.card K
  else εpcs

variable {M sys prm} {hcap : 0 < sys.fri.maxLogArity} {V : Variant F EF D} {θ : ℝ} {B : Bounds}
  {msgs : List (IMsg F EF D K)} {chals : List (UTensorAns K fslots slots width)}

private theorem pcsMsgMultiZk_appendJM {v : ShardView F EF D K} (hs : SupportedZk M sys prm v)
    (m : IMsg F EF D K) {k : ℕ} (hk : 4 + k < msgs.length) :
    pcsMsgMultiZk (msgs ++ [m]) hs hcap k = pcsMsgMultiZk msgs hs hcap k := by
  rcases k with _ | k
  · simp only [pcsMsgMultiZk, valuesOf_appendT (show 5 ≤ msgs.length by omega) m,
      comOf_appendT sys v (show 4 ≤ msgs.length by omega) m]
  · simp only [pcsMsgMultiZk, rawAt_append_of_ltT (msgs := msgs) m hk,
      comAt_append_of_ltT (msgs := msgs) m hk]

private theorem pcsTTensorMultiZk_appendJM {v : ShardView F EF D K}
    (hs : SupportedZk M sys prm v) (m : IMsg F EF D K) (c : UTensorAns K fslots slots width) :
    ∀ j, 4 + j ≤ msgs.length → 4 + j ≤ chals.length →
      pcsTTensorMultiZk (msgs ++ [m]) (chals ++ [c]) hs hcap j =
        pcsTTensorMultiZk msgs chals hs hcap j
  | 0, _, _ => rfl
  | j + 1, hm, hc => by
    simp only [pcsTTensorMultiZk, pcsTTensorMultiZk_appendJM hs m c j (by omega) (by omega),
      pcsMsgMultiZk_appendJM hs m (show 4 + j < msgs.length by omega),
      tAnsAt_append_of_lt chals c (show 4 + j < chals.length by omega)]

private theorem pcsTTensorMultiZk_append_succJM {v : ShardView F EF D K}
    (hs : SupportedZk M sys prm v) (m : IMsg F EF D K) (c : UTensorAns K fslots slots width)
    {j : ℕ} (hm : msgs.length = 4 + j) (hc : chals.length = 4 + j) :
    pcsTTensorMultiZk (msgs ++ [m]) (chals ++ [c]) hs hcap (j + 1) =
      (pcsTTensorMultiZk msgs chals hs hcap j).snoc (pcsMsgMultiZk (msgs ++ [m]) hs hcap j)
        (pcsChalTensorMulti (hs.paramsMulti hcap) (maxWidth (v.shapeZk M sys prm))
          (maxOpeningsPerHeight sys.fri.logBlowup (v.shapeZk M sys prm))
          (powBitsMulti sys.fri (scheduleOfShape sys.fri (v.shapeZk M sys prm))) j c) := by
  have hans : tAnsAt (chals ++ [c]) (4 + j) = c := by
    have h := tAnsAt_append_length chals c; rwa [hc] at h
  simp only [pcsTTensorMultiZk, pcsTTensorMultiZk_appendJM (msgs := msgs) (chals := chals) hs m c
    j (by omega) (by omega), hans]

private theorem pcsDoomedTensorMultiJointZk_iff {v : ShardView F EF D K}
    {hs : SupportedZk M sys prm v} {n : ℕ}
    (hn : min (msgs.length - 4) ((hs.paramsMulti hcap).rounds + 2) = n) :
    PcsDoomedTensorMultiJointZk msgs chals θ hs hcap ↔
      grindDoomed (powBitsMulti sys.fri (scheduleOfShape sys.fri (v.shapeZk M sys prm)))
        (PcsRbr.doomedTensorMultiJoint (hs.paramsMulti hcap).ldt (hs.paramsMulti hcap).shift
          (starkTensorCoordMultiZk M sys prm hs hcap) θ (hs.paramsMulti hcap).queries) n
        (pcsTTensorMultiZk msgs chals hs hcap n) := by
  subst hn; rfl

private theorem shardDoomedTensorMultiJMZk_three {v : ShardView F EF D K}
    {hs : SupportedZk M sys prm v} (hm : msgs.length = 3) :
    shardDoomedTensorMultiJMZk msgs chals θ hs hcap ↔
      (v.CFailJMZk M sys prm θ (M.baseRows (comOf sys v msgs)) →
        v.AFailJMZk M sys prm θ (M.baseRows (comOf sys v msgs))) := by
  unfold shardDoomedTensorMultiJMZk
  exact ⟨fun h hcf => (h hcf).1 hm,
    fun h hcf => ⟨fun _ => h hcf, fun h4 => absurd h4 (by omega)⟩⟩

private theorem shardDoomedTensorMultiJMZk_four {v : ShardView F EF D K}
    {hs : SupportedZk M sys prm v} (hm : msgs.length = 4) :
    shardDoomedTensorMultiJMZk msgs chals θ hs hcap ↔
      (v.CFailJMZk M sys prm θ (M.baseRows (comOf sys v msgs)) →
        v.ZFailJMZk M sys prm θ (M.baseRows (comOf sys v msgs)) ∧ v.OffZk M sys prm) := by
  unfold shardDoomedTensorMultiJMZk
  exact ⟨fun h hcf => ((h hcf).2 (by omega)).1,
    fun h hcf => ⟨fun h3 => absurd h3 (by omega),
      fun _ => ⟨h hcf, fun h5 => absurd h5 (by omega)⟩⟩⟩

private theorem shardDoomedTensorMultiJMZk_of_five_le {v : ShardView F EF D K}
    {hs : SupportedZk M sys prm v} (hm : 5 ≤ msgs.length) :
    shardDoomedTensorMultiJMZk msgs chals θ hs hcap ↔
      (v.CFailJMZk M sys prm θ (M.baseRows (comOf sys v msgs)) →
        (v.ZFailJMZk M sys prm θ (M.baseRows (comOf sys v msgs)) ∧ v.OffZk M sys prm) ∧
          (v.CheckZk M sys prm (valuesOf msgs) →
            PcsDoomedTensorMultiJointZk msgs chals θ hs hcap)) := by
  unfold shardDoomedTensorMultiJMZk
  exact ⟨fun h hcf => ⟨((h hcf).2 (by omega)).1, ((h hcf).2 (by omega)).2 hm⟩,
    fun h hcf => ⟨fun h3 => absurd h3 (by omega), fun _ => ⟨(h hcf).1, fun _ => (h hcf).2⟩⟩⟩

private theorem sdoomedTensorMultiJMZk_short (hm : msgs.length < 3) :
    sdoomedTensorMultiJMZk M sys prm hcap V θ B msgs chals :=
  fun _ _ _ h => absurd h (by omega)

private theorem fractionLE_of_shardJM [Fintype K] {ε : ℝ} (h0 : 0 ≤ ε) (hm : 1 ≤ msgs.length)
    (m : IMsg F EF D K)
    (h : ∀ pre, V.dec0 (rawAt msgs 0) = some pre → PreOk sys B pre →
      ∀ hdr, pre.headers[V.shard (rawAt (msgs ++ [m]) 2)]? = some hdr →
        FractionLE
          (fun c : UTensorAns K fslots slots width =>
            ¬ ∀ hs : SupportedZk M sys prm (tViewOf M (msgs ++ [m]) (chals ++ [c]) hdr),
              shardDoomedTensorMultiJMZk (msgs ++ [m]) (chals ++ [c]) θ hs hcap) ε) :
    FractionLE
      (fun c : UTensorAns K fslots slots width =>
        ¬ sdoomedTensorMultiJMZk M sys prm hcap V θ B (msgs ++ [m]) (chals ++ [c])) ε := by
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
  · refine (h pre hdec hpre hdr hh).mono_left fun c hc hgood =>
      hc fun pre' hdec' _ _ hdr' hh' => ?_
    rw [hraw, hdec] at hdec'; cases hdec'
    rw [hh] at hh'; cases hh'
    exact hgood

private theorem fractionLE_alpha_roundJM [Fintype K] (hfpos : 0 < fslots) {L : ℕ}
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2)
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1)
    {v : ShardView F EF D K} (hact : v.hdr.active.size ≤ sys.circuits.size)
    (hm : msgs.length = 3) :
    FractionLE
      (fun c : UTensorAns K fslots slots width =>
        ¬ ∀ hs : SupportedZk M sys prm { v with α := c.field },
          shardDoomedTensorMultiJMZk msgs (chals ++ [c]) θ hs hcap)
      (L * ((constraintBound sys M.extData.d - 1 : ℕ) / Fintype.card K)) := by
  have hnone : FractionLE (fun _ : UTensorAns K fslots slots width => False)
      (L * ((constraintBound sys M.extData.d - 1 : ℕ) / Fintype.card K)) :=
    FractionLE.false.mono_right (by positivity)
  by_cases htwo : logMaxHeight sys.fri.logBlowup (v.shapeZk M sys prm) ≤
      TwoAdicOps.twoAdicity (F := F)
  swap
  · exact hnone.mono_left fun c hc => hc fun hs => absurd hs.two htwo
  by_cases hCF : v.CFailJMZk M sys prm θ (M.baseRows (comOf sys v msgs))
  · have hround : FractionLE
        (fun α : K => ¬ ({ v with α := α } : ShardView F EF D K).AFailJMZk M sys prm θ
          (M.baseRows (comOf sys v msgs)))
        (L * ((constraintBound sys M.extData.d - 1 : ℕ) / Fintype.card K)) := by
      by_cases hu : usesAccMask (activeIndices v.hdr.active).length = true
      · have hCF' := hCF
        simp only [ShardView.CFailJMZk, hu, ↓reduceIte] at hCF'
        refine (fractionLE_shardAlphaFailJZkMasked hθ0 hθ1 hgap hL htwo hact hCF').mono_left
          fun α hα hA => hα ?_
        simp only [ShardView.AFailJMZk, hu, ↓reduceIte]
        exact hA
      · have hCF' := hCF
        simp only [ShardView.CFailJMZk, hu, Bool.false_eq_true, ↓reduceIte] at hCF'
        refine (fractionLE_shardAlphaFailJZk hθ0 hθ1 hgap hL htwo hact hCF').mono_left
          fun α hα hA => hα ?_
        simp only [ShardView.AFailJMZk, hu, Bool.false_eq_true, ↓reduceIte]
        exact hA
    refine (fractionLE_tensorField hfpos hround).mono_left fun c hc hAF => hc fun hs => ?_
    exact (shardDoomedTensorMultiJMZk_three hm).mpr fun _ => hAF
  · exact hnone.mono_left fun c hc => hc fun hs =>
      (shardDoomedTensorMultiJMZk_three hm).mpr fun hcf => absurd hcf hCF

private theorem fractionLE_zeta_roundJM [Fintype K] (hfpos : 0 < fslots) {L : ℕ}
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2)
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1)
    {v : ShardView F EF D K} (hact : v.hdr.active.size ≤ sys.circuits.size)
    (hdeg : ∀ pos, v.hdr.logDegrees.getD pos 0 ≤ sys.maxLogDegree)
    (hsize : v.hdr.logDegrees.size = (activeIndices v.hdr.active).length)
    (hm : msgs.length = 3) (m : IMsg F EF D K) (q : D)
    (hd : ∀ hs : SupportedZk M sys prm v, shardDoomedTensorMultiJMZk msgs chals θ hs hcap) :
    FractionLE
      (fun c : UTensorAns K fslots slots width =>
        ¬ ∀ hs : SupportedZk M sys prm { v with quot := q, ζ := c.field },
          shardDoomedTensorMultiJMZk (msgs ++ [m]) (chals ++ [c]) θ hs hcap)
      (L * (zetaBoundZkMasked sys / Fintype.card K) + cosetBoundZk sys / Fintype.card K) := by
  have hnone : FractionLE (fun _ : UTensorAns K fslots slots width => False)
      (L * (zetaBoundZkMasked sys / Fintype.card K) + cosetBoundZk sys / Fintype.card K) :=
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
  by_cases hCF : v.CFailJMZk M sys prm θ (M.baseRows (comOf sys v msgs))
  swap
  · refine hnone.mono_left fun c hc => hc fun hs => ?_
    refine (shardDoomedTensorMultiJMZk_four hlen).mpr fun hcf => ?_
    exact absurd ((cFailJMZk_congr (θ := θ) (v := v) q h1.symm h2.symm
      fun root hroot => (h3 root hroot).symm).mpr hcf) hCF
  have hAF0 := (shardDoomedTensorMultiJMZk_three hm).mp (hd hsup) hCF
  have hAF := (aFailJMZk_congr (v := v) q v.ζ h1.symm h2.symm
    fun root hroot => (h3 root hroot).symm).mp hAF0
  have htwo := hsup.two
  have hround : FractionLE
      (fun ζ : K => ¬ ({ v with quot := q, ζ := ζ } : ShardView F EF D K).ZFailJMZk M sys prm θ
        (M.baseRows (comOf sys v (msgs ++ [m]))))
      (L * (zetaBoundZkMasked sys / Fintype.card K)) := by
    by_cases hu : usesAccMask (activeIndices v.hdr.active).length = true
    · have hAF' := hAF
      simp only [ShardView.AFailJMZk, hu, ↓reduceIte] at hAF'
      refine (fractionLE_shardZetaFailJZkMasked hθ0 hθ1 hgap hL htwo hact hdeg hsize
        hAF').mono_left fun ζ hζ hZ => hζ ?_
      simp only [ShardView.ZFailJMZk, hu, ↓reduceIte]
      exact hZ
    · have hAF' := hAF
      simp only [ShardView.AFailJMZk, hu, Bool.false_eq_true, ↓reduceIte] at hAF'
      refine ((fractionLE_shardZetaFailJZk hθ0 hθ1 hgap hL htwo hact hdeg hAF').mono_left
        fun ζ hζ hZ => hζ ?_).mono_right ?_
      · refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _))
          (Nat.cast_nonneg _)
        exact_mod_cast zetaBoundZk_le_zetaBoundZkMasked sys
      · simp only [ShardView.ZFailJMZk, hu, Bool.false_eq_true, ↓reduceIte]
        exact hZ
  refine ((fractionLE_tensorField hfpos
    (hround.or (fractionLE_offCosetsZk hsup.active hsup.height hsup.two))).mono_left
    fun c hc => ?_).mono_right (le_of_eq rfl)
  by_contra hno
  rw [not_or, not_not, not_not] at hno
  exact hc fun hs => (shardDoomedTensorMultiJMZk_four hlen).mpr fun _ => hno

private theorem fractionLE_pcs_roundJM [Fintype K] {εpcs : ℝ} (hεpcs : 0 ≤ εpcs)
    (hfslots : defaultTensorChallengeCap ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (hcommit : sys.fri.commitPowBits ≤ width)
    (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : TwoAdicOps.twoAdicity (F := F) ≤ width) {v : ShardView F EF D K}
    (hs : SupportedZk M sys prm v)
    (hpcs : RbrSound ((hs.paramsMulti hcap).rounds + 2)
      (grindDoomed (powBitsMulti sys.fri (scheduleOfShape sys.fri (v.shapeZk M sys prm)))
        (PcsRbr.doomedTensorMultiJoint (hs.paramsMulti hcap).ldt (hs.paramsMulti hcap).shift
          (starkTensorCoordMultiZk M sys prm hs hcap) θ (hs.paramsMulti hcap).queries))
      fun _ => εpcs)
    (hm : 4 ≤ msgs.length) (hc : chals.length = msgs.length) (m : IMsg F EF D K)
    (hd : shardDoomedTensorMultiJMZk msgs chals θ hs hcap) :
    FractionLE
      (fun c : UTensorAns K fslots slots width =>
        ¬ shardDoomedTensorMultiJMZk (msgs ++ [m]) (chals ++ [c]) θ hs hcap) εpcs := by
  have hnone : FractionLE (fun _ : UTensorAns K fslots slots width => False) εpcs :=
    FractionLE.false.mono_right hεpcs
  have hcom : comOf sys v (msgs ++ [m]) = comOf sys v msgs := comOf_appendT sys v hm m
  by_cases hCF : v.CFailJMZk M sys prm θ (M.baseRows (comOf sys v msgs))
  swap
  · refine hnone.mono_left fun c hc' => hc' fun hcf => ?_
    rw [hcom] at hcf; exact absurd hcf hCF
  obtain ⟨hZF, hP⟩ := (hd hCF).2 hm
  have hZF' : v.ZFailJMZk M sys prm θ (M.baseRows (comOf sys v (msgs ++ [m]))) ∧
      v.OffZk M sys prm := by
    rw [hcom]; exact hZF
  by_cases hCk : v.CheckZk M sys prm (valuesOf (msgs ++ [m]))
  swap
  · exact hnone.mono_left fun c hc' => hc' ((shardDoomedTensorMultiJMZk_of_five_le (by
      rw [List.length_append, List.length_singleton]; omega)).mpr
      fun _ => ⟨hZF', fun hck => absurd hck hCk⟩)
  rcases Nat.lt_or_ge (msgs.length - 4) ((hs.paramsMulti hcap).rounds + 2) with hj | hj
  · obtain ⟨j, hj'⟩ : ∃ j, msgs.length = 4 + j := ⟨msgs.length - 4, by omega⟩
    have hdoom : grindDoomed (powBitsMulti sys.fri (scheduleOfShape sys.fri (v.shapeZk M sys prm)))
        (PcsRbr.doomedTensorMultiJoint (hs.paramsMulti hcap).ldt (hs.paramsMulti hcap).shift
          (starkTensorCoordMultiZk M sys prm hs hcap) θ (hs.paramsMulti hcap).queries) j
        (pcsTTensorMultiZk msgs chals hs hcap j) := by
      rcases Nat.eq_zero_or_pos j with rfl | hpos
      · exact grindDoomed_nil (doomedTensorMultiJoint_zero _ _ _ _ _ _)
      · have h5 : 5 ≤ msgs.length := by omega
        rw [valuesOf_appendT h5 m] at hCk
        exact (pcsDoomedTensorMultiJointZk_iff (by omega)).mp (hP h5 hCk)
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
    refine (shardDoomedTensorMultiJMZk_of_five_le (by
      rw [List.length_append, List.length_singleton]; omega)).mpr fun _ => ⟨hZF', fun _ => ?_⟩
    refine (pcsDoomedTensorMultiJointZk_iff (n := j + 1) (by
      rw [List.length_append, List.length_singleton]; omega)).mpr ?_
    rw [pcsTTensorMultiZk_append_succJM hs m c hj' (hc.trans hj')]
    exact hgd
  · have h5 : 5 ≤ msgs.length := by omega
    refine hnone.mono_left fun c hc' => hc' ?_
    refine (shardDoomedTensorMultiJMZk_of_five_le (by
      rw [List.length_append, List.length_singleton]; omega)).mpr fun _ => ⟨hZF', fun hck => ?_⟩
    rw [valuesOf_appendT h5 m] at hck
    refine (pcsDoomedTensorMultiJointZk_iff (n := (hs.paramsMulti hcap).rounds + 2) (by
      rw [List.length_append, List.length_singleton]; omega)).mpr ?_
    rw [pcsTTensorMultiZk_appendJM hs m c ((hs.paramsMulti hcap).rounds + 2) (by omega)
      (by omega)]
    exact (pcsDoomedTensorMultiJointZk_iff (by omega)).mp (hP h5 hck)

/-- **One round of the joint-ball state function of the hiding STARK, any number of circuits.** -/
theorem fractionLE_sdoomedTensorMultiJMZk [Fintype K] {L : ℕ} {εpcs : ℝ} (hεpcs : 0 ≤ εpcs)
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
          (PcsRbr.doomedTensorMultiJoint (hs.paramsMulti hcap).ldt (hs.paramsMulti hcap).shift
            (starkTensorCoordMultiZk M sys prm hs hcap) θ (hs.paramsMulti hcap).queries))
        fun _ => εpcs)
    (hlen : chals.length = msgs.length) (m : IMsg F EF D K)
    (hd : sdoomedTensorMultiJMZk M sys prm hcap V θ B msgs chals) :
    FractionLE
      (fun c : UTensorAns K fslots slots width =>
        ¬ sdoomedTensorMultiJMZk M sys prm hcap V θ B (msgs ++ [m]) (chals ++ [c]))
      (roundErrJMZk M sys L εpcs msgs.length) := by
  have hfpos : 0 < fslots := lt_of_lt_of_le (by decide) hfslots
  unfold roundErrJMZk
  split_ifs with h01 h2 h3
  · refine (FractionLE.false.mono_right le_rfl).mono_left fun c hc => hc ?_
    exact sdoomedTensorMultiJMZk_short (by rw [List.length_append, List.length_singleton]; omega)
  · refine fractionLE_of_shardJM (by positivity) (by omega) m
      fun pre hdec hpre hdr hh => ?_
    have hok := hpre.header hdr (Array.mem_of_getElem? hh)
    refine (fractionLE_alpha_roundJM (prm := prm) (hcap := hcap) (θ := θ) (msgs := msgs ++ [m])
      (chals := chals) hfpos hθ0 hθ1 hgap hL (v := tViewOf M (msgs ++ [m]) chals hdr)
      hok.active.le (by rw [List.length_append, h2, List.length_singleton])).mono_left
      fun c hc hgood => hc ?_
    rw [tViewOf_append_two hdr (hlen.trans h2) c]
    exact hgood
  · refine fractionLE_of_shardJM (by positivity) (by omega) m
      fun pre hdec hpre hdr hh => ?_
    rw [rawAt_append_of_ltT m (by omega)] at hh
    have hok := hpre.header hdr (Array.mem_of_getElem? hh)
    refine (fractionLE_zeta_roundJM hfpos hθ0 hθ1 hgap hL (v := tViewOf M msgs chals hdr)
      hok.active.le hok.logDegree_le hok.logDegrees h3 m ((digestsIn m.1).getD 0 default)
      ((hd pre hdec hpre) (by omega) hdr hh)).mono_left fun c hc hgood => hc ?_
    rw [tViewOf_append_three hdr h3 (hlen.trans h3) m c]
    exact hgood
  · have h4 : 4 ≤ msgs.length := by omega
    refine fractionLE_of_shardJM hεpcs (by omega) m fun pre hdec hpre hdr hh => ?_
    rw [rawAt_append_of_ltT m (by omega)] at hh
    have hv := fun c : UTensorAns K fslots slots width =>
      tViewOf_append (M := M) (chals := chals) hdr h4 (by omega) m c
    by_cases hsup : SupportedZk M sys prm (tViewOf M msgs chals hdr)
    · refine (fractionLE_pcs_roundJM hεpcs hfslots hslots hcommit hquery hwidth hsup
        (hpcs _ hsup) h4 hlen m ((hd pre hdec hpre) (by omega) hdr hh hsup)).mono_left
        fun c hc hgood => hc ?_
      rw [hv c]
      exact fun _ => hgood
    · refine (FractionLE.false.mono_right hεpcs).mono_left fun c hc => hc ?_
      rw [hv c]
      exact fun hs => absurd hs hsup

/-- The empty transcript is in the state. -/
theorem sdoomedTensorMultiJMZk_nil :
    sdoomedTensorMultiJMZk (fslots := fslots) (slots := slots) (width := width)
      M sys prm hcap V θ B [] [] :=
  sdoomedTensorMultiJMZk_short (by simp)

private theorem claimsOf_ungrind_pcsTTensorMultiJM {v : ShardView F EF D K}
    (hs : SupportedZk M sys prm v) :
    ∀ j, claimsOf (ungrind (pcsTTensorMultiZk msgs chals hs hcap (j + 1))) =
      (pcsMsgMultiZk msgs hs hcap 0).claims
  | 0 => rfl
  | j + 1 => claimsOf_ungrind_pcsTTensorMultiJM hs j

omit [Field K] [DecidableEq K] [Inhabited D] [DecidableEq D] in
private theorem map_commitment_openingClaimsJM (v : ShardView F EF D K)
    (proof : Proof F EF D Unit Unit) (ζ : EF) (h1 : proof.stage1Commit = v.hdr.stage1Commit)
    (h2 : proof.stage2Commit = v.stage2) (h3 : proof.quotientCommit = v.quot) :
    (openingClaimsZk sys proof ζ).map (·.commitment) = v.commitments sys := by
  unfold openingClaimsZk ShardView.commitments
  rw [h1, h2, h3]
  cases sys.preprocessedCommit <;> simp

private theorem claimsFailJointMulti_pcsMsgMultiJM (hfixed : sys.FixedOk)
    (hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ) {v : ShardView F EF D K}
    (hs : SupportedZk M sys prm v) (hcheck : v.CheckZk M sys prm (valuesOf msgs))
    (hZF : v.ZFailJMZk M sys prm θ (M.baseRows (comOf sys v msgs))) (hoff : v.OffZk M sys prm) :
    ClaimsFailJointMulti (hs.paramsMulti hcap).ldt (hs.paramsMulti hcap).shift θ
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
  have hzeta' : zetaOk proof (rep M v.ζ) = true := by
    simp only [zetaOkZk, Bool.and_eq_true] at hzeta
    exact hzeta.1
  have hoff' : OffCosetsZk M sys prm proof.active proof.logDegrees
      (M.ext.toModel (rep M v.ζ)) := by
    rw [hact, hlog, hrep]; exact hoff
  have key : ∀ (shape : ClaimShape)
      (htwo : logMaxHeight sys.fri.logBlowup shape ≤ TwoAdicOps.twoAdicity (F := F)),
      shape = v.shapeZk M sys prm →
      ClaimsFailJoint (modelParams M.toFieldModel sys.fri shape (M.wellFormed sys.fri _ htwo)).ldt
        (modelParams M.toFieldModel sys.fri shape (M.wellFormed sys.fri _ htwo)).shift θ
        ((modelParams M.toFieldModel sys.fri shape (M.wellFormed sys.fri _ htwo)).claims
          (view M.toFieldModel sys.fri shape
            (firstMessage (v.commitments sys) (shapePointsZk (F := F) shape (rep M v.ζ))
              (valuesOf msgs)))
          (M.baseRows (comOf sys v msgs))) →
      ClaimsFailJoint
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
  have hbin : ClaimsFailJoint
      (modelParams M.toFieldModel sys.fri (v.shapeZk M sys prm)
        (M.wellFormed sys.fri _ hs.two)).ldt
      (modelParams M.toFieldModel sys.fri (v.shapeZk M sys prm)
        (M.wellFormed sys.fri _ hs.two)).shift θ
      ((modelParams M.toFieldModel sys.fri (v.shapeZk M sys prm)
        (M.wellFormed sys.fri _ hs.two)).claims (view M.toFieldModel sys.fri (v.shapeZk M sys prm)
        (firstMessage (v.commitments sys)
          (shapePointsZk (F := F) (v.shapeZk M sys prm) (rep M v.ζ)) (valuesOf msgs)))
        (M.baseRows (comOf sys v msgs))) := by
    have hcf : ClaimsFailJoint
        (modelParams M.toFieldModel sys.fri
          (hidingShape sys M.extData.d prm proof.active proof.logDegrees)
          (M.wellFormed sys.fri _ (by rw [heq]; exact hs.two))).ldt
        (modelParams M.toFieldModel sys.fri
          (hidingShape sys M.extData.d prm proof.active proof.logDegrees)
          (M.wellFormed sys.fri _ (by rw [heq]; exact hs.two))).shift θ
        ((modelParams M.toFieldModel sys.fri
          (hidingShape sys M.extData.d prm proof.active proof.logDegrees)
          (M.wellFormed sys.fri _ (by rw [heq]; exact hs.two))).claims
          (view M.toFieldModel sys.fri
            (hidingShape sys M.extData.d prm proof.active proof.logDegrees)
            (firstMessage ((openingClaimsZk sys proof (rep M v.ζ)).map (·.commitment))
              (claimPoints (openingClaimsZk sys proof (rep M v.ζ)))
              (claimValues (openingClaimsZk sys proof (rep M v.ζ)))))
          (M.baseRows (comOf sys v msgs))) := by
      unfold ShardView.ZFailJMZk at hZF
      rw [← hact] at hZF
      split_ifs at hZF with hu
      · have hZF' : ShardZFailJZkMasked M sys prm θ (M.baseRows (comOf sys v msgs)) proof.active
            proof.logDegrees proof.stage1Commit proof.stage2Commit proof.quotientCommit
            (M.ext.toModel (rep M v.β)) (M.ext.toModel (rep M v.γ)) (M.ext.toModel v.acc0)
            (proof.intermediateAccumulators.map M.ext.toModel) (M.ext.toModel (rep M v.α))
            (M.ext.toModel (rep M v.ζ)) := by
          rw [hlog, hst1, hst2, hq, haccs]; simp only [hrep]; exact hZF
        exact claimsFailJoint_of_shardZFailJZkMasked hfixed proof hshape (rep M v.β) (rep M v.γ)
          v.acc0 (rep M v.α) (rep M v.ζ) hu hcons hzeta' (by rw [heq]; exact hs.two)
          (by rw [heq]; exact hs.final) hθρ hoff' hZF'
      · have hZF' : ShardZFailJZk M sys prm θ (M.baseRows (comOf sys v msgs)) proof.active
            proof.logDegrees proof.stage1Commit proof.stage2Commit proof.quotientCommit
            (M.ext.toModel (rep M v.β)) (M.ext.toModel (rep M v.γ)) (M.ext.toModel v.acc0)
            (proof.intermediateAccumulators.map M.ext.toModel) (M.ext.toModel (rep M v.α))
            (M.ext.toModel (rep M v.ζ)) := by
          rw [hlog, hst1, hst2, hq, haccs]; simp only [hrep]; exact hZF
        have hcons' := hcons
        rw [constraintsOkZk_of_not_usesAccMask _ _ _ _ _ _ _ (by simpa using hu)] at hcons'
        exact claimsFailJoint_of_shardZFailJZk hfixed proof hshape (rep M v.β) (rep M v.γ)
          v.acc0 (rep M v.α) (rep M v.ζ) hcons' hzeta' (by rw [heq]; exact hs.two)
          (by rw [heq]; exact hs.final) hθρ hoff' hZF'
    rw [map_commitment_openingClaimsJM v proof _ hst1 hst2 hq,
      claimPoints_openingClaimsZk prm sys proof hshape, ← M.degree_eq, hvals] at hcf
    exact key _ (by rw [heq]; exact hs.two) heq hcf
  exact claimsFailJointMulti_of_claimsFailJoint M.toFieldModel sys.fri (v.shapeZk M sys prm)
    (scheduleOfShape sys.fri (v.shapeZk M sys prm)) (M.wellFormed sys.fri _ hs.two) hvalid _ _
    (scheduleOfShape_pos hcap) (scheduleOfShape_sum_le hcap) hbin

/-- **An accepted hiding transcript that is doomed does not fail, for any number of circuits.**
In a doomed full transcript of the state function on which the executable checks of the hiding
verifier pass (`CheckZk`), the proof-of-work checks pass and the joint opening protocol accepts,
the shard does not fail some constraint for every member of its joint ball: with one active
circuit for every tuple of the shard-wide ball, with more than one for every pair of a tuple and
a mask of the shard-wide ball with the mask. -/
theorem good_of_sdoomedTensorMultiJMZk (hfixed : sys.FixedOk)
    (hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ)
    (hd : sdoomedTensorMultiJMZk M sys prm hcap V θ B msgs chals)
    {pre : BatchPreamble F D} (hdec : V.dec0 (rawAt msgs 0) = some pre) (hpre : PreOk sys B pre)
    {hdr : ShardHeader F D} (hhdr : pre.headers[V.shard (rawAt msgs 2)]? = some hdr)
    (hs : SupportedZk M sys prm (tViewOf M msgs chals hdr))
    (hlen : msgs.length = 4 + ((hs.paramsMulti hcap).rounds + 2))
    (hcheck : (tViewOf M msgs chals hdr).CheckZk M sys prm (valuesOf msgs))
    (hpow : PowPasses (pcsTTensorMultiZk msgs chals hs hcap ((hs.paramsMulti hcap).rounds + 2)))
    (hacc : AcceptsTensorMulti (hs.paramsMulti hcap).ldt (hs.paramsMulti hcap).shift
      (starkTensorCoordMultiZk M sys prm hs hcap)
      (ungrind (pcsTTensorMultiZk msgs chals hs hcap ((hs.paramsMulti hcap).rounds + 2)))) :
    ¬ (tViewOf M msgs chals hdr).CFailJMZk M sys prm θ
      (M.baseRows (comOf sys (tViewOf M msgs chals hdr) msgs)) := by
  intro hCF
  obtain ⟨hZF, hP⟩ := ((hd pre hdec hpre) (by omega) hdr hhdr hs hCF).2 (by omega)
  have hgd := (pcsDoomedTensorMultiJointZk_iff (n := (hs.paramsMulti hcap).rounds + 2)
    (by omega)).mp (hP (by omega) hcheck)
  have hfail : ClaimsFailJointMulti (hs.paramsMulti hcap).ldt (hs.paramsMulti hcap).shift θ
      (claimsOf (ungrind (pcsTTensorMultiZk msgs chals hs hcap
        ((hs.paramsMulti hcap).rounds + 2)))) := by
    rw [claimsOf_ungrind_pcsTTensorMultiJM hs ((hs.paramsMulti hcap).rounds + 1)]
    exact claimsFailJointMulti_pcsMsgMultiJM hfixed hθρ hs hcheck hZF.1 hZF.2
  exact not_grindDoomedTensorMultiJoint_of_accepts _ hpow hfail hacc hgd

end StateJM

/-! ## The plug-in for the deterministic hiding shard -/

section PlugJM

variable {fslots slots width : ℕ} {M : StarkModel F EF K} {sys : System F D}
  {prm : HidingParams} {hcap : 0 < sys.fri.maxLogArity} {V : Variant F EF D} {B : Bounds}

/-- **The state function rules out `CFailJMZk`, for any number of circuits.** -/
theorem goodOfDoomedZk_sdoomedTensorMultiJMZk {θ : ℝ} (hfixed : sys.FixedOk)
    (hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ) :
    GoodOfDoomedZk (fslots := fslots) (slots := slots) (width := width) M sys prm hcap V B
      (sdoomedTensorMultiJMZk M sys prm hcap V θ B)
      (fun v com => v.CFailJMZk M sys prm θ com) :=
  fun _ _ hd _ hdec hpre _ hhdr hs hlen hcheck hpow hacc =>
    good_of_sdoomedTensorMultiJMZk hfixed hθρ hd hdec hpre hhdr hs hlen hcheck hpow hacc

omit [DecidableEq D] in
/-- `CFailJMZk` reads the committed rows only at the commitments of the shard. -/
theorem failCongrZk_cFailJMZk {θ : ℝ} :
    FailCongrZk sys (fun v com => v.CFailJMZk M sys prm θ com) :=
  fun v _ _ h1 h2 _ h3 => cFailJMZk_congr (θ := θ) v.quot h1 h2 h3

end PlugJM

/-! ## Good logs -/

section GoodLogJM

variable [DecidableEq F] [DecidableEq EF] {fslots slots width : ℕ} (s₀ : D)
  (M : StarkModel F EF K) (sys : System F D) (prm : HidingParams)
  (hcap : 0 < sys.fri.maxLogArity) (θ : ℝ) (B : Bounds)

/-- **The probability of a bad log for the state function of any number of circuits.** In any
computation of `N` queries to the incremental-sponge oracle, the log fails `GoodLogSponge` for
`sdoomedTensorMultiJMZk` with probability at most `N * εmax + 3 N ^ 2 / (2 |D|)`, when every round
error is at most `εmax` and the joint opening protocol of every supported hiding shard has round
errors `εpcs`. -/
theorem prob_not_goodLogTensorMultiSpongeJMZk_le [Fintype K] [Fintype D] [Nonempty D]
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
          (PcsRbr.doomedTensorMultiJoint (hs.paramsMulti hcap).ldt (hs.paramsMulti hcap).shift
            (starkTensorCoordMultiZk M sys prm hs hcap) θ (hs.paramsMulti hcap).queries))
        fun _ => εpcs)
    (hε : ∀ i, roundErrJMZk M sys L εpcs i ≤ εmax) (h0 : 0 ≤ εmax)
    {α : Type} {c : OracleComp (STAnsSponge F EF D K fslots slots width) α} {N : ℕ}
    (hc : c.QueryBound N) :
    prob (fun _ l => ¬ GoodLogSponge (sdoomedTensorMultiJMZk M sys prm hcap V θ B) s₀ r l) c []
      ≤ N * εmax + 3 * (N : ℝ) ^ 2 / (2 * Fintype.card D) :=
  prob_not_goodLogSponge_le h0
    (fun msgs _ hlen hd m =>
      (fractionLE_sdoomedTensorMultiJMZk hεpcs hθ0 hθ1 hgap hL hfslots hslots hcommit hquery
        hwidth hpcs hlen m hd).mono_right (hε msgs.length))
    hc

end GoodLogJM

end Cryptix.CertiFRI.Exec.Stark

import CryptixProofs.CertiFRI.Exec.Stark.JohnsonShardLink
import CryptixProofs.CertiFRI.Exec.Stark.StateTensorJohnson
import CryptixProofs.CertiFRI.Exec.MultiArity.StarkState

/-!
# Single-Shard (`S = 1`) Johnson-Regime STARK + LogUp State Functions

Defines the binary (`sdoomedTensorJ1L`) and multi-arity (`sdoomedTensorMultiJ1L`) Johnson-regime
STARK state functions combining:

* **Rounds 0 & 1 (`β`, `γ`)**: for any single-shard preamble (`pre.headers = #[hdr]`), every
  unbalanced `w01` (`pre + main`) tuple in the shard's pullback Johnson ball has non-vanishing
  `balPoly` at `β` (from round 1) and at `(β, γ)` (from round 2), with bad fractions
  `L * (2 * itemBound / |K|)` and `L * (2 * itemBound * lenBound / |K|)`.
* **Rounds 2, 3, 4+ (`α`, `ζ`, joint tensor PCS)**: shard-wide joint constraint failure
  `ShardCFailJ → ShardAFailJ → (ShardZFailJ ∧ Off) → PcsDoomedTensorJointJ` (resp.
  `PcsDoomedTensorMultiJointJ`), using `doomedTensorJoint` / `doomedTensorMultiJoint` so that an
  accepted transcript yields ONE single shard-wide witness `V ∈ InShardBall ... w12` satisfying
  every active circuit's constraints AND having `projShard01 V ∈ InShardBall ... w01`!

## Main results
* `roundErrJ1`: round errors with Johnson factor `L` on all 4 STARK rounds (`β, γ, α, ζ`) and
  `εpcs` on the joint tensor PCS rounds.
* `fractionLE_sdoomedTensorJ1L`, `sdoomedTensorJ1L_nil`, `good_and_bal_of_sdoomedTensorJ1L`.
* `fractionLE_sdoomedTensorMultiJ1L`, `sdoomedTensorMultiJ1L_nil`,
  `good_and_bal_of_sdoomedTensorMultiJ1L`.
* `rbrSound_pcsTensorJointJ_of_nonempty`, `rbrSound_pcsTensorMultiJointJ_of_nonempty`.
-/

namespace Cryptix.CertiFRI.Exec.Stark

open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.PcsRbr Polynomial

variable {F EF D K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Field K] [DecidableEq K] [Inhabited D] [DecidableEq D]

/-! ## 1. Shared `ShardView` wrappers and round error -/

section SharedJ1

/-- Shard-wide Johnson constraint failure for a `ShardView`. -/
def ShardView.ShardCFailJ (M : StarkModel F EF K) (sys : System F D) (θ : ℝ)
    (v : ShardView F EF D K) (com : Compiled.Committed K D) : Prop :=
  Cryptix.CertiFRI.Exec.Stark.ShardCFailJ M sys θ com v.hdr.active v.hdr.logDegrees v.hdr.stage1Commit
    v.stage2 v.quot v.β v.γ (M.ext.toModel v.acc0) (v.accs.map M.ext.toModel)

/-- Shard-wide Johnson `α` failure for a `ShardView`. -/
def ShardView.ShardAFailJ (M : StarkModel F EF K) (sys : System F D) (θ : ℝ)
    (v : ShardView F EF D K) (com : Compiled.Committed K D) : Prop :=
  Cryptix.CertiFRI.Exec.Stark.ShardAFailJ M sys θ com v.hdr.active v.hdr.logDegrees v.hdr.stage1Commit
    v.stage2 v.quot v.β v.γ (M.ext.toModel v.acc0) (v.accs.map M.ext.toModel) v.α

/-- Shard-wide Johnson `ζ` failure for a `ShardView`. -/
def ShardView.ShardZFailJ (M : StarkModel F EF K) (sys : System F D) (θ : ℝ)
    (v : ShardView F EF D K) (com : Compiled.Committed K D) : Prop :=
  Cryptix.CertiFRI.Exec.Stark.ShardZFailJ M sys θ com v.hdr.active v.hdr.logDegrees v.hdr.stage1Commit
    v.stage2 v.quot v.β v.γ (M.ext.toModel v.acc0) (v.accs.map M.ext.toModel) v.α v.ζ

/-- **Round errors for single-shard (`S = 1`) Johnson STARK + LogUp soundness**:
Johnson factor `L` on `β`, `γ`, `α`, and `ζ`, plus `εpcs` on the joint tensor PCS rounds. -/
noncomputable def roundErrJ1 [Fintype K] (M : StarkModel F EF K) (sys : System F D)
    (B : Bounds) (L : ℕ) (εpcs : ℝ) (i : ℕ) : ℝ :=
  if i = 0 then L * ((2 * itemBound sys B : ℕ) / Fintype.card K)
  else if i = 1 then L * ((2 * itemBound sys B * lenBound sys B : ℕ) / Fintype.card K)
  else if i = 2 then L * ((constraintBound sys M.extData.d - 1 : ℕ) / Fintype.card K)
  else if i = 3 then L * (zetaBound sys / Fintype.card K) + cosetBound sys / Fintype.card K
  else εpcs

/-- The Round-0 and Round-1 single-shard balance clause shared by binary and multi-arity state
functions. -/
def SingleShardBalDoomed {fslots slots width : ℕ} (M : StarkModel F EF K) (sys : System F D)
    (θ : ℝ) (msgs : List (IMsg F EF D K)) (chals : List (UTensorAns K fslots slots width))
    (pre : BatchPreamble F D) : Prop :=
  ∀ hdr, pre.headers = #[hdr] →
    (1 ≤ msgs.length →
      ∀ U : ShardTuple sys hdr.active w01 K,
        InShardBall M sys (M.baseRows (comAt msgs 0)) hdr.active hdr.logDegrees
          hdr.stage1Commit default default θ w01 U →
        ¬ Balanced (allTupleItems M sys pre hdr U) →
        (balPoly (allTupleItems M sys pre hdr U)).eval (C (tFieldAt chals 0)) ≠ 0) ∧
    (2 ≤ msgs.length →
      ∀ U : ShardTuple sys hdr.active w01 K,
        InShardBall M sys (M.baseRows (comAt msgs 0)) hdr.active hdr.logDegrees
          hdr.stage1Commit default default θ w01 U →
        ¬ Balanced (allTupleItems M sys pre hdr U) →
        ((balPoly (allTupleItems M sys pre hdr U)).eval (C (tFieldAt chals 0))).eval
          (tFieldAt chals 1) ≠ 0)

section BalHelpers

variable {fslots slots width : ℕ} {M : StarkModel F EF K} {sys : System F D} {θ : ℝ}
  {B : Bounds} {msgs : List (IMsg F EF D K)} {chals : List (UTensorAns K fslots slots width)}

omit [DecidableEq D] in
private theorem singleShardBalDoomed_append_ge_two {pre : BatchPreamble F D}
    (hm : 2 ≤ msgs.length) (hc : chals.length = msgs.length) (m : IMsg F EF D K)
    (c : UTensorAns K fslots slots width)
    (h : SingleShardBalDoomed M sys θ msgs chals pre) :
    SingleShardBalDoomed M sys θ (msgs ++ [m]) (chals ++ [c]) pre := by
  have hc0 : comAt (msgs ++ [m]) 0 = comAt msgs 0 := comAt_append_of_ltT m (by omega)
  have hf0 : tFieldAt (chals ++ [c]) 0 = tFieldAt chals 0 :=
    tFieldAt_append_of_lt chals c (by omega)
  have hf1 : tFieldAt (chals ++ [c]) 1 = tFieldAt chals 1 :=
    tFieldAt_append_of_lt chals c (by omega)
  intro hdr hhdr
  obtain ⟨h1, h2⟩ := h hdr hhdr
  rw [hc0, hf0, hf1]
  exact ⟨fun _ => h1 (by omega), fun _ => h2 (by omega)⟩

private theorem fractionLE_bal_round0 [Fintype K] (hheightOk : sys.HeightOk)
    (htwo : sys.maxLogDegree + sys.fri.logBlowup ≤ TwoAdicOps.twoAdicity (F := F))
    (hfpos : 0 < fslots) {L : ℕ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2)
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1)
    {V : Variant F EF D} (hm : msgs.length = 0) (hc : chals.length = 0) (m : IMsg F EF D K) :
    FractionLE
      (fun c : UTensorAns K fslots slots width =>
        ¬ ∀ pre, V.dec0 (rawAt (msgs ++ [m]) 0) = some pre → PreOk sys B pre →
          SingleShardBalDoomed M sys θ (msgs ++ [m]) (chals ++ [c]) pre)
      (L * ((2 * itemBound sys B : ℕ) / Fintype.card K)) := by
  obtain rfl : msgs = [] := List.eq_nil_of_length_eq_zero hm
  obtain rfl : chals = [] := List.eq_nil_of_length_eq_zero hc
  have hnone : FractionLE (fun _ : UTensorAns K fslots slots width => False)
      (L * ((2 * itemBound sys B : ℕ) / Fintype.card K)) :=
    FractionLE.false.mono_right (by positivity)
  rcases hdec : V.dec0 m.1 with _ | pre
  · refine hnone.mono_left fun c hc' => hc' fun pre' hdec' => ?_
    change V.dec0 m.1 = some pre' at hdec'; rw [hdec] at hdec'; cases hdec'
  by_cases hpre : PreOk sys B pre
  swap
  · refine hnone.mono_left fun c hc' => hc' fun pre' hdec' hpre' => ?_
    change V.dec0 m.1 = some pre' at hdec'; rw [hdec] at hdec'; cases hdec'
    exact absurd hpre' hpre
  by_cases h1 : ∃ hdr, pre.headers = #[hdr]
  · obtain ⟨hdr, hhdr⟩ := h1
    have hmem : hdr ∈ pre.headers := by rw [hhdr]; simp
    refine (fractionLE_tensorField hfpos
      (fractionLE_shardBalPoly_beta (M := M) (com := M.baseRows m.2) hheightOk htwo hθ0 hθ1 hgap
        hL hpre hmem)).mono_left fun c hc' => ?_
    by_contra hno
    refine hc' fun pre' hdec' _ hdr' hhdr' => ?_
    change V.dec0 m.1 = some pre' at hdec'; rw [hdec] at hdec'; cases hdec'
    have hheq : hdr' = hdr := by
      have := congrArg Array.toList (hhdr.symm.trans hhdr')
      simpa using this.symm
    subst hheq
    refine ⟨fun _ U hU hnb h0 => hno ⟨U, hU, hnb, ?_⟩, fun h2 => absurd h2 (by simp)⟩
    have hf0 : tFieldAt ([] ++ [c]) 0 = c.field := by
      simpa using tFieldAt_append_length ([] : List (UTensorAns K fslots slots width)) c
    rwa [hf0] at h0
  · refine hnone.mono_left fun c hc' => hc' fun pre' hdec' _ hdr hhdr => ?_
    change V.dec0 m.1 = some pre' at hdec'; rw [hdec] at hdec'; cases hdec'
    exact absurd ⟨hdr, hhdr⟩ h1

private theorem fractionLE_bal_round1 [Fintype K] (hheightOk : sys.HeightOk)
    (htwo : sys.maxLogDegree + sys.fri.logBlowup ≤ TwoAdicOps.twoAdicity (F := F))
    (hfpos : 0 < fslots) {L : ℕ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2)
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1)
    {V : Variant F EF D} (hm : msgs.length = 1) (hc : chals.length = 1) (m : IMsg F EF D K)
    (hd : ∀ pre, V.dec0 (rawAt msgs 0) = some pre → PreOk sys B pre →
      SingleShardBalDoomed M sys θ msgs chals pre) :
    FractionLE
      (fun c : UTensorAns K fslots slots width =>
        ¬ ∀ pre, V.dec0 (rawAt (msgs ++ [m]) 0) = some pre → PreOk sys B pre →
          SingleShardBalDoomed M sys θ (msgs ++ [m]) (chals ++ [c]) pre)
      (L * ((2 * itemBound sys B * lenBound sys B : ℕ) / Fintype.card K)) := by
  have hraw : rawAt (msgs ++ [m]) 0 = rawAt msgs 0 := rawAt_append_of_ltT m (by omega)
  have hcom : comAt (msgs ++ [m]) 0 = comAt msgs 0 := comAt_append_of_ltT m (by omega)
  have hf0 : ∀ c : UTensorAns K fslots slots width,
      tFieldAt (chals ++ [c]) 0 = tFieldAt chals 0 := fun c => tFieldAt_append_of_lt chals c (by omega)
  have hf1 : ∀ c : UTensorAns K fslots slots width,
      tFieldAt (chals ++ [c]) 1 = c.field := fun c => by
    have := tFieldAt_append_length chals c; rwa [hc] at this
  have hnone : FractionLE (fun _ : UTensorAns K fslots slots width => False)
      (L * ((2 * itemBound sys B * lenBound sys B : ℕ) / Fintype.card K)) :=
    FractionLE.false.mono_right (by positivity)
  rcases hdec : V.dec0 (rawAt msgs 0) with _ | pre
  · refine hnone.mono_left fun c hc' => hc' fun pre' hdec' => ?_
    rw [hraw, hdec] at hdec'; cases hdec'
  by_cases hpre : PreOk sys B pre
  swap
  · refine hnone.mono_left fun c hc' => hc' fun pre' hdec' hpre' => ?_
    rw [hraw, hdec] at hdec'; cases hdec'
    exact absurd hpre' hpre
  by_cases h1 : ∃ hdr, pre.headers = #[hdr]
  · obtain ⟨hdr, hhdr⟩ := h1
    have hmem : hdr ∈ pre.headers := by rw [hhdr]; simp
    have hβ := (hd pre hdec hpre hdr hhdr).1 (by omega)
    refine (fractionLE_tensorField hfpos
      (fractionLE_shardBalPoly_gamma (M := M) (com := M.baseRows (comAt msgs 0)) hheightOk htwo
        hθ0 hθ1 hgap hL hpre hmem hβ)).mono_left fun c hc' => ?_
    by_contra hno
    refine hc' fun pre' hdec' _ hdr' hhdr' => ?_
    rw [hraw, hdec] at hdec'; cases hdec'
    have hheq : hdr' = hdr := by
      have := congrArg Array.toList (hhdr.symm.trans hhdr')
      simpa using this.symm
    subst hheq
    rw [hcom, hf0 c, hf1 c]
    refine ⟨fun _ => hβ, fun _ U hU hnb h0 => hno ⟨U, hU, hnb, h0⟩⟩
  · refine hnone.mono_left fun c hc' => hc' fun pre' hdec' _ hdr hhdr => ?_
    rw [hraw, hdec] at hdec'; cases hdec'
    exact absurd ⟨hdr, hhdr⟩ h1

end BalHelpers

omit [DecidableEq D] in
private theorem shardView_shardCFailJ_congr {M : StarkModel F EF K} {sys : System F D} {θ : ℝ}
    {v : ShardView F EF D K} {com com' : Compiled.Committed K D} (q : D)
    (h1 : com v.hdr.stage1Commit = com' v.hdr.stage1Commit)
    (h2 : com v.stage2 = com' v.stage2)
    (h3 : ∀ root, sys.preprocessedCommit = some root → com root = com' root) :
    v.ShardCFailJ M sys θ com ↔
      ({ v with quot := q } : ShardView F EF D K).ShardCFailJ M sys θ com' :=
  shardCFailJ_congr h1 h2 h3

omit [DecidableEq D] in
private theorem shardView_shardAFailJ_congr {M : StarkModel F EF K} {sys : System F D} {θ : ℝ}
    {v : ShardView F EF D K} {com com' : Compiled.Committed K D} (q : D) (ζ : K)
    (h1 : com v.hdr.stage1Commit = com' v.hdr.stage1Commit)
    (h2 : com v.stage2 = com' v.stage2)
    (h3 : ∀ root, sys.preprocessedCommit = some root → com root = com' root) :
    v.ShardAFailJ M sys θ com ↔
      ({ v with quot := q, ζ := ζ } : ShardView F EF D K).ShardAFailJ M sys θ com' :=
  shardAFailJ_congr h1 h2 h3

end SharedJ1

/-! ## 2. Binary-arity single-shard Johnson + LogUp state function (`sdoomedTensorJ1L`) -/

section BinaryJ1

variable {fslots slots width : ℕ}

/-- The joint-agreement tensor PCS of a shard is in its doomed state at agreement `θ`. -/
def PcsDoomedTensorJointJ {M : StarkModel F EF K} {sys : System F D} (θ : ℝ)
    (msgs : List (IMsg F EF D K)) (chals : List (UTensorAns K fslots slots width))
    {v : ShardView F EF D K} (hs : SupportedJ M sys v) : Prop :=
  grindDoomed (powBits sys.fri (v.shape M sys))
    (PcsRbr.doomedTensorJoint hs.sup.params.ldt hs.sup.params.shift
      (starkTensorCoord M sys hs.sup) θ hs.sup.params.queries)
    (min (msgs.length - 4) (hs.sup.params.rounds + 2))
    (pcsTTensor msgs chals hs.sup (min (msgs.length - 4) (hs.sup.params.rounds + 2)))

/-- The shard-constraint part of the binary single-shard Johnson state function. -/
def shardDoomedTensorJointJ {M : StarkModel F EF K} {sys : System F D} (θ : ℝ)
    (msgs : List (IMsg F EF D K)) (chals : List (UTensorAns K fslots slots width))
    {v : ShardView F EF D K} (hs : SupportedJ M sys v) : Prop :=
  v.ShardCFailJ M sys θ (M.baseRows (comOf sys v msgs)) →
    (msgs.length = 3 → v.ShardAFailJ M sys θ (M.baseRows (comOf sys v msgs))) ∧
    (4 ≤ msgs.length → (v.ShardZFailJ M sys θ (M.baseRows (comOf sys v msgs)) ∧ v.Off M sys) ∧
      (5 ≤ msgs.length → v.Check M sys (valuesOf msgs) → PcsDoomedTensorJointJ θ msgs chals hs))

/-- `shardDoomedTensorJointJ` with the shape check `shapeOkWith qlog`. -/
def shardDoomedTensorJointJWith (qlog : Stark.Circuit F → ℕ) {M : StarkModel F EF K} {sys : System F D} (θ : ℝ)
    (msgs : List (IMsg F EF D K)) (chals : List (UTensorAns K fslots slots width))
    {v : ShardView F EF D K} (hs : SupportedJ M sys v) : Prop :=
  v.ShardCFailJ M sys θ (M.baseRows (comOf sys v msgs)) →
    (msgs.length = 3 → v.ShardAFailJ M sys θ (M.baseRows (comOf sys v msgs))) ∧
    (4 ≤ msgs.length → (v.ShardZFailJ M sys θ (M.baseRows (comOf sys v msgs)) ∧ v.Off M sys) ∧
      (5 ≤ msgs.length → v.CheckWith (qlog := qlog) M sys (valuesOf msgs) → PcsDoomedTensorJointJ θ msgs chals hs))

/-- **Binary single-shard (`S = 1`) Johnson STARK + LogUp state function.** -/
def sdoomedTensorJ1L (M : StarkModel F EF K) (sys : System F D) (V : Variant F EF D) (θ : ℝ)
    (B : Bounds) (msgs : List (IMsg F EF D K))
    (chals : List (UTensorAns K fslots slots width)) : Prop :=
  ∀ pre, V.dec0 (rawAt msgs 0) = some pre → PreOk sys B pre →
    SingleShardBalDoomed M sys θ msgs chals pre ∧
    (3 ≤ msgs.length → ∀ hdr, pre.headers[V.shard (rawAt msgs 2)]? = some hdr →
      ∀ hs : SupportedJ M sys (tViewOf M msgs chals hdr), shardDoomedTensorJointJ θ msgs chals hs)

/-- `sdoomedTensorJ1L` with the shape check `shapeOkWith qlog`. -/
def sdoomedTensorJ1LWith (qlog : Stark.Circuit F → ℕ) (M : StarkModel F EF K) (sys : System F D) (V : Variant F EF D) (θ : ℝ)
    (B : Bounds) (msgs : List (IMsg F EF D K))
    (chals : List (UTensorAns K fslots slots width)) : Prop :=
  ∀ pre, V.dec0 (rawAt msgs 0) = some pre → PreOk sys B pre →
    SingleShardBalDoomed M sys θ msgs chals pre ∧
    (3 ≤ msgs.length → ∀ hdr, pre.headers[V.shard (rawAt msgs 2)]? = some hdr →
      ∀ hs : SupportedJ M sys (tViewOf M msgs chals hdr), shardDoomedTensorJointJWith (qlog := qlog) θ msgs chals hs)

variable {M : StarkModel F EF K} {sys : System F D} {V : Variant F EF D} {θ : ℝ} {B : Bounds}
  {msgs : List (IMsg F EF D K)} {chals : List (UTensorAns K fslots slots width)}

private theorem pcsDoomedTensorJointJ_iff {v : ShardView F EF D K} {hs : SupportedJ M sys v}
    {n : ℕ} (hn : min (msgs.length - 4) (hs.sup.params.rounds + 2) = n) :
    PcsDoomedTensorJointJ θ msgs chals hs ↔
      grindDoomed (powBits sys.fri (v.shape M sys))
        (PcsRbr.doomedTensorJoint hs.sup.params.ldt hs.sup.params.shift
          (starkTensorCoord M sys hs.sup) θ hs.sup.params.queries) n
        (pcsTTensor msgs chals hs.sup n) := by
  subst hn; rfl

/-- `shardDoomedTensorJointJ_three`, for the shape check with any quotient-domain bound `qlog` (`Stark.shapeOkWith`). -/
private theorem shardDoomedTensorJointJ_threeWith {qlog : Stark.Circuit F → ℕ} {v : ShardView F EF D K} {hs : SupportedJ M sys v}
    (hm : msgs.length = 3) :
    shardDoomedTensorJointJWith (qlog := qlog) θ msgs chals hs ↔
      (v.ShardCFailJ M sys θ (M.baseRows (comOf sys v msgs)) →
        v.ShardAFailJ M sys θ (M.baseRows (comOf sys v msgs))) := by
  unfold shardDoomedTensorJointJWith
  exact ⟨fun h hcf => (h hcf).1 hm,
    fun h hcf => ⟨fun _ => h hcf, fun h4 => absurd h4 (by omega)⟩⟩

private theorem shardDoomedTensorJointJ_three {v : ShardView F EF D K} {hs : SupportedJ M sys v}
    (hm : msgs.length = 3) :
    shardDoomedTensorJointJ θ msgs chals hs ↔
      (v.ShardCFailJ M sys θ (M.baseRows (comOf sys v msgs)) →
        v.ShardAFailJ M sys θ (M.baseRows (comOf sys v msgs))) :=
  shardDoomedTensorJointJ_threeWith (qlog := Stark.quotientLog) (hm := hm)

/-- `shardDoomedTensorJointJ_four`, for the shape check with any quotient-domain bound `qlog` (`Stark.shapeOkWith`). -/
private theorem shardDoomedTensorJointJ_fourWith {qlog : Stark.Circuit F → ℕ} {v : ShardView F EF D K} {hs : SupportedJ M sys v}
    (hm : msgs.length = 4) :
    shardDoomedTensorJointJWith (qlog := qlog) θ msgs chals hs ↔
      (v.ShardCFailJ M sys θ (M.baseRows (comOf sys v msgs)) →
        v.ShardZFailJ M sys θ (M.baseRows (comOf sys v msgs)) ∧ v.Off M sys) := by
  unfold shardDoomedTensorJointJWith
  exact ⟨fun h hcf => ((h hcf).2 (by omega)).1,
    fun h hcf => ⟨fun h3 => absurd h3 (by omega),
      fun _ => ⟨h hcf, fun h5 => absurd h5 (by omega)⟩⟩⟩

private theorem shardDoomedTensorJointJ_four {v : ShardView F EF D K} {hs : SupportedJ M sys v}
    (hm : msgs.length = 4) :
    shardDoomedTensorJointJ θ msgs chals hs ↔
      (v.ShardCFailJ M sys θ (M.baseRows (comOf sys v msgs)) →
        v.ShardZFailJ M sys θ (M.baseRows (comOf sys v msgs)) ∧ v.Off M sys) :=
  shardDoomedTensorJointJ_fourWith (qlog := Stark.quotientLog) (hm := hm)

/-- `shardDoomedTensorJointJ_of_five_le`, for the shape check with any quotient-domain bound `qlog` (`Stark.shapeOkWith`). -/
private theorem shardDoomedTensorJointJ_of_five_leWith {qlog : Stark.Circuit F → ℕ} {v : ShardView F EF D K}
    {hs : SupportedJ M sys v} (hm : 5 ≤ msgs.length) :
    shardDoomedTensorJointJWith (qlog := qlog) θ msgs chals hs ↔
      (v.ShardCFailJ M sys θ (M.baseRows (comOf sys v msgs)) →
        (v.ShardZFailJ M sys θ (M.baseRows (comOf sys v msgs)) ∧ v.Off M sys) ∧
          (v.CheckWith (qlog := qlog) M sys (valuesOf msgs) → PcsDoomedTensorJointJ θ msgs chals hs)) := by
  unfold shardDoomedTensorJointJWith
  exact ⟨fun h hcf => ⟨((h hcf).2 (by omega)).1, ((h hcf).2 (by omega)).2 hm⟩,
    fun h hcf => ⟨fun h3 => absurd h3 (by omega), fun _ => ⟨(h hcf).1, fun _ => (h hcf).2⟩⟩⟩

private theorem shardDoomedTensorJointJ_of_five_le {v : ShardView F EF D K}
    {hs : SupportedJ M sys v} (hm : 5 ≤ msgs.length) :
    shardDoomedTensorJointJ θ msgs chals hs ↔
      (v.ShardCFailJ M sys θ (M.baseRows (comOf sys v msgs)) →
        (v.ShardZFailJ M sys θ (M.baseRows (comOf sys v msgs)) ∧ v.Off M sys) ∧
          (v.Check M sys (valuesOf msgs) → PcsDoomedTensorJointJ θ msgs chals hs)) :=
  shardDoomedTensorJointJ_of_five_leWith (qlog := Stark.quotientLog) (hm := hm)

/-- `fractionLE_of_shardJ1`, for the shape check with any quotient-domain bound `qlog` (`Stark.shapeOkWith`). -/
private theorem fractionLE_of_shardJ1With {qlog : Stark.Circuit F → ℕ} [Fintype K] {ε : ℝ} (h0 : 0 ≤ ε) (hm : 2 ≤ msgs.length)
    (hc : chals.length = msgs.length) (m : IMsg F EF D K)
    (hd : sdoomedTensorJ1LWith (qlog := qlog) M sys V θ B msgs chals)
    (h : ∀ pre, V.dec0 (rawAt msgs 0) = some pre → PreOk sys B pre →
      ∀ hdr, pre.headers[V.shard (rawAt (msgs ++ [m]) 2)]? = some hdr →
        FractionLE
          (fun c : UTensorAns K fslots slots width =>
            ¬ ∀ hs : SupportedJ M sys (tViewOf M (msgs ++ [m]) (chals ++ [c]) hdr),
              shardDoomedTensorJointJWith (qlog := qlog) θ (msgs ++ [m]) (chals ++ [c]) hs) ε) :
    FractionLE
      (fun c : UTensorAns K fslots slots width =>
        ¬ sdoomedTensorJ1LWith (qlog := qlog) M sys V θ B (msgs ++ [m]) (chals ++ [c])) ε := by
  have hraw : rawAt (msgs ++ [m]) 0 = rawAt msgs 0 := rawAt_append_of_ltT m (by omega)
  have hnone : FractionLE (fun _ : UTensorAns K fslots slots width => False) ε :=
    FractionLE.false.mono_right h0
  rcases hdec : V.dec0 (rawAt msgs 0) with _ | pre
  · refine hnone.mono_left fun c hc' => hc' fun pre' hdec' => ?_
    rw [hraw, hdec] at hdec'; cases hdec'
  by_cases hpre : PreOk sys B pre
  swap
  · refine hnone.mono_left fun c hc' => hc' fun pre' hdec' hpre' => ?_
    rw [hraw, hdec] at hdec'; cases hdec'
    exact absurd hpre' hpre
  have hbal : ∀ c : UTensorAns K fslots slots width,
      SingleShardBalDoomed M sys θ (msgs ++ [m]) (chals ++ [c]) pre := fun c =>
    singleShardBalDoomed_append_ge_two hm hc m c (hd pre hdec hpre).1
  rcases hh : pre.headers[V.shard (rawAt (msgs ++ [m]) 2)]? with _ | hdr
  · refine hnone.mono_left fun c hc' => hc' fun pre' hdec' _ => ?_
    rw [hraw, hdec] at hdec'; cases hdec'
    refine ⟨hbal c, fun _ hdr' hh' => ?_⟩
    rw [hh] at hh'; cases hh'
  · refine (h pre hdec hpre hdr hh).mono_left fun c hc' hgood => hc' fun pre' hdec' _ => ?_
    rw [hraw, hdec] at hdec'; cases hdec'
    refine ⟨hbal c, fun _ hdr' hh' => ?_⟩
    rw [hh] at hh'; cases hh'
    exact hgood

private theorem fractionLE_of_shardJ1 [Fintype K] {ε : ℝ} (h0 : 0 ≤ ε) (hm : 2 ≤ msgs.length)
    (hc : chals.length = msgs.length) (m : IMsg F EF D K)
    (hd : sdoomedTensorJ1L M sys V θ B msgs chals)
    (h : ∀ pre, V.dec0 (rawAt msgs 0) = some pre → PreOk sys B pre →
      ∀ hdr, pre.headers[V.shard (rawAt (msgs ++ [m]) 2)]? = some hdr →
        FractionLE
          (fun c : UTensorAns K fslots slots width =>
            ¬ ∀ hs : SupportedJ M sys (tViewOf M (msgs ++ [m]) (chals ++ [c]) hdr),
              shardDoomedTensorJointJ θ (msgs ++ [m]) (chals ++ [c]) hs) ε) :
    FractionLE
      (fun c : UTensorAns K fslots slots width =>
        ¬ sdoomedTensorJ1L M sys V θ B (msgs ++ [m]) (chals ++ [c])) ε :=
  fractionLE_of_shardJ1With (qlog := Stark.quotientLog) (h0 := h0) (hm := hm) (hc := hc) (m := m) (hd := hd) (h := h)

/-- `fractionLE_alpha_roundJ1`, for the shape check with any quotient-domain bound `qlog` (`Stark.shapeOkWith`). -/
private theorem fractionLE_alpha_roundJ1With {qlog : Stark.Circuit F → ℕ} [Fintype K] (hfpos : 0 < fslots) {L : ℕ}
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2)
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1)
    {v : ShardView F EF D K} (hact : v.hdr.active.size ≤ sys.circuits.size)
    (hm : msgs.length = 3) :
    FractionLE
      (fun c : UTensorAns K fslots slots width =>
        ¬ ∀ hs : SupportedJ M sys { v with α := c.field },
          shardDoomedTensorJointJWith (qlog := qlog) θ msgs (chals ++ [c]) hs)
      (L * ((constraintBound sys M.extData.d - 1 : ℕ) / Fintype.card K)) := by
  have hnone : FractionLE (fun _ : UTensorAns K fslots slots width => False)
      (L * ((constraintBound sys M.extData.d - 1 : ℕ) / Fintype.card K)) :=
    FractionLE.false.mono_right (by positivity)
  by_cases htwo : logMaxHeight sys.fri.logBlowup (v.shape M sys) ≤ TwoAdicOps.twoAdicity (F := F)
  swap
  · exact hnone.mono_left fun c hc => hc fun hs => absurd hs.sup.two htwo
  by_cases hCF : v.ShardCFailJ M sys θ (M.baseRows (comOf sys v msgs))
  · refine (fractionLE_tensorField hfpos
      (fractionLE_shardAlphaFailJ hθ0 hθ1 hgap hL htwo hact hCF)).mono_left
      fun c hc hAF => hc fun hs => ?_
    exact ((shardDoomedTensorJointJ_threeWith (qlog := qlog)) hm).mpr fun _ => hAF
  · exact hnone.mono_left fun c hc => hc fun hs =>
      ((shardDoomedTensorJointJ_threeWith (qlog := qlog)) hm).mpr fun hcf => absurd hcf hCF

private theorem fractionLE_alpha_roundJ1 [Fintype K] (hfpos : 0 < fslots) {L : ℕ}
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2)
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1)
    {v : ShardView F EF D K} (hact : v.hdr.active.size ≤ sys.circuits.size)
    (hm : msgs.length = 3) :
    FractionLE
      (fun c : UTensorAns K fslots slots width =>
        ¬ ∀ hs : SupportedJ M sys { v with α := c.field },
          shardDoomedTensorJointJ θ msgs (chals ++ [c]) hs)
      (L * ((constraintBound sys M.extData.d - 1 : ℕ) / Fintype.card K)) :=
  fractionLE_alpha_roundJ1With (qlog := Stark.quotientLog) (hfpos := hfpos) (hθ0 := hθ0) (hθ1 := hθ1) (hgap := hgap) (hL := hL) (hact := hact) (hm := hm)

/-- `fractionLE_zeta_roundJ1`, for the shape check with any quotient-domain bound `qlog` (`Stark.shapeOkWith`). -/
private theorem fractionLE_zeta_roundJ1With {qlog : Stark.Circuit F → ℕ} [Fintype K] (hfpos : 0 < fslots) {L : ℕ}
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2)
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1)
    {v : ShardView F EF D K} (hact : v.hdr.active.size ≤ sys.circuits.size)
    (hdeg : ∀ pos, v.hdr.logDegrees.getD pos 0 ≤ sys.maxLogDegree) (hm : msgs.length = 3)
    (m : IMsg F EF D K) (q : D)
    (hd : ∀ hs : SupportedJ M sys v, shardDoomedTensorJointJWith (qlog := qlog) θ msgs chals hs) :
    FractionLE
      (fun c : UTensorAns K fslots slots width =>
        ¬ ∀ hs : SupportedJ M sys { v with quot := q, ζ := c.field },
          shardDoomedTensorJointJWith (qlog := qlog) θ (msgs ++ [m]) (chals ++ [c]) hs)
      (L * (zetaBound sys / Fintype.card K) + cosetBound sys / Fintype.card K) := by
  have hnone : FractionLE (fun _ : UTensorAns K fslots slots width => False)
      (L * (zetaBound sys / Fintype.card K) + cosetBound sys / Fintype.card K) :=
    FractionLE.false.mono_right (by positivity)
  have hlen : (msgs ++ [m]).length = 4 := by rw [List.length_append, hm, List.length_singleton]
  have h1 := baseRows_comOf_appendT M sys v (le_of_eq hm.symm) m (.inl rfl)
  have h2 := baseRows_comOf_appendT M sys v (le_of_eq hm.symm) m (.inr (.inr rfl))
  have h3 : ∀ root, sys.preprocessedCommit = some root →
      M.baseRows (comOf sys v (msgs ++ [m])) root = M.baseRows (comOf sys v msgs) root :=
    fun root hroot => baseRows_comOf_appendT M sys v (le_of_eq hm.symm) m (.inr (.inl hroot))
  by_cases hsup : SupportedJ M sys v
  swap
  · exact hnone.mono_left fun c hc => hc fun hs =>
      absurd (supportedJ_congr (v' := v) (v := { v with quot := q, ζ := c.field }) rfl hs) hsup
  by_cases hCF : v.ShardCFailJ M sys θ (M.baseRows (comOf sys v msgs))
  swap
  · refine hnone.mono_left fun c hc => hc fun hs => ?_
    refine ((shardDoomedTensorJointJ_fourWith (qlog := qlog)) hlen).mpr fun hcf => ?_
    exact absurd ((shardView_shardCFailJ_congr (θ := θ) (v := v) q h1.symm h2.symm
      fun root hroot => (h3 root hroot).symm).mpr hcf) hCF
  have hAF0 := ((shardDoomedTensorJointJ_threeWith (qlog := qlog)) hm).mp (hd hsup) hCF
  have htwo := hsup.sup.two
  refine ((fractionLE_tensorField hfpos
    ((fractionLE_shardZetaFailJ (com := M.baseRows (comOf sys v (msgs ++ [m]))) (quot := q)
      (α := v.α) hθ0 hθ1 hgap hL htwo hact hdeg
      ((shardView_shardAFailJ_congr (v := v) q v.ζ h1.symm h2.symm
        fun root hroot => (h3 root hroot).symm).mp hAF0)).or
    (fractionLE_offCosets hsup.sup.active hsup.sup.height hsup.sup.two))).mono_left
    fun c hc => ?_).mono_right (le_of_eq rfl)
  by_contra hno
  rw [not_or, not_not, not_not] at hno
  exact hc fun hs => ((shardDoomedTensorJointJ_fourWith (qlog := qlog)) hlen).mpr fun _ => hno

private theorem fractionLE_zeta_roundJ1 [Fintype K] (hfpos : 0 < fslots) {L : ℕ}
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2)
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1)
    {v : ShardView F EF D K} (hact : v.hdr.active.size ≤ sys.circuits.size)
    (hdeg : ∀ pos, v.hdr.logDegrees.getD pos 0 ≤ sys.maxLogDegree) (hm : msgs.length = 3)
    (m : IMsg F EF D K) (q : D)
    (hd : ∀ hs : SupportedJ M sys v, shardDoomedTensorJointJ θ msgs chals hs) :
    FractionLE
      (fun c : UTensorAns K fslots slots width =>
        ¬ ∀ hs : SupportedJ M sys { v with quot := q, ζ := c.field },
          shardDoomedTensorJointJ θ (msgs ++ [m]) (chals ++ [c]) hs)
      (L * (zetaBound sys / Fintype.card K) + cosetBound sys / Fintype.card K) :=
  fractionLE_zeta_roundJ1With (qlog := Stark.quotientLog) (hfpos := hfpos) (hθ0 := hθ0) (hθ1 := hθ1) (hgap := hgap) (hL := hL) (hact := hact) (hdeg := hdeg) (hm := hm) (m := m) (q := q) (hd := hd)

/-- `fractionLE_pcs_roundJ1`, for the shape check with any quotient-domain bound `qlog` (`Stark.shapeOkWith`). -/
private theorem fractionLE_pcs_roundJ1With {qlog : Stark.Circuit F → ℕ} [Fintype K] {εpcs : ℝ} (hεpcs : 0 ≤ εpcs)
    (hfslots : fslotsBound sys M.extData.d ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (hcommit : sys.fri.commitPowBits ≤ width)
    (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : TwoAdicOps.twoAdicity (F := F) ≤ width) {v : ShardView F EF D K}
    (hs : SupportedJ M sys v)
    (hpcs : RbrSound (hs.sup.params.rounds + 2)
      (grindDoomed (powBits sys.fri (v.shape M sys))
        (PcsRbr.doomedTensorJoint hs.sup.params.ldt hs.sup.params.shift
          (starkTensorCoord M sys hs.sup) θ hs.sup.params.queries))
      fun _ => εpcs)
    (hm : 4 ≤ msgs.length) (hc : chals.length = msgs.length) (m : IMsg F EF D K)
    (hd : shardDoomedTensorJointJWith (qlog := qlog) θ msgs chals hs) :
    FractionLE
      (fun c : UTensorAns K fslots slots width =>
        ¬ shardDoomedTensorJointJWith (qlog := qlog) θ (msgs ++ [m]) (chals ++ [c]) hs) εpcs := by
  have hnone : FractionLE (fun _ : UTensorAns K fslots slots width => False) εpcs :=
    FractionLE.false.mono_right hεpcs
  have hlen : (msgs ++ [m]).length = msgs.length + 1 := by
    rw [List.length_append, List.length_singleton]
  have hcom : comOf sys v (msgs ++ [m]) = comOf sys v msgs := comOf_appendT sys v hm m
  by_cases hCF : v.ShardCFailJ M sys θ (M.baseRows (comOf sys v msgs))
  swap
  · refine hnone.mono_left fun c hc' => hc' fun hcf => ?_
    rw [hcom] at hcf; exact absurd hcf hCF
  obtain ⟨hZF, hP⟩ := (hd hCF).2 hm
  have hZF' : v.ShardZFailJ M sys θ (M.baseRows (comOf sys v (msgs ++ [m]))) ∧ v.Off M sys := by
    rw [hcom]; exact hZF
  by_cases hCk : v.CheckWith (qlog := qlog) M sys (valuesOf (msgs ++ [m]))
  swap
  · exact hnone.mono_left fun c hc' => hc' (((shardDoomedTensorJointJ_of_five_leWith (qlog := qlog)) (by omega)).mpr
      fun _ => ⟨hZF', fun hck => absurd hck hCk⟩)
  rcases Nat.lt_or_ge (msgs.length - 4) (hs.sup.params.rounds + 2) with hj | hj
  · obtain ⟨j, hj'⟩ : ∃ j, msgs.length = 4 + j := ⟨msgs.length - 4, by omega⟩
    have hdoom : grindDoomed (powBits sys.fri (v.shape M sys))
        (PcsRbr.doomedTensorJoint hs.sup.params.ldt hs.sup.params.shift
          (starkTensorCoord M sys hs.sup) θ hs.sup.params.queries) j
        (pcsTTensor msgs chals hs.sup j) := by
      rcases Nat.eq_zero_or_pos j with rfl | hpos
      · exact grindDoomed_nil (doomedTensorJoint_zero _ _ _ _ _ _)
      · have h5 : 5 ≤ msgs.length := by omega
        rw [valuesOf_appendT h5 m] at hCk
        exact (pcsDoomedTensorJointJ_iff (by omega)).mp (hP h5 hCk)
    have hbits : powBits sys.fri (v.shape M sys) j ≤ width := by
      unfold powBits; split_ifs <;> omega
    have hfslots_v : tensorNumChallenges (maxWidth (v.shape M sys)) +
        tensorNumChallenges (maxOpeningsPerHeight sys.fri.logBlowup (v.shape M sys)) ≤ fslots :=
      (tensorNumChallenges_starkShape_le_fslotsBound sys M.extData.d hs.sup.active.le
        v.hdr.logDegrees).trans hfslots
    have hfpos : 0 < fslots := lt_of_lt_of_le (pos_fslotsBound sys M.extData.d) hfslots
    have hbound := fractionLE_pcsChalTensor (fslots := fslots) (slots := slots) (width := width)
      hs.sup.params (maxWidth (v.shape M sys))
      (maxOpeningsPerHeight sys.fri.logBlowup (v.shape M sys))
      (powBits sys.fri (v.shape M sys)) j hfslots_v hfpos hslots hbits (hs.sup.two.trans hwidth)
      (hpcs j (by omega) (pcsTTensor msgs chals hs.sup j) (pcsMsg (msgs ++ [m]) hs.sup j) hdoom)
    refine hbound.mono_left fun c hc' hgd => hc' ?_
    refine ((shardDoomedTensorJointJ_of_five_leWith (qlog := qlog)) (by omega)).mpr fun _ => ⟨hZF', fun _ => ?_⟩
    refine (pcsDoomedTensorJointJ_iff (n := j + 1) (by omega)).mpr ?_
    rw [pcsTTensor_append_succ hs.sup m c hj' (hc.trans hj')]
    exact hgd
  · have h5 : 5 ≤ msgs.length := by omega
    refine hnone.mono_left fun c hc' => hc' ?_
    refine ((shardDoomedTensorJointJ_of_five_leWith (qlog := qlog)) (by omega)).mpr fun _ => ⟨hZF', fun hck => ?_⟩
    rw [valuesOf_appendT h5 m] at hck
    refine (pcsDoomedTensorJointJ_iff (n := hs.sup.params.rounds + 2) (by omega)).mpr ?_
    rw [pcsTTensor_append hs.sup m c (hs.sup.params.rounds + 2) (by omega) (by omega)]
    exact (pcsDoomedTensorJointJ_iff (by omega)).mp (hP h5 hck)

private theorem fractionLE_pcs_roundJ1 [Fintype K] {εpcs : ℝ} (hεpcs : 0 ≤ εpcs)
    (hfslots : fslotsBound sys M.extData.d ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (hcommit : sys.fri.commitPowBits ≤ width)
    (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : TwoAdicOps.twoAdicity (F := F) ≤ width) {v : ShardView F EF D K}
    (hs : SupportedJ M sys v)
    (hpcs : RbrSound (hs.sup.params.rounds + 2)
      (grindDoomed (powBits sys.fri (v.shape M sys))
        (PcsRbr.doomedTensorJoint hs.sup.params.ldt hs.sup.params.shift
          (starkTensorCoord M sys hs.sup) θ hs.sup.params.queries))
      fun _ => εpcs)
    (hm : 4 ≤ msgs.length) (hc : chals.length = msgs.length) (m : IMsg F EF D K)
    (hd : shardDoomedTensorJointJ θ msgs chals hs) :
    FractionLE
      (fun c : UTensorAns K fslots slots width =>
        ¬ shardDoomedTensorJointJ θ (msgs ++ [m]) (chals ++ [c]) hs) εpcs :=
  fractionLE_pcs_roundJ1With (qlog := Stark.quotientLog) (hεpcs := hεpcs) (hfslots := hfslots) (hslots := hslots) (hcommit := hcommit) (hquery := hquery) (hwidth := hwidth) (hs := hs) (hpcs := hpcs) (hm := hm) (hc := hc) (m := m) (hd := hd)

/-- `fractionLE_sdoomedTensorJ1L`, for the shape check with any quotient-domain bound `qlog` (`Stark.shapeOkWith`). -/
theorem fractionLE_sdoomedTensorJ1LWith {qlog : Stark.Circuit F → ℕ} [Fintype K] (hheightOk : sys.HeightOk)
    (htwo : sys.maxLogDegree + sys.fri.logBlowup ≤ TwoAdicOps.twoAdicity (F := F))
    {L : ℕ} {εpcs : ℝ} (hεpcs : 0 ≤ εpcs) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2)
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1)
    (hfslots : fslotsBound sys M.extData.d ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (hcommit : sys.fri.commitPowBits ≤ width)
    (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : TwoAdicOps.twoAdicity (F := F) ≤ width)
    (hpcs : ∀ (v : ShardView F EF D K) (hs : SupportedJ M sys v),
      RbrSound (hs.sup.params.rounds + 2)
        (grindDoomed (powBits sys.fri (v.shape M sys))
          (PcsRbr.doomedTensorJoint hs.sup.params.ldt hs.sup.params.shift
            (starkTensorCoord M sys hs.sup) θ hs.sup.params.queries))
        fun _ => εpcs)
    (hlen : chals.length = msgs.length) (m : IMsg F EF D K)
    (hd : sdoomedTensorJ1LWith (qlog := qlog) M sys V θ B msgs chals) :
    FractionLE
      (fun c : UTensorAns K fslots slots width =>
        ¬ sdoomedTensorJ1LWith (qlog := qlog) M sys V θ B (msgs ++ [m]) (chals ++ [c]))
      (roundErrJ1 M sys B L εpcs msgs.length) := by
  have hfpos : 0 < fslots := lt_of_lt_of_le (pos_fslotsBound sys M.extData.d) hfslots
  unfold roundErrJ1
  split_ifs with h0 h1 h2 h3
  · refine (fractionLE_bal_round0 (V := V) hheightOk htwo hfpos hθ0 hθ1 hgap hL h0
      (hlen.trans h0) m).mono_left fun c hc hgood => hc fun pre hdec hpre =>
      ⟨hgood pre hdec hpre, fun h3' => absurd h3' (by rw [List.length_append, h0]; simp)⟩
  · refine (fractionLE_bal_round1 (V := V) hheightOk htwo hfpos hθ0 hθ1 hgap hL h1
      (hlen.trans h1) m (fun pre hdec hpre => (hd pre hdec hpre).1)).mono_left
      fun c hc hgood => hc fun pre hdec hpre =>
      ⟨hgood pre hdec hpre, fun h3' => absurd h3' (by rw [List.length_append, h1]; simp)⟩
  · refine (fractionLE_of_shardJ1With (qlog := qlog)) (by positivity) (by omega) hlen m hd
      fun pre hdec hpre hdr hh => ?_
    have hok := hpre.header hdr (Array.mem_of_getElem? hh)
    refine (fractionLE_alpha_roundJ1With (qlog := qlog) (θ := θ) (msgs := msgs ++ [m]) (chals := chals) hfpos
      hθ0 hθ1 hgap hL (v := tViewOf M (msgs ++ [m]) chals hdr) hok.active.le
      (by rw [List.length_append, h2, List.length_singleton])).mono_left
      fun c hc hgood => hc ?_
    rw [tViewOf_append_two hdr (hlen.trans h2) c]
    exact hgood
  · refine (fractionLE_of_shardJ1With (qlog := qlog)) (by positivity) (by omega) hlen m hd
      fun pre hdec hpre hdr hh => ?_
    rw [rawAt_append_of_ltT m (by omega)] at hh
    have hok := hpre.header hdr (Array.mem_of_getElem? hh)
    refine ((fractionLE_zeta_roundJ1With (qlog := qlog)) hfpos hθ0 hθ1 hgap hL (v := tViewOf M msgs chals hdr)
      hok.active.le hok.logDegree_le h3 m ((digestsIn m.1).getD 0 default)
      ((hd pre hdec hpre).2 (by omega) hdr hh)).mono_left fun c hc hgood => hc ?_
    rw [tViewOf_append_three hdr h3 (hlen.trans h3) m c]
    exact hgood
  · have h4 : 4 ≤ msgs.length := by omega
    refine (fractionLE_of_shardJ1With (qlog := qlog)) hεpcs (by omega) hlen m hd fun pre hdec hpre hdr hh => ?_
    rw [rawAt_append_of_ltT m (by omega)] at hh
    have hv := fun c : UTensorAns K fslots slots width =>
      tViewOf_append (M := M) (chals := chals) hdr h4 (by omega) m c
    by_cases hsup : SupportedJ M sys (tViewOf M msgs chals hdr)
    · refine ((fractionLE_pcs_roundJ1With (qlog := qlog)) hεpcs hfslots hslots hcommit hquery hwidth hsup
        (hpcs _ hsup) h4 hlen m ((hd pre hdec hpre).2 (by omega) hdr hh hsup)).mono_left
        fun c hc hgood => hc ?_
      rw [hv c]
      exact fun _ => hgood
    · refine (FractionLE.false.mono_right hεpcs).mono_left fun c hc => hc ?_
      rw [hv c]
      exact fun hs => absurd hs hsup

/-- **One round of `sdoomedTensorJ1L` (binary single-shard Johnson STARK + LogUp).** -/
theorem fractionLE_sdoomedTensorJ1L [Fintype K] (hheightOk : sys.HeightOk)
    (htwo : sys.maxLogDegree + sys.fri.logBlowup ≤ TwoAdicOps.twoAdicity (F := F))
    {L : ℕ} {εpcs : ℝ} (hεpcs : 0 ≤ εpcs) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2)
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1)
    (hfslots : fslotsBound sys M.extData.d ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (hcommit : sys.fri.commitPowBits ≤ width)
    (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : TwoAdicOps.twoAdicity (F := F) ≤ width)
    (hpcs : ∀ (v : ShardView F EF D K) (hs : SupportedJ M sys v),
      RbrSound (hs.sup.params.rounds + 2)
        (grindDoomed (powBits sys.fri (v.shape M sys))
          (PcsRbr.doomedTensorJoint hs.sup.params.ldt hs.sup.params.shift
            (starkTensorCoord M sys hs.sup) θ hs.sup.params.queries))
        fun _ => εpcs)
    (hlen : chals.length = msgs.length) (m : IMsg F EF D K)
    (hd : sdoomedTensorJ1L M sys V θ B msgs chals) :
    FractionLE
      (fun c : UTensorAns K fslots slots width =>
        ¬ sdoomedTensorJ1L M sys V θ B (msgs ++ [m]) (chals ++ [c]))
      (roundErrJ1 M sys B L εpcs msgs.length) :=
  fractionLE_sdoomedTensorJ1LWith (qlog := Stark.quotientLog) (hheightOk := hheightOk) (htwo := htwo) (hεpcs := hεpcs) (hθ0 := hθ0) (hθ1 := hθ1) (hgap := hgap) (hL := hL) (hfslots := hfslots) (hslots := hslots) (hcommit := hcommit) (hquery := hquery) (hwidth := hwidth) (hpcs := hpcs) (hlen := hlen) (m := m) (hd := hd)

/-- `sdoomedTensorJ1L_nil`, for the shape check with any quotient-domain bound `qlog` (`Stark.shapeOkWith`). -/
theorem sdoomedTensorJ1L_nilWith {qlog : Stark.Circuit F → ℕ} :
    sdoomedTensorJ1LWith (qlog := qlog) (fslots := fslots) (slots := slots) (width := width) M sys V θ B [] [] :=
  fun _ _ _ => ⟨fun _ _ => ⟨fun h => absurd h (by simp), fun h => absurd h (by simp)⟩,
    fun h => absurd h (by simp)⟩

/-- The empty transcript is doomed for `sdoomedTensorJ1L`. -/
theorem sdoomedTensorJ1L_nil :
    sdoomedTensorJ1L (fslots := fslots) (slots := slots) (width := width) M sys V θ B [] [] :=
  sdoomedTensorJ1L_nilWith (qlog := Stark.quotientLog)

omit [Field K] [DecidableEq K] [Inhabited D] [DecidableEq D] in
private theorem map_commitment_openingClaimsJ1 (v : ShardView F EF D K)
    (proof : Proof F EF D Unit Unit) (ζ : EF) (h1 : proof.stage1Commit = v.hdr.stage1Commit)
    (h2 : proof.stage2Commit = v.stage2) (h3 : proof.quotientCommit = v.quot) :
    (openingClaims sys proof ζ).map (·.commitment) = v.commitments sys := by
  unfold openingClaims ShardView.commitments
  rw [h1, h2, h3]
  cases sys.preprocessedCommit <;> simp

/-- `claimsFailJoint_pcsMsgTensorJ1`, for the shape check with any quotient-domain bound `qlog` (`Stark.shapeOkWith`). -/
private theorem claimsFailJoint_pcsMsgTensorJ1With {qlog : Stark.Circuit F → ℕ} (hfixed : sys.FixedOk)
    (hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ) {v : ShardView F EF D K}
    (hs : SupportedJ M sys v) (hcheck : v.CheckWith (qlog := qlog) M sys (valuesOf msgs))
    (hZF : v.ShardZFailJ M sys θ (M.baseRows (comOf sys v msgs))) (hoff : v.Off M sys) :
    ClaimsFailJoint hs.sup.params.ldt hs.sup.params.shift θ (pcsMsg msgs hs.sup 0).claims := by
  obtain ⟨proof, hact, hst1, hst2, hq, haccs, hlog, hshape, hvals, hcons, hzeta⟩ := hcheck
  have hrep : ∀ x : K, M.ext.toModel (rep M x) = x := fun x => Function.surjInv_eq M.surj x
  have heq : starkShape sys M.extData.d proof.active proof.logDegrees = v.shape M sys := by
    unfold ShardView.shape; rw [hact, hlog]
  have key : ∀ (shape : ClaimShape)
      (htwo : logMaxHeight sys.fri.logBlowup shape ≤ TwoAdicOps.twoAdicity (F := F)),
      shape = v.shape M sys →
      ClaimsFailJoint (modelParams M.toFieldModel sys.fri shape (M.wellFormed sys.fri _ htwo)).ldt
        (modelParams M.toFieldModel sys.fri shape (M.wellFormed sys.fri _ htwo)).shift θ
        ((modelParams M.toFieldModel sys.fri shape (M.wellFormed sys.fri _ htwo)).claims
          (view M.toFieldModel sys.fri shape
            (firstMessage (v.commitments sys) (shapePoints (F := F) shape (rep M v.ζ))
              (valuesOf msgs)))
          (M.baseRows (comOf sys v msgs))) →
      ClaimsFailJoint hs.sup.params.ldt hs.sup.params.shift θ (pcsMsg msgs hs.sup 0).claims := by
    intro shape htwo h; subst h; exact id
  have hZF' : ShardZFailJ M sys θ (M.baseRows (comOf sys v msgs)) proof.active proof.logDegrees
      proof.stage1Commit proof.stage2Commit proof.quotientCommit (M.ext.toModel (rep M v.β))
      (M.ext.toModel (rep M v.γ)) (M.ext.toModel v.acc0)
      (proof.intermediateAccumulators.map M.ext.toModel) (M.ext.toModel (rep M v.α))
      (M.ext.toModel (rep M v.ζ)) := by
    rw [hact, hlog, hst1, hst2, hq, haccs]; simp only [hrep]; exact hZF
  have hoff' : OffCosets M sys proof.active proof.logDegrees (M.ext.toModel (rep M v.ζ)) := by
    rw [hact, hlog, hrep]; exact hoff
  have hcf := (claimsFailJoint_of_shardZFailJWith (qlog := qlog)) hfixed proof hshape (rep M v.β) (rep M v.γ) v.acc0
    (rep M v.α) (rep M v.ζ) hcons hzeta (by rw [heq]; exact hs.sup.two)
    (by rw [heq]; exact hs.sup.final) hθρ hoff' hZF'
  rw [map_commitment_openingClaimsJ1 v proof _ hst1 hst2 hq,
    claimPoints_openingClaimsWith sys proof hshape, ← M.degree_eq, hvals] at hcf
  exact key _ (by rw [heq]; exact hs.sup.two) heq hcf

private theorem claimsFailJoint_pcsMsgTensorJ1 (hfixed : sys.FixedOk)
    (hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ) {v : ShardView F EF D K}
    (hs : SupportedJ M sys v) (hcheck : v.Check M sys (valuesOf msgs))
    (hZF : v.ShardZFailJ M sys θ (M.baseRows (comOf sys v msgs))) (hoff : v.Off M sys) :
    ClaimsFailJoint hs.sup.params.ldt hs.sup.params.shift θ (pcsMsg msgs hs.sup 0).claims :=
  claimsFailJoint_pcsMsgTensorJ1With (qlog := Stark.quotientLog) (hfixed := hfixed) (hθρ := hθρ) (hs := hs) (hcheck := hcheck) (hZF := hZF) (hoff := hoff)

/-- `good_and_bal_of_sdoomedTensorJ1L`, for the shape check with any quotient-domain bound `qlog` (`Stark.shapeOkWith`). -/
theorem good_and_bal_of_sdoomedTensorJ1LWith {qlog : Stark.Circuit F → ℕ} (hfixed : sys.FixedOk)
    (hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ)
    (hd : sdoomedTensorJ1LWith (qlog := qlog) M sys V θ B msgs chals)
    {pre : BatchPreamble F D} (hdec : V.dec0 (rawAt msgs 0) = some pre) (hpre : PreOk sys B pre)
    {hdr : ShardHeader F D} (hhdr : pre.headers[V.shard (rawAt msgs 2)]? = some hdr)
    (hs : SupportedJ M sys (tViewOf M msgs chals hdr))
    (hlen : msgs.length = 4 + (hs.sup.params.rounds + 2))
    (hcheck : (tViewOf M msgs chals hdr).CheckWith (qlog := qlog) M sys (valuesOf msgs))
    (hpow : PowPasses (pcsTTensor msgs chals hs.sup (hs.sup.params.rounds + 2)))
    (hacc : AcceptsTensor hs.sup.params.ldt hs.sup.params.shift
      (starkTensorCoord M sys hs.sup)
      (ungrind (pcsTTensor msgs chals hs.sup (hs.sup.params.rounds + 2)))) :
    ¬ (tViewOf M msgs chals hdr).ShardCFailJ M sys θ
        (M.baseRows (comOf sys (tViewOf M msgs chals hdr) msgs)) ∧
      (pre.headers = #[hdr] →
        ∀ U : ShardTuple sys hdr.active w01 K,
          InShardBall M sys (M.baseRows (comAt msgs 0)) hdr.active hdr.logDegrees
            hdr.stage1Commit default default θ w01 U →
          ¬ Balanced (allTupleItems M sys pre hdr U) →
          ((balPoly (allTupleItems M sys pre hdr U)).eval (C (tFieldAt chals 0))).eval
            (tFieldAt chals 1) ≠ 0) := by
  refine ⟨fun hCF => ?_, fun h1 => ((hd pre hdec hpre).1 hdr h1).2 (by omega)⟩
  obtain ⟨hZF, hP⟩ := ((hd pre hdec hpre).2 (by omega) hdr hhdr hs hCF).2 (by omega)
  have hgd := (pcsDoomedTensorJointJ_iff (n := hs.sup.params.rounds + 2) (by omega)).mp
    (hP (by omega) hcheck)
  have hfail : ClaimsFailJoint hs.sup.params.ldt hs.sup.params.shift θ
      (claimsOf (ungrind (pcsTTensor msgs chals hs.sup (hs.sup.params.rounds + 2)))) := by
    rw [claimsOf_ungrind_pcsTTensor hs.sup (hs.sup.params.rounds + 1)]
    exact (claimsFailJoint_pcsMsgTensorJ1With (qlog := qlog)) hfixed hθρ hs hcheck hZF.1 hZF.2
  exact not_grindDoomedTensorJoint_of_accepts _ hpow hfail hacc hgd

/-- **An accepted doomed binary transcript has BOTH:**
1. `¬ ShardCFailJ` (ONE shard-wide `w12` tuple in the pullback Johnson ball satisfying all
   constraints of all active circuits), AND
2. When `pre.headers = #[hdr]`, `balPoly ≠ 0` at `(β, γ)` for every unbalanced `w01` tuple in the
   shard's pullback Johnson ball! -/
theorem good_and_bal_of_sdoomedTensorJ1L (hfixed : sys.FixedOk)
    (hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ)
    (hd : sdoomedTensorJ1L M sys V θ B msgs chals)
    {pre : BatchPreamble F D} (hdec : V.dec0 (rawAt msgs 0) = some pre) (hpre : PreOk sys B pre)
    {hdr : ShardHeader F D} (hhdr : pre.headers[V.shard (rawAt msgs 2)]? = some hdr)
    (hs : SupportedJ M sys (tViewOf M msgs chals hdr))
    (hlen : msgs.length = 4 + (hs.sup.params.rounds + 2))
    (hcheck : (tViewOf M msgs chals hdr).Check M sys (valuesOf msgs))
    (hpow : PowPasses (pcsTTensor msgs chals hs.sup (hs.sup.params.rounds + 2)))
    (hacc : AcceptsTensor hs.sup.params.ldt hs.sup.params.shift
      (starkTensorCoord M sys hs.sup)
      (ungrind (pcsTTensor msgs chals hs.sup (hs.sup.params.rounds + 2)))) :
    ¬ (tViewOf M msgs chals hdr).ShardCFailJ M sys θ
        (M.baseRows (comOf sys (tViewOf M msgs chals hdr) msgs)) ∧
      (pre.headers = #[hdr] →
        ∀ U : ShardTuple sys hdr.active w01 K,
          InShardBall M sys (M.baseRows (comAt msgs 0)) hdr.active hdr.logDegrees
            hdr.stage1Commit default default θ w01 U →
          ¬ Balanced (allTupleItems M sys pre hdr U) →
          ((balPoly (allTupleItems M sys pre hdr U)).eval (C (tFieldAt chals 0))).eval
            (tFieldAt chals 1) ≠ 0) :=
  good_and_bal_of_sdoomedTensorJ1LWith (qlog := Stark.quotientLog) (hfixed := hfixed) (hθρ := hθρ) (hd := hd) (hdec := hdec) (hpre := hpre) (hhdr := hhdr) (hs := hs) (hlen := hlen) (hcheck := hcheck) (hpow := hpow) (hacc := hacc)

omit [Inhabited D] [DecidableEq D] in
/-- Reduction to nonempty shapes for joint binary tensor PCS `RbrSound`. -/
theorem rbrSound_pcsTensorJointJ_of_nonempty [Fintype K] {εpcs : ℝ} (hεpcs : 0 ≤ εpcs)
    (hθ1 : θ ≤ 1) (v : ShardView F EF D K) (hs : SupportedJ M sys v)
    (h : (v.shape M sys).flatten ≠ [] →
      RbrSound (hs.sup.params.rounds + 2)
        (grindDoomed (powBits sys.fri (v.shape M sys))
          (PcsRbr.doomedTensorJoint hs.sup.params.ldt hs.sup.params.shift
            (starkTensorCoord M sys hs.sup) θ hs.sup.params.queries))
        fun _ => εpcs) :
    RbrSound (hs.sup.params.rounds + 2)
      (grindDoomed (powBits sys.fri (v.shape M sys))
        (PcsRbr.doomedTensorJoint hs.sup.params.ldt hs.sup.params.shift
          (starkTensorCoord M sys hs.sup) θ hs.sup.params.queries))
      fun _ => εpcs := by
  by_cases hne : (v.shape M sys).flatten = []
  swap
  · exact h hne
  have hnil : claimRefs sys.fri.logBlowup (v.shape M sys) = [] := by
    have hlen_p : (pointRefs sys.fri.logBlowup (v.shape M sys)).length = 0 := by
      rw [length_pointRefs_eq, hne]; rfl
    have hpnil : pointRefs sys.fri.logBlowup (v.shape M sys) = [] :=
      List.eq_nil_of_length_eq_zero hlen_p
    simp [claimRefs, hpnil]
  have hzero : ∀ j, hs.sup.params.numClaims j = 0 := fun j => by
    show (levelClaims sys.fri.logBlowup (v.shape M sys) _ j).length = 0
    rw [levelClaims, hnil]; rfl
  intro i hi t msg hd
  refine (FractionLE.false.mono_right hεpcs).mono_left fun c hc => hc fun _ =>
    doomedTensorJoint_of_not_claimsFailJoint ?_
  intro hfail
  refine hfail ⟨hs.sup.params.ldt.domain 0, Finset.Subset.refl _,
    mul_le_of_le_one_left (Nat.cast_nonneg _) hθ1, fun j _ k => ?_⟩
  exact absurd (lt_of_lt_of_eq k.isLt (hzero j)) (Nat.not_lt_zero _)

end BinaryJ1

/-! ## 3. Multi-arity single-shard Johnson + LogUp state function (`sdoomedTensorMultiJ1L`) -/

section MultiJ1

variable {fslots slots width : ℕ}

/-- The joint-agreement multi-arity tensor PCS of a shard is in its doomed state. -/
def PcsDoomedTensorMultiJointJ {M : StarkModel F EF K} {sys : System F D} (θ : ℝ)
    (msgs : List (IMsg F EF D K)) (chals : List (UTensorAns K fslots slots width))
    {v : ShardView F EF D K} (hs : SupportedJ M sys v) (hcap : 0 < sys.fri.maxLogArity) : Prop :=
  grindDoomed (powBitsMulti sys.fri (scheduleOfShape sys.fri (v.shape M sys)))
    (PcsRbr.doomedTensorMultiJoint (hs.sup.paramsMulti hcap).ldt (hs.sup.paramsMulti hcap).shift
      (starkTensorCoordMulti M sys hs.sup hcap) θ (hs.sup.paramsMulti hcap).queries)
    (min (msgs.length - 4) ((hs.sup.paramsMulti hcap).rounds + 2))
    (pcsTTensorMulti msgs chals hs.sup hcap
      (min (msgs.length - 4) ((hs.sup.paramsMulti hcap).rounds + 2)))

/-- The shard-constraint part of the multi-arity single-shard Johnson state function. -/
def shardDoomedTensorMultiJointJ {M : StarkModel F EF K} {sys : System F D} (θ : ℝ)
    (msgs : List (IMsg F EF D K)) (chals : List (UTensorAns K fslots slots width))
    {v : ShardView F EF D K} (hs : SupportedJ M sys v) (hcap : 0 < sys.fri.maxLogArity) : Prop :=
  v.ShardCFailJ M sys θ (M.baseRows (comOf sys v msgs)) →
    (msgs.length = 3 → v.ShardAFailJ M sys θ (M.baseRows (comOf sys v msgs))) ∧
    (4 ≤ msgs.length → (v.ShardZFailJ M sys θ (M.baseRows (comOf sys v msgs)) ∧ v.Off M sys) ∧
      (5 ≤ msgs.length → v.Check M sys (valuesOf msgs) →
        PcsDoomedTensorMultiJointJ θ msgs chals hs hcap))

/-- `shardDoomedTensorMultiJointJ` with the shape check `shapeOkWith qlog`. -/
def shardDoomedTensorMultiJointJWith (qlog : Stark.Circuit F → ℕ) {M : StarkModel F EF K} {sys : System F D} (θ : ℝ)
    (msgs : List (IMsg F EF D K)) (chals : List (UTensorAns K fslots slots width))
    {v : ShardView F EF D K} (hs : SupportedJ M sys v) (hcap : 0 < sys.fri.maxLogArity) : Prop :=
  v.ShardCFailJ M sys θ (M.baseRows (comOf sys v msgs)) →
    (msgs.length = 3 → v.ShardAFailJ M sys θ (M.baseRows (comOf sys v msgs))) ∧
    (4 ≤ msgs.length → (v.ShardZFailJ M sys θ (M.baseRows (comOf sys v msgs)) ∧ v.Off M sys) ∧
      (5 ≤ msgs.length → v.CheckWith (qlog := qlog) M sys (valuesOf msgs) →
        PcsDoomedTensorMultiJointJ θ msgs chals hs hcap))

/-- **Multi-arity single-shard (`S = 1`) Johnson STARK + LogUp state function.** -/
def sdoomedTensorMultiJ1L (M : StarkModel F EF K) (sys : System F D)
    (hcap : 0 < sys.fri.maxLogArity) (V : Variant F EF D) (θ : ℝ) (B : Bounds)
    (msgs : List (IMsg F EF D K)) (chals : List (UTensorAns K fslots slots width)) : Prop :=
  ∀ pre, V.dec0 (rawAt msgs 0) = some pre → PreOk sys B pre →
    SingleShardBalDoomed M sys θ msgs chals pre ∧
    (3 ≤ msgs.length → ∀ hdr, pre.headers[V.shard (rawAt msgs 2)]? = some hdr →
      ∀ hs : SupportedJ M sys (tViewOf M msgs chals hdr),
        shardDoomedTensorMultiJointJ θ msgs chals hs hcap)

/-- `sdoomedTensorMultiJ1L` with the shape check `shapeOkWith qlog`. -/
def sdoomedTensorMultiJ1LWith (qlog : Stark.Circuit F → ℕ) (M : StarkModel F EF K) (sys : System F D)
    (hcap : 0 < sys.fri.maxLogArity) (V : Variant F EF D) (θ : ℝ) (B : Bounds)
    (msgs : List (IMsg F EF D K)) (chals : List (UTensorAns K fslots slots width)) : Prop :=
  ∀ pre, V.dec0 (rawAt msgs 0) = some pre → PreOk sys B pre →
    SingleShardBalDoomed M sys θ msgs chals pre ∧
    (3 ≤ msgs.length → ∀ hdr, pre.headers[V.shard (rawAt msgs 2)]? = some hdr →
      ∀ hs : SupportedJ M sys (tViewOf M msgs chals hdr),
        shardDoomedTensorMultiJointJWith (qlog := qlog) θ msgs chals hs hcap)

variable {M : StarkModel F EF K} {sys : System F D} {hcap : 0 < sys.fri.maxLogArity}
  {V : Variant F EF D} {θ : ℝ} {B : Bounds}
  {msgs : List (IMsg F EF D K)} {chals : List (UTensorAns K fslots slots width)}

private theorem pcsDoomedTensorMultiJointJ_iff {v : ShardView F EF D K} {hs : SupportedJ M sys v}
    {n : ℕ} (hn : min (msgs.length - 4) ((hs.sup.paramsMulti hcap).rounds + 2) = n) :
    PcsDoomedTensorMultiJointJ θ msgs chals hs hcap ↔
      grindDoomed (powBitsMulti sys.fri (scheduleOfShape sys.fri (v.shape M sys)))
        (PcsRbr.doomedTensorMultiJoint (hs.sup.paramsMulti hcap).ldt (hs.sup.paramsMulti hcap).shift
          (starkTensorCoordMulti M sys hs.sup hcap) θ (hs.sup.paramsMulti hcap).queries) n
        (pcsTTensorMulti msgs chals hs.sup hcap n) := by
  subst hn; rfl

/-- `shardDoomedTensorMultiJointJ_three`, for the shape check with any quotient-domain bound `qlog` (`Stark.shapeOkWith`). -/
private theorem shardDoomedTensorMultiJointJ_threeWith {qlog : Stark.Circuit F → ℕ} {v : ShardView F EF D K}
    {hs : SupportedJ M sys v} (hm : msgs.length = 3) :
    shardDoomedTensorMultiJointJWith (qlog := qlog) θ msgs chals hs hcap ↔
      (v.ShardCFailJ M sys θ (M.baseRows (comOf sys v msgs)) →
        v.ShardAFailJ M sys θ (M.baseRows (comOf sys v msgs))) := by
  unfold shardDoomedTensorMultiJointJWith
  exact ⟨fun h hcf => (h hcf).1 hm,
    fun h hcf => ⟨fun _ => h hcf, fun h4 => absurd h4 (by omega)⟩⟩

private theorem shardDoomedTensorMultiJointJ_three {v : ShardView F EF D K}
    {hs : SupportedJ M sys v} (hm : msgs.length = 3) :
    shardDoomedTensorMultiJointJ θ msgs chals hs hcap ↔
      (v.ShardCFailJ M sys θ (M.baseRows (comOf sys v msgs)) →
        v.ShardAFailJ M sys θ (M.baseRows (comOf sys v msgs))) :=
  shardDoomedTensorMultiJointJ_threeWith (qlog := Stark.quotientLog) (hm := hm)

/-- `shardDoomedTensorMultiJointJ_four`, for the shape check with any quotient-domain bound `qlog` (`Stark.shapeOkWith`). -/
private theorem shardDoomedTensorMultiJointJ_fourWith {qlog : Stark.Circuit F → ℕ} {v : ShardView F EF D K}
    {hs : SupportedJ M sys v} (hm : msgs.length = 4) :
    shardDoomedTensorMultiJointJWith (qlog := qlog) θ msgs chals hs hcap ↔
      (v.ShardCFailJ M sys θ (M.baseRows (comOf sys v msgs)) →
        v.ShardZFailJ M sys θ (M.baseRows (comOf sys v msgs)) ∧ v.Off M sys) := by
  unfold shardDoomedTensorMultiJointJWith
  exact ⟨fun h hcf => ((h hcf).2 (by omega)).1,
    fun h hcf => ⟨fun h3 => absurd h3 (by omega),
      fun _ => ⟨h hcf, fun h5 => absurd h5 (by omega)⟩⟩⟩

private theorem shardDoomedTensorMultiJointJ_four {v : ShardView F EF D K}
    {hs : SupportedJ M sys v} (hm : msgs.length = 4) :
    shardDoomedTensorMultiJointJ θ msgs chals hs hcap ↔
      (v.ShardCFailJ M sys θ (M.baseRows (comOf sys v msgs)) →
        v.ShardZFailJ M sys θ (M.baseRows (comOf sys v msgs)) ∧ v.Off M sys) :=
  shardDoomedTensorMultiJointJ_fourWith (qlog := Stark.quotientLog) (hm := hm)

/-- `shardDoomedTensorMultiJointJ_of_five_le`, for the shape check with any quotient-domain bound `qlog` (`Stark.shapeOkWith`). -/
private theorem shardDoomedTensorMultiJointJ_of_five_leWith {qlog : Stark.Circuit F → ℕ} {v : ShardView F EF D K}
    {hs : SupportedJ M sys v} (hm : 5 ≤ msgs.length) :
    shardDoomedTensorMultiJointJWith (qlog := qlog) θ msgs chals hs hcap ↔
      (v.ShardCFailJ M sys θ (M.baseRows (comOf sys v msgs)) →
        (v.ShardZFailJ M sys θ (M.baseRows (comOf sys v msgs)) ∧ v.Off M sys) ∧
          (v.CheckWith (qlog := qlog) M sys (valuesOf msgs) → PcsDoomedTensorMultiJointJ θ msgs chals hs hcap)) := by
  unfold shardDoomedTensorMultiJointJWith
  exact ⟨fun h hcf => ⟨((h hcf).2 (by omega)).1, ((h hcf).2 (by omega)).2 hm⟩,
    fun h hcf => ⟨fun h3 => absurd h3 (by omega), fun _ => ⟨(h hcf).1, fun _ => (h hcf).2⟩⟩⟩

private theorem shardDoomedTensorMultiJointJ_of_five_le {v : ShardView F EF D K}
    {hs : SupportedJ M sys v} (hm : 5 ≤ msgs.length) :
    shardDoomedTensorMultiJointJ θ msgs chals hs hcap ↔
      (v.ShardCFailJ M sys θ (M.baseRows (comOf sys v msgs)) →
        (v.ShardZFailJ M sys θ (M.baseRows (comOf sys v msgs)) ∧ v.Off M sys) ∧
          (v.Check M sys (valuesOf msgs) → PcsDoomedTensorMultiJointJ θ msgs chals hs hcap)) :=
  shardDoomedTensorMultiJointJ_of_five_leWith (qlog := Stark.quotientLog) (hm := hm)

private theorem pcsMsgMulti_appendJ {v : ShardView F EF D K} (hs : Supported M sys 1 v)
    (m : IMsg F EF D K) {j : ℕ} (hj : 4 + j < msgs.length) :
    pcsMsgMulti (msgs ++ [m]) hs hcap j = pcsMsgMulti msgs hs hcap j := by
  rcases j with _ | j
  · simp only [pcsMsgMulti, valuesOf_appendT (show 5 ≤ msgs.length by omega) m,
      comOf_appendT sys v (show 4 ≤ msgs.length by omega) m]
  · simp only [pcsMsgMulti, rawAt_append_of_ltT m hj, comAt_append_of_ltT m hj]

private theorem pcsTTensorMulti_appendJ {v : ShardView F EF D K} (hs : Supported M sys 1 v)
    (m : IMsg F EF D K) (c : UTensorAns K fslots slots width) :
    ∀ k, 4 + k ≤ msgs.length → 4 + k ≤ chals.length →
      pcsTTensorMulti (msgs ++ [m]) (chals ++ [c]) hs hcap k =
        pcsTTensorMulti msgs chals hs hcap k
  | 0, _, _ => rfl
  | k + 1, hm, hc => by
    simp only [pcsTTensorMulti, pcsTTensorMulti_appendJ hs m c k (by omega) (by omega),
      pcsMsgMulti_appendJ hs m (show 4 + k < msgs.length by omega),
      tAnsAt_append_of_lt chals c (show 4 + k < chals.length by omega)]

private theorem pcsTTensorMulti_append_succJ {v : ShardView F EF D K} (hs : Supported M sys 1 v)
    (m : IMsg F EF D K) (c : UTensorAns K fslots slots width) {j : ℕ}
    (hm : msgs.length = 4 + j) (hc : chals.length = 4 + j) :
    pcsTTensorMulti (msgs ++ [m]) (chals ++ [c]) hs hcap (j + 1) =
      (pcsTTensorMulti msgs chals hs hcap j).snoc (pcsMsgMulti (msgs ++ [m]) hs hcap j)
        (pcsChalTensorMulti (hs.paramsMulti hcap) (maxWidth (v.shape M sys))
          (maxOpeningsPerHeight sys.fri.logBlowup (v.shape M sys))
          (powBitsMulti sys.fri (scheduleOfShape sys.fri (v.shape M sys))) j c) := by
  simp only [pcsTTensorMulti,
    pcsTTensorMulti_appendJ (msgs := msgs) (chals := chals) hs m c j (by omega) (by omega),
    show tAnsAt (chals ++ [c]) (4 + j) = c from hc ▸ tAnsAt_append_length chals c]

private theorem claimsOf_ungrind_pcsTTensorMultiJ {v : ShardView F EF D K}
    (hs : Supported M sys 1 v) :
    ∀ k, claimsOf (ungrind (pcsTTensorMulti msgs chals hs hcap (k + 1))) =
      (pcsMsgMulti msgs hs hcap 0).claims
  | 0 => rfl
  | k + 1 => claimsOf_ungrind_pcsTTensorMultiJ hs k

/-- `fractionLE_of_shardMJ1`, for the shape check with any quotient-domain bound `qlog` (`Stark.shapeOkWith`). -/
private theorem fractionLE_of_shardMJ1With {qlog : Stark.Circuit F → ℕ} [Fintype K] {ε : ℝ} (h0 : 0 ≤ ε) (hm : 2 ≤ msgs.length)
    (hc : chals.length = msgs.length) (m : IMsg F EF D K)
    (hd : sdoomedTensorMultiJ1LWith (qlog := qlog) M sys hcap V θ B msgs chals)
    (h : ∀ pre, V.dec0 (rawAt msgs 0) = some pre → PreOk sys B pre →
      ∀ hdr, pre.headers[V.shard (rawAt (msgs ++ [m]) 2)]? = some hdr →
        FractionLE
          (fun c : UTensorAns K fslots slots width =>
            ¬ ∀ hs : SupportedJ M sys (tViewOf M (msgs ++ [m]) (chals ++ [c]) hdr),
              shardDoomedTensorMultiJointJWith (qlog := qlog) θ (msgs ++ [m]) (chals ++ [c]) hs hcap) ε) :
    FractionLE
      (fun c : UTensorAns K fslots slots width =>
        ¬ sdoomedTensorMultiJ1LWith (qlog := qlog) M sys hcap V θ B (msgs ++ [m]) (chals ++ [c])) ε := by
  have hraw : rawAt (msgs ++ [m]) 0 = rawAt msgs 0 := rawAt_append_of_ltT m (by omega)
  have hnone : FractionLE (fun _ : UTensorAns K fslots slots width => False) ε :=
    FractionLE.false.mono_right h0
  rcases hdec : V.dec0 (rawAt msgs 0) with _ | pre
  · refine hnone.mono_left fun c hc' => hc' fun pre' hdec' => ?_
    rw [hraw, hdec] at hdec'; cases hdec'
  by_cases hpre : PreOk sys B pre
  swap
  · refine hnone.mono_left fun c hc' => hc' fun pre' hdec' hpre' => ?_
    rw [hraw, hdec] at hdec'; cases hdec'
    exact absurd hpre' hpre
  have hbal : ∀ c : UTensorAns K fslots slots width,
      SingleShardBalDoomed M sys θ (msgs ++ [m]) (chals ++ [c]) pre := fun c =>
    singleShardBalDoomed_append_ge_two hm hc m c (hd pre hdec hpre).1
  rcases hh : pre.headers[V.shard (rawAt (msgs ++ [m]) 2)]? with _ | hdr
  · refine hnone.mono_left fun c hc' => hc' fun pre' hdec' _ => ?_
    rw [hraw, hdec] at hdec'; cases hdec'
    refine ⟨hbal c, fun _ hdr' hh' => ?_⟩
    rw [hh] at hh'; cases hh'
  · refine (h pre hdec hpre hdr hh).mono_left fun c hc' hgood => hc' fun pre' hdec' _ => ?_
    rw [hraw, hdec] at hdec'; cases hdec'
    refine ⟨hbal c, fun _ hdr' hh' => ?_⟩
    rw [hh] at hh'; cases hh'
    exact hgood

private theorem fractionLE_of_shardMJ1 [Fintype K] {ε : ℝ} (h0 : 0 ≤ ε) (hm : 2 ≤ msgs.length)
    (hc : chals.length = msgs.length) (m : IMsg F EF D K)
    (hd : sdoomedTensorMultiJ1L M sys hcap V θ B msgs chals)
    (h : ∀ pre, V.dec0 (rawAt msgs 0) = some pre → PreOk sys B pre →
      ∀ hdr, pre.headers[V.shard (rawAt (msgs ++ [m]) 2)]? = some hdr →
        FractionLE
          (fun c : UTensorAns K fslots slots width =>
            ¬ ∀ hs : SupportedJ M sys (tViewOf M (msgs ++ [m]) (chals ++ [c]) hdr),
              shardDoomedTensorMultiJointJ θ (msgs ++ [m]) (chals ++ [c]) hs hcap) ε) :
    FractionLE
      (fun c : UTensorAns K fslots slots width =>
        ¬ sdoomedTensorMultiJ1L M sys hcap V θ B (msgs ++ [m]) (chals ++ [c])) ε :=
  fractionLE_of_shardMJ1With (qlog := Stark.quotientLog) (h0 := h0) (hm := hm) (hc := hc) (m := m) (hd := hd) (h := h)

/-- `fractionLE_alpha_roundMJ1`, for the shape check with any quotient-domain bound `qlog` (`Stark.shapeOkWith`). -/
private theorem fractionLE_alpha_roundMJ1With {qlog : Stark.Circuit F → ℕ} [Fintype K] (hfpos : 0 < fslots) {L : ℕ}
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2)
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1)
    {v : ShardView F EF D K} (hact : v.hdr.active.size ≤ sys.circuits.size)
    (hm : msgs.length = 3) :
    FractionLE
      (fun c : UTensorAns K fslots slots width =>
        ¬ ∀ hs : SupportedJ M sys { v with α := c.field },
          shardDoomedTensorMultiJointJWith (qlog := qlog) θ msgs (chals ++ [c]) hs hcap)
      (L * ((constraintBound sys M.extData.d - 1 : ℕ) / Fintype.card K)) := by
  have hnone : FractionLE (fun _ : UTensorAns K fslots slots width => False)
      (L * ((constraintBound sys M.extData.d - 1 : ℕ) / Fintype.card K)) :=
    FractionLE.false.mono_right (by positivity)
  by_cases htwo : logMaxHeight sys.fri.logBlowup (v.shape M sys) ≤ TwoAdicOps.twoAdicity (F := F)
  swap
  · exact hnone.mono_left fun c hc => hc fun hs => absurd hs.sup.two htwo
  by_cases hCF : v.ShardCFailJ M sys θ (M.baseRows (comOf sys v msgs))
  · refine (fractionLE_tensorField hfpos
      (fractionLE_shardAlphaFailJ hθ0 hθ1 hgap hL htwo hact hCF)).mono_left
      fun c hc hAF => hc fun hs => ?_
    exact ((shardDoomedTensorMultiJointJ_threeWith (qlog := qlog)) hm).mpr fun _ => hAF
  · exact hnone.mono_left fun c hc => hc fun hs =>
      ((shardDoomedTensorMultiJointJ_threeWith (qlog := qlog)) hm).mpr fun hcf => absurd hcf hCF

private theorem fractionLE_alpha_roundMJ1 [Fintype K] (hfpos : 0 < fslots) {L : ℕ}
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2)
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1)
    {v : ShardView F EF D K} (hact : v.hdr.active.size ≤ sys.circuits.size)
    (hm : msgs.length = 3) :
    FractionLE
      (fun c : UTensorAns K fslots slots width =>
        ¬ ∀ hs : SupportedJ M sys { v with α := c.field },
          shardDoomedTensorMultiJointJ θ msgs (chals ++ [c]) hs hcap)
      (L * ((constraintBound sys M.extData.d - 1 : ℕ) / Fintype.card K)) :=
  fractionLE_alpha_roundMJ1With (qlog := Stark.quotientLog) (hfpos := hfpos) (hθ0 := hθ0) (hθ1 := hθ1) (hgap := hgap) (hL := hL) (hact := hact) (hm := hm)

/-- `fractionLE_zeta_roundMJ1`, for the shape check with any quotient-domain bound `qlog` (`Stark.shapeOkWith`). -/
private theorem fractionLE_zeta_roundMJ1With {qlog : Stark.Circuit F → ℕ} [Fintype K] (hfpos : 0 < fslots) {L : ℕ}
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2)
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1)
    {v : ShardView F EF D K} (hact : v.hdr.active.size ≤ sys.circuits.size)
    (hdeg : ∀ pos, v.hdr.logDegrees.getD pos 0 ≤ sys.maxLogDegree) (hm : msgs.length = 3)
    (m : IMsg F EF D K) (q : D)
    (hd : ∀ hs : SupportedJ M sys v, shardDoomedTensorMultiJointJWith (qlog := qlog) θ msgs chals hs hcap) :
    FractionLE
      (fun c : UTensorAns K fslots slots width =>
        ¬ ∀ hs : SupportedJ M sys { v with quot := q, ζ := c.field },
          shardDoomedTensorMultiJointJWith (qlog := qlog) θ (msgs ++ [m]) (chals ++ [c]) hs hcap)
      (L * (zetaBound sys / Fintype.card K) + cosetBound sys / Fintype.card K) := by
  have hnone : FractionLE (fun _ : UTensorAns K fslots slots width => False)
      (L * (zetaBound sys / Fintype.card K) + cosetBound sys / Fintype.card K) :=
    FractionLE.false.mono_right (by positivity)
  have hlen : (msgs ++ [m]).length = 4 := by rw [List.length_append, hm, List.length_singleton]
  have h1 := baseRows_comOf_appendT M sys v (le_of_eq hm.symm) m (.inl rfl)
  have h2 := baseRows_comOf_appendT M sys v (le_of_eq hm.symm) m (.inr (.inr rfl))
  have h3 : ∀ root, sys.preprocessedCommit = some root →
      M.baseRows (comOf sys v (msgs ++ [m])) root = M.baseRows (comOf sys v msgs) root :=
    fun root hroot => baseRows_comOf_appendT M sys v (le_of_eq hm.symm) m (.inr (.inl hroot))
  by_cases hsup : SupportedJ M sys v
  swap
  · exact hnone.mono_left fun c hc => hc fun hs =>
      absurd (supportedJ_congr (v' := v) (v := { v with quot := q, ζ := c.field }) rfl hs) hsup
  by_cases hCF : v.ShardCFailJ M sys θ (M.baseRows (comOf sys v msgs))
  swap
  · refine hnone.mono_left fun c hc => hc fun hs => ?_
    refine ((shardDoomedTensorMultiJointJ_fourWith (qlog := qlog)) hlen).mpr fun hcf => ?_
    exact absurd ((shardView_shardCFailJ_congr (θ := θ) (v := v) q h1.symm h2.symm
      fun root hroot => (h3 root hroot).symm).mpr hcf) hCF
  have hAF0 := ((shardDoomedTensorMultiJointJ_threeWith (qlog := qlog)) hm).mp (hd hsup) hCF
  have htwo := hsup.sup.two
  refine ((fractionLE_tensorField hfpos
    ((fractionLE_shardZetaFailJ (com := M.baseRows (comOf sys v (msgs ++ [m]))) (quot := q)
      (α := v.α) hθ0 hθ1 hgap hL htwo hact hdeg
      ((shardView_shardAFailJ_congr (v := v) q v.ζ h1.symm h2.symm
        fun root hroot => (h3 root hroot).symm).mp hAF0)).or
    (fractionLE_offCosets hsup.sup.active hsup.sup.height hsup.sup.two))).mono_left
    fun c hc => ?_).mono_right (le_of_eq rfl)
  by_contra hno
  rw [not_or, not_not, not_not] at hno
  exact hc fun hs => ((shardDoomedTensorMultiJointJ_fourWith (qlog := qlog)) hlen).mpr fun _ => hno

private theorem fractionLE_zeta_roundMJ1 [Fintype K] (hfpos : 0 < fslots) {L : ℕ}
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2)
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1)
    {v : ShardView F EF D K} (hact : v.hdr.active.size ≤ sys.circuits.size)
    (hdeg : ∀ pos, v.hdr.logDegrees.getD pos 0 ≤ sys.maxLogDegree) (hm : msgs.length = 3)
    (m : IMsg F EF D K) (q : D)
    (hd : ∀ hs : SupportedJ M sys v, shardDoomedTensorMultiJointJ θ msgs chals hs hcap) :
    FractionLE
      (fun c : UTensorAns K fslots slots width =>
        ¬ ∀ hs : SupportedJ M sys { v with quot := q, ζ := c.field },
          shardDoomedTensorMultiJointJ θ (msgs ++ [m]) (chals ++ [c]) hs hcap)
      (L * (zetaBound sys / Fintype.card K) + cosetBound sys / Fintype.card K) :=
  fractionLE_zeta_roundMJ1With (qlog := Stark.quotientLog) (hfpos := hfpos) (hθ0 := hθ0) (hθ1 := hθ1) (hgap := hgap) (hL := hL) (hact := hact) (hdeg := hdeg) (hm := hm) (m := m) (q := q) (hd := hd)

/-- `fractionLE_pcs_roundMJ1`, for the shape check with any quotient-domain bound `qlog` (`Stark.shapeOkWith`). -/
private theorem fractionLE_pcs_roundMJ1With {qlog : Stark.Circuit F → ℕ} [Fintype K] {εpcs : ℝ} (hεpcs : 0 ≤ εpcs)
    (hfslots : fslotsBound sys M.extData.d ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (hcommit : sys.fri.commitPowBits ≤ width)
    (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : TwoAdicOps.twoAdicity (F := F) ≤ width) {v : ShardView F EF D K}
    (hs : SupportedJ M sys v)
    (hpcs : RbrSound ((hs.sup.paramsMulti hcap).rounds + 2)
      (grindDoomed (powBitsMulti sys.fri (scheduleOfShape sys.fri (v.shape M sys)))
        (PcsRbr.doomedTensorMultiJoint (hs.sup.paramsMulti hcap).ldt
          (hs.sup.paramsMulti hcap).shift (starkTensorCoordMulti M sys hs.sup hcap) θ
          (hs.sup.paramsMulti hcap).queries))
      fun _ => εpcs)
    (hm : 4 ≤ msgs.length) (hc : chals.length = msgs.length) (m : IMsg F EF D K)
    (hd : shardDoomedTensorMultiJointJWith (qlog := qlog) θ msgs chals hs hcap) :
    FractionLE
      (fun c : UTensorAns K fslots slots width =>
        ¬ shardDoomedTensorMultiJointJWith (qlog := qlog) θ (msgs ++ [m]) (chals ++ [c]) hs hcap) εpcs := by
  have hnone : FractionLE (fun _ : UTensorAns K fslots slots width => False) εpcs :=
    FractionLE.false.mono_right hεpcs
  have hlen : (msgs ++ [m]).length = msgs.length + 1 := by
    rw [List.length_append, List.length_singleton]
  have hcom : comOf sys v (msgs ++ [m]) = comOf sys v msgs := comOf_appendT sys v hm m
  by_cases hCF : v.ShardCFailJ M sys θ (M.baseRows (comOf sys v msgs))
  swap
  · refine hnone.mono_left fun c hc' => hc' fun hcf => ?_
    rw [hcom] at hcf; exact absurd hcf hCF
  obtain ⟨hZF, hP⟩ := (hd hCF).2 hm
  have hZF' : v.ShardZFailJ M sys θ (M.baseRows (comOf sys v (msgs ++ [m]))) ∧ v.Off M sys := by
    rw [hcom]; exact hZF
  by_cases hCk : v.CheckWith (qlog := qlog) M sys (valuesOf (msgs ++ [m]))
  swap
  · exact hnone.mono_left fun c hc' => hc' (((shardDoomedTensorMultiJointJ_of_five_leWith (qlog := qlog)) (by omega)).mpr
      fun _ => ⟨hZF', fun hck => absurd hck hCk⟩)
  rcases Nat.lt_or_ge (msgs.length - 4) ((hs.sup.paramsMulti hcap).rounds + 2) with hj | hj
  · obtain ⟨j, hj'⟩ : ∃ j, msgs.length = 4 + j := ⟨msgs.length - 4, by omega⟩
    have hdoom : grindDoomed (powBitsMulti sys.fri (scheduleOfShape sys.fri (v.shape M sys)))
        (PcsRbr.doomedTensorMultiJoint (hs.sup.paramsMulti hcap).ldt
          (hs.sup.paramsMulti hcap).shift (starkTensorCoordMulti M sys hs.sup hcap) θ
          (hs.sup.paramsMulti hcap).queries) j
        (pcsTTensorMulti msgs chals hs.sup hcap j) := by
      rcases Nat.eq_zero_or_pos j with rfl | hpos
      · exact grindDoomed_nil (doomedTensorMultiJoint_zero _ _ _ _ _ _)
      · have h5 : 5 ≤ msgs.length := by omega
        rw [valuesOf_appendT h5 m] at hCk
        exact (pcsDoomedTensorMultiJointJ_iff (by omega)).mp (hP h5 hCk)
    have hbits : powBitsMulti sys.fri (scheduleOfShape sys.fri (v.shape M sys)) j ≤ width := by
      unfold powBitsMulti; split_ifs <;> omega
    have hfslots_v : tensorNumChallenges (maxWidth (v.shape M sys)) +
        tensorNumChallenges (maxOpeningsPerHeight sys.fri.logBlowup (v.shape M sys)) ≤ fslots :=
      (tensorNumChallenges_starkShape_le_fslotsBound sys M.extData.d hs.sup.active.le
        v.hdr.logDegrees).trans hfslots
    have hfpos : 0 < fslots := lt_of_lt_of_le (pos_fslotsBound sys M.extData.d) hfslots
    have hbound := fractionLE_pcsChalTensorMulti (fslots := fslots) (slots := slots) (width := width)
      (hs.sup.paramsMulti hcap) (maxWidth (v.shape M sys))
      (maxOpeningsPerHeight sys.fri.logBlowup (v.shape M sys))
      (powBitsMulti sys.fri (scheduleOfShape sys.fri (v.shape M sys))) j hfslots_v hfpos hslots
      hbits (hs.sup.two.trans hwidth)
      (hpcs j (by omega) (pcsTTensorMulti msgs chals hs.sup hcap j)
        (pcsMsgMulti (msgs ++ [m]) hs.sup hcap j) hdoom)
    refine hbound.mono_left fun c hc' hgd => hc' ?_
    refine ((shardDoomedTensorMultiJointJ_of_five_leWith (qlog := qlog)) (by omega)).mpr fun _ => ⟨hZF', fun _ => ?_⟩
    refine (pcsDoomedTensorMultiJointJ_iff (n := j + 1) (by omega)).mpr ?_
    rw [pcsTTensorMulti_append_succJ hs.sup m c hj' (hc.trans hj')]
    exact hgd
  · have h5 : 5 ≤ msgs.length := by omega
    refine hnone.mono_left fun c hc' => hc' ?_
    refine ((shardDoomedTensorMultiJointJ_of_five_leWith (qlog := qlog)) (by omega)).mpr fun _ => ⟨hZF', fun hck => ?_⟩
    rw [valuesOf_appendT h5 m] at hck
    refine (pcsDoomedTensorMultiJointJ_iff (n := (hs.sup.paramsMulti hcap).rounds + 2) (by omega)).mpr ?_
    rw [pcsTTensorMulti_appendJ hs.sup m c ((hs.sup.paramsMulti hcap).rounds + 2) (by omega) (by omega)]
    exact (pcsDoomedTensorMultiJointJ_iff (by omega)).mp (hP h5 hck)

private theorem fractionLE_pcs_roundMJ1 [Fintype K] {εpcs : ℝ} (hεpcs : 0 ≤ εpcs)
    (hfslots : fslotsBound sys M.extData.d ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (hcommit : sys.fri.commitPowBits ≤ width)
    (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : TwoAdicOps.twoAdicity (F := F) ≤ width) {v : ShardView F EF D K}
    (hs : SupportedJ M sys v)
    (hpcs : RbrSound ((hs.sup.paramsMulti hcap).rounds + 2)
      (grindDoomed (powBitsMulti sys.fri (scheduleOfShape sys.fri (v.shape M sys)))
        (PcsRbr.doomedTensorMultiJoint (hs.sup.paramsMulti hcap).ldt
          (hs.sup.paramsMulti hcap).shift (starkTensorCoordMulti M sys hs.sup hcap) θ
          (hs.sup.paramsMulti hcap).queries))
      fun _ => εpcs)
    (hm : 4 ≤ msgs.length) (hc : chals.length = msgs.length) (m : IMsg F EF D K)
    (hd : shardDoomedTensorMultiJointJ θ msgs chals hs hcap) :
    FractionLE
      (fun c : UTensorAns K fslots slots width =>
        ¬ shardDoomedTensorMultiJointJ θ (msgs ++ [m]) (chals ++ [c]) hs hcap) εpcs :=
  fractionLE_pcs_roundMJ1With (qlog := Stark.quotientLog) (hεpcs := hεpcs) (hfslots := hfslots) (hslots := hslots) (hcommit := hcommit) (hquery := hquery) (hwidth := hwidth) (hs := hs) (hpcs := hpcs) (hm := hm) (hc := hc) (m := m) (hd := hd)

/-- `fractionLE_sdoomedTensorMultiJ1L`, for the shape check with any quotient-domain bound `qlog` (`Stark.shapeOkWith`). -/
theorem fractionLE_sdoomedTensorMultiJ1LWith {qlog : Stark.Circuit F → ℕ} [Fintype K] (hheightOk : sys.HeightOk)
    (htwo : sys.maxLogDegree + sys.fri.logBlowup ≤ TwoAdicOps.twoAdicity (F := F))
    {L : ℕ} {εpcs : ℝ} (hεpcs : 0 ≤ εpcs) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2)
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1)
    (hfslots : fslotsBound sys M.extData.d ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (hcommit : sys.fri.commitPowBits ≤ width)
    (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : TwoAdicOps.twoAdicity (F := F) ≤ width)
    (hpcs : ∀ (v : ShardView F EF D K) (hs : SupportedJ M sys v),
      RbrSound ((hs.sup.paramsMulti hcap).rounds + 2)
        (grindDoomed (powBitsMulti sys.fri (scheduleOfShape sys.fri (v.shape M sys)))
          (PcsRbr.doomedTensorMultiJoint (hs.sup.paramsMulti hcap).ldt
            (hs.sup.paramsMulti hcap).shift (starkTensorCoordMulti M sys hs.sup hcap) θ
            (hs.sup.paramsMulti hcap).queries))
        fun _ => εpcs)
    (hlen : chals.length = msgs.length) (m : IMsg F EF D K)
    (hd : sdoomedTensorMultiJ1LWith (qlog := qlog) M sys hcap V θ B msgs chals) :
    FractionLE
      (fun c : UTensorAns K fslots slots width =>
        ¬ sdoomedTensorMultiJ1LWith (qlog := qlog) M sys hcap V θ B (msgs ++ [m]) (chals ++ [c]))
      (roundErrJ1 M sys B L εpcs msgs.length) := by
  have hfpos : 0 < fslots := lt_of_lt_of_le (pos_fslotsBound sys M.extData.d) hfslots
  unfold roundErrJ1
  split_ifs with h0 h1 h2 h3
  · refine (fractionLE_bal_round0 (V := V) hheightOk htwo hfpos hθ0 hθ1 hgap hL h0
      (hlen.trans h0) m).mono_left fun c hc hgood => hc fun pre hdec hpre =>
      ⟨hgood pre hdec hpre, fun h3' => absurd h3' (by rw [List.length_append, h0]; simp)⟩
  · refine (fractionLE_bal_round1 (V := V) hheightOk htwo hfpos hθ0 hθ1 hgap hL h1
      (hlen.trans h1) m (fun pre hdec hpre => (hd pre hdec hpre).1)).mono_left
      fun c hc hgood => hc fun pre hdec hpre =>
      ⟨hgood pre hdec hpre, fun h3' => absurd h3' (by rw [List.length_append, h1]; simp)⟩
  · refine (fractionLE_of_shardMJ1With (qlog := qlog)) (by positivity) (by omega) hlen m hd
      fun pre hdec hpre hdr hh => ?_
    have hok := hpre.header hdr (Array.mem_of_getElem? hh)
    refine (fractionLE_alpha_roundMJ1With (qlog := qlog) (hcap := hcap) (θ := θ) (msgs := msgs ++ [m]) (chals := chals) hfpos
      hθ0 hθ1 hgap hL (v := tViewOf M (msgs ++ [m]) chals hdr) hok.active.le
      (by rw [List.length_append, h2, List.length_singleton])).mono_left
      fun c hc hgood => hc ?_
    rw [tViewOf_append_two hdr (hlen.trans h2) c]
    exact hgood
  · refine (fractionLE_of_shardMJ1With (qlog := qlog)) (by positivity) (by omega) hlen m hd
      fun pre hdec hpre hdr hh => ?_
    rw [rawAt_append_of_ltT m (by omega)] at hh
    have hok := hpre.header hdr (Array.mem_of_getElem? hh)
    refine ((fractionLE_zeta_roundMJ1With (qlog := qlog)) hfpos hθ0 hθ1 hgap hL (v := tViewOf M msgs chals hdr)
      hok.active.le hok.logDegree_le h3 m ((digestsIn m.1).getD 0 default)
      ((hd pre hdec hpre).2 (by omega) hdr hh)).mono_left fun c hc hgood => hc ?_
    rw [tViewOf_append_three hdr h3 (hlen.trans h3) m c]
    exact hgood
  · have h4 : 4 ≤ msgs.length := by omega
    refine (fractionLE_of_shardMJ1With (qlog := qlog)) hεpcs (by omega) hlen m hd fun pre hdec hpre hdr hh => ?_
    rw [rawAt_append_of_ltT m (by omega)] at hh
    have hv := fun c : UTensorAns K fslots slots width =>
      tViewOf_append (M := M) (chals := chals) hdr h4 (by omega) m c
    by_cases hsup : SupportedJ M sys (tViewOf M msgs chals hdr)
    · refine ((fractionLE_pcs_roundMJ1With (qlog := qlog)) hεpcs hfslots hslots hcommit hquery hwidth hsup
        (hpcs _ hsup) h4 hlen m ((hd pre hdec hpre).2 (by omega) hdr hh hsup)).mono_left
        fun c hc hgood => hc ?_
      rw [hv c]
      exact fun _ => hgood
    · refine (FractionLE.false.mono_right hεpcs).mono_left fun c hc => hc ?_
      rw [hv c]
      exact fun hs => absurd hs hsup

/-- **One round of `sdoomedTensorMultiJ1L` (multi-arity single-shard Johnson STARK + LogUp).** -/
theorem fractionLE_sdoomedTensorMultiJ1L [Fintype K] (hheightOk : sys.HeightOk)
    (htwo : sys.maxLogDegree + sys.fri.logBlowup ≤ TwoAdicOps.twoAdicity (F := F))
    {L : ℕ} {εpcs : ℝ} (hεpcs : 0 ≤ εpcs) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2)
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1)
    (hfslots : fslotsBound sys M.extData.d ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (hcommit : sys.fri.commitPowBits ≤ width)
    (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : TwoAdicOps.twoAdicity (F := F) ≤ width)
    (hpcs : ∀ (v : ShardView F EF D K) (hs : SupportedJ M sys v),
      RbrSound ((hs.sup.paramsMulti hcap).rounds + 2)
        (grindDoomed (powBitsMulti sys.fri (scheduleOfShape sys.fri (v.shape M sys)))
          (PcsRbr.doomedTensorMultiJoint (hs.sup.paramsMulti hcap).ldt
            (hs.sup.paramsMulti hcap).shift (starkTensorCoordMulti M sys hs.sup hcap) θ
            (hs.sup.paramsMulti hcap).queries))
        fun _ => εpcs)
    (hlen : chals.length = msgs.length) (m : IMsg F EF D K)
    (hd : sdoomedTensorMultiJ1L M sys hcap V θ B msgs chals) :
    FractionLE
      (fun c : UTensorAns K fslots slots width =>
        ¬ sdoomedTensorMultiJ1L M sys hcap V θ B (msgs ++ [m]) (chals ++ [c]))
      (roundErrJ1 M sys B L εpcs msgs.length) :=
  fractionLE_sdoomedTensorMultiJ1LWith (qlog := Stark.quotientLog) (hheightOk := hheightOk) (htwo := htwo) (hεpcs := hεpcs) (hθ0 := hθ0) (hθ1 := hθ1) (hgap := hgap) (hL := hL) (hfslots := hfslots) (hslots := hslots) (hcommit := hcommit) (hquery := hquery) (hwidth := hwidth) (hpcs := hpcs) (hlen := hlen) (m := m) (hd := hd)

/-- `sdoomedTensorMultiJ1L_nil`, for the shape check with any quotient-domain bound `qlog` (`Stark.shapeOkWith`). -/
theorem sdoomedTensorMultiJ1L_nilWith {qlog : Stark.Circuit F → ℕ} :
    sdoomedTensorMultiJ1LWith (qlog := qlog) (fslots := fslots) (slots := slots) (width := width)
      M sys hcap V θ B [] [] :=
  fun _ _ _ => ⟨fun _ _ => ⟨fun h => absurd h (by simp), fun h => absurd h (by simp)⟩,
    fun h => absurd h (by simp)⟩

/-- The empty transcript is doomed for `sdoomedTensorMultiJ1L`. -/
theorem sdoomedTensorMultiJ1L_nil :
    sdoomedTensorMultiJ1L (fslots := fslots) (slots := slots) (width := width)
      M sys hcap V θ B [] [] :=
  sdoomedTensorMultiJ1L_nilWith (qlog := Stark.quotientLog)

/-- `claimsFailJointMulti_pcsMsgMultiJ1`, for the shape check with any quotient-domain bound `qlog` (`Stark.shapeOkWith`). -/
private theorem claimsFailJointMulti_pcsMsgMultiJ1With {qlog : Stark.Circuit F → ℕ} (hfixed : sys.FixedOk)
    (hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ) {v : ShardView F EF D K}
    (hs : SupportedJ M sys v) (hcheck : v.CheckWith (qlog := qlog) M sys (valuesOf msgs))
    (hZF : v.ShardZFailJ M sys θ (M.baseRows (comOf sys v msgs))) (hoff : v.Off M sys) :
    ClaimsFailJointMulti (hs.sup.paramsMulti hcap).ldt (hs.sup.paramsMulti hcap).shift θ
      (pcsMsgMulti msgs hs.sup hcap 0).claims := by
  obtain ⟨proof, hact, hst1, hst2, hq, haccs, hlog, hshape, hvals, hcons, hzeta⟩ := hcheck
  have hrep : ∀ x : K, M.ext.toModel (rep M x) = x := fun x => Function.surjInv_eq M.surj x
  have heq : starkShape sys M.extData.d proof.active proof.logDegrees = v.shape M sys := by
    unfold ShardView.shape; rw [hact, hlog]
  have hact_ne : ¬ (activeIndices proof.active).isEmpty := by
    have h := hshape
    simp only [Stark.shapeOkWith, Bool.and_eq_true, Bool.not_eq_true'] at h
    exact Bool.eq_false_iff.mp h.1.1.1.1.1.1.1.1.1.2
  have hfl_ne : (v.shape M sys).flatten ≠ [] := by
    rw [← heq]
    exact starkShape_flatten_ne_nil sys M.extData.d hact_ne proof.logDegrees
  have hvalid : scheduleValid sys.fri (v.shape M sys)
      (scheduleOfShape sys.fri (v.shape M sys)) = true :=
    scheduleValid_scheduleOfShape hcap hfl_ne hs.sup.final
  have hbin : ClaimsFailJoint hs.sup.params.ldt hs.sup.params.shift θ
      (hs.sup.params.claims (view M.toFieldModel sys.fri (v.shape M sys)
        (firstMessage (v.commitments sys) (shapePoints (F := F) (v.shape M sys) (rep M v.ζ))
          (valuesOf msgs)))
        (M.baseRows (comOf sys v msgs))) :=
    (claimsFailJoint_pcsMsgTensorJ1With (qlog := qlog)) hfixed hθρ hs
      ⟨proof, hact, hst1, hst2, hq, haccs, hlog, hshape, hvals, hcons, hzeta⟩ hZF hoff
  exact claimsFailJointMulti_of_claimsFailJoint M.toFieldModel sys.fri (v.shape M sys)
    (scheduleOfShape sys.fri (v.shape M sys)) (M.wellFormed sys.fri _ hs.sup.two) hvalid _ _
    (scheduleOfShape_pos hcap) (scheduleOfShape_sum_le hcap) hbin

private theorem claimsFailJointMulti_pcsMsgMultiJ1 (hfixed : sys.FixedOk)
    (hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ) {v : ShardView F EF D K}
    (hs : SupportedJ M sys v) (hcheck : v.Check M sys (valuesOf msgs))
    (hZF : v.ShardZFailJ M sys θ (M.baseRows (comOf sys v msgs))) (hoff : v.Off M sys) :
    ClaimsFailJointMulti (hs.sup.paramsMulti hcap).ldt (hs.sup.paramsMulti hcap).shift θ
      (pcsMsgMulti msgs hs.sup hcap 0).claims :=
  claimsFailJointMulti_pcsMsgMultiJ1With (qlog := Stark.quotientLog) (hfixed := hfixed) (hθρ := hθρ) (hs := hs) (hcheck := hcheck) (hZF := hZF) (hoff := hoff)

/-- `good_and_bal_of_sdoomedTensorMultiJ1L`, for the shape check with any quotient-domain bound `qlog` (`Stark.shapeOkWith`). -/
theorem good_and_bal_of_sdoomedTensorMultiJ1LWith {qlog : Stark.Circuit F → ℕ} (hfixed : sys.FixedOk)
    (hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ)
    (hd : sdoomedTensorMultiJ1LWith (qlog := qlog) M sys hcap V θ B msgs chals)
    {pre : BatchPreamble F D} (hdec : V.dec0 (rawAt msgs 0) = some pre) (hpre : PreOk sys B pre)
    {hdr : ShardHeader F D} (hhdr : pre.headers[V.shard (rawAt msgs 2)]? = some hdr)
    (hs : SupportedJ M sys (tViewOf M msgs chals hdr))
    (hlen : msgs.length = 4 + ((hs.sup.paramsMulti hcap).rounds + 2))
    (hcheck : (tViewOf M msgs chals hdr).CheckWith (qlog := qlog) M sys (valuesOf msgs))
    (hpow : PowPasses (pcsTTensorMulti msgs chals hs.sup hcap
      ((hs.sup.paramsMulti hcap).rounds + 2)))
    (hacc : AcceptsTensorMulti (hs.sup.paramsMulti hcap).ldt (hs.sup.paramsMulti hcap).shift
      (starkTensorCoordMulti M sys hs.sup hcap)
      (ungrind (pcsTTensorMulti msgs chals hs.sup hcap ((hs.sup.paramsMulti hcap).rounds + 2)))) :
    ¬ (tViewOf M msgs chals hdr).ShardCFailJ M sys θ
        (M.baseRows (comOf sys (tViewOf M msgs chals hdr) msgs)) ∧
      (pre.headers = #[hdr] →
        ∀ U : ShardTuple sys hdr.active w01 K,
          InShardBall M sys (M.baseRows (comAt msgs 0)) hdr.active hdr.logDegrees
            hdr.stage1Commit default default θ w01 U →
          ¬ Balanced (allTupleItems M sys pre hdr U) →
          ((balPoly (allTupleItems M sys pre hdr U)).eval (C (tFieldAt chals 0))).eval
            (tFieldAt chals 1) ≠ 0) := by
  refine ⟨fun hCF => ?_, fun h1 => ((hd pre hdec hpre).1 hdr h1).2 (by omega)⟩
  obtain ⟨hZF, hP⟩ := ((hd pre hdec hpre).2 (by omega) hdr hhdr hs hCF).2 (by omega)
  have hgd := (pcsDoomedTensorMultiJointJ_iff (n := (hs.sup.paramsMulti hcap).rounds + 2)
    (by omega)).mp (hP (by omega) hcheck)
  have hfail : ClaimsFailJointMulti (hs.sup.paramsMulti hcap).ldt (hs.sup.paramsMulti hcap).shift θ
      (claimsOf (ungrind (pcsTTensorMulti msgs chals hs.sup hcap
        ((hs.sup.paramsMulti hcap).rounds + 2)))) := by
    rw [claimsOf_ungrind_pcsTTensorMultiJ hs.sup ((hs.sup.paramsMulti hcap).rounds + 1)]
    exact (claimsFailJointMulti_pcsMsgMultiJ1With (qlog := qlog)) hfixed hθρ hs hcheck hZF.1 hZF.2
  exact not_grindDoomedTensorMultiJoint_of_accepts _ hpow hfail hacc hgd

/-- **An accepted doomed multi-arity transcript has BOTH `¬ ShardCFailJ` AND `balPoly ≠ 0` at
`(β, γ)` for every unbalanced `w01` tuple in the shard's pullback Johnson ball.** -/
theorem good_and_bal_of_sdoomedTensorMultiJ1L (hfixed : sys.FixedOk)
    (hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ)
    (hd : sdoomedTensorMultiJ1L M sys hcap V θ B msgs chals)
    {pre : BatchPreamble F D} (hdec : V.dec0 (rawAt msgs 0) = some pre) (hpre : PreOk sys B pre)
    {hdr : ShardHeader F D} (hhdr : pre.headers[V.shard (rawAt msgs 2)]? = some hdr)
    (hs : SupportedJ M sys (tViewOf M msgs chals hdr))
    (hlen : msgs.length = 4 + ((hs.sup.paramsMulti hcap).rounds + 2))
    (hcheck : (tViewOf M msgs chals hdr).Check M sys (valuesOf msgs))
    (hpow : PowPasses (pcsTTensorMulti msgs chals hs.sup hcap
      ((hs.sup.paramsMulti hcap).rounds + 2)))
    (hacc : AcceptsTensorMulti (hs.sup.paramsMulti hcap).ldt (hs.sup.paramsMulti hcap).shift
      (starkTensorCoordMulti M sys hs.sup hcap)
      (ungrind (pcsTTensorMulti msgs chals hs.sup hcap ((hs.sup.paramsMulti hcap).rounds + 2)))) :
    ¬ (tViewOf M msgs chals hdr).ShardCFailJ M sys θ
        (M.baseRows (comOf sys (tViewOf M msgs chals hdr) msgs)) ∧
      (pre.headers = #[hdr] →
        ∀ U : ShardTuple sys hdr.active w01 K,
          InShardBall M sys (M.baseRows (comAt msgs 0)) hdr.active hdr.logDegrees
            hdr.stage1Commit default default θ w01 U →
          ¬ Balanced (allTupleItems M sys pre hdr U) →
          ((balPoly (allTupleItems M sys pre hdr U)).eval (C (tFieldAt chals 0))).eval
            (tFieldAt chals 1) ≠ 0) :=
  good_and_bal_of_sdoomedTensorMultiJ1LWith (qlog := Stark.quotientLog) (hfixed := hfixed) (hθρ := hθρ) (hd := hd) (hdec := hdec) (hpre := hpre) (hhdr := hhdr) (hs := hs) (hlen := hlen) (hcheck := hcheck) (hpow := hpow) (hacc := hacc)

omit [Inhabited D] [DecidableEq D] in
/-- Reduction to nonempty shapes for joint multi-arity tensor PCS `RbrSound`. -/
theorem rbrSound_pcsTensorMultiJointJ_of_nonempty [Fintype K] {εpcs : ℝ} (hεpcs : 0 ≤ εpcs)
    (hθ1 : θ ≤ 1) (v : ShardView F EF D K) (hs : SupportedJ M sys v)
    (h : (v.shape M sys).flatten ≠ [] →
      RbrSound ((hs.sup.paramsMulti hcap).rounds + 2)
        (grindDoomed (powBitsMulti sys.fri (scheduleOfShape sys.fri (v.shape M sys)))
          (PcsRbr.doomedTensorMultiJoint (hs.sup.paramsMulti hcap).ldt
            (hs.sup.paramsMulti hcap).shift (starkTensorCoordMulti M sys hs.sup hcap) θ
            (hs.sup.paramsMulti hcap).queries))
        fun _ => εpcs) :
    RbrSound ((hs.sup.paramsMulti hcap).rounds + 2)
      (grindDoomed (powBitsMulti sys.fri (scheduleOfShape sys.fri (v.shape M sys)))
        (PcsRbr.doomedTensorMultiJoint (hs.sup.paramsMulti hcap).ldt
          (hs.sup.paramsMulti hcap).shift (starkTensorCoordMulti M sys hs.sup hcap) θ
          (hs.sup.paramsMulti hcap).queries))
      fun _ => εpcs := by
  by_cases hne : (v.shape M sys).flatten = []
  swap
  · exact h hne
  have hnil : claimRefs sys.fri.logBlowup (v.shape M sys) = [] := by
    have hlen_p : (pointRefs sys.fri.logBlowup (v.shape M sys)).length = 0 := by
      rw [length_pointRefs_eq, hne]; rfl
    have hpnil : pointRefs sys.fri.logBlowup (v.shape M sys) = [] :=
      List.eq_nil_of_length_eq_zero hlen_p
    simp [claimRefs, hpnil]
  have hzero : ∀ j, (hs.sup.paramsMulti hcap).numClaims j = 0 := fun j => by
    show (levelClaims sys.fri.logBlowup (v.shape M sys) _ _).length = 0
    rw [levelClaims, hnil]; rfl
  intro i hi t msg hd
  refine (FractionLE.false.mono_right hεpcs).mono_left fun c hc => hc fun _ =>
    doomedTensorMultiJoint_of_not_claimsFailJoint ?_
  intro hfail
  refine hfail ⟨(hs.sup.paramsMulti hcap).ldt.domain 0, Finset.Subset.refl _,
    mul_le_of_le_one_left (Nat.cast_nonneg _) hθ1, fun j _ k => ?_⟩
  exact absurd (lt_of_lt_of_eq k.isLt (hzero j)) (Nat.not_lt_zero _)

end MultiJ1

end Cryptix.CertiFRI.Exec.Stark

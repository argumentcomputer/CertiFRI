import CryptixProofs.CertiFRI.Exec.Stark.StateTensor
import CryptixProofs.CertiFRI.Exec.Stark.Link

/-!
# The Johnson-regime state function of the tensor-batched STARK (`sdoomedTensorJL`)

Johnson-regime counterpart of `Exec/Stark/StateTensor.lean`. The unique-decoding state function
follows one decoded polynomial per column (`StarkModel.colPoly`), which needs the unique-decoding
margin `StrictMargin`; beyond the unique-decoding radius it is vacuous. Here the shard events are
the per-circuit **Johnson-ball** events of `Exec/Stark/JohnsonBall.lean`:

* `CFailJ`: some active circuit fails some constraint for *every* tuple of its Johnson ball;
* `AFailJ`: … has a non-zero folded constraint for every tuple of its Johnson ball;
* `ZFailJ`: … fails the check at `ζ` for every tuple (with quotient) of its Johnson ball.

The shape support `SupportedJ` carries no decoding margin (it is `Supported` at the trivial
agreement `1`, whose margin holds for every blowup `≥ 2`) together with the **runtime tensor cap**
`kCol + kOpen ≤ 32` enforced by the executable verifier (`tensorCapOk`), so that the unconditional
full-Goldilocks Johnson PCS theorems apply to every supported shard.

## Main results

* `rbrSound_sdoomedTensorJ`: round-by-round soundness with errors `0, 0`
  (lookup challenges: no lookup claim is made in the Johnson regime),
  `L * (constraintBound - 1) / |K|` (`α`), `L * zetaBound / |K| + cosetBound / |K|` (`ζ`), and
  `εpcs` (the tensor PCS rounds), for a Johnson list bound `L` — **independently of the number of
  circuits, their heights, and the number of shards**.
* `good_of_sdoomedTensorJL`: an accepted doomed transcript has, for every active circuit, a tuple
  of its Johnson ball satisfying every constraint (`¬ CFailJ`).
-/

namespace Cryptix.CertiFRI.Exec.Stark

open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.PcsRbr Polynomial

variable {F EF D K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Field K] [DecidableEq K] [Inhabited D] [DecidableEq D]

section StateTensorJ

variable {fslots slots width : ℕ}

/-- **Shape support in the Johnson regime**: the shape conditions of `Supported` (at the trivial
agreement `1`, so no decoding margin) and the runtime tensor cap of the executable verifier. -/
structure SupportedJ (M : StarkModel F EF K) (sys : System F D) (v : ShardView F EF D K) :
    Prop where
  /-- The shape conditions (two-adicity, final height, activation bitmap, height bound). -/
  sup : Supported M sys 1 v
  /-- The runtime tensor cap enforced by `tensorCapOk`. -/
  cap : tensorNumChallenges (maxWidth (v.shape M sys)) +
      tensorNumChallenges (maxOpeningsPerHeight sys.fri.logBlowup (v.shape M sys)) ≤
    defaultTensorChallengeCap

/-- Some active circuit of the shard fails some constraint for every tuple of its Johnson ball. -/
def ShardView.CFailJ (M : StarkModel F EF K) (sys : System F D) (θ : ℝ)
    (v : ShardView F EF D K) (com : Compiled.Committed K D) : Prop :=
  ConstraintFailJ M sys θ com v.hdr.active v.hdr.logDegrees v.hdr.stage1Commit v.stage2 v.quot
    v.β v.γ (M.ext.toModel v.acc0) (v.accs.map M.ext.toModel)

/-- Some active circuit of the shard has a non-zero folded constraint for every tuple of its
Johnson ball. -/
def ShardView.AFailJ (M : StarkModel F EF K) (sys : System F D) (θ : ℝ)
    (v : ShardView F EF D K) (com : Compiled.Committed K D) : Prop :=
  AlphaFailJ M sys θ com v.hdr.active v.hdr.logDegrees v.hdr.stage1Commit v.stage2 v.quot
    v.β v.γ (M.ext.toModel v.acc0) (v.accs.map M.ext.toModel) v.α

/-- Some active circuit of the shard fails the check at `ζ` for every tuple of its Johnson ball. -/
def ShardView.ZFailJ (M : StarkModel F EF K) (sys : System F D) (θ : ℝ)
    (v : ShardView F EF D K) (com : Compiled.Committed K D) : Prop :=
  ZetaFailJ M sys θ com v.hdr.active v.hdr.logDegrees v.hdr.stage1Commit v.stage2 v.quot
    v.β v.γ (M.ext.toModel v.acc0) (v.accs.map M.ext.toModel) v.α v.ζ

/-- The tensor-batched opening protocol of a shard is in its doomed state at agreement `θ`. -/
def PcsDoomedTensorJ {M : StarkModel F EF K} {sys : System F D} (θ : ℝ)
    (msgs : List (IMsg F EF D K)) (chals : List (UTensorAns K fslots slots width))
    {v : ShardView F EF D K} (hs : SupportedJ M sys v) : Prop :=
  grindDoomed (powBits sys.fri (v.shape M sys))
    (PcsRbr.doomedTensor hs.sup.params.ldt hs.sup.params.shift (starkTensorCoord M sys hs.sup)
      θ hs.sup.params.queries)
    (min (msgs.length - 4) (hs.sup.params.rounds + 2))
    (pcsTTensor msgs chals hs.sup (min (msgs.length - 4) (hs.sup.params.rounds + 2)))

/-- The part of the Johnson state function about one shard. -/
def shardDoomedTensorJ {M : StarkModel F EF K} {sys : System F D} (θ : ℝ)
    (msgs : List (IMsg F EF D K)) (chals : List (UTensorAns K fslots slots width))
    {v : ShardView F EF D K} (hs : SupportedJ M sys v) : Prop :=
  v.CFailJ M sys θ (M.baseRows (comOf sys v msgs)) →
    (msgs.length = 3 → v.AFailJ M sys θ (M.baseRows (comOf sys v msgs))) ∧
    (4 ≤ msgs.length → (v.ZFailJ M sys θ (M.baseRows (comOf sys v msgs)) ∧ v.Off M sys) ∧
      (5 ≤ msgs.length → v.Check M sys (valuesOf msgs) → PcsDoomedTensorJ θ msgs chals hs))

/-- **The Johnson-regime tensor STARK state function**, on messages and challenges. -/
def sdoomedTensorJL (M : StarkModel F EF K) (sys : System F D) (V : Variant F EF D) (θ : ℝ)
    (B : Bounds) (msgs : List (IMsg F EF D K)) (chals : List (UTensorAns K fslots slots width)) :
    Prop :=
  ∀ pre, V.dec0 (rawAt msgs 0) = some pre → PreOk sys B pre →
    (3 ≤ msgs.length → ∀ hdr, pre.headers[V.shard (rawAt msgs 2)]? = some hdr →
      ∀ hs : SupportedJ M sys (tViewOf M msgs chals hdr), shardDoomedTensorJ θ msgs chals hs)

/-- The Johnson-regime round errors: no lookup claim (`0, 0`), the Johnson factor `L` on the
constraint and out-of-domain challenges, and the tensor PCS error. -/
noncomputable def roundErrJ [Fintype K] (M : StarkModel F EF K) (sys : System F D) (L : ℕ)
    (εpcs : ℝ) (i : ℕ) : ℝ :=
  if i < 2 then 0
  else if i = 2 then L * ((constraintBound sys M.extData.d - 1 : ℕ) / Fintype.card K)
  else if i = 3 then L * (zetaBound sys / Fintype.card K) + cosetBound sys / Fintype.card K
  else εpcs

variable {M : StarkModel F EF K} {sys : System F D} {V : Variant F EF D} {θ : ℝ} {B : Bounds}
  {msgs : List (IMsg F EF D K)} {chals : List (UTensorAns K fslots slots width)}

omit [Inhabited D] [DecidableEq D] in
/-- `SupportedJ` only depends on the header of the view. -/
theorem supportedJ_congr {v v' : ShardView F EF D K} (h : v.hdr = v'.hdr)
    (hs : SupportedJ M sys v) : SupportedJ M sys v' := by
  have hsh : v'.shape M sys = v.shape M sys := by unfold ShardView.shape; rw [h]
  obtain ⟨⟨htwo, hfinal, hmargin, hact, hheight⟩, hcap⟩ := hs
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [hsh]; exact htwo
  · rw [hsh]; exact hfinal
  · rw [hsh]; exact hmargin
  · rw [← h]; exact hact
  · rw [hsh]; exact hheight
  · rw [hsh]; exact hcap

private theorem pcsDoomedTensorJ_iff {v : ShardView F EF D K} {hs : SupportedJ M sys v} {n : ℕ}
    (hn : min (msgs.length - 4) (hs.sup.params.rounds + 2) = n) :
    PcsDoomedTensorJ θ msgs chals hs ↔
      grindDoomed (powBits sys.fri (v.shape M sys))
        (PcsRbr.doomedTensor hs.sup.params.ldt hs.sup.params.shift
          (starkTensorCoord M sys hs.sup) θ hs.sup.params.queries) n
        (pcsTTensor msgs chals hs.sup n) := by
  subst hn; rfl

private theorem shardDoomedTensorJ_three {v : ShardView F EF D K} {hs : SupportedJ M sys v}
    (hm : msgs.length = 3) :
    shardDoomedTensorJ θ msgs chals hs ↔
      (v.CFailJ M sys θ (M.baseRows (comOf sys v msgs)) →
        v.AFailJ M sys θ (M.baseRows (comOf sys v msgs))) := by
  unfold shardDoomedTensorJ
  exact ⟨fun h hcf => (h hcf).1 hm,
    fun h hcf => ⟨fun _ => h hcf, fun h4 => absurd h4 (by omega)⟩⟩

private theorem shardDoomedTensorJ_four {v : ShardView F EF D K} {hs : SupportedJ M sys v}
    (hm : msgs.length = 4) :
    shardDoomedTensorJ θ msgs chals hs ↔
      (v.CFailJ M sys θ (M.baseRows (comOf sys v msgs)) →
        v.ZFailJ M sys θ (M.baseRows (comOf sys v msgs)) ∧ v.Off M sys) := by
  unfold shardDoomedTensorJ
  exact ⟨fun h hcf => ((h hcf).2 (by omega)).1,
    fun h hcf => ⟨fun h3 => absurd h3 (by omega),
      fun _ => ⟨h hcf, fun h5 => absurd h5 (by omega)⟩⟩⟩

private theorem shardDoomedTensorJ_of_five_le {v : ShardView F EF D K} {hs : SupportedJ M sys v}
    (hm : 5 ≤ msgs.length) :
    shardDoomedTensorJ θ msgs chals hs ↔
      (v.CFailJ M sys θ (M.baseRows (comOf sys v msgs)) →
        (v.ZFailJ M sys θ (M.baseRows (comOf sys v msgs)) ∧ v.Off M sys) ∧
          (v.Check M sys (valuesOf msgs) → PcsDoomedTensorJ θ msgs chals hs)) := by
  unfold shardDoomedTensorJ
  exact ⟨fun h hcf => ⟨((h hcf).2 (by omega)).1, ((h hcf).2 (by omega)).2 hm⟩,
    fun h hcf => ⟨fun h3 => absurd h3 (by omega), fun _ => ⟨(h hcf).1, fun _ => (h hcf).2⟩⟩⟩

/-! ### Round-by-round soundness -/

private theorem sdoomedTensorJL_short (hm : msgs.length < 3) :
    sdoomedTensorJL M sys V θ B msgs chals :=
  fun _ _ _ h => absurd h (by omega)

private theorem fractionLE_of_shardTJ [Fintype K] {ε : ℝ} (h0 : 0 ≤ ε) (hm : 1 ≤ msgs.length)
    (m : IMsg F EF D K)
    (h : ∀ pre, V.dec0 (rawAt msgs 0) = some pre → PreOk sys B pre →
      ∀ hdr, pre.headers[V.shard (rawAt (msgs ++ [m]) 2)]? = some hdr →
        FractionLE
          (fun c : UTensorAns K fslots slots width =>
            ¬ ∀ hs : SupportedJ M sys (tViewOf M (msgs ++ [m]) (chals ++ [c]) hdr),
              shardDoomedTensorJ θ (msgs ++ [m]) (chals ++ [c]) hs) ε) :
    FractionLE
      (fun c : UTensorAns K fslots slots width =>
        ¬ sdoomedTensorJL M sys V θ B (msgs ++ [m]) (chals ++ [c])) ε := by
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

private theorem fractionLE_alpha_roundTJ [Fintype K] (hfpos : 0 < fslots) {L : ℕ}
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2)
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1)
    {v : ShardView F EF D K} (hact : v.hdr.active.size ≤ sys.circuits.size)
    (hm : msgs.length = 3) :
    FractionLE
      (fun c : UTensorAns K fslots slots width =>
        ¬ ∀ hs : SupportedJ M sys { v with α := c.field },
          shardDoomedTensorJ θ msgs (chals ++ [c]) hs)
      (L * ((constraintBound sys M.extData.d - 1 : ℕ) / Fintype.card K)) := by
  have hnone : FractionLE (fun _ : UTensorAns K fslots slots width => False)
      (L * ((constraintBound sys M.extData.d - 1 : ℕ) / Fintype.card K)) :=
    FractionLE.false.mono_right (by positivity)
  by_cases htwo : logMaxHeight sys.fri.logBlowup (v.shape M sys) ≤ TwoAdicOps.twoAdicity (F := F)
  swap
  · exact hnone.mono_left fun c hc => hc fun hs => absurd hs.sup.two htwo
  by_cases hCF : v.CFailJ M sys θ (M.baseRows (comOf sys v msgs))
  · refine (fractionLE_tensorField hfpos
      (fractionLE_alphaFailJ hθ0 hθ1 hgap hL htwo hact hCF)).mono_left
      fun c hc hAF => hc fun hs => ?_
    exact (shardDoomedTensorJ_three hm).mpr fun _ => hAF
  · exact hnone.mono_left fun c hc => hc fun hs =>
      (shardDoomedTensorJ_three hm).mpr fun hcf => absurd hcf hCF

omit [Inhabited D] [DecidableEq D] in
/-- `CFailJ` reads the commitments to the main, fixed and lookup traces only. -/
theorem cFailJ_congr {v : ShardView F EF D K} {com com' : Compiled.Committed K D}
    (q : D) (h1 : com v.hdr.stage1Commit = com' v.hdr.stage1Commit)
    (h2 : com v.stage2 = com' v.stage2)
    (h3 : ∀ root, sys.preprocessedCommit = some root → com root = com' root) :
    v.CFailJ M sys θ com ↔ ({ v with quot := q } : ShardView F EF D K).CFailJ M sys θ com' := by
  unfold ShardView.CFailJ ConstraintFailJ
  exact exists_congr fun p => and_congr_right fun _ => forall_congr' fun w =>
    imp_congr_left (inBall_quot_congr h1 h2 h3)

omit [Inhabited D] [DecidableEq D] in
/-- `AFailJ` reads the commitments to the main, fixed and lookup traces only. -/
theorem aFailJ_congr {v : ShardView F EF D K} {com com' : Compiled.Committed K D}
    (q : D) (ζ : K) (h1 : com v.hdr.stage1Commit = com' v.hdr.stage1Commit)
    (h2 : com v.stage2 = com' v.stage2)
    (h3 : ∀ root, sys.preprocessedCommit = some root → com root = com' root) :
    v.AFailJ M sys θ com ↔
      ({ v with quot := q, ζ := ζ } : ShardView F EF D K).AFailJ M sys θ com' := by
  unfold ShardView.AFailJ AlphaFailJ
  exact exists_congr fun p => and_congr_right fun _ => forall_congr' fun w =>
    imp_congr_left (inBall_quot_congr h1 h2 h3)

private theorem fractionLE_zeta_roundTJ [Fintype K] (hfpos : 0 < fslots) {L : ℕ}
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2)
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1)
    {v : ShardView F EF D K} (hact : v.hdr.active.size ≤ sys.circuits.size)
    (hdeg : ∀ pos, v.hdr.logDegrees.getD pos 0 ≤ sys.maxLogDegree) (hm : msgs.length = 3)
    (m : IMsg F EF D K) (q : D) (hd : ∀ hs : SupportedJ M sys v, shardDoomedTensorJ θ msgs chals hs) :
    FractionLE
      (fun c : UTensorAns K fslots slots width =>
        ¬ ∀ hs : SupportedJ M sys { v with quot := q, ζ := c.field },
          shardDoomedTensorJ θ (msgs ++ [m]) (chals ++ [c]) hs)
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
  by_cases hCF : v.CFailJ M sys θ (M.baseRows (comOf sys v msgs))
  swap
  · refine hnone.mono_left fun c hc => hc fun hs => ?_
    refine (shardDoomedTensorJ_four hlen).mpr fun hcf => ?_
    exact absurd ((cFailJ_congr (θ := θ) (v := v) q h1.symm h2.symm
      fun root hroot => (h3 root hroot).symm).mpr hcf) hCF
  have hAF0 := (shardDoomedTensorJ_three hm).mp (hd hsup) hCF
  have htwo := hsup.sup.two
  refine ((fractionLE_tensorField hfpos
    ((fractionLE_zetaFailJ (com := M.baseRows (comOf sys v (msgs ++ [m]))) (quot := q)
      (α := v.α) hθ0 hθ1 hgap hL htwo hact hdeg
      ((aFailJ_congr (v := v) q v.ζ h1.symm h2.symm fun root hroot => (h3 root hroot).symm).mp
        hAF0)).or
    (fractionLE_offCosets hsup.sup.active hsup.sup.height hsup.sup.two))).mono_left
    fun c hc => ?_).mono_right (le_of_eq rfl)
  by_contra hno
  rw [not_or, not_not, not_not] at hno
  exact hc fun hs => (shardDoomedTensorJ_four hlen).mpr fun _ => hno

private theorem fractionLE_pcs_roundTJ [Fintype K] {εpcs : ℝ} (hεpcs : 0 ≤ εpcs)
    (hfslots : fslotsBound sys M.extData.d ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (hcommit : sys.fri.commitPowBits ≤ width)
    (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : TwoAdicOps.twoAdicity (F := F) ≤ width) {v : ShardView F EF D K}
    (hs : SupportedJ M sys v)
    (hpcs : RbrSound (hs.sup.params.rounds + 2)
      (grindDoomed (powBits sys.fri (v.shape M sys))
        (PcsRbr.doomedTensor hs.sup.params.ldt hs.sup.params.shift
          (starkTensorCoord M sys hs.sup) θ hs.sup.params.queries))
      fun _ => εpcs)
    (hm : 4 ≤ msgs.length) (hc : chals.length = msgs.length) (m : IMsg F EF D K)
    (hd : shardDoomedTensorJ θ msgs chals hs) :
    FractionLE
      (fun c : UTensorAns K fslots slots width =>
        ¬ shardDoomedTensorJ θ (msgs ++ [m]) (chals ++ [c]) hs) εpcs := by
  have hnone : FractionLE (fun _ : UTensorAns K fslots slots width => False) εpcs :=
    FractionLE.false.mono_right hεpcs
  have hlen : (msgs ++ [m]).length = msgs.length + 1 := by
    rw [List.length_append, List.length_singleton]
  have hcom : comOf sys v (msgs ++ [m]) = comOf sys v msgs := comOf_appendT sys v hm m
  by_cases hCF : v.CFailJ M sys θ (M.baseRows (comOf sys v msgs))
  swap
  · refine hnone.mono_left fun c hc' => hc' fun hcf => ?_
    rw [hcom] at hcf; exact absurd hcf hCF
  obtain ⟨hZF, hP⟩ := (hd hCF).2 hm
  have hZF' : v.ZFailJ M sys θ (M.baseRows (comOf sys v (msgs ++ [m]))) ∧ v.Off M sys := by
    rw [hcom]; exact hZF
  by_cases hCk : v.Check M sys (valuesOf (msgs ++ [m]))
  swap
  · exact hnone.mono_left fun c hc' => hc' ((shardDoomedTensorJ_of_five_le (by omega)).mpr
      fun _ => ⟨hZF', fun hck => absurd hck hCk⟩)
  rcases Nat.lt_or_ge (msgs.length - 4) (hs.sup.params.rounds + 2) with hj | hj
  · obtain ⟨j, hj'⟩ : ∃ j, msgs.length = 4 + j := ⟨msgs.length - 4, by omega⟩
    have hdoom : grindDoomed (powBits sys.fri (v.shape M sys))
        (PcsRbr.doomedTensor hs.sup.params.ldt hs.sup.params.shift
          (starkTensorCoord M sys hs.sup) θ hs.sup.params.queries) j
        (pcsTTensor msgs chals hs.sup j) := by
      rcases Nat.eq_zero_or_pos j with rfl | hpos
      · exact grindDoomed_nil (doomedTensor_zero _ _ _ _ _ _)
      · have h5 : 5 ≤ msgs.length := by omega
        rw [valuesOf_appendT h5 m] at hCk
        exact (pcsDoomedTensorJ_iff (by omega)).mp (hP h5 hCk)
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
    refine (shardDoomedTensorJ_of_five_le (by omega)).mpr fun _ => ⟨hZF', fun _ => ?_⟩
    refine (pcsDoomedTensorJ_iff (n := j + 1) (by omega)).mpr ?_
    rw [pcsTTensor_append_succ hs.sup m c hj' (hc.trans hj')]
    exact hgd
  · have h5 : 5 ≤ msgs.length := by omega
    refine hnone.mono_left fun c hc' => hc' ?_
    refine (shardDoomedTensorJ_of_five_le (by omega)).mpr fun _ => ⟨hZF', fun hck => ?_⟩
    rw [valuesOf_appendT h5 m] at hck
    refine (pcsDoomedTensorJ_iff (n := hs.sup.params.rounds + 2) (by omega)).mpr ?_
    rw [pcsTTensor_append hs.sup m c (hs.sup.params.rounds + 2) (by omega) (by omega)]
    exact (pcsDoomedTensorJ_iff (by omega)).mp (hP h5 hck)

/-- **One round of the Johnson-regime tensor STARK state function.** -/
theorem fractionLE_sdoomedTensorJL [Fintype K] {L : ℕ} {εpcs : ℝ} (hεpcs : 0 ≤ εpcs)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2)
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1)
    (hfslots : fslotsBound sys M.extData.d ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (hcommit : sys.fri.commitPowBits ≤ width)
    (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : TwoAdicOps.twoAdicity (F := F) ≤ width)
    (hpcs : ∀ (v : ShardView F EF D K) (hs : SupportedJ M sys v),
      RbrSound (hs.sup.params.rounds + 2)
        (grindDoomed (powBits sys.fri (v.shape M sys))
          (PcsRbr.doomedTensor hs.sup.params.ldt hs.sup.params.shift
            (starkTensorCoord M sys hs.sup) θ hs.sup.params.queries))
        fun _ => εpcs)
    (hlen : chals.length = msgs.length) (m : IMsg F EF D K)
    (hd : sdoomedTensorJL M sys V θ B msgs chals) :
    FractionLE
      (fun c : UTensorAns K fslots slots width =>
        ¬ sdoomedTensorJL M sys V θ B (msgs ++ [m]) (chals ++ [c]))
      (roundErrJ M sys L εpcs msgs.length) := by
  have hfpos : 0 < fslots := lt_of_lt_of_le (pos_fslotsBound sys M.extData.d) hfslots
  unfold roundErrJ
  split_ifs with h01 h2 h3
  · refine (FractionLE.false.mono_right le_rfl).mono_left fun c hc => hc ?_
    exact sdoomedTensorJL_short (by rw [List.length_append, List.length_singleton]; omega)
  · refine fractionLE_of_shardTJ (by positivity) (by omega) m
      fun pre hdec hpre hdr hh => ?_
    have hok := hpre.header hdr (Array.mem_of_getElem? hh)
    refine (fractionLE_alpha_roundTJ (θ := θ) (msgs := msgs ++ [m]) (chals := chals) hfpos
      hθ0 hθ1 hgap hL (v := tViewOf M (msgs ++ [m]) chals hdr) hok.active.le
      (by rw [List.length_append, h2, List.length_singleton])).mono_left
      fun c hc hgood => hc ?_
    rw [tViewOf_append_two hdr (hlen.trans h2) c]
    exact hgood
  · refine fractionLE_of_shardTJ (by positivity) (by omega) m
      fun pre hdec hpre hdr hh => ?_
    rw [rawAt_append_of_ltT m (by omega)] at hh
    have hok := hpre.header hdr (Array.mem_of_getElem? hh)
    refine (fractionLE_zeta_roundTJ hfpos hθ0 hθ1 hgap hL (v := tViewOf M msgs chals hdr)
      hok.active.le hok.logDegree_le h3 m ((digestsIn m.1).getD 0 default)
      ((hd pre hdec hpre) (by omega) hdr hh)).mono_left fun c hc hgood => hc ?_
    rw [tViewOf_append_three hdr h3 (hlen.trans h3) m c]
    exact hgood
  · have h4 : 4 ≤ msgs.length := by omega
    refine fractionLE_of_shardTJ hεpcs (by omega) m fun pre hdec hpre hdr hh => ?_
    rw [rawAt_append_of_ltT m (by omega)] at hh
    have hv := fun c : UTensorAns K fslots slots width =>
      tViewOf_append (M := M) (chals := chals) hdr h4 (by omega) m c
    by_cases hsup : SupportedJ M sys (tViewOf M msgs chals hdr)
    · refine (fractionLE_pcs_roundTJ hεpcs hfslots hslots hcommit hquery hwidth hsup
        (hpcs _ hsup) h4 hlen m ((hd pre hdec hpre) (by omega) hdr hh hsup)).mono_left
        fun c hc hgood => hc ?_
      rw [hv c]
      exact fun _ => hgood
    · refine (FractionLE.false.mono_right hεpcs).mono_left fun c hc => hc ?_
      rw [hv c]
      exact fun hs => absurd hs hsup

/-- The empty Johnson-regime tensor STARK transcript is doomed. -/
theorem sdoomedTensorJL_nil :
    sdoomedTensorJL (fslots := fslots) (slots := slots) (width := width) M sys V θ B [] [] :=
  sdoomedTensorJL_short (by simp)

/-! ### The accepted transcript -/

omit [Field K] [DecidableEq K] [Inhabited D] [DecidableEq D] in
private theorem map_commitment_openingClaimsTJ (v : ShardView F EF D K)
    (proof : Proof F EF D Unit Unit) (ζ : EF) (h1 : proof.stage1Commit = v.hdr.stage1Commit)
    (h2 : proof.stage2Commit = v.stage2) (h3 : proof.quotientCommit = v.quot) :
    (openingClaims sys proof ζ).map (·.commitment) = v.commitments sys := by
  unfold openingClaims ShardView.commitments
  rw [h1, h2, h3]
  cases sys.preprocessedCommit <;> simp

private theorem claimsFail_pcsMsgTensorJ (hfixed : sys.FixedOk)
    (hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ) (hθ1 : θ ≤ 1) {v : ShardView F EF D K}
    (hs : SupportedJ M sys v) (hcheck : v.Check M sys (valuesOf msgs))
    (hZF : v.ZFailJ M sys θ (M.baseRows (comOf sys v msgs))) (hoff : v.Off M sys) :
    ClaimsFail hs.sup.params.ldt hs.sup.params.shift θ (pcsMsg msgs hs.sup 0).claims := by
  obtain ⟨proof, hact, hst1, hst2, hq, haccs, hlog, hshape, hvals, hcons, hzeta⟩ := hcheck
  have hrep : ∀ x : K, M.ext.toModel (rep M x) = x := fun x => Function.surjInv_eq M.surj x
  have heq : starkShape sys M.extData.d proof.active proof.logDegrees = v.shape M sys := by
    unfold ShardView.shape; rw [hact, hlog]
  have key : ∀ (shape : ClaimShape)
      (htwo : logMaxHeight sys.fri.logBlowup shape ≤ TwoAdicOps.twoAdicity (F := F)),
      shape = v.shape M sys →
      ClaimsFail (modelParams M.toFieldModel sys.fri shape (M.wellFormed sys.fri _ htwo)).ldt
        (modelParams M.toFieldModel sys.fri shape (M.wellFormed sys.fri _ htwo)).shift θ
        ((modelParams M.toFieldModel sys.fri shape (M.wellFormed sys.fri _ htwo)).claims
          (view M.toFieldModel sys.fri shape
            (firstMessage (v.commitments sys) (shapePoints (F := F) shape (rep M v.ζ))
              (valuesOf msgs)))
          (M.baseRows (comOf sys v msgs))) →
      ClaimsFail hs.sup.params.ldt hs.sup.params.shift θ (pcsMsg msgs hs.sup 0).claims := by
    intro shape htwo h; subst h; exact id
  have hZF' : ZetaFailJ M sys θ (M.baseRows (comOf sys v msgs)) proof.active proof.logDegrees
      proof.stage1Commit proof.stage2Commit proof.quotientCommit (M.ext.toModel (rep M v.β))
      (M.ext.toModel (rep M v.γ)) (M.ext.toModel v.acc0)
      (proof.intermediateAccumulators.map M.ext.toModel) (M.ext.toModel (rep M v.α))
      (M.ext.toModel (rep M v.ζ)) := by
    rw [hact, hlog, hst1, hst2, hq, haccs]; simp only [hrep]; exact hZF
  have hoff' : OffCosets M sys proof.active proof.logDegrees (M.ext.toModel (rep M v.ζ)) := by
    rw [hact, hlog, hrep]; exact hoff
  have hcf := claimsFail_of_zetaFailJ hfixed proof hshape (rep M v.β) (rep M v.γ) v.acc0
    (rep M v.α) (rep M v.ζ) hcons hzeta (by rw [heq]; exact hs.sup.two)
    (by rw [heq]; exact hs.sup.final) hθρ hθ1 hoff' hZF'
  rw [map_commitment_openingClaimsTJ v proof _ hst1 hst2 hq,
    claimPoints_openingClaims sys proof hshape, ← M.degree_eq, hvals] at hcf
  exact key _ (by rw [heq]; exact hs.sup.two) heq hcf

/-- **An accepted Johnson-regime tensor STARK transcript that is doomed has, for every active
circuit, a tuple of its Johnson ball satisfying every constraint.** -/
theorem good_of_sdoomedTensorJL (hfixed : sys.FixedOk)
    (hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ) (hθ1 : θ ≤ 1)
    (hd : sdoomedTensorJL M sys V θ B msgs chals)
    {pre : BatchPreamble F D} (hdec : V.dec0 (rawAt msgs 0) = some pre) (hpre : PreOk sys B pre)
    {hdr : ShardHeader F D} (hhdr : pre.headers[V.shard (rawAt msgs 2)]? = some hdr)
    (hs : SupportedJ M sys (tViewOf M msgs chals hdr))
    (hlen : msgs.length = 4 + (hs.sup.params.rounds + 2))
    (hcheck : (tViewOf M msgs chals hdr).Check M sys (valuesOf msgs))
    (hpow : PowPasses (pcsTTensor msgs chals hs.sup (hs.sup.params.rounds + 2)))
    (hacc : AcceptsTensor hs.sup.params.ldt hs.sup.params.shift
      (starkTensorCoord M sys hs.sup)
      (ungrind (pcsTTensor msgs chals hs.sup (hs.sup.params.rounds + 2)))) :
    ¬ (tViewOf M msgs chals hdr).CFailJ M sys θ
      (M.baseRows (comOf sys (tViewOf M msgs chals hdr) msgs)) := by
  intro hCF
  obtain ⟨hZF, hP⟩ := ((hd pre hdec hpre) (by omega) hdr hhdr hs hCF).2 (by omega)
  have hgd := (pcsDoomedTensorJ_iff (n := hs.sup.params.rounds + 2) (by omega)).mp
    (hP (by omega) hcheck)
  have hfail : ClaimsFail hs.sup.params.ldt hs.sup.params.shift θ
      (claimsOf (ungrind (pcsTTensor msgs chals hs.sup (hs.sup.params.rounds + 2)))) := by
    rw [claimsOf_ungrind_pcsTTensor hs.sup (hs.sup.params.rounds + 1)]
    exact claimsFail_pcsMsgTensorJ hfixed hθρ hθ1 hs hcheck hZF.1 hZF.2
  exact not_grindDoomedTensor_of_accepts _ hpow hfail hacc hgd


omit [Inhabited D] [DecidableEq D] in
/-- **Reduction to non-empty shapes.** A tensor PCS `RbrSound` bound for Johnson-supported shards
needs only be proved for shards with at least one committed matrix: with no committed matrix, the
opening protocol has no claim and is never doomed. -/
theorem rbrSound_pcsTensorJ_of_nonempty [Fintype K] {εpcs : ℝ} (hεpcs : 0 ≤ εpcs) (hθ1 : θ ≤ 1)
    (v : ShardView F EF D K) (hs : SupportedJ M sys v)
    (h : (v.shape M sys).flatten ≠ [] →
      RbrSound (hs.sup.params.rounds + 2)
        (grindDoomed (powBits sys.fri (v.shape M sys))
          (PcsRbr.doomedTensor hs.sup.params.ldt hs.sup.params.shift
            (starkTensorCoord M sys hs.sup) θ hs.sup.params.queries))
        fun _ => εpcs) :
    RbrSound (hs.sup.params.rounds + 2)
      (grindDoomed (powBits sys.fri (v.shape M sys))
        (PcsRbr.doomedTensor hs.sup.params.ldt hs.sup.params.shift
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
    doomedTensor_of_not_claimsFail ?_
  rintro ⟨j, -, hfail⟩
  refine hfail ⟨_, Finset.Subset.refl _, mul_le_of_le_one_left (Nat.cast_nonneg _) hθ1,
    fun k => ?_⟩
  exact absurd (lt_of_lt_of_eq k.isLt (hzero j)) (Nat.not_lt_zero _)

end StateTensorJ

end Cryptix.CertiFRI.Exec.Stark

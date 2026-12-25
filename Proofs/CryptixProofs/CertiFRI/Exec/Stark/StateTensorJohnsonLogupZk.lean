import CryptixProofs.CertiFRI.Exec.Stark.JohnsonShardLinkZk
import CryptixProofs.CertiFRI.Exec.Stark.JohnsonShardResidualZk
import CryptixProofs.CertiFRI.Exec.Stark.StateZk

/-!
# One-shard Johnson-regime state function of the hiding STARK with LogUp balance

Hiding counterpart of `sdoomedTensorMultiJ1L` (`Exec/Stark/StateTensorJohnsonLogup.lean`), for
proofs of the hiding shape checked by `checkAfterChallengesTensorMultiArityZk`, with any number
of active circuits:

* **Rounds 0 and 1 (`β`, `γ`)**: for a one-shard preamble (`pre.headers = #[hdr]`), every
  unbalanced `pre ++ main` tuple of the shard-wide hiding ball (`InShardBallZk`, every column of
  degree at most `2 ^ (k + 1)`) has a non-vanishing `balPoly` at `β`, then at `(β, γ)`; the
  rows of the traces are read on the trace domains, so the lookup messages are those of the
  ordinary shape. Bad fractions `L · 2 · itemBound / |K|` and
  `L · 2 · itemBound · lenBound / |K|`.
* **Rounds 2, 3, 4+ (`α`, `ζ`, joint opening protocol)**: shard-wide events
  `CF → AF → (ZF ∧ OffZk) → PcsDoomedTensorMultiJointJZk`, with the joint doomed state of the
  opening protocol (`doomedTensorMultiJoint`).

The check at `ζ` of a hiding proof depends on the number `n` of active circuits: for `n ≤ 1` it
is the check of `System.hidingView`, for `n > 1` the masked check, which reads the boundary mask.
The state function is therefore generic in a bundle of shard events (`JEventsZk`) with the
properties its proof needs (`JEventsZk.GoodOn`): they read only the fields of the view and the
commitments they are about, the `α` and `ζ` rounds have the Johnson bounds, and a failure at `ζ`
off the cosets makes the hiding opening claims fail jointly. `JEventsZk.ite` chooses one bundle
by `usesAccMask n`; `JEventsZk.plainZk` is the bundle of `System.hidingView`, good on the
headers with `n ≤ 1` (`goodOn_plainZk`).

## Main results

* `logMaxHeight_hidingShape_le_of_headerOk`: the first domain of a hiding shard from its header.
* `roundErrJ1Zk`; `fractionLE_sdoomedTensorMultiJ1LZk`; `sdoomedTensorMultiJ1LZk_nil`;
  `good_and_bal_of_sdoomedTensorMultiJ1LZk`; `rbrSound_pcsTensorMultiJointJZk_of_nonempty`.
-/

namespace Cryptix.CertiFRI.Exec.Stark

open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.PcsRbr Polynomial

variable {F EF D K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Field K] [DecidableEq K] [Inhabited D] [DecidableEq D]

/-! ## 1. The first domain of a hiding shard from its header -/

section HeightZk

omit [Field K] [DecidableEq K] [Inhabited D] [DecidableEq D] in
private theorem list_foldl_max_le_of {l : List ℕ} {N : ℕ} (h : ∀ x ∈ l, x ≤ N) :
    ∀ {a : ℕ}, a ≤ N → l.foldl max a ≤ N := by
  induction l with
  | nil => exact fun ha => ha
  | cons b l ih =>
    intro a ha
    rw [List.foldl_cons]
    exact ih (fun x hx => h x (List.mem_cons_of_mem b hx))
      (Nat.max_le.mpr ⟨ha, h b List.mem_cons_self⟩)

omit [Field K] [DecidableEq K] [Inhabited D] [DecidableEq D] in
private theorem list_foldl_min_le_init {l : List ℕ} {a : ℕ} : l.foldl min a ≤ a := by
  induction l generalizing a with
  | nil => exact Nat.le_refl a
  | cons b l ih =>
    rw [List.foldl_cons]
    exact ih.trans (Nat.min_le_left a b)

omit [Field K] [DecidableEq K] [Inhabited D] [DecidableEq D] in
private theorem list_foldr_max_le_of {l : List ℕ} {N : ℕ} (h : ∀ a ∈ l, a ≤ N) :
    l.foldr max 0 ≤ N := by
  induction l with
  | nil => exact Nat.zero_le N
  | cons b l ih =>
    rw [List.foldr_cons]
    exact Nat.max_le.mpr ⟨h b List.mem_cons_self, ih fun a ha => h a (List.mem_cons_of_mem b ha)⟩

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K]
  [Inhabited D] [DecidableEq D] in
/-- **The first domain of a hiding shard from its header**: every matrix of the hiding shape of
a header within the bounds is at most twice the largest trace the system supports, so the first
domain is at most `maxLogDegree + 1 + lb`. -/
theorem logMaxHeight_hidingShape_le_of_headerOk {sys : System F D} (hheightOk : sys.HeightOk)
    {B : Bounds} {h : ShardHeader F D} (hh : HeaderOk sys B h) (d : ℕ) (prm : HidingParams) :
    logMaxHeight sys.fri.logBlowup (hidingShape sys d prm h.active h.logDegrees) ≤
      sys.maxLogDegree + 1 + sys.fri.logBlowup := by
  have hel : ∀ x ∈ h.logDegrees.toList, x ≤ sys.maxLogDegree := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    have := hh.logDegree_le i
    rwa [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simpa using hi),
      Option.getD_some, ← Array.getElem_toList] at this
  have htr : ∀ (width : ℕ → ℕ) (n : ℕ),
      ∀ m ∈ zkTraceShapes (activeIndices h.active) h.logDegrees width n,
        m.logDegree ≤ sys.maxLogDegree + 1 := by
    intro width n m hm
    obtain ⟨p, -, rfl⟩ := List.mem_map.mp hm
    exact Nat.add_le_add_right (hh.logDegree_le p.2) 1
  have hfix : ∀ m ∈ zkFixedShapes sys (activeIndices h.active) h.logDegrees,
      m.logDegree ≤ sys.maxLogDegree + 1 := by
    intro m hm
    obtain ⟨ci, -, hm⟩ := List.mem_filterMap.mp hm
    split at hm
    · cases hm
    · cases hidx : (activeIndices h.active).idxOf? ci with
      | some pos =>
        rw [hidx, Option.some.injEq] at hm
        subst hm
        exact Nat.add_le_add_right (hh.logDegree_le pos) 1
      | none =>
        rw [hidx, Option.some.injEq] at hm
        subst hm
        exact Nat.add_le_add_right (hheightOk ci) 1
  have hmin : h.logDegrees.foldl min (h.logDegrees.getD 0 0) + 1 ≤ sys.maxLogDegree + 1 := by
    refine Nat.add_le_add_right ?_ 1
    rw [← Array.foldl_toList]
    exact list_foldl_min_le_init.trans (hh.logDegree_le 0)
  have hmax : h.logDegrees.foldl max 0 + 1 ≤ sys.maxLogDegree + 1 := by
    refine Nat.add_le_add_right ?_ 1
    rw [← Array.foldl_toList]
    exact list_foldl_max_le_of hel (Nat.zero_le _)
  refine list_foldr_max_le_of fun a ha => ?_
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp ha
  refine Nat.add_le_add_right ?_ _
  obtain ⟨mats, hmats, hmem⟩ := List.mem_flatten.mp hm
  rw [hidingShape] at hmats
  rcases List.mem_append.mp hmats with hmats | hmats
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmats
    rcases hmats with rfl | rfl | rfl
    · exact htr _ _ m hmem
    · rcases List.mem_append.mp hmem with hmem | hmem
      · exact htr _ _ m hmem
      · split at hmem
        · obtain rfl := List.mem_singleton.mp hmem
          exact hmin
        · cases hmem
    · rcases List.mem_append.mp hmem with hmem | hmem
      · exact htr _ _ m hmem
      · obtain rfl := List.mem_singleton.mp hmem
        exact hmax
  · cases hpc : sys.preprocessedCommit with
    | none =>
      rw [hpc] at hmats
      cases hmats
    | some c =>
      rw [hpc] at hmats
      obtain rfl := List.mem_singleton.mp hmats
      exact hfix m hmem

end HeightZk

/-! ## 2. Shard events -/

section EventsZk

/-- **Three shard-wide events of a hiding shard**, read on a view and the committed rows: a
constraint failure `CF`, its failure at `α` (`AF`) and at `ζ` (`ZF`). -/
structure JEventsZk (F EF D K : Type) where
  /-- The constraint failure. -/
  CF : ShardView F EF D K → Compiled.Committed K D → Prop
  /-- The failure of the folded constraints at `α`. -/
  AF : ShardView F EF D K → Compiled.Committed K D → Prop
  /-- The failure of the check at `ζ`. -/
  ZF : ShardView F EF D K → Compiled.Committed K D → Prop

/-- The events that never happen. -/
def JEventsZk.none : JEventsZk F EF D K :=
  ⟨fun _ _ => False, fun _ _ => False, fun _ _ => False⟩

/-- The events `E₁` on shards whose check reads the boundary mask (`usesAccMask n`, more than one
active circuit), the events `E₂` on the others. -/
def JEventsZk.ite (E₁ E₂ : JEventsZk F EF D K) : JEventsZk F EF D K where
  CF v com := if usesAccMask (activeIndices v.hdr.active).length then E₁.CF v com
    else E₂.CF v com
  AF v com := if usesAccMask (activeIndices v.hdr.active).length then E₁.AF v com
    else E₂.AF v com
  ZF v com := if usesAccMask (activeIndices v.hdr.active).length then E₁.ZF v com
    else E₂.ZF v com

variable (M : StarkModel F EF K) (sys : System F D) (prm : HidingParams)

/-- **The shard events of the check of `System.hidingView`**: `ShardCFailJZk`, `ShardAFailJZk`,
`ShardZFailJZk` at the commitments, the challenges and the accumulators of the view. -/
def JEventsZk.plainZk (θ : ℝ) : JEventsZk F EF D K where
  CF v com := ShardCFailJZk M sys prm θ com v.hdr.active v.hdr.logDegrees v.hdr.stage1Commit
    v.stage2 v.quot v.β v.γ (M.ext.toModel v.acc0) (v.accs.map M.ext.toModel)
  AF v com := ShardAFailJZk M sys prm θ com v.hdr.active v.hdr.logDegrees v.hdr.stage1Commit
    v.stage2 v.quot v.β v.γ (M.ext.toModel v.acc0) (v.accs.map M.ext.toModel) v.α
  ZF v com := ShardZFailJZk M sys prm θ com v.hdr.active v.hdr.logDegrees v.hdr.stage1Commit
    v.stage2 v.quot v.β v.γ (M.ext.toModel v.acc0) (v.accs.map M.ext.toModel) v.α v.ζ

/-- **What the hiding state function needs of its shard events**, on the shards whose header
satisfies `G`:

* `congrC`, `congrA`: `CF` reads the header, the lookup commitment, the lookup challenges and
  accumulators of the view and the committed rows of the main, lookup and fixed traces only;
  `AF` also reads `α`;
* `alpha`: after `CF`, at most a fraction `L · (constraintBound - 1) / |K|` of `α` avoid `AF`;
* `zeta`: after `AF`, at most a fraction `L · zb / |K|` of `ζ` avoid `ZF`;
* `link`: a shard passing the executable hiding checks, with `ZF` and `ζ` off its cosets, has
  jointly failing opening claims. -/
structure JEventsZk.GoodOn [Fintype K] (E : JEventsZk F EF D K) (G : ShardHeader F D → Prop)
    (θ : ℝ) (L zb : ℕ) : Prop where
  /-- `CF` reads only the fields it is about. -/
  congrC : ∀ (v v' : ShardView F EF D K) (com com' : Compiled.Committed K D), G v.hdr →
    v.hdr = v'.hdr → v.stage2 = v'.stage2 → v.β = v'.β → v.γ = v'.γ → v.acc0 = v'.acc0 →
    v.accs = v'.accs → com v.hdr.stage1Commit = com' v.hdr.stage1Commit →
    com v.stage2 = com' v.stage2 →
    (∀ root, sys.preprocessedCommit = some root → com root = com' root) →
    (E.CF v com ↔ E.CF v' com')
  /-- `AF` reads only the fields it is about. -/
  congrA : ∀ (v v' : ShardView F EF D K) (com com' : Compiled.Committed K D), G v.hdr →
    v.hdr = v'.hdr → v.stage2 = v'.stage2 → v.β = v'.β → v.γ = v'.γ → v.acc0 = v'.acc0 →
    v.accs = v'.accs → v.α = v'.α → com v.hdr.stage1Commit = com' v.hdr.stage1Commit →
    com v.stage2 = com' v.stage2 →
    (∀ root, sys.preprocessedCommit = some root → com root = com' root) →
    (E.AF v com ↔ E.AF v' com')
  /-- The `α` round. -/
  alpha : ∀ (B : Bounds) (v : ShardView F EF D K) (com : Compiled.Committed K D), G v.hdr →
    HeaderOk sys B v.hdr →
    logMaxHeight sys.fri.logBlowup (v.shapeZk M sys prm) ≤ TwoAdicOps.twoAdicity (F := F) →
    E.CF v com →
    FractionLE (fun α : K => ¬ E.AF { v with α := α } com)
      (L * ((constraintBound sys M.extData.d - 1 : ℕ) / Fintype.card K))
  /-- The `ζ` round. -/
  zeta : ∀ (B : Bounds) (v : ShardView F EF D K) (com : Compiled.Committed K D), G v.hdr →
    HeaderOk sys B v.hdr →
    logMaxHeight sys.fri.logBlowup (v.shapeZk M sys prm) ≤ TwoAdicOps.twoAdicity (F := F) →
    E.AF v com →
    FractionLE (fun ζ : K => ¬ E.ZF { v with ζ := ζ } com) (L * ((zb : ℝ) / Fintype.card K))
  /-- The link to the opening claims. -/
  link : ∀ (v : ShardView F EF D K) (hs : SupportedZk M sys prm v) (values : Array EF)
    (com : Compiled.Committed K D), G v.hdr →
    v.CheckZk M sys prm values → E.ZF v com → v.OffZk M sys prm →
    ClaimsFailJoint
      (modelParams M.toFieldModel sys.fri (v.shapeZk M sys prm) (M.wellFormed sys.fri _ hs.two)).ldt
      (modelParams M.toFieldModel sys.fri (v.shapeZk M sys prm)
        (M.wellFormed sys.fri _ hs.two)).shift θ
      ((modelParams M.toFieldModel sys.fri (v.shapeZk M sys prm)
        (M.wellFormed sys.fri _ hs.two)).claims
        (view M.toFieldModel sys.fri (v.shapeZk M sys prm)
          (firstMessage (v.commitments sys)
            (shapePointsZk (F := F) (v.shapeZk M sys prm) (rep M v.ζ)) values))
        com)

variable {M sys prm}

omit [DecidableEq D] in
/-- The events that never happen are good on every header. -/
theorem JEventsZk.goodOn_none [Fintype K] (G : ShardHeader F D → Prop) (θ : ℝ) (L zb : ℕ) :
    (JEventsZk.none (F := F) (EF := EF) (D := D) (K := K)).GoodOn M sys prm G θ L zb where
  congrC _ _ _ _ _ _ _ _ _ _ _ _ _ _ := Iff.rfl
  congrA _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ := Iff.rfl
  alpha _ _ _ _ _ _ h := h.elim
  zeta _ _ _ _ _ _ h := h.elim
  link _ _ _ _ _ _ h := h.elim

omit [DecidableEq D] in
/-- Good events stay good on fewer headers. -/
theorem JEventsZk.GoodOn.mono_hdr [Fintype K] {E : JEventsZk F EF D K}
    {G G' : ShardHeader F D → Prop} {θ : ℝ} {L zb : ℕ} (hE : E.GoodOn M sys prm G θ L zb)
    (hG : ∀ h, G' h → G h) : E.GoodOn M sys prm G' θ L zb where
  congrC v v' com com' hg := hE.congrC v v' com com' (hG _ hg)
  congrA v v' com com' hg := hE.congrA v v' com com' (hG _ hg)
  alpha B v com hg := hE.alpha B v com (hG _ hg)
  zeta B v com hg := hE.zeta B v com (hG _ hg)
  link v hs values com hg := hE.link v hs values com (hG _ hg)

omit [DecidableEq D] in
/-- Good events stay good for a larger `ζ` bound. -/
theorem JEventsZk.GoodOn.mono_zb [Fintype K] {E : JEventsZk F EF D K}
    {G : ShardHeader F D → Prop} {θ : ℝ} {L zb zb' : ℕ} (hE : E.GoodOn M sys prm G θ L zb)
    (hzb : zb ≤ zb') : E.GoodOn M sys prm G θ L zb' where
  congrC := hE.congrC
  congrA := hE.congrA
  alpha := hE.alpha
  zeta B v com hg hh htwo hAF :=
    (hE.zeta B v com hg hh htwo hAF).mono_right
      (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (Nat.cast_le.mpr hzb) (Nat.cast_nonneg _))
        (Nat.cast_nonneg _))
  link := hE.link

omit [DecidableEq D] in
/-- **Choosing the events by the number of active circuits.** Events `E₁` good on the headers with
more than one active circuit and `E₂` good on the others make `JEventsZk.ite E₁ E₂` good on every
header. -/
theorem JEventsZk.GoodOn.ite [Fintype K] {E₁ E₂ : JEventsZk F EF D K} {θ : ℝ} {L zb : ℕ}
    (h₁ : E₁.GoodOn M sys prm (fun h => usesAccMask (activeIndices h.active).length = true)
      θ L zb)
    (h₂ : E₂.GoodOn M sys prm (fun h => usesAccMask (activeIndices h.active).length = false)
      θ L zb) :
    (JEventsZk.ite E₁ E₂).GoodOn M sys prm (fun _ => True) θ L zb where
  congrC v v' com com' _ hh h2 hb hg ha0 has h1 h2' h3 := by
    simp only [JEventsZk.ite, ← hh]
    rcases Bool.eq_false_or_eq_true (usesAccMask (activeIndices v.hdr.active).length) with hu | hu
    · simp only [hu, ↓reduceIte]
      exact h₁.congrC v v' com com' hu hh h2 hb hg ha0 has h1 h2' h3
    · simp only [hu, Bool.false_eq_true, ↓reduceIte]
      exact h₂.congrC v v' com com' hu hh h2 hb hg ha0 has h1 h2' h3
  congrA v v' com com' _ hh h2 hb hg ha0 has hα h1 h2' h3 := by
    simp only [JEventsZk.ite, ← hh]
    rcases Bool.eq_false_or_eq_true (usesAccMask (activeIndices v.hdr.active).length) with hu | hu
    · simp only [hu, ↓reduceIte]
      exact h₁.congrA v v' com com' hu hh h2 hb hg ha0 has hα h1 h2' h3
    · simp only [hu, Bool.false_eq_true, ↓reduceIte]
      exact h₂.congrA v v' com com' hu hh h2 hb hg ha0 has hα h1 h2' h3
  alpha B v com _ hh htwo hCF := by
    simp only [JEventsZk.ite] at hCF ⊢
    rcases Bool.eq_false_or_eq_true (usesAccMask (activeIndices v.hdr.active).length) with hu | hu
    · simp only [hu, ↓reduceIte] at hCF ⊢
      exact h₁.alpha B v com hu hh htwo hCF
    · simp only [hu, Bool.false_eq_true, ↓reduceIte] at hCF ⊢
      exact h₂.alpha B v com hu hh htwo hCF
  zeta B v com _ hh htwo hAF := by
    simp only [JEventsZk.ite] at hAF ⊢
    rcases Bool.eq_false_or_eq_true (usesAccMask (activeIndices v.hdr.active).length) with hu | hu
    · simp only [hu, ↓reduceIte] at hAF ⊢
      exact h₁.zeta B v com hu hh htwo hAF
    · simp only [hu, Bool.false_eq_true, ↓reduceIte] at hAF ⊢
      exact h₂.zeta B v com hu hh htwo hAF
  link v hs values com _ hcheck hZF hoff := by
    simp only [JEventsZk.ite] at hZF
    rcases Bool.eq_false_or_eq_true (usesAccMask (activeIndices v.hdr.active).length) with hu | hu
    · simp only [hu, ↓reduceIte] at hZF
      exact h₁.link v hs values com hu hcheck hZF hoff
    · simp only [hu, Bool.false_eq_true, ↓reduceIte] at hZF
      exact h₂.link v hs values com hu hcheck hZF hoff

omit [Field K] [DecidableEq K] [Inhabited D] [DecidableEq D] in
private theorem map_commitment_openingClaimsJ1Zk (v : ShardView F EF D K)
    (proof : Proof F EF D Unit Unit) (ζ : EF) (h1 : proof.stage1Commit = v.hdr.stage1Commit)
    (h2 : proof.stage2Commit = v.stage2) (h3 : proof.quotientCommit = v.quot) :
    (openingClaimsZk sys proof ζ).map (·.commitment) = v.commitments sys := by
  unfold openingClaimsZk ShardView.commitments
  rw [h1, h2, h3]
  cases sys.preprocessedCommit <;> simp

omit [DecidableEq D] in
/-- **The events of `System.hidingView` are good on the headers with at most one active
circuit**, with the `ζ` bound `zetaBoundZk`. The link is `claimsFailJoint_of_shardZFailJZk`: with
one active circuit the hiding check at `ζ` is the check of `System.hidingView`. -/
theorem JEventsZk.goodOn_plainZk [Fintype K] (hfixed : sys.FixedOk) {θ : ℝ} {L : ℕ}
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2)
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1)
    (hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ) :
    (JEventsZk.plainZk M sys prm θ).GoodOn M sys prm
      (fun h => usesAccMask (activeIndices h.active).length = false) θ L (zetaBoundZk sys) where
  congrC v v' com com' _ hh h2 hb hg ha0 has h1 h2' h3 := by
    obtain ⟨hdr, s2, q, a0, as, b, g, α, ζ⟩ := v
    obtain ⟨hdr', s2', q', a0', as', b', g', α', ζ'⟩ := v'
    dsimp only at hh h2 hb hg ha0 has h1 h2' h3 ⊢
    subst hh h2 hb hg ha0 has
    exact shardCFailJZk_congr h1 h2' h3
  congrA v v' com com' _ hh h2 hb hg ha0 has hα h1 h2' h3 := by
    obtain ⟨hdr, s2, q, a0, as, b, g, α, ζ⟩ := v
    obtain ⟨hdr', s2', q', a0', as', b', g', α', ζ'⟩ := v'
    dsimp only at hh h2 hb hg ha0 has hα h1 h2' h3 ⊢
    subst hh h2 hb hg ha0 has hα
    exact shardAFailJZk_congr h1 h2' h3
  alpha B v com _ hh htwo hCF :=
    fractionLE_shardAlphaFailJZk hθ0 hθ1 hgap hL htwo hh.active.le hCF
  zeta B v com _ hh htwo hAF :=
    fractionLE_shardZetaFailJZk hθ0 hθ1 hgap hL htwo hh.active.le hh.logDegree_le hAF
  link v hs values com hu hcheck hZF hoff := by
    obtain ⟨proof, hact, hst1, hst2, hq, haccs, hlog, hshape, hvals, hcons, hzeta⟩ := hcheck
    have hrep : ∀ x : K, M.ext.toModel (rep M x) = x := fun x => Function.surjInv_eq M.surj x
    have heq : hidingShape sys M.extData.d prm proof.active proof.logDegrees =
        v.shapeZk M sys prm := by
      unfold ShardView.shapeZk; rw [hact, hlog]
    have hcons' := hcons
    rw [constraintsOkZk_of_not_usesAccMask _ _ _ _ _ _ _ (by rw [hact]; exact hu)] at hcons'
    have hzeta' : zetaOk proof (rep M v.ζ) = true := by
      simp only [zetaOkZk, Bool.and_eq_true] at hzeta
      exact hzeta.1
    have hZF' : ShardZFailJZk M sys prm θ com proof.active proof.logDegrees proof.stage1Commit
        proof.stage2Commit proof.quotientCommit (M.ext.toModel (rep M v.β))
        (M.ext.toModel (rep M v.γ)) (M.ext.toModel v.acc0)
        (proof.intermediateAccumulators.map M.ext.toModel) (M.ext.toModel (rep M v.α))
        (M.ext.toModel (rep M v.ζ)) := by
      rw [hact, hlog, hst1, hst2, hq, haccs]; simp only [hrep]; exact hZF
    have hoff' : OffCosetsZk M sys prm proof.active proof.logDegrees
        (M.ext.toModel (rep M v.ζ)) := by
      rw [hact, hlog, hrep]; exact hoff
    have key : ∀ (shape : ClaimShape)
        (htwo : logMaxHeight sys.fri.logBlowup shape ≤ TwoAdicOps.twoAdicity (F := F)),
        shape = v.shapeZk M sys prm →
        ClaimsFailJoint
          (modelParams M.toFieldModel sys.fri shape (M.wellFormed sys.fri _ htwo)).ldt
          (modelParams M.toFieldModel sys.fri shape (M.wellFormed sys.fri _ htwo)).shift θ
          ((modelParams M.toFieldModel sys.fri shape (M.wellFormed sys.fri _ htwo)).claims
            (view M.toFieldModel sys.fri shape
              (firstMessage (v.commitments sys) (shapePointsZk (F := F) shape (rep M v.ζ))
                values))
            com) →
        ClaimsFailJoint
          (modelParams M.toFieldModel sys.fri (v.shapeZk M sys prm)
            (M.wellFormed sys.fri _ hs.two)).ldt
          (modelParams M.toFieldModel sys.fri (v.shapeZk M sys prm)
            (M.wellFormed sys.fri _ hs.two)).shift θ
          ((modelParams M.toFieldModel sys.fri (v.shapeZk M sys prm)
            (M.wellFormed sys.fri _ hs.two)).claims
            (view M.toFieldModel sys.fri (v.shapeZk M sys prm)
              (firstMessage (v.commitments sys)
                (shapePointsZk (F := F) (v.shapeZk M sys prm) (rep M v.ζ)) values))
            com) := by
      intro shape htwo h; subst h; exact id
    have hcf := claimsFailJoint_of_shardZFailJZk (com := com) hfixed proof hshape (rep M v.β)
      (rep M v.γ) v.acc0 (rep M v.α) (rep M v.ζ) hcons' hzeta' (by rw [heq]; exact hs.two)
      (by rw [heq]; exact hs.final) hθρ hoff' hZF'
    rw [map_commitment_openingClaimsJ1Zk v proof _ hst1 hst2 hq,
      claimPoints_openingClaimsZk prm sys proof hshape, ← M.degree_eq, hvals] at hcf
    exact key _ (by rw [heq]; exact hs.two) heq hcf

end EventsZk

/-! ## 3. The lookup rounds -/

section BalZk

variable {fslots slots width : ℕ}

/-- The `β` and `γ` clauses of the one-shard hiding state function: every unbalanced
`pre ++ main` tuple of the shard-wide hiding ball has a non-vanishing `balPoly` at `β`, then at
`(β, γ)`. -/
def SingleShardBalDoomedZk (M : StarkModel F EF K) (sys : System F D) (prm : HidingParams)
    (θ : ℝ) (msgs : List (IMsg F EF D K)) (chals : List (UTensorAns K fslots slots width))
    (pre : BatchPreamble F D) : Prop :=
  ∀ hdr, pre.headers = #[hdr] →
    (1 ≤ msgs.length →
      ∀ U : ShardTuple sys hdr.active w01 K,
        InShardBallZk M sys prm (M.baseRows (comAt msgs 0)) hdr.active hdr.logDegrees
          hdr.stage1Commit default default θ w01 U →
        ¬ Balanced (allTupleItems M sys pre hdr U) →
        (balPoly (allTupleItems M sys pre hdr U)).eval (C (tFieldAt chals 0)) ≠ 0) ∧
    (2 ≤ msgs.length →
      ∀ U : ShardTuple sys hdr.active w01 K,
        InShardBallZk M sys prm (M.baseRows (comAt msgs 0)) hdr.active hdr.logDegrees
          hdr.stage1Commit default default θ w01 U →
        ¬ Balanced (allTupleItems M sys pre hdr U) →
        ((balPoly (allTupleItems M sys pre hdr U)).eval (C (tFieldAt chals 0))).eval
          (tFieldAt chals 1) ≠ 0)

variable {M : StarkModel F EF K} {sys : System F D} {prm : HidingParams} {θ : ℝ}
  {B : Bounds} {msgs : List (IMsg F EF D K)} {chals : List (UTensorAns K fslots slots width)}

omit [DecidableEq D] in
private theorem singleShardBalDoomedZk_append_ge_two {pre : BatchPreamble F D}
    (hm : 2 ≤ msgs.length) (hc : chals.length = msgs.length) (m : IMsg F EF D K)
    (c : UTensorAns K fslots slots width)
    (h : SingleShardBalDoomedZk M sys prm θ msgs chals pre) :
    SingleShardBalDoomedZk M sys prm θ (msgs ++ [m]) (chals ++ [c]) pre := by
  have hc0 : comAt (msgs ++ [m]) 0 = comAt msgs 0 := comAt_append_of_ltT m (by omega)
  have hf0 : tFieldAt (chals ++ [c]) 0 = tFieldAt chals 0 :=
    tFieldAt_append_of_lt chals c (by omega)
  have hf1 : tFieldAt (chals ++ [c]) 1 = tFieldAt chals 1 :=
    tFieldAt_append_of_lt chals c (by omega)
  intro hdr hhdr
  obtain ⟨h1, h2⟩ := h hdr hhdr
  rw [hc0, hf0, hf1]
  exact ⟨fun _ => h1 (by omega), fun _ => h2 (by omega)⟩

omit [DecidableEq D] in
private theorem fractionLE_bal_round0Zk [Fintype K] (hheightOk : sys.HeightOk)
    (htwo : sys.maxLogDegree + 1 + sys.fri.logBlowup ≤ TwoAdicOps.twoAdicity (F := F))
    (hfpos : 0 < fslots) {L : ℕ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2)
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1)
    {V : Variant F EF D} (hm : msgs.length = 0) (hc : chals.length = 0) (m : IMsg F EF D K) :
    FractionLE
      (fun c : UTensorAns K fslots slots width =>
        ¬ ∀ pre, V.dec0 (rawAt (msgs ++ [m]) 0) = some pre → PreOk sys B pre →
          SingleShardBalDoomedZk M sys prm θ (msgs ++ [m]) (chals ++ [c]) pre)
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
    have hH := (logMaxHeight_hidingShape_le_of_headerOk hheightOk (hpre.header hdr hmem)
      M.extData.d prm).trans htwo
    refine (fractionLE_tensorField hfpos
      (fractionLE_shardBalPoly_betaZk (M := M) (prm := prm) (com := M.baseRows m.2) hθ0 hθ1 hgap
        hL hpre hmem hH)).mono_left fun c hc' => ?_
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

omit [DecidableEq D] in
private theorem fractionLE_bal_round1Zk [Fintype K] (hheightOk : sys.HeightOk)
    (htwo : sys.maxLogDegree + 1 + sys.fri.logBlowup ≤ TwoAdicOps.twoAdicity (F := F))
    (hfpos : 0 < fslots) {L : ℕ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2)
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1)
    {V : Variant F EF D} (hm : msgs.length = 1) (hc : chals.length = 1) (m : IMsg F EF D K)
    (hd : ∀ pre, V.dec0 (rawAt msgs 0) = some pre → PreOk sys B pre →
      SingleShardBalDoomedZk M sys prm θ msgs chals pre) :
    FractionLE
      (fun c : UTensorAns K fslots slots width =>
        ¬ ∀ pre, V.dec0 (rawAt (msgs ++ [m]) 0) = some pre → PreOk sys B pre →
          SingleShardBalDoomedZk M sys prm θ (msgs ++ [m]) (chals ++ [c]) pre)
      (L * ((2 * itemBound sys B * lenBound sys B : ℕ) / Fintype.card K)) := by
  have hraw : rawAt (msgs ++ [m]) 0 = rawAt msgs 0 := rawAt_append_of_ltT m (by omega)
  have hcom : comAt (msgs ++ [m]) 0 = comAt msgs 0 := comAt_append_of_ltT m (by omega)
  have hf0 : ∀ c : UTensorAns K fslots slots width,
      tFieldAt (chals ++ [c]) 0 = tFieldAt chals 0 := fun c =>
    tFieldAt_append_of_lt chals c (by omega)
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
    have hH := (logMaxHeight_hidingShape_le_of_headerOk hheightOk (hpre.header hdr hmem)
      M.extData.d prm).trans htwo
    have hβ := (hd pre hdec hpre hdr hhdr).1 (by omega)
    refine (fractionLE_tensorField hfpos
      (fractionLE_shardBalPoly_gammaZk (M := M) (prm := prm) (com := M.baseRows (comAt msgs 0))
        hθ0 hθ1 hgap hL hpre hmem hH hβ)).mono_left fun c hc' => ?_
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

end BalZk

/-! ## 4. The state function -/

section StateJ1Zk

variable {fslots slots width : ℕ} (msgs : List (IMsg F EF D K))
  (chals : List (UTensorAns K fslots slots width))

variable {M : StarkModel F EF K} {sys : System F D} {prm : HidingParams}

/-- Round `k` of the multi-arity opening protocol of a hiding shard, read off a chain. -/
private noncomputable def pcsMsgJ1Zk {v : ShardView F EF D K} (hs : SupportedZk M sys prm v)
    (hcap : 0 < sys.fri.maxLogArity) : ℕ → PcsRbr.Msg K (hs.paramsMulti hcap).numClaims :=
  pcsMsgMultiZk msgs hs hcap

/-- The joint opening protocol of a hiding shard is in its doomed state at agreement `θ`. -/
def PcsDoomedTensorMultiJointJZk (θ : ℝ) {v : ShardView F EF D K} (hs : SupportedZk M sys prm v)
    (hcap : 0 < sys.fri.maxLogArity) : Prop :=
  grindDoomed (powBitsMulti sys.fri (scheduleOfShape sys.fri (v.shapeZk M sys prm)))
    (PcsRbr.doomedTensorMultiJoint (hs.paramsMulti hcap).ldt (hs.paramsMulti hcap).shift
      (starkTensorCoordMultiZk M sys prm hs hcap) θ (hs.paramsMulti hcap).queries)
    (min (msgs.length - 4) ((hs.paramsMulti hcap).rounds + 2))
    (pcsTTensorMultiZk msgs chals hs hcap (min (msgs.length - 4) ((hs.paramsMulti hcap).rounds + 2)))

/-- The part of the one-shard hiding state function about the shard, for shard events `E`. -/
def shardDoomedTensorMultiJointJZk (E : JEventsZk F EF D K) (θ : ℝ) {v : ShardView F EF D K}
    (hs : SupportedZk M sys prm v) (hcap : 0 < sys.fri.maxLogArity) : Prop :=
  E.CF v (M.baseRows (comOf sys v msgs)) →
    (msgs.length = 3 → E.AF v (M.baseRows (comOf sys v msgs))) ∧
    (4 ≤ msgs.length → (E.ZF v (M.baseRows (comOf sys v msgs)) ∧ v.OffZk M sys prm) ∧
      (5 ≤ msgs.length → v.CheckZk M sys prm (valuesOf msgs) →
        PcsDoomedTensorMultiJointJZk msgs chals θ hs hcap))

variable (M sys prm)

/-- **The one-shard Johnson-regime state function of the hiding STARK with LogUp balance**, for
shard events `E`, on messages and challenges. -/
def sdoomedTensorMultiJ1LZk (hcap : 0 < sys.fri.maxLogArity) (V : Variant F EF D) (θ : ℝ)
    (B : Bounds) (E : JEventsZk F EF D K) (msgs : List (IMsg F EF D K))
    (chals : List (UTensorAns K fslots slots width)) : Prop :=
  ∀ pre, V.dec0 (rawAt msgs 0) = some pre → PreOk sys B pre →
    SingleShardBalDoomedZk M sys prm θ msgs chals pre ∧
    (3 ≤ msgs.length → ∀ hdr, pre.headers[V.shard (rawAt msgs 2)]? = some hdr →
      ∀ hs : SupportedZk M sys prm (tViewOf M msgs chals hdr),
        shardDoomedTensorMultiJointJZk msgs chals E θ hs hcap)

/-- **The round errors of the one-shard hiding state function**: the Johnson factor `L` on the
lookup challenges `β`, `γ`, on `α`, and on `ζ` with the bound `zb` of the check at `ζ`, plus the
cosets of the hiding shape; `εpcs` on the rounds of the joint opening protocol. -/
noncomputable def roundErrJ1Zk [Fintype K] (B : Bounds) (L zb : ℕ) (εpcs : ℝ) (i : ℕ) : ℝ :=
  if i = 0 then L * ((2 * itemBound sys B : ℕ) / Fintype.card K)
  else if i = 1 then L * ((2 * itemBound sys B * lenBound sys B : ℕ) / Fintype.card K)
  else if i = 2 then L * ((constraintBound sys M.extData.d - 1 : ℕ) / Fintype.card K)
  else if i = 3 then L * ((zb : ℝ) / Fintype.card K) + cosetBoundZk sys / Fintype.card K
  else εpcs

variable {M sys prm} {hcap : 0 < sys.fri.maxLogArity} {V : Variant F EF D} {θ : ℝ} {B : Bounds}
  {E : JEventsZk F EF D K} {msgs : List (IMsg F EF D K)}
  {chals : List (UTensorAns K fslots slots width)}

private theorem pcsMsgMultiZk_appendJ1 {v : ShardView F EF D K} (hs : SupportedZk M sys prm v)
    (m : IMsg F EF D K) {k : ℕ} (hk : 4 + k < msgs.length) :
    pcsMsgMultiZk (msgs ++ [m]) hs hcap k = pcsMsgMultiZk msgs hs hcap k := by
  rcases k with _ | k
  · simp only [pcsMsgMultiZk, valuesOf_appendT (show 5 ≤ msgs.length by omega) m,
      comOf_appendT sys v (show 4 ≤ msgs.length by omega) m]
  · simp only [pcsMsgMultiZk, rawAt_append_of_ltT (msgs := msgs) m hk,
      comAt_append_of_ltT (msgs := msgs) m hk]

private theorem pcsTTensorMultiZk_appendJ1 {v : ShardView F EF D K}
    (hs : SupportedZk M sys prm v) (m : IMsg F EF D K) (c : UTensorAns K fslots slots width) :
    ∀ j, 4 + j ≤ msgs.length → 4 + j ≤ chals.length →
      pcsTTensorMultiZk (msgs ++ [m]) (chals ++ [c]) hs hcap j =
        pcsTTensorMultiZk msgs chals hs hcap j
  | 0, _, _ => rfl
  | j + 1, hm, hc => by
    simp only [pcsTTensorMultiZk, pcsTTensorMultiZk_appendJ1 hs m c j (by omega) (by omega),
      pcsMsgMultiZk_appendJ1 hs m (show 4 + j < msgs.length by omega),
      tAnsAt_append_of_lt chals c (show 4 + j < chals.length by omega)]

private theorem pcsTTensorMultiZk_append_succJ1 {v : ShardView F EF D K}
    (hs : SupportedZk M sys prm v) (m : IMsg F EF D K) (c : UTensorAns K fslots slots width)
    {j : ℕ} (hm : msgs.length = 4 + j) (hc : chals.length = 4 + j) :
    pcsTTensorMultiZk (msgs ++ [m]) (chals ++ [c]) hs hcap (j + 1) =
      (pcsTTensorMultiZk msgs chals hs hcap j).snoc (pcsMsgMultiZk (msgs ++ [m]) hs hcap j)
        (pcsChalTensorMulti (hs.paramsMulti hcap) (maxWidth (v.shapeZk M sys prm))
          (maxOpeningsPerHeight sys.fri.logBlowup (v.shapeZk M sys prm))
          (powBitsMulti sys.fri (scheduleOfShape sys.fri (v.shapeZk M sys prm))) j c) := by
  have hans : tAnsAt (chals ++ [c]) (4 + j) = c := by
    have h := tAnsAt_append_length chals c; rwa [hc] at h
  simp only [pcsTTensorMultiZk, pcsTTensorMultiZk_appendJ1 (msgs := msgs) (chals := chals) hs m c
    j (by omega) (by omega), hans]

private theorem claimsOf_ungrind_pcsTTensorMultiZkJ1 {v : ShardView F EF D K}
    (hs : SupportedZk M sys prm v) :
    ∀ j, claimsOf (ungrind (pcsTTensorMultiZk msgs chals hs hcap (j + 1))) =
      (pcsMsgMultiZk msgs hs hcap 0).claims
  | 0 => rfl
  | j + 1 => claimsOf_ungrind_pcsTTensorMultiZkJ1 hs j

private theorem pcsDoomedTensorMultiJointJZk_iff {v : ShardView F EF D K}
    {hs : SupportedZk M sys prm v} {n : ℕ}
    (hn : min (msgs.length - 4) ((hs.paramsMulti hcap).rounds + 2) = n) :
    PcsDoomedTensorMultiJointJZk msgs chals θ hs hcap ↔
      grindDoomed (powBitsMulti sys.fri (scheduleOfShape sys.fri (v.shapeZk M sys prm)))
        (PcsRbr.doomedTensorMultiJoint (hs.paramsMulti hcap).ldt (hs.paramsMulti hcap).shift
          (starkTensorCoordMultiZk M sys prm hs hcap) θ (hs.paramsMulti hcap).queries) n
        (pcsTTensorMultiZk msgs chals hs hcap n) := by
  subst hn; rfl

private theorem shardDoomedTensorMultiJointJZk_three {v : ShardView F EF D K}
    {hs : SupportedZk M sys prm v} (hm : msgs.length = 3) :
    shardDoomedTensorMultiJointJZk msgs chals E θ hs hcap ↔
      (E.CF v (M.baseRows (comOf sys v msgs)) → E.AF v (M.baseRows (comOf sys v msgs))) := by
  unfold shardDoomedTensorMultiJointJZk
  exact ⟨fun h hcf => (h hcf).1 hm,
    fun h hcf => ⟨fun _ => h hcf, fun h4 => absurd h4 (by omega)⟩⟩

private theorem shardDoomedTensorMultiJointJZk_four {v : ShardView F EF D K}
    {hs : SupportedZk M sys prm v} (hm : msgs.length = 4) :
    shardDoomedTensorMultiJointJZk msgs chals E θ hs hcap ↔
      (E.CF v (M.baseRows (comOf sys v msgs)) →
        E.ZF v (M.baseRows (comOf sys v msgs)) ∧ v.OffZk M sys prm) := by
  unfold shardDoomedTensorMultiJointJZk
  exact ⟨fun h hcf => ((h hcf).2 (by omega)).1,
    fun h hcf => ⟨fun h3 => absurd h3 (by omega),
      fun _ => ⟨h hcf, fun h5 => absurd h5 (by omega)⟩⟩⟩

private theorem shardDoomedTensorMultiJointJZk_of_five_le {v : ShardView F EF D K}
    {hs : SupportedZk M sys prm v} (hm : 5 ≤ msgs.length) :
    shardDoomedTensorMultiJointJZk msgs chals E θ hs hcap ↔
      (E.CF v (M.baseRows (comOf sys v msgs)) →
        (E.ZF v (M.baseRows (comOf sys v msgs)) ∧ v.OffZk M sys prm) ∧
          (v.CheckZk M sys prm (valuesOf msgs) →
            PcsDoomedTensorMultiJointJZk msgs chals θ hs hcap)) := by
  unfold shardDoomedTensorMultiJointJZk
  exact ⟨fun h hcf => ⟨((h hcf).2 (by omega)).1, ((h hcf).2 (by omega)).2 hm⟩,
    fun h hcf => ⟨fun h3 => absurd h3 (by omega), fun _ => ⟨(h hcf).1, fun _ => (h hcf).2⟩⟩⟩

private theorem fractionLE_of_shardJ1Zk [Fintype K] {ε : ℝ} (h0 : 0 ≤ ε) (hm : 2 ≤ msgs.length)
    (hc : chals.length = msgs.length) (m : IMsg F EF D K)
    (hd : sdoomedTensorMultiJ1LZk M sys prm hcap V θ B E msgs chals)
    (h : ∀ pre, V.dec0 (rawAt msgs 0) = some pre → PreOk sys B pre →
      ∀ hdr, pre.headers[V.shard (rawAt (msgs ++ [m]) 2)]? = some hdr →
        FractionLE
          (fun c : UTensorAns K fslots slots width =>
            ¬ ∀ hs : SupportedZk M sys prm (tViewOf M (msgs ++ [m]) (chals ++ [c]) hdr),
              shardDoomedTensorMultiJointJZk (msgs ++ [m]) (chals ++ [c]) E θ hs hcap) ε) :
    FractionLE
      (fun c : UTensorAns K fslots slots width =>
        ¬ sdoomedTensorMultiJ1LZk M sys prm hcap V θ B E (msgs ++ [m]) (chals ++ [c])) ε := by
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
      SingleShardBalDoomedZk M sys prm θ (msgs ++ [m]) (chals ++ [c]) pre := fun c =>
    singleShardBalDoomedZk_append_ge_two hm hc m c (hd pre hdec hpre).1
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

private theorem fractionLE_alpha_roundJ1Zk [Fintype K] {L zb : ℕ}
    (hE : E.GoodOn M sys prm (fun _ => True) θ L zb) (hfpos : 0 < fslots)
    {v : ShardView F EF D K} (hh : HeaderOk sys B v.hdr) (hm : msgs.length = 3) :
    FractionLE
      (fun c : UTensorAns K fslots slots width =>
        ¬ ∀ hs : SupportedZk M sys prm { v with α := c.field },
          shardDoomedTensorMultiJointJZk msgs (chals ++ [c]) E θ hs hcap)
      (L * ((constraintBound sys M.extData.d - 1 : ℕ) / Fintype.card K)) := by
  have hnone : FractionLE (fun _ : UTensorAns K fslots slots width => False)
      (L * ((constraintBound sys M.extData.d - 1 : ℕ) / Fintype.card K)) :=
    FractionLE.false.mono_right (by positivity)
  by_cases htwo : logMaxHeight sys.fri.logBlowup (v.shapeZk M sys prm) ≤
      TwoAdicOps.twoAdicity (F := F)
  swap
  · exact hnone.mono_left fun c hc => hc fun hs => absurd hs.two htwo
  by_cases hCF : E.CF v (M.baseRows (comOf sys v msgs))
  · refine (fractionLE_tensorField hfpos
      (hE.alpha B v _ trivial hh htwo hCF)).mono_left fun c hc hAF => hc fun hs => ?_
    exact (shardDoomedTensorMultiJointJZk_three hm).mpr fun _ => hAF
  · refine hnone.mono_left fun c hc => hc fun hs => ?_
    refine (shardDoomedTensorMultiJointJZk_three hm).mpr fun hcf => absurd ?_ hCF
    exact (hE.congrC { v with α := c.field } v _ _ trivial rfl rfl rfl rfl rfl rfl
      rfl rfl fun _ _ => rfl).mp hcf

private theorem fractionLE_zeta_roundJ1Zk [Fintype K] {L zb : ℕ}
    (hE : E.GoodOn M sys prm (fun _ => True) θ L zb) (hfpos : 0 < fslots)
    {v : ShardView F EF D K} (hh : HeaderOk sys B v.hdr) (hm : msgs.length = 3)
    (m : IMsg F EF D K) (q : D)
    (hd : ∀ hs : SupportedZk M sys prm v, shardDoomedTensorMultiJointJZk msgs chals E θ hs hcap) :
    FractionLE
      (fun c : UTensorAns K fslots slots width =>
        ¬ ∀ hs : SupportedZk M sys prm { v with quot := q, ζ := c.field },
          shardDoomedTensorMultiJointJZk (msgs ++ [m]) (chals ++ [c]) E θ hs hcap)
      (L * ((zb : ℝ) / Fintype.card K) + cosetBoundZk sys / Fintype.card K) := by
  have hnone : FractionLE (fun _ : UTensorAns K fslots slots width => False)
      (L * ((zb : ℝ) / Fintype.card K) + cosetBoundZk sys / Fintype.card K) :=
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
  by_cases hCF : E.CF v (M.baseRows (comOf sys v msgs))
  swap
  · refine hnone.mono_left fun c hc => hc fun hs => ?_
    refine (shardDoomedTensorMultiJointJZk_four hlen).mpr fun hcf => absurd ?_ hCF
    exact (hE.congrC { v with quot := q, ζ := c.field } v _ _ trivial rfl rfl rfl rfl rfl rfl
      h1 h2 h3).mp hcf
  have hAF0 := (shardDoomedTensorMultiJointJZk_three hm).mp (hd hsup) hCF
  have hAF : E.AF { v with quot := q } (M.baseRows (comOf sys v (msgs ++ [m]))) :=
    (hE.congrA v { v with quot := q } _ _ trivial rfl rfl rfl rfl rfl rfl rfl h1.symm h2.symm
      fun root hroot => (h3 root hroot).symm).mp hAF0
  refine ((fractionLE_tensorField hfpos
    ((hE.zeta B { v with quot := q } _ trivial hh hsup.two hAF).or
      (fractionLE_offCosetsZk hsup.active hsup.height hsup.two))).mono_left
    fun c hc => ?_).mono_right (le_of_eq rfl)
  by_contra hno
  rw [not_or, not_not, not_not] at hno
  exact hc fun hs => (shardDoomedTensorMultiJointJZk_four hlen).mpr fun _ => hno

private theorem fractionLE_pcs_roundJ1Zk [Fintype K] {εpcs : ℝ} (hεpcs : 0 ≤ εpcs)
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
    (hd : shardDoomedTensorMultiJointJZk msgs chals E θ hs hcap) :
    FractionLE
      (fun c : UTensorAns K fslots slots width =>
        ¬ shardDoomedTensorMultiJointJZk (msgs ++ [m]) (chals ++ [c]) E θ hs hcap) εpcs := by
  have hnone : FractionLE (fun _ : UTensorAns K fslots slots width => False) εpcs :=
    FractionLE.false.mono_right hεpcs
  have hcom : comOf sys v (msgs ++ [m]) = comOf sys v msgs := comOf_appendT sys v hm m
  have hlen5 : 5 ≤ (msgs ++ [m]).length := by
    rw [List.length_append, List.length_singleton]; omega
  by_cases hCF : E.CF v (M.baseRows (comOf sys v msgs))
  swap
  · refine hnone.mono_left fun c hc' => hc' fun hcf => ?_
    rw [hcom] at hcf; exact absurd hcf hCF
  obtain ⟨hZF, hP⟩ := (hd hCF).2 hm
  have hZF' : E.ZF v (M.baseRows (comOf sys v (msgs ++ [m]))) ∧ v.OffZk M sys prm := by
    rw [hcom]; exact hZF
  by_cases hCk : v.CheckZk M sys prm (valuesOf (msgs ++ [m]))
  swap
  · exact hnone.mono_left fun c hc' => hc' ((shardDoomedTensorMultiJointJZk_of_five_le hlen5).mpr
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
        exact (pcsDoomedTensorMultiJointJZk_iff (by omega)).mp (hP h5 hCk)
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
    refine (shardDoomedTensorMultiJointJZk_of_five_le hlen5).mpr fun _ => ⟨hZF', fun _ => ?_⟩
    refine (pcsDoomedTensorMultiJointJZk_iff (n := j + 1) (by
      rw [List.length_append, List.length_singleton]; omega)).mpr ?_
    rw [pcsTTensorMultiZk_append_succJ1 hs m c hj' (hc.trans hj')]
    exact hgd
  · have h5 : 5 ≤ msgs.length := by omega
    refine hnone.mono_left fun c hc' => hc' ?_
    refine (shardDoomedTensorMultiJointJZk_of_five_le hlen5).mpr fun _ => ⟨hZF', fun hck => ?_⟩
    rw [valuesOf_appendT h5 m] at hck
    refine (pcsDoomedTensorMultiJointJZk_iff (n := (hs.paramsMulti hcap).rounds + 2) (by
      rw [List.length_append, List.length_singleton]; omega)).mpr ?_
    rw [pcsTTensorMultiZk_appendJ1 hs m c ((hs.paramsMulti hcap).rounds + 2) (by omega)
      (by omega)]
    exact (pcsDoomedTensorMultiJointJZk_iff (by omega)).mp (hP h5 hck)

/-- **One round of the one-shard hiding state function with LogUp balance.** For shard events
good on every header, each round of `sdoomedTensorMultiJ1LZk` has the error `roundErrJ1Zk`. -/
theorem fractionLE_sdoomedTensorMultiJ1LZk [Fintype K] (hheightOk : sys.HeightOk)
    (htwo : sys.maxLogDegree + 1 + sys.fri.logBlowup ≤ TwoAdicOps.twoAdicity (F := F))
    {L zb : ℕ} (hE : E.GoodOn M sys prm (fun _ => True) θ L zb)
    {εpcs : ℝ} (hεpcs : 0 ≤ εpcs) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2)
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
    (hd : sdoomedTensorMultiJ1LZk M sys prm hcap V θ B E msgs chals) :
    FractionLE
      (fun c : UTensorAns K fslots slots width =>
        ¬ sdoomedTensorMultiJ1LZk M sys prm hcap V θ B E (msgs ++ [m]) (chals ++ [c]))
      (roundErrJ1Zk M sys B L zb εpcs msgs.length) := by
  have hfpos : 0 < fslots := lt_of_lt_of_le (by decide) hfslots
  unfold roundErrJ1Zk
  split_ifs with h0 h1 h2 h3
  · refine (fractionLE_bal_round0Zk (V := V) hheightOk htwo hfpos hθ0 hθ1 hgap hL h0
      (hlen.trans h0) m).mono_left fun c hc hgood => hc fun pre hdec hpre =>
      ⟨hgood pre hdec hpre, fun h3' => absurd h3' (by rw [List.length_append, h0]; simp)⟩
  · refine (fractionLE_bal_round1Zk (V := V) hheightOk htwo hfpos hθ0 hθ1 hgap hL h1
      (hlen.trans h1) m (fun pre hdec hpre => (hd pre hdec hpre).1)).mono_left
      fun c hc hgood => hc fun pre hdec hpre =>
      ⟨hgood pre hdec hpre, fun h3' => absurd h3' (by rw [List.length_append, h1]; simp)⟩
  · refine fractionLE_of_shardJ1Zk (by positivity) (by omega) hlen m hd
      fun pre hdec hpre hdr hh => ?_
    have hok := hpre.header hdr (Array.mem_of_getElem? hh)
    refine (fractionLE_alpha_roundJ1Zk (hcap := hcap) (msgs := msgs ++ [m]) (chals := chals) hE
      hfpos (v := tViewOf M (msgs ++ [m]) chals hdr) hok
      (by rw [List.length_append, h2, List.length_singleton])).mono_left
      fun c hc hgood => hc ?_
    rw [tViewOf_append_two hdr (hlen.trans h2) c]
    exact hgood
  · refine fractionLE_of_shardJ1Zk (by positivity) (by omega) hlen m hd
      fun pre hdec hpre hdr hh => ?_
    rw [rawAt_append_of_ltT m (by omega)] at hh
    have hok := hpre.header hdr (Array.mem_of_getElem? hh)
    refine (fractionLE_zeta_roundJ1Zk hE hfpos (v := tViewOf M msgs chals hdr) hok h3 m
      ((digestsIn m.1).getD 0 default) ((hd pre hdec hpre).2 (by omega) hdr hh)).mono_left
      fun c hc hgood => hc ?_
    rw [tViewOf_append_three hdr h3 (hlen.trans h3) m c]
    exact hgood
  · have h4 : 4 ≤ msgs.length := by omega
    refine fractionLE_of_shardJ1Zk hεpcs (by omega) hlen m hd fun pre hdec hpre hdr hh => ?_
    rw [rawAt_append_of_ltT m (by omega)] at hh
    have hv := fun c : UTensorAns K fslots slots width =>
      tViewOf_append (M := M) (chals := chals) hdr h4 (by omega) m c
    by_cases hsup : SupportedZk M sys prm (tViewOf M msgs chals hdr)
    · refine (fractionLE_pcs_roundJ1Zk hεpcs hfslots hslots hcommit hquery hwidth hsup
        (hpcs _ hsup) h4 hlen m ((hd pre hdec hpre).2 (by omega) hdr hh hsup)).mono_left
        fun c hc hgood => hc ?_
      rw [hv c]
      exact fun _ => hgood
    · refine (FractionLE.false.mono_right hεpcs).mono_left fun c hc => hc ?_
      rw [hv c]
      exact fun hs => absurd hs hsup

/-- The empty transcript is in the one-shard hiding state. -/
theorem sdoomedTensorMultiJ1LZk_nil :
    sdoomedTensorMultiJ1LZk (fslots := fslots) (slots := slots) (width := width)
      M sys prm hcap V θ B E [] [] :=
  fun _ _ _ => ⟨fun _ _ => ⟨fun h => absurd h (by simp), fun h => absurd h (by simp)⟩,
    fun h => absurd h (by simp)⟩

private theorem claimsFailJointMulti_pcsMsgMultiJ1Zk [Fintype K] {L zb : ℕ}
    (hE : E.GoodOn M sys prm (fun _ => True) θ L zb) {v : ShardView F EF D K}
    (hs : SupportedZk M sys prm v) (hcheck : v.CheckZk M sys prm (valuesOf msgs))
    (hZF : E.ZF v (M.baseRows (comOf sys v msgs))) (hoff : v.OffZk M sys prm) :
    ClaimsFailJointMulti (hs.paramsMulti hcap).ldt (hs.paramsMulti hcap).shift θ
      (pcsMsgMultiZk msgs hs hcap 0).claims := by
  have hbin := hE.link v hs (valuesOf msgs) _ trivial hcheck hZF hoff
  obtain ⟨proof, hact, -, -, -, -, hlog, hshape, -, -, -⟩ := hcheck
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
  exact claimsFailJointMulti_of_claimsFailJoint M.toFieldModel sys.fri (v.shapeZk M sys prm)
    (scheduleOfShape sys.fri (v.shapeZk M sys prm)) (M.wellFormed sys.fri _ hs.two) hvalid _ _
    (scheduleOfShape_pos hcap) (scheduleOfShape_sum_le hcap) hbin

/-- **An accepted doomed hiding transcript has no shard failure and a non-vanishing `balPoly` at
`(β, γ)` for every unbalanced `pre ++ main` tuple of the shard-wide hiding ball.** In a full
transcript of the one-shard hiding state function, for good shard events, on which the executable
hiding checks pass, the proof-of-work checks pass and the joint opening protocol accepts. -/
theorem good_and_bal_of_sdoomedTensorMultiJ1LZk [Fintype K] {L zb : ℕ}
    (hE : E.GoodOn M sys prm (fun _ => True) θ L zb)
    (hd : sdoomedTensorMultiJ1LZk M sys prm hcap V θ B E msgs chals)
    {pre : BatchPreamble F D} (hdec : V.dec0 (rawAt msgs 0) = some pre) (hpre : PreOk sys B pre)
    {hdr : ShardHeader F D} (hhdr : pre.headers[V.shard (rawAt msgs 2)]? = some hdr)
    (hs : SupportedZk M sys prm (tViewOf M msgs chals hdr))
    (hlen : msgs.length = 4 + ((hs.paramsMulti hcap).rounds + 2))
    (hcheck : (tViewOf M msgs chals hdr).CheckZk M sys prm (valuesOf msgs))
    (hpow : PowPasses (pcsTTensorMultiZk msgs chals hs hcap ((hs.paramsMulti hcap).rounds + 2)))
    (hacc : AcceptsTensorMulti (hs.paramsMulti hcap).ldt (hs.paramsMulti hcap).shift
      (starkTensorCoordMultiZk M sys prm hs hcap)
      (ungrind (pcsTTensorMultiZk msgs chals hs hcap ((hs.paramsMulti hcap).rounds + 2)))) :
    ¬ E.CF (tViewOf M msgs chals hdr) (M.baseRows (comOf sys (tViewOf M msgs chals hdr) msgs)) ∧
      (pre.headers = #[hdr] →
        ∀ U : ShardTuple sys hdr.active w01 K,
          InShardBallZk M sys prm (M.baseRows (comAt msgs 0)) hdr.active hdr.logDegrees
            hdr.stage1Commit default default θ w01 U →
          ¬ Balanced (allTupleItems M sys pre hdr U) →
          ((balPoly (allTupleItems M sys pre hdr U)).eval (C (tFieldAt chals 0))).eval
            (tFieldAt chals 1) ≠ 0) := by
  refine ⟨fun hCF => ?_, fun h1 => ((hd pre hdec hpre).1 hdr h1).2 (by omega)⟩
  obtain ⟨hZF, hP⟩ := ((hd pre hdec hpre).2 (by omega) hdr hhdr hs hCF).2 (by omega)
  have hgd := (pcsDoomedTensorMultiJointJZk_iff (n := (hs.paramsMulti hcap).rounds + 2)
    (by omega)).mp (hP (by omega) hcheck)
  have hfail : ClaimsFailJointMulti (hs.paramsMulti hcap).ldt (hs.paramsMulti hcap).shift θ
      (claimsOf (ungrind (pcsTTensorMultiZk msgs chals hs hcap
        ((hs.paramsMulti hcap).rounds + 2)))) := by
    rw [claimsOf_ungrind_pcsTTensorMultiZkJ1 hs ((hs.paramsMulti hcap).rounds + 1)]
    exact claimsFailJointMulti_pcsMsgMultiJ1Zk hE hs hcheck hZF.1 hZF.2
  exact not_grindDoomedTensorMultiJoint_of_accepts _ hpow hfail hacc hgd

omit [Inhabited D] [DecidableEq D] in
/-- **Reduction to non-empty shapes** for the joint opening protocol of supported hiding
shards. -/
theorem rbrSound_pcsTensorMultiJointJZk_of_nonempty [Fintype K] {εpcs : ℝ} (hεpcs : 0 ≤ εpcs)
    (hθ1 : θ ≤ 1) (v : ShardView F EF D K) (hs : SupportedZk M sys prm v)
    (h : (v.shapeZk M sys prm).flatten ≠ [] →
      RbrSound ((hs.paramsMulti hcap).rounds + 2)
        (grindDoomed (powBitsMulti sys.fri (scheduleOfShape sys.fri (v.shapeZk M sys prm)))
          (PcsRbr.doomedTensorMultiJoint (hs.paramsMulti hcap).ldt (hs.paramsMulti hcap).shift
            (starkTensorCoordMultiZk M sys prm hs hcap) θ (hs.paramsMulti hcap).queries))
        fun _ => εpcs) :
    RbrSound ((hs.paramsMulti hcap).rounds + 2)
      (grindDoomed (powBitsMulti sys.fri (scheduleOfShape sys.fri (v.shapeZk M sys prm)))
        (PcsRbr.doomedTensorMultiJoint (hs.paramsMulti hcap).ldt (hs.paramsMulti hcap).shift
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
  refine (FractionLE.false.mono_right hεpcs).mono_left fun c hc => hc fun _ =>
    doomedTensorMultiJoint_of_not_claimsFailJoint ?_
  intro hfail
  refine hfail ⟨(hs.paramsMulti hcap).ldt.domain 0, Finset.Subset.refl _,
    mul_le_of_le_one_left (Nat.cast_nonneg _) hθ1, fun j _ k => ?_⟩
  exact absurd (lt_of_lt_of_eq k.isLt (hzero j)) (Nat.not_lt_zero _)

end StateJ1Zk

end Cryptix.CertiFRI.Exec.Stark

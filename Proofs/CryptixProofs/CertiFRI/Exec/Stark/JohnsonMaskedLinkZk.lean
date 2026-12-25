import CryptixProofs.CertiFRI.Exec.Stark.JohnsonMaskedZk
import CryptixProofs.CertiFRI.Exec.Stark.JohnsonShardLink

/-!
# The masked check at `ζ` and the shard-wide Johnson link with the boundary mask

With more than one active circuit, `constraintsOkZk` checks every active circuit with
`circuitOkMasked` against the boundary mask opened at `ζ`. This file states what that executable
check is in the model (`circuitOkMasked_iff_eval`: the masked composition polynomial of the
columns and the masks, `compPolyMasked`, at `ζ` is the vanishing polynomial times the quotient,
provided the opened rows and the opened mask row are the values of the columns and of the masks),
and proves the masked counterpart of the shard-wide link: **if every pair of the shard-wide ball
with the mask fails the masked check at `ζ` for some active circuit (`ShardZFailJZkMasked`), a
proof that passes `shapeOkZk`, the masked check and `zetaOk`, with `ζ` off its cosets, has
jointly failing opening claims** (`claimsFailJoint_of_shardZFailJZkMasked`).

The joint decoder of `exists_jointDecoder_of_not_claimsFailJoint` decodes, from one agreement set
of the top subgroup, every committed column of every active circuit and every column of the
boundary mask at its height to a polynomial; the decoded pair lies in the ball with the mask,
and its values at `ζ` (and at the successor of `ζ` on each trace domain) are the opened values.
-/

namespace Cryptix.CertiFRI.Exec.Stark

open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.PcsRbr Polynomial

/-! ## The masked check of one circuit, in the model -/

section CheckMasked

variable {F EF K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K]
  (M : StarkModel F EF K)

private theorem toModel_foldAlphaL (r : Refines EF K) (α : EF) (vals : Array EF) :
    r.toModel (vals.foldl (fun folded v => folded * α + v) 0) =
      foldAlpha (r.toModel α) (vals.map r.toModel) := by
  rw [foldAlpha, ← Array.foldl_toList, ← Array.foldl_toList, Array.toList_map, List.foldl_map,
    ← r.map_zero]
  exact (List.foldl_hom r.toModel fun x y => by rw [r.map_add, r.map_mul]).symm

private theorem toModel_foldl_range_powersL (r : Refines EF K) (z : EF) (f : ℕ → EF) (n : ℕ) :
    r.toModel ((List.range n).foldl
        (fun (acc : EF × EF) i => (acc.1 + acc.2 * f i, acc.2 * z)) (0, 1)).1 =
        ∑ i ∈ Finset.range n, r.toModel z ^ i * r.toModel (f i) ∧
      r.toModel ((List.range n).foldl
        (fun (acc : EF × EF) i => (acc.1 + acc.2 * f i, acc.2 * z)) (0, 1)).2 =
        r.toModel z ^ n := by
  induction n with
  | zero =>
    rw [List.range_zero, List.foldl_nil, Finset.sum_range_zero, pow_zero]
    exact ⟨r.map_zero, r.map_one⟩
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact ⟨by rw [r.map_add, r.map_mul, ih.1, ih.2, Finset.sum_range_succ],
      by rw [r.map_mul, ih.2, pow_succ]⟩

private theorem getD_extractL {α : Type} (a : Array α) (x : α) {i j k : ℕ} (hk : i + k < j) :
    (a.extract i j).getD k x = a.getD (i + k) x := by
  rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.getElem?_extract]
  split
  · rfl
  · next h => rw [Array.getElem?_eq_none (by omega)]

private theorem toModel_fromExtBasis_extractL (row : Array EF) (i : ℕ) :
    M.ext.toModel (fromExtBasis F (row.extract (i * M.extData.d) ((i + 1) * M.extData.d))) =
      ∑ j ∈ Finset.range M.extData.d,
        (row.map M.ext.toModel).getD (i * M.extData.d + j) 0 * M.extData.basis j := by
  have hsize : (row.extract (i * M.extData.d) ((i + 1) * M.extData.d)).size ≤ M.extData.d := by
    rw [Array.size_extract, Nat.succ_mul]
    omega
  rw [toModel_fromExtBasis M _ hsize]
  refine (Finset.sum_subset (Finset.range_mono hsize) fun j _ hj => ?_).trans
    (Finset.sum_congr rfl fun j hj => ?_)
  · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by simpa using hj),
      Option.getD_none, M.ext.map_zero, zero_mul]
  · have hj' := Finset.mem_range.mp hj
    rw [toModel_getD_array_map, getD_extractL _ _ (by rw [Nat.succ_mul]; omega)]

private theorem toModel_quotientValueL (chunks : ℕ) (z : EF) (row : Array EF) :
    M.ext.toModel (quotientValue (F := F) chunks z row) =
      ∑ i ∈ Finset.range chunks, M.ext.toModel z ^ i *
        ∑ j ∈ Finset.range M.extData.d,
          (row.map M.ext.toModel).getD (i * M.extData.d + j) 0 * M.extData.basis j := by
  simp only [quotientValue]
  rw [(toModel_foldl_range_powersL M.ext z _ chunks).1, ← M.degree_eq]
  exact Finset.sum_congr rfl fun i _ => by rw [toModel_fromExtBasis_extractL]

private theorem getD_map_mapL {α β : Type} (φ : α → β) (ms : Array (Array α)) (i : ℕ) :
    (ms.map (Array.map φ)).getD i #[] = (ms.getD i #[]).map φ := by
  rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.getElem?_map]
  cases ms[i]? with
  | none => exact Array.map_empty.symm
  | some a => rfl

private theorem mapRow_openedL (k : ℕ) (publics : Array EF) (ζ : EF)
    (pre main s2 : Array (Array EF)) :
    mapRow M.ext.toModel
        { preprocessed := pre.getD 0 #[]
          preprocessedNext := pre.getD 1 #[]
          main := main.getD 0 #[]
          mainNext := main.getD 1 #[]
          stage2 := s2.getD 0 #[]
          stage2Next := s2.getD 1 #[]
          publics := publics
          isFirstRow := (selectorsAt (F := F) k ζ).isFirstRow
          isLastRow := (selectorsAt (F := F) k ζ).isLastRow
          isTransition := (selectorsAt (F := F) k ζ).isTransition } =
      Model.openedRow (2 ^ k) (M.gen k) (publics.map M.ext.toModel) (M.ext.toModel ζ)
        (pre.map fun row => row.map M.ext.toModel) (main.map fun row => row.map M.ext.toModel)
        (s2.map fun row => row.map M.ext.toModel) := by
  have hlast : M.ext.toModel (ExtensionOps.embed (TwoAdicOps.twoAdicGenerator (F := F) k)⁻¹) =
      (M.gen k)⁻¹ := by
    rw [M.embed, M.base.map_inv, StarkModel.gen]
  simp only [mapRow, Model.openedRow, selectorsAt, M.ext.map_mul, M.ext.map_inv, M.ext.map_sub,
    M.ext.map_one, toModel_fieldPowTwo, hlast, getD_map_mapL]

private theorem toModel_invVanishingL (k : ℕ) (ζ : EF) :
    M.ext.toModel (selectorsAt (F := F) k ζ).invVanishing = (M.ext.toModel ζ ^ 2 ^ k - 1)⁻¹ := by
  simp only [selectorsAt, M.ext.map_inv, M.ext.map_sub, M.ext.map_one, toModel_fieldPowTwo]

private theorem toModel_isFirstRowL (k : ℕ) (ζ : EF) :
    M.ext.toModel (selectorsAt (F := F) k ζ).isFirstRow =
      (M.ext.toModel ζ ^ 2 ^ k - 1) * (M.ext.toModel ζ - 1)⁻¹ := by
  simp only [selectorsAt, M.ext.map_mul, M.ext.map_inv, M.ext.map_sub, M.ext.map_one,
    toModel_fieldPowTwo]

private theorem map_valuesSelL (c : Circuit F) (v : RowValues EF) (ds : Array EF) (sel : EF) :
    (c.graph.constraintValues (c.graph.sweep v) ++
        logupConstraintValues F c.graph.lookups (c.graph.sweep v) v.stage2 v.stage2Next v.publics
          ds sel c.lookupGroupSize).map M.ext.toModel =
      constraintValsSel M.base.toModel M.extData.d M.extData.table c (mapRow M.ext.toModel v)
        (ds.map M.ext.toModel) (M.ext.toModel sel) := by
  rw [constraintValsSel, Array.map_append, map_logup_exec, map_sweep_exec, Graph.constraintValues,
    Array.map_map]
  congr 2
  funext z
  rw [Function.comp_apply, ← toModel_getD_array_map, map_sweep_exec]

set_option linter.unusedSimpArgs false in
/-- **The masked check of one circuit, on evaluations of polynomials.** Let the opened rows of a
circuit with a trace of `2 ^ k` rows be the values of the columns `cols` at `ζ` and at `ζ * g_k`,
the opened mask row the values at `ζ` of the masks `U` (its first `(n - 1) * d` entries), the
circuit be at position `pos < n`, and `ζ` be outside the trace domain. Then `circuitOkMasked`
accepts exactly when the masked composition polynomial at `ζ` is the vanishing polynomial of the
domain times the quotient at `ζ`. -/
theorem circuitOkMasked_iff_eval (c : Circuit F) (k : ℕ)
    (hk : k ≤ TwoAdicOps.twoAdicity (F := F)) (β γ acc next α ζ : EF) (maskRow : Array EF)
    {pos n : ℕ} (hpos : pos < n) (pre main s2 : Array (Array EF)) (quot : Array EF)
    (hζ : M.ext.toModel ζ ^ 2 ^ k ≠ 1) (cols : Columns K) (U : ℕ → K[X])
    (hpre : (pre.map fun row => row.map M.ext.toModel).getD 0 #[] =
      Array.ofFn (n := c.preprocessedWidth) fun j => (cols.pre j.val).eval (M.ext.toModel ζ))
    (hpreNext : (pre.map fun row => row.map M.ext.toModel).getD 1 #[] =
      Array.ofFn (n := c.preprocessedWidth) fun j =>
        (cols.pre j.val).eval (M.ext.toModel ζ * M.gen k))
    (hmain : (main.map fun row => row.map M.ext.toModel).getD 0 #[] =
      Array.ofFn (n := c.mainWidth) fun j => (cols.main j.val).eval (M.ext.toModel ζ))
    (hmainNext : (main.map fun row => row.map M.ext.toModel).getD 1 #[] =
      Array.ofFn (n := c.mainWidth) fun j => (cols.main j.val).eval (M.ext.toModel ζ * M.gen k))
    (hs2 : (s2.map fun row => row.map M.ext.toModel).getD 0 #[] =
      Array.ofFn (n := c.stage2Width) fun j => (cols.stage2 j.val).eval (M.ext.toModel ζ))
    (hs2Next : (s2.map fun row => row.map M.ext.toModel).getD 1 #[] =
      Array.ofFn (n := c.stage2Width) fun j =>
        (cols.stage2 j.val).eval (M.ext.toModel ζ * M.gen k))
    (hquot : ∀ i < c.quotientDegree * M.extData.d,
      (quot.map M.ext.toModel).getD i 0 = (cols.quotient i).eval (M.ext.toModel ζ))
    (hmask : ∀ j < (n - 1) * M.extData.d,
      (maskRow.map M.ext.toModel).getD j 0 = (U j).eval (M.ext.toModel ζ)) :
    circuitOkMasked c k β γ acc next α ζ maskRow pos n pre main s2 quot = true ↔
      (compPolyMasked M.base.toModel M.extData.d M.extData.table c (2 ^ k) (M.gen k) cols
          (M.extData.publics (M.ext.toModel β) (M.ext.toModel γ) (M.ext.toModel acc)
            (M.ext.toModel next))
          (maskedDeltaPoly M.extData.d (2 ^ k)
            (M.extData.publics (M.ext.toModel β) (M.ext.toModel γ) (M.ext.toModel acc)
              (M.ext.toModel next)) U pos n) (M.ext.toModel α)).eval (M.ext.toModel ζ) =
        (M.ext.toModel ζ ^ 2 ^ k - 1) *
          (quotientPoly M.extData.basis M.extData.d (2 ^ k) c.quotientDegree cols).eval
            (M.ext.toModel ζ) := by
  set ζK := M.ext.toModel ζ
  set pubK := M.extData.publics (M.ext.toModel β) (M.ext.toModel γ) (M.ext.toModel acc)
    (M.ext.toModel next)
  have hg : IsPrimitiveRoot (M.gen k) (2 ^ k) := M.generator k hk
  have hg0 : M.gen k ≠ 0 := hg.ne_zero (pow_ne_zero _ two_ne_zero)
  have hζ1 : ζK ≠ 1 := fun h => hζ (by rw [h, one_pow])
  have hζg : ζK ≠ (M.gen k)⁻¹ := fun h => hζ (by rw [h, inv_pow, hg.pow_eq_one, inv_one])
  have hv : ζK ^ 2 ^ k - 1 ≠ 0 := sub_ne_zero.mpr hζ
  have hrow : Model.openedRow (2 ^ k) (M.gen k) pubK ζK (pre.map fun row => row.map M.ext.toModel)
      (main.map fun row => row.map M.ext.toModel) (s2.map fun row => row.map M.ext.toModel) =
      pointRow c (2 ^ k) (M.gen k) cols pubK ζK := by
    rw [Model.openedRow, pointRow, hpre, hpreNext, hmain, hmainNext, hs2, hs2Next,
      selector_first hζ1, selector_last hg.pow_eq_one hg0 hζg]
  have hsel : (ζK ^ 2 ^ k - 1) * (ζK - 1)⁻¹ = (pointRow c (2 ^ k) (M.gen k) cols pubK ζK).isFirstRow :=
    (selector_first hζ1).symm
  have hpubs : (lookupPublics (F := F) β γ acc next).map M.ext.toModel = pubK :=
    map_lookupPublics M β γ acc next
  have hdelta : (maskedDeltaScaled (F := F) k (lookupPublics (F := F) β γ acc next) maskRow pos
      n).map M.ext.toModel =
      (maskedDeltaPoly M.extData.d (2 ^ k) pubK U pos n).map (eval ζK) := by
    have hd := M.degree_eq
    unfold maskedDeltaScaled maskedDeltaPoly
    rw [Array.map_ofFn, Array.map_ofFn]
    refine Array.ext (by simp [hd]) fun j h₁ h₂ => ?_
    have hj : j < M.extData.d := by simpa [hd] using h₁
    simp only [Array.getElem_ofFn, Function.comp_apply]
    have hpub : ∀ i, M.ext.toModel ((lookupPublics (F := F) β γ acc next).getD i 0) =
        pubK.getD i 0 := fun i => by rw [← toModel_getD_array_map, hpubs]
    have hnorm : M.ext.toModel (ExtensionOps.embed (fieldOfNat (F := F) (2 ^ k))⁻¹) =
        ((2 ^ k : ℕ) : K)⁻¹ := by
      rw [M.embed, M.base.map_inv, toModel_fieldOfNat]
    have hm1 : pos + 1 < n → M.ext.toModel (maskRow.getD (pos * M.extData.d + j) 0) =
        (U (pos * M.extData.d + j)).eval ζK := fun h => by
      rw [← toModel_getD_array_map, hmask _ (by
        calc pos * M.extData.d + j < (pos + 1) * M.extData.d := by rw [Nat.succ_mul]; omega
          _ ≤ (n - 1) * M.extData.d := Nat.mul_le_mul_right _ (by omega))]
    have hm2 : 0 < pos → M.ext.toModel (maskRow.getD ((pos - 1) * M.extData.d + j) 0) =
        (U ((pos - 1) * M.extData.d + j)).eval ζK := fun h => by
      rw [← toModel_getD_array_map, hmask _ (by
        calc (pos - 1) * M.extData.d + j < (pos - 1 + 1) * M.extData.d := by
              rw [Nat.succ_mul]; omega
          _ ≤ (n - 1) * M.extData.d := Nat.mul_le_mul_right _ (by omega))]
    simp only [← hd]
    by_cases h1 : pos + 1 < n
    · by_cases h2 : 0 < pos
      · simp only [h1, h2, ↓reduceIte, M.ext.map_mul, M.ext.map_add, M.ext.map_sub, hpub, hnorm,
          hm1 h1, hm2 h2, eval_mul, eval_add, eval_sub, eval_C]
      · simp only [h1, h2, ↓reduceIte, M.ext.map_mul, M.ext.map_sub, hpub, hnorm, hm1 h1,
          eval_mul, eval_add, eval_sub, eval_C, eval_zero, add_zero]
    · by_cases h2 : 0 < pos
      · simp only [h1, h2, ↓reduceIte, M.ext.map_mul, M.ext.map_add, M.ext.map_sub, hpub, hnorm,
          hm2 h2, eval_mul, eval_add, eval_sub, eval_C, eval_zero, sub_zero]
      · simp only [h1, h2, ↓reduceIte, M.ext.map_mul, M.ext.map_sub, hpub, hnorm, eval_mul,
          eval_add, eval_sub, eval_C, eval_zero, sub_zero, add_zero]
  have hq : ∑ i ∈ Finset.range c.quotientDegree, (ζK ^ 2 ^ k) ^ i *
      ∑ j ∈ Finset.range M.extData.d,
        (quot.map M.ext.toModel).getD (i * M.extData.d + j) 0 * M.extData.basis j =
      (quotientPoly M.extData.basis M.extData.d (2 ^ k) c.quotientDegree cols).eval ζK := by
    rw [eval_quotientPoly]
    refine Finset.sum_congr rfl fun i hi => ?_
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have hi' := Finset.mem_range.mp hi
    have hj' := Finset.mem_range.mp hj
    rw [hquot _
      (calc i * M.extData.d + j < (i + 1) * M.extData.d := by rw [Nat.succ_mul]; omega
        _ ≤ c.quotientDegree * M.extData.d := Nat.mul_le_mul_right _ hi')]
  refine (M.ext.beq_iff _ _).trans ?_
  rw [M.ext.map_mul, toModel_invVanishingL, toModel_quotientValueL, toModel_foldAlphaL,
    map_valuesSelL, mapRow_openedL, toModel_isFirstRowL, hpubs, toModel_fieldPowTwo, hrow,
    hdelta, hsel, hq]
  rw [show foldAlpha (M.ext.toModel α) (constraintValsSel M.base.toModel M.extData.d
      M.extData.table c (pointRow c (2 ^ k) (M.gen k) cols pubK ζK)
      ((maskedDeltaPoly M.extData.d (2 ^ k) pubK U pos n).map (eval ζK))
      (pointRow c (2 ^ k) (M.gen k) cols pubK ζK).isFirstRow) =
      (compPolyMasked M.base.toModel M.extData.d M.extData.table c (2 ^ k) (M.gen k) cols pubK
        (maskedDeltaPoly M.extData.d (2 ^ k) pubK U pos n) (M.ext.toModel α)).eval ζK from
      (eval_compPolyMasked _ _ _ _ _ _ _ _ _ _ _).symm,
    ← div_eq_mul_inv, div_eq_iff hv, mul_comm]

end CheckMasked

/-! ## The shard-wide link with the boundary mask -/

section LinkMasked

variable {F EF D K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Field K] [DecidableEq K] {M : StarkModel F EF K} {sys : System F D} {prm : HidingParams}

private theorem isNone_eq_false_of_ne_noneSZk {α : Type} {o : Option α} (h : o ≠ none) :
    o.isNone = false := by
  cases o with
  | none => exact absurd rfl h
  | some _ => rfl

omit [Field K] [DecidableEq K] in
/-- **The hiding claims about the boundary mask**: with more than one active circuit, the matrix
after the `n` lookup traces under the stage-2 commitment is the mask row opened at `ζ`, at
log-height `kmin + 1`. -/
theorem openingClaimsZk_mask {InputProof CommitProof : Type}
    (proof : Proof F EF D InputProof CommitProof) (ζ : EF)
    (hu : usesAccMask (activeIndices proof.active).length = true) :
    ∃ ms, (openingClaimsZk sys proof ζ)[1]? = some ⟨proof.stage2Commit, ms⟩ ∧
      ms[(activeIndices proof.active).length]? =
        some (matrixOpening (maskMinHeight proof.logDegrees + 1) [ζ]
          (proof.stage2Opened.getD (activeIndices proof.active).length #[])) := by
  refine ⟨_, (Array.getElem?_append_left (show 1 < 3 by omega)).trans rfl, ?_⟩
  simp [hu, maskMinHeight, minLogTraceHeight]

/-- **The shard-wide Johnson link for a hiding proof with the boundary mask
(`ShardZFailJZkMasked → ClaimsFailJoint`).** Let a proof with more than one active circuit pass
`shapeOkZk`, the masked check `constraintsOkZk` and `zetaOk`, with the first domain in the field,
no column shorter than the final height, `ζ` off the cosets of the hiding shape and
`2 ^ (-lb) < θ`. If every pair of the shard-wide ball with the mask fails the masked check at `ζ`
for some active circuit, the hiding opening claims fail jointly. -/
theorem claimsFailJoint_of_shardZFailJZkMasked [Inhabited D] {InputProof CommitProof : Type}
    {θ : ℝ} {com : Compiled.Committed K D} (hfixed : sys.FixedOk)
    (proof : Proof F EF D InputProof CommitProof) (hshape : shapeOkZk prm sys proof = true)
    (β γ acc0 α ζ : EF) (hu : usesAccMask (activeIndices proof.active).length = true)
    (hcheck : constraintsOkZk sys proof β γ acc0 α ζ = true)
    (hzeta : zetaOk proof ζ = true)
    (htwo : logMaxHeight sys.fri.logBlowup
      (hidingShape sys M.extData.d prm proof.active proof.logDegrees) ≤
        TwoAdicOps.twoAdicity (F := F))
    (hfinal : ∀ m ∈ (hidingShape sys M.extData.d prm proof.active proof.logDegrees).flatten,
      sys.fri.logFinalHeight ≤ m.logDegree + sys.fri.logBlowup)
    (hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ)
    (hoff : OffCosetsZk M sys prm proof.active proof.logDegrees (M.ext.toModel ζ))
    (hfail : ShardZFailJZkMasked M sys prm θ com proof.active proof.logDegrees proof.stage1Commit
      proof.stage2Commit proof.quotientCommit (M.ext.toModel β) (M.ext.toModel γ)
      (M.ext.toModel acc0) (proof.intermediateAccumulators.map M.ext.toModel) (M.ext.toModel α)
      (M.ext.toModel ζ)) :
    ClaimsFailJoint
      (modelParams M.toFieldModel sys.fri
        (hidingShape sys M.extData.d prm proof.active proof.logDegrees)
        (M.wellFormed sys.fri _ htwo)).ldt
      (modelParams M.toFieldModel sys.fri
        (hidingShape sys M.extData.d prm proof.active proof.logDegrees)
        (M.wellFormed sys.fri _ htwo)).shift θ
      ((modelParams M.toFieldModel sys.fri
        (hidingShape sys M.extData.d prm proof.active proof.logDegrees)
        (M.wellFormed sys.fri _ htwo)).claims
        (view M.toFieldModel sys.fri
          (hidingShape sys M.extData.d prm proof.active proof.logDegrees)
          (firstMessage ((openingClaimsZk sys proof ζ).map (·.commitment))
            (claimPoints (openingClaimsZk sys proof ζ))
            (claimValues (openingClaimsZk sys proof ζ))))
        com) := by
  by_contra hnf
  set shape := hidingShape sys M.extData.d prm proof.active proof.logDegrees with hshape_def
  set lb := sys.fri.logBlowup
  set H := logMaxHeight lb shape
  have hsh : claimShape (openingClaimsZk sys proof ζ) = shape := by
    rw [claimShape_openingClaimsZk prm sys proof hshape ζ, ← M.degree_eq]
  have huni := widthsUniform_openingClaimsZk proof hshape ζ
  have hpoint : ∀ r ∈ claimRefs lb shape,
      M.ext.toModel ((claimPoints (openingClaimsZk sys proof ζ)).getD r.pointIdx 0) ∉
        M.coset r.logHeight := by
    intro r hr
    rw [← hsh] at hr
    obtain ⟨c, hc, m, hm, po, hpo, hh, hpt⟩ :=
      exists_point_of_mem_claimRefs lb (openingClaimsZk sys proof ζ) hr 0
    have hmem : (⟨m.logDegree, claimedWidth m, m.points.size⟩ : MatrixShape) ∈ shape.flatten := by
      rw [← hsh]
      exact List.mem_flatten.mpr ⟨_, List.mem_map_of_mem (Array.mem_toList_iff.mpr hc),
        List.mem_map_of_mem (Array.mem_toList_iff.mpr hm)⟩
    have hm' := hoff _ hmem
    rw [hpt, hh]
    rcases point_of_mem_openingClaimsZk proof ζ hc hm hpo with h | h
    · rw [h]
      exact hm'.1
    · rw [h, nextPoint, M.ext.map_mul, M.embed]
      exact hm'.2
  have hsz : (claimPoints (openingClaimsZk sys proof ζ)).size =
      (pointRefs lb shape).length := by
    rw [← hsh]; exact size_claimPointsZk _ _
  obtain ⟨A, Pf, hAsub, hAcard, hPf, hagree⟩ :=
    exists_jointDecoder_of_not_claimsFailJoint M (com := com) sys.fri shape htwo hθρ _ _ _
      hsz hfinal hpoint hnf
  have heval : ∀ r ∈ claimRefs lb (claimShape (openingClaimsZk sys proof ζ)),
      (Pf (((openingClaimsZk sys proof ζ).map (·.commitment)).getD r.batch default)
          (batchDims lb ((claimShape (openingClaimsZk sys proof ζ)).getD r.batch []))
          r.matrix r.col r.logHeight).eval
          (M.ext.toModel ((claimPoints (openingClaimsZk sys proof ζ)).getD r.pointIdx 0)) =
        M.ext.toModel ((claimValues (openingClaimsZk sys proof ζ)).getD r.valueIdx 0) := by
    rw [hsh]; exact fun r hr => (hagree r hr).2
  -- The decoded shard tuple.
  let W₀ : ShardTuple sys proof.active (fun c => w12 c + qwOf M c.hidingView) K := fun i j =>
    let ci := (activeIndices proof.active)[i]
    let k := proof.logDegrees.getD i.val 0
    let gap := H - (k + 1 + lb)
    decodeOnSet ((A.image fun a => a ^ 2 ^ gap).image (M.shift * ·)) (2 ^ (k + 1))
      (circWordZk M sys prm com proof.active proof.logDegrees proof.stage1Commit
        proof.stage2Commit proof.quotientCommit (ci, i.val) j.val)
  have hPfk : ∀ (i : Fin (activeIndices proof.active).length) root dims mi col,
      Pf root dims mi col (proof.logDegrees.getD i.val 0 + 1 + lb) =
      decodeOnSet ((A.image fun a =>
          a ^ 2 ^ (H - (proof.logDegrees.getD i.val 0 + 1 + lb))).image (M.shift * ·))
        (2 ^ (proof.logDegrees.getD i.val 0 + 1))
        (M.colWord com root dims mi col (proof.logDegrees.getD i.val 0 + 1 + lb)) := by
    intro i root dims mi col
    rw [hPf, Nat.add_sub_cancel]
  -- Every column of every active circuit is named by a claim at that circuit's height.
  have hcolClaim : ∀ (i : Fin (activeIndices proof.active).length)
      (j : Fin (w12 (sys.circuits.getD (activeIndices proof.active)[i] default) +
        qwOf M (sys.circuits.getD (activeIndices proof.active)[i] default).hidingView)),
      ∃ r ∈ claimRefs lb shape,
        r.logHeight = proof.logDegrees.getD i.val 0 + 1 + lb ∧
        circWordZk M sys prm com proof.active proof.logDegrees proof.stage1Commit
            proof.stage2Commit proof.quotientCommit ((activeIndices proof.active)[i], i.val)
            j.val =
          M.colWord com (((openingClaimsZk sys proof ζ).map (·.commitment)).getD r.batch default)
            (batchDims lb (shape.getD r.batch [])) r.matrix r.col r.logHeight := by
    intro i ⟨j, hj⟩
    dsimp only
    set ci := (activeIndices proof.active)[i]
    set pos := i.val
    have hp : (ci, pos) ∈ (activeIndices proof.active).zipIdx :=
      getElem_mem_zipIdx (activeIndices proof.active) i
    obtain ⟨hci, hnoCommit⟩ := shapeOkZk_active hshape hp
    obtain ⟨-, -, -, -, hrows1, hrows2, hrowsQ, hrowsPre⟩ := active_of_shapeOkZk hshape hp
    obtain ⟨⟨ms0, hb0, hm0⟩, ⟨ms1, hb1, hm1⟩, ms2, hb2, hm2⟩ :=
      openingClaimsZk_traces (sys := sys) proof ζ hp
    set c := sys.hidingView.circuits.getD ci default with hc_def
    have hch : c = (sys.circuits.getD ci default).hidingView := getD_circuits_hidingView hci
    have hpw : c.preprocessedWidth = (sys.circuits.getD ci default).preprocessedWidth := by
      rw [hch]; rfl
    have hmw : c.mainWidth = (sys.circuits.getD ci default).mainWidth := by rw [hch]; rfl
    have hsw : c.stage2Width = (sys.circuits.getD ci default).stage2Width := by rw [hch]; rfl
    have hw12 : w12 c = w12 (sys.circuits.getD ci default) := by rw [hch]; rfl
    have hqwc : qwOf M c = qwOf M (sys.circuits.getD ci default).hidingView := by rw [hch]
    have hrows1' : rowsOk (proof.stage1Opened.getD pos #[]) 2 c.mainWidth = true := by
      rw [hmw]; exact hrows1
    have hrows2' : rowsOk (proof.stage2Opened.getD pos #[]) 2 c.stage2Width = true := by
      rw [hsw]; exact hrows2
    have hrowsPre' : (sys.preprocessedIndices.getD ci none).isNone = false →
        rowsOk (preprocessedRows sys proof ci) 2 c.preprocessedWidth = true := by
      rw [hpw]; exact hrowsPre
    have hrowsQ' : rowsOk (proof.quotientOpened.getD pos #[]) 1
        (c.quotientDegree * M.extData.d) = true := by
      rw [hch, Circuit.quotientDegree_hidingView, M.degree_eq]; exact hrowsQ
    have hfixed' : (sys.preprocessedIndices.getD ci none) = none → c.preprocessedWidth = 0 := by
      intro hn
      rw [hpw]
      exact hfixed ci (by rw [hn]; rfl)
    have hj' : j < w12 c + qwOf M c := by rw [hw12, hqwc]; exact hj
    by_cases h1 : j < c.preprocessedWidth
    · have hsome : sys.preprocessedIndices.getD ci none ≠ none := by
        intro hn
        have := hfixed' hn
        omega
      obtain ⟨root, hroot⟩ : ∃ root, sys.preprocessedCommit = some root := by
        cases hpc : sys.preprocessedCommit with
        | none => exact absurd (hnoCommit hpc) hsome
        | some root => exact ⟨root, rfl⟩
      obtain ⟨ms3, hb3, hm3⟩ := openingClaimsZk_fixed proof ζ hroot hp hci hsome
      obtain ⟨r, hr, hrb, hrm, hrc, hrh, hcom⟩ := exists_claimRef_col lb huni hb3
        hm3 (p := 0) (x := ζ) rfl (hrowsPre' (isNone_eq_false_of_ne_noneSZk hsome)) h1
      rw [hsh] at hr
      refine ⟨r, hr, hrh, ?_⟩
      rw [circWordZk_pre_eq M hroot h1, hcom, hrb, hrm, hrc, hrh]
    by_cases h2 : j < c.preprocessedWidth + c.mainWidth
    · obtain ⟨r, hr, hrb, hrm, hrc, hrh, hcom⟩ := exists_claimRef_col lb huni hb0
        hm0 (p := 0) (x := ζ) (j := j - c.preprocessedWidth) rfl hrows1' (by omega)
      rw [hsh] at hr
      refine ⟨r, hr, hrh, ?_⟩
      have hi' : j = c.preprocessedWidth + (j - c.preprocessedWidth) := by omega
      rw [hi', circWordZk_main_eq M (show j - c.preprocessedWidth < c.mainWidth by omega), hcom,
        hrb, hrm, hrc, hrh]
    by_cases h3 : j < w12 c
    · have h3' : j < c.preprocessedWidth + c.mainWidth + c.stage2Width := h3
      obtain ⟨r, hr, hrb, hrm, hrc, hrh, hcom⟩ := exists_claimRef_col lb huni hb1
        hm1 (p := 0) (x := ζ) (j := j - c.preprocessedWidth - c.mainWidth) rfl hrows2'
        (by omega)
      rw [hsh] at hr
      refine ⟨r, hr, hrh, ?_⟩
      have hi' : j = c.preprocessedWidth + c.mainWidth +
          (j - c.preprocessedWidth - c.mainWidth) := by omega
      rw [hi', circWordZk_stage2_eq M
        (show j - c.preprocessedWidth - c.mainWidth < c.stage2Width by omega), hcom, hrb, hrm, hrc,
        hrh]
    · obtain ⟨r, hr, hrb, hrm, hrc, hrh, hcom⟩ := exists_claimRef_col lb huni hb2
        hm2 (p := 0) (x := ζ) (j := j - w12 c) rfl hrowsQ'
        (by have : j < w12 c + qwOf M c := hj'; unfold qwOf at this; omega)
      rw [hsh] at hr
      refine ⟨r, hr, hrh, ?_⟩
      have hi' : j = w12 c + (j - w12 c) := by omega
      rw [hi', circWordZk_quot_eq M, hcom, hrb, hrm, hrc, hrh]
  -- The decoded boundary mask.
  have hf := shapeZkFacts_of_shapeOkZk hshape
  set km := maskMinHeight proof.logDegrees
  obtain ⟨msM, hbM, hmM⟩ := openingClaimsZk_mask (sys := sys) proof ζ hu
  have hrowsM : rowsOk (proof.stage2Opened.getD (activeIndices proof.active).length #[]) 1
      (maskWidthZk M proof.active) = true := by
    rw [maskWidthZk, M.degree_eq]; exact hf.mask hu
  let u₀ : Fin (maskWidthZk M proof.active) → K[X] := fun j =>
    decodeOnSet ((A.image fun a => a ^ 2 ^ (H - (km + 1 + lb))).image (M.shift * ·))
      (2 ^ (km + 1))
      (maskWordZk M sys prm com proof.active proof.logDegrees proof.stage2Commit j.val)
  have hPfm : ∀ root dims mi col, Pf root dims mi col (km + 1 + lb) =
      decodeOnSet ((A.image fun a => a ^ 2 ^ (H - (km + 1 + lb))).image (M.shift * ·))
        (2 ^ (km + 1)) (M.colWord com root dims mi col (km + 1 + lb)) := by
    intro root dims mi col
    rw [hPf, Nat.add_sub_cancel]
  have hmaskClaim : ∀ j : Fin (maskWidthZk M proof.active),
      ∃ r ∈ claimRefs lb shape, r.logHeight = km + 1 + lb ∧
        maskWordZk M sys prm com proof.active proof.logDegrees proof.stage2Commit j.val =
          M.colWord com (((openingClaimsZk sys proof ζ).map (·.commitment)).getD r.batch default)
            (batchDims lb (shape.getD r.batch [])) r.matrix r.col r.logHeight := by
    intro j
    obtain ⟨r, hr, hrb, hrm, hrc, hrh, hcom⟩ := exists_claimRef_col lb huni hbM hmM (p := 0)
      (x := ζ) rfl hrowsM j.isLt
    rw [hsh] at hr
    refine ⟨r, hr, hrh, ?_⟩
    unfold maskWordZk
    rw [hcom, hrb, hrm, hrc, hrh]
  -- The decoded pair lies in the shard-wide ball with the mask, witnessed by `A`.
  have hball : InShardBallZkMasked M sys prm com proof.active proof.logDegrees proof.stage1Commit
      proof.stage2Commit proof.quotientCommit θ (fun c => w12 c + qwOf M c.hidingView) W₀ u₀ := by
    refine ⟨fun i j => degree_decodeOnSet_lt _ _ _, fun j => degree_decodeOnSet_lt _ _ _, A,
      hAsub, hAcard, fun a ha i j => ?_, fun a ha j => ?_⟩
    · obtain ⟨r, hr, hrh, hword⟩ := hcolClaim i j
      have h1 := (hagree r hr).1 a ha
      have hPfr : Pf (((openingClaimsZk sys proof ζ).map (·.commitment)).getD r.batch default)
          (batchDims lb (shape.getD r.batch [])) r.matrix r.col r.logHeight = W₀ i j := by
        rw [hPf, hrh, Nat.add_sub_cancel]
        simpa only [W₀, hrh] using congrArg
          (decodeOnSet ((A.image fun a =>
            a ^ 2 ^ (H - (proof.logDegrees.getD i.val 0 + 1 + lb))).image (M.shift * ·))
            (2 ^ (proof.logDegrees.getD i.val 0 + 1))) hword.symm
      rw [hPfr, hrh] at h1
      rw [hrh] at hword
      dsimp only
      rw [congrFun hword _]
      exact h1
    · obtain ⟨r, hr, hrh, hword⟩ := hmaskClaim j
      have h1 := (hagree r hr).1 a ha
      have hPfr : Pf (((openingClaimsZk sys proof ζ).map (·.commitment)).getD r.batch default)
          (batchDims lb (shape.getD r.batch [])) r.matrix r.col r.logHeight = u₀ j := by
        rw [hPf, hrh, Nat.add_sub_cancel]
        simpa only [u₀, hrh] using congrArg
          (decodeOnSet ((A.image fun a => a ^ 2 ^ (H - (km + 1 + lb))).image (M.shift * ·))
            (2 ^ (km + 1))) hword.symm
      rw [hPfr, hrh] at h1
      rw [hrh] at hword
      dsimp only
      rw [congrFun hword _]
      exact h1
  -- The decoded masks explain the opened mask row.
  have hmaskVals : ∀ j < ((activeIndices proof.active).length - 1) * M.extData.d,
      (((proof.stage2Opened.getD (activeIndices proof.active).length #[]).getD 0 #[]).map
          M.ext.toModel).getD j 0 = (tupleAt u₀ j).eval (M.ext.toModel ζ) := by
    intro j hj
    have hj' : j < maskWidthZk M proof.active := hj
    have h := opened_rowWith M lb Pf huni heval hbM hmM (p := 0) (x := ζ)
      (w := maskWidthZk M proof.active) rfl hrowsM
    rw [getD_map_mapZk] at h
    rw [h, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_left hj', Option.getD_some,
      hsh, hPfm]
    unfold tupleAt
    rw [dite_eq_left hj']
    rfl
  -- Some active circuit fails the masked check at `ζ` on the decoded pair.
  obtain ⟨i, hzi⟩ := hfail W₀ u₀ hball
  set ci := (activeIndices proof.active)[i]
  set pos := i.val
  have hp : (ci, pos) ∈ (activeIndices proof.active).zipIdx :=
    getElem_mem_zipIdx (activeIndices proof.active) i
  have hpos : pos < (activeIndices proof.active).length := i.isLt
  obtain ⟨hci, hnoCommit⟩ := shapeOkZk_active hshape hp
  obtain ⟨-, -, -, -, hrows1, hrows2, hrowsQ, hrowsPre⟩ := active_of_shapeOkZk hshape hp
  obtain ⟨⟨ms0, hb0, hm0⟩, ⟨ms1, hb1, hm1⟩, ms2, hb2, hm2⟩ :=
    openingClaimsZk_traces (sys := sys) proof ζ hp
  set k := proof.logDegrees.getD pos 0
  set c := sys.hidingView.circuits.getD ci default with hc_def
  have hch : c = (sys.circuits.getD ci default).hidingView := getD_circuits_hidingView hci
  have hpw : c.preprocessedWidth = (sys.circuits.getD ci default).preprocessedWidth := by
    rw [hch]; rfl
  have hmw : c.mainWidth = (sys.circuits.getD ci default).mainWidth := by rw [hch]; rfl
  have hsw : c.stage2Width = (sys.circuits.getD ci default).stage2Width := by rw [hch]; rfl
  have hw12 : w12 c = w12 (sys.circuits.getD ci default) := by rw [hch]; rfl
  have hqwc : qwOf M c = qwOf M (sys.circuits.getD ci default).hidingView := by rw [hch]
  have hrows1' : rowsOk (proof.stage1Opened.getD pos #[]) 2 c.mainWidth = true := by
    rw [hmw]; exact hrows1
  have hrows2' : rowsOk (proof.stage2Opened.getD pos #[]) 2 c.stage2Width = true := by
    rw [hsw]; exact hrows2
  have hrowsPre' : (sys.preprocessedIndices.getD ci none).isNone = false →
      rowsOk (preprocessedRows sys proof ci) 2 c.preprocessedWidth = true := by
    rw [hpw]; exact hrowsPre
  have hrowsQ' : rowsOk (proof.quotientOpened.getD pos #[]) 1
      (c.quotientDegree * M.extData.d) = true := by
    rw [hch, Circuit.quotientDegree_hidingView, M.degree_eq]; exact hrowsQ
  have hfixed' : (sys.preprocessedIndices.getD ci none) = none → c.preprocessedWidth = 0 := by
    intro hn
    rw [hpw]
    exact hfixed ci (by rw [hn]; rfl)
  have hktwo : k + 1 + lb ≤ TwoAdicOps.twoAdicity (F := F) :=
    (height_le_logMaxHeight_of_memZk (prm := prm) (d := M.extData.d) hp).trans htwo
  have hprim := M.generator k (by omega)
  have hnext : M.ext.toModel (nextPoint (F := F) k ζ) = M.ext.toModel ζ * M.gen k := by
    rw [nextPoint, M.ext.map_mul, M.embed]
    rfl
  have hWlen : w12 c + qwOf M c =
      w12 (sys.circuits.getD ci default) + qwOf M (sys.circuits.getD ci default).hidingView := by
    rw [hw12, hqwc]
  have hmain : ∀ (p : ℕ) (x : EF), [ζ, nextPoint (F := F) k ζ][p]? = some x →
      ((proof.stage1Opened.getD pos #[]).map fun row => row.map M.ext.toModel).getD p #[] =
        Array.ofFn (n := c.mainWidth) fun j =>
          ((colsOfTuple c (qwOf M c) (W₀ i)).main j.val).eval (M.ext.toModel x) := by
    intro p x hx
    rw [opened_rowWith M lb Pf huni heval hb0 hm0 hx hrows1', hsh]
    refine Array.ext (by simp) fun j h₁ _ => ?_
    have hj : j < c.mainWidth := by simpa using h₁
    rw [Array.getElem_ofFn, Array.getElem_ofFn,
      colsOfTuple_main _ _ _ hj (by show _ < w12 (sys.circuits.getD ci default) + qwOf M (sys.circuits.getD ci default).hidingView; rw [← hWlen]; unfold w12; omega), hPfk i]
    dsimp only [W₀]
    rw [circWordZk_main_eq M hj]
  have hs2 : ∀ (p : ℕ) (x : EF), [ζ, nextPoint (F := F) k ζ][p]? = some x →
      ((proof.stage2Opened.getD pos #[]).map fun row => row.map M.ext.toModel).getD p #[] =
        Array.ofFn (n := c.stage2Width) fun j =>
          ((colsOfTuple c (qwOf M c) (W₀ i)).stage2 j.val).eval (M.ext.toModel x) := by
    intro p x hx
    rw [opened_rowWith M lb Pf huni heval hb1 hm1 hx hrows2', hsh]
    refine Array.ext (by simp) fun j h₁ _ => ?_
    have hj : j < c.stage2Width := by simpa using h₁
    rw [Array.getElem_ofFn, Array.getElem_ofFn,
      colsOfTuple_stage2 _ _ _ hj (by show _ < w12 (sys.circuits.getD ci default) + qwOf M (sys.circuits.getD ci default).hidingView; rw [← hWlen]; unfold w12; omega), hPfk i]
    dsimp only [W₀]
    rw [circWordZk_stage2_eq M hj]
  have hpre : ∀ (p : ℕ) (x : EF), [ζ, nextPoint (F := F) k ζ][p]? = some x →
      ((preprocessedRows sys proof ci).map fun row => row.map M.ext.toModel).getD p #[] =
        Array.ofFn (n := c.preprocessedWidth) fun j =>
          ((colsOfTuple c (qwOf M c) (W₀ i)).pre j.val).eval (M.ext.toModel x) := by
    intro p x hx
    by_cases hnone : sys.preprocessedIndices.getD ci none = none
    · have hw : c.preprocessedWidth = 0 := hfixed' hnone
      have hrows : preprocessedRows sys proof ci = #[] := by rw [preprocessedRows, hnone]
      rw [hrows, getD_map_mapZk, Array.getD_eq_getD_getElem?, Array.getElem?_empty,
        Option.getD_none, Array.map_empty]
      exact Array.ext (by rw [Array.size_ofFn, hw]; rfl) fun i h₁ _ => absurd h₁ (Nat.not_lt_zero i)
    · rcases hroot : sys.preprocessedCommit with _ | root
      · exact absurd (hnoCommit hroot) hnone
      · obtain ⟨ms3, hb3, hm3⟩ := openingClaimsZk_fixed proof ζ hroot hp hci hnone
        rw [opened_rowWith M lb Pf huni heval hb3 hm3 hx
          (hrowsPre' (isNone_eq_false_of_ne_noneSZk hnone)), hsh]
        refine Array.ext (by simp) fun j h₁ _ => ?_
        have hj : j < c.preprocessedWidth := by simpa using h₁
        rw [Array.getElem_ofFn, Array.getElem_ofFn,
          colsOfTuple_pre _ _ _ hj (by show _ < w12 (sys.circuits.getD ci default) + qwOf M (sys.circuits.getD ci default).hidingView; rw [← hWlen]; unfold w12; omega), hPfk i]
        dsimp only [W₀]
        rw [circWordZk_pre_eq M hroot hj]
  have hquot : ∀ j < c.quotientDegree * M.extData.d,
      (((proof.quotientOpened.getD pos #[]).getD 0 #[]).map M.ext.toModel).getD j 0 =
        ((colsOfTuple c (qwOf M c) (W₀ i)).quotient j).eval (M.ext.toModel ζ) := by
    intro j hj
    have h := opened_rowWith M lb Pf huni heval hb2 hm2 (p := 0) (x := ζ)
      (w := c.quotientDegree * M.extData.d) rfl hrowsQ'
    rw [getD_map_mapZk] at h
    rw [h, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_left hj, Option.getD_some,
      hsh, colsOfTuple_quotient _ _ _ (show j < qwOf M c from hj)
        (by have : j < qwOf M c := hj; show _ < w12 (sys.circuits.getD ci default) + qwOf M (sys.circuits.getD ci default).hidingView; rw [← hWlen]; omega), hPfk i]
    dsimp only [W₀]
    rw [circWordZk_quot_eq M]
  have hcheck' := hcheck
  simp only [constraintsOkZk, hu, ↓reduceIte, List.all_eq_true] at hcheck'
  have hci_ok := hcheck' (ci, pos) hp
  have key := (circuitOkMasked_iff_eval M c k (by omega) _ _ _ _ _ _ _ hpos _ _ _ _
    ((zetaOk_model M proof ζ hzeta).2 pos hpos)
    (colsOfTuple c (qwOf M c) (W₀ i)) (tupleAt u₀)
    (hpre 0 ζ rfl) (by have h := hpre 1 _ rfl; rwa [hnext] at h) (hmain 0 ζ rfl)
    (by have h := hmain 1 _ rfl; rwa [hnext] at h) (hs2 0 ζ rfl)
    (by have h := hs2 1 _ rfl; rwa [hnext] at h) hquot hmaskVals).mp hci_ok
  have hpub : shardPublics M (M.ext.toModel β) (M.ext.toModel γ) (M.ext.toModel acc0)
      (proof.intermediateAccumulators.map M.ext.toModel) pos =
      M.extData.publics (M.ext.toModel β) (M.ext.toModel γ)
        (M.ext.toModel (if pos = 0 then acc0 else proof.intermediateAccumulators.getD (pos - 1) 0))
        (M.ext.toModel (proof.intermediateAccumulators.getD pos 0)) := by
    rw [shardPublics, accIn, accOut, toModel_getD_array_map, toModel_getD_array_map,
      apply_ite M.ext.toModel]
  have hcols : colsOfTuple (sys.circuits.getD ci default).hidingView
      (qwOf M (sys.circuits.getD ci default).hidingView) (W₀ i) =
      colsOfTuple c (qwOf M c) (W₀ i) := by rw [hch]
  unfold CircZFailMasked maskedDeltaAt at hzi
  dsimp only at hzi
  rw [hpub, hcols] at hzi
  exact hzi key

end LinkMasked

end Cryptix.CertiFRI.Exec.Stark

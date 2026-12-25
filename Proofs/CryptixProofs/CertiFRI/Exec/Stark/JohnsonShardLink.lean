import CryptixProofs.CertiFRI.Theory.PcsRbrTensorJoint
import CryptixProofs.CertiFRI.Exec.Stark.JohnsonShardBall
import CryptixProofs.CertiFRI.Exec.MultiArity.TensorExec

/-!
# Joint-Agreement Link Lemmas for Single-Shard (`S = 1`) Johnson STARKs

Connects the shard-wide pullback Johnson ball failure `ShardZFailJ` (`JohnsonShardBall.lean`) to
joint-agreement PCS failure `ClaimsFailJoint` / `ClaimsFailJointMulti` (`PcsRbrTensorJoint.lean`):

* `exists_jointDecoder_of_not_claimsFailJoint`: if `¬ ClaimsFailJoint`, ONE dense subset
  `A ⊆ M.subgroup H` (`|A| ≥ θ · |M.subgroup H|`) defines a single decoder `Pf` across ALL
  heights `h = H - j` via `decodeOnSet ((A.image (· ^ 2 ^ j)).image (M.shift * ·))`.
* `claimsFailJoint_of_shardZFailJ`: `ShardZFailJ` + `OffCosets` + executable `constraintsOk` &
  `zetaOk` implies `ClaimsFailJoint`.
* `claimsFailJointMulti_of_claimsFailJoint`: under any valid multi-arity schedule (`scheduleValid`),
  binary `ClaimsFailJoint` implies multi-arity `ClaimsFailJointMulti` with the exact same `A`.
-/

namespace Cryptix.CertiFRI.Exec.Stark

open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.PcsRbr Polynomial

variable {F EF D K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Field K] [DecidableEq K]

/-! ## 1. Joint decoder from `¬ ClaimsFailJoint` -/

section JointDecoder

variable [Inhabited D] (M : StarkModel F EF K)

omit [DecidableEq K] in
private theorem inputRoots_firstMessageJ (params : FriParams) (shape : ClaimShape)
    (hshape : logMaxHeight params.logBlowup shape ≤ TwoAdicOps.twoAdicity (F := F))
    (commitments : Array D) (points values : Array EF)
    (b : Fin (modelParams M.toFieldModel params shape (M.wellFormed params shape hshape)).batches) :
    (view M.toFieldModel params shape
        (firstMessage (F := F) commitments points values)).inputRoots b =
      commitments.getD b.val default := by
  simp only [view, Checks.digestsIn_firstMessage, List.getD_eq_getElem?_getD,
    Array.getElem?_toList, Array.getD_eq_getD_getElem?]

omit [DecidableEq K] in
private theorem point_firstMessageJ (params : FriParams) (shape : ClaimShape)
    (commitments : Array D) (points values : Array EF)
    (hpoints : points.size = (pointRefs params.logBlowup shape).length) {j : ℕ}
    (hj : j ≤ numRounds params shape)
    (k : Fin (levelClaims params.logBlowup shape (logMaxHeight params.logBlowup shape) j).length) :
    (view M.toFieldModel params shape (firstMessage (F := F) commitments points values)).point j
        k =
      M.ext.toModel (points.getD
        ((levelClaims params.logBlowup shape (logMaxHeight params.logBlowup shape) j).get
          k).pointIdx 0) := by
  have hk : ((levelClaims params.logBlowup shape (logMaxHeight params.logBlowup shape) j).get
      k).pointIdx < (points.toList.map M.ext.toModel).length := by
    rw [List.length_map, Array.length_toList, hpoints]
    exact Arith.pointIdx_lt_of_mem_levelClaims (List.get_mem _ k)
  rw [Arith.view_point M.toFieldModel params shape _ hj k, Arith.extsIn_firstMessage,
    List.getD_append _ _ _ _ hk, toModel_getD_toList_map]

omit [DecidableEq K] in
private theorem value_firstMessageJ (params : FriParams) (shape : ClaimShape)
    (commitments : Array D) (points values : Array EF)
    (hpoints : points.size = (pointRefs params.logBlowup shape).length) {j : ℕ}
    (hj : j ≤ numRounds params shape)
    (k : Fin (levelClaims params.logBlowup shape (logMaxHeight params.logBlowup shape) j).length) :
    (view M.toFieldModel params shape (firstMessage (F := F) commitments points values)).value j
        k =
      M.ext.toModel (values.getD
        ((levelClaims params.logBlowup shape (logMaxHeight params.logBlowup shape) j).get
          k).valueIdx 0) := by
  have hlen : (points.toList.map M.ext.toModel).length =
      (pointRefs params.logBlowup shape).length := by
    rw [List.length_map, Array.length_toList, hpoints]
  rw [Arith.view_value M.toFieldModel params shape _ hj k, Arith.extsIn_firstMessage, ← hlen,
    List.getD_append_right _ _ _ _ (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
    toModel_getD_toList_map]

/-- **One joint decoder across all heights from `¬ ClaimsFailJoint`.**
If the claims of an opening do not fail jointly (`¬ ClaimsFailJoint`), then there is ONE dense set
`A ⊆ M.subgroup H` (`θ * |M.subgroup H| ≤ |A|`) and one decoder `Pf` (decoding on the coset image
`(A.image (· ^ 2 ^ (H - ht))).image (M.shift * ·)`) such that every claimed column agrees with
`Pf` at `M.shift * a ^ 2 ^ (H - c.logHeight)` for all `a ∈ A` and takes its claimed value at its
opening point. -/
theorem exists_jointDecoder_of_not_claimsFailJoint {θ : ℝ} {com : Compiled.Committed K D}
    (params : FriParams) (shape : ClaimShape)
    (hshape : logMaxHeight params.logBlowup shape ≤ TwoAdicOps.twoAdicity (F := F))
    (hθρ : (1 / 2 : ℝ) ^ params.logBlowup < θ) (commitments : Array D) (points values : Array EF)
    (hpoints : points.size = (pointRefs params.logBlowup shape).length)
    (hfinal : ∀ m ∈ shape.flatten, params.logFinalHeight ≤ m.logDegree + params.logBlowup)
    (hpoint : ∀ c ∈ claimRefs params.logBlowup shape,
      M.ext.toModel (points.getD c.pointIdx 0) ∉ M.coset c.logHeight)
    (hnf : ¬ ClaimsFailJoint
      (modelParams M.toFieldModel params shape (M.wellFormed params shape hshape)).ldt
      (modelParams M.toFieldModel params shape (M.wellFormed params shape hshape)).shift θ
      ((modelParams M.toFieldModel params shape (M.wellFormed params shape hshape)).claims
        (view M.toFieldModel params shape (firstMessage commitments points values)) com)) :
    let H := logMaxHeight params.logBlowup shape
    ∃ (A : Finset K) (Pf : D → Array Dimensions → ℕ → ℕ → ℕ → K[X]),
      A ⊆ M.subgroup H ∧ θ * (M.subgroup H).card ≤ A.card ∧
      (∀ root dims mi col ht, Pf root dims mi col ht =
        decodeOnSet ((A.image fun a => a ^ 2 ^ (H - ht)).image (M.shift * ·))
          (2 ^ (ht - params.logBlowup)) (M.colWord com root dims mi col ht)) ∧
      ∀ c ∈ claimRefs params.logBlowup shape,
        (∀ a ∈ A,
          M.colWord com (commitments.getD c.batch default)
              (batchDims params.logBlowup (shape.getD c.batch [])) c.matrix c.col c.logHeight
              (M.shift * a ^ 2 ^ (H - c.logHeight)) =
            (Pf (commitments.getD c.batch default)
              (batchDims params.logBlowup (shape.getD c.batch [])) c.matrix c.col
              c.logHeight).eval (M.shift * a ^ 2 ^ (H - c.logHeight))) ∧
        (Pf (commitments.getD c.batch default)
            (batchDims params.logBlowup (shape.getD c.batch [])) c.matrix c.col c.logHeight).eval
            (M.ext.toModel (points.getD c.pointIdx 0)) =
          M.ext.toModel (values.getD c.valueIdx 0) := by
  intro H
  set P := modelParams M.toFieldModel params shape (M.wellFormed params shape hshape)
  obtain ⟨A, hAsub, hAcard, hhold⟩ := not_not.mp hnf
  have hdom0 : P.ldt.domain 0 = M.subgroup H := rfl
  rw [hdom0] at hAsub hAcard
  refine ⟨A, fun root dims mi col ht =>
      decodeOnSet ((A.image fun a => a ^ 2 ^ (H - ht)).image (M.shift * ·))
        (2 ^ (ht - params.logBlowup)) (M.colWord com root dims mi col ht),
    hAsub, hAcard, fun _ _ _ _ _ => rfl, fun c hc => ?_⟩
  obtain ⟨ms, hms, hcms⟩ := exists_matrix_of_mem_claimRefs shape hc
  have hle : ms.logDegree + params.logBlowup ≤ H := le_logMaxHeight hms
  have hfin := hfinal ms hms
  have hheight : params.logFinalHeight ≤ H := hfin.trans hle
  set j := H - c.logHeight
  have hlog : c.logHeight + j = H := by omega
  have hjn : j ≤ H := by omega
  have hn : H - j = c.logHeight := by omega
  have hj : j ≤ numRounds params shape := by unfold numRounds; omega
  have hmem : c ∈ levelClaims params.logBlowup shape H j :=
    List.mem_filter.mpr ⟨hc, beq_iff_eq.mpr hlog⟩
  obtain ⟨k, hk⟩ := List.mem_iff_get.mp hmem
  obtain ⟨Q, hQ, hQz, hQA⟩ := hhold j hj k
  have hdeg : P.ldt.degree j = 2 ^ (c.logHeight - params.logBlowup) := by
    rw [ldt_degree_eq M params shape hshape hheight hj, hn]
  have hword := claims_f_eq_colWord M params shape hshape
    (view M.toFieldModel params shape (firstMessage commitments points values)) com hjn k
  rw [inputRoots_firstMessageJ M params shape hshape, hn] at hword
  have hbatch : ((modelParams M.toFieldModel params shape (M.wellFormed params shape hshape)).slot
      j k).batch.val = c.batch := congrArg ClaimRef.batch hk
  have hmat : ((modelParams M.toFieldModel params shape (M.wellFormed params shape hshape)).slot
      j k).matrix = c.matrix := congrArg ClaimRef.matrix hk
  have hcol : ((modelParams M.toFieldModel params shape (M.wellFormed params shape hshape)).slot
      j k).col = c.col := congrArg ClaimRef.col hk
  have hdims : (modelParams M.toFieldModel params shape (M.wellFormed params shape hshape)).dims
      ((modelParams M.toFieldModel params shape (M.wellFormed params shape hshape)).slot j k).batch =
      batchDims params.logBlowup (shape.getD c.batch []) := by
    show batchDims params.logBlowup (shape.getD _ []) = _
    rw [hbatch]
  rw [hdims, hbatch, hmat, hcol] at hword
  have hpt_eq : (P.claims (view M.toFieldModel params shape
      (firstMessage commitments points values)) com j k).z =
      M.ext.toModel (points.getD c.pointIdx 0) := by
    show (view M.toFieldModel params shape _).point j k = _
    rw [point_firstMessageJ M params shape commitments points values hpoints hj k, hk]
  have hval_eq : (P.claims (view M.toFieldModel params shape
      (firstMessage commitments points values)) com j k).y =
      M.ext.toModel (values.getD c.valueIdx 0) := by
    show (view M.toFieldModel params shape _).value j k = _
    rw [value_firstMessageJ M params shape commitments points values hpoints hj k, hk]
  -- Every point `M.shift * a ^ 2 ^ j` (`a ∈ A`) lies in `M.coset c.logHeight`, hence ≠ opening point.
  have hmemCoset : ∀ a ∈ A, M.shift * a ^ 2 ^ j ∈ M.coset c.logHeight := by
    intro a ha
    have hpow : a ^ 2 ^ j ∈ P.ldt.domain j :=
      Cryptix.CertiFRI.Soundness.pow_mem P.ldt (hdom0.symm ▸ hAsub ha) hj
    have hcos := coset_eq M params shape hshape hjn
    rw [hn] at hcos
    rw [← hcos]
    exact Finset.mem_image_of_mem _ hpow
  have hQagree : ∀ x ∈ (A.image fun a => a ^ 2 ^ j).image (M.shift * ·),
      M.colWord com (commitments.getD c.batch default)
        (batchDims params.logBlowup (shape.getD c.batch [])) c.matrix c.col c.logHeight x =
        Q.eval x := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy
    have hne : M.shift * a ^ 2 ^ j ≠ M.ext.toModel (points.getD c.pointIdx 0) :=
      fun heq => hpoint c hc (heq ▸ hmemCoset a ha)
    have h1 := hQA a ha (by rw [hpt_eq]; exact hne)
    rw [hword] at h1
    exact h1
  -- Cardinality of `B_j = (A.image (· ^ 2 ^ j)).image (M.shift * ·)` exceeds `2 ^ (c.logHeight - lb)`.
  have hBj_card : θ * (M.coset c.logHeight).card ≤
      ((A.image fun a => a ^ 2 ^ j).image (M.shift * ·)).card := by
    have hinj : Function.Injective (M.shift * · : K → K) := mul_right_injective₀ M.shift_ne
    have hcos := coset_eq M params shape hshape hjn
    rw [hn] at hcos
    have hsh : (modelParams M.toFieldModel params shape (M.wellFormed params shape hshape)).shift =
        M.shift := rfl
    rw [hsh] at hcos
    rw [Finset.card_image_of_injective _ hinj, ← hcos,
      Finset.card_image_of_injective _ hinj]
    exact Cryptix.CertiFRI.Soundness.dense_image P.ldt (hdom0.symm ▸ hAsub) (hdom0.symm ▸ hAcard) hj
  have hcardCoset : (M.coset c.logHeight).card = 2 ^ c.logHeight :=
    M.card_coset (by omega)
  have hcardB : 2 ^ (c.logHeight - params.logBlowup) + 1 ≤
      ((A.image fun a => a ^ 2 ^ j).image (M.shift * ·)).card := by
    have hρ : (1 / 2 : ℝ) ^ params.logBlowup * (2 : ℝ) ^ c.logHeight =
        (2 : ℝ) ^ (c.logHeight - params.logBlowup) := by
      rw [hcms, Nat.add_sub_cancel, pow_add, ← mul_assoc, mul_comm ((1 / 2 : ℝ) ^ _),
        mul_assoc, ← mul_pow]
      norm_num
    have hlt : ((2 ^ (c.logHeight - params.logBlowup) : ℕ) : ℝ) <
        ((A.image fun a => a ^ 2 ^ j).image (M.shift * ·)).card := by
      rw [hcardCoset] at hBj_card
      push_cast
      rw [← hρ]
      have h2 : (0 : ℝ) < (2 : ℝ) ^ c.logHeight := by positivity
      calc (1 / 2 : ℝ) ^ params.logBlowup * (2 : ℝ) ^ c.logHeight <
            θ * (2 : ℝ) ^ c.logHeight := mul_lt_mul_of_pos_right hθρ h2
        _ ≤ _ := by exact_mod_cast hBj_card
    exact Nat.cast_lt.mp hlt
  have hPfQ : decodeOnSet ((A.image fun a => a ^ 2 ^ j).image (M.shift * ·))
      (2 ^ (c.logHeight - params.logBlowup))
      (M.colWord com (commitments.getD c.batch default)
        (batchDims params.logBlowup (shape.getD c.batch [])) c.matrix c.col c.logHeight) = Q :=
    decodeOnSet_eq hcardB (by rwa [← hdeg]) hQagree
  refine ⟨fun a ha => ?_, ?_⟩
  · beta_reduce
    rw [hPfQ]
    exact hQagree _ (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ ha))
  · beta_reduce
    rw [hPfQ, ← hpt_eq, ← hval_eq]
    exact hQz

end JointDecoder

/-! ## 2. Shard-wide Johnson link (`ShardZFailJ → ClaimsFailJoint`) -/

section ShardLink

variable {M : StarkModel F EF K} {sys : System F D}

private theorem length_flatMap_zipIdxJ {α β : Type} (f : α × ℕ → List β) (g : α → ℕ)
    (h : ∀ p, (f p).length = g p.1) (l : List α) (n : ℕ) :
    ((l.zipIdx n).flatMap f).length = (l.map g).sum := by
  induction l generalizing n with
  | nil => rfl
  | cons a l ih =>
    rw [List.zipIdx_cons, List.flatMap_cons, List.length_append, h, ih, List.map_cons,
      List.sum_cons]

omit [FieldOps EF] in
private theorem size_claimPointsJ (lb : ℕ) (claims : Array (CommitmentOpening EF D)) :
    (claimPoints claims).size = (pointRefs lb (claimShape claims)).length := by
  rw [pointRefs, length_flatMap_zipIdxJ _ (fun mats => (mats.map (·.numPoints)).sum)
    (fun p => length_flatMap_zipIdxJ _ (·.numPoints) (fun q => List.length_replicate) p.1 0)]
  simp only [claimPoints, claimShape, List.size_toArray, List.length_flatMap, List.map_map,
    List.length_map, Array.length_toList, Function.comp_def]

private theorem getElem?_map_zipIdxJ {α β : Type} (f : α × ℕ → β) {l : List α} {a : α} {i : ℕ}
    (h : (a, i) ∈ l.zipIdx) : (l.zipIdx.map f).toArray[i]? = some (f (a, i)) := by
  rw [List.getElem?_toArray, List.getElem?_map, List.getElem?_zipIdx,
    List.mem_zipIdx_iff_getElem?.mp h, Option.map_some, Option.map_some, Nat.zero_add]

private theorem getElem?_filterMapJ {α β : Type} (f : α → Option β) {l : List α} {i : ℕ} {a : α}
    {y : β} (ha : l[i]? = some a) (hy : f a = some y) :
    (l.filterMap f)[((l.take i).filter fun c => (f c).isSome).length]? = some y := by
  induction l generalizing i with
  | nil => cases ha
  | cons b l ih =>
    cases i with
    | zero =>
      rw [List.getElem?_cons_zero, Option.some.injEq] at ha
      rw [ha, List.filterMap_cons_some hy]; rfl
    | succ i =>
      rw [List.getElem?_cons_succ] at ha
      rw [List.take_succ_cons]
      cases hb : f b with
      | none =>
        rw [List.filterMap_cons_none hb, List.filter_cons_of_neg (by rw [hb]; simp)]
        exact ih ha
      | some z =>
        rw [List.filterMap_cons_some hb, List.filter_cons_of_pos (by rw [hb]; rfl),
          List.length_cons, List.getElem?_cons_succ]
        exact ih ha

private theorem idxOf?_of_mem_zipIdxJ {l : List ℕ} (hl : l.Nodup) {a i : ℕ}
    (h : (a, i) ∈ l.zipIdx) : l.idxOf? a = some i := by
  have hi := List.mem_zipIdx_iff_getElem?.mp h
  obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.mp hi
  rw [List.idxOf?, List.findIdx?_eq_some_iff_getElem]
  refine ⟨hlt, by simpa using hget, fun j hji => ?_⟩
  have hne : l[j] ≠ l[i] := fun e => by
    have := (List.Nodup.getElem_inj_iff hl).mp e; omega
  simpa [hget] using hne

private theorem getElem?_filterMap_rangeJ {β : Type} (f : ℕ → Option β) (q : ℕ → Bool)
    (hq : ∀ c, (f c).isSome = q c) {n i : ℕ} (hi : i < n) {y : β} (hy : f i = some y) :
    ((List.range n).filterMap f)[((List.range i).filter q).length]? = some y := by
  have h := getElem?_filterMapJ f (List.getElem?_range hi) hy
  rwa [List.take_range, min_eq_left hi.le, show (fun c => (f c).isSome) = q from funext hq] at h

private theorem getD_map_mapJ {α β : Type} (φ : α → β) (ms : Array (Array α)) (i : ℕ) :
    (ms.map fun row => row.map φ).getD i #[] = (ms.getD i #[]).map φ := by
  rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.getElem?_map]
  cases ms[i]? with
  | none => exact Array.map_empty.symm
  | some a => rfl

omit [TwoAdicOps F] in
/-- `shapeOk_activeJ`, for the shape check with any quotient-domain bound `qlog` (`Stark.shapeOkWith`). -/
private theorem shapeOk_activeJWith {qlog : Stark.Circuit F → ℕ} {InputProof CommitProof : Type}
    {proof : Proof F EF D InputProof CommitProof} (h : shapeOkWith qlog sys proof = true) {ci pos : ℕ}
    (hp : (ci, pos) ∈ (activeIndices proof.active).zipIdx) :
    ci < sys.circuits.size ∧
      (sys.preprocessedCommit = none → sys.preprocessedIndices.getD ci none = none) ∧
      rowsOk (proof.stage1Opened.getD pos #[]) 2 (sys.circuits.getD ci default).mainWidth = true ∧
      rowsOk (proof.stage2Opened.getD pos #[]) 2 (sys.circuits.getD ci default).stage2Width = true ∧
      (sys.preprocessedIndices.getD ci none ≠ none →
        rowsOk (preprocessedRows sys proof ci) 2
          (sys.circuits.getD ci default).preprocessedWidth = true) ∧
      rowsOk (proof.quotientOpened.getD pos #[]) 1
        ((sys.circuits.getD ci default).quotientDegree *
          ExtensionOps.degree (F := F) (EF := EF)) = true := by
  rw [Stark.shapeOkWith] at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, hsize⟩, -⟩, -⟩, hcommit⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, hact⟩ := h
  have hact' := List.all_eq_true.mp hact (ci, pos) hp
  simp only [Bool.and_eq_true] at hact'
  obtain ⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, h1⟩, h2⟩, hpre⟩, hq⟩ := hact'
  refine ⟨?_, fun hnone => ?_, h1, h2, fun hsome => ?_, hq⟩
  · have hmem : ci ∈ activeIndices proof.active :=
      List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hp)
    rw [← beq_iff_eq.mp hsize]
    exact List.mem_range.mp (List.mem_filter.mp hmem).1
  · rw [hnone] at hcommit
    have hlen : (List.filter Option.isSome sys.preprocessedIndices.toList).length = 0 := by
      simpa using hcommit
    rw [Array.getD_eq_getD_getElem?]
    rcases hget : sys.preprocessedIndices[ci]? with _ | a
    · rfl
    · have ha := List.filter_eq_nil_iff.mp (List.eq_nil_of_length_eq_zero hlen) a
        (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hget))
      rw [Option.getD_some]; simpa using ha
  · rcases (Bool.or_eq_true _ _).mp hpre with hn | hr
    · exact absurd (Option.isNone_iff_eq_none.mp hn) hsome
    · exact hr

omit [TwoAdicOps F] in
private theorem shapeOk_activeJ {InputProof CommitProof : Type}
    {proof : Proof F EF D InputProof CommitProof} (h : shapeOk sys proof = true) {ci pos : ℕ}
    (hp : (ci, pos) ∈ (activeIndices proof.active).zipIdx) :
    ci < sys.circuits.size ∧
      (sys.preprocessedCommit = none → sys.preprocessedIndices.getD ci none = none) ∧
      rowsOk (proof.stage1Opened.getD pos #[]) 2 (sys.circuits.getD ci default).mainWidth = true ∧
      rowsOk (proof.stage2Opened.getD pos #[]) 2 (sys.circuits.getD ci default).stage2Width = true ∧
      (sys.preprocessedIndices.getD ci none ≠ none →
        rowsOk (preprocessedRows sys proof ci) 2
          (sys.circuits.getD ci default).preprocessedWidth = true) ∧
      rowsOk (proof.quotientOpened.getD pos #[]) 1
        ((sys.circuits.getD ci default).quotientDegree *
          ExtensionOps.degree (F := F) (EF := EF)) = true :=
  shapeOk_activeJWith (qlog := Stark.quotientLog) (h := h) (hp := hp)

private theorem openingClaims_tracesJ {InputProof CommitProof : Type} (sys : System F D)
    (proof : Proof F EF D InputProof CommitProof) (ζ : EF) {ci pos : ℕ}
    (hp : (ci, pos) ∈ (activeIndices proof.active).zipIdx) :
    (∃ ms, (openingClaims sys proof ζ)[0]? = some ⟨proof.stage1Commit, ms⟩ ∧
        ms[pos]? = some (matrixOpening (proof.logDegrees.getD pos 0)
          [ζ, nextPoint (F := F) (proof.logDegrees.getD pos 0) ζ]
          (proof.stage1Opened.getD pos #[]))) ∧
      (∃ ms, (openingClaims sys proof ζ)[1]? = some ⟨proof.stage2Commit, ms⟩ ∧
        ms[pos]? = some (matrixOpening (proof.logDegrees.getD pos 0)
          [ζ, nextPoint (F := F) (proof.logDegrees.getD pos 0) ζ]
          (proof.stage2Opened.getD pos #[]))) ∧
      ∃ ms, (openingClaims sys proof ζ)[2]? = some ⟨proof.quotientCommit, ms⟩ ∧
        ms[pos]? = some (matrixOpening (proof.logDegrees.getD pos 0) [ζ]
          (proof.quotientOpened.getD pos #[])) :=
  ⟨⟨_, (Array.getElem?_append_left (show 0 < 3 by omega)).trans rfl, getElem?_map_zipIdxJ _ hp⟩,
    ⟨_, (Array.getElem?_append_left (show 1 < 3 by omega)).trans rfl, getElem?_map_zipIdxJ _ hp⟩,
    ⟨_, (Array.getElem?_append_left (show 2 < 3 by omega)).trans rfl, getElem?_map_zipIdxJ _ hp⟩⟩

private theorem openingClaims_fixedJ {InputProof CommitProof : Type} (sys : System F D)
    (proof : Proof F EF D InputProof CommitProof) (ζ : EF) {root : D}
    (hroot : sys.preprocessedCommit = some root) {ci pos : ℕ}
    (hp : (ci, pos) ∈ (activeIndices proof.active).zipIdx) (hci : ci < sys.circuits.size)
    (hsome : sys.preprocessedIndices.getD ci none ≠ none) :
    ∃ ms, (openingClaims sys proof ζ)[3]? = some ⟨root, ms⟩ ∧
      ms[fixedRank sys ci]? = some (matrixOpening (proof.logDegrees.getD pos 0)
        [ζ, nextPoint (F := F) (proof.logDegrees.getD pos 0) ζ]
        (preprocessedRows sys proof ci)) := by
  have hidx : (activeIndices proof.active).idxOf? ci = some pos :=
    idxOf?_of_mem_zipIdxJ (List.Nodup.filter _ List.nodup_range) hp
  have key : ∀ a b c d : CommitmentOpening EF D, (#[a, b, c] ++ #[d])[3]? = some d :=
    fun _ _ _ _ => rfl
  simp only [openingClaims, hroot]
  refine ⟨_, key _ _ _ _, ?_⟩
  rw [List.getElem?_toArray]
  refine getElem?_filterMap_rangeJ _ _ (fun c => ?_) hci ?_
  · rcases sys.preprocessedIndices.getD c none with _ | slot
    · rfl
    · cases List.idxOf? c (activeIndices proof.active) <;> rfl
  · rw [ite_eq_right (by rw [Option.isNone_iff_eq_none]; exact hsome), hidx]

private theorem circWord_pre_eqJ {com : Compiled.Committed K D}
    {active : Array Bool} {logDegrees : Array ℕ} {stage1 stage2 quot root : D} {ci pos j : ℕ}
    (hroot : sys.preprocessedCommit = some root)
    (hj : j < (sys.circuits.getD ci default).preprocessedWidth) :
    circWord M sys com active logDegrees stage1 stage2 quot (ci, pos) j =
      M.colWord com root
        (batchDims sys.fri.logBlowup ((starkShape sys M.extData.d active logDegrees).getD 3 []))
        (fixedRank sys ci) j (logDegrees.getD pos 0 + sys.fri.logBlowup) := by
  simp only [circWord, hj, ↓reduceIte, hroot]

private theorem circWord_main_eqJ {com : Compiled.Committed K D}
    {active : Array Bool} {logDegrees : Array ℕ} {stage1 stage2 quot : D} {ci pos j : ℕ}
    (hj : j < (sys.circuits.getD ci default).mainWidth) :
    circWord M sys com active logDegrees stage1 stage2 quot (ci, pos)
        ((sys.circuits.getD ci default).preprocessedWidth + j) =
      M.colWord com stage1
        (batchDims sys.fri.logBlowup ((starkShape sys M.extData.d active logDegrees).getD 0 []))
        pos j (logDegrees.getD pos 0 + sys.fri.logBlowup) := by
  have h1 : ¬ (sys.circuits.getD ci default).preprocessedWidth + j <
      (sys.circuits.getD ci default).preprocessedWidth := by omega
  have h2 : (sys.circuits.getD ci default).preprocessedWidth + j <
      (sys.circuits.getD ci default).preprocessedWidth +
        (sys.circuits.getD ci default).mainWidth := by omega
  simp only [circWord, h1, h2, ↓reduceIte, Nat.add_sub_cancel_left]

private theorem circWord_stage2_eqJ {com : Compiled.Committed K D}
    {active : Array Bool} {logDegrees : Array ℕ} {stage1 stage2 quot : D} {ci pos j : ℕ}
    (hj : j < (sys.circuits.getD ci default).stage2Width) :
    circWord M sys com active logDegrees stage1 stage2 quot (ci, pos)
        ((sys.circuits.getD ci default).preprocessedWidth +
          (sys.circuits.getD ci default).mainWidth + j) =
      M.colWord com stage2
        (batchDims sys.fri.logBlowup ((starkShape sys M.extData.d active logDegrees).getD 1 []))
        pos j (logDegrees.getD pos 0 + sys.fri.logBlowup) := by
  have h1 : ¬ (sys.circuits.getD ci default).preprocessedWidth +
      (sys.circuits.getD ci default).mainWidth + j <
      (sys.circuits.getD ci default).preprocessedWidth := by omega
  have h2 : ¬ (sys.circuits.getD ci default).preprocessedWidth +
      (sys.circuits.getD ci default).mainWidth + j <
      (sys.circuits.getD ci default).preprocessedWidth +
        (sys.circuits.getD ci default).mainWidth := by omega
  have h3 : (sys.circuits.getD ci default).preprocessedWidth +
      (sys.circuits.getD ci default).mainWidth + j < w12 (sys.circuits.getD ci default) := by
    unfold w12; omega
  have h : (sys.circuits.getD ci default).preprocessedWidth +
      (sys.circuits.getD ci default).mainWidth + j - (sys.circuits.getD ci default).preprocessedWidth -
        (sys.circuits.getD ci default).mainWidth = j := by omega
  simp only [circWord, h1, h2, h3, ↓reduceIte, h]

private theorem circWord_quot_eqJ {com : Compiled.Committed K D}
    {active : Array Bool} {logDegrees : Array ℕ} {stage1 stage2 quot : D} {ci pos j : ℕ} :
    circWord M sys com active logDegrees stage1 stage2 quot (ci, pos)
        (w12 (sys.circuits.getD ci default) + j) =
      M.colWord com quot
        (batchDims sys.fri.logBlowup ((starkShape sys M.extData.d active logDegrees).getD 2 []))
        pos j (logDegrees.getD pos 0 + sys.fri.logBlowup) := by
  have h1 : ¬ w12 (sys.circuits.getD ci default) + j <
      (sys.circuits.getD ci default).preprocessedWidth := by unfold w12; omega
  have h2 : ¬ w12 (sys.circuits.getD ci default) + j <
      (sys.circuits.getD ci default).preprocessedWidth +
        (sys.circuits.getD ci default).mainWidth := by unfold w12; omega
  have h3 : ¬ w12 (sys.circuits.getD ci default) + j < w12 (sys.circuits.getD ci default) := by
    omega
  simp only [circWord, h1, h2, h3, ↓reduceIte, Nat.add_sub_cancel_left]

/-- `claimsFailJoint_of_shardZFailJ`, for the shape check with any quotient-domain bound `qlog` (`Stark.shapeOkWith`). -/
theorem claimsFailJoint_of_shardZFailJWith {qlog : Stark.Circuit F → ℕ} [Inhabited D] {InputProof CommitProof : Type}
    {θ : ℝ} {com : Compiled.Committed K D} (hfixed : sys.FixedOk)
    (proof : Proof F EF D InputProof CommitProof) (hshape : shapeOkWith qlog sys proof = true)
    (β γ acc0 α ζ : EF)
    (hcheck : constraintsOk sys proof β γ acc0 α ζ = true) (hzeta : zetaOk proof ζ = true)
    (htwo : logMaxHeight sys.fri.logBlowup
      (starkShape sys M.extData.d proof.active proof.logDegrees) ≤
        TwoAdicOps.twoAdicity (F := F))
    (hfinal : ∀ m ∈ (starkShape sys M.extData.d proof.active proof.logDegrees).flatten,
      sys.fri.logFinalHeight ≤ m.logDegree + sys.fri.logBlowup)
    (hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ)
    (hoff : OffCosets M sys proof.active proof.logDegrees (M.ext.toModel ζ))
    (hfail : ShardZFailJ M sys θ com proof.active proof.logDegrees proof.stage1Commit
      proof.stage2Commit proof.quotientCommit (M.ext.toModel β) (M.ext.toModel γ)
      (M.ext.toModel acc0) (proof.intermediateAccumulators.map M.ext.toModel) (M.ext.toModel α)
      (M.ext.toModel ζ)) :
    ClaimsFailJoint
      (modelParams M.toFieldModel sys.fri
        (starkShape sys M.extData.d proof.active proof.logDegrees)
        (M.wellFormed sys.fri _ htwo)).ldt
      (modelParams M.toFieldModel sys.fri
        (starkShape sys M.extData.d proof.active proof.logDegrees)
        (M.wellFormed sys.fri _ htwo)).shift θ
      ((modelParams M.toFieldModel sys.fri
        (starkShape sys M.extData.d proof.active proof.logDegrees)
        (M.wellFormed sys.fri _ htwo)).claims
        (view M.toFieldModel sys.fri (starkShape sys M.extData.d proof.active proof.logDegrees)
          (firstMessage ((openingClaims sys proof ζ).map (·.commitment))
            (claimPoints (openingClaims sys proof ζ)) (claimValues (openingClaims sys proof ζ))))
        com) := by
  by_contra hnf
  set shape := starkShape sys M.extData.d proof.active proof.logDegrees
  set H := logMaxHeight sys.fri.logBlowup shape
  have hsh : claimShape (openingClaims sys proof ζ) = shape := by
    dsimp only [shape]
    rw [claimShape_openingClaimsWith sys proof hshape ζ, M.degree_eq]
  have huni := (widthsUniform_openingClaimsWith (qlog := qlog)) sys proof hshape ζ
  have hpoint : ∀ r ∈ claimRefs sys.fri.logBlowup shape,
      M.ext.toModel ((claimPoints (openingClaims sys proof ζ)).getD r.pointIdx 0) ∉
        M.coset r.logHeight := by
    intro r hr
    rw [← hsh] at hr
    obtain ⟨c, hc, m, hm, po, hpo, hh, hpt⟩ :=
      exists_point_of_mem_claimRefs sys.fri.logBlowup (openingClaims sys proof ζ) hr 0
    have hmem : (⟨m.logDegree, claimedWidth m, m.points.size⟩ : MatrixShape) ∈ shape.flatten := by
      rw [← hsh]
      exact List.mem_flatten.mpr ⟨_, List.mem_map_of_mem (Array.mem_toList_iff.mpr hc),
        List.mem_map_of_mem (Array.mem_toList_iff.mpr hm)⟩
    have hm' := hoff _ hmem
    rw [hpt, hh]
    rcases point_of_mem_openingClaims sys proof ζ hc hm hpo with h | h
    · rw [h]; exact hm'.1
    · rw [h, nextPoint, M.ext.map_mul, M.embed]; exact hm'.2
  have hsz : (claimPoints (openingClaims sys proof ζ)).size =
      (pointRefs sys.fri.logBlowup shape).length := by
    rw [← hsh]; exact size_claimPointsJ _ _
  obtain ⟨A, Pf, hAsub, hAcard, hPf, hagree⟩ :=
    exists_jointDecoder_of_not_claimsFailJoint M (com := com) sys.fri shape htwo hθρ _ _ _
      hsz hfinal hpoint hnf
  have heval : ∀ r ∈ claimRefs sys.fri.logBlowup (claimShape (openingClaims sys proof ζ)),
      (Pf (((openingClaims sys proof ζ).map (·.commitment)).getD r.batch default)
          (batchDims sys.fri.logBlowup ((claimShape (openingClaims sys proof ζ)).getD r.batch []))
          r.matrix r.col r.logHeight).eval
          (M.ext.toModel ((claimPoints (openingClaims sys proof ζ)).getD r.pointIdx 0)) =
        M.ext.toModel ((claimValues (openingClaims sys proof ζ)).getD r.valueIdx 0) := by
    rw [hsh]; exact fun r hr => (hagree r hr).2
  -- Construct the SINGLE shard-wide decoded tuple `W₀` from `A` across ALL active circuits!
  let W₀ : ShardTuple sys proof.active (fun c => w12 c + qwOf M c) K := fun i j =>
    let ci := (activeIndices proof.active)[i]
    let k := proof.logDegrees.getD i.val 0
    let gap := H - (k + sys.fri.logBlowup)
    decodeOnSet ((A.image fun a => a ^ 2 ^ gap).image (M.shift * ·)) (2 ^ k)
      (circWord M sys com proof.active proof.logDegrees proof.stage1Commit proof.stage2Commit
        proof.quotientCommit (ci, i.val) j.val)
  have hPfk : ∀ (i : Fin (activeIndices proof.active).length) root dims mi col,
      Pf root dims mi col (proof.logDegrees.getD i.val 0 + sys.fri.logBlowup) =
      decodeOnSet ((A.image fun a =>
          a ^ 2 ^ (H - (proof.logDegrees.getD i.val 0 + sys.fri.logBlowup))).image (M.shift * ·))
        (2 ^ proof.logDegrees.getD i.val 0)
        (M.colWord com root dims mi col (proof.logDegrees.getD i.val 0 + sys.fri.logBlowup)) := by
    intro i root dims mi col
    rw [hPf, Nat.add_sub_cancel]
  -- Every column of every active circuit is named by a claim at that circuit's height.
  have hcolClaim : ∀ (i : Fin (activeIndices proof.active).length)
      (j : Fin (w12 (sys.circuits.getD (activeIndices proof.active)[i] default) +
        qwOf M (sys.circuits.getD (activeIndices proof.active)[i] default))),
      ∃ r ∈ claimRefs sys.fri.logBlowup shape,
        r.logHeight = proof.logDegrees.getD i.val 0 + sys.fri.logBlowup ∧
        circWord M sys com proof.active proof.logDegrees proof.stage1Commit proof.stage2Commit
            proof.quotientCommit ((activeIndices proof.active)[i], i.val) j.val =
          M.colWord com (((openingClaims sys proof ζ).map (·.commitment)).getD r.batch default)
            (batchDims sys.fri.logBlowup (shape.getD r.batch [])) r.matrix r.col r.logHeight := by
    intro i ⟨j, hj⟩
    dsimp only
    set ci := (activeIndices proof.active)[i]
    set pos := i.val
    have hp : (ci, pos) ∈ (activeIndices proof.active).zipIdx :=
      getElem_mem_zipIdx (activeIndices proof.active) i
    obtain ⟨hci, hnoCommit, hrows1, hrows2, hrowsPre, hrowsQ⟩ := (shapeOk_activeJWith (qlog := qlog)) hshape hp
    obtain ⟨⟨ms0, hb0, hm0⟩, ⟨ms1, hb1, hm1⟩, ms2, hb2, hm2⟩ := openingClaims_tracesJ sys proof ζ hp
    have hqw : (sys.circuits.getD ci default).quotientDegree *
        ExtensionOps.degree (F := F) (EF := EF) = qwOf M (sys.circuits.getD ci default) := by
      rw [qwOf, M.degree_eq]
    by_cases h1 : j < (sys.circuits.getD ci default).preprocessedWidth
    · have hsome : sys.preprocessedIndices.getD ci none ≠ none := by
        intro hn; have hw : (sys.circuits.getD ci default).preprocessedWidth = 0 :=
          hfixed ci (by rw [hn]; rfl); omega
      obtain ⟨root, hroot⟩ : ∃ root, sys.preprocessedCommit = some root := by
        cases hpc : sys.preprocessedCommit with
        | none => exact absurd (hnoCommit hpc) hsome
        | some root => exact ⟨root, rfl⟩
      obtain ⟨ms3, hb3, hm3⟩ := openingClaims_fixedJ sys proof ζ hroot hp hci hsome
      obtain ⟨r, hr, hrb, hrm, hrc, hrh, hcom⟩ := exists_claimRef_col sys.fri.logBlowup huni hb3
        hm3 (p := 0) (x := ζ) rfl (hrowsPre hsome) h1
      rw [hsh] at hr
      refine ⟨r, hr, hrh, ?_⟩
      rw [circWord_pre_eqJ hroot h1, hcom, hrb, hrm, hrc, hrh]
    by_cases h2 : j < (sys.circuits.getD ci default).preprocessedWidth +
        (sys.circuits.getD ci default).mainWidth
    · obtain ⟨r, hr, hrb, hrm, hrc, hrh, hcom⟩ := exists_claimRef_col sys.fri.logBlowup huni hb0
        hm0 (p := 0) (x := ζ) (j := j - (sys.circuits.getD ci default).preprocessedWidth) rfl
        hrows1 (by omega)
      rw [hsh] at hr
      refine ⟨r, hr, hrh, ?_⟩
      have hj' : j = (sys.circuits.getD ci default).preprocessedWidth +
          (j - (sys.circuits.getD ci default).preprocessedWidth) := by omega
      conv_lhs => rw [hj']
      rw [circWord_main_eqJ (by omega), hcom, hrb, hrm, hrc, hrh]
    by_cases h3 : j < w12 (sys.circuits.getD ci default)
    · obtain ⟨r, hr, hrb, hrm, hrc, hrh, hcom⟩ := exists_claimRef_col sys.fri.logBlowup huni hb1
        hm1 (p := 0) (x := ζ) (j := j - (sys.circuits.getD ci default).preprocessedWidth -
          (sys.circuits.getD ci default).mainWidth) rfl hrows2 (by unfold w12 at h3; omega)
      rw [hsh] at hr
      refine ⟨r, hr, hrh, ?_⟩
      have hj' : j = (sys.circuits.getD ci default).preprocessedWidth +
          (sys.circuits.getD ci default).mainWidth +
            (j - (sys.circuits.getD ci default).preprocessedWidth -
              (sys.circuits.getD ci default).mainWidth) := by omega
      conv_lhs => rw [hj']
      rw [circWord_stage2_eqJ (by unfold w12 at h3; omega), hcom, hrb, hrm, hrc, hrh]
    · obtain ⟨r, hr, hrb, hrm, hrc, hrh, hcom⟩ := exists_claimRef_col sys.fri.logBlowup huni hb2
        hm2 (p := 0) (x := ζ) (j := j - w12 (sys.circuits.getD ci default)) rfl hrowsQ
        (by rw [hqw]; omega)
      rw [hsh] at hr
      refine ⟨r, hr, hrh, ?_⟩
      have hj' : j = w12 (sys.circuits.getD ci default) + (j - w12 (sys.circuits.getD ci default)) :=
        by omega
      conv_lhs => rw [hj']
      rw [circWord_quot_eqJ, hcom, hrb, hrm, hrc, hrh]
  -- `W₀` lies in the shard-wide pullback Johnson ball witnessed by `A`!
  have hball : InShardBall M sys com proof.active proof.logDegrees proof.stage1Commit
      proof.stage2Commit proof.quotientCommit θ (fun c => w12 c + qwOf M c) W₀ := by
    refine ⟨fun i j => degree_decodeOnSet_lt _ _ _, A, hAsub, hAcard, fun a ha i j => ?_⟩
    obtain ⟨r, hr, hrh, hword⟩ := hcolClaim i j
    have h1 := (hagree r hr).1 a ha
    have hPfr : Pf (((openingClaims sys proof ζ).map (·.commitment)).getD r.batch default)
        (batchDims sys.fri.logBlowup (shape.getD r.batch [])) r.matrix r.col r.logHeight = W₀ i j := by
      rw [hPf, hrh, Nat.add_sub_cancel]
      simpa only [W₀, hrh] using congrArg
        (decodeOnSet ((A.image fun a =>
          a ^ 2 ^ (H - (proof.logDegrees.getD i.val 0 + sys.fri.logBlowup))).image (M.shift * ·))
          (2 ^ proof.logDegrees.getD i.val 0)) hword.symm
    rw [hPfr, hrh] at h1
    rw [hrh] at hword
    dsimp only
    rw [congrFun hword _]
    exact h1
  -- By `ShardZFailJ`, some active circuit `i` fails `CircZFail` on `W₀ i`.
  obtain ⟨i, hzi⟩ := hfail W₀ hball
  set ci := (activeIndices proof.active)[i]
  set pos := i.val
  have hp : (ci, pos) ∈ (activeIndices proof.active).zipIdx :=
    getElem_mem_zipIdx (activeIndices proof.active) i
  obtain ⟨hci, hnoCommit, hrows1, hrows2, hrowsPre, hrowsQ⟩ := (shapeOk_activeJWith (qlog := qlog)) hshape hp
  obtain ⟨⟨ms0, hb0, hm0⟩, ⟨ms1, hb1, hm1⟩, ms2, hb2, hm2⟩ := openingClaims_tracesJ sys proof ζ hp
  have hktwo : proof.logDegrees.getD pos 0 + sys.fri.logBlowup ≤
      TwoAdicOps.twoAdicity (F := F) :=
    (height_le_logMaxHeight_of_mem (d := M.extData.d) hp).trans htwo
  have hprim := M.generator (proof.logDegrees.getD pos 0) ((Nat.le_add_right _ _).trans hktwo)
  have hnext : M.ext.toModel (nextPoint (F := F) (proof.logDegrees.getD pos 0) ζ) =
      M.ext.toModel ζ * M.gen (proof.logDegrees.getD pos 0) := by
    rw [nextPoint, M.ext.map_mul, M.embed]; rfl
  have hmain : ∀ (p : ℕ) (x : EF),
      [ζ, nextPoint (F := F) (proof.logDegrees.getD pos 0) ζ][p]? = some x →
      ((proof.stage1Opened.getD pos #[]).map fun row => row.map M.ext.toModel).getD p #[] =
        Array.ofFn (n := (sys.circuits.getD ci default).mainWidth) fun j =>
          ((colsOfTuple (sys.circuits.getD ci default) (qwOf M (sys.circuits.getD ci default))
            (W₀ i)).main j.val).eval (M.ext.toModel x) := by
    intro p x hx
    rw [opened_rowWith M sys.fri.logBlowup Pf huni heval hb0 hm0 hx hrows1, hsh]
    refine Array.ext (by simp) fun j h₁ _ => ?_
    have hj : j < (sys.circuits.getD ci default).mainWidth := by simpa using h₁
    rw [Array.getElem_ofFn, Array.getElem_ofFn,
      colsOfTuple_main _ _ _ hj (by dsimp only [ci, w12] at hj ⊢; omega), hPfk i]
    dsimp only [W₀]
    rw [circWord_main_eqJ hj]
  have hs2 : ∀ (p : ℕ) (x : EF),
      [ζ, nextPoint (F := F) (proof.logDegrees.getD pos 0) ζ][p]? = some x →
      ((proof.stage2Opened.getD pos #[]).map fun row => row.map M.ext.toModel).getD p #[] =
        Array.ofFn (n := (sys.circuits.getD ci default).stage2Width) fun j =>
          ((colsOfTuple (sys.circuits.getD ci default) (qwOf M (sys.circuits.getD ci default))
            (W₀ i)).stage2 j.val).eval (M.ext.toModel x) := by
    intro p x hx
    rw [opened_rowWith M sys.fri.logBlowup Pf huni heval hb1 hm1 hx hrows2, hsh]
    refine Array.ext (by simp) fun j h₁ _ => ?_
    have hj : j < (sys.circuits.getD ci default).stage2Width := by simpa using h₁
    rw [Array.getElem_ofFn, Array.getElem_ofFn,
      colsOfTuple_stage2 _ _ _ hj (by dsimp only [ci, w12] at hj ⊢; omega), hPfk i]
    dsimp only [W₀]
    rw [circWord_stage2_eqJ hj]
  have hpre : ∀ (p : ℕ) (x : EF),
      [ζ, nextPoint (F := F) (proof.logDegrees.getD pos 0) ζ][p]? = some x →
      ((preprocessedRows sys proof ci).map fun row => row.map M.ext.toModel).getD p #[] =
        Array.ofFn (n := (sys.circuits.getD ci default).preprocessedWidth) fun j =>
          ((colsOfTuple (sys.circuits.getD ci default) (qwOf M (sys.circuits.getD ci default))
            (W₀ i)).pre j.val).eval (M.ext.toModel x) := by
    intro p x hx
    by_cases hnone : sys.preprocessedIndices.getD ci none = none
    · have hw : (sys.circuits.getD ci default).preprocessedWidth = 0 :=
        hfixed ci (by rw [hnone]; rfl)
      have hrows : preprocessedRows sys proof ci = #[] := by rw [preprocessedRows, hnone]
      rw [hrows, getD_map_mapJ, Array.getD_eq_getD_getElem?, Array.getElem?_empty,
        Option.getD_none, Array.map_empty]
      exact Array.ext (by rw [Array.size_ofFn, hw]; rfl) fun j h₁ _ => absurd h₁ (Nat.not_lt_zero j)
    · rcases hroot : sys.preprocessedCommit with _ | root
      · exact absurd (hnoCommit hroot) hnone
      · obtain ⟨ms3, hb3, hm3⟩ := openingClaims_fixedJ sys proof ζ hroot hp hci hnone
        rw [opened_rowWith M sys.fri.logBlowup Pf huni heval hb3 hm3 hx (hrowsPre hnone), hsh]
        refine Array.ext (by simp) fun j h₁ _ => ?_
        have hj : j < (sys.circuits.getD ci default).preprocessedWidth := by simpa using h₁
        rw [Array.getElem_ofFn, Array.getElem_ofFn,
          colsOfTuple_pre _ _ _ hj (by dsimp only [ci, w12] at hj ⊢; omega), hPfk i]
        dsimp only [W₀]
        rw [circWord_pre_eqJ hroot hj]
  have hquot : ∀ j < (sys.circuits.getD ci default).quotientDegree * M.extData.d,
      (((proof.quotientOpened.getD pos #[]).getD 0 #[]).map M.ext.toModel).getD j 0 =
        ((colsOfTuple (sys.circuits.getD ci default) (qwOf M (sys.circuits.getD ci default))
          (W₀ i)).quotient j).eval (M.ext.toModel ζ) := by
    intro j hj
    have h := opened_rowWith M sys.fri.logBlowup Pf huni heval hb2 hm2 (p := 0) (x := ζ)
      (w := (sys.circuits.getD ci default).quotientDegree * M.extData.d) rfl
      (by rw [M.degree_eq]; exact hrowsQ)
    rw [getD_map_mapJ] at h
    rw [h, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_left hj, Option.getD_some,
      hsh, colsOfTuple_quotient _ _ _ (show j < qwOf M (sys.circuits.getD ci default) from hj)
        (by have : j < qwOf M (sys.circuits.getD ci default) := hj; dsimp only [ci, w12] at this ⊢; omega), hPfk i]
    dsimp only [W₀]
    rw [circWord_quot_eqJ]
  have hcirc := (circuitOk_iff M _ _ _ _ _ _ _ _ _ _ _ _).mp
    (List.all_eq_true.mp hcheck (ci, pos) hp)
  have key := (circuitCheck_iff_eval M.base.toModel M.extData (sys.circuits.getD ci default)
    hprim.pow_eq_one (hprim.ne_zero (pow_ne_zero _ two_ne_zero)) _ _ _ _ _
    ((zetaOk_model M proof ζ hzeta).2 pos i.isLt)
    (colsOfTuple (sys.circuits.getD ci default) (qwOf M (sys.circuits.getD ci default)) (W₀ i))
    (hpre 0 ζ rfl) (by have h := hpre 1 _ rfl; rwa [hnext] at h) (hmain 0 ζ rfl)
    (by have h := hmain 1 _ rfl; rwa [hnext] at h) (hs2 0 ζ rfl)
    (by have h := hs2 1 _ rfl; rwa [hnext] at h) hquot).mp hcirc
  have hpub : shardPublics M (M.ext.toModel β) (M.ext.toModel γ) (M.ext.toModel acc0)
      (proof.intermediateAccumulators.map M.ext.toModel) pos =
      M.extData.publics (M.ext.toModel β) (M.ext.toModel γ)
        (M.ext.toModel (if pos = 0 then acc0 else proof.intermediateAccumulators.getD (pos - 1) 0))
        (M.ext.toModel (proof.intermediateAccumulators.getD pos 0)) := by
    rw [shardPublics, accIn, accOut, toModel_getD_array_map, toModel_getD_array_map,
      apply_ite M.ext.toModel]
  unfold CircZFail at hzi
  dsimp only at hzi
  rw [hpub] at hzi
  exact hzi key

/-- **The shard-wide Johnson link (`ShardZFailJ → ClaimsFailJoint`).**
If `ShardZFailJ` holds (every shard-wide `w12 + qw` tuple in the pullback Johnson ball fails the
check at `ζ` for some active circuit), while `constraintsOk`, `zetaOk`, and `OffCosets` hold, then
the opening claims fail jointly (`ClaimsFailJoint`). -/
theorem claimsFailJoint_of_shardZFailJ [Inhabited D] {InputProof CommitProof : Type}
    {θ : ℝ} {com : Compiled.Committed K D} (hfixed : sys.FixedOk)
    (proof : Proof F EF D InputProof CommitProof) (hshape : shapeOk sys proof = true)
    (β γ acc0 α ζ : EF)
    (hcheck : constraintsOk sys proof β γ acc0 α ζ = true) (hzeta : zetaOk proof ζ = true)
    (htwo : logMaxHeight sys.fri.logBlowup
      (starkShape sys M.extData.d proof.active proof.logDegrees) ≤
        TwoAdicOps.twoAdicity (F := F))
    (hfinal : ∀ m ∈ (starkShape sys M.extData.d proof.active proof.logDegrees).flatten,
      sys.fri.logFinalHeight ≤ m.logDegree + sys.fri.logBlowup)
    (hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ)
    (hoff : OffCosets M sys proof.active proof.logDegrees (M.ext.toModel ζ))
    (hfail : ShardZFailJ M sys θ com proof.active proof.logDegrees proof.stage1Commit
      proof.stage2Commit proof.quotientCommit (M.ext.toModel β) (M.ext.toModel γ)
      (M.ext.toModel acc0) (proof.intermediateAccumulators.map M.ext.toModel) (M.ext.toModel α)
      (M.ext.toModel ζ)) :
    ClaimsFailJoint
      (modelParams M.toFieldModel sys.fri
        (starkShape sys M.extData.d proof.active proof.logDegrees)
        (M.wellFormed sys.fri _ htwo)).ldt
      (modelParams M.toFieldModel sys.fri
        (starkShape sys M.extData.d proof.active proof.logDegrees)
        (M.wellFormed sys.fri _ htwo)).shift θ
      ((modelParams M.toFieldModel sys.fri
        (starkShape sys M.extData.d proof.active proof.logDegrees)
        (M.wellFormed sys.fri _ htwo)).claims
        (view M.toFieldModel sys.fri (starkShape sys M.extData.d proof.active proof.logDegrees)
          (firstMessage ((openingClaims sys proof ζ).map (·.commitment))
            (claimPoints (openingClaims sys proof ζ)) (claimValues (openingClaims sys proof ζ))))
        com) :=
  claimsFailJoint_of_shardZFailJWith (qlog := Stark.quotientLog) (hfixed := hfixed) (proof := proof) (hshape := hshape) (β := β) (γ := γ) (acc0 := acc0) (α := α) (ζ := ζ) (hcheck := hcheck) (hzeta := hzeta) (htwo := htwo) (hfinal := hfinal) (hθρ := hθρ) (hoff := hoff) (hfail := hfail)

end ShardLink

/-! ## 3. Multi-arity bridge (`ClaimsFailJoint → ClaimsFailJointMulti`) -/

section MultiJointBridge

/-- Bridge from binary `ClaimsFailJoint` to multi-arity `ClaimsFailJointMulti` for any valid
schedule `scheduleValid params shape arities = true` (preserving the exact top-domain set `A`). -/
theorem claimsFailJointMulti_of_claimsFailJoint [Inhabited D]
    (m : FieldModel F EF K) (params : FriParams) (shape : ClaimShape) (arities : List ℕ)
    (wf : WellFormed m params shape) (hvalid : scheduleValid params shape arities = true)
    (raw : RawMsg F EF D) (com : Compiled.Committed K D) {θ : ℝ}
    (hpos : ∀ a ∈ arities, 0 < a) (hsum : arities.sum ≤ logMaxHeight params.logBlowup shape)
    (h : ClaimsFailJoint (modelParams m params shape wf).ldt
      (modelParams m params shape wf).shift θ
      ((modelParams m params shape wf).claims (view m params shape raw) com)) :
    ClaimsFailJointMulti (modelParamsMulti m params shape arities wf hpos hsum).ldt
      (modelParamsMulti m params shape arities wf hpos hsum).shift θ
      ((modelParamsMulti m params shape arities wf hpos hsum).claims
        (viewMulti m params shape arities raw) com) := by
  intro hholdM
  set Pm := modelParamsMulti m params shape arities wf hpos hsum
  set Pb := modelParams m params shape wf
  obtain ⟨-, hsum_eq, hhits⟩ := scheduleValid_iff.mp hvalid
  have hrounds_eq : arities.sum = Pb.rounds := by
    show arities.sum = numRounds params shape
    unfold numRounds; omega
  obtain ⟨A, hAsub, hAcard, hM⟩ := hholdM
  have hdom0 : Pm.ldt.domain 0 = Pb.ldt.domain 0 := rfl
  refine h ⟨A, hdom0 ▸ hAsub, hdom0 ▸ hAcard, fun j hj k => ?_⟩
  -- `k` names a claim at level `j` of `Pb`, so its matrix lands on some multi-arity round `r`.
  have hmem_lvl := List.get_mem (levelClaims params.logBlowup shape
    (logMaxHeight params.logBlowup shape) j) k
  obtain ⟨hc_ref, hch⟩ := List.mem_filter.mp hmem_lvl
  have hch_eq : ((levelClaims params.logBlowup shape
      (logMaxHeight params.logBlowup shape) j).get k).logHeight + j =
      logMaxHeight params.logBlowup shape := beq_iff_eq.mp hch
  obtain ⟨ms, hms, hcms⟩ := exists_matrix_of_mem_claimRefs shape hc_ref
  obtain ⟨r, hr_lt, hcum⟩ := hhits ms hms
  have hr : r ≤ Pm.ldt.rounds := hr_lt
  have hcum_eq : cumLogArity arities r = j := by omega
  have hcum_ldt : Pm.ldt.cumLog r = j := (Pm.ldt_cumLog hr).trans hcum_eq
  have hdeg_eq : Pm.ldt.degree r = Pb.ldt.degree j := by
    simp only [Compiled.MultiParams.ldt_degree, Compiled.Params.ldt_degree]
    show 2 ^ (arities.sum - cumLogArity arities r) * params.finalPolyLen =
      2 ^ (Pb.rounds - j) * params.finalPolyLen
    rw [hrounds_eq, hcum_eq]
  let k' : Fin (Pm.numClaims r) := ⟨k.val, by
    show k.val < (levelClaims params.logBlowup shape (logMaxHeight params.logBlowup shape)
      (cumLogArity arities r)).length
    rw [hcum_eq]; exact k.isLt⟩
  obtain ⟨P, hP, hPz, hPA⟩ := hM r hr k'
  have hck : Pm.claims (viewMulti m params shape arities raw) com r k' =
      Pb.claims (view m params shape raw) com j k := by
    have aux : ∀ (j' : ℕ) (hj' : cumLogArity arities r = j') (k0 : Fin (Pb.numClaims j'))
        (hk0 : k'.val = k0.val),
        Pm.claims (viewMulti m params shape arities raw) com r k' =
          Pb.claims (view m params shape raw) com j' k0 := by
      intro j' hj' k0 hk0
      subst hj'
      have hk_eq : k0 = k' := Fin.ext hk0.symm
      subst hk_eq
      have hr_succ : r < arities.length + 1 := Nat.lt_succ_of_le hr_lt
      have hcum_lt : cumLogArity arities r < numRounds params shape + 1 := by
        have : cumLogArity arities r ≤ arities.sum := cumLogArity_le_sum arities r
        show cumLogArity arities r < Pb.rounds + 1; omega
      have hpt : (viewMulti m params shape arities raw).point r k'.val =
          (view m params shape raw).point (cumLogArity arities r) k'.val := by
        simp only [Compiled.Msg.point, viewMulti, view, List.getD_eq_getElem?_getD,
          List.getElem?_map, List.getElem?_range hr_succ, List.getElem?_range hcum_lt,
          Option.map_some, Option.getD_some]
      have hval : (viewMulti m params shape arities raw).value r k'.val =
          (view m params shape raw).value (cumLogArity arities r) k'.val := by
        simp only [Compiled.Msg.value, viewMulti, view, List.getD_eq_getElem?_getD,
          List.getElem?_map, List.getElem?_range hr_succ, List.getElem?_range hcum_lt,
          Option.map_some, Option.getD_some]
      show Claim.mk _ ((viewMulti m params shape arities raw).point r k'.val)
          ((viewMulti m params shape arities raw).value r k'.val) =
        Claim.mk _ ((view m params shape raw).point (cumLogArity arities r) k'.val)
          ((view m params shape raw).value (cumLogArity arities r) k'.val)
      rw [hpt, hval]
      rfl
    exact aux j hcum_eq k rfl
  have hshift : Pm.shift = Pb.shift := rfl
  refine ⟨P, hdeg_eq ▸ hP, hck ▸ hPz, fun a ha hne => ?_⟩
  have h1 := hPA a ha (by rwa [hshift, hcum_ldt, hck])
  rwa [hshift, hcum_ldt, hck] at h1

end MultiJointBridge

end Cryptix.CertiFRI.Exec.Stark

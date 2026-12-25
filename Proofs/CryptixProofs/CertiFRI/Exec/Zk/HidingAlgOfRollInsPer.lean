import CryptixProofs.CertiFRI.Exec.Zk.HidingAlgOfRollIns
import CryptixProofs.CertiFRI.Exec.Zk.HidingAlgOfConcrete3Per
import CryptixProofs.CertiFRI.Exec.Zk.HidingAlgOfInputRowsPer

/-!
# The honest claims of the engine, per-circuit widths

The section `Honest` of `HidingAlgOfRollIns.lean` for the model `HCircuitPer`: circuit `c` has
`w c` columns and `S c` quotient slices.

* `colPolys`, `colPoly`: the honest column polynomials of matrix `j` of input batch `b`;
* `pointHonest_claims`, `widthsUniform_hcls`, `claim_hcls`, `shape_hcls`: the honest claims hold
  the values of the column polynomials at `ζ` and `g ζ`, with uniform widths, on the matrices of
  the layout;
* `openedRow_honest`: the opened rows of the honest content.
-/

namespace Cryptix.CertiFRI.Zk.WholeProofPer

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.P3.ByteZk Cryptix.CertiFRI.Zk.HidingProver
open Cryptix.CertiFRI.Merkle (Matrix dimsOf)
open Polynomial
open Cryptix.CertiFRI.Zk.WholeProof
open Cryptix.CertiFRI.Zk.HidingHeightsPer hiding accs assemble colCore cols colView coreAcc coreCols coreHyb
  coreHyb_uniform coreMask corePre corePre_coreHyb coreSlices coreSlices_coreHyb FriRest HChal
  HCore HGood HHonest HRand HShapeOk HView hyb1 hyb1_eq_hyb2 hyb2 hyb2_eq_assemble lift1
  lift1_agree lift1_spec lift2 lift2_agree lift2_spec maskAcc_uniform maskCore mask_eval_uniform
  masks maskView mem_MPts_c mem_MPts_lm mem_ptSetL_gx mem_ptSetL_x MPts natDegree_realW_lt
  natDegree_simW_lt natDegree_witW_lt Opn pow_ne_one_of_mem_ptSetL Pre ptSetL ptView quot
  quot_mul_den Rand real_eq_hyb1 realPre realView realW roll_agree rollDeg rollPts simFri simW
  slices sliceView tailCore top_residue tvCol_uniform UVec witW xAcc xCols xMasks XRand xSlices zg
open Cryptix.CertiFRI.Zk.HidingHeightsPerMask hiding assembleM coreAccM coreColsM coreHybM coreHyb_uniformM
  coreMaskAt coreMaskM corePre_coreHybM corePreM coreSlices_coreHybM coreSlicesM HCoreM HGoodM
  hyb1_eq_hyb2M hyb2_eq_assembleM lift1_agreeM lift2_agreeM maskAcc_uniformM maskCoreM
  mask_eval_uniformM mem_MPtsP_c mem_MPtsP_lm MPtsP MPtsP_subset numAtM_coreMaskAt
  pow_ne_one_of_mem_ptSetLM ReadsOnly real_eq_hyb1M roll_agreeM top_residueM tvCol_uniformM
open Cryptix.CertiFRI.Zk.HidingHeightsPer Cryptix.CertiFRI.Zk.HidingHeightsPerMask

variable {n : ℕ} {w S : Fin n → ℕ} {P R WR : ℕ}

section Honest

variable (C₀ : HCircuitPer GoldilocksField Fp3Model 3 n w S P R)
  (numAt : Fp3Model → Fp3Model → Fp3Model → Fp3Model → NumFam n w P)
  (cl : (c : Fin n) → ColLayout (w c)) (cls : ByteZk.Claims) (wt : WitBG n w P) (r : Rand C₀ WR)

/-- **The honest column polynomials** of matrix `j` of input batch `b`, at the challenges `ch`:
the main columns, the lookup columns and the mask, the quotient slices and the randomizer. -/
noncomputable def colPolys (ch : StarkChal) : ℕ → ℕ → List GoldilocksField[X]
  | 0, j => if h : j < n then mainPolys C₀ cl (wt 0 0).1 r.1 ⟨j, h⟩ else []
  | 1, j => if h : j < n then lookPolys C₀ cl (witAtE wt ch.beta ch.gamma).1 r.1 ⟨j, h⟩
      else if j = n then maskPolys C₀ r.1 else []
  | 2, j => if h : j < n then
        slicePolys (circCh C₀ numAt cls ⟨ch.beta, ch.gamma, ch.alpha, 0⟩)
          (witAtE wt ch.beta ch.gamma).1 (witAtE wt ch.beta ch.gamma).2 r.1 ⟨j, h⟩
      else if j = n then randPolys C₀ r.2 else []
  | _, _ => []

/-- Column `col` of matrix `j` of input batch `b`. -/
noncomputable def colPoly (ch : StarkChal) (b j col : ℕ) : GoldilocksField[X] :=
  (colPolys C₀ numAt cl cls wt r ch b j).getD col 0

/-- **Every opening point of the honest claims is honest**: matrix `j` of batch `b` holds the
values of the honest column polynomials at `ζ` or at `g ζ`. -/
theorem pointHonest_claims (pk : ProvingKey) (pre : StarkChal → Array (Array (Array Ext)))
    (c : RunChal) (hpre : pk.pub.sys.preprocessedCommit = none)
    (hact : (activeIndices pk.pub.active).length = n)
    (hgen : ∀ cc : Fin n, Goldilocks.toZMod (TwoAdicOps.twoAdicGenerator (F := Goldilocks)
      (pk.pub.logDegrees.getD cc.val 0)) = C₀.g (C₀.lay cc))
    (hgne : ∀ h, C₀.g h ≠ 0) {b j : ℕ}
    {cb : CommitmentOpening Ext Digest} {M : MatrixOpening Ext} {po : PointOpening Ext}
    (hcb : (claimsOfRun pk.pub (srAt c)
      (honestOpened C₀ numAt cl pre cls wt r c.stark))[b]? = some cb)
    (hM : cb.matrices[j]? = some M) (hpo : po ∈ M.points) :
    PointHonest c.stark.zeta (colPolys C₀ numAt cl cls wt r c.stark b j) po := by
  simp only [claimsOfRun, openingClaimsZk, shardWith, hpre] at hcb
  have hnx : ∀ (hj : j < n), GoldilocksExt3.toModel
      (nextPoint (F := Goldilocks) (pk.pub.logDegrees.getD (0 + j) 0) (srAt c).ch.zeta) =
      algebraMap GoldilocksField Fp3Model (C₀.g (C₀.lay ⟨j, hj⟩)) *
        GoldilocksExt3.toModel c.stark.zeta := by
    intro hj
    rw [toModel_nextPoint, Nat.zero_add, hgen ⟨j, hj⟩]
    rfl
  rcases b with _ | _ | _ | b
  · simp only [List.getElem?_toArray, List.getElem?_cons_zero, Option.some.injEq,
      Array.append_empty] at hcb
    subst hcb
    simp only [List.getElem?_toArray, List.getElem?_map, List.getElem?_zipIdx,
      Option.map_map, Option.map_eq_some_iff] at hM
    obtain ⟨a, ha, rfl⟩ := hM
    have hj : j < n := hact ▸ (List.getElem?_eq_some_iff.mp ha).1
    have hpo' := mem_points_matrixOpening hpo
    dsimp only at hpo'
    rw [Nat.zero_add] at hpo'
    rw [Nat.zero_add] at hnx
    have hget : (honestOpened C₀ numAt cl pre cls wt r c.stark).stage1.getD j #[] =
        #[evalsAt (GoldilocksExt3.toModel c.stark.zeta) (colPolys C₀ numAt cl cls wt r c.stark 0 j),
          evalsAt (algebraMap GoldilocksField Fp3Model (C₀.g (C₀.lay ⟨j, hj⟩)) *
            GoldilocksExt3.toModel c.stark.zeta) (colPolys C₀ numAt cl cls wt r c.stark 0 j)] := by
      simp [honestOpened, colPolys, hj, Array.getD_eq_getD_getElem?]
    rw [hget] at hpo'
    exact pointHonest_two (hgne _) (hnx hj) hpo'
  · simp only [List.getElem?_toArray, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.some.injEq, Array.append_empty] at hcb
    subst hcb
    by_cases hj : j < n
    · rw [Array.getElem?_append_left (by simpa [hact] using hj)] at hM
      simp only [List.getElem?_toArray, List.getElem?_map, List.getElem?_zipIdx,
        Option.map_map, Option.map_eq_some_iff] at hM
      obtain ⟨a, ha, rfl⟩ := hM
      have hpo' := mem_points_matrixOpening hpo
      dsimp only at hpo'
      rw [Nat.zero_add] at hpo'
      rw [Nat.zero_add] at hnx
      have hget : (honestOpened C₀ numAt cl pre cls wt r c.stark).stage2.getD j #[] =
          #[evalsAt (GoldilocksExt3.toModel c.stark.zeta)
              (colPolys C₀ numAt cl cls wt r c.stark 1 j),
            evalsAt (algebraMap GoldilocksField Fp3Model (C₀.g (C₀.lay ⟨j, hj⟩)) *
              GoldilocksExt3.toModel c.stark.zeta)
              (colPolys C₀ numAt cl cls wt r c.stark 1 j)] := by
        simp [honestOpened, colPolys, hj, Array.getD_eq_getD_getElem?,
          Array.getElem?_append_left]
      rw [hget] at hpo'
      exact pointHonest_two (hgne _) (hnx hj) hpo'
    · rw [Array.getElem?_append_right (by simpa [hact] using hj)] at hM
      simp only [List.length_map, List.length_zipIdx, List.size_toArray, hact] at hM
      by_cases hu : usesAccMask n = true
      · rw [ite_eq_left hu] at hM
        have hn1 : 1 < n := of_decide_eq_true hu
        have hjn : j = n := by
          rcases h : j - n with _ | k
          · omega
          · rw [h] at hM
            simp at hM
        subst hjn
        simp only [List.getElem?_toArray, Nat.sub_self, List.getElem?_cons_zero,
          Option.some.injEq] at hM
        subst hM
        have hpo' := mem_points_matrixOpening hpo
        have hget : (honestOpened C₀ numAt cl pre cls wt r c.stark).stage2.getD j #[] =
            #[evalsAt (GoldilocksExt3.toModel c.stark.zeta)
              (colPolys C₀ numAt cl cls wt r c.stark 1 j)] := by
          simp [honestOpened, colPolys, hn1, Array.getD_eq_getD_getElem?, Array.getElem_push]
        rw [hget] at hpo'
        exact pointHonest_one hpo'
      · rw [ite_eq_right hu] at hM
        simp at hM
  · simp only [List.getElem?_toArray, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.some.injEq, Array.append_empty] at hcb
    subst hcb
    by_cases hj : j < n
    · rw [Array.getElem?_append_left (by simpa [hact] using hj)] at hM
      simp only [List.getElem?_toArray, List.getElem?_map, List.getElem?_zipIdx,
        Option.map_map, Option.map_eq_some_iff] at hM
      obtain ⟨a, ha, rfl⟩ := hM
      have hpo' := mem_points_matrixOpening hpo
      dsimp only at hpo'
      rw [Nat.zero_add] at hpo'
      have hget : (honestOpened C₀ numAt cl pre cls wt r c.stark).quotient.getD j #[] =
          #[evalsAt (GoldilocksExt3.toModel c.stark.zeta)
              (colPolys C₀ numAt cl cls wt r c.stark 2 j)] := by
        have hcol : colPolys C₀ numAt cl cls wt r c.stark 2 j =
            slicePolys (circCh C₀ numAt cls c.stark) (witAtE wt c.stark.beta c.stark.gamma).1
              (witAtE wt c.stark.beta c.stark.gamma).2 r.1 ⟨j, hj⟩ := by
          simp only [colPolys, dite_eq_left hj]
          rfl
        rw [hcol]
        simp [honestOpened, hj, Nat.ne_of_lt hj, Array.getD_eq_getD_getElem?, Array.getElem?_push]
      rw [hget] at hpo'
      exact pointHonest_one hpo'
    · rw [Array.getElem?_append_right (by simpa [hact] using hj)] at hM
      simp only [List.length_map, List.length_zipIdx, List.size_toArray, hact] at hM
      have hjn : j = n := by
        rcases h : j - n with _ | k
        · omega
        · rw [h] at hM
          simp at hM
      subst hjn
      simp only [List.getElem?_toArray, Nat.sub_self, List.getElem?_cons_zero,
        Option.some.injEq] at hM
      subst hM
      have hpo' := mem_points_matrixOpening hpo
      have hget : (honestOpened C₀ numAt cl pre cls wt r c.stark).quotient.getD j #[] =
          #[evalsAt (GoldilocksExt3.toModel c.stark.zeta)
            (colPolys C₀ numAt cl cls wt r c.stark 2 j)] := by
        simp [honestOpened, colPolys, Array.getD_eq_getD_getElem?, Array.getElem_push]
      rw [hget] at hpo'
      exact pointHonest_one hpo'
  · simp at hcb

/-- The key-level facts the honest claims need: no fixed traces, `n` active circuits, the
generator of the trace domain of each active circuit is that of its layer, and no layer
generator vanishes. -/
structure KeyOkR (pk : ProvingKey) : Prop where
  pre : pk.pub.sys.preprocessedCommit = none
  act : (activeIndices pk.pub.active).length = n
  gen : ∀ cc : Fin n, Goldilocks.toZMod (TwoAdicOps.twoAdicGenerator (F := Goldilocks)
    (pk.pub.logDegrees.getD cc.val 0)) = C₀.g (C₀.lay cc)
  gne : ∀ h, C₀.g h ≠ 0

/-- The honest claims at the run challenges `c`. -/
noncomputable abbrev hcls (pk : ProvingKey) (pre : StarkChal → Array (Array (Array Ext)))
    (c : RunChal) :
    Array (CommitmentOpening Ext Digest) :=
  claimsOfRun pk.pub (srAt c) (honestOpened C₀ numAt cl pre cls wt r c.stark)

theorem toModel_getD_evalsAt (z : Fp3Model) (fs : List GoldilocksField[X]) {col : ℕ}
    (h : col < fs.length) :
    GoldilocksExt3.toModel ((evalsAt z fs).getD col 0) = aeval z (fs.getD col 0) := by
  simp [evalsAt, Array.getD_eq_getD_getElem?, h, List.getD_eq_getElem?_getD, toModel_eOf]

variable {C₀}

/-- **The honest claims have uniform widths.** -/
theorem widthsUniform_hcls {pk : ProvingKey} (hk : KeyOkR C₀ pk)
    (pre : StarkChal → Array (Array (Array Ext))) (c : RunChal) :
    widthsUniform (hcls C₀ numAt cl cls wt r pk pre c) = true := by
  rw [widthsUniform, Array.all_eq_true_iff_forall_mem]
  intro cb hcb
  rw [Array.all_eq_true_iff_forall_mem]
  intro M hM
  rw [Array.all_eq_true_iff_forall_mem]
  intro po hpo
  obtain ⟨b, hb⟩ := Array.mem_iff_getElem?.mp hcb
  obtain ⟨j, hj⟩ := Array.mem_iff_getElem?.mp hM
  have hsz : ∀ q ∈ M.points, q.values.size = (colPolys C₀ numAt cl cls wt r c.stark b j).length :=
    fun q hq => by
      rw [(pointHonest_claims C₀ numAt cl cls wt r pk pre c hk.pre hk.act hk.gen hk.gne hb hj
        hq).1, size_evalsAt]
  unfold claimedWidth
  obtain ⟨q, hq⟩ : ∃ q, M.points[0]? = some q := by
    obtain ⟨i, hi⟩ := Array.mem_iff_getElem?.mp hpo
    have := (Array.getElem?_eq_some_iff.mp hi).1
    exact ⟨M.points[0], Array.getElem?_eq_getElem (by omega)⟩
  rw [hq, beq_iff_eq, hsz po hpo]
  exact (hsz q (Array.mem_of_getElem? hq)).symm

/-- **The claimed values of the honest claims** are the values of the column polynomials at
the opening points, which are `ζ` or `g ζ`. -/
theorem claim_hcls {pk : ProvingKey} (hk : KeyOkR C₀ pk)
    (pre : StarkChal → Array (Array (Array Ext))) (c : RunChal) {o : OpeningRef}
    (ho : o ∈ openingRefs pk.pub.sys.fri.logBlowup
      (claimShape (hcls C₀ numAt cl cls wt r pk pre c))) {col : ℕ} (hcol : col < o.width) :
    GoldilocksExt3.toModel
        ((claimedRow (claimValues (hcls C₀ numAt cl cls wt r pk pre c)) o).getD col 0) =
      aeval (GoldilocksExt3.toModel
          ((claimPoints (hcls C₀ numAt cl cls wt r pk pre c)).getD o.pointIdx 0))
        (colPoly C₀ numAt cl cls wt r c.stark o.batch o.matrix col) ∧
    (GoldilocksExt3.toModel
        ((claimPoints (hcls C₀ numAt cl cls wt r pk pre c)).getD o.pointIdx 0) =
      GoldilocksExt3.toModel c.stark.zeta ∨
      ∃ g : GoldilocksField, g ≠ 0 ∧
        GoldilocksExt3.toModel
            ((claimPoints (hcls C₀ numAt cl cls wt r pk pre c)).getD o.pointIdx 0) =
          algebraMap GoldilocksField Fp3Model g * GoldilocksExt3.toModel c.stark.zeta) := by
  have hr := Exec.HonestTensor.claimOf_mem ho hcol
  obtain ⟨cb, M, po, hcb, hM, hpo, -, hc, hpt, hval⟩ :=
    Exec.Stark.exists_opening_of_mem_claimRefs _ _ (widthsUniform_hcls numAt cl cls wt r hk pre c)
      hr 0
  obtain ⟨hv, hz⟩ :=
    pointHonest_claims C₀ numAt cl cls wt r pk pre c hk.pre hk.act hk.gen hk.gne hcb hM hpo
  simp only [Exec.HonestTensor.claimOf] at hpt hval hc
  have hcl : (claimedRow (claimValues (hcls C₀ numAt cl cls wt r pk pre c)) o).getD col 0 =
      (claimValues (hcls C₀ numAt cl cls wt r pk pre c)).getD (o.valueStart + col) 0 := by
    rw [claimedRow, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_left hcol,
      Option.getD_some]
  rw [hpt, hcl, hval]
  refine ⟨?_, hz⟩
  rw [hv] at hc ⊢
  rw [size_evalsAt] at hc
  exact toModel_getD_evalsAt _ _ hc

/-- An opening group of a shape is about a matrix of the shape opened at some point. -/
theorem exists_numPoints_of_mem_openingRefs {lb : ℕ} {shape : ClaimShape} {o : OpeningRef}
    (ho : o ∈ openingRefs lb shape) :
    ∃ mats ms, shape[o.batch]? = some mats ∧ mats[o.matrix]? = some ms ∧
      o.logHeight = ms.logDegree + lb ∧ o.width = ms.width ∧ ms.numPoints ≠ 0 := by
  have h := Exec.mem_pointRefs_of_mem_openingRefs ho
  simp only [pointRefs, List.mem_flatMap, List.mem_zipIdx_iff_getElem?, List.mem_replicate] at h
  obtain ⟨⟨mats, b⟩, hb, ⟨m, mi⟩, hm, hn, he⟩ := h
  simp only [PointRef.mk.injEq] at he
  obtain ⟨rfl, rfl, h1, h2⟩ := he
  exact ⟨mats, m, hb, hm, h1, h2, hn⟩

theorem size_hcls {pk : ProvingKey} (hk : KeyOkR C₀ pk)
    (pre : StarkChal → Array (Array (Array Ext))) (c : RunChal) :
    (hcls C₀ numAt cl cls wt r pk pre c).size = 3 := by
  simp [hcls, claimsOfRun, openingClaimsZk, hk.pre]

/-- **The opening groups of the honest claims**: an input batch `b < 3`, a matrix `j` of the
batch, at the log height of the layout, with as many columns as honest column polynomials. -/
theorem shape_hcls {pk : ProvingKey} (hk : KeyOkR C₀ pk)
    (pre : StarkChal → Array (Array (Array Ext))) (c : RunChal) {o : OpeningRef}
    (ho : o ∈ openingRefs pk.pub.sys.fri.logBlowup
      (claimShape (hcls C₀ numAt cl cls wt r pk pre c))) :
    o.batch < 3 ∧ o.matrix < ((pubLogDegrees pk.pub).getD o.batch []).length ∧
      o.logHeight = hgtOf pk.pub o.batch o.matrix ∧
      o.width = (colPolys C₀ numAt cl cls wt r c.stark o.batch o.matrix).length := by
  obtain ⟨mats, ms, hmats, hms, hh, hw, hn⟩ := exists_numPoints_of_mem_openingRefs ho
  simp only [claimShape, List.getElem?_map, Array.getElem?_toList, Option.map_eq_some_iff] at hmats
  obtain ⟨cb, hcb, rfl⟩ := hmats
  simp only [List.getElem?_map, Array.getElem?_toList, Option.map_eq_some_iff] at hms
  obtain ⟨M, hM, rfl⟩ := hms
  have hb : o.batch < 3 := by
    have := (Array.getElem?_eq_some_iff.mp hcb).1
    rwa [size_hcls numAt cl cls wt r hk pre c] at this
  have hlog : pubLogDegrees pk.pub = claimLogDegrees (hcls C₀ numAt cl cls wt r pk pre c) :=
    (claimLogDegrees_claimsOfRun _ _ _).symm
  have hj : o.matrix < cb.matrices.size := (Array.getElem?_eq_some_iff.mp hM).1
  refine ⟨hb, ?_, ?_, ?_⟩
  · simp [hlog, claimLogDegrees, List.getD_eq_getElem?_getD, hcb, hj]
  · rw [hh, hgtOf, hlog]
    simp [claimLogDegrees, List.getD_eq_getElem?_getD, hcb, hM]
  · rw [hw]
    dsimp only at hn ⊢
    obtain ⟨q, hq⟩ : ∃ q, M.points[0]? = some q :=
      ⟨M.points[0], Array.getElem?_eq_getElem (by omega)⟩
    unfold claimedWidth
    rw [hq]
    dsimp only
    rw [(pointHonest_claims C₀ numAt cl cls wt r pk pre c hk.pre hk.act hk.gen hk.gne hcb hM
      (Array.mem_of_getElem? hq)).1, size_evalsAt]

/-- **The opened rows of the honest content**: matrix `j` of input batch `b` at query `t` holds
the values of the honest column polynomials at the query point of its level. -/
theorem openedRow_honest {pk : ProvingKey} (hk : KeyOkR C₀ pk) (W : AlgWidths)
    (pre : StarkChal → Array (Array (Array Ext)))
    (fri : StarkChal → TensorSchedule Ext → Array Ext → ℕ → ℕ → Array Ext)
    (fin : StarkChal → TensorSchedule Ext → Array Ext → Array Ext) (c : RunChal) {t : ℕ}
    (ht : t < pk.pub.sys.fri.numQueries) {b j : ℕ} (hb : b < 3)
    (hj : j < ((pubLogDegrees pk.pub).getD b []).length) :
    openedRow (rowsOf pk (algOf pk.pub W (honestVals C₀ numAt cl (pubLogMaxHeight pk.pub)
        (hgtOf pk.pub) pre cls wt r fri fin)) c t) b j =
      ldeRow (pubLogMaxHeight pk.pub) (hgtOf pk.pub b j)
        (colPolys C₀ numAt cl cls wt r c.stark b j)
        (c.indices.getD t 0 >>> (pubLogMaxHeight pk.pub - hgtOf pk.pub b j)) := by
  have hL := logMaxHeight_claimsOfRun pk.pub (srAt c)
    ((honestVals C₀ numAt cl (pubLogMaxHeight pk.pub) (hgtOf pk.pub) pre cls wt
      r fri fin).opened c.stark)
  rcases b with _ | _ | _ | b
  rotate_left 3
  · omega
  all_goals simp only [rowsOf, algPartAt, inputMats, hk.pre, openedRow, List.append_nil,
    List.map_cons, List.map_nil, algOf, Array.getD_eq_getD_getElem?, Array.getElem?_map,
    List.getElem?_toArray, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.map_some,
    Option.getD_some]
  · have h := getD_rowsAt_layBatch _ _ W.stage1
      (honestVals C₀ numAt cl (pubLogMaxHeight pk.pub) (hgtOf pk.pub) pre cls wt r
        fri fin).stage1 _ _ c.indices hL ht hj
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_map] at h
    rw [h]
    rfl
  · have h := getD_rowsAt_layBatch _ _ W.stage2
      ((honestVals C₀ numAt cl (pubLogMaxHeight pk.pub) (hgtOf pk.pub) pre cls wt r
        fri fin).stage2 c.stark.beta c.stark.gamma) _ _ c.indices hL ht hj
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_map] at h
    rw [h]
    rfl
  · have h := getD_rowsAt_layBatch _ _ W.quotient
      ((honestVals C₀ numAt cl (pubLogMaxHeight pk.pub) (hgtOf pk.pub) pre cls wt r
        fri fin).quotient c.stark.beta c.stark.gamma c.stark.alpha) _ _ c.indices hL ht hj
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_map] at h
    rw [h]
    rfl

end Honest

end Cryptix.CertiFRI.Zk.WholeProofPer

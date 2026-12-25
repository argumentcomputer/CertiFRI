import CryptixProofs.CertiFRI.Exec.Zk.HidingAlgOfRollIns3
import CryptixProofs.CertiFRI.Exec.Zk.HidingAlgOfFaithful3Per
import CryptixProofs.CertiFRI.Exec.Zk.HidingAlgOfRollInsPer

/-!
# The reduced openings of the engine with a public addition, with fixed traces, per-circuit widths

With a commitment to fixed traces the verifier's claims have a fourth batch: matrix `j` of the
fixed traces, opened at `ζ` and `g ζ` (or at `ζ` alone). The reduced opening of round `r` is
then the level polynomial of the columns of all four batches (`sum_eq_eval_lvlPoly`), the
columns of batch `3` being the fixed polynomials `fp j` of the key (`colPolys3`).

The key-level facts (`KeyOk3`): the key has a fixed commitment, `n` active circuits with the
generators of their layers (as in `KeyOkR`), its opened fixed traces hold the values of the
fixed polynomials at opening points `ζ` or `g ζ`, `g ≠ 0` (`fixClaims`), and its fixed tree is
the extension of the fixed polynomials on the layout of batch `3` at every row of each matrix
(`fixLay`). The first three batches of the claims are those of the key without its fixed
commitment (`claimsOfRun_lt3`), so the facts proved for them hold as they are.

* `pointHonest_claims3`, `widthsUniform_hcls3`, `claim_hcls3`, `shape_hcls3`: the honest claims
  hold the values of the column polynomials of the four batches at `ζ` and `g ζ`;
* `openedRow_honest3`: the opened rows of the four batches, for query indices in the first
  domain;
* `LevelMatch3`: the level polynomials of the four batches are the levels of the model with the
  public addition;
* `rollInsAgree3`: **`RollInsAgree3`** with fixed traces;
* `friFaithful3_of`: **`FriFaithful`** for `algHonest3` with fixed traces.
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


variable {n : ℕ} {w S : Fin n → ℕ} {P R WR kOpen mw mo nR : ℕ}

/-! ## The batches of the claims -/

section Batches

/-- The key without its fixed commitment. -/
def noPreKey (pk : ProvingKey) : ProvingKey :=
  { pk with pub := { pk.pub with sys := { pk.pub.sys with preprocessedCommit := none } } }

/-- Opened values with the opened fixed traces `pp` and nothing else. -/
def preOp (pp : Array (Array (Array Ext))) : Opened := ⟨#[], pp, #[], #[]⟩

/-- **The first three batches of the claims do not read the fixed commitment.** -/
theorem claimsOfRun_lt3 (pk : ProvingKey) (sr : StarkRun) (op : Opened) {b : ℕ} (hb : b < 3) :
    (claimsOfRun pk.pub sr op)[b]? = (claimsOfRun (noPreKey pk).pub sr op)[b]? := by
  simp only [claimsOfRun, openingClaimsZk]
  rw [Array.getElem?_append_left (by simp; omega), Array.getElem?_append_left (by simp; omega)]
  rfl

/-- **The fourth batch of the claims reads only the opened fixed traces.** -/
theorem claimsOfRun_three (pk : ProvingKey) (sr : StarkRun) (op : Opened) :
    (claimsOfRun pk.pub sr op)[3]? = (claimsOfRun pk.pub sr (preOp op.preprocessed))[3]? := by
  rcases hpc : pk.pub.sys.preprocessedCommit with _ | cm <;>
    simp [claimsOfRun, openingClaimsZk, shardWith, preprocessedRows, hpc, preOp]

theorem size_claimsOfRun_some (pk : ProvingKey) (sr : StarkRun) (op : Opened)
    (h : pk.pub.sys.preprocessedCommit.isSome = true) :
    (claimsOfRun pk.pub sr op).size = 4 := by
  obtain ⟨cm, hcm⟩ := Option.isSome_iff_exists.mp h
  simp [claimsOfRun, openingClaimsZk, hcm]

end Batches

/-! ## The key-level facts and the column polynomials -/

/-- **The key-level facts with fixed traces**: a fixed commitment; `n` active circuits with the
generators of their layers, none vanishing; the opened fixed traces hold, at every point, the
values of the fixed polynomials `fp j` there, at `ζ` or at `g ζ` with `g ≠ 0`; the fixed tree is
the layout of batch `3` whose rows, within each matrix, are the extension of `fp j`. -/
structure KeyOk3 (C₀ : HCircuitPer GoldilocksField Fp3Model 3 n w S P R) (pk : ProvingKey)
    (pre : StarkChal → Array (Array (Array Ext))) (fp : ℕ → List GoldilocksField[X]) :
    Prop where
  fixed : pk.pub.sys.preprocessedCommit.isSome = true
  act : (activeIndices pk.pub.active).length = n
  gen : ∀ cc : Fin n, Goldilocks.toZMod (TwoAdicOps.twoAdicGenerator (F := Goldilocks)
    (pk.pub.logDegrees.getD cc.val 0)) = C₀.g (C₀.lay cc)
  gne : ∀ h, C₀.g h ≠ 0
  fixClaims : ∀ (c : RunChal) (cb : CommitmentOpening Ext Digest) (j : ℕ) (M : MatrixOpening Ext)
    (po : PointOpening Ext),
    (claimsOfRun pk.pub (srAt c) (preOp (pre c.stark)))[3]? = some cb →
      cb.matrices[j]? = some M → po ∈ M.points → PointHonest c.stark.zeta (fp j) po
  fixLay : ∃ (wd : ℕ → ℕ) (rows : ℕ → ℕ → Array Goldilocks),
    pk.fixed = layBatch pk.pub 3 wd rows ∧
      ∀ j < ((pubLogDegrees pk.pub).getD 3 []).length, ∀ rr < 2 ^ hgtOf pk.pub 3 j,
        rows j rr = ldeRow (pubLogMaxHeight pk.pub) (hgtOf pk.pub 3 j) (fp j) rr

theorem KeyOk3.noPre {C₀ : HCircuitPer GoldilocksField Fp3Model 3 n w S P R} {pk : ProvingKey}
    {pre : StarkChal → Array (Array (Array Ext))} {fp : ℕ → List GoldilocksField[X]}
    (hk : KeyOk3 C₀ pk pre fp) : KeyOkR C₀ (noPreKey pk) :=
  ⟨rfl, hk.act, hk.gen, hk.gne⟩

section Honest

variable (C₀ : HCircuitPer GoldilocksField Fp3Model 3 n w S P R)
  (numAt : Fp3Model → Fp3Model → Fp3Model → Fp3Model → NumFam n w P)
  (cl : (c : Fin n) → ColLayout (w c)) (cls : ByteZk.Claims) (wt : WitBG n w P) (r : Rand C₀ WR)
  (fp : ℕ → List GoldilocksField[X])

/-- **The honest column polynomials of the four batches**: those of `colPolys`, and the fixed
polynomials `fp j` for matrix `j` of batch `3`. -/
noncomputable def colPolys3 (ch : StarkChal) (b j : ℕ) : List GoldilocksField[X] :=
  if b = 3 then fp j else colPolys C₀ numAt cl cls wt r ch b j

/-- Column `col` of matrix `j` of batch `b`. -/
noncomputable def colPoly3 (ch : StarkChal) (b j col : ℕ) : GoldilocksField[X] :=
  (colPolys3 C₀ numAt cl cls wt r fp ch b j).getD col 0

variable {C₀}

theorem size_hcls3 {pk : ProvingKey} {pre : StarkChal → Array (Array (Array Ext))}
    (hk : KeyOk3 C₀ pk pre fp) (c : RunChal) :
    (hcls C₀ numAt cl cls wt r pk pre c).size = 4 :=
  size_claimsOfRun_some pk _ _ hk.fixed

/-- **Every opening point of the honest claims is honest**, in the four batches. -/
theorem pointHonest_claims3 {pk : ProvingKey} {pre : StarkChal → Array (Array (Array Ext))}
    (hk : KeyOk3 C₀ pk pre fp) (c : RunChal) {b j : ℕ} {cb : CommitmentOpening Ext Digest}
    {M : MatrixOpening Ext} {po : PointOpening Ext}
    (hcb : (hcls C₀ numAt cl cls wt r pk pre c)[b]? = some cb) (hM : cb.matrices[j]? = some M)
    (hpo : po ∈ M.points) :
    PointHonest c.stark.zeta (colPolys3 C₀ numAt cl cls wt r fp c.stark b j) po := by
  have hb4 : b < 4 := by
    have := (Array.getElem?_eq_some_iff.mp hcb).1
    rwa [size_hcls3 numAt cl cls wt r fp hk c] at this
  by_cases hb : b < 3
  · rw [hcls, claimsOfRun_lt3 pk _ _ hb] at hcb
    have h := pointHonest_claims C₀ numAt cl cls wt r (noPreKey pk) pre c rfl hk.act hk.gen
      hk.gne hcb hM hpo
    rwa [colPolys3, ite_eq_right (show b ≠ 3 by omega)]
  · have hb3 : b = 3 := by omega
    subst hb3
    rw [hcls, claimsOfRun_three] at hcb
    rw [colPolys3, ite_eq_left rfl]
    exact hk.fixClaims c cb j M po hcb hM hpo

/-- **The honest claims have uniform widths**, with fixed traces. -/
theorem widthsUniform_hcls3 {pk : ProvingKey} {pre : StarkChal → Array (Array (Array Ext))}
    (hk : KeyOk3 C₀ pk pre fp) (c : RunChal) :
    widthsUniform (hcls C₀ numAt cl cls wt r pk pre c) = true := by
  rw [widthsUniform, Array.all_eq_true_iff_forall_mem]
  intro cb hcb
  rw [Array.all_eq_true_iff_forall_mem]
  intro M hM
  rw [Array.all_eq_true_iff_forall_mem]
  intro po hpo
  obtain ⟨b, hb⟩ := Array.mem_iff_getElem?.mp hcb
  obtain ⟨j, hj⟩ := Array.mem_iff_getElem?.mp hM
  have hsz : ∀ q ∈ M.points,
      q.values.size = (colPolys3 C₀ numAt cl cls wt r fp c.stark b j).length :=
    fun q hq => by
      rw [(pointHonest_claims3 numAt cl cls wt r fp hk c hb hj hq).1, size_evalsAt]
  unfold claimedWidth
  obtain ⟨q, hq⟩ : ∃ q, M.points[0]? = some q := by
    obtain ⟨i, hi⟩ := Array.mem_iff_getElem?.mp hpo
    have := (Array.getElem?_eq_some_iff.mp hi).1
    exact ⟨M.points[0], Array.getElem?_eq_getElem (by omega)⟩
  rw [hq, beq_iff_eq, hsz po hpo]
  exact (hsz q (Array.mem_of_getElem? hq)).symm

/-- **The claimed values of the honest claims** are the values of the column polynomials of the
four batches at the opening points, which are `ζ` or `g ζ`. -/
theorem claim_hcls3 {pk : ProvingKey} {pre : StarkChal → Array (Array (Array Ext))}
    (hk : KeyOk3 C₀ pk pre fp) (c : RunChal) {o : OpeningRef}
    (ho : o ∈ openingRefs pk.pub.sys.fri.logBlowup
      (claimShape (hcls C₀ numAt cl cls wt r pk pre c))) {col : ℕ} (hcol : col < o.width) :
    GoldilocksExt3.toModel
        ((claimedRow (claimValues (hcls C₀ numAt cl cls wt r pk pre c)) o).getD col 0) =
      aeval (GoldilocksExt3.toModel
          ((claimPoints (hcls C₀ numAt cl cls wt r pk pre c)).getD o.pointIdx 0))
        (colPoly3 C₀ numAt cl cls wt r fp c.stark o.batch o.matrix col) ∧
    (GoldilocksExt3.toModel
        ((claimPoints (hcls C₀ numAt cl cls wt r pk pre c)).getD o.pointIdx 0) =
      GoldilocksExt3.toModel c.stark.zeta ∨
      ∃ g : GoldilocksField, g ≠ 0 ∧
        GoldilocksExt3.toModel
            ((claimPoints (hcls C₀ numAt cl cls wt r pk pre c)).getD o.pointIdx 0) =
          algebraMap GoldilocksField Fp3Model g * GoldilocksExt3.toModel c.stark.zeta) := by
  have hr := Exec.HonestTensor.claimOf_mem ho hcol
  obtain ⟨cb, M, po, hcb, hM, hpo, -, hc, hpt, hval⟩ :=
    Exec.Stark.exists_opening_of_mem_claimRefs _ _
      (widthsUniform_hcls3 numAt cl cls wt r fp hk c) hr 0
  obtain ⟨hv, hz⟩ := pointHonest_claims3 numAt cl cls wt r fp hk c hcb hM hpo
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

/-- **The opening groups of the honest claims** with fixed traces: a batch `b < 4`, a matrix of
the batch, at the log height of the layout, with as many columns as column polynomials. -/
theorem shape_hcls3 {pk : ProvingKey} {pre : StarkChal → Array (Array (Array Ext))}
    (hk : KeyOk3 C₀ pk pre fp) (c : RunChal) {o : OpeningRef}
    (ho : o ∈ openingRefs pk.pub.sys.fri.logBlowup
      (claimShape (hcls C₀ numAt cl cls wt r pk pre c))) :
    o.batch < 4 ∧ o.matrix < ((pubLogDegrees pk.pub).getD o.batch []).length ∧
      o.logHeight = hgtOf pk.pub o.batch o.matrix ∧
      o.width = (colPolys3 C₀ numAt cl cls wt r fp c.stark o.batch o.matrix).length := by
  obtain ⟨mats, ms, hmats, hms, hh, hw, hn⟩ := exists_numPoints_of_mem_openingRefs ho
  simp only [claimShape, List.getElem?_map, Array.getElem?_toList,
    Option.map_eq_some_iff] at hmats
  obtain ⟨cb, hcb, rfl⟩ := hmats
  simp only [List.getElem?_map, Array.getElem?_toList, Option.map_eq_some_iff] at hms
  obtain ⟨M, hM, rfl⟩ := hms
  have hb : o.batch < 4 := by
    have := (Array.getElem?_eq_some_iff.mp hcb).1
    rwa [size_hcls3 numAt cl cls wt r fp hk c] at this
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
    rw [(pointHonest_claims3 numAt cl cls wt r fp hk c hcb hM (Array.mem_of_getElem? hq)).1,
      size_evalsAt]

theorem shiftRight_lt_two_pow {idx N h : ℕ} (hidx : idx < 2 ^ N) (hh : h ≤ N) :
    idx >>> (N - h) < 2 ^ h := by
  rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add,
    Nat.add_sub_cancel' hh]
  exact hidx

/-- **The opened rows of the honest content with fixed traces**: matrix `j` of batch `b < 4` at
query `t` holds the values of the column polynomials at the query point of its level, for a
query index in the first domain. -/
theorem openedRow_honest3 {pk : ProvingKey} {pre : StarkChal → Array (Array (Array Ext))}
    (hk : KeyOk3 C₀ pk pre fp) (W : AlgWidths)
    (fri : StarkChal → TensorSchedule Ext → Array Ext → ℕ → ℕ → Array Ext)
    (fin : StarkChal → TensorSchedule Ext → Array Ext → Array Ext) (c : RunChal) {t : ℕ}
    (ht : t < pk.pub.sys.fri.numQueries)
    (hidx : c.indices.getD t 0 < 2 ^ pubLogMaxHeight pk.pub) {b j : ℕ} (hb : b < 4)
    (hj : j < ((pubLogDegrees pk.pub).getD b []).length)
    (hh : hgtOf pk.pub b j ≤ pubLogMaxHeight pk.pub) :
    openedRow (rowsOf pk (algOf pk.pub W (honestVals C₀ numAt cl (pubLogMaxHeight pk.pub)
        (hgtOf pk.pub) pre cls wt r fri fin)) c t) b j =
      ldeRow (pubLogMaxHeight pk.pub) (hgtOf pk.pub b j)
        (colPolys3 C₀ numAt cl cls wt r fp c.stark b j)
        (c.indices.getD t 0 >>> (pubLogMaxHeight pk.pub - hgtOf pk.pub b j)) := by
  have hL := logMaxHeight_claimsOfRun pk.pub (srAt c)
    ((honestVals C₀ numAt cl (pubLogMaxHeight pk.pub) (hgtOf pk.pub) pre cls wt
      r fri fin).opened c.stark)
  obtain ⟨cm, hcm⟩ := Option.isSome_iff_exists.mp hk.fixed
  obtain ⟨wd, rows, hfx, hrows⟩ := hk.fixLay
  rcases b with _ | _ | _ | _ | b
  rotate_left 4
  · omega
  all_goals simp only [rowsOf, algPartAt, inputMats, hcm, openedRow, List.cons_append,
    List.nil_append, List.map_cons, List.map_nil, algOf, Array.getD_eq_getD_getElem?,
    Array.getElem?_map, List.getElem?_toArray, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.getD_some]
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
  · rw [hfx]
    have h := getD_rowsAt_layBatch _ 3 wd rows _ _ c.indices hL ht hj
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_map] at h
    have hr := hrows j hj _ (shiftRight_lt_two_pow hidx hh)
    simp only [Array.getD_eq_getD_getElem?] at hr
    rw [h, hr]
    show _ = ldeRow _ (hgtOf pk.pub 3 j) (colPolys3 C₀ numAt cl cls wt r fp c.stark 3 j) _
    rw [colPolys3, ite_eq_left rfl]

end Honest

/-! ## `RollInsAgree3` with fixed traces -/

section Agree

variable (pk : ProvingKey) (C₀ : HCircuitPer GoldilocksField Fp3Model 3 n w S P R)
  (numAt : Fp3Model → Fp3Model → Fp3Model → Fp3Model → NumFam n w P)
  (cl : (c : Fin n) → ColLayout (w c)) (pre : StarkChal → Array (Array (Array Ext)))
  (L : DecodeZkPer.Layout n w S P R) (W : AlgWidths) (D : ℕ)
  (fx : Rec kOpen mw mo nR pk.pub.sys.fri.numQueries (pubLogMaxHeight pk.pub) → ℕ →
    Fp3Model[X])
  (fp : ℕ → List GoldilocksField[X])
  (claimsOf : WitBG n w P → ByteZk.Claims) (wt : WitBG n w P) (r : Rand C₀ WR) (c : RunChal)

/-- **The layout matches the verifier's levels, with fixed traces and the public addition**:
at every round `j`, the level polynomial of the honest columns of the four batches, with the
verifier's weights and opening points, is level `j` of the model with the public addition. -/
def LevelMatch3 : Prop :=
  ∀ j ≤ (pubSchedule pk.pub).length,
    lvlPoly (colPoly3 C₀ numAt cl (claimsOf wt) wt r fp c.stark) c.sched
        (claimPoints (hcls C₀ numAt cl (claimsOf wt) wt r pk pre c))
        (levelOpenings pk.pub.sys.fri.logBlowup
          (claimShape (hcls C₀ numAt cl (claimsOf wt) wt r pk pre c)) (pubLogMaxHeight pk.pub)
          (cumLogArity (pubSchedule pk.pub) j)) =
      rollAt (top3 pk C₀ numAt L fx claimsOf wt r c).2 (top3 pk C₀ numAt L fx claimsOf wt r c).1 j

/-- **`RollInsAgree3` with fixed traces**: from the key-level facts (`KeyOk3`), a schedule within
the first domain, query indices in the first domain, `ζ` off the base field, and the match of
the layout with the verifier's levels. -/
theorem rollInsAgree3 (hk : KeyOk3 C₀ pk pre fp)
    (hsum : (pubSchedule pk.pub).sum ≤ pubLogMaxHeight pk.pub)
    (hidx : ∀ t < pk.pub.sys.fri.numQueries, c.indices.getD t 0 < 2 ^ pubLogMaxHeight pk.pub)
    (hζ : GoldilocksExt3.toModel c.stark.zeta ∉ (algebraMap GoldilocksField Fp3Model).range)
    (hm : LevelMatch3 pk C₀ numAt cl pre L fx fp claimsOf wt r c) :
    RollInsAgree3 pk C₀ numAt cl pre L W D fx claimsOf wt r c := by
  intro t ht j hj
  have hcum : cumLogArity (pubSchedule pk.pub) j ≤ pubLogMaxHeight pk.pub :=
    (cumLogArity_le_sum _ j).trans hsum
  have hlev : ∀ o ∈ opsOf pk (hon3 pk C₀ numAt cl pre L W D fx claimsOf wt r) c j,
      o ∈ openingRefs pk.pub.sys.fri.logBlowup
        (claimShape (hcls C₀ numAt cl (claimsOf wt) wt r pk pre c)) ∧
      o.logHeight + cumLogArity (pubSchedule pk.pub) j = pubLogMaxHeight pk.pub :=
    fun o ho => Exec.HonestTensor.mem_levelOpenings ho
  have hrow : ∀ o ∈ opsOf pk (hon3 pk C₀ numAt cl pre L W D fx claimsOf wt r) c j,
      openedRow (rowsOf pk (hon3 pk C₀ numAt cl pre L W D fx claimsOf wt r) c t) o.batch
          o.matrix =
        ldeRow (pubLogMaxHeight pk.pub) (hgtOf pk.pub o.batch o.matrix)
          (colPolys3 C₀ numAt cl (claimsOf wt) wt r fp c.stark o.batch o.matrix)
          (c.indices.getD t 0 >>> (pubLogMaxHeight pk.pub - hgtOf pk.pub o.batch o.matrix)) := by
    intro o ho
    obtain ⟨hb, hjm, hh, -⟩ := shape_hcls3 numAt cl (claimsOf wt) wt r fp hk c (hlev o ho).1
    have hle : hgtOf pk.pub o.batch o.matrix ≤ pubLogMaxHeight pk.pub := by
      have := (hlev o ho).2
      omega
    exact openedRow_honest3 numAt cl (claimsOf wt) wt r fp hk W _ _ c ht (hidx t ht) hb hjm hle
  rw [toModel_rosAt _ _ c t hj hcum, sum_eq_eval_lvlPoly
    (colPoly3 C₀ numAt cl (claimsOf wt) wt r fp c.stark)]
  · exact congrArg (eval _) (hm j hj)
  · intro o ho col hcol
    exact (claim_hcls3 numAt cl (claimsOf wt) wt r fp hk c (hlev o ho).1 hcol).1
  · intro o ho col hcol
    obtain ⟨-, -, hh, hw⟩ := shape_hcls3 numAt cl (claimsOf wt) wt r fp hk c (hlev o ho).1
    have hN : pubLogMaxHeight pk.pub - hgtOf pk.pub o.batch o.matrix =
        cumLogArity (pubSchedule pk.pub) j := by
      have := (hlev o ho).2
      omega
    rw [hrow o ho, getD_ldeRow _ _ _ _ (hw ▸ hcol), toZMod_gOf, rowPoint_shift, hN]
    rfl
  · intro o ho col hcol hx
    obtain ⟨-, hz⟩ := claim_hcls3 numAt cl (claimsOf wt) wt r fp hk c (hlev o ho).1 hcol
    rcases hz with hz | ⟨g, hg, hz⟩
    · exact hζ ⟨_, (hx.trans hz)⟩
    · refine hζ ⟨DecodeZk.ldePoint (pubLogMaxHeight pk.pub) (cumLogArity (pubSchedule pk.pub) j)
        (c.indices.getD t 0) / g, ?_⟩
      have hx' := hx.trans hz
      rw [map_div₀, hx', mul_div_cancel_left₀ _
        ((map_ne_zero (algebraMap GoldilocksField Fp3Model)).mpr hg)]
  · intro o ho
    obtain ⟨-, -, -, hw⟩ := shape_hcls3 numAt cl (claimsOf wt) wt r fp hk c (hlev o ho).1
    rw [hrow o ho, size_ldeRow, ← hw]
    exact Array.size_ofFn

/-- **The engine with the public addition is faithful to the verifier with fixed traces**, from
the key-level facts, the shape of the schedule, query indices in the first domain, `ζ` off the
base field, the match of the layout with the verifier's levels and the degree of the last
layer. -/
theorem friFaithful3_of (hk : KeyOk3 C₀ pk pre fp) (hn : pubLogMaxHeight pk.pub ≤ 32)
    (hsum : (pubSchedule pk.pub).sum ≤ pubLogMaxHeight pk.pub)
    (hpos : ∀ a ∈ pubSchedule pk.pub, 0 < a) (hnR : (pubSchedule pk.pub).length ≤ nR)
    (hidx : ∀ t < pk.pub.sys.fri.numQueries, c.indices.getD t 0 < 2 ^ pubLogMaxHeight pk.pub)
    (hζ : GoldilocksExt3.toModel c.stark.zeta ∉ (algebraMap GoldilocksField Fp3Model).range)
    (hm : LevelMatch3 pk C₀ numAt cl pre L fx fp claimsOf wt r c)
    (hdeg : (layerOf3 pk C₀ numAt L (recSc pk.pub R) fx wt r (toCRec pk (claimsOf wt) c)
      (pubSchedule pk.pub).length).natDegree < D) :
    FriFaithful pk (hon3 pk C₀ numAt cl pre L W D fx claimsOf wt r) c :=
  friFaithful_honest3 pk C₀ numAt cl pre L W D fx claimsOf wt r c hn hsum hpos hnR
    (rollInsAgree3 pk C₀ numAt cl pre L W D fx fp claimsOf wt r c hk hsum hidx hζ hm) hdeg

end Agree

end Cryptix.CertiFRI.Zk.WholeProofPer

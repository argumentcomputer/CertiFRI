import CryptixProofs.CertiFRI.Exec.Zk.HidingAlgOfLevelW
import CryptixProofs.CertiFRI.Exec.Zk.HidingAlgOfFixWithinPer
import CryptixProofs.CertiFRI.Exec.Zk.HidingAlgOfCoverMax

/-!
# The witness batches of the level match, per-circuit widths

`HidingAlgOfLevelW.lean` for the model `HCircuitPer`: circuit `c` has `w c` columns and `S c`
quotient slices. Level `h` of the model is the sum of its terms `Tm` (`witW_add_eq`); the
verifier's level is the sum over its opening groups outside batch `3` and their columns
(`lvlPolyIf_ne3_eq`); `LayMatch` names, for every term of a layer, its opening group and column,
the named groups and columns being the verifier's terms of the level, each named once.

Every column of a circuit is one of its own main or lookup columns, so every term is named: there
are no phantom columns. The record's weights are the verifier's at record bounds at least the
widest matrix and the most opening groups of a height (`coverB_of_max`).

* `levelW_of`: **the hypothesis `hw` of `levelMatch3_of`**;
* `levelMatch3_fixDeep`: **`LevelMatch3`** for the public addition `fixDeep`.
-/

namespace Cryptix.CertiFRI.Zk.WholeProofPer

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.P3.ByteZk Cryptix.CertiFRI.Zk.HidingProver
open Cryptix.CertiFRI.Zk.WholeProof
open Cryptix.CertiFRI.Zk.HidingHeightsPer hiding accs assemble colCore cols colView coreAcc coreCols coreHyb
  coreHyb_uniform coreMask corePre corePre_coreHyb coreSlices coreSlices_coreHyb FriRest HChal
  HCore HGood HHonest HRand HShapeOk HView hyb1 hyb1_eq_hyb2 hyb2 hyb2_eq_assemble lift1
  lift1_agree lift1_spec lift2 lift2_agree lift2_spec maskAcc_uniform maskCore mask_eval_uniform
  masks maskView mem_MPts_c mem_MPts_lm mem_ptSetL_gx mem_ptSetL_x MPts natDegree_realW_lt
  natDegree_simW_lt natDegree_witW_lt Opn pow_ne_one_of_mem_ptSetL Pre ptSetL ptView quot
  quot_mul_den Rand real_eq_hyb1 realPre realView realW roll_agree rollDeg rollPts simFri simW
  slices sliceView tailCore top_residue tvCol_uniform UVec witW xAcc xCols xMasks XRand xSlices zg
open Cryptix.CertiFRI.Zk.HidingHeightsPer
open Polynomial

/-! ## The model's level as a sum of terms -/

section Model

variable {F K : Type} [Field F] [Field K] [Algebra F K] {n : ℕ} {w S : Fin n → ℕ} {P R WR : ℕ}

/-- The terms of a level of the model: a column at `ζ` (`false`) or at `g ζ` (`true`), a
quotient slice coordinate, a mask coordinate, a randomizer column. -/
abbrev Tm (n : ℕ) (w S : Fin n → ℕ) (P WR : ℕ) : Type :=
  ((Σ c, Fin (w c)) × Bool) ⊕ ((Σ c, Fin (S c) × Fin 3) ⊕ ((Fin P × Fin 3) ⊕ Fin WR))

/-- The term lies on layer `h`. -/
def tmOn (Cc : HCircuitPer F K 3 n w S P R) (h : Fin (R + 1)) : Tm n w S P WR → Prop
  | .inl (ci, _) => Cc.lay ci.1 = h
  | .inr (.inl ck) => Cc.lay ck.1 = h
  | .inr (.inr (.inl _)) => Cc.lm = h
  | .inr (.inr (.inr _)) => h = 0

instance (Cc : HCircuitPer F K 3 n w S P R) (h : Fin (R + 1)) :
    DecidablePred (tmOn (WR := WR) Cc h) :=
  fun t => by
    rcases t with _ | _ | _ | _ <;> (unfold tmOn; infer_instance)

/-- The value of a term on layer `h`, zero off it. -/
noncomputable def tmVal (Cc : HCircuitPer F K 3 n w S P R) (ch : HChal Cc WR) (h : Fin (R + 1))
    (f : (c : Fin n) → Fin (w c) → F[X]) (cs : (c : Fin n) → Fin (S c) × Fin 3 → F[X])
    (U : Fin P → Fin 3 → F[X]) (Rp : Fin WR → F[X]) (t : Tm n w S P WR) : K[X] :=
  if tmOn Cc h t then
    match t with
    | .inl (ci, b) => if b then C (ch.wZg ci.1 ci.2) * deepQuot (f ci.1 ci.2) (zg ch h)
        else C (ch.wZ ci.1 ci.2) * deepQuot (f ci.1 ci.2) ch.ζ
    | .inr (.inl ck) => C (ch.wS ck.1 ck.2) * deepQuot (cs ck.1 ck.2) ch.ζ
    | .inr (.inr (.inl pj)) => C (ch.wM pj) * deepQuot (U pj.1 pj.2) ch.ζ
    | .inr (.inr (.inr i)) => C (ch.cR i) * deepQuot (Rp i) ch.ζ
  else 0

/-- **Level `h` of the model is the sum of its terms.** -/
theorem witW_add_eq (Cc : HCircuitPer F K 3 n w S P R) (ch : HChal Cc WR) (h : Fin (R + 1))
    (f : (c : Fin n) → Fin (w c) → F[X]) (cs : (c : Fin n) → Fin (S c) × Fin 3 → F[X])
    (U : Fin P → Fin 3 → F[X]) (Rp : Fin WR → F[X]) :
    witW ch h f cs U + (if h = 0 then ∑ i, C (ch.cR i) * deepQuot (Rp i) ch.ζ else 0) =
      ∑ t, tmVal Cc ch h f cs U Rp t := by
  simp only [witW, deepBatch, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_bool,
    Sum.elim_inl, Sum.elim_inr]
  rw [sum_subtype_ite (M := K[X]) (fun ci : (Σ c, Fin (w c)) => Cc.lay ci.1 = h)
      (fun ci => C (ch.wZ ci.1 ci.2) * deepQuot (f ci.1 ci.2) ch.ζ +
        C (ch.wZg ci.1 ci.2) * deepQuot (f ci.1 ci.2) (zg ch h)),
    sum_subtype_ite (M := K[X]) (fun ck : (Σ c, Fin (S c) × Fin 3) => Cc.lay ck.1 = h)
      (fun ck => C (ch.wS ck.1 ck.2) * deepQuot (cs ck.1 ck.2) ch.ζ),
    sum_subtype_ite (M := K[X]) (fun _ : Fin P × Fin 3 => Cc.lm = h)
      (fun pj => C (ch.wM pj) * deepQuot (U pj.1 pj.2) ch.ζ)]
  simp only [tmVal, tmOn]
  rw [add_assoc, add_assoc]
  simp only [Fintype.sum_prod_type, ite_true, Bool.false_eq_true, ite_false]
  refine congrArg₂ (· + ·) ?_ (congrArg₂ (· + ·) rfl (congrArg₂ (· + ·) rfl ?_))
  · refine Finset.sum_congr rfl fun ci _ => ?_
    split_ifs <;> simp [add_comm]
  · by_cases hh : h = 0 <;> simp [hh]

end Model

/-! ## The layout of the terms -/

section Layout

variable {n : ℕ} {w S : Fin n → ℕ} {P R WR : ℕ}

/-- **The opening group and column the layout names for a term.** -/
def tmAddr (L : DecodeZkPer.Layout n w S P R) : Tm n w S P WR → Σ _ : ℕ, ℕ
  | .inl (ci, b) =>
    if b then ⟨L.oZg ci.1 ci.2, L.cZg ci.1 ci.2⟩ else ⟨L.oZ ci.1 ci.2, L.cZ ci.1 ci.2⟩
  | .inr (.inl ck) => ⟨L.oS ck.1 ck.2, L.cS ck.1 ck.2⟩
  | .inr (.inr (.inl pj)) => ⟨L.oM pj, L.cM pj⟩
  | .inr (.inr (.inr i)) => ⟨L.oR, i.val⟩

variable (pk : ProvingKey) (C₀ : HCircuitPer GoldilocksField Fp3Model 3 n w S P R)
  (cl : (c : Fin n) → ColLayout (w c)) (pre : StarkChal → Array (Array (Array Ext)))
  (L : DecodeZkPer.Layout n w S P R)

/-- Opening group `k` of round `j` of the reference shape. -/
abbrev opAt (j k : ℕ) : OpeningRef :=
  (refOps (S := S) (P := P) (WR := WR) pk cl pre j).getD k noRef

/-- Its opening point at `ζ = z`, in the model. -/
noncomputable abbrev ptAt (j k : ℕ) (z : Ext) : Fp3Model :=
  GoldilocksExt3.toModel ((refPts (S := S) (P := P) (WR := WR) pk cl pre z).getD
    (opAt (S := S) (P := P) (WR := WR) pk cl pre j k).pointIdx 0)

/-- **The layout names the verifier's terms of layer `h`**: every term of the layer names a term
of the level, each term of the level is named by one term of the layer; a column names a group of
its circuit in the trace batch (`0`) or the lookup batch (`1`) and its position among the main or
lookup columns there, at `ζ` or at `g ζ`; a slice coordinate `(s, k)` names column `3 s + k` of
its circuit's quotient matrix, at `ζ`; a mask coordinate `(p, k)` column `3 p + k` of the mask
matrix (`n` of batch `1`), at `ζ`; the randomizer the randomizer matrix (`n` of batch `2`), at
`ζ`. -/
structure LayMatch (h : Fin (R + 1)) : Prop where
  mem : ∀ t : Tm n w S P WR, tmOn C₀ h t →
    tmAddr L t ∈ vT (refOps (S := S) (P := P) (WR := WR) pk cl pre h)
  inj : ∀ t t' : Tm n w S P WR, tmOn C₀ h t → tmOn C₀ h t' → tmAddr L t = tmAddr L t' → t = t'
  surj : ∀ x ∈ vT (refOps (S := S) (P := P) (WR := WR) pk cl pre h),
    ∃ t : Tm n w S P WR, tmOn C₀ h t ∧ tmAddr L t = x
  col : ∀ (c : Fin n) (i : Fin (w c)) (b : Bool), C₀.lay c = h →
    (opAt (S := S) (P := P) (WR := WR) pk cl pre h
        (tmAddr (WR := WR) L (.inl (⟨c, i⟩, b))).1).matrix = c.val ∧
      (((opAt (S := S) (P := P) (WR := WR) pk cl pre h
          (tmAddr (WR := WR) L (.inl (⟨c, i⟩, b))).1).batch = 0 ∧
        (cl c).main[(tmAddr (WR := WR) L (.inl (⟨c, i⟩, b))).2]? = some i) ∨
       ((opAt (S := S) (P := P) (WR := WR) pk cl pre h
          (tmAddr (WR := WR) L (.inl (⟨c, i⟩, b))).1).batch = 1 ∧
        (cl c).stage2[(tmAddr (WR := WR) L (.inl (⟨c, i⟩, b))).2]? = some i)) ∧
      ∀ z, ptAt (S := S) (P := P) (WR := WR) pk cl pre h
          (tmAddr (WR := WR) L (.inl (⟨c, i⟩, b))).1 z =
        if b then algebraMap GoldilocksField Fp3Model (C₀.g h) * GoldilocksExt3.toModel z
        else GoldilocksExt3.toModel z
  slice : ∀ (c : Fin n) (sk : Fin (S c) × Fin 3), C₀.lay c = h →
    (opAt (S := S) (P := P) (WR := WR) pk cl pre h (L.oS c sk)).batch = 2 ∧
      (opAt (S := S) (P := P) (WR := WR) pk cl pre h (L.oS c sk)).matrix = c.val ∧
      L.cS c sk = sk.1.val * 3 + sk.2.val ∧
      ∀ z, ptAt (S := S) (P := P) (WR := WR) pk cl pre h (L.oS c sk) z =
        GoldilocksExt3.toModel z
  mask : ∀ pj : Fin P × Fin 3, C₀.lm = h →
    (opAt (S := S) (P := P) (WR := WR) pk cl pre h (L.oM pj)).batch = 1 ∧
      (opAt (S := S) (P := P) (WR := WR) pk cl pre h (L.oM pj)).matrix = n ∧
      L.cM pj = pj.1.val * 3 + pj.2.val ∧
      ∀ z, ptAt (S := S) (P := P) (WR := WR) pk cl pre h (L.oM pj) z = GoldilocksExt3.toModel z
  rand : h = 0 →
    (opAt (S := S) (P := P) (WR := WR) pk cl pre h L.oR).batch = 2 ∧
      (opAt (S := S) (P := P) (WR := WR) pk cl pre h L.oR).matrix = n ∧
      ∀ z, ptAt (S := S) (P := P) (WR := WR) pk cl pre h L.oR z = GoldilocksExt3.toModel z

end Layout

/-! ## The honest columns of the first three batches -/

section Cols

variable {n : ℕ} {w S : Fin n → ℕ} {P R WR : ℕ}
  (C₀ : HCircuitPer GoldilocksField Fp3Model 3 n w S P R)
  (numAt : Fp3Model → Fp3Model → Fp3Model → Fp3Model → NumFam n w P)
  (cl : (c : Fin n) → ColLayout (w c)) (cls : ByteZk.Claims) (wt : WitBG n w P) (r : Rand C₀ WR)
  (fp : ℕ → List GoldilocksField[X]) (ch : StarkChal)

theorem colPoly3_main (c : Fin n) (col : ℕ) :
    colPoly3 C₀ numAt cl cls wt r fp ch 0 c.val col =
      (mainPolys C₀ cl (wt 0 0).1 r.1 c).getD col 0 := by
  simp [colPoly3, colPolys3, colPolys, c.isLt]

theorem colPoly3_look (c : Fin n) (col : ℕ) :
    colPoly3 C₀ numAt cl cls wt r fp ch 1 c.val col =
      (lookPolys C₀ cl (witAtE wt ch.beta ch.gamma).1 r.1 c).getD col 0 := by
  simp [colPoly3, colPolys3, colPolys, c.isLt]

theorem colPoly3_slice (c : Fin n) (col : ℕ) :
    colPoly3 C₀ numAt cl cls wt r fp ch 2 c.val col =
      (slicePolys (circCh C₀ numAt cls ⟨ch.beta, ch.gamma, ch.alpha, 0⟩)
        (witAtE wt ch.beta ch.gamma).1 (witAtE wt ch.beta ch.gamma).2 r.1 c).getD col 0 := by
  simp [colPoly3, colPolys3, colPolys, c.isLt]

theorem colPoly3_mask (col : ℕ) :
    colPoly3 C₀ numAt cl cls wt r fp ch 1 n col = (maskPolys C₀ r.1).getD col 0 := by
  simp [colPoly3, colPolys3, colPolys]

theorem colPoly3_rand (col : ℕ) :
    colPoly3 C₀ numAt cl cls wt r fp ch 2 n col = (randPolys C₀ r.2).getD col 0 := by
  simp [colPoly3, colPolys3, colPolys]

end Cols

/-! ## The match of a layer -/

section Match

variable {n : ℕ} {w S : Fin n → ℕ} {P R WR kOpen mw mo nR : ℕ}

/-- The roll-ins of the model at layer `h`: level `h`, plus the randomizer at `h = 0`. -/
theorem rollAt_topOf (pub : SinglePublic) (C₀ : HCircuitPer GoldilocksField Fp3Model 3 n w S P R)
    (numAt : Fp3Model → Fp3Model → Fp3Model → Fp3Model → NumFam n w P)
    (L : DecodeZkPer.Layout n w S P R) (wt : WitBG n w P) (r : Rand C₀ WR)
    (x : Rec kOpen mw mo nR pub.sys.fri.numQueries (pubLogMaxHeight pub)) (h : Fin (R + 1)) :
    rollAt (topOf pub C₀ numAt L wt r x).2 (topOf pub C₀ numAt L wt r x).1 h.val =
      realW (circOf C₀ (numOfRec numAt) x) (decOf (WR := WR) C₀ numAt L x) (wt x.beta x.gamma).1
          (wt x.beta x.gamma).2 r.1 h +
        if h = 0 then rDeep (decOf (WR := WR) C₀ numAt L x).ζ (decOf (WR := WR) C₀ numAt L x).cR
          r.2 else 0 := by
  unfold rollAt topOf
  by_cases hh : h = 0
  · subst hh
    simp
  · have hv : h.val ≠ 0 := fun e => hh (Fin.ext e)
    have e : ∀ k : Fin R, k.val + 1 = h.val → k.succ = h := fun k hk => Fin.ext (by simp [hk])
    rw [ite_eq_right hv, dite_eq_left (by omega), ite_eq_right hh, add_zero]
    dsimp only
    exact congrArg (fun k => realW (circOf C₀ (numOfRec numAt) x) (decOf (WR := WR) C₀ numAt L x)
      (wt x.beta x.gamma).1 (wt x.beta x.gamma).2 r.1 k) (e ⟨h.val - 1, by omega⟩ (by simp; omega))

variable (pk : ProvingKey) (C₀ : HCircuitPer GoldilocksField Fp3Model 3 n w S P R)
  (numAt : Fp3Model → Fp3Model → Fp3Model → Fp3Model → NumFam n w P)
  (cl : (c : Fin n) → ColLayout (w c)) (pre : StarkChal → Array (Array (Array Ext)))
  (L : DecodeZkPer.Layout n w S P R) (fp : ℕ → List GoldilocksField[X])
  (claimsOf : WitBG n w P → ByteZk.Claims) (wt : WitBG n w P) (r : Rand C₀ WR) (c : RunChal)

private theorem lvlPolyIf_ne3_sum (Pc : ℕ → ℕ → ℕ → GoldilocksField[X]) (sched : TensorSchedule Ext)
    (pts : Array Ext) (ops : List OpeningRef) :
    lvlPolyIf (· ≠ 3) Pc sched pts ops = ∑ x ∈ vT ops,
      C (DecodeZk.decWeight (tcOf sched) x.1 x.2) *
        deepQuot (Pc (ops.getD x.1 noRef).batch (ops.getD x.1 noRef).matrix x.2)
          (GoldilocksExt3.toModel (pts.getD (ops.getD x.1 noRef).pointIdx 0)) :=
  WholeProof.lvlPolyIf_ne3_eq Pc sched pts ops

/-- **The match of layer `h`**: the part of the first three batches of the level polynomial of
round `h`, at the reference groups and points, is level `h` of the model. -/
theorem levelW_layer (hmain : MainFixed cl wt)
    (hmw : maxWidth (refShape (S := S) (P := P) (WR := WR) pk cl pre) ≤ mw)
    (hmo : maxOpeningsPerHeight pk.pub.sys.fri.logBlowup
      (refShape (S := S) (P := P) (WR := WR) pk cl pre) ≤ mo)
    (h : Fin (R + 1)) (hj : h.val ≤ (pubSchedule pk.pub).length)
    (hlay : LayMatch (WR := WR) pk C₀ cl pre L h) :
    lvlPolyIf (· ≠ 3) (colPoly3 C₀ numAt cl (claimsOf wt) wt r fp c.stark) c.sched
        (refPts (S := S) (P := P) (WR := WR) pk cl pre c.stark.zeta)
        (refOps (S := S) (P := P) (WR := WR) pk cl pre h) =
      rollAt (topOf pk.pub C₀ numAt L wt r
          (toCRec (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) pk (claimsOf wt) c)).2
        (topOf pk.pub C₀ numAt L wt r
          (toCRec (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) pk (claimsOf wt) c)).1
        h.val := by
  set x := toCRec (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) pk (claimsOf wt) c with hx
  have hcov := coverB_of_max (· != 3) pk.pub.sys.fri.logBlowup (pubLogMaxHeight pk.pub)
    (pubSchedule pk.pub) _ hmw hmo
  rw [rollAt_topOf]
  unfold realW
  rw [rDeep_eq_sum, witW_add_eq (Rp := fun i => polyOfFin (r.2 i)),
    lvlPolyIf_ne3_sum]
  symm
  refine sum_reindex _ _ _ (tmAddr L) (fun t => tmOn C₀ h t)
    (fun t ht => by
      unfold tmVal
      split_ifs with hon
      · exact False.elim (ht hon)
      · rfl)
    (fun t ht => hlay.mem t ht) (fun t t' ht ht' => hlay.inj t t' ht ht') hlay.surj ?_
  rintro t hon
  have hT := hlay.mem t hon
  simp only [vT, Finset.mem_sigma, Finset.mem_filter, Finset.mem_range] at hT
  obtain ⟨⟨hk, hb3⟩, hcol⟩ := hT
  obtain ⟨hmo', hmw'⟩ := cover_of_coverB hcov hj (mem_zipIdx_getD hk)
    (by simpa using hb3)
  have hw : x.weight (tmAddr (WR := WR) L t).1 (tmAddr (WR := WR) L t).2 =
      DecodeZk.decWeight (tcOf c.sched) (tmAddr (WR := WR) L t).1 (tmAddr (WR := WR) L t).2 :=
    weight_toRec' _ _ hmo' (lt_of_lt_of_le hcol hmw')
  unfold tmVal
  split_ifs with hon'
  swap
  · exact False.elim (hon' hon)
  rcases t with ⟨⟨cc, i⟩, b⟩ | ⟨cc, sk⟩ | pj | i
  · obtain ⟨hmat, hbat, hpt⟩ := hlay.col cc i b hon
    simp only [opAt, ptAt] at hmat hbat hpt
    have hpoly : colPoly3 C₀ numAt cl (claimsOf wt) wt r fp c.stark
        ((refOps (S := S) (P := P) (WR := WR) pk cl pre h).getD
          (tmAddr (WR := WR) L (.inl (⟨cc, i⟩, b))).1 noRef).batch
        ((refOps (S := S) (P := P) (WR := WR) pk cl pre h).getD
          (tmAddr (WR := WR) L (.inl (⟨cc, i⟩, b))).1 noRef).matrix
        (tmAddr (WR := WR) L (.inl (⟨cc, i⟩, b))).2 =
        xCols C₀ (wt x.beta x.gamma).1 r.1 cc i := by
      rw [hmat]
      rcases hbat with ⟨hb, hm⟩ | ⟨hb, hm⟩
      · rw [hb, colPoly3_main, mainPolys, getD_map_of_getElem? hm]
        simp only [xCols, cols]
        rw [hmain x.beta x.gamma cc i (List.mem_of_getElem? hm)]
      · rw [hb, colPoly3_look, lookPolys, getD_map_of_getElem? hm]
        rfl
    rw [hpoly, hpt c.stark.zeta, ← hw]
    cases b
    · rfl
    · rfl
  · obtain ⟨hb, hmat, hcS, hpt⟩ := hlay.slice cc sk hon
    simp only [opAt, ptAt] at hb hmat hpt
    simp only [tmAddr] at hw ⊢
    have hpoly : colPoly3 C₀ numAt cl (claimsOf wt) wt r fp c.stark
        ((refOps (S := S) (P := P) (WR := WR) pk cl pre h).getD (L.oS cc sk) noRef).batch
        ((refOps (S := S) (P := P) (WR := WR) pk cl pre h).getD (L.oS cc sk) noRef).matrix
        (L.cS cc sk) =
        xSlices (circOf C₀ (numOfRec numAt) x) (wt x.beta x.gamma).1 (wt x.beta x.gamma).2
          r.1 cc sk := by
      rw [hb, hmat, colPoly3_slice, hcS]
      simp only [slicePolys]
      rw [getD_flat3]
      rfl
    rw [hpoly, hpt c.stark.zeta, ← hw]
    rfl
  · obtain ⟨hb, hmat, hcM, hpt⟩ := hlay.mask pj hon
    simp only [opAt, ptAt] at hb hmat hpt
    simp only [tmAddr] at hw ⊢
    have hpoly : colPoly3 C₀ numAt cl (claimsOf wt) wt r fp c.stark
        ((refOps (S := S) (P := P) (WR := WR) pk cl pre h).getD (L.oM pj) noRef).batch
        ((refOps (S := S) (P := P) (WR := WR) pk cl pre h).getD (L.oM pj) noRef).matrix
        (L.cM pj) = xMasks (C := C₀) r.1 pj.1 pj.2 := by
      rw [hb, hmat, colPoly3_mask, hcM, maskPolys, getD_flat3]
    rw [hpoly, hpt c.stark.zeta, ← hw]
    rfl
  · obtain ⟨hb, hmat, hpt⟩ := hlay.rand hon
    simp only [opAt, ptAt] at hb hmat hpt
    simp only [tmAddr] at hw ⊢
    have hpoly : colPoly3 C₀ numAt cl (claimsOf wt) wt r fp c.stark
        ((refOps (S := S) (P := P) (WR := WR) pk cl pre h).getD L.oR noRef).batch
        ((refOps (S := S) (P := P) (WR := WR) pk cl pre h).getD L.oR noRef).matrix
        i.val = polyOfFin (r.2 i) := by
      rw [hb, hmat, colPoly3_rand, randPolys,
        getD_map_of_getElem? (by simp : (List.finRange WR)[i.val]? = some i)]
    rw [hpoly, hpt c.stark.zeta, ← hw]
    rfl

end Match

/-! ## Nothing of the first three batches past the last layer -/

section Past

variable {n : ℕ} {w S : Fin n → ℕ} {P R WR : ℕ} (pk : ProvingKey)
  (cl : (c : Fin n) → ColLayout (w c)) (pre : StarkChal → Array (Array (Array Ext)))

/-- **No term of the first three batches past round `rOf pk`**, from the layers at rounds and
`inAtLayersB`. -/
theorem noInputPast (hB : layersAtRoundsB pk.pub = true)
    (hin : ZkInputLevels.inAtLayersB pk.pub.sys pk.pub.active pk.pub.logDegrees = true)
    (hr : 1 ≤ (pubSchedule pk.pub).length) (hpos : ∀ a ∈ pubSchedule pk.pub, 0 < a) {j : ℕ}
    (hj : j ≤ (pubSchedule pk.pub).length) (hRj : rOf pk < j) {y : Σ _ : ℕ, ℕ}
    (hy : y ∈ vT (refOps (S := S) (P := P) (WR := WR) pk cl pre j)) : False := by
  simp only [vT, Finset.mem_sigma, Finset.mem_filter, Finset.mem_range] at hy
  obtain ⟨⟨hk, hb⟩, -⟩ := hy
  obtain ⟨⟨d, hd, hod⟩, hlev⟩ := mem_refOps pk cl pre (getD_mem hk)
  have hbl : ((refOps (S := S) (P := P) (WR := WR) pk cl pre j).getD y.1 noRef).batch <
      (pubLogDegrees pk.pub).length := by
    by_contra hge
    rw [List.getD_eq_default _ _ (by omega)] at hd
    simp at hd
  have hin' : (List.range (pubLogDegrees pk.pub).length).all (fun b =>
      b == 3 || ((pubLogDegrees pk.pub).getD b []).all fun d =>
        (pubLayers pk.pub).any fun l => l + 1 == d) = true := hin
  have h1 := List.all_eq_true.mp hin' _ (List.mem_range.mpr hbl)
  simp only [Bool.or_eq_true, beq_iff_eq] at h1
  rcases h1 with h3 | hall
  · exact hb h3
  obtain ⟨l, hl, hld⟩ := List.any_eq_true.mp (List.all_eq_true.mp hall d hd)
  rw [beq_iff_eq] at hld
  have := le_rOf_of_layer pk hB hr hpos hj hlev hl (by omega)
  omega

theorem fixWithin_mono {R' : ℕ} (h : FixWithin (S := S) (P := P) (WR := WR) pk cl pre R')
    (hR : R' ≤ R) : FixWithin (S := S) (P := P) (WR := WR) pk cl pre R :=
  fun j hj hRj => h j hj (by omega)

end Past

/-! ## The level match -/

section Level

variable {n : ℕ} {w S : Fin n → ℕ} {P R WR kOpen mw mo nR : ℕ}
  (pk : ProvingKey) (C₀ : HCircuitPer GoldilocksField Fp3Model 3 n w S P R)
  (numAt : Fp3Model → Fp3Model → Fp3Model → Fp3Model → NumFam n w P)
  (cl : (c : Fin n) → ColLayout (w c)) (pre : StarkChal → Array (Array (Array Ext)))
  (L : DecodeZkPer.Layout n w S P R) (fp : ℕ → List GoldilocksField[X])
  (claimsOf : WitBG n w P → ByteZk.Claims) (wt : WitBG n w P) (r : Rand C₀ WR) (c : RunChal)

/-- **The hypothesis `hw` of `levelMatch3_of`**: from the layout of the terms of every layer
(`LayMatch`), main columns that do not read the lookup challenges, record bounds at least the
widest matrix and the most opening groups of a height, the layers at rounds and `inAtLayersB`,
for `R ≥ rOf pk`. -/
theorem levelW_of (hpre : PreFixed pre) (hmain : MainFixed cl wt)
    (hmw : maxWidth (refShape (S := S) (P := P) (WR := WR) pk cl pre) ≤ mw)
    (hmo : maxOpeningsPerHeight pk.pub.sys.fri.logBlowup
      (refShape (S := S) (P := P) (WR := WR) pk cl pre) ≤ mo)
    (hlay : ∀ h : Fin (R + 1), LayMatch (WR := WR) pk C₀ cl pre L h)
    (hB : layersAtRoundsB pk.pub = true)
    (hin : ZkInputLevels.inAtLayersB pk.pub.sys pk.pub.active pk.pub.logDegrees = true)
    (hr : 1 ≤ (pubSchedule pk.pub).length) (hpos : ∀ a ∈ pubSchedule pk.pub, 0 < a)
    (hRr : rOf pk ≤ R) :
    ∀ j ≤ (pubSchedule pk.pub).length,
      lvlPolyIf (· ≠ 3) (colPoly3 C₀ numAt cl (claimsOf wt) wt r fp c.stark) c.sched
          (claimPoints (hcls C₀ numAt cl (claimsOf wt) wt r pk pre c))
          (hops pk C₀ numAt cl pre claimsOf wt r c j) =
        rollAt (topOf pk.pub C₀ numAt L wt r
            (toCRec (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) pk (claimsOf wt) c)).2
          (topOf pk.pub C₀ numAt L wt r
            (toCRec (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) pk (claimsOf wt) c)).1 j := by
  intro j hj
  unfold hops
  rw [claimShape_hcls_ref pk C₀ numAt cl pre claimsOf wt r c hpre,
    claimPoints_hcls_ref pk C₀ numAt cl pre claimsOf wt r c hpre]
  by_cases hjR : j ≤ R
  · exact levelW_layer pk C₀ numAt cl pre L fp claimsOf wt r c hmain hmw hmo ⟨j, by omega⟩ hj
      (hlay _)
  · rw [lvlPolyIf_ne3_sum, Finset.sum_eq_zero fun y hy =>
      (noInputPast pk cl pre hB hin hr hpos hj (by omega) hy).elim]
    unfold rollAt
    rw [ite_eq_right (show j ≠ 0 by omega), dite_eq_right (show ¬ j - 1 < R by omega)]

/-- **`LevelMatch3` for the public addition `fixDeep`**: `hw` from `levelW_of`, `hf` from
`fixMatch` with `FixCover` from `fixCoverB_of_max` and `FixWithin` from `fixAtLayersB`. -/
theorem levelMatch3_fixDeep (hpre : PreFixed pre) (hmain : MainFixed cl wt)
    (hmw : maxWidth (refShape (S := S) (P := P) (WR := WR) pk cl pre) ≤ mw)
    (hmo : maxOpeningsPerHeight pk.pub.sys.fri.logBlowup
      (refShape (S := S) (P := P) (WR := WR) pk cl pre) ≤ mo)
    (hlay : ∀ h : Fin (R + 1), LayMatch (WR := WR) pk C₀ cl pre L h)
    (hB : layersAtRoundsB pk.pub = true)
    (hin : ZkInputLevels.inAtLayersB pk.pub.sys pk.pub.active pk.pub.logDegrees = true)
    (hfl : ZkFixedLevels.fixAtLayersB pk.pub.sys pk.pub.active pk.pub.logDegrees = true)
    (hr : 1 ≤ (pubSchedule pk.pub).length) (hpos : ∀ a ∈ pubSchedule pk.pub, 0 < a)
    (hRr : rOf pk ≤ R) :
    LevelMatch3 (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) pk C₀ numAt cl pre L
      (fixDeep (S := S) (P := P) (WR := WR) pk cl pre fp) fp claimsOf wt r c :=
  levelMatch3_of pk C₀ numAt cl pre L _ fp claimsOf wt r c
    (levelW_of pk C₀ numAt cl pre L fp claimsOf wt r c hpre hmain hmw hmo hlay hB hin hr hpos
      hRr)
    (fixMatch pk C₀ numAt cl pre fp claimsOf wt r c hpre
      (fixCover_of pk cl pre (fixCoverB_of_max _ _ _ _ hmw hmo))
      (fixWithin_mono pk cl pre (fixWithin_of pk cl pre hB hfl hr hpos) hRr))

end Level

end Cryptix.CertiFRI.Zk.WholeProofPer

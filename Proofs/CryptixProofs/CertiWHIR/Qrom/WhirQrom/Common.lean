import CryptixProofs.CertiWHIR.Qrom.WhirVerifierQrom

/-!
# Shared WHIR QROM Definitions & Algebraic/Chain Helpers

Shared committed-opening definitions (`proofRoot0`, `ExistsValidWhirOpeningTransparent`,
`ExistsValidWhirOpeningZk`) and helper lemmas shared across the parallel 4-round
(`FourRound`), generalized `R`-round (`GenRRound`), and weighted ZK (`WithWeight`)
QROM-128 soundness modules.
-/

namespace Cryptix.CertiWHIR.Qrom

open Polynomial Finset Cryptix.CertiFRI Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.P3
  Cryptix.CertiFRI.P3.V7 Cryptix.CertiFRI.P3.GoldilocksExt5 Cryptix.CertiFRI.Qrom
  Cryptix.CertiWHIR Cryptix.CertiWHIR.Multilinear Cryptix.CertiWHIR.WhirMCA
  Cryptix.CertiWHIR.Exec.Refines
open scoped BigOperators

/-! ## Committed Opening Definitions -/

/-- Deterministically extract `root0` from bytes `[4..68)` of `proof`. -/
def proofRoot0 (proof : ByteArray) : Option Digest64 :=
  (TwoCursor.mk proof 4 proof.size).readFrontDigest64.map Prod.snd

/-- **Valid Committed Transparent Opening in `D`:**
there exist `C = 20` degree-`< rc0.cert.d` polynomials `v_0, ..., v_{19}` agreeing with
`dbExtractTransCols D p root0` on `B ⊆ D₀` (`|B| ≥ rc0.cert.thrLo`) whose multilinear evaluations
at `evalPointArr` equal `targetsArr` for EVERY column `c < 20`! -/
def ExistsValidWhirOpeningTransparent (D : WhirQromX → Option WhirQromY)
    (p : WhirParams) (rc0 : WhirMCA.WhirRoundCert)
    (evalPointArr targetsArr : Array GoldilocksExt5) (root0 : Digest64) : Prop :=
  ∃ v : Fin 20 → Fp5Model[X],
    (∀ c : Fin 20, (v c).degree < rc0.cert.d) ∧
    (∃ B ⊆ cosetDom0 (p.roundDomain 0) (p.roundLeaves 0),
      rc0.cert.thrLo ≤ B.card ∧
      ∀ c : Fin 20, ∀ x ∈ B, dbExtractTransCols D p root0 c x = (v c).eval x) ∧
    (∀ c : Fin 20,
      Multilinear.mleEval (polyTable p.logNumRows (v c))
        (arrayToFinExt5 p.logNumRows evalPointArr) =
      GoldilocksExt5.toModel targetsArr[c.val]!)

/-- **Valid Committed MSB-Blinded ZK Opening in `D`:**
there exist `C = 20` degree-`< rc0.cert.d` MSB-extended polynomials `v_0, ..., v_{19}` agreeing
with `dbExtractZkCols D p root0` on `B ⊆ D₀` (`|B| ≥ rc0.cert.thrLo`) whose multilinear
evaluations at `extPoint = evalPointArr ++ [0]` equal `targetsArr` for EVERY column `c < 20`! -/
def ExistsValidWhirOpeningZk (D : WhirQromX → Option WhirQromY)
    (p : WhirParams) (rc0 : WhirMCA.WhirRoundCert)
    (evalPointArr targetsArr : Array GoldilocksExt5) (root0 : Digest64) : Prop :=
  ∃ v : Fin 20 → Fp5Model[X],
    (∀ c : Fin 20, (v c).degree < rc0.cert.d) ∧
    (∃ B ⊆ cosetDom0 (p.zkExtParams.roundDomain 0) (p.zkExtParams.roundLeaves 0),
      rc0.cert.thrLo ≤ B.card ∧
      ∀ c : Fin 20, ∀ x ∈ B, dbExtractZkCols D p root0 c x = (v c).eval x) ∧
    (∀ c : Fin 20,
      Multilinear.mleEval (polyTable (p.logNumRows + 1) (v c))
        (fun i : Fin (p.logNumRows + 1) =>
          if i.val < p.logNumRows then GoldilocksExt5.toModel evalPointArr[i.val]! else 0) =
      GoldilocksExt5.toModel targetsArr[c.val]!)

/-! ## Shared Multilinear, Array, and Glued-Weight Helpers -/

theorem mleEval_foldFirst3 {m : ℕ} (a0 a1 a2 : Fp5Model)
    (w : (Fin (m + 3) → Bool) → Fp5Model) (s : Fin m → Fp5Model) :
    Multilinear.mleEval (foldFirst a2 (foldFirst a1 (foldFirst a0 w))) s =
      Multilinear.mleEval w (Fin.cons a0 (Fin.cons a1 (Fin.cons a2 s))) := by
  rw [mleEval_foldFirst, mleEval_foldFirst, mleEval_foldFirst]

theorem fin_sum_append_arr {α : Type*} (a b : Array α) (f : α → Fp5Model) :
    (∑ i : Fin (a ++ b).size, f (a ++ b)[i.val]) =
      (∑ i : Fin a.size, f a[i.val]) + (∑ i : Fin b.size, f b[i.val]) := by
  rw [← Equiv.sum_comp (finCongr (Array.size_append).symm), Fin.sum_univ_add]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => ?_) (Finset.sum_congr rfl fun j _ => ?_)
  · simp only [finCongr_apply, Fin.val_cast, Fin.val_castAdd, Array.getElem_append_left i.isLt]
  · simp only [finCongr_apply, Fin.val_cast, Fin.val_natAdd,
      Array.getElem_append_right (Nat.le_add_right a.size j.val), Nat.add_sub_cancel_left]

theorem arr_getElem!_append_left {α : Type*} [Inhabited α] (a b : Array α) {i : ℕ}
    (h : i < a.size) : (a ++ b)[i]! = a[i]! := by
  rw [getElem!_pos (a ++ b) i (by simp; omega), getElem!_pos a i h, Array.getElem_append_left h]

theorem arr_getElem!_append_right {α : Type*} [Inhabited α] (a b : Array α) {i : ℕ}
    (h1 : a.size ≤ i) (h2 : i < a.size + b.size) : (a ++ b)[i]! = b[i - a.size]! := by
  rw [getElem!_pos (a ++ b) i (by simp; omega), getElem!_pos b (i - a.size) (by omega),
    Array.getElem_append_right h1]

theorem univW_extract_eq (fullPoint : Array GoldilocksExt5) (off m : ℕ)
    (h : off + m = fullPoint.size) (z : GoldilocksExt5) :
    GoldilocksExt5.toModel (Cryptix.CertiWHIR.univariateWeightEval z (fullPoint.extract off fullPoint.size)) =
      ∏ j : Fin m,
        ((1 - GoldilocksExt5.toModel fullPoint[off + j.val]!) +
          GoldilocksExt5.toModel fullPoint[off + j.val]! * (GoldilocksExt5.toModel z) ^ (2 ^ j.val)) := by
  rw [univariateWeightEval_refines]
  have hsz : (fullPoint.extract off fullPoint.size).size = m := by
    rw [Array.size_extract]; omega
  rw [← Equiv.prod_comp (finCongr hsz.symm)]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp only [finCongr_apply, Fin.val_cast, Array.getElem_extract,
    getElem!_pos fullPoint (off + j.val) (by omega)]

theorem gluedRound_sum_eq {H : WhirHashOracle} {p : WhirParams} {r : ℕ}
    {curIn : TwoCursor} {chIn : V7Challenger} {claimIn : GoldilocksExt5}
    {rootIn : Digest64} {batchGamma : GoldilocksExt5} {zookRhoOpt : Option GoldilocksExt5}
    {qCount foldStart m : ℕ}
    (rd : WhirInterRoundData H p r curIn chIn claimIn rootIn batchGamma zookRhoOpt qCount foldStart)
    (fullPoint : Array GoldilocksExt5) (hsz : foldStart + m = fullPoint.size)
    (ho2 : rd.nextOod.size = 2) (hfq : rd.foldedQueries.size = qCount)
    (qPts : Fin qCount → Fp5Model)
    (hqPts : ∀ j : Fin qCount, qPts j = GoldilocksExt5.toModel (rd.foldedQueries[j.val]!).1) :
    (∑ i : Fin rd.gluedAdded.size,
      GoldilocksExt5.toModel rd.gluedAdded[i.val].scalar *
        GoldilocksExt5.toModel (Cryptix.CertiWHIR.univariateWeightEval rd.gluedAdded[i.val].point
          (fullPoint.extract rd.gluedAdded[i.val].foldStart fullPoint.size))) =
    GoldilocksExt5.toModel rd.shiftRand *
      (∏ j : Fin m, (((1 : Fp5Model) - GoldilocksExt5.toModel fullPoint[foldStart + j.val]!) +
        GoldilocksExt5.toModel fullPoint[foldStart + j.val]! *
          (GoldilocksExt5.toModel (rd.nextOod[0]!).1) ^ (2 ^ j.val))) +
    (GoldilocksExt5.toModel rd.shiftRand) ^ 2 *
      (∏ j : Fin m, (((1 : Fp5Model) - GoldilocksExt5.toModel fullPoint[foldStart + j.val]!) +
        GoldilocksExt5.toModel fullPoint[foldStart + j.val]! *
          (GoldilocksExt5.toModel (rd.nextOod[1]!).1) ^ (2 ^ j.val))) +
    ∑ i : Fin qCount, (GoldilocksExt5.toModel rd.shiftRand) ^ (3 + i.val) *
      (∏ j : Fin m, (((1 : Fp5Model) - GoldilocksExt5.toModel fullPoint[foldStart + j.val]!) +
        GoldilocksExt5.toModel fullPoint[foldStart + j.val]! * (qPts i) ^ (2 ^ j.val))) := by
  have hglSz : rd.gluedAdded.size = 2 + qCount := by rw [rd.hglSz, ho2, hfq]
  have hpows := powersExt5_refines rd.shiftRand (rd.nextOod.size + rd.foldedQueries.size + 1)
  rw [← Equiv.sum_comp (finCongr hglSz.symm), Fin.sum_univ_add, Fin.sum_univ_two]
  have hO : ∀ t : Fin 2,
      GoldilocksExt5.toModel (rd.gluedAdded[t.val]'(by omega)).scalar =
        (GoldilocksExt5.toModel rd.shiftRand) ^ (1 + t.val) ∧
      (rd.gluedAdded[t.val]'(by omega)).foldStart = foldStart ∧
      (rd.gluedAdded[t.val]'(by omega)).point = (rd.nextOod[t.val]!).1 := fun t => by
    have h1 := rd.hglOod t.val (by omega)
    have hlt : 1 + t.val < (powersExt5 rd.shiftRand (rd.nextOod.size + rd.foldedQueries.size + 1)).size := by
      rw [hpows.1]; omega
    rw [h1]
    exact ⟨by rw [getElem!_pos _ (1 + t.val) hlt, hpows.2 (1 + t.val) hlt], rfl,
      (congrArg Prod.fst (getElem!_pos rd.nextOod t.val (by omega))).symm⟩
  have hO0 := hO 0; have hO1 := hO 1
  simp only [Fin.val_zero, Fin.val_one] at hO0 hO1
  simp only [finCongr_apply, Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd, Fin.val_zero, Fin.val_one]
  rw [hO0.1, hO0.2.1, hO0.2.2, hO1.1, hO1.2.1, hO1.2.2,
    univW_extract_eq fullPoint foldStart m hsz, univW_extract_eq fullPoint foldStart m hsz]
  simp only [add_zero, pow_one]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => ?_)
  have hgi := rd.hglQ i.val (by omega)
  have hidx : rd.gluedAdded[2 + i.val]'(by omega) =
      rd.gluedAdded[rd.nextOod.size + i.val]'(by omega) := by congr 1; omega
  rw [hidx, hgi]; dsimp only
  have hlt : 1 + rd.nextOod.size + i.val <
      (powersExt5 rd.shiftRand (rd.nextOod.size + rd.foldedQueries.size + 1)).size := by
    rw [hpows.1]; omega
  rw [getElem!_pos _ (1 + rd.nextOod.size + i.val) hlt, hpows.2 _ hlt, ho2,
    univW_extract_eq fullPoint foldStart m hsz, hqPts i,
    getElem!_pos rd.foldedQueries i.val (by omega)]

/-! ## Shared Generalized `R`-Round Helpers -/

theorem d0_le_thrLo_gen {ctx : WhirQromGenCtx} (hctx : ctx.OK) :
    (ctx.rcAt 0).cert.d ≤ (ctx.rcAt 0).cert.thrLo := by
  have h1 := hctx.step0Ok259.1.1.D_lt
  have h3 : 1 ≤ 2 ^ (ctx.rcAt 0).cert.κ := Nat.one_le_two_pow
  unfold WhirMCA.WhirCert.D at h1
  unfold WhirMCA.WhirCert.d
  omega

theorem isWhirAbsSqzRoundFor_num {R n : ℕ} (hR : 2 ≤ R) (h1 : 1 ≤ n) (h6 : n ≤ 6) :
    isWhirAbsSqzRoundFor R n.toUInt64 = true := by
  have htn : n.toUInt64.toNat = n := by simp [Nat.toUInt64]; omega
  unfold isWhirAbsSqzRoundFor
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, htn]
  rcases (show n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl
  · left; left; left; omega
  · left; left; left; omega
  · left; left; right; exact ⟨⟨by omega, by omega⟩, by omega⟩
  · left; left; right; exact ⟨⟨by omega, by omega⟩, by omega⟩
  · left; left; right; exact ⟨⟨by omega, by omega⟩, by omega⟩
  · left; left; right; exact ⟨⟨by omega, by omega⟩, by omega⟩

theorem isWhirPowRoundFor_eight {R : ℕ} (hR : 2 ≤ R) :
    isWhirPowRoundFor R 8 = true := by
  unfold isWhirPowRoundFor
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  right; refine ⟨⟨by decide, ?_⟩, by decide⟩
  change 8 < 6 * R; omega

theorem whirInterChain_exists_suffix {H : WhirHashOracle} {p : WhirParams}
    {bg : GoldilocksExt5} {zOpt : Option GoldilocksExt5} {qAt : ℕ → ℕ}
    {r rem : ℕ} {c0 cE : TwoCursor} {ch0 chE : V7Challenger} {cl0 clE : GoldilocksExt5}
    {r0 rE : Digest64} {f0 fE : Array GoldilocksExt5} {g0 gE : Array GluedClaim}
    (chain : WhirInterChain H p bg zOpt qAt r rem c0 ch0 cl0 r0 f0 g0 cE chE clE rE fE gE) :
    ∃ fTail gTail, fE = f0 ++ fTail ∧ gE = g0 ++ gTail := by
  induction chain with
  | nil => exact ⟨#[], #[], by simp, by simp⟩
  | cons rd rest ih =>
    obtain ⟨fT, gT, hf, hg⟩ := ih
    exact ⟨rd.roundAlphas ++ fT, rd.gluedAdded ++ gT,
      by rw [hf, Array.append_assoc], by rw [hg, Array.append_assoc]⟩

theorem arr_getElem!_suf_cons3 (fullPoint : Array GoldilocksExt5) (off m : ℕ) :
    let suf (o k : ℕ) : Fin k → Fp5Model := fun i => GoldilocksExt5.toModel fullPoint[o + i.val]!
    Fin.cons (GoldilocksExt5.toModel fullPoint[off]!)
      (Fin.cons (GoldilocksExt5.toModel fullPoint[off + 1]!)
        (Fin.cons (GoldilocksExt5.toModel fullPoint[off + 2]!) (suf (off + 3) m))) =
    suf off (m + 3) := by
  intro suf; funext i
  refine Fin.cases (by simp [suf]) (fun i1 => ?_) i
  refine Fin.cases (by simp [suf]) (fun i2 => ?_) i1
  refine Fin.cases (by simp only [Fin.cons_succ, Fin.cons_zero, suf, Fin.val_succ, Fin.val_zero]) (fun i3 => ?_) i2
  simp only [Fin.cons_succ, suf, Fin.val_succ]; congr 2; omega

theorem gluedRound_sum_eq_at {H : WhirHashOracle} {p : WhirParams} {r : ℕ}
    {curIn : TwoCursor} {chIn : V7Challenger} {claimIn : GoldilocksExt5}
    {rootIn : Digest64} {batchGamma : GoldilocksExt5} {zookRhoOpt : Option GoldilocksExt5}
    {qCount foldStart o m : ℕ}
    (rd : WhirInterRoundData H p r curIn chIn claimIn rootIn batchGamma zookRhoOpt qCount foldStart)
    (ho : foldStart = o) (fullPoint : Array GoldilocksExt5) (hsz : o + m = fullPoint.size)
    (ho2 : rd.nextOod.size = 2) (hfq : rd.foldedQueries.size = qCount)
    (qPts : Fin qCount → Fp5Model)
    (hqPts : ∀ j : Fin qCount, qPts j = GoldilocksExt5.toModel (rd.foldedQueries[j.val]!).1) :
    (∑ i : Fin rd.gluedAdded.size,
      GoldilocksExt5.toModel rd.gluedAdded[i.val].scalar *
        GoldilocksExt5.toModel (Cryptix.CertiWHIR.univariateWeightEval rd.gluedAdded[i.val].point
          (fullPoint.extract rd.gluedAdded[i.val].foldStart fullPoint.size))) =
    GoldilocksExt5.toModel rd.shiftRand *
      (∏ j : Fin m, (((1 : Fp5Model) - GoldilocksExt5.toModel fullPoint[o + j.val]!) +
        GoldilocksExt5.toModel fullPoint[o + j.val]! *
          (GoldilocksExt5.toModel (rd.nextOod[0]!).1) ^ (2 ^ j.val))) +
    (GoldilocksExt5.toModel rd.shiftRand) ^ 2 *
      (∏ j : Fin m, (((1 : Fp5Model) - GoldilocksExt5.toModel fullPoint[o + j.val]!) +
        GoldilocksExt5.toModel fullPoint[o + j.val]! *
          (GoldilocksExt5.toModel (rd.nextOod[1]!).1) ^ (2 ^ j.val))) +
    ∑ i : Fin qCount,
      (GoldilocksExt5.toModel rd.shiftRand) ^ (3 + i.val) *
        (∏ j : Fin m, (((1 : Fp5Model) - GoldilocksExt5.toModel fullPoint[o + j.val]!) +
          GoldilocksExt5.toModel fullPoint[o + j.val]! * (qPts i) ^ (2 ^ j.val))) := by
  subst ho
  exact gluedRound_sum_eq rd fullPoint hsz ho2 hfq qPts hqPts

theorem peel_chain_head {H : WhirHashOracle} {p : WhirParams}
    {bg : GoldilocksExt5} {zOpt : Option GoldilocksExt5} {qAt : ℕ → ℕ}
    {R R' : ℕ} (hR' : R = R') (hR : 2 ≤ R') {c0 cM : TwoCursor} {ch0 chM : V7Challenger}
    {cl0 clM : GoldilocksExt5} {r0 rM : Digest64}
    {fM : Array GoldilocksExt5} {gM : Array GluedClaim}
    (chain : WhirInterChain H p bg zOpt qAt 0 (R - 1) c0 ch0 cl0 r0 #[] #[] cM chM clM rM fM gM) :
    ∀ {D : WhirQromX → Option WhirQromY} (hH : H = whirOracleOfDbFor R' D),
      InterChainKeysInDbGen R' D p bg zOpt qAt (hH ▸ chain) →
      ∃ (rd0 : WhirInterRoundData (whirOracleOfDbFor R' D) p 0 c0 ch0 cl0 r0 bg zOpt (qAt 0)
          ((#[] : Array GoldilocksExt5).size + p.foldingFactor))
        (rest : WhirInterChain (whirOracleOfDbFor R' D) p bg zOpt qAt 1 (R' - 2) rd0.c5 rd0.t6
          rd0.claimOut rd0.nextRoot (#[] ++ rd0.roundAlphas) (#[] ++ rd0.gluedAdded)
          cM chM clM rM fM gM),
        Nonempty (InterRoundKeysInDbGen R' D p 0 2 c0 ch0 cl0 r0 bg zOpt (qAt 0)
          ((#[] : Array GoldilocksExt5).size + p.foldingFactor) rd0) ∧
        Nonempty (InterChainKeysInDbGen R' D p bg zOpt qAt rest) := by
  subst hR'
  intro D hH kChain
  subst hH
  have hsub : R - 1 = (R - 2) + 1 := by omega
  generalize hrem : R - 1 = rem at chain kChain hsub
  cases kChain with
  | nil => omega
  | @cons _ rem' _ _ _ _ _ _ _ _ _ _ _ _ rd0 rest k0 kRest =>
    have hremEq : rem' = R - 2 := by omega
    subst hremEq
    exact ⟨rd0, rest, ⟨k0⟩, ⟨kRest⟩⟩

theorem mul_62_64_le_sq {Q Nv : ℕ} :
    (62 / 64 : ℝ) * (((Q + Nv : ℕ) : ℝ) / (2 : ℝ) ^ 128) ^ 2 ≤
      ((Q + Nv : ℝ) / (2 : ℝ) ^ 128) ^ 2 := by
  rw [Nat.cast_add]
  have hsq : (0 : ℝ) ≤ ((Q + Nv : ℝ) / (2 : ℝ) ^ 128) ^ 2 := sq_nonneg _
  generalize (2 : ℝ) ^ 128 = T at hsq ⊢
  linarith

theorem mul_62_64_lt_one {k N : ℕ} (hN : N ≤ 2 ^ k) :
    (62 / 64 : ℝ) * ((N : ℝ) / (2 : ℝ) ^ k) ^ 2 < (1 : ℝ) := by
  have hkpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hNr : (N : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast hN
  have hratio : (N : ℝ) / (2 : ℝ) ^ k ≤ 1 := (div_le_one hkpos).mpr hNr
  have hsq : ((N : ℝ) / (2 : ℝ) ^ k) ^ 2 ≤ 1 := by
    calc ((N : ℝ) / (2 : ℝ) ^ k) ^ 2 ≤ 1 ^ 2 :=
          pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) hkpos.le) hratio 2
      _ = 1 := one_pow 2
  linarith

/-! ## Shared Oracle Axiom Fence -/

/--
info: 'Cryptix.CertiWHIR.Qrom.whirOracleOfDb_queries_hit_db' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiWHIR.Qrom.whirOracleOfDb_queries_hit_db

end Cryptix.CertiWHIR.Qrom

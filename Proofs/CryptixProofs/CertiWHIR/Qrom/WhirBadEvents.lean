import CryptixProofs.CertiWHIR.Qrom.WhirDomain
import CryptixProofs.CertiWHIR.Exec.Hop4AirSound.ZkMask

/-!
# Algebraic Bad Events, Multilinear Weights & `FractionLE` Bounds (`P0-1.B`)

Pure algebraic half of the unified hash-only QROM soundness proof (importing only `WhirDomain`):
* `WhirQromCtx` and `WhirQromCtx.OK` (matching all 4 locked presets `v7-J`/`CDHZ25` × `transparent`/`zk`),
* `whirClaimSum`, `whirWeight0`, `sumcheckStepPoly`, `proverScPoly`,
* `fractionLE_poly_roots_union`, `fractionLE_colMcaBad_or_claim`, `fractionLE_combRandBad`,
  `fractionLE_scStepBad`, `fractionLE_subFold_and_sc`, `fractionLE_shiftBatchBad`,
* spare-margin arithmetic lemmas `≤ (15 / 16) / 2 ^ 261`.
-/

namespace Cryptix.CertiWHIR.Qrom

open Polynomial Finset Cryptix.CertiFRI Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.P3
  Cryptix.CertiFRI.P3.V7 Cryptix.CertiFRI.P3.GoldilocksExt5
  Cryptix.CertiWHIR Cryptix.CertiWHIR.Multilinear Cryptix.CertiWHIR.WhirMCA
  Cryptix.CertiWHIR.Exec.Refines
open scoped BigOperators

/-! ## 1. Context & Locked Geometry Requirements -/

/-- Convert an `Array GoldilocksExt5` to a fixed-length vector in `Fin n → Fp5Model`. -/
def arrayToFinExt5 (n : ℕ) (arr : Array GoldilocksExt5) : Fin n → Fp5Model :=
  fun i => GoldilocksExt5.toModel arr[i.val]!

/-- Parameters and public instance fixed for a unified hash-only 4-round WHIR QROM soundness game. -/
structure WhirQromCtx where
  p : WhirParams
  rc0 : WhirMCA.WhirRoundCert
  rc1 : WhirMCA.WhirRoundCert
  rc2 : WhirMCA.WhirRoundCert
  rc3 : WhirMCA.WhirRoundCert
  evalPointArr : Array GoldilocksExt5
  targetsArr : Array GoldilocksExt5

namespace WhirQromCtx

/-- Active WHIR parameter set executed by `verifyWhirCoreWith` (`p` in transparent, `p.zkExtParams` in ZK). -/
def pAct (ctx : WhirQromCtx) : WhirParams :=
  match ctx.p.mode with
  | .transparent => ctx.p
  | .zk => ctx.p.zkExtParams

/-- Round certificate indexed by `r : Fin 4` (`rc0, rc1, rc2, rc3`). -/
def rcAt (ctx : WhirQromCtx) : Fin 4 → WhirMCA.WhirRoundCert
  | ⟨0, _⟩ => ctx.rc0
  | ⟨1, _⟩ => ctx.rc1
  | ⟨2, _⟩ => ctx.rc2
  | ⟨3, _⟩ => ctx.rc3

/-- Active terminal polynomial log-length (`8` transparent, `9` ZK). -/
def fln (ctx : WhirQromCtx) : ℕ := ctx.pAct.logFinalPolyLen

/-- Number of hypercube variables after Round `3` (`fln`: `8` trans, `9` ZK). -/
def m4 (ctx : WhirQromCtx) : ℕ := ctx.fln
/-- Number of hypercube variables entering Round `3` (`fln + 3`: `11` trans, `12` ZK). -/
def m3 (ctx : WhirQromCtx) : ℕ := ctx.m4 + 3
/-- Number of hypercube variables entering Round `2` (`fln + 6`: `14` trans, `15` ZK). -/
def m2 (ctx : WhirQromCtx) : ℕ := ctx.m3 + 3
/-- Number of hypercube variables entering Round `1` (`fln + 9`: `17` trans, `18` ZK). -/
def m1 (ctx : WhirQromCtx) : ℕ := ctx.m2 + 3
/-- Number of hypercube variables entering Round `0` (`fln + 12`: `20` trans, `21` ZK). -/
def m0 (ctx : WhirQromCtx) : ℕ := ctx.m1 + 3

def logDomAt (ctx : WhirQromCtx) (r : Fin 4) : ℕ := ctx.pAct.roundDomain r.val
def logLeavesAt (ctx : WhirQromCtx) (r : Fin 4) : ℕ := ctx.pAct.roundLeaves r.val

def logDom0 (ctx : WhirQromCtx) : ℕ := ctx.pAct.roundDomain 0
def logLeaves0 (ctx : WhirQromCtx) : ℕ := ctx.pAct.roundLeaves 0
def logDom1 (ctx : WhirQromCtx) : ℕ := ctx.pAct.roundDomain 1
def logLeaves1 (ctx : WhirQromCtx) : ℕ := ctx.pAct.roundLeaves 1
def logDom2 (ctx : WhirQromCtx) : ℕ := ctx.pAct.roundDomain 2
def logLeaves2 (ctx : WhirQromCtx) : ℕ := ctx.pAct.roundLeaves 2
def logDom3 (ctx : WhirQromCtx) : ℕ := ctx.pAct.roundDomain 3
def logLeaves3 (ctx : WhirQromCtx) : ℕ := ctx.pAct.roundLeaves 3

/-- Active evaluation point in `Fin ctx.m0 → Fp5Model` (`evalPoint` in transparent, `evalPoint ++ [0]` in ZK). -/
def evalPt (ctx : WhirQromCtx) : Fin ctx.m0 → Fp5Model :=
  match ctx.p.mode with
  | .transparent => arrayToFinExt5 ctx.m0 ctx.evalPointArr
  | .zk => fun i =>
      if i.val < ctx.p.logNumRows then GoldilocksExt5.toModel ctx.evalPointArr[i.val]! else 0

/-- Public column evaluation targets in `Fin 20 → Fp5Model`. -/
def targets (ctx : WhirQromCtx) : Fin 20 → Fp5Model :=
  arrayToFinExt5 20 ctx.targetsArr

/-- Parameter and certificate consistency requirements satisfied by all 4 locked presets across ALL
4 rounds `0..3` and terminal sumcheck (`P0-1`). -/
structure OK (ctx : WhirQromCtx) : Prop where
  numCols20 : ctx.p.numCols = 20
  foldK3 : ctx.p.foldingFactor = 3
  ood2 : ctx.p.oodSamples = 2
  numRounds4 : ctx.p.numRounds = 4
  shapeOk : ctx.p.shapeValid = true
  flnPos : 1 ≤ ctx.fln
  flnLe9 : ctx.fln ≤ 9
  m0EqAct : ctx.m0 = ctx.pAct.logNumRows
  qEq : ∀ r : Fin 4, ctx.pAct.queries[r.val]? = some (ctx.rcAt r).numQueries
  qPos : ∀ r : Fin 4, 0 < (ctx.rcAt r).numQueries
  qBound : ∀ r : Fin 4, (ctx.rcAt r).numQueries + 60 ≤ 192
  qpowPos : ∀ r : Fin 4, 0 < (ctx.rcAt r).qpow
  qpowLt : ∀ r : Fin 4, (ctx.rcAt r).qpow < 64
  qpowEq : ∀ r : Fin 4, ctx.pAct.queryPowBits = (ctx.rcAt r).qpow
  domEq : ∀ r : Fin 4, ctx.logDomAt r = ctx.logLeavesAt r + 3
  domLe32 : ∀ r : Fin 4, ctx.logDomAt r ≤ 32
  nEq : ∀ r : Fin 4, (ctx.rcAt r).cert.n = 2 ^ ctx.logDomAt r
  d0Eq : ctx.rc0.cert.d = 2 ^ ctx.m0
  d1Eq : ctx.rc1.cert.d = 2 ^ ctx.m1
  d2Eq : ctx.rc2.cert.d = 2 ^ ctx.m2
  d3Eq : ctx.rc3.cert.d = 2 ^ ctx.m3
  κGe3 : ∀ r : Fin 4, 3 ≤ (ctx.rcAt r).cert.κ
  step0Ok : ctx.rc0.step0OK
  rcOk : ∀ r : Fin 4, (ctx.rcAt r).OK
  sub1Ok : ∀ r : Fin 4, (ctx.rcAt r).subFoldOK 1
  sub2Ok : ∀ r : Fin 4, (ctx.rcAt r).subFoldOK 2
  sub3Ok : ∀ r : Fin 4, (ctx.rcAt r).subFoldOK 3
  oodShiftOk : ∀ r : Fin 4, (ctx.rcAt r).oodShiftOK

theorem OK.m0_eq_trans {ctx : WhirQromCtx} (h : ctx.OK) (ht : ctx.p.mode = .transparent) :
    ctx.m0 = ctx.p.logNumRows := by
  have hm := h.m0EqAct; unfold pAct at hm; rw [ht] at hm; exact hm

theorem OK.m0_eq_zk {ctx : WhirQromCtx} (h : ctx.OK) (hz : ctx.p.mode = .zk) :
    ctx.m0 = ctx.p.logNumRows + 1 := by
  have hm := h.m0EqAct; unfold pAct at hm; rw [hz] at hm; exact hm

theorem OK.domAt_card {ctx : WhirQromCtx} (h : ctx.OK) (r : Fin 4) :
    (cosetDom0 (ctx.logDomAt r) (ctx.logLeavesAt r)).card = (ctx.rcAt r).cert.n := by
  rw [cosetDom0_card (h.domEq r) (h.domLe32 r), h.nEq r]

theorem OK.dom0_card {ctx : WhirQromCtx} (h : ctx.OK) :
    (cosetDom0 ctx.logDom0 ctx.logLeaves0).card = ctx.rc0.cert.n := h.domAt_card 0

theorem OK.dom1_card {ctx : WhirQromCtx} (h : ctx.OK) :
    (cosetDom0 ctx.logDom1 ctx.logLeaves1).card = ctx.rc1.cert.n := h.domAt_card 1

theorem OK.dom2_card {ctx : WhirQromCtx} (h : ctx.OK) :
    (cosetDom0 ctx.logDom2 ctx.logLeaves2).card = ctx.rc2.cert.n := h.domAt_card 2

theorem OK.dom3_card {ctx : WhirQromCtx} (h : ctx.OK) :
    (cosetDom0 ctx.logDom3 ctx.logLeaves3).card = ctx.rc3.cert.n := h.domAt_card 3

theorem OK.d0Div8 {ctx : WhirQromCtx} (h : ctx.OK) : ctx.rc0.cert.d = 8 * ctx.rc1.cert.d := by
  rw [h.d0Eq, h.d1Eq, m0, pow_add]; ring

theorem OK.d1Div8 {ctx : WhirQromCtx} (h : ctx.OK) : ctx.rc1.cert.d = 8 * ctx.rc2.cert.d := by
  rw [h.d1Eq, h.d2Eq, m1, pow_add]; ring

theorem OK.d2Div8 {ctx : WhirQromCtx} (h : ctx.OK) : ctx.rc2.cert.d = 8 * ctx.rc3.cert.d := by
  rw [h.d2Eq, h.d3Eq, m2, pow_add]; ring

theorem OK.d3Div8 {ctx : WhirQromCtx} (h : ctx.OK) : ctx.rc3.cert.d = 8 * 2 ^ ctx.m4 := by
  rw [h.d3Eq, m3, pow_add]; ring

end WhirQromCtx

/-! ## 2. Multilinear Weights, `polyTable` Tensor Evaluation & Sumcheck Step Polynomial -/

/-- Inner product `∑_{b ∈ {0,1}^m} w(b) * f(b)` over `Fp5Model`. -/
noncomputable def whirClaimSum {m : ℕ} (w f : (Fin m → Bool) → Fp5Model) : Fp5Model :=
  ∑ b : Fin m → Bool, w b * f b

/-- Round-0 combined multilinear weight for `evalPt`, `combRand`, and 2 base OOD points `(z0, z1)`:
`eq(b, evalPt) + combRand * z0^{natOfBits b} + combRand^2 * z1^{natOfBits b}`, matching
executable `eqEval` + `univariateWeightEval` (`#431` `powEval` fix)! -/
noncomputable def whirWeight0 {m : ℕ} (evalPt : Fin m → Fp5Model) (combRand z0 z1 : Fp5Model) :
    (Fin m → Bool) → Fp5Model :=
  fun b =>
    eqPoly (fun i => bitF (b i)) evalPt +
    combRand * tensorBasis b (tensorPoint z0) +
    combRand ^ 2 * tensorBasis b (tensorPoint z1)

private theorem natOfBits_surj (m : ℕ) :
    Function.Surjective (fun b : Fin m → Bool => (⟨natOfBits b, natOfBits_lt b⟩ : Fin (2 ^ m))) := by
  have hinj : Function.Injective
      (fun b : Fin m → Bool => (⟨natOfBits b, natOfBits_lt b⟩ : Fin (2 ^ m))) :=
    fun _ _ h => natOfBits_injective (congrArg Fin.val h)
  have hcard : Fintype.card (Fin m → Bool) = Fintype.card (Fin (2 ^ m)) := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Fintype.card_fin]
  exact ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, hcard⟩).2

private theorem polyOfHypercube_polyTable {m : ℕ} {P : Fp5Model[X]} (hP : P.degree < (2 ^ m : ℕ)) :
    polyOfHypercube (polyTable m P) = P := by
  rw [AddMonoidAlgebra.ext_iff]
  apply Finsupp.ext
  intro k
  unfold polyOfHypercube polyTable
  rw [finsetSum_coeff]
  simp_rw [coeff_C_mul_X_pow]
  by_cases hk : k < 2 ^ m
  · obtain ⟨b₀, hb₀'⟩ := natOfBits_surj m ⟨k, hk⟩
    have hb₀ : natOfBits b₀ = k := congrArg Fin.val hb₀'
    rw [Finset.sum_eq_single b₀]
    · simp [hb₀]
    · intro b _ hne
      have hneNat : k ≠ natOfBits b := fun hEq => hne (natOfBits_injective (hEq.symm.trans hb₀.symm))
      simp [hneNat]
    · intro h; exact absurd (Finset.mem_univ b₀) h
  · rw [Finset.sum_eq_zero]
    · exact ((Polynomial.degree_lt_iff_coeff_zero P (2 ^ m)).mp hP k (Nat.le_of_not_lt hk)).symm
    · intro b _
      have hlt : natOfBits b < 2 ^ m := natOfBits_lt b
      simp [show k ≠ natOfBits b by omega]

theorem eval_eq_tensorEval_polyTable {m : ℕ} {P : Fp5Model[X]} (hP : P.degree < (2 ^ m : ℕ))
    (z : Fp5Model) :
    P.eval z = tensorEval (polyTable m P) (tensorPoint z) := by
  conv_lhs => rw [← polyOfHypercube_polyTable hP]
  exact eval_eq_tensorEval_tensorPoint (polyTable m P) z

/-- Exact inner-product expansion of `whirClaimSum (whirWeight0 ...) (polyTable m P)`. -/
theorem whirClaimSum_whirWeight0 {m : ℕ} (evalPt : Fin m → Fp5Model)
    (combRand z0 z1 : Fp5Model) {P : Fp5Model[X]} (hP : P.degree < (2 ^ m : ℕ)) :
    whirClaimSum (whirWeight0 evalPt combRand z0 z1) (polyTable m P) =
      Multilinear.mleEval (polyTable m P) evalPt +
      combRand * P.eval z0 +
      combRand ^ 2 * P.eval z1 := by
  unfold whirClaimSum whirWeight0
  have hterm : ∀ b : Fin m → Bool,
      (eqPoly (fun i => bitF (b i)) evalPt +
        combRand * tensorBasis b (tensorPoint z0) +
        combRand ^ 2 * tensorBasis b (tensorPoint z1)) * polyTable m P b =
      polyTable m P b * eqPoly (fun i => bitF (b i)) evalPt +
      combRand * (polyTable m P b * tensorBasis b (tensorPoint z0)) +
      combRand ^ 2 * (polyTable m P b * tensorBasis b (tensorPoint z1)) :=
    fun b => by ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [eval_eq_tensorEval_polyTable hP z0, eval_eq_tensorEval_polyTable hP z1]
  rfl

/-- Shifted multilinear weight entering Round `r + 1` after gluing 2 OOD points `(z0, z1)` and
`q` folded query points `qPts` onto `wt3` with powers `sr, sr^2, sr^3, ...`. -/
noncomputable def whirWeightShift {m q : ℕ} (wt3 : (Fin m → Bool) → Fp5Model)
    (sr z0 z1 : Fp5Model) (qPts : Fin q → Fp5Model) : (Fin m → Bool) → Fp5Model :=
  fun b =>
    wt3 b +
    sr * tensorBasis b (tensorPoint z0) +
    sr ^ 2 * tensorBasis b (tensorPoint z1) +
    ∑ j : Fin q, sr ^ (3 + j.val) * tensorBasis b (tensorPoint (qPts j))

/-- Exact inner-product expansion of `whirClaimSum (whirWeightShift ...) (polyTable m P)`. -/
theorem whirClaimSum_whirWeightShift {m q : ℕ} (wt3 : (Fin m → Bool) → Fp5Model)
    (sr z0 z1 : Fp5Model) (qPts : Fin q → Fp5Model) {P : Fp5Model[X]}
    (hP : P.degree < (2 ^ m : ℕ)) :
    whirClaimSum (whirWeightShift wt3 sr z0 z1 qPts) (polyTable m P) =
      whirClaimSum wt3 (polyTable m P) +
      sr * P.eval z0 +
      sr ^ 2 * P.eval z1 +
      ∑ j : Fin q, sr ^ (3 + j.val) * P.eval (qPts j) := by
  unfold whirClaimSum whirWeightShift
  have hterm : ∀ b : Fin m → Bool,
      (wt3 b + sr * tensorBasis b (tensorPoint z0) + sr ^ 2 * tensorBasis b (tensorPoint z1) +
        ∑ j : Fin q, sr ^ (3 + j.val) * tensorBasis b (tensorPoint (qPts j))) * polyTable m P b =
      (wt3 b * polyTable m P b +
        sr * (polyTable m P b * tensorBasis b (tensorPoint z0)) +
        sr ^ 2 * (polyTable m P b * tensorBasis b (tensorPoint z1))) +
      ∑ j : Fin q, sr ^ (3 + j.val) * (polyTable m P b * tensorBasis b (tensorPoint (qPts j))) := by
    intro b
    rw [add_mul, Finset.sum_mul]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun j _ => by ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, eval_eq_tensorEval_polyTable hP]
  rfl

/-- Exact MLE of `b ↦ tensorBasis b (tensorPoint z)` at `s : Fin m → Fp5Model`:
equals `∏ j, ((1 - s j) + s j * z ^ (2 ^ j))`, matching executable `univariateWeightEval`! -/
theorem mleEval_tensorBasis_tensorPoint : ∀ {m : ℕ} (z : Fp5Model) (s : Fin m → Fp5Model),
    Multilinear.mleEval (fun b : Fin m → Bool => tensorBasis b (tensorPoint z)) s =
      ∏ j : Fin m, ((1 - s j) + s j * z ^ (2 ^ j.val))
  | 0, _, _ => by
    unfold Multilinear.mleEval eqPoly tensorBasis
    simp
  | m + 1, z, s => by
    have hs : s = Fin.cons (s 0) (s ∘ Fin.succ) := by
      funext i; refine Fin.cases ?_ ?_ i <;> simp
    have hfold :
        foldFirst (s 0) (fun b : Fin (m + 1) → Bool => tensorBasis b (tensorPoint z)) =
        fun b : Fin m → Bool => ((1 - s 0) + s 0 * z) * tensorBasis b (tensorPoint (z ^ 2)) := by
      funext b
      unfold foldFirst tensorBasis tensorPoint
      dsimp only
      rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Fin.val_succ, pow_zero, pow_one,
        Bool.false_eq_true, ↓reduceIte, one_mul, pow_succ', pow_mul]
      ring
    have hlin : ∀ (c : Fp5Model) (f : (Fin m → Bool) → Fp5Model) (t : Fin m → Fp5Model),
        Multilinear.mleEval (fun b => c * f b) t = c * Multilinear.mleEval f t := fun c f t => by
      unfold Multilinear.mleEval
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => by ring
    conv_lhs => rw [hs, ← mleEval_foldFirst, hfold]
    rw [hlin, mleEval_tensorBasis_tensorPoint (z ^ 2) (s ∘ Fin.succ), Fin.prod_univ_succ]
    simp only [Fin.val_zero, pow_zero, pow_one, Fin.val_succ, Function.comp_apply, pow_succ',
      pow_mul]

/-- Exact MLE of `whirWeight0`: equals `eqPoly evalPt s + combRand * univW z0 s + combRand^2 * univW z1 s`. -/
theorem mleEval_whirWeight0 {m : ℕ} (evalPt : Fin m → Fp5Model) (combRand z0 z1 : Fp5Model)
    (s : Fin m → Fp5Model) :
    Multilinear.mleEval (whirWeight0 evalPt combRand z0 z1) s =
      eqPoly evalPt s +
      combRand * (∏ j : Fin m, ((1 - s j) + s j * z0 ^ (2 ^ j.val))) +
      combRand ^ 2 * (∏ j : Fin m, ((1 - s j) + s j * z1 ^ (2 ^ j.val))) := by
  unfold Multilinear.mleEval whirWeight0
  have hterm : ∀ b : Fin m → Bool,
      (eqPoly (fun i => bitF (b i)) evalPt + combRand * tensorBasis b (tensorPoint z0) +
        combRand ^ 2 * tensorBasis b (tensorPoint z1)) * eqPoly (fun i => bitF (b i)) s =
      eqPoly (fun i => bitF (b i)) evalPt * eqPoly (fun i => bitF (b i)) s +
      combRand * (tensorBasis b (tensorPoint z0) * eqPoly (fun i => bitF (b i)) s) +
      combRand ^ 2 * (tensorBasis b (tensorPoint z1) * eqPoly (fun i => bitF (b i)) s) :=
    fun b => by ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  change Multilinear.mleEval (fun b => eqPoly (fun i => bitF (b i)) evalPt) s +
      combRand * Multilinear.mleEval (fun b => tensorBasis b (tensorPoint z0)) s +
      combRand ^ 2 * Multilinear.mleEval (fun b => tensorBasis b (tensorPoint z1)) s = _
  rw [mleEval_eqPoly, mleEval_tensorBasis_tensorPoint, mleEval_tensorBasis_tensorPoint]

/-- Exact MLE of `whirWeightShift`. -/
theorem mleEval_whirWeightShift {m q : ℕ} (wt3 : (Fin m → Bool) → Fp5Model)
    (sr z0 z1 : Fp5Model) (qPts : Fin q → Fp5Model) (s : Fin m → Fp5Model) :
    Multilinear.mleEval (whirWeightShift wt3 sr z0 z1 qPts) s =
      Multilinear.mleEval wt3 s +
      sr * (∏ j : Fin m, ((1 - s j) + s j * z0 ^ (2 ^ j.val))) +
      sr ^ 2 * (∏ j : Fin m, ((1 - s j) + s j * z1 ^ (2 ^ j.val))) +
      ∑ i : Fin q, sr ^ (3 + i.val) * (∏ j : Fin m, ((1 - s j) + s j * (qPts i) ^ (2 ^ j.val))) := by
  unfold Multilinear.mleEval whirWeightShift
  have hterm : ∀ b : Fin m → Bool,
      (wt3 b + sr * tensorBasis b (tensorPoint z0) + sr ^ 2 * tensorBasis b (tensorPoint z1) +
        ∑ i : Fin q, sr ^ (3 + i.val) * tensorBasis b (tensorPoint (qPts i))) *
        eqPoly (fun i => bitF (b i)) s =
      (wt3 b * eqPoly (fun i => bitF (b i)) s +
        sr * (tensorBasis b (tensorPoint z0) * eqPoly (fun i => bitF (b i)) s) +
        sr ^ 2 * (tensorBasis b (tensorPoint z1) * eqPoly (fun i => bitF (b i)) s)) +
      ∑ i : Fin q, sr ^ (3 + i.val) *
        (tensorBasis b (tensorPoint (qPts i)) * eqPoly (fun i => bitF (b i)) s) := by
    intro b
    rw [add_mul, Finset.sum_mul]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun i _ => by ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  change Multilinear.mleEval wt3 s +
      sr * Multilinear.mleEval (fun b => tensorBasis b (tensorPoint z0)) s +
      sr ^ 2 * Multilinear.mleEval (fun b => tensorBasis b (tensorPoint z1)) s +
      ∑ i : Fin q, sr ^ (3 + i.val) *
        Multilinear.mleEval (fun b => tensorBasis b (tensorPoint (qPts i))) s = _
  simp_rw [mleEval_tensorBasis_tensorPoint]
  rfl

/-- Exact degree-`≤ 2` honest sumcheck step polynomial for `(w, f)`. -/
noncomputable def sumcheckStepPoly {m : ℕ} (w f : (Fin (m + 1) → Bool) → Fp5Model) : Fp5Model[X] :=
  let w0 : (Fin m → Bool) → Fp5Model := fun b => w (Fin.cons false b)
  let w1 : (Fin m → Bool) → Fp5Model := fun b => w (Fin.cons true b)
  let f0 : (Fin m → Bool) → Fp5Model := fun b => f (Fin.cons false b)
  let f1 : (Fin m → Bool) → Fp5Model := fun b => f (Fin.cons true b)
  Polynomial.C (∑ b : Fin m → Bool, w0 b * f0 b) +
  Polynomial.C (∑ b : Fin m → Bool, ((w1 b - w0 b) * f0 b + w0 b * (f1 b - f0 b))) * Polynomial.X +
  Polynomial.C (∑ b : Fin m → Bool, (w1 b - w0 b) * (f1 b - f0 b)) * Polynomial.X ^ 2

/-- Prover's degree-`≤ 2` sumcheck polynomial from `(claim, c0, c2)`. -/
noncomputable def proverScPoly (claim c0 c2 : Fp5Model) : Fp5Model[X] :=
  Polynomial.C c0 + Polynomial.C (claim - 2 * c0 - c2) * Polynomial.X +
    Polynomial.C c2 * Polynomial.X ^ 2

private theorem natDegree_quad_le (a0 a1 a2 : Fp5Model) :
    (Polynomial.C a0 + Polynomial.C a1 * Polynomial.X + Polynomial.C a2 * Polynomial.X ^ 2).natDegree ≤ 2 := by
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
  · refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · simp
    · have h1 := Polynomial.natDegree_C_mul_X_pow_le a1 1
      rw [pow_one] at h1
      exact h1.trans (by omega)
  · exact Polynomial.natDegree_C_mul_X_pow_le a2 2

theorem natDegree_sumcheckStepPoly_le {m : ℕ} (w f : (Fin (m + 1) → Bool) → Fp5Model) :
    (sumcheckStepPoly w f).natDegree ≤ 2 :=
  natDegree_quad_le _ _ _

theorem natDegree_proverScPoly_le (claim c0 c2 : Fp5Model) :
    (proverScPoly claim c0 c2).natDegree ≤ 2 :=
  natDegree_quad_le _ _ _

theorem sumcheckStepPoly_eval {m : ℕ} (w f : (Fin (m + 1) → Bool) → Fp5Model) (α : Fp5Model) :
    (sumcheckStepPoly w f).eval α = whirClaimSum (foldFirst α w) (foldFirst α f) := by
  unfold sumcheckStepPoly whirClaimSum foldFirst
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_pow, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => by ring

theorem sumcheckStepPoly_eval_zero_add_one {m : ℕ} (w f : (Fin (m + 1) → Bool) → Fp5Model) :
    (sumcheckStepPoly w f).eval 0 + (sumcheckStepPoly w f).eval 1 = whirClaimSum w f := by
  rw [sumcheckStepPoly_eval, sumcheckStepPoly_eval]
  unfold whirClaimSum foldFirst
  let e : Bool × (Fin m → Bool) ≃ (Fin (m + 1) → Bool) :=
    Fin.consEquiv (fun _ : Fin (m + 1) => Bool)
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
  congr 1 <;> refine Finset.sum_congr rfl fun b _ => by simp [e]

theorem proverScPoly_eval (claim c0 c2 α : Fp5Model) :
    (proverScPoly claim c0 c2).eval α = c0 + α * ((claim - 2 * c0 - c2) + α * c2) := by
  unfold proverScPoly; simp; ring

theorem proverScPoly_eval_zero_add_one (claim c0 c2 : Fp5Model) :
    (proverScPoly claim c0 c2).eval 0 + (proverScPoly claim c0 c2).eval 1 = claim := by
  unfold proverScPoly; simp; ring

/-! ## 3. Polynomial-Root Union Bound & Algebraic Bad-Event `FractionLE` Lemmas -/

/-- General polynomial-root union bound over any finite index set `L`. -/
theorem fractionLE_poly_roots_union {ι : Type*} [DecidableEq ι] (L : Finset ι)
    (Q : ι → Fp5Model[X]) (deg : ℕ) (hdeg : ∀ i ∈ L, (Q i).natDegree ≤ deg) :
    FractionLE (fun r : Fp5Model => ∃ i ∈ L, Q i ≠ 0 ∧ (Q i).eval r = 0)
      (((deg * L.card : ℕ) : ℝ) / (Fintype.card Fp5Model : ℝ)) := by
  classical
  let S : Finset Fp5Model := L.biUnion fun i => if Q i ≠ 0 then (Q i).roots.toFinset else ∅
  have hcard : S.card ≤ deg * L.card := by
    calc S.card
        ≤ ∑ i ∈ L, (if Q i ≠ 0 then (Q i).roots.toFinset else ∅).card := Finset.card_biUnion_le
      _ ≤ ∑ _i ∈ L, deg := by
          refine Finset.sum_le_sum fun i hi => ?_
          split_ifs
          · exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans (hdeg i hi))
          · simp
      _ = deg * L.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  refine ⟨S, ?_, ?_⟩
  · have hpos : (0 : ℝ) < Fintype.card Fp5Model := Nat.cast_pos.mpr Fintype.card_pos
    rw [div_mul_cancel₀ _ hpos.ne']
    exact_mod_cast hcard
  · rintro r ⟨i, hi, hne, hev⟩
    refine Finset.mem_biUnion.mpr ⟨i, hi, ?_⟩
    rw [ite_eq_left hne, Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def]
    exact hev

/-- Build a polynomial `∑_{j < n} C (cs j) * X^j` (`natDegree ≤ n - 1`). -/
noncomputable def polyOfCoeffs {n : ℕ} (cs : Fin n → Fp5Model) : Fp5Model[X] :=
  ∑ j : Fin n, Polynomial.C (cs j) * Polynomial.X ^ j.val

theorem polyOfCoeffs_eval {n : ℕ} (cs : Fin n → Fp5Model) (r : Fp5Model) :
    (polyOfCoeffs cs).eval r = ∑ j : Fin n, cs j * r ^ j.val := by
  unfold polyOfCoeffs
  rw [← Polynomial.coe_evalRingHom, map_sum]
  refine Finset.sum_congr rfl fun j _ => by simp

theorem polyOfCoeffs_coeff {n : ℕ} (cs : Fin n → Fp5Model) (j : Fin n) :
    (polyOfCoeffs cs).coeff j.val = cs j := by
  unfold polyOfCoeffs
  rw [finsetSum_coeff]
  simp_rw [coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hne; simp [show j.val ≠ i.val from fun h => hne (Fin.ext h.symm)]
  · intro h; exact absurd (Finset.mem_univ j) h

theorem natDegree_polyOfCoeffs_le {n : ℕ} (cs : Fin n → Fp5Model) :
    (polyOfCoeffs cs).natDegree ≤ n - 1 := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
  unfold polyOfCoeffs
  rw [finsetSum_coeff]
  simp_rw [coeff_C_mul_X_pow]
  refine Finset.sum_eq_zero fun j _ => ?_
  have hj := j.isLt
  simp [show k ≠ j.val by omega]

theorem polyOfCoeffs_ne_zero_of_exists {n : ℕ} {cs : Fin n → Fp5Model}
    (h : ∃ j : Fin n, cs j ≠ 0) : polyOfCoeffs cs ≠ 0 := by
  obtain ⟨j, hj⟩ := h
  intro h0
  have := congrArg (fun P : Fp5Model[X] => P.coeff j.val) h0
  rw [polyOfCoeffs_coeff, Polynomial.coeff_zero] at this
  exact hj this

/-- Multi-column curve-MCA bad event on `(D, d, A, m, u)`. -/
def colMcaBad (D : Finset Fp5Model) (d A m : ℕ) (u : Fin m → Fp5Model → Fp5Model)
    (β : Fp5Model) : Prop :=
  ∃ p : Fp5Model[X], p.degree < d ∧
    ∃ B ⊆ D, A ≤ B.card ∧
      (∀ x ∈ B, ∑ k : Fin m, β ^ k.val * u k x = p.eval x) ∧
      ¬ ∃ v : Fin m → Fp5Model[X], (∀ k, (v k).degree < d) ∧
        ∀ k, ∀ x ∈ B, u k x = (v k).eval x

/-- Multi-column claim-peeling bad event on `tupleJohnsonList D d A m u`. -/
def colClaimBad {m0 : ℕ} (D : Finset Fp5Model) (d A m : ℕ)
    (u : Fin m → Fp5Model → Fp5Model) (evalPt : Fin m0 → Fp5Model) (targs : Fin m → Fp5Model)
    (β : Fp5Model) : Prop :=
  ∃ v ∈ tupleJohnsonList D d A m u,
    (∃ k : Fin m, Multilinear.mleEval (polyTable m0 (v k)) evalPt ≠ targs k) ∧
    ∑ k : Fin m, β ^ k.val * Multilinear.mleEval (polyTable m0 (v k)) evalPt =
      ∑ k : Fin m, β ^ k.val * targs k

theorem fractionLE_colMcaBad_or_claim {m0 : ℕ} (rc : WhirMCA.WhirRoundCert)
    (hrc : rc.OK) (m : ℕ) (D : Finset Fp5Model) (hD : D.card = rc.cert.n)
    (u : Fin m → Fp5Model → Fp5Model) (evalPt : Fin m0 → Fp5Model) (targs : Fin m → Fp5Model) :
    FractionLE (fun β : Fp5Model =>
        colMcaBad D rc.cert.d rc.cert.thrLo m u β ∨
        colClaimBad D rc.cert.d rc.cert.thrLo m u evalPt targs β)
      (((rc.colMcaNum m + (m - 1) * johnsonListBound rc.cert.n rc.cert.d rc.cert.thrLo : ℕ) : ℝ) /
        (Fintype.card Fp5Model : ℝ)) := by
  have hJ : D.card * (rc.cert.d - 1) < rc.cert.thrLo ^ 2 := by rw [hD]; exact hrc.2.1
  obtain ⟨bad, hbad_card, hbad⟩ := whir_curve_mca_fp5 D rc.cert.d rc.cert.thrLo m hJ u
  rw [hD] at hbad_card
  have hMca : FractionLE (colMcaBad D rc.cert.d rc.cert.thrLo m u)
      ((rc.colMcaNum m : ℝ) / (Fintype.card Fp5Model : ℝ)) := by
    refine ⟨bad, ?_, ?_⟩
    · have hpos : (0 : ℝ) < Fintype.card Fp5Model := Nat.cast_pos.mpr Fintype.card_pos
      rw [div_mul_cancel₀ _ hpos.ne']; exact_mod_cast hbad_card
    · rintro β ⟨p, hp, B, hBD, hBA, hagree, hno⟩
      by_contra hnot; exact hno (hbad β hnot p hp B hBD hBA hagree)
  let L := tupleJohnsonList D rc.cert.d rc.cert.thrLo m u
  have hLcard : L.card ≤ johnsonListBound rc.cert.n rc.cert.d rc.cert.thrLo := by
    rw [← hD]; exact tupleJohnsonList_card_le hJ u
  let Q : (Fin m → Fp5Model[X]) → Fp5Model[X] := fun v =>
    polyOfCoeffs (fun k : Fin m => Multilinear.mleEval (polyTable m0 (v k)) evalPt - targs k)
  have hCl : FractionLE (colClaimBad D rc.cert.d rc.cert.thrLo m u evalPt targs)
      ((((m - 1) * johnsonListBound rc.cert.n rc.cert.d rc.cert.thrLo : ℕ) : ℝ) /
        (Fintype.card Fp5Model : ℝ)) := by
    have hu := fractionLE_poly_roots_union L Q (m - 1) (fun v _ => natDegree_polyOfCoeffs_le _)
    refine (hu.mono_left ?_).mono_right ?_
    · rintro β ⟨v, hvL, ⟨k, hk⟩, hsum⟩
      refine ⟨v, hvL, polyOfCoeffs_ne_zero_of_exists ⟨k, sub_ne_zero.mpr hk⟩, ?_⟩
      rw [polyOfCoeffs_eval]
      have : ∑ j : Fin m, (Multilinear.mleEval (polyTable m0 (v j)) evalPt - targs j) * β ^ j.val =
          (∑ j : Fin m, β ^ j.val * Multilinear.mleEval (polyTable m0 (v j)) evalPt) -
            ∑ j : Fin m, β ^ j.val * targs j := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [this, hsum, sub_self]
    · gcongr
  refine (hMca.or hCl).mono_right ?_
  rw [← add_div, Nat.cast_add]

/-- `combRand` discrepancy-peeling bad event on `singleJohnsonList` (`2` base OOD points). -/
def combRandBad {m0 : ℕ} (L : Finset Fp5Model[X]) (evalPt : Fin m0 → Fp5Model)
    (batchedClaim z0 v0 z1 v1 : Fp5Model) (combRand : Fp5Model) : Prop :=
  ∃ P ∈ L,
    (batchedClaim ≠ Multilinear.mleEval (polyTable m0 P) evalPt ∨ v0 ≠ P.eval z0 ∨ v1 ≠ P.eval z1) ∧
    (batchedClaim - Multilinear.mleEval (polyTable m0 P) evalPt) +
      combRand * (v0 - P.eval z0) +
      combRand ^ 2 * (v1 - P.eval z1) = 0

theorem fractionLE_combRandBad {m0 : ℕ} (L : Finset Fp5Model[X]) {Lmax : ℕ} (hL : L.card ≤ Lmax)
    (evalPt : Fin m0 → Fp5Model) (batchedClaim z0 v0 z1 v1 : Fp5Model) :
    FractionLE (combRandBad L evalPt batchedClaim z0 v0 z1 v1)
      (((2 * Lmax : ℕ) : ℝ) / (Fintype.card Fp5Model : ℝ)) := by
  let Q : Fp5Model[X] → Fp5Model[X] := fun P =>
    polyOfCoeffs ![batchedClaim - Multilinear.mleEval (polyTable m0 P) evalPt, v0 - P.eval z0, v1 - P.eval z1]
  have hu := fractionLE_poly_roots_union L Q 2 (fun P _ => natDegree_polyOfCoeffs_le _)
  refine (hu.mono_left ?_).mono_right ?_
  · rintro r ⟨P, hPL, hne, hsum⟩
    refine ⟨P, hPL, ?_, ?_⟩
    · apply polyOfCoeffs_ne_zero_of_exists
      rcases hne with h0 | h1 | h2
      · exact ⟨0, sub_ne_zero.mpr h0⟩
      · exact ⟨1, sub_ne_zero.mpr h1⟩
      · exact ⟨2, sub_ne_zero.mpr h2⟩
    · rw [polyOfCoeffs_eval, Fin.sum_univ_three]
      simpa [pow_zero, pow_one, mul_comm] using hsum
  · gcongr

/-- One-step sumcheck bad event on `L₀`. -/
def scStepBad {m : ℕ} (L : Finset Fp5Model[X])
    (polyOf : Fp5Model[X] → (Fin (m + 1) → Bool) → Fp5Model)
    (w : (Fin (m + 1) → Bool) → Fp5Model) (claim c0 c2 α : Fp5Model) : Prop :=
  ∃ P ∈ L,
    claim ≠ whirClaimSum w (polyOf P) ∧
    (proverScPoly claim c0 c2).eval α = whirClaimSum (foldFirst α w) (foldFirst α (polyOf P))

theorem fractionLE_scStepBad {m : ℕ} (L : Finset Fp5Model[X]) {Lmax : ℕ} (hL : L.card ≤ Lmax)
    (polyOf : Fp5Model[X] → (Fin (m + 1) → Bool) → Fp5Model)
    (w : (Fin (m + 1) → Bool) → Fp5Model) (claim c0 c2 : Fp5Model) :
    FractionLE (scStepBad L polyOf w claim c0 c2)
      (((2 * Lmax : ℕ) : ℝ) / (Fintype.card Fp5Model : ℝ)) := by
  let Q : Fp5Model[X] → Fp5Model[X] := fun P =>
    proverScPoly claim c0 c2 - sumcheckStepPoly w (polyOf P)
  have hu := fractionLE_poly_roots_union L Q 2 fun P _ =>
    (Polynomial.natDegree_sub_le _ _).trans
      (max_le (natDegree_proverScPoly_le _ _ _) (natDegree_sumcheckStepPoly_le _ _))
  refine (hu.mono_left ?_).mono_right ?_
  · rintro α ⟨P, hPL, hne, hev⟩
    refine ⟨P, hPL, ?_, ?_⟩
    · intro h0
      have h00 := congrArg (fun R : Fp5Model[X] => R.eval 0 + R.eval 1) h0
      simp only [Q, Polynomial.eval_sub, Polynomial.eval_zero, add_zero] at h00
      have h1 := proverScPoly_eval_zero_add_one claim c0 c2
      have h2 := sumcheckStepPoly_eval_zero_add_one w (polyOf P)
      exact hne (by linear_combination -h1 + h2 + h00)
    · simp only [Q, Polynomial.eval_sub, sumcheckStepPoly_eval, hev, sub_self]
  · gcongr

set_option maxRecDepth 4000 in
/-- Terminal sumcheck singleton-polynomial `scStepBad` bound `≤ (3 / 4) / 2 ^ 261`. -/
theorem fractionLE_termScStepBad {m : ℕ} (P : Fp5Model[X])
    (polyOf : Fp5Model[X] → (Fin (m + 1) → Bool) → Fp5Model)
    (w : (Fin (m + 1) → Bool) → Fp5Model) (claim c0 c2 : Fp5Model) :
    FractionLE (scStepBad {P} polyOf w claim c0 c2) ((3 / 4 : ℝ) / (2 : ℝ) ^ 261) := by
  have h1 := fractionLE_scStepBad (L := {P}) (Lmax := 1) (by simp) polyOf w claim c0 c2
  refine h1.mono_right ?_
  have hcard : (Fintype.card Fp5Model : ℝ) = (Goldilocks.order : ℝ) ^ 5 := by
    rw [Fp5Model.card_fp5Model, Nat.cast_pow]
  have hP : (0 : ℝ) < (Goldilocks.order : ℝ) ^ 5 := by
    rw [← hcard]; exact_mod_cast Fintype.card_pos
  have hT : (0 : ℝ) < (2 : ℝ) ^ 261 := pow_pos (by norm_num) 261
  rw [hcard]
  refine (div_le_div_iff₀ hP hT).mpr ?_
  have hord : (2 : ℝ) ^ 63 ≤ (Goldilocks.order : ℝ) := by
    have : 2 ^ 63 ≤ Goldilocks.order := by unfold Goldilocks.order; norm_num
    exact_mod_cast this
  have hpow : (2 : ℝ) ^ 315 ≤ (Goldilocks.order : ℝ) ^ 5 := by
    calc (2 : ℝ) ^ 315 = ((2 : ℝ) ^ 63) ^ 5 := by rw [← pow_mul]
      _ ≤ (Goldilocks.order : ℝ) ^ 5 := pow_le_pow_left₀ (by positivity) hord 5
  have h261 : (2 : ℝ) ^ 261 * (2 : ℝ) ^ 54 = (2 : ℝ) ^ 315 := by rw [← pow_add]
  have h54 : (16 : ℝ) ≤ (2 : ℝ) ^ 54 :=
    (by norm_num : (16 : ℝ) = (2 : ℝ) ^ 4).trans_le (pow_le_pow_right₀ (by norm_num) (by omega))
  have h16 : (16 : ℝ) * (2 : ℝ) ^ 261 ≤ (2 : ℝ) ^ 315 := by
    calc (16 : ℝ) * (2 : ℝ) ^ 261 ≤ (2 : ℝ) ^ 54 * (2 : ℝ) ^ 261 :=
          mul_le_mul_of_nonneg_right h54 hT.le
      _ = (2 : ℝ) ^ 315 := by rw [mul_comm, h261]
  have hcast : ((2 * 1 : ℕ) : ℝ) = 2 := by norm_num
  rw [hcast]
  have hle : (16 : ℝ) * (2 : ℝ) ^ 261 ≤ (Goldilocks.order : ℝ) ^ 5 := h16.trans hpow
  generalize (2 : ℝ) ^ 261 = T at hT hle ⊢
  linarith only [hT, hle]

/-- Combined sub-fold line-MCA + sumcheck-step bound `≤ (3 / 4) / 2 ^ 261` (`rc0.subFoldOK s`). -/
theorem fractionLE_subFold_and_sc {m : ℕ} (rc : WhirMCA.WhirRoundCert) (s : ℕ)
    (hsub : rc.subFoldOK s) (D' : Finset Fp5Model) (hD' : D'.card = rc.cert.n / 2 ^ s)
    (u₀ u₁ : Fp5Model → Fp5Model)
    (L₀ : Finset Fp5Model[X]) (hL₀ : L₀.card ≤ johnsonListBound rc.cert.n rc.cert.d rc.cert.thrLo)
    (polyOf : Fp5Model[X] → (Fin (m + 1) → Bool) → Fp5Model)
    (w : (Fin (m + 1) → Bool) → Fp5Model) (claim c0 c2 : Fp5Model) :
    FractionLE (fun α : Fp5Model =>
        lineFoldMcaBad D' (rc.cert.d / 2 ^ s) ((rc.cert.thrLo + 2 ^ s - 1) / 2 ^ s) u₀ u₁ α ∨
        scStepBad L₀ polyOf w claim c0 c2 α)
      ((3 / 4 : ℝ) / (2 : ℝ) ^ 261) := by
  have hJ : D'.card * (rc.cert.d / 2 ^ s - 1) < ((rc.cert.thrLo + 2 ^ s - 1) / 2 ^ s) ^ 2 := by
    rw [hD']; exact hsub.1
  obtain ⟨bad, hbad_card, hbad⟩ :=
    whir_line_fold_mca_fp5 D' (rc.cert.d / 2 ^ s) ((rc.cert.thrLo + 2 ^ s - 1) / 2 ^ s) hJ u₀ u₁
  rw [hD'] at hbad_card
  have hbad_le : bad.card ≤ rc.subLineMcaNum s := by
    unfold WhirRoundCert.subLineMcaNum
    calc bad.card
        ≤ CurveListCAProof.curveListThreshold (rc.cert.n / 2 ^ s) (rc.cert.d / 2 ^ s)
              ((rc.cert.thrLo + 2 ^ s - 1) / 2 ^ s) 2 +
            johnsonListBound (rc.cert.n / 2 ^ s) (rc.cert.d / 2 ^ s)
              ((rc.cert.thrLo + 2 ^ s - 1) / 2 ^ s) *
              (rc.cert.n / 2 ^ s - (rc.cert.thrLo + 2 ^ s - 1) / 2 ^ s) := hbad_card
      _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
  have hLine : FractionLE
      (lineFoldMcaBad D' (rc.cert.d / 2 ^ s) ((rc.cert.thrLo + 2 ^ s - 1) / 2 ^ s) u₀ u₁)
      ((rc.subLineMcaNum s : ℝ) / (Fintype.card Fp5Model : ℝ)) := by
    refine ⟨bad, ?_, ?_⟩
    · have hpos : (0 : ℝ) < Fintype.card Fp5Model := Nat.cast_pos.mpr Fintype.card_pos
      rw [div_mul_cancel₀ _ hpos.ne']; exact_mod_cast hbad_le
    · rintro α ⟨Q, hQ, B', hB'D, hB'A, hAg, hNo⟩
      by_contra hnot; exact hNo (hbad α hnot Q hQ B' hB'D hB'A hAg)
  have hSc := fractionLE_scStepBad L₀ hL₀ polyOf w claim c0 c2
  refine (hLine.or hSc).mono_right ?_
  rw [← add_div, ← Nat.cast_add]
  exact rc.subFold_err_le_261 hsub

/-- Round-8 `shiftRand0` batching bad event on `L₁` (2 OOD points + `q0` folded queries, `q0 + 3 ≤ 200`). -/
def shiftBatchBad {m1 q0 : ℕ} (L₁ : Finset Fp5Model[X])
    (wt3 : (Fin m1 → Bool) → Fp5Model)
    (claim1 ood1Pt0 ood1Val0 ood1Pt1 ood1Val1 : Fp5Model)
    (qPts qVals : Fin q0 → Fp5Model) (sr : Fp5Model) : Prop :=
  ∃ P₁ ∈ L₁,
    (claim1 ≠ whirClaimSum wt3 (polyTable m1 P₁) ∨
     ood1Val0 ≠ P₁.eval ood1Pt0 ∨
     ood1Val1 ≠ P₁.eval ood1Pt1 ∨
     ∃ j : Fin q0, qVals j ≠ P₁.eval (qPts j)) ∧
    (claim1 - whirClaimSum wt3 (polyTable m1 P₁)) +
      sr * (ood1Val0 - P₁.eval ood1Pt0) +
      sr ^ 2 * (ood1Val1 - P₁.eval ood1Pt1) +
      ∑ j : Fin q0, sr ^ (3 + j.val) * (qVals j - P₁.eval (qPts j)) = 0

theorem fractionLE_shiftBatchBad {m1 q0 : ℕ} (hq200 : q0 + 3 ≤ 200)
    (rc1 : WhirMCA.WhirRoundCert) (hrc1 : rc1.oodShiftOK)
    (L₁ : Finset Fp5Model[X]) (hL₁ : L₁.card ≤ johnsonListBound rc1.cert.n rc1.cert.d rc1.cert.thrLo)
    (wt3 : (Fin m1 → Bool) → Fp5Model)
    (claim1 ood1Pt0 ood1Val0 ood1Pt1 ood1Val1 : Fp5Model)
    (qPts qVals : Fin q0 → Fp5Model) :
    FractionLE (shiftBatchBad L₁ wt3 claim1 ood1Pt0 ood1Val0 ood1Pt1 ood1Val1 qPts qVals)
      ((1 / 8 : ℝ) / (2 : ℝ) ^ 261) := by
  let coeffs (P₁ : Fp5Model[X]) : Fin (q0 + 3) → Fp5Model := fun i =>
    if h0 : i.val = 0 then claim1 - whirClaimSum wt3 (polyTable m1 P₁)
    else if h1 : i.val = 1 then ood1Val0 - P₁.eval ood1Pt0
    else if h2 : i.val = 2 then ood1Val1 - P₁.eval ood1Pt1
    else qVals ⟨i.val - 3, by omega⟩ - P₁.eval (qPts ⟨i.val - 3, by omega⟩)
  let Q (P₁ : Fp5Model[X]) : Fp5Model[X] := polyOfCoeffs (coeffs P₁)
  have hu := fractionLE_poly_roots_union L₁ Q 200 fun P₁ _ =>
    (natDegree_polyOfCoeffs_le _).trans (by omega)
  refine (hu.mono_left ?_).mono_right ?_
  · rintro sr ⟨P₁, hP₁L, hne, hsum⟩
    refine ⟨P₁, hP₁L, ?_, ?_⟩
    · apply polyOfCoeffs_ne_zero_of_exists
      rcases hne with h0 | h1 | h2 | ⟨j, hj⟩
      · exact ⟨⟨0, by omega⟩, by simp [coeffs, sub_ne_zero.mpr h0]⟩
      · exact ⟨⟨1, by omega⟩, by simp [coeffs, sub_ne_zero.mpr h1]⟩
      · exact ⟨⟨2, by omega⟩, by simp [coeffs, sub_ne_zero.mpr h2]⟩
      · refine ⟨⟨3 + j.val, by omega⟩, ?_⟩
        have h3 : ¬ (3 + j.val = 0) := by omega
        have h4 : ¬ (3 + j.val = 1) := by omega
        have h5 : ¬ (3 + j.val = 2) := by omega
        simp only [coeffs, h3, h4, h5, ↓reduceDIte, Nat.add_sub_cancel_left]
        exact sub_ne_zero.mpr hj
    · rw [polyOfCoeffs_eval]
      have hsplit : ∑ i : Fin (q0 + 3), coeffs P₁ i * sr ^ i.val =
          (claim1 - whirClaimSum wt3 (polyTable m1 P₁)) +
          sr * (ood1Val0 - P₁.eval ood1Pt0) +
          sr ^ 2 * (ood1Val1 - P₁.eval ood1Pt1) +
          ∑ j : Fin q0, sr ^ (3 + j.val) * (qVals j - P₁.eval (qPts j)) := by
        have hsucc3 : ∀ (f : Fin (q0 + 3) → Fp5Model),
            ∑ i : Fin (q0 + 3), f i =
              f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ +
              ∑ j : Fin q0, f ⟨3 + j.val, by omega⟩ := fun f => by
          let e : Fin (3 + q0) ≃ Fin (q0 + 3) := finCongr (by omega)
          rw [← Equiv.sum_comp e, Fin.sum_univ_add, Fin.sum_univ_three]
          have h0 : f (e (Fin.castAdd q0 0)) = f ⟨0, by omega⟩ := congrArg f (Fin.ext rfl)
          have h1 : f (e (Fin.castAdd q0 1)) = f ⟨1, by omega⟩ := congrArg f (Fin.ext rfl)
          have h2 : f (e (Fin.castAdd q0 2)) = f ⟨2, by omega⟩ := congrArg f (Fin.ext rfl)
          have hrest : ∑ i : Fin q0, f (e (Fin.natAdd 3 i)) =
              ∑ j : Fin q0, f ⟨3 + j.val, by omega⟩ :=
            Finset.sum_congr rfl fun j _ => congrArg f (Fin.ext rfl)
          rw [h0, h1, h2, hrest]
        rw [hsucc3]
        simp only [coeffs, ↓reduceDIte, pow_zero, mul_one, pow_one,
          show ¬ (1 = 0) by omega, show ¬ (2 = 0) by omega, show ¬ (2 = 1) by omega]
        congr 1
        · ring
        · refine Finset.sum_congr rfl fun j _ => ?_
          have h3 : ¬ (3 + j.val = 0) := by omega
          have h4 : ¬ (3 + j.val = 1) := by omega
          have h5 : ¬ (3 + j.val = 2) := by omega
          simp only [h3, h4, h5, ↓reduceDIte, Nat.add_sub_cancel_left, mul_comm]
      rw [hsplit, hsum]
  · calc (((200 * L₁.card : ℕ) : ℝ) / (Fintype.card Fp5Model : ℝ))
        ≤ (((200 * johnsonListBound rc1.cert.n rc1.cert.d rc1.cert.thrLo : ℕ) : ℝ) /
            (Fintype.card Fp5Model : ℝ)) := by gcongr
      _ ≤ (1 / 8 : ℝ) / (2 : ℝ) ^ 261 := rc1.shift_err_le_eighth_261 hrc1

/-! ## 4. Fast Spare-Margin Arithmetic Helpers (`≤ (15 / 16) / 2 ^ 261`) -/

private theorem div_two_pow_le_div {a b : ℝ} {m n k : ℕ} (hk : m = k + n)
    (hba : b * a ≤ (2 : ℝ) ^ k) (hb : 0 < b) :
    a / (2 : ℝ) ^ m ≤ (1 / b) / (2 : ℝ) ^ n := by
  have h2pos : (0 : ℝ) < 2 := by norm_num
  have hT : (0 : ℝ) < (2 : ℝ) ^ n := pow_pos h2pos n
  have hU : (0 : ℝ) < (2 : ℝ) ^ k := pow_pos h2pos k
  rw [hk, pow_add, div_le_div_iff₀ (mul_pos hU hT) hT]
  rw [one_div, inv_mul_eq_div, le_div_iff₀ hb]
  calc a * (2 : ℝ) ^ n * b = (b * a) * (2 : ℝ) ^ n := by ring
    _ ≤ (2 : ℝ) ^ k * (2 : ℝ) ^ n := mul_le_mul_of_nonneg_right hba hT.le

theorem err_xof5_le_1_16 :
    (5 : ℝ) / (2 : ℝ) ^ 384 ≤ (1 / 16 : ℝ) / (2 : ℝ) ^ 261 :=
  div_two_pow_le_div (k := 123) (by omega)
    (le_trans (by norm_num : (16 : ℝ) * 5 ≤ (2 : ℝ) ^ 7)
      (pow_le_pow_right₀ (by norm_num) (by omega))) (by norm_num)

theorem err_xof10_le_1_32 :
    (10 : ℝ) / (2 : ℝ) ^ 384 ≤ (1 / 32 : ℝ) / (2 : ℝ) ^ 261 :=
  div_two_pow_le_div (k := 123) (by omega)
    (le_trans (by norm_num : (32 : ℝ) * 10 ≤ (2 : ℝ) ^ 9)
      (pow_le_pow_right₀ (by norm_num) (by omega))) (by norm_num)

theorem err_20_288_le_1_32 :
    (20 : ℝ) / (2 : ℝ) ^ 288 ≤ (1 / 32 : ℝ) / (2 : ℝ) ^ 261 :=
  div_two_pow_le_div (k := 27) (by omega)
    (le_trans (by norm_num : (32 : ℝ) * 20 ≤ (2 : ℝ) ^ 10)
      (pow_le_pow_right₀ (by norm_num) (by omega))) (by norm_num)

theorem err_three_quarters_plus_xof5 :
    (3 / 4 : ℝ) / (2 : ℝ) ^ 261 + 5 / (2 : ℝ) ^ 384 ≤ (15 / 16 : ℝ) / (2 : ℝ) ^ 261 := by
  have h1 := err_xof5_le_1_16
  have hT : (0 : ℝ) ≤ (2 : ℝ) ^ 261 := pow_nonneg (by norm_num) 261
  have h2 : (3 / 4 : ℝ) / (2 : ℝ) ^ 261 + (1 / 16 : ℝ) / (2 : ℝ) ^ 261 ≤ (15 / 16 : ℝ) / (2 : ℝ) ^ 261 := by
    rw [← add_div]; exact div_le_div_of_nonneg_right (by norm_num) hT
  exact (add_le_add le_rfl h1).trans h2

theorem err_three_quarters_plus_xof10_288 :
    (3 / 4 : ℝ) / (2 : ℝ) ^ 261 + 10 / (2 : ℝ) ^ 384 + 20 / (2 : ℝ) ^ 288 ≤
      (15 / 16 : ℝ) / (2 : ℝ) ^ 261 := by
  have h1 := err_xof10_le_1_32
  have h2 := err_20_288_le_1_32
  have hT : (0 : ℝ) ≤ (2 : ℝ) ^ 261 := pow_nonneg (by norm_num) 261
  have h3 : (3 / 4 : ℝ) / (2 : ℝ) ^ 261 + (1 / 32 : ℝ) / (2 : ℝ) ^ 261 + (1 / 32 : ℝ) / (2 : ℝ) ^ 261 ≤
      (15 / 16 : ℝ) / (2 : ℝ) ^ 261 := by
    rw [← add_div, ← add_div]; exact div_le_div_of_nonneg_right (by norm_num) hT
  exact (add_le_add (add_le_add le_rfl h1) h2).trans h3

theorem err_seven_eighths_plus_xof5 :
    (3 / 4 : ℝ) / (2 : ℝ) ^ 261 + ((1 / 8 : ℝ) / (2 : ℝ) ^ 261 + 5 / (2 : ℝ) ^ 384) ≤
      (15 / 16 : ℝ) / (2 : ℝ) ^ 261 := by
  have h1 := err_xof5_le_1_16
  have hT : (0 : ℝ) ≤ (2 : ℝ) ^ 261 := pow_nonneg (by norm_num) 261
  have h2 : (3 / 4 : ℝ) / (2 : ℝ) ^ 261 + ((1 / 8 : ℝ) / (2 : ℝ) ^ 261 + (1 / 16 : ℝ) / (2 : ℝ) ^ 261) ≤
      (15 / 16 : ℝ) / (2 : ℝ) ^ 261 := by
    rw [← add_div, ← add_div]; exact div_le_div_of_nonneg_right (by norm_num) hT
  exact (add_le_add le_rfl (add_le_add le_rfl h1)).trans h2

/-! ## 5. Generalized `R`-Round QROM Context (`R ∈ {4, 5, 6}`) & `(7 / 8) / 2 ^ 259` Bounds -/

/-- Generalized QROM soundness context supporting ANY `numRounds ∈ {4, 5, 6}` (in fact any
`2 ≤ numRounds ≤ 6` with `C = 20, k = 3, ood = 2, fln ≤ 9`) certified at `(7 / 8) / 2 ^ 259`. -/
structure WhirQromGenCtx where
  p : WhirParams
  rcs : List WhirMCA.WhirRoundCert
  evalPointArr : Array GoldilocksExt5
  targetsArr : Array GoldilocksExt5

namespace WhirQromGenCtx

def pAct (ctx : WhirQromGenCtx) : WhirParams :=
  match ctx.p.mode with
  | .transparent => ctx.p
  | .zk => ctx.p.zkExtParams

def numRounds (ctx : WhirQromGenCtx) : ℕ := ctx.p.numRounds

def fln (ctx : WhirQromGenCtx) : ℕ := ctx.pAct.logFinalPolyLen

def rcAt (ctx : WhirQromGenCtx) (k : ℕ) : WhirMCA.WhirRoundCert :=
  ctx.rcs.getD k ⟨⟨1, 1, 1, 1⟩, 1, 1⟩

/-- Number of hypercube variables entering Round `k` (`fln + 3 * (numRounds - k)`). -/
def mAt (ctx : WhirQromGenCtx) (k : ℕ) : ℕ :=
  ctx.fln + 3 * (ctx.numRounds - k)

def m0 (ctx : WhirQromGenCtx) : ℕ := ctx.mAt 0
def m1 (ctx : WhirQromGenCtx) : ℕ := ctx.mAt 1

def logDomAt (ctx : WhirQromGenCtx) (k : ℕ) : ℕ := ctx.pAct.roundDomain k
def logLeavesAt (ctx : WhirQromGenCtx) (k : ℕ) : ℕ := ctx.pAct.roundLeaves k
def logDom0 (ctx : WhirQromGenCtx) : ℕ := ctx.pAct.roundDomain 0
def logLeaves0 (ctx : WhirQromGenCtx) : ℕ := ctx.pAct.roundLeaves 0

def evalPt (ctx : WhirQromGenCtx) : Fin ctx.m0 → Fp5Model :=
  match ctx.p.mode with
  | .transparent => arrayToFinExt5 ctx.m0 ctx.evalPointArr
  | .zk => fun i =>
      if i.val < ctx.p.logNumRows then GoldilocksExt5.toModel ctx.evalPointArr[i.val]! else 0

def targets (ctx : WhirQromGenCtx) : Fin 20 → Fp5Model :=
  arrayToFinExt5 20 ctx.targetsArr

/-- Parameter and certificate consistency requirements for any `2 ≤ R ≤ 6` WHIR ladder
certified at `(7 / 8) / 2 ^ 259` per-round RBR error.

Note on hard ceilings enforced here:
* `flnPos : 2 ≤ ctx.fln` ensures the final residual payload (`2 ^ fln * 40 ≥ 160 B`) is strictly
  disjoint in byte length from both `40 B` `maskTarget` and `80 B` sumcheck `(c_0, c_2)` payloads
  under `.whirSumcheck`, eliminating the `fln = 1` (`80 B`) length overlap in the generic API.
* `qBound : (ctx.rcAt k).numQueries + 60 ≤ 192` enforces the `q_k ≤ 132` per-round XOF ceiling
  (`24` XOF digest blocks × `8` words = `192` words, reserving `60` words for rejection-sampling
  `shiftRand` with failure probability `≤ 5 / 2 ^ 384`; `hop3V7J8ShB4` uses `q_0 = 128 ≤ 132`). -/
structure OK (ctx : WhirQromGenCtx) : Prop where
  numCols20 : ctx.p.numCols = 20
  foldK3 : ctx.p.foldingFactor = 3
  ood2 : ctx.p.oodSamples = 2
  numRoundsGe2 : 2 ≤ ctx.numRounds
  numRoundsLe6 : ctx.numRounds ≤ 6
  rcsLen : ctx.rcs.length = ctx.numRounds
  shapeOk : ctx.p.shapeValid = true
  /-- Requires `fln ≥ 2` so residual payload (`2 ^ fln * 40 ≥ 160 B`) never overlaps `80 B` `.whirSumcheck` rounds. -/
  flnPos : 2 ≤ ctx.fln
  flnLe9 : ctx.fln ≤ 9
  m0EqAct : ctx.m0 = ctx.pAct.logNumRows
  qEq : ∀ k < ctx.numRounds, ctx.pAct.queries[k]? = some (ctx.rcAt k).numQueries
  qPos : ∀ k < ctx.numRounds, 0 < (ctx.rcAt k).numQueries
  /-- Per-round XOF budget (`q_k ≤ 132` ceiling: `q_k + 60 ≤ 24 * 8 = 192` words). -/
  qBound : ∀ k < ctx.numRounds, (ctx.rcAt k).numQueries + 60 ≤ 192
  qpowPos : ∀ k < ctx.numRounds, 0 < (ctx.rcAt k).qpow
  qpowLt : ∀ k < ctx.numRounds, (ctx.rcAt k).qpow < 64
  qpowEq : ∀ k < ctx.numRounds, ctx.pAct.queryPowBits = (ctx.rcAt k).qpow
  domEq : ∀ k < ctx.numRounds, ctx.logDomAt k = ctx.logLeavesAt k + 3
  domLe32 : ∀ k < ctx.numRounds, ctx.logDomAt k ≤ 32
  nEq : ∀ k < ctx.numRounds, (ctx.rcAt k).cert.n = 2 ^ ctx.logDomAt k
  dEq : ∀ k < ctx.numRounds, (ctx.rcAt k).cert.d = 2 ^ ctx.mAt k
  κGe3 : ∀ k < ctx.numRounds, 3 ≤ (ctx.rcAt k).cert.κ
  qTotalBound :
    (Finset.range ctx.numRounds).sum (fun k =>
      (ctx.rcAt k).numQueries * (2 * ctx.pAct.roundLeaves k + 2)) ≤ 31000
  step0Ok259 : (ctx.rcAt 0).step0OK259
  rcQromOk : ∀ k < ctx.numRounds, (ctx.rcAt k).QromOK
  sub1Ok259 : ∀ k < ctx.numRounds, (ctx.rcAt k).subFoldOK259 1
  sub2Ok259 : ∀ k < ctx.numRounds, (ctx.rcAt k).subFoldOK259 2
  sub3Ok259 : ∀ k < ctx.numRounds, (ctx.rcAt k).subFoldOK259 3
  oodShiftOk259 : ∀ k < ctx.numRounds, (ctx.rcAt k).oodShiftOK259

theorem OK.m0_eq_trans {ctx : WhirQromGenCtx} (h : ctx.OK) (ht : ctx.p.mode = .transparent) :
    ctx.m0 = ctx.p.logNumRows := by
  have hm := h.m0EqAct; unfold pAct at hm; rw [ht] at hm; exact hm

theorem OK.m0_eq_zk {ctx : WhirQromGenCtx} (h : ctx.OK) (hz : ctx.p.mode = .zk) :
    ctx.m0 = ctx.p.logNumRows + 1 := by
  have hm := h.m0EqAct; unfold pAct at hm; rw [hz] at hm; exact hm

theorem OK.mAt_step {ctx : WhirQromGenCtx} {k : ℕ} (hk : k < ctx.numRounds) :
    ctx.mAt k = ctx.mAt (k + 1) + 3 := by
  unfold mAt; omega

theorem OK.mAt_end (ctx : WhirQromGenCtx) : ctx.mAt ctx.numRounds = ctx.fln := by
  unfold mAt; simp

theorem OK.domAt_card {ctx : WhirQromGenCtx} (h : ctx.OK) {k : ℕ} (hk : k < ctx.numRounds) :
    (cosetDom0 (ctx.logDomAt k) (ctx.logLeavesAt k)).card = (ctx.rcAt k).cert.n := by
  rw [cosetDom0_card (h.domEq k hk) (h.domLe32 k hk), h.nEq k hk]

theorem OK.dDiv8 {ctx : WhirQromGenCtx} (h : ctx.OK) {k : ℕ} (hk : k + 1 < ctx.numRounds) :
    (ctx.rcAt k).cert.d = 8 * (ctx.rcAt (k + 1)).cert.d := by
  rw [h.dEq k (by omega), h.dEq (k + 1) hk, OK.mAt_step (by omega), pow_add]; ring

theorem OK.dFinDiv8 {ctx : WhirQromGenCtx} (h : ctx.OK) :
    (ctx.rcAt (ctx.numRounds - 1)).cert.d = 8 * 2 ^ ctx.fln := by
  have hlt : ctx.numRounds - 1 < ctx.numRounds := by have := h.numRoundsGe2; omega
  rw [h.dEq (ctx.numRounds - 1) hlt]
  have hm : ctx.mAt (ctx.numRounds - 1) = ctx.fln + 3 := by
    unfold mAt; have := h.numRoundsGe2; omega
  rw [hm, pow_add]; ring

theorem OK.pAct_numRounds {ctx : WhirQromGenCtx} : ctx.pAct.numRounds = ctx.numRounds := by
  unfold pAct numRounds; cases ctx.p.mode <;> rfl

end WhirQromGenCtx

/-- `QromOK` variant of `fractionLE_colMcaBad_or_claim` (does not require unused `sh = 0` `lineMcaNum`). -/
theorem fractionLE_colMcaBad_or_claim_259 {m0 : ℕ} (rc : WhirMCA.WhirRoundCert)
    (hrc : rc.QromOK) (m : ℕ) (D : Finset Fp5Model) (hD : D.card = rc.cert.n)
    (u : Fin m → Fp5Model → Fp5Model) (evalPt : Fin m0 → Fp5Model) (targs : Fin m → Fp5Model) :
    FractionLE (fun β : Fp5Model =>
        colMcaBad D rc.cert.d rc.cert.thrLo m u β ∨
        colClaimBad D rc.cert.d rc.cert.thrLo m u evalPt targs β)
      (((rc.colMcaNum m + (m - 1) * johnsonListBound rc.cert.n rc.cert.d rc.cert.thrLo : ℕ) : ℝ) /
        (Fintype.card Fp5Model : ℝ)) := by
  have hJ : D.card * (rc.cert.d - 1) < rc.cert.thrLo ^ 2 := by rw [hD]; exact hrc.2.1
  obtain ⟨bad, hbad_card, hbad⟩ := whir_curve_mca_fp5 D rc.cert.d rc.cert.thrLo m hJ u
  rw [hD] at hbad_card
  have hMca : FractionLE (colMcaBad D rc.cert.d rc.cert.thrLo m u)
      ((rc.colMcaNum m : ℝ) / (Fintype.card Fp5Model : ℝ)) := by
    refine ⟨bad, ?_, ?_⟩
    · have hpos : (0 : ℝ) < Fintype.card Fp5Model := Nat.cast_pos.mpr Fintype.card_pos
      rw [div_mul_cancel₀ _ hpos.ne']; exact_mod_cast hbad_card
    · rintro β ⟨p, hp, B, hBD, hBA, hagree, hno⟩
      by_contra hnot; exact hno (hbad β hnot p hp B hBD hBA hagree)
  let L := tupleJohnsonList D rc.cert.d rc.cert.thrLo m u
  have hLcard : L.card ≤ johnsonListBound rc.cert.n rc.cert.d rc.cert.thrLo := by
    rw [← hD]; exact tupleJohnsonList_card_le hJ u
  let Q : (Fin m → Fp5Model[X]) → Fp5Model[X] := fun v =>
    polyOfCoeffs (fun k : Fin m => Multilinear.mleEval (polyTable m0 (v k)) evalPt - targs k)
  have hCl : FractionLE (colClaimBad D rc.cert.d rc.cert.thrLo m u evalPt targs)
      ((((m - 1) * johnsonListBound rc.cert.n rc.cert.d rc.cert.thrLo : ℕ) : ℝ) /
        (Fintype.card Fp5Model : ℝ)) := by
    have hu := fractionLE_poly_roots_union L Q (m - 1) (fun v _ => natDegree_polyOfCoeffs_le _)
    refine (hu.mono_left ?_).mono_right ?_
    · rintro β ⟨v, hvL, ⟨k, hk⟩, hsum⟩
      refine ⟨v, hvL, polyOfCoeffs_ne_zero_of_exists ⟨k, sub_ne_zero.mpr hk⟩, ?_⟩
      rw [polyOfCoeffs_eval]
      have : ∑ j : Fin m, (Multilinear.mleEval (polyTable m0 (v j)) evalPt - targs j) * β ^ j.val =
          (∑ j : Fin m, β ^ j.val * Multilinear.mleEval (polyTable m0 (v j)) evalPt) -
            ∑ j : Fin m, β ^ j.val * targs j := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [this, hsum, sub_self]
    · gcongr
  refine (hMca.or hCl).mono_right ?_
  rw [← add_div, Nat.cast_add]

set_option maxRecDepth 4000 in
/-- Terminal sumcheck singleton-polynomial `scStepBad` bound `≤ (7 / 8) / 2 ^ 259`. -/
theorem fractionLE_termScStepBad_259 {m : ℕ} (P : Fp5Model[X])
    (polyOf : Fp5Model[X] → (Fin (m + 1) → Bool) → Fp5Model)
    (w : (Fin (m + 1) → Bool) → Fp5Model) (claim c0 c2 : Fp5Model) :
    FractionLE (scStepBad {P} polyOf w claim c0 c2) ((7 / 8 : ℝ) / (2 : ℝ) ^ 259) := by
  refine (fractionLE_termScStepBad P polyOf w claim c0 c2).mono_right ?_
  have h261 : (2 : ℝ) ^ 261 = 4 * (2 : ℝ) ^ 259 := by
    rw [show (261 : ℕ) = 2 + 259 by decide, pow_add]; norm_num
  have hT : (0 : ℝ) < (2 : ℝ) ^ 259 := pow_pos (by norm_num) 259
  rw [h261]
  generalize (2 : ℝ) ^ 259 = T at hT ⊢
  rw [div_le_div_iff₀ (by positivity) hT]
  linarith

/-- Combined sub-fold line-MCA + sumcheck-step bound `≤ (7 / 8) / 2 ^ 259` (`rc.subFoldOK259 s`). -/
theorem fractionLE_subFold_and_sc_259 {m : ℕ} (rc : WhirMCA.WhirRoundCert) (s : ℕ)
    (hsub : rc.subFoldOK259 s) (D' : Finset Fp5Model) (hD' : D'.card = rc.cert.n / 2 ^ s)
    (u₀ u₁ : Fp5Model → Fp5Model)
    (L₀ : Finset Fp5Model[X]) (hL₀ : L₀.card ≤ johnsonListBound rc.cert.n rc.cert.d rc.cert.thrLo)
    (polyOf : Fp5Model[X] → (Fin (m + 1) → Bool) → Fp5Model)
    (w : (Fin (m + 1) → Bool) → Fp5Model) (claim c0 c2 : Fp5Model) :
    FractionLE (fun α : Fp5Model =>
        lineFoldMcaBad D' (rc.cert.d / 2 ^ s) ((rc.cert.thrLo + 2 ^ s - 1) / 2 ^ s) u₀ u₁ α ∨
        scStepBad L₀ polyOf w claim c0 c2 α)
      ((7 / 8 : ℝ) / (2 : ℝ) ^ 259) := by
  have hJ : D'.card * (rc.cert.d / 2 ^ s - 1) < ((rc.cert.thrLo + 2 ^ s - 1) / 2 ^ s) ^ 2 := by
    rw [hD']; exact hsub.1
  obtain ⟨bad, hbad_card, hbad⟩ :=
    whir_line_fold_mca_fp5 D' (rc.cert.d / 2 ^ s) ((rc.cert.thrLo + 2 ^ s - 1) / 2 ^ s) hJ u₀ u₁
  rw [hD'] at hbad_card
  have hbad_le : bad.card ≤ rc.subLineMcaNum s := by
    unfold WhirRoundCert.subLineMcaNum
    calc bad.card
        ≤ CurveListCAProof.curveListThreshold (rc.cert.n / 2 ^ s) (rc.cert.d / 2 ^ s)
              ((rc.cert.thrLo + 2 ^ s - 1) / 2 ^ s) 2 +
            johnsonListBound (rc.cert.n / 2 ^ s) (rc.cert.d / 2 ^ s)
              ((rc.cert.thrLo + 2 ^ s - 1) / 2 ^ s) *
              (rc.cert.n / 2 ^ s - (rc.cert.thrLo + 2 ^ s - 1) / 2 ^ s) := hbad_card
      _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
  have hLine : FractionLE
      (lineFoldMcaBad D' (rc.cert.d / 2 ^ s) ((rc.cert.thrLo + 2 ^ s - 1) / 2 ^ s) u₀ u₁)
      ((rc.subLineMcaNum s : ℝ) / (Fintype.card Fp5Model : ℝ)) := by
    refine ⟨bad, ?_, ?_⟩
    · have hpos : (0 : ℝ) < Fintype.card Fp5Model := Nat.cast_pos.mpr Fintype.card_pos
      rw [div_mul_cancel₀ _ hpos.ne']; exact_mod_cast hbad_le
    · rintro α ⟨Q, hQ, B', hB'D, hB'A, hAg, hNo⟩
      by_contra hnot; exact hNo (hbad α hnot Q hQ B' hB'D hB'A hAg)
  have hSc := fractionLE_scStepBad L₀ hL₀ polyOf w claim c0 c2
  refine (hLine.or hSc).mono_right ?_
  rw [← add_div, ← Nat.cast_add]
  exact rc.subFold_err_le_259 hsub

/-- `shiftBatchBad` bound `≤ (1 / 32) / 2 ^ 259` (`rcNext.oodShiftOK259`). -/
theorem fractionLE_shiftBatchBad_259 {m1 q0 : ℕ} (hq200 : q0 + 3 ≤ 200)
    (rc1 : WhirMCA.WhirRoundCert) (hrc1 : rc1.oodShiftOK259)
    (L₁ : Finset Fp5Model[X]) (hL₁ : L₁.card ≤ johnsonListBound rc1.cert.n rc1.cert.d rc1.cert.thrLo)
    (wt3 : (Fin m1 → Bool) → Fp5Model)
    (claim1 ood1Pt0 ood1Val0 ood1Pt1 ood1Val1 : Fp5Model)
    (qPts qVals : Fin q0 → Fp5Model) :
    FractionLE (shiftBatchBad L₁ wt3 claim1 ood1Pt0 ood1Val0 ood1Pt1 ood1Val1 qPts qVals)
      ((1 / 32 : ℝ) / (2 : ℝ) ^ 259) := by
  let coeffs (P₁ : Fp5Model[X]) : Fin (q0 + 3) → Fp5Model := fun i =>
    if h0 : i.val = 0 then claim1 - whirClaimSum wt3 (polyTable m1 P₁)
    else if h1 : i.val = 1 then ood1Val0 - P₁.eval ood1Pt0
    else if h2 : i.val = 2 then ood1Val1 - P₁.eval ood1Pt1
    else qVals ⟨i.val - 3, by omega⟩ - P₁.eval (qPts ⟨i.val - 3, by omega⟩)
  let Q (P₁ : Fp5Model[X]) : Fp5Model[X] := polyOfCoeffs (coeffs P₁)
  have hu := fractionLE_poly_roots_union L₁ Q 200 fun P₁ _ =>
    (natDegree_polyOfCoeffs_le _).trans (by omega)
  refine (hu.mono_left ?_).mono_right ?_
  · rintro sr ⟨P₁, hP₁L, hne, hsum⟩
    refine ⟨P₁, hP₁L, ?_, ?_⟩
    · apply polyOfCoeffs_ne_zero_of_exists
      rcases hne with h0 | h1 | h2 | ⟨j, hj⟩
      · exact ⟨⟨0, by omega⟩, by simp [coeffs, sub_ne_zero.mpr h0]⟩
      · exact ⟨⟨1, by omega⟩, by simp [coeffs, sub_ne_zero.mpr h1]⟩
      · exact ⟨⟨2, by omega⟩, by simp [coeffs, sub_ne_zero.mpr h2]⟩
      · refine ⟨⟨3 + j.val, by omega⟩, ?_⟩
        have h3 : ¬ (3 + j.val = 0) := by omega
        have h4 : ¬ (3 + j.val = 1) := by omega
        have h5 : ¬ (3 + j.val = 2) := by omega
        simp only [coeffs, h3, h4, h5, ↓reduceDIte, Nat.add_sub_cancel_left]
        exact sub_ne_zero.mpr hj
    · rw [polyOfCoeffs_eval]
      have hsplit : ∑ i : Fin (q0 + 3), coeffs P₁ i * sr ^ i.val =
          (claim1 - whirClaimSum wt3 (polyTable m1 P₁)) +
          sr * (ood1Val0 - P₁.eval ood1Pt0) +
          sr ^ 2 * (ood1Val1 - P₁.eval ood1Pt1) +
          ∑ j : Fin q0, sr ^ (3 + j.val) * (qVals j - P₁.eval (qPts j)) := by
        have hsucc3 : ∀ (f : Fin (q0 + 3) → Fp5Model),
            ∑ i : Fin (q0 + 3), f i =
              f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ +
              ∑ j : Fin q0, f ⟨3 + j.val, by omega⟩ := fun f => by
          let e : Fin (3 + q0) ≃ Fin (q0 + 3) := finCongr (by omega)
          rw [← Equiv.sum_comp e, Fin.sum_univ_add, Fin.sum_univ_three]
          have h0 : f (e (Fin.castAdd q0 0)) = f ⟨0, by omega⟩ := congrArg f (Fin.ext rfl)
          have h1 : f (e (Fin.castAdd q0 1)) = f ⟨1, by omega⟩ := congrArg f (Fin.ext rfl)
          have h2 : f (e (Fin.castAdd q0 2)) = f ⟨2, by omega⟩ := congrArg f (Fin.ext rfl)
          have hrest : ∑ i : Fin q0, f (e (Fin.natAdd 3 i)) =
              ∑ j : Fin q0, f ⟨3 + j.val, by omega⟩ :=
            Finset.sum_congr rfl fun j _ => congrArg f (Fin.ext rfl)
          rw [h0, h1, h2, hrest]
        rw [hsucc3]
        simp only [coeffs, ↓reduceDIte, pow_zero, mul_one, pow_one,
          show ¬ (1 = 0) by omega, show ¬ (2 = 0) by omega, show ¬ (2 = 1) by omega]
        congr 1
        · ring
        · refine Finset.sum_congr rfl fun j _ => ?_
          have h3 : ¬ (3 + j.val = 0) := by omega
          have h4 : ¬ (3 + j.val = 1) := by omega
          have h5 : ¬ (3 + j.val = 2) := by omega
          simp only [h3, h4, h5, ↓reduceDIte, Nat.add_sub_cancel_left, mul_comm]
      rw [hsplit, hsum]
  · calc (((200 * L₁.card : ℕ) : ℝ) / (Fintype.card Fp5Model : ℝ))
        ≤ (((200 * johnsonListBound rc1.cert.n rc1.cert.d rc1.cert.thrLo : ℕ) : ℝ) /
            (Fintype.card Fp5Model : ℝ)) := by gcongr
      _ ≤ (1 / 32 : ℝ) / (2 : ℝ) ^ 259 := rc1.shift_err_le_1_32_259 hrc1

theorem err_xof5_le_1_32_259 :
    (5 : ℝ) / (2 : ℝ) ^ 384 ≤ (1 / 32 : ℝ) / (2 : ℝ) ^ 259 :=
  div_two_pow_le_div (k := 125) (by omega)
    (le_trans (by norm_num : (32 : ℝ) * 5 ≤ (2 : ℝ) ^ 8)
      (pow_le_pow_right₀ (by norm_num) (by omega))) (by norm_num)

theorem err_xof10_le_1_32_259 :
    (10 : ℝ) / (2 : ℝ) ^ 384 ≤ (1 / 32 : ℝ) / (2 : ℝ) ^ 259 :=
  div_two_pow_le_div (k := 125) (by omega)
    (le_trans (by norm_num : (32 : ℝ) * 10 ≤ (2 : ℝ) ^ 9)
      (pow_le_pow_right₀ (by norm_num) (by omega))) (by norm_num)

theorem err_20_288_le_1_32_259 :
    (20 : ℝ) / (2 : ℝ) ^ 288 ≤ (1 / 32 : ℝ) / (2 : ℝ) ^ 259 :=
  div_two_pow_le_div (k := 29) (by omega)
    (le_trans (by norm_num : (32 : ℝ) * 20 ≤ (2 : ℝ) ^ 10)
      (pow_le_pow_right₀ (by norm_num) (by omega))) (by norm_num)

theorem err_seven_eighths_plus_xof5_259 :
    (7 / 8 : ℝ) / (2 : ℝ) ^ 259 + 5 / (2 : ℝ) ^ 384 ≤ (15 / 16 : ℝ) / (2 : ℝ) ^ 259 := by
  have h1 := err_xof5_le_1_32_259
  have hT : (0 : ℝ) ≤ (2 : ℝ) ^ 259 := pow_nonneg (by norm_num) 259
  have h2 : (7 / 8 : ℝ) / (2 : ℝ) ^ 259 + (1 / 32 : ℝ) / (2 : ℝ) ^ 259 ≤
      (15 / 16 : ℝ) / (2 : ℝ) ^ 259 := by
    rw [← add_div]; exact div_le_div_of_nonneg_right (by norm_num) hT
  exact (add_le_add le_rfl h1).trans h2

theorem err_seven_eighths_plus_xof10_288_259 :
    (7 / 8 : ℝ) / (2 : ℝ) ^ 259 + 10 / (2 : ℝ) ^ 384 + 20 / (2 : ℝ) ^ 288 ≤
      (15 / 16 : ℝ) / (2 : ℝ) ^ 259 := by
  have h1 := err_xof10_le_1_32_259
  have h2 := err_20_288_le_1_32_259
  have hT : (0 : ℝ) ≤ (2 : ℝ) ^ 259 := pow_nonneg (by norm_num) 259
  have h3 : (7 / 8 : ℝ) / (2 : ℝ) ^ 259 + (1 / 32 : ℝ) / (2 : ℝ) ^ 259 +
      (1 / 32 : ℝ) / (2 : ℝ) ^ 259 ≤ (15 / 16 : ℝ) / (2 : ℝ) ^ 259 := by
    rw [← add_div, ← add_div]; exact div_le_div_of_nonneg_right (by norm_num) hT
  exact (add_le_add (add_le_add le_rfl h1) h2).trans h3

theorem err_seven_eighths_plus_shift_xof5_259 :
    (7 / 8 : ℝ) / (2 : ℝ) ^ 259 + ((1 / 32 : ℝ) / (2 : ℝ) ^ 259 + 5 / (2 : ℝ) ^ 384) ≤
      (15 / 16 : ℝ) / (2 : ℝ) ^ 259 := by
  have h1 := err_xof5_le_1_32_259
  have hT : (0 : ℝ) ≤ (2 : ℝ) ^ 259 := pow_nonneg (by norm_num) 259
  have h2 : (7 / 8 : ℝ) / (2 : ℝ) ^ 259 + ((1 / 32 : ℝ) / (2 : ℝ) ^ 259 +
      (1 / 32 : ℝ) / (2 : ℝ) ^ 259) ≤ (15 / 16 : ℝ) / (2 : ℝ) ^ 259 := by
    rw [← add_div, ← add_div]; exact div_le_div_of_nonneg_right (by norm_num) hT
  exact (add_le_add le_rfl (add_le_add le_rfl h1)).trans h2

/-- 3-step backwards coset-fold reconstruction consuming `subFoldOK259` (only needs `d' ≤ A'`). -/
theorem whir_three_fold_reconstruct_259 {rc0 : WhirMCA.WhirRoundCert}
    {logDom logLeaves : ℕ} (hdom : logDom = logLeaves + 3) (h32 : logDom ≤ 32)
    (hκ3 : 3 ≤ rc0.cert.κ)
    (hs1 : rc0.subFoldOK259 1) (hs2 : rc0.subFoldOK259 2) (hs3 : rc0.subFoldOK259 3)
    (w₀ : Fp5Model → Fp5Model) (α0 α1 α2 : Fp5Model)
    {P₁ : Fp5Model[X]} (hP₁ : P₁.degree < (rc0.cert.d / 8 : ℕ))
    {B_leaf : Finset (Fin (2 ^ logLeaves))} (hBcard : rc0.cert.thrLo ≤ 8 * B_leaf.card)
    (hagree3 : ∀ idx ∈ B_leaf,
      foldWordStep α2 (foldWordStep α1 (foldWordStep α0 w₀ (cosetRep1 logDom logLeaves))
        (cosetRep2 logDom logLeaves)) (cosetRep3 logDom logLeaves)
        (cosetDom3Pt logDom logLeaves idx) = P₁.eval (cosetDom3Pt logDom logLeaves idx)) :
    let w₁ := foldWordStep α0 w₀ (cosetRep1 logDom logLeaves)
    let w₂ := foldWordStep α1 w₁ (cosetRep2 logDom logLeaves)
    lineFoldMcaBad (cosetDom1 logDom logLeaves) (rc0.cert.d / 2) ((rc0.cert.thrLo + 1) / 2)
      (evenWord w₀ (cosetRep1 logDom logLeaves)) (oddWord w₀ (cosetRep1 logDom logLeaves)) α0 ∨
    lineFoldMcaBad (cosetDom2 logDom logLeaves) (rc0.cert.d / 4) ((rc0.cert.thrLo + 3) / 4)
      (evenWord w₁ (cosetRep2 logDom logLeaves)) (oddWord w₁ (cosetRep2 logDom logLeaves)) α1 ∨
    lineFoldMcaBad (cosetDom3 logDom logLeaves) (rc0.cert.d / 8) ((rc0.cert.thrLo + 7) / 8)
      (evenWord w₂ (cosetRep3 logDom logLeaves)) (oddWord w₂ (cosetRep3 logDom logLeaves)) α2 ∨
    ∃ (P₀ : Fp5Model[X]) (B₀ : Finset Fp5Model),
      P₀.degree < rc0.cert.d ∧ B₀ ⊆ cosetDom0 logDom logLeaves ∧ rc0.cert.thrLo ≤ B₀.card ∧
      (∀ x ∈ B₀, w₀ x = P₀.eval x) ∧
      foldPoly α2 (foldPoly α1 (foldPoly α0 P₀)) = P₁ := by
  intro w₁ w₂
  have hd_div8 : 8 ∣ rc0.cert.d := by
    unfold WhirCert.d
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hκ3
    rw [hm, pow_add]; exact ⟨2 ^ m, by ring⟩
  have hd4 : 2 * (rc0.cert.d / 8) = rc0.cert.d / 4 := by obtain ⟨t, ht⟩ := hd_div8; omega
  have hd2 : 2 * (rc0.cert.d / 4) = rc0.cert.d / 2 := by obtain ⟨t, ht⟩ := hd_div8; omega
  have hd1 : 2 * (rc0.cert.d / 2) = rc0.cert.d := by obtain ⟨t, ht⟩ := hd_div8; omega
  let B3 : Finset Fp5Model := B_leaf.image (cosetDom3Pt logDom logLeaves)
  have hB3_sub : B3 ⊆ cosetDom3 logDom logLeaves := by
    intro y hy; rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  have hB3_card : B3.card = B_leaf.card := Finset.card_image_of_injective _ (cosetDom3Pt_inj hdom h32)
  have hB3_ge : (rc0.cert.thrLo + 7) / 8 ≤ B3.card := by rw [hB3_card]; omega
  have hsq3 : ∀ y ∈ cosetDom3 logDom logLeaves, (cosetRep3 logDom logLeaves y) ^ 2 = y := by
    intro y hy; rcases Finset.mem_image.mp hy with ⟨idx, _, rfl⟩
    rw [cosetRep3_apply hdom h32 idx]; rfl
  have hnz3 : ∀ y ∈ cosetDom3 logDom logLeaves, cosetRep3 logDom logLeaves y ≠ 0 := by
    intro y hy; rcases Finset.mem_image.mp hy with ⟨idx, _, rfl⟩
    rw [cosetRep3_apply hdom h32 idx]; exact cosetDom2Pt_ne_zero hdom h32 idx 0
  have hA3 : rc0.cert.d / 8 ≤ (rc0.cert.thrLo + 7) / 8 := by
    have h := hs3.2.1; change rc0.cert.d / 8 ≤ (rc0.cert.thrLo + 8 - 1) / 8 at h
    have heq : rc0.cert.thrLo + 8 - 1 = rc0.cert.thrLo + 7 := by omega
    rwa [heq] at h
  rcases whir_line_fold_reconstruct hA3 hsq3 hnz3 w₂ α2 hP₁ hB3_sub hB3_ge
      (fun y hy => by rcases Finset.mem_image.mp hy with ⟨i, hi, rfl⟩; exact hagree3 i hi) with
    hbad3 | ⟨P_mid2, hPm2Deg, hPm2Ag, hPm2Fold⟩
  · exact Or.inr (Or.inr (Or.inl ⟨P₁, hP₁, B3, hB3_sub, hB3_ge,
      fun y hy => by rcases Finset.mem_image.mp hy with ⟨i, hi, rfl⟩; exact hagree3 i hi, hbad3⟩))
  · rw [hd4] at hPm2Deg
    let B2 : Finset Fp5Model := (B_leaf ×ˢ (Finset.univ : Finset (Fin 2))).image
      fun p => cosetDom2Pt logDom logLeaves p.1 p.2
    have hB2_sub : B2 ⊆ cosetDom2 logDom logLeaves := by
      intro y hy; rcases Finset.mem_image.mp hy with ⟨p, _, rfl⟩
      exact Finset.mem_image.mpr ⟨p, Finset.mem_univ _, rfl⟩
    have hB2_card : B2.card = 2 * B_leaf.card := by
      rw [Finset.card_image_of_injective _ (cosetDom2Pt_inj hdom h32), Finset.card_product,
        Finset.card_univ, Fintype.card_fin, mul_comm]
    have hB2_ge : (rc0.cert.thrLo + 3) / 4 ≤ B2.card := by rw [hB2_card]; omega
    have hB2_ag : ∀ y ∈ B2, w₂ y = P_mid2.eval y := by
      intro y hy; rcases Finset.mem_image.mp hy with ⟨⟨idx, k⟩, hp, rfl⟩
      have hi : idx ∈ B_leaf := (Finset.mem_product.mp hp).1
      obtain ⟨h0, h1⟩ := hPm2Ag _ (Finset.mem_image.mpr ⟨idx, hi, rfl⟩)
      rw [cosetRep3_apply hdom h32 idx] at h0 h1
      by_cases hk0 : k.val = 0
      · have hk : k = 0 := Fin.ext hk0; rw [hk]; exact h0
      · have hk : k = 1 := Fin.ext (by omega); rw [hk, cosetDom2Pt_one_eq_neg]; exact h1
    have hsq2 : ∀ y ∈ cosetDom2 logDom logLeaves, (cosetRep2 logDom logLeaves y) ^ 2 = y := by
      intro y hy; rcases Finset.mem_image.mp hy with ⟨⟨idx, k⟩, _, rfl⟩
      rw [cosetRep2_apply hdom h32 idx k]; rfl
    have hnz2 : ∀ y ∈ cosetDom2 logDom logLeaves, cosetRep2 logDom logLeaves y ≠ 0 := by
      intro y hy; rcases Finset.mem_image.mp hy with ⟨⟨idx, k⟩, _, rfl⟩
      rw [cosetRep2_apply hdom h32 idx k]; exact cosetDom1Pt_ne_zero hdom h32 idx _
    have hA2 : rc0.cert.d / 4 ≤ (rc0.cert.thrLo + 3) / 4 := by
      have h := hs2.2.1; change rc0.cert.d / 4 ≤ (rc0.cert.thrLo + 4 - 1) / 4 at h
      have heq : rc0.cert.thrLo + 4 - 1 = rc0.cert.thrLo + 3 := by omega
      rwa [heq] at h
    rcases whir_line_fold_reconstruct hA2 hsq2 hnz2 w₁ α1 hPm2Deg hB2_sub hB2_ge hB2_ag with
      hbad2 | ⟨P_mid1, hPm1Deg, hPm1Ag, hPm1Fold⟩
    · exact Or.inr (Or.inl ⟨P_mid2, hPm2Deg, B2, hB2_sub, hB2_ge, hB2_ag, hbad2⟩)
    · rw [hd2] at hPm1Deg
      let B1 : Finset Fp5Model := (B_leaf ×ˢ (Finset.univ : Finset (Fin 4))).image
        fun p => cosetDom1Pt logDom logLeaves p.1 p.2
      have hB1_sub : B1 ⊆ cosetDom1 logDom logLeaves := by
        intro y hy; rcases Finset.mem_image.mp hy with ⟨p, _, rfl⟩
        exact Finset.mem_image.mpr ⟨p, Finset.mem_univ _, rfl⟩
      have hB1_card : B1.card = 4 * B_leaf.card := by
        rw [Finset.card_image_of_injective _ (cosetDom1Pt_inj hdom h32), Finset.card_product,
          Finset.card_univ, Fintype.card_fin, mul_comm]
      have hB1_ge : (rc0.cert.thrLo + 1) / 2 ≤ B1.card := by rw [hB1_card]; omega
      have hB1_ag : ∀ y ∈ B1, w₁ y = P_mid1.eval y := by
        intro y hy; rcases Finset.mem_image.mp hy with ⟨⟨idx, j⟩, hp, rfl⟩
        have hi : idx ∈ B_leaf := (Finset.mem_product.mp hp).1
        let k : Fin 2 := ⟨j.val / 2, by omega⟩
        obtain ⟨h0, h1⟩ := hPm1Ag _
          (Finset.mem_image.mpr ⟨(idx, k), Finset.mem_product.mpr ⟨hi, Finset.mem_univ _⟩, rfl⟩)
        rw [cosetRep2_apply hdom h32 idx k] at h0 h1
        by_cases hpar : j.val % 2 = 0
        · have hj : j = ⟨2 * k.val, by omega⟩ := Fin.ext (by dsimp [k]; omega); rw [hj]; exact h0
        · have hj : j = ⟨2 * k.val + 1, by omega⟩ := Fin.ext (by dsimp [k]; omega)
          rw [hj, cosetDom1Pt_odd_eq_neg]; exact h1
      have hsq1 : ∀ y ∈ cosetDom1 logDom logLeaves, (cosetRep1 logDom logLeaves y) ^ 2 = y := by
        intro y hy; rcases Finset.mem_image.mp hy with ⟨⟨idx, j⟩, _, rfl⟩
        rw [cosetRep1_apply hdom h32 idx j]; rfl
      have hnz1 : ∀ y ∈ cosetDom1 logDom logLeaves, cosetRep1 logDom logLeaves y ≠ 0 := by
        intro y hy; rcases Finset.mem_image.mp hy with ⟨⟨idx, j⟩, _, rfl⟩
        rw [cosetRep1_apply hdom h32 idx j]; exact cosetDom0Pt_ne_zero hdom h32 idx _
      have hA1 : rc0.cert.d / 2 ≤ (rc0.cert.thrLo + 1) / 2 := by
        have h := hs1.2.1; change rc0.cert.d / 2 ≤ (rc0.cert.thrLo + 2 - 1) / 2 at h
        have heq : rc0.cert.thrLo + 2 - 1 = rc0.cert.thrLo + 1 := by omega
        rwa [heq] at h
      rcases whir_line_fold_reconstruct hA1 hsq1 hnz1 w₀ α0 hPm1Deg hB1_sub hB1_ge hB1_ag with
        hbad1 | ⟨P₀, hP₀Deg, hP₀Ag, hP₀Fold⟩
      · exact Or.inl ⟨P_mid1, hPm1Deg, B1, hB1_sub, hB1_ge, hB1_ag, hbad1⟩
      · rw [hd1] at hP₀Deg
        let B₀ : Finset Fp5Model := (B_leaf ×ˢ (Finset.univ : Finset (Fin 8))).image
          fun p => cosetDom0Pt logDom logLeaves p.1 p.2
        have hB₀_sub : B₀ ⊆ cosetDom0 logDom logLeaves := by
          intro x hx; rcases Finset.mem_image.mp hx with ⟨p, _, rfl⟩
          exact Finset.mem_image.mpr ⟨p, Finset.mem_univ _, rfl⟩
        have hB₀_card : B₀.card = 8 * B_leaf.card := by
          rw [Finset.card_image_of_injective _ (cosetDom0Pt_inj hdom h32), Finset.card_product,
            Finset.card_univ, Fintype.card_fin, mul_comm]
        have hB₀_ag : ∀ x ∈ B₀, w₀ x = P₀.eval x := by
          intro x hx; rcases Finset.mem_image.mp hx with ⟨⟨idx, u⟩, hp, rfl⟩
          have hi : idx ∈ B_leaf := (Finset.mem_product.mp hp).1
          let j : Fin 4 := ⟨u.val / 2, by omega⟩
          obtain ⟨h0, h1⟩ := hP₀Ag _
            (Finset.mem_image.mpr ⟨(idx, j), Finset.mem_product.mpr ⟨hi, Finset.mem_univ _⟩, rfl⟩)
          rw [cosetRep1_apply hdom h32 idx j] at h0 h1
          by_cases hpar : u.val % 2 = 0
          · have hu : u = ⟨2 * j.val, by omega⟩ := Fin.ext (by dsimp [j]; omega); rw [hu]; exact h0
          · have hu : u = ⟨2 * j.val + 1, by omega⟩ := Fin.ext (by dsimp [j]; omega)
            rw [hu, cosetDom0Pt_odd_eq_neg]; exact h1
        refine Or.inr (Or.inr (Or.inr ⟨P₀, B₀, hP₀Deg, hB₀_sub, by rw [hB₀_card]; exact hBcard,
          hB₀_ag, ?_⟩))
        rw [hP₀Fold, hPm1Fold, hPm2Fold]

/-! ## 6. Extra-Mask (`verifyWhirZkWithWeightWith`, `F9 05`) Multilinear Weights & Bad Events -/

/-- Extended evaluation point `(evalPoint, msbCoord)` in `Fin ctx.m0 → Fp5Model` for
`verifyWhirZkWithWeightWith ... (some em)`. -/
def WhirQromGenCtx.evalPtWithMsb (ctx : WhirQromGenCtx) (msbCoord : GoldilocksExt5) :
    Fin ctx.m0 → Fp5Model :=
  arrayToFinExt5 ctx.m0 (ctx.evalPointArr.push msbCoord)

/-- Boolean-hypercube table on `Fin m0 → Bool` for an MSB-half sparse weight vector
`msbWeights : Array GoldilocksExt5` supported on `2 ^ (m0 - 1) + off` (`off < msbWeights.size`):
assigns `msbWeights[off].toModel` when `natOfBits b = 2 ^ (m0 - 1) + off` and `0` otherwise. -/
noncomputable def msbSparseWeightTable {m0 : ℕ} (msbWeights : Array GoldilocksExt5) :
    (Fin m0 → Bool) → Fp5Model :=
  fun b =>
    if h : 1 ≤ m0 ∧ 2 ^ (m0 - 1) ≤ natOfBits b ∧ natOfBits b - 2 ^ (m0 - 1) < msbWeights.size then
      GoldilocksExt5.toModel (msbWeights[natOfBits b - 2 ^ (m0 - 1)]'h.2.2)
    else 0

private theorem natOfBits_cons {m : ℕ} (b0 : Bool) (b : Fin m → Bool) :
    natOfBits (Fin.cons b0 b) = (if b0 then 1 else 0) + 2 * natOfBits b := by
  unfold natOfBits
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_zero, pow_zero, Fin.val_succ, pow_succ']
  rw [Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => by cases b i <;> simp

theorem testBit_natOfBits : ∀ {m : ℕ} (b : Fin m → Bool) (i : Fin m),
    (natOfBits b).testBit i.val = b i
  | 0, _, i => Fin.elim0 i
  | m + 1, b, i => by
    have hb : b = Fin.cons (b 0) (b ∘ Fin.succ) := by
      funext j; refine Fin.cases rfl (fun _ => rfl) j
    rw [hb, natOfBits_cons]
    refine Fin.cases ?_ ?_ i
    · cases b 0 <;> simp [Nat.testBit_zero]
    · intro j
      simp only [Fin.cons_succ, Function.comp_apply, Fin.val_succ]
      rw [Nat.testBit_succ]
      have hdiv : ((if b 0 then 1 else 0) + 2 * natOfBits (b ∘ Fin.succ)) / 2 =
          natOfBits (b ∘ Fin.succ) := by
        cases b 0 <;> simp; omega
      rw [hdiv]
      exact testBit_natOfBits (b ∘ Fin.succ) j

/-- Exact alignment between `Multilinear.eqPoly` and `Exec.Hop4AirSound.eqPointBitWeight` on `{0, 1}^{m0}`. -/
theorem eqPoly_bool_eq_eqPointBitWeight {m0 : ℕ} (fullPoint : Array GoldilocksExt5)
    (hfp : fullPoint.size = m0) (b : Fin m0 → Bool) :
    eqPoly (fun i => bitF (b i)) (arrayToFinExt5 m0 fullPoint) =
      Exec.Hop4AirSound.eqPointBitWeight fullPoint (natOfBits b) := by
  unfold eqPoly Exec.Hop4AirSound.eqPointBitWeight arrayToFinExt5
  let e : Fin m0 ≃ Fin fullPoint.size := finCongr hfp.symm
  rw [← Fintype.prod_equiv e
    (fun i => Exec.Hop4AirSound.eqBitModel (GoldilocksExt5.toModel (fullPoint[e i]))
      ((natOfBits b).testBit (e i).val))
    (fun j => Exec.Hop4AirSound.eqBitModel (GoldilocksExt5.toModel (fullPoint[j]))
      ((natOfBits b).testBit j.val))
    (fun _ => rfl)]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hlt : i.val < fullPoint.size := by omega
  have hget : fullPoint[i.val]! = fullPoint[e i] := by
    change fullPoint[i.val]! = fullPoint[i.val]'hlt
    exact getElem!_pos fullPoint i.val hlt
  have hbit : (natOfBits b).testBit (e i).val = b i := by
    change (natOfBits b).testBit i.val = b i
    exact testBit_natOfBits b i
  rw [hget, hbit]
  cases hb : b i <;> simp [Exec.Hop4AirSound.eqBitModel, bitF, hb] <;> rfl

private theorem sum_msbSparseWeightTable {m0 : ℕ} (hm0 : 1 ≤ m0)
    (msbWeights : Array GoldilocksExt5) (hsz : msbWeights.size ≤ 2 ^ (m0 - 1))
    (g : ℕ → Fp5Model) :
    (∑ b : Fin m0 → Bool, msbSparseWeightTable msbWeights b * g (natOfBits b)) =
      ∑ off : Fin msbWeights.size,
        GoldilocksExt5.toModel (msbWeights[off]) * g (2 ^ (m0 - 1) + off.val) := by
  have h2m : 2 ^ (m0 - 1) + 2 ^ (m0 - 1) = 2 ^ m0 := by
    have hmEq : m0 = (m0 - 1) + 1 := by omega
    conv_rhs => rw [hmEq, pow_succ]
    omega
  let eBits : (Fin m0 → Bool) ≃ Fin (2 ^ m0) :=
    Equiv.ofBijective (fun b => ⟨natOfBits b, natOfBits_lt b⟩)
      ⟨fun _ _ h => natOfBits_injective (congrArg Fin.val h), natOfBits_surj m0⟩
  rw [Fintype.sum_equiv eBits
    (fun b => msbSparseWeightTable msbWeights b * g (natOfBits b))
    (fun k =>
      (if h : 1 ≤ m0 ∧ 2 ^ (m0 - 1) ≤ k.val ∧ k.val - 2 ^ (m0 - 1) < msbWeights.size then
        GoldilocksExt5.toModel (msbWeights[k.val - 2 ^ (m0 - 1)]'h.2.2)
       else 0) * g k.val)
    (fun b => by unfold msbSparseWeightTable; rfl)]
  let emb : Fin msbWeights.size ↪ Fin (2 ^ m0) :=
    ⟨fun off => ⟨2 ^ (m0 - 1) + off.val, by have := off.isLt; omega⟩,
     fun a b hab => Fin.ext (by have := congrArg Fin.val hab; dsimp at this; omega)⟩
  have hemb : ∀ off : Fin msbWeights.size, (emb off).val = 2 ^ (m0 - 1) + off.val := fun _ => rfl
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb))]
  · rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun off _ => ?_
    have hcond : 1 ≤ m0 ∧ 2 ^ (m0 - 1) ≤ (emb off).val ∧
        (emb off).val - 2 ^ (m0 - 1) < msbWeights.size := by
      refine ⟨hm0, by rw [hemb]; omega, ?_⟩
      rw [hemb, Nat.add_sub_cancel_left]
      exact off.isLt
    rw [dite_eq_left hcond]
    have hidx : (emb off).val - 2 ^ (m0 - 1) = off.val := by rw [hemb, Nat.add_sub_cancel_left]
    have hget : msbWeights[(emb off).val - 2 ^ (m0 - 1)]'hcond.2.2 = msbWeights[off] := by
      congr 1
    rw [hget]; rfl
  · intro k _ hkNot
    by_cases hcond : 1 ≤ m0 ∧ 2 ^ (m0 - 1) ≤ k.val ∧ k.val - 2 ^ (m0 - 1) < msbWeights.size
    · exfalso; apply hkNot
      refine Finset.mem_map.mpr ⟨⟨k.val - 2 ^ (m0 - 1), hcond.2.2⟩, Finset.mem_univ _, ?_⟩
      exact Fin.ext (by rw [hemb]; dsimp; omega)
    · rw [dite_eq_right hcond, zero_mul]

/-- Exact inner product of `msbSparseWeightTable msbWeights` with `polyTable m0 P`:
equals `Exec.Hop4AirSound.maskInner msbWeights (fun off => P.coeff (2 ^ (m0 - 1) + off))`! -/
theorem whirClaimSum_msbSparseWeightTable {m0 : ℕ} (hm0 : 1 ≤ m0)
    (msbWeights : Array GoldilocksExt5) (hsz : msbWeights.size ≤ 2 ^ (m0 - 1))
    (P : Fp5Model[X]) :
    whirClaimSum (msbSparseWeightTable msbWeights) (polyTable m0 P) =
      Exec.Hop4AirSound.maskInner msbWeights (fun off => P.coeff (2 ^ (m0 - 1) + off)) := by
  unfold whirClaimSum polyTable Exec.Hop4AirSound.maskInner
  exact sum_msbSparseWeightTable hm0 msbWeights hsz (fun k => P.coeff k)

/-- Exact multilinear evaluation of `msbSparseWeightTable msbWeights` at `fullPoint`:
equals `GoldilocksExt5.toModel sparseW` whenever `evalMsbSparseWeight msbWeights fullPoint = some sparseW`! -/
theorem mleEval_msbSparseWeightTable {m0 : ℕ} (hm0 : 1 ≤ m0) (hm0Le : m0 ≤ 65)
    (msbWeights fullPoint : Array GoldilocksExt5)
    (hfpSz : fullPoint.size = m0) (sparseW : GoldilocksExt5)
    (hsp : evalMsbSparseWeight msbWeights fullPoint = some sparseW) :
    Multilinear.mleEval (msbSparseWeightTable msbWeights) (arrayToFinExt5 m0 fullPoint) =
      GoldilocksExt5.toModel sparseW := by
  have ⟨_, hsz, heq⟩ :=
    Exec.Hop4AirSound.evalMsbSparseWeight_eq_msb_mle msbWeights fullPoint (by omega) sparseW hsp
  rw [hfpSz] at hsz heq
  rw [heq]
  unfold Multilinear.mleEval
  have hterm :
      (∑ b : Fin m0 → Bool,
        msbSparseWeightTable msbWeights b *
          eqPoly (fun i => bitF (b i)) (arrayToFinExt5 m0 fullPoint)) =
      ∑ b : Fin m0 → Bool,
        msbSparseWeightTable msbWeights b * Exec.Hop4AirSound.eqPointBitWeight fullPoint (natOfBits b) :=
    Finset.sum_congr rfl fun b _ => by rw [eqPoly_bool_eq_eqPointBitWeight fullPoint hfpSz b]
  rw [hterm]
  exact sum_msbSparseWeightTable hm0 msbWeights hsz (Exec.Hop4AirSound.eqPointBitWeight fullPoint)

/-- Round-0 combined multilinear weight for `verifyWhirZkWithWeightWith ... (some em)`:
`eq(b, extPt) + betaMask * msbSparseWeightTable msbWeights b + combRand * z0^{natOfBits b} + combRand^2 * z1^{natOfBits b}`. -/
noncomputable def whirWeight0WithMask {m0 : ℕ} (evalPt : Fin m0 → Fp5Model)
    (msbWeights : Array GoldilocksExt5) (betaMask combRand z0 z1 : Fp5Model) :
    (Fin m0 → Bool) → Fp5Model :=
  fun b =>
    eqPoly (fun i => bitF (b i)) evalPt +
    betaMask * msbSparseWeightTable msbWeights b +
    combRand * tensorBasis b (tensorPoint z0) +
    combRand ^ 2 * tensorBasis b (tensorPoint z1)

/-- Exact inner-product expansion of `whirClaimSum (whirWeight0WithMask ...) (polyTable m0 P)`. -/
theorem whirClaimSum_whirWeight0WithMask {m0 : ℕ} (hm0 : 1 ≤ m0)
    (evalPt : Fin m0 → Fp5Model) (msbWeights : Array GoldilocksExt5)
    (hsz : msbWeights.size ≤ 2 ^ (m0 - 1))
    (betaMask combRand z0 z1 : Fp5Model) {P : Fp5Model[X]} (hP : P.degree < (2 ^ m0 : ℕ)) :
    whirClaimSum (whirWeight0WithMask evalPt msbWeights betaMask combRand z0 z1) (polyTable m0 P) =
      (Multilinear.mleEval (polyTable m0 P) evalPt +
        betaMask * Exec.Hop4AirSound.maskInner msbWeights (fun off => P.coeff (2 ^ (m0 - 1) + off))) +
      combRand * P.eval z0 +
      combRand ^ 2 * P.eval z1 := by
  unfold whirClaimSum whirWeight0WithMask
  have hterm : ∀ b : Fin m0 → Bool,
      (eqPoly (fun i => bitF (b i)) evalPt +
        betaMask * msbSparseWeightTable msbWeights b +
        combRand * tensorBasis b (tensorPoint z0) +
        combRand ^ 2 * tensorBasis b (tensorPoint z1)) * polyTable m0 P b =
      (polyTable m0 P b * eqPoly (fun i => bitF (b i)) evalPt +
        betaMask * (msbSparseWeightTable msbWeights b * polyTable m0 P b)) +
      combRand * (polyTable m0 P b * tensorBasis b (tensorPoint z0)) +
      combRand ^ 2 * (polyTable m0 P b * tensorBasis b (tensorPoint z1)) :=
    fun b => by ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hms := whirClaimSum_msbSparseWeightTable hm0 msbWeights hsz P
  unfold whirClaimSum at hms
  rw [hms, eval_eq_tensorEval_polyTable hP z0, eval_eq_tensorEval_polyTable hP z1]
  rfl

/-- Exact MLE of `whirWeight0WithMask` at `fullPoint` (`fullPoint.size = m0`, `1 ≤ m0 ≤ 65`). -/
theorem mleEval_whirWeight0WithMask {m0 : ℕ} (hm0 : 1 ≤ m0) (hm0Le : m0 ≤ 65)
    (evalPt : Fin m0 → Fp5Model) (msbWeights fullPoint : Array GoldilocksExt5)
    (hfpSz : fullPoint.size = m0) (sparseW : GoldilocksExt5)
    (hsp : evalMsbSparseWeight msbWeights fullPoint = some sparseW)
    (betaMask combRand z0 z1 : Fp5Model) :
    Multilinear.mleEval (whirWeight0WithMask evalPt msbWeights betaMask combRand z0 z1)
        (arrayToFinExt5 m0 fullPoint) =
      eqPoly evalPt (arrayToFinExt5 m0 fullPoint) +
      betaMask * GoldilocksExt5.toModel sparseW +
      combRand * (∏ j : Fin m0, ((1 - arrayToFinExt5 m0 fullPoint j) +
        arrayToFinExt5 m0 fullPoint j * z0 ^ (2 ^ j.val))) +
      combRand ^ 2 * (∏ j : Fin m0, ((1 - arrayToFinExt5 m0 fullPoint j) +
        arrayToFinExt5 m0 fullPoint j * z1 ^ (2 ^ j.val))) := by
  set s := arrayToFinExt5 m0 fullPoint
  unfold Multilinear.mleEval whirWeight0WithMask
  have hterm : ∀ b : Fin m0 → Bool,
      (eqPoly (fun i => bitF (b i)) evalPt +
        betaMask * msbSparseWeightTable msbWeights b +
        combRand * tensorBasis b (tensorPoint z0) +
        combRand ^ 2 * tensorBasis b (tensorPoint z1)) * eqPoly (fun i => bitF (b i)) s =
      eqPoly (fun i => bitF (b i)) evalPt * eqPoly (fun i => bitF (b i)) s +
      betaMask * (msbSparseWeightTable msbWeights b * eqPoly (fun i => bitF (b i)) s) +
      combRand * (tensorBasis b (tensorPoint z0) * eqPoly (fun i => bitF (b i)) s) +
      combRand ^ 2 * (tensorBasis b (tensorPoint z1) * eqPoly (fun i => bitF (b i)) s) :=
    fun b => by ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  change Multilinear.mleEval (fun b => eqPoly (fun i => bitF (b i)) evalPt) s +
      betaMask * Multilinear.mleEval (msbSparseWeightTable msbWeights) s +
      combRand * Multilinear.mleEval (fun b => tensorBasis b (tensorPoint z0)) s +
      combRand ^ 2 * Multilinear.mleEval (fun b => tensorBasis b (tensorPoint z1)) s = _
  rw [mleEval_eqPoly, mleEval_msbSparseWeightTable hm0 hm0Le msbWeights fullPoint hfpSz sparseW hsp,
    mleEval_tensorBasis_tensorPoint, mleEval_tensorBasis_tensorPoint]

/-- Generalized linear-functional column claim-peeling bad event on `tupleJohnsonList D d A m u`:
holds for any scalar functional `evalFn : Fp5Model[X] → Fp5Model` (instantiated with both
`mleEval · extPt` and `maskInner msbWeights (hiCoeffs ·)`). -/
def colLinClaimBad (D : Finset Fp5Model) (d A m : ℕ)
    (u : Fin m → Fp5Model → Fp5Model) (evalFn : Fp5Model[X] → Fp5Model)
    (targs : Fin m → Fp5Model) (β : Fp5Model) : Prop :=
  ∃ v ∈ tupleJohnsonList D d A m u,
    (∃ k : Fin m, evalFn (v k) ≠ targs k) ∧
    ∑ k : Fin m, β ^ k.val * evalFn (v k) = ∑ k : Fin m, β ^ k.val * targs k

theorem fractionLE_colLinClaimBad_259 (rc : WhirMCA.WhirRoundCert)
    (hrc : rc.QromOK) (m : ℕ) (D : Finset Fp5Model) (hD : D.card = rc.cert.n)
    (u : Fin m → Fp5Model → Fp5Model) (evalFn : Fp5Model[X] → Fp5Model)
    (targs : Fin m → Fp5Model) :
    FractionLE (colLinClaimBad D rc.cert.d rc.cert.thrLo m u evalFn targs)
      ((((m - 1) * johnsonListBound rc.cert.n rc.cert.d rc.cert.thrLo : ℕ) : ℝ) /
        (Fintype.card Fp5Model : ℝ)) := by
  have hJ : D.card * (rc.cert.d - 1) < rc.cert.thrLo ^ 2 := by rw [hD]; exact hrc.2.1
  let L := tupleJohnsonList D rc.cert.d rc.cert.thrLo m u
  have hLcard : L.card ≤ johnsonListBound rc.cert.n rc.cert.d rc.cert.thrLo := by
    rw [← hD]; exact tupleJohnsonList_card_le hJ u
  let Q : (Fin m → Fp5Model[X]) → Fp5Model[X] := fun v =>
    polyOfCoeffs (fun k : Fin m => evalFn (v k) - targs k)
  have hu := fractionLE_poly_roots_union L Q (m - 1) (fun v _ => natDegree_polyOfCoeffs_le _)
  refine (hu.mono_left ?_).mono_right ?_
  · rintro β ⟨v, hvL, ⟨k, hk⟩, hsum⟩
    refine ⟨v, hvL, polyOfCoeffs_ne_zero_of_exists ⟨k, sub_ne_zero.mpr hk⟩, ?_⟩
    rw [polyOfCoeffs_eval]
    have : ∑ j : Fin m, (evalFn (v j) - targs j) * β ^ j.val =
        (∑ j : Fin m, β ^ j.val * evalFn (v j)) - ∑ j : Fin m, β ^ j.val * targs j := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [this, hsum, sub_self]
  · gcongr

/-- Combined multi-column curve-MCA + TWO linear-functional claim-peeling bad events (`mleEval`
and `maskInner`) with exact numerator `rc.colMcaNum m + 2 * (m - 1) * L_J`. -/
theorem fractionLE_colMcaBad_or_two_claims_259 (rc : WhirMCA.WhirRoundCert)
    (hrc : rc.QromOK) (m : ℕ) (D : Finset Fp5Model) (hD : D.card = rc.cert.n)
    (u : Fin m → Fp5Model → Fp5Model)
    (fn1 fn2 : Fp5Model[X] → Fp5Model) (targs1 targs2 : Fin m → Fp5Model) :
    FractionLE (fun β : Fp5Model =>
        colMcaBad D rc.cert.d rc.cert.thrLo m u β ∨
        colLinClaimBad D rc.cert.d rc.cert.thrLo m u fn1 targs1 β ∨
        colLinClaimBad D rc.cert.d rc.cert.thrLo m u fn2 targs2 β)
      (((rc.colMcaNum m + 2 * (m - 1) * johnsonListBound rc.cert.n rc.cert.d rc.cert.thrLo : ℕ) : ℝ) /
        (Fintype.card Fp5Model : ℝ)) := by
  have hJ : D.card * (rc.cert.d - 1) < rc.cert.thrLo ^ 2 := by rw [hD]; exact hrc.2.1
  obtain ⟨bad, hbad_card, hbad⟩ := whir_curve_mca_fp5 D rc.cert.d rc.cert.thrLo m hJ u
  rw [hD] at hbad_card
  have hMca : FractionLE (colMcaBad D rc.cert.d rc.cert.thrLo m u)
      ((rc.colMcaNum m : ℝ) / (Fintype.card Fp5Model : ℝ)) := by
    refine ⟨bad, ?_, ?_⟩
    · have hpos : (0 : ℝ) < Fintype.card Fp5Model := Nat.cast_pos.mpr Fintype.card_pos
      rw [div_mul_cancel₀ _ hpos.ne']; exact_mod_cast hbad_card
    · rintro β ⟨p, hp, B, hBD, hBA, hagree, hno⟩
      by_contra hnot; exact hno (hbad β hnot p hp B hBD hBA hagree)
  have hCl1 := fractionLE_colLinClaimBad_259 rc hrc m D hD u fn1 targs1
  have hCl2 := fractionLE_colLinClaimBad_259 rc hrc m D hD u fn2 targs2
  refine (hMca.or (hCl1.or hCl2)).mono_right ?_
  rw [← add_div, ← add_div]
  have hnat : (rc.colMcaNum m : ℝ) +
      (((m - 1) * johnsonListBound rc.cert.n rc.cert.d rc.cert.thrLo : ℕ) : ℝ) +
      (((m - 1) * johnsonListBound rc.cert.n rc.cert.d rc.cert.thrLo : ℕ) : ℝ) =
      ((rc.colMcaNum m + 2 * (m - 1) * johnsonListBound rc.cert.n rc.cert.d rc.cert.thrLo : ℕ) : ℝ) := by
    push_cast; ring
  rw [← add_assoc, hnat]

/-- Stage-1 `betaMask` claim-separation bad event on `singleJohnsonList` (`deg_β ≤ 1`,
numerator `1 * L_J`): separates `baseClaim = mleEval (polyTable m0 P) evalPt` AND
`extraClaim = maskInner msbWeights (fun off => P.coeff (2 ^ (m0 - 1) + off))`. -/
def betaMaskClaimBad {m0 : ℕ} (L : Finset Fp5Model[X]) (evalPt : Fin m0 → Fp5Model)
    (msbWeights : Array GoldilocksExt5) (baseClaim extraClaim : Fp5Model)
    (betaMask : Fp5Model) : Prop :=
  ∃ P ∈ L,
    (baseClaim ≠ Multilinear.mleEval (polyTable m0 P) evalPt ∨
     extraClaim ≠ Exec.Hop4AirSound.maskInner msbWeights (fun off => P.coeff (2 ^ (m0 - 1) + off))) ∧
    (baseClaim - Multilinear.mleEval (polyTable m0 P) evalPt) +
      betaMask * (extraClaim - Exec.Hop4AirSound.maskInner msbWeights (fun off => P.coeff (2 ^ (m0 - 1) + off))) = 0

theorem fractionLE_betaMaskClaimBad {m0 : ℕ} (L : Finset Fp5Model[X]) {Lmax : ℕ} (hL : L.card ≤ Lmax)
    (evalPt : Fin m0 → Fp5Model) (msbWeights : Array GoldilocksExt5)
    (baseClaim extraClaim : Fp5Model) :
    FractionLE (betaMaskClaimBad L evalPt msbWeights baseClaim extraClaim)
      (((1 * Lmax : ℕ) : ℝ) / (Fintype.card Fp5Model : ℝ)) := by
  let Q : Fp5Model[X] → Fp5Model[X] := fun P =>
    polyOfCoeffs ![baseClaim - Multilinear.mleEval (polyTable m0 P) evalPt,
      extraClaim - Exec.Hop4AirSound.maskInner msbWeights (fun off => P.coeff (2 ^ (m0 - 1) + off))]
  have hu := fractionLE_poly_roots_union L Q 1 (fun P _ => natDegree_polyOfCoeffs_le _)
  refine (hu.mono_left ?_).mono_right ?_
  · rintro β ⟨P, hPL, hne, hsum⟩
    refine ⟨P, hPL, ?_, ?_⟩
    · apply polyOfCoeffs_ne_zero_of_exists
      rcases hne with h0 | h1
      · exact ⟨0, sub_ne_zero.mpr h0⟩
      · exact ⟨1, sub_ne_zero.mpr h1⟩
    · rw [polyOfCoeffs_eval, Fin.sum_univ_two]
      simpa [pow_zero, pow_one, mul_comm] using hsum
  · gcongr

/-- Round-2 `combRand` discrepancy-peeling bad event for `verifyWhirZkWithWeightWith`:
peels `batchedClaim` against `mleEval (polyTable m0 P) evalPt + betaMask * maskInner msbWeights (hiCoeffs P)`
and the 2 OOD evaluations `(z0, v0), (z1, v1)`. -/
def combRandBadWithMask {m0 : ℕ} (L : Finset Fp5Model[X]) (evalPt : Fin m0 → Fp5Model)
    (msbWeights : Array GoldilocksExt5) (betaMask batchedClaim z0 v0 z1 v1 : Fp5Model)
    (combRand : Fp5Model) : Prop :=
  let targetOf (P : Fp5Model[X]) : Fp5Model :=
    Multilinear.mleEval (polyTable m0 P) evalPt +
    betaMask * Exec.Hop4AirSound.maskInner msbWeights (fun off => P.coeff (2 ^ (m0 - 1) + off))
  ∃ P ∈ L,
    (batchedClaim ≠ targetOf P ∨ v0 ≠ P.eval z0 ∨ v1 ≠ P.eval z1) ∧
    (batchedClaim - targetOf P) +
      combRand * (v0 - P.eval z0) +
      combRand ^ 2 * (v1 - P.eval z1) = 0

theorem fractionLE_combRandBadWithMask {m0 : ℕ} (L : Finset Fp5Model[X]) {Lmax : ℕ}
    (hL : L.card ≤ Lmax) (evalPt : Fin m0 → Fp5Model) (msbWeights : Array GoldilocksExt5)
    (betaMask batchedClaim z0 v0 z1 v1 : Fp5Model) :
    FractionLE (combRandBadWithMask L evalPt msbWeights betaMask batchedClaim z0 v0 z1 v1)
      (((2 * Lmax : ℕ) : ℝ) / (Fintype.card Fp5Model : ℝ)) := by
  let targetOf (P : Fp5Model[X]) : Fp5Model :=
    Multilinear.mleEval (polyTable m0 P) evalPt +
    betaMask * Exec.Hop4AirSound.maskInner msbWeights (fun off => P.coeff (2 ^ (m0 - 1) + off))
  let Q : Fp5Model[X] → Fp5Model[X] := fun P =>
    polyOfCoeffs ![batchedClaim - targetOf P, v0 - P.eval z0, v1 - P.eval z1]
  have hu := fractionLE_poly_roots_union L Q 2 (fun P _ => natDegree_polyOfCoeffs_le _)
  refine (hu.mono_left ?_).mono_right ?_
  · rintro r ⟨P, hPL, hne, hsum⟩
    refine ⟨P, hPL, ?_, ?_⟩
    · apply polyOfCoeffs_ne_zero_of_exists
      rcases hne with h0 | h1 | h2
      · exact ⟨0, sub_ne_zero.mpr h0⟩
      · exact ⟨1, sub_ne_zero.mpr h1⟩
      · exact ⟨2, sub_ne_zero.mpr h2⟩
    · rw [polyOfCoeffs_eval, Fin.sum_univ_three]
      simpa [pow_zero, pow_one, mul_comm] using hsum
  · gcongr

theorem err_xof1024_le_1_32_259 :
    (1024 : ℝ) / (2 : ℝ) ^ 384 ≤ (1 / 32 : ℝ) / (2 : ℝ) ^ 259 :=
  div_two_pow_le_div (k := 125) (by omega)
    (le_trans (by norm_num : (32 : ℝ) * 1024 ≤ (2 : ℝ) ^ 15)
      (pow_le_pow_right₀ (by norm_num) (by omega))) (by norm_num)

theorem err_seven_eighths_plus_xof1024_259 :
    (7 / 8 : ℝ) / (2 : ℝ) ^ 259 + 1024 / (2 : ℝ) ^ 384 ≤ (15 / 16 : ℝ) / (2 : ℝ) ^ 259 := by
  have h1 := err_xof1024_le_1_32_259
  have hT : (0 : ℝ) ≤ (2 : ℝ) ^ 259 := pow_nonneg (by norm_num) 259
  have h2 : (7 / 8 : ℝ) / (2 : ℝ) ^ 259 + (1 / 32 : ℝ) / (2 : ℝ) ^ 259 ≤
      (15 / 16 : ℝ) / (2 : ℝ) ^ 259 := by
    rw [← add_div]; exact div_le_div_of_nonneg_right (by norm_num) hT
  exact (add_le_add le_rfl h1).trans h2

end Cryptix.CertiWHIR.Qrom

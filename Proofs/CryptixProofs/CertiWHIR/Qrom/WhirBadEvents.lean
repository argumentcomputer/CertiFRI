import CryptixProofs.CertiWHIR.Qrom.WhirDomain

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

end Cryptix.CertiWHIR.Qrom

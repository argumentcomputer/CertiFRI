import CryptixProofs.CertiWHIR.Qrom.WhirTranscript.GenInterShared

/-!
# Generalized `R`-Round Causal Transcript & 128-bit Bound for `verifyWhirZkWithWeightWith` (`F9 05`)

Round-0..R causal extractors, per-round bad predicates, fresh-insert causal invariance,
`FractionLE ≤ (15 / 16) / 2 ^ 259` bounds, unconditional 128-bit PQ QROM soundness
`whir_qrom_gen_weight_db_bound_128_arith`, and causal DB lookup constructors for `WithWeight`.
-/

namespace Cryptix.CertiWHIR.Qrom

open Polynomial Finset Cryptix.CertiFRI Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.P3
  Cryptix.CertiFRI.P3.V7 Cryptix.CertiFRI.P3.GoldilocksExt5 Cryptix.CertiFRI.Qrom
  Cryptix.CertiWHIR Cryptix.CertiWHIR.Multilinear Cryptix.CertiWHIR.WhirMCA
  Cryptix.CertiWHIR.Exec.Refines
open scoped BigOperators

/-! ## 8. Generalized `R`-Round Causal Transcript & 128-bit Bound for `verifyWhirZkWithWeightWith` (`F9 05`) -/

/-- 5-draw XOF hit predicate matching `xofScanFiveExt5 ws 0` (`zookRho, batchGamma, betaMask, ood0_0, ood0_1`)
with 3-stage peeling predicate `(P₁ ρ, P₂ ρ γ, P₃ ρ γ β)`. -/
def xofHit3Five (ws : Fin 192 → UInt64)
    (P₁ : Fp5Model → Prop) (P₂ : Fp5Model → Fp5Model → Prop)
    (P₃ : Fp5Model → Fp5Model → Fp5Model → Prop) : Prop :=
  xofScanFiveExt5 ws 0 = none ∨
  ∃ p5 ρ γ β o0 o1,
    xofScanFiveExt5 ws 0 = some (p5, ρ, γ, β, o0, o1) ∧
    (P₁ (GoldilocksExt5.toModel ρ) ∨
     P₂ (GoldilocksExt5.toModel ρ) (GoldilocksExt5.toModel γ) ∨
     P₃ (GoldilocksExt5.toModel ρ) (GoldilocksExt5.toModel γ) (GoldilocksExt5.toModel β))

theorem xofHit3Five_iff_match (ws : Fin 192 → UInt64)
    (P₁ : Fp5Model → Prop) (P₂ : Fp5Model → Fp5Model → Prop)
    (P₃ : Fp5Model → Fp5Model → Fp5Model → Prop) :
    xofHit3Five ws P₁ P₂ P₃ ↔
      match xofScanFiveExt5 ws 0 with
      | none => True
      | some (_, ρ, γ, β, _, _) =>
        P₁ (GoldilocksExt5.toModel ρ) ∨
        P₂ (GoldilocksExt5.toModel ρ) (GoldilocksExt5.toModel γ) ∨
        P₃ (GoldilocksExt5.toModel ρ) (GoldilocksExt5.toModel γ) (GoldilocksExt5.toModel β) := by
  unfold xofHit3Five
  cases h : xofScanFiveExt5 ws 0 with
  | none => simp
  | some t =>
    rcases t with ⟨p5, ρ, γ, β, o0, o1⟩
    simp

theorem xofHit3Five_not_elim {ws : Fin 192 → UInt64}
    {P₁ : Fp5Model → Prop} {P₂ : Fp5Model → Fp5Model → Prop}
    {P₃ : Fp5Model → Fp5Model → Fp5Model → Prop}
    (hNot : ¬ xofHit3Five ws P₁ P₂ P₃) :
    ∃ p5 ρ γ β o0 o1,
      xofScanFiveExt5 ws 0 = some (p5, ρ, γ, β, o0, o1) ∧
      ¬ P₁ (GoldilocksExt5.toModel ρ) ∧
      ¬ P₂ (GoldilocksExt5.toModel ρ) (GoldilocksExt5.toModel γ) ∧
      ¬ P₃ (GoldilocksExt5.toModel ρ) (GoldilocksExt5.toModel γ) (GoldilocksExt5.toModel β) := by
  cases h : xofScanFiveExt5 ws 0 with
  | none => exact False.elim (hNot (Or.inl h))
  | some t =>
    rcases t with ⟨p5, ρ, γ, β, o0, o1⟩
    refine ⟨p5, ρ, γ, β, o0, o1, rfl, ?_, ?_, ?_⟩
    · intro hp; exact hNot (Or.inr ⟨p5, ρ, γ, β, o0, o1, h, Or.inl hp⟩)
    · intro hp; exact hNot (Or.inr ⟨p5, ρ, γ, β, o0, o1, h, Or.inr (Or.inl hp)⟩)
    · intro hp; exact hNot (Or.inr ⟨p5, ρ, γ, β, o0, o1, h, Or.inr (Or.inr hp)⟩)

/-- Extended evaluation point `(evalPoint, msbCoord)` cast to `Fin (ctx.m1 + 3)`. -/
def WhirQromGenCtx.evalPtWithMsb3 (ctx : WhirQromGenCtx) (hm : 1 ≤ ctx.numRounds)
    (msbCoord : GoldilocksExt5) : Fin (ctx.m1 + 3) → Fp5Model :=
  fun i => ctx.evalPtWithMsb msbCoord
    ⟨i.val, by unfold WhirQromGenCtx.m0 WhirQromGenCtx.m1 WhirQromGenCtx.mAt; omega⟩

theorem mleEval_polyTable_evalPtWithMsb3 {ctx : WhirQromGenCtx} (hm : 1 ≤ ctx.numRounds)
    (msbCoord : GoldilocksExt5) (P : Fp5Model[X]) :
    Multilinear.mleEval (polyTable (ctx.m1 + 3) P) (ctx.evalPtWithMsb3 hm msbCoord) =
      Multilinear.mleEval (polyTable ctx.m0 P) (ctx.evalPtWithMsb msbCoord) := by
  have heq : ctx.m1 + 3 = ctx.m0 := by
    unfold WhirQromGenCtx.m0 WhirQromGenCtx.m1 WhirQromGenCtx.mAt; omega
  have hcong : ∀ (a b : ℕ) (h : a = b) (u : Fin a → Fp5Model) (v : Fin b → Fp5Model),
      (∀ i : Fin a, u i = v (finCongr h i)) →
      Multilinear.mleEval (polyTable a P) u = Multilinear.mleEval (polyTable b P) v := by
    intro a b h; subst h; intro u v huv; congr 1; funext i; exact huv i
  exact hcong (ctx.m1 + 3) ctx.m0 heq (ctx.evalPtWithMsb3 hm msbCoord) (ctx.evalPtWithMsb msbCoord)
    fun _ => rfl

/-- Linearity of `Exec.Hop4AirSound.maskInner` over polynomial linear combinations. -/
theorem maskInner_poly_linear_comb {m0 n : ℕ} (ws : Array GoldilocksExt5)
    (cs : Fin n → Fp5Model) (vs : Fin n → Fp5Model[X]) :
    Exec.Hop4AirSound.maskInner ws
        (fun off => (∑ k : Fin n, Polynomial.C (cs k) * vs k).coeff (2 ^ (m0 - 1) + off)) =
      ∑ k : Fin n, cs k *
        Exec.Hop4AirSound.maskInner ws (fun off => (vs k).coeff (2 ^ (m0 - 1) + off)) := by
  unfold Exec.Hop4AirSound.maskInner
  have hcoeff : ∀ off : Fin ws.size,
      (∑ k : Fin n, Polynomial.C (cs k) * vs k).coeff (2 ^ (m0 - 1) + off.val) =
      ∑ k : Fin n, cs k * (vs k).coeff (2 ^ (m0 - 1) + off.val) := fun off => by
    rw [finsetSum_coeff]
    refine Finset.sum_congr rfl fun k _ => by simp
  simp_rw [hcoeff, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  refine Finset.sum_congr rfl fun off _ => by ring

/-- Round-0 setup transcript states for `verifyWhirZkWithWeightWith ... (some em)` (`F9 05`). -/
structure R1WeightState where
  root0 : Digest64
  maskTarget : GoldilocksExt5
  zookRho : GoldilocksExt5
  batchGamma : GoldilocksExt5
  betaMask : GoldilocksExt5
  ood0Pt0 : GoldilocksExt5
  ood0Pt1 : GoldilocksExt5

structure R2WeightState where
  r1 : R1WeightState
  ood0Val0 : GoldilocksExt5
  ood0Val1 : GoldilocksExt5
  combRand : GoldilocksExt5

structure R3WeightState where
  r2 : R2WeightState
  c0_0 : GoldilocksExt5
  c2_0 : GoldilocksExt5
  α0 : GoldilocksExt5

structure R4WeightState where
  r3 : R3WeightState
  c0_1 : GoldilocksExt5
  c2_1 : GoldilocksExt5
  α1 : GoldilocksExt5

structure R5WeightState where
  r4 : R4WeightState
  c0_2 : GoldilocksExt5
  c2_2 : GoldilocksExt5
  α2 : GoldilocksExt5

structure R6WeightState where
  r5 : R5WeightState
  root1 : Digest64
  ood1Pt0 : GoldilocksExt5
  ood1Pt1 : GoldilocksExt5

structure R7WeightState where
  r6 : R6WeightState
  ood1Val0 : GoldilocksExt5
  ood1Val1 : GoldilocksExt5

noncomputable def R1WeightState.baseClaimGen (ctx : WhirQromGenCtx) (r1 : R1WeightState) :
    Fp5Model :=
  (∑ c : Fin 20, ctx.targets c * (GoldilocksExt5.toModel r1.batchGamma) ^ c.val) +
  GoldilocksExt5.toModel r1.maskTarget * GoldilocksExt5.toModel r1.zookRho

noncomputable def R1WeightState.extraClaimGen (em : ExtraMaskOpening) (r1 : R1WeightState) :
    Fp5Model :=
  (∑ c : Fin 20, arrayToFinExt5 20 em.rDots c * (GoldilocksExt5.toModel r1.batchGamma) ^ c.val) +
  GoldilocksExt5.toModel em.maskEval * GoldilocksExt5.toModel r1.zookRho

noncomputable def R1WeightState.batchedClaimGen (ctx : WhirQromGenCtx) (em : ExtraMaskOpening)
    (r1 : R1WeightState) : Fp5Model :=
  r1.baseClaimGen ctx + GoldilocksExt5.toModel r1.betaMask * r1.extraClaimGen em

noncomputable def R2WeightState.claim0Gen (ctx : WhirQromGenCtx) (em : ExtraMaskOpening)
    (r2 : R2WeightState) : Fp5Model :=
  r2.r1.batchedClaimGen ctx em +
  GoldilocksExt5.toModel r2.combRand * GoldilocksExt5.toModel r2.ood0Val0 +
  (GoldilocksExt5.toModel r2.combRand) ^ 2 * GoldilocksExt5.toModel r2.ood0Val1

noncomputable def R3WeightState.claim1Gen (ctx : WhirQromGenCtx) (em : ExtraMaskOpening)
    (r3 : R3WeightState) : Fp5Model :=
  (proverScPoly (r3.r2.claim0Gen ctx em) (GoldilocksExt5.toModel r3.c0_0)
    (GoldilocksExt5.toModel r3.c2_0)).eval (GoldilocksExt5.toModel r3.α0)

noncomputable def R4WeightState.claim2Gen (ctx : WhirQromGenCtx) (em : ExtraMaskOpening)
    (r4 : R4WeightState) : Fp5Model :=
  (proverScPoly (r4.r3.claim1Gen ctx em) (GoldilocksExt5.toModel r4.c0_1)
    (GoldilocksExt5.toModel r4.c2_1)).eval (GoldilocksExt5.toModel r4.α1)

noncomputable def R5WeightState.claim3Gen (ctx : WhirQromGenCtx) (em : ExtraMaskOpening)
    (r5 : R5WeightState) : Fp5Model :=
  (proverScPoly (r5.r4.claim2Gen ctx em) (GoldilocksExt5.toModel r5.c0_2)
    (GoldilocksExt5.toModel r5.c2_2)).eval (GoldilocksExt5.toModel r5.α2)

noncomputable def dbRound0WeightWordGen (ctx : WhirQromGenCtx) (D : WhirQromX → Option WhirQromY)
    (r1 : R1WeightState) (x : Fp5Model) : Fp5Model :=
  (∑ c : Fin 20, (GoldilocksExt5.toModel r1.batchGamma) ^ c.val *
    dbExtractZkCols D ctx.p r1.root0 c x) +
  GoldilocksExt5.toModel r1.zookRho * dbExtractZkMaskCol D ctx.p r1.root0 x

theorem dbRound0WeightWordGen_update_of_not_touched {ctx : WhirQromGenCtx}
    {D : WhirQromX → Option WhirQromY} {xNew : WhirQromX} {u : WhirQromY} {r1 : R1WeightState}
    (hNoCol : ¬ DbHasCollision whirObs D) (hxNone : D xNew = none)
    (hu : u 0 ∉ dbTouchedDigests D) (hroot : r1.root0 ∈ dbMentionedDigests D) :
    dbRound0WeightWordGen ctx (Function.update D xNew (some u)) r1 =
      dbRound0WeightWordGen ctx D r1 := by
  have hzk : dbExtractZkCols (Function.update D xNew (some u)) ctx.p r1.root0 =
      dbExtractZkCols D ctx.p r1.root0 := by
    funext c; exact dbExtractBaseCol_update_of_not_touched hNoCol hxNone hu hroot _ _ _ _ _
  have hmk : dbExtractZkMaskCol (Function.update D xNew (some u)) ctx.p r1.root0 =
      dbExtractZkMaskCol D ctx.p r1.root0 :=
    dbExtractZkMaskCol_update_of_not_touched hNoCol hxNone hu hroot
  funext x; unfold dbRound0WeightWordGen; rw [hzk, hmk]

/-! ### Causal Round-0..R Extractors for `verifyWhirZkWithWeightWith` -/

noncomputable def dbR1WeightOfStGen (D : WhirQromX → Option WhirQromY) (st1 : Digest64) :
    Option R1WeightState :=
  (dbAbsorbInfo D st1).bind fun info =>
    if info.1 == 1 then
      let ws := xofWords fun i : Fin 24 => info.2.2.2 i.succ
      (decodeDigest64Five info.2.2.1).bind fun tup =>
        (dbPreimageExt5 D .whirSumcheck tup.2.1).bind fun maskTarget =>
          (xofScanFiveExt5 ws 0).map fun res =>
            ⟨tup.1, maskTarget, res.2.1, res.2.2.1, res.2.2.2.1, res.2.2.2.2.1, res.2.2.2.2.2⟩
    else none

noncomputable def dbR2WeightOfStGen (D : WhirQromX → Option WhirQromY) (st2 : Digest64) :
    Option R2WeightState :=
  (dbAbsorbInfo D st2).bind fun info =>
    if info.1 == 2 then
      (decodeDigest64Pair info.2.2.1).bind fun pair =>
        (dbR1WeightOfStGen D info.2.1).bind fun r1 =>
          (dbPreimageExt5 D .whirOod pair.1).bind fun v0 =>
            (dbPreimageExt5 D .whirOod pair.2).bind fun v1 =>
              let ws := xofWords fun i : Fin 24 => info.2.2.2 i.succ
              (xofScanExt5 ws 0).map fun res => ⟨r1, v0, v1, res.2⟩
    else none

noncomputable def dbR3WeightOfStGen (D : WhirQromX → Option WhirQromY) (st3 : Digest64) :
    Option R3WeightState :=
  (dbAbsorbInfo D st3).bind fun info =>
    if info.1 == 3 then
      (decodeDigest64 info.2.2.1).bind fun dSc =>
        (dbR2WeightOfStGen D info.2.1).bind fun r2 =>
          (dbPreimageSc D dSc).bind fun sc =>
            let ws := xofWords fun i : Fin 24 => info.2.2.2 i.succ
            (xofScanExt5 ws 0).map fun res => ⟨r2, sc.1, sc.2, res.2⟩
    else none

noncomputable def dbR4WeightOfStGen (D : WhirQromX → Option WhirQromY) (st4 : Digest64) :
    Option R4WeightState :=
  (dbAbsorbInfo D st4).bind fun info =>
    if info.1 == 4 then
      (decodeDigest64 info.2.2.1).bind fun dSc =>
        (dbR3WeightOfStGen D info.2.1).bind fun r3 =>
          (dbPreimageSc D dSc).bind fun sc =>
            let ws := xofWords fun i : Fin 24 => info.2.2.2 i.succ
            (xofScanExt5 ws 0).map fun res => ⟨r3, sc.1, sc.2, res.2⟩
    else none

noncomputable def dbR5WeightOfStGen (D : WhirQromX → Option WhirQromY) (st5 : Digest64) :
    Option R5WeightState :=
  (dbAbsorbInfo D st5).bind fun info =>
    if info.1 == 5 then
      (decodeDigest64 info.2.2.1).bind fun dSc =>
        (dbR4WeightOfStGen D info.2.1).bind fun r4 =>
          (dbPreimageSc D dSc).bind fun sc =>
            let ws := xofWords fun i : Fin 24 => info.2.2.2 i.succ
            (xofScanExt5 ws 0).map fun res => ⟨r4, sc.1, sc.2, res.2⟩
    else none

noncomputable def dbR6WeightOfStGen (D : WhirQromX → Option WhirQromY) (st6 : Digest64) :
    Option R6WeightState :=
  (dbAbsorbInfo D st6).bind fun info =>
    if info.1 == 6 then
      (decodeDigest64 info.2.2.1).bind fun root1 =>
        (dbR5WeightOfStGen D info.2.1).bind fun r5 =>
          let ws := xofWords fun i : Fin 24 => info.2.2.2 i.succ
          (xofScanTwoExt5 ws 0).map fun res => ⟨r5, root1, res.2.1, res.2.2⟩
    else none

noncomputable def dbR7WeightOfStGen (D : WhirQromX → Option WhirQromY) (st7 : Digest64) :
    Option R7WeightState :=
  (dbAbsorbInfo D st7).bind fun info =>
    if info.1 == 7 then
      (decodeDigest64Pair info.2.2.1).bind fun pair =>
        (dbR6WeightOfStGen D info.2.1).bind fun r6 =>
          (dbPreimageExt5 D .whirOod pair.1).bind fun v0 =>
            (dbPreimageExt5 D .whirOod pair.2).map fun v1 => ⟨r6, v0, v1⟩
    else none

theorem dbR1WeightOfStGen_root0_mem {D : WhirQromX → Option WhirQromY}
    {st1 : Digest64} {r1 : R1WeightState} (h : dbR1WeightOfStGen D st1 = some r1) :
    r1.root0 ∈ dbMentionedDigests D := by
  unfold dbR1WeightOfStGen at h
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨r, stP, pend, y⟩, hinfo, h⟩; split_ifs at h
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨r0, d1, d2, d3, d4⟩, hd, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨_, _, h⟩
  rcases Option.map_eq_some_iff.mp h with ⟨_, _, rfl⟩
  exact (dbAbsorbInfo_mem_mentioned_five hinfo hd).1

theorem dbR2WeightOfStGen_root0_mem {D : WhirQromX → Option WhirQromY}
    {st2 : Digest64} {r2 : R2WeightState} (h : dbR2WeightOfStGen D st2 = some r2) :
    r2.r1.root0 ∈ dbMentionedDigests D := by
  unfold dbR2WeightOfStGen at h
  rcases Option.bind_eq_some_iff.mp h with ⟨_, _, h⟩; split_ifs at h
  rcases Option.bind_eq_some_iff.mp h with ⟨_, _, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨r1, hr1, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨_, _, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨_, _, h⟩
  rcases Option.map_eq_some_iff.mp h with ⟨_, _, rfl⟩; exact dbR1WeightOfStGen_root0_mem hr1

theorem dbR3WeightOfStGen_root0_mem {D : WhirQromX → Option WhirQromY}
    {st3 : Digest64} {r3 : R3WeightState} (h : dbR3WeightOfStGen D st3 = some r3) :
    r3.r2.r1.root0 ∈ dbMentionedDigests D := by
  unfold dbR3WeightOfStGen at h
  rcases Option.bind_eq_some_iff.mp h with ⟨_, _, h⟩; split_ifs at h
  rcases Option.bind_eq_some_iff.mp h with ⟨_, _, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨r2, hr2, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨_, _, h⟩
  rcases Option.map_eq_some_iff.mp h with ⟨_, _, rfl⟩; exact dbR2WeightOfStGen_root0_mem hr2

theorem dbR4WeightOfStGen_root0_mem {D : WhirQromX → Option WhirQromY}
    {st4 : Digest64} {r4 : R4WeightState} (h : dbR4WeightOfStGen D st4 = some r4) :
    r4.r3.r2.r1.root0 ∈ dbMentionedDigests D := by
  unfold dbR4WeightOfStGen at h
  rcases Option.bind_eq_some_iff.mp h with ⟨_, _, h⟩; split_ifs at h
  rcases Option.bind_eq_some_iff.mp h with ⟨_, _, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨r3, hr3, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨_, _, h⟩
  rcases Option.map_eq_some_iff.mp h with ⟨_, _, rfl⟩; exact dbR3WeightOfStGen_root0_mem hr3

theorem dbR5WeightOfStGen_root0_mem {D : WhirQromX → Option WhirQromY}
    {st5 : Digest64} {r5 : R5WeightState} (h : dbR5WeightOfStGen D st5 = some r5) :
    r5.r4.r3.r2.r1.root0 ∈ dbMentionedDigests D := by
  unfold dbR5WeightOfStGen at h
  rcases Option.bind_eq_some_iff.mp h with ⟨_, _, h⟩; split_ifs at h
  rcases Option.bind_eq_some_iff.mp h with ⟨_, _, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨r4, hr4, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨_, _, h⟩
  rcases Option.map_eq_some_iff.mp h with ⟨_, _, rfl⟩; exact dbR4WeightOfStGen_root0_mem hr4

theorem dbR6WeightOfStGen_roots_mem {D : WhirQromX → Option WhirQromY}
    {st6 : Digest64} {r6 : R6WeightState} (h : dbR6WeightOfStGen D st6 = some r6) :
    r6.r5.r4.r3.r2.r1.root0 ∈ dbMentionedDigests D ∧ r6.root1 ∈ dbMentionedDigests D := by
  unfold dbR6WeightOfStGen at h
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨r, stP, pend, y⟩, hinfo, h⟩; split_ifs at h
  rcases Option.bind_eq_some_iff.mp h with ⟨root1, hd, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨r5, hr5, h⟩
  rcases Option.map_eq_some_iff.mp h with ⟨_, _, rfl⟩
  exact ⟨dbR5WeightOfStGen_root0_mem hr5, (dbAbsorbInfo_mem_mentioned hinfo).2.1 root1 hd⟩

theorem dbR7WeightOfStGen_roots_mem {D : WhirQromX → Option WhirQromY}
    {st7 : Digest64} {r7 : R7WeightState} (h : dbR7WeightOfStGen D st7 = some r7) :
    r7.r6.r5.r4.r3.r2.r1.root0 ∈ dbMentionedDigests D ∧ r7.r6.root1 ∈ dbMentionedDigests D := by
  unfold dbR7WeightOfStGen at h
  rcases Option.bind_eq_some_iff.mp h with ⟨_, _, h⟩; split_ifs at h
  rcases Option.bind_eq_some_iff.mp h with ⟨_, _, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨r6, hr6, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨_, _, h⟩
  rcases Option.map_eq_some_iff.mp h with ⟨_, _, rfl⟩; exact dbR6WeightOfStGen_roots_mem hr6

theorem dbR1WeightOfStGen_update_of_not_touched {D : WhirQromX → Option WhirQromY}
    {xNew : WhirQromX} {u : WhirQromY} {st1 : Digest64}
    (hNoCol : ¬ DbHasCollision whirObs D) (hxNone : D xNew = none)
    (hu : u 0 ∉ dbTouchedDigests D) (hne : u 0 ≠ st1) :
    dbR1WeightOfStGen (Function.update D xNew (some u)) st1 = dbR1WeightOfStGen D st1 := by
  unfold dbR1WeightOfStGen
  rw [dbAbsorbInfo_update_of_ne hNoCol hxNone hne]
  rcases Option.eq_none_or_eq_some (dbAbsorbInfo D st1) with hi | ⟨info, hi⟩
  · rw [hi, Option.bind_none, Option.bind_none]
  · rw [hi, Option.bind_some, Option.bind_some]
    by_cases hr : (info.1 == 1) = true
    · simp only [hr, ↓reduceIte]
      rcases Option.eq_none_or_eq_some (decodeDigest64Five info.2.2.1) with hp | ⟨tup, hp⟩
      · rw [hp, Option.bind_none, Option.bind_none]
      · rw [hp, Option.bind_some, Option.bind_some]
        have hd := dbAbsorbInfo_mem_mentioned_five hi hp
        have hneMask : u 0 ≠ tup.2.1 := fun h => hu (mem_dbTouched_of_mentioned (h ▸ hd.2.1))
        rw [dbPreimageExt5_update_of_ne hNoCol hxNone hneMask]
    · simp [hr]

theorem dbR2WeightOfStGen_update_of_not_touched {D : WhirQromX → Option WhirQromY}
    {xNew : WhirQromX} {u : WhirQromY} {st2 : Digest64}
    (hNoCol : ¬ DbHasCollision whirObs D) (hxNone : D xNew = none)
    (hu : u 0 ∉ dbTouchedDigests D) (hne : u 0 ≠ st2) :
    dbR2WeightOfStGen (Function.update D xNew (some u)) st2 = dbR2WeightOfStGen D st2 := by
  unfold dbR2WeightOfStGen
  rw [dbAbsorbInfo_update_of_ne hNoCol hxNone hne]
  rcases Option.eq_none_or_eq_some (dbAbsorbInfo D st2) with hi | ⟨info, hi⟩
  · rw [hi, Option.bind_none, Option.bind_none]
  · rw [hi, Option.bind_some, Option.bind_some]
    by_cases hr : (info.1 == 2) = true
    · simp only [hr, ↓reduceIte]
      rcases Option.eq_none_or_eq_some (decodeDigest64Pair info.2.2.1) with hp | ⟨pair, hp⟩
      · rw [hp, Option.bind_none, Option.bind_none]
      · rw [hp, Option.bind_some, Option.bind_some]
        have hm := dbAbsorbInfo_mem_mentioned hi
        have hneSt : u 0 ≠ info.2.1 := fun h => hu (mem_dbTouched_of_mentioned (h ▸ hm.1))
        have hd := hm.2.2 pair.1 pair.2 hp
        have hne1 : u 0 ≠ pair.1 := fun h => hu (mem_dbTouched_of_mentioned (h ▸ hd.1))
        have hne2 : u 0 ≠ pair.2 := fun h => hu (mem_dbTouched_of_mentioned (h ▸ hd.2))
        rw [dbR1WeightOfStGen_update_of_not_touched hNoCol hxNone hu hneSt]
        rcases Option.eq_none_or_eq_some (dbR1WeightOfStGen D info.2.1) with hr1 | ⟨r1, hr1⟩
        · rw [hr1, Option.bind_none, Option.bind_none]
        · rw [hr1, Option.bind_some, Option.bind_some,
            dbPreimageExt5_update_of_ne hNoCol hxNone hne1]
          rcases Option.eq_none_or_eq_some (dbPreimageExt5 D .whirOod pair.1) with hv0 | ⟨v0, hv0⟩
          · rw [hv0, Option.bind_none, Option.bind_none]
          · rw [hv0, Option.bind_some, Option.bind_some,
              dbPreimageExt5_update_of_ne hNoCol hxNone hne2]
    · simp [hr]

theorem dbR3WeightOfStGen_update_of_not_touched {D : WhirQromX → Option WhirQromY}
    {xNew : WhirQromX} {u : WhirQromY} {st3 : Digest64}
    (hNoCol : ¬ DbHasCollision whirObs D) (hxNone : D xNew = none)
    (hu : u 0 ∉ dbTouchedDigests D) (hne : u 0 ≠ st3) :
    dbR3WeightOfStGen (Function.update D xNew (some u)) st3 = dbR3WeightOfStGen D st3 := by
  unfold dbR3WeightOfStGen
  rw [dbAbsorbInfo_update_of_ne hNoCol hxNone hne]
  rcases Option.eq_none_or_eq_some (dbAbsorbInfo D st3) with hi | ⟨info, hi⟩
  · rw [hi, Option.bind_none, Option.bind_none]
  · rw [hi, Option.bind_some, Option.bind_some]
    by_cases hr : (info.1 == 3) = true
    · simp only [hr, ↓reduceIte]
      rcases Option.eq_none_or_eq_some (decodeDigest64 info.2.2.1) with hd | ⟨dSc, hd⟩
      · rw [hd, Option.bind_none, Option.bind_none]
      · rw [hd, Option.bind_some, Option.bind_some]
        have hm := dbAbsorbInfo_mem_mentioned hi
        have hneSt : u 0 ≠ info.2.1 := fun h => hu (mem_dbTouched_of_mentioned (h ▸ hm.1))
        have hneD : u 0 ≠ dSc := fun h => hu (mem_dbTouched_of_mentioned (h ▸ hm.2.1 dSc hd))
        rw [dbR2WeightOfStGen_update_of_not_touched hNoCol hxNone hu hneSt]
        rcases Option.eq_none_or_eq_some (dbR2WeightOfStGen D info.2.1) with hr2 | ⟨r2, hr2⟩
        · rw [hr2, Option.bind_none, Option.bind_none]
        · rw [hr2, Option.bind_some, Option.bind_some, dbPreimageSc_update_of_ne hNoCol hxNone hneD]
    · simp [hr]

theorem dbR4WeightOfStGen_update_of_not_touched {D : WhirQromX → Option WhirQromY}
    {xNew : WhirQromX} {u : WhirQromY} {st4 : Digest64}
    (hNoCol : ¬ DbHasCollision whirObs D) (hxNone : D xNew = none)
    (hu : u 0 ∉ dbTouchedDigests D) (hne : u 0 ≠ st4) :
    dbR4WeightOfStGen (Function.update D xNew (some u)) st4 = dbR4WeightOfStGen D st4 := by
  unfold dbR4WeightOfStGen
  rw [dbAbsorbInfo_update_of_ne hNoCol hxNone hne]
  rcases Option.eq_none_or_eq_some (dbAbsorbInfo D st4) with hi | ⟨info, hi⟩
  · rw [hi, Option.bind_none, Option.bind_none]
  · rw [hi, Option.bind_some, Option.bind_some]
    by_cases hr : (info.1 == 4) = true
    · simp only [hr, ↓reduceIte]
      rcases Option.eq_none_or_eq_some (decodeDigest64 info.2.2.1) with hd | ⟨dSc, hd⟩
      · rw [hd, Option.bind_none, Option.bind_none]
      · rw [hd, Option.bind_some, Option.bind_some]
        have hm := dbAbsorbInfo_mem_mentioned hi
        have hneSt : u 0 ≠ info.2.1 := fun h => hu (mem_dbTouched_of_mentioned (h ▸ hm.1))
        have hneD : u 0 ≠ dSc := fun h => hu (mem_dbTouched_of_mentioned (h ▸ hm.2.1 dSc hd))
        rw [dbR3WeightOfStGen_update_of_not_touched hNoCol hxNone hu hneSt]
        rcases Option.eq_none_or_eq_some (dbR3WeightOfStGen D info.2.1) with hr3 | ⟨r3, hr3⟩
        · rw [hr3, Option.bind_none, Option.bind_none]
        · rw [hr3, Option.bind_some, Option.bind_some, dbPreimageSc_update_of_ne hNoCol hxNone hneD]
    · simp [hr]

theorem dbR5WeightOfStGen_update_of_not_touched {D : WhirQromX → Option WhirQromY}
    {xNew : WhirQromX} {u : WhirQromY} {st5 : Digest64}
    (hNoCol : ¬ DbHasCollision whirObs D) (hxNone : D xNew = none)
    (hu : u 0 ∉ dbTouchedDigests D) (hne : u 0 ≠ st5) :
    dbR5WeightOfStGen (Function.update D xNew (some u)) st5 = dbR5WeightOfStGen D st5 := by
  unfold dbR5WeightOfStGen
  rw [dbAbsorbInfo_update_of_ne hNoCol hxNone hne]
  rcases Option.eq_none_or_eq_some (dbAbsorbInfo D st5) with hi | ⟨info, hi⟩
  · rw [hi, Option.bind_none, Option.bind_none]
  · rw [hi, Option.bind_some, Option.bind_some]
    by_cases hr : (info.1 == 5) = true
    · simp only [hr, ↓reduceIte]
      rcases Option.eq_none_or_eq_some (decodeDigest64 info.2.2.1) with hd | ⟨dSc, hd⟩
      · rw [hd, Option.bind_none, Option.bind_none]
      · rw [hd, Option.bind_some, Option.bind_some]
        have hm := dbAbsorbInfo_mem_mentioned hi
        have hneSt : u 0 ≠ info.2.1 := fun h => hu (mem_dbTouched_of_mentioned (h ▸ hm.1))
        have hneD : u 0 ≠ dSc := fun h => hu (mem_dbTouched_of_mentioned (h ▸ hm.2.1 dSc hd))
        rw [dbR4WeightOfStGen_update_of_not_touched hNoCol hxNone hu hneSt]
        rcases Option.eq_none_or_eq_some (dbR4WeightOfStGen D info.2.1) with hr4 | ⟨r4, hr4⟩
        · rw [hr4, Option.bind_none, Option.bind_none]
        · rw [hr4, Option.bind_some, Option.bind_some, dbPreimageSc_update_of_ne hNoCol hxNone hneD]
    · simp [hr]

theorem dbR6WeightOfStGen_update_of_not_touched {D : WhirQromX → Option WhirQromY}
    {xNew : WhirQromX} {u : WhirQromY} {st6 : Digest64}
    (hNoCol : ¬ DbHasCollision whirObs D) (hxNone : D xNew = none)
    (hu : u 0 ∉ dbTouchedDigests D) (hne : u 0 ≠ st6) :
    dbR6WeightOfStGen (Function.update D xNew (some u)) st6 = dbR6WeightOfStGen D st6 := by
  unfold dbR6WeightOfStGen
  rw [dbAbsorbInfo_update_of_ne hNoCol hxNone hne]
  rcases Option.eq_none_or_eq_some (dbAbsorbInfo D st6) with hi | ⟨info, hi⟩
  · rw [hi, Option.bind_none, Option.bind_none]
  · rw [hi, Option.bind_some, Option.bind_some]
    by_cases hr : (info.1 == 6) = true
    · simp only [hr, ↓reduceIte]
      rcases Option.eq_none_or_eq_some (decodeDigest64 info.2.2.1) with hd | ⟨root1, hd⟩
      · rw [hd, Option.bind_none, Option.bind_none]
      · rw [hd, Option.bind_some, Option.bind_some]
        have hm := dbAbsorbInfo_mem_mentioned hi
        have hneSt : u 0 ≠ info.2.1 := fun h => hu (mem_dbTouched_of_mentioned (h ▸ hm.1))
        rw [dbR5WeightOfStGen_update_of_not_touched hNoCol hxNone hu hneSt]
    · simp [hr]

theorem dbR7WeightOfStGen_update_of_not_touched {D : WhirQromX → Option WhirQromY}
    {xNew : WhirQromX} {u : WhirQromY} {st7 : Digest64}
    (hNoCol : ¬ DbHasCollision whirObs D) (hxNone : D xNew = none)
    (hu : u 0 ∉ dbTouchedDigests D) (hne : u 0 ≠ st7) :
    dbR7WeightOfStGen (Function.update D xNew (some u)) st7 = dbR7WeightOfStGen D st7 := by
  unfold dbR7WeightOfStGen
  rw [dbAbsorbInfo_update_of_ne hNoCol hxNone hne]
  rcases Option.eq_none_or_eq_some (dbAbsorbInfo D st7) with hi | ⟨info, hi⟩
  · rw [hi, Option.bind_none, Option.bind_none]
  · rw [hi, Option.bind_some, Option.bind_some]
    by_cases hr : (info.1 == 7) = true
    · simp only [hr, ↓reduceIte]
      rcases Option.eq_none_or_eq_some (decodeDigest64Pair info.2.2.1) with hp | ⟨pair, hp⟩
      · rw [hp, Option.bind_none, Option.bind_none]
      · rw [hp, Option.bind_some, Option.bind_some]
        have hm := dbAbsorbInfo_mem_mentioned hi
        have hneSt : u 0 ≠ info.2.1 := fun h => hu (mem_dbTouched_of_mentioned (h ▸ hm.1))
        have hd := hm.2.2 pair.1 pair.2 hp
        have hne1 : u 0 ≠ pair.1 := fun h => hu (mem_dbTouched_of_mentioned (h ▸ hd.1))
        have hne2 : u 0 ≠ pair.2 := fun h => hu (mem_dbTouched_of_mentioned (h ▸ hd.2))
        rw [dbR6WeightOfStGen_update_of_not_touched hNoCol hxNone hu hneSt]
        rcases Option.eq_none_or_eq_some (dbR6WeightOfStGen D info.2.1) with hr6 | ⟨r6, hr6⟩
        · rw [hr6, Option.bind_none, Option.bind_none]
        · rw [hr6, Option.bind_some, Option.bind_some,
            dbPreimageExt5_update_of_ne hNoCol hxNone hne1]
          rcases Option.eq_none_or_eq_some (dbPreimageExt5 D .whirOod pair.1) with hv0 | ⟨v0, hv0⟩
          · rw [hv0, Option.bind_none, Option.bind_none]
          · rw [hv0, Option.bind_some, Option.bind_some,
              dbPreimageExt5_update_of_ne hNoCol hxNone hne2]
    · simp [hr]

/-- Round-1 entry state extracted from `st8` (`r = 8`) for `verifyWhirZkWithWeightWith`. -/
noncomputable def dbR8WeightEntryGen (ctx : WhirQromGenCtx) (em : ExtraMaskOpening)
    (D : WhirQromX → Option WhirQromY) (st8 : Digest64) : Option (RoundEntryState ctx.m1) :=
  if hm : 1 ≤ ctx.numRounds then
    if hlog : ctx.logLeaves0 < 64 then
      if hq : (ctx.rcAt 0).numQueries + 60 ≤ 192 then
        (dbAbsorbInfo D st8).bind fun info =>
          if info.1 == 8 then
            (decodeDigest64 info.2.2.1).bind fun dPow =>
              (dbR7WeightOfStGen D info.2.1).bind fun r7 =>
                (dbPowInfo D dPow).bind fun pinfo =>
                  let ws := xofWords fun i : Fin 24 => pinfo.2.2 i.succ
                  (xofScanExt5 ws (ctx.rcAt 0).numQueries).map fun res =>
                    let srM := GoldilocksExt5.toModel res.2
                    let r1 := r7.r6.r5.r4.r3.r2.r1
                    let w₀ := dbRound0WeightWordGen ctx D r1
                    let α0M := GoldilocksExt5.toModel r7.r6.r5.r4.r3.α0
                    let α1M := GoldilocksExt5.toModel r7.r6.r5.r4.α1
                    let α2M := GoldilocksExt5.toModel r7.r6.r5.α2
                    let w₁ := foldWordStep α0M w₀ (cosetRep1 ctx.logDom0 ctx.logLeaves0)
                    let w₂ := foldWordStep α1M w₁ (cosetRep2 ctx.logDom0 ctx.logLeaves0)
                    let w₃ := foldWordStep α2M w₂ (cosetRep3 ctx.logDom0 ctx.logLeaves0)
                    let wt0 := whirWeight0WithMask (ctx.evalPtWithMsb3 hm em.msbCoord) em.msbWeights
                      (GoldilocksExt5.toModel r1.betaMask)
                      (GoldilocksExt5.toModel r7.r6.r5.r4.r3.r2.combRand)
                      (GoldilocksExt5.toModel r1.ood0Pt0)
                      (GoldilocksExt5.toModel r1.ood0Pt1)
                    let wt3 := foldFirst α2M (foldFirst α1M (foldFirst α0M wt0))
                    let qPts : Fin (ctx.rcAt 0).numQueries → Fp5Model := fun j =>
                      cosetDom3Pt ctx.logDom0 ctx.logLeaves0
                        ⟨maskQueryWord ctx.logLeaves0 (ws ⟨j.val, by omega⟩),
                          maskQueryWord_lt hlog _⟩
                    let wtNext := whirWeightShift wt3 srM
                      (GoldilocksExt5.toModel r7.r6.ood1Pt0)
                      (GoldilocksExt5.toModel r7.r6.ood1Pt1) qPts
                    let clNext := r7.r6.r5.claim3Gen ctx em +
                      srM * GoldilocksExt5.toModel r7.ood1Val0 +
                      srM ^ 2 * GoldilocksExt5.toModel r7.ood1Val1 +
                      ∑ j : Fin (ctx.rcAt 0).numQueries, srM ^ (3 + j.val) * w₃ (qPts j)
                    ⟨r7.r6.root1, wtNext, clNext⟩
          else none
      else none
    else none
  else none

theorem dbR8WeightEntryGen_root_mem {ctx : WhirQromGenCtx} {em : ExtraMaskOpening}
    {D : WhirQromX → Option WhirQromY} {st8 : Digest64} {e : RoundEntryState ctx.m1}
    (h : dbR8WeightEntryGen ctx em D st8 = some e) :
    e.root ∈ dbMentionedDigests D := by
  unfold dbR8WeightEntryGen at h; split_ifs at h
  rcases Option.bind_eq_some_iff.mp h with ⟨_, _, h⟩; split_ifs at h
  rcases Option.bind_eq_some_iff.mp h with ⟨_, _, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨r7, hr7, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨_, _, h⟩
  rcases Option.map_eq_some_iff.mp h with ⟨_, _, rfl⟩
  exact (dbR7WeightOfStGen_roots_mem hr7).2

theorem dbR8WeightEntryGen_update_of_not_touched {ctx : WhirQromGenCtx} {em : ExtraMaskOpening}
    {D : WhirQromX → Option WhirQromY} {xNew : WhirQromX} {u : WhirQromY} {st8 : Digest64}
    (hNoCol : ¬ DbHasCollision whirObs D) (hxNone : D xNew = none)
    (hu : u 0 ∉ dbTouchedDigests D) (hne : u 0 ≠ st8) :
    dbR8WeightEntryGen ctx em (Function.update D xNew (some u)) st8 =
      dbR8WeightEntryGen ctx em D st8 := by
  unfold dbR8WeightEntryGen
  split_ifs with hm hlog hq
  · rw [dbAbsorbInfo_update_of_ne hNoCol hxNone hne]
    rcases Option.eq_none_or_eq_some (dbAbsorbInfo D st8) with hi | ⟨info, hi⟩
    · rw [hi, Option.bind_none, Option.bind_none]
    · rw [hi, Option.bind_some, Option.bind_some]
      by_cases hr : (info.1 == 8) = true
      · simp only [hr, ↓reduceIte]
        rcases Option.eq_none_or_eq_some (decodeDigest64 info.2.2.1) with hd | ⟨dPow, hd⟩
        · rw [hd, Option.bind_none, Option.bind_none]
        · rw [hd, Option.bind_some, Option.bind_some]
          have hmem := dbAbsorbInfo_mem_mentioned hi
          have hneSt : u 0 ≠ info.2.1 := fun h => hu (mem_dbTouched_of_mentioned (h ▸ hmem.1))
          have hneP : u 0 ≠ dPow := fun h => hu (mem_dbTouched_of_mentioned (h ▸ hmem.2.1 dPow hd))
          rw [dbR7WeightOfStGen_update_of_not_touched hNoCol hxNone hu hneSt]
          rcases Option.eq_none_or_eq_some (dbR7WeightOfStGen D info.2.1) with hr7 | ⟨r7, hr7⟩
          · rw [hr7, Option.bind_none, Option.bind_none]
          · rw [hr7, Option.bind_some, Option.bind_some,
              dbPowInfo_update_of_ne hNoCol hxNone hneP]
            rcases Option.eq_none_or_eq_some (dbPowInfo D dPow) with hp | ⟨pinfo, hp⟩
            · rw [hp, Option.bind_none, Option.bind_none]
            · rw [hp, Option.bind_some, Option.bind_some,
                dbRound0WeightWordGen_update_of_not_touched hNoCol hxNone hu
                  (dbR7WeightOfStGen_roots_mem hr7).1]
      · simp [hr]
  · rfl
  · rfl
  · rfl

/-- Recursive causal entry extractor for ANY round `k ≥ 1` under `verifyWhirZkWithWeightWith`. -/
noncomputable def dbRoundEntryGenWithWeight (ctx : WhirQromGenCtx) (em : ExtraMaskOpening) :
    (k : ℕ) → (WhirQromX → Option WhirQromY) → Digest64 → Option (RoundEntryState (ctx.mAt k))
  | 0, _, _ => none
  | 1, D, st => dbR8WeightEntryGen ctx em D st
  | k + 2, D, st =>
    if hk : k + 1 < ctx.numRounds then
      dbInterNextEntryGen ctx (k + 1)
        (fun D' s => (dbRoundEntryGenWithWeight ctx em (k + 1) D' s).map
          (castRoundEntry (WhirQromGenCtx.OK.mAt_step hk)))
        (6 * (k + 1) + 2).toUInt64 D st
    else none

noncomputable def dbEntryAtGenWithWeight (ctx : WhirQromGenCtx) (em : ExtraMaskOpening) (k : ℕ)
    (D : WhirQromX → Option WhirQromY) (st : Digest64) :
    Option (RoundEntryState (ctx.mAt (k + 1) + 3)) :=
  if hk : k < ctx.numRounds then
    (dbRoundEntryGenWithWeight ctx em k D st).map (castRoundEntry (WhirQromGenCtx.OK.mAt_step hk))
  else none

theorem dbRoundEntryGenWithWeight_root_mem {ctx : WhirQromGenCtx} {em : ExtraMaskOpening} :
    ∀ (k : ℕ) (D : WhirQromX → Option WhirQromY) (st : Digest64) (e : RoundEntryState (ctx.mAt k)),
      dbRoundEntryGenWithWeight ctx em k D st = some e → e.root ∈ dbMentionedDigests D
  | 0, _, _, _, h => by simp [dbRoundEntryGenWithWeight] at h
  | 1, _, _, _, h => dbR8WeightEntryGen_root_mem h
  | k + 2, D, st, e, h => by
    unfold dbRoundEntryGenWithWeight at h
    split_ifs at h with hk
    refine dbInterNextEntryGen_root_mem (ctx := ctx) (k := k + 1) (mOut := ctx.mAt (k + 2))
      (fun D' s e' he' => ?_) h
    rcases Option.map_eq_some_iff.mp he' with ⟨e0, he0, rfl⟩
    rw [castRoundEntry_root]
    exact dbRoundEntryGenWithWeight_root_mem (k + 1) D' s e0 he0

theorem dbEntryAtGenWithWeight_root_mem {ctx : WhirQromGenCtx} {em : ExtraMaskOpening} {k : ℕ}
    {D : WhirQromX → Option WhirQromY} {st : Digest64}
    {e : RoundEntryState (ctx.mAt (k + 1) + 3)} (h : dbEntryAtGenWithWeight ctx em k D st = some e) :
    e.root ∈ dbMentionedDigests D := by
  unfold dbEntryAtGenWithWeight at h; split_ifs at h with hk
  rcases Option.map_eq_some_iff.mp h with ⟨e0, he0, rfl⟩
  rw [castRoundEntry_root]
  exact dbRoundEntryGenWithWeight_root_mem k D st e0 he0

theorem dbRoundEntryGenWithWeight_update_of_not_touched {ctx : WhirQromGenCtx}
    {em : ExtraMaskOpening} :
    ∀ (k : ℕ) (D : WhirQromX → Option WhirQromY) (xNew : WhirQromX) (u : WhirQromY) (st : Digest64),
      ¬ DbHasCollision whirObs D → D xNew = none → u 0 ∉ dbTouchedDigests D → u 0 ≠ st →
      dbRoundEntryGenWithWeight ctx em k (Function.update D xNew (some u)) st =
        dbRoundEntryGenWithWeight ctx em k D st
  | 0, _, _, _, _, _, _, _, _ => rfl
  | 1, _, _, _, _, hNoCol, hxNone, hu, hne =>
    dbR8WeightEntryGen_update_of_not_touched hNoCol hxNone hu hne
  | k + 2, D, xNew, u, st, hNoCol, hxNone, hu, hne => by
    unfold dbRoundEntryGenWithWeight
    split_ifs with hk
    · refine dbInterNextEntryGen_update_of_not_touched (ctx := ctx) (k := k + 1)
        (mOut := ctx.mAt (k + 2))
        (fun D' s e' he' => by
          rcases Option.map_eq_some_iff.mp he' with ⟨e0, he0, rfl⟩
          rw [castRoundEntry_root]
          exact dbRoundEntryGenWithWeight_root_mem (k + 1) D' s e0 he0)
        (fun D' xN' u' s' hc hn ht hns => by
          rw [dbRoundEntryGenWithWeight_update_of_not_touched (k + 1) D' xN' u' s' hc hn ht hns])
        hNoCol hxNone hu hne
    · rfl

theorem dbEntryAtGenWithWeight_update_of_not_touched {ctx : WhirQromGenCtx} {em : ExtraMaskOpening}
    (k : ℕ) {D : WhirQromX → Option WhirQromY} {xNew : WhirQromX} {u : WhirQromY} {st : Digest64}
    (hNoCol : ¬ DbHasCollision whirObs D) (hxNone : D xNew = none)
    (hu : u 0 ∉ dbTouchedDigests D) (hne : u 0 ≠ st) :
    dbEntryAtGenWithWeight ctx em k (Function.update D xNew (some u)) st =
      dbEntryAtGenWithWeight ctx em k D st := by
  unfold dbEntryAtGenWithWeight
  split_ifs with hk
  · rw [dbRoundEntryGenWithWeight_update_of_not_touched k D xNew u st hNoCol hxNone hu hne]
  · rfl

noncomputable def dbFinalResGenWithWeight (ctx : WhirQromGenCtx) (em : ExtraMaskOpening)
    (D : WhirQromX → Option WhirQromY) (st : Digest64) : Option (FinalResStateGen ctx) :=
  (dbAbsorbInfo D st).bind fun info =>
    if info.1 == (6 * ctx.numRounds).toUInt64 then
      (decodeDigest64 info.2.2.1).bind fun dRes =>
        (dbInterSc3 (dbEntryAtGenWithWeight ctx em (ctx.numRounds - 1))
          (6 * (ctx.numRounds - 1) + 2).toUInt64 D info.2.1).bind fun s3 =>
          (dbPreimageRes D (2 ^ ctx.fln) dRes).map fun res => ⟨s3, res⟩
    else none

theorem dbFinalResGenWithWeight_root_mem {ctx : WhirQromGenCtx} {em : ExtraMaskOpening}
    {D : WhirQromX → Option WhirQromY} {st : Digest64} {rFin : FinalResStateGen ctx}
    (h : dbFinalResGenWithWeight ctx em D st = some rFin) :
    rFin.s3.s2.s1.entry.root ∈ dbMentionedDigests D := by
  unfold dbFinalResGenWithWeight at h
  rcases Option.bind_eq_some_iff.mp h with ⟨_, _, h⟩; split_ifs at h
  rcases Option.bind_eq_some_iff.mp h with ⟨_, _, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨s3, hs3, h⟩
  rcases Option.map_eq_some_iff.mp h with ⟨_, _, rfl⟩
  exact dbInterSc3_root_mem (fun _ _ _ he => dbEntryAtGenWithWeight_root_mem he) hs3

theorem dbFinalResGenWithWeight_update_of_not_touched {ctx : WhirQromGenCtx}
    {em : ExtraMaskOpening} {D : WhirQromX → Option WhirQromY}
    {xNew : WhirQromX} {u : WhirQromY} {st : Digest64}
    (hNoCol : ¬ DbHasCollision whirObs D) (hxNone : D xNew = none)
    (hu : u 0 ∉ dbTouchedDigests D) (hne : u 0 ≠ st) :
    dbFinalResGenWithWeight ctx em (Function.update D xNew (some u)) st =
      dbFinalResGenWithWeight ctx em D st := by
  unfold dbFinalResGenWithWeight
  rw [dbAbsorbInfo_update_of_ne hNoCol hxNone hne]
  rcases Option.eq_none_or_eq_some (dbAbsorbInfo D st) with hi | ⟨info, hi⟩
  · rw [hi, Option.bind_none, Option.bind_none]
  · rw [hi, Option.bind_some, Option.bind_some]
    by_cases hr : (info.1 == (6 * ctx.numRounds).toUInt64) = true
    · simp only [hr, ↓reduceIte]
      rcases Option.eq_none_or_eq_some (decodeDigest64 info.2.2.1) with hd | ⟨dRes, hd⟩
      · rw [hd, Option.bind_none, Option.bind_none]
      · rw [hd, Option.bind_some, Option.bind_some]
        have hm := dbAbsorbInfo_mem_mentioned hi
        have hneSt : u 0 ≠ info.2.1 := fun h => hu (mem_dbTouched_of_mentioned (h ▸ hm.1))
        have hneD : u 0 ≠ dRes := fun h => hu (mem_dbTouched_of_mentioned (h ▸ hm.2.1 dRes hd))
        rw [dbInterSc3_update_of_not_touched
          (fun _ _ _ _ hc hn ht hs => dbEntryAtGenWithWeight_update_of_not_touched _ hc hn ht hs)
          hNoCol hxNone hu hneSt]
        rcases Option.eq_none_or_eq_some
            (dbInterSc3 (dbEntryAtGenWithWeight ctx em (ctx.numRounds - 1))
              (6 * (ctx.numRounds - 1) + 2).toUInt64 D info.2.1) with hs | ⟨s3, hs⟩
        · rw [hs, Option.bind_none, Option.bind_none]
        · rw [hs, Option.bind_some, Option.bind_some, dbPreimageRes_update_of_ne hNoCol hxNone hneD]
    · rw [ite_eq_right hr, ite_eq_right hr]

noncomputable def dbTermStartGenWithWeight (ctx : WhirQromGenCtx) (em : ExtraMaskOpening)
    (D : WhirQromX → Option WhirQromY) (st : Digest64) : Option (TermScState ctx.fln) :=
  if hm : 1 ≤ ctx.numRounds then
    (dbAbsorbInfo D st).bind fun info =>
      if info.1 == (6 * ctx.numRounds + 1).toUInt64 then
        (dbFinalResGenWithWeight ctx em D info.2.1).map fun rFin =>
          have hmeq : ctx.mAt ((ctx.numRounds - 1) + 1) = ctx.fln := by
            unfold WhirQromGenCtx.mAt; omega
          ⟨fun f => rFin.s3.wt3 (f ∘ finCongr hmeq),
           polyTable ctx.fln (polyOfArrayExt5 rFin.residual),
           rFin.s3.claim3⟩
      else none
  else none

theorem dbTermStartGenWithWeight_update_of_not_touched {ctx : WhirQromGenCtx}
    {em : ExtraMaskOpening} {D : WhirQromX → Option WhirQromY}
    {xNew : WhirQromX} {u : WhirQromY} {st : Digest64}
    (hNoCol : ¬ DbHasCollision whirObs D) (hxNone : D xNew = none)
    (hu : u 0 ∉ dbTouchedDigests D) (hne : u 0 ≠ st) :
    dbTermStartGenWithWeight ctx em (Function.update D xNew (some u)) st =
      dbTermStartGenWithWeight ctx em D st := by
  unfold dbTermStartGenWithWeight
  split_ifs with hm
  · rw [dbAbsorbInfo_update_of_ne hNoCol hxNone hne]
    rcases Option.eq_none_or_eq_some (dbAbsorbInfo D st) with hi | ⟨info, hi⟩
    · rw [hi, Option.bind_none, Option.bind_none]
    · rw [hi, Option.bind_some, Option.bind_some]
      by_cases hr : (info.1 == (6 * ctx.numRounds + 1).toUInt64) = true
      · simp only [hr, ↓reduceIte]
        have hneSt : u 0 ≠ info.2.1 := fun h =>
          hu (mem_dbTouched_of_mentioned (h ▸ (dbAbsorbInfo_mem_mentioned hi).1))
        rw [dbFinalResGenWithWeight_update_of_not_touched hNoCol hxNone hu hneSt]
      · rw [ite_eq_right hr, ite_eq_right hr]
  · rfl

noncomputable def dbTermStateGenWithWeight (ctx : WhirQromGenCtx) (em : ExtraMaskOpening)
    (D : WhirQromX → Option WhirQromY) : (j : ℕ) → Digest64 → Option (TermScState (ctx.fln - j))
  | 0, st => (dbTermStartGenWithWeight ctx em D st).map (castTermScState (Nat.sub_zero ctx.fln).symm)
  | j + 1, st =>
    if hj : j < ctx.fln then
      (dbAbsorbInfo D st).bind fun info =>
        if info.1 == (6 * ctx.numRounds + 2 + j).toUInt64 then
          (decodeDigest64 info.2.2.1).bind fun dSc =>
            (dbTermStateGenWithWeight ctx em D j info.2.1).bind fun tsPrev =>
              (dbPreimageSc D dSc).bind fun sc =>
                let ws := xofWords fun i : Fin 24 => info.2.2.2 i.succ
                (xofScanExt5 ws 0).map fun res =>
                  termScStepOpt
                    (castTermScState (by omega : ctx.fln - j = (ctx.fln - (j + 1)) + 1) tsPrev)
                    sc.1 sc.2 res.2
        else none
    else none

theorem dbTermStateGenWithWeight_update_of_not_touched {ctx : WhirQromGenCtx}
    {em : ExtraMaskOpening} {D : WhirQromX → Option WhirQromY}
    {xNew : WhirQromX} {u : WhirQromY}
    (hNoCol : ¬ DbHasCollision whirObs D) (hxNone : D xNew = none)
    (hu : u 0 ∉ dbTouchedDigests D) :
    ∀ (j : ℕ) (st : Digest64), u 0 ≠ st →
      dbTermStateGenWithWeight ctx em (Function.update D xNew (some u)) j st =
        dbTermStateGenWithWeight ctx em D j st
  | 0, st, hne => by
    unfold dbTermStateGenWithWeight
    rw [dbTermStartGenWithWeight_update_of_not_touched hNoCol hxNone hu hne]
  | j + 1, st, hne => by
    unfold dbTermStateGenWithWeight
    split_ifs with hj
    · rw [dbAbsorbInfo_update_of_ne hNoCol hxNone hne]
      rcases Option.eq_none_or_eq_some (dbAbsorbInfo D st) with hi | ⟨info, hi⟩
      · rw [hi, Option.bind_none, Option.bind_none]
      · rw [hi, Option.bind_some, Option.bind_some]
        by_cases hr : (info.1 == (6 * ctx.numRounds + 2 + j).toUInt64) = true
        · simp only [hr, ↓reduceIte]
          rcases Option.eq_none_or_eq_some (decodeDigest64 info.2.2.1) with hd | ⟨dSc, hd⟩
          · rw [hd, Option.bind_none, Option.bind_none]
          · rw [hd, Option.bind_some, Option.bind_some]
            have hm := dbAbsorbInfo_mem_mentioned hi
            have hneSt : u 0 ≠ info.2.1 := fun h => hu (mem_dbTouched_of_mentioned (h ▸ hm.1))
            have hneD : u 0 ≠ dSc := fun h => hu (mem_dbTouched_of_mentioned (h ▸ hm.2.1 dSc hd))
            rw [dbTermStateGenWithWeight_update_of_not_touched hNoCol hxNone hu j info.2.1 hneSt]
            rcases Option.eq_none_or_eq_some (dbTermStateGenWithWeight ctx em D j info.2.1) with ht | ⟨ts, ht⟩
            · rw [ht, Option.bind_none, Option.bind_none]
            · rw [ht, Option.bind_some, Option.bind_some, dbPreimageSc_update_of_ne hNoCol hxNone hneD]
        · rw [ite_eq_right hr, ite_eq_right hr]
    · rfl

/-! ### Bad-Query Set & Per-Round Bad Predicates for `verifyWhirZkWithWeightWith` -/

noncomputable def r8WeightBadQuerySetAuxGen (ctx : WhirQromGenCtx) (r7 : R7WeightState)
    (L₁ : Finset Fp5Model[X]) (w0 : Fp5Model → Fp5Model) : Finset (Fin (2 ^ ctx.logLeaves0)) := by
  classical
  let w1 := foldWordStep (GoldilocksExt5.toModel r7.r6.r5.r4.r3.α0) w0 (cosetRep1 ctx.logDom0 ctx.logLeaves0)
  let w2 := foldWordStep (GoldilocksExt5.toModel r7.r6.r5.r4.α1) w1 (cosetRep2 ctx.logDom0 ctx.logLeaves0)
  let w3 := foldWordStep (GoldilocksExt5.toModel r7.r6.r5.α2) w2 (cosetRep3 ctx.logDom0 ctx.logLeaves0)
  let oodPt0 := GoldilocksExt5.toModel r7.r6.ood1Pt0
  let oodVal0 := GoldilocksExt5.toModel r7.ood1Val0
  exact if h : ∃ P₁ ∈ L₁, P₁.eval oodPt0 = oodVal0 then
    let G := Finset.univ.filter fun idx : Fin (2 ^ ctx.logLeaves0) =>
      w3 (cosetDom3Pt ctx.logDom0 ctx.logLeaves0 idx) =
        h.choose.eval (cosetDom3Pt ctx.logDom0 ctx.logLeaves0 idx)
    if 8 * G.card < (ctx.rcAt 0).cert.thrLo then G else ∅
  else ∅

noncomputable def r8WeightBadQuerySetGen (ctx : WhirQromGenCtx) (D : WhirQromX → Option WhirQromY)
    (r7 : R7WeightState) : Finset (Fin (2 ^ ctx.logLeaves0)) :=
  r8WeightBadQuerySetAuxGen ctx r7
    (dbRound1JohnsonList D ctx.pAct (ctx.rcAt 1) r7.r6.root1)
    (dbRound0WeightWordGen ctx D r7.r6.r5.r4.r3.r2.r1)

theorem r8WeightBadQuerySetGen_card_lt (ctx : WhirQromGenCtx) (D : WhirQromX → Option WhirQromY)
    (r7 : R7WeightState) (hthr : 1 ≤ (ctx.rcAt 0).cert.thrLo) :
    8 * (r8WeightBadQuerySetGen ctx D r7).card < (ctx.rcAt 0).cert.thrLo := by
  classical
  unfold r8WeightBadQuerySetGen r8WeightBadQuerySetAuxGen; dsimp only
  split_ifs with h1 h2
  · exact h2
  · rw [Finset.card_empty, Nat.mul_zero]; omega
  · rw [Finset.card_empty, Nat.mul_zero]; omega

theorem r8WeightBadQuerySetGen_eq_of_unique {ctx : WhirQromGenCtx}
    {D : WhirQromX → Option WhirQromY} {r7 : R7WeightState} {P₁ : Fp5Model[X]}
    (hP₁L1 : P₁ ∈ dbRoundJohnsonList D ctx.pAct 1 (ctx.rcAt 1) r7.r6.root1)
    (hP₁Ood : P₁.eval (GoldilocksExt5.toModel r7.r6.ood1Pt0) = GoldilocksExt5.toModel r7.ood1Val0)
    (hUniq : ∀ P ∈ dbRoundJohnsonList D ctx.pAct 1 (ctx.rcAt 1) r7.r6.root1,
      P.eval (GoldilocksExt5.toModel r7.r6.ood1Pt0) = GoldilocksExt5.toModel r7.ood1Val0 → P = P₁)
    (hlt : 8 * (Finset.univ.filter fun idx : Fin (2 ^ ctx.logLeaves0) =>
      foldWordStep (GoldilocksExt5.toModel r7.r6.r5.α2)
        (foldWordStep (GoldilocksExt5.toModel r7.r6.r5.r4.α1)
          (foldWordStep (GoldilocksExt5.toModel r7.r6.r5.r4.r3.α0)
            (dbRound0WeightWordGen ctx D r7.r6.r5.r4.r3.r2.r1) (cosetRep1 ctx.logDom0 ctx.logLeaves0))
          (cosetRep2 ctx.logDom0 ctx.logLeaves0))
        (cosetRep3 ctx.logDom0 ctx.logLeaves0)
        (cosetDom3Pt ctx.logDom0 ctx.logLeaves0 idx) =
      P₁.eval (cosetDom3Pt ctx.logDom0 ctx.logLeaves0 idx)).card < (ctx.rcAt 0).cert.thrLo) :
    r8WeightBadQuerySetGen ctx D r7 =
      Finset.univ.filter fun idx : Fin (2 ^ ctx.logLeaves0) =>
        foldWordStep (GoldilocksExt5.toModel r7.r6.r5.α2)
          (foldWordStep (GoldilocksExt5.toModel r7.r6.r5.r4.α1)
            (foldWordStep (GoldilocksExt5.toModel r7.r6.r5.r4.r3.α0)
              (dbRound0WeightWordGen ctx D r7.r6.r5.r4.r3.r2.r1) (cosetRep1 ctx.logDom0 ctx.logLeaves0))
            (cosetRep2 ctx.logDom0 ctx.logLeaves0))
          (cosetRep3 ctx.logDom0 ctx.logLeaves0)
          (cosetDom3Pt ctx.logDom0 ctx.logLeaves0 idx) =
        P₁.eval (cosetDom3Pt ctx.logDom0 ctx.logLeaves0 idx) := by
  classical
  unfold r8WeightBadQuerySetGen r8WeightBadQuerySetAuxGen; dsimp only
  split_ifs with h1 h2
  · rw [hUniq h1.choose h1.choose_spec.1 h1.choose_spec.2]
  · rw [hUniq h1.choose h1.choose_spec.1 h1.choose_spec.2] at h2; exact False.elim (h2 hlt)
  · exact False.elim (h1 ⟨P₁, hP₁L1, hP₁Ood⟩)

/-- Round-1 bad event for `verifyWhirZkWithWeightWith ... (some em)`: 3-stage peeling of
`(zookRho, batchGamma, betaMask)` with numerator `colMcaNum 2 + colMcaNum 20 + 41 * L_J`! -/
noncomputable def whirR1WeightBadGen (ctx : WhirQromGenCtx) (em : ExtraMaskOpening)
    (D : WhirQromX → Option WhirQromY) (pend : ByteArray) (y : WhirQromY) : Prop :=
  ∃ root0 dMask dMsb dRDots dMaskEval maskTarget,
    decodeDigest64Five pend = some (root0, dMask, dMsb, dRDots, dMaskEval) ∧
    dbPreimageExt5 D .whirSumcheck dMask = some maskTarget ∧
    let ws := xofWords fun i : Fin 24 => y i.succ
    let D0 := cosetDom0 ctx.logDom0 ctx.logLeaves0
    let extPt := ctx.evalPtWithMsb em.msbCoord
    let mleFn : Fp5Model[X] → Fp5Model := fun P => Multilinear.mleEval (polyTable ctx.m0 P) extPt
    let hiMaskFn : Fp5Model[X] → Fp5Model := fun P =>
      Exec.Hop4AirSound.maskInner em.msbWeights (fun off => P.coeff (2 ^ (ctx.m0 - 1) + off))
    let uCols := dbExtractZkCols D ctx.p root0
    let uMask := dbExtractZkMaskCol D ctx.p root0
    let mt := GoldilocksExt5.toModel maskTarget
    let rDotsV := arrayToFinExt5 20 em.rDots
    let me := GoldilocksExt5.toModel em.maskEval
    xofHit3Five ws
      (fun ρM =>
        colMcaBad D0 (ctx.rcAt 0).cert.d (ctx.rcAt 0).cert.thrLo 2 ![uCols 0, uMask] ρM ∨
        colLinClaimBad D0 (ctx.rcAt 0).cert.d (ctx.rcAt 0).cert.thrLo 2 ![uCols 0, uMask]
          mleFn ![ctx.targets 0, mt] ρM ∨
        colLinClaimBad D0 (ctx.rcAt 0).cert.d (ctx.rcAt 0).cert.thrLo 2 ![uCols 0, uMask]
          hiMaskFn ![rDotsV 0, me] ρM)
      (fun ρM γM =>
        colMcaBad D0 (ctx.rcAt 0).cert.d (ctx.rcAt 0).cert.thrLo 20 (zkShiftCols uCols uMask ρM) γM ∨
        colLinClaimBad D0 (ctx.rcAt 0).cert.d (ctx.rcAt 0).cert.thrLo 20 (zkShiftCols uCols uMask ρM)
          mleFn (zkShiftTargets ctx.targets mt ρM) γM ∨
        colLinClaimBad D0 (ctx.rcAt 0).cert.d (ctx.rcAt 0).cert.thrLo 20 (zkShiftCols uCols uMask ρM)
          hiMaskFn (zkShiftTargets rDotsV me ρM) γM)
      (fun ρM γM βM =>
        let w₀ : Fp5Model → Fp5Model := fun x =>
          (∑ c : Fin 20, γM ^ c.val * uCols c x) + ρM * uMask x
        let L₀ := singleJohnsonList D0 (ctx.rcAt 0).cert.d (ctx.rcAt 0).cert.thrLo w₀
        let baseT := (∑ c : Fin 20, ctx.targets c * γM ^ c.val) + mt * ρM
        let extraT := (∑ c : Fin 20, rDotsV c * γM ^ c.val) + me * ρM
        betaMaskClaimBad L₀ extPt em.msbWeights baseT extraT βM)

noncomputable def whirR2WeightBadAtGen (ctx : WhirQromGenCtx) (em : ExtraMaskOpening)
    (D : WhirQromX → Option WhirQromY) (stPrev : Digest64) (pend : ByteArray) (y : WhirQromY) :
    Prop :=
  ∃ d0 d1 r1 v0 v1,
    decodeDigest64Pair pend = some (d0, d1) ∧
    dbR1WeightOfStGen D stPrev = some r1 ∧
    dbPreimageExt5 D .whirOod d0 = some v0 ∧
    dbPreimageExt5 D .whirOod d1 = some v1 ∧
    xofHit1 (xofWords fun i : Fin 24 => y i.succ)
      (combRandBadWithMask
        (singleJohnsonList (cosetDom0 ctx.logDom0 ctx.logLeaves0)
          (ctx.rcAt 0).cert.d (ctx.rcAt 0).cert.thrLo (dbRound0WeightWordGen ctx D r1))
        (ctx.evalPtWithMsb em.msbCoord) em.msbWeights
        (GoldilocksExt5.toModel r1.betaMask) (r1.batchedClaimGen ctx em)
        (GoldilocksExt5.toModel r1.ood0Pt0) (GoldilocksExt5.toModel v0)
        (GoldilocksExt5.toModel r1.ood0Pt1) (GoldilocksExt5.toModel v1))

noncomputable def whirR3WeightBadAtGen (ctx : WhirQromGenCtx) (em : ExtraMaskOpening)
    (D : WhirQromX → Option WhirQromY) (stPrev : Digest64) (pend : ByteArray) (y : WhirQromY) :
    Prop :=
  ∃ (hm : 1 ≤ ctx.numRounds) (dSc : Digest64) (r2 : R2WeightState) (c0 c2 : GoldilocksExt5),
    decodeDigest64 pend = some dSc ∧
    dbR2WeightOfStGen D stPrev = some r2 ∧
    dbPreimageSc D dSc = some (c0, c2) ∧
    let w₀ := dbRound0WeightWordGen ctx D r2.r1
    let L₀ := singleJohnsonList (cosetDom0 ctx.logDom0 ctx.logLeaves0)
      (ctx.rcAt 0).cert.d (ctx.rcAt 0).cert.thrLo w₀
    let wt0 := whirWeight0WithMask (ctx.evalPtWithMsb3 hm em.msbCoord) em.msbWeights
      (GoldilocksExt5.toModel r2.r1.betaMask) (GoldilocksExt5.toModel r2.combRand)
      (GoldilocksExt5.toModel r2.r1.ood0Pt0) (GoldilocksExt5.toModel r2.r1.ood0Pt1)
    xofHit1 (xofWords fun i : Fin 24 => y i.succ) fun α0M =>
      lineFoldMcaBad (cosetDom1 ctx.logDom0 ctx.logLeaves0)
        ((ctx.rcAt 0).cert.d / 2) (((ctx.rcAt 0).cert.thrLo + 2 ^ 1 - 1) / 2 ^ 1)
        (evenWord w₀ (cosetRep1 ctx.logDom0 ctx.logLeaves0))
        (oddWord w₀ (cosetRep1 ctx.logDom0 ctx.logLeaves0)) α0M ∨
      scStepBad (m := ctx.m1 + 2) L₀ (fun P => polyTable (ctx.m1 + 3) P) wt0
        (r2.claim0Gen ctx em) (GoldilocksExt5.toModel c0) (GoldilocksExt5.toModel c2) α0M

noncomputable def whirR4WeightBadAtGen (ctx : WhirQromGenCtx) (em : ExtraMaskOpening)
    (D : WhirQromX → Option WhirQromY) (stPrev : Digest64) (pend : ByteArray) (y : WhirQromY) :
    Prop :=
  ∃ (hm : 1 ≤ ctx.numRounds) (dSc : Digest64) (r3 : R3WeightState) (c0 c2 : GoldilocksExt5),
    decodeDigest64 pend = some dSc ∧
    dbR3WeightOfStGen D stPrev = some r3 ∧
    dbPreimageSc D dSc = some (c0, c2) ∧
    let w₀ := dbRound0WeightWordGen ctx D r3.r2.r1
    let α0M := GoldilocksExt5.toModel r3.α0
    let w₁ := foldWordStep α0M w₀ (cosetRep1 ctx.logDom0 ctx.logLeaves0)
    let L₀ := singleJohnsonList (cosetDom0 ctx.logDom0 ctx.logLeaves0)
      (ctx.rcAt 0).cert.d (ctx.rcAt 0).cert.thrLo w₀
    let wt0 := whirWeight0WithMask (ctx.evalPtWithMsb3 hm em.msbCoord) em.msbWeights
      (GoldilocksExt5.toModel r3.r2.r1.betaMask) (GoldilocksExt5.toModel r3.r2.combRand)
      (GoldilocksExt5.toModel r3.r2.r1.ood0Pt0) (GoldilocksExt5.toModel r3.r2.r1.ood0Pt1)
    let wt1 := foldFirst α0M wt0
    xofHit1 (xofWords fun i : Fin 24 => y i.succ) fun α1M =>
      lineFoldMcaBad (cosetDom2 ctx.logDom0 ctx.logLeaves0)
        ((ctx.rcAt 0).cert.d / 4) (((ctx.rcAt 0).cert.thrLo + 2 ^ 2 - 1) / 2 ^ 2)
        (evenWord w₁ (cosetRep2 ctx.logDom0 ctx.logLeaves0))
        (oddWord w₁ (cosetRep2 ctx.logDom0 ctx.logLeaves0)) α1M ∨
      scStepBad (m := ctx.m1 + 1) L₀ (fun P => foldFirst α0M (polyTable (ctx.m1 + 3) P)) wt1
        (r3.claim1Gen ctx em) (GoldilocksExt5.toModel c0) (GoldilocksExt5.toModel c2) α1M

noncomputable def whirR5WeightBadAtGen (ctx : WhirQromGenCtx) (em : ExtraMaskOpening)
    (D : WhirQromX → Option WhirQromY) (stPrev : Digest64) (pend : ByteArray) (y : WhirQromY) :
    Prop :=
  ∃ (hm : 1 ≤ ctx.numRounds) (dSc : Digest64) (r4 : R4WeightState) (c0 c2 : GoldilocksExt5),
    decodeDigest64 pend = some dSc ∧
    dbR4WeightOfStGen D stPrev = some r4 ∧
    dbPreimageSc D dSc = some (c0, c2) ∧
    let w₀ := dbRound0WeightWordGen ctx D r4.r3.r2.r1
    let α0M := GoldilocksExt5.toModel r4.r3.α0
    let α1M := GoldilocksExt5.toModel r4.α1
    let w₁ := foldWordStep α0M w₀ (cosetRep1 ctx.logDom0 ctx.logLeaves0)
    let w₂ := foldWordStep α1M w₁ (cosetRep2 ctx.logDom0 ctx.logLeaves0)
    let L₀ := singleJohnsonList (cosetDom0 ctx.logDom0 ctx.logLeaves0)
      (ctx.rcAt 0).cert.d (ctx.rcAt 0).cert.thrLo w₀
    let wt0 := whirWeight0WithMask (ctx.evalPtWithMsb3 hm em.msbCoord) em.msbWeights
      (GoldilocksExt5.toModel r4.r3.r2.r1.betaMask) (GoldilocksExt5.toModel r4.r3.r2.combRand)
      (GoldilocksExt5.toModel r4.r3.r2.r1.ood0Pt0) (GoldilocksExt5.toModel r4.r3.r2.r1.ood0Pt1)
    let wt2 := foldFirst α1M (foldFirst α0M wt0)
    xofHit1 (xofWords fun i : Fin 24 => y i.succ) fun α2M =>
      lineFoldMcaBad (cosetDom3 ctx.logDom0 ctx.logLeaves0)
        ((ctx.rcAt 0).cert.d / 8) (((ctx.rcAt 0).cert.thrLo + 2 ^ 3 - 1) / 2 ^ 3)
        (evenWord w₂ (cosetRep3 ctx.logDom0 ctx.logLeaves0))
        (oddWord w₂ (cosetRep3 ctx.logDom0 ctx.logLeaves0)) α2M ∨
      scStepBad (m := ctx.m1) L₀
        (fun P => foldFirst α1M (foldFirst α0M (polyTable (ctx.m1 + 3) P))) wt2
        (r4.claim2Gen ctx em) (GoldilocksExt5.toModel c0) (GoldilocksExt5.toModel c2) α2M

noncomputable def whirPow0WeightBadAtGen (ctx : WhirQromGenCtx) (em : ExtraMaskOpening)
    (D : WhirQromX → Option WhirQromY) (st7 : Digest64) (y : WhirQromY) : Prop :=
  ∃ (hm : 1 ≤ ctx.numRounds) (hlog : ctx.logLeaves0 < 64) (hq : (ctx.rcAt 0).numQueries + 60 ≤ 192)
    (r7 : R7WeightState),
    dbR7WeightOfStGen D st7 = some r7 ∧
    let ws := xofWords fun i : Fin 24 => y i.succ
    let B := r8WeightBadQuerySetGen ctx D r7
    let L₁ := dbRound1JohnsonList D ctx.pAct (ctx.rcAt 1) r7.r6.root1
    let w₀ := dbRound0WeightWordGen ctx D r7.r6.r5.r4.r3.r2.r1
    let α0M := GoldilocksExt5.toModel r7.r6.r5.r4.r3.α0
    let α1M := GoldilocksExt5.toModel r7.r6.r5.r4.α1
    let α2M := GoldilocksExt5.toModel r7.r6.r5.α2
    let w₁ := foldWordStep α0M w₀ (cosetRep1 ctx.logDom0 ctx.logLeaves0)
    let w₂ := foldWordStep α1M w₁ (cosetRep2 ctx.logDom0 ctx.logLeaves0)
    let w₃ := foldWordStep α2M w₂ (cosetRep3 ctx.logDom0 ctx.logLeaves0)
    let wt0 := whirWeight0WithMask (ctx.evalPtWithMsb3 hm em.msbCoord) em.msbWeights
      (GoldilocksExt5.toModel r7.r6.r5.r4.r3.r2.r1.betaMask)
      (GoldilocksExt5.toModel r7.r6.r5.r4.r3.r2.combRand)
      (GoldilocksExt5.toModel r7.r6.r5.r4.r3.r2.r1.ood0Pt0)
      (GoldilocksExt5.toModel r7.r6.r5.r4.r3.r2.r1.ood0Pt1)
    let wt3 := foldFirst α2M (foldFirst α1M (foldFirst α0M wt0))
    ((checkPowDigest (ctx.rcAt 0).qpow (y 0) = true ∧
      ∀ j : Fin (ctx.rcAt 0).numQueries,
        (⟨maskQueryWord ctx.logLeaves0 (ws ⟨j.val, by omega⟩),
          maskQueryWord_lt hlog _⟩ : Fin (2 ^ ctx.logLeaves0)) ∈ B) ∨
     xofHitAt ws (ctx.rcAt 0).numQueries fun srM =>
       let qIdx : Fin (ctx.rcAt 0).numQueries → Fin (2 ^ ctx.logLeaves0) := fun j =>
         ⟨maskQueryWord ctx.logLeaves0 (ws ⟨j.val, by omega⟩), maskQueryWord_lt hlog _⟩
       let qPts : Fin (ctx.rcAt 0).numQueries → Fp5Model := fun j =>
         cosetDom3Pt ctx.logDom0 ctx.logLeaves0 (qIdx j)
       let qVals : Fin (ctx.rcAt 0).numQueries → Fp5Model := fun j => w₃ (qPts j)
       shiftBatchBad L₁ wt3 (r7.r6.r5.claim3Gen ctx em)
         (GoldilocksExt5.toModel r7.r6.ood1Pt0) (GoldilocksExt5.toModel r7.ood1Val0)
         (GoldilocksExt5.toModel r7.r6.ood1Pt1) (GoldilocksExt5.toModel r7.ood1Val1)
         qPts qVals srM)

noncomputable def whirFinalPowBadAtGenWithWeight (ctx : WhirQromGenCtx) (em : ExtraMaskOpening)
    (D : WhirQromX → Option WhirQromY) (stFin : Digest64) (y : WhirQromY) : Prop :=
  let k := ctx.numRounds - 1
  ∃ (hlog : ctx.logLeavesAt k < 64) (hq : (ctx.rcAt k).numQueries + 60 ≤ 192)
    (rFin : FinalResStateGen ctx),
    dbFinalResGenWithWeight ctx em D stFin = some rFin ∧
    let ws := xofWords fun i : Fin 24 => y i.succ
    let B := finalPowBadQuerySetGen ctx D rFin
    checkPowDigest (ctx.rcAt k).qpow (y 0) = true ∧
    ∀ j : Fin (ctx.rcAt k).numQueries,
      (⟨maskQueryWord (ctx.logLeavesAt k) (ws ⟨j.val, by omega⟩),
        maskQueryWord_lt hlog _⟩ : Fin (2 ^ ctx.logLeavesAt k)) ∈ B

noncomputable def whirTermBadAtGenWithWeight (ctx : WhirQromGenCtx) (em : ExtraMaskOpening)
    (D : WhirQromX → Option WhirQromY) (j : ℕ) (stPrev : Digest64) (pend : ByteArray)
    (y : WhirQromY) : Prop :=
  ∃ (hj : j < ctx.fln) (dSc : Digest64) (tsPrev : TermScState (ctx.fln - j))
    (c0 c2 : GoldilocksExt5),
    decodeDigest64 pend = some dSc ∧
    dbTermStateGenWithWeight ctx em D j stPrev = some tsPrev ∧
    dbPreimageSc D dSc = some (c0, c2) ∧
    let ts := castTermScState (by omega : ctx.fln - j = (ctx.fln - (j + 1)) + 1) tsPrev
    xofHit1 (xofWords fun i : Fin 24 => y i.succ) fun αM =>
      scStepBad (m := ctx.fln - (j + 1)) ({0} : Finset Fp5Model[X]) (fun _ => ts.poly) ts.wt
        ts.claim (GoldilocksExt5.toModel c0) (GoldilocksExt5.toModel c2) αM

noncomputable def whirPowBadAtGenWithWeight (ctx : WhirQromGenCtx) (em : ExtraMaskOpening)
    (D : WhirQromX → Option WhirQromY) (stPrev : Digest64) (y : WhirQromY) : Prop :=
  ∃ info, dbAbsorbInfo D stPrev = some info ∧
    let rn := info.1.toNat
    let R := ctx.numRounds
    (rn = 7 ∧ whirPow0WeightBadAtGen ctx em D stPrev y) ∨
    (13 ≤ rn ∧ rn < 6 * R ∧ rn % 6 = 1 ∧
      let k := (rn - 7) / 6
      whirInterPowBadAtGen ctx k (k + 1) (dbEntryAtGenWithWeight ctx em k) (6 * k + 2).toUInt64
        D stPrev y) ∨
    (rn = 6 * R ∧ whirFinalPowBadAtGenWithWeight ctx em D stPrev y)

noncomputable def whirAbsorbBadAtGenWithWeight (ctx : WhirQromGenCtx) (em : ExtraMaskOpening)
    (D : WhirQromX → Option WhirQromY) (r : UInt64) (stPrev : Digest64) (pend : ByteArray)
    (y : WhirQromY) : Prop :=
  let rn := r.toNat
  let R := ctx.numRounds
  let k := (rn - 3) / 6
  (rn = 1 ∧ whirR1WeightBadGen ctx em D pend y) ∨
  (rn = 2 ∧ whirR2WeightBadAtGen ctx em D stPrev pend y) ∨
  (rn = 3 ∧ whirR3WeightBadAtGen ctx em D stPrev pend y) ∨
  (rn = 4 ∧ whirR4WeightBadAtGen ctx em D stPrev pend y) ∨
  (rn = 5 ∧ whirR5WeightBadAtGen ctx em D stPrev pend y) ∨
  (rn = 6 ∧ whirR6BadAtGen ctx D pend y) ∨
  (9 ≤ rn ∧ rn < 6 * R ∧ rn % 6 = 3 ∧
    whirInterSc1BadAtGen ctx k (dbEntryAtGenWithWeight ctx em k) D stPrev pend y) ∨
  (9 ≤ rn ∧ rn < 6 * R ∧ rn % 6 = 4 ∧
    whirInterSc2BadAtGen ctx k (dbEntryAtGenWithWeight ctx em k) (6 * k + 2).toUInt64 D stPrev pend y) ∨
  (9 ≤ rn ∧ rn < 6 * R ∧ rn % 6 = 5 ∧
    whirInterSc3BadAtGen ctx k (dbEntryAtGenWithWeight ctx em k) (6 * k + 2).toUInt64 D stPrev pend y) ∨
  (9 ≤ rn ∧ rn ≤ 6 * (R - 1) ∧ rn % 6 = 0 ∧
    whirInterOodBadAtGen ctx (k + 1) D pend y) ∨
  (6 * R + 2 ≤ rn ∧ rn < 6 * R + 2 + ctx.fln ∧
    whirTermBadAtGenWithWeight ctx em D (rn - (6 * R + 2)) stPrev pend y)

noncomputable def whirKeyBadAtGenWithWeight (ctx : WhirQromGenCtx) (em : ExtraMaskOpening)
    (D : WhirQromX → Option WhirQromY) (x : WhirQromX) (y : WhirQromY) : Prop :=
  (∃ bb r stPrev pend, x = .hash .whirAbsorb bb ∧
    decodeAbsorbMsg bb.toByteArray = some (r, stPrev, pend) ∧
    whirAbsorbBadAtGenWithWeight ctx em D r stPrev pend y) ∨
  (∃ bb nonce stPrev, x = .hash .whirPow bb ∧
    decodePowMsg bb.toByteArray = some (nonce, stPrev) ∧
    whirPowBadAtGenWithWeight ctx em D stPrev y)

/-- **Generalized `R`-Round Hash-Only QROM Database Bad Event for `verifyWhirZkWithWeightWith` (`F9 05`).** -/
def WhirDbBadGenWithWeight (ctx : WhirQromGenCtx) (em : ExtraMaskOpening)
    (D : WhirQromX → Option WhirQromY) : Prop :=
  DbHasCollision whirObs D ∨ ∃ x y, D x = some y ∧ whirKeyBadAtGenWithWeight ctx em D x y

/-! ### Causal Invariance Under Fresh Inserts (`WithWeight`) -/

private theorem whirR1WeightBadGen_update {ctx : WhirQromGenCtx} {em : ExtraMaskOpening}
    {D : WhirQromX → Option WhirQromY} {xNew : WhirQromX} {u y : WhirQromY} {pend : ByteArray}
    (hNoCol : ¬ DbHasCollision whirObs D) (hxNone : D xNew = none) (huT : u 0 ∉ dbTouchedDigests D)
    (h5 : ∀ d0 d1 d2 d3 d4, decodeDigest64Five pend = some (d0, d1, d2, d3, d4) →
      u 0 ≠ d0 ∧ u 0 ≠ d1) :
    whirR1WeightBadGen ctx em (Function.update D xNew (some u)) pend y ↔
      whirR1WeightBadGen ctx em D pend y := by
  refine exists_congr fun root0 => exists_congr fun dMask => exists_congr fun dMsb =>
    exists_congr fun dRDots => exists_congr fun dMaskEval => exists_congr fun mt =>
    and_congr_right fun hp => ?_
  have hne := h5 root0 dMask dMsb dRDots dMaskEval hp
  have hpre := dbPreimageExt5_update_of_ne (dom := .whirSumcheck) hNoCol hxNone hne.2
  have hcols : dbExtractZkCols (Function.update D xNew (some u)) ctx.p root0 =
      dbExtractZkCols D ctx.p root0 := by
    funext c; exact dbExtractBaseCol_update_of_ne_root hNoCol hxNone huT hne.1 _ _ _ _ _
  have hmsk : dbExtractZkMaskCol (Function.update D xNew (some u)) ctx.p root0 =
      dbExtractZkMaskCol D ctx.p root0 :=
    dbExtractZkMaskCol_update_of_ne_root hNoCol hxNone huT hne.1
  rw [hpre, hcols, hmsk]

private theorem whirR2WeightBadAtGen_update {ctx : WhirQromGenCtx} {em : ExtraMaskOpening}
    {D : WhirQromX → Option WhirQromY} {xNew : WhirQromX} {u y : WhirQromY}
    {stPrev : Digest64} {pend : ByteArray}
    (hNoCol : ¬ DbHasCollision whirObs D) (hxNone : D xNew = none) (huT : u 0 ∉ dbTouchedDigests D)
    (hneSt : u 0 ≠ stPrev)
    (h2 : ∀ d0 d1, decodeDigest64Pair pend = some (d0, d1) → u 0 ≠ d0 ∧ u 0 ≠ d1) :
    whirR2WeightBadAtGen ctx em (Function.update D xNew (some u)) stPrev pend y ↔
      whirR2WeightBadAtGen ctx em D stPrev pend y := by
  refine exists_congr fun d0 => exists_congr fun d1 => exists_congr fun r1 =>
    exists_congr fun v0 => exists_congr fun v1 => and_congr_right fun hp => ?_
  have hne := h2 d0 d1 hp
  rw [dbR1WeightOfStGen_update_of_not_touched hNoCol hxNone huT hneSt,
    dbPreimageExt5_update_of_ne hNoCol hxNone hne.1,
    dbPreimageExt5_update_of_ne hNoCol hxNone hne.2]
  refine and_congr_right fun hr1 => and_congr_right fun _ => and_congr_right fun _ => ?_
  rw [dbRound0WeightWordGen_update_of_not_touched hNoCol hxNone huT (dbR1WeightOfStGen_root0_mem hr1)]

private theorem whirR3WeightBadAtGen_update {ctx : WhirQromGenCtx} {em : ExtraMaskOpening}
    {D : WhirQromX → Option WhirQromY} {xNew : WhirQromX} {u y : WhirQromY}
    {stPrev : Digest64} {pend : ByteArray}
    (hNoCol : ¬ DbHasCollision whirObs D) (hxNone : D xNew = none) (huT : u 0 ∉ dbTouchedDigests D)
    (hneSt : u 0 ≠ stPrev) (h1 : ∀ d0, decodeDigest64 pend = some d0 → u 0 ≠ d0) :
    whirR3WeightBadAtGen ctx em (Function.update D xNew (some u)) stPrev pend y ↔
      whirR3WeightBadAtGen ctx em D stPrev pend y := by
  refine exists_congr fun _ => exists_congr fun dSc => exists_congr fun r2 =>
    exists_congr fun c0 => exists_congr fun c2 => and_congr_right fun hd => ?_
  rw [dbR2WeightOfStGen_update_of_not_touched hNoCol hxNone huT hneSt,
    dbPreimageSc_update_of_ne hNoCol hxNone (h1 dSc hd)]
  refine and_congr_right fun hr2 => and_congr_right fun _ => ?_
  rw [dbRound0WeightWordGen_update_of_not_touched hNoCol hxNone huT (dbR2WeightOfStGen_root0_mem hr2)]

private theorem whirR4WeightBadAtGen_update {ctx : WhirQromGenCtx} {em : ExtraMaskOpening}
    {D : WhirQromX → Option WhirQromY} {xNew : WhirQromX} {u y : WhirQromY}
    {stPrev : Digest64} {pend : ByteArray}
    (hNoCol : ¬ DbHasCollision whirObs D) (hxNone : D xNew = none) (huT : u 0 ∉ dbTouchedDigests D)
    (hneSt : u 0 ≠ stPrev) (h1 : ∀ d0, decodeDigest64 pend = some d0 → u 0 ≠ d0) :
    whirR4WeightBadAtGen ctx em (Function.update D xNew (some u)) stPrev pend y ↔
      whirR4WeightBadAtGen ctx em D stPrev pend y := by
  refine exists_congr fun _ => exists_congr fun dSc => exists_congr fun r3 =>
    exists_congr fun c0 => exists_congr fun c2 => and_congr_right fun hd => ?_
  rw [dbR3WeightOfStGen_update_of_not_touched hNoCol hxNone huT hneSt,
    dbPreimageSc_update_of_ne hNoCol hxNone (h1 dSc hd)]
  refine and_congr_right fun hr3 => and_congr_right fun _ => ?_
  rw [dbRound0WeightWordGen_update_of_not_touched hNoCol hxNone huT (dbR3WeightOfStGen_root0_mem hr3)]

private theorem whirR5WeightBadAtGen_update {ctx : WhirQromGenCtx} {em : ExtraMaskOpening}
    {D : WhirQromX → Option WhirQromY} {xNew : WhirQromX} {u y : WhirQromY}
    {stPrev : Digest64} {pend : ByteArray}
    (hNoCol : ¬ DbHasCollision whirObs D) (hxNone : D xNew = none) (huT : u 0 ∉ dbTouchedDigests D)
    (hneSt : u 0 ≠ stPrev) (h1 : ∀ d0, decodeDigest64 pend = some d0 → u 0 ≠ d0) :
    whirR5WeightBadAtGen ctx em (Function.update D xNew (some u)) stPrev pend y ↔
      whirR5WeightBadAtGen ctx em D stPrev pend y := by
  refine exists_congr fun _ => exists_congr fun dSc => exists_congr fun r4 =>
    exists_congr fun c0 => exists_congr fun c2 => and_congr_right fun hd => ?_
  rw [dbR4WeightOfStGen_update_of_not_touched hNoCol hxNone huT hneSt,
    dbPreimageSc_update_of_ne hNoCol hxNone (h1 dSc hd)]
  refine and_congr_right fun hr4 => and_congr_right fun _ => ?_
  rw [dbRound0WeightWordGen_update_of_not_touched hNoCol hxNone huT (dbR4WeightOfStGen_root0_mem hr4)]

private theorem whirPow0WeightBadAtGen_update {ctx : WhirQromGenCtx} {em : ExtraMaskOpening}
    {D : WhirQromX → Option WhirQromY} {xNew : WhirQromX} {u y : WhirQromY} {st7 : Digest64}
    (hNoCol : ¬ DbHasCollision whirObs D) (hxNone : D xNew = none) (huT : u 0 ∉ dbTouchedDigests D)
    (hneSt : u 0 ≠ st7) :
    whirPow0WeightBadAtGen ctx em (Function.update D xNew (some u)) st7 y ↔
      whirPow0WeightBadAtGen ctx em D st7 y := by
  refine exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    exists_congr fun r7 => ?_
  rw [dbR7WeightOfStGen_update_of_not_touched hNoCol hxNone huT hneSt]
  refine and_congr_right fun h7 => ?_
  have hroots := dbR7WeightOfStGen_roots_mem h7
  have hL1 := dbRound1JohnsonList_update_of_not_touched (pAct := ctx.pAct) (rc1 := ctx.rcAt 1)
    hNoCol hxNone huT hroots.2
  have hw0 := dbRound0WeightWordGen_update_of_not_touched (ctx := ctx) hNoCol hxNone huT hroots.1
  have hB : r8WeightBadQuerySetGen ctx (Function.update D xNew (some u)) r7 =
      r8WeightBadQuerySetGen ctx D r7 := by
    unfold r8WeightBadQuerySetGen; rw [hL1, hw0]
  rw [hB, hL1, hw0]

private theorem whirFinalPowBadAtGenWithWeight_update {ctx : WhirQromGenCtx} {em : ExtraMaskOpening}
    {D : WhirQromX → Option WhirQromY} {xNew : WhirQromX} {u y : WhirQromY} {stFin : Digest64}
    (hNoCol : ¬ DbHasCollision whirObs D) (hxNone : D xNew = none) (huT : u 0 ∉ dbTouchedDigests D)
    (hneSt : u 0 ≠ stFin) :
    whirFinalPowBadAtGenWithWeight ctx em (Function.update D xNew (some u)) stFin y ↔
      whirFinalPowBadAtGenWithWeight ctx em D stFin y := by
  refine exists_congr fun _ => exists_congr fun _ => exists_congr fun rFin => ?_
  rw [dbFinalResGenWithWeight_update_of_not_touched hNoCol hxNone huT hneSt]
  refine and_congr_right fun hrFin => ?_
  have hw := dbExtractRoundWord_update_of_not_touched (pAct := ctx.pAct) (r := ctx.numRounds - 1)
    hNoCol hxNone huT (dbFinalResGenWithWeight_root_mem hrFin)
  have hB : finalPowBadQuerySetGen ctx (Function.update D xNew (some u)) rFin =
      finalPowBadQuerySetGen ctx D rFin := by
    unfold finalPowBadQuerySetGen; rw [hw]
  rw [hB]

private theorem whirTermBadAtGenWithWeight_update {ctx : WhirQromGenCtx} {em : ExtraMaskOpening}
    {D : WhirQromX → Option WhirQromY} {xNew : WhirQromX} {u y : WhirQromY}
    {j : ℕ} {stPrev : Digest64} {pend : ByteArray}
    (hNoCol : ¬ DbHasCollision whirObs D) (hxNone : D xNew = none) (huT : u 0 ∉ dbTouchedDigests D)
    (hneSt : u 0 ≠ stPrev) (h1 : ∀ d0, decodeDigest64 pend = some d0 → u 0 ≠ d0) :
    whirTermBadAtGenWithWeight ctx em (Function.update D xNew (some u)) j stPrev pend y ↔
      whirTermBadAtGenWithWeight ctx em D j stPrev pend y := by
  refine exists_congr fun _ => exists_congr fun dSc => exists_congr fun tsPrev =>
    exists_congr fun c0 => exists_congr fun c2 => and_congr_right fun hd => ?_
  rw [dbTermStateGenWithWeight_update_of_not_touched hNoCol hxNone huT j stPrev hneSt,
    dbPreimageSc_update_of_ne hNoCol hxNone (h1 dSc hd)]

theorem whirKeyBadAtGenWithWeight_update_of_not_touched {ctx : WhirQromGenCtx}
    {em : ExtraMaskOpening} {D : WhirQromX → Option WhirQromY}
    {xNew x : WhirQromX} {u y : WhirQromY}
    (hNoCol : ¬ DbHasCollision whirObs D) (hxNone : D xNew = none)
    (huT : u 0 ∉ dbTouchedDigests D) (huX : u 0 ∉ keyRefDigests x) :
    whirKeyBadAtGenWithWeight ctx em (Function.update D xNew (some u)) x y ↔
      whirKeyBadAtGenWithWeight ctx em D x y := by
  refine or_congr ?_ ?_
  · refine exists_congr fun bb => exists_congr fun r => exists_congr fun stPrev =>
      exists_congr fun pend => and_congr_right fun hx => and_congr_right fun hdec => ?_
    subst hx
    have hmem := whirKeyRef_absorb_mem hdec
    have hneSt : u 0 ≠ stPrev := fun h => huX (h ▸ hmem.1)
    have h1 : ∀ d0, decodeDigest64 pend = some d0 → u 0 ≠ d0 :=
      fun d0 hd h => huX (h ▸ hmem.2.1 d0 hd)
    have h2 : ∀ d0 d1, decodeDigest64Pair pend = some (d0, d1) → u 0 ≠ d0 ∧ u 0 ≠ d1 :=
      fun d0 d1 hp => ⟨fun h => huX (h ▸ (hmem.2.2 d0 d1 hp).1),
        fun h => huX (h ▸ (hmem.2.2 d0 d1 hp).2)⟩
    have h5 : ∀ d0 d1 d2 d3 d4, decodeDigest64Five pend = some (d0, d1, d2, d3, d4) →
        u 0 ≠ d0 ∧ u 0 ≠ d1 :=
      fun d0 d1 d2 d3 d4 hp =>
        let hm5 := whirKeyRef_absorb_mem_five hdec hp
        ⟨fun h => huX (h ▸ hm5.1), fun h => huX (h ▸ hm5.2.1)⟩
    unfold whirAbsorbBadAtGenWithWeight
    exact
      or_congr (and_congr_right fun _ => whirR1WeightBadGen_update hNoCol hxNone huT h5) <|
      or_congr (and_congr_right fun _ => whirR2WeightBadAtGen_update hNoCol hxNone huT hneSt h2) <|
      or_congr (and_congr_right fun _ => whirR3WeightBadAtGen_update hNoCol hxNone huT hneSt h1) <|
      or_congr (and_congr_right fun _ => whirR4WeightBadAtGen_update hNoCol hxNone huT hneSt h1) <|
      or_congr (and_congr_right fun _ => whirR5WeightBadAtGen_update hNoCol hxNone huT hneSt h1) <|
      or_congr (and_congr_right fun _ => whirR6BadAtGen_update hNoCol hxNone huT h1) <|
      or_congr (and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
        whirInterSc1BadAtGen_update (ctx := ctx) (k := (r.toNat - 3) / 6)
          (mOut := ctx.mAt ((r.toNat - 3) / 6 + 1))
          (entryOf := dbEntryAtGenWithWeight ctx em ((r.toNat - 3) / 6))
          (fun _ _ _ he => dbEntryAtGenWithWeight_root_mem he)
          (fun _ _ _ _ hc hn ht hs => dbEntryAtGenWithWeight_update_of_not_touched _ hc hn ht hs)
          hNoCol hxNone huT hneSt h1) <|
      or_congr (and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
        whirInterSc2BadAtGen_update (ctx := ctx) (k := (r.toNat - 3) / 6)
          (mOut := ctx.mAt ((r.toNat - 3) / 6 + 1))
          (entryOf := dbEntryAtGenWithWeight ctx em ((r.toNat - 3) / 6))
          (rBase := (6 * ((r.toNat - 3) / 6) + 2).toUInt64)
          (fun _ _ _ he => dbEntryAtGenWithWeight_root_mem he)
          (fun _ _ _ _ hc hn ht hs => dbEntryAtGenWithWeight_update_of_not_touched _ hc hn ht hs)
          hNoCol hxNone huT hneSt h1) <|
      or_congr (and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
        whirInterSc3BadAtGen_update (ctx := ctx) (k := (r.toNat - 3) / 6)
          (mOut := ctx.mAt ((r.toNat - 3) / 6 + 1))
          (entryOf := dbEntryAtGenWithWeight ctx em ((r.toNat - 3) / 6))
          (rBase := (6 * ((r.toNat - 3) / 6) + 2).toUInt64)
          (fun _ _ _ he => dbEntryAtGenWithWeight_root_mem he)
          (fun _ _ _ _ hc hn ht hs => dbEntryAtGenWithWeight_update_of_not_touched _ hc hn ht hs)
          hNoCol hxNone huT hneSt h1) <|
      or_congr (and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
        whirInterOodBadAtGen_update hNoCol hxNone huT h1) <|
      and_congr_right fun _ => and_congr_right fun _ =>
        whirTermBadAtGenWithWeight_update hNoCol hxNone huT hneSt h1
  · refine exists_congr fun bb => exists_congr fun nonce => exists_congr fun stPrev =>
      and_congr_right fun hx => and_congr_right fun hdec => ?_
    subst hx
    have hneSt : u 0 ≠ stPrev := fun h => huX (h ▸ whirKeyRef_pow_mem hdec)
    unfold whirPowBadAtGenWithWeight
    refine exists_congr fun info => ?_
    rw [dbAbsorbInfo_update_of_ne hNoCol hxNone hneSt]
    exact and_congr_right fun _ =>
      or_congr (and_congr_right fun _ => whirPow0WeightBadAtGen_update hNoCol hxNone huT hneSt) <|
      or_congr (and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
        whirInterPowBadAtGen_update (ctx := ctx)
          (k := (info.1.toNat - 7) / 6) (kNext := (info.1.toNat - 7) / 6 + 1)
          (mOut := ctx.mAt ((info.1.toNat - 7) / 6 + 1))
          (entryOf := dbEntryAtGenWithWeight ctx em ((info.1.toNat - 7) / 6))
          (rBase := (6 * ((info.1.toNat - 7) / 6) + 2).toUInt64)
          (fun _ _ _ he => dbEntryAtGenWithWeight_root_mem he)
          (fun _ _ _ _ hc hn ht hs => dbEntryAtGenWithWeight_update_of_not_touched _ hc hn ht hs)
          hNoCol hxNone huT hneSt) <|
      and_congr_right fun _ => whirFinalPowBadAtGenWithWeight_update hNoCol hxNone huT hneSt

/-! ### Per-Key Uniform `FractionLE` Bounds (`≤ (15 / 16) / 2 ^ 259`, `WithWeight`) -/

private theorem fractionLE_whirR1WeightBadGen {ctx : WhirQromGenCtx} {em : ExtraMaskOpening}
    (hctx : ctx.OK) (hStep0W : (ctx.rcAt 0).step0WeightOK259)
    (D : WhirQromX → Option WhirQromY) (pend : ByteArray) :
    FractionLE (fun y : WhirQromY => whirR1WeightBadGen ctx em D pend y)
      ((15 / 16 : ℝ) / (2 : ℝ) ^ 259) := by
  have h0lt : 0 < ctx.numRounds := by have := hctx.numRoundsGe2; omega
  have hdom0 : (cosetDom0 ctx.logDom0 ctx.logLeaves0).card = (ctx.rcAt 0).cert.n :=
    hctx.domAt_card h0lt
  rcases Option.eq_none_or_eq_some (decodeDigest64Five pend) with hp | ⟨⟨root0, dMask, dMsb, dRDots, dMaskEval⟩, hp⟩
  · exact fractionLE_false_whir_259.mono_left fun y ⟨_, _, _, _, _, _, h1, _⟩ => by rw [hp] at h1; cases h1
  · rcases Option.eq_none_or_eq_some (dbPreimageExt5 D .whirSumcheck dMask) with hm0 | ⟨mt, hm0⟩
    · exact fractionLE_false_whir_259.mono_left fun y ⟨_, _, _, _, _, _, h1, h2, _⟩ => by
        have heq := Option.some.inj (h1.symm.trans hp)
        simp only [Prod.mk.injEq] at heq
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := heq
        rw [hm0] at h2; cases h2
    · let D0 := cosetDom0 ctx.logDom0 ctx.logLeaves0
      let extPt := ctx.evalPtWithMsb em.msbCoord
      let mleFn : Fp5Model[X] → Fp5Model := fun P => Multilinear.mleEval (polyTable ctx.m0 P) extPt
      let hiMaskFn : Fp5Model[X] → Fp5Model := fun P =>
        Exec.Hop4AirSound.maskInner em.msbWeights (fun off => P.coeff (2 ^ (ctx.m0 - 1) + off))
      let uCols := dbExtractZkCols D ctx.p root0
      let uMask := dbExtractZkMaskCol D ctx.p root0
      let rDotsV := arrayToFinExt5 20 em.rDots
      let me := GoldilocksExt5.toModel em.maskEval
      have hJ0 : D0.card * ((ctx.rcAt 0).cert.d - 1) < (ctx.rcAt 0).cert.thrLo ^ 2 := by
        rw [hdom0]; exact hStep0W.1.2.1
      have hP1 := fractionLE_colMcaBad_or_two_claims_259 (ctx.rcAt 0) hStep0W.1 2 D0 hdom0
        ![uCols 0, uMask] mleFn hiMaskFn
        ![ctx.targets 0, GoldilocksExt5.toModel mt] ![rDotsV 0, me]
      have hP2 : ∀ ρ : Fp5Model, FractionLE (fun γ : Fp5Model =>
            colMcaBad D0 (ctx.rcAt 0).cert.d (ctx.rcAt 0).cert.thrLo 20 (zkShiftCols uCols uMask ρ) γ ∨
            colLinClaimBad D0 (ctx.rcAt 0).cert.d (ctx.rcAt 0).cert.thrLo 20 (zkShiftCols uCols uMask ρ)
              mleFn (zkShiftTargets ctx.targets (GoldilocksExt5.toModel mt) ρ) γ ∨
            colLinClaimBad D0 (ctx.rcAt 0).cert.d (ctx.rcAt 0).cert.thrLo 20 (zkShiftCols uCols uMask ρ)
              hiMaskFn (zkShiftTargets rDotsV me ρ) γ)
          ((((ctx.rcAt 0).colMcaNum 20 +
              2 * (20 - 1) * johnsonListBound (ctx.rcAt 0).cert.n (ctx.rcAt 0).cert.d (ctx.rcAt 0).cert.thrLo : ℕ) : ℝ) /
            (Fintype.card Fp5Model : ℝ)) := fun ρ =>
        fractionLE_colMcaBad_or_two_claims_259 (ctx.rcAt 0) hStep0W.1 20 D0 hdom0
          (zkShiftCols uCols uMask ρ) mleFn hiMaskFn
          (zkShiftTargets ctx.targets (GoldilocksExt5.toModel mt) ρ)
          (zkShiftTargets rDotsV me ρ)
      have hP3 : ∀ ρ γ : Fp5Model, FractionLE (fun β : Fp5Model =>
            let w₀ : Fp5Model → Fp5Model := fun x =>
              (∑ c : Fin 20, γ ^ c.val * uCols c x) + ρ * uMask x
            let L₀ := singleJohnsonList D0 (ctx.rcAt 0).cert.d (ctx.rcAt 0).cert.thrLo w₀
            let baseT := (∑ c : Fin 20, ctx.targets c * γ ^ c.val) + GoldilocksExt5.toModel mt * ρ
            let extraT := (∑ c : Fin 20, rDotsV c * γ ^ c.val) + me * ρ
            betaMaskClaimBad L₀ extPt em.msbWeights baseT extraT β)
          (((1 * johnsonListBound (ctx.rcAt 0).cert.n (ctx.rcAt 0).cert.d (ctx.rcAt 0).cert.thrLo : ℕ) : ℝ) /
            (Fintype.card Fp5Model : ℝ)) := fun ρ γ =>
        fractionLE_betaMaskClaimBad _ (by rw [← hdom0]; exact singleJohnsonList_card_le hJ0 _)
          extPt em.msbWeights _ _
      have hAll := fractionLE_whirQromY_abs_fiveExt5 hP1 hP2 hP3
      refine (hAll.mono_left fun y hy => ?_).mono_right ?_
      · rcases hy with ⟨r0', dM', dMsb', dRD', dME', mt', h1, h2, hhit⟩
        have heq := Option.some.inj (h1.symm.trans hp)
        simp only [Prod.mk.injEq] at heq
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := heq
        have hmt : mt' = mt := Option.some.inj (h2.symm.trans hm0)
        subst hmt
        exact (xofHit3Five_iff_match _ _ _ _).mp hhit
      · have hsum :
            ((((ctx.rcAt 0).colMcaNum 2 + 2 * (2 - 1) *
                johnsonListBound (ctx.rcAt 0).cert.n (ctx.rcAt 0).cert.d (ctx.rcAt 0).cert.thrLo : ℕ) : ℝ) /
              (Fintype.card Fp5Model : ℝ)) +
            ((((ctx.rcAt 0).colMcaNum 20 + 2 * (20 - 1) *
                johnsonListBound (ctx.rcAt 0).cert.n (ctx.rcAt 0).cert.d (ctx.rcAt 0).cert.thrLo : ℕ) : ℝ) /
              (Fintype.card Fp5Model : ℝ)) +
            (((1 * johnsonListBound (ctx.rcAt 0).cert.n (ctx.rcAt 0).cert.d (ctx.rcAt 0).cert.thrLo : ℕ) : ℝ) /
              (Fintype.card Fp5Model : ℝ)) =
            (((ctx.rcAt 0).colMcaNum 2 + (ctx.rcAt 0).colMcaNum 20 +
                41 * johnsonListBound (ctx.rcAt 0).cert.n (ctx.rcAt 0).cert.d (ctx.rcAt 0).cert.thrLo : ℕ) : ℝ) /
              (Fintype.card Fp5Model : ℝ) := by
          rw [← add_div, ← add_div]
          have hNat :
              ((ctx.rcAt 0).colMcaNum 2 + 2 * (2 - 1) *
                  johnsonListBound (ctx.rcAt 0).cert.n (ctx.rcAt 0).cert.d (ctx.rcAt 0).cert.thrLo) +
              ((ctx.rcAt 0).colMcaNum 20 + 2 * (20 - 1) *
                  johnsonListBound (ctx.rcAt 0).cert.n (ctx.rcAt 0).cert.d (ctx.rcAt 0).cert.thrLo) +
              (1 * johnsonListBound (ctx.rcAt 0).cert.n (ctx.rcAt 0).cert.d (ctx.rcAt 0).cert.thrLo) =
              (ctx.rcAt 0).colMcaNum 2 + (ctx.rcAt 0).colMcaNum 20 +
                41 * johnsonListBound (ctx.rcAt 0).cert.n (ctx.rcAt 0).cert.d (ctx.rcAt 0).cert.thrLo := by
            omega
          refine congrArg (· / (Fintype.card Fp5Model : ℝ)) ?_
          rw [← Nat.cast_add, ← Nat.cast_add]
          exact congrArg (Nat.cast : ℕ → ℝ) hNat
        rw [hsum]
        exact (add_le_add ((ctx.rcAt 0).step0Weight_err_le_259 hStep0W) le_rfl).trans
          err_seven_eighths_plus_xof1024_259

private theorem fractionLE_whirR2WeightBadAtGen {ctx : WhirQromGenCtx} {em : ExtraMaskOpening}
    (hctx : ctx.OK) (D : WhirQromX → Option WhirQromY) (stPrev : Digest64) (pend : ByteArray) :
    FractionLE (fun y : WhirQromY => whirR2WeightBadAtGen ctx em D stPrev pend y)
      ((15 / 16 : ℝ) / (2 : ℝ) ^ 259) := by
  have h0lt : 0 < ctx.numRounds := by have := hctx.numRoundsGe2; omega
  have hdom0 : (cosetDom0 ctx.logDom0 ctx.logLeaves0).card = (ctx.rcAt 0).cert.n :=
    hctx.domAt_card h0lt
  by_cases hex : ∃ d0 d1 r1 v0 v1,
      decodeDigest64Pair pend = some (d0, d1) ∧ dbR1WeightOfStGen D stPrev = some r1 ∧
      dbPreimageExt5 D .whirOod d0 = some v0 ∧ dbPreimageExt5 D .whirOod d1 = some v1
  · obtain ⟨d0, d1, r1, v0, v1, hp, hr1, hv0, hv1⟩ := hex
    have hJ0 : (cosetDom0 ctx.logDom0 ctx.logLeaves0).card * ((ctx.rcAt 0).cert.d - 1) <
        (ctx.rcAt 0).cert.thrLo ^ 2 := by rw [hdom0]; exact hctx.step0Ok259.1.2.1
    have hL0 : (singleJohnsonList (cosetDom0 ctx.logDom0 ctx.logLeaves0)
        (ctx.rcAt 0).cert.d (ctx.rcAt 0).cert.thrLo (dbRound0WeightWordGen ctx D r1)).card ≤
        johnsonListBound (ctx.rcAt 0).cert.n (ctx.rcAt 0).cert.d (ctx.rcAt 0).cert.thrLo := by
      rw [← hdom0]; exact singleJohnsonList_card_le hJ0 _
    have hcb := fractionLE_combRandBadWithMask _ hL0 (ctx.evalPtWithMsb em.msbCoord) em.msbWeights
      (GoldilocksExt5.toModel r1.betaMask) (r1.batchedClaimGen ctx em)
      (GoldilocksExt5.toModel r1.ood0Pt0) (GoldilocksExt5.toModel v0)
      (GoldilocksExt5.toModel r1.ood0Pt1) (GoldilocksExt5.toModel v1)
    have hle78 :
        (((2 * johnsonListBound (ctx.rcAt 0).cert.n (ctx.rcAt 0).cert.d (ctx.rcAt 0).cert.thrLo : ℕ) : ℝ) /
          (Fintype.card Fp5Model : ℝ)) ≤ (7 / 8 : ℝ) / (2 : ℝ) ^ 259 := by
      refine le_trans ?_ ((ctx.rcAt 0).step0_err_le_259 hctx.step0Ok259)
      gcongr; omega
    refine ((fractionLE_whirQromY_abs_ext5 (hcb.mono_right hle78)).mono_left fun y hy => ?_).mono_right
      err_seven_eighths_plus_xof5_259
    rcases hy with ⟨d0', d1', r1', v0', v1', hp', hr1', hv0', hv1', hhit⟩
    rcases Prod.mk.inj (Option.some.inj (hp'.symm.trans hp)) with ⟨rfl, rfl⟩
    have h1e : r1' = r1 := Option.some.inj (hr1'.symm.trans hr1); subst h1e
    have hv0e : v0' = v0 := Option.some.inj (hv0'.symm.trans hv0); subst hv0e
    have hv1e : v1' = v1 := Option.some.inj (hv1'.symm.trans hv1); subst hv1e
    exact (xofHit1_iff_match _ _).mp hhit
  · exact fractionLE_false_whir_259.mono_left fun y ⟨d0, d1, r1, v0, v1, hp, hr1, hv0, hv1, _⟩ =>
      hex ⟨d0, d1, r1, v0, v1, hp, hr1, hv0, hv1⟩

private theorem fractionLE_whirR3WeightBadAtGen {ctx : WhirQromGenCtx} {em : ExtraMaskOpening}
    (hctx : ctx.OK) (D : WhirQromX → Option WhirQromY) (stPrev : Digest64) (pend : ByteArray) :
    FractionLE (fun y : WhirQromY => whirR3WeightBadAtGen ctx em D stPrev pend y)
      ((15 / 16 : ℝ) / (2 : ℝ) ^ 259) := by
  have h0lt : 0 < ctx.numRounds := by have := hctx.numRoundsGe2; omega
  have hm1 : 1 ≤ ctx.numRounds := by omega
  have hdom0 : (cosetDom0 ctx.logDom0 ctx.logLeaves0).card = (ctx.rcAt 0).cert.n :=
    hctx.domAt_card h0lt
  by_cases hex : ∃ dSc r2 c0 c2,
      decodeDigest64 pend = some dSc ∧ dbR2WeightOfStGen D stPrev = some r2 ∧
      dbPreimageSc D dSc = some (c0, c2)
  · obtain ⟨dSc, r2, c0, c2, hd0, h2, hs⟩ := hex
    have hJ0 : (cosetDom0 ctx.logDom0 ctx.logLeaves0).card * ((ctx.rcAt 0).cert.d - 1) <
        (ctx.rcAt 0).cert.thrLo ^ 2 := by rw [hdom0]; exact hctx.step0Ok259.1.2.1
    have hL0 : (singleJohnsonList (cosetDom0 ctx.logDom0 ctx.logLeaves0)
        (ctx.rcAt 0).cert.d (ctx.rcAt 0).cert.thrLo (dbRound0WeightWordGen ctx D r2.r1)).card ≤
        johnsonListBound (ctx.rcAt 0).cert.n (ctx.rcAt 0).cert.d (ctx.rcAt 0).cert.thrLo := by
      rw [← hdom0]; exact singleJohnsonList_card_le hJ0 _
    have hD1 : (cosetDom1 ctx.logDom0 ctx.logLeaves0).card = (ctx.rcAt 0).cert.n / 2 ^ 1 := by
      have hdomEq0 : ctx.logDom0 = ctx.logLeaves0 + 3 := hctx.domEq 0 h0lt
      have hle32 : ctx.logDom0 ≤ 32 := hctx.domLe32 0 h0lt
      have hn0 : (ctx.rcAt 0).cert.n = 2 ^ ctx.logDom0 := hctx.nEq 0 h0lt
      rw [cosetDom1_card hdomEq0 hle32, hn0, hdomEq0, pow_one]
    have hf := fractionLE_subFold_and_sc_259 (ctx.rcAt 0) 1 (hctx.sub1Ok259 0 h0lt) _ hD1
      (evenWord (dbRound0WeightWordGen ctx D r2.r1) (cosetRep1 ctx.logDom0 ctx.logLeaves0))
      (oddWord (dbRound0WeightWordGen ctx D r2.r1) (cosetRep1 ctx.logDom0 ctx.logLeaves0))
      _ hL0 (fun P => polyTable (ctx.m1 + 3) P)
      (whirWeight0WithMask (ctx.evalPtWithMsb3 hm1 em.msbCoord) em.msbWeights
        (GoldilocksExt5.toModel r2.r1.betaMask) (GoldilocksExt5.toModel r2.combRand)
        (GoldilocksExt5.toModel r2.r1.ood0Pt0) (GoldilocksExt5.toModel r2.r1.ood0Pt1))
      (r2.claim0Gen ctx em) (GoldilocksExt5.toModel c0) (GoldilocksExt5.toModel c2)
    refine ((fractionLE_whirQromY_abs_ext5 hf).mono_left fun y hy => ?_).mono_right
      err_seven_eighths_plus_xof5_259
    rcases hy with ⟨_, dSc', r2', c0', c2', hd', h2', hs', hhit⟩
    have hde : dSc' = dSc := Option.some.inj (hd'.symm.trans hd0); subst hde
    have hr2e : r2' = r2 := Option.some.inj (h2'.symm.trans h2); subst hr2e
    rcases Prod.mk.inj (Option.some.inj (hs'.symm.trans hs)) with ⟨rfl, rfl⟩
    exact (xofHit1_iff_match _ _).mp hhit
  · exact fractionLE_false_whir_259.mono_left fun y ⟨_, dSc, r2, c0, c2, hd0, h2, hs, _⟩ =>
      hex ⟨dSc, r2, c0, c2, hd0, h2, hs⟩

private theorem fractionLE_whirR4WeightBadAtGen {ctx : WhirQromGenCtx} {em : ExtraMaskOpening}
    (hctx : ctx.OK) (D : WhirQromX → Option WhirQromY) (stPrev : Digest64) (pend : ByteArray) :
    FractionLE (fun y : WhirQromY => whirR4WeightBadAtGen ctx em D stPrev pend y)
      ((15 / 16 : ℝ) / (2 : ℝ) ^ 259) := by
  have h0lt : 0 < ctx.numRounds := by have := hctx.numRoundsGe2; omega
  have hm1 : 1 ≤ ctx.numRounds := by omega
  have hdom0 : (cosetDom0 ctx.logDom0 ctx.logLeaves0).card = (ctx.rcAt 0).cert.n :=
    hctx.domAt_card h0lt
  by_cases hex : ∃ dSc r3 c0 c2,
      decodeDigest64 pend = some dSc ∧ dbR3WeightOfStGen D stPrev = some r3 ∧
      dbPreimageSc D dSc = some (c0, c2)
  · obtain ⟨dSc, r3, c0, c2, hd0, h3, hs⟩ := hex
    have hJ0 : (cosetDom0 ctx.logDom0 ctx.logLeaves0).card * ((ctx.rcAt 0).cert.d - 1) <
        (ctx.rcAt 0).cert.thrLo ^ 2 := by rw [hdom0]; exact hctx.step0Ok259.1.2.1
    have hL0 : (singleJohnsonList (cosetDom0 ctx.logDom0 ctx.logLeaves0)
        (ctx.rcAt 0).cert.d (ctx.rcAt 0).cert.thrLo (dbRound0WeightWordGen ctx D r3.r2.r1)).card ≤
        johnsonListBound (ctx.rcAt 0).cert.n (ctx.rcAt 0).cert.d (ctx.rcAt 0).cert.thrLo := by
      rw [← hdom0]; exact singleJohnsonList_card_le hJ0 _
    have hD2 : (cosetDom2 ctx.logDom0 ctx.logLeaves0).card = (ctx.rcAt 0).cert.n / 2 ^ 2 := by
      have hdomEq0 : ctx.logDom0 = ctx.logLeaves0 + 3 := hctx.domEq 0 h0lt
      have hle32 : ctx.logDom0 ≤ 32 := hctx.domLe32 0 h0lt
      have hn0 : (ctx.rcAt 0).cert.n = 2 ^ ctx.logDom0 := hctx.nEq 0 h0lt
      rw [cosetDom2_card hdomEq0 hle32, hn0, hdomEq0]; rfl
    let w₁ := foldWordStep (GoldilocksExt5.toModel r3.α0) (dbRound0WeightWordGen ctx D r3.r2.r1)
      (cosetRep1 ctx.logDom0 ctx.logLeaves0)
    have hf := fractionLE_subFold_and_sc_259 (ctx.rcAt 0) 2 (hctx.sub2Ok259 0 h0lt) _ hD2
      (evenWord w₁ (cosetRep2 ctx.logDom0 ctx.logLeaves0))
      (oddWord w₁ (cosetRep2 ctx.logDom0 ctx.logLeaves0))
      _ hL0 (fun P => foldFirst (GoldilocksExt5.toModel r3.α0) (polyTable (ctx.m1 + 3) P))
      (foldFirst (GoldilocksExt5.toModel r3.α0)
        (whirWeight0WithMask (ctx.evalPtWithMsb3 hm1 em.msbCoord) em.msbWeights
          (GoldilocksExt5.toModel r3.r2.r1.betaMask) (GoldilocksExt5.toModel r3.r2.combRand)
          (GoldilocksExt5.toModel r3.r2.r1.ood0Pt0) (GoldilocksExt5.toModel r3.r2.r1.ood0Pt1)))
      (r3.claim1Gen ctx em) (GoldilocksExt5.toModel c0) (GoldilocksExt5.toModel c2)
    refine ((fractionLE_whirQromY_abs_ext5 hf).mono_left fun y hy => ?_).mono_right
      err_seven_eighths_plus_xof5_259
    rcases hy with ⟨_, dSc', r3', c0', c2', hd', h3', hs', hhit⟩
    have hde : dSc' = dSc := Option.some.inj (hd'.symm.trans hd0); subst hde
    have hr3e : r3' = r3 := Option.some.inj (h3'.symm.trans h3); subst hr3e
    rcases Prod.mk.inj (Option.some.inj (hs'.symm.trans hs)) with ⟨rfl, rfl⟩
    exact (xofHit1_iff_match _ _).mp hhit
  · exact fractionLE_false_whir_259.mono_left fun y ⟨_, dSc, r3, c0, c2, hd0, h3, hs, _⟩ =>
      hex ⟨dSc, r3, c0, c2, hd0, h3, hs⟩

private theorem fractionLE_whirR5WeightBadAtGen {ctx : WhirQromGenCtx} {em : ExtraMaskOpening}
    (hctx : ctx.OK) (D : WhirQromX → Option WhirQromY) (stPrev : Digest64) (pend : ByteArray) :
    FractionLE (fun y : WhirQromY => whirR5WeightBadAtGen ctx em D stPrev pend y)
      ((15 / 16 : ℝ) / (2 : ℝ) ^ 259) := by
  have h0lt : 0 < ctx.numRounds := by have := hctx.numRoundsGe2; omega
  have hm1 : 1 ≤ ctx.numRounds := by omega
  have hdom0 : (cosetDom0 ctx.logDom0 ctx.logLeaves0).card = (ctx.rcAt 0).cert.n :=
    hctx.domAt_card h0lt
  by_cases hex : ∃ dSc r4 c0 c2,
      decodeDigest64 pend = some dSc ∧ dbR4WeightOfStGen D stPrev = some r4 ∧
      dbPreimageSc D dSc = some (c0, c2)
  · obtain ⟨dSc, r4, c0, c2, hd0, h4, hs⟩ := hex
    have hJ0 : (cosetDom0 ctx.logDom0 ctx.logLeaves0).card * ((ctx.rcAt 0).cert.d - 1) <
        (ctx.rcAt 0).cert.thrLo ^ 2 := by rw [hdom0]; exact hctx.step0Ok259.1.2.1
    have hL0 : (singleJohnsonList (cosetDom0 ctx.logDom0 ctx.logLeaves0)
        (ctx.rcAt 0).cert.d (ctx.rcAt 0).cert.thrLo (dbRound0WeightWordGen ctx D r4.r3.r2.r1)).card ≤
        johnsonListBound (ctx.rcAt 0).cert.n (ctx.rcAt 0).cert.d (ctx.rcAt 0).cert.thrLo := by
      rw [← hdom0]; exact singleJohnsonList_card_le hJ0 _
    have hD3 : (cosetDom3 ctx.logDom0 ctx.logLeaves0).card = (ctx.rcAt 0).cert.n / 2 ^ 3 := by
      have hdomEq0 : ctx.logDom0 = ctx.logLeaves0 + 3 := hctx.domEq 0 h0lt
      have hle32 : ctx.logDom0 ≤ 32 := hctx.domLe32 0 h0lt
      have hn0 : (ctx.rcAt 0).cert.n = 2 ^ ctx.logDom0 := hctx.nEq 0 h0lt
      rw [cosetDom3_card hdomEq0 hle32, hn0, hdomEq0]; rfl
    let w₂ := foldWordStep (GoldilocksExt5.toModel r4.α1)
      (foldWordStep (GoldilocksExt5.toModel r4.r3.α0) (dbRound0WeightWordGen ctx D r4.r3.r2.r1)
        (cosetRep1 ctx.logDom0 ctx.logLeaves0))
      (cosetRep2 ctx.logDom0 ctx.logLeaves0)
    have hf := fractionLE_subFold_and_sc_259 (ctx.rcAt 0) 3 (hctx.sub3Ok259 0 h0lt) _ hD3
      (evenWord w₂ (cosetRep3 ctx.logDom0 ctx.logLeaves0))
      (oddWord w₂ (cosetRep3 ctx.logDom0 ctx.logLeaves0))
      _ hL0
      (fun P => foldFirst (GoldilocksExt5.toModel r4.α1)
        (foldFirst (GoldilocksExt5.toModel r4.r3.α0) (polyTable (ctx.m1 + 3) P)))
      (foldFirst (GoldilocksExt5.toModel r4.α1)
        (foldFirst (GoldilocksExt5.toModel r4.r3.α0)
          (whirWeight0WithMask (ctx.evalPtWithMsb3 hm1 em.msbCoord) em.msbWeights
            (GoldilocksExt5.toModel r4.r3.r2.r1.betaMask) (GoldilocksExt5.toModel r4.r3.r2.combRand)
            (GoldilocksExt5.toModel r4.r3.r2.r1.ood0Pt0)
            (GoldilocksExt5.toModel r4.r3.r2.r1.ood0Pt1))))
      (r4.claim2Gen ctx em) (GoldilocksExt5.toModel c0) (GoldilocksExt5.toModel c2)
    refine ((fractionLE_whirQromY_abs_ext5 hf).mono_left fun y hy => ?_).mono_right
      err_seven_eighths_plus_xof5_259
    rcases hy with ⟨_, dSc', r4', c0', c2', hd', h4', hs', hhit⟩
    have hde : dSc' = dSc := Option.some.inj (hd'.symm.trans hd0); subst hde
    have hr4e : r4' = r4 := Option.some.inj (h4'.symm.trans h4); subst hr4e
    rcases Prod.mk.inj (Option.some.inj (hs'.symm.trans hs)) with ⟨rfl, rfl⟩
    exact (xofHit1_iff_match _ _).mp hhit
  · exact fractionLE_false_whir_259.mono_left fun y ⟨_, dSc, r4, c0, c2, hd0, h4, hs, _⟩ =>
      hex ⟨dSc, r4, c0, c2, hd0, h4, hs⟩

private theorem fractionLE_whirPow0WeightBadAtGen {ctx : WhirQromGenCtx} {em : ExtraMaskOpening}
    (hctx : ctx.OK) (D : WhirQromX → Option WhirQromY) (st7 : Digest64) :
    FractionLE (fun y : WhirQromY => whirPow0WeightBadAtGen ctx em D st7 y)
      ((15 / 16 : ℝ) / (2 : ℝ) ^ 259) := by
  have h0lt : 0 < ctx.numRounds := by have := hctx.numRoundsGe2; omega
  have h1lt : 1 < ctx.numRounds := by have := hctx.numRoundsGe2; omega
  have hm1 : 1 ≤ ctx.numRounds := by omega
  have hlog : ctx.logLeaves0 < 64 := by
    have h1 : ctx.logDom0 = ctx.logLeaves0 + 3 := hctx.domEq 0 h0lt
    have h2 : ctx.logDom0 ≤ 32 := hctx.domLe32 0 h0lt; omega
  have hdom1 : (cosetDom0 (ctx.logDomAt 1) (ctx.logLeavesAt 1)).card = (ctx.rcAt 1).cert.n :=
    hctx.domAt_card h1lt
  rcases Option.eq_none_or_eq_some (dbR7WeightOfStGen D st7) with h7 | ⟨r7, h7⟩
  · exact fractionLE_false_whir_259.mono_left fun y ⟨_, _, _, _, hr7, _⟩ => by rw [h7] at hr7; cases hr7
  · have hJ1 : (cosetDom0 (ctx.logDomAt 1) (ctx.logLeavesAt 1)).card * ((ctx.rcAt 1).cert.d - 1) <
        (ctx.rcAt 1).cert.thrLo ^ 2 := by rw [hdom1]; exact (hctx.rcQromOk 1 h1lt).2.1
    have hL1Card : (dbRound1JohnsonList D ctx.pAct (ctx.rcAt 1) r7.r6.root1).card ≤
        johnsonListBound (ctx.rcAt 1).cert.n (ctx.rcAt 1).cert.d (ctx.rcAt 1).cert.thrLo := by
      unfold dbRound1JohnsonList dbRoundJohnsonList; rw [← hdom1]; exact singleJohnsonList_card_le hJ1 _
    have hq200 : (ctx.rcAt 0).numQueries + 3 ≤ 200 := by
      have : (ctx.rcAt 0).numQueries + 60 ≤ 192 := hctx.qBound 0 h0lt; omega
    have hSh := fun pref : Fin (ctx.rcAt 0).numQueries → UInt64 =>
      fractionLE_shiftBatchBad_259 hq200 (ctx.rcAt 1) (hctx.oodShiftOk259 1 h1lt) _ hL1Card
        (foldFirst (GoldilocksExt5.toModel r7.r6.r5.α2)
          (foldFirst (GoldilocksExt5.toModel r7.r6.r5.r4.α1)
            (foldFirst (GoldilocksExt5.toModel r7.r6.r5.r4.r3.α0)
              (whirWeight0WithMask (ctx.evalPtWithMsb3 hm1 em.msbCoord) em.msbWeights
                (GoldilocksExt5.toModel r7.r6.r5.r4.r3.r2.r1.betaMask)
                (GoldilocksExt5.toModel r7.r6.r5.r4.r3.r2.combRand)
                (GoldilocksExt5.toModel r7.r6.r5.r4.r3.r2.r1.ood0Pt0)
                (GoldilocksExt5.toModel r7.r6.r5.r4.r3.r2.r1.ood0Pt1)))))
        (r7.r6.r5.claim3Gen ctx em)
        (GoldilocksExt5.toModel r7.r6.ood1Pt0) (GoldilocksExt5.toModel r7.ood1Val0)
        (GoldilocksExt5.toModel r7.r6.ood1Pt1) (GoldilocksExt5.toModel r7.ood1Val1)
        (fun j => cosetDom3Pt ctx.logDom0 ctx.logLeaves0
          ⟨maskQueryWord ctx.logLeaves0 (pref j), maskQueryWord_lt hlog _⟩)
        (fun j => foldWordStep (GoldilocksExt5.toModel r7.r6.r5.α2)
          (foldWordStep (GoldilocksExt5.toModel r7.r6.r5.r4.α1)
            (foldWordStep (GoldilocksExt5.toModel r7.r6.r5.r4.r3.α0)
              (dbRound0WeightWordGen ctx D r7.r6.r5.r4.r3.r2.r1)
              (cosetRep1 ctx.logDom0 ctx.logLeaves0))
            (cosetRep2 ctx.logDom0 ctx.logLeaves0))
          (cosetRep3 ctx.logDom0 ctx.logLeaves0)
          (cosetDom3Pt ctx.logDom0 ctx.logLeaves0
            ⟨maskQueryWord ctx.logLeaves0 (pref j), maskQueryWord_lt hlog _⟩))
    have hAll := fractionLE_whirQromY_powQueryAndShift (hctx.qpowPos 0 h0lt) (hctx.qpowLt 0 h0lt) hlog
      (hctx.qBound 0 h0lt) (r8WeightBadQuerySetGen ctx D r7) _ hSh
    refine (hAll.mono_left fun y hy => ?_).mono_right ?_
    · rcases hy with ⟨_, _, _, r7', hr7', hbad⟩
      have heq : r7' = r7 := Option.some.inj (hr7'.symm.trans h7); subst heq
      exact hbad.imp_right fun hh => (xofHitAt_iff_match _ _ _).mp hh
    · have hB8 : 8 * (r8WeightBadQuerySetGen ctx D r7).card ≤ (ctx.rcAt 0).cert.thrHi := by
        have hlt := r8WeightBadQuerySetGen_card_lt ctx D r7 hctx.step0Ok259.1.1.thrLo_pos
        have hle := (WhirCert.thrLo_le hctx.step0Ok259.1.1).trans (WhirCert.thr_le hctx.step0Ok259.1.1)
        omega
      have hratio : ((r8WeightBadQuerySetGen ctx D r7).card : ℝ) / ((2 ^ ctx.logLeaves0 : ℕ) : ℝ) ≤
          ((ctx.rcAt 0).cert.thrHi : ℝ) / ((ctx.rcAt 0).cert.n : ℝ) := by
        have hn0 : ((ctx.rcAt 0).cert.n : ℝ) = 8 * ((2 ^ ctx.logLeaves0 : ℕ) : ℝ) := by
          have h1 : (ctx.rcAt 0).cert.n = 2 ^ ctx.logDom0 := hctx.nEq 0 h0lt
          have h2 : ctx.logDom0 = ctx.logLeaves0 + 3 := hctx.domEq 0 h0lt
          rw [h1, h2, pow_add]; push_cast; ring
        rw [hn0]
        have hpos : (0 : ℝ) < ((2 ^ ctx.logLeaves0 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.two_pow_pos _)
        rw [div_le_div_iff₀ hpos (by positivity)]
        have hB8r : (8 : ℝ) * ((r8WeightBadQuerySetGen ctx D r7).card : ℝ) ≤
            ((ctx.rcAt 0).cert.thrHi : ℝ) := by exact_mod_cast hB8
        nlinarith
      have hqpow : (1 / (2 : ℝ) ^ (ctx.rcAt 0).qpow) *
          (((r8WeightBadQuerySetGen ctx D r7).card : ℝ) / ((2 ^ ctx.logLeaves0 : ℕ) : ℝ)) ^
            (ctx.rcAt 0).numQueries ≤ (7 / 8 : ℝ) / (2 : ℝ) ^ 259 := by
        have hpow := pow_le_pow_left₀ (by positivity) hratio (ctx.rcAt 0).numQueries
        have h1pow : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ (ctx.rcAt 0).qpow :=
          div_nonneg zero_le_one (pow_nonneg (by norm_num) _)
        calc (1 / (2 : ℝ) ^ (ctx.rcAt 0).qpow) *
              (((r8WeightBadQuerySetGen ctx D r7).card : ℝ) / ((2 ^ ctx.logLeaves0 : ℕ) : ℝ)) ^
                (ctx.rcAt 0).numQueries
            ≤ (1 / (2 : ℝ) ^ (ctx.rcAt 0).qpow) *
                (((ctx.rcAt 0).cert.thrHi : ℝ) / ((ctx.rcAt 0).cert.n : ℝ)) ^ (ctx.rcAt 0).numQueries :=
              mul_le_mul_of_nonneg_left hpow h1pow
          _ = (((ctx.rcAt 0).cert.thrHi : ℝ) / ((ctx.rcAt 0).cert.n : ℝ)) ^ (ctx.rcAt 0).numQueries /
                (2 : ℝ) ^ (ctx.rcAt 0).qpow := by rw [one_div, inv_mul_eq_div]
          _ ≤ (7 / 8 : ℝ) / (2 : ℝ) ^ 259 := (ctx.rcAt 0).query_err_le_259 hctx.step0Ok259.1
      have h2pow : ((2 ^ ctx.logLeaves0 : ℕ) : ℝ) = (2 : ℝ) ^ ctx.logLeaves0 := by push_cast; rfl
      rw [h2pow] at hqpow
      have h12 :
          (1 / (2 : ℝ) ^ (ctx.rcAt 0).qpow) *
            (((r8WeightBadQuerySetGen ctx D r7).card : ℝ) / (2 : ℝ) ^ ctx.logLeaves0) ^
              (ctx.rcAt 0).numQueries +
            ((1 / 32 : ℝ) / (2 : ℝ) ^ 259 + 5 / (2 : ℝ) ^ 384) ≤
          (7 / 8 : ℝ) / (2 : ℝ) ^ 259 + ((1 / 32 : ℝ) / (2 : ℝ) ^ 259 + 5 / (2 : ℝ) ^ 384) := by
        generalize (2 : ℝ) ^ 259 = A at hqpow ⊢; generalize (2 : ℝ) ^ 384 = B; linarith
      exact h12.trans err_seven_eighths_plus_shift_xof5_259

private theorem fractionLE_whirFinalPowBadAtGenWithWeight {ctx : WhirQromGenCtx}
    {em : ExtraMaskOpening} (hctx : ctx.OK) (D : WhirQromX → Option WhirQromY) (stFin : Digest64) :
    FractionLE (fun y : WhirQromY => whirFinalPowBadAtGenWithWeight ctx em D stFin y)
      ((15 / 16 : ℝ) / (2 : ℝ) ^ 259) := by
  set k := ctx.numRounds - 1
  have hk : k < ctx.numRounds := by have := hctx.numRoundsGe2; omega
  have hlog : ctx.logLeavesAt k < 64 := by
    have := hctx.domEq k hk; have := hctx.domLe32 k hk; omega
  rcases Option.eq_none_or_eq_some (dbFinalResGenWithWeight ctx em D stFin) with hFin | ⟨rFin, hFin⟩
  · exact fractionLE_false_whir_259.mono_left fun y ⟨_, _, _, hrF, _⟩ => by rw [hFin] at hrF; cases hrF
  · have hShZero : ∀ _ : Fin (ctx.rcAt k).numQueries → UInt64,
        FractionLE (fun _ : Fp5Model => False) 0 :=
      fun _ => ⟨∅, by rw [Finset.card_empty, Nat.cast_zero, zero_mul], fun _ h => h.elim⟩
    have hAll := fractionLE_whirQromY_powQueryAndShift (hctx.qpowPos k hk) (hctx.qpowLt k hk) hlog
      (hctx.qBound k hk) (finalPowBadQuerySetGen ctx D rFin) (fun _ _ => False) hShZero
    refine (hAll.mono_left fun y hy => ?_).mono_right ?_
    · rcases hy with ⟨_, _, rFin', hrF', hbad⟩
      have heq : rFin' = rFin := Option.some.inj (hrF'.symm.trans hFin); subst heq
      exact Or.inl hbad
    · have hB8 : 8 * (finalPowBadQuerySetGen ctx D rFin).card ≤ (ctx.rcAt k).cert.thrHi := by
        have hlt := finalPowBadQuerySetGen_card_lt ctx D rFin (hctx.rcQromOk k hk).1.thrLo_pos
        change 8 * (finalPowBadQuerySetGen ctx D rFin).card < (ctx.rcAt k).cert.thrLo at hlt
        have hle := (WhirCert.thrLo_le (hctx.rcQromOk k hk).1).trans (WhirCert.thr_le (hctx.rcQromOk k hk).1)
        omega
      have hratio : ((finalPowBadQuerySetGen ctx D rFin).card : ℝ) / ((2 ^ ctx.logLeavesAt k : ℕ) : ℝ) ≤
          ((ctx.rcAt k).cert.thrHi : ℝ) / ((ctx.rcAt k).cert.n : ℝ) := by
        have hnk : ((ctx.rcAt k).cert.n : ℝ) = 8 * ((2 ^ ctx.logLeavesAt k : ℕ) : ℝ) := by
          rw [hctx.nEq k hk, hctx.domEq k hk, pow_add]; push_cast; ring
        rw [hnk]
        have hpos : (0 : ℝ) < ((2 ^ ctx.logLeavesAt k : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.two_pow_pos _)
        rw [div_le_div_iff₀ hpos (by positivity)]
        have hB8r : (8 : ℝ) * ((finalPowBadQuerySetGen ctx D rFin).card : ℝ) ≤
            ((ctx.rcAt k).cert.thrHi : ℝ) := by exact_mod_cast hB8
        nlinarith
      have hqpow : (1 / (2 : ℝ) ^ (ctx.rcAt k).qpow) *
          (((finalPowBadQuerySetGen ctx D rFin).card : ℝ) / ((2 ^ ctx.logLeavesAt k : ℕ) : ℝ)) ^
            (ctx.rcAt k).numQueries ≤ (7 / 8 : ℝ) / (2 : ℝ) ^ 259 := by
        have hpow := pow_le_pow_left₀ (by positivity) hratio (ctx.rcAt k).numQueries
        have h1pow : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ (ctx.rcAt k).qpow :=
          div_nonneg zero_le_one (pow_nonneg (by norm_num) _)
        calc (1 / (2 : ℝ) ^ (ctx.rcAt k).qpow) *
              (((finalPowBadQuerySetGen ctx D rFin).card : ℝ) / ((2 ^ ctx.logLeavesAt k : ℕ) : ℝ)) ^
                (ctx.rcAt k).numQueries
            ≤ (1 / (2 : ℝ) ^ (ctx.rcAt k).qpow) *
                (((ctx.rcAt k).cert.thrHi : ℝ) / ((ctx.rcAt k).cert.n : ℝ)) ^ (ctx.rcAt k).numQueries :=
              mul_le_mul_of_nonneg_left hpow h1pow
          _ = (((ctx.rcAt k).cert.thrHi : ℝ) / ((ctx.rcAt k).cert.n : ℝ)) ^ (ctx.rcAt k).numQueries /
                (2 : ℝ) ^ (ctx.rcAt k).qpow := by rw [one_div, inv_mul_eq_div]
          _ ≤ (7 / 8 : ℝ) / (2 : ℝ) ^ 259 := (ctx.rcAt k).query_err_le_259 (hctx.rcQromOk k hk)
      have h2pow : ((2 ^ ctx.logLeavesAt k : ℕ) : ℝ) = (2 : ℝ) ^ ctx.logLeavesAt k := by push_cast; rfl
      rw [h2pow] at hqpow
      rw [zero_add]
      have h12 :
          (1 / (2 : ℝ) ^ (ctx.rcAt k).qpow) *
            (((finalPowBadQuerySetGen ctx D rFin).card : ℝ) / (2 : ℝ) ^ ctx.logLeavesAt k) ^
              (ctx.rcAt k).numQueries + 5 / (2 : ℝ) ^ 384 ≤
          (7 / 8 : ℝ) / (2 : ℝ) ^ 259 + 5 / (2 : ℝ) ^ 384 := by
        generalize (2 : ℝ) ^ 259 = A at hqpow ⊢; generalize (2 : ℝ) ^ 384 = B; linarith
      exact h12.trans err_seven_eighths_plus_xof5_259

private theorem fractionLE_whirTermBadAtGenWithWeight {ctx : WhirQromGenCtx} {em : ExtraMaskOpening}
    (D : WhirQromX → Option WhirQromY) (j : ℕ) (stPrev : Digest64) (pend : ByteArray) :
    FractionLE (fun y : WhirQromY => whirTermBadAtGenWithWeight ctx em D j stPrev pend y)
      ((15 / 16 : ℝ) / (2 : ℝ) ^ 259) := by
  by_cases hj : j < ctx.fln
  · by_cases hex : ∃ dSc tsPrev c0 c2,
        decodeDigest64 pend = some dSc ∧ dbTermStateGenWithWeight ctx em D j stPrev = some tsPrev ∧
        dbPreimageSc D dSc = some (c0, c2)
    · obtain ⟨dSc, tsPrev, c0, c2, hd0, hts, hs⟩ := hex
      let ts := castTermScState (by omega : ctx.fln - j = (ctx.fln - (j + 1)) + 1) tsPrev
      have hsc := fractionLE_termScStepBad_259 (0 : Fp5Model[X]) (fun _ => ts.poly) ts.wt
        ts.claim (GoldilocksExt5.toModel c0) (GoldilocksExt5.toModel c2)
      refine ((fractionLE_whirQromY_abs_ext5 hsc).mono_left fun y hy => ?_).mono_right
        err_seven_eighths_plus_xof5_259
      rcases hy with ⟨_, dSc', ts', c0', c2', hd', hts', hs', hhit⟩
      have hde : dSc' = dSc := Option.some.inj (hd'.symm.trans hd0); subst hde
      have htse : ts' = tsPrev := Option.some.inj (hts'.symm.trans hts); subst htse
      rcases Prod.mk.inj (Option.some.inj (hs'.symm.trans hs)) with ⟨rfl, rfl⟩
      exact (xofHit1_iff_match _ _).mp hhit
    · exact fractionLE_false_whir_259.mono_left fun y ⟨_, dSc, tsPrev, c0, c2, hd0, hts, hs, _⟩ =>
        hex ⟨dSc, tsPrev, c0, c2, hd0, hts, hs⟩
  · exact fractionLE_false_whir_259.mono_left fun y ⟨hj', _⟩ => hj hj'

theorem fractionLE_whirKeyBadAtGenWithWeight {ctx : WhirQromGenCtx} {em : ExtraMaskOpening}
    (hctx : ctx.OK) (hStep0W : (ctx.rcAt 0).step0WeightOK259)
    (D : WhirQromX → Option WhirQromY) (x : WhirQromX) :
    FractionLE (fun y : WhirQromY => whirKeyBadAtGenWithWeight ctx em D x y)
      ((15 / 16 : ℝ) / (2 : ℝ) ^ 259) := by
  cases x with
  | compress _ _ _ =>
    exact fractionLE_false_whir_259.mono_left fun y h => by
      rcases h with ⟨_, _, _, _, hx, _⟩ | ⟨_, _, _, hx, _⟩ <;> cases hx
  | hash dom bb =>
    by_cases hAbs : dom = .whirAbsorb
    · subst hAbs
      rcases Option.eq_none_or_eq_some (decodeAbsorbMsg bb.toByteArray) with hd | ⟨⟨r, stPrev, pend⟩, hd⟩
      · exact fractionLE_false_whir_259.mono_left fun y h => by
          rcases h with ⟨bb', r', st', p', hx, hd', _⟩ | ⟨_, _, _, hx, _⟩
          · injection hx with _ hbb; subst hbb; rw [hd] at hd'; cases hd'
          · injection hx with hdom; cases hdom
      · have hDisp : FractionLE (fun y => whirAbsorbBadAtGenWithWeight ctx em D r stPrev pend y)
            ((15 / 16 : ℝ) / (2 : ℝ) ^ 259) := by
          have hRge2 : 2 ≤ ctx.numRounds := hctx.numRoundsGe2
          set rn := r.toNat
          set R := ctx.numRounds
          set k := (rn - 3) / 6
          by_cases h1 : rn = 1
          · exact (fractionLE_whirR1WeightBadGen hctx hStep0W D pend).mono_left fun y h => by
              rcases h with ⟨_, hb⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ |
                ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩
              · exact hb
              all_goals omega
          · by_cases h2 : rn = 2
            · exact (fractionLE_whirR2WeightBadAtGen hctx D stPrev pend).mono_left fun y h => by
                rcases h with ⟨h', _⟩ | ⟨_, hb⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ |
                  ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩
                · omega
                · exact hb
                all_goals omega
            · by_cases h3 : rn = 3
              · exact (fractionLE_whirR3WeightBadAtGen hctx D stPrev pend).mono_left fun y h => by
                  rcases h with ⟨h', _⟩ | ⟨h', _⟩ | ⟨_, hb⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ |
                    ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩
                  · omega
                  · omega
                  · exact hb
                  all_goals omega
              · by_cases h4 : rn = 4
                · exact (fractionLE_whirR4WeightBadAtGen hctx D stPrev pend).mono_left fun y h => by
                    rcases h with ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨_, hb⟩ | ⟨h', _⟩ | ⟨h', _⟩ |
                      ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩
                    · omega
                    · omega
                    · omega
                    · exact hb
                    all_goals omega
                · by_cases h5 : rn = 5
                  · exact (fractionLE_whirR5WeightBadAtGen hctx D stPrev pend).mono_left fun y h => by
                      rcases h with ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨_, hb⟩ | ⟨h', _⟩ |
                        ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩
                      · omega
                      · omega
                      · omega
                      · omega
                      · exact hb
                      all_goals omega
                  · by_cases h6 : rn = 6
                    · exact (fractionLE_whirR6BadAtGen hctx D pend).mono_left fun y h => by
                        rcases h with ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨_, hb⟩ |
                          ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩
                        · omega
                        · omega
                        · omega
                        · omega
                        · omega
                        · exact hb
                        all_goals omega
                    · by_cases h7 : 9 ≤ rn ∧ rn < 6 * R ∧ rn % 6 = 3
                      · have hk : k < ctx.numRounds := by omega
                        exact (fractionLE_whirInterSc1BadAtGen hctx hk
                          (dbEntryAtGenWithWeight ctx em k) D stPrev pend).mono_left fun y h => by
                          rcases h with ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ |
                            ⟨_, _, _, hb⟩ | ⟨_, _, h', _⟩ | ⟨_, _, h', _⟩ | ⟨_, _, h', _⟩ | ⟨h', _⟩
                          · omega
                          · omega
                          · omega
                          · omega
                          · omega
                          · omega
                          · exact hb
                          all_goals omega
                      · by_cases h8 : 9 ≤ rn ∧ rn < 6 * R ∧ rn % 6 = 4
                        · have hk : k < ctx.numRounds := by omega
                          exact (fractionLE_whirInterSc2BadAtGen hctx hk
                            (dbEntryAtGenWithWeight ctx em k) (6 * k + 2).toUInt64 D stPrev pend).mono_left
                            fun y h => by
                            rcases h with ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ |
                              ⟨_, _, h', _⟩ | ⟨_, _, _, hb⟩ | ⟨_, _, h', _⟩ | ⟨_, _, h', _⟩ | ⟨h', _⟩
                            · omega
                            · omega
                            · omega
                            · omega
                            · omega
                            · omega
                            · omega
                            · exact hb
                            all_goals omega
                        · by_cases h9 : 9 ≤ rn ∧ rn < 6 * R ∧ rn % 6 = 5
                          · have hk : k < ctx.numRounds := by omega
                            exact (fractionLE_whirInterSc3BadAtGen hctx hk
                              (dbEntryAtGenWithWeight ctx em k) (6 * k + 2).toUInt64 D stPrev pend).mono_left
                              fun y h => by
                              rcases h with ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ |
                                ⟨_, _, h', _⟩ | ⟨_, _, h', _⟩ | ⟨_, _, _, hb⟩ | ⟨_, _, h', _⟩ | ⟨h', _⟩
                              · omega
                              · omega
                              · omega
                              · omega
                              · omega
                              · omega
                              · omega
                              · omega
                              · exact hb
                              all_goals omega
                          · by_cases h10 : 9 ≤ rn ∧ rn ≤ 6 * (R - 1) ∧ rn % 6 = 0
                            · have hkN : k + 1 < ctx.numRounds := by
                                have := hctx.numRoundsGe2; omega
                              exact (fractionLE_whirInterOodBadAtGen hctx hkN D pend).mono_left
                                fun y h => by
                                rcases h with ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ |
                                  ⟨_, _, h', _⟩ | ⟨_, _, h', _⟩ | ⟨_, _, h', _⟩ | ⟨_, _, _, hb⟩ | ⟨h', _⟩
                                · omega
                                · omega
                                · omega
                                · omega
                                · omega
                                · omega
                                · omega
                                · omega
                                · omega
                                · exact hb
                                · have := hctx.numRoundsGe2; omega
                            · by_cases h11 : 6 * R + 2 ≤ rn ∧ rn < 6 * R + 2 + ctx.fln
                              · exact (fractionLE_whirTermBadAtGenWithWeight D (rn - (6 * R + 2))
                                  stPrev pend).mono_left fun y h => by
                                  rcases h with ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ |
                                    ⟨_, h', _⟩ | ⟨_, h', _⟩ | ⟨_, h', _⟩ | ⟨_, h', _⟩ | ⟨_, _, hb⟩
                                  · omega
                                  · omega
                                  · omega
                                  · omega
                                  · omega
                                  · omega
                                  · omega
                                  · omega
                                  · omega
                                  · have := hctx.numRoundsGe2; omega
                                  · exact hb
                              · exact fractionLE_false_whir_259.mono_left fun y h => by
                                  rcases h with ⟨ha, _⟩ | ⟨ha, _⟩ | ⟨ha, _⟩ | ⟨ha, _⟩ | ⟨ha, _⟩ | ⟨ha, _⟩ |
                                    ⟨ha, hb, hc, _⟩ | ⟨ha, hb, hc, _⟩ | ⟨ha, hb, hc, _⟩ |
                                    ⟨ha, hb, hc, _⟩ | ⟨ha, hb, _⟩
                                  · exact h1 ha
                                  · exact h2 ha
                                  · exact h3 ha
                                  · exact h4 ha
                                  · exact h5 ha
                                  · exact h6 ha
                                  · exact h7 ⟨ha, hb, hc⟩
                                  · exact h8 ⟨ha, hb, hc⟩
                                  · exact h9 ⟨ha, hb, hc⟩
                                  · exact h10 ⟨ha, hb, hc⟩
                                  · exact h11 ⟨ha, hb⟩
        exact hDisp.mono_left fun y h => by
          rcases h with ⟨bb', r', st', p', hx, hd', hbad⟩ | ⟨_, _, _, hx, _⟩
          · injection hx with _ hbb; subst hbb
            rcases Prod.mk.inj (Option.some.inj (hd'.symm.trans hd)) with ⟨rfl, hrest⟩
            rcases Prod.mk.inj hrest with ⟨rfl, rfl⟩
            exact hbad
          · injection hx with hdom; cases hdom
    · by_cases hPow : dom = .whirPow
      · subst hPow
        rcases Option.eq_none_or_eq_some (decodePowMsg bb.toByteArray) with hd | ⟨⟨nonce, stPrev⟩, hd⟩
        · exact fractionLE_false_whir_259.mono_left fun y h => by
            rcases h with ⟨_, _, _, _, hx, _⟩ | ⟨bb', n', st', hx, hd', _⟩
            · injection hx with hdom; cases hdom
            · injection hx with _ hbb; subst hbb; rw [hd] at hd'; cases hd'
        · have hDisp : FractionLE (fun y => whirPowBadAtGenWithWeight ctx em D stPrev y)
              ((15 / 16 : ℝ) / (2 : ℝ) ^ 259) := by
            rcases Option.eq_none_or_eq_some (dbAbsorbInfo D stPrev) with hinf | ⟨info, hinf⟩
            · exact fractionLE_false_whir_259.mono_left fun y ⟨_, h1, _⟩ => by rw [hinf] at h1; cases h1
            · set rn := info.1.toNat
              set R := ctx.numRounds
              by_cases h7 : rn = 7
              · exact (fractionLE_whirPow0WeightBadAtGen hctx D stPrev).mono_left fun y ⟨i', hi', hb⟩ => by
                  have hie : i' = info := Option.some.inj (hi'.symm.trans hinf); subst hie
                  rcases hb with ⟨_, h0⟩ | ⟨h', _⟩ | ⟨h', _⟩
                  · exact h0
                  · omega
                  · have := hctx.numRoundsGe2; omega
              · by_cases hI : 13 ≤ rn ∧ rn < 6 * R ∧ rn % 6 = 1
                · set k := (rn - 7) / 6
                  have hk : k < ctx.numRounds := by omega
                  have hkN : k + 1 < ctx.numRounds := by omega
                  exact (fractionLE_whirInterPowBadAtGen hctx hk hkN
                    (dbEntryAtGenWithWeight ctx em k) (6 * k + 2).toUInt64 D stPrev).mono_left
                    fun y ⟨i', hi', hb⟩ => by
                    have hie : i' = info := Option.some.inj (hi'.symm.trans hinf); subst hie
                    rcases hb with ⟨h', _⟩ | ⟨_, _, _, h1⟩ | ⟨h', _⟩
                    · omega
                    · exact h1
                    · omega
                · by_cases hF : rn = 6 * R
                  · exact (fractionLE_whirFinalPowBadAtGenWithWeight hctx D stPrev).mono_left
                      fun y ⟨i', hi', hb⟩ => by
                      have hie : i' = info := Option.some.inj (hi'.symm.trans hinf); subst hie
                      rcases hb with ⟨h', _⟩ | ⟨_, h', _⟩ | ⟨_, h2⟩
                      · have := hctx.numRoundsGe2; omega
                      · omega
                      · exact h2
                  · exact fractionLE_false_whir_259.mono_left fun y ⟨i', hi', hb⟩ => by
                      have hie : i' = info := Option.some.inj (hi'.symm.trans hinf); subst hie
                      rcases hb with ⟨h', _⟩ | ⟨ha, hb', hc, _⟩ | ⟨h', _⟩
                      · exact h7 h'
                      · exact hI ⟨ha, hb', hc⟩
                      · exact hF h'
          exact hDisp.mono_left fun y h => by
            rcases h with ⟨_, _, _, _, hx, _⟩ | ⟨bb', n', st', hx, hd', hbad⟩
            · injection hx with hdom; cases hdom
            · injection hx with _ hbb; subst hbb
              rcases Prod.mk.inj (Option.some.inj (hd'.symm.trans hd)) with ⟨rfl, rfl⟩
              exact hbad
      · exact fractionLE_false_whir_259.mono_left fun y h => by
          rcases h with ⟨_, _, _, _, hx, _⟩ | ⟨_, _, _, hx, _⟩
          · injection hx with hdom; exact hAbs hdom
          · injection hx with hdom; exact hPow hdom

/-- **Generalized Unconditional 128-bit PQ QROM Soundness Bound on `WhirDbBadGenWithWeight ctx em`:**
achieves `measProb (WhirDbBadGenWithWeight ctx em) ≤ (61 / 64) * (N / 2 ^ 128) ^ 2` for ALL `N ≤ 2 ^ 128`! -/
theorem whir_qrom_gen_weight_db_bound_128_arith {W : Type*} [Fintype W]
    {ctx : WhirQromGenCtx} {em : ExtraMaskOpening} (hctx : ctx.OK)
    (hStep0W : (ctx.rcAt 0).step0WeightOK259)
    {V : WhirQromX → WhirQromY → QState W → QState W} (hV : ∀ x u, IsUnitary (V x u))
    (alg : QQueryAlgorithm (WhirQromX × W) WhirQromX WhirQromY)
    (hO : ∀ k, alg.oracleU k = compressedOracle V)
    {N : ℕ} (hN : N ≤ 2 ^ 128)
    [DecidablePred (WhirDbBadGenWithWeight ctx em)] :
    measProb (fun s => WhirDbBadGenWithWeight ctx em s.2) (runAlg alg N) ≤
      (61 / 64 : ℝ) * ((N : ℝ) / (2 : ℝ) ^ 128) ^ 2 := by
  have hEmpty : ¬ WhirDbBadGenWithWeight ctx em emptyDB := by
    rintro (⟨_, _, _, _, _, _, h1, _⟩ | ⟨_, _, h1, _⟩) <;> cases h1
  let ε_enter : ℕ → ℝ := fun k =>
    (15 / 16 : ℝ) / (2 : ℝ) ^ 259 +
      ((7 * (k + 1) : ℕ) : ℝ) / (Fintype.card Digest64 : ℝ)
  let ε_leave : ℕ → ℝ := fun k =>
    ((7 * (k + 1) : ℕ) : ℝ) / (Fintype.card Digest64 : ℝ)
  have hLeave : ∀ k D x, dbSize D ≤ k → D x = none → WhirDbBadGenWithWeight ctx em D →
      FractionLE (fun u : WhirQromY =>
        ¬ WhirDbBadGenWithWeight ctx em (Function.update D x (some u))) (ε_leave k) := by
    intro k D x hsz hxNone hBad
    have hELnonneg : 0 ≤ ε_leave k :=
      div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    rcases hBad with hCol | ⟨x0, y0, hx0, hk0⟩
    · refine ⟨∅, by rw [Finset.card_empty, Nat.cast_zero]; exact mul_nonneg hELnonneg (Nat.cast_nonneg _),
        fun u hNot => False.elim (hNot (Or.inl ?_))⟩
      rcases hCol with ⟨a, b, hne, ya, yb, z, ha, hb, hoa, hob⟩
      have haNe : a ≠ x := fun h => by rw [h, hxNone] at ha; cases ha
      have hbNe : b ≠ x := fun h => by rw [h, hxNone] at hb; cases hb
      exact ⟨a, b, hne, ya, yb, z, by rwa [Function.update_of_ne haNe],
        by rwa [Function.update_of_ne hbNe], hoa, hob⟩
    · by_cases hCol : DbHasCollision whirObs D
      · refine ⟨∅, by rw [Finset.card_empty, Nat.cast_zero]; exact mul_nonneg hELnonneg (Nat.cast_nonneg _),
          fun u hNot => False.elim (hNot (Or.inl ?_))⟩
        rcases hCol with ⟨a, b, hne, ya, yb, z, ha, hb, hoa, hob⟩
        have haNe : a ≠ x := fun h => by rw [h, hxNone] at ha; cases ha
        have hbNe : b ≠ x := fun h => by rw [h, hxNone] at hb; cases hb
        exact ⟨a, b, hne, ya, yb, z, by rwa [Function.update_of_ne haNe],
          by rwa [Function.update_of_ne hbNe], hoa, hob⟩
      · have hx0Ne : x0 ≠ x := fun h => by rw [h, hxNone] at hx0; cases hx0
        have hT := whirObs_mem_finset_fractionLE (dbTouchedDigests D)
        refine (hT.mono_left fun u hNot => ?_).mono_right ?_
        · by_contra huNotT
          have huNotX0 : u 0 ∉ keyRefDigests x0 := fun hmem =>
            huNotT (mem_dbTouched_of_mentioned (mem_dbMentionedDigests (by rw [hx0]; rfl) hmem))
          have hStill :=
            (whirKeyBadAtGenWithWeight_update_of_not_touched hCol hxNone huNotT huNotX0).mpr hk0
          exact hNot (Or.inr ⟨x0, y0, by rwa [Function.update_of_ne hx0Ne], hStill⟩)
        · dsimp only [ε_leave]; gcongr
          exact (dbTouchedDigests_card_le D).trans (by omega)
  have hEnter : ∀ k D x, dbSize D ≤ k → D x = none → ¬ WhirDbBadGenWithWeight ctx em D →
      FractionLE (fun u : WhirQromY =>
        WhirDbBadGenWithWeight ctx em (Function.update D x (some u))) (ε_enter k) := by
    intro k D x hsz hxNone hNotBad
    have hNoCol : ¬ DbHasCollision whirObs D := fun hc => hNotBad (Or.inl hc)
    have hNoKey : ∀ x0 y0, D x0 = some y0 → ¬ whirKeyBadAtGenWithWeight ctx em D x0 y0 :=
      fun x0 y0 hx0 hk0 => hNotBad (Or.inr ⟨x0, y0, hx0, hk0⟩)
    let excl : Finset Digest64 := dbTouchedDigests D ∪ keyRefDigests x
    have hexcl_card : excl.card ≤ 7 * (k + 1) := by
      have h1 : excl.card ≤ (dbTouchedDigests D).card + (keyRefDigests x).card :=
        Finset.card_union_le (dbTouchedDigests D) (keyRefDigests x)
      have h2 := dbTouchedDigests_card_le D
      have h3 := keyRefDigests_card_le x
      omega
    have hA := fractionLE_whirKeyBadAtGenWithWeight (em := em) hctx hStep0W D x
    have hB : FractionLE (fun u : WhirQromY => u 0 ∈ excl)
        (((7 * (k + 1) : ℕ) : ℝ) / (Fintype.card Digest64 : ℝ)) :=
      (whirObs_mem_finset_fractionLE excl).mono_right (by gcongr)
    refine (hA.or hB).mono_left fun u hBad => ?_
    by_cases huE : u 0 ∈ excl
    · exact Or.inr huE
    · left
      have huT : u 0 ∉ dbTouchedDigests D := fun h => huE (Finset.mem_union_left _ h)
      have huX : u 0 ∉ keyRefDigests x := fun h => huE (Finset.mem_union_right _ h)
      have huOut : u 0 ∉ dbOutputDigests D := fun h => huT (mem_dbTouched_of_output h)
      rcases hBad with hCol' | ⟨x0, y0, hx0', hk0'⟩
      · exact absurd hCol' (noCol_update_of_not_output hNoCol hxNone huOut)
      · by_cases hx0 : x0 = x
        · subst hx0; rw [Function.update_self] at hx0'
          injection hx0' with hyu; subst hyu
          exact (whirKeyBadAtGenWithWeight_update_of_not_touched hNoCol hxNone huT huX).mp hk0'
        · rw [Function.update_of_ne hx0] at hx0'
          have huX0 : u 0 ∉ keyRefDigests x0 := fun hmem =>
            huT (mem_dbTouched_of_mentioned (mem_dbMentionedDigests (by rw [hx0']; rfl) hmem))
          exact absurd
            ((whirKeyBadAtGenWithWeight_update_of_not_touched hNoCol hxNone huT huX0).mp hk0')
            (hNoKey x0 y0 hx0')
  have hEpsNonneg : (0 : ℝ) ≤ (15 / 16 : ℝ) / (2 : ℝ) ^ 259 :=
    div_nonneg (by norm_num) (pow_nonneg (by norm_num) _)
  have hBound := compressed_oracle_combined_bound_young (D_dig := Digest64) hV alg hO
    (WhirDbBadGenWithWeight ctx em) hEmpty (C1h := 8) (C2h := 200)
    (ε_rbr := (15 / 16 : ℝ) / (2 : ℝ) ^ 259)
    (by norm_num) (by norm_num) hEpsNonneg ε_enter ε_leave
    (fun k => add_nonneg hEpsNonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
    (fun k => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    hEnter hLeave
    (fun k => by
      dsimp only [ε_enter]
      have hkpos : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / (Fintype.card Digest64 : ℝ) :=
        div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      have hcast : ((7 * (k + 1) : ℕ) : ℝ) = 7 * ((k + 1 : ℕ) : ℝ) := by push_cast; rfl
      rw [hcast]
      have hrew : 8 * (7 * ((k + 1 : ℕ) : ℝ) / (Fintype.card Digest64 : ℝ)) =
          56 * (((k + 1 : ℕ) : ℝ) / (Fintype.card Digest64 : ℝ)) := by ring
      have hrew2 : (200 : ℝ) * ((k + 1 : ℕ) : ℝ) / (Fintype.card Digest64 : ℝ) =
          200 * (((k + 1 : ℕ) : ℝ) / (Fintype.card Digest64 : ℝ)) := by ring
      rw [mul_add, hrew, hrew2]
      generalize (2 : ℝ) ^ 259 = A
      linarith)
    (fun k => by
      dsimp only [ε_leave]
      have hcast : ((7 * (k + 1) : ℕ) : ℝ) = 7 * ((k + 1 : ℕ) : ℝ) := by push_cast; rfl
      have h1 : (0 : ℝ) ≤ 8 * ((15 / 16 : ℝ) / (2 : ℝ) ^ 259) := mul_nonneg (by norm_num) hEpsNonneg
      have hkpos : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / (Fintype.card Digest64 : ℝ) :=
        div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      rw [hcast]
      have hrew : 20 * (7 * ((k + 1 : ℕ) : ℝ) / (Fintype.card Digest64 : ℝ)) =
          140 * (((k + 1 : ℕ) : ℝ) / (Fintype.card Digest64 : ℝ)) := by ring
      have hrew2 : (200 : ℝ) * ((k + 1 : ℕ) : ℝ) / (Fintype.card Digest64 : ℝ) =
          200 * (((k + 1 : ℕ) : ℝ) / (Fintype.card Digest64 : ℝ)) := by ring
      rw [hrew, hrew2]
      generalize (2 : ℝ) ^ 259 = A at h1 ⊢
      linarith)
    N
  exact hBound.trans (whir_qrom_128_arith_259 hN)

/-! ### Causal DB Lookup Constructors (`WithWeight`) -/

theorem dbR1WeightOfStGen_eq {D : WhirQromX → Option WhirQromY}
    {st0 root0 dM dMsb dRD dME st1 : Digest64} {y1 : WhirQromY} {p5 : ℕ}
    {mt ρ γ β z0 z1 : GoldilocksExt5}
    (hA : dbAbsorbInfo D st1 = some (1, st0, digest64FiveBytes root0 dM dMsb dRD dME, y1))
    (hmt : dbPreimageExt5 D .whirSumcheck dM = some mt)
    (hsc : xofScanFiveExt5 (xofWords fun i : Fin 24 => y1 i.succ) 0 = some (p5, ρ, γ, β, z0, z1)) :
    dbR1WeightOfStGen D st1 = some ⟨root0, mt, ρ, γ, β, z0, z1⟩ := by
  unfold dbR1WeightOfStGen; rw [hA, Option.bind_some]; dsimp only
  rw [ite_eq_left (beq_self_eq_true (1 : UInt64)), decodeDigest64Five_eq, Option.bind_some,
    hmt, Option.bind_some, hsc]; rfl

theorem dbR2WeightOfStGen_eq {D : WhirQromX → Option WhirQromY}
    {st1 d0 d1 st2 : Digest64} {r1 : R1WeightState} {v0 v1 comb : GoldilocksExt5}
    {y2 : WhirQromY} {p2 : ℕ}
    (hA : dbAbsorbInfo D st2 = some (2, st1, digest64PairBytes d0 d1, y2))
    (hr1 : dbR1WeightOfStGen D st1 = some r1)
    (hv0 : dbPreimageExt5 D .whirOod d0 = some v0)
    (hv1 : dbPreimageExt5 D .whirOod d1 = some v1)
    (hsc : xofScanExt5 (xofWords fun i : Fin 24 => y2 i.succ) 0 = some (p2, comb)) :
    dbR2WeightOfStGen D st2 = some ⟨r1, v0, v1, comb⟩ := by
  unfold dbR2WeightOfStGen; rw [hA, Option.bind_some]; dsimp only
  rw [ite_eq_left (beq_self_eq_true (2 : UInt64)), decodeDigest64Pair_eq, Option.bind_some,
    hr1, Option.bind_some, hv0, Option.bind_some, hv1, Option.bind_some, hsc]; rfl

theorem dbR3WeightOfStGen_eq {D : WhirQromX → Option WhirQromY}
    {st2 dSc st3 : Digest64} {r2 : R2WeightState} {c0 c2 α0 : GoldilocksExt5}
    {y3 : WhirQromY} {p3 : ℕ}
    (hA : dbAbsorbInfo D st3 = some (3, st2, digest64Bytes dSc, y3))
    (hr2 : dbR2WeightOfStGen D st2 = some r2)
    (hSc : dbPreimageSc D dSc = some (c0, c2))
    (hsc : xofScanExt5 (xofWords fun i : Fin 24 => y3 i.succ) 0 = some (p3, α0)) :
    dbR3WeightOfStGen D st3 = some ⟨r2, c0, c2, α0⟩ := by
  unfold dbR3WeightOfStGen; rw [hA, Option.bind_some]; dsimp only
  rw [ite_eq_left (beq_self_eq_true (3 : UInt64)), decodeDigest64_digest64Bytes, Option.bind_some,
    hr2, Option.bind_some, hSc, Option.bind_some, hsc]; rfl

theorem dbR4WeightOfStGen_eq {D : WhirQromX → Option WhirQromY}
    {st3 dSc st4 : Digest64} {r3 : R3WeightState} {c0 c2 α1 : GoldilocksExt5}
    {y4 : WhirQromY} {p4 : ℕ}
    (hA : dbAbsorbInfo D st4 = some (4, st3, digest64Bytes dSc, y4))
    (hr3 : dbR3WeightOfStGen D st3 = some r3)
    (hSc : dbPreimageSc D dSc = some (c0, c2))
    (hsc : xofScanExt5 (xofWords fun i : Fin 24 => y4 i.succ) 0 = some (p4, α1)) :
    dbR4WeightOfStGen D st4 = some ⟨r3, c0, c2, α1⟩ := by
  unfold dbR4WeightOfStGen; rw [hA, Option.bind_some]; dsimp only
  rw [ite_eq_left (beq_self_eq_true (4 : UInt64)), decodeDigest64_digest64Bytes, Option.bind_some,
    hr3, Option.bind_some, hSc, Option.bind_some, hsc]; rfl

theorem dbR5WeightOfStGen_eq {D : WhirQromX → Option WhirQromY}
    {st4 dSc st5 : Digest64} {r4 : R4WeightState} {c0 c2 α2 : GoldilocksExt5}
    {y5 : WhirQromY} {p5 : ℕ}
    (hA : dbAbsorbInfo D st5 = some (5, st4, digest64Bytes dSc, y5))
    (hr4 : dbR4WeightOfStGen D st4 = some r4)
    (hSc : dbPreimageSc D dSc = some (c0, c2))
    (hsc : xofScanExt5 (xofWords fun i : Fin 24 => y5 i.succ) 0 = some (p5, α2)) :
    dbR5WeightOfStGen D st5 = some ⟨r4, c0, c2, α2⟩ := by
  unfold dbR5WeightOfStGen; rw [hA, Option.bind_some]; dsimp only
  rw [ite_eq_left (beq_self_eq_true (5 : UInt64)), decodeDigest64_digest64Bytes, Option.bind_some,
    hr4, Option.bind_some, hSc, Option.bind_some, hsc]; rfl

theorem dbR6WeightOfStGen_eq {D : WhirQromX → Option WhirQromY}
    {st5 root1 st6 : Digest64} {r5 : R5WeightState} {z0 z1 : GoldilocksExt5}
    {y6 : WhirQromY} {p6 : ℕ}
    (hA : dbAbsorbInfo D st6 = some (6, st5, digest64Bytes root1, y6))
    (hr5 : dbR5WeightOfStGen D st5 = some r5)
    (hsc : xofScanTwoExt5 (xofWords fun i : Fin 24 => y6 i.succ) 0 = some (p6, z0, z1)) :
    dbR6WeightOfStGen D st6 = some ⟨r5, root1, z0, z1⟩ := by
  unfold dbR6WeightOfStGen; rw [hA, Option.bind_some]; dsimp only
  rw [ite_eq_left (beq_self_eq_true (6 : UInt64)), decodeDigest64_digest64Bytes, Option.bind_some,
    hr5, Option.bind_some, hsc]; rfl

theorem dbR7WeightOfStGen_eq {D : WhirQromX → Option WhirQromY}
    {st6 d0 d1 st7 : Digest64} {r6 : R6WeightState} {v0 v1 : GoldilocksExt5} {y7 : WhirQromY}
    (hA : dbAbsorbInfo D st7 = some (7, st6, digest64PairBytes d0 d1, y7))
    (hr6 : dbR6WeightOfStGen D st6 = some r6)
    (hv0 : dbPreimageExt5 D .whirOod d0 = some v0)
    (hv1 : dbPreimageExt5 D .whirOod d1 = some v1) :
    dbR7WeightOfStGen D st7 = some ⟨r6, v0, v1⟩ := by
  unfold dbR7WeightOfStGen; rw [hA, Option.bind_some]; dsimp only
  rw [ite_eq_left (beq_self_eq_true (7 : UInt64)), decodeDigest64Pair_eq, Option.bind_some,
    hr6, Option.bind_some, hv0, Option.bind_some, hv1, Option.map_some]

theorem dbR8WeightEntryGen_eq {ctx : WhirQromGenCtx} {em : ExtraMaskOpening}
    {D : WhirQromX → Option WhirQromY}
    (hm : 1 ≤ ctx.numRounds) (hlog : ctx.logLeaves0 < 64) (hq : (ctx.rcAt 0).numQueries + 60 ≤ 192)
    {st7 dPow st8 : Digest64} {nonce : UInt64} {r7 : R7WeightState} {yAbs yPow : WhirQromY}
    {p : ℕ} {sr : GoldilocksExt5}
    (hA : dbAbsorbInfo D st8 = some (8, st7, digest64Bytes dPow, yAbs))
    (hr7 : dbR7WeightOfStGen D st7 = some r7)
    (hPow : dbPowInfo D dPow = some (nonce, st7, yPow))
    (hsc : xofScanExt5 (xofWords fun i : Fin 24 => yPow i.succ) (ctx.rcAt 0).numQueries = some (p, sr)) :
    let ws := xofWords fun i : Fin 24 => yPow i.succ
    let srM := GoldilocksExt5.toModel sr
    let r1 := r7.r6.r5.r4.r3.r2.r1
    let w₀ := dbRound0WeightWordGen ctx D r1
    let α0M := GoldilocksExt5.toModel r7.r6.r5.r4.r3.α0
    let α1M := GoldilocksExt5.toModel r7.r6.r5.r4.α1
    let α2M := GoldilocksExt5.toModel r7.r6.r5.α2
    let w₁ := foldWordStep α0M w₀ (cosetRep1 ctx.logDom0 ctx.logLeaves0)
    let w₂ := foldWordStep α1M w₁ (cosetRep2 ctx.logDom0 ctx.logLeaves0)
    let w₃ := foldWordStep α2M w₂ (cosetRep3 ctx.logDom0 ctx.logLeaves0)
    let wt0 := whirWeight0WithMask (ctx.evalPtWithMsb3 hm em.msbCoord) em.msbWeights
      (GoldilocksExt5.toModel r1.betaMask) (GoldilocksExt5.toModel r7.r6.r5.r4.r3.r2.combRand)
      (GoldilocksExt5.toModel r1.ood0Pt0) (GoldilocksExt5.toModel r1.ood0Pt1)
    let wt3 := foldFirst α2M (foldFirst α1M (foldFirst α0M wt0))
    let qPts : Fin (ctx.rcAt 0).numQueries → Fp5Model := fun j =>
      cosetDom3Pt ctx.logDom0 ctx.logLeaves0
        ⟨maskQueryWord ctx.logLeaves0 (ws ⟨j.val, by omega⟩), maskQueryWord_lt hlog _⟩
    dbR8WeightEntryGen ctx em D st8 = some
      ⟨r7.r6.root1,
       whirWeightShift wt3 srM (GoldilocksExt5.toModel r7.r6.ood1Pt0)
         (GoldilocksExt5.toModel r7.r6.ood1Pt1) qPts,
       r7.r6.r5.claim3Gen ctx em + srM * GoldilocksExt5.toModel r7.ood1Val0 +
         srM ^ 2 * GoldilocksExt5.toModel r7.ood1Val1 +
         ∑ j : Fin (ctx.rcAt 0).numQueries, srM ^ (3 + j.val) * w₃ (qPts j)⟩ := by
  unfold dbR8WeightEntryGen
  rw [dite_eq_left hm, dite_eq_left hlog, dite_eq_left hq, hA, Option.bind_some,
    ite_eq_left (beq_self_eq_true (8 : UInt64)), decodeDigest64_digest64Bytes, Option.bind_some,
    hr7, Option.bind_some, hPow, Option.bind_some]
  change (xofScanExt5 (xofWords fun i : Fin 24 => yPow i.succ) (ctx.rcAt 0).numQueries).map _ = _
  rw [hsc]; rfl

theorem dbRoundEntryGenWithWeight_eq_one (ctx : WhirQromGenCtx) (em : ExtraMaskOpening)
    (D : WhirQromX → Option WhirQromY) (st : Digest64) :
    dbRoundEntryGenWithWeight ctx em 1 D st = dbR8WeightEntryGen ctx em D st := rfl

theorem dbRoundEntryGenWithWeight_eq_succ (ctx : WhirQromGenCtx) (em : ExtraMaskOpening) {k : ℕ}
    (hk1 : 1 ≤ k) (hkLt : k < ctx.numRounds) (D : WhirQromX → Option WhirQromY) (st : Digest64) :
    dbRoundEntryGenWithWeight ctx em (k + 1) D st =
      dbInterNextEntryGen ctx k (dbEntryAtGenWithWeight ctx em k) (6 * k + 2).toUInt64 D st := by
  cases k with
  | zero => omega
  | succ k' =>
    unfold dbRoundEntryGenWithWeight
    rw [dite_eq_left hkLt]
    congr 1
    funext D' s
    unfold dbEntryAtGenWithWeight
    rw [dite_eq_left hkLt]

theorem dbEntryAtGenWithWeight_eq {ctx : WhirQromGenCtx} {em : ExtraMaskOpening} {k : ℕ}
    (hk : k < ctx.numRounds) {D : WhirQromX → Option WhirQromY} {st : Digest64}
    {e : RoundEntryState (ctx.mAt k)} (h : dbRoundEntryGenWithWeight ctx em k D st = some e) :
    dbEntryAtGenWithWeight ctx em k D st =
      some (castRoundEntry (WhirQromGenCtx.OK.mAt_step hk) e) := by
  unfold dbEntryAtGenWithWeight
  rw [dite_eq_left hk, h, Option.map_some]

theorem dbFinalResGenWithWeight_eq {ctx : WhirQromGenCtx} {em : ExtraMaskOpening}
    {D : WhirQromX → Option WhirQromY} {stPrev dRes st : Digest64}
    {s3 : InterSc3State (ctx.mAt ((ctx.numRounds - 1) + 1))} {res : Array GoldilocksExt5}
    {y : WhirQromY}
    (hA : dbAbsorbInfo D st = some ((6 * ctx.numRounds).toUInt64, stPrev, digest64Bytes dRes, y))
    (hs3 : dbInterSc3 (dbEntryAtGenWithWeight ctx em (ctx.numRounds - 1))
      (6 * (ctx.numRounds - 1) + 2).toUInt64 D stPrev = some s3)
    (hRes : dbPreimageRes D (2 ^ ctx.fln) dRes = some res) :
    dbFinalResGenWithWeight ctx em D st = some ⟨s3, res⟩ := by
  unfold dbFinalResGenWithWeight; rw [hA, Option.bind_some]; dsimp only
  rw [ite_eq_left (beq_self_eq_true _), decodeDigest64_digest64Bytes,
    Option.bind_some, hs3, Option.bind_some, hRes, Option.map_some]

theorem dbTermStartGenWithWeight_eq {ctx : WhirQromGenCtx} {em : ExtraMaskOpening}
    {D : WhirQromX → Option WhirQromY} (hm : 1 ≤ ctx.numRounds)
    {stPrev pend st : Digest64} {rFin : FinalResStateGen ctx} {y : WhirQromY}
    (hA : dbAbsorbInfo D st = some ((6 * ctx.numRounds + 1).toUInt64, stPrev, digest64Bytes pend, y))
    (hrFin : dbFinalResGenWithWeight ctx em D stPrev = some rFin) :
    have hmeq : ctx.mAt ((ctx.numRounds - 1) + 1) = ctx.fln := by
      unfold WhirQromGenCtx.mAt; omega
    dbTermStartGenWithWeight ctx em D st =
      some ⟨fun f => rFin.s3.wt3 (f ∘ finCongr hmeq),
        polyTable ctx.fln (polyOfArrayExt5 rFin.residual), rFin.s3.claim3⟩ := by
  unfold dbTermStartGenWithWeight; rw [dite_eq_left hm, hA, Option.bind_some]; dsimp only
  rw [ite_eq_left (beq_self_eq_true _), hrFin, Option.map_some]

end Cryptix.CertiWHIR.Qrom

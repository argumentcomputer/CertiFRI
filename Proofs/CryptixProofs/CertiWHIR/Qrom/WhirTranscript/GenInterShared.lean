import CryptixProofs.CertiWHIR.Qrom.WhirTranscript.Core4RoundDefs

/-!
# Shared Generalized `R`-Round Intermediate Machinery (`GenRRound` & `WithWeight`)

Shared `WhirQromGenCtx` helpers (`evalPt3`, `castRoundEntry*`, `FinalResStateGen`),
generic intermediate-round next-entry extractor (`dbInterNextEntryGen`), intermediate/final PoW
bad-query sets, and the shared Round-6 / intermediate-round bad predicates, causal update
invariance, and `FractionLE ≤ (15 / 16) / 2 ^ 259` bounds used by both `GenRRound` and `WithWeight`.
-/

namespace Cryptix.CertiWHIR.Qrom

open Polynomial Finset Cryptix.CertiFRI Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.P3
  Cryptix.CertiFRI.P3.V7 Cryptix.CertiFRI.P3.GoldilocksExt5 Cryptix.CertiFRI.Qrom
  Cryptix.CertiWHIR Cryptix.CertiWHIR.Multilinear Cryptix.CertiWHIR.WhirMCA
  Cryptix.CertiWHIR.Exec.Refines
open scoped BigOperators

/-! ## 7. Generalized `R`-Round Causal Transcript Extraction & 128-bit Bound (`R ∈ {4, 5, 6}`, `(7/8)/2^259`) -/

/-- Evaluation point cast to `Fin (ctx.m1 + 3)` whenever `1 ≤ ctx.numRounds` (eliminates dependent
casts in `whirWeight0` across Round-0 sumcheck steps). -/
def WhirQromGenCtx.evalPt3 (ctx : WhirQromGenCtx) (hm : 1 ≤ ctx.numRounds) :
    Fin (ctx.m1 + 3) → Fp5Model :=
  fun i => ctx.evalPt ⟨i.val, by unfold WhirQromGenCtx.m0 WhirQromGenCtx.m1 WhirQromGenCtx.mAt; omega⟩

def castRoundEntry {a b : ℕ} (h : a = b) (e : RoundEntryState a) : RoundEntryState b :=
  h ▸ e

theorem castRoundEntry_root {a b : ℕ} (h : a = b) (e : RoundEntryState a) :
    (castRoundEntry h e).root = e.root := by subst h; rfl

theorem castRoundEntry_claim {a b : ℕ} (h : a = b) (e : RoundEntryState a) :
    (castRoundEntry h e).claim = e.claim := by subst h; rfl

theorem castRoundEntry_wt {a b : ℕ} (h : a = b) (e : RoundEntryState a) (f : Fin b → Bool) :
    (castRoundEntry h e).wt f = e.wt (f ∘ finCongr h) := by subst h; rfl

theorem shapeValid_zkSaltBytes_le_qrom_gen {ctx : WhirQromGenCtx} (hctx : ctx.OK) :
    ctx.pAct.zkSaltBytes ≤ 64 := by
  have hs := hctx.shapeOk
  unfold WhirParams.shapeValid at hs
  simp only [Bool.and_eq_true] at hs
  have htail := hs.2
  unfold WhirQromGenCtx.pAct
  cases hm : ctx.p.mode
  · rw [hm] at htail; dsimp only at htail ⊢; simp only [beq_iff_eq] at htail; omega
  · rw [hm] at htail; dsimp only at htail ⊢; simp only [Bool.and_eq_true, beq_iff_eq] at htail
    change ctx.p.zkSaltBytes ≤ 64; omega

theorem mleEval_polyTable_evalPt3 {ctx : WhirQromGenCtx} (hm : 1 ≤ ctx.numRounds)
    (P : Fp5Model[X]) :
    Multilinear.mleEval (polyTable (ctx.m1 + 3) P) (ctx.evalPt3 hm) =
      Multilinear.mleEval (polyTable ctx.m0 P) ctx.evalPt := by
  have heq : ctx.m1 + 3 = ctx.m0 := by
    unfold WhirQromGenCtx.m0 WhirQromGenCtx.m1 WhirQromGenCtx.mAt; omega
  have hcong : ∀ (a b : ℕ) (h : a = b) (u : Fin a → Fp5Model) (v : Fin b → Fp5Model),
      (∀ i : Fin a, u i = v (finCongr h i)) →
      Multilinear.mleEval (polyTable a P) u = Multilinear.mleEval (polyTable b P) v := by
    intro a b h; subst h; intro u v huv; congr 1; funext i; exact huv i
  exact hcong (ctx.m1 + 3) ctx.m0 heq (ctx.evalPt3 hm) ctx.evalPt fun i => rfl

theorem whirClaimSum_castRoundEntry {a b : ℕ} (h : a = b) (e : RoundEntryState a)
    (P : Fp5Model[X]) :
    whirClaimSum (castRoundEntry h e).wt (polyTable b P) =
      whirClaimSum e.wt (polyTable a P) := by subst h; rfl

theorem mleEval_castRoundEntry {a b : ℕ} (h : a = b) (e : RoundEntryState a)
    (s : Fin b → Fp5Model) :
    Multilinear.mleEval (castRoundEntry h e).wt s =
      Multilinear.mleEval e.wt (s ∘ finCongr h) := by subst h; rfl

/-- Generic intermediate-round next-entry causal extractor for ANY round `k ≥ 1`. -/
noncomputable def dbInterNextEntryGen (ctx : WhirQromGenCtx) (k : ℕ) {mOut : ℕ}
    (entryOf : (WhirQromX → Option WhirQromY) → Digest64 → Option (RoundEntryState (mOut + 3)))
    (rBase : UInt64) (D : WhirQromX → Option WhirQromY) (st : Digest64) :
    Option (RoundEntryState mOut) :=
  if hlog : ctx.logLeavesAt k < 64 then
    if hq : (ctx.rcAt k).numQueries + 60 ≤ 192 then
      (dbAbsorbInfo D st).bind fun info =>
        if info.1 == rBase + 6 then
          (decodeDigest64 info.2.2.1).bind fun dPow =>
            (dbInterOodVal entryOf rBase D info.2.1).bind fun s5 =>
              (dbPowInfo D dPow).bind fun pinfo =>
                let ws := xofWords fun i : Fin 24 => pinfo.2.2 i.succ
                (xofScanExt5 ws (ctx.rcAt k).numQueries).map fun res =>
                  let srM := GoldilocksExt5.toModel res.2
                  let w₀ := dbExtractRoundWord D ctx.pAct k s5.s4.s3.s2.s1.entry.root
                  let α0M := GoldilocksExt5.toModel s5.s4.s3.s2.s1.α0
                  let α1M := GoldilocksExt5.toModel s5.s4.s3.s2.α1
                  let α2M := GoldilocksExt5.toModel s5.s4.s3.α2
                  let w₁ := foldWordStep α0M w₀ (cosetRep1 (ctx.logDomAt k) (ctx.logLeavesAt k))
                  let w₂ := foldWordStep α1M w₁ (cosetRep2 (ctx.logDomAt k) (ctx.logLeavesAt k))
                  let w₃ := foldWordStep α2M w₂ (cosetRep3 (ctx.logDomAt k) (ctx.logLeavesAt k))
                  let qPts : Fin (ctx.rcAt k).numQueries → Fp5Model := fun j =>
                    cosetDom3Pt (ctx.logDomAt k) (ctx.logLeavesAt k)
                      ⟨maskQueryWord (ctx.logLeavesAt k) (ws ⟨j.val, by omega⟩),
                        maskQueryWord_lt hlog _⟩
                  let wtNext := whirWeightShift s5.s4.s3.wt3 srM
                    (GoldilocksExt5.toModel s5.s4.oodPt0)
                    (GoldilocksExt5.toModel s5.s4.oodPt1) qPts
                  let clNext := s5.s4.s3.claim3 +
                    srM * GoldilocksExt5.toModel s5.oodVal0 +
                    srM ^ 2 * GoldilocksExt5.toModel s5.oodVal1 +
                    ∑ j : Fin (ctx.rcAt k).numQueries, srM ^ (3 + j.val) * w₃ (qPts j)
                  ⟨s5.s4.nextRoot, wtNext, clNext⟩
        else none
    else none
  else none

theorem dbInterNextEntryGen_root_mem {ctx : WhirQromGenCtx} {k mOut : ℕ}
    {entryOf : (WhirQromX → Option WhirQromY) → Digest64 → Option (RoundEntryState (mOut + 3))}
    (hMem : ∀ D st e, entryOf D st = some e → e.root ∈ dbMentionedDigests D)
    {rBase : UInt64} {D : WhirQromX → Option WhirQromY} {st : Digest64} {e : RoundEntryState mOut}
    (h : dbInterNextEntryGen ctx k entryOf rBase D st = some e) :
    e.root ∈ dbMentionedDigests D := by
  unfold dbInterNextEntryGen at h; split_ifs at h
  rcases Option.bind_eq_some_iff.mp h with ⟨_, _, h⟩; split_ifs at h
  rcases Option.bind_eq_some_iff.mp h with ⟨_, _, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨s5, hs5, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨_, _, h⟩
  rcases Option.map_eq_some_iff.mp h with ⟨_, _, rfl⟩
  exact (dbInterOodVal_roots_mem hMem hs5).2

theorem dbInterNextEntryGen_update_of_not_touched {ctx : WhirQromGenCtx} {k mOut : ℕ}
    {entryOf : (WhirQromX → Option WhirQromY) → Digest64 → Option (RoundEntryState (mOut + 3))}
    (hMem : ∀ D st e, entryOf D st = some e → e.root ∈ dbMentionedDigests D)
    (hUpd : ∀ D xNew u st, ¬ DbHasCollision whirObs D → D xNew = none →
      u 0 ∉ dbTouchedDigests D → u 0 ≠ st →
      entryOf (Function.update D xNew (some u)) st = entryOf D st)
    {rBase : UInt64} {D : WhirQromX → Option WhirQromY}
    {xNew : WhirQromX} {u : WhirQromY} {st : Digest64}
    (hNoCol : ¬ DbHasCollision whirObs D) (hxNone : D xNew = none)
    (hu : u 0 ∉ dbTouchedDigests D) (hne : u 0 ≠ st) :
    dbInterNextEntryGen ctx k entryOf rBase (Function.update D xNew (some u)) st =
    dbInterNextEntryGen ctx k entryOf rBase D st := by
  unfold dbInterNextEntryGen
  split_ifs with hlog hq
  · rw [dbAbsorbInfo_update_of_ne hNoCol hxNone hne]
    rcases Option.eq_none_or_eq_some (dbAbsorbInfo D st) with hi | ⟨info, hi⟩
    · rw [hi, Option.bind_none, Option.bind_none]
    · rw [hi, Option.bind_some, Option.bind_some]
      by_cases hr : (info.1 == rBase + 6) = true
      · simp only [hr, ↓reduceIte]
        rcases Option.eq_none_or_eq_some (decodeDigest64 info.2.2.1) with hd | ⟨dPow, hd⟩
        · rw [hd, Option.bind_none, Option.bind_none]
        · rw [hd, Option.bind_some, Option.bind_some]
          have hm := dbAbsorbInfo_mem_mentioned hi
          have hneSt : u 0 ≠ info.2.1 := fun h => hu (mem_dbTouched_of_mentioned (h ▸ hm.1))
          have hneP : u 0 ≠ dPow := fun h => hu (mem_dbTouched_of_mentioned (h ▸ hm.2.1 dPow hd))
          rw [dbInterOodVal_update_of_not_touched hUpd hNoCol hxNone hu hneSt]
          rcases Option.eq_none_or_eq_some (dbInterOodVal entryOf rBase D info.2.1) with hs | ⟨s5, hs⟩
          · rw [hs, Option.bind_none, Option.bind_none]
          · rw [hs, Option.bind_some, Option.bind_some,
              dbPowInfo_update_of_ne hNoCol hxNone hneP]
            rcases Option.eq_none_or_eq_some (dbPowInfo D dPow) with hp | ⟨pinfo, hp⟩
            · rw [hp, Option.bind_none, Option.bind_none]
            · rw [hp, Option.bind_some, Option.bind_some,
                dbExtractRoundWord_update_of_not_touched hNoCol hxNone hu
                  (dbInterOodVal_roots_mem hMem hs).1]
      · simp [hr]
  · rfl
  · rfl

/-- Generalized final-round residual state (`r = 6 * ctx.numRounds`). -/
structure FinalResStateGen (ctx : WhirQromGenCtx) where
  s3 : InterSc3State (ctx.mAt ((ctx.numRounds - 1) + 1))
  residual : Array GoldilocksExt5

noncomputable def interBadQuerySetAuxGen (ctx : WhirQromGenCtx) (k : ℕ) {mOut : ℕ}
    (s5 : InterOodValState mOut) (LNext : Finset Fp5Model[X]) (wIn : Fp5Model → Fp5Model) :
    Finset (Fin (2 ^ ctx.logLeavesAt k)) := by
  classical
  let w1 := foldWordStep (GoldilocksExt5.toModel s5.s4.s3.s2.s1.α0) wIn
    (cosetRep1 (ctx.logDomAt k) (ctx.logLeavesAt k))
  let w2 := foldWordStep (GoldilocksExt5.toModel s5.s4.s3.s2.α1) w1
    (cosetRep2 (ctx.logDomAt k) (ctx.logLeavesAt k))
  let w3 := foldWordStep (GoldilocksExt5.toModel s5.s4.s3.α2) w2
    (cosetRep3 (ctx.logDomAt k) (ctx.logLeavesAt k))
  let oodPt0 := GoldilocksExt5.toModel s5.s4.oodPt0
  let oodVal0 := GoldilocksExt5.toModel s5.oodVal0
  exact if h : ∃ PNext ∈ LNext, PNext.eval oodPt0 = oodVal0 then
    let G := Finset.univ.filter fun idx : Fin (2 ^ ctx.logLeavesAt k) =>
      w3 (cosetDom3Pt (ctx.logDomAt k) (ctx.logLeavesAt k) idx) =
        h.choose.eval (cosetDom3Pt (ctx.logDomAt k) (ctx.logLeavesAt k) idx)
    if 8 * G.card < (ctx.rcAt k).cert.thrLo then G else ∅
  else ∅

noncomputable def interBadQuerySetGen (ctx : WhirQromGenCtx) (k kNext : ℕ) {mOut : ℕ}
    (D : WhirQromX → Option WhirQromY) (s5 : InterOodValState mOut) :
    Finset (Fin (2 ^ ctx.logLeavesAt k)) :=
  interBadQuerySetAuxGen ctx k s5
    (dbRoundJohnsonList D ctx.pAct kNext (ctx.rcAt kNext) s5.s4.nextRoot)
    (dbExtractRoundWord D ctx.pAct k s5.s4.s3.s2.s1.entry.root)

theorem interBadQuerySetGen_card_lt (ctx : WhirQromGenCtx) (k kNext : ℕ) {mOut : ℕ}
    (D : WhirQromX → Option WhirQromY) (s5 : InterOodValState mOut)
    (hthr : 1 ≤ (ctx.rcAt k).cert.thrLo) :
    8 * (interBadQuerySetGen ctx k kNext D s5).card < (ctx.rcAt k).cert.thrLo := by
  classical
  unfold interBadQuerySetGen interBadQuerySetAuxGen; dsimp only
  split_ifs with h1 h2
  · exact h2
  · rw [Finset.card_empty, Nat.mul_zero]; omega
  · rw [Finset.card_empty, Nat.mul_zero]; omega

noncomputable def finalPowBadQuerySetAuxGen (ctx : WhirQromGenCtx) (rFin : FinalResStateGen ctx)
    (wIn : Fp5Model → Fp5Model) : Finset (Fin (2 ^ ctx.logLeavesAt (ctx.numRounds - 1))) := by
  classical
  let k := ctx.numRounds - 1
  let w1 := foldWordStep (GoldilocksExt5.toModel rFin.s3.s2.s1.α0) wIn
    (cosetRep1 (ctx.logDomAt k) (ctx.logLeavesAt k))
  let w2 := foldWordStep (GoldilocksExt5.toModel rFin.s3.s2.α1) w1
    (cosetRep2 (ctx.logDomAt k) (ctx.logLeavesAt k))
  let w3f := foldWordStep (GoldilocksExt5.toModel rFin.s3.α2) w2
    (cosetRep3 (ctx.logDomAt k) (ctx.logLeavesAt k))
  let P_res := polyOfArrayExt5 rFin.residual
  let G := Finset.univ.filter fun idx : Fin (2 ^ ctx.logLeavesAt k) =>
    w3f (cosetDom3Pt (ctx.logDomAt k) (ctx.logLeavesAt k) idx) =
      P_res.eval (cosetDom3Pt (ctx.logDomAt k) (ctx.logLeavesAt k) idx)
  exact if 8 * G.card < (ctx.rcAt k).cert.thrLo then G else ∅

noncomputable def finalPowBadQuerySetGen (ctx : WhirQromGenCtx) (D : WhirQromX → Option WhirQromY)
    (rFin : FinalResStateGen ctx) : Finset (Fin (2 ^ ctx.logLeavesAt (ctx.numRounds - 1))) :=
  finalPowBadQuerySetAuxGen ctx rFin
    (dbExtractRoundWord D ctx.pAct (ctx.numRounds - 1) rFin.s3.s2.s1.entry.root)

theorem finalPowBadQuerySetGen_card_lt (ctx : WhirQromGenCtx) (D : WhirQromX → Option WhirQromY)
    (rFin : FinalResStateGen ctx) (hthr : 1 ≤ (ctx.rcAt (ctx.numRounds - 1)).cert.thrLo) :
    8 * (finalPowBadQuerySetGen ctx D rFin).card < (ctx.rcAt (ctx.numRounds - 1)).cert.thrLo := by
  classical
  unfold finalPowBadQuerySetGen finalPowBadQuerySetAuxGen; dsimp only
  split_ifs with h1
  · exact h1
  · rw [Finset.card_empty, Nat.mul_zero]; omega

noncomputable def whirR6BadAtGen (ctx : WhirQromGenCtx) (D : WhirQromX → Option WhirQromY)
    (pend : ByteArray) (y : WhirQromY) : Prop :=
  ∃ root1,
    decodeDigest64 pend = some root1 ∧
    let L₁ := dbRound1JohnsonList D ctx.pAct (ctx.rcAt 1) root1
    xofHit2 (xofWords fun i : Fin 24 => y i.succ)
      (fun z0 => ∃ P₁ ∈ L₁, ∃ P₂ ∈ L₁, P₁ ≠ P₂ ∧ P₁.eval z0 = P₂.eval z0)
      (fun _ _ => False)

noncomputable def whirInterSc1BadAtGen (ctx : WhirQromGenCtx) (k : ℕ) {mOut : ℕ}
    (entryOf : (WhirQromX → Option WhirQromY) → Digest64 → Option (RoundEntryState (mOut + 3)))
    (D : WhirQromX → Option WhirQromY) (stPrev : Digest64) (pend : ByteArray) (y : WhirQromY) :
    Prop :=
  ∃ dSc entry c0 c2,
    decodeDigest64 pend = some dSc ∧
    entryOf D stPrev = some entry ∧
    dbPreimageSc D dSc = some (c0, c2) ∧
    let w₀ := dbExtractRoundWord D ctx.pAct k entry.root
    let L₀ := dbRoundJohnsonList D ctx.pAct k (ctx.rcAt k) entry.root
    xofHit1 (xofWords fun i : Fin 24 => y i.succ) fun α0M =>
      lineFoldMcaBad (cosetDom1 (ctx.logDomAt k) (ctx.logLeavesAt k))
        ((ctx.rcAt k).cert.d / 2) (((ctx.rcAt k).cert.thrLo + 2 ^ 1 - 1) / 2 ^ 1)
        (evenWord w₀ (cosetRep1 (ctx.logDomAt k) (ctx.logLeavesAt k)))
        (oddWord w₀ (cosetRep1 (ctx.logDomAt k) (ctx.logLeavesAt k))) α0M ∨
      scStepBad (m := mOut + 2) L₀ (fun P => polyTable (mOut + 3) P) entry.wt
        entry.claim (GoldilocksExt5.toModel c0) (GoldilocksExt5.toModel c2) α0M

noncomputable def whirInterSc2BadAtGen (ctx : WhirQromGenCtx) (k : ℕ) {mOut : ℕ}
    (entryOf : (WhirQromX → Option WhirQromY) → Digest64 → Option (RoundEntryState (mOut + 3)))
    (rBase : UInt64) (D : WhirQromX → Option WhirQromY) (stPrev : Digest64) (pend : ByteArray)
    (y : WhirQromY) : Prop :=
  ∃ dSc s1 c0 c2,
    decodeDigest64 pend = some dSc ∧
    dbInterSc1 entryOf rBase D stPrev = some s1 ∧
    dbPreimageSc D dSc = some (c0, c2) ∧
    let w₀ := dbExtractRoundWord D ctx.pAct k s1.entry.root
    let α0M := GoldilocksExt5.toModel s1.α0
    let w₁ := foldWordStep α0M w₀ (cosetRep1 (ctx.logDomAt k) (ctx.logLeavesAt k))
    let L₀ := dbRoundJohnsonList D ctx.pAct k (ctx.rcAt k) s1.entry.root
    xofHit1 (xofWords fun i : Fin 24 => y i.succ) fun α1M =>
      lineFoldMcaBad (cosetDom2 (ctx.logDomAt k) (ctx.logLeavesAt k))
        ((ctx.rcAt k).cert.d / 4) (((ctx.rcAt k).cert.thrLo + 2 ^ 2 - 1) / 2 ^ 2)
        (evenWord w₁ (cosetRep2 (ctx.logDomAt k) (ctx.logLeavesAt k)))
        (oddWord w₁ (cosetRep2 (ctx.logDomAt k) (ctx.logLeavesAt k))) α1M ∨
      scStepBad (m := mOut + 1) L₀ (fun P => foldFirst α0M (polyTable (mOut + 3) P)) s1.wt1
        s1.claim1 (GoldilocksExt5.toModel c0) (GoldilocksExt5.toModel c2) α1M

noncomputable def whirInterSc3BadAtGen (ctx : WhirQromGenCtx) (k : ℕ) {mOut : ℕ}
    (entryOf : (WhirQromX → Option WhirQromY) → Digest64 → Option (RoundEntryState (mOut + 3)))
    (rBase : UInt64) (D : WhirQromX → Option WhirQromY) (stPrev : Digest64) (pend : ByteArray)
    (y : WhirQromY) : Prop :=
  ∃ dSc s2 c0 c2,
    decodeDigest64 pend = some dSc ∧
    dbInterSc2 entryOf rBase D stPrev = some s2 ∧
    dbPreimageSc D dSc = some (c0, c2) ∧
    let w₀ := dbExtractRoundWord D ctx.pAct k s2.s1.entry.root
    let α0M := GoldilocksExt5.toModel s2.s1.α0
    let α1M := GoldilocksExt5.toModel s2.α1
    let w₁ := foldWordStep α0M w₀ (cosetRep1 (ctx.logDomAt k) (ctx.logLeavesAt k))
    let w₂ := foldWordStep α1M w₁ (cosetRep2 (ctx.logDomAt k) (ctx.logLeavesAt k))
    let L₀ := dbRoundJohnsonList D ctx.pAct k (ctx.rcAt k) s2.s1.entry.root
    xofHit1 (xofWords fun i : Fin 24 => y i.succ) fun α2M =>
      lineFoldMcaBad (cosetDom3 (ctx.logDomAt k) (ctx.logLeavesAt k))
        ((ctx.rcAt k).cert.d / 8) (((ctx.rcAt k).cert.thrLo + 2 ^ 3 - 1) / 2 ^ 3)
        (evenWord w₂ (cosetRep3 (ctx.logDomAt k) (ctx.logLeavesAt k)))
        (oddWord w₂ (cosetRep3 (ctx.logDomAt k) (ctx.logLeavesAt k))) α2M ∨
      scStepBad (m := mOut) L₀ (fun P => foldFirst α1M (foldFirst α0M (polyTable (mOut + 3) P))) s2.wt2
        s2.claim2 (GoldilocksExt5.toModel c0) (GoldilocksExt5.toModel c2) α2M

noncomputable def whirInterOodBadAtGen (ctx : WhirQromGenCtx) (kNext : ℕ)
    (D : WhirQromX → Option WhirQromY) (pend : ByteArray) (y : WhirQromY) : Prop :=
  ∃ nextRoot,
    decodeDigest64 pend = some nextRoot ∧
    let LNext := dbRoundJohnsonList D ctx.pAct kNext (ctx.rcAt kNext) nextRoot
    xofHit2 (xofWords fun i : Fin 24 => y i.succ)
      (fun z0 => ∃ P₁ ∈ LNext, ∃ P₂ ∈ LNext, P₁ ≠ P₂ ∧ P₁.eval z0 = P₂.eval z0)
      (fun _ _ => False)

noncomputable def whirInterPowBadAtGen (ctx : WhirQromGenCtx) (k kNext : ℕ) {mOut : ℕ}
    (entryOf : (WhirQromX → Option WhirQromY) → Digest64 → Option (RoundEntryState (mOut + 3)))
    (rBase : UInt64) (D : WhirQromX → Option WhirQromY) (stPrev : Digest64) (y : WhirQromY) :
    Prop :=
  ∃ (hlog : ctx.logLeavesAt k < 64) (hq : (ctx.rcAt k).numQueries + 60 ≤ 192)
    (s5 : InterOodValState mOut),
    dbInterOodVal entryOf rBase D stPrev = some s5 ∧
    let ws := xofWords fun i : Fin 24 => y i.succ
    let B := interBadQuerySetGen ctx k kNext D s5
    let LNext := dbRoundJohnsonList D ctx.pAct kNext (ctx.rcAt kNext) s5.s4.nextRoot
    let w₀ := dbExtractRoundWord D ctx.pAct k s5.s4.s3.s2.s1.entry.root
    let α0M := GoldilocksExt5.toModel s5.s4.s3.s2.s1.α0
    let α1M := GoldilocksExt5.toModel s5.s4.s3.s2.α1
    let α2M := GoldilocksExt5.toModel s5.s4.s3.α2
    let w₁ := foldWordStep α0M w₀ (cosetRep1 (ctx.logDomAt k) (ctx.logLeavesAt k))
    let w₂ := foldWordStep α1M w₁ (cosetRep2 (ctx.logDomAt k) (ctx.logLeavesAt k))
    let w₃ := foldWordStep α2M w₂ (cosetRep3 (ctx.logDomAt k) (ctx.logLeavesAt k))
    ((checkPowDigest (ctx.rcAt k).qpow (y 0) = true ∧
      ∀ j : Fin (ctx.rcAt k).numQueries,
        (⟨maskQueryWord (ctx.logLeavesAt k) (ws ⟨j.val, by omega⟩),
          maskQueryWord_lt hlog _⟩ : Fin (2 ^ ctx.logLeavesAt k)) ∈ B) ∨
     xofHitAt ws (ctx.rcAt k).numQueries fun srM =>
       let qIdx : Fin (ctx.rcAt k).numQueries → Fin (2 ^ ctx.logLeavesAt k) := fun j =>
         ⟨maskQueryWord (ctx.logLeavesAt k) (ws ⟨j.val, by omega⟩), maskQueryWord_lt hlog _⟩
       let qPts : Fin (ctx.rcAt k).numQueries → Fp5Model := fun j =>
         cosetDom3Pt (ctx.logDomAt k) (ctx.logLeavesAt k) (qIdx j)
       let qVals : Fin (ctx.rcAt k).numQueries → Fp5Model := fun j => w₃ (qPts j)
       shiftBatchBad LNext s5.s4.s3.wt3 s5.s4.s3.claim3
         (GoldilocksExt5.toModel s5.s4.oodPt0) (GoldilocksExt5.toModel s5.oodVal0)
         (GoldilocksExt5.toModel s5.s4.oodPt1) (GoldilocksExt5.toModel s5.oodVal1)
         qPts qVals srM)

theorem whirR6BadAtGen_update {ctx : WhirQromGenCtx} {D : WhirQromX → Option WhirQromY}
    {xNew : WhirQromX} {u y : WhirQromY} {pend : ByteArray}
    (hNoCol : ¬ DbHasCollision whirObs D) (hxNone : D xNew = none) (huT : u 0 ∉ dbTouchedDigests D)
    (h1 : ∀ d0, decodeDigest64 pend = some d0 → u 0 ≠ d0) :
    whirR6BadAtGen ctx (Function.update D xNew (some u)) pend y ↔ whirR6BadAtGen ctx D pend y := by
  refine exists_congr fun root1 => and_congr_right fun hd => ?_
  rw [dbRound1JohnsonList_update_of_ne_root hNoCol hxNone huT (h1 root1 hd)]

theorem whirInterSc1BadAtGen_update {ctx : WhirQromGenCtx} {k mOut : ℕ}
    {entryOf : (WhirQromX → Option WhirQromY) → Digest64 → Option (RoundEntryState (mOut + 3))}
    (hMem : ∀ D st e, entryOf D st = some e → e.root ∈ dbMentionedDigests D)
    (hUpd : ∀ D xNew u st, ¬ DbHasCollision whirObs D → D xNew = none →
      u 0 ∉ dbTouchedDigests D → u 0 ≠ st →
      entryOf (Function.update D xNew (some u)) st = entryOf D st)
    {D : WhirQromX → Option WhirQromY} {xNew : WhirQromX} {u y : WhirQromY}
    {stPrev : Digest64} {pend : ByteArray}
    (hNoCol : ¬ DbHasCollision whirObs D) (hxNone : D xNew = none) (huT : u 0 ∉ dbTouchedDigests D)
    (hneSt : u 0 ≠ stPrev) (h1 : ∀ d0, decodeDigest64 pend = some d0 → u 0 ≠ d0) :
    whirInterSc1BadAtGen ctx k entryOf (Function.update D xNew (some u)) stPrev pend y ↔
      whirInterSc1BadAtGen ctx k entryOf D stPrev pend y := by
  refine exists_congr fun dSc => exists_congr fun entry => exists_congr fun c0 =>
    exists_congr fun c2 => and_congr_right fun hd => ?_
  rw [hUpd D xNew u stPrev hNoCol hxNone huT hneSt,
    dbPreimageSc_update_of_ne hNoCol hxNone (h1 dSc hd)]
  refine and_congr_right fun he => and_congr_right fun _ => ?_
  have hr := hMem D stPrev entry he
  rw [dbExtractRoundWord_update_of_not_touched hNoCol hxNone huT hr,
    dbRoundJohnsonList_update_of_not_touched hNoCol hxNone huT hr]

theorem whirInterSc2BadAtGen_update {ctx : WhirQromGenCtx} {k mOut : ℕ}
    {entryOf : (WhirQromX → Option WhirQromY) → Digest64 → Option (RoundEntryState (mOut + 3))}
    (hMem : ∀ D st e, entryOf D st = some e → e.root ∈ dbMentionedDigests D)
    (hUpd : ∀ D xNew u st, ¬ DbHasCollision whirObs D → D xNew = none →
      u 0 ∉ dbTouchedDigests D → u 0 ≠ st →
      entryOf (Function.update D xNew (some u)) st = entryOf D st)
    {rBase : UInt64} {D : WhirQromX → Option WhirQromY} {xNew : WhirQromX} {u y : WhirQromY}
    {stPrev : Digest64} {pend : ByteArray}
    (hNoCol : ¬ DbHasCollision whirObs D) (hxNone : D xNew = none) (huT : u 0 ∉ dbTouchedDigests D)
    (hneSt : u 0 ≠ stPrev) (h1 : ∀ d0, decodeDigest64 pend = some d0 → u 0 ≠ d0) :
    whirInterSc2BadAtGen ctx k entryOf rBase (Function.update D xNew (some u)) stPrev pend y ↔
      whirInterSc2BadAtGen ctx k entryOf rBase D stPrev pend y := by
  refine exists_congr fun dSc => exists_congr fun s1 => exists_congr fun c0 =>
    exists_congr fun c2 => and_congr_right fun hd => ?_
  rw [dbInterSc1_update_of_not_touched hUpd hNoCol hxNone huT hneSt,
    dbPreimageSc_update_of_ne hNoCol hxNone (h1 dSc hd)]
  refine and_congr_right fun hs1 => and_congr_right fun _ => ?_
  have hr := dbInterSc1_root_mem hMem hs1
  rw [dbExtractRoundWord_update_of_not_touched hNoCol hxNone huT hr,
    dbRoundJohnsonList_update_of_not_touched hNoCol hxNone huT hr]

theorem whirInterSc3BadAtGen_update {ctx : WhirQromGenCtx} {k mOut : ℕ}
    {entryOf : (WhirQromX → Option WhirQromY) → Digest64 → Option (RoundEntryState (mOut + 3))}
    (hMem : ∀ D st e, entryOf D st = some e → e.root ∈ dbMentionedDigests D)
    (hUpd : ∀ D xNew u st, ¬ DbHasCollision whirObs D → D xNew = none →
      u 0 ∉ dbTouchedDigests D → u 0 ≠ st →
      entryOf (Function.update D xNew (some u)) st = entryOf D st)
    {rBase : UInt64} {D : WhirQromX → Option WhirQromY} {xNew : WhirQromX} {u y : WhirQromY}
    {stPrev : Digest64} {pend : ByteArray}
    (hNoCol : ¬ DbHasCollision whirObs D) (hxNone : D xNew = none) (huT : u 0 ∉ dbTouchedDigests D)
    (hneSt : u 0 ≠ stPrev) (h1 : ∀ d0, decodeDigest64 pend = some d0 → u 0 ≠ d0) :
    whirInterSc3BadAtGen ctx k entryOf rBase (Function.update D xNew (some u)) stPrev pend y ↔
      whirInterSc3BadAtGen ctx k entryOf rBase D stPrev pend y := by
  refine exists_congr fun dSc => exists_congr fun s2 => exists_congr fun c0 =>
    exists_congr fun c2 => and_congr_right fun hd => ?_
  rw [dbInterSc2_update_of_not_touched hUpd hNoCol hxNone huT hneSt,
    dbPreimageSc_update_of_ne hNoCol hxNone (h1 dSc hd)]
  refine and_congr_right fun hs2 => and_congr_right fun _ => ?_
  have hr := dbInterSc2_root_mem hMem hs2
  rw [dbExtractRoundWord_update_of_not_touched hNoCol hxNone huT hr,
    dbRoundJohnsonList_update_of_not_touched hNoCol hxNone huT hr]

theorem whirInterOodBadAtGen_update {ctx : WhirQromGenCtx} {kNext : ℕ}
    {D : WhirQromX → Option WhirQromY} {xNew : WhirQromX} {u y : WhirQromY} {pend : ByteArray}
    (hNoCol : ¬ DbHasCollision whirObs D) (hxNone : D xNew = none) (huT : u 0 ∉ dbTouchedDigests D)
    (h1 : ∀ d0, decodeDigest64 pend = some d0 → u 0 ≠ d0) :
    whirInterOodBadAtGen ctx kNext (Function.update D xNew (some u)) pend y ↔
      whirInterOodBadAtGen ctx kNext D pend y := by
  refine exists_congr fun nr => and_congr_right fun hd => ?_
  rw [dbRoundJohnsonList_update_of_ne_root hNoCol hxNone huT (h1 nr hd)]

theorem whirInterPowBadAtGen_update {ctx : WhirQromGenCtx} {k kNext mOut : ℕ}
    {entryOf : (WhirQromX → Option WhirQromY) → Digest64 → Option (RoundEntryState (mOut + 3))}
    (hMem : ∀ D st e, entryOf D st = some e → e.root ∈ dbMentionedDigests D)
    (hUpd : ∀ D xNew u st, ¬ DbHasCollision whirObs D → D xNew = none →
      u 0 ∉ dbTouchedDigests D → u 0 ≠ st →
      entryOf (Function.update D xNew (some u)) st = entryOf D st)
    {rBase : UInt64} {D : WhirQromX → Option WhirQromY} {xNew : WhirQromX} {u y : WhirQromY}
    {stPrev : Digest64}
    (hNoCol : ¬ DbHasCollision whirObs D) (hxNone : D xNew = none) (huT : u 0 ∉ dbTouchedDigests D)
    (hneSt : u 0 ≠ stPrev) :
    whirInterPowBadAtGen ctx k kNext entryOf rBase (Function.update D xNew (some u)) stPrev y ↔
      whirInterPowBadAtGen ctx k kNext entryOf rBase D stPrev y := by
  refine exists_congr fun _ => exists_congr fun _ => exists_congr fun s5 => ?_
  rw [dbInterOodVal_update_of_not_touched hUpd hNoCol hxNone huT hneSt]
  refine and_congr_right fun hs5 => ?_
  have hroots := dbInterOodVal_roots_mem hMem hs5
  have hLNext := dbRoundJohnsonList_update_of_not_touched
    (pAct := ctx.pAct) (r := kNext) (rc := ctx.rcAt kNext) hNoCol hxNone huT hroots.2
  have hw := dbExtractRoundWord_update_of_not_touched
    (pAct := ctx.pAct) (r := k) hNoCol hxNone huT hroots.1
  have hB : interBadQuerySetGen ctx k kNext (Function.update D xNew (some u)) s5 =
      interBadQuerySetGen ctx k kNext D s5 := by
    unfold interBadQuerySetGen; rw [hLNext, hw]
  rw [hB, hLNext, hw]

theorem fractionLE_false_whir_259 :
    FractionLE (fun _ : WhirQromY => False) ((15 / 16 : ℝ) / (2 : ℝ) ^ 259) :=
  ⟨∅, by
    rw [Finset.card_empty, Nat.cast_zero]
    exact mul_nonneg (div_nonneg (by norm_num) (pow_nonneg (by norm_num) _)) (Nat.cast_nonneg _),
    fun _ h => h.elim⟩

theorem fractionLE_whirR6BadAtGen {ctx : WhirQromGenCtx} (hctx : ctx.OK)
    (D : WhirQromX → Option WhirQromY) (pend : ByteArray) :
    FractionLE (fun y : WhirQromY => whirR6BadAtGen ctx D pend y)
      ((15 / 16 : ℝ) / (2 : ℝ) ^ 259) := by
  have h1lt : 1 < ctx.numRounds := by have := hctx.numRoundsGe2; omega
  have hdom1 : (cosetDom0 (ctx.logDomAt 1) (ctx.logLeavesAt 1)).card = (ctx.rcAt 1).cert.n :=
    hctx.domAt_card h1lt
  rcases Option.eq_none_or_eq_some (decodeDigest64 pend) with hd0 | ⟨root1, hd0⟩
  · exact fractionLE_false_whir_259.mono_left fun y ⟨r1, h1, _⟩ => by rw [hd0] at h1; cases h1
  · have hJ1 : (cosetDom0 (ctx.logDomAt 1) (ctx.logLeavesAt 1)).card * ((ctx.rcAt 1).cert.d - 1) <
        (ctx.rcAt 1).cert.thrLo ^ 2 := by rw [hdom1]; exact (hctx.rcQromOk 1 h1lt).2.1
    have hL1Card : (dbRound1JohnsonList D ctx.pAct (ctx.rcAt 1) root1).card ≤
        johnsonListBound (ctx.rcAt 1).cert.n (ctx.rcAt 1).cert.d (ctx.rcAt 1).cert.thrLo := by
      unfold dbRound1JohnsonList dbRoundJohnsonList; rw [← hdom1]; exact singleJohnsonList_card_le hJ1 _
    have hDeg1 : ∀ P ∈ dbRound1JohnsonList D ctx.pAct (ctx.rcAt 1) root1,
        P.natDegree < (ctx.rcAt 1).cert.d := fun P hP => by
      have hdP := (mem_singleJohnsonList.mp hP).1
      by_cases h0 : P = 0
      · subst h0; simp; rw [hctx.dEq 1 h1lt]; exact Nat.two_pow_pos _
      · rw [Polynomial.degree_eq_natDegree h0] at hdP; exact_mod_cast hdP
    have hOod : FractionLE (fun z0 : Fp5Model =>
          ∃ P₁ ∈ dbRound1JohnsonList D ctx.pAct (ctx.rcAt 1) root1,
            ∃ P₂ ∈ dbRound1JohnsonList D ctx.pAct (ctx.rcAt 1) root1,
              P₁ ≠ P₂ ∧ P₁.eval z0 = P₂.eval z0)
        ((7 / 8 : ℝ) / (2 : ℝ) ^ 259) := by
      refine (whir_ood_list_unique _ hDeg1).mono_right ?_
      refine le_trans ?_ ((ctx.rcAt 1).ood_err_le_259 (hctx.oodShiftOk259 1 h1lt))
      gcongr
    have hP2Zero : ∀ _ : Fp5Model, FractionLE (fun _ : Fp5Model => False) 0 :=
      fun _ => ⟨∅, by rw [Finset.card_empty, Nat.cast_zero, zero_mul], fun _ h => h.elim⟩
    have h2 := fractionLE_whirQromY_abs_twoExt5 hOod hP2Zero
    refine (h2.mono_left fun y hy => ?_).mono_right ?_
    · rcases hy with ⟨r1, hr1, hhit⟩
      have heq : r1 = root1 := Option.some.inj (hr1.symm.trans hd0); subst heq
      exact (xofHit2_iff_match _ _ _).mp hhit
    · have hpos : (0 : ℝ) ≤ 20 / (2 : ℝ) ^ 288 :=
        div_nonneg (by norm_num) (pow_nonneg (by norm_num) _)
      rw [add_zero]
      exact (le_add_of_nonneg_right hpos).trans err_seven_eighths_plus_xof10_288_259

theorem fractionLE_whirInterSc1BadAtGen {ctx : WhirQromGenCtx} (hctx : ctx.OK)
    {k : ℕ} (hk : k < ctx.numRounds) {mOut : ℕ}
    (entryOf : (WhirQromX → Option WhirQromY) → Digest64 → Option (RoundEntryState (mOut + 3)))
    (D : WhirQromX → Option WhirQromY) (stPrev : Digest64) (pend : ByteArray) :
    FractionLE (fun y : WhirQromY => whirInterSc1BadAtGen ctx k entryOf D stPrev pend y)
      ((15 / 16 : ℝ) / (2 : ℝ) ^ 259) := by
  by_cases hex : ∃ dSc entry c0 c2,
      decodeDigest64 pend = some dSc ∧ entryOf D stPrev = some entry ∧
      dbPreimageSc D dSc = some (c0, c2)
  · obtain ⟨dSc, entry, c0, c2, hd0, he, hs⟩ := hex
    have hJk : (cosetDom0 (ctx.logDomAt k) (ctx.logLeavesAt k)).card * ((ctx.rcAt k).cert.d - 1) <
        (ctx.rcAt k).cert.thrLo ^ 2 := by rw [hctx.domAt_card hk]; exact (hctx.rcQromOk k hk).2.1
    have hLk : (dbRoundJohnsonList D ctx.pAct k (ctx.rcAt k) entry.root).card ≤
        johnsonListBound (ctx.rcAt k).cert.n (ctx.rcAt k).cert.d (ctx.rcAt k).cert.thrLo := by
      unfold dbRoundJohnsonList; rw [← hctx.domAt_card hk]; exact singleJohnsonList_card_le hJk _
    have hD1 : (cosetDom1 (ctx.logDomAt k) (ctx.logLeavesAt k)).card = (ctx.rcAt k).cert.n / 2 ^ 1 := by
      rw [cosetDom1_card (hctx.domEq k hk) (hctx.domLe32 k hk), hctx.nEq k hk, hctx.domEq k hk, pow_one]
    have hf := fractionLE_subFold_and_sc_259 (ctx.rcAt k) 1 (hctx.sub1Ok259 k hk) _ hD1
      (evenWord (dbExtractRoundWord D ctx.pAct k entry.root) (cosetRep1 (ctx.logDomAt k) (ctx.logLeavesAt k)))
      (oddWord (dbExtractRoundWord D ctx.pAct k entry.root) (cosetRep1 (ctx.logDomAt k) (ctx.logLeavesAt k)))
      _ hLk (fun P => polyTable (mOut + 3) P) entry.wt entry.claim
      (GoldilocksExt5.toModel c0) (GoldilocksExt5.toModel c2)
    refine ((fractionLE_whirQromY_abs_ext5 hf).mono_left fun y hy => ?_).mono_right
      err_seven_eighths_plus_xof5_259
    rcases hy with ⟨dSc', e', c0', c2', hd', he', hs', hhit⟩
    have hde : dSc' = dSc := Option.some.inj (hd'.symm.trans hd0); subst hde
    have hee : e' = entry := Option.some.inj (he'.symm.trans he); subst hee
    rcases Prod.mk.inj (Option.some.inj (hs'.symm.trans hs)) with ⟨rfl, rfl⟩
    exact (xofHit1_iff_match _ _).mp hhit
  · exact fractionLE_false_whir_259.mono_left fun y ⟨dSc, entry, c0, c2, hd0, he, hs, _⟩ =>
      hex ⟨dSc, entry, c0, c2, hd0, he, hs⟩

theorem fractionLE_whirInterSc2BadAtGen {ctx : WhirQromGenCtx} (hctx : ctx.OK)
    {k : ℕ} (hk : k < ctx.numRounds) {mOut : ℕ}
    (entryOf : (WhirQromX → Option WhirQromY) → Digest64 → Option (RoundEntryState (mOut + 3)))
    (rBase : UInt64) (D : WhirQromX → Option WhirQromY) (stPrev : Digest64) (pend : ByteArray) :
    FractionLE (fun y : WhirQromY => whirInterSc2BadAtGen ctx k entryOf rBase D stPrev pend y)
      ((15 / 16 : ℝ) / (2 : ℝ) ^ 259) := by
  by_cases hex : ∃ dSc s1 c0 c2,
      decodeDigest64 pend = some dSc ∧ dbInterSc1 entryOf rBase D stPrev = some s1 ∧
      dbPreimageSc D dSc = some (c0, c2)
  · obtain ⟨dSc, s1, c0, c2, hd0, hs1, hs⟩ := hex
    have hJk : (cosetDom0 (ctx.logDomAt k) (ctx.logLeavesAt k)).card * ((ctx.rcAt k).cert.d - 1) <
        (ctx.rcAt k).cert.thrLo ^ 2 := by rw [hctx.domAt_card hk]; exact (hctx.rcQromOk k hk).2.1
    have hLk : (dbRoundJohnsonList D ctx.pAct k (ctx.rcAt k) s1.entry.root).card ≤
        johnsonListBound (ctx.rcAt k).cert.n (ctx.rcAt k).cert.d (ctx.rcAt k).cert.thrLo := by
      unfold dbRoundJohnsonList; rw [← hctx.domAt_card hk]; exact singleJohnsonList_card_le hJk _
    have hD2 : (cosetDom2 (ctx.logDomAt k) (ctx.logLeavesAt k)).card = (ctx.rcAt k).cert.n / 2 ^ 2 := by
      rw [cosetDom2_card (hctx.domEq k hk) (hctx.domLe32 k hk), hctx.nEq k hk, hctx.domEq k hk]; rfl
    let w₁ := foldWordStep (GoldilocksExt5.toModel s1.α0)
      (dbExtractRoundWord D ctx.pAct k s1.entry.root)
      (cosetRep1 (ctx.logDomAt k) (ctx.logLeavesAt k))
    have hf := fractionLE_subFold_and_sc_259 (ctx.rcAt k) 2 (hctx.sub2Ok259 k hk) _ hD2
      (evenWord w₁ (cosetRep2 (ctx.logDomAt k) (ctx.logLeavesAt k)))
      (oddWord w₁ (cosetRep2 (ctx.logDomAt k) (ctx.logLeavesAt k)))
      _ hLk (fun P => foldFirst (GoldilocksExt5.toModel s1.α0) (polyTable (mOut + 3) P))
      s1.wt1 s1.claim1 (GoldilocksExt5.toModel c0) (GoldilocksExt5.toModel c2)
    refine ((fractionLE_whirQromY_abs_ext5 hf).mono_left fun y hy => ?_).mono_right
      err_seven_eighths_plus_xof5_259
    rcases hy with ⟨dSc', s1', c0', c2', hd', hs1', hs', hhit⟩
    have hde : dSc' = dSc := Option.some.inj (hd'.symm.trans hd0); subst hde
    have hs1e : s1' = s1 := Option.some.inj (hs1'.symm.trans hs1); subst hs1e
    rcases Prod.mk.inj (Option.some.inj (hs'.symm.trans hs)) with ⟨rfl, rfl⟩
    exact (xofHit1_iff_match _ _).mp hhit
  · exact fractionLE_false_whir_259.mono_left fun y ⟨dSc, s1, c0, c2, hd0, hs1, hs, _⟩ =>
      hex ⟨dSc, s1, c0, c2, hd0, hs1, hs⟩

theorem fractionLE_whirInterSc3BadAtGen {ctx : WhirQromGenCtx} (hctx : ctx.OK)
    {k : ℕ} (hk : k < ctx.numRounds) {mOut : ℕ}
    (entryOf : (WhirQromX → Option WhirQromY) → Digest64 → Option (RoundEntryState (mOut + 3)))
    (rBase : UInt64) (D : WhirQromX → Option WhirQromY) (stPrev : Digest64) (pend : ByteArray) :
    FractionLE (fun y : WhirQromY => whirInterSc3BadAtGen ctx k entryOf rBase D stPrev pend y)
      ((15 / 16 : ℝ) / (2 : ℝ) ^ 259) := by
  by_cases hex : ∃ dSc s2 c0 c2,
      decodeDigest64 pend = some dSc ∧ dbInterSc2 entryOf rBase D stPrev = some s2 ∧
      dbPreimageSc D dSc = some (c0, c2)
  · obtain ⟨dSc, s2, c0, c2, hd0, hs2, hs⟩ := hex
    have hJk : (cosetDom0 (ctx.logDomAt k) (ctx.logLeavesAt k)).card * ((ctx.rcAt k).cert.d - 1) <
        (ctx.rcAt k).cert.thrLo ^ 2 := by rw [hctx.domAt_card hk]; exact (hctx.rcQromOk k hk).2.1
    have hLk : (dbRoundJohnsonList D ctx.pAct k (ctx.rcAt k) s2.s1.entry.root).card ≤
        johnsonListBound (ctx.rcAt k).cert.n (ctx.rcAt k).cert.d (ctx.rcAt k).cert.thrLo := by
      unfold dbRoundJohnsonList; rw [← hctx.domAt_card hk]; exact singleJohnsonList_card_le hJk _
    have hD3 : (cosetDom3 (ctx.logDomAt k) (ctx.logLeavesAt k)).card = (ctx.rcAt k).cert.n / 2 ^ 3 := by
      rw [cosetDom3_card (hctx.domEq k hk) (hctx.domLe32 k hk), hctx.nEq k hk, hctx.domEq k hk]; rfl
    let w₂ := foldWordStep (GoldilocksExt5.toModel s2.α1)
      (foldWordStep (GoldilocksExt5.toModel s2.s1.α0)
        (dbExtractRoundWord D ctx.pAct k s2.s1.entry.root)
        (cosetRep1 (ctx.logDomAt k) (ctx.logLeavesAt k)))
      (cosetRep2 (ctx.logDomAt k) (ctx.logLeavesAt k))
    have hf := fractionLE_subFold_and_sc_259 (ctx.rcAt k) 3 (hctx.sub3Ok259 k hk) _ hD3
      (evenWord w₂ (cosetRep3 (ctx.logDomAt k) (ctx.logLeavesAt k)))
      (oddWord w₂ (cosetRep3 (ctx.logDomAt k) (ctx.logLeavesAt k)))
      _ hLk
      (fun P => foldFirst (GoldilocksExt5.toModel s2.α1)
        (foldFirst (GoldilocksExt5.toModel s2.s1.α0) (polyTable (mOut + 3) P)))
      s2.wt2 s2.claim2 (GoldilocksExt5.toModel c0) (GoldilocksExt5.toModel c2)
    refine ((fractionLE_whirQromY_abs_ext5 hf).mono_left fun y hy => ?_).mono_right
      err_seven_eighths_plus_xof5_259
    rcases hy with ⟨dSc', s2', c0', c2', hd', hs2', hs', hhit⟩
    have hde : dSc' = dSc := Option.some.inj (hd'.symm.trans hd0); subst hde
    have hs2e : s2' = s2 := Option.some.inj (hs2'.symm.trans hs2); subst hs2e
    rcases Prod.mk.inj (Option.some.inj (hs'.symm.trans hs)) with ⟨rfl, rfl⟩
    exact (xofHit1_iff_match _ _).mp hhit
  · exact fractionLE_false_whir_259.mono_left fun y ⟨dSc, s2, c0, c2, hd0, hs2, hs, _⟩ =>
      hex ⟨dSc, s2, c0, c2, hd0, hs2, hs⟩

theorem fractionLE_whirInterOodBadAtGen {ctx : WhirQromGenCtx} (hctx : ctx.OK)
    {kNext : ℕ} (hkN : kNext < ctx.numRounds)
    (D : WhirQromX → Option WhirQromY) (pend : ByteArray) :
    FractionLE (fun y : WhirQromY => whirInterOodBadAtGen ctx kNext D pend y)
      ((15 / 16 : ℝ) / (2 : ℝ) ^ 259) := by
  rcases Option.eq_none_or_eq_some (decodeDigest64 pend) with hd0 | ⟨nr, hd0⟩
  · exact fractionLE_false_whir_259.mono_left fun y ⟨r1, h1, _⟩ => by rw [hd0] at h1; cases h1
  · have hJk : (cosetDom0 (ctx.logDomAt kNext) (ctx.logLeavesAt kNext)).card *
        ((ctx.rcAt kNext).cert.d - 1) < (ctx.rcAt kNext).cert.thrLo ^ 2 := by
      rw [hctx.domAt_card hkN]; exact (hctx.rcQromOk kNext hkN).2.1
    have hLkCard : (dbRoundJohnsonList D ctx.pAct kNext (ctx.rcAt kNext) nr).card ≤
        johnsonListBound (ctx.rcAt kNext).cert.n (ctx.rcAt kNext).cert.d (ctx.rcAt kNext).cert.thrLo := by
      unfold dbRoundJohnsonList; rw [← hctx.domAt_card hkN]; exact singleJohnsonList_card_le hJk _
    have hDeg : ∀ P ∈ dbRoundJohnsonList D ctx.pAct kNext (ctx.rcAt kNext) nr,
        P.natDegree < (ctx.rcAt kNext).cert.d := fun P hP => by
      have hdP := (mem_singleJohnsonList.mp hP).1
      by_cases h0 : P = 0
      · subst h0; simp; rw [hctx.dEq kNext hkN]; exact Nat.two_pow_pos _
      · rw [Polynomial.degree_eq_natDegree h0] at hdP; exact_mod_cast hdP
    have hOod : FractionLE (fun z0 : Fp5Model =>
          ∃ P₁ ∈ dbRoundJohnsonList D ctx.pAct kNext (ctx.rcAt kNext) nr,
            ∃ P₂ ∈ dbRoundJohnsonList D ctx.pAct kNext (ctx.rcAt kNext) nr,
              P₁ ≠ P₂ ∧ P₁.eval z0 = P₂.eval z0)
        ((7 / 8 : ℝ) / (2 : ℝ) ^ 259) := by
      refine (whir_ood_list_unique _ hDeg).mono_right ?_
      refine le_trans ?_ ((ctx.rcAt kNext).ood_err_le_259 (hctx.oodShiftOk259 kNext hkN))
      gcongr
    have hP2Zero : ∀ _ : Fp5Model, FractionLE (fun _ : Fp5Model => False) 0 :=
      fun _ => ⟨∅, by rw [Finset.card_empty, Nat.cast_zero, zero_mul], fun _ h => h.elim⟩
    have h2 := fractionLE_whirQromY_abs_twoExt5 hOod hP2Zero
    refine (h2.mono_left fun y hy => ?_).mono_right ?_
    · rcases hy with ⟨nr', hnr', hhit⟩
      have heq : nr' = nr := Option.some.inj (hnr'.symm.trans hd0); subst heq
      exact (xofHit2_iff_match _ _ _).mp hhit
    · have hpos : (0 : ℝ) ≤ 20 / (2 : ℝ) ^ 288 :=
        div_nonneg (by norm_num) (pow_nonneg (by norm_num) _)
      rw [add_zero]
      exact (le_add_of_nonneg_right hpos).trans err_seven_eighths_plus_xof10_288_259

theorem fractionLE_whirInterPowBadAtGen {ctx : WhirQromGenCtx} (hctx : ctx.OK)
    {k kNext : ℕ} (hk : k < ctx.numRounds) (hkN : kNext < ctx.numRounds) {mOut : ℕ}
    (entryOf : (WhirQromX → Option WhirQromY) → Digest64 → Option (RoundEntryState (mOut + 3)))
    (rBase : UInt64) (D : WhirQromX → Option WhirQromY) (stPrev : Digest64) :
    FractionLE (fun y : WhirQromY => whirInterPowBadAtGen ctx k kNext entryOf rBase D stPrev y)
      ((15 / 16 : ℝ) / (2 : ℝ) ^ 259) := by
  have hlog : ctx.logLeavesAt k < 64 := by
    have := hctx.domEq k hk; have := hctx.domLe32 k hk; omega
  rcases Option.eq_none_or_eq_some (dbInterOodVal entryOf rBase D stPrev) with hs5 | ⟨s5, hs5⟩
  · exact fractionLE_false_whir_259.mono_left fun y ⟨_, _, _, h5, _⟩ => by rw [hs5] at h5; cases h5
  · have hJkN : (cosetDom0 (ctx.logDomAt kNext) (ctx.logLeavesAt kNext)).card *
        ((ctx.rcAt kNext).cert.d - 1) < (ctx.rcAt kNext).cert.thrLo ^ 2 := by
      rw [hctx.domAt_card hkN]; exact (hctx.rcQromOk kNext hkN).2.1
    have hLCard : (dbRoundJohnsonList D ctx.pAct kNext (ctx.rcAt kNext) s5.s4.nextRoot).card ≤
        johnsonListBound (ctx.rcAt kNext).cert.n (ctx.rcAt kNext).cert.d (ctx.rcAt kNext).cert.thrLo := by
      unfold dbRoundJohnsonList; rw [← hctx.domAt_card hkN]; exact singleJohnsonList_card_le hJkN _
    have hq200 : (ctx.rcAt k).numQueries + 3 ≤ 200 := by have := hctx.qBound k hk; omega
    have hSh := fun pref : Fin (ctx.rcAt k).numQueries → UInt64 =>
      fractionLE_shiftBatchBad_259 hq200 (ctx.rcAt kNext) (hctx.oodShiftOk259 kNext hkN) _ hLCard
        s5.s4.s3.wt3 s5.s4.s3.claim3
        (GoldilocksExt5.toModel s5.s4.oodPt0) (GoldilocksExt5.toModel s5.oodVal0)
        (GoldilocksExt5.toModel s5.s4.oodPt1) (GoldilocksExt5.toModel s5.oodVal1)
        (fun j => cosetDom3Pt (ctx.logDomAt k) (ctx.logLeavesAt k)
          ⟨maskQueryWord (ctx.logLeavesAt k) (pref j), maskQueryWord_lt hlog _⟩)
        (fun j => foldWordStep (GoldilocksExt5.toModel s5.s4.s3.α2)
          (foldWordStep (GoldilocksExt5.toModel s5.s4.s3.s2.α1)
            (foldWordStep (GoldilocksExt5.toModel s5.s4.s3.s2.s1.α0)
              (dbExtractRoundWord D ctx.pAct k s5.s4.s3.s2.s1.entry.root)
              (cosetRep1 (ctx.logDomAt k) (ctx.logLeavesAt k)))
            (cosetRep2 (ctx.logDomAt k) (ctx.logLeavesAt k)))
          (cosetRep3 (ctx.logDomAt k) (ctx.logLeavesAt k))
          (cosetDom3Pt (ctx.logDomAt k) (ctx.logLeavesAt k)
            ⟨maskQueryWord (ctx.logLeavesAt k) (pref j), maskQueryWord_lt hlog _⟩))
    have hAll := fractionLE_whirQromY_powQueryAndShift (hctx.qpowPos k hk) (hctx.qpowLt k hk) hlog
      (hctx.qBound k hk) (interBadQuerySetGen ctx k kNext D s5) _ hSh
    refine (hAll.mono_left fun y hy => ?_).mono_right ?_
    · rcases hy with ⟨_, _, s5', hs5', hbad⟩
      have heq : s5' = s5 := Option.some.inj (hs5'.symm.trans hs5); subst heq
      exact hbad.imp_right fun hh => (xofHitAt_iff_match _ _ _).mp hh
    · have hB8 : 8 * (interBadQuerySetGen ctx k kNext D s5).card ≤ (ctx.rcAt k).cert.thrHi := by
        have hlt := interBadQuerySetGen_card_lt ctx k kNext D s5 (hctx.rcQromOk k hk).1.thrLo_pos
        have hle := (WhirCert.thrLo_le (hctx.rcQromOk k hk).1).trans (WhirCert.thr_le (hctx.rcQromOk k hk).1)
        omega
      have hratio : ((interBadQuerySetGen ctx k kNext D s5).card : ℝ) / ((2 ^ ctx.logLeavesAt k : ℕ) : ℝ) ≤
          ((ctx.rcAt k).cert.thrHi : ℝ) / ((ctx.rcAt k).cert.n : ℝ) := by
        have hnk : ((ctx.rcAt k).cert.n : ℝ) = 8 * ((2 ^ ctx.logLeavesAt k : ℕ) : ℝ) := by
          rw [hctx.nEq k hk, hctx.domEq k hk, pow_add]; push_cast; ring
        rw [hnk]
        have hpos : (0 : ℝ) < ((2 ^ ctx.logLeavesAt k : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.two_pow_pos _)
        rw [div_le_div_iff₀ hpos (by positivity)]
        have hB8r : (8 : ℝ) * ((interBadQuerySetGen ctx k kNext D s5).card : ℝ) ≤
            ((ctx.rcAt k).cert.thrHi : ℝ) := by exact_mod_cast hB8
        nlinarith
      have hqpow : (1 / (2 : ℝ) ^ (ctx.rcAt k).qpow) *
          (((interBadQuerySetGen ctx k kNext D s5).card : ℝ) / ((2 ^ ctx.logLeavesAt k : ℕ) : ℝ)) ^
            (ctx.rcAt k).numQueries ≤ (7 / 8 : ℝ) / (2 : ℝ) ^ 259 := by
        have hpow := pow_le_pow_left₀ (by positivity) hratio (ctx.rcAt k).numQueries
        have h1pow : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ (ctx.rcAt k).qpow :=
          div_nonneg zero_le_one (pow_nonneg (by norm_num) _)
        calc (1 / (2 : ℝ) ^ (ctx.rcAt k).qpow) *
              (((interBadQuerySetGen ctx k kNext D s5).card : ℝ) / ((2 ^ ctx.logLeavesAt k : ℕ) : ℝ)) ^
                (ctx.rcAt k).numQueries
            ≤ (1 / (2 : ℝ) ^ (ctx.rcAt k).qpow) *
                (((ctx.rcAt k).cert.thrHi : ℝ) / ((ctx.rcAt k).cert.n : ℝ)) ^ (ctx.rcAt k).numQueries :=
              mul_le_mul_of_nonneg_left hpow h1pow
          _ = (((ctx.rcAt k).cert.thrHi : ℝ) / ((ctx.rcAt k).cert.n : ℝ)) ^ (ctx.rcAt k).numQueries /
                (2 : ℝ) ^ (ctx.rcAt k).qpow := by rw [one_div, inv_mul_eq_div]
          _ ≤ (7 / 8 : ℝ) / (2 : ℝ) ^ 259 := (ctx.rcAt k).query_err_le_259 (hctx.rcQromOk k hk)
      have h2pow : ((2 ^ ctx.logLeavesAt k : ℕ) : ℝ) = (2 : ℝ) ^ ctx.logLeavesAt k := by push_cast; rfl
      rw [h2pow] at hqpow
      have h12 :
          (1 / (2 : ℝ) ^ (ctx.rcAt k).qpow) *
            (((interBadQuerySetGen ctx k kNext D s5).card : ℝ) / (2 : ℝ) ^ ctx.logLeavesAt k) ^
              (ctx.rcAt k).numQueries +
            ((1 / 32 : ℝ) / (2 : ℝ) ^ 259 + 5 / (2 : ℝ) ^ 384) ≤
          (7 / 8 : ℝ) / (2 : ℝ) ^ 259 + ((1 / 32 : ℝ) / (2 : ℝ) ^ 259 + 5 / (2 : ℝ) ^ 384) := by
        generalize (2 : ℝ) ^ 259 = A at hqpow ⊢; generalize (2 : ℝ) ^ 384 = B; linarith
      exact h12.trans err_seven_eighths_plus_shift_xof5_259

end Cryptix.CertiWHIR.Qrom

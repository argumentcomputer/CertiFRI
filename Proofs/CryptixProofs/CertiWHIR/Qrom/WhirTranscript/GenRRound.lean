import CryptixProofs.CertiWHIR.Qrom.WhirTranscript.GenInterShared

/-!
# Generalized `R`-Round Causal Transcript Extraction & 128-bit Bound (`R ∈ {4, 5, 6}`)

Generalized Round-0..R causal extractors, per-round bad predicates, fresh-insert causal invariance,
`FractionLE ≤ (15 / 16) / 2 ^ 259` bounds, unconditional 128-bit PQ QROM soundness
`whir_qrom_gen_db_bound_128_arith`, and generalized causal DB lookup constructors.
-/

namespace Cryptix.CertiWHIR.Qrom

open Polynomial Finset Cryptix.CertiFRI Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.P3
  Cryptix.CertiFRI.P3.V7 Cryptix.CertiFRI.P3.GoldilocksExt5 Cryptix.CertiFRI.Qrom
  Cryptix.CertiWHIR Cryptix.CertiWHIR.Multilinear Cryptix.CertiWHIR.WhirMCA
  Cryptix.CertiWHIR.Exec.Refines
open scoped BigOperators

noncomputable def R1State.batchedClaimGen (ctx : WhirQromGenCtx) (r1 : R1State) : Fp5Model :=
  let bt := ∑ c : Fin 20, ctx.targets c * (GoldilocksExt5.toModel r1.batchGamma) ^ c.val
  match r1.zookRhoOpt, r1.maskTargetOpt with
  | some ρ, some mt => bt + GoldilocksExt5.toModel mt * GoldilocksExt5.toModel ρ
  | _, _ => bt

noncomputable def R2State.claim0Gen (ctx : WhirQromGenCtx) (r2 : R2State) : Fp5Model :=
  r2.r1.batchedClaimGen ctx +
  GoldilocksExt5.toModel r2.combRand * GoldilocksExt5.toModel r2.ood0Val0 +
  (GoldilocksExt5.toModel r2.combRand) ^ 2 * GoldilocksExt5.toModel r2.ood0Val1

noncomputable def R3State.claim1Gen (ctx : WhirQromGenCtx) (r3 : R3State) : Fp5Model :=
  (proverScPoly (r3.r2.claim0Gen ctx) (GoldilocksExt5.toModel r3.c0_0)
    (GoldilocksExt5.toModel r3.c2_0)).eval (GoldilocksExt5.toModel r3.α0)

noncomputable def R4State.claim2Gen (ctx : WhirQromGenCtx) (r4 : R4State) : Fp5Model :=
  (proverScPoly (r4.r3.claim1Gen ctx) (GoldilocksExt5.toModel r4.c0_1)
    (GoldilocksExt5.toModel r4.c2_1)).eval (GoldilocksExt5.toModel r4.α1)

noncomputable def R5State.claim3Gen (ctx : WhirQromGenCtx) (r5 : R5State) : Fp5Model :=
  (proverScPoly (r5.r4.claim2Gen ctx) (GoldilocksExt5.toModel r5.c0_2)
    (GoldilocksExt5.toModel r5.c2_2)).eval (GoldilocksExt5.toModel r5.α2)

noncomputable def dbRound0WordGen (ctx : WhirQromGenCtx) (D : WhirQromX → Option WhirQromY)
    (r1 : R1State) (x : Fp5Model) : Fp5Model :=
  match ctx.p.mode with
  | .transparent =>
    ∑ c : Fin 20, (GoldilocksExt5.toModel r1.batchGamma) ^ c.val *
      dbExtractTransCols D ctx.p r1.root0 c x
  | .zk =>
    let ρ := match r1.zookRhoOpt with | some z => GoldilocksExt5.toModel z | none => 0
    (∑ c : Fin 20, (GoldilocksExt5.toModel r1.batchGamma) ^ c.val *
      dbExtractZkCols D ctx.p r1.root0 c x) +
    ρ * dbExtractZkMaskCol D ctx.p r1.root0 x

theorem dbRound0WordGen_update_of_not_touched {ctx : WhirQromGenCtx}
    {D : WhirQromX → Option WhirQromY} {xNew : WhirQromX} {u : WhirQromY} {r1 : R1State}
    (hNoCol : ¬ DbHasCollision whirObs D) (hxNone : D xNew = none)
    (hu : u 0 ∉ dbTouchedDigests D) (hroot : r1.root0 ∈ dbMentionedDigests D) :
    dbRound0WordGen ctx (Function.update D xNew (some u)) r1 = dbRound0WordGen ctx D r1 := by
  have htr : dbExtractTransCols (Function.update D xNew (some u)) ctx.p r1.root0 =
      dbExtractTransCols D ctx.p r1.root0 := by
    funext c; exact dbExtractBaseCol_update_of_not_touched hNoCol hxNone hu hroot _ _ _ _ _
  have hzk : dbExtractZkCols (Function.update D xNew (some u)) ctx.p r1.root0 =
      dbExtractZkCols D ctx.p r1.root0 := by
    funext c; exact dbExtractBaseCol_update_of_not_touched hNoCol hxNone hu hroot _ _ _ _ _
  have hmk : dbExtractZkMaskCol (Function.update D xNew (some u)) ctx.p r1.root0 =
      dbExtractZkMaskCol D ctx.p r1.root0 :=
    dbExtractZkMaskCol_update_of_not_touched hNoCol hxNone hu hroot
  funext x; unfold dbRound0WordGen; rw [htr, hzk, hmk]

noncomputable def dbR1OfStGen (ctx : WhirQromGenCtx) (D : WhirQromX → Option WhirQromY)
    (st1 : Digest64) : Option R1State :=
  (dbAbsorbInfo D st1).bind fun info =>
    if info.1 == 1 then
      let ws := xofWords fun i : Fin 24 => info.2.2.2 i.succ
      match ctx.p.mode with
      | .transparent =>
        (decodeDigest64 info.2.2.1).bind fun root0 =>
          (xofScanThreeExt5 ws 0).map fun res =>
            ⟨root0, none, none, res.2.1, res.2.2.1, res.2.2.2⟩
      | .zk =>
        (decodeDigest64Pair info.2.2.1).bind fun pair =>
          (dbPreimageExt5 D .whirSumcheck pair.2).bind fun maskTarget =>
            (xofScanFourExt5 ws 0).map fun res =>
              ⟨pair.1, some maskTarget, some res.2.1, res.2.2.1, res.2.2.2.1, res.2.2.2.2⟩
    else none

noncomputable def dbR2OfStGen (ctx : WhirQromGenCtx) (D : WhirQromX → Option WhirQromY)
    (st2 : Digest64) : Option R2State :=
  (dbAbsorbInfo D st2).bind fun info =>
    if info.1 == 2 then
      (decodeDigest64Pair info.2.2.1).bind fun pair =>
        (dbR1OfStGen ctx D info.2.1).bind fun r1 =>
          (dbPreimageExt5 D .whirOod pair.1).bind fun v0 =>
            (dbPreimageExt5 D .whirOod pair.2).bind fun v1 =>
              let ws := xofWords fun i : Fin 24 => info.2.2.2 i.succ
              (xofScanExt5 ws 0).map fun res => ⟨r1, v0, v1, res.2⟩
    else none

noncomputable def dbR3OfStGen (ctx : WhirQromGenCtx) (D : WhirQromX → Option WhirQromY)
    (st3 : Digest64) : Option R3State :=
  (dbAbsorbInfo D st3).bind fun info =>
    if info.1 == 3 then
      (decodeDigest64 info.2.2.1).bind fun dSc =>
        (dbR2OfStGen ctx D info.2.1).bind fun r2 =>
          (dbPreimageSc D dSc).bind fun sc =>
            let ws := xofWords fun i : Fin 24 => info.2.2.2 i.succ
            (xofScanExt5 ws 0).map fun res => ⟨r2, sc.1, sc.2, res.2⟩
    else none

noncomputable def dbR4OfStGen (ctx : WhirQromGenCtx) (D : WhirQromX → Option WhirQromY)
    (st4 : Digest64) : Option R4State :=
  (dbAbsorbInfo D st4).bind fun info =>
    if info.1 == 4 then
      (decodeDigest64 info.2.2.1).bind fun dSc =>
        (dbR3OfStGen ctx D info.2.1).bind fun r3 =>
          (dbPreimageSc D dSc).bind fun sc =>
            let ws := xofWords fun i : Fin 24 => info.2.2.2 i.succ
            (xofScanExt5 ws 0).map fun res => ⟨r3, sc.1, sc.2, res.2⟩
    else none

noncomputable def dbR5OfStGen (ctx : WhirQromGenCtx) (D : WhirQromX → Option WhirQromY)
    (st5 : Digest64) : Option R5State :=
  (dbAbsorbInfo D st5).bind fun info =>
    if info.1 == 5 then
      (decodeDigest64 info.2.2.1).bind fun dSc =>
        (dbR4OfStGen ctx D info.2.1).bind fun r4 =>
          (dbPreimageSc D dSc).bind fun sc =>
            let ws := xofWords fun i : Fin 24 => info.2.2.2 i.succ
            (xofScanExt5 ws 0).map fun res => ⟨r4, sc.1, sc.2, res.2⟩
    else none

noncomputable def dbR6OfStGen (ctx : WhirQromGenCtx) (D : WhirQromX → Option WhirQromY)
    (st6 : Digest64) : Option R6State :=
  (dbAbsorbInfo D st6).bind fun info =>
    if info.1 == 6 then
      (decodeDigest64 info.2.2.1).bind fun root1 =>
        (dbR5OfStGen ctx D info.2.1).bind fun r5 =>
          let ws := xofWords fun i : Fin 24 => info.2.2.2 i.succ
          (xofScanTwoExt5 ws 0).map fun res => ⟨r5, root1, res.2.1, res.2.2⟩
    else none

noncomputable def dbR7OfStGen (ctx : WhirQromGenCtx) (D : WhirQromX → Option WhirQromY)
    (st7 : Digest64) : Option R7State :=
  (dbAbsorbInfo D st7).bind fun info =>
    if info.1 == 7 then
      (decodeDigest64Pair info.2.2.1).bind fun pair =>
        (dbR6OfStGen ctx D info.2.1).bind fun r6 =>
          (dbPreimageExt5 D .whirOod pair.1).bind fun v0 =>
            (dbPreimageExt5 D .whirOod pair.2).map fun v1 => ⟨r6, v0, v1⟩
    else none

theorem dbR1OfStGen_root0_mem {ctx : WhirQromGenCtx} {D : WhirQromX → Option WhirQromY}
    {st1 : Digest64} {r1 : R1State} (h : dbR1OfStGen ctx D st1 = some r1) :
    r1.root0 ∈ dbMentionedDigests D := by
  unfold dbR1OfStGen at h
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨r, stP, pend, y⟩, hinfo, h⟩; split_ifs at h
  have hmem := dbAbsorbInfo_mem_mentioned hinfo
  cases hm : ctx.p.mode <;> simp only [hm] at h
  · rcases Option.bind_eq_some_iff.mp h with ⟨root0, hd, h⟩
    rcases Option.map_eq_some_iff.mp h with ⟨_, _, rfl⟩; exact hmem.2.1 root0 hd
  · rcases Option.bind_eq_some_iff.mp h with ⟨⟨root0, dMask⟩, hd, h⟩
    rcases Option.bind_eq_some_iff.mp h with ⟨_, _, h⟩
    rcases Option.map_eq_some_iff.mp h with ⟨_, _, rfl⟩; exact (hmem.2.2 root0 dMask hd).1

theorem dbR2OfStGen_root0_mem {ctx : WhirQromGenCtx} {D : WhirQromX → Option WhirQromY}
    {st2 : Digest64} {r2 : R2State} (h : dbR2OfStGen ctx D st2 = some r2) :
    r2.r1.root0 ∈ dbMentionedDigests D := by
  unfold dbR2OfStGen at h
  rcases Option.bind_eq_some_iff.mp h with ⟨_, _, h⟩; split_ifs at h
  rcases Option.bind_eq_some_iff.mp h with ⟨_, _, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨r1, hr1, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨_, _, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨_, _, h⟩
  rcases Option.map_eq_some_iff.mp h with ⟨_, _, rfl⟩; exact dbR1OfStGen_root0_mem hr1

theorem dbR3OfStGen_root0_mem {ctx : WhirQromGenCtx} {D : WhirQromX → Option WhirQromY}
    {st3 : Digest64} {r3 : R3State} (h : dbR3OfStGen ctx D st3 = some r3) :
    r3.r2.r1.root0 ∈ dbMentionedDigests D := by
  unfold dbR3OfStGen at h
  rcases Option.bind_eq_some_iff.mp h with ⟨_, _, h⟩; split_ifs at h
  rcases Option.bind_eq_some_iff.mp h with ⟨_, _, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨r2, hr2, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨_, _, h⟩
  rcases Option.map_eq_some_iff.mp h with ⟨_, _, rfl⟩; exact dbR2OfStGen_root0_mem hr2

theorem dbR4OfStGen_root0_mem {ctx : WhirQromGenCtx} {D : WhirQromX → Option WhirQromY}
    {st4 : Digest64} {r4 : R4State} (h : dbR4OfStGen ctx D st4 = some r4) :
    r4.r3.r2.r1.root0 ∈ dbMentionedDigests D := by
  unfold dbR4OfStGen at h
  rcases Option.bind_eq_some_iff.mp h with ⟨_, _, h⟩; split_ifs at h
  rcases Option.bind_eq_some_iff.mp h with ⟨_, _, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨r3, hr3, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨_, _, h⟩
  rcases Option.map_eq_some_iff.mp h with ⟨_, _, rfl⟩; exact dbR3OfStGen_root0_mem hr3

theorem dbR5OfStGen_root0_mem {ctx : WhirQromGenCtx} {D : WhirQromX → Option WhirQromY}
    {st5 : Digest64} {r5 : R5State} (h : dbR5OfStGen ctx D st5 = some r5) :
    r5.r4.r3.r2.r1.root0 ∈ dbMentionedDigests D := by
  unfold dbR5OfStGen at h
  rcases Option.bind_eq_some_iff.mp h with ⟨_, _, h⟩; split_ifs at h
  rcases Option.bind_eq_some_iff.mp h with ⟨_, _, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨r4, hr4, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨_, _, h⟩
  rcases Option.map_eq_some_iff.mp h with ⟨_, _, rfl⟩; exact dbR4OfStGen_root0_mem hr4

theorem dbR6OfStGen_roots_mem {ctx : WhirQromGenCtx} {D : WhirQromX → Option WhirQromY}
    {st6 : Digest64} {r6 : R6State} (h : dbR6OfStGen ctx D st6 = some r6) :
    r6.r5.r4.r3.r2.r1.root0 ∈ dbMentionedDigests D ∧ r6.root1 ∈ dbMentionedDigests D := by
  unfold dbR6OfStGen at h
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨r, stP, pend, y⟩, hinfo, h⟩; split_ifs at h
  rcases Option.bind_eq_some_iff.mp h with ⟨root1, hd, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨r5, hr5, h⟩
  rcases Option.map_eq_some_iff.mp h with ⟨_, _, rfl⟩
  exact ⟨dbR5OfStGen_root0_mem hr5, (dbAbsorbInfo_mem_mentioned hinfo).2.1 root1 hd⟩

theorem dbR7OfStGen_roots_mem {ctx : WhirQromGenCtx} {D : WhirQromX → Option WhirQromY}
    {st7 : Digest64} {r7 : R7State} (h : dbR7OfStGen ctx D st7 = some r7) :
    r7.r6.r5.r4.r3.r2.r1.root0 ∈ dbMentionedDigests D ∧ r7.r6.root1 ∈ dbMentionedDigests D := by
  unfold dbR7OfStGen at h
  rcases Option.bind_eq_some_iff.mp h with ⟨_, _, h⟩; split_ifs at h
  rcases Option.bind_eq_some_iff.mp h with ⟨_, _, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨r6, hr6, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨_, _, h⟩
  rcases Option.map_eq_some_iff.mp h with ⟨_, _, rfl⟩; exact dbR6OfStGen_roots_mem hr6

theorem dbR1OfStGen_update_of_not_touched {ctx : WhirQromGenCtx} {D : WhirQromX → Option WhirQromY}
    {xNew : WhirQromX} {u : WhirQromY} {st1 : Digest64}
    (hNoCol : ¬ DbHasCollision whirObs D) (hxNone : D xNew = none)
    (hu : u 0 ∉ dbTouchedDigests D) (hne : u 0 ≠ st1) :
    dbR1OfStGen ctx (Function.update D xNew (some u)) st1 = dbR1OfStGen ctx D st1 := by
  unfold dbR1OfStGen
  rw [dbAbsorbInfo_update_of_ne hNoCol hxNone hne]
  rcases Option.eq_none_or_eq_some (dbAbsorbInfo D st1) with hi | ⟨info, hi⟩
  · rw [hi, Option.bind_none, Option.bind_none]
  · rw [hi, Option.bind_some, Option.bind_some]
    by_cases hr : (info.1 == 1) = true
    · simp only [hr, ↓reduceIte]
      cases ctx.p.mode
      · rfl
      · dsimp only
        rcases Option.eq_none_or_eq_some (decodeDigest64Pair info.2.2.1) with hp | ⟨pair, hp⟩
        · rw [hp, Option.bind_none, Option.bind_none]
        · rw [hp, Option.bind_some, Option.bind_some]
          have hd := (dbAbsorbInfo_mem_mentioned hi).2.2 pair.1 pair.2 hp
          have hne2 : u 0 ≠ pair.2 := fun h => hu (mem_dbTouched_of_mentioned (h ▸ hd.2))
          rw [dbPreimageExt5_update_of_ne hNoCol hxNone hne2]
    · simp [hr]

theorem dbR2OfStGen_update_of_not_touched {ctx : WhirQromGenCtx} {D : WhirQromX → Option WhirQromY}
    {xNew : WhirQromX} {u : WhirQromY} {st2 : Digest64}
    (hNoCol : ¬ DbHasCollision whirObs D) (hxNone : D xNew = none)
    (hu : u 0 ∉ dbTouchedDigests D) (hne : u 0 ≠ st2) :
    dbR2OfStGen ctx (Function.update D xNew (some u)) st2 = dbR2OfStGen ctx D st2 := by
  unfold dbR2OfStGen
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
        rw [dbR1OfStGen_update_of_not_touched hNoCol hxNone hu hneSt]
        rcases Option.eq_none_or_eq_some (dbR1OfStGen ctx D info.2.1) with hr1 | ⟨r1, hr1⟩
        · rw [hr1, Option.bind_none, Option.bind_none]
        · rw [hr1, Option.bind_some, Option.bind_some,
            dbPreimageExt5_update_of_ne hNoCol hxNone hne1]
          rcases Option.eq_none_or_eq_some (dbPreimageExt5 D .whirOod pair.1) with hv0 | ⟨v0, hv0⟩
          · rw [hv0, Option.bind_none, Option.bind_none]
          · rw [hv0, Option.bind_some, Option.bind_some,
              dbPreimageExt5_update_of_ne hNoCol hxNone hne2]
    · simp [hr]

theorem dbR3OfStGen_update_of_not_touched {ctx : WhirQromGenCtx} {D : WhirQromX → Option WhirQromY}
    {xNew : WhirQromX} {u : WhirQromY} {st3 : Digest64}
    (hNoCol : ¬ DbHasCollision whirObs D) (hxNone : D xNew = none)
    (hu : u 0 ∉ dbTouchedDigests D) (hne : u 0 ≠ st3) :
    dbR3OfStGen ctx (Function.update D xNew (some u)) st3 = dbR3OfStGen ctx D st3 := by
  unfold dbR3OfStGen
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
        rw [dbR2OfStGen_update_of_not_touched hNoCol hxNone hu hneSt]
        rcases Option.eq_none_or_eq_some (dbR2OfStGen ctx D info.2.1) with hr2 | ⟨r2, hr2⟩
        · rw [hr2, Option.bind_none, Option.bind_none]
        · rw [hr2, Option.bind_some, Option.bind_some, dbPreimageSc_update_of_ne hNoCol hxNone hneD]
    · simp [hr]

theorem dbR4OfStGen_update_of_not_touched {ctx : WhirQromGenCtx} {D : WhirQromX → Option WhirQromY}
    {xNew : WhirQromX} {u : WhirQromY} {st4 : Digest64}
    (hNoCol : ¬ DbHasCollision whirObs D) (hxNone : D xNew = none)
    (hu : u 0 ∉ dbTouchedDigests D) (hne : u 0 ≠ st4) :
    dbR4OfStGen ctx (Function.update D xNew (some u)) st4 = dbR4OfStGen ctx D st4 := by
  unfold dbR4OfStGen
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
        rw [dbR3OfStGen_update_of_not_touched hNoCol hxNone hu hneSt]
        rcases Option.eq_none_or_eq_some (dbR3OfStGen ctx D info.2.1) with hr3 | ⟨r3, hr3⟩
        · rw [hr3, Option.bind_none, Option.bind_none]
        · rw [hr3, Option.bind_some, Option.bind_some, dbPreimageSc_update_of_ne hNoCol hxNone hneD]
    · simp [hr]

theorem dbR5OfStGen_update_of_not_touched {ctx : WhirQromGenCtx} {D : WhirQromX → Option WhirQromY}
    {xNew : WhirQromX} {u : WhirQromY} {st5 : Digest64}
    (hNoCol : ¬ DbHasCollision whirObs D) (hxNone : D xNew = none)
    (hu : u 0 ∉ dbTouchedDigests D) (hne : u 0 ≠ st5) :
    dbR5OfStGen ctx (Function.update D xNew (some u)) st5 = dbR5OfStGen ctx D st5 := by
  unfold dbR5OfStGen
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
        rw [dbR4OfStGen_update_of_not_touched hNoCol hxNone hu hneSt]
        rcases Option.eq_none_or_eq_some (dbR4OfStGen ctx D info.2.1) with hr4 | ⟨r4, hr4⟩
        · rw [hr4, Option.bind_none, Option.bind_none]
        · rw [hr4, Option.bind_some, Option.bind_some, dbPreimageSc_update_of_ne hNoCol hxNone hneD]
    · simp [hr]

theorem dbR6OfStGen_update_of_not_touched {ctx : WhirQromGenCtx} {D : WhirQromX → Option WhirQromY}
    {xNew : WhirQromX} {u : WhirQromY} {st6 : Digest64}
    (hNoCol : ¬ DbHasCollision whirObs D) (hxNone : D xNew = none)
    (hu : u 0 ∉ dbTouchedDigests D) (hne : u 0 ≠ st6) :
    dbR6OfStGen ctx (Function.update D xNew (some u)) st6 = dbR6OfStGen ctx D st6 := by
  unfold dbR6OfStGen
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
        rw [dbR5OfStGen_update_of_not_touched hNoCol hxNone hu hneSt]
    · simp [hr]

theorem dbR7OfStGen_update_of_not_touched {ctx : WhirQromGenCtx} {D : WhirQromX → Option WhirQromY}
    {xNew : WhirQromX} {u : WhirQromY} {st7 : Digest64}
    (hNoCol : ¬ DbHasCollision whirObs D) (hxNone : D xNew = none)
    (hu : u 0 ∉ dbTouchedDigests D) (hne : u 0 ≠ st7) :
    dbR7OfStGen ctx (Function.update D xNew (some u)) st7 = dbR7OfStGen ctx D st7 := by
  unfold dbR7OfStGen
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
        rw [dbR6OfStGen_update_of_not_touched hNoCol hxNone hu hneSt]
        rcases Option.eq_none_or_eq_some (dbR6OfStGen ctx D info.2.1) with hr6 | ⟨r6, hr6⟩
        · rw [hr6, Option.bind_none, Option.bind_none]
        · rw [hr6, Option.bind_some, Option.bind_some,
            dbPreimageExt5_update_of_ne hNoCol hxNone hne1]
          rcases Option.eq_none_or_eq_some (dbPreimageExt5 D .whirOod pair.1) with hv0 | ⟨v0, hv0⟩
          · rw [hv0, Option.bind_none, Option.bind_none]
          · rw [hv0, Option.bind_some, Option.bind_some,
              dbPreimageExt5_update_of_ne hNoCol hxNone hne2]
    · simp [hr]

/-- Generalized Round-1 entry state extracted from `st8` (`r = 8`). -/
noncomputable def dbR8EntryGen (ctx : WhirQromGenCtx) (D : WhirQromX → Option WhirQromY)
    (st8 : Digest64) : Option (RoundEntryState ctx.m1) :=
  if hm : 1 ≤ ctx.numRounds then
    if hlog : ctx.logLeaves0 < 64 then
      if hq : (ctx.rcAt 0).numQueries + 60 ≤ 192 then
        (dbAbsorbInfo D st8).bind fun info =>
          if info.1 == 8 then
            (decodeDigest64 info.2.2.1).bind fun dPow =>
              (dbR7OfStGen ctx D info.2.1).bind fun r7 =>
                (dbPowInfo D dPow).bind fun pinfo =>
                  let ws := xofWords fun i : Fin 24 => pinfo.2.2 i.succ
                  (xofScanExt5 ws (ctx.rcAt 0).numQueries).map fun res =>
                    let srM := GoldilocksExt5.toModel res.2
                    let w₀ := dbRound0WordGen ctx D r7.r6.r5.r4.r3.r2.r1
                    let α0M := GoldilocksExt5.toModel r7.r6.r5.r4.r3.α0
                    let α1M := GoldilocksExt5.toModel r7.r6.r5.r4.α1
                    let α2M := GoldilocksExt5.toModel r7.r6.r5.α2
                    let w₁ := foldWordStep α0M w₀ (cosetRep1 ctx.logDom0 ctx.logLeaves0)
                    let w₂ := foldWordStep α1M w₁ (cosetRep2 ctx.logDom0 ctx.logLeaves0)
                    let w₃ := foldWordStep α2M w₂ (cosetRep3 ctx.logDom0 ctx.logLeaves0)
                    let wt0 := whirWeight0 (ctx.evalPt3 hm)
                      (GoldilocksExt5.toModel r7.r6.r5.r4.r3.r2.combRand)
                      (GoldilocksExt5.toModel r7.r6.r5.r4.r3.r2.r1.ood0Pt0)
                      (GoldilocksExt5.toModel r7.r6.r5.r4.r3.r2.r1.ood0Pt1)
                    let wt3 := foldFirst α2M (foldFirst α1M (foldFirst α0M wt0))
                    let qPts : Fin (ctx.rcAt 0).numQueries → Fp5Model := fun j =>
                      cosetDom3Pt ctx.logDom0 ctx.logLeaves0
                        ⟨maskQueryWord ctx.logLeaves0 (ws ⟨j.val, by omega⟩),
                          maskQueryWord_lt hlog _⟩
                    let wtNext := whirWeightShift wt3 srM
                      (GoldilocksExt5.toModel r7.r6.ood1Pt0)
                      (GoldilocksExt5.toModel r7.r6.ood1Pt1) qPts
                    let clNext := r7.r6.r5.claim3Gen ctx +
                      srM * GoldilocksExt5.toModel r7.ood1Val0 +
                      srM ^ 2 * GoldilocksExt5.toModel r7.ood1Val1 +
                      ∑ j : Fin (ctx.rcAt 0).numQueries, srM ^ (3 + j.val) * w₃ (qPts j)
                    ⟨r7.r6.root1, wtNext, clNext⟩
          else none
      else none
    else none
  else none

theorem dbR8EntryGen_root_mem {ctx : WhirQromGenCtx} {D : WhirQromX → Option WhirQromY}
    {st8 : Digest64} {e : RoundEntryState ctx.m1} (h : dbR8EntryGen ctx D st8 = some e) :
    e.root ∈ dbMentionedDigests D := by
  unfold dbR8EntryGen at h; split_ifs at h
  rcases Option.bind_eq_some_iff.mp h with ⟨_, _, h⟩; split_ifs at h
  rcases Option.bind_eq_some_iff.mp h with ⟨_, _, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨r7, hr7, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨_, _, h⟩
  rcases Option.map_eq_some_iff.mp h with ⟨_, _, rfl⟩
  exact (dbR7OfStGen_roots_mem hr7).2

theorem dbR8EntryGen_update_of_not_touched {ctx : WhirQromGenCtx} {D : WhirQromX → Option WhirQromY}
    {xNew : WhirQromX} {u : WhirQromY} {st8 : Digest64}
    (hNoCol : ¬ DbHasCollision whirObs D) (hxNone : D xNew = none)
    (hu : u 0 ∉ dbTouchedDigests D) (hne : u 0 ≠ st8) :
    dbR8EntryGen ctx (Function.update D xNew (some u)) st8 = dbR8EntryGen ctx D st8 := by
  unfold dbR8EntryGen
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
          rw [dbR7OfStGen_update_of_not_touched hNoCol hxNone hu hneSt]
          rcases Option.eq_none_or_eq_some (dbR7OfStGen ctx D info.2.1) with hr7 | ⟨r7, hr7⟩
          · rw [hr7, Option.bind_none, Option.bind_none]
          · rw [hr7, Option.bind_some, Option.bind_some,
              dbPowInfo_update_of_ne hNoCol hxNone hneP]
            rcases Option.eq_none_or_eq_some (dbPowInfo D dPow) with hp | ⟨pinfo, hp⟩
            · rw [hp, Option.bind_none, Option.bind_none]
            · rw [hp, Option.bind_some, Option.bind_some,
                dbRound0WordGen_update_of_not_touched hNoCol hxNone hu (dbR7OfStGen_roots_mem hr7).1]
      · simp [hr]
  · rfl
  · rfl
  · rfl

/-- Single recursive causal entry extractor for ANY round `k ≥ 1` (`st_{6*k + 2}`). -/
noncomputable def dbRoundEntryGen (ctx : WhirQromGenCtx) :
    (k : ℕ) → (WhirQromX → Option WhirQromY) → Digest64 → Option (RoundEntryState (ctx.mAt k))
  | 0, _, _ => none
  | 1, D, st => dbR8EntryGen ctx D st
  | k + 2, D, st =>
    if hk : k + 1 < ctx.numRounds then
      dbInterNextEntryGen ctx (k + 1)
        (fun D' s => (dbRoundEntryGen ctx (k + 1) D' s).map
          (castRoundEntry (WhirQromGenCtx.OK.mAt_step hk)))
        (6 * (k + 1) + 2).toUInt64 D st
    else none

/-- Cast view of `dbRoundEntryGen ctx k` matching `InterSc{1,2,3}State (ctx.mAt (k + 1))`. -/
noncomputable def dbEntryAtGen (ctx : WhirQromGenCtx) (k : ℕ)
    (D : WhirQromX → Option WhirQromY) (st : Digest64) :
    Option (RoundEntryState (ctx.mAt (k + 1) + 3)) :=
  if hk : k < ctx.numRounds then
    (dbRoundEntryGen ctx k D st).map (castRoundEntry (WhirQromGenCtx.OK.mAt_step hk))
  else none

theorem dbRoundEntryGen_root_mem {ctx : WhirQromGenCtx} :
    ∀ (k : ℕ) (D : WhirQromX → Option WhirQromY) (st : Digest64) (e : RoundEntryState (ctx.mAt k)),
      dbRoundEntryGen ctx k D st = some e → e.root ∈ dbMentionedDigests D
  | 0, _, _, _, h => by simp [dbRoundEntryGen] at h
  | 1, _, _, _, h => dbR8EntryGen_root_mem h
  | k + 2, D, st, e, h => by
    unfold dbRoundEntryGen at h
    split_ifs at h with hk
    refine dbInterNextEntryGen_root_mem (ctx := ctx) (k := k + 1) (mOut := ctx.mAt (k + 2))
      (fun D' s e' he' => ?_) h
    rcases Option.map_eq_some_iff.mp he' with ⟨e0, he0, rfl⟩
    rw [castRoundEntry_root]
    exact dbRoundEntryGen_root_mem (k + 1) D' s e0 he0

theorem dbEntryAtGen_root_mem {ctx : WhirQromGenCtx} {k : ℕ}
    {D : WhirQromX → Option WhirQromY} {st : Digest64}
    {e : RoundEntryState (ctx.mAt (k + 1) + 3)} (h : dbEntryAtGen ctx k D st = some e) :
    e.root ∈ dbMentionedDigests D := by
  unfold dbEntryAtGen at h; split_ifs at h with hk
  rcases Option.map_eq_some_iff.mp h with ⟨e0, he0, rfl⟩
  rw [castRoundEntry_root]
  exact dbRoundEntryGen_root_mem k D st e0 he0

theorem dbRoundEntryGen_update_of_not_touched {ctx : WhirQromGenCtx} :
    ∀ (k : ℕ) (D : WhirQromX → Option WhirQromY) (xNew : WhirQromX) (u : WhirQromY) (st : Digest64),
      ¬ DbHasCollision whirObs D → D xNew = none → u 0 ∉ dbTouchedDigests D → u 0 ≠ st →
      dbRoundEntryGen ctx k (Function.update D xNew (some u)) st = dbRoundEntryGen ctx k D st
  | 0, _, _, _, _, _, _, _, _ => rfl
  | 1, _, _, _, _, hNoCol, hxNone, hu, hne =>
    dbR8EntryGen_update_of_not_touched hNoCol hxNone hu hne
  | k + 2, D, xNew, u, st, hNoCol, hxNone, hu, hne => by
    unfold dbRoundEntryGen
    split_ifs with hk
    · refine dbInterNextEntryGen_update_of_not_touched (ctx := ctx) (k := k + 1)
        (mOut := ctx.mAt (k + 2))
        (fun D' s e' he' => by
          rcases Option.map_eq_some_iff.mp he' with ⟨e0, he0, rfl⟩
          rw [castRoundEntry_root]
          exact dbRoundEntryGen_root_mem (k + 1) D' s e0 he0)
        (fun D' xN' u' s' hc hn ht hns => by
          rw [dbRoundEntryGen_update_of_not_touched (k + 1) D' xN' u' s' hc hn ht hns])
        hNoCol hxNone hu hne
    · rfl

theorem dbEntryAtGen_update_of_not_touched {ctx : WhirQromGenCtx} (k : ℕ)
    {D : WhirQromX → Option WhirQromY} {xNew : WhirQromX} {u : WhirQromY} {st : Digest64}
    (hNoCol : ¬ DbHasCollision whirObs D) (hxNone : D xNew = none)
    (hu : u 0 ∉ dbTouchedDigests D) (hne : u 0 ≠ st) :
    dbEntryAtGen ctx k (Function.update D xNew (some u)) st = dbEntryAtGen ctx k D st := by
  unfold dbEntryAtGen
  split_ifs with hk
  · rw [dbRoundEntryGen_update_of_not_touched k D xNew u st hNoCol hxNone hu hne]
  · rfl

noncomputable def dbFinalResGen (ctx : WhirQromGenCtx) (D : WhirQromX → Option WhirQromY)
    (st : Digest64) : Option (FinalResStateGen ctx) :=
  (dbAbsorbInfo D st).bind fun info =>
    if info.1 == (6 * ctx.numRounds).toUInt64 then
      (decodeDigest64 info.2.2.1).bind fun dRes =>
        (dbInterSc3 (dbEntryAtGen ctx (ctx.numRounds - 1))
          (6 * (ctx.numRounds - 1) + 2).toUInt64 D info.2.1).bind fun s3 =>
          (dbPreimageRes D (2 ^ ctx.fln) dRes).map fun res => ⟨s3, res⟩
    else none

theorem dbFinalResGen_root_mem {ctx : WhirQromGenCtx} {D : WhirQromX → Option WhirQromY}
    {st : Digest64} {rFin : FinalResStateGen ctx} (h : dbFinalResGen ctx D st = some rFin) :
    rFin.s3.s2.s1.entry.root ∈ dbMentionedDigests D := by
  unfold dbFinalResGen at h
  rcases Option.bind_eq_some_iff.mp h with ⟨_, _, h⟩; split_ifs at h
  rcases Option.bind_eq_some_iff.mp h with ⟨_, _, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨s3, hs3, h⟩
  rcases Option.map_eq_some_iff.mp h with ⟨_, _, rfl⟩
  exact dbInterSc3_root_mem (fun _ _ _ he => dbEntryAtGen_root_mem he) hs3

theorem dbFinalResGen_update_of_not_touched {ctx : WhirQromGenCtx} {D : WhirQromX → Option WhirQromY}
    {xNew : WhirQromX} {u : WhirQromY} {st : Digest64}
    (hNoCol : ¬ DbHasCollision whirObs D) (hxNone : D xNew = none)
    (hu : u 0 ∉ dbTouchedDigests D) (hne : u 0 ≠ st) :
    dbFinalResGen ctx (Function.update D xNew (some u)) st = dbFinalResGen ctx D st := by
  unfold dbFinalResGen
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
          (fun _ _ _ _ hc hn ht hs => dbEntryAtGen_update_of_not_touched _ hc hn ht hs)
          hNoCol hxNone hu hneSt]
        rcases Option.eq_none_or_eq_some
            (dbInterSc3 (dbEntryAtGen ctx (ctx.numRounds - 1))
              (6 * (ctx.numRounds - 1) + 2).toUInt64 D info.2.1) with hs | ⟨s3, hs⟩
        · rw [hs, Option.bind_none, Option.bind_none]
        · rw [hs, Option.bind_some, Option.bind_some, dbPreimageRes_update_of_ne hNoCol hxNone hneD]
    · rw [ite_eq_right hr, ite_eq_right hr]

noncomputable def dbTermStartGen (ctx : WhirQromGenCtx) (D : WhirQromX → Option WhirQromY)
    (st : Digest64) : Option (TermScState ctx.fln) :=
  if hm : 1 ≤ ctx.numRounds then
    (dbAbsorbInfo D st).bind fun info =>
      if info.1 == (6 * ctx.numRounds + 1).toUInt64 then
        (dbFinalResGen ctx D info.2.1).map fun rFin =>
          have hmeq : ctx.mAt ((ctx.numRounds - 1) + 1) = ctx.fln := by
            unfold WhirQromGenCtx.mAt; omega
          ⟨fun f => rFin.s3.wt3 (f ∘ finCongr hmeq),
           polyTable ctx.fln (polyOfArrayExt5 rFin.residual),
           rFin.s3.claim3⟩
      else none
  else none

theorem dbTermStartGen_update_of_not_touched {ctx : WhirQromGenCtx} {D : WhirQromX → Option WhirQromY}
    {xNew : WhirQromX} {u : WhirQromY} {st : Digest64}
    (hNoCol : ¬ DbHasCollision whirObs D) (hxNone : D xNew = none)
    (hu : u 0 ∉ dbTouchedDigests D) (hne : u 0 ≠ st) :
    dbTermStartGen ctx (Function.update D xNew (some u)) st = dbTermStartGen ctx D st := by
  unfold dbTermStartGen
  split_ifs with hm
  · rw [dbAbsorbInfo_update_of_ne hNoCol hxNone hne]
    rcases Option.eq_none_or_eq_some (dbAbsorbInfo D st) with hi | ⟨info, hi⟩
    · rw [hi, Option.bind_none, Option.bind_none]
    · rw [hi, Option.bind_some, Option.bind_some]
      by_cases hr : (info.1 == (6 * ctx.numRounds + 1).toUInt64) = true
      · simp only [hr, ↓reduceIte]
        have hneSt : u 0 ≠ info.2.1 := fun h =>
          hu (mem_dbTouched_of_mentioned (h ▸ (dbAbsorbInfo_mem_mentioned hi).1))
        rw [dbFinalResGen_update_of_not_touched hNoCol hxNone hu hneSt]
      · rw [ite_eq_right hr, ite_eq_right hr]
  · rfl

noncomputable def dbTermStateGen (ctx : WhirQromGenCtx) (D : WhirQromX → Option WhirQromY) :
    (j : ℕ) → Digest64 → Option (TermScState (ctx.fln - j))
  | 0, st => (dbTermStartGen ctx D st).map (castTermScState (Nat.sub_zero ctx.fln).symm)
  | j + 1, st =>
    if hj : j < ctx.fln then
      (dbAbsorbInfo D st).bind fun info =>
        if info.1 == (6 * ctx.numRounds + 2 + j).toUInt64 then
          (decodeDigest64 info.2.2.1).bind fun dSc =>
            (dbTermStateGen ctx D j info.2.1).bind fun tsPrev =>
              (dbPreimageSc D dSc).bind fun sc =>
                let ws := xofWords fun i : Fin 24 => info.2.2.2 i.succ
                (xofScanExt5 ws 0).map fun res =>
                  termScStepOpt
                    (castTermScState (by omega : ctx.fln - j = (ctx.fln - (j + 1)) + 1) tsPrev)
                    sc.1 sc.2 res.2
        else none
    else none

theorem dbTermStateGen_update_of_not_touched {ctx : WhirQromGenCtx} {D : WhirQromX → Option WhirQromY}
    {xNew : WhirQromX} {u : WhirQromY}
    (hNoCol : ¬ DbHasCollision whirObs D) (hxNone : D xNew = none)
    (hu : u 0 ∉ dbTouchedDigests D) :
    ∀ (j : ℕ) (st : Digest64), u 0 ≠ st →
      dbTermStateGen ctx (Function.update D xNew (some u)) j st = dbTermStateGen ctx D j st
  | 0, st, hne => by
    unfold dbTermStateGen; rw [dbTermStartGen_update_of_not_touched hNoCol hxNone hu hne]
  | j + 1, st, hne => by
    unfold dbTermStateGen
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
            rw [dbTermStateGen_update_of_not_touched hNoCol hxNone hu j info.2.1 hneSt]
            rcases Option.eq_none_or_eq_some (dbTermStateGen ctx D j info.2.1) with ht | ⟨ts, ht⟩
            · rw [ht, Option.bind_none, Option.bind_none]
            · rw [ht, Option.bind_some, Option.bind_some, dbPreimageSc_update_of_ne hNoCol hxNone hneD]
        · rw [ite_eq_right hr, ite_eq_right hr]
    · rfl

/-! ### Generalized Bad-Query Sets & Per-Round Bad Predicates -/

noncomputable def r8BadQuerySetAuxGen (ctx : WhirQromGenCtx) (r7 : R7State)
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

noncomputable def r8BadQuerySetGen (ctx : WhirQromGenCtx) (D : WhirQromX → Option WhirQromY)
    (r7 : R7State) : Finset (Fin (2 ^ ctx.logLeaves0)) :=
  r8BadQuerySetAuxGen ctx r7
    (dbRound1JohnsonList D ctx.pAct (ctx.rcAt 1) r7.r6.root1)
    (dbRound0WordGen ctx D r7.r6.r5.r4.r3.r2.r1)

theorem r8BadQuerySetGen_card_lt (ctx : WhirQromGenCtx) (D : WhirQromX → Option WhirQromY)
    (r7 : R7State) (hthr : 1 ≤ (ctx.rcAt 0).cert.thrLo) :
    8 * (r8BadQuerySetGen ctx D r7).card < (ctx.rcAt 0).cert.thrLo := by
  classical
  unfold r8BadQuerySetGen r8BadQuerySetAuxGen; dsimp only
  split_ifs with h1 h2
  · exact h2
  · rw [Finset.card_empty, Nat.mul_zero]; omega
  · rw [Finset.card_empty, Nat.mul_zero]; omega

noncomputable def whirR1TransBadGen (ctx : WhirQromGenCtx) (D : WhirQromX → Option WhirQromY)
    (pend : ByteArray) (y : WhirQromY) : Prop :=
  ∃ root0, decodeDigest64 pend = some root0 ∧
    let ws := xofWords fun i : Fin 24 => y i.succ
    let D0 := cosetDom0 ctx.logDom0 ctx.logLeaves0
    let uCols := dbExtractTransCols D ctx.p root0
    (xofScanThreeExt5 ws 0 = none ∨
     xofHit1 ws fun γM =>
       colMcaBad D0 (ctx.rcAt 0).cert.d (ctx.rcAt 0).cert.thrLo 20 uCols γM ∨
       colClaimBad D0 (ctx.rcAt 0).cert.d (ctx.rcAt 0).cert.thrLo 20 uCols ctx.evalPt ctx.targets γM)

noncomputable def whirR1ZkBadGen (ctx : WhirQromGenCtx) (D : WhirQromX → Option WhirQromY)
    (pend : ByteArray) (y : WhirQromY) : Prop :=
  ∃ root0 dMask maskTarget,
    decodeDigest64Pair pend = some (root0, dMask) ∧
    dbPreimageExt5 D .whirSumcheck dMask = some maskTarget ∧
    let ws := xofWords fun i : Fin 24 => y i.succ
    let D0 := cosetDom0 ctx.logDom0 ctx.logLeaves0
    let uCols := dbExtractZkCols D ctx.p root0
    let uMask := dbExtractZkMaskCol D ctx.p root0
    let mt := GoldilocksExt5.toModel maskTarget
    (xofScanFourExt5 ws 0 = none ∨
     xofHit2 ws
       (fun ρM =>
         colMcaBad D0 (ctx.rcAt 0).cert.d (ctx.rcAt 0).cert.thrLo 2 ![uCols 0, uMask] ρM ∨
         colClaimBad D0 (ctx.rcAt 0).cert.d (ctx.rcAt 0).cert.thrLo 2 ![uCols 0, uMask] ctx.evalPt
           ![ctx.targets 0, mt] ρM)
       (fun ρM γM =>
         colMcaBad D0 (ctx.rcAt 0).cert.d (ctx.rcAt 0).cert.thrLo 20 (zkShiftCols uCols uMask ρM) γM ∨
         colClaimBad D0 (ctx.rcAt 0).cert.d (ctx.rcAt 0).cert.thrLo 20 (zkShiftCols uCols uMask ρM)
           ctx.evalPt (zkShiftTargets ctx.targets mt ρM) γM))

noncomputable def whirR1BadAtGen (ctx : WhirQromGenCtx) (D : WhirQromX → Option WhirQromY)
    (pend : ByteArray) (y : WhirQromY) : Prop :=
  (ctx.p.mode = .transparent ∧ whirR1TransBadGen ctx D pend y) ∨
  (ctx.p.mode = .zk ∧ whirR1ZkBadGen ctx D pend y)

noncomputable def whirR2BadAtGen (ctx : WhirQromGenCtx) (D : WhirQromX → Option WhirQromY)
    (stPrev : Digest64) (pend : ByteArray) (y : WhirQromY) : Prop :=
  ∃ d0 d1 r1 v0 v1,
    decodeDigest64Pair pend = some (d0, d1) ∧
    dbR1OfStGen ctx D stPrev = some r1 ∧
    dbPreimageExt5 D .whirOod d0 = some v0 ∧
    dbPreimageExt5 D .whirOod d1 = some v1 ∧
    xofHit1 (xofWords fun i : Fin 24 => y i.succ)
      (combRandBad
        (singleJohnsonList (cosetDom0 ctx.logDom0 ctx.logLeaves0)
          (ctx.rcAt 0).cert.d (ctx.rcAt 0).cert.thrLo (dbRound0WordGen ctx D r1))
        ctx.evalPt (r1.batchedClaimGen ctx)
        (GoldilocksExt5.toModel r1.ood0Pt0) (GoldilocksExt5.toModel v0)
        (GoldilocksExt5.toModel r1.ood0Pt1) (GoldilocksExt5.toModel v1))

noncomputable def whirR3BadAtGen (ctx : WhirQromGenCtx) (D : WhirQromX → Option WhirQromY)
    (stPrev : Digest64) (pend : ByteArray) (y : WhirQromY) : Prop :=
  ∃ (hm : 1 ≤ ctx.numRounds) (dSc : Digest64) (r2 : R2State) (c0 c2 : GoldilocksExt5),
    decodeDigest64 pend = some dSc ∧
    dbR2OfStGen ctx D stPrev = some r2 ∧
    dbPreimageSc D dSc = some (c0, c2) ∧
    let w₀ := dbRound0WordGen ctx D r2.r1
    let L₀ := singleJohnsonList (cosetDom0 ctx.logDom0 ctx.logLeaves0)
      (ctx.rcAt 0).cert.d (ctx.rcAt 0).cert.thrLo w₀
    let wt0 := whirWeight0 (ctx.evalPt3 hm) (GoldilocksExt5.toModel r2.combRand)
      (GoldilocksExt5.toModel r2.r1.ood0Pt0) (GoldilocksExt5.toModel r2.r1.ood0Pt1)
    xofHit1 (xofWords fun i : Fin 24 => y i.succ) fun α0M =>
      lineFoldMcaBad (cosetDom1 ctx.logDom0 ctx.logLeaves0)
        ((ctx.rcAt 0).cert.d / 2) (((ctx.rcAt 0).cert.thrLo + 2 ^ 1 - 1) / 2 ^ 1)
        (evenWord w₀ (cosetRep1 ctx.logDom0 ctx.logLeaves0))
        (oddWord w₀ (cosetRep1 ctx.logDom0 ctx.logLeaves0)) α0M ∨
      scStepBad (m := ctx.m1 + 2) L₀ (fun P => polyTable (ctx.m1 + 3) P) wt0
        (r2.claim0Gen ctx) (GoldilocksExt5.toModel c0) (GoldilocksExt5.toModel c2) α0M

noncomputable def whirR4BadAtGen (ctx : WhirQromGenCtx) (D : WhirQromX → Option WhirQromY)
    (stPrev : Digest64) (pend : ByteArray) (y : WhirQromY) : Prop :=
  ∃ (hm : 1 ≤ ctx.numRounds) (dSc : Digest64) (r3 : R3State) (c0 c2 : GoldilocksExt5),
    decodeDigest64 pend = some dSc ∧
    dbR3OfStGen ctx D stPrev = some r3 ∧
    dbPreimageSc D dSc = some (c0, c2) ∧
    let w₀ := dbRound0WordGen ctx D r3.r2.r1
    let α0M := GoldilocksExt5.toModel r3.α0
    let w₁ := foldWordStep α0M w₀ (cosetRep1 ctx.logDom0 ctx.logLeaves0)
    let L₀ := singleJohnsonList (cosetDom0 ctx.logDom0 ctx.logLeaves0)
      (ctx.rcAt 0).cert.d (ctx.rcAt 0).cert.thrLo w₀
    let wt0 := whirWeight0 (ctx.evalPt3 hm) (GoldilocksExt5.toModel r3.r2.combRand)
      (GoldilocksExt5.toModel r3.r2.r1.ood0Pt0) (GoldilocksExt5.toModel r3.r2.r1.ood0Pt1)
    let wt1 := foldFirst α0M wt0
    xofHit1 (xofWords fun i : Fin 24 => y i.succ) fun α1M =>
      lineFoldMcaBad (cosetDom2 ctx.logDom0 ctx.logLeaves0)
        ((ctx.rcAt 0).cert.d / 4) (((ctx.rcAt 0).cert.thrLo + 2 ^ 2 - 1) / 2 ^ 2)
        (evenWord w₁ (cosetRep2 ctx.logDom0 ctx.logLeaves0))
        (oddWord w₁ (cosetRep2 ctx.logDom0 ctx.logLeaves0)) α1M ∨
      scStepBad (m := ctx.m1 + 1) L₀ (fun P => foldFirst α0M (polyTable (ctx.m1 + 3) P)) wt1
        (r3.claim1Gen ctx) (GoldilocksExt5.toModel c0) (GoldilocksExt5.toModel c2) α1M

noncomputable def whirR5BadAtGen (ctx : WhirQromGenCtx) (D : WhirQromX → Option WhirQromY)
    (stPrev : Digest64) (pend : ByteArray) (y : WhirQromY) : Prop :=
  ∃ (hm : 1 ≤ ctx.numRounds) (dSc : Digest64) (r4 : R4State) (c0 c2 : GoldilocksExt5),
    decodeDigest64 pend = some dSc ∧
    dbR4OfStGen ctx D stPrev = some r4 ∧
    dbPreimageSc D dSc = some (c0, c2) ∧
    let w₀ := dbRound0WordGen ctx D r4.r3.r2.r1
    let α0M := GoldilocksExt5.toModel r4.r3.α0
    let α1M := GoldilocksExt5.toModel r4.α1
    let w₁ := foldWordStep α0M w₀ (cosetRep1 ctx.logDom0 ctx.logLeaves0)
    let w₂ := foldWordStep α1M w₁ (cosetRep2 ctx.logDom0 ctx.logLeaves0)
    let L₀ := singleJohnsonList (cosetDom0 ctx.logDom0 ctx.logLeaves0)
      (ctx.rcAt 0).cert.d (ctx.rcAt 0).cert.thrLo w₀
    let wt0 := whirWeight0 (ctx.evalPt3 hm) (GoldilocksExt5.toModel r4.r3.r2.combRand)
      (GoldilocksExt5.toModel r4.r3.r2.r1.ood0Pt0) (GoldilocksExt5.toModel r4.r3.r2.r1.ood0Pt1)
    let wt2 := foldFirst α1M (foldFirst α0M wt0)
    xofHit1 (xofWords fun i : Fin 24 => y i.succ) fun α2M =>
      lineFoldMcaBad (cosetDom3 ctx.logDom0 ctx.logLeaves0)
        ((ctx.rcAt 0).cert.d / 8) (((ctx.rcAt 0).cert.thrLo + 2 ^ 3 - 1) / 2 ^ 3)
        (evenWord w₂ (cosetRep3 ctx.logDom0 ctx.logLeaves0))
        (oddWord w₂ (cosetRep3 ctx.logDom0 ctx.logLeaves0)) α2M ∨
      scStepBad (m := ctx.m1) L₀
        (fun P => foldFirst α1M (foldFirst α0M (polyTable (ctx.m1 + 3) P))) wt2
        (r4.claim2Gen ctx) (GoldilocksExt5.toModel c0) (GoldilocksExt5.toModel c2) α2M

noncomputable def whirPow0BadAtGen (ctx : WhirQromGenCtx) (D : WhirQromX → Option WhirQromY)
    (st7 : Digest64) (y : WhirQromY) : Prop :=
  ∃ (hm : 1 ≤ ctx.numRounds) (hlog : ctx.logLeaves0 < 64) (hq : (ctx.rcAt 0).numQueries + 60 ≤ 192)
    (r7 : R7State),
    dbR7OfStGen ctx D st7 = some r7 ∧
    let ws := xofWords fun i : Fin 24 => y i.succ
    let B := r8BadQuerySetGen ctx D r7
    let L₁ := dbRound1JohnsonList D ctx.pAct (ctx.rcAt 1) r7.r6.root1
    let w₀ := dbRound0WordGen ctx D r7.r6.r5.r4.r3.r2.r1
    let α0M := GoldilocksExt5.toModel r7.r6.r5.r4.r3.α0
    let α1M := GoldilocksExt5.toModel r7.r6.r5.r4.α1
    let α2M := GoldilocksExt5.toModel r7.r6.r5.α2
    let w₁ := foldWordStep α0M w₀ (cosetRep1 ctx.logDom0 ctx.logLeaves0)
    let w₂ := foldWordStep α1M w₁ (cosetRep2 ctx.logDom0 ctx.logLeaves0)
    let w₃ := foldWordStep α2M w₂ (cosetRep3 ctx.logDom0 ctx.logLeaves0)
    let wt0 := whirWeight0 (ctx.evalPt3 hm) (GoldilocksExt5.toModel r7.r6.r5.r4.r3.r2.combRand)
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
       shiftBatchBad L₁ wt3 (r7.r6.r5.claim3Gen ctx)
         (GoldilocksExt5.toModel r7.r6.ood1Pt0) (GoldilocksExt5.toModel r7.ood1Val0)
         (GoldilocksExt5.toModel r7.r6.ood1Pt1) (GoldilocksExt5.toModel r7.ood1Val1)
         qPts qVals srM)

noncomputable def whirFinalPowBadAtGen (ctx : WhirQromGenCtx) (D : WhirQromX → Option WhirQromY)
    (stFin : Digest64) (y : WhirQromY) : Prop :=
  let k := ctx.numRounds - 1
  ∃ (hlog : ctx.logLeavesAt k < 64) (hq : (ctx.rcAt k).numQueries + 60 ≤ 192)
    (rFin : FinalResStateGen ctx),
    dbFinalResGen ctx D stFin = some rFin ∧
    let ws := xofWords fun i : Fin 24 => y i.succ
    let B := finalPowBadQuerySetGen ctx D rFin
    checkPowDigest (ctx.rcAt k).qpow (y 0) = true ∧
    ∀ j : Fin (ctx.rcAt k).numQueries,
      (⟨maskQueryWord (ctx.logLeavesAt k) (ws ⟨j.val, by omega⟩),
        maskQueryWord_lt hlog _⟩ : Fin (2 ^ ctx.logLeavesAt k)) ∈ B

noncomputable def whirTermBadAtGen (ctx : WhirQromGenCtx) (D : WhirQromX → Option WhirQromY)
    (j : ℕ) (stPrev : Digest64) (pend : ByteArray) (y : WhirQromY) : Prop :=
  ∃ (hj : j < ctx.fln) (dSc : Digest64) (tsPrev : TermScState (ctx.fln - j))
    (c0 c2 : GoldilocksExt5),
    decodeDigest64 pend = some dSc ∧
    dbTermStateGen ctx D j stPrev = some tsPrev ∧
    dbPreimageSc D dSc = some (c0, c2) ∧
    let ts := castTermScState (by omega : ctx.fln - j = (ctx.fln - (j + 1)) + 1) tsPrev
    xofHit1 (xofWords fun i : Fin 24 => y i.succ) fun αM =>
      scStepBad (m := ctx.fln - (j + 1)) ({0} : Finset Fp5Model[X]) (fun _ => ts.poly) ts.wt
        ts.claim (GoldilocksExt5.toModel c0) (GoldilocksExt5.toModel c2) αM

/-- Unified PoW dispatcher for ANY `R`-round WHIR ladder (`R ∈ {4, 5, 6}`): 3 pairwise-disjoint
arithmetic branches on `info.1.toNat` (ZERO union-bound loss, ZERO elaboration blowup!). -/
noncomputable def whirPowBadAtGen (ctx : WhirQromGenCtx) (D : WhirQromX → Option WhirQromY)
    (stPrev : Digest64) (y : WhirQromY) : Prop :=
  ∃ info, dbAbsorbInfo D stPrev = some info ∧
    let rn := info.1.toNat
    let R := ctx.numRounds
    (rn = 7 ∧ whirPow0BadAtGen ctx D stPrev y) ∨
    (13 ≤ rn ∧ rn < 6 * R ∧ rn % 6 = 1 ∧
      let k := (rn - 7) / 6
      whirInterPowBadAtGen ctx k (k + 1) (dbEntryAtGen ctx k) (6 * k + 2).toUInt64 D stPrev y) ∨
    (rn = 6 * R ∧ whirFinalPowBadAtGen ctx D stPrev y)

/-- Unified `.whirAbsorb` dispatcher for ANY `R`-round WHIR ladder (`R ∈ {4, 5, 6}`) and
Terminal Sumcheck: 11 pairwise-disjoint arithmetic branches on `r.toNat`! -/
noncomputable def whirAbsorbBadAtGen (ctx : WhirQromGenCtx) (D : WhirQromX → Option WhirQromY)
    (r : UInt64) (stPrev : Digest64) (pend : ByteArray) (y : WhirQromY) : Prop :=
  let rn := r.toNat
  let R := ctx.numRounds
  let k := (rn - 3) / 6
  (rn = 1 ∧ whirR1BadAtGen ctx D pend y) ∨
  (rn = 2 ∧ whirR2BadAtGen ctx D stPrev pend y) ∨
  (rn = 3 ∧ whirR3BadAtGen ctx D stPrev pend y) ∨
  (rn = 4 ∧ whirR4BadAtGen ctx D stPrev pend y) ∨
  (rn = 5 ∧ whirR5BadAtGen ctx D stPrev pend y) ∨
  (rn = 6 ∧ whirR6BadAtGen ctx D pend y) ∨
  (9 ≤ rn ∧ rn < 6 * R ∧ rn % 6 = 3 ∧
    whirInterSc1BadAtGen ctx k (dbEntryAtGen ctx k) D stPrev pend y) ∨
  (9 ≤ rn ∧ rn < 6 * R ∧ rn % 6 = 4 ∧
    whirInterSc2BadAtGen ctx k (dbEntryAtGen ctx k) (6 * k + 2).toUInt64 D stPrev pend y) ∨
  (9 ≤ rn ∧ rn < 6 * R ∧ rn % 6 = 5 ∧
    whirInterSc3BadAtGen ctx k (dbEntryAtGen ctx k) (6 * k + 2).toUInt64 D stPrev pend y) ∨
  (9 ≤ rn ∧ rn ≤ 6 * (R - 1) ∧ rn % 6 = 0 ∧
    whirInterOodBadAtGen ctx (k + 1) D pend y) ∨
  (6 * R + 2 ≤ rn ∧ rn < 6 * R + 2 + ctx.fln ∧
    whirTermBadAtGen ctx D (rn - (6 * R + 2)) stPrev pend y)

noncomputable def whirKeyBadAtGen (ctx : WhirQromGenCtx) (D : WhirQromX → Option WhirQromY)
    (x : WhirQromX) (y : WhirQromY) : Prop :=
  (∃ bb r stPrev pend, x = .hash .whirAbsorb bb ∧
    decodeAbsorbMsg bb.toByteArray = some (r, stPrev, pend) ∧
    whirAbsorbBadAtGen ctx D r stPrev pend y) ∨
  (∃ bb nonce stPrev, x = .hash .whirPow bb ∧
    decodePowMsg bb.toByteArray = some (nonce, stPrev) ∧
    whirPowBadAtGen ctx D stPrev y)

/-- **Generalized `R`-Round Hash-Only QROM Database Bad Event (`WhirDbBadGen ctx D`).** -/
def WhirDbBadGen (ctx : WhirQromGenCtx) (D : WhirQromX → Option WhirQromY) : Prop :=
  DbHasCollision whirObs D ∨ ∃ x y, D x = some y ∧ whirKeyBadAtGen ctx D x y

/-! ### Generalized Causal Invariance Under Fresh Inserts -/

private theorem whirR1BadAtGen_update {ctx : WhirQromGenCtx} {D : WhirQromX → Option WhirQromY}
    {xNew : WhirQromX} {u y : WhirQromY} {pend : ByteArray}
    (hNoCol : ¬ DbHasCollision whirObs D) (hxNone : D xNew = none) (huT : u 0 ∉ dbTouchedDigests D)
    (h1 : ∀ d0, decodeDigest64 pend = some d0 → u 0 ≠ d0)
    (h2 : ∀ d0 d1, decodeDigest64Pair pend = some (d0, d1) → u 0 ≠ d0 ∧ u 0 ≠ d1) :
    whirR1BadAtGen ctx (Function.update D xNew (some u)) pend y ↔ whirR1BadAtGen ctx D pend y := by
  have htr : whirR1TransBadGen ctx (Function.update D xNew (some u)) pend y ↔
      whirR1TransBadGen ctx D pend y := by
    refine exists_congr fun root0 => and_congr_right fun h0 => ?_
    have hcols : dbExtractTransCols (Function.update D xNew (some u)) ctx.p root0 =
        dbExtractTransCols D ctx.p root0 := by
      funext c; exact dbExtractBaseCol_update_of_ne_root hNoCol hxNone huT (h1 root0 h0) _ _ _ _ _
    rw [hcols]
  have hzk : whirR1ZkBadGen ctx (Function.update D xNew (some u)) pend y ↔
      whirR1ZkBadGen ctx D pend y := by
    refine exists_congr fun root0 => exists_congr fun dMask => exists_congr fun mt =>
      and_congr_right fun hp => ?_
    have hne := h2 root0 dMask hp
    have hpre := dbPreimageExt5_update_of_ne (dom := .whirSumcheck) hNoCol hxNone hne.2
    have hcols : dbExtractZkCols (Function.update D xNew (some u)) ctx.p root0 =
        dbExtractZkCols D ctx.p root0 := by
      funext c; exact dbExtractBaseCol_update_of_ne_root hNoCol hxNone huT hne.1 _ _ _ _ _
    have hmsk : dbExtractZkMaskCol (Function.update D xNew (some u)) ctx.p root0 =
        dbExtractZkMaskCol D ctx.p root0 :=
      dbExtractZkMaskCol_update_of_ne_root hNoCol hxNone huT hne.1
    rw [hpre, hcols, hmsk]
  exact or_congr (and_congr_right fun _ => htr) (and_congr_right fun _ => hzk)

private theorem whirR2BadAtGen_update {ctx : WhirQromGenCtx} {D : WhirQromX → Option WhirQromY}
    {xNew : WhirQromX} {u y : WhirQromY} {stPrev : Digest64} {pend : ByteArray}
    (hNoCol : ¬ DbHasCollision whirObs D) (hxNone : D xNew = none) (huT : u 0 ∉ dbTouchedDigests D)
    (hneSt : u 0 ≠ stPrev)
    (h2 : ∀ d0 d1, decodeDigest64Pair pend = some (d0, d1) → u 0 ≠ d0 ∧ u 0 ≠ d1) :
    whirR2BadAtGen ctx (Function.update D xNew (some u)) stPrev pend y ↔
      whirR2BadAtGen ctx D stPrev pend y := by
  refine exists_congr fun d0 => exists_congr fun d1 => exists_congr fun r1 =>
    exists_congr fun v0 => exists_congr fun v1 => and_congr_right fun hp => ?_
  have hne := h2 d0 d1 hp
  rw [dbR1OfStGen_update_of_not_touched hNoCol hxNone huT hneSt,
    dbPreimageExt5_update_of_ne hNoCol hxNone hne.1,
    dbPreimageExt5_update_of_ne hNoCol hxNone hne.2]
  refine and_congr_right fun hr1 => and_congr_right fun _ => and_congr_right fun _ => ?_
  rw [dbRound0WordGen_update_of_not_touched hNoCol hxNone huT (dbR1OfStGen_root0_mem hr1)]

private theorem whirR3BadAtGen_update {ctx : WhirQromGenCtx} {D : WhirQromX → Option WhirQromY}
    {xNew : WhirQromX} {u y : WhirQromY} {stPrev : Digest64} {pend : ByteArray}
    (hNoCol : ¬ DbHasCollision whirObs D) (hxNone : D xNew = none) (huT : u 0 ∉ dbTouchedDigests D)
    (hneSt : u 0 ≠ stPrev) (h1 : ∀ d0, decodeDigest64 pend = some d0 → u 0 ≠ d0) :
    whirR3BadAtGen ctx (Function.update D xNew (some u)) stPrev pend y ↔
      whirR3BadAtGen ctx D stPrev pend y := by
  refine exists_congr fun _ => exists_congr fun dSc => exists_congr fun r2 =>
    exists_congr fun c0 => exists_congr fun c2 => and_congr_right fun hd => ?_
  rw [dbR2OfStGen_update_of_not_touched hNoCol hxNone huT hneSt,
    dbPreimageSc_update_of_ne hNoCol hxNone (h1 dSc hd)]
  refine and_congr_right fun hr2 => and_congr_right fun _ => ?_
  rw [dbRound0WordGen_update_of_not_touched hNoCol hxNone huT (dbR2OfStGen_root0_mem hr2)]

private theorem whirR4BadAtGen_update {ctx : WhirQromGenCtx} {D : WhirQromX → Option WhirQromY}
    {xNew : WhirQromX} {u y : WhirQromY} {stPrev : Digest64} {pend : ByteArray}
    (hNoCol : ¬ DbHasCollision whirObs D) (hxNone : D xNew = none) (huT : u 0 ∉ dbTouchedDigests D)
    (hneSt : u 0 ≠ stPrev) (h1 : ∀ d0, decodeDigest64 pend = some d0 → u 0 ≠ d0) :
    whirR4BadAtGen ctx (Function.update D xNew (some u)) stPrev pend y ↔
      whirR4BadAtGen ctx D stPrev pend y := by
  refine exists_congr fun _ => exists_congr fun dSc => exists_congr fun r3 =>
    exists_congr fun c0 => exists_congr fun c2 => and_congr_right fun hd => ?_
  rw [dbR3OfStGen_update_of_not_touched hNoCol hxNone huT hneSt,
    dbPreimageSc_update_of_ne hNoCol hxNone (h1 dSc hd)]
  refine and_congr_right fun hr3 => and_congr_right fun _ => ?_
  rw [dbRound0WordGen_update_of_not_touched hNoCol hxNone huT (dbR3OfStGen_root0_mem hr3)]

private theorem whirR5BadAtGen_update {ctx : WhirQromGenCtx} {D : WhirQromX → Option WhirQromY}
    {xNew : WhirQromX} {u y : WhirQromY} {stPrev : Digest64} {pend : ByteArray}
    (hNoCol : ¬ DbHasCollision whirObs D) (hxNone : D xNew = none) (huT : u 0 ∉ dbTouchedDigests D)
    (hneSt : u 0 ≠ stPrev) (h1 : ∀ d0, decodeDigest64 pend = some d0 → u 0 ≠ d0) :
    whirR5BadAtGen ctx (Function.update D xNew (some u)) stPrev pend y ↔
      whirR5BadAtGen ctx D stPrev pend y := by
  refine exists_congr fun _ => exists_congr fun dSc => exists_congr fun r4 =>
    exists_congr fun c0 => exists_congr fun c2 => and_congr_right fun hd => ?_
  rw [dbR4OfStGen_update_of_not_touched hNoCol hxNone huT hneSt,
    dbPreimageSc_update_of_ne hNoCol hxNone (h1 dSc hd)]
  refine and_congr_right fun hr4 => and_congr_right fun _ => ?_
  rw [dbRound0WordGen_update_of_not_touched hNoCol hxNone huT (dbR4OfStGen_root0_mem hr4)]

private theorem whirPow0BadAtGen_update {ctx : WhirQromGenCtx} {D : WhirQromX → Option WhirQromY}
    {xNew : WhirQromX} {u y : WhirQromY} {st7 : Digest64}
    (hNoCol : ¬ DbHasCollision whirObs D) (hxNone : D xNew = none) (huT : u 0 ∉ dbTouchedDigests D)
    (hneSt : u 0 ≠ st7) :
    whirPow0BadAtGen ctx (Function.update D xNew (some u)) st7 y ↔
      whirPow0BadAtGen ctx D st7 y := by
  refine exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    exists_congr fun r7 => ?_
  rw [dbR7OfStGen_update_of_not_touched hNoCol hxNone huT hneSt]
  refine and_congr_right fun h7 => ?_
  have hroots := dbR7OfStGen_roots_mem h7
  have hL1 := dbRound1JohnsonList_update_of_not_touched (pAct := ctx.pAct) (rc1 := ctx.rcAt 1)
    hNoCol hxNone huT hroots.2
  have hw0 := dbRound0WordGen_update_of_not_touched (ctx := ctx) hNoCol hxNone huT hroots.1
  have hB : r8BadQuerySetGen ctx (Function.update D xNew (some u)) r7 = r8BadQuerySetGen ctx D r7 := by
    unfold r8BadQuerySetGen; rw [hL1, hw0]
  rw [hB, hL1, hw0]

private theorem whirFinalPowBadAtGen_update {ctx : WhirQromGenCtx} {D : WhirQromX → Option WhirQromY}
    {xNew : WhirQromX} {u y : WhirQromY} {stFin : Digest64}
    (hNoCol : ¬ DbHasCollision whirObs D) (hxNone : D xNew = none) (huT : u 0 ∉ dbTouchedDigests D)
    (hneSt : u 0 ≠ stFin) :
    whirFinalPowBadAtGen ctx (Function.update D xNew (some u)) stFin y ↔
      whirFinalPowBadAtGen ctx D stFin y := by
  refine exists_congr fun _ => exists_congr fun _ => exists_congr fun rFin => ?_
  rw [dbFinalResGen_update_of_not_touched hNoCol hxNone huT hneSt]
  refine and_congr_right fun hFin => ?_
  have hr := dbFinalResGen_root_mem hFin
  have hB : finalPowBadQuerySetGen ctx (Function.update D xNew (some u)) rFin =
      finalPowBadQuerySetGen ctx D rFin := by
    unfold finalPowBadQuerySetGen
    rw [dbExtractRoundWord_update_of_not_touched hNoCol hxNone huT hr]
  rw [hB]

private theorem whirTermBadAtGen_update {ctx : WhirQromGenCtx} {D : WhirQromX → Option WhirQromY}
    {xNew : WhirQromX} {u y : WhirQromY} {j : ℕ} {stPrev : Digest64} {pend : ByteArray}
    (hNoCol : ¬ DbHasCollision whirObs D) (hxNone : D xNew = none) (huT : u 0 ∉ dbTouchedDigests D)
    (hneSt : u 0 ≠ stPrev) (h1 : ∀ d0, decodeDigest64 pend = some d0 → u 0 ≠ d0) :
    whirTermBadAtGen ctx (Function.update D xNew (some u)) j stPrev pend y ↔
      whirTermBadAtGen ctx D j stPrev pend y := by
  refine exists_congr fun _ => exists_congr fun dSc => exists_congr fun ts =>
    exists_congr fun c0 => exists_congr fun c2 => and_congr_right fun hd => ?_
  rw [dbTermStateGen_update_of_not_touched hNoCol hxNone huT j stPrev hneSt,
    dbPreimageSc_update_of_ne hNoCol hxNone (h1 dSc hd)]

private theorem whirPowBadAtGen_update {ctx : WhirQromGenCtx} {D : WhirQromX → Option WhirQromY}
    {xNew : WhirQromX} {u y : WhirQromY} {stPrev : Digest64}
    (hNoCol : ¬ DbHasCollision whirObs D) (hxNone : D xNew = none) (huT : u 0 ∉ dbTouchedDigests D)
    (hneSt : u 0 ≠ stPrev) :
    whirPowBadAtGen ctx (Function.update D xNew (some u)) stPrev y ↔
      whirPowBadAtGen ctx D stPrev y := by
  refine exists_congr fun info => ?_
  rw [dbAbsorbInfo_update_of_ne hNoCol hxNone hneSt]
  refine and_congr_right fun _ =>
    or_congr (and_congr_right fun _ => whirPow0BadAtGen_update hNoCol hxNone huT hneSt) <|
    or_congr (and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
      whirInterPowBadAtGen_update (ctx := ctx)
        (k := (info.1.toNat - 7) / 6) (kNext := (info.1.toNat - 7) / 6 + 1)
        (mOut := ctx.mAt ((info.1.toNat - 7) / 6 + 1))
        (entryOf := dbEntryAtGen ctx ((info.1.toNat - 7) / 6))
        (rBase := (6 * ((info.1.toNat - 7) / 6) + 2).toUInt64)
        (fun _ _ _ he => dbEntryAtGen_root_mem he)
        (fun _ _ _ _ hc hn ht hs => dbEntryAtGen_update_of_not_touched _ hc hn ht hs)
        hNoCol hxNone huT hneSt) <|
    and_congr_right fun _ => whirFinalPowBadAtGen_update hNoCol hxNone huT hneSt

/-- **Exact Causal Invariance of `whirKeyBadAtGen` across ALL `R` rounds (`R ∈ {4, 5, 6}`)
and Terminal Sumcheck!** -/
theorem whirKeyBadAtGen_update_of_not_touched {ctx : WhirQromGenCtx}
    {D : WhirQromX → Option WhirQromY} {xNew x : WhirQromX} {u y : WhirQromY}
    (hNoCol : ¬ DbHasCollision whirObs D) (hxNone : D xNew = none)
    (huT : u 0 ∉ dbTouchedDigests D) (huX : u 0 ∉ keyRefDigests x) :
    whirKeyBadAtGen ctx (Function.update D xNew (some u)) x y ↔ whirKeyBadAtGen ctx D x y := by
  refine or_congr ?_ ?_
  · refine exists_congr fun bb => exists_congr fun r => exists_congr fun stPrev =>
      exists_congr fun pend => and_congr_right fun hx => and_congr_right fun hd => ?_
    subst hx
    have href := whirKeyRef_absorb_mem hd
    have hneSt : u 0 ≠ stPrev := fun h => huX (h ▸ href.1)
    have h1 : ∀ d0, decodeDigest64 pend = some d0 → u 0 ≠ d0 :=
      fun d0 h0 h => huX (h ▸ href.2.1 d0 h0)
    have h2 : ∀ d0 d1, decodeDigest64Pair pend = some (d0, d1) → u 0 ≠ d0 ∧ u 0 ≠ d1 :=
      fun d0 d1 hp => ⟨fun h => huX (h ▸ (href.2.2 d0 d1 hp).1),
        fun h => huX (h ▸ (href.2.2 d0 d1 hp).2)⟩
    exact
      or_congr (and_congr_right fun _ => whirR1BadAtGen_update hNoCol hxNone huT h1 h2) <|
      or_congr (and_congr_right fun _ => whirR2BadAtGen_update hNoCol hxNone huT hneSt h2) <|
      or_congr (and_congr_right fun _ => whirR3BadAtGen_update hNoCol hxNone huT hneSt h1) <|
      or_congr (and_congr_right fun _ => whirR4BadAtGen_update hNoCol hxNone huT hneSt h1) <|
      or_congr (and_congr_right fun _ => whirR5BadAtGen_update hNoCol hxNone huT hneSt h1) <|
      or_congr (and_congr_right fun _ => whirR6BadAtGen_update hNoCol hxNone huT h1) <|
      or_congr (and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
        whirInterSc1BadAtGen_update (ctx := ctx) (k := (r.toNat - 3) / 6)
          (mOut := ctx.mAt ((r.toNat - 3) / 6 + 1))
          (entryOf := dbEntryAtGen ctx ((r.toNat - 3) / 6))
          (fun _ _ _ he => dbEntryAtGen_root_mem he)
          (fun _ _ _ _ hc hn ht hs => dbEntryAtGen_update_of_not_touched _ hc hn ht hs)
          hNoCol hxNone huT hneSt h1) <|
      or_congr (and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
        whirInterSc2BadAtGen_update (ctx := ctx) (k := (r.toNat - 3) / 6)
          (mOut := ctx.mAt ((r.toNat - 3) / 6 + 1))
          (entryOf := dbEntryAtGen ctx ((r.toNat - 3) / 6))
          (rBase := (6 * ((r.toNat - 3) / 6) + 2).toUInt64)
          (fun _ _ _ he => dbEntryAtGen_root_mem he)
          (fun _ _ _ _ hc hn ht hs => dbEntryAtGen_update_of_not_touched _ hc hn ht hs)
          hNoCol hxNone huT hneSt h1) <|
      or_congr (and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
        whirInterSc3BadAtGen_update (ctx := ctx) (k := (r.toNat - 3) / 6)
          (mOut := ctx.mAt ((r.toNat - 3) / 6 + 1))
          (entryOf := dbEntryAtGen ctx ((r.toNat - 3) / 6))
          (rBase := (6 * ((r.toNat - 3) / 6) + 2).toUInt64)
          (fun _ _ _ he => dbEntryAtGen_root_mem he)
          (fun _ _ _ _ hc hn ht hs => dbEntryAtGen_update_of_not_touched _ hc hn ht hs)
          hNoCol hxNone huT hneSt h1) <|
      or_congr (and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
        whirInterOodBadAtGen_update hNoCol hxNone huT h1) <|
      and_congr_right fun _ => and_congr_right fun _ =>
        whirTermBadAtGen_update hNoCol hxNone huT hneSt h1
  · refine exists_congr fun bb => exists_congr fun nonce => exists_congr fun stPrev =>
      and_congr_right fun hx => and_congr_right fun hd => ?_
    subst hx
    exact whirPowBadAtGen_update hNoCol hxNone huT (fun h => huX (h ▸ whirKeyRef_pow_mem hd))

/-! ### Generalized Per-Round `FractionLE ≤ (15 / 16) / 2 ^ 259` Lemmas -/

private theorem fractionLE_whirR1BadAtGen {ctx : WhirQromGenCtx} (hctx : ctx.OK)
    (D : WhirQromX → Option WhirQromY) (pend : ByteArray) :
    FractionLE (fun y : WhirQromY => whirR1BadAtGen ctx D pend y) ((15 / 16 : ℝ) / (2 : ℝ) ^ 259) := by
  have h0lt : 0 < ctx.numRounds := by have := hctx.numRoundsGe2; omega
  have hdom0 : (cosetDom0 ctx.logDom0 ctx.logLeaves0).card = (ctx.rcAt 0).cert.n :=
    hctx.domAt_card h0lt
  cases hmMode : ctx.p.mode
  · have htr : FractionLE (fun y => whirR1TransBadGen ctx D pend y) ((15 / 16 : ℝ) / (2 : ℝ) ^ 259) := by
      rcases Option.eq_none_or_eq_some (decodeDigest64 pend) with h0 | ⟨root0, h0⟩
      · exact fractionLE_false_whir_259.mono_left fun y ⟨r0, hr0, _⟩ => by rw [h0] at hr0; cases hr0
      · have hcol := fractionLE_colMcaBad_or_claim_259 (ctx.rcAt 0) hctx.step0Ok259.1 20
          (cosetDom0 ctx.logDom0 ctx.logLeaves0) hdom0
          (dbExtractTransCols D ctx.p root0) ctx.evalPt ctx.targets
        have hle78 : ((((ctx.rcAt 0).colMcaNum 20 +
            (20 - 1) * johnsonListBound (ctx.rcAt 0).cert.n (ctx.rcAt 0).cert.d (ctx.rcAt 0).cert.thrLo : ℕ) : ℝ) /
            (Fintype.card Fp5Model : ℝ)) ≤ (7 / 8 : ℝ) / (2 : ℝ) ^ 259 := by
          refine le_trans ?_ ((ctx.rcAt 0).step0_err_le_259 hctx.step0Ok259); gcongr <;> omega
        have h1 := fractionLE_whirQromY_abs_ext5 (hcol.mono_right hle78)
        have h2 := fractionLE_whirQromY_abs_threeExt5_none
        refine ((h2.or h1).mono_left fun y hy => ?_).mono_right ?_
        · rcases hy with ⟨r0, hr0, hbad⟩
          have heq : r0 = root0 := Option.some.inj (hr0.symm.trans h0); subst heq
          exact hbad.imp_right fun hh => (xofHit1_iff_match _ _).mp hh
        · have h5le10 : (5 : ℝ) / (2 : ℝ) ^ 384 ≤ 10 / (2 : ℝ) ^ 384 :=
            div_le_div_of_nonneg_right (by norm_num) (pow_nonneg (by norm_num) _)
          have h12 : (20 : ℝ) / (2 : ℝ) ^ 288 + ((7 / 8 : ℝ) / (2 : ℝ) ^ 259 + 5 / (2 : ℝ) ^ 384) ≤
              (7 / 8 : ℝ) / (2 : ℝ) ^ 259 + 10 / (2 : ℝ) ^ 384 + 20 / (2 : ℝ) ^ 288 := by
            generalize (2 : ℝ) ^ 259 = A
            generalize (2 : ℝ) ^ 384 = B at h5le10 ⊢
            generalize (2 : ℝ) ^ 288 = C
            linarith
          exact h12.trans err_seven_eighths_plus_xof10_288_259
    exact htr.mono_left fun y h => by
      rcases h with ⟨_, h1⟩ | ⟨hz, _⟩
      · exact h1
      · rw [hmMode] at hz; cases hz
  · have hzk : FractionLE (fun y => whirR1ZkBadGen ctx D pend y) ((15 / 16 : ℝ) / (2 : ℝ) ^ 259) := by
      rcases Option.eq_none_or_eq_some (decodeDigest64Pair pend) with hp | ⟨⟨root0, dMask⟩, hp⟩
      · exact fractionLE_false_whir_259.mono_left fun y ⟨_, _, _, h1, _⟩ => by rw [hp] at h1; cases h1
      · rcases Option.eq_none_or_eq_some (dbPreimageExt5 D .whirSumcheck dMask) with hm0 | ⟨mt, hm0⟩
        · exact fractionLE_false_whir_259.mono_left fun y ⟨r0, dm, _, h1, h2, _⟩ => by
            have heq := Option.some.inj (h1.symm.trans hp)
            rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; rw [hm0] at h2; cases h2
        · have hP1 := fractionLE_colMcaBad_or_claim_259 (ctx.rcAt 0) hctx.step0Ok259.1 2
            (cosetDom0 ctx.logDom0 ctx.logLeaves0) hdom0
            ![dbExtractZkCols D ctx.p root0 0, dbExtractZkMaskCol D ctx.p root0]
            ctx.evalPt ![ctx.targets 0, GoldilocksExt5.toModel mt]
          have hP2 : ∀ ρ : Fp5Model, FractionLE (fun γ : Fp5Model =>
                colMcaBad (cosetDom0 ctx.logDom0 ctx.logLeaves0)
                  (ctx.rcAt 0).cert.d (ctx.rcAt 0).cert.thrLo 20
                  (zkShiftCols (dbExtractZkCols D ctx.p root0) (dbExtractZkMaskCol D ctx.p root0) ρ) γ ∨
                colClaimBad (cosetDom0 ctx.logDom0 ctx.logLeaves0)
                  (ctx.rcAt 0).cert.d (ctx.rcAt 0).cert.thrLo 20
                  (zkShiftCols (dbExtractZkCols D ctx.p root0) (dbExtractZkMaskCol D ctx.p root0) ρ)
                  ctx.evalPt (zkShiftTargets ctx.targets (GoldilocksExt5.toModel mt) ρ) γ)
              ((((ctx.rcAt 0).colMcaNum 20 +
                  (20 - 1) * johnsonListBound (ctx.rcAt 0).cert.n (ctx.rcAt 0).cert.d (ctx.rcAt 0).cert.thrLo : ℕ) : ℝ) /
                (Fintype.card Fp5Model : ℝ)) := fun ρ =>
            fractionLE_colMcaBad_or_claim_259 (ctx.rcAt 0) hctx.step0Ok259.1 20
              (cosetDom0 ctx.logDom0 ctx.logLeaves0) hdom0
              (zkShiftCols (dbExtractZkCols D ctx.p root0) (dbExtractZkMaskCol D ctx.p root0) ρ)
              ctx.evalPt (zkShiftTargets ctx.targets (GoldilocksExt5.toModel mt) ρ)
          have h1 := fractionLE_whirQromY_abs_twoExt5 hP1 hP2
          have h2 := fractionLE_whirQromY_abs_fourExt5_none
          refine ((h2.or h1).mono_left fun y hy => ?_).mono_right ?_
          · rcases hy with ⟨r0, dm, mt', hp', hm', hbad⟩
            have heq := Option.some.inj (hp'.symm.trans hp)
            rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
            have hmt : mt' = mt := Option.some.inj (hm'.symm.trans hm0); subst hmt
            exact hbad.imp_right fun hh => (xofHit2_iff_match _ _ _).mp hh
          · have hsum78 :
                ((((ctx.rcAt 0).colMcaNum 2 +
                    (2 - 1) * johnsonListBound (ctx.rcAt 0).cert.n (ctx.rcAt 0).cert.d (ctx.rcAt 0).cert.thrLo : ℕ) : ℝ) /
                  (Fintype.card Fp5Model : ℝ)) +
                ((((ctx.rcAt 0).colMcaNum 20 +
                    (20 - 1) * johnsonListBound (ctx.rcAt 0).cert.n (ctx.rcAt 0).cert.d (ctx.rcAt 0).cert.thrLo : ℕ) : ℝ) /
                  (Fintype.card Fp5Model : ℝ)) ≤ (7 / 8 : ℝ) / (2 : ℝ) ^ 259 := by
              rw [← add_div, ← Nat.cast_add]
              have heq : (ctx.rcAt 0).colMcaNum 2 +
                  (2 - 1) * johnsonListBound (ctx.rcAt 0).cert.n (ctx.rcAt 0).cert.d (ctx.rcAt 0).cert.thrLo +
                  ((ctx.rcAt 0).colMcaNum 20 +
                    (20 - 1) * johnsonListBound (ctx.rcAt 0).cert.n (ctx.rcAt 0).cert.d (ctx.rcAt 0).cert.thrLo) =
                  (ctx.rcAt 0).colMcaNum 2 + (ctx.rcAt 0).colMcaNum 20 +
                    20 * johnsonListBound (ctx.rcAt 0).cert.n (ctx.rcAt 0).cert.d (ctx.rcAt 0).cert.thrLo := by omega
              rw [heq]; exact (ctx.rcAt 0).step0_err_le_259 hctx.step0Ok259
            have h12 :
                (20 : ℝ) / (2 : ℝ) ^ 288 +
                  (((((ctx.rcAt 0).colMcaNum 2 +
                      (2 - 1) * johnsonListBound (ctx.rcAt 0).cert.n (ctx.rcAt 0).cert.d (ctx.rcAt 0).cert.thrLo : ℕ) : ℝ) /
                    (Fintype.card Fp5Model : ℝ)) +
                  ((((ctx.rcAt 0).colMcaNum 20 +
                      (20 - 1) * johnsonListBound (ctx.rcAt 0).cert.n (ctx.rcAt 0).cert.d (ctx.rcAt 0).cert.thrLo : ℕ) : ℝ) /
                    (Fintype.card Fp5Model : ℝ)) + 10 / (2 : ℝ) ^ 384) ≤
                (7 / 8 : ℝ) / (2 : ℝ) ^ 259 + 10 / (2 : ℝ) ^ 384 + 20 / (2 : ℝ) ^ 288 := by
              generalize (2 : ℝ) ^ 259 = A at hsum78 ⊢
              generalize (2 : ℝ) ^ 384 = B; generalize (2 : ℝ) ^ 288 = C
              linarith
            exact h12.trans err_seven_eighths_plus_xof10_288_259
    exact hzk.mono_left fun y h => by
      rcases h with ⟨ht, _⟩ | ⟨_, h2⟩
      · rw [hmMode] at ht; cases ht
      · exact h2

private theorem fractionLE_whirR2BadAtGen {ctx : WhirQromGenCtx} (hctx : ctx.OK)
    (D : WhirQromX → Option WhirQromY) (stPrev : Digest64) (pend : ByteArray) :
    FractionLE (fun y : WhirQromY => whirR2BadAtGen ctx D stPrev pend y)
      ((15 / 16 : ℝ) / (2 : ℝ) ^ 259) := by
  have h0lt : 0 < ctx.numRounds := by have := hctx.numRoundsGe2; omega
  have hdom0 : (cosetDom0 ctx.logDom0 ctx.logLeaves0).card = (ctx.rcAt 0).cert.n :=
    hctx.domAt_card h0lt
  by_cases hex : ∃ d0 d1 r1 v0 v1,
      decodeDigest64Pair pend = some (d0, d1) ∧
      dbR1OfStGen ctx D stPrev = some r1 ∧
      dbPreimageExt5 D .whirOod d0 = some v0 ∧
      dbPreimageExt5 D .whirOod d1 = some v1
  · obtain ⟨d0, d1, r1, v0, v1, hp, h1, hv0, hv1⟩ := hex
    have hJ0 : (cosetDom0 ctx.logDom0 ctx.logLeaves0).card * ((ctx.rcAt 0).cert.d - 1) <
        (ctx.rcAt 0).cert.thrLo ^ 2 := by rw [hdom0]; exact hctx.step0Ok259.1.2.1
    have hL0 : (singleJohnsonList (cosetDom0 ctx.logDom0 ctx.logLeaves0)
        (ctx.rcAt 0).cert.d (ctx.rcAt 0).cert.thrLo (dbRound0WordGen ctx D r1)).card ≤
        johnsonListBound (ctx.rcAt 0).cert.n (ctx.rcAt 0).cert.d (ctx.rcAt 0).cert.thrLo := by
      rw [← hdom0]; exact singleJohnsonList_card_le hJ0 _
    have hcr := fractionLE_combRandBad _ hL0 ctx.evalPt (r1.batchedClaimGen ctx)
      (GoldilocksExt5.toModel r1.ood0Pt0) (GoldilocksExt5.toModel v0)
      (GoldilocksExt5.toModel r1.ood0Pt1) (GoldilocksExt5.toModel v1)
    have hle78 : (((2 * johnsonListBound (ctx.rcAt 0).cert.n (ctx.rcAt 0).cert.d (ctx.rcAt 0).cert.thrLo : ℕ) : ℝ) /
        (Fintype.card Fp5Model : ℝ)) ≤ (7 / 8 : ℝ) / (2 : ℝ) ^ 259 := by
      refine le_trans ?_ ((ctx.rcAt 0).step0_err_le_259 hctx.step0Ok259); gcongr; omega
    refine ((fractionLE_whirQromY_abs_ext5 (hcr.mono_right hle78)).mono_left fun y hy => ?_).mono_right
      err_seven_eighths_plus_xof5_259
    rcases hy with ⟨d0', d1', r1', v0', v1', hp', h1', hv0', hv1', hhit⟩
    rcases Prod.mk.inj (Option.some.inj (hp'.symm.trans hp)) with ⟨rfl, rfl⟩
    have hr1 : r1' = r1 := Option.some.inj (h1'.symm.trans h1); subst hr1
    have hv0e : v0' = v0 := Option.some.inj (hv0'.symm.trans hv0); subst hv0e
    have hv1e : v1' = v1 := Option.some.inj (hv1'.symm.trans hv1); subst hv1e
    exact (xofHit1_iff_match _ _).mp hhit
  · exact fractionLE_false_whir_259.mono_left fun y ⟨d0, d1, r1, v0, v1, hp, h1, hv0, hv1, _⟩ =>
      hex ⟨d0, d1, r1, v0, v1, hp, h1, hv0, hv1⟩

private theorem fractionLE_whirR3BadAtGen {ctx : WhirQromGenCtx} (hctx : ctx.OK)
    (D : WhirQromX → Option WhirQromY) (stPrev : Digest64) (pend : ByteArray) :
    FractionLE (fun y : WhirQromY => whirR3BadAtGen ctx D stPrev pend y)
      ((15 / 16 : ℝ) / (2 : ℝ) ^ 259) := by
  have h0lt : 0 < ctx.numRounds := by have := hctx.numRoundsGe2; omega
  have hm1 : 1 ≤ ctx.numRounds := by omega
  have hdom0 : (cosetDom0 ctx.logDom0 ctx.logLeaves0).card = (ctx.rcAt 0).cert.n :=
    hctx.domAt_card h0lt
  by_cases hex : ∃ dSc r2 c0 c2,
      decodeDigest64 pend = some dSc ∧ dbR2OfStGen ctx D stPrev = some r2 ∧
      dbPreimageSc D dSc = some (c0, c2)
  · obtain ⟨dSc, r2, c0, c2, hd0, h2, hs⟩ := hex
    have hJ0 : (cosetDom0 ctx.logDom0 ctx.logLeaves0).card * ((ctx.rcAt 0).cert.d - 1) <
        (ctx.rcAt 0).cert.thrLo ^ 2 := by rw [hdom0]; exact hctx.step0Ok259.1.2.1
    have hL0 : (singleJohnsonList (cosetDom0 ctx.logDom0 ctx.logLeaves0)
        (ctx.rcAt 0).cert.d (ctx.rcAt 0).cert.thrLo (dbRound0WordGen ctx D r2.r1)).card ≤
        johnsonListBound (ctx.rcAt 0).cert.n (ctx.rcAt 0).cert.d (ctx.rcAt 0).cert.thrLo := by
      rw [← hdom0]; exact singleJohnsonList_card_le hJ0 _
    have hD1 : (cosetDom1 ctx.logDom0 ctx.logLeaves0).card = (ctx.rcAt 0).cert.n / 2 ^ 1 := by
      have hdomEq0 : ctx.logDom0 = ctx.logLeaves0 + 3 := hctx.domEq 0 h0lt
      have hle32 : ctx.logDom0 ≤ 32 := hctx.domLe32 0 h0lt
      have hn0 : (ctx.rcAt 0).cert.n = 2 ^ ctx.logDom0 := hctx.nEq 0 h0lt
      rw [cosetDom1_card hdomEq0 hle32, hn0, hdomEq0, pow_one]
    have hf := fractionLE_subFold_and_sc_259 (ctx.rcAt 0) 1 (hctx.sub1Ok259 0 h0lt) _ hD1
      (evenWord (dbRound0WordGen ctx D r2.r1) (cosetRep1 ctx.logDom0 ctx.logLeaves0))
      (oddWord (dbRound0WordGen ctx D r2.r1) (cosetRep1 ctx.logDom0 ctx.logLeaves0))
      _ hL0 (fun P => polyTable (ctx.m1 + 3) P)
      (whirWeight0 (ctx.evalPt3 hm1) (GoldilocksExt5.toModel r2.combRand)
        (GoldilocksExt5.toModel r2.r1.ood0Pt0) (GoldilocksExt5.toModel r2.r1.ood0Pt1))
      (r2.claim0Gen ctx) (GoldilocksExt5.toModel c0) (GoldilocksExt5.toModel c2)
    refine ((fractionLE_whirQromY_abs_ext5 hf).mono_left fun y hy => ?_).mono_right
      err_seven_eighths_plus_xof5_259
    rcases hy with ⟨_, dSc', r2', c0', c2', hd', h2', hs', hhit⟩
    have hde : dSc' = dSc := Option.some.inj (hd'.symm.trans hd0); subst hde
    have hr2e : r2' = r2 := Option.some.inj (h2'.symm.trans h2); subst hr2e
    rcases Prod.mk.inj (Option.some.inj (hs'.symm.trans hs)) with ⟨rfl, rfl⟩
    exact (xofHit1_iff_match _ _).mp hhit
  · exact fractionLE_false_whir_259.mono_left fun y ⟨_, dSc, r2, c0, c2, hd0, h2, hs, _⟩ =>
      hex ⟨dSc, r2, c0, c2, hd0, h2, hs⟩

private theorem fractionLE_whirR4BadAtGen {ctx : WhirQromGenCtx} (hctx : ctx.OK)
    (D : WhirQromX → Option WhirQromY) (stPrev : Digest64) (pend : ByteArray) :
    FractionLE (fun y : WhirQromY => whirR4BadAtGen ctx D stPrev pend y)
      ((15 / 16 : ℝ) / (2 : ℝ) ^ 259) := by
  have h0lt : 0 < ctx.numRounds := by have := hctx.numRoundsGe2; omega
  have hm1 : 1 ≤ ctx.numRounds := by omega
  have hdom0 : (cosetDom0 ctx.logDom0 ctx.logLeaves0).card = (ctx.rcAt 0).cert.n :=
    hctx.domAt_card h0lt
  by_cases hex : ∃ dSc r3 c0 c2,
      decodeDigest64 pend = some dSc ∧ dbR3OfStGen ctx D stPrev = some r3 ∧
      dbPreimageSc D dSc = some (c0, c2)
  · obtain ⟨dSc, r3, c0, c2, hd0, h3, hs⟩ := hex
    have hJ0 : (cosetDom0 ctx.logDom0 ctx.logLeaves0).card * ((ctx.rcAt 0).cert.d - 1) <
        (ctx.rcAt 0).cert.thrLo ^ 2 := by rw [hdom0]; exact hctx.step0Ok259.1.2.1
    have hL0 : (singleJohnsonList (cosetDom0 ctx.logDom0 ctx.logLeaves0)
        (ctx.rcAt 0).cert.d (ctx.rcAt 0).cert.thrLo (dbRound0WordGen ctx D r3.r2.r1)).card ≤
        johnsonListBound (ctx.rcAt 0).cert.n (ctx.rcAt 0).cert.d (ctx.rcAt 0).cert.thrLo := by
      rw [← hdom0]; exact singleJohnsonList_card_le hJ0 _
    have hD2 : (cosetDom2 ctx.logDom0 ctx.logLeaves0).card = (ctx.rcAt 0).cert.n / 2 ^ 2 := by
      have hdomEq0 : ctx.logDom0 = ctx.logLeaves0 + 3 := hctx.domEq 0 h0lt
      have hle32 : ctx.logDom0 ≤ 32 := hctx.domLe32 0 h0lt
      have hn0 : (ctx.rcAt 0).cert.n = 2 ^ ctx.logDom0 := hctx.nEq 0 h0lt
      rw [cosetDom2_card hdomEq0 hle32, hn0, hdomEq0]; rfl
    let w₁ := foldWordStep (GoldilocksExt5.toModel r3.α0) (dbRound0WordGen ctx D r3.r2.r1)
      (cosetRep1 ctx.logDom0 ctx.logLeaves0)
    have hf := fractionLE_subFold_and_sc_259 (ctx.rcAt 0) 2 (hctx.sub2Ok259 0 h0lt) _ hD2
      (evenWord w₁ (cosetRep2 ctx.logDom0 ctx.logLeaves0))
      (oddWord w₁ (cosetRep2 ctx.logDom0 ctx.logLeaves0))
      _ hL0 (fun P => foldFirst (GoldilocksExt5.toModel r3.α0) (polyTable (ctx.m1 + 3) P))
      (foldFirst (GoldilocksExt5.toModel r3.α0)
        (whirWeight0 (ctx.evalPt3 hm1) (GoldilocksExt5.toModel r3.r2.combRand)
          (GoldilocksExt5.toModel r3.r2.r1.ood0Pt0) (GoldilocksExt5.toModel r3.r2.r1.ood0Pt1)))
      (r3.claim1Gen ctx) (GoldilocksExt5.toModel c0) (GoldilocksExt5.toModel c2)
    refine ((fractionLE_whirQromY_abs_ext5 hf).mono_left fun y hy => ?_).mono_right
      err_seven_eighths_plus_xof5_259
    rcases hy with ⟨_, dSc', r3', c0', c2', hd', h3', hs', hhit⟩
    have hde : dSc' = dSc := Option.some.inj (hd'.symm.trans hd0); subst hde
    have hr3e : r3' = r3 := Option.some.inj (h3'.symm.trans h3); subst hr3e
    rcases Prod.mk.inj (Option.some.inj (hs'.symm.trans hs)) with ⟨rfl, rfl⟩
    exact (xofHit1_iff_match _ _).mp hhit
  · exact fractionLE_false_whir_259.mono_left fun y ⟨_, dSc, r3, c0, c2, hd0, h3, hs, _⟩ =>
      hex ⟨dSc, r3, c0, c2, hd0, h3, hs⟩

private theorem fractionLE_whirR5BadAtGen {ctx : WhirQromGenCtx} (hctx : ctx.OK)
    (D : WhirQromX → Option WhirQromY) (stPrev : Digest64) (pend : ByteArray) :
    FractionLE (fun y : WhirQromY => whirR5BadAtGen ctx D stPrev pend y)
      ((15 / 16 : ℝ) / (2 : ℝ) ^ 259) := by
  have h0lt : 0 < ctx.numRounds := by have := hctx.numRoundsGe2; omega
  have hm1 : 1 ≤ ctx.numRounds := by omega
  have hdom0 : (cosetDom0 ctx.logDom0 ctx.logLeaves0).card = (ctx.rcAt 0).cert.n :=
    hctx.domAt_card h0lt
  by_cases hex : ∃ dSc r4 c0 c2,
      decodeDigest64 pend = some dSc ∧ dbR4OfStGen ctx D stPrev = some r4 ∧
      dbPreimageSc D dSc = some (c0, c2)
  · obtain ⟨dSc, r4, c0, c2, hd0, h4, hs⟩ := hex
    have hJ0 : (cosetDom0 ctx.logDom0 ctx.logLeaves0).card * ((ctx.rcAt 0).cert.d - 1) <
        (ctx.rcAt 0).cert.thrLo ^ 2 := by rw [hdom0]; exact hctx.step0Ok259.1.2.1
    have hL0 : (singleJohnsonList (cosetDom0 ctx.logDom0 ctx.logLeaves0)
        (ctx.rcAt 0).cert.d (ctx.rcAt 0).cert.thrLo (dbRound0WordGen ctx D r4.r3.r2.r1)).card ≤
        johnsonListBound (ctx.rcAt 0).cert.n (ctx.rcAt 0).cert.d (ctx.rcAt 0).cert.thrLo := by
      rw [← hdom0]; exact singleJohnsonList_card_le hJ0 _
    have hD3 : (cosetDom3 ctx.logDom0 ctx.logLeaves0).card = (ctx.rcAt 0).cert.n / 2 ^ 3 := by
      have hdomEq0 : ctx.logDom0 = ctx.logLeaves0 + 3 := hctx.domEq 0 h0lt
      have hle32 : ctx.logDom0 ≤ 32 := hctx.domLe32 0 h0lt
      have hn0 : (ctx.rcAt 0).cert.n = 2 ^ ctx.logDom0 := hctx.nEq 0 h0lt
      rw [cosetDom3_card hdomEq0 hle32, hn0, hdomEq0]; rfl
    let w₂ := foldWordStep (GoldilocksExt5.toModel r4.α1)
      (foldWordStep (GoldilocksExt5.toModel r4.r3.α0) (dbRound0WordGen ctx D r4.r3.r2.r1)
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
          (whirWeight0 (ctx.evalPt3 hm1) (GoldilocksExt5.toModel r4.r3.r2.combRand)
            (GoldilocksExt5.toModel r4.r3.r2.r1.ood0Pt0)
            (GoldilocksExt5.toModel r4.r3.r2.r1.ood0Pt1))))
      (r4.claim2Gen ctx) (GoldilocksExt5.toModel c0) (GoldilocksExt5.toModel c2)
    refine ((fractionLE_whirQromY_abs_ext5 hf).mono_left fun y hy => ?_).mono_right
      err_seven_eighths_plus_xof5_259
    rcases hy with ⟨_, dSc', r4', c0', c2', hd', h4', hs', hhit⟩
    have hde : dSc' = dSc := Option.some.inj (hd'.symm.trans hd0); subst hde
    have hr4e : r4' = r4 := Option.some.inj (h4'.symm.trans h4); subst hr4e
    rcases Prod.mk.inj (Option.some.inj (hs'.symm.trans hs)) with ⟨rfl, rfl⟩
    exact (xofHit1_iff_match _ _).mp hhit
  · exact fractionLE_false_whir_259.mono_left fun y ⟨_, dSc, r4, c0, c2, hd0, h4, hs, _⟩ =>
      hex ⟨dSc, r4, c0, c2, hd0, h4, hs⟩

private theorem fractionLE_whirPow0BadAtGen {ctx : WhirQromGenCtx} (hctx : ctx.OK)
    (D : WhirQromX → Option WhirQromY) (st7 : Digest64) :
    FractionLE (fun y : WhirQromY => whirPow0BadAtGen ctx D st7 y)
      ((15 / 16 : ℝ) / (2 : ℝ) ^ 259) := by
  have h0lt : 0 < ctx.numRounds := by have := hctx.numRoundsGe2; omega
  have h1lt : 1 < ctx.numRounds := by have := hctx.numRoundsGe2; omega
  have hm1 : 1 ≤ ctx.numRounds := by omega
  have hlog : ctx.logLeaves0 < 64 := by
    have h1 : ctx.logDom0 = ctx.logLeaves0 + 3 := hctx.domEq 0 h0lt
    have h2 : ctx.logDom0 ≤ 32 := hctx.domLe32 0 h0lt; omega
  have hdom1 : (cosetDom0 (ctx.logDomAt 1) (ctx.logLeavesAt 1)).card = (ctx.rcAt 1).cert.n :=
    hctx.domAt_card h1lt
  rcases Option.eq_none_or_eq_some (dbR7OfStGen ctx D st7) with h7 | ⟨r7, h7⟩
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
              (whirWeight0 (ctx.evalPt3 hm1)
                (GoldilocksExt5.toModel r7.r6.r5.r4.r3.r2.combRand)
                (GoldilocksExt5.toModel r7.r6.r5.r4.r3.r2.r1.ood0Pt0)
                (GoldilocksExt5.toModel r7.r6.r5.r4.r3.r2.r1.ood0Pt1)))))
        (r7.r6.r5.claim3Gen ctx)
        (GoldilocksExt5.toModel r7.r6.ood1Pt0) (GoldilocksExt5.toModel r7.ood1Val0)
        (GoldilocksExt5.toModel r7.r6.ood1Pt1) (GoldilocksExt5.toModel r7.ood1Val1)
        (fun j => cosetDom3Pt ctx.logDom0 ctx.logLeaves0
          ⟨maskQueryWord ctx.logLeaves0 (pref j), maskQueryWord_lt hlog _⟩)
        (fun j => foldWordStep (GoldilocksExt5.toModel r7.r6.r5.α2)
          (foldWordStep (GoldilocksExt5.toModel r7.r6.r5.r4.α1)
            (foldWordStep (GoldilocksExt5.toModel r7.r6.r5.r4.r3.α0)
              (dbRound0WordGen ctx D r7.r6.r5.r4.r3.r2.r1)
              (cosetRep1 ctx.logDom0 ctx.logLeaves0))
            (cosetRep2 ctx.logDom0 ctx.logLeaves0))
          (cosetRep3 ctx.logDom0 ctx.logLeaves0)
          (cosetDom3Pt ctx.logDom0 ctx.logLeaves0
            ⟨maskQueryWord ctx.logLeaves0 (pref j), maskQueryWord_lt hlog _⟩))
    have hAll := fractionLE_whirQromY_powQueryAndShift (hctx.qpowPos 0 h0lt) (hctx.qpowLt 0 h0lt) hlog
      (hctx.qBound 0 h0lt) (r8BadQuerySetGen ctx D r7) _ hSh
    refine (hAll.mono_left fun y hy => ?_).mono_right ?_
    · rcases hy with ⟨_, _, _, r7', hr7', hbad⟩
      have heq : r7' = r7 := Option.some.inj (hr7'.symm.trans h7); subst heq
      exact hbad.imp_right fun hh => (xofHitAt_iff_match _ _ _).mp hh
    · have hB8 : 8 * (r8BadQuerySetGen ctx D r7).card ≤ (ctx.rcAt 0).cert.thrHi := by
        have hlt := r8BadQuerySetGen_card_lt ctx D r7 hctx.step0Ok259.1.1.thrLo_pos
        have hle := (WhirCert.thrLo_le hctx.step0Ok259.1.1).trans (WhirCert.thr_le hctx.step0Ok259.1.1)
        omega
      have hratio : ((r8BadQuerySetGen ctx D r7).card : ℝ) / ((2 ^ ctx.logLeaves0 : ℕ) : ℝ) ≤
          ((ctx.rcAt 0).cert.thrHi : ℝ) / ((ctx.rcAt 0).cert.n : ℝ) := by
        have hn0 : ((ctx.rcAt 0).cert.n : ℝ) = 8 * ((2 ^ ctx.logLeaves0 : ℕ) : ℝ) := by
          have h1 : (ctx.rcAt 0).cert.n = 2 ^ ctx.logDom0 := hctx.nEq 0 h0lt
          have h2 : ctx.logDom0 = ctx.logLeaves0 + 3 := hctx.domEq 0 h0lt
          rw [h1, h2, pow_add]; push_cast; ring
        rw [hn0]
        have hpos : (0 : ℝ) < ((2 ^ ctx.logLeaves0 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.two_pow_pos _)
        rw [div_le_div_iff₀ hpos (by positivity)]
        have hB8r : (8 : ℝ) * ((r8BadQuerySetGen ctx D r7).card : ℝ) ≤
            ((ctx.rcAt 0).cert.thrHi : ℝ) := by exact_mod_cast hB8
        nlinarith
      have hqpow : (1 / (2 : ℝ) ^ (ctx.rcAt 0).qpow) *
          (((r8BadQuerySetGen ctx D r7).card : ℝ) / ((2 ^ ctx.logLeaves0 : ℕ) : ℝ)) ^
            (ctx.rcAt 0).numQueries ≤ (7 / 8 : ℝ) / (2 : ℝ) ^ 259 := by
        have hpow := pow_le_pow_left₀ (by positivity) hratio (ctx.rcAt 0).numQueries
        have h1pow : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ (ctx.rcAt 0).qpow :=
          div_nonneg zero_le_one (pow_nonneg (by norm_num) _)
        calc (1 / (2 : ℝ) ^ (ctx.rcAt 0).qpow) *
              (((r8BadQuerySetGen ctx D r7).card : ℝ) / ((2 ^ ctx.logLeaves0 : ℕ) : ℝ)) ^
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
            (((r8BadQuerySetGen ctx D r7).card : ℝ) / (2 : ℝ) ^ ctx.logLeaves0) ^
              (ctx.rcAt 0).numQueries +
            ((1 / 32 : ℝ) / (2 : ℝ) ^ 259 + 5 / (2 : ℝ) ^ 384) ≤
          (7 / 8 : ℝ) / (2 : ℝ) ^ 259 + ((1 / 32 : ℝ) / (2 : ℝ) ^ 259 + 5 / (2 : ℝ) ^ 384) := by
        generalize (2 : ℝ) ^ 259 = A at hqpow ⊢; generalize (2 : ℝ) ^ 384 = B; linarith
      exact h12.trans err_seven_eighths_plus_shift_xof5_259

private theorem fractionLE_whirFinalPowBadAtGen {ctx : WhirQromGenCtx} (hctx : ctx.OK)
    (D : WhirQromX → Option WhirQromY) (stFin : Digest64) :
    FractionLE (fun y : WhirQromY => whirFinalPowBadAtGen ctx D stFin y)
      ((15 / 16 : ℝ) / (2 : ℝ) ^ 259) := by
  set k := ctx.numRounds - 1
  have hk : k < ctx.numRounds := by have := hctx.numRoundsGe2; omega
  have hlog : ctx.logLeavesAt k < 64 := by
    have := hctx.domEq k hk; have := hctx.domLe32 k hk; omega
  rcases Option.eq_none_or_eq_some (dbFinalResGen ctx D stFin) with hFin | ⟨rFin, hFin⟩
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
              (ctx.rcAt k).numQueries +
            5 / (2 : ℝ) ^ 384 ≤
          (7 / 8 : ℝ) / (2 : ℝ) ^ 259 + 5 / (2 : ℝ) ^ 384 := by
        generalize (2 : ℝ) ^ 259 = A at hqpow ⊢; generalize (2 : ℝ) ^ 384 = B; linarith
      exact h12.trans err_seven_eighths_plus_xof5_259

private theorem fractionLE_whirTermBadAtGen {ctx : WhirQromGenCtx}
    (D : WhirQromX → Option WhirQromY) (j : ℕ) (stPrev : Digest64) (pend : ByteArray) :
    FractionLE (fun y : WhirQromY => whirTermBadAtGen ctx D j stPrev pend y)
      ((15 / 16 : ℝ) / (2 : ℝ) ^ 259) := by
  by_cases hex : ∃ (hj : j < ctx.fln) (dSc : Digest64) (tsPrev : TermScState (ctx.fln - j))
      (c0 c2 : GoldilocksExt5),
      decodeDigest64 pend = some dSc ∧ dbTermStateGen ctx D j stPrev = some tsPrev ∧
      dbPreimageSc D dSc = some (c0, c2)
  · obtain ⟨hj, dSc, tsPrev, c0, c2, hd0, hts, hs⟩ := hex
    let ts := castTermScState (by omega : ctx.fln - j = (ctx.fln - (j + 1)) + 1) tsPrev
    have hsc := fractionLE_termScStepBad_259 (0 : Fp5Model[X]) (fun _ => ts.poly) ts.wt
      ts.claim (GoldilocksExt5.toModel c0) (GoldilocksExt5.toModel c2)
    refine ((fractionLE_whirQromY_abs_ext5 hsc).mono_left fun y hy => ?_).mono_right
      err_seven_eighths_plus_xof5_259
    rcases hy with ⟨_, dSc', tsPrev', c0', c2', hd', hts', hs', hhit⟩
    have hde : dSc' = dSc := Option.some.inj (hd'.symm.trans hd0); subst hde
    have htse : tsPrev' = tsPrev := Option.some.inj (hts'.symm.trans hts); subst htse
    rcases Prod.mk.inj (Option.some.inj (hs'.symm.trans hs)) with ⟨rfl, rfl⟩
    exact (xofHit1_iff_match _ _).mp hhit
  · exact fractionLE_false_whir_259.mono_left fun y ⟨hj, dSc, tsPrev, c0, c2, hd0, hts, hs, _⟩ =>
      hex ⟨hj, dSc, tsPrev, c0, c2, hd0, hts, hs⟩

private theorem fractionLE_whirPowBadAtGen {ctx : WhirQromGenCtx} (hctx : ctx.OK)
    (D : WhirQromX → Option WhirQromY) (stPrev : Digest64) :
    FractionLE (fun y : WhirQromY => whirPowBadAtGen ctx D stPrev y)
      ((15 / 16 : ℝ) / (2 : ℝ) ^ 259) := by
  have hRge2 : 2 ≤ ctx.numRounds := hctx.numRoundsGe2
  rcases Option.eq_none_or_eq_some (dbAbsorbInfo D stPrev) with hnone | ⟨info, hinfo⟩
  · exact fractionLE_false_whir_259.mono_left fun y ⟨i', hi', _⟩ => by rw [hnone] at hi'; cases hi'
  · set rn := info.1.toNat
    by_cases h7 : rn = 7
    · exact (fractionLE_whirPow0BadAtGen hctx D stPrev).mono_left fun y ⟨i', hi', hbr⟩ => by
        have := Option.some.inj (hi'.symm.trans hinfo); subst this
        rcases hbr with ⟨_, h⟩ | ⟨h13, _, _, _⟩ | ⟨h6R, _⟩
        · exact h
        · omega
        · omega
    · by_cases hmid : 13 ≤ rn ∧ rn < 6 * ctx.numRounds ∧ rn % 6 = 1
      · set k := (rn - 7) / 6
        have hk : k < ctx.numRounds := by omega
        have hkN : k + 1 < ctx.numRounds := by omega
        exact (fractionLE_whirInterPowBadAtGen hctx hk hkN (dbEntryAtGen ctx k)
          (6 * k + 2).toUInt64 D stPrev).mono_left fun y ⟨i', hi', hbr⟩ => by
            have := Option.some.inj (hi'.symm.trans hinfo); subst this
            rcases hbr with ⟨h7', _⟩ | ⟨_, _, _, h⟩ | ⟨h6R, _⟩
            · omega
            · exact h
            · omega
      · by_cases hfin : rn = 6 * ctx.numRounds
        · exact (fractionLE_whirFinalPowBadAtGen hctx D stPrev).mono_left fun y ⟨i', hi', hbr⟩ => by
            have := Option.some.inj (hi'.symm.trans hinfo); subst this
            rcases hbr with ⟨h7', _⟩ | ⟨h13, hlt, hmod, _⟩ | ⟨_, h⟩
            · omega
            · omega
            · exact h
        · exact fractionLE_false_whir_259.mono_left fun y ⟨i', hi', hbr⟩ => by
            have := Option.some.inj (hi'.symm.trans hinfo); subst this
            rcases hbr with ⟨h7', _⟩ | ⟨h13, hlt, hmod, _⟩ | ⟨h6R, _⟩
            · exact h7 h7'
            · exact hmid ⟨h13, hlt, hmod⟩
            · exact hfin h6R

private theorem fractionLE_whirAbsorbBadAtGen {ctx : WhirQromGenCtx} (hctx : ctx.OK)
    (D : WhirQromX → Option WhirQromY) (r : UInt64) (stPrev : Digest64) (pend : ByteArray) :
    FractionLE (fun y : WhirQromY => whirAbsorbBadAtGen ctx D r stPrev pend y)
      ((15 / 16 : ℝ) / (2 : ℝ) ^ 259) := by
  have hRge2 : 2 ≤ ctx.numRounds := hctx.numRoundsGe2
  set rn := r.toNat
  set R := ctx.numRounds
  set k := (rn - 3) / 6
  by_cases h1 : rn = 1
  · exact (fractionLE_whirR1BadAtGen hctx D pend).mono_left fun y hy => by
      rcases hy with ⟨_, h⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ |
        ⟨c, _, _, _⟩ | ⟨c, _, _, _⟩ | ⟨c, _, _, _⟩ | ⟨c, _, _, _⟩ | ⟨c, _, _⟩
      all_goals first | exact h | omega
  by_cases h2 : rn = 2
  · exact (fractionLE_whirR2BadAtGen hctx D stPrev pend).mono_left fun y hy => by
      rcases hy with ⟨c, _⟩ | ⟨_, h⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ |
        ⟨c, _, _, _⟩ | ⟨c, _, _, _⟩ | ⟨c, _, _, _⟩ | ⟨c, _, _, _⟩ | ⟨c, _, _⟩
      all_goals first | exact h | omega
  by_cases h3 : rn = 3
  · exact (fractionLE_whirR3BadAtGen hctx D stPrev pend).mono_left fun y hy => by
      rcases hy with ⟨c, _⟩ | ⟨c, _⟩ | ⟨_, h⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ |
        ⟨c, _, _, _⟩ | ⟨c, _, _, _⟩ | ⟨c, _, _, _⟩ | ⟨c, _, _, _⟩ | ⟨c, _, _⟩
      all_goals first | exact h | omega
  by_cases h4 : rn = 4
  · exact (fractionLE_whirR4BadAtGen hctx D stPrev pend).mono_left fun y hy => by
      rcases hy with ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨_, h⟩ | ⟨c, _⟩ | ⟨c, _⟩ |
        ⟨c, _, _, _⟩ | ⟨c, _, _, _⟩ | ⟨c, _, _, _⟩ | ⟨c, _, _, _⟩ | ⟨c, _, _⟩
      all_goals first | exact h | omega
  by_cases h5 : rn = 5
  · exact (fractionLE_whirR5BadAtGen hctx D stPrev pend).mono_left fun y hy => by
      rcases hy with ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨_, h⟩ | ⟨c, _⟩ |
        ⟨c, _, _, _⟩ | ⟨c, _, _, _⟩ | ⟨c, _, _, _⟩ | ⟨c, _, _, _⟩ | ⟨c, _, _⟩
      all_goals first | exact h | omega
  by_cases h6 : rn = 6
  · exact (fractionLE_whirR6BadAtGen hctx D pend).mono_left fun y hy => by
      rcases hy with ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨_, h⟩ |
        ⟨c, _, _, _⟩ | ⟨c, _, _, _⟩ | ⟨c, _, _, _⟩ | ⟨c, _, _, _⟩ | ⟨c, _, _⟩
      all_goals first | exact h | omega
  by_cases h7 : 9 ≤ rn ∧ rn < 6 * R ∧ rn % 6 = 3
  · have hk : k < ctx.numRounds := by omega
    exact (fractionLE_whirInterSc1BadAtGen hctx hk (dbEntryAtGen ctx k) D stPrev pend).mono_left fun y hy => by
      rcases hy with ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ |
        ⟨_, _, _, h⟩ | ⟨_, _, c, _⟩ | ⟨_, _, c, _⟩ | ⟨_, _, c, _⟩ | ⟨c, _, _⟩
      all_goals first | exact h | omega
  by_cases h8 : 9 ≤ rn ∧ rn < 6 * R ∧ rn % 6 = 4
  · have hk : k < ctx.numRounds := by omega
    exact (fractionLE_whirInterSc2BadAtGen hctx hk (dbEntryAtGen ctx k) (6 * k + 2).toUInt64
      D stPrev pend).mono_left fun y hy => by
      rcases hy with ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ |
        ⟨_, _, c, _⟩ | ⟨_, _, _, h⟩ | ⟨_, _, c, _⟩ | ⟨_, _, c, _⟩ | ⟨c, _, _⟩
      all_goals first | exact h | omega
  by_cases h9 : 9 ≤ rn ∧ rn < 6 * R ∧ rn % 6 = 5
  · have hk : k < ctx.numRounds := by omega
    exact (fractionLE_whirInterSc3BadAtGen hctx hk (dbEntryAtGen ctx k) (6 * k + 2).toUInt64
      D stPrev pend).mono_left fun y hy => by
      rcases hy with ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ |
        ⟨_, _, c, _⟩ | ⟨_, _, c, _⟩ | ⟨_, _, _, h⟩ | ⟨_, _, c, _⟩ | ⟨c, _, _⟩
      all_goals first | exact h | omega
  by_cases h10 : 9 ≤ rn ∧ rn ≤ 6 * (R - 1) ∧ rn % 6 = 0
  · have hkN : k + 1 < ctx.numRounds := by omega
    exact (fractionLE_whirInterOodBadAtGen hctx hkN D pend).mono_left fun y hy => by
      rcases hy with ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ |
        ⟨_, _, c, _⟩ | ⟨_, _, c, _⟩ | ⟨_, _, c, _⟩ | ⟨_, _, _, h⟩ | ⟨c, _, _⟩
      all_goals first | exact h | omega
  by_cases h11 : 6 * R + 2 ≤ rn ∧ rn < 6 * R + 2 + ctx.fln
  · exact (fractionLE_whirTermBadAtGen D (rn - (6 * R + 2)) stPrev pend).mono_left fun y hy => by
      rcases hy with ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ |
        ⟨_, c, _, _⟩ | ⟨_, c, _, _⟩ | ⟨_, c, _, _⟩ | ⟨_, c, _, _⟩ | ⟨_, _, h⟩
      all_goals first | exact h | omega
  · exact fractionLE_false_whir_259.mono_left fun y hy => by
      rcases hy with ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ |
        ⟨a, b, c, _⟩ | ⟨a, b, c, _⟩ | ⟨a, b, c, _⟩ | ⟨a, b, c, _⟩ | ⟨a, b, _⟩
      · exact h1 c
      · exact h2 c
      · exact h3 c
      · exact h4 c
      · exact h5 c
      · exact h6 c
      · exact h7 ⟨a, b, c⟩
      · exact h8 ⟨a, b, c⟩
      · exact h9 ⟨a, b, c⟩
      · exact h10 ⟨a, b, c⟩
      · exact h11 ⟨a, b⟩

/-- **Generalized Per-Key `FractionLE` Bound (`≤ (15 / 16) / 2 ^ 259`) across ALL `R` rounds
(`R ∈ {4, 5, 6}`) and Terminal Sumcheck!** -/
theorem fractionLE_whirKeyBadAtGen {ctx : WhirQromGenCtx} (hctx : ctx.OK)
    (D : WhirQromX → Option WhirQromY) (x : WhirQromX) :
    FractionLE (fun y : WhirQromY => whirKeyBadAtGen ctx D x y) ((15 / 16 : ℝ) / (2 : ℝ) ^ 259) := by
  cases x with
  | compress _ _ _ =>
    exact fractionLE_false_whir_259.mono_left fun y h => by
      rcases h with ⟨_, _, _, _, h1, _⟩ | ⟨_, _, _, h1, _⟩ <;> cases h1
  | hash dom bb =>
    by_cases hAbs : dom = .whirAbsorb
    · subst hAbs
      rcases Option.eq_none_or_eq_some (decodeAbsorbMsg bb.toByteArray) with hd | ⟨⟨r, stPrev, pend⟩, hd⟩
      · exact fractionLE_false_whir_259.mono_left fun y h => by
          rcases h with ⟨bb', r', st', p', hx, hd', _⟩ | ⟨_, _, _, hx, _⟩
          · injection hx with _ hbb; subst hbb; rw [hd] at hd'; cases hd'
          · injection hx with hdom; cases hdom
      · exact (fractionLE_whirAbsorbBadAtGen hctx D r stPrev pend).mono_left fun y h => by
          rcases h with ⟨bb', r', st', p', hx, hd', hbad⟩ | ⟨_, _, _, hx, _⟩
          · injection hx with _ hbb; subst hbb
            have heq := Option.some.inj (hd'.symm.trans hd)
            simp only [Prod.mk.injEq] at heq
            obtain ⟨rfl, rfl, rfl⟩ := heq; exact hbad
          · injection hx with hdom; cases hdom
    · by_cases hPow : dom = .whirPow
      · subst hPow
        rcases Option.eq_none_or_eq_some (decodePowMsg bb.toByteArray) with hd | ⟨⟨nonce, stPrev⟩, hd⟩
        · exact fractionLE_false_whir_259.mono_left fun y h => by
            rcases h with ⟨_, _, _, _, hx, _⟩ | ⟨bb', _, _, hx, hd', _⟩
            · injection hx with hdom; cases hdom
            · injection hx with _ hbb; subst hbb; rw [hd] at hd'; cases hd'
        · exact (fractionLE_whirPowBadAtGen hctx D stPrev).mono_left fun y h => by
            rcases h with ⟨_, _, _, _, hx, _⟩ | ⟨bb', n', st', hx, hd', hbad⟩
            · injection hx with hdom; cases hdom
            · injection hx with _ hbb; subst hbb
              rcases Prod.mk.inj (Option.some.inj (hd'.symm.trans hd)) with ⟨rfl, rfl⟩
              exact hbad
      · exact fractionLE_false_whir_259.mono_left fun y h => by
          rcases h with ⟨_, _, _, _, hx, _⟩ | ⟨_, _, _, hx, _⟩
          · injection hx with hdom; exact hAbs hdom
          · injection hx with hdom; exact hPow hdom

/-- **Generalized Unconditional 128-bit PQ QROM Soundness Bound on `WhirDbBadGen ctx` (`R ∈ {4, 5, 6}`):**
uses the tight `8 * ε` fiber enter bound + Young's-inequality QROM composition to obtain
`measProb (WhirDbBadGen ctx) ≤ (61 / 64) * (N / 2 ^ 128) ^ 2` for ALL `N ≤ 2 ^ 128`! -/
theorem whir_qrom_gen_db_bound_128_arith {W : Type*} [Fintype W]
    {ctx : WhirQromGenCtx} (hctx : ctx.OK)
    {V : WhirQromX → WhirQromY → QState W → QState W} (hV : ∀ x u, IsUnitary (V x u))
    (alg : QQueryAlgorithm (WhirQromX × W) WhirQromX WhirQromY)
    (hO : ∀ k, alg.oracleU k = compressedOracle V)
    {N : ℕ} (hN : N ≤ 2 ^ 128)
    [DecidablePred (WhirDbBadGen ctx)] :
    measProb (fun s => WhirDbBadGen ctx s.2) (runAlg alg N) ≤
      (61 / 64 : ℝ) * ((N : ℝ) / (2 : ℝ) ^ 128) ^ 2 := by
  have hEmpty : ¬ WhirDbBadGen ctx emptyDB := by
    rintro (⟨_, _, _, _, _, _, h1, _⟩ | ⟨_, _, h1, _⟩) <;> cases h1
  let ε_enter : ℕ → ℝ := fun k =>
    (15 / 16 : ℝ) / (2 : ℝ) ^ 259 +
      ((7 * (k + 1) : ℕ) : ℝ) / (Fintype.card Digest64 : ℝ)
  let ε_leave : ℕ → ℝ := fun k =>
    ((7 * (k + 1) : ℕ) : ℝ) / (Fintype.card Digest64 : ℝ)
  have hLeave : ∀ k D x, dbSize D ≤ k → D x = none → WhirDbBadGen ctx D →
      FractionLE (fun u : WhirQromY => ¬ WhirDbBadGen ctx (Function.update D x (some u)))
        (ε_leave k) := by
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
          have hStill := (whirKeyBadAtGen_update_of_not_touched hCol hxNone huNotT huNotX0).mpr hk0
          exact hNot (Or.inr ⟨x0, y0, by rwa [Function.update_of_ne hx0Ne], hStill⟩)
        · dsimp only [ε_leave]; gcongr
          exact (dbTouchedDigests_card_le D).trans (by omega)
  have hEnter : ∀ k D x, dbSize D ≤ k → D x = none → ¬ WhirDbBadGen ctx D →
      FractionLE (fun u : WhirQromY => WhirDbBadGen ctx (Function.update D x (some u)))
        (ε_enter k) := by
    intro k D x hsz hxNone hNotBad
    have hNoCol : ¬ DbHasCollision whirObs D := fun hc => hNotBad (Or.inl hc)
    have hNoKey : ∀ x0 y0, D x0 = some y0 → ¬ whirKeyBadAtGen ctx D x0 y0 :=
      fun x0 y0 hx0 hk0 => hNotBad (Or.inr ⟨x0, y0, hx0, hk0⟩)
    let excl : Finset Digest64 := dbTouchedDigests D ∪ keyRefDigests x
    have hexcl_card : excl.card ≤ 7 * (k + 1) := by
      have h1 : excl.card ≤ (dbTouchedDigests D).card + (keyRefDigests x).card :=
        Finset.card_union_le (dbTouchedDigests D) (keyRefDigests x)
      have h2 := dbTouchedDigests_card_le D
      have h3 := keyRefDigests_card_le x
      omega
    have hA := fractionLE_whirKeyBadAtGen hctx D x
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
          exact (whirKeyBadAtGen_update_of_not_touched hNoCol hxNone huT huX).mp hk0'
        · rw [Function.update_of_ne hx0] at hx0'
          have huX0 : u 0 ∉ keyRefDigests x0 := fun hmem =>
            huT (mem_dbTouched_of_mentioned (mem_dbMentionedDigests (by rw [hx0']; rfl) hmem))
          exact absurd ((whirKeyBadAtGen_update_of_not_touched hNoCol hxNone huT huX0).mp hk0')
            (hNoKey x0 y0 hx0')
  have hEpsNonneg : (0 : ℝ) ≤ (15 / 16 : ℝ) / (2 : ℝ) ^ 259 :=
    div_nonneg (by norm_num) (pow_nonneg (by norm_num) _)
  have hBound := compressed_oracle_combined_bound_young (D_dig := Digest64) hV alg hO
    (WhirDbBadGen ctx) hEmpty (C1h := 8) (C2h := 200) (ε_rbr := (15 / 16 : ℝ) / (2 : ℝ) ^ 259)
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

/-! ### Generalized Causal DB Lookup Constructors (`R ∈ {4, 5, 6}`) -/

theorem dbR1OfStGen_eq_trans {ctx : WhirQromGenCtx} {D : WhirQromX → Option WhirQromY}
    (hmode : ctx.p.mode = .transparent)
    {st0 root0 st1 : Digest64} {y1 : WhirQromY} {p1 : ℕ} {γ z0 z1 : GoldilocksExt5}
    (hA : dbAbsorbInfo D st1 = some (1, st0, digest64Bytes root0, y1))
    (hsc : xofScanThreeExt5 (xofWords fun i : Fin 24 => y1 i.succ) 0 = some (p1, γ, z0, z1)) :
    dbR1OfStGen ctx D st1 = some ⟨root0, none, none, γ, z0, z1⟩ := by
  unfold dbR1OfStGen; rw [hA, Option.bind_some]; dsimp only
  rw [ite_eq_left (beq_self_eq_true (1 : UInt64)), hmode]; dsimp only
  rw [decodeDigest64_digest64Bytes, Option.bind_some, hsc]; rfl

theorem dbR1OfStGen_eq_zk {ctx : WhirQromGenCtx} {D : WhirQromX → Option WhirQromY}
    (hmode : ctx.p.mode = .zk)
    {st0 root0 dM st1 : Digest64} {y1 : WhirQromY} {p1 : ℕ} {mt ρ γ z0 z1 : GoldilocksExt5}
    (hA : dbAbsorbInfo D st1 = some (1, st0, digest64PairBytes root0 dM, y1))
    (hmt : dbPreimageExt5 D .whirSumcheck dM = some mt)
    (hsc : xofScanFourExt5 (xofWords fun i : Fin 24 => y1 i.succ) 0 = some (p1, ρ, γ, z0, z1)) :
    dbR1OfStGen ctx D st1 = some ⟨root0, some mt, some ρ, γ, z0, z1⟩ := by
  unfold dbR1OfStGen; rw [hA, Option.bind_some]; dsimp only
  rw [ite_eq_left (beq_self_eq_true (1 : UInt64)), hmode]; dsimp only
  rw [decodeDigest64Pair_eq, Option.bind_some, hmt, Option.bind_some, hsc]; rfl

theorem dbR2OfStGen_eq {ctx : WhirQromGenCtx} {D : WhirQromX → Option WhirQromY}
    {st1 d0 d1 st2 : Digest64} {r1 : R1State} {v0 v1 comb : GoldilocksExt5} {y2 : WhirQromY} {p2 : ℕ}
    (hA : dbAbsorbInfo D st2 = some (2, st1, digest64PairBytes d0 d1, y2))
    (hr1 : dbR1OfStGen ctx D st1 = some r1)
    (hv0 : dbPreimageExt5 D .whirOod d0 = some v0)
    (hv1 : dbPreimageExt5 D .whirOod d1 = some v1)
    (hsc : xofScanExt5 (xofWords fun i : Fin 24 => y2 i.succ) 0 = some (p2, comb)) :
    dbR2OfStGen ctx D st2 = some ⟨r1, v0, v1, comb⟩ := by
  unfold dbR2OfStGen; rw [hA, Option.bind_some]; dsimp only
  rw [ite_eq_left (beq_self_eq_true (2 : UInt64)), decodeDigest64Pair_eq, Option.bind_some,
    hr1, Option.bind_some, hv0, Option.bind_some, hv1, Option.bind_some, hsc]; rfl

theorem dbR3OfStGen_eq {ctx : WhirQromGenCtx} {D : WhirQromX → Option WhirQromY}
    {st2 dSc st3 : Digest64} {r2 : R2State} {c0 c2 α0 : GoldilocksExt5} {y3 : WhirQromY} {p3 : ℕ}
    (hA : dbAbsorbInfo D st3 = some (3, st2, digest64Bytes dSc, y3))
    (hr2 : dbR2OfStGen ctx D st2 = some r2)
    (hSc : dbPreimageSc D dSc = some (c0, c2))
    (hsc : xofScanExt5 (xofWords fun i : Fin 24 => y3 i.succ) 0 = some (p3, α0)) :
    dbR3OfStGen ctx D st3 = some ⟨r2, c0, c2, α0⟩ := by
  unfold dbR3OfStGen; rw [hA, Option.bind_some]; dsimp only
  rw [ite_eq_left (beq_self_eq_true (3 : UInt64)), decodeDigest64_digest64Bytes, Option.bind_some,
    hr2, Option.bind_some, hSc, Option.bind_some, hsc]; rfl

theorem dbR4OfStGen_eq {ctx : WhirQromGenCtx} {D : WhirQromX → Option WhirQromY}
    {st3 dSc st4 : Digest64} {r3 : R3State} {c0 c2 α1 : GoldilocksExt5} {y4 : WhirQromY} {p4 : ℕ}
    (hA : dbAbsorbInfo D st4 = some (4, st3, digest64Bytes dSc, y4))
    (hr3 : dbR3OfStGen ctx D st3 = some r3)
    (hSc : dbPreimageSc D dSc = some (c0, c2))
    (hsc : xofScanExt5 (xofWords fun i : Fin 24 => y4 i.succ) 0 = some (p4, α1)) :
    dbR4OfStGen ctx D st4 = some ⟨r3, c0, c2, α1⟩ := by
  unfold dbR4OfStGen; rw [hA, Option.bind_some]; dsimp only
  rw [ite_eq_left (beq_self_eq_true (4 : UInt64)), decodeDigest64_digest64Bytes, Option.bind_some,
    hr3, Option.bind_some, hSc, Option.bind_some, hsc]; rfl

theorem dbR5OfStGen_eq {ctx : WhirQromGenCtx} {D : WhirQromX → Option WhirQromY}
    {st4 dSc st5 : Digest64} {r4 : R4State} {c0 c2 α2 : GoldilocksExt5} {y5 : WhirQromY} {p5 : ℕ}
    (hA : dbAbsorbInfo D st5 = some (5, st4, digest64Bytes dSc, y5))
    (hr4 : dbR4OfStGen ctx D st4 = some r4)
    (hSc : dbPreimageSc D dSc = some (c0, c2))
    (hsc : xofScanExt5 (xofWords fun i : Fin 24 => y5 i.succ) 0 = some (p5, α2)) :
    dbR5OfStGen ctx D st5 = some ⟨r4, c0, c2, α2⟩ := by
  unfold dbR5OfStGen; rw [hA, Option.bind_some]; dsimp only
  rw [ite_eq_left (beq_self_eq_true (5 : UInt64)), decodeDigest64_digest64Bytes, Option.bind_some,
    hr4, Option.bind_some, hSc, Option.bind_some, hsc]; rfl

theorem dbR6OfStGen_eq {ctx : WhirQromGenCtx} {D : WhirQromX → Option WhirQromY}
    {st5 root1 st6 : Digest64} {r5 : R5State} {z0 z1 : GoldilocksExt5} {y6 : WhirQromY} {p6 : ℕ}
    (hA : dbAbsorbInfo D st6 = some (6, st5, digest64Bytes root1, y6))
    (hr5 : dbR5OfStGen ctx D st5 = some r5)
    (hsc : xofScanTwoExt5 (xofWords fun i : Fin 24 => y6 i.succ) 0 = some (p6, z0, z1)) :
    dbR6OfStGen ctx D st6 = some ⟨r5, root1, z0, z1⟩ := by
  unfold dbR6OfStGen; rw [hA, Option.bind_some]; dsimp only
  rw [ite_eq_left (beq_self_eq_true (6 : UInt64)), decodeDigest64_digest64Bytes, Option.bind_some,
    hr5, Option.bind_some, hsc]; rfl

theorem dbR7OfStGen_eq {ctx : WhirQromGenCtx} {D : WhirQromX → Option WhirQromY}
    {st6 d0 d1 st7 : Digest64} {r6 : R6State} {v0 v1 : GoldilocksExt5} {y7 : WhirQromY}
    (hA : dbAbsorbInfo D st7 = some (7, st6, digest64PairBytes d0 d1, y7))
    (hr6 : dbR6OfStGen ctx D st6 = some r6)
    (hv0 : dbPreimageExt5 D .whirOod d0 = some v0)
    (hv1 : dbPreimageExt5 D .whirOod d1 = some v1) :
    dbR7OfStGen ctx D st7 = some ⟨r6, v0, v1⟩ := by
  unfold dbR7OfStGen; rw [hA, Option.bind_some]; dsimp only
  rw [ite_eq_left (beq_self_eq_true (7 : UInt64)), decodeDigest64Pair_eq, Option.bind_some,
    hr6, Option.bind_some, hv0, Option.bind_some, hv1, Option.map_some]

theorem dbR8EntryGen_eq {ctx : WhirQromGenCtx} {D : WhirQromX → Option WhirQromY}
    (hm : 1 ≤ ctx.numRounds) (hlog : ctx.logLeaves0 < 64) (hq : (ctx.rcAt 0).numQueries + 60 ≤ 192)
    {st7 dPow st8 : Digest64} {nonce : UInt64} {r7 : R7State} {y8 yPow : WhirQromY}
    {p8 : ℕ} {sr : GoldilocksExt5}
    (hA : dbAbsorbInfo D st8 = some (8, st7, digest64Bytes dPow, y8))
    (hr7 : dbR7OfStGen ctx D st7 = some r7)
    (hPow : dbPowInfo D dPow = some (nonce, st7, yPow))
    (hsc : xofScanExt5 (xofWords fun i : Fin 24 => yPow i.succ) (ctx.rcAt 0).numQueries = some (p8, sr)) :
    let ws := xofWords fun i : Fin 24 => yPow i.succ
    let srM := GoldilocksExt5.toModel sr
    let w₀ := dbRound0WordGen ctx D r7.r6.r5.r4.r3.r2.r1
    let α0M := GoldilocksExt5.toModel r7.r6.r5.r4.r3.α0
    let α1M := GoldilocksExt5.toModel r7.r6.r5.r4.α1
    let α2M := GoldilocksExt5.toModel r7.r6.r5.α2
    let w₁ := foldWordStep α0M w₀ (cosetRep1 ctx.logDom0 ctx.logLeaves0)
    let w₂ := foldWordStep α1M w₁ (cosetRep2 ctx.logDom0 ctx.logLeaves0)
    let w₃ := foldWordStep α2M w₂ (cosetRep3 ctx.logDom0 ctx.logLeaves0)
    let wt0 := whirWeight0 (ctx.evalPt3 hm)
      (GoldilocksExt5.toModel r7.r6.r5.r4.r3.r2.combRand)
      (GoldilocksExt5.toModel r7.r6.r5.r4.r3.r2.r1.ood0Pt0)
      (GoldilocksExt5.toModel r7.r6.r5.r4.r3.r2.r1.ood0Pt1)
    let wt3 := foldFirst α2M (foldFirst α1M (foldFirst α0M wt0))
    let qPts : Fin (ctx.rcAt 0).numQueries → Fp5Model := fun j =>
      cosetDom3Pt ctx.logDom0 ctx.logLeaves0
        ⟨maskQueryWord ctx.logLeaves0 (ws ⟨j.val, by omega⟩), maskQueryWord_lt hlog _⟩
    dbRoundEntryGen ctx 1 D st8 = some
      ⟨r7.r6.root1,
       whirWeightShift wt3 srM (GoldilocksExt5.toModel r7.r6.ood1Pt0)
         (GoldilocksExt5.toModel r7.r6.ood1Pt1) qPts,
       r7.r6.r5.claim3Gen ctx + srM * GoldilocksExt5.toModel r7.ood1Val0 +
         srM ^ 2 * GoldilocksExt5.toModel r7.ood1Val1 +
         ∑ j : Fin (ctx.rcAt 0).numQueries, srM ^ (3 + j.val) * w₃ (qPts j)⟩ := by
  unfold dbRoundEntryGen dbR8EntryGen
  rw [dite_eq_left hm, dite_eq_left hlog, dite_eq_left hq, hA, Option.bind_some]; dsimp only
  rw [ite_eq_left (beq_self_eq_true (8 : UInt64)), decodeDigest64_digest64Bytes,
    Option.bind_some, hr7, Option.bind_some, hPow, Option.bind_some]
  change (xofScanExt5 (xofWords fun i : Fin 24 => yPow i.succ) (ctx.rcAt 0).numQueries).map _ = _
  rw [hsc]; rfl

theorem dbInterNextEntryGen_eq {ctx : WhirQromGenCtx} {k : ℕ} {mOut : ℕ}
    {entryOf : (WhirQromX → Option WhirQromY) → Digest64 → Option (RoundEntryState (mOut + 3))}
    {rBase : UInt64} {D : WhirQromX → Option WhirQromY}
    (hlog : ctx.logLeavesAt k < 64) (hq : (ctx.rcAt k).numQueries + 60 ≤ 192)
    {stPrev dPow st : Digest64} {nonce : UInt64} {s5 : InterOodValState mOut}
    {yAbs yPow : WhirQromY} {p : ℕ} {sr : GoldilocksExt5}
    (hA : dbAbsorbInfo D st = some (rBase + 6, stPrev, digest64Bytes dPow, yAbs))
    (hs5 : dbInterOodVal entryOf rBase D stPrev = some s5)
    (hPow : dbPowInfo D dPow = some (nonce, stPrev, yPow))
    (hsc : xofScanExt5 (xofWords fun i : Fin 24 => yPow i.succ) (ctx.rcAt k).numQueries = some (p, sr)) :
    let ws := xofWords fun i : Fin 24 => yPow i.succ
    let srM := GoldilocksExt5.toModel sr
    let w₀ := dbExtractRoundWord D ctx.pAct k s5.s4.s3.s2.s1.entry.root
    let α0M := GoldilocksExt5.toModel s5.s4.s3.s2.s1.α0
    let α1M := GoldilocksExt5.toModel s5.s4.s3.s2.α1
    let α2M := GoldilocksExt5.toModel s5.s4.s3.α2
    let w₁ := foldWordStep α0M w₀ (cosetRep1 (ctx.logDomAt k) (ctx.logLeavesAt k))
    let w₂ := foldWordStep α1M w₁ (cosetRep2 (ctx.logDomAt k) (ctx.logLeavesAt k))
    let w₃ := foldWordStep α2M w₂ (cosetRep3 (ctx.logDomAt k) (ctx.logLeavesAt k))
    let qPts : Fin (ctx.rcAt k).numQueries → Fp5Model := fun j =>
      cosetDom3Pt (ctx.logDomAt k) (ctx.logLeavesAt k)
        ⟨maskQueryWord (ctx.logLeavesAt k) (ws ⟨j.val, by omega⟩), maskQueryWord_lt hlog _⟩
    dbInterNextEntryGen ctx k entryOf rBase D st = some
      ⟨s5.s4.nextRoot,
       whirWeightShift s5.s4.s3.wt3 srM (GoldilocksExt5.toModel s5.s4.oodPt0)
         (GoldilocksExt5.toModel s5.s4.oodPt1) qPts,
       s5.s4.s3.claim3 + srM * GoldilocksExt5.toModel s5.oodVal0 +
         srM ^ 2 * GoldilocksExt5.toModel s5.oodVal1 +
         ∑ j : Fin (ctx.rcAt k).numQueries, srM ^ (3 + j.val) * w₃ (qPts j)⟩ := by
  unfold dbInterNextEntryGen
  rw [dite_eq_left hlog, dite_eq_left hq, hA, Option.bind_some,
    ite_eq_left (beq_self_eq_true _), decodeDigest64_digest64Bytes, Option.bind_some,
    hs5, Option.bind_some, hPow, Option.bind_some]
  change (xofScanExt5 (xofWords fun i : Fin 24 => yPow i.succ) (ctx.rcAt k).numQueries).map _ = _
  rw [hsc]; rfl

theorem dbRoundEntryGen_succ_eq {ctx : WhirQromGenCtx} {k : ℕ}
    (hk1 : 1 ≤ k) (hkLt : k < ctx.numRounds) (D : WhirQromX → Option WhirQromY) (st : Digest64) :
    dbRoundEntryGen ctx (k + 1) D st =
      dbInterNextEntryGen ctx k (dbEntryAtGen ctx k) (6 * k + 2).toUInt64 D st := by
  cases k with
  | zero => omega
  | succ k' =>
    unfold dbRoundEntryGen
    rw [dite_eq_left hkLt]
    congr 1
    funext D' s
    unfold dbEntryAtGen
    rw [dite_eq_left hkLt]

theorem dbEntryAtGen_eq {ctx : WhirQromGenCtx} {k : ℕ} (hk : k < ctx.numRounds)
    {D : WhirQromX → Option WhirQromY} {st : Digest64} {e : RoundEntryState (ctx.mAt k)}
    (h : dbRoundEntryGen ctx k D st = some e) :
    dbEntryAtGen ctx k D st = some (castRoundEntry (WhirQromGenCtx.OK.mAt_step hk) e) := by
  unfold dbEntryAtGen
  rw [dite_eq_left hk, h, Option.map_some]

theorem dbFinalResGen_eq {ctx : WhirQromGenCtx} {D : WhirQromX → Option WhirQromY}
    {stPrev dRes st : Digest64} {s3 : InterSc3State (ctx.mAt ((ctx.numRounds - 1) + 1))}
    {res : Array GoldilocksExt5} {y : WhirQromY}
    (hA : dbAbsorbInfo D st = some ((6 * ctx.numRounds).toUInt64, stPrev, digest64Bytes dRes, y))
    (hs3 : dbInterSc3 (dbEntryAtGen ctx (ctx.numRounds - 1))
      (6 * (ctx.numRounds - 1) + 2).toUInt64 D stPrev = some s3)
    (hRes : dbPreimageRes D (2 ^ ctx.fln) dRes = some res) :
    dbFinalResGen ctx D st = some ⟨s3, res⟩ := by
  unfold dbFinalResGen; rw [hA, Option.bind_some]; dsimp only
  rw [ite_eq_left (beq_self_eq_true _), decodeDigest64_digest64Bytes,
    Option.bind_some, hs3, Option.bind_some, hRes, Option.map_some]

theorem dbTermStartGen_eq {ctx : WhirQromGenCtx} {D : WhirQromX → Option WhirQromY}
    (hm : 1 ≤ ctx.numRounds)
    {stPrev pend st : Digest64} {rFin : FinalResStateGen ctx} {y : WhirQromY}
    (hA : dbAbsorbInfo D st = some ((6 * ctx.numRounds + 1).toUInt64, stPrev, digest64Bytes pend, y))
    (hrFin : dbFinalResGen ctx D stPrev = some rFin) :
    have hmeq : ctx.mAt ((ctx.numRounds - 1) + 1) = ctx.fln := by
      unfold WhirQromGenCtx.mAt; omega
    dbTermStartGen ctx D st =
      some ⟨fun f => rFin.s3.wt3 (f ∘ finCongr hmeq),
        polyTable ctx.fln (polyOfArrayExt5 rFin.residual), rFin.s3.claim3⟩ := by
  unfold dbTermStartGen; rw [dite_eq_left hm, hA, Option.bind_some]; dsimp only
  rw [ite_eq_left (beq_self_eq_true _), hrFin, Option.map_some]

theorem r8BadQuerySetGen_eq_of_unique {ctx : WhirQromGenCtx} {D : WhirQromX → Option WhirQromY}
    {r7 : R7State} {P₁ : Fp5Model[X]}
    (hP₁L1 : P₁ ∈ dbRoundJohnsonList D ctx.pAct 1 (ctx.rcAt 1) r7.r6.root1)
    (hP₁Ood : P₁.eval (GoldilocksExt5.toModel r7.r6.ood1Pt0) = GoldilocksExt5.toModel r7.ood1Val0)
    (hUniq : ∀ P ∈ dbRoundJohnsonList D ctx.pAct 1 (ctx.rcAt 1) r7.r6.root1,
      P.eval (GoldilocksExt5.toModel r7.r6.ood1Pt0) = GoldilocksExt5.toModel r7.ood1Val0 → P = P₁)
    (hlt : 8 * (Finset.univ.filter fun idx : Fin (2 ^ ctx.logLeaves0) =>
      foldWordStep (GoldilocksExt5.toModel r7.r6.r5.α2)
        (foldWordStep (GoldilocksExt5.toModel r7.r6.r5.r4.α1)
          (foldWordStep (GoldilocksExt5.toModel r7.r6.r5.r4.r3.α0)
            (dbRound0WordGen ctx D r7.r6.r5.r4.r3.r2.r1) (cosetRep1 ctx.logDom0 ctx.logLeaves0))
          (cosetRep2 ctx.logDom0 ctx.logLeaves0))
        (cosetRep3 ctx.logDom0 ctx.logLeaves0)
        (cosetDom3Pt ctx.logDom0 ctx.logLeaves0 idx) =
      P₁.eval (cosetDom3Pt ctx.logDom0 ctx.logLeaves0 idx)).card < (ctx.rcAt 0).cert.thrLo) :
    r8BadQuerySetGen ctx D r7 =
      Finset.univ.filter fun idx : Fin (2 ^ ctx.logLeaves0) =>
        foldWordStep (GoldilocksExt5.toModel r7.r6.r5.α2)
          (foldWordStep (GoldilocksExt5.toModel r7.r6.r5.r4.α1)
            (foldWordStep (GoldilocksExt5.toModel r7.r6.r5.r4.r3.α0)
              (dbRound0WordGen ctx D r7.r6.r5.r4.r3.r2.r1) (cosetRep1 ctx.logDom0 ctx.logLeaves0))
            (cosetRep2 ctx.logDom0 ctx.logLeaves0))
          (cosetRep3 ctx.logDom0 ctx.logLeaves0)
          (cosetDom3Pt ctx.logDom0 ctx.logLeaves0 idx) =
        P₁.eval (cosetDom3Pt ctx.logDom0 ctx.logLeaves0 idx) := by
  classical
  unfold r8BadQuerySetGen r8BadQuerySetAuxGen; dsimp only
  split_ifs with h1 h2
  · rw [hUniq h1.choose h1.choose_spec.1 h1.choose_spec.2]
  · rw [hUniq h1.choose h1.choose_spec.1 h1.choose_spec.2] at h2; exact False.elim (h2 hlt)
  · exact False.elim (h1 ⟨P₁, hP₁L1, hP₁Ood⟩)

theorem interBadQuerySetGen_eq_of_unique {ctx : WhirQromGenCtx} {k kNext : ℕ} {mOut : ℕ}
    {D : WhirQromX → Option WhirQromY} {s5 : InterOodValState mOut} {PNext : Fp5Model[X]}
    (hPL : PNext ∈ dbRoundJohnsonList D ctx.pAct kNext (ctx.rcAt kNext) s5.s4.nextRoot)
    (hPOod : PNext.eval (GoldilocksExt5.toModel s5.s4.oodPt0) = GoldilocksExt5.toModel s5.oodVal0)
    (hUniq : ∀ P ∈ dbRoundJohnsonList D ctx.pAct kNext (ctx.rcAt kNext) s5.s4.nextRoot,
      P.eval (GoldilocksExt5.toModel s5.s4.oodPt0) = GoldilocksExt5.toModel s5.oodVal0 → P = PNext)
    (hlt : 8 * (Finset.univ.filter fun idx : Fin (2 ^ ctx.logLeavesAt k) =>
      foldWordStep (GoldilocksExt5.toModel s5.s4.s3.α2)
        (foldWordStep (GoldilocksExt5.toModel s5.s4.s3.s2.α1)
          (foldWordStep (GoldilocksExt5.toModel s5.s4.s3.s2.s1.α0)
            (dbExtractRoundWord D ctx.pAct k s5.s4.s3.s2.s1.entry.root)
            (cosetRep1 (ctx.logDomAt k) (ctx.logLeavesAt k)))
          (cosetRep2 (ctx.logDomAt k) (ctx.logLeavesAt k)))
        (cosetRep3 (ctx.logDomAt k) (ctx.logLeavesAt k))
        (cosetDom3Pt (ctx.logDomAt k) (ctx.logLeavesAt k) idx) =
      PNext.eval (cosetDom3Pt (ctx.logDomAt k) (ctx.logLeavesAt k) idx)).card <
        (ctx.rcAt k).cert.thrLo) :
    interBadQuerySetGen ctx k kNext D s5 =
      Finset.univ.filter fun idx : Fin (2 ^ ctx.logLeavesAt k) =>
        foldWordStep (GoldilocksExt5.toModel s5.s4.s3.α2)
          (foldWordStep (GoldilocksExt5.toModel s5.s4.s3.s2.α1)
            (foldWordStep (GoldilocksExt5.toModel s5.s4.s3.s2.s1.α0)
              (dbExtractRoundWord D ctx.pAct k s5.s4.s3.s2.s1.entry.root)
              (cosetRep1 (ctx.logDomAt k) (ctx.logLeavesAt k)))
            (cosetRep2 (ctx.logDomAt k) (ctx.logLeavesAt k)))
          (cosetRep3 (ctx.logDomAt k) (ctx.logLeavesAt k))
          (cosetDom3Pt (ctx.logDomAt k) (ctx.logLeavesAt k) idx) =
        PNext.eval (cosetDom3Pt (ctx.logDomAt k) (ctx.logLeavesAt k) idx) := by
  classical
  unfold interBadQuerySetGen interBadQuerySetAuxGen; dsimp only
  split_ifs with h1 h2
  · rw [hUniq h1.choose h1.choose_spec.1 h1.choose_spec.2]
  · rw [hUniq h1.choose h1.choose_spec.1 h1.choose_spec.2] at h2; exact False.elim (h2 hlt)
  · exact False.elim (h1 ⟨PNext, hPL, hPOod⟩)

theorem finalPowBadQuerySetGen_eq {ctx : WhirQromGenCtx} {D : WhirQromX → Option WhirQromY}
    {rFin : FinalResStateGen ctx}
    (hlt : 8 * (Finset.univ.filter fun idx : Fin (2 ^ ctx.logLeavesAt (ctx.numRounds - 1)) =>
      foldWordStep (GoldilocksExt5.toModel rFin.s3.α2)
        (foldWordStep (GoldilocksExt5.toModel rFin.s3.s2.α1)
          (foldWordStep (GoldilocksExt5.toModel rFin.s3.s2.s1.α0)
            (dbExtractRoundWord D ctx.pAct (ctx.numRounds - 1) rFin.s3.s2.s1.entry.root)
            (cosetRep1 (ctx.logDomAt (ctx.numRounds - 1)) (ctx.logLeavesAt (ctx.numRounds - 1))))
          (cosetRep2 (ctx.logDomAt (ctx.numRounds - 1)) (ctx.logLeavesAt (ctx.numRounds - 1))))
        (cosetRep3 (ctx.logDomAt (ctx.numRounds - 1)) (ctx.logLeavesAt (ctx.numRounds - 1)))
        (cosetDom3Pt (ctx.logDomAt (ctx.numRounds - 1)) (ctx.logLeavesAt (ctx.numRounds - 1)) idx) =
      (polyOfArrayExt5 rFin.residual).eval
        (cosetDom3Pt (ctx.logDomAt (ctx.numRounds - 1)) (ctx.logLeavesAt (ctx.numRounds - 1)) idx)).card <
        (ctx.rcAt (ctx.numRounds - 1)).cert.thrLo) :
    finalPowBadQuerySetGen ctx D rFin =
      Finset.univ.filter fun idx : Fin (2 ^ ctx.logLeavesAt (ctx.numRounds - 1)) =>
        foldWordStep (GoldilocksExt5.toModel rFin.s3.α2)
          (foldWordStep (GoldilocksExt5.toModel rFin.s3.s2.α1)
            (foldWordStep (GoldilocksExt5.toModel rFin.s3.s2.s1.α0)
              (dbExtractRoundWord D ctx.pAct (ctx.numRounds - 1) rFin.s3.s2.s1.entry.root)
              (cosetRep1 (ctx.logDomAt (ctx.numRounds - 1)) (ctx.logLeavesAt (ctx.numRounds - 1))))
            (cosetRep2 (ctx.logDomAt (ctx.numRounds - 1)) (ctx.logLeavesAt (ctx.numRounds - 1))))
          (cosetRep3 (ctx.logDomAt (ctx.numRounds - 1)) (ctx.logLeavesAt (ctx.numRounds - 1)))
          (cosetDom3Pt (ctx.logDomAt (ctx.numRounds - 1)) (ctx.logLeavesAt (ctx.numRounds - 1)) idx) =
        (polyOfArrayExt5 rFin.residual).eval
          (cosetDom3Pt (ctx.logDomAt (ctx.numRounds - 1)) (ctx.logLeavesAt (ctx.numRounds - 1)) idx) := by
  classical
  unfold finalPowBadQuerySetGen finalPowBadQuerySetAuxGen; dsimp only
  rw [ite_eq_left hlt]

end Cryptix.CertiWHIR.Qrom

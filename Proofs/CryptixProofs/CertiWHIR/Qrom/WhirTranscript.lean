import CryptixProofs.CertiWHIR.Qrom.WhirBadEvents
import CryptixProofs.CertiWHIR.Qrom.WhirXof

/-!
# Unified Hash-Only QROM Causal Transcript Extraction & 128-bit Bound (`P0-1.B`)

Defines `WhirDbBad ctx D` directly on `D : WhirQromX → Option WhirQromY` (ZERO separate
`.chal` oracle tag!), proves flat per-round causal invariance under fresh inserts
`u 0 ∉ dbTouchedDigests D ∪ keyRefDigests x`, proves per-key `FractionLE ≤ (15 / 16) / 2 ^ 261`,
and discharges the non-monotone Zhandry compressed-oracle 128-bit PQ QROM bound
`whir_qrom_db_bound_128`.
-/

namespace Cryptix.CertiWHIR.Qrom

open Polynomial Finset Cryptix.CertiFRI Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.P3
  Cryptix.CertiFRI.P3.V7 Cryptix.CertiFRI.P3.GoldilocksExt5 Cryptix.CertiFRI.Qrom
  Cryptix.CertiWHIR Cryptix.CertiWHIR.Multilinear Cryptix.CertiWHIR.WhirMCA
  Cryptix.CertiWHIR.Exec.Refines
open scoped BigOperators

/-! ## 1. Flat Causal Preimage Lookups & Single Merkle-Root Invariance Helper -/

/-- Pure flat decoder for a `.whirAbsorb` preimage key (ZERO nested patterns!). -/
noncomputable def absorbKeyInfoOfOpt (o : Option WhirQromX) :
    Option (UInt64 × Digest64 × ByteArray) :=
  match o with
  | none => none
  | some x =>
    match x with
    | .compress _ _ _ => none
    | .hash dom bb =>
      if dom == .whirAbsorb then decodeAbsorbMsg bb.toByteArray else none

/-- Pure flat decoder for a tagged `GoldilocksExt5` preimage key. -/
noncomputable def taggedExt5OfOpt (dom : Blake2bDomain) (o : Option WhirQromX) :
    Option GoldilocksExt5 :=
  match o with
  | none => none
  | some x =>
    match x with
    | .compress _ _ _ => none
    | .hash d bb => if d == dom then decodeExt5Bytes bb.toByteArray else none

/-- Pure flat decoder for a `.whirSumcheck` `(c0, c2)` preimage key. -/
noncomputable def taggedScOfOpt (o : Option WhirQromX) :
    Option (GoldilocksExt5 × GoldilocksExt5) :=
  match o with
  | none => none
  | some x =>
    match x with
    | .compress _ _ _ => none
    | .hash d bb => if d == .whirSumcheck then decodeSumcheckRound bb.toByteArray else none

/-- Look up the unique `.whirAbsorb` entry in `D` whose primary output is `st`. -/
noncomputable def dbAbsorbInfo (D : WhirQromX → Option WhirQromY) (st : Digest64) :
    Option (UInt64 × Digest64 × ByteArray × WhirQromY) :=
  (dbPreimage D st).bind fun x =>
    (absorbKeyInfoOfOpt (some x)).bind fun info =>
      (D x).map fun y => (info.1, info.2.1, info.2.2, y)

noncomputable def dbPreimageExt5 (D : WhirQromX → Option WhirQromY)
    (dom : Blake2bDomain) (d : Digest64) : Option GoldilocksExt5 :=
  taggedExt5OfOpt dom (dbPreimage D d)

noncomputable def dbPreimageSc (D : WhirQromX → Option WhirQromY)
    (d : Digest64) : Option (GoldilocksExt5 × GoldilocksExt5) :=
  taggedScOfOpt (dbPreimage D d)

private theorem dbMerkleChild_mem_mentioned' {D : WhirQromX → Option WhirQromY}
    {par d : Digest64} {idx : ℕ} (h : dbMerkleChild D par idx = some d) :
    d ∈ dbMentionedDigests D := by
  unfold dbMerkleChild at h
  rcases Option.eq_none_or_eq_some (dbPreimage D par) with hp | ⟨x, hp⟩
  · rw [hp] at h; cases h
  · rw [hp] at h
    obtain ⟨y, hy, _⟩ := dbPreimage_eq_some_iff hp
    cases x with
    | hash _ _ => cases h
    | compress dom l r =>
      dsimp only [merkleChildOfOpt] at h
      by_cases hd : (dom == .whirNode) = true
      · rw [ite_eq_left hd] at h
        injection h with hEq
        refine mem_dbMentionedDigests (by rw [hy]; rfl) ?_
        unfold keyRefDigests keyRefList; rw [List.mem_toFinset]
        by_cases hpar : idx % 2 = 0
        · rw [ite_eq_left hpar] at hEq; rw [← hEq]; exact List.mem_cons_self
        · rw [ite_eq_right hpar] at hEq; rw [← hEq]; exact List.mem_cons_of_mem _ List.mem_cons_self
      · rw [ite_eq_right hd] at h; cases h

/-- Unified Merkle leaf invariance under `u 0 ∉ dbTouchedDigests D` and `u 0 ≠ root`! -/
theorem dbExtractMerkleLeaf_update_of_ne_root {D : WhirQromX → Option WhirQromY}
    {xNew : WhirQromX} {u : WhirQromY} {leafDom : Blake2bDomain} {root : Digest64}
    (hNoCol : ¬ DbHasCollision whirObs D) (hxNone : D xNew = none)
    (hu : u 0 ∉ dbTouchedDigests D) (hneR : u 0 ≠ root)
    (logLeaves idx : ℕ) :
    dbExtractMerkleLeaf (Function.update D xNew (some u)) leafDom root logLeaves idx =
    dbExtractMerkleLeaf D leafDom root logLeaves idx := by
  have hneOfNode : ∀ depth i d, dbExtractMerkleNode D root depth i = some d → u 0 ≠ d := by
    intro depth i d hnd
    cases depth with
    | zero => simp [dbExtractMerkleNode] at hnd; rw [← hnd]; exact hneR
    | succ d' =>
      unfold dbExtractMerkleNode at hnd
      rcases Option.bind_eq_some_iff.mp hnd with ⟨_, _, hch⟩
      exact fun h => hu (mem_dbTouched_of_mentioned (h ▸ dbMerkleChild_mem_mentioned' hch))
  have hnode : ∀ depth i,
      dbExtractMerkleNode (Function.update D xNew (some u)) root depth i =
      dbExtractMerkleNode D root depth i := by
    intro depth
    induction depth with
    | zero => intro _; rfl
    | succ d ih =>
      intro i
      change (dbExtractMerkleNode (Function.update D xNew (some u)) root d (i / 2)).bind
          (fun par => dbMerkleChild (Function.update D xNew (some u)) par i) =
        (dbExtractMerkleNode D root d (i / 2)).bind (fun par => dbMerkleChild D par i)
      rw [ih (i / 2)]
      rcases Option.eq_none_or_eq_some (dbExtractMerkleNode D root d (i / 2)) with hp | ⟨par, hp⟩
      · rw [hp, Option.bind_none, Option.bind_none]
      · rw [hp, Option.bind_some, Option.bind_some]
        unfold dbMerkleChild
        rw [dbPreimage_update_of_ne hNoCol hxNone (hneOfNode d (i / 2) par hp)]
  unfold dbExtractMerkleLeaf
  rw [hnode logLeaves idx]
  rcases Option.eq_none_or_eq_some (dbExtractMerkleNode D root logLeaves idx) with hn | ⟨ld, hn⟩
  · rw [hn, Option.bind_none, Option.bind_none]
  · rw [hn, Option.bind_some, Option.bind_some,
      dbPreimage_update_of_ne hNoCol hxNone (hneOfNode logLeaves idx ld hn)]

theorem dbExtractBaseCol_update_of_ne_root {D : WhirQromX → Option WhirQromY}
    {xNew : WhirQromX} {u : WhirQromY} {leafDom : Blake2bDomain} {root0 : Digest64}
    (hNoCol : ¬ DbHasCollision whirObs D) (hxNone : D xNew = none)
    (hu : u 0 ∉ dbTouchedDigests D) (hneR : u 0 ≠ root0)
    (logDom logLeaves numBaseCols saltBytes colIdx : ℕ) :
    dbExtractBaseCol (Function.update D xNew (some u)) leafDom root0 logDom logLeaves
      numBaseCols saltBytes colIdx =
    dbExtractBaseCol D leafDom root0 logDom logLeaves numBaseCols saltBytes colIdx := by
  classical
  funext x; unfold dbExtractBaseCol
  split_ifs with h
  · rw [dbExtractMerkleLeaf_update_of_ne_root hNoCol hxNone hu hneR]
  · rfl

theorem dbExtractZkMaskCol_update_of_ne_root {D : WhirQromX → Option WhirQromY}
    {xNew : WhirQromX} {u : WhirQromY} {p : WhirParams} {root0 : Digest64}
    (hNoCol : ¬ DbHasCollision whirObs D) (hxNone : D xNew = none)
    (hu : u 0 ∉ dbTouchedDigests D) (hneR : u 0 ≠ root0) :
    dbExtractZkMaskCol (Function.update D xNew (some u)) p root0 =
    dbExtractZkMaskCol D p root0 := by
  classical
  funext x; unfold dbExtractZkMaskCol; dsimp only
  split_ifs with h
  · rw [dbExtractMerkleLeaf_update_of_ne_root hNoCol hxNone hu hneR]
  · rfl

theorem dbRound1JohnsonList_update_of_ne_root {D : WhirQromX → Option WhirQromY}
    {xNew : WhirQromX} {u : WhirQromY} {pAct : WhirParams} {rc1 : WhirMCA.WhirRoundCert}
    {root1 : Digest64}
    (hNoCol : ¬ DbHasCollision whirObs D) (hxNone : D xNew = none)
    (hu : u 0 ∉ dbTouchedDigests D) (hneR : u 0 ≠ root1) :
    dbRound1JohnsonList (Function.update D xNew (some u)) pAct rc1 root1 =
    dbRound1JohnsonList D pAct rc1 root1 := by
  classical
  unfold dbRound1JohnsonList; congr 1; funext x; unfold dbExtractRound1Word; dsimp only
  split_ifs with h
  · rw [dbExtractMerkleLeaf_update_of_ne_root hNoCol hxNone hu hneR]
  · rfl

private theorem mem_keyRefAbsorbAux_st (st : Digest64) (o1 : Option Digest64)
    (o2 : Option (Digest64 × Digest64)) : st ∈ keyRefAbsorbAux st o1 o2 := by
  cases o1 with
  | some _ => simp [keyRefAbsorbAux]
  | none => cases o2 <;> simp [keyRefAbsorbAux]

private theorem mem_keyRefAbsorbAux_some1 (st d0 : Digest64) (o2 : Option (Digest64 × Digest64)) :
    d0 ∈ keyRefAbsorbAux st (some d0) o2 := by simp [keyRefAbsorbAux]

private theorem mem_keyRefAbsorbAux_some2 (st d0 d1 : Digest64) :
    d0 ∈ keyRefAbsorbAux st none (some (d0, d1)) ∧ d1 ∈ keyRefAbsorbAux st none (some (d0, d1)) := by
  simp [keyRefAbsorbAux]

private theorem decodeDigest64_none_of_pair {pend : ByteArray} {d0 d1 : Digest64}
    (hd01 : decodeDigest64Pair pend = some (d0, d1)) :
    decodeDigest64 pend = none := by
  classical
  have hs2 : pend.size = 128 := by
    unfold decodeDigest64Pair at hd01
    by_cases hex2 : ∃ p : Digest64 × Digest64, digest64PairBytes p.1 p.2 = pend
    · rw [← hex2.choose_spec, digest64PairBytes_size]
    · rw [dite_eq_right hex2] at hd01; cases hd01
  unfold decodeDigest64
  rw [dite_eq_right]
  rintro ⟨d, hd⟩
  have hs1 : pend.size = 64 := by rw [← hd, digest64Bytes_size]
  omega

theorem dbAbsorbInfo_mem_mentioned {D : WhirQromX → Option WhirQromY}
    {st stPrev : Digest64} {r : UInt64} {pend : ByteArray} {y : WhirQromY}
    (h : dbAbsorbInfo D st = some (r, stPrev, pend, y)) :
    stPrev ∈ dbMentionedDigests D ∧
    (∀ d0, decodeDigest64 pend = some d0 → d0 ∈ dbMentionedDigests D) ∧
    (∀ d0 d1, decodeDigest64Pair pend = some (d0, d1) →
      d0 ∈ dbMentionedDigests D ∧ d1 ∈ dbMentionedDigests D) := by
  unfold dbAbsorbInfo at h
  rcases Option.bind_eq_some_iff.mp h with ⟨x, hpre, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨r', stP', pend'⟩, hinfo, h⟩
  rcases Option.map_eq_some_iff.mp h with ⟨y', hy', hEq⟩
  simp only [Prod.mk.injEq] at hEq
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hEq
  have hxSome : (D x).isSome = true := by rw [hy']; rfl
  cases x with
  | compress _ _ _ => cases hinfo
  | hash dom bb =>
    dsimp only [absorbKeyInfoOfOpt] at hinfo
    by_cases hdom : (dom == .whirAbsorb) = true
    · rw [ite_eq_left hdom] at hinfo
      have href : ∀ d ∈ keyRefAbsorbAux stP' (decodeDigest64 pend') (decodeDigest64Pair pend'),
          d ∈ dbMentionedDigests D := fun d hd => by
        refine mem_dbMentionedDigests hxSome ?_
        dsimp only [keyRefDigests, keyRefList]
        rw [List.mem_toFinset, ite_eq_left hdom]
        unfold keyRefAbsorbOpt; rw [hinfo]; exact hd
      refine ⟨href stP' (mem_keyRefAbsorbAux_st _ _ _), ?_, ?_⟩
      · intro d0 hd0
        refine href d0 ?_; rw [hd0]; exact mem_keyRefAbsorbAux_some1 _ _ _
      · intro d0 d1 hd01
        have hnone1 := decodeDigest64_none_of_pair hd01
        refine ⟨href d0 ?_, href d1 ?_⟩
        · rw [hnone1, hd01]; exact (mem_keyRefAbsorbAux_some2 _ _ _).1
        · rw [hnone1, hd01]; exact (mem_keyRefAbsorbAux_some2 _ _ _).2
    · rw [ite_eq_right hdom] at hinfo; cases hinfo

theorem dbAbsorbInfo_update_of_ne {D : WhirQromX → Option WhirQromY}
    {xNew : WhirQromX} {u : WhirQromY} {st : Digest64}
    (hNoCol : ¬ DbHasCollision whirObs D) (hxNone : D xNew = none) (hne : u 0 ≠ st) :
    dbAbsorbInfo (Function.update D xNew (some u)) st = dbAbsorbInfo D st := by
  unfold dbAbsorbInfo
  rw [dbPreimage_update_of_ne hNoCol hxNone hne]
  rcases Option.eq_none_or_eq_some (dbPreimage D st) with hp | ⟨x, hp⟩
  · rw [hp, Option.bind_none, Option.bind_none]
  · rw [hp, Option.bind_some, Option.bind_some]
    obtain ⟨y, hy, _⟩ := dbPreimage_eq_some_iff hp
    have hneX : x ≠ xNew := fun h => by rw [h, hxNone] at hy; cases hy
    rcases Option.eq_none_or_eq_some (absorbKeyInfoOfOpt (some x)) with hi | ⟨info, hi⟩
    · rw [hi, Option.bind_none, Option.bind_none]
    · rw [hi, Option.bind_some, Option.bind_some, Function.update_of_ne hneX]

theorem dbPreimageExt5_update_of_ne {D : WhirQromX → Option WhirQromY}
    {xNew : WhirQromX} {u : WhirQromY} {dom : Blake2bDomain} {d : Digest64}
    (hNoCol : ¬ DbHasCollision whirObs D) (hxNone : D xNew = none) (hne : u 0 ≠ d) :
    dbPreimageExt5 (Function.update D xNew (some u)) dom d = dbPreimageExt5 D dom d := by
  unfold dbPreimageExt5; rw [dbPreimage_update_of_ne hNoCol hxNone hne]

theorem dbPreimageSc_update_of_ne {D : WhirQromX → Option WhirQromY}
    {xNew : WhirQromX} {u : WhirQromY} {d : Digest64}
    (hNoCol : ¬ DbHasCollision whirObs D) (hxNone : D xNew = none) (hne : u 0 ≠ d) :
    dbPreimageSc (Function.update D xNew (some u)) d = dbPreimageSc D d := by
  unfold dbPreimageSc; rw [dbPreimage_update_of_ne hNoCol hxNone hne]

/-! ## 2. Causal Transcript States (`R1State`..`R7State`) & Backward Extractors -/

structure R1State where
  root0 : Digest64
  maskTargetOpt : Option GoldilocksExt5
  zookRhoOpt : Option GoldilocksExt5
  batchGamma : GoldilocksExt5
  ood0Pt0 : GoldilocksExt5
  ood0Pt1 : GoldilocksExt5

structure R2State where
  r1 : R1State
  ood0Val0 : GoldilocksExt5
  ood0Val1 : GoldilocksExt5
  combRand : GoldilocksExt5

structure R3State where
  r2 : R2State
  c0_0 : GoldilocksExt5
  c2_0 : GoldilocksExt5
  α0 : GoldilocksExt5

structure R4State where
  r3 : R3State
  c0_1 : GoldilocksExt5
  c2_1 : GoldilocksExt5
  α1 : GoldilocksExt5

structure R5State where
  r4 : R4State
  c0_2 : GoldilocksExt5
  c2_2 : GoldilocksExt5
  α2 : GoldilocksExt5

structure R6State where
  r5 : R5State
  root1 : Digest64
  ood1Pt0 : GoldilocksExt5
  ood1Pt1 : GoldilocksExt5

structure R7State where
  r6 : R6State
  ood1Val0 : GoldilocksExt5
  ood1Val1 : GoldilocksExt5

noncomputable def R1State.batchedClaim (ctx : WhirQromCtx) (r1 : R1State) : Fp5Model :=
  let bt := ∑ c : Fin 20, ctx.targets c * (GoldilocksExt5.toModel r1.batchGamma) ^ c.val
  match r1.zookRhoOpt, r1.maskTargetOpt with
  | some ρ, some mt => bt + GoldilocksExt5.toModel mt * GoldilocksExt5.toModel ρ
  | _, _ => bt

noncomputable def R2State.claim0 (ctx : WhirQromCtx) (r2 : R2State) : Fp5Model :=
  r2.r1.batchedClaim ctx +
  GoldilocksExt5.toModel r2.combRand * GoldilocksExt5.toModel r2.ood0Val0 +
  (GoldilocksExt5.toModel r2.combRand) ^ 2 * GoldilocksExt5.toModel r2.ood0Val1

noncomputable def R3State.claim1 (ctx : WhirQromCtx) (r3 : R3State) : Fp5Model :=
  (proverScPoly (r3.r2.claim0 ctx) (GoldilocksExt5.toModel r3.c0_0)
    (GoldilocksExt5.toModel r3.c2_0)).eval (GoldilocksExt5.toModel r3.α0)

noncomputable def R4State.claim2 (ctx : WhirQromCtx) (r4 : R4State) : Fp5Model :=
  (proverScPoly (r4.r3.claim1 ctx) (GoldilocksExt5.toModel r4.c0_1)
    (GoldilocksExt5.toModel r4.c2_1)).eval (GoldilocksExt5.toModel r4.α1)

noncomputable def R5State.claim3 (ctx : WhirQromCtx) (r5 : R5State) : Fp5Model :=
  (proverScPoly (r5.r4.claim2 ctx) (GoldilocksExt5.toModel r5.c0_2)
    (GoldilocksExt5.toModel r5.c2_2)).eval (GoldilocksExt5.toModel r5.α2)

/-- Combined Round-0 received word `w₀` extracted deterministically from `(ctx, D, r1)`. -/
noncomputable def dbRound0Word (ctx : WhirQromCtx) (D : WhirQromX → Option WhirQromY)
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

theorem dbRound0Word_update_of_not_touched {ctx : WhirQromCtx}
    {D : WhirQromX → Option WhirQromY} {xNew : WhirQromX} {u : WhirQromY} {r1 : R1State}
    (hNoCol : ¬ DbHasCollision whirObs D) (hxNone : D xNew = none)
    (hu : u 0 ∉ dbTouchedDigests D) (hroot : r1.root0 ∈ dbMentionedDigests D) :
    dbRound0Word ctx (Function.update D xNew (some u)) r1 = dbRound0Word ctx D r1 := by
  have htr : dbExtractTransCols (Function.update D xNew (some u)) ctx.p r1.root0 =
      dbExtractTransCols D ctx.p r1.root0 := by
    funext c; exact dbExtractBaseCol_update_of_not_touched hNoCol hxNone hu hroot _ _ _ _ _
  have hzk : dbExtractZkCols (Function.update D xNew (some u)) ctx.p r1.root0 =
      dbExtractZkCols D ctx.p r1.root0 := by
    funext c; exact dbExtractBaseCol_update_of_not_touched hNoCol hxNone hu hroot _ _ _ _ _
  have hmk : dbExtractZkMaskCol (Function.update D xNew (some u)) ctx.p r1.root0 =
      dbExtractZkMaskCol D ctx.p r1.root0 :=
    dbExtractZkMaskCol_update_of_not_touched hNoCol hxNone hu hroot
  funext x
  unfold dbRound0Word
  rw [htr, hzk, hmk]

noncomputable def dbR1OfSt (ctx : WhirQromCtx) (D : WhirQromX → Option WhirQromY)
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

noncomputable def dbR2OfSt (ctx : WhirQromCtx) (D : WhirQromX → Option WhirQromY)
    (st2 : Digest64) : Option R2State :=
  (dbAbsorbInfo D st2).bind fun info =>
    if info.1 == 2 then
      (decodeDigest64Pair info.2.2.1).bind fun pair =>
        (dbR1OfSt ctx D info.2.1).bind fun r1 =>
          (dbPreimageExt5 D .whirOod pair.1).bind fun v0 =>
            (dbPreimageExt5 D .whirOod pair.2).bind fun v1 =>
              let ws := xofWords fun i : Fin 24 => info.2.2.2 i.succ
              (xofScanExt5 ws 0).map fun res => ⟨r1, v0, v1, res.2⟩
    else none

noncomputable def dbR3OfSt (ctx : WhirQromCtx) (D : WhirQromX → Option WhirQromY)
    (st3 : Digest64) : Option R3State :=
  (dbAbsorbInfo D st3).bind fun info =>
    if info.1 == 3 then
      (decodeDigest64 info.2.2.1).bind fun dSc =>
        (dbR2OfSt ctx D info.2.1).bind fun r2 =>
          (dbPreimageSc D dSc).bind fun sc =>
            let ws := xofWords fun i : Fin 24 => info.2.2.2 i.succ
            (xofScanExt5 ws 0).map fun res => ⟨r2, sc.1, sc.2, res.2⟩
    else none

noncomputable def dbR4OfSt (ctx : WhirQromCtx) (D : WhirQromX → Option WhirQromY)
    (st4 : Digest64) : Option R4State :=
  (dbAbsorbInfo D st4).bind fun info =>
    if info.1 == 4 then
      (decodeDigest64 info.2.2.1).bind fun dSc =>
        (dbR3OfSt ctx D info.2.1).bind fun r3 =>
          (dbPreimageSc D dSc).bind fun sc =>
            let ws := xofWords fun i : Fin 24 => info.2.2.2 i.succ
            (xofScanExt5 ws 0).map fun res => ⟨r3, sc.1, sc.2, res.2⟩
    else none

noncomputable def dbR5OfSt (ctx : WhirQromCtx) (D : WhirQromX → Option WhirQromY)
    (st5 : Digest64) : Option R5State :=
  (dbAbsorbInfo D st5).bind fun info =>
    if info.1 == 5 then
      (decodeDigest64 info.2.2.1).bind fun dSc =>
        (dbR4OfSt ctx D info.2.1).bind fun r4 =>
          (dbPreimageSc D dSc).bind fun sc =>
            let ws := xofWords fun i : Fin 24 => info.2.2.2 i.succ
            (xofScanExt5 ws 0).map fun res => ⟨r4, sc.1, sc.2, res.2⟩
    else none

noncomputable def dbR6OfSt (ctx : WhirQromCtx) (D : WhirQromX → Option WhirQromY)
    (st6 : Digest64) : Option R6State :=
  (dbAbsorbInfo D st6).bind fun info =>
    if info.1 == 6 then
      (decodeDigest64 info.2.2.1).bind fun root1 =>
        (dbR5OfSt ctx D info.2.1).bind fun r5 =>
          let ws := xofWords fun i : Fin 24 => info.2.2.2 i.succ
          (xofScanTwoExt5 ws 0).map fun res => ⟨r5, root1, res.2.1, res.2.2⟩
    else none

noncomputable def dbR7OfSt (ctx : WhirQromCtx) (D : WhirQromX → Option WhirQromY)
    (st7 : Digest64) : Option R7State :=
  (dbAbsorbInfo D st7).bind fun info =>
    if info.1 == 7 then
      (decodeDigest64Pair info.2.2.1).bind fun pair =>
        (dbR6OfSt ctx D info.2.1).bind fun r6 =>
          (dbPreimageExt5 D .whirOod pair.1).bind fun v0 =>
            (dbPreimageExt5 D .whirOod pair.2).map fun v1 => ⟨r6, v0, v1⟩
    else none

theorem dbR1OfSt_root0_mem {ctx : WhirQromCtx} {D : WhirQromX → Option WhirQromY}
    {st1 : Digest64} {r1 : R1State} (h : dbR1OfSt ctx D st1 = some r1) :
    r1.root0 ∈ dbMentionedDigests D := by
  unfold dbR1OfSt at h
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨r, stP, pend, y⟩, hinfo, h⟩
  split_ifs at h
  have hmem := dbAbsorbInfo_mem_mentioned hinfo
  cases hm : ctx.p.mode <;> simp only [hm] at h
  · rcases Option.bind_eq_some_iff.mp h with ⟨root0, hd, h⟩
    rcases Option.map_eq_some_iff.mp h with ⟨_, _, rfl⟩
    exact hmem.2.1 root0 hd
  · rcases Option.bind_eq_some_iff.mp h with ⟨⟨root0, dMask⟩, hd, h⟩
    rcases Option.bind_eq_some_iff.mp h with ⟨_, _, h⟩
    rcases Option.map_eq_some_iff.mp h with ⟨_, _, rfl⟩
    exact (hmem.2.2 root0 dMask hd).1

theorem dbR2OfSt_root0_mem {ctx : WhirQromCtx} {D : WhirQromX → Option WhirQromY}
    {st2 : Digest64} {r2 : R2State} (h : dbR2OfSt ctx D st2 = some r2) :
    r2.r1.root0 ∈ dbMentionedDigests D := by
  unfold dbR2OfSt at h
  rcases Option.bind_eq_some_iff.mp h with ⟨_, _, h⟩; split_ifs at h
  rcases Option.bind_eq_some_iff.mp h with ⟨_, _, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨r1, hr1, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨_, _, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨_, _, h⟩
  rcases Option.map_eq_some_iff.mp h with ⟨_, _, rfl⟩
  exact dbR1OfSt_root0_mem hr1

theorem dbR3OfSt_root0_mem {ctx : WhirQromCtx} {D : WhirQromX → Option WhirQromY}
    {st3 : Digest64} {r3 : R3State} (h : dbR3OfSt ctx D st3 = some r3) :
    r3.r2.r1.root0 ∈ dbMentionedDigests D := by
  unfold dbR3OfSt at h
  rcases Option.bind_eq_some_iff.mp h with ⟨_, _, h⟩; split_ifs at h
  rcases Option.bind_eq_some_iff.mp h with ⟨_, _, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨r2, hr2, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨_, _, h⟩
  rcases Option.map_eq_some_iff.mp h with ⟨_, _, rfl⟩
  exact dbR2OfSt_root0_mem hr2

theorem dbR4OfSt_root0_mem {ctx : WhirQromCtx} {D : WhirQromX → Option WhirQromY}
    {st4 : Digest64} {r4 : R4State} (h : dbR4OfSt ctx D st4 = some r4) :
    r4.r3.r2.r1.root0 ∈ dbMentionedDigests D := by
  unfold dbR4OfSt at h
  rcases Option.bind_eq_some_iff.mp h with ⟨_, _, h⟩; split_ifs at h
  rcases Option.bind_eq_some_iff.mp h with ⟨_, _, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨r3, hr3, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨_, _, h⟩
  rcases Option.map_eq_some_iff.mp h with ⟨_, _, rfl⟩
  exact dbR3OfSt_root0_mem hr3

theorem dbR5OfSt_root0_mem {ctx : WhirQromCtx} {D : WhirQromX → Option WhirQromY}
    {st5 : Digest64} {r5 : R5State} (h : dbR5OfSt ctx D st5 = some r5) :
    r5.r4.r3.r2.r1.root0 ∈ dbMentionedDigests D := by
  unfold dbR5OfSt at h
  rcases Option.bind_eq_some_iff.mp h with ⟨_, _, h⟩; split_ifs at h
  rcases Option.bind_eq_some_iff.mp h with ⟨_, _, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨r4, hr4, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨_, _, h⟩
  rcases Option.map_eq_some_iff.mp h with ⟨_, _, rfl⟩
  exact dbR4OfSt_root0_mem hr4

theorem dbR6OfSt_roots_mem {ctx : WhirQromCtx} {D : WhirQromX → Option WhirQromY}
    {st6 : Digest64} {r6 : R6State} (h : dbR6OfSt ctx D st6 = some r6) :
    r6.r5.r4.r3.r2.r1.root0 ∈ dbMentionedDigests D ∧ r6.root1 ∈ dbMentionedDigests D := by
  unfold dbR6OfSt at h
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨r, stP, pend, y⟩, hinfo, h⟩; split_ifs at h
  rcases Option.bind_eq_some_iff.mp h with ⟨root1, hd, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨r5, hr5, h⟩
  rcases Option.map_eq_some_iff.mp h with ⟨_, _, rfl⟩
  exact ⟨dbR5OfSt_root0_mem hr5, (dbAbsorbInfo_mem_mentioned hinfo).2.1 root1 hd⟩

theorem dbR7OfSt_roots_mem {ctx : WhirQromCtx} {D : WhirQromX → Option WhirQromY}
    {st7 : Digest64} {r7 : R7State} (h : dbR7OfSt ctx D st7 = some r7) :
    r7.r6.r5.r4.r3.r2.r1.root0 ∈ dbMentionedDigests D ∧ r7.r6.root1 ∈ dbMentionedDigests D := by
  unfold dbR7OfSt at h
  rcases Option.bind_eq_some_iff.mp h with ⟨_, _, h⟩; split_ifs at h
  rcases Option.bind_eq_some_iff.mp h with ⟨_, _, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨r6, hr6, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨_, _, h⟩
  rcases Option.map_eq_some_iff.mp h with ⟨_, _, rfl⟩
  exact dbR6OfSt_roots_mem hr6

theorem dbR1OfSt_update_of_not_touched {ctx : WhirQromCtx} {D : WhirQromX → Option WhirQromY}
    {xNew : WhirQromX} {u : WhirQromY} {st1 : Digest64}
    (hNoCol : ¬ DbHasCollision whirObs D) (hxNone : D xNew = none)
    (hu : u 0 ∉ dbTouchedDigests D) (hne : u 0 ≠ st1) :
    dbR1OfSt ctx (Function.update D xNew (some u)) st1 = dbR1OfSt ctx D st1 := by
  unfold dbR1OfSt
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

theorem dbR2OfSt_update_of_not_touched {ctx : WhirQromCtx} {D : WhirQromX → Option WhirQromY}
    {xNew : WhirQromX} {u : WhirQromY} {st2 : Digest64}
    (hNoCol : ¬ DbHasCollision whirObs D) (hxNone : D xNew = none)
    (hu : u 0 ∉ dbTouchedDigests D) (hne : u 0 ≠ st2) :
    dbR2OfSt ctx (Function.update D xNew (some u)) st2 = dbR2OfSt ctx D st2 := by
  unfold dbR2OfSt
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
        rw [dbR1OfSt_update_of_not_touched hNoCol hxNone hu hneSt]
        rcases Option.eq_none_or_eq_some (dbR1OfSt ctx D info.2.1) with hr1 | ⟨r1, hr1⟩
        · rw [hr1, Option.bind_none, Option.bind_none]
        · rw [hr1, Option.bind_some, Option.bind_some,
            dbPreimageExt5_update_of_ne hNoCol hxNone hne1]
          rcases Option.eq_none_or_eq_some (dbPreimageExt5 D .whirOod pair.1) with hv0 | ⟨v0, hv0⟩
          · rw [hv0, Option.bind_none, Option.bind_none]
          · rw [hv0, Option.bind_some, Option.bind_some,
              dbPreimageExt5_update_of_ne hNoCol hxNone hne2]
    · simp [hr]

theorem dbR3OfSt_update_of_not_touched {ctx : WhirQromCtx} {D : WhirQromX → Option WhirQromY}
    {xNew : WhirQromX} {u : WhirQromY} {st3 : Digest64}
    (hNoCol : ¬ DbHasCollision whirObs D) (hxNone : D xNew = none)
    (hu : u 0 ∉ dbTouchedDigests D) (hne : u 0 ≠ st3) :
    dbR3OfSt ctx (Function.update D xNew (some u)) st3 = dbR3OfSt ctx D st3 := by
  unfold dbR3OfSt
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
        rw [dbR2OfSt_update_of_not_touched hNoCol hxNone hu hneSt]
        rcases Option.eq_none_or_eq_some (dbR2OfSt ctx D info.2.1) with hr2 | ⟨r2, hr2⟩
        · rw [hr2, Option.bind_none, Option.bind_none]
        · rw [hr2, Option.bind_some, Option.bind_some,
            dbPreimageSc_update_of_ne hNoCol hxNone hneD]
    · simp [hr]

theorem dbR4OfSt_update_of_not_touched {ctx : WhirQromCtx} {D : WhirQromX → Option WhirQromY}
    {xNew : WhirQromX} {u : WhirQromY} {st4 : Digest64}
    (hNoCol : ¬ DbHasCollision whirObs D) (hxNone : D xNew = none)
    (hu : u 0 ∉ dbTouchedDigests D) (hne : u 0 ≠ st4) :
    dbR4OfSt ctx (Function.update D xNew (some u)) st4 = dbR4OfSt ctx D st4 := by
  unfold dbR4OfSt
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
        rw [dbR3OfSt_update_of_not_touched hNoCol hxNone hu hneSt]
        rcases Option.eq_none_or_eq_some (dbR3OfSt ctx D info.2.1) with hr3 | ⟨r3, hr3⟩
        · rw [hr3, Option.bind_none, Option.bind_none]
        · rw [hr3, Option.bind_some, Option.bind_some,
            dbPreimageSc_update_of_ne hNoCol hxNone hneD]
    · simp [hr]

theorem dbR5OfSt_update_of_not_touched {ctx : WhirQromCtx} {D : WhirQromX → Option WhirQromY}
    {xNew : WhirQromX} {u : WhirQromY} {st5 : Digest64}
    (hNoCol : ¬ DbHasCollision whirObs D) (hxNone : D xNew = none)
    (hu : u 0 ∉ dbTouchedDigests D) (hne : u 0 ≠ st5) :
    dbR5OfSt ctx (Function.update D xNew (some u)) st5 = dbR5OfSt ctx D st5 := by
  unfold dbR5OfSt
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
        rw [dbR4OfSt_update_of_not_touched hNoCol hxNone hu hneSt]
        rcases Option.eq_none_or_eq_some (dbR4OfSt ctx D info.2.1) with hr4 | ⟨r4, hr4⟩
        · rw [hr4, Option.bind_none, Option.bind_none]
        · rw [hr4, Option.bind_some, Option.bind_some,
            dbPreimageSc_update_of_ne hNoCol hxNone hneD]
    · simp [hr]

theorem dbR6OfSt_update_of_not_touched {ctx : WhirQromCtx} {D : WhirQromX → Option WhirQromY}
    {xNew : WhirQromX} {u : WhirQromY} {st6 : Digest64}
    (hNoCol : ¬ DbHasCollision whirObs D) (hxNone : D xNew = none)
    (hu : u 0 ∉ dbTouchedDigests D) (hne : u 0 ≠ st6) :
    dbR6OfSt ctx (Function.update D xNew (some u)) st6 = dbR6OfSt ctx D st6 := by
  unfold dbR6OfSt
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
        rw [dbR5OfSt_update_of_not_touched hNoCol hxNone hu hneSt]
    · simp [hr]

theorem dbR7OfSt_update_of_not_touched {ctx : WhirQromCtx} {D : WhirQromX → Option WhirQromY}
    {xNew : WhirQromX} {u : WhirQromY} {st7 : Digest64}
    (hNoCol : ¬ DbHasCollision whirObs D) (hxNone : D xNew = none)
    (hu : u 0 ∉ dbTouchedDigests D) (hne : u 0 ≠ st7) :
    dbR7OfSt ctx (Function.update D xNew (some u)) st7 = dbR7OfSt ctx D st7 := by
  unfold dbR7OfSt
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
        rw [dbR6OfSt_update_of_not_touched hNoCol hxNone hu hneSt]
        rcases Option.eq_none_or_eq_some (dbR6OfSt ctx D info.2.1) with hr6 | ⟨r6, hr6⟩
        · rw [hr6, Option.bind_none, Option.bind_none]
        · rw [hr6, Option.bind_some, Option.bind_some,
            dbPreimageExt5_update_of_ne hNoCol hxNone hne1]
          rcases Option.eq_none_or_eq_some (dbPreimageExt5 D .whirOod pair.1) with hv0 | ⟨v0, hv0⟩
          · rw [hv0, Option.bind_none, Option.bind_none]
          · rw [hv0, Option.bind_some, Option.bind_some,
              dbPreimageExt5_update_of_ne hNoCol hxNone hne2]
    · simp [hr]

/-! ## 3. Modular Per-Round Flat Bad Predicates (`whirR1BadAt`..`whirR6BadAt`, `whirPowBadAt`) -/

def zkShiftCols (uCols : Fin 20 → Fp5Model → Fp5Model) (uMask : Fp5Model → Fp5Model)
    (ρ : Fp5Model) : Fin 20 → Fp5Model → Fp5Model :=
  fun c x => if c.val = 0 then uCols 0 x + ρ * uMask x else uCols c x

def zkShiftTargets (targs : Fin 20 → Fp5Model) (maskTarget ρ : Fp5Model) : Fin 20 → Fp5Model :=
  fun c => if c.val = 0 then targs 0 + ρ * maskTarget else targs c

/-- Pure helper for Round-8 bad-query leaf set `B ⊆ Fin (2 ^ logLeaves0)` (instant `rw`!). -/
noncomputable def r8BadQuerySetAux (ctx : WhirQromCtx) (r7 : R7State)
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
    if 8 * G.card < ctx.rc0.cert.thrLo then G else ∅
  else ∅

/-- Round-8 bad-query leaf set `B ⊆ Fin (2 ^ logLeaves0)`. -/
noncomputable def r8BadQuerySet (ctx : WhirQromCtx) (D : WhirQromX → Option WhirQromY)
    (r7 : R7State) : Finset (Fin (2 ^ ctx.logLeaves0)) :=
  r8BadQuerySetAux ctx r7
    (dbRound1JohnsonList D ctx.pAct ctx.rc1 r7.r6.root1)
    (dbRound0Word ctx D r7.r6.r5.r4.r3.r2.r1)

theorem r8BadQuerySet_card_lt (ctx : WhirQromCtx) (D : WhirQromX → Option WhirQromY)
    (r7 : R7State) (hthr : 1 ≤ ctx.rc0.cert.thrLo) :
    8 * (r8BadQuerySet ctx D r7).card < ctx.rc0.cert.thrLo := by
  classical
  unfold r8BadQuerySet r8BadQuerySetAux; dsimp only
  split_ifs with h1 h2
  · exact h2
  · rw [Finset.card_empty, Nat.mul_zero]; omega
  · rw [Finset.card_empty, Nat.mul_zero]; omega

/-- Match-free XOF hit-or-none helpers (ZERO `mkEqns` blowup!). -/
def xofHit1 (ws : Fin 192 → UInt64) (P : Fp5Model → Prop) : Prop :=
  xofScanExt5 ws 0 = none ∨ ∃ p x, xofScanExt5 ws 0 = some (p, x) ∧ P (GoldilocksExt5.toModel x)

def xofHit2 (ws : Fin 192 → UInt64) (P1 : Fp5Model → Prop) (P2 : Fp5Model → Fp5Model → Prop) : Prop :=
  xofScanTwoExt5 ws 0 = none ∨
  ∃ p x1 x2, xofScanTwoExt5 ws 0 = some (p, x1, x2) ∧
    (P1 (GoldilocksExt5.toModel x1) ∨ P2 (GoldilocksExt5.toModel x1) (GoldilocksExt5.toModel x2))

def xofHitAt (ws : Fin 192 → UInt64) (pos : ℕ) (P : Fp5Model → Prop) : Prop :=
  xofScanExt5 ws pos = none ∨ ∃ p x, xofScanExt5 ws pos = some (p, x) ∧ P (GoldilocksExt5.toModel x)

private theorem xofHit1_iff_match (ws : Fin 192 → UInt64) (P : Fp5Model → Prop) :
    xofHit1 ws P ↔ match xofScanExt5 ws 0 with | none => True | some (_, x) => P (GoldilocksExt5.toModel x) := by
  unfold xofHit1
  cases h : xofScanExt5 ws 0 with
  | none => simp
  | some px =>
    rcases px with ⟨p, x⟩
    constructor
    · rintro (h0 | ⟨p', x', h', hP⟩)
      · cases h0
      · injection h' with heq; rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; exact hP
    · intro hP; exact Or.inr ⟨p, x, rfl, hP⟩

private theorem xofHit2_iff_match (ws : Fin 192 → UInt64) (P1 : Fp5Model → Prop)
    (P2 : Fp5Model → Fp5Model → Prop) :
    xofHit2 ws P1 P2 ↔ match xofScanTwoExt5 ws 0 with
      | none => True
      | some (_, x1, x2) => P1 (GoldilocksExt5.toModel x1) ∨ P2 (GoldilocksExt5.toModel x1) (GoldilocksExt5.toModel x2) := by
  unfold xofHit2
  cases h : xofScanTwoExt5 ws 0 with
  | none => simp
  | some pxx =>
    rcases pxx with ⟨p, x1, x2⟩
    constructor
    · rintro (h0 | ⟨p', x1', x2', h', hP⟩)
      · cases h0
      · injection h' with heq; simp only [Prod.mk.injEq] at heq
        obtain ⟨rfl, rfl, rfl⟩ := heq; exact hP
    · intro hP; exact Or.inr ⟨p, x1, x2, rfl, hP⟩

private theorem xofHitAt_iff_match (ws : Fin 192 → UInt64) (pos : ℕ) (P : Fp5Model → Prop) :
    xofHitAt ws pos P ↔ match xofScanExt5 ws pos with | none => True | some (_, x) => P (GoldilocksExt5.toModel x) := by
  unfold xofHitAt
  cases h : xofScanExt5 ws pos with
  | none => simp
  | some px =>
    rcases px with ⟨p, x⟩
    constructor
    · rintro (h0 | ⟨p', x', h', hP⟩)
      · cases h0
      · injection h' with heq; rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; exact hP
    · intro hP; exact Or.inr ⟨p, x, rfl, hP⟩

/-- Match-free per-round bad predicates (`∃`-encoded, ZERO nested `match`/`if`!). -/
noncomputable def whirR1TransBad (ctx : WhirQromCtx) (D : WhirQromX → Option WhirQromY)
    (pend : ByteArray) (y : WhirQromY) : Prop :=
  ∃ root0, decodeDigest64 pend = some root0 ∧
    let ws := xofWords fun i : Fin 24 => y i.succ
    let D0 := cosetDom0 ctx.logDom0 ctx.logLeaves0
    let uCols := dbExtractTransCols D ctx.p root0
    (xofScanThreeExt5 ws 0 = none ∨
     xofHit1 ws fun γM =>
       colMcaBad D0 ctx.rc0.cert.d ctx.rc0.cert.thrLo 20 uCols γM ∨
       colClaimBad D0 ctx.rc0.cert.d ctx.rc0.cert.thrLo 20 uCols ctx.evalPt ctx.targets γM)

noncomputable def whirR1ZkBad (ctx : WhirQromCtx) (D : WhirQromX → Option WhirQromY)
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
         colMcaBad D0 ctx.rc0.cert.d ctx.rc0.cert.thrLo 2 ![uCols 0, uMask] ρM ∨
         colClaimBad D0 ctx.rc0.cert.d ctx.rc0.cert.thrLo 2 ![uCols 0, uMask] ctx.evalPt
           ![ctx.targets 0, mt] ρM)
       (fun ρM γM =>
         colMcaBad D0 ctx.rc0.cert.d ctx.rc0.cert.thrLo 20 (zkShiftCols uCols uMask ρM) γM ∨
         colClaimBad D0 ctx.rc0.cert.d ctx.rc0.cert.thrLo 20 (zkShiftCols uCols uMask ρM)
           ctx.evalPt (zkShiftTargets ctx.targets mt ρM) γM))

noncomputable def whirR1BadAt (ctx : WhirQromCtx) (D : WhirQromX → Option WhirQromY)
    (pend : ByteArray) (y : WhirQromY) : Prop :=
  (ctx.p.mode = .transparent ∧ whirR1TransBad ctx D pend y) ∨
  (ctx.p.mode = .zk ∧ whirR1ZkBad ctx D pend y)

noncomputable def whirR2BadAt (ctx : WhirQromCtx) (D : WhirQromX → Option WhirQromY)
    (stPrev : Digest64) (pend : ByteArray) (y : WhirQromY) : Prop :=
  ∃ d0 d1 r1 v0 v1,
    decodeDigest64Pair pend = some (d0, d1) ∧
    dbR1OfSt ctx D stPrev = some r1 ∧
    dbPreimageExt5 D .whirOod d0 = some v0 ∧
    dbPreimageExt5 D .whirOod d1 = some v1 ∧
    xofHit1 (xofWords fun i : Fin 24 => y i.succ)
      (combRandBad
        (singleJohnsonList (cosetDom0 ctx.logDom0 ctx.logLeaves0)
          ctx.rc0.cert.d ctx.rc0.cert.thrLo (dbRound0Word ctx D r1))
        ctx.evalPt (r1.batchedClaim ctx)
        (GoldilocksExt5.toModel r1.ood0Pt0) (GoldilocksExt5.toModel v0)
        (GoldilocksExt5.toModel r1.ood0Pt1) (GoldilocksExt5.toModel v1))

noncomputable def whirR3BadAt (ctx : WhirQromCtx) (D : WhirQromX → Option WhirQromY)
    (stPrev : Digest64) (pend : ByteArray) (y : WhirQromY) : Prop :=
  ∃ dSc r2 c0 c2,
    decodeDigest64 pend = some dSc ∧
    dbR2OfSt ctx D stPrev = some r2 ∧
    dbPreimageSc D dSc = some (c0, c2) ∧
    let w₀ := dbRound0Word ctx D r2.r1
    let L₀ := singleJohnsonList (cosetDom0 ctx.logDom0 ctx.logLeaves0)
      ctx.rc0.cert.d ctx.rc0.cert.thrLo w₀
    let wt0 := whirWeight0 ctx.evalPt (GoldilocksExt5.toModel r2.combRand)
      (GoldilocksExt5.toModel r2.r1.ood0Pt0) (GoldilocksExt5.toModel r2.r1.ood0Pt1)
    xofHit1 (xofWords fun i : Fin 24 => y i.succ) fun α0M =>
      lineFoldMcaBad (cosetDom1 ctx.logDom0 ctx.logLeaves0)
        (ctx.rc0.cert.d / 2) ((ctx.rc0.cert.thrLo + 2 ^ 1 - 1) / 2 ^ 1)
        (evenWord w₀ (cosetRep1 ctx.logDom0 ctx.logLeaves0))
        (oddWord w₀ (cosetRep1 ctx.logDom0 ctx.logLeaves0)) α0M ∨
      scStepBad (m := ctx.m1 + 2) L₀ (fun P => polyTable (ctx.m1 + 3) P) wt0
        (r2.claim0 ctx) (GoldilocksExt5.toModel c0) (GoldilocksExt5.toModel c2) α0M

noncomputable def whirR4BadAt (ctx : WhirQromCtx) (D : WhirQromX → Option WhirQromY)
    (stPrev : Digest64) (pend : ByteArray) (y : WhirQromY) : Prop :=
  ∃ dSc r3 c0 c2,
    decodeDigest64 pend = some dSc ∧
    dbR3OfSt ctx D stPrev = some r3 ∧
    dbPreimageSc D dSc = some (c0, c2) ∧
    let w₀ := dbRound0Word ctx D r3.r2.r1
    let α0M := GoldilocksExt5.toModel r3.α0
    let w₁ := foldWordStep α0M w₀ (cosetRep1 ctx.logDom0 ctx.logLeaves0)
    let L₀ := singleJohnsonList (cosetDom0 ctx.logDom0 ctx.logLeaves0)
      ctx.rc0.cert.d ctx.rc0.cert.thrLo w₀
    let wt0 := whirWeight0 ctx.evalPt (GoldilocksExt5.toModel r3.r2.combRand)
      (GoldilocksExt5.toModel r3.r2.r1.ood0Pt0) (GoldilocksExt5.toModel r3.r2.r1.ood0Pt1)
    let wt1 := foldFirst α0M wt0
    xofHit1 (xofWords fun i : Fin 24 => y i.succ) fun α1M =>
      lineFoldMcaBad (cosetDom2 ctx.logDom0 ctx.logLeaves0)
        (ctx.rc0.cert.d / 4) ((ctx.rc0.cert.thrLo + 2 ^ 2 - 1) / 2 ^ 2)
        (evenWord w₁ (cosetRep2 ctx.logDom0 ctx.logLeaves0))
        (oddWord w₁ (cosetRep2 ctx.logDom0 ctx.logLeaves0)) α1M ∨
      scStepBad (m := ctx.m1 + 1) L₀ (fun P => foldFirst α0M (polyTable (ctx.m1 + 3) P)) wt1
        (r3.claim1 ctx) (GoldilocksExt5.toModel c0) (GoldilocksExt5.toModel c2) α1M

noncomputable def whirR5BadAt (ctx : WhirQromCtx) (D : WhirQromX → Option WhirQromY)
    (stPrev : Digest64) (pend : ByteArray) (y : WhirQromY) : Prop :=
  ∃ dSc r4 c0 c2,
    decodeDigest64 pend = some dSc ∧
    dbR4OfSt ctx D stPrev = some r4 ∧
    dbPreimageSc D dSc = some (c0, c2) ∧
    let w₀ := dbRound0Word ctx D r4.r3.r2.r1
    let α0M := GoldilocksExt5.toModel r4.r3.α0
    let α1M := GoldilocksExt5.toModel r4.α1
    let w₁ := foldWordStep α0M w₀ (cosetRep1 ctx.logDom0 ctx.logLeaves0)
    let w₂ := foldWordStep α1M w₁ (cosetRep2 ctx.logDom0 ctx.logLeaves0)
    let L₀ := singleJohnsonList (cosetDom0 ctx.logDom0 ctx.logLeaves0)
      ctx.rc0.cert.d ctx.rc0.cert.thrLo w₀
    let wt0 := whirWeight0 ctx.evalPt (GoldilocksExt5.toModel r4.r3.r2.combRand)
      (GoldilocksExt5.toModel r4.r3.r2.r1.ood0Pt0) (GoldilocksExt5.toModel r4.r3.r2.r1.ood0Pt1)
    let wt2 := foldFirst α1M (foldFirst α0M wt0)
    xofHit1 (xofWords fun i : Fin 24 => y i.succ) fun α2M =>
      lineFoldMcaBad (cosetDom3 ctx.logDom0 ctx.logLeaves0)
        (ctx.rc0.cert.d / 8) ((ctx.rc0.cert.thrLo + 2 ^ 3 - 1) / 2 ^ 3)
        (evenWord w₂ (cosetRep3 ctx.logDom0 ctx.logLeaves0))
        (oddWord w₂ (cosetRep3 ctx.logDom0 ctx.logLeaves0)) α2M ∨
      scStepBad (m := ctx.m1) L₀
        (fun P => foldFirst α1M (foldFirst α0M (polyTable (ctx.m1 + 3) P))) wt2
        (r4.claim2 ctx) (GoldilocksExt5.toModel c0) (GoldilocksExt5.toModel c2) α2M

noncomputable def whirR6BadAt (ctx : WhirQromCtx) (D : WhirQromX → Option WhirQromY)
    (pend : ByteArray) (y : WhirQromY) : Prop :=
  ∃ root1,
    decodeDigest64 pend = some root1 ∧
    let L₁ := dbRound1JohnsonList D ctx.pAct ctx.rc1 root1
    xofHit2 (xofWords fun i : Fin 24 => y i.succ)
      (fun z0 => ∃ P₁ ∈ L₁, ∃ P₂ ∈ L₁, P₁ ≠ P₂ ∧ P₁.eval z0 = P₂.eval z0)
      (fun _ _ => False)

noncomputable def whirPowBadAt (ctx : WhirQromCtx) (D : WhirQromX → Option WhirQromY)
    (st7 : Digest64) (y : WhirQromY) : Prop :=
  ∃ (hlog : ctx.logLeaves0 < 64) (hq : ctx.rc0.numQueries + 60 ≤ 192) (r7 : R7State),
    dbR7OfSt ctx D st7 = some r7 ∧
    let ws := xofWords fun i : Fin 24 => y i.succ
    let B := r8BadQuerySet ctx D r7
    let L₁ := dbRound1JohnsonList D ctx.pAct ctx.rc1 r7.r6.root1
    let w₀ := dbRound0Word ctx D r7.r6.r5.r4.r3.r2.r1
    let α0M := GoldilocksExt5.toModel r7.r6.r5.r4.r3.α0
    let α1M := GoldilocksExt5.toModel r7.r6.r5.r4.α1
    let α2M := GoldilocksExt5.toModel r7.r6.r5.α2
    let w₁ := foldWordStep α0M w₀ (cosetRep1 ctx.logDom0 ctx.logLeaves0)
    let w₂ := foldWordStep α1M w₁ (cosetRep2 ctx.logDom0 ctx.logLeaves0)
    let w₃ := foldWordStep α2M w₂ (cosetRep3 ctx.logDom0 ctx.logLeaves0)
    let wt0 := whirWeight0 ctx.evalPt (GoldilocksExt5.toModel r7.r6.r5.r4.r3.r2.combRand)
      (GoldilocksExt5.toModel r7.r6.r5.r4.r3.r2.r1.ood0Pt0)
      (GoldilocksExt5.toModel r7.r6.r5.r4.r3.r2.r1.ood0Pt1)
    let wt3 := foldFirst α2M (foldFirst α1M (foldFirst α0M wt0))
    ((checkPowDigest ctx.rc0.qpow (y 0) = true ∧
      ∀ j : Fin ctx.rc0.numQueries,
        (⟨maskQueryWord ctx.logLeaves0 (ws ⟨j.val, by omega⟩),
          maskQueryWord_lt hlog _⟩ : Fin (2 ^ ctx.logLeaves0)) ∈ B) ∨
     xofHitAt ws ctx.rc0.numQueries fun srM =>
       let qIdx : Fin ctx.rc0.numQueries → Fin (2 ^ ctx.logLeaves0) := fun j =>
         ⟨maskQueryWord ctx.logLeaves0 (ws ⟨j.val, by omega⟩), maskQueryWord_lt hlog _⟩
       let qPts : Fin ctx.rc0.numQueries → Fp5Model := fun j =>
         cosetDom3Pt ctx.logDom0 ctx.logLeaves0 (qIdx j)
       let qVals : Fin ctx.rc0.numQueries → Fp5Model := fun j => w₃ (qPts j)
       shiftBatchBad L₁ wt3 (r7.r6.r5.claim3 ctx)
         (GoldilocksExt5.toModel r7.r6.ood1Pt0) (GoldilocksExt5.toModel r7.ood1Val0)
         (GoldilocksExt5.toModel r7.r6.ood1Pt1) (GoldilocksExt5.toModel r7.ood1Val1)
         qPts qVals srM)

/-- Match-free dispatcher for `.whirAbsorb` bad event. -/
noncomputable def whirAbsorbBadAt (ctx : WhirQromCtx) (D : WhirQromX → Option WhirQromY)
    (r : UInt64) (stPrev : Digest64) (pend : ByteArray) (y : WhirQromY) : Prop :=
  (r = 1 ∧ whirR1BadAt ctx D pend y) ∨
  (r = 2 ∧ whirR2BadAt ctx D stPrev pend y) ∨
  (r = 3 ∧ whirR3BadAt ctx D stPrev pend y) ∨
  (r = 4 ∧ whirR4BadAt ctx D stPrev pend y) ∨
  (r = 5 ∧ whirR5BadAt ctx D stPrev pend y) ∨
  (r = 6 ∧ whirR6BadAt ctx D pend y)

/-- Unified match-free per-key causal bad event at `(D, x, y)` (ZERO separate `.chal` oracle!). -/
noncomputable def whirKeyBadAt (ctx : WhirQromCtx) (D : WhirQromX → Option WhirQromY)
    (x : WhirQromX) (y : WhirQromY) : Prop :=
  (∃ bb r stPrev pend, x = .hash .whirAbsorb bb ∧
    decodeAbsorbMsg bb.toByteArray = some (r, stPrev, pend) ∧
    whirAbsorbBadAt ctx D r stPrev pend y) ∨
  (∃ bb nonce st7, x = .hash .whirPow bb ∧
    decodePowMsg bb.toByteArray = some (nonce, st7) ∧
    whirPowBadAt ctx D st7 y)

/-- **Unified Hash-Only QROM Database Bad Event (`WhirDbBad ctx D`).** -/
def WhirDbBad (ctx : WhirQromCtx) (D : WhirQromX → Option WhirQromY) : Prop :=
  DbHasCollision whirObs D ∨ ∃ x y, D x = some y ∧ whirKeyBadAt ctx D x y

/-! ## 4. Ultra-Fast Match-Free Per-Round Update Invariance Lemmas -/

private theorem whirKeyRef_absorb_mem {bb : BoundedBytes whirMaxHashBytes}
    {r : UInt64} {stPrev : Digest64} {pend : ByteArray}
    (hdec : decodeAbsorbMsg bb.toByteArray = some (r, stPrev, pend)) :
    stPrev ∈ keyRefDigests (.hash .whirAbsorb bb) ∧
    (∀ d0, decodeDigest64 pend = some d0 → d0 ∈ keyRefDigests (.hash .whirAbsorb bb)) ∧
    (∀ d0 d1, decodeDigest64Pair pend = some (d0, d1) →
      d0 ∈ keyRefDigests (.hash .whirAbsorb bb) ∧ d1 ∈ keyRefDigests (.hash .whirAbsorb bb)) := by
  have href : ∀ d ∈ keyRefAbsorbAux stPrev (decodeDigest64 pend) (decodeDigest64Pair pend),
      d ∈ keyRefDigests (.hash .whirAbsorb bb) := fun d hd => by
    dsimp only [keyRefDigests, keyRefList]
    rw [List.mem_toFinset, ite_eq_left (by decide : (Blake2bDomain.whirAbsorb == .whirAbsorb) = true)]
    unfold keyRefAbsorbOpt; rw [hdec]; exact hd
  refine ⟨href stPrev (mem_keyRefAbsorbAux_st _ _ _), ?_, ?_⟩
  · intro d0 hd0
    refine href d0 ?_; rw [hd0]; exact mem_keyRefAbsorbAux_some1 _ _ _
  · intro d0 d1 hd01
    have hnone1 := decodeDigest64_none_of_pair hd01
    refine ⟨href d0 ?_, href d1 ?_⟩
    · rw [hnone1, hd01]; exact (mem_keyRefAbsorbAux_some2 _ _ _).1
    · rw [hnone1, hd01]; exact (mem_keyRefAbsorbAux_some2 _ _ _).2

private theorem whirKeyRef_pow_mem {bb : BoundedBytes whirMaxHashBytes}
    {nonce : UInt64} {st7 : Digest64}
    (hdec : decodePowMsg bb.toByteArray = some (nonce, st7)) :
    st7 ∈ keyRefDigests (.hash .whirPow bb) := by
  dsimp only [keyRefDigests, keyRefList]
  rw [List.mem_toFinset,
    ite_eq_right (by decide : ¬ (Blake2bDomain.whirPow == .whirAbsorb) = true),
    ite_eq_right (by decide : ¬ (Blake2bDomain.whirPow == .whirSqueeze) = true),
    ite_eq_left (by decide : (Blake2bDomain.whirPow == .whirPow) = true), hdec]
  simp [keyRefPowOpt]

private theorem whirR1BadAt_update {ctx : WhirQromCtx} {D : WhirQromX → Option WhirQromY}
    {xNew : WhirQromX} {u y : WhirQromY} {pend : ByteArray}
    (hNoCol : ¬ DbHasCollision whirObs D) (hxNone : D xNew = none) (huT : u 0 ∉ dbTouchedDigests D)
    (h1 : ∀ d0, decodeDigest64 pend = some d0 → u 0 ≠ d0)
    (h2 : ∀ d0 d1, decodeDigest64Pair pend = some (d0, d1) → u 0 ≠ d0 ∧ u 0 ≠ d1) :
    whirR1BadAt ctx (Function.update D xNew (some u)) pend y ↔ whirR1BadAt ctx D pend y := by
  have htr : whirR1TransBad ctx (Function.update D xNew (some u)) pend y ↔
      whirR1TransBad ctx D pend y := by
    refine exists_congr fun root0 => and_congr_right fun h0 => ?_
    have hcols : dbExtractTransCols (Function.update D xNew (some u)) ctx.p root0 =
        dbExtractTransCols D ctx.p root0 := by
      funext c; exact dbExtractBaseCol_update_of_ne_root hNoCol hxNone huT (h1 root0 h0) _ _ _ _ _
    rw [hcols]
  have hzk : whirR1ZkBad ctx (Function.update D xNew (some u)) pend y ↔
      whirR1ZkBad ctx D pend y := by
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

private theorem whirR2BadAt_update {ctx : WhirQromCtx} {D : WhirQromX → Option WhirQromY}
    {xNew : WhirQromX} {u y : WhirQromY} {stPrev : Digest64} {pend : ByteArray}
    (hNoCol : ¬ DbHasCollision whirObs D) (hxNone : D xNew = none) (huT : u 0 ∉ dbTouchedDigests D)
    (hneSt : u 0 ≠ stPrev)
    (h2 : ∀ d0 d1, decodeDigest64Pair pend = some (d0, d1) → u 0 ≠ d0 ∧ u 0 ≠ d1) :
    whirR2BadAt ctx (Function.update D xNew (some u)) stPrev pend y ↔
      whirR2BadAt ctx D stPrev pend y := by
  refine exists_congr fun d0 => exists_congr fun d1 => exists_congr fun r1 =>
    exists_congr fun v0 => exists_congr fun v1 => and_congr_right fun hp => ?_
  have hne := h2 d0 d1 hp
  rw [dbR1OfSt_update_of_not_touched hNoCol hxNone huT hneSt,
    dbPreimageExt5_update_of_ne hNoCol hxNone hne.1,
    dbPreimageExt5_update_of_ne hNoCol hxNone hne.2]
  refine and_congr_right fun hr1 => and_congr_right fun _ => and_congr_right fun _ => ?_
  rw [dbRound0Word_update_of_not_touched hNoCol hxNone huT (dbR1OfSt_root0_mem hr1)]

private theorem whirR3BadAt_update {ctx : WhirQromCtx} {D : WhirQromX → Option WhirQromY}
    {xNew : WhirQromX} {u y : WhirQromY} {stPrev : Digest64} {pend : ByteArray}
    (hNoCol : ¬ DbHasCollision whirObs D) (hxNone : D xNew = none) (huT : u 0 ∉ dbTouchedDigests D)
    (hneSt : u 0 ≠ stPrev) (h1 : ∀ d0, decodeDigest64 pend = some d0 → u 0 ≠ d0) :
    whirR3BadAt ctx (Function.update D xNew (some u)) stPrev pend y ↔
      whirR3BadAt ctx D stPrev pend y := by
  refine exists_congr fun dSc => exists_congr fun r2 => exists_congr fun c0 => exists_congr fun c2 =>
    and_congr_right fun hd => ?_
  rw [dbR2OfSt_update_of_not_touched hNoCol hxNone huT hneSt,
    dbPreimageSc_update_of_ne hNoCol hxNone (h1 dSc hd)]
  refine and_congr_right fun hr2 => and_congr_right fun _ => ?_
  rw [dbRound0Word_update_of_not_touched hNoCol hxNone huT (dbR2OfSt_root0_mem hr2)]

private theorem whirR4BadAt_update {ctx : WhirQromCtx} {D : WhirQromX → Option WhirQromY}
    {xNew : WhirQromX} {u y : WhirQromY} {stPrev : Digest64} {pend : ByteArray}
    (hNoCol : ¬ DbHasCollision whirObs D) (hxNone : D xNew = none) (huT : u 0 ∉ dbTouchedDigests D)
    (hneSt : u 0 ≠ stPrev) (h1 : ∀ d0, decodeDigest64 pend = some d0 → u 0 ≠ d0) :
    whirR4BadAt ctx (Function.update D xNew (some u)) stPrev pend y ↔
      whirR4BadAt ctx D stPrev pend y := by
  refine exists_congr fun dSc => exists_congr fun r3 => exists_congr fun c0 => exists_congr fun c2 =>
    and_congr_right fun hd => ?_
  rw [dbR3OfSt_update_of_not_touched hNoCol hxNone huT hneSt,
    dbPreimageSc_update_of_ne hNoCol hxNone (h1 dSc hd)]
  refine and_congr_right fun hr3 => and_congr_right fun _ => ?_
  rw [dbRound0Word_update_of_not_touched hNoCol hxNone huT (dbR3OfSt_root0_mem hr3)]

private theorem whirR5BadAt_update {ctx : WhirQromCtx} {D : WhirQromX → Option WhirQromY}
    {xNew : WhirQromX} {u y : WhirQromY} {stPrev : Digest64} {pend : ByteArray}
    (hNoCol : ¬ DbHasCollision whirObs D) (hxNone : D xNew = none) (huT : u 0 ∉ dbTouchedDigests D)
    (hneSt : u 0 ≠ stPrev) (h1 : ∀ d0, decodeDigest64 pend = some d0 → u 0 ≠ d0) :
    whirR5BadAt ctx (Function.update D xNew (some u)) stPrev pend y ↔
      whirR5BadAt ctx D stPrev pend y := by
  refine exists_congr fun dSc => exists_congr fun r4 => exists_congr fun c0 => exists_congr fun c2 =>
    and_congr_right fun hd => ?_
  rw [dbR4OfSt_update_of_not_touched hNoCol hxNone huT hneSt,
    dbPreimageSc_update_of_ne hNoCol hxNone (h1 dSc hd)]
  refine and_congr_right fun hr4 => and_congr_right fun _ => ?_
  rw [dbRound0Word_update_of_not_touched hNoCol hxNone huT (dbR4OfSt_root0_mem hr4)]

private theorem whirR6BadAt_update {ctx : WhirQromCtx} {D : WhirQromX → Option WhirQromY}
    {xNew : WhirQromX} {u y : WhirQromY} {pend : ByteArray}
    (hNoCol : ¬ DbHasCollision whirObs D) (hxNone : D xNew = none) (huT : u 0 ∉ dbTouchedDigests D)
    (h1 : ∀ d0, decodeDigest64 pend = some d0 → u 0 ≠ d0) :
    whirR6BadAt ctx (Function.update D xNew (some u)) pend y ↔ whirR6BadAt ctx D pend y := by
  refine exists_congr fun root1 => and_congr_right fun hd => ?_
  rw [dbRound1JohnsonList_update_of_ne_root hNoCol hxNone huT (h1 root1 hd)]

private theorem whirPowBadAt_update {ctx : WhirQromCtx} {D : WhirQromX → Option WhirQromY}
    {xNew : WhirQromX} {u y : WhirQromY} {st7 : Digest64}
    (hNoCol : ¬ DbHasCollision whirObs D) (hxNone : D xNew = none) (huT : u 0 ∉ dbTouchedDigests D)
    (hneSt : u 0 ≠ st7) :
    whirPowBadAt ctx (Function.update D xNew (some u)) st7 y ↔ whirPowBadAt ctx D st7 y := by
  refine exists_congr fun _ => exists_congr fun _ => exists_congr fun r7 => ?_
  rw [dbR7OfSt_update_of_not_touched hNoCol hxNone huT hneSt]
  refine and_congr_right fun h7 => ?_
  have hroots := dbR7OfSt_roots_mem h7
  have hL1 := dbRound1JohnsonList_update_of_not_touched (pAct := ctx.pAct) (rc1 := ctx.rc1)
    hNoCol hxNone huT hroots.2
  have hw0 := dbRound0Word_update_of_not_touched (ctx := ctx) hNoCol hxNone huT hroots.1
  have hB : r8BadQuerySet ctx (Function.update D xNew (some u)) r7 = r8BadQuerySet ctx D r7 := by
    unfold r8BadQuerySet; rw [hL1, hw0]
  rw [hB, hL1, hw0]

/-- **Exact Causal Invariance of `whirKeyBadAt`:**
when `¬ DbHasCollision whirObs D`, `D xNew = none`, and `u 0 ∉ dbTouchedDigests D ∪ keyRefDigests x`,
inserting `(xNew, u)` into `D` leaves `whirKeyBadAt ctx _ x y` 100% unchanged! -/
theorem whirKeyBadAt_update_of_not_touched {ctx : WhirQromCtx}
    {D : WhirQromX → Option WhirQromY} {xNew x : WhirQromX} {u y : WhirQromY}
    (hNoCol : ¬ DbHasCollision whirObs D) (hxNone : D xNew = none)
    (huT : u 0 ∉ dbTouchedDigests D) (huX : u 0 ∉ keyRefDigests x) :
    whirKeyBadAt ctx (Function.update D xNew (some u)) x y ↔ whirKeyBadAt ctx D x y := by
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
    exact or_congr (and_congr_right fun _ => whirR1BadAt_update hNoCol hxNone huT h1 h2)
      (or_congr (and_congr_right fun _ => whirR2BadAt_update hNoCol hxNone huT hneSt h2)
        (or_congr (and_congr_right fun _ => whirR3BadAt_update hNoCol hxNone huT hneSt h1)
          (or_congr (and_congr_right fun _ => whirR4BadAt_update hNoCol hxNone huT hneSt h1)
            (or_congr (and_congr_right fun _ => whirR5BadAt_update hNoCol hxNone huT hneSt h1)
              (and_congr_right fun _ => whirR6BadAt_update hNoCol hxNone huT h1)))))
  · refine exists_congr fun bb => exists_congr fun nonce => exists_congr fun st7 =>
      and_congr_right fun hx => and_congr_right fun hd => ?_
    subst hx
    exact whirPowBadAt_update hNoCol hxNone huT (fun h => huX (h ▸ whirKeyRef_pow_mem hd))

/-! ## 5. Ultra-Fast Match-Free Per-Round `FractionLE ≤ (15 / 16) / 2 ^ 261` Lemmas -/

private theorem fractionLE_false_whir :
    FractionLE (fun _ : WhirQromY => False) ((15 / 16 : ℝ) / (2 : ℝ) ^ 261) :=
  ⟨∅, by
    rw [Finset.card_empty, Nat.cast_zero]
    exact mul_nonneg (div_nonneg (by norm_num) (pow_nonneg (by norm_num) _)) (Nat.cast_nonneg _),
    fun _ h => h.elim⟩

private theorem fractionLE_whirR1BadAt {ctx : WhirQromCtx} (hctx : ctx.OK)
    (D : WhirQromX → Option WhirQromY) (pend : ByteArray) :
    FractionLE (fun y : WhirQromY => whirR1BadAt ctx D pend y) ((15 / 16 : ℝ) / (2 : ℝ) ^ 261) := by
  cases hmMode : ctx.p.mode
  · have htr : FractionLE (fun y => whirR1TransBad ctx D pend y) ((15 / 16 : ℝ) / (2 : ℝ) ^ 261) := by
      rcases Option.eq_none_or_eq_some (decodeDigest64 pend) with h0 | ⟨root0, h0⟩
      · exact fractionLE_false_whir.mono_left fun y ⟨r0, hr0, _⟩ => by rw [h0] at hr0; cases hr0
      · have hcol := fractionLE_colMcaBad_or_claim ctx.rc0 hctx.step0Ok.1 20
          (cosetDom0 ctx.logDom0 ctx.logLeaves0) hctx.dom0_card
          (dbExtractTransCols D ctx.p root0) ctx.evalPt ctx.targets
        have hle34 : (((ctx.rc0.colMcaNum 20 +
            (20 - 1) * johnsonListBound ctx.rc0.cert.n ctx.rc0.cert.d ctx.rc0.cert.thrLo : ℕ) : ℝ) /
            (Fintype.card Fp5Model : ℝ)) ≤ (3 / 4 : ℝ) / (2 : ℝ) ^ 261 := by
          refine le_trans ?_ (ctx.rc0.step0_err_le_261 hctx.step0Ok); gcongr <;> omega
        have h1 := fractionLE_whirQromY_abs_ext5 (hcol.mono_right hle34)
        have h2 := fractionLE_whirQromY_abs_threeExt5_none
        refine ((h2.or h1).mono_left fun y hy => ?_).mono_right ?_
        · rcases hy with ⟨r0, hr0, hbad⟩
          have heq : r0 = root0 := Option.some.inj (hr0.symm.trans h0); subst heq
          exact hbad.imp_right fun hh => (xofHit1_iff_match _ _).mp hh
        · have h5le10 : (5 : ℝ) / (2 : ℝ) ^ 384 ≤ 10 / (2 : ℝ) ^ 384 :=
            div_le_div_of_nonneg_right (by norm_num) (pow_nonneg (by norm_num) _)
          have h12 : (20 : ℝ) / (2 : ℝ) ^ 288 + ((3 / 4 : ℝ) / (2 : ℝ) ^ 261 + 5 / (2 : ℝ) ^ 384) ≤
              (3 / 4 : ℝ) / (2 : ℝ) ^ 261 + 10 / (2 : ℝ) ^ 384 + 20 / (2 : ℝ) ^ 288 := by
            generalize (2 : ℝ) ^ 261 = A
            generalize (2 : ℝ) ^ 384 = B at h5le10 ⊢
            generalize (2 : ℝ) ^ 288 = C
            linarith
          exact h12.trans err_three_quarters_plus_xof10_288
    exact htr.mono_left fun y h => by
      rcases h with ⟨_, h1⟩ | ⟨hz, _⟩
      · exact h1
      · rw [hmMode] at hz; cases hz
  · have hzk : FractionLE (fun y => whirR1ZkBad ctx D pend y) ((15 / 16 : ℝ) / (2 : ℝ) ^ 261) := by
      rcases Option.eq_none_or_eq_some (decodeDigest64Pair pend) with hp | ⟨⟨root0, dMask⟩, hp⟩
      · exact fractionLE_false_whir.mono_left fun y ⟨_, _, _, h1, _⟩ => by rw [hp] at h1; cases h1
      · rcases Option.eq_none_or_eq_some (dbPreimageExt5 D .whirSumcheck dMask) with hm0 | ⟨mt, hm0⟩
        · exact fractionLE_false_whir.mono_left fun y ⟨r0, dm, _, h1, h2, _⟩ => by
            have heq := Option.some.inj (h1.symm.trans hp)
            rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; rw [hm0] at h2; cases h2
        · have hP1 := fractionLE_colMcaBad_or_claim ctx.rc0 hctx.step0Ok.1 2
            (cosetDom0 ctx.logDom0 ctx.logLeaves0) hctx.dom0_card
            ![dbExtractZkCols D ctx.p root0 0, dbExtractZkMaskCol D ctx.p root0]
            ctx.evalPt ![ctx.targets 0, GoldilocksExt5.toModel mt]
          have hP2 : ∀ ρ : Fp5Model, FractionLE (fun γ : Fp5Model =>
                colMcaBad (cosetDom0 ctx.logDom0 ctx.logLeaves0)
                  ctx.rc0.cert.d ctx.rc0.cert.thrLo 20
                  (zkShiftCols (dbExtractZkCols D ctx.p root0) (dbExtractZkMaskCol D ctx.p root0) ρ) γ ∨
                colClaimBad (cosetDom0 ctx.logDom0 ctx.logLeaves0)
                  ctx.rc0.cert.d ctx.rc0.cert.thrLo 20
                  (zkShiftCols (dbExtractZkCols D ctx.p root0) (dbExtractZkMaskCol D ctx.p root0) ρ)
                  ctx.evalPt (zkShiftTargets ctx.targets (GoldilocksExt5.toModel mt) ρ) γ)
              (((ctx.rc0.colMcaNum 20 +
                  (20 - 1) * johnsonListBound ctx.rc0.cert.n ctx.rc0.cert.d ctx.rc0.cert.thrLo : ℕ) : ℝ) /
                (Fintype.card Fp5Model : ℝ)) := fun ρ =>
            fractionLE_colMcaBad_or_claim ctx.rc0 hctx.step0Ok.1 20
              (cosetDom0 ctx.logDom0 ctx.logLeaves0) hctx.dom0_card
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
          · have hsum34 :
                (((ctx.rc0.colMcaNum 2 +
                    (2 - 1) * johnsonListBound ctx.rc0.cert.n ctx.rc0.cert.d ctx.rc0.cert.thrLo : ℕ) : ℝ) /
                  (Fintype.card Fp5Model : ℝ)) +
                (((ctx.rc0.colMcaNum 20 +
                    (20 - 1) * johnsonListBound ctx.rc0.cert.n ctx.rc0.cert.d ctx.rc0.cert.thrLo : ℕ) : ℝ) /
                  (Fintype.card Fp5Model : ℝ)) ≤ (3 / 4 : ℝ) / (2 : ℝ) ^ 261 := by
              rw [← add_div, ← Nat.cast_add]
              have heq : ctx.rc0.colMcaNum 2 +
                  (2 - 1) * johnsonListBound ctx.rc0.cert.n ctx.rc0.cert.d ctx.rc0.cert.thrLo +
                  (ctx.rc0.colMcaNum 20 +
                    (20 - 1) * johnsonListBound ctx.rc0.cert.n ctx.rc0.cert.d ctx.rc0.cert.thrLo) =
                  ctx.rc0.colMcaNum 2 + ctx.rc0.colMcaNum 20 +
                    20 * johnsonListBound ctx.rc0.cert.n ctx.rc0.cert.d ctx.rc0.cert.thrLo := by omega
              rw [heq]; exact ctx.rc0.step0_err_le_261 hctx.step0Ok
            have h12 :
                (20 : ℝ) / (2 : ℝ) ^ 288 +
                  ((((ctx.rc0.colMcaNum 2 +
                      (2 - 1) * johnsonListBound ctx.rc0.cert.n ctx.rc0.cert.d ctx.rc0.cert.thrLo : ℕ) : ℝ) /
                    (Fintype.card Fp5Model : ℝ)) +
                  (((ctx.rc0.colMcaNum 20 +
                      (20 - 1) * johnsonListBound ctx.rc0.cert.n ctx.rc0.cert.d ctx.rc0.cert.thrLo : ℕ) : ℝ) /
                    (Fintype.card Fp5Model : ℝ)) + 10 / (2 : ℝ) ^ 384) ≤
                (3 / 4 : ℝ) / (2 : ℝ) ^ 261 + 10 / (2 : ℝ) ^ 384 + 20 / (2 : ℝ) ^ 288 := by
              generalize (2 : ℝ) ^ 261 = A at hsum34 ⊢
              generalize (2 : ℝ) ^ 384 = B; generalize (2 : ℝ) ^ 288 = C
              linarith
            exact h12.trans err_three_quarters_plus_xof10_288
    exact hzk.mono_left fun y h => by
      rcases h with ⟨ht, _⟩ | ⟨_, h2⟩
      · rw [hmMode] at ht; cases ht
      · exact h2

private theorem fractionLE_whirR2BadAt {ctx : WhirQromCtx} (hctx : ctx.OK)
    (D : WhirQromX → Option WhirQromY) (stPrev : Digest64) (pend : ByteArray) :
    FractionLE (fun y : WhirQromY => whirR2BadAt ctx D stPrev pend y)
      ((15 / 16 : ℝ) / (2 : ℝ) ^ 261) := by
  by_cases hex : ∃ d0 d1 r1 v0 v1,
      decodeDigest64Pair pend = some (d0, d1) ∧
      dbR1OfSt ctx D stPrev = some r1 ∧
      dbPreimageExt5 D .whirOod d0 = some v0 ∧
      dbPreimageExt5 D .whirOod d1 = some v1
  · obtain ⟨d0, d1, r1, v0, v1, hp, h1, hv0, hv1⟩ := hex
    have hJ0 : (cosetDom0 ctx.logDom0 ctx.logLeaves0).card * (ctx.rc0.cert.d - 1) <
        ctx.rc0.cert.thrLo ^ 2 := by rw [hctx.dom0_card]; exact hctx.step0Ok.1.2.1
    have hL0 : (singleJohnsonList (cosetDom0 ctx.logDom0 ctx.logLeaves0)
        ctx.rc0.cert.d ctx.rc0.cert.thrLo (dbRound0Word ctx D r1)).card ≤
        johnsonListBound ctx.rc0.cert.n ctx.rc0.cert.d ctx.rc0.cert.thrLo := by
      rw [← hctx.dom0_card]; exact singleJohnsonList_card_le hJ0 _
    have hcr := fractionLE_combRandBad _ hL0 ctx.evalPt (r1.batchedClaim ctx)
      (GoldilocksExt5.toModel r1.ood0Pt0) (GoldilocksExt5.toModel v0)
      (GoldilocksExt5.toModel r1.ood0Pt1) (GoldilocksExt5.toModel v1)
    have hle34 : (((2 * johnsonListBound ctx.rc0.cert.n ctx.rc0.cert.d ctx.rc0.cert.thrLo : ℕ) : ℝ) /
        (Fintype.card Fp5Model : ℝ)) ≤ (3 / 4 : ℝ) / (2 : ℝ) ^ 261 := by
      refine le_trans ?_ (ctx.rc0.step0_err_le_261 hctx.step0Ok); gcongr; omega
    refine ((fractionLE_whirQromY_abs_ext5 (hcr.mono_right hle34)).mono_left fun y hy => ?_).mono_right
      err_three_quarters_plus_xof5
    rcases hy with ⟨d0', d1', r1', v0', v1', hp', h1', hv0', hv1', hhit⟩
    rcases Prod.mk.inj (Option.some.inj (hp'.symm.trans hp)) with ⟨rfl, rfl⟩
    have hr1 : r1' = r1 := Option.some.inj (h1'.symm.trans h1); subst hr1
    have hv0e : v0' = v0 := Option.some.inj (hv0'.symm.trans hv0); subst hv0e
    have hv1e : v1' = v1 := Option.some.inj (hv1'.symm.trans hv1); subst hv1e
    exact (xofHit1_iff_match _ _).mp hhit
  · exact fractionLE_false_whir.mono_left fun y ⟨d0, d1, r1, v0, v1, hp, h1, hv0, hv1, _⟩ =>
      hex ⟨d0, d1, r1, v0, v1, hp, h1, hv0, hv1⟩

private theorem fractionLE_whirR3BadAt {ctx : WhirQromCtx} (hctx : ctx.OK)
    (D : WhirQromX → Option WhirQromY) (stPrev : Digest64) (pend : ByteArray) :
    FractionLE (fun y : WhirQromY => whirR3BadAt ctx D stPrev pend y)
      ((15 / 16 : ℝ) / (2 : ℝ) ^ 261) := by
  by_cases hex : ∃ dSc r2 c0 c2,
      decodeDigest64 pend = some dSc ∧ dbR2OfSt ctx D stPrev = some r2 ∧
      dbPreimageSc D dSc = some (c0, c2)
  · obtain ⟨dSc, r2, c0, c2, hd0, h2, hs⟩ := hex
    have hJ0 : (cosetDom0 ctx.logDom0 ctx.logLeaves0).card * (ctx.rc0.cert.d - 1) <
        ctx.rc0.cert.thrLo ^ 2 := by rw [hctx.dom0_card]; exact hctx.step0Ok.1.2.1
    have hL0 : (singleJohnsonList (cosetDom0 ctx.logDom0 ctx.logLeaves0)
        ctx.rc0.cert.d ctx.rc0.cert.thrLo (dbRound0Word ctx D r2.r1)).card ≤
        johnsonListBound ctx.rc0.cert.n ctx.rc0.cert.d ctx.rc0.cert.thrLo := by
      rw [← hctx.dom0_card]; exact singleJohnsonList_card_le hJ0 _
    have hD1 : (cosetDom1 ctx.logDom0 ctx.logLeaves0).card = ctx.rc0.cert.n / 2 ^ 1 := by
      rw [cosetDom1_card hctx.dom0Eq hctx.dom0Le32, hctx.n0Eq, hctx.dom0Eq]
      rw [show 2 ^ (ctx.logLeaves0 + 3) = 2 ^ (ctx.logLeaves0 + 2) * 2 by ring,
        pow_one, Nat.mul_div_cancel _ (by decide)]
    have hf := fractionLE_subFold_and_sc ctx.rc0 1 hctx.sub1Ok _ hD1
      (evenWord (dbRound0Word ctx D r2.r1) (cosetRep1 ctx.logDom0 ctx.logLeaves0))
      (oddWord (dbRound0Word ctx D r2.r1) (cosetRep1 ctx.logDom0 ctx.logLeaves0))
      _ hL0 (fun P => polyTable (ctx.m1 + 3) P)
      (whirWeight0 ctx.evalPt (GoldilocksExt5.toModel r2.combRand)
        (GoldilocksExt5.toModel r2.r1.ood0Pt0) (GoldilocksExt5.toModel r2.r1.ood0Pt1))
      (r2.claim0 ctx) (GoldilocksExt5.toModel c0) (GoldilocksExt5.toModel c2)
    refine ((fractionLE_whirQromY_abs_ext5 hf).mono_left fun y hy => ?_).mono_right
      err_three_quarters_plus_xof5
    rcases hy with ⟨dSc', r2', c0', c2', hd', h2', hs', hhit⟩
    have hde : dSc' = dSc := Option.some.inj (hd'.symm.trans hd0); subst hde
    have hr2e : r2' = r2 := Option.some.inj (h2'.symm.trans h2); subst hr2e
    rcases Prod.mk.inj (Option.some.inj (hs'.symm.trans hs)) with ⟨rfl, rfl⟩
    exact (xofHit1_iff_match _ _).mp hhit
  · exact fractionLE_false_whir.mono_left fun y ⟨dSc, r2, c0, c2, hd0, h2, hs, _⟩ =>
      hex ⟨dSc, r2, c0, c2, hd0, h2, hs⟩

private theorem fractionLE_whirR4BadAt {ctx : WhirQromCtx} (hctx : ctx.OK)
    (D : WhirQromX → Option WhirQromY) (stPrev : Digest64) (pend : ByteArray) :
    FractionLE (fun y : WhirQromY => whirR4BadAt ctx D stPrev pend y)
      ((15 / 16 : ℝ) / (2 : ℝ) ^ 261) := by
  by_cases hex : ∃ dSc r3 c0 c2,
      decodeDigest64 pend = some dSc ∧ dbR3OfSt ctx D stPrev = some r3 ∧
      dbPreimageSc D dSc = some (c0, c2)
  · obtain ⟨dSc, r3, c0, c2, hd0, h3, hs⟩ := hex
    have hJ0 : (cosetDom0 ctx.logDom0 ctx.logLeaves0).card * (ctx.rc0.cert.d - 1) <
        ctx.rc0.cert.thrLo ^ 2 := by rw [hctx.dom0_card]; exact hctx.step0Ok.1.2.1
    have hL0 : (singleJohnsonList (cosetDom0 ctx.logDom0 ctx.logLeaves0)
        ctx.rc0.cert.d ctx.rc0.cert.thrLo (dbRound0Word ctx D r3.r2.r1)).card ≤
        johnsonListBound ctx.rc0.cert.n ctx.rc0.cert.d ctx.rc0.cert.thrLo := by
      rw [← hctx.dom0_card]; exact singleJohnsonList_card_le hJ0 _
    have hD2 : (cosetDom2 ctx.logDom0 ctx.logLeaves0).card = ctx.rc0.cert.n / 2 ^ 2 := by
      rw [cosetDom2_card hctx.dom0Eq hctx.dom0Le32, hctx.n0Eq, hctx.dom0Eq]
      rw [show 2 ^ (ctx.logLeaves0 + 3) = 2 ^ (ctx.logLeaves0 + 1) * 4 by ring,
        show 2 ^ 2 = 4 from rfl, Nat.mul_div_cancel _ (by decide)]
    let w₁ := foldWordStep (GoldilocksExt5.toModel r3.α0) (dbRound0Word ctx D r3.r2.r1)
      (cosetRep1 ctx.logDom0 ctx.logLeaves0)
    have hf := fractionLE_subFold_and_sc ctx.rc0 2 hctx.sub2Ok _ hD2
      (evenWord w₁ (cosetRep2 ctx.logDom0 ctx.logLeaves0))
      (oddWord w₁ (cosetRep2 ctx.logDom0 ctx.logLeaves0))
      _ hL0 (fun P => foldFirst (GoldilocksExt5.toModel r3.α0) (polyTable (ctx.m1 + 3) P))
      (foldFirst (GoldilocksExt5.toModel r3.α0)
        (whirWeight0 ctx.evalPt (GoldilocksExt5.toModel r3.r2.combRand)
          (GoldilocksExt5.toModel r3.r2.r1.ood0Pt0) (GoldilocksExt5.toModel r3.r2.r1.ood0Pt1)))
      (r3.claim1 ctx) (GoldilocksExt5.toModel c0) (GoldilocksExt5.toModel c2)
    refine ((fractionLE_whirQromY_abs_ext5 hf).mono_left fun y hy => ?_).mono_right
      err_three_quarters_plus_xof5
    rcases hy with ⟨dSc', r3', c0', c2', hd', h3', hs', hhit⟩
    have hde : dSc' = dSc := Option.some.inj (hd'.symm.trans hd0); subst hde
    have hr3e : r3' = r3 := Option.some.inj (h3'.symm.trans h3); subst hr3e
    rcases Prod.mk.inj (Option.some.inj (hs'.symm.trans hs)) with ⟨rfl, rfl⟩
    exact (xofHit1_iff_match _ _).mp hhit
  · exact fractionLE_false_whir.mono_left fun y ⟨dSc, r3, c0, c2, hd0, h3, hs, _⟩ =>
      hex ⟨dSc, r3, c0, c2, hd0, h3, hs⟩

private theorem fractionLE_whirR5BadAt {ctx : WhirQromCtx} (hctx : ctx.OK)
    (D : WhirQromX → Option WhirQromY) (stPrev : Digest64) (pend : ByteArray) :
    FractionLE (fun y : WhirQromY => whirR5BadAt ctx D stPrev pend y)
      ((15 / 16 : ℝ) / (2 : ℝ) ^ 261) := by
  by_cases hex : ∃ dSc r4 c0 c2,
      decodeDigest64 pend = some dSc ∧ dbR4OfSt ctx D stPrev = some r4 ∧
      dbPreimageSc D dSc = some (c0, c2)
  · obtain ⟨dSc, r4, c0, c2, hd0, h4, hs⟩ := hex
    have hJ0 : (cosetDom0 ctx.logDom0 ctx.logLeaves0).card * (ctx.rc0.cert.d - 1) <
        ctx.rc0.cert.thrLo ^ 2 := by rw [hctx.dom0_card]; exact hctx.step0Ok.1.2.1
    have hL0 : (singleJohnsonList (cosetDom0 ctx.logDom0 ctx.logLeaves0)
        ctx.rc0.cert.d ctx.rc0.cert.thrLo (dbRound0Word ctx D r4.r3.r2.r1)).card ≤
        johnsonListBound ctx.rc0.cert.n ctx.rc0.cert.d ctx.rc0.cert.thrLo := by
      rw [← hctx.dom0_card]; exact singleJohnsonList_card_le hJ0 _
    have hD3 : (cosetDom3 ctx.logDom0 ctx.logLeaves0).card = ctx.rc0.cert.n / 2 ^ 3 := by
      rw [cosetDom3_card hctx.dom0Eq hctx.dom0Le32, hctx.n0Eq, hctx.dom0Eq]
      rw [show 2 ^ (ctx.logLeaves0 + 3) = 2 ^ ctx.logLeaves0 * 8 by ring,
        show 2 ^ 3 = 8 from rfl, Nat.mul_div_cancel _ (by decide)]
    let w₂ := foldWordStep (GoldilocksExt5.toModel r4.α1)
      (foldWordStep (GoldilocksExt5.toModel r4.r3.α0) (dbRound0Word ctx D r4.r3.r2.r1)
        (cosetRep1 ctx.logDom0 ctx.logLeaves0))
      (cosetRep2 ctx.logDom0 ctx.logLeaves0)
    have hf := fractionLE_subFold_and_sc ctx.rc0 3 hctx.sub3Ok _ hD3
      (evenWord w₂ (cosetRep3 ctx.logDom0 ctx.logLeaves0))
      (oddWord w₂ (cosetRep3 ctx.logDom0 ctx.logLeaves0))
      _ hL0
      (fun P => foldFirst (GoldilocksExt5.toModel r4.α1)
        (foldFirst (GoldilocksExt5.toModel r4.r3.α0) (polyTable (ctx.m1 + 3) P)))
      (foldFirst (GoldilocksExt5.toModel r4.α1)
        (foldFirst (GoldilocksExt5.toModel r4.r3.α0)
          (whirWeight0 ctx.evalPt (GoldilocksExt5.toModel r4.r3.r2.combRand)
            (GoldilocksExt5.toModel r4.r3.r2.r1.ood0Pt0)
            (GoldilocksExt5.toModel r4.r3.r2.r1.ood0Pt1))))
      (r4.claim2 ctx) (GoldilocksExt5.toModel c0) (GoldilocksExt5.toModel c2)
    refine ((fractionLE_whirQromY_abs_ext5 hf).mono_left fun y hy => ?_).mono_right
      err_three_quarters_plus_xof5
    rcases hy with ⟨dSc', r4', c0', c2', hd', h4', hs', hhit⟩
    have hde : dSc' = dSc := Option.some.inj (hd'.symm.trans hd0); subst hde
    have hr4e : r4' = r4 := Option.some.inj (h4'.symm.trans h4); subst hr4e
    rcases Prod.mk.inj (Option.some.inj (hs'.symm.trans hs)) with ⟨rfl, rfl⟩
    exact (xofHit1_iff_match _ _).mp hhit
  · exact fractionLE_false_whir.mono_left fun y ⟨dSc, r4, c0, c2, hd0, h4, hs, _⟩ =>
      hex ⟨dSc, r4, c0, c2, hd0, h4, hs⟩

private theorem fractionLE_whirR6BadAt {ctx : WhirQromCtx} (hctx : ctx.OK)
    (D : WhirQromX → Option WhirQromY) (pend : ByteArray) :
    FractionLE (fun y : WhirQromY => whirR6BadAt ctx D pend y)
      ((15 / 16 : ℝ) / (2 : ℝ) ^ 261) := by
  rcases Option.eq_none_or_eq_some (decodeDigest64 pend) with hd0 | ⟨root1, hd0⟩
  · exact fractionLE_false_whir.mono_left fun y ⟨r1, h1, _⟩ => by rw [hd0] at h1; cases h1
  · have hJ1 : (cosetDom0 ctx.logDom1 ctx.logLeaves1).card * (ctx.rc1.cert.d - 1) <
        ctx.rc1.cert.thrLo ^ 2 := by rw [hctx.dom1_card]; exact hctx.rc1Ok.2.1
    have hL1Card : (dbRound1JohnsonList D ctx.pAct ctx.rc1 root1).card ≤
        johnsonListBound ctx.rc1.cert.n ctx.rc1.cert.d ctx.rc1.cert.thrLo := by
      unfold dbRound1JohnsonList; rw [← hctx.dom1_card]; exact singleJohnsonList_card_le hJ1 _
    have hDeg1 : ∀ P ∈ dbRound1JohnsonList D ctx.pAct ctx.rc1 root1,
        P.natDegree < ctx.rc1.cert.d := fun P hP => by
      have hdP := (mem_singleJohnsonList.mp hP).1
      by_cases h0 : P = 0
      · subst h0; simp; rw [hctx.d1Eq]; exact Nat.two_pow_pos _
      · rw [Polynomial.degree_eq_natDegree h0] at hdP; exact_mod_cast hdP
    have hOod : FractionLE (fun z0 : Fp5Model =>
          ∃ P₁ ∈ dbRound1JohnsonList D ctx.pAct ctx.rc1 root1,
            ∃ P₂ ∈ dbRound1JohnsonList D ctx.pAct ctx.rc1 root1,
              P₁ ≠ P₂ ∧ P₁.eval z0 = P₂.eval z0)
        ((3 / 4 : ℝ) / (2 : ℝ) ^ 261) := by
      refine (whir_ood_list_unique _ hDeg1).mono_right ?_
      refine le_trans ?_ (ctx.rc1.ood_err_le_261 hctx.rc1OodShift)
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
      exact (le_add_of_nonneg_right hpos).trans err_three_quarters_plus_xof10_288

private theorem fractionLE_whirPowBadAt {ctx : WhirQromCtx} (hctx : ctx.OK)
    (D : WhirQromX → Option WhirQromY) (st7 : Digest64) :
    FractionLE (fun y : WhirQromY => whirPowBadAt ctx D st7 y)
      ((15 / 16 : ℝ) / (2 : ℝ) ^ 261) := by
  have hlog : ctx.logLeaves0 < 64 := by have := hctx.dom0Eq; have := hctx.dom0Le32; omega
  rcases Option.eq_none_or_eq_some (dbR7OfSt ctx D st7) with h7 | ⟨r7, h7⟩
  · exact fractionLE_false_whir.mono_left fun y ⟨_, _, _, hr7, _⟩ => by rw [h7] at hr7; cases hr7
  · have hJ1 : (cosetDom0 ctx.logDom1 ctx.logLeaves1).card * (ctx.rc1.cert.d - 1) <
        ctx.rc1.cert.thrLo ^ 2 := by rw [hctx.dom1_card]; exact hctx.rc1Ok.2.1
    have hL1Card : (dbRound1JohnsonList D ctx.pAct ctx.rc1 r7.r6.root1).card ≤
        johnsonListBound ctx.rc1.cert.n ctx.rc1.cert.d ctx.rc1.cert.thrLo := by
      unfold dbRound1JohnsonList; rw [← hctx.dom1_card]; exact singleJohnsonList_card_le hJ1 _
    have hq200 : ctx.rc0.numQueries + 3 ≤ 200 := by have := hctx.q0Bound; omega
    have hSh := fun pref : Fin ctx.rc0.numQueries → UInt64 =>
      fractionLE_shiftBatchBad hq200 ctx.rc1 hctx.rc1OodShift _ hL1Card
        (foldFirst (GoldilocksExt5.toModel r7.r6.r5.α2)
          (foldFirst (GoldilocksExt5.toModel r7.r6.r5.r4.α1)
            (foldFirst (GoldilocksExt5.toModel r7.r6.r5.r4.r3.α0)
              (whirWeight0 ctx.evalPt
                (GoldilocksExt5.toModel r7.r6.r5.r4.r3.r2.combRand)
                (GoldilocksExt5.toModel r7.r6.r5.r4.r3.r2.r1.ood0Pt0)
                (GoldilocksExt5.toModel r7.r6.r5.r4.r3.r2.r1.ood0Pt1)))))
        (r7.r6.r5.claim3 ctx)
        (GoldilocksExt5.toModel r7.r6.ood1Pt0) (GoldilocksExt5.toModel r7.ood1Val0)
        (GoldilocksExt5.toModel r7.r6.ood1Pt1) (GoldilocksExt5.toModel r7.ood1Val1)
        (fun j => cosetDom3Pt ctx.logDom0 ctx.logLeaves0
          ⟨maskQueryWord ctx.logLeaves0 (pref j), maskQueryWord_lt hlog _⟩)
        (fun j => foldWordStep (GoldilocksExt5.toModel r7.r6.r5.α2)
          (foldWordStep (GoldilocksExt5.toModel r7.r6.r5.r4.α1)
            (foldWordStep (GoldilocksExt5.toModel r7.r6.r5.r4.r3.α0)
              (dbRound0Word ctx D r7.r6.r5.r4.r3.r2.r1)
              (cosetRep1 ctx.logDom0 ctx.logLeaves0))
            (cosetRep2 ctx.logDom0 ctx.logLeaves0))
          (cosetRep3 ctx.logDom0 ctx.logLeaves0)
          (cosetDom3Pt ctx.logDom0 ctx.logLeaves0
            ⟨maskQueryWord ctx.logLeaves0 (pref j), maskQueryWord_lt hlog _⟩))
    have hAll := fractionLE_whirQromY_powQueryAndShift hctx.qpowPos hctx.qpowLt hlog
      hctx.q0Bound (r8BadQuerySet ctx D r7) _ hSh
    refine (hAll.mono_left fun y hy => ?_).mono_right ?_
    · rcases hy with ⟨_, _, r7', hr7', hbad⟩
      have heq : r7' = r7 := Option.some.inj (hr7'.symm.trans h7); subst heq
      exact hbad.imp_right fun hh => (xofHitAt_iff_match _ _ _).mp hh
    · have hB8 : 8 * (r8BadQuerySet ctx D r7).card ≤ ctx.rc0.cert.thrHi := by
        have hlt := r8BadQuerySet_card_lt ctx D r7 hctx.step0Ok.1.1.thrLo_pos
        have hle := (WhirCert.thrLo_le hctx.step0Ok.1.1).trans (WhirCert.thr_le hctx.step0Ok.1.1)
        omega
      have hratio : ((r8BadQuerySet ctx D r7).card : ℝ) / ((2 ^ ctx.logLeaves0 : ℕ) : ℝ) ≤
          (ctx.rc0.cert.thrHi : ℝ) / (ctx.rc0.cert.n : ℝ) := by
        have hn0 : (ctx.rc0.cert.n : ℝ) = 8 * ((2 ^ ctx.logLeaves0 : ℕ) : ℝ) := by
          rw [hctx.n0Eq, hctx.dom0Eq, pow_add]; push_cast; ring
        rw [hn0]
        have hpos : (0 : ℝ) < ((2 ^ ctx.logLeaves0 : ℕ) : ℝ) :=
          Nat.cast_pos.mpr (Nat.two_pow_pos _)
        rw [div_le_div_iff₀ hpos (by positivity)]
        have hB8r : (8 : ℝ) * ((r8BadQuerySet ctx D r7).card : ℝ) ≤
            (ctx.rc0.cert.thrHi : ℝ) := by exact_mod_cast hB8
        nlinarith
      have hqpow : (1 / (2 : ℝ) ^ ctx.rc0.qpow) *
          (((r8BadQuerySet ctx D r7).card : ℝ) / ((2 ^ ctx.logLeaves0 : ℕ) : ℝ)) ^
            ctx.rc0.numQueries ≤ (3 / 4 : ℝ) / (2 : ℝ) ^ 261 := by
        have hpow := pow_le_pow_left₀ (by positivity) hratio ctx.rc0.numQueries
        have h1pow : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ ctx.rc0.qpow :=
          div_nonneg zero_le_one (pow_nonneg (by norm_num) _)
        calc (1 / (2 : ℝ) ^ ctx.rc0.qpow) *
              (((r8BadQuerySet ctx D r7).card : ℝ) / ((2 ^ ctx.logLeaves0 : ℕ) : ℝ)) ^
                ctx.rc0.numQueries
            ≤ (1 / (2 : ℝ) ^ ctx.rc0.qpow) *
                ((ctx.rc0.cert.thrHi : ℝ) / (ctx.rc0.cert.n : ℝ)) ^ ctx.rc0.numQueries :=
              mul_le_mul_of_nonneg_left hpow h1pow
          _ = ((ctx.rc0.cert.thrHi : ℝ) / (ctx.rc0.cert.n : ℝ)) ^ ctx.rc0.numQueries /
                (2 : ℝ) ^ ctx.rc0.qpow := by rw [one_div, inv_mul_eq_div]
          _ ≤ (3 / 4 : ℝ) / (2 : ℝ) ^ 261 := ctx.rc0.query_err_le_261 hctx.step0Ok.1
      have h2pow : ((2 ^ ctx.logLeaves0 : ℕ) : ℝ) = (2 : ℝ) ^ ctx.logLeaves0 := by push_cast; rfl
      rw [h2pow] at hqpow
      have h12 :
          (1 / (2 : ℝ) ^ ctx.rc0.qpow) *
            (((r8BadQuerySet ctx D r7).card : ℝ) / (2 : ℝ) ^ ctx.logLeaves0) ^ ctx.rc0.numQueries +
            ((1 / 8 : ℝ) / (2 : ℝ) ^ 261 + 5 / (2 : ℝ) ^ 384) ≤
          (3 / 4 : ℝ) / (2 : ℝ) ^ 261 + ((1 / 8 : ℝ) / (2 : ℝ) ^ 261 + 5 / (2 : ℝ) ^ 384) := by
        generalize (2 : ℝ) ^ 261 = A at hqpow ⊢; generalize (2 : ℝ) ^ 384 = B
        linarith
      exact h12.trans err_seven_eighths_plus_xof5

/-- **Per-Key `FractionLE` Bound (`≤ (15 / 16) / 2 ^ 261`) for EVERY `(D, x)`!** -/
theorem fractionLE_whirKeyBadAt {ctx : WhirQromCtx} (hctx : ctx.OK)
    (D : WhirQromX → Option WhirQromY) (x : WhirQromX) :
    FractionLE (fun y : WhirQromY => whirKeyBadAt ctx D x y) ((15 / 16 : ℝ) / (2 : ℝ) ^ 261) := by
  cases x with
  | compress _ _ _ =>
    exact fractionLE_false_whir.mono_left fun y h => by
      rcases h with ⟨_, _, _, _, h1, _⟩ | ⟨_, _, _, h1, _⟩ <;> cases h1
  | hash dom bb =>
    by_cases hAbs : dom = .whirAbsorb
    · subst hAbs
      rcases Option.eq_none_or_eq_some (decodeAbsorbMsg bb.toByteArray) with hd | ⟨⟨r, stPrev, pend⟩, hd⟩
      · exact fractionLE_false_whir.mono_left fun y h => by
          rcases h with ⟨bb', r', st', p', hx, hd', _⟩ | ⟨_, _, _, hx, _⟩
          · injection hx with _ hbb; subst hbb; rw [hd] at hd'; cases hd'
          · injection hx with hdom; cases hdom
      · have hmain : FractionLE (fun y => whirAbsorbBadAt ctx D r stPrev pend y)
            ((15 / 16 : ℝ) / (2 : ℝ) ^ 261) := by
          by_cases hr1 : r = 1
          · exact (fractionLE_whirR1BadAt hctx D pend).mono_left fun y h => by
              rcases h with ⟨_, h1⟩ | ⟨h2, _⟩ | ⟨h3, _⟩ | ⟨h4, _⟩ | ⟨h5, _⟩ | ⟨h6, _⟩
              · exact h1
              all_goals subst hr1; contradiction
          · by_cases hr2 : r = 2
            · exact (fractionLE_whirR2BadAt hctx D stPrev pend).mono_left fun y h => by
                rcases h with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h3, _⟩ | ⟨h4, _⟩ | ⟨h5, _⟩ | ⟨h6, _⟩
                · exact absurd h1 hr1
                · exact h2
                all_goals subst hr2; contradiction
            · by_cases hr3 : r = 3
              · exact (fractionLE_whirR3BadAt hctx D stPrev pend).mono_left fun y h => by
                  rcases h with ⟨h1, _⟩ | ⟨h2, _⟩ | ⟨_, h3⟩ | ⟨h4, _⟩ | ⟨h5, _⟩ | ⟨h6, _⟩
                  · exact absurd h1 hr1
                  · exact absurd h2 hr2
                  · exact h3
                  all_goals subst hr3; contradiction
              · by_cases hr4 : r = 4
                · exact (fractionLE_whirR4BadAt hctx D stPrev pend).mono_left fun y h => by
                    rcases h with ⟨h1, _⟩ | ⟨h2, _⟩ | ⟨h3, _⟩ | ⟨_, h4⟩ | ⟨h5, _⟩ | ⟨h6, _⟩
                    · exact absurd h1 hr1
                    · exact absurd h2 hr2
                    · exact absurd h3 hr3
                    · exact h4
                    all_goals subst hr4; contradiction
                · by_cases hr5 : r = 5
                  · exact (fractionLE_whirR5BadAt hctx D stPrev pend).mono_left fun y h => by
                      rcases h with ⟨h1, _⟩ | ⟨h2, _⟩ | ⟨h3, _⟩ | ⟨h4, _⟩ | ⟨_, h5⟩ | ⟨h6, _⟩
                      · exact absurd h1 hr1
                      · exact absurd h2 hr2
                      · exact absurd h3 hr3
                      · exact absurd h4 hr4
                      · exact h5
                      · subst hr5; contradiction
                  · by_cases hr6 : r = 6
                    · exact (fractionLE_whirR6BadAt hctx D pend).mono_left fun y h => by
                        rcases h with ⟨h1, _⟩ | ⟨h2, _⟩ | ⟨h3, _⟩ | ⟨h4, _⟩ | ⟨h5, _⟩ | ⟨_, h6⟩
                        · exact absurd h1 hr1
                        · exact absurd h2 hr2
                        · exact absurd h3 hr3
                        · exact absurd h4 hr4
                        · exact absurd h5 hr5
                        · exact h6
                    · exact fractionLE_false_whir.mono_left fun y h => by
                        rcases h with ⟨h1, _⟩ | ⟨h2, _⟩ | ⟨h3, _⟩ | ⟨h4, _⟩ | ⟨h5, _⟩ | ⟨h6, _⟩
                        · exact absurd h1 hr1
                        · exact absurd h2 hr2
                        · exact absurd h3 hr3
                        · exact absurd h4 hr4
                        · exact absurd h5 hr5
                        · exact absurd h6 hr6
        exact hmain.mono_left fun y h => by
          rcases h with ⟨bb', r', st', p', hx, hd', hbad⟩ | ⟨_, _, _, hx, _⟩
          · injection hx with _ hbb; subst hbb
            have heq := Option.some.inj (hd'.symm.trans hd)
            simp only [Prod.mk.injEq] at heq
            obtain ⟨rfl, rfl, rfl⟩ := heq; exact hbad
          · injection hx with hdom; cases hdom
    · by_cases hPow : dom = .whirPow
      · subst hPow
        rcases Option.eq_none_or_eq_some (decodePowMsg bb.toByteArray) with hd | ⟨⟨nonce, st7⟩, hd⟩
        · exact fractionLE_false_whir.mono_left fun y h => by
            rcases h with ⟨_, _, _, _, hx, _⟩ | ⟨bb', _, _, hx, hd', _⟩
            · injection hx with hdom; cases hdom
            · injection hx with _ hbb; subst hbb; rw [hd] at hd'; cases hd'
        · exact (fractionLE_whirPowBadAt hctx D st7).mono_left fun y h => by
            rcases h with ⟨_, _, _, _, hx, _⟩ | ⟨bb', n', st', hx, hd', hbad⟩
            · injection hx with hdom; cases hdom
            · injection hx with _ hbb; subst hbb
              rcases Prod.mk.inj (Option.some.inj (hd'.symm.trans hd)) with ⟨rfl, rfl⟩
              exact hbad
      · exact fractionLE_false_whir.mono_left fun y h => by
          rcases h with ⟨_, _, _, _, hx, _⟩ | ⟨_, _, _, hx, _⟩
          · injection hx with hdom; exact hAbs hdom
          · injection hx with hdom; exact hPow hdom

/-! ## 6. Unconditional 128-bit PQ QROM Soundness Bound on `WhirDbBad ctx` -/

theorem whir_qrom_db_bound_128_arith {W : Type*} [Fintype W]
    {ctx : WhirQromCtx} (hctx : ctx.OK)
    {V : WhirQromX → WhirQromY → QState W → QState W} (hV : ∀ x u, IsUnitary (V x u))
    (alg : QQueryAlgorithm (WhirQromX × W) WhirQromX WhirQromY)
    (hO : ∀ k, alg.oracleU k = compressedOracle V)
    {N : ℕ} (hN : N ≤ 2 ^ 128)
    [DecidablePred (WhirDbBad ctx)] :
    measProb (fun s => WhirDbBad ctx s.2) (runAlg alg N) ≤
      (31 / 32 : ℝ) * ((N : ℝ) / (2 : ℝ) ^ 128) ^ 2 := by
  have hEmpty : ¬ WhirDbBad ctx emptyDB := by
    rintro (⟨_, _, _, _, _, _, h1, _⟩ | ⟨_, _, h1, _⟩) <;> cases h1
  let ε_enter : ℕ → ℝ := fun k =>
    (15 / 16 : ℝ) / (2 : ℝ) ^ 261 +
      ((4 * (k + 1) : ℕ) : ℝ) / (Fintype.card Digest64 : ℝ)
  let ε_leave : ℕ → ℝ := fun k =>
    ((4 * (k + 1) : ℕ) : ℝ) / (Fintype.card Digest64 : ℝ)
  have hLeave : ∀ k D x, dbSize D ≤ k → D x = none → WhirDbBad ctx D →
      FractionLE (fun u : WhirQromY => ¬ WhirDbBad ctx (Function.update D x (some u)))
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
          have hStill := (whirKeyBadAt_update_of_not_touched hCol hxNone huNotT huNotX0).mpr hk0
          exact hNot (Or.inr ⟨x0, y0, by rwa [Function.update_of_ne hx0Ne], hStill⟩)
        · dsimp only [ε_leave]; gcongr
          exact (dbTouchedDigests_card_le D).trans (by omega)
  have hEnter : ∀ k D x, dbSize D ≤ k → D x = none → ¬ WhirDbBad ctx D →
      FractionLE (fun u : WhirQromY => WhirDbBad ctx (Function.update D x (some u)))
        (ε_enter k) := by
    intro k D x hsz hxNone hNotBad
    have hNoCol : ¬ DbHasCollision whirObs D := fun hc => hNotBad (Or.inl hc)
    have hNoKey : ∀ x0 y0, D x0 = some y0 → ¬ whirKeyBadAt ctx D x0 y0 :=
      fun x0 y0 hx0 hk0 => hNotBad (Or.inr ⟨x0, y0, hx0, hk0⟩)
    let excl : Finset Digest64 := dbTouchedDigests D ∪ keyRefDigests x
    have hexcl_card : excl.card ≤ 4 * (k + 1) := by
      have h1 : excl.card ≤ (dbTouchedDigests D).card + (keyRefDigests x).card :=
        Finset.card_union_le (dbTouchedDigests D) (keyRefDigests x)
      have h2 := dbTouchedDigests_card_le D
      have h3 := keyRefDigests_card_le x
      omega
    have hA := fractionLE_whirKeyBadAt hctx D x
    have hB : FractionLE (fun u : WhirQromY => u 0 ∈ excl)
        (((4 * (k + 1) : ℕ) : ℝ) / (Fintype.card Digest64 : ℝ)) :=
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
          exact (whirKeyBadAt_update_of_not_touched hNoCol hxNone huT huX).mp hk0'
        · rw [Function.update_of_ne hx0] at hx0'
          have huX0 : u 0 ∉ keyRefDigests x0 := fun hmem =>
            huT (mem_dbTouched_of_mentioned (mem_dbMentionedDigests (by rw [hx0']; rfl) hmem))
          exact absurd ((whirKeyBadAt_update_of_not_touched hNoCol hxNone huT huX0).mp hk0')
            (hNoKey x0 y0 hx0')
  have hEpsNonneg : (0 : ℝ) ≤ (15 / 16 : ℝ) / (2 : ℝ) ^ 261 :=
    div_nonneg (by norm_num) (pow_nonneg (by norm_num) _)
  have hBound := compressed_oracle_combined_bound (D_dig := Digest64) hV alg hO (WhirDbBad ctx)
    hEmpty (C1h := 16) (C2h := 100) (ε_rbr := (15 / 16 : ℝ) / (2 : ℝ) ^ 261)
    (by norm_num) (by norm_num) hEpsNonneg ε_enter ε_leave
    (fun k => add_nonneg hEpsNonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
    (fun k => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    hEnter hLeave
    (fun k => by
      dsimp only [ε_enter]
      have hkpos : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / (Fintype.card Digest64 : ℝ) :=
        div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      have hcast : ((4 * (k + 1) : ℕ) : ℝ) = 4 * ((k + 1 : ℕ) : ℝ) := by push_cast; rfl
      rw [hcast]
      have hrew : 16 * (4 * ((k + 1 : ℕ) : ℝ) / (Fintype.card Digest64 : ℝ)) =
          64 * (((k + 1 : ℕ) : ℝ) / (Fintype.card Digest64 : ℝ)) := by ring
      have hrew2 : (100 : ℝ) * ((k + 1 : ℕ) : ℝ) / (Fintype.card Digest64 : ℝ) =
          100 * (((k + 1 : ℕ) : ℝ) / (Fintype.card Digest64 : ℝ)) := by ring
      rw [mul_add, hrew, hrew2]
      generalize (2 : ℝ) ^ 261 = A
      linarith)
    (fun k => by
      dsimp only [ε_leave]
      have hcast : ((4 * (k + 1) : ℕ) : ℝ) = 4 * ((k + 1 : ℕ) : ℝ) := by push_cast; rfl
      have h1 : (0 : ℝ) ≤ 16 * ((15 / 16 : ℝ) / (2 : ℝ) ^ 261) := mul_nonneg (by norm_num) hEpsNonneg
      have hkpos : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / (Fintype.card Digest64 : ℝ) :=
        div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      rw [hcast]
      have hrew : 20 * (4 * ((k + 1 : ℕ) : ℝ) / (Fintype.card Digest64 : ℝ)) =
          80 * (((k + 1 : ℕ) : ℝ) / (Fintype.card Digest64 : ℝ)) := by ring
      have hrew2 : (100 : ℝ) * ((k + 1 : ℕ) : ℝ) / (Fintype.card Digest64 : ℝ) =
          100 * (((k + 1 : ℕ) : ℝ) / (Fintype.card Digest64 : ℝ)) := by ring
      rw [hrew, hrew2]
      generalize (2 : ℝ) ^ 261 = A at h1 ⊢
      linarith)
    N
  exact hBound.trans (whir_qrom_128_arith hN)

theorem whir_qrom_db_bound_128 {W : Type*} [Fintype W]
    {ctx : WhirQromCtx} (hctx : ctx.OK)
    {V : WhirQromX → WhirQromY → QState W → QState W} (hV : ∀ x u, IsUnitary (V x u))
    (alg : QQueryAlgorithm (WhirQromX × W) WhirQromX WhirQromY)
    (hO : ∀ k, alg.oracleU k = compressedOracle V)
    {N : ℕ} (hN : N ≤ 2 ^ 128)
    [DecidablePred (WhirDbBad ctx)] :
    measProb (fun s => WhirDbBad ctx s.2) (runAlg alg N) ≤
      ((N : ℝ) / (2 : ℝ) ^ 128) ^ 2 := by
  have h1 := whir_qrom_db_bound_128_arith hctx hV alg hO hN
  have hsq : (0 : ℝ) ≤ ((N : ℝ) / (2 : ℝ) ^ 128) ^ 2 := sq_nonneg _
  generalize (2 : ℝ) ^ 128 = T at h1 hsq ⊢
  linarith

private theorem div_two_pow_sq_le_decay {k s N : ℕ} (hs : s ≤ k) (hN : N ≤ 2 ^ (k - s)) :
    ((N : ℝ) / (2 : ℝ) ^ k) ^ 2 ≤ 1 / (2 : ℝ) ^ (2 * s) := by
  have h2pos : (0 : ℝ) < 2 := by norm_num
  have hNr : (N : ℝ) ≤ (2 : ℝ) ^ (k - s) := by
    have h1 : (N : ℝ) ≤ ((2 ^ (k - s) : ℕ) : ℝ) := Nat.cast_le.mpr hN
    simpa using h1
  have hk : (2 : ℝ) ^ k = (2 : ℝ) ^ (k - s) * (2 : ℝ) ^ s := by
    rw [← pow_add, Nat.sub_add_cancel hs]
  have hsp : (0 : ℝ) < (2 : ℝ) ^ s := pow_pos h2pos s
  have hsubp : (0 : ℝ) < (2 : ℝ) ^ (k - s) := pow_pos h2pos (k - s)
  have hratio : (N : ℝ) / (2 : ℝ) ^ k ≤ 1 / (2 : ℝ) ^ s := by
    rw [hk, div_le_div_iff₀ (mul_pos hsubp hsp) hsp, one_mul]
    exact mul_le_mul_of_nonneg_right hNr hsp.le
  calc ((N : ℝ) / (2 : ℝ) ^ k) ^ 2
      ≤ (1 / (2 : ℝ) ^ s) ^ 2 :=
        pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) (pow_nonneg h2pos.le k)) hratio 2
    _ = 1 / (2 : ℝ) ^ (2 * s) := by rw [div_pow, one_pow, ← pow_mul, mul_comm s 2]

private theorem mul_31_32_sq_lt_one {k N : ℕ} (hN : N ≤ 2 ^ k) :
    (31 / 32 : ℝ) * ((N : ℝ) / (2 : ℝ) ^ k) ^ 2 < 1 := by
  have hkpos : (0 : ℝ) < (2 : ℝ) ^ k := pow_pos (by norm_num) k
  have hNr : (N : ℝ) ≤ (2 : ℝ) ^ k := by
    have h1 : (N : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := Nat.cast_le.mpr hN
    simpa using h1
  have hratio : (N : ℝ) / (2 : ℝ) ^ k ≤ 1 := (div_le_one hkpos).mpr hNr
  have hsq : ((N : ℝ) / (2 : ℝ) ^ k) ^ 2 ≤ 1 := by
    calc ((N : ℝ) / (2 : ℝ) ^ k) ^ 2 ≤ 1 ^ 2 :=
          pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) hkpos.le) hratio 2
      _ = 1 := one_pow 2
  linarith

set_option maxRecDepth 2000 in
theorem whir_qrom_db_bound_128_lt_one {W : Type*} [Fintype W]
    {ctx : WhirQromCtx} (hctx : ctx.OK)
    {V : WhirQromX → WhirQromY → QState W → QState W} (hV : ∀ x u, IsUnitary (V x u))
    (alg : QQueryAlgorithm (WhirQromX × W) WhirQromX WhirQromY)
    (hO : ∀ k, alg.oracleU k = compressedOracle V)
    {N : ℕ} (hN : N ≤ 2 ^ 128)
    [DecidablePred (WhirDbBad ctx)] :
    measProb (fun s => WhirDbBad ctx s.2) (runAlg alg N) < (1 : ℝ) :=
  lt_of_le_of_lt (whir_qrom_db_bound_128_arith hctx hV alg hO hN) (mul_31_32_sq_lt_one hN)

theorem whir_qrom_db_bound_128_decay {W : Type*} [Fintype W]
    {ctx : WhirQromCtx} (hctx : ctx.OK)
    {V : WhirQromX → WhirQromY → QState W → QState W} (hV : ∀ x u, IsUnitary (V x u))
    (alg : QQueryAlgorithm (WhirQromX × W) WhirQromX WhirQromY)
    (hO : ∀ k, alg.oracleU k = compressedOracle V)
    {s N : ℕ} (hs : s ≤ 128) (hN : N ≤ 2 ^ (128 - s))
    [DecidablePred (WhirDbBad ctx)] :
    measProb (fun s' => WhirDbBad ctx s'.2) (runAlg alg N) ≤ 1 / (2 : ℝ) ^ (2 * s) := by
  have hN128 : N ≤ 2 ^ 128 := hN.trans (Nat.pow_le_pow_right (by decide) (by omega))
  exact (whir_qrom_db_bound_128 hctx hV alg hO hN128).trans (div_two_pow_sq_le_decay hs hN)

end Cryptix.CertiWHIR.Qrom

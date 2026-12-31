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

/-- Pure flat decoder for a `.whirPow` preimage key. -/
noncomputable def powKeyInfoOfOpt (o : Option WhirQromX) : Option (UInt64 × Digest64) :=
  match o with
  | none => none
  | some x =>
    match x with
    | .compress _ _ _ => none
    | .hash d bb => if d == .whirPow then decodePowMsg bb.toByteArray else none

/-- Pure flat decoder for a `.whirSumcheck` residual coefficient array preimage key. -/
noncomputable def taggedResOfOpt (len : ℕ) (o : Option WhirQromX) : Option (Array GoldilocksExt5) :=
  match o with
  | none => none
  | some x =>
    match x with
    | .compress _ _ _ => none
    | .hash d bb => if d == .whirSumcheck then decodeExt5Arr len bb.toByteArray else none

/-- Look up the unique `.whirAbsorb` entry in `D` whose primary output is `st`. -/
noncomputable def dbAbsorbInfo (D : WhirQromX → Option WhirQromY) (st : Digest64) :
    Option (UInt64 × Digest64 × ByteArray × WhirQromY) :=
  (dbPreimage D st).bind fun x =>
    (absorbKeyInfoOfOpt (some x)).bind fun info =>
      (D x).map fun y => (info.1, info.2.1, info.2.2, y)

/-- Look up the unique `.whirPow` entry in `D` whose primary output is `dPow`. -/
noncomputable def dbPowInfo (D : WhirQromX → Option WhirQromY) (dPow : Digest64) :
    Option (UInt64 × Digest64 × WhirQromY) :=
  (dbPreimage D dPow).bind fun x =>
    (powKeyInfoOfOpt (some x)).bind fun info =>
      (D x).map fun y => (info.1, info.2, y)

noncomputable def dbPreimageExt5 (D : WhirQromX → Option WhirQromY)
    (dom : Blake2bDomain) (d : Digest64) : Option GoldilocksExt5 :=
  taggedExt5OfOpt dom (dbPreimage D d)

noncomputable def dbPreimageSc (D : WhirQromX → Option WhirQromY)
    (d : Digest64) : Option (GoldilocksExt5 × GoldilocksExt5) :=
  taggedScOfOpt (dbPreimage D d)

noncomputable def dbPreimageRes (D : WhirQromX → Option WhirQromY)
    (len : ℕ) (d : Digest64) : Option (Array GoldilocksExt5) :=
  taggedResOfOpt len (dbPreimage D d)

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

theorem dbExtractRoundWord_update_of_ne_root {D : WhirQromX → Option WhirQromY}
    {xNew : WhirQromX} {u : WhirQromY} {pAct : WhirParams} {r : ℕ} {root : Digest64}
    (hNoCol : ¬ DbHasCollision whirObs D) (hxNone : D xNew = none)
    (hu : u 0 ∉ dbTouchedDigests D) (hneR : u 0 ≠ root) :
    dbExtractRoundWord (Function.update D xNew (some u)) pAct r root =
    dbExtractRoundWord D pAct r root := by
  classical
  funext x; unfold dbExtractRoundWord; dsimp only
  split_ifs with h
  · rw [dbExtractMerkleLeaf_update_of_ne_root hNoCol hxNone hu hneR]
  · rfl

theorem dbRoundJohnsonList_update_of_ne_root {D : WhirQromX → Option WhirQromY}
    {xNew : WhirQromX} {u : WhirQromY} {pAct : WhirParams} {r : ℕ}
    {rc : WhirMCA.WhirRoundCert} {root : Digest64}
    (hNoCol : ¬ DbHasCollision whirObs D) (hxNone : D xNew = none)
    (hu : u 0 ∉ dbTouchedDigests D) (hneR : u 0 ≠ root) :
    dbRoundJohnsonList (Function.update D xNew (some u)) pAct r rc root =
    dbRoundJohnsonList D pAct r rc root := by
  unfold dbRoundJohnsonList
  rw [dbExtractRoundWord_update_of_ne_root hNoCol hxNone hu hneR]

theorem dbRound1JohnsonList_update_of_ne_root {D : WhirQromX → Option WhirQromY}
    {xNew : WhirQromX} {u : WhirQromY} {pAct : WhirParams} {rc1 : WhirMCA.WhirRoundCert}
    {root1 : Digest64}
    (hNoCol : ¬ DbHasCollision whirObs D) (hxNone : D xNew = none)
    (hu : u 0 ∉ dbTouchedDigests D) (hneR : u 0 ≠ root1) :
    dbRound1JohnsonList (Function.update D xNew (some u)) pAct rc1 root1 =
    dbRound1JohnsonList D pAct rc1 root1 :=
  dbRoundJohnsonList_update_of_ne_root hNoCol hxNone hu hneR

private theorem mem_keyRefAbsorbAux_st (st : Digest64) (o1 : Option Digest64)
    (o2 : Option (Digest64 × Digest64))
    (o5 : Option (Digest64 × Digest64 × Digest64 × Digest64 × Digest64)) :
    st ∈ keyRefAbsorbAux st o1 o2 o5 := by
  cases o1 with
  | some _ => simp [keyRefAbsorbAux]
  | none =>
    cases o2 with
    | some _ => simp [keyRefAbsorbAux]
    | none => cases o5 <;> simp [keyRefAbsorbAux]

private theorem mem_keyRefAbsorbAux_some1 (st d0 : Digest64) (o2 : Option (Digest64 × Digest64))
    (o5 : Option (Digest64 × Digest64 × Digest64 × Digest64 × Digest64)) :
    d0 ∈ keyRefAbsorbAux st (some d0) o2 o5 := by simp [keyRefAbsorbAux]

private theorem mem_keyRefAbsorbAux_some2 (st d0 d1 : Digest64)
    (o5 : Option (Digest64 × Digest64 × Digest64 × Digest64 × Digest64)) :
    d0 ∈ keyRefAbsorbAux st none (some (d0, d1)) o5 ∧
    d1 ∈ keyRefAbsorbAux st none (some (d0, d1)) o5 := by
  simp [keyRefAbsorbAux]

private theorem mem_keyRefAbsorbAux_some5 (st d0 d1 d2 d3 d4 : Digest64) :
    d0 ∈ keyRefAbsorbAux st none none (some (d0, d1, d2, d3, d4)) ∧
    d1 ∈ keyRefAbsorbAux st none none (some (d0, d1, d2, d3, d4)) ∧
    d2 ∈ keyRefAbsorbAux st none none (some (d0, d1, d2, d3, d4)) ∧
    d3 ∈ keyRefAbsorbAux st none none (some (d0, d1, d2, d3, d4)) ∧
    d4 ∈ keyRefAbsorbAux st none none (some (d0, d1, d2, d3, d4)) := by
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

private theorem decodeDigest64_none_of_five {pend : ByteArray} {d0 d1 d2 d3 d4 : Digest64}
    (hd5 : decodeDigest64Five pend = some (d0, d1, d2, d3, d4)) :
    decodeDigest64 pend = none := by
  classical
  have hs5 : pend.size = 320 := by
    unfold decodeDigest64Five at hd5
    by_cases hex5 : ∃ p : Digest64 × Digest64 × Digest64 × Digest64 × Digest64,
        digest64FiveBytes p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 = pend
    · rw [← hex5.choose_spec, digest64FiveBytes_size]
    · rw [dite_eq_right hex5] at hd5; cases hd5
  unfold decodeDigest64
  rw [dite_eq_right]
  rintro ⟨d, hd⟩
  have hs1 : pend.size = 64 := by rw [← hd, digest64Bytes_size]
  omega

private theorem decodeDigest64Pair_none_of_five {pend : ByteArray} {d0 d1 d2 d3 d4 : Digest64}
    (hd5 : decodeDigest64Five pend = some (d0, d1, d2, d3, d4)) :
    decodeDigest64Pair pend = none := by
  classical
  have hs5 : pend.size = 320 := by
    unfold decodeDigest64Five at hd5
    by_cases hex5 : ∃ p : Digest64 × Digest64 × Digest64 × Digest64 × Digest64,
        digest64FiveBytes p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 = pend
    · rw [← hex5.choose_spec, digest64FiveBytes_size]
    · rw [dite_eq_right hex5] at hd5; cases hd5
  unfold decodeDigest64Pair
  rw [dite_eq_right]
  rintro ⟨p, hp⟩
  have hs2 : pend.size = 128 := by rw [← hp, digest64PairBytes_size]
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
      have href : ∀ d ∈ keyRefAbsorbAux stP' (decodeDigest64 pend') (decodeDigest64Pair pend')
          (decodeDigest64Five pend'), d ∈ dbMentionedDigests D := fun d hd => by
        refine mem_dbMentionedDigests hxSome ?_
        dsimp only [keyRefDigests, keyRefList]
        rw [List.mem_toFinset, ite_eq_left hdom]
        unfold keyRefAbsorbOpt; rw [hinfo]; exact hd
      refine ⟨href stP' (mem_keyRefAbsorbAux_st _ _ _ _), ?_, ?_⟩
      · intro d0 hd0
        refine href d0 ?_; rw [hd0]; exact mem_keyRefAbsorbAux_some1 _ _ _ _
      · intro d0 d1 hd01
        have hnone1 := decodeDigest64_none_of_pair hd01
        refine ⟨href d0 ?_, href d1 ?_⟩
        · rw [hnone1, hd01]; exact (mem_keyRefAbsorbAux_some2 _ _ _ _).1
        · rw [hnone1, hd01]; exact (mem_keyRefAbsorbAux_some2 _ _ _ _).2
    · rw [ite_eq_right hdom] at hinfo; cases hinfo

theorem dbAbsorbInfo_mem_mentioned_five {D : WhirQromX → Option WhirQromY}
    {st stPrev : Digest64} {r : UInt64} {pend : ByteArray} {y : WhirQromY}
    (h : dbAbsorbInfo D st = some (r, stPrev, pend, y))
    {d0 d1 d2 d3 d4 : Digest64}
    (hd5 : decodeDigest64Five pend = some (d0, d1, d2, d3, d4)) :
    d0 ∈ dbMentionedDigests D ∧ d1 ∈ dbMentionedDigests D ∧ d2 ∈ dbMentionedDigests D ∧
    d3 ∈ dbMentionedDigests D ∧ d4 ∈ dbMentionedDigests D := by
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
      have href : ∀ d ∈ keyRefAbsorbAux stP' (decodeDigest64 pend') (decodeDigest64Pair pend')
          (decodeDigest64Five pend'), d ∈ dbMentionedDigests D := fun d hd => by
        refine mem_dbMentionedDigests hxSome ?_
        dsimp only [keyRefDigests, keyRefList]
        rw [List.mem_toFinset, ite_eq_left hdom]
        unfold keyRefAbsorbOpt; rw [hinfo]; exact hd
      have hnone1 := decodeDigest64_none_of_five hd5
      have hnone2 := decodeDigest64Pair_none_of_five hd5
      have hm5 := mem_keyRefAbsorbAux_some5 stP' d0 d1 d2 d3 d4
      refine ⟨href d0 ?_, href d1 ?_, href d2 ?_, href d3 ?_, href d4 ?_⟩
      · rw [hnone1, hnone2, hd5]; exact hm5.1
      · rw [hnone1, hnone2, hd5]; exact hm5.2.1
      · rw [hnone1, hnone2, hd5]; exact hm5.2.2.1
      · rw [hnone1, hnone2, hd5]; exact hm5.2.2.2.1
      · rw [hnone1, hnone2, hd5]; exact hm5.2.2.2.2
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

theorem dbPowInfo_update_of_ne {D : WhirQromX → Option WhirQromY}
    {xNew : WhirQromX} {u : WhirQromY} {dPow : Digest64}
    (hNoCol : ¬ DbHasCollision whirObs D) (hxNone : D xNew = none) (hne : u 0 ≠ dPow) :
    dbPowInfo (Function.update D xNew (some u)) dPow = dbPowInfo D dPow := by
  unfold dbPowInfo
  rw [dbPreimage_update_of_ne hNoCol hxNone hne]
  rcases Option.eq_none_or_eq_some (dbPreimage D dPow) with hp | ⟨x, hp⟩
  · rw [hp, Option.bind_none, Option.bind_none]
  · rw [hp, Option.bind_some, Option.bind_some]
    obtain ⟨y, hy, _⟩ := dbPreimage_eq_some_iff hp
    have hneX : x ≠ xNew := fun h => by rw [h, hxNone] at hy; cases hy
    rcases Option.eq_none_or_eq_some (powKeyInfoOfOpt (some x)) with hi | ⟨info, hi⟩
    · rw [hi, Option.bind_none, Option.bind_none]
    · rw [hi, Option.bind_some, Option.bind_some, Function.update_of_ne hneX]

theorem dbPreimageRes_update_of_ne {D : WhirQromX → Option WhirQromY}
    {xNew : WhirQromX} {u : WhirQromY} {len : ℕ} {d : Digest64}
    (hNoCol : ¬ DbHasCollision whirObs D) (hxNone : D xNew = none) (hne : u 0 ≠ d) :
    dbPreimageRes (Function.update D xNew (some u)) len d = dbPreimageRes D len d := by
  unfold dbPreimageRes; rw [dbPreimage_update_of_ne hNoCol hxNone hne]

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

/-! ### Multi-Round Causal Extractors (`Rounds 1..3` & Terminal Sumcheck) -/

/-- Uniform causal entry state entering Round `k ∈ {1, 2, 3}` (on `m` hypercube variables). -/
structure RoundEntryState (m : ℕ) where
  root : Digest64
  wt : (Fin m → Bool) → Fp5Model
  claim : Fp5Model

/-- Causal entry state entering Round `1` extracted from `st8` (`r = 8` PoW absorb state). -/
noncomputable def dbR8Entry (ctx : WhirQromCtx) (D : WhirQromX → Option WhirQromY)
    (st8 : Digest64) : Option (RoundEntryState ctx.m1) :=
  if hlog : ctx.logLeaves0 < 64 then
    if hq : ctx.rc0.numQueries + 60 ≤ 192 then
      (dbAbsorbInfo D st8).bind fun info =>
        if info.1 == 8 then
          (decodeDigest64 info.2.2.1).bind fun dPow =>
            (dbR7OfSt ctx D info.2.1).bind fun r7 =>
              (dbPowInfo D dPow).bind fun pinfo =>
                let ws := xofWords fun i : Fin 24 => pinfo.2.2 i.succ
                (xofScanExt5 ws ctx.rc0.numQueries).map fun res =>
                  let srM := GoldilocksExt5.toModel res.2
                  let w₀ := dbRound0Word ctx D r7.r6.r5.r4.r3.r2.r1
                  let α0M := GoldilocksExt5.toModel r7.r6.r5.r4.r3.α0
                  let α1M := GoldilocksExt5.toModel r7.r6.r5.r4.α1
                  let α2M := GoldilocksExt5.toModel r7.r6.r5.α2
                  let w₁ := foldWordStep α0M w₀ (cosetRep1 ctx.logDom0 ctx.logLeaves0)
                  let w₂ := foldWordStep α1M w₁ (cosetRep2 ctx.logDom0 ctx.logLeaves0)
                  let w₃ := foldWordStep α2M w₂ (cosetRep3 ctx.logDom0 ctx.logLeaves0)
                  let wt0 := whirWeight0 ctx.evalPt
                    (GoldilocksExt5.toModel r7.r6.r5.r4.r3.r2.combRand)
                    (GoldilocksExt5.toModel r7.r6.r5.r4.r3.r2.r1.ood0Pt0)
                    (GoldilocksExt5.toModel r7.r6.r5.r4.r3.r2.r1.ood0Pt1)
                  let wt3 := foldFirst α2M (foldFirst α1M (foldFirst α0M wt0))
                  let qPts : Fin ctx.rc0.numQueries → Fp5Model := fun j =>
                    cosetDom3Pt ctx.logDom0 ctx.logLeaves0
                      ⟨maskQueryWord ctx.logLeaves0 (ws ⟨j.val, by omega⟩),
                        maskQueryWord_lt hlog _⟩
                  let wtNext := whirWeightShift wt3 srM
                    (GoldilocksExt5.toModel r7.r6.ood1Pt0)
                    (GoldilocksExt5.toModel r7.r6.ood1Pt1) qPts
                  let clNext := r7.r6.r5.claim3 ctx +
                    srM * GoldilocksExt5.toModel r7.ood1Val0 +
                    srM ^ 2 * GoldilocksExt5.toModel r7.ood1Val1 +
                    ∑ j : Fin ctx.rc0.numQueries, srM ^ (3 + j.val) * w₃ (qPts j)
                  ⟨r7.r6.root1, wtNext, clNext⟩
        else none
    else none
  else none

theorem dbR8Entry_root_mem {ctx : WhirQromCtx} {D : WhirQromX → Option WhirQromY}
    {st8 : Digest64} {e : RoundEntryState ctx.m1} (h : dbR8Entry ctx D st8 = some e) :
    e.root ∈ dbMentionedDigests D := by
  unfold dbR8Entry at h
  split_ifs at h
  rcases Option.bind_eq_some_iff.mp h with ⟨_, _, h⟩; split_ifs at h
  rcases Option.bind_eq_some_iff.mp h with ⟨_, _, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨r7, hr7, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨_, _, h⟩
  rcases Option.map_eq_some_iff.mp h with ⟨_, _, rfl⟩
  exact (dbR7OfSt_roots_mem hr7).2

theorem dbR8Entry_update_of_not_touched {ctx : WhirQromCtx} {D : WhirQromX → Option WhirQromY}
    {xNew : WhirQromX} {u : WhirQromY} {st8 : Digest64}
    (hNoCol : ¬ DbHasCollision whirObs D) (hxNone : D xNew = none)
    (hu : u 0 ∉ dbTouchedDigests D) (hne : u 0 ≠ st8) :
    dbR8Entry ctx (Function.update D xNew (some u)) st8 = dbR8Entry ctx D st8 := by
  unfold dbR8Entry
  split_ifs with hlog hq
  · rw [dbAbsorbInfo_update_of_ne hNoCol hxNone hne]
    rcases Option.eq_none_or_eq_some (dbAbsorbInfo D st8) with hi | ⟨info, hi⟩
    · rw [hi, Option.bind_none, Option.bind_none]
    · rw [hi, Option.bind_some, Option.bind_some]
      by_cases hr : (info.1 == 8) = true
      · simp only [hr, ↓reduceIte]
        rcases Option.eq_none_or_eq_some (decodeDigest64 info.2.2.1) with hd | ⟨dPow, hd⟩
        · rw [hd, Option.bind_none, Option.bind_none]
        · rw [hd, Option.bind_some, Option.bind_some]
          have hm := dbAbsorbInfo_mem_mentioned hi
          have hneSt : u 0 ≠ info.2.1 := fun h => hu (mem_dbTouched_of_mentioned (h ▸ hm.1))
          have hneP : u 0 ≠ dPow := fun h => hu (mem_dbTouched_of_mentioned (h ▸ hm.2.1 dPow hd))
          rw [dbR7OfSt_update_of_not_touched hNoCol hxNone hu hneSt]
          rcases Option.eq_none_or_eq_some (dbR7OfSt ctx D info.2.1) with hr7 | ⟨r7, hr7⟩
          · rw [hr7, Option.bind_none, Option.bind_none]
          · rw [hr7, Option.bind_some, Option.bind_some,
              dbPowInfo_update_of_ne hNoCol hxNone hneP]
            rcases Option.eq_none_or_eq_some (dbPowInfo D dPow) with hp | ⟨pinfo, hp⟩
            · rw [hp, Option.bind_none, Option.bind_none]
            · rw [hp, Option.bind_some, Option.bind_some,
                dbRound0Word_update_of_not_touched hNoCol hxNone hu (dbR7OfSt_roots_mem hr7).1]
      · simp [hr]
  · rfl
  · rfl

/-- Generic causal states for the 5 steps inside Round `k ∈ {1, 2, 3}` (`rBase + 1 .. rBase + 5`). -/
structure InterSc1State (mOut : ℕ) where
  entry : RoundEntryState (mOut + 3)
  c0_0 : GoldilocksExt5
  c2_0 : GoldilocksExt5
  α0 : GoldilocksExt5

structure InterSc2State (mOut : ℕ) where
  s1 : InterSc1State mOut
  c0_1 : GoldilocksExt5
  c2_1 : GoldilocksExt5
  α1 : GoldilocksExt5

structure InterSc3State (mOut : ℕ) where
  s2 : InterSc2State mOut
  c0_2 : GoldilocksExt5
  c2_2 : GoldilocksExt5
  α2 : GoldilocksExt5

structure InterOodPtState (mOut : ℕ) where
  s3 : InterSc3State mOut
  nextRoot : Digest64
  oodPt0 : GoldilocksExt5
  oodPt1 : GoldilocksExt5

structure InterOodValState (mOut : ℕ) where
  s4 : InterOodPtState mOut
  oodVal0 : GoldilocksExt5
  oodVal1 : GoldilocksExt5

noncomputable def InterSc1State.claim1 {mOut : ℕ} (s1 : InterSc1State mOut) : Fp5Model :=
  (proverScPoly s1.entry.claim (GoldilocksExt5.toModel s1.c0_0)
    (GoldilocksExt5.toModel s1.c2_0)).eval (GoldilocksExt5.toModel s1.α0)

noncomputable def InterSc2State.claim2 {mOut : ℕ} (s2 : InterSc2State mOut) : Fp5Model :=
  (proverScPoly s2.s1.claim1 (GoldilocksExt5.toModel s2.c0_1)
    (GoldilocksExt5.toModel s2.c2_1)).eval (GoldilocksExt5.toModel s2.α1)

noncomputable def InterSc3State.claim3 {mOut : ℕ} (s3 : InterSc3State mOut) : Fp5Model :=
  (proverScPoly s3.s2.claim2 (GoldilocksExt5.toModel s3.c0_2)
    (GoldilocksExt5.toModel s3.c2_2)).eval (GoldilocksExt5.toModel s3.α2)

noncomputable def InterSc1State.wt1 {mOut : ℕ} (s1 : InterSc1State mOut) :
    (Fin (mOut + 2) → Bool) → Fp5Model :=
  foldFirst (GoldilocksExt5.toModel s1.α0) s1.entry.wt

noncomputable def InterSc2State.wt2 {mOut : ℕ} (s2 : InterSc2State mOut) :
    (Fin (mOut + 1) → Bool) → Fp5Model :=
  foldFirst (GoldilocksExt5.toModel s2.α1) s2.s1.wt1

noncomputable def InterSc3State.wt3 {mOut : ℕ} (s3 : InterSc3State mOut) :
    (Fin mOut → Bool) → Fp5Model :=
  foldFirst (GoldilocksExt5.toModel s3.α2) s3.s2.wt2

noncomputable def dbInterSc1 {mOut : ℕ}
    (entryOf : (WhirQromX → Option WhirQromY) → Digest64 → Option (RoundEntryState (mOut + 3)))
    (rBase : UInt64) (D : WhirQromX → Option WhirQromY) (st : Digest64) :
    Option (InterSc1State mOut) :=
  (dbAbsorbInfo D st).bind fun info =>
    if info.1 == rBase + 1 then
      (decodeDigest64 info.2.2.1).bind fun dSc =>
        (entryOf D info.2.1).bind fun entry =>
          (dbPreimageSc D dSc).bind fun sc =>
            let ws := xofWords fun i : Fin 24 => info.2.2.2 i.succ
            (xofScanExt5 ws 0).map fun res => ⟨entry, sc.1, sc.2, res.2⟩
    else none

noncomputable def dbInterSc2 {mOut : ℕ}
    (entryOf : (WhirQromX → Option WhirQromY) → Digest64 → Option (RoundEntryState (mOut + 3)))
    (rBase : UInt64) (D : WhirQromX → Option WhirQromY) (st : Digest64) :
    Option (InterSc2State mOut) :=
  (dbAbsorbInfo D st).bind fun info =>
    if info.1 == rBase + 2 then
      (decodeDigest64 info.2.2.1).bind fun dSc =>
        (dbInterSc1 entryOf rBase D info.2.1).bind fun s1 =>
          (dbPreimageSc D dSc).bind fun sc =>
            let ws := xofWords fun i : Fin 24 => info.2.2.2 i.succ
            (xofScanExt5 ws 0).map fun res => ⟨s1, sc.1, sc.2, res.2⟩
    else none

noncomputable def dbInterSc3 {mOut : ℕ}
    (entryOf : (WhirQromX → Option WhirQromY) → Digest64 → Option (RoundEntryState (mOut + 3)))
    (rBase : UInt64) (D : WhirQromX → Option WhirQromY) (st : Digest64) :
    Option (InterSc3State mOut) :=
  (dbAbsorbInfo D st).bind fun info =>
    if info.1 == rBase + 3 then
      (decodeDigest64 info.2.2.1).bind fun dSc =>
        (dbInterSc2 entryOf rBase D info.2.1).bind fun s2 =>
          (dbPreimageSc D dSc).bind fun sc =>
            let ws := xofWords fun i : Fin 24 => info.2.2.2 i.succ
            (xofScanExt5 ws 0).map fun res => ⟨s2, sc.1, sc.2, res.2⟩
    else none

noncomputable def dbInterOodPt {mOut : ℕ}
    (entryOf : (WhirQromX → Option WhirQromY) → Digest64 → Option (RoundEntryState (mOut + 3)))
    (rBase : UInt64) (D : WhirQromX → Option WhirQromY) (st : Digest64) :
    Option (InterOodPtState mOut) :=
  (dbAbsorbInfo D st).bind fun info =>
    if info.1 == rBase + 4 then
      (decodeDigest64 info.2.2.1).bind fun nextRoot =>
        (dbInterSc3 entryOf rBase D info.2.1).bind fun s3 =>
          let ws := xofWords fun i : Fin 24 => info.2.2.2 i.succ
          (xofScanTwoExt5 ws 0).map fun res => ⟨s3, nextRoot, res.2.1, res.2.2⟩
    else none

noncomputable def dbInterOodVal {mOut : ℕ}
    (entryOf : (WhirQromX → Option WhirQromY) → Digest64 → Option (RoundEntryState (mOut + 3)))
    (rBase : UInt64) (D : WhirQromX → Option WhirQromY) (st : Digest64) :
    Option (InterOodValState mOut) :=
  (dbAbsorbInfo D st).bind fun info =>
    if info.1 == rBase + 5 then
      (decodeDigest64Pair info.2.2.1).bind fun pair =>
        (dbInterOodPt entryOf rBase D info.2.1).bind fun s4 =>
          (dbPreimageExt5 D .whirOod pair.1).bind fun v0 =>
            (dbPreimageExt5 D .whirOod pair.2).map fun v1 => ⟨s4, v0, v1⟩
    else none

noncomputable def dbInterNextEntry (ctx : WhirQromCtx) (k : Fin 4) {mOut : ℕ}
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
                  let w₀ := dbExtractRoundWord D ctx.pAct k.val s5.s4.s3.s2.s1.entry.root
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

theorem dbInterSc1_root_mem {mOut : ℕ}
    {entryOf : (WhirQromX → Option WhirQromY) → Digest64 → Option (RoundEntryState (mOut + 3))}
    (hMem : ∀ D st e, entryOf D st = some e → e.root ∈ dbMentionedDigests D)
    {rBase : UInt64} {D : WhirQromX → Option WhirQromY} {st : Digest64} {s1 : InterSc1State mOut}
    (h : dbInterSc1 entryOf rBase D st = some s1) :
    s1.entry.root ∈ dbMentionedDigests D := by
  unfold dbInterSc1 at h
  rcases Option.bind_eq_some_iff.mp h with ⟨_, _, h⟩; split_ifs at h
  rcases Option.bind_eq_some_iff.mp h with ⟨_, _, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨e, he, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨_, _, h⟩
  rcases Option.map_eq_some_iff.mp h with ⟨_, _, rfl⟩
  exact hMem D _ e he

theorem dbInterSc2_root_mem {mOut : ℕ}
    {entryOf : (WhirQromX → Option WhirQromY) → Digest64 → Option (RoundEntryState (mOut + 3))}
    (hMem : ∀ D st e, entryOf D st = some e → e.root ∈ dbMentionedDigests D)
    {rBase : UInt64} {D : WhirQromX → Option WhirQromY} {st : Digest64} {s2 : InterSc2State mOut}
    (h : dbInterSc2 entryOf rBase D st = some s2) :
    s2.s1.entry.root ∈ dbMentionedDigests D := by
  unfold dbInterSc2 at h
  rcases Option.bind_eq_some_iff.mp h with ⟨_, _, h⟩; split_ifs at h
  rcases Option.bind_eq_some_iff.mp h with ⟨_, _, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨s1, hs1, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨_, _, h⟩
  rcases Option.map_eq_some_iff.mp h with ⟨_, _, rfl⟩
  exact dbInterSc1_root_mem hMem hs1

theorem dbInterSc3_root_mem {mOut : ℕ}
    {entryOf : (WhirQromX → Option WhirQromY) → Digest64 → Option (RoundEntryState (mOut + 3))}
    (hMem : ∀ D st e, entryOf D st = some e → e.root ∈ dbMentionedDigests D)
    {rBase : UInt64} {D : WhirQromX → Option WhirQromY} {st : Digest64} {s3 : InterSc3State mOut}
    (h : dbInterSc3 entryOf rBase D st = some s3) :
    s3.s2.s1.entry.root ∈ dbMentionedDigests D := by
  unfold dbInterSc3 at h
  rcases Option.bind_eq_some_iff.mp h with ⟨_, _, h⟩; split_ifs at h
  rcases Option.bind_eq_some_iff.mp h with ⟨_, _, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨s2, hs2, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨_, _, h⟩
  rcases Option.map_eq_some_iff.mp h with ⟨_, _, rfl⟩
  exact dbInterSc2_root_mem hMem hs2

theorem dbInterOodPt_roots_mem {mOut : ℕ}
    {entryOf : (WhirQromX → Option WhirQromY) → Digest64 → Option (RoundEntryState (mOut + 3))}
    (hMem : ∀ D st e, entryOf D st = some e → e.root ∈ dbMentionedDigests D)
    {rBase : UInt64} {D : WhirQromX → Option WhirQromY} {st : Digest64} {s4 : InterOodPtState mOut}
    (h : dbInterOodPt entryOf rBase D st = some s4) :
    s4.s3.s2.s1.entry.root ∈ dbMentionedDigests D ∧ s4.nextRoot ∈ dbMentionedDigests D := by
  unfold dbInterOodPt at h
  rcases Option.bind_eq_some_iff.mp h with ⟨info, hinfo, h⟩; split_ifs at h
  rcases Option.bind_eq_some_iff.mp h with ⟨nr, hnr, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨s3, hs3, h⟩
  rcases Option.map_eq_some_iff.mp h with ⟨_, _, rfl⟩
  exact ⟨dbInterSc3_root_mem hMem hs3, (dbAbsorbInfo_mem_mentioned hinfo).2.1 nr hnr⟩

theorem dbInterOodVal_roots_mem {mOut : ℕ}
    {entryOf : (WhirQromX → Option WhirQromY) → Digest64 → Option (RoundEntryState (mOut + 3))}
    (hMem : ∀ D st e, entryOf D st = some e → e.root ∈ dbMentionedDigests D)
    {rBase : UInt64} {D : WhirQromX → Option WhirQromY} {st : Digest64} {s5 : InterOodValState mOut}
    (h : dbInterOodVal entryOf rBase D st = some s5) :
    s5.s4.s3.s2.s1.entry.root ∈ dbMentionedDigests D ∧ s5.s4.nextRoot ∈ dbMentionedDigests D := by
  unfold dbInterOodVal at h
  rcases Option.bind_eq_some_iff.mp h with ⟨_, _, h⟩; split_ifs at h
  rcases Option.bind_eq_some_iff.mp h with ⟨_, _, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨s4, hs4, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨_, _, h⟩
  rcases Option.map_eq_some_iff.mp h with ⟨_, _, rfl⟩
  exact dbInterOodPt_roots_mem hMem hs4

theorem dbInterNextEntry_root_mem {ctx : WhirQromCtx} {k : Fin 4} {mOut : ℕ}
    {entryOf : (WhirQromX → Option WhirQromY) → Digest64 → Option (RoundEntryState (mOut + 3))}
    (hMem : ∀ D st e, entryOf D st = some e → e.root ∈ dbMentionedDigests D)
    {rBase : UInt64} {D : WhirQromX → Option WhirQromY} {st : Digest64} {e : RoundEntryState mOut}
    (h : dbInterNextEntry ctx k entryOf rBase D st = some e) :
    e.root ∈ dbMentionedDigests D := by
  unfold dbInterNextEntry at h
  split_ifs at h
  rcases Option.bind_eq_some_iff.mp h with ⟨_, _, h⟩; split_ifs at h
  rcases Option.bind_eq_some_iff.mp h with ⟨_, _, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨s5, hs5, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨_, _, h⟩
  rcases Option.map_eq_some_iff.mp h with ⟨_, _, rfl⟩
  exact (dbInterOodVal_roots_mem hMem hs5).2

theorem dbInterSc1_update_of_not_touched {mOut : ℕ}
    {entryOf : (WhirQromX → Option WhirQromY) → Digest64 → Option (RoundEntryState (mOut + 3))}
    (hUpd : ∀ D xNew u st, ¬ DbHasCollision whirObs D → D xNew = none →
      u 0 ∉ dbTouchedDigests D → u 0 ≠ st →
      entryOf (Function.update D xNew (some u)) st = entryOf D st)
    {rBase : UInt64} {D : WhirQromX → Option WhirQromY}
    {xNew : WhirQromX} {u : WhirQromY} {st : Digest64}
    (hNoCol : ¬ DbHasCollision whirObs D) (hxNone : D xNew = none)
    (hu : u 0 ∉ dbTouchedDigests D) (hne : u 0 ≠ st) :
    dbInterSc1 entryOf rBase (Function.update D xNew (some u)) st = dbInterSc1 entryOf rBase D st := by
  unfold dbInterSc1
  rw [dbAbsorbInfo_update_of_ne hNoCol hxNone hne]
  rcases Option.eq_none_or_eq_some (dbAbsorbInfo D st) with hi | ⟨info, hi⟩
  · rw [hi, Option.bind_none, Option.bind_none]
  · rw [hi, Option.bind_some, Option.bind_some]
    by_cases hr : (info.1 == rBase + 1) = true
    · simp only [hr, ↓reduceIte]
      rcases Option.eq_none_or_eq_some (decodeDigest64 info.2.2.1) with hd | ⟨dSc, hd⟩
      · rw [hd, Option.bind_none, Option.bind_none]
      · rw [hd, Option.bind_some, Option.bind_some]
        have hm := dbAbsorbInfo_mem_mentioned hi
        have hneSt : u 0 ≠ info.2.1 := fun h => hu (mem_dbTouched_of_mentioned (h ▸ hm.1))
        have hneD : u 0 ≠ dSc := fun h => hu (mem_dbTouched_of_mentioned (h ▸ hm.2.1 dSc hd))
        rw [hUpd D xNew u info.2.1 hNoCol hxNone hu hneSt]
        rcases Option.eq_none_or_eq_some (entryOf D info.2.1) with he | ⟨e, he⟩
        · rw [he, Option.bind_none, Option.bind_none]
        · rw [he, Option.bind_some, Option.bind_some,
            dbPreimageSc_update_of_ne hNoCol hxNone hneD]
    · simp [hr]

theorem dbInterSc2_update_of_not_touched {mOut : ℕ}
    {entryOf : (WhirQromX → Option WhirQromY) → Digest64 → Option (RoundEntryState (mOut + 3))}
    (hUpd : ∀ D xNew u st, ¬ DbHasCollision whirObs D → D xNew = none →
      u 0 ∉ dbTouchedDigests D → u 0 ≠ st →
      entryOf (Function.update D xNew (some u)) st = entryOf D st)
    {rBase : UInt64} {D : WhirQromX → Option WhirQromY}
    {xNew : WhirQromX} {u : WhirQromY} {st : Digest64}
    (hNoCol : ¬ DbHasCollision whirObs D) (hxNone : D xNew = none)
    (hu : u 0 ∉ dbTouchedDigests D) (hne : u 0 ≠ st) :
    dbInterSc2 entryOf rBase (Function.update D xNew (some u)) st = dbInterSc2 entryOf rBase D st := by
  unfold dbInterSc2
  rw [dbAbsorbInfo_update_of_ne hNoCol hxNone hne]
  rcases Option.eq_none_or_eq_some (dbAbsorbInfo D st) with hi | ⟨info, hi⟩
  · rw [hi, Option.bind_none, Option.bind_none]
  · rw [hi, Option.bind_some, Option.bind_some]
    by_cases hr : (info.1 == rBase + 2) = true
    · simp only [hr, ↓reduceIte]
      rcases Option.eq_none_or_eq_some (decodeDigest64 info.2.2.1) with hd | ⟨dSc, hd⟩
      · rw [hd, Option.bind_none, Option.bind_none]
      · rw [hd, Option.bind_some, Option.bind_some]
        have hm := dbAbsorbInfo_mem_mentioned hi
        have hneSt : u 0 ≠ info.2.1 := fun h => hu (mem_dbTouched_of_mentioned (h ▸ hm.1))
        have hneD : u 0 ≠ dSc := fun h => hu (mem_dbTouched_of_mentioned (h ▸ hm.2.1 dSc hd))
        rw [dbInterSc1_update_of_not_touched hUpd hNoCol hxNone hu hneSt]
        rcases Option.eq_none_or_eq_some (dbInterSc1 entryOf rBase D info.2.1) with hs | ⟨s1, hs⟩
        · rw [hs, Option.bind_none, Option.bind_none]
        · rw [hs, Option.bind_some, Option.bind_some,
            dbPreimageSc_update_of_ne hNoCol hxNone hneD]
    · simp [hr]

theorem dbInterSc3_update_of_not_touched {mOut : ℕ}
    {entryOf : (WhirQromX → Option WhirQromY) → Digest64 → Option (RoundEntryState (mOut + 3))}
    (hUpd : ∀ D xNew u st, ¬ DbHasCollision whirObs D → D xNew = none →
      u 0 ∉ dbTouchedDigests D → u 0 ≠ st →
      entryOf (Function.update D xNew (some u)) st = entryOf D st)
    {rBase : UInt64} {D : WhirQromX → Option WhirQromY}
    {xNew : WhirQromX} {u : WhirQromY} {st : Digest64}
    (hNoCol : ¬ DbHasCollision whirObs D) (hxNone : D xNew = none)
    (hu : u 0 ∉ dbTouchedDigests D) (hne : u 0 ≠ st) :
    dbInterSc3 entryOf rBase (Function.update D xNew (some u)) st = dbInterSc3 entryOf rBase D st := by
  unfold dbInterSc3
  rw [dbAbsorbInfo_update_of_ne hNoCol hxNone hne]
  rcases Option.eq_none_or_eq_some (dbAbsorbInfo D st) with hi | ⟨info, hi⟩
  · rw [hi, Option.bind_none, Option.bind_none]
  · rw [hi, Option.bind_some, Option.bind_some]
    by_cases hr : (info.1 == rBase + 3) = true
    · simp only [hr, ↓reduceIte]
      rcases Option.eq_none_or_eq_some (decodeDigest64 info.2.2.1) with hd | ⟨dSc, hd⟩
      · rw [hd, Option.bind_none, Option.bind_none]
      · rw [hd, Option.bind_some, Option.bind_some]
        have hm := dbAbsorbInfo_mem_mentioned hi
        have hneSt : u 0 ≠ info.2.1 := fun h => hu (mem_dbTouched_of_mentioned (h ▸ hm.1))
        have hneD : u 0 ≠ dSc := fun h => hu (mem_dbTouched_of_mentioned (h ▸ hm.2.1 dSc hd))
        rw [dbInterSc2_update_of_not_touched hUpd hNoCol hxNone hu hneSt]
        rcases Option.eq_none_or_eq_some (dbInterSc2 entryOf rBase D info.2.1) with hs | ⟨s2, hs⟩
        · rw [hs, Option.bind_none, Option.bind_none]
        · rw [hs, Option.bind_some, Option.bind_some,
            dbPreimageSc_update_of_ne hNoCol hxNone hneD]
    · simp [hr]

theorem dbInterOodPt_update_of_not_touched {mOut : ℕ}
    {entryOf : (WhirQromX → Option WhirQromY) → Digest64 → Option (RoundEntryState (mOut + 3))}
    (hUpd : ∀ D xNew u st, ¬ DbHasCollision whirObs D → D xNew = none →
      u 0 ∉ dbTouchedDigests D → u 0 ≠ st →
      entryOf (Function.update D xNew (some u)) st = entryOf D st)
    {rBase : UInt64} {D : WhirQromX → Option WhirQromY}
    {xNew : WhirQromX} {u : WhirQromY} {st : Digest64}
    (hNoCol : ¬ DbHasCollision whirObs D) (hxNone : D xNew = none)
    (hu : u 0 ∉ dbTouchedDigests D) (hne : u 0 ≠ st) :
    dbInterOodPt entryOf rBase (Function.update D xNew (some u)) st = dbInterOodPt entryOf rBase D st := by
  unfold dbInterOodPt
  rw [dbAbsorbInfo_update_of_ne hNoCol hxNone hne]
  rcases Option.eq_none_or_eq_some (dbAbsorbInfo D st) with hi | ⟨info, hi⟩
  · rw [hi, Option.bind_none, Option.bind_none]
  · rw [hi, Option.bind_some, Option.bind_some]
    by_cases hr : (info.1 == rBase + 4) = true
    · simp only [hr, ↓reduceIte]
      rcases Option.eq_none_or_eq_some (decodeDigest64 info.2.2.1) with hd | ⟨nr, hd⟩
      · rw [hd, Option.bind_none, Option.bind_none]
      · rw [hd, Option.bind_some, Option.bind_some]
        have hm := dbAbsorbInfo_mem_mentioned hi
        have hneSt : u 0 ≠ info.2.1 := fun h => hu (mem_dbTouched_of_mentioned (h ▸ hm.1))
        rw [dbInterSc3_update_of_not_touched hUpd hNoCol hxNone hu hneSt]
    · simp [hr]

theorem dbInterOodVal_update_of_not_touched {mOut : ℕ}
    {entryOf : (WhirQromX → Option WhirQromY) → Digest64 → Option (RoundEntryState (mOut + 3))}
    (hUpd : ∀ D xNew u st, ¬ DbHasCollision whirObs D → D xNew = none →
      u 0 ∉ dbTouchedDigests D → u 0 ≠ st →
      entryOf (Function.update D xNew (some u)) st = entryOf D st)
    {rBase : UInt64} {D : WhirQromX → Option WhirQromY}
    {xNew : WhirQromX} {u : WhirQromY} {st : Digest64}
    (hNoCol : ¬ DbHasCollision whirObs D) (hxNone : D xNew = none)
    (hu : u 0 ∉ dbTouchedDigests D) (hne : u 0 ≠ st) :
    dbInterOodVal entryOf rBase (Function.update D xNew (some u)) st = dbInterOodVal entryOf rBase D st := by
  unfold dbInterOodVal
  rw [dbAbsorbInfo_update_of_ne hNoCol hxNone hne]
  rcases Option.eq_none_or_eq_some (dbAbsorbInfo D st) with hi | ⟨info, hi⟩
  · rw [hi, Option.bind_none, Option.bind_none]
  · rw [hi, Option.bind_some, Option.bind_some]
    by_cases hr : (info.1 == rBase + 5) = true
    · simp only [hr, ↓reduceIte]
      rcases Option.eq_none_or_eq_some (decodeDigest64Pair info.2.2.1) with hp | ⟨pair, hp⟩
      · rw [hp, Option.bind_none, Option.bind_none]
      · rw [hp, Option.bind_some, Option.bind_some]
        have hm := dbAbsorbInfo_mem_mentioned hi
        have hneSt : u 0 ≠ info.2.1 := fun h => hu (mem_dbTouched_of_mentioned (h ▸ hm.1))
        have hd := hm.2.2 pair.1 pair.2 hp
        have hne1 : u 0 ≠ pair.1 := fun h => hu (mem_dbTouched_of_mentioned (h ▸ hd.1))
        have hne2 : u 0 ≠ pair.2 := fun h => hu (mem_dbTouched_of_mentioned (h ▸ hd.2))
        rw [dbInterOodPt_update_of_not_touched hUpd hNoCol hxNone hu hneSt]
        rcases Option.eq_none_or_eq_some (dbInterOodPt entryOf rBase D info.2.1) with hs | ⟨s4, hs⟩
        · rw [hs, Option.bind_none, Option.bind_none]
        · rw [hs, Option.bind_some, Option.bind_some,
            dbPreimageExt5_update_of_ne hNoCol hxNone hne1]
          rcases Option.eq_none_or_eq_some (dbPreimageExt5 D .whirOod pair.1) with hv0 | ⟨v0, hv0⟩
          · rw [hv0, Option.bind_none, Option.bind_none]
          · rw [hv0, Option.bind_some, Option.bind_some,
              dbPreimageExt5_update_of_ne hNoCol hxNone hne2]
    · simp [hr]

theorem dbInterNextEntry_update_of_not_touched {ctx : WhirQromCtx} {k : Fin 4} {mOut : ℕ}
    {entryOf : (WhirQromX → Option WhirQromY) → Digest64 → Option (RoundEntryState (mOut + 3))}
    (hMem : ∀ D st e, entryOf D st = some e → e.root ∈ dbMentionedDigests D)
    (hUpd : ∀ D xNew u st, ¬ DbHasCollision whirObs D → D xNew = none →
      u 0 ∉ dbTouchedDigests D → u 0 ≠ st →
      entryOf (Function.update D xNew (some u)) st = entryOf D st)
    {rBase : UInt64} {D : WhirQromX → Option WhirQromY}
    {xNew : WhirQromX} {u : WhirQromY} {st : Digest64}
    (hNoCol : ¬ DbHasCollision whirObs D) (hxNone : D xNew = none)
    (hu : u 0 ∉ dbTouchedDigests D) (hne : u 0 ≠ st) :
    dbInterNextEntry ctx k entryOf rBase (Function.update D xNew (some u)) st =
    dbInterNextEntry ctx k entryOf rBase D st := by
  unfold dbInterNextEntry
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

/-- Concrete causal entry states entering Rounds `2` (`st14`) and `3` (`st20`), plus Round-3
residual state (`st24`) and Terminal Sumcheck states (`st25..st_{25+fln}`). -/
noncomputable def dbR14Entry (ctx : WhirQromCtx) (D : WhirQromX → Option WhirQromY)
    (st14 : Digest64) : Option (RoundEntryState ctx.m2) :=
  dbInterNextEntry ctx 1 (dbR8Entry ctx) 8 D st14

noncomputable def dbR20Entry (ctx : WhirQromCtx) (D : WhirQromX → Option WhirQromY)
    (st20 : Digest64) : Option (RoundEntryState ctx.m3) :=
  dbInterNextEntry ctx 2 (dbR14Entry ctx) 14 D st20

theorem dbR14Entry_root_mem {ctx : WhirQromCtx} {D : WhirQromX → Option WhirQromY}
    {st14 : Digest64} {e : RoundEntryState ctx.m2} (h : dbR14Entry ctx D st14 = some e) :
    e.root ∈ dbMentionedDigests D :=
  dbInterNextEntry_root_mem (fun _ _ _ h8 => dbR8Entry_root_mem h8) h

theorem dbR14Entry_update_of_not_touched {ctx : WhirQromCtx} {D : WhirQromX → Option WhirQromY}
    {xNew : WhirQromX} {u : WhirQromY} {st14 : Digest64}
    (hNoCol : ¬ DbHasCollision whirObs D) (hxNone : D xNew = none)
    (hu : u 0 ∉ dbTouchedDigests D) (hne : u 0 ≠ st14) :
    dbR14Entry ctx (Function.update D xNew (some u)) st14 = dbR14Entry ctx D st14 := by
  unfold dbR14Entry
  exact dbInterNextEntry_update_of_not_touched (ctx := ctx) (k := 1) (mOut := ctx.m2)
    (entryOf := dbR8Entry ctx) (rBase := 8)
    (fun _ _ _ h8 => dbR8Entry_root_mem (ctx := ctx) h8)
    (fun _ _ _ _ hc hn ht hs => dbR8Entry_update_of_not_touched (ctx := ctx) hc hn ht hs)
    hNoCol hxNone hu hne

theorem dbR20Entry_root_mem {ctx : WhirQromCtx} {D : WhirQromX → Option WhirQromY}
    {st20 : Digest64} {e : RoundEntryState ctx.m3} (h : dbR20Entry ctx D st20 = some e) :
    e.root ∈ dbMentionedDigests D :=
  dbInterNextEntry_root_mem (entryOf := dbR14Entry ctx)
    (fun _ _ _ h14 => dbR14Entry_root_mem (ctx := ctx) h14) h

theorem dbR20Entry_update_of_not_touched {ctx : WhirQromCtx} {D : WhirQromX → Option WhirQromY}
    {xNew : WhirQromX} {u : WhirQromY} {st20 : Digest64}
    (hNoCol : ¬ DbHasCollision whirObs D) (hxNone : D xNew = none)
    (hu : u 0 ∉ dbTouchedDigests D) (hne : u 0 ≠ st20) :
    dbR20Entry ctx (Function.update D xNew (some u)) st20 = dbR20Entry ctx D st20 := by
  unfold dbR20Entry
  exact dbInterNextEntry_update_of_not_touched (ctx := ctx) (k := 2) (mOut := ctx.m3)
    (entryOf := dbR14Entry ctx) (rBase := 14)
    (fun _ _ _ h14 => dbR14Entry_root_mem (ctx := ctx) h14)
    (fun _ _ _ _ hc hn ht hs => dbR14Entry_update_of_not_touched (ctx := ctx) hc hn ht hs)
    hNoCol hxNone hu hne

structure R24State (ctx : WhirQromCtx) where
  s3 : InterSc3State ctx.m4
  residual : Array GoldilocksExt5

noncomputable def dbR24OfSt (ctx : WhirQromCtx) (D : WhirQromX → Option WhirQromY)
    (st24 : Digest64) : Option (R24State ctx) :=
  (dbAbsorbInfo D st24).bind fun info =>
    if info.1 == 24 then
      (decodeDigest64 info.2.2.1).bind fun dRes =>
        (dbInterSc3 (dbR20Entry ctx) 20 D info.2.1).bind fun s3 =>
          (dbPreimageRes D (2 ^ ctx.fln) dRes).map fun res => ⟨s3, res⟩
    else none

theorem dbR24OfSt_root_mem {ctx : WhirQromCtx} {D : WhirQromX → Option WhirQromY}
    {st24 : Digest64} {r24 : R24State ctx} (h : dbR24OfSt ctx D st24 = some r24) :
    r24.s3.s2.s1.entry.root ∈ dbMentionedDigests D := by
  unfold dbR24OfSt at h
  rcases Option.bind_eq_some_iff.mp h with ⟨_, _, h⟩; split_ifs at h
  rcases Option.bind_eq_some_iff.mp h with ⟨_, _, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨s3, hs3, h⟩
  rcases Option.map_eq_some_iff.mp h with ⟨_, _, rfl⟩
  exact dbInterSc3_root_mem (fun _ _ _ h20 => dbR20Entry_root_mem h20) hs3

theorem dbR24OfSt_update_of_not_touched {ctx : WhirQromCtx} {D : WhirQromX → Option WhirQromY}
    {xNew : WhirQromX} {u : WhirQromY} {st24 : Digest64}
    (hNoCol : ¬ DbHasCollision whirObs D) (hxNone : D xNew = none)
    (hu : u 0 ∉ dbTouchedDigests D) (hne : u 0 ≠ st24) :
    dbR24OfSt ctx (Function.update D xNew (some u)) st24 = dbR24OfSt ctx D st24 := by
  unfold dbR24OfSt
  rw [dbAbsorbInfo_update_of_ne hNoCol hxNone hne]
  rcases Option.eq_none_or_eq_some (dbAbsorbInfo D st24) with hi | ⟨info, hi⟩
  · rw [hi, Option.bind_none, Option.bind_none]
  · rw [hi, Option.bind_some, Option.bind_some]
    by_cases hr : (info.1 == 24) = true
    · simp only [hr, ↓reduceIte]
      rcases Option.eq_none_or_eq_some (decodeDigest64 info.2.2.1) with hd | ⟨dRes, hd⟩
      · rw [hd, Option.bind_none, Option.bind_none]
      · rw [hd, Option.bind_some, Option.bind_some]
        have hm := dbAbsorbInfo_mem_mentioned hi
        have hneSt : u 0 ≠ info.2.1 := fun h => hu (mem_dbTouched_of_mentioned (h ▸ hm.1))
        have hneD : u 0 ≠ dRes := fun h => hu (mem_dbTouched_of_mentioned (h ▸ hm.2.1 dRes hd))
        rw [dbInterSc3_update_of_not_touched (mOut := ctx.m4) (entryOf := dbR20Entry ctx) (rBase := 20)
          (fun _ _ _ _ hc hn ht hs => dbR20Entry_update_of_not_touched (ctx := ctx) hc hn ht hs)
          hNoCol hxNone hu hneSt]
        rcases Option.eq_none_or_eq_some (dbInterSc3 (dbR20Entry ctx) 20 D info.2.1) with hs | ⟨s3, hs⟩
        · rw [hs, Option.bind_none, Option.bind_none]
        · rw [hs, Option.bind_some, Option.bind_some,
            dbPreimageRes_update_of_ne hNoCol hxNone hneD]
    · simp [hr]

/-- Causal terminal-sumcheck state on `m` remaining hypercube variables (`m = fln - j`). -/
structure TermScState (m : ℕ) where
  wt : (Fin m → Bool) → Fp5Model
  poly : (Fin m → Bool) → Fp5Model
  claim : Fp5Model

def castTermScState {a b : ℕ} (h : a = b) (ts : TermScState a) : TermScState b :=
  h ▸ ts

noncomputable def termScStepOpt {m : ℕ} (ts : TermScState (m + 1)) (c0 c2 α : GoldilocksExt5) :
    TermScState m :=
  ⟨foldFirst (GoldilocksExt5.toModel α) ts.wt,
   foldFirst (GoldilocksExt5.toModel α) ts.poly,
   (proverScPoly ts.claim (GoldilocksExt5.toModel c0) (GoldilocksExt5.toModel c2)).eval
     (GoldilocksExt5.toModel α)⟩

noncomputable def dbTermStart (ctx : WhirQromCtx) (D : WhirQromX → Option WhirQromY)
    (st25 : Digest64) : Option (TermScState ctx.fln) :=
  (dbAbsorbInfo D st25).bind fun info =>
    if info.1 == 25 then
      (dbR24OfSt ctx D info.2.1).map fun r24 =>
        ⟨r24.s3.wt3, polyTable ctx.fln (polyOfArrayExt5 r24.residual), r24.s3.claim3⟩
    else none

theorem dbTermStart_update_of_not_touched {ctx : WhirQromCtx} {D : WhirQromX → Option WhirQromY}
    {xNew : WhirQromX} {u : WhirQromY} {st25 : Digest64}
    (hNoCol : ¬ DbHasCollision whirObs D) (hxNone : D xNew = none)
    (hu : u 0 ∉ dbTouchedDigests D) (hne : u 0 ≠ st25) :
    dbTermStart ctx (Function.update D xNew (some u)) st25 = dbTermStart ctx D st25 := by
  unfold dbTermStart
  rw [dbAbsorbInfo_update_of_ne hNoCol hxNone hne]
  rcases Option.eq_none_or_eq_some (dbAbsorbInfo D st25) with hi | ⟨info, hi⟩
  · rw [hi, Option.bind_none, Option.bind_none]
  · rw [hi, Option.bind_some, Option.bind_some]
    by_cases hr : (info.1 == 25) = true
    · simp only [hr, ↓reduceIte]
      have hneSt : u 0 ≠ info.2.1 := fun h =>
        hu (mem_dbTouched_of_mentioned (h ▸ (dbAbsorbInfo_mem_mentioned hi).1))
      rw [dbR24OfSt_update_of_not_touched hNoCol hxNone hu hneSt]
    · simp [hr]

noncomputable def dbTermState (ctx : WhirQromCtx) (D : WhirQromX → Option WhirQromY) :
    (j : ℕ) → Digest64 → Option (TermScState (ctx.fln - j))
  | 0, st => (dbTermStart ctx D st).map (castTermScState (Nat.sub_zero ctx.fln).symm)
  | j + 1, st =>
    if hj : j < ctx.fln then
      (dbAbsorbInfo D st).bind fun info =>
        if info.1 == (26 + j).toUInt64 then
          (decodeDigest64 info.2.2.1).bind fun dSc =>
            (dbTermState ctx D j info.2.1).bind fun tsPrev =>
              (dbPreimageSc D dSc).bind fun sc =>
                let ws := xofWords fun i : Fin 24 => info.2.2.2 i.succ
                (xofScanExt5 ws 0).map fun res =>
                  termScStepOpt
                    (castTermScState (by omega : ctx.fln - j = (ctx.fln - (j + 1)) + 1) tsPrev)
                    sc.1 sc.2 res.2
        else none
    else none

theorem dbTermState_update_of_not_touched {ctx : WhirQromCtx} {D : WhirQromX → Option WhirQromY}
    {xNew : WhirQromX} {u : WhirQromY}
    (hNoCol : ¬ DbHasCollision whirObs D) (hxNone : D xNew = none)
    (hu : u 0 ∉ dbTouchedDigests D) :
    ∀ (j : ℕ) (st : Digest64), u 0 ≠ st →
      dbTermState ctx (Function.update D xNew (some u)) j st = dbTermState ctx D j st
  | 0, st, hne => by
    unfold dbTermState
    rw [dbTermStart_update_of_not_touched hNoCol hxNone hu hne]
  | j + 1, st, hne => by
    unfold dbTermState
    split_ifs with hj
    · rw [dbAbsorbInfo_update_of_ne hNoCol hxNone hne]
      rcases Option.eq_none_or_eq_some (dbAbsorbInfo D st) with hi | ⟨info, hi⟩
      · rw [hi, Option.bind_none, Option.bind_none]
      · rw [hi, Option.bind_some, Option.bind_some]
        by_cases hr : (info.1 == (26 + j).toUInt64) = true
        · simp only [hr, ↓reduceIte]
          rcases Option.eq_none_or_eq_some (decodeDigest64 info.2.2.1) with hd | ⟨dSc, hd⟩
          · rw [hd, Option.bind_none, Option.bind_none]
          · rw [hd, Option.bind_some, Option.bind_some]
            have hm := dbAbsorbInfo_mem_mentioned hi
            have hneSt : u 0 ≠ info.2.1 := fun h => hu (mem_dbTouched_of_mentioned (h ▸ hm.1))
            have hneD : u 0 ≠ dSc := fun h => hu (mem_dbTouched_of_mentioned (h ▸ hm.2.1 dSc hd))
            rw [dbTermState_update_of_not_touched hNoCol hxNone hu j info.2.1 hneSt]
            rcases Option.eq_none_or_eq_some (dbTermState ctx D j info.2.1) with ht | ⟨ts, ht⟩
            · rw [ht, Option.bind_none, Option.bind_none]
            · rw [ht, Option.bind_some, Option.bind_some,
                dbPreimageSc_update_of_ne hNoCol hxNone hneD]
        · rw [ite_eq_right hr, ite_eq_right hr]
    · rfl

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

/-- Generic intermediate-round (`k ∈ {1, 2}`) bad-query leaf set `B ⊆ Fin (2 ^ logLeavesAt k)`. -/
noncomputable def interBadQuerySetAux (ctx : WhirQromCtx) (k : Fin 4) {mOut : ℕ}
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

noncomputable def interBadQuerySet (ctx : WhirQromCtx) (k kNext : Fin 4) {mOut : ℕ}
    (D : WhirQromX → Option WhirQromY) (s5 : InterOodValState mOut) :
    Finset (Fin (2 ^ ctx.logLeavesAt k)) :=
  interBadQuerySetAux ctx k s5
    (dbRoundJohnsonList D ctx.pAct kNext.val (ctx.rcAt kNext) s5.s4.nextRoot)
    (dbExtractRoundWord D ctx.pAct k.val s5.s4.s3.s2.s1.entry.root)

theorem interBadQuerySet_card_lt (ctx : WhirQromCtx) (k kNext : Fin 4) {mOut : ℕ}
    (D : WhirQromX → Option WhirQromY) (s5 : InterOodValState mOut)
    (hthr : 1 ≤ (ctx.rcAt k).cert.thrLo) :
    8 * (interBadQuerySet ctx k kNext D s5).card < (ctx.rcAt k).cert.thrLo := by
  classical
  unfold interBadQuerySet interBadQuerySetAux; dsimp only
  split_ifs with h1 h2
  · exact h2
  · rw [Finset.card_empty, Nat.mul_zero]; omega
  · rw [Finset.card_empty, Nat.mul_zero]; omega

/-- Final-round (`k = 3`, `r = 25`) bad-query leaf set against explicit committed `residual`. -/
noncomputable def r25BadQuerySetAux (ctx : WhirQromCtx) (r24 : R24State ctx)
    (w3 : Fp5Model → Fp5Model) : Finset (Fin (2 ^ ctx.logLeaves3)) := by
  classical
  let w1 := foldWordStep (GoldilocksExt5.toModel r24.s3.s2.s1.α0) w3
    (cosetRep1 ctx.logDom3 ctx.logLeaves3)
  let w2 := foldWordStep (GoldilocksExt5.toModel r24.s3.s2.α1) w1
    (cosetRep2 ctx.logDom3 ctx.logLeaves3)
  let w3f := foldWordStep (GoldilocksExt5.toModel r24.s3.α2) w2
    (cosetRep3 ctx.logDom3 ctx.logLeaves3)
  let P_res := polyOfArrayExt5 r24.residual
  let G := Finset.univ.filter fun idx : Fin (2 ^ ctx.logLeaves3) =>
    w3f (cosetDom3Pt ctx.logDom3 ctx.logLeaves3 idx) =
      P_res.eval (cosetDom3Pt ctx.logDom3 ctx.logLeaves3 idx)
  exact if 8 * G.card < ctx.rc3.cert.thrLo then G else ∅

noncomputable def r25BadQuerySet (ctx : WhirQromCtx) (D : WhirQromX → Option WhirQromY)
    (r24 : R24State ctx) : Finset (Fin (2 ^ ctx.logLeaves3)) :=
  r25BadQuerySetAux ctx r24
    (dbExtractRoundWord D ctx.pAct 3 r24.s3.s2.s1.entry.root)

theorem r25BadQuerySet_card_lt (ctx : WhirQromCtx) (D : WhirQromX → Option WhirQromY)
    (r24 : R24State ctx) (hthr : 1 ≤ ctx.rc3.cert.thrLo) :
    8 * (r25BadQuerySet ctx D r24).card < ctx.rc3.cert.thrLo := by
  classical
  unfold r25BadQuerySet r25BadQuerySetAux; dsimp only
  split_ifs with h1
  · exact h1
  · rw [Finset.card_empty, Nat.mul_zero]; omega

/-- Round-0 PoW + shift bad event (`r = 8`, parent `st7`). -/
noncomputable def whirPow0BadAt (ctx : WhirQromCtx) (D : WhirQromX → Option WhirQromY)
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

/-- Generic Round `k ∈ {1, 2, 3}` sumcheck + sub-fold bad events (`rBase + 1, 2, 3`). -/
noncomputable def whirInterSc1BadAt (ctx : WhirQromCtx) (k : Fin 4) {mOut : ℕ}
    (entryOf : (WhirQromX → Option WhirQromY) → Digest64 → Option (RoundEntryState (mOut + 3)))
    (D : WhirQromX → Option WhirQromY) (stPrev : Digest64) (pend : ByteArray) (y : WhirQromY) :
    Prop :=
  ∃ dSc entry c0 c2,
    decodeDigest64 pend = some dSc ∧
    entryOf D stPrev = some entry ∧
    dbPreimageSc D dSc = some (c0, c2) ∧
    let w₀ := dbExtractRoundWord D ctx.pAct k.val entry.root
    let L₀ := dbRoundJohnsonList D ctx.pAct k.val (ctx.rcAt k) entry.root
    xofHit1 (xofWords fun i : Fin 24 => y i.succ) fun α0M =>
      lineFoldMcaBad (cosetDom1 (ctx.logDomAt k) (ctx.logLeavesAt k))
        ((ctx.rcAt k).cert.d / 2) (((ctx.rcAt k).cert.thrLo + 2 ^ 1 - 1) / 2 ^ 1)
        (evenWord w₀ (cosetRep1 (ctx.logDomAt k) (ctx.logLeavesAt k)))
        (oddWord w₀ (cosetRep1 (ctx.logDomAt k) (ctx.logLeavesAt k))) α0M ∨
      scStepBad (m := mOut + 2) L₀ (fun P => polyTable (mOut + 3) P) entry.wt
        entry.claim (GoldilocksExt5.toModel c0) (GoldilocksExt5.toModel c2) α0M

noncomputable def whirInterSc2BadAt (ctx : WhirQromCtx) (k : Fin 4) {mOut : ℕ}
    (entryOf : (WhirQromX → Option WhirQromY) → Digest64 → Option (RoundEntryState (mOut + 3)))
    (rBase : UInt64) (D : WhirQromX → Option WhirQromY) (stPrev : Digest64) (pend : ByteArray)
    (y : WhirQromY) : Prop :=
  ∃ dSc s1 c0 c2,
    decodeDigest64 pend = some dSc ∧
    dbInterSc1 entryOf rBase D stPrev = some s1 ∧
    dbPreimageSc D dSc = some (c0, c2) ∧
    let w₀ := dbExtractRoundWord D ctx.pAct k.val s1.entry.root
    let α0M := GoldilocksExt5.toModel s1.α0
    let w₁ := foldWordStep α0M w₀ (cosetRep1 (ctx.logDomAt k) (ctx.logLeavesAt k))
    let L₀ := dbRoundJohnsonList D ctx.pAct k.val (ctx.rcAt k) s1.entry.root
    xofHit1 (xofWords fun i : Fin 24 => y i.succ) fun α1M =>
      lineFoldMcaBad (cosetDom2 (ctx.logDomAt k) (ctx.logLeavesAt k))
        ((ctx.rcAt k).cert.d / 4) (((ctx.rcAt k).cert.thrLo + 2 ^ 2 - 1) / 2 ^ 2)
        (evenWord w₁ (cosetRep2 (ctx.logDomAt k) (ctx.logLeavesAt k)))
        (oddWord w₁ (cosetRep2 (ctx.logDomAt k) (ctx.logLeavesAt k))) α1M ∨
      scStepBad (m := mOut + 1) L₀ (fun P => foldFirst α0M (polyTable (mOut + 3) P)) s1.wt1
        s1.claim1 (GoldilocksExt5.toModel c0) (GoldilocksExt5.toModel c2) α1M

noncomputable def whirInterSc3BadAt (ctx : WhirQromCtx) (k : Fin 4) {mOut : ℕ}
    (entryOf : (WhirQromX → Option WhirQromY) → Digest64 → Option (RoundEntryState (mOut + 3)))
    (rBase : UInt64) (D : WhirQromX → Option WhirQromY) (stPrev : Digest64) (pend : ByteArray)
    (y : WhirQromY) : Prop :=
  ∃ dSc s2 c0 c2,
    decodeDigest64 pend = some dSc ∧
    dbInterSc2 entryOf rBase D stPrev = some s2 ∧
    dbPreimageSc D dSc = some (c0, c2) ∧
    let w₀ := dbExtractRoundWord D ctx.pAct k.val s2.s1.entry.root
    let α0M := GoldilocksExt5.toModel s2.s1.α0
    let α1M := GoldilocksExt5.toModel s2.α1
    let w₁ := foldWordStep α0M w₀ (cosetRep1 (ctx.logDomAt k) (ctx.logLeavesAt k))
    let w₂ := foldWordStep α1M w₁ (cosetRep2 (ctx.logDomAt k) (ctx.logLeavesAt k))
    let L₀ := dbRoundJohnsonList D ctx.pAct k.val (ctx.rcAt k) s2.s1.entry.root
    xofHit1 (xofWords fun i : Fin 24 => y i.succ) fun α2M =>
      lineFoldMcaBad (cosetDom3 (ctx.logDomAt k) (ctx.logLeavesAt k))
        ((ctx.rcAt k).cert.d / 8) (((ctx.rcAt k).cert.thrLo + 2 ^ 3 - 1) / 2 ^ 3)
        (evenWord w₂ (cosetRep3 (ctx.logDomAt k) (ctx.logLeavesAt k)))
        (oddWord w₂ (cosetRep3 (ctx.logDomAt k) (ctx.logLeavesAt k))) α2M ∨
      scStepBad (m := mOut) L₀ (fun P => foldFirst α1M (foldFirst α0M (polyTable (mOut + 3) P))) s2.wt2
        s2.claim2 (GoldilocksExt5.toModel c0) (GoldilocksExt5.toModel c2) α2M

/-- Generic OOD uniqueness bad event on Round `kNext ∈ {2, 3}` (`r = 12, 18`). -/
noncomputable def whirInterOodBadAt (ctx : WhirQromCtx) (kNext : Fin 4)
    (D : WhirQromX → Option WhirQromY) (pend : ByteArray) (y : WhirQromY) : Prop :=
  ∃ nextRoot,
    decodeDigest64 pend = some nextRoot ∧
    let LNext := dbRoundJohnsonList D ctx.pAct kNext.val (ctx.rcAt kNext) nextRoot
    xofHit2 (xofWords fun i : Fin 24 => y i.succ)
      (fun z0 => ∃ P₁ ∈ LNext, ∃ P₂ ∈ LNext, P₁ ≠ P₂ ∧ P₁.eval z0 = P₂.eval z0)
      (fun _ _ => False)

/-- Generic Round `k ∈ {1, 2}` PoW + shift bad event (`r = 14, 20`). -/
noncomputable def whirInterPowBadAt (ctx : WhirQromCtx) (k kNext : Fin 4) {mOut : ℕ}
    (entryOf : (WhirQromX → Option WhirQromY) → Digest64 → Option (RoundEntryState (mOut + 3)))
    (rBase : UInt64) (D : WhirQromX → Option WhirQromY) (stPrev : Digest64) (y : WhirQromY) :
    Prop :=
  ∃ (hlog : ctx.logLeavesAt k < 64) (hq : (ctx.rcAt k).numQueries + 60 ≤ 192)
    (s5 : InterOodValState mOut),
    dbInterOodVal entryOf rBase D stPrev = some s5 ∧
    let ws := xofWords fun i : Fin 24 => y i.succ
    let B := interBadQuerySet ctx k kNext D s5
    let LNext := dbRoundJohnsonList D ctx.pAct kNext.val (ctx.rcAt kNext) s5.s4.nextRoot
    let w₀ := dbExtractRoundWord D ctx.pAct k.val s5.s4.s3.s2.s1.entry.root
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

/-- Final-round (`k = 3`, `r = 25`) PoW + residual query bad event (parent `st24`). -/
noncomputable def whirPow3BadAt (ctx : WhirQromCtx) (D : WhirQromX → Option WhirQromY)
    (st24 : Digest64) (y : WhirQromY) : Prop :=
  ∃ (hlog : ctx.logLeaves3 < 64) (hq : ctx.rc3.numQueries + 60 ≤ 192) (r24 : R24State ctx),
    dbR24OfSt ctx D st24 = some r24 ∧
    let ws := xofWords fun i : Fin 24 => y i.succ
    let B := r25BadQuerySet ctx D r24
    checkPowDigest ctx.rc3.qpow (y 0) = true ∧
    ∀ j : Fin ctx.rc3.numQueries,
      (⟨maskQueryWord ctx.logLeaves3 (ws ⟨j.val, by omega⟩),
        maskQueryWord_lt hlog _⟩ : Fin (2 ^ ctx.logLeaves3)) ∈ B

/-- Terminal sumcheck bad event at step `j < ctx.fln` (`r = 26 + j`). -/
noncomputable def whirTermBadAt (ctx : WhirQromCtx) (D : WhirQromX → Option WhirQromY)
    (j : ℕ) (stPrev : Digest64) (pend : ByteArray) (y : WhirQromY) : Prop :=
  ∃ (hj : j < ctx.fln) (dSc : Digest64) (tsPrev : TermScState (ctx.fln - j))
    (c0 c2 : GoldilocksExt5),
    decodeDigest64 pend = some dSc ∧
    dbTermState ctx D j stPrev = some tsPrev ∧
    dbPreimageSc D dSc = some (c0, c2) ∧
    let ts := castTermScState (by omega : ctx.fln - j = (ctx.fln - (j + 1)) + 1) tsPrev
    xofHit1 (xofWords fun i : Fin 24 => y i.succ) fun αM =>
      scStepBad (m := ctx.fln - (j + 1)) ({0} : Finset Fp5Model[X]) (fun _ => ts.poly) ts.wt
        ts.claim (GoldilocksExt5.toModel c0) (GoldilocksExt5.toModel c2) αM

/-- Unified PoW dispatcher across ALL 4 WHIR rounds (`st7, st13, st19, st24`), match/if-free
and mutually exclusive via `dbAbsorbInfo D stPrev` (ZERO `mkEqns` blowup, ZERO union-bound loss!). -/
noncomputable def whirPowBadAt (ctx : WhirQromCtx) (D : WhirQromX → Option WhirQromY)
    (stPrev : Digest64) (y : WhirQromY) : Prop :=
  ∃ info, dbAbsorbInfo D stPrev = some info ∧
    ((info.1 = 7 ∧ whirPow0BadAt ctx D stPrev y) ∨
     (info.1 = 13 ∧ whirInterPowBadAt ctx 1 2 (dbR8Entry ctx) 8 D stPrev y) ∨
     (info.1 = 19 ∧ whirInterPowBadAt ctx 2 3 (dbR14Entry ctx) 14 D stPrev y) ∨
     (info.1 = 24 ∧ whirPow3BadAt ctx D stPrev y))

/-- Unified `.whirAbsorb` dispatcher across ALL 4 WHIR rounds `0..3` and Terminal Sumcheck
(`r ∈ {1..6, 9..12, 15..18, 21..23, 26..25+fln}`), match/if-free and mutually exclusive in `r`
(ZERO `mkEqns` blowup, ZERO union-bound loss!). -/
noncomputable def whirAbsorbBadAt (ctx : WhirQromCtx) (D : WhirQromX → Option WhirQromY)
    (r : UInt64) (stPrev : Digest64) (pend : ByteArray) (y : WhirQromY) : Prop :=
  (r = 1 ∧ whirR1BadAt ctx D pend y) ∨
  (r = 2 ∧ whirR2BadAt ctx D stPrev pend y) ∨
  (r = 3 ∧ whirR3BadAt ctx D stPrev pend y) ∨
  (r = 4 ∧ whirR4BadAt ctx D stPrev pend y) ∨
  (r = 5 ∧ whirR5BadAt ctx D stPrev pend y) ∨
  (r = 6 ∧ whirR6BadAt ctx D pend y) ∨
  (r = 9 ∧ whirInterSc1BadAt ctx 1 (dbR8Entry ctx) D stPrev pend y) ∨
  (r = 10 ∧ whirInterSc2BadAt ctx 1 (dbR8Entry ctx) 8 D stPrev pend y) ∨
  (r = 11 ∧ whirInterSc3BadAt ctx 1 (dbR8Entry ctx) 8 D stPrev pend y) ∨
  (r = 12 ∧ whirInterOodBadAt ctx 2 D pend y) ∨
  (r = 15 ∧ whirInterSc1BadAt ctx 2 (dbR14Entry ctx) D stPrev pend y) ∨
  (r = 16 ∧ whirInterSc2BadAt ctx 2 (dbR14Entry ctx) 14 D stPrev pend y) ∨
  (r = 17 ∧ whirInterSc3BadAt ctx 2 (dbR14Entry ctx) 14 D stPrev pend y) ∨
  (r = 18 ∧ whirInterOodBadAt ctx 3 D pend y) ∨
  (r = 21 ∧ whirInterSc1BadAt ctx 3 (dbR20Entry ctx) D stPrev pend y) ∨
  (r = 22 ∧ whirInterSc2BadAt ctx 3 (dbR20Entry ctx) 20 D stPrev pend y) ∨
  (r = 23 ∧ whirInterSc3BadAt ctx 3 (dbR20Entry ctx) 20 D stPrev pend y) ∨
  (26 ≤ r.toNat ∧ r.toNat < 26 + ctx.fln ∧ whirTermBadAt ctx D (r.toNat - 26) stPrev pend y)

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
  have href : ∀ d ∈ keyRefAbsorbAux stPrev (decodeDigest64 pend) (decodeDigest64Pair pend)
      (decodeDigest64Five pend), d ∈ keyRefDigests (.hash .whirAbsorb bb) := fun d hd => by
    dsimp only [keyRefDigests, keyRefList]
    rw [List.mem_toFinset, ite_eq_left (by decide : (Blake2bDomain.whirAbsorb == .whirAbsorb) = true)]
    unfold keyRefAbsorbOpt; rw [hdec]; exact hd
  refine ⟨href stPrev (mem_keyRefAbsorbAux_st _ _ _ _), ?_, ?_⟩
  · intro d0 hd0
    refine href d0 ?_; rw [hd0]; exact mem_keyRefAbsorbAux_some1 _ _ _ _
  · intro d0 d1 hd01
    have hnone1 := decodeDigest64_none_of_pair hd01
    refine ⟨href d0 ?_, href d1 ?_⟩
    · rw [hnone1, hd01]; exact (mem_keyRefAbsorbAux_some2 _ _ _ _).1
    · rw [hnone1, hd01]; exact (mem_keyRefAbsorbAux_some2 _ _ _ _).2

private theorem whirKeyRef_absorb_mem_five {bb : BoundedBytes whirMaxHashBytes}
    {r : UInt64} {stPrev : Digest64} {pend : ByteArray}
    (hdec : decodeAbsorbMsg bb.toByteArray = some (r, stPrev, pend))
    {d0 d1 d2 d3 d4 : Digest64}
    (hd5 : decodeDigest64Five pend = some (d0, d1, d2, d3, d4)) :
    d0 ∈ keyRefDigests (.hash .whirAbsorb bb) ∧ d1 ∈ keyRefDigests (.hash .whirAbsorb bb) ∧
    d2 ∈ keyRefDigests (.hash .whirAbsorb bb) ∧ d3 ∈ keyRefDigests (.hash .whirAbsorb bb) ∧
    d4 ∈ keyRefDigests (.hash .whirAbsorb bb) := by
  have href : ∀ d ∈ keyRefAbsorbAux stPrev (decodeDigest64 pend) (decodeDigest64Pair pend)
      (decodeDigest64Five pend), d ∈ keyRefDigests (.hash .whirAbsorb bb) := fun d hd => by
    dsimp only [keyRefDigests, keyRefList]
    rw [List.mem_toFinset, ite_eq_left (by decide : (Blake2bDomain.whirAbsorb == .whirAbsorb) = true)]
    unfold keyRefAbsorbOpt; rw [hdec]; exact hd
  have hnone1 := decodeDigest64_none_of_five hd5
  have hnone2 := decodeDigest64Pair_none_of_five hd5
  have hm5 := mem_keyRefAbsorbAux_some5 stPrev d0 d1 d2 d3 d4
  refine ⟨href d0 ?_, href d1 ?_, href d2 ?_, href d3 ?_, href d4 ?_⟩
  · rw [hnone1, hnone2, hd5]; exact hm5.1
  · rw [hnone1, hnone2, hd5]; exact hm5.2.1
  · rw [hnone1, hnone2, hd5]; exact hm5.2.2.1
  · rw [hnone1, hnone2, hd5]; exact hm5.2.2.2.1
  · rw [hnone1, hnone2, hd5]; exact hm5.2.2.2.2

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

private theorem whirPow0BadAt_update {ctx : WhirQromCtx} {D : WhirQromX → Option WhirQromY}
    {xNew : WhirQromX} {u y : WhirQromY} {st7 : Digest64}
    (hNoCol : ¬ DbHasCollision whirObs D) (hxNone : D xNew = none) (huT : u 0 ∉ dbTouchedDigests D)
    (hneSt : u 0 ≠ st7) :
    whirPow0BadAt ctx (Function.update D xNew (some u)) st7 y ↔ whirPow0BadAt ctx D st7 y := by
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

private theorem whirInterSc1BadAt_update {ctx : WhirQromCtx} {k : Fin 4} {mOut : ℕ}
    {entryOf : (WhirQromX → Option WhirQromY) → Digest64 → Option (RoundEntryState (mOut + 3))}
    (hMem : ∀ D st e, entryOf D st = some e → e.root ∈ dbMentionedDigests D)
    (hUpd : ∀ D xNew u st, ¬ DbHasCollision whirObs D → D xNew = none →
      u 0 ∉ dbTouchedDigests D → u 0 ≠ st →
      entryOf (Function.update D xNew (some u)) st = entryOf D st)
    {D : WhirQromX → Option WhirQromY} {xNew : WhirQromX} {u y : WhirQromY}
    {stPrev : Digest64} {pend : ByteArray}
    (hNoCol : ¬ DbHasCollision whirObs D) (hxNone : D xNew = none) (huT : u 0 ∉ dbTouchedDigests D)
    (hneSt : u 0 ≠ stPrev) (h1 : ∀ d0, decodeDigest64 pend = some d0 → u 0 ≠ d0) :
    whirInterSc1BadAt ctx k entryOf (Function.update D xNew (some u)) stPrev pend y ↔
      whirInterSc1BadAt ctx k entryOf D stPrev pend y := by
  refine exists_congr fun dSc => exists_congr fun entry => exists_congr fun c0 =>
    exists_congr fun c2 => and_congr_right fun hd => ?_
  rw [hUpd D xNew u stPrev hNoCol hxNone huT hneSt,
    dbPreimageSc_update_of_ne hNoCol hxNone (h1 dSc hd)]
  refine and_congr_right fun he => and_congr_right fun _ => ?_
  have hr := hMem D stPrev entry he
  rw [dbExtractRoundWord_update_of_not_touched hNoCol hxNone huT hr,
    dbRoundJohnsonList_update_of_not_touched hNoCol hxNone huT hr]

private theorem whirInterSc2BadAt_update {ctx : WhirQromCtx} {k : Fin 4} {mOut : ℕ}
    {entryOf : (WhirQromX → Option WhirQromY) → Digest64 → Option (RoundEntryState (mOut + 3))}
    (hMem : ∀ D st e, entryOf D st = some e → e.root ∈ dbMentionedDigests D)
    (hUpd : ∀ D xNew u st, ¬ DbHasCollision whirObs D → D xNew = none →
      u 0 ∉ dbTouchedDigests D → u 0 ≠ st →
      entryOf (Function.update D xNew (some u)) st = entryOf D st)
    {rBase : UInt64} {D : WhirQromX → Option WhirQromY} {xNew : WhirQromX} {u y : WhirQromY}
    {stPrev : Digest64} {pend : ByteArray}
    (hNoCol : ¬ DbHasCollision whirObs D) (hxNone : D xNew = none) (huT : u 0 ∉ dbTouchedDigests D)
    (hneSt : u 0 ≠ stPrev) (h1 : ∀ d0, decodeDigest64 pend = some d0 → u 0 ≠ d0) :
    whirInterSc2BadAt ctx k entryOf rBase (Function.update D xNew (some u)) stPrev pend y ↔
      whirInterSc2BadAt ctx k entryOf rBase D stPrev pend y := by
  refine exists_congr fun dSc => exists_congr fun s1 => exists_congr fun c0 =>
    exists_congr fun c2 => and_congr_right fun hd => ?_
  rw [dbInterSc1_update_of_not_touched hUpd hNoCol hxNone huT hneSt,
    dbPreimageSc_update_of_ne hNoCol hxNone (h1 dSc hd)]
  refine and_congr_right fun hs1 => and_congr_right fun _ => ?_
  have hr := dbInterSc1_root_mem hMem hs1
  rw [dbExtractRoundWord_update_of_not_touched hNoCol hxNone huT hr,
    dbRoundJohnsonList_update_of_not_touched hNoCol hxNone huT hr]

private theorem whirInterSc3BadAt_update {ctx : WhirQromCtx} {k : Fin 4} {mOut : ℕ}
    {entryOf : (WhirQromX → Option WhirQromY) → Digest64 → Option (RoundEntryState (mOut + 3))}
    (hMem : ∀ D st e, entryOf D st = some e → e.root ∈ dbMentionedDigests D)
    (hUpd : ∀ D xNew u st, ¬ DbHasCollision whirObs D → D xNew = none →
      u 0 ∉ dbTouchedDigests D → u 0 ≠ st →
      entryOf (Function.update D xNew (some u)) st = entryOf D st)
    {rBase : UInt64} {D : WhirQromX → Option WhirQromY} {xNew : WhirQromX} {u y : WhirQromY}
    {stPrev : Digest64} {pend : ByteArray}
    (hNoCol : ¬ DbHasCollision whirObs D) (hxNone : D xNew = none) (huT : u 0 ∉ dbTouchedDigests D)
    (hneSt : u 0 ≠ stPrev) (h1 : ∀ d0, decodeDigest64 pend = some d0 → u 0 ≠ d0) :
    whirInterSc3BadAt ctx k entryOf rBase (Function.update D xNew (some u)) stPrev pend y ↔
      whirInterSc3BadAt ctx k entryOf rBase D stPrev pend y := by
  refine exists_congr fun dSc => exists_congr fun s2 => exists_congr fun c0 =>
    exists_congr fun c2 => and_congr_right fun hd => ?_
  rw [dbInterSc2_update_of_not_touched hUpd hNoCol hxNone huT hneSt,
    dbPreimageSc_update_of_ne hNoCol hxNone (h1 dSc hd)]
  refine and_congr_right fun hs2 => and_congr_right fun _ => ?_
  have hr := dbInterSc2_root_mem hMem hs2
  rw [dbExtractRoundWord_update_of_not_touched hNoCol hxNone huT hr,
    dbRoundJohnsonList_update_of_not_touched hNoCol hxNone huT hr]

private theorem whirInterOodBadAt_update {ctx : WhirQromCtx} {kNext : Fin 4}
    {D : WhirQromX → Option WhirQromY} {xNew : WhirQromX} {u y : WhirQromY} {pend : ByteArray}
    (hNoCol : ¬ DbHasCollision whirObs D) (hxNone : D xNew = none) (huT : u 0 ∉ dbTouchedDigests D)
    (h1 : ∀ d0, decodeDigest64 pend = some d0 → u 0 ≠ d0) :
    whirInterOodBadAt ctx kNext (Function.update D xNew (some u)) pend y ↔
      whirInterOodBadAt ctx kNext D pend y := by
  refine exists_congr fun nr => and_congr_right fun hd => ?_
  rw [dbRoundJohnsonList_update_of_ne_root hNoCol hxNone huT (h1 nr hd)]

private theorem whirInterPowBadAt_update {ctx : WhirQromCtx} {k kNext : Fin 4} {mOut : ℕ}
    {entryOf : (WhirQromX → Option WhirQromY) → Digest64 → Option (RoundEntryState (mOut + 3))}
    (hMem : ∀ D st e, entryOf D st = some e → e.root ∈ dbMentionedDigests D)
    (hUpd : ∀ D xNew u st, ¬ DbHasCollision whirObs D → D xNew = none →
      u 0 ∉ dbTouchedDigests D → u 0 ≠ st →
      entryOf (Function.update D xNew (some u)) st = entryOf D st)
    {rBase : UInt64} {D : WhirQromX → Option WhirQromY} {xNew : WhirQromX} {u y : WhirQromY}
    {stPrev : Digest64}
    (hNoCol : ¬ DbHasCollision whirObs D) (hxNone : D xNew = none) (huT : u 0 ∉ dbTouchedDigests D)
    (hneSt : u 0 ≠ stPrev) :
    whirInterPowBadAt ctx k kNext entryOf rBase (Function.update D xNew (some u)) stPrev y ↔
      whirInterPowBadAt ctx k kNext entryOf rBase D stPrev y := by
  refine exists_congr fun _ => exists_congr fun _ => exists_congr fun s5 => ?_
  rw [dbInterOodVal_update_of_not_touched hUpd hNoCol hxNone huT hneSt]
  refine and_congr_right fun hs5 => ?_
  have hroots := dbInterOodVal_roots_mem hMem hs5
  have hLNext := dbRoundJohnsonList_update_of_not_touched
    (pAct := ctx.pAct) (r := kNext.val) (rc := ctx.rcAt kNext) hNoCol hxNone huT hroots.2
  have hw := dbExtractRoundWord_update_of_not_touched
    (pAct := ctx.pAct) (r := k.val) hNoCol hxNone huT hroots.1
  have hB : interBadQuerySet ctx k kNext (Function.update D xNew (some u)) s5 =
      interBadQuerySet ctx k kNext D s5 := by
    unfold interBadQuerySet; rw [hLNext, hw]
  rw [hB, hLNext, hw]

private theorem whirPow3BadAt_update {ctx : WhirQromCtx} {D : WhirQromX → Option WhirQromY}
    {xNew : WhirQromX} {u y : WhirQromY} {st24 : Digest64}
    (hNoCol : ¬ DbHasCollision whirObs D) (hxNone : D xNew = none) (huT : u 0 ∉ dbTouchedDigests D)
    (hneSt : u 0 ≠ st24) :
    whirPow3BadAt ctx (Function.update D xNew (some u)) st24 y ↔ whirPow3BadAt ctx D st24 y := by
  refine exists_congr fun _ => exists_congr fun _ => exists_congr fun r24 => ?_
  rw [dbR24OfSt_update_of_not_touched hNoCol hxNone huT hneSt]
  refine and_congr_right fun h24 => ?_
  have hr := dbR24OfSt_root_mem h24
  have hB : r25BadQuerySet ctx (Function.update D xNew (some u)) r24 = r25BadQuerySet ctx D r24 := by
    unfold r25BadQuerySet
    rw [dbExtractRoundWord_update_of_not_touched hNoCol hxNone huT hr]
  rw [hB]

private theorem whirTermBadAt_update {ctx : WhirQromCtx} {D : WhirQromX → Option WhirQromY}
    {xNew : WhirQromX} {u y : WhirQromY} {j : ℕ} {stPrev : Digest64} {pend : ByteArray}
    (hNoCol : ¬ DbHasCollision whirObs D) (hxNone : D xNew = none) (huT : u 0 ∉ dbTouchedDigests D)
    (hneSt : u 0 ≠ stPrev) (h1 : ∀ d0, decodeDigest64 pend = some d0 → u 0 ≠ d0) :
    whirTermBadAt ctx (Function.update D xNew (some u)) j stPrev pend y ↔
      whirTermBadAt ctx D j stPrev pend y := by
  refine exists_congr fun _ => exists_congr fun dSc => exists_congr fun ts =>
    exists_congr fun c0 => exists_congr fun c2 => and_congr_right fun hd => ?_
  rw [dbTermState_update_of_not_touched hNoCol hxNone huT j stPrev hneSt,
    dbPreimageSc_update_of_ne hNoCol hxNone (h1 dSc hd)]

private theorem whirPowBadAt_update {ctx : WhirQromCtx} {D : WhirQromX → Option WhirQromY}
    {xNew : WhirQromX} {u y : WhirQromY} {stPrev : Digest64}
    (hNoCol : ¬ DbHasCollision whirObs D) (hxNone : D xNew = none) (huT : u 0 ∉ dbTouchedDigests D)
    (hneSt : u 0 ≠ stPrev) :
    whirPowBadAt ctx (Function.update D xNew (some u)) stPrev y ↔ whirPowBadAt ctx D stPrev y := by
  refine exists_congr fun info => ?_
  rw [dbAbsorbInfo_update_of_ne hNoCol hxNone hneSt]
  refine and_congr_right fun _ =>
    or_congr (and_congr_right fun _ => whirPow0BadAt_update hNoCol hxNone huT hneSt) <|
    or_congr (and_congr_right fun _ =>
      whirInterPowBadAt_update (ctx := ctx) (k := 1) (kNext := 2) (mOut := ctx.m2)
        (entryOf := dbR8Entry ctx) (rBase := 8)
        (fun _ _ _ h8 => dbR8Entry_root_mem (ctx := ctx) h8)
        (fun _ _ _ _ hc hn ht hs => dbR8Entry_update_of_not_touched (ctx := ctx) hc hn ht hs)
        hNoCol hxNone huT hneSt) <|
    or_congr (and_congr_right fun _ =>
      whirInterPowBadAt_update (ctx := ctx) (k := 2) (kNext := 3) (mOut := ctx.m3)
        (entryOf := dbR14Entry ctx) (rBase := 14)
        (fun _ _ _ h14 => dbR14Entry_root_mem (ctx := ctx) h14)
        (fun _ _ _ _ hc hn ht hs => dbR14Entry_update_of_not_touched (ctx := ctx) hc hn ht hs)
        hNoCol hxNone huT hneSt) <|
    and_congr_right fun _ => whirPow3BadAt_update hNoCol hxNone huT hneSt

/-- **Exact Causal Invariance of `whirKeyBadAt`:**
when `¬ DbHasCollision whirObs D`, `D xNew = none`, and `u 0 ∉ dbTouchedDigests D ∪ keyRefDigests x`,
inserting `(xNew, u)` into `D` leaves `whirKeyBadAt ctx _ x y` 100% unchanged across ALL 4 WHIR
rounds `0..3` and Terminal Sumcheck! -/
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
    exact
      or_congr (and_congr_right fun _ => whirR1BadAt_update hNoCol hxNone huT h1 h2) <|
      or_congr (and_congr_right fun _ => whirR2BadAt_update hNoCol hxNone huT hneSt h2) <|
      or_congr (and_congr_right fun _ => whirR3BadAt_update hNoCol hxNone huT hneSt h1) <|
      or_congr (and_congr_right fun _ => whirR4BadAt_update hNoCol hxNone huT hneSt h1) <|
      or_congr (and_congr_right fun _ => whirR5BadAt_update hNoCol hxNone huT hneSt h1) <|
      or_congr (and_congr_right fun _ => whirR6BadAt_update hNoCol hxNone huT h1) <|
      or_congr (and_congr_right fun _ =>
        whirInterSc1BadAt_update (ctx := ctx) (k := 1) (mOut := ctx.m2) (entryOf := dbR8Entry ctx)
          (fun _ _ _ h8 => dbR8Entry_root_mem (ctx := ctx) h8)
          (fun _ _ _ _ hc hn ht hs => dbR8Entry_update_of_not_touched (ctx := ctx) hc hn ht hs)
          hNoCol hxNone huT hneSt h1) <|
      or_congr (and_congr_right fun _ =>
        whirInterSc2BadAt_update (ctx := ctx) (k := 1) (mOut := ctx.m2) (entryOf := dbR8Entry ctx) (rBase := 8)
          (fun _ _ _ h8 => dbR8Entry_root_mem (ctx := ctx) h8)
          (fun _ _ _ _ hc hn ht hs => dbR8Entry_update_of_not_touched (ctx := ctx) hc hn ht hs)
          hNoCol hxNone huT hneSt h1) <|
      or_congr (and_congr_right fun _ =>
        whirInterSc3BadAt_update (ctx := ctx) (k := 1) (mOut := ctx.m2) (entryOf := dbR8Entry ctx) (rBase := 8)
          (fun _ _ _ h8 => dbR8Entry_root_mem (ctx := ctx) h8)
          (fun _ _ _ _ hc hn ht hs => dbR8Entry_update_of_not_touched (ctx := ctx) hc hn ht hs)
          hNoCol hxNone huT hneSt h1) <|
      or_congr (and_congr_right fun _ => whirInterOodBadAt_update hNoCol hxNone huT h1) <|
      or_congr (and_congr_right fun _ =>
        whirInterSc1BadAt_update (ctx := ctx) (k := 2) (mOut := ctx.m3) (entryOf := dbR14Entry ctx)
          (fun _ _ _ h14 => dbR14Entry_root_mem (ctx := ctx) h14)
          (fun _ _ _ _ hc hn ht hs => dbR14Entry_update_of_not_touched (ctx := ctx) hc hn ht hs)
          hNoCol hxNone huT hneSt h1) <|
      or_congr (and_congr_right fun _ =>
        whirInterSc2BadAt_update (ctx := ctx) (k := 2) (mOut := ctx.m3) (entryOf := dbR14Entry ctx) (rBase := 14)
          (fun _ _ _ h14 => dbR14Entry_root_mem (ctx := ctx) h14)
          (fun _ _ _ _ hc hn ht hs => dbR14Entry_update_of_not_touched (ctx := ctx) hc hn ht hs)
          hNoCol hxNone huT hneSt h1) <|
      or_congr (and_congr_right fun _ =>
        whirInterSc3BadAt_update (ctx := ctx) (k := 2) (mOut := ctx.m3) (entryOf := dbR14Entry ctx) (rBase := 14)
          (fun _ _ _ h14 => dbR14Entry_root_mem (ctx := ctx) h14)
          (fun _ _ _ _ hc hn ht hs => dbR14Entry_update_of_not_touched (ctx := ctx) hc hn ht hs)
          hNoCol hxNone huT hneSt h1) <|
      or_congr (and_congr_right fun _ => whirInterOodBadAt_update hNoCol hxNone huT h1) <|
      or_congr (and_congr_right fun _ =>
        whirInterSc1BadAt_update (ctx := ctx) (k := 3) (mOut := ctx.m4) (entryOf := dbR20Entry ctx)
          (fun _ _ _ h20 => dbR20Entry_root_mem (ctx := ctx) h20)
          (fun _ _ _ _ hc hn ht hs => dbR20Entry_update_of_not_touched (ctx := ctx) hc hn ht hs)
          hNoCol hxNone huT hneSt h1) <|
      or_congr (and_congr_right fun _ =>
        whirInterSc2BadAt_update (ctx := ctx) (k := 3) (mOut := ctx.m4) (entryOf := dbR20Entry ctx) (rBase := 20)
          (fun _ _ _ h20 => dbR20Entry_root_mem (ctx := ctx) h20)
          (fun _ _ _ _ hc hn ht hs => dbR20Entry_update_of_not_touched (ctx := ctx) hc hn ht hs)
          hNoCol hxNone huT hneSt h1) <|
      or_congr (and_congr_right fun _ =>
        whirInterSc3BadAt_update (ctx := ctx) (k := 3) (mOut := ctx.m4) (entryOf := dbR20Entry ctx) (rBase := 20)
          (fun _ _ _ h20 => dbR20Entry_root_mem (ctx := ctx) h20)
          (fun _ _ _ _ hc hn ht hs => dbR20Entry_update_of_not_touched (ctx := ctx) hc hn ht hs)
          hNoCol hxNone huT hneSt h1) <|
      and_congr_right fun _ => and_congr_right fun _ => whirTermBadAt_update hNoCol hxNone huT hneSt h1
  · refine exists_congr fun bb => exists_congr fun nonce => exists_congr fun stPrev =>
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
      have hdom0 : ctx.logDom0 = ctx.logLeaves0 + 3 := hctx.domEq 0
      have hle32 : ctx.logDom0 ≤ 32 := hctx.domLe32 0
      have hn0 : ctx.rc0.cert.n = 2 ^ ctx.logDom0 := hctx.nEq 0
      rw [cosetDom1_card hdom0 hle32, hn0, hdom0, pow_one]
    have hf := fractionLE_subFold_and_sc ctx.rc0 1 (hctx.sub1Ok 0) _ hD1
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
      have hdom0 : ctx.logDom0 = ctx.logLeaves0 + 3 := hctx.domEq 0
      have hle32 : ctx.logDom0 ≤ 32 := hctx.domLe32 0
      have hn0 : ctx.rc0.cert.n = 2 ^ ctx.logDom0 := hctx.nEq 0
      rw [cosetDom2_card hdom0 hle32, hn0, hdom0]; rfl
    let w₁ := foldWordStep (GoldilocksExt5.toModel r3.α0) (dbRound0Word ctx D r3.r2.r1)
      (cosetRep1 ctx.logDom0 ctx.logLeaves0)
    have hf := fractionLE_subFold_and_sc ctx.rc0 2 (hctx.sub2Ok 0) _ hD2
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
      have hdom0 : ctx.logDom0 = ctx.logLeaves0 + 3 := hctx.domEq 0
      have hle32 : ctx.logDom0 ≤ 32 := hctx.domLe32 0
      have hn0 : ctx.rc0.cert.n = 2 ^ ctx.logDom0 := hctx.nEq 0
      rw [cosetDom3_card hdom0 hle32, hn0, hdom0]; rfl
    let w₂ := foldWordStep (GoldilocksExt5.toModel r4.α1)
      (foldWordStep (GoldilocksExt5.toModel r4.r3.α0) (dbRound0Word ctx D r4.r3.r2.r1)
        (cosetRep1 ctx.logDom0 ctx.logLeaves0))
      (cosetRep2 ctx.logDom0 ctx.logLeaves0)
    have hf := fractionLE_subFold_and_sc ctx.rc0 3 (hctx.sub3Ok 0) _ hD3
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
        ctx.rc1.cert.thrLo ^ 2 := by rw [hctx.dom1_card]; exact (hctx.rcOk 1).2.1
    have hL1Card : (dbRound1JohnsonList D ctx.pAct ctx.rc1 root1).card ≤
        johnsonListBound ctx.rc1.cert.n ctx.rc1.cert.d ctx.rc1.cert.thrLo := by
      unfold dbRound1JohnsonList dbRoundJohnsonList; rw [← hctx.dom1_card]; exact singleJohnsonList_card_le hJ1 _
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
      refine le_trans ?_ (ctx.rc1.ood_err_le_261 (hctx.oodShiftOk 1))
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

private theorem fractionLE_whirPow0BadAt {ctx : WhirQromCtx} (hctx : ctx.OK)
    (D : WhirQromX → Option WhirQromY) (st7 : Digest64) :
    FractionLE (fun y : WhirQromY => whirPow0BadAt ctx D st7 y)
      ((15 / 16 : ℝ) / (2 : ℝ) ^ 261) := by
  have hlog : ctx.logLeaves0 < 64 := by
    have h1 : ctx.logDom0 = ctx.logLeaves0 + 3 := hctx.domEq 0
    have h2 : ctx.logDom0 ≤ 32 := hctx.domLe32 0; omega
  rcases Option.eq_none_or_eq_some (dbR7OfSt ctx D st7) with h7 | ⟨r7, h7⟩
  · exact fractionLE_false_whir.mono_left fun y ⟨_, _, _, hr7, _⟩ => by rw [h7] at hr7; cases hr7
  · have hJ1 : (cosetDom0 ctx.logDom1 ctx.logLeaves1).card * (ctx.rc1.cert.d - 1) <
        ctx.rc1.cert.thrLo ^ 2 := by rw [hctx.dom1_card]; exact (hctx.rcOk 1).2.1
    have hL1Card : (dbRound1JohnsonList D ctx.pAct ctx.rc1 r7.r6.root1).card ≤
        johnsonListBound ctx.rc1.cert.n ctx.rc1.cert.d ctx.rc1.cert.thrLo := by
      unfold dbRound1JohnsonList dbRoundJohnsonList; rw [← hctx.dom1_card]; exact singleJohnsonList_card_le hJ1 _
    have hq200 : ctx.rc0.numQueries + 3 ≤ 200 := by
      have : ctx.rc0.numQueries + 60 ≤ 192 := hctx.qBound 0; omega
    have hSh := fun pref : Fin ctx.rc0.numQueries → UInt64 =>
      fractionLE_shiftBatchBad hq200 ctx.rc1 (hctx.oodShiftOk 1) _ hL1Card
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
    have hAll := fractionLE_whirQromY_powQueryAndShift (hctx.qpowPos 0) (hctx.qpowLt 0) hlog
      (hctx.qBound 0) (r8BadQuerySet ctx D r7) _ hSh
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
          have h1 : ctx.rc0.cert.n = 2 ^ ctx.logDom0 := hctx.nEq 0
          have h2 : ctx.logDom0 = ctx.logLeaves0 + 3 := hctx.domEq 0
          rw [h1, h2, pow_add]; push_cast; ring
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

private theorem fractionLE_whirInterSc1BadAt {ctx : WhirQromCtx} (hctx : ctx.OK)
    (k : Fin 4) {mOut : ℕ}
    (entryOf : (WhirQromX → Option WhirQromY) → Digest64 → Option (RoundEntryState (mOut + 3)))
    (D : WhirQromX → Option WhirQromY) (stPrev : Digest64) (pend : ByteArray) :
    FractionLE (fun y : WhirQromY => whirInterSc1BadAt ctx k entryOf D stPrev pend y)
      ((15 / 16 : ℝ) / (2 : ℝ) ^ 261) := by
  by_cases hex : ∃ dSc entry c0 c2,
      decodeDigest64 pend = some dSc ∧ entryOf D stPrev = some entry ∧
      dbPreimageSc D dSc = some (c0, c2)
  · obtain ⟨dSc, entry, c0, c2, hd0, he, hs⟩ := hex
    have hJk : (cosetDom0 (ctx.logDomAt k) (ctx.logLeavesAt k)).card * ((ctx.rcAt k).cert.d - 1) <
        (ctx.rcAt k).cert.thrLo ^ 2 := by rw [hctx.domAt_card k]; exact (hctx.rcOk k).2.1
    have hLk : (dbRoundJohnsonList D ctx.pAct k.val (ctx.rcAt k) entry.root).card ≤
        johnsonListBound (ctx.rcAt k).cert.n (ctx.rcAt k).cert.d (ctx.rcAt k).cert.thrLo := by
      unfold dbRoundJohnsonList; rw [← hctx.domAt_card k]; exact singleJohnsonList_card_le hJk _
    have hD1 : (cosetDom1 (ctx.logDomAt k) (ctx.logLeavesAt k)).card = (ctx.rcAt k).cert.n / 2 ^ 1 := by
      rw [cosetDom1_card (hctx.domEq k) (hctx.domLe32 k), hctx.nEq k, hctx.domEq k, pow_one]
    have hf := fractionLE_subFold_and_sc (ctx.rcAt k) 1 (hctx.sub1Ok k) _ hD1
      (evenWord (dbExtractRoundWord D ctx.pAct k.val entry.root) (cosetRep1 (ctx.logDomAt k) (ctx.logLeavesAt k)))
      (oddWord (dbExtractRoundWord D ctx.pAct k.val entry.root) (cosetRep1 (ctx.logDomAt k) (ctx.logLeavesAt k)))
      _ hLk (fun P => polyTable (mOut + 3) P) entry.wt entry.claim
      (GoldilocksExt5.toModel c0) (GoldilocksExt5.toModel c2)
    refine ((fractionLE_whirQromY_abs_ext5 hf).mono_left fun y hy => ?_).mono_right
      err_three_quarters_plus_xof5
    rcases hy with ⟨dSc', e', c0', c2', hd', he', hs', hhit⟩
    have hde : dSc' = dSc := Option.some.inj (hd'.symm.trans hd0); subst hde
    have hee : e' = entry := Option.some.inj (he'.symm.trans he); subst hee
    rcases Prod.mk.inj (Option.some.inj (hs'.symm.trans hs)) with ⟨rfl, rfl⟩
    exact (xofHit1_iff_match _ _).mp hhit
  · exact fractionLE_false_whir.mono_left fun y ⟨dSc, entry, c0, c2, hd0, he, hs, _⟩ =>
      hex ⟨dSc, entry, c0, c2, hd0, he, hs⟩

private theorem fractionLE_whirInterSc2BadAt {ctx : WhirQromCtx} (hctx : ctx.OK)
    (k : Fin 4) {mOut : ℕ}
    (entryOf : (WhirQromX → Option WhirQromY) → Digest64 → Option (RoundEntryState (mOut + 3)))
    (rBase : UInt64) (D : WhirQromX → Option WhirQromY) (stPrev : Digest64) (pend : ByteArray) :
    FractionLE (fun y : WhirQromY => whirInterSc2BadAt ctx k entryOf rBase D stPrev pend y)
      ((15 / 16 : ℝ) / (2 : ℝ) ^ 261) := by
  by_cases hex : ∃ dSc s1 c0 c2,
      decodeDigest64 pend = some dSc ∧ dbInterSc1 entryOf rBase D stPrev = some s1 ∧
      dbPreimageSc D dSc = some (c0, c2)
  · obtain ⟨dSc, s1, c0, c2, hd0, hs1, hs⟩ := hex
    have hJk : (cosetDom0 (ctx.logDomAt k) (ctx.logLeavesAt k)).card * ((ctx.rcAt k).cert.d - 1) <
        (ctx.rcAt k).cert.thrLo ^ 2 := by rw [hctx.domAt_card k]; exact (hctx.rcOk k).2.1
    have hLk : (dbRoundJohnsonList D ctx.pAct k.val (ctx.rcAt k) s1.entry.root).card ≤
        johnsonListBound (ctx.rcAt k).cert.n (ctx.rcAt k).cert.d (ctx.rcAt k).cert.thrLo := by
      unfold dbRoundJohnsonList; rw [← hctx.domAt_card k]; exact singleJohnsonList_card_le hJk _
    have hD2 : (cosetDom2 (ctx.logDomAt k) (ctx.logLeavesAt k)).card = (ctx.rcAt k).cert.n / 2 ^ 2 := by
      rw [cosetDom2_card (hctx.domEq k) (hctx.domLe32 k), hctx.nEq k, hctx.domEq k]; rfl
    let w₁ := foldWordStep (GoldilocksExt5.toModel s1.α0)
      (dbExtractRoundWord D ctx.pAct k.val s1.entry.root)
      (cosetRep1 (ctx.logDomAt k) (ctx.logLeavesAt k))
    have hf := fractionLE_subFold_and_sc (ctx.rcAt k) 2 (hctx.sub2Ok k) _ hD2
      (evenWord w₁ (cosetRep2 (ctx.logDomAt k) (ctx.logLeavesAt k)))
      (oddWord w₁ (cosetRep2 (ctx.logDomAt k) (ctx.logLeavesAt k)))
      _ hLk (fun P => foldFirst (GoldilocksExt5.toModel s1.α0) (polyTable (mOut + 3) P))
      s1.wt1 s1.claim1 (GoldilocksExt5.toModel c0) (GoldilocksExt5.toModel c2)
    refine ((fractionLE_whirQromY_abs_ext5 hf).mono_left fun y hy => ?_).mono_right
      err_three_quarters_plus_xof5
    rcases hy with ⟨dSc', s1', c0', c2', hd', hs1', hs', hhit⟩
    have hde : dSc' = dSc := Option.some.inj (hd'.symm.trans hd0); subst hde
    have hs1e : s1' = s1 := Option.some.inj (hs1'.symm.trans hs1); subst hs1e
    rcases Prod.mk.inj (Option.some.inj (hs'.symm.trans hs)) with ⟨rfl, rfl⟩
    exact (xofHit1_iff_match _ _).mp hhit
  · exact fractionLE_false_whir.mono_left fun y ⟨dSc, s1, c0, c2, hd0, hs1, hs, _⟩ =>
      hex ⟨dSc, s1, c0, c2, hd0, hs1, hs⟩

private theorem fractionLE_whirInterSc3BadAt {ctx : WhirQromCtx} (hctx : ctx.OK)
    (k : Fin 4) {mOut : ℕ}
    (entryOf : (WhirQromX → Option WhirQromY) → Digest64 → Option (RoundEntryState (mOut + 3)))
    (rBase : UInt64) (D : WhirQromX → Option WhirQromY) (stPrev : Digest64) (pend : ByteArray) :
    FractionLE (fun y : WhirQromY => whirInterSc3BadAt ctx k entryOf rBase D stPrev pend y)
      ((15 / 16 : ℝ) / (2 : ℝ) ^ 261) := by
  by_cases hex : ∃ dSc s2 c0 c2,
      decodeDigest64 pend = some dSc ∧ dbInterSc2 entryOf rBase D stPrev = some s2 ∧
      dbPreimageSc D dSc = some (c0, c2)
  · obtain ⟨dSc, s2, c0, c2, hd0, hs2, hs⟩ := hex
    have hJk : (cosetDom0 (ctx.logDomAt k) (ctx.logLeavesAt k)).card * ((ctx.rcAt k).cert.d - 1) <
        (ctx.rcAt k).cert.thrLo ^ 2 := by rw [hctx.domAt_card k]; exact (hctx.rcOk k).2.1
    have hLk : (dbRoundJohnsonList D ctx.pAct k.val (ctx.rcAt k) s2.s1.entry.root).card ≤
        johnsonListBound (ctx.rcAt k).cert.n (ctx.rcAt k).cert.d (ctx.rcAt k).cert.thrLo := by
      unfold dbRoundJohnsonList; rw [← hctx.domAt_card k]; exact singleJohnsonList_card_le hJk _
    have hD3 : (cosetDom3 (ctx.logDomAt k) (ctx.logLeavesAt k)).card = (ctx.rcAt k).cert.n / 2 ^ 3 := by
      rw [cosetDom3_card (hctx.domEq k) (hctx.domLe32 k), hctx.nEq k, hctx.domEq k]; rfl
    let w₂ := foldWordStep (GoldilocksExt5.toModel s2.α1)
      (foldWordStep (GoldilocksExt5.toModel s2.s1.α0)
        (dbExtractRoundWord D ctx.pAct k.val s2.s1.entry.root)
        (cosetRep1 (ctx.logDomAt k) (ctx.logLeavesAt k)))
      (cosetRep2 (ctx.logDomAt k) (ctx.logLeavesAt k))
    have hf := fractionLE_subFold_and_sc (ctx.rcAt k) 3 (hctx.sub3Ok k) _ hD3
      (evenWord w₂ (cosetRep3 (ctx.logDomAt k) (ctx.logLeavesAt k)))
      (oddWord w₂ (cosetRep3 (ctx.logDomAt k) (ctx.logLeavesAt k)))
      _ hLk
      (fun P => foldFirst (GoldilocksExt5.toModel s2.α1)
        (foldFirst (GoldilocksExt5.toModel s2.s1.α0) (polyTable (mOut + 3) P)))
      s2.wt2 s2.claim2 (GoldilocksExt5.toModel c0) (GoldilocksExt5.toModel c2)
    refine ((fractionLE_whirQromY_abs_ext5 hf).mono_left fun y hy => ?_).mono_right
      err_three_quarters_plus_xof5
    rcases hy with ⟨dSc', s2', c0', c2', hd', hs2', hs', hhit⟩
    have hde : dSc' = dSc := Option.some.inj (hd'.symm.trans hd0); subst hde
    have hs2e : s2' = s2 := Option.some.inj (hs2'.symm.trans hs2); subst hs2e
    rcases Prod.mk.inj (Option.some.inj (hs'.symm.trans hs)) with ⟨rfl, rfl⟩
    exact (xofHit1_iff_match _ _).mp hhit
  · exact fractionLE_false_whir.mono_left fun y ⟨dSc, s2, c0, c2, hd0, hs2, hs, _⟩ =>
      hex ⟨dSc, s2, c0, c2, hd0, hs2, hs⟩

private theorem fractionLE_whirInterOodBadAt {ctx : WhirQromCtx} (hctx : ctx.OK)
    (kNext : Fin 4) (D : WhirQromX → Option WhirQromY) (pend : ByteArray) :
    FractionLE (fun y : WhirQromY => whirInterOodBadAt ctx kNext D pend y)
      ((15 / 16 : ℝ) / (2 : ℝ) ^ 261) := by
  rcases Option.eq_none_or_eq_some (decodeDigest64 pend) with hd0 | ⟨nr, hd0⟩
  · exact fractionLE_false_whir.mono_left fun y ⟨r1, h1, _⟩ => by rw [hd0] at h1; cases h1
  · have hJk : (cosetDom0 (ctx.logDomAt kNext) (ctx.logLeavesAt kNext)).card *
        ((ctx.rcAt kNext).cert.d - 1) < (ctx.rcAt kNext).cert.thrLo ^ 2 := by
      rw [hctx.domAt_card kNext]; exact (hctx.rcOk kNext).2.1
    have hLkCard : (dbRoundJohnsonList D ctx.pAct kNext.val (ctx.rcAt kNext) nr).card ≤
        johnsonListBound (ctx.rcAt kNext).cert.n (ctx.rcAt kNext).cert.d (ctx.rcAt kNext).cert.thrLo := by
      unfold dbRoundJohnsonList; rw [← hctx.domAt_card kNext]; exact singleJohnsonList_card_le hJk _
    have hDeg : ∀ P ∈ dbRoundJohnsonList D ctx.pAct kNext.val (ctx.rcAt kNext) nr,
        P.natDegree < (ctx.rcAt kNext).cert.d := fun P hP => by
      have hdP := (mem_singleJohnsonList.mp hP).1
      by_cases h0 : P = 0
      · subst h0; simp; exact Nat.two_pow_pos _
      · rw [Polynomial.degree_eq_natDegree h0] at hdP; exact_mod_cast hdP
    have hOod : FractionLE (fun z0 : Fp5Model =>
          ∃ P₁ ∈ dbRoundJohnsonList D ctx.pAct kNext.val (ctx.rcAt kNext) nr,
            ∃ P₂ ∈ dbRoundJohnsonList D ctx.pAct kNext.val (ctx.rcAt kNext) nr,
              P₁ ≠ P₂ ∧ P₁.eval z0 = P₂.eval z0)
        ((3 / 4 : ℝ) / (2 : ℝ) ^ 261) := by
      refine (whir_ood_list_unique _ hDeg).mono_right ?_
      refine le_trans ?_ ((ctx.rcAt kNext).ood_err_le_261 (hctx.oodShiftOk kNext))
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
      exact (le_add_of_nonneg_right hpos).trans err_three_quarters_plus_xof10_288

private theorem fractionLE_whirInterPowBadAt {ctx : WhirQromCtx} (hctx : ctx.OK)
    (k kNext : Fin 4) {mOut : ℕ}
    (entryOf : (WhirQromX → Option WhirQromY) → Digest64 → Option (RoundEntryState (mOut + 3)))
    (rBase : UInt64) (D : WhirQromX → Option WhirQromY) (stPrev : Digest64) :
    FractionLE (fun y : WhirQromY => whirInterPowBadAt ctx k kNext entryOf rBase D stPrev y)
      ((15 / 16 : ℝ) / (2 : ℝ) ^ 261) := by
  have hlog : ctx.logLeavesAt k < 64 := by have := hctx.domEq k; have := hctx.domLe32 k; omega
  rcases Option.eq_none_or_eq_some (dbInterOodVal entryOf rBase D stPrev) with hs5 | ⟨s5, hs5⟩
  · exact fractionLE_false_whir.mono_left fun y ⟨_, _, _, h5, _⟩ => by rw [hs5] at h5; cases h5
  · have hJkN : (cosetDom0 (ctx.logDomAt kNext) (ctx.logLeavesAt kNext)).card *
        ((ctx.rcAt kNext).cert.d - 1) < (ctx.rcAt kNext).cert.thrLo ^ 2 := by
      rw [hctx.domAt_card kNext]; exact (hctx.rcOk kNext).2.1
    have hLCard : (dbRoundJohnsonList D ctx.pAct kNext.val (ctx.rcAt kNext) s5.s4.nextRoot).card ≤
        johnsonListBound (ctx.rcAt kNext).cert.n (ctx.rcAt kNext).cert.d (ctx.rcAt kNext).cert.thrLo := by
      unfold dbRoundJohnsonList; rw [← hctx.domAt_card kNext]; exact singleJohnsonList_card_le hJkN _
    have hq200 : (ctx.rcAt k).numQueries + 3 ≤ 200 := by have := hctx.qBound k; omega
    have hSh := fun pref : Fin (ctx.rcAt k).numQueries → UInt64 =>
      fractionLE_shiftBatchBad hq200 (ctx.rcAt kNext) (hctx.oodShiftOk kNext) _ hLCard
        s5.s4.s3.wt3 s5.s4.s3.claim3
        (GoldilocksExt5.toModel s5.s4.oodPt0) (GoldilocksExt5.toModel s5.oodVal0)
        (GoldilocksExt5.toModel s5.s4.oodPt1) (GoldilocksExt5.toModel s5.oodVal1)
        (fun j => cosetDom3Pt (ctx.logDomAt k) (ctx.logLeavesAt k)
          ⟨maskQueryWord (ctx.logLeavesAt k) (pref j), maskQueryWord_lt hlog _⟩)
        (fun j => foldWordStep (GoldilocksExt5.toModel s5.s4.s3.α2)
          (foldWordStep (GoldilocksExt5.toModel s5.s4.s3.s2.α1)
            (foldWordStep (GoldilocksExt5.toModel s5.s4.s3.s2.s1.α0)
              (dbExtractRoundWord D ctx.pAct k.val s5.s4.s3.s2.s1.entry.root)
              (cosetRep1 (ctx.logDomAt k) (ctx.logLeavesAt k)))
            (cosetRep2 (ctx.logDomAt k) (ctx.logLeavesAt k)))
          (cosetRep3 (ctx.logDomAt k) (ctx.logLeavesAt k))
          (cosetDom3Pt (ctx.logDomAt k) (ctx.logLeavesAt k)
            ⟨maskQueryWord (ctx.logLeavesAt k) (pref j), maskQueryWord_lt hlog _⟩))
    have hAll := fractionLE_whirQromY_powQueryAndShift (hctx.qpowPos k) (hctx.qpowLt k) hlog
      (hctx.qBound k) (interBadQuerySet ctx k kNext D s5) _ hSh
    refine (hAll.mono_left fun y hy => ?_).mono_right ?_
    · rcases hy with ⟨_, _, s5', hs5', hbad⟩
      have heq : s5' = s5 := Option.some.inj (hs5'.symm.trans hs5); subst heq
      exact hbad.imp_right fun hh => (xofHitAt_iff_match _ _ _).mp hh
    · have hB8 : 8 * (interBadQuerySet ctx k kNext D s5).card ≤ (ctx.rcAt k).cert.thrHi := by
        have hlt := interBadQuerySet_card_lt ctx k kNext D s5 (hctx.rcOk k).1.thrLo_pos
        have hle := (WhirCert.thrLo_le (hctx.rcOk k).1).trans (WhirCert.thr_le (hctx.rcOk k).1)
        omega
      have hratio : ((interBadQuerySet ctx k kNext D s5).card : ℝ) / ((2 ^ ctx.logLeavesAt k : ℕ) : ℝ) ≤
          ((ctx.rcAt k).cert.thrHi : ℝ) / ((ctx.rcAt k).cert.n : ℝ) := by
        have hnk : ((ctx.rcAt k).cert.n : ℝ) = 8 * ((2 ^ ctx.logLeavesAt k : ℕ) : ℝ) := by
          rw [hctx.nEq k, hctx.domEq k, pow_add]; push_cast; ring
        rw [hnk]
        have hpos : (0 : ℝ) < ((2 ^ ctx.logLeavesAt k : ℕ) : ℝ) :=
          Nat.cast_pos.mpr (Nat.two_pow_pos _)
        rw [div_le_div_iff₀ hpos (by positivity)]
        have hB8r : (8 : ℝ) * ((interBadQuerySet ctx k kNext D s5).card : ℝ) ≤
            ((ctx.rcAt k).cert.thrHi : ℝ) := by exact_mod_cast hB8
        nlinarith
      have hqpow : (1 / (2 : ℝ) ^ (ctx.rcAt k).qpow) *
          (((interBadQuerySet ctx k kNext D s5).card : ℝ) / ((2 ^ ctx.logLeavesAt k : ℕ) : ℝ)) ^
            (ctx.rcAt k).numQueries ≤ (3 / 4 : ℝ) / (2 : ℝ) ^ 261 := by
        have hpow := pow_le_pow_left₀ (by positivity) hratio (ctx.rcAt k).numQueries
        have h1pow : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ (ctx.rcAt k).qpow :=
          div_nonneg zero_le_one (pow_nonneg (by norm_num) _)
        calc (1 / (2 : ℝ) ^ (ctx.rcAt k).qpow) *
              (((interBadQuerySet ctx k kNext D s5).card : ℝ) / ((2 ^ ctx.logLeavesAt k : ℕ) : ℝ)) ^
                (ctx.rcAt k).numQueries
            ≤ (1 / (2 : ℝ) ^ (ctx.rcAt k).qpow) *
                (((ctx.rcAt k).cert.thrHi : ℝ) / ((ctx.rcAt k).cert.n : ℝ)) ^ (ctx.rcAt k).numQueries :=
              mul_le_mul_of_nonneg_left hpow h1pow
          _ = (((ctx.rcAt k).cert.thrHi : ℝ) / ((ctx.rcAt k).cert.n : ℝ)) ^ (ctx.rcAt k).numQueries /
                (2 : ℝ) ^ (ctx.rcAt k).qpow := by rw [one_div, inv_mul_eq_div]
          _ ≤ (3 / 4 : ℝ) / (2 : ℝ) ^ 261 := (ctx.rcAt k).query_err_le_261 (hctx.rcOk k)
      have h2pow : ((2 ^ ctx.logLeavesAt k : ℕ) : ℝ) = (2 : ℝ) ^ ctx.logLeavesAt k := by push_cast; rfl
      rw [h2pow] at hqpow
      have h12 :
          (1 / (2 : ℝ) ^ (ctx.rcAt k).qpow) *
            (((interBadQuerySet ctx k kNext D s5).card : ℝ) / (2 : ℝ) ^ ctx.logLeavesAt k) ^
              (ctx.rcAt k).numQueries +
            ((1 / 8 : ℝ) / (2 : ℝ) ^ 261 + 5 / (2 : ℝ) ^ 384) ≤
          (3 / 4 : ℝ) / (2 : ℝ) ^ 261 + ((1 / 8 : ℝ) / (2 : ℝ) ^ 261 + 5 / (2 : ℝ) ^ 384) := by
        generalize (2 : ℝ) ^ 261 = A at hqpow ⊢; generalize (2 : ℝ) ^ 384 = B
        linarith
      exact h12.trans err_seven_eighths_plus_xof5

private theorem fractionLE_whirPow3BadAt {ctx : WhirQromCtx} (hctx : ctx.OK)
    (D : WhirQromX → Option WhirQromY) (st24 : Digest64) :
    FractionLE (fun y : WhirQromY => whirPow3BadAt ctx D st24 y)
      ((15 / 16 : ℝ) / (2 : ℝ) ^ 261) := by
  have hlog : ctx.logLeaves3 < 64 := by
    have h1 : ctx.logDom3 = ctx.logLeaves3 + 3 := hctx.domEq 3
    have h2 : ctx.logDom3 ≤ 32 := hctx.domLe32 3; omega
  rcases Option.eq_none_or_eq_some (dbR24OfSt ctx D st24) with h24 | ⟨r24, h24⟩
  · exact fractionLE_false_whir.mono_left fun y ⟨_, _, _, hr24, _⟩ => by rw [h24] at hr24; cases hr24
  · have hShZero : ∀ _ : Fin ctx.rc3.numQueries → UInt64,
        FractionLE (fun _ : Fp5Model => False) 0 :=
      fun _ => ⟨∅, by rw [Finset.card_empty, Nat.cast_zero, zero_mul], fun _ h => h.elim⟩
    have hAll := fractionLE_whirQromY_powQueryAndShift (hctx.qpowPos 3) (hctx.qpowLt 3) hlog
      (hctx.qBound 3) (r25BadQuerySet ctx D r24) (fun _ _ => False) hShZero
    refine (hAll.mono_left fun y hy => ?_).mono_right ?_
    · rcases hy with ⟨_, _, r24', hr24', hbad⟩
      have heq : r24' = r24 := Option.some.inj (hr24'.symm.trans h24); subst heq
      exact Or.inl hbad
    · have hB8 : 8 * (r25BadQuerySet ctx D r24).card ≤ ctx.rc3.cert.thrHi := by
        have hlt := r25BadQuerySet_card_lt ctx D r24 (hctx.rcOk 3).1.thrLo_pos
        have hle : ctx.rc3.cert.thrLo ≤ ctx.rc3.cert.thrHi :=
          (WhirCert.thrLo_le (hctx.rcOk 3).1).trans (WhirCert.thr_le (hctx.rcOk 3).1)
        omega
      have hratio : ((r25BadQuerySet ctx D r24).card : ℝ) / ((2 ^ ctx.logLeaves3 : ℕ) : ℝ) ≤
          (ctx.rc3.cert.thrHi : ℝ) / (ctx.rc3.cert.n : ℝ) := by
        have hn3 : (ctx.rc3.cert.n : ℝ) = 8 * ((2 ^ ctx.logLeaves3 : ℕ) : ℝ) := by
          have h1 : ctx.rc3.cert.n = 2 ^ ctx.logDom3 := hctx.nEq 3
          have h2 : ctx.logDom3 = ctx.logLeaves3 + 3 := hctx.domEq 3
          rw [h1, h2, pow_add]; push_cast; ring
        rw [hn3]
        have hpos : (0 : ℝ) < ((2 ^ ctx.logLeaves3 : ℕ) : ℝ) :=
          Nat.cast_pos.mpr (Nat.two_pow_pos _)
        rw [div_le_div_iff₀ hpos (by positivity)]
        have hB8r : (8 : ℝ) * ((r25BadQuerySet ctx D r24).card : ℝ) ≤
            (ctx.rc3.cert.thrHi : ℝ) := by exact_mod_cast hB8
        nlinarith
      have hqpow : (1 / (2 : ℝ) ^ ctx.rc3.qpow) *
          (((r25BadQuerySet ctx D r24).card : ℝ) / ((2 ^ ctx.logLeaves3 : ℕ) : ℝ)) ^
            ctx.rc3.numQueries ≤ (3 / 4 : ℝ) / (2 : ℝ) ^ 261 := by
        have hpow := pow_le_pow_left₀ (by positivity) hratio ctx.rc3.numQueries
        have h1pow : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ ctx.rc3.qpow :=
          div_nonneg zero_le_one (pow_nonneg (by norm_num) _)
        calc (1 / (2 : ℝ) ^ ctx.rc3.qpow) *
              (((r25BadQuerySet ctx D r24).card : ℝ) / ((2 ^ ctx.logLeaves3 : ℕ) : ℝ)) ^
                ctx.rc3.numQueries
            ≤ (1 / (2 : ℝ) ^ ctx.rc3.qpow) *
                ((ctx.rc3.cert.thrHi : ℝ) / (ctx.rc3.cert.n : ℝ)) ^ ctx.rc3.numQueries :=
              mul_le_mul_of_nonneg_left hpow h1pow
          _ = ((ctx.rc3.cert.thrHi : ℝ) / (ctx.rc3.cert.n : ℝ)) ^ ctx.rc3.numQueries /
                (2 : ℝ) ^ ctx.rc3.qpow := by rw [one_div, inv_mul_eq_div]
          _ ≤ (3 / 4 : ℝ) / (2 : ℝ) ^ 261 := ctx.rc3.query_err_le_261 (hctx.rcOk 3)
      have h2pow : ((2 ^ ctx.logLeaves3 : ℕ) : ℝ) = (2 : ℝ) ^ ctx.logLeaves3 := by push_cast; rfl
      rw [h2pow] at hqpow
      rw [zero_add]
      have h12 :
          (1 / (2 : ℝ) ^ ctx.rc3.qpow) *
            (((r25BadQuerySet ctx D r24).card : ℝ) / (2 : ℝ) ^ ctx.logLeaves3) ^ ctx.rc3.numQueries +
            5 / (2 : ℝ) ^ 384 ≤
          (3 / 4 : ℝ) / (2 : ℝ) ^ 261 + 5 / (2 : ℝ) ^ 384 := by
        generalize (2 : ℝ) ^ 261 = A at hqpow ⊢; generalize (2 : ℝ) ^ 384 = B
        linarith
      exact h12.trans err_three_quarters_plus_xof5

private theorem fractionLE_whirTermBadAt {ctx : WhirQromCtx}
    (D : WhirQromX → Option WhirQromY) (j : ℕ) (stPrev : Digest64) (pend : ByteArray) :
    FractionLE (fun y : WhirQromY => whirTermBadAt ctx D j stPrev pend y)
      ((15 / 16 : ℝ) / (2 : ℝ) ^ 261) := by
  by_cases hex : ∃ (hj : j < ctx.fln) (dSc : Digest64) (tsPrev : TermScState (ctx.fln - j))
      (c0 c2 : GoldilocksExt5),
      decodeDigest64 pend = some dSc ∧ dbTermState ctx D j stPrev = some tsPrev ∧
      dbPreimageSc D dSc = some (c0, c2)
  · obtain ⟨hj, dSc, tsPrev, c0, c2, hd0, hts, hs⟩ := hex
    let ts := castTermScState (by omega : ctx.fln - j = (ctx.fln - (j + 1)) + 1) tsPrev
    have hsc := fractionLE_termScStepBad (0 : Fp5Model[X]) (fun _ => ts.poly) ts.wt
      ts.claim (GoldilocksExt5.toModel c0) (GoldilocksExt5.toModel c2)
    refine ((fractionLE_whirQromY_abs_ext5 hsc).mono_left fun y hy => ?_).mono_right
      err_three_quarters_plus_xof5
    rcases hy with ⟨_, dSc', tsPrev', c0', c2', hd', hts', hs', hhit⟩
    have hde : dSc' = dSc := Option.some.inj (hd'.symm.trans hd0); subst hde
    have htse : tsPrev' = tsPrev := Option.some.inj (hts'.symm.trans hts); subst htse
    rcases Prod.mk.inj (Option.some.inj (hs'.symm.trans hs)) with ⟨rfl, rfl⟩
    exact (xofHit1_iff_match _ _).mp hhit
  · exact fractionLE_false_whir.mono_left fun y ⟨hj, dSc, tsPrev, c0, c2, hd0, hts, hs, _⟩ =>
      hex ⟨hj, dSc, tsPrev, c0, c2, hd0, hts, hs⟩

private theorem fractionLE_whirPowBadAt {ctx : WhirQromCtx} (hctx : ctx.OK)
    (D : WhirQromX → Option WhirQromY) (stPrev : Digest64) :
    FractionLE (fun y : WhirQromY => whirPowBadAt ctx D stPrev y)
      ((15 / 16 : ℝ) / (2 : ℝ) ^ 261) := by
  rcases Option.eq_none_or_eq_some (dbAbsorbInfo D stPrev) with hnone | ⟨info, hinfo⟩
  · exact fractionLE_false_whir.mono_left fun y ⟨i', hi', _⟩ => by rw [hnone] at hi'; cases hi'
  · by_cases h7 : info.1 = 7
    · exact (fractionLE_whirPow0BadAt hctx D stPrev).mono_left fun y ⟨i', hi', hbr⟩ => by
        have := Option.some.inj (hi'.symm.trans hinfo); subst this
        rcases hbr with ⟨_, h⟩ | ⟨hc, _⟩ | ⟨hc, _⟩ | ⟨hc, _⟩
        · exact h
        · rw [h7] at hc; cases hc
        · rw [h7] at hc; cases hc
        · rw [h7] at hc; cases hc
    · by_cases h13 : info.1 = 13
      · exact (fractionLE_whirInterPowBadAt hctx 1 2 (dbR8Entry ctx) 8 D stPrev).mono_left
          fun y ⟨i', hi', hbr⟩ => by
            have := Option.some.inj (hi'.symm.trans hinfo); subst this
            rcases hbr with ⟨hc, _⟩ | ⟨_, h⟩ | ⟨hc, _⟩ | ⟨hc, _⟩
            · rw [h13] at hc; cases hc
            · exact h
            · rw [h13] at hc; cases hc
            · rw [h13] at hc; cases hc
      · by_cases h19 : info.1 = 19
        · exact (fractionLE_whirInterPowBadAt hctx 2 3 (dbR14Entry ctx) 14 D stPrev).mono_left
            fun y ⟨i', hi', hbr⟩ => by
              have := Option.some.inj (hi'.symm.trans hinfo); subst this
              rcases hbr with ⟨hc, _⟩ | ⟨hc, _⟩ | ⟨_, h⟩ | ⟨hc, _⟩
              · rw [h19] at hc; cases hc
              · rw [h19] at hc; cases hc
              · exact h
              · rw [h19] at hc; cases hc
        · by_cases h24 : info.1 = 24
          · exact (fractionLE_whirPow3BadAt hctx D stPrev).mono_left fun y ⟨i', hi', hbr⟩ => by
              have := Option.some.inj (hi'.symm.trans hinfo); subst this
              rcases hbr with ⟨hc, _⟩ | ⟨hc, _⟩ | ⟨hc, _⟩ | ⟨_, h⟩
              · rw [h24] at hc; cases hc
              · rw [h24] at hc; cases hc
              · rw [h24] at hc; cases hc
              · exact h
          · exact fractionLE_false_whir.mono_left fun y ⟨i', hi', hbr⟩ => by
              have := Option.some.inj (hi'.symm.trans hinfo); subst this
              rcases hbr with ⟨hc, _⟩ | ⟨hc, _⟩ | ⟨hc, _⟩ | ⟨hc, _⟩
              · exact h7 hc
              · exact h13 hc
              · exact h19 hc
              · exact h24 hc

private theorem fractionLE_whirAbsorbBadAt {ctx : WhirQromCtx} (hctx : ctx.OK)
    (D : WhirQromX → Option WhirQromY) (r : UInt64) (stPrev : Digest64) (pend : ByteArray) :
    FractionLE (fun y : WhirQromY => whirAbsorbBadAt ctx D r stPrev pend y)
      ((15 / 16 : ℝ) / (2 : ℝ) ^ 261) := by
  have hkill : ∀ {P : Prop}, (r = 1 → False) → (r = 2 → False) → (r = 3 → False) →
      (r = 4 → False) → (r = 5 → False) → (r = 6 → False) → (r = 9 → False) →
      (r = 10 → False) → (r = 11 → False) → (r = 12 → False) → (r = 15 → False) →
      (r = 16 → False) → (r = 17 → False) → (r = 18 → False) → (r = 21 → False) →
      (r = 22 → False) → (r = 23 → False) → (26 ≤ r.toNat ∧ r.toNat < 26 + ctx.fln → False) →
      ∀ y, whirAbsorbBadAt ctx D r stPrev pend y → P := by
    intro P h1 h2 h3 h4 h5 h6 h9 h10 h11 h12 h15 h16 h17 h18 h21 h22 h23 ht y hy
    rcases hy with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ |
      ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, h', _⟩
    · exact (h1 h).elim
    · exact (h2 h).elim
    · exact (h3 h).elim
    · exact (h4 h).elim
    · exact (h5 h).elim
    · exact (h6 h).elim
    · exact (h9 h).elim
    · exact (h10 h).elim
    · exact (h11 h).elim
    · exact (h12 h).elim
    · exact (h15 h).elim
    · exact (h16 h).elim
    · exact (h17 h).elim
    · exact (h18 h).elim
    · exact (h21 h).elim
    · exact (h22 h).elim
    · exact (h23 h).elim
    · exact (ht ⟨h, h'⟩).elim
  by_cases h1 : r = 1
  · exact (fractionLE_whirR1BadAt hctx D pend).mono_left fun y hy => by
      subst h1; rcases hy with ⟨_, h⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _, _⟩
      all_goals first | exact h | exact absurd c (by decide)
  by_cases h2 : r = 2
  · exact (fractionLE_whirR2BadAt hctx D stPrev pend).mono_left fun y hy => by
      subst h2; rcases hy with ⟨c, _⟩ | ⟨_, h⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _, _⟩
      all_goals first | exact h | exact absurd c (by decide)
  by_cases h3 : r = 3
  · exact (fractionLE_whirR3BadAt hctx D stPrev pend).mono_left fun y hy => by
      subst h3; rcases hy with ⟨c, _⟩ | ⟨c, _⟩ | ⟨_, h⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _, _⟩
      all_goals first | exact h | exact absurd c (by decide)
  by_cases h4 : r = 4
  · exact (fractionLE_whirR4BadAt hctx D stPrev pend).mono_left fun y hy => by
      subst h4; rcases hy with ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨_, h⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _, _⟩
      all_goals first | exact h | exact absurd c (by decide)
  by_cases h5 : r = 5
  · exact (fractionLE_whirR5BadAt hctx D stPrev pend).mono_left fun y hy => by
      subst h5; rcases hy with ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨_, h⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _, _⟩
      all_goals first | exact h | exact absurd c (by decide)
  by_cases h6 : r = 6
  · exact (fractionLE_whirR6BadAt hctx D pend).mono_left fun y hy => by
      subst h6; rcases hy with ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨_, h⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _, _⟩
      all_goals first | exact h | exact absurd c (by decide)
  by_cases h9 : r = 9
  · exact (fractionLE_whirInterSc1BadAt hctx 1 (dbR8Entry ctx) D stPrev pend).mono_left fun y hy => by
      subst h9; rcases hy with ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨_, h⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _, _⟩
      all_goals first | exact h | exact absurd c (by decide)
  by_cases h10 : r = 10
  · exact (fractionLE_whirInterSc2BadAt hctx 1 (dbR8Entry ctx) 8 D stPrev pend).mono_left fun y hy => by
      subst h10; rcases hy with ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨_, h⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _, _⟩
      all_goals first | exact h | exact absurd c (by decide)
  by_cases h11 : r = 11
  · exact (fractionLE_whirInterSc3BadAt hctx 1 (dbR8Entry ctx) 8 D stPrev pend).mono_left fun y hy => by
      subst h11; rcases hy with ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨_, h⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _, _⟩
      all_goals first | exact h | exact absurd c (by decide)
  by_cases h12 : r = 12
  · exact (fractionLE_whirInterOodBadAt hctx 2 D pend).mono_left fun y hy => by
      subst h12; rcases hy with ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨_, h⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _, _⟩
      all_goals first | exact h | exact absurd c (by decide)
  by_cases h15 : r = 15
  · exact (fractionLE_whirInterSc1BadAt hctx 2 (dbR14Entry ctx) D stPrev pend).mono_left fun y hy => by
      subst h15; rcases hy with ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨_, h⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _, _⟩
      all_goals first | exact h | exact absurd c (by decide)
  by_cases h16 : r = 16
  · exact (fractionLE_whirInterSc2BadAt hctx 2 (dbR14Entry ctx) 14 D stPrev pend).mono_left fun y hy => by
      subst h16; rcases hy with ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨_, h⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _, _⟩
      all_goals first | exact h | exact absurd c (by decide)
  by_cases h17 : r = 17
  · exact (fractionLE_whirInterSc3BadAt hctx 2 (dbR14Entry ctx) 14 D stPrev pend).mono_left fun y hy => by
      subst h17; rcases hy with ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨_, h⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _, _⟩
      all_goals first | exact h | exact absurd c (by decide)
  by_cases h18 : r = 18
  · exact (fractionLE_whirInterOodBadAt hctx 3 D pend).mono_left fun y hy => by
      subst h18; rcases hy with ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨_, h⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _, _⟩
      all_goals first | exact h | exact absurd c (by decide)
  by_cases h21 : r = 21
  · exact (fractionLE_whirInterSc1BadAt hctx 3 (dbR20Entry ctx) D stPrev pend).mono_left fun y hy => by
      subst h21; rcases hy with ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨_, h⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _, _⟩
      all_goals first | exact h | exact absurd c (by decide)
  by_cases h22 : r = 22
  · exact (fractionLE_whirInterSc2BadAt hctx 3 (dbR20Entry ctx) 20 D stPrev pend).mono_left fun y hy => by
      subst h22; rcases hy with ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨_, h⟩ | ⟨c, _⟩ | ⟨c, _, _⟩
      all_goals first | exact h | exact absurd c (by decide)
  by_cases h23 : r = 23
  · exact (fractionLE_whirInterSc3BadAt hctx 3 (dbR20Entry ctx) 20 D stPrev pend).mono_left fun y hy => by
      subst h23; rcases hy with ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨_, h⟩ | ⟨c, _, _⟩
      all_goals first | exact h | exact absurd c (by decide)
  by_cases ht : 26 ≤ r.toNat ∧ r.toNat < 26 + ctx.fln
  · exact (fractionLE_whirTermBadAt D (r.toNat - 26) stPrev pend).mono_left fun y hy => by
      rcases hy with ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨_, _, h⟩
      all_goals first | exact h | (subst c; exact absurd ht.1 (by decide))
  · exact fractionLE_false_whir.mono_left (hkill h1 h2 h3 h4 h5 h6 h9 h10 h11 h12 h15 h16 h17 h18 h21 h22 h23 ht)

/-- **Per-Key `FractionLE` Bound (`≤ (15 / 16) / 2 ^ 261`) for EVERY `(D, x)` across ALL
4 WHIR rounds `0..3` and Terminal Sumcheck!** -/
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
      · exact (fractionLE_whirAbsorbBadAt hctx D r stPrev pend).mono_left fun y h => by
          rcases h with ⟨bb', r', st', p', hx, hd', hbad⟩ | ⟨_, _, _, hx, _⟩
          · injection hx with _ hbb; subst hbb
            have heq := Option.some.inj (hd'.symm.trans hd)
            simp only [Prod.mk.injEq] at heq
            obtain ⟨rfl, rfl, rfl⟩ := heq; exact hbad
          · injection hx with hdom; cases hdom
    · by_cases hPow : dom = .whirPow
      · subst hPow
        rcases Option.eq_none_or_eq_some (decodePowMsg bb.toByteArray) with hd | ⟨⟨nonce, stPrev⟩, hd⟩
        · exact fractionLE_false_whir.mono_left fun y h => by
            rcases h with ⟨_, _, _, _, hx, _⟩ | ⟨bb', _, _, hx, hd', _⟩
            · injection hx with hdom; cases hdom
            · injection hx with _ hbb; subst hbb; rw [hd] at hd'; cases hd'
        · exact (fractionLE_whirPowBadAt hctx D stPrev).mono_left fun y h => by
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
      ((7 * (k + 1) : ℕ) : ℝ) / (Fintype.card Digest64 : ℝ)
  let ε_leave : ℕ → ℝ := fun k =>
    ((7 * (k + 1) : ℕ) : ℝ) / (Fintype.card Digest64 : ℝ)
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
    have hexcl_card : excl.card ≤ 7 * (k + 1) := by
      have h1 : excl.card ≤ (dbTouchedDigests D).card + (keyRefDigests x).card :=
        Finset.card_union_le (dbTouchedDigests D) (keyRefDigests x)
      have h2 := dbTouchedDigests_card_le D
      have h3 := keyRefDigests_card_le x
      omega
    have hA := fractionLE_whirKeyBadAt hctx D x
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
          exact (whirKeyBadAt_update_of_not_touched hNoCol hxNone huT huX).mp hk0'
        · rw [Function.update_of_ne hx0] at hx0'
          have huX0 : u 0 ∉ keyRefDigests x0 := fun hmem =>
            huT (mem_dbTouched_of_mentioned (mem_dbMentionedDigests (by rw [hx0']; rfl) hmem))
          exact absurd ((whirKeyBadAt_update_of_not_touched hNoCol hxNone huT huX0).mp hk0')
            (hNoKey x0 y0 hx0')
  have hEpsNonneg : (0 : ℝ) ≤ (15 / 16 : ℝ) / (2 : ℝ) ^ 261 :=
    div_nonneg (by norm_num) (pow_nonneg (by norm_num) _)
  have hBound := compressed_oracle_combined_bound (D_dig := Digest64) hV alg hO (WhirDbBad ctx)
    hEmpty (C1h := 16) (C2h := 200) (ε_rbr := (15 / 16 : ℝ) / (2 : ℝ) ^ 261)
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
      have hrew : 16 * (7 * ((k + 1 : ℕ) : ℝ) / (Fintype.card Digest64 : ℝ)) =
          112 * (((k + 1 : ℕ) : ℝ) / (Fintype.card Digest64 : ℝ)) := by ring
      have hrew2 : (200 : ℝ) * ((k + 1 : ℕ) : ℝ) / (Fintype.card Digest64 : ℝ) =
          200 * (((k + 1 : ℕ) : ℝ) / (Fintype.card Digest64 : ℝ)) := by ring
      rw [mul_add, hrew, hrew2]
      generalize (2 : ℝ) ^ 261 = A
      linarith)
    (fun k => by
      dsimp only [ε_leave]
      have hcast : ((7 * (k + 1) : ℕ) : ℝ) = 7 * ((k + 1 : ℕ) : ℝ) := by push_cast; rfl
      have h1 : (0 : ℝ) ≤ 16 * ((15 / 16 : ℝ) / (2 : ℝ) ^ 261) := mul_nonneg (by norm_num) hEpsNonneg
      have hkpos : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / (Fintype.card Digest64 : ℝ) :=
        div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      rw [hcast]
      have hrew : 20 * (7 * ((k + 1 : ℕ) : ℝ) / (Fintype.card Digest64 : ℝ)) =
          140 * (((k + 1 : ℕ) : ℝ) / (Fintype.card Digest64 : ℝ)) := by ring
      have hrew2 : (200 : ℝ) * ((k + 1 : ℕ) : ℝ) / (Fintype.card Digest64 : ℝ) =
          200 * (((k + 1 : ℕ) : ℝ) / (Fintype.card Digest64 : ℝ)) := by ring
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

/-- Generalized final-round residual state (`r = 6 * ctx.numRounds`). -/
structure FinalResStateGen (ctx : WhirQromGenCtx) where
  s3 : InterSc3State (ctx.mAt ((ctx.numRounds - 1) + 1))
  residual : Array GoldilocksExt5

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

noncomputable def whirR6BadAtGen (ctx : WhirQromGenCtx) (D : WhirQromX → Option WhirQromY)
    (pend : ByteArray) (y : WhirQromY) : Prop :=
  ∃ root1,
    decodeDigest64 pend = some root1 ∧
    let L₁ := dbRound1JohnsonList D ctx.pAct (ctx.rcAt 1) root1
    xofHit2 (xofWords fun i : Fin 24 => y i.succ)
      (fun z0 => ∃ P₁ ∈ L₁, ∃ P₂ ∈ L₁, P₁ ≠ P₂ ∧ P₁.eval z0 = P₂.eval z0)
      (fun _ _ => False)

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

private theorem whirR6BadAtGen_update {ctx : WhirQromGenCtx} {D : WhirQromX → Option WhirQromY}
    {xNew : WhirQromX} {u y : WhirQromY} {pend : ByteArray}
    (hNoCol : ¬ DbHasCollision whirObs D) (hxNone : D xNew = none) (huT : u 0 ∉ dbTouchedDigests D)
    (h1 : ∀ d0, decodeDigest64 pend = some d0 → u 0 ≠ d0) :
    whirR6BadAtGen ctx (Function.update D xNew (some u)) pend y ↔ whirR6BadAtGen ctx D pend y := by
  refine exists_congr fun root1 => and_congr_right fun hd => ?_
  rw [dbRound1JohnsonList_update_of_ne_root hNoCol hxNone huT (h1 root1 hd)]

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

private theorem whirInterSc1BadAtGen_update {ctx : WhirQromGenCtx} {k mOut : ℕ}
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

private theorem whirInterSc2BadAtGen_update {ctx : WhirQromGenCtx} {k mOut : ℕ}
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

private theorem whirInterSc3BadAtGen_update {ctx : WhirQromGenCtx} {k mOut : ℕ}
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

private theorem whirInterOodBadAtGen_update {ctx : WhirQromGenCtx} {kNext : ℕ}
    {D : WhirQromX → Option WhirQromY} {xNew : WhirQromX} {u y : WhirQromY} {pend : ByteArray}
    (hNoCol : ¬ DbHasCollision whirObs D) (hxNone : D xNew = none) (huT : u 0 ∉ dbTouchedDigests D)
    (h1 : ∀ d0, decodeDigest64 pend = some d0 → u 0 ≠ d0) :
    whirInterOodBadAtGen ctx kNext (Function.update D xNew (some u)) pend y ↔
      whirInterOodBadAtGen ctx kNext D pend y := by
  refine exists_congr fun nr => and_congr_right fun hd => ?_
  rw [dbRoundJohnsonList_update_of_ne_root hNoCol hxNone huT (h1 nr hd)]

private theorem whirInterPowBadAtGen_update {ctx : WhirQromGenCtx} {k kNext mOut : ℕ}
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

private theorem fractionLE_false_whir_259 :
    FractionLE (fun _ : WhirQromY => False) ((15 / 16 : ℝ) / (2 : ℝ) ^ 259) :=
  ⟨∅, by
    rw [Finset.card_empty, Nat.cast_zero]
    exact mul_nonneg (div_nonneg (by norm_num) (pow_nonneg (by norm_num) _)) (Nat.cast_nonneg _),
    fun _ h => h.elim⟩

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

private theorem fractionLE_whirR6BadAtGen {ctx : WhirQromGenCtx} (hctx : ctx.OK)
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

private theorem fractionLE_whirInterSc1BadAtGen {ctx : WhirQromGenCtx} (hctx : ctx.OK)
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

private theorem fractionLE_whirInterSc2BadAtGen {ctx : WhirQromGenCtx} (hctx : ctx.OK)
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

private theorem fractionLE_whirInterSc3BadAtGen {ctx : WhirQromGenCtx} (hctx : ctx.OK)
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

private theorem fractionLE_whirInterOodBadAtGen {ctx : WhirQromGenCtx} (hctx : ctx.OK)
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

private theorem fractionLE_whirInterPowBadAtGen {ctx : WhirQromGenCtx} (hctx : ctx.OK)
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

/-! ## 3. Causal Preimage Lookup, Algebraic & Transcript-Alignment Helpers -/

theorem dbAbsorbInfo_of_noCol {D : WhirQromX → Option WhirQromY}
    (hNoCol : ¬ DbHasCollision whirObs D)
    {r : UInt64} {stPrev : Digest64} {pend : ByteArray}
    {hsz : (absorbMsg r stPrev pend).size ≤ whirMaxHashBytes} {yAbs : WhirQromY}
    (hAbs : D (.hash .whirAbsorb (BoundedBytes.ofByteArray (absorbMsg r stPrev pend) hsz)) = some yAbs) :
    dbAbsorbInfo D (yAbs 0) = some (r, stPrev, pend, yAbs) := by
  unfold dbAbsorbInfo
  rw [dbPreimage_of_eq hNoCol hAbs, Option.bind_some]
  simp only [absorbKeyInfoOfOpt, beq_self_eq_true, ↓reduceIte,
    BoundedBytes.toByteArray_ofByteArray, decodeAbsorbMsg_absorbMsg, Option.bind_some, hAbs,
    Option.map_some]

theorem dbPowInfo_of_noCol {D : WhirQromX → Option WhirQromY}
    (hNoCol : ¬ DbHasCollision whirObs D) {nonce : UInt64} {stPrev : Digest64} {yPow : WhirQromY}
    (hPow : D (powKey nonce stPrev) = some yPow) :
    dbPowInfo D (yPow 0) = some (nonce, stPrev, yPow) := by
  unfold dbPowInfo
  rw [dbPreimage_of_eq hNoCol hPow, Option.bind_some]
  unfold powKey at hPow
  simp only [powKey, powKeyInfoOfOpt, beq_self_eq_true, ↓reduceIte,
    BoundedBytes.toByteArray_ofByteArray, decodePowMsg_powMsg, Option.bind_some, hPow,
    Option.map_some]

theorem sumcheckEvalDeg2_refines (claim c0 c2 α : GoldilocksExt5) :
    GoldilocksExt5.toModel (sumcheckEvalDeg2 c0 (sumcheckRecoverC1 claim c0 c2) c2 α) =
      (proverScPoly (GoldilocksExt5.toModel claim) (GoldilocksExt5.toModel c0)
        (GoldilocksExt5.toModel c2)).eval (GoldilocksExt5.toModel α) := by
  unfold sumcheckEvalDeg2 sumcheckRecoverC1
  change GoldilocksExt5.toModel (c0 + α * ((((claim - c0) - c0) - c2) + α * c2)) = _
  rw [GoldilocksExt5.toModel_add, GoldilocksExt5.toModel_mul, GoldilocksExt5.toModel_add,
    GoldilocksExt5.toModel_sub, GoldilocksExt5.toModel_sub, GoldilocksExt5.toModel_sub,
    GoldilocksExt5.toModel_mul, proverScPoly_eval]
  ring

theorem poly_eq_of_agree_on_finset {d : ℕ} {P Q : Fp5Model[X]} {B : Finset Fp5Model}
    (hP : P.degree < d) (hQ : Q.degree < d) (hB : d ≤ B.card)
    (hag : ∀ x ∈ B, P.eval x = Q.eval x) : P = Q := by
  by_contra hne
  have hsub : P - Q ≠ 0 := sub_ne_zero.mpr hne
  have hdeg : (P - Q).natDegree < d := by
    have hd : (P - Q).degree < d := (Polynomial.degree_sub_le P Q).trans_lt (max_lt hP hQ)
    rw [Polynomial.degree_eq_natDegree hsub] at hd
    exact_mod_cast hd
  have hroots : B ⊆ (P - Q).roots.toFinset := fun x hx => by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hsub, Polynomial.IsRoot.def,
      Polynomial.eval_sub, hag x hx, sub_self]
  have hle : B.card ≤ (P - Q).natDegree :=
    (Finset.card_le_card hroots).trans
      ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _))
  omega

theorem polyTable_linear_comb {m n : ℕ} (cs : Fin n → Fp5Model)
    (vs : Fin n → Fp5Model[X]) :
    Multilinear.mleEval (polyTable m (∑ k : Fin n, Polynomial.C (cs k) * vs k)) =
      fun pt => ∑ k : Fin n, cs k * Multilinear.mleEval (polyTable m (vs k)) pt := by
  funext pt
  unfold Multilinear.mleEval polyTable
  have hcoeff : ∀ b : Fin m → Bool,
      (∑ k : Fin n, Polynomial.C (cs k) * vs k).coeff (natOfBits b) =
        ∑ k : Fin n, cs k * (vs k).coeff (natOfBits b) := fun b => by
    rw [finsetSum_coeff]
    refine Finset.sum_congr rfl fun k _ => Polynomial.coeff_C_mul _
  simp_rw [hcoeff, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun b _ => by ring

theorem polyOfArrayExt5_degree_lt (arr : Array GoldilocksExt5) :
    (polyOfArrayExt5 arr).degree < (arr.size : ℕ) := by
  unfold polyOfArrayExt5
  refine (Polynomial.degree_sum_le Finset.univ _).trans_lt ?_
  rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
  intro i _
  exact (Polynomial.degree_C_mul_X_pow_le i.val _).trans_lt (WithBot.coe_lt_coe.mpr i.isLt)

theorem mleEval_polyTable_cast_zk {m0 m1 : ℕ} (h : m0 = m1 + 1)
    (P : Fp5Model[X]) (arr : Array GoldilocksExt5) :
    Multilinear.mleEval (polyTable (m1 + 1) P)
      (fun i : Fin (m1 + 1) => if i.val < m1 then GoldilocksExt5.toModel arr[i.val]! else 0) =
    Multilinear.mleEval (polyTable m0 P)
      (fun i : Fin m0 => if i.val < m1 then GoldilocksExt5.toModel arr[i.val]! else 0) := by
  subst h; rfl

theorem zkShift_sum_eq (f : Fin 20 → Fp5Model) (g γ ρ : Fp5Model) :
    (∑ c : Fin 20, γ ^ c.val * (if c.val = 0 then f 0 + ρ * g else f c)) =
    (∑ c : Fin 20, γ ^ c.val * f c) + ρ * g := by
  have h1 : (∑ c : Fin 20, γ ^ c.val * (if c.val = 0 then f 0 + ρ * g else f c)) =
      (f 0 + ρ * g) + ∑ i : Fin 19, γ ^ i.succ.val * f i.succ := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, ↓reduceIte, pow_zero, one_mul]
    exact congrArg ((f 0 + ρ * g) + ·) (Finset.sum_congr rfl fun i _ => by
      simp only [Fin.val_succ, Nat.succ_ne_zero, ↓reduceIte])
  have h2 : (∑ c : Fin 20, γ ^ c.val * f c) =
      f 0 + ∑ i : Fin 19, γ ^ i.succ.val * f i.succ := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, one_mul]
  rw [h1, h2, add_right_comm]

theorem degree_C_mul_lt {d : ℕ} {a : Fp5Model} {P : Fp5Model[X]} (hP : P.degree < d) :
    (Polynomial.C a * P).degree < d := by
  by_cases ha : a = 0
  · simp [ha]
  · rw [Polynomial.degree_C_mul ha]; exact hP

theorem d0_le_thrLo {ctx : WhirQromCtx} (hctx : ctx.OK) :
    ctx.rc0.cert.d ≤ ctx.rc0.cert.thrLo := by
  have h1 := hctx.step0Ok.1.1.D_lt
  have h3 : 1 ≤ 2 ^ ctx.rc0.cert.κ := Nat.one_le_two_pow
  unfold WhirMCA.WhirCert.D at h1
  unfold WhirMCA.WhirCert.d
  omega

theorem zkSaltBytes_eq_zero_of_transparent {p : WhirParams}
    (hsh : p.shapeValid = true) (hm : p.mode = .transparent) :
    p.zkSaltBytes = 0 := by
  unfold WhirParams.shapeValid at hsh
  simp only [hm, Bool.and_eq_true, beq_iff_eq] at hsh
  exact hsh.2

theorem shapeValid_zkSaltBytes_le_qrom {ctx : WhirQromCtx} (hctx : ctx.OK) :
    ctx.pAct.zkSaltBytes ≤ 64 := by
  have hs := hctx.shapeOk
  unfold WhirParams.shapeValid at hs
  simp only [Bool.and_eq_true] at hs
  have htail := hs.2
  unfold WhirQromCtx.pAct
  cases hm : ctx.p.mode
  · rw [hm] at htail; dsimp only at htail ⊢; simp only [beq_iff_eq] at htail; omega
  · rw [hm] at htail; dsimp only at htail ⊢; simp only [Bool.and_eq_true, beq_iff_eq] at htail
    change ctx.p.zkSaltBytes ≤ 64; omega

theorem forIn_list_option_push_size {α γ : Type}
    (sz : γ → ℕ) (f : α → γ → Option (ForInStep γ))
    (hf : ∀ a g s, f a g = some s → ∃ g', s = .yield g' ∧ sz g' = sz g + 1) :
    ∀ (xs : List α) (g res : γ), forIn xs g f = some res → sz res = sz g + xs.length
  | [], g, res, h => by simp at h; subst h; simp
  | a :: tl, g, res, h => by
    simp only [List.forIn_cons] at h
    rcases Option.bind_eq_some_iff.mp h with ⟨s, hs, hcont⟩
    obtain ⟨g', rfl, hsz⟩ := hf a g s hs
    have htl := forIn_list_option_push_size sz f hf tl g' res hcont
    simp [List.length_cons, hsz, htl]; omega

theorem decodeBaseColsLeaf_size {payload : ByteArray} {numCols leafLen : ℕ}
    {cols : Array (Array Goldilocks)}
    (hdec : decodeBaseColsLeaf payload numCols leafLen = some cols) :
    cols.size = numCols := by
  unfold decodeBaseColsLeaf at hdec
  split_ifs at hdec with hne
  dsimp only at hdec
  rw [range_zero_forIn_eq_list] at hdec
  rcases Option.bind_eq_some_iff.mp hdec with ⟨res, hloop, hret⟩
  injection hret with hcols
  have hsz := forIn_list_option_push_size
    (fun st : Array (Array Goldilocks) × ℕ => st.1.size) _
    (fun _ st s hs => by
      rcases Option.bind_eq_some_iff.mp hs with ⟨inner, _, hret2⟩
      injection hret2 with hsEq
      refine ⟨(st.1.push inner.2, inner.1), hsEq.symm, by simp [Array.size_push]⟩)
    (List.range numCols) (Array.mkEmpty numCols, 0) res hloop
  rw [← hcols, hsz]; simp

theorem xofHit1_not_elim {ws : Fin 192 → UInt64} {P : Fp5Model → Prop}
    (h : ¬ xofHit1 ws P) :
    ∃ p x, xofScanExt5 ws 0 = some (p, x) ∧ ¬ P (GoldilocksExt5.toModel x) := by
  cases hsc : xofScanExt5 ws 0 with
  | none => exact False.elim (h (Or.inl hsc))
  | some px => exact ⟨px.1, px.2, rfl, fun hp => h (Or.inr ⟨px.1, px.2, hsc, hp⟩)⟩

theorem xofHitAt_not_elim {ws : Fin 192 → UInt64} {pos : ℕ} {P : Fp5Model → Prop}
    (h : ¬ xofHitAt ws pos P) :
    ∃ p x, xofScanExt5 ws pos = some (p, x) ∧ ¬ P (GoldilocksExt5.toModel x) := by
  cases hsc : xofScanExt5 ws pos with
  | none => exact False.elim (h (Or.inl hsc))
  | some px => exact ⟨px.1, px.2, rfl, fun hp => h (Or.inr ⟨px.1, px.2, hsc, hp⟩)⟩

theorem xofHit2_not_elim {ws : Fin 192 → UInt64} {P1 : Fp5Model → Prop}
    {P2 : Fp5Model → Fp5Model → Prop} (h : ¬ xofHit2 ws P1 P2) :
    ∃ p1 x1 p2 x2,
      xofScanExt5 ws 0 = some (p1, x1) ∧
      xofScanExt5 ws p1 = some (p2, x2) ∧
      xofScanTwoExt5 ws 0 = some (p2, x1, x2) ∧
      ¬ P1 (GoldilocksExt5.toModel x1) ∧
      ¬ P2 (GoldilocksExt5.toModel x1) (GoldilocksExt5.toModel x2) := by
  cases hsc : xofScanTwoExt5 ws 0 with
  | none => exact False.elim (h (Or.inl hsc))
  | some r =>
    rcases r with ⟨p2, x1, x2⟩
    have hscU := hsc
    unfold xofScanTwoExt5 at hscU
    rcases Option.bind_eq_some_iff.mp hscU with ⟨⟨p1, a1⟩, ha1, hb1⟩
    rcases Option.bind_eq_some_iff.mp hb1 with ⟨⟨p2', a2⟩, ha2, hret⟩
    injection hret with hEq; simp only [Prod.mk.injEq] at hEq
    obtain ⟨rfl, rfl, rfl⟩ := hEq
    exact ⟨p1, a1, p2', a2, ha1, ha2, rfl,
      fun h1 => h (Or.inr ⟨p2', a1, a2, hsc, Or.inl h1⟩),
      fun h2 => h (Or.inr ⟨p2', a1, a2, hsc, Or.inr h2⟩)⟩

theorem xofScanThreeExt5_of_ne_none {ws : Fin 192 → UInt64}
    (hne : xofScanThreeExt5 ws 0 ≠ none) :
    ∃ p1 x1 p2 x2 p3 x3,
      xofScanExt5 ws 0 = some (p1, x1) ∧
      xofScanExt5 ws p1 = some (p2, x2) ∧
      xofScanExt5 ws p2 = some (p3, x3) ∧
      xofScanThreeExt5 ws 0 = some (p3, x1, x2, x3) := by
  cases hsc : xofScanThreeExt5 ws 0 with
  | none => exact False.elim (hne hsc)
  | some r =>
    rcases r with ⟨p3, x1, x2, x3⟩
    have hscU := hsc
    unfold xofScanThreeExt5 at hscU
    rcases Option.bind_eq_some_iff.mp hscU with ⟨⟨p1, a1⟩, ha1, hb1⟩
    rcases Option.bind_eq_some_iff.mp hb1 with ⟨⟨p2, a2⟩, ha2, hb2⟩
    rcases Option.bind_eq_some_iff.mp hb2 with ⟨⟨p3', a3⟩, ha3, hret⟩
    injection hret with hEq; simp only [Prod.mk.injEq] at hEq
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hEq
    exact ⟨p1, a1, p2, a2, p3', a3, ha1, ha2, ha3, rfl⟩

theorem xofScanFourExt5_of_ne_none {ws : Fin 192 → UInt64}
    (hne : xofScanFourExt5 ws 0 ≠ none) :
    ∃ p1 x1 p2 x2 p3 x3 p4 x4,
      xofScanExt5 ws 0 = some (p1, x1) ∧
      xofScanExt5 ws p1 = some (p2, x2) ∧
      xofScanExt5 ws p2 = some (p3, x3) ∧
      xofScanExt5 ws p3 = some (p4, x4) ∧
      xofScanTwoExt5 ws 0 = some (p2, x1, x2) ∧
      xofScanFourExt5 ws 0 = some (p4, x1, x2, x3, x4) := by
  cases hsc : xofScanFourExt5 ws 0 with
  | none => exact False.elim (hne hsc)
  | some r =>
    rcases r with ⟨p4, x1, x2, x3, x4⟩
    have hscU := hsc
    unfold xofScanFourExt5 at hscU
    rcases Option.bind_eq_some_iff.mp hscU with ⟨⟨p1, a1⟩, ha1, hb1⟩
    rcases Option.bind_eq_some_iff.mp hb1 with ⟨⟨p2, a2⟩, ha2, hb2⟩
    rcases Option.bind_eq_some_iff.mp hb2 with ⟨⟨p3, a3⟩, ha3, hb3⟩
    rcases Option.bind_eq_some_iff.mp hb3 with ⟨⟨p4', a4⟩, ha4, hret⟩
    injection hret with hEq; simp only [Prod.mk.injEq] at hEq
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hEq
    have h2 : xofScanTwoExt5 ws 0 = some (p2, a1, a2) := by
      dsimp only [xofScanTwoExt5]; rw [ha1]
      dsimp only [Option.bind_eq_bind, Option.bind_some]; rw [ha2]; rfl
    exact ⟨p1, a1, p2, a2, p3, a3, p4', a4, ha1, ha2, ha3, ha4, h2, rfl⟩

theorem powDigestWith_unp {H : WhirHashOracle} {t3 tPow : V7Challenger}
    {nonce : Goldilocks} {dPow st7 d : Digest64}
    (hpowDig : powDigestWith H t3 nonce = (tPow, dPow))
    (hst : (chFlushWith H t3).state = st7)
    (hd : H.hashBytes .whirPow (powMsg nonce.val st7) = d) :
    tPow = chFlushWith H t3 ∧ dPow = d := by
  unfold powDigestWith at hpowDig
  rcases Prod.mk.inj hpowDig with ⟨h1, h2⟩
  refine ⟨h1.symm, ?_⟩
  rw [← h2, hst]; exact hd

/-! ### Causal DB Lookup Constructors (`dbR1OfSt`..`dbR8Entry`, `dbInter*`, `dbR24`, `dbTermState`) -/

theorem dbR1OfSt_eq_trans {ctx : WhirQromCtx} {D : WhirQromX → Option WhirQromY}
    (hmode : ctx.p.mode = .transparent)
    {st0 root0 st1 : Digest64} {y1 : WhirQromY} {p1 : ℕ} {γ z0 z1 : GoldilocksExt5}
    (hA : dbAbsorbInfo D st1 = some (1, st0, digest64Bytes root0, y1))
    (hsc : xofScanThreeExt5 (xofWords fun i : Fin 24 => y1 i.succ) 0 = some (p1, γ, z0, z1)) :
    dbR1OfSt ctx D st1 = some ⟨root0, none, none, γ, z0, z1⟩ := by
  unfold dbR1OfSt; rw [hA, Option.bind_some]; dsimp only
  rw [ite_eq_left (beq_self_eq_true (1 : UInt64)), hmode]; dsimp only
  rw [decodeDigest64_digest64Bytes, Option.bind_some, hsc]; rfl

theorem dbR1OfSt_eq_zk {ctx : WhirQromCtx} {D : WhirQromX → Option WhirQromY}
    (hmode : ctx.p.mode = .zk)
    {st0 root0 dM st1 : Digest64} {y1 : WhirQromY} {p1 : ℕ} {mt ρ γ z0 z1 : GoldilocksExt5}
    (hA : dbAbsorbInfo D st1 = some (1, st0, digest64PairBytes root0 dM, y1))
    (hmt : dbPreimageExt5 D .whirSumcheck dM = some mt)
    (hsc : xofScanFourExt5 (xofWords fun i : Fin 24 => y1 i.succ) 0 = some (p1, ρ, γ, z0, z1)) :
    dbR1OfSt ctx D st1 = some ⟨root0, some mt, some ρ, γ, z0, z1⟩ := by
  unfold dbR1OfSt; rw [hA, Option.bind_some]; dsimp only
  rw [ite_eq_left (beq_self_eq_true (1 : UInt64)), hmode]; dsimp only
  rw [decodeDigest64Pair_eq, Option.bind_some, hmt, Option.bind_some, hsc]; rfl

theorem dbR2OfSt_eq {ctx : WhirQromCtx} {D : WhirQromX → Option WhirQromY}
    {st1 d0 d1 st2 : Digest64} {r1 : R1State} {v0 v1 comb : GoldilocksExt5} {y2 : WhirQromY} {p2 : ℕ}
    (hA : dbAbsorbInfo D st2 = some (2, st1, digest64PairBytes d0 d1, y2))
    (hr1 : dbR1OfSt ctx D st1 = some r1)
    (hv0 : dbPreimageExt5 D .whirOod d0 = some v0)
    (hv1 : dbPreimageExt5 D .whirOod d1 = some v1)
    (hsc : xofScanExt5 (xofWords fun i : Fin 24 => y2 i.succ) 0 = some (p2, comb)) :
    dbR2OfSt ctx D st2 = some ⟨r1, v0, v1, comb⟩ := by
  unfold dbR2OfSt; rw [hA, Option.bind_some]; dsimp only
  rw [ite_eq_left (beq_self_eq_true (2 : UInt64)), decodeDigest64Pair_eq, Option.bind_some,
    hr1, Option.bind_some, hv0, Option.bind_some, hv1, Option.bind_some, hsc]; rfl

theorem dbR3OfSt_eq {ctx : WhirQromCtx} {D : WhirQromX → Option WhirQromY}
    {st2 dSc st3 : Digest64} {r2 : R2State} {c0 c2 α0 : GoldilocksExt5} {y3 : WhirQromY} {p3 : ℕ}
    (hA : dbAbsorbInfo D st3 = some (3, st2, digest64Bytes dSc, y3))
    (hr2 : dbR2OfSt ctx D st2 = some r2)
    (hSc : dbPreimageSc D dSc = some (c0, c2))
    (hsc : xofScanExt5 (xofWords fun i : Fin 24 => y3 i.succ) 0 = some (p3, α0)) :
    dbR3OfSt ctx D st3 = some ⟨r2, c0, c2, α0⟩ := by
  unfold dbR3OfSt; rw [hA, Option.bind_some]; dsimp only
  rw [ite_eq_left (beq_self_eq_true (3 : UInt64)), decodeDigest64_digest64Bytes, Option.bind_some,
    hr2, Option.bind_some, hSc, Option.bind_some, hsc]; rfl

theorem dbR4OfSt_eq {ctx : WhirQromCtx} {D : WhirQromX → Option WhirQromY}
    {st3 dSc st4 : Digest64} {r3 : R3State} {c0 c2 α1 : GoldilocksExt5} {y4 : WhirQromY} {p4 : ℕ}
    (hA : dbAbsorbInfo D st4 = some (4, st3, digest64Bytes dSc, y4))
    (hr3 : dbR3OfSt ctx D st3 = some r3)
    (hSc : dbPreimageSc D dSc = some (c0, c2))
    (hsc : xofScanExt5 (xofWords fun i : Fin 24 => y4 i.succ) 0 = some (p4, α1)) :
    dbR4OfSt ctx D st4 = some ⟨r3, c0, c2, α1⟩ := by
  unfold dbR4OfSt; rw [hA, Option.bind_some]; dsimp only
  rw [ite_eq_left (beq_self_eq_true (4 : UInt64)), decodeDigest64_digest64Bytes, Option.bind_some,
    hr3, Option.bind_some, hSc, Option.bind_some, hsc]; rfl

theorem dbR5OfSt_eq {ctx : WhirQromCtx} {D : WhirQromX → Option WhirQromY}
    {st4 dSc st5 : Digest64} {r4 : R4State} {c0 c2 α2 : GoldilocksExt5} {y5 : WhirQromY} {p5 : ℕ}
    (hA : dbAbsorbInfo D st5 = some (5, st4, digest64Bytes dSc, y5))
    (hr4 : dbR4OfSt ctx D st4 = some r4)
    (hSc : dbPreimageSc D dSc = some (c0, c2))
    (hsc : xofScanExt5 (xofWords fun i : Fin 24 => y5 i.succ) 0 = some (p5, α2)) :
    dbR5OfSt ctx D st5 = some ⟨r4, c0, c2, α2⟩ := by
  unfold dbR5OfSt; rw [hA, Option.bind_some]; dsimp only
  rw [ite_eq_left (beq_self_eq_true (5 : UInt64)), decodeDigest64_digest64Bytes, Option.bind_some,
    hr4, Option.bind_some, hSc, Option.bind_some, hsc]; rfl

theorem dbR6OfSt_eq {ctx : WhirQromCtx} {D : WhirQromX → Option WhirQromY}
    {st5 root1 st6 : Digest64} {r5 : R5State} {z0 z1 : GoldilocksExt5} {y6 : WhirQromY} {p6 : ℕ}
    (hA : dbAbsorbInfo D st6 = some (6, st5, digest64Bytes root1, y6))
    (hr5 : dbR5OfSt ctx D st5 = some r5)
    (hsc : xofScanTwoExt5 (xofWords fun i : Fin 24 => y6 i.succ) 0 = some (p6, z0, z1)) :
    dbR6OfSt ctx D st6 = some ⟨r5, root1, z0, z1⟩ := by
  unfold dbR6OfSt; rw [hA, Option.bind_some]; dsimp only
  rw [ite_eq_left (beq_self_eq_true (6 : UInt64)), decodeDigest64_digest64Bytes, Option.bind_some,
    hr5, Option.bind_some, hsc]; rfl

theorem dbR7OfSt_eq {ctx : WhirQromCtx} {D : WhirQromX → Option WhirQromY}
    {st6 d0 d1 st7 : Digest64} {r6 : R6State} {v0 v1 : GoldilocksExt5} {y7 : WhirQromY}
    (hA : dbAbsorbInfo D st7 = some (7, st6, digest64PairBytes d0 d1, y7))
    (hr6 : dbR6OfSt ctx D st6 = some r6)
    (hv0 : dbPreimageExt5 D .whirOod d0 = some v0)
    (hv1 : dbPreimageExt5 D .whirOod d1 = some v1) :
    dbR7OfSt ctx D st7 = some ⟨r6, v0, v1⟩ := by
  unfold dbR7OfSt; rw [hA, Option.bind_some]; dsimp only
  rw [ite_eq_left (beq_self_eq_true (7 : UInt64)), decodeDigest64Pair_eq, Option.bind_some,
    hr6, Option.bind_some, hv0, Option.bind_some, hv1, Option.map_some]

theorem dbR8Entry_eq {ctx : WhirQromCtx} {D : WhirQromX → Option WhirQromY}
    (hlog : ctx.logLeaves0 < 64) (hq : ctx.rc0.numQueries + 60 ≤ 192)
    {st7 dPow st8 : Digest64} {nonce : UInt64} {r7 : R7State} {y8 yPow : WhirQromY}
    {p8 : ℕ} {sr : GoldilocksExt5}
    (hA : dbAbsorbInfo D st8 = some (8, st7, digest64Bytes dPow, y8))
    (hr7 : dbR7OfSt ctx D st7 = some r7)
    (hPow : dbPowInfo D dPow = some (nonce, st7, yPow))
    (hsc : xofScanExt5 (xofWords fun i : Fin 24 => yPow i.succ) ctx.rc0.numQueries = some (p8, sr)) :
    let ws := xofWords fun i : Fin 24 => yPow i.succ
    let srM := GoldilocksExt5.toModel sr
    let w₀ := dbRound0Word ctx D r7.r6.r5.r4.r3.r2.r1
    let α0M := GoldilocksExt5.toModel r7.r6.r5.r4.r3.α0
    let α1M := GoldilocksExt5.toModel r7.r6.r5.r4.α1
    let α2M := GoldilocksExt5.toModel r7.r6.r5.α2
    let w₁ := foldWordStep α0M w₀ (cosetRep1 ctx.logDom0 ctx.logLeaves0)
    let w₂ := foldWordStep α1M w₁ (cosetRep2 ctx.logDom0 ctx.logLeaves0)
    let w₃ := foldWordStep α2M w₂ (cosetRep3 ctx.logDom0 ctx.logLeaves0)
    let wt0 := whirWeight0 ctx.evalPt
      (GoldilocksExt5.toModel r7.r6.r5.r4.r3.r2.combRand)
      (GoldilocksExt5.toModel r7.r6.r5.r4.r3.r2.r1.ood0Pt0)
      (GoldilocksExt5.toModel r7.r6.r5.r4.r3.r2.r1.ood0Pt1)
    let wt3 := foldFirst α2M (foldFirst α1M (foldFirst α0M wt0))
    let qPts : Fin ctx.rc0.numQueries → Fp5Model := fun j =>
      cosetDom3Pt ctx.logDom0 ctx.logLeaves0
        ⟨maskQueryWord ctx.logLeaves0 (ws ⟨j.val, by omega⟩), maskQueryWord_lt hlog _⟩
    dbR8Entry ctx D st8 = some
      ⟨r7.r6.root1,
       whirWeightShift wt3 srM (GoldilocksExt5.toModel r7.r6.ood1Pt0)
         (GoldilocksExt5.toModel r7.r6.ood1Pt1) qPts,
       r7.r6.r5.claim3 ctx + srM * GoldilocksExt5.toModel r7.ood1Val0 +
         srM ^ 2 * GoldilocksExt5.toModel r7.ood1Val1 +
         ∑ j : Fin ctx.rc0.numQueries, srM ^ (3 + j.val) * w₃ (qPts j)⟩ := by
  unfold dbR8Entry
  rw [dite_eq_left hlog, dite_eq_left hq, hA, Option.bind_some]; dsimp only
  rw [ite_eq_left (beq_self_eq_true (8 : UInt64)), decodeDigest64_digest64Bytes,
    Option.bind_some, hr7, Option.bind_some, hPow, Option.bind_some]
  change (xofScanExt5 (xofWords fun i : Fin 24 => yPow i.succ) ctx.rc0.numQueries).map _ = _
  rw [hsc]; rfl

theorem dbInterSc1_eq {mOut : ℕ}
    {entryOf : (WhirQromX → Option WhirQromY) → Digest64 → Option (RoundEntryState (mOut + 3))}
    {rBase : UInt64} {D : WhirQromX → Option WhirQromY}
    {stPrev dSc st : Digest64} {entry : RoundEntryState (mOut + 3)}
    {c0 c2 α0 : GoldilocksExt5} {y : WhirQromY} {p : ℕ}
    (hA : dbAbsorbInfo D st = some (rBase + 1, stPrev, digest64Bytes dSc, y))
    (he : entryOf D stPrev = some entry)
    (hSc : dbPreimageSc D dSc = some (c0, c2))
    (hsc : xofScanExt5 (xofWords fun i : Fin 24 => y i.succ) 0 = some (p, α0)) :
    dbInterSc1 entryOf rBase D st = some ⟨entry, c0, c2, α0⟩ := by
  unfold dbInterSc1; rw [hA, Option.bind_some,
    ite_eq_left (beq_self_eq_true _), decodeDigest64_digest64Bytes, Option.bind_some,
    he, Option.bind_some, hSc, Option.bind_some]
  change (xofScanExt5 (xofWords fun i : Fin 24 => y i.succ) 0).map _ = _
  rw [hsc]; rfl

theorem dbInterSc2_eq {mOut : ℕ}
    {entryOf : (WhirQromX → Option WhirQromY) → Digest64 → Option (RoundEntryState (mOut + 3))}
    {rBase : UInt64} {D : WhirQromX → Option WhirQromY}
    {stPrev dSc st : Digest64} {s1 : InterSc1State mOut}
    {c0 c2 α1 : GoldilocksExt5} {y : WhirQromY} {p : ℕ}
    (hA : dbAbsorbInfo D st = some (rBase + 2, stPrev, digest64Bytes dSc, y))
    (hs1 : dbInterSc1 entryOf rBase D stPrev = some s1)
    (hSc : dbPreimageSc D dSc = some (c0, c2))
    (hsc : xofScanExt5 (xofWords fun i : Fin 24 => y i.succ) 0 = some (p, α1)) :
    dbInterSc2 entryOf rBase D st = some ⟨s1, c0, c2, α1⟩ := by
  unfold dbInterSc2; rw [hA, Option.bind_some,
    ite_eq_left (beq_self_eq_true _), decodeDigest64_digest64Bytes, Option.bind_some,
    hs1, Option.bind_some, hSc, Option.bind_some]
  change (xofScanExt5 (xofWords fun i : Fin 24 => y i.succ) 0).map _ = _
  rw [hsc]; rfl

theorem dbInterSc3_eq {mOut : ℕ}
    {entryOf : (WhirQromX → Option WhirQromY) → Digest64 → Option (RoundEntryState (mOut + 3))}
    {rBase : UInt64} {D : WhirQromX → Option WhirQromY}
    {stPrev dSc st : Digest64} {s2 : InterSc2State mOut}
    {c0 c2 α2 : GoldilocksExt5} {y : WhirQromY} {p : ℕ}
    (hA : dbAbsorbInfo D st = some (rBase + 3, stPrev, digest64Bytes dSc, y))
    (hs2 : dbInterSc2 entryOf rBase D stPrev = some s2)
    (hSc : dbPreimageSc D dSc = some (c0, c2))
    (hsc : xofScanExt5 (xofWords fun i : Fin 24 => y i.succ) 0 = some (p, α2)) :
    dbInterSc3 entryOf rBase D st = some ⟨s2, c0, c2, α2⟩ := by
  unfold dbInterSc3; rw [hA, Option.bind_some,
    ite_eq_left (beq_self_eq_true _), decodeDigest64_digest64Bytes, Option.bind_some,
    hs2, Option.bind_some, hSc, Option.bind_some]
  change (xofScanExt5 (xofWords fun i : Fin 24 => y i.succ) 0).map _ = _
  rw [hsc]; rfl

theorem dbInterOodPt_eq {mOut : ℕ}
    {entryOf : (WhirQromX → Option WhirQromY) → Digest64 → Option (RoundEntryState (mOut + 3))}
    {rBase : UInt64} {D : WhirQromX → Option WhirQromY}
    {stPrev nextRoot st : Digest64} {s3 : InterSc3State mOut}
    {z0 z1 : GoldilocksExt5} {y : WhirQromY} {p : ℕ}
    (hA : dbAbsorbInfo D st = some (rBase + 4, stPrev, digest64Bytes nextRoot, y))
    (hs3 : dbInterSc3 entryOf rBase D stPrev = some s3)
    (hsc : xofScanTwoExt5 (xofWords fun i : Fin 24 => y i.succ) 0 = some (p, z0, z1)) :
    dbInterOodPt entryOf rBase D st = some ⟨s3, nextRoot, z0, z1⟩ := by
  unfold dbInterOodPt; rw [hA, Option.bind_some,
    ite_eq_left (beq_self_eq_true _), decodeDigest64_digest64Bytes, Option.bind_some,
    hs3, Option.bind_some]
  change (xofScanTwoExt5 (xofWords fun i : Fin 24 => y i.succ) 0).map _ = _
  rw [hsc]; rfl

theorem dbInterOodVal_eq {mOut : ℕ}
    {entryOf : (WhirQromX → Option WhirQromY) → Digest64 → Option (RoundEntryState (mOut + 3))}
    {rBase : UInt64} {D : WhirQromX → Option WhirQromY}
    {stPrev d0 d1 st : Digest64} {s4 : InterOodPtState mOut}
    {v0 v1 : GoldilocksExt5} {y : WhirQromY}
    (hA : dbAbsorbInfo D st = some (rBase + 5, stPrev, digest64PairBytes d0 d1, y))
    (hs4 : dbInterOodPt entryOf rBase D stPrev = some s4)
    (hv0 : dbPreimageExt5 D .whirOod d0 = some v0)
    (hv1 : dbPreimageExt5 D .whirOod d1 = some v1) :
    dbInterOodVal entryOf rBase D st = some ⟨s4, v0, v1⟩ := by
  unfold dbInterOodVal; rw [hA, Option.bind_some,
    ite_eq_left (beq_self_eq_true _), decodeDigest64Pair_eq, Option.bind_some,
    hs4, Option.bind_some, hv0, Option.bind_some, hv1, Option.map_some]

theorem dbInterNextEntry_eq {ctx : WhirQromCtx} {k : Fin 4} {mOut : ℕ}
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
    let w₀ := dbExtractRoundWord D ctx.pAct k.val s5.s4.s3.s2.s1.entry.root
    let α0M := GoldilocksExt5.toModel s5.s4.s3.s2.s1.α0
    let α1M := GoldilocksExt5.toModel s5.s4.s3.s2.α1
    let α2M := GoldilocksExt5.toModel s5.s4.s3.α2
    let w₁ := foldWordStep α0M w₀ (cosetRep1 (ctx.logDomAt k) (ctx.logLeavesAt k))
    let w₂ := foldWordStep α1M w₁ (cosetRep2 (ctx.logDomAt k) (ctx.logLeavesAt k))
    let w₃ := foldWordStep α2M w₂ (cosetRep3 (ctx.logDomAt k) (ctx.logLeavesAt k))
    let qPts : Fin (ctx.rcAt k).numQueries → Fp5Model := fun j =>
      cosetDom3Pt (ctx.logDomAt k) (ctx.logLeavesAt k)
        ⟨maskQueryWord (ctx.logLeavesAt k) (ws ⟨j.val, by omega⟩), maskQueryWord_lt hlog _⟩
    dbInterNextEntry ctx k entryOf rBase D st = some
      ⟨s5.s4.nextRoot,
       whirWeightShift s5.s4.s3.wt3 srM (GoldilocksExt5.toModel s5.s4.oodPt0)
         (GoldilocksExt5.toModel s5.s4.oodPt1) qPts,
       s5.s4.s3.claim3 + srM * GoldilocksExt5.toModel s5.oodVal0 +
         srM ^ 2 * GoldilocksExt5.toModel s5.oodVal1 +
         ∑ j : Fin (ctx.rcAt k).numQueries, srM ^ (3 + j.val) * w₃ (qPts j)⟩ := by
  unfold dbInterNextEntry
  rw [dite_eq_left hlog, dite_eq_left hq, hA, Option.bind_some,
    ite_eq_left (beq_self_eq_true _), decodeDigest64_digest64Bytes, Option.bind_some,
    hs5, Option.bind_some, hPow, Option.bind_some]
  change (xofScanExt5 (xofWords fun i : Fin 24 => yPow i.succ) (ctx.rcAt k).numQueries).map _ = _
  rw [hsc]; rfl

theorem dbR24OfSt_eq {ctx : WhirQromCtx} {D : WhirQromX → Option WhirQromY}
    {st23 dRes st24 : Digest64} {s3 : InterSc3State ctx.m4} {res : Array GoldilocksExt5} {y24 : WhirQromY}
    (hA : dbAbsorbInfo D st24 = some (24, st23, digest64Bytes dRes, y24))
    (hs3 : dbInterSc3 (dbR20Entry ctx) 20 D st23 = some s3)
    (hRes : dbPreimageRes D (2 ^ ctx.fln) dRes = some res) :
    dbR24OfSt ctx D st24 = some ⟨s3, res⟩ := by
  unfold dbR24OfSt; rw [hA, Option.bind_some]; dsimp only
  rw [ite_eq_left (beq_self_eq_true (24 : UInt64)), decodeDigest64_digest64Bytes,
    Option.bind_some, hs3, Option.bind_some, hRes, Option.map_some]

theorem dbTermStart_eq {ctx : WhirQromCtx} {D : WhirQromX → Option WhirQromY}
    {st24 pend st25 : Digest64} {r24 : R24State ctx} {y25 : WhirQromY}
    (hA : dbAbsorbInfo D st25 = some (25, st24, digest64Bytes pend, y25))
    (hr24 : dbR24OfSt ctx D st24 = some r24) :
    dbTermStart ctx D st25 =
      some ⟨r24.s3.wt3, polyTable ctx.fln (polyOfArrayExt5 r24.residual), r24.s3.claim3⟩ := by
  unfold dbTermStart; rw [hA, Option.bind_some]; dsimp only
  rw [ite_eq_left (beq_self_eq_true (25 : UInt64)), hr24, Option.map_some]

theorem r8BadQuerySet_eq_of_unique {ctx : WhirQromCtx} {D : WhirQromX → Option WhirQromY}
    {r7 : R7State} {P₁ : Fp5Model[X]}
    (hP₁L1 : P₁ ∈ dbRound1JohnsonList D ctx.pAct ctx.rc1 r7.r6.root1)
    (hP₁Ood : P₁.eval (GoldilocksExt5.toModel r7.r6.ood1Pt0) = GoldilocksExt5.toModel r7.ood1Val0)
    (hUniq : ∀ P ∈ dbRound1JohnsonList D ctx.pAct ctx.rc1 r7.r6.root1,
      P.eval (GoldilocksExt5.toModel r7.r6.ood1Pt0) = GoldilocksExt5.toModel r7.ood1Val0 → P = P₁)
    (hlt : 8 * (Finset.univ.filter fun idx : Fin (2 ^ ctx.logLeaves0) =>
      foldWordStep (GoldilocksExt5.toModel r7.r6.r5.α2)
        (foldWordStep (GoldilocksExt5.toModel r7.r6.r5.r4.α1)
          (foldWordStep (GoldilocksExt5.toModel r7.r6.r5.r4.r3.α0)
            (dbRound0Word ctx D r7.r6.r5.r4.r3.r2.r1) (cosetRep1 ctx.logDom0 ctx.logLeaves0))
          (cosetRep2 ctx.logDom0 ctx.logLeaves0))
        (cosetRep3 ctx.logDom0 ctx.logLeaves0)
        (cosetDom3Pt ctx.logDom0 ctx.logLeaves0 idx) =
      P₁.eval (cosetDom3Pt ctx.logDom0 ctx.logLeaves0 idx)).card < ctx.rc0.cert.thrLo) :
    r8BadQuerySet ctx D r7 =
      Finset.univ.filter fun idx : Fin (2 ^ ctx.logLeaves0) =>
        foldWordStep (GoldilocksExt5.toModel r7.r6.r5.α2)
          (foldWordStep (GoldilocksExt5.toModel r7.r6.r5.r4.α1)
            (foldWordStep (GoldilocksExt5.toModel r7.r6.r5.r4.r3.α0)
              (dbRound0Word ctx D r7.r6.r5.r4.r3.r2.r1) (cosetRep1 ctx.logDom0 ctx.logLeaves0))
            (cosetRep2 ctx.logDom0 ctx.logLeaves0))
          (cosetRep3 ctx.logDom0 ctx.logLeaves0)
          (cosetDom3Pt ctx.logDom0 ctx.logLeaves0 idx) =
        P₁.eval (cosetDom3Pt ctx.logDom0 ctx.logLeaves0 idx) := by
  classical
  unfold r8BadQuerySet r8BadQuerySetAux; dsimp only
  split_ifs with h1 h2
  · rw [hUniq h1.choose h1.choose_spec.1 h1.choose_spec.2]
  · rw [hUniq h1.choose h1.choose_spec.1 h1.choose_spec.2] at h2; exact False.elim (h2 hlt)
  · exact False.elim (h1 ⟨P₁, hP₁L1, hP₁Ood⟩)

theorem interBadQuerySet_eq_of_unique {ctx : WhirQromCtx} {k kNext : Fin 4} {mOut : ℕ}
    {D : WhirQromX → Option WhirQromY} {s5 : InterOodValState mOut} {PNext : Fp5Model[X]}
    (hPL : PNext ∈ dbRoundJohnsonList D ctx.pAct kNext.val (ctx.rcAt kNext) s5.s4.nextRoot)
    (hPOod : PNext.eval (GoldilocksExt5.toModel s5.s4.oodPt0) = GoldilocksExt5.toModel s5.oodVal0)
    (hUniq : ∀ P ∈ dbRoundJohnsonList D ctx.pAct kNext.val (ctx.rcAt kNext) s5.s4.nextRoot,
      P.eval (GoldilocksExt5.toModel s5.s4.oodPt0) = GoldilocksExt5.toModel s5.oodVal0 → P = PNext)
    (hlt : 8 * (Finset.univ.filter fun idx : Fin (2 ^ ctx.logLeavesAt k) =>
      foldWordStep (GoldilocksExt5.toModel s5.s4.s3.α2)
        (foldWordStep (GoldilocksExt5.toModel s5.s4.s3.s2.α1)
          (foldWordStep (GoldilocksExt5.toModel s5.s4.s3.s2.s1.α0)
            (dbExtractRoundWord D ctx.pAct k.val s5.s4.s3.s2.s1.entry.root)
            (cosetRep1 (ctx.logDomAt k) (ctx.logLeavesAt k)))
          (cosetRep2 (ctx.logDomAt k) (ctx.logLeavesAt k)))
        (cosetRep3 (ctx.logDomAt k) (ctx.logLeavesAt k))
        (cosetDom3Pt (ctx.logDomAt k) (ctx.logLeavesAt k) idx) =
      PNext.eval (cosetDom3Pt (ctx.logDomAt k) (ctx.logLeavesAt k) idx)).card <
        (ctx.rcAt k).cert.thrLo) :
    interBadQuerySet ctx k kNext D s5 =
      Finset.univ.filter fun idx : Fin (2 ^ ctx.logLeavesAt k) =>
        foldWordStep (GoldilocksExt5.toModel s5.s4.s3.α2)
          (foldWordStep (GoldilocksExt5.toModel s5.s4.s3.s2.α1)
            (foldWordStep (GoldilocksExt5.toModel s5.s4.s3.s2.s1.α0)
              (dbExtractRoundWord D ctx.pAct k.val s5.s4.s3.s2.s1.entry.root)
              (cosetRep1 (ctx.logDomAt k) (ctx.logLeavesAt k)))
            (cosetRep2 (ctx.logDomAt k) (ctx.logLeavesAt k)))
          (cosetRep3 (ctx.logDomAt k) (ctx.logLeavesAt k))
          (cosetDom3Pt (ctx.logDomAt k) (ctx.logLeavesAt k) idx) =
        PNext.eval (cosetDom3Pt (ctx.logDomAt k) (ctx.logLeavesAt k) idx) := by
  classical
  unfold interBadQuerySet interBadQuerySetAux; dsimp only
  split_ifs with h1 h2
  · rw [hUniq h1.choose h1.choose_spec.1 h1.choose_spec.2]
  · rw [hUniq h1.choose h1.choose_spec.1 h1.choose_spec.2] at h2; exact False.elim (h2 hlt)
  · exact False.elim (h1 ⟨PNext, hPL, hPOod⟩)

theorem r25BadQuerySet_eq {ctx : WhirQromCtx} {D : WhirQromX → Option WhirQromY}
    {r24 : R24State ctx}
    (hlt : 8 * (Finset.univ.filter fun idx : Fin (2 ^ ctx.logLeaves3) =>
      foldWordStep (GoldilocksExt5.toModel r24.s3.α2)
        (foldWordStep (GoldilocksExt5.toModel r24.s3.s2.α1)
          (foldWordStep (GoldilocksExt5.toModel r24.s3.s2.s1.α0)
            (dbExtractRoundWord D ctx.pAct 3 r24.s3.s2.s1.entry.root)
            (cosetRep1 ctx.logDom3 ctx.logLeaves3))
          (cosetRep2 ctx.logDom3 ctx.logLeaves3))
        (cosetRep3 ctx.logDom3 ctx.logLeaves3)
        (cosetDom3Pt ctx.logDom3 ctx.logLeaves3 idx) =
      (polyOfArrayExt5 r24.residual).eval (cosetDom3Pt ctx.logDom3 ctx.logLeaves3 idx)).card <
        ctx.rc3.cert.thrLo) :
    r25BadQuerySet ctx D r24 =
      Finset.univ.filter fun idx : Fin (2 ^ ctx.logLeaves3) =>
        foldWordStep (GoldilocksExt5.toModel r24.s3.α2)
          (foldWordStep (GoldilocksExt5.toModel r24.s3.s2.α1)
            (foldWordStep (GoldilocksExt5.toModel r24.s3.s2.s1.α0)
              (dbExtractRoundWord D ctx.pAct 3 r24.s3.s2.s1.entry.root)
              (cosetRep1 ctx.logDom3 ctx.logLeaves3))
            (cosetRep2 ctx.logDom3 ctx.logLeaves3))
          (cosetRep3 ctx.logDom3 ctx.logLeaves3)
          (cosetDom3Pt ctx.logDom3 ctx.logLeaves3 idx) =
        (polyOfArrayExt5 r24.residual).eval (cosetDom3Pt ctx.logDom3 ctx.logLeaves3 idx) := by
  classical
  unfold r25BadQuerySet r25BadQuerySetAux; dsimp only
  rw [ite_eq_left hlt]

theorem castTermScState_wt {a b : ℕ} (h : a = b) (ts : TermScState a) (f : Fin b → Bool) :
    (castTermScState h ts).wt f = ts.wt (f ∘ finCongr h) := by subst h; rfl

theorem castTermScState_poly {a b : ℕ} (h : a = b) (ts : TermScState a) (f : Fin b → Bool) :
    (castTermScState h ts).poly f = ts.poly (f ∘ finCongr h) := by subst h; rfl

theorem castTermScState_claim {a b : ℕ} (h : a = b) (ts : TermScState a) :
    (castTermScState h ts).claim = ts.claim := by subst h; rfl

theorem whirClaimSum_castTerm {a b : ℕ} (h : a = b) (ts : TermScState a) :
    whirClaimSum (castTermScState h ts).wt (castTermScState h ts).poly =
      whirClaimSum ts.wt ts.poly := by subst h; rfl

theorem mleEval_castTerm_wt {a b : ℕ} (h : a = b) (ts : TermScState a)
    (s : Fin b → Fp5Model) :
    Multilinear.mleEval (castTermScState h ts).wt s =
      Multilinear.mleEval ts.wt (s ∘ finCongr h) := by subst h; rfl

theorem mleEval_castTerm_poly {a b : ℕ} (h : a = b) (ts : TermScState a)
    (s : Fin b → Fp5Model) :
    Multilinear.mleEval (castTermScState h ts).poly s =
      Multilinear.mleEval ts.poly (s ∘ finCongr h) := by subst h; rfl

/-- Recursive terminal sumcheck state at step `j ≤ fln` (top-level `def` for clean unfolding). -/
noncomputable def termScStateAt (fln : ℕ) (ts0 : TermScState fln)
    (c0s c2s : Fin fln → GoldilocksExt5) (tail : Array GoldilocksExt5) :
    (j : ℕ) → TermScState (fln - j)
  | 0 => castTermScState (Nat.sub_zero fln).symm ts0
  | j + 1 =>
    if hj : j < fln then
      termScStepOpt
        (castTermScState (by omega : fln - j = (fln - (j + 1)) + 1)
          (termScStateAt fln ts0 c0s c2s tail j))
        (c0s ⟨j, hj⟩) (c2s ⟨j, hj⟩) tail[j]!
    else
      ⟨fun _ => 0, fun _ => 0, 0⟩

theorem termScStateAt_succ {fln : ℕ} (ts0 : TermScState fln)
    (c0s c2s : Fin fln → GoldilocksExt5) (tail : Array GoldilocksExt5) {j : ℕ} (hj : j < fln) :
    termScStateAt fln ts0 c0s c2s tail (j + 1) =
      termScStepOpt
        (castTermScState (by omega : fln - j = (fln - (j + 1)) + 1)
          (termScStateAt fln ts0 c0s c2s tail j))
        (c0s ⟨j, hj⟩) (c2s ⟨j, hj⟩) tail[j]! := by
  rw [termScStateAt, dite_eq_left hj]

theorem termScStepOpt_mleEval_wt {m : ℕ} (ts : TermScState (m + 1))
    (c0 c2 α : GoldilocksExt5) (s : Fin m → Fp5Model) :
    Multilinear.mleEval (termScStepOpt ts c0 c2 α).wt s =
      Multilinear.mleEval ts.wt (Fin.cons (GoldilocksExt5.toModel α) s) :=
  mleEval_foldFirst (GoldilocksExt5.toModel α) ts.wt s

theorem termScStepOpt_mleEval_poly {m : ℕ} (ts : TermScState (m + 1))
    (c0 c2 α : GoldilocksExt5) (s : Fin m → Fp5Model) :
    Multilinear.mleEval (termScStepOpt ts c0 c2 α).poly s =
      Multilinear.mleEval ts.poly (Fin.cons (GoldilocksExt5.toModel α) s) :=
  mleEval_foldFirst (GoldilocksExt5.toModel α) ts.poly s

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

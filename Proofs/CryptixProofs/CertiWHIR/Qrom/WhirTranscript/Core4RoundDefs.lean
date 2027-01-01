import CryptixProofs.CertiWHIR.Qrom.WhirBadEvents
import CryptixProofs.CertiWHIR.Qrom.WhirXof

/-!
# Hash-Only QROM Causal Transcript States, Extractors & 4-Round Bad Predicates

Flat causal preimage lookups, Merkle-root invariance helpers, key-reference lemmas,
causal transcript state records (`R1State`..`R7State`, `RoundEntryState`, `Inter*State`,
`TermScState`), backward extractors, and modular per-round 4-round bad predicates.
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

theorem whirKeyRef_absorb_mem {bb : BoundedBytes whirMaxHashBytes}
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

theorem whirKeyRef_absorb_mem_five {bb : BoundedBytes whirMaxHashBytes}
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

theorem whirKeyRef_pow_mem {bb : BoundedBytes whirMaxHashBytes}
    {nonce : UInt64} {st7 : Digest64}
    (hdec : decodePowMsg bb.toByteArray = some (nonce, st7)) :
    st7 ∈ keyRefDigests (.hash .whirPow bb) := by
  dsimp only [keyRefDigests, keyRefList]
  rw [List.mem_toFinset,
    ite_eq_right (by decide : ¬ (Blake2bDomain.whirPow == .whirAbsorb) = true),
    ite_eq_right (by decide : ¬ (Blake2bDomain.whirPow == .whirSqueeze) = true),
    ite_eq_left (by decide : (Blake2bDomain.whirPow == .whirPow) = true), hdec]
  simp [keyRefPowOpt]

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

theorem xofHit1_iff_match (ws : Fin 192 → UInt64) (P : Fp5Model → Prop) :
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

theorem xofHit2_iff_match (ws : Fin 192 → UInt64) (P1 : Fp5Model → Prop)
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

theorem xofHitAt_iff_match (ws : Fin 192 → UInt64) (pos : ℕ) (P : Fp5Model → Prop) :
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

end Cryptix.CertiWHIR.Qrom

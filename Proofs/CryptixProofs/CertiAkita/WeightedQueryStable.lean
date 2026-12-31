import CryptixProofs.CertiAkita.WeightedQueryMarker

/-!
# Stability of the weighted query test under insertion

The post-fold target, subsequent root, outside-domain samples and
candidate list are looked up in the same evolving database. A new
entry can change a recovered target only if its first digest touches
one of the references already charged by the recording bound.
-/

noncomputable section
namespace Cryptix.CertiAkita.BlindedHop.Weighted.Query

open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7 Cryptix.CertiFRI.Qrom
  Cryptix.CertiWHIR Cryptix.CertiWHIR.Qrom
open scoped Classical

attribute [local irreducible] decodePowMsg decodeAbsorbMsg

private theorem powPrior {k : WhirQromX} {n : UInt64} {st : Digest64}
    (h : powKeyInfoOfOpt (some k) = some (n,st)) : st ∈ keyRefDigests k := by
  cases k with
  | compress => cases h
  | hash d b =>
    unfold powKeyInfoOfOpt at h
    by_cases yes : (d == Blake2bDomain.whirPow) = true
    · simp only [yes,ite_true] at h
      have eq := beq_iff_eq.mp yes
      subst d
      dsimp only [keyRefDigests,keyRefList]
      rw [List.mem_toFinset,
        ite_eq_right (by decide : ¬ (Blake2bDomain.whirPow == .whirAbsorb) = true),
        ite_eq_right (by decide : ¬ (Blake2bDomain.whirPow == .whirSqueeze) = true),
        ite_eq_left (by decide : (Blake2bDomain.whirPow == .whirPow) = true), h]
      simp [keyRefPowOpt]
    · simp only [ite_eq_right yes] at h
      cases h

attribute [local irreducible] absorbKeyInfoOfOpt powKeyInfoOfOpt decodeDigest64

theorem root_key {k : WhirQromX} {root : Digest64} (h : branch k = .ood root) :
    root ∈ keyRefDigests k := by
  unfold branch at h
  cases read : absorbKeyInfoOfOpt (some k) with
  | none =>
    rw [read] at h
    cases hp : powKeyInfoOfOpt (some k) <;> rw [hp] at h <;> cases h
  | some data =>
    obtain ⟨r,s,b⟩ := data
    rw [read] at h
    dsimp only at h
    split at h
    · cases hd : decodeDigest64 b with
      | none => rw [hd] at h; cases h
      | some d =>
        rw [hd] at h
        cases h
        exact (Steps.key_prior read).2 _ hd
    · cases h

theorem work_key {k : WhirQromX} {st : Digest64} (h : branch k = .work st) :
    st ∈ keyRefDigests k := by
  unfold branch at h
  cases read : absorbKeyInfoOfOpt (some k) with
  | none =>
    rw [read] at h
    cases hp : powKeyInfoOfOpt (some k) with
    | none => rw [hp] at h; cases h
    | some p =>
      obtain ⟨n,s⟩ := p
      rw [hp] at h
      cases h
      exact powPrior hp
  | some data =>
    obtain ⟨r,s,b⟩ := data
    rw [read] at h
    dsimp only at h
    split at h
    · cases hd : decodeDigest64 b <;> rw [hd] at h <;> cases h
    · cases h

attribute [local irreducible] dbAbsorbInfo decodeDigest64Pair dbPreimageExt5
  Steps.readAux FoldMarker.history xofScanTwoExt5

variable {D : Table} {x : WhirQromX} {u : WhirQromY} (scope : Scope)

private theorem none_bind {A B : Type} (f g : A → Option B) :
    (none >>= f) = (none >>= g) := rfl

private theorem prev {d : Digest64} (fresh : u 0 ∉ touched D)
    (prior : d ∈ dbMentionedDigests D) : u 0 ≠ d :=
  fun e => fresh_old fresh (mem_dbTouched_of_mentioned (e ▸ prior))

theorem root_mentioned {st : Digest64} {o : NextRoot}
    (h : readRoot scope D st = some o) : o.root ∈ dbMentionedDigests D := by
  unfold readRoot at h
  obtain ⟨⟨r,s,b,y⟩,h0,h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at h
  split at h
  · cases h
  obtain ⟨root,dec,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨a,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨_,_,_⟩,_,h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  exact (dbAbsorbInfo_mem_mentioned h0).2.1 _ dec

theorem shift_mentioned {st : Digest64} {i : ShiftInput}
    (h : readShift scope D st = some i) : i.next.root ∈ dbMentionedDigests D := by
  unfold readShift at h
  obtain ⟨⟨r,s,b,y⟩,_,h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at h
  split at h
  case isFalse => cases h
  unfold attach at h
  obtain ⟨o,ho,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨_,_⟩,_,h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  exact root_mentioned scope ho

variable (nc : ¬DbHasCollision whirObs D) (absent : D x = none) (fresh : u 0 ∉ touched D)
include nc absent fresh

theorem third_stable (st : Digest64) (safe : u 0 ≠ st) :
    readThird scope (Function.update D x (some u)) st = readThird scope D st := by
  rw [readThird,readThird,dbAbsorbInfo_update_of_ne nc absent safe]
  cases h : dbAbsorbInfo D st with
  | none => exact none_bind ..
  | some a =>
    obtain ⟨r,s,b,y⟩ := a
    have links := dbAbsorbInfo_mem_mentioned h
    have aux := Steps.aux_stable scope nc absent fresh 2 s b (prev fresh links.1)
      (fun d hd => prev fresh (links.2.1 d hd))
    rw [Steps.some_do,Steps.some_do]
    dsimp only
    simp only [aux,FoldMarker.history_stable nc absent fresh 3 st safe]

theorem root_stable (st : Digest64) (safe : u 0 ≠ st) :
    readRoot scope (Function.update D x (some u)) st = readRoot scope D st := by
  rw [readRoot,readRoot,dbAbsorbInfo_update_of_ne nc absent safe]
  cases h : dbAbsorbInfo D st with
  | none => exact none_bind ..
  | some a =>
    obtain ⟨r,s,b,y⟩ := a
    rw [Steps.some_do,Steps.some_do]
    dsimp only
    simp only [third_stable scope nc absent fresh s (prev fresh (dbAbsorbInfo_mem_mentioned h).1)]

omit scope in
theorem values_stable {st : Digest64} {r : UInt64} {s : Digest64} {b : ByteArray}
    {y : WhirQromY} (read : dbAbsorbInfo D st = some (r,s,b,y)) :
    values (Function.update D x (some u)) b = values D b := by
  unfold values
  cases pair : decodeDigest64Pair b with
  | none => exact none_bind ..
  | some data =>
    obtain ⟨d,e⟩ := data
    have both := (dbAbsorbInfo_mem_mentioned read).2.2 d e pair
    rw [Steps.some_do,Steps.some_do]
    dsimp only
    rw [dbPreimageExt5_update_of_ne nc absent (prev fresh both.1),
      dbPreimageExt5_update_of_ne nc absent (prev fresh both.2)]

attribute [local irreducible] readRoot values attach

theorem shift_stable (st : Digest64) (safe : u 0 ≠ st) :
    readShift scope (Function.update D x (some u)) st = readShift scope D st := by
  rw [readShift,readShift,dbAbsorbInfo_update_of_ne nc absent safe]
  apply Option.bind_congr
  rintro ⟨r,s,b,y⟩ h
  have refer := dbAbsorbInfo_mem_mentioned h
  dsimp only
  rw [root_stable scope nc absent fresh s (prev fresh refer.1),
    values_stable nc absent fresh h]

theorem list_stable {root : Digest64} (safe : u 0 ≠ root) :
    Peel.nextList (Function.update D x (some u)) root = Peel.nextList D root := by
  unfold Peel.nextList
  exact dbRound1JohnsonList_update_of_ne_root nc absent (fresh_old fresh) safe

attribute [local irreducible] Peel.nextList readShift

omit nc absent fresh in
theorem stable_joint : Stable (joint scope) := by
  intro D x u nc absent fresh k y safe
  have untouched (d : Digest64) (h : d ∈ keyRefDigests k) : u 0 ≠ d :=
    fun e => safe (Finset.mem_union_right _ (e ▸ h))
  unfold joint
  cases b : branch k with
  | prior => exact FoldMarker.stable_joint scope D x u nc absent fresh k y safe
  | ood root =>
    dsimp only
    rw [list_stable nc absent fresh (untouched root (root_key b))]
  | work st =>
    dsimp only
    rw [shift_stable scope nc absent fresh st (untouched st (work_key b))]
    refine exists_congr fun i => and_congr_right fun found => ?_
    unfold ShiftInput.mark ShiftInput.exception ShiftInput.test
    rw [list_stable nc absent fresh (prev fresh (shift_mentioned scope found))]

end Cryptix.CertiAkita.BlindedHop.Weighted.Query

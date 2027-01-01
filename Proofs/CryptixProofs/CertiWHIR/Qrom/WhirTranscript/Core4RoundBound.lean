import CryptixProofs.CertiWHIR.Qrom.WhirTranscript.Core4RoundDefs

/-!
# 4-Round Causal Update Invariance, Per-Round `FractionLE`, and 128-bit PQ QROM Bound

Proves flat per-round causal invariance under fresh inserts `u 0 ∉ dbTouchedDigests D ∪ keyRefDigests x`,
per-key `FractionLE ≤ (15 / 16) / 2 ^ 261`, and the unconditional non-monotone Zhandry
compressed-oracle 128-bit PQ QROM bound `whir_qrom_db_bound_128`.
-/

namespace Cryptix.CertiWHIR.Qrom

open Polynomial Finset Cryptix.CertiFRI Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.P3
  Cryptix.CertiFRI.P3.V7 Cryptix.CertiFRI.P3.GoldilocksExt5 Cryptix.CertiFRI.Qrom
  Cryptix.CertiWHIR Cryptix.CertiWHIR.Multilinear Cryptix.CertiWHIR.WhirMCA
  Cryptix.CertiWHIR.Exec.Refines
open scoped BigOperators

/-! ## 4. Ultra-Fast Match-Free Per-Round Update Invariance Lemmas -/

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

end Cryptix.CertiWHIR.Qrom

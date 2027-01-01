import CryptixProofs.CertiWHIR.Qrom.WhirVerifierQrom.Base

/-!
# Reversible `Nv`-Query WHIR Verifier QROM: Generalized `R`-Round Verifier (`R ∈ {4, 5, 6}`)

Contains the generalized `R`-round verifier QROM (`whirOracleOfDbFor R`, `qWhirCoreGen`,
`whirVerCompGen`, `InterRoundKeysInDbGen`, `FinalRoundKeysInDbGen`, `runVerifierInQromGen`,
`runVerifierInQromGen_measProb_le`).
-/

namespace Cryptix.CertiWHIR.Qrom

open Finset Cryptix.CertiFRI Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp
  Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7 Cryptix.CertiFRI.P3.GoldilocksExt5
  Cryptix.CertiFRI.Qrom Cryptix.CertiWHIR Cryptix.CertiWHIR.Exec.Refines
open scoped BigOperators

attribute [local irreducible] sampleChallengeExt5With sampleQueryIndicesWith

/-! ## 7. Generalized `R`-Round Verifier QROM (`R ∈ {4, 5, 6}`, `whirOracleOfDbFor R`) -/

theorem chFlushWith_meta_for {R : ℕ} {D : WhirQromX → Option WhirQromY} {c : V7Challenger}
    {r : UInt64} {st : Digest64} {pend : ByteArray} {yAbs : WhirQromY}
    (hm : ChMeta c r st pend) (hne : pend.size ≠ 0)
    (hsz : (absorbMsg (r + 1) st pend).size ≤ whirMaxHashBytes)
    (hAbs : D (.hash .whirAbsorb (BoundedBytes.ofByteArray (absorbMsg (r + 1) st pend) hsz)) = some yAbs) :
    let cFl := chFlushWith (whirOracleOfDbFor R D) c
    ChMeta cFl (r + 1) (yAbs 0) ByteArray.empty ∧
    cFl.squeezeCtr = 0 ∧ cFl.outPos = 8 ∧ cFl.outWords.size ≤ 8 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hm
  have hbeq : (pend.size == 0) = false := beq_false_of_ne hne
  have hst : (chFlushWith (whirOracleOfDbFor R D) c).state = yAbs 0 := by
    unfold chFlushWith
    simp only [h1, h3, h4, h5, hbeq, Bool.false_eq_true, ↓reduceIte]
    exact whirOracleOfDbFor_hashBytes_ne_sqz (by decide) hsz hAbs
  have hfl : chFlushWith (whirOracleOfDbFor R D) c =
      { c with
        state := (chFlushWith (whirOracleOfDbFor R D) c).state
        round := r + 1
        pending := ByteArray.empty
        squeezeCtr := 0
        outWords := #[]
        outPos := 8 } := by
    unfold chFlushWith
    simp only [h5, hbeq, Bool.false_eq_true, ↓reduceIte, h3]
  rw [hfl, hst]
  exact ⟨⟨h1, h2, rfl, rfl, rfl⟩, rfl, rfl, by simp⟩

theorem chFlushWith_aligned_abs_for {R : ℕ} {D : WhirQromX → Option WhirQromY}
    (hNoCol : ¬ DbHasCollision whirObs D) {c : V7Challenger}
    {r : UInt64} {st : Digest64} {pend : ByteArray} {yAbs : WhirQromY}
    (hm : ChMeta c r st pend) (hne : pend.size ≠ 0)
    (hrAbs : isWhirAbsSqzRoundFor R (r + 1) = true)
    (hsz : (absorbMsg (r + 1) st pend).size ≤ whirMaxHashBytes)
    (hAbs : D (.hash .whirAbsorb (BoundedBytes.ofByteArray (absorbMsg (r + 1) st pend) hsz)) = some yAbs) :
    let cFl := chFlushWith (whirOracleOfDbFor R D) c
    ChMeta cFl (r + 1) (yAbs 0) ByteArray.empty ∧
    XofStreamAligned (whirOracleOfDbFor R D) (xofWords fun i : Fin 24 => yAbs i.succ) cFl 0 := by
  dsimp only
  set cFl := chFlushWith (whirOracleOfDbFor R D) c
  obtain ⟨hmFl, hctr, hpos, hws⟩ := chFlushWith_meta_for (R := R) hm hne hsz hAbs
  change ChMeta cFl (r + 1) (yAbs 0) ByteArray.empty at hmFl
  have hrEq : cFl.round = r + 1 := hmFl.2.2.1
  have hemp : cFl.pending.size = 0 := by rw [hmFl.2.2.2.2]; rfl
  have hsq : cFl.squeezeDomain = .whirSqueeze := hmFl.2.1
  have hrAbs' : isWhirAbsSqzRoundFor R cFl.round = true := by rw [hrEq]; exact hrAbs
  have hsz' : (absorbMsg cFl.round st pend).size ≤ whirMaxHashBytes := by rw [hrEq]; exact hsz
  have hAbs' : D (.hash .whirAbsorb (BoundedBytes.ofByteArray (absorbMsg cFl.round st pend) hsz')) = some yAbs := by
    revert hsz'; rw [hrEq]; intro _; exact hAbs
  exact ⟨hmFl, xofStreamAligned_abs_zero_for hNoCol hemp hsq hrAbs' hctr hpos hws hAbs' hmFl.2.2.2.1.symm⟩

theorem chFlushWith_aligned_pow_for {R : ℕ} {D : WhirQromX → Option WhirQromY}
    (hNoCol : ¬ DbHasCollision whirObs D) {c : V7Challenger}
    {r : UInt64} {stPrev dPow : Digest64} {nonce : UInt64} {yAbs yPow : WhirQromY}
    (hm : ChMeta c r stPrev (digest64Bytes dPow))
    (hrPow : isWhirPowRoundFor R (r + 1) = true)
    (hAbs : D (absorb1Key (r + 1) stPrev dPow) = some yAbs)
    (hPow : D (powKey nonce stPrev) = some yPow) (hPow0 : yPow 0 = dPow) :
    let cFl := chFlushWith (whirOracleOfDbFor R D) c
    ChMeta cFl (r + 1) (yAbs 0) ByteArray.empty ∧
    XofStreamAligned (whirOracleOfDbFor R D) (xofWords fun i : Fin 24 => yPow i.succ) cFl 0 := by
  dsimp only
  set cFl := chFlushWith (whirOracleOfDbFor R D) c
  have hne : (digest64Bytes dPow).size ≠ 0 := by rw [digest64Bytes_size]; decide
  have hsz := absorbMsg_digest64_size_le (r + 1) stPrev dPow
  obtain ⟨hmFl, hctr, hpos, hws⟩ := chFlushWith_meta_for (R := R) hm hne hsz hAbs
  change ChMeta cFl (r + 1) (yAbs 0) ByteArray.empty at hmFl
  have hrEq : cFl.round = r + 1 := hmFl.2.2.1
  have hemp : cFl.pending.size = 0 := by rw [hmFl.2.2.2.2]; rfl
  have hrPow' : isWhirPowRoundFor R cFl.round = true := by rw [hrEq]; exact hrPow
  have hAbs' : D (absorb1Key cFl.round stPrev dPow) = some yAbs := by rw [hrEq]; exact hAbs
  exact ⟨hmFl, xofStreamAligned_pow_zero_for hNoCol hemp hmFl.2.1 hrPow' hctr hpos hws
    hAbs' hmFl.2.2.2.1.symm hPow hPow0⟩

theorem xofOnlyOracle_eq_db_abs_for {R : ℕ} {D : WhirQromX → Option WhirQromY}
    (hNoCol : ¬ DbHasCollision whirObs D) {r : UInt64} {stPrev : Digest64} {pend : ByteArray}
    {hsz : (absorbMsg r stPrev pend).size ≤ whirMaxHashBytes} {yAbs : WhirQromY}
    (hrAbs : isWhirAbsSqzRoundFor R r = true)
    (hAbs : D (.hash .whirAbsorb (BoundedBytes.ofByteArray (absorbMsg r stPrev pend) hsz)) = some yAbs) :
    ∀ ctr : UInt64,
      (whirOracleOfDbFor R D).hashBytes .whirSqueeze (squeezeMsg r (yAbs 0) ctr) =
        (xofOnlyOracle fun i => yAbs i.succ).hashBytes .whirSqueeze (squeezeMsg r (yAbs 0) ctr) := by
  intro ctr
  rw [xofOnlyOracle_hashBytes_sqz]
  by_cases hctr : ctr.toNat < 24
  · rw [dite_eq_left hctr]
    have hap := absorbParentYOfDb_eq_of_noCol hNoCol hAbs rfl
    exact whirOracleOfDbFor_hashBytes_sqz_abs hrAbs hctr hap
  · rw [dite_eq_right hctr]
    exact whirOracleOfDbFor_hashBytes_sqz_ge24 hctr

theorem xofOnlyOracle_eq_db_pow_for {R : ℕ} {D : WhirQromX → Option WhirQromY}
    (hNoCol : ¬ DbHasCollision whirObs D) {r : UInt64} {stPrev dPow : Digest64} {nonce : UInt64}
    {yAbs yPow : WhirQromY} (hrPow : isWhirPowRoundFor R r = true)
    (hAbs : D (absorb1Key r stPrev dPow) = some yAbs)
    (hPow : D (powKey nonce stPrev) = some yPow) (hPow0 : yPow 0 = dPow) :
    ∀ ctr : UInt64,
      (whirOracleOfDbFor R D).hashBytes .whirSqueeze (squeezeMsg r (yAbs 0) ctr) =
        (xofOnlyOracle fun i => yPow i.succ).hashBytes .whirSqueeze (squeezeMsg r (yAbs 0) ctr) := by
  intro ctr
  rw [xofOnlyOracle_hashBytes_sqz]
  by_cases hctr : ctr.toNat < 24
  · rw [dite_eq_left hctr]
    have hpp := powParentOfDb_eq_of_noCol hNoCol hAbs rfl hPow hPow0
    exact whirOracleOfDbFor_hashBytes_sqz_pow hrPow hctr hpp
  · rw [dite_eq_right hctr]
    exact whirOracleOfDbFor_hashBytes_sqz_ge24 hctr

theorem qHash_allInDb_for {R : ℕ} {H : WhirQromX → WhirQromY} {D : WhirQromX → Option WhirQromY}
    {dom : Blake2bDomain} {bs : ByteArray} (hdom : dom ≠ .whirSqueeze)
    (hsz : bs.size ≤ whirMaxHashBytes)
    (hAll : AllQueriesInDb H D (qHash dom bs)) :
    let x := WhirQromX.hash dom (BoundedBytes.ofByteArray bs hsz)
    D x = some (H x) ∧ (qHash dom bs).run H = some (H x) ∧
    (whirOracleOfDbFor R D).hashBytes dom bs = (H x) 0 := by
  unfold qHash at hAll ⊢
  rw [dite_eq_left hsz] at hAll ⊢
  have hD : D (.hash dom (BoundedBytes.ofByteArray bs hsz)) =
      some (H (.hash dom (BoundedBytes.ofByteArray bs hsz))) := hAll.1
  exact ⟨hD, rfl, whirOracleOfDbFor_hashBytes_ne_sqz hdom hsz hD⟩

theorem qCompress_allInDb_for {R : ℕ} {H : WhirQromX → WhirQromY} {D : WhirQromX → Option WhirQromY}
    {dom : Blake2bDomain} {l r : Digest64} (hAll : AllQueriesInDb H D (qCompress dom l r)) :
    let x := WhirQromX.compress dom l r
    D x = some (H x) ∧ (qCompress dom l r).run H = (H x) 0 ∧
    (whirOracleOfDbFor R D).compressPair dom l r = (H x) 0 := by
  have hD : D (.compress dom l r) = some (H (.compress dom l r)) := hAll.1
  exact ⟨hD, rfl, whirOracleOfDbFor_compressPair_some hD⟩

theorem qObserveTagged_allInDb_for {R : ℕ} {H : WhirQromX → WhirQromY}
    {D : WhirQromX → Option WhirQromY} {ch : V7Challenger} {dom : Blake2bDomain} {bs : ByteArray}
    (hdom : dom ≠ .whirSqueeze) (hsz : bs.size ≤ whirMaxHashBytes)
    (hAll : AllQueriesInDb H D (qObserveTagged ch dom bs)) :
    let x := WhirQromX.hash dom (BoundedBytes.ofByteArray bs hsz)
    D x = some (H x) ∧
    (qObserveTagged ch dom bs).run H = observeTaggedWith (whirOracleOfDbFor R D) ch dom bs ∧
    (whirOracleOfDbFor R D).hashBytes dom bs = (H x) 0 := by
  unfold qObserveTagged at hAll ⊢
  obtain ⟨h1, _⟩ := allQueriesInDb_bind.mp hAll
  obtain ⟨hD, hrun, hH⟩ := qHash_allInDb_for (R := R) hdom hsz h1
  refine ⟨hD, ?_, hH⟩
  unfold observeTaggedWith
  rw [run_bind_whir, hrun, hH]; rfl

theorem qObserveTagged_allInDb_ex_for {R : ℕ} {H : WhirQromX → WhirQromY}
    {D : WhirQromX → Option WhirQromY} {ch : V7Challenger} {dom : Blake2bDomain} {bs : ByteArray}
    (hdom : dom ≠ .whirSqueeze) (hsz : bs.size ≤ whirMaxHashBytes)
    (hAll : AllQueriesInDb H D (qObserveTagged ch dom bs)) :
    ∃ y : WhirQromY,
      D (.hash dom (BoundedBytes.ofByteArray bs hsz)) = some y ∧
      (qObserveTagged ch dom bs).run H = observeTaggedWith (whirOracleOfDbFor R D) ch dom bs ∧
      (whirOracleOfDbFor R D).hashBytes dom bs = y 0 :=
  ⟨_, qObserveTagged_allInDb_for (R := R) hdom hsz hAll⟩

theorem qFlush_allInDb_for {R : ℕ} {H : WhirQromX → WhirQromY} {D : WhirQromX → Option WhirQromY}
    {ch : V7Challenger} {r : UInt64} {st : Digest64} {pend : ByteArray}
    (hm : ChMeta ch r st pend) (hne : pend.size ≠ 0)
    (hsz : (absorbMsg (r + 1) st pend).size ≤ whirMaxHashBytes)
    (hAll : AllQueriesInDb H D (qFlush ch)) :
    let x := WhirQromX.hash .whirAbsorb (BoundedBytes.ofByteArray (absorbMsg (r + 1) st pend) hsz)
    D x = some (H x) ∧
    (qFlush ch).run H = (chFlushWith (whirOracleOfDbFor R D) ch, fun i => (H x) i.succ) ∧
    ChMeta (chFlushWith (whirOracleOfDbFor R D) ch) (r + 1) ((H x) 0) ByteArray.empty := by
  set x := WhirQromX.hash .whirAbsorb (BoundedBytes.ofByteArray (absorbMsg (r + 1) st pend) hsz)
  have hneCh : ch.pending.size ≠ 0 := by rw [hm.2.2.2.2]; exact hne
  have hbeq : (ch.pending.size == 0) = false := by rw [hm.2.2.2.2]; exact beq_false_of_ne hne
  have hmsg : absorbMsg (ch.round + 1) ch.state ch.pending = absorbMsg (r + 1) st pend := by
    rw [hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2]
  delta qFlush at hAll ⊢
  rw [ite_eq_right hneCh, hmsg] at hAll ⊢
  obtain ⟨h1, _⟩ := allQueriesInDb_bind.mp hAll
  obtain ⟨hD, hrun, hH⟩ := qHash_allInDb_for (R := R) (by decide) hsz h1
  obtain ⟨hmFl, _, _, _⟩ := chFlushWith_meta_for (R := R) hm hne hsz hD
  refine ⟨hD, ?_, hmFl⟩
  rw [run_bind_whir, hrun]
  change ({ ch with
      state := (H x) 0, round := ch.round + 1, pending := ByteArray.empty,
      squeezeCtr := 0, outWords := #[], outPos := 8 }, fun (i : Fin 24) => (H x) i.succ) =
    (chFlushWith (whirOracleOfDbFor R D) ch, fun (i : Fin 24) => (H x) i.succ)
  refine Prod.ext ?_ rfl
  unfold chFlushWith
  rw [hbeq, ite_eq_right Bool.false_ne_true, hm.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2]
  dsimp only
  rw [absorbMsg_eq_push, hH]

theorem qFlush_allInDb_ex_for {R : ℕ} {H : WhirQromX → WhirQromY}
    {D : WhirQromX → Option WhirQromY} {ch : V7Challenger} {r r' : UInt64}
    {st : Digest64} {pend : ByteArray}
    (hm : ChMeta ch r st pend) (hr : r + 1 = r') (hne : pend.size ≠ 0)
    (hsz : (absorbMsg r' st pend).size ≤ whirMaxHashBytes)
    (hAll : AllQueriesInDb H D (qFlush ch)) :
    ∃ y : WhirQromY,
      D (.hash .whirAbsorb (BoundedBytes.ofByteArray (absorbMsg r' st pend) hsz)) = some y ∧
      (qFlush ch).run H = (chFlushWith (whirOracleOfDbFor R D) ch, fun i => y i.succ) ∧
      ChMeta (chFlushWith (whirOracleOfDbFor R D) ch) r' (y 0) ByteArray.empty := by
  subst hr; exact ⟨_, qFlush_allInDb_for (R := R) hm hne hsz hAll⟩

theorem qPowFlush_allInDb_for {R : ℕ} {H : WhirQromX → WhirQromY} {D : WhirQromX → Option WhirQromY}
    {ch tPow t4 : V7Challenger} {r : UInt64} {st : Digest64} {pend : ByteArray}
    {nonce : Goldilocks} {dPow : Digest64}
    (hm : ChMeta ch r st pend) (hne : pend.size ≠ 0)
    (hsz : (absorbMsg (r + 1) st pend).size ≤ whirMaxHashBytes)
    (hpowDig : powDigestWith (whirOracleOfDbFor R D) ch nonce = (tPow, dPow))
    (ht4 : t4 = tPow.observeDigest64 dPow)
    (hAll : AllQueriesInDb H D (qPowFlush ch nonce)) :
    let xF := WhirQromX.hash .whirAbsorb (BoundedBytes.ofByteArray (absorbMsg (r + 1) st pend) hsz)
    let stF := (H xF) 0
    let xP := powKey nonce.val stF
    let xA := absorb1Key (r + 2) stF ((H xP) 0)
    D xF = some (H xF) ∧ D xP = some (H xP) ∧ D xA = some (H xA) ∧
    tPow = chFlushWith (whirOracleOfDbFor R D) ch ∧ dPow = (H xP) 0 ∧
    (qPowFlush ch nonce).run H = (chFlushWith (whirOracleOfDbFor R D) t4, fun i => (H xP) i.succ) ∧
    ChMeta (chFlushWith (whirOracleOfDbFor R D) t4) (r + 2) ((H xA) 0) ByteArray.empty := by
  set xF := WhirQromX.hash .whirAbsorb (BoundedBytes.ofByteArray (absorbMsg (r + 1) st pend) hsz)
  set stF := (H xF) 0
  set xP := powKey nonce.val stF
  set xA := absorb1Key (r + 2) stF ((H xP) 0)
  delta qPowFlush at hAll ⊢
  obtain ⟨hFl, hRest1⟩ := allQueriesInDb_bind.mp hAll
  obtain ⟨hDF, hRunF, hmF⟩ := qFlush_allInDb_for (R := R) hm hne hsz hFl
  rw [hRunF] at hRest1
  obtain ⟨hP, hRest2⟩ := allQueriesInDb_bind.mp hRest1
  rw [hmF.2.2.2.1] at hP
  obtain ⟨hDP, hRunP, hHP⟩ := qHash_allInDb_for (R := R) (by decide) (powMsg_size_le nonce.val stF) hP
  have hRunP' : (qHash .whirPow (powMsg nonce.val (chFlushWith (whirOracleOfDbFor R D) ch).state)).run H =
      some (H xP) := by rw [hmF.2.2.2.1]; exact hRunP
  rw [hRunP'] at hRest2
  obtain ⟨hA, _⟩ := allQueriesInDb_bind.mp hRest2
  have hr2 : (chFlushWith (whirOracleOfDbFor R D) ch).round + 1 = r + 2 := by
    rw [hmF.2.2.1, add_assoc]; rfl
  rw [hr2, hmF.2.2.2.1] at hA
  obtain ⟨hDA, hRunA, hHA⟩ :=
    qHash_allInDb_for (R := R) (by decide) (absorbMsg_digest64_size_le (r + 2) stF ((H xP) 0)) hA
  have hpowUnp : tPow = chFlushWith (whirOracleOfDbFor R D) ch ∧ dPow = (H xP) 0 :=
    powDigestWith_unp_aux (st := stF) (d := (H xP) 0) hpowDig hmF.2.2.2.1 hHP
  have hm4 : ChMeta t4 (r + 1) stF (digest64Bytes ((H xP) 0)) := by
    rw [ht4, hpowUnp.1, hpowUnp.2]
    exact observeDigest64_meta_empty hmF _
  have hneD : (digest64Bytes ((H xP) 0)).size ≠ 0 := by rw [digest64Bytes_size]; decide
  have hr11 : r + 1 + 1 = r + 2 := by rw [add_assoc]; rfl
  have hDA' : D (.hash .whirAbsorb (BoundedBytes.ofByteArray
      (absorbMsg (r + 1 + 1) stF (digest64Bytes ((H xP) 0)))
      (absorbMsg_digest64_size_le (r + 1 + 1) stF ((H xP) 0)))) = some (H xA) := by
    have hAux : ∀ r' : UInt64, r' = r + 2 →
        D (.hash .whirAbsorb (BoundedBytes.ofByteArray
          (absorbMsg r' stF (digest64Bytes ((H xP) 0)))
          (absorbMsg_digest64_size_le r' stF ((H xP) 0)))) = some (H xA) := by
      rintro _ rfl; exact hDA
    exact hAux (r + 1 + 1) hr11
  obtain ⟨hm4Fl, _, _, _⟩ := chFlushWith_meta_for (R := R) hm4 hneD
    (absorbMsg_digest64_size_le (r + 1 + 1) stF ((H xP) 0)) hDA'
  rw [hr11] at hm4Fl
  refine ⟨hDF, hDP, hDA, hpowUnp.1, hpowUnp.2, ?_, hm4Fl⟩
  rw [run_bind_whir, hRunF, run_bind_whir, hRunP', run_bind_whir]
  have hRunA' : (qHash .whirAbsorb (absorbMsg ((chFlushWith (whirOracleOfDbFor R D) ch).round + 1)
      (chFlushWith (whirOracleOfDbFor R D) ch).state (digest64Bytes ((H xP) 0)))).run H =
      some (H xA) := by rw [hr2, hmF.2.2.2.1]; exact hRunA
  rw [hRunA']
  set cf := chFlushWith (whirOracleOfDbFor R D) ch
  change ({ cf with
      state := (H xA) 0, round := cf.round + 1, pending := ByteArray.empty,
      squeezeCtr := 0, outWords := #[], outPos := 8 }, fun (i : Fin 24) => (H xP) i.succ) =
    (chFlushWith (whirOracleOfDbFor R D) t4, fun (i : Fin 24) => (H xP) i.succ)
  refine Prod.ext ?_ rfl
  unfold chFlushWith
  have hbeq4 : (t4.pending.size == 0) = false := by rw [hm4.2.2.2.2]; exact beq_false_of_ne hneD
  rw [hbeq4, ite_eq_right Bool.false_ne_true, hm4.1, hm4.2.2.1, hm4.2.2.2.1, hm4.2.2.2.2]
  dsimp only
  rw [absorbMsg_eq_push, hr11, hHA]
  exact v7Challenger_eq hmF.1 (hmF.2.1.trans hm4.2.1.symm) rfl hr2 rfl rfl rfl rfl

private theorem qPowFlush_allInDb_ex_for {R : ℕ} {H : WhirQromX → WhirQromY}
    {D : WhirQromX → Option WhirQromY}
    {ch tPow t4 : V7Challenger} {r r1 r2 : UInt64} {st : Digest64} {pend : ByteArray}
    {nonce : Goldilocks} {dPow : Digest64}
    (hm : ChMeta ch r st pend) (hr1 : r + 1 = r1) (hr2 : r + 2 = r2) (hne : pend.size ≠ 0)
    (hsz : (absorbMsg r1 st pend).size ≤ whirMaxHashBytes)
    (hpowDig : powDigestWith (whirOracleOfDbFor R D) ch nonce = (tPow, dPow))
    (ht4 : t4 = tPow.observeDigest64 dPow)
    (hAll : AllQueriesInDb H D (qPowFlush ch nonce)) :
    ∃ yF yP yA : WhirQromY,
      D (.hash .whirAbsorb (BoundedBytes.ofByteArray (absorbMsg r1 st pend) hsz)) = some yF ∧
      D (powKey nonce.val (yF 0)) = some yP ∧
      D (absorb1Key r2 (yF 0) (yP 0)) = some yA ∧
      tPow = chFlushWith (whirOracleOfDbFor R D) ch ∧ dPow = yP 0 ∧
      (qPowFlush ch nonce).run H = (chFlushWith (whirOracleOfDbFor R D) t4, fun i => yP i.succ) ∧
      ChMeta (chFlushWith (whirOracleOfDbFor R D) t4) r2 (yA 0) ByteArray.empty := by
  subst hr1; subst hr2; exact ⟨_, _, _, qPowFlush_allInDb_for (R := R) hm hne hsz hpowDig ht4 hAll⟩

theorem climbM_allInDb_for {R : ℕ} {H : WhirQromX → WhirQromY} {D : WhirQromX → Option WhirQromY} :
    ∀ (path : List Digest64) (idx : Nat) (dig : Digest64),
      AllQueriesInDb H D (climbM idx dig path) →
      ∀ p ∈ whirClimbPairs (whirOracleOfDbFor R D) idx dig path,
        (D (.compress .whirNode p.1 p.2)).isSome
  | [], _, _, _, _, hp => by simp [whirClimbPairs] at hp
  | sib :: rest, idx, dig, hAll, p, hp => by
    unfold climbM at hAll
    unfold whirClimbPairs at hp
    by_cases hmod : idx % 2 = 0
    · rw [ite_eq_left hmod] at hAll hp; dsimp only at hAll hp
      obtain ⟨hC, hRest⟩ := allQueriesInDb_bind.mp hAll
      obtain ⟨hD, hrun, hH⟩ := qCompress_allInDb_for (R := R) hC
      rw [hrun, ← hH] at hRest
      rcases List.mem_cons.mp hp with rfl | hmem
      · rw [hD]; rfl
      · exact climbM_allInDb_for rest (idx / 2) _ hRest p hmem
    · rw [ite_eq_right hmod] at hAll hp; dsimp only at hAll hp
      obtain ⟨hC, hRest⟩ := allQueriesInDb_bind.mp hAll
      obtain ⟨hD, hrun, hH⟩ := qCompress_allInDb_for (R := R) hC
      rw [hrun, ← hH] at hRest
      rcases List.mem_cons.mp hp with rfl | hmem
      · rw [hD]; rfl
      · exact climbM_allInDb_for rest (idx / 2) _ hRest p hmem

private theorem prunedLeavesM_allInDb_for {R : ℕ} {H : WhirQromX → WhirQromY}
    {D : WhirQromX → Option WhirQromY} {leafDom : Blake2bDomain}
    (hdom : leafDom ≠ .whirSqueeze) (top : Nat) :
    ∀ (l : List (Nat × List (Array ByteArray))),
      (∀ p ∈ l, ∃ lf : ByteArray, p.2 = [#[lf]] ∧ lf.size ≤ whirMaxHashBytes) →
      AllQueriesInDb H D (prunedLeavesM leafDom l) →
      (prunedLeavesM leafDom l).run H =
        l.map fun p =>
          { index := p.1, rows := p.2,
            digest := Merkle.groupDigest (whirMerkleHasherWith (whirOracleOfDbFor R D) leafDom)
              [{ width := 1, logHeight := top }] p.2 top,
            below := [(p.1, [])] }
  | [], _, _ => rfl
  | (idx, rows) :: rest, hmem, hAll => by
    obtain ⟨lf, hrows, hsz⟩ := hmem (idx, rows) List.mem_cons_self
    subst hrows
    unfold prunedLeavesM at hAll ⊢
    have hlf : ([#[lf]].headD #[]).getD 0 ByteArray.empty = lf := rfl
    rw [hlf] at hAll ⊢
    obtain ⟨h1, h2⟩ := allQueriesInDb_bind.mp hAll
    obtain ⟨hD, hrun, hH⟩ := qHash_allInDb_for (R := R) hdom hsz h1
    rw [hrun] at h2
    rw [run_bind_whir, hrun]
    obtain ⟨hRest, _⟩ := allQueriesInDb_bind.mp h2
    rw [run_bind_whir, prunedLeavesM_allInDb_for (R := R) hdom top rest
      (fun p hp => hmem p (List.mem_cons_of_mem _ hp)) hRest]
    have hget : ([lf] ++ []).toArray.getD 0 ByteArray.empty = lf := rfl
    simp only [OracleComp.run_pure, List.map_cons, Merkle.groupDigest, Merkle.groupRows,
      whirMerkleHasherWith, ↓reduceIte, hget, hH]

private theorem prunedAscendM_allInDb_for {R : ℕ} {H : WhirQromX → WhirQromY}
    {D : WhirQromX → Option WhirQromY} {leafDom : Blake2bDomain} {top h : Nat} (hlt : h < top) :
    ∀ (nodes : List (Pruned.Node ByteArray Digest64)) (supplied : List Digest64),
      AllQueriesInDb H D (prunedAscendM nodes supplied) →
      (prunedAscendM nodes supplied).run H =
        Pruned.ascend (whirMerkleHasherWith (whirOracleOfDbFor R D) leafDom)
          [{ width := 1, logHeight := top }] h nodes supplied
  | [], _, _ => by simp [prunedAscendM, Pruned.ascend]
  | [node], [], _ => by simp [prunedAscendM, Pruned.ascend]
  | [node], sib :: sup, hAll => by
    have hhf : Merkle.hasHeight [{ width := 1, logHeight := top }] h = false := by
      simp [Merkle.hasHeight, Nat.ne_of_gt hlt]
    unfold prunedAscendM at hAll ⊢
    by_cases hmod : node.index % 2 = 0
    · rw [ite_eq_left hmod] at hAll ⊢; dsimp only at hAll ⊢
      obtain ⟨hC, _⟩ := allQueriesInDb_bind.mp hAll
      rw [run_bind_whir]
      obtain ⟨_, hrun, hH⟩ := qCompress_allInDb_for (R := R) hC
      rw [hrun]
      simp [Pruned.ascend, Pruned.Node.parent, Merkle.inject, hhf, Merkle.parent,
        whirMerkleHasherWith, hmod, hH]
    · rw [ite_eq_right hmod] at hAll ⊢; dsimp only at hAll ⊢
      obtain ⟨hC, _⟩ := allQueriesInDb_bind.mp hAll
      rw [run_bind_whir]
      obtain ⟨_, hrun, hH⟩ := qCompress_allInDb_for (R := R) hC
      rw [hrun]
      simp [Pruned.ascend, Pruned.Node.parent, Merkle.inject, hhf, Merkle.parent,
        whirMerkleHasherWith, hmod, hH]
  | node :: next :: rest, supplied, hAll => by
    have hhf : Merkle.hasHeight [{ width := 1, logHeight := top }] h = false := by
      simp [Merkle.hasHeight, Nat.ne_of_gt hlt]
    unfold prunedAscendM at hAll ⊢; dsimp only at hAll ⊢
    by_cases heq : node.index / 2 = next.index / 2
    · rw [ite_eq_left heq] at hAll ⊢
      obtain ⟨hRec, hCont⟩ := allQueriesInDb_bind.mp hAll
      have hIh := prunedAscendM_allInDb_for (R := R) (leafDom := leafDom) hlt rest supplied hRec
      rw [run_bind_whir]
      unfold Pruned.ascend; dsimp only
      rw [ite_eq_left heq, ← hIh]
      cases ho : (prunedAscendM rest supplied).run H with
      | none => rfl
      | some p =>
        rw [ho] at hCont; dsimp only at hCont ⊢
        by_cases hmod : node.index % 2 = 0
        · rw [ite_eq_left hmod] at hCont ⊢; dsimp only at hCont ⊢
          obtain ⟨hC, _⟩ := allQueriesInDb_bind.mp hCont
          rw [run_bind_whir]
          obtain ⟨_, hrun, hH⟩ := qCompress_allInDb_for (R := R) hC
          rw [hrun]
          simp [Pruned.Node.parent, Merkle.inject, hhf, Merkle.parent,
            whirMerkleHasherWith, hmod, hH]
        · rw [ite_eq_right hmod] at hCont ⊢; dsimp only at hCont ⊢
          obtain ⟨hC, _⟩ := allQueriesInDb_bind.mp hCont
          rw [run_bind_whir]
          obtain ⟨_, hrun, hH⟩ := qCompress_allInDb_for (R := R) hC
          rw [hrun]
          simp [Pruned.Node.parent, Merkle.inject, hhf, Merkle.parent,
            whirMerkleHasherWith, hmod, hH]
    · rw [ite_eq_right heq] at hAll ⊢
      unfold Pruned.ascend; dsimp only; rw [ite_eq_right heq]
      cases supplied with
      | nil => rfl
      | cons sib sup' =>
        dsimp only at hAll ⊢
        obtain ⟨hRec, hCont⟩ := allQueriesInDb_bind.mp hAll
        have hIh := prunedAscendM_allInDb_for (R := R) (leafDom := leafDom) hlt (next :: rest) sup' hRec
        rw [run_bind_whir, ← hIh]
        cases ho : (prunedAscendM (next :: rest) sup').run H with
        | none => rfl
        | some p =>
          rw [ho] at hCont; dsimp only at hCont ⊢
          by_cases hmod : node.index % 2 = 0
          · rw [ite_eq_left hmod] at hCont ⊢; dsimp only at hCont ⊢
            obtain ⟨hC, _⟩ := allQueriesInDb_bind.mp hCont
            rw [run_bind_whir]
            obtain ⟨_, hrun, hH⟩ := qCompress_allInDb_for (R := R) hC
            rw [hrun]
            simp [Pruned.Node.parent, Merkle.inject, hhf, Merkle.parent,
              whirMerkleHasherWith, hmod, hH]
          · rw [ite_eq_right hmod] at hCont ⊢; dsimp only at hCont ⊢
            obtain ⟨hC, _⟩ := allQueriesInDb_bind.mp hCont
            rw [run_bind_whir]
            obtain ⟨_, hrun, hH⟩ := qCompress_allInDb_for (R := R) hC
            rw [hrun]
            simp [Pruned.Node.parent, Merkle.inject, hhf, Merkle.parent,
              whirMerkleHasherWith, hmod, hH]

private theorem prunedWalkM_allInDb_for {R : ℕ} {H : WhirQromX → WhirQromY}
    {D : WhirQromX → Option WhirQromY} {leafDom : Blake2bDomain} {top : Nat} :
    ∀ (h : Nat) (_hle : h ≤ top) (nodes : List (Pruned.Node ByteArray Digest64)) (supplied : List Digest64),
      AllQueriesInDb H D (prunedWalkM h nodes supplied) →
      (prunedWalkM h nodes supplied).run H =
        Pruned.walk (whirMerkleHasherWith (whirOracleOfDbFor R D) leafDom)
          [{ width := 1, logHeight := top }] h nodes supplied
  | 0, _, _, _, _ => rfl
  | h + 1, hle, nodes, supplied, hAll => by
    unfold prunedWalkM at hAll ⊢
    obtain ⟨hA, hCont⟩ := allQueriesInDb_bind.mp hAll
    have hAeq := prunedAscendM_allInDb_for (R := R) (leafDom := leafDom) (by omega : h < top) nodes supplied hA
    rw [run_bind_whir]
    unfold Pruned.walk; rw [← hAeq]
    cases ho : (prunedAscendM nodes supplied).run H with
    | none => rfl
    | some p =>
      rw [ho] at hCont; dsimp only at hCont ⊢
      have hlen := prunedAscendM_length_le H nodes supplied p.1 p.2 ho
      rw [ite_eq_left hlen] at hCont ⊢
      exact prunedWalkM_allInDb_for h (by omega) p.1 p.2 hCont

private theorem verifyOpeningsM_allInDb_for {R : ℕ} {H : WhirQromX → WhirQromY}
    {D : WhirQromX → Option WhirQromY} {leafDom : Blake2bDomain}
    (hdom : leafDom ≠ .whirSqueeze) (logLeaves : Nat) :
    ∀ (xs : List (Nat × Array (Array ByteArray) × List Digest64)),
      AllQueriesInDb H D (verifyOpeningsM leafDom logLeaves xs) →
      ∀ t ∈ xs, ∀ (lf : ByteArray) (hsz : lf.size ≤ whirMaxHashBytes),
        t.2.1 = #[#[lf]] → t.2.2.length = logLeaves →
        (D (.hash leafDom (BoundedBytes.ofByteArray lf hsz))).isSome ∧
        ∀ p ∈ whirClimbPairs (whirOracleOfDbFor R D) t.1 ((whirOracleOfDbFor R D).hashBytes leafDom lf) t.2.2,
          (D (.compress .whirNode p.1 p.2)).isSome
  | [], _, _, ht, _, _, _, _ => by cases ht
  | (idx, row, path) :: rest, hAll, t, ht, lf, hsz, hrow, hlen => by
    unfold verifyOpeningsM at hAll
    obtain ⟨hQ, hCont1⟩ := allQueriesInDb_bind.mp hAll
    obtain ⟨hCl, hRest⟩ := allQueriesInDb_bind.mp hCont1
    rcases List.mem_cons.mp ht with rfl | hmem
    · dsimp only at hrow hlen
      subst hrow
      have hlf : (#[#[lf]].getD 0 #[]).getD 0 ByteArray.empty = lf := rfl
      rw [hlf] at hQ hCl
      obtain ⟨hD, hrun, hH⟩ := qHash_allInDb_for (R := R) hdom hsz hQ
      rw [hrun] at hCl; dsimp only at hCl
      have htake : path.take logLeaves = path := List.take_of_length_le hlen.le
      rw [htake, ← hH] at hCl
      exact ⟨by rw [hD]; rfl, climbM_allInDb_for path idx _ hCl⟩
    · exact verifyOpeningsM_allInDb_for hdom logLeaves rest hRest t hmem lf hsz hrow hlen

/-- Exact Merkle key-recording predicate for ANY WHIR round under `whirOracleOfDbFor R D`. -/
def merkleOpeningKeysInDbFor (R : ℕ) (D : WhirQromX → Option WhirQromY) (leafDom : Blake2bDomain)
    (logLeaves : ℕ) (queries : Array ℕ) (openedRows : Array (Array (Array ByteArray)))
    (siblings : Array Digest64) : Prop :=
  let H := whirOracleOfDbFor R D
  ∀ (q idx : ℕ) (leaf : ByteArray) (hsz : leaf.size ≤ whirMaxHashBytes),
    queries[q]? = some idx → openedRows[q]? = some #[#[leaf]] →
    (D (.hash leafDom (BoundedBytes.ofByteArray leaf hsz))).isSome ∧
    ∀ paths path,
      restorePaths (whirMerkleHasherWith H leafDom)
        #[{ width := 1, logHeight := logLeaves }] queries openedRows ⟨siblings⟩ = some paths →
      paths[q]? = some path →
      ∀ p ∈ whirClimbPairs H idx (H.hashBytes leafDom leaf) path,
        (D (.compress .whirNode p.1 p.2)).isSome

theorem prunedOpeningM_allInDb_for {R : ℕ} {H : WhirQromX → WhirQromY}
    {D : WhirQromX → Option WhirQromY} {leafDom : Blake2bDomain} (hdom : leafDom ≠ .whirSqueeze)
    {root : Digest64} {logLeaves : Nat}
    {queries : Array Nat} {openedRows : Array (Array (Array ByteArray))}
    {siblings : Array Digest64}
    (hacc : (prunedMmcs (whirMerkleHasherWith (whirOracleOfDbFor R D) leafDom)).verifyMultiBatch root
      #[{ width := 1, logHeight := logLeaves }] queries openedRows ⟨siblings⟩ = true)
    (hrows : ∀ i (_hi : i < queries.size), ∃ lf : ByteArray,
      openedRows[i]? = some #[#[lf]] ∧ lf.size ≤ whirMaxHashBytes)
    (hAll : AllQueriesInDb H D (prunedOpeningM leafDom logLeaves queries openedRows siblings)) :
    merkleOpeningKeysInDbFor R D leafDom logLeaves queries openedRows siblings := by
  obtain ⟨paths0, hrest0, hver0⟩ := prunedMmcs_accepts hacc
  have hrestU := hrest0
  unfold restorePaths at hrestU
  have hszEq : openedRows.size = queries.size := by
    by_contra hne
    have hb : (openedRows.size != queries.size) = true := bne_iff_ne.mpr hne
    simp [hb] at hrestU
  set qs := queries.toList.zip (openedRows.toList.map (·.toList))
  set ascending := qs.mergeSort fun a b => a.1 ≤ b.1
  set uniq := ascending.eraseRepsBy fun a b => a.1 == b.1
  have hlenU : uniq.length ≤ queries.size := by
    have h1 : uniq.length ≤ ascending.length :=
      eraseRepsBy_length_le (fun a b : Nat × List (Array ByteArray) => a.1 == b.1) ascending
    have h2 : ascending.length = qs.length := List.length_mergeSort _
    have h3 : qs.length ≤ queries.size := by
      simp only [qs, List.length_zip, Array.length_toList, List.length_map, hszEq, min_self]
      exact le_rfl
    omega
  delta prunedOpeningM at hAll; dsimp only at hAll
  rw [dite_eq_left hszEq, dite_eq_left hlenU] at hAll
  obtain ⟨hL, hCont1⟩ := allQueriesInDb_bind.mp hAll
  have hmemU : ∀ p ∈ uniq, ∃ lf : ByteArray, p.2 = [#[lf]] ∧ lf.size ≤ whirMaxHashBytes := by
    intro p hp
    have hpA : p ∈ ascending := mem_of_mem_eraseRepsBy _ _ _ hp
    have hpQ : p ∈ qs := (List.mem_mergeSort (le := fun a b : Nat × List (Array ByteArray) => a.1 ≤ b.1)).mp hpA
    obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hpQ
    have hkQ : k < queries.size := by
      simp only [qs, List.length_zip, Array.length_toList, List.length_map, hszEq, min_self] at hk
      exact hk
    obtain ⟨lf, hor, hszLf⟩ := hrows k hkQ
    have hor' : openedRows[k]'(by omega) = #[#[lf]] := by
      rw [Array.getElem?_eq_getElem (by omega)] at hor; exact Option.some.inj hor
    refine ⟨lf, ?_, hszLf⟩
    rw [← hget]; simp [qs, hor']
  have hLrun := prunedLeavesM_allInDb_for (R := R) hdom logLeaves uniq hmemU hL
  have hLlen : ((prunedLeavesM leafDom uniq).run H).length ≤ queries.size := by
    rw [prunedLeavesM_length]; exact hlenU
  rw [dite_eq_left hLlen] at hCont1
  obtain ⟨hW, hCont2⟩ := allQueriesInDb_bind.mp hCont1
  have hWrun := prunedWalkM_allInDb_for (R := R) (leafDom := leafDom) (top := logLeaves) logLeaves le_rfl _ _ hW
  have hmax : Merkle.maxLogHeight [{ width := 1, logHeight := logLeaves }] = logLeaves := by
    simp [Merkle.maxLogHeight]
  have hL_eq : (prunedLeavesM leafDom uniq).run H =
      Pruned.leaves (whirMerkleHasherWith (whirOracleOfDbFor R D) leafDom)
        [{ width := 1, logHeight := logLeaves }] logLeaves qs := hLrun
  rw [hL_eq] at hWrun
  obtain ⟨rootNodes, hWalkEq, hMapEq⟩ := restorePaths_singleton_eq hszEq hrest0
  rw [hL_eq, hWrun, hWalkEq] at hCont2; dsimp only at hCont2
  rw [hMapEq] at hCont2
  have hVerAll := hver0
  simp only [Merkle.verifyOpenings, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    List.mem_range] at hVerAll
  have hPathsSz : paths0.size = queries.size := by have h1 := hVerAll.1.2; omega
  intro q idx leaf hsz hqi hor
  have hqLt : q < queries.size := (Array.getElem?_eq_some_iff.mp hqi).1
  have hqEq : queries[q]'hqLt = idx := Option.some.inj ((Array.getElem?_eq_getElem hqLt).symm.trans hqi)
  have horEq : openedRows[q]'(by omega) = #[#[leaf]] :=
    Option.some.inj ((Array.getElem?_eq_getElem (by omega)).symm.trans hor)
  have hp0Some : paths0[q]? = some (paths0[q]'(by omega)) := Array.getElem?_eq_getElem (by omega)
  have hop := hVerAll.2 q hqLt
  rw [hqi, hor, hp0Some] at hop
  obtain ⟨_, hplen, _⟩ := Merkle.verifyOpening_eq_true hop
  have hplen' : (paths0[q]'(by omega)).length = logLeaves := by simpa [hmax] using hplen
  have hmemT : (idx, #[#[leaf]], paths0[q]'(by omega)) ∈
      (queries.toList.zip (openedRows.toList.zip paths0.toList)).map fun (i, (r, p)) => (i, r, p) := by
    refine List.mem_map.mpr ⟨(idx, (#[#[leaf]], paths0[q]'(by omega))), ?_, rfl⟩
    have hltZ : q < (queries.toList.zip (openedRows.toList.zip paths0.toList)).length := by
      simp [List.length_zip, Array.length_toList, hszEq, hPathsSz, hqLt]
    have hgetZ : (queries.toList.zip (openedRows.toList.zip paths0.toList))[q]'hltZ =
        (idx, (#[#[leaf]], paths0[q]'(by omega))) := by simp [hqEq, horEq]
    rw [← hgetZ]; exact List.getElem_mem hltZ
  obtain ⟨hRecLeaf, hRecClimb⟩ :=
    verifyOpeningsM_allInDb_for (R := R) hdom logLeaves _ hCont2 _ hmemT leaf hsz rfl hplen'
  refine ⟨hRecLeaf, fun paths path hrest hpath => ?_⟩
  have hpEq : paths = paths0 := Option.some.inj (hrest.symm.trans hrest0)
  subst hpEq
  have hpathEq : path = paths[q]'(by omega) := Option.some.inj (hpath.symm.trans hp0Some)
  subst hpathEq
  exact hRecClimb

theorem qHashDigest_run_eq_for {R : ℕ} {H : WhirQromX → WhirQromY} {D : WhirQromX → Option WhirQromY}
    {dom : Blake2bDomain} {bs : ByteArray} (hdom : dom ≠ .whirSqueeze)
    (hAll : AllQueriesInDb H D (qHashDigest dom bs)) :
    (qHashDigest dom bs).run H = (whirOracleOfDbFor R D).hashBytes dom bs := by
  unfold qHashDigest at hAll ⊢
  obtain ⟨h1, _⟩ := allQueriesInDb_bind.mp hAll
  rw [run_bind_whir]
  by_cases hsz : bs.size ≤ whirMaxHashBytes
  · obtain ⟨_, hrun, hH⟩ := qHash_allInDb_for (R := R) hdom hsz h1
    rw [hrun, hH]; rfl
  · rw [qHash_run_none hsz]
    unfold whirOracleOfDbFor whirOracleOfPreds; dsimp only
    rw [beq_false_of_ne hdom, ite_eq_right Bool.false_ne_true, dite_eq_right hsz]; rfl

theorem qInitChallenger_allInDb_for {R : ℕ} {H : WhirQromX → WhirQromY}
    {D : WhirQromX → Option WhirQromY} {p : WhirParams} {evalPoint targets : Array GoldilocksExt5}
    (hAll : AllQueriesInDb H D (qInitChallenger p evalPoint targets)) :
    (qInitChallenger p evalPoint targets).run H =
      initWhirChallengerMultiWith (whirOracleOfDbFor R D) p evalPoint targets := by
  unfold qInitChallenger at hAll ⊢
  obtain ⟨h1, hCont⟩ := allQueriesInDb_bind.mp hAll
  have hr1 := qHashDigest_run_eq_for (R := R) (by decide : Blake2bDomain.whirTranscriptInit ≠ .whirSqueeze) h1
  rw [hr1] at hCont
  rw [run_bind_whir, hr1]
  obtain ⟨h2, _⟩ := allQueriesInDb_bind.mp hCont
  have hr2 := qHashDigest_run_eq_for (R := R) (by decide : Blake2bDomain.whirAbsorb ≠ .whirSqueeze) h2
  rw [run_bind_whir, hr2, initWhirChallengerMultiWith_eq, chInitWith_eq]
  rfl

theorem qReadOod2_allInDb_for {R : ℕ} {H : WhirQromX → WhirQromY} {D : WhirQromX → Option WhirQromY}
    {cur cur' : TwoCursor} {ch ch' : V7Challenger} {oods : Array (GoldilocksExt5 × GoldilocksExt5)}
    {r : UInt64} {st : Digest64} {xof : Fin 24 → Digest64}
    (hm : ChMeta ch r st ByteArray.empty)
    (hEq : ∀ ctr : UInt64,
      (whirOracleOfDbFor R D).hashBytes .whirSqueeze (squeezeMsg r st ctr) =
        (xofOnlyOracle xof).hashBytes .whirSqueeze (squeezeMsg r st ctr))
    (hoods : readOodSamplesWith (whirOracleOfDbFor R D) cur ch 2 = some (cur', ch', oods))
    (hAll : AllQueriesInDb H D (qReadOod2 cur ch xof)) :
    ∃ (yO0 yO1 : WhirQromY),
      D (ext5HashKey .whirOod (oods[0]!).2) = some yO0 ∧
      D (ext5HashKey .whirOod (oods[1]!).2) = some yO1 ∧
      (qReadOod2 cur ch xof).run H = some (cur', ch') ∧
      ChMeta ch' r st (digest64PairBytes (yO0 0) (yO1 0)) := by
  obtain ⟨hsz, chs1, curs2, chs2, h10, h20, h2L, hc0, hcL, h1st, h2st⟩ :=
    readOodSamplesWith_extract hoods
  have ho0E : oods[0]! = oods[0]'(by omega) := getElem!_pos oods 0 (by omega)
  have ho1E : oods[1]! = oods[1]'(by omega) := getElem!_pos oods 1 (by omega)
  have hs0 := h1st 0
  have hs1 := h1st 1
  change sampleChallengeExt5With (whirOracleOfDbFor R D) (chs1 0) = some (chs1 1, (oods[0]'(by omega)).1) at hs0
  change sampleChallengeExt5With (whirOracleOfDbFor R D) (chs1 1) = some (chs1 (Fin.last 2), (oods[1]'(by omega)).1) at hs1
  rw [h10] at hs0
  have hfl0 : chFlushWith (whirOracleOfDbFor R D) ch = ch := chFlushWith_eq_of_empty hm.2.2.2.2
  have hm1 := sampleChallengeExt5With_meta (by rwa [hfl0]) hs0
  have hfl1 : chFlushWith (whirOracleOfDbFor R D) (chs1 1) = chs1 1 := chFlushWith_eq_of_empty hm1.2.2.2.2
  have hm2 : ChMeta (chs2 0) r st ByteArray.empty := by
    rw [h20]; exact sampleChallengeExt5With_meta (by rwa [hfl1]) hs1
  have hpts : sampleOodPtsXof xof 2 ch = some (chs2 0) := by
    have hs0X : sampleChallengeExt5With (xofOnlyOracle xof) ch = some (chs1 1, (oods[0]'(by omega)).1) := by
      rw [← sampleChallengeExt5With_congr_flushed hm hEq]; exact hs0
    have hs1X : sampleChallengeExt5With (xofOnlyOracle xof) (chs1 1) =
        some (chs1 (Fin.last 2), (oods[1]'(by omega)).1) := by
      rw [← sampleChallengeExt5With_congr_flushed hm1 hEq]; exact hs1
    simp only [sampleOodPtsXof, hs0X, hs1X, h20]
  obtain ⟨hr0, hobs0⟩ := h2st 0
  obtain ⟨hr1, hobs1⟩ := h2st 1
  change (curs2 0).readFrontExt5 = some (curs2 1, (oods[0]'(by omega)).2) at hr0
  change chs2 1 = observeTaggedWith (whirOracleOfDbFor R D) (chs2 0) .whirOod
    (GoldilocksExt5.pushBytes ByteArray.empty (oods[0]'(by omega)).2) at hobs0
  change (curs2 1).readFrontExt5 = some (curs2 (Fin.last 2), (oods[1]'(by omega)).2) at hr1
  change chs2 (Fin.last 2) = observeTaggedWith (whirOracleOfDbFor R D) (chs2 1) .whirOod
    (GoldilocksExt5.pushBytes ByteArray.empty (oods[1]'(by omega)).2) at hobs1
  rw [hc0] at hr0; rw [hcL] at hr1; rw [h2L] at hobs1
  delta qReadOod2 at hAll ⊢
  rw [hpts] at hAll ⊢; dsimp only at hAll ⊢
  rw [hr0] at hAll ⊢; dsimp only at hAll ⊢
  obtain ⟨hO0, hCont1⟩ := allQueriesInDb_bind.mp hAll
  obtain ⟨hDO0, hRunO0, hHO0⟩ :=
    qObserveTagged_allInDb_for (R := R) (by decide) (ext5Bytes_size_le _) hO0
  rw [hRunO0, ← hobs0] at hCont1
  rw [run_bind_whir, hRunO0, ← hobs0]
  rw [hr1] at hCont1 ⊢; dsimp only at hCont1 ⊢
  obtain ⟨hO1, _⟩ := allQueriesInDb_bind.mp hCont1
  obtain ⟨hDO1, hRunO1, hHO1⟩ :=
    qObserveTagged_allInDb_for (R := R) (by decide) (ext5Bytes_size_le _) hO1
  rw [run_bind_whir, hRunO1, ← hobs1]
  have hmO0 : ChMeta (chs2 1) r st (digest64Bytes ((H (ext5HashKey .whirOod (oods[0]'(by omega)).2)) 0)) := by
    rw [hobs0]; unfold observeTaggedWith; rw [hHO0]
    exact observeDigest64_meta_empty hm2 _
  have hmO1 : ChMeta ch' r st (digest64PairBytes
      ((H (ext5HashKey .whirOod (oods[0]'(by omega)).2)) 0)
      ((H (ext5HashKey .whirOod (oods[1]'(by omega)).2)) 0)) := by
    rw [hobs1]; unfold observeTaggedWith; rw [hHO1]
    exact observeDigest64_meta_one hmO0 _
  refine ⟨H (ext5HashKey .whirOod (oods[0]'(by omega)).2),
    H (ext5HashKey .whirOod (oods[1]'(by omega)).2),
    by rw [ho0E]; exact hDO0, by rw [ho1E]; exact hDO1, rfl, hmO1⟩

theorem qRunSumcheckRounds_allInDb_for {R : ℕ} {H : WhirQromX → WhirQromY}
    {D : WhirQromX → Option WhirQromY} (hNoCol : ¬ DbHasCollision whirObs D) :
    ∀ (n : ℕ) (rStart : UInt64) (stIn : Digest64) (cur cur' : TwoCursor) (ch ch' : V7Challenger)
      (chs : Fin (n + 1) → V7Challenger) (curs : Fin (n + 1) → TwoCursor)
      (c0s c2s : Fin n → GoldilocksExt5) (alphas : Fin n → GoldilocksExt5),
      ChMeta ch rStart stIn ByteArray.empty →
      curs 0 = cur → curs (Fin.last n) = cur' →
      chs 0 = ch → chs (Fin.last n) = ch' →
      (∀ j : Fin n, isWhirAbsSqzRoundFor R (rStart + (j.val + 1).toUInt64) = true) →
      (∀ j : Fin n, ∃ cMid,
        (curs j.castSucc).readFrontExt5 = some (cMid, c0s j) ∧
        cMid.readFrontExt5 = some (curs j.succ, c2s j) ∧
        sampleChallengeExt5With (whirOracleOfDbFor R D)
          (observeTaggedWith (whirOracleOfDbFor R D) (chs j.castSucc) .whirSumcheck
            (encodeSumcheckRound (c0s j) (c2s j))) = some (chs j.succ, alphas j)) →
      AllQueriesInDb H D (qRunSumcheckRounds n cur ch) →
      (qRunSumcheckRounds n cur ch).run H = some (cur', ch') ∧
      ChMeta ch' (rStart + n.toUInt64) ch'.state ByteArray.empty ∧
      AllScStepsInDb D rStart n c0s c2s chs
  | 0, rStart, stIn, cur, cur', ch, ch', chs, curs, _, _, _, hm, hc0, hcL, hch0, hchL, _, _, _ => by
    have hcurEq : cur = cur' := by
      have : (0 : Fin 1) = Fin.last 0 := Fin.ext rfl; rw [← hc0, this, hcL]
    have hchEq : ch = ch' := by
      have : (0 : Fin 1) = Fin.last 0 := Fin.ext rfl; rw [← hch0, this, hchL]
    subst hcurEq hchEq
    refine ⟨rfl, ?_, fun j => Fin.elim0 j⟩
    have hr0 : rStart + (0 : ℕ).toUInt64 = rStart := by
      change rStart + 0 = rStart; exact add_zero rStart
    rw [hr0]; exact ⟨hm.1, hm.2.1, hm.2.2.1, rfl, hm.2.2.2.2⟩
  | n + 1, rStart, stIn, cur, cur', ch, ch', chs, curs, c0s, c2s, alphas,
      hm, hc0, hcL, hch0, hchL, hrAbs, hstep, hAll => by
    obtain ⟨cMid0, hr0a, hr0b, hs0⟩ := hstep 0
    change (curs 0).readFrontExt5 = some (cMid0, c0s 0) at hr0a
    change cMid0.readFrontExt5 = some (curs (0 : Fin (n + 1)).succ, c2s 0) at hr0b
    change sampleChallengeExt5With (whirOracleOfDbFor R D)
      (observeTaggedWith (whirOracleOfDbFor R D) (chs 0) .whirSumcheck
        (encodeSumcheckRound (c0s 0) (c2s 0))) = some (chs (0 : Fin (n + 1)).succ, alphas 0) at hs0
    rw [hc0] at hr0a; rw [hch0] at hs0
    unfold qRunSumcheckRounds at hAll ⊢
    rw [hr0a] at hAll ⊢; dsimp only at hAll ⊢
    rw [hr0b] at hAll ⊢; dsimp only at hAll ⊢
    obtain ⟨hObs, hCont1⟩ := allQueriesInDb_bind.mp hAll
    obtain ⟨hDSc, hRunObs, hHSc⟩ := qObserveTagged_allInDb_for (R := R) (by decide) (scRoundBytes_size_le _ _) hObs
    rw [hRunObs] at hCont1
    rw [run_bind_whir, hRunObs]
    have hmObs : ChMeta (observeTaggedWith (whirOracleOfDbFor R D) ch .whirSumcheck
        (encodeSumcheckRound (c0s 0) (c2s 0))) rStart stIn
        (digest64Bytes ((H (scHashKey (c0s 0) (c2s 0))) 0)) := by
      unfold observeTaggedWith; rw [hHSc]
      exact observeDigest64_meta_empty hm _
    obtain ⟨hFl, hCont2⟩ := allQueriesInDb_bind.mp hCont1
    have hneB : (digest64Bytes ((H (scHashKey (c0s 0) (c2s 0))) 0)).size ≠ 0 := by
      rw [digest64Bytes_size]; decide
    obtain ⟨hDAbs, hRunFl, hmFl⟩ :=
      qFlush_allInDb_for (R := R) hmObs hneB (absorbMsg_digest64_size_le (rStart + 1) stIn _) hFl
    rw [hRunFl] at hCont2; dsimp only at hCont2
    rw [run_bind_whir, hRunFl]; dsimp only
    have hr1 : isWhirAbsSqzRoundFor R (rStart + 1) = true := by
      have h0 := hrAbs 0; simpa using h0
    have hXofEq := xofOnlyOracle_eq_db_abs_for (R := R) hNoCol hr1 hDAbs
    have hs0Fl : sampleChallengeExt5With
        (xofOnlyOracle fun i => (H (WhirQromX.hash .whirAbsorb
          (BoundedBytes.ofByteArray (absorbMsg (rStart + 1) stIn
            (digest64Bytes ((H (scHashKey (c0s 0) (c2s 0))) 0)))
            (absorbMsg_digest64_size_le (rStart + 1) stIn ((H (scHashKey (c0s 0) (c2s 0))) 0))))) i.succ)
        (chFlushWith (whirOracleOfDbFor R D) (observeTaggedWith (whirOracleOfDbFor R D) ch .whirSumcheck
          (encodeSumcheckRound (c0s 0) (c2s 0)))) =
        some (chs (0 : Fin (n + 1)).succ, alphas 0) := by
      rw [← sampleChallengeExt5With_congr_flushed hmFl hXofEq, ← sampleChallengeExt5With_eq_flush]
      exact hs0
    rw [hs0Fl] at hCont2 ⊢; dsimp only at hCont2 ⊢
    have hmNext : ChMeta (chs (0 : Fin (n + 1)).succ) (rStart + 1)
        ((H (absorb1Key (rStart + 1) stIn ((H (scHashKey (c0s 0) (c2s 0))) 0))) 0) ByteArray.empty :=
      sampleChallengeExt5With_meta hmFl hs0
    have hAddShift : ∀ k : ℕ, (rStart + 1) + (k + 1).toUInt64 = rStart + ((k + 1) + 1).toUInt64 := fun k => by
      have hnat : (1 : UInt64) + (k + 1).toUInt64 = ((k + 1) + 1).toUInt64 := by
        apply UInt64.toNat_inj.mp
        simp [Nat.toUInt64, UInt64.toNat_add, Nat.add_comm]
      rw [add_assoc, hnat]
    have hAddN : (rStart + 1) + n.toUInt64 = rStart + (n + 1).toUInt64 := by
      have hnat : (1 : UInt64) + n.toUInt64 = (n + 1).toUInt64 := by
        apply UInt64.toNat_inj.mp
        simp [Nat.toUInt64, UInt64.toNat_add, Nat.add_comm]
      rw [add_assoc, hnat]
    obtain ⟨hRunTail, hmFin, hScTail⟩ := qRunSumcheckRounds_allInDb_for (R := R) hNoCol n (rStart + 1)
      ((H (absorb1Key (rStart + 1) stIn ((H (scHashKey (c0s 0) (c2s 0))) 0))) 0)
      (curs (0 : Fin (n + 1)).succ) cur' (chs (0 : Fin (n + 1)).succ) ch'
      (fun k => chs k.succ) (fun k => curs k.succ)
      (fun j => c0s j.succ) (fun j => c2s j.succ) (fun j => alphas j.succ)
      hmNext rfl hcL rfl hchL
      (fun j => by rw [hAddShift j.val]; exact hrAbs j.succ)
      (fun j => hstep j.succ) hCont2
    refine ⟨hRunTail, by rwa [hAddN] at hmFin, fun j => ?_⟩
    refine Fin.cases ?_ ?_ j
    · have h01 : (0 + 1 : ℕ).toUInt64 = 1 := rfl
      have hst0 : (chs 0).state = stIn := by rw [hch0]; exact hm.2.2.2.1
      refine ⟨H (scHashKey (c0s 0) (c2s 0)),
        H (absorb1Key (rStart + 1) stIn ((H (scHashKey (c0s 0) (c2s 0))) 0)), hDSc, ?_, ?_⟩
      · dsimp only [Fin.castSucc_zero, Fin.val_zero]; rw [h01, hst0]; exact hDAbs
      · dsimp only [Fin.val_zero]; rw [h01]; exact hmNext
    · intro k
      obtain ⟨ySc, yAbs, h1, h2, h3⟩ := hScTail k
      rw [hAddShift k.val] at h2 h3
      exact ⟨ySc, yAbs, h1, h2, h3⟩

/-- Monadic final WHIR round at arbitrary round index `rFin` (`R - 1`). -/
noncomputable def qFinalRoundFor (pAct : WhirParams) (rFin : Nat) (cur : TwoCursor) (ch : V7Challenger) :
    WhirComp (Option (TwoCursor × V7Challenger)) :=
  match pAct.queries[rFin]? with
  | none => .pure none
  | some qFin =>
    let logLeaves := pAct.roundLeaves rFin
    (qRunSumcheckRounds 3 cur ch).bind fun o1 =>
      match o1 with
      | none => .pure none
      | some (c1, t1) =>
        match qReadResCoeffs (2 ^ pAct.logFinalPolyLen) c1 ByteArray.empty with
        | none => .pure none
        | some (c2, resBytes) =>
          (qObserveTagged t1 .whirSumcheck resBytes).bind fun t2 =>
            match c2.readFrontBase with
            | none => .pure none
            | some (c4, nonce) =>
              (qPowFlush t2 nonce).bind fun (t4Fl, xofPow) =>
                match sampleQueryIndicesWith (xofOnlyOracle xofPow) t4Fl logLeaves qFin with
                | none => .pure none
                | some (t5, queries) =>
                  match parsePrunedOpening c4 logLeaves queries (8 * 40) pAct.zkSaltBytes with
                  | none => .pure none
                  | some (c5, openedRows, _, siblings) =>
                    (if queries.size ≤ qFin then
                      prunedOpeningM pAct.mode.leafDomain logLeaves queries openedRows siblings
                    else .pure ()).bind fun _ => .pure (some (c5, t5))

theorem queryBound_qFinalRoundFor (pAct : WhirParams) (rFin : Nat) (cur : TwoCursor) (ch : V7Challenger)
    (qFin : Nat) (hqFin : pAct.queries[rFin]? = some qFin) :
    (qFinalRoundFor pAct rFin cur ch).QueryBound (10 + qFin * (2 * pAct.roundLeaves rFin + 2)) := by
  delta qFinalRoundFor; rw [hqFin]; dsimp only
  set Q := qFin * (2 * pAct.roundLeaves rFin + 2)
  refine ((queryBound_qRunSumcheckRounds 3 cur ch).bind (m := 4 + Q) ?_).mono (by omega)
  intro o1
  cases o1 with
  | none => exact queryBound_pure_whir _ (4 + Q)
  | some p1 =>
    rcases p1 with ⟨c1, t1⟩; dsimp only
    cases qReadResCoeffs (2 ^ pAct.logFinalPolyLen) c1 ByteArray.empty with
    | none => exact queryBound_pure_whir _ (4 + Q)
    | some p2 =>
      rcases p2 with ⟨c2, resBytes⟩; dsimp only
      refine ((queryBound_qObserveTagged t1 .whirSumcheck resBytes).bind (m := 3 + Q) ?_).mono (by omega)
      intro t2
      cases c2.readFrontBase with
      | none => exact queryBound_pure_whir _ (3 + Q)
      | some p4 =>
        rcases p4 with ⟨c4, nonce⟩; dsimp only
        refine (queryBound_qPowFlush t2 nonce).bind (m := Q) ?_
        rintro ⟨t4Fl, xofPow⟩
        cases sampleQueryIndicesWith (xofOnlyOracle xofPow) t4Fl (pAct.roundLeaves rFin) qFin with
        | none => exact queryBound_pure_whir _ Q
        | some p5 =>
          rcases p5 with ⟨t5, queries⟩; dsimp only
          cases parsePrunedOpening c4 (pAct.roundLeaves rFin) queries (8 * 40) pAct.zkSaltBytes with
          | none => exact queryBound_pure_whir _ Q
          | some p6 =>
            rcases p6 with ⟨c5, openedRows, _, siblings⟩; dsimp only
            by_cases hq : queries.size ≤ qFin
            · rw [ite_eq_left hq]
              exact queryBound_bind_zero
                ((queryBound_prunedOpeningM pAct.mode.leafDomain (pAct.roundLeaves rFin)
                  queries openedRows siblings).mono (Nat.mul_le_mul_right _ hq))
                fun _ => queryBound_pure_whir _ 0
            · rw [ite_eq_right hq]
              exact queryBound_bind_zero (queryBound_pure_whir () Q) fun _ => queryBound_pure_whir _ 0

/-- Recursive `rem`-round intermediate verifier pass starting at round index `r`. -/
noncomputable def qInterRoundsFor (pAct : WhirParams) :
    ℕ → ℕ → TwoCursor → V7Challenger → Nat → WhirComp (Option (TwoCursor × V7Challenger))
  | _, 0, cur, ch, _ => .pure (some (cur, ch))
  | r, rem + 1, cur, ch, r0Cols =>
    (qInterRound pAct r cur ch r0Cols).bind fun o =>
      match o with
      | none => .pure none
      | some (c', t') => qInterRoundsFor pAct (r + 1) rem c' t' r0Cols

/-- Exact query budget for `rem` intermediate rounds starting at round `r`. -/
def interRoundsBudget (ctx : WhirQromGenCtx) : ℕ → ℕ → ℕ
  | _, 0 => 0
  | r, rem + 1 =>
    (12 + (ctx.rcAt r).numQueries * (2 * ctx.pAct.roundLeaves r + 2)) +
      interRoundsBudget ctx (r + 1) rem

private theorem queryBound_qInterRoundsFor {ctx : WhirQromGenCtx} (hctx : ctx.OK) :
    ∀ (rem r : ℕ) (cur : TwoCursor) (ch : V7Challenger) (r0Cols : Nat),
      r + rem ≤ ctx.numRounds →
      (qInterRoundsFor ctx.pAct r rem cur ch r0Cols).QueryBound (interRoundsBudget ctx r rem)
  | 0, _, cur, ch, _, _ => queryBound_pure_whir (some (cur, ch)) 0
  | rem + 1, r, cur, ch, r0Cols, hle => by
    unfold qInterRoundsFor interRoundsBudget
    refine (queryBound_qInterRound ctx.pAct r cur ch r0Cols _ (hctx.qEq r (by omega))).bind ?_
    intro o
    cases o with
    | none => exact queryBound_pure_whir none _
    | some p => exact queryBound_qInterRoundsFor hctx rem (r + 1) p.1 p.2 r0Cols (by omega)

private theorem interRoundsBudget_eq (ctx : WhirQromGenCtx) :
    ∀ (rem r : ℕ), interRoundsBudget ctx r rem =
      12 * rem + (Finset.range rem).sum (fun i =>
        (ctx.rcAt (r + i)).numQueries * (2 * ctx.pAct.roundLeaves (r + i) + 2))
  | 0, _ => by simp [interRoundsBudget]
  | rem + 1, r => by
    unfold interRoundsBudget
    rw [interRoundsBudget_eq ctx rem (r + 1)]
    have hshift :
        (Finset.range (rem + 1)).sum (fun i =>
          (ctx.rcAt (r + i)).numQueries * (2 * ctx.pAct.roundLeaves (r + i) + 2)) =
        (ctx.rcAt r).numQueries * (2 * ctx.pAct.roundLeaves r + 2) +
        (Finset.range rem).sum (fun i =>
          (ctx.rcAt (r + 1 + i)).numQueries * (2 * ctx.pAct.roundLeaves (r + 1 + i) + 2)) := by
      rw [Finset.sum_range_succ']
      simp only [add_zero]
      rw [add_comm]
      refine congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => ?_)
      have : r + (i + 1) = r + 1 + i := by omega
      rw [this]
    rw [hshift]; omega

/-- Generalized `R`-round + terminal sumcheck core verifier query pass (`R ∈ {4, 5, 6}`). -/
noncomputable def qWhirCoreGen (ctx : WhirQromGenCtx) (cur : TwoCursor) (ch : V7Challenger) (r0Cols : Nat) :
    WhirComp Unit :=
  (qInterRoundsFor ctx.pAct 0 (ctx.numRounds - 1) cur ch r0Cols).bind fun oMid =>
    match oMid with
    | none => .pure ()
    | some (cMid, tMid) =>
      (qFinalRoundFor ctx.pAct (ctx.numRounds - 1) cMid tMid).bind fun oFin =>
        match oFin with
        | none => .pure ()
        | some (cFin, tFin) =>
          (qRunSumcheckRounds ctx.fln cFin tFin).bind fun _ => .pure ()

/-- Setup + core oracle computation for transparent mode (`WhirQromGenCtx`). -/
noncomputable def qSetupTransparentGen (ctx : WhirQromGenCtx) (cur1 : TwoCursor)
    (ch0 : V7Challenger) (root0 : Digest64) : WhirComp Unit :=
  (qFlush (ch0.observeDigest64 root0)).bind fun pFl1 =>
    match sampleChallengeExt5With (xofOnlyOracle pFl1.2) pFl1.1 with
    | none => .pure ()
    | some (ch2, _) =>
      (qReadOod2 cur1 ch2 pFl1.2).bind fun oOod =>
        match oOod with
        | none => .pure ()
        | some (cur2, ch3) =>
          (qFlush ch3).bind fun pFl2 =>
            match sampleChallengeExt5With (xofOnlyOracle pFl2.2) pFl2.1 with
            | none => .pure ()
            | some (ch4, _) => qWhirCoreGen ctx cur2 ch4 ctx.p.numCols

/-- Setup + core oracle computation for ZK mode (`WhirQromGenCtx`). -/
noncomputable def qSetupZkGen (ctx : WhirQromGenCtx) (cur1 : TwoCursor)
    (ch0 : V7Challenger) (root0 : Digest64) : WhirComp Unit :=
  match cur1.readFrontExt5 with
  | none => .pure ()
  | some (cur2, maskTarget) =>
    (qObserveTagged (ch0.observeDigest64 root0) .whirSumcheck
      (GoldilocksExt5.pushBytes ByteArray.empty maskTarget)).bind fun ch2 =>
      (qFlush ch2).bind fun pFl1 =>
        match sampleChallengeExt5With (xofOnlyOracle pFl1.2) pFl1.1 with
        | none => .pure ()
        | some (ch3, _) =>
          match sampleChallengeExt5With (xofOnlyOracle pFl1.2) ch3 with
          | none => .pure ()
          | some (ch4, _) =>
            (qReadOod2 cur2 ch4 pFl1.2).bind fun oOod =>
              match oOod with
              | none => .pure ()
              | some (cur3, ch5) =>
                (qFlush ch5).bind fun pFl2 =>
                  match sampleChallengeExt5With (xofOnlyOracle pFl2.2) pFl2.1 with
                  | none => .pure ()
                  | some (ch6, _) => qWhirCoreGen ctx cur3 ch6 (ctx.p.numCols + 5)

/-- Generalized bounded-query classical WHIR verifier (`R ∈ {4, 5, 6}`). -/
noncomputable def whirVerCompGen (ctx : WhirQromGenCtx) (proof : ByteArray) : WhirComp Unit :=
  match TwoCursor.init proof with
  | none => .pure ()
  | some (mode, cur0) =>
    if mode != ctx.p.mode then .pure ()
    else
      match cur0.readFrontDigest64 with
      | none => .pure ()
      | some (cur1, root0) =>
        (qInitChallenger ctx.p ctx.evalPointArr ctx.targetsArr).bind fun ch0 =>
          match ctx.p.mode with
          | .transparent => qSetupTransparentGen ctx cur1 ch0 root0
          | .zk => qSetupZkGen ctx cur1 ch0 root0

theorem queryBound_qWhirCoreGen {ctx : WhirQromGenCtx} (hctx : ctx.OK)
    (cur : TwoCursor) (ch : V7Challenger) (r0Cols : Nat) :
    (qWhirCoreGen ctx cur ch r0Cols).QueryBound 32000 := by
  have hRge2 := hctx.numRoundsGe2
  have hRle6 := hctx.numRoundsLe6
  have hfl := hctx.flnLe9
  have htot := hctx.qTotalBound
  set Binter := interRoundsBudget ctx 0 (ctx.numRounds - 1)
  set Bfin := 10 + (ctx.rcAt (ctx.numRounds - 1)).numQueries *
    (2 * ctx.pAct.roundLeaves (ctx.numRounds - 1) + 2)
  have hSumLe : Binter + (Bfin + 2 * ctx.fln) ≤ 32000 := by
    have hbEq : Binter = 12 * (ctx.numRounds - 1) +
        (Finset.range (ctx.numRounds - 1)).sum (fun k =>
          (ctx.rcAt k).numQueries * (2 * ctx.pAct.roundLeaves k + 2)) := by
      simpa [Binter] using interRoundsBudget_eq ctx (ctx.numRounds - 1) 0
    have hsplit : (Finset.range ctx.numRounds).sum (fun k =>
        (ctx.rcAt k).numQueries * (2 * ctx.pAct.roundLeaves k + 2)) =
        (Finset.range (ctx.numRounds - 1)).sum (fun k =>
          (ctx.rcAt k).numQueries * (2 * ctx.pAct.roundLeaves k + 2)) +
        (ctx.rcAt (ctx.numRounds - 1)).numQueries *
          (2 * ctx.pAct.roundLeaves (ctx.numRounds - 1) + 2) := by
      have hR : ctx.numRounds = (ctx.numRounds - 1) + 1 := by omega
      conv_lhs => rw [hR, Finset.sum_range_succ]
    dsimp only [Bfin]
    omega
  delta qWhirCoreGen
  refine ((queryBound_qInterRoundsFor hctx (ctx.numRounds - 1) 0 cur ch r0Cols (by omega)).bind
    (m := Bfin + 2 * ctx.fln) ?_).mono hSumLe
  intro oMid
  cases oMid with
  | none => exact queryBound_pure_whir () _
  | some pMid =>
    rcases pMid with ⟨cMid, tMid⟩
    refine (queryBound_qFinalRoundFor ctx.pAct (ctx.numRounds - 1) cMid tMid _
      (hctx.qEq (ctx.numRounds - 1) (by omega))).bind (m := 2 * ctx.fln) ?_
    intro oFin
    cases oFin with
    | none => exact queryBound_pure_whir () _
    | some pFin =>
      rcases pFin with ⟨cFin, tFin⟩
      exact queryBound_bind_zero (queryBound_qRunSumcheckRounds ctx.fln cFin tFin)
        fun _ => queryBound_pure_whir () 0

theorem queryBound_whirVerCompGen {ctx : WhirQromGenCtx} (hctx : ctx.OK) (proof : ByteArray) :
    (whirVerCompGen ctx proof).QueryBound whirVerifierQueryBound := by
  delta whirVerCompGen whirVerifierQueryBound
  cases TwoCursor.init proof with
  | none => exact queryBound_pure_whir () 32768
  | some p0 =>
    rcases p0 with ⟨mode, cur0⟩; dsimp only
    by_cases hne : (mode != ctx.p.mode) = true
    · rw [ite_eq_left hne]; exact queryBound_pure_whir () 32768
    · rw [ite_eq_right hne]
      cases cur0.readFrontDigest64 with
      | none => exact queryBound_pure_whir () 32768
      | some p1 =>
        rcases p1 with ⟨cur1, root0⟩; dsimp only
        refine ((queryBound_qInitChallenger ctx.p ctx.evalPointArr ctx.targetsArr).bind
          (m := 32010) ?_).mono (by omega)
        intro ch0
        cases ctx.p.mode with
        | transparent =>
          delta qSetupTransparentGen
          refine ((queryBound_qFlush (ch0.observeDigest64 root0)).bind (m := 32005) ?_).mono (by omega)
          rintro ⟨ch1Fl, xof1⟩
          cases sampleChallengeExt5With (xofOnlyOracle xof1) ch1Fl with
          | none => exact queryBound_pure_whir () 32005
          | some p2 =>
            rcases p2 with ⟨ch2, _⟩; dsimp only
            refine ((queryBound_qReadOod2 cur1 ch2 xof1).bind (m := 32002) ?_).mono (by omega)
            intro oOod
            cases oOod with
            | none => exact queryBound_pure_whir () 32002
            | some p3 =>
              rcases p3 with ⟨cur2, ch3⟩; dsimp only
              refine ((queryBound_qFlush ch3).bind (m := 32000) ?_).mono (by omega)
              rintro ⟨ch3Fl, xof2⟩
              cases sampleChallengeExt5With (xofOnlyOracle xof2) ch3Fl with
              | none => exact queryBound_pure_whir () 32000
              | some p4 =>
                rcases p4 with ⟨ch4, _⟩
                exact queryBound_qWhirCoreGen hctx cur2 ch4 ctx.p.numCols
        | zk =>
          delta qSetupZkGen
          cases cur1.readFrontExt5 with
          | none => exact queryBound_pure_whir () 32010
          | some p2 =>
            rcases p2 with ⟨cur2, maskTarget⟩; dsimp only
            refine ((queryBound_qObserveTagged (ch0.observeDigest64 root0) .whirSumcheck
              (GoldilocksExt5.pushBytes ByteArray.empty maskTarget)).bind (m := 32006) ?_).mono (by omega)
            intro ch2
            refine ((queryBound_qFlush ch2).bind (m := 32005) ?_).mono (by omega)
            rintro ⟨ch1Fl, xof1⟩
            cases sampleChallengeExt5With (xofOnlyOracle xof1) ch1Fl with
            | none => exact queryBound_pure_whir () 32005
            | some p3 =>
              rcases p3 with ⟨ch3, _⟩; dsimp only
              cases sampleChallengeExt5With (xofOnlyOracle xof1) ch3 with
              | none => exact queryBound_pure_whir () 32005
              | some p4 =>
                rcases p4 with ⟨ch4, _⟩; dsimp only
                refine ((queryBound_qReadOod2 cur2 ch4 xof1).bind (m := 32002) ?_).mono (by omega)
                intro oOod
                cases oOod with
                | none => exact queryBound_pure_whir () 32002
                | some p5 =>
                  rcases p5 with ⟨cur3, ch5⟩; dsimp only
                  refine ((queryBound_qFlush ch5).bind (m := 32000) ?_).mono (by omega)
                  rintro ⟨ch5Fl, xof2⟩
                  cases sampleChallengeExt5With (xofOnlyOracle xof2) ch5Fl with
                  | none => exact queryBound_pure_whir () 32000
                  | some p6 =>
                    rcases p6 with ⟨ch6, _⟩
                    exact queryBound_qWhirCoreGen hctx cur3 ch6 (ctx.p.numCols + 5)

/-! ### Generalized Key-Recording Structures & Extraction (`R ∈ {4, 5, 6}`) -/

structure InterRoundKeysInDbGen (R : ℕ) (D : WhirQromX → Option WhirQromY) (pAct : WhirParams)
    (r : Nat) (rBase : UInt64) (curIn : TwoCursor) (chIn : V7Challenger) (claimIn : GoldilocksExt5)
    (curRoot : Digest64) (batchGamma : GoldilocksExt5) (zookRhoOpt : Option GoldilocksExt5)
    (qCount foldStartOut : Nat)
    (rd : WhirInterRoundData (whirOracleOfDbFor R D) pAct r curIn chIn claimIn curRoot batchGamma
      zookRhoOpt qCount foldStartOut) : Type where
  cursSc : Fin 4 → TwoCursor
  chsSc : Fin 4 → V7Challenger
  sigmasSc : Fin 4 → GoldilocksExt5
  c0s : Fin 3 → GoldilocksExt5
  c2s : Fin 3 → GoldilocksExt5
  hScLen : rd.roundAlphas.size = 3
  hSc0 : cursSc 0 = curIn ∧ chsSc 0 = chIn ∧ chsSc (Fin.last 3) = rd.t1 ∧
    sigmasSc 0 = claimIn ∧ sigmasSc (Fin.last 3) = rd.claim1
  hScStep : ∀ j : Fin 3, ∃ cMid,
    (cursSc j.castSucc).readFrontExt5 = some (cMid, c0s j) ∧
    cMid.readFrontExt5 = some (cursSc j.succ, c2s j) ∧
    sampleChallengeExt5With (whirOracleOfDbFor R D)
      (observeTaggedWith (whirOracleOfDbFor R D) (chsSc j.castSucc) .whirSumcheck
        (encodeSumcheckRound (c0s j) (c2s j))) = some (chsSc j.succ, rd.roundAlphas[j.val]!) ∧
    sigmasSc j.succ = sumcheckEvalDeg2 (c0s j)
      (sumcheckRecoverC1 (sigmasSc j.castSucc) (c0s j) (c2s j)) (c2s j) rd.roundAlphas[j.val]!
  hScDb : AllScStepsInDb D rBase 3 c0s c2s chsSc
  yRoot : WhirQromY
  hRootDb : D (absorb1Key (rBase + 4) rd.t1.state rd.nextRoot) = some yRoot
  yOod0 : WhirQromY
  yOod1 : WhirQromY
  hOod0Db : D (ext5HashKey .whirOod (rd.nextOod[0]!).2) = some yOod0
  hOod1Db : D (ext5HashKey .whirOod (rd.nextOod[1]!).2) = some yOod1
  yFl : WhirQromY
  hFlDb : D (absorb2Key (rBase + 5) (yRoot 0) (yOod0 0) (yOod1 0)) = some yFl
  nonce : Goldilocks
  tPow : V7Challenger
  dPow : Digest64
  hPowExt : rd.c3.readFrontBase = some (rd.c4, nonce) ∧
    powDigestWith (whirOracleOfDbFor R D) rd.t3 nonce = (tPow, dPow) ∧
    checkPowDigest pAct.queryPowBits dPow = true ∧
    rd.t4 = tPow.observeDigest64 dPow
  yPow : WhirQromY
  hPowDb : D (powKey nonce.val (yFl 0)) = some yPow
  hPow0 : yPow 0 = dPow
  yAbsPow : WhirQromY
  hAbsPowDb : D (absorb1Key (rBase + 6) (yFl 0) (yPow 0)) = some yAbsPow
  hMetaOut : ChMeta rd.t6 (rBase + 6) (yAbsPow 0) ByteArray.empty
  openedRows : Array (Array (Array ByteArray))
  siblings : Array Digest64
  hOpenExt : openedRows.size = rd.queries.size ∧
    (∀ i (hi : i < rd.queries.size), rd.queries[i]'hi < 2 ^ pAct.roundLeaves r) ∧
    (∀ i (_hi : i < rd.queries.size), ∃ lf salt,
      openedRows[i]? = some #[#[lf]] ∧ lf = rd.payloads[i]! ++ salt ∧
      rd.payloads[i]!.size =
        (if r == 0 then whirRound0Cols pAct.numCols zookRhoOpt *
          (2 ^ pAct.foldingFactor) * 8 else (2 ^ pAct.foldingFactor) * 40) ∧
      salt.size = pAct.zkSaltBytes) ∧
    (prunedMmcs (whirMerkleHasherWith (whirOracleOfDbFor R D) pAct.mode.leafDomain)).verifyMultiBatch curRoot
      #[{ width := 1, logHeight := pAct.roundLeaves r }] rd.queries openedRows ⟨siblings⟩ = true
  hMkDb : merkleOpeningKeysInDbFor R D pAct.mode.leafDomain (pAct.roundLeaves r) rd.queries openedRows siblings

inductive InterChainKeysInDbGen (R : ℕ) (D : WhirQromX → Option WhirQromY) (pAct : WhirParams)
    (batchGamma : GoldilocksExt5) (zookRhoOpt : Option GoldilocksExt5) (qAt : ℕ → ℕ) :
    {r rem : ℕ} → {curIn : TwoCursor} → {chIn : V7Challenger} → {claimIn : GoldilocksExt5} →
    {rootIn : Digest64} → {foldsIn : Array GoldilocksExt5} → {gluedIn : Array GluedClaim} →
    {curEnd : TwoCursor} → {chEnd : V7Challenger} → {claimEnd : GoldilocksExt5} →
    {rootEnd : Digest64} → {foldsEnd : Array GoldilocksExt5} → {gluedEnd : Array GluedClaim} →
    WhirInterChain (whirOracleOfDbFor R D) pAct batchGamma zookRhoOpt qAt r rem
      curIn chIn claimIn rootIn foldsIn gluedIn curEnd chEnd claimEnd rootEnd foldsEnd gluedEnd → Type where
  | nil {r : ℕ} {cur : TwoCursor} {ch : V7Challenger} {claim : GoldilocksExt5}
      {root : Digest64} {folds : Array GoldilocksExt5} {glued : Array GluedClaim} :
      InterChainKeysInDbGen R D pAct batchGamma zookRhoOpt qAt
        (WhirInterChain.nil (r := r) (cur := cur) (ch := ch) (claim := claim)
          (root := root) (allFolds := folds) (glued := glued))
  | cons {r rem : ℕ} {cur : TwoCursor} {ch : V7Challenger} {claim : GoldilocksExt5}
      {root : Digest64} {folds : Array GoldilocksExt5} {glued : Array GluedClaim}
      {curEnd : TwoCursor} {chEnd : V7Challenger} {claimEnd : GoldilocksExt5}
      {rootEnd : Digest64} {foldsEnd : Array GoldilocksExt5} {gluedEnd : Array GluedClaim}
      {rd : WhirInterRoundData (whirOracleOfDbFor R D) pAct r cur ch claim root batchGamma
        zookRhoOpt (qAt r) (folds.size + pAct.foldingFactor)}
      {rest : WhirInterChain (whirOracleOfDbFor R D) pAct batchGamma zookRhoOpt qAt (r + 1) rem
        rd.c5 rd.t6 rd.claimOut rd.nextRoot (folds ++ rd.roundAlphas) (glued ++ rd.gluedAdded)
        curEnd chEnd claimEnd rootEnd foldsEnd gluedEnd}
      (k : InterRoundKeysInDbGen R D pAct r (6 * r + 2).toUInt64 cur ch claim root batchGamma
        zookRhoOpt (qAt r) (folds.size + pAct.foldingFactor) rd)
      (kRest : InterChainKeysInDbGen R D pAct batchGamma zookRhoOpt qAt rest) :
      InterChainKeysInDbGen R D pAct batchGamma zookRhoOpt qAt (.cons rd rest)

structure FinalRoundKeysInDbGen (R rFin : ℕ) (D : WhirQromX → Option WhirQromY) (pAct : WhirParams)
    (curIn : TwoCursor) (chIn : V7Challenger) (claimIn : GoldilocksExt5) (curRoot : Digest64)
    (qFin : Nat)
    (rd : WhirFinalRoundData (whirOracleOfDbFor R D) pAct rFin curIn chIn claimIn curRoot qFin) : Type where
  cursSc : Fin 4 → TwoCursor
  chsSc : Fin 4 → V7Challenger
  sigmasSc : Fin 4 → GoldilocksExt5
  c0s : Fin 3 → GoldilocksExt5
  c2s : Fin 3 → GoldilocksExt5
  hScLen : rd.roundAlphas.size = 3
  hSc0 : cursSc 0 = curIn ∧ chsSc 0 = chIn ∧ chsSc (Fin.last 3) = rd.t1 ∧
    sigmasSc 0 = claimIn ∧ sigmasSc (Fin.last 3) = rd.claimOut
  hScStep : ∀ j : Fin 3, ∃ cMid,
    (cursSc j.castSucc).readFrontExt5 = some (cMid, c0s j) ∧
    cMid.readFrontExt5 = some (cursSc j.succ, c2s j) ∧
    sampleChallengeExt5With (whirOracleOfDbFor R D)
      (observeTaggedWith (whirOracleOfDbFor R D) (chsSc j.castSucc) .whirSumcheck
        (encodeSumcheckRound (c0s j) (c2s j))) = some (chsSc j.succ, rd.roundAlphas[j.val]!) ∧
    sigmasSc j.succ = sumcheckEvalDeg2 (c0s j)
      (sumcheckRecoverC1 (sigmasSc j.castSucc) (c0s j) (c2s j)) (c2s j) rd.roundAlphas[j.val]!
  hScDb : AllScStepsInDb D (6 * rFin + 2).toUInt64 3 c0s c2s chsSc
  hResLe : rd.residual.size ≤ 512
  yRes : WhirQromY
  hResDb : D (resHashKey rd.residual hResLe) = some yRes
  yResAbs : WhirQromY
  hResAbsDb : D (absorb1Key (6 * R).toUInt64 rd.t1.state (yRes 0)) = some yResAbs
  nonce : Goldilocks
  tPow : V7Challenger
  dPow : Digest64
  hPowExt : rd.c2.readFrontBase = some (rd.c4, nonce) ∧
    powDigestWith (whirOracleOfDbFor R D)
      (observeTaggedWith (whirOracleOfDbFor R D) rd.t1 .whirSumcheck rd.resBytes) nonce = (tPow, dPow) ∧
    checkPowDigest pAct.queryPowBits dPow = true ∧
    rd.t4 = tPow.observeDigest64 dPow
  yPow : WhirQromY
  hPowDb : D (powKey nonce.val (yResAbs 0)) = some yPow
  hPow0 : yPow 0 = dPow
  yPowAbs : WhirQromY
  hPowAbsDb : D (absorb1Key (6 * R + 1).toUInt64 (yResAbs 0) (yPow 0)) = some yPowAbs
  hMetaOut : ChMeta rd.t5 (6 * R + 1).toUInt64 (yPowAbs 0) ByteArray.empty
  openedRows : Array (Array (Array ByteArray))
  siblings : Array Digest64
  hOpenExt : openedRows.size = rd.queries.size ∧
    (∀ i (hi : i < rd.queries.size), rd.queries[i]'hi < 2 ^ pAct.roundLeaves rFin) ∧
    (∀ i (_hi : i < rd.queries.size), ∃ lf salt,
      openedRows[i]? = some #[#[lf]] ∧ lf = rd.payloads[i]! ++ salt ∧
      rd.payloads[i]!.size = (2 ^ pAct.foldingFactor) * 40 ∧ salt.size = pAct.zkSaltBytes) ∧
    (prunedMmcs (whirMerkleHasherWith (whirOracleOfDbFor R D) pAct.mode.leafDomain)).verifyMultiBatch curRoot
      #[{ width := 1, logHeight := pAct.roundLeaves rFin }] rd.queries openedRows ⟨siblings⟩ = true
  hMkDb : merkleOpeningKeysInDbFor R D pAct.mode.leafDomain (pAct.roundLeaves rFin) rd.queries openedRows siblings

structure TermKeysInDbGen (R : ℕ) (D : WhirQromX → Option WhirQromY) (pAct : WhirParams)
    (curIn : TwoCursor) (chIn : V7Challenger) (evalPoint : Array GoldilocksExt5)
    (claimIn : GoldilocksExt5) (baseOods : Array (GoldilocksExt5 × GoldilocksExt5))
    (combRand : GoldilocksExt5) (allFolds : Array GoldilocksExt5) (glued : Array GluedClaim)
    (residual : Array GoldilocksExt5)
    (td : WhirTermData (whirOracleOfDbFor R D) pAct curIn chIn evalPoint claimIn baseOods combRand
      allFolds glued residual) : Type where
  cursSc : Fin (pAct.logFinalPolyLen + 1) → TwoCursor
  chsSc : Fin (pAct.logFinalPolyLen + 1) → V7Challenger
  sigmasSc : Fin (pAct.logFinalPolyLen + 1) → GoldilocksExt5
  c0s : Fin pAct.logFinalPolyLen → GoldilocksExt5
  c2s : Fin pAct.logFinalPolyLen → GoldilocksExt5
  hTailSz : td.tail.size = pAct.logFinalPolyLen
  hSc0 : cursSc 0 = curIn ∧ chsSc 0 = chIn ∧ chsSc (Fin.last pAct.logFinalPolyLen) = td.tFin ∧
    sigmasSc 0 = claimIn ∧ sigmasSc (Fin.last pAct.logFinalPolyLen) = td.claimFin
  hScStep : ∀ j : Fin pAct.logFinalPolyLen, ∃ cMid,
    (cursSc j.castSucc).readFrontExt5 = some (cMid, c0s j) ∧
    cMid.readFrontExt5 = some (cursSc j.succ, c2s j) ∧
    sampleChallengeExt5With (whirOracleOfDbFor R D)
      (observeTaggedWith (whirOracleOfDbFor R D) (chsSc j.castSucc) .whirSumcheck
        (encodeSumcheckRound (c0s j) (c2s j))) = some (chsSc j.succ, td.tail[j.val]!) ∧
    sigmasSc j.succ = sumcheckEvalDeg2 (c0s j)
      (sumcheckRecoverC1 (sigmasSc j.castSucc) (c0s j) (c2s j)) (c2s j) td.tail[j.val]!
  hScDb : AllScStepsInDb D (6 * R + 1).toUInt64 pAct.logFinalPolyLen c0s c2s chsSc

structure WhirCoreKeysInDbGen (ctx : WhirQromGenCtx) (D : WhirQromX → Option WhirQromY)
    (curInit : TwoCursor) (chInit : V7Challenger) (evalPoint : Array GoldilocksExt5)
    (claimInit : GoldilocksExt5) (root0 : Digest64) (batchGamma : GoldilocksExt5)
    (baseOods : Array (GoldilocksExt5 × GoldilocksExt5)) (combRand : GoldilocksExt5)
    (zookRhoOpt : Option GoldilocksExt5) where
  ext : WhirCoreExtractGen (whirOracleOfDbFor ctx.numRounds D) ctx.pAct curInit chInit evalPoint
    claimInit root0 batchGamma baseOods combRand zookRhoOpt (fun k => (ctx.rcAt k).numQueries)
  kInter : InterChainKeysInDbGen ctx.numRounds D ctx.pAct batchGamma zookRhoOpt
    (fun k => (ctx.rcAt k).numQueries) ext.inter
  kFin : FinalRoundKeysInDbGen ctx.numRounds (ctx.pAct.numRounds - 1) D ctx.pAct ext.curMid ext.chMid
    ext.claimMid ext.rootMid (ctx.rcAt (ctx.pAct.numRounds - 1)).numQueries ext.rdFin
  kTerm : TermKeysInDbGen ctx.numRounds D ctx.pAct ext.rdFin.c5 ext.rdFin.t5 evalPoint
    ext.rdFin.claimOut baseOods combRand (ext.foldsMid ++ ext.rdFin.roundAlphas) ext.gluedMid
    ext.rdFin.residual ext.td

theorem shapeValid_zkSaltBytes_le_gen {ctx : WhirQromGenCtx} (hctx : ctx.OK) :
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

private theorem isWhirAbsSqzRoundFor_inter_sc {R r : ℕ} (hR6 : R ≤ 6) (hr : r + 1 < R) (j : Fin 3) :
    isWhirAbsSqzRoundFor R ((6 * r + 2).toUInt64 + (j.val + 1).toUInt64) = true := by
  have hj : j.val < 3 := j.isLt
  have htn : ((6 * r + 2).toUInt64 + (j.val + 1).toUInt64).toNat = 6 * r + 3 + j.val := by
    simp [Nat.toUInt64, UInt64.toNat_add]; omega
  unfold isWhirAbsSqzRoundFor
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, htn]
  left; left; right
  refine ⟨⟨by omega, by omega⟩, ?_⟩
  rcases (show j.val = 0 ∨ j.val = 1 ∨ j.val = 2 by omega) with h | h | h <;> (rw [h]; omega)

private theorem isWhirAbsSqzRoundFor_inter_root {R r : ℕ} (hR6 : R ≤ 6) (hr : r + 1 < R) :
    isWhirAbsSqzRoundFor R ((6 * r + 2).toUInt64 + 4) = true := by
  have htn : ((6 * r + 2).toUInt64 + 4).toNat = 6 * r + 6 := by
    simp [Nat.toUInt64, UInt64.toNat_add]; omega
  unfold isWhirAbsSqzRoundFor
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, htn]
  left; left; right
  refine ⟨⟨by omega, by omega⟩, ?_⟩; omega

private theorem isWhirPowRoundFor_inter {R r : ℕ} (hR6 : R ≤ 6) (hr : r + 1 < R) :
    isWhirPowRoundFor R ((6 * r + 2).toUInt64 + 6) = true := by
  have htn : ((6 * r + 2).toUInt64 + 6).toNat = 6 * r + 8 := by
    simp [Nat.toUInt64, UInt64.toNat_add]; omega
  unfold isWhirPowRoundFor
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, htn]
  right; refine ⟨⟨by omega, by omega⟩, by omega⟩

private theorem qInterRound_allInDb_for {H : WhirQromX → WhirQromY} {D : WhirQromX → Option WhirQromY}
    (hNoCol : ¬ DbHasCollision whirObs D) {ctx : WhirQromGenCtx} (hctx : ctx.OK)
    {r : ℕ} (hr : r + 1 < ctx.numRounds)
    {curIn : TwoCursor} {chIn : V7Challenger} {stIn : Digest64} {claimIn : GoldilocksExt5}
    {curRoot : Digest64} {batchGamma : GoldilocksExt5} {zookRhoOpt : Option GoldilocksExt5}
    {foldStartOut : Nat}
    (hmIn : ChMeta chIn (6 * r + 2).toUInt64 stIn ByteArray.empty)
    (hr0Cols : whirRound0Cols ctx.pAct.numCols zookRhoOpt =
      (match ctx.p.mode with | .transparent => ctx.p.numCols | .zk => ctx.p.numCols + 5))
    (hsaltLe : ctx.pAct.zkSaltBytes ≤ 64)
    (rd : WhirInterRoundData (whirOracleOfDbFor ctx.numRounds D) ctx.pAct r curIn chIn claimIn curRoot
      batchGamma zookRhoOpt (ctx.rcAt r).numQueries foldStartOut)
    (hAll : AllQueriesInDb H D (qInterRound ctx.pAct r curIn chIn
      (match ctx.p.mode with | .transparent => ctx.p.numCols | .zk => ctx.p.numCols + 5))) :
    (qInterRound ctx.pAct r curIn chIn
      (match ctx.p.mode with | .transparent => ctx.p.numCols | .zk => ctx.p.numCols + 5)).run H =
      some (rd.c5, rd.t6) ∧
    Nonempty (InterRoundKeysInDbGen ctx.numRounds D ctx.pAct r (6 * r + 2).toUInt64 curIn chIn claimIn
      curRoot batchGamma zookRhoOpt (ctx.rcAt r).numQueries foldStartOut rd) := by
  let R := ctx.numRounds
  let rBase : UInt64 := (6 * r + 2).toUInt64
  have hrLt : r < ctx.numRounds := by omega
  have hk3 : ctx.pAct.foldingFactor = 3 := by
    unfold WhirQromGenCtx.pAct; cases ctx.p.mode <;> exact hctx.foldK3
  have hood2 : ctx.pAct.oodSamples = 2 := by
    unfold WhirQromGenCtx.pAct; cases ctx.p.mode <;> exact hctx.ood2
  have hcols20 : ctx.pAct.numCols = 20 := by
    unfold WhirQromGenCtx.pAct; cases ctx.p.mode <;> exact hctx.numCols20
  have hsc := rd.hsc; rw [hk3] at hsc
  obtain ⟨hScLen, cursSc, chsSc, sigmasSc, c0s, c2s, hc0, hcL, hch0, hchL, hsig0, hsigL, hscStep⟩ :=
    runSumcheckRoundsWith_extract hsc
  have hscStep' : ∀ j : Fin 3, ∃ cMid,
      (cursSc j.castSucc).readFrontExt5 = some (cMid, c0s j) ∧
      cMid.readFrontExt5 = some (cursSc j.succ, c2s j) ∧
      sampleChallengeExt5With (whirOracleOfDbFor R D)
        (observeTaggedWith (whirOracleOfDbFor R D) (chsSc j.castSucc) .whirSumcheck
          (encodeSumcheckRound (c0s j) (c2s j))) = some (chsSc j.succ, rd.roundAlphas[j.val]!) ∧
      sigmasSc j.succ = sumcheckEvalDeg2 (c0s j)
        (sumcheckRecoverC1 (sigmasSc j.castSucc) (c0s j) (c2s j)) (c2s j) rd.roundAlphas[j.val]! := by
    intro j
    obtain ⟨cMid, a, b, c, d⟩ := hscStep j
    have haE : rd.roundAlphas[j.val]'(by omega) = rd.roundAlphas[j.val]! :=
      (getElem!_pos rd.roundAlphas j.val (by omega)).symm
    rw [haE] at c d; exact ⟨cMid, a, b, c, d⟩
  delta qInterRound at hAll ⊢
  rw [hctx.qEq r hrLt] at hAll ⊢; dsimp only at hAll ⊢
  obtain ⟨hScAll, hCont1⟩ := allQueriesInDb_bind.mp hAll
  obtain ⟨hScRun, hmT1, hScDb⟩ := qRunSumcheckRounds_allInDb_for (R := R) hNoCol 3 rBase stIn curIn rd.c1
    chIn rd.t1 chsSc cursSc c0s c2s (fun j => rd.roundAlphas[j.val]!)
    hmIn hc0 hcL hch0 hchL
    (fun j => isWhirAbsSqzRoundFor_inter_sc hctx.numRoundsLe6 hr j)
    (fun j => by obtain ⟨c, a, b, d, _⟩ := hscStep' j; exact ⟨c, a, b, d⟩) hScAll
  rw [hScRun] at hCont1; dsimp only at hCont1
  rw [run_bind_whir, hScRun]; dsimp only
  rw [rd.hroot] at hCont1 ⊢; dsimp only at hCont1 ⊢
  obtain ⟨hFlR, hCont2⟩ := allQueriesInDb_bind.mp hCont1
  have hmNR : ChMeta (rd.t1.observeDigest64 rd.nextRoot) (rBase + 3) rd.t1.state
      (digest64Bytes rd.nextRoot) :=
    observeDigest64_meta_empty (by simpa using hmT1) rd.nextRoot
  have hneNR : (digest64Bytes rd.nextRoot).size ≠ 0 := by rw [digest64Bytes_size]; decide
  have hr4eq : (rBase + 3) + 1 = rBase + 4 := by rw [add_assoc]; rfl
  obtain ⟨yRoot, hDRoot, hRunFlR, hmFlR⟩ :=
    qFlush_allInDb_ex_for (R := R) hmNR hr4eq hneNR (absorbMsg_digest64_size_le (rBase + 4) _ _) hFlR
  rw [hRunFlR] at hCont2; dsimp only at hCont2
  rw [run_bind_whir, hRunFlR]; dsimp only
  obtain ⟨hOodAll, hCont3⟩ := allQueriesInDb_bind.mp hCont2
  have hoods2 : readOodSamplesWith (whirOracleOfDbFor R D) rd.c2 (rd.t1.observeDigest64 rd.nextRoot) 2 =
      some (rd.c3, rd.t3, rd.nextOod) := by rw [← hood2]; exact rd.hoods
  have hoods2Fl : readOodSamplesWith (whirOracleOfDbFor R D) rd.c2
      (chFlushWith (whirOracleOfDbFor R D) (rd.t1.observeDigest64 rd.nextRoot)) 2 =
      some (rd.c3, rd.t3, rd.nextOod) := by
    rw [readOodSamplesWith_eq_flush]; exact hoods2
  have hXofR := xofOnlyOracle_eq_db_abs_for (R := R) hNoCol
    (isWhirAbsSqzRoundFor_inter_root hctx.numRoundsLe6 hr) hDRoot
  obtain ⟨yOod0, yOod1, hDO0, hDO1, hRunOod, hmT3⟩ :=
    qReadOod2_allInDb_for (R := R) hmFlR hXofR hoods2Fl hOodAll
  rw [hRunOod] at hCont3; dsimp only at hCont3
  rw [run_bind_whir, hRunOod]; dsimp only
  have hqpowNe : ctx.pAct.queryPowBits ≠ 0 := by rw [hctx.qpowEq r hrLt]; have := hctx.qpowPos r hrLt; omega
  obtain ⟨nonce, tPow, dPow, hnonceRead, hpowDig, hpowChk, ht4Eq⟩ :=
    checkRoundPowWith_extract hqpowNe rd.hpow
  rw [hnonceRead] at hCont3 ⊢; dsimp only at hCont3 ⊢
  obtain ⟨hPowAll, hCont4⟩ := allQueriesInDb_bind.mp hCont3
  have hnePair : (digest64PairBytes (yOod0 0) (yOod1 0)).size ≠ 0 := by
    rw [digest64PairBytes_size]; decide
  have hr5eq : rBase + 4 + 1 = rBase + 5 := by rw [add_assoc]; rfl
  have hr6eq : rBase + 4 + 2 = rBase + 6 := by rw [add_assoc]; rfl
  obtain ⟨yFl, yPow, yAbsPow, hDFl, hDPow, hDAbsPow, htPowEq, hdPowEq, hRunPow, hmT4Fl⟩ :=
    qPowFlush_allInDb_ex_for (R := R) hmT3 hr5eq hr6eq hnePair
      (absorbMsg_digest64Pair_size_le (rBase + 5) _ _ _) hpowDig ht4Eq hPowAll
  rw [hRunPow] at hCont4; dsimp only at hCont4
  rw [run_bind_whir, hRunPow]; dsimp only
  have hXofPow := xofOnlyOracle_eq_db_pow_for (R := R) hNoCol
    (isWhirPowRoundFor_inter hctx.numRoundsLe6 hr) hDAbsPow hDPow rfl
  have hqsXof : sampleQueryIndicesWith (xofOnlyOracle fun i => yPow i.succ)
      (chFlushWith (whirOracleOfDbFor R D) rd.t4) (ctx.pAct.roundLeaves r) (ctx.rcAt r).numQueries =
      some (rd.t5, rd.queries) := by
    rw [← sampleQueryIndicesWith_congr_flushed hmT4Fl hXofPow,
      ← sampleQueryIndicesWith_eq_flush _ _ _ _ (hctx.qPos r hrLt)]
    exact rd.hqs
  rw [hqsXof] at hCont4 ⊢; dsimp only at hCont4 ⊢
  have h23 : (2 : Nat) ^ 3 = 8 := rfl
  have hopen := rd.hopen
  rw [hk3, h23, hr0Cols] at hopen
  obtain ⟨openedRows, siblings, hparse, hvm⟩ := readAndVerifyPrunedOpeningWith_eq_parse hopen
  obtain ⟨hqsLt, horSz, _, hrowProps⟩ := parsePrunedOpening_props hparse
  have hparseEq : openedRows.size = rd.queries.size ∧
      (∀ i (hi : i < rd.queries.size), ∃ lf salt,
        openedRows[i]? = some #[#[lf]] ∧ lf = rd.payloads[i]! ++ salt ∧
        rd.payloads[i]!.size =
          (if r == 0 then whirRound0Cols ctx.pAct.numCols zookRhoOpt *
            (2 ^ ctx.pAct.foldingFactor) * 8 else (2 ^ ctx.pAct.foldingFactor) * 40) ∧
        salt.size = ctx.pAct.zkSaltBytes) := by
    refine ⟨horSz, fun i hi => ?_⟩
    obtain ⟨lf, salt, hor, hlf, hp, hs⟩ := hrowProps i hi
    refine ⟨lf, salt, hor, hlf, ?_, hs⟩
    rw [hk3, h23, hr0Cols]; exact hp
  rw [hparse] at hCont4 ⊢; dsimp only at hCont4 ⊢
  have hqSz : rd.queries.size = (ctx.rcAt r).numQueries := (sampleQueryIndicesWith_extract rd.hqs).2.1
  rw [ite_eq_left hqSz.le] at hCont4 ⊢
  obtain ⟨hMkAll, hCont5⟩ := allQueriesInDb_bind.mp hCont4
  have hLeafDomNe : ctx.pAct.mode.leafDomain ≠ .whirSqueeze := by
    unfold WhirQromGenCtx.pAct; cases hm : ctx.p.mode <;>
      simp [hm, WhirParams.zkExtParams, WhirMode.leafDomain]
  have hmrLe : whirRound0Cols ctx.pAct.numCols zookRhoOpt ≤ 25 :=
    whirRound0Cols_le_25 hcols20 zookRhoOpt
  have hRowsLe : ∀ i (hi : i < rd.queries.size), ∃ lf : ByteArray,
      openedRows[i]? = some #[#[lf]] ∧ lf.size ≤ whirMaxHashBytes := by
    intro i hi
    obtain ⟨lf, salt, hor, hlfEq, hpSz, hsSz⟩ := hparseEq.2 i hi
    refine ⟨lf, hor, ?_⟩
    rw [hlfEq, ByteArray.size_append, hpSz, hsSz, hk3, h23]
    split_ifs <;> (unfold whirMaxHashBytes; omega)
  have hMkDb := prunedOpeningM_allInDb_for (R := R) hLeafDomNe hvm hRowsLe hMkAll
  have hmT5 := sampleQueryIndicesWith_meta (hctx.qPos r hrLt) hmT4Fl rd.hqs
  rw [run_bind_whir, ← sampleChallengeExt5With_congr_flushed hmT5 hXofPow, rd.hshift]; dsimp only
  have hflT5 : chFlushWith (whirOracleOfDbFor R D) rd.t5 = rd.t5 := chFlushWith_eq_of_empty hmT5.2.2.2.2
  have hmT6 := sampleChallengeExt5With_meta (by rwa [hflT5]) rd.hshift
  refine ⟨rfl, ⟨{
    cursSc := cursSc, chsSc := chsSc, sigmasSc := sigmasSc, c0s := c0s, c2s := c2s,
    hScLen := hScLen, hSc0 := ⟨hc0, hch0, hchL, hsig0, hsigL⟩, hScStep := hscStep',
    hScDb := hScDb, yRoot := yRoot, hRootDb := hDRoot, yOod0 := yOod0, yOod1 := yOod1,
    hOod0Db := hDO0, hOod1Db := hDO1, yFl := yFl, hFlDb := hDFl,
    nonce := nonce, tPow := tPow, dPow := dPow,
    hPowExt := ⟨hnonceRead, hpowDig, hpowChk, ht4Eq⟩,
    yPow := yPow, hPowDb := hDPow, hPow0 := hdPowEq.symm,
    yAbsPow := yAbsPow, hAbsPowDb := hDAbsPow, hMetaOut := hmT6,
    openedRows := openedRows, siblings := siblings,
    hOpenExt := ⟨hparseEq.1, hqsLt, hparseEq.2, hvm⟩, hMkDb := hMkDb }⟩⟩

theorem qInterRoundsFor_allInDb_for {H : WhirQromX → WhirQromY}
    {D : WhirQromX → Option WhirQromY} (hNoCol : ¬ DbHasCollision whirObs D)
    {ctx : WhirQromGenCtx} (hctx : ctx.OK)
    {batchGamma : GoldilocksExt5} {zookRhoOpt : Option GoldilocksExt5}
    (hr0Cols : whirRound0Cols ctx.pAct.numCols zookRhoOpt =
      (match ctx.p.mode with | .transparent => ctx.p.numCols | .zk => ctx.p.numCols + 5))
    (hsaltLe : ctx.pAct.zkSaltBytes ≤ 64)
    {r rem : ℕ} {curIn : TwoCursor} {chIn : V7Challenger} {claimIn : GoldilocksExt5}
    {rootIn : Digest64} {foldsIn : Array GoldilocksExt5} {gluedIn : Array GluedClaim}
    {curEnd : TwoCursor} {chEnd : V7Challenger} {claimEnd : GoldilocksExt5}
    {rootEnd : Digest64} {foldsEnd : Array GoldilocksExt5} {gluedEnd : Array GluedClaim}
    (chain : WhirInterChain (whirOracleOfDbFor ctx.numRounds D) ctx.pAct batchGamma zookRhoOpt
      (fun k => (ctx.rcAt k).numQueries) r rem curIn chIn claimIn rootIn foldsIn gluedIn
      curEnd chEnd claimEnd rootEnd foldsEnd gluedEnd)
    (hsum : r + rem ≤ ctx.numRounds - 1)
    {stIn : Digest64}
    (hmIn : ChMeta chIn (6 * r + 2).toUInt64 stIn ByteArray.empty)
    (hAll : AllQueriesInDb H D (qInterRoundsFor ctx.pAct r rem curIn chIn
      (match ctx.p.mode with | .transparent => ctx.p.numCols | .zk => ctx.p.numCols + 5))) :
    (qInterRoundsFor ctx.pAct r rem curIn chIn
      (match ctx.p.mode with | .transparent => ctx.p.numCols | .zk => ctx.p.numCols + 5)).run H =
      some (curEnd, chEnd) ∧
    ChMeta chEnd (6 * (r + rem) + 2).toUInt64 chEnd.state ByteArray.empty ∧
    Nonempty (InterChainKeysInDbGen ctx.numRounds D ctx.pAct batchGamma zookRhoOpt
      (fun k => (ctx.rcAt k).numQueries) chain) := by
  induction chain generalizing stIn with
  | nil =>
    simp only [qInterRoundsFor, OracleComp.run_pure, Nat.add_zero]
    exact ⟨trivial, ⟨hmIn.1, hmIn.2.1, hmIn.2.2.1, rfl, hmIn.2.2.2.2⟩, ⟨.nil⟩⟩
  | @cons r rem cur ch claim root folds glued curEnd chEnd claimEnd rootEnd foldsEnd gluedEnd rd rest ih =>
    have hrLt : r + 1 < ctx.numRounds := by have := hctx.numRoundsGe2; omega
    unfold qInterRoundsFor at hAll ⊢
    obtain ⟨hA0, hRest⟩ := allQueriesInDb_bind.mp hAll
    obtain ⟨hRun0, ⟨k0⟩⟩ := qInterRound_allInDb_for hNoCol hctx hrLt hmIn hr0Cols hsaltLe rd hA0
    rw [hRun0] at hRest; dsimp only at hRest
    rw [run_bind_whir, hRun0]; dsimp only
    have hNextR : (6 * r + 2).toUInt64 + 6 = (6 * (r + 1) + 2).toUInt64 := by
      apply UInt64.toNat_inj.mp
      have := hctx.numRoundsLe6
      simp [Nat.toUInt64, UInt64.toNat_add]; omega
    have hmNext : ChMeta rd.t6 (6 * (r + 1) + 2).toUInt64 (k0.yAbsPow 0) ByteArray.empty := by
      rw [← hNextR]; exact k0.hMetaOut
    obtain ⟨hRunTail, hmEnd, ⟨kTail⟩⟩ := ih (by omega) hmNext hRest
    have hRadd : r + 1 + rem = r + (rem + 1) := by omega
    rw [hRadd] at hmEnd
    exact ⟨hRunTail, hmEnd, ⟨.cons k0 kTail⟩⟩

theorem qFinalRoundFor_allInDb_for {H : WhirQromX → WhirQromY}
    {D : WhirQromX → Option WhirQromY} (hNoCol : ¬ DbHasCollision whirObs D)
    {ctx : WhirQromGenCtx} (hctx : ctx.OK) {rFin : ℕ} (hrFinEq : rFin = ctx.numRounds - 1)
    {curIn : TwoCursor} {chIn : V7Challenger} {stIn : Digest64} {claimIn : GoldilocksExt5}
    {curRoot : Digest64}
    (hmIn : ChMeta chIn (6 * rFin + 2).toUInt64 stIn ByteArray.empty)
    (hsaltLe : ctx.pAct.zkSaltBytes ≤ 64)
    (rd : WhirFinalRoundData (whirOracleOfDbFor ctx.numRounds D) ctx.pAct rFin
      curIn chIn claimIn curRoot (ctx.rcAt rFin).numQueries)
    (hAll : AllQueriesInDb H D (qFinalRoundFor ctx.pAct rFin curIn chIn)) :
    (qFinalRoundFor ctx.pAct rFin curIn chIn).run H = some (rd.c5, rd.t5) ∧
    Nonempty (FinalRoundKeysInDbGen ctx.numRounds rFin D ctx.pAct curIn chIn claimIn curRoot
      (ctx.rcAt rFin).numQueries rd) := by
  let R := ctx.numRounds
  let rBase : UInt64 := (6 * rFin + 2).toUInt64
  have hRge2 := hctx.numRoundsGe2
  have hRle6 := hctx.numRoundsLe6
  have hrFinLt : rFin < ctx.numRounds := by omega
  have hk3 : ctx.pAct.foldingFactor = 3 := by
    unfold WhirQromGenCtx.pAct; cases ctx.p.mode <;> exact hctx.foldK3
  have hsc := rd.hsc; rw [hk3] at hsc
  obtain ⟨hScLen, cursSc, chsSc, sigmasSc, c0s, c2s, hc0, hcL, hch0, hchL, hsig0, hsigL, hscStep⟩ :=
    runSumcheckRoundsWith_extract hsc
  have hscStep' : ∀ j : Fin 3, ∃ cMid,
      (cursSc j.castSucc).readFrontExt5 = some (cMid, c0s j) ∧
      cMid.readFrontExt5 = some (cursSc j.succ, c2s j) ∧
      sampleChallengeExt5With (whirOracleOfDbFor R D)
        (observeTaggedWith (whirOracleOfDbFor R D) (chsSc j.castSucc) .whirSumcheck
          (encodeSumcheckRound (c0s j) (c2s j))) = some (chsSc j.succ, rd.roundAlphas[j.val]!) ∧
      sigmasSc j.succ = sumcheckEvalDeg2 (c0s j)
        (sumcheckRecoverC1 (sigmasSc j.castSucc) (c0s j) (c2s j)) (c2s j) rd.roundAlphas[j.val]! := by
    intro j
    obtain ⟨cMid, a, b, c, d⟩ := hscStep j
    have haE : rd.roundAlphas[j.val]'(by omega) = rd.roundAlphas[j.val]! :=
      (getElem!_pos rd.roundAlphas j.val (by omega)).symm
    rw [haE] at c d; exact ⟨cMid, a, b, c, d⟩
  have hrScFin : ∀ j : Fin 3, isWhirAbsSqzRoundFor R (rBase + (j.val + 1).toUInt64) = true := by
    intro j
    have hj : j.val < 3 := j.isLt
    have htn : (rBase + (j.val + 1).toUInt64).toNat = 6 * (R - 1) + 3 + j.val := by
      dsimp only [rBase]; rw [hrFinEq]; simp [Nat.toUInt64, UInt64.toNat_add]; omega
    unfold isWhirAbsSqzRoundFor
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, htn]
    left; right; omega
  delta qFinalRoundFor at hAll ⊢
  rw [hctx.qEq rFin hrFinLt] at hAll ⊢; dsimp only at hAll ⊢
  obtain ⟨hScAll, hCont1⟩ := allQueriesInDb_bind.mp hAll
  obtain ⟨hScRun, hmT1, hScDb⟩ := qRunSumcheckRounds_allInDb_for (R := R) hNoCol 3 rBase stIn curIn rd.c1
    chIn rd.t1 chsSc cursSc c0s c2s (fun j => rd.roundAlphas[j.val]!)
    hmIn hc0 hcL hch0 hchL hrScFin (fun j => by obtain ⟨c, a, b, d, _⟩ := hscStep' j; exact ⟨c, a, b, d⟩) hScAll
  rw [hScRun] at hCont1; dsimp only at hCont1
  rw [run_bind_whir, hScRun]; dsimp only
  obtain ⟨cursRes, hr0, hrL, hrSt⟩ := rd.hresRead
  have hReadRes := qReadResCoeffs_eq_of_extract (2 ^ ctx.pAct.logFinalPolyLen) rd.c1 rd.c2
    ByteArray.empty cursRes rd.hresSz hr0 hrL hrSt
  have hResBytesEq : rd.residual.toList.foldl (fun acc x => GoldilocksExt5.pushBytes acc x) ByteArray.empty =
      encodeExt5Arr rd.residual := by unfold encodeExt5Arr; rw [← Array.foldl_toList]
  have hRdResBytes : rd.resBytes = encodeExt5Arr rd.residual := rd.hresBytes
  rw [hResBytesEq] at hReadRes
  rw [hReadRes] at hCont1 ⊢; dsimp only at hCont1 ⊢
  obtain ⟨hObsAll, hCont2⟩ := allQueriesInDb_bind.mp hCont1
  have hResLe : rd.residual.size ≤ 512 := by
    rw [rd.hresSz]
    have hfl : ctx.pAct.logFinalPolyLen ≤ 9 := hctx.flnLe9
    exact (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hfl).trans (by decide)
  obtain ⟨yRes, hDRes, hRunObs, hHObs⟩ := qObserveTagged_allInDb_ex_for (R := R)
    (by decide : Blake2bDomain.whirSumcheck ≠ .whirSqueeze) (resArrBytes_size_le hResLe) hObsAll
  rw [hRunObs] at hCont2
  rw [run_bind_whir, hRunObs]
  have hqpowNe : ctx.pAct.queryPowBits ≠ 0 := by rw [hctx.qpowEq rFin hrFinLt]; have := hctx.qpowPos rFin hrFinLt; omega
  obtain ⟨nonce, tPow, dPow, hnonceRead, hpowDig, hpowChk, ht4Eq⟩ :=
    checkRoundPowWith_extract hqpowNe rd.hpow
  rw [hnonceRead] at hCont2 ⊢; dsimp only at hCont2 ⊢
  obtain ⟨hPowAll, hCont3⟩ := allQueriesInDb_bind.mp hCont2
  have hmT2 : ChMeta (observeTaggedWith (whirOracleOfDbFor R D) rd.t1 .whirSumcheck (encodeExt5Arr rd.residual))
      (rBase + 3) rd.t1.state (digest64Bytes (yRes 0)) := by
    unfold observeTaggedWith; rw [hHObs]
    exact observeDigest64_meta_empty (by simpa using hmT1) _
  have hneResD : (digest64Bytes (yRes 0)).size ≠ 0 := by rw [digest64Bytes_size]; decide
  have hpowDig' : powDigestWith (whirOracleOfDbFor R D)
      (observeTaggedWith (whirOracleOfDbFor R D) rd.t1 .whirSumcheck (encodeExt5Arr rd.residual)) nonce =
      (tPow, dPow) := by rw [← hRdResBytes]; exact hpowDig
  have h6R : (rBase + 3) + 1 = (6 * R).toUInt64 := by
    apply UInt64.toNat_inj.mp
    dsimp only [rBase]; rw [hrFinEq]; simp [Nat.toUInt64, UInt64.toNat_add]; omega
  have h6R1 : (rBase + 3) + 2 = (6 * R + 1).toUInt64 := by
    apply UInt64.toNat_inj.mp
    dsimp only [rBase]; rw [hrFinEq]; simp [Nat.toUInt64, UInt64.toNat_add]; omega
  obtain ⟨yResAbs, yPow, yPowAbs, hDResAbs, hDPow, hDPowAbs, _, hdPowEq, hRunPow, hmT4Fl⟩ :=
    qPowFlush_allInDb_ex_for (R := R) hmT2 h6R h6R1 hneResD
      (absorbMsg_digest64_size_le (6 * R).toUInt64 _ _) hpowDig' ht4Eq hPowAll
  rw [hRunPow] at hCont3; dsimp only at hCont3
  rw [run_bind_whir, hRunPow]; dsimp only
  have hrPowFin : isWhirPowRoundFor R (6 * R + 1).toUInt64 = true := by
    have htn : (6 * R + 1).toUInt64.toNat = 6 * R + 1 := by simp [Nat.toUInt64]; omega
    unfold isWhirPowRoundFor
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, htn]
    left; exact ⟨by omega, trivial⟩
  have hXofPow := xofOnlyOracle_eq_db_pow_for (R := R) hNoCol hrPowFin hDPowAbs hDPow rfl
  have hqsXof : sampleQueryIndicesWith (xofOnlyOracle fun i => yPow i.succ)
      (chFlushWith (whirOracleOfDbFor R D) rd.t4) (ctx.pAct.roundLeaves rFin) (ctx.rcAt rFin).numQueries =
      some (rd.t5, rd.queries) := by
    rw [← sampleQueryIndicesWith_congr_flushed hmT4Fl hXofPow,
      ← sampleQueryIndicesWith_eq_flush _ _ _ _ (hctx.qPos rFin hrFinLt)]
    exact rd.hqs
  rw [hqsXof] at hCont3 ⊢; dsimp only at hCont3 ⊢
  have h23 : (2 : Nat) ^ 3 = 8 := rfl
  have hopen := rd.hopen; rw [hk3, h23] at hopen
  obtain ⟨openedRows, siblings, hparse, hvm⟩ := readAndVerifyPrunedOpeningWith_eq_parse hopen
  obtain ⟨hqsLt, horSz, _, hrowProps⟩ := parsePrunedOpening_props hparse
  rw [hparse] at hCont3 ⊢; dsimp only at hCont3 ⊢
  have hqSz : rd.queries.size = (ctx.rcAt rFin).numQueries := (sampleQueryIndicesWith_extract rd.hqs).2.1
  rw [ite_eq_left hqSz.le] at hCont3 ⊢
  obtain ⟨hMkAll, _⟩ := allQueriesInDb_bind.mp hCont3
  have hLeafDomNe : ctx.pAct.mode.leafDomain ≠ .whirSqueeze := by
    unfold WhirQromGenCtx.pAct; cases hm : ctx.p.mode <;>
      simp [hm, WhirParams.zkExtParams, WhirMode.leafDomain]
  have hRowsLe : ∀ i (hi : i < rd.queries.size), ∃ lf : ByteArray,
      openedRows[i]? = some #[#[lf]] ∧ lf.size ≤ whirMaxHashBytes := by
    intro i hi
    obtain ⟨lf, salt, hor, hlfEq, hpSz, hsSz⟩ := hrowProps i hi
    refine ⟨lf, hor, ?_⟩
    rw [hlfEq, ByteArray.size_append, hpSz, hsSz]; unfold whirMaxHashBytes; omega
  have hMkDb := prunedOpeningM_allInDb_for (R := R) hLeafDomNe hvm hRowsLe hMkAll
  have hmT5 := sampleQueryIndicesWith_meta (hctx.qPos rFin hrFinLt) hmT4Fl rd.hqs
  rw [run_bind_whir]
  refine ⟨rfl, ⟨{
    cursSc := cursSc, chsSc := chsSc, sigmasSc := sigmasSc, c0s := c0s, c2s := c2s,
    hScLen := hScLen, hSc0 := ⟨hc0, hch0, hchL, hsig0, hsigL⟩, hScStep := hscStep',
    hScDb := hScDb, hResLe := hResLe, yRes := yRes, hResDb := hDRes,
    yResAbs := yResAbs, hResAbsDb := hDResAbs, nonce := nonce, tPow := tPow, dPow := dPow,
    hPowExt := ⟨hnonceRead, hpowDig, hpowChk, ht4Eq⟩,
    yPow := yPow, hPowDb := hDPow, hPow0 := hdPowEq.symm,
    yPowAbs := yPowAbs, hPowAbsDb := hDPowAbs, hMetaOut := hmT5,
    openedRows := openedRows, siblings := siblings,
    hOpenExt := ⟨horSz, hqsLt, fun i hi => by
      obtain ⟨lf, salt, hor, hlf, hp, hs⟩ := hrowProps i hi
      exact ⟨lf, salt, hor, hlf, by rw [hk3, h23]; exact hp, hs⟩, hvm⟩,
    hMkDb := hMkDb }⟩⟩

private theorem qWhirCoreGen_allInDb {H : WhirQromX → WhirQromY} {D : WhirQromX → Option WhirQromY}
    (hNoCol : ¬ DbHasCollision whirObs D) {ctx : WhirQromGenCtx} (hctx : ctx.OK)
    {curInit : TwoCursor} {chInit : V7Challenger} {stInit : Digest64}
    {evalPoint : Array GoldilocksExt5} {claimInit : GoldilocksExt5} {root0 : Digest64}
    {batchGamma : GoldilocksExt5} {baseOods : Array (GoldilocksExt5 × GoldilocksExt5)}
    {combRand : GoldilocksExt5} {zookRhoOpt : Option GoldilocksExt5}
    (hmInit : ChMeta chInit 2 stInit ByteArray.empty)
    (hr0Cols : whirRound0Cols ctx.pAct.numCols zookRhoOpt =
      (match ctx.p.mode with | .transparent => ctx.p.numCols | .zk => ctx.p.numCols + 5))
    (hcore : verifyWhirCoreWith (whirOracleOfDbFor ctx.numRounds D) ctx.pAct curInit chInit
      evalPoint claimInit root0 batchGamma baseOods combRand zookRhoOpt = true)
    (hAll : AllQueriesInDb H D (qWhirCoreGen ctx curInit chInit
      (match ctx.p.mode with | .transparent => ctx.p.numCols | .zk => ctx.p.numCols + 5))) :
    Nonempty (WhirCoreKeysInDbGen ctx D curInit chInit evalPoint claimInit root0 batchGamma
      baseOods combRand zookRhoOpt) := by
  have hpR : ctx.pAct.numRounds = ctx.numRounds := WhirQromGenCtx.OK.pAct_numRounds (ctx := ctx)
  have hsaltLe := shapeValid_zkSaltBytes_le_gen hctx
  obtain ⟨ext⟩ := verifyWhirCoreWith_fullR_extract
    (qAt := fun k => (ctx.rcAt k).numQueries)
    (by rw [hpR]; exact hctx.numRoundsGe2)
    (fun r hr => hctx.qEq r (by rwa [hpR] at hr)) hcore
  delta qWhirCoreGen at hAll
  obtain ⟨hInterAll, hC1⟩ := allQueriesInDb_bind.mp hAll
  have hm0 : ChMeta chInit (6 * 0 + 2).toUInt64 stInit ByteArray.empty := hmInit
  have hInterAll' : AllQueriesInDb H D (qInterRoundsFor ctx.pAct 0 (ctx.pAct.numRounds - 1) curInit chInit
      (match ctx.p.mode with | .transparent => ctx.p.numCols | .zk => ctx.p.numCols + 5)) := by
    rw [hpR]; exact hInterAll
  obtain ⟨hInterRun, hmMid, ⟨kInter⟩⟩ := qInterRoundsFor_allInDb_for hNoCol hctx hr0Cols hsaltLe
    ext.inter (by rw [hpR]; omega) hm0 hInterAll'
  have hInterRun' : (qInterRoundsFor ctx.pAct 0 (ctx.numRounds - 1) curInit chInit
      (match ctx.p.mode with | .transparent => ctx.p.numCols | .zk => ctx.p.numCols + 5)).run H =
      some (ext.curMid, ext.chMid) :=
    (congrArg (fun n => (qInterRoundsFor ctx.pAct 0 (n - 1) curInit chInit
      (match ctx.p.mode with | .transparent => ctx.p.numCols | .zk => ctx.p.numCols + 5)).run H) hpR).symm.trans hInterRun
  rw [hInterRun'] at hC1; dsimp only at hC1
  obtain ⟨hFinAll, hC2⟩ := allQueriesInDb_bind.mp hC1
  have hrFinEq : ctx.pAct.numRounds - 1 = ctx.numRounds - 1 := by rw [hpR]
  have hmMid' : ChMeta ext.chMid (6 * (ctx.pAct.numRounds - 1) + 2).toUInt64 ext.chMid.state ByteArray.empty := by
    simpa using hmMid
  have hFinAll' : AllQueriesInDb H D (qFinalRoundFor ctx.pAct (ctx.pAct.numRounds - 1) ext.curMid ext.chMid) := by
    rw [hrFinEq]; exact hFinAll
  obtain ⟨hFinRun, ⟨kFin⟩⟩ := qFinalRoundFor_allInDb_for hNoCol hctx hrFinEq hmMid' hsaltLe ext.rdFin hFinAll'
  have hFinRun' : (qFinalRoundFor ctx.pAct (ctx.numRounds - 1) ext.curMid ext.chMid).run H =
      some (ext.rdFin.c5, ext.rdFin.t5) :=
    (congrArg (fun n => (qFinalRoundFor ctx.pAct n ext.curMid ext.chMid).run H) hrFinEq).symm.trans hFinRun
  rw [hFinRun'] at hC2; dsimp only at hC2
  obtain ⟨hTermAll, _⟩ := allQueriesInDb_bind.mp hC2
  obtain ⟨hTailSz, cursT, chsT, sigsT, c0T, c2T, hc0, hcL, hch0, hchL, hsig0, hsigL, hstT⟩ :=
    runSumcheckRoundsWith_extract ext.td.hsc
  have hstT' : ∀ j : Fin ctx.pAct.logFinalPolyLen, ∃ cMid,
      (cursT j.castSucc).readFrontExt5 = some (cMid, c0T j) ∧
      cMid.readFrontExt5 = some (cursT j.succ, c2T j) ∧
      sampleChallengeExt5With (whirOracleOfDbFor ctx.numRounds D)
        (observeTaggedWith (whirOracleOfDbFor ctx.numRounds D) (chsT j.castSucc) .whirSumcheck
          (encodeSumcheckRound (c0T j) (c2T j))) = some (chsT j.succ, ext.td.tail[j.val]!) ∧
      sigsT j.succ = sumcheckEvalDeg2 (c0T j)
        (sumcheckRecoverC1 (sigsT j.castSucc) (c0T j) (c2T j)) (c2T j) ext.td.tail[j.val]! := by
    intro j
    obtain ⟨cMid, a, b, c, d⟩ := hstT j
    have haE : ext.td.tail[j.val]'(by omega) = ext.td.tail[j.val]! :=
      (getElem!_pos ext.td.tail j.val (by omega)).symm
    rw [haE] at c d; exact ⟨cMid, a, b, c, d⟩
  have hrTerm : ∀ j : Fin ctx.fln,
      isWhirAbsSqzRoundFor ctx.numRounds ((6 * ctx.numRounds + 1).toUInt64 + (j.val + 1).toUInt64) = true := by
    intro j
    have hj : j.val < 9 := lt_of_lt_of_le j.isLt hctx.flnLe9
    have hR6 := hctx.numRoundsLe6
    have htn : ((6 * ctx.numRounds + 1).toUInt64 + (j.val + 1).toUInt64).toNat =
        6 * ctx.numRounds + 2 + j.val := by
      simp [Nat.toUInt64, UInt64.toNat_add]; omega
    unfold isWhirAbsSqzRoundFor
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, htn]
    right; omega
  obtain ⟨_, _, hScDbT⟩ := qRunSumcheckRounds_allInDb_for (R := ctx.numRounds) hNoCol ctx.fln
    (6 * ctx.numRounds + 1).toUInt64 (kFin.yPowAbs 0) ext.rdFin.c5 ext.td.cFin
    ext.rdFin.t5 ext.td.tFin chsT cursT c0T c2T (fun j => ext.td.tail[j.val]!)
    kFin.hMetaOut hc0 hcL hch0 hchL hrTerm
    (fun j => by obtain ⟨c, a, b, d, _⟩ := hstT' j; exact ⟨c, a, b, d⟩) hTermAll
  exact ⟨{
    ext := ext, kInter := kInter, kFin := kFin,
    kTerm := {
      cursSc := cursT, chsSc := chsT, sigmasSc := sigsT, c0s := c0T, c2s := c2T,
      hTailSz := hTailSz, hSc0 := ⟨hc0, hch0, hchL, hsig0, hsigL⟩,
      hScStep := hstT', hScDb := hScDbT } }⟩

theorem isWhirAbsSqzRoundFor_one (R : ℕ) : isWhirAbsSqzRoundFor R 1 = true := by
  unfold isWhirAbsSqzRoundFor; simp

theorem isWhirAbsSqzRoundFor_two (R : ℕ) : isWhirAbsSqzRoundFor R 2 = true := by
  unfold isWhirAbsSqzRoundFor; simp

private theorem qSetupTransparentGen_allInDb {H : WhirQromX → WhirQromY}
    {D : WhirQromX → Option WhirQromY} (hNoCol : ¬ DbHasCollision whirObs D)
    {ctx : WhirQromGenCtx} (hctx : ctx.OK)
    {cur1 cur2 : TwoCursor} {ch0 ch2 ch3 ch4 : V7Challenger} {root0 : Digest64}
    {batchGamma combRand : GoldilocksExt5} {baseOods : Array (GoldilocksExt5 × GoldilocksExt5)}
    (hm0 : ChMeta ch0 0 ch0.state ByteArray.empty)
    (hgamma : sampleChallengeExt5With (whirOracleOfDbFor ctx.numRounds D) (ch0.observeDigest64 root0) =
      some (ch2, batchGamma))
    (hoods : readOodSamplesWith (whirOracleOfDbFor ctx.numRounds D) cur1 ch2 ctx.p.oodSamples =
      some (cur2, ch3, baseOods))
    (hcomb : sampleChallengeExt5With (whirOracleOfDbFor ctx.numRounds D) ch3 = some (ch4, combRand))
    (hAll : AllQueriesInDb H D (qSetupTransparentGen ctx cur1 ch0 root0)) :
    ∃ (y1 yO0 yO1 y2 : WhirQromY),
      D (absorb1Key 1 ch0.state root0) = some y1 ∧
      D (ext5HashKey .whirOod (baseOods[0]!).2) = some yO0 ∧
      D (ext5HashKey .whirOod (baseOods[1]!).2) = some yO1 ∧
      D (absorb2Key 2 (y1 0) (yO0 0) (yO1 0)) = some y2 ∧
      ChMeta ch4 2 (y2 0) ByteArray.empty ∧
      AllQueriesInDb H D (qWhirCoreGen ctx cur2 ch4 ctx.p.numCols) := by
  set R := ctx.numRounds
  delta qSetupTransparentGen at hAll
  have hmObs : ChMeta (ch0.observeDigest64 root0) 0 ch0.state (digest64Bytes root0) :=
    observeDigest64_meta_empty hm0 root0
  obtain ⟨hFl1, hCont2⟩ := allQueriesInDb_bind.mp hAll
  have h01 : (0 : UInt64) + 1 = 1 := rfl
  obtain ⟨y1, hD1, hRunFl1, hmFl1⟩ := qFlush_allInDb_ex_for (R := R) hmObs h01
    (by rw [digest64Bytes_size]; decide) (absorbMsg_digest64_size_le 1 _ _) hFl1
  rw [hRunFl1] at hCont2; dsimp only at hCont2
  have hXof1 := xofOnlyOracle_eq_db_abs_for (R := R) hNoCol (isWhirAbsSqzRoundFor_one R) hD1
  have hgammaXof : sampleChallengeExt5With (xofOnlyOracle fun i => y1 i.succ)
      (chFlushWith (whirOracleOfDbFor R D) (ch0.observeDigest64 root0)) = some (ch2, batchGamma) := by
    rw [← sampleChallengeExt5With_congr_flushed hmFl1 hXof1, ← sampleChallengeExt5With_eq_flush]
    exact hgamma
  rw [hgammaXof] at hCont2; dsimp only at hCont2
  have hmCh2 := sampleChallengeExt5With_meta hmFl1 hgamma
  obtain ⟨hOodAll, hCont3⟩ := allQueriesInDb_bind.mp hCont2
  have hoods2 : readOodSamplesWith (whirOracleOfDbFor R D) cur1 ch2 2 = some (cur2, ch3, baseOods) := by
    rw [← hctx.ood2]; exact hoods
  obtain ⟨yO0, yO1, hDO0, hDO1, hRunOod, hmCh3⟩ := qReadOod2_allInDb_for (R := R) hmCh2 hXof1 hoods2 hOodAll
  rw [hRunOod] at hCont3; dsimp only at hCont3
  obtain ⟨hFl2, hCont4⟩ := allQueriesInDb_bind.mp hCont3
  have h11 : (1 : UInt64) + 1 = 2 := rfl
  obtain ⟨y2, hD2, hRunFl2, hmFl2⟩ := qFlush_allInDb_ex_for (R := R) hmCh3 h11
    (by rw [digest64PairBytes_size]; decide) (absorbMsg_digest64Pair_size_le 2 _ _ _) hFl2
  rw [hRunFl2] at hCont4; dsimp only at hCont4
  have hXof2 := xofOnlyOracle_eq_db_abs_for (R := R) hNoCol (isWhirAbsSqzRoundFor_two R) hD2
  have hcombXof : sampleChallengeExt5With (xofOnlyOracle fun i => y2 i.succ)
      (chFlushWith (whirOracleOfDbFor R D) ch3) = some (ch4, combRand) := by
    rw [← sampleChallengeExt5With_congr_flushed hmFl2 hXof2, ← sampleChallengeExt5With_eq_flush]
    exact hcomb
  rw [hcombXof] at hCont4; dsimp only at hCont4
  exact ⟨y1, yO0, yO1, y2, hD1, hDO0, hDO1, hD2, sampleChallengeExt5With_meta hmFl2 hcomb, hCont4⟩

private theorem qSetupZkGen_allInDb {H : WhirQromX → WhirQromY}
    {D : WhirQromX → Option WhirQromY} (hNoCol : ¬ DbHasCollision whirObs D)
    {ctx : WhirQromGenCtx} (hctx : ctx.OK)
    {cur1 cur2 cur3 : TwoCursor} {ch0 ch3 ch4 ch5 ch6 : V7Challenger} {root0 : Digest64}
    {maskTarget zookRho batchGamma combRand : GoldilocksExt5}
    {baseOods : Array (GoldilocksExt5 × GoldilocksExt5)}
    (hm0 : ChMeta ch0 0 ch0.state ByteArray.empty)
    (hmask : cur1.readFrontExt5 = some (cur2, maskTarget))
    (hrho : sampleChallengeExt5With (whirOracleOfDbFor ctx.numRounds D)
      (observeTaggedWith (whirOracleOfDbFor ctx.numRounds D) (ch0.observeDigest64 root0) .whirSumcheck
        (GoldilocksExt5.pushBytes ByteArray.empty maskTarget)) = some (ch3, zookRho))
    (hgamma : sampleChallengeExt5With (whirOracleOfDbFor ctx.numRounds D) ch3 = some (ch4, batchGamma))
    (hoods : readOodSamplesWith (whirOracleOfDbFor ctx.numRounds D) cur2 ch4 ctx.p.oodSamples =
      some (cur3, ch5, baseOods))
    (hcomb : sampleChallengeExt5With (whirOracleOfDbFor ctx.numRounds D) ch5 = some (ch6, combRand))
    (hAll : AllQueriesInDb H D (qSetupZkGen ctx cur1 ch0 root0)) :
    ∃ (yMask y1 yO0 yO1 y2 : WhirQromY),
      D (ext5HashKey .whirSumcheck maskTarget) = some yMask ∧
      D (absorb2Key 1 ch0.state root0 (yMask 0)) = some y1 ∧
      D (ext5HashKey .whirOod (baseOods[0]!).2) = some yO0 ∧
      D (ext5HashKey .whirOod (baseOods[1]!).2) = some yO1 ∧
      D (absorb2Key 2 (y1 0) (yO0 0) (yO1 0)) = some y2 ∧
      ChMeta ch6 2 (y2 0) ByteArray.empty ∧
      AllQueriesInDb H D (qWhirCoreGen ctx cur3 ch6 (ctx.p.numCols + 5)) := by
  set R := ctx.numRounds
  delta qSetupZkGen at hAll
  rw [hmask] at hAll; dsimp only at hAll
  have hmObsR : ChMeta (ch0.observeDigest64 root0) 0 ch0.state (digest64Bytes root0) :=
    observeDigest64_meta_empty hm0 root0
  obtain ⟨hMaskAll, hCont2⟩ := allQueriesInDb_bind.mp hAll
  obtain ⟨yMask, hDMask, hRunMask, hHMask⟩ :=
    qObserveTagged_allInDb_ex_for (R := R) (by decide) (ext5Bytes_size_le _) hMaskAll
  rw [hRunMask] at hCont2
  set ch2 := observeTaggedWith (whirOracleOfDbFor R D) (ch0.observeDigest64 root0) .whirSumcheck
    (GoldilocksExt5.pushBytes ByteArray.empty maskTarget)
  have hmCh2 : ChMeta ch2 0 ch0.state (digest64PairBytes root0 (yMask 0)) := by
    dsimp only [ch2]; unfold observeTaggedWith; rw [hHMask]
    exact observeDigest64_meta_one hmObsR _
  obtain ⟨hFl1, hCont3⟩ := allQueriesInDb_bind.mp hCont2
  have h01 : (0 : UInt64) + 1 = 1 := rfl
  obtain ⟨y1, hD1, hRunFl1, hmFl1⟩ := qFlush_allInDb_ex_for (R := R) hmCh2 h01
    (by rw [digest64PairBytes_size]; decide) (absorbMsg_digest64Pair_size_le 1 _ _ _) hFl1
  rw [hRunFl1] at hCont3; dsimp only at hCont3
  have hXof1 := xofOnlyOracle_eq_db_abs_for (R := R) hNoCol (isWhirAbsSqzRoundFor_one R) hD1
  have hrhoXof : sampleChallengeExt5With (xofOnlyOracle fun i => y1 i.succ)
      (chFlushWith (whirOracleOfDbFor R D) ch2) = some (ch3, zookRho) := by
    rw [← sampleChallengeExt5With_congr_flushed hmFl1 hXof1, ← sampleChallengeExt5With_eq_flush]
    exact hrho
  rw [hrhoXof] at hCont3; dsimp only at hCont3
  have hmCh3 := sampleChallengeExt5With_meta hmFl1 hrho
  have hflCh3 : chFlushWith (whirOracleOfDbFor R D) ch3 = ch3 := chFlushWith_eq_of_empty hmCh3.2.2.2.2
  have hgammaXof : sampleChallengeExt5With (xofOnlyOracle fun i => y1 i.succ) ch3 =
      some (ch4, batchGamma) := by
    rw [← sampleChallengeExt5With_congr_flushed hmCh3 hXof1]; exact hgamma
  rw [hgammaXof] at hCont3; dsimp only at hCont3
  have hmCh4 := sampleChallengeExt5With_meta (by rwa [hflCh3]) hgamma
  obtain ⟨hOodAll, hCont4⟩ := allQueriesInDb_bind.mp hCont3
  have hoods2 : readOodSamplesWith (whirOracleOfDbFor R D) cur2 ch4 2 = some (cur3, ch5, baseOods) := by
    rw [← hctx.ood2]; exact hoods
  obtain ⟨yO0, yO1, hDO0, hDO1, hRunOod, hmCh5⟩ := qReadOod2_allInDb_for (R := R) hmCh4 hXof1 hoods2 hOodAll
  rw [hRunOod] at hCont4; dsimp only at hCont4
  obtain ⟨hFl2, hCont5⟩ := allQueriesInDb_bind.mp hCont4
  have h11 : (1 : UInt64) + 1 = 2 := rfl
  obtain ⟨y2, hD2, hRunFl2, hmFl2⟩ := qFlush_allInDb_ex_for (R := R) hmCh5 h11
    (by rw [digest64PairBytes_size]; decide) (absorbMsg_digest64Pair_size_le 2 _ _ _) hFl2
  rw [hRunFl2] at hCont5; dsimp only at hCont5
  have hXof2 := xofOnlyOracle_eq_db_abs_for (R := R) hNoCol (isWhirAbsSqzRoundFor_two R) hD2
  have hcombXof : sampleChallengeExt5With (xofOnlyOracle fun i => y2 i.succ)
      (chFlushWith (whirOracleOfDbFor R D) ch5) = some (ch6, combRand) := by
    rw [← sampleChallengeExt5With_congr_flushed hmFl2 hXof2, ← sampleChallengeExt5With_eq_flush]
    exact hcomb
  rw [hcombXof] at hCont5; dsimp only at hCont5
  exact ⟨yMask, y1, yO0, yO1, y2, hDMask, hD1, hDO0, hDO1, hD2,
    sampleChallengeExt5With_meta hmFl2 hcomb, hCont5⟩

theorem whirVerCompGen_records_all_keys_transparent {H : WhirQromX → WhirQromY}
    {D : WhirQromX → Option WhirQromY} (hNoCol : ¬ DbHasCollision whirObs D)
    {ctx : WhirQromGenCtx} (hctx : ctx.OK) (hmode : ctx.p.mode = .transparent)
    {proof : ByteArray}
    (hacc : verifyTransparentMultiWith (whirOracleOfDbFor ctx.numRounds D) ctx.p
      ctx.evalPointArr ctx.targetsArr proof = true)
    (hAll : AllQueriesInDb H D (whirVerCompGen ctx proof)) :
    ∃ (cur0 cur1 cur2 : TwoCursor) (ch2 ch3 ch4 : V7Challenger) (claim0 : GoldilocksExt5)
      (root0 : Digest64) (batchGamma : GoldilocksExt5)
      (baseOods : Array (GoldilocksExt5 × GoldilocksExt5)) (combRand : GoldilocksExt5)
      (y1 yO0 yO1 y2 : WhirQromY),
      let ch0 := initWhirChallengerMultiWith (whirOracleOfDbFor ctx.numRounds D) ctx.p
        ctx.evalPointArr ctx.targetsArr
      cur0 = ⟨proof, 4, proof.size⟩ ∧
      cur0.readFrontDigest64 = some (cur1, root0) ∧
      D (absorb1Key 1 ch0.state root0) = some y1 ∧
      D (ext5HashKey .whirOod (baseOods[0]!).2) = some yO0 ∧
      D (ext5HashKey .whirOod (baseOods[1]!).2) = some yO1 ∧
      D (absorb2Key 2 (y1 0) (yO0 0) (yO1 0)) = some y2 ∧
      ChMeta ch4 2 (y2 0) ByteArray.empty ∧
      sampleChallengeExt5With (whirOracleOfDbFor ctx.numRounds D) (ch0.observeDigest64 root0) =
        some (ch2, batchGamma) ∧
      readOodSamplesWith (whirOracleOfDbFor ctx.numRounds D) cur1 ch2 ctx.p.oodSamples =
        some (cur2, ch3, baseOods) ∧
      sampleChallengeExt5With (whirOracleOfDbFor ctx.numRounds D) ch3 = some (ch4, combRand) ∧
      GoldilocksExt5.toModel claim0 =
        (∑ c : Fin ctx.targetsArr.size,
          GoldilocksExt5.toModel ctx.targetsArr[c.val] * (GoldilocksExt5.toModel batchGamma) ^ c.val) +
        (∑ i : Fin baseOods.size,
          (GoldilocksExt5.toModel combRand) ^ (1 + i.val) *
            GoldilocksExt5.toModel baseOods[i.val].2) ∧
      Nonempty (WhirCoreKeysInDbGen ctx D cur2 ch4 ctx.evalPointArr claim0 root0 batchGamma
        baseOods combRand none) := by
  obtain ⟨_, _, _, _, hsz4, hb0, hb1, hb2, hb3, cur0, cur1, cur2, ch2, ch3, ch4, claim0, root0,
    batchGamma, baseOods, combRand, hcur0, hroot0, hgamma, hoods, hcomb, hcl0, hcore⟩ :=
    verifyTransparentMultiWith_guards_full hacc
  have hinitT : TwoCursor.init proof = some (.transparent, cur0) :=
    (twoCursor_init_transparent_iff proof cur0).mpr ⟨hsz4, hb0, hb1, hb2, hb3, hcur0⟩
  delta whirVerCompGen at hAll
  rw [hinitT, hmode] at hAll; simp only at hAll
  rw [show (WhirMode.transparent != WhirMode.transparent) = false from rfl,
    ite_eq_right Bool.false_ne_true, hroot0] at hAll; simp only at hAll
  obtain ⟨hInitAll, hCont1⟩ := allQueriesInDb_bind.mp hAll
  rw [qInitChallenger_allInDb_for (R := ctx.numRounds) hInitAll] at hCont1
  have hm0 : ChMeta (initWhirChallengerMultiWith (whirOracleOfDbFor ctx.numRounds D) ctx.p
      ctx.evalPointArr ctx.targetsArr) 0
      (initWhirChallengerMultiWith (whirOracleOfDbFor ctx.numRounds D) ctx.p
        ctx.evalPointArr ctx.targetsArr).state ByteArray.empty := chInitWith_meta _ _
  obtain ⟨y1, yO0, yO1, y2, hD1, hDO0, hDO1, hD2, hmCh4, hCont4⟩ :=
    qSetupTransparentGen_allInDb hNoCol hctx hm0 hgamma hoods hcomb hCont1
  have hpActEq : ctx.pAct = ctx.p := by unfold WhirQromGenCtx.pAct; rw [hmode]
  have hcoreAct : verifyWhirCoreWith (whirOracleOfDbFor ctx.numRounds D) ctx.pAct cur2 ch4
      ctx.evalPointArr claim0 root0 batchGamma baseOods combRand none = true := by
    rw [hpActEq]; exact hcore
  have hr0Eq : whirRound0Cols ctx.pAct.numCols none =
      (match ctx.p.mode with | .transparent => ctx.p.numCols | .zk => ctx.p.numCols + 5) := by
    unfold whirRound0Cols; rw [hpActEq, hmode]
  have hContCore : AllQueriesInDb H D (qWhirCoreGen ctx cur2 ch4
      (match ctx.p.mode with | .transparent => ctx.p.numCols | .zk => ctx.p.numCols + 5)) := by
    rw [hmode]; exact hCont4
  have hCoreKeys := qWhirCoreGen_allInDb hNoCol hctx hmCh4 hr0Eq hcoreAct hContCore
  exact ⟨cur0, cur1, cur2, ch2, ch3, ch4, claim0, root0, batchGamma, baseOods, combRand,
    y1, yO0, yO1, y2, hcur0, hroot0, hD1, hDO0, hDO1, hD2, hmCh4, hgamma, hoods, hcomb, hcl0,
    hCoreKeys⟩

theorem whirVerCompGen_records_all_keys_zk {H : WhirQromX → WhirQromY}
    {D : WhirQromX → Option WhirQromY} (hNoCol : ¬ DbHasCollision whirObs D)
    {ctx : WhirQromGenCtx} (hctx : ctx.OK) (hmode : ctx.p.mode = .zk)
    {proof : ByteArray}
    (hacc : verifyZkMultiWith (whirOracleOfDbFor ctx.numRounds D) ctx.p
      ctx.evalPointArr ctx.targetsArr proof = true)
    (hAll : AllQueriesInDb H D (whirVerCompGen ctx proof)) :
    ∃ (cur0 cur1 cur2 cur3 : TwoCursor) (ch3 ch4 ch5 ch6 : V7Challenger) (claim0 : GoldilocksExt5)
      (root0 : Digest64) (maskTarget zookRho batchGamma : GoldilocksExt5)
      (baseOods : Array (GoldilocksExt5 × GoldilocksExt5)) (combRand : GoldilocksExt5)
      (yMask y1 yO0 yO1 y2 : WhirQromY),
      let ch0 := initWhirChallengerMultiWith (whirOracleOfDbFor ctx.numRounds D) ctx.p
        ctx.evalPointArr ctx.targetsArr
      let ch2 := observeTaggedWith (whirOracleOfDbFor ctx.numRounds D) (ch0.observeDigest64 root0)
        .whirSumcheck (GoldilocksExt5.pushBytes ByteArray.empty maskTarget)
      cur0 = ⟨proof, 4, proof.size⟩ ∧
      cur0.readFrontDigest64 = some (cur1, root0) ∧
      cur1.readFrontExt5 = some (cur2, maskTarget) ∧
      D (ext5HashKey .whirSumcheck maskTarget) = some yMask ∧
      D (absorb2Key 1 ch0.state root0 (yMask 0)) = some y1 ∧
      D (ext5HashKey .whirOod (baseOods[0]!).2) = some yO0 ∧
      D (ext5HashKey .whirOod (baseOods[1]!).2) = some yO1 ∧
      D (absorb2Key 2 (y1 0) (yO0 0) (yO1 0)) = some y2 ∧
      ChMeta ch6 2 (y2 0) ByteArray.empty ∧
      sampleChallengeExt5With (whirOracleOfDbFor ctx.numRounds D) ch2 = some (ch3, zookRho) ∧
      sampleChallengeExt5With (whirOracleOfDbFor ctx.numRounds D) ch3 = some (ch4, batchGamma) ∧
      readOodSamplesWith (whirOracleOfDbFor ctx.numRounds D) cur2 ch4 ctx.p.oodSamples =
        some (cur3, ch5, baseOods) ∧
      sampleChallengeExt5With (whirOracleOfDbFor ctx.numRounds D) ch5 = some (ch6, combRand) ∧
      GoldilocksExt5.toModel claim0 =
        ((∑ c : Fin ctx.targetsArr.size,
          GoldilocksExt5.toModel ctx.targetsArr[c.val] * (GoldilocksExt5.toModel batchGamma) ^ c.val) +
          GoldilocksExt5.toModel maskTarget * GoldilocksExt5.toModel zookRho) +
        (∑ i : Fin baseOods.size,
          (GoldilocksExt5.toModel combRand) ^ (1 + i.val) *
            GoldilocksExt5.toModel baseOods[i.val].2) ∧
      Nonempty (WhirCoreKeysInDbGen ctx D cur3 ch6 (ctx.evalPointArr.push GoldilocksExt5.zero)
        claim0 root0 batchGamma baseOods combRand (some zookRho)) := by
  obtain ⟨_, _, _, _, _, hsz4, hb0, hb1, hb2, hb3, cur0, cur1, cur2, cur3, ch3, ch4, ch5, ch6,
    claim0, root0, maskTarget, zookRho, batchGamma, baseOods, combRand, hcur0, hroot0, hmask,
    hrho, hgamma, hoods, hcomb, hcl0, hcore⟩ := verifyZkMultiWith_guards_full hacc
  have hinitZ : TwoCursor.init proof = some (.zk, cur0) :=
    (twoCursor_init_zk_iff proof cur0).mpr ⟨hsz4, hb0, hb1, hb2, hb3, hcur0⟩
  delta whirVerCompGen at hAll
  rw [hinitZ, hmode] at hAll; simp only at hAll
  rw [show (WhirMode.zk != WhirMode.zk) = false from rfl,
    ite_eq_right Bool.false_ne_true, hroot0] at hAll; simp only at hAll
  obtain ⟨hInitAll, hCont1⟩ := allQueriesInDb_bind.mp hAll
  rw [qInitChallenger_allInDb_for (R := ctx.numRounds) hInitAll] at hCont1
  have hm0 : ChMeta (initWhirChallengerMultiWith (whirOracleOfDbFor ctx.numRounds D) ctx.p
      ctx.evalPointArr ctx.targetsArr) 0
      (initWhirChallengerMultiWith (whirOracleOfDbFor ctx.numRounds D) ctx.p
        ctx.evalPointArr ctx.targetsArr).state ByteArray.empty := chInitWith_meta _ _
  obtain ⟨yMask, y1, yO0, yO1, y2, hDMask, hD1, hDO0, hDO1, hD2, hmCh6, hCont5⟩ :=
    qSetupZkGen_allInDb hNoCol hctx hm0 hmask hrho hgamma hoods hcomb hCont1
  have hpActEq : ctx.pAct = ctx.p.zkExtParams := by unfold WhirQromGenCtx.pAct; rw [hmode]
  have hcoreAct : verifyWhirCoreWith (whirOracleOfDbFor ctx.numRounds D) ctx.pAct cur3 ch6
      (ctx.evalPointArr.push GoldilocksExt5.zero) claim0 root0 batchGamma baseOods combRand
      (some zookRho) = true := by rw [hpActEq]; exact hcore
  have hr0Eq : whirRound0Cols ctx.pAct.numCols (some zookRho) =
      (match ctx.p.mode with | .transparent => ctx.p.numCols | .zk => ctx.p.numCols + 5) := by
    unfold whirRound0Cols; rw [hpActEq, hmode]; rfl
  have hContCore : AllQueriesInDb H D (qWhirCoreGen ctx cur3 ch6
      (match ctx.p.mode with | .transparent => ctx.p.numCols | .zk => ctx.p.numCols + 5)) := by
    rw [hmode]; exact hCont5
  have hCoreKeys := qWhirCoreGen_allInDb hNoCol hctx hmCh6 hr0Eq hcoreAct hContCore
  exact ⟨cur0, cur1, cur2, cur3, ch3, ch4, ch5, ch6, claim0, root0, maskTarget, zookRho,
    batchGamma, baseOods, combRand, yMask, y1, yO0, yO1, y2,
    hcur0, hroot0, hmask, hDMask, hD1, hDO0, hDO1, hD2, hmCh6, hrho, hgamma, hoods, hcomb, hcl0,
    hCoreKeys⟩

/-- Generalized QROM experiment with `Nv`-query reversible classical WHIR verifier (`R ∈ {4, 5, 6}`). -/
noncomputable def runVerifierInQromGen {W_aux : Type*} [Fintype W_aux]
    (ctx : WhirQromGenCtx)
    (proofOf : (WhirQromX × (WhirQromY × W_aux)) → ByteArray)
    {advU : ℕ → QState (WhirQromX × (WhirQromY × W_aux)) → QState (WhirQromX × (WhirQromY × W_aux))}
    (hAdvU : ∀ k, IsUnitary (advU k))
    {ψ0 : QState (WhirQromX × (WhirQromY × W_aux))} (hψ0 : IsUnitState ψ0)
    (Q Nv : ℕ) :
    QState (COState (VerState WhirQromX WhirQromY W_aux Nv) WhirQromX WhirQromY) :=
  liftAdv (verFinalOfComp whirX0 Nv)
    (runAlg (verCOAlg (fun a => whirVerCompGen ctx (proofOf a)) whirOpY whirX0 whirY0 hAdvU hψ0 Q Nv)
      (Q + Nv))

private theorem stdRun_ver_support_spec_gen {W_aux : Type*} [Fintype W_aux]
    (ctx : WhirQromGenCtx) (proofOf : (WhirQromX × (WhirQromY × W_aux)) → ByteArray)
    {advU : ℕ → QState (WhirQromX × (WhirQromY × W_aux)) → QState (WhirQromX × (WhirQromY × W_aux))}
    (hAdvU : ∀ k, IsUnitary (advU k)) (ψ0 : QState (WhirQromX × (WhirQromY × W_aux)))
    (Q Nv : ℕ) (s : VerState WhirQromX WhirQromY W_aux Nv) (H : WhirQromX → WhirQromY)
    (hne : liftAdvStd (verFinalOfComp whirX0 Nv)
      (stdRun (combinedSteps Q (fun k => liftAdvStep (Nv := Nv) (advU k))
          (verUOfComp (fun a => whirVerCompGen ctx (proofOf a)) whirX0 whirY0 Nv))
        (permOracleV whirOpY) (liftAdvInit whirX0 whirY0 Nv ψ0) (Q + Nv)) (s, H) ≠ 0) :
    (∀ k : Fin Nv, verTrX s k =
      nextQueryAt (trYFun whirY0 (verTrY s)) k.val (whirVerCompGen ctx (proofOf (verSavedAdv s)))) ∧
    (∀ k : Fin Nv, verTrY s k = H ((verTrX s k).getD whirX0)) := by
  let comp := fun a => whirVerCompGen ctx (proofOf a)
  have hAdvExt : ∀ j, IsUnitary (liftAdvStep (Nv := Nv) (advU j)) := fun j =>
    isUnitary_liftAdvStep (hAdvU j)
  have hVerU : ∀ j, IsUnitary (verUOfComp comp whirX0 whirY0 Nv j) :=
    isUnitary_verUOfComp comp whirX0 whirY0 Nv
  have hVerFin : IsUnitary (verFinalOfComp (Y := WhirQromY) (W_aux := W_aux) whirX0 Nv) :=
    isUnitary_verFinalOfComp whirX0 Nv
  set M : ℝ := (Fintype.card (WhirQromX → WhirQromY) : ℝ)
  have hpt : liftAdvStd (verFinalOfComp whirX0 Nv)
      (stdRun (combinedSteps Q (fun j => liftAdvStep (Nv := Nv) (advU j))
          (verUOfComp comp whirX0 whirY0 Nv))
        (permOracleV whirOpY) (liftAdvInit whirX0 whirY0 Nv ψ0) (Q + Nv)) (s, H) =
      verFinalOfComp whirX0 Nv (runWithOracle H (verUOfComp comp whirX0 whirY0 Nv)
        (permOracleV whirOpY)
        (runWithOracle H (fun j => liftAdvStep (Nv := Nv) (advU j)) (permOracleV whirOpY)
          (liftAdvInit whirX0 whirY0 Nv ψ0) Q) Nv) s /
        ((Real.sqrt M : ℝ) : ℂ) := by
    set c : ℂ := ((Real.sqrt M : ℝ) : ℂ)⁻¹
    have hfn : (fun a' =>
        stdRun (combinedSteps Q (fun j => liftAdvStep (Nv := Nv) (advU j))
            (verUOfComp comp whirX0 whirY0 Nv))
          (permOracleV whirOpY) (liftAdvInit whirX0 whirY0 Nv ψ0) (Q + Nv) (a', H)) =
        c • runWithOracle H (verUOfComp comp whirX0 whirY0 Nv) (permOracleV whirOpY)
          (runWithOracle H (fun j => liftAdvStep (Nv := Nv) (advU j)) (permOracleV whirOpY)
            (liftAdvInit whirX0 whirY0 Nv ψ0) Q) Nv := by
      funext a'
      rw [stdRun_apply (isUnitary_combinedSteps Q hAdvExt hVerU) (isUnitary_permOracleV whirOpY)
        (liftAdvInit whirX0 whirY0 Nv ψ0) (Q + Nv) a' H,
        runWithOracle_combinedSteps H Q (fun j => liftAdvStep (Nv := Nv) (advU j))
          (verUOfComp comp whirX0 whirY0 Nv) (permOracleV whirOpY)
          (liftAdvInit whirX0 whirY0 Nv ψ0) Nv, div_eq_inv_mul]
      rfl
    change verFinalOfComp whirX0 Nv (fun a' =>
      stdRun (combinedSteps Q (fun j => liftAdvStep (Nv := Nv) (advU j))
          (verUOfComp comp whirX0 whirY0 Nv))
        (permOracleV whirOpY) (liftAdvInit whirX0 whirY0 Nv ψ0) (Q + Nv) (a', H)) s = _
    rw [hfn, hVerFin.map_smul, div_eq_inv_mul]; rfl
  have hne' : verFinalOfComp whirX0 Nv (runWithOracle H (verUOfComp comp whirX0 whirY0 Nv)
      (permOracleV whirOpY)
      (runWithOracle H (fun j => liftAdvStep (Nv := Nv) (advU j)) (permOracleV whirOpY)
        (liftAdvInit whirX0 whirY0 Nv ψ0) Q) Nv) s ≠ 0 := by
    intro hz; apply hne; rw [hpt, hz, zero_div]
  rw [verFinal_runWithOracle_verUOfComp_eq_perm] at hne'
  let π := verFullPerm comp whirOpY whirX0 whirY0 Nv H
  let pre := π.symm s
  have hpre_reg : pre.2.2.2 = verRegInit whirX0 whirY0 Nv := by
    by_contra hnot; apply hne'
    change runWithOracle H (fun j => liftAdvStep (Nv := Nv) (advU j)) (permOracleV whirOpY)
      (liftAdvInit whirX0 whirY0 Nv ψ0) Q pre = 0
    rw [runWithOracle_liftAdvStep whirOpY whirX0 whirY0 Nv H hAdvU ψ0 Q pre]; simp [hnot]
  have hs_eq : s = π (pre.1, (pre.2.1, (pre.2.2.1, verRegInit whirX0 whirY0 Nv))) := by
    have hpre_eq : pre = (pre.1, (pre.2.1, (pre.2.2.1, verRegInit whirX0 whirY0 Nv))) := by
      rcases pre with ⟨xP, yP, wP, rP⟩; dsimp only at hpre_reg; rw [hpre_reg]
    rw [← hpre_eq]; exact (π.apply_symm_apply s).symm
  have hspec := verFullPerm_spec comp whirOpY whirX0 whirY0 whirOpY_zero Nv H (pre.1, (pre.2.1, pre.2.2.1))
  rw [← hs_eq] at hspec
  rw [hspec.1]
  exact hspec.2

/-- **Generalized Unconditional QROM Reduction Theorem (`runVerifierInQromGen_measProb_le`):**
For ANY `R ∈ {4, 5, 6}` ladder certified at `(7/8)/2^259`, ANY `Q`-query quantum adversary,
and ANY `Nv ≥ whirVerifierQueryBound` with `Q + Nv ≤ 2^128`:
`measProb Forge (runVerifierInQromGen ...) ≤ (62 / 64) * ((Q + Nv) / 2 ^ 128) ^ 2`! -/
theorem runVerifierInQromGen_measProb_le {W_aux : Type*} [Fintype W_aux]
    {ctx : WhirQromGenCtx} (hctx : ctx.OK)
    (proofOf : (WhirQromX × (WhirQromY × W_aux)) → ByteArray)
    {advU : ℕ → QState (WhirQromX × (WhirQromY × W_aux)) → QState (WhirQromX × (WhirQromY × W_aux))}
    (hAdvU : ∀ k, IsUnitary (advU k))
    {ψ0 : QState (WhirQromX × (WhirQromY × W_aux))} (hψ0 : IsUnitState ψ0)
    {Q Nv : ℕ} (hNv : whirVerifierQueryBound ≤ Nv) (hN : Q + Nv ≤ 2 ^ 128)
    (Forge : COState (VerState WhirQromX WhirQromY W_aux Nv) WhirQromX WhirQromY → Prop)
    [DecidablePred Forge]
    (hRed : ∀ (s : VerState WhirQromX WhirQromY W_aux Nv) (D : WhirQromX → Option WhirQromY),
      (∃ H : WhirQromX → WhirQromY,
        AllQueriesInDb H D (whirVerCompGen ctx (proofOf (verSavedAdv s)))) →
      Forge (s, D) → WhirDbBadGen ctx D) :
    measProb Forge (runVerifierInQromGen ctx proofOf hAdvU hψ0 Q Nv) ≤
      (62 / 64 : ℝ) * (((Q + Nv : ℕ) : ℝ) / (2 : ℝ) ^ 128) ^ 2 := by
  classical
  let comp := fun a => whirVerCompGen ctx (proofOf a)
  have hAdvExt : ∀ k, IsUnitary (liftAdvStep (Nv := Nv) (advU k)) :=
    fun k => isUnitary_liftAdvStep (hAdvU k)
  have hVerU : ∀ k, IsUnitary (verUOfComp comp whirX0 whirY0 Nv k) :=
    isUnitary_verUOfComp comp whirX0 whirY0 Nv
  have hVerFin : IsUnitary (verFinalOfComp (Y := WhirQromY) (W_aux := W_aux) whirX0 Nv) :=
    isUnitary_verFinalOfComp whirX0 Nv
  have hψ0Ext : IsUnitState (liftAdvInit whirX0 whirY0 Nv ψ0) :=
    isUnitState_liftAdvInit whirX0 whirY0 Nv hψ0
  set coAlg := verCOAlg comp whirOpY whirX0 whirY0 hAdvU hψ0 Q Nv
  set ψ_co := runVerifierInQromGen ctx proofOf hAdvU hψ0 Q Nv
  set φ_std : QState (StdState (VerState WhirQromX WhirQromY W_aux Nv) WhirQromX WhirQromY) :=
    liftAdvStd (verFinalOfComp whirX0 Nv)
      (stdRun (combinedSteps Q (fun k => liftAdvStep (Nv := Nv) (advU k))
          (verUOfComp comp whirX0 whirY0 Nv))
        (permOracleV whirOpY) (liftAdvInit whirX0 whirY0 Nv ψ0) (Q + Nv))
  have hdecomp : decompAll ψ_co = embedStd φ_std := by
    dsimp only [ψ_co, runVerifierInQromGen, φ_std, coAlg, verCOAlg]
    rw [decompAll_liftAdv hVerFin,
      decompAll_runAlg_eq_embedStd (isUnitary_permOracleV whirOpY) _ (fun _ => rfl)
        (liftAdvInit whirX0 whirY0 Nv ψ0) rfl (Q + Nv),
      liftAdv_embedStd hVerFin]
    rfl
  have hφ_unit : IsUnitState φ_std :=
    (isUnitary_liftAdvStd hVerFin).preserve_unit
      (isUnitState_stdRun (isUnitary_combinedSteps Q hAdvExt hVerU)
        (isUnitary_permOracleV whirOpY) hψ0Ext (Q + Nv))
  let ErrRec : COState (VerState WhirQromX WhirQromY W_aux Nv) WhirQromX WhirQromY → Prop :=
    fun st => True ∧ ∃ (k : Fin Nv) (p : WhirQromX × WhirQromY),
      verTranscript st.1 k = some p ∧ st.2 p.1 ≠ some p.2
  have hCons : ∀ (s : VerState WhirQromX WhirQromY W_aux Nv) (H : WhirQromX → WhirQromY),
      φ_std (s, H) ≠ 0 → ∀ (k : Fin Nv) (p : WhirQromX × WhirQromY),
        verTranscript s k = some p → H p.1 = p.2 := by
    intro s H hne k p hp
    have hsp := (stdRun_ver_support_spec_gen ctx proofOf hAdvU ψ0 Q Nv s H hne).2 k
    unfold verTranscript at hp
    cases htk : verTrX s k with
    | none => simp [htk] at hp
    | some x =>
      simp only [htk, Option.map_some, Option.some.injEq] at hp
      subst hp; rw [htk, Option.getD_some] at hsp; exact hsp.symm
  have hSupp : ∀ s D, ψ_co (s, D) ≠ 0 → ∃ H : WhirQromX → WhirQromY, φ_std (s, H) ≠ 0 := by
    intro s D hne
    by_contra hall; push Not at hall
    have hzeroEmb : measProb (fun st : COState _ WhirQromX WhirQromY => st.1 = s) (embedStd φ_std) = 0 := by
      rw [measProb_embedStd _ (fun st => st.1 = s) (fun st => st.1 = s) (fun _ _ => Iff.rfl)]
      rw [measProb, sqNorm]
      refine Finset.sum_eq_zero fun ⟨a, H⟩ _ => ?_
      by_cases ha : a = s
      · subst ha; simp [proj, hall H]
      · simp [proj, ha]
    have hzeroCo : measProb (fun st : COState _ WhirQromX WhirQromY => st.1 = s) ψ_co = 0 := by
      rw [← measProb_adv_decompAll (P := fun a => a = s) ψ_co, hdecomp, hzeroEmb]
    have hle : ‖ψ_co (s, D)‖ ^ 2 ≤ measProb (fun st : COState _ WhirQromX WhirQromY => st.1 = s) ψ_co := by
      rw [measProb, sqNorm]
      have hterm : ‖proj (fun st : COState _ WhirQromX WhirQromY => st.1 = s) ψ_co (s, D)‖ ^ 2 =
          ‖ψ_co (s, D)‖ ^ 2 := by simp [proj]
      rw [← hterm]
      exact Finset.single_le_sum
        (fun st _ => sq_nonneg ‖proj (fun st : COState _ WhirQromX WhirQromY => st.1 = s) ψ_co st‖)
        (Finset.mem_univ (s, D))
    rw [hzeroCo] at hle
    have hnorm0 : ‖ψ_co (s, D)‖ = 0 := by nlinarith [norm_nonneg (ψ_co (s, D))]
    exact hne (norm_eq_zero.mp hnorm0)
  have hUnion : measProb Forge ψ_co ≤
      measProb (fun st => WhirDbBadGen ctx st.2) ψ_co + measProb ErrRec ψ_co := by
    simp only [measProb, sqNorm, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun ⟨s, D⟩ _ => ?_
    by_cases hF : Forge (s, D)
    · by_cases hz : ψ_co (s, D) = 0
      · simp [proj, hz]
      · by_cases hE : ErrRec (s, D)
        · simp only [proj, hF, hE, ↓reduceIte]
          linarith [sq_nonneg ‖if WhirDbBadGen ctx D then ψ_co (s, D) else 0‖]
        · obtain ⟨H, hHne⟩ := hSupp s D hz
          obtain ⟨hTrX, hTrY⟩ := stdRun_ver_support_spec_gen ctx proofOf hAdvU ψ0 Q Nv s H hHne
          have hAllIn : AllQueriesInDb H D (whirVerCompGen ctx (proofOf (verSavedAdv s))) := by
            refine allQueriesInDb_of_verTrace ((queryBound_whirVerCompGen hctx _).mono hNv)
              (H := H) (D := D) (ans := trYFun whirY0 (verTrY s)) fun k hk x hq => ?_
            let kf : Fin Nv := ⟨k, hk⟩
            have htx : verTrX s kf = some x := (hTrX kf).trans hq
            have hty : verTrY s kf = H x := by
              have h1 := hTrY kf; rw [htx, Option.getD_some] at h1; exact h1
            have hDx : D x = some (H x) := by
              by_contra hneD
              exact hE ⟨trivial, kf, (x, verTrY s kf), by simp [verTranscript, htx], by rwa [hty]⟩
            exact ⟨by simp [trYFun, hk, kf, hty], hDx⟩
          have hBad : WhirDbBadGen ctx D := hRed s D ⟨H, hAllIn⟩ hF
          simp only [proj, hF, hBad, ↓reduceIte]
          linarith [sq_nonneg ‖if ErrRec (s, D) then ψ_co (s, D) else 0‖]
    · simp only [proj, hF, ↓reduceIte, norm_zero, zero_pow two_ne_zero]
      exact add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hDbBound : measProb (fun st => WhirDbBadGen ctx st.2) ψ_co ≤
      (61 / 64 : ℝ) * (((Q + Nv : ℕ) : ℝ) / (2 : ℝ) ^ 128) ^ 2 := by
    dsimp only [ψ_co, runVerifierInQromGen]
    rw [measProb_db_liftAdv hVerFin (WhirDbBadGen ctx)]
    exact whir_qrom_gen_db_bound_128_arith hctx (isUnitary_permOracleV whirOpY) coAlg (fun _ => rfl) hN
  have hRecBound : measProb ErrRec ψ_co ≤
      (1 / 64 : ℝ) * (((Q + Nv : ℕ) : ℝ) / (2 : ℝ) ^ 128) ^ 2 := by
    have h1 := zhandry_recording_error_bound hdecomp verTranscript hCons (fun _ => True)
    have hTrue : measProb (fun _ : StdState (VerState WhirQromX WhirQromY W_aux Nv) WhirQromX WhirQromY => True)
        φ_std = 1 := by
      rw [measProb, sqNorm]
      have : ∀ st, ‖proj (fun _ => True) φ_std st‖ ^ 2 = ‖φ_std st‖ ^ 2 := fun _ => by simp [proj]
      simp_rw [this]; exact hφ_unit
    rw [hTrue, mul_one] at h1
    have hNv1 : 1 ≤ Nv := le_trans (by unfold whirVerifierQueryBound; decide) hNv
    exact h1.trans (whir_recording_error_le hNv1)
  have hSum := add_le_add hDbBound hRecBound
  linarith [hUnion, hSum]


end Cryptix.CertiWHIR.Qrom

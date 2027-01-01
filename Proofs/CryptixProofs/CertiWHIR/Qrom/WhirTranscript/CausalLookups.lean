import CryptixProofs.CertiWHIR.Qrom.WhirTranscript.Core4RoundDefs

/-!
# Causal Preimage Lookup, Algebraic & Transcript-Alignment Helpers (4-Round)

Causal DB lookup constructors (`dbAbsorbInfo_of_noCol`, `dbPowInfo_of_noCol`,
`dbR1OfSt`..`dbR8Entry`, `dbInter*`, `dbR24`, `dbTermState`) and transcript-alignment helpers.
-/

namespace Cryptix.CertiWHIR.Qrom

open Polynomial Finset Cryptix.CertiFRI Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.P3
  Cryptix.CertiFRI.P3.V7 Cryptix.CertiFRI.P3.GoldilocksExt5 Cryptix.CertiFRI.Qrom
  Cryptix.CertiWHIR Cryptix.CertiWHIR.Multilinear Cryptix.CertiWHIR.WhirMCA
  Cryptix.CertiWHIR.Exec.Refines
open scoped BigOperators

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

end Cryptix.CertiWHIR.Qrom

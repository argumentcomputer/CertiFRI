import CryptixProofs.CertiWHIR.Exec.WhirVerSchedule.WhirPhase3g

/-!
# Complete WHIR Body & Parametric Schedule Soundness (`WhirBody`)

Composes all Phases `0..3g` into:
1. `packAirEnvelope` / `unpackAirEnvelope_packAirEnvelope` / `extractWhirRoot0_transparent` /
   `airSection_size_lt` (proving `4 + airBody.size < 2 ^ 32` directly from `verifyAirSectionTransparentWithSpec`).
2. `evalGluedWeight_append` & `evalGluedWeight_baseOods`: exact bridge between the FSM's unified
   `glued = baseOods ++ roundGlued` array and `verifyWhirCoreWith`'s separate `baseW` + `glued`.
3. `whir_roundLoop_spec` (`pcs.phase3b → pcs.phase3g + 58`): inductive multi-round composition of
   `phase3b_spec`, `phase3c_spec`, `phase3df_openAndMap_spec`, and `phase3g_round_spec`, matching
   `verifyWhirCoreWith`'s `for r in [0:p.numRounds]` loop bit-for-bit!
4. `whirBody_spec` (`pcs.phase3a → HaltAccept`): composes `phase3a_spec`, `whir_roundLoop_spec`,
   and `phase3g_tail_spec` into `verifyTransparentMultiWith blake2bWhirOracle sp.p zWhir targets whirBody = true`.
5. `direct_schedule_sound` (`verifyBoundHop3TransparentForProgWith` + `hop3VkDigest64`) and
   `bridged_schedule_sound` (`verifyBoundHop4TransparentForWhirVerWith` + `hop4aVkDigest64`)
   for any `ScheduleParamsValid sp`!
-/

set_option autoImplicit false

namespace Cryptix.CertiWHIR.Exec.WhirVerSchedule

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7 Cryptix.CertiWHIR
  Cryptix.CertiWHIR.Ext5Air Cryptix.CertiWHIR.Blake2b512Air Cryptix.CertiWHIR.Hop4Air
  Cryptix.CertiWHIR.Hop3Air Cryptix.CertiWHIR.Exec.Ext5AirSound

/-! ## 1. `extractWhirRoot0` and `airBody` Size Bound -/

/-- `extractWhirRoot0` on a transparent WHIR body starting with `root0` returns `some root0`. -/
theorem extractWhirRoot0_transparent (root0 : Digest64) (rest : ByteArray) :
    extractWhirRoot0 (WhirMode.transparent.headerPrefix ++ (pushDigest64 ByteArray.empty root0 ++ rest)) =
      some root0 := by
  have ⟨hinit, hfr, _⟩ := twoCursor_init_transparent (pushDigest64 ByteArray.empty root0 ++ rest) ByteArray.empty
  simp only [byteArray_append_empty] at hinit hfr
  obtain ⟨hrd, _⟩ := readFrontDigest64_of_hasFrontPrefix hfr
  unfold extractWhirRoot0
  rw [hinit, option_bind_some]; dsimp only
  rw [hrd, option_bind_some]

private theorem option_guard_eq_some {α : Type} {c : Bool} {k : PUnit → Option α} {v : α}
    (h : (if c = true then (failure >>= k) else k PUnit.unit) = some v) :
    c = false ∧ k PUnit.unit = some v := by
  cases c
  · exact ⟨rfl, h⟩
  · cases h

private theorem readFrontDigest64_front {c c' : TwoCursor} {d : Digest64}
    (h : c.readFrontDigest64 = some (c', d)) :
    c'.front = c.front + 64 ∧ c'.back = c.back := by
  unfold TwoCursor.readFrontDigest64 TwoCursor.readFrontBytes at h
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨c1, bs⟩, hrb, hof⟩
  split at hrb
  · simp only [Option.some.injEq, Prod.mk.injEq] at hrb
    rcases Option.bind_eq_some_iff.mp hof with ⟨d', _, hd'⟩
    simp only [Option.some.injEq, Prod.mk.injEq] at hd'
    rcases hrb with ⟨hc1, _⟩; rcases hd' with ⟨hc', _⟩; subst hc'; subst hc1; exact ⟨rfl, rfl⟩
  · cases hrb

private theorem readFrontExt5_front {c c' : TwoCursor} {x : GoldilocksExt5}
    (h : c.readFrontExt5 = some (c', x)) :
    c'.front = c.front + 40 ∧ c'.back = c.back := by
  unfold TwoCursor.readFrontExt5 at h
  split at h
  · rcases Option.bind_eq_some_iff.mp h with ⟨v, _, hv⟩
    simp only [Option.some.injEq, Prod.mk.injEq] at hv
    rcases hv with ⟨hc, _⟩; subst hc; exact ⟨rfl, rfl⟩
  · cases h

private theorem forIn_readFrontExt5_front {n : Nat} {c c' : TwoCursor} {acc acc' : Array GoldilocksExt5}
    (h : forIn (m := Option) [0:n] (c, acc)
      (fun _ st => do let (c1, v) ← st.1.readFrontExt5; pure (.yield (c1, st.2.push v))) = some (c', acc')) :
    c'.front = c.front + 40 * n ∧ c'.back = c.back := by
  have hgen : ∀ (k : Nat) (s0 : Nat) (c0 : TwoCursor) (a0 : Array GoldilocksExt5),
      forIn (m := Option) (List.range' s0 k 1) (c0, a0)
        (fun _ st => do let (c1, v) ← st.1.readFrontExt5; pure (.yield (c1, st.2.push v))) = some (c', acc') →
      c'.front = c0.front + 40 * k ∧ c'.back = c0.back := by
    intro k; induction k with
    | zero =>
      intro s0 c0 a0 h0; rw [List.range'_zero, List.forIn_nil] at h0
      simp only [pure, Option.some.injEq, Prod.mk.injEq] at h0
      rcases h0 with ⟨hc, _⟩; subst hc; exact ⟨by omega, rfl⟩
    | succ r ih =>
      intro s0 c0 a0 h0; rw [List.range'_succ, List.forIn_cons] at h0; dsimp only at h0
      cases hrd : c0.readFrontExt5 with
      | none => simp [hrd] at h0
      | some p =>
        rw [hrd, option_bind_some, option_pure_bind] at h0; dsimp only at h0
        have h1 := readFrontExt5_front hrd
        have h2 := ih (s0 + 1) p.1 (a0.push p.2) h0
        exact ⟨by omega, h2.2.trans h1.2⟩
  rw [forIn_stdRange_eq_range'] at h
  exact hgen n 0 c acc h

private theorem recvSumcheckPolyWith_front {H : WhirHashOracle} {deg : Nat}
    {claim : GoldilocksExt5} {c c' : TwoCursor} {ch ch' : V7Challenger} {α nextCl : GoldilocksExt5}
    (h : recvSumcheckPolyWith H deg claim c ch = some (c', ch', α, nextCl)) :
    c'.front ≤ c.front + 40 * (deg + 1) ∧ c'.back = c.back := by
  unfold recvSumcheckPolyWith at h
  by_cases hd : deg < 2
  · simp [hd] at h
  simp only [hd, ↓reduceIte] at h
  rcases Option.bind_eq_some_iff.mp h with ⟨stL, hfor, hrest⟩
  have hloop : ∀ (k s0 : Nat) (c0 : TwoCursor) (coeffs : Array GoldilocksExt5)
      (pay : ByteArray) (hi : GoldilocksExt5),
      forIn (m := Option) (List.range' s0 k 1) (c0, coeffs, pay, hi)
        (fun i st =>
          if (i != 1) = true then do
            let __x ← st.1.readFrontExt5
            if i ≥ 2 then
              pure (.yield (__x.1, st.2.1.set! i __x.2, GoldilocksExt5.pushBytes st.2.2.1 __x.2, st.2.2.2.add __x.2))
            else
              pure (.yield (__x.1, st.2.1.set! i __x.2, GoldilocksExt5.pushBytes st.2.2.1 __x.2, st.2.2.2))
          else pure (.yield (st.1, st.2.1, st.2.2.1, st.2.2.2))) = some stL →
      stL.1.front ≤ c0.front + 40 * k ∧ stL.1.back = c0.back := by
    intro k; induction k with
    | zero =>
      intro s0 c0 cf py hi h0; rw [List.range'_zero, List.forIn_nil] at h0
      simp only [pure, Option.some.injEq] at h0; subst h0; dsimp only; exact ⟨by omega, rfl⟩
    | succ r ih =>
      intro s0 c0 cf py hi h0; rw [List.range'_succ, List.forIn_cons] at h0; dsimp only at h0
      by_cases hne : (s0 != 1) = true
      · simp only [hne, ↓reduceIte] at h0
        cases hrd : c0.readFrontExt5 with
        | none => simp [hrd] at h0
        | some p =>
          rw [hrd, option_bind_some] at h0
          by_cases hge2 : s0 ≥ 2
          · simp only [hge2, ↓reduceIte, option_pure_bind] at h0
            have h1 := readFrontExt5_front hrd
            have h2 := ih (s0 + 1) p.1 _ _ _ h0
            exact ⟨by omega, h2.2.trans h1.2⟩
          · simp only [hge2, ↓reduceIte, option_pure_bind] at h0
            have h1 := readFrontExt5_front hrd
            have h2 := ih (s0 + 1) p.1 _ _ _ h0
            exact ⟨by omega, h2.2.trans h1.2⟩
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hne), option_pure_bind] at h0
        have h2 := ih (s0 + 1) c0 cf py hi h0
        exact ⟨by omega, h2.2⟩
  rw [forIn_stdRange_eq_range'] at hfor
  have hL := hloop (deg + 1) 0 c _ _ _ hfor
  rcases Option.bind_eq_some_iff.mp hrest with ⟨⟨t', α'⟩, _, hrest⟩
  simp only [Option.some.injEq, Prod.mk.injEq] at hrest
  rcases hrest with ⟨hc, _⟩; subst hc; exact hL

private theorem forIn_recvSumcheck_front_tc {H : WhirHashOracle} {deg n : Nat}
    {c c' : TwoCursor} {ch ch' : V7Challenger} {cl cl' : GoldilocksExt5} {zs zs' : Array GoldilocksExt5}
    (h : forIn (m := Option) [0:n] (ch, cl, c, zs)
      (fun _ st => do
        let __x ← recvSumcheckPolyWith H deg st.2.1 st.2.2.1 st.1
        pure (.yield (__x.2.1, __x.2.2.2, __x.1, st.2.2.2.push __x.2.2.1))) = some (ch', cl', c', zs')) :
    c'.front ≤ c.front + 40 * (deg + 1) * n ∧ c'.back = c.back := by
  have hgen : ∀ (k s0 : Nat) (ch0 : V7Challenger) (cl0 : GoldilocksExt5) (c0 : TwoCursor) (z0 : Array GoldilocksExt5),
      forIn (m := Option) (List.range' s0 k 1) (ch0, cl0, c0, z0)
        (fun _ st => do
          let __x ← recvSumcheckPolyWith H deg st.2.1 st.2.2.1 st.1
          pure (.yield (__x.2.1, __x.2.2.2, __x.1, st.2.2.2.push __x.2.2.1))) = some (ch', cl', c', zs') →
      c'.front ≤ c0.front + 40 * (deg + 1) * k ∧ c'.back = c0.back := by
    intro k; induction k with
    | zero =>
      intro s0 ch0 cl0 c0 z0 h0; rw [List.range'_zero, List.forIn_nil] at h0
      simp only [pure, Option.some.injEq, Prod.mk.injEq] at h0
      rcases h0 with ⟨_, _, hc, _⟩; subst hc; exact ⟨by omega, rfl⟩
    | succ r ih =>
      intro s0 ch0 cl0 c0 z0 h0; rw [List.range'_succ, List.forIn_cons] at h0; dsimp only at h0
      rcases Option.bind_eq_some_iff.mp h0 with ⟨stepRes, hstep, h0⟩
      rcases Option.bind_eq_some_iff.mp hstep with ⟨p, hsc, hp⟩
      simp only [pure, Option.some.injEq] at hp; subst hp; dsimp only at h0
      have h1 := recvSumcheckPolyWith_front hsc
      have h2 := ih (s0 + 1) p.2.1 p.2.2.2 p.1 (z0.push p.2.2.1) h0
      exact ⟨by have : 40 * (deg + 1) * (r + 1) = 40 * (deg + 1) + 40 * (deg + 1) * r := by ring
                omega, h2.2.trans h1.2⟩
  rw [forIn_stdRange_eq_range'] at h
  exact hgen n 0 ch cl c zs h

private theorem forIn_recvSumcheck_front_tcz {H : WhirHashOracle} {deg n : Nat}
    {c c' : TwoCursor} {ch ch' : V7Challenger} {cl cl' : GoldilocksExt5} {zs zs' : Array GoldilocksExt5}
    (h : forIn (m := Option) [0:n] (ch, c, cl, zs)
      (fun _ st => do
        let __x ← recvSumcheckPolyWith H deg st.2.2.1 st.2.1 st.1
        pure (.yield (__x.2.1, __x.1, __x.2.2.2, st.2.2.2.push __x.2.2.1))) = some (ch', c', cl', zs')) :
    c'.front ≤ c.front + 40 * (deg + 1) * n ∧ c'.back = c.back := by
  have hgen : ∀ (k s0 : Nat) (ch0 : V7Challenger) (c0 : TwoCursor) (cl0 : GoldilocksExt5) (z0 : Array GoldilocksExt5),
      forIn (m := Option) (List.range' s0 k 1) (ch0, c0, cl0, z0)
        (fun _ st => do
          let __x ← recvSumcheckPolyWith H deg st.2.2.1 st.2.1 st.1
          pure (.yield (__x.2.1, __x.1, __x.2.2.2, st.2.2.2.push __x.2.2.1))) = some (ch', c', cl', zs') →
      c'.front ≤ c0.front + 40 * (deg + 1) * k ∧ c'.back = c0.back := by
    intro k; induction k with
    | zero =>
      intro s0 ch0 c0 cl0 z0 h0; rw [List.range'_zero, List.forIn_nil] at h0
      simp only [pure, Option.some.injEq, Prod.mk.injEq] at h0
      rcases h0 with ⟨_, hc, _, _⟩; subst hc; exact ⟨by omega, rfl⟩
    | succ r ih =>
      intro s0 ch0 c0 cl0 z0 h0; rw [List.range'_succ, List.forIn_cons] at h0; dsimp only at h0
      rcases Option.bind_eq_some_iff.mp h0 with ⟨stepRes, hstep, h0⟩
      rcases Option.bind_eq_some_iff.mp hstep with ⟨p, hsc, hp⟩
      simp only [pure, Option.some.injEq] at hp; subst hp; dsimp only at h0
      have h1 := recvSumcheckPolyWith_front hsc
      have h2 := ih (s0 + 1) p.2.1 p.1 p.2.2.2 (z0.push p.2.2.1) h0
      exact ⟨by have : 40 * (deg + 1) * (r + 1) = 40 * (deg + 1) + 40 * (deg + 1) * r := by ring
                omega, h2.2.trans h1.2⟩
  rw [forIn_stdRange_eq_range'] at h
  exact hgen n 0 ch c cl zs h

private theorem forIn_recvSumcheck_front {H : WhirHashOracle} {deg n : Nat}
    {c c' : TwoCursor} {ch ch' : V7Challenger} {cl cl' : GoldilocksExt5} {zs zs' : Array GoldilocksExt5}
    (h : forIn (m := Option) [0:n] (c, ch, cl, zs)
      (fun _ st => do
        let (c1, t1, α, ncl) ← recvSumcheckPolyWith H deg st.2.2.1 st.1 st.2.1
        pure (.yield (c1, t1, ncl, st.2.2.2.push α))) = some (c', ch', cl', zs')) :
    c'.front ≤ c.front + 40 * (deg + 1) * n ∧ c'.back = c.back := by
  have hgen : ∀ (k s0 : Nat) (c0 : TwoCursor) (ch0 : V7Challenger) (cl0 : GoldilocksExt5) (z0 : Array GoldilocksExt5),
      forIn (m := Option) (List.range' s0 k 1) (c0, ch0, cl0, z0)
        (fun _ st => do
          let (c1, t1, α, ncl) ← recvSumcheckPolyWith H deg st.2.2.1 st.1 st.2.1
          pure (.yield (c1, t1, ncl, st.2.2.2.push α))) = some (c', ch', cl', zs') →
      c'.front ≤ c0.front + 40 * (deg + 1) * k ∧ c'.back = c0.back := by
    intro k; induction k with
    | zero =>
      intro s0 c0 ch0 cl0 z0 h0; rw [List.range'_zero, List.forIn_nil] at h0
      simp only [pure, Option.some.injEq, Prod.mk.injEq] at h0
      rcases h0 with ⟨hc, _⟩; subst hc; exact ⟨by omega, rfl⟩
    | succ r ih =>
      intro s0 c0 ch0 cl0 z0 h0; rw [List.range'_succ, List.forIn_cons] at h0; dsimp only at h0
      cases hsc : recvSumcheckPolyWith H deg cl0 c0 ch0 with
      | none => simp [hsc] at h0
      | some p =>
        rw [hsc, option_bind_some, option_pure_bind] at h0; dsimp only at h0
        have h1 := recvSumcheckPolyWith_front hsc
        have h2 := ih (s0 + 1) p.1 p.2.1 p.2.2.2 (z0.push p.2.2.1) h0
        exact ⟨by have : 40 * (deg + 1) * (r + 1) = 40 * (deg + 1) + 40 * (deg + 1) * r := by ring
                  omega, h2.2.trans h1.2⟩
  rw [forIn_stdRange_eq_range'] at h
  exact hgen n 0 c ch cl zs h

private theorem verifyGkr_front {H : WhirHashOracle} {lGkr : Nat} {pubRat : GoldilocksExt5}
    {c c' : TwoCursor} {ch ch' : V7Challenger} {rLu : Array GoldilocksExt5} {vN vD : GoldilocksExt5}
    (hl : 7 ≤ lGkr ∧ lGkr ≤ 30)
    (h : verifyGkrLogupTransparentWith H lGkr pubRat c ch = some (c', ch', rLu, vN, vD)) :
    c'.front ≤ c.front + 40 + 30 * (40 * 6 * 30 + 320) ∧ c'.back = c.back := by
  unfold verifyGkrLogupTransparentWith at h
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨c0, den0⟩, hrd0, hrest⟩
  have hf0 := readFrontExt5_front hrd0
  by_cases h0 : den0 == GoldilocksExt5.zero
  · simp [h0] at hrest
  simp only [h0, Bool.false_eq_true, ↓reduceIte] at hrest
  have hgkrSpec := gkrLayerSchedule_spec (lGkr := lGkr) (by omega)
  have hls : ∀ (ls : List GkrLayerSpec) (c1 : TwoCursor) (ch1 : V7Challenger)
      (r1 : Array GoldilocksExt5) (vn1 vd1 : GoldilocksExt5),
      (∀ sp ∈ ls, sp.bitDepth ≤ 30 ∧ sp.deg ≤ 5) →
      forIn (m := Option) ls (c1, ch1, r1, vn1, vd1) (fun spec __s => do
        let __x ← sampleChallengeExt5With H __s.2.1
        let __s_1 ← forIn (m := Option) [0:spec.bitDepth]
          (__s.1, __x.1, __s.2.2.2.1.add (__x.2.mul __s.2.2.2.2), Array.mkEmpty spec.bitDepth)
          (fun _ __s' => do
            let __x' ← recvSumcheckPolyWith H spec.deg __s'.2.2.1 __s'.1 __s'.2.1
            pure (.yield (__x'.1, __x'.2.1, __x'.2.2.2, __s'.2.2.2.push __x'.2.2.1)))
        let eqV ← if (spec.bitDepth == 0) = true then some GoldilocksExt5.one else eqEval __s.2.2.1 __s_1.2.2.2
        if (spec.arity == 1) = true then do
          let pQ ← forIn (m := Option) [0:4] (__s_1.1, Array.mkEmpty 4)
            (fun _ st' => do let r ← st'.1.readFrontExt5; pure (.yield (r.1, st'.2.push r.2)))
          if (eqV.mul (gate2Ary pQ.2[0]! pQ.2[1]! pQ.2[2]! pQ.2[3]! __x.2) != __s_1.2.2.1) = true then
            do
              failure
              let rB ← sampleChallengeExt5With H (observeExt5SliceWith H __s_1.2.1 pQ.2)
              pure (.yield (pQ.1, rB.1, #[rB.2] ++ __s_1.2.2.2,
                foldPair rB.2 pQ.2[0]! pQ.2[1]!, foldPair rB.2 pQ.2[2]! pQ.2[3]!))
          else do
            let rB ← sampleChallengeExt5With H (observeExt5SliceWith H __s_1.2.1 pQ.2)
            pure (.yield (pQ.1, rB.1, #[rB.2] ++ __s_1.2.2.2,
              foldPair rB.2 pQ.2[0]! pQ.2[1]!, foldPair rB.2 pQ.2[2]! pQ.2[3]!))
        else do
          let pO ← forIn (m := Option) [0:8] (__s_1.1, Array.mkEmpty 8)
            (fun _ st' => do let r ← st'.1.readFrontExt5; pure (.yield (r.1, st'.2.push r.2)))
          if (eqV.mul (gate4Ary pO.2[0]! pO.2[1]! pO.2[2]! pO.2[3]! pO.2[4]! pO.2[5]! pO.2[6]! pO.2[7]! __x.2) != __s_1.2.2.1) = true then
            do
              failure
              let rB0 ← sampleChallengeExt5With H (observeExt5SliceWith H __s_1.2.1 pO.2)
              let rB1 ← sampleChallengeExt5With H rB0.1
              pure (.yield (pO.1, rB1.1, #[rB0.2, rB1.2] ++ __s_1.2.2.2,
                foldQuad pO.2[0]! pO.2[1]! pO.2[2]! pO.2[3]! rB0.2 rB1.2,
                foldQuad pO.2[4]! pO.2[5]! pO.2[6]! pO.2[7]! rB0.2 rB1.2))
          else do
            let rB0 ← sampleChallengeExt5With H (observeExt5SliceWith H __s_1.2.1 pO.2)
            let rB1 ← sampleChallengeExt5With H rB0.1
            pure (.yield (pO.1, rB1.1, #[rB0.2, rB1.2] ++ __s_1.2.2.2,
              foldQuad pO.2[0]! pO.2[1]! pO.2[2]! pO.2[3]! rB0.2 rB1.2,
              foldQuad pO.2[4]! pO.2[5]! pO.2[6]! pO.2[7]! rB0.2 rB1.2))) = some (c', ch', rLu, vN, vD) →
      c'.front ≤ c1.front + ls.length * (40 * 6 * 30 + 320) ∧ c'.back = c1.back := by
    intro ls; induction ls with
    | nil =>
      intro c1 ch1 r1 vn1 vd1 _ hnil
      rw [List.forIn_nil] at hnil; simp only [pure, Option.some.injEq, Prod.mk.injEq] at hnil
      rcases hnil with ⟨hc, _⟩; subst hc; exact ⟨by omega, rfl⟩
    | cons sp rest ih =>
      intro c1 ch1 r1 vn1 vd1 hbd hcons
      have ⟨hbdD, hbdDeg⟩ := hbd sp List.mem_cons_self
      rw [List.forIn_cons] at hcons; dsimp only at hcons
      rcases Option.bind_eq_some_iff.mp hcons with ⟨stepRes, hstep, hcont⟩
      rcases Option.bind_eq_some_iff.mp hstep with ⟨⟨t1, lam⟩, _, hstep⟩
      rcases Option.bind_eq_some_iff.mp hstep with ⟨⟨c2, t2, cl1, uL⟩, hsc, hstep⟩
      have hscF := forIn_recvSumcheck_front hsc
      have hscLe : 40 * (sp.deg + 1) * sp.bitDepth ≤ 40 * 6 * 30 := by
        have h1 : sp.deg + 1 ≤ 6 := by omega
        exact Nat.mul_le_mul (Nat.mul_le_mul_left 40 h1) hbdD
      have hArity : ∀ (eqV : GoldilocksExt5),
          (if (sp.arity == 1) = true then do
            let pQ ← forIn (m := Option) [0:4] (c2, Array.mkEmpty 4)
              (fun _ st' => do let r ← st'.1.readFrontExt5; pure (.yield (r.1, st'.2.push r.2)))
            if (eqV.mul (gate2Ary pQ.2[0]! pQ.2[1]! pQ.2[2]! pQ.2[3]! lam) != cl1) = true then
              do
                failure
                let rB ← sampleChallengeExt5With H (observeExt5SliceWith H t2 pQ.2)
                pure (.yield (pQ.1, rB.1, #[rB.2] ++ uL,
                  foldPair rB.2 pQ.2[0]! pQ.2[1]!, foldPair rB.2 pQ.2[2]! pQ.2[3]!))
            else do
              let rB ← sampleChallengeExt5With H (observeExt5SliceWith H t2 pQ.2)
              pure (.yield (pQ.1, rB.1, #[rB.2] ++ uL,
                foldPair rB.2 pQ.2[0]! pQ.2[1]!, foldPair rB.2 pQ.2[2]! pQ.2[3]!))
          else do
            let pO ← forIn (m := Option) [0:8] (c2, Array.mkEmpty 8)
              (fun _ st' => do let r ← st'.1.readFrontExt5; pure (.yield (r.1, st'.2.push r.2)))
            if (eqV.mul (gate4Ary pO.2[0]! pO.2[1]! pO.2[2]! pO.2[3]! pO.2[4]! pO.2[5]! pO.2[6]! pO.2[7]! lam) != cl1) = true then
              do
                failure
                let rB0 ← sampleChallengeExt5With H (observeExt5SliceWith H t2 pO.2)
                let rB1 ← sampleChallengeExt5With H rB0.1
                pure (.yield (pO.1, rB1.1, #[rB0.2, rB1.2] ++ uL,
                  foldQuad pO.2[0]! pO.2[1]! pO.2[2]! pO.2[3]! rB0.2 rB1.2,
                  foldQuad pO.2[4]! pO.2[5]! pO.2[6]! pO.2[7]! rB0.2 rB1.2))
            else do
              let rB0 ← sampleChallengeExt5With H (observeExt5SliceWith H t2 pO.2)
              let rB1 ← sampleChallengeExt5With H rB0.1
              pure (.yield (pO.1, rB1.1, #[rB0.2, rB1.2] ++ uL,
                foldQuad pO.2[0]! pO.2[1]! pO.2[2]! pO.2[3]! rB0.2 rB1.2,
                foldQuad pO.2[4]! pO.2[5]! pO.2[6]! pO.2[7]! rB0.2 rB1.2))) = some stepRes →
          c'.front ≤ c1.front + (sp :: rest).length * (40 * 6 * 30 + 320) ∧ c'.back = c1.back := by
        intro eqV hst2
        by_cases ha1 : (sp.arity == 1) = true
        · simp only [ha1, ↓reduceIte] at hst2
          rcases Option.bind_eq_some_iff.mp hst2 with ⟨⟨c3, quad⟩, hq, hst2⟩
          have hqF := forIn_readFrontExt5_front hq
          rcases option_guard_eq_some hst2 with ⟨_, hst2⟩
          rcases Option.bind_eq_some_iff.mp hst2 with ⟨⟨t4, b0⟩, _, hst2⟩
          simp only [pure, Option.some.injEq] at hst2; subst hst2; dsimp only at hcont
          have hrest := ih c3 t4 _ _ _ (fun x hx => hbd x (List.mem_cons_of_mem _ hx)) hcont
          exact ⟨by simp only [List.length_cons]; omega, hrest.2.trans (hqF.2.trans hscF.2)⟩
        · simp only [ha1, Bool.false_eq_true, ↓reduceIte] at hst2
          rcases Option.bind_eq_some_iff.mp hst2 with ⟨⟨c3, oct⟩, ho, hst2⟩
          have hoF := forIn_readFrontExt5_front ho
          rcases option_guard_eq_some hst2 with ⟨_, hst2⟩
          rcases Option.bind_eq_some_iff.mp hst2 with ⟨⟨t4, b0⟩, _, hst2⟩
          rcases Option.bind_eq_some_iff.mp hst2 with ⟨⟨t5, b1⟩, _, hst2⟩
          simp only [pure, Option.some.injEq] at hst2; subst hst2; dsimp only at hcont
          have hrest := ih c3 t5 _ _ _ (fun x hx => hbd x (List.mem_cons_of_mem _ hx)) hcont
          exact ⟨by simp only [List.length_cons]; omega, hrest.2.trans (hoF.2.trans hscF.2)⟩
      by_cases hbd0 : (sp.bitDepth == 0) = true
      · simp only [hbd0, ↓reduceIte] at hstep
        rcases Option.bind_eq_some_iff.mp hstep with ⟨eqV, _, hst2⟩
        exact hArity eqV hst2
      · simp only [hbd0, Bool.false_eq_true, ↓reduceIte] at hstep
        rcases Option.bind_eq_some_iff.mp hstep with ⟨eqV, _, hst2⟩
        exact hArity eqV hst2
  rcases Option.bind_eq_some_iff.mp hrest with ⟨⟨cE, chE, rE, vnE, vdE⟩, hforG, hEnd⟩
  simp only [Option.some.injEq, Prod.mk.injEq] at hEnd
  rcases hEnd with ⟨rfl, rfl, rfl, rfl, rfl⟩
  rw [← Array.forIn_toList] at hforG
  have hbitLe : ∀ i (hi : i < (gkrLayerSchedule lGkr).size),
      (gkrLayerSchedule lGkr)[i].bitDepth ≤ lGkr := by
    have hstep : ∀ (d : Nat) (hd : d < (gkrLayerSchedule lGkr).size),
        (gkrLayerSchedule lGkr)[(gkrLayerSchedule lGkr).size - 1 - d].bitDepth +
        (gkrLayerSchedule lGkr)[(gkrLayerSchedule lGkr).size - 1 - d].arity ≤ lGkr := by
      intro d; induction d with
      | zero =>
        intro _; simp only [Nat.sub_zero]; exact le_of_eq hgkrSpec.2.2.2.2.2
      | succ k ih =>
        intro hk
        have hlt : (gkrLayerSchedule lGkr).size - 1 - (k + 1) + 1 < (gkrLayerSchedule lGkr).size := by omega
        have heq := hgkrSpec.2.2.2.2.1 _ hlt
        have hprev := ih (by omega)
        have hsub : (gkrLayerSchedule lGkr).size - 1 - (k + 1) + 1 = (gkrLayerSchedule lGkr).size - 1 - k := by omega
        simp only [hsub] at heq; omega
    intro i hi
    have h := hstep ((gkrLayerSchedule lGkr).size - 1 - i) (by omega)
    have hsub : (gkrLayerSchedule lGkr).size - 1 - ((gkrLayerSchedule lGkr).size - 1 - i) = i := by omega
    simp only [hsub] at h; omega
  have hmemBd : ∀ sp ∈ (gkrLayerSchedule lGkr).toList, sp.bitDepth ≤ 30 ∧ sp.deg ≤ 5 := by
    intro sp hmem
    rw [Array.mem_toList_iff] at hmem
    obtain ⟨i, hi, rfl⟩ := Array.getElem_of_mem hmem
    have hsp := hgkrSpec.2.2.2.1 i hi
    have hbl := hbitLe i hi
    rcases hsp with ⟨_, hdeg, _, _⟩ | ⟨_, hdeg⟩ <;> exact ⟨by omega, by omega⟩
  have hres := hls (gkrLayerSchedule lGkr).toList c0 _ _ _ _ hmemBd hforG
  have hlenLe : (gkrLayerSchedule lGkr).toList.length ≤ 30 := by
    rw [Array.length_toList]; have := hgkrSpec.1; omega
  have hmul : (gkrLayerSchedule lGkr).toList.length * (40 * 6 * 30 + 320) ≤ 30 * (40 * 6 * 30 + 320) :=
    Nat.mul_le_mul_right _ hlenLe
  exact ⟨by omega, hres.2.trans hf0.2⟩

/-- Any transparent `airBody` accepted by `verifyAirSectionTransparentWithSpec` for `5 ≤ m ≤ 28`
has `4 + airBody.size < 2 ^ 32` (so its `u32` envelope length never overflows!). -/
theorem airSection_size_lt {H : WhirHashOracle}
    {evalAir : Array GoldilocksExt5 → MacroRow GoldilocksExt5 → ShiftIn GoldilocksExt5 →
      GoldilocksExt5 → GoldilocksExt5}
    {evalLeaves : GoldilocksExt5 → GoldilocksExt5 → Array GoldilocksExt5 → Array GoldilocksExt5 →
      MacroRow GoldilocksExt5 → ShiftIn GoldilocksExt5 → Option (GoldilocksExt5 × GoldilocksExt5)}
    {p : WhirParams} {pubIoBytes : ByteArray} {signedPubEntries : Array SignedPubEntry}
    {airBody : ByteArray} {out : OuterAirTransparentResult}
    (hmIn : 5 ≤ p.logNumRows ∧ p.logNumRows ≤ 28)
    (h : verifyAirSectionTransparentWithSpec H evalAir evalLeaves p pubIoBytes signedPubEntries
      (WhirMode.transparent.headerPrefix ++ airBody) = some out) :
    4 + airBody.size < 2 ^ 32 := by
  unfold verifyAirSectionTransparentWithSpec at h
  rcases option_guard_eq_some h with ⟨_, h⟩
  have ⟨hinit, _, _⟩ := twoCursor_init_transparent airBody ByteArray.empty
  simp only [byteArray_append_empty] at hinit
  rw [hinit, option_bind_some] at h; dsimp only at h
  rcases option_guard_eq_some h with ⟨_, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨c1, root0⟩, hrd1, h⟩
  have hf1 := readFrontDigest64_front hrd1; dsimp only at hf1
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨_, _⟩, _, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨_, _⟩, _, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨_, _, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨c2, _, _, _, _⟩, hgkr, h⟩
  have hf2 := verifyGkr_front (by omega) hgkr
  rcases option_guard_eq_some h with ⟨_, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨_, _, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨_, _⟩, _, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨_, _⟩, _, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨_, _⟩, _, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨_, _, c3, _⟩, hsc1, h⟩
  have hf3 := forIn_recvSumcheck_front_tc hsc1
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨c4, _⟩, hrd120, h⟩
  have hf4 := forIn_readFrontExt5_front hrd120
  rcases Option.bind_eq_some_iff.mp h with ⟨_, _, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨_, _, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨_, _, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨_, _, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨_, _⟩, _, h⟩
  rcases option_guard_eq_some h with ⟨_, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨_, _⟩, _, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨_, _⟩, _, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨_, _⟩, _, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨_, _⟩, _, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨_, _⟩, _, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨_, _⟩, _, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨_, _⟩, _, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨_, c5, _, _⟩, hsc2, h⟩
  have hf5 := forIn_recvSumcheck_front_tcz hsc2
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨c6, _⟩, hrd20, h⟩
  have hf6 := forIn_readFrontExt5_front hrd20
  rcases option_guard_eq_some h with ⟨hfin, _⟩
  dsimp only at hf1 hf2 hf3 hf4 hf5 hf6
  have hfinT : c6.finish = true := by
    cases hf : c6.finish
    · rw [hf] at hfin; cases hfin
    · rfl
  unfold TwoCursor.finish at hfinT
  have hfb : c6.front = c6.back := beq_iff_eq.mp hfinT
  have hback : c6.back = 4 + airBody.size := by
    rw [hf6.2, hf5.2, hf4.2, hf3.2, hf2.2, hf1.2, ByteArray.size_append]; rfl
  have hmHiLe : p.logNumRows - 2 ≤ 28 := by omega
  have hsc1Le : 40 * (5 + 1) * (p.logNumRows - 2) ≤ 40 * 6 * 28 := Nat.mul_le_mul_left _ hmHiLe
  have hsc2Le : 40 * (2 + 1) * p.logNumRows ≤ 40 * 3 * 28 := Nat.mul_le_mul_left _ hmIn.2
  omega

/-! ## 2. `evalGluedWeight` Composition & `verifyWhirCoreWith` Loop Helpers -/

/-- Evaluating the 2 base OOD claims at `foldStart = 0` equals the closed-form base weight. -/
theorem evalGluedWeight_baseOods (fullPoint : Array GoldilocksExt5)
    (combRand p0 p1 eqW : GoldilocksExt5) :
    let g0 : Array GluedClaim :=
      #[{ foldStart := 0, scalar := combRand, point := p0 },
        { foldStart := 0, scalar := combRand.mul combRand, point := p1 }]
    evalGluedWeight fullPoint g0 eqW =
      some ((eqW.add (combRand.mul (univariateWeightEval p0 fullPoint))).add
        ((combRand.mul combRand).mul (univariateWeightEval p1 fullPoint))) := by
  intro g0
  unfold evalGluedWeight; dsimp only
  rw [← Array.forIn_toList]
  have htl : g0.toList = [{ foldStart := 0, scalar := combRand, point := p0 },
    { foldStart := 0, scalar := combRand.mul combRand, point := p1 }] := rfl
  rw [htl]
  simp only [List.forIn_cons, List.forIn_nil, Nat.not_lt_zero, ↓reduceIte, option_pure_bind,
    array_extract_zero_size]

/-- `Option` `forIn` base-weight loop in `verifyWhirCoreWith` for 2 base OODs. -/
private theorem forIn_option_baseW (fullPoint : Array GoldilocksExt5)
    (combRand p0 p1 v0 v1 eqW : GoldilocksExt5) :
    let oods : Array (GoldilocksExt5 × GoldilocksExt5) := #[(p0, v0), (p1, v1)]
    let combPows := powersExt5 combRand (oods.size + 1)
    forIn (m := Option) [0:oods.size] eqW
      (fun i b =>
        let (oodPt, _) := oods[i]!
        let wOod := univariateWeightEval oodPt fullPoint
        pure (.yield (b.add (combPows[1 + i]!.mul wOod)))) =
      some ((eqW.add (combRand.mul (univariateWeightEval p0 fullPoint))).add
        ((combRand.mul combRand).mul (univariateWeightEval p1 fullPoint))) := by
  intro oods combPows
  have hcp : combPows = #[GoldilocksExt5.one, combRand, combRand.mul combRand] := powersExt5_three combRand
  rw [hcp, forIn_stdRange_eq_range', show List.range' 0 oods.size 1 = [0, 1] from rfl]
  simp [List.forIn_cons, List.forIn_nil, oods]

/-- `Option` `forIn` batched-target loop in `verifyTransparentMultiWith` (`[0:20]`). -/
private theorem forIn_option_batchedTarget (batchGamma : GoldilocksExt5)
    (targets : Array GoldilocksExt5) (htgtSz : targets.size = 20) :
    forIn (m := Option) [0:20] GoldilocksExt5.zero
      (fun c acc => pure (.yield (acc.add ((powersExt5 batchGamma 20)[c]!.mul targets[c]!)))) =
      some (whirBatchedTarget batchGamma targets) := by
  rw [forIn_stdRange_eq_range', List.forIn_pure_yield_eq_foldl]
  apply congrArg some
  unfold whirBatchedTarget; dsimp only
  rw [htgtSz, Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_pure_yield_eq_foldl]
  simp [Std.Legacy.Range.size]

/-- `Option` `forIn` `claim0` loop in `verifyTransparentMultiWith` for 2 base OODs. -/
private theorem forIn_option_claim0_baseOods (batchedTarget combRand p0 p1 v0 v1 : GoldilocksExt5) :
    let oods : Array (GoldilocksExt5 × GoldilocksExt5) := #[(p0, v0), (p1, v1)]
    let combPows := powersExt5 combRand (oods.size + 1)
    forIn (m := Option) [0:oods.size] batchedTarget
      (fun i cl => pure (.yield (cl.add (combPows[1 + i]!.mul (oods[i]!).2)))) =
      some ((batchedTarget.add (combRand.mul v0)).add ((combRand.mul combRand).mul v1)) := by
  intro oods combPows
  have hcp : combPows = #[GoldilocksExt5.one, combRand, combRand.mul combRand] := powersExt5_three combRand
  rw [hcp, forIn_stdRange_eq_range', show List.range' 0 oods.size 1 = [0, 1] from rfl]
  simp [List.forIn_cons, List.forIn_nil, oods]

/-- `Array.forIn` equality check for the final round's `evalUnivariateHorner` assertions. -/
private theorem forIn_finalHorner_ok {residual : Array GoldilocksExt5}
    {fqs : Array (GoldilocksExt5 × GoldilocksExt5)}
    (hok : ∀ i (hi : i < fqs.size), (fqs[i]'hi).2 = evalUnivariateHorner residual (fqs[i]'hi).1) :
    forIn (m := Option) fqs PUnit.unit (fun (pt, fv) _ =>
      if fv != evalUnivariateHorner residual pt then failure else pure (.yield PUnit.unit)) =
      some PUnit.unit := by
  rw [← Array.forIn_toList]
  have hgen : ∀ (ls : List (GoldilocksExt5 × GoldilocksExt5)),
      (∀ x ∈ ls, x.2 = evalUnivariateHorner residual x.1) →
      forIn (m := Option) ls PUnit.unit (fun (pt, fv) _ =>
        if fv != evalUnivariateHorner residual pt then failure else pure (.yield PUnit.unit)) =
        some PUnit.unit := by
    intro ls; induction ls with
    | nil => intro _; rfl
    | cons x tl ih =>
      intro hall; rw [List.forIn_cons]
      have hx := hall x List.mem_cons_self
      simp only [hx, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      exact ih (fun y hy => hall y (List.mem_cons_of_mem _ hy))
  exact hgen fqs.toList (fun x hx => by
    rw [Array.mem_toList_iff] at hx
    obtain ⟨i, hi, rfl⟩ := Array.getElem_of_mem hx
    exact hok i hi)

/-- `forIn [0:qCount]` for gluing `foldedQueries` in a non-final round matches `phase3g_round_spec`. -/
private theorem forIn_glueQueries_eq {qCount foldStart : Nat}
    {spows : Array GoldilocksExt5} {fqs : Array (GoldilocksExt5 × GoldilocksExt5)}
    {cl0 : GoldilocksExt5} {gl0 : Array GluedClaim}
    (hfqSz : fqs.size = qCount) :
    forIn (m := Option) [0:qCount] (cl0, gl0) (fun j st =>
      let (pt, fv) := fqs[j]!
      let sc := spows[1 + 2 + j]!
      pure (.yield (st.1.add (sc.mul fv),
        st.2.push { foldStart := foldStart, scalar := sc, point := pt }))) =
      some ((List.range' 0 qCount).foldl
              (fun a j => a.add ((spows[3 + j]!).mul (fqs[j]!).2)) cl0,
            gl0 ++ Array.ofFn (n := qCount) fun j =>
              { foldStart := foldStart, scalar := spows[3 + j.val]!, point := (fqs[j.val]'(by omega)).1 }) := by
  have hgen : ∀ (rem : Nat) (hrem : rem ≤ qCount) (clA : GoldilocksExt5) (glA : Array GluedClaim),
      forIn (m := Option) (List.range' (qCount - rem) rem 1) (clA, glA) (fun j st =>
        let (pt, fv) := fqs[j]!
        let sc := spows[1 + 2 + j]!
        pure (.yield (st.1.add (sc.mul fv),
          st.2.push { foldStart := foldStart, scalar := sc, point := pt }))) =
        some ((List.range' (qCount - rem) rem).foldl
                (fun a j => a.add ((spows[3 + j]!).mul (fqs[j]!).2)) clA,
              glA ++ Array.ofFn (n := rem) fun j =>
                { foldStart := foldStart, scalar := spows[3 + (qCount - rem + j.val)]!,
                  point := (fqs[qCount - rem + j.val]'(by omega)).1 }) := by
    intro rem; induction rem with
    | zero =>
      intro _ clA glA
      rw [List.range'_zero, List.forIn_nil]; simp
    | succ r ih =>
      intro hrle clA glA
      set idx := qCount - (r + 1)
      rw [List.range'_succ, List.forIn_cons, List.foldl_cons]
      simp only [option_pure_bind]
      have hnxt : idx + 1 = qCount - r := by omega
      rw [hnxt]
      have hih := ih (by omega)
        (clA.add ((spows[3 + idx]!).mul (fqs[idx]!).2))
        (glA.push { foldStart := foldStart, scalar := spows[3 + idx]!, point := (fqs[idx]!).1 })
      rw [hih]; congr 1; apply Prod.ext
      · rfl
      · apply Array.ext
        · simp [Array.size_append, Array.size_push, Array.size_ofFn]; omega
        · intro k hk1 hk2
          by_cases hk0 : k < glA.size
          · rw [Array.getElem_append_left (by simp [Array.size_push]; omega),
              Array.getElem_push_lt hk0, Array.getElem_append_left hk0]
          · by_cases hkeq : k = glA.size
            · subst hkeq
              rw [Array.getElem_append_left (by simp [Array.size_push]),
                Array.getElem_push_eq, Array.getElem_append_right (le_refl _)]
              simp [getElem!_pos fqs idx (by omega), idx]
            · rw [Array.getElem_append_right (by simp [Array.size_push]; omega),
                Array.getElem_append_right (by omega), Array.getElem_ofFn, Array.getElem_ofFn]
              simp only [Array.size_push, show qCount - r + (k - (glA.size + 1)) = idx + (k - glA.size) by omega]; rfl
  rw [forIn_stdRange_eq_range']
  have h0 := hgen qCount (le_refl _) cl0 gl0
  simp only [Nat.sub_self, Nat.zero_add] at h0
  exact h0

/-- `forIn [0:qCount]` folding `queries` and `payloads` in `verifyWhirCoreWith` (`zookRhoOpt = none`). -/
private theorem forIn_foldQueries_eq {r ll qCount : Nat} {batchGamma : GoldilocksExt5}
    {roundAlphas : Array GoldilocksExt5} {qs : Array Nat} {payloads : Array ByteArray}
    {fqs : Array (GoldilocksExt5 × GoldilocksExt5)}
    (hqSz : qs.size = qCount) (hpSz : payloads.size = qCount) (hfqSz : fqs.size = qCount)
    (hstep : ∀ i (hi : i < qCount),
      ∃ (combinedVals : Array GoldilocksExt5) (xLeaf foldedPtBase : Goldilocks) (foldedVal : GoldilocksExt5),
        (if r == 0 then
          ∃ cols, decodeBaseColsLeaf (payloads[i]'(by omega)) 20 8 = some cols ∧
            combineBaseColsLeaf cols batchGamma 8 = some combinedVals
         else decodeExt5Leaf (payloads[i]'(by omega)) 8 = some combinedVals) ∧
        cosetLeafPoint (ll + 3) ll (qs[i]'(by omega)) = some xLeaf ∧
        foldCosetLeaf combinedVals xLeaf roundAlphas = some (foldedVal, foldedPtBase) ∧
        fqs[i]'(by omega) = (GoldilocksExt5.embed foldedPtBase, foldedVal)) :
    forIn (m := Option) [0:qCount] (Array.mkEmpty qCount) (fun i acc => do
      let qIdx := qs[i]!
      let payload := payloads[i]!
      let combinedVals ←
        if r == 0 then
          let cols ← decodeBaseColsLeaf payload 20 8
          let witnessCols := cols.extract 0 20
          combineBaseColsLeaf witnessCols batchGamma 8
        else decodeExt5Leaf payload 8
      let xLeaf ← cosetLeafPoint (ll + 3) ll qIdx
      let (foldedVal, foldedPtBase) ← foldCosetLeaf combinedVals xLeaf roundAlphas
      pure (.yield (acc.push (GoldilocksExt5.embed foldedPtBase, foldedVal)))) =
      some fqs := by
  have hgen : ∀ (rem : Nat) (hrem : rem ≤ qCount) (acc : Array (GoldilocksExt5 × GoldilocksExt5))
      (haSz : acc.size = qCount - rem),
      (∀ i (hi : i < qCount - rem), acc[i]'(by omega) = fqs[i]'(by omega)) →
      forIn (m := Option) (List.range' (qCount - rem) rem 1) acc (fun i acc => do
        let qIdx := qs[i]!
        let payload := payloads[i]!
        let combinedVals ←
          if r == 0 then
            let cols ← decodeBaseColsLeaf payload 20 8
            let witnessCols := cols.extract 0 20
            combineBaseColsLeaf witnessCols batchGamma 8
          else decodeExt5Leaf payload 8
        let xLeaf ← cosetLeafPoint (ll + 3) ll qIdx
        let (foldedVal, foldedPtBase) ← foldCosetLeaf combinedVals xLeaf roundAlphas
        pure (.yield (acc.push (GoldilocksExt5.embed foldedPtBase, foldedVal)))) = some fqs := by
    intro rem; induction rem with
    | zero =>
      intro _ acc haSz haEq
      rw [List.range'_zero, List.forIn_nil]
      congr 1; apply Array.ext
      · rw [haSz, hfqSz]; omega
      · intro i hi _; exact haEq i (by omega)
    | succ k ih =>
      intro hkle acc haSz haEq
      set idx := qCount - (k + 1)
      obtain ⟨cVals, xLeaf, ptBase, fv, hcomb, hcos, hfold, hfq⟩ := hstep idx (by omega)
      rw [List.range'_succ, List.forIn_cons]; dsimp only
      rw [getElem!_pos qs idx (by omega), getElem!_pos payloads idx (by omega)]
      by_cases hr0 : (r == 0) = true
      · simp only [hr0, ↓reduceIte] at hcomb ⊢
        rcases hcomb with ⟨cols, hdec, hcb⟩
        have hcolsSz : cols.size = 20 := by
          unfold decodeBaseColsLeaf at hdec
          by_cases hsz : ((payloads[idx]'(by omega)).size != 20 * 8 * 8) = true
          · simp [hsz] at hdec
          simp only [hsz, Bool.false_eq_true, ↓reduceIte] at hdec
          rcases Option.bind_eq_some_iff.mp hdec with ⟨stF, hfor, hres⟩
          simp only [Option.some.injEq] at hres; subst hres
          have hszFor : ∀ (m s0 : Nat) (a0 : Array (Array Goldilocks)) (o0 : Nat),
              forIn (m := Option) (List.range' s0 m 1) (a0, o0) (fun _ st => do
                let (off', col) ← forIn (m := Option) [0:8] (st.2, Array.mkEmpty 8) (fun _ st' =>
                  match Goldilocks.ofCanonical? (TwoCursor.getU64LE (payloads[idx]'(by omega)) st'.1) with
                  | some x => pure (.yield (st'.1 + 8, st'.2.push x))
                  | none => do failure; pure (.yield (st'.1, st'.2)))
                pure (.yield (st.1.push col, off'))) = some stF →
              stF.1.size = a0.size + m := by
            intro m; induction m with
            | zero =>
              intro s0 a0 o0 h0; rw [List.range'_zero, List.forIn_nil] at h0
              simp only [pure, Option.some.injEq] at h0; subst h0; simp
            | succ m' ihm =>
              intro s0 a0 o0 h0; rw [List.range'_succ, List.forIn_cons] at h0; dsimp only at h0
              rcases Option.bind_eq_some_iff.mp h0 with ⟨p, hp, h0⟩
              rcases Option.bind_eq_some_iff.mp hp with ⟨q, _, hq⟩
              simp only [pure, Option.some.injEq] at hq; subst hq; dsimp only at h0
              have h1 := ihm (s0 + 1) (a0.push q.2) q.1 h0
              rw [Array.size_push] at h1; omega
          rw [forIn_stdRange_eq_range'] at hfor
          have := hszFor 20 0 (Array.mkEmpty 20) 0 hfor; simpa using this
        rw [hdec, option_bind_some, show cols.extract 0 20 = cols from by rw [← hcolsSz]; exact array_extract_zero_size cols,
          hcb, option_bind_some, hcos, option_bind_some, hfold, option_bind_some, option_pure_bind]
        rw [show idx + 1 = qCount - k by omega]
        simp only [hr0, ↓reduceIte] at ih
        exact ih (by omega) (acc.push (GoldilocksExt5.embed ptBase, fv))
          (by rw [Array.size_push, haSz]; omega) (fun i hi => by
            by_cases heq : i = idx
            · subst heq; simp only [Array.getElem_push, haSz, Nat.lt_irrefl, ↓reduceDIte, hfq]
            · rw [Array.getElem_push_lt (by omega)]; exact haEq i (by omega))
      · simp only [hr0, Bool.false_eq_true, ↓reduceIte] at hcomb ⊢
        rw [hcomb, option_bind_some, hcos, option_bind_some, hfold, option_bind_some, option_pure_bind]
        rw [show idx + 1 = qCount - k by omega]
        simp only [hr0, Bool.false_eq_true, ↓reduceIte] at ih
        exact ih (by omega) (acc.push (GoldilocksExt5.embed ptBase, fv))
          (by rw [Array.size_push, haSz]; omega) (fun i hi => by
            by_cases heq : i = idx
            · subst heq; simp only [Array.getElem_push, haSz, Nat.lt_irrefl, ↓reduceDIte, hfq]
            · rw [Array.getElem_push_lt (by omega)]; exact haEq i (by omega))
  rw [forIn_stdRange_eq_range']
  have h0 := hgen qCount (le_refl _) (Array.mkEmpty qCount) (by simp) (fun _ hi => by omega)
  simp only [Nat.sub_self] at h0
  exact h0

/-! ## 3. Valid Parameter Bundle (`ScheduleParamsValid`) & Multi-Round WHIR Loop -/

/-- Decidable arithmetic/shape conditions on `sp : ScheduleParams` satisfied by every production
`WhirVerTables` configuration (`prodSpDirect` & `prodSpBridged`). -/
structure ScheduleParamsValid (sp : ScheduleParams) : Prop where
  hmode      : sp.p.mode = .transparent
  hshape     : sp.p.shapeValid = true
  hcols      : sp.p.numCols = 20
  hfold      : sp.p.foldingFactor = 3
  hoodN      : sp.oodN = 2
  hmIn       : 5 ≤ sp.p.logNumRows ∧ sp.p.logNumRows ≤ 28
  hseed4     : sp.p.encodeSeedHeader.size % 4 = 0
  hseedLe    : sp.p.encodeSeedHeader.size ≤ 152
  hvkLen     : sp.vkPrefixLen ≤ 160
  hb2Start   : sp.b2StartH + 26 * 2 ^ 24 < 2 ^ 60
  hnumRounds : 0 < sp.numRounds ∧ sp.numRounds ≤ 8
  hflnPos    : 0 < sp.fln
  hmInEq     : sp.tailStart + sp.fln = sp.mIn
  hresLe     : 2 ^ sp.fln ≤ H4MemLayout.maxResidual
  hqpow      : 0 < sp.qpow ∧ sp.qpow ≤ 32
  hndMem     : sp.memSize ≤ sp.L.nodes + 4096
  hndLt      : sp.L.nodes + 4096 < Goldilocks.order
  hqueries   : ∀ r < sp.numRounds, ∃ q, sp.p.queries[r]? = some q ∧ 0 < q ∧ q ≤ sp.L.maxQueries
  hleaves    : ∀ r < sp.numRounds, sp.p.roundLeaves r ≤ 29 ∧ sp.p.roundDomain r = sp.p.roundLeaves r + 3
  hgluedBd   : 2 + (List.range' 0 (sp.numRounds - 1)).foldl
    (fun acc r => acc + 2 + (sp.p.queries[r]?.getD 0)) 0 ≤ H4MemLayout.maxGlued

/-- Prefix-sum monotonicity for glued claim count across rounds. -/
private theorem gluedPrefix_step (p : WhirParams) {n r q : Nat}
    (_hr : r < n) (hq : p.queries[r]? = some q) :
    (List.range' 0 (r + 1)).foldl (fun acc j => acc + 2 + (p.queries[j]?.getD 0)) 0 =
      (List.range' 0 r).foldl (fun acc j => acc + 2 + (p.queries[j]?.getD 0)) 0 + 2 + q := by
  have hrg : List.range' 0 (r + 1) = List.range' 0 r ++ [r] := by
    rw [← List.range'_append_1, Nat.zero_add]; rfl
  rw [hrg, List.foldl_append, List.foldl_cons, List.foldl_nil, hq]; rfl

private theorem gluedPrefix_le (p : WhirParams) :
    ∀ {a b : Nat}, a ≤ b →
      (List.range' 0 a).foldl (fun acc j => acc + 2 + (p.queries[j]?.getD 0)) 0 ≤
      (List.range' 0 b).foldl (fun acc j => acc + 2 + (p.queries[j]?.getD 0)) 0 := by
  intro a b hab
  induction hab with
  | refl => exact le_refl _
  | @step m _ ih =>
    have hrg : List.range' 0 (m + 1) = List.range' 0 m ++ [m] := by
      rw [← List.range'_append_1, Nat.zero_add]; rfl
    rw [hrg, List.foldl_append, List.foldl_cons, List.foldl_nil]
    omega

section WhirBodyFsm

variable {table : Array PhaseEntry} {pubIo : PubIoMap} {memSize : Nat} {tape : FsmTape}

/-- Exact round-loop state matching `verifyWhirCoreWith`'s `for r in [0:p.numRounds]` tuple
`(cur, ch, claim, currentRoot, allFolds, glued, residual)`. -/
abbrev WhirCoreLoopState :=
  TwoCursor × V7Challenger × GoldilocksExt5 × Digest64 ×
    Array GoldilocksExt5 × Array GluedClaim × Array GoldilocksExt5

/-- Exact single-round step body of `verifyWhirCoreWith` for transparent mode (`zookRhoOpt = none`,
`k = 3`, `saltBytes = 0`, `leafDom = .whirLeaf`, `oodSamples = 2`, `numCols = 20`). -/
def whirCoreRoundStep (p : WhirParams) (batchGamma : GoldilocksExt5)
    (r : Nat) (st : WhirCoreLoopState) : Option (ForInStep WhirCoreLoopState) := do
  let (cur, ch, claim, currentRoot, allFolds, glued, residual) := st
  let qCount ← p.queries[r]?
  let logDom := p.roundDomain r
  let logLeaves := p.roundLeaves r
  let (c1, t1, claim1, roundAlphas) ← runSumcheckRoundsWith blake2bWhirOracle cur ch claim 3
  let allFolds1 := allFolds ++ roundAlphas
  let isFinal := r + 1 == p.numRounds
  let (cur2, ch2, nextRoot, nextOod, residual1) ←
    if isFinal then do
      let resLen := 2 ^ p.logFinalPolyLen
      let (c2, resVals, resBytes) ← forIn (m := Option) [0:resLen]
        (c1, Array.mkEmpty resLen, ByteArray.empty)
        (fun _ st' => do
          let (c', coeff) ← st'.1.readFrontExt5
          pure (.yield (c', st'.2.1.push coeff, coeff.pushBytes st'.2.2)))
      pure (c2, observeTaggedWith blake2bWhirOracle t1 .whirSumcheck resBytes,
        currentRoot, #[], resVals)
    else do
      let (c2, nr) ← c1.readFrontDigest64
      let t2 := t1.observeDigest64 nr
      let (c3, t3, oods) ← readOodSamplesWith blake2bWhirOracle c2 t2 2
      pure (c3, t3, nr, oods, residual)
  let (c4, t4) ← checkRoundPowWith blake2bWhirOracle cur2 ch2 p.queryPowBits
  let (t5, queries) ← sampleQueryIndicesWith blake2bWhirOracle t4 logLeaves qCount
  let payloadBytes := if r == 0 then 20 * 8 * 8 else 8 * 40
  let (c5, payloads) ←
    readAndVerifyPrunedOpeningWith blake2bWhirOracle c4 currentRoot logLeaves queries payloadBytes
      0 .whirLeaf
  let foldedQueries ← forIn (m := Option) [0:queries.size] (Array.mkEmpty queries.size)
    (fun i acc => do
      let qIdx := queries[i]!
      let payload := payloads[i]!
      let combinedVals ←
        if r == 0 then
          let cols ← decodeBaseColsLeaf payload 20 8
          combineBaseColsLeaf (cols.extract 0 20) batchGamma 8
        else decodeExt5Leaf payload 8
      let xLeaf ← cosetLeafPoint logDom logLeaves qIdx
      let (foldedVal, foldedPtBase) ← foldCosetLeaf combinedVals xLeaf roundAlphas
      pure (.yield (acc.push (GoldilocksExt5.embed foldedPtBase, foldedVal))))
  if isFinal then do
    forIn (m := Option) foldedQueries PUnit.unit (fun (pt, fv) _ =>
      if fv != evalUnivariateHorner residual1 pt then failure else pure (.yield PUnit.unit))
    pure (.yield (c5, t5, claim1, currentRoot, allFolds1, glued, residual1))
  else do
    let (t6, shiftRand) ← sampleChallengeExt5With blake2bWhirOracle t5
    let totalClaims := nextOod.size + foldedQueries.size
    let shiftPows := powersExt5 shiftRand (totalClaims + 1)
    let foldStart := allFolds1.size
    let (clA, glA) ← forIn (m := Option) [0:nextOod.size] (claim1, glued)
      (fun i st' =>
        let (oodPt, oodVal) := nextOod[i]!
        let sc := shiftPows[1 + i]!
        pure (.yield (st'.1.add (sc.mul oodVal),
          st'.2.push { foldStart := foldStart, scalar := sc, point := oodPt })))
    let (clB, glB) ← forIn (m := Option) [0:foldedQueries.size] (clA, glA)
      (fun j st' =>
        let (pt, fv) := foldedQueries[j]!
        let sc := shiftPows[1 + nextOod.size + j]!
        pure (.yield (st'.1.add (sc.mul fv),
          st'.2.push { foldStart := foldStart, scalar := sc, point := pt })))
    pure (.yield (c5, t6, clB, nextRoot, allFolds1, glB, residual1))

/-- **Single-Round WHIR Step (`pcs.phase3b + 1 → pcs.phase3b + 1`):**
Executes one complete WHIR folding round `r < sp.numRounds` (`phase3b` → `phase3c` → `phase3d..3f` → `phase3g`),
hoisted out of `whir_roundLoop_spec` to keep per-theorem heartbeats low. -/
private theorem whir_roundStep {sp : ScheduleParams} {pcs : SubPc} {r fL : Nat}
    {chL : V7Challenger} {pendL : ChPend} {clL batchGamma : GoldilocksExt5} {rootL : Digest64}
    {zWhir afL resL : Array GoldilocksExt5} {gluedBase glRL : Array GluedClaim} {sL : FsmState}
    (hs : ScheduleSlices table sp pcs)
    (hpcs : pcs = SubPc.ofOffset sp.off)
    (hv : ScheduleParamsValid sp)
    (hmemEq : memSize = sp.memSize)
    (hnoAlias : NoLeafAlias table pubIo memSize tape sp.L pcs)
    (hrLt : r < sp.numRounds)
    (hzSz : zWhir.size = sp.mIn)
    (hglBaseSz : gluedBase.size = 2)
    (hafSz : afL.size = 3 * r)
    (hglRSz : glRL.size = (List.range' 0 r).foldl (fun acc j => acc + 2 + (sp.p.queries[j]?.getD 0)) 0)
    (hfsL : ∀ i (hi : i < (gluedBase ++ glRL).size), ((gluedBase ++ glRL)[i]'hi).foldStart < sp.mIn)
    (hstL : sL.st = pcs.phase3b + 1)
    (hfL : CoreFrame sp sL) (hchL : ChMemInv chL pendL sL)
    (htagL : LeafTagLtRound sp.L sL.mem r)
    (hrCurL : sL.mem H4MemLayout.rCur = GoldilocksExt5.embed (Goldilocks.ofNat r))
    (hrootL : MemHasDigestW8 sL.mem H4MemLayout.curRootW rootL)
    (hzL : MemHasExt5Array sL.mem H4MemLayout.zWhir zWhir)
    (hbgL : sL.mem H4MemLayout.batchGamma = batchGamma)
    (hclL : sL.mem H4MemLayout.claim = clL)
    (hallLenL : (sL.mem H4MemLayout.allAlphasLen).c0 = Goldilocks.ofNat (3 * r))
    (hafL : MemHasExt5Array sL.mem H4MemLayout.allAlphas afL)
    (hglL : GluedMem sL.mem (gluedBase ++ glRL))
    (hrL : runWhirVerFsmFuel table pubIo memSize tape fL sL = some true) :
    ∃ (fr1 openBs : ByteArray) (chN : V7Challenger) (pendN : ChPend)
      (clN : GoldilocksExt5) (rootN : Digest64) (rAlphas resVals : Array GoldilocksExt5)
      (glRN : Array GluedClaim) (fG : Nat) (sG : FsmState),
      rAlphas.size = 3 ∧
      (r + 1 = sp.numRounds → resVals.size = 2 ^ sp.fln ∧ MemHasExt5Array sG.mem H4MemLayout.residual resVals) ∧
      glRN.size = (List.range' 0 (if r + 1 = sp.numRounds then sp.numRounds - 1 else r + 1)).foldl
        (fun acc j => acc + 2 + (sp.p.queries[j]?.getD 0)) 0 ∧
      (∀ i (hi : i < (gluedBase ++ glRN).size), ((gluedBase ++ glRN)[i]'hi).foldStart < sp.mIn) ∧
      fG < fL ∧ sL.step < sG.step ∧ sG.st = pcs.phase3b + 1 ∧
      (ChStuckOnTape tape ∨
        ∀ (cur : TwoCursor) (frRest bkPre : ByteArray),
          cur.front + (fr1 ++ frRest).size + (bkPre ++ openBs).size ≤ cur.back →
          HasFrontPrefix cur (fr1 ++ frRest) →
          HasBackSuffix cur (bkPre ++ openBs) →
          whirCoreRoundStep sp.p batchGamma r
            (cur, pendL.apply chL, clL, rootL, afL, glRL, resL) =
            some (.yield ({ cur with front := cur.front + fr1.size, back := cur.back - openBs.size },
              pendN.apply chN, clN, rootN, afL ++ rAlphas, glRN,
              if r + 1 == sp.numRounds then resVals else resL)) ∧
          HasFrontPrefix { cur with front := cur.front + fr1.size, back := cur.back - openBs.size } frRest ∧
          HasBackSuffix { cur with front := cur.front + fr1.size, back := cur.back - openBs.size } bkPre) ∧
      CoreFrame sp sG ∧ ChMemInv chN pendN sG ∧ LeafTagLtRound sp.L sG.mem (r + 1) ∧
      sG.mem H4MemLayout.rCur = GoldilocksExt5.embed (Goldilocks.ofNat (r + 1)) ∧
      MemHasDigestW8 sG.mem H4MemLayout.curRootW rootN ∧
      MemHasExt5Array sG.mem H4MemLayout.zWhir zWhir ∧
      sG.mem H4MemLayout.batchGamma = batchGamma ∧
      sG.mem H4MemLayout.claim = clN ∧
      (sG.mem H4MemLayout.allAlphasLen).c0 = Goldilocks.ofNat (3 * (r + 1)) ∧
      MemHasExt5Array sG.mem H4MemLayout.allAlphas (afL ++ rAlphas) ∧
      GluedMem sG.mem (gluedBase ++ glRN) ∧
      runWhirVerFsmFuel table pubIo memSize tape fG sG = some true := by
  have hnrEq : sp.numRounds = sp.p.numRounds := rfl
  have hmInEq' : sp.mIn = sp.p.logNumRows := rfl
  have hresLenEq : sp.resLen = 2 ^ sp.fln := rfl
  have hres2956 : H4MemLayout.residual = 2956 := by decide
  have hmaxRes512 : H4MemLayout.maxResidual = 512 := by decide
  have hq3468 : H4MemLayout.queries = 3468 := by decide
  have hglC1804 : H4MemLayout.gluedCoeff = 1804 := by decide
  have hglSEnd : H4MemLayout.gluedStart + H4MemLayout.maxGlued = 2956 := by decide
  have hz808 : H4MemLayout.zWhir = 808 := by decide
  have haa860 : H4MemLayout.allAlphas = 860 := by decide
  have hcb908 : H4MemLayout.cosetBuf = 908 := by decide
  have hlv924 : H4MemLayout.leafVals = 924 := by decide
  have hqLt : H4MemLayout.queries + sp.L.maxQueries < Goldilocks.order := by
    have := hv.hndLt; unfold H4MemLayout.nodes H4MemLayout.leafY H4MemLayout.leafFv H4MemLayout.leafTag
      H4MemLayout.roundFvs H4MemLayout.roundYs at this; omega
  have hndMem : memSize ≤ sp.L.nodes + 4096 := by rw [hmemEq]; exact hv.hndMem
  obtain ⟨qCount, hqOpt, hqPos, hqLe⟩ := hv.hqueries r hrLt
  obtain ⟨hllLe, hdomEq⟩ := hv.hleaves r hrLt
  set ll := sp.p.roundLeaves r
  -- 1. Phase 3b (`pcs.phase3b + 1 → pcs.phase3c`):
  obtain ⟨bBs, ch1, ch2, pend2, cl1, rAlphas, nextRoot, ood0, ood1, resVals, fB, sB,
    hrASz, hfB, hstepB, hstB, hfinMemB, h3bSpec, hrQ_B, hrLl_B, hrTwo_B, hrRem_B, hrFs_B,
    hallLen_B, hrAMem_B, hafMem_B, hcl_B, hch_B, hf_B, hkpB, hrB⟩ :=
    phase3b_spec hs hpcs hrLt hv.hnumRounds.2 hv.hfold hv.hoodN hv.hresLe hqOpt hafSz
      hstL hfL hchL (by rw [hrCurL]; rfl) hallLenL hafL hclL hrL
  -- 2. Phase 3c (`pcs.phase3c → pcs.phase3d`):
  obtain ⟨nonce, chPow, chQ, pendQ, ws, quots, fC, sC, hwsSz, hqsSz, hfC, hstepC, hstC,
    hpowSpec, hwordsSpec, hqMem_C, hch_C, hf_C, hkpC, hrC⟩ :=
    phase3c_spec hs hpcs hv.hqpow.1 hv.hqpow.2 hqLe hqLt (by omega)
      hstB hf_B hch_B hrQ_B hrTwo_B (by rw [hrRem_B]; rfl) hrB
  -- Preserve needed RAM slots across Phase 3b + Phase 3c:
  have hkpBC : ∀ a, ChUnchanged a → a ≠ H4MemLayout.raL0 → a ≠ H4MemLayout.raL1 → a ≠ H4MemLayout.raL2 →
      a ≠ H4MemLayout.arg0 → a ≠ H4MemLayout.arg1 → a ≠ H4MemLayout.arg2 → a ≠ H4MemLayout.ret0 →
      a ≠ H4MemLayout.tmpSt → a ≠ H4MemLayout.claim → a ≠ H4MemLayout.i0 → a ≠ H4MemLayout.i1 →
      a ≠ H4MemLayout.allAlphasLen → a ≠ H4MemLayout.t0 → a ≠ H4MemLayout.t1 → a ≠ H4MemLayout.t2 →
      a ≠ H4MemLayout.t5 → a ≠ H4MemLayout.t6 → a ≠ H4MemLayout.t7 →
      a ≠ H4MemLayout.subI0 → a ≠ H4MemLayout.subI2 →
      a ≠ H4MemLayout.subT0 → a ≠ H4MemLayout.subT1 → a ≠ H4MemLayout.subT2 →
      ¬(H4MemLayout.nextRootW ≤ a ∧ a < H4MemLayout.nextRootW + 8) →
      ¬(H4MemLayout.tmpDigW ≤ a ∧ a < H4MemLayout.tmpDigW + 8) →
      ¬(H4MemLayout.scCoeffs ≤ a ∧ a < H4MemLayout.scCoeffs + 6) →
      ¬(H4MemLayout.rCurQ ≤ a ∧ a < H4MemLayout.rCurFs + 1) →
      ¬(H4MemLayout.allAlphas ≤ a ∧ a < H4MemLayout.allAlphas + 32) →
      ¬(H4MemLayout.roundAlphas ≤ a ∧ a < H4MemLayout.roundAlphas + 8) →
      ¬(H4MemLayout.oodPts ≤ a ∧ a < H4MemLayout.oodPts + 2) →
      ¬(H4MemLayout.oodVals ≤ a ∧ a < H4MemLayout.oodVals + 2) →
      ¬(H4MemLayout.residual ≤ a ∧ a < H4MemLayout.residual + H4MemLayout.maxResidual) →
      ¬(H4MemLayout.queries ≤ a ∧ a < H4MemLayout.queries + qCount) →
      sC.mem a = sL.mem a := fun a hch' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 => by
    rw [hkpC a ⟨hch', h1, h2, h3, h4, h5, h7, h8, h13, h14, h15, h10, h11, h19, h20, h21, h22, h23, h25, h33⟩,
      hkpB a ⟨hch', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h12, h16, h17, h18, h19, h20, h21, h22, h23, h24, h26, h27, h28, h29, h30, h31, h32⟩]
  have hkpC_B : ∀ a, ChUnchanged a → a ≠ H4MemLayout.raL0 → a ≠ H4MemLayout.raL1 → a ≠ H4MemLayout.raL2 →
      a ≠ H4MemLayout.arg0 → a ≠ H4MemLayout.arg1 → a ≠ H4MemLayout.ret0 → a ≠ H4MemLayout.tmpSt →
      a ≠ H4MemLayout.t0 → a ≠ H4MemLayout.t1 → a ≠ H4MemLayout.t2 → a ≠ H4MemLayout.i0 → a ≠ H4MemLayout.i1 →
      a ≠ H4MemLayout.subI0 → a ≠ H4MemLayout.subI2 →
      a ≠ H4MemLayout.subT0 → a ≠ H4MemLayout.subT1 → a ≠ H4MemLayout.subT2 →
      ¬(H4MemLayout.tmpDigW ≤ a ∧ a < H4MemLayout.tmpDigW + 8) →
      ¬(H4MemLayout.queries ≤ a ∧ a < H4MemLayout.queries + qCount) →
      sC.mem a = sB.mem a := fun a hch' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 =>
    hkpC a ⟨hch', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩
  have hkpBC_hi : ∀ a, 616 ≤ a →
      ¬(H4MemLayout.allAlphas ≤ a ∧ a < H4MemLayout.allAlphas + 32) →
      ¬(H4MemLayout.roundAlphas ≤ a ∧ a < H4MemLayout.roundAlphas + 8) →
      ¬(H4MemLayout.oodPts ≤ a ∧ a < H4MemLayout.oodPts + 2) →
      ¬(H4MemLayout.oodVals ≤ a ∧ a < H4MemLayout.oodVals + 2) →
      ¬(H4MemLayout.residual ≤ a ∧ a < H4MemLayout.residual + H4MemLayout.maxResidual) →
      ¬(H4MemLayout.queries ≤ a ∧ a < H4MemLayout.queries + qCount) →
      sC.mem a = sL.mem a := fun a hlo h1 h2 h3 h4 h5 h6 =>
    hkpBC a (chUnchanged_ge_616 hlo)
      (by unfold H4MemLayout.raL0; omega) (by unfold H4MemLayout.raL1; omega) (by unfold H4MemLayout.raL2; omega)
      (by unfold H4MemLayout.arg0; omega) (by unfold H4MemLayout.arg1; omega) (by unfold H4MemLayout.arg2; omega)
      (by unfold H4MemLayout.ret0; omega) (by unfold H4MemLayout.tmpSt; omega) (by unfold H4MemLayout.claim; omega)
      (by unfold H4MemLayout.i0; omega) (by unfold H4MemLayout.i1; omega) (by unfold H4MemLayout.allAlphasLen; omega)
      (by unfold H4MemLayout.t0; omega) (by unfold H4MemLayout.t1; omega) (by unfold H4MemLayout.t2; omega)
      (by unfold H4MemLayout.t5; omega) (by unfold H4MemLayout.t6; omega) (by unfold H4MemLayout.t7; omega)
      (by unfold H4MemLayout.subI0; omega) (by unfold H4MemLayout.subI2; omega)
      (by unfold H4MemLayout.subT0; omega) (by unfold H4MemLayout.subT1; omega) (by unfold H4MemLayout.subT2; omega)
      (by unfold H4MemLayout.nextRootW; omega) (by unfold H4MemLayout.tmpDigW; omega)
      (by unfold H4MemLayout.scCoeffs; omega) (by unfold H4MemLayout.rCurQ H4MemLayout.rCurFs; omega)
      h1 h2 h3 h4 h5 h6
  have htagC : LeafTagLtRound sp.L sC.mem r := fun u hu => by
    have hltGe : H4MemLayout.queries + sp.L.maxQueries ≤ sp.L.leafTag + u := by
      unfold H4MemLayout.leafTag H4MemLayout.roundFvs H4MemLayout.roundYs; omega
    rw [hkpBC_hi (sp.L.leafTag + u) (by omega)
      (by omega) (by unfold H4MemLayout.roundAlphas; omega)
      (by unfold H4MemLayout.oodPts; omega) (by unfold H4MemLayout.oodVals; omega)
      (by omega) (by omega)]
    exact htagL u hu
  have hrCurC : sC.mem H4MemLayout.rCur = GoldilocksExt5.embed (Goldilocks.ofNat r) := by
    rw [hkpBC _ (chUnchanged_580_599 (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by unfold H4MemLayout.rCur H4MemLayout.nextRootW; omega)
      (by unfold H4MemLayout.rCur H4MemLayout.tmpDigW; omega) (by unfold H4MemLayout.rCur H4MemLayout.scCoeffs; omega)
      (by unfold H4MemLayout.rCur H4MemLayout.rCurQ H4MemLayout.rCurFs; omega)
      (by unfold H4MemLayout.rCur; omega) (by unfold H4MemLayout.rCur H4MemLayout.roundAlphas; omega)
      (by unfold H4MemLayout.rCur H4MemLayout.oodPts; omega) (by unfold H4MemLayout.rCur H4MemLayout.oodVals; omega)
      (by unfold H4MemLayout.rCur; omega) (by unfold H4MemLayout.rCur; omega), hrCurL]
  have hrootC : MemHasDigestW8 sC.mem H4MemLayout.curRootW rootL := fun j hj => by
    rw [hkpBC _ (chUnchanged_432_455 (by unfold H4MemLayout.curRootW; omega) (by unfold H4MemLayout.curRootW; omega))
      (by unfold H4MemLayout.curRootW H4MemLayout.raL0; omega) (by unfold H4MemLayout.curRootW H4MemLayout.raL1; omega)
      (by unfold H4MemLayout.curRootW H4MemLayout.raL2; omega) (by unfold H4MemLayout.curRootW H4MemLayout.arg0; omega)
      (by unfold H4MemLayout.curRootW H4MemLayout.arg1; omega) (by unfold H4MemLayout.curRootW H4MemLayout.arg2; omega)
      (by unfold H4MemLayout.curRootW H4MemLayout.ret0; omega) (by unfold H4MemLayout.curRootW H4MemLayout.tmpSt; omega)
      (by unfold H4MemLayout.curRootW H4MemLayout.claim; omega) (by unfold H4MemLayout.curRootW H4MemLayout.i0; omega)
      (by unfold H4MemLayout.curRootW H4MemLayout.i1; omega) (by unfold H4MemLayout.curRootW H4MemLayout.allAlphasLen; omega)
      (by unfold H4MemLayout.curRootW H4MemLayout.t0; omega) (by unfold H4MemLayout.curRootW H4MemLayout.t1; omega)
      (by unfold H4MemLayout.curRootW H4MemLayout.t2; omega) (by unfold H4MemLayout.curRootW H4MemLayout.t5; omega)
      (by unfold H4MemLayout.curRootW H4MemLayout.t6; omega) (by unfold H4MemLayout.curRootW H4MemLayout.t7; omega)
      (by unfold H4MemLayout.curRootW H4MemLayout.subI0; omega) (by unfold H4MemLayout.curRootW H4MemLayout.subI2; omega)
      (by unfold H4MemLayout.curRootW H4MemLayout.subT0; omega) (by unfold H4MemLayout.curRootW H4MemLayout.subT1; omega)
      (by unfold H4MemLayout.curRootW H4MemLayout.subT2; omega) (by unfold H4MemLayout.curRootW H4MemLayout.nextRootW; omega)
      (by unfold H4MemLayout.curRootW H4MemLayout.tmpDigW; omega) (by unfold H4MemLayout.curRootW H4MemLayout.scCoeffs; omega)
      (by unfold H4MemLayout.curRootW H4MemLayout.rCurQ H4MemLayout.rCurFs; omega)
      (by unfold H4MemLayout.curRootW; omega) (by unfold H4MemLayout.curRootW H4MemLayout.roundAlphas; omega)
      (by unfold H4MemLayout.curRootW H4MemLayout.oodPts; omega) (by unfold H4MemLayout.curRootW H4MemLayout.oodVals; omega)
      (by unfold H4MemLayout.curRootW; omega) (by unfold H4MemLayout.curRootW; omega), hrootL j hj]
  have hbgC : sC.mem H4MemLayout.batchGamma = batchGamma := by
    rw [hkpBC _ (chUnchanged_488_572 (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by unfold H4MemLayout.batchGamma H4MemLayout.nextRootW; omega)
      (by unfold H4MemLayout.batchGamma H4MemLayout.tmpDigW; omega) (by unfold H4MemLayout.batchGamma H4MemLayout.scCoeffs; omega)
      (by unfold H4MemLayout.batchGamma H4MemLayout.rCurQ H4MemLayout.rCurFs; omega)
      (by unfold H4MemLayout.batchGamma; omega) (by unfold H4MemLayout.batchGamma H4MemLayout.roundAlphas; omega)
      (by unfold H4MemLayout.batchGamma H4MemLayout.oodPts; omega) (by unfold H4MemLayout.batchGamma H4MemLayout.oodVals; omega)
      (by unfold H4MemLayout.batchGamma; omega) (by unfold H4MemLayout.batchGamma; omega), hbgL]
  have hrQC : sC.mem H4MemLayout.rCurQ = GoldilocksExt5.embed (Goldilocks.ofNat qCount) := by
    rw [hkpC_B _ (chUnchanged_580_599 (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold H4MemLayout.rCurQ H4MemLayout.tmpDigW; omega)
      (by unfold H4MemLayout.rCurQ; omega), hrQ_B]
  have hrLlC : sC.mem H4MemLayout.rCurLl = GoldilocksExt5.embed (Goldilocks.ofNat ll) := by
    rw [hkpC_B _ (chUnchanged_580_599 (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold H4MemLayout.rCurLl H4MemLayout.tmpDigW; omega)
      (by unfold H4MemLayout.rCurLl; omega), hrLl_B]
  have hrAC : MemHasExt5Array sC.mem H4MemLayout.roundAlphas rAlphas := fun j hj => by
    rw [hkpC_B _ (chUnchanged_ge_616 (by unfold H4MemLayout.roundAlphas; omega))
      (by unfold H4MemLayout.roundAlphas H4MemLayout.raL0; omega) (by unfold H4MemLayout.roundAlphas H4MemLayout.raL1; omega)
      (by unfold H4MemLayout.roundAlphas H4MemLayout.raL2; omega) (by unfold H4MemLayout.roundAlphas H4MemLayout.arg0; omega)
      (by unfold H4MemLayout.roundAlphas H4MemLayout.arg1; omega) (by unfold H4MemLayout.roundAlphas H4MemLayout.ret0; omega)
      (by unfold H4MemLayout.roundAlphas H4MemLayout.tmpSt; omega) (by unfold H4MemLayout.roundAlphas H4MemLayout.t0; omega)
      (by unfold H4MemLayout.roundAlphas H4MemLayout.t1; omega) (by unfold H4MemLayout.roundAlphas H4MemLayout.t2; omega)
      (by unfold H4MemLayout.roundAlphas H4MemLayout.i0; omega) (by unfold H4MemLayout.roundAlphas H4MemLayout.i1; omega)
      (by unfold H4MemLayout.roundAlphas H4MemLayout.subI0; omega) (by unfold H4MemLayout.roundAlphas H4MemLayout.subI2; omega)
      (by unfold H4MemLayout.roundAlphas H4MemLayout.subT0; omega) (by unfold H4MemLayout.roundAlphas H4MemLayout.subT1; omega)
      (by unfold H4MemLayout.roundAlphas H4MemLayout.subT2; omega) (by unfold H4MemLayout.roundAlphas H4MemLayout.tmpDigW; omega)
      (by unfold H4MemLayout.roundAlphas; omega), hrAMem_B j hj]
  -- 3. Phases 3d–3f (`pcs.phase3d → pcs.phase3g`):
  obtain ⟨qs, openBs, payloads, fqs, fD, sD, hqsSzD, hpaySzD, hfqSzD, hfD, hstepD, hstD,
    hsampQSpec, hopenSpec, hfoldSpec, hf_D, htagD, hkpD, hrD⟩ :=
    phase3df_openAndMap_spec (chQ := pendQ.apply chQ) hs hpcs hnoAlias hv.hfold hndMem hv.hndLt
      hqPos hqLe (by have := hv.hnumRounds.2; omega) hllLe hwsSz hqsSz hrASz hwordsSpec hqMem_C
      hstC hf_C htagC hrCurC hrQC hrLlC hrootC hbgC hrAC hrC
  -- Preserve `sD` values for Phase 3g:
  have hkpD_C : ∀ a, a ≠ H4MemLayout.raL0 → a ≠ H4MemLayout.raL2 →
      a ≠ H4MemLayout.arg0 → a ≠ H4MemLayout.arg1 → a ≠ H4MemLayout.arg2 → a ≠ H4MemLayout.tmpSt →
      a ≠ H4MemLayout.b2NextH → a ≠ H4MemLayout.b2HCur → a ≠ H4MemLayout.b2PairId →
      a ≠ H4MemLayout.nUnique → a ≠ H4MemLayout.xCur →
      a ≠ H4MemLayout.i0 → a ≠ H4MemLayout.i1 → a ≠ H4MemLayout.i2 →
      a ≠ H4MemLayout.subI0 → a ≠ H4MemLayout.subI2 →
      a ≠ H4MemLayout.subT0 → a ≠ H4MemLayout.subT1 → a ≠ H4MemLayout.subT2 →
      ¬(H4MemLayout.tmpDigW ≤ a ∧ a < H4MemLayout.tmpDigW + 8) →
      ¬(H4MemLayout.t0 ≤ a ∧ a < H4MemLayout.t7 + 1) →
      ¬(H4MemLayout.cosetBuf ≤ a ∧ a < H4MemLayout.cosetBuf + 8) →
      ¬(H4MemLayout.leafVals ≤ a ∧ a < H4MemLayout.leafVals + 40) →
      ¬(sp.L.roundYs ≤ a ∧ a < sp.L.nodes + 4096) →
      sD.mem a = sC.mem a := fun a h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 =>
    hkpD a ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24⟩
  have hryGe3468 : 3468 ≤ sp.L.roundYs := by unfold H4MemLayout.roundYs; omega
  have hch_D : ChMemInv chQ pendQ sD :=
    chMemInv_mem_congr_core hch_C (by omega) (fun a ha => by
      have hcb := chCoreAddr_bounds ha
      exact hkpD_C a (by unfold H4MemLayout.raL0; omega) (by unfold H4MemLayout.raL2; omega)
        (by unfold H4MemLayout.arg0; omega) (by unfold H4MemLayout.arg1; omega) (by unfold H4MemLayout.arg2; omega)
        (by unfold H4MemLayout.tmpSt; omega) (by unfold H4MemLayout.b2NextH; omega) (by unfold H4MemLayout.b2HCur; omega)
        (by unfold H4MemLayout.b2PairId; omega) (by unfold H4MemLayout.nUnique; omega) (by unfold H4MemLayout.xCur; omega)
        (by unfold H4MemLayout.i0; omega) (by unfold H4MemLayout.i1; omega) (by unfold H4MemLayout.i2; omega)
        (by unfold H4MemLayout.subI0; omega) (by unfold H4MemLayout.subI2; omega) (by unfold H4MemLayout.subT0; omega)
        (by unfold H4MemLayout.subT1; omega) (by unfold H4MemLayout.subT2; omega) (by unfold H4MemLayout.tmpDigW; omega)
        (by unfold H4MemLayout.t0 H4MemLayout.t7; omega) (by omega) (by omega) (by omega))
  have hkpD_B_hi : ∀ a, 616 ≤ a → a < 3468 →
      ¬(H4MemLayout.cosetBuf ≤ a ∧ a < H4MemLayout.cosetBuf + 8) →
      ¬(H4MemLayout.leafVals ≤ a ∧ a < H4MemLayout.leafVals + 40) →
      sD.mem a = sB.mem a := fun a hlo hhi hcb hlv => by
    rw [hkpD_C a (by unfold H4MemLayout.raL0; omega) (by unfold H4MemLayout.raL2; omega)
      (by unfold H4MemLayout.arg0; omega) (by unfold H4MemLayout.arg1; omega) (by unfold H4MemLayout.arg2; omega)
      (by unfold H4MemLayout.tmpSt; omega) (by unfold H4MemLayout.b2NextH; omega) (by unfold H4MemLayout.b2HCur; omega)
      (by unfold H4MemLayout.b2PairId; omega) (by unfold H4MemLayout.nUnique; omega) (by unfold H4MemLayout.xCur; omega)
      (by unfold H4MemLayout.i0; omega) (by unfold H4MemLayout.i1; omega) (by unfold H4MemLayout.i2; omega)
      (by unfold H4MemLayout.subI0; omega) (by unfold H4MemLayout.subI2; omega) (by unfold H4MemLayout.subT0; omega)
      (by unfold H4MemLayout.subT1; omega) (by unfold H4MemLayout.subT2; omega) (by unfold H4MemLayout.tmpDigW; omega)
      (by unfold H4MemLayout.t0 H4MemLayout.t7; omega) hcb hlv (by omega),
      hkpC_B a (chUnchanged_ge_616 hlo) (by unfold H4MemLayout.raL0; omega) (by unfold H4MemLayout.raL1; omega)
      (by unfold H4MemLayout.raL2; omega) (by unfold H4MemLayout.arg0; omega) (by unfold H4MemLayout.arg1; omega)
      (by unfold H4MemLayout.ret0; omega) (by unfold H4MemLayout.tmpSt; omega) (by unfold H4MemLayout.t0; omega)
      (by unfold H4MemLayout.t1; omega) (by unfold H4MemLayout.t2; omega) (by unfold H4MemLayout.i0; omega)
      (by unfold H4MemLayout.i1; omega) (by unfold H4MemLayout.subI0; omega) (by unfold H4MemLayout.subI2; omega)
      (by unfold H4MemLayout.subT0; omega) (by unfold H4MemLayout.subT1; omega) (by unfold H4MemLayout.subT2; omega)
      (by unfold H4MemLayout.tmpDigW; omega) (by omega)]
  have hkpD_gl : ∀ a, H4MemLayout.gluedCoeff ≤ a → a < H4MemLayout.gluedStart + H4MemLayout.maxGlued →
      sD.mem a = sL.mem a := fun a hlo hhi => by
    rw [hkpD_C a (by unfold H4MemLayout.raL0; omega) (by unfold H4MemLayout.raL2; omega)
      (by unfold H4MemLayout.arg0; omega) (by unfold H4MemLayout.arg1; omega) (by unfold H4MemLayout.arg2; omega)
      (by unfold H4MemLayout.tmpSt; omega) (by unfold H4MemLayout.b2NextH; omega) (by unfold H4MemLayout.b2HCur; omega)
      (by unfold H4MemLayout.b2PairId; omega) (by unfold H4MemLayout.nUnique; omega) (by unfold H4MemLayout.xCur; omega)
      (by unfold H4MemLayout.i0; omega) (by unfold H4MemLayout.i1; omega) (by unfold H4MemLayout.i2; omega)
      (by unfold H4MemLayout.subI0; omega) (by unfold H4MemLayout.subI2; omega) (by unfold H4MemLayout.subT0; omega)
      (by unfold H4MemLayout.subT1; omega) (by unfold H4MemLayout.subT2; omega) (by unfold H4MemLayout.tmpDigW; omega)
      (by unfold H4MemLayout.t0 H4MemLayout.t7; omega) (by omega) (by omega) (by omega),
      hkpBC_hi a (by omega) (by omega) (by unfold H4MemLayout.roundAlphas; omega)
      (by unfold H4MemLayout.oodPts; omega) (by unfold H4MemLayout.oodVals; omega) (by omega) (by omega)]
  have hgl_D : GluedMem sD.mem (gluedBase ++ glRL) :=
    gluedMem_congr hglL
      (by rw [hkpD_C _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold H4MemLayout.gluedCnt H4MemLayout.tmpDigW; omega) (by unfold H4MemLayout.gluedCnt H4MemLayout.t0 H4MemLayout.t7; omega) (by unfold H4MemLayout.gluedCnt; omega) (by unfold H4MemLayout.gluedCnt; omega) (by unfold H4MemLayout.gluedCnt; omega),
        hkpBC _ (chUnchanged_488_572 (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold H4MemLayout.gluedCnt H4MemLayout.nextRootW; omega) (by unfold H4MemLayout.gluedCnt H4MemLayout.tmpDigW; omega) (by unfold H4MemLayout.gluedCnt H4MemLayout.scCoeffs; omega) (by unfold H4MemLayout.gluedCnt H4MemLayout.rCurQ H4MemLayout.rCurFs; omega) (by unfold H4MemLayout.gluedCnt; omega) (by unfold H4MemLayout.gluedCnt H4MemLayout.roundAlphas; omega) (by unfold H4MemLayout.gluedCnt H4MemLayout.oodPts; omega) (by unfold H4MemLayout.gluedCnt H4MemLayout.oodVals; omega) (by unfold H4MemLayout.gluedCnt; omega) (by unfold H4MemLayout.gluedCnt; omega)])
      (fun i hi =>
        ⟨hkpD_gl _ (by omega) (by have := hglL.1; unfold H4MemLayout.gluedStart H4MemLayout.gluedY; omega),
         hkpD_gl _ (by unfold H4MemLayout.gluedY; omega) (by have := hglL.1; unfold H4MemLayout.gluedStart H4MemLayout.gluedY; omega),
         hkpD_gl _ (by unfold H4MemLayout.gluedStart H4MemLayout.gluedY; omega) (by have := hglL.1; omega)⟩)
  -- 4. Phase 3g round tail (`pcs.phase3g → pcs.phase3b + 1`):
  have hglBdStep : r + 1 < sp.numRounds → (gluedBase ++ glRL).size + 2 + qCount ≤ H4MemLayout.maxGlued := by
    intro hlt1
    have hst := gluedPrefix_step sp.p (n := sp.numRounds - 1) (by omega) hqOpt
    have hle := gluedPrefix_le sp.p (show r + 1 ≤ sp.numRounds - 1 by omega)
    rw [Array.size_append, hglBaseSz, hglRSz]; have := hv.hgluedBd; omega
  obtain ⟨chN, pendN, clN, rootN, gluedAllN, fG, sG, hfG, hstepG, hstG, hfinG, hnonFinG,
    hch_G, hf_G, hgl_G, hroot_G, hcl_G, hrCur_G, hkpG, hrG⟩ :=
    phase3g_round_spec (r := r) (qCount := qCount) (foldStart := (r + 1) * 3)
      (ch0 := chQ) (pend0 := pendQ) (curRoot := rootL) (nextRoot := nextRoot)
      (cl0 := cl1) (p0 := ood0.1) (p1 := ood1.1) (v0 := ood0.2) (v1 := ood1.2)
      (glued0 := gluedBase ++ glRL) (residual := resVals) (foldedQueries := fqs)
      hs hpcs hv.hndLt hv.hoodN hrLt hv.hnumRounds.2 hqLe hfqSzD hglBdStep
      (fun hfin => by
        simp only [hfin, beq_self_eq_true, ↓reduceIte] at hfinMemB
        refine ⟨hfinMemB.1.symm, Nat.two_pow_pos _, hv.hresLe, fun k hk => ?_⟩
        rw [hkpD_B_hi _ (by omega) (by have := hfinMemB.1; have := hv.hresLe; omega) (by omega) (by omega)]
        exact hfinMemB.2 k hk)
      hstD hf_D hch_D hgl_D
      (by rw [hkpD_C _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold H4MemLayout.rCur H4MemLayout.tmpDigW; omega) (by unfold H4MemLayout.rCur H4MemLayout.t0 H4MemLayout.t7; omega) (by unfold H4MemLayout.rCur; omega) (by unfold H4MemLayout.rCur; omega) (by unfold H4MemLayout.rCur; omega), hrCurC]; rfl)
      (by rw [hkpD_C _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold H4MemLayout.rCurQ H4MemLayout.tmpDigW; omega) (by unfold H4MemLayout.rCurQ H4MemLayout.t0 H4MemLayout.t7; omega) (by unfold H4MemLayout.rCurQ; omega) (by unfold H4MemLayout.rCurQ; omega) (by unfold H4MemLayout.rCurQ; omega), hrQC])
      (by rw [hkpD_C _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold H4MemLayout.rCurFs H4MemLayout.tmpDigW; omega) (by unfold H4MemLayout.rCurFs H4MemLayout.t0 H4MemLayout.t7; omega) (by unfold H4MemLayout.rCurFs; omega) (by unfold H4MemLayout.rCurFs; omega) (by unfold H4MemLayout.rCurFs; omega),
        hkpC_B _ (chUnchanged_580_599 (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold H4MemLayout.rCurFs H4MemLayout.tmpDigW; omega) (by unfold H4MemLayout.rCurFs; omega), hrFs_B])
      (by rw [hkpD_C _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold H4MemLayout.claim H4MemLayout.tmpDigW; omega) (by unfold H4MemLayout.claim H4MemLayout.t0 H4MemLayout.t7; omega) (by unfold H4MemLayout.claim; omega) (by unfold H4MemLayout.claim; omega) (by unfold H4MemLayout.claim; omega),
        hkpC_B _ (chUnchanged_488_572 (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold H4MemLayout.claim H4MemLayout.tmpDigW; omega) (by unfold H4MemLayout.claim; omega), hcl_B])
      (fun j hj => by rw [hkpD_C _ (by unfold H4MemLayout.curRootW H4MemLayout.raL0; omega) (by unfold H4MemLayout.curRootW H4MemLayout.raL2; omega) (by unfold H4MemLayout.curRootW H4MemLayout.arg0; omega) (by unfold H4MemLayout.curRootW H4MemLayout.arg1; omega) (by unfold H4MemLayout.curRootW H4MemLayout.arg2; omega) (by unfold H4MemLayout.curRootW H4MemLayout.tmpSt; omega) (by unfold H4MemLayout.curRootW H4MemLayout.b2NextH; omega) (by unfold H4MemLayout.curRootW H4MemLayout.b2HCur; omega) (by unfold H4MemLayout.curRootW H4MemLayout.b2PairId; omega) (by unfold H4MemLayout.curRootW H4MemLayout.nUnique; omega) (by unfold H4MemLayout.curRootW H4MemLayout.xCur; omega) (by unfold H4MemLayout.curRootW H4MemLayout.i0; omega) (by unfold H4MemLayout.curRootW H4MemLayout.i1; omega) (by unfold H4MemLayout.curRootW H4MemLayout.i2; omega) (by unfold H4MemLayout.curRootW H4MemLayout.subI0; omega) (by unfold H4MemLayout.curRootW H4MemLayout.subI2; omega) (by unfold H4MemLayout.curRootW H4MemLayout.subT0; omega) (by unfold H4MemLayout.curRootW H4MemLayout.subT1; omega) (by unfold H4MemLayout.curRootW H4MemLayout.subT2; omega) (by unfold H4MemLayout.curRootW H4MemLayout.tmpDigW; omega) (by unfold H4MemLayout.curRootW H4MemLayout.t0 H4MemLayout.t7; omega) (by unfold H4MemLayout.curRootW; omega) (by unfold H4MemLayout.curRootW; omega) (by unfold H4MemLayout.curRootW; omega), hrootC j hj])
      (fun hlt1 => fun j hj => by
        simp only [beq_false_of_ne (show r + 1 ≠ sp.numRounds by omega), Bool.false_eq_true, ↓reduceIte] at hfinMemB
        rw [hkpD_C _ (by unfold H4MemLayout.nextRootW H4MemLayout.raL0; omega) (by unfold H4MemLayout.nextRootW H4MemLayout.raL2; omega) (by unfold H4MemLayout.nextRootW H4MemLayout.arg0; omega) (by unfold H4MemLayout.nextRootW H4MemLayout.arg1; omega) (by unfold H4MemLayout.nextRootW H4MemLayout.arg2; omega) (by unfold H4MemLayout.nextRootW H4MemLayout.tmpSt; omega) (by unfold H4MemLayout.nextRootW H4MemLayout.b2NextH; omega) (by unfold H4MemLayout.nextRootW H4MemLayout.b2HCur; omega) (by unfold H4MemLayout.nextRootW H4MemLayout.b2PairId; omega) (by unfold H4MemLayout.nextRootW H4MemLayout.nUnique; omega) (by unfold H4MemLayout.nextRootW H4MemLayout.xCur; omega) (by unfold H4MemLayout.nextRootW H4MemLayout.i0; omega) (by unfold H4MemLayout.nextRootW H4MemLayout.i1; omega) (by unfold H4MemLayout.nextRootW H4MemLayout.i2; omega) (by unfold H4MemLayout.nextRootW H4MemLayout.subI0; omega) (by unfold H4MemLayout.nextRootW H4MemLayout.subI2; omega) (by unfold H4MemLayout.nextRootW H4MemLayout.subT0; omega) (by unfold H4MemLayout.nextRootW H4MemLayout.subT1; omega) (by unfold H4MemLayout.nextRootW H4MemLayout.subT2; omega) (by unfold H4MemLayout.nextRootW H4MemLayout.tmpDigW; omega) (by unfold H4MemLayout.nextRootW H4MemLayout.t0 H4MemLayout.t7; omega) (by unfold H4MemLayout.nextRootW; omega) (by unfold H4MemLayout.nextRootW; omega) (by unfold H4MemLayout.nextRootW; omega),
          hkpC_B _ (chUnchanged_432_455 (by unfold H4MemLayout.nextRootW; omega) (by unfold H4MemLayout.nextRootW; omega)) (by unfold H4MemLayout.nextRootW H4MemLayout.raL0; omega) (by unfold H4MemLayout.nextRootW H4MemLayout.raL1; omega) (by unfold H4MemLayout.nextRootW H4MemLayout.raL2; omega) (by unfold H4MemLayout.nextRootW H4MemLayout.arg0; omega) (by unfold H4MemLayout.nextRootW H4MemLayout.arg1; omega) (by unfold H4MemLayout.nextRootW H4MemLayout.ret0; omega) (by unfold H4MemLayout.nextRootW H4MemLayout.tmpSt; omega) (by unfold H4MemLayout.nextRootW H4MemLayout.t0; omega) (by unfold H4MemLayout.nextRootW H4MemLayout.t1; omega) (by unfold H4MemLayout.nextRootW H4MemLayout.t2; omega) (by unfold H4MemLayout.nextRootW H4MemLayout.i0; omega) (by unfold H4MemLayout.nextRootW H4MemLayout.i1; omega) (by unfold H4MemLayout.nextRootW H4MemLayout.subI0; omega) (by unfold H4MemLayout.nextRootW H4MemLayout.subI2; omega) (by unfold H4MemLayout.nextRootW H4MemLayout.subT0; omega) (by unfold H4MemLayout.nextRootW H4MemLayout.subT1; omega) (by unfold H4MemLayout.nextRootW H4MemLayout.subT2; omega) (by unfold H4MemLayout.nextRootW H4MemLayout.tmpDigW; omega) (by unfold H4MemLayout.nextRootW; omega)]
        exact hfinMemB.1 j hj)
      (fun hlt1 => by
        simp only [beq_false_of_ne (show r + 1 ≠ sp.numRounds by omega), Bool.false_eq_true, ↓reduceIte] at hfinMemB
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [hkpD_B_hi _ (by decide) (by decide) (by unfold H4MemLayout.oodPts; omega) (by unfold H4MemLayout.oodPts; omega)]; exact hfinMemB.2.1
        · rw [hkpD_B_hi _ (by decide) (by decide) (by unfold H4MemLayout.oodPts; omega) (by unfold H4MemLayout.oodPts; omega)]; exact hfinMemB.2.2.1
        · rw [hkpD_B_hi _ (by decide) (by decide) (by unfold H4MemLayout.oodVals; omega) (by unfold H4MemLayout.oodVals; omega)]; exact hfinMemB.2.2.2.1
        · rw [hkpD_B_hi _ (by decide) (by decide) (by unfold H4MemLayout.oodVals; omega) (by unfold H4MemLayout.oodVals; omega)]; exact hfinMemB.2.2.2.2)
      (fun i hi => by obtain ⟨_, _, _, _, _, _, _, hfq, hry, _⟩ := hfoldSpec i hi; rw [hry, hfq])
      (fun i hi => by obtain ⟨_, _, _, _, _, _, _, hfq, _, hrf⟩ := hfoldSpec i hi; rw [hrf, hfq])
      hrD
  have hkpG_hi : ∀ a, 616 ≤ a →
      ¬(H4MemLayout.gluedCoeff ≤ a ∧ a < H4MemLayout.gluedStart + H4MemLayout.maxGlued) →
      sG.mem a = sD.mem a := fun a hlo hng =>
    hkpG a ⟨chUnchanged_ge_616 hlo,
      by unfold H4MemLayout.raL0; omega, by unfold H4MemLayout.raL1; omega, by unfold H4MemLayout.raL2; omega,
      by unfold H4MemLayout.arg0; omega, by unfold H4MemLayout.arg1; omega, by unfold H4MemLayout.ret0; omega,
      by unfold H4MemLayout.tmpSt; omega, by unfold H4MemLayout.combRand; omega, by unfold H4MemLayout.crPow; omega,
      by unfold H4MemLayout.claim; omega, by unfold H4MemLayout.gluedCnt; omega, by unfold H4MemLayout.rCur; omega,
      by unfold H4MemLayout.i0; omega, by unfold H4MemLayout.t0; omega,
      by unfold H4MemLayout.subI0; omega, by unfold H4MemLayout.subI2; omega,
      by unfold H4MemLayout.subT0; omega, by unfold H4MemLayout.subT1; omega, by unfold H4MemLayout.subT2; omega,
      by unfold H4MemLayout.curRootW; omega, hng⟩
  -- Split `gluedAllN = gluedBase ++ glRN`:
  have hglRN_ex : ∃ glRN : Array GluedClaim,
      gluedAllN = gluedBase ++ glRN ∧
      glRN.size = (List.range' 0 (if r + 1 = sp.numRounds then sp.numRounds - 1 else r + 1)).foldl
        (fun acc j => acc + 2 + (sp.p.queries[j]?.getD 0)) 0 ∧
      (∀ i (hi : i < (gluedBase ++ glRN).size), ((gluedBase ++ glRN)[i]'hi).foldStart < sp.mIn) ∧
      (r + 1 = sp.numRounds → glRN = glRL) ∧
      (r + 1 < sp.numRounds → ∀ (sr : GoldilocksExt5),
        let spows := powersExt5 sr (2 + qCount + 1)
        (gluedAllN = (gluedBase ++ glRL) ++
          #[{ foldStart := (r + 1) * 3, scalar := spows[1]!, point := ood0.1 },
            { foldStart := (r + 1) * 3, scalar := spows[2]!, point := ood1.1 }] ++
          Array.ofFn (n := qCount) fun j =>
            { foldStart := (r + 1) * 3, scalar := spows[3 + j.val]!,
              point := (fqs[j.val]'(by omega)).1 }) →
        glRN = glRL ++
          #[{ foldStart := (r + 1) * 3, scalar := spows[1]!, point := ood0.1 },
            { foldStart := (r + 1) * 3, scalar := spows[2]!, point := ood1.1 }] ++
          Array.ofFn (n := qCount) fun j =>
            { foldStart := (r + 1) * 3, scalar := spows[3 + j.val]!,
              point := (fqs[j.val]'(by omega)).1 }) := by
    by_cases hfin : r + 1 = sp.numRounds
    · have h1 := hfinG hfin
      refine ⟨glRL, h1.2.2.2.2.1, ?_, hfsL, fun _ => rfl, fun h => by omega⟩
      simp only [hfin, ↓reduceIte, show sp.numRounds - 1 = r by omega]; exact hglRSz
    · have hlt1 : r + 1 < sp.numRounds := by omega
      obtain ⟨_, _, sr, _, _, hglEq⟩ := hnonFinG hlt1
      let spows := powersExt5 sr (2 + qCount + 1)
      let oodGl : Array GluedClaim :=
        #[{ foldStart := (r + 1) * 3, scalar := spows[1]!, point := ood0.1 },
          { foldStart := (r + 1) * 3, scalar := spows[2]!, point := ood1.1 }]
      let addArr : Array GluedClaim := oodGl ++
        Array.ofFn (n := qCount) fun j =>
          { foldStart := (r + 1) * 3, scalar := spows[3 + j.val]!,
            point := (fqs[j.val]'(by omega)).1 }
      have hoodGlSz : oodGl.size = 2 := rfl
      have haddSz : addArr.size = 2 + qCount := by
        simp only [addArr, Array.size_append, hoodGlSz, Array.size_ofFn]
      refine ⟨glRL ++ addArr, by rw [hglEq]; simp only [addArr, oodGl, spows, Array.append_assoc], ?_, ?_,
        fun h => by omega, fun _ sr' heq => by
          let oodGl' : Array GluedClaim :=
            #[{ foldStart := (r + 1) * 3, scalar := (powersExt5 sr' (2 + qCount + 1))[1]!, point := ood0.1 },
              { foldStart := (r + 1) * 3, scalar := (powersExt5 sr' (2 + qCount + 1))[2]!, point := ood1.1 }]
          let addArr' : Array GluedClaim := oodGl' ++
            Array.ofFn (n := qCount) fun j =>
              { foldStart := (r + 1) * 3, scalar := (powersExt5 sr' (2 + qCount + 1))[3 + j.val]!,
                point := (fqs[j.val]'(by omega)).1 }
          have hcat : gluedBase ++ (glRL ++ addArr) = gluedBase ++ (glRL ++ addArr') := by
            rw [← Array.append_assoc, ← Array.append_assoc, ← hglEq, heq]
            simp only [addArr', oodGl', Array.append_assoc]
          have hszEq : (glRL ++ addArr).size = (glRL ++ addArr').size := by
            have := congrArg Array.size hcat; simp only [Array.size_append] at this ⊢; omega
          have hres : glRL ++ addArr = glRL ++ addArr' := by
            apply Array.ext hszEq
            intro i hi1 hi2
            have hi1' : gluedBase.size + i < (gluedBase ++ (glRL ++ addArr)).size := by
              rw [Array.size_append]; omega
            have hi2' : gluedBase.size + i < (gluedBase ++ (glRL ++ addArr')).size := by
              rw [Array.size_append]; omega
            have := congrArg (fun a => a[gluedBase.size + i]?) hcat
            rw [Array.getElem?_eq_getElem hi1', Array.getElem?_eq_getElem hi2',
              Array.getElem_append_right (xs := gluedBase) (Nat.le_add_right _ _),
              Array.getElem_append_right (xs := gluedBase) (Nat.le_add_right _ _)] at this
            simp only [Nat.add_sub_cancel_left, Option.some.injEq] at this
            exact this
          rw [hres]; simp only [addArr', oodGl', Array.append_assoc]⟩
      · simp only [hfin, ↓reduceIte]
        rw [gluedPrefix_step sp.p (n := sp.numRounds - 1) (by omega) hqOpt,
          Array.size_append, haddSz, hglRSz]; omega
      · intro i hi
        have hassoc : gluedBase ++ (glRL ++ addArr) = (gluedBase ++ glRL) ++ addArr := by
          rw [Array.append_assoc]
        simp only [hassoc] at hi ⊢
        by_cases hlt : i < (gluedBase ++ glRL).size
        · rw [Array.getElem_append_left hlt]; exact hfsL i hlt
        · rw [Array.getElem_append_right (by omega)]
          have hfsLt : (r + 1) * 3 < sp.mIn := by
            have := hv.hmInEq; have := hv.hflnPos; unfold ScheduleParams.tailStart at *; rw [hv.hfold] at *; omega
          have hidx : i - (gluedBase ++ glRL).size < addArr.size := by
            rw [Array.size_append] at hi; omega
          dsimp only [addArr]
          by_cases h2 : i - (gluedBase ++ glRL).size < 2
          · rw [Array.getElem_append_left (by omega)]
            have h2c : i - (gluedBase ++ glRL).size = 0 ∨ i - (gluedBase ++ glRL).size = 1 := by omega
            rcases h2c with he | he
            · simp only [he, oodGl]; exact hfsLt
            · simp only [he, oodGl]; exact hfsLt
          · rw [Array.getElem_append_right (by omega), Array.getElem_ofFn]; exact hfsLt
  obtain ⟨glRN, hglAllEq, hglRNSz, hfsRN, hglFin, hglNonFin⟩ := hglRN_ex
  let fr1 : ByteArray := bBs ++ nonce.pushBytes ByteArray.empty
  have hnonceSz : (nonce.pushBytes ByteArray.empty).size = 8 := by
    unfold Goldilocks.pushBytes; simp [ByteArray.size]
  have hfr1Sz : fr1.size = bBs.size + 8 := by rw [ByteArray.size_append, hnonceSz]
  refine ⟨fr1, openBs, chN, pendN, clN, rootN, rAlphas, resVals, glRN, fG, sG,
    hrASz, ?_, hglRNSz, hfsRN, by omega, by omega, hstG, ?_,
    hf_G, hch_G, ?_, hrCur_G, hroot_G, ?_, ?_, hcl_G, ?_, ?_, by rwa [← hglAllEq], hrG⟩
  · intro hfin
    simp only [hfin, beq_self_eq_true, ↓reduceIte] at hfinMemB
    refine ⟨hfinMemB.1, fun k hk => ?_⟩
    rw [hkpG_hi _ (by omega) (by omega),
      hkpD_B_hi _ (by omega) (by have := hfinMemB.1; have := hv.hresLe; omega) (by omega) (by omega)]
    exact hfinMemB.2 k hk
  · rcases h3bSpec with hst | h3bOk
    · exact Or.inl hst
    · by_cases hst : ChStuckOnTape tape
      · exact Or.inl hst
      · right; intro cur frRest bkPre hdisj hfr hbk
        rw [ByteArray.append_assoc] at hfr
        obtain ⟨scSz, _, hscRun, h3bPost, hfrAfterB⟩ :=
          h3bOk cur (nonce.pushBytes ByteArray.empty ++ frRest) hfr
        obtain ⟨hpowOk, hfrAfterC⟩ :=
          hpowSpec { cur with front := cur.front + bBs.size } frRest hfrAfterB
        have hbkAfterC : HasBackSuffix { cur with front := cur.front + bBs.size + 8 } (bkPre ++ openBs) :=
          ⟨by dsimp only; simp only [ByteArray.size_append, hfr1Sz] at hdisj ⊢; omega, hbk.2⟩
        obtain ⟨hopenOk, hbkAfterD⟩ :=
          hopenSpec { cur with front := cur.front + bBs.size + 8 } bkPre hbkAfterC
        have hfrAfterD : HasFrontPrefix { cur with front := cur.front + bBs.size + 8, back := cur.back - openBs.size } frRest :=
          ⟨by dsimp only; simp only [ByteArray.size_append, hfr1Sz] at hdisj ⊢; omega,
           by dsimp only; have hbkLe : cur.back ≤ cur.bytes.size := hfrAfterC.2.1; omega, hfrAfterC.2.2⟩
        have hstepEq : whirCoreRoundStep sp.p batchGamma r
            (cur, pendL.apply chL, clL, rootL, afL, glRL, resL) =
            some (.yield ({ cur with front := cur.front + bBs.size + 8, back := cur.back - openBs.size },
              pendN.apply chN, clN, rootN, afL ++ rAlphas, glRN,
              if r + 1 == sp.numRounds then resVals else resL)) := by
          unfold whirCoreRoundStep; dsimp only
          rw [hqOpt, option_bind_some, hscRun, option_bind_some]; dsimp only
          have hfoldOk := forIn_foldQueries_eq (r := r) (ll := ll) (qCount := qCount)
            (batchGamma := batchGamma) (roundAlphas := rAlphas) (qs := qs) (payloads := payloads) (fqs := fqs)
            hqsSzD hpaySzD hfqSzD (fun i hi => by
              obtain ⟨cv, xl, pb, fv, hc, hcs, hf, hfq, _, _⟩ := hfoldSpec i hi
              exact ⟨cv, xl, pb, fv, hc, hcs, hf, hfq⟩)
          have hqpowEq : sp.p.queryPowBits = sp.qpow := rfl
          by_cases hfin : (r + 1 == sp.p.numRounds) = true
          · have hfin' : (r + 1 == sp.numRounds) = true := hfin
            simp only [hfin', ↓reduceIte] at h3bPost
            simp only [hfin, hfin', ↓reduceIte]
            rcases h3bPost with ⟨hforR, hchR⟩
            have hrl : 2 ^ sp.p.logFinalPolyLen = sp.resLen := rfl
            rw [hrl, hforR, option_bind_some]; dsimp only
            rw [← hchR, option_pure_bind]; dsimp only
            rw [hqpowEq, hpowOk, option_bind_some, hsampQSpec, option_bind_some,
              hopenOk, option_bind_some, hqsSzD, hdomEq, hfoldOk, option_bind_some]
            have hfinE : r + 1 = sp.numRounds := beq_iff_eq.mp hfin
            obtain ⟨hchE, hpdE, hclE, hrtE, _, hhorner⟩ := hfinG hfinE
            rw [forIn_finalHorner_ok (fun i hi => hhorner i (by omega)), option_bind_some,
              hchE, hpdE, hclE, hrtE, hglFin hfinE]; rfl
          · have hfin' : (r + 1 == sp.numRounds) = false := Bool.eq_false_iff.mpr hfin
            simp only [hfin', Bool.false_eq_true, ↓reduceIte] at h3bPost
            simp only [hfin, hfin', Bool.false_eq_true, ↓reduceIte]
            rcases h3bPost with ⟨hrdNr, hoodNr⟩
            rw [hrdNr, option_bind_some, hoodNr, option_bind_some, option_pure_bind]; dsimp only
            rw [hqpowEq, hpowOk, option_bind_some, hsampQSpec, option_bind_some,
              hopenOk, option_bind_some, hqsSzD, hdomEq, hfoldOk, option_bind_some]
            have hlt1 : r + 1 < sp.numRounds := by
              have : r + 1 ≠ sp.numRounds := fun h => hfin (beq_iff_eq.mpr h)
              omega
            obtain ⟨hpdE, hrtE, sr, hsrOpt, hclE, hglE⟩ := hnonFinG hlt1
            have hsr : sampleChallengeExt5With blake2bWhirOracle (pendQ.apply chQ) = some (chN, sr) :=
              hsrOpt.resolve_left hst
            rw [hsr, option_bind_some]
            have hglN := hglNonFin hlt1 sr hglE
            have hoodSz : (#[ood0, ood1] : Array (GoldilocksExt5 × GoldilocksExt5)).size = 2 := rfl
            rw [hoodSz, hfqSzD]
            have hforOod : forIn (m := Option) [0:2] (cl1, glRL) (fun i st' =>
                let (oodPt, oodVal) := (#[ood0, ood1])[i]!
                let sc := (powersExt5 sr (2 + qCount + 1))[1 + i]!
                pure (.yield (st'.1.add (sc.mul oodVal),
                  st'.2.push { foldStart := (afL ++ rAlphas).size, scalar := sc, point := oodPt }))) =
                some ((cl1.add ((powersExt5 sr (2 + qCount + 1))[1]!.mul ood0.2)).add
                        ((powersExt5 sr (2 + qCount + 1))[2]!.mul ood1.2),
                      glRL ++ #[{ foldStart := (r + 1) * 3, scalar := (powersExt5 sr (2 + qCount + 1))[1]!, point := ood0.1 },
                                { foldStart := (r + 1) * 3, scalar := (powersExt5 sr (2 + qCount + 1))[2]!, point := ood1.1 }]) := by
              rw [forIn_stdRange_eq_range', show List.range' 0 2 1 = [0, 1] from rfl]
              simp only [List.forIn_cons, List.forIn_nil, option_pure_bind, Array.size_append, hafSz, hrASz,
                show 3 * r + 3 = (r + 1) * 3 by omega]
              apply congrArg some; apply Prod.ext
              · rfl
              · apply Array.toList_inj.mp
                simp [Array.toList_push, Array.toList_append, List.append_assoc]
            rw [hforOod, option_bind_some]
            have hforQ := forIn_glueQueries_eq (qCount := qCount) (foldStart := (r + 1) * 3)
              (spows := powersExt5 sr (2 + qCount + 1)) (fqs := fqs)
              (cl0 := (cl1.add ((powersExt5 sr (2 + qCount + 1))[1]!.mul ood0.2)).add
                ((powersExt5 sr (2 + qCount + 1))[2]!.mul ood1.2))
              (gl0 := glRL ++ #[{ foldStart := (r + 1) * 3, scalar := (powersExt5 sr (2 + qCount + 1))[1]!, point := ood0.1 },
                                { foldStart := (r + 1) * 3, scalar := (powersExt5 sr (2 + qCount + 1))[2]!, point := ood1.1 }])
              hfqSzD
            rw [show (afL ++ rAlphas).size = (r + 1) * 3 by rw [Array.size_append, hafSz, hrASz]; omega]
            rw [hforQ, option_bind_some, ← hclE, ← hglN, hpdE, hrtE]; rfl
        have haddEq : cur.front + bBs.size + 8 = cur.front + fr1.size := by omega
        exact ⟨by rwa [← haddEq], by rwa [← haddEq], by rwa [← haddEq]⟩
  · intro u hu
    have hltGe : 3468 ≤ sp.L.leafTag + u := by
      unfold H4MemLayout.leafTag H4MemLayout.roundFvs H4MemLayout.roundYs; omega
    rw [hkpG_hi _ (by omega) (by omega)]
    exact htagD u hu
  · intro j hj
    have hj28 : j < 28 := by have := hv.hmIn.2; omega
    rw [hkpG_hi _ (by omega) (by omega),
      hkpD_B_hi _ (by omega) (by omega) (by omega) (by omega),
      hkpB _ ⟨chUnchanged_ge_616 (by omega),
        by unfold H4MemLayout.raL0; omega, by unfold H4MemLayout.raL1; omega, by unfold H4MemLayout.raL2; omega,
        by unfold H4MemLayout.arg0; omega, by unfold H4MemLayout.arg1; omega, by unfold H4MemLayout.arg2; omega,
        by unfold H4MemLayout.ret0; omega, by unfold H4MemLayout.tmpSt; omega, by unfold H4MemLayout.claim; omega,
        by unfold H4MemLayout.i0; omega, by unfold H4MemLayout.allAlphasLen; omega, by unfold H4MemLayout.t5; omega,
        by unfold H4MemLayout.t6; omega, by unfold H4MemLayout.t7; omega, by unfold H4MemLayout.subI0; omega,
        by unfold H4MemLayout.subI2; omega, by unfold H4MemLayout.subT0; omega, by unfold H4MemLayout.subT1; omega,
        by unfold H4MemLayout.subT2; omega, by unfold H4MemLayout.nextRootW; omega, by unfold H4MemLayout.scCoeffs; omega,
        by unfold H4MemLayout.rCurQ H4MemLayout.rCurFs; omega, by omega, by unfold H4MemLayout.roundAlphas; omega,
        by unfold H4MemLayout.oodPts; omega, by unfold H4MemLayout.oodVals; omega, by omega⟩,
      hzL j hj]
  · rw [hkpG _ ⟨chUnchanged_488_572 (by decide) (by decide), by decide, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide, by unfold H4MemLayout.batchGamma H4MemLayout.curRootW; omega,
      by unfold H4MemLayout.batchGamma; omega⟩,
      hkpD_C _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold H4MemLayout.batchGamma H4MemLayout.tmpDigW; omega) (by unfold H4MemLayout.batchGamma H4MemLayout.t0 H4MemLayout.t7; omega) (by unfold H4MemLayout.batchGamma; omega) (by unfold H4MemLayout.batchGamma; omega) (by unfold H4MemLayout.batchGamma; omega), hbgC]
  · rw [hkpG _ ⟨chUnchanged_488_572 (by decide) (by decide), by decide, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide, by unfold H4MemLayout.allAlphasLen H4MemLayout.curRootW; omega,
      by unfold H4MemLayout.allAlphasLen; omega⟩,
      hkpD_C _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold H4MemLayout.allAlphasLen H4MemLayout.tmpDigW; omega) (by unfold H4MemLayout.allAlphasLen H4MemLayout.t0 H4MemLayout.t7; omega) (by unfold H4MemLayout.allAlphasLen; omega) (by unfold H4MemLayout.allAlphasLen; omega) (by unfold H4MemLayout.allAlphasLen; omega),
      hkpC_B _ (chUnchanged_488_572 (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold H4MemLayout.allAlphasLen H4MemLayout.tmpDigW; omega) (by unfold H4MemLayout.allAlphasLen; omega),
      hallLen_B, show 3 * r + 3 = 3 * (r + 1) by omega]
  · intro j hj
    have hj32 : j < 32 := by rw [Array.size_append, hafSz, hrASz] at hj; have := hv.hnumRounds.2; omega
    rw [hkpG_hi _ (by omega) (by omega),
      hkpD_B_hi _ (by omega) (by omega) (by omega) (by omega),
      hafMem_B j hj]

/-- **Multi-Round WHIR Loop (`pcs.phase3b → pcs.phase3g + 58`):**
Executes all `sp.numRounds` rounds (`phase3b` → `phase3c` → `phase3d..3f` → `phase3g`),
assembling `roundsFront` (front-cursor sumcheck/OOD/residual/PoW bytes) and `roundsBack`
(back-cursor pruned Merkle opening bytes in reverse round order) so `forIn [0:sp.numRounds]`
of `whirCoreRoundStep` transitions cleanly to the terminal state at `pcs.phase3g + 58`! -/
theorem whir_roundLoop_spec {sp : ScheduleParams} {pcs : SubPc} {fuel : Nat}
    {ch0 : V7Challenger} {cl0 batchGamma : GoldilocksExt5} {root0 : Digest64}
    {zWhir : Array GoldilocksExt5} {gluedBase : Array GluedClaim} {s : FsmState}
    (hs : ScheduleSlices table sp pcs)
    (hpcs : pcs = SubPc.ofOffset sp.off)
    (hv : ScheduleParamsValid sp)
    (hmemEq : memSize = sp.memSize)
    (hnoAlias : NoLeafAlias table pubIo memSize tape sp.L pcs)
    (hzSz : zWhir.size = sp.mIn)
    (hglBaseSz : gluedBase.size = 2)
    (hglBaseFs : ∀ i (hi : i < gluedBase.size), (gluedBase[i]'hi).foldStart < sp.mIn)
    (hst : s.st = pcs.phase3b)
    (hf : CoreFrame sp s)
    (hch : ChMemInv ch0 .empty s)
    (htag0 : LeafTagLtRound sp.L s.mem 0)
    (hroot : MemHasDigestW8 s.mem H4MemLayout.curRootW root0)
    (hzMem : MemHasExt5Array s.mem H4MemLayout.zWhir zWhir)
    (hbg : s.mem H4MemLayout.batchGamma = batchGamma)
    (hcl : s.mem H4MemLayout.claim = cl0)
    (hallLen : (s.mem H4MemLayout.allAlphasLen).c0 = Goldilocks.ofNat 0)
    (hgl : GluedMem s.mem gluedBase)
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true) :
    ∃ (roundsFront roundsBack : ByteArray) (chF : V7Challenger) (pendF : ChPend)
      (clF : GoldilocksExt5) (rootF : Digest64) (allFolds residual : Array GoldilocksExt5)
      (gluedRounds : Array GluedClaim) (f' : Nat) (s' : FsmState),
      allFolds.size = sp.tailStart ∧ residual.size = 2 ^ sp.fln ∧
      (∀ i (hi : i < (gluedBase ++ gluedRounds).size), ((gluedBase ++ gluedRounds)[i]'hi).foldStart < sp.mIn) ∧
      f' < fuel ∧ s.step < s'.step ∧ s'.st = pcs.phase3g + 58 ∧
      (ChStuckOnTape tape ∨
        ∀ (cur : TwoCursor) (frontRest backPre : ByteArray),
          cur.front + (roundsFront ++ frontRest).size + (backPre ++ roundsBack).size ≤ cur.back →
          HasFrontPrefix cur (roundsFront ++ frontRest) →
          HasBackSuffix cur (backPre ++ roundsBack) →
          forIn (m := Option) [0:sp.numRounds]
            (cur, ch0, cl0, root0, (#[] : Array GoldilocksExt5), (#[] : Array GluedClaim), (#[] : Array GoldilocksExt5))
            (whirCoreRoundStep sp.p batchGamma) =
            some ({ cur with front := cur.front + roundsFront.size, back := cur.back - roundsBack.size },
              pendF.apply chF, clF, rootF, allFolds, gluedRounds, residual) ∧
          HasFrontPrefix { cur with front := cur.front + roundsFront.size, back := cur.back - roundsBack.size } frontRest ∧
          HasBackSuffix { cur with front := cur.front + roundsFront.size, back := cur.back - roundsBack.size } backPre) ∧
      CoreFrame sp s' ∧ ChMemInv chF pendF s' ∧ GluedMem s'.mem (gluedBase ++ gluedRounds) ∧
      s'.mem H4MemLayout.claim = clF ∧
      (s'.mem H4MemLayout.allAlphasLen).c0 = Goldilocks.ofNat sp.tailStart ∧
      MemHasExt5Array s'.mem H4MemLayout.zWhir zWhir ∧
      MemHasExt5Array s'.mem H4MemLayout.allAlphas allFolds ∧
      MemHasExt5Array s'.mem H4MemLayout.residual residual ∧
      runWhirVerFsmFuel table pubIo memSize tape f' s' = some true := by
  have hnrEq : sp.numRounds = sp.p.numRounds := rfl
  have h3b := peel_phase3b hs.hPhase3b
  have h3bLt : pcs.phase3b + 48 < Goldilocks.order := by
    subst hpcs; unfold SubPc.ofOffset ScheduleParams.off; cases sp.isBridged <;> decide
  have h3gLt : pcs.phase3g + 132 < Goldilocks.order := by
    subst hpcs; unfold SubPc.ofOffset ScheduleParams.off; cases sp.isBridged <;> decide
  -- Step 0 of `emitPhase3b`: `rCur := 0` (`pcs.phase3b → pcs.phase3b + 1`)
  obtain ⟨_, f0, hf0, hr0⟩ := elim_storeImm_abs (by rw [hst]; ps_at h3b.hHead, 0)
    (gl_lt_order_of_le_65536 (by decide)) hrun
  obtain ⟨s0, hs0, hr0⟩ : ∃ s0, s0 = _ ∧ runWhirVerFsmFuel table pubIo memSize tape f0 s0 = some true := ⟨_, rfl, hr0⟩
  -- Inductive loop on remaining rounds `rem = sp.numRounds - r`:
  have hloop : ∀ (rem : Nat) (hrem : rem ≤ sp.numRounds) {fL : Nat} {sL : FsmState}
      {chL : V7Challenger} {pendL : ChPend} {clL : GoldilocksExt5} {rootL : Digest64}
      {afL resL : Array GoldilocksExt5} {glRL : Array GluedClaim},
      sL.st = pcs.phase3b + 1 →
      afL.size = 3 * (sp.numRounds - rem) →
      (rem = 0 → resL.size = 2 ^ sp.fln ∧ MemHasExt5Array sL.mem H4MemLayout.residual resL) →
      glRL.size = (List.range' 0 (if rem = 0 then sp.numRounds - 1 else sp.numRounds - rem)).foldl
        (fun acc j => acc + 2 + (sp.p.queries[j]?.getD 0)) 0 →
      (∀ i (hi : i < (gluedBase ++ glRL).size), ((gluedBase ++ glRL)[i]'hi).foldStart < sp.mIn) →
      CoreFrame sp sL → ChMemInv chL pendL sL →
      LeafTagLtRound sp.L sL.mem (sp.numRounds - rem) →
      sL.mem H4MemLayout.rCur = GoldilocksExt5.embed (Goldilocks.ofNat (sp.numRounds - rem)) →
      MemHasDigestW8 sL.mem H4MemLayout.curRootW rootL →
      MemHasExt5Array sL.mem H4MemLayout.zWhir zWhir →
      sL.mem H4MemLayout.batchGamma = batchGamma →
      sL.mem H4MemLayout.claim = clL →
      (sL.mem H4MemLayout.allAlphasLen).c0 = Goldilocks.ofNat (3 * (sp.numRounds - rem)) →
      MemHasExt5Array sL.mem H4MemLayout.allAlphas afL →
      GluedMem sL.mem (gluedBase ++ glRL) →
      runWhirVerFsmFuel table pubIo memSize tape fL sL = some true →
      ∃ (frBs bkBs : ByteArray) (chF : V7Challenger) (pendF : ChPend)
        (clF : GoldilocksExt5) (rootF : Digest64) (afF resF : Array GoldilocksExt5)
        (glRF : Array GluedClaim) (fF : Nat) (sF : FsmState),
        afF.size = sp.tailStart ∧ resF.size = 2 ^ sp.fln ∧
        (∀ i (hi : i < (gluedBase ++ glRF).size), ((gluedBase ++ glRF)[i]'hi).foldStart < sp.mIn) ∧
        fF < fL ∧ sL.step < sF.step ∧ sF.st = pcs.phase3g + 58 ∧
        (ChStuckOnTape tape ∨
          ∀ (cur : TwoCursor) (frontRest backPre : ByteArray),
            cur.front + (frBs ++ frontRest).size + (backPre ++ bkBs).size ≤ cur.back →
            HasFrontPrefix cur (frBs ++ frontRest) →
            HasBackSuffix cur (backPre ++ bkBs) →
            forIn (m := Option) (List.range' (sp.numRounds - rem) rem 1)
              (cur, pendL.apply chL, clL, rootL, afL, glRL, resL)
              (whirCoreRoundStep sp.p batchGamma) =
              some ({ cur with front := cur.front + frBs.size, back := cur.back - bkBs.size },
                pendF.apply chF, clF, rootF, afF, glRF, resF) ∧
            HasFrontPrefix { cur with front := cur.front + frBs.size, back := cur.back - bkBs.size } frontRest ∧
            HasBackSuffix { cur with front := cur.front + frBs.size, back := cur.back - bkBs.size } backPre) ∧
        CoreFrame sp sF ∧ ChMemInv chF pendF sF ∧ GluedMem sF.mem (gluedBase ++ glRF) ∧
        sF.mem H4MemLayout.claim = clF ∧
        (sF.mem H4MemLayout.allAlphasLen).c0 = Goldilocks.ofNat sp.tailStart ∧
        MemHasExt5Array sF.mem H4MemLayout.zWhir zWhir ∧
        MemHasExt5Array sF.mem H4MemLayout.allAlphas afF ∧
        MemHasExt5Array sF.mem H4MemLayout.residual resF ∧
        runWhirVerFsmFuel table pubIo memSize tape fF sF = some true := by
    intro rem; induction rem with
    | zero =>
      intro _ fL sL chL pendL clL rootL afL resL glRL hstL hafSz hres0 _ hfsL hfL hchL _ hrCurL _ hzL _ hclL hallLenL hafL hglL hrL
      have ⟨hresSz, hresM⟩ := hres0 rfl
      have htailEq : 3 * (sp.numRounds - 0) = sp.tailStart := by
        unfold ScheduleParams.tailStart; rw [hv.hfold]; omega
      obtain ⟨_, f1, hf1, hr1⟩ := elim_loadA0_abs (by rw [hstL]; ps_at h3b.hHead, 1) (gl_lt_order_of_le_65536 (by decide)) hrL
      obtain ⟨f2, hf2, hr2⟩ := elim_brEq_taken (by ps_at h3b.hHead, 2) (by have := hv.hnumRounds.2; omega)
        (by dsimp only; rw [hrCurL, Nat.sub_zero]; rfl) hr1; dsimp only at hr2
      obtain ⟨s2, hs2, hr2⟩ : ∃ s2, s2 = _ ∧ runWhirVerFsmFuel table pubIo memSize tape f2 s2 = some true := ⟨_, rfl, hr2⟩
      refine ⟨ByteArray.empty, ByteArray.empty, chL, pendL, clL, rootL, afL, resL, glRL, f2, s2,
        by omega, hresSz, hfsL, by omega, by rw [hs2]; dsimp only; omega, by rw [hs2],
        Or.inr (fun cur fr bp _ hfr hbk => by
          rw [byteArray_empty_append] at hfr
          rw [byteArray_append_empty] at hbk
          rw [List.range'_zero, List.forIn_nil]
          simpa [ByteArray.size_empty] using And.intro hfr hbk),
        coreFrame_of_step hfL (by rw [hs2]; dsimp only; omega) (by rw [hs2]),
        chMemInv_mem_congr_core hchL (by rw [hs2]; dsimp only; omega) (fun _ _ => by rw [hs2]),
        by rw [hs2]; exact hglL, by rw [hs2]; exact hclL,
        by rw [hs2]; dsimp only; rw [← htailEq]; exact hallLenL,
        by rw [hs2]; exact hzL, by rw [hs2]; exact hafL, by rw [hs2]; exact hresM, hr2⟩
    | succ r' ih =>
      intro hrle fL sL chL pendL clL rootL afL resL glRL hstL hafSz _ hglRSz hfsL hfL hchL htagL hrCurL hrootL hzL hbgL hclL hallLenL hafL hglL hrL
      set r := sp.numRounds - (r' + 1)
      have hrLt : r < sp.numRounds := by omega
      have hrNextEq : sp.numRounds - r' = r + 1 := by omega
      obtain ⟨fr1, openBs, chN, pendN, clN, rootN, rAlphas, resVals, glRN, fG, sG,
        hrASz, hresNext, hglRNSz, hfsRN, hfG, hstepG, hstG, hstepSpec,
        hf_G, hch_G, htagG, hrCur_G, hroot_G, hz_G, hbg_G, hcl_G, hallLen_G, haf_G, hgl_G, hrG⟩ :=
        whir_roundStep hs hpcs hv hmemEq hnoAlias hrLt hzSz hglBaseSz hafSz
          (by simpa using hglRSz) hfsL hstL hfL hchL htagL hrCurL hrootL hzL hbgL hclL hallLenL hafL hglL hrL
      obtain ⟨frTail, bkTail, chF, pendF, clF, rootF, afF, resF, glRF, fF, sF,
        hafFSz, hresFSz, hfsF, hfF, hstepF, hstF, htailSpec, hf_F, hch_F, hgl_F, hcl_F,
        hallLen_F, hz_F, haf_F, hres_F, hrF⟩ :=
        ih (by omega) (chL := chN) (pendL := pendN) (clL := clN) (rootL := rootN)
          (afL := afL ++ rAlphas) (resL := if r + 1 == sp.numRounds then resVals else resL) (glRL := glRN)
          hstG (by rw [Array.size_append, hafSz, hrASz, hrNextEq]; omega)
          (fun hr'0 => by simp only [show r + 1 = sp.numRounds by omega, beq_self_eq_true, ↓reduceIte]; exact hresNext (by omega))
          (by by_cases hr'0 : r' = 0 <;> simp only [hr'0, show (r + 1 = sp.numRounds) ↔ r' = 0 by omega, ↓reduceIte, hrNextEq] at hglRNSz ⊢ <;> exact hglRNSz)
          hfsRN hf_G hch_G (by rwa [hrNextEq]) (by rwa [hrNextEq]) hroot_G hz_G hbg_G hcl_G
          (by rwa [hrNextEq]) haf_G hgl_G hrG
      refine ⟨fr1 ++ frTail, bkTail ++ openBs, chF, pendF, clF, rootF, afF, resF, glRF, fF, sF,
        hafFSz, hresFSz, hfsF, by omega, by omega, hstF, ?_, hf_F, hch_F, hgl_F, hcl_F,
        hallLen_F, hz_F, haf_F, hres_F, hrF⟩
      rcases hstepSpec with hst | hstepOk
      · exact Or.inl hst
      · rcases htailSpec with hst | htailOk
        · exact Or.inl hst
        · right; intro cur frRest bkPre hdisj hfr hbk
          rw [ByteArray.append_assoc] at hfr
          rw [← ByteArray.append_assoc] at hbk
          have hdisj1 : cur.front + (fr1 ++ (frTail ++ frRest)).size + ((bkPre ++ bkTail) ++ openBs).size ≤ cur.back := by
            simp only [ByteArray.size_append] at hdisj ⊢; omega
          obtain ⟨hstepEq, hfr1, hbk1⟩ := hstepOk cur (frTail ++ frRest) (bkPre ++ bkTail) hdisj1 hfr hbk
          have hdisj2 : (cur.front + fr1.size) + (frTail ++ frRest).size + (bkPre ++ bkTail).size ≤ cur.back - openBs.size := by
            simp only [ByteArray.size_append] at hdisj ⊢; omega
          rw [List.range'_succ, List.forIn_cons, hstepEq, option_bind_some]; dsimp only
          obtain ⟨htailFor, hfrFin, hbkFin⟩ := htailOk _ frRest bkPre hdisj2 hfr1 hbk1
          dsimp only at htailFor hfrFin hbkFin
          rw [hrNextEq] at htailFor
          rw [htailFor]
          have hfrAdd : cur.front + fr1.size + frTail.size = cur.front + (fr1 ++ frTail).size := by
            rw [ByteArray.size_append]; omega
          have hbkSub : cur.back - openBs.size - bkTail.size = cur.back - (bkTail ++ openBs).size := by
            rw [ByteArray.size_append]; omega
          refine ⟨by rw [hfrAdd, hbkSub], by rwa [← hfrAdd, ← hbkSub], by rwa [← hfrAdd, ← hbkSub]⟩
  -- Instantiate `hloop` at `rem = sp.numRounds`:
  obtain ⟨frBs, bkBs, chF, pendF, clF, rootF, afF, resF, glRF, fF, sF,
    hafFSz, hresFSz, hfsF, hfF, hstepF, hstF, hloopSpec, hf_F, hch_F, hgl_F, hcl_F,
    hallLen_F, hz_F, haf_F, hres_F, hrF⟩ :=
    hloop sp.numRounds (le_refl _) (chL := ch0) (pendL := .empty) (clL := cl0) (rootL := root0)
      (afL := #[]) (resL := #[]) (glRL := #[]) (by rw [hs0]) (by simp)
      (fun h => by have := hv.hnumRounds.1; omega)
      (by simp [show sp.numRounds ≠ 0 by have := hv.hnumRounds.1; omega])
      (by simpa using hglBaseFs)
      (coreFrame_of_ge_bitrev hf
        (b2NextHOk_preserved hf.hnext (by rw [hs0]; dsimp only; omega) (by rw [hs0]; dsimp only; rw [mw_ne (by decide)]))
        (fun a ha => by rw [hs0]; dsimp only; rw [mw_ne (by unfold H4MemLayout.raL0 H4MemLayout.rCur at *; omega)])
        (fun a ha => by rw [hs0]; dsimp only; rw [mw_ne (by unfold H4MemLayout.bitrevT0 H4MemLayout.rCur at *; omega)]))
      (chMemInv_mem_congr_core hch (by rw [hs0]; dsimp only; omega)
        (fun a ha => by have := chCoreAddr_bounds ha; rw [hs0]; dsimp only; rw [mw_ne (by unfold H4MemLayout.rCur; omega)]))
      (fun u hu => by rw [hs0]; dsimp only; rw [mw_ne (by unfold H4MemLayout.leafTag H4MemLayout.roundFvs H4MemLayout.roundYs H4MemLayout.queries H4MemLayout.residual H4MemLayout.maxResidual H4MemLayout.gluedStart H4MemLayout.gluedY H4MemLayout.gluedCoeff H4MemLayout.maxGlued H4MemLayout.rCur; omega), Nat.sub_self]; exact htag0 u hu)
      (by rw [hs0]; dsimp only; rw [mw_eq, Nat.sub_self])
      (fun j hj => by rw [hs0]; dsimp only; rw [mw_ne (by unfold H4MemLayout.curRootW H4MemLayout.rCur; omega)]; exact hroot j hj)
      (fun j hj => by rw [hs0]; dsimp only; rw [mw_ne (by unfold H4MemLayout.zWhir H4MemLayout.rCur; omega)]; exact hzMem j hj)
      (by rw [hs0]; dsimp only; rw [mw_ne (by decide)]; exact hbg)
      (by rw [hs0]; dsimp only; rw [mw_ne (by decide)]; exact hcl)
      (by rw [hs0]; dsimp only; rw [mw_ne (by decide), Nat.sub_self, Nat.mul_zero]; exact hallLen)
      (fun _ hk => by simp at hk)
      (by simpa using (gluedMem_of_ge_bitrev hgl (by rw [hs0]; dsimp only; rw [mw_ne (by decide)])
        (fun a ha => by rw [hs0]; dsimp only; rw [mw_ne (by unfold H4MemLayout.bitrevT0 H4MemLayout.rCur at *; omega)])))
      hr0
  refine ⟨frBs, bkBs, chF, pendF, clF, rootF, afF, resF, glRF, fF, sF,
    hafFSz, hresFSz, hfsF, by omega, by rw [hs0] at hstepF; dsimp only at hstepF; omega, hstF, ?_,
    hf_F, hch_F, hgl_F, hcl_F, hallLen_F, hz_F, haf_F, hres_F, hrF⟩
  rcases hloopSpec with hst | hok
  · exact Or.inl hst
  · right; intro cur frRest bkPre hdisj hfr hbk
    rw [forIn_stdRange_eq_range']
    simpa [Nat.sub_self, ChPend.apply] using hok cur frRest bkPre hdisj hfr hbk

/-! ## 4. Complete WHIR Proof Body Theorem (`whirBody_spec`, `pcs.phase3a → HaltAccept`) -/

private theorem option_forIn_range_bind_eq {α β : Type} {n : Nat} {init stR : α}
    {f g : Nat → α → Option (ForInStep α)} {k : α → Option β}
    (hfg : ∀ r st, f r st = g r st)
    (hg : forIn (m := Option) [0:n] init g = some stR) :
    (forIn (m := Option) [0:n] init f >>= k) = k stR := by
  have : f = g := funext fun r => funext fun st => hfg r st
  rw [this, hg, option_bind_some]

/-- Standalone bridge from `whirCoreRoundStep` + terminal checks to `verifyWhirCoreWith = true`
for transparent mode (`k = 3`, `numCols = 20`, `oodSamples = 2`, `zookRhoOpt = none`). -/
private theorem verifyWhirCoreWith_transparent_eval
    {p : WhirParams} {curInit curR curFin : TwoCursor}
    {chInit chR chFin : V7Challenger} {zWhir allFolds residual tail : Array GoldilocksExt5}
    {gluedRounds : Array GluedClaim}
    {claimInit claimR claimFin batchGamma combRand p0 p1 v0 v1 eqW termW resEval : GoldilocksExt5}
    {root0 rootR : Digest64}
    (hmode : p.mode = .transparent) (hshape : p.shapeValid = true) (hfold : p.foldingFactor = 3)
    (hcols : p.numCols = 20) (hoodN : p.oodSamples = 2)
    (hloopRun : forIn (m := Option) [0:p.numRounds]
      (curInit, chInit, claimInit, root0, (#[] : Array GoldilocksExt5), (#[] : Array GluedClaim), (#[] : Array GoldilocksExt5))
      (whirCoreRoundStep p batchGamma) =
      some (curR, chR, claimR, rootR, allFolds, gluedRounds, residual))
    (htailRun : runSumcheckRoundsWith blake2bWhirOracle curR chR claimR p.logFinalPolyLen =
      some (curFin, chFin, claimFin, tail))
    (hfin : curFin.finish = true)
    (hfpSz : (allFolds ++ tail).size = zWhir.size)
    (heqW : eqEval zWhir (allFolds ++ tail) = some eqW)
    (hglW : evalGluedWeight (allFolds ++ tail) gluedRounds
      ((eqW.add (combRand.mul (univariateWeightEval p0 (allFolds ++ tail)))).add
        ((combRand.mul combRand).mul (univariateWeightEval p1 (allFolds ++ tail)))) = some termW)
    (hmle : mleEval residual tail = some resEval)
    (hclFinEq : claimFin = termW.mul resEval) :
    verifyWhirCoreWith blake2bWhirOracle p curInit chInit zWhir claimInit root0 batchGamma
      #[(p0, v0), (p1, v1)] combRand none = true := by
  unfold verifyWhirCoreWith
  have htwo3 : (2 : Nat) ^ 3 = 8 := rfl
  have hsalt : p.zkSaltBytes = 0 := by
    unfold WhirParams.shapeValid at hshape
    simp only [Bool.and_eq_true, hmode, beq_iff_eq] at hshape
    exact hshape.2
  simp only [hfold, hmode, WhirMode.leafDomain, hsalt, hcols, hoodN, htwo3]
  rw [option_forIn_range_bind_eq (g := whirCoreRoundStep p batchGamma) _ hloopRun]
  · dsimp only
    rw [htailRun, option_bind_some]
    simp only [hfin, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hfpSz, bne_self_eq_false]
    rw [heqW, option_bind_some]
    rw [forIn_option_baseW (allFolds ++ tail) combRand p0 p1 v0 v1 eqW, option_bind_some]
    rw [hglW, option_bind_some, hmle, option_bind_some, hclFinEq, bne_self_eq_false]; rfl
  · intro r ⟨cur, ch, claim, currentRoot, allFolds0, glued0, residual0⟩
    unfold whirCoreRoundStep
    cases hq : p.queries[r]? with
    | none => rfl
    | some qCount =>
      simp only [option_bind_some]
      cases hsc : runSumcheckRoundsWith blake2bWhirOracle cur ch claim 3 with
      | none => rfl
      | some p1 =>
        rcases p1 with ⟨c1, t1, claim1, roundAlphas⟩
        simp only [option_bind_some]
        by_cases hfinR : (r + 1 == p.numRounds) = true
        · simp only [hfinR, ↓reduceIte]
          cases hres : forIn (m := Option) [0:2 ^ p.logFinalPolyLen]
              (c1, Array.mkEmpty (2 ^ p.logFinalPolyLen), ByteArray.empty)
              (fun _ st' => do
                let (c', coeff) ← st'.1.readFrontExt5
                pure (.yield (c', st'.2.1.push coeff, coeff.pushBytes st'.2.2))) with
          | none => rfl
          | some p2 =>
            rcases p2 with ⟨c2, rv, rb⟩
            simp only [option_bind_some, option_pure_bind]
            rfl
        · simp only [hfinR, Bool.false_eq_true, ↓reduceIte]
          cases hnr : c1.readFrontDigest64 with
          | none => rfl
          | some p2 =>
            rcases p2 with ⟨c2, nr⟩
            simp only [option_bind_some]
            cases hood : readOodSamplesWith blake2bWhirOracle c2 (t1.observeDigest64 nr) 2 with
            | none => rfl
            | some p3 =>
              rcases p3 with ⟨c3, t3, oods⟩
              simp only [option_bind_some, option_pure_bind]

/-- **Complete Transparent WHIR Proof Body Soundness (`pcs.phase3a → HaltAccept`):**
Composes `phase3a_spec`, `whir_roundLoop_spec`, and `phase3g_tail_spec` to construct a concrete
`whirPayload : ByteArray` such that `whirBody := WhirMode.transparent.headerPrefix ++ whirPayload`
satisfies `extractWhirRoot0 whirBody = some root0` AND
`ChStuckOnTape tape ∨ verifyTransparentMultiWith blake2bWhirOracle sp.p zWhir targets whirBody = true`! -/
theorem whirBody_spec {sp : ScheduleParams} {pcs : SubPc} {fuel : Nat}
    {root0 : Digest64} {zWhir targets : Array GoldilocksExt5} {s : FsmState}
    (hs : ScheduleSlices table sp pcs)
    (hpcs : pcs = SubPc.ofOffset sp.off)
    (hv : ScheduleParamsValid sp)
    (hmemEq : memSize = sp.memSize)
    (hnoAlias : NoLeafAlias table pubIo memSize tape sp.L pcs)
    (hzSz : zWhir.size = sp.p.logNumRows) (htgtSz : targets.size = 20)
    (hdagTgt : ∀ i < 20, ∀ (hi' : i < targets.size), tape.dagRegs (DagReg.targets + i) = targets[i]'hi')
    (hdagWhir : tape.dagRegs DagReg.outWhirInitClaim =
      whirBatchedTarget (tape.dagRegs DagReg.batchGamma)
        (Array.ofFn (n := 20) fun c => tape.dagRegs (DagReg.targets + c.val)))
    (hst : s.st = pcs.phase3a)
    (hf : CoreFrame sp s)
    (htag0 : LeafTagLtRound sp.L s.mem 0)
    (hroot : MemHasDigestW8 s.mem H4MemLayout.hopRoot0W root0)
    (hzMem : MemHasExt5Array s.mem H4MemLayout.zWhir zWhir)
    (htgtMem : MemHasExt5Array s.mem H4MemLayout.targets targets)
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true) :
    ∃ (whirPayload : ByteArray),
      extractWhirRoot0 (WhirMode.transparent.headerPrefix ++ whirPayload) = some root0 ∧
      (ChStuckOnTape tape ∨
        verifyTransparentMultiWith blake2bWhirOracle sp.p zWhir targets
          (WhirMode.transparent.headerPrefix ++ whirPayload) = true) := by
  -- Phase 3a:
  obtain ⟨ood0Bs, ch2, ch3, ch4, batchGamma, combRand, p0, p1, v0, v1, f3a, s3a,
    _, _, hst3a, hdagBG, h3aSpec, hch3a, hf3a, hroot3a, hz3a, hbg3a, hcl3a, hallLen3a, hgl3a, hkp3a, hr3a⟩ :=
    phase3a_spec hs hpcs hv.hoodN hv.hmIn hv.hseed4 hv.hseedLe hzSz htgtSz hst hf hroot hzMem htgtMem hrun
  let gluedBase : Array GluedClaim :=
    #[{ foldStart := 0, scalar := combRand, point := p0 },
      { foldStart := 0, scalar := combRand.mul combRand, point := p1 }]
  have htag3a : LeafTagLtRound sp.L s3a.mem 0 := fun u hu => by
    have hge : 3468 ≤ sp.L.leafTag + u := by
      unfold H4MemLayout.leafTag H4MemLayout.roundFvs H4MemLayout.roundYs H4MemLayout.queries
        H4MemLayout.residual H4MemLayout.maxResidual H4MemLayout.gluedStart
        H4MemLayout.gluedY H4MemLayout.gluedCoeff H4MemLayout.maxGlued; omega
    rw [hkp3a _ hge]; exact htag0 u hu
  -- Multi-round loop (`pcs.phase3b → pcs.phase3g + 58`):
  obtain ⟨roundsFront, roundsBack, chR, pendR, clR, rootR, allFolds, residual, gluedRounds, fR, sR,
    hafSz, hresSz, hfsAll, _, _, hstR, hloopSpec, hfR, hchR, hglR, hclR, hallLenR, hzR, hafR, hresR, hrR⟩ :=
    whir_roundLoop_spec (gluedBase := gluedBase) hs hpcs hv hmemEq hnoAlias hzSz rfl
      (fun i hi => by
        have hgbSz : gluedBase.size = 2 := rfl
        have hi2 : i = 0 ∨ i = 1 := by omega
        rcases hi2 with rfl | rfl <;> (change 0 < sp.p.logNumRows; have := hv.hmIn.1; omega))
      hst3a hf3a hch3a htag3a hroot3a hz3a hbg3a hcl3a hallLen3a hgl3a hr3a
  -- Terminal tail (`pcs.phase3g + 58 → HaltAccept`):
  obtain ⟨tailBs, chFin, tail, claimFin, eqW, termW, resEval, htailSz, htailSpec, heqW, hglW, hmle, hclFinEq⟩ :=
    phase3g_tail_spec hs hpcs hv.hflnPos hv.hmInEq (by unfold ScheduleParams.mIn; have := hv.hmIn.2; omega) hv.hresLe
      hzSz hafSz hresSz hfsAll hstR hfR hchR hglR hclR hallLenR hzR hafR hresR hrR
  -- Assemble the complete `whirPayload`:
  let frontBytes := pushDigest64 ByteArray.empty root0 ++ ood0Bs ++ roundsFront ++ tailBs
  let whirPayload := frontBytes ++ roundsBack
  refine ⟨whirPayload, ?_, ?_⟩
  · have hEq : whirPayload = pushDigest64 ByteArray.empty root0 ++ (ood0Bs ++ roundsFront ++ tailBs ++ roundsBack) := by
      simp only [whirPayload, frontBytes, ByteArray.append_assoc]
    rw [hEq]; exact extractWhirRoot0_transparent root0 _
  · rcases h3aSpec with hst | ⟨hsampBG, hood0Ok, hsampCR⟩
    · exact Or.inl hst
    · rcases hloopSpec with hst | hloopOk
      · exact Or.inl hst
      · rcases htailSpec with hst | htailOk
        · exact Or.inl hst
        · right
          -- Match `whirBatchedTarget`:
          have htgtArr : Array.ofFn (n := 20) (fun c => tape.dagRegs (DagReg.targets + c.val)) = targets := by
            apply Array.ext
            · simp [htgtSz]
            · intro i hi hi'; rw [Array.size_ofFn] at hi; simp [hdagTgt i hi hi']
          rw [hdagBG, htgtArr] at hdagWhir
          -- Initialize `TwoCursor` on `headerPrefix ++ frontBytes ++ roundsBack`:
          have ⟨hinit, hfr0, hbk0⟩ := twoCursor_init_transparent frontBytes roundsBack
          have hfr0' : HasFrontPrefix
              { bytes := WhirMode.transparent.headerPrefix ++ frontBytes ++ roundsBack,
                front := 4, back := (WhirMode.transparent.headerPrefix ++ frontBytes ++ roundsBack).size }
              (pushDigest64 ByteArray.empty root0 ++ (ood0Bs ++ (roundsFront ++ tailBs))) := by
            simpa [frontBytes, ByteArray.append_assoc] using hfr0
          obtain ⟨hrdRoot, hfr1⟩ := readFrontDigest64_of_hasFrontPrefix hfr0'
          obtain ⟨hood0, hfr2⟩ := hood0Ok _ (roundsFront ++ tailBs) hfr1
          have hhdr : WhirMode.transparent.headerPrefix.size = 4 := rfl
          have h64 : (pushDigest64 ByteArray.empty root0).size = 64 := pushDigest64_size _ _
          have hbk2 : HasBackSuffix
              { bytes := WhirMode.transparent.headerPrefix ++ frontBytes ++ roundsBack,
                front := 4 + 64 + ood0Bs.size,
                back := (WhirMode.transparent.headerPrefix ++ frontBytes ++ roundsBack).size }
              (ByteArray.empty ++ roundsBack) := by
            rw [byteArray_empty_append]
            exact ⟨by dsimp only; simp only [ByteArray.size_append, frontBytes, hhdr, h64]; omega, hbk0.2⟩
          have hdisj2 : (4 + 64 + ood0Bs.size) + (roundsFront ++ tailBs).size +
              (ByteArray.empty ++ roundsBack).size ≤
              (WhirMode.transparent.headerPrefix ++ frontBytes ++ roundsBack).size := by
            simp only [ByteArray.size_append, frontBytes, hhdr, h64, ByteArray.size_empty]; omega
          obtain ⟨hloopRun, hfr3, hbk3⟩ := hloopOk _ tailBs ByteArray.empty hdisj2 hfr2 hbk2
          obtain ⟨htailRun, _⟩ := htailOk _ ByteArray.empty (by rw [byteArray_append_empty]; exact hfr3)
          have hfin : TwoCursor.finish
              { bytes := WhirMode.transparent.headerPrefix ++ frontBytes ++ roundsBack,
                front := 4 + 64 + ood0Bs.size + roundsFront.size + tailBs.size,
                back := (WhirMode.transparent.headerPrefix ++ frontBytes ++ roundsBack).size - roundsBack.size } = true := by
            unfold TwoCursor.finish; rw [beq_iff_eq]
            simp only [ByteArray.size_append, frontBytes, hhdr, h64]; omega
          -- Evaluate `evalGluedWeight` split across `gluedBase ++ gluedRounds`:
          have hfpSz : (allFolds ++ tail).size = sp.mIn := by
            rw [Array.size_append, hafSz, htailSz]; exact hv.hmInEq
          rw [evalGluedWeight_append _ gluedBase gluedRounds eqW
              (fun i hi => by
                have hgbSz : gluedBase.size = 2 := rfl
                have hi2 : i = 0 ∨ i = 1 := by omega
                rcases hi2 with rfl | rfl <;> exact Nat.zero_le _)
              (fun i hi => by have := hfsAll (2 + i) (by simp [gluedBase]; omega); simp [gluedBase] at this; omega),
            evalGluedWeight_baseOods (allFolds ++ tail) combRand p0 p1 eqW, option_bind_some] at hglW
          -- Step through `verifyTransparentMultiWith` and `verifyWhirCoreWith`:
          have hwhirEq : WhirMode.transparent.headerPrefix ++ whirPayload =
              WhirMode.transparent.headerPrefix ++ frontBytes ++ roundsBack := by
            simp only [whirPayload, ByteArray.append_assoc]
          rw [hwhirEq]
          unfold verifyTransparentMultiWith
          simp only [hv.hmode, hv.hshape, hv.hcols, hzSz, htgtSz, bne_self_eq_false, Bool.not_true,
            Bool.false_or, Bool.false_eq_true, ↓reduceIte]
          rw [hinit, option_bind_some]; dsimp only
          simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
          rw [hrdRoot, option_bind_some]; dsimp only
          rw [hsampBG, option_bind_some]; dsimp only
          rw [forIn_option_batchedTarget batchGamma targets htgtSz, option_bind_some]
          have hhoodN : sp.p.oodSamples = 2 := hv.hoodN
          rw [hhoodN, hood0, option_bind_some]; dsimp only
          rw [hsampCR, option_bind_some]; dsimp only
          rw [forIn_option_claim0_baseOods (whirBatchedTarget batchGamma targets) combRand p0 p1 v0 v1,
            option_bind_some]
          have hloopRun' : forIn (m := Option) [0:sp.p.numRounds]
              ({ bytes := WhirMode.transparent.headerPrefix ++ frontBytes ++ roundsBack,
                 front := 4 + 64 + ood0Bs.size,
                 back := (WhirMode.transparent.headerPrefix ++ frontBytes ++ roundsBack).size },
               ch4,
               (((whirBatchedTarget batchGamma targets).add (combRand.mul v0)).add ((combRand.mul combRand).mul v1)),
               root0, (#[] : Array GoldilocksExt5), (#[] : Array GluedClaim), (#[] : Array GoldilocksExt5))
              (whirCoreRoundStep sp.p batchGamma) =
              some ({ bytes := WhirMode.transparent.headerPrefix ++ frontBytes ++ roundsBack,
                      front := 4 + 64 + ood0Bs.size + roundsFront.size,
                      back := (WhirMode.transparent.headerPrefix ++ frontBytes ++ roundsBack).size - roundsBack.size },
                pendR.apply chR, clR, rootR, allFolds, gluedRounds, residual) := by
            rw [← hdagWhir]; dsimp only at hloopRun; exact hloopRun
          have htailRun' : runSumcheckRoundsWith blake2bWhirOracle
              { bytes := WhirMode.transparent.headerPrefix ++ frontBytes ++ roundsBack,
                front := 4 + 64 + ood0Bs.size + roundsFront.size,
                back := (WhirMode.transparent.headerPrefix ++ frontBytes ++ roundsBack).size - roundsBack.size }
              (pendR.apply chR) clR sp.p.logFinalPolyLen =
              some ({ bytes := WhirMode.transparent.headerPrefix ++ frontBytes ++ roundsBack,
                      front := 4 + 64 + ood0Bs.size + roundsFront.size + tailBs.size,
                      back := (WhirMode.transparent.headerPrefix ++ frontBytes ++ roundsBack).size - roundsBack.size },
                chFin, claimFin, tail) := by
            have hflnEq : sp.p.logFinalPolyLen = sp.fln := rfl
            rw [hflnEq]; dsimp only at htailRun; exact htailRun
          have hcore := verifyWhirCoreWith_transparent_eval (p := sp.p) (v0 := v0) (v1 := v1)
            hv.hmode hv.hshape hv.hfold hv.hcols hhoodN hloopRun' htailRun' hfin
            (by rw [Array.size_append, hafSz, htailSz, hzSz]; exact hv.hmInEq)
            heqW hglW hmle hclFinEq
          rw [hcore]; rfl

/-! ## 5. Complete Parametric `Hop 4a` (Direct) & `Hop 4b` (Bridged) Schedule Soundness -/

/-- **Complete Direct `Hop 4` / `Hop 4a` Schedule Soundness (Phases `0..3g`):**
From ANY accepting `runWhirVerFsm` execution on `table` (matching `emitFullSchedule sp pcs`),
proves:
1. Unconditional VK binding: `hop3VkDigest64 sp.p innerVk = hop3Vk`.
2. Transparent `Hop 3` envelope soundness: `ChStuckOnTape tape ∨ ∃ hop3Env, verifyBoundHop3TransparentForProgWith blake2bWhirOracle hop3Cfg sp.p innerVk claim hop3Env = true`! -/
theorem direct_schedule_sound {sp : ScheduleParams} {pcs : SubPc}
    {hop3Cfg : CoreProgramConfig} {innerVk claim hop3Vk : Digest64} {maxSteps : Nat}
    (hs : ScheduleSlices table sp pcs)
    (hpcs : pcs = SubPc.ofOffset sp.off)
    (hdirect : sp.isBridged = false)
    (hv : ScheduleParamsValid sp)
    (hcfgValid : hop3Cfg.isValid = true)
    (hmemEq : memSize = sp.memSize)
    (hdag : DirectHop3DagSpec hop3Cfg sp.p innerVk claim tape.dagRegs)
    (hnoAlias : NoLeafAlias table (hop4PubIoMap innerVk claim hop3Vk) memSize tape sp.L pcs)
    (hrun : runWhirVerFsm table (hop4PubIoMap innerVk claim hop3Vk) memSize maxSteps tape = some true) :
    hop3VkDigest64 sp.p innerVk = hop3Vk ∧
    (ChStuckOnTape tape ∨
      ∃ hop3Env : ByteArray,
        verifyBoundHop3TransparentForProgWith blake2bWhirOracle hop3Cfg sp.p innerVk claim hop3Env = true) := by
  have hb := subPc_ofOffset_bounds sp hpcs
  have hpubEq : hop4PubIoMap innerVk claim hop3Vk = hop4PubIoMapOpt innerVk claim hop3Vk none := rfl
  rw [hpubEq] at hrun hnoAlias
  -- Phase 0:
  obtain ⟨f1, s1, _, _, hst1, hnext1, hsc1, hbt1, hnd1, hge1, hr1⟩ :=
    phase0_spec hs (by rw [hpcs]; rfl) (by rw [hpcs]; rfl) hv.hb2Start (by rw [hdirect]; exact hdag.hConsts)
      (by subst hpcs; unfold SubPc.ofOffset ScheduleParams.off; rw [hdirect]; decide) hrun
  -- Phase 1:
  obtain ⟨hdagIn, hdagCl, _, hvkDir, _, f2, s2, _, _, hst2, hnext2, hsc2, hbt2, hnd2, hpd2, hkp1, hr2⟩ :=
    phase1_spec hs rfl (fun _ => rfl) (fun h => by rw [hdirect] at h; cases h)
      (by rw [hpcs]; rfl) (by rw [hpcs]; rfl) hv.hvkLen
      ⟨by subst hpcs; unfold SubPc.ofOffset ScheduleParams.off; rw [hdirect]; decide,
       by subst hpcs; unfold SubPc.ofOffset ScheduleParams.off; rw [hdirect]; decide,
       by subst hpcs; unfold SubPc.ofOffset ScheduleParams.off; rw [hdirect]; decide,
       by subst hpcs; unfold SubPc.ofOffset ScheduleParams.off; rw [hdirect]; decide,
       by subst hpcs; unfold SubPc.ofOffset ScheduleParams.off; rw [hdirect]; decide,
       by subst hpcs; unfold SubPc.ofOffset ScheduleParams.off; rw [hdirect]; decide,
       by subst hpcs; unfold SubPc.ofOffset ScheduleParams.off; rw [hdirect]; decide,
       by subst hpcs; unfold SubPc.ofOffset ScheduleParams.off; rw [hdirect]; decide,
       by subst hpcs; unfold SubPc.ofOffset ScheduleParams.off; rw [hdirect]; decide,
       by subst hpcs; unfold SubPc.ofOffset ScheduleParams.off; rw [hdirect]; decide,
       by subst hpcs; unfold SubPc.ofOffset ScheduleParams.off; rw [hdirect]; decide⟩
      hst1 hnext1 hsc1 hbt1 hnd1 hr1
  have hvkEq : hop3VkDigest64 sp.p innerVk = hop3Vk := (hvkDir hdirect).symm
  -- Phases 2a–2d (`airSection_spec`):
  obtain ⟨airBody, root0, zWhir, targets, f3, s3, hzSz, htgtSz, _, _, hst3, hairSpec,
    hf3, hroot3, hz3, htgt3, hdagTgt, hkp2, hr3⟩ :=
    airSection_spec hs hpcs hv.hmode hv.hcols hv.hmIn hv.hseed4 hv.hseedLe
      (by rw [hdirect]; exact hdag) hdagIn hdagCl (fun h => by rw [hdirect] at h; cases h)
      hst2 ⟨hnext2, hsc2, hbt2, hnd2⟩ hpd2 hr2
  -- Phases 3a–3g (`whirBody_spec`):
  have htag3 : LeafTagLtRound sp.L s3.mem 0 := fun u hu => by
    have hge : 3468 ≤ sp.L.leafTag + u := by
      unfold H4MemLayout.leafTag H4MemLayout.roundFvs H4MemLayout.roundYs H4MemLayout.queries
        H4MemLayout.residual H4MemLayout.maxResidual H4MemLayout.gluedStart
        H4MemLayout.gluedY H4MemLayout.gluedCoeff H4MemLayout.maxGlued; omega
    rw [hkp2 _ hge, hkp1 _ hge]
    exact leafTagLtRound_of_zero hge1 u hu
  obtain ⟨whirPayload, hrootW, hwhirSpec⟩ :=
    whirBody_spec hs hpcs hv hmemEq hnoAlias hzSz htgtSz hdagTgt hdag.hWhirInitClaim
      hst3 hf3 htag3 hroot3 hz3 htgt3 hr3
  refine ⟨hvkEq, ?_⟩
  rcases hairSpec with hst | hairOk
  · exact Or.inl hst
  · rcases hwhirSpec with hst | hwhirOk
    · exact Or.inl hst
    · right
      refine ⟨packAirEnvelope (WhirMode.transparent.headerPrefix ++ airBody)
        (WhirMode.transparent.headerPrefix ++ whirPayload), ?_⟩
      have hszLt : 4 + airBody.size < 2 ^ 32 := airSection_size_lt hv.hmIn hairOk
      have hunp := unpackAirEnvelope_packAirEnvelope airBody whirPayload hszLt
      unfold verifyBoundHop3TransparentForProgWith
      simp only [hv.hmode, hv.hshape, hv.hcols, hcfgValid, bne_self_eq_false, Bool.not_true,
        Bool.false_or, Bool.false_eq_true, ↓reduceIte]
      rw [hunp, option_bind_some]; dsimp only
      have hairOk' : verifyAirSectionTransparentWith blake2bWhirOracle sp.p
          (hop3PubIoBytes innerVk claim) (hop3SignedPubEntries hop3Cfg innerVk claim)
          (WhirMode.transparent.headerPrefix ++ airBody) = some { root0, zWhir, targets } := by
        simpa [verifyAirSectionTransparentWith, airPubIoBytes, hdirect] using hairOk
      rw [hairOk', option_bind_some]; dsimp only
      rw [hrootW, option_bind_some]
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hwhirOk, Bool.not_true]; rfl

/-- **Complete Bridged `Hop 4b` Schedule Soundness (Phases `0..3g`):**
From ANY accepting `runWhirVerFsm` execution on `table` (matching `emitFullSchedule sp pcs` with
`sp.isBridged = true`, `sp.p = hop4M24TransParams preset`), proves:
1. Unconditional VK binding: `hop4aVkDigest64 preset innerVk hop3Vk = hop4aVk`.
2. Transparent `Hop 4a` envelope soundness: `ChStuckOnTape tape ∨ ∃ hop4aEnv, verifyBoundHop4TransparentForWhirVerWith blake2bWhirOracle cfg4a (hop4M24TransParams preset) innerVk claim hop3Vk hop4aEnv = true`! -/
theorem bridged_schedule_sound {sp : ScheduleParams} {pcs : SubPc}
    {preset : Hop4Preset} {cfg4a : WhirVerConfig} {innerVk claim hop3Vk hop4aVk : Digest64} {maxSteps : Nat}
    (hs : ScheduleSlices table sp pcs)
    (hpcs : pcs = SubPc.ofOffset sp.off)
    (hbridged : sp.isBridged = true)
    (hpEq : sp.p = hop4M24TransParams preset)
    (hv : ScheduleParamsValid sp)
    (hcfgValid : cfg4a.isValid = true)
    (hmemEq : memSize = sp.memSize)
    (hdag : BridgedHop4aDagSpec cfg4a sp.p innerVk claim hop3Vk tape.dagRegs)
    (hnoAlias : NoLeafAlias table (hop4PubIoMapOpt innerVk claim hop3Vk (some hop4aVk)) memSize tape sp.L pcs)
    (hrun : runWhirVerFsm table (hop4PubIoMapOpt innerVk claim hop3Vk (some hop4aVk)) memSize maxSteps tape = some true) :
    hop4aVkDigest64 preset innerVk hop3Vk = hop4aVk ∧
    (ChStuckOnTape tape ∨
      ∃ hop4aEnv : ByteArray,
        verifyBoundHop4TransparentForWhirVerWith blake2bWhirOracle cfg4a
          (hop4M24TransParams preset) innerVk claim hop3Vk hop4aEnv = true) := by
  -- Phase 0:
  obtain ⟨f1, s1, _, _, hst1, hnext1, hsc1, hbt1, hnd1, hge1, hr1⟩ :=
    phase0_spec hs (by rw [hpcs]; rfl) (by rw [hpcs]; rfl) hv.hb2Start (by rw [hbridged]; exact hdag.hConsts)
      (by subst hpcs; unfold SubPc.ofOffset ScheduleParams.off; rw [hbridged]; decide) hrun
  -- Phase 1:
  obtain ⟨hdagIn, hdagCl, hdagH3, _, hvkBr, f2, s2, _, _, hst2, hnext2, hsc2, hbt2, hnd2, hpd2, hkp1, hr2⟩ :=
    phase1_spec hs rfl (fun h => by rw [hbridged] at h; cases h) (fun _ => ⟨hop4aVk, rfl⟩)
      (by rw [hpcs]; rfl) (by rw [hpcs]; rfl) hv.hvkLen
      ⟨by subst hpcs; unfold SubPc.ofOffset ScheduleParams.off; rw [hbridged]; decide,
       by subst hpcs; unfold SubPc.ofOffset ScheduleParams.off; rw [hbridged]; decide,
       by subst hpcs; unfold SubPc.ofOffset ScheduleParams.off; rw [hbridged]; decide,
       by subst hpcs; unfold SubPc.ofOffset ScheduleParams.off; rw [hbridged]; decide,
       by subst hpcs; unfold SubPc.ofOffset ScheduleParams.off; rw [hbridged]; decide,
       by subst hpcs; unfold SubPc.ofOffset ScheduleParams.off; rw [hbridged]; decide,
       by subst hpcs; unfold SubPc.ofOffset ScheduleParams.off; rw [hbridged]; decide,
       by subst hpcs; unfold SubPc.ofOffset ScheduleParams.off; rw [hbridged]; decide,
       by subst hpcs; unfold SubPc.ofOffset ScheduleParams.off; rw [hbridged]; decide,
       by subst hpcs; unfold SubPc.ofOffset ScheduleParams.off; rw [hbridged]; decide,
       by subst hpcs; unfold SubPc.ofOffset ScheduleParams.off; rw [hbridged]; decide⟩
      hst1 hnext1 hsc1 hbt1 hnd1 hr1
  have hvkEq : hop4aVkDigest64 preset innerVk hop3Vk = hop4aVk :=
    (hvkBr preset hop4aVk hbridged hpEq rfl).symm
  -- Phases 2a–2d (`airSection_spec`):
  obtain ⟨airBody, root0, zWhir, targets, f3, s3, hzSz, htgtSz, _, _, hst3, hairSpec,
    hf3, hroot3, hz3, htgt3, hdagTgt, hkp2, hr3⟩ :=
    airSection_spec hs hpcs hv.hmode hv.hcols hv.hmIn hv.hseed4 hv.hseedLe
      (by rw [hbridged]; exact hdag) hdagIn hdagCl hdagH3
      hst2 ⟨hnext2, hsc2, hbt2, hnd2⟩ hpd2 hr2
  -- Phases 3a–3g (`whirBody_spec`):
  have htag3 : LeafTagLtRound sp.L s3.mem 0 := fun u hu => by
    have hge : 3468 ≤ sp.L.leafTag + u := by
      unfold H4MemLayout.leafTag H4MemLayout.roundFvs H4MemLayout.roundYs H4MemLayout.queries
        H4MemLayout.residual H4MemLayout.maxResidual H4MemLayout.gluedStart
        H4MemLayout.gluedY H4MemLayout.gluedCoeff H4MemLayout.maxGlued; omega
    rw [hkp2 _ hge, hkp1 _ hge]
    exact leafTagLtRound_of_zero hge1 u hu
  obtain ⟨whirPayload, hrootW, hwhirSpec⟩ :=
    whirBody_spec hs hpcs hv hmemEq hnoAlias hzSz htgtSz hdagTgt hdag.hWhirInitClaim
      hst3 hf3 htag3 hroot3 hz3 htgt3 hr3
  refine ⟨hvkEq, ?_⟩
  rcases hairSpec with hst | hairOk
  · exact Or.inl hst
  · rcases hwhirSpec with hst | hwhirOk
    · exact Or.inl hst
    · right
      refine ⟨packAirEnvelope (WhirMode.transparent.headerPrefix ++ airBody)
        (WhirMode.transparent.headerPrefix ++ whirPayload), ?_⟩
      have hszLt : 4 + airBody.size < 2 ^ 32 := airSection_size_lt hv.hmIn hairOk
      have hunp := unpackAirEnvelope_packAirEnvelope airBody whirPayload hszLt
      unfold verifyBoundHop4TransparentForWhirVerWith
      rw [← hpEq]
      simp only [hv.hmode, hv.hshape, hv.hcols, hcfgValid, bne_self_eq_false, Bool.not_true,
        Bool.false_or, Bool.false_eq_true, ↓reduceIte]
      rw [hunp, option_bind_some]; dsimp only
      have hairOk' : verifyWhirVerAirSectionTransparentWith blake2bWhirOracle cfg4a.phaseTable sp.p
          (hop4PubIoBytesOpt innerVk claim hop3Vk none)
          (hop4WhirVerSignedPubEntriesOpt cfg4a innerVk claim hop3Vk none)
          (WhirMode.transparent.headerPrefix ++ airBody) = some { root0, zWhir, targets } := by
        simpa [verifyWhirVerAirSectionTransparentWith, airPubIoBytes, hop4PubIoBytes, hop4PubIoBytesOpt,
          hop4WhirVerSignedPubEntriesOpt, hop4WhirVerSignedPubEntries, hbridged] using hairOk
      rw [hairOk', option_bind_some]; dsimp only
      rw [hrootW, option_bind_some]
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hwhirOk, Bool.not_true]; rfl

end WhirBodyFsm

end Cryptix.CertiWHIR.Exec.WhirVerSchedule

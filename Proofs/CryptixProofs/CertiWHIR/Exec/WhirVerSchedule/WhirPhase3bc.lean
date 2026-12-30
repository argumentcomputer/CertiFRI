import CryptixProofs.CertiWHIR.Exec.WhirVerSchedule.WhirPhase3a

/-!
# WHIR Phases 3b & 3c (`WhirPhase3bc`)

Proves exact Hoare specs for:
1. `phase3b_spec` (`emitPhase3b` round body `b + 1 → pcs.phase3c`): loads per-round tables
   (`rCurQ`, `rCurLl`, `rCurTwoLl`, `rCurRemBits`, `rCurFs`), executes `k = 3` deg-2 sumcheck
   rounds (`runSumcheckRoundsWith blake2bWhirOracle ... 3`) writing `roundAlphas[0..2]` and
   appending to `allAlphas`, and either reads+observes `nextRoot` + 2 OOD samples (non-final)
   or reads+observes `sp.resLen` residual coefficients (final).
2. `phase3c_spec` (`emitPhase3c`, `pcs.phase3c → pcs.phase3d`): flushes challenger, verifies
   `whirPow` PoW (`checkRoundPowWith blake2bWhirOracle ... sp.qpow`), observes the PoW digest,
   and runs `whir_q_loop` (`qCount` calls to `chSampU64` + `q_rem_loop` quotient range check
   `t1 < 2 ^ (32 - ll)` + `queries[i] := wLo - t1 * 2 ^ ll`).
3. `query_div_mod_recover` & `sampleQueryIndicesWith_of_words`: deferred Euclidean-division
   bridge proving that once `verifyMdag` + `whir_map_loop` supply `qs[i] < 2 ^ ll` matching
   `queries[i]`, the array `qs` equals the exact output of `sampleQueryIndicesWith` bit-for-bit!
-/

set_option autoImplicit false

namespace Cryptix.CertiWHIR.Exec.WhirVerSchedule

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7 Cryptix.CertiWHIR
  Cryptix.CertiWHIR.Ext5Air Cryptix.CertiWHIR.Blake2b512Air Cryptix.CertiWHIR.Hop4Air
  Cryptix.CertiWHIR.Hop3Air Cryptix.CertiWHIR.Exec.Ext5AirSound

section Phase3bc

variable {table : Array PhaseEntry} {pubIo : PubIoMap} {memSize : Nat} {tape : FsmTape}

/-! ## 1. Algebraic Bridges for PoW & Deferred Query Euclidean Division -/

/-- Single-block 72-byte `BLAKE2b-512` `whirPow` digest equality (`domId = 6`). -/
theorem pow_hash_eq (nonce : Goldilocks) (st : Digest64) :
    let blk : Blake2b.Block :=
      ⟨nonce.val, st.w0, st.w1, st.w2, st.w3, st.w4, st.w5, st.w6, st.w7, 0, 0, 0, 0, 0, 0, 0⟩
    Blake2b.compress (blake2bDomainH0 6) blk 72 0 true =
      Blake2bDomain.whirPow.hashBytes (pushDigest64 (pushU64LE ByteArray.empty nonce.val) st) := by
  intro blk
  have hdom : blake2bDomainH0 6 = Blake2bDomain.whirPow.initState := rfl
  set ws : List UInt64 := [nonce.val, st.w0, st.w1, st.w2, st.w3, st.w4, st.w5, st.w6, st.w7]
  have hmsg : pushDigest64 (pushU64LE ByteArray.empty nonce.val) st = pushWords64 ws := by
    rw [pushDigest64_eq_append, pushU64LE_eq_pushWord64,
      show LittleEndian.pushWord64 ByteArray.empty nonce.val = pushWords64 [nonce.val] from rfl,
      ← pushWords64_append]; rfl
  rw [hdom, hmsg]
  have hsz : (pushWords64 ws).size = 72 := by rw [pushWords64_size]; rfl
  have hb0 : Blake2b.bytesBlock (pushWords64 ws) (128 * 0) = blk := by
    rw [bytesBlock_pushWords64]; rfl
  have hch := hashWithInit_of_chain (h0 := Blake2bDomain.whirPow.initState)
    (acc := pushWords64 ws) (q := 0) (finalBlk := blk)
    (by rw [hsz]; decide) (fun h => by omega) (fun _ => by rw [hsz]) (fun h => by omega) (fun _ => hb0.symm)
  rw [hsz] at hch
  have h72 : (72 : Nat).toUInt64 = 72 := rfl
  simp only [↓reduceIte] at hch
  rw [h72] at hch
  dsimp only [Blake2bDomain.hashBytes]
  exact hch

/-- Bitwise mask identity for `0 < bits ≤ 32`: `w &&& ((1 <<< bits) - 1) = w % 2 ^ bits`. -/
theorem uint64_and_pow2_sub_one (w : UInt64) {bits : Nat} (hpos : 0 < bits) (hle : bits ≤ 32) :
    (w &&& ((1 : UInt64) <<< bits.toUInt64 - 1)).toNat = w.toNat % 2 ^ bits := by
  have hpowLt : 2 ^ bits < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) hle) (by decide)
  have hpowPos : 0 < 2 ^ bits := Nat.two_pow_pos bits
  have hmod64 : bits % 64 = bits := Nat.mod_eq_of_lt (by omega)
  have hsh : ((1 : UInt64) <<< bits.toUInt64).toNat = 2 ^ bits := by
    rw [UInt64.toNat_shiftLeft]
    have hbN : bits.toUInt64.toNat = bits :=
      Nat.mod_eq_of_lt (show bits < UInt64.size by unfold UInt64.size; omega)
    rw [hbN, hmod64, UInt64.toNat_one, Nat.shiftLeft_eq, one_mul, Nat.mod_eq_of_lt hpowLt]
  have h1le : (1 : UInt64) ≤ (1 : UInt64) <<< bits.toUInt64 := by
    rw [UInt64.le_iff_toNat_le, hsh, UInt64.toNat_one]; exact hpowPos
  have hmask : (((1 : UInt64) <<< bits.toUInt64) - 1).toNat = 2 ^ bits - 1 := by
    rw [UInt64.toNat_sub_of_le _ _ h1le, hsh, UInt64.toNat_one]
  rw [UInt64.toNat_and, hmask, Nat.and_two_pow_sub_one_eq_mod]

/-- If `0 < bits ≤ 32` and `2 ^ bits ∣ d.w0.toNat % 2 ^ 32`, then `checkPowDigest bits d = true`. -/
theorem checkPowDigest_of_dvd_lo32 {bits : Nat} {d : Digest64}
    (hpos : 0 < bits) (hle : bits ≤ 32) (hdvd : 2 ^ bits ∣ d.w0.toNat % 2 ^ 32) :
    checkPowDigest bits d = true := by
  unfold checkPowDigest
  have hne0 : (bits == 0) = false := beq_false_of_ne (by omega)
  have hlt64 : ¬(bits ≥ 64) := by omega
  simp only [hne0, Bool.false_eq_true, hlt64, ↓reduceIte, beq_iff_eq]
  rw [← @UInt64.ofNat_toNat (d.w0 &&& _), ← @UInt64.ofNat_toNat 0]
  congr 1
  rw [uint64_and_pow2_sub_one d.w0 hpos hle]
  have hdvd32 : 2 ^ bits ∣ 2 ^ 32 := Nat.pow_dvd_pow 2 hle
  have hmod : d.w0.toNat % 2 ^ bits = (d.w0.toNat % 2 ^ 32) % 2 ^ bits :=
    (Nat.mod_mod_of_dvd d.w0.toNat hdvd32).symm
  rw [hmod, Nat.mod_eq_zero_of_dvd hdvd, UInt64.toNat_zero]

/-- Deferred Euclidean-division query recovery:
Phase 3c checks `t1 < 2 ^ (32 - ll)` and stores `queries[i] := (w % 2 ^ 32) - t1 * 2 ^ ll` in `Fp`;
once `verifyMdag` + `whir_map_loop` supply `q < 2 ^ ll` with `queries[i] = Goldilocks.ofNat q`,
no wraparound modulo `p = 2^64 - 2^32 + 1` is possible, forcing `q = (w &&& mask).toNat`! -/
theorem query_div_mod_recover {ll t1 q : Nat} {w : UInt64}
    (hll : ll ≤ 32) (ht1 : t1 < 2 ^ (32 - ll)) (hq : q < 2 ^ ll)
    (heq : (Goldilocks.ofNat (w.toNat % 2 ^ 32)).sub
        ((Goldilocks.ofNat t1).mul (Goldilocks.ofNat (2 ^ ll))) = Goldilocks.ofNat q) :
    q = (w &&& (if ll == 0 then (0 : UInt64) else ((1 : UInt64) <<< ll.toUInt64) - 1)).toNat := by
  have hpowMul : 2 ^ (32 - ll) * 2 ^ ll = 2 ^ 32 := by
    rw [← Nat.pow_add, Nat.sub_add_cancel hll]
  have hprod : t1 * 2 ^ ll + q < 2 ^ 32 := by
    have h1 : (t1 + 1) * 2 ^ ll ≤ 2 ^ (32 - ll) * 2 ^ ll := Nat.mul_le_mul_right _ ht1
    rw [Nat.add_mul, one_mul, hpowMul] at h1; omega
  have hwLo : w.toNat % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hsumEq : (Goldilocks.ofNat (w.toNat % 2 ^ 32)) = Goldilocks.ofNat (t1 * 2 ^ ll + q) := by
    apply toZMod_injective
    have hz := congrArg Goldilocks.toZMod heq
    rw [gl_toZMod_sub, gl_toZMod_mul, toZMod_ofNat, toZMod_ofNat, toZMod_ofNat, toZMod_ofNat] at hz
    rw [toZMod_ofNat, toZMod_ofNat]; push_cast
    have hz' : ((w.toNat % 2 ^ 32 : Nat) : ZMod Goldilocks.order) =
        ((t1 : Nat) : ZMod Goldilocks.order) * ((2 ^ ll : Nat) : ZMod Goldilocks.order) +
        ((q : Nat) : ZMod Goldilocks.order) := eq_add_of_sub_eq' (by simpa [add_comm] using hz)
    simpa [add_comm] using hz'
  have hnatEq : w.toNat % 2 ^ 32 = t1 * 2 ^ ll + q := by
    have := congrArg Goldilocks.toNat hsumEq
    rw [gl_toNat_ofNat_lt (by unfold Goldilocks.order; omega),
      gl_toNat_ofNat_lt (by unfold Goldilocks.order; omega)] at this
    exact this
  have hqMod : q = w.toNat % 2 ^ ll := by
    have h1 : (w.toNat % 2 ^ 32) % 2 ^ ll = q := by
      rw [hnatEq, Nat.mul_add_mod_of_lt hq]
    have h2 : (w.toNat % 2 ^ 32) % 2 ^ ll = w.toNat % 2 ^ ll :=
      Nat.mod_mod_of_dvd w.toNat (Nat.pow_dvd_pow 2 hll)
    omega
  by_cases h0 : ll = 0
  · subst h0; simp only [beq_self_eq_true, ↓reduceIte, UInt64.and_zero, UInt64.toNat_zero]; simp at hq; omega
  · simp only [beq_false_of_ne h0, Bool.false_eq_true, ↓reduceIte]
    rw [uint64_and_pow2_sub_one w (by omega) hll, hqMod]

/-- Pure `count`-word sampler matching the `chSampleU64With` stream of `sampleQueryIndicesWith`. -/
def sampleQueryWords (ch : V7Challenger) (count : Nat) : V7Challenger × Array UInt64 :=
  Id.run do
    let mut cur := ch
    let mut out := Array.mkEmpty count
    for _ in [0:count] do
      let (next, w) := chSampleU64With blake2bWhirOracle cur
      cur := next
      out := out.push w
    return (cur, out)

private theorem forIn_id_range'_shift {α : Type} (f : α → α) :
    ∀ (m start : Nat) (init : α),
      Id.run (forIn (m := Id) (List.range' start m 1) init (fun _ st => pure (.yield (f st)))) =
      Id.run (forIn (m := Id) (List.range' 0 m 1) init (fun _ st => pure (.yield (f st))))
  | 0, _, _ => rfl
  | m + 1, start, init => by
    rw [List.range'_succ, List.range'_succ]
    simp only [List.forIn_cons, pure_bind]
    exact (forIn_id_range'_shift f m (start + 1) (f init)).trans
      (forIn_id_range'_shift f m 1 (f init)).symm

private theorem sampleQueryWords_run_eq (ch : V7Challenger) (count : Nat) :
    sampleQueryWords ch count =
      Id.run (forIn (m := Id) (List.range' 0 count 1) (ch, #[]) (fun _ s =>
        let p := chSampleU64With blake2bWhirOracle s.1
        pure (.yield (p.1, s.2.push p.2)))) := by
  unfold sampleQueryWords; dsimp only
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have hrg : List.range' [0:count].start [0:count].size [0:count].step = List.range' 0 count 1 := by
    simp [Std.Legacy.Range.size]
  rw [hrg, Array.mkEmpty_eq]; rfl

theorem sampleQueryWords_size (ch : V7Challenger) (count : Nat) :
    (sampleQueryWords ch count).2.size = count := by
  rw [sampleQueryWords_run_eq]
  have hsz : ∀ (xs : List Nat) (st : V7Challenger × Array UInt64),
      (Id.run (forIn (m := Id) xs st (fun _ s =>
        let p := chSampleU64With blake2bWhirOracle s.1
        pure (.yield (p.1, s.2.push p.2))))).2.size = st.2.size + xs.length := by
    intro xs; induction xs with
    | nil => intro st; simp
    | cons _ tl ih =>
      intro st; simp only [List.forIn_cons, pure_bind]
      rw [ih, Array.size_push, List.length_cons]; omega
  simpa using hsz (List.range' 0 count 1) (ch, #[])

/-- Pure `forIn [0:count]` step correspondence: if `ws` is generated by `sampleQueryWords` and
`qs[i] = (ws[i] &&& mask).toNat` for all `i < count`, then `sampleQueryIndicesWith` returns `some (ch', qs)`. -/
theorem sampleQueryIndicesWith_of_words {ch ch' : V7Challenger} {ll count : Nat}
    {ws : Array UInt64} {qs : Array Nat}
    (hll : ll < 64)
    (hwords : sampleQueryWords ch count = (ch', ws))
    (hqsSz : qs.size = count)
    (hmask : ∀ i (_ : i < count) (hiw : i < ws.size) (hiq : i < qs.size),
      qs[i]'hiq = ((ws[i]'hiw) &&& (if ll == 0 then (0 : UInt64) else ((1 : UInt64) <<< ll.toUInt64) - 1)).toNat) :
    sampleQueryIndicesWith blake2bWhirOracle ch ll count = some (ch', qs) := by
  let mask : UInt64 := if ll == 0 then 0 else (1 <<< ll.toUInt64) - 1
  have hszRun : ∀ (ys : List Nat) (c1 : V7Challenger) (acc : Array UInt64),
      (Id.run (forIn (m := Id) ys (c1, acc) (fun _ s =>
        let p' := chSampleU64With blake2bWhirOracle s.1
        pure (.yield (p'.1, s.2.push p'.2))))).2.size = acc.size + ys.length := by
    intro ys; induction ys with
    | nil => intro _ _; simp
    | cons _ t ih => intro c1 acc; simp only [List.forIn_cons, pure_bind]; rw [ih, Array.size_push, List.length_cons]; omega
  have hgetRun : ∀ (ys : List Nat) (c1 : V7Challenger) (acc : Array UInt64) (j : Nat) (hj : j < acc.size),
      (Id.run (forIn (m := Id) ys (c1, acc) (fun _ s =>
        let p' := chSampleU64With blake2bWhirOracle s.1
        pure (.yield (p'.1, s.2.push p'.2))))).2[j]'(by rw [hszRun]; omega) = acc[j]'hj := by
    intro ys; induction ys with
    | nil => intro _ _ _ _; rfl
    | cons _ t ih =>
      intro c1 acc j hj; simp only [List.forIn_cons, pure_bind]
      rw [ih _ _ j (by simp; omega), Array.getElem_push_lt hj]
  have hgen : ∀ (xs : List Nat) (c0 : V7Challenger) (wAcc : Array UInt64) (qAcc : Array Nat),
      let rW := Id.run (forIn (m := Id) xs (c0, wAcc) (fun _ s =>
        let p := chSampleU64With blake2bWhirOracle s.1
        pure (.yield (p.1, s.2.push p.2))))
      let rQ := Id.run (forIn (m := Id) xs (c0, qAcc) (fun _ s =>
        let p := chSampleU64With blake2bWhirOracle s.1
        pure (.yield (p.1, s.2.push (p.2 &&& mask).toNat))))
      rQ.1 = rW.1 ∧ rQ.2 = qAcc ++ (rW.2.extract wAcc.size rW.2.size).map (fun w => (w &&& mask).toNat) := by
    intro xs; induction xs with
    | nil =>
      intro c0 wAcc qAcc; simp
    | cons _ tl ih =>
      intro c0 wAcc qAcc
      dsimp only
      simp only [List.forIn_cons, pure_bind]
      set p := chSampleU64With blake2bWhirOracle c0
      have hsub := ih p.1 (wAcc.push p.2) (qAcc.push (p.2 &&& mask).toNat)
      dsimp only at hsub
      refine ⟨hsub.1, ?_⟩
      rw [hsub.2]
      set rW := Id.run (forIn (m := Id) tl (p.1, wAcc.push p.2) (fun _ s =>
        let p' := chSampleU64With blake2bWhirOracle s.1
        pure (.yield (p'.1, s.2.push p'.2))))
      have hszW : rW.2.size = wAcc.size + 1 + tl.length := by
        have h := hszRun tl p.1 (wAcc.push p.2)
        rw [Array.size_push] at h; exact h
      have hgetW : rW.2[wAcc.size]'(by omega) = p.2 := by
        have h := hgetRun tl p.1 (wAcc.push p.2) wAcc.size (by simp)
        rw [Array.getElem_push_eq] at h; exact h
      apply Array.ext
      · simp only [Array.size_append, Array.size_push, Array.size_map, Array.size_extract]; omega
      · intro i hi1 hi2
        by_cases hlt : i < qAcc.size
        · rw [Array.getElem_append_left (by simp; omega), Array.getElem_push_lt hlt,
            Array.getElem_append_left hlt]
        · by_cases heq : i = qAcc.size
          · subst heq
            rw [Array.getElem_append_left (by simp), Array.getElem_push_eq,
              Array.getElem_append_right (le_refl _)]
            simp only [Nat.sub_self, Array.getElem_map, Array.getElem_extract, Nat.add_zero, hgetW]
          · rw [Array.getElem_append_right (by simp; omega), Array.getElem_append_right (by omega)]
            simp only [Array.size_push, Array.getElem_map, Array.getElem_extract]
            have hbound : wAcc.size + 1 + (i - (qAcc.size + 1)) = wAcc.size + (i - qAcc.size) := by omega
            simp only [hbound]
  unfold sampleQueryIndicesWith; dsimp only
  simp only [show ¬(ll ≥ 64) by omega, ↓reduceIte]
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have hrg : List.range' [0:count].start [0:count].size [0:count].step = List.range' 0 count 1 := by
    simp [Std.Legacy.Range.size]
  rw [hrg, Array.mkEmpty_eq]
  have h1 := hgen (List.range' 0 count 1) ch #[] #[]
  dsimp only at h1
  rw [sampleQueryWords_run_eq] at hwords
  let rW := Id.run (forIn (m := Id) (List.range' 0 count 1) (ch, #[]) (fun _ s =>
    let p := chSampleU64With blake2bWhirOracle s.1
    pure (.yield (p.1, s.2.push p.2))))
  have hchEq : rW.1 = ch' := congrArg Prod.fst hwords
  have hwsEq : rW.2 = ws := congrArg Prod.snd hwords
  have hwsSz : ws.size = count := by
    have := sampleQueryWords_size ch count
    rw [sampleQueryWords_run_eq] at this; rw [← hwsEq]; exact this
  have hqArr : (#[] ++ (rW.2.extract (#[] : Array UInt64).size rW.2.size).map (fun w => (w &&& mask).toNat)) = qs := by
    rw [hwsEq, Array.empty_append, Array.size_empty, array_extract_zero_size]
    apply Array.ext
    · rw [Array.size_map, hwsSz, hqsSz]
    · intro i hi1 hi2
      rw [Array.getElem_map]
      exact (hmask i (by omega) (by omega) hi2).symm
  show some (Id.run (forIn (m := Id) (List.range' 0 count 1) (ch, #[]) (fun _ s =>
    let p := chSampleU64With blake2bWhirOracle s.1
    pure (.yield (p.1, s.2.push (p.2 &&& mask).toNat))))) = some (ch', qs)
  congr 1; exact Prod.ext (h1.1.trans hchEq) (h1.2.trans hqArr)

/-! ## 2. Phase 3b Peeling & Sumcheck / Residual Helpers -/

/-- Decomposed instruction slices for `emitPhase3b` (`47` instructions at `pcs.phase3b`). -/
structure Phase3bSlices (table : Array PhaseEntry) (sp : ScheduleParams) (pcs : SubPc) : Prop where
  hHead   : PhaseSlice table pcs.phase3b (seqEmit pcs.phase3b
    [ iStoreImm H4MemLayout.rCur 0,
      iLoadA0 H4MemLayout.rCur, iBrEq sp.numRounds (pcs.phase3g + 58),
      iOp opMLoadE H4MemLayout.rQ 1 0, iStoreE H4MemLayout.rCurQ,
      iOp opMLoadE H4MemLayout.rLl 1 0, iStoreE H4MemLayout.rCurLl,
      iOp opMLoadE H4MemLayout.rTwoLl 1 0, iStoreE H4MemLayout.rCurTwoLl,
      iOp opMLoadE H4MemLayout.rRemBits 1 0, iStoreE H4MemLayout.rCurRemBits,
      iOp opMLoadE H4MemLayout.rFs 1 0, iStoreE H4MemLayout.rCurFs,
      iStoreImm H4MemLayout.i0 0 ])
  hScHead : PhaseSlice table (pcs.phase3b + 14) (seqEmit (pcs.phase3b + 14)
    [ iLoadA0 H4MemLayout.i0, iBrEq 3 (pcs.phase3b + 27),
      iStoreImm H4MemLayout.arg0 2, iCall H4MemLayout.raL0 pcs.whirScRnd ])
  hScStR  : PhaseSlice table (pcs.phase3b + 18) (seqEmit (pcs.phase3b + 18)
    (iStoreIdxFrom H4MemLayout.roundAlphas H4MemLayout.i0 H4MemLayout.ret0))
  hScStA  : PhaseSlice table (pcs.phase3b + 21) (seqEmit (pcs.phase3b + 21)
    (iStoreIdxFrom H4MemLayout.allAlphas H4MemLayout.allAlphasLen H4MemLayout.ret0))
  hScIncA : PhaseSlice table (pcs.phase3b + 24) (seqEmit (pcs.phase3b + 24)
    [ iOp opChStoreA0 H4MemLayout.allAlphasLen 0 1 ])
  hScIncI : PhaseSlice table (pcs.phase3b + 25) (seqEmit (pcs.phase3b + 25)
    (iIncMemTo H4MemLayout.i0 (pcs.phase3b + 14)))
  hNonFin : PhaseSlice table (pcs.phase3b + 27) (seqEmit (pcs.phase3b + 27)
    [ iLoadA0 H4MemLayout.rCur, iBrEq (sp.numRounds - 1) (pcs.phase3b + 35),
      iStoreImm H4MemLayout.arg0 H4MemLayout.nextRootW, iCall H4MemLayout.raL0 pcs.readDigW8,
      iStoreImm H4MemLayout.arg0 H4MemLayout.nextRootW, iCall H4MemLayout.raL0 pcs.chObsW8,
      iCall H4MemLayout.raL0 pcs.sampReadOod, iJmp pcs.phase3c,
      iStoreImm H4MemLayout.i0 0,
      iLoadA0 H4MemLayout.i0, iBrEq sp.resLen (pcs.phase3b + 43),
      iCall H4MemLayout.raL0 pcs.readExt5 ])
  hResSt  : PhaseSlice table (pcs.phase3b + 39) (seqEmit (pcs.phase3b + 39)
    (iStoreIdxFrom H4MemLayout.residual H4MemLayout.i0 H4MemLayout.ret0))
  hResEnd : PhaseSlice table (pcs.phase3b + 42) (seqEmit (pcs.phase3b + 42)
    [ iOpTo opChStoreA0 H4MemLayout.i0 0 1 (pcs.phase3b + 36),
      iStoreImm H4MemLayout.arg0 8, iStoreImm H4MemLayout.arg1 H4MemLayout.residual,
      iStoreImm H4MemLayout.arg2 sp.resLen, iCall H4MemLayout.raL0 pcs.chObsExt5 ])

theorem peel_phase3b {sp : ScheduleParams} {pcs : SubPc}
    (h3b : PhaseSlice table pcs.phase3b (emitPhase3b sp pcs)) :
    Phase3bSlices table sp pcs := by
  unfold emitPhase3b at h3b
  simp only [List.append_assoc] at h3b
  obtain ⟨hHead, h1⟩ := phaseSlice_seqEmit_split (xs :=
    [ iStoreImm H4MemLayout.rCur 0,
      iLoadA0 H4MemLayout.rCur, iBrEq sp.numRounds (pcs.phase3g + 58),
      iOp opMLoadE H4MemLayout.rQ 1 0, iStoreE H4MemLayout.rCurQ,
      iOp opMLoadE H4MemLayout.rLl 1 0, iStoreE H4MemLayout.rCurLl,
      iOp opMLoadE H4MemLayout.rTwoLl 1 0, iStoreE H4MemLayout.rCurTwoLl,
      iOp opMLoadE H4MemLayout.rRemBits 1 0, iStoreE H4MemLayout.rCurRemBits,
      iOp opMLoadE H4MemLayout.rFs 1 0, iStoreE H4MemLayout.rCurFs,
      iStoreImm H4MemLayout.i0 0 ]) h3b
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd] at h1
  obtain ⟨hScHead, h2⟩ := phaseSlice_seqEmit_split (xs :=
    [ iLoadA0 H4MemLayout.i0, iBrEq 3 (pcs.phase3b + 27),
      iStoreImm H4MemLayout.arg0 2, iCall H4MemLayout.raL0 pcs.whirScRnd ]) h1
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.add_assoc] at h2
  obtain ⟨hScStR, h3⟩ := phaseSlice_seqEmit_split h2
  simp only [iStoreIdxFrom_len, Nat.add_assoc, Nat.reduceAdd] at h3
  obtain ⟨hScStA, h4⟩ := phaseSlice_seqEmit_split h3
  simp only [iStoreIdxFrom_len, Nat.add_assoc, Nat.reduceAdd] at h4
  obtain ⟨hScIncA, h5⟩ := phaseSlice_seqEmit_split (xs :=
    [ iOp opChStoreA0 H4MemLayout.allAlphasLen 0 1 ]) h4
  simp only [List.length_cons, List.length_nil, Nat.add_assoc, Nat.reduceAdd] at h5
  obtain ⟨hScIncI, h6⟩ := phaseSlice_seqEmit_split h5
  simp only [iIncMemTo_len, Nat.add_assoc, Nat.reduceAdd] at h6
  obtain ⟨hNonFin, h7⟩ := phaseSlice_seqEmit_split (xs :=
    [ iLoadA0 H4MemLayout.rCur, iBrEq (sp.numRounds - 1) (pcs.phase3b + 35),
      iStoreImm H4MemLayout.arg0 H4MemLayout.nextRootW, iCall H4MemLayout.raL0 pcs.readDigW8,
      iStoreImm H4MemLayout.arg0 H4MemLayout.nextRootW, iCall H4MemLayout.raL0 pcs.chObsW8,
      iCall H4MemLayout.raL0 pcs.sampReadOod, iJmp pcs.phase3c,
      iStoreImm H4MemLayout.i0 0,
      iLoadA0 H4MemLayout.i0, iBrEq sp.resLen (pcs.phase3b + 43),
      iCall H4MemLayout.raL0 pcs.readExt5 ]) h6
  simp only [List.length_cons, List.length_nil, Nat.add_assoc, Nat.reduceAdd] at h7
  obtain ⟨hResSt, hResEnd⟩ := phaseSlice_seqEmit_split h7
  simp only [iStoreIdxFrom_len, Nat.add_assoc, Nat.reduceAdd] at hResEnd
  exact ⟨hHead, hScHead, hScStR, hScStA, hScIncA, hScIncI, hNonFin, hResSt, hResEnd⟩

/-- `whir_r_sc` (`b + 14 .. b + 26 → b + 27`): runs `k = 3` deg-2 `whirScRnd` rounds,
writing `roundAlphas[0..2]` and appending `allAlphas[allLen0..allLen0+2]`, matching
`runSumcheckRoundsWith blake2bWhirOracle cur (pend0.apply ch0) cl0 3` bit-for-bit! -/
private theorem phase3b_scLoop_k3 {sp : ScheduleParams} {pcs : SubPc} {allLen0 fuel : Nat}
    {ch0 : V7Challenger} {pend0 : ChPend} {cl0 : GoldilocksExt5}
    {allAcc0 : Array GoldilocksExt5} {s : FsmState}
    (hs : ScheduleSlices table sp pcs)
    (h3b : Phase3bSlices table sp pcs)
    (hpcs : pcs = SubPc.ofOffset sp.off)
    (hallSz : allAcc0.size = allLen0) (hallLe : allLen0 + 3 ≤ 32)
    (hst : s.st = pcs.phase3b + 14)
    (hf : CoreFrame sp s)
    (hch : ChMemInv ch0 pend0 s)
    (hi0 : (s.mem H4MemLayout.i0).c0 = Goldilocks.ofNat 0)
    (hallLen : (s.mem H4MemLayout.allAlphasLen).c0 = Goldilocks.ofNat allLen0)
    (hcl : s.mem H4MemLayout.claim = cl0)
    (hallMem : MemHasExt5Array s.mem H4MemLayout.allAlphas allAcc0)
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true) :
    ∃ (scBytes : ByteArray) (chF : V7Challenger) (roundAlphas : Array GoldilocksExt5)
      (clF : GoldilocksExt5) (f' : Nat) (s' : FsmState),
      roundAlphas.size = 3 ∧ f' < fuel ∧ s.step < s'.step ∧ s'.st = pcs.phase3b + 27 ∧
      (ChStuckOnTape tape ∨
        ∀ (cur : TwoCursor) (rest : ByteArray), HasFrontPrefix cur (scBytes ++ rest) →
          runSumcheckRoundsWith blake2bWhirOracle cur (pend0.apply ch0) cl0 3 =
            some ({ cur with front := cur.front + scBytes.size }, chF, clF, roundAlphas) ∧
          HasFrontPrefix { cur with front := cur.front + scBytes.size } rest) ∧
      (s'.mem H4MemLayout.allAlphasLen).c0 = Goldilocks.ofNat (allLen0 + 3) ∧
      MemHasExt5Array s'.mem H4MemLayout.roundAlphas roundAlphas ∧
      MemHasExt5Array s'.mem H4MemLayout.allAlphas (allAcc0 ++ roundAlphas) ∧
      s'.mem H4MemLayout.claim = clF ∧
      ChMemInv chF .empty s' ∧ CoreFrame sp s' ∧
      MemKept s.mem s'.mem (fun a => ChUnchanged a ∧
        a ≠ H4MemLayout.raL0 ∧ a ≠ H4MemLayout.raL1 ∧ a ≠ H4MemLayout.raL2 ∧
        a ≠ H4MemLayout.arg0 ∧ a ≠ H4MemLayout.arg1 ∧ a ≠ H4MemLayout.arg2 ∧
        a ≠ H4MemLayout.ret0 ∧ a ≠ H4MemLayout.tmpSt ∧ a ≠ H4MemLayout.claim ∧
        a ≠ H4MemLayout.i0 ∧ a ≠ H4MemLayout.allAlphasLen ∧
        a ≠ H4MemLayout.t5 ∧ a ≠ H4MemLayout.t6 ∧ a ≠ H4MemLayout.t7 ∧
        a ≠ H4MemLayout.subI0 ∧ a ≠ H4MemLayout.subI2 ∧
        a ≠ H4MemLayout.subT0 ∧ a ≠ H4MemLayout.subT1 ∧ a ≠ H4MemLayout.subT2 ∧
        ¬(H4MemLayout.scCoeffs ≤ a ∧ a < H4MemLayout.scCoeffs + 6) ∧
        ¬(H4MemLayout.allAlphas ≤ a ∧ a < H4MemLayout.allAlphas + 32) ∧
        ¬(H4MemLayout.roundAlphas ≤ a ∧ a < H4MemLayout.roundAlphas + 8)) ∧
      runWhirVerFsmFuel table pubIo memSize tape f' s' = some true := by
  have hbLt : pcs.phase3b + 47 < Goldilocks.order := by
    subst hpcs; unfold SubPc.ofOffset ScheduleParams.off; cases sp.isBridged <;> decide
  let keep : Nat → Prop := fun a => ChUnchanged a ∧
    a ≠ H4MemLayout.raL0 ∧ a ≠ H4MemLayout.raL1 ∧ a ≠ H4MemLayout.raL2 ∧
    a ≠ H4MemLayout.arg0 ∧ a ≠ H4MemLayout.arg1 ∧ a ≠ H4MemLayout.arg2 ∧
    a ≠ H4MemLayout.ret0 ∧ a ≠ H4MemLayout.tmpSt ∧ a ≠ H4MemLayout.claim ∧
    a ≠ H4MemLayout.i0 ∧ a ≠ H4MemLayout.allAlphasLen ∧
    a ≠ H4MemLayout.t5 ∧ a ≠ H4MemLayout.t6 ∧ a ≠ H4MemLayout.t7 ∧
    a ≠ H4MemLayout.subI0 ∧ a ≠ H4MemLayout.subI2 ∧
    a ≠ H4MemLayout.subT0 ∧ a ≠ H4MemLayout.subT1 ∧ a ≠ H4MemLayout.subT2 ∧
    ¬(H4MemLayout.scCoeffs ≤ a ∧ a < H4MemLayout.scCoeffs + 6) ∧
    ¬(H4MemLayout.allAlphas ≤ a ∧ a < H4MemLayout.allAlphas + 32) ∧
    ¬(H4MemLayout.roundAlphas ≤ a ∧ a < H4MemLayout.roundAlphas + 8)
  have hloop : ∀ (rem : Nat) (hrem : rem ≤ 3) {fL : Nat} {sL : FsmState}
      {chL : V7Challenger} {pendL : ChPend} {clL : GoldilocksExt5} {rAcc : Array GoldilocksExt5},
      sL.st = pcs.phase3b + 14 → rAcc.size = 3 - rem →
      CoreFrame sp sL → ChMemInv chL pendL sL →
      (sL.mem H4MemLayout.i0).c0 = Goldilocks.ofNat (3 - rem) →
      (sL.mem H4MemLayout.allAlphasLen).c0 = Goldilocks.ofNat (allLen0 + (3 - rem)) →
      sL.mem H4MemLayout.claim = clL →
      MemHasExt5Array sL.mem H4MemLayout.roundAlphas rAcc →
      MemHasExt5Array sL.mem H4MemLayout.allAlphas (allAcc0 ++ rAcc) →
      runWhirVerFsmFuel table pubIo memSize tape fL sL = some true →
      ∃ (bs : ByteArray) (chF : V7Challenger) (rTail : Array GoldilocksExt5)
        (clF : GoldilocksExt5) (fF : Nat) (sF : FsmState),
        rTail.size = rem ∧ fF < fL ∧ sL.step < sF.step ∧ sF.st = pcs.phase3b + 27 ∧
        (ChStuckOnTape tape ∨
          ∀ (cur : TwoCursor) (rest : ByteArray), HasFrontPrefix cur (bs ++ rest) →
            forIn (m := Option) [0:rem] (cur, pendL.apply chL, clL, rAcc)
              (fun _ st => do
                let (c', t', α, nextClaim) ← recvSumcheckPolyWith blake2bWhirOracle 2 st.2.2.1 st.1 st.2.1
                pure (ForInStep.yield (c', t', nextClaim, st.2.2.2.push α))) =
              some ({ cur with front := cur.front + bs.size },
                (if rem == 0 then pendL else .empty).apply chF, clF, rAcc ++ rTail) ∧
            HasFrontPrefix { cur with front := cur.front + bs.size } rest) ∧
        (sF.mem H4MemLayout.allAlphasLen).c0 = Goldilocks.ofNat (allLen0 + 3) ∧
        MemHasExt5Array sF.mem H4MemLayout.roundAlphas (rAcc ++ rTail) ∧
        MemHasExt5Array sF.mem H4MemLayout.allAlphas (allAcc0 ++ (rAcc ++ rTail)) ∧
        sF.mem H4MemLayout.claim = clF ∧
        ChMemInv chF (if rem == 0 then pendL else .empty) sF ∧ CoreFrame sp sF ∧
        MemKept sL.mem sF.mem keep ∧
        runWhirVerFsmFuel table pubIo memSize tape fF sF = some true := by
    intro rem; induction rem with
    | zero =>
      intro _ fL sL chL pendL clL rAcc hstL _ hfL hchL hi0L hallL hclL hrML hallML hrL
      obtain ⟨_, f1, hf1, hr1⟩ := elim_loadA0_abs (by rw [hstL]; ps_at h3b.hScHead, 0) (gl_lt_order_of_le_65536 (by decide)) hrL
      obtain ⟨f2, hf2, hr2⟩ := elim_brEq_taken (by ps_at h3b.hScHead, 1) (by omega)
        (by dsimp only; rw [hi0L]) hr1
      dsimp only at hr2
      obtain ⟨s2, hs2, hr2⟩ : ∃ s2, s2 = _ ∧ runWhirVerFsmFuel table pubIo memSize tape f2 s2 = some true := ⟨_, rfl, hr2⟩
      exact ⟨ByteArray.empty, chL, #[], clL, f2, s2, rfl, by omega, by rw [hs2]; dsimp only; omega, by rw [hs2],
        Or.inr (fun cur rest hfr => by
          rw [byteArray_empty_append] at hfr; rw [forIn_stdRange_eq_range']
          simpa [ByteArray.size_empty] using hfr),
        (by rw [hs2]; simpa using hallL), (by rw [hs2]; simpa using hrML), (by rw [hs2]; simpa using hallML),
        (by rw [hs2]; exact hclL),
        chMemInv_mem_congr_core hchL (by rw [hs2]; dsimp only; omega) (fun _ _ => by rw [hs2]),
        coreFrame_of_step hfL (by rw [hs2]; dsimp only; omega) (by rw [hs2]), fun _ _ => by rw [hs2], hr2⟩
    | succ r ih =>
      intro hrle fL sL chL pendL clL rAcc hstL hrSz hfL hchL hi0L hallL hclL hrML hallML hrL
      set idx : Nat := 3 - (r + 1)
      obtain ⟨_, f1, hf1, hr1⟩ := elim_loadA0_abs (by rw [hstL]; ps_at h3b.hScHead, 0) (gl_lt_order_of_le_65536 (by decide)) hrL
      obtain ⟨f2, hf2, hr2⟩ := elim_brEq_notTaken (by ps_at h3b.hScHead, 1) (by omega)
        (by dsimp only; rw [hi0L]
            exact gl_ofNat_ne_of_ne (by unfold Goldilocks.order; omega) (by decide) (by omega)) hr1
      obtain ⟨_, f3, hf3, hr3⟩ := elim_storeImm_abs (by ps_at h3b.hScHead, 2) (gl_lt_order_of_le_65536 (by decide)) hr2; dsimp only at hr3
      obtain ⟨_, f4, hf4, hr4⟩ := elim_storeImm_abs (by ps_at h3b.hScHead, 3) (gl_lt_order_of_le_65536 (by decide)) hr3; dsimp only at hr4
      obtain ⟨_, trans, ch1, α, cl1, f5, s5, htsz, hf5, hstep5, hst5, hsc1, hret5, hcl5, hch5, hf5', hkept5, hr5⟩ :=
        call_whirScRnd (deg := 2) (claimIn := clL) hs hpcs rfl
          (coreFrame_of_ge_bitrev hfL
            (b2NextHOk_preserved hfL.hnext (by dsimp only; omega) (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide)]))
            (fun a ha => by dsimp only; rw [mw_ne (by omega), mw_ne (by unfold H4MemLayout.raL0 H4MemLayout.arg0 at *; omega)])
            (fun a ha => by dsimp only; rw [mw_ne (by unfold H4MemLayout.bitrevT0 H4MemLayout.raL0 at *; omega),
              mw_ne (by unfold H4MemLayout.bitrevT0 H4MemLayout.arg0 at *; omega)]))
          (chMemInv_mem_congr_core hchL (by dsimp only; omega) (fun a ha => by
            have hcb := chCoreAddr_bounds ha; dsimp only
            rw [mw_ne (by unfold H4MemLayout.raL0; omega), mw_ne (by unfold H4MemLayout.arg0; omega)]))
          (by decide) (by decide) (by dsimp only; rw [mw_ne (by decide), mw_eq]; rfl)
          (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), hclL])
          (by dsimp only; rw [mw_eq]; rfl) (by omega) hr4
      have hkeep5_sc : ∀ a, keep a → s5.mem a = sL.mem a := fun a ha => by
        rw [hkept5 a ⟨ha.1, ha.2.1, ha.2.2.1, ha.2.2.2.1, ha.2.2.2.2.1, ha.2.2.2.2.2.1,
          ha.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.2.2.1,
          ha.2.2.2.2.2.2.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩]
        dsimp only; rw [mw_ne ha.2.1, mw_ne ha.2.2.2.2.1]
      have hi0_5 : (s5.mem H4MemLayout.i0).c0 = Goldilocks.ofNat idx := by
        rw [hkept5 _ ⟨chUnchanged_488_572 (by decide) (by decide), by decide, by decide, by decide,
          by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
          by decide, by decide, by decide, by decide, by decide, by decide,
          by unfold H4MemLayout.i0 H4MemLayout.scCoeffs; omega⟩]
        dsimp only; rw [mw_ne (by decide), mw_ne (by decide), hi0L]
      have hi0_5n : (s5.mem H4MemLayout.i0).c0.toNat = idx := by
        rw [hi0_5]; exact gl_toNat_ofNat_lt (by unfold Goldilocks.order; omega)
      have hall5 : (s5.mem H4MemLayout.allAlphasLen).c0 = Goldilocks.ofNat (allLen0 + idx) := by
        rw [hkept5 _ ⟨chUnchanged_488_572 (by decide) (by decide), by decide, by decide, by decide,
          by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
          by decide, by decide, by decide, by decide, by decide, by decide,
          by unfold H4MemLayout.allAlphasLen H4MemLayout.scCoeffs; omega⟩]
        dsimp only; rw [mw_ne (by decide), mw_ne (by decide), hallL]
      have hall5_n : (s5.mem H4MemLayout.allAlphasLen).c0.toNat = allLen0 + idx := by
        rw [hall5]; exact gl_toNat_ofNat_lt (by unfold Goldilocks.order; omega)
      -- Store `roundAlphas[i0] := ret0` (`b+18..20`):
      obtain ⟨_, f6, hf6, hr6⟩ := elim_loadA0_abs (by rw [hst5]; ps_at h3b.hScStR, 0) (gl_lt_order_of_le_65536 (by decide)) hr5
      obtain ⟨_, f7, hf7, hr7⟩ := elim_loadE_abs (by ps_at h3b.hScStR, 1) (gl_lt_order_of_le_65536 (by decide)) hr6; dsimp only at hr7
      obtain ⟨_, f8, hf8, hr8⟩ := elim_storeE_idx (by ps_at h3b.hScStR, 2)
        (by dsimp only; rw [hi0_5n]; unfold H4MemLayout.roundAlphas Goldilocks.order; omega) hr7; dsimp only at hr8
      -- Store `allAlphas[allAlphasLen] := ret0` (`b+21..23`), `allAlphasLen += 1` (`b+24`), `i0 += 1` (`b+25..26`):
      obtain ⟨_, f9, hf9, hr9⟩ := elim_loadA0_abs (by ps_at h3b.hScStA, 0) (gl_lt_order_of_le_65536 (by decide)) hr8; dsimp only at hr9
      obtain ⟨_, f10, hf10, hr10⟩ := elim_loadE_abs (by ps_at h3b.hScStA, 1) (gl_lt_order_of_le_65536 (by decide)) hr9; dsimp only at hr10
      obtain ⟨_, f11, hf11, hr11⟩ := elim_storeE_idx (by ps_at h3b.hScStA, 2)
        (by dsimp only; rw [mw_ne (by unfold H4MemLayout.roundAlphas H4MemLayout.allAlphasLen; omega), hall5_n]
            unfold H4MemLayout.allAlphas Goldilocks.order; omega) hr10; dsimp only at hr11
      obtain ⟨_, f12, hf12, hr12⟩ := elim_storeA0_abs (by ps_at h3b.hScIncA, 0) (gl_lt_order_of_le_65536 (by decide)) hr11; dsimp only at hr12
      obtain ⟨_, f13, hf13, hr13⟩ := elim_incMem (by ps_at h3b.hScIncI, 0) (by ps_at h3b.hScIncI, 1)
        (gl_lt_order_of_le_65536 (by decide)) hr12; dsimp only at hr13
      obtain ⟨s13, hs13, hr13⟩ : ∃ s13, s13 = _ ∧ runWhirVerFsmFuel table pubIo memSize tape f13 s13 = some true := ⟨_, rfl, hr13⟩
      have hm13_eq : ∀ a, a ≠ H4MemLayout.i0 → a ≠ H4MemLayout.allAlphasLen →
          a ≠ H4MemLayout.allAlphas + (allLen0 + idx) → a ≠ H4MemLayout.roundAlphas + idx →
          s13.mem a = s5.mem a := fun a h1 h2 h3 h4 => by
        rw [hs13]; dsimp only
        rw [mw_ne h1, mw_ne h2,
          mw_ne (by rw [mw_ne (by unfold H4MemLayout.roundAlphas H4MemLayout.allAlphasLen; omega), hall5_n]; exact h3),
          mw_ne (by rw [hi0_5n]; exact h4)]
      have hrM1 : MemHasExt5Array s13.mem H4MemLayout.roundAlphas (rAcc.push α) := by
        intro k hk
        rw [hs13]; dsimp only
        rw [mw_ne (by unfold H4MemLayout.roundAlphas H4MemLayout.i0; omega),
          mw_ne (by unfold H4MemLayout.roundAlphas H4MemLayout.allAlphasLen; omega),
          mw_ne (by rw [mw_ne (by unfold H4MemLayout.roundAlphas H4MemLayout.allAlphasLen; omega), hall5_n]
                    unfold H4MemLayout.roundAlphas H4MemLayout.allAlphas; omega), hi0_5n]
        by_cases hkeq : k = idx
        · subst hkeq; rw [mw_eq, hret5]
          simp only [Array.getElem_push, show ¬(idx < rAcc.size) by omega, ↓reduceDIte]
        · have hklt : k < rAcc.size := by simp only [Array.size_push, hrSz] at hk ⊢; omega
          rw [mw_ne (by omega), Array.getElem_push_lt hklt,
            hkept5 _ ⟨chUnchanged_ge_616 (by unfold H4MemLayout.roundAlphas; omega),
              by unfold H4MemLayout.roundAlphas H4MemLayout.raL0; omega, by unfold H4MemLayout.roundAlphas H4MemLayout.raL1; omega,
              by unfold H4MemLayout.roundAlphas H4MemLayout.raL2; omega, by unfold H4MemLayout.roundAlphas H4MemLayout.arg0; omega,
              by unfold H4MemLayout.roundAlphas H4MemLayout.arg1; omega, by unfold H4MemLayout.roundAlphas H4MemLayout.arg2; omega,
              by unfold H4MemLayout.roundAlphas H4MemLayout.ret0; omega, by unfold H4MemLayout.roundAlphas H4MemLayout.tmpSt; omega,
              by unfold H4MemLayout.roundAlphas H4MemLayout.claim; omega, by unfold H4MemLayout.roundAlphas H4MemLayout.t5; omega,
              by unfold H4MemLayout.roundAlphas H4MemLayout.t6; omega, by unfold H4MemLayout.roundAlphas H4MemLayout.t7; omega,
              by unfold H4MemLayout.roundAlphas H4MemLayout.subI0; omega, by unfold H4MemLayout.roundAlphas H4MemLayout.subI2; omega,
              by unfold H4MemLayout.roundAlphas H4MemLayout.subT0; omega, by unfold H4MemLayout.roundAlphas H4MemLayout.subT1; omega,
              by unfold H4MemLayout.roundAlphas H4MemLayout.subT2; omega, by unfold H4MemLayout.roundAlphas H4MemLayout.scCoeffs; omega⟩]
          dsimp only; rw [mw_ne (by unfold H4MemLayout.roundAlphas H4MemLayout.raL0; omega),
            mw_ne (by unfold H4MemLayout.roundAlphas H4MemLayout.arg0; omega), hrML k hklt]
      have hallM1 : MemHasExt5Array s13.mem H4MemLayout.allAlphas (allAcc0 ++ rAcc.push α) := by
        intro k hk
        have hall5_n' : (memWrite s5.mem (H4MemLayout.roundAlphas + (s5.mem H4MemLayout.i0).c0.toNat)
            (s5.mem H4MemLayout.ret0) H4MemLayout.allAlphasLen).c0.toNat = allLen0 + idx := by
          rw [mw_ne (by unfold H4MemLayout.roundAlphas H4MemLayout.allAlphasLen; omega), hall5_n]
        rw [hs13]; dsimp only
        rw [mw_ne (by unfold H4MemLayout.allAlphas H4MemLayout.i0; omega),
          mw_ne (by unfold H4MemLayout.allAlphas H4MemLayout.allAlphasLen; omega), hall5_n']
        have hpush : allAcc0 ++ rAcc.push α = (allAcc0 ++ rAcc).push α := Array.push_append.symm
        by_cases hkeq : k = allLen0 + idx
        · subst hkeq
          rw [mw_eq, mw_ne (by unfold H4MemLayout.roundAlphas H4MemLayout.ret0; omega), hret5]
          have hszA : (allAcc0 ++ rAcc).size = allLen0 + idx := by simp [hallSz, hrSz]
          have : (allAcc0 ++ rAcc.push α)[allLen0 + idx]'hk = α := by
            simp only [hpush, Array.getElem_push, show ¬(allLen0 + idx < (allAcc0 ++ rAcc).size) by rw [hszA]; omega, ↓reduceDIte]
          exact this.symm
        · have hklt : k < (allAcc0 ++ rAcc).size := by
            simp only [Array.size_append, Array.size_push, hallSz, hrSz] at hk ⊢; omega
          have hk32 : k < 32 := by
            simp only [Array.size_append, Array.size_push, hallSz, hrSz] at hk; omega
          rw [mw_ne (by omega), mw_ne (by rw [hi0_5n]; unfold H4MemLayout.allAlphas H4MemLayout.roundAlphas; omega)]
          have hget : (allAcc0 ++ rAcc.push α)[k]'hk = (allAcc0 ++ rAcc)[k]'hklt := by
            simp only [hpush, Array.getElem_push_lt hklt]
          rw [hget, hkept5 _ ⟨chUnchanged_ge_616 (by unfold H4MemLayout.allAlphas; omega),
            by unfold H4MemLayout.allAlphas H4MemLayout.raL0; omega, by unfold H4MemLayout.allAlphas H4MemLayout.raL1; omega,
            by unfold H4MemLayout.allAlphas H4MemLayout.raL2; omega, by unfold H4MemLayout.allAlphas H4MemLayout.arg0; omega,
            by unfold H4MemLayout.allAlphas H4MemLayout.arg1; omega, by unfold H4MemLayout.allAlphas H4MemLayout.arg2; omega,
            by unfold H4MemLayout.allAlphas H4MemLayout.ret0; omega, by unfold H4MemLayout.allAlphas H4MemLayout.tmpSt; omega,
            by unfold H4MemLayout.allAlphas H4MemLayout.claim; omega, by unfold H4MemLayout.allAlphas H4MemLayout.t5; omega,
            by unfold H4MemLayout.allAlphas H4MemLayout.t6; omega, by unfold H4MemLayout.allAlphas H4MemLayout.t7; omega,
            by unfold H4MemLayout.allAlphas H4MemLayout.subI0; omega, by unfold H4MemLayout.allAlphas H4MemLayout.subI2; omega,
            by unfold H4MemLayout.allAlphas H4MemLayout.subT0; omega, by unfold H4MemLayout.allAlphas H4MemLayout.subT1; omega,
            by unfold H4MemLayout.allAlphas H4MemLayout.subT2; omega, by unfold H4MemLayout.allAlphas H4MemLayout.scCoeffs; omega⟩]
          dsimp only; rw [mw_ne (by unfold H4MemLayout.allAlphas H4MemLayout.raL0; omega),
            mw_ne (by unfold H4MemLayout.allAlphas H4MemLayout.arg0; omega), hallML k hklt]
      obtain ⟨bsTail, chF, rTail, clF, fF, sF, hrTSz, hfF, hstepF, hstF, hforTail, hallLF,
        hrMF, hallMF, hclF, hchF, hfF', hkeptF, hrF⟩ :=
        ih (by omega) (clL := cl1) (rAcc := rAcc.push α) (by rw [hs13])
          (by rw [Array.size_push, hrSz]; omega)
          (coreFrame_of_ge_bitrev hf5'
            (b2NextHOk_preserved hf5'.hnext (by rw [hs13]; dsimp only; omega)
              (hm13_eq _ (by decide) (by decide) (by unfold H4MemLayout.b2NextH H4MemLayout.allAlphas; omega)
                (by unfold H4MemLayout.b2NextH H4MemLayout.roundAlphas; omega)))
            (fun a ha => hm13_eq a (by unfold H4MemLayout.raL0 H4MemLayout.i0 at *; omega)
              (by unfold H4MemLayout.raL0 H4MemLayout.allAlphasLen at *; omega)
              (by unfold H4MemLayout.raL0 H4MemLayout.allAlphas at *; omega)
              (by unfold H4MemLayout.raL0 H4MemLayout.roundAlphas at *; omega))
            (fun a ha => hm13_eq a (by unfold H4MemLayout.bitrevT0 H4MemLayout.i0 at *; omega)
              (by unfold H4MemLayout.bitrevT0 H4MemLayout.allAlphasLen at *; omega)
              (by unfold H4MemLayout.bitrevT0 H4MemLayout.allAlphas at *; omega)
              (by unfold H4MemLayout.bitrevT0 H4MemLayout.roundAlphas at *; omega)))
          (chMemInv_mem_congr_core hch5 (by rw [hs13]; dsimp only; omega) (fun a ha => by
            have hcb := chCoreAddr_bounds ha
            exact hm13_eq a (by unfold H4MemLayout.i0; omega) (by unfold H4MemLayout.allAlphasLen; omega)
              (by unfold H4MemLayout.allAlphas; omega) (by unfold H4MemLayout.roundAlphas; omega)))
          (by rw [hs13]; dsimp only; rw [mw_eq]; dsimp only [GoldilocksExt5.embed]
              rw [mw_ne (by decide),
                mw_ne (by rw [mw_ne (by unfold H4MemLayout.roundAlphas H4MemLayout.allAlphasLen; omega), hall5_n]
                          unfold H4MemLayout.i0 H4MemLayout.allAlphas; omega),
                mw_ne (by rw [hi0_5n]; unfold H4MemLayout.i0 H4MemLayout.roundAlphas; omega),
                hi0_5, show Goldilocks.one = Goldilocks.ofNat 1 from rfl, gl_ofNat_add]
              congr 1; omega)
          (by rw [hs13]; dsimp only; rw [mw_ne (by decide), mw_eq]; dsimp only [GoldilocksExt5.embed]
              rw [mw_ne (by unfold H4MemLayout.roundAlphas H4MemLayout.allAlphasLen; omega), hall5, gl_ofNat_add]
              congr 1; omega)
          (by rw [hm13_eq _ (by decide) (by decide) (by unfold H4MemLayout.claim H4MemLayout.allAlphas; omega)
                (by unfold H4MemLayout.claim H4MemLayout.roundAlphas; omega), hcl5])
          hrM1 hallM1 hr13
      have hpushEq : rAcc.push α ++ rTail = rAcc ++ (#[α] ++ rTail) := by
        rw [← Array.append_assoc, Array.append_singleton]
      have hchPendF : (if r == 0 then ChPend.empty else ChPend.empty) = ChPend.empty := by
        cases r <;> rfl
      have hchFin : ChMemInv chF .empty sF := by rwa [hchPendF] at hchF
      let bs1 := pushExt5Slice trans
      have hbs1Sz : bs1.size = 80 := by rw [pushExt5Slice_size, htsz]
      have hnotAll : ∀ a, keep a → ¬(H4MemLayout.allAlphas ≤ a ∧ a < H4MemLayout.allAlphas + 32) :=
        fun _ ha => ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hnotRnd : ∀ a, keep a → ¬(H4MemLayout.roundAlphas ≤ a ∧ a < H4MemLayout.roundAlphas + 8) :=
        fun _ ha => ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      refine ⟨bs1 ++ bsTail,
        chF, #[α] ++ rTail, clF, fF, sF, by simp [hrTSz]; omega,
        by clear * - hf1 hf2 hf3 hf4 hf5 hf6 hf7 hf8 hf9 hf10 hf11 hf12 hf13 hfF; omega,
        by rw [hs13] at hstepF; clear * - hstep5 hstepF; dsimp only at *; omega,
        hstF, ?_, hallLF, by rwa [hpushEq] at hrMF, by rwa [hpushEq] at hallMF, hclF, hchFin, hfF',
        fun a ha => by
          rw [hkeptF a ha, hm13_eq a ha.2.2.2.2.2.2.2.2.2.2.1 ha.2.2.2.2.2.2.2.2.2.2.2.1
            (fun heq => hnotAll a ha ⟨by clear * - heq; omega, by clear * - heq hallLe hrle; omega⟩)
            (fun heq => hnotRnd a ha ⟨by clear * - heq; omega, by clear * - heq hrle; omega⟩),
            hkeep5_sc a ha], hrF⟩
      rcases hforTail with hst | hft
      · exact Or.inl hst
      · by_cases hst : ChStuckOnTape tape
        · exact Or.inl hst
        · right; intro cur rest hfr
          rw [ByteArray.append_assoc] at hfr
          rcases hsc1 cur (bsTail ++ rest) hfr with ⟨hrec, hfr1⟩ | hst1
          · rw [forIn_stdRange_eq_range', List.range'_succ, List.forIn_cons]
            dsimp only; rw [hrec, option_bind_some, option_pure_bind]; dsimp only
            have htail := hft { cur with front := cur.front + 80 } rest hfr1
            rw [forIn_stdRange_eq_range', hchPendF] at htail
            dsimp only [ChPend.apply] at htail
            rw [forIn_range'_shift _ r 1, htail.1, hpushEq]
            have hszEq : cur.front + 80 + bsTail.size = cur.front + (bs1 ++ bsTail).size := by
              rw [ByteArray.size_append, hbs1Sz]; omega
            exact ⟨by rw [hszEq]; rfl, by rw [← hszEq]; exact htail.2⟩
          · exact absurd hst1 hst
  obtain ⟨scBs, chF, rAlphas, clF, fF, sF, hrSz, hfF, hstepF, hstF, hforOpt, hallLF, hrMF, hallMF,
    hclF, hchF, hfF', hkeptF, hrF⟩ :=
    hloop 3 (le_refl _) (rAcc := #[]) hst rfl hf hch hi0 hallLen hcl (fun _ hk => by simp at hk)
      (by simpa using hallMem) hrun
  refine ⟨scBs, chF, rAlphas, clF, fF, sF, hrSz, hfF, hstepF, hstF, ?_, hallLF,
    by simpa using hrMF, by simpa using hallMF, hclF, hchF, hfF', hkeptF, hrF⟩
  rcases hforOpt with hst | hf'
  · exact Or.inl hst
  · right; intro cur rest hfr
    obtain ⟨hfor, hfr'⟩ := hf' cur rest hfr
    rw [runSumcheckRoundsWith_eq_forIn, Array.mkEmpty_eq, hfor]
    simp only [show (3 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte, ChPend.apply, Array.empty_append]
    exact ⟨trivial, hfr'⟩

/-- `whir_res_rd` (`b + 36 .. b + 42 → b + 43`): reads `sp.resLen` ext5 residual coefficients
into `residual[0..sp.resLen-1]`! -/
private theorem phase3b_resLoop {sp : ScheduleParams} {pcs : SubPc} {fuel : Nat} {s : FsmState}
    (hs : ScheduleSlices table sp pcs)
    (h3b : Phase3bSlices table sp pcs)
    (hpcs : pcs = SubPc.ofOffset sp.off)
    (hresLe : sp.resLen ≤ H4MemLayout.maxResidual)
    (hst : s.st = pcs.phase3b + 36)
    (hi0 : (s.mem H4MemLayout.i0).c0 = Goldilocks.ofNat 0)
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true) :
    ∃ (resVals : Array GoldilocksExt5) (f' : Nat) (s' : FsmState),
      resVals.size = sp.resLen ∧ f' < fuel ∧ s.step < s'.step ∧ s'.st = pcs.phase3b + 43 ∧
      MemHasExt5Array s'.mem H4MemLayout.residual resVals ∧
      MemKept s.mem s'.mem (fun a => a ≠ H4MemLayout.raL0 ∧ a ≠ H4MemLayout.ret0 ∧
        a ≠ H4MemLayout.i0 ∧ ¬(H4MemLayout.residual ≤ a ∧ a < H4MemLayout.residual + H4MemLayout.maxResidual)) ∧
      runWhirVerFsmFuel table pubIo memSize tape f' s' = some true := by
  have hbLt : pcs.phase3b + 47 < Goldilocks.order := by
    subst hpcs; unfold SubPc.ofOffset ScheduleParams.off; cases sp.isBridged <;> decide
  have hresEq : H4MemLayout.residual = 2956 := rfl
  have hloop : ∀ (rem : Nat) (hrem : rem ≤ sp.resLen) {fL : Nat} {sL : FsmState}
      {acc : Array GoldilocksExt5},
      sL.st = pcs.phase3b + 36 → acc.size = sp.resLen - rem →
      (sL.mem H4MemLayout.i0).c0 = Goldilocks.ofNat (sp.resLen - rem) →
      MemHasExt5Array sL.mem H4MemLayout.residual acc →
      runWhirVerFsmFuel table pubIo memSize tape fL sL = some true →
      ∃ (tail : Array GoldilocksExt5) (fF : Nat) (sF : FsmState),
        tail.size = rem ∧ fF < fL ∧ sL.step < sF.step ∧ sF.st = pcs.phase3b + 43 ∧
        MemHasExt5Array sF.mem H4MemLayout.residual (acc ++ tail) ∧
        MemKept sL.mem sF.mem (fun a => a ≠ H4MemLayout.raL0 ∧ a ≠ H4MemLayout.ret0 ∧
          a ≠ H4MemLayout.i0 ∧ ¬(H4MemLayout.residual ≤ a ∧ a < H4MemLayout.residual + H4MemLayout.maxResidual)) ∧
        runWhirVerFsmFuel table pubIo memSize tape fF sF = some true := by
    intro rem; induction rem with
    | zero =>
      intro _ fL sL acc hstL _ hi0L hmemL hrL
      obtain ⟨_, f1, hf1, hr1⟩ := elim_loadA0_abs (by rw [hstL]; ps_at h3b.hNonFin, 9) (gl_lt_order_of_le_65536 (by decide)) hrL
      obtain ⟨f2, hf2, hr2⟩ := elim_brEq_taken (by ps_at h3b.hNonFin, 10) (by omega)
        (by dsimp only; rw [hi0L, Nat.sub_zero]) hr1
      dsimp only at hr2
      obtain ⟨s2, hs2, hr2⟩ : ∃ s2, s2 = _ ∧ runWhirVerFsmFuel table pubIo memSize tape f2 s2 = some true := ⟨_, rfl, hr2⟩
      exact ⟨#[], f2, s2, rfl, by omega, by rw [hs2]; dsimp only; omega, by rw [hs2],
        by rw [hs2]; simpa using hmemL, fun _ _ => by rw [hs2], hr2⟩
    | succ r ih =>
      intro hrle fL sL acc hstL haSz hi0L hmemL hrL
      set idx : Nat := sp.resLen - (r + 1)
      obtain ⟨_, f1, hf1, hr1⟩ := elim_loadA0_abs (by rw [hstL]; ps_at h3b.hNonFin, 9) (gl_lt_order_of_le_65536 (by decide)) hrL
      obtain ⟨f2, hf2, hr2⟩ := elim_brEq_notTaken (by ps_at h3b.hNonFin, 10) (by omega)
        (by dsimp only; rw [hi0L]
            exact gl_ofNat_ne_of_ne (by unfold H4MemLayout.maxResidual Goldilocks.order at *; omega)
              (by unfold H4MemLayout.maxResidual Goldilocks.order at *; omega) (by omega)) hr1
      obtain ⟨_, f3, hf3, hr3⟩ := elim_storeImm_abs (by ps_at h3b.hNonFin, 11) (gl_lt_order_of_le_65536 (by decide)) hr2; dsimp only at hr3
      obtain ⟨v, f4, s4, hf4, hstep4, hst4, hret4, hkept4, hr4⟩ :=
        sub_readExt5_spec hs.hReadExt5 rfl (by dsimp only; rw [mw_eq]; rfl) (by omega) hr3
      have hi0_4 : (s4.mem H4MemLayout.i0).c0 = Goldilocks.ofNat idx := by
        rw [hkept4 _ (by decide)]; dsimp only; rw [mw_ne (by decide), hi0L]
      have hi0_4n : (s4.mem H4MemLayout.i0).c0.toNat = idx := by
        rw [hi0_4]; exact gl_toNat_ofNat_lt (by unfold H4MemLayout.maxResidual Goldilocks.order at *; omega)
      obtain ⟨_, f5, hf5, hr5⟩ := elim_loadA0_abs (by rw [hst4]; ps_at h3b.hResSt, 0) (gl_lt_order_of_le_65536 (by decide)) hr4
      obtain ⟨_, f6, hf6, hr6⟩ := elim_loadE_abs (by ps_at h3b.hResSt, 1) (gl_lt_order_of_le_65536 (by decide)) hr5; dsimp only at hr6
      obtain ⟨_, f7, hf7, hr7⟩ := elim_storeE_idx (by ps_at h3b.hResSt, 2)
        (by dsimp only; rw [hi0_4n, hresEq]; unfold H4MemLayout.maxResidual Goldilocks.order at *; omega) hr6; dsimp only at hr7
      obtain ⟨_, f8, hf8, hr8⟩ := elim_storeA0_abs (by ps_at h3b.hResEnd, 0) (gl_lt_order_of_le_65536 (by decide)) hr7; dsimp only at hr8
      obtain ⟨s8, hs8, hr8⟩ : ∃ s8, s8 = _ ∧ runWhirVerFsmFuel table pubIo memSize tape f8 s8 = some true := ⟨_, rfl, hr8⟩
      have hmem1 : MemHasExt5Array s8.mem H4MemLayout.residual (acc.push v) := by
        intro k hk
        rw [hs8]; dsimp only; rw [mw_ne (by rw [hresEq]; unfold H4MemLayout.i0; omega), hi0_4n]
        by_cases hkeq : k = idx
        · subst hkeq; rw [mw_eq, hret4]
          simp only [Array.getElem_push, show ¬(idx < acc.size) by omega, ↓reduceDIte]
        · have hklt : k < acc.size := by simp only [Array.size_push, haSz] at hk ⊢; omega
          rw [mw_ne (by omega), Array.getElem_push_lt hklt,
            hkept4 _ (by rw [hresEq]; unfold H4MemLayout.ret0; omega)]
          dsimp only; rw [mw_ne (by rw [hresEq]; unfold H4MemLayout.raL0; omega), hmemL k hklt]
      obtain ⟨tail, fF, sF, htSz, hfF, hstepF, hstF, hmemF, hkeptF, hrF⟩ :=
        ih (by omega) (acc := acc.push v) (by rw [hs8]) (by rw [Array.size_push, haSz]; omega)
          (by rw [hs8]; dsimp only; rw [mw_eq]; dsimp only [GoldilocksExt5.embed]
              rw [hi0_4, gl_ofNat_add]; congr 1; omega)
          hmem1 hr8
      have hpushEq : acc.push v ++ tail = acc ++ (#[v] ++ tail) := by
        rw [← Array.append_assoc, Array.append_singleton]
      refine ⟨#[v] ++ tail, fF, sF, by simp [htSz]; omega, by omega,
        by rw [hs8] at hstepF; dsimp only at hstep4 hstepF; omega, hstF,
        by rwa [hpushEq] at hmemF, fun a ha => ?_, hrF⟩
      rw [hkeptF a ha, hs8]; dsimp only
      have hidxLt : idx < H4MemLayout.maxResidual := by omega
      rw [mw_ne ha.2.2.1, mw_ne (by rw [hi0_4n]; intro heq; exact ha.2.2.2 ⟨by omega, by omega⟩),
        hkept4 a ha.2.1]; dsimp only; rw [mw_ne ha.1]
  obtain ⟨resVals, fF, sF, hsz, hfF, hstepF, hstF, hmemF, hkeptF, hrF⟩ :=
    hloop sp.resLen (le_refl _) (acc := #[]) hst (by simp) (by simpa using hi0) (fun _ hk => by simp at hk) hrun
  exact ⟨resVals, fF, sF, hsz, hfF, hstepF, hstF, by simpa using hmemF, hkeptF, hrF⟩

/-- Helper matching the residual read loop `for _ in [0:resLen] do let (c2, coeff) ← cur.readFrontExt5; ...`
in `verifyWhirCoreWith` against `pushExt5Slice resVals`. -/
theorem forIn_range_readResVals (resVals : Array GoldilocksExt5) {n : Nat} (hn : resVals.size = n)
    (cur : TwoCursor) (rest : ByteArray) (vAcc : Array GoldilocksExt5) (bAcc : ByteArray)
    (hfr : HasFrontPrefix cur (pushExt5Slice resVals ++ rest)) :
    forIn (m := Option) [0:n] (cur, vAcc, bAcc)
      (fun _ st => do
        let (c2, coeff) ← st.1.readFrontExt5
        pure (ForInStep.yield (c2, st.2.1.push coeff, coeff.pushBytes st.2.2))) =
      some ({ cur with front := cur.front + 40 * n }, vAcc ++ resVals, bAcc ++ pushExt5Slice resVals) ∧
    HasFrontPrefix { cur with front := cur.front + 40 * n } rest := by
  have hgen : ∀ (k : Nat) (hk : k ≤ n) (c0 : TwoCursor) (va : Array GoldilocksExt5) (ba : ByteArray),
      HasFrontPrefix c0 (pushExt5Slice (resVals.extract (n - k) n) ++ rest) →
      forIn (m := Option) [0:k] (c0, va, ba)
        (fun _ st => do
          let (c2, coeff) ← st.1.readFrontExt5
          pure (ForInStep.yield (c2, st.2.1.push coeff, coeff.pushBytes st.2.2))) =
        some ({ c0 with front := c0.front + 40 * k },
              va ++ resVals.extract (n - k) n,
              ba ++ pushExt5Slice (resVals.extract (n - k) n)) ∧
      HasFrontPrefix { c0 with front := c0.front + 40 * k } rest := by
    intro k; induction k with
    | zero =>
      intro _ c0 va ba hfr0
      have he : resVals.extract (n - 0) n = #[] := Array.extract_empty_of_stop_le_start (by omega)
      rw [he, pushExt5Slice_empty, byteArray_empty_append] at hfr0
      rw [forIn_stdRange_eq_range', he, pushExt5Slice_empty]
      simpa using hfr0
    | succ r ih =>
      intro hrle c0 va ba hfr0
      have hidx : n - (r + 1) < resVals.size := by omega
      set v := resVals[n - (r + 1)]'hidx
      have hex : resVals.extract (n - (r + 1)) n = #[v] ++ resVals.extract (n - r) n := by
        apply Array.ext
        · simp only [Array.size_extract, Array.size_append, Array.size_singleton]; omega
        · intro j hj1 hj2
          cases j with
          | zero =>
            rw [Array.getElem_extract, Array.getElem_append_left (by simp)]
            simp [v]
          | succ j' =>
            rw [Array.getElem_extract, Array.getElem_append_right (by simp), Array.getElem_extract]
            simp only [Array.size_singleton, Nat.add_sub_cancel]
            congr 1; omega
      have hsing : pushExt5Slice #[v] = v.pushBytes ByteArray.empty := rfl
      rw [hex, pushExt5Slice_append, hsing, ByteArray.append_assoc] at hfr0
      obtain ⟨hrd, hfr1⟩ := readFrontExt5_of_hasFrontPrefix hfr0
      obtain ⟨hrest, hfr2⟩ := ih (by omega) { c0 with front := c0.front + 40 } (va.push v) (v.pushBytes ba) hfr1
      rw [forIn_stdRange_eq_range'] at hrest
      rw [forIn_stdRange_eq_range', List.range'_succ, List.forIn_cons]
      dsimp only; rw [hrd, option_bind_some, option_pure_bind]; dsimp only
      rw [forIn_range'_shift _ r 1, hrest]
      have hpushV : va.push v ++ resVals.extract (n - r) n = va ++ resVals.extract (n - (r + 1)) n := by
        rw [hex, ← Array.append_assoc, Array.append_singleton]
      have hpushB : v.pushBytes ba ++ pushExt5Slice (resVals.extract (n - r) n) =
          ba ++ pushExt5Slice (resVals.extract (n - (r + 1)) n) := by
        rw [hex, pushExt5Slice_append, hsing, pushBytes_ext5_eq_append ba v,
          pushBytes_ext5_eq_append ByteArray.empty v]
        simp only [byteArray_empty_append, ByteArray.append_assoc]
      have hadd : c0.front + 40 + 40 * r = c0.front + 40 * (r + 1) := by omega
      rw [hpushV, hpushB, hadd]
      exact ⟨rfl, by rw [← hadd]; exact hfr2⟩
  have h0 := hgen n (le_refl _) cur vAcc bAcc
  rw [Nat.sub_self, show resVals.extract 0 n = resVals from by rw [← hn]; exact array_extract_zero_size resVals] at h0
  exact h0 hfr

/-- **Phase 3b Round Body Spec** (`pcs.phase3b + 1` with `rCur = r < sp.numRounds` → `pcs.phase3c`):
loads per-round tables (`rCurQ`, `rCurLl`, `rCurTwoLl`, `rCurRemBits`, `rCurFs`), executes `k = 3`
deg-2 sumcheck rounds (`runSumcheckRoundsWith`), and branches cleanly on non-final (`nextRoot` + 2 OODs)
vs final (`sp.resLen` residual coeffs + `chObsExt5`). -/
theorem phase3b_spec {sp : ScheduleParams} {pcs : SubPc} {r qCount fuel : Nat}
    {ch0 : V7Challenger} {pend0 : ChPend} {cl0 : GoldilocksExt5}
    {allFolds : Array GoldilocksExt5} {s : FsmState}
    (hs : ScheduleSlices table sp pcs)
    (hpcs : pcs = SubPc.ofOffset sp.off)
    (hr : r < sp.numRounds) (hnumLe : sp.numRounds ≤ 8)
    (hfold : sp.p.foldingFactor = 3) (hoodN : sp.oodN = 2)
    (hresLe : sp.resLen ≤ H4MemLayout.maxResidual)
    (hqOpt : sp.p.queries[r]? = some qCount)
    (hallSz : allFolds.size = 3 * r)
    (hst : s.st = pcs.phase3b + 1)
    (hf : CoreFrame sp s)
    (hch : ChMemInv ch0 pend0 s)
    (hrCur : (s.mem H4MemLayout.rCur).c0 = Goldilocks.ofNat r)
    (hallLen : (s.mem H4MemLayout.allAlphasLen).c0 = Goldilocks.ofNat (3 * r))
    (hallMem : MemHasExt5Array s.mem H4MemLayout.allAlphas allFolds)
    (hcl : s.mem H4MemLayout.claim = cl0)
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true) :
    ∃ (bBytes : ByteArray) (ch1 ch2 : V7Challenger) (pend2 : ChPend)
      (cl1 : GoldilocksExt5) (roundAlphas : Array GoldilocksExt5)
      (nextRoot : Digest64) (ood0 ood1 : GoldilocksExt5 × GoldilocksExt5)
      (resVals : Array GoldilocksExt5) (f' : Nat) (s' : FsmState),
      roundAlphas.size = 3 ∧ f' < fuel ∧ s.step < s'.step ∧ s'.st = pcs.phase3c ∧
      (if r + 1 == sp.numRounds then
        resVals.size = sp.resLen ∧ MemHasExt5Array s'.mem H4MemLayout.residual resVals
      else
        MemHasDigestW8 s'.mem H4MemLayout.nextRootW nextRoot ∧
        s'.mem H4MemLayout.oodPts = ood0.1 ∧ s'.mem (H4MemLayout.oodPts + 1) = ood1.1 ∧
        s'.mem H4MemLayout.oodVals = ood0.2 ∧ s'.mem (H4MemLayout.oodVals + 1) = ood1.2) ∧
      (ChStuckOnTape tape ∨
        ∀ (cur : TwoCursor) (rest : ByteArray), HasFrontPrefix cur (bBytes ++ rest) →
          ∃ (scSz : Nat), scSz ≤ bBytes.size ∧
          runSumcheckRoundsWith blake2bWhirOracle cur (pend0.apply ch0) cl0 3 =
            some ({ cur with front := cur.front + scSz }, ch1, cl1, roundAlphas) ∧
          (if r + 1 == sp.numRounds then
            forIn (m := Option) [0:sp.resLen]
              ({ cur with front := cur.front + scSz }, Array.mkEmpty sp.resLen, ByteArray.empty)
              (fun _ st => do
                let (c2, coeff) ← st.1.readFrontExt5
                pure (ForInStep.yield (c2, st.2.1.push coeff, coeff.pushBytes st.2.2))) =
              some ({ cur with front := cur.front + bBytes.size }, resVals, pushExt5Slice resVals) ∧
            pend2.apply ch2 = observeTaggedWith blake2bWhirOracle ch1 .whirSumcheck (pushExt5Slice resVals)
          else
            ({ cur with front := cur.front + scSz }).readFrontDigest64 =
              some ({ cur with front := cur.front + scSz + 64 }, nextRoot) ∧
            readOodSamplesWith blake2bWhirOracle { cur with front := cur.front + scSz + 64 }
              (ch1.observeDigest64 nextRoot) 2 =
              some ({ cur with front := cur.front + bBytes.size }, pend2.apply ch2, #[ood0, ood1])) ∧
          HasFrontPrefix { cur with front := cur.front + bBytes.size } rest) ∧
      s'.mem H4MemLayout.rCurQ = GoldilocksExt5.embed (Goldilocks.ofNat qCount) ∧
      s'.mem H4MemLayout.rCurLl = GoldilocksExt5.embed (Goldilocks.ofNat (sp.p.roundLeaves r)) ∧
      s'.mem H4MemLayout.rCurTwoLl = GoldilocksExt5.embed (Goldilocks.ofNat (2 ^ (sp.p.roundLeaves r))) ∧
      s'.mem H4MemLayout.rCurRemBits = GoldilocksExt5.embed (Goldilocks.ofNat (32 - sp.p.roundLeaves r)) ∧
      s'.mem H4MemLayout.rCurFs = GoldilocksExt5.embed (Goldilocks.ofNat ((r + 1) * 3)) ∧
      (s'.mem H4MemLayout.allAlphasLen).c0 = Goldilocks.ofNat (3 * r + 3) ∧
      MemHasExt5Array s'.mem H4MemLayout.roundAlphas roundAlphas ∧
      MemHasExt5Array s'.mem H4MemLayout.allAlphas (allFolds ++ roundAlphas) ∧
      s'.mem H4MemLayout.claim = cl1 ∧
      ChMemInv ch2 pend2 s' ∧ CoreFrame sp s' ∧
      MemKept s.mem s'.mem (fun a => ChUnchanged a ∧
        a ≠ H4MemLayout.raL0 ∧ a ≠ H4MemLayout.raL1 ∧ a ≠ H4MemLayout.raL2 ∧
        a ≠ H4MemLayout.arg0 ∧ a ≠ H4MemLayout.arg1 ∧ a ≠ H4MemLayout.arg2 ∧
        a ≠ H4MemLayout.ret0 ∧ a ≠ H4MemLayout.tmpSt ∧ a ≠ H4MemLayout.claim ∧
        a ≠ H4MemLayout.i0 ∧ a ≠ H4MemLayout.allAlphasLen ∧
        a ≠ H4MemLayout.t5 ∧ a ≠ H4MemLayout.t6 ∧ a ≠ H4MemLayout.t7 ∧
        a ≠ H4MemLayout.subI0 ∧ a ≠ H4MemLayout.subI2 ∧
        a ≠ H4MemLayout.subT0 ∧ a ≠ H4MemLayout.subT1 ∧ a ≠ H4MemLayout.subT2 ∧
        ¬(H4MemLayout.nextRootW ≤ a ∧ a < H4MemLayout.nextRootW + 8) ∧
        ¬(H4MemLayout.scCoeffs ≤ a ∧ a < H4MemLayout.scCoeffs + 6) ∧
        ¬(H4MemLayout.rCurQ ≤ a ∧ a < H4MemLayout.rCurFs + 1) ∧
        ¬(H4MemLayout.allAlphas ≤ a ∧ a < H4MemLayout.allAlphas + 32) ∧
        ¬(H4MemLayout.roundAlphas ≤ a ∧ a < H4MemLayout.roundAlphas + 8) ∧
        ¬(H4MemLayout.oodPts ≤ a ∧ a < H4MemLayout.oodPts + 2) ∧
        ¬(H4MemLayout.oodVals ≤ a ∧ a < H4MemLayout.oodVals + 2) ∧
        ¬(H4MemLayout.residual ≤ a ∧ a < H4MemLayout.residual + H4MemLayout.maxResidual)) ∧
      runWhirVerFsmFuel table pubIo memSize tape f' s' = some true := by
  have hb := subPc_ofOffset_bounds sp hpcs
  have h3b := peel_phase3b hs.hPhase3b
  have hbLt : pcs.phase3b + 48 < Goldilocks.order := by
    subst hpcs; unfold SubPc.ofOffset ScheduleParams.off; cases sp.isBridged <;> decide
  have h3gLt : pcs.phase3g + 58 < Goldilocks.order := by
    subst hpcs; unfold SubPc.ofOffset ScheduleParams.off; cases sp.isBridged <;> decide
  have hresEq : H4MemLayout.residual = 2956 := rfl
  have h3cEq : pcs.phase3b + 47 = pcs.phase3c := by
    subst hpcs; unfold SubPc.ofOffset; dsimp only; omega
  have hr8 : r < 8 := by omega
  have hrt := startupConstsMem_roundTables hf.hsc hr hr8
  have hrNat : (s.mem H4MemLayout.rCur).c0.toNat = r := by
    rw [hrCur]; exact gl_toNat_ofNat_lt (by unfold Goldilocks.order; omega)
  -- `b+1..13`: check `rCur ≠ sp.numRounds`, load 5 round-table entries, `i0 := 0`:
  obtain ⟨_, f1, hf1, hr1⟩ := elim_loadA0_abs (by rw [hst]; ps_at h3b.hHead, 1) (gl_lt_order_of_le_65536 (by decide)) hrun
  obtain ⟨f2, hf2, hr2⟩ := elim_brEq_notTaken (by ps_at h3b.hHead, 2) (by omega)
    (by dsimp only; rw [hrCur]
        exact gl_ofNat_ne_of_ne (by unfold Goldilocks.order; omega) (by unfold Goldilocks.order; omega) (by omega)) hr1
  obtain ⟨_, f3, hf3, hr3⟩ := elim_loadE_idx (by ps_at h3b.hHead, 3)
    (by dsimp only; rw [hrNat]; unfold H4MemLayout.rQ Goldilocks.order; omega) hr2
  obtain ⟨_, f4, hf4, hr4⟩ := elim_storeE_abs (by ps_at h3b.hHead, 4) (gl_lt_order_of_le_65536 (by decide)) hr3; dsimp only at hr4
  obtain ⟨_, f5, hf5, hr5⟩ := elim_loadE_idx (by ps_at h3b.hHead, 5)
    (by dsimp only; rw [hrNat]; unfold H4MemLayout.rLl Goldilocks.order; omega) hr4
  obtain ⟨_, f6, hf6, hr6⟩ := elim_storeE_abs (by ps_at h3b.hHead, 6) (gl_lt_order_of_le_65536 (by decide)) hr5; dsimp only at hr6
  obtain ⟨_, f7, hf7, hr7⟩ := elim_loadE_idx (by ps_at h3b.hHead, 7)
    (by dsimp only; rw [hrNat]; unfold H4MemLayout.rTwoLl Goldilocks.order; omega) hr6
  obtain ⟨_, f8, hf8, hr8⟩ := elim_storeE_abs (by ps_at h3b.hHead, 8) (gl_lt_order_of_le_65536 (by decide)) hr7; dsimp only at hr8
  obtain ⟨_, f9, hf9, hr9⟩ := elim_loadE_idx (by ps_at h3b.hHead, 9)
    (by dsimp only; rw [hrNat]; unfold H4MemLayout.rRemBits Goldilocks.order; omega) hr8
  obtain ⟨_, f10, hf10, hr10⟩ := elim_storeE_abs (by ps_at h3b.hHead, 10) (gl_lt_order_of_le_65536 (by decide)) hr9; dsimp only at hr10
  obtain ⟨_, f11, hf11, hr11⟩ := elim_loadE_idx (by ps_at h3b.hHead, 11)
    (by dsimp only; rw [hrNat]; unfold H4MemLayout.rFs Goldilocks.order; omega) hr10
  obtain ⟨_, f12, hf12, hr12⟩ := elim_storeE_abs (by ps_at h3b.hHead, 12) (gl_lt_order_of_le_65536 (by decide)) hr11; dsimp only at hr12
  obtain ⟨_, f13, hf13, hr13⟩ := elim_storeImm_abs (by ps_at h3b.hHead, 13) (gl_lt_order_of_le_65536 (by decide)) hr12; dsimp only at hr13
  obtain ⟨s13, hs13, hr13⟩ : ∃ s13, s13 = _ ∧ runWhirVerFsmFuel table pubIo memSize tape f13 s13 = some true := ⟨_, rfl, hr13⟩
  have hkeep13 : ∀ a, a ≠ H4MemLayout.i0 → ¬(H4MemLayout.rCurQ ≤ a ∧ a < H4MemLayout.rCurFs + 1) →
      s13.mem a = s.mem a := fun a hi0 hrc => by
    rw [hs13]; dsimp only
    rw [mw_ne hi0, mw_ne (by unfold H4MemLayout.rCurQ H4MemLayout.rCurFs at *; omega),
      mw_ne (by unfold H4MemLayout.rCurQ H4MemLayout.rCurRemBits H4MemLayout.rCurFs at *; omega),
      mw_ne (by unfold H4MemLayout.rCurQ H4MemLayout.rCurTwoLl H4MemLayout.rCurFs at *; omega),
      mw_ne (by unfold H4MemLayout.rCurQ H4MemLayout.rCurLl H4MemLayout.rCurFs at *; omega),
      mw_ne (by unfold H4MemLayout.rCurQ H4MemLayout.rCurFs at *; omega)]
  have hrQ13 : s13.mem H4MemLayout.rCurQ = GoldilocksExt5.embed (Goldilocks.ofNat qCount) := by
    rw [hs13]; dsimp only
    rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_eq, hrNat]
    exact hrt.1 qCount hqOpt
  have hrLl13 : s13.mem H4MemLayout.rCurLl = GoldilocksExt5.embed (Goldilocks.ofNat (sp.p.roundLeaves r)) := by
    rw [hs13]; dsimp only
    rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_eq, hrNat,
      mw_ne (by unfold H4MemLayout.rLl H4MemLayout.rCurQ; omega)]
    exact hrt.2.1
  have hrTwo13 : s13.mem H4MemLayout.rCurTwoLl = GoldilocksExt5.embed (Goldilocks.ofNat (2 ^ (sp.p.roundLeaves r))) := by
    rw [hs13]; dsimp only
    rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_eq, hrNat,
      mw_ne (by unfold H4MemLayout.rTwoLl H4MemLayout.rCurLl; omega),
      mw_ne (by unfold H4MemLayout.rTwoLl H4MemLayout.rCurQ; omega)]
    exact hrt.2.2.1
  have hrRem13 : s13.mem H4MemLayout.rCurRemBits = GoldilocksExt5.embed (Goldilocks.ofNat (32 - sp.p.roundLeaves r)) := by
    rw [hs13]; dsimp only
    rw [mw_ne (by decide), mw_ne (by decide), mw_eq, hrNat,
      mw_ne (by unfold H4MemLayout.rRemBits H4MemLayout.rCurTwoLl; omega),
      mw_ne (by unfold H4MemLayout.rRemBits H4MemLayout.rCurLl; omega),
      mw_ne (by unfold H4MemLayout.rRemBits H4MemLayout.rCurQ; omega)]
    exact hrt.2.2.2.1
  have hrFs13 : s13.mem H4MemLayout.rCurFs = GoldilocksExt5.embed (Goldilocks.ofNat ((r + 1) * 3)) := by
    rw [hs13]; dsimp only
    rw [mw_ne (by decide), mw_eq, hrNat,
      mw_ne (by unfold H4MemLayout.rFs H4MemLayout.rCurRemBits; omega),
      mw_ne (by unfold H4MemLayout.rFs H4MemLayout.rCurTwoLl; omega),
      mw_ne (by unfold H4MemLayout.rFs H4MemLayout.rCurLl; omega),
      mw_ne (by unfold H4MemLayout.rFs H4MemLayout.rCurQ; omega), ← hfold]
    exact hrt.2.2.2.2
  -- `b+14..26 → b+27`: 3 deg-2 sumcheck rounds:
  obtain ⟨scBs, ch1, rAlphas, cl1, f14, s14, hrAlSz, hf14, hstep14, hst14, hscOpt, hallL14,
    hrAlM14, hallM14, hcl14, hch14, hf14', hkept14, hr14⟩ :=
    phase3b_scLoop_k3 hs h3b hpcs hallSz (by omega) (by rw [hs13])
      (coreFrame_of_ge_bitrev hf
        (b2NextHOk_preserved hf.hnext (by rw [hs13]; dsimp only; omega)
          (hkeep13 _ (by decide) (by unfold H4MemLayout.b2NextH H4MemLayout.rCurQ H4MemLayout.rCurFs; omega)))
        (fun a ha => hkeep13 a (by unfold H4MemLayout.raL0 H4MemLayout.i0 at *; omega)
          (by unfold H4MemLayout.raL0 H4MemLayout.rCurQ H4MemLayout.rCurFs at *; omega))
        (fun a ha => hkeep13 a (by unfold H4MemLayout.bitrevT0 H4MemLayout.i0 at *; omega)
          (by unfold H4MemLayout.bitrevT0 H4MemLayout.rCurQ H4MemLayout.rCurFs at *; omega)))
      (chMemInv_mem_congr_core hch (by rw [hs13]; dsimp only; omega) (fun a ha => by
        have hcb := chCoreAddr_bounds ha
        exact hkeep13 a (by unfold H4MemLayout.i0; omega)
          (by unfold H4MemLayout.rCurQ H4MemLayout.rCurFs; omega)))
      (by rw [hs13]; dsimp only; rw [mw_eq]; rfl)
      (by rw [hkeep13 _ (by decide) (by unfold H4MemLayout.allAlphasLen H4MemLayout.rCurQ H4MemLayout.rCurFs; omega), hallLen])
      (by rw [hkeep13 _ (by decide) (by unfold H4MemLayout.claim H4MemLayout.rCurQ H4MemLayout.rCurFs; omega), hcl])
      (fun j hj => by rw [hkeep13 _ (by unfold H4MemLayout.allAlphas H4MemLayout.i0; omega)
        (by unfold H4MemLayout.allAlphas H4MemLayout.rCurQ H4MemLayout.rCurFs; omega), hallMem j hj])
      hr13
  have hrCur14 : (s14.mem H4MemLayout.rCur).c0 = Goldilocks.ofNat r := by
    rw [hkept14 _ ⟨chUnchanged_580_599 (by decide) (by decide), by decide, by decide, by decide,
      by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      by unfold H4MemLayout.rCur H4MemLayout.scCoeffs; omega,
      by unfold H4MemLayout.rCur H4MemLayout.allAlphas; omega,
      by unfold H4MemLayout.rCur H4MemLayout.roundAlphas; omega⟩,
      hkeep13 _ (by decide) (by unfold H4MemLayout.rCur H4MemLayout.rCurQ H4MemLayout.rCurFs; omega), hrCur]
  have hrc14 : ∀ a, H4MemLayout.rCurQ ≤ a → a ≤ H4MemLayout.rCurFs → s14.mem a = s13.mem a := fun a h1 h2 =>
    hkept14 a ⟨chUnchanged_580_599 (by unfold H4MemLayout.rCurQ at *; omega) (by unfold H4MemLayout.rCurFs at *; omega),
      by unfold H4MemLayout.rCurQ H4MemLayout.raL0 at *; omega, by unfold H4MemLayout.rCurQ H4MemLayout.raL1 at *; omega,
      by unfold H4MemLayout.rCurQ H4MemLayout.raL2 at *; omega, by unfold H4MemLayout.rCurQ H4MemLayout.arg0 at *; omega,
      by unfold H4MemLayout.rCurQ H4MemLayout.arg1 at *; omega, by unfold H4MemLayout.rCurQ H4MemLayout.arg2 at *; omega,
      by unfold H4MemLayout.rCurQ H4MemLayout.ret0 at *; omega, by unfold H4MemLayout.rCurQ H4MemLayout.tmpSt at *; omega,
      by unfold H4MemLayout.rCurQ H4MemLayout.claim at *; omega, by unfold H4MemLayout.rCurQ H4MemLayout.i0 at *; omega,
      by unfold H4MemLayout.rCurQ H4MemLayout.allAlphasLen at *; omega, by unfold H4MemLayout.rCurQ H4MemLayout.t5 at *; omega,
      by unfold H4MemLayout.rCurQ H4MemLayout.t6 at *; omega, by unfold H4MemLayout.rCurQ H4MemLayout.t7 at *; omega,
      by unfold H4MemLayout.rCurQ H4MemLayout.subI0 at *; omega, by unfold H4MemLayout.rCurQ H4MemLayout.subI2 at *; omega,
      by unfold H4MemLayout.rCurQ H4MemLayout.subT0 at *; omega, by unfold H4MemLayout.rCurQ H4MemLayout.subT1 at *; omega,
      by unfold H4MemLayout.rCurQ H4MemLayout.subT2 at *; omega,
      by unfold H4MemLayout.rCurQ H4MemLayout.scCoeffs at *; omega,
      by unfold H4MemLayout.rCurFs H4MemLayout.allAlphas at *; omega,
      by unfold H4MemLayout.rCurFs H4MemLayout.roundAlphas at *; omega⟩
  -- `b+27..28`: branch on final (`r = sp.numRounds - 1`) vs non-final (`r + 1 < sp.numRounds`):
  obtain ⟨_, f15, hf15, hr15⟩ := elim_loadA0_abs (by rw [hst14]; ps_at h3b.hNonFin, 0) (gl_lt_order_of_le_65536 (by decide)) hr14
  by_cases hfin : r + 1 = sp.numRounds
  · -- Final round (`b+35..46 → pcs.phase3c`): read `sp.resLen` residual coeffs + `chObsExt5 8`
    have hfinBeq : (r + 1 == sp.numRounds) = true := beq_iff_eq.mpr hfin
    obtain ⟨f16, hf16, hr16⟩ := elim_brEq_taken (by ps_at h3b.hNonFin, 1) (by omega)
      (by dsimp only; rw [hrCur14]; congr 1; omega) hr15
    obtain ⟨_, f17, hf17, hr17⟩ := elim_storeImm_abs (by ps_at h3b.hNonFin, 8) (gl_lt_order_of_le_65536 (by decide)) hr16; dsimp only at hr17
    obtain ⟨resVals, f18, s18, hresSz, hf18, hstep18, hst18, hresM18, hkept18, hr18⟩ :=
      phase3b_resLoop hs h3b hpcs hresLe rfl (by dsimp only; rw [mw_eq]; rfl) hr17
    -- `b+43..46`: `chObsExt5 8 residual sp.resLen`
    obtain ⟨_, f19, hf19, hr19⟩ := elim_storeImm_abs (by rw [hst18]; ps_at h3b.hResEnd, 1) (gl_lt_order_of_le_65536 (by decide)) hr18
    obtain ⟨_, f20, hf20, hr20⟩ := elim_storeImm_abs (by ps_at h3b.hResEnd, 2) (gl_lt_order_of_le_65536 (by decide)) hr19; dsimp only at hr20
    obtain ⟨_, f21, hf21, hr21⟩ := elim_storeImm_abs (by ps_at h3b.hResEnd, 3) (gl_lt_order_of_le_65536 (by decide)) hr20; dsimp only at hr21
    obtain ⟨_, f22, hf22, hr22⟩ := elim_storeImm_abs (by ps_at h3b.hResEnd, 4) (gl_lt_order_of_le_65536 (by decide)) hr21; dsimp only at hr22
    have hkeep18_14 : ∀ a, a ≠ H4MemLayout.raL0 → a ≠ H4MemLayout.ret0 → a ≠ H4MemLayout.i0 →
        ¬(H4MemLayout.residual ≤ a ∧ a < H4MemLayout.residual + H4MemLayout.maxResidual) →
        s18.mem a = s14.mem a := fun a h1 h2 h3 h4 => by
      rw [hkept18 a ⟨h1, h2, h3, h4⟩]; dsimp only; rw [mw_ne h3]
    obtain ⟨pend2, f23, s23, hf23, hstep23, hst23, hpend2, hch23, hf23', hkept23, hr23⟩ :=
      call_chObsExt5 (domId := 8) (src := H4MemLayout.residual) (xs := resVals) hs hpcs rfl
        (coreFrame_preserved hf14'
          (b2NextHOk_preserved hf14'.hnext (by dsimp only at hstep18 ⊢; omega) (by
            dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_ne (by decide),
              hkeep18_14 _ (by decide) (by decide) (by decide)
                (by rw [hresEq]; unfold H4MemLayout.b2NextH; omega)]))
          (fun a ha => by dsimp only; rw [mw_ne (by omega), mw_ne (by unfold H4MemLayout.raL0 H4MemLayout.arg2 at *; omega),
            mw_ne (by unfold H4MemLayout.raL0 H4MemLayout.arg1 at *; omega),
            mw_ne (by unfold H4MemLayout.raL0 H4MemLayout.arg0 at *; omega),
            hkeep18_14 a (by omega) (by unfold H4MemLayout.raL0 H4MemLayout.ret0 at *; omega)
              (by unfold H4MemLayout.raL0 H4MemLayout.i0 at *; omega)
              (by rw [hresEq]; unfold H4MemLayout.raL0 at *; omega)])
          (fun a ha => by dsimp only; rw [mw_ne (by unfold H4MemLayout.bitrevT0 H4MemLayout.raL0 at *; omega),
            mw_ne (by unfold H4MemLayout.bitrevT0 H4MemLayout.arg2 at *; omega),
            mw_ne (by unfold H4MemLayout.bitrevT0 H4MemLayout.arg1 at *; omega),
            mw_ne (by unfold H4MemLayout.bitrevT0 H4MemLayout.arg0 at *; omega),
            hkeep18_14 a (by unfold H4MemLayout.bitrevT0 H4MemLayout.raL0 at *; omega)
              (by unfold H4MemLayout.bitrevT0 H4MemLayout.ret0 at *; omega)
              (by unfold H4MemLayout.bitrevT0 H4MemLayout.i0 at *; omega)
              (by rw [hresEq]; unfold H4MemLayout.bitrevT3 H4MemLayout.maxResidual at *; omega)])
          (fun a ha => by
            have hnd3468 := nodes_ge_3468 sp.L
            dsimp only; rw [mw_ne (by unfold H4MemLayout.raL0; omega),
              mw_ne (by unfold H4MemLayout.arg2; omega),
              mw_ne (by unfold H4MemLayout.arg1; omega),
              mw_ne (by unfold H4MemLayout.arg0; omega),
              hkeep18_14 a (by unfold H4MemLayout.raL0; omega) (by unfold H4MemLayout.ret0; omega)
                (by unfold H4MemLayout.i0; omega) (by rw [hresEq]; unfold H4MemLayout.maxResidual; omega)]))
        (chMemInv_mem_congr_core hch14 (by dsimp only at hstep18 ⊢; omega) (fun a ha => by
          have hcb := chCoreAddr_bounds ha; dsimp only
          rw [mw_ne (by unfold H4MemLayout.raL0; omega), mw_ne (by unfold H4MemLayout.arg2; omega),
            mw_ne (by unfold H4MemLayout.arg1; omega), mw_ne (by unfold H4MemLayout.arg0; omega),
            hkeep18_14 a (by unfold H4MemLayout.raL0; omega) (by unfold H4MemLayout.ret0; omega)
              (by unfold H4MemLayout.i0; omega) (by rw [hresEq]; omega)]))
        (by decide)
        (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_eq])
        (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_eq]; rfl)
        (by dsimp only; rw [mw_ne (by decide), mw_eq, hresSz])
        (by unfold H4MemLayout.maxResidual at *; omega)
        (by rw [hresEq]; unfold H4MemLayout.maxResidual Goldilocks.order at *; omega)
        (fun j hj => by dsimp only; rw [mw_ne (by rw [hresEq]; unfold H4MemLayout.raL0; omega),
          mw_ne (by rw [hresEq]; unfold H4MemLayout.arg2; omega),
          mw_ne (by rw [hresEq]; unfold H4MemLayout.arg1; omega),
          mw_ne (by rw [hresEq]; unfold H4MemLayout.arg0; omega), hresM18 j hj])
        (fun k _ => soteLoopUntouched_of_chUnchanged (chUnchanged_ge_616 (by rw [hresEq]; omega))
          (by rw [hresEq]; unfold H4MemLayout.raL2; omega) (by rw [hresEq]; unfold H4MemLayout.subI0; omega)
          (by rw [hresEq]; unfold H4MemLayout.subI2; omega) (by rw [hresEq]; unfold H4MemLayout.subT0; omega)
          (by rw [hresEq]; unfold H4MemLayout.subT1; omega))
        (by dsimp only; rw [mw_eq]; rfl) (by omega) hr22
    dsimp only at hpend2
    have hkeep23_14 : ∀ a, ChUnchanged a → a ≠ H4MemLayout.raL0 → a ≠ H4MemLayout.raL2 →
        a ≠ H4MemLayout.arg0 → a ≠ H4MemLayout.arg1 → a ≠ H4MemLayout.arg2 →
        a ≠ H4MemLayout.ret0 → a ≠ H4MemLayout.tmpSt → a ≠ H4MemLayout.i0 →
        a ≠ H4MemLayout.subI0 → a ≠ H4MemLayout.subI2 →
        a ≠ H4MemLayout.subT0 → a ≠ H4MemLayout.subT1 → a ≠ H4MemLayout.subT2 →
        ¬(H4MemLayout.residual ≤ a ∧ a < H4MemLayout.residual + H4MemLayout.maxResidual) →
        s23.mem a = s14.mem a := fun a hch' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 => by
      rw [hkept23 a ⟨hch', h3, h4, h2, h9, h10, h11, h12, h13, h7⟩]; dsimp only
      rw [mw_ne h1, mw_ne h5, mw_ne h4, mw_ne h3, hkeep18_14 a h1 h6 h8 h14]
    have hresM23 : MemHasExt5Array s23.mem H4MemLayout.residual resVals := fun j hj => by
      rw [hkept23 _ ⟨chUnchanged_ge_616 (by rw [hresEq]; omega),
        by rw [hresEq]; unfold H4MemLayout.arg0; omega, by rw [hresEq]; unfold H4MemLayout.arg1; omega,
        by rw [hresEq]; unfold H4MemLayout.raL2; omega, by rw [hresEq]; unfold H4MemLayout.subI0; omega,
        by rw [hresEq]; unfold H4MemLayout.subI2; omega, by rw [hresEq]; unfold H4MemLayout.subT0; omega,
        by rw [hresEq]; unfold H4MemLayout.subT1; omega, by rw [hresEq]; unfold H4MemLayout.subT2; omega,
        by rw [hresEq]; unfold H4MemLayout.tmpSt; omega⟩]; dsimp only
      rw [mw_ne (by rw [hresEq]; unfold H4MemLayout.raL0; omega),
        mw_ne (by rw [hresEq]; unfold H4MemLayout.arg2; omega),
        mw_ne (by rw [hresEq]; unfold H4MemLayout.arg1; omega),
        mw_ne (by rw [hresEq]; unfold H4MemLayout.arg0; omega), hresM18 j hj]
    have hrc23 : ∀ a, H4MemLayout.rCurQ ≤ a → a ≤ H4MemLayout.rCurFs → s23.mem a = s13.mem a := fun a h1 h2 => by
      rw [hkeep23_14 a (chUnchanged_580_599 (by unfold H4MemLayout.rCurQ at *; omega) (by unfold H4MemLayout.rCurFs at *; omega))
        (by unfold H4MemLayout.rCurQ H4MemLayout.raL0 at *; omega) (by unfold H4MemLayout.rCurQ H4MemLayout.raL2 at *; omega)
        (by unfold H4MemLayout.rCurQ H4MemLayout.arg0 at *; omega) (by unfold H4MemLayout.rCurQ H4MemLayout.arg1 at *; omega)
        (by unfold H4MemLayout.rCurQ H4MemLayout.arg2 at *; omega) (by unfold H4MemLayout.rCurQ H4MemLayout.ret0 at *; omega)
        (by unfold H4MemLayout.rCurQ H4MemLayout.tmpSt at *; omega) (by unfold H4MemLayout.rCurQ H4MemLayout.i0 at *; omega)
        (by unfold H4MemLayout.rCurQ H4MemLayout.subI0 at *; omega) (by unfold H4MemLayout.rCurQ H4MemLayout.subI2 at *; omega)
        (by unfold H4MemLayout.rCurQ H4MemLayout.subT0 at *; omega) (by unfold H4MemLayout.rCurQ H4MemLayout.subT1 at *; omega)
        (by unfold H4MemLayout.rCurQ H4MemLayout.subT2 at *; omega)
        (by rw [hresEq]; unfold H4MemLayout.rCurFs at *; omega)]
      exact hrc14 a h1 h2
    refine ⟨scBs ++ pushExt5Slice resVals, ch1, ch1, pend2, cl1, rAlphas,
      default, (GoldilocksExt5.zero, GoldilocksExt5.zero), (GoldilocksExt5.zero, GoldilocksExt5.zero),
      resVals, f23, s23, hrAlSz,
      by clear * - hf1 hf2 hf3 hf4 hf5 hf6 hf7 hf8 hf9 hf10 hf11 hf12 hf13 hf14 hf15 hf16 hf17 hf18 hf19 hf20 hf21 hf22 hf23; omega,
      by rw [hs13] at hstep14; clear * - hstep14 hstep18 hstep23; dsimp only at *; omega,
      by rw [hst23, ← h3cEq], by simp only [hfinBeq, ↓reduceIte]; exact ⟨hresSz, hresM23⟩, ?_,
      by rw [hrc23 _ (by decide) (by decide), hrQ13],
      by rw [hrc23 _ (by decide) (by decide), hrLl13],
      by rw [hrc23 _ (by decide) (by decide), hrTwo13],
      by rw [hrc23 _ (by decide) (by decide), hrRem13],
      by rw [hrc23 _ (by decide) (by decide), hrFs13],
      by rw [hkeep23_14 _ (chUnchanged_488_572 (by decide) (by decide)) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by rw [hresEq]; unfold H4MemLayout.allAlphasLen; omega), hallL14],
      fun j hj => by
        rw [hkeep23_14 _ (chUnchanged_ge_616 (by unfold H4MemLayout.roundAlphas; omega))
          (by unfold H4MemLayout.roundAlphas H4MemLayout.raL0; omega) (by unfold H4MemLayout.roundAlphas H4MemLayout.raL2; omega)
          (by unfold H4MemLayout.roundAlphas H4MemLayout.arg0; omega) (by unfold H4MemLayout.roundAlphas H4MemLayout.arg1; omega)
          (by unfold H4MemLayout.roundAlphas H4MemLayout.arg2; omega) (by unfold H4MemLayout.roundAlphas H4MemLayout.ret0; omega)
          (by unfold H4MemLayout.roundAlphas H4MemLayout.tmpSt; omega) (by unfold H4MemLayout.roundAlphas H4MemLayout.i0; omega)
          (by unfold H4MemLayout.roundAlphas H4MemLayout.subI0; omega) (by unfold H4MemLayout.roundAlphas H4MemLayout.subI2; omega)
          (by unfold H4MemLayout.roundAlphas H4MemLayout.subT0; omega) (by unfold H4MemLayout.roundAlphas H4MemLayout.subT1; omega)
          (by unfold H4MemLayout.roundAlphas H4MemLayout.subT2; omega)
          (by rw [hresEq]; unfold H4MemLayout.roundAlphas; omega), hrAlM14 j hj],
      fun j hj => by
        have hj32 : j < 32 := by simp only [Array.size_append, hrAlSz] at hj; omega
        rw [hkeep23_14 _ (chUnchanged_ge_616 (by unfold H4MemLayout.allAlphas; omega))
          (by unfold H4MemLayout.allAlphas H4MemLayout.raL0; omega) (by unfold H4MemLayout.allAlphas H4MemLayout.raL2; omega)
          (by unfold H4MemLayout.allAlphas H4MemLayout.arg0; omega) (by unfold H4MemLayout.allAlphas H4MemLayout.arg1; omega)
          (by unfold H4MemLayout.allAlphas H4MemLayout.arg2; omega) (by unfold H4MemLayout.allAlphas H4MemLayout.ret0; omega)
          (by unfold H4MemLayout.allAlphas H4MemLayout.tmpSt; omega) (by unfold H4MemLayout.allAlphas H4MemLayout.i0; omega)
          (by unfold H4MemLayout.allAlphas H4MemLayout.subI0; omega) (by unfold H4MemLayout.allAlphas H4MemLayout.subI2; omega)
          (by unfold H4MemLayout.allAlphas H4MemLayout.subT0; omega) (by unfold H4MemLayout.allAlphas H4MemLayout.subT1; omega)
          (by unfold H4MemLayout.allAlphas H4MemLayout.subT2; omega)
          (by rw [hresEq]; unfold H4MemLayout.allAlphas; omega), hallM14 j hj],
      by rw [hkeep23_14 _ (chUnchanged_488_572 (by decide) (by decide)) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by rw [hresEq]; unfold H4MemLayout.claim; omega), hcl14],
      hch23, hf23', fun a ha => by
        rw [hkeep23_14 a ha.1 ha.2.1 ha.2.2.2.1 ha.2.2.2.2.1 ha.2.2.2.2.2.1 ha.2.2.2.2.2.2.1
          ha.2.2.2.2.2.2.2.1 ha.2.2.2.2.2.2.2.2.1 ha.2.2.2.2.2.2.2.2.2.2.1
          ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
          hkept14 a ⟨ha.1, ha.2.1, ha.2.2.1, ha.2.2.2.1, ha.2.2.2.2.1, ha.2.2.2.2.2.1,
            ha.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.2.2.1,
            ha.2.2.2.2.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.2.2.2.2.2.1,
            ha.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
            ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
            ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
            ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
            ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩,
          hkeep13 a ha.2.2.2.2.2.2.2.2.2.2.1 ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1], hr23⟩
    rcases hscOpt with hst | hsc
    · exact Or.inl hst
    · right; intro cur rest hfr
      rw [ByteArray.append_assoc] at hfr
      obtain ⟨hrunSc, hfr1⟩ := hsc cur (pushExt5Slice resVals ++ rest) hfr
      obtain ⟨hforRes, hfr2⟩ := forIn_range_readResVals resVals hresSz
        { cur with front := cur.front + scBs.size } rest (Array.mkEmpty sp.resLen) ByteArray.empty hfr1
      rw [Array.mkEmpty_eq, Array.empty_append, byteArray_empty_append] at hforRes
      have hpendEq : pend2.apply ch1 =
          observeTaggedWith blake2bWhirOracle ch1 .whirSumcheck (pushExt5Slice resVals) := by
        rw [hpend2, show blake2bDomainOfId 8 = .whirSumcheck from rfl]
        unfold ChPend.apply observeTaggedWith blake2bWhirOracle pushExt5Slice; dsimp only
        rw [rawDigToDigest_digestToRawDig]
      refine ⟨scBs.size, by rw [ByteArray.size_append]; omega, hrunSc, ?_, ?_⟩
      · simp only [hfinBeq, ↓reduceIte]
        rw [ByteArray.size_append, pushExt5Slice_size, hresSz, ← Nat.add_assoc]
        exact ⟨hforRes, hpendEq⟩
      · rw [ByteArray.size_append, pushExt5Slice_size, hresSz, ← Nat.add_assoc]; exact hfr2
  · -- Non-final round (`b+29..34 → pcs.phase3c`): `readDigW8 nextRootW`, `chObsW8 nextRootW`, `sampReadOod`, `jmp`
    have hfinBeq : (r + 1 == sp.numRounds) = false := beq_false_of_ne hfin
    obtain ⟨f16, hf16, hr16⟩ := elim_brEq_notTaken (by ps_at h3b.hNonFin, 1) (by omega)
      (by dsimp only; rw [hrCur14]
          exact gl_ofNat_ne_of_ne (by unfold Goldilocks.order; omega) (by unfold Goldilocks.order; omega) (by omega)) hr15
    -- `b+29..30`: `readDigW8 nextRootW`
    obtain ⟨_, f17, hf17, hr17⟩ := elim_storeImm_abs (by ps_at h3b.hNonFin, 2) (gl_lt_order_of_le_65536 (by decide)) hr16; dsimp only at hr17
    obtain ⟨_, f18, hf18, hr18⟩ := elim_storeImm_abs (by ps_at h3b.hNonFin, 3) (gl_lt_order_of_le_65536 (by decide)) hr17; dsimp only at hr18
    obtain ⟨wsNextRoot, f19, s19, hf19, hstep19, hst19, hnr19_raw, hkept19, hr19⟩ :=
      sub_readDigW8_spec (dst := H4MemLayout.nextRootW) hs.hReadDigW8 rfl
        (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), hf14'.hsc.1])
        (by dsimp only; rw [mw_ne (by decide), mw_eq]; rfl) (by decide)
        (fun k hk => ⟨by unfold H4MemLayout.nextRootW H4MemLayout.constZero; omega,
          by unfold H4MemLayout.nextRootW H4MemLayout.raL0; omega,
          by unfold H4MemLayout.nextRootW H4MemLayout.arg0; omega,
          by unfold H4MemLayout.nextRootW H4MemLayout.subI0; omega⟩)
        (by dsimp only; rw [mw_eq]; rfl) (by omega) hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hr18
    -- `b+31..32`: `chObsW8 nextRootW`
    obtain ⟨_, f20, hf20, hr20⟩ := elim_storeImm_abs (by rw [hst19]; ps_at h3b.hNonFin, 4) (gl_lt_order_of_le_65536 (by decide)) hr19
    obtain ⟨_, f21, hf21, hr21⟩ := elim_storeImm_abs (by ps_at h3b.hNonFin, 5) (gl_lt_order_of_le_65536 (by decide)) hr20; dsimp only at hr21
    obtain ⟨pend1, f22, s22, hf22, hstep22, hst22, hpend1, hch22, hkept22, hr22⟩ :=
      sub_chObsW8_spec (src := H4MemLayout.nextRootW) (ws := wsNextRoot)
        hs.hChObsW8 hs.hCopyW8 (scheduleSlices_isFailTrap hs) rfl
        (chMemInv_mem_congr_core hch14 (by dsimp only at hstep19 ⊢; omega) (fun a ha => by
          have hcb := chCoreAddr_bounds ha; dsimp only
          rw [mw_ne (by unfold H4MemLayout.raL0; omega), mw_ne (by unfold H4MemLayout.arg0; omega),
            hkept19 a ⟨by unfold H4MemLayout.subI0; omega, by unfold H4MemLayout.nextRootW; omega⟩]
          dsimp only; rw [mw_ne (by unfold H4MemLayout.raL0; omega), mw_ne (by unfold H4MemLayout.arg0; omega)]))
        (by dsimp only; rw [mw_ne (by decide), mw_eq]; rfl) (by decide)
        (fun k => by dsimp only; rw [mw_ne (by unfold H4MemLayout.nextRootW H4MemLayout.raL0; omega),
          mw_ne (by unfold H4MemLayout.nextRootW H4MemLayout.arg0; omega)]; exact hnr19_raw k)
        (fun k hk => ⟨by unfold H4MemLayout.nextRootW H4MemLayout.chOutPos; omega,
          by unfold H4MemLayout.nextRootW H4MemLayout.chOutHalf; omega,
          by unfold H4MemLayout.nextRootW H4MemLayout.chPendCnt; omega,
          by unfold H4MemLayout.nextRootW H4MemLayout.arg0; omega,
          by unfold H4MemLayout.nextRootW H4MemLayout.arg1; omega,
          by unfold H4MemLayout.nextRootW H4MemLayout.subI0; omega,
          by unfold H4MemLayout.nextRootW H4MemLayout.raL0; omega,
          by unfold H4MemLayout.nextRootW H4MemLayout.chPend0W; omega,
          by unfold H4MemLayout.nextRootW H4MemLayout.chPend1W; omega⟩)
        (by dsimp only; rw [mw_eq]; rfl) (by omega)
        hb.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hb.2.2.2.1 hb.2.2.2.2.1 hr21
    dsimp only at hpend1; subst hpend1
    -- `b+33`: `sampReadOod`, then `b+34`: `jmp pcs.phase3c`
    obtain ⟨_, f23, hf23, hr23⟩ := elim_storeImm_abs (by rw [hst22]; ps_at h3b.hNonFin, 6) (gl_lt_order_of_le_65536 (by decide)) hr22
    have hkeep22_14 : ∀ a, ChUnchanged a → a ≠ H4MemLayout.raL0 → a ≠ H4MemLayout.arg0 →
        a ≠ H4MemLayout.arg1 → a ≠ H4MemLayout.subI0 →
        ¬(H4MemLayout.nextRootW ≤ a ∧ a < H4MemLayout.nextRootW + 8) →
        s22.mem a = s14.mem a := fun a hch' h1 h2 h3 h4 h5 => by
      rw [hkept22 a ⟨hch'.2.2.2.2.1, hch'.2.2.2.2.2.2.1, hch'.2.2.2.2.2.1, h3, h4,
        hch'.2.2.2.2.2.2.2.2.1, hch'.2.2.2.2.2.2.2.2.2.1⟩]; dsimp only
      rw [mw_ne h1, mw_ne h2, hkept19 a ⟨h4, h5⟩]; dsimp only; rw [mw_ne h1, mw_ne h2]
    obtain ⟨hcan24, p0, p1, v0, v1, ch2, pend2, f24, s24, hf24, hstep24, hst24, hoodSpec, hp0, hp1, hv0, hv1,
      hch24, hnext24, hkept24, hr24⟩ :=
      sub_sampReadOod_spec hs.hSampReadOod hs.hReadExt5 hs.hChObsExt5 hs.hSoteFlush hs.hB2UnpackRaw
        hs.hChObsW8 hs.hCopyW8 hs.hChSampExt5 hs.hChFlushRaw hs.hB2PackW16 hs.hZeroB2From1
        hs.hZeroB2_0To8 hs.hChRefillRaw (scheduleSlices_isFailTrap hs) hb.1 hb.2.1 hb.2.2.1
        hoodN rfl
        (by dsimp only; rw [mw_ne (by decide), hkeep22_14 _ (chUnchanged_lt_378 (by decide)) (by decide)
            (by decide) (by decide) (by decide) (by unfold H4MemLayout.constZero H4MemLayout.nextRootW; omega), hf14'.hsc.1])
        (by dsimp only; rw [mw_ne (by decide), hkeep22_14 _ (chUnchanged_lt_378 (by decide)) (by decide)
            (by decide) (by decide) (by decide) (by unfold H4MemLayout.constExtX2 H4MemLayout.nextRootW; omega), hf14'.hsc.2.2.1])
        (b2NextHOk_preserved hf14'.hnext (by dsimp only at hstep19 hstep22 ⊢; omega) (by
          dsimp only; rw [mw_ne (by decide),
            hkept22 _ ⟨by decide, by decide, by decide, by decide, by decide,
              by unfold H4MemLayout.b2NextH H4MemLayout.chPend0W; omega,
              by unfold H4MemLayout.b2NextH H4MemLayout.chPend1W; omega⟩]
          dsimp only; rw [mw_ne (by decide), mw_ne (by decide),
            hkept19 _ ⟨by decide, by unfold H4MemLayout.b2NextH H4MemLayout.nextRootW; omega⟩]
          dsimp only; rw [mw_ne (by decide), mw_ne (by decide)]))
        (chMemInv_mem_congr_core hch22 (by dsimp only; omega) (fun a ha => by
          have hcb := chCoreAddr_bounds ha; dsimp only; rw [mw_ne (by unfold H4MemLayout.raL0; omega)]))
        (by dsimp only; rw [mw_eq]; rfl) (by omega)
        hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hb.2.2.2.2.2.1
        hb.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hb.2.2.2.1 hb.2.2.2.2.1
        hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hr23
    let nextRoot : Digest64 := rawDigToDigest wsNextRoot
    have hnr19 : MemHasDigestW8 s19.mem H4MemLayout.nextRootW nextRoot :=
      memHasRawW8_upgrade hnr19_raw hcan24
    obtain ⟨f25, hf25, hr25⟩ := elim_jmp (by rw [hst24]; ps_at h3b.hNonFin, 7) hr24
    obtain ⟨s25, hs25, hr25⟩ : ∃ s25, s25 = _ ∧ runWhirVerFsmFuel table pubIo memSize tape f25 s25 = some true := ⟨_, rfl, hr25⟩
    have hkeep25_22 : ∀ a, ChUnchanged a → a ≠ H4MemLayout.raL0 → a ≠ H4MemLayout.raL1 →
        a ≠ H4MemLayout.raL2 → a ≠ H4MemLayout.arg0 → a ≠ H4MemLayout.arg1 → a ≠ H4MemLayout.arg2 →
        a ≠ H4MemLayout.ret0 → a ≠ H4MemLayout.tmpSt → a ≠ H4MemLayout.t6 → a ≠ H4MemLayout.t7 →
        a ≠ H4MemLayout.subI0 → a ≠ H4MemLayout.subI2 →
        a ≠ H4MemLayout.subT0 → a ≠ H4MemLayout.subT1 → a ≠ H4MemLayout.subT2 →
        ¬(H4MemLayout.oodPts ≤ a ∧ a < H4MemLayout.oodPts + 2) →
        ¬(H4MemLayout.oodVals ≤ a ∧ a < H4MemLayout.oodVals + 2) →
        s25.mem a = s22.mem a := fun a hch' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 => by
      rw [hs25]; dsimp only
      rw [hkept24 a ⟨hch', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩]
      dsimp only; rw [mw_ne h1]
    have hnr25 : MemHasDigestW8 s25.mem H4MemLayout.nextRootW nextRoot := fun j hj => by
      rw [hkeep25_22 _ (chUnchanged_432_455 (by unfold H4MemLayout.nextRootW; omega) (by unfold H4MemLayout.nextRootW; omega))
        (by unfold H4MemLayout.nextRootW H4MemLayout.raL0; omega) (by unfold H4MemLayout.nextRootW H4MemLayout.raL1; omega)
        (by unfold H4MemLayout.nextRootW H4MemLayout.raL2; omega) (by unfold H4MemLayout.nextRootW H4MemLayout.arg0; omega)
        (by unfold H4MemLayout.nextRootW H4MemLayout.arg1; omega) (by unfold H4MemLayout.nextRootW H4MemLayout.arg2; omega)
        (by unfold H4MemLayout.nextRootW H4MemLayout.ret0; omega) (by unfold H4MemLayout.nextRootW H4MemLayout.tmpSt; omega)
        (by unfold H4MemLayout.nextRootW H4MemLayout.t6; omega) (by unfold H4MemLayout.nextRootW H4MemLayout.t7; omega)
        (by unfold H4MemLayout.nextRootW H4MemLayout.subI0; omega) (by unfold H4MemLayout.nextRootW H4MemLayout.subI2; omega)
        (by unfold H4MemLayout.nextRootW H4MemLayout.subT0; omega) (by unfold H4MemLayout.nextRootW H4MemLayout.subT1; omega)
        (by unfold H4MemLayout.nextRootW H4MemLayout.subT2; omega)
        (by unfold H4MemLayout.nextRootW H4MemLayout.oodPts; omega) (by unfold H4MemLayout.nextRootW H4MemLayout.oodVals; omega),
        hkept22 _ ⟨by unfold H4MemLayout.nextRootW H4MemLayout.chOutPos; omega,
          by unfold H4MemLayout.nextRootW H4MemLayout.chOutHalf; omega,
          by unfold H4MemLayout.nextRootW H4MemLayout.chPendCnt; omega,
          by unfold H4MemLayout.nextRootW H4MemLayout.arg1; omega,
          by unfold H4MemLayout.nextRootW H4MemLayout.subI0; omega,
          by unfold H4MemLayout.nextRootW H4MemLayout.chPend0W; omega,
          by unfold H4MemLayout.nextRootW H4MemLayout.chPend1W; omega⟩]
      dsimp only; rw [mw_ne (by unfold H4MemLayout.nextRootW H4MemLayout.raL0; omega),
        mw_ne (by unfold H4MemLayout.nextRootW H4MemLayout.arg0; omega), hnr19 j hj]
    have hkeep25_14 : ∀ a, ChUnchanged a → a ≠ H4MemLayout.raL0 → a ≠ H4MemLayout.raL1 →
        a ≠ H4MemLayout.raL2 → a ≠ H4MemLayout.arg0 → a ≠ H4MemLayout.arg1 → a ≠ H4MemLayout.arg2 →
        a ≠ H4MemLayout.ret0 → a ≠ H4MemLayout.tmpSt → a ≠ H4MemLayout.t6 → a ≠ H4MemLayout.t7 →
        a ≠ H4MemLayout.subI0 → a ≠ H4MemLayout.subI2 →
        a ≠ H4MemLayout.subT0 → a ≠ H4MemLayout.subT1 → a ≠ H4MemLayout.subT2 →
        ¬(H4MemLayout.nextRootW ≤ a ∧ a < H4MemLayout.nextRootW + 8) →
        ¬(H4MemLayout.oodPts ≤ a ∧ a < H4MemLayout.oodPts + 2) →
        ¬(H4MemLayout.oodVals ≤ a ∧ a < H4MemLayout.oodVals + 2) →
        s25.mem a = s14.mem a := fun a hch' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 => by
      rw [hkeep25_22 a hch' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h17 h18,
        hkeep22_14 a hch' h1 h4 h5 h11 h16]
    have hrc25 : ∀ a, H4MemLayout.rCurQ ≤ a → a ≤ H4MemLayout.rCurFs → s25.mem a = s13.mem a := fun a h1 h2 => by
      rw [hkeep25_14 a (chUnchanged_580_599 (by unfold H4MemLayout.rCurQ at *; omega) (by unfold H4MemLayout.rCurFs at *; omega))
        (by unfold H4MemLayout.rCurQ H4MemLayout.raL0 at *; omega) (by unfold H4MemLayout.rCurQ H4MemLayout.raL1 at *; omega)
        (by unfold H4MemLayout.rCurQ H4MemLayout.raL2 at *; omega) (by unfold H4MemLayout.rCurQ H4MemLayout.arg0 at *; omega)
        (by unfold H4MemLayout.rCurQ H4MemLayout.arg1 at *; omega) (by unfold H4MemLayout.rCurQ H4MemLayout.arg2 at *; omega)
        (by unfold H4MemLayout.rCurQ H4MemLayout.ret0 at *; omega) (by unfold H4MemLayout.rCurQ H4MemLayout.tmpSt at *; omega)
        (by unfold H4MemLayout.rCurQ H4MemLayout.t6 at *; omega) (by unfold H4MemLayout.rCurQ H4MemLayout.t7 at *; omega)
        (by unfold H4MemLayout.rCurQ H4MemLayout.subI0 at *; omega) (by unfold H4MemLayout.rCurQ H4MemLayout.subI2 at *; omega)
        (by unfold H4MemLayout.rCurQ H4MemLayout.subT0 at *; omega) (by unfold H4MemLayout.rCurQ H4MemLayout.subT1 at *; omega)
        (by unfold H4MemLayout.rCurQ H4MemLayout.subT2 at *; omega)
        (by unfold H4MemLayout.rCurQ H4MemLayout.nextRootW at *; omega)
        (by unfold H4MemLayout.rCurFs H4MemLayout.oodPts at *; omega)
        (by unfold H4MemLayout.rCurFs H4MemLayout.oodVals at *; omega)]
      exact hrc14 a h1 h2
    refine ⟨scBs ++ nextRoot.toBytes ++ (v0.pushBytes ByteArray.empty ++ v1.pushBytes ByteArray.empty),
      ch1, ch2, pend2, cl1, rAlphas, nextRoot, (p0, v0), (p1, v1), #[], f25, s25, hrAlSz,
      by clear * - hf1 hf2 hf3 hf4 hf5 hf6 hf7 hf8 hf9 hf10 hf11 hf12 hf13 hf14 hf15 hf16 hf17 hf18 hf19 hf20 hf21 hf22 hf23 hf24 hf25; omega,
      by rw [hs25]; rw [hs13] at hstep14; clear * - hstep14 hstep19 hstep22 hstep24; dsimp only at *; omega,
      by rw [hs25],
      by simp only [hfinBeq, Bool.false_eq_true, ↓reduceIte]
         exact ⟨hnr25, by rw [hs25]; exact hp0, by rw [hs25]; exact hp1, by rw [hs25]; exact hv0, by rw [hs25]; exact hv1⟩,
      ?_,
      by rw [hrc25 _ (by decide) (by decide), hrQ13],
      by rw [hrc25 _ (by decide) (by decide), hrLl13],
      by rw [hrc25 _ (by decide) (by decide), hrTwo13],
      by rw [hrc25 _ (by decide) (by decide), hrRem13],
      by rw [hrc25 _ (by decide) (by decide), hrFs13],
      by rw [hkeep25_14 _ (chUnchanged_488_572 (by decide) (by decide)) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide)
          (by unfold H4MemLayout.allAlphasLen H4MemLayout.nextRootW; omega)
          (by unfold H4MemLayout.allAlphasLen H4MemLayout.oodPts; omega)
          (by unfold H4MemLayout.allAlphasLen H4MemLayout.oodVals; omega), hallL14],
      fun j hj => by
        rw [hkeep25_14 _ (chUnchanged_ge_616 (by unfold H4MemLayout.roundAlphas; omega))
          (by unfold H4MemLayout.roundAlphas H4MemLayout.raL0; omega) (by unfold H4MemLayout.roundAlphas H4MemLayout.raL1; omega)
          (by unfold H4MemLayout.roundAlphas H4MemLayout.raL2; omega) (by unfold H4MemLayout.roundAlphas H4MemLayout.arg0; omega)
          (by unfold H4MemLayout.roundAlphas H4MemLayout.arg1; omega) (by unfold H4MemLayout.roundAlphas H4MemLayout.arg2; omega)
          (by unfold H4MemLayout.roundAlphas H4MemLayout.ret0; omega) (by unfold H4MemLayout.roundAlphas H4MemLayout.tmpSt; omega)
          (by unfold H4MemLayout.roundAlphas H4MemLayout.t6; omega) (by unfold H4MemLayout.roundAlphas H4MemLayout.t7; omega)
          (by unfold H4MemLayout.roundAlphas H4MemLayout.subI0; omega) (by unfold H4MemLayout.roundAlphas H4MemLayout.subI2; omega)
          (by unfold H4MemLayout.roundAlphas H4MemLayout.subT0; omega) (by unfold H4MemLayout.roundAlphas H4MemLayout.subT1; omega)
          (by unfold H4MemLayout.roundAlphas H4MemLayout.subT2; omega)
          (by unfold H4MemLayout.roundAlphas H4MemLayout.nextRootW; omega)
          (by unfold H4MemLayout.roundAlphas H4MemLayout.oodPts; omega)
          (by unfold H4MemLayout.roundAlphas H4MemLayout.oodVals; omega), hrAlM14 j hj],
      fun j hj => by
        have hj32 : j < 32 := by simp only [Array.size_append, hrAlSz] at hj; omega
        rw [hkeep25_14 _ (chUnchanged_ge_616 (by unfold H4MemLayout.allAlphas; omega))
          (by unfold H4MemLayout.allAlphas H4MemLayout.raL0; omega) (by unfold H4MemLayout.allAlphas H4MemLayout.raL1; omega)
          (by unfold H4MemLayout.allAlphas H4MemLayout.raL2; omega) (by unfold H4MemLayout.allAlphas H4MemLayout.arg0; omega)
          (by unfold H4MemLayout.allAlphas H4MemLayout.arg1; omega) (by unfold H4MemLayout.allAlphas H4MemLayout.arg2; omega)
          (by unfold H4MemLayout.allAlphas H4MemLayout.ret0; omega) (by unfold H4MemLayout.allAlphas H4MemLayout.tmpSt; omega)
          (by unfold H4MemLayout.allAlphas H4MemLayout.t6; omega) (by unfold H4MemLayout.allAlphas H4MemLayout.t7; omega)
          (by unfold H4MemLayout.allAlphas H4MemLayout.subI0; omega) (by unfold H4MemLayout.allAlphas H4MemLayout.subI2; omega)
          (by unfold H4MemLayout.allAlphas H4MemLayout.subT0; omega) (by unfold H4MemLayout.allAlphas H4MemLayout.subT1; omega)
          (by unfold H4MemLayout.allAlphas H4MemLayout.subT2; omega)
          (by unfold H4MemLayout.allAlphas H4MemLayout.nextRootW; omega)
          (by unfold H4MemLayout.allAlphas H4MemLayout.oodPts; omega)
          (by unfold H4MemLayout.allAlphas H4MemLayout.oodVals; omega), hallM14 j hj],
      by rw [hkeep25_14 _ (chUnchanged_488_572 (by decide) (by decide)) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide)
          (by unfold H4MemLayout.claim H4MemLayout.nextRootW; omega)
          (by unfold H4MemLayout.claim H4MemLayout.oodPts; omega)
          (by unfold H4MemLayout.claim H4MemLayout.oodVals; omega), hcl14],
      chMemInv_mem_congr_core hch24 (by rw [hs25]; dsimp only; omega) (fun _ _ => by rw [hs25]),
      coreFrame_of_ge_bitrev hf14'
        (b2NextHOk_preserved hnext24 (by rw [hs25]; dsimp only; omega) (by rw [hs25]))
        (fun a ha => hkeep25_14 a (chUnchanged_lt_378 (by unfold H4MemLayout.raL0 at *; omega))
          (by omega) (by unfold H4MemLayout.raL0 H4MemLayout.raL1 at *; omega)
          (by unfold H4MemLayout.raL0 H4MemLayout.raL2 at *; omega) (by unfold H4MemLayout.raL0 H4MemLayout.arg0 at *; omega)
          (by unfold H4MemLayout.raL0 H4MemLayout.arg1 at *; omega) (by unfold H4MemLayout.raL0 H4MemLayout.arg2 at *; omega)
          (by unfold H4MemLayout.raL0 H4MemLayout.ret0 at *; omega) (by unfold H4MemLayout.raL0 H4MemLayout.tmpSt at *; omega)
          (by unfold H4MemLayout.raL0 H4MemLayout.t6 at *; omega) (by unfold H4MemLayout.raL0 H4MemLayout.t7 at *; omega)
          (by unfold H4MemLayout.raL0 H4MemLayout.subI0 at *; omega) (by unfold H4MemLayout.raL0 H4MemLayout.subI2 at *; omega)
          (by unfold H4MemLayout.raL0 H4MemLayout.subT0 at *; omega) (by unfold H4MemLayout.raL0 H4MemLayout.subT1 at *; omega)
          (by unfold H4MemLayout.raL0 H4MemLayout.subT2 at *; omega)
          (by unfold H4MemLayout.raL0 H4MemLayout.nextRootW at *; omega)
          (by unfold H4MemLayout.raL0 H4MemLayout.oodPts at *; omega)
          (by unfold H4MemLayout.raL0 H4MemLayout.oodVals at *; omega))
        (fun a ha => hkeep25_14 a (chUnchanged_ge_616 (by unfold H4MemLayout.bitrevT0 at *; omega))
          (by unfold H4MemLayout.bitrevT0 H4MemLayout.raL0 at *; omega) (by unfold H4MemLayout.bitrevT0 H4MemLayout.raL1 at *; omega)
          (by unfold H4MemLayout.bitrevT0 H4MemLayout.raL2 at *; omega) (by unfold H4MemLayout.bitrevT0 H4MemLayout.arg0 at *; omega)
          (by unfold H4MemLayout.bitrevT0 H4MemLayout.arg1 at *; omega) (by unfold H4MemLayout.bitrevT0 H4MemLayout.arg2 at *; omega)
          (by unfold H4MemLayout.bitrevT0 H4MemLayout.ret0 at *; omega) (by unfold H4MemLayout.bitrevT0 H4MemLayout.tmpSt at *; omega)
          (by unfold H4MemLayout.bitrevT0 H4MemLayout.t6 at *; omega) (by unfold H4MemLayout.bitrevT0 H4MemLayout.t7 at *; omega)
          (by unfold H4MemLayout.bitrevT0 H4MemLayout.subI0 at *; omega) (by unfold H4MemLayout.bitrevT0 H4MemLayout.subI2 at *; omega)
          (by unfold H4MemLayout.bitrevT0 H4MemLayout.subT0 at *; omega) (by unfold H4MemLayout.bitrevT0 H4MemLayout.subT1 at *; omega)
          (by unfold H4MemLayout.bitrevT0 H4MemLayout.subT2 at *; omega)
          (by unfold H4MemLayout.bitrevT0 H4MemLayout.nextRootW at *; omega)
          (by unfold H4MemLayout.bitrevT0 H4MemLayout.oodPts at *; omega)
          (by unfold H4MemLayout.bitrevT0 H4MemLayout.oodVals at *; omega)),
      fun a ha => by
        rw [hkeep25_14 a ha.1 ha.2.1 ha.2.2.1 ha.2.2.2.1 ha.2.2.2.2.1 ha.2.2.2.2.2.1 ha.2.2.2.2.2.2.1
          ha.2.2.2.2.2.2.2.1 ha.2.2.2.2.2.2.2.2.1 ha.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hkept14 a ⟨ha.1, ha.2.1, ha.2.2.1, ha.2.2.2.1, ha.2.2.2.2.1, ha.2.2.2.2.2.1,
            ha.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.2.2.1,
            ha.2.2.2.2.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.2.2.2.2.2.1,
            ha.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
            ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
            ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
            ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
            ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩,
          hkeep13 a ha.2.2.2.2.2.2.2.2.2.2.1 ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1], hr25⟩
    rcases hscOpt with hst | hsc
    · exact Or.inl hst
    · by_cases hst : ChStuckOnTape tape
      · exact Or.inl hst
      · right; intro cur rest hfr
        rw [ByteArray.append_assoc, ByteArray.append_assoc] at hfr
        obtain ⟨hrunSc, hfr1⟩ := hsc cur (nextRoot.toBytes ++ ((v0.pushBytes ByteArray.empty ++ v1.pushBytes ByteArray.empty) ++ rest)) hfr
        rw [← pushDigest64_empty_eq_toBytes] at hfr1
        obtain ⟨hrdNr, hfr2⟩ := readFrontDigest64_of_hasFrontPrefix hfr1
        rcases hoodSpec { cur with front := cur.front + scBs.size + 64 } rest hfr2 with ⟨hro, hfr3⟩ | hst2
        · have hpendObs : (ChPend.one wsNextRoot).apply ch1 = ch1.observeDigest64 nextRoot := rfl
          rw [hpendObs] at hro
          have hszAll : (scBs ++ nextRoot.toBytes ++ (v0.pushBytes ByteArray.empty ++ v1.pushBytes ByteArray.empty)).size =
              scBs.size + 64 + 80 := by
            rw [ByteArray.size_append, ByteArray.size_append, ByteArray.size_append,
              ← pushDigest64_empty_eq_toBytes, pushDigest64_size, pushBytes_ext5_size, pushBytes_ext5_size]
            rfl
          refine ⟨scBs.size, by omega, hrunSc, ?_, ?_⟩
          · simp only [hfinBeq, Bool.false_eq_true, ↓reduceIte]
            rw [hszAll, ← Nat.add_assoc, ← Nat.add_assoc]
            exact ⟨hrdNr, hro⟩
          · rw [hszAll, ← Nat.add_assoc, ← Nat.add_assoc]; exact hfr3
        · exact absurd hst2 hst

/-! ## 3. Phase 3c Peeling, PoW & Query Sampling (`emitPhase3c`, `71` instructions) -/

/-- Decomposed instruction slices for `emitPhase3c` (`71` instructions at `pcs.phase3c`). -/
structure Phase3cSlices (table : Array PhaseEntry) (sp : ScheduleParams) (pcs : SubPc) : Prop where
  hPowPre : PhaseSlice table pcs.phase3c (seqEmit pcs.phase3c
    [ iCall H4MemLayout.raL0 pcs.chFlush,
      iOp opChWitA0 0 0 0, iOp opChSplitU64 splitModeU32 0 0, iStoreA0 H4MemLayout.t0 ])
  hPowC1  : PhaseSlice table (pcs.phase3c + 4) (seqEmit (pcs.phase3c + 4) (iCopyReg regA1))
  hPowMid : PhaseSlice table (pcs.phase3c + 6) (seqEmit (pcs.phase3c + 6)
    [ iOp opChSetE0 0 0 0, iMulMem H4MemLayout.constExtX, iAddMem H4MemLayout.t0,
      iStoreE H4MemLayout.b2BlkW,
      iStoreImm H4MemLayout.arg0 H4MemLayout.chStateW,
      iStoreImm H4MemLayout.arg1 (H4MemLayout.b2BlkW + 1),
      iCall H4MemLayout.raL0 pcs.copyW8,
      iCall H4MemLayout.raL2 pcs.zeroB2From9,
      iStoreImm H4MemLayout.arg0 72, iStoreImm H4MemLayout.arg1 6,
      iCall H4MemLayout.raL0 pcs.b2CompFF,
      iSetA0 0, iOp opChMovJ 0 0 0, iLoadA0 H4MemLayout.ret0,
      iOp opChB2ReadOut 0 0 0, iOp opChERotate 0 0 0, iOp opChMovIdx 0 0 0,
      iOp opChERotate 0 0 0, iStoreA0 H4MemLayout.t2,
      iStoreImm H4MemLayout.i0 sp.qpow,
      iLoadA0 H4MemLayout.i0, iBrEq 0 (pcs.phase3c + 36),
      iOp opChStoreA0 H4MemLayout.i0 0 pNeg1 ])
  hPowC2  : PhaseSlice table (pcs.phase3c + 29) (seqEmit (pcs.phase3c + 29) (iCopyReg regIdx))
  hPowB1  : PhaseSlice table (pcs.phase3c + 31) (seqEmit (pcs.phase3c + 31)
    [ iOp opChSplitU64 splitModeBit 0 0, iBrEqElse 0 (pcs.phase3c + 33) pcs.failPc ])
  hPowC3  : PhaseSlice table (pcs.phase3c + 33) (seqEmit (pcs.phase3c + 33) (iCopyReg regA1))
  hPowEnd : PhaseSlice table (pcs.phase3c + 35) (seqEmit (pcs.phase3c + 35)
    [ iOpTo opChMovIdx 0 0 0 (pcs.phase3c + 26),
      iLoadA0 H4MemLayout.ret0, iStoreA0 H4MemLayout.arg0,
      iStoreImm H4MemLayout.arg1 H4MemLayout.tmpDigW, iCall H4MemLayout.raL0 pcs.b2Unpack,
      iStoreImm H4MemLayout.arg0 H4MemLayout.tmpDigW, iCall H4MemLayout.raL0 pcs.chObsW8,
      iStoreImm H4MemLayout.i0 0,
      iLoadE H4MemLayout.rCurQ, iSubMem H4MemLayout.i0, iOp opChGetE0 0 0 0,
      iBrEq 0 (pcs.phase3c + 71),
      iCall H4MemLayout.raL0 pcs.chSampU64,
      iOp opChWitA0 0 0 0, iStoreA0 H4MemLayout.t1, iOp opChMovA1 0 0 0,
      iLoadA0 H4MemLayout.rCurRemBits, iStoreA0 H4MemLayout.i1,
      iBrEq 0 (pcs.phase3c + 59), iOp opChStoreA0 H4MemLayout.i1 0 pNeg1 ])
  hQRemC1 : PhaseSlice table (pcs.phase3c + 55) (seqEmit (pcs.phase3c + 55) (iCopyReg regA1))
  hQRemB1 : PhaseSlice table (pcs.phase3c + 57) (seqEmit (pcs.phase3c + 57)
    [ iOp opChSplitU64 splitModeBit 0 0, iLoadA0To H4MemLayout.i1 (pcs.phase3c + 53) ])
  hQRemC2 : PhaseSlice table (pcs.phase3c + 59) (seqEmit (pcs.phase3c + 59) (iCopyReg regA1))
  hQRemOk : PhaseSlice table (pcs.phase3c + 61) (seqEmit (pcs.phase3c + 61)
    [ iBrEqElse 0 (pcs.phase3c + 62) pcs.failPc,
      iLoadE H4MemLayout.t1, iMulMem H4MemLayout.rCurTwoLl, iStoreE H4MemLayout.t2,
      iLoadA0 H4MemLayout.ret0, iOp opChSetE0 0 0 0, iSubMem H4MemLayout.t2 ])
  hQSt    : PhaseSlice table (pcs.phase3c + 68) (seqEmit (pcs.phase3c + 68)
    (iStoreIdxE H4MemLayout.queries H4MemLayout.i0))
  hQInc   : PhaseSlice table (pcs.phase3c + 70) (seqEmit (pcs.phase3c + 70)
    [ iOpTo opChStoreA0 H4MemLayout.i0 0 1 (pcs.phase3c + 43) ])

theorem peel_phase3c {sp : ScheduleParams} {pcs : SubPc}
    (h3c : PhaseSlice table pcs.phase3c (emitPhase3c sp pcs)) :
    Phase3cSlices table sp pcs := by
  unfold emitPhase3c at h3c
  simp only [List.append_assoc] at h3c
  obtain ⟨hPowPre, h1⟩ := phaseSlice_seqEmit_split (xs :=
    [ iCall H4MemLayout.raL0 pcs.chFlush,
      iOp opChWitA0 0 0 0, iOp opChSplitU64 splitModeU32 0 0, iStoreA0 H4MemLayout.t0 ]) h3c
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd] at h1
  obtain ⟨hPowC1, h2⟩ := phaseSlice_seqEmit_split h1
  simp only [iCopyReg, List.length_cons, List.length_nil, Nat.add_assoc, Nat.reduceAdd] at h2
  obtain ⟨hPowMid, h3⟩ := phaseSlice_seqEmit_split (xs :=
    [ iOp opChSetE0 0 0 0, iMulMem H4MemLayout.constExtX, iAddMem H4MemLayout.t0,
      iStoreE H4MemLayout.b2BlkW,
      iStoreImm H4MemLayout.arg0 H4MemLayout.chStateW,
      iStoreImm H4MemLayout.arg1 (H4MemLayout.b2BlkW + 1),
      iCall H4MemLayout.raL0 pcs.copyW8,
      iCall H4MemLayout.raL2 pcs.zeroB2From9,
      iStoreImm H4MemLayout.arg0 72, iStoreImm H4MemLayout.arg1 6,
      iCall H4MemLayout.raL0 pcs.b2CompFF,
      iSetA0 0, iOp opChMovJ 0 0 0, iLoadA0 H4MemLayout.ret0,
      iOp opChB2ReadOut 0 0 0, iOp opChERotate 0 0 0, iOp opChMovIdx 0 0 0,
      iOp opChERotate 0 0 0, iStoreA0 H4MemLayout.t2,
      iStoreImm H4MemLayout.i0 sp.qpow,
      iLoadA0 H4MemLayout.i0, iBrEq 0 (pcs.phase3c + 36),
      iOp opChStoreA0 H4MemLayout.i0 0 pNeg1 ]) h2
  simp only [List.length_cons, List.length_nil, Nat.add_assoc, Nat.reduceAdd] at h3
  obtain ⟨hPowC2, h4⟩ := phaseSlice_seqEmit_split h3
  simp only [List.length_cons, List.length_nil, Nat.add_assoc, Nat.reduceAdd] at h4
  obtain ⟨hPowB1, h5⟩ := phaseSlice_seqEmit_split (xs :=
    [ iOp opChSplitU64 splitModeBit 0 0, iBrEqElse 0 (pcs.phase3c + 33) pcs.failPc ]) h4
  simp only [List.length_cons, List.length_nil, Nat.add_assoc, Nat.reduceAdd] at h5
  obtain ⟨hPowC3, h6⟩ := phaseSlice_seqEmit_split h5
  simp only [List.length_cons, List.length_nil, Nat.add_assoc, Nat.reduceAdd] at h6
  obtain ⟨hPowEnd, h7⟩ := phaseSlice_seqEmit_split (xs :=
    [ iOpTo opChMovIdx 0 0 0 (pcs.phase3c + 26),
      iLoadA0 H4MemLayout.ret0, iStoreA0 H4MemLayout.arg0,
      iStoreImm H4MemLayout.arg1 H4MemLayout.tmpDigW, iCall H4MemLayout.raL0 pcs.b2Unpack,
      iStoreImm H4MemLayout.arg0 H4MemLayout.tmpDigW, iCall H4MemLayout.raL0 pcs.chObsW8,
      iStoreImm H4MemLayout.i0 0,
      iLoadE H4MemLayout.rCurQ, iSubMem H4MemLayout.i0, iOp opChGetE0 0 0 0,
      iBrEq 0 (pcs.phase3c + 71),
      iCall H4MemLayout.raL0 pcs.chSampU64,
      iOp opChWitA0 0 0 0, iStoreA0 H4MemLayout.t1, iOp opChMovA1 0 0 0,
      iLoadA0 H4MemLayout.rCurRemBits, iStoreA0 H4MemLayout.i1,
      iBrEq 0 (pcs.phase3c + 59), iOp opChStoreA0 H4MemLayout.i1 0 pNeg1 ]) h6
  simp only [List.length_cons, List.length_nil, Nat.add_assoc, Nat.reduceAdd] at h7
  obtain ⟨hQRemC1, h8⟩ := phaseSlice_seqEmit_split h7
  simp only [List.length_cons, List.length_nil, Nat.add_assoc, Nat.reduceAdd] at h8
  obtain ⟨hQRemB1, h9⟩ := phaseSlice_seqEmit_split (xs :=
    [ iOp opChSplitU64 splitModeBit 0 0, iLoadA0To H4MemLayout.i1 (pcs.phase3c + 53) ]) h8
  simp only [List.length_cons, List.length_nil, Nat.add_assoc, Nat.reduceAdd] at h9
  obtain ⟨hQRemC2, h10⟩ := phaseSlice_seqEmit_split h9
  simp only [List.length_cons, List.length_nil, Nat.add_assoc, Nat.reduceAdd] at h10
  obtain ⟨hQRemOk, h11⟩ := phaseSlice_seqEmit_split (xs :=
    [ iBrEqElse 0 (pcs.phase3c + 62) pcs.failPc,
      iLoadE H4MemLayout.t1, iMulMem H4MemLayout.rCurTwoLl, iStoreE H4MemLayout.t2,
      iLoadA0 H4MemLayout.ret0, iOp opChSetE0 0 0 0, iSubMem H4MemLayout.t2 ]) h10
  simp only [List.length_cons, List.length_nil, Nat.add_assoc, Nat.reduceAdd] at h11
  obtain ⟨hQSt, hQInc⟩ := phaseSlice_seqEmit_split h11
  simp only [iStoreIdxE, List.length_cons, List.length_nil, Nat.add_assoc, Nat.reduceAdd] at hQInc
  exact ⟨hPowPre, hPowC1, hPowMid, hPowC2, hPowB1, hPowC3, hPowEnd, hQRemC1, hQRemB1, hQRemC2, hQRemOk, hQSt, hQInc⟩

/-- `pow_lo_loop` (`b + 26 .. b + 35 → b + 36`): shifts `idx` right `rem` times, rejecting via
`failPc` if any shifted-out bit is nonzero → proves `2 ^ rem ∣ x0`! -/
private theorem phase3c_powLoLoop {sp : ScheduleParams} {pcs : SubPc} {rem x0 fuel : Nat} {s : FsmState}
    (hs : ScheduleSlices table sp pcs)
    (h3c : Phase3cSlices table sp pcs)
    (hpcs : pcs = SubPc.ofOffset sp.off)
    (hrem : rem ≤ 32) (hx0 : x0 < 2 ^ 32)
    (hst : s.st = pcs.phase3c + 26)
    (hi0 : (s.mem H4MemLayout.i0).c0 = Goldilocks.ofNat rem)
    (hidx : s.idx = Goldilocks.ofNat x0)
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true) :
    2 ^ rem ∣ x0 ∧
    ∃ f' s', f' < fuel ∧ s.step < s'.step ∧ s'.st = pcs.phase3c + 36 ∧
      MemKept s.mem s'.mem (fun a => a ≠ H4MemLayout.i0) ∧
      runWhirVerFsmFuel table pubIo memSize tape f' s' = some true := by
  have hbLt : pcs.phase3c + 72 < Goldilocks.order := by
    subst hpcs; unfold SubPc.ofOffset ScheduleParams.off; cases sp.isBridged <;> decide
  have hfail := scheduleSlices_isFailTrap hs
  induction rem generalizing x0 fuel s with
  | zero =>
    obtain ⟨_, f1, hf1, hr1⟩ := elim_loadA0_abs (by rw [hst]; ps_at h3c.hPowMid, 20) (gl_lt_order_of_le_65536 (by decide)) hrun
    obtain ⟨f2, hf2, hr2⟩ := elim_brEq_taken (by ps_at h3c.hPowMid, 21) (by omega)
      (by dsimp only; exact hi0) hr1
    dsimp only at hr2
    obtain ⟨s2, hs2, hr2⟩ : ∃ s2, s2 = _ ∧ runWhirVerFsmFuel table pubIo memSize tape f2 s2 = some true := ⟨_, rfl, hr2⟩
    exact ⟨Nat.one_dvd x0, f2, s2, by omega, by rw [hs2]; dsimp only; omega, by rw [hs2],
      fun _ _ => by rw [hs2], hr2⟩
  | succ r ih =>
    obtain ⟨_, f1, hf1, hr1⟩ := elim_loadA0_abs (by rw [hst]; ps_at h3c.hPowMid, 20) (gl_lt_order_of_le_65536 (by decide)) hrun
    obtain ⟨f2, hf2, hr2⟩ := elim_brEq_notTaken (by ps_at h3c.hPowMid, 21) (by omega)
      (by dsimp only; rw [hi0]; exact gl_ofNat_ne_of_ne (by unfold Goldilocks.order; omega) (by decide) (by omega)) hr1
    obtain ⟨_, f3, hf3, hr3⟩ := elim_storeA0_abs (by ps_at h3c.hPowMid, 22) (gl_lt_order_of_le_65536 (by decide)) hr2; dsimp only at hr3
    obtain ⟨f4, hf4, hr4⟩ := elim_copyReg (by ps_at h3c.hPowC2, 0) (by ps_at h3c.hPowC2, 1) (Or.inl rfl) hr3
    simp only [fsmRegSel, regIdx] at hr4; rw [hidx] at hr4
    obtain ⟨f5, hf5, hr5⟩ := elim_splitBit (by ps_at h3c.hPowB1, 0) hr4; dsimp only at hr5
    have hx0Nat : (Goldilocks.ofNat x0).toNat = x0 := gl_toNat_ofNat_lt (by unfold Goldilocks.order; omega)
    rw [hx0Nat] at hr5
    have hbit0 : x0 % 2 = 0 := by
      by_contra hne
      obtain ⟨fF, _, hrF⟩ := elim_brEq_notTaken (by ps_at h3c.hPowB1, 1) (by omega)
        (by dsimp only; exact gl_ofNat_ne_of_ne (by unfold Goldilocks.order; omega) (by decide) hne) hr5
      exact absurd hrF (fsmFailTrap_never_accepts hfail rfl)
    obtain ⟨f6, hf6, hr6⟩ := elim_brEq_taken (by ps_at h3c.hPowB1, 1) (by omega)
      (by dsimp only; rw [hbit0]) hr5
    obtain ⟨f7, hf7, hr7⟩ := elim_copyReg (by ps_at h3c.hPowC3, 0) (by ps_at h3c.hPowC3, 1) (Or.inr (Or.inr rfl)) hr6
    simp only [fsmRegSel, regA1] at hr7
    obtain ⟨f8, hf8, hr8⟩ := elim_movIdx (by ps_at h3c.hPowEnd, 0) hr7; dsimp only at hr8
    have hi0Next : ((s.mem H4MemLayout.i0).c0.add (Goldilocks.ofNat pNeg1)) = Goldilocks.ofNat r := by
      rw [hi0]; apply toZMod_injective
      rw [gl_toZMod_add, toZMod_ofNat, toZMod_ofNat, toZMod_ofNat]
      have hpNeg : (pNeg1 : ZMod Goldilocks.order) = -1 := gl_toZMod_negOne
      rw [hpNeg]; push_cast; ring
    obtain ⟨hdvd, f', s', hf', hstep', hst', hkept', hr'⟩ :=
      ih (x0 := x0 / 2) (by omega) (by omega) rfl (by dsimp only; rw [mw_eq]; exact hi0Next) rfl hr8
    refine ⟨?_, f', s', by omega, by dsimp only at hstep'; omega, hst',
      fun a ha => by rw [hkept' a ha]; dsimp only; rw [mw_ne ha], hr'⟩
    have hxEq : x0 = 2 * (x0 / 2) := by omega
    rw [hxEq, pow_succ']; exact Nat.mul_dvd_mul_left 2 hdvd

/-- `q_rem_loop` (`b + 53 .. b + 61 → b + 62`): shifts `a1` right `rem` times and asserts
the resulting `a1 = 0`, proving `t1 < 2 ^ rem`! -/
private theorem phase3c_qRemLoop {sp : ScheduleParams} {pcs : SubPc} {rem t1 fuel : Nat} {s : FsmState}
    (hs : ScheduleSlices table sp pcs)
    (h3c : Phase3cSlices table sp pcs)
    (hpcs : pcs = SubPc.ofOffset sp.off)
    (hrem : rem ≤ 32) (ht1 : t1 < Goldilocks.order)
    (hst : s.st = pcs.phase3c + 53)
    (ha0 : s.a0 = Goldilocks.ofNat rem)
    (hi1 : (s.mem H4MemLayout.i1).c0 = Goldilocks.ofNat rem)
    (ha1 : s.a1 = Goldilocks.ofNat t1)
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true) :
    t1 < 2 ^ rem ∧
    ∃ f' s', f' < fuel ∧ s.step < s'.step ∧ s'.st = pcs.phase3c + 62 ∧
      MemKept s.mem s'.mem (fun a => a ≠ H4MemLayout.i1) ∧
      runWhirVerFsmFuel table pubIo memSize tape f' s' = some true := by
  have hbLt : pcs.phase3c + 72 < Goldilocks.order := by
    subst hpcs; unfold SubPc.ofOffset ScheduleParams.off; cases sp.isBridged <;> decide
  have hfail := scheduleSlices_isFailTrap hs
  induction rem generalizing t1 fuel s with
  | zero =>
    obtain ⟨f1, hf1, hr1⟩ := elim_brEq_taken (by rw [hst]; ps_at h3c.hPowEnd, 18) (by omega) ha0 hrun
    obtain ⟨f2, hf2, hr2⟩ := elim_copyReg (by ps_at h3c.hQRemC2, 0) (by ps_at h3c.hQRemC2, 1) (Or.inr (Or.inr rfl)) hr1
    simp only [fsmRegSel, regA1] at hr2; rw [ha1] at hr2
    have ht0 : t1 = 0 := by
      by_contra hne
      obtain ⟨fF, _, hrF⟩ := elim_brEq_notTaken (by ps_at h3c.hQRemOk, 0) (by omega)
        (by dsimp only; exact gl_ofNat_ne_of_ne ht1 (by decide) hne) hr2
      exact absurd hrF (fsmFailTrap_never_accepts hfail rfl)
    obtain ⟨f3, hf3, hr3⟩ := elim_brEq_taken (by ps_at h3c.hQRemOk, 0) (by omega)
      (by dsimp only; rw [ht0]) hr2
    dsimp only at hr3
    obtain ⟨s3, hs3, hr3⟩ : ∃ s3, s3 = _ ∧ runWhirVerFsmFuel table pubIo memSize tape f3 s3 = some true := ⟨_, rfl, hr3⟩
    exact ⟨by omega, f3, s3, by omega, by rw [hs3]; dsimp only; omega, by rw [hs3], fun _ _ => by rw [hs3], hr3⟩
  | succ r ih =>
    obtain ⟨f1, hf1, hr1⟩ := elim_brEq_notTaken (by rw [hst]; ps_at h3c.hPowEnd, 18) (by omega)
      (by rw [ha0]; exact gl_ofNat_ne_of_ne (by unfold Goldilocks.order; omega) (by decide) (by omega)) hrun
    obtain ⟨_, f2, hf2, hr2⟩ := elim_storeA0_abs (by ps_at h3c.hPowEnd, 19) (gl_lt_order_of_le_65536 (by decide)) hr1; dsimp only at hr2
    obtain ⟨f3, hf3, hr3⟩ := elim_copyReg (by ps_at h3c.hQRemC1, 0) (by ps_at h3c.hQRemC1, 1) (Or.inr (Or.inr rfl)) hr2
    simp only [fsmRegSel, regA1] at hr3; rw [ha1] at hr3
    obtain ⟨f4, hf4, hr4⟩ := elim_splitBit (by ps_at h3c.hQRemB1, 0) hr3; dsimp only at hr4
    rw [gl_toNat_ofNat_lt ht1] at hr4
    obtain ⟨_, f5, hf5, hr5⟩ := elim_loadA0_abs (by ps_at h3c.hQRemB1, 1) (gl_lt_order_of_le_65536 (by decide)) hr4; dsimp only at hr5
    have hi1Next : s.a0.add (Goldilocks.ofNat pNeg1) = Goldilocks.ofNat r := by
      rw [ha0]; apply toZMod_injective
      rw [gl_toZMod_add, toZMod_ofNat, toZMod_ofNat, toZMod_ofNat]
      have hpNeg : (pNeg1 : ZMod Goldilocks.order) = -1 := gl_toZMod_negOne
      rw [hpNeg]; push_cast; ring
    obtain ⟨hlt, f', s', hf', hstep', hst', hkept', hr'⟩ :=
      ih (t1 := t1 / 2) (by omega) (by omega) rfl
        (by dsimp only; rw [mw_eq]; exact hi1Next)
        (by dsimp only; rw [mw_eq]; exact hi1Next) rfl hr5
    refine ⟨?_, f', s', by omega, by dsimp only at hstep'; omega, hst',
      fun a ha => by rw [hkept' a ha]; dsimp only; rw [mw_ne ha], hr'⟩
    rw [pow_succ']; omega

/-- `whir_q_loop` (`b + 43 .. b + 70 → pcs.phase3d`): samples `qCount` U64 words via `chSampU64`,
checks each quotient `t1 < 2 ^ (32 - ll)`, and stores `queries[i] := (wLo) - t1 * 2 ^ ll`. -/
private theorem phase3c_qLoop {sp : ScheduleParams} {pcs : SubPc} {qCount ll fuel : Nat}
    {ch0 : V7Challenger} {pend0 : ChPend} {s : FsmState}
    (hs : ScheduleSlices table sp pcs)
    (h3c : Phase3cSlices table sp pcs)
    (hpcs : pcs = SubPc.ofOffset sp.off)
    (hqLe : qCount ≤ sp.L.maxQueries) (hqLt : H4MemLayout.queries + sp.L.maxQueries < Goldilocks.order)
    (hll : ll ≤ 32)
    (hst : s.st = pcs.phase3c + 43)
    (hf : CoreFrame sp s)
    (hch : ChMemInv ch0 pend0 s)
    (hi0 : s.mem H4MemLayout.i0 = GoldilocksExt5.embed (Goldilocks.ofNat 0))
    (hrQ : s.mem H4MemLayout.rCurQ = GoldilocksExt5.embed (Goldilocks.ofNat qCount))
    (hrTwo : s.mem H4MemLayout.rCurTwoLl = GoldilocksExt5.embed (Goldilocks.ofNat (2 ^ ll)))
    (hrRem : (s.mem H4MemLayout.rCurRemBits).c0 = Goldilocks.ofNat (32 - ll))
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true) :
    ∃ (chF : V7Challenger) (pendF : ChPend) (ws : Array UInt64) (quots : Array Nat)
      (f' : Nat) (s' : FsmState),
      ws.size = qCount ∧ quots.size = qCount ∧ f' < fuel ∧ s.step < s'.step ∧
      s'.st = pcs.phase3d ∧
      sampleQueryWords (pend0.apply ch0) qCount = (pendF.apply chF, ws) ∧
      (∀ i (_ : i < qCount) (hiw : i < ws.size) (hiq : i < quots.size),
        quots[i]'hiq < 2 ^ (32 - ll) ∧
        s'.mem (H4MemLayout.queries + i) = GoldilocksExt5.embed
          ((Goldilocks.ofNat ((ws[i]'hiw).toNat % 2 ^ 32)).sub
            ((Goldilocks.ofNat (quots[i]'hiq)).mul (Goldilocks.ofNat (2 ^ ll))))) ∧
      ChMemInv chF pendF s' ∧ CoreFrame sp s' ∧
      MemKept s.mem s'.mem (fun a => ChUnchanged a ∧
        a ≠ H4MemLayout.raL0 ∧ a ≠ H4MemLayout.raL1 ∧ a ≠ H4MemLayout.raL2 ∧
        a ≠ H4MemLayout.ret0 ∧ a ≠ H4MemLayout.tmpSt ∧
        a ≠ H4MemLayout.t1 ∧ a ≠ H4MemLayout.t2 ∧
        a ≠ H4MemLayout.i0 ∧ a ≠ H4MemLayout.i1 ∧
        a ≠ H4MemLayout.subI2 ∧ a ≠ H4MemLayout.subT0 ∧
        a ≠ H4MemLayout.subT1 ∧ a ≠ H4MemLayout.subT2 ∧
        ¬(H4MemLayout.queries ≤ a ∧ a < H4MemLayout.queries + qCount)) ∧
      runWhirVerFsmFuel table pubIo memSize tape f' s' = some true := by
  have hb := subPc_ofOffset_bounds sp hpcs
  have hbLt : pcs.phase3c + 72 < Goldilocks.order := by
    subst hpcs; unfold SubPc.ofOffset ScheduleParams.off; cases sp.isBridged <;> decide
  have h3dEq : pcs.phase3c + 71 = pcs.phase3d := by
    subst hpcs; unfold SubPc.ofOffset; dsimp only; omega
  let qKeep : Nat → Prop := fun a => ChUnchanged a ∧
    a ≠ H4MemLayout.raL0 ∧ a ≠ H4MemLayout.raL1 ∧ a ≠ H4MemLayout.raL2 ∧
    a ≠ H4MemLayout.ret0 ∧ a ≠ H4MemLayout.tmpSt ∧
    a ≠ H4MemLayout.t1 ∧ a ≠ H4MemLayout.t2 ∧
    a ≠ H4MemLayout.i0 ∧ a ≠ H4MemLayout.i1 ∧
    a ≠ H4MemLayout.subI2 ∧ a ≠ H4MemLayout.subT0 ∧
    a ≠ H4MemLayout.subT1 ∧ a ≠ H4MemLayout.subT2 ∧
    ¬(H4MemLayout.queries ≤ a ∧ a < H4MemLayout.queries + qCount)
  have hqEq : H4MemLayout.queries = 3468 := rfl
  have hloop : ∀ (rem : Nat) (hrem : rem ≤ qCount) {fL : Nat} {sL : FsmState}
      {chL : V7Challenger} {pendL : ChPend},
      sL.st = pcs.phase3c + 43 →
      CoreFrame sp sL → ChMemInv chL pendL sL →
      sL.mem H4MemLayout.i0 = GoldilocksExt5.embed (Goldilocks.ofNat (qCount - rem)) →
      sL.mem H4MemLayout.rCurQ = GoldilocksExt5.embed (Goldilocks.ofNat qCount) →
      sL.mem H4MemLayout.rCurTwoLl = GoldilocksExt5.embed (Goldilocks.ofNat (2 ^ ll)) →
      (sL.mem H4MemLayout.rCurRemBits).c0 = Goldilocks.ofNat (32 - ll) →
      runWhirVerFsmFuel table pubIo memSize tape fL sL = some true →
      ∃ (chF : V7Challenger) (pendF : ChPend) (ws : Array UInt64) (quots : Array Nat)
        (fF : Nat) (sF : FsmState),
        ws.size = rem ∧ quots.size = rem ∧ fF < fL ∧ sL.step < sF.step ∧
        sF.st = pcs.phase3d ∧
        sampleQueryWords (pendL.apply chL) rem = (pendF.apply chF, ws) ∧
        (∀ j (hj : j < rem) (hjw : j < ws.size) (hjq : j < quots.size),
          quots[j]'hjq < 2 ^ (32 - ll) ∧
          sF.mem (H4MemLayout.queries + (qCount - rem + j)) = GoldilocksExt5.embed
            ((Goldilocks.ofNat ((ws[j]'hjw).toNat % 2 ^ 32)).sub
              ((Goldilocks.ofNat (quots[j]'hjq)).mul (Goldilocks.ofNat (2 ^ ll))))) ∧
        ChMemInv chF pendF sF ∧ CoreFrame sp sF ∧
        MemKept sL.mem sF.mem (fun a => ChUnchanged a ∧
          a ≠ H4MemLayout.raL0 ∧ a ≠ H4MemLayout.raL1 ∧ a ≠ H4MemLayout.raL2 ∧
          a ≠ H4MemLayout.ret0 ∧ a ≠ H4MemLayout.tmpSt ∧
          a ≠ H4MemLayout.t1 ∧ a ≠ H4MemLayout.t2 ∧
          a ≠ H4MemLayout.i0 ∧ a ≠ H4MemLayout.i1 ∧
          a ≠ H4MemLayout.subI2 ∧ a ≠ H4MemLayout.subT0 ∧
          a ≠ H4MemLayout.subT1 ∧ a ≠ H4MemLayout.subT2 ∧
          ¬(H4MemLayout.queries + (qCount - rem) ≤ a ∧ a < H4MemLayout.queries + qCount)) ∧
        runWhirVerFsmFuel table pubIo memSize tape fF sF = some true := by
    intro rem; induction rem with
    | zero =>
      intro _ fL sL chL pendL hstL hfL hchL hi0L hrQL _ _ hrL
      obtain ⟨_, f1, hf1, hr1⟩ := elim_loadE_abs (by rw [hstL]; ps_at h3c.hPowEnd, 8) (gl_lt_order_of_le_65536 (by decide)) hrL
      obtain ⟨_, f2, hf2, hr2⟩ := elim_subMem_abs (by ps_at h3c.hPowEnd, 9) (gl_lt_order_of_le_65536 (by decide)) hr1; dsimp only at hr2
      obtain ⟨f3, hf3, hr3⟩ := elim_getE0 (by ps_at h3c.hPowEnd, 10) hr2; dsimp only at hr3
      have hdiff0 : ((sL.mem H4MemLayout.rCurQ).sub (sL.mem H4MemLayout.i0)).c0 = Goldilocks.ofNat 0 := by
        rw [hrQL, hi0L, Nat.sub_zero]; exact ext5_sub_self_c0 _
      obtain ⟨f4, hf4, hr4⟩ := elim_brEq_taken (by ps_at h3c.hPowEnd, 11) (by omega) hdiff0 hr3
      dsimp only at hr4
      obtain ⟨s4, hs4, hr4⟩ : ∃ s4, s4 = _ ∧ runWhirVerFsmFuel table pubIo memSize tape f4 s4 = some true := ⟨_, rfl, hr4⟩
      exact ⟨chL, pendL, #[], #[], f4, s4, rfl, rfl, by omega, by rw [hs4]; dsimp only; omega,
        by rw [hs4, ← h3dEq], by unfold sampleQueryWords; simp, fun _ hj => by omega,
        chMemInv_mem_congr_core hchL (by rw [hs4]; dsimp only; omega) (fun _ _ => by rw [hs4]),
        coreFrame_of_step hfL (by rw [hs4]; dsimp only; omega) (by rw [hs4]),
        fun _ _ => by rw [hs4], hr4⟩
    | succ r ih =>
      intro hrle fL sL chL pendL hstL hfL hchL hi0L hrQL hrTwoL hrRemL hrL
      set idx : Nat := qCount - (r + 1)
      obtain ⟨_, f1, hf1, hr1⟩ := elim_loadE_abs (by rw [hstL]; ps_at h3c.hPowEnd, 8) (gl_lt_order_of_le_65536 (by decide)) hrL
      obtain ⟨_, f2, hf2, hr2⟩ := elim_subMem_abs (by ps_at h3c.hPowEnd, 9) (gl_lt_order_of_le_65536 (by decide)) hr1; dsimp only at hr2
      obtain ⟨f3, hf3, hr3⟩ := elim_getE0 (by ps_at h3c.hPowEnd, 10) hr2; dsimp only at hr3
      have hdiffNe : ((sL.mem H4MemLayout.rCurQ).sub (sL.mem H4MemLayout.i0)).c0 ≠ Goldilocks.ofNat 0 := by
        rw [hrQL, hi0L]; change (Goldilocks.ofNat qCount).sub (Goldilocks.ofNat idx) ≠ Goldilocks.ofNat 0
        exact gl_sub_ofNat_ne_zero (by unfold Goldilocks.order at *; omega) (by unfold Goldilocks.order at *; omega) (by omega)
      obtain ⟨f4, hf4, hr4⟩ := elim_brEq_notTaken (by ps_at h3c.hPowEnd, 11) (by omega) hdiffNe hr3
      -- `b+47`: `call raL0 pcs.chSampU64`
      obtain ⟨_, f5, hf5, hr5⟩ := elim_storeImm_abs (by ps_at h3c.hPowEnd, 12) (gl_lt_order_of_le_65536 (by decide)) hr4; dsimp only at hr5
      obtain ⟨_, ch1, w, f6, s6, hsw, hf6, hstep6, hst6, hret0Lo, _, hch6, hnext6, hkept6, hr6⟩ :=
        sub_chSampU64_spec hs.hChSampU64 hs.hChFlushRaw hs.hChRefillRaw hs.hB2PackW16
          hs.hB2UnpackRaw hs.hZeroB2From1 hs.hZeroB2_0To8 hb.1 hb.2.1 hb.2.2.1 rfl
          (by dsimp only; rw [mw_ne (by decide), hfL.hsc.2.2.1])
          (b2NextHOk_preserved hfL.hnext (by dsimp only; omega) (by dsimp only; rw [mw_ne (by decide)]))
          (chMemInv_mem_congr_core hchL (by dsimp only; omega) (fun a ha => by
            have hcb := chCoreAddr_bounds ha; dsimp only; rw [mw_ne (by unfold H4MemLayout.raL0; omega)]))
          (by dsimp only; rw [mw_eq]; rfl) (by omega)
          hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hb.2.2.2.2.2.1 hr5
      -- `b+48..52`: `witA0`, `storeA0 t1`, `movA1`, `loadA0 rCurRemBits`, `storeA0 i1`:
      obtain ⟨f7, hf7, hr7⟩ := elim_witA0 (by rw [hst6]; ps_at h3c.hPowEnd, 13) hr6
      set t1Gl : Goldilocks := tape.witScalar s6.step
      obtain ⟨_, f8, hf8, hr8⟩ := elim_storeA0_abs (by ps_at h3c.hPowEnd, 14) (gl_lt_order_of_le_65536 (by decide)) hr7; dsimp only at hr8
      obtain ⟨f9, hf9, hr9⟩ := elim_movA1 (by ps_at h3c.hPowEnd, 15) hr8; dsimp only at hr9
      obtain ⟨_, f10, hf10, hr10⟩ := elim_loadA0_abs (by ps_at h3c.hPowEnd, 16) (gl_lt_order_of_le_65536 (by decide)) hr9; dsimp only at hr10
      obtain ⟨_, f11, hf11, hr11⟩ := elim_storeA0_abs (by ps_at h3c.hPowEnd, 17) (gl_lt_order_of_le_65536 (by decide)) hr10; dsimp only at hr11
      have hrRem6 : (s6.mem H4MemLayout.rCurRemBits).c0 = Goldilocks.ofNat (32 - ll) := by
        rw [hkept6 _ ⟨chUnchanged_580_599 (by decide) (by decide), by decide, by decide, by decide,
          by decide, by decide, by decide, by decide, by decide⟩]; dsimp only
        rw [mw_ne (by decide), hrRemL]
      have ht1GlEq : t1Gl = Goldilocks.ofNat t1Gl.toNat := (gl_ofNat_toNat t1Gl).symm
      -- `b+53..61 → b+62`: `phase3c_qRemLoop` proves `t1Gl.toNat < 2 ^ (32 - ll)`!
      obtain ⟨ht1Lt, f12, s12, hf12, hstep12, hst12, hkept12, hr12⟩ :=
        phase3c_qRemLoop (rem := 32 - ll) (t1 := t1Gl.toNat) hs h3c hpcs (by omega)
          (Goldilocks.toNat_lt_order t1Gl) rfl
          (by dsimp only; rw [mw_ne (by decide), hrRem6, show Goldilocks.ofNat 0 = Goldilocks.zero from rfl, gl_add_zero])
          (by dsimp only; rw [mw_eq]; dsimp only [GoldilocksExt5.embed]
              rw [mw_ne (by decide), hrRem6, show Goldilocks.ofNat 0 = Goldilocks.zero from rfl, gl_add_zero])
          (by dsimp only; rw [show Goldilocks.ofNat 0 = Goldilocks.zero from rfl, gl_add_zero]; exact ht1GlEq) hr11
      -- `b+62..70`: `t2 := t1 * rCurTwoLl`, `queries[i0] := embed ret0.c0 - t2`, `i0 += 1`:
      obtain ⟨_, f13, hf13, hr13⟩ := elim_loadE_abs (by rw [hst12]; ps_at h3c.hQRemOk, 1) (gl_lt_order_of_le_65536 (by decide)) hr12
      obtain ⟨_, f14, hf14, hr14⟩ := elim_mulMem_abs (by ps_at h3c.hQRemOk, 2) (gl_lt_order_of_le_65536 (by decide)) hr13; dsimp only at hr14
      obtain ⟨_, f15, hf15, hr15⟩ := elim_storeE_abs (by ps_at h3c.hQRemOk, 3) (gl_lt_order_of_le_65536 (by decide)) hr14; dsimp only at hr15
      obtain ⟨_, f16, hf16, hr16⟩ := elim_loadA0_abs (by ps_at h3c.hQRemOk, 4) (gl_lt_order_of_le_65536 (by decide)) hr15; dsimp only at hr16
      obtain ⟨f17, hf17, hr17⟩ := elim_setE0 (by ps_at h3c.hQRemOk, 5) hr16; dsimp only at hr17
      obtain ⟨_, f18, hf18, hr18⟩ := elim_subMem_abs (by ps_at h3c.hQRemOk, 6) (gl_lt_order_of_le_65536 (by decide)) hr17; dsimp only at hr18
      have hi0_12 : s12.mem H4MemLayout.i0 = GoldilocksExt5.embed (Goldilocks.ofNat idx) := by
        rw [hkept12 _ (by decide)]; dsimp only; rw [mw_ne (by decide), mw_ne (by decide),
          hkept6 _ ⟨chUnchanged_488_572 (by decide) (by decide), by decide, by decide, by decide,
            by decide, by decide, by decide, by decide, by decide⟩]; dsimp only
        rw [mw_ne (by decide), hi0L]
      have hi0_12n : (s12.mem H4MemLayout.i0).c0.toNat = idx := by
        rw [hi0_12]; exact gl_toNat_ofNat_lt (by unfold Goldilocks.order at *; omega)
      obtain ⟨_, f19, hf19, hr19⟩ := elim_loadA0_abs (by ps_at h3c.hQSt, 0) (gl_lt_order_of_le_65536 (by decide)) hr18; dsimp only at hr19
      obtain ⟨_, f20, hf20, hr20⟩ := elim_storeE_idx (by ps_at h3c.hQSt, 1)
        (by dsimp only; rw [mw_ne (by decide), hi0_12n]; omega) hr19; dsimp only at hr20
      obtain ⟨_, f21, hf21, hr21⟩ := elim_storeA0_abs (by ps_at h3c.hQInc, 0) (gl_lt_order_of_le_65536 (by decide)) hr20; dsimp only at hr21
      obtain ⟨s21, hs21, hr21⟩ : ∃ s21, s21 = _ ∧ runWhirVerFsmFuel table pubIo memSize tape f21 s21 = some true := ⟨_, rfl, hr21⟩
      have hqVal : s21.mem (H4MemLayout.queries + idx) = GoldilocksExt5.embed
          ((Goldilocks.ofNat (w.toNat % 2 ^ 32)).sub
            ((Goldilocks.ofNat t1Gl.toNat).mul (Goldilocks.ofNat (2 ^ ll)))) := by
        have hi0_12n' : (memWrite s12.mem H4MemLayout.t2
            ((s12.mem H4MemLayout.t1).mul (s12.mem H4MemLayout.rCurTwoLl)) H4MemLayout.i0).c0.toNat = idx := by
          rw [mw_ne (by decide), hi0_12n]
        rw [hs21]; dsimp only
        rw [mw_ne (by unfold H4MemLayout.i0; omega), hi0_12n', mw_eq, mw_eq,
          mw_ne (by decide), hkept12 _ (by decide)]
        dsimp only; rw [mw_ne (by decide), mw_ne (by decide), hret0Lo,
          hkept12 _ (by decide)]
        dsimp only; rw [mw_ne (by decide), mw_eq, hkept12 _ (by decide)]
        dsimp only; rw [mw_ne (by decide), mw_ne (by decide),
          hkept6 _ ⟨chUnchanged_580_599 (by decide) (by decide), by decide, by decide, by decide,
            by decide, by decide, by decide, by decide, by decide⟩]
        dsimp only; rw [mw_ne (by decide), hrTwoL]
        rw [show Goldilocks.ofNat 0 = Goldilocks.zero from rfl, gl_add_zero, ← ht1GlEq]
        apply toModel_injective
        simp only [ext5_toModel_sub, ext5_toModel_mul, toModel_embed, gl_toZMod_sub, gl_toZMod_mul]
        ext <;> simp [Fp5Model.embed]
      have hkeep21_6 : ∀ a, a ≠ H4MemLayout.i0 → a ≠ H4MemLayout.i1 →
          a ≠ H4MemLayout.t1 → a ≠ H4MemLayout.t2 → a ≠ H4MemLayout.queries + idx →
          s21.mem a = s6.mem a := fun a h1 h2 h3 h4 h5 => by
        rw [hs21]; dsimp only
        rw [mw_ne h1, mw_ne (by rw [mw_ne (by decide), hi0_12n]; exact h5), mw_ne h4,
          hkept12 a h2]; dsimp only; rw [mw_ne h2, mw_ne h3]
      obtain ⟨chF, pendF, wsT, qsT, fF, sF, hwsTSz, hqsTSz, hfF, hstepF, hstF, hwordsT, hqMT,
        hchF, hfF', hkeptF, hrF⟩ :=
        ih (by omega) (by rw [hs21])
          (coreFrame_preserved hfL
            (b2NextHOk_preserved hnext6 (by rw [hs21]; dsimp only at hstep12 ⊢; omega)
              (hkeep21_6 _ (by decide) (by decide) (by decide) (by decide)
                (by unfold H4MemLayout.b2NextH; omega)))
            (fun a ha => by
              rw [hkeep21_6 a (by unfold H4MemLayout.raL0 H4MemLayout.i0 at *; omega)
                (by unfold H4MemLayout.raL0 H4MemLayout.i1 at *; omega)
                (by unfold H4MemLayout.raL0 H4MemLayout.t1 at *; omega)
                (by unfold H4MemLayout.raL0 H4MemLayout.t2 at *; omega)
                (by unfold H4MemLayout.raL0 at *; omega),
                hkept6 a ⟨chUnchanged_lt_378 (by unfold H4MemLayout.raL0 at *; omega),
                  by unfold H4MemLayout.raL0 H4MemLayout.ret0 at *; omega,
                  by unfold H4MemLayout.raL0 H4MemLayout.raL1 at *; omega,
                  by unfold H4MemLayout.raL0 H4MemLayout.raL2 at *; omega,
                  by unfold H4MemLayout.raL0 H4MemLayout.subI2 at *; omega,
                  by unfold H4MemLayout.raL0 H4MemLayout.subT0 at *; omega,
                  by unfold H4MemLayout.raL0 H4MemLayout.subT1 at *; omega,
                  by unfold H4MemLayout.raL0 H4MemLayout.subT2 at *; omega,
                  by unfold H4MemLayout.raL0 H4MemLayout.tmpSt at *; omega⟩]
              dsimp only; rw [mw_ne (by omega)])
            (fun a ha => by
              rw [hkeep21_6 a (by unfold H4MemLayout.bitrevT0 H4MemLayout.i0 at *; omega)
                (by unfold H4MemLayout.bitrevT0 H4MemLayout.i1 at *; omega)
                (by unfold H4MemLayout.bitrevT0 H4MemLayout.t1 at *; omega)
                (by unfold H4MemLayout.bitrevT0 H4MemLayout.t2 at *; omega)
                (by unfold H4MemLayout.bitrevT3 at *; omega),
                hkept6 a ⟨chUnchanged_ge_616 (by unfold H4MemLayout.bitrevT0 at *; omega),
                  by unfold H4MemLayout.bitrevT0 H4MemLayout.ret0 at *; omega,
                  by unfold H4MemLayout.bitrevT0 H4MemLayout.raL1 at *; omega,
                  by unfold H4MemLayout.bitrevT0 H4MemLayout.raL2 at *; omega,
                  by unfold H4MemLayout.bitrevT0 H4MemLayout.subI2 at *; omega,
                  by unfold H4MemLayout.bitrevT0 H4MemLayout.subT0 at *; omega,
                  by unfold H4MemLayout.bitrevT0 H4MemLayout.subT1 at *; omega,
                  by unfold H4MemLayout.bitrevT0 H4MemLayout.subT2 at *; omega,
                  by unfold H4MemLayout.bitrevT0 H4MemLayout.tmpSt at *; omega⟩]
              dsimp only; rw [mw_ne (by unfold H4MemLayout.bitrevT0 H4MemLayout.raL0 at *; omega)])
            (fun a ha => by
              have hqNd : H4MemLayout.queries + sp.L.maxQueries ≤ sp.L.nodes := by
                unfold H4MemLayout.nodes H4MemLayout.leafY H4MemLayout.leafFv H4MemLayout.leafTag
                  H4MemLayout.roundFvs H4MemLayout.roundYs; omega
              rw [hkeep21_6 a (by unfold H4MemLayout.i0; omega)
                (by unfold H4MemLayout.i1; omega)
                (by unfold H4MemLayout.t1; omega)
                (by unfold H4MemLayout.t2; omega)
                (by omega),
                hkept6 a ⟨chUnchanged_ge_616 (by omega),
                  by unfold H4MemLayout.ret0; omega,
                  by unfold H4MemLayout.raL1; omega,
                  by unfold H4MemLayout.raL2; omega,
                  by unfold H4MemLayout.subI2; omega,
                  by unfold H4MemLayout.subT0; omega,
                  by unfold H4MemLayout.subT1; omega,
                  by unfold H4MemLayout.subT2; omega,
                  by unfold H4MemLayout.tmpSt; omega⟩]
              dsimp only; rw [mw_ne (by unfold H4MemLayout.raL0; omega)]))
          (chMemInv_mem_congr_core hch6 (by rw [hs21]; dsimp only at hstep12 ⊢; omega) (fun a ha => by
            have hcb := chCoreAddr_bounds ha
            exact hkeep21_6 a (by unfold H4MemLayout.i0; omega) (by unfold H4MemLayout.i1; omega)
              (by unfold H4MemLayout.t1; omega) (by unfold H4MemLayout.t2; omega)
              (by omega)))
          (by rw [hs21]; dsimp only; rw [mw_eq]; apply congrArg GoldilocksExt5.embed
              rw [mw_ne (by decide), hi0_12]; dsimp only [GoldilocksExt5.embed]
              rw [gl_ofNat_add]; congr 1; omega)
          (by rw [hkeep21_6 _ (by decide) (by decide) (by decide) (by decide)
                (by unfold H4MemLayout.rCurQ; omega),
              hkept6 _ ⟨chUnchanged_580_599 (by decide) (by decide), by decide, by decide, by decide,
                by decide, by decide, by decide, by decide, by decide⟩]
              dsimp only; rw [mw_ne (by decide), hrQL])
          (by rw [hkeep21_6 _ (by decide) (by decide) (by decide) (by decide)
                (by unfold H4MemLayout.rCurTwoLl; omega),
              hkept6 _ ⟨chUnchanged_580_599 (by decide) (by decide), by decide, by decide, by decide,
                by decide, by decide, by decide, by decide, by decide⟩]
              dsimp only; rw [mw_ne (by decide), hrTwoL])
          (by rw [hkeep21_6 _ (by decide) (by decide) (by decide) (by decide)
                (by unfold H4MemLayout.rCurRemBits; omega), hrRem6])
          hr21
      refine ⟨chF, pendF, #[w] ++ wsT, #[t1Gl.toNat] ++ qsT, fF, sF,
        by simp [hwsTSz]; omega, by simp [hqsTSz]; omega,
        by clear * - hf1 hf2 hf3 hf4 hf5 hf6 hf7 hf8 hf9 hf10 hf11 hf12 hf13 hf14 hf15 hf16 hf17 hf18 hf19 hf20 hf21 hfF; omega,
        by rw [hs21] at hstepF; clear * - hstep6 hstep12 hstepF; dsimp only at *; omega,
        hstF, ?_, ?_, hchF, hfF', ?_, hrF⟩
      · -- `sampleQueryWords (pendL.apply chL) (r + 1) = (pendF.apply chF, #[w] ++ wsT)`
        have hstepW : ∀ (k : Nat) (c0 : V7Challenger) (acc : Array UInt64),
            Id.run (forIn (m := Id) (List.range' 0 k 1) (c0, acc) (fun _ st =>
              let p := chSampleU64With blake2bWhirOracle st.1
              pure (.yield (p.1, st.2.push p.2)))) =
              ((sampleQueryWords c0 k).1, acc ++ (sampleQueryWords c0 k).2) := by
          intro k; induction k with
          | zero => intro c0 acc; rw [sampleQueryWords_run_eq]; simp
          | succ k' ihk =>
            intro c0 acc
            rw [sampleQueryWords_run_eq, List.range'_succ, List.forIn_cons, List.forIn_cons]
            simp only [pure_bind]
            set p := chSampleU64With blake2bWhirOracle c0
            have hsh1 := forIn_id_range'_shift
              (fun (st : V7Challenger × Array UInt64) => let q := chSampleU64With blake2bWhirOracle st.1; (q.1, st.2.push q.2))
              k' 1 (p.1, acc.push p.2)
            have hsh2 := forIn_id_range'_shift
              (fun (st : V7Challenger × Array UInt64) => let q := chSampleU64With blake2bWhirOracle st.1; (q.1, st.2.push q.2))
              k' 1 (p.1, (#[] : Array UInt64).push p.2)
            dsimp only at hsh1 hsh2
            rw [hsh1, hsh2, ihk p.1 (acc.push p.2), ihk p.1 ((#[] : Array UInt64).push p.2)]
            congr 1; rw [← Array.append_assoc]; congr 1
        rw [sampleQueryWords_run_eq, List.range'_succ, List.forIn_cons]
        simp only [pure_bind, hsw]
        have hsh0 := forIn_id_range'_shift
          (fun (st : V7Challenger × Array UInt64) => let q := chSampleU64With blake2bWhirOracle st.1; (q.1, st.2.push q.2))
          r 1 (ch1, (#[] : Array UInt64).push w)
        dsimp only at hsh0
        rw [hsh0, hstepW r ch1 ((#[] : Array UInt64).push w)]
        rw [show (ChPend.empty).apply ch1 = ch1 from rfl] at hwordsT
        rw [hwordsT]; rfl
      · intro j hj hjw hjq
        cases j with
        | zero =>
          simp only [Nat.add_zero, Array.getElem_append_left (by simp : 0 < #[w].size),
            Array.getElem_append_left (by simp : 0 < #[t1Gl.toNat].size)]
          refine ⟨ht1Lt, ?_⟩
          rw [hkeptF _ ⟨chUnchanged_ge_616 (by omega),
            by unfold H4MemLayout.raL0; omega, by unfold H4MemLayout.raL1; omega,
            by unfold H4MemLayout.raL2; omega, by unfold H4MemLayout.ret0; omega,
            by unfold H4MemLayout.tmpSt; omega, by unfold H4MemLayout.t1; omega,
            by unfold H4MemLayout.t2; omega, by unfold H4MemLayout.i0; omega,
            by unfold H4MemLayout.i1; omega, by unfold H4MemLayout.subI2; omega,
            by unfold H4MemLayout.subT0; omega, by unfold H4MemLayout.subT1; omega,
            by unfold H4MemLayout.subT2; omega, by omega⟩]
          exact hqVal
        | succ j' =>
          have hsub := hqMT j' (by omega) (by omega) (by omega)
          have haddr : H4MemLayout.queries + (idx + (j' + 1)) = H4MemLayout.queries + (qCount - r + j') := by omega
          rw [haddr]
          simpa [Array.getElem_append_right (by simp : #[w].size ≤ j' + 1),
            Array.getElem_append_right (by simp : #[t1Gl.toNat].size ≤ j' + 1)] using hsub
      · intro a ha
        rw [hkeptF a ⟨ha.1, ha.2.1, ha.2.2.1, ha.2.2.2.1, ha.2.2.2.2.1, ha.2.2.2.2.2.1,
          ha.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.2.2.1,
          ha.2.2.2.2.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.2.2.2.2.2.1,
          ha.2.2.2.2.2.2.2.2.2.2.2.2.2.1, fun h => ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2 ⟨by clear * - h; omega, h.2⟩⟩,
          hkeep21_6 a ha.2.2.2.2.2.2.2.2.1 ha.2.2.2.2.2.2.2.2.2.1 ha.2.2.2.2.2.2.1 ha.2.2.2.2.2.2.2.1
            (fun heq => ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2 ⟨by clear * - heq; omega, by clear * - heq hrle; omega⟩),
          hkept6 a ⟨ha.1, ha.2.2.2.2.1, ha.2.2.1, ha.2.2.2.1, ha.2.2.2.2.2.2.2.2.2.2.1,
            ha.2.2.2.2.2.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
            ha.2.2.2.2.2.1⟩]
        dsimp only; rw [mw_ne ha.2.1]
  obtain ⟨chF, pendF, ws, quots, fF, sF, hwsSz, hqsSz, hfF, hstepF, hstF, hwords, hqM,
    hchF, hfF', hkeptF, hrF⟩ :=
    hloop qCount (le_refl _) hst hf hch (by rw [Nat.sub_self]; exact hi0) hrQ hrTwo hrRem hrun
  exact ⟨chF, pendF, ws, quots, fF, sF, hwsSz, hqsSz, hfF, hstepF, hstF, hwords,
    fun i hi hiw hiq => by have h1 := hqM i hi hiw hiq; rw [Nat.sub_self, Nat.zero_add] at h1; exact h1,
    hchF, hfF', fun a ha => hkeptF a (by rw [Nat.sub_self, Nat.add_zero]; exact ha), hrF⟩

private theorem powDigestWith_eq_of_hash {ch : V7Challenger} {nonce : Goldilocks} {d : Digest64}
    (h : Blake2bDomain.whirPow.hashBytes
      (pushDigest64 (pushU64LE ByteArray.empty nonce.val) (chFlushWith blake2bWhirOracle ch).state) = d) :
    powDigestWith blake2bWhirOracle ch nonce = (chFlushWith blake2bWhirOracle ch, d) := by
  have hb : blake2bWhirOracle.hashBytes .whirPow = Blake2bDomain.whirPow.hashBytes := rfl
  unfold powDigestWith; dsimp only; rw [hb, h]

/-- **Phase 3c Spec** (`pcs.phase3c` → `pcs.phase3d`): verifies `checkRoundPowWith` (`0 < sp.qpow ≤ 32`),
observes the PoW digest, and runs `whir_q_loop` (`qCount` queries). -/
theorem phase3c_spec {sp : ScheduleParams} {pcs : SubPc} {qCount ll fuel : Nat}
    {ch0 : V7Challenger} {pend0 : ChPend} {s : FsmState}
    (hs : ScheduleSlices table sp pcs)
    (hpcs : pcs = SubPc.ofOffset sp.off)
    (hqpowPos : 0 < sp.qpow) (hqpowLe : sp.qpow ≤ 32)
    (hqLe : qCount ≤ sp.L.maxQueries) (hqLt : H4MemLayout.queries + sp.L.maxQueries < Goldilocks.order)
    (hll : ll ≤ 32)
    (hst : s.st = pcs.phase3c)
    (hf : CoreFrame sp s)
    (hch : ChMemInv ch0 pend0 s)
    (hrQ : s.mem H4MemLayout.rCurQ = GoldilocksExt5.embed (Goldilocks.ofNat qCount))
    (hrTwo : s.mem H4MemLayout.rCurTwoLl = GoldilocksExt5.embed (Goldilocks.ofNat (2 ^ ll)))
    (hrRem : (s.mem H4MemLayout.rCurRemBits).c0 = Goldilocks.ofNat (32 - ll))
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true) :
    ∃ (nonce : Goldilocks) (chPow chQ : V7Challenger) (pendQ : ChPend)
      (ws : Array UInt64) (quots : Array Nat) (f' : Nat) (s' : FsmState),
      ws.size = qCount ∧ quots.size = qCount ∧ f' < fuel ∧ s.step < s'.step ∧
      s'.st = pcs.phase3d ∧
      (∀ (cur : TwoCursor) (rest : ByteArray),
        HasFrontPrefix cur (nonce.pushBytes ByteArray.empty ++ rest) →
        checkRoundPowWith blake2bWhirOracle cur (pend0.apply ch0) sp.qpow =
          some ({ cur with front := cur.front + 8 }, chPow) ∧
        HasFrontPrefix { cur with front := cur.front + 8 } rest) ∧
      sampleQueryWords chPow qCount = (pendQ.apply chQ, ws) ∧
      (∀ i (_ : i < qCount) (hiw : i < ws.size) (hiq : i < quots.size),
        quots[i]'hiq < 2 ^ (32 - ll) ∧
        s'.mem (H4MemLayout.queries + i) = GoldilocksExt5.embed
          ((Goldilocks.ofNat ((ws[i]'hiw).toNat % 2 ^ 32)).sub
            ((Goldilocks.ofNat (quots[i]'hiq)).mul (Goldilocks.ofNat (2 ^ ll))))) ∧
      ChMemInv chQ pendQ s' ∧ CoreFrame sp s' ∧
      MemKept s.mem s'.mem (fun a => ChUnchanged a ∧
        a ≠ H4MemLayout.raL0 ∧ a ≠ H4MemLayout.raL1 ∧ a ≠ H4MemLayout.raL2 ∧
        a ≠ H4MemLayout.arg0 ∧ a ≠ H4MemLayout.arg1 ∧ a ≠ H4MemLayout.ret0 ∧
        a ≠ H4MemLayout.tmpSt ∧ a ≠ H4MemLayout.t0 ∧ a ≠ H4MemLayout.t1 ∧ a ≠ H4MemLayout.t2 ∧
        a ≠ H4MemLayout.i0 ∧ a ≠ H4MemLayout.i1 ∧
        a ≠ H4MemLayout.subI0 ∧ a ≠ H4MemLayout.subI2 ∧
        a ≠ H4MemLayout.subT0 ∧ a ≠ H4MemLayout.subT1 ∧ a ≠ H4MemLayout.subT2 ∧
        ¬(H4MemLayout.tmpDigW ≤ a ∧ a < H4MemLayout.tmpDigW + 8) ∧
        ¬(H4MemLayout.queries ≤ a ∧ a < H4MemLayout.queries + qCount)) ∧
      runWhirVerFsmFuel table pubIo memSize tape f' s' = some true := by
  have hb := subPc_ofOffset_bounds sp hpcs
  have h3c := peel_phase3c hs.hPhase3c
  have hbLt : pcs.phase3c + 72 < Goldilocks.order := by
    subst hpcs; unfold SubPc.ofOffset ScheduleParams.off; cases sp.isBridged <;> decide
  -- `b+0`: `chFlush`
  obtain ⟨_, f1, hf1, hr1⟩ := elim_storeImm_abs (by rw [hst]; ps_at h3c.hPowPre, 0) (gl_lt_order_of_le_65536 (by decide)) hrun
  obtain ⟨_, f2, s2, hf2, hstep2, hst2, hch2, hnext2, hkept2, hr2⟩ :=
    sub_chFlush_spec hs.hChFlush hs.hChFlushRaw hs.hB2PackW16 hs.hB2UnpackRaw
      hs.hZeroB2From1 hs.hZeroB2_0To8 hb.1 hb.2.2.1 rfl
      (by dsimp only; rw [mw_ne (by decide), hf.hsc.2.2.1])
      (b2NextHOk_preserved hf.hnext (by dsimp only; omega) (by dsimp only; rw [mw_ne (by decide)]))
      (chMemInv_mem_congr_core hch (by dsimp only; omega) (fun a ha => by
        have hcb := chCoreAddr_bounds ha; dsimp only; rw [mw_ne (by unfold H4MemLayout.raL0; omega)]))
      (by dsimp only; rw [mw_eq]; rfl) (by omega)
      (by subst hpcs; unfold SubPc.ofOffset ScheduleParams.off; cases sp.isBridged <;> decide)
      hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hb.2.2.2.2.2.1 hr1
  set chFl : V7Challenger := chFlushWith blake2bWhirOracle (pend0.apply ch0)
  -- `b+1..8`: `witA0`, `splitU32`, pack `(lo32, hi32, 0, 0, 0)` into `b2BlkW[0]`:
  obtain ⟨f3, hf3, hr3⟩ := elim_witA0 (by rw [hst2]; ps_at h3c.hPowPre, 1) hr2
  set nonce : Goldilocks := tape.witScalar s2.step
  obtain ⟨f4, hf4, hr4⟩ := elim_splitU32 (by ps_at h3c.hPowPre, 2) hr3; dsimp only at hr4
  obtain ⟨_, f5, hf5, hr5⟩ := elim_storeA0_abs (by ps_at h3c.hPowPre, 3) (gl_lt_order_of_le_65536 (by decide)) hr4; dsimp only at hr5
  obtain ⟨f6, hf6, hr6⟩ := elim_copyReg (by ps_at h3c.hPowC1, 0) (by ps_at h3c.hPowC1, 1) (Or.inr (Or.inr rfl)) hr5
  simp only [fsmRegSel, regA1] at hr6
  obtain ⟨f7, hf7, hr7⟩ := elim_setE0 (by ps_at h3c.hPowMid, 0) hr6; dsimp only at hr7
  obtain ⟨_, f8, hf8, hr8⟩ := elim_mulMem_abs (by ps_at h3c.hPowMid, 1) (gl_lt_order_of_le_65536 (by decide)) hr7; dsimp only at hr8
  obtain ⟨_, f9, hf9, hr9⟩ := elim_addMem_abs (by ps_at h3c.hPowMid, 2) (gl_lt_order_of_le_65536 (by decide)) hr8; dsimp only at hr9
  obtain ⟨_, f10, hf10, hr10⟩ := elim_storeE_abs (by ps_at h3c.hPowMid, 3) (gl_lt_order_of_le_65536 (by decide)) hr9; dsimp only at hr10
  have hblk0 : ((GoldilocksExt5.embed (Goldilocks.ofNat (nonce.toNat / 2 ^ 32))).mul
        (memWrite s2.mem H4MemLayout.t0 (GoldilocksExt5.embed ((Goldilocks.ofNat (nonce.toNat % 2 ^ 32)).add (Goldilocks.ofNat 0)))
          H4MemLayout.constExtX)).add
        (memWrite s2.mem H4MemLayout.t0 (GoldilocksExt5.embed ((Goldilocks.ofNat (nonce.toNat % 2 ^ 32)).add (Goldilocks.ofNat 0)))
          H4MemLayout.t0) =
      ext5OfU64W (nonce.val) := by
    rw [mw_ne (by decide), mw_eq,
      hkept2 _ ⟨chUnchanged_lt_378 (by decide), by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩]
    dsimp only; rw [mw_ne (by decide), hf.hsc.2.1, ext5_mul_extX,
      show Goldilocks.ofNat 0 = Goldilocks.zero from rfl, gl_add_zero]
    unfold ext5OfU64W GoldilocksExt5.embed GoldilocksExt5.add
    simp only [gl_zero_add, gl_add_zero]; rfl
  -- `b+9..12`: `copyW8 chStateW (b2BlkW + 1)`, `zeroB2From9` (`b2BlkW[9..15] := 0`):
  obtain ⟨_, f11, hf11, hr11⟩ := elim_storeImm_abs (by ps_at h3c.hPowMid, 4) (gl_lt_order_of_le_65536 (by decide)) hr10; dsimp only at hr11
  obtain ⟨_, f12, hf12, hr12⟩ := elim_storeImm_abs (by ps_at h3c.hPowMid, 5) (gl_lt_order_of_le_65536 (by decide)) hr11; dsimp only at hr12
  obtain ⟨_, f13, hf13, hr13⟩ := elim_storeImm_abs (by ps_at h3c.hPowMid, 6) (gl_lt_order_of_le_65536 (by decide)) hr12; dsimp only at hr13
  obtain ⟨f14, s14, hf14, hstep14, hst14, hcp14, hkept14, hr14⟩ :=
    sub_copyW8_spec (src := H4MemLayout.chStateW) (dst := H4MemLayout.b2BlkW + 1) hs.hCopyW8 rfl
      (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_eq]; rfl)
      (by dsimp only; rw [mw_ne (by decide), mw_eq]; rfl)
      (by decide) (by decide)
      (fun k hk => ⟨by unfold H4MemLayout.b2BlkW H4MemLayout.raL0; omega,
        by unfold H4MemLayout.b2BlkW H4MemLayout.arg0; omega,
        by unfold H4MemLayout.b2BlkW H4MemLayout.arg1; omega,
        by unfold H4MemLayout.b2BlkW H4MemLayout.subI0; omega⟩)
      (fun k hk => by unfold H4MemLayout.chStateW H4MemLayout.subI0; omega)
      (fun i hi j hj => by unfold H4MemLayout.b2BlkW H4MemLayout.chStateW; omega)
      (by dsimp only; rw [mw_eq]; rfl) (by omega) hb.2.2.2.2.1 hr13
  obtain ⟨_, f15, hf15, hr15⟩ := elim_storeImm_abs (by rw [hst14]; ps_at h3c.hPowMid, 7) (gl_lt_order_of_le_65536 (by decide)) hr14
  obtain ⟨f16, s16, hf16, hstep16, hst16, hzero16, hkept16, hr16⟩ :=
    sub_zeroB2From1_at (off := 8) hs.hZeroB2From1 (by decide) (by dsimp only; rw [hb.1])
      (by dsimp only; rw [mw_eq]; rfl) (by omega) hr15
  -- `b+13..15`: `b2CompFF 72 6`:
  obtain ⟨_, f17, hf17, hr17⟩ := elim_storeImm_abs (by rw [hst16]; ps_at h3c.hPowMid, 8) (gl_lt_order_of_le_65536 (by decide)) hr16
  obtain ⟨_, f18, hf18, hr18⟩ := elim_storeImm_abs (by ps_at h3c.hPowMid, 9) (gl_lt_order_of_le_65536 (by decide)) hr17; dsimp only at hr18
  obtain ⟨_, f19, hf19, hr19⟩ := elim_storeImm_abs (by ps_at h3c.hPowMid, 10) (gl_lt_order_of_le_65536 (by decide)) hr18; dsimp only at hr19
  let powBlk : Blake2b.Block :=
    ⟨nonce.val, chFl.state.w0, chFl.state.w1, chFl.state.w2, chFl.state.w3,
     chFl.state.w4, chFl.state.w5, chFl.state.w6, chFl.state.w7, 0, 0, 0, 0, 0, 0, 0⟩
  have hkeep16_2 : ∀ a, a ≠ H4MemLayout.raL0 → a ≠ H4MemLayout.raL2 → a ≠ H4MemLayout.arg0 →
      a ≠ H4MemLayout.arg1 → a ≠ H4MemLayout.t0 → a ≠ H4MemLayout.subI0 →
      ¬(H4MemLayout.b2BlkW ≤ a ∧ a < H4MemLayout.b2BlkW + 16) →
      s16.mem a = s2.mem a := fun a h1 h2 h3 h4 h5 h6 h7 => by
    rw [hkept16 a (by unfold H4MemLayout.b2BlkW at *; omega)]; dsimp only; rw [mw_ne h2,
      hkept14 a ⟨h6, by unfold H4MemLayout.b2BlkW at *; omega⟩]; dsimp only
    rw [mw_ne h1, mw_ne h4, mw_ne h3, mw_ne (by intro heq; exact h7 ⟨by omega, by omega⟩), mw_ne h5]
  have hblk16 : MemHasBlockW16 s16.mem H4MemLayout.b2BlkW powBlk := by
    intro k hk
    by_cases hk0 : k = 0
    · subst hk0
      rw [hkept16 _ (by unfold H4MemLayout.b2BlkW; omega)]; dsimp only
      rw [mw_ne (by decide), hkept14 _ ⟨by decide, by unfold H4MemLayout.b2BlkW; omega⟩]; dsimp only
      rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_eq]; exact hblk0
    · by_cases hk9 : k < 9
      · rw [hkept16 _ (by unfold H4MemLayout.b2BlkW; omega)]; dsimp only; rw [mw_ne (by unfold H4MemLayout.b2BlkW H4MemLayout.raL2; omega)]
        have h1 := hcp14 (k - 1) (by omega)
        rw [show H4MemLayout.b2BlkW + 1 + (k - 1) = H4MemLayout.b2BlkW + k by omega] at h1
        rw [h1]; dsimp only
        rw [mw_ne (by unfold H4MemLayout.chStateW H4MemLayout.raL0; omega),
          mw_ne (by unfold H4MemLayout.chStateW H4MemLayout.arg1; omega),
          mw_ne (by unfold H4MemLayout.chStateW H4MemLayout.arg0; omega),
          mw_ne (by unfold H4MemLayout.chStateW H4MemLayout.b2BlkW; omega),
          mw_ne (by unfold H4MemLayout.chStateW H4MemLayout.t0; omega)]
        have hstW := hch2.2.2.2.2.2.1 (k - 1) (by omega)
        have hkeq : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 := by omega
        rcases hkeq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact hstW
      · have hz := hzero16 k (by omega) (by omega)
        rw [hz]
        have hkeq : k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 := by omega
        rcases hkeq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          (change GoldilocksExt5.zero = ext5OfU64W 0; decide)
  have hb2CompLt : pcs.b2CompFF + 10 < Goldilocks.order := by
    subst hpcs; unfold SubPc.ofOffset ScheduleParams.off; cases sp.isBridged <;> decide
  have hb2UnpLt : pcs.b2Unpack + 7 < Goldilocks.order := by
    subst hpcs; unfold SubPc.ofOffset ScheduleParams.off; cases sp.isBridged <;> decide
  obtain ⟨_, _, hId, f20, s20, hf20, hstep20, hst20, hhIdLt, hb2Pow, hret20, hnext20, hkept20, hr20⟩ :=
    sub_b2CompFF_spec (tLo := 72) (domId := 6) (blk := powBlk) hs.hB2CompFF hs.hB2PackW16 rfl
      (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide),
          hkeep16_2 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by unfold H4MemLayout.constExtX2 H4MemLayout.b2BlkW; omega),
          hkept2 _ ⟨chUnchanged_lt_378 (by decide), by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩]
          dsimp only; rw [mw_ne (by decide), hf.hsc.2.2.1])
      (b2NextHOk_preserved hnext2 (by dsimp only at hstep14 hstep16 ⊢; omega) (by
        dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide),
          hkeep16_2 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by unfold H4MemLayout.b2NextH H4MemLayout.b2BlkW; omega)]))
      (fun k hk => by dsimp only; rw [mw_ne (by unfold H4MemLayout.b2BlkW H4MemLayout.raL0; omega),
        mw_ne (by unfold H4MemLayout.b2BlkW H4MemLayout.arg1; omega),
        mw_ne (by unfold H4MemLayout.b2BlkW H4MemLayout.arg0; omega), hblk16 k hk])
      (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_eq]; rfl) (by decide)
      (by dsimp only; rw [mw_ne (by decide), mw_eq]; rfl) (by decide)
      (by dsimp only; rw [mw_eq]; rfl) (by omega) hb2CompLt hr19
  have hpowDig : tape.b2Table hId =
      Blake2bDomain.whirPow.hashBytes (pushDigest64 (pushU64LE ByteArray.empty nonce.val) chFl.state) := by
    rw [hb2Pow]; exact pow_hash_eq nonce chFl.state
  -- `b+16..25`: `b2ReadOut 0`, extract `w0_lo32` into `idx`, set `i0 := sp.qpow`:
  obtain ⟨f21, hf21, hr21⟩ := elim_setA0 (by rw [hst20]; ps_at h3c.hPowMid, 11) hr20
  obtain ⟨f22, hf22, hr22⟩ := elim_movJ (by ps_at h3c.hPowMid, 12) hr21; dsimp only at hr22
  obtain ⟨_, f23, hf23, hr23⟩ := elim_loadA0_abs (by ps_at h3c.hPowMid, 13) (gl_lt_order_of_le_65536 (by decide)) hr22; dsimp only at hr23
  obtain ⟨_, f24, hf24, hr24⟩ := elim_b2ReadOut (by ps_at h3c.hPowMid, 14) hr23; dsimp only at hr24
  obtain ⟨f25, hf25, hr25⟩ := elim_eRotate (by ps_at h3c.hPowMid, 15) hr24; dsimp only at hr25
  obtain ⟨f26, hf26, hr26⟩ := elim_movIdx (by ps_at h3c.hPowMid, 16) hr25; dsimp only at hr26
  obtain ⟨f27, hf27, hr27⟩ := elim_eRotate (by ps_at h3c.hPowMid, 17) hr26; dsimp only at hr27
  obtain ⟨_, f28, hf28, hr28⟩ := elim_storeA0_abs (by ps_at h3c.hPowMid, 18) (gl_lt_order_of_le_65536 (by decide)) hr27; dsimp only at hr28
  obtain ⟨_, f29, hf29, hr29⟩ := elim_storeImm_abs (by ps_at h3c.hPowMid, 19) (gl_lt_order_of_le_65536 (by decide)) hr28; dsimp only at hr29
  have hhIdNat : (s20.mem H4MemLayout.ret0).c0.toNat = hId := by
    rw [hret20]; exact gl_toNat_ofNat_lt (by unfold Goldilocks.order; omega)
  have hj0Nat : (Goldilocks.ofNat 0).toNat = 0 := gl_toNat_ofNat_lt (by decide)
  have hlo32 : (digest64LaneLimbs (tape.b2Table (s20.mem H4MemLayout.ret0).c0.toNat) (Goldilocks.ofNat 0).toNat).1 =
      Goldilocks.ofNat ((tape.b2Table hId).w0.toNat % 2 ^ 32) := by
    rw [hhIdNat, hj0Nat]; unfold digest64LaneLimbs; rfl
  -- `b+26..35 → b+36`: `phase3c_powLoLoop` proves `2 ^ sp.qpow ∣ (tape.b2Table hId).w0.toNat % 2 ^ 32`!
  obtain ⟨hdvdPow, f30, s30, hf30, hstep30, hst30, hkept30, hr30⟩ :=
    phase3c_powLoLoop (rem := sp.qpow) (x0 := (tape.b2Table hId).w0.toNat % 2 ^ 32) hs h3c hpcs
      hqpowLe (Nat.mod_lt _ (by decide)) rfl (by dsimp only; rw [mw_eq]; rfl) (by dsimp only; exact hlo32) hr29
  have hpowOk : checkPowDigest sp.qpow (tape.b2Table hId) = true :=
    checkPowDigest_of_dvd_lo32 hqpowPos hqpowLe hdvdPow
  -- `b+36..42`: `b2Unpack ret0 tmpDigW`, `chObsW8 tmpDigW`, `i0 := 0`:
  obtain ⟨_, f31, hf31, hr31⟩ := elim_loadA0_abs (by rw [hst30]; ps_at h3c.hPowEnd, 1) (gl_lt_order_of_le_65536 (by decide)) hr30
  obtain ⟨_, f32, hf32, hr32⟩ := elim_storeA0_abs (by ps_at h3c.hPowEnd, 2) (gl_lt_order_of_le_65536 (by decide)) hr31; dsimp only at hr32
  obtain ⟨_, f33, hf33, hr33⟩ := elim_storeImm_abs (by ps_at h3c.hPowEnd, 3) (gl_lt_order_of_le_65536 (by decide)) hr32; dsimp only at hr33
  obtain ⟨_, f34, hf34, hr34⟩ := elim_storeImm_abs (by ps_at h3c.hPowEnd, 4) (gl_lt_order_of_le_65536 (by decide)) hr33; dsimp only at hr34
  have hkeep30_20 : ∀ a, a ≠ H4MemLayout.i0 → a ≠ H4MemLayout.t2 → s30.mem a = s20.mem a := fun a h1 h2 => by
    rw [hkept30 a h1]; dsimp only; rw [mw_ne h1, mw_ne h2]
  have hkeep20_2 : ∀ a, a ≠ H4MemLayout.raL0 → a ≠ H4MemLayout.raL2 → a ≠ H4MemLayout.arg0 →
      a ≠ H4MemLayout.arg1 → a ≠ H4MemLayout.ret0 → a ≠ H4MemLayout.t0 → a ≠ H4MemLayout.subI0 →
      a ≠ H4MemLayout.b2HCur → a ≠ H4MemLayout.b2NextH →
      ¬(H4MemLayout.b2BlkW ≤ a ∧ a < H4MemLayout.b2BlkW + 16) →
      s20.mem a = s2.mem a := fun a h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 => by
    rw [hkept20 a ⟨h8, h9, h2, h5⟩]; dsimp only; rw [mw_ne h1, mw_ne h4, mw_ne h3, hkeep16_2 a h1 h2 h3 h4 h6 h7 h10]
  obtain ⟨f35, s35, hf35, hstep35, hst35, hdig35, hkept35, hr35⟩ :=
    sub_b2Unpack_spec (hId := hId) (dst := H4MemLayout.tmpDigW) hs.hB2Unpack hs.hB2UnpackRaw rfl
      (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide),
          hkeep30_20 _ (by decide) (by decide),
          hkeep20_2 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by unfold H4MemLayout.constExtX2 H4MemLayout.b2BlkW; omega),
          hkept2 _ ⟨chUnchanged_lt_378 (by decide), by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩]
          dsimp only; rw [mw_ne (by decide), hf.hsc.2.2.1])
      (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_eq]; dsimp only [GoldilocksExt5.embed]
          rw [hkeep30_20 _ (by decide) (by decide), hret20, show Goldilocks.ofNat 0 = Goldilocks.zero from rfl, gl_add_zero]; rfl)
      (by unfold Goldilocks.order; omega)
      (by dsimp only; rw [mw_ne (by decide), mw_eq]; rfl) (by decide)
      (fun k hk => ⟨by unfold H4MemLayout.tmpDigW H4MemLayout.constExtX2; omega,
        by unfold H4MemLayout.tmpDigW H4MemLayout.raL0; omega,
        by unfold H4MemLayout.tmpDigW H4MemLayout.raL2; omega,
        by unfold H4MemLayout.tmpDigW H4MemLayout.subI2; omega,
        by unfold H4MemLayout.tmpDigW H4MemLayout.tmpSt; omega,
        by unfold H4MemLayout.tmpDigW H4MemLayout.subT0; omega,
        by unfold H4MemLayout.tmpDigW H4MemLayout.subT1; omega,
        by unfold H4MemLayout.tmpDigW H4MemLayout.subT2; omega⟩)
      (by dsimp only; rw [mw_eq]; rfl) (by omega)
      hb2UnpLt hb.2.2.2.2.2.1 hr34
  obtain ⟨_, f36, hf36, hr36⟩ := elim_storeImm_abs (by rw [hst35]; ps_at h3c.hPowEnd, 5) (gl_lt_order_of_le_65536 (by decide)) hr35
  obtain ⟨_, f37, hf37, hr37⟩ := elim_storeImm_abs (by ps_at h3c.hPowEnd, 6) (gl_lt_order_of_le_65536 (by decide)) hr36; dsimp only at hr37
  have hkeep35_2 : ∀ a, ChUnchanged a → a ≠ H4MemLayout.raL0 → a ≠ H4MemLayout.raL2 →
      a ≠ H4MemLayout.arg0 → a ≠ H4MemLayout.arg1 → a ≠ H4MemLayout.ret0 → a ≠ H4MemLayout.tmpSt →
      a ≠ H4MemLayout.t0 → a ≠ H4MemLayout.t2 → a ≠ H4MemLayout.i0 →
      a ≠ H4MemLayout.subI0 → a ≠ H4MemLayout.subI2 →
      a ≠ H4MemLayout.subT0 → a ≠ H4MemLayout.subT1 → a ≠ H4MemLayout.subT2 →
      ¬(H4MemLayout.tmpDigW ≤ a ∧ a < H4MemLayout.tmpDigW + 8) →
      s35.mem a = s2.mem a := fun a hch' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 => by
    rw [hkept35 a ⟨h2, h11, h6, h12, h13, h14, h15⟩]; dsimp only
    rw [mw_ne h1, mw_ne h4, mw_ne h3, hkeep30_20 a h9 h8,
      hkeep20_2 a h1 h2 h3 h4 h5 h7 h10 hch'.1.2.2.2.2.2.2.2.1 hch'.1.1 hch'.1.2.2.2.2.2.2.2.2.2]
  obtain ⟨pendPow, f38, s38, hf38, hstep38, hst38, hpendPow, hch38, hkept38, hr38⟩ :=
    sub_chObsW8_spec (src := H4MemLayout.tmpDigW) (ws := digestToRawDig (tape.b2Table hId))
      hs.hChObsW8 hs.hCopyW8 (scheduleSlices_isFailTrap hs) rfl
      (chMemInv_mem_congr_core hch2 (by dsimp only at hstep14 hstep16 hstep20 hstep30 hstep35 ⊢; omega) (fun a ha => by
        have hcb := chCoreAddr_bounds ha; dsimp only
        rw [mw_ne (by unfold H4MemLayout.raL0; omega), mw_ne (by unfold H4MemLayout.arg0; omega),
          hkept35 a ⟨by unfold H4MemLayout.raL2; omega, by unfold H4MemLayout.subI2; omega,
            by unfold H4MemLayout.tmpSt; omega, by unfold H4MemLayout.subT0; omega,
            by unfold H4MemLayout.subT1; omega, by unfold H4MemLayout.subT2; omega,
            by unfold H4MemLayout.tmpDigW; omega⟩]; dsimp only
        rw [mw_ne (by unfold H4MemLayout.raL0; omega), mw_ne (by unfold H4MemLayout.arg1; omega),
          mw_ne (by unfold H4MemLayout.arg0; omega),
          hkeep30_20 a (by unfold H4MemLayout.i0; omega) (by unfold H4MemLayout.t2; omega),
          hkeep20_2 a (by unfold H4MemLayout.raL0; omega) (by unfold H4MemLayout.raL2; omega)
            (by unfold H4MemLayout.arg0; omega) (by unfold H4MemLayout.arg1; omega)
            (by unfold H4MemLayout.ret0; omega) (by unfold H4MemLayout.t0; omega)
            (by unfold H4MemLayout.subI0; omega) (by unfold H4MemLayout.b2HCur; omega)
            (by unfold H4MemLayout.b2NextH; omega) (by unfold H4MemLayout.b2BlkW; omega)]))
      (by dsimp only; rw [mw_ne (by decide), mw_eq]; rfl) (by decide)
      (fun k => by dsimp only; rw [mw_ne (by unfold H4MemLayout.tmpDigW H4MemLayout.raL0; omega),
        mw_ne (by unfold H4MemLayout.tmpDigW H4MemLayout.arg0; omega)]; exact hdig35 k.val k.isLt)
      (fun k hk => ⟨by unfold H4MemLayout.tmpDigW H4MemLayout.chOutPos; omega,
        by unfold H4MemLayout.tmpDigW H4MemLayout.chOutHalf; omega,
        by unfold H4MemLayout.tmpDigW H4MemLayout.chPendCnt; omega,
        by unfold H4MemLayout.tmpDigW H4MemLayout.arg0; omega,
        by unfold H4MemLayout.tmpDigW H4MemLayout.arg1; omega,
        by unfold H4MemLayout.tmpDigW H4MemLayout.subI0; omega,
        by unfold H4MemLayout.tmpDigW H4MemLayout.raL0; omega,
        by unfold H4MemLayout.tmpDigW H4MemLayout.chPend0W; omega,
        by unfold H4MemLayout.tmpDigW H4MemLayout.chPend1W; omega⟩)
      (by dsimp only; rw [mw_eq]; rfl) (by omega)
      hb.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hb.2.2.2.1 hb.2.2.2.2.1 hr37
  dsimp only at hpendPow; subst hpendPow
  obtain ⟨_, f39, hf39, hr39⟩ := elim_storeImm_abs (by rw [hst38]; ps_at h3c.hPowEnd, 7) (gl_lt_order_of_le_65536 (by decide)) hr38
  obtain ⟨s39, hs39, hr39⟩ : ∃ s39, s39 = _ ∧ runWhirVerFsmFuel table pubIo memSize tape f39 s39 = some true := ⟨_, rfl, hr39⟩
  have hkeep39_2 : ∀ a, ChUnchanged a → a ≠ H4MemLayout.raL0 → a ≠ H4MemLayout.raL2 →
      a ≠ H4MemLayout.arg0 → a ≠ H4MemLayout.arg1 → a ≠ H4MemLayout.ret0 → a ≠ H4MemLayout.tmpSt →
      a ≠ H4MemLayout.t0 → a ≠ H4MemLayout.t2 → a ≠ H4MemLayout.i0 →
      a ≠ H4MemLayout.subI0 → a ≠ H4MemLayout.subI2 →
      a ≠ H4MemLayout.subT0 → a ≠ H4MemLayout.subT1 → a ≠ H4MemLayout.subT2 →
      ¬(H4MemLayout.tmpDigW ≤ a ∧ a < H4MemLayout.tmpDigW + 8) →
      s39.mem a = s2.mem a := fun a hch' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 => by
    rw [hs39]; dsimp only; rw [mw_ne h9,
      hkept38 a ⟨hch'.2.2.2.2.1, hch'.2.2.2.2.2.2.1, hch'.2.2.2.2.2.1, h4, h10,
        hch'.2.2.2.2.2.2.2.2.1, hch'.2.2.2.2.2.2.2.2.2.1⟩]; dsimp only
    rw [mw_ne h1, mw_ne h3, hkeep35_2 a hch' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15]
  have hkeep39_0 : ∀ a, ChUnchanged a → a ≠ H4MemLayout.raL0 → a ≠ H4MemLayout.raL1 → a ≠ H4MemLayout.raL2 →
      a ≠ H4MemLayout.arg0 → a ≠ H4MemLayout.arg1 → a ≠ H4MemLayout.ret0 → a ≠ H4MemLayout.tmpSt →
      a ≠ H4MemLayout.t0 → a ≠ H4MemLayout.t2 → a ≠ H4MemLayout.i0 →
      a ≠ H4MemLayout.subI0 → a ≠ H4MemLayout.subI2 →
      a ≠ H4MemLayout.subT0 → a ≠ H4MemLayout.subT1 → a ≠ H4MemLayout.subT2 →
      ¬(H4MemLayout.tmpDigW ≤ a ∧ a < H4MemLayout.tmpDigW + 8) →
      s39.mem a = s.mem a := fun a hch' h1 h1a h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 => by
    rw [hkeep39_2 a hch' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15,
      hkept2 a ⟨hch', h1a, h2, h11, h12, h13, h14, h6⟩]; dsimp only; rw [mw_ne h1]
  have hnext39 : B2NextHOk s39 :=
    b2NextHOk_preserved hnext20 (by rw [hs39]; dsimp only at hstep30 hstep35 hstep38 ⊢; omega) (by
      rw [hs39]; dsimp only; rw [mw_ne (by decide),
        hkept38 _ ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩]
      dsimp only; rw [mw_ne (by decide), mw_ne (by decide),
        hkept35 _ ⟨by decide, by decide, by decide, by decide, by decide, by decide,
          by unfold H4MemLayout.b2NextH H4MemLayout.tmpDigW; omega⟩]
      dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide),
        hkeep30_20 _ (by decide) (by decide)])
  -- `b+43..70 → pcs.phase3d`: `whir_q_loop`
  obtain ⟨chQ, pendQ, ws, quots, f40, s40, hwsSz, hqsSz, hf40, hstep40, hst40, hwords, hqM,
    hch40, hf40', hkept40, hr40⟩ :=
    phase3c_qLoop hs h3c hpcs hqLe hqLt hll (by rw [hs39])
      (coreFrame_of_ge_bitrev hf hnext39
        (fun a ha => hkeep39_0 a (chUnchanged_lt_378 (by unfold H4MemLayout.raL0 at *; omega))
          (by omega) (by unfold H4MemLayout.raL0 H4MemLayout.raL1 at *; omega)
          (by unfold H4MemLayout.raL0 H4MemLayout.raL2 at *; omega) (by unfold H4MemLayout.raL0 H4MemLayout.arg0 at *; omega)
          (by unfold H4MemLayout.raL0 H4MemLayout.arg1 at *; omega) (by unfold H4MemLayout.raL0 H4MemLayout.ret0 at *; omega)
          (by unfold H4MemLayout.raL0 H4MemLayout.tmpSt at *; omega) (by unfold H4MemLayout.raL0 H4MemLayout.t0 at *; omega)
          (by unfold H4MemLayout.raL0 H4MemLayout.t2 at *; omega) (by unfold H4MemLayout.raL0 H4MemLayout.i0 at *; omega)
          (by unfold H4MemLayout.raL0 H4MemLayout.subI0 at *; omega) (by unfold H4MemLayout.raL0 H4MemLayout.subI2 at *; omega)
          (by unfold H4MemLayout.raL0 H4MemLayout.subT0 at *; omega) (by unfold H4MemLayout.raL0 H4MemLayout.subT1 at *; omega)
          (by unfold H4MemLayout.raL0 H4MemLayout.subT2 at *; omega)
          (by unfold H4MemLayout.raL0 H4MemLayout.tmpDigW at *; omega))
        (fun a ha => hkeep39_0 a (chUnchanged_ge_616 (by unfold H4MemLayout.bitrevT0 at *; omega))
          (by unfold H4MemLayout.bitrevT0 H4MemLayout.raL0 at *; omega) (by unfold H4MemLayout.bitrevT0 H4MemLayout.raL1 at *; omega)
          (by unfold H4MemLayout.bitrevT0 H4MemLayout.raL2 at *; omega) (by unfold H4MemLayout.bitrevT0 H4MemLayout.arg0 at *; omega)
          (by unfold H4MemLayout.bitrevT0 H4MemLayout.arg1 at *; omega) (by unfold H4MemLayout.bitrevT0 H4MemLayout.ret0 at *; omega)
          (by unfold H4MemLayout.bitrevT0 H4MemLayout.tmpSt at *; omega) (by unfold H4MemLayout.bitrevT0 H4MemLayout.t0 at *; omega)
          (by unfold H4MemLayout.bitrevT0 H4MemLayout.t2 at *; omega) (by unfold H4MemLayout.bitrevT0 H4MemLayout.i0 at *; omega)
          (by unfold H4MemLayout.bitrevT0 H4MemLayout.subI0 at *; omega) (by unfold H4MemLayout.bitrevT0 H4MemLayout.subI2 at *; omega)
          (by unfold H4MemLayout.bitrevT0 H4MemLayout.subT0 at *; omega) (by unfold H4MemLayout.bitrevT0 H4MemLayout.subT1 at *; omega)
          (by unfold H4MemLayout.bitrevT0 H4MemLayout.subT2 at *; omega)
          (by unfold H4MemLayout.bitrevT0 H4MemLayout.tmpDigW at *; omega)))
      (chMemInv_mem_congr_core hch38 (by rw [hs39]; dsimp only; omega) (fun a ha => by
        have hcb := chCoreAddr_bounds ha; rw [hs39]; dsimp only; rw [mw_ne (by unfold H4MemLayout.i0; omega)]))
      (by rw [hs39]; dsimp only; rw [mw_eq])
      (by rw [hkeep39_0 _ (chUnchanged_580_599 (by decide) (by decide)) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by unfold H4MemLayout.rCurQ H4MemLayout.tmpDigW; omega), hrQ])
      (by rw [hkeep39_0 _ (chUnchanged_580_599 (by decide) (by decide)) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by unfold H4MemLayout.rCurTwoLl H4MemLayout.tmpDigW; omega), hrTwo])
      (by rw [hkeep39_0 _ (chUnchanged_580_599 (by decide) (by decide)) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by unfold H4MemLayout.rCurRemBits H4MemLayout.tmpDigW; omega), hrRem])
      hr39
  have hchPowEq : (ChPend.one (digestToRawDig (tape.b2Table hId))).apply chFl =
      chFl.observeDigest64 (tape.b2Table hId) := by
    unfold ChPend.apply; dsimp only; rw [rawDigToDigest_digestToRawDig]
  rw [hchPowEq] at hwords
  refine ⟨nonce, chFl.observeDigest64 (tape.b2Table hId), chQ, pendQ, ws, quots, f40, s40,
    hwsSz, hqsSz,
    by clear * - hf1 hf2 hf3 hf4 hf5 hf6 hf7 hf8 hf9 hf10 hf11 hf12 hf13 hf14 hf15 hf16 hf17 hf18 hf19 hf20
        hf21 hf22 hf23 hf24 hf25 hf26 hf27 hf28 hf29 hf30 hf31 hf32 hf33 hf34 hf35 hf36 hf37 hf38 hf39 hf40; omega,
    by rw [hs39] at hstep40; clear * - hstep2 hstep14 hstep16 hstep20 hstep30 hstep35 hstep38 hstep40; dsimp only at *; omega,
    hst40, ?_, hwords, hqM, hch40, hf40', fun a ha => ?_, hr40⟩
  · intro cur rest hfr
    obtain ⟨hrdN, hfr1⟩ := readFrontBase_of_hasFrontPrefix hfr
    have hpowPair : powDigestWith blake2bWhirOracle (pend0.apply ch0) nonce = (chFl, tape.b2Table hId) :=
      powDigestWith_eq_of_hash hpowDig.symm
    unfold checkRoundPowWith
    have hq0 : (sp.qpow == 0) = false := beq_false_of_ne (by omega)
    simp only [hq0, Bool.false_eq_true, ↓reduceIte]
    rw [hrdN, option_bind_some]; dsimp only
    rw [hpowPair, hpowOk]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact ⟨trivial, hfr1⟩
  · rw [hkept40 a ⟨ha.1, ha.2.1, ha.2.2.1, ha.2.2.2.1, ha.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.1,
      ha.2.2.2.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.2.2.2.2.1,
      ha.2.2.2.2.2.2.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩,
      hkeep39_0 a ha.1 ha.2.1 ha.2.2.1 ha.2.2.2.1 ha.2.2.2.2.1 ha.2.2.2.2.2.1 ha.2.2.2.2.2.2.1
        ha.2.2.2.2.2.2.2.1 ha.2.2.2.2.2.2.2.2.1 ha.2.2.2.2.2.2.2.2.2.2.1 ha.2.2.2.2.2.2.2.2.2.2.2.1
        ha.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]

end Phase3bc

end Cryptix.CertiWHIR.Exec.WhirVerSchedule

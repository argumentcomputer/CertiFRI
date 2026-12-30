import CryptixProofs.CertiWHIR.Exec.WhirVerSchedule.Challenger

/-!
# `V7Challenger` Squeeze & Rejection-Sampling Subroutines (`ChallengerSample`)

Proves O(1)-composable forward-elimination Hoare specifications matching
`chSqueezeBlockWith`, `chSampleU64With`, `chSampleBaseAuxWith`, and
`sampleChallengeExt5With` (instantiated with `blake2bWhirOracle`) for:
- `chRefillRaw`, `chSampU64`, `chSampExt5` (unconditional disjunction, ZERO `hSample64`!).
-/

set_option autoImplicit false

namespace Cryptix.CertiWHIR.Exec.WhirVerSchedule

open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7 Cryptix.CertiWHIR
  Cryptix.CertiWHIR.Ext5Air Cryptix.CertiWHIR.Blake2b512Air Cryptix.CertiWHIR.Hop4Air
  Cryptix.CertiWHIR.Exec.Ext5AirSound

section SampleChSubs

variable {table : Array PhaseEntry} {pubIo : PubIoMap} {memSize : Nat} {tape : FsmTape}

theorem chSqueezeBlockWith_of_empty (H : WhirHashOracle) (ch : V7Challenger)
    (hp0 : ch.pending = ByteArray.empty) (hsqz : ch.squeezeDomain = .whirSqueeze) :
    chSqueezeBlockWith H ch =
      ({ ch with
         squeezeCtr := ch.squeezeCtr + 1
         outWords := digest64Words (H.hashBytes .whirSqueeze
           (pushU64LE (pushDigest64 (pushU64LE ByteArray.empty ch.round) ch.state) ch.squeezeCtr))
         outPos := 0 },
       digest64Words (H.hashBytes .whirSqueeze
         (pushU64LE (pushDigest64 (pushU64LE ByteArray.empty ch.round) ch.state) ch.squeezeCtr))) := by
  have hfl : chFlushWith H ch = ch := by unfold chFlushWith; rw [hp0]; rfl
  unfold chSqueezeBlockWith
  rw [hfl]
  dsimp only
  rw [hsqz]

theorem chSampleU64With_of_empty_refill (H : WhirHashOracle) (ch : V7Challenger)
    (hp0 : ch.pending = ByteArray.empty) (hsqz : ch.squeezeDomain = .whirSqueeze)
    (hge : ch.outWords.size ≤ ch.outPos) :
    chSampleU64With H ch =
      ({ ch with
         squeezeCtr := ch.squeezeCtr + 1
         outWords := digest64Words (H.hashBytes .whirSqueeze
           (pushU64LE (pushDigest64 (pushU64LE ByteArray.empty ch.round) ch.state) ch.squeezeCtr))
         outPos := 1 },
       digestWord (H.hashBytes .whirSqueeze
         (pushU64LE (pushDigest64 (pushU64LE ByteArray.empty ch.round) ch.state) ch.squeezeCtr)) 0) := by
  have hfl : chFlushWith H ch = ch := by unfold chFlushWith; rw [hp0]; rfl
  unfold chSampleU64With
  rw [hfl]
  simp only [not_lt.mpr hge, ↓reduceDIte]
  rw [chSqueezeBlockWith_of_empty H ch hp0 hsqz]
  rfl

theorem chSampleU64With_of_buffered (H : WhirHashOracle) (ch : V7Challenger) (dOut : Digest64)
    (hp0 : ch.pending = ByteArray.empty) (houtW : ch.outWords = digest64Words dOut)
    (hlt : ch.outPos < 8) :
    chSampleU64With H ch = ({ ch with outPos := ch.outPos + 1 }, digestWord dOut ch.outPos) := by
  have hfl : chFlushWith H ch = ch := by unfold chFlushWith; rw [hp0]; rfl
  have hltS : ch.outPos < ch.outWords.size := by rw [houtW]; simp [digest64Words]; omega
  unfold chSampleU64With
  rw [hfl]
  simp only [hltS, ↓reduceDIte]
  have hget : ch.outWords[ch.outPos]'hltS = digestWord dOut ch.outPos := by
    have h := digest64Words_getD_eq dOut hlt
    rw [← houtW] at h
    simpa [Array.getD, hltS] using h
  rw [hget]

theorem chSampleU64With_congr_flush (H : WhirHashOracle) {c1 c2 : V7Challenger}
    (h : chFlushWith H c1 = chFlushWith H c2) :
    chSampleU64With H c1 = chSampleU64With H c2 := by
  unfold chSampleU64With; rw [h]

/-- A `Digest64` is all-non-canonical iff all 8 of its 64-bit limbs are `≥ Goldilocks.P64`
(`0xFFFFFFFF00000001`). Under uniform `BLAKE2b-512` outputs, this has probability `(2^{-32})^8 = 2^{-256}`. -/
def digestAllNonCanonical (d : Digest64) : Prop :=
  ∀ i < 8, Goldilocks.ofCanonical? (digestWord d i) = none

/-- Exact `BLAKE2b-512` challenger squeeze block for `(st, rnd, ctr)` under `.whirSqueeze`. -/
def whirSqueezeDigest (st : Digest64) (rnd ctr : UInt64) : Digest64 :=
  blake2bWhirOracle.hashBytes .whirSqueeze
    (pushU64LE (pushDigest64 (pushU64LE ByteArray.empty rnd) st) ctr)

/-- **Execution-scoped 64-rejection-sample exhaustion witness on `tape.b2Table`:**
There exists a handle `h` in `tape.b2Table` AND a challenger triple `(st, rnd, ctr)` such that:
1. `tape.b2Table h = whirSqueezeDigest st rnd ctr` (an actual `BLAKE2b-512` squeeze block!), AND
2. ALL 8 64-bit limbs of `tape.b2Table h` AND of all 7 consecutive squeeze blocks
   `whirSqueezeDigest st rnd (ctr + j)` (`j < 7`) are non-canonical (`≥ Goldilocks.P64`,
   i.e. 56 consecutive `BLAKE2b-512` output words `≥ 0xFFFFFFFF00000001`). -/
def ChStuckOnTape (tape : FsmTape) : Prop :=
  ∃ (h : Nat) (st : Digest64) (rnd ctr : UInt64),
    tape.b2Table h = whirSqueezeDigest st rnd ctr ∧
    digestAllNonCanonical (tape.b2Table h) ∧
    ∀ j < 7, digestAllNonCanonical (whirSqueezeDigest st rnd (ctr + j.toUInt64))

/-- `sub_ch_refill_raw`: squeezes one 8-word counter-mode block from a flushed `chBase`
(`pend = .empty`) into `chOutW[0..3]`, matching `chSqueezeBlockWith blake2bWhirOracle chBase`. -/
theorem sub_chRefillRaw_spec {pcs : SubPc} {fuel retSt : Nat} {chBase : V7Challenger} {s : FsmState}
    (hsub : PhaseSlice table pcs.chRefillRaw (emitSubChRefillRaw pcs))
    (hz1 : PhaseSlice table pcs.zeroB2From1 (emitZeroB2From1 pcs))
    (hpack : PhaseSlice table pcs.b2PackW16 (emitSubB2PackW16 pcs))
    (hz10 : pcs.zeroB2From10 = pcs.zeroB2From1 + 9)
    (hst : s.st = pcs.chRefillRaw)
    (hx2 : s.mem H4MemLayout.constExtX2 = constExtX2Val)
    (hnext : B2NextHOk s)
    (hch : ChMemInv chBase .empty s)
    (hra : (s.mem H4MemLayout.raL1).c0 = Goldilocks.ofNat retSt)
    (hret : retSt < Goldilocks.order)
    (hpcs : pcs.chRefillRaw + 32 < Goldilocks.order)
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true) :
    (∃ h : Nat, tape.b2Table h = whirSqueezeDigest chBase.state chBase.round chBase.squeezeCtr) ∧
    ∃ f' s', f' < fuel ∧ s.step < s'.step ∧ s'.st = retSt ∧
      ChMemInv (chSqueezeBlockWith blake2bWhirOracle chBase).1 .empty s' ∧
      B2NextHOk s' ∧
      MemKept s.mem s'.mem (fun a => ChUnchanged a ∧ a ≠ H4MemLayout.raL2) ∧
      runWhirVerFsmFuel table pubIo memSize tape f' s' = some true := by
  rcases hch with ⟨habs, hsqz, hp0, hrBd, hsBd, hstW, hrid, hctr, hpend⟩
  have hstep_lt : s.step < 2 ^ 24 := step_lt_2p24_of_accept hrun
  -- `b+0..6`: `b2BlkW[0] := chRoundId`, copy `chStateW[0..7]` → `b2BlkW[1..8]`
  obtain ⟨_, f1, hf1, hr1⟩ := elim_loadE_abs (by rw [hst]; ps_at hsub, 0) (gl_lt_order_of_le_65536 (by decide)) hrun
  obtain ⟨_, f2, hf2, hr2⟩ := elim_storeE_abs (by ps_at hsub, 1) (gl_lt_order_of_le_65536 (by decide)) hr1
  dsimp only at hr2
  obtain ⟨f3, hf3, hr3⟩ := elim_setA0 (by ps_at hsub, 2) hr2
  dsimp only at hr3
  obtain ⟨f4, s4, hf4, hstep4, hst4, hcpSt, hkept4, hr4⟩ :=
    elim_copyLoop4 (baseLoop := pcs.chRefillRaw + 3) (exitPc := pcs.chRefillRaw + 7)
      (src := H4MemLayout.chStateW) (dst := H4MemLayout.b2BlkW + 1) (n := 8)
      (by ps_at hsub, 3) (by ps_at hsub, 4) (by ps_at hsub, 5) (by ps_at hsub, 6)
      (by decide) (by decide) (by decide) (by decide)
      (fun i hi j hj => by unfold H4MemLayout.b2BlkW H4MemLayout.chStateW; omega)
      (by omega) rfl rfl hr3
  -- `b+7..10`: `b2BlkW[9] := chSqzCtr`, `zeroB2From10`, `b2PackW16`
  obtain ⟨_, f5, hf5, hr5⟩ := elim_loadE_abs (by rw [hst4]; ps_at hsub, 7) (gl_lt_order_of_le_65536 (by decide)) hr4
  obtain ⟨_, f6, hf6, hr6⟩ := elim_storeE_abs (by ps_at hsub, 8) (gl_lt_order_of_le_65536 (by decide)) hr5
  dsimp only at hr6
  obtain ⟨_, f7, hf7, hr7⟩ := elim_storeImm_abs (by ps_at hsub, 9) (gl_lt_order_of_le_65536 (by decide)) hr6
  dsimp only at hr7
  obtain ⟨f8, s8, hf8, hstep8, hst8, hz8, hkept8, hr8⟩ :=
    sub_zeroB2From1_at (off := 9) hz1 (by decide) (by dsimp only; exact hz10)
      (by dsimp only; rw [mw_eq]; rfl) (by omega) hr7
  set blk : Blake2b.Block :=
    ⟨chBase.round, chBase.state.w0, chBase.state.w1, chBase.state.w2, chBase.state.w3,
     chBase.state.w4, chBase.state.w5, chBase.state.w6, chBase.state.w7,
     chBase.squeezeCtr, 0, 0, 0, 0, 0, 0⟩
  have hblk : MemHasBlockW16 s8.mem H4MemLayout.b2BlkW blk := by
    intro i hi
    by_cases hi0 : i = 0
    · subst hi0
      rw [Nat.add_zero, hkept8 _ (by unfold H4MemLayout.b2BlkW; omega)]; dsimp only
      rw [mw_ne (by decide), mw_ne (by decide), hkept4 _ (by unfold H4MemLayout.b2BlkW; omega)]; dsimp only
      rw [mw_eq, hrid]
      change GoldilocksExt5.embed (Goldilocks.ofNat chBase.round.toNat) = ext5OfU64W chBase.round
      unfold ext5OfU64W GoldilocksExt5.embed
      rw [Nat.mod_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega)]; rfl
    · by_cases hi9 : i < 9
      · rw [hkept8 _ (by omega)]; dsimp only
        rw [mw_ne (by unfold H4MemLayout.b2BlkW H4MemLayout.raL2; omega),
          mw_ne (by omega),
          show H4MemLayout.b2BlkW + i = H4MemLayout.b2BlkW + 1 + (i - 1) by omega, hcpSt (i - 1) (by omega)]
        dsimp only
        rw [mw_ne (by unfold H4MemLayout.chStateW H4MemLayout.b2BlkW; omega), hstW (i - 1) (by omega)]
        have : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      · by_cases hi9e : i = 9
        · subst hi9e
          rw [hkept8 _ (by unfold H4MemLayout.b2BlkW; omega)]; dsimp only
          rw [mw_ne (by decide), mw_eq, hkept4 _ (by unfold H4MemLayout.chSqzCtr H4MemLayout.b2BlkW; omega)]; dsimp only
          rw [mw_ne (by decide), hctr]
          change GoldilocksExt5.embed (Goldilocks.ofNat chBase.squeezeCtr.toNat) = ext5OfU64W chBase.squeezeCtr
          unfold ext5OfU64W GoldilocksExt5.embed
          rw [Nat.mod_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega)]; rfl
        · rw [hz8 i (by omega) (by omega)]
          have : i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
          rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;>
            exact show GoldilocksExt5.zero = ext5OfU64W 0 by decide
  obtain ⟨_, f9, hf9, hr9⟩ := elim_storeImm_abs (by rw [hst8]; ps_at hsub, 10) (gl_lt_order_of_le_65536 (by decide)) hr8
  have hkeep8 : ∀ a, a ≠ H4MemLayout.raL2 →
      ¬(H4MemLayout.b2BlkW ≤ a ∧ a < H4MemLayout.b2BlkW + 16) → s8.mem a = s.mem a := fun a h1 h2 => by
    rw [hkept8 a (by omega)]; dsimp only
    rw [mw_ne h1, mw_ne (by intro h; subst h; exact h2 ⟨by omega, by omega⟩),
      hkept4 a (by omega)]; dsimp only
    rw [mw_ne (by intro h; subst h; exact h2 ⟨by omega, by omega⟩)]
  obtain ⟨h0, f10, s10, hf10, hstep10, hst10, h0_lt, hhcur10, hnext10, hpk10, hkept10, hr10⟩ :=
    sub_b2PackW16_spec (blk := blk) hpack rfl
      (by dsimp only; rw [mw_ne (by decide), hkeep8 _ (by decide) (by unfold H4MemLayout.constExtX2 H4MemLayout.b2BlkW; omega), hx2])
      (b2NextHOk_preserved hnext (by dsimp only at hstep4 hstep8 ⊢; omega)
        (by dsimp only; rw [mw_ne (by decide), hkeep8 _ (by decide) (by unfold H4MemLayout.b2NextH H4MemLayout.b2BlkW; omega)]))
      (fun i hi => by dsimp only; rw [mw_ne (by unfold H4MemLayout.b2BlkW H4MemLayout.raL2; omega), hblk i hi])
      (by dsimp only; rw [mw_eq]; rfl) (by omega) hr9
  -- `b+11..16`: `b2Call(tLo=80, domId=2, f0=1, isFirst=1)`
  obtain ⟨f11, hf11, hr11⟩ := elim_setA0 (by rw [hst10]; ps_at hsub, 11) hr10
  obtain ⟨f12, hf12, hr12⟩ := elim_movA1 (by ps_at hsub, 12) hr11
  dsimp only at hr12
  obtain ⟨f13, hf13, hr13⟩ := elim_setA0 (by ps_at hsub, 13) hr12
  dsimp only at hr13
  obtain ⟨f14, hf14, hr14⟩ := elim_setE0 (by ps_at hsub, 14) hr13
  dsimp only at hr14
  obtain ⟨_, f15, hf15, hr15⟩ := elim_loadA0_abs (by ps_at hsub, 15) (gl_lt_order_of_le_65536 (by decide)) hr14
  dsimp only at hr15
  obtain ⟨_, _, hb2, f16, hf16, hr16⟩ := elim_b2Call (by ps_at hsub, 16) (by decide) (by decide) hr15
  dsimp only at hb2 hr16
  rw [hhcur10] at hb2; dsimp only [GoldilocksExt5.embed] at hb2
  rw [gl_toNat_ofNat_lt (by unfold Goldilocks.order; omega), hpk10,
    gl_toNat_ofNat_lt (by decide), gl_toNat_ofNat_lt (by decide)] at hb2
  simp only [beq_self_eq_true, ↓reduceIte] at hb2
  set dOut : Digest64 :=
    blake2bWhirOracle.hashBytes .whirSqueeze
      (pushU64LE (pushDigest64 (pushU64LE ByteArray.empty chBase.round) chBase.state) chBase.squeezeCtr)
  have hdOut : tape.b2Table h0 = dOut := by
    rw [hb2, show (80 : Nat).toUInt64 = 80 from rfl]
    dsimp only [dOut, blake2bWhirOracle]
    exact chSqueeze_hash_eq chBase.round chBase.state chBase.squeezeCtr
  -- `b+17..25`: loop `p = 0..3` reading `b2ReadOut` into `chOutW[p]`
  obtain ⟨f17, hf17, hr17⟩ := elim_setA0 (by ps_at hsub, 17) hr16
  dsimp only at hr17
  have houtLoop : ∀ (rem : Nat) (hrem : rem ≤ 4) (hpos : rem > 0) {f : Nat} {st0 : FsmState},
      st0.st = pcs.chRefillRaw + 18 →
      st0.a0 = Goldilocks.ofNat (4 - rem) →
      (st0.mem H4MemLayout.b2HCur).c0 = Goldilocks.ofNat h0 →
      runWhirVerFsmFuel table pubIo memSize tape f st0 = some true →
      ∃ f' s', f' < f ∧ st0.step < s'.step ∧ s'.st = pcs.chRefillRaw + 26 ∧
        (∀ p, 4 - rem ≤ p → p < 4 → s'.mem (H4MemLayout.chOutW + p) =
          ⟨(digest64LaneLimbs dOut p).1, (digest64LaneLimbs dOut p).2.1,
           (digest64LaneLimbs dOut p).2.2.1, (digest64LaneLimbs dOut p).2.2.2,
           Goldilocks.zero⟩) ∧
        MemKept st0.mem s'.mem (fun a => ¬(H4MemLayout.chOutW + (4 - rem) ≤ a ∧ a < H4MemLayout.chOutW + 4)) ∧
        runWhirVerFsmFuel table pubIo memSize tape f' s' = some true := by
    intro rem
    induction rem with
    | zero => intro _ hpos; omega
    | succ r ih =>
      intro hrle _ f st0 hst0 ha0' hh0' hr
      set p0 : Nat := 4 - (r + 1)
      have ha0_n : st0.a0.toNat = p0 := by rw [ha0', gl_toNat_ofNat_lt (by unfold Goldilocks.order; omega)]
      obtain ⟨fa, hfa, hra'⟩ := elim_movJ (by rw [hst0]; ps_at hsub, 18) hr
      obtain ⟨_, fb, hfb, hrb⟩ := elim_loadA0_abs (by ps_at hsub, 19) (gl_lt_order_of_le_65536 (by decide)) hra'
      dsimp only at hrb
      obtain ⟨_, fc, hfc, hrc⟩ := elim_b2ReadOut (by ps_at hsub, 20) hrb
      dsimp only at hrc
      rw [hh0', gl_toNat_ofNat_lt (by unfold Goldilocks.order; omega), hdOut, ha0_n] at hrc
      obtain ⟨fd, hfd, hrd⟩ := elim_copyReg (by ps_at hsub, 21) (by ps_at hsub, 22) (Or.inr (Or.inl rfl)) hrc
      rw [fsmRegSel_j] at hrd; dsimp only at hrd
      obtain ⟨_, fe, hfe, hre⟩ := elim_storeE_idx (by ps_at hsub, 23)
        (by dsimp only; rw [ha0_n]; unfold H4MemLayout.chOutW Goldilocks.order; omega) hrd
      dsimp only at hre
      obtain ⟨ff, hff, hrf⟩ := elim_addA0 (by ps_at hsub, 24) hre
      dsimp only at hrf
      rw [ha0_n] at hrf
      cases r with
      | zero =>
        obtain ⟨fg, hfg, hrg⟩ := elim_brEq_taken (by ps_at hsub, 25) (by omega)
          (by dsimp only; rw [ha0', gl_ofNat_add, show p0 + 1 = 4 by omega]) hrf
        dsimp only at hrg
        refine ⟨fg, _, by omega, ?_, rfl, ?_, ?_, hrg⟩
        · dsimp only; omega
        · intro p hp1 hp2
          have hpeq : p = p0 := by omega
          subst hpeq; dsimp only; rw [mw_eq]
        · intro a ha; dsimp only; rw [mw_ne (by omega)]
      | succ r' =>
        obtain ⟨fg, hfg, hrg⟩ := elim_brEq_notTaken (by ps_at hsub, 25) (by omega)
          (by dsimp only; rw [ha0', gl_ofNat_add]
              exact gl_ofNat_ne_of_ne (by unfold Goldilocks.order; omega) (by decide) (by omega)) hrf
        dsimp only at hrg
        obtain ⟨fF, sF, hfF, hstepF, hstF, houtF, hkeptF, hrF⟩ :=
          ih (by omega) (by omega) rfl
            (by dsimp only; rw [ha0', gl_ofNat_add, show p0 + 1 = 4 - (r' + 1) by omega])
            (by dsimp only; rw [mw_ne (by unfold H4MemLayout.b2HCur H4MemLayout.chOutW; omega), hh0']) hrg
        refine ⟨fF, sF, by omega, by dsimp only at hstepF; omega, hstF, ?_, ?_, hrF⟩
        · intro p hp1 hp2
          by_cases hpeq : p = p0
          · rw [hpeq, hkeptF _ (by omega)]; dsimp only; rw [mw_eq]
          · exact houtF p (by omega) hp2
        · intro a ha; rw [hkeptF a (by omega)]; dsimp only; rw [mw_ne (by omega)]
  obtain ⟨f18, s18, hf18, hstep18, hst18, hout18, hkept18, hr18⟩ :=
    houtLoop 4 (le_refl _) (by decide) rfl rfl (by dsimp only; rw [hhcur10]; rfl) hr17
  -- `b+26..31`: `chSqzCtr += 1`, `chOutPos := 0`, `chOutHalf := 0`, return via `raL1`
  obtain ⟨_, f19, hf19, hr19⟩ := elim_incMem (by rw [hst18]; ps_at hsub, 26)
    (by rw [hst18]; ps_at hsub, 27) (gl_lt_order_of_le_65536 (by decide)) hr18
  obtain ⟨_, f20, hf20, hr20⟩ := elim_storeImm_abs (by ps_at hsub, 28) (gl_lt_order_of_le_65536 (by decide)) hr19
  dsimp only at hr20
  obtain ⟨_, f21, hf21, hr21⟩ := elim_storeImm_abs (by ps_at hsub, 29) (gl_lt_order_of_le_65536 (by decide)) hr20
  dsimp only at hr21
  obtain ⟨_, f22, hf22, hr22⟩ := elim_ret (by ps_at hsub, 30) (by ps_at hsub, 31)
    (gl_lt_order_of_le_65536 (by decide)) hr21
  dsimp only at hr22
  have hkeep18 : ∀ a, a ≠ H4MemLayout.b2HCur → a ≠ H4MemLayout.b2NextH → a ≠ H4MemLayout.raL2 →
      ¬(H4MemLayout.b2BlkW ≤ a ∧ a < H4MemLayout.b2BlkW + 16) →
      ¬(H4MemLayout.chOutW ≤ a ∧ a < H4MemLayout.chOutW + 4) → s18.mem a = s.mem a := by
    intro a h1 h2 h3 h4 h5
    rw [hkept18 a (by omega)]; dsimp only; rw [hkept10 a ⟨h1, h2⟩]; dsimp only
    rw [mw_ne h3, hkeep8 a h3 h4]
  have hsqzEq : (chSqueezeBlockWith blake2bWhirOracle chBase).1 =
      { chBase with squeezeCtr := chBase.squeezeCtr + 1, outWords := digest64Words dOut, outPos := 0 } :=
    congrArg Prod.fst (chSqueezeBlockWith_of_empty blake2bWhirOracle chBase hp0 hsqz)
  have hctrInc : (chBase.squeezeCtr + 1).toNat = chBase.squeezeCtr.toNat + 1 := by
    rw [UInt64.toNat_add]; change (chBase.squeezeCtr.toNat + 1) % 2 ^ 64 = _; exact Nat.mod_eq_of_lt (by omega)
  rw [hsqzEq]
  refine ⟨⟨h0, hdOut⟩, f22, _, by omega, ?_, ?_, ?_, ?_, ?_, hr22⟩
  · dsimp only at hstep4 hstep8 hstep10 hstep18 ⊢; omega
  · dsimp only
    rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide),
      hkeep18 _ (by decide) (by decide) (by decide) (by unfold H4MemLayout.raL1 H4MemLayout.b2BlkW; omega)
        (by unfold H4MemLayout.raL1 H4MemLayout.chOutW; omega),
      hra, gl_toNat_ofNat_lt hret]
  · refine ⟨habs, hsqz, hp0, by dsimp only at hstep4 hstep8 hstep10 hstep18 ⊢; omega,
      by dsimp only at hstep4 hstep8 hstep10 hstep18 ⊢; omega, ?_, ?_, ?_, ?_, ?_⟩
    · intro i hi
      dsimp only
      rw [mw_ne (by unfold H4MemLayout.chStateW H4MemLayout.chOutHalf; omega),
        mw_ne (by unfold H4MemLayout.chStateW H4MemLayout.chOutPos; omega),
        mw_ne (by unfold H4MemLayout.chStateW H4MemLayout.chSqzCtr; omega),
        hkeep18 _ (by unfold H4MemLayout.chStateW H4MemLayout.b2HCur; omega)
          (by unfold H4MemLayout.chStateW H4MemLayout.b2NextH; omega)
          (by unfold H4MemLayout.chStateW H4MemLayout.raL2; omega)
          (by unfold H4MemLayout.chStateW H4MemLayout.b2BlkW; omega)
          (by unfold H4MemLayout.chStateW H4MemLayout.chOutW; omega),
        hstW i hi]
    · dsimp only
      rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide),
        hkeep18 _ (by decide) (by decide) (by decide) (by unfold H4MemLayout.chRoundId H4MemLayout.b2BlkW; omega)
          (by unfold H4MemLayout.chRoundId H4MemLayout.chOutW; omega), hrid]
    · dsimp only
      rw [mw_ne (by decide), mw_ne (by decide), mw_eq,
        hkeep18 _ (by decide) (by decide) (by decide) (by unfold H4MemLayout.chSqzCtr H4MemLayout.b2BlkW; omega)
          (by unfold H4MemLayout.chSqzCtr H4MemLayout.chOutW; omega), hctr]
      dsimp only [GoldilocksExt5.embed]
      rw [show Goldilocks.one = Goldilocks.ofNat 1 from rfl, gl_ofNat_add, hctrInc]
    · dsimp only
      rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide),
        hkeep18 _ (by decide) (by decide) (by decide) (by unfold H4MemLayout.chPendCnt H4MemLayout.b2BlkW; omega)
          (by unfold H4MemLayout.chPendCnt H4MemLayout.chOutW; omega), hpend.1]
    · exact Or.inr ⟨dOut, 0, 0, rfl, by decide, by decide, fun h => by omega, rfl,
        by dsimp only; rw [mw_ne (by decide), mw_eq]; rfl,
        by dsimp only; rw [mw_eq]; rfl,
        fun p hp => by
          dsimp only
          rw [mw_ne (by unfold H4MemLayout.chOutW H4MemLayout.chOutHalf; omega),
            mw_ne (by unfold H4MemLayout.chOutW H4MemLayout.chOutPos; omega),
            mw_ne (by unfold H4MemLayout.chOutW H4MemLayout.chSqzCtr; omega),
            hout18 p (by omega) hp]⟩
  · exact b2NextHOk_preserved hnext10 (by dsimp only at hstep18 ⊢; omega)
      (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide),
            hkept18 _ (by unfold H4MemLayout.b2NextH H4MemLayout.chOutW; omega)])
  · intro a ha
    dsimp only
    rw [mw_ne ha.1.2.2.2.2.2.2.1, mw_ne ha.1.2.2.2.2.1, mw_ne ha.1.2.2.2.1,
      hkeep18 a ha.1.1.2.2.2.2.2.2.2.1 ha.1.1.1 ha.2 ha.1.1.2.2.2.2.2.2.2.2.2 ha.1.2.2.2.2.2.2.2.2.2.2.1]

/-! ## 4. Sampling Subroutines (`chSampU64` and `chSampExt5`) -/

/-- Lane-limbs helper: `digest64LaneLimbs d p` encodes `(digestWord d p, digestWord d (p + 4))`. -/
theorem digest64LaneLimbs_eq (d : Digest64) {p : Nat} (hp : p < 4) :
    digest64LaneLimbs d p =
      (Goldilocks.ofNat ((digestWord d p).toNat % 2 ^ 32),
       Goldilocks.ofNat ((digestWord d p).toNat / 2 ^ 32),
       Goldilocks.ofNat ((digestWord d (p + 4)).toNat % 2 ^ 32),
       Goldilocks.ofNat ((digestWord d (p + 4)).toNat / 2 ^ 32)) := by
  unfold digest64LaneLimbs
  rcases (show p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 by omega) with rfl | rfl | rfl | rfl <;> rfl

/-- Shared draw-one-`UInt64` engine (`chk_pos; chk_half; flip; refill; pop`) used identically
by `sub_chSampU64` (`baseOff = 3`) and `sub_chSampExt5` (`baseOff = 8`)! -/
private theorem elim_chDrawU64 {pcs : SubPc} {basePc fuel : Nat}
    {ch : V7Challenger} {s : FsmState}
    (h0 : table[basePc]? = some (PhaseEntry.ofNat opMLoadA0 H4MemLayout.chOutPos 0 0 (basePc + 1)))
    (h1 : table[basePc + 1]? = some (PhaseEntry.ofNat opMBrEq 0 4 (basePc + 2) (basePc + 7)))
    (h2 : table[basePc + 2]? = some (PhaseEntry.ofNat opMLoadA0 H4MemLayout.chOutHalf 0 0 (basePc + 3)))
    (h3 : table[basePc + 3]? = some (PhaseEntry.ofNat opMBrEq 0 1 (basePc + 6) (basePc + 4)))
    (h4 : table[basePc + 4]? = some (PhaseEntry.ofNat opMStoreImm H4MemLayout.chOutHalf 0 1 (basePc + 5)))
    (h5 : table[basePc + 5]? = some (PhaseEntry.ofNat opMStoreImm H4MemLayout.chOutPos 0 0 (basePc + 7)))
    (h6 : table[basePc + 6]? = some (PhaseEntry.ofNat opMStoreImm H4MemLayout.raL1 0 (basePc + 7) pcs.chRefillRaw))
    (h7 : table[basePc + 7]? = some (PhaseEntry.ofNat opMLoadA0 H4MemLayout.chOutPos 0 0 (basePc + 8)))
    (h8 : table[basePc + 8]? = some (PhaseEntry.ofNat opMLoadE H4MemLayout.chOutW 1 0 (basePc + 9)))
    (h9 : table[basePc + 9]? = some (PhaseEntry.ofNat opChStoreA0 H4MemLayout.chOutPos 0 1 (basePc + 10)))
    (h10 : table[basePc + 10]? = some (PhaseEntry.ofNat opMLoadA0 H4MemLayout.chOutHalf 0 0 (basePc + 11)))
    (h11 : table[basePc + 11]? = some (PhaseEntry.ofNat opMBrEq 0 0 (basePc + 14) (basePc + 12)))
    (h12 : table[basePc + 12]? = some (PhaseEntry.ofNat opChERotate 0 0 0 (basePc + 13)))
    (h13 : table[basePc + 13]? = some (PhaseEntry.ofNat opChERotate 0 0 0 (basePc + 14)))
    (href : PhaseSlice table pcs.chRefillRaw (emitSubChRefillRaw pcs))
    (hz1 : PhaseSlice table pcs.zeroB2From1 (emitZeroB2From1 pcs))
    (hpack : PhaseSlice table pcs.b2PackW16 (emitSubB2PackW16 pcs))
    (hz10 : pcs.zeroB2From10 = pcs.zeroB2From1 + 9)
    (hst : s.st = basePc)
    (hx2 : s.mem H4MemLayout.constExtX2 = constExtX2Val)
    (hnext : B2NextHOk s)
    (hch : ChMemInv ch .empty s)
    (hbase : basePc + 15 < Goldilocks.order)
    (hpcsRef : pcs.chRefillRaw + 32 < Goldilocks.order)
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true) :
    ∃ (ch' : V7Challenger) (w : UInt64) (f' : Nat) (s' : FsmState),
      chSampleU64With blake2bWhirOracle ch = (ch', w) ∧
      (ch.outWords.size ≤ ch.outPos →
        ∃ h : Nat, tape.b2Table h = whirSqueezeDigest ch.state ch.round ch.squeezeCtr) ∧
      f' < fuel ∧ s.step < s'.step ∧ s'.st = basePc + 14 ∧
      s'.e.c0 = Goldilocks.ofNat (w.toNat % 2 ^ 32) ∧
      s'.e.c1 = Goldilocks.ofNat (w.toNat / 2 ^ 32) ∧
      ChMemInv ch' .empty s' ∧
      B2NextHOk s' ∧
      MemKept s.mem s'.mem (fun a => ChUnchanged a ∧ a ≠ H4MemLayout.raL1 ∧ a ≠ H4MemLayout.raL2) ∧
      runWhirVerFsmFuel table pubIo memSize tape f' s' = some true := by
  -- Shared pop tail starting at `basePc + 7` once `half < 2, pos < 4, ch0.outPos = 4 * half + pos`:
  have hpop : ∀ {dOut : Digest64} {half pos fP : Nat} {ch0 : V7Challenger} {sP : FsmState},
      sP.st = basePc + 7 →
      s.step < sP.step →
      half < 2 → pos < 4 →
      ch0.absorbDomain = .whirAbsorb → ch0.squeezeDomain = .whirSqueeze →
      ch0.pending = ByteArray.empty →
      ch0.round.toNat + (2 ^ 24 - sP.step) < 2 ^ 32 →
      ch0.squeezeCtr.toNat + (2 ^ 24 - sP.step) < 2 ^ 32 →
      ch0.outWords = digest64Words dOut →
      ch0.outPos = 4 * half + pos →
      MemHasDigestW8 sP.mem H4MemLayout.chStateW ch0.state →
      sP.mem H4MemLayout.chRoundId = GoldilocksExt5.embed (Goldilocks.ofNat ch0.round.toNat) →
      sP.mem H4MemLayout.chSqzCtr = GoldilocksExt5.embed (Goldilocks.ofNat ch0.squeezeCtr.toNat) →
      (sP.mem H4MemLayout.chPendCnt).c0 = Goldilocks.ofNat 0 →
      (sP.mem H4MemLayout.chOutPos).c0 = Goldilocks.ofNat pos →
      (sP.mem H4MemLayout.chOutHalf).c0 = Goldilocks.ofNat half →
      (∀ p < 4, sP.mem (H4MemLayout.chOutW + p) =
        ⟨(digest64LaneLimbs dOut p).1, (digest64LaneLimbs dOut p).2.1,
         (digest64LaneLimbs dOut p).2.2.1, (digest64LaneLimbs dOut p).2.2.2,
         Goldilocks.zero⟩) →
      B2NextHOk sP →
      MemKept s.mem sP.mem (fun a => ChUnchanged a ∧ a ≠ H4MemLayout.raL1 ∧ a ≠ H4MemLayout.raL2) →
      runWhirVerFsmFuel table pubIo memSize tape fP sP = some true →
      let w := digestWord dOut (4 * half + pos)
      let ch' := { ch0 with outPos := 4 * half + pos + 1 }
      ∃ f' s', f' < fP ∧ s.step < s'.step ∧ s'.st = basePc + 14 ∧
        s'.e.c0 = Goldilocks.ofNat (w.toNat % 2 ^ 32) ∧
        s'.e.c1 = Goldilocks.ofNat (w.toNat / 2 ^ 32) ∧
        ChMemInv ch' .empty s' ∧
        B2NextHOk s' ∧
        MemKept s.mem s'.mem (fun a => ChUnchanged a ∧ a ≠ H4MemLayout.raL1 ∧ a ≠ H4MemLayout.raL2) ∧
        runWhirVerFsmFuel table pubIo memSize tape f' s' = some true := by
    intro dOut half pos fP ch0 sP hstP hstepP hhLt hpLt habs hsqz hp0 hrBd hsBd houtW houtP
      hstW hrid hctr hpcnt hpos hhalf hbuf hnextP hkeptP hrP
    obtain ⟨_, f7, hf7, hr7⟩ := elim_loadA0_abs (by rw [hstP]; exact h7) (gl_lt_order_of_le_65536 (by decide)) hrP
    have hpos_n : (sP.mem H4MemLayout.chOutPos).c0.toNat = pos := by
      rw [hpos, gl_toNat_ofNat_lt (by unfold Goldilocks.order; omega)]
    obtain ⟨_, f8, hf8, hr8⟩ := elim_loadE_idx h8 (by dsimp only; rw [hpos_n]; unfold H4MemLayout.chOutW Goldilocks.order; omega) hr7
    dsimp only at hr8
    obtain ⟨_, f9, hf9, hr9⟩ := elim_storeA0_abs h9 (gl_lt_order_of_le_65536 (by decide)) hr8
    dsimp only at hr9
    obtain ⟨_, f10, hf10, hr10⟩ := elim_loadA0_abs h10 (gl_lt_order_of_le_65536 (by decide)) hr9
    dsimp only at hr10
    rw [hpos_n, hbuf pos hpLt, digest64LaneLimbs_eq dOut hpLt] at hr10
    have hhalf10 : (memWrite sP.mem H4MemLayout.chOutPos
        (GoldilocksExt5.embed ((sP.mem H4MemLayout.chOutPos).c0.add (Goldilocks.ofNat 1)))
        H4MemLayout.chOutHalf).c0 = Goldilocks.ofNat half := by
      rw [mw_ne (by decide), hhalf]
    have hmkInv : ∀ {step' : Nat} {sEnd : FsmState},
        sP.step < step' → sEnd.step = step' →
        sEnd.mem = memWrite sP.mem H4MemLayout.chOutPos
          (GoldilocksExt5.embed ((sP.mem H4MemLayout.chOutPos).c0.add (Goldilocks.ofNat 1))) →
        ChMemInv { ch0 with outPos := 4 * half + pos + 1 } .empty sEnd ∧ B2NextHOk sEnd ∧
        MemKept s.mem sEnd.mem (fun a => ChUnchanged a ∧ a ≠ H4MemLayout.raL1 ∧ a ≠ H4MemLayout.raL2) := by
      intro step' sEnd hstLt hsStep hsMem
      refine ⟨⟨habs, hsqz, hp0, by dsimp only; rw [hsStep]; omega, by dsimp only; rw [hsStep]; omega,
        fun i hi => by rw [hsMem, mw_ne (by unfold H4MemLayout.chStateW H4MemLayout.chOutPos; omega), hstW i hi],
        by rw [hsMem, mw_ne (by decide), hrid],
        by rw [hsMem, mw_ne (by decide), hctr],
        by rw [hsMem, mw_ne (by decide), hpcnt], ?_⟩,
        b2NextHOk_preserved hnextP (by rw [hsStep]; omega) (by rw [hsMem, mw_ne (by decide)]),
        fun a ha => by rw [hsMem, mw_ne ha.1.2.2.2.2.1, hkeptP a ha]⟩
      by_cases hdone : half = 1 ∧ pos = 3
      · rcases hdone with ⟨rfl, rfl⟩
        exact Or.inl ⟨by dsimp only; rw [houtW]; simp [digest64Words],
          by rw [hsMem, mw_eq]; dsimp only [GoldilocksExt5.embed]; rw [hpos, gl_ofNat_add],
          by rw [hsMem, mw_ne (by decide), hhalf]⟩
      · exact Or.inr ⟨dOut, half, pos + 1, houtW, hhLt, by omega, fun _ => by omega, by dsimp only; omega,
          by rw [hsMem, mw_eq]; dsimp only [GoldilocksExt5.embed]; rw [hpos, gl_ofNat_add],
          by rw [hsMem, mw_ne (by decide), hhalf],
          fun p hp => by rw [hsMem, mw_ne (by unfold H4MemLayout.chOutW H4MemLayout.chOutPos; omega), hbuf p hp]⟩
    rcases (show half = 0 ∨ half = 1 by omega) with rfl | rfl
    · obtain ⟨f11, hf11, hr11⟩ := elim_brEq_taken h11 (by omega) (by dsimp only; exact hhalf10) hr10
      dsimp only at hr11
      let sEnd : FsmState := { sP with
        step := sP.step + 1 + 1 + 1 + 1 + 1, st := basePc + 14,
        a0 := (memWrite sP.mem H4MemLayout.chOutPos
          (GoldilocksExt5.embed ((sP.mem H4MemLayout.chOutPos).c0.add (Goldilocks.ofNat 1)))
          H4MemLayout.chOutHalf).c0,
        e := ⟨Goldilocks.ofNat ((digestWord dOut pos).toNat % 2 ^ 32),
              Goldilocks.ofNat ((digestWord dOut pos).toNat / 2 ^ 32),
              Goldilocks.ofNat ((digestWord dOut (pos + 4)).toNat % 2 ^ 32),
              Goldilocks.ofNat ((digestWord dOut (pos + 4)).toNat / 2 ^ 32),
              Goldilocks.zero⟩,
        mem := memWrite sP.mem H4MemLayout.chOutPos
          (GoldilocksExt5.embed ((sP.mem H4MemLayout.chOutPos).c0.add (Goldilocks.ofNat 1))) }
      obtain ⟨hinv', hnext', hkept'⟩ := hmkInv (sEnd := sEnd) (by dsimp only [sEnd]; omega) rfl rfl
      refine ⟨f11, sEnd, by omega, by dsimp only [sEnd]; omega, rfl,
        by dsimp only [sEnd]; rw [Nat.mul_zero, Nat.zero_add],
        by dsimp only [sEnd]; rw [Nat.mul_zero, Nat.zero_add], hinv', hnext', hkept', hr11⟩
    · obtain ⟨f11, hf11, hr11⟩ := elim_brEq_notTaken h11 (by omega)
        (by dsimp only; rw [hhalf10]; exact gl_ofNat_ne_of_ne (by decide) (by decide) (by decide)) hr10
      dsimp only at hr11
      obtain ⟨f12, hf12, hr12⟩ := elim_eRotate h12 hr11
      dsimp only at hr12
      obtain ⟨f13, hf13, hr13⟩ := elim_eRotate h13 hr12
      dsimp only at hr13
      let sEnd : FsmState := { sP with
        step := sP.step + 1 + 1 + 1 + 1 + 1 + 1 + 1, st := basePc + 14,
        a0 := Goldilocks.ofNat ((digestWord dOut pos).toNat / 2 ^ 32),
        e := ⟨Goldilocks.ofNat ((digestWord dOut (pos + 4)).toNat % 2 ^ 32),
              Goldilocks.ofNat ((digestWord dOut (pos + 4)).toNat / 2 ^ 32),
              Goldilocks.zero,
              (memWrite sP.mem H4MemLayout.chOutPos
                (GoldilocksExt5.embed ((sP.mem H4MemLayout.chOutPos).c0.add (Goldilocks.ofNat 1)))
                H4MemLayout.chOutHalf).c0,
              Goldilocks.ofNat ((digestWord dOut pos).toNat % 2 ^ 32)⟩,
        mem := memWrite sP.mem H4MemLayout.chOutPos
          (GoldilocksExt5.embed ((sP.mem H4MemLayout.chOutPos).c0.add (Goldilocks.ofNat 1))) }
      obtain ⟨hinv', hnext', hkept'⟩ := hmkInv (sEnd := sEnd) (by dsimp only [sEnd]; omega) rfl rfl
      refine ⟨f13, sEnd, by omega, by dsimp only [sEnd]; omega, rfl, ?_, ?_, hinv', hnext', hkept', hr13⟩
      · dsimp only [sEnd]; rw [show 4 * 1 + pos = pos + 4 by omega]
      · dsimp only [sEnd]; rw [show 4 * 1 + pos = pos + 4 by omega]
  -- Entry dispatch (`basePc + 0 .. 6`):
  rcases hch with ⟨habs, hsqz, hp0, hrBd, hsBd, hstW, hrid, hctr, ⟨hpcnt, hout⟩⟩
  obtain ⟨_, f1, hf1, hr1⟩ := elim_loadA0_abs (by rw [hst]; exact h0) (gl_lt_order_of_le_65536 (by decide)) hrun
  rcases hout with ⟨hge, hpos4, hhalf1⟩ | ⟨dOut, half, pos, houtW, hhLt, hpLe, hhalf1_lt, houtP, hpos, hhalf, hbuf⟩
  · -- Empty buffer → refill via `chRefillRaw`!
    obtain ⟨f2, hf2, hr2⟩ := elim_brEq_taken h1 (by omega) (by dsimp only; exact hpos4) hr1
    dsimp only at hr2
    obtain ⟨_, f3, hf3, hr3⟩ := elim_loadA0_abs h2 (gl_lt_order_of_le_65536 (by decide)) hr2
    dsimp only at hr3
    obtain ⟨f4, hf4, hr4⟩ := elim_brEq_taken h3 (by omega) (by dsimp only; exact hhalf1) hr3
    dsimp only at hr4
    obtain ⟨_, f5, hf5, hr5⟩ := elim_storeImm_abs h6 (gl_lt_order_of_le_65536 (by decide)) hr4
    dsimp only at hr5
    obtain ⟨hb2Ref, f6, s6, hf6, hstep6, hst6, hch6, hnext6, hkept6, hr6⟩ :=
      sub_chRefillRaw_spec href hz1 hpack hz10 rfl
        (by dsimp only; rw [mw_ne (by decide), hx2])
        (b2NextHOk_preserved hnext (by dsimp only; omega) (by dsimp only; rw [mw_ne (by decide)]))
        (chMemInv_mem_congr ⟨habs, hsqz, hp0, hrBd, hsBd, hstW, hrid, hctr, ⟨hpcnt, Or.inl ⟨hge, hpos4, hhalf1⟩⟩⟩
          (by dsimp only; omega) (fun a ha => by dsimp only; rw [mw_ne (by intro h; subst h; exact ha (chUnchanged_lt_378 (by decide)))]))
        (by dsimp only; rw [mw_eq]; rfl) (by omega) hpcsRef hr5
    have hsqzDef := chSqueezeBlockWith_of_empty blake2bWhirOracle ch hp0 hsqz
    have hsampDef := chSampleU64With_of_empty_refill blake2bWhirOracle ch hp0 hsqz hge
    rw [congrArg Prod.fst hsqzDef] at hch6
    generalize blake2bWhirOracle.hashBytes .whirSqueeze
      (pushU64LE (pushDigest64 (pushU64LE ByteArray.empty ch.round) ch.state) ch.squeezeCtr) = dOut at hch6 hsampDef
    rcases hch6 with ⟨habs6, hsqz6, hp06, hrBd6, hsBd6, hstW6, hrid6, hctr6, ⟨hpcnt6, hout6⟩⟩
    rcases hout6 with ⟨hge6, _, _⟩ | ⟨dOut6, half6, pos6, houtW6, hhLt6, hpLe6, h16, houtP6, hpos6, hhalf6, hbuf6⟩
    · exfalso; dsimp only at hge6; simp [digest64Words] at hge6
    · have hhalf0 : half6 = 0 := by dsimp only at houtP6; omega
      have hpos0 : pos6 = 0 := by dsimp only at houtP6; omega
      subst hhalf0; subst hpos0
      have hdEq : dOut6 = dOut := by
        apply digest64_ext_words
        intro i hi
        have h := congrArg (fun a => a.getD i 0) houtW6
        dsimp only at h
        rw [digest64Words_getD_eq dOut hi, digest64Words_getD_eq dOut6 hi] at h
        exact h.symm
      subst hdEq
      obtain ⟨f', s', hf', hstep', hst', hc0', hc1', hch', hnext', hkept', hr'⟩ :=
        hpop hst6 (by dsimp only at hstep6; omega) (by decide) (by decide)
          habs6 hsqz6 hp06 hrBd6 hsBd6 rfl rfl hstW6 hrid6 hctr6 hpcnt6 hpos6 hhalf6 hbuf6 hnext6
          (fun a ha => by rw [hkept6 a ⟨ha.1, ha.2.2⟩]; dsimp only; rw [mw_ne ha.2.1]) hr6
      exact ⟨_, _, f', s', hsampDef, fun _ => hb2Ref, by omega, hstep', hst', hc0', hc1', hch', hnext', hkept', hr'⟩
  · -- Non-empty buffer (`ch.outPos = 4 * half + pos < 8`):
    have hnotGe : ¬(ch.outWords.size ≤ ch.outPos) := by
      rw [houtW, houtP]; simp [digest64Words]; omega
    have hsampEq : chSampleU64With blake2bWhirOracle ch =
        ({ ch with outPos := 4 * half + pos + 1 }, digestWord dOut (4 * half + pos)) := by
      have h := chSampleU64With_of_buffered blake2bWhirOracle ch dOut hp0 houtW (by omega)
      rwa [houtP] at h
    by_cases hpos4 : pos = 4
    · subst hpos4
      have hhalf0 : half = 0 := by omega
      subst hhalf0
      obtain ⟨f2, hf2, hr2⟩ := elim_brEq_taken h1 (by omega) (by dsimp only; exact hpos) hr1
      dsimp only at hr2
      obtain ⟨_, f3, hf3, hr3⟩ := elim_loadA0_abs h2 (gl_lt_order_of_le_65536 (by decide)) hr2
      dsimp only at hr3
      obtain ⟨f4, hf4, hr4⟩ := elim_brEq_notTaken h3 (by omega)
        (by dsimp only; rw [hhalf]; exact gl_ofNat_ne_of_ne (by decide) (by decide) (by decide)) hr3
      dsimp only at hr4
      obtain ⟨_, f5, hf5, hr5⟩ := elim_storeImm_abs h4 (gl_lt_order_of_le_65536 (by decide)) hr4
      dsimp only at hr5
      obtain ⟨_, f6, hf6, hr6⟩ := elim_storeImm_abs h5 (gl_lt_order_of_le_65536 (by decide)) hr5
      dsimp only at hr6
      obtain ⟨f', s', hf', hstep', hst', hc0', hc1', hch', hnext', hkept', hr'⟩ :=
        hpop (dOut := dOut) (half := 1) (pos := 0) (ch0 := ch) rfl (by dsimp only; omega)
          (by decide) (by decide) habs hsqz hp0 (by dsimp only; omega) (by dsimp only; omega)
          houtW (by omega)
          (fun i hi => by dsimp only; rw [mw_ne (by unfold H4MemLayout.chStateW H4MemLayout.chOutPos; omega),
            mw_ne (by unfold H4MemLayout.chStateW H4MemLayout.chOutHalf; omega), hstW i hi])
          (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), hrid])
          (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), hctr])
          (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), hpcnt])
          (by dsimp only; rw [mw_eq]; rfl)
          (by dsimp only; rw [mw_ne (by decide), mw_eq]; rfl)
          (fun p hp => by dsimp only; rw [mw_ne (by unfold H4MemLayout.chOutW H4MemLayout.chOutPos; omega),
            mw_ne (by unfold H4MemLayout.chOutW H4MemLayout.chOutHalf; omega), hbuf p hp])
          (b2NextHOk_preserved hnext (by dsimp only; omega) (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide)]))
          (fun a ha => by dsimp only; rw [mw_ne ha.1.2.2.2.2.1, mw_ne ha.1.2.2.2.2.2.2.1]) hr6
      exact ⟨_, _, f', s', hsampEq, fun h => absurd h hnotGe, by omega, hstep', hst', hc0', hc1', hch', hnext', hkept', hr'⟩
    · have hposLt4 : pos < 4 := by omega
      obtain ⟨f2, hf2, hr2⟩ := elim_brEq_notTaken h1 (by omega)
        (by dsimp only; rw [hpos]; exact gl_ofNat_ne_of_ne (by unfold Goldilocks.order; omega) (by decide) hpos4) hr1
      dsimp only at hr2
      let s2 : FsmState := { s with step := s.step + 1 + 1, st := basePc + 7, a0 := (s.mem H4MemLayout.chOutPos).c0 }
      obtain ⟨f', s', hf', hstep', hst', hc0', hc1', hch', hnext', hkept', hr'⟩ :=
        hpop (dOut := dOut) (half := half) (pos := pos) (ch0 := ch) (sP := s2)
          rfl (by dsimp only [s2]; omega) hhLt hposLt4 habs hsqz hp0
          (by dsimp only [s2]; omega) (by dsimp only [s2]; omega) houtW houtP
          hstW hrid hctr hpcnt hpos hhalf hbuf
          (b2NextHOk_preserved hnext (by dsimp only [s2]; omega) rfl)
          (fun _ _ => rfl) hr2
      exact ⟨_, _, f', s', hsampEq, fun h => absurd h hnotGe, by omega, hstep', hst', hc0', hc1', hch', hnext', hkept', hr'⟩

/-- `sub_ch_samp_u64`: flushes any pending digests (proving `pend.AllCanonical`), draws one `UInt64`
word `w` matching `chSampleU64With blake2bWhirOracle (pend.apply chBase)`, and stores its `(lo32, hi32)`
limbs in `(ret0.c0, ret0.c1)`. Returns via `raL0`. -/
theorem sub_chSampU64_spec {pcs : SubPc} {fuel retSt : Nat} {chBase : V7Challenger}
    {pend : ChPend} {s : FsmState}
    (hsub : PhaseSlice table pcs.chSampU64 (emitSubChSampU64 pcs))
    (hfl : PhaseSlice table pcs.chFlushRaw (emitSubChFlushRaw pcs))
    (href : PhaseSlice table pcs.chRefillRaw (emitSubChRefillRaw pcs))
    (hpack : PhaseSlice table pcs.b2PackW16 (emitSubB2PackW16 pcs))
    (hunp : PhaseSlice table pcs.b2UnpackRaw (emitSubB2UnpackRaw pcs))
    (hz1 : PhaseSlice table pcs.zeroB2From1 (emitZeroB2From1 pcs))
    (hz08 : PhaseSlice table pcs.zeroB2_0To8 (emitZeroB2_0To8 pcs))
    (hz9 : pcs.zeroB2From9 = pcs.zeroB2From1 + 8)
    (hz10 : pcs.zeroB2From10 = pcs.zeroB2From1 + 9)
    (hz18 : pcs.zeroB2_1To8 = pcs.zeroB2_0To8 + 1)
    (hst : s.st = pcs.chSampU64)
    (hx2 : s.mem H4MemLayout.constExtX2 = constExtX2Val)
    (hnext : B2NextHOk s)
    (hch : ChMemInv chBase pend s)
    (hra : (s.mem H4MemLayout.raL0).c0 = Goldilocks.ofNat retSt)
    (hret : retSt < Goldilocks.order)
    (hpcs : pcs.chSampU64 + 20 < Goldilocks.order)
    (hpcsFl : pcs.chFlushRaw + 54 < Goldilocks.order)
    (hpcsRef : pcs.chRefillRaw + 32 < Goldilocks.order)
    (hpcsU : pcs.b2UnpackRaw + 24 < Goldilocks.order)
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true) :
    pend.AllCanonical ∧
    ∃ (ch' : V7Challenger) (w : UInt64) (f' : Nat) (s' : FsmState),
      chSampleU64With blake2bWhirOracle (pend.apply chBase) = (ch', w) ∧
      f' < fuel ∧ s.step < s'.step ∧ s'.st = retSt ∧
      (s'.mem H4MemLayout.ret0).c0 = Goldilocks.ofNat (w.toNat % 2 ^ 32) ∧
      (s'.mem H4MemLayout.ret0).c1 = Goldilocks.ofNat (w.toNat / 2 ^ 32) ∧
      ChMemInv ch' .empty s' ∧
      B2NextHOk s' ∧
      MemKept s.mem s'.mem (fun a => ChUnchanged a ∧ a ≠ H4MemLayout.ret0 ∧ a ≠ H4MemLayout.raL1 ∧
        a ≠ H4MemLayout.raL2 ∧ a ≠ H4MemLayout.subI2 ∧ a ≠ H4MemLayout.subT0 ∧
        a ≠ H4MemLayout.subT1 ∧ a ≠ H4MemLayout.subT2 ∧ a ≠ H4MemLayout.tmpSt) ∧
      runWhirVerFsmFuel table pubIo memSize tape f' s' = some true := by
  have hdrawRet : ∀ {f3 : Nat} {chF : V7Challenger} {s3 : FsmState},
      s3.st = pcs.chSampU64 + 3 →
      s.step < s3.step →
      chF = chFlushWith blake2bWhirOracle (pend.apply chBase) →
      s3.mem H4MemLayout.constExtX2 = constExtX2Val →
      B2NextHOk s3 →
      ChMemInv chF .empty s3 →
      (s3.mem H4MemLayout.raL0).c0 = Goldilocks.ofNat retSt →
      MemKept s.mem s3.mem (fun a => ChUnchanged a ∧ a ≠ H4MemLayout.ret0 ∧ a ≠ H4MemLayout.raL1 ∧
        a ≠ H4MemLayout.raL2 ∧ a ≠ H4MemLayout.subI2 ∧ a ≠ H4MemLayout.subT0 ∧
        a ≠ H4MemLayout.subT1 ∧ a ≠ H4MemLayout.subT2 ∧ a ≠ H4MemLayout.tmpSt) →
      runWhirVerFsmFuel table pubIo memSize tape f3 s3 = some true →
      ∃ (ch' : V7Challenger) (w : UInt64) (f' : Nat) (s' : FsmState),
        chSampleU64With blake2bWhirOracle (pend.apply chBase) = (ch', w) ∧
        f' < f3 ∧ s.step < s'.step ∧ s'.st = retSt ∧
        (s'.mem H4MemLayout.ret0).c0 = Goldilocks.ofNat (w.toNat % 2 ^ 32) ∧
        (s'.mem H4MemLayout.ret0).c1 = Goldilocks.ofNat (w.toNat / 2 ^ 32) ∧
        ChMemInv ch' .empty s' ∧
        B2NextHOk s' ∧
        MemKept s.mem s'.mem (fun a => ChUnchanged a ∧ a ≠ H4MemLayout.ret0 ∧ a ≠ H4MemLayout.raL1 ∧
          a ≠ H4MemLayout.raL2 ∧ a ≠ H4MemLayout.subI2 ∧ a ≠ H4MemLayout.subT0 ∧
          a ≠ H4MemLayout.subT1 ∧ a ≠ H4MemLayout.subT2 ∧ a ≠ H4MemLayout.tmpSt) ∧
        runWhirVerFsmFuel table pubIo memSize tape f' s' = some true := by
    intro f3 chF s3 hst3 hstep3 hchEq hx2_3 hnext3 hch3 hra3 hkept3 hr3
    have hflIdem : chFlushWith blake2bWhirOracle chF = chF := by
      unfold chFlushWith; rw [hch3.2.2.1]; rfl
    have hsampCon : chSampleU64With blake2bWhirOracle chF =
        chSampleU64With blake2bWhirOracle (pend.apply chBase) :=
      chSampleU64With_congr_flush blake2bWhirOracle (hflIdem.trans hchEq)
    obtain ⟨ch', w, f4, s4, hres, _, hf4, hstep4, hst4, hc0, hc1, hch4, hnext4, hkept4, hr4⟩ :=
      elim_chDrawU64 (basePc := pcs.chSampU64 + 3)
        (by ps_at hsub, 3) (by ps_at hsub, 4) (by ps_at hsub, 5) (by ps_at hsub, 6)
        (by ps_at hsub, 7) (by ps_at hsub, 8) (by ps_at hsub, 9) (by ps_at hsub, 10)
        (by ps_at hsub, 11) (by ps_at hsub, 12) (by ps_at hsub, 13) (by ps_at hsub, 14)
        (by ps_at hsub, 15) (by ps_at hsub, 16)
        href hz1 hpack hz10 hst3 hx2_3 hnext3 hch3 (by omega) hpcsRef hr3
    obtain ⟨_, f5, hf5, hr5⟩ := elim_storeE_abs (by rw [hst4]; ps_at hsub, 17) (gl_lt_order_of_le_65536 (by decide)) hr4
    obtain ⟨_, f6, hf6, hr6⟩ := elim_ret (by ps_at hsub, 18) (by ps_at hsub, 19)
      (gl_lt_order_of_le_65536 (by decide)) hr5
    dsimp only at hr6
    refine ⟨ch', w, f6, _, hsampCon.symm.trans hres, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hr6⟩
    · dsimp only; omega
    · dsimp only; rw [mw_ne (by decide), hkept4 _ ⟨chUnchanged_lt_378 (by decide), by decide, by decide⟩, hra3, gl_toNat_ofNat_lt hret]
    · dsimp only; rw [mw_eq]; exact hc0
    · dsimp only; rw [mw_eq]; exact hc1
    · exact chMemInv_mem_congr hch4 (by dsimp only; omega) (fun a ha => by
        dsimp only; rw [mw_ne (by intro h; subst h; exact ha (chUnchanged_lt_378 (by decide)))])
    · exact b2NextHOk_preserved hnext4 (by dsimp only; omega) (by dsimp only; rw [mw_ne (by decide)])
    · intro a ha; dsimp only; rw [mw_ne ha.2.1, hkept4 a ⟨ha.1, ha.2.2.1, ha.2.2.2.1⟩, hkept3 a ha]
  obtain ⟨_, f1, hf1, hr1⟩ := elim_loadA0_abs (by rw [hst]; ps_at hsub, 0) (gl_lt_order_of_le_65536 (by decide)) hrun
  cases pend with
  | empty =>
    obtain ⟨f2, hf2, hr2⟩ := elim_brEq_taken (by ps_at hsub, 1) (by omega) hch.2.2.2.2.2.2.2.2.1 hr1
    dsimp only at hr2
    let s2 : FsmState := { s with step := s.step + 1 + 1, st := pcs.chSampU64 + 3, a0 := (s.mem H4MemLayout.chPendCnt).c0 }
    obtain ⟨ch', w, f', s', hres', hf', hstep', hst', hc0', hc1', hch', hnext', hkept', hr'⟩ :=
      hdrawRet (s3 := s2) rfl (by dsimp only [s2]; omega)
        (by unfold chFlushWith ChPend.apply; rw [hch.2.2.1]; rfl)
        hx2 (b2NextHOk_preserved hnext (by dsimp only [s2]; omega) rfl)
        (chMemInv_mem_congr hch (by dsimp only [s2]; omega) (fun _ _ => rfl))
        hra (fun _ _ => rfl) hr2
    exact ⟨trivial, ch', w, f', s', hres', by omega, hstep', hst', hc0', hc1', hch', hnext', hkept', hr'⟩
  | one ws0 =>
    obtain ⟨f2, hf2, hr2⟩ := elim_brEq_notTaken (by ps_at hsub, 1) (by omega)
      (by rw [hch.2.2.2.2.2.2.2.2.1]; exact gl_ofNat_ne_of_ne (a := 1) (b := 0) (by decide) (by decide) (by decide)) hr1
    dsimp only at hr2
    obtain ⟨_, f3, hf3, hr3⟩ := elim_storeImm_abs (by ps_at hsub, 2) (gl_lt_order_of_le_65536 (by decide)) hr2
    dsimp only at hr3
    obtain ⟨hcan, f4, s4, hf4, hstep4, hst4, hch4, hnext4, hkept4, hr4⟩ :=
      sub_chFlushRaw_spec hfl hpack hunp hz1 hz08 hz9 hz18 rfl
        (by dsimp only; rw [mw_ne (by decide), hx2])
        (b2NextHOk_preserved hnext (by dsimp only; omega) (by dsimp only; rw [mw_ne (by decide)]))
        (chMemInv_mem_congr hch (by dsimp only; omega) (fun a ha => by
          dsimp only; rw [mw_ne (by intro h; subst h; exact ha (chUnchanged_lt_378 (by decide)))]))
        (by dsimp only; rw [mw_eq]; rfl) (by omega) hpcsFl hpcsU hr3
    obtain ⟨ch', w, f', s', hres', hf', hstep', hst', hc0', hc1', hch', hnext', hkept', hr'⟩ :=
      hdrawRet hst4 (by dsimp only at hstep4; omega) rfl
        (by rw [hkept4 _ ⟨chUnchanged_lt_378 (by decide), by decide, by decide, by decide, by decide, by decide, by decide⟩]; dsimp only; rw [mw_ne (by decide), hx2])
        hnext4 hch4
        (by rw [hkept4 _ ⟨chUnchanged_lt_378 (by decide), by decide, by decide, by decide, by decide, by decide, by decide⟩]; dsimp only; rw [mw_ne (by decide), hra])
        (fun a ha => by rw [hkept4 a ⟨ha.1, ha.2.2.2.1, ha.2.2.2.2.1, ha.2.2.2.2.2.1, ha.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.2⟩]; dsimp only; rw [mw_ne ha.2.2.1]) hr4
    exact ⟨hcan, ch', w, f', s', hres', by omega, hstep', hst', hc0', hc1', hch', hnext', hkept', hr'⟩
  | two ws0 ws1 =>
    obtain ⟨f2, hf2, hr2⟩ := elim_brEq_notTaken (by ps_at hsub, 1) (by omega)
      (by rw [hch.2.2.2.2.2.2.2.2.1]; exact gl_ofNat_ne_of_ne (a := 2) (b := 0) (by decide) (by decide) (by decide)) hr1
    dsimp only at hr2
    obtain ⟨_, f3, hf3, hr3⟩ := elim_storeImm_abs (by ps_at hsub, 2) (gl_lt_order_of_le_65536 (by decide)) hr2
    dsimp only at hr3
    obtain ⟨hcan, f4, s4, hf4, hstep4, hst4, hch4, hnext4, hkept4, hr4⟩ :=
      sub_chFlushRaw_spec hfl hpack hunp hz1 hz08 hz9 hz18 rfl
        (by dsimp only; rw [mw_ne (by decide), hx2])
        (b2NextHOk_preserved hnext (by dsimp only; omega) (by dsimp only; rw [mw_ne (by decide)]))
        (chMemInv_mem_congr hch (by dsimp only; omega) (fun a ha => by
          dsimp only; rw [mw_ne (by intro h; subst h; exact ha (chUnchanged_lt_378 (by decide)))]))
        (by dsimp only; rw [mw_eq]; rfl) (by omega) hpcsFl hpcsU hr3
    obtain ⟨ch', w, f', s', hres', hf', hstep', hst', hc0', hc1', hch', hnext', hkept', hr'⟩ :=
      hdrawRet hst4 (by dsimp only at hstep4; omega) rfl
        (by rw [hkept4 _ ⟨chUnchanged_lt_378 (by decide), by decide, by decide, by decide, by decide, by decide, by decide⟩]; dsimp only; rw [mw_ne (by decide), hx2])
        hnext4 hch4
        (by rw [hkept4 _ ⟨chUnchanged_lt_378 (by decide), by decide, by decide, by decide, by decide, by decide, by decide⟩]; dsimp only; rw [mw_ne (by decide), hra])
        (fun a ha => by rw [hkept4 a ⟨ha.1, ha.2.2.2.1, ha.2.2.2.2.1, ha.2.2.2.2.2.1, ha.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.2⟩]; dsimp only; rw [mw_ne ha.2.2.1]) hr4
    exact ⟨hcan, ch', w, f', s', hres', by omega, hstep', hst', hc0', hc1', hch', hnext', hkept', hr'⟩

/-- Fuel-monotonicity of `chSampleBaseAuxWith`: once a canonical element is accepted at fuel `m`,
every larger fuel `M ≥ m` produces the exact same `(ch', some x)`. -/
theorem chSampleBaseAuxWith_mono {H : WhirHashOracle} {ch ch' : V7Challenger} {x : Goldilocks} :
    ∀ {m M : Nat}, m ≤ M →
      chSampleBaseAuxWith H m ch = (ch', some x) →
      chSampleBaseAuxWith H M ch = (ch', some x) := by
  intro m
  induction m generalizing ch with
  | zero => intro M _ h; simp [chSampleBaseAuxWith] at h
  | succ k ih =>
    intro M hle h
    cases M with
    | zero => omega
    | succ M' =>
      unfold chSampleBaseAuxWith at h ⊢
      cases h1 : chSampleU64With H ch with
      | mk c1 w =>
        rw [h1] at h
        dsimp only at h ⊢
        cases hc : Goldilocks.ofCanonical? w with
        | some y => rw [hc] at h; dsimp only at h ⊢; exact h
        | none => rw [hc] at h; dsimp only at h ⊢; exact ih (by omega) h

/-- Exact rejection-sampling characterization of `Goldilocks.ofCanonical?` via `(lo32, hi32)`:
`w < p ↔ hi < 2^32 - 1 ∨ (hi = 2^32 - 1 ∧ lo = 0)`. -/
theorem ofCanonical_iff_u32 (w : UInt64) :
    (w.toNat / 2 ^ 32 < 4294967295 ∨ (w.toNat / 2 ^ 32 = 4294967295 ∧ w.toNat % 2 ^ 32 = 0)) ↔
      Goldilocks.ofCanonical? w = some (Goldilocks.ofNat w.toNat) := by
  have hlt : w.toNat < 2 ^ 64 := w.toBitVec.isLt
  have hp : (0xFFFFFFFF00000001 : UInt64).toNat = Goldilocks.order := rfl
  unfold Goldilocks.ofCanonical?
  constructor
  · intro h
    have hltP : w.toNat < Goldilocks.order := by unfold Goldilocks.order; omega
    have hwP : w < 0xFFFFFFFF00000001 := by rw [UInt64.lt_iff_toNat_lt, hp]; exact hltP
    simp only [hwP, ↓reduceDIte, Option.some.injEq]
    apply Goldilocks.ext; apply UInt64.toNat_inj.mp
    change w.toNat = (Goldilocks.ofNat w.toNat).toNat
    rw [gl_toNat_ofNat_lt hltP]
  · intro h
    by_cases hwP : w < 0xFFFFFFFF00000001
    · have hltP : w.toNat < Goldilocks.order := by rw [← hp]; exact UInt64.lt_iff_toNat_lt.mp hwP
      unfold Goldilocks.order at hltP; omega
    · simp [hwP] at h

/-- Stepping `chSampleBaseAuxWith` across `rem ≤ 8` buffered words of `dOut`:
if `rem + m` draws all return `none`, then words `(8 - rem)..7` of `dOut` are all non-canonical
and the remaining `m` draws from the exhausted buffer (`outPos = 8`) also return `none`. -/
private theorem chSampleBaseAuxWith_skipBuf {dOut : Digest64} {m : Nat} :
    ∀ (rem : Nat), rem ≤ 8 → ∀ (ch0 : V7Challenger),
      ch0.pending = ByteArray.empty →
      ch0.outWords = digest64Words dOut →
      ch0.outPos = 8 - rem →
      (chSampleBaseAuxWith blake2bWhirOracle (rem + m) ch0).2 = none →
      (∀ i, 8 - rem ≤ i → i < 8 → Goldilocks.ofCanonical? (digestWord dOut i) = none) ∧
      (chSampleBaseAuxWith blake2bWhirOracle m { ch0 with outPos := 8 }).2 = none := by
  intro rem; induction rem with
  | zero =>
    intro _ ch0 _ _ hpos0 hn
    simp only [Nat.sub_zero, Nat.zero_add] at hpos0 hn ⊢
    have heq : { ch0 with outPos := 8 } = ch0 := by cases ch0; simp_all
    exact ⟨fun _ h1 h2 => by omega, by rwa [heq]⟩
  | succ r ih =>
    intro hrle ch0 hp0' houtW' hpos0 hn
    have hsucc : r + 1 + m = (r + m) + 1 := by omega
    rw [hsucc] at hn; unfold chSampleBaseAuxWith at hn
    have hsamp := chSampleU64With_of_buffered blake2bWhirOracle ch0 dOut hp0' houtW' (by omega)
    rw [hsamp] at hn; dsimp only at hn
    cases hcan : Goldilocks.ofCanonical? (digestWord dOut ch0.outPos) with
    | some x => rw [hcan] at hn; simp at hn
    | none =>
      rw [hcan] at hn
      have ⟨hall, hrest⟩ := ih (by omega) { ch0 with outPos := ch0.outPos + 1 } hp0' houtW' (by dsimp only; omega) hn
      refine ⟨fun i h1 h2 => ?_, hrest⟩
      by_cases heq : i = 8 - (r + 1)
      · rw [heq, ← hpos0]; exact hcan
      · exact hall i (by omega) h2

/-- Starting from an empty-buffer flushed `.whirSqueeze` challenger `ch`, if `8 * n` consecutive
draws under `chSampleBaseAuxWith` all return `none`, then all `n` consecutive `BLAKE2b-512`
squeeze blocks `whirSqueezeDigest ch.state ch.round (ch.squeezeCtr + j)` (`j < n`) are
all-non-canonical! -/
private theorem chSampleBaseAuxWith_empty_blocks :
    ∀ (n : Nat) (ch : V7Challenger),
      ch.pending = ByteArray.empty →
      ch.squeezeDomain = .whirSqueeze →
      ch.outWords.size ≤ ch.outPos →
      (chSampleBaseAuxWith blake2bWhirOracle (8 * n) ch).2 = none →
      ∀ j < n, digestAllNonCanonical (whirSqueezeDigest ch.state ch.round (ch.squeezeCtr + j.toUInt64)) := by
  intro n; induction n with
  | zero => intro _ _ _ _ _ j hj; omega
  | succ k ih =>
    intro ch hp0 hsqz hge hn
    set d0 := whirSqueezeDigest ch.state ch.round ch.squeezeCtr
    have hsplit : 8 * (k + 1) = (7 + 8 * k) + 1 := by omega
    rw [hsplit] at hn; unfold chSampleBaseAuxWith at hn
    have hsamp := chSampleU64With_of_empty_refill blake2bWhirOracle ch hp0 hsqz hge
    have hd0 : blake2bWhirOracle.hashBytes .whirSqueeze
        (pushU64LE (pushDigest64 (pushU64LE ByteArray.empty ch.round) ch.state) ch.squeezeCtr) = d0 := rfl
    rw [hd0] at hsamp
    rw [hsamp] at hn; dsimp only at hn
    cases hcan0 : Goldilocks.ofCanonical? (digestWord d0 0) with
    | some x => rw [hcan0] at hn; simp at hn
    | none =>
      rw [hcan0] at hn
      let ch1 : V7Challenger :=
        { ch with squeezeCtr := ch.squeezeCtr + 1, outWords := digest64Words d0, outPos := 1 }
      have ⟨h7, hrest⟩ := chSampleBaseAuxWith_skipBuf (dOut := d0) (m := 8 * k) 7 (by decide)
        ch1 hp0 rfl rfl hn
      have hall0 : digestAllNonCanonical d0 := fun i hi => by
        cases i with
        | zero => exact hcan0
        | succ i' => exact h7 (i' + 1) (by omega) hi
      have htail := ih { ch1 with outPos := 8 } hp0 hsqz (by simp [ch1, digest64Words]) hrest
      intro j hj
      cases j with
      | zero =>
        change digestAllNonCanonical (whirSqueezeDigest ch.state ch.round (ch.squeezeCtr + 0))
        simpa [UInt64.add_zero] using hall0
      | succ j' =>
        have hadd : ch.squeezeCtr + (j' + 1).toUInt64 = (ch.squeezeCtr + 1) + j'.toUInt64 := by
          have h1 : (j' + 1).toUInt64 = (1 : UInt64) + j'.toUInt64 := by
            apply UInt64.toNat_inj.mp
            simp only [UInt64.toNat_add, Nat.toUInt64, UInt64.toNat_ofNat]
            change (j' + 1) % 2 ^ 64 = (1 + j' % 2 ^ 64) % 2 ^ 64
            rw [Nat.add_comm 1 (j' % 2 ^ 64), Nat.mod_add_mod]
          rw [h1, UInt64.add_assoc]
        rw [hadd]
        exact htail j' (by omega)

/-- Single-coordinate rejection-sampling loop inside `sub_chSampExt5` (`b + 8 .. b + 37`),
proved by well-founded induction on `fuel` (strictly decreasing on each rejected draw). -/
private theorem sub_chSampExt5_coord {pcs : SubPc} {fuel : Nat} {ch : V7Challenger} {s : FsmState}
    (hsub : PhaseSlice table pcs.chSampExt5 (emitSubChSampExt5 pcs))
    (href : PhaseSlice table pcs.chRefillRaw (emitSubChRefillRaw pcs))
    (hz1 : PhaseSlice table pcs.zeroB2From1 (emitZeroB2From1 pcs))
    (hpack : PhaseSlice table pcs.b2PackW16 (emitSubB2PackW16 pcs))
    (hz10 : pcs.zeroB2From10 = pcs.zeroB2From1 + 9)
    (hst : s.st = pcs.chSampExt5 + 8)
    (hx2 : s.mem H4MemLayout.constExtX2 = constExtX2Val)
    (hnext : B2NextHOk s)
    (hch : ChMemInv ch .empty s)
    (hpcs : pcs.chSampExt5 + 40 < Goldilocks.order)
    (hpcsRef : pcs.chRefillRaw + 32 < Goldilocks.order)
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true) :
    ∃ (k : Nat) (ch' : V7Challenger) (x : Goldilocks) (f' : Nat) (s' : FsmState),
      f' < fuel ∧ s.step < s'.step ∧ s'.st = pcs.chSampExt5 + 30 ∧
      chSampleBaseAuxWith blake2bWhirOracle (k + 1) ch = (ch', some x) ∧
      (∀ m ≤ k, (chSampleBaseAuxWith blake2bWhirOracle m ch).2 = none) ∧
      ((ch.outWords.size ≤ ch.outPos → 56 ≤ k → ChStuckOnTape tape) ∧
       (ch.outPos < ch.outWords.size → 56 + (8 - ch.outPos) ≤ k → ChStuckOnTape tape)) ∧
      (s'.mem H4MemLayout.subT0).c0 = Goldilocks.ofNat (x.toNat / 2 ^ 32) ∧
      s'.a1 = Goldilocks.ofNat (x.toNat % 2 ^ 32) ∧
      ChMemInv ch' .empty s' ∧
      B2NextHOk s' ∧
      MemKept s.mem s'.mem (fun a => ChUnchanged a ∧ a ≠ H4MemLayout.raL1 ∧
        a ≠ H4MemLayout.raL2 ∧ a ≠ H4MemLayout.subT0) ∧
      runWhirVerFsmFuel table pubIo memSize tape f' s' = some true := by
  induction fuel using Nat.strong_induction_on generalizing ch s with
  | ind fuel ih =>
    obtain ⟨ch1, w, f1, s1, hres, hrefB2, hf1, hstep1, hst1, hc0, hc1, hch1, hnext1, hkept1, hr1⟩ :=
      elim_chDrawU64 (basePc := pcs.chSampExt5 + 8)
        (by ps_at hsub, 8) (by ps_at hsub, 9) (by ps_at hsub, 10) (by ps_at hsub, 11)
        (by ps_at hsub, 12) (by ps_at hsub, 13) (by ps_at hsub, 14) (by ps_at hsub, 15)
        (by ps_at hsub, 16) (by ps_at hsub, 17) (by ps_at hsub, 18) (by ps_at hsub, 19)
        (by ps_at hsub, 20) (by ps_at hsub, 21)
        href hz1 hpack hz10 hst hx2 hnext hch (by omega) hpcsRef hrun
    -- `b+22..26`: extract `lo` → `a1`, `hi` → `subT0`, test `hi == 4294967295`
    obtain ⟨f2, hf2, hr2⟩ := elim_eRotate (by rw [hst1]; ps_at hsub, 22) hr1
    obtain ⟨f3, hf3, hr3⟩ := elim_movA1 (by ps_at hsub, 23) hr2
    dsimp only at hr3
    obtain ⟨f4, hf4, hr4⟩ := elim_eRotate (by ps_at hsub, 24) hr3
    dsimp only at hr4
    obtain ⟨_, f5, hf5, hr5⟩ := elim_storeA0_abs (by ps_at hsub, 25) (gl_lt_order_of_le_65536 (by decide)) hr4
    dsimp only at hr5
    have hsubT0_unch : ChUnchanged H4MemLayout.subT0 := by
      refine ⟨b2StrUnchanged_488_599 (by decide) (by decide), ?_⟩
      unfold H4MemLayout.subT0 H4MemLayout.b2PairId H4MemLayout.chRoundId H4MemLayout.chSqzCtr
        H4MemLayout.chOutPos H4MemLayout.chPendCnt H4MemLayout.chOutHalf H4MemLayout.chStateW
        H4MemLayout.chPend0W H4MemLayout.chPend1W H4MemLayout.chOutW H4MemLayout.tmpDigW
      omega
    have hlt64 : w.toNat < 2 ^ 64 := w.toBitVec.isLt
    have hhi_le : w.toNat / 2 ^ 32 ≤ 4294967295 := by omega
    have ha0_5 : s1.e.c1.add (Goldilocks.ofNat 0) = Goldilocks.ofNat (w.toNat / 2 ^ 32) := by
      rw [hc1, show Goldilocks.ofNat 0 = Goldilocks.zero from rfl, gl_add_zero]
    by_cases hhiMax : w.toNat / 2 ^ 32 = 4294967295
    · obtain ⟨f6, hf6, hr6⟩ := elim_brEq_taken (by ps_at hsub, 26) (by omega)
        (by dsimp only; rw [ha0_5, hhiMax]) hr5
      dsimp only at hr6
      obtain ⟨f7, hf7, hr7⟩ := elim_copyReg (by ps_at hsub, 27) (by ps_at hsub, 28) (Or.inr (Or.inr rfl)) hr6
      rw [fsmRegSel_a1] at hr7; dsimp only at hr7
      by_cases hlo0 : w.toNat % 2 ^ 32 = 0
      · -- Canonical (`w = p - 1`) → accept!
        obtain ⟨f8, hf8, hr8⟩ := elim_brEq_taken (by ps_at hsub, 29) (by omega)
          (by dsimp only; rw [hc0, hlo0]) hr7
        dsimp only at hr8
        have hcan := (ofCanonical_iff_u32 w).mp (Or.inr ⟨hhiMax, hlo0⟩)
        have hxNat : (Goldilocks.ofNat w.toNat).toNat = w.toNat :=
          gl_toNat_ofNat_lt (by unfold Goldilocks.order; omega)
        refine ⟨0, ch1, Goldilocks.ofNat w.toNat, f8, _, by omega, ?_, rfl, ?_, ?_, ⟨fun _ h => by omega, fun _ h => by omega⟩, ?_, ?_, ?_, ?_, ?_, hr8⟩
        · dsimp only; omega
        · unfold chSampleBaseAuxWith; rw [hres]; dsimp only; rw [hcan]
        · intro m hm
          obtain rfl : m = 0 := by omega
          rfl
        · dsimp only; rw [mw_eq]; dsimp only [GoldilocksExt5.embed]; rw [ha0_5, hxNat]
        · dsimp only; rw [hc0, hxNat]
        · exact chMemInv_mem_congr hch1 (by dsimp only; omega) (fun a ha => by
            dsimp only; rw [mw_ne (by intro h; subst h; exact ha hsubT0_unch)])
        · exact b2NextHOk_preserved hnext1 (by dsimp only; omega) (by dsimp only; rw [mw_ne (by decide)])
        · intro a ha; dsimp only; rw [mw_ne ha.2.2.2, hkept1 a ⟨ha.1, ha.2.1, ha.2.2.1⟩]
      · -- Non-canonical (`w ≥ p`) → reject and loop back to `b + 8`!
        obtain ⟨f8, hf8, hr8⟩ := elim_brEq_notTaken (by ps_at hsub, 29) (by omega)
          (by dsimp only; rw [hc0]
              exact gl_ofNat_ne_of_ne (by unfold Goldilocks.order; omega) (by decide) hlo0) hr7
        dsimp only at hr8
        have hnone : Goldilocks.ofCanonical? w = none := by
          unfold Goldilocks.ofCanonical?
          have hgeP : ¬(w < 0xFFFFFFFF00000001) := by
            rw [UInt64.lt_iff_toNat_lt]
            change ¬(w.toNat < Goldilocks.order)
            unfold Goldilocks.order; omega
          simp [hgeP]
        obtain ⟨kR, chR, xR, fR, sR, hfR, hstepR, hstR, hbaseR, hnoneR, hstuckR, ht0R, ha1R, hchR, hnextR, hkeptR, hrR⟩ :=
          ih f8 (by omega) rfl
            (by dsimp only; rw [mw_ne (by decide), hkept1 _ ⟨chUnchanged_lt_378 (by decide), by decide, by decide⟩, hx2])
            (b2NextHOk_preserved hnext1 (by dsimp only; omega) (by dsimp only; rw [mw_ne (by decide)]))
            (chMemInv_mem_congr hch1 (by dsimp only; omega) (fun a ha => by
              dsimp only; rw [mw_ne (by intro h; subst h; exact ha hsubT0_unch)]))
            hr8
        have hnoneAll : ∀ m ≤ kR + 1, (chSampleBaseAuxWith blake2bWhirOracle m ch).2 = none := by
          intro m hm
          cases m with
          | zero => rfl
          | succ m' =>
            unfold chSampleBaseAuxWith; rw [hres]; dsimp only; rw [hnone]; exact hnoneR m' (by omega)
        have hstuckCur : (ch.outWords.size ≤ ch.outPos → 56 ≤ kR + 1 → ChStuckOnTape tape) ∧
            (ch.outPos < ch.outWords.size → 56 + (8 - ch.outPos) ≤ kR + 1 → ChStuckOnTape tape) := by
          refine ⟨fun hge h56 => ?_, fun hlt h56r => ?_⟩
          · obtain ⟨h, hh⟩ := hrefB2 hge
            have hblks := chSampleBaseAuxWith_empty_blocks 7 ch hch.2.2.1 hch.2.1 hge (hnoneAll 56 h56)
            have h0 := hblks 0 (by decide)
            change digestAllNonCanonical (whirSqueezeDigest ch.state ch.round (ch.squeezeCtr + 0)) at h0
            rw [UInt64.add_zero] at h0
            exact ⟨h, ch.state, ch.round, ch.squeezeCtr, hh, by rw [hh]; exact h0, hblks⟩
          · rcases hch.2.2.2.2.2.2.2.2.2 with ⟨hge, _, _⟩ | ⟨dOut, half, pos, houtW, hhLt, hpLe, _, houtP, _, _, _⟩
            · omega
            · have hsamp := chSampleU64With_of_buffered blake2bWhirOracle ch dOut hch.2.2.1 houtW (by omega)
              have hch1Eq : ch1 = { ch with outPos := ch.outPos + 1 } :=
                congrArg Prod.fst (hres.symm.trans hsamp)
              have hsz8 : ch.outWords.size = 8 := by rw [houtW]; simp [digest64Words]
              by_cases hlast : ch.outPos + 1 = 8
              · exact hstuckR.1 (by rw [hch1Eq]; dsimp only; omega) (by omega)
              · exact hstuckR.2 (by rw [hch1Eq]; dsimp only; omega) (by rw [hch1Eq]; dsimp only; omega)
        refine ⟨kR + 1, chR, xR, fR, sR, by omega, by dsimp only at hstepR; omega, hstR, ?_, hnoneAll, hstuckCur, ht0R, ha1R, hchR, hnextR, ?_, hrR⟩
        · unfold chSampleBaseAuxWith; rw [hres]; dsimp only; rw [hnone]; exact hbaseR
        · intro a ha
          rw [hkeptR a ha]; dsimp only; rw [mw_ne ha.2.2.2, hkept1 a ⟨ha.1, ha.2.1, ha.2.2.1⟩]
    · -- `hi < 2^32 - 1` → canonical, jump directly to `b + 30`!
      obtain ⟨f6, hf6, hr6⟩ := elim_brEq_notTaken (by ps_at hsub, 26) (by omega)
        (by dsimp only; rw [ha0_5]
            exact gl_ofNat_ne_of_ne (by unfold Goldilocks.order; omega) (by decide) hhiMax) hr5
      dsimp only at hr6
      have hcan := (ofCanonical_iff_u32 w).mp (Or.inl (by omega))
      have hxNat : (Goldilocks.ofNat w.toNat).toNat = w.toNat :=
        gl_toNat_ofNat_lt (by unfold Goldilocks.order; omega)
      refine ⟨0, ch1, Goldilocks.ofNat w.toNat, f6, _, by omega, ?_, rfl, ?_, ?_, ⟨fun _ h => by omega, fun _ h => by omega⟩, ?_, ?_, ?_, ?_, ?_, hr6⟩
      · dsimp only; omega
      · unfold chSampleBaseAuxWith; rw [hres]; dsimp only; rw [hcan]
      · intro m hm
        obtain rfl : m = 0 := by omega
        rfl
      · dsimp only; rw [mw_eq]; dsimp only [GoldilocksExt5.embed]; rw [ha0_5, hxNat]
      · dsimp only; rw [hc0, hxNat]
      · exact chMemInv_mem_congr hch1 (by dsimp only; omega) (fun a ha => by
          dsimp only; rw [mw_ne (by intro h; subst h; exact ha hsubT0_unch)])
      · exact b2NextHOk_preserved hnext1 (by dsimp only; omega) (by dsimp only; rw [mw_ne (by decide)])
      · intro a ha; dsimp only; rw [mw_ne ha.2.2.2, hkept1 a ⟨ha.1, ha.2.1, ha.2.2.1⟩]

/-- `sub_ch_samp_ext5`: flushes pending digests (proving `pend.AllCanonical`), then samples 5
canonical `Goldilocks` coordinates into `ret0 = ⟨x0, x1, x2, x3, x4⟩`.
Produces the **execution-scoped** disjunction:
EITHER `sampleChallengeExt5With blake2bWhirOracle (pend.apply chBase) = some (ch', x)`
OR `ChStuckOnTape tape` (a handle in `tape.b2Table` matches a real `BLAKE2b-512` squeeze block
followed by 7 consecutive all-non-canonical 512-bit squeeze blocks). -/
theorem sub_chSampExt5_spec {pcs : SubPc} {fuel retSt : Nat} {chBase : V7Challenger}
    {pend : ChPend} {s : FsmState}
    (hsub : PhaseSlice table pcs.chSampExt5 (emitSubChSampExt5 pcs))
    (hfl : PhaseSlice table pcs.chFlushRaw (emitSubChFlushRaw pcs))
    (href : PhaseSlice table pcs.chRefillRaw (emitSubChRefillRaw pcs))
    (hpack : PhaseSlice table pcs.b2PackW16 (emitSubB2PackW16 pcs))
    (hunp : PhaseSlice table pcs.b2UnpackRaw (emitSubB2UnpackRaw pcs))
    (hz1 : PhaseSlice table pcs.zeroB2From1 (emitZeroB2From1 pcs))
    (hz08 : PhaseSlice table pcs.zeroB2_0To8 (emitZeroB2_0To8 pcs))
    (hz9 : pcs.zeroB2From9 = pcs.zeroB2From1 + 8)
    (hz10 : pcs.zeroB2From10 = pcs.zeroB2From1 + 9)
    (hz18 : pcs.zeroB2_1To8 = pcs.zeroB2_0To8 + 1)
    (hst : s.st = pcs.chSampExt5)
    (hzero : s.mem H4MemLayout.constZero = GoldilocksExt5.zero)
    (hx2 : s.mem H4MemLayout.constExtX2 = constExtX2Val)
    (hnext : B2NextHOk s)
    (hch : ChMemInv chBase pend s)
    (hra : (s.mem H4MemLayout.raL0).c0 = Goldilocks.ofNat retSt)
    (hret : retSt < Goldilocks.order)
    (hpcs : pcs.chSampExt5 + 40 < Goldilocks.order)
    (hpcsFl : pcs.chFlushRaw + 54 < Goldilocks.order)
    (hpcsRef : pcs.chRefillRaw + 32 < Goldilocks.order)
    (hpcsU : pcs.b2UnpackRaw + 24 < Goldilocks.order)
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true) :
    pend.AllCanonical ∧
    ∃ (ch' : V7Challenger) (x : GoldilocksExt5) (f' : Nat) (s' : FsmState),
      f' < fuel ∧ s.step < s'.step ∧ s'.st = retSt ∧
      (sampleChallengeExt5With blake2bWhirOracle (pend.apply chBase) = some (ch', x) ∨
        ChStuckOnTape tape) ∧
      s'.mem H4MemLayout.ret0 = x ∧
      ChMemInv ch' .empty s' ∧
      B2NextHOk s' ∧
      MemKept s.mem s'.mem (fun a => ChUnchanged a ∧ a ≠ H4MemLayout.ret0 ∧ a ≠ H4MemLayout.raL1 ∧
        a ≠ H4MemLayout.raL2 ∧ a ≠ H4MemLayout.subI0 ∧ a ≠ H4MemLayout.subI2 ∧
        a ≠ H4MemLayout.subT0 ∧ a ≠ H4MemLayout.subT1 ∧ a ≠ H4MemLayout.subT2 ∧
        a ≠ H4MemLayout.tmpSt) ∧
      runWhirVerFsmFuel table pubIo memSize tape f' s' = some true := by
  have hsubT0_unch : ChUnchanged H4MemLayout.subT0 := by
    refine ⟨b2StrUnchanged_488_599 (by decide) (by decide), ?_⟩
    unfold H4MemLayout.subT0 H4MemLayout.b2PairId H4MemLayout.chRoundId H4MemLayout.chSqzCtr
      H4MemLayout.chOutPos H4MemLayout.chPendCnt H4MemLayout.chOutHalf H4MemLayout.chStateW
      H4MemLayout.chPend0W H4MemLayout.chPend1W H4MemLayout.chOutW H4MemLayout.tmpDigW
    omega
  have hsubI0_unch : ChUnchanged H4MemLayout.subI0 := by
    refine ⟨b2StrUnchanged_488_599 (by decide) (by decide), ?_⟩
    unfold H4MemLayout.subI0 H4MemLayout.b2PairId H4MemLayout.chRoundId H4MemLayout.chSqzCtr
      H4MemLayout.chOutPos H4MemLayout.chPendCnt H4MemLayout.chOutHalf H4MemLayout.chStateW
      H4MemLayout.chPend0W H4MemLayout.chPend1W H4MemLayout.chOutW H4MemLayout.tmpDigW
    omega
  -- 1-iteration step at `b + 6` for `subI0 = i < 5`:
  have hone : ∀ {f0 i : Nat} {ch0 : V7Challenger} {acc : GoldilocksExt5} {st0 : FsmState},
      i < 5 →
      st0.st = pcs.chSampExt5 + 6 →
      st0.mem H4MemLayout.constExtX2 = constExtX2Val →
      B2NextHOk st0 →
      ChMemInv ch0 .empty st0 →
      (st0.mem H4MemLayout.subI0).c0 = Goldilocks.ofNat i →
      st0.mem H4MemLayout.ret0 = acc →
      runWhirVerFsmFuel table pubIo memSize tape f0 st0 = some true →
      ∃ (k : Nat) (ch1 : V7Challenger) (xi : Goldilocks) (f1 : Nat) (s1 : FsmState),
        f1 < f0 ∧ st0.step < s1.step ∧ s1.st = pcs.chSampExt5 + 6 ∧
        chSampleBaseAuxWith blake2bWhirOracle (k + 1) ch0 = (ch1, some xi) ∧
        (64 ≤ k → ChStuckOnTape tape) ∧
        (s1.mem H4MemLayout.subI0).c0 = Goldilocks.ofNat (i + 1) ∧
        s1.mem H4MemLayout.ret0 = ⟨acc.c1, acc.c2, acc.c3, acc.c4, xi⟩ ∧
        ChMemInv ch1 .empty s1 ∧
        B2NextHOk s1 ∧
        MemKept st0.mem s1.mem (fun a => ChUnchanged a ∧ a ≠ H4MemLayout.ret0 ∧ a ≠ H4MemLayout.raL1 ∧
          a ≠ H4MemLayout.raL2 ∧ a ≠ H4MemLayout.subI0 ∧ a ≠ H4MemLayout.subT0) ∧
        runWhirVerFsmFuel table pubIo memSize tape f1 s1 = some true := by
    intro f0 i ch0 acc st0 hi hst0 hx2_0 hnext0 hch0 hi0 hret0 hr0
    obtain ⟨_, fa, hfa, hra'⟩ := elim_loadA0_abs (by rw [hst0]; ps_at hsub, 6) (gl_lt_order_of_le_65536 (by decide)) hr0
    obtain ⟨fb, hfb, hrb⟩ := elim_brEq_notTaken (by ps_at hsub, 7) (by omega)
      (by dsimp only; rw [hi0]; exact gl_ofNat_ne_of_ne (by unfold Goldilocks.order; omega) (by decide) (by omega)) hra'
    dsimp only at hrb
    let sb : FsmState := { st0 with step := st0.step + 1 + 1, st := pcs.chSampExt5 + 8, a0 := (st0.mem H4MemLayout.subI0).c0 }
    obtain ⟨k, ch1, xi, fc, sc, hfc, hstepc, hstc, hbasec, _, hstuckc, ht0c, ha1c, hchc, hnextc, hkeptc, hrc⟩ :=
      sub_chSampExt5_coord (s := sb) hsub href hz1 hpack hz10 rfl hx2_0
        (b2NextHOk_preserved hnext0 (by dsimp only [sb]; omega) rfl)
        (chMemInv_mem_congr hch0 (by dsimp only [sb]; omega) (fun _ _ => rfl))
        hpcs hpcsRef hrb
    -- `b+30..37`: reassemble `xi = 2^32 * hi + lo`, rotate into `ret0`, `subI0 += 1`
    obtain ⟨_, fd, hfd, hrd⟩ := elim_loadA0_abs (by rw [hstc]; ps_at hsub, 30) (gl_lt_order_of_le_65536 (by decide)) hrc
    obtain ⟨fe, hfe, hre⟩ := elim_regLin_a0 (by ps_at hsub, 31) hrd
    dsimp only at hre
    obtain ⟨ff, hff, hrf⟩ := elim_regLin_a1 (by ps_at hsub, 32) hre
    dsimp only at hrf
    obtain ⟨_, fg, hfg, hrg⟩ := elim_loadE_abs (by ps_at hsub, 33) (gl_lt_order_of_le_65536 (by decide)) hrf
    dsimp only at hrg
    obtain ⟨fh, hfh, hrh⟩ := elim_eRotate (by ps_at hsub, 34) hrg
    dsimp only at hrh
    obtain ⟨_, fi, hfi, hri⟩ := elim_storeE_abs (by ps_at hsub, 35) (gl_lt_order_of_le_65536 (by decide)) hrh
    dsimp only at hri
    obtain ⟨_, fj, hfj, hrj⟩ := elim_incMem (by ps_at hsub, 36) (by ps_at hsub, 37)
      (gl_lt_order_of_le_65536 (by decide)) hri
    dsimp only at hrj
    have hxiEq :
        ((((sc.mem H4MemLayout.subT0).c0.add (Goldilocks.ofNat 0)).add
          ((Goldilocks.ofNat 4294967295).mul (sc.mem H4MemLayout.subT0).c0)).add
          (Goldilocks.ofNat 0)).add ((Goldilocks.ofNat 1).mul sc.a1) = xi := by
      rw [ht0c, ha1c, gl_regLin_scale_self, gl_regLin_add,
        show (4294967295 + 1) * (xi.toNat / 2 ^ 32) + xi.toNat % 2 ^ 32 = xi.toNat by omega,
        gl_ofNat_toNat]
    have hret_sc : sc.mem H4MemLayout.ret0 = acc := by
      rw [hkeptc _ ⟨chUnchanged_lt_378 (by decide), by decide, by decide, by decide⟩]; exact hret0
    have hi0_sc : (sc.mem H4MemLayout.subI0).c0 = Goldilocks.ofNat i := by
      rw [hkeptc _ ⟨hsubI0_unch, by decide, by decide, by decide⟩]; exact hi0
    have h64c : 64 ≤ k → ChStuckOnTape tape := fun h64 => by
      by_cases hge : ch0.outWords.size ≤ ch0.outPos
      · exact hstuckc.1 hge (by omega)
      · exact hstuckc.2 (by omega) (by omega)
    refine ⟨k, ch1, xi, fj, _, by omega, ?_, rfl, hbasec, h64c, ?_, ?_, ?_, ?_, ?_, hrj⟩
    · dsimp only [sb] at hstepc ⊢; omega
    · dsimp only; rw [mw_eq]; dsimp only [GoldilocksExt5.embed]
      rw [mw_ne (by decide), hi0_sc, show Goldilocks.one = Goldilocks.ofNat 1 from rfl, gl_ofNat_add]
    · dsimp only; rw [mw_ne (by decide), mw_eq, hret_sc, hxiEq]
    · exact chMemInv_mem_congr hchc (by dsimp only; omega) (fun a ha => by
        dsimp only; rw [mw_ne (by intro h; subst h; exact ha hsubI0_unch),
          mw_ne (by intro h; subst h; exact ha (chUnchanged_lt_378 (by decide)))])
    · exact b2NextHOk_preserved hnextc (by dsimp only; omega)
        (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide)])
    · intro a ha; dsimp only; rw [mw_ne ha.2.2.2.2.1, mw_ne ha.2.1, hkeptc a ⟨ha.1, ha.2.2.1, ha.2.2.2.1, ha.2.2.2.2.2⟩]
  -- Shared 5-coordinate loop from `b + 3` once flushed:
  have h5coords : ∀ {f3 : Nat} {chF : V7Challenger} {s3 : FsmState},
      s3.st = pcs.chSampExt5 + 3 →
      s.step < s3.step →
      chF = chFlushWith blake2bWhirOracle (pend.apply chBase) →
      s3.mem H4MemLayout.constZero = GoldilocksExt5.zero →
      s3.mem H4MemLayout.constExtX2 = constExtX2Val →
      B2NextHOk s3 →
      ChMemInv chF .empty s3 →
      (s3.mem H4MemLayout.raL0).c0 = Goldilocks.ofNat retSt →
      MemKept s.mem s3.mem (fun a => ChUnchanged a ∧ a ≠ H4MemLayout.ret0 ∧ a ≠ H4MemLayout.raL1 ∧
        a ≠ H4MemLayout.raL2 ∧ a ≠ H4MemLayout.subI0 ∧ a ≠ H4MemLayout.subI2 ∧
        a ≠ H4MemLayout.subT0 ∧ a ≠ H4MemLayout.subT1 ∧ a ≠ H4MemLayout.subT2 ∧
        a ≠ H4MemLayout.tmpSt) →
      runWhirVerFsmFuel table pubIo memSize tape f3 s3 = some true →
      ∃ (ch' : V7Challenger) (x : GoldilocksExt5) (f' : Nat) (s' : FsmState),
        f' < f3 ∧ s.step < s'.step ∧ s'.st = retSt ∧
        (sampleChallengeExt5With blake2bWhirOracle (pend.apply chBase) = some (ch', x) ∨
          ChStuckOnTape tape) ∧
        s'.mem H4MemLayout.ret0 = x ∧
        ChMemInv ch' .empty s' ∧
        B2NextHOk s' ∧
        MemKept s.mem s'.mem (fun a => ChUnchanged a ∧ a ≠ H4MemLayout.ret0 ∧ a ≠ H4MemLayout.raL1 ∧
          a ≠ H4MemLayout.raL2 ∧ a ≠ H4MemLayout.subI0 ∧ a ≠ H4MemLayout.subI2 ∧
          a ≠ H4MemLayout.subT0 ∧ a ≠ H4MemLayout.subT1 ∧ a ≠ H4MemLayout.subT2 ∧
          a ≠ H4MemLayout.tmpSt) ∧
        runWhirVerFsmFuel table pubIo memSize tape f' s' = some true := by
    intro f3 chF s3 hst3 hstep3 hchEq hz3 hx2_3 hnext3 hch3 hra3 hkept3 hr3
    obtain ⟨_, fa, hfa, hra'⟩ := elim_storeImm_abs (by rw [hst3]; ps_at hsub, 3) (gl_lt_order_of_le_65536 (by decide)) hr3
    obtain ⟨_, fb, hfb, hrb⟩ := elim_loadE_abs (by ps_at hsub, 4) (gl_lt_order_of_le_65536 (by decide)) hra'
    dsimp only at hrb
    obtain ⟨_, fc, hfc, hrc⟩ := elim_storeE_abs (by ps_at hsub, 5) (gl_lt_order_of_le_65536 (by decide)) hrb
    dsimp only at hrc
    have hflIdem : chFlushWith blake2bWhirOracle chF = chF := by
      unfold chFlushWith; rw [hch3.2.2.1]; rfl
    have hbaseEq0 : chSampleBaseAuxWith blake2bWhirOracle 64 (pend.apply chBase) =
        chSampleBaseAuxWith blake2bWhirOracle 64 chF := by
      unfold chSampleBaseAuxWith
      rw [chSampleU64With_congr_flush blake2bWhirOracle (hchEq.symm.trans hflIdem.symm)]
    -- Unroll 5 coordinates cleanly:
    obtain ⟨k0, ch1, x0, f0, s0, hf0, hstep0, hst0, hb0, hn0, hi0_0, hr0_0, hch0, hnext0, hk0, hrun0⟩ :=
      hone (i := 0) (ch0 := chF) (acc := GoldilocksExt5.zero) (by decide) rfl
        (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), hx2_3])
        (b2NextHOk_preserved hnext3 (by dsimp only; omega) (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide)]))
        (chMemInv_mem_congr hch3 (by dsimp only; omega) (fun a ha => by
          dsimp only; rw [mw_ne (by intro h; subst h; exact ha (chUnchanged_lt_378 (by decide))),
            mw_ne (by intro h; subst h; exact ha hsubI0_unch)]))
        (by dsimp only; rw [mw_ne (by decide), mw_eq]; rfl)
        (by dsimp only; rw [mw_eq, mw_ne (by decide), hz3]) hrc
    obtain ⟨k1, ch2, x1, f1, s1, hf1, hstep1, hst1, hb1, hn1, hi0_1, hr0_1, hch1, hnext1, hk1, hrun1⟩ :=
      hone (i := 1) (by decide) hst0
        (by rw [hk0 _ ⟨chUnchanged_lt_378 (by decide), by decide, by decide, by decide, by decide, by decide⟩]; dsimp only; rw [mw_ne (by decide), mw_ne (by decide), hx2_3])
        hnext0 hch0 hi0_0 hr0_0 hrun0
    obtain ⟨k2, ch3, x2, f2, s2, hf2, hstep2, hst2, hb2, hn2, hi0_2, hr0_2, hch2, hnext2, hk2, hrun2⟩ :=
      hone (i := 2) (by decide) hst1
        (by rw [hk1 _ ⟨chUnchanged_lt_378 (by decide), by decide, by decide, by decide, by decide, by decide⟩,
              hk0 _ ⟨chUnchanged_lt_378 (by decide), by decide, by decide, by decide, by decide, by decide⟩]; dsimp only; rw [mw_ne (by decide), mw_ne (by decide), hx2_3])
        hnext1 hch1 hi0_1 hr0_1 hrun1
    obtain ⟨k3, ch4, x3, f4, s4, hf4, hstep4, hst4, hb3, hn3, hi0_3, hr0_3, hch4, hnext4, hk3, hrun4⟩ :=
      hone (i := 3) (by decide) hst2
        (by rw [hk2 _ ⟨chUnchanged_lt_378 (by decide), by decide, by decide, by decide, by decide, by decide⟩,
              hk1 _ ⟨chUnchanged_lt_378 (by decide), by decide, by decide, by decide, by decide, by decide⟩,
              hk0 _ ⟨chUnchanged_lt_378 (by decide), by decide, by decide, by decide, by decide, by decide⟩]; dsimp only; rw [mw_ne (by decide), mw_ne (by decide), hx2_3])
        hnext2 hch2 hi0_2 hr0_2 hrun2
    obtain ⟨k4, ch5, x4, f5, s5, hf5, hstep5, hst5, hb4, hn4, hi0_4, hr0_4, hch5, hnext5, hk4, hrun5⟩ :=
      hone (i := 4) (by decide) hst4
        (by rw [hk3 _ ⟨chUnchanged_lt_378 (by decide), by decide, by decide, by decide, by decide, by decide⟩,
              hk2 _ ⟨chUnchanged_lt_378 (by decide), by decide, by decide, by decide, by decide, by decide⟩,
              hk1 _ ⟨chUnchanged_lt_378 (by decide), by decide, by decide, by decide, by decide, by decide⟩,
              hk0 _ ⟨chUnchanged_lt_378 (by decide), by decide, by decide, by decide, by decide, by decide⟩]; dsimp only; rw [mw_ne (by decide), mw_ne (by decide), hx2_3])
        hnext4 hch4 hi0_3 hr0_3 hrun4
    -- Loop exit (`subI0 = 5`) and return via `raL0`:
    obtain ⟨_, f6, hf6, hr6⟩ := elim_loadA0_abs (by rw [hst5]; ps_at hsub, 6) (gl_lt_order_of_le_65536 (by decide)) hrun5
    obtain ⟨f7, hf7, hr7⟩ := elim_brEq_taken (by ps_at hsub, 7) (by omega) hi0_4 hr6
    dsimp only at hr7
    obtain ⟨_, f8, hf8, hr8⟩ := elim_ret (by ps_at hsub, 38) (by ps_at hsub, 39)
      (gl_lt_order_of_le_65536 (by decide)) hr7
    dsimp only at hr8
    have hdisj : sampleChallengeExt5With blake2bWhirOracle (pend.apply chBase) =
        some (ch5, ⟨x0, x1, x2, x3, x4⟩) ∨ ChStuckOnTape tape := by
      by_cases h64 : k0 < 64 ∧ k1 < 64 ∧ k2 < 64 ∧ k3 < 64 ∧ k4 < 64
      · left
        have hb0' := chSampleBaseAuxWith_mono (M := 64) (by omega) hb0
        have hb1' := chSampleBaseAuxWith_mono (M := 64) (by omega) hb1
        have hb2' := chSampleBaseAuxWith_mono (M := 64) (by omega) hb2
        have hb3' := chSampleBaseAuxWith_mono (M := 64) (by omega) hb3
        have hb4' := chSampleBaseAuxWith_mono (M := 64) (by omega) hb4
        unfold sampleChallengeExt5With chSampleExt5AuxWith sampleFuel
        rw [hbaseEq0, hb0']; dsimp only
        rw [hb1']; dsimp only
        rw [hb2']; dsimp only
        rw [hb3']; dsimp only
        rw [hb4']
      · right
        by_cases h0 : 64 ≤ k0
        · exact hn0 h0
        · by_cases h1 : 64 ≤ k1
          · exact hn1 h1
          · by_cases h2 : 64 ≤ k2
            · exact hn2 h2
            · by_cases h3 : 64 ≤ k3
              · exact hn3 h3
              · exact hn4 (by omega)
    have hkeep5 : ∀ a, ChUnchanged a → a ≠ H4MemLayout.ret0 → a ≠ H4MemLayout.raL1 →
        a ≠ H4MemLayout.raL2 → a ≠ H4MemLayout.subI0 → a ≠ H4MemLayout.subT0 →
        s5.mem a = s3.mem a := fun a h1 h2 h3 h4 h5 h6 => by
      rw [hk4 a ⟨h1, h2, h3, h4, h5, h6⟩, hk3 a ⟨h1, h2, h3, h4, h5, h6⟩,
          hk2 a ⟨h1, h2, h3, h4, h5, h6⟩, hk1 a ⟨h1, h2, h3, h4, h5, h6⟩,
          hk0 a ⟨h1, h2, h3, h4, h5, h6⟩]; dsimp only
      rw [mw_ne h2, mw_ne h5]
    refine ⟨ch5, ⟨x0, x1, x2, x3, x4⟩, f8, _, by omega, ?_, ?_, hdisj, ?_, ?_, ?_, ?_, hr8⟩
    · dsimp only at hstep0 hstep1 hstep2 hstep4 hstep5 ⊢; omega
    · dsimp only
      rw [hkeep5 _ (chUnchanged_lt_378 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide),
        hra3, gl_toNat_ofNat_lt hret]
    · exact hr0_4
    · exact chMemInv_mem_congr hch5 (by dsimp only; omega) (fun _ _ => rfl)
    · exact b2NextHOk_preserved hnext5 (by dsimp only; omega) rfl
    · intro a ha; dsimp only
      rw [hkeep5 a ha.1 ha.2.1 ha.2.2.1 ha.2.2.2.1 ha.2.2.2.2.1 ha.2.2.2.2.2.2.1, hkept3 a ha]
  -- Entry (`b + 0..2`): flush if `chPendCnt ≠ 0`
  obtain ⟨_, f1, hf1, hr1⟩ := elim_loadA0_abs (by rw [hst]; ps_at hsub, 0) (gl_lt_order_of_le_65536 (by decide)) hrun
  cases pend with
  | empty =>
    obtain ⟨f2, hf2, hr2⟩ := elim_brEq_taken (by ps_at hsub, 1) (by omega) hch.2.2.2.2.2.2.2.2.1 hr1
    dsimp only at hr2
    let s2 : FsmState := { s with step := s.step + 1 + 1, st := pcs.chSampExt5 + 3, a0 := (s.mem H4MemLayout.chPendCnt).c0 }
    obtain ⟨ch', x, f', s', hf', hstep', hst', hdisj', hret', hch', hnext', hkept', hr'⟩ :=
      h5coords (s3 := s2) rfl (by dsimp only [s2]; omega)
        (by unfold chFlushWith ChPend.apply; rw [hch.2.2.1]; rfl)
        hzero hx2 (b2NextHOk_preserved hnext (by dsimp only [s2]; omega) rfl)
        (chMemInv_mem_congr hch (by dsimp only [s2]; omega) (fun _ _ => rfl))
        hra (fun _ _ => rfl) hr2
    exact ⟨trivial, ch', x, f', s', by omega, hstep', hst', hdisj', hret', hch', hnext', hkept', hr'⟩
  | one ws0 =>
    obtain ⟨f2, hf2, hr2⟩ := elim_brEq_notTaken (by ps_at hsub, 1) (by omega)
      (by rw [hch.2.2.2.2.2.2.2.2.1]; exact gl_ofNat_ne_of_ne (a := 1) (b := 0) (by decide) (by decide) (by decide)) hr1
    dsimp only at hr2
    obtain ⟨_, f3, hf3, hr3⟩ := elim_storeImm_abs (by ps_at hsub, 2) (gl_lt_order_of_le_65536 (by decide)) hr2
    dsimp only at hr3
    obtain ⟨hcan, f4, s4, hf4, hstep4, hst4, hch4, hnext4, hkept4, hr4⟩ :=
      sub_chFlushRaw_spec hfl hpack hunp hz1 hz08 hz9 hz18 rfl
        (by dsimp only; rw [mw_ne (by decide), hx2])
        (b2NextHOk_preserved hnext (by dsimp only; omega) (by dsimp only; rw [mw_ne (by decide)]))
        (chMemInv_mem_congr hch (by dsimp only; omega) (fun a ha => by
          dsimp only; rw [mw_ne (by intro h; subst h; exact ha (chUnchanged_lt_378 (by decide)))]))
        (by dsimp only; rw [mw_eq]; rfl) (by omega) hpcsFl hpcsU hr3
    obtain ⟨ch', x, f', s', hf', hstep', hst', hdisj', hret', hch', hnext', hkept', hr'⟩ :=
      h5coords hst4 (by dsimp only at hstep4; omega) rfl
        (by rw [hkept4 _ ⟨chUnchanged_lt_378 (by decide), by decide, by decide, by decide, by decide, by decide, by decide⟩]; dsimp only; rw [mw_ne (by decide), hzero])
        (by rw [hkept4 _ ⟨chUnchanged_lt_378 (by decide), by decide, by decide, by decide, by decide, by decide, by decide⟩]; dsimp only; rw [mw_ne (by decide), hx2])
        hnext4 hch4
        (by rw [hkept4 _ ⟨chUnchanged_lt_378 (by decide), by decide, by decide, by decide, by decide, by decide, by decide⟩]; dsimp only; rw [mw_ne (by decide), hra])
        (fun a ha => by rw [hkept4 a ⟨ha.1, ha.2.2.2.1, ha.2.2.2.2.2.1, ha.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.2.2⟩]; dsimp only; rw [mw_ne ha.2.2.1])
        hr4
    exact ⟨hcan, ch', x, f', s', by omega, hstep', hst', hdisj', hret', hch', hnext', hkept', hr'⟩
  | two ws0 ws1 =>
    obtain ⟨f2, hf2, hr2⟩ := elim_brEq_notTaken (by ps_at hsub, 1) (by omega)
      (by rw [hch.2.2.2.2.2.2.2.2.1]; exact gl_ofNat_ne_of_ne (a := 2) (b := 0) (by decide) (by decide) (by decide)) hr1
    dsimp only at hr2
    obtain ⟨_, f3, hf3, hr3⟩ := elim_storeImm_abs (by ps_at hsub, 2) (gl_lt_order_of_le_65536 (by decide)) hr2
    dsimp only at hr3
    obtain ⟨hcan, f4, s4, hf4, hstep4, hst4, hch4, hnext4, hkept4, hr4⟩ :=
      sub_chFlushRaw_spec hfl hpack hunp hz1 hz08 hz9 hz18 rfl
        (by dsimp only; rw [mw_ne (by decide), hx2])
        (b2NextHOk_preserved hnext (by dsimp only; omega) (by dsimp only; rw [mw_ne (by decide)]))
        (chMemInv_mem_congr hch (by dsimp only; omega) (fun a ha => by
          dsimp only; rw [mw_ne (by intro h; subst h; exact ha (chUnchanged_lt_378 (by decide)))]))
        (by dsimp only; rw [mw_eq]; rfl) (by omega) hpcsFl hpcsU hr3
    obtain ⟨ch', x, f', s', hf', hstep', hst', hdisj', hret', hch', hnext', hkept', hr'⟩ :=
      h5coords hst4 (by dsimp only at hstep4; omega) rfl
        (by rw [hkept4 _ ⟨chUnchanged_lt_378 (by decide), by decide, by decide, by decide, by decide, by decide, by decide⟩]; dsimp only; rw [mw_ne (by decide), hzero])
        (by rw [hkept4 _ ⟨chUnchanged_lt_378 (by decide), by decide, by decide, by decide, by decide, by decide, by decide⟩]; dsimp only; rw [mw_ne (by decide), hx2])
        hnext4 hch4
        (by rw [hkept4 _ ⟨chUnchanged_lt_378 (by decide), by decide, by decide, by decide, by decide, by decide, by decide⟩]; dsimp only; rw [mw_ne (by decide), hra])
        (fun a ha => by rw [hkept4 a ⟨ha.1, ha.2.2.2.1, ha.2.2.2.2.2.1, ha.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.2.2⟩]; dsimp only; rw [mw_ne ha.2.2.1])
        hr4
    exact ⟨hcan, ch', x, f', s', by omega, hstep', hst', hdisj', hret', hch', hnext', hkept', hr'⟩


end SampleChSubs

end Cryptix.CertiWHIR.Exec.WhirVerSchedule

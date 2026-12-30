import CryptixProofs.CertiWHIR.Exec.Hop3Rom.Blake2bPushAlgebra

/-!
# Certified BLAKE2b-512 Byte Push Streamer (`Blake2bPushByte`)

Certifies `sub_b2_push_byte` (`104` instrs, `21866..21970`), `emitPushS12FourBytes` (`28` instrs),
`emitPuwUnalignedLimb` (`46` instrs), and `emitB2PushByteImm` (`7` instrs) under `B2StreamInv`.
-/

set_option autoImplicit false

namespace Cryptix.CertiWHIR.Exec.Hop3Rom

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Blake2b
  Cryptix.CertiFRI.P3.LittleEndian Cryptix.CertiFRI.P3.V7
  Cryptix.CertiFRI.P3.GoldilocksExt5
  Cryptix.CertiWHIR Cryptix.CertiWHIR.Ext5Air Cryptix.CertiWHIR.Blake2b512Air
  Cryptix.CertiWHIR.Hop4Air Cryptix.CertiWHIR.Hop3Air
  Cryptix.CertiWHIR.Exec.Ext5AirSound Cryptix.CertiWHIR.Exec.Hop4AirSound

section PushProofs

variable {prog : Array VmInstr} {pubIo : PubIoMap} {memSize : Nat} {tape : VmTape}

private theorem ofNat_succ_sub_one (n : Nat) (hn : n + 1 < Goldilocks.order) :
    (Goldilocks.ofNat (n + 1)).sub (Goldilocks.ofNat 1) = Goldilocks.ofNat n := by
  apply gl_eq_of_toNat_eq
  have h1 : (1 : Nat) < Goldilocks.order := by rw [gl_order_val]; decide
  rw [gl_sub_toNat_of_le (by rw [gl_toNat_ofNat_of_lt h1, gl_toNat_ofNat_of_lt hn]; omega),
      gl_toNat_ofNat_of_lt hn, gl_toNat_ofNat_of_lt h1, gl_toNat_ofNat_of_lt (by omega)]
  omega

/-- Standalone algebraic finish lemma for `sub_b2_push_byte` (`B2StreamInv` after appending byte `b`). -/
private theorem b2StreamInv_pushByte_finish
    (tape : VmTape) (memN memF : Nat → GoldilocksExt5) (domId b nf' rem' : Nat) (bs : List UInt8)
    (hdom : domId < numBlake2bDomains) (hb : b < 256) (hLen : bs.length + 1 < 2 ^ 32)
    (hremLt : rem' < 128) (hlenEq : bs.length = 128 * nf' + rem')
    (hnfNext : b2NumFull (bs.length + 1) = nf')
    (hNTot : memN Ram.BLK_TOTAL_BYTES = GoldilocksExt5.embed (Goldilocks.ofNat bs.length))
    (hNIsF : memN Ram.BLK_IS_FIRST = GoldilocksExt5.embed (Goldilocks.ofNat (if nf' = 0 then 1 else 0)))
    (hNDom : if nf' = 0 then memN Ram.BLK_DOM_OR_HPREV = GoldilocksExt5.embed (Goldilocks.ofNat domId)
      else tape.b2Table (memN Ram.BLK_DOM_OR_HPREV).c0.toNat =
        (chainBlocks (blake2bDomainH0 domId) (fun i => bytesBlock ⟨bs.toArray⟩ (128 * i)) 0 0 0 nf').1)
    (hNWidx : memN Ram.BLK_WORD_IDX = GoldilocksExt5.embed (Goldilocks.ofNat (rem' / 8)))
    (hNWlt : ∀ w < rem' / 8, memN (Ram.BLK_W + w) = u64AsWordCell (blockWord (bytesBlock ⟨bs.toArray⟩ (128 * nf')) w))
    (hNWge : ∀ w, rem' / 8 ≤ w → w < 16 → memN (Ram.BLK_W + w) = GoldilocksExt5.zero)
    (hNLo : memN Ram.BLK_CUR_LO = GoldilocksExt5.embed (Goldilocks.ofNat ((blockWord (bytesBlock ⟨bs.toArray⟩ (128 * nf')) (rem' / 8)).toNat % 2 ^ 32)))
    (hNHi : memN Ram.BLK_CUR_HI = GoldilocksExt5.embed (Goldilocks.ofNat ((blockWord (bytesBlock ⟨bs.toArray⟩ (128 * nf')) (rem' / 8)).toNat / 2 ^ 32)))
    (hNBiw : memN Ram.BLK_BYTE_IN_WORD = GoldilocksExt5.embed (Goldilocks.ofNat (rem' % 8)))
    (hNTmp : memN Ram.BLK_TMP = GoldilocksExt5.embed (Goldilocks.ofNat (if rem' % 8 < 4 then 0 else 1)))
    (hNMul : memN Ram.BLK_BYTE_MUL = GoldilocksExt5.embed (Goldilocks.ofNat (256 ^ ((rem' % 8) % 4))))
    (hFTot : memF Ram.BLK_TOTAL_BYTES = GoldilocksExt5.embed (Goldilocks.ofNat (bs.length + 1)))
    (hFIsF : memF Ram.BLK_IS_FIRST = memN Ram.BLK_IS_FIRST)
    (hFDom : memF Ram.BLK_DOM_OR_HPREV = memN Ram.BLK_DOM_OR_HPREV)
    (hFWidx : memF Ram.BLK_WORD_IDX = GoldilocksExt5.embed (Goldilocks.ofNat (if rem' % 8 = 7 then rem' / 8 + 1 else rem' / 8)))
    (hFBiw : memF Ram.BLK_BYTE_IN_WORD = GoldilocksExt5.embed (Goldilocks.ofNat ((rem' % 8 + 1) % 8)))
    (hFTmp : memF Ram.BLK_TMP = GoldilocksExt5.embed (Goldilocks.ofNat (if (rem' % 8 + 1) % 8 < 4 then 0 else 1)))
    (hFMul : memF Ram.BLK_BYTE_MUL = GoldilocksExt5.embed (Goldilocks.ofNat (256 ^ (((rem' % 8 + 1) % 8) % 4))))
    (hFLo : memF Ram.BLK_CUR_LO = GoldilocksExt5.embed (Goldilocks.ofNat (
      if rem' % 8 = 7 then 0 else if rem' % 8 < 4 then (memN Ram.BLK_CUR_LO).c0.toNat + b * 256 ^ (rem' % 8)
      else (memN Ram.BLK_CUR_LO).c0.toNat)))
    (hFHi : memF Ram.BLK_CUR_HI = GoldilocksExt5.embed (Goldilocks.ofNat (
      if rem' % 8 = 7 then 0 else if rem' % 8 < 4 then (memN Ram.BLK_CUR_HI).c0.toNat
      else (memN Ram.BLK_CUR_HI).c0.toNat + b * 256 ^ (rem' % 8 - 4))))
    (hFW : ∀ w < 16, memF (Ram.BLK_W + w) =
      if rem' % 8 = 7 ∧ w = rem' / 8 then
        ⟨(memN Ram.BLK_CUR_LO).c0,
         Goldilocks.ofNat ((memN Ram.BLK_CUR_HI).c0.toNat + b * 256 ^ 3),
         Goldilocks.zero, Goldilocks.zero, Goldilocks.zero⟩
      else memN (Ram.BLK_W + w)) :
    B2StreamInv tape memF domId (bs ++ [UInt8.ofNat b]) := by
  set nf0 := b2NumFull bs.length
  set rem0 := bs.length - 128 * nf0
  by_cases hsameNf : nf' = nf0
  · subst hsameNf
    have hremEq : rem' = rem0 := by omega
    subst hremEq
    have hInvN : B2StreamInv tape memN domId bs := by
      unfold B2StreamInv; dsimp only
      refine ⟨hdom, by omega, hNTot, hNIsF, hNDom, hNWidx, hNBiw, hNTmp, hNMul,
        hNWlt, hNWge, ?_⟩
      have hlt16' : (bs.length - 128 * b2NumFull bs.length) / 8 < 16 := by omega
      rw [ite_eq_left_of_eq_true _ _ (eq_true hlt16')]
      exact ⟨hNLo, hNHi⟩
    exact b2StreamInv_append_byte_in_buf hb hLen hInvN (by omega) hFTot hFIsF hFDom
      hFWidx hFBiw hFTmp hFMul hFLo hFHi hFW
  · have hle : bs.length ≤ 128 * nf0 + 128 := by unfold nf0 b2NumFull; split <;> omega
    have hge : 128 * nf0 ≤ bs.length := by unfold nf0 b2NumFull; split <;> omega
    have hremZ : rem' = 0 := by omega
    have hbiwZ : rem' % 8 = 0 := by omega
    have hwidxZ : rem' / 8 = 0 := by omega
    have hnfPos : nf' ≠ 0 := by omega
    have hlen' : (bs ++ [UInt8.ofNat b]).length = bs.length + 1 := by simp
    have hChainEq : ∀ i < nf',
        bytesBlock ⟨(bs ++ [UInt8.ofNat b]).toArray⟩ (128 * i) =
        bytesBlock ⟨bs.toArray⟩ (128 * i) := fun i hi =>
      bytesBlock_append_prefix bs [UInt8.ofNat b] i (by omega)
    have hLoZ : (memN Ram.BLK_CUR_LO).c0.toNat = 0 := by
      have hz0 : blockWord (bytesBlock ⟨bs.toArray⟩ (128 * nf')) 0 = 0 := by
        rw [blockWord_bytesBlock _ _ _ (by decide)]; exact word64_zero_of_ge (by omega)
      rw [hNLo, hwidxZ, hz0]; rfl
    have hHiZ : (memN Ram.BLK_CUR_HI).c0.toNat = 0 := by
      have hz0 : blockWord (bytesBlock ⟨bs.toArray⟩ (128 * nf')) 0 = 0 := by
        rw [blockWord_bytesBlock _ _ _ (by decide)]; exact word64_zero_of_ge (by omega)
      rw [hNHi, hwidxZ, hz0]; rfl
    have hW0 : (blockWord (bytesBlock ⟨(bs ++ [UInt8.ofNat b]).toArray⟩ (128 * nf')) 0).toNat = b := by
      rw [blockWord_bytesBlock _ _ _ (by decide)]
      have hwh := word64_append_one_here bs (UInt8.ofNat b) (128 * nf' + 8 * 0) 0 (by omega) (by decide)
      have hz0 : word64 ⟨bs.toArray⟩ (128 * nf' + 8 * 0) = 0 := word64_zero_of_ge (by omega)
      have hbt : (UInt8.ofNat b).toNat = b := by change b % 256 = b; exact Nat.mod_eq_of_lt hb
      rw [hz0, hbt, UInt64.toNat_zero, Nat.zero_add, Nat.pow_zero, Nat.mul_one] at hwh; exact hwh.1
    unfold B2StreamInv; dsimp only
    have hnf' : b2NumFull (bs ++ [UInt8.ofNat b]).length = nf' := by rw [hlen']; exact hnfNext
    have hrem1 : (bs ++ [UInt8.ofNat b]).length - 128 * nf' = 1 := by rw [hlen']; omega
    rw [hnf', hrem1, hlen']
    refine ⟨hdom, hLen, hFTot, by rw [hFIsF, hNIsF], ?_,
      by rw [hbiwZ, hwidxZ] at hFWidx; exact hFWidx,
      by rw [hbiwZ] at hFBiw; exact hFBiw,
      by rw [hbiwZ] at hFTmp; exact hFTmp,
      by rw [hbiwZ] at hFMul; exact hFMul,
      fun w hw => by omega,
      fun w _ hw2 => by
        rw [hFW w hw2]; simp only [hbiwZ, OfNat.zero_ne_ofNat, false_and, ↓reduceIte]
        exact hNWge w (by omega) hw2, ?_⟩
    · simp only [hnfPos, ↓reduceIte] at hNDom ⊢
      rw [hFDom, hNDom]
      exact congrArg Prod.fst (chainBlocks_congr (blake2bDomainH0 domId) _ _ 0 0 0 nf'
        (fun i hi => by rw [Nat.zero_add]; exact (hChainEq i hi).symm))
    · rw [show (1 : Nat) / 8 = 0 from rfl, ite_eq_left_of_eq_true _ _ (eq_true (by decide : 0 < 16)), hW0,
          hFLo, hFHi, hLoZ, hHiZ, hbiwZ]
      exact ⟨by rw [Nat.mod_eq_of_lt (by omega)]; simp, by rw [Nat.div_eq_of_lt (by omega)]; simp⟩

/-- Pure algebraic helper advancing `chainBlocks` across one full 128-byte non-final flush. -/
private theorem b2_chainBlocks_flush_step {tape : VmTape} {mem : Nat → GoldilocksExt5}
    {domId : Nat} {bs : List UInt8}
    (hdom : domId < numBlake2bDomains) (hLen : bs.length + 1 < 2 ^ 32)
    (hlenEq : bs.length = 128 * (b2NumFull bs.length + 1))
    (hDP : if b2NumFull bs.length = 0 then
        mem Ram.BLK_DOM_OR_HPREV = GoldilocksExt5.embed (Goldilocks.ofNat domId)
      else
        tape.b2Table (mem Ram.BLK_DOM_OR_HPREV).c0.toNat =
          (chainBlocks (blake2bDomainH0 domId) (fun i => bytesBlock ⟨bs.toArray⟩ (128 * i)) 0 0 0 (b2NumFull bs.length)).1) :
    Blake2b.compress
      (if decide (b2NumFull bs.length = 0) = true then
        blake2bDomainH0 (mem Ram.BLK_DOM_OR_HPREV).c0.toNat
       else tape.b2Table (mem Ram.BLK_DOM_OR_HPREV).c0.toNat)
      (bytesBlock ⟨bs.toArray⟩ (128 * b2NumFull bs.length))
      (128 * (b2NumFull bs.length + 1)).toUInt64 0 false =
    (chainBlocks (blake2bDomainH0 domId) (fun i => bytesBlock ⟨bs.toArray⟩ (128 * i)) 0 0 0 (b2NumFull bs.length + 1)).1 := by
  set nf0 := b2NumFull bs.length
  rw [chainBlocks_split_last]
  have hct := chainBlocks_tLo (blake2bDomainH0 domId) (fun i => bytesBlock ⟨bs.toArray⟩ (128 * i)) 0 nf0 (by omega)
  rcases hcb : chainBlocks (blake2bDomainH0 domId) (fun i => bytesBlock ⟨bs.toArray⟩ (128 * i)) 0 0 0 nf0 with ⟨h1, t1, t2⟩
  rw [hcb] at hct; simp only [Prod.mk.injEq] at hct; rcases hct with ⟨rfl, rfl⟩
  dsimp only
  have h128 : (128 : UInt64) = (128 : Nat).toUInt64 := rfl
  rw [h128, addCounter_u32 (128 * nf0) 128 (by omega)]
  have hadd : 128 * nf0 + 128 = 128 * (nf0 + 1) := by omega
  simp only [hadd]
  by_cases h0 : nf0 = 0
  · have hD0 : mem Ram.BLK_DOM_OR_HPREV = GoldilocksExt5.embed (Goldilocks.ofNat domId) := by
      simpa [nf0, h0] using hDP
    have hD7 : (mem Ram.BLK_DOM_OR_HPREV).c0.toNat = domId := by
      rw [hD0]; dsimp only [GoldilocksExt5.embed]
      exact gl_toNat_ofNat_of_lt (by rw [gl_order_val]; dsimp only [numBlake2bDomains] at hdom; omega)
    rw [h0] at hcb ⊢
    simp only [decide_true, ↓reduceIte, hD7]
    simp [chainBlocks] at hcb; rcases hcb with ⟨rfl, _, _⟩; rfl
  · have hD0 : tape.b2Table (mem Ram.BLK_DOM_OR_HPREV).c0.toNat =
        (chainBlocks (blake2bDomainH0 domId) (fun i => bytesBlock ⟨bs.toArray⟩ (128 * i)) 0 0 0 nf0).1 := by
      simpa [nf0, h0] using hDP
    simp only [decide_eq_false h0, Bool.false_eq_true, ↓reduceIte, hD0, hcb, Nat.zero_add]

/-- Tiny setup helper for `exec_pushByte_flush_pre`: runs `pc + 6 .. pc + 28` up to `jal flushPc`. -/
private theorem exec_pushByte_flush_setup {pc flushPc retPc sp b : Nat}
    (_hpcOrd : pc + 104 < Goldilocks.order) (hflushOrd : flushPc + 111 < Goldilocks.order)
    (hspLo : Ram.CALL_STACK_BASE ≤ sp) (hspHi : sp + 4 < Ram.CALL_STACK_BASE + 32)
    (hcPushRa : CodeAt prog (pc + 6) emitPushRa)
    (hcFlPreS : CodeAt prog (pc + 20) (emitSetReg 1 0))
    (hcFlCall : CodeAt prog (pc + 22)
      [insLoadMem Ram.ARG0, insStoreMem StdRam.S15,
       insMoviNat 0, insExt5FromR0, insStoreMem Ram.B2_S0, insJal flushPc]) :
    ExecLeadsP prog pubIo memSize tape (pc + 6) flushPc
      (fun st => st.r3 = Goldilocks.ofNat retPc ∧
        st.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        st.mem Ram.ARG0 = GoldilocksExt5.embed (Goldilocks.ofNat b))
      (fun st0 st7 =>
        st7.r3 = Goldilocks.ofNat (pc + 28) ∧
        st7.mem = memWrite (memWrite (memWrite (memWrite st0.mem
          Ram.SP (GoldilocksExt5.embed (Goldilocks.ofNat (sp + 1))))
          sp (GoldilocksExt5.embed (Goldilocks.ofNat retPc)))
          StdRam.S15 (GoldilocksExt5.embed (Goldilocks.ofNat b)))
          Ram.B2_S0 (GoldilocksExt5.embed (Goldilocks.ofNat 0))) := by
  intro fuel st0 hpc ⟨hr3, hSP, hArg0⟩ hrun0
  obtain ⟨fb0, stb0, hfb0, hsb0, hpcb0, hqb0, hrunb0⟩ :=
    exec_emitPushRa_at (pc := pc + 6) (sp := sp) (retPc := retPc) hspLo (by clear * - hspHi; omega) hcPushRa
      fuel st0 hpc ⟨hr3, hSP⟩ hrun0
  obtain ⟨fb1, stb1, hfb1, hsb1, hpcb1, hqb1, hrunb1⟩ :=
    exec_emitSetReg_ne0 (pc := pc + 20) (dst := 1) (val := 0) (by decide) (by decide)
      hcFlPreS fb0 stb0 hpcb0 trivial hrunb0
  obtain ⟨fb2, stb2, hfb2, hsb2, hpcb2, ⟨_, hqb2⟩, hrunb2⟩ := exec_loadMem (codeAt_head hcFlCall) fb1 stb1 hpcb1 trivial hrunb1
  obtain ⟨fb3, stb3, hfb3, hsb3, hpcb3, ⟨_, hqb3⟩, hrunb3⟩ := exec_storeMem (codeAt_head (codeAt_tail hcFlCall)) fb2 stb2 hpcb2 trivial hrunb2
  obtain ⟨fb4, stb4, hfb4, hsb4, hpcb4, hqb4, hrunb4⟩ := exec_moviNat 0 (codeAt_head (codeAt_tail (codeAt_tail hcFlCall))) fb3 stb3 hpcb3 trivial hrunb3
  obtain ⟨fb5, stb5, hfb5, hsb5, hpcb5, hqb5, hrunb5⟩ := exec_ext5FromR0 (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hcFlCall)))) fb4 stb4 hpcb4 trivial hrunb4
  obtain ⟨fb6, stb6, hfb6, hsb6, hpcb6, ⟨_, hqb6⟩, hrunb6⟩ := exec_storeMem (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hcFlCall))))) fb5 stb5 hpcb5 trivial hrunb5
  obtain ⟨fb7, stb7, hfb7, hsb7, hpcb7, hqb7, hrunb7⟩ :=
    exec_jal (pc := pc + 27) (target := flushPc) (by clear * - hflushOrd; omega)
      (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hcFlCall))))))
      fb6 stb6 (by clear * - hpcb6; omega) trivial hrunb6
  refine ⟨fb7, stb7,
    by clear * - hfb0 hfb1 hfb2 hfb3 hfb4 hfb5 hfb6 hfb7; omega,
    by clear * - hsb0 hsb1 hsb2 hsb3 hsb4 hsb5 hsb6 hsb7; omega,
    hpcb7, ⟨by rw [hqb7], ?_⟩, hrunb7⟩
  rw [hqb7, hqb6, hqb5, hqb4, hqb3, hqb2, hqb1, hqb0]
  simp [VmState.setReg, zero_add_p (a := Ram.ARG0) (by decide),
    zero_add_p (a := StdRam.S15) (by decide), zero_add_p (a := Ram.B2_S0) (by decide),
    memWrite_ne (show Ram.ARG0 ≠ sp by clear * - hspLo hspHi; dsimp only [Ram.ARG0, Ram.CALL_STACK_BASE] at *; omega),
    memWrite_ne (show Ram.ARG0 ≠ Ram.SP by decide), hArg0]

/-- Part 1 of `exec_pushByte_flush`: push RA, save `ARG0 -> S15`, call `sub_b2_flush_block` (`pc + 6 .. pc + 28`). -/
private theorem exec_pushByte_flush_pre {pc flushPc zeroPc feed8Pc feed5Pc retPc sp domId b : Nat}
    {bs : List UInt8}
    (_hret : retPc < Goldilocks.order) (hpcOrd : pc + 104 < Goldilocks.order)
    (hflushOrd : flushPc + 111 < Goldilocks.order)
    (hzOrd : zeroPc < Goldilocks.order) (hf8Ord : feed8Pc + 100 < Goldilocks.order)
    (hf5Ord : feed5Pc < Goldilocks.order)
    (hspLo : Ram.CALL_STACK_BASE ≤ sp) (hspHi : sp + 4 < Ram.CALL_STACK_BASE + 32)
    (hLen : bs.length + 1 < 2 ^ 32)
    (hrem128 : bs.length - 128 * b2NumFull bs.length = 128)
    (hcPushRa : CodeAt prog (pc + 6) emitPushRa)
    (hcFlPreS : CodeAt prog (pc + 20) (emitSetReg 1 0))
    (hcFlCall : CodeAt prog (pc + 22)
      [insLoadMem Ram.ARG0, insStoreMem StdRam.S15,
       insMoviNat 0, insExt5FromR0, insStoreMem Ram.B2_S0, insJal flushPc])
    (hFlush : CodeAt prog flushPc (emitSubB2FlushBlock flushPc feed8Pc zeroPc))
    (hZero : CodeAt prog zeroPc emitSubB2ZeroBlk)
    (hFeed8 : CodeAt prog feed8Pc (emitSubB2Feed8Pairs feed5Pc))
    (hFeed5 : CodeAt prog feed5Pc emitSubB2Feed5Pairs) :
    ExecLeadsP prog pubIo memSize tape (pc + 6) (pc + 28)
      (fun st => st.r3 = Goldilocks.ofNat retPc ∧
        st.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        st.mem Ram.ARG0 = GoldilocksExt5.embed (Goldilocks.ofNat b) ∧
        8 * ((st.mem Ram.B2_NEXT_H).c0.toNat + 26) + 8 < Goldilocks.order ∧
        B2StreamInv tape st.mem domId bs)
      (fun st0 st1 =>
        let nf0 := b2NumFull bs.length
        st1.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat (sp + 1)) ∧
        st1.mem StdRam.S15 = GoldilocksExt5.embed (Goldilocks.ofNat b) ∧
        st1.mem sp = GoldilocksExt5.embed (Goldilocks.ofNat retPc) ∧
        st1.mem Ram.BLK_TOTAL_BYTES = GoldilocksExt5.embed (Goldilocks.ofNat bs.length) ∧
        st1.mem Ram.BLK_IS_FIRST = GoldilocksExt5.embed (Goldilocks.ofNat 0) ∧
        tape.b2Table (st1.mem Ram.BLK_DOM_OR_HPREV).c0.toNat =
          (chainBlocks (blake2bDomainH0 domId) (fun i => bytesBlock ⟨bs.toArray⟩ (128 * i)) 0 0 0 (nf0 + 1)).1 ∧
        (st1.mem Ram.B2_NEXT_H).c0.toNat ≤ (st0.mem Ram.B2_NEXT_H).c0.toNat + 26 ∧
        (∀ w < 16, st1.mem (Ram.BLK_W + w) = GoldilocksExt5.zero) ∧
        st1.mem Ram.BLK_WORD_IDX = GoldilocksExt5.embed (Goldilocks.ofNat 0) ∧
        st1.mem Ram.BLK_BYTE_IN_WORD = GoldilocksExt5.embed (Goldilocks.ofNat 0) ∧
        st1.mem Ram.BLK_CUR_LO = GoldilocksExt5.embed (Goldilocks.ofNat 0) ∧
        st1.mem Ram.BLK_CUR_HI = GoldilocksExt5.embed (Goldilocks.ofNat 0) ∧
        st1.mem Ram.BLK_TMP = GoldilocksExt5.embed (Goldilocks.ofNat 0) ∧
        st1.mem Ram.BLK_BYTE_MUL = GoldilocksExt5.embed (Goldilocks.ofNat 1) ∧
        MemAgreeOn (fun a => ¬ B2PushByteFootprint sp a) st0.mem st1.mem) := by
  intro fuel st0 hpc ⟨hr3, hSP, hArg0, hhOrd, hInv⟩ hrun0
  set nf0 := b2NumFull bs.length
  have ⟨_, _, hlenEq⟩ := b2NumFull_append_full hrem128
  obtain ⟨fb7, stb7, hfb7, hsb7, hpcb7, ⟨hr3_7, hmb7⟩, hrunb7⟩ :=
    exec_pushByte_flush_setup hpcOrd hflushOrd hspLo hspHi hcPushRa hcFlPreS hcFlCall
      fuel st0 hpc ⟨hr3, hSP, hArg0⟩ hrun0
  clear hcPushRa hcFlPreS hcFlCall hr3 hSP hArg0
  have hspNe : ∀ a, B2StreamFootprint a → a ≠ sp := fun a ha h => b2Stream_not_b2Push_sp hspLo (by clear * - hspHi; omega) a h ha
  have hKeepPre : ∀ a, B2StreamFootprint a → a ≠ Ram.B2_S0 → stb7.mem a = st0.mem a := fun a ha hne => by
    have hneS15 : a ≠ StdRam.S15 := fun h => not_b2StreamFootprint_of_eq (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))))) ha
    have hneSP : a ≠ Ram.SP := fun h => not_b2StreamFootprint_of_eq (Or.inr (Or.inl h)) ha
    rw [hmb7, memWrite_ne hne, memWrite_ne hneS15, memWrite_ne (hspNe a ha), memWrite_ne hneSP]
  have hTB_fp : B2StreamFootprint Ram.BLK_TOTAL_BYTES := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
  have hIF_fp : B2StreamFootprint Ram.BLK_IS_FIRST := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
  have hDP_fp : B2StreamFootprint Ram.BLK_DOM_OR_HPREV := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
  have hBlk0 : ∀ w < 16, stb7.mem (Ram.BLK_W + w) = u64AsWordCell (blockWord (bytesBlock ⟨bs.toArray⟩ (128 * nf0)) w) :=
    fun w hw => by
      rw [hKeepPre (Ram.BLK_W + w) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by clear * - hw; omega, by clear * - hw; omega⟩))))))))))))))))
        (by clear * - hw; dsimp only [Ram.BLK_W, Ram.B2_S0]; omega)]
      exact hInv.2.2.2.2.2.2.2.2.2.1 w (by clear * - hw hrem128; omega)
  have hhOrd7 : 8 * (stb7.mem Ram.B2_NEXT_H).c0.toNat + 8 < Goldilocks.order := by
    rw [hKeepPre Ram.B2_NEXT_H (Or.inl rfl) (by decide)]; clear * - hhOrd; omega
  obtain ⟨fb8, stb8, hfb8, hsb8, hpcb8,
      ⟨_, _, hComp8, _, hDom8, hIsF8, hTot8', hB2N8, hZero8, hSP8', hFr8⟩, hrunb8⟩ :=
    exec_subB2FlushBlock (pc := flushPc) (feed5Pc := feed5Pc) (feed8Pc := feed8Pc) (zeroBlkPc := zeroPc)
      (retPc := pc + 28) (sp := sp + 1) (isFirst := decide (nf0 = 0)) (f0 := false)
      (blk := bytesBlock ⟨bs.toArray⟩ (128 * nf0))
      (by clear * - hpcOrd; omega) hflushOrd hf5Ord (by clear * - hf8Ord; omega) hf8Ord hzOrd
      (by clear * - hspLo; omega) (by clear * - hspHi; omega) hFeed5 hFeed8 hZero hFlush fb7 stb7 hpcb7
      ⟨hr3_7,
       by rw [hmb7, memWrite_ne (by decide), memWrite_ne (by decide),
              memWrite_ne (show Ram.SP ≠ sp by clear * - hspLo hspHi; dsimp only [Ram.SP, Ram.CALL_STACK_BASE] at *; omega), memWrite_same],
       hhOrd7,
       by rw [hKeepPre Ram.BLK_IS_FIRST hIF_fp (by decide), hInv.2.2.2.1]
          by_cases h0 : b2NumFull bs.length = 0 <;> simp [nf0, h0],
       by rw [hmb7, memWrite_same]; rfl,
       hBlk0⟩ hrunb7
  have hSP8 : stb8.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat (sp + 1)) := by
    rw [hSP8', hmb7, memWrite_ne (by decide), memWrite_ne (by decide),
        memWrite_ne (show Ram.SP ≠ sp by clear * - hspLo hspHi; dsimp only [Ram.SP, Ram.CALL_STACK_BASE] at *; omega), memWrite_same]
  have h8_S15 : stb8.mem StdRam.S15 = GoldilocksExt5.embed (Goldilocks.ofNat b) := by
    have hnf8 : StdRam.S15 ≠ Ram.SP ∧ ¬ B2StreamFootprint StdRam.S15 ∧ ¬ (sp + 1 ≤ StdRam.S15 ∧ StdRam.S15 < Ram.CALL_STACK_BASE + 32) :=
      ⟨by decide, not_b2StreamFootprint_of_eq (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))),
       fun ⟨_, h2⟩ => by clear * - h2; dsimp only [StdRam.S15, Ram.CALL_STACK_BASE] at h2; omega⟩
    rw [hFr8 StdRam.S15 hnf8, hmb7, memWrite_ne (by decide), memWrite_same]
  have h8_sp : stb8.mem sp = GoldilocksExt5.embed (Goldilocks.ofNat retPc) := by
    have hnf8 : sp ≠ Ram.SP ∧ ¬ B2StreamFootprint sp ∧ ¬ (sp + 1 ≤ sp ∧ sp < Ram.CALL_STACK_BASE + 32) :=
      ⟨by clear * - hspLo hspHi; dsimp only [Ram.SP, Ram.CALL_STACK_BASE] at *; omega,
       b2Stream_not_b2Push_sp hspLo (by clear * - hspHi; omega) sp rfl, fun ⟨h1, _⟩ => Nat.not_succ_le_self sp h1⟩
    rw [hFr8 sp hnf8, hmb7, memWrite_ne (show sp ≠ Ram.B2_S0 by clear * - hspLo hspHi; dsimp only [Ram.B2_S0, Ram.CALL_STACK_BASE] at *; omega),
        memWrite_ne (show sp ≠ StdRam.S15 by clear * - hspLo hspHi; dsimp only [StdRam.S15, Ram.CALL_STACK_BASE] at *; omega), memWrite_same]
  have hZero8' := hZero8 rfl
  have hChainNext : tape.b2Table (stb8.mem Ram.BLK_DOM_OR_HPREV).c0.toNat =
      (chainBlocks (blake2bDomainH0 domId) (fun i => bytesBlock ⟨bs.toArray⟩ (128 * i)) 0 0 0 (nf0 + 1)).1 := by
    rw [hDom8]; dsimp only [GoldilocksExt5.embed]
    rw [hComp8]
    have hT0 : (stb7.mem Ram.BLK_TOTAL_BYTES).c0.toNat = 128 * (nf0 + 1) := by
      rw [hKeepPre Ram.BLK_TOTAL_BYTES hTB_fp (by decide), hInv.2.2.1]
      dsimp only [GoldilocksExt5.embed]
      rw [gl_toNat_ofNat_of_lt (by clear * - hLen; rw [gl_order_val]; omega), hlenEq]
    have hD7 : stb7.mem Ram.BLK_DOM_OR_HPREV = st0.mem Ram.BLK_DOM_OR_HPREV :=
      hKeepPre Ram.BLK_DOM_OR_HPREV hDP_fp (by decide)
    rw [hT0, hD7]
    exact b2_chainBlocks_flush_step hInv.1 hLen hlenEq hInv.2.2.2.2.1
  have hTot8 : stb8.mem Ram.BLK_TOTAL_BYTES = GoldilocksExt5.embed (Goldilocks.ofNat bs.length) := by
    rw [hTot8', hKeepPre Ram.BLK_TOTAL_BYTES hTB_fp (by decide), hInv.2.2.1]
  have h26Lt : 26 < Goldilocks.order := by rw [gl_order_val]; omega
  have hB2N_le : (stb8.mem Ram.B2_NEXT_H).c0.toNat ≤ (st0.mem Ram.B2_NEXT_H).c0.toNat + 26 := by
    rw [hB2N8]; dsimp only [GoldilocksExt5.embed]
    rw [gl_add_toNat_of_lt (by rw [gl_toNat_ofNat_of_lt h26Lt]; have hord := gl_order_val; clear * - hhOrd7 hord; omega),
      gl_toNat_ofNat_of_lt h26Lt, hKeepPre Ram.B2_NEXT_H (Or.inl rfl) (by decide)]
  refine ⟨fb8, stb8,
    by clear * - hfb7 hfb8; omega,
    by clear * - hsb7 hsb8; omega,
    hpcb8, ⟨hSP8, h8_S15, h8_sp, hTot8, hIsF8, hChainNext, hB2N_le,
      hZero8'.1, hZero8'.2.1, hZero8'.2.2.1, hZero8'.2.2.2.1, hZero8'.2.2.2.2.1,
      hZero8'.2.2.2.2.2.1, hZero8'.2.2.2.2.2.2, ?_⟩, hrunb8⟩
  intro a ha
  have hneSP : a ≠ Ram.SP := fun h => ha (Or.inr (Or.inr (Or.inl h)))
  have hneF8 : a ≠ Ram.SP ∧ ¬ B2StreamFootprint a ∧ ¬ (sp + 1 ≤ a ∧ a < Ram.CALL_STACK_BASE + 32) :=
    ⟨hneSP, fun h => ha (Or.inl h), fun ⟨h1, h2⟩ => ha (Or.inr (Or.inr (Or.inr (Or.inl ⟨by clear * - h1; omega, h2⟩))))⟩
  have hneS15 : a ≠ StdRam.S15 := fun h => ha (Or.inr (Or.inr (Or.inr (Or.inr h))))
  have hneB2S0 : a ≠ Ram.B2_S0 := fun h => ha (Or.inl (h ▸ Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  have hneSp : a ≠ sp := fun h => ha (Or.inr (Or.inr (Or.inr (Or.inl ⟨by clear * - h; omega, by clear * - h hspHi; omega⟩))))
  rw [hFr8 a hneF8, hmb7, memWrite_ne hneB2S0, memWrite_ne hneS15, memWrite_ne hneSp, memWrite_ne hneSP]

/-- Helper: execute the slow block-flush path (`pc + 6 .. pc + 41`) of `sub_b2_push_byte` when `widx = 16`. -/
private theorem exec_pushByte_flush {pc flushPc zeroPc feed8Pc feed5Pc retPc sp domId b : Nat}
    {bs : List UInt8}
    (hret : retPc < Goldilocks.order) (hpcOrd : pc + 104 < Goldilocks.order)
    (hflushOrd : flushPc + 111 < Goldilocks.order)
    (hzOrd : zeroPc < Goldilocks.order) (hf8Ord : feed8Pc + 100 < Goldilocks.order)
    (hf5Ord : feed5Pc < Goldilocks.order)
    (hspLo : Ram.CALL_STACK_BASE ≤ sp) (hspHi : sp + 4 < Ram.CALL_STACK_BASE + 32)
    (_hb : b < 256) (hLen : bs.length + 1 < 2 ^ 32)
    (hrem128 : bs.length - 128 * b2NumFull bs.length = 128)
    (hcPushRa : CodeAt prog (pc + 6) emitPushRa)
    (hcFlPreS : CodeAt prog (pc + 20) (emitSetReg 1 0))
    (hcFlCall : CodeAt prog (pc + 22)
      [insLoadMem Ram.ARG0, insStoreMem StdRam.S15,
       insMoviNat 0, insExt5FromR0, insStoreMem Ram.B2_S0, insJal flushPc])
    (hcFlMidS : CodeAt prog (pc + 28) (emitSetReg 1 0))
    (hcFlPop : CodeAt prog (pc + 30)
      [insLoadMem StdRam.S15, insStoreMem Ram.ARG0,
       insLoadMem Ram.SP, insSubi 1, insExt5FromR0, insStoreMem Ram.SP,
       insMovFromR0 1, insLoadMem 0, insMovFromR0 3])
    (hcFlEndS : CodeAt prog (pc + 39) (emitSetReg 1 0))
    (hFlush : CodeAt prog flushPc (emitSubB2FlushBlock flushPc feed8Pc zeroPc))
    (hZero : CodeAt prog zeroPc emitSubB2ZeroBlk)
    (hFeed8 : CodeAt prog feed8Pc (emitSubB2Feed8Pairs feed5Pc))
    (hFeed5 : CodeAt prog feed5Pc emitSubB2Feed5Pairs) :
    ExecLeadsP prog pubIo memSize tape (pc + 6) (pc + 41)
      (fun st => st.r3 = Goldilocks.ofNat retPc ∧
        st.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        st.mem Ram.ARG0 = GoldilocksExt5.embed (Goldilocks.ofNat b) ∧
        8 * ((st.mem Ram.B2_NEXT_H).c0.toNat + 26) + 8 < Goldilocks.order ∧
        B2StreamInv tape st.mem domId bs)
      (fun st0 stN =>
        stN.r1 = Goldilocks.ofNat 0 ∧ stN.r3 = Goldilocks.ofNat retPc ∧
        stN.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        stN.mem Ram.ARG0 = GoldilocksExt5.embed (Goldilocks.ofNat b) ∧
        (stN.mem Ram.B2_NEXT_H).c0.toNat ≤ (st0.mem Ram.B2_NEXT_H).c0.toNat + 26 ∧
        MemAgreeOn (fun a => ¬ B2PushByteFootprint sp a) st0.mem stN.mem ∧
        (∃ nf' rem',
          rem' < 128 ∧
          bs.length = 128 * nf' + rem' ∧
          b2NumFull (bs.length + 1) = nf' ∧
          stN.mem Ram.BLK_TOTAL_BYTES = GoldilocksExt5.embed (Goldilocks.ofNat bs.length) ∧
          stN.mem Ram.BLK_IS_FIRST = GoldilocksExt5.embed (Goldilocks.ofNat (if nf' = 0 then 1 else 0)) ∧
          (if nf' = 0 then
            stN.mem Ram.BLK_DOM_OR_HPREV = GoldilocksExt5.embed (Goldilocks.ofNat domId)
           else
            tape.b2Table (stN.mem Ram.BLK_DOM_OR_HPREV).c0.toNat =
              (chainBlocks (blake2bDomainH0 domId) (fun i => bytesBlock ⟨bs.toArray⟩ (128 * i)) 0 0 0 nf').1) ∧
          stN.mem Ram.BLK_WORD_IDX = GoldilocksExt5.embed (Goldilocks.ofNat (rem' / 8)) ∧
          stN.mem Ram.BLK_BYTE_IN_WORD = GoldilocksExt5.embed (Goldilocks.ofNat (rem' % 8)) ∧
          stN.mem Ram.BLK_TMP = GoldilocksExt5.embed (Goldilocks.ofNat (if rem' % 8 < 4 then 0 else 1)) ∧
          stN.mem Ram.BLK_BYTE_MUL = GoldilocksExt5.embed (Goldilocks.ofNat (256 ^ ((rem' % 8) % 4))) ∧
          (∀ w < rem' / 8, stN.mem (Ram.BLK_W + w) = u64AsWordCell (blockWord (bytesBlock ⟨bs.toArray⟩ (128 * nf')) w)) ∧
          (∀ w, rem' / 8 ≤ w → w < 16 → stN.mem (Ram.BLK_W + w) = GoldilocksExt5.zero) ∧
          stN.mem Ram.BLK_CUR_LO = GoldilocksExt5.embed (Goldilocks.ofNat ((blockWord (bytesBlock ⟨bs.toArray⟩ (128 * nf')) (rem' / 8)).toNat % 2 ^ 32)) ∧
          stN.mem Ram.BLK_CUR_HI = GoldilocksExt5.embed (Goldilocks.ofNat ((blockWord (bytesBlock ⟨bs.toArray⟩ (128 * nf')) (rem' / 8)).toNat / 2 ^ 32)))) := by
  intro fuel st0 hpc hPre hrun0
  set nf0 := b2NumFull bs.length
  have ⟨hnfNext, _, hlenEq⟩ := b2NumFull_append_full hrem128
  obtain ⟨fb8, stb8, hfb8, hsb8, hpcb8,
      ⟨hSP8, h8_S15, h8_sp, hTot8, hIsF8, hChainNext, hB2N8,
       hW8, hWI8, hBIW8, hLo8, hHi8, hTmp8, hMul8, hFr8⟩, hrunb8⟩ :=
    exec_pushByte_flush_pre hret hpcOrd hflushOrd hzOrd hf8Ord hf5Ord hspLo hspHi hLen hrem128
      hcPushRa hcFlPreS hcFlCall hFlush hZero hFeed8 hFeed5 fuel st0 hpc hPre hrun0
  clear hcPushRa hcFlPreS hcFlCall hFlush hZero hFeed8 hFeed5 hPre
  obtain ⟨fc0, stc0, hfc0, hsc0, hpcc0, hqc0, hrunc0⟩ :=
    exec_emitSetReg_ne0 (pc := pc + 28) (dst := 1) (val := 0) (by decide) (by decide) hcFlMidS fb8 stb8 hpcb8 trivial hrunb8
  have ⟨hcPop4, hcPop5⟩ := codeAt_split (show CodeAt prog (pc + 30)
      ([insLoadMem StdRam.S15, insStoreMem Ram.ARG0, insLoadMem Ram.SP, insSubi 1] ++
       [insExt5FromR0, insStoreMem Ram.SP, insMovFromR0 1, insLoadMem 0, insMovFromR0 3]) from hcFlPop) (n := 4)
  obtain ⟨fc1, stc1, hfc1, hsc1, hpcc1, ⟨_, hqc1⟩, hrunc1⟩ := exec_loadMem (codeAt_head hcPop4) fc0 stc0 hpcc0 trivial hrunc0
  obtain ⟨fc2, stc2, hfc2, hsc2, hpcc2, ⟨_, hqc2⟩, hrunc2⟩ := exec_storeMem (codeAt_head (codeAt_tail hcPop4)) fc1 stc1 hpcc1 trivial hrunc1
  obtain ⟨fc3, stc3, hfc3, hsc3, hpcc3, ⟨_, hqc3⟩, hrunc3⟩ := exec_loadMem (codeAt_head (codeAt_tail (codeAt_tail hcPop4))) fc2 stc2 hpcc2 trivial hrunc2
  obtain ⟨fc4, stc4, hfc4, hsc4, hpcc4, hqc4, hrunc4⟩ := exec_subi 1 (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hcPop4)))) fc3 stc3 hpcc3 trivial hrunc3
  obtain ⟨fc5, stc5, hfc5, hsc5, hpcc5, hqc5, hrunc5⟩ := exec_ext5FromR0 (codeAt_head hcPop5) fc4 stc4 (by clear * - hpcc4; omega) trivial hrunc4
  obtain ⟨fc6, stc6, hfc6, hsc6, hpcc6, ⟨_, hqc6⟩, hrunc6⟩ := exec_storeMem (codeAt_head (codeAt_tail hcPop5)) fc5 stc5 hpcc5 trivial hrunc5
  obtain ⟨fc7, stc7, hfc7, hsc7, hpcc7, hqc7, hrunc7⟩ := exec_movFromR0 1 (by decide) (codeAt_head (codeAt_tail (codeAt_tail hcPop5))) fc6 stc6 hpcc6 trivial hrunc6
  obtain ⟨fc8, stc8, hfc8, hsc8, hpcc8, ⟨_, hqc8⟩, hrunc8⟩ := exec_loadMem (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hcPop5)))) fc7 stc7 hpcc7 trivial hrunc7
  obtain ⟨fc9, stc9, hfc9, hsc9, hpcc9, hqc9, hrunc9⟩ := exec_movFromR0 3 (by decide) (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hcPop5))))) fc8 stc8 hpcc8 trivial hrunc8
  obtain ⟨fc10, stc10, hfc10, hsc10, hpcc10, hqc10, hrunc10⟩ :=
    exec_emitSetReg_ne0 (pc := pc + 39) (dst := 1) (val := 0) (by decide) (by decide) hcFlEndS fc9 stc9 (by clear * - hpcc9; omega) trivial hrunc9
  have hsubSP : (Goldilocks.ofNat (sp + 1)).sub (Goldilocks.ofNat 1) = Goldilocks.ofNat sp :=
    ofNat_succ_sub_one sp (by clear * - hspHi; dsimp only [Ram.CALL_STACK_BASE] at hspHi; rw [gl_order_val]; omega)
  have hsp0 : ((Goldilocks.ofNat sp).add (Goldilocks.ofNat 0)).toNat = sp := by
    rw [gl_ofNat_zero, gl_add_zero, gl_toNat_ofNat_of_lt (by clear * - hspHi; dsimp only [Ram.CALL_STACK_BASE] at hspHi; rw [gl_order_val]; omega)]
  have hStC10 : stc10.r1 = Goldilocks.ofNat 0 ∧ stc10.r3 = Goldilocks.ofNat retPc ∧
      stc10.mem = memWrite (memWrite stb8.mem Ram.ARG0 (GoldilocksExt5.embed (Goldilocks.ofNat b)))
        Ram.SP (GoldilocksExt5.embed (Goldilocks.ofNat sp)) := by
    have hStC6 : stc6.r0 = Goldilocks.ofNat sp ∧
        stc6.mem = memWrite (memWrite stb8.mem Ram.ARG0 (GoldilocksExt5.embed (Goldilocks.ofNat b)))
          Ram.SP (GoldilocksExt5.embed (Goldilocks.ofNat sp)) := by
      rw [hqc6, hqc5, hqc4, hqc3, hqc2, hqc1, hqc0]
      simp [VmState.setReg, zero_add_p (a := StdRam.S15) (by decide),
        zero_add_p (a := Ram.ARG0) (by decide), zero_add_p (a := Ram.SP) (by decide),
        h8_S15, memWrite_ne (show Ram.SP ≠ Ram.ARG0 by decide), hSP8, GoldilocksExt5.embed, hsubSP]
    rw [hqc10, hqc9, hqc8, hqc7]
    simp [VmState.setReg, hStC6.1, hStC6.2, hsp0,
      memWrite_ne (show sp ≠ Ram.SP by clear * - hspLo hspHi; dsimp only [Ram.SP, Ram.CALL_STACK_BASE] at *; omega),
      memWrite_ne (show sp ≠ Ram.ARG0 by clear * - hspLo hspHi; dsimp only [Ram.ARG0, Ram.CALL_STACK_BASE] at *; omega),
      h8_sp, GoldilocksExt5.embed]
  have hB2N_le : (stc10.mem Ram.B2_NEXT_H).c0.toNat ≤ (st0.mem Ram.B2_NEXT_H).c0.toNat + 26 := by
    rw [hStC10.2.2, memWrite_ne (by decide), memWrite_ne (by decide)]; exact hB2N8
  refine ⟨fc10, stc10,
    by clear * - hfb8 hfc0 hfc1 hfc2 hfc3 hfc4 hfc5 hfc6 hfc7 hfc8 hfc9 hfc10; omega,
    by clear * - hsb8 hsc0 hsc1 hsc2 hsc3 hsc4 hsc5 hsc6 hsc7 hsc8 hsc9 hsc10; omega,
    hpcc10, ⟨hStC10.1, hStC10.2.1, by rw [hStC10.2.2, memWrite_same],
    by rw [hStC10.2.2, memWrite_ne (by decide), memWrite_same], hB2N_le, ?_, ?_⟩, hrunc10⟩
  · intro a ha
    have hneSP : a ≠ Ram.SP := fun h => ha (Or.inr (Or.inr (Or.inl h)))
    have hneA0 : a ≠ Ram.ARG0 := fun h => ha (Or.inr (Or.inl h))
    rw [hStC10.2.2, memWrite_ne hneSP, memWrite_ne hneA0, hFr8 a ha]
  · refine ⟨nf0 + 1, 0, by decide, by clear * - hlenEq; omega, hnfNext,
      by rw [hStC10.2.2, memWrite_ne (by decide), memWrite_ne (by decide), hTot8],
      by rw [hStC10.2.2, memWrite_ne (by decide), memWrite_ne (by decide), hIsF8]; simp,
      by simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
         rw [hStC10.2.2, memWrite_ne (by decide), memWrite_ne (by decide)]; exact hChainNext,
      by rw [hStC10.2.2, memWrite_ne (by decide), memWrite_ne (by decide), hWI8],
      by rw [hStC10.2.2, memWrite_ne (by decide), memWrite_ne (by decide), hBIW8],
      by rw [hStC10.2.2, memWrite_ne (by decide), memWrite_ne (by decide), hTmp8]; rfl,
      by rw [hStC10.2.2, memWrite_ne (by decide), memWrite_ne (by decide), hMul8]; rfl,
      fun w hw => by clear * - hw; omega,
      fun w _ hw2 => by
        rw [hStC10.2.2, memWrite_ne (by unfold Ram.BLK_W Ram.SP; omega),
            memWrite_ne (by unfold Ram.BLK_W Ram.ARG0; omega)]
        exact hW8 w hw2, ?_, ?_⟩
    · have hz0 : blockWord (bytesBlock ⟨bs.toArray⟩ (128 * (nf0 + 1))) 0 = 0 := by
        rw [blockWord_bytesBlock _ _ _ (by decide)]
        exact word64_zero_of_ge (by clear * - hlenEq; omega)
      rw [hStC10.2.2, memWrite_ne (by decide), memWrite_ne (by decide), hLo8, hz0]; rfl
    · have hz0 : blockWord (bytesBlock ⟨bs.toArray⟩ (128 * (nf0 + 1))) 0 = 0 := by
        rw [blockWord_bytesBlock _ _ _ (by decide)]
        exact word64_zero_of_ge (by clear * - hlenEq; omega)
      rw [hStC10.2.2, memWrite_ne (by decide), memWrite_ne (by decide), hHi8, hz0]; rfl

/-- Hoisted `biw = 7` word-commit epilogue (`pc + 79 .. pc + 104`) of `sub_b2_push_byte`,
factored out to keep `exec_subB2PushByte` well under the default heartbeat limit. -/
private theorem exec_pushByte_commit {pc retPc widx : Nat} {lo hi : Goldilocks}
    (hret : retPc < Goldilocks.order) (hwidxLt : widx < 16)
    (hcComm : CodeAt prog (pc + 79)
      [insLoadMem Ram.BLK_CUR_LO, insMovFromR0 2, insLoadMem Ram.BLK_CUR_HI,
       insMovToR0 2, insExt5MulXAddR0, insStoreMem StdRam.S14,
       insLoadMem Ram.BLK_WORD_IDX, insMovFromR0 2, insAddi 1, insExt5FromR0, insStoreMem Ram.BLK_WORD_IDX,
       insMoviNat 0, insExt5FromR0, insStoreMem Ram.BLK_BYTE_IN_WORD, insStoreMem Ram.BLK_TMP,
       insStoreMem Ram.BLK_CUR_LO, insStoreMem Ram.BLK_CUR_HI,
       insMoviNat 1, insExt5FromR0, insStoreMem Ram.BLK_BYTE_MUL,
       insLoadMem StdRam.S14, insMovToR0 2, insMovFromR0 1, insStoreMem Ram.BLK_W, insRet]) :
    ExecLeadsP prog pubIo memSize tape (pc + 79) retPc
      (fun st => st.r1 = Goldilocks.ofNat 0 ∧ st.r3 = Goldilocks.ofNat retPc ∧
        st.mem Ram.BLK_CUR_LO = GoldilocksExt5.embed lo ∧
        st.mem Ram.BLK_CUR_HI = GoldilocksExt5.embed hi ∧
        st.mem Ram.BLK_WORD_IDX = GoldilocksExt5.embed (Goldilocks.ofNat widx))
      (fun st0 st1 =>
        st1.r3 = Goldilocks.ofNat retPc ∧
        st1.mem Ram.BLK_WORD_IDX = GoldilocksExt5.embed (Goldilocks.ofNat (widx + 1)) ∧
        st1.mem Ram.BLK_BYTE_IN_WORD = GoldilocksExt5.embed (Goldilocks.ofNat 0) ∧
        st1.mem Ram.BLK_TMP = GoldilocksExt5.embed (Goldilocks.ofNat 0) ∧
        st1.mem Ram.BLK_CUR_LO = GoldilocksExt5.embed (Goldilocks.ofNat 0) ∧
        st1.mem Ram.BLK_CUR_HI = GoldilocksExt5.embed (Goldilocks.ofNat 0) ∧
        st1.mem Ram.BLK_BYTE_MUL = GoldilocksExt5.embed (Goldilocks.ofNat 1) ∧
        st1.mem (Ram.BLK_W + widx) = ⟨lo, hi, Goldilocks.zero, Goldilocks.zero, Goldilocks.zero⟩ ∧
        (∀ a, a ≠ Ram.BLK_W + widx → a ≠ Ram.BLK_BYTE_MUL → a ≠ Ram.BLK_CUR_HI →
          a ≠ Ram.BLK_CUR_LO → a ≠ Ram.BLK_TMP → a ≠ Ram.BLK_BYTE_IN_WORD →
          a ≠ Ram.BLK_WORD_IDX → a ≠ StdRam.S14 → st1.mem a = st0.mem a)) := by
  intro fuel st0 hpc ⟨hr1, hr3, hLo, hHi, hWidx⟩ hrun0
  have ⟨hcC6, hcC19⟩ := codeAt_split (show CodeAt prog (pc + 79)
      ([insLoadMem Ram.BLK_CUR_LO, insMovFromR0 2, insLoadMem Ram.BLK_CUR_HI,
        insMovToR0 2, insExt5MulXAddR0, insStoreMem StdRam.S14] ++
       [insLoadMem Ram.BLK_WORD_IDX, insMovFromR0 2, insAddi 1, insExt5FromR0, insStoreMem Ram.BLK_WORD_IDX,
        insMoviNat 0, insExt5FromR0, insStoreMem Ram.BLK_BYTE_IN_WORD, insStoreMem Ram.BLK_TMP,
        insStoreMem Ram.BLK_CUR_LO, insStoreMem Ram.BLK_CUR_HI,
        insMoviNat 1, insExt5FromR0, insStoreMem Ram.BLK_BYTE_MUL,
        insLoadMem StdRam.S14, insMovToR0 2, insMovFromR0 1, insStoreMem Ram.BLK_W, insRet]) from hcComm) (n := 6)
  have ⟨hcC5, hcC14⟩ := codeAt_split (show CodeAt prog (pc + 79 + 6)
      ([insLoadMem Ram.BLK_WORD_IDX, insMovFromR0 2, insAddi 1, insExt5FromR0, insStoreMem Ram.BLK_WORD_IDX] ++
       [insMoviNat 0, insExt5FromR0, insStoreMem Ram.BLK_BYTE_IN_WORD, insStoreMem Ram.BLK_TMP,
        insStoreMem Ram.BLK_CUR_LO, insStoreMem Ram.BLK_CUR_HI,
        insMoviNat 1, insExt5FromR0, insStoreMem Ram.BLK_BYTE_MUL,
        insLoadMem StdRam.S14, insMovToR0 2, insMovFromR0 1, insStoreMem Ram.BLK_W, insRet]) from hcC19) (n := 5)
  have ⟨hcC6b, hcC8⟩ := codeAt_split (show CodeAt prog (pc + 79 + 6 + 5)
      ([insMoviNat 0, insExt5FromR0, insStoreMem Ram.BLK_BYTE_IN_WORD, insStoreMem Ram.BLK_TMP,
        insStoreMem Ram.BLK_CUR_LO, insStoreMem Ram.BLK_CUR_HI] ++
       [insMoviNat 1, insExt5FromR0, insStoreMem Ram.BLK_BYTE_MUL,
        insLoadMem StdRam.S14, insMovToR0 2, insMovFromR0 1, insStoreMem Ram.BLK_W, insRet]) from hcC14) (n := 6)
  have ⟨hcC3, hcC5b⟩ := codeAt_split (show CodeAt prog (pc + 79 + 6 + 5 + 6)
      ([insMoviNat 1, insExt5FromR0, insStoreMem Ram.BLK_BYTE_MUL] ++
       [insLoadMem StdRam.S14, insMovToR0 2, insMovFromR0 1, insStoreMem Ram.BLK_W, insRet]) from hcC8) (n := 3)
  obtain ⟨fk1, stk1, hfk1, hsk1, hpck1, ⟨_, hqk1⟩, hrunk1⟩ := exec_loadMem (codeAt_head hcC6) fuel st0 hpc trivial hrun0
  obtain ⟨fk2, stk2, hfk2, hsk2, hpck2, hqk2, hrunk2⟩ := exec_movFromR0 2 (by decide) (codeAt_head (codeAt_tail hcC6)) fk1 stk1 hpck1 trivial hrunk1
  obtain ⟨fk3, stk3, hfk3, hsk3, hpck3, ⟨_, hqk3⟩, hrunk3⟩ := exec_loadMem (codeAt_head (codeAt_tail (codeAt_tail hcC6))) fk2 stk2 hpck2 trivial hrunk2
  obtain ⟨fk4, stk4, hfk4, hsk4, hpck4, hqk4, hrunk4⟩ := exec_movToR0 2 (by decide) (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hcC6)))) fk3 stk3 hpck3 trivial hrunk3
  obtain ⟨fk5, stk5, hfk5, hsk5, hpck5, hqk5, hrunk5⟩ :=
    exec_ext5MulXAddR0 (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hcC6))))) fk4 stk4 hpck4
      (by rw [hqk4, hqk3, hqk2, hqk1]; simp [VmState.setReg, hr1, zero_add_p (a := Ram.BLK_CUR_HI) (by decide), hHi, GoldilocksExt5.embed]) hrunk4
  obtain ⟨fk6, stk6, hfk6, hsk6, hpck6, ⟨_, hqk6⟩, hrunk6⟩ := exec_storeMem (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hcC6)))))) fk5 stk5 hpck5 trivial hrunk5
  set packedW : GoldilocksExt5 := ⟨lo, hi, Goldilocks.zero, Goldilocks.zero, Goldilocks.zero⟩
  have hStK6 : stk6.r1 = Goldilocks.ofNat 0 ∧ stk6.r3 = Goldilocks.ofNat retPc ∧
      stk6.mem = memWrite st0.mem StdRam.S14 packedW := by
    rw [hqk6, hqk5, hqk4, hqk3, hqk2, hqk1]
    simp [VmState.setReg, VmState.getReg, hr1, hr3,
      zero_add_p (a := Ram.BLK_CUR_LO) (by decide), zero_add_p (a := Ram.BLK_CUR_HI) (by decide),
      zero_add_p (a := StdRam.S14) (by decide), hLo, hHi, GoldilocksExt5.embed, packedW]
  obtain ⟨fk7, stk7, hfk7, hsk7, hpck7, ⟨_, hqk7⟩, hrunk7⟩ := exec_loadMem (codeAt_head hcC5) fk6 stk6 (by clear * - hpck6; omega) trivial hrunk6
  obtain ⟨fk8, stk8, hfk8, hsk8, hpck8, hqk8, hrunk8⟩ := exec_movFromR0 2 (by decide) (codeAt_head (codeAt_tail hcC5)) fk7 stk7 hpck7 trivial hrunk7
  obtain ⟨fk9, stk9, hfk9, hsk9, hpck9, hqk9, hrunk9⟩ := exec_addi 1 (codeAt_head (codeAt_tail (codeAt_tail hcC5))) fk8 stk8 hpck8 trivial hrunk8
  obtain ⟨fk10, stk10, hfk10, hsk10, hpck10, hqk10, hrunk10⟩ := exec_ext5FromR0 (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hcC5)))) fk9 stk9 hpck9 trivial hrunk9
  obtain ⟨fk11, stk11, hfk11, hsk11, hpck11, ⟨_, hqk11⟩, hrunk11⟩ := exec_storeMem (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hcC5))))) fk10 stk10 hpck10 trivial hrunk10
  have hStK11 : stk11.r1 = Goldilocks.ofNat 0 ∧ stk11.r2 = Goldilocks.ofNat widx ∧
      stk11.r3 = Goldilocks.ofNat retPc ∧
      stk11.mem = memWrite stk6.mem Ram.BLK_WORD_IDX (GoldilocksExt5.embed (Goldilocks.ofNat (widx + 1))) := by
    have hW6 : stk6.mem Ram.BLK_WORD_IDX = GoldilocksExt5.embed (Goldilocks.ofNat widx) := by
      rw [hStK6.2.2, memWrite_ne (by decide), hWidx]
    rw [hqk11, hqk10, hqk9, hqk8, hqk7]
    simp only [VmState.setReg, hStK6.1, hStK6.2.1, zero_add_p (a := Ram.BLK_WORD_IDX) (by decide), hW6]
    simp [GoldilocksExt5.embed, gl_add_ofNat_eq]
  obtain ⟨fl1, stl1, hfl1, hsl1, hpcl1, hql1, hrunl1⟩ := exec_moviNat 0 (codeAt_head hcC6b) fk11 stk11 (by clear * - hpck11; omega) trivial hrunk11
  obtain ⟨fl2, stl2, hfl2, hsl2, hpcl2, hql2, hrunl2⟩ := exec_ext5FromR0 (codeAt_head (codeAt_tail hcC6b)) fl1 stl1 hpcl1 trivial hrunl1
  obtain ⟨fl3, stl3, hfl3, hsl3, hpcl3, ⟨_, hql3⟩, hrunl3⟩ := exec_storeMem (codeAt_head (codeAt_tail (codeAt_tail hcC6b))) fl2 stl2 hpcl2 trivial hrunl2
  obtain ⟨fl4, stl4, hfl4, hsl4, hpcl4, ⟨_, hql4⟩, hrunl4⟩ := exec_storeMem (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hcC6b)))) fl3 stl3 hpcl3 trivial hrunl3
  obtain ⟨fl5, stl5, hfl5, hsl5, hpcl5, ⟨_, hql5⟩, hrunl5⟩ := exec_storeMem (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hcC6b))))) fl4 stl4 hpcl4 trivial hrunl4
  obtain ⟨fl6, stl6, hfl6, hsl6, hpcl6, ⟨_, hql6⟩, hrunl6⟩ := exec_storeMem (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hcC6b)))))) fl5 stl5 hpcl5 trivial hrunl5
  have hStL6 : stl6.r1 = Goldilocks.ofNat 0 ∧ stl6.r2 = Goldilocks.ofNat widx ∧
      stl6.r3 = Goldilocks.ofNat retPc ∧
      stl6.mem = memWrite (memWrite (memWrite (memWrite stk11.mem
        Ram.BLK_BYTE_IN_WORD (GoldilocksExt5.embed (Goldilocks.ofNat 0)))
        Ram.BLK_TMP (GoldilocksExt5.embed (Goldilocks.ofNat 0)))
        Ram.BLK_CUR_LO (GoldilocksExt5.embed (Goldilocks.ofNat 0)))
        Ram.BLK_CUR_HI (GoldilocksExt5.embed (Goldilocks.ofNat 0)) := by
    rw [hql6, hql5, hql4, hql3, hql2, hql1]
    simp [hStK11.1, hStK11.2.1, hStK11.2.2.1,
      zero_add_p (a := Ram.BLK_BYTE_IN_WORD) (by decide), zero_add_p (a := Ram.BLK_TMP) (by decide),
      zero_add_p (a := Ram.BLK_CUR_LO) (by decide), zero_add_p (a := Ram.BLK_CUR_HI) (by decide)]
  obtain ⟨fm1, stm1, hfm1, hsm1, hpcm1, hqm1, hrunm1⟩ := exec_moviNat 1 (codeAt_head hcC3) fl6 stl6 (by clear * - hpcl6; omega) trivial hrunl6
  obtain ⟨fm2, stm2, hfm2, hsm2, hpcm2, hqm2, hrunm2⟩ := exec_ext5FromR0 (codeAt_head (codeAt_tail hcC3)) fm1 stm1 hpcm1 trivial hrunm1
  obtain ⟨fm3, stm3, hfm3, hsm3, hpcm3, ⟨_, hqm3⟩, hrunm3⟩ := exec_storeMem (codeAt_head (codeAt_tail (codeAt_tail hcC3))) fm2 stm2 hpcm2 trivial hrunm2
  obtain ⟨fm4, stm4, hfm4, hsm4, hpcm4, ⟨_, hqm4⟩, hrunm4⟩ := exec_loadMem (codeAt_head hcC5b) fm3 stm3 (by clear * - hpcm3; omega) trivial hrunm3
  obtain ⟨fm5, stm5, hfm5, hsm5, hpcm5, hqm5, hrunm5⟩ := exec_movToR0 2 (by decide) (codeAt_head (codeAt_tail hcC5b)) fm4 stm4 hpcm4 trivial hrunm4
  obtain ⟨fm6, stm6, hfm6, hsm6, hpcm6, hqm6, hrunm6⟩ := exec_movFromR0 1 (by decide) (codeAt_head (codeAt_tail (codeAt_tail hcC5b))) fm5 stm5 hpcm5 trivial hrunm5
  obtain ⟨fm7, stm7, hfm7, hsm7, hpcm7, ⟨_, hqm7⟩, hrunm7⟩ := exec_storeMem (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hcC5b)))) fm6 stm6 hpcm6 trivial hrunm6
  have hWAddr : ((Goldilocks.ofNat widx).add (Goldilocks.ofNat Ram.BLK_W)).toNat = Ram.BLK_W + widx := by
    rw [gl_add_ofNat_eq, gl_toNat_ofNat_of_lt (by rw [gl_order_val]; unfold Ram.BLK_W; omega), Nat.add_comm]
  have hStM7 : stm7.r3 = Goldilocks.ofNat retPc ∧
      stm7.mem = memWrite (memWrite stl6.mem
        Ram.BLK_BYTE_MUL (GoldilocksExt5.embed (Goldilocks.ofNat 1)))
        (Ram.BLK_W + widx) packedW := by
    have hStM3 : stm3.r1 = Goldilocks.ofNat 0 ∧ stm3.r2 = Goldilocks.ofNat widx ∧
        stm3.r3 = Goldilocks.ofNat retPc ∧
        stm3.mem = memWrite stl6.mem Ram.BLK_BYTE_MUL (GoldilocksExt5.embed (Goldilocks.ofNat 1)) := by
      rw [hqm3, hqm2, hqm1]; simp [hStL6.1, hStL6.2.1, hStL6.2.2.1, zero_add_p (a := Ram.BLK_BYTE_MUL) (by decide)]
    rw [hqm7, hqm6, hqm5, hqm4]
    simp [VmState.setReg, VmState.getReg, hStM3.1, hStM3.2.1, hStM3.2.2.1, hStM3.2.2.2,
      zero_add_p (a := StdRam.S14) (by decide), hWAddr, hStL6.2.2.2, hStK11.2.2.2, hStK6.2.2,
      memWrite_ne (show StdRam.S14 ≠ Ram.BLK_BYTE_MUL by decide),
      memWrite_ne (show StdRam.S14 ≠ Ram.BLK_CUR_HI by decide),
      memWrite_ne (show StdRam.S14 ≠ Ram.BLK_CUR_LO by decide),
      memWrite_ne (show StdRam.S14 ≠ Ram.BLK_TMP by decide),
      memWrite_ne (show StdRam.S14 ≠ Ram.BLK_BYTE_IN_WORD by decide),
      memWrite_ne (show StdRam.S14 ≠ Ram.BLK_WORD_IDX by decide), memWrite_same]
  obtain ⟨fm8, stm8, hfm8, hsm8, hpcm8, hqm8, hrunm8⟩ :=
    exec_ret hret (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hcC5b)))))
      fm7 stm7 hpcm7 hStM7.1 hrunm7
  have hmm8 : stm8.mem = stm7.mem := by rw [hqm8]
  refine ⟨fm8, stm8,
    by clear * - hfk1 hfk2 hfk3 hfk4 hfk5 hfk6 hfk7 hfk8 hfk9 hfk10 hfk11 hfl1 hfl2 hfl3 hfl4 hfl5 hfl6 hfm1 hfm2 hfm3 hfm4 hfm5 hfm6 hfm7 hfm8; omega,
    by clear * - hsk1 hsk2 hsk3 hsk4 hsk5 hsk6 hsk7 hsk8 hsk9 hsk10 hsk11 hsl1 hsl2 hsl3 hsl4 hsl5 hsl6 hsm1 hsm2 hsm3 hsm4 hsm5 hsm6 hsm7 hsm8; omega,
    hpcm8, ⟨by rw [hqm8, hStM7.1],
      by rw [hmm8, hStM7.2, memWrite_ne (by unfold Ram.BLK_W Ram.BLK_WORD_IDX; omega),
             memWrite_ne (by decide), hStL6.2.2.2, memWrite_ne (by decide), memWrite_ne (by decide),
             memWrite_ne (by decide), memWrite_ne (by decide), hStK11.2.2.2, memWrite_same],
      by rw [hmm8, hStM7.2, memWrite_ne (by unfold Ram.BLK_W Ram.BLK_BYTE_IN_WORD; omega),
             memWrite_ne (by decide), hStL6.2.2.2, memWrite_ne (by decide), memWrite_ne (by decide),
             memWrite_ne (by decide), memWrite_same],
      by rw [hmm8, hStM7.2, memWrite_ne (by unfold Ram.BLK_W Ram.BLK_TMP; omega),
             memWrite_ne (by decide), hStL6.2.2.2, memWrite_ne (by decide), memWrite_ne (by decide), memWrite_same],
      by rw [hmm8, hStM7.2, memWrite_ne (by unfold Ram.BLK_W Ram.BLK_CUR_LO; omega),
             memWrite_ne (by decide), hStL6.2.2.2, memWrite_ne (by decide), memWrite_same],
      by rw [hmm8, hStM7.2, memWrite_ne (by unfold Ram.BLK_W Ram.BLK_CUR_HI; omega),
             memWrite_ne (by decide), hStL6.2.2.2, memWrite_same],
      by rw [hmm8, hStM7.2, memWrite_ne (by unfold Ram.BLK_W Ram.BLK_BYTE_MUL; omega), memWrite_same],
      by rw [hmm8, hStM7.2, memWrite_same],
      fun a h1 h2 h3 h4 h5 h6 h7 h8 => by
        rw [hmm8, hStM7.2, memWrite_ne h1, memWrite_ne h2, hStL6.2.2.2, memWrite_ne h3, memWrite_ne h4,
            memWrite_ne h5, memWrite_ne h6, hStK11.2.2.2, memWrite_ne h7, hStK6.2.2, memWrite_ne h8]⟩, hrunm8⟩

/-- **Certified `sub_b2_push_byte` (`104` instrs):**
Appends one byte `b < 256` (`ARG0 = b`) to the lazy-flush BLAKE2b stream `B2StreamInv ... bs`,
automatically flushing a full 128-byte block via `sub_b2_flush_block` when `widx == 16`! -/
theorem exec_subB2PushByte {pc flushPc zeroPc feed8Pc feed5Pc retPc sp domId b : Nat}
    {bs : List UInt8}
    (hret : retPc < Goldilocks.order) (hpcOrd : pc + 104 < Goldilocks.order)
    (hflushOrd : flushPc + 111 < Goldilocks.order)
    (hzOrd : zeroPc < Goldilocks.order) (hf8Ord : feed8Pc + 100 < Goldilocks.order)
    (hf5Ord : feed5Pc < Goldilocks.order)
    (hspLo : Ram.CALL_STACK_BASE ≤ sp) (hspHi : sp + 4 < Ram.CALL_STACK_BASE + 32)
    (hb : b < 256) (hLen : bs.length + 1 < 2 ^ 32)
    (hcode : CodeAt prog pc (emitSubB2PushByte pc flushPc))
    (hFlush : CodeAt prog flushPc (emitSubB2FlushBlock flushPc feed8Pc zeroPc))
    (hZero : CodeAt prog zeroPc emitSubB2ZeroBlk)
    (hFeed8 : CodeAt prog feed8Pc (emitSubB2Feed8Pairs feed5Pc))
    (hFeed5 : CodeAt prog feed5Pc emitSubB2Feed5Pairs) :
    ExecLeadsP prog pubIo memSize tape pc retPc
      (fun st => st.r3 = Goldilocks.ofNat retPc ∧
        st.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        st.mem Ram.ARG0 = GoldilocksExt5.embed (Goldilocks.ofNat b) ∧
        8 * ((st.mem Ram.B2_NEXT_H).c0.toNat + 26) + 8 < Goldilocks.order ∧
        B2StreamInv tape st.mem domId bs)
      (fun st0 st1 =>
        st1.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        st1.r3 = st0.r3 ∧
        (st1.mem Ram.B2_NEXT_H).c0.toNat ≤ (st0.mem Ram.B2_NEXT_H).c0.toNat + 26 ∧
        B2StreamInv tape st1.mem domId (bs ++ [UInt8.ofNat b]) ∧
        MemAgreeOn (fun a => ¬ B2PushByteFootprint sp a) st0.mem st1.mem) := by
  intro fuel st0 hpc ⟨hr3, hSP, hArg0, hhOrd, hInv⟩ hrun0
  have hlen12 : (emitSubB2PushByte pc flushPc).length = 104 := emitSubB2PushByte_length pc flushPc
  unfold emitSubB2PushByte at hcode hlen12; dsimp only at hcode hlen12
  have hSR1 : (emitSetReg 1 0).length = 2 := by simp [emitSetReg]
  have hSR2 : (emitSetReg 2 256).length = 2 := by simp [emitSetReg]
  have ⟨p11, hcComm, l11⟩ := codeAt_peel_r hcode hlen12 (nx := 79) (ny := 25) rfl
  have ⟨p10, hcRst, l10⟩ := codeAt_peel_r p11 l11 (nx := 74) (ny := 5) rfl
  have ⟨p9, hcMulRet, l9⟩ := codeAt_peel_r p10 l10 (nx := 69) (ny := 5) rfl
  have ⟨p8, hcSet2, l8⟩ := codeAt_peel_r p9 l9 (nx := 67) (ny := 2) hSR2
  have ⟨p7, hcIncBr, l7⟩ := codeAt_peel_r p8 l8 (nx := 54) (ny := 13) rfl
  have ⟨p6, hcSet1b, l6⟩ := codeAt_peel_r p7 l7 (nx := 52) (ny := 2) hSR1
  have ⟨p5, hcAddCur, l5⟩ := codeAt_peel_r p6 l6 (nx := 41) (ny := 11) rfl
  have ⟨p4, hcFlEndS, l4⟩ := codeAt_peel_r p5 l5 (nx := 39) (ny := 2) hSR1
  have ⟨p3, hcFlPop, l3⟩ := codeAt_peel_r p4 l4 (nx := 30) (ny := 9) rfl
  have ⟨p2, hcFlMidS, l2⟩ := codeAt_peel_r p3 l3 (nx := 28) (ny := 2) hSR1
  have ⟨p1, hcFlCall, l1⟩ := codeAt_peel_r p2 l2 (nx := 22) (ny := 6) rfl
  have ⟨p0, hcFlPreS, l0⟩ := codeAt_peel_r p1 l1 (nx := 20) (ny := 2) hSR1
  have ⟨pPre, hcPushRa, lPre⟩ := codeAt_peel_r p0 l0 (nx := 6) (ny := 14) emitPushRa_len
  have ⟨hcHdrS, hcHdr4, _⟩ := codeAt_peel_r pPre lPre (nx := 2) (ny := 4) rfl
  clear hcode hlen12 p11 l11 p10 l10 p9 l9 p8 l8 p7 l7 p6 l6 p5 l5 p4 l4 p3 l3 p2 l2 p1 l1 p0 l0 pPre lPre hSR1 hSR2
  -- Header: check `BLK_WORD_IDX == 16`:
  obtain ⟨f0, stA0, hf0, hs0, hpc0, hq0, hrunA0⟩ :=
    exec_emitSetReg_ne0 (dst := 1) (val := 0) (by decide) (by decide) hcHdrS fuel st0 hpc trivial hrun0
  obtain ⟨f1, stA1, hf1, hs1, hpc1, ⟨_, hq1⟩, hrunA1⟩ := exec_loadMem (codeAt_head hcHdr4) f0 stA0 hpc0 trivial hrunA0
  obtain ⟨f2, stA2, hf2, hs2, hpc2, hq2, hrunA2⟩ := exec_movFromR0 2 (by decide) (codeAt_head (codeAt_tail hcHdr4)) f1 stA1 hpc1 trivial hrunA1
  obtain ⟨f3, stA3, hf3, hs3, hpc3, hq3, hrunA3⟩ := exec_moviNat 16 (codeAt_head (codeAt_tail (codeAt_tail hcHdr4))) f2 stA2 hpc2 trivial hrunA2
  set nf0 := b2NumFull bs.length
  set rem0 := bs.length - 128 * nf0
  have hsA3 : stA3.r0 = Goldilocks.ofNat 16 ∧ stA3.r1 = Goldilocks.ofNat 0 ∧
      stA3.r2 = Goldilocks.ofNat (rem0 / 8) ∧ stA3.r3 = Goldilocks.ofNat retPc ∧ stA3.mem = st0.mem := by
    rw [hq3, hq2, hq1, hq0]; simp [VmState.setReg, zero_add_p (a := Ram.BLK_WORD_IDX) (by decide),
      hInv.2.2.2.2.2.1, GoldilocksExt5.embed, hr3]; rfl
  obtain ⟨f4, stA4, hf4, hs4, hrunA4, hbrFl⟩ :=
    exec_bne_split (rs := 2) (target := pc + 41) (by decide) (by clear * - hpcOrd; omega)
      (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hcHdr4)))) hpc3 hrunA3
  -- Both branches arrive at `pc + 41` (`noflushPc`) with `r1 = 0`, `r3 = retPc`, `ARG0 = b`, `SP = sp`,
  -- and `B2StreamInv` at an UN-FULL buffer (`rem1 < 128`)!
  -- Wait: if flushed, `BLK_WORD_IDX = 0, biw = 0`, so `bs` is ALREADY flushed into `BLK_DOM_OR_HPREV`,
  -- meaning `rem1 = 0` at `nf1 = nf0 + 1` (not yet `bs.length + 1`, so we represent pre-byte state directly!).
  have hAtNoFlush : ∃ fN stN, fN ≤ f4 ∧ stA4.step ≤ stN.step ∧ stN.pc = pc + 41 ∧
      stN.r1 = Goldilocks.ofNat 0 ∧ stN.r3 = Goldilocks.ofNat retPc ∧
      stN.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
      stN.mem Ram.ARG0 = GoldilocksExt5.embed (Goldilocks.ofNat b) ∧
      (stN.mem Ram.B2_NEXT_H).c0.toNat ≤ (st0.mem Ram.B2_NEXT_H).c0.toNat + 26 ∧
      MemAgreeOn (fun a => ¬ B2PushByteFootprint sp a) st0.mem stN.mem ∧
      (∃ nf' rem',
        rem' < 128 ∧
        bs.length = 128 * nf' + rem' ∧
        b2NumFull (bs.length + 1) = nf' ∧
        stN.mem Ram.BLK_TOTAL_BYTES = GoldilocksExt5.embed (Goldilocks.ofNat bs.length) ∧
        stN.mem Ram.BLK_IS_FIRST = GoldilocksExt5.embed (Goldilocks.ofNat (if nf' = 0 then 1 else 0)) ∧
        (if nf' = 0 then
          stN.mem Ram.BLK_DOM_OR_HPREV = GoldilocksExt5.embed (Goldilocks.ofNat domId)
         else
          tape.b2Table (stN.mem Ram.BLK_DOM_OR_HPREV).c0.toNat =
            (chainBlocks (blake2bDomainH0 domId) (fun i => bytesBlock ⟨bs.toArray⟩ (128 * i)) 0 0 0 nf').1) ∧
        stN.mem Ram.BLK_WORD_IDX = GoldilocksExt5.embed (Goldilocks.ofNat (rem' / 8)) ∧
        stN.mem Ram.BLK_BYTE_IN_WORD = GoldilocksExt5.embed (Goldilocks.ofNat (rem' % 8)) ∧
        stN.mem Ram.BLK_TMP = GoldilocksExt5.embed (Goldilocks.ofNat (if rem' % 8 < 4 then 0 else 1)) ∧
        stN.mem Ram.BLK_BYTE_MUL = GoldilocksExt5.embed (Goldilocks.ofNat (256 ^ ((rem' % 8) % 4))) ∧
        (∀ w < rem' / 8, stN.mem (Ram.BLK_W + w) = u64AsWordCell (blockWord (bytesBlock ⟨bs.toArray⟩ (128 * nf')) w)) ∧
        (∀ w, rem' / 8 ≤ w → w < 16 → stN.mem (Ram.BLK_W + w) = GoldilocksExt5.zero) ∧
        stN.mem Ram.BLK_CUR_LO = GoldilocksExt5.embed (Goldilocks.ofNat ((blockWord (bytesBlock ⟨bs.toArray⟩ (128 * nf')) (rem' / 8)).toNat % 2 ^ 32)) ∧
        stN.mem Ram.BLK_CUR_HI = GoldilocksExt5.embed (Goldilocks.ofNat ((blockWord (bytesBlock ⟨bs.toArray⟩ (128 * nf')) (rem' / 8)).toNat / 2 ^ 32))) ∧
      runMicroVmFuel prog pubIo memSize tape fN stN = some true := by
    rcases hbrFl with ⟨hne16, hst4⟩ | ⟨heq16, hst4⟩
    · -- Fast path (`widx ≠ 16`, so `rem0 < 128`), jumped directly to `pc + 41`!
      simp only [VmState.getReg, hsA3.1, hsA3.2.2.1] at hne16
      have hremLt : rem0 < 128 := by
        have hle128 : rem0 ≤ 128 := by unfold rem0 nf0 b2NumFull; split <;> omega
        by_contra hge
        have h128 : rem0 = 128 := by omega
        have hdiv : rem0 / 8 = 16 := by omega
        exact hne16 (by rw [hdiv])
      have hge0 : 128 * nf0 ≤ bs.length := by unfold nf0 b2NumFull; split <;> omega
      have hCur0 := hInv.2.2.2.2.2.2.2.2.2.2.2
      have hwLt16 : rem0 / 8 < 16 := by omega
      dsimp only [rem0, nf0] at hwLt16
      rw [ite_eq_left_of_eq_true _ _ (eq_true hwLt16)] at hCur0
      have hm4 : stA4.mem = st0.mem := by rw [hst4, hsA3.2.2.2.2]
      refine ⟨f4, stA4, Nat.le_refl _, Nat.le_refl _, by rw [hst4], by rw [hst4, hsA3.2.1],
        by rw [hst4, hsA3.2.2.2.1], by rw [hm4, hSP], by rw [hm4, hArg0],
        by rw [hm4]; omega, fun a _ => by rw [hm4], ?_, hrunA4⟩
      exact ⟨nf0, rem0, hremLt, by omega, b2NumFull_append_lt hremLt,
        by rw [hm4, hInv.2.2.1], by rw [hm4, hInv.2.2.2.1], by rw [hm4]; exact hInv.2.2.2.2.1,
        by rw [hm4, hInv.2.2.2.2.2.1], by rw [hm4, hInv.2.2.2.2.2.2.1],
        by rw [hm4, hInv.2.2.2.2.2.2.2.1], by rw [hm4, hInv.2.2.2.2.2.2.2.2.1],
        fun w hw => by rw [hm4]; exact hInv.2.2.2.2.2.2.2.2.2.1 w hw,
        fun w hw1 hw2 => by rw [hm4]; exact hInv.2.2.2.2.2.2.2.2.2.2.1 w hw1 hw2,
        by rw [hm4, hCur0.1], by rw [hm4, hCur0.2]⟩
    · -- Slow flush path (`widx = 16`, so `rem0 = 128`, `bs.length = 128 * (nf0 + 1)`):
      simp only [VmState.getReg, hsA3.1, hsA3.2.2.1] at heq16
      have hw16 : rem0 / 8 = 16 := (gl_ofNat_inj_of_lt (by rw [gl_order_val]; decide)
        (by rw [gl_order_val]; have : rem0 ≤ 128 := by unfold rem0 nf0 b2NumFull; split <;> omega
            omega) heq16).symm
      have hrem128 : rem0 = 128 := by
        have hle128 : rem0 ≤ 128 := by unfold rem0 nf0 b2NumFull; split <;> omega
        omega
      have hm4 : stA4.mem = st0.mem := by rw [hst4, hsA3.2.2.2.2]
      obtain ⟨fF, stF, hfF, hsF, hpcF, ⟨hFR1, hFR3, hFSP, hFA0, hFB2N, hFFr, hFSt⟩, hrunF⟩ :=
        exec_pushByte_flush hret hpcOrd hflushOrd hzOrd hf8Ord hf5Ord hspLo hspHi hb hLen hrem128
          hcPushRa hcFlPreS hcFlCall hcFlMidS hcFlPop hcFlEndS hFlush hZero hFeed8 hFeed5
          f4 stA4 (by rw [hst4])
          ⟨by rw [hst4, hsA3.2.2.2.1], by rw [hm4, hSP], by rw [hm4, hArg0],
           by rw [hm4]; exact hhOrd, by rw [hm4]; exact hInv⟩ hrunA4
      exact ⟨fF, stF, by omega, by omega, hpcF, hFR1, hFR3, hFSP, hFA0,
        by rw [hm4] at hFB2N; exact hFB2N, fun a ha => by rw [hFFr a ha, hm4], hFSt, hrunF⟩
  -- Now at `pc + 41` (`noflushPc`): execute byte insertion + branch on `biw + 1 ∈ {4, 8, other}`!
  obtain ⟨fN, stN, hfN, hsN, hpcN, hNR1, hNR3, hNSP, hNArg0, hNB2N, hNFr,
    ⟨nf', rem', hremLt, hlenEq, hnfNext, hNTot, hNIsF, hNDom, hNWidx, hNBiw, hNTmp, hNMul,
     hNWlt, hNWge, hNLo, hNHi⟩, hrunN⟩ := hAtNoFlush
  set widx := rem' / 8
  set biw := rem' % 8
  have hbiwLt : biw < 8 := Nat.mod_lt _ (by decide)
  have hwidxLt : widx < 16 := by omega
  -- Execute `hcAddCur` (`11` instrs at `pc + 41`) + `hcSet1b` (`2` at `pc + 52`):
  have ⟨hcA5, hcA6⟩ := codeAt_split (show CodeAt prog (pc + 41)
      ([insLoadMem Ram.ARG0, insMovFromR0 2, insLoadMem Ram.BLK_BYTE_MUL, insMulR 2, insMovFromR0 2] ++
       [insLoadMem Ram.BLK_TMP, insMovFromR0 1, insLoadMem Ram.BLK_CUR_LO, insAddR 2,
        insExt5FromR0, insStoreMem Ram.BLK_CUR_LO]) from hcAddCur) (n := 5)
  obtain ⟨fd1, std1, hfd1, hsd1, hpcd1, ⟨_, hqd1⟩, hrund1⟩ := exec_loadMem (codeAt_head hcA5) fN stN hpcN trivial hrunN
  obtain ⟨fd2, std2, hfd2, hsd2, hpcd2, hqd2, hrund2⟩ := exec_movFromR0 2 (by decide) (codeAt_head (codeAt_tail hcA5)) fd1 std1 hpcd1 trivial hrund1
  obtain ⟨fd3, std3, hfd3, hsd3, hpcd3, ⟨_, hqd3⟩, hrund3⟩ := exec_loadMem (codeAt_head (codeAt_tail (codeAt_tail hcA5))) fd2 std2 hpcd2 trivial hrund2
  obtain ⟨fd4, std4, hfd4, hsd4, hpcd4, hqd4, hrund4⟩ := exec_mulR 2 (by decide) (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hcA5)))) fd3 std3 hpcd3 trivial hrund3
  obtain ⟨fd5, std5, hfd5, hsd5, hpcd5, hqd5, hrund5⟩ := exec_movFromR0 2 (by decide) (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hcA5))))) fd4 std4 hpcd4 trivial hrund4
  have hStD5 : std5.r1 = Goldilocks.ofNat 0 ∧ std5.r2 = Goldilocks.ofNat (256 ^ (biw % 4) * b) ∧
      std5.r3 = Goldilocks.ofNat retPc ∧ std5.mem = stN.mem := by
    rw [hqd5, hqd4, hqd3, hqd2, hqd1]
    simp [VmState.setReg, VmState.getReg, hNR1, hNR3, zero_add_p (a := Ram.ARG0) (by decide),
      zero_add_p (a := Ram.BLK_BYTE_MUL) (by decide), hNArg0, hNMul, GoldilocksExt5.embed, gl_mul_ofNat_eq]
  obtain ⟨fd6, std6, hfd6, hsd6, hpcd6, ⟨_, hqd6⟩, hrund6⟩ := exec_loadMem (codeAt_head hcA6) fd5 std5 (by clear * - hpcd5; omega) trivial hrund5
  obtain ⟨fd7, std7, hfd7, hsd7, hpcd7, hqd7, hrund7⟩ := exec_movFromR0 1 (by decide) (codeAt_head (codeAt_tail hcA6)) fd6 std6 hpcd6 trivial hrund6
  obtain ⟨fd8, std8, hfd8, hsd8, hpcd8, ⟨_, hqd8⟩, hrund8⟩ := exec_loadMem (codeAt_head (codeAt_tail (codeAt_tail hcA6))) fd7 std7 hpcd7 trivial hrund7
  obtain ⟨fd9, std9, hfd9, hsd9, hpcd9, hqd9, hrund9⟩ := exec_addR 2 (by decide) (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hcA6)))) fd8 std8 hpcd8 trivial hrund8
  obtain ⟨fd10, std10, hfd10, hsd10, hpcd10, hqd10, hrund10⟩ := exec_ext5FromR0 (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hcA6))))) fd9 std9 hpcd9 trivial hrund9
  obtain ⟨fd11, std11, hfd11, hsd11, hpcd11, ⟨_, hqd11⟩, hrund11⟩ := exec_storeMem (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hcA6)))))) fd10 std10 hpcd10 trivial hrund10
  obtain ⟨fd12, std12, hfd12, hsd12, hpcd12, hqd12, hrund12⟩ :=
    exec_emitSetReg_ne0 (pc := pc + 52) (dst := 1) (val := 0) (by decide) (by decide) hcSet1b fd11 std11 (by clear * - hpcd11; omega) trivial hrund11
  set targetSlot := if biw < 4 then Ram.BLK_CUR_LO else Ram.BLK_CUR_HI
  have hSlotEq : ((Goldilocks.ofNat (if biw < 4 then 0 else 1)).add (Goldilocks.ofNat Ram.BLK_CUR_LO)).toNat = targetSlot := by
    by_cases h4 : biw < 4
    · simp only [targetSlot, h4, ↓reduceIte]; exact zero_add_p (by decide)
    · simp only [targetSlot, h4, ↓reduceIte]; rw [gl_add_ofNat_eq, gl_toNat_ofNat_of_lt (by rw [gl_order_val]; decide)]; rfl
  have hStD12 : std12.r1 = Goldilocks.ofNat 0 ∧ std12.r3 = Goldilocks.ofNat retPc ∧
      std12.mem = memWrite stN.mem targetSlot
        (GoldilocksExt5.embed ((stN.mem targetSlot).c0.add (Goldilocks.ofNat (256 ^ (biw % 4) * b)))) := by
    rw [hqd12, hqd11, hqd10, hqd9, hqd8, hqd7, hqd6]
    simp [VmState.setReg, VmState.getReg, hStD5.1, hStD5.2.1, hStD5.2.2.1, hStD5.2.2.2,
      zero_add_p (a := Ram.BLK_TMP) (by decide), hNTmp, GoldilocksExt5.embed, hSlotEq]
  -- Execute `hcIncBr` (`13` instrs at `pc + 54`): `BLK_TOTAL_BYTES += 1`, `BLK_BYTE_IN_WORD += 1`, branch on `4` / `8`:
  have ⟨hcI8, hcI5⟩ := codeAt_split (show CodeAt prog (pc + 54)
      ([insLoadMem Ram.BLK_TOTAL_BYTES, insAddi 1, insExt5FromR0, insStoreMem Ram.BLK_TOTAL_BYTES,
        insLoadMem Ram.BLK_BYTE_IN_WORD, insAddi 1, insExt5FromR0, insStoreMem Ram.BLK_BYTE_IN_WORD] ++
       [insMovFromR0 2, insMoviNat 4, insBeq 2 (pc + 74), insMoviNat 8, insBeq 2 (pc + 79)]) from hcIncBr) (n := 8)
  obtain ⟨fe1, ste1, hfe1, hse1, hpce1, ⟨_, hqe1⟩, hrune1⟩ := exec_loadMem (codeAt_head hcI8) fd12 std12 hpcd12 trivial hrund12
  obtain ⟨fe2, ste2, hfe2, hse2, hpce2, hqe2, hrune2⟩ := exec_addi 1 (codeAt_head (codeAt_tail hcI8)) fe1 ste1 hpce1 trivial hrune1
  obtain ⟨fe3, ste3, hfe3, hse3, hpce3, hqe3, hrune3⟩ := exec_ext5FromR0 (codeAt_head (codeAt_tail (codeAt_tail hcI8))) fe2 ste2 hpce2 trivial hrune2
  obtain ⟨fe4, ste4, hfe4, hse4, hpce4, ⟨_, hqe4⟩, hrune4⟩ := exec_storeMem (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hcI8)))) fe3 ste3 hpce3 trivial hrune3
  have hcI4b := codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hcI8)))
  obtain ⟨fe5, ste5, hfe5, hse5, hpce5, ⟨_, hqe5⟩, hrune5⟩ := exec_loadMem (codeAt_head hcI4b) fe4 ste4 hpce4 trivial hrune4
  obtain ⟨fe6, ste6, hfe6, hse6, hpce6, hqe6, hrune6⟩ := exec_addi 1 (codeAt_head (codeAt_tail hcI4b)) fe5 ste5 hpce5 trivial hrune5
  obtain ⟨fe7, ste7, hfe7, hse7, hpce7, hqe7, hrune7⟩ := exec_ext5FromR0 (codeAt_head (codeAt_tail (codeAt_tail hcI4b))) fe6 ste6 hpce6 trivial hrune6
  obtain ⟨fe8, ste8, hfe8, hse8, hpce8, ⟨_, hqe8⟩, hrune8⟩ := exec_storeMem (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hcI4b)))) fe7 ste7 hpce7 trivial hrune7
  obtain ⟨fe9, ste9, hfe9, hse9, hpce9, hqe9, hrune9⟩ := exec_movFromR0 2 (by decide) (codeAt_head hcI5) fe8 ste8 (by clear * - hpce8; omega) trivial hrune8
  obtain ⟨fe10, ste10, hfe10, hse10, hpce10, hqe10, hrune10⟩ := exec_moviNat 4 (codeAt_head (codeAt_tail hcI5)) fe9 ste9 hpce9 trivial hrune9
  have hTargNeTot : Ram.BLK_TOTAL_BYTES ≠ targetSlot := by dsimp only [targetSlot]; split <;> decide
  have hTargNeBiw : Ram.BLK_BYTE_IN_WORD ≠ targetSlot := by dsimp only [targetSlot]; split <;> decide
  have hStE10 : ste10.r0 = Goldilocks.ofNat 4 ∧ ste10.r1 = Goldilocks.ofNat 0 ∧
      ste10.r2 = Goldilocks.ofNat (biw + 1) ∧ ste10.r3 = Goldilocks.ofNat retPc ∧
      ste10.mem = memWrite (memWrite std12.mem
        Ram.BLK_TOTAL_BYTES (GoldilocksExt5.embed (Goldilocks.ofNat (bs.length + 1))))
        Ram.BLK_BYTE_IN_WORD (GoldilocksExt5.embed (Goldilocks.ofNat (biw + 1))) := by
    have hD12Tot : std12.mem Ram.BLK_TOTAL_BYTES = GoldilocksExt5.embed (Goldilocks.ofNat bs.length) := by
      rw [hStD12.2.2, memWrite_ne hTargNeTot, hNTot]
    have hD12Biw : std12.mem Ram.BLK_BYTE_IN_WORD = GoldilocksExt5.embed (Goldilocks.ofNat biw) := by
      rw [hStD12.2.2, memWrite_ne hTargNeBiw, hNBiw]
    have hStE4 : ste4.r1 = Goldilocks.ofNat 0 ∧ ste4.r3 = Goldilocks.ofNat retPc ∧
        ste4.mem = memWrite std12.mem Ram.BLK_TOTAL_BYTES (GoldilocksExt5.embed (Goldilocks.ofNat (bs.length + 1))) := by
      rw [hqe4, hqe3, hqe2, hqe1]
      simp only [hStD12.1, hStD12.2.1, zero_add_p (a := Ram.BLK_TOTAL_BYTES) (by decide), hD12Tot]
      simp [GoldilocksExt5.embed, gl_add_ofNat_eq]
    rw [hqe10, hqe9, hqe8, hqe7, hqe6, hqe5]
    simp only [VmState.setReg, hStE4.1, hStE4.2.1, hStE4.2.2,
      zero_add_p (a := Ram.BLK_BYTE_IN_WORD) (by decide),
      memWrite_ne (show Ram.BLK_BYTE_IN_WORD ≠ Ram.BLK_TOTAL_BYTES by decide), hD12Biw]
    simp [GoldilocksExt5.embed, gl_add_ofNat_eq]
  -- Branch 1: `biw + 1 == 4` (`biw = 3`) vs `≠ 4`:
  obtain ⟨fe11, ste11, hfe11, hse11, hrune11, hbr4⟩ :=
    exec_beq_split (rs := 2) (target := pc + 74) (by decide) (by clear * - hpcOrd; omega)
      (codeAt_head (codeAt_tail (codeAt_tail hcI5))) hpce10 hrune10
  have hAddLo : biw < 4 →
      (stN.mem Ram.BLK_CUR_LO).c0.add (Goldilocks.ofNat (256 ^ (biw % 4) * b)) =
      Goldilocks.ofNat ((stN.mem Ram.BLK_CUR_LO).c0.toNat + b * 256 ^ biw) := fun h4 => by
    rw [show biw % 4 = biw from Nat.mod_eq_of_lt h4, Nat.mul_comm]
    conv_lhs => rw [← gl_ofNat_toNat (stN.mem Ram.BLK_CUR_LO).c0]
    exact gl_add_ofNat_eq _ _
  have hAddHi : ¬ (biw < 4) →
      (stN.mem Ram.BLK_CUR_HI).c0.add (Goldilocks.ofNat (256 ^ (biw % 4) * b)) =
      Goldilocks.ofNat ((stN.mem Ram.BLK_CUR_HI).c0.toNat + b * 256 ^ (biw - 4)) := fun hge => by
    rw [show biw % 4 = biw - 4 by omega, Nat.mul_comm]
    conv_lhs => rw [← gl_ofNat_toNat (stN.mem Ram.BLK_CUR_HI).c0]
    exact gl_add_ofNat_eq _ _
  rcases hbr4 with ⟨h4eq, hste11⟩ | ⟨h4ne, hste11⟩
  · -- Case `biw = 3`: execute `hcRst` (`pc + 74 .. pc + 79`)!
    simp only [VmState.getReg, hStE10.1, hStE10.2.2.1] at h4eq
    have hbiw3 : biw = 3 := by
      have := (gl_ofNat_inj_of_lt (by rw [gl_order_val]; decide) (by rw [gl_order_val]; omega) h4eq).symm
      omega
    obtain ⟨fg1, stg1, hfg1, hsg1, hpcg1, hqg1, hrung1⟩ := exec_moviNat 1 (codeAt_head hcRst) fe11 ste11 (by rw [hste11]) trivial hrune11
    obtain ⟨fg2, stg2, hfg2, hsg2, hpcg2, hqg2, hrung2⟩ := exec_ext5FromR0 (codeAt_head (codeAt_tail hcRst)) fg1 stg1 hpcg1 trivial hrung1
    obtain ⟨fg3, stg3, hfg3, hsg3, hpcg3, ⟨_, hqg3⟩, hrung3⟩ := exec_storeMem (codeAt_head (codeAt_tail (codeAt_tail hcRst))) fg2 stg2 hpcg2 trivial hrung2
    obtain ⟨fg4, stg4, hfg4, hsg4, hpcg4, ⟨_, hqg4⟩, hrung4⟩ := exec_storeMem (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hcRst)))) fg3 stg3 hpcg3 trivial hrung3
    have hStG4 : stg4.r3 = Goldilocks.ofNat retPc ∧
        stg4.mem = memWrite (memWrite ste10.mem
          Ram.BLK_BYTE_MUL (GoldilocksExt5.embed (Goldilocks.ofNat 1)))
          Ram.BLK_TMP (GoldilocksExt5.embed (Goldilocks.ofNat 1)) := by
      rw [hqg4, hqg3, hqg2, hqg1, hste11]
      simp [hStE10.2.1, hStE10.2.2.2.1, zero_add_p (a := Ram.BLK_BYTE_MUL) (by decide),
        zero_add_p (a := Ram.BLK_TMP) (by decide)]
    obtain ⟨fg5, stg5, hfg5, hsg5, hpcg5, hqg5, hrung5⟩ :=
      exec_ret hret (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hcRst)))))
        fg4 stg4 hpcg4 hStG4.1 hrung4
    have hmg5 : stg5.mem = stg4.mem := by rw [hqg5]
    have hStgLo : stg5.mem Ram.BLK_CUR_LO = GoldilocksExt5.embed (Goldilocks.ofNat ((stN.mem Ram.BLK_CUR_LO).c0.toNat + b * 256 ^ 3)) := by
      rw [hmg5, hStG4.2, memWrite_ne (by decide), memWrite_ne (by decide), hStE10.2.2.2.2,
          memWrite_ne (by decide), memWrite_ne (by decide), hStD12.2.2]
      have hts : targetSlot = Ram.BLK_CUR_LO := by simp [targetSlot, hbiw3]
      rw [hts, memWrite_same, ← hbiw3, hAddLo (by omega), hbiw3]
    have hStgHi : stg5.mem Ram.BLK_CUR_HI = GoldilocksExt5.embed (Goldilocks.ofNat (stN.mem Ram.BLK_CUR_HI).c0.toNat) := by
      rw [hmg5, hStG4.2, memWrite_ne (by decide), memWrite_ne (by decide), hStE10.2.2.2.2,
          memWrite_ne (by decide), memWrite_ne (by decide), hStD12.2.2]
      have hts : targetSlot = Ram.BLK_CUR_LO := by simp [targetSlot, hbiw3]
      rw [hts, memWrite_ne (by decide), hNHi]; dsimp only [GoldilocksExt5.embed]; rw [gl_ofNat_toNat]
    refine ⟨fg5, stg5,
      by clear * - hf0 hf1 hf2 hf3 hf4 hfN hfd1 hfd2 hfd3 hfd4 hfd5 hfd6 hfd7 hfd8 hfd9 hfd10 hfd11 hfd12 hfe1 hfe2 hfe3 hfe4 hfe5 hfe6 hfe7 hfe8 hfe9 hfe10 hfe11 hfg1 hfg2 hfg3 hfg4 hfg5; omega,
      by clear * - hs0 hs1 hs2 hs3 hs4 hsN hsd1 hsd2 hsd3 hsd4 hsd5 hsd6 hsd7 hsd8 hsd9 hsd10 hsd11 hsd12 hse1 hse2 hse3 hse4 hse5 hse6 hse7 hse8 hse9 hse10 hse11 hsg1 hsg2 hsg3 hsg4 hsg5; omega,
      hpcg5, ⟨?_, by rw [hqg5, hStG4.1, hr3], ?_, ?_, ?_⟩, hrung5⟩
    · rw [hmg5, hStG4.2, memWrite_ne (by decide), memWrite_ne (by decide), hStE10.2.2.2.2,
          memWrite_ne (by decide), memWrite_ne (by decide), hStD12.2.2,
          memWrite_ne (by dsimp only [targetSlot]; split <;> decide), hNSP]
    · rw [hmg5, hStG4.2, memWrite_ne (by decide), memWrite_ne (by decide), hStE10.2.2.2.2,
          memWrite_ne (by decide), memWrite_ne (by decide), hStD12.2.2,
          memWrite_ne (by dsimp only [targetSlot]; split <;> decide)]; exact hNB2N
    · apply b2StreamInv_pushByte_finish tape stN.mem stg5.mem domId b nf' rem' bs hInv.1 hb hLen
        hremLt hlenEq hnfNext hNTot hNIsF hNDom hNWidx hNWlt hNWge hNLo hNHi hNBiw hNTmp hNMul
      · rw [hmg5, hStG4.2, memWrite_ne (by decide), memWrite_ne (by decide), hStE10.2.2.2.2, memWrite_ne (by decide), memWrite_same]
      · rw [hmg5, hStG4.2, memWrite_ne (by decide), memWrite_ne (by decide), hStE10.2.2.2.2, memWrite_ne (by decide), memWrite_ne (by decide), hStD12.2.2, memWrite_ne (by dsimp only [targetSlot]; split <;> decide)]
      · rw [hmg5, hStG4.2, memWrite_ne (by decide), memWrite_ne (by decide), hStE10.2.2.2.2, memWrite_ne (by decide), memWrite_ne (by decide), hStD12.2.2, memWrite_ne (by dsimp only [targetSlot]; split <;> decide)]
      · change _ = GoldilocksExt5.embed (Goldilocks.ofNat (if biw = 7 then widx + 1 else widx))
        simp only [hbiw3, Nat.reduceEqDiff, ↓reduceIte]
        rw [hmg5, hStG4.2, memWrite_ne (by decide), memWrite_ne (by decide), hStE10.2.2.2.2, memWrite_ne (by decide), memWrite_ne (by decide), hStD12.2.2, memWrite_ne (by dsimp only [targetSlot]; split <;> decide), hNWidx]
      · change _ = GoldilocksExt5.embed (Goldilocks.ofNat ((biw + 1) % 8))
        rw [hmg5, hStG4.2, memWrite_ne (by decide), memWrite_ne (by decide), hStE10.2.2.2.2, memWrite_same, hbiw3]
      · change _ = GoldilocksExt5.embed (Goldilocks.ofNat (if (biw + 1) % 8 < 4 then 0 else 1))
        simp only [hbiw3]; rw [hmg5, hStG4.2, memWrite_same]; rfl
      · change _ = GoldilocksExt5.embed (Goldilocks.ofNat (256 ^ (((biw + 1) % 8) % 4)))
        simp only [hbiw3]; rw [hmg5, hStG4.2, memWrite_ne (by decide), memWrite_same]; rfl
      · change _ = GoldilocksExt5.embed (Goldilocks.ofNat (if biw = 7 then 0 else if biw < 4 then (stN.mem Ram.BLK_CUR_LO).c0.toNat + b * 256 ^ biw else (stN.mem Ram.BLK_CUR_LO).c0.toNat))
        rw [hbiw3]; exact hStgLo
      · change _ = GoldilocksExt5.embed (Goldilocks.ofNat (if biw = 7 then 0 else if biw < 4 then (stN.mem Ram.BLK_CUR_HI).c0.toNat else (stN.mem Ram.BLK_CUR_HI).c0.toNat + b * 256 ^ (biw - 4)))
        rw [hbiw3]; exact hStgHi
      · intro w hw
        change _ = if biw = 7 ∧ w = widx then _ else _
        simp only [hbiw3, Nat.reduceEqDiff, false_and, ↓reduceIte]
        rw [hmg5, hStG4.2, memWrite_ne (by unfold Ram.BLK_W Ram.BLK_TMP; omega),
            memWrite_ne (by unfold Ram.BLK_W Ram.BLK_BYTE_MUL; omega), hStE10.2.2.2.2,
            memWrite_ne (by unfold Ram.BLK_W Ram.BLK_BYTE_IN_WORD; omega),
            memWrite_ne (by unfold Ram.BLK_W Ram.BLK_TOTAL_BYTES; omega), hStD12.2.2,
            memWrite_ne (by dsimp only [targetSlot]; split <;> (dsimp only [Ram.BLK_W, Ram.BLK_CUR_LO, Ram.BLK_CUR_HI]; omega))]
    · intro a ha
      have hne : a ≠ Ram.BLK_TMP ∧ a ≠ Ram.BLK_BYTE_MUL ∧ a ≠ Ram.BLK_BYTE_IN_WORD ∧
          a ≠ Ram.BLK_TOTAL_BYTES ∧ a ≠ targetSlot := by
        have h1 : ¬ B2StreamFootprint a := fun h => ha (Or.inl h)
        refine ⟨fun h => h1 (by simp [B2StreamFootprint, h]), fun h => h1 (by simp [B2StreamFootprint, h]),
          fun h => h1 (by simp [B2StreamFootprint, h]), fun h => h1 (by simp [B2StreamFootprint, h]),
          fun h => h1 (by dsimp only [targetSlot] at h; split at h <;> simp [B2StreamFootprint, h])⟩
      rw [hmg5, hStG4.2, memWrite_ne hne.1, memWrite_ne hne.2.1, hStE10.2.2.2.2,
          memWrite_ne hne.2.2.1, memWrite_ne hne.2.2.2.1, hStD12.2.2, memWrite_ne hne.2.2.2.2, hNFr a ha]
  · -- `biw ≠ 3`: check `biw + 1 == 8` (`biw = 7`) vs `biw ∈ {0, 1, 2, 4, 5, 6}`!
    simp only [VmState.getReg, hStE10.1, hStE10.2.2.1] at h4ne
    have hbiwNe3 : biw ≠ 3 := fun h => h4ne (by rw [h])
    obtain ⟨fe12, ste12, hfe12, hse12, hpce12, hqe12, hrune12⟩ :=
      exec_moviNat 8 (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hcI5)))) fe11 ste11 (by rw [hste11]) trivial hrune11
    obtain ⟨fe13, ste13, hfe13, hse13, hrune13, hbr8⟩ :=
      exec_beq_split (rs := 2) (target := pc + 79) (by decide) (by clear * - hpcOrd; omega)
        (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hcI5))))) hpce12 hrune12
    rcases hbr8 with ⟨h8eq, hste13⟩ | ⟨h8ne, hste13⟩
    · -- Case `biw = 7`: commit word `[lo, hi]` into `BLK_W[widx]` via `exec_pushByte_commit`!
      simp only [VmState.getReg, hqe12, hste11, hStE10.2.2.1] at h8eq
      have hbiw7 : biw = 7 := by
        have := (gl_ofNat_inj_of_lt (by rw [gl_order_val]; decide) (by rw [gl_order_val]; omega) h8eq).symm
        omega
      have hts7 : targetSlot = Ram.BLK_CUR_HI := by simp [targetSlot, hbiw7]
      have hSte13 : ste13.r1 = Goldilocks.ofNat 0 ∧ ste13.r3 = Goldilocks.ofNat retPc ∧ ste13.mem = ste10.mem := by
        rw [hste13, hqe12, hste11]; exact ⟨hStE10.2.1, hStE10.2.2.2.1, rfl⟩
      have hHi7 : ste10.mem Ram.BLK_CUR_HI = GoldilocksExt5.embed (Goldilocks.ofNat ((stN.mem Ram.BLK_CUR_HI).c0.toNat + b * 256 ^ 3)) := by
        rw [hStE10.2.2.2.2, memWrite_ne (by decide), memWrite_ne (by decide), hStD12.2.2, hts7, memWrite_same,
            hAddHi (by omega), hbiw7]
      have hLo7 : ste10.mem Ram.BLK_CUR_LO = GoldilocksExt5.embed (stN.mem Ram.BLK_CUR_LO).c0 := by
        rw [hStE10.2.2.2.2, memWrite_ne (by decide), memWrite_ne (by decide), hStD12.2.2, hts7, memWrite_ne (by decide), hNLo]; rfl
      have hWidx7 : ste10.mem Ram.BLK_WORD_IDX = GoldilocksExt5.embed (Goldilocks.ofNat widx) := by
        rw [hStE10.2.2.2.2, memWrite_ne (by decide), memWrite_ne (by decide), hStD12.2.2, hts7, memWrite_ne (by decide), hNWidx]
      obtain ⟨fm8, stm8, hfm8, hsm8, hpcm8,
          ⟨hM8r3, hM8Widx, hM8Biw, hM8Tmp, hM8Lo, hM8Hi, hM8Mul, hM8W, hM8Keep⟩, hrunm8⟩ :=
        exec_pushByte_commit (pc := pc) (retPc := retPc) (widx := widx)
          (lo := (stN.mem Ram.BLK_CUR_LO).c0)
          (hi := Goldilocks.ofNat ((stN.mem Ram.BLK_CUR_HI).c0.toNat + b * 256 ^ 3))
          hret hwidxLt hcComm fe13 ste13 (by rw [hste13])
          ⟨hSte13.1, hSte13.2.1, by rw [hSte13.2.2, hLo7], by rw [hSte13.2.2, hHi7], by rw [hSte13.2.2, hWidx7]⟩
          hrune13
      have hKeepNonBlk : ∀ a, a ≠ Ram.BLK_W + widx → a ≠ Ram.BLK_BYTE_MUL → a ≠ Ram.BLK_CUR_HI →
          a ≠ Ram.BLK_CUR_LO → a ≠ Ram.BLK_TMP → a ≠ Ram.BLK_BYTE_IN_WORD → a ≠ Ram.BLK_WORD_IDX →
          a ≠ StdRam.S14 → a ≠ Ram.BLK_TOTAL_BYTES → stm8.mem a = stN.mem a := fun a h1 h2 h3 h4 h5 h6 h7 h8 h9 => by
        rw [hM8Keep a h1 h2 h3 h4 h5 h6 h7 h8, hSte13.2.2, hStE10.2.2.2.2,
            memWrite_ne h6, memWrite_ne h9, hStD12.2.2, hts7, memWrite_ne h3]
      refine ⟨fm8, stm8,
        by clear * - hf0 hf1 hf2 hf3 hf4 hfN hfd1 hfd2 hfd3 hfd4 hfd5 hfd6 hfd7 hfd8 hfd9 hfd10 hfd11 hfd12 hfe1 hfe2 hfe3 hfe4 hfe5 hfe6 hfe7 hfe8 hfe9 hfe10 hfe11 hfe12 hfe13 hfm8; omega,
        by clear * - hs0 hs1 hs2 hs3 hs4 hsN hsd1 hsd2 hsd3 hsd4 hsd5 hsd6 hsd7 hsd8 hsd9 hsd10 hsd11 hsd12 hse1 hse2 hse3 hse4 hse5 hse6 hse7 hse8 hse9 hse10 hse11 hse12 hse13 hsm8; omega,
        hpcm8, ⟨?_, by rw [hM8r3, hr3], ?_, ?_, ?_⟩, hrunm8⟩
      · rw [hKeepNonBlk Ram.SP (by unfold Ram.BLK_W Ram.SP; omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hNSP]
      · rw [hKeepNonBlk Ram.B2_NEXT_H (by unfold Ram.BLK_W Ram.B2_NEXT_H; omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hNB2N
      · apply b2StreamInv_pushByte_finish tape stN.mem stm8.mem domId b nf' rem' bs hInv.1 hb hLen
          hremLt hlenEq hnfNext hNTot hNIsF hNDom hNWidx hNWlt hNWge hNLo hNHi hNBiw hNTmp hNMul
        · rw [hM8Keep Ram.BLK_TOTAL_BYTES (by unfold Ram.BLK_W Ram.BLK_TOTAL_BYTES; omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
              hSte13.2.2, hStE10.2.2.2.2, memWrite_ne (by decide), memWrite_same]
        · exact hKeepNonBlk Ram.BLK_IS_FIRST (by unfold Ram.BLK_W Ram.BLK_IS_FIRST; omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        · exact hKeepNonBlk Ram.BLK_DOM_OR_HPREV (by unfold Ram.BLK_W Ram.BLK_DOM_OR_HPREV; omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        · change _ = GoldilocksExt5.embed (Goldilocks.ofNat (if biw = 7 then widx + 1 else widx))
          simp only [hbiw7, ↓reduceIte]; exact hM8Widx
        · change _ = GoldilocksExt5.embed (Goldilocks.ofNat ((biw + 1) % 8))
          simp only [hbiw7]; exact hM8Biw
        · change _ = GoldilocksExt5.embed (Goldilocks.ofNat (if (biw + 1) % 8 < 4 then 0 else 1))
          simp only [hbiw7]; exact hM8Tmp
        · change _ = GoldilocksExt5.embed (Goldilocks.ofNat (256 ^ (((biw + 1) % 8) % 4)))
          simp only [hbiw7]; exact hM8Mul
        · change _ = GoldilocksExt5.embed (Goldilocks.ofNat (if biw = 7 then 0 else if biw < 4 then (stN.mem Ram.BLK_CUR_LO).c0.toNat + b * 256 ^ biw else (stN.mem Ram.BLK_CUR_LO).c0.toNat))
          simp only [hbiw7, ↓reduceIte]; exact hM8Lo
        · change _ = GoldilocksExt5.embed (Goldilocks.ofNat (if biw = 7 then 0 else if biw < 4 then (stN.mem Ram.BLK_CUR_HI).c0.toNat else (stN.mem Ram.BLK_CUR_HI).c0.toNat + b * 256 ^ (biw - 4)))
          simp only [hbiw7, ↓reduceIte]; exact hM8Hi
        · intro w hw
          change _ = if biw = 7 ∧ w = widx then _ else _
          by_cases hweq : w = widx
          · subst hweq; simp only [hbiw7, and_self, ↓reduceIte]; exact hM8W
          · simp only [hbiw7, hweq, and_false, ↓reduceIte]
            exact hKeepNonBlk (Ram.BLK_W + w) (by omega) (by unfold Ram.BLK_W Ram.BLK_BYTE_MUL; omega)
              (by unfold Ram.BLK_W Ram.BLK_CUR_HI; omega) (by unfold Ram.BLK_W Ram.BLK_CUR_LO; omega)
              (by unfold Ram.BLK_W Ram.BLK_TMP; omega) (by unfold Ram.BLK_W Ram.BLK_BYTE_IN_WORD; omega)
              (by unfold Ram.BLK_W Ram.BLK_WORD_IDX; omega) (by unfold Ram.BLK_W StdRam.S14; omega)
              (by unfold Ram.BLK_W Ram.BLK_TOTAL_BYTES; omega)
      · intro a ha
        have h1 : ¬ B2StreamFootprint a := fun h => ha (Or.inl h)
        rw [hKeepNonBlk a (fun h => h1 (by simp [B2StreamFootprint, h, hwidxLt]))
          (fun h => h1 (by simp [B2StreamFootprint, h])) (fun h => h1 (by simp [B2StreamFootprint, h]))
          (fun h => h1 (by simp [B2StreamFootprint, h])) (fun h => h1 (by simp [B2StreamFootprint, h]))
          (fun h => h1 (by simp [B2StreamFootprint, h])) (fun h => h1 (by simp [B2StreamFootprint, h]))
          (fun h => h1 (by simp [B2StreamFootprint, h])) (fun h => h1 (by simp [B2StreamFootprint, h])), hNFr a ha]
    · -- Case `biw ∈ {0, 1, 2, 4, 5, 6}`: `BLK_BYTE_MUL *= 256`, `ret` (`hcSet2` + `hcMulRet`)!
      simp only [VmState.getReg, hqe12, hste11, hStE10.2.2.1] at h8ne
      have hbiwNe7 : biw ≠ 7 := fun h => h8ne (by rw [h])
      have hSte13 : ste13.r1 = Goldilocks.ofNat 0 ∧ ste13.r3 = Goldilocks.ofNat retPc ∧ ste13.mem = ste10.mem := by
        rw [hste13, hqe12, hste11]; exact ⟨hStE10.2.1, hStE10.2.2.2.1, rfl⟩
      obtain ⟨fm0, stm0, hfm0, hsm0, hpcm0, hqm0, hrunm0⟩ :=
        exec_emitSetReg_ne0 (pc := pc + 67) (dst := 2) (val := 256) (by decide) (by decide) hcSet2 fe13 ste13 (by rw [hste13]) trivial hrune13
      obtain ⟨fm1, stm1, hfm1, hsm1, hpcm1, ⟨_, hqm1⟩, hrunm1⟩ := exec_loadMem (codeAt_head hcMulRet) fm0 stm0 hpcm0 trivial hrunm0
      obtain ⟨fm2, stm2, hfm2, hsm2, hpcm2, hqm2, hrunm2⟩ := exec_mulR 2 (by decide) (codeAt_head (codeAt_tail hcMulRet)) fm1 stm1 hpcm1 trivial hrunm1
      obtain ⟨fm3, stm3, hfm3, hsm3, hpcm3, hqm3, hrunm3⟩ := exec_ext5FromR0 (codeAt_head (codeAt_tail (codeAt_tail hcMulRet))) fm2 stm2 hpcm2 trivial hrunm2
      obtain ⟨fm4, stm4, hfm4, hsm4, hpcm4, ⟨_, hqm4⟩, hrunm4⟩ := exec_storeMem (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hcMulRet)))) fm3 stm3 hpcm3 trivial hrunm3
      have hpowNext : (Goldilocks.ofNat (256 ^ (biw % 4))).mul (Goldilocks.ofNat 256) =
          Goldilocks.ofNat (256 ^ (((biw + 1) % 8) % 4)) := by
        rw [gl_mul_ofNat_eq]; congr 1
        have hc : biw = 0 ∨ biw = 1 ∨ biw = 2 ∨ biw = 4 ∨ biw = 5 ∨ biw = 6 := by omega
        rcases hc with h | h | h | h | h | h <;> (rw [h]; decide)
      have hStM4 : stm4.r3 = Goldilocks.ofNat retPc ∧
          stm4.mem = memWrite ste10.mem Ram.BLK_BYTE_MUL
            (GoldilocksExt5.embed (Goldilocks.ofNat (256 ^ (((biw + 1) % 8) % 4)))) := by
        rw [hqm4, hqm3, hqm2, hqm1, hqm0]
        simp [VmState.setReg, VmState.getReg, hSte13.1, hSte13.2.1, hSte13.2.2,
          zero_add_p (a := Ram.BLK_BYTE_MUL) (by decide), hStE10.2.2.2.2,
          memWrite_ne (show Ram.BLK_BYTE_MUL ≠ Ram.BLK_BYTE_IN_WORD by decide),
          memWrite_ne (show Ram.BLK_BYTE_MUL ≠ Ram.BLK_TOTAL_BYTES by decide), hStD12.2.2,
          memWrite_ne (show Ram.BLK_BYTE_MUL ≠ targetSlot by dsimp only [targetSlot]; split <;> decide),
          hNMul, GoldilocksExt5.embed, hpowNext]
      obtain ⟨fm5, stm5, hfm5, hsm5, hpcm5, hqm5, hrunm5⟩ :=
        exec_ret hret (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hcMulRet)))))
          fm4 stm4 hpcm4 hStM4.1 hrunm4
      have hmm5 : stm5.mem = stm4.mem := by rw [hqm5]
      refine ⟨fm5, stm5,
        by clear * - hf0 hf1 hf2 hf3 hf4 hfN hfd1 hfd2 hfd3 hfd4 hfd5 hfd6 hfd7 hfd8 hfd9 hfd10 hfd11 hfd12 hfe1 hfe2 hfe3 hfe4 hfe5 hfe6 hfe7 hfe8 hfe9 hfe10 hfe11 hfe12 hfe13 hfm0 hfm1 hfm2 hfm3 hfm4 hfm5; omega,
        by clear * - hs0 hs1 hs2 hs3 hs4 hsN hsd1 hsd2 hsd3 hsd4 hsd5 hsd6 hsd7 hsd8 hsd9 hsd10 hsd11 hsd12 hse1 hse2 hse3 hse4 hse5 hse6 hse7 hse8 hse9 hse10 hse11 hse12 hse13 hsm0 hsm1 hsm2 hsm3 hsm4 hsm5; omega,
        hpcm5, ⟨?_, by rw [hqm5, hStM4.1, hr3], ?_, ?_, ?_⟩, hrunm5⟩
      · rw [hmm5, hStM4.2, memWrite_ne (by decide), hStE10.2.2.2.2, memWrite_ne (by decide), memWrite_ne (by decide),
            hStD12.2.2, memWrite_ne (by dsimp only [targetSlot]; split <;> decide), hNSP]
      · rw [hmm5, hStM4.2, memWrite_ne (by decide), hStE10.2.2.2.2, memWrite_ne (by decide), memWrite_ne (by decide),
            hStD12.2.2, memWrite_ne (by dsimp only [targetSlot]; split <;> decide)]; exact hNB2N
      · apply b2StreamInv_pushByte_finish tape stN.mem stm5.mem domId b nf' rem' bs hInv.1 hb hLen
          hremLt hlenEq hnfNext hNTot hNIsF hNDom hNWidx hNWlt hNWge hNLo hNHi hNBiw hNTmp hNMul
        · rw [hmm5, hStM4.2, memWrite_ne (by decide), hStE10.2.2.2.2, memWrite_ne (by decide), memWrite_same]
        · rw [hmm5, hStM4.2, memWrite_ne (by decide), hStE10.2.2.2.2, memWrite_ne (by decide), memWrite_ne (by decide), hStD12.2.2, memWrite_ne (by dsimp only [targetSlot]; split <;> decide)]
        · rw [hmm5, hStM4.2, memWrite_ne (by decide), hStE10.2.2.2.2, memWrite_ne (by decide), memWrite_ne (by decide), hStD12.2.2, memWrite_ne (by dsimp only [targetSlot]; split <;> decide)]
        · change _ = GoldilocksExt5.embed (Goldilocks.ofNat (if biw = 7 then widx + 1 else widx))
          simp only [hbiwNe7, ↓reduceIte]
          rw [hmm5, hStM4.2, memWrite_ne (by decide), hStE10.2.2.2.2, memWrite_ne (by decide), memWrite_ne (by decide), hStD12.2.2, memWrite_ne (by dsimp only [targetSlot]; split <;> decide), hNWidx]
        · change _ = GoldilocksExt5.embed (Goldilocks.ofNat ((biw + 1) % 8))
          rw [hmm5, hStM4.2, memWrite_ne (by decide), hStE10.2.2.2.2, memWrite_same, show (biw + 1) % 8 = biw + 1 by omega]
        · change _ = GoldilocksExt5.embed (Goldilocks.ofNat (if (biw + 1) % 8 < 4 then 0 else 1))
          rw [hmm5, hStM4.2, memWrite_ne (by decide), hStE10.2.2.2.2, memWrite_ne (by decide), memWrite_ne (by decide), hStD12.2.2, memWrite_ne (by dsimp only [targetSlot]; split <;> decide), hNTmp]
          congr 2; have hc : biw = 0 ∨ biw = 1 ∨ biw = 2 ∨ biw = 4 ∨ biw = 5 ∨ biw = 6 := by omega
          rcases hc with h | h | h | h | h | h <;> (rw [h]; rfl)
        · rw [hmm5, hStM4.2, memWrite_same]
        · change _ = GoldilocksExt5.embed (Goldilocks.ofNat (if biw = 7 then 0 else if biw < 4 then (stN.mem Ram.BLK_CUR_LO).c0.toNat + b * 256 ^ biw else (stN.mem Ram.BLK_CUR_LO).c0.toNat))
          simp only [hbiwNe7, ↓reduceIte]
          rw [hmm5, hStM4.2, memWrite_ne (by decide), hStE10.2.2.2.2, memWrite_ne (by decide), memWrite_ne (by decide), hStD12.2.2]
          by_cases h4 : biw < 4
          · have hts : targetSlot = Ram.BLK_CUR_LO := by simp [targetSlot, h4]
            simp only [h4, ↓reduceIte]; rw [hts, memWrite_same, hAddLo h4]
          · have hts : targetSlot = Ram.BLK_CUR_HI := by simp [targetSlot, h4]
            simp only [h4, ↓reduceIte]; rw [hts, memWrite_ne (by decide), hNLo]; dsimp only [GoldilocksExt5.embed]; rw [gl_ofNat_toNat]
        · change _ = GoldilocksExt5.embed (Goldilocks.ofNat (if biw = 7 then 0 else if biw < 4 then (stN.mem Ram.BLK_CUR_HI).c0.toNat else (stN.mem Ram.BLK_CUR_HI).c0.toNat + b * 256 ^ (biw - 4)))
          simp only [hbiwNe7, ↓reduceIte]
          rw [hmm5, hStM4.2, memWrite_ne (by decide), hStE10.2.2.2.2, memWrite_ne (by decide), memWrite_ne (by decide), hStD12.2.2]
          by_cases h4 : biw < 4
          · have hts : targetSlot = Ram.BLK_CUR_LO := by simp [targetSlot, h4]
            simp only [h4, ↓reduceIte]; rw [hts, memWrite_ne (by decide), hNHi]; dsimp only [GoldilocksExt5.embed]; rw [gl_ofNat_toNat]
          · have hts : targetSlot = Ram.BLK_CUR_HI := by simp [targetSlot, h4]
            simp only [h4, ↓reduceIte]; rw [hts, memWrite_same, hAddHi h4]
        · intro w hw
          change _ = if biw = 7 ∧ w = widx then _ else _
          simp only [hbiwNe7, false_and, ↓reduceIte]
          rw [hmm5, hStM4.2, memWrite_ne (by unfold Ram.BLK_W Ram.BLK_BYTE_MUL; omega), hStE10.2.2.2.2,
              memWrite_ne (by unfold Ram.BLK_W Ram.BLK_BYTE_IN_WORD; omega),
              memWrite_ne (by unfold Ram.BLK_W Ram.BLK_TOTAL_BYTES; omega), hStD12.2.2,
              memWrite_ne (by dsimp only [targetSlot]; split <;> (dsimp only [Ram.BLK_W, Ram.BLK_CUR_LO, Ram.BLK_CUR_HI]; omega))]
      · intro a ha
        have h1 : ¬ B2StreamFootprint a := fun h => ha (Or.inl h)
        rw [hmm5, hStM4.2, memWrite_ne (fun h => h1 (by simp [B2StreamFootprint, h])), hStE10.2.2.2.2,
            memWrite_ne (fun h => h1 (by simp [B2StreamFootprint, h])),
            memWrite_ne (fun h => h1 (by simp [B2StreamFootprint, h])), hStD12.2.2,
            memWrite_ne (fun h => h1 (by dsimp only [targetSlot] at h; split at h <;> simp [B2StreamFootprint, h])), hNFr a ha]

/-- Reusable helper: push 4 packed bytes `[b3, b2, b1, b0, 0]` from `S12` via 4 calls to `sub_b2_push_byte`,
appending `Wire.encU32 v`! Used by both `sub_b2_push_u32_word` and `sub_b2_push_u32_le`. -/
theorem exec_emitPushS12FourBytes {pc pushBytePc flushPc zeroPc feed8Pc feed5Pc sp domId v : Nat}
    {bs : List UInt8}
    (hpcOrd : pc + 28 < Goldilocks.order) (hpbOrd : pushBytePc + 104 < Goldilocks.order)
    (hflushOrd : flushPc + 111 < Goldilocks.order)
    (hzOrd : zeroPc < Goldilocks.order) (hf8Ord : feed8Pc + 100 < Goldilocks.order)
    (hf5Ord : feed5Pc < Goldilocks.order)
    (hspLo : Ram.CALL_STACK_BASE ≤ sp) (hspHi : sp + 4 < Ram.CALL_STACK_BASE + 32)
    (_hv : v < 2 ^ 32) (hLen : bs.length + 4 < 2 ^ 32)
    (hcode : CodeAt prog pc (emitPushS12FourBytes pushBytePc))
    (hPB : CodeAt prog pushBytePc (emitSubB2PushByte pushBytePc flushPc))
    (hFlush : CodeAt prog flushPc (emitSubB2FlushBlock flushPc feed8Pc zeroPc))
    (hZero : CodeAt prog zeroPc emitSubB2ZeroBlk)
    (hFeed8 : CodeAt prog feed8Pc (emitSubB2Feed8Pairs feed5Pc))
    (hFeed5 : CodeAt prog feed5Pc emitSubB2Feed5Pairs) :
    ExecLeadsP prog pubIo memSize tape pc (pc + 28)
      (fun st => st.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        st.mem StdRam.S12 = ⟨Goldilocks.ofNat ((v / 16777216) % 256), Goldilocks.ofNat ((v / 65536) % 256),
          Goldilocks.ofNat ((v / 256) % 256), Goldilocks.ofNat (v % 256), Goldilocks.zero⟩ ∧
        8 * ((st.mem Ram.B2_NEXT_H).c0.toNat + 104) + 8 < Goldilocks.order ∧
        B2StreamInv tape st.mem domId bs)
      (fun st0 st1 =>
        st1.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        (st1.mem Ram.B2_NEXT_H).c0.toNat ≤ (st0.mem Ram.B2_NEXT_H).c0.toNat + 104 ∧
        B2StreamInv tape st1.mem domId (bs ++ Wire.encU32 v) ∧
        MemAgreeOn (fun a => ¬ B2PushByteFootprint sp a) st0.mem st1.mem) := by
  intro fuel st0 hpc ⟨hSP, hS12, hhOrd, hInv⟩ hrun0
  have hlen := emitPushS12FourBytes_length pushBytePc
  unfold emitPushS12FourBytes at hcode hlen
  have hSR : (emitSetReg 1 0).length = 2 := by simp [emitSetReg]
  have ⟨p7, hc3b, l7⟩ := codeAt_peel_r hcode hlen (nx := 23) (ny := 5) rfl
  have ⟨p6, hc3a, l6⟩ := codeAt_peel_r p7 l7 (nx := 21) (ny := 2) hSR
  have ⟨p5, hc2b, l5⟩ := codeAt_peel_r p6 l6 (nx := 16) (ny := 5) rfl
  have ⟨p4, hc2a, l4⟩ := codeAt_peel_r p5 l5 (nx := 14) (ny := 2) hSR
  have ⟨p3, hc1b, l3⟩ := codeAt_peel_r p4 l4 (nx := 9) (ny := 5) rfl
  have ⟨p2, hc1a, l2⟩ := codeAt_peel_r p3 l3 (nx := 7) (ny := 2) hSR
  have ⟨hc0a, hc0b, _⟩ := codeAt_peel_r p2 l2 (nx := 2) (ny := 5) rfl
  clear hcode hlen p7 l7 p6 l6 p5 l5 p4 l4 p3 l3 p2 l2 hSR
  have hS12nf : ¬ B2PushByteFootprint sp StdRam.S12 := by
    unfold B2PushByteFootprint B2StreamFootprint; intro h
    rcases h with (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | ⟨h1, h2⟩) |
      h | h | ⟨_, hcs⟩ | h <;>
      (dsimp only [StdRam.S12, StdRam.S15, Ram.B2_NEXT_H, Ram.SCRATCH0, Ram.RET0, Ram.B2_S0, Ram.B2_S1, StdRam.S14,
        Ram.BLK_TOTAL_BYTES, Ram.BLK_IS_FIRST, Ram.BLK_DOM_OR_HPREV, Ram.BLK_LAST_H,
        Ram.BLK_WORD_IDX, Ram.BLK_BYTE_IN_WORD, Ram.BLK_CUR_LO, Ram.BLK_CUR_HI,
        Ram.BLK_BYTE_MUL, Ram.BLK_TMP, Ram.BLK_W, Ram.ARG0, Ram.SP, Ram.CALL_STACK_BASE] at *; omega)
  have hOneByte : ∀ (p0 limb bVal : Nat) (bsCur : List UInt8)
      (hlimb : limb < 5) (hb : bVal < 256) (hpOrd : p0 + 7 < Goldilocks.order)
      (hLenC : bsCur.length + 1 < 2 ^ 32)
      (hcA : CodeAt prog p0 (emitSetReg 1 0))
      (hcB : CodeAt prog (p0 + 2) [insLoadMem StdRam.S12, insExt5GetLimb limb, insExt5FromR0, insStoreMem Ram.ARG0, insJal pushBytePc])
      (f : Nat) (st : VmState),
      st.pc = p0 →
      st.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) →
      ext5GetLimb (st.mem StdRam.S12) limb = Goldilocks.ofNat bVal →
      8 * ((st.mem Ram.B2_NEXT_H).c0.toNat + 26) + 8 < Goldilocks.order →
      B2StreamInv tape st.mem domId bsCur →
      runMicroVmFuel prog pubIo memSize tape f st = some true →
      ∃ f' st', f' < f ∧ st.step < st'.step ∧ st'.pc = p0 + 7 ∧
        st'.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        st'.mem StdRam.S12 = st.mem StdRam.S12 ∧
        (st'.mem Ram.B2_NEXT_H).c0.toNat ≤ (st.mem Ram.B2_NEXT_H).c0.toNat + 26 ∧
        B2StreamInv tape st'.mem domId (bsCur ++ [UInt8.ofNat bVal]) ∧
        MemAgreeOn (fun a => ¬ B2PushByteFootprint sp a) st.mem st'.mem ∧
        runMicroVmFuel prog pubIo memSize tape f' st' = some true := by
    intro p0 limb bVal bsCur hlimb hb hpOrd hLenC hcA hcB f st hpcC hSPC hLimb hhC hInvC hrunC
    obtain ⟨fa0, sta0, hfa0, hsa0, hpca0, hqa0, hruna0⟩ :=
      exec_emitSetReg_ne0 (dst := 1) (val := 0) (by decide) (by decide) hcA f st hpcC trivial hrunC
    obtain ⟨fa1, sta1, hfa1, hsa1, hpca1, ⟨_, hqa1⟩, hruna1⟩ := exec_loadMem (codeAt_head hcB) fa0 sta0 hpca0 trivial hruna0
    obtain ⟨fa2, sta2, hfa2, hsa2, hpca2, hqa2, hruna2⟩ := exec_ext5GetLimb limb hlimb (codeAt_head (codeAt_tail hcB)) fa1 sta1 hpca1 trivial hruna1
    obtain ⟨fa3, sta3, hfa3, hsa3, hpca3, hqa3, hruna3⟩ := exec_ext5FromR0 (codeAt_head (codeAt_tail (codeAt_tail hcB))) fa2 sta2 hpca2 trivial hruna2
    obtain ⟨fa4, sta4, hfa4, hsa4, hpca4, ⟨_, hqa4⟩, hruna4⟩ := exec_storeMem (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hcB)))) fa3 sta3 hpca3 trivial hruna3
    obtain ⟨fa5, sta5, hfa5, hsa5, hpca5, hqa5, hruna5⟩ :=
      exec_jal (pc := p0 + 6) (target := pushBytePc) (by clear * - hpbOrd; omega)
        (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hcB)))))
        fa4 sta4 (by clear * - hpca4; omega) trivial hruna4
    have hma5 : sta5.r3 = Goldilocks.ofNat (p0 + 7) ∧
        sta5.mem = memWrite st.mem Ram.ARG0 (GoldilocksExt5.embed (Goldilocks.ofNat bVal)) := by
      rw [hqa5, hqa4, hqa3, hqa2, hqa1, hqa0]
      simp [VmState.setReg, zero_add_p (a := StdRam.S12) (by decide),
        zero_add_p (a := Ram.ARG0) (by decide), hLimb]
    have hInv5 : B2StreamInv tape sta5.mem domId bsCur :=
      b2StreamInv_congr_mem (fun a ha => by
        rw [hma5.2, memWrite_ne (fun h => not_b2StreamFootprint_of_eq (Or.inl h) ha)]) hInvC
    obtain ⟨fa6, sta6, hfa6, hsa6, hpca6, ⟨hSP6, _, hB2N6, hInv6, hFr6⟩, hruna6⟩ :=
      exec_subB2PushByte (pc := pushBytePc) (flushPc := flushPc) (zeroPc := zeroPc)
        (feed8Pc := feed8Pc) (feed5Pc := feed5Pc) (retPc := p0 + 7) (sp := sp) (domId := domId)
        (b := bVal) (bs := bsCur) (by clear * - hpOrd; omega) hpbOrd hflushOrd hzOrd hf8Ord hf5Ord hspLo hspHi hb hLenC
        hPB hFlush hZero hFeed8 hFeed5 fa5 sta5 hpca5
        ⟨hma5.1, by rw [hma5.2, memWrite_ne (by decide), hSPC], by rw [hma5.2, memWrite_same],
         by rw [hma5.2, memWrite_ne (by decide)]; exact hhC, hInv5⟩ hruna5
    refine ⟨fa6, sta6,
      by clear * - hfa0 hfa1 hfa2 hfa3 hfa4 hfa5 hfa6; omega,
      by clear * - hsa0 hsa1 hsa2 hsa3 hsa4 hsa5 hsa6; omega, hpca6, hSP6,
      by rw [hFr6 _ hS12nf, hma5.2, memWrite_ne (by decide)],
      by rw [hma5.2, memWrite_ne (by decide)] at hB2N6; exact hB2N6, hInv6,
      fun a ha => by rw [hFr6 a ha, hma5.2, memWrite_ne (fun h => ha (Or.inr (Or.inl h)))], hruna6⟩
  obtain ⟨f1, st1, hf1, hs1, hpc1, hSP1, hS12_1, hB1, hInv1, hFr1, hrun1⟩ :=
    hOneByte pc 3 (v % 256) bs (by decide) (Nat.mod_lt _ (by decide)) (by clear * - hpcOrd; omega)
      (by omega) hc0a hc0b fuel st0 hpc hSP (by rw [hS12]; rfl) (by clear * - hhOrd; omega) hInv hrun0
  obtain ⟨f2, st2, hf2, hs2, hpc2, hSP2, hS12_2, hB2, hInv2, hFr2, hrun2⟩ :=
    hOneByte (pc + 7) 2 ((v / 256) % 256) (bs ++ [UInt8.ofNat (v % 256)])
      (by decide) (Nat.mod_lt _ (by decide)) (by clear * - hpcOrd; omega)
      (by simp; omega) hc1a (codeAt_reidx (pc + 7 + 2) hc1b (by clear * -; omega))
      f1 st1 hpc1 hSP1 (by rw [hS12_1, hS12]; rfl) (by clear * - hhOrd hB1; omega) hInv1 hrun1
  obtain ⟨f3, st3, hf3, hs3, hpc3, hSP3, hS12_3, hB3, hInv3, hFr3, hrun3⟩ :=
    hOneByte (pc + 14) 1 ((v / 65536) % 256) ((bs ++ [UInt8.ofNat (v % 256)]) ++ [UInt8.ofNat ((v / 256) % 256)])
      (by decide) (Nat.mod_lt _ (by decide)) (by clear * - hpcOrd; omega)
      (by simp; omega) hc2a (codeAt_reidx (pc + 14 + 2) hc2b (by clear * -; omega))
      f2 st2 (by clear * - hpc2; omega) hSP2 (by rw [hS12_2, hS12_1, hS12]; rfl)
      (by clear * - hhOrd hB1 hB2; omega) hInv2 hrun2
  obtain ⟨f4, st4, hf4, hs4, hpc4, hSP4, _, hB4, hInv4, hFr4, hrun4⟩ :=
    hOneByte (pc + 21) 0 ((v / 16777216) % 256) (((bs ++ [UInt8.ofNat (v % 256)]) ++ [UInt8.ofNat ((v / 256) % 256)]) ++ [UInt8.ofNat ((v / 65536) % 256)])
      (by decide) (Nat.mod_lt _ (by decide)) (by clear * - hpcOrd; omega)
      (by simp; omega) hc3a (codeAt_reidx (pc + 21 + 2) hc3b (by clear * -; omega))
      f3 st3 (by clear * - hpc3; omega) hSP3 (by rw [hS12_3, hS12_2, hS12_1, hS12]; rfl)
      (by clear * - hhOrd hB1 hB2 hB3; omega) hInv3 hrun3
  refine ⟨f4, st4, by clear * - hf1 hf2 hf3 hf4; omega, by clear * - hs1 hs2 hs3 hs4; omega,
    by clear * - hpc4; omega, ⟨hSP4, by clear * - hB1 hB2 hB3 hB4; omega, ?_,
    fun a ha => by rw [hFr4 a ha, hFr3 a ha, hFr2 a ha, hFr1 a ha]⟩, hrun4⟩
  rw [encU32_eq_bytes]
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using hInv4

/-- Helper: execute `emitPuwUnalignedLimb` (`46` instrs), unpacking `limb ∈ {0, 1}` of `S13` and pushing 4 LE bytes. -/
theorem exec_emitPuwUnalignedLimb {pc pushBytePc flushPc zeroPc feed8Pc feed5Pc sp domId limb v : Nat}
    {bs : List UInt8}
    (hlimb : limb < 5) (hv : v < 2 ^ 32)
    (hpcOrd : pc + 46 < Goldilocks.order) (hpbOrd : pushBytePc + 104 < Goldilocks.order)
    (hflushOrd : flushPc + 111 < Goldilocks.order)
    (hzOrd : zeroPc < Goldilocks.order) (hf8Ord : feed8Pc + 100 < Goldilocks.order)
    (hf5Ord : feed5Pc < Goldilocks.order)
    (hspLo : Ram.CALL_STACK_BASE ≤ sp) (hspHi : sp + 4 < Ram.CALL_STACK_BASE + 32)
    (hLen : bs.length + 4 < 2 ^ 32)
    (hcode : CodeAt prog pc (emitPuwUnalignedLimb limb pushBytePc))
    (hPB : CodeAt prog pushBytePc (emitSubB2PushByte pushBytePc flushPc))
    (hFlush : CodeAt prog flushPc (emitSubB2FlushBlock flushPc feed8Pc zeroPc))
    (hZero : CodeAt prog zeroPc emitSubB2ZeroBlk)
    (hFeed8 : CodeAt prog feed8Pc (emitSubB2Feed8Pairs feed5Pc))
    (hFeed5 : CodeAt prog feed5Pc emitSubB2Feed5Pairs) :
    ExecLeadsP prog pubIo memSize tape pc (pc + 46)
      (fun st => st.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        ext5GetLimb (st.mem StdRam.S13) limb = Goldilocks.ofNat v ∧
        8 * ((st.mem Ram.B2_NEXT_H).c0.toNat + 104) + 8 < Goldilocks.order ∧
        B2StreamInv tape st.mem domId bs)
      (fun st0 st1 =>
        st1.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        (st1.mem Ram.B2_NEXT_H).c0.toNat ≤ (st0.mem Ram.B2_NEXT_H).c0.toNat + 104 ∧
        B2StreamInv tape st1.mem domId (bs ++ Wire.encU32 v) ∧
        MemAgreeOn (fun a => ¬ (B2PushByteFootprint sp a ∨ a = StdRam.S12)) st0.mem st1.mem) := by
  intro fuel st0 hpc ⟨hSP, hS13, hhOrd, hInv⟩ hrun0
  have hlen := emitPuwUnalignedLimb_length limb pushBytePc
  unfold emitPuwUnalignedLimb at hcode hlen
  have hSR : (emitSetReg 1 0).length = 2 := by simp [emitSetReg]
  have ⟨p4, hcPush4, l4⟩ := codeAt_peel_r hcode hlen (nx := 18) (ny := 28) (emitPushS12FourBytes_length pushBytePc)
  have ⟨p3, hcSt12, l3⟩ := codeAt_peel_r p4 l4 (nx := 17) (ny := 1) rfl
  have ⟨p2, hcSet1b, l2⟩ := codeAt_peel_r p3 l3 (nx := 15) (ny := 2) hSR
  have ⟨hcSet1a, hcSpl13, _⟩ := codeAt_peel_r p2 l2 (nx := 2) (ny := 13) rfl
  clear hcode hlen p4 l4 p3 l3 p2 l2 hSR
  have ⟨hcS4, hcS9⟩ := codeAt_split (show CodeAt prog (pc + 2)
      ([insLoadMem StdRam.S13, insExt5GetLimb limb, insSplitU64 splitModeByte, insExt5FromR0] ++
       [insMovToR0 1, insSplitU64 splitModeByte, insExt5MulXAddR0,
        insMovToR0 1, insSplitU64 splitModeByte, insExt5MulXAddR0,
        insMovToR0 1, insSplitU64 splitModeByte, insExt5MulXAddR0]) from hcSpl13) (n := 4)
  have ⟨hcS3a, hcS6b⟩ := codeAt_split (show CodeAt prog (pc + 2 + 4)
      ([insMovToR0 1, insSplitU64 splitModeByte, insExt5MulXAddR0] ++
       [insMovToR0 1, insSplitU64 splitModeByte, insExt5MulXAddR0,
        insMovToR0 1, insSplitU64 splitModeByte, insExt5MulXAddR0]) from hcS9) (n := 3)
  have ⟨hcS3b, hcS3c⟩ := codeAt_split (show CodeAt prog (pc + 2 + 4 + 3)
      ([insMovToR0 1, insSplitU64 splitModeByte, insExt5MulXAddR0] ++
       [insMovToR0 1, insSplitU64 splitModeByte, insExt5MulXAddR0]) from hcS6b) (n := 3)
  obtain ⟨f0, sta0, hf0, hs0, hpc0, hq0, hruna0⟩ :=
    exec_emitSetReg_ne0 (dst := 1) (val := 0) (by decide) (by decide) hcSet1a fuel st0 hpc trivial hrun0
  obtain ⟨f1, sta1, hf1, hs1, hpc1, ⟨_, hq1⟩, hruna1⟩ := exec_loadMem (codeAt_head hcS4) f0 sta0 hpc0 trivial hruna0
  obtain ⟨f2, sta2, hf2, hs2, hpc2, hq2, hruna2⟩ := exec_ext5GetLimb limb hlimb (codeAt_head (codeAt_tail hcS4)) f1 sta1 hpc1 trivial hruna1
  obtain ⟨f3, sta3, hf3, hs3, hpc3, hq3, hruna3⟩ := exec_splitU64_byte (codeAt_head (codeAt_tail (codeAt_tail hcS4))) f2 sta2 hpc2 trivial hruna2
  obtain ⟨f4, sta4, hf4, hs4, hpc4, hq4, hruna4⟩ := exec_ext5FromR0 (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hcS4)))) f3 sta3 hpc3 trivial hruna3
  have hvToNat : (Goldilocks.ofNat v).toNat = v := gl_toNat_ofNat_of_lt (Nat.lt_trans hv gl_two32_lt_order)
  have hq0ToNat : (Goldilocks.ofNat (v / 256)).toNat = v / 256 := gl_toNat_ofNat_of_lt (Nat.lt_trans (by omega) gl_two32_lt_order)
  have hq1ToNat : (Goldilocks.ofNat (v / 65536)).toNat = v / 65536 := gl_toNat_ofNat_of_lt (Nat.lt_trans (by omega) gl_two32_lt_order)
  have hq2ToNat : (Goldilocks.ofNat (v / 16777216)).toNat = v / 16777216 := gl_toNat_ofNat_of_lt (Nat.lt_trans (by omega) gl_two32_lt_order)
  have hs4_eq : sta4.r1 = Goldilocks.ofNat (v / 256) ∧
      sta4.e = ⟨Goldilocks.ofNat (v % 256), Goldilocks.zero, Goldilocks.zero, Goldilocks.zero, Goldilocks.zero⟩ ∧
      sta4.mem = st0.mem := by
    rw [hq4, hq3, hq2, hq1, hq0]; simp [VmState.setReg, zero_add_p (a := StdRam.S13) (by decide), hS13, hvToNat, GoldilocksExt5.embed]
  obtain ⟨f5, sta5, hf5, hs5, hpc5, hq5, hruna5⟩ := exec_movToR0 1 (by decide) (codeAt_head hcS3a) f4 sta4 (by clear * - hpc4; omega) trivial hruna4
  obtain ⟨f6, sta6, hf6, hs6, hpc6, hq6, hruna6⟩ := exec_splitU64_byte (codeAt_head (codeAt_tail hcS3a)) f5 sta5 hpc5 trivial hruna5
  obtain ⟨f7, sta7, hf7, hs7, hpc7, hq7, hruna7⟩ :=
    exec_ext5MulXAddR0 (codeAt_head (codeAt_tail (codeAt_tail hcS3a))) f6 sta6 hpc6 (by rw [hq6, hq5, hs4_eq.2.1]) hruna6
  have hs7_eq : sta7.r1 = Goldilocks.ofNat (v / 65536) ∧
      sta7.e = ⟨Goldilocks.ofNat ((v / 256) % 256), Goldilocks.ofNat (v % 256), Goldilocks.zero, Goldilocks.zero, Goldilocks.zero⟩ ∧
      sta7.mem = st0.mem := by
    rw [hq7, hq6, hq5]; simp [VmState.getReg, hs4_eq.1, hs4_eq.2.1, hs4_eq.2.2, hq0ToNat, Nat.div_div_eq_div_mul]
  obtain ⟨f8, sta8, hf8, hs8, hpc8, hq8, hruna8⟩ := exec_movToR0 1 (by decide) (codeAt_head hcS3b) f7 sta7 (by clear * - hpc7; omega) trivial hruna7
  obtain ⟨f9, sta9, hf9, hs9, hpc9, hq9, hruna9⟩ := exec_splitU64_byte (codeAt_head (codeAt_tail hcS3b)) f8 sta8 hpc8 trivial hruna8
  obtain ⟨f10, sta10, hf10, hs10, hpc10, hq10, hruna10⟩ :=
    exec_ext5MulXAddR0 (codeAt_head (codeAt_tail (codeAt_tail hcS3b))) f9 sta9 hpc9 (by rw [hq9, hq8, hs7_eq.2.1]) hruna9
  have hs10_eq : sta10.r1 = Goldilocks.ofNat (v / 16777216) ∧
      sta10.e = ⟨Goldilocks.ofNat ((v / 65536) % 256), Goldilocks.ofNat ((v / 256) % 256), Goldilocks.ofNat (v % 256), Goldilocks.zero, Goldilocks.zero⟩ ∧
      sta10.mem = st0.mem := by
    rw [hq10, hq9, hq8]; simp [VmState.getReg, hs7_eq.1, hs7_eq.2.1, hs7_eq.2.2, hq1ToNat, Nat.div_div_eq_div_mul]
  obtain ⟨f11, sta11, hf11, hs11, hpc11, hq11, hruna11⟩ := exec_movToR0 1 (by decide) (codeAt_head hcS3c) f10 sta10 (by clear * - hpc10; omega) trivial hruna10
  obtain ⟨f12, sta12, hf12, hs12, hpc12, hq12, hruna12⟩ := exec_splitU64_byte (codeAt_head (codeAt_tail hcS3c)) f11 sta11 hpc11 trivial hruna11
  obtain ⟨f13, sta13, hf13, hs13, hpc13, hq13, hruna13⟩ :=
    exec_ext5MulXAddR0 (codeAt_head (codeAt_tail (codeAt_tail hcS3c))) f12 sta12 hpc12 (by rw [hq12, hq11, hs10_eq.2.1]) hruna12
  obtain ⟨f14, sta14, hf14, hs14, hpc14, hq14, hruna14⟩ :=
    exec_emitSetReg_ne0 (pc := pc + 15) (dst := 1) (val := 0) (by decide) (by decide) hcSet1b f13 sta13 (by clear * - hpc13; omega) trivial hruna13
  obtain ⟨f15, sta15, hf15, hs15, hpc15, ⟨_, hq15⟩, hruna15⟩ := exec_storeMem (codeAt_head hcSt12) f14 sta14 hpc14 trivial hruna14
  have hs15_eq : sta15.mem = memWrite st0.mem StdRam.S12
      ⟨Goldilocks.ofNat ((v / 16777216) % 256), Goldilocks.ofNat ((v / 65536) % 256),
       Goldilocks.ofNat ((v / 256) % 256), Goldilocks.ofNat (v % 256), Goldilocks.zero⟩ := by
    rw [hq15, hq14, hq13, hq12, hq11]
    simp [VmState.setReg, VmState.getReg, hs10_eq.1, hs10_eq.2.1, hs10_eq.2.2, hq2ToNat,
      zero_add_p (a := StdRam.S12) (by decide)]
  have hInv15 : B2StreamInv tape sta15.mem domId bs :=
    b2StreamInv_congr_mem (fun a ha => by
      rw [hs15_eq, memWrite_ne (fun h => not_b2StreamFootprint_of_eq (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))) ha)]) hInv
  obtain ⟨f16, sta16, hf16, hs16, hpc16, ⟨hSP16, hB16, hInv16, hFr16⟩, hruna16⟩ :=
    exec_emitPushS12FourBytes (pc := pc + 18) (pushBytePc := pushBytePc) (flushPc := flushPc)
      (zeroPc := zeroPc) (feed8Pc := feed8Pc) (feed5Pc := feed5Pc) (sp := sp) (domId := domId) (v := v) (bs := bs)
      (by clear * - hpcOrd; omega) hpbOrd hflushOrd hzOrd hf8Ord hf5Ord hspLo hspHi hv hLen hcPush4 hPB hFlush hZero hFeed8 hFeed5
      f15 sta15 (by clear * - hpc15; omega)
      ⟨by rw [hs15_eq, memWrite_ne (by decide), hSP], by rw [hs15_eq, memWrite_same],
       by rw [hs15_eq, memWrite_ne (by decide)]; exact hhOrd, hInv15⟩ hruna15
  refine ⟨f16, sta16,
    by clear * - hf0 hf1 hf2 hf3 hf4 hf5 hf6 hf7 hf8 hf9 hf10 hf11 hf12 hf13 hf14 hf15 hf16; omega,
    by clear * - hs0 hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8 hs9 hs10 hs11 hs12 hs13 hs14 hs15 hs16; omega,
    by clear * - hpc16; omega, ⟨hSP16,
    by rw [hs15_eq, memWrite_ne (by decide)] at hB16; exact hB16, hInv16, ?_⟩, hruna16⟩
  intro a ha
  have hneB : ¬ B2PushByteFootprint sp a := fun h => ha (Or.inl h)
  have hneS12 : a ≠ StdRam.S12 := fun h => ha (Or.inr h)
  rw [hFr16 a hneB, hs15_eq, memWrite_ne hneS12]




/-- **Certified `emitB2PushByteImm` (`7` instrs):** appends `Wire.encU8 b` (`[UInt8.ofNat b]`) to `B2StreamInv`. -/
theorem exec_emitB2PushByteImm {pc pushBytePc flushPc zeroPc feed8Pc feed5Pc sp domId b : Nat}
    {bs : List UInt8}
    (hpcOrd : pc + 7 < Goldilocks.order) (hpbOrd : pushBytePc + 104 < Goldilocks.order)
    (hflushOrd : flushPc + 111 < Goldilocks.order)
    (hzOrd : zeroPc < Goldilocks.order) (hf8Ord : feed8Pc + 100 < Goldilocks.order)
    (hf5Ord : feed5Pc < Goldilocks.order)
    (hspLo : Ram.CALL_STACK_BASE ≤ sp) (hspHi : sp + 4 < Ram.CALL_STACK_BASE + 32)
    (hb : b < 256) (hLen : bs.length + 1 < 2 ^ 32)
    (hcode : CodeAt prog pc (emitB2PushByteImm b pushBytePc))
    (hPB : CodeAt prog pushBytePc (emitSubB2PushByte pushBytePc flushPc))
    (hFlush : CodeAt prog flushPc (emitSubB2FlushBlock flushPc feed8Pc zeroPc))
    (hZero : CodeAt prog zeroPc emitSubB2ZeroBlk)
    (hFeed8 : CodeAt prog feed8Pc (emitSubB2Feed8Pairs feed5Pc))
    (hFeed5 : CodeAt prog feed5Pc emitSubB2Feed5Pairs) :
    ExecLeadsP prog pubIo memSize tape pc (pc + 7)
      (fun st => st.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        8 * ((st.mem Ram.B2_NEXT_H).c0.toNat + 26) + 8 < Goldilocks.order ∧
        B2StreamInv tape st.mem domId bs)
      (fun st0 st1 =>
        st1.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        (st1.mem Ram.B2_NEXT_H).c0.toNat ≤ (st0.mem Ram.B2_NEXT_H).c0.toNat + 26 ∧
        B2StreamInv tape st1.mem domId (bs ++ Wire.encU8 b) ∧
        MemAgreeOn (fun a => ¬ B2PushByteFootprint sp a) st0.mem st1.mem) := by
  intro fuel st0 hpc ⟨hSP, hhOrd, hInv⟩ hrun0
  have hlen := emitB2PushByteImm_length b pushBytePc
  unfold emitB2PushByteImm at hcode hlen
  have ⟨p1, hcJal, l1⟩ := codeAt_peel_r hcode hlen (nx := 6) (ny := 1) rfl
  have ⟨hcM, hcSt, _⟩ := codeAt_peel_r p1 l1 (nx := 1) (ny := 5) (by simp [emitStoreR0Abs, emitStoreAbs, emitSetReg])
  obtain ⟨f0, sta0, hf0, hs0, hpc0, hq0, hruna0⟩ := exec_moviNat b (codeAt_head hcM) fuel st0 hpc trivial hrun0
  obtain ⟨f1, sta1, hf1, hs1, hpc1, hq1, hruna1⟩ := exec_emitStoreR0Abs (by rw [gl_order_val]; decide) hcSt f0 sta0 hpc0 trivial hruna0
  obtain ⟨f2, sta2, hf2, hs2, hpc2, hq2, hruna2⟩ :=
    exec_jal (pc := pc + 6) (target := pushBytePc) (by clear * - hpbOrd; omega)
      (codeAt_head hcJal) f1 sta1 hpc1 trivial hruna1
  have hsa2 : sta2.r3 = Goldilocks.ofNat (pc + 7) ∧
      sta2.mem = memWrite st0.mem Ram.ARG0 (GoldilocksExt5.embed (Goldilocks.ofNat b)) := by
    rw [hq2, hq1, hq0]; simp [show pc + 6 + 1 = pc + 7 by omega]
  have hInv2 : B2StreamInv tape sta2.mem domId bs :=
    b2StreamInv_congr_mem (fun a ha => by rw [hsa2.2, memWrite_ne (fun h => not_b2StreamFootprint_of_eq (Or.inl h) ha)]) hInv
  obtain ⟨f3, sta3, hf3, hs3, hpc3, ⟨hSP3, _, hB3, hInv3, hFr3⟩, hruna3⟩ :=
    exec_subB2PushByte (pc := pushBytePc) (flushPc := flushPc) (zeroPc := zeroPc)
      (feed8Pc := feed8Pc) (feed5Pc := feed5Pc) (retPc := pc + 7) (sp := sp) (domId := domId)
      (b := b) (bs := bs) (by clear * - hpcOrd; omega) hpbOrd hflushOrd hzOrd hf8Ord hf5Ord hspLo hspHi hb hLen
      hPB hFlush hZero hFeed8 hFeed5 f2 sta2 hpc2
      ⟨hsa2.1, by rw [hsa2.2, memWrite_ne (by decide), hSP], by rw [hsa2.2, memWrite_same],
       by rw [hsa2.2, memWrite_ne (by decide)]; exact hhOrd, hInv2⟩ hruna2
  exact ⟨f3, sta3, by clear * - hf0 hf1 hf2 hf3; omega, by clear * - hs0 hs1 hs2 hs3; omega,
    hpc3, ⟨hSP3, by rw [hsa2.2, memWrite_ne (by decide)] at hB3; exact hB3, hInv3,
    fun a ha => by rw [hFr3 a ha, hsa2.2, memWrite_ne (fun h => ha (Or.inr (Or.inl h)))]⟩, hruna3⟩


end PushProofs

end Cryptix.CertiWHIR.Exec.Hop3Rom

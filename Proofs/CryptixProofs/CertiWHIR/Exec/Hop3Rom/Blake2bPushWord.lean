import CryptixProofs.CertiWHIR.Exec.Hop3Rom.Blake2bPushByte

/-!
# Certified BLAKE2b-512 Word & Field-Element Push Streamer (`Blake2bPushWord`)

Certifies the 64-bit word and field-element streaming push subroutines of `vm_stdlib.rs`
(exact `469e747` bytecode) under `B2StreamInv`:

1. `sub_b2_push_u32_word` (`223` instrs, `22070..22293`) → appends `Wire.encU64 (lo + 2^32 * hi)`.
2. `sub_b2_push_val` (`13` instrs, `22293..22306`) → appends `Wire.encFelt a`.
3. Macros `emitB2PushValImm` / `emitB2PushValAddr`.
-/

set_option autoImplicit false

namespace Cryptix.CertiWHIR.Exec.Hop3Rom

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Blake2b
  Cryptix.CertiFRI.P3.LittleEndian Cryptix.CertiFRI.P3.V7
  Cryptix.CertiFRI.P3.GoldilocksExt5
  Cryptix.CertiWHIR Cryptix.CertiWHIR.Ext5Air Cryptix.CertiWHIR.Blake2b512Air
  Cryptix.CertiWHIR.Hop4Air Cryptix.CertiWHIR.Hop3Air
  Cryptix.CertiWHIR.Exec.Ext5AirSound Cryptix.CertiWHIR.Exec.Hop4AirSound

section PushWordProofs

variable {prog : Array VmInstr} {pubIo : PubIoMap} {memSize : Nat} {tape : VmTape}

private theorem callStack_ne {sp a : Nat}
    (hspLo : Ram.CALL_STACK_BASE ≤ sp) (hspHi : sp < Ram.CALL_STACK_BASE + 32)
    (ha : a < Ram.CALL_STACK_BASE ∨ Ram.CALL_STACK_BASE + 32 ≤ a) :
    sp ≠ a ∧ a ≠ sp := ⟨by omega, by omega⟩

private theorem u64AsWordCell_lo_hi {lo hi : Nat} (hlo : lo < 2 ^ 32) (hhi : hi < 2 ^ 32) :
    u64AsWordCell (lo + 2 ^ 32 * hi).toUInt64 =
      ⟨Goldilocks.ofNat lo, Goldilocks.ofNat hi, Goldilocks.zero, Goldilocks.zero, Goldilocks.zero⟩ := by
  unfold u64AsWordCell
  have hto : (lo + 2 ^ 32 * hi).toUInt64.toNat = lo + 2 ^ 32 * hi := by
    change (lo + 2 ^ 32 * hi) % 2 ^ 64 = _; exact Nat.mod_eq_of_lt (by omega)
  rw [hto, show (lo + 2 ^ 32 * hi) % 2 ^ 32 = lo by omega, show (lo + 2 ^ 32 * hi) / 2 ^ 32 = hi by omega]

private theorem b2_chainBlocks_flush_pref {mem : Nat → GoldilocksExt5}
    {domId nf hIdx : Nat} {bs bsExt : List UInt8}
    (hdom : domId < numBlake2bDomains)
    (hNfBound : 128 * (nf + 1) < 2 ^ 32)
    (hPref : ∀ i < nf, bytesBlock ⟨bsExt.toArray⟩ (128 * i) = bytesBlock ⟨bs.toArray⟩ (128 * i))
    (hDom0 : if nf = 0 then mem Ram.BLK_DOM_OR_HPREV = GoldilocksExt5.embed (Goldilocks.ofNat domId)
      else tape.b2Table (mem Ram.BLK_DOM_OR_HPREV).c0.toNat =
        (chainBlocks (blake2bDomainH0 domId) (fun i => bytesBlock ⟨bs.toArray⟩ (128 * i)) 0 0 0 nf).1)
    (hComp : tape.b2Table hIdx =
      compress (if decide (nf = 0) then blake2bDomainH0 (mem Ram.BLK_DOM_OR_HPREV).c0.toNat
        else tape.b2Table (mem Ram.BLK_DOM_OR_HPREV).c0.toNat)
        (bytesBlock ⟨bsExt.toArray⟩ (128 * nf)) (128 * (nf + 1)).toUInt64 0 false) :
    tape.b2Table hIdx =
      (chainBlocks (blake2bDomainH0 domId) (fun i => bytesBlock ⟨bsExt.toArray⟩ (128 * i)) 0 0 0 (nf + 1)).1 := by
  rw [hComp, chainBlocks_split_last]
  have hct := chainBlocks_tLo (blake2bDomainH0 domId) (fun i => bytesBlock ⟨bsExt.toArray⟩ (128 * i)) 0 nf (by omega)
  rcases hcb : chainBlocks (blake2bDomainH0 domId) (fun i => bytesBlock ⟨bsExt.toArray⟩ (128 * i)) 0 0 0 nf with ⟨h1, t1, t2⟩
  rw [hcb] at hct; simp only [Prod.mk.injEq] at hct; rcases hct with ⟨rfl, rfl⟩
  dsimp only
  have h128 : (128 : UInt64) = (128 : Nat).toUInt64 := rfl
  rw [h128, addCounter_u32 (128 * nf) 128 (by omega), show 128 * nf + 128 = 128 * (nf + 1) by omega]
  by_cases h0 : nf = 0
  · simp only [h0, decide_true, ↓reduceIte] at hDom0 ⊢
    simp only [h0, chainBlocks, Prod.mk.injEq] at hcb
    rcases hcb with ⟨rfl, _, _⟩
    have hD : (mem Ram.BLK_DOM_OR_HPREV).c0.toNat = domId := by
      rw [hDom0]; dsimp only [GoldilocksExt5.embed]
      exact gl_toNat_ofNat_of_lt (by rw [gl_order_val]; unfold numBlake2bDomains at hdom; omega)
    rw [hD]
  · simp only [h0, decide_eq_true_eq, ↓reduceIte] at hDom0 ⊢
    have hEqC := congrArg Prod.fst (chainBlocks_congr (blake2bDomainH0 domId)
      (fun i => bytesBlock ⟨bsExt.toArray⟩ (128 * i))
      (fun i => bytesBlock ⟨bs.toArray⟩ (128 * i)) 0 0 0 nf
      (fun i hi => by rw [Nat.zero_add]; exact hPref i hi))
    rw [hDom0, ← hEqC, hcb, Nat.zero_add]

/-- Part 1 of `biw = 4` path (`pc + 65 .. pc + 100`): commits `lo` into `BLK_W[widx]` and flushes if `widx + 1 = 16`. -/
private theorem exec_puw_align4_pre {pc flushPc zeroPc feed8Pc feed5Pc sp domId lo hi : Nat}
    {bs : List UInt8}
    (hlo : lo < 2 ^ 32) (hLen : bs.length + 8 < 2 ^ 32)
    (hpcOrd : pc + 223 < Goldilocks.order) (hflushOrd : flushPc + 111 < Goldilocks.order)
    (hzOrd : zeroPc < Goldilocks.order) (hf8Ord : feed8Pc + 100 < Goldilocks.order)
    (hf5Ord : feed5Pc < Goldilocks.order)
    (hspLo : Ram.CALL_STACK_BASE ≤ sp) (hspHi : sp + 4 < Ram.CALL_STACK_BASE + 32)
    (hBiw4 : (bs.length - 128 * b2NumFull bs.length) % 8 = 4)
    (hcA0 : CodeAt prog (pc + 65) (emitSetReg 1 0))
    (hcA1 : CodeAt prog (pc + 67)
      [insLoadMem Ram.BLK_CUR_LO, insMovFromR0 2,
       insLoadMem StdRam.S13, insExt5GetLimb 0, insExt5FromR0, insMovToR0 2, insExt5MulXAddR0,
       insStoreMem StdRam.S14,
       insLoadMem Ram.BLK_WORD_IDX, insMovFromR0 2, insAddi 1, insExt5FromR0, insStoreMem Ram.BLK_WORD_IDX,
       insLoadMem Ram.BLK_TOTAL_BYTES, insAddi 4, insExt5FromR0, insStoreMem Ram.BLK_TOTAL_BYTES,
       insLoadMem StdRam.S14, insMovToR0 2, insMovFromR0 1, insStoreMem Ram.BLK_W])
    (hcA2 : CodeAt prog (pc + 88) (emitSetReg 1 0))
    (hcA3 : CodeAt prog (pc + 90) [insLoadMem Ram.BLK_WORD_IDX])
    (hcA4 : CodeAt prog (pc + 91) (emitBneImmSkip 16 (pc + 100) (pc + 96)))
    (hcA5 : CodeAt prog (pc + 96) [insMoviNat 0, insExt5FromR0, insStoreMem Ram.B2_S0, insJal flushPc])
    (hFlush : CodeAt prog flushPc (emitSubB2FlushBlock flushPc feed8Pc zeroPc))
    (hZero : CodeAt prog zeroPc emitSubB2ZeroBlk)
    (hFeed8 : CodeAt prog feed8Pc (emitSubB2Feed8Pairs feed5Pc))
    (hFeed5 : CodeAt prog feed5Pc emitSubB2Feed5Pairs)
    {f0 : Nat} {st0 : VmState}
    (hpc0 : st0.pc = pc + 65)
    (hSP0 : st0.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat (sp + 1)))
    (hS13 : st0.mem StdRam.S13 = ⟨Goldilocks.ofNat lo, Goldilocks.ofNat hi, Goldilocks.zero, Goldilocks.zero, Goldilocks.zero⟩)
    (hhOrd : 8 * ((st0.mem Ram.B2_NEXT_H).c0.toNat + 26) + 8 < Goldilocks.order)
    (hInv0 : B2StreamInv tape st0.mem domId bs)
    (hrun0 : runMicroVmFuel prog pubIo memSize tape f0 st0 = some true) :
    ∃ fA stA, fA < f0 ∧ st0.step < stA.step ∧ stA.pc = pc + 100 ∧
      stA.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat (sp + 1)) ∧
      stA.mem StdRam.S13 = st0.mem StdRam.S13 ∧
      (stA.mem Ram.B2_NEXT_H).c0.toNat ≤ (st0.mem Ram.B2_NEXT_H).c0.toNat + 26 ∧
      MemAgreeOn (fun a => ¬ (B2StreamFootprint a ∨ a = Ram.SP ∨ (sp + 1 ≤ a ∧ a < Ram.CALL_STACK_BASE + 32))) st0.mem stA.mem ∧
      (∃ nf1 widx1,
        widx1 < 16 ∧
        (bs ++ Wire.encU32 lo).length = 128 * nf1 + 8 * widx1 ∧
        b2NumFull ((bs ++ Wire.encU32 lo).length + 4) = nf1 ∧
        stA.mem Ram.BLK_TOTAL_BYTES = GoldilocksExt5.embed (Goldilocks.ofNat (bs ++ Wire.encU32 lo).length) ∧
        stA.mem Ram.BLK_IS_FIRST = GoldilocksExt5.embed (Goldilocks.ofNat (if nf1 = 0 then 1 else 0)) ∧
        (if nf1 = 0 then stA.mem Ram.BLK_DOM_OR_HPREV = GoldilocksExt5.embed (Goldilocks.ofNat domId)
         else tape.b2Table (stA.mem Ram.BLK_DOM_OR_HPREV).c0.toNat =
           (chainBlocks (blake2bDomainH0 domId) (fun i => bytesBlock ⟨(bs ++ Wire.encU32 lo).toArray⟩ (128 * i)) 0 0 0 nf1).1) ∧
        stA.mem Ram.BLK_WORD_IDX = GoldilocksExt5.embed (Goldilocks.ofNat widx1) ∧
        (∀ w < widx1, stA.mem (Ram.BLK_W + w) = u64AsWordCell (blockWord (bytesBlock ⟨(bs ++ Wire.encU32 lo).toArray⟩ (128 * nf1)) w)) ∧
        (∀ w, widx1 ≤ w → w < 16 → stA.mem (Ram.BLK_W + w) = GoldilocksExt5.zero)) ∧
      runMicroVmFuel prog pubIo memSize tape fA stA = some true := by
  set nf := b2NumFull bs.length
  set rem := bs.length - 128 * nf
  set widx := rem / 8
  have hge0 : 128 * nf ≤ bs.length := (b2NumFull_le_rem bs.length).1
  have hle128 : rem ≤ 128 := (b2NumFull_le_rem bs.length).2
  have hwidxLt : widx < 16 := by clear * - hle128 hBiw4; dsimp only [widx, rem] at *; omega
  have hBsLenEq : bs.length = 128 * nf + 8 * widx + 4 := by
    clear * - hge0 hBiw4; dsimp only [widx, rem] at *; omega
  have ⟨hcB8, hcB13⟩ := codeAt_split (show CodeAt prog (pc + 67)
      ([insLoadMem Ram.BLK_CUR_LO, insMovFromR0 2,
        insLoadMem StdRam.S13, insExt5GetLimb 0, insExt5FromR0, insMovToR0 2, insExt5MulXAddR0,
        insStoreMem StdRam.S14] ++
       [insLoadMem Ram.BLK_WORD_IDX, insMovFromR0 2, insAddi 1, insExt5FromR0, insStoreMem Ram.BLK_WORD_IDX,
        insLoadMem Ram.BLK_TOTAL_BYTES, insAddi 4, insExt5FromR0, insStoreMem Ram.BLK_TOTAL_BYTES,
        insLoadMem StdRam.S14, insMovToR0 2, insMovFromR0 1, insStoreMem Ram.BLK_W]) from hcA1) (n := 8)
  have ⟨hcB5, hcB8b⟩ := codeAt_split (show CodeAt prog (pc + 67 + 8)
      ([insLoadMem Ram.BLK_WORD_IDX, insMovFromR0 2, insAddi 1, insExt5FromR0, insStoreMem Ram.BLK_WORD_IDX] ++
       [insLoadMem Ram.BLK_TOTAL_BYTES, insAddi 4, insExt5FromR0, insStoreMem Ram.BLK_TOTAL_BYTES,
        insLoadMem StdRam.S14, insMovToR0 2, insMovFromR0 1, insStoreMem Ram.BLK_W]) from hcB13) (n := 5)
  obtain ⟨fa0, sta0, hfa0, hsa0, hpca0, hqa0, hruna0⟩ :=
    exec_emitSetReg_ne0 (pc := pc + 65) (dst := 1) (val := 0) (by decide) (by decide) hcA0 f0 st0 hpc0 trivial hrun0
  obtain ⟨fa1, sta1, hfa1, hsa1, hpca1, ⟨_, hqa1⟩, hruna1⟩ := exec_loadMem (codeAt_head hcB8) fa0 sta0 hpca0 trivial hruna0
  obtain ⟨fa2, sta2, hfa2, hsa2, hpca2, hqa2, hruna2⟩ := exec_movFromR0 2 (by decide) (codeAt_head (codeAt_tail hcB8)) fa1 sta1 hpca1 trivial hruna1
  obtain ⟨fa3, sta3, hfa3, hsa3, hpca3, ⟨_, hqa3⟩, hruna3⟩ := exec_loadMem (codeAt_head (codeAt_tail (codeAt_tail hcB8))) fa2 sta2 hpca2 trivial hruna2
  obtain ⟨fa4, sta4, hfa4, hsa4, hpca4, hqa4, hruna4⟩ := exec_ext5GetLimb 0 (by decide) (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hcB8)))) fa3 sta3 hpca3 trivial hruna3
  have hcB4b := codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hcB8)))
  obtain ⟨fa5, sta5, hfa5, hsa5, hpca5, hqa5, hruna5⟩ := exec_ext5FromR0 (codeAt_head hcB4b) fa4 sta4 hpca4 trivial hruna4
  obtain ⟨fa6, sta6, hfa6, hsa6, hpca6, hqa6, hruna6⟩ := exec_movToR0 2 (by decide) (codeAt_head (codeAt_tail hcB4b)) fa5 sta5 hpca5 trivial hruna5
  obtain ⟨fa7, sta7, hfa7, hsa7, hpca7, hqa7, hruna7⟩ :=
    exec_ext5MulXAddR0 (codeAt_head (codeAt_tail (codeAt_tail hcB4b))) fa6 sta6 hpca6
      (by show sta6.e.c4 = Goldilocks.zero; rw [hqa6, hqa5]; rfl) hruna6
  obtain ⟨fa8, sta8, hfa8, hsa8, hpca8, ⟨_, hqa8⟩, hruna8⟩ := exec_storeMem (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hcB4b)))) fa7 sta7 hpca7 trivial hruna7
  set cellW : GoldilocksExt5 := ⟨(st0.mem Ram.BLK_CUR_LO).c0, Goldilocks.ofNat lo, Goldilocks.zero, Goldilocks.zero, Goldilocks.zero⟩
  have hStA8 : sta8.r1 = Goldilocks.ofNat 0 ∧ sta8.mem = memWrite st0.mem StdRam.S14 cellW := by
    have hStA4 : sta4.r0 = Goldilocks.ofNat lo ∧ sta4.r1 = Goldilocks.ofNat 0 ∧
        sta4.r2 = (st0.mem Ram.BLK_CUR_LO).c0 ∧ sta4.mem = st0.mem := by
      rw [hqa4, hqa3, hqa2, hqa1, hqa0]; simp [VmState.setReg, zero_add_p (a := Ram.BLK_CUR_LO) (by decide),
        zero_add_p (a := StdRam.S13) (by decide), hS13, ext5GetLimb]
    rw [hqa8, hqa7, hqa6, hqa5]
    simp [VmState.getReg, hStA4.1, hStA4.2.1, hStA4.2.2.1, hStA4.2.2.2, zero_add_p (a := StdRam.S14) (by decide), GoldilocksExt5.embed, cellW]
  obtain ⟨fb1, stb1, hfb1, hsb1, hpcb1, ⟨_, hqb1⟩, hrunb1⟩ := exec_loadMem (codeAt_head hcB5) fa8 sta8 (by clear * - hpca8; omega) trivial hruna8
  obtain ⟨fb2, stb2, hfb2, hsb2, hpcb2, hqb2, hrunb2⟩ := exec_movFromR0 2 (by decide) (codeAt_head (codeAt_tail hcB5)) fb1 stb1 hpcb1 trivial hrunb1
  obtain ⟨fb3, stb3, hfb3, hsb3, hpcb3, hqb3, hrunb3⟩ := exec_addi 1 (codeAt_head (codeAt_tail (codeAt_tail hcB5))) fb2 stb2 hpcb2 trivial hrunb2
  obtain ⟨fb4, stb4, hfb4, hsb4, hpcb4, hqb4, hrunb4⟩ := exec_ext5FromR0 (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hcB5)))) fb3 stb3 hpcb3 trivial hrunb3
  obtain ⟨fb5, stb5, hfb5, hsb5, hpcb5, ⟨_, hqb5⟩, hrunb5⟩ := exec_storeMem (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hcB5))))) fb4 stb4 hpcb4 trivial hrunb4
  have hStB5 : stb5.r1 = Goldilocks.ofNat 0 ∧ stb5.r2 = Goldilocks.ofNat widx ∧
      stb5.mem = memWrite sta8.mem Ram.BLK_WORD_IDX (GoldilocksExt5.embed (Goldilocks.ofNat (widx + 1))) := by
    rw [hqb5, hqb4, hqb3, hqb2, hqb1]
    refine ⟨by simp [VmState.setReg, hStA8.1], ?_, ?_⟩
    · simp only [VmState.setReg, hStA8.1, hStA8.2, zero_add_p (a := Ram.BLK_WORD_IDX) (by decide),
        memWrite_ne (show Ram.BLK_WORD_IDX ≠ StdRam.S14 by decide), hInv0.2.2.2.2.2.1, GoldilocksExt5.embed]; rfl
    · simp only [VmState.setReg, hStA8.1, hStA8.2, zero_add_p (a := Ram.BLK_WORD_IDX) (by decide),
        memWrite_ne (show Ram.BLK_WORD_IDX ≠ StdRam.S14 by decide), hInv0.2.2.2.2.2.1, GoldilocksExt5.embed]
      rw [gl_add_ofNat_eq]
  obtain ⟨fc1, stc1, hfc1, hsc1, hpcc1, ⟨_, hqc1⟩, hrunc1⟩ := exec_loadMem (codeAt_head hcB8b) fb5 stb5 (by clear * - hpcb5; omega) trivial hrunb5
  obtain ⟨fc2, stc2, hfc2, hsc2, hpcc2, hqc2, hrunc2⟩ := exec_addi 4 (codeAt_head (codeAt_tail hcB8b)) fc1 stc1 hpcc1 trivial hrunc1
  obtain ⟨fc3, stc3, hfc3, hsc3, hpcc3, hqc3, hrunc3⟩ := exec_ext5FromR0 (codeAt_head (codeAt_tail (codeAt_tail hcB8b))) fc2 stc2 hpcc2 trivial hrunc2
  obtain ⟨fc4, stc4, hfc4, hsc4, hpcc4, ⟨_, hqc4⟩, hrunc4⟩ := exec_storeMem (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hcB8b)))) fc3 stc3 hpcc3 trivial hrunc3
  have hcB4c := codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hcB8b)))
  obtain ⟨fc5, stc5, hfc5, hsc5, hpcc5, ⟨_, hqc5⟩, hrunc5⟩ := exec_loadMem (codeAt_head hcB4c) fc4 stc4 hpcc4 trivial hrunc4
  obtain ⟨fc6, stc6, hfc6, hsc6, hpcc6, hqc6, hrunc6⟩ := exec_movToR0 2 (by decide) (codeAt_head (codeAt_tail hcB4c)) fc5 stc5 hpcc5 trivial hrunc5
  obtain ⟨fc7, stc7, hfc7, hsc7, hpcc7, hqc7, hrunc7⟩ := exec_movFromR0 1 (by decide) (codeAt_head (codeAt_tail (codeAt_tail hcB4c))) fc6 stc6 hpcc6 trivial hrunc6
  obtain ⟨fc8, stc8, hfc8, hsc8, hpcc8, ⟨_, hqc8⟩, hrunc8⟩ := exec_storeMem (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hcB4c)))) fc7 stc7 hpcc7 trivial hrunc7
  obtain ⟨fc9, stc9, hfc9, hsc9, hpcc9, hqc9, hrunc9⟩ :=
    exec_emitSetReg_ne0 (pc := pc + 88) (dst := 1) (val := 0) (by decide) (by decide) hcA2 fc8 stc8 (by clear * - hpcc8; omega) trivial hrunc8
  obtain ⟨fc10, stc10, hfc10, hsc10, hpcc10, ⟨_, hqc10⟩, hrunc10⟩ := exec_loadMem (codeAt_head hcA3) fc9 stc9 hpcc9 trivial hrunc9
  have hWAddr : ((Goldilocks.ofNat widx).add (Goldilocks.ofNat Ram.BLK_W)).toNat = Ram.BLK_W + widx := by
    rw [gl_add_ofNat_eq, gl_toNat_ofNat_of_lt (by rw [gl_order_val]; unfold Ram.BLK_W; omega), Nat.add_comm]
  have hStC10 : stc10.r0 = Goldilocks.ofNat (widx + 1) ∧ stc10.r1 = Goldilocks.ofNat 0 ∧
      stc10.mem = memWrite (memWrite stb5.mem
        Ram.BLK_TOTAL_BYTES (GoldilocksExt5.embed (Goldilocks.ofNat (bs.length + 4))))
        (Ram.BLK_W + widx) cellW := by
    have hStC4 : stc4.r1 = Goldilocks.ofNat 0 ∧ stc4.r2 = Goldilocks.ofNat widx ∧
        stc4.mem = memWrite stb5.mem Ram.BLK_TOTAL_BYTES (GoldilocksExt5.embed (Goldilocks.ofNat (bs.length + 4))) := by
      rw [hqc4, hqc3, hqc2, hqc1]
      simp only [hStB5.1, hStB5.2.1, hStB5.2.2, hStA8.2, zero_add_p (a := Ram.BLK_TOTAL_BYTES) (by decide),
        memWrite_ne (show Ram.BLK_TOTAL_BYTES ≠ Ram.BLK_WORD_IDX by decide),
        memWrite_ne (show Ram.BLK_TOTAL_BYTES ≠ StdRam.S14 by decide), hInv0.2.2.1]
      simp [GoldilocksExt5.embed, gl_add_ofNat_eq]
    have hStC8 : stc8.mem = memWrite stc4.mem (Ram.BLK_W + widx) cellW := by
      rw [hqc8, hqc7, hqc6, hqc5]
      simp [VmState.setReg, VmState.getReg, hStC4.1, hStC4.2.1, hStC4.2.2, hStB5.2.2, hStA8.2,
        zero_add_p (a := StdRam.S14) (by decide), hWAddr,
        memWrite_ne (show StdRam.S14 ≠ Ram.BLK_TOTAL_BYTES by decide),
        memWrite_ne (show StdRam.S14 ≠ Ram.BLK_WORD_IDX by decide), memWrite_same]
    rw [hqc10, hqc9]; simp [VmState.setReg, hStC8, hStC4.2.2, hStB5.2.2,
      zero_add_p (a := Ram.BLK_WORD_IDX) (by decide),
      memWrite_ne (show Ram.BLK_WORD_IDX ≠ Ram.BLK_W + widx by unfold Ram.BLK_W Ram.BLK_WORD_IDX; omega),
      memWrite_ne (show Ram.BLK_WORD_IDX ≠ Ram.BLK_TOTAL_BYTES by decide), memWrite_same, GoldilocksExt5.embed]
  have hbs1Len : (bs ++ Wire.encU32 lo).length = bs.length + 4 := by simp [Wire.encU32, Wire.encLE]
  have hBlk1 : ∀ w < widx + 1,
      stc10.mem (Ram.BLK_W + w) = u64AsWordCell (blockWord (bytesBlock ⟨(bs ++ Wire.encU32 lo).toArray⟩ (128 * nf)) w) := fun w hw => by
    rw [hStC10.2.2]
    by_cases hweq : w = widx
    · subst hweq; rw [memWrite_same]
      have h4 := word64_append_u32_here bs lo (128 * nf + 8 * widx) 4 hlo hBsLenEq (by decide)
      have hloLt : (word64 ⟨bs.toArray⟩ (128 * nf + 8 * widx)).toNat < 2 ^ 32 := by
        simpa only [show (256 ^ 4 : Nat) = 2 ^ 32 by decide] using h4.2.1
      have hCur0 := hInv0.2.2.2.2.2.2.2.2.2.2.2
      have hwidxLt' : (bs.length - 128 * b2NumFull bs.length) / 8 < 16 := hwidxLt
      simp only [hwidxLt', ↓reduceIte] at hCur0
      rw [blockWord_bytesBlock _ _ _ hwidxLt]; unfold u64AsWordCell
      rw [h4.1, show (256 ^ 4 : Nat) = 2 ^ 32 by decide]
      change (⟨(st0.mem Ram.BLK_CUR_LO).c0, Goldilocks.ofNat lo, Goldilocks.zero, Goldilocks.zero, Goldilocks.zero⟩ : GoldilocksExt5) = _
      rw [hCur0.1, blockWord_bytesBlock _ _ _ hwidxLt']
      change (⟨Goldilocks.ofNat ((word64 ⟨bs.toArray⟩ (128 * nf + 8 * widx)).toNat % 2 ^ 32), Goldilocks.ofNat lo, Goldilocks.zero, Goldilocks.zero, Goldilocks.zero⟩ : GoldilocksExt5) = _
      rw [show ((word64 ⟨bs.toArray⟩ (128 * nf + 8 * widx)).toNat + lo * 2 ^ 32) % 2 ^ 32 =
            (word64 ⟨bs.toArray⟩ (128 * nf + 8 * widx)).toNat % 2 ^ 32 by omega,
          show ((word64 ⟨bs.toArray⟩ (128 * nf + 8 * widx)).toNat + lo * 2 ^ 32) / 2 ^ 32 = lo by omega]
    · rw [memWrite_ne (by omega), memWrite_ne (by unfold Ram.BLK_W Ram.BLK_TOTAL_BYTES; omega),
          hStB5.2.2, memWrite_ne (by unfold Ram.BLK_W Ram.BLK_WORD_IDX; omega),
          hStA8.2, memWrite_ne (by unfold Ram.BLK_W StdRam.S14; omega),
          hInv0.2.2.2.2.2.2.2.2.2.1 w (by omega),
          blockWord_bytesBlock _ _ _ (by omega), blockWord_bytesBlock _ _ _ (by omega)]
      exact congrArg u64AsWordCell (word64_append_eq (by omega)).symm
  have hFr10 : MemAgreeOn (fun a => ¬ (B2StreamFootprint a ∨ a = Ram.SP ∨ (sp + 1 ≤ a ∧ a < Ram.CALL_STACK_BASE + 32))) st0.mem stc10.mem := by
    intro a ha
    have h1 : ¬ B2StreamFootprint a := fun h => ha (Or.inl h)
    rw [hStC10.2.2, memWrite_ne (fun h => h1 (by simp [B2StreamFootprint, h, hwidxLt])),
        memWrite_ne (fun h => h1 (by simp [B2StreamFootprint, h])), hStB5.2.2,
        memWrite_ne (fun h => h1 (by simp [B2StreamFootprint, h])), hStA8.2,
        memWrite_ne (fun h => h1 (by simp [B2StreamFootprint, h]))]
  have hKeep10 : ∀ a, a ≠ Ram.BLK_W + widx → a ≠ Ram.BLK_TOTAL_BYTES → a ≠ Ram.BLK_WORD_IDX → a ≠ StdRam.S14 →
      stc10.mem a = st0.mem a := fun a h1 h2 h3 h4 => by
    rw [hStC10.2.2, memWrite_ne h1, memWrite_ne h2, hStB5.2.2, memWrite_ne h3, hStA8.2, memWrite_ne h4]
  have hstepPre : st0.step < stc10.step ∧ fc10 < f0 :=
    ⟨by clear * - hsa0 hsa1 hsa2 hsa3 hsa4 hsa5 hsa6 hsa7 hsa8 hsb1 hsb2 hsb3 hsb4 hsb5 hsc1 hsc2 hsc3 hsc4 hsc5 hsc6 hsc7 hsc8 hsc9 hsc10; omega,
     by clear * - hfa0 hfa1 hfa2 hfa3 hfa4 hfa5 hfa6 hfa7 hfa8 hfb1 hfb2 hfb3 hfb4 hfb5 hfc1 hfc2 hfc3 hfc4 hfc5 hfc6 hfc7 hfc8 hfc9 hfc10; omega⟩
  obtain ⟨fd0, std0, hfd0, hsd0, hrund0, hbrFl⟩ :=
    exec_emitBneImmSkip_split (pc := pc + 91) (val := 16) (target := pc + 100)
      (by clear * - hpcOrd; omega) (by clear * - hpcOrd; omega) hcA4 hpcc10 hrunc10
  rcases hbrFl with ⟨heq16, hstd0⟩ | ⟨hne16, hstd0⟩
  · -- `widx + 1 = 16`: fall-through to `pc + 96` (`hcA5`), flush `bs ++ encU32 lo`, arrive at `pc + 100`!
    rw [hStC10.1] at heq16
    have hw15 : widx = 15 := by
      have := gl_ofNat_inj_of_lt (by rw [gl_order_val]; omega) (by rw [gl_order_val]; decide) heq16
      omega
    have hbs1Eq : (bs ++ Wire.encU32 lo).length = 128 * (nf + 1) := by omega
    obtain ⟨fe1, ste1, hfe1, hse1, hpce1, hqe1, hrune1⟩ := exec_moviNat 0 (codeAt_head hcA5) fd0 std0 (by rw [hstd0]) trivial hrund0
    obtain ⟨fe2, ste2, hfe2, hse2, hpce2, hqe2, hrune2⟩ := exec_ext5FromR0 (codeAt_head (codeAt_tail hcA5)) fe1 ste1 hpce1 trivial hrune1
    obtain ⟨fe3, ste3, hfe3, hse3, hpce3, ⟨_, hqe3⟩, hrune3⟩ := exec_storeMem (codeAt_head (codeAt_tail (codeAt_tail hcA5))) fe2 ste2 hpce2 trivial hrune2
    obtain ⟨fe4, ste4, hfe4, hse4, hpce4, hqe4, hrune4⟩ :=
      exec_jal (pc := pc + 99) (target := flushPc) (by clear * - hflushOrd; omega)
        (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hcA5))))
        fe3 ste3 (by clear * - hpce3; omega) trivial hrune3
    have hStE4 : ste4.r3 = Goldilocks.ofNat (pc + 100) ∧
        ste4.mem = memWrite stc10.mem Ram.B2_S0 (GoldilocksExt5.embed (Goldilocks.ofNat 0)) := by
      rw [hqe4, hqe3, hqe2, hqe1, hstd0]
      simp [hStC10.2.1, zero_add_p (a := Ram.B2_S0) (by decide)]
    have hhOrd4 : 8 * (ste4.mem Ram.B2_NEXT_H).c0.toNat + 8 < Goldilocks.order := by
      rw [hStE4.2, memWrite_ne (by decide), hKeep10 Ram.B2_NEXT_H (by unfold Ram.BLK_W Ram.B2_NEXT_H; omega) (by decide) (by decide) (by decide)]
      clear * - hhOrd; omega
    obtain ⟨fe5, ste5, hfe5, hse5, hpce5,
        ⟨_, _, hComp5, _, hDom5, hIsF5, hTot5', hB2N5, hZero5, hSP5', hFr5⟩, hrune5⟩ :=
      exec_subB2FlushBlock (pc := flushPc) (feed5Pc := feed5Pc) (feed8Pc := feed8Pc) (zeroBlkPc := zeroPc)
        (retPc := pc + 100) (sp := sp + 1) (isFirst := decide (nf = 0)) (f0 := false)
        (blk := bytesBlock ⟨(bs ++ Wire.encU32 lo).toArray⟩ (128 * nf))
        (by clear * - hpcOrd; omega) hflushOrd hf5Ord (by clear * - hf8Ord; omega) hf8Ord hzOrd
        (by omega) (by omega) hFeed5 hFeed8 hZero hFlush fe4 ste4 hpce4
        ⟨hStE4.1,
         by rw [hStE4.2, memWrite_ne (by decide), hKeep10 Ram.SP (by unfold Ram.BLK_W Ram.SP; omega) (by decide) (by decide) (by decide), hSP0],
         hhOrd4,
         by rw [hStE4.2, memWrite_ne (by decide), hKeep10 Ram.BLK_IS_FIRST (by unfold Ram.BLK_W Ram.BLK_IS_FIRST; omega) (by decide) (by decide) (by decide), hInv0.2.2.2.1]
            change GoldilocksExt5.embed (Goldilocks.ofNat (if nf = 0 then 1 else 0)) = _
            by_cases h0 : nf = 0 <;> simp [h0],
         by rw [hStE4.2, memWrite_same]; rfl,
         fun w hw => by rw [hStE4.2, memWrite_ne (by unfold Ram.BLK_W Ram.B2_S0; omega)]; exact hBlk1 w (by omega)⟩ hrune4
    have hZero5' := hZero5 rfl
    have hSP5 : ste5.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat (sp + 1)) := by
      rw [hSP5', hStE4.2, memWrite_ne (by decide), hKeep10 Ram.SP (by unfold Ram.BLK_W Ram.SP; omega) (by decide) (by decide) (by decide), hSP0]
    have hS13nf : StdRam.S13 ≠ Ram.SP ∧ ¬ B2StreamFootprint StdRam.S13 ∧ ¬ (sp + 1 ≤ StdRam.S13 ∧ StdRam.S13 < Ram.CALL_STACK_BASE + 32) :=
      ⟨by decide, not_b2StreamFootprint_of_eq (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))),
       fun ⟨_, h2⟩ => by unfold StdRam.S13 Ram.CALL_STACK_BASE at h2; omega⟩
    have hT4 : (ste4.mem Ram.BLK_TOTAL_BYTES).c0.toNat = 128 * (nf + 1) := by
      rw [hStE4.2, memWrite_ne (by decide), hStC10.2.2, memWrite_ne (by unfold Ram.BLK_W Ram.BLK_TOTAL_BYTES; omega), memWrite_same]
      dsimp only [GoldilocksExt5.embed]; rw [gl_toNat_ofNat_of_lt (by rw [gl_order_val]; omega)]; omega
    have hD4eq : ste4.mem Ram.BLK_DOM_OR_HPREV = st0.mem Ram.BLK_DOM_OR_HPREV := by
      rw [hStE4.2, memWrite_ne (by decide), hKeep10 Ram.BLK_DOM_OR_HPREV (by unfold Ram.BLK_W Ram.BLK_DOM_OR_HPREV; omega) (by decide) (by decide) (by decide)]
    have hChain1 : tape.b2Table (ste5.mem Ram.BLK_DOM_OR_HPREV).c0.toNat =
        (chainBlocks (blake2bDomainH0 domId) (fun i => bytesBlock ⟨(bs ++ Wire.encU32 lo).toArray⟩ (128 * i)) 0 0 0 (nf + 1)).1 := by
      rw [hDom5]; dsimp only [GoldilocksExt5.embed]
      exact b2_chainBlocks_flush_pref (mem := ste4.mem) hInv0.1 (by omega)
        (fun i hi => bytesBlock_append_prefix bs (Wire.encU32 lo) i (by omega))
        (by rw [hD4eq]; exact hInv0.2.2.2.2.1)
        (by rw [← hT4]; exact hComp5)
    refine ⟨fe5, ste5, by clear * - hstepPre hfd0 hfe1 hfe2 hfe3 hfe4 hfe5; omega,
      by clear * - hstepPre hsd0 hse1 hse2 hse3 hse4 hse5; omega, hpce5,
      hSP5, by rw [hFr5 _ hS13nf, hStE4.2, memWrite_ne (by decide), hKeep10 StdRam.S13 (by unfold Ram.BLK_W StdRam.S13; omega) (by decide) (by decide) (by decide)],
      ?_, fun a ha => by
        have ha5 : a ≠ Ram.SP ∧ ¬ B2StreamFootprint a ∧ ¬ (sp + 1 ≤ a ∧ a < Ram.CALL_STACK_BASE + 32) :=
          ⟨fun h => ha (Or.inr (Or.inl h)), fun h => ha (Or.inl h), fun h => ha (Or.inr (Or.inr h))⟩
        rw [hFr5 a ha5, hStE4.2, memWrite_ne (fun h => ha (Or.inl (by simp [B2StreamFootprint, h]))), hFr10 a ha], ?_, hrune5⟩
    · rw [hB2N5]; dsimp only [GoldilocksExt5.embed]
      rw [gl_add_toNat_of_lt (by rw [gl_toNat_ofNat_of_lt (by rw [gl_order_val]; decide)]; have hord := gl_order_val; clear * - hhOrd4 hord; omega),
          gl_toNat_ofNat_of_lt (by rw [gl_order_val]; decide), hStE4.2, memWrite_ne (by decide),
          hKeep10 Ram.B2_NEXT_H (by unfold Ram.BLK_W Ram.B2_NEXT_H; omega) (by decide) (by decide) (by decide)]
    · refine ⟨nf + 1, 0, by decide, by omega,
        by unfold b2NumFull; simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte]; omega,
        by rw [hTot5', hStE4.2, memWrite_ne (by decide), hStC10.2.2,
            memWrite_ne (by unfold Ram.BLK_W Ram.BLK_TOTAL_BYTES; omega), memWrite_same, hbs1Len],
        by rw [hIsF5]; simp, by simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]; exact hChain1,
        hZero5'.2.1, fun w hw => by omega, fun w _ hw2 => hZero5'.1 w hw2⟩
  · -- `widx + 1 ≠ 16` (`widx + 1 < 16`): jumped directly to `pc + 100`!
    rw [hStC10.1] at hne16
    have hw16 : widx + 1 < 16 := by
      by_contra hge
      have hEq16 : widx + 1 = 16 := by omega
      exact hne16 (by rw [hEq16])
    have hmd0 : std0.mem = stc10.mem := by rw [hstd0]
    refine ⟨fd0, std0, by clear * - hstepPre hfd0; omega, by clear * - hstepPre hsd0; omega, by rw [hstd0],
      by rw [hmd0, hKeep10 Ram.SP (by unfold Ram.BLK_W Ram.SP; omega) (by decide) (by decide) (by decide), hSP0],
      by rw [hmd0, hKeep10 StdRam.S13 (by unfold Ram.BLK_W StdRam.S13; omega) (by decide) (by decide) (by decide)],
      by rw [hmd0, hKeep10 Ram.B2_NEXT_H (by unfold Ram.BLK_W Ram.B2_NEXT_H; omega) (by decide) (by decide) (by decide)]; omega,
      fun a ha => by rw [hmd0, hFr10 a ha], ?_, hrund0⟩
    refine ⟨nf, widx + 1, hw16, by omega, ?_,
      by rw [hmd0, hStC10.2.2, memWrite_ne (by unfold Ram.BLK_W Ram.BLK_TOTAL_BYTES; omega), memWrite_same, hbs1Len],
      by rw [hmd0, hKeep10 Ram.BLK_IS_FIRST (by unfold Ram.BLK_W Ram.BLK_IS_FIRST; omega) (by decide) (by decide) (by decide), hInv0.2.2.2.1],
      ?_,
      by rw [hmd0, hStC10.2.2, memWrite_ne (by unfold Ram.BLK_W Ram.BLK_WORD_IDX; omega), memWrite_ne (by decide), hStB5.2.2, memWrite_same],
      fun w hw => by rw [hmd0]; exact hBlk1 w hw,
      fun w hw1 hw2 => by
        rw [hmd0, hKeep10 (Ram.BLK_W + w) (by omega) (by unfold Ram.BLK_W Ram.BLK_TOTAL_BYTES; omega)
            (by unfold Ram.BLK_W Ram.BLK_WORD_IDX; omega) (by unfold Ram.BLK_W StdRam.S14; omega)]
        exact hInv0.2.2.2.2.2.2.2.2.2.2.1 w (by omega) hw2⟩
    · rw [hbs1Len]; unfold b2NumFull
      simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte]
      omega
    · by_cases h0 : nf = 0
      · simp only [h0, ↓reduceIte]
        rw [hmd0, hKeep10 Ram.BLK_DOM_OR_HPREV (by unfold Ram.BLK_W Ram.BLK_DOM_OR_HPREV; omega) (by decide) (by decide) (by decide)]
        have hD := hInv0.2.2.2.2.1
        change (if nf = 0 then _ else _) at hD
        simp only [h0, ↓reduceIte] at hD; exact hD
      · simp only [h0, ↓reduceIte]
        rw [hmd0, hKeep10 Ram.BLK_DOM_OR_HPREV (by unfold Ram.BLK_W Ram.BLK_DOM_OR_HPREV; omega) (by decide) (by decide) (by decide)]
        have hD := hInv0.2.2.2.2.1
        change (if nf = 0 then _ else _) at hD
        simp only [h0, ↓reduceIte] at hD; rw [hD]
        exact congrArg Prod.fst (chainBlocks_congr (blake2bDomainH0 domId) _ _ 0 0 0 nf
          (fun i hi => by rw [Nat.zero_add]; exact (bytesBlock_append_prefix bs _ i (by omega)).symm))

/-- Part 2 of `biw = 4` path (`pc + 100 .. pc + 213`): loads `hi` into `BLK_CUR_LO`, sets `BIW = 4`, jumps to `pc + 213`. -/
private theorem exec_puw_align4_post {pc sp domId lo hi nf1 widx1 : Nat}
    {bs1 : List UInt8}
    (hdom : domId < numBlake2bDomains)
    (hhi : hi < 2 ^ 32) (hLen1 : bs1.length + 4 < 2 ^ 32)
    (hpcOrd : pc + 223 < Goldilocks.order)
    (hw1Lt : widx1 < 16)
    (hbs1Eq : bs1.length = 128 * nf1 + 8 * widx1)
    (hnf1Next : b2NumFull (bs1.length + 4) = nf1)
    (hcA6 : CodeAt prog (pc + 100) (emitSetReg 1 0))
    (hcA7 : CodeAt prog (pc + 102)
      [insLoadMem StdRam.S13, insExt5GetLimb 1, insExt5FromR0, insStoreMem Ram.BLK_CUR_LO,
       insMoviNat 0, insExt5FromR0, insStoreMem Ram.BLK_CUR_HI,
       insMoviNat 4, insExt5FromR0, insStoreMem Ram.BLK_BYTE_IN_WORD,
       insMoviNat 1, insExt5FromR0, insStoreMem Ram.BLK_BYTE_MUL, insStoreMem Ram.BLK_TMP,
       insLoadMem Ram.BLK_TOTAL_BYTES, insAddi 4, insExt5FromR0, insStoreMem Ram.BLK_TOTAL_BYTES,
       insJmp (pc + 213)])
    {fA : Nat} {stA : VmState}
    (hpcA : stA.pc = pc + 100)
    (hSPA : stA.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat (sp + 1)))
    (hS13 : stA.mem StdRam.S13 = ⟨Goldilocks.ofNat lo, Goldilocks.ofNat hi, Goldilocks.zero, Goldilocks.zero, Goldilocks.zero⟩)
    (hATot : stA.mem Ram.BLK_TOTAL_BYTES = GoldilocksExt5.embed (Goldilocks.ofNat bs1.length))
    (hAIsF : stA.mem Ram.BLK_IS_FIRST = GoldilocksExt5.embed (Goldilocks.ofNat (if nf1 = 0 then 1 else 0)))
    (hADom : if nf1 = 0 then stA.mem Ram.BLK_DOM_OR_HPREV = GoldilocksExt5.embed (Goldilocks.ofNat domId)
      else tape.b2Table (stA.mem Ram.BLK_DOM_OR_HPREV).c0.toNat =
        (chainBlocks (blake2bDomainH0 domId) (fun i => bytesBlock ⟨bs1.toArray⟩ (128 * i)) 0 0 0 nf1).1)
    (hAWidx : stA.mem Ram.BLK_WORD_IDX = GoldilocksExt5.embed (Goldilocks.ofNat widx1))
    (hAWlt : ∀ w < widx1, stA.mem (Ram.BLK_W + w) = u64AsWordCell (blockWord (bytesBlock ⟨bs1.toArray⟩ (128 * nf1)) w))
    (hAWge : ∀ w, widx1 ≤ w → w < 16 → stA.mem (Ram.BLK_W + w) = GoldilocksExt5.zero)
    (hrunA : runMicroVmFuel prog pubIo memSize tape fA stA = some true) :
    ∃ f1 st1, f1 < fA ∧ stA.step < st1.step ∧ st1.pc = pc + 213 ∧
      st1.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat (sp + 1)) ∧
      st1.mem Ram.B2_NEXT_H = stA.mem Ram.B2_NEXT_H ∧
      B2StreamInv tape st1.mem domId (bs1 ++ Wire.encU32 hi) ∧
      MemAgreeOn (fun a => ¬ B2StreamFootprint a) stA.mem st1.mem ∧
      runMicroVmFuel prog pubIo memSize tape f1 st1 = some true := by
  obtain ⟨fg0, stg0, hfg0, hsg0, hpcg0, hqg0, hrung0⟩ :=
    exec_emitSetReg_ne0 (pc := pc + 100) (dst := 1) (val := 0) (by decide) (by decide) hcA6 fA stA hpcA trivial hrunA
  have ⟨hcG7, hcG12⟩ := codeAt_split (show CodeAt prog (pc + 102)
      ([insLoadMem StdRam.S13, insExt5GetLimb 1, insExt5FromR0, insStoreMem Ram.BLK_CUR_LO,
        insMoviNat 0, insExt5FromR0, insStoreMem Ram.BLK_CUR_HI] ++
       [insMoviNat 4, insExt5FromR0, insStoreMem Ram.BLK_BYTE_IN_WORD,
        insMoviNat 1, insExt5FromR0, insStoreMem Ram.BLK_BYTE_MUL, insStoreMem Ram.BLK_TMP,
        insLoadMem Ram.BLK_TOTAL_BYTES, insAddi 4, insExt5FromR0, insStoreMem Ram.BLK_TOTAL_BYTES,
        insJmp (pc + 213)]) from hcA7) (n := 7)
  have ⟨hcG7b, hcG5⟩ := codeAt_split (show CodeAt prog (pc + 102 + 7)
      ([insMoviNat 4, insExt5FromR0, insStoreMem Ram.BLK_BYTE_IN_WORD,
        insMoviNat 1, insExt5FromR0, insStoreMem Ram.BLK_BYTE_MUL, insStoreMem Ram.BLK_TMP] ++
       [insLoadMem Ram.BLK_TOTAL_BYTES, insAddi 4, insExt5FromR0, insStoreMem Ram.BLK_TOTAL_BYTES,
        insJmp (pc + 213)]) from hcG12) (n := 7)
  obtain ⟨fg1, stg1, hfg1, hsg1, hpcg1, ⟨_, hqg1⟩, hrung1⟩ := exec_loadMem (codeAt_head hcG7) fg0 stg0 hpcg0 trivial hrung0
  obtain ⟨fg2, stg2, hfg2, hsg2, hpcg2, hqg2, hrung2⟩ := exec_ext5GetLimb 1 (by decide) (codeAt_head (codeAt_tail hcG7)) fg1 stg1 hpcg1 trivial hrung1
  obtain ⟨fg3, stg3, hfg3, hsg3, hpcg3, hqg3, hrung3⟩ := exec_ext5FromR0 (codeAt_head (codeAt_tail (codeAt_tail hcG7))) fg2 stg2 hpcg2 trivial hrung2
  obtain ⟨fg4, stg4, hfg4, hsg4, hpcg4, ⟨_, hqg4⟩, hrung4⟩ := exec_storeMem (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hcG7)))) fg3 stg3 hpcg3 trivial hrung3
  have hcG3 := codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hcG7)))
  obtain ⟨fg5, stg5, hfg5, hsg5, hpcg5, hqg5, hrung5⟩ := exec_moviNat 0 (codeAt_head hcG3) fg4 stg4 hpcg4 trivial hrung4
  obtain ⟨fg6, stg6, hfg6, hsg6, hpcg6, hqg6, hrung6⟩ := exec_ext5FromR0 (codeAt_head (codeAt_tail hcG3)) fg5 stg5 hpcg5 trivial hrung5
  obtain ⟨fg7, stg7, hfg7, hsg7, hpcg7, ⟨_, hqg7⟩, hrung7⟩ := exec_storeMem (codeAt_head (codeAt_tail (codeAt_tail hcG3))) fg6 stg6 hpcg6 trivial hrung6
  have hStG7 : stg7.r1 = Goldilocks.ofNat 0 ∧
      stg7.mem = memWrite (memWrite stA.mem Ram.BLK_CUR_LO (GoldilocksExt5.embed (Goldilocks.ofNat hi)))
        Ram.BLK_CUR_HI (GoldilocksExt5.embed (Goldilocks.ofNat 0)) := by
    rw [hqg7, hqg6, hqg5, hqg4, hqg3, hqg2, hqg1, hqg0]
    simp [VmState.setReg, zero_add_p (a := StdRam.S13) (by decide), zero_add_p (a := Ram.BLK_CUR_LO) (by decide),
      zero_add_p (a := Ram.BLK_CUR_HI) (by decide), hS13, ext5GetLimb]
  obtain ⟨fh1, sth1, hfh1, hsh1, hpch1, hqh1, hrunh1⟩ := exec_moviNat 4 (codeAt_head hcG7b) fg7 stg7 (by clear * - hpcg7; omega) trivial hrung7
  obtain ⟨fh2, sth2, hfh2, hsh2, hpch2, hqh2, hrunh2⟩ := exec_ext5FromR0 (codeAt_head (codeAt_tail hcG7b)) fh1 sth1 hpch1 trivial hrunh1
  obtain ⟨fh3, sth3, hfh3, hsh3, hpch3, ⟨_, hqh3⟩, hrunh3⟩ := exec_storeMem (codeAt_head (codeAt_tail (codeAt_tail hcG7b))) fh2 sth2 hpch2 trivial hrunh2
  obtain ⟨fh4, sth4, hfh4, hsh4, hpch4, hqh4, hrunh4⟩ := exec_moviNat 1 (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hcG7b)))) fh3 sth3 hpch3 trivial hrunh3
  have hcG3b := codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hcG7b)))
  obtain ⟨fh5, sth5, hfh5, hsh5, hpch5, hqh5, hrunh5⟩ := exec_ext5FromR0 (codeAt_head hcG3b) fh4 sth4 hpch4 trivial hrunh4
  obtain ⟨fh6, sth6, hfh6, hsh6, hpch6, ⟨_, hqh6⟩, hrunh6⟩ := exec_storeMem (codeAt_head (codeAt_tail hcG3b)) fh5 sth5 hpch5 trivial hrunh5
  obtain ⟨fh7, sth7, hfh7, hsh7, hpch7, ⟨_, hqh7⟩, hrunh7⟩ := exec_storeMem (codeAt_head (codeAt_tail (codeAt_tail hcG3b))) fh6 sth6 hpch6 trivial hrunh6
  have hStH7 : sth7.r1 = Goldilocks.ofNat 0 ∧
      sth7.mem = memWrite (memWrite (memWrite stg7.mem
        Ram.BLK_BYTE_IN_WORD (GoldilocksExt5.embed (Goldilocks.ofNat 4)))
        Ram.BLK_BYTE_MUL (GoldilocksExt5.embed (Goldilocks.ofNat 1)))
        Ram.BLK_TMP (GoldilocksExt5.embed (Goldilocks.ofNat 1)) := by
    rw [hqh7, hqh6, hqh5, hqh4, hqh3, hqh2, hqh1]
    simp [hStG7.1, zero_add_p (a := Ram.BLK_BYTE_IN_WORD) (by decide),
      zero_add_p (a := Ram.BLK_BYTE_MUL) (by decide), zero_add_p (a := Ram.BLK_TMP) (by decide)]
  obtain ⟨fj1, stj1, hfj1, hsj1, hpcj1, ⟨_, hqj1⟩, hrunj1⟩ := exec_loadMem (codeAt_head hcG5) fh7 sth7 (by clear * - hpch7; omega) trivial hrunh7
  obtain ⟨fj2, stj2, hfj2, hsj2, hpcj2, hqj2, hrunj2⟩ := exec_addi 4 (codeAt_head (codeAt_tail hcG5)) fj1 stj1 hpcj1 trivial hrunj1
  obtain ⟨fj3, stj3, hfj3, hsj3, hpcj3, hqj3, hrunj3⟩ := exec_ext5FromR0 (codeAt_head (codeAt_tail (codeAt_tail hcG5))) fj2 stj2 hpcj2 trivial hrunj2
  obtain ⟨fj4, stj4, hfj4, hsj4, hpcj4, ⟨_, hqj4⟩, hrunj4⟩ := exec_storeMem (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hcG5)))) fj3 stj3 hpcj3 trivial hrunj3
  obtain ⟨fj5, stj5, hfj5, hsj5, hpcj5, hqj5, hrunj5⟩ :=
    exec_jmp (pc := pc + 120) (target := pc + 213) (by clear * - hpcOrd; omega)
      (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hcG5)))))
      fj4 stj4 (by clear * - hpcj4; omega) trivial hrunj4
  have hmj5 : stj5.mem = memWrite sth7.mem Ram.BLK_TOTAL_BYTES (GoldilocksExt5.embed (Goldilocks.ofNat (bs1.length + 4))) := by
    rw [hqj5, hqj4, hqj3, hqj2, hqj1]
    simp only [hStH7.1, hStH7.2, hStG7.2, zero_add_p (a := Ram.BLK_TOTAL_BYTES) (by decide),
      memWrite_ne (show Ram.BLK_TOTAL_BYTES ≠ Ram.BLK_TMP by decide),
      memWrite_ne (show Ram.BLK_TOTAL_BYTES ≠ Ram.BLK_BYTE_MUL by decide),
      memWrite_ne (show Ram.BLK_TOTAL_BYTES ≠ Ram.BLK_BYTE_IN_WORD by decide),
      memWrite_ne (show Ram.BLK_TOTAL_BYTES ≠ Ram.BLK_CUR_HI by decide),
      memWrite_ne (show Ram.BLK_TOTAL_BYTES ≠ Ram.BLK_CUR_LO by decide), hATot]
    simp [GoldilocksExt5.embed, gl_add_ofNat_eq]
  have hKeepJ : ∀ a, a ≠ Ram.BLK_TOTAL_BYTES → a ≠ Ram.BLK_TMP → a ≠ Ram.BLK_BYTE_MUL →
      a ≠ Ram.BLK_BYTE_IN_WORD → a ≠ Ram.BLK_CUR_HI → a ≠ Ram.BLK_CUR_LO →
      stj5.mem a = stA.mem a := fun a h1 h2 h3 h4 h5 h6 => by
    rw [hmj5, memWrite_ne h1, hStH7.2, memWrite_ne h2, memWrite_ne h3, memWrite_ne h4,
        hStG7.2, memWrite_ne h5, memWrite_ne h6]
  have hInvFinal : B2StreamInv tape stj5.mem domId (bs1 ++ Wire.encU32 hi) := by
    have hlen4 : (bs1 ++ Wire.encU32 hi).length = bs1.length + 4 := by simp [Wire.encU32, Wire.encLE]
    have hWnow : (blockWord (bytesBlock ⟨(bs1 ++ Wire.encU32 hi).toArray⟩ (128 * nf1)) widx1).toNat = hi := by
      rw [blockWord_bytesBlock _ _ _ hw1Lt]
      have h0 := word64_append_u32_here bs1 hi (128 * nf1 + 8 * widx1) 0 hhi (by omega) (by decide)
      have hz : word64 ⟨bs1.toArray⟩ (128 * nf1 + 8 * widx1) = 0 := word64_zero_of_ge (by omega)
      rw [h0.1, hz]; simp
    unfold B2StreamInv; dsimp only
    rw [hlen4, hnf1Next, show bs1.length + 4 - 128 * nf1 = 8 * widx1 + 4 by omega,
        show (8 * widx1 + 4) / 8 = widx1 by omega, show (8 * widx1 + 4) % 8 = 4 by omega]
    refine ⟨hdom, hLen1,
      by rw [hmj5, memWrite_same],
      by rw [hKeepJ Ram.BLK_IS_FIRST (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hAIsF],
      ?_,
      by rw [hKeepJ Ram.BLK_WORD_IDX (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hAWidx],
      by rw [hmj5, memWrite_ne (by decide), hStH7.2, memWrite_ne (by decide), memWrite_ne (by decide), memWrite_same],
      by rw [hmj5, memWrite_ne (by decide), hStH7.2, memWrite_same]; rfl,
      by rw [hmj5, memWrite_ne (by decide), hStH7.2, memWrite_ne (by decide), memWrite_same]; rfl,
      fun w hw => by
        rw [hKeepJ (Ram.BLK_W + w) (by unfold Ram.BLK_W Ram.BLK_TOTAL_BYTES; omega)
            (by unfold Ram.BLK_W Ram.BLK_TMP; omega) (by unfold Ram.BLK_W Ram.BLK_BYTE_MUL; omega)
            (by unfold Ram.BLK_W Ram.BLK_BYTE_IN_WORD; omega) (by unfold Ram.BLK_W Ram.BLK_CUR_HI; omega)
            (by unfold Ram.BLK_W Ram.BLK_CUR_LO; omega),
            hAWlt w hw, blockWord_bytesBlock _ _ _ (by omega), blockWord_bytesBlock _ _ _ (by omega)]
        exact congrArg u64AsWordCell (word64_append_eq (by omega)).symm,
      fun w hw1 hw2 => by
        rw [hKeepJ (Ram.BLK_W + w) (by unfold Ram.BLK_W Ram.BLK_TOTAL_BYTES; omega)
            (by unfold Ram.BLK_W Ram.BLK_TMP; omega) (by unfold Ram.BLK_W Ram.BLK_BYTE_MUL; omega)
            (by unfold Ram.BLK_W Ram.BLK_BYTE_IN_WORD; omega) (by unfold Ram.BLK_W Ram.BLK_CUR_HI; omega)
            (by unfold Ram.BLK_W Ram.BLK_CUR_LO; omega)]
        exact hAWge w hw1 hw2, ?_⟩
    · by_cases h0 : nf1 = 0
      · simp only [h0, ↓reduceIte] at hADom ⊢
        rw [hKeepJ Ram.BLK_DOM_OR_HPREV (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hADom]
      · simp only [h0, ↓reduceIte] at hADom ⊢
        rw [hKeepJ Ram.BLK_DOM_OR_HPREV (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hADom]
        exact congrArg Prod.fst (chainBlocks_congr (blake2bDomainH0 domId) _ _ 0 0 0 nf1
          (fun i hi => by rw [Nat.zero_add]; exact (bytesBlock_append_prefix bs1 _ i (by omega)).symm))
    · simp only [hw1Lt, ↓reduceIte, hWnow, Nat.mod_eq_of_lt hhi, Nat.div_eq_of_lt hhi]
      exact ⟨by rw [hmj5, memWrite_ne (by decide), hStH7.2, memWrite_ne (by decide), memWrite_ne (by decide),
                  memWrite_ne (by decide), hStG7.2, memWrite_ne (by decide), memWrite_same],
             by rw [hmj5, memWrite_ne (by decide), hStH7.2, memWrite_ne (by decide), memWrite_ne (by decide),
                  memWrite_ne (by decide), hStG7.2, memWrite_same]⟩
  refine ⟨fj5, stj5,
    by clear * - hfg0 hfg1 hfg2 hfg3 hfg4 hfg5 hfg6 hfg7 hfh1 hfh2 hfh3 hfh4 hfh5 hfh6 hfh7 hfj1 hfj2 hfj3 hfj4 hfj5; omega,
    by clear * - hsg0 hsg1 hsg2 hsg3 hsg4 hsg5 hsg6 hsg7 hsh1 hsh2 hsh3 hsh4 hsh5 hsh6 hsh7 hsj1 hsj2 hsj3 hsj4 hsj5; omega,
    hpcj5,
    by rw [hKeepJ Ram.SP (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hSPA],
    by rw [hKeepJ Ram.B2_NEXT_H (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)],
    hInvFinal,
    fun a ha =>
      hKeepJ a (fun h => ha (by simp [B2StreamFootprint, h])) (fun h => ha (by simp [B2StreamFootprint, h]))
        (fun h => ha (by simp [B2StreamFootprint, h])) (fun h => ha (by simp [B2StreamFootprint, h]))
        (fun h => ha (by simp [B2StreamFootprint, h])) (fun h => ha (by simp [B2StreamFootprint, h])),
    hrunj5⟩

/-- Hoisted `biw = 0 ∧ widx = 16` full-block flush path (`pc + 49 .. pc + 65`) of `sub_b2_push_u32_word`. -/
private theorem exec_puw_flush_biw0 {pc flushPc zeroPc feed8Pc feed5Pc sp domId lo hi : Nat}
    {bs : List UInt8}
    (hlo : lo < 2 ^ 32) (hhi : hi < 2 ^ 32) (hLen : bs.length + 8 < 2 ^ 32)
    (hpcOrd : pc + 223 < Goldilocks.order) (hflushOrd : flushPc + 111 < Goldilocks.order)
    (hzOrd : zeroPc < Goldilocks.order) (hf8Ord : feed8Pc + 100 < Goldilocks.order)
    (hf5Ord : feed5Pc < Goldilocks.order)
    (hspLo : Ram.CALL_STACK_BASE ≤ sp) (hspHi : sp + 4 < Ram.CALL_STACK_BASE + 32)
    (hRem128 : bs.length - 128 * b2NumFull bs.length = 128)
    (hcFlCall : CodeAt prog (pc + 49) [insMoviNat 0, insExt5FromR0, insStoreMem Ram.B2_S0, insJal flushPc])
    (hcFlSR : CodeAt prog (pc + 53) (emitSetReg 1 0))
    (hcFlSt : CodeAt prog (pc + 55)
      [insLoadMem StdRam.S13, insStoreMem Ram.BLK_W, insMoviNat 1, insExt5FromR0, insStoreMem Ram.BLK_WORD_IDX,
       insLoadMem Ram.BLK_TOTAL_BYTES, insAddi 8, insExt5FromR0, insStoreMem Ram.BLK_TOTAL_BYTES, insJmp (pc + 213)])
    (hFlush : CodeAt prog flushPc (emitSubB2FlushBlock flushPc feed8Pc zeroPc))
    (hZero : CodeAt prog zeroPc emitSubB2ZeroBlk)
    (hFeed8 : CodeAt prog feed8Pc (emitSubB2Feed8Pairs feed5Pc))
    (hFeed5 : CodeAt prog feed5Pc emitSubB2Feed5Pairs)
    {f0 : Nat} {st0 : VmState}
    (hpc0 : st0.pc = pc + 49)
    (hr10 : st0.r1 = Goldilocks.ofNat 0)
    (hSP0 : st0.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat (sp + 1)))
    (hS13 : st0.mem StdRam.S13 = ⟨Goldilocks.ofNat lo, Goldilocks.ofNat hi, Goldilocks.zero, Goldilocks.zero, Goldilocks.zero⟩)
    (hhOrd : 8 * ((st0.mem Ram.B2_NEXT_H).c0.toNat + 26) + 8 < Goldilocks.order)
    (hInv : B2StreamInv tape st0.mem domId bs)
    (hrun0 : runMicroVmFuel prog pubIo memSize tape f0 st0 = some true) :
    ∃ f1 st1, f1 < f0 ∧ st0.step < st1.step ∧ st1.pc = pc + 213 ∧
      st1.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat (sp + 1)) ∧
      (st1.mem Ram.B2_NEXT_H).c0.toNat ≤ (st0.mem Ram.B2_NEXT_H).c0.toNat + 26 ∧
      B2StreamInv tape st1.mem domId (bs ++ Wire.encU64 (lo + 2 ^ 32 * hi)) ∧
      MemAgreeOn (fun a => ¬ (B2StreamFootprint a ∨ a = Ram.SP ∨ (sp + 1 ≤ a ∧ a < Ram.CALL_STACK_BASE + 32))) st0.mem st1.mem ∧
      runMicroVmFuel prog pubIo memSize tape f1 st1 = some true := by
  set nf := b2NumFull bs.length
  have ⟨_, _, hlenEq⟩ := b2NumFull_append_full hRem128
  obtain ⟨fl1, stl1, hfl1, hsl1, hpcl1, hql1, hrunl1⟩ := exec_moviNat 0 (codeAt_head hcFlCall) f0 st0 hpc0 trivial hrun0
  obtain ⟨fl2, stl2, hfl2, hsl2, hpcl2, hql2, hrunl2⟩ := exec_ext5FromR0 (codeAt_head (codeAt_tail hcFlCall)) fl1 stl1 hpcl1 trivial hrunl1
  obtain ⟨fl3, stl3, hfl3, hsl3, hpcl3, ⟨_, hql3⟩, hrunl3⟩ := exec_storeMem (codeAt_head (codeAt_tail (codeAt_tail hcFlCall))) fl2 stl2 hpcl2 trivial hrunl2
  obtain ⟨fl4, stl4, hfl4, hsl4, hpcl4, hql4, hrunl4⟩ :=
    exec_jal (pc := pc + 52) (target := flushPc) (by clear * - hflushOrd; omega)
      (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hcFlCall))))
      fl3 stl3 (by clear * - hpcl3; omega) trivial hrunl3
  have hStL4 : stl4.r3 = Goldilocks.ofNat (pc + 53) ∧
      stl4.mem = memWrite st0.mem Ram.B2_S0 (GoldilocksExt5.embed (Goldilocks.ofNat 0)) := by
    rw [hql4, hql3, hql2, hql1]; simp [hr10, zero_add_p (a := Ram.B2_S0) (by decide)]
  have hhOrdL : 8 * (stl4.mem Ram.B2_NEXT_H).c0.toNat + 8 < Goldilocks.order := by
    rw [hStL4.2, memWrite_ne (by decide)]; clear * - hhOrd; omega
  obtain ⟨fl5, stl5, hfl5, hsl5, hpcl5,
      ⟨_, _, hComp5, _, hDom5, hIsF5, hTot5', hB2N5, hZero5, hSP5', hFr5⟩, hrunl5⟩ :=
    exec_subB2FlushBlock (pc := flushPc) (feed5Pc := feed5Pc) (feed8Pc := feed8Pc) (zeroBlkPc := zeroPc)
      (retPc := pc + 53) (sp := sp + 1) (isFirst := decide (nf = 0)) (f0 := false)
      (blk := bytesBlock ⟨bs.toArray⟩ (128 * nf))
      (by clear * - hpcOrd; omega) hflushOrd hf5Ord (by clear * - hf8Ord; omega) hf8Ord hzOrd
      (by omega) (by omega) hFeed5 hFeed8 hZero hFlush fl4 stl4 hpcl4
      ⟨hStL4.1, by rw [hStL4.2, memWrite_ne (by decide), hSP0], hhOrdL,
       by rw [hStL4.2, memWrite_ne (by decide), hInv.2.2.2.1]
          change GoldilocksExt5.embed (Goldilocks.ofNat (if nf = 0 then 1 else 0)) = _
          by_cases h0 : nf = 0 <;> simp [h0],
       by rw [hStL4.2, memWrite_same]; rfl,
       fun w hw => by
         rw [hStL4.2, memWrite_ne (by unfold Ram.BLK_W Ram.B2_S0; omega)]
         exact hInv.2.2.2.2.2.2.2.2.2.1 w (by rw [hRem128]; omega)⟩ hrunl4
  have hZero5' := hZero5 rfl
  have hSP5 : stl5.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat (sp + 1)) := by
    rw [hSP5', hStL4.2, memWrite_ne (by decide), hSP0]
  have ⟨hcFS5, hcFS5b⟩ := codeAt_split (show CodeAt prog (pc + 55)
      ([insLoadMem StdRam.S13, insStoreMem Ram.BLK_W, insMoviNat 1, insExt5FromR0, insStoreMem Ram.BLK_WORD_IDX] ++
       [insLoadMem Ram.BLK_TOTAL_BYTES, insAddi 8, insExt5FromR0, insStoreMem Ram.BLK_TOTAL_BYTES, insJmp (pc + 213)]) from hcFlSt) (n := 5)
  obtain ⟨fm0, stm0, hfm0, hsm0, hpcm0, hqm0, hrunm0⟩ :=
    exec_emitSetReg_ne0 (pc := pc + 53) (dst := 1) (val := 0) (by decide) (by decide) hcFlSR fl5 stl5 hpcl5 trivial hrunl5
  obtain ⟨fm1, stm1, hfm1, hsm1, hpcm1, ⟨_, hqm1⟩, hrunm1⟩ := exec_loadMem (codeAt_head hcFS5) fm0 stm0 hpcm0 trivial hrunm0
  obtain ⟨fm2, stm2, hfm2, hsm2, hpcm2, ⟨_, hqm2⟩, hrunm2⟩ := exec_storeMem (codeAt_head (codeAt_tail hcFS5)) fm1 stm1 hpcm1 trivial hrunm1
  obtain ⟨fm3, stm3, hfm3, hsm3, hpcm3, hqm3, hrunm3⟩ := exec_moviNat 1 (codeAt_head (codeAt_tail (codeAt_tail hcFS5))) fm2 stm2 hpcm2 trivial hrunm2
  obtain ⟨fm4, stm4, hfm4, hsm4, hpcm4, hqm4, hrunm4⟩ := exec_ext5FromR0 (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hcFS5)))) fm3 stm3 hpcm3 trivial hrunm3
  obtain ⟨fm5, stm5, hfm5, hsm5, hpcm5, ⟨_, hqm5⟩, hrunm5⟩ := exec_storeMem (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hcFS5))))) fm4 stm4 hpcm4 trivial hrunm4
  obtain ⟨fm6, stm6, hfm6, hsm6, hpcm6, ⟨_, hqm6⟩, hrunm6⟩ := exec_loadMem (codeAt_head hcFS5b) fm5 stm5 (by clear * - hpcm5; omega) trivial hrunm5
  obtain ⟨fm7, stm7, hfm7, hsm7, hpcm7, hqm7, hrunm7⟩ := exec_addi 8 (codeAt_head (codeAt_tail hcFS5b)) fm6 stm6 hpcm6 trivial hrunm6
  obtain ⟨fm8, stm8, hfm8, hsm8, hpcm8, hqm8, hrunm8⟩ := exec_ext5FromR0 (codeAt_head (codeAt_tail (codeAt_tail hcFS5b))) fm7 stm7 hpcm7 trivial hrunm7
  obtain ⟨fm9, stm9, hfm9, hsm9, hpcm9, ⟨_, hqm9⟩, hrunm9⟩ := exec_storeMem (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hcFS5b)))) fm8 stm8 hpcm8 trivial hrunm8
  obtain ⟨fm10, stm10, hfm10, hsm10, hpcm10, hqm10, hrunm10⟩ :=
    exec_jmp (pc := pc + 64) (target := pc + 213) (by clear * - hpcOrd; omega)
      (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hcFS5b))))) fm9 stm9 (by clear * - hpcm9; omega) trivial hrunm9
  have hS13nf5 : StdRam.S13 ≠ Ram.SP ∧ ¬ B2StreamFootprint StdRam.S13 ∧ ¬ (sp + 1 ≤ StdRam.S13 ∧ StdRam.S13 < Ram.CALL_STACK_BASE + 32) :=
    ⟨by decide, not_b2StreamFootprint_of_eq (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))),
     fun ⟨_, h2⟩ => by unfold StdRam.S13 Ram.CALL_STACK_BASE at h2; omega⟩
  have hS13_5 : stl5.mem StdRam.S13 = ⟨Goldilocks.ofNat lo, Goldilocks.ofNat hi, Goldilocks.zero, Goldilocks.zero, Goldilocks.zero⟩ := by
    rw [hFr5 _ hS13nf5, hStL4.2, memWrite_ne (by decide), hS13]
  have hTot5 : stl5.mem Ram.BLK_TOTAL_BYTES = GoldilocksExt5.embed (Goldilocks.ofNat bs.length) := by
    rw [hTot5', hStL4.2, memWrite_ne (by decide), hInv.2.2.1]
  have hmm10 : stm10.mem = memWrite (memWrite (memWrite stl5.mem
      Ram.BLK_W ⟨Goldilocks.ofNat lo, Goldilocks.ofNat hi, Goldilocks.zero, Goldilocks.zero, Goldilocks.zero⟩)
      Ram.BLK_WORD_IDX (GoldilocksExt5.embed (Goldilocks.ofNat 1)))
      Ram.BLK_TOTAL_BYTES (GoldilocksExt5.embed (Goldilocks.ofNat (bs.length + 8))) := by
    have hStM5 : stm5.r1 = Goldilocks.ofNat 0 ∧
        stm5.mem = memWrite (memWrite stl5.mem
          Ram.BLK_W ⟨Goldilocks.ofNat lo, Goldilocks.ofNat hi, Goldilocks.zero, Goldilocks.zero, Goldilocks.zero⟩)
          Ram.BLK_WORD_IDX (GoldilocksExt5.embed (Goldilocks.ofNat 1)) := by
      rw [hqm5, hqm4, hqm3, hqm2, hqm1, hqm0]
      simp [VmState.setReg, zero_add_p (a := StdRam.S13) (by decide), zero_add_p (a := Ram.BLK_W) (by decide),
        zero_add_p (a := Ram.BLK_WORD_IDX) (by decide), hS13_5]
    rw [hqm10, hqm9, hqm8, hqm7, hqm6]
    simp only [hStM5.1, hStM5.2, zero_add_p (a := Ram.BLK_TOTAL_BYTES) (by decide),
      memWrite_ne (show Ram.BLK_TOTAL_BYTES ≠ Ram.BLK_WORD_IDX by decide),
      memWrite_ne (show Ram.BLK_TOTAL_BYTES ≠ Ram.BLK_W by decide), hTot5]
    simp [GoldilocksExt5.embed, gl_add_ofNat_eq]
  have hT4 : (stl4.mem Ram.BLK_TOTAL_BYTES).c0.toNat = 128 * (nf + 1) := by
    rw [hStL4.2, memWrite_ne (by decide), hInv.2.2.1]
    dsimp only [GoldilocksExt5.embed]; rw [gl_toNat_ofNat_of_lt (by rw [gl_order_val]; omega), hlenEq]
  have hBlkNfEq : bytesBlock ⟨(bs ++ Wire.encU64 (lo + 2 ^ 32 * hi)).toArray⟩ (128 * nf) =
      bytesBlock ⟨bs.toArray⟩ (128 * nf) := bytesBlock_append_prefix bs _ nf (by omega)
  have hChainNext : tape.b2Table (stl5.mem Ram.BLK_DOM_OR_HPREV).c0.toNat =
      (chainBlocks (blake2bDomainH0 domId) (fun i => bytesBlock ⟨(bs ++ Wire.encU64 (lo + 2 ^ 32 * hi)).toArray⟩ (128 * i)) 0 0 0 (nf + 1)).1 := by
    rw [hDom5]; dsimp only [GoldilocksExt5.embed]
    exact b2_chainBlocks_flush_pref (mem := stl4.mem) hInv.1 (by omega)
      (fun i hi => bytesBlock_append_prefix bs _ i (by omega))
      (by rw [hStL4.2, memWrite_ne (by decide)]; exact hInv.2.2.2.2.1)
      (by rw [hBlkNfEq, ← hT4]; exact hComp5)
  have hInvM : B2StreamInv tape stm10.mem domId (bs ++ Wire.encU64 (lo + 2 ^ 32 * hi)) := by
    have hlen8 : (bs ++ Wire.encU64 (lo + 2 ^ 32 * hi)).length = bs.length + 8 := by simp [Wire.encU64, Wire.encLE]
    have hnf8 : b2NumFull (bs ++ Wire.encU64 (lo + 2 ^ 32 * hi)).length = nf + 1 := by
      rw [hlen8]; unfold b2NumFull; simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte]; omega
    have hW0 : blockWord (bytesBlock ⟨(bs ++ Wire.encU64 (lo + 2 ^ 32 * hi)).toArray⟩ (128 * (nf + 1))) 0 = (lo + 2 ^ 32 * hi).toUInt64 := by
      rw [blockWord_bytesBlock _ _ _ (by decide), encU64_of_lo_hi hlo]
      have h0 := word64_append_u32_here bs lo (128 * (nf + 1) + 8 * 0) 0 hlo (by omega) (by decide)
      have h1 := word64_append_u32_here (bs ++ Wire.encU32 lo) hi (128 * (nf + 1) + 8 * 0) 4 hhi
        (by rw [List.length_append]; change bs.length + 4 = _; omega) (by decide)
      rw [List.append_assoc] at h1
      have hz : word64 ⟨bs.toArray⟩ (128 * (nf + 1) + 8 * 0) = 0 := word64_zero_of_ge (by omega)
      apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
      change (word64 ⟨(bs ++ (Wire.encU32 lo ++ Wire.encU32 hi)).toArray⟩ (128 * (nf + 1) + 8 * 0)).toNat = (lo + 2 ^ 32 * hi) % 2 ^ 64
      rw [h1.1, h0.1, hz, UInt64.toNat_zero, Nat.zero_add, Nat.pow_zero, Nat.mul_one,
          show (256 ^ 4 : Nat) = 2 ^ 32 by decide, Nat.mul_comm hi (2 ^ 32), Nat.mod_eq_of_lt (by omega)]
    have hW1 : blockWord (bytesBlock ⟨(bs ++ Wire.encU64 (lo + 2 ^ 32 * hi)).toArray⟩ (128 * (nf + 1))) 1 = 0 := by
      rw [blockWord_bytesBlock _ _ _ (by decide)]; exact word64_zero_of_ge (by omega)
    unfold B2StreamInv; dsimp only
    rw [hnf8, hlen8, show bs.length + 8 - 128 * (nf + 1) = 8 by omega]
    simp only [show (8 : Nat) / 8 = 1 from rfl, show (8 : Nat) % 8 = 0 from rfl,
      Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    refine ⟨hInv.1, hLen, by rw [hmm10, memWrite_same],
      by rw [hmm10, memWrite_ne (by decide), memWrite_ne (by decide), memWrite_ne (by decide), hIsF5],
      by rw [hmm10, memWrite_ne (by decide), memWrite_ne (by decide), memWrite_ne (by decide)]; exact hChainNext,
      by rw [hmm10, memWrite_ne (by decide), memWrite_same],
      by rw [hmm10, memWrite_ne (by decide), memWrite_ne (by decide), memWrite_ne (by decide), hZero5'.2.2.1],
      by rw [hmm10, memWrite_ne (by decide), memWrite_ne (by decide), memWrite_ne (by decide), hZero5'.2.2.2.2.2.1]; rfl,
      by rw [hmm10, memWrite_ne (by decide), memWrite_ne (by decide), memWrite_ne (by decide), hZero5'.2.2.2.2.2.2]; rfl,
      fun w hw => by
        have hw0 : w = 0 := by omega
        subst hw0; rw [hmm10, memWrite_ne (by decide), memWrite_ne (by decide), Nat.add_zero, memWrite_same, hW0, u64AsWordCell_lo_hi hlo hhi],
      fun w hw1 hw2 => by
        rw [hmm10, memWrite_ne (by unfold Ram.BLK_W Ram.BLK_TOTAL_BYTES; omega),
            memWrite_ne (by unfold Ram.BLK_W Ram.BLK_WORD_IDX; omega),
            memWrite_ne (by unfold Ram.BLK_W; omega)]
        exact hZero5'.1 w hw2,
      by rw [ite_eq_left_of_eq_true _ _ (eq_true (by decide : 1 < 16)), hW1]
         exact ⟨by rw [hmm10, memWrite_ne (by decide), memWrite_ne (by decide), memWrite_ne (by decide), hZero5'.2.2.2.1]; rfl,
                by rw [hmm10, memWrite_ne (by decide), memWrite_ne (by decide), memWrite_ne (by decide), hZero5'.2.2.2.2.1]; rfl⟩⟩
  refine ⟨fm10, stm10,
    by clear * - hfl1 hfl2 hfl3 hfl4 hfl5 hfm0 hfm1 hfm2 hfm3 hfm4 hfm5 hfm6 hfm7 hfm8 hfm9 hfm10; omega,
    by clear * - hsl1 hsl2 hsl3 hsl4 hsl5 hsm0 hsm1 hsm2 hsm3 hsm4 hsm5 hsm6 hsm7 hsm8 hsm9 hsm10; omega,
    hpcm10,
    by rw [hmm10, memWrite_ne (by decide), memWrite_ne (by decide), memWrite_ne (by decide), hSP5],
    ?_, hInvM, ?_, hrunm10⟩
  · rw [hmm10, memWrite_ne (by decide), memWrite_ne (by decide), memWrite_ne (by decide), hB2N5]
    dsimp only [GoldilocksExt5.embed]
    rw [gl_add_toNat_of_lt (by rw [gl_toNat_ofNat_of_lt (by rw [gl_order_val]; decide)]; have hord := gl_order_val; clear * - hhOrdL hord; omega),
        gl_toNat_ofNat_of_lt (by rw [gl_order_val]; decide), hStL4.2, memWrite_ne (by decide)]
  · intro a ha
    have ha5 : a ≠ Ram.SP ∧ ¬ B2StreamFootprint a ∧ ¬ (sp + 1 ≤ a ∧ a < Ram.CALL_STACK_BASE + 32) :=
      ⟨fun h => ha (Or.inr (Or.inl h)), fun h => ha (Or.inl h), fun h => ha (Or.inr (Or.inr h))⟩
    rw [hmm10, memWrite_ne (fun h => ha (Or.inl (by simp [B2StreamFootprint, h]))),
        memWrite_ne (fun h => ha (Or.inl (by simp [B2StreamFootprint, h]))),
        memWrite_ne (fun h => ha (Or.inl (by simp [B2StreamFootprint, h]))),
        hFr5 a ha5, hStL4.2, memWrite_ne (fun h => ha (Or.inl (by simp [B2StreamFootprint, h])))]

/-- **Certified `sub_b2_push_u32_word` (`223` instrs):**
Appends the 8-byte little-endian word `lo + 2^32 * hi` (`ARG0 = [lo, hi, 0, 0, 0]`) to `B2StreamInv ... bs`
across ALL alignments (leaf fast path `biw = 0, widx < 16`; `biw = 0, widx = 16` flush; `biw = 4` fast path;
and general unaligned 8-byte fallback)! -/
theorem exec_subB2PushU32Word {pc flushPc pushBytePc zeroPc feed8Pc feed5Pc retPc sp domId lo hi : Nat}
    {bs : List UInt8}
    (hret : retPc < Goldilocks.order) (hpcOrd : pc + 223 < Goldilocks.order)
    (hpbOrd : pushBytePc + 104 < Goldilocks.order) (hflushOrd : flushPc + 111 < Goldilocks.order)
    (hzOrd : zeroPc < Goldilocks.order) (hf8Ord : feed8Pc + 100 < Goldilocks.order)
    (hf5Ord : feed5Pc < Goldilocks.order)
    (hspLo : Ram.CALL_STACK_BASE ≤ sp) (hspHi : sp + 5 < Ram.CALL_STACK_BASE + 32)
    (hlo : lo < 2 ^ 32) (hhi : hi < 2 ^ 32) (hLen : bs.length + 8 < 2 ^ 32)
    (hcode : CodeAt prog pc (emitSubB2PushU32Word pc flushPc pushBytePc))
    (hPB : CodeAt prog pushBytePc (emitSubB2PushByte pushBytePc flushPc))
    (hFlush : CodeAt prog flushPc (emitSubB2FlushBlock flushPc feed8Pc zeroPc))
    (hZero : CodeAt prog zeroPc emitSubB2ZeroBlk)
    (hFeed8 : CodeAt prog feed8Pc (emitSubB2Feed8Pairs feed5Pc))
    (hFeed5 : CodeAt prog feed5Pc emitSubB2Feed5Pairs) :
    ExecLeadsP prog pubIo memSize tape pc retPc
      (fun st => st.r3 = Goldilocks.ofNat retPc ∧
        st.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        st.mem Ram.ARG0 = ⟨Goldilocks.ofNat lo, Goldilocks.ofNat hi, Goldilocks.zero, Goldilocks.zero, Goldilocks.zero⟩ ∧
        8 * ((st.mem Ram.B2_NEXT_H).c0.toNat + 208) + 8 < Goldilocks.order ∧
        B2StreamInv tape st.mem domId bs)
      (fun st0 st1 =>
        st1.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        (st1.mem Ram.B2_NEXT_H).c0.toNat ≤ (st0.mem Ram.B2_NEXT_H).c0.toNat + 208 ∧
        B2StreamInv tape st1.mem domId (bs ++ Wire.encU64 (lo + 2 ^ 32 * hi)) ∧
        MemAgreeOn (fun a => ¬ B2PushWordFootprint sp a) st0.mem st1.mem) := by
  intro fuel st0 hpc ⟨hr3, hSP, hArg0, hhOrd, hInv⟩ hrun0
  have hlen := emitSubB2PushU32Word_length pc flushPc pushBytePc
  unfold emitSubB2PushU32Word at hcode hlen; dsimp only at hcode hlen
  have hSR : (emitSetReg 1 0).length = 2 := by simp [emitSetReg]
  have ⟨p20, hcDone, l20⟩ := codeAt_peel_r hcode hlen (nx := 213) (ny := 10) emitPopRaAndRet_len
  have ⟨p19, hcUnal1, l19⟩ := codeAt_peel_r p20 l20 (nx := 167) (ny := 46) (emitPuwUnalignedLimb_length 1 pushBytePc)
  have ⟨p18, hcUnal0, l18⟩ := codeAt_peel_r p19 l19 (nx := 121) (ny := 46) (emitPuwUnalignedLimb_length 0 pushBytePc)
  have ⟨p17, hcA7, l17⟩ := codeAt_peel_r p18 l18 (nx := 102) (ny := 19) rfl
  have ⟨p16, hcA6, l16⟩ := codeAt_peel_r p17 l17 (nx := 100) (ny := 2) hSR
  have ⟨p15, hcA5, l15⟩ := codeAt_peel_r p16 l16 (nx := 96) (ny := 4) rfl
  have ⟨p14, hcA4, l14⟩ := codeAt_peel_r p15 l15 (nx := 91) (ny := 5) rfl
  have ⟨p13, hcA3, l13⟩ := codeAt_peel_r p14 l14 (nx := 90) (ny := 1) rfl
  have ⟨p12, hcA2, l12⟩ := codeAt_peel_r p13 l13 (nx := 88) (ny := 2) hSR
  have ⟨p11, hcA1, l11⟩ := codeAt_peel_r p12 l12 (nx := 67) (ny := 21) rfl
  have ⟨p10, hcA0, l10⟩ := codeAt_peel_r p11 l11 (nx := 65) (ny := 2) hSR
  have ⟨p9, hcFlSt, l9⟩ := codeAt_peel_r p10 l10 (nx := 55) (ny := 10) rfl
  have ⟨p8, hcFlSR, l8⟩ := codeAt_peel_r p9 l9 (nx := 53) (ny := 2) hSR
  have ⟨p7, hcFlCall, l7⟩ := codeAt_peel_r p8 l8 (nx := 49) (ny := 4) rfl
  have ⟨p6, hcBne0, l6⟩ := codeAt_peel_r p7 l7 (nx := 44) (ny := 5) rfl
  have ⟨p5, hcBeq4, l5⟩ := codeAt_peel_r p6 l6 (nx := 40) (ny := 4) rfl
  have ⟨p4, hcSl3, l4⟩ := codeAt_peel_r p5 l5 (nx := 37) (ny := 3) rfl
  have ⟨p3, hcSlSR, l3⟩ := codeAt_peel_r p4 l4 (nx := 35) (ny := 2) hSR
  have ⟨p2, hcPushRa, l2⟩ := codeAt_peel_r p3 l3 (nx := 21) (ny := 14) emitPushRa_len
  have ⟨hcF0, hcF19, _⟩ := codeAt_peel_r p2 l2 (nx := 2) (ny := 19) rfl
  clear hcode hlen p20 l20 p19 l19 p18 l18 p17 l17 p16 l16 p15 l15 p14 l14 p13 l13 p12 l12 p11 l11
    p10 l10 p9 l9 p8 l8 p7 l7 p6 l6 p5 l5 p4 l4 p3 l3 p2 l2 hSR
  set nf := b2NumFull bs.length
  set rem := bs.length - 128 * nf
  set widx := rem / 8
  set biw := rem % 8
  have hle128 : rem ≤ 128 := (b2NumFull_le_rem bs.length).2
  have hge0 : 128 * nf ≤ bs.length := (b2NumFull_le_rem bs.length).1
  have ⟨hcFH6, hcFB13⟩ := codeAt_split (show CodeAt prog (pc + 2)
      ([insLoadMem Ram.BLK_BYTE_IN_WORD, insBne 1 (pc + 21),
        insLoadMem Ram.BLK_WORD_IDX, insMovFromR0 2, insMoviNat 16, insBeq 2 (pc + 21)] ++
       [insMovToR0 2, insAddi 1, insExt5FromR0, insStoreMem Ram.BLK_WORD_IDX,
        insLoadMem Ram.BLK_TOTAL_BYTES, insAddi 8, insExt5FromR0, insStoreMem Ram.BLK_TOTAL_BYTES,
        insLoadMem Ram.ARG0, insMovToR0 2, insMovFromR0 1, insStoreMem Ram.BLK_W, insRet]) from hcF19) (n := 6)
  obtain ⟨f0, stA0, hf0, hs0, hpc0, hq0, hrunA0⟩ :=
    exec_emitSetReg_ne0 (dst := 1) (val := 0) (by decide) (by decide) hcF0 fuel st0 hpc trivial hrun0
  obtain ⟨f1, stA1, hf1, hs1, hpc1, ⟨_, hq1⟩, hrunA1⟩ := exec_loadMem (codeAt_head hcFH6) f0 stA0 hpc0 trivial hrunA0
  have hsA1 : stA1.r0 = Goldilocks.ofNat biw ∧ stA1.r1 = Goldilocks.ofNat 0 ∧
      stA1.r3 = Goldilocks.ofNat retPc ∧ stA1.mem = st0.mem := by
    rw [hq1, hq0]
    refine ⟨?_, by simp [VmState.setReg], by simp [VmState.setReg, hr3], rfl⟩
    simp only [VmState.setReg, zero_add_p (a := Ram.BLK_BYTE_IN_WORD) (by decide), hInv.2.2.2.2.2.2.1, GoldilocksExt5.embed]; rfl
  obtain ⟨f2, stA2, hf2, hs2, hrunA2, hbrBiw0⟩ :=
    exec_bne_split (rs := 1) (target := pc + 21) (by decide) (by clear * - hpcOrd; omega)
      (codeAt_head (codeAt_tail hcFH6)) hpc1 hrunA1
  have hSlowPath : ∀ (fS : Nat) (stS : VmState),
      fS < fuel → st0.step < stS.step → stS.pc = pc + 21 →
      stS.r3 = Goldilocks.ofNat retPc → stS.mem = st0.mem →
      (biw ≠ 0 ∨ widx = 16) →
      runMicroVmFuel prog pubIo memSize tape fS stS = some true →
      ∃ f' st', f' < fuel ∧ st0.step < st'.step ∧ st'.pc = retPc ∧
        st'.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        (st'.mem Ram.B2_NEXT_H).c0.toNat ≤ (st0.mem Ram.B2_NEXT_H).c0.toNat + 208 ∧
        B2StreamInv tape st'.mem domId (bs ++ Wire.encU64 (lo + 2 ^ 32 * hi)) ∧
        MemAgreeOn (fun a => ¬ B2PushWordFootprint sp a) st0.mem st'.mem ∧
        runMicroVmFuel prog pubIo memSize tape f' st' = some true := by
    intro fS stS hfS hsS hpcS hr3S hmS hSlowCond hrunS
    obtain ⟨fp0, stp0, hfp0, hsp0, hpcp0, hqp0, hrunp0⟩ :=
      exec_emitPushRa_at (pc := pc + 21) (sp := sp) (retPc := retPc)
        hspLo (by omega) hcPushRa fS stS hpcS ⟨hr3S, by rw [hmS, hSP]⟩ hrunS
    obtain ⟨fp1, stp1, hfp1, hsp1, hpcp1, hqp1, hrunp1⟩ :=
      exec_emitSetReg_ne0 (pc := pc + 35) (dst := 1) (val := 0) (by decide) (by decide) hcSlSR fp0 stp0 hpcp0 trivial hrunp0
    obtain ⟨fp2, stp2, hfp2, hsp2, hpcp2, ⟨_, hqp2⟩, hrunp2⟩ := exec_loadMem (codeAt_head hcSl3) fp1 stp1 hpcp1 trivial hrunp1
    obtain ⟨fp3, stp3, hfp3, hsp3, hpcp3, ⟨_, hqp3⟩, hrunp3⟩ := exec_storeMem (codeAt_head (codeAt_tail hcSl3)) fp2 stp2 hpcp2 trivial hrunp2
    obtain ⟨fp4, stp4, hfp4, hsp4, hpcp4, ⟨_, hqp4⟩, hrunp4⟩ := exec_loadMem (codeAt_head (codeAt_tail (codeAt_tail hcSl3))) fp3 stp3 hpcp3 trivial hrunp3
    have hStP4 : stp4.r0 = Goldilocks.ofNat biw ∧ stp4.r1 = Goldilocks.ofNat 0 ∧
        stp4.mem = memWrite (memWrite (memWrite st0.mem
          Ram.SP (GoldilocksExt5.embed (Goldilocks.ofNat (sp + 1))))
          sp (GoldilocksExt5.embed (Goldilocks.ofNat retPc)))
          StdRam.S13 ⟨Goldilocks.ofNat lo, Goldilocks.ofNat hi, Goldilocks.zero, Goldilocks.zero, Goldilocks.zero⟩ := by
      have hneArgSp : Ram.ARG0 ≠ sp := (callStack_ne hspLo (by omega) (by decide)).2
      have hneBiwSp : Ram.BLK_BYTE_IN_WORD ≠ sp := (callStack_ne hspLo (by omega) (by decide)).2
      rw [hqp4, hqp3, hqp2, hqp1, hqp0]
      refine ⟨?_, by simp [VmState.setReg], ?_⟩
      · simp only [VmState.setReg, hmS, zero_add_p (a := StdRam.S13) (by decide),
          zero_add_p (a := Ram.BLK_BYTE_IN_WORD) (by decide),
          memWrite_ne (show Ram.BLK_BYTE_IN_WORD ≠ StdRam.S13 by decide),
          memWrite_ne hneBiwSp, memWrite_ne (show Ram.BLK_BYTE_IN_WORD ≠ Ram.SP by decide),
          hInv.2.2.2.2.2.2.1, GoldilocksExt5.embed]; rfl
      · simp [VmState.setReg, hmS, zero_add_p (a := Ram.ARG0) (by decide),
          zero_add_p (a := StdRam.S13) (by decide), memWrite_ne hneArgSp,
          memWrite_ne (show Ram.ARG0 ≠ Ram.SP by decide), hArg0]
    have hInv4 : B2StreamInv tape stp4.mem domId bs :=
      b2StreamInv_congr_mem (fun a ha => by
        rw [hStP4.2.2, memWrite_ne (fun h => not_b2StreamFootprint_of_eq (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))) ha),
            memWrite_ne (fun h => b2Stream_not_b2Push_sp hspLo (by omega) a h ha),
            memWrite_ne (fun h => not_b2StreamFootprint_of_eq (Or.inr (Or.inl h)) ha)]) hInv
    have hAtDone : ∃ fD stD, fD < fp4 ∧ stp4.step < stD.step ∧ stD.pc = pc + 213 ∧
        stD.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat (sp + 1)) ∧
        stD.mem sp = GoldilocksExt5.embed (Goldilocks.ofNat retPc) ∧
        (stD.mem Ram.B2_NEXT_H).c0.toNat ≤ (st0.mem Ram.B2_NEXT_H).c0.toNat + 208 ∧
        B2StreamInv tape stD.mem domId (bs ++ Wire.encU64 (lo + 2 ^ 32 * hi)) ∧
        MemAgreeOn (fun a => ¬ B2PushWordFootprint sp a) st0.mem stD.mem ∧
        runMicroVmFuel prog pubIo memSize tape fD stD = some true := by
      have hFr4 : MemAgreeOn (fun a => ¬ B2PushWordFootprint sp a) st0.mem stp4.mem := fun a ha => by
        rw [hStP4.2.2, memWrite_ne (fun h => ha (Or.inr (Or.inr h))),
            memWrite_ne (fun h => ha (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))))),
            memWrite_ne (fun h => ha (Or.inl (Or.inr (Or.inr (Or.inl h)))))]
      have hSP4 : stp4.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat (sp + 1)) := by
        rw [hStP4.2.2, memWrite_ne (by decide), memWrite_ne (callStack_ne hspLo (by omega) (by decide)).2, memWrite_same]
      have hSp4 : stp4.mem sp = GoldilocksExt5.embed (Goldilocks.ofNat retPc) := by
        rw [hStP4.2.2, memWrite_ne (callStack_ne hspLo (by omega) (by decide)).1, memWrite_same]
      have hB4 : (stp4.mem Ram.B2_NEXT_H).c0.toNat = (st0.mem Ram.B2_NEXT_H).c0.toNat := by
        rw [hStP4.2.2, memWrite_ne (by decide), memWrite_ne (callStack_ne hspLo (by omega) (by decide)).2, memWrite_ne (by decide)]
      have hspnf : ¬ (B2StreamFootprint sp ∨ sp = Ram.SP ∨ (sp + 1 ≤ sp ∧ sp < Ram.CALL_STACK_BASE + 32)) := by
        intro h; rcases h with h | h | ⟨h1, _⟩
        · exact b2Stream_not_b2Push_sp hspLo (by omega) sp rfl h
        · exact (callStack_ne hspLo (by omega) (by decide)).1 h
        · omega
      obtain ⟨fq0, stq0, hfq0, hsq0, hrunq0, hbr4⟩ :=
        exec_emitBeqImm_split (pc := pc + 40) (val := 4) (target := pc + 65) (by clear * - hpcOrd; omega) hcBeq4 hpcp4 hrunp4
      rcases hbr4 with ⟨h4eq, hstq0⟩ | ⟨h4ne, hstq0⟩
      · -- `biw = 4`: call `exec_puw_align4_pre` then `exec_puw_align4_post`!
        rw [hStP4.1] at h4eq
        have hbiw4 : biw = 4 := gl_ofNat_inj_of_lt (by rw [gl_order_val]; omega) (by rw [gl_order_val]; decide) h4eq
        have hmq0 : stq0.mem = stp4.mem := by rw [hstq0]
        obtain ⟨fA, stA, hfA, hsA, hpcA, hSPA, hS13A, hB2NA, hFrA,
            ⟨nf1, widx1, hw1Lt, hbs1Eq, hnf1Next, hATot, hAIsF, hADom, hAWidx, hAWlt, hAWge⟩, hrunA⟩ :=
          exec_puw_align4_pre (pc := pc) (flushPc := flushPc) (zeroPc := zeroPc) (feed8Pc := feed8Pc) (feed5Pc := feed5Pc)
            (sp := sp) (domId := domId) (lo := lo) (hi := hi) (bs := bs) hlo hLen hpcOrd hflushOrd
            hzOrd hf8Ord hf5Ord hspLo (by omega) hbiw4 hcA0 hcA1 hcA2 hcA3 hcA4 hcA5 hFlush hZero hFeed8 hFeed5
            (by rw [hstq0]) (by rw [hmq0, hSP4]) (by rw [hmq0, hStP4.2.2, memWrite_same])
            (by rw [hmq0, hB4]; clear * - hhOrd; omega) (by rw [hmq0]; exact hInv4) hrunq0
        obtain ⟨fB, stB, hfB, hsB, hpcB, hSPB, hB2NB, hInvB, hFrB, hrunB⟩ :=
          exec_puw_align4_post (pc := pc) (sp := sp) (domId := domId) (lo := lo) (hi := hi)
            (nf1 := nf1) (widx1 := widx1) (bs1 := bs ++ Wire.encU32 lo)
            hInv.1 hhi (by simp [Wire.encU32, Wire.encLE]; omega) hpcOrd hw1Lt hbs1Eq hnf1Next hcA6 hcA7
            hpcA hSPA (by rw [hS13A, hmq0, hStP4.2.2, memWrite_same])
            hATot hAIsF hADom hAWidx hAWlt hAWge hrunA
        exact ⟨fB, stB, by clear * - hfq0 hfA hfB; omega, by clear * - hsq0 hsA hsB; omega, hpcB, hSPB,
          by rw [hFrB sp (fun h => hspnf (Or.inl h)), hFrA sp hspnf, hmq0, hSp4],
          by rw [hB2NB]; rw [hmq0, hB4] at hB2NA; omega,
          by rw [encU64_of_lo_hi hlo, ← List.append_assoc]; exact hInvB,
          fun a ha => by
            have hneA : ¬ (B2StreamFootprint a ∨ a = Ram.SP ∨ (sp + 1 ≤ a ∧ a < Ram.CALL_STACK_BASE + 32)) := by
              intro h; rcases h with h | h | ⟨h1, h2⟩
              · exact ha (Or.inl (Or.inl h))
              · exact ha (Or.inl (Or.inr (Or.inr (Or.inl h))))
              · exact ha (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, h2⟩)))))
            rw [hFrB a (fun h => hneA (Or.inl h)), hFrA a hneA, hmq0, hFr4 a ha], hrunB⟩
      · -- `biw ≠ 4`: check `biw == 0` (fall-through -> flush `biw = 0, widx = 16`) vs `biw != 0` (jump -> `pc + 121` unaligned)!
        obtain ⟨fq1, stq1, hfq1, hsq1, hrunq1, hbr0⟩ :=
          exec_emitBneImmSkip_split (pc := pc + 44) (val := 0) (target := pc + 121)
            (by clear * - hpcOrd; omega) (by clear * - hpcOrd; omega) hcBne0 (by rw [hstq0]) hrunq0
        rcases hbr0 with ⟨heq0, hstq1⟩ | ⟨hne0, hstq1⟩
        · -- `biw = 0` and `widx = 16`: call `exec_puw_flush_biw0`!
          rw [hstq0, hStP4.1] at heq0
          have hbiw0 : biw = 0 := gl_ofNat_inj_of_lt (by rw [gl_order_val]; omega) (by rw [gl_order_val]; decide) heq0
          have hw16 : widx = 16 := by rcases hSlowCond with h | h; exact absurd hbiw0 h; exact h
          have hrem128 : bs.length - 128 * b2NumFull bs.length = 128 := by
            change rem = 128; clear * - hbiw0 hw16; dsimp only [widx, biw] at *; omega
          have hmq1 : stq1.mem = stp4.mem := by rw [hstq1, hstq0]
          obtain ⟨fm10, stm10, hfm10, hsm10, hpcm10, hSPm, hBm, hInvM, hFrm, hrunm10⟩ :=
            exec_puw_flush_biw0 (pc := pc) (flushPc := flushPc) (zeroPc := zeroPc) (feed8Pc := feed8Pc) (feed5Pc := feed5Pc)
              (sp := sp) (domId := domId) (lo := lo) (hi := hi) (bs := bs)
              hlo hhi hLen hpcOrd hflushOrd hzOrd hf8Ord hf5Ord hspLo (by omega) hrem128
              hcFlCall hcFlSR hcFlSt hFlush hZero hFeed8 hFeed5
              (by rw [hstq1]) (by rw [hstq1, hstq0, hStP4.2.1]) (by rw [hmq1, hSP4])
              (by rw [hmq1, hStP4.2.2, memWrite_same]) (by rw [hmq1, hB4]; clear * - hhOrd; omega)
              (by rw [hmq1]; exact hInv4) hrunq1
          refine ⟨fm10, stm10, by clear * - hfq0 hfq1 hfm10; omega, by clear * - hsq0 hsq1 hsm10; omega,
            hpcm10, hSPm, by rw [hFrm sp hspnf, hmq1, hSp4],
            by rw [hmq1, hB4] at hBm; omega, hInvM,
            fun a ha => by
              have hneA : ¬ (B2StreamFootprint a ∨ a = Ram.SP ∨ (sp + 1 ≤ a ∧ a < Ram.CALL_STACK_BASE + 32)) := by
                intro h; rcases h with h | h | ⟨h1, h2⟩
                · exact ha (Or.inl (Or.inl h))
                · exact ha (Or.inl (Or.inr (Or.inr (Or.inl h))))
                · exact ha (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, h2⟩)))))
              rw [hFrm a hneA, hmq1, hFr4 a ha], hrunm10⟩
        · -- Unaligned (`biw ∉ {0, 4}`): call `exec_emitPuwUnalignedLimb` twice (`lo`, then `hi`)!
          have hmq1 : stq1.mem = stp4.mem := by rw [hstq1, hstq0]
          obtain ⟨fu0, stu0, hfu0, hsu0, hpcu0, ⟨hSPu0, hBu0, hInvu0, hFru0⟩, hrunu0⟩ :=
            exec_emitPuwUnalignedLimb (pc := pc + 121) (pushBytePc := pushBytePc) (flushPc := flushPc)
              (zeroPc := zeroPc) (feed8Pc := feed8Pc) (feed5Pc := feed5Pc) (sp := sp + 1) (domId := domId)
              (limb := 0) (v := lo) (bs := bs) (by decide) hlo (by clear * - hpcOrd; omega) hpbOrd hflushOrd
              hzOrd hf8Ord hf5Ord (by omega) (by omega) (by omega) hcUnal0 hPB hFlush hZero hFeed8 hFeed5
              fq1 stq1 (by rw [hstq1])
              ⟨by rw [hmq1, hSP4], by rw [hmq1, hStP4.2.2, memWrite_same]; rfl,
               by rw [hmq1, hB4]; clear * - hhOrd; omega, by rw [hmq1]; exact hInv4⟩ hrunq1
          have hS13nf : ¬ (B2PushByteFootprint (sp + 1) StdRam.S13 ∨ StdRam.S13 = StdRam.S12) := by
            intro h; rcases h with h | h
            · rcases h with h | h | h | ⟨_, h2⟩ | h
              · exact not_b2StreamFootprint_of_eq (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))) h
              · exact absurd h (by decide)
              · exact absurd h (by decide)
              · unfold StdRam.S13 Ram.CALL_STACK_BASE at h2; omega
              · exact absurd h (by decide)
            · exact absurd h (by decide)
          have hSpnf : ¬ (B2PushByteFootprint (sp + 1) sp ∨ sp = StdRam.S12) := by
            intro h; rcases h with h | h
            · rcases h with h | h | h | ⟨h1, _⟩ | h
              · exact b2Stream_not_b2Push_sp hspLo (by omega) sp rfl h
              · exact (callStack_ne hspLo (by omega) (by decide)).1 h
              · exact (callStack_ne hspLo (by omega) (by decide)).1 h
              · omega
              · exact (callStack_ne hspLo (by omega) (by decide)).1 h
            · exact (callStack_ne hspLo (by omega) (by decide)).1 h
          obtain ⟨fu1, stu1, hfu1, hsu1, hpcu1, ⟨hSPu1, hBu1, hInvu1, hFru1⟩, hrunu1⟩ :=
            exec_emitPuwUnalignedLimb (pc := pc + 167) (pushBytePc := pushBytePc) (flushPc := flushPc)
              (zeroPc := zeroPc) (feed8Pc := feed8Pc) (feed5Pc := feed5Pc) (sp := sp + 1) (domId := domId)
              (limb := 1) (v := hi) (bs := bs ++ Wire.encU32 lo) (by decide) hhi (by clear * - hpcOrd; omega) hpbOrd hflushOrd
              hzOrd hf8Ord hf5Ord (by omega) (by omega) (by simp [Wire.encU32, Wire.encLE]; omega) hcUnal1 hPB hFlush hZero hFeed8 hFeed5
              fu0 stu0 hpcu0
              ⟨hSPu0, by rw [hFru0 _ hS13nf, hmq1, hStP4.2.2, memWrite_same]; rfl,
               by rw [hmq1, hB4] at hBu0; clear * - hhOrd hBu0; omega, hInvu0⟩ hrunu0
          refine ⟨fu1, stu1, by clear * - hfq0 hfq1 hfu0 hfu1; omega, by clear * - hsq0 hsq1 hsu0 hsu1; omega,
            by clear * - hpcu1; omega, hSPu1,
            by rw [hFru1 _ hSpnf, hFru0 _ hSpnf, hmq1, hSp4],
            by rw [hmq1, hB4] at hBu0; omega,
            by rw [encU64_of_lo_hi hlo, ← List.append_assoc]; exact hInvu1,
            fun a ha => by
              have hne1 : ¬ (B2PushByteFootprint (sp + 1) a ∨ a = StdRam.S12) := by
                intro h; rcases h with h | h
                · exact ha (Or.inl (b2PushByteFootprint_mono (by omega) h))
                · exact ha (Or.inr (Or.inl h))
              rw [hFru1 a hne1, hFru0 a hne1, hmq1, hFr4 a ha], hrunu1⟩
    obtain ⟨fD, stD, hfD, hsD, hpcD, hSPD, hSpD, hBD, hInvD, hFrD, hrunD⟩ := hAtDone
    obtain ⟨fE, stE, hfE, hsE, hpcE, hqE, hrunE⟩ :=
      exec_emitPopRaAndRet_at (pc := pc + 213) (sp := sp) (retPc := retPc)
        hspLo (by omega) hret hcDone fD stD hpcD ⟨hSPD, by rw [hSpD]; rfl⟩ hrunD
    have hmE : stE.mem = memWrite stD.mem Ram.SP (GoldilocksExt5.embed (Goldilocks.ofNat sp)) := by rw [hqE]
    refine ⟨fE, stE,
      by clear * - hfS hfp0 hfp1 hfp2 hfp3 hfp4 hfD hfE; omega,
      by clear * - hsS hsp0 hsp1 hsp2 hsp3 hsp4 hsD hsE; omega,
      hpcE, by rw [hmE, memWrite_same],
      by rw [hmE, memWrite_ne (by decide)]; exact hBD,
      b2StreamInv_congr_mem (fun a ha => by rw [hmE, memWrite_ne (fun h => not_b2StreamFootprint_of_eq (Or.inr (Or.inl h)) ha)]) hInvD,
      fun a ha => by rw [hmE, memWrite_ne (fun h => ha (Or.inl (Or.inr (Or.inr (Or.inl h))))), hFrD a ha], hrunE⟩
  rcases hbrBiw0 with ⟨hne0, hst2⟩ | ⟨heq0, hst2⟩
  · -- `biw ≠ 0` -> jump to `slowPc`!
    simp only [VmState.getReg, hsA1.1, hsA1.2.1] at hne0
    have hbiwNe0 : biw ≠ 0 := fun h => hne0 (by rw [h])
    obtain ⟨f', st', hf', hs', hpc', hSP', hB', hInv', hFr', hrun'⟩ :=
      hSlowPath f2 stA2 (by clear * - hf0 hf1 hf2; omega) (by clear * - hs0 hs1 hs2; omega)
        (by rw [hst2]) (by rw [hst2, hsA1.2.2.1]) (by rw [hst2, hsA1.2.2.2]) (Or.inl hbiwNe0) hrunA2
    exact ⟨f', st', hf', hs', hpc', ⟨hSP', hB', hInv', hFr'⟩, hrun'⟩
  · -- `biw = 0`: check `widx == 16` (slow) vs `widx < 16` (leaf fast path)!
    simp only [VmState.getReg, hsA1.1, hsA1.2.1] at heq0
    have hbiw0 : biw = 0 := gl_ofNat_inj_of_lt (by rw [gl_order_val]; omega) (by rw [gl_order_val]; decide) heq0
    obtain ⟨f3, stA3, hf3, hs3, hpc3, ⟨_, hq3⟩, hrunA3⟩ := exec_loadMem (codeAt_head (codeAt_tail (codeAt_tail hcFH6))) f2 stA2 (by rw [hst2]) trivial hrunA2
    obtain ⟨f4, stA4, hf4, hs4, hpc4, hq4, hrunA4⟩ := exec_movFromR0 2 (by decide) (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hcFH6)))) f3 stA3 hpc3 trivial hrunA3
    obtain ⟨f5, stA5, hf5, hs5, hpc5, hq5, hrunA5⟩ := exec_moviNat 16 (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hcFH6))))) f4 stA4 hpc4 trivial hrunA4
    have hsA5 : stA5.r0 = Goldilocks.ofNat 16 ∧ stA5.r1 = Goldilocks.ofNat 0 ∧
        stA5.r2 = Goldilocks.ofNat widx ∧ stA5.r3 = Goldilocks.ofNat retPc ∧ stA5.mem = st0.mem := by
      rw [hq5, hq4, hq3, hst2]
      refine ⟨rfl, by simp [VmState.setReg, hsA1.2.1], ?_, by simp [VmState.setReg, hsA1.2.2.1], by simp [VmState.setReg, hsA1.2.2.2]⟩
      simp only [VmState.setReg, hsA1.2.1, hsA1.2.2.2, zero_add_p (a := Ram.BLK_WORD_IDX) (by decide), hInv.2.2.2.2.2.1, GoldilocksExt5.embed]; rfl
    obtain ⟨f6, stA6, hf6, hs6, hrunA6, hbrW16⟩ :=
      exec_beq_split (rs := 2) (target := pc + 21) (by decide) (by clear * - hpcOrd; omega)
        (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hcFH6)))))) hpc5 hrunA5
    rcases hbrW16 with ⟨hwEq, hst6⟩ | ⟨hwNe, hst6⟩
    · simp only [VmState.getReg, hsA5.1, hsA5.2.2.1] at hwEq
      have hw16 : widx = 16 := (gl_ofNat_inj_of_lt (by rw [gl_order_val]; decide) (by rw [gl_order_val]; omega) hwEq).symm
      obtain ⟨f', st', hf', hs', hpc', hSP', hB', hInv', hFr', hrun'⟩ :=
        hSlowPath f6 stA6 (by clear * - hf0 hf1 hf2 hf3 hf4 hf5 hf6; omega)
          (by clear * - hs0 hs1 hs2 hs3 hs4 hs5 hs6; omega) (by rw [hst6])
          (by rw [hst6, hsA5.2.2.2.1]) (by rw [hst6, hsA5.2.2.2.2]) (Or.inr hw16) hrunA6
      exact ⟨f', st', hf', hs', hpc', ⟨hSP', hB', hInv', hFr'⟩, hrun'⟩
    · -- Leaf fast path (`biw = 0, widx < 16`, `hcFB13`, 13 instrs):
      simp only [VmState.getReg, hsA5.1, hsA5.2.2.1] at hwNe
      have hwLt : widx < 16 := by
        by_contra hge
        have : widx = 16 := by omega
        exact hwNe (by rw [this])
      have ⟨hcF8, hcF5⟩ := codeAt_split (show CodeAt prog (pc + 2 + 6)
          ([insMovToR0 2, insAddi 1, insExt5FromR0, insStoreMem Ram.BLK_WORD_IDX,
            insLoadMem Ram.BLK_TOTAL_BYTES, insAddi 8, insExt5FromR0, insStoreMem Ram.BLK_TOTAL_BYTES] ++
           [insLoadMem Ram.ARG0, insMovToR0 2, insMovFromR0 1, insStoreMem Ram.BLK_W, insRet]) from hcFB13) (n := 8)
      obtain ⟨fb1, stb1, hfb1, hsb1, hpcb1, hqb1, hrunb1⟩ := exec_movToR0 2 (by decide) (codeAt_head hcF8) f6 stA6 (by rw [hst6]) trivial hrunA6
      obtain ⟨fb2, stb2, hfb2, hsb2, hpcb2, hqb2, hrunb2⟩ := exec_addi 1 (codeAt_head (codeAt_tail hcF8)) fb1 stb1 hpcb1 trivial hrunb1
      obtain ⟨fb3, stb3, hfb3, hsb3, hpcb3, hqb3, hrunb3⟩ := exec_ext5FromR0 (codeAt_head (codeAt_tail (codeAt_tail hcF8))) fb2 stb2 hpcb2 trivial hrunb2
      obtain ⟨fb4, stb4, hfb4, hsb4, hpcb4, ⟨_, hqb4⟩, hrunb4⟩ := exec_storeMem (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hcF8)))) fb3 stb3 hpcb3 trivial hrunb3
      have hcF4b := codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hcF8)))
      obtain ⟨fb5, stb5, hfb5, hsb5, hpcb5, ⟨_, hqb5⟩, hrunb5⟩ := exec_loadMem (codeAt_head hcF4b) fb4 stb4 hpcb4 trivial hrunb4
      obtain ⟨fb6, stb6, hfb6, hsb6, hpcb6, hqb6, hrunb6⟩ := exec_addi 8 (codeAt_head (codeAt_tail hcF4b)) fb5 stb5 hpcb5 trivial hrunb5
      obtain ⟨fb7, stb7, hfb7, hsb7, hpcb7, hqb7, hrunb7⟩ := exec_ext5FromR0 (codeAt_head (codeAt_tail (codeAt_tail hcF4b))) fb6 stb6 hpcb6 trivial hrunb6
      obtain ⟨fb8, stb8, hfb8, hsb8, hpcb8, ⟨_, hqb8⟩, hrunb8⟩ := exec_storeMem (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hcF4b)))) fb7 stb7 hpcb7 trivial hrunb7
      have hStB8 : stb8.r1 = Goldilocks.ofNat 0 ∧ stb8.r2 = Goldilocks.ofNat widx ∧
          stb8.r3 = Goldilocks.ofNat retPc ∧
          stb8.mem = memWrite (memWrite st0.mem
            Ram.BLK_WORD_IDX (GoldilocksExt5.embed (Goldilocks.ofNat (widx + 1))))
            Ram.BLK_TOTAL_BYTES (GoldilocksExt5.embed (Goldilocks.ofNat (bs.length + 8))) := by
        have hStB4 : stb4.r1 = Goldilocks.ofNat 0 ∧ stb4.r2 = Goldilocks.ofNat widx ∧
            stb4.r3 = Goldilocks.ofNat retPc ∧
            stb4.mem = memWrite st0.mem Ram.BLK_WORD_IDX (GoldilocksExt5.embed (Goldilocks.ofNat (widx + 1))) := by
          rw [hqb4, hqb3, hqb2, hqb1, hst6]
          simp only [VmState.getReg, hsA5.2.1, hsA5.2.2.1, hsA5.2.2.2.1, hsA5.2.2.2.2,
            zero_add_p (a := Ram.BLK_WORD_IDX) (by decide)]
          simp [gl_add_ofNat_eq]
        rw [hqb8, hqb7, hqb6, hqb5]
        simp only [hStB4.1, hStB4.2.1, hStB4.2.2.1, hStB4.2.2.2, zero_add_p (a := Ram.BLK_TOTAL_BYTES) (by decide),
          memWrite_ne (show Ram.BLK_TOTAL_BYTES ≠ Ram.BLK_WORD_IDX by decide), hInv.2.2.1]
        simp [GoldilocksExt5.embed, gl_add_ofNat_eq]
      obtain ⟨fb9, stb9, hfb9, hsb9, hpcb9, ⟨_, hqb9⟩, hrunb9⟩ := exec_loadMem (codeAt_head hcF5) fb8 stb8 (by clear * - hpcb8; omega) trivial hrunb8
      obtain ⟨fb10, stb10, hfb10, hsb10, hpcb10, hqb10, hrunb10⟩ := exec_movToR0 2 (by decide) (codeAt_head (codeAt_tail hcF5)) fb9 stb9 hpcb9 trivial hrunb9
      obtain ⟨fb11, stb11, hfb11, hsb11, hpcb11, hqb11, hrunb11⟩ := exec_movFromR0 1 (by decide) (codeAt_head (codeAt_tail (codeAt_tail hcF5))) fb10 stb10 hpcb10 trivial hrunb10
      obtain ⟨fb12, stb12, hfb12, hsb12, hpcb12, ⟨_, hqb12⟩, hrunb12⟩ := exec_storeMem (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hcF5)))) fb11 stb11 hpcb11 trivial hrunb11
      have hWAddr : ((Goldilocks.ofNat widx).add (Goldilocks.ofNat Ram.BLK_W)).toNat = Ram.BLK_W + widx := by
        rw [gl_add_ofNat_eq, gl_toNat_ofNat_of_lt (by rw [gl_order_val]; unfold Ram.BLK_W; omega), Nat.add_comm]
      have hStB12 : stb12.r3 = Goldilocks.ofNat retPc ∧
          stb12.mem = memWrite stb8.mem (Ram.BLK_W + widx)
            ⟨Goldilocks.ofNat lo, Goldilocks.ofNat hi, Goldilocks.zero, Goldilocks.zero, Goldilocks.zero⟩ := by
        rw [hqb12, hqb11, hqb10, hqb9]
        simp [VmState.setReg, VmState.getReg, hStB8.1, hStB8.2.1, hStB8.2.2.1, hStB8.2.2.2,
          zero_add_p (a := Ram.ARG0) (by decide), hWAddr,
          memWrite_ne (show Ram.ARG0 ≠ Ram.BLK_TOTAL_BYTES by decide),
          memWrite_ne (show Ram.ARG0 ≠ Ram.BLK_WORD_IDX by decide), hArg0]
      obtain ⟨fb13, stb13, hfb13, hsb13, hpcb13, hqb13, hrunb13⟩ :=
        exec_ret hret (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hcF5)))))
          fb12 stb12 hpcb12 hStB12.1 hrunb12
      have hmb13 : stb13.mem = stb12.mem := by rw [hqb13]
      refine ⟨fb13, stb13,
        by clear * - hf0 hf1 hf2 hf3 hf4 hf5 hf6 hfb1 hfb2 hfb3 hfb4 hfb5 hfb6 hfb7 hfb8 hfb9 hfb10 hfb11 hfb12 hfb13; omega,
        by clear * - hs0 hs1 hs2 hs3 hs4 hs5 hs6 hsb1 hsb2 hsb3 hsb4 hsb5 hsb6 hsb7 hsb8 hsb9 hsb10 hsb11 hsb12 hsb13; omega,
        hpcb13, ⟨
        by rw [hmb13, hStB12.2, memWrite_ne (by unfold Ram.BLK_W Ram.SP; omega), hStB8.2.2.2, memWrite_ne (by decide), memWrite_ne (by decide), hSP],
        by rw [hmb13, hStB12.2, memWrite_ne (by unfold Ram.BLK_W Ram.B2_NEXT_H; omega), hStB8.2.2.2, memWrite_ne (by decide), memWrite_ne (by decide)]; omega,
        ?_, ?_⟩, hrunb13⟩
      · exact b2StreamInv_append_u64_biw0 hlo hhi hLen hInv hbiw0 hwLt
          (by rw [hmb13, hStB12.2, memWrite_ne (by unfold Ram.BLK_W Ram.BLK_TOTAL_BYTES; omega), hStB8.2.2.2, memWrite_same])
          (by rw [hmb13, hStB12.2, memWrite_ne (by unfold Ram.BLK_W Ram.BLK_IS_FIRST; omega), hStB8.2.2.2, memWrite_ne (by decide), memWrite_ne (by decide)])
          (by rw [hmb13, hStB12.2, memWrite_ne (by unfold Ram.BLK_W Ram.BLK_DOM_OR_HPREV; omega), hStB8.2.2.2, memWrite_ne (by decide), memWrite_ne (by decide)])
          (by rw [hmb13, hStB12.2, memWrite_ne (by unfold Ram.BLK_W Ram.BLK_WORD_IDX; omega), hStB8.2.2.2, memWrite_ne (by decide), memWrite_same])
          (by rw [hmb13, hStB12.2, memWrite_ne (by unfold Ram.BLK_W Ram.BLK_BYTE_IN_WORD; omega), hStB8.2.2.2, memWrite_ne (by decide), memWrite_ne (by decide)])
          (by rw [hmb13, hStB12.2, memWrite_ne (by unfold Ram.BLK_W Ram.BLK_TMP; omega), hStB8.2.2.2, memWrite_ne (by decide), memWrite_ne (by decide)])
          (by rw [hmb13, hStB12.2, memWrite_ne (by unfold Ram.BLK_W Ram.BLK_BYTE_MUL; omega), hStB8.2.2.2, memWrite_ne (by decide), memWrite_ne (by decide)])
          (by rw [hmb13, hStB12.2, memWrite_ne (by unfold Ram.BLK_W Ram.BLK_CUR_LO; omega), hStB8.2.2.2, memWrite_ne (by decide), memWrite_ne (by decide)])
          (by rw [hmb13, hStB12.2, memWrite_ne (by unfold Ram.BLK_W Ram.BLK_CUR_HI; omega), hStB8.2.2.2, memWrite_ne (by decide), memWrite_ne (by decide)])
          (fun w hw => by
            change stb13.mem (Ram.BLK_W + w) = if w = widx then _ else st0.mem (Ram.BLK_W + w)
            rw [hmb13, hStB12.2]
            by_cases hweq : w = widx
            · subst hweq; simp only [↓reduceIte, memWrite_same]
            · simp only [hweq, ↓reduceIte]
              rw [memWrite_ne (by omega), hStB8.2.2.2,
                  memWrite_ne (by unfold Ram.BLK_W Ram.BLK_TOTAL_BYTES; omega),
                  memWrite_ne (by unfold Ram.BLK_W Ram.BLK_WORD_IDX; omega)])
      · intro a ha
        have h1 : ¬ B2StreamFootprint a := fun h => ha (Or.inl (Or.inl h))
        rw [hmb13, hStB12.2, memWrite_ne (fun h => h1 (by simp [B2StreamFootprint, h, hwLt])),
            hStB8.2.2.2, memWrite_ne (fun h => h1 (by simp [B2StreamFootprint, h])),
            memWrite_ne (fun h => h1 (by simp [B2StreamFootprint, h]))]

/-- **Certified `sub_b2_push_val` (`13` instrs, leaf tail-call into `sub_b2_push_u32_word`):**
Appends `Wire.encFelt a` (`8` LE bytes) for any `a : Goldilocks` in `ARG0`! -/
theorem exec_subB2PushVal {pc pushU32WordPc flushPc pushBytePc zeroPc feed8Pc feed5Pc retPc sp domId : Nat}
    {a : Goldilocks} {bs : List UInt8}
    (hret : retPc < Goldilocks.order) (hpuwOrd : pushU32WordPc + 223 < Goldilocks.order)
    (hpbOrd : pushBytePc + 104 < Goldilocks.order) (hflushOrd : flushPc + 111 < Goldilocks.order)
    (hzOrd : zeroPc < Goldilocks.order) (hf8Ord : feed8Pc + 100 < Goldilocks.order)
    (hf5Ord : feed5Pc < Goldilocks.order)
    (hspLo : Ram.CALL_STACK_BASE ≤ sp) (hspHi : sp + 5 < Ram.CALL_STACK_BASE + 32)
    (hLen : bs.length + 8 < 2 ^ 32)
    (hcode : CodeAt prog pc (emitSubB2PushVal pushU32WordPc))
    (hPUW : CodeAt prog pushU32WordPc (emitSubB2PushU32Word pushU32WordPc flushPc pushBytePc))
    (hPB : CodeAt prog pushBytePc (emitSubB2PushByte pushBytePc flushPc))
    (hFlush : CodeAt prog flushPc (emitSubB2FlushBlock flushPc feed8Pc zeroPc))
    (hZero : CodeAt prog zeroPc emitSubB2ZeroBlk)
    (hFeed8 : CodeAt prog feed8Pc (emitSubB2Feed8Pairs feed5Pc))
    (hFeed5 : CodeAt prog feed5Pc emitSubB2Feed5Pairs) :
    ExecLeadsP prog pubIo memSize tape pc retPc
      (fun st => st.r3 = Goldilocks.ofNat retPc ∧
        st.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        st.mem Ram.ARG0 = GoldilocksExt5.embed a ∧
        8 * ((st.mem Ram.B2_NEXT_H).c0.toNat + 208) + 8 < Goldilocks.order ∧
        B2StreamInv tape st.mem domId bs)
      (fun st0 st1 =>
        st1.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        (st1.mem Ram.B2_NEXT_H).c0.toNat ≤ (st0.mem Ram.B2_NEXT_H).c0.toNat + 208 ∧
        B2StreamInv tape st1.mem domId (bs ++ Wire.encFelt a) ∧
        MemAgreeOn (fun a => ¬ B2PushWordFootprint sp a) st0.mem st1.mem) := by
  intro fuel st0 hpc ⟨hr3, hSP, hArg0, hhOrd, hInv⟩ hrun0
  have hlen := emitSubB2PushVal_length pushU32WordPc
  unfold emitSubB2PushVal at hcode hlen
  have hSR : (emitSetReg 1 0).length = 2 := by simp [emitSetReg]
  have ⟨p3, hcStJ, l3⟩ := codeAt_peel_r hcode hlen (nx := 11) (ny := 2) rfl
  have ⟨p2, hcSR2, l2⟩ := codeAt_peel_r p3 l3 (nx := 9) (ny := 2) hSR
  have ⟨hcSR1, hcMid, _⟩ := codeAt_peel_r p2 l2 (nx := 2) (ny := 7) rfl
  clear hcode hlen p3 l3 p2 l2 hSR
  obtain ⟨f0, sta0, hf0, hs0, hpc0, hq0, hruna0⟩ :=
    exec_emitSetReg_ne0 (dst := 1) (val := 0) (by decide) (by decide) hcSR1 fuel st0 hpc trivial hrun0
  obtain ⟨f1, sta1, hf1, hs1, hpc1, ⟨_, hq1⟩, hruna1⟩ := exec_loadMem (codeAt_head hcMid) f0 sta0 hpc0 trivial hruna0
  obtain ⟨f2, sta2, hf2, hs2, hpc2, hq2, hruna2⟩ := exec_splitU64_u32 (codeAt_head (codeAt_tail hcMid)) f1 sta1 hpc1 trivial hruna1
  obtain ⟨f3, sta3, hf3, hs3, hpc3, hq3, hruna3⟩ := exec_movFromR0 2 (by decide) (codeAt_head (codeAt_tail (codeAt_tail hcMid))) f2 sta2 hpc2 trivial hruna2
  obtain ⟨f4, sta4, hf4, hs4, hpc4, hq4, hruna4⟩ := exec_movToR0 1 (by decide) (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hcMid)))) f3 sta3 hpc3 trivial hruna3
  have hcM3 := codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hcMid)))
  obtain ⟨f5, sta5, hf5, hs5, hpc5, hq5, hruna5⟩ := exec_ext5FromR0 (codeAt_head hcM3) f4 sta4 hpc4 trivial hruna4
  obtain ⟨f6, sta6, hf6, hs6, hpc6, hq6, hruna6⟩ := exec_movToR0 2 (by decide) (codeAt_head (codeAt_tail hcM3)) f5 sta5 hpc5 trivial hruna5
  obtain ⟨f7, sta7, hf7, hs7, hpc7, hq7, hruna7⟩ :=
    exec_ext5MulXAddR0 (codeAt_head (codeAt_tail (codeAt_tail hcM3))) f6 sta6 hpc6
      (by show sta6.e.c4 = Goldilocks.zero; rw [hq6, hq5]; rfl) hruna6
  obtain ⟨f8, sta8, hf8, hs8, hpc8, hq8, hruna8⟩ :=
    exec_emitSetReg_ne0 (pc := pc + 9) (dst := 1) (val := 0) (by decide) (by decide) hcSR2 f7 sta7 (by clear * - hpc7; omega) trivial hruna7
  obtain ⟨f9, sta9, hf9, hs9, hpc9, ⟨_, hq9⟩, hruna9⟩ := exec_storeMem (codeAt_head hcStJ) f8 sta8 hpc8 trivial hruna8
  obtain ⟨f10, sta10, hf10, hs10, hpc10, hq10, hruna10⟩ :=
    exec_jmp (pc := pc + 12) (target := pushU32WordPc) (by clear * - hpuwOrd; omega)
      (codeAt_head (codeAt_tail hcStJ)) f9 sta9 (by clear * - hpc9; omega) trivial hruna9
  have hStA10 : sta10.r3 = Goldilocks.ofNat retPc ∧
      sta10.mem = memWrite st0.mem Ram.ARG0
        ⟨Goldilocks.ofNat (a.toNat % 2 ^ 32), Goldilocks.ofNat (a.toNat / 2 ^ 32), Goldilocks.zero, Goldilocks.zero, Goldilocks.zero⟩ := by
    have hStA4 : sta4.r0 = Goldilocks.ofNat (a.toNat / 2 ^ 32) ∧ sta4.r2 = Goldilocks.ofNat (a.toNat % 2 ^ 32) ∧
        sta4.r3 = Goldilocks.ofNat retPc ∧ sta4.mem = st0.mem := by
      rw [hq4, hq3, hq2, hq1, hq0]
      simp [VmState.setReg, VmState.getReg, hr3, zero_add_p (a := Ram.ARG0) (by decide), hArg0, GoldilocksExt5.embed]
    rw [hq10, hq9, hq8, hq7, hq6, hq5]
    simp [VmState.setReg, VmState.getReg, hStA4.1, hStA4.2.1, hStA4.2.2.1, hStA4.2.2.2,
      zero_add_p (a := Ram.ARG0) (by decide), GoldilocksExt5.embed]
  have hlo : a.toNat % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hhi : a.toNat / 2 ^ 32 < 2 ^ 32 := by have := gl_toNat_lt_order a; rw [gl_order_val] at this; omega
  have hEqVal : a.toNat % 2 ^ 32 + 2 ^ 32 * (a.toNat / 2 ^ 32) = a.val.toNat := by
    change a.toNat % 2 ^ 32 + 2 ^ 32 * (a.toNat / 2 ^ 32) = a.toNat; omega
  have hInv10 : B2StreamInv tape sta10.mem domId bs :=
    b2StreamInv_congr_mem (fun x hx => by rw [hStA10.2, memWrite_ne (fun h => not_b2StreamFootprint_of_eq (Or.inl h) hx)]) hInv
  obtain ⟨f11, sta11, hf11, hs11, hpc11, ⟨hSP11, hB11, hInv11, hFr11⟩, hruna11⟩ :=
    exec_subB2PushU32Word (pc := pushU32WordPc) (flushPc := flushPc) (pushBytePc := pushBytePc)
      (zeroPc := zeroPc) (feed8Pc := feed8Pc) (feed5Pc := feed5Pc) (retPc := retPc) (sp := sp) (domId := domId)
      (lo := a.toNat % 2 ^ 32) (hi := a.toNat / 2 ^ 32) (bs := bs)
      hret hpuwOrd hpbOrd hflushOrd hzOrd hf8Ord hf5Ord hspLo hspHi hlo hhi hLen hPUW hPB hFlush hZero hFeed8 hFeed5
      f10 sta10 hpc10
      ⟨hStA10.1, by rw [hStA10.2, memWrite_ne (by decide), hSP], by rw [hStA10.2, memWrite_same],
       by rw [hStA10.2, memWrite_ne (by decide)]; exact hhOrd, hInv10⟩ hruna10
  refine ⟨f11, sta11,
    by clear * - hf0 hf1 hf2 hf3 hf4 hf5 hf6 hf7 hf8 hf9 hf10 hf11; omega,
    by clear * - hs0 hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8 hs9 hs10 hs11; omega,
    hpc11, ⟨hSP11,
    by rw [hStA10.2, memWrite_ne (by decide)] at hB11; exact hB11,
    by unfold Wire.encFelt; rw [← hEqVal]; exact hInv11,
    fun x hx => by rw [hFr11 x hx, hStA10.2, memWrite_ne (fun h => hx (Or.inl (Or.inr (Or.inl h))))]⟩, hruna11⟩

/-- **Certified `emitB2PushValImm` (`7` instrs):** appends `Wire.encU64 v` (`v < Goldilocks.order`) to `B2StreamInv`. -/
theorem exec_emitB2PushValImm {pc pushValPc pushU32WordPc flushPc pushBytePc zeroPc feed8Pc feed5Pc sp domId v : Nat}
    {bs : List UInt8}
    (hv : v < Goldilocks.order)
    (hpcOrd : pc + 7 < Goldilocks.order) (hpvOrd : pushValPc + 13 < Goldilocks.order)
    (hpuwOrd : pushU32WordPc + 223 < Goldilocks.order)
    (hpbOrd : pushBytePc + 104 < Goldilocks.order) (hflushOrd : flushPc + 111 < Goldilocks.order)
    (hzOrd : zeroPc < Goldilocks.order) (hf8Ord : feed8Pc + 100 < Goldilocks.order)
    (hf5Ord : feed5Pc < Goldilocks.order)
    (hspLo : Ram.CALL_STACK_BASE ≤ sp) (hspHi : sp + 5 < Ram.CALL_STACK_BASE + 32)
    (hLen : bs.length + 8 < 2 ^ 32)
    (hcode : CodeAt prog pc (emitB2PushValImm v pushValPc))
    (hPV : CodeAt prog pushValPc (emitSubB2PushVal pushU32WordPc))
    (hPUW : CodeAt prog pushU32WordPc (emitSubB2PushU32Word pushU32WordPc flushPc pushBytePc))
    (hPB : CodeAt prog pushBytePc (emitSubB2PushByte pushBytePc flushPc))
    (hFlush : CodeAt prog flushPc (emitSubB2FlushBlock flushPc feed8Pc zeroPc))
    (hZero : CodeAt prog zeroPc emitSubB2ZeroBlk)
    (hFeed8 : CodeAt prog feed8Pc (emitSubB2Feed8Pairs feed5Pc))
    (hFeed5 : CodeAt prog feed5Pc emitSubB2Feed5Pairs) :
    ExecLeadsP prog pubIo memSize tape pc (pc + 7)
      (fun st => st.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        8 * ((st.mem Ram.B2_NEXT_H).c0.toNat + 208) + 8 < Goldilocks.order ∧
        B2StreamInv tape st.mem domId bs)
      (fun st0 st1 =>
        st1.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        (st1.mem Ram.B2_NEXT_H).c0.toNat ≤ (st0.mem Ram.B2_NEXT_H).c0.toNat + 208 ∧
        B2StreamInv tape st1.mem domId (bs ++ Wire.encU64 v) ∧
        MemAgreeOn (fun a => ¬ B2PushWordFootprint sp a) st0.mem st1.mem) := by
  intro fuel st0 hpc ⟨hSP, hhOrd, hInv⟩ hrun0
  have hlen := emitB2PushValImm_length v pushValPc
  unfold emitB2PushValImm at hcode hlen
  have ⟨p1, hcJal, l1⟩ := codeAt_peel_r hcode hlen (nx := 6) (ny := 1) rfl
  have ⟨hcM, hcSt, _⟩ := codeAt_peel_r p1 l1 (nx := 1) (ny := 5) (by simp [emitStoreR0Abs, emitStoreAbs, emitSetReg])
  obtain ⟨f0, sta0, hf0, hs0, hpc0, hq0, hruna0⟩ := exec_moviNat v (codeAt_head hcM) fuel st0 hpc trivial hrun0
  obtain ⟨f1, sta1, hf1, hs1, hpc1, hq1, hruna1⟩ := exec_emitStoreR0Abs (by rw [gl_order_val]; decide) hcSt f0 sta0 hpc0 trivial hruna0
  obtain ⟨f2, sta2, hf2, hs2, hpc2, hq2, hruna2⟩ :=
    exec_jal (pc := pc + 6) (target := pushValPc) (by clear * - hpvOrd; omega)
      (codeAt_head hcJal) f1 sta1 hpc1 trivial hruna1
  have hStA2 : sta2.r3 = Goldilocks.ofNat (pc + 7) ∧
      sta2.mem = memWrite st0.mem Ram.ARG0 (GoldilocksExt5.embed (Goldilocks.ofNat v)) := by
    rw [hq2, hq1, hq0]; exact ⟨rfl, rfl⟩
  have hInv2 : B2StreamInv tape sta2.mem domId bs :=
    b2StreamInv_congr_mem (fun a ha => by rw [hStA2.2, memWrite_ne (fun h => not_b2StreamFootprint_of_eq (Or.inl h) ha)]) hInv
  obtain ⟨f3, sta3, hf3, hs3, hpc3, ⟨hSP3, hB3, hInv3, hFr3⟩, hruna3⟩ :=
    exec_subB2PushVal (pc := pushValPc) (pushU32WordPc := pushU32WordPc) (flushPc := flushPc)
      (pushBytePc := pushBytePc) (zeroPc := zeroPc) (feed8Pc := feed8Pc) (feed5Pc := feed5Pc)
      (retPc := pc + 7) (sp := sp) (domId := domId) (a := Goldilocks.ofNat v) (bs := bs)
      (by clear * - hpcOrd; omega) hpuwOrd hpbOrd hflushOrd hzOrd hf8Ord hf5Ord hspLo hspHi hLen
      hPV hPUW hPB hFlush hZero hFeed8 hFeed5 f2 sta2 hpc2
      ⟨hStA2.1, by rw [hStA2.2, memWrite_ne (by decide), hSP], by rw [hStA2.2, memWrite_same],
       by rw [hStA2.2, memWrite_ne (by decide)]; exact hhOrd, hInv2⟩ hruna2
  have hEncEq : Wire.encFelt (Goldilocks.ofNat v) = Wire.encU64 v := by
    unfold Wire.encFelt; change Wire.encU64 (Goldilocks.ofNat v).toNat = _; rw [gl_toNat_ofNat_of_lt hv]
  exact ⟨f3, sta3, by clear * - hf0 hf1 hf2 hf3; omega, by clear * - hs0 hs1 hs2 hs3; omega,
    hpc3, ⟨hSP3, by rw [hStA2.2, memWrite_ne (by decide)] at hB3; exact hB3,
    by rw [← hEncEq]; exact hInv3,
    fun a ha => by rw [hFr3 a ha, hStA2.2, memWrite_ne (fun h => ha (Or.inl (Or.inr (Or.inl h))))]⟩, hruna3⟩

/-- **Certified `emitB2PushValAddr` (`9` instrs):** appends `Wire.encFelt (mem addr).c0` to `B2StreamInv`. -/
theorem exec_emitB2PushValAddr {pc addr pushValPc pushU32WordPc flushPc pushBytePc zeroPc feed8Pc feed5Pc sp domId : Nat}
    {bs : List UInt8}
    (haddrOrd : addr < Goldilocks.order)
    (hpcOrd : pc + 9 < Goldilocks.order) (hpvOrd : pushValPc + 13 < Goldilocks.order)
    (hpuwOrd : pushU32WordPc + 223 < Goldilocks.order)
    (hpbOrd : pushBytePc + 104 < Goldilocks.order) (hflushOrd : flushPc + 111 < Goldilocks.order)
    (hzOrd : zeroPc < Goldilocks.order) (hf8Ord : feed8Pc + 100 < Goldilocks.order)
    (hf5Ord : feed5Pc < Goldilocks.order)
    (hspLo : Ram.CALL_STACK_BASE ≤ sp) (hspHi : sp + 5 < Ram.CALL_STACK_BASE + 32)
    (hLen : bs.length + 8 < 2 ^ 32)
    (hcode : CodeAt prog pc (emitB2PushValAddr addr pushValPc))
    (hPV : CodeAt prog pushValPc (emitSubB2PushVal pushU32WordPc))
    (hPUW : CodeAt prog pushU32WordPc (emitSubB2PushU32Word pushU32WordPc flushPc pushBytePc))
    (hPB : CodeAt prog pushBytePc (emitSubB2PushByte pushBytePc flushPc))
    (hFlush : CodeAt prog flushPc (emitSubB2FlushBlock flushPc feed8Pc zeroPc))
    (hZero : CodeAt prog zeroPc emitSubB2ZeroBlk)
    (hFeed8 : CodeAt prog feed8Pc (emitSubB2Feed8Pairs feed5Pc))
    (hFeed5 : CodeAt prog feed5Pc emitSubB2Feed5Pairs) :
    ExecLeadsP prog pubIo memSize tape pc (pc + 9)
      (fun st => st.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        8 * ((st.mem Ram.B2_NEXT_H).c0.toNat + 208) + 8 < Goldilocks.order ∧
        B2StreamInv tape st.mem domId bs)
      (fun st0 st1 =>
        st1.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        (st1.mem Ram.B2_NEXT_H).c0.toNat ≤ (st0.mem Ram.B2_NEXT_H).c0.toNat + 208 ∧
        B2StreamInv tape st1.mem domId (bs ++ Wire.encFelt (st0.mem addr).c0) ∧
        MemAgreeOn (fun a => ¬ B2PushWordFootprint sp a) st0.mem st1.mem) := by
  intro fuel st0 hpc ⟨hSP, hhOrd, hInv⟩ hrun0
  have hlen := emitB2PushValAddr_length addr pushValPc
  unfold emitB2PushValAddr at hcode hlen
  have ⟨p1, hcJal, l1⟩ := codeAt_peel_r hcode hlen (nx := 8) (ny := 1) rfl
  have ⟨hcLd, hcSt, _⟩ := codeAt_peel_r p1 l1 (nx := 3) (ny := 5) (by simp [emitStoreR0Abs, emitStoreAbs, emitSetReg])
  obtain ⟨f0, sta0, hf0, hs0, hpc0, hq0, hruna0⟩ := exec_emitLoadAbs haddrOrd hcLd fuel st0 hpc trivial hrun0
  obtain ⟨f1, sta1, hf1, hs1, hpc1, hq1, hruna1⟩ := exec_emitStoreR0Abs (by rw [gl_order_val]; decide) hcSt f0 sta0 hpc0 trivial hruna0
  obtain ⟨f2, sta2, hf2, hs2, hpc2, hq2, hruna2⟩ :=
    exec_jal (pc := pc + 8) (target := pushValPc) (by clear * - hpvOrd; omega)
      (codeAt_head hcJal) f1 sta1 hpc1 trivial hruna1
  have hStA2 : sta2.r3 = Goldilocks.ofNat (pc + 9) ∧
      sta2.mem = memWrite st0.mem Ram.ARG0 (GoldilocksExt5.embed (st0.mem addr).c0) := by
    rw [hq2, hq1, hq0]; exact ⟨rfl, rfl⟩
  have hInv2 : B2StreamInv tape sta2.mem domId bs :=
    b2StreamInv_congr_mem (fun a ha => by rw [hStA2.2, memWrite_ne (fun h => not_b2StreamFootprint_of_eq (Or.inl h) ha)]) hInv
  obtain ⟨f3, sta3, hf3, hs3, hpc3, ⟨hSP3, hB3, hInv3, hFr3⟩, hruna3⟩ :=
    exec_subB2PushVal (pc := pushValPc) (pushU32WordPc := pushU32WordPc) (flushPc := flushPc)
      (pushBytePc := pushBytePc) (zeroPc := zeroPc) (feed8Pc := feed8Pc) (feed5Pc := feed5Pc)
      (retPc := pc + 9) (sp := sp) (domId := domId) (a := (st0.mem addr).c0) (bs := bs)
      (by clear * - hpcOrd; omega) hpuwOrd hpbOrd hflushOrd hzOrd hf8Ord hf5Ord hspLo hspHi hLen
      hPV hPUW hPB hFlush hZero hFeed8 hFeed5 f2 sta2 hpc2
      ⟨hStA2.1, by rw [hStA2.2, memWrite_ne (by decide), hSP], by rw [hStA2.2, memWrite_same],
       by rw [hStA2.2, memWrite_ne (by decide)]; exact hhOrd, hInv2⟩ hruna2
  exact ⟨f3, sta3, by clear * - hf0 hf1 hf2 hf3; omega, by clear * - hs0 hs1 hs2 hs3; omega,
    hpc3, ⟨hSP3, by rw [hStA2.2, memWrite_ne (by decide)] at hB3; exact hB3, hInv3,
    fun a ha => by rw [hFr3 a ha, hStA2.2, memWrite_ne (fun h => ha (Or.inl (Or.inr (Or.inl h))))]⟩, hruna3⟩

end PushWordProofs

end Cryptix.CertiWHIR.Exec.Hop3Rom

import CryptixProofs.CertiWHIR.Exec.Hop3Rom.Blake2bPushWord

/-!
# Certified BLAKE2b-512 Digest-Limbs Push Streamer (`Blake2bPushDigest`)

Certifies `sub_b2_push_digest_limbs` (`87` instrs, `23021..23108`), which reads a 16-limb
64-byte BLAKE2b-512 digest (`DigestLimbsAt mem base d`) and streams all 64 little-endian
bytes (`d.toBytes.data.toList`) into `B2StreamInv`.

Separated from `Blake2bPushWord` with its loop step hoisted to `exec_pushDig_step` to keep
kernel depth minimal and Peak RSS strictly `< 6 GiB`.
-/

set_option autoImplicit false

namespace Cryptix.CertiWHIR.Exec.Hop3Rom

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Blake2b
  Cryptix.CertiFRI.P3.LittleEndian Cryptix.CertiFRI.P3.V7
  Cryptix.CertiFRI.P3.GoldilocksExt5
  Cryptix.CertiWHIR Cryptix.CertiWHIR.Ext5Air Cryptix.CertiWHIR.Blake2b512Air
  Cryptix.CertiWHIR.Hop4Air Cryptix.CertiWHIR.Hop3Air
  Cryptix.CertiWHIR.Exec.Ext5AirSound Cryptix.CertiWHIR.Exec.Hop4AirSound

section PushDigestProofs

variable {prog : Array VmInstr} {pubIo : PubIoMap} {memSize : Nat} {tape : VmTape}

private theorem callStack_ne_pd {sp a : Nat}
    (hspLo : Ram.CALL_STACK_BASE ≤ sp) (hspHi : sp < Ram.CALL_STACK_BASE + 32)
    (ha : a < Ram.CALL_STACK_BASE ∨ Ram.CALL_STACK_BASE + 32 ≤ a) :
    sp ≠ a ∧ a ≠ sp := ⟨by omega, by omega⟩

private def digPrefBytes (d : Digest64) (k : Nat) : List UInt8 :=
  ((digest64Words d).toList.take k).flatMap (fun w => Wire.encU64 w.toNat)

private theorem digPrefBytes_zero (d : Digest64) : digPrefBytes d 0 = [] := rfl

private theorem digPrefBytes_eight (d : Digest64) : digPrefBytes d 8 = d.toBytes.data.toList := by
  rw [digest64_toBytes_eq_encU64s]
  unfold digPrefBytes digest64Words
  simp [List.append_assoc]

private theorem digPrefBytes_succ (d : Digest64) {k : Nat} (hk : k < 8) :
    digPrefBytes d (k + 1) = digPrefBytes d k ++ Wire.encU64 ((digest64Words d).getD k 0).toNat := by
  unfold digPrefBytes
  have hlen : (digest64Words d).toList.length = 8 := by simp [digest64Words]
  have hsz : (digest64Words d).size = 8 := by simp [digest64Words]
  rw [List.take_succ_eq_append_getElem (by omega), List.flatMap_append]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, Array.getElem_toList]
  congr 2
  simp [Array.getD, hsz, hk]

private theorem digPrefBytes_length (d : Digest64) {k : Nat} (hk : k ≤ 8) :
    (digPrefBytes d k).length = 8 * k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [digPrefBytes_succ d (by omega), List.length_append, ih (by omega)]
    have h8 : ∀ x, (Wire.encU64 x).length = 8 := fun _ => rfl
    rw [h8]; omega

private theorem lt_ord_pd {n : Nat} (h : n < 65536) : n < Goldilocks.order := by
  rw [gl_order_val]; omega

/-- Part 1 of `sub_b2_push_digest_limbs` loop body (`pc + 35 .. pc + 66`):
loads `lo = wCur % 2^32` and `hi = wCur / 2^32` from `base + 2*k` and packs `[lo, hi, 0, 0, 0]` into `ARG0`. -/
private theorem exec_pushDig_pack {pc sp base k : Nat} {d : Digest64}
    (hbaseOrd : base + 16 < Goldilocks.order)
    (hbaseDisj : ∀ i < 16, ¬ B2PushFootprint sp (base + i))
    (hkLt : k < 8)
    (hcSc2 : CodeAt prog (pc + 35) [insScaleR0 2 0, insMovFromR0 2])
    (hcLd11 : CodeAt prog (pc + 37) (emitLoadAbs StdRam.S11))
    (hcAddR2 : CodeAt prog (pc + 40) [insAddR 2])
    (hcSt9 : CodeAt prog (pc + 41) (emitStoreR0Abs StdRam.S9))
    (hcHi3 : CodeAt prog (pc + 46) [insMovFromR0 1, insLoadMem 1, insExt5FromR0])
    (hcSt8 : CodeAt prog (pc + 49) (emitStoreAbs StdRam.S8))
    (hcLd9 : CodeAt prog (pc + 52) (emitLoadAbs StdRam.S9))
    (hcLo3 : CodeAt prog (pc + 55) [insMovFromR0 1, insLoadMem 0, insMovFromR0 2])
    (hcLd8 : CodeAt prog (pc + 58) (emitLoadAbs StdRam.S8))
    (hcPack : CodeAt prog (pc + 61) [insMovToR0 2, insExt5MulXAddR0])
    (hcStA0 : CodeAt prog (pc + 63) (emitStoreAbs Ram.ARG0))
    {f0 : Nat} {st0 st : VmState}
    (hpc0 : st.pc = pc + 35)
    (hr0k : st.r0 = Goldilocks.ofNat k)
    (hS11L : st.mem StdRam.S11 = GoldilocksExt5.embed (Goldilocks.ofNat base))
    (hDig : DigestLimbsAt st0.mem base d)
    (hFrL : MemAgreeOn (fun a => ¬ B2PushFootprint sp a) st0.mem st.mem)
    (hrun : runMicroVmFuel prog pubIo memSize tape f0 st = some true) :
    let wCur := (digest64Words d).getD k 0
    ∃ f1 st1, f1 < f0 ∧ st.step < st1.step ∧ st1.pc = pc + 66 ∧
      st1.mem = memWrite (memWrite (memWrite st.mem
        StdRam.S9 (GoldilocksExt5.embed (Goldilocks.ofNat (base + 2 * k))))
        StdRam.S8 (GoldilocksExt5.embed (Goldilocks.ofNat (wCur.toNat / 2 ^ 32))))
        Ram.ARG0 ⟨Goldilocks.ofNat (wCur.toNat % 2 ^ 32), Goldilocks.ofNat (wCur.toNat / 2 ^ 32), Goldilocks.zero, Goldilocks.zero, Goldilocks.zero⟩ ∧
      runMicroVmFuel prog pubIo memSize tape f1 st1 = some true := by
  dsimp only
  obtain ⟨fb0, stb0, hfb0, hsb0, hpcb0, hqb0, hrunb0⟩ := exec_scaleR0 2 0 (codeAt_head hcSc2) f0 st hpc0 trivial hrun
  obtain ⟨fb1, stb1, hfb1, hsb1, hpcb1, hqb1, hrunb1⟩ := exec_movFromR0 2 (by decide) (codeAt_head (codeAt_tail hcSc2)) fb0 stb0 hpcb0 trivial hrunb0
  obtain ⟨fb2, stb2, hfb2, hsb2, hpcb2, hqb2, hrunb2⟩ := exec_emitLoadAbs (lt_ord_pd (by decide)) hcLd11 fb1 stb1 hpcb1 trivial hrunb1
  obtain ⟨fb3, stb3, hfb3, hsb3, hpcb3, hqb3, hrunb3⟩ := exec_addR 2 (by decide) (codeAt_head hcAddR2) fb2 stb2 hpcb2 trivial hrunb2
  obtain ⟨fb4, stb4, hfb4, hsb4, hpcb4, hqb4, hrunb4⟩ := exec_emitStoreR0Abs (lt_ord_pd (by decide)) hcSt9 fb3 stb3 hpcb3 trivial hrunb3
  have hStB4 : stb4.r0 = Goldilocks.ofNat (base + 2 * k) ∧
      stb4.mem = memWrite st.mem StdRam.S9 (GoldilocksExt5.embed (Goldilocks.ofNat (base + 2 * k))) := by
    simp only [hqb4, hqb3, hqb2, hqb1, hqb0, VmState.setReg, VmState.getReg, hr0k, hS11L,
      GoldilocksExt5.embed, gl_mul_ofNat_eq, gl_add_ofNat_eq, Nat.add_zero, and_self]
  obtain ⟨fc0, stc0, hfc0, hsc0, hpcc0, hqc0, hrunc0⟩ := exec_movFromR0 1 (by decide) (codeAt_head hcHi3) fb4 stb4 hpcb4 trivial hrunb4
  obtain ⟨fc1, stc1, hfc1, hsc1, hpcc1, ⟨_, hqc1⟩, hrunc1⟩ := exec_loadMem (codeAt_head (codeAt_tail hcHi3)) fc0 stc0 hpcc0 trivial hrunc0
  obtain ⟨fc2, stc2, hfc2, hsc2, hpcc2, hqc2, hrunc2⟩ := exec_ext5FromR0 (codeAt_head (codeAt_tail (codeAt_tail hcHi3))) fc1 stc1 hpcc1 trivial hrunc1
  obtain ⟨fc3, stc3, hfc3, hsc3, hpcc3, hqc3, hrunc3⟩ := exec_emitStoreAbs (lt_ord_pd (by decide)) hcSt8 fc2 stc2 hpcc2 trivial hrunc2
  obtain ⟨fc4, stc4, hfc4, hsc4, hpcc4, hqc4, hrunc4⟩ := exec_emitLoadAbs (lt_ord_pd (by decide)) hcLd9 fc3 stc3 hpcc3 trivial hrunc3
  obtain ⟨fc5, stc5, hfc5, hsc5, hpcc5, hqc5, hrunc5⟩ := exec_movFromR0 1 (by decide) (codeAt_head hcLo3) fc4 stc4 hpcc4 trivial hrunc4
  obtain ⟨fc6, stc6, hfc6, hsc6, hpcc6, ⟨_, hqc6⟩, hrunc6⟩ := exec_loadMem (codeAt_head (codeAt_tail hcLo3)) fc5 stc5 hpcc5 trivial hrunc5
  obtain ⟨fc7, stc7, hfc7, hsc7, hpcc7, hqc7, hrunc7⟩ := exec_movFromR0 2 (by decide) (codeAt_head (codeAt_tail (codeAt_tail hcLo3))) fc6 stc6 hpcc6 trivial hrunc6
  obtain ⟨fc8, stc8, hfc8, hsc8, hpcc8, hqc8, hrunc8⟩ := exec_emitLoadAbs (lt_ord_pd (by decide)) hcLd8 fc7 stc7 hpcc7 trivial hrunc7
  obtain ⟨fc9, stc9, hfc9, hsc9, hpcc9, hqc9, hrunc9⟩ := exec_movToR0 2 (by decide) (codeAt_head hcPack) fc8 stc8 hpcc8 trivial hrunc8
  set wCur := (digest64Words d).getD k 0
  have hwLo : (st0.mem (base + 2 * k)).c0 = Goldilocks.ofNat (wCur.toNat % 2 ^ 32) := (hDig k hkLt).1
  have hwHi : (st0.mem (base + 2 * k + 1)).c0 = Goldilocks.ofNat (wCur.toNat / 2 ^ 32) := (hDig k hkLt).2
  have hA1 : ((Goldilocks.ofNat (base + 2 * k)).add (Goldilocks.ofNat 1)).toNat = base + 2 * k + 1 := by
    rw [gl_add_ofNat_eq, gl_toNat_ofNat_of_lt (by omega)]
  have hA0 : ((Goldilocks.ofNat (base + 2 * k)).add (Goldilocks.ofNat 0)).toNat = base + 2 * k := by
    rw [gl_ofNat_zero, gl_add_zero, gl_toNat_ofNat_of_lt (by omega)]
  have hneB0 : base + 2 * k ≠ StdRam.S8 ∧ base + 2 * k ≠ StdRam.S9 :=
    ⟨fun h => hbaseDisj (2 * k) (by omega) (by rw [h]; exact Or.inr (Or.inl rfl)),
     fun h => hbaseDisj (2 * k) (by omega) (by rw [h]; exact Or.inr (Or.inr (Or.inl rfl)))⟩
  have hneB1 : base + 2 * k + 1 ≠ StdRam.S9 := fun h => by
    have hdisj := hbaseDisj (2 * k + 1) (by omega)
    rw [← Nat.add_assoc, h] at hdisj
    exact hdisj (Or.inr (Or.inr (Or.inl rfl)))
  have hFrB1 : st.mem (base + 2 * k + 1) = st0.mem (base + 2 * k + 1) := by
    have h := hFrL (base + (2 * k + 1)) (hbaseDisj (2 * k + 1) (by omega))
    rw [← Nat.add_assoc] at h; exact h
  have hFrB0 : st.mem (base + 2 * k) = st0.mem (base + 2 * k) :=
    hFrL (base + 2 * k) (hbaseDisj (2 * k) (by omega))
  have hStC3 : stc3.mem = memWrite stb4.mem StdRam.S8 (GoldilocksExt5.embed (Goldilocks.ofNat (wCur.toNat / 2 ^ 32))) := by
    simp only [hqc3, hqc2, hqc1, hqc0, VmState.setReg, hStB4.1, hStB4.2, hA1, memWrite_ne hneB1, hFrB1, hwHi]
  have hStC9 : stc9.r0 = Goldilocks.ofNat (wCur.toNat % 2 ^ 32) ∧
      stc9.e = GoldilocksExt5.embed (Goldilocks.ofNat (wCur.toNat / 2 ^ 32)) ∧
      stc9.mem = stc3.mem := by
    refine ⟨?_, ?_, ?_⟩
    · simp only [hqc9, hqc8, hqc7, hqc6, hqc5, hqc4, VmState.setReg, VmState.getReg, hStC3, hStB4.2,
        memWrite_ne (show StdRam.S9 ≠ StdRam.S8 by decide), memWrite_same, GoldilocksExt5.embed,
        hA0, memWrite_ne hneB0.1, memWrite_ne hneB0.2, hFrB0, hwLo]
    · simp only [hqc9, hqc8, hqc7, hqc6, hqc5, hqc4, VmState.setReg, hStC3, memWrite_same]
    · simp only [hqc9, hqc8, hqc7, hqc6, hqc5, hqc4, VmState.setReg]
  obtain ⟨fd0, std0, hfd0, hsd0, hpcd0, hqd0, hrund0⟩ :=
    exec_ext5MulXAddR0 (codeAt_head (codeAt_tail hcPack)) fc9 stc9 hpcc9
      (by show stc9.e.c4 = Goldilocks.zero; rw [hStC9.2.1]; rfl) hrunc9
  obtain ⟨fd1, std1, hfd1, hsd1, hpcd1, hqd1, hrund1⟩ := exec_emitStoreAbs (lt_ord_pd (by decide)) hcStA0 fd0 std0 hpcd0 trivial hrund0
  exact ⟨fd1, std1,
    by clear * - hfb0 hfb1 hfb2 hfb3 hfb4 hfc0 hfc1 hfc2 hfc3 hfc4 hfc5 hfc6 hfc7 hfc8 hfc9 hfd0 hfd1; omega,
    by clear * - hsb0 hsb1 hsb2 hsb3 hsb4 hsc0 hsc1 hsc2 hsc3 hsc4 hsc5 hsc6 hsc7 hsc8 hsc9 hsd0 hsd1; omega,
    hpcd1, by simp only [hqd1, hqd0, hStC9.1, hStC9.2.1, hStC9.2.2, hStC3, hStB4.2, GoldilocksExt5.embed], hrund1⟩

/-- Part 2 of `sub_b2_push_digest_limbs` loop body (`pc + 66 .. pc + 28`):
calls `sub_b2_push_u32_word`, increments `S10`, and loops back to `pc + 28`. -/
private theorem exec_pushDig_call {pc pushU32WordPc flushPc pushBytePc zeroPc feed8Pc feed5Pc retPc sp domId base k : Nat}
    {d : Digest64} {bs : List UInt8}
    (hpcOrd : pc + 87 < Goldilocks.order)
    (hpuwOrd : pushU32WordPc + 223 < Goldilocks.order)
    (hpbOrd : pushBytePc + 104 < Goldilocks.order) (hflushOrd : flushPc + 111 < Goldilocks.order)
    (hzOrd : zeroPc < Goldilocks.order) (hf8Ord : feed8Pc + 100 < Goldilocks.order)
    (hf5Ord : feed5Pc < Goldilocks.order)
    (hspLo : Ram.CALL_STACK_BASE ≤ sp) (hspHi : sp + 6 < Ram.CALL_STACK_BASE + 32)
    (hLen : bs.length + 64 < 2 ^ 32)
    (hkLt : k < 8)
    (hcJal : CodeAt prog (pc + 66) [insJal pushU32WordPc])
    (hcLd10b : CodeAt prog (pc + 67) (emitLoadAbs StdRam.S10))
    (hcAdd1 : CodeAt prog (pc + 70) [insAddi 1])
    (hcSt10b : CodeAt prog (pc + 71) (emitStoreR0Abs StdRam.S10))
    (hcJmp : CodeAt prog (pc + 76) [insJmp (pc + 28)])
    (hPUW : CodeAt prog pushU32WordPc (emitSubB2PushU32Word pushU32WordPc flushPc pushBytePc))
    (hPB : CodeAt prog pushBytePc (emitSubB2PushByte pushBytePc flushPc))
    (hFlush : CodeAt prog flushPc (emitSubB2FlushBlock flushPc feed8Pc zeroPc))
    (hZero : CodeAt prog zeroPc emitSubB2ZeroBlk)
    (hFeed8 : CodeAt prog feed8Pc (emitSubB2Feed8Pairs feed5Pc))
    (hFeed5 : CodeAt prog feed5Pc emitSubB2Feed5Pairs)
    {f0 : Nat} {st0 st std1 : VmState}
    (hpc1 : std1.pc = pc + 66)
    (hm1 : std1.mem = memWrite (memWrite (memWrite st.mem
      StdRam.S9 (GoldilocksExt5.embed (Goldilocks.ofNat (base + 2 * k))))
      StdRam.S8 (GoldilocksExt5.embed (Goldilocks.ofNat (((digest64Words d).getD k 0).toNat / 2 ^ 32))))
      Ram.ARG0 ⟨Goldilocks.ofNat (((digest64Words d).getD k 0).toNat % 2 ^ 32), Goldilocks.ofNat (((digest64Words d).getD k 0).toNat / 2 ^ 32), Goldilocks.zero, Goldilocks.zero, Goldilocks.zero⟩)
    (hSPL : st.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat (sp + 1)))
    (hSpL : st.mem sp = GoldilocksExt5.embed (Goldilocks.ofNat retPc))
    (hS11L : st.mem StdRam.S11 = GoldilocksExt5.embed (Goldilocks.ofNat base))
    (hS10L : st.mem StdRam.S10 = GoldilocksExt5.embed (Goldilocks.ofNat k))
    (hhOrd : 8 * ((st.mem Ram.B2_NEXT_H).c0.toNat + 208) + 8 < Goldilocks.order)
    (hInvL : B2StreamInv tape st.mem domId (bs ++ digPrefBytes d k))
    (hFrL : MemAgreeOn (fun a => ¬ B2PushFootprint sp a) st0.mem st.mem)
    (hrun : runMicroVmFuel prog pubIo memSize tape f0 std1 = some true) :
    ∃ f1 st1, f1 < f0 ∧ std1.step < st1.step ∧ st1.pc = pc + 28 ∧
      st1.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat (sp + 1)) ∧
      st1.mem sp = GoldilocksExt5.embed (Goldilocks.ofNat retPc) ∧
      st1.mem StdRam.S11 = GoldilocksExt5.embed (Goldilocks.ofNat base) ∧
      st1.mem StdRam.S10 = GoldilocksExt5.embed (Goldilocks.ofNat (k + 1)) ∧
      (st1.mem Ram.B2_NEXT_H).c0.toNat ≤ (st.mem Ram.B2_NEXT_H).c0.toNat + 208 ∧
      B2StreamInv tape st1.mem domId (bs ++ digPrefBytes d (k + 1)) ∧
      MemAgreeOn (fun a => ¬ B2PushFootprint sp a) st0.mem st1.mem ∧
      runMicroVmFuel prog pubIo memSize tape f1 st1 = some true := by
  set wCur := (digest64Words d).getD k 0
  obtain ⟨fd2, std2, hfd2, hsd2, hpcd2, hqd2, hrund2⟩ :=
    exec_jal (pc := pc + 66) (target := pushU32WordPc) (by clear * - hpuwOrd; omega)
      (codeAt_head hcJal) f0 std1 hpc1 trivial hrun
  have hStD2 : std2.r3 = Goldilocks.ofNat (pc + 67) ∧
      std2.mem = memWrite (memWrite (memWrite st.mem
        StdRam.S9 (GoldilocksExt5.embed (Goldilocks.ofNat (base + 2 * k))))
        StdRam.S8 (GoldilocksExt5.embed (Goldilocks.ofNat (wCur.toNat / 2 ^ 32))))
        Ram.ARG0 ⟨Goldilocks.ofNat (wCur.toNat % 2 ^ 32), Goldilocks.ofNat (wCur.toNat / 2 ^ 32), Goldilocks.zero, Goldilocks.zero, Goldilocks.zero⟩ :=
    ⟨by rw [hqd2], by rw [hqd2, hm1]⟩
  have hInv2 : B2StreamInv tape std2.mem domId (bs ++ digPrefBytes d k) :=
    b2StreamInv_congr_mem (fun a ha => by
      rw [hStD2.2, memWrite_ne (fun h => not_b2StreamFootprint_of_eq (Or.inl h) ha),
          memWrite_ne (fun h => not_b2StreamFootprint_of_eq (Or.inr (Or.inr (Or.inl h))) ha),
          memWrite_ne (fun h => not_b2StreamFootprint_of_eq (Or.inr (Or.inr (Or.inr (Or.inl h)))) ha)]) hInvL
  have hloW : wCur.toNat % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hhiW : wCur.toNat / 2 ^ 32 < 2 ^ 32 := by
    change wCur.toBitVec.toNat / 2 ^ 32 < 2 ^ 32
    have := wCur.toBitVec.isLt; omega
  obtain ⟨fd3, std3, hfd3, hsd3, hpcd3, ⟨hSP3, hB3, hInv3, hFr3⟩, hrund3⟩ :=
    exec_subB2PushU32Word (pc := pushU32WordPc) (flushPc := flushPc) (pushBytePc := pushBytePc)
      (zeroPc := zeroPc) (feed8Pc := feed8Pc) (feed5Pc := feed5Pc) (retPc := pc + 67)
      (sp := sp + 1) (domId := domId) (lo := wCur.toNat % 2 ^ 32) (hi := wCur.toNat / 2 ^ 32)
      (bs := bs ++ digPrefBytes d k) (by clear * - hpcOrd; omega) hpuwOrd hpbOrd hflushOrd
      hzOrd hf8Ord hf5Ord (by omega) (by omega) hloW hhiW
      (by rw [List.length_append, digPrefBytes_length d (by omega)]; omega)
      hPUW hPB hFlush hZero hFeed8 hFeed5 fd2 std2 hpcd2
      ⟨hStD2.1, by rw [hStD2.2, memWrite_ne (by decide), memWrite_ne (by decide), memWrite_ne (by decide), hSPL],
       by rw [hStD2.2, memWrite_same],
       by rw [hStD2.2, memWrite_ne (by decide), memWrite_ne (by decide), memWrite_ne (by decide)]; exact hhOrd,
       hInv2⟩ hrund2
  obtain ⟨fe0, ste0, hfe0, hse0, hpce0, hqe0, hrune0⟩ := exec_emitLoadAbs (lt_ord_pd (by decide)) hcLd10b fd3 std3 hpcd3 trivial hrund3
  obtain ⟨fe1, ste1, hfe1, hse1, hpce1, hqe1, hrune1⟩ := exec_addi 1 (codeAt_head hcAdd1) fe0 ste0 hpce0 trivial hrune0
  obtain ⟨fe2, ste2, hfe2, hse2, hpce2, hqe2, hrune2⟩ := exec_emitStoreR0Abs (lt_ord_pd (by decide)) hcSt10b fe1 ste1 hpce1 trivial hrune1
  obtain ⟨fe3, ste3, hfe3, hse3, hpce3, hqe3, hrune3⟩ :=
    exec_jmp (pc := pc + 76) (target := pc + 28) (by clear * - hpcOrd; omega) (codeAt_head hcJmp) fe2 ste2 hpce2 trivial hrune2
  have hNotW : ∀ a, a = StdRam.S10 ∨ a = StdRam.S11 ∨ a = sp → ¬ B2PushWordFootprint (sp + 1) a := by
    intro a ha h
    rcases ha with rfl | rfl | rfl
    · rcases h with h | h | h
      · rcases h with h | h | h | ⟨_, h2⟩ | h
        · exact not_b2StreamFootprint_of_eq (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) h
        · exact absurd h (by decide)
        · exact absurd h (by decide)
        · unfold StdRam.S10 Ram.CALL_STACK_BASE at h2; omega
        · exact absurd h (by decide)
      · exact absurd h (by decide)
      · exact absurd h (by decide)
    · rcases h with h | h | h
      · rcases h with h | h | h | ⟨_, h2⟩ | h
        · exact not_b2StreamFootprint_of_eq (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) h
        · exact absurd h (by decide)
        · exact absurd h (by decide)
        · unfold StdRam.S11 Ram.CALL_STACK_BASE at h2; omega
        · exact absurd h (by decide)
      · exact absurd h (by decide)
      · exact absurd h (by decide)
    · rcases h with h | h | h
      · rcases h with h | h | h | ⟨h1, _⟩ | h
        · exact b2Stream_not_b2Push_sp hspLo (by omega) a rfl h
        · exact (callStack_ne_pd hspLo (by omega) (by decide)).1 h
        · exact (callStack_ne_pd hspLo (by omega) (by decide)).1 h
        · omega
        · exact (callStack_ne_pd hspLo (by omega) (by decide)).1 h
      · exact (callStack_ne_pd hspLo (by omega) (by decide)).1 h
      · exact (callStack_ne_pd hspLo (by omega) (by decide)).1 h
  have h3S10 : std3.mem StdRam.S10 = GoldilocksExt5.embed (Goldilocks.ofNat k) := by
    rw [hFr3 _ (hNotW _ (Or.inl rfl)), hStD2.2, memWrite_ne (by decide), memWrite_ne (by decide), memWrite_ne (by decide), hS10L]
  have hme3 : ste3.mem = memWrite std3.mem StdRam.S10 (GoldilocksExt5.embed (Goldilocks.ofNat (k + 1))) := by
    simp only [hqe3, hqe2, hqe1, hqe0, h3S10, GoldilocksExt5.embed, gl_add_ofNat_eq]
  have hInvNext : B2StreamInv tape ste3.mem domId (bs ++ digPrefBytes d (k + 1)) := by
    rw [digPrefBytes_succ d hkLt, ← List.append_assoc]
    change B2StreamInv tape ste3.mem domId ((bs ++ digPrefBytes d k) ++ Wire.encU64 wCur.toNat)
    rw [show wCur.toNat = wCur.toNat % 2 ^ 32 + 2 ^ 32 * (wCur.toNat / 2 ^ 32) by omega]
    exact b2StreamInv_congr_mem (fun a ha => by
      rw [hme3, memWrite_ne (fun h => not_b2StreamFootprint_of_eq (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))) ha)]) hInv3
  refine ⟨fe3, ste3,
    by clear * - hfd2 hfd3 hfe0 hfe1 hfe2 hfe3; omega,
    by clear * - hsd2 hsd3 hse0 hse1 hse2 hse3; omega,
    hpce3,
    by rw [hme3, memWrite_ne (by decide), hSP3],
    by rw [hme3, memWrite_ne (callStack_ne_pd hspLo (by omega) (by decide)).1,
        hFr3 _ (hNotW _ (Or.inr (Or.inr rfl))), hStD2.2,
        memWrite_ne (callStack_ne_pd hspLo (by omega) (by decide)).1,
        memWrite_ne (callStack_ne_pd hspLo (by omega) (by decide)).1,
        memWrite_ne (callStack_ne_pd hspLo (by omega) (by decide)).1, hSpL],
    by rw [hme3, memWrite_ne (by decide), hFr3 _ (hNotW _ (Or.inr (Or.inl rfl))), hStD2.2,
        memWrite_ne (by decide), memWrite_ne (by decide), memWrite_ne (by decide), hS11L],
    by rw [hme3, memWrite_same],
    by rw [hme3, memWrite_ne (by decide)]
       rw [hStD2.2, memWrite_ne (by decide), memWrite_ne (by decide), memWrite_ne (by decide)] at hB3; exact hB3,
    hInvNext,
    fun a ha => by
      have hneW : ¬ B2PushWordFootprint (sp + 1) a := fun h => ha (Or.inl (b2PushWordFootprint_mono (by omega) h))
      rw [hme3, memWrite_ne (fun h => ha (Or.inr (Or.inr (Or.inr (Or.inl h))))), hFr3 a hneW, hStD2.2,
          memWrite_ne (fun h => ha (Or.inl (Or.inl (Or.inr (Or.inl h))))),
          memWrite_ne (fun h => ha (Or.inr (Or.inl h))),
          memWrite_ne (fun h => ha (Or.inr (Or.inr (Or.inl h)))), hFrL a ha],
    hrune3⟩

/-- Hoisted body step (`k < 8`, `pc + 35 .. pc + 77`) of `sub_b2_push_digest_limbs`. -/
private theorem exec_pushDig_body {pc pushU32WordPc flushPc pushBytePc zeroPc feed8Pc feed5Pc retPc sp domId base k : Nat}
    {d : Digest64} {bs : List UInt8}
    (hpcOrd : pc + 87 < Goldilocks.order)
    (hpuwOrd : pushU32WordPc + 223 < Goldilocks.order)
    (hpbOrd : pushBytePc + 104 < Goldilocks.order) (hflushOrd : flushPc + 111 < Goldilocks.order)
    (hzOrd : zeroPc < Goldilocks.order) (hf8Ord : feed8Pc + 100 < Goldilocks.order)
    (hf5Ord : feed5Pc < Goldilocks.order)
    (hbaseOrd : base + 16 < Goldilocks.order)
    (hspLo : Ram.CALL_STACK_BASE ≤ sp) (hspHi : sp + 6 < Ram.CALL_STACK_BASE + 32)
    (hLen : bs.length + 64 < 2 ^ 32)
    (hbaseDisj : ∀ i < 16, ¬ B2PushFootprint sp (base + i))
    (hkLt : k < 8)
    (hcSc2 : CodeAt prog (pc + 35) [insScaleR0 2 0, insMovFromR0 2])
    (hcLd11 : CodeAt prog (pc + 37) (emitLoadAbs StdRam.S11))
    (hcAddR2 : CodeAt prog (pc + 40) [insAddR 2])
    (hcSt9 : CodeAt prog (pc + 41) (emitStoreR0Abs StdRam.S9))
    (hcHi3 : CodeAt prog (pc + 46) [insMovFromR0 1, insLoadMem 1, insExt5FromR0])
    (hcSt8 : CodeAt prog (pc + 49) (emitStoreAbs StdRam.S8))
    (hcLd9 : CodeAt prog (pc + 52) (emitLoadAbs StdRam.S9))
    (hcLo3 : CodeAt prog (pc + 55) [insMovFromR0 1, insLoadMem 0, insMovFromR0 2])
    (hcLd8 : CodeAt prog (pc + 58) (emitLoadAbs StdRam.S8))
    (hcPack : CodeAt prog (pc + 61) [insMovToR0 2, insExt5MulXAddR0])
    (hcStA0 : CodeAt prog (pc + 63) (emitStoreAbs Ram.ARG0))
    (hcJal : CodeAt prog (pc + 66) [insJal pushU32WordPc])
    (hcLd10b : CodeAt prog (pc + 67) (emitLoadAbs StdRam.S10))
    (hcAdd1 : CodeAt prog (pc + 70) [insAddi 1])
    (hcSt10b : CodeAt prog (pc + 71) (emitStoreR0Abs StdRam.S10))
    (hcJmp : CodeAt prog (pc + 76) [insJmp (pc + 28)])
    (hPUW : CodeAt prog pushU32WordPc (emitSubB2PushU32Word pushU32WordPc flushPc pushBytePc))
    (hPB : CodeAt prog pushBytePc (emitSubB2PushByte pushBytePc flushPc))
    (hFlush : CodeAt prog flushPc (emitSubB2FlushBlock flushPc feed8Pc zeroPc))
    (hZero : CodeAt prog zeroPc emitSubB2ZeroBlk)
    (hFeed8 : CodeAt prog feed8Pc (emitSubB2Feed8Pairs feed5Pc))
    (hFeed5 : CodeAt prog feed5Pc emitSubB2Feed5Pairs)
    {f0 : Nat} {st0 st : VmState}
    (hpc0 : st.pc = pc + 35)
    (hr0k : st.r0 = Goldilocks.ofNat k)
    (hSPL : st.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat (sp + 1)))
    (hSpL : st.mem sp = GoldilocksExt5.embed (Goldilocks.ofNat retPc))
    (hS11L : st.mem StdRam.S11 = GoldilocksExt5.embed (Goldilocks.ofNat base))
    (hS10L : st.mem StdRam.S10 = GoldilocksExt5.embed (Goldilocks.ofNat k))
    (hhOrd : 8 * ((st.mem Ram.B2_NEXT_H).c0.toNat + 208) + 8 < Goldilocks.order)
    (hDig : DigestLimbsAt st0.mem base d)
    (hInvL : B2StreamInv tape st.mem domId (bs ++ digPrefBytes d k))
    (hFrL : MemAgreeOn (fun a => ¬ B2PushFootprint sp a) st0.mem st.mem)
    (hrun : runMicroVmFuel prog pubIo memSize tape f0 st = some true) :
    ∃ f1 st1, f1 < f0 ∧ st.step < st1.step ∧ st1.pc = pc + 28 ∧
      st1.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat (sp + 1)) ∧
      st1.mem sp = GoldilocksExt5.embed (Goldilocks.ofNat retPc) ∧
      st1.mem StdRam.S11 = GoldilocksExt5.embed (Goldilocks.ofNat base) ∧
      st1.mem StdRam.S10 = GoldilocksExt5.embed (Goldilocks.ofNat (k + 1)) ∧
      (st1.mem Ram.B2_NEXT_H).c0.toNat ≤ (st.mem Ram.B2_NEXT_H).c0.toNat + 208 ∧
      B2StreamInv tape st1.mem domId (bs ++ digPrefBytes d (k + 1)) ∧
      MemAgreeOn (fun a => ¬ B2PushFootprint sp a) st0.mem st1.mem ∧
      runMicroVmFuel prog pubIo memSize tape f1 st1 = some true := by
  obtain ⟨f1, st1, hf1, hs1, hpc1, hm1, hrun1⟩ :=
    exec_pushDig_pack hbaseOrd hbaseDisj hkLt hcSc2 hcLd11 hcAddR2 hcSt9 hcHi3 hcSt8 hcLd9 hcLo3 hcLd8 hcPack hcStA0
      hpc0 hr0k hS11L hDig hFrL hrun
  obtain ⟨f2, st2, hf2, hs2, hpc2, hSP2, hSp2, hS112, hS102, hB2, hInv2, hFr2, hrun2⟩ :=
    exec_pushDig_call hpcOrd hpuwOrd hpbOrd hflushOrd hzOrd hf8Ord hf5Ord hspLo hspHi hLen hkLt
      hcJal hcLd10b hcAdd1 hcSt10b hcJmp hPUW hPB hFlush hZero hFeed8 hFeed5
      hpc1 hm1 hSPL hSpL hS11L hS10L hhOrd hInvL hFrL hrun1
  exact ⟨f2, st2, Nat.lt_trans hf2 hf1, Nat.lt_trans hs1 hs2, hpc2, hSP2, hSp2, hS112, hS102, hB2, hInv2, hFr2, hrun2⟩

/-- **Certified `sub_b2_push_digest_limbs` (`87` instrs):**
Appends all `64` bytes (`d.toBytes.data.toList`) of a `DigestLimbsAt mem base d` stored at `ARG0 = base`! -/
theorem exec_subB2PushDigestLimbs {pc pushU32WordPc flushPc pushBytePc zeroPc feed8Pc feed5Pc retPc sp domId base : Nat}
    {d : Digest64} {bs : List UInt8}
    (hret : retPc < Goldilocks.order) (hpcOrd : pc + 87 < Goldilocks.order)
    (hpuwOrd : pushU32WordPc + 223 < Goldilocks.order)
    (hpbOrd : pushBytePc + 104 < Goldilocks.order) (hflushOrd : flushPc + 111 < Goldilocks.order)
    (hzOrd : zeroPc < Goldilocks.order) (hf8Ord : feed8Pc + 100 < Goldilocks.order)
    (hf5Ord : feed5Pc < Goldilocks.order)
    (hbaseOrd : base + 16 < Goldilocks.order)
    (hspLo : Ram.CALL_STACK_BASE ≤ sp) (hspHi : sp + 6 < Ram.CALL_STACK_BASE + 32)
    (hLen : bs.length + 64 < 2 ^ 32)
    (hbaseDisj : ∀ i < 16, ¬ B2PushFootprint sp (base + i))
    (hcode : CodeAt prog pc (emitSubB2PushDigestLimbs pc pushU32WordPc))
    (hPUW : CodeAt prog pushU32WordPc (emitSubB2PushU32Word pushU32WordPc flushPc pushBytePc))
    (hPB : CodeAt prog pushBytePc (emitSubB2PushByte pushBytePc flushPc))
    (hFlush : CodeAt prog flushPc (emitSubB2FlushBlock flushPc feed8Pc zeroPc))
    (hZero : CodeAt prog zeroPc emitSubB2ZeroBlk)
    (hFeed8 : CodeAt prog feed8Pc (emitSubB2Feed8Pairs feed5Pc))
    (hFeed5 : CodeAt prog feed5Pc emitSubB2Feed5Pairs) :
    ExecLeadsP prog pubIo memSize tape pc retPc
      (fun st => st.r3 = Goldilocks.ofNat retPc ∧
        st.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        st.mem Ram.ARG0 = GoldilocksExt5.embed (Goldilocks.ofNat base) ∧
        8 * ((st.mem Ram.B2_NEXT_H).c0.toNat + 8 * 208) + 8 < Goldilocks.order ∧
        DigestLimbsAt st.mem base d ∧
        B2StreamInv tape st.mem domId bs)
      (fun st0 st1 =>
        st1.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        (st1.mem Ram.B2_NEXT_H).c0.toNat ≤ (st0.mem Ram.B2_NEXT_H).c0.toNat + 8 * 208 ∧
        B2StreamInv tape st1.mem domId (bs ++ d.toBytes.data.toList) ∧
        MemAgreeOn (fun a => ¬ B2PushFootprint sp a) st0.mem st1.mem) := by
  intro fuel st0 hpc ⟨hr3, hSP, hArg0, hhOrd, hDig, hInv⟩ hrun0
  have hlen := emitSubB2PushDigestLimbs_length pc pushU32WordPc
  unfold emitSubB2PushDigestLimbs at hcode hlen; dsimp only at hcode hlen
  have hLA : ∀ a, (emitLoadAbs a).length = 3 := fun _ => by simp [emitLoadAbs, emitSetReg]
  have hSA : ∀ a, (emitStoreAbs a).length = 3 := fun _ => by simp [emitStoreAbs, emitSetReg]
  have hSR0 : ∀ a, (emitStoreR0Abs a).length = 5 := fun _ => by simp [emitStoreR0Abs, emitStoreAbs, emitSetReg]
  have ⟨p21, hcDone, l21⟩ := codeAt_peel_r hcode hlen (nx := 77) (ny := 10) emitPopRaAndRet_len
  have ⟨p20, hcJmp, l20⟩ := codeAt_peel_r p21 l21 (nx := 76) (ny := 1) rfl
  have ⟨p19, hcSt10b, l19⟩ := codeAt_peel_r p20 l20 (nx := 71) (ny := 5) (hSR0 _)
  have ⟨p18, hcAdd1, l18⟩ := codeAt_peel_r p19 l19 (nx := 70) (ny := 1) rfl
  have ⟨p17, hcLd10b, l17⟩ := codeAt_peel_r p18 l18 (nx := 67) (ny := 3) (hLA _)
  have ⟨p16, hcJal, l16⟩ := codeAt_peel_r p17 l17 (nx := 66) (ny := 1) rfl
  have ⟨p15, hcStA0, l15⟩ := codeAt_peel_r p16 l16 (nx := 63) (ny := 3) (hSA _)
  have ⟨p14, hcPack, l14⟩ := codeAt_peel_r p15 l15 (nx := 61) (ny := 2) rfl
  have ⟨p13, hcLd8, l13⟩ := codeAt_peel_r p14 l14 (nx := 58) (ny := 3) (hLA _)
  have ⟨p12, hcLo3, l12⟩ := codeAt_peel_r p13 l13 (nx := 55) (ny := 3) rfl
  have ⟨p11, hcLd9, l11⟩ := codeAt_peel_r p12 l12 (nx := 52) (ny := 3) (hLA _)
  have ⟨p10, hcSt8, l10⟩ := codeAt_peel_r p11 l11 (nx := 49) (ny := 3) (hSA _)
  have ⟨p9, hcHi3, l9⟩ := codeAt_peel_r p10 l10 (nx := 46) (ny := 3) rfl
  have ⟨p8, hcSt9, l8⟩ := codeAt_peel_r p9 l9 (nx := 41) (ny := 5) (hSR0 _)
  have ⟨p7, hcAddR2, l7⟩ := codeAt_peel_r p8 l8 (nx := 40) (ny := 1) rfl
  have ⟨p6, hcLd11, l6⟩ := codeAt_peel_r p7 l7 (nx := 37) (ny := 3) (hLA _)
  have ⟨p5, hcSc2, l5⟩ := codeAt_peel_r p6 l6 (nx := 35) (ny := 2) rfl
  have ⟨p4, hcBeq8, l4⟩ := codeAt_peel_r p5 l5 (nx := 31) (ny := 4) rfl
  have ⟨p3, hcLd10a, l3⟩ := codeAt_peel_r p4 l4 (nx := 28) (ny := 3) (hLA _)
  have ⟨p2, hcSt10a, l2⟩ := codeAt_peel_r p3 l3 (nx := 23) (ny := 5) (hSR0 _)
  have ⟨p1, hcM0, l1⟩ := codeAt_peel_r p2 l2 (nx := 22) (ny := 1) rfl
  have ⟨p0, hcSt11, l0⟩ := codeAt_peel_r p1 l1 (nx := 17) (ny := 5) (hSR0 _)
  have ⟨hcPushRa, hcLdA0, _⟩ := codeAt_peel_r p0 l0 (nx := 14) (ny := 3) (hLA _)
  clear hcode hlen p21 l21 p20 l20 p19 l19 p18 l18 p17 l17 p16 l16 p15 l15 p14 l14 p13 l13 p12 l12
    p11 l11 p10 l10 p9 l9 p8 l8 p7 l7 p6 l6 p5 l5 p4 l4 p3 l3 p2 l2 p1 l1 p0 l0 hLA hSA hSR0
  obtain ⟨fp0, stp0, hfp0, hsp0, hpcp0, hqp0, hrunp0⟩ :=
    exec_emitPushRa_at (pc := pc) (sp := sp) (retPc := retPc) hspLo (by omega) hcPushRa fuel st0 hpc ⟨hr3, hSP⟩ hrun0
  obtain ⟨fp1, stp1, hfp1, hsp1, hpcp1, hqp1, hrunp1⟩ := exec_emitLoadAbs (by rw [gl_order_val]; decide) hcLdA0 fp0 stp0 hpcp0 trivial hrunp0
  obtain ⟨fp2, stp2, hfp2, hsp2, hpcp2, hqp2, hrunp2⟩ := exec_emitStoreR0Abs (by rw [gl_order_val]; decide) hcSt11 fp1 stp1 hpcp1 trivial hrunp1
  obtain ⟨fp3, stp3, hfp3, hsp3, hpcp3, hqp3, hrunp3⟩ := exec_moviNat 0 (codeAt_head hcM0) fp2 stp2 hpcp2 trivial hrunp2
  obtain ⟨fp4, stp4, hfp4, hsp4, hpcp4, hqp4, hrunp4⟩ := exec_emitStoreR0Abs (by rw [gl_order_val]; decide) hcSt10a fp3 stp3 hpcp3 trivial hrunp3
  have hmp4 : stp4.mem = memWrite (memWrite (memWrite (memWrite st0.mem
      Ram.SP (GoldilocksExt5.embed (Goldilocks.ofNat (sp + 1))))
      sp (GoldilocksExt5.embed (Goldilocks.ofNat retPc)))
      StdRam.S11 (GoldilocksExt5.embed (Goldilocks.ofNat base)))
      StdRam.S10 (GoldilocksExt5.embed (Goldilocks.ofNat 0)) := by
    have hneArgSp : Ram.ARG0 ≠ sp := (callStack_ne_pd hspLo (by omega) (by decide)).2
    simp only [hqp4, hqp3, hqp2, hqp1, hqp0, memWrite_ne hneArgSp, memWrite_ne (show Ram.ARG0 ≠ Ram.SP by decide), hArg0, GoldilocksExt5.embed]
  let LInv : VmState → Prop := fun st =>
    ∃ k : Nat, k ≤ 8 ∧
      st.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat (sp + 1)) ∧
      st.mem sp = GoldilocksExt5.embed (Goldilocks.ofNat retPc) ∧
      st.mem StdRam.S11 = GoldilocksExt5.embed (Goldilocks.ofNat base) ∧
      st.mem StdRam.S10 = GoldilocksExt5.embed (Goldilocks.ofNat k) ∧
      (st.mem Ram.B2_NEXT_H).c0.toNat ≤ (st0.mem Ram.B2_NEXT_H).c0.toNat + 208 * k ∧
      B2StreamInv tape st.mem domId (bs ++ digPrefBytes d k) ∧
      MemAgreeOn (fun a => ¬ B2PushFootprint sp a) st0.mem st.mem
  let LDone : VmState → Prop := fun st =>
    st.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat (sp + 1)) ∧
    st.mem sp = GoldilocksExt5.embed (Goldilocks.ofNat retPc) ∧
    (st.mem Ram.B2_NEXT_H).c0.toNat ≤ (st0.mem Ram.B2_NEXT_H).c0.toNat + 8 * 208 ∧
    B2StreamInv tape st.mem domId (bs ++ d.toBytes.data.toList) ∧
    MemAgreeOn (fun a => ¬ B2PushFootprint sp a) st0.mem st.mem
  have hStep : ∀ (f : Nat) (st : VmState),
      st.pc = pc + 28 → LInv st →
      runMicroVmFuel prog pubIo memSize tape f st = some true →
      (∃ f' st', f' ≤ f ∧ st.step ≤ st'.step ∧ st'.pc = pc + 77 ∧ LDone st' ∧
        runMicroVmFuel prog pubIo memSize tape f' st' = some true) ∨
      (∃ f' st', f' < f ∧ st.step < st'.step ∧ st'.pc = pc + 28 ∧ LInv st' ∧
        (∀ stEnd, LDone stEnd → LDone stEnd) ∧
        runMicroVmFuel prog pubIo memSize tape f' st' = some true) := by
    intro f st hpcL ⟨k, hkLe, hSPL, hSpL, hS11L, hS10L, hBL, hInvL, hFrL⟩ hrunL
    obtain ⟨fa0, sta0, hfa0, hsa0, hpca0, hqa0, hruna0⟩ := exec_emitLoadAbs (by rw [gl_order_val]; decide) hcLd10a f st hpcL trivial hrunL
    obtain ⟨fa1, sta1, hfa1, hsa1, hruna1, hbr8⟩ :=
      exec_emitBeqImm_split (pc := pc + 31) (val := 8) (target := pc + 77)
        (by clear * - hpcOrd; omega) hcBeq8 (by clear * - hpca0; omega) hruna0
    rcases hbr8 with ⟨hkEq8, hsta1⟩ | ⟨hkNe8, hsta1⟩
    · rw [hqa0, hS10L] at hkEq8
      have hk8 : k = 8 := gl_ofNat_inj_of_lt (by rw [gl_order_val]; omega) (by rw [gl_order_val]; decide) hkEq8
      subst hk8
      have hma1 : sta1.mem = st.mem := by rw [hsta1, hqa0]
      exact Or.inl ⟨fa1, sta1, by clear * - hfa0 hfa1; omega, by clear * - hsa0 hsa1; omega,
        by rw [hsta1], ⟨by rw [hma1, hSPL], by rw [hma1, hSpL], by rw [hma1]; omega,
        by rw [hma1, ← digPrefBytes_eight d]; exact hInvL, fun a ha => by rw [hma1, hFrL a ha]⟩, hruna1⟩
    · rw [hqa0, hS10L] at hkNe8
      have hkLt : k < 8 := by
        by_contra hge
        have : k = 8 := by omega
        exact hkNe8 (by simp only [this, GoldilocksExt5.embed])
      have hma1 : sta1.r0 = Goldilocks.ofNat k ∧ sta1.mem = st.mem := by rw [hsta1, hqa0, hS10L]; exact ⟨rfl, rfl⟩
      obtain ⟨fe3, ste3, hfe3, hse3, hpce3, hSPe, hSpe, hS11e, hS10e, hBe, hInve, hFre, hrune3⟩ :=
        exec_pushDig_body (pc := pc) (pushU32WordPc := pushU32WordPc) (flushPc := flushPc)
          (pushBytePc := pushBytePc) (zeroPc := zeroPc) (feed8Pc := feed8Pc) (feed5Pc := feed5Pc)
          (retPc := retPc) (sp := sp) (domId := domId) (base := base) (k := k) (d := d) (bs := bs)
          hpcOrd hpuwOrd hpbOrd hflushOrd hzOrd hf8Ord hf5Ord hbaseOrd hspLo hspHi hLen hbaseDisj hkLt
          hcSc2 hcLd11 hcAddR2 hcSt9 hcHi3 hcSt8 hcLd9 hcLo3 hcLd8 hcPack hcStA0 hcJal hcLd10b hcAdd1 hcSt10b hcJmp
          hPUW hPB hFlush hZero hFeed8 hFeed5
          (by rw [hsta1]) hma1.1 (by rw [hma1.2, hSPL]) (by rw [hma1.2, hSpL])
          (by rw [hma1.2, hS11L]) (by rw [hma1.2, hS10L])
          (by rw [hma1.2]; clear * - hhOrd hBL hkLt; omega)
          hDig (by rw [hma1.2]; exact hInvL) (fun a ha => by rw [hma1.2, hFrL a ha]) hruna1
      rw [hma1.2] at hBe
      exact Or.inr ⟨fe3, ste3, by clear * - hfa0 hfa1 hfe3; omega, by clear * - hsa0 hsa1 hse3; omega,
        hpce3, ⟨k + 1, by omega, hSPe, hSpe, hS11e, hS10e, by clear * - hBL hBe; omega, hInve, hFre⟩,
        fun _ h => h, hrune3⟩
  have hInv0' : LInv stp4 := by
    refine ⟨0, by decide,
      by rw [hmp4, memWrite_ne (by decide), memWrite_ne (by decide), memWrite_ne (callStack_ne_pd hspLo (by omega) (by decide)).2, memWrite_same],
      by rw [hmp4, memWrite_ne (callStack_ne_pd hspLo (by omega) (by decide)).1, memWrite_ne (callStack_ne_pd hspLo (by omega) (by decide)).1, memWrite_same],
      by rw [hmp4, memWrite_ne (by decide), memWrite_same],
      by rw [hmp4, memWrite_same],
      by rw [hmp4, memWrite_ne (by decide), memWrite_ne (by decide), memWrite_ne (callStack_ne_pd hspLo (by omega) (by decide)).2, memWrite_ne (by decide)]; omega,
      by rw [digPrefBytes_zero, List.append_nil]
         exact b2StreamInv_congr_mem (fun a ha => by
           rw [hmp4, memWrite_ne (fun h => not_b2StreamFootprint_of_eq (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))) ha),
               memWrite_ne (fun h => not_b2StreamFootprint_of_eq (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))) ha),
               memWrite_ne (fun h => b2Stream_not_b2Push_sp hspLo (by omega) a h ha),
               memWrite_ne (fun h => not_b2StreamFootprint_of_eq (Or.inr (Or.inl h)) ha)]) hInv,
      fun a ha => by
        rw [hmp4, memWrite_ne (fun h => ha (Or.inr (Or.inr (Or.inr (Or.inl h))))),
            memWrite_ne (fun h => ha (Or.inr (Or.inr (Or.inr (Or.inr h))))),
            memWrite_ne (fun h => ha (Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))))),
            memWrite_ne (fun h => ha (Or.inl (Or.inl (Or.inr (Or.inr (Or.inl h))))))]⟩
  obtain ⟨fL, stL, hfL, hsL, hpcL, ⟨hSPL, hSpL, hBL, hInvL, hFrL⟩, hrunL⟩ :=
    execLeadsS_while (prog := prog) (pubIo := pubIo) (memSize := memSize) (tape := tape)
      (pcLoop := pc + 28) (pcExit := pc + 77) LInv (fun _ s => LDone s) hStep fp4 stp4 hpcp4 hInv0' hrunp4
  obtain ⟨fE, stE, hfE, hsE, hpcE, hqE, hrunE⟩ :=
    exec_emitPopRaAndRet_at (pc := pc + 77) (sp := sp) (retPc := retPc)
      hspLo (by omega) hret hcDone fL stL hpcL ⟨hSPL, by rw [hSpL]; rfl⟩ hrunL
  have hmE : stE.mem = memWrite stL.mem Ram.SP (GoldilocksExt5.embed (Goldilocks.ofNat sp)) := by rw [hqE]
  refine ⟨fE, stE,
    by clear * - hfp0 hfp1 hfp2 hfp3 hfp4 hfL hfE; omega,
    by clear * - hsp0 hsp1 hsp2 hsp3 hsp4 hsL hsE; omega,
    hpcE, ⟨by rw [hmE, memWrite_same],
    by rw [hmE, memWrite_ne (by decide)]; exact hBL,
    b2StreamInv_congr_mem (fun a ha => by rw [hmE, memWrite_ne (fun h => not_b2StreamFootprint_of_eq (Or.inr (Or.inl h)) ha)]) hInvL,
    fun a ha => by rw [hmE, memWrite_ne (fun h => ha (Or.inl (Or.inl (Or.inr (Or.inr (Or.inl h)))))), hFrL a ha]⟩, hrunE⟩

end PushDigestProofs

end Cryptix.CertiWHIR.Exec.Hop3Rom

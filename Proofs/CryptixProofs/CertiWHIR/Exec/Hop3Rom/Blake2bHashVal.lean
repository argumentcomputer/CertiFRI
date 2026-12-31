import CryptixProofs.CertiWHIR.Exec.Hop3Rom.Blake2bCore

/-!
# Certified Fast-Path `Val`-Slice `BLAKE2b-512` Hasher (`sub_b2_hash_val_slice`)

Certifies `vm_stdlib.rs::emit_sub_b2_hash_val_slice` (`295` instrs, exact `469e747` bytecode
at PC `23184..23479`), proving that ANY accepting execution hashes `mem[base .. base + n - 1]`
under `blake2bDomainH0 domId` into `RET0` with exact RFC 7693 equality:
`tape.b2Table (st1.mem Ram.RET0).c0.toNat = Blake2b.hashWithInit (blake2bDomainH0 domId) (pushValsBytes vals)`.

Immediate corollary (`exec_subB2HashValSlice_v7ClaimDigest64`): when `domId = 16` (`DOM_V7_VK`)
and `vals = claims.toList.flatMap Array.toList`, `RET0` equals `Hop3Air.v7ClaimDigest64 claims`!
-/

set_option autoImplicit false

namespace Cryptix.CertiWHIR.Exec.Hop3Rom

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Blake2b
  Cryptix.CertiFRI.P3.LittleEndian Cryptix.CertiFRI.P3.V7
  Cryptix.CertiFRI.P3.GoldilocksExt5
  Cryptix.CertiWHIR Cryptix.CertiWHIR.Ext5Air Cryptix.CertiWHIR.Blake2b512Air
  Cryptix.CertiWHIR.Hop4Air Cryptix.CertiWHIR.Hop3Air
  Cryptix.CertiWHIR.Exec.Ext5AirSound Cryptix.CertiWHIR.Exec.Hop4AirSound

section HashValSliceProof

variable {prog : Array VmInstr} {pubIo : PubIoMap} {memSize : Nat} {tape : VmTape}

/-- Memory footprint written by `sub_b2_hash_val_slice` (leaf: zero stack writes!). -/
def HvsFootprint (a : Nat) : Prop :=
  a = Ram.B2_NEXT_H ∨ a = Ram.RET0 ∨
  a = StdRam.S0 ∨ a = StdRam.S1 ∨ a = StdRam.S2 ∨ a = StdRam.S3 ∨ a = StdRam.S4 ∨
  a = StdRam.S5 ∨ a = StdRam.S6 ∨ a = StdRam.S7 ∨ a = StdRam.S8 ∨ a = StdRam.S9 ∨
  a = StdRam.S15

private theorem zero_add_hvs {a : Nat} (ha : a < 300) :
    ((Goldilocks.ofNat 0).add (Goldilocks.ofNat a)).toNat = a := by
  rw [gl_ofNat_zero, gl_zero_add, gl_toNat_ofNat_of_lt (by rw [gl_order_val]; omega)]

private theorem ofNat_toNat_hvs {a : Nat} (ha : a < 300) :
    (Goldilocks.ofNat a).toNat = a :=
  gl_toNat_ofNat_of_lt (by rw [gl_order_val]; omega)

/-- `O(1)` right-peel for Lean's left-associated `++` chains (`infixl:65`):
zero `List.append_assoc`, zero `whnf` on `xs`, and produces clean literal `pc + nx` offsets! -/
private theorem codeAt_peel_right {pc total nx ny : Nat} {xs ys : List VmInstr}
    (h : CodeAt prog pc (xs ++ ys)) (htot : (xs ++ ys).length = total)
    (hy : ys.length = ny) (hsub : nx + ny = total := by rfl) :
    CodeAt prog pc xs ∧ CodeAt prog (pc + nx) ys ∧ xs.length = nx := by
  have hx : xs.length = nx := by rw [List.length_append] at htot; omega
  refine ⟨fun i hi => by
      have h1 := h i (by rw [List.length_append]; omega)
      rwa [List.getElem_append_left hi] at h1,
    fun i hi => by
      have h1 := h (xs.length + i) (by rw [List.length_append]; omega)
      have hle : xs.length ≤ xs.length + i := Nat.le_add_right _ _
      simp only [List.getElem_append_right hle, Nat.add_sub_cancel_left] at h1
      simpa only [hx, Nat.add_assoc] using h1,
    hx⟩

/-- Helper: execute one unrolled `emitHvsFastPair p` (`p < 8`). -/
private theorem exec_emitHvsFastPair {pc p curPtr pid : Nat}
    (hp : p < 8)
    (hptrOrd : curPtr + 2 * p + 1 < Goldilocks.order)
    (hpidOrd : pid + 1 < Goldilocks.order)
    (hcode : CodeAt prog pc (emitHvsFastPair p)) :
    ExecLeadsP prog pubIo memSize tape pc
      (pc + ((if p > 0 then 2 else 0) + 8 + (if p < 7 then 2 else 0)))
      (fun st =>
        (p = 0 → st.r1 = Goldilocks.ofNat 0) ∧
        st.r3 = Goldilocks.ofNat pid ∧
        st.mem StdRam.S1 = GoldilocksExt5.embed (Goldilocks.ofNat curPtr))
      (fun st0 st1 =>
        tape.packTable pid =
          ((st0.mem (curPtr + 2 * p)).c0.val, (st0.mem (curPtr + 2 * p + 1)).c0.val) ∧
        st1.r3 = Goldilocks.ofNat (if p < 7 then pid + 1 else pid) ∧
        st1.mem = st0.mem) := by
  intro fuel st0 hpc ⟨hr1_0, hr3, hS1⟩ hrun0
  have hcodeR : CodeAt prog pc ((if p > 0 then emitSetReg 1 0 else []) ++
      ([insLoadMem StdRam.S1, insMovFromR0 1, insLoadMem (2 * p + 1), insMovFromR0 2,
        insLoadMem (2 * p), insMovFromR0 1, insMovToR0 3, insB2FeedValPair] ++
      (if p < 7 then [insAddi 1, insMovFromR0 3] else []))) := by
    simpa only [emitHvsFastPair, List.append_assoc] using hcode
  set pcM := pc + (if p > 0 then 2 else 0)
  have hpre : ∃ fm stm, fm ≤ fuel ∧ st0.step ≤ stm.step ∧ stm.pc = pcM ∧
      stm.r1 = Goldilocks.ofNat 0 ∧ stm.r3 = Goldilocks.ofNat pid ∧ stm.mem = st0.mem ∧
      CodeAt prog pcM
        ([insLoadMem StdRam.S1, insMovFromR0 1, insLoadMem (2 * p + 1), insMovFromR0 2,
          insLoadMem (2 * p), insMovFromR0 1, insMovToR0 3, insB2FeedValPair] ++
        (if p < 7 then [insAddi 1, insMovFromR0 3] else [])) ∧
      runMicroVmFuel prog pubIo memSize tape fm stm = some true := by
    by_cases hp0 : p > 0
    · have h' : CodeAt prog pc (emitSetReg 1 0 ++
          ([insLoadMem StdRam.S1, insMovFromR0 1, insLoadMem (2 * p + 1), insMovFromR0 2,
            insLoadMem (2 * p), insMovFromR0 1, insMovToR0 3, insB2FeedValPair] ++
          (if p < 7 then [insAddi 1, insMovFromR0 3] else []))) := by
        simpa only [hp0, ↓reduceIte] using hcodeR
      have ⟨hcS, hcRest⟩ := codeAt_split h' (n := 2)
      obtain ⟨fa, sta, hfa, hsa, hpca, hqa, hruna⟩ :=
        exec_emitSetReg_ne0 (dst := 1) (val := 0) (by decide) (by decide) hcS fuel st0 hpc trivial hrun0
      have hpcM : pcM = pc + 2 := by simp [pcM, hp0]
      exact ⟨fa, sta, Nat.le_of_lt hfa, Nat.le_of_lt hsa, by omega,
        by rw [hqa]; rfl, by rw [hqa]; exact hr3, by rw [hqa]; simp [VmState.setReg],
        by simpa only [hpcM] using hcRest, hruna⟩
    · have hpz : p = 0 := by omega
      have hpcM : pcM = pc := by simp [pcM, hp0]
      exact ⟨fuel, st0, Nat.le_refl _, Nat.le_refl _, by omega, hr1_0 hpz, hr3, rfl,
        by simpa only [hp0, ↓reduceIte, List.nil_append, hpcM] using hcodeR, hrun0⟩
  obtain ⟨fm, stm, hfm, hsm, hpcm, hmR1, hmR3, hmMem, hcMidTail, hrunm⟩ := hpre
  have ⟨hcMid8, hcEnd⟩ := codeAt_split hcMidTail (n := 8)
  have hAS1 := zero_add_hvs (a := StdRam.S1) (by decide)
  have hA2p1 : ((Goldilocks.ofNat curPtr).add (Goldilocks.ofNat (2 * p + 1))).toNat = curPtr + (2 * p + 1) := by
    rw [gl_add_ofNat_eq, gl_toNat_ofNat_of_lt (by omega)]
  have hA2p : ((Goldilocks.ofNat curPtr).add (Goldilocks.ofNat (2 * p))).toNat = curPtr + 2 * p := by
    rw [gl_add_ofNat_eq, gl_toNat_ofNat_of_lt (by omega)]
  obtain ⟨f1, st1, hf1, hs1, hpc1, ⟨_, hq1⟩, hrun1⟩ := exec_loadMem (codeAt_head hcMid8) fm stm hpcm trivial hrunm
  obtain ⟨f2, st2, hf2, hs2, hpc2, hq2, hrun2⟩ := exec_movFromR0 1 (by decide) (codeAt_head (codeAt_tail hcMid8)) f1 st1 hpc1 trivial hrun1
  obtain ⟨f3, st3, hf3, hs3, hpc3, ⟨_, hq3⟩, hrun3⟩ := exec_loadMem (codeAt_head (codeAt_tail (codeAt_tail hcMid8))) f2 st2 hpc2 trivial hrun2
  obtain ⟨f4, st4, hf4, hs4, hpc4, hq4, hrun4⟩ := exec_movFromR0 2 (by decide) (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hcMid8)))) f3 st3 hpc3 trivial hrun3
  have hs4_eq : st4.r1 = Goldilocks.ofNat curPtr ∧ st4.r2 = (st0.mem (curPtr + 2 * p + 1)).c0 ∧
      st4.r3 = Goldilocks.ofNat pid ∧ st4.mem = st0.mem := by
    rw [hq4, hq3, hq2, hq1]
    simp [VmState.setReg, GoldilocksExt5.embed, hmR1, hmR3, hmMem, hAS1, hS1, hA2p1, Nat.add_assoc]
  have hcM4 := codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hcMid8)))
  obtain ⟨f5, st5, hf5, hs5, hpc5, ⟨_, hq5⟩, hrun5⟩ := exec_loadMem (codeAt_head hcM4) f4 st4 hpc4 trivial hrun4
  obtain ⟨f6, st6, hf6, hs6, hpc6, hq6, hrun6⟩ := exec_movFromR0 1 (by decide) (codeAt_head (codeAt_tail hcM4)) f5 st5 hpc5 trivial hrun5
  obtain ⟨f7, st7, hf7, hs7, hpc7, hq7, hrun7⟩ := exec_movToR0 3 (by decide) (codeAt_head (codeAt_tail (codeAt_tail hcM4))) f6 st6 hpc6 trivial hrun6
  have hs7_eq : st7.r0 = Goldilocks.ofNat pid ∧ st7.r1 = (st0.mem (curPtr + 2 * p)).c0 ∧
      st7.r2 = (st0.mem (curPtr + 2 * p + 1)).c0 ∧ st7.r3 = Goldilocks.ofNat pid ∧ st7.mem = st0.mem := by
    rw [hq7, hq6, hq5]
    simp [VmState.setReg, VmState.getReg, hs4_eq.1, hs4_eq.2.1, hs4_eq.2.2.1, hs4_eq.2.2.2, hA2p]
  obtain ⟨f8, st8, hf8, hs8, hpc8, ⟨hpack, hq8⟩, hrun8⟩ :=
    exec_b2FeedValPair (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hcM4)))) f7 st7 hpc7 trivial hrun7
  have hpidNat : (Goldilocks.ofNat pid).toNat = pid := gl_toNat_ofNat_of_lt (by omega)
  have hvalEq : ∀ a : Goldilocks, a.toNat.toUInt64 = a.val := fun a => by
    apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    change a.toNat.toUInt64.toNat = a.val.toNat
    simp [Nat.toUInt64, Goldilocks.toNat]
  simp only [hs7_eq.1, hs7_eq.2.1, hs7_eq.2.2.1, hpidNat, hvalEq] at hpack
  by_cases hp7 : p < 7
  · have hcE2 : CodeAt prog (pcM + 8) [insAddi 1, insMovFromR0 3] := by
      simpa only [hp7, ↓reduceIte] using hcEnd
    obtain ⟨f9, st9, hf9, hs9, hpc9, hq9, hrun9⟩ :=
      exec_addi 1 (codeAt_head hcE2) f8 st8 (by clear * - hpc8; omega) trivial hrun8
    obtain ⟨f10, st10, hf10, hs10, hpc10, hq10, hrun10⟩ :=
      exec_movFromR0 3 (by decide) (codeAt_head (codeAt_tail hcE2)) f9 st9 hpc9 trivial hrun9
    refine ⟨f10, st10,
      by clear * - hfm hf1 hf2 hf3 hf4 hf5 hf6 hf7 hf8 hf9 hf10; omega,
      by clear * - hsm hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8 hs9 hs10; omega,
      by clear * - hpc10 hp7; dsimp only [pcM] at hpc10; by_cases hp0 : p > 0 <;>
        simp only [hp0, hp7, ↓reduceIte] at hpc10 ⊢ <;> omega,
      ⟨hpack, ?_, by rw [hq10, hq9, hq8, hs7_eq.2.2.2.2]; simp [VmState.setReg]⟩, hrun10⟩
    rw [hq10, hq9, hq8]; simp [VmState.setReg, hp7, hs7_eq.1, gl_add_ofNat_eq]
  · refine ⟨f8, st8,
      by clear * - hfm hf1 hf2 hf3 hf4 hf5 hf6 hf7 hf8; omega,
      by clear * - hsm hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8; omega,
      by clear * - hpc8 hp7; dsimp only [pcM] at hpc8; by_cases hp0 : p > 0 <;>
        simp only [hp0, hp7, ↓reduceIte] at hpc8 ⊢ <;> omega,
      ⟨hpack, by rw [hq8, hs7_eq.2.2.2.1]; simp [hp7], by rw [hq8, hs7_eq.2.2.2.2]⟩, hrun8⟩

/-- Helper: execute one word-read gadget (`w0` into `S8` or `w1` into `S9`) in the partial-block loop. -/
private theorem exec_hvs_readWord {pcW dstCell base blkIdx fed0 : Nat} {vals : List Goldilocks}
    {mem0 : Nat → GoldilocksExt5}
    (hWOrd : pcW + 24 < Goldilocks.order)
    (hdst : dstCell = StdRam.S8 ∨ dstCell = StdRam.S9)
    (hlen : 8 * vals.length < 2 ^ 32)
    (hblkLe : 16 * blkIdx ≤ vals.length)
    (hbaseOrd : base + vals.length + 16 < Goldilocks.order)
    (hbaseDisj : ∀ i < vals.length, ¬ HvsFootprint (base + i))
    (hVals : ∀ i (hi : i < vals.length), (mem0 (base + i)).c0 = vals[i]'hi)
    (hcW : CodeAt prog pcW
      [insLoadMem StdRam.S2, insBeq 1 (pcW + 21),
       insSubi 1, insExt5FromR0, insStoreMem StdRam.S2,
       insLoadMem StdRam.S4, insAddi 8, insExt5FromR0, insStoreMem StdRam.S4,
       insLoadMem StdRam.S1, insMovFromR0 3, insAddi 1, insExt5FromR0, insStoreMem StdRam.S1,
       insMovToR0 3, insMovFromR0 1, insLoadMem 0])
    (hcS : CodeAt prog (pcW + 17) (emitSetReg 1 0))
    (hcSt : CodeAt prog (pcW + 19) [insStoreMem dstCell, insJmp (pcW + 24)])
    (hcZ : CodeAt prog (pcW + 21) [insMoviNat 0, insExt5FromR0, insStoreMem dstCell])
    {f0 : Nat} {stW : VmState}
    (hpcW : stW.pc = pcW) (hr1W : stW.r1 = Goldilocks.ofNat 0)
    (hfedLe : fed0 ≤ vals.length - 16 * blkIdx)
    (hW1 : stW.mem StdRam.S1 = GoldilocksExt5.embed (Goldilocks.ofNat (base + 16 * blkIdx + fed0)))
    (hW2 : stW.mem StdRam.S2 = GoldilocksExt5.embed (Goldilocks.ofNat (vals.length - 16 * blkIdx - fed0)))
    (hW4 : stW.mem StdRam.S4 = GoldilocksExt5.embed (Goldilocks.ofNat (128 * blkIdx + 8 * fed0)))
    (hWFr : MemAgreeOn (fun a => ¬ HvsFootprint a) mem0 stW.mem)
    (hrunW : runMicroVmFuel prog pubIo memSize tape f0 stW = some true) :
    let rem := vals.length - 16 * blkIdx
    let fed1 := if fed0 < rem then fed0 + 1 else fed0
    let wVal : Goldilocks := if h : 16 * blkIdx + fed0 < vals.length then vals[16 * blkIdx + fed0]'h else Goldilocks.zero
    ∃ f1 stW1, f1 < f0 ∧ stW.step < stW1.step ∧ stW1.pc = pcW + 24 ∧
      stW1.r1 = Goldilocks.ofNat 0 ∧
      stW1.mem StdRam.S1 = GoldilocksExt5.embed (Goldilocks.ofNat (base + 16 * blkIdx + fed1)) ∧
      stW1.mem StdRam.S2 = GoldilocksExt5.embed (Goldilocks.ofNat (rem - fed1)) ∧
      stW1.mem StdRam.S4 = GoldilocksExt5.embed (Goldilocks.ofNat (128 * blkIdx + 8 * fed1)) ∧
      (stW1.mem dstCell).c0 = wVal ∧
      MemAgreeOn (fun a => a ≠ StdRam.S1 ∧ a ≠ StdRam.S2 ∧ a ≠ StdRam.S4 ∧ a ≠ dstCell) stW.mem stW1.mem ∧
      runMicroVmFuel prog pubIo memSize tape f1 stW1 = some true := by
  set rem := vals.length - 16 * blkIdx
  have hAS1 := zero_add_hvs (a := StdRam.S1) (by decide)
  have hAS2 := zero_add_hvs (a := StdRam.S2) (by decide)
  have hAS4 := zero_add_hvs (a := StdRam.S4) (by decide)
  have hAdst : ((Goldilocks.ofNat 0).add (Goldilocks.ofNat dstCell)).toNat = dstCell :=
    zero_add_hvs (by rcases hdst with rfl | rfl <;> decide)
  have ⟨hcL2, hrA⟩ := codeAt_split (show CodeAt prog pcW
      ([insLoadMem StdRam.S2, insBeq 1 (pcW + 21)] ++
       [insSubi 1, insExt5FromR0, insStoreMem StdRam.S2,
        insLoadMem StdRam.S4, insAddi 8, insExt5FromR0, insStoreMem StdRam.S4,
        insLoadMem StdRam.S1, insMovFromR0 3, insAddi 1, insExt5FromR0, insStoreMem StdRam.S1,
        insMovToR0 3, insMovFromR0 1, insLoadMem 0]) from hcW) (n := 2)
  have ⟨hcUp24, hcUp1L⟩ := codeAt_split (show CodeAt prog (pcW + 2)
      ([insSubi 1, insExt5FromR0, insStoreMem StdRam.S2,
        insLoadMem StdRam.S4, insAddi 8, insExt5FromR0, insStoreMem StdRam.S4] ++
       [insLoadMem StdRam.S1, insMovFromR0 3, insAddi 1, insExt5FromR0, insStoreMem StdRam.S1,
        insMovToR0 3, insMovFromR0 1, insLoadMem 0]) from hrA) (n := 7)
  obtain ⟨fw1, stw1, hfw1, hsw1, hpcw1, ⟨_, hqw1⟩, hrunw1⟩ := exec_loadMem (codeAt_head hcL2) f0 stW hpcW trivial hrunW
  have hsw1_eq : stw1.r0 = Goldilocks.ofNat (rem - fed0) ∧ stw1.r1 = Goldilocks.ofNat 0 ∧ stw1.mem = stW.mem := by
    rw [hqw1]; simp [hr1W, hAS2, hW2, GoldilocksExt5.embed]
  obtain ⟨fw2, stw2, hfw2, hsw2, hrunw2, hbrW⟩ :=
    exec_beq_split (rs := 1) (target := pcW + 21) (by decide) (by clear * - hWOrd; omega)
      (codeAt_head (codeAt_tail hcL2)) hpcw1 hrunw1
  rcases hbrW with ⟨hremZ, hstw2⟩ | ⟨hremNz, hstw2⟩
  · -- `rem - fed0 = 0`, jump to `pcW + 21`: store `0` into `dstCell`!
    simp only [VmState.getReg, hsw1_eq.1, hsw1_eq.2.1] at hremZ
    have hrz : rem - fed0 = 0 :=
      gl_ofNat_inj_of_lt (by rw [gl_order_val]; omega) (by rw [gl_order_val]; decide) hremZ
    have hnotlt : ¬ (fed0 < rem) := by omega
    have hnotltV : ¬ (16 * blkIdx + fed0 < vals.length) := by omega
    obtain ⟨fz1, stz1, hfz1, hsz1, hpcz1, hqz1, hrunz1⟩ :=
      exec_moviNat 0 (codeAt_head hcZ) fw2 stw2 (by rw [hstw2]) trivial hrunw2
    obtain ⟨fz2, stz2, hfz2, hsz2, hpcz2, hqz2, hrunz2⟩ :=
      exec_ext5FromR0 (codeAt_head (codeAt_tail hcZ)) fz1 stz1 hpcz1 trivial hrunz1
    obtain ⟨fz3, stz3, hfz3, hsz3, hpcz3, ⟨_, hqz3⟩, hrunz3⟩ :=
      exec_storeMem (codeAt_head (codeAt_tail (codeAt_tail hcZ))) fz2 stz2 hpcz2 trivial hrunz2
    have hmZ : stz3.r1 = Goldilocks.ofNat 0 ∧
        stz3.mem = memWrite stW.mem dstCell (GoldilocksExt5.embed (Goldilocks.ofNat 0)) := by
      rw [hqz3, hqz2, hqz1, hstw2]; simp [hsw1_eq.2.1, hsw1_eq.2.2, hAdst]
    have hne1 : StdRam.S1 ≠ dstCell := by rcases hdst with rfl | rfl <;> decide
    have hne2 : StdRam.S2 ≠ dstCell := by rcases hdst with rfl | rfl <;> decide
    have hne4 : StdRam.S4 ≠ dstCell := by rcases hdst with rfl | rfl <;> decide
    refine ⟨fz3, stz3, by clear * - hfw1 hfw2 hfz1 hfz2 hfz3; omega,
      by clear * - hsw1 hsw2 hsz1 hsz2 hsz3; omega, by clear * - hpcz3; omega,
      hmZ.1, ?_, ?_, ?_, ?_, ?_, hrunz3⟩
    · simp only [hnotlt, ↓reduceIte]; rw [hmZ.2, memWrite_ne hne1, hW1]
    · simp only [hnotlt, ↓reduceIte]; rw [hmZ.2, memWrite_ne hne2, hW2]
    · simp only [hnotlt, ↓reduceIte]; rw [hmZ.2, memWrite_ne hne4, hW4]
    · simp only [hnotltV, ↓reduceDIte]; rw [hmZ.2, memWrite_same]; rfl
    · intro a ha; rw [hmZ.2, memWrite_ne ha.2.2.2]
  · -- `fed0 < rem`: decrement `S2`, `S4 += 8`, load `mem[base + 16*blkIdx + fed0]`, `S1++`, store `dstCell`, jump `pcW + 24`!
    simp only [VmState.getReg, hsw1_eq.1, hsw1_eq.2.1] at hremNz
    have hfedLt : fed0 < rem := by
      by_contra hge; have hz : rem - fed0 = 0 := by omega
      exact hremNz (by rw [hz])
    have hvLt : 16 * blkIdx + fed0 < vals.length := by omega
    have hsub1 : (Goldilocks.ofNat (rem - fed0)).sub (Goldilocks.ofNat 1) = Goldilocks.ofNat (rem - (fed0 + 1)) := by
      apply toZMod_injective; rw [gl_toZMod_sub, toZMod_ofNat, toZMod_ofNat, toZMod_ofNat]
      have : (rem - (fed0 + 1)) + 1 = rem - fed0 := by omega
      rw [← this, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    obtain ⟨fu1, stu1, hfu1, hsu1, hpcu1, hqu1, hrunu1⟩ := exec_subi 1 (codeAt_head hcUp24) fw2 stw2 (by rw [hstw2]) trivial hrunw2
    obtain ⟨fu2, stu2, hfu2, hsu2, hpcu2, hqu2, hrunu2⟩ := exec_ext5FromR0 (codeAt_head (codeAt_tail hcUp24)) fu1 stu1 hpcu1 trivial hrunu1
    obtain ⟨fu3, stu3, hfu3, hsu3, hpcu3, ⟨_, hqu3⟩, hrunu3⟩ := exec_storeMem (codeAt_head (codeAt_tail (codeAt_tail hcUp24))) fu2 stu2 hpcu2 trivial hrunu2
    obtain ⟨fu4, stu4, hfu4, hsu4, hpcu4, ⟨_, hqu4⟩, hrunu4⟩ := exec_loadMem (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hcUp24)))) fu3 stu3 hpcu3 trivial hrunu3
    obtain ⟨fu5, stu5, hfu5, hsu5, hpcu5, hqu5, hrunu5⟩ := exec_addi 8 (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hcUp24))))) fu4 stu4 hpcu4 trivial hrunu4
    obtain ⟨fu6, stu6, hfu6, hsu6, hpcu6, hqu6, hrunu6⟩ := exec_ext5FromR0 (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hcUp24)))))) fu5 stu5 hpcu5 trivial hrunu5
    obtain ⟨fu7, stu7, hfu7, hsu7, hpcu7, ⟨_, hqu7⟩, hrunu7⟩ := exec_storeMem (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hcUp24))))))) fu6 stu6 hpcu6 trivial hrunu6
    have hsu7_eq : stu7.r1 = Goldilocks.ofNat 0 ∧
        stu7.mem = memWrite (memWrite stW.mem
          StdRam.S2 (GoldilocksExt5.embed (Goldilocks.ofNat (rem - (fed0 + 1)))))
          StdRam.S4 (GoldilocksExt5.embed (Goldilocks.ofNat (128 * blkIdx + 8 * (fed0 + 1)))) := by
      have hsu3 : stu3.r1 = Goldilocks.ofNat 0 ∧
          stu3.mem = memWrite stW.mem StdRam.S2 (GoldilocksExt5.embed (Goldilocks.ofNat (rem - (fed0 + 1)))) := by
        rw [hqu3, hqu2, hqu1, hstw2]; simp [hsw1_eq.1, hsw1_eq.2.1, hsw1_eq.2.2, hAS2, hsub1]
      have h8 : (Goldilocks.ofNat (128 * blkIdx + 8 * fed0)).add (Goldilocks.ofNat 8) =
          Goldilocks.ofNat (128 * blkIdx + 8 * (fed0 + 1)) := by
        simpa [Nat.mul_add, Nat.add_assoc] using gl_add_ofNat_eq (128 * blkIdx + 8 * fed0) 8
      rw [hqu7, hqu6, hqu5, hqu4]
      simp [hsu3.1, hsu3.2, hAS4, memWrite_ne (show StdRam.S4 ≠ StdRam.S2 by decide), hW4, GoldilocksExt5.embed, h8]
    obtain ⟨fv1, stv1, hfv1, hsv1, hpcv1, ⟨_, hqv1⟩, hrunv1⟩ := exec_loadMem (codeAt_head hcUp1L) fu7 stu7 (by clear * - hpcu7; omega) trivial hrunu7
    obtain ⟨fv2, stv2, hfv2, hsv2, hpcv2, hqv2, hrunv2⟩ := exec_movFromR0 3 (by decide) (codeAt_head (codeAt_tail hcUp1L)) fv1 stv1 hpcv1 trivial hrunv1
    obtain ⟨fv3, stv3, hfv3, hsv3, hpcv3, hqv3, hrunv3⟩ := exec_addi 1 (codeAt_head (codeAt_tail (codeAt_tail hcUp1L))) fv2 stv2 hpcv2 trivial hrunv2
    obtain ⟨fv4, stv4, hfv4, hsv4, hpcv4, hqv4, hrunv4⟩ := exec_ext5FromR0 (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hcUp1L)))) fv3 stv3 hpcv3 trivial hrunv3
    obtain ⟨fv5, stv5, hfv5, hsv5, hpcv5, ⟨_, hqv5⟩, hrunv5⟩ := exec_storeMem (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hcUp1L))))) fv4 stv4 hpcv4 trivial hrunv4
    have hsv5_eq : stv5.r3 = Goldilocks.ofNat (base + 16 * blkIdx + fed0) ∧
        stv5.mem = memWrite stu7.mem StdRam.S1 (GoldilocksExt5.embed (Goldilocks.ofNat (base + 16 * blkIdx + (fed0 + 1)))) := by
      rw [hqv5, hqv4, hqv3, hqv2, hqv1]
      simp [VmState.setReg, hsu7_eq.1, hsu7_eq.2, ofNat_toNat_hvs (a := StdRam.S1) (by decide),
        memWrite_ne (show StdRam.S1 ≠ StdRam.S4 by decide),
        memWrite_ne (show StdRam.S1 ≠ StdRam.S2 by decide), hW1, GoldilocksExt5.embed,
        gl_add_ofNat_eq, Nat.add_assoc]
    have hcL3 := codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hcUp1L))))
    obtain ⟨fv6, stv6, hfv6, hsv6, hpcv6, hqv6, hrunv6⟩ := exec_movToR0 3 (by decide) (codeAt_head hcL3) fv5 stv5 hpcv5 trivial hrunv5
    obtain ⟨fv7, stv7, hfv7, hsv7, hpcv7, hqv7, hrunv7⟩ := exec_movFromR0 1 (by decide) (codeAt_head (codeAt_tail hcL3)) fv6 stv6 hpcv6 trivial hrunv6
    obtain ⟨fv8, stv8, hfv8, hsv8, hpcv8, ⟨_, hqv8⟩, hrunv8⟩ := exec_loadMem (codeAt_head (codeAt_tail (codeAt_tail hcL3))) fv7 stv7 hpcv7 trivial hrunv7
    obtain ⟨fv9, stv9, hfv9, hsv9, hpcv9, hqv9, hrunv9⟩ :=
      exec_emitSetReg_ne0 (pc := pcW + 17) (dst := 1) (val := 0) (by decide) (by decide) hcS fv8 stv8 (by clear * - hpcv8; omega) trivial hrunv8
    obtain ⟨fv10, stv10, hfv10, hsv10, hpcv10, ⟨_, hqv10⟩, hrunv10⟩ := exec_storeMem (codeAt_head hcSt) fv9 stv9 hpcv9 trivial hrunv9
    obtain ⟨fv11, stv11, hfv11, hsv11, hpcv11, hqv11, hrunv11⟩ :=
      exec_jmp (pc := pcW + 20) (target := pcW + 24) hWOrd (codeAt_head (codeAt_tail hcSt)) fv10 stv10 hpcv10 trivial hrunv10
    have hptr0 : ((Goldilocks.ofNat (base + 16 * blkIdx + fed0)).add (Goldilocks.ofNat 0)).toNat = base + 16 * blkIdx + fed0 := by
      rw [gl_ofNat_zero, gl_add_zero, gl_toNat_ofNat_of_lt (by omega)]
    have hmemV : (stv5.mem (base + 16 * blkIdx + fed0)).c0 = vals[16 * blkIdx + fed0]'hvLt := by
      have hnf := hbaseDisj (16 * blkIdx + fed0) hvLt
      have hne : base + 16 * blkIdx + fed0 ≠ StdRam.S1 ∧ base + 16 * blkIdx + fed0 ≠ StdRam.S4 ∧
          base + 16 * blkIdx + fed0 ≠ StdRam.S2 := by
        unfold HvsFootprint at hnf
        rw [Nat.add_assoc] at *
        exact ⟨fun h => hnf (by simp [h]), fun h => hnf (by simp [h]), fun h => hnf (by simp [h])⟩
      rw [hsv5_eq.2, memWrite_ne hne.1, hsu7_eq.2, memWrite_ne hne.2.1, memWrite_ne hne.2.2,
          Nat.add_assoc, hWFr _ hnf, hVals _ hvLt]
    have hm11 : stv11.r1 = Goldilocks.ofNat 0 ∧
        stv11.mem = memWrite (memWrite (memWrite (memWrite stW.mem
          StdRam.S2 (GoldilocksExt5.embed (Goldilocks.ofNat (rem - (fed0 + 1)))))
          StdRam.S4 (GoldilocksExt5.embed (Goldilocks.ofNat (128 * blkIdx + 8 * (fed0 + 1)))))
          StdRam.S1 (GoldilocksExt5.embed (Goldilocks.ofNat (base + 16 * blkIdx + (fed0 + 1)))))
          dstCell (stv5.mem (base + 16 * blkIdx + fed0)) := by
      have hsv8 : stv8.e = stv5.mem (base + 16 * blkIdx + fed0) ∧ stv8.mem = stv5.mem := by
        rw [hqv8, hqv7, hqv6]; simp [VmState.setReg, VmState.getReg, hsv5_eq.1, hptr0]
      rw [hqv11, hqv10, hqv9]; simp [VmState.setReg, hsv8.1, hsv8.2, hAdst, hsv5_eq.2, hsu7_eq.2]
    have hne1 : StdRam.S1 ≠ dstCell := by rcases hdst with rfl | rfl <;> decide
    have hne2 : StdRam.S2 ≠ dstCell := by rcases hdst with rfl | rfl <;> decide
    have hne4 : StdRam.S4 ≠ dstCell := by rcases hdst with rfl | rfl <;> decide
    refine ⟨fv11, stv11,
      by clear * - hfw1 hfw2 hfu1 hfu2 hfu3 hfu4 hfu5 hfu6 hfu7 hfv1 hfv2 hfv3 hfv4 hfv5 hfv6 hfv7 hfv8 hfv9 hfv10 hfv11; omega,
      by clear * - hsw1 hsw2 hsu1 hsu2 hsu3 hsu4 hsu5 hsu6 hsu7 hsv1 hsv2 hsv3 hsv4 hsv5 hsv6 hsv7 hsv8 hsv9 hsv10 hsv11; omega,
      hpcv11, hm11.1, ?_, ?_, ?_, ?_, ?_, hrunv11⟩
    · simp only [hfedLt, ↓reduceIte]; rw [hm11.2, memWrite_ne hne1, memWrite_same]
    · simp only [hfedLt, ↓reduceIte]; rw [hm11.2, memWrite_ne hne2, memWrite_ne (by decide), memWrite_ne (by decide), memWrite_same]
    · simp only [hfedLt, ↓reduceIte]; rw [hm11.2, memWrite_ne hne4, memWrite_ne (by decide), memWrite_same]
    · simp only [hvLt, ↓reduceDIte]; rw [hm11.2, memWrite_same, hmemV]
    · intro a ⟨h1, h2, h4, hd⟩
      rw [hm11.2, memWrite_ne hd, memWrite_ne h1, memWrite_ne h4, memWrite_ne h2]

/-- Helper: execute the partial-block 8-pair loop (`pc + 146 .. pc + 220`) when `rem < 16`. -/
private theorem exec_hvs_partialPath {pc retPc base blkIdx : Nat} {hCur : Goldilocks}
    {vals : List Goldilocks} {mem0 : Nat → GoldilocksExt5} {stS0 stS3 : GoldilocksExt5}
    (hpcOrd : pc + 295 < Goldilocks.order)
    (hlen : 8 * vals.length < 2 ^ 32)
    (hblkLe : 16 * blkIdx ≤ vals.length)
    (hremLt16 : vals.length - 16 * blkIdx < 16)
    (hbaseOrd : base + vals.length + 16 < Goldilocks.order)
    (hhCurOrd : 8 * hCur.toNat + 8 < Goldilocks.order)
    (hbaseDisj : ∀ i < vals.length, ¬ HvsFootprint (base + i))
    (hVals : ∀ i (hi : i < vals.length), (mem0 (base + i)).c0 = vals[i]'hi)
    (hcPI0 : CodeAt prog (pc + 146) (emitSetReg 1 0))
    (hcPI3 : CodeAt prog (pc + 148) [insMoviNat 0, insExt5FromR0, insStoreMem StdRam.S7])
    (hcPH0 : CodeAt prog (pc + 151) (emitSetReg 1 0))
    (hcPH4 : CodeAt prog (pc + 153) [insLoadMem StdRam.S7, insMovFromR0 2, insMoviNat 8, insBeq 2 (pc + 220)])
    (hcW0 : CodeAt prog (pc + 157)
      [insLoadMem StdRam.S2, insBeq 1 (pc + 178),
       insSubi 1, insExt5FromR0, insStoreMem StdRam.S2,
       insLoadMem StdRam.S4, insAddi 8, insExt5FromR0, insStoreMem StdRam.S4,
       insLoadMem StdRam.S1, insMovFromR0 3, insAddi 1, insExt5FromR0, insStoreMem StdRam.S1,
       insMovToR0 3, insMovFromR0 1, insLoadMem 0])
    (hcW0S : CodeAt prog (pc + 174) (emitSetReg 1 0))
    (hcW0St : CodeAt prog (pc + 176) [insStoreMem StdRam.S8, insJmp (pc + 181)])
    (hcW0Z : CodeAt prog (pc + 178) [insMoviNat 0, insExt5FromR0, insStoreMem StdRam.S8])
    (hcW1 : CodeAt prog (pc + 181)
      [insLoadMem StdRam.S2, insBeq 1 (pc + 202),
       insSubi 1, insExt5FromR0, insStoreMem StdRam.S2,
       insLoadMem StdRam.S4, insAddi 8, insExt5FromR0, insStoreMem StdRam.S4,
       insLoadMem StdRam.S1, insMovFromR0 3, insAddi 1, insExt5FromR0, insStoreMem StdRam.S1,
       insMovToR0 3, insMovFromR0 1, insLoadMem 0])
    (hcW1S : CodeAt prog (pc + 198) (emitSetReg 1 0))
    (hcW1St : CodeAt prog (pc + 200) [insStoreMem StdRam.S9, insJmp (pc + 205)])
    (hcW1Z : CodeAt prog (pc + 202) [insMoviNat 0, insExt5FromR0, insStoreMem StdRam.S9])
    (hcFeedP : CodeAt prog (pc + 205)
      [insLoadMem StdRam.S7, insMovFromR0 2, insAddi 1, insExt5FromR0, insStoreMem StdRam.S7,
       insLoadMem StdRam.S6, insAddR 2, insMovFromR0 3,
       insLoadMem StdRam.S9, insMovFromR0 2,
       insLoadMem StdRam.S8, insMovFromR0 1,
       insMovToR0 3, insB2FeedValPair, insJmp (pc + 151)])
    {fK : Nat} {stK : VmState}
    (hpcK : stK.pc = pc + 146)
    (hKS15 : stK.mem StdRam.S15 = GoldilocksExt5.embed (Goldilocks.ofNat retPc))
    (hKS0 : stK.mem StdRam.S0 = stS0)
    (hKS1 : stK.mem StdRam.S1 = GoldilocksExt5.embed (Goldilocks.ofNat (base + 16 * blkIdx)))
    (hKS2 : stK.mem StdRam.S2 = GoldilocksExt5.embed (Goldilocks.ofNat (vals.length - 16 * blkIdx)))
    (hKS3 : stK.mem StdRam.S3 = stS3)
    (hKS4 : stK.mem StdRam.S4 = GoldilocksExt5.embed (Goldilocks.ofNat (128 * blkIdx)))
    (hKS5 : stK.mem StdRam.S5 = GoldilocksExt5.embed hCur)
    (hKS6 : stK.mem StdRam.S6 = GoldilocksExt5.embed (Goldilocks.ofNat (8 * hCur.toNat)))
    (hKBN : stK.mem Ram.B2_NEXT_H = GoldilocksExt5.embed (hCur.add (Goldilocks.ofNat 26)))
    (hKFr : MemAgreeOn (fun a => ¬ HvsFootprint a) mem0 stK.mem)
    (hrunK : runMicroVmFuel prog pubIo memSize tape fK stK = some true) :
    let rem := vals.length - 16 * blkIdx
    ∃ fM stM, fM < fK ∧ stK.step < stM.step ∧ stM.pc = pc + 220 ∧
      stM.r1 = Goldilocks.ofNat 0 ∧
      packTableBlock tape.packTable hCur.toNat = bytesBlock (pushValsBytes vals) (128 * blkIdx) ∧
      stM.mem StdRam.S15 = GoldilocksExt5.embed (Goldilocks.ofNat retPc) ∧
      stM.mem StdRam.S0 = stS0 ∧
      stM.mem StdRam.S1 = GoldilocksExt5.embed (Goldilocks.ofNat (base + 16 * blkIdx + rem)) ∧
      stM.mem StdRam.S2 = GoldilocksExt5.embed (Goldilocks.ofNat 0) ∧
      stM.mem StdRam.S3 = stS3 ∧
      stM.mem StdRam.S4 = GoldilocksExt5.embed (Goldilocks.ofNat (128 * blkIdx + 8 * rem)) ∧
      stM.mem StdRam.S5 = GoldilocksExt5.embed hCur ∧
      stM.mem Ram.B2_NEXT_H = GoldilocksExt5.embed (hCur.add (Goldilocks.ofNat 26)) ∧
      MemAgreeOn (fun a => ¬ HvsFootprint a) mem0 stM.mem ∧
      runMicroVmFuel prog pubIo memSize tape fM stM = some true := by
  set rem := vals.length - 16 * blkIdx
  set blk := bytesBlock (pushValsBytes vals) (128 * blkIdx)
  have hAS6 := zero_add_hvs (a := StdRam.S6) (by decide)
  have hAS7 := zero_add_hvs (a := StdRam.S7) (by decide)
  have hAS8 := zero_add_hvs (a := StdRam.S8) (by decide)
  have hAS9 := zero_add_hvs (a := StdRam.S9) (by decide)
  obtain ⟨fa0, sta0, hfa0, hsa0, hpca0, hqa0, hruna0⟩ :=
    exec_emitSetReg_ne0 (pc := pc + 146) (dst := 1) (val := 0) (by decide) (by decide) hcPI0 fK stK hpcK trivial hrunK
  obtain ⟨fa1, sta1, hfa1, hsa1, hpca1, hqa1, hruna1⟩ := exec_moviNat 0 (codeAt_head hcPI3) fa0 sta0 hpca0 trivial hruna0
  obtain ⟨fa2, sta2, hfa2, hsa2, hpca2, hqa2, hruna2⟩ := exec_ext5FromR0 (codeAt_head (codeAt_tail hcPI3)) fa1 sta1 hpca1 trivial hruna1
  obtain ⟨fa3, sta3, hfa3, hsa3, hpca3, ⟨_, hqa3⟩, hruna3⟩ := exec_storeMem (codeAt_head (codeAt_tail (codeAt_tail hcPI3))) fa2 sta2 hpca2 trivial hruna2
  have hma3 : sta3.mem = memWrite stK.mem StdRam.S7 (GoldilocksExt5.embed (Goldilocks.ofNat 0)) := by
    rw [hqa3, hqa2, hqa1, hqa0]; simp [VmState.setReg, hAS7]
  let PInv : VmState → Prop := fun stP =>
    ∃ p : Nat, p ≤ 8 ∧
      let fed := min (2 * p) rem
      (∀ q < p, tape.packTable (8 * hCur.toNat + q) = (blockWord blk (2 * q), blockWord blk (2 * q + 1))) ∧
      stP.mem StdRam.S15 = GoldilocksExt5.embed (Goldilocks.ofNat retPc) ∧
      stP.mem StdRam.S0 = stS0 ∧
      stP.mem StdRam.S1 = GoldilocksExt5.embed (Goldilocks.ofNat (base + 16 * blkIdx + fed)) ∧
      stP.mem StdRam.S2 = GoldilocksExt5.embed (Goldilocks.ofNat (rem - fed)) ∧
      stP.mem StdRam.S3 = stS3 ∧
      stP.mem StdRam.S4 = GoldilocksExt5.embed (Goldilocks.ofNat (128 * blkIdx + 8 * fed)) ∧
      stP.mem StdRam.S5 = GoldilocksExt5.embed hCur ∧
      stP.mem StdRam.S6 = GoldilocksExt5.embed (Goldilocks.ofNat (8 * hCur.toNat)) ∧
      stP.mem StdRam.S7 = GoldilocksExt5.embed (Goldilocks.ofNat p) ∧
      stP.mem Ram.B2_NEXT_H = GoldilocksExt5.embed (hCur.add (Goldilocks.ofNat 26)) ∧
      MemAgreeOn (fun a => ¬ HvsFootprint a) mem0 stP.mem
  let PDone : VmState → Prop := fun stP =>
    stP.r1 = Goldilocks.ofNat 0 ∧
    packTableBlock tape.packTable hCur.toNat = blk ∧
    stP.mem StdRam.S15 = GoldilocksExt5.embed (Goldilocks.ofNat retPc) ∧
    stP.mem StdRam.S0 = stS0 ∧
    stP.mem StdRam.S1 = GoldilocksExt5.embed (Goldilocks.ofNat (base + 16 * blkIdx + rem)) ∧
    stP.mem StdRam.S2 = GoldilocksExt5.embed (Goldilocks.ofNat 0) ∧
    stP.mem StdRam.S3 = stS3 ∧
    stP.mem StdRam.S4 = GoldilocksExt5.embed (Goldilocks.ofNat (128 * blkIdx + 8 * rem)) ∧
    stP.mem StdRam.S5 = GoldilocksExt5.embed hCur ∧
    stP.mem Ram.B2_NEXT_H = GoldilocksExt5.embed (hCur.add (Goldilocks.ofNat 26)) ∧
    MemAgreeOn (fun a => ¬ HvsFootprint a) mem0 stP.mem
  have hpairStep : ∀ (fp : Nat) (stP : VmState),
      stP.pc = pc + 151 → PInv stP →
      runMicroVmFuel prog pubIo memSize tape fp stP = some true →
      (∃ fp' stP', fp' ≤ fp ∧ stP.step ≤ stP'.step ∧ stP'.pc = pc + 220 ∧ PDone stP' ∧
        runMicroVmFuel prog pubIo memSize tape fp' stP' = some true) ∨
      (∃ fp' stP', fp' < fp ∧ stP.step < stP'.step ∧ stP'.pc = pc + 151 ∧ PInv stP' ∧
        (∀ stEnd, PDone stEnd → PDone stEnd) ∧
        runMicroVmFuel prog pubIo memSize tape fp' stP' = some true) := by
    intro fp stP hpcP ⟨p, hpLe, hpTab, hPS15, hPS0, hPS1, hPS2, hPS3, hPS4, hPS5, hPS6, hPS7, hPBN, hPFr⟩ hrunP
    obtain ⟨fx0, stx0, hfx0, hsx0, hpcx0, hqx0, hrunx0⟩ :=
      exec_emitSetReg_ne0 (pc := pc + 151) (dst := 1) (val := 0) (by decide) (by decide) hcPH0 fp stP hpcP trivial hrunP
    obtain ⟨fx1, stx1, hfx1, hsx1, hpcx1, ⟨_, hqx1⟩, hrunx1⟩ := exec_loadMem (codeAt_head hcPH4) fx0 stx0 hpcx0 trivial hrunx0
    obtain ⟨fx2, stx2, hfx2, hsx2, hpcx2, hqx2, hrunx2⟩ := exec_movFromR0 2 (by decide) (codeAt_head (codeAt_tail hcPH4)) fx1 stx1 hpcx1 trivial hrunx1
    obtain ⟨fx3, stx3, hfx3, hsx3, hpcx3, hqx3, hrunx3⟩ := exec_moviNat 8 (codeAt_head (codeAt_tail (codeAt_tail hcPH4))) fx2 stx2 hpcx2 trivial hrunx2
    have hsx3_eq : stx3.r0 = Goldilocks.ofNat 8 ∧ stx3.r1 = Goldilocks.ofNat 0 ∧
        stx3.r2 = Goldilocks.ofNat p ∧ stx3.mem = stP.mem := by
      rw [hqx3, hqx2, hqx1, hqx0]; simp [VmState.setReg, hAS7, hPS7, GoldilocksExt5.embed]
    obtain ⟨fx4, stx4, hfx4, hsx4, hrunx4, hbrP⟩ :=
      exec_beq_split (rs := 2) (target := pc + 220) (by decide) (by clear * - hpcOrd; omega)
        (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hcPH4)))) hpcx3 hrunx3
    rcases hbrP with ⟨hpEq8, hstx4⟩ | ⟨hpNe8, hstx4⟩
    · simp only [VmState.getReg, hsx3_eq.1, hsx3_eq.2.2.1] at hpEq8
      have hp8 : p = 8 := (gl_ofNat_inj_of_lt (by rw [gl_order_val]; decide) (by rw [gl_order_val]; omega) hpEq8).symm
      subst hp8
      have hminEq : min (2 * 8) rem = rem := by omega
      have hmx4 : stx4.mem = stP.mem := by rw [hstx4, hsx3_eq.2.2.2]
      refine Or.inl ⟨fx4, stx4, by clear * - hfx0 hfx1 hfx2 hfx3 hfx4; omega,
        by clear * - hsx0 hsx1 hsx2 hsx3 hsx4; omega, by rw [hstx4], ?_, hrunx4⟩
      refine ⟨by rw [hstx4, hsx3_eq.2.1], packTableBlock_eq_of_pairs _ _ _ hpTab,
        by rw [hmx4, hPS15], by rw [hmx4, hPS0], by rw [hmx4, hPS1, hminEq],
        by rw [hmx4, hPS2, hminEq, Nat.sub_self], by rw [hmx4, hPS3],
        by rw [hmx4, hPS4, hminEq], by rw [hmx4, hPS5], by rw [hmx4, hPBN],
        fun a ha => by rw [hmx4, hPFr a ha]⟩
    · simp only [VmState.getReg, hsx3_eq.1, hsx3_eq.2.2.1] at hpNe8
      have hpLt8 : p < 8 := by
        by_contra hge
        have hp8 : p = 8 := by omega
        exact hpNe8 (by rw [hp8])
      set fed0 := min (2 * p) rem
      have hmx4 : stx4.mem = stP.mem := by rw [hstx4, hsx3_eq.2.2.2]
      obtain ⟨fy1, sty1, hfy1, hsy1, hpcy1, hy1R1, hy1S1, hy1S2, hy1S4, hy1W0, hy1Fr, hruny1⟩ :=
        exec_hvs_readWord (pcW := pc + 157) (dstCell := StdRam.S8) (base := base) (blkIdx := blkIdx)
          (fed0 := fed0) (vals := vals) (mem0 := mem0) (by clear * - hpcOrd; omega) (Or.inl rfl)
          hlen hblkLe hbaseOrd hbaseDisj hVals
          (by have h1 : pc + 157 + 21 = pc + 178 := by omega
              rw [h1]; exact hcW0)
          (codeAt_reidx (pc + 157 + 17) hcW0S (by clear * -; omega))
          (by have h1 : pc + 157 + 19 = pc + 176 := by omega
              have h2 : pc + 157 + 24 = pc + 181 := by omega
              rw [h1, h2]; exact hcW0St)
          (codeAt_reidx (pc + 157 + 21) hcW0Z (by clear * -; omega))
          (by rw [hstx4]) (by rw [hstx4, hsx3_eq.2.1]) (by omega)
          (by rw [hmx4, hPS1]) (by rw [hmx4, hPS2]) (by rw [hmx4, hPS4])
          (fun a ha => by rw [hmx4, hPFr a ha]) hrunx4
      set fed1 := if fed0 < rem then fed0 + 1 else fed0
      obtain ⟨fy2, sty2, hfy2, hsy2, hpcy2, hy2R1, hy2S1, hy2S2, hy2S4, hy2W1, hy2Fr, hruny2⟩ :=
        exec_hvs_readWord (pcW := pc + 181) (dstCell := StdRam.S9) (base := base) (blkIdx := blkIdx)
          (fed0 := fed1) (vals := vals) (mem0 := mem0) (by clear * - hpcOrd; omega) (Or.inr rfl)
          hlen hblkLe hbaseOrd hbaseDisj hVals
          (by have h1 : pc + 181 + 21 = pc + 202 := by omega
              rw [h1]; exact hcW1)
          (codeAt_reidx (pc + 181 + 17) hcW1S (by clear * -; omega))
          (by have h1 : pc + 181 + 19 = pc + 200 := by omega
              have h2 : pc + 181 + 24 = pc + 205 := by omega
              rw [h1, h2]; exact hcW1St)
          (codeAt_reidx (pc + 181 + 21) hcW1Z (by clear * -; omega))
          (by clear * - hpcy1; omega) hy1R1 (by dsimp only [fed1]; split <;> omega) hy1S1 hy1S2 hy1S4
          (fun a ha => by
            have hne : a ≠ StdRam.S1 ∧ a ≠ StdRam.S2 ∧ a ≠ StdRam.S4 ∧ a ≠ StdRam.S8 := by
              unfold HvsFootprint at ha
              exact ⟨fun h => ha (by simp [h]), fun h => ha (by simp [h]),
                fun h => ha (by simp [h]), fun h => ha (by simp [h])⟩
            rw [hy1Fr a hne, hmx4, hPFr a ha]) hruny1
      set fed2 := if fed1 < rem then fed1 + 1 else fed1
      have hfed2Eq : fed2 = min (2 * (p + 1)) rem := by
        dsimp only [fed2, fed1, fed0]; split
        · split <;> omega
        · omega
      have ⟨hcF5, hcF10⟩ := codeAt_split (show CodeAt prog (pc + 205)
          ([insLoadMem StdRam.S7, insMovFromR0 2, insAddi 1, insExt5FromR0, insStoreMem StdRam.S7] ++
          [insLoadMem StdRam.S6, insAddR 2, insMovFromR0 3, insLoadMem StdRam.S9, insMovFromR0 2,
           insLoadMem StdRam.S8, insMovFromR0 1, insMovToR0 3, insB2FeedValPair, insJmp (pc + 151)])
          from hcFeedP) (n := 5)
      have ⟨hcF5b, hcF5c⟩ := codeAt_split (show CodeAt prog (pc + 205 + 5)
          ([insLoadMem StdRam.S6, insAddR 2, insMovFromR0 3, insLoadMem StdRam.S9, insMovFromR0 2] ++
           [insLoadMem StdRam.S8, insMovFromR0 1, insMovToR0 3, insB2FeedValPair, insJmp (pc + 151)])
          from hcF10) (n := 5)
      have hKeepP : ∀ a, a ≠ StdRam.S1 → a ≠ StdRam.S2 → a ≠ StdRam.S4 → a ≠ StdRam.S8 → a ≠ StdRam.S9 →
          sty2.mem a = stP.mem a := fun a h1 h2 h4 h8 h9 => by
        rw [hy2Fr a ⟨h1, h2, h4, h9⟩, hy1Fr a ⟨h1, h2, h4, h8⟩, hmx4]
      have hY2_S7 : sty2.mem StdRam.S7 = GoldilocksExt5.embed (Goldilocks.ofNat p) := by
        rw [hKeepP _ (by decide) (by decide) (by decide) (by decide) (by decide), hPS7]
      have hY2_S6 : sty2.mem StdRam.S6 = GoldilocksExt5.embed (Goldilocks.ofNat (8 * hCur.toNat)) := by
        rw [hKeepP _ (by decide) (by decide) (by decide) (by decide) (by decide), hPS6]
      have hY2_S8 : (sty2.mem StdRam.S8).c0 =
          (if h : 16 * blkIdx + fed0 < vals.length then vals[16 * blkIdx + fed0]'h else Goldilocks.zero) := by
        rw [hy2Fr _ ⟨by decide, by decide, by decide, by decide⟩, hy1W0]
      obtain ⟨fz1, stz1, hfz1, hsz1, hpcz1, ⟨_, hqz1⟩, hrunz1⟩ := exec_loadMem (codeAt_head hcF5) fy2 sty2 (by clear * - hpcy2; omega) trivial hruny2
      obtain ⟨fz2, stz2, hfz2, hsz2, hpcz2, hqz2, hrunz2⟩ := exec_movFromR0 2 (by decide) (codeAt_head (codeAt_tail hcF5)) fz1 stz1 hpcz1 trivial hrunz1
      obtain ⟨fz3, stz3, hfz3, hsz3, hpcz3, hqz3, hrunz3⟩ := exec_addi 1 (codeAt_head (codeAt_tail (codeAt_tail hcF5))) fz2 stz2 hpcz2 trivial hrunz2
      obtain ⟨fz4, stz4, hfz4, hsz4, hpcz4, hqz4, hrunz4⟩ := exec_ext5FromR0 (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hcF5)))) fz3 stz3 hpcz3 trivial hrunz3
      obtain ⟨fz5, stz5, hfz5, hsz5, hpcz5, ⟨_, hqz5⟩, hrunz5⟩ := exec_storeMem (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hcF5))))) fz4 stz4 hpcz4 trivial hrunz4
      have hsz5_eq : stz5.r1 = Goldilocks.ofNat 0 ∧ stz5.r2 = Goldilocks.ofNat p ∧
          stz5.mem = memWrite sty2.mem StdRam.S7 (GoldilocksExt5.embed (Goldilocks.ofNat (p + 1))) := by
        rw [hqz5, hqz4, hqz3, hqz2, hqz1]
        simp [VmState.setReg, hy2R1, ofNat_toNat_hvs (a := StdRam.S7) (by decide), hY2_S7, GoldilocksExt5.embed, gl_add_ofNat_eq]
      obtain ⟨fz6, stz6, hfz6, hsz6, hpcz6, ⟨_, hqz6⟩, hrunz6⟩ := exec_loadMem (codeAt_head hcF5b) fz5 stz5 (by clear * - hpcz5; omega) trivial hrunz5
      obtain ⟨fz7, stz7, hfz7, hsz7, hpcz7, hqz7, hrunz7⟩ := exec_addR 2 (by decide) (codeAt_head (codeAt_tail hcF5b)) fz6 stz6 hpcz6 trivial hrunz6
      obtain ⟨fz8, stz8, hfz8, hsz8, hpcz8, hqz8, hrunz8⟩ := exec_movFromR0 3 (by decide) (codeAt_head (codeAt_tail (codeAt_tail hcF5b))) fz7 stz7 hpcz7 trivial hrunz7
      obtain ⟨fz9, stz9, hfz9, hsz9, hpcz9, ⟨_, hqz9⟩, hrunz9⟩ := exec_loadMem (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hcF5b)))) fz8 stz8 hpcz8 trivial hrunz8
      obtain ⟨fz10, stz10, hfz10, hsz10, hpcz10, hqz10, hrunz10⟩ := exec_movFromR0 2 (by decide) (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hcF5b))))) fz9 stz9 hpcz9 trivial hrunz9
      have hsz10_eq : stz10.r1 = Goldilocks.ofNat 0 ∧ stz10.r2 = (sty2.mem StdRam.S9).c0 ∧
          stz10.r3 = Goldilocks.ofNat (8 * hCur.toNat + p) ∧ stz10.mem = stz5.mem := by
        rw [hqz10, hqz9, hqz8, hqz7, hqz6]
        simp [VmState.setReg, VmState.getReg, hsz5_eq.1, hsz5_eq.2.1, hsz5_eq.2.2,
          ofNat_toNat_hvs (a := StdRam.S6) (by decide), ofNat_toNat_hvs (a := StdRam.S9) (by decide),
          memWrite_ne (show StdRam.S6 ≠ StdRam.S7 by decide),
          memWrite_ne (show StdRam.S9 ≠ StdRam.S7 by decide), hY2_S6, GoldilocksExt5.embed, gl_add_ofNat_eq]
      obtain ⟨fz11, stz11, hfz11, hsz11, hpcz11, ⟨_, hqz11⟩, hrunz11⟩ := exec_loadMem (codeAt_head hcF5c) fz10 stz10 (by clear * - hpcz10; omega) trivial hrunz10
      obtain ⟨fz12, stz12, hfz12, hsz12, hpcz12, hqz12, hrunz12⟩ := exec_movFromR0 1 (by decide) (codeAt_head (codeAt_tail hcF5c)) fz11 stz11 hpcz11 trivial hrunz11
      obtain ⟨fz13, stz13, hfz13, hsz13, hpcz13, hqz13, hrunz13⟩ := exec_movToR0 3 (by decide) (codeAt_head (codeAt_tail (codeAt_tail hcF5c))) fz12 stz12 hpcz12 trivial hrunz12
      have hsz13_eq : stz13.r0 = Goldilocks.ofNat (8 * hCur.toNat + p) ∧
          stz13.r1 = (sty2.mem StdRam.S8).c0 ∧ stz13.r2 = (sty2.mem StdRam.S9).c0 ∧
          stz13.mem = stz5.mem := by
        rw [hqz13, hqz12, hqz11]
        simp [VmState.setReg, VmState.getReg, hsz10_eq.1, hsz10_eq.2.1, hsz10_eq.2.2.1, hsz10_eq.2.2.2,
          hAS8, hsz5_eq.2.2, memWrite_ne (show StdRam.S8 ≠ StdRam.S7 by decide)]
      obtain ⟨fz14, stz14, hfz14, hsz14, hpcz14, ⟨hpackP, hqz14⟩, hrunz14⟩ :=
        exec_b2FeedValPair (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hcF5c)))) fz13 stz13 hpcz13 trivial hrunz13
      obtain ⟨fz15, stz15, hfz15, hsz15, hpcz15, hqz15, hrunz15⟩ :=
        exec_jmp (pc := pc + 219) (target := pc + 151) (by clear * - hpcOrd; omega)
          (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hcF5c)))))
          fz14 stz14 (by clear * - hpcz14; omega) trivial hrunz14
      have hpackEqP : tape.packTable (8 * hCur.toNat + p) = (blockWord blk (2 * p), blockWord blk (2 * p + 1)) := by
        have hpidN : (Goldilocks.ofNat (8 * hCur.toNat + p)).toNat = 8 * hCur.toNat + p :=
          gl_toNat_ofNat_of_lt (by clear * - hhCurOrd hpLt8; omega)
        have hvalEq : ∀ a : Goldilocks, a.toNat.toUInt64 = a.val := fun a => by
          apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
          change a.toNat.toUInt64.toNat = a.val.toNat
          simp [Nat.toUInt64, Goldilocks.toNat]
        simp only [hsz13_eq.1, hsz13_eq.2.1, hsz13_eq.2.2.1, hpidN, hvalEq, hY2_S8, hy2W1] at hpackP
        rw [hpackP, blockWord_pushValsBytes vals blkIdx (2 * p) (by omega),
            blockWord_pushValsBytes vals blkIdx (2 * p + 1) (by omega)]
        have hw0 : (if h : 16 * blkIdx + fed0 < vals.length then vals[16 * blkIdx + fed0]'h else Goldilocks.zero).val =
            (if h : 16 * blkIdx + 2 * p < vals.length then (vals[16 * blkIdx + 2 * p]'h).val else 0) := by
          by_cases hlt0 : 2 * p < rem
          · have hf0 : fed0 = 2 * p := by dsimp only [fed0]; omega
            have h1 : 16 * blkIdx + 2 * p < vals.length := by omega
            simp [hf0, h1]
          · have h1 : ¬ (16 * blkIdx + fed0 < vals.length) := by dsimp only [fed0]; omega
            have h2 : ¬ (16 * blkIdx + 2 * p < vals.length) := by omega
            simp [h1, h2]; rfl
        have hw1 : (if h : 16 * blkIdx + fed1 < vals.length then vals[16 * blkIdx + fed1]'h else Goldilocks.zero).val =
            (if h : 16 * blkIdx + (2 * p + 1) < vals.length then (vals[16 * blkIdx + (2 * p + 1)]'h).val else 0) := by
          by_cases hlt1 : 2 * p + 1 < rem
          · have hf1 : fed1 = 2 * p + 1 := by dsimp only [fed1, fed0]; split <;> omega
            have h1 : 16 * blkIdx + (2 * p + 1) < vals.length := by omega
            simp [hf1, h1]
          · have h1 : ¬ (16 * blkIdx + fed1 < vals.length) := by dsimp only [fed1, fed0]; split <;> omega
            have h2 : ¬ (16 * blkIdx + (2 * p + 1) < vals.length) := by omega
            simp [h1, h2]; rfl
        rw [hw0, hw1]
      have hm15 : stz15.mem = memWrite sty2.mem StdRam.S7 (GoldilocksExt5.embed (Goldilocks.ofNat (p + 1))) := by
        rw [hqz15, hqz14, hsz13_eq.2.2.2, hsz5_eq.2.2]
      refine Or.inr ⟨fz15, stz15,
        by clear * - hfx0 hfx1 hfx2 hfx3 hfx4 hfy1 hfy2 hfz1 hfz2 hfz3 hfz4 hfz5 hfz6 hfz7 hfz8 hfz9 hfz10 hfz11 hfz12 hfz13 hfz14 hfz15; omega,
        by clear * - hsx0 hsx1 hsx2 hsx3 hsx4 hsy1 hsy2 hsz1 hsz2 hsz3 hsz4 hsz5 hsz6 hsz7 hsz8 hsz9 hsz10 hsz11 hsz12 hsz13 hsz14 hsz15; omega,
        hpcz15, ?_, fun _ h => h, hrunz15⟩
      refine ⟨p + 1, by omega, ?_,
        by rw [hm15, memWrite_ne (by decide), hKeepP _ (by decide) (by decide) (by decide) (by decide) (by decide), hPS15],
        by rw [hm15, memWrite_ne (by decide), hKeepP _ (by decide) (by decide) (by decide) (by decide) (by decide), hPS0],
        by rw [hm15, memWrite_ne (by decide), hy2S1, hfed2Eq],
        by rw [hm15, memWrite_ne (by decide), hy2S2, hfed2Eq],
        by rw [hm15, memWrite_ne (by decide), hKeepP _ (by decide) (by decide) (by decide) (by decide) (by decide), hPS3],
        by rw [hm15, memWrite_ne (by decide), hy2S4, hfed2Eq],
        by rw [hm15, memWrite_ne (by decide), hKeepP _ (by decide) (by decide) (by decide) (by decide) (by decide), hPS5],
        by rw [hm15, memWrite_ne (by decide), hY2_S6],
        by rw [hm15, memWrite_same],
        by rw [hm15, memWrite_ne (by decide), hKeepP _ (by decide) (by decide) (by decide) (by decide) (by decide), hPBN],
        ?_⟩
      · intro q hq
        by_cases hqp : q = p
        · subst hqp; exact hpackEqP
        · exact hpTab q (by omega)
      · intro a ha
        have hne : a ≠ StdRam.S7 ∧ a ≠ StdRam.S1 ∧ a ≠ StdRam.S2 ∧ a ≠ StdRam.S4 ∧ a ≠ StdRam.S8 ∧ a ≠ StdRam.S9 := by
          unfold HvsFootprint at ha
          exact ⟨fun h => ha (by simp [h]), fun h => ha (by simp [h]), fun h => ha (by simp [h]),
            fun h => ha (by simp [h]), fun h => ha (by simp [h]), fun h => ha (by simp [h])⟩
        rw [hm15, memWrite_ne hne.1, hKeepP a hne.2.1 hne.2.2.1 hne.2.2.2.1 hne.2.2.2.2.1 hne.2.2.2.2.2, hPFr a ha]
  have hPInv0 : PInv sta3 := by
    refine ⟨0, by decide, fun q hq => by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hma3, memWrite_ne (by decide), hKS15]
    · rw [hma3, memWrite_ne (by decide), hKS0]
    · rw [hma3, memWrite_ne (by decide), hKS1]; simp
    · rw [hma3, memWrite_ne (by decide), hKS2]; simp
    · rw [hma3, memWrite_ne (by decide), hKS3]
    · rw [hma3, memWrite_ne (by decide), hKS4]; simp
    · rw [hma3, memWrite_ne (by decide), hKS5]
    · rw [hma3, memWrite_ne (by decide), hKS6]
    · rw [hma3, memWrite_same]
    · rw [hma3, memWrite_ne (by decide), hKBN]
    · intro a ha
      have hne : a ≠ StdRam.S7 := fun h => ha (by simp [HvsFootprint, h])
      rw [hma3, memWrite_ne hne, hKFr a ha]
  obtain ⟨fPD, stPD, hfPD, hsPD, hpcPD, ⟨hR1, hPB, hD15, hD0, hD1, hD2, hD3, hD4, hD5, hDBN, hDFr⟩, hrunPD⟩ :=
    execLeadsS_while (prog := prog) (pubIo := pubIo) (memSize := memSize) (tape := tape)
      (pcLoop := pc + 151) (pcExit := pc + 220) PInv (fun _ s => PDone s)
      hpairStep fa3 sta3 (by clear * - hpca3; omega) hPInv0 hruna3
  exact ⟨fPD, stPD, by clear * - hfa0 hfa1 hfa2 hfa3 hfPD; omega,
    by clear * - hsa0 hsa1 hsa2 hsa3 hsPD; omega, hpcPD, hR1, hPB, hD15, hD0, hD1, hD2, hD3, hD4, hD5, hDBN, hDFr, hrunPD⟩

/-- Helper: execute the fast 16-`Val` unrolled path (`pc + 35 .. pc + 146 -> pc + 220`) when `16 ≤ rem`. -/
private theorem exec_hvs_fast16Path {pc retPc base blkIdx : Nat} {hCur : Goldilocks}
    {vals : List Goldilocks} {mem0 : Nat → GoldilocksExt5} {stS0 stS3 : GoldilocksExt5}
    (hpcOrd : pc + 295 < Goldilocks.order)
    (hblkLe : 16 * blkIdx ≤ vals.length)
    (hremGe16 : 16 ≤ vals.length - 16 * blkIdx)
    (hbaseOrd : base + vals.length + 16 < Goldilocks.order)
    (hhCurOrd : 8 * hCur.toNat + 8 < Goldilocks.order)
    (hbaseDisj : ∀ i < vals.length, ¬ HvsFootprint (base + i))
    (hVals : ∀ i (hi : i < vals.length), (mem0 (base + i)).c0 = vals[i]'hi)
    (hcF0 : CodeAt prog (pc + 35) (emitSetReg 1 0))
    (hcF10 : CodeAt prog (pc + 37)
      [insLoadMem StdRam.S2, insSubi 16, insExt5FromR0, insStoreMem StdRam.S2,
       insLoadMem StdRam.S4, insAddi 128, insExt5FromR0, insStoreMem StdRam.S4,
       insLoadMem StdRam.S6, insMovFromR0 3])
    (hcFP0 : CodeAt prog (pc + 47) (emitHvsFastPair 0))
    (hcFP1 : CodeAt prog (pc + 57) (emitHvsFastPair 1))
    (hcFP2 : CodeAt prog (pc + 69) (emitHvsFastPair 2))
    (hcFP3 : CodeAt prog (pc + 81) (emitHvsFastPair 3))
    (hcFP4 : CodeAt prog (pc + 93) (emitHvsFastPair 4))
    (hcFP5 : CodeAt prog (pc + 105) (emitHvsFastPair 5))
    (hcFP6 : CodeAt prog (pc + 117) (emitHvsFastPair 6))
    (hcFP7 : CodeAt prog (pc + 129) (emitHvsFastPair 7))
    (hcFE0 : CodeAt prog (pc + 139) (emitSetReg 1 0))
    (hcFE5 : CodeAt prog (pc + 141) [insLoadMem StdRam.S1, insAddi 16, insExt5FromR0, insStoreMem StdRam.S1, insJmp (pc + 220)])
    {fK : Nat} {stK : VmState}
    (hpcK : stK.pc = pc + 35)
    (hKS15 : stK.mem StdRam.S15 = GoldilocksExt5.embed (Goldilocks.ofNat retPc))
    (hKS0 : stK.mem StdRam.S0 = stS0)
    (hKS1 : stK.mem StdRam.S1 = GoldilocksExt5.embed (Goldilocks.ofNat (base + 16 * blkIdx)))
    (hKS2 : stK.mem StdRam.S2 = GoldilocksExt5.embed (Goldilocks.ofNat (vals.length - 16 * blkIdx)))
    (hKS3 : stK.mem StdRam.S3 = stS3)
    (hKS4 : stK.mem StdRam.S4 = GoldilocksExt5.embed (Goldilocks.ofNat (128 * blkIdx)))
    (hKS5 : stK.mem StdRam.S5 = GoldilocksExt5.embed hCur)
    (hKS6 : stK.mem StdRam.S6 = GoldilocksExt5.embed (Goldilocks.ofNat (8 * hCur.toNat)))
    (hKBN : stK.mem Ram.B2_NEXT_H = GoldilocksExt5.embed (hCur.add (Goldilocks.ofNat 26)))
    (hKFr : MemAgreeOn (fun a => ¬ HvsFootprint a) mem0 stK.mem)
    (hrunK : runMicroVmFuel prog pubIo memSize tape fK stK = some true) :
    let rem := vals.length - 16 * blkIdx
    ∃ fM stM, fM < fK ∧ stK.step < stM.step ∧ stM.pc = pc + 220 ∧
      stM.r1 = Goldilocks.ofNat 0 ∧
      packTableBlock tape.packTable hCur.toNat = bytesBlock (pushValsBytes vals) (128 * blkIdx) ∧
      stM.mem StdRam.S15 = GoldilocksExt5.embed (Goldilocks.ofNat retPc) ∧
      stM.mem StdRam.S0 = stS0 ∧
      stM.mem StdRam.S1 = GoldilocksExt5.embed (Goldilocks.ofNat (base + 16 * blkIdx + 16)) ∧
      stM.mem StdRam.S2 = GoldilocksExt5.embed (Goldilocks.ofNat (rem - 16)) ∧
      stM.mem StdRam.S3 = stS3 ∧
      stM.mem StdRam.S4 = GoldilocksExt5.embed (Goldilocks.ofNat (128 * blkIdx + 8 * 16)) ∧
      stM.mem StdRam.S5 = GoldilocksExt5.embed hCur ∧
      stM.mem Ram.B2_NEXT_H = GoldilocksExt5.embed (hCur.add (Goldilocks.ofNat 26)) ∧
      MemAgreeOn (fun a => ¬ HvsFootprint a) mem0 stM.mem ∧
      runMicroVmFuel prog pubIo memSize tape fM stM = some true := by
  set rem := vals.length - 16 * blkIdx
  have hAS1 := zero_add_hvs (a := StdRam.S1) (by decide)
  have hAS2 := zero_add_hvs (a := StdRam.S2) (by decide)
  have hAS4 := zero_add_hvs (a := StdRam.S4) (by decide)
  have hAS6 := zero_add_hvs (a := StdRam.S6) (by decide)
  have ⟨hcF4a, hcF6b⟩ := codeAt_split (show CodeAt prog (pc + 37)
      ([insLoadMem StdRam.S2, insSubi 16, insExt5FromR0, insStoreMem StdRam.S2] ++
       [insLoadMem StdRam.S4, insAddi 128, insExt5FromR0, insStoreMem StdRam.S4,
        insLoadMem StdRam.S6, insMovFromR0 3]) from hcF10) (n := 4)
  obtain ⟨fa0, sta0, hfa0, hsa0, hpca0, hqa0, hruna0⟩ :=
    exec_emitSetReg_ne0 (pc := pc + 35) (dst := 1) (val := 0) (by decide) (by decide) hcF0 fK stK hpcK trivial hrunK
  obtain ⟨fa1, sta1, hfa1, hsa1, hpca1, ⟨_, hqa1⟩, hruna1⟩ := exec_loadMem (codeAt_head hcF4a) fa0 sta0 hpca0 trivial hruna0
  obtain ⟨fa2, sta2, hfa2, hsa2, hpca2, hqa2, hruna2⟩ := exec_subi 16 (codeAt_head (codeAt_tail hcF4a)) fa1 sta1 hpca1 trivial hruna1
  obtain ⟨fa3, sta3, hfa3, hsa3, hpca3, hqa3, hruna3⟩ := exec_ext5FromR0 (codeAt_head (codeAt_tail (codeAt_tail hcF4a))) fa2 sta2 hpca2 trivial hruna2
  obtain ⟨fa4, sta4, hfa4, hsa4, hpca4, ⟨_, hqa4⟩, hruna4⟩ := exec_storeMem (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hcF4a)))) fa3 sta3 hpca3 trivial hruna3
  have hsub16 : (Goldilocks.ofNat rem).sub (Goldilocks.ofNat 16) = Goldilocks.ofNat (rem - 16) := by
    apply toZMod_injective; rw [gl_toZMod_sub, toZMod_ofNat, toZMod_ofNat, toZMod_ofNat]
    have hcast : (rem : ZMod Goldilocks.order) = ((rem - 16 : Nat) : ZMod Goldilocks.order) + ((16 : Nat) : ZMod Goldilocks.order) := by
      rw [← Nat.cast_add]; congr 1; omega
    rw [hcast, add_sub_cancel_right]
  have hsa4_eq : sta4.r1 = Goldilocks.ofNat 0 ∧
      sta4.mem = memWrite stK.mem StdRam.S2 (GoldilocksExt5.embed (Goldilocks.ofNat (rem - 16))) := by
    rw [hqa4, hqa3, hqa2, hqa1, hqa0]; simp [VmState.setReg, hAS2, hKS2, GoldilocksExt5.embed, hsub16]
  obtain ⟨fa5, sta5, hfa5, hsa5, hpca5, ⟨_, hqa5⟩, hruna5⟩ := exec_loadMem (codeAt_head hcF6b) fa4 sta4 (by clear * - hpca4; omega) trivial hruna4
  obtain ⟨fa6, sta6, hfa6, hsa6, hpca6, hqa6, hruna6⟩ := exec_addi 128 (codeAt_head (codeAt_tail hcF6b)) fa5 sta5 hpca5 trivial hruna5
  obtain ⟨fa7, sta7, hfa7, hsa7, hpca7, hqa7, hruna7⟩ := exec_ext5FromR0 (codeAt_head (codeAt_tail (codeAt_tail hcF6b))) fa6 sta6 hpca6 trivial hruna6
  obtain ⟨fa8, sta8, hfa8, hsa8, hpca8, ⟨_, hqa8⟩, hruna8⟩ := exec_storeMem (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hcF6b)))) fa7 sta7 hpca7 trivial hruna7
  obtain ⟨fa9, sta9, hfa9, hsa9, hpca9, ⟨_, hqa9⟩, hruna9⟩ := exec_loadMem (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hcF6b))))) fa8 sta8 hpca8 trivial hruna8
  obtain ⟨fa10, sta10, hfa10, hsa10, hpca10, hqa10, hruna10⟩ := exec_movFromR0 3 (by decide) (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hcF6b)))))) fa9 sta9 hpca9 trivial hruna9
  have hsa10_eq : sta10.r1 = Goldilocks.ofNat 0 ∧ sta10.r3 = Goldilocks.ofNat (8 * hCur.toNat) ∧
      sta10.mem = memWrite (memWrite stK.mem StdRam.S2 (GoldilocksExt5.embed (Goldilocks.ofNat (rem - 16))))
        StdRam.S4 (GoldilocksExt5.embed (Goldilocks.ofNat (128 * blkIdx + 128))) := by
    rw [hqa10, hqa9, hqa8, hqa7, hqa6, hqa5]
    simp [VmState.setReg, hsa4_eq.1, hsa4_eq.2,
      ofNat_toNat_hvs (a := StdRam.S4) (by decide), ofNat_toNat_hvs (a := StdRam.S6) (by decide),
      memWrite_ne (show StdRam.S4 ≠ StdRam.S2 by decide),
      memWrite_ne (show StdRam.S6 ≠ StdRam.S4 by decide),
      memWrite_ne (show StdRam.S6 ≠ StdRam.S2 by decide),
      hKS4, hKS6, GoldilocksExt5.embed, gl_add_ofNat_eq]
  have h10_S1 : sta10.mem StdRam.S1 = GoldilocksExt5.embed (Goldilocks.ofNat (base + 16 * blkIdx)) := by
    rw [hsa10_eq.2.2, memWrite_ne (by decide), memWrite_ne (by decide), hKS1]
  obtain ⟨fp0', st0', hfp0', hsp0', hpcp0', ⟨hp0, hr3_0, hm0'⟩, hrun0'⟩ :=
    exec_emitHvsFastPair (pc := pc + 47) (p := 0) (curPtr := base + 16 * blkIdx) (pid := 8 * hCur.toNat)
      (by decide) (by omega) (by clear * - hhCurOrd; omega) hcFP0 fa10 sta10 (by clear * - hpca10; omega)
      ⟨fun _ => hsa10_eq.1, hsa10_eq.2.1, h10_S1⟩ hruna10
  obtain ⟨fp1', st1', hfp1', hsp1', hpcp1', ⟨hp1, hr3_1, hm1'⟩, hrun1'⟩ :=
    exec_emitHvsFastPair (pc := pc + 57) (p := 1) (curPtr := base + 16 * blkIdx) (pid := 8 * hCur.toNat + 1)
      (by decide) (by omega) (by clear * - hhCurOrd; omega) hcFP1 fp0' st0' (by simp at hpcp0'; clear * - hpcp0'; omega)
      ⟨fun h => absurd h (by decide), by simpa using hr3_0, by rw [hm0', h10_S1]⟩ hrun0'
  obtain ⟨fp2', st2', hfp2', hsp2', hpcp2', ⟨hp2, hr3_2, hm2'⟩, hrun2'⟩ :=
    exec_emitHvsFastPair (pc := pc + 69) (p := 2) (curPtr := base + 16 * blkIdx) (pid := 8 * hCur.toNat + 2)
      (by decide) (by omega) (by clear * - hhCurOrd; omega) hcFP2 fp1' st1' (by simp at hpcp1'; clear * - hpcp1'; omega)
      ⟨fun h => absurd h (by decide), by simpa [Nat.add_assoc] using hr3_1, by rw [hm1', hm0', h10_S1]⟩ hrun1'
  obtain ⟨fp3', st3', hfp3', hsp3', hpcp3', ⟨hp3, hr3_3, hm3'⟩, hrun3'⟩ :=
    exec_emitHvsFastPair (pc := pc + 81) (p := 3) (curPtr := base + 16 * blkIdx) (pid := 8 * hCur.toNat + 3)
      (by decide) (by omega) (by clear * - hhCurOrd; omega) hcFP3 fp2' st2' (by simp at hpcp2'; clear * - hpcp2'; omega)
      ⟨fun h => absurd h (by decide), by simpa [Nat.add_assoc] using hr3_2, by rw [hm2', hm1', hm0', h10_S1]⟩ hrun2'
  obtain ⟨fp4', st4', hfp4', hsp4', hpcp4', ⟨hp4, hr3_4, hm4'⟩, hrun4'⟩ :=
    exec_emitHvsFastPair (pc := pc + 93) (p := 4) (curPtr := base + 16 * blkIdx) (pid := 8 * hCur.toNat + 4)
      (by decide) (by omega) (by clear * - hhCurOrd; omega) hcFP4 fp3' st3' (by simp at hpcp3'; clear * - hpcp3'; omega)
      ⟨fun h => absurd h (by decide), by simpa [Nat.add_assoc] using hr3_3, by rw [hm3', hm2', hm1', hm0', h10_S1]⟩ hrun3'
  obtain ⟨fp5', st5', hfp5', hsp5', hpcp5', ⟨hp5, hr3_5, hm5'⟩, hrun5'⟩ :=
    exec_emitHvsFastPair (pc := pc + 105) (p := 5) (curPtr := base + 16 * blkIdx) (pid := 8 * hCur.toNat + 5)
      (by decide) (by omega) (by clear * - hhCurOrd; omega) hcFP5 fp4' st4' (by simp at hpcp4'; clear * - hpcp4'; omega)
      ⟨fun h => absurd h (by decide), by simpa [Nat.add_assoc] using hr3_4, by rw [hm4', hm3', hm2', hm1', hm0', h10_S1]⟩ hrun4'
  obtain ⟨fp6', st6', hfp6', hsp6', hpcp6', ⟨hp6, hr3_6, hm6'⟩, hrun6'⟩ :=
    exec_emitHvsFastPair (pc := pc + 117) (p := 6) (curPtr := base + 16 * blkIdx) (pid := 8 * hCur.toNat + 6)
      (by decide) (by omega) (by clear * - hhCurOrd; omega) hcFP6 fp5' st5' (by simp at hpcp5'; clear * - hpcp5'; omega)
      ⟨fun h => absurd h (by decide), by simpa [Nat.add_assoc] using hr3_5, by rw [hm5', hm4', hm3', hm2', hm1', hm0', h10_S1]⟩ hrun5'
  obtain ⟨fp7', st7', hfp7', hsp7', hpcp7', ⟨hp7, _, hm7'⟩, hrun7'⟩ :=
    exec_emitHvsFastPair (pc := pc + 129) (p := 7) (curPtr := base + 16 * blkIdx) (pid := 8 * hCur.toNat + 7)
      (by decide) (by omega) (by clear * - hhCurOrd; omega) hcFP7 fp6' st6' (by simp at hpcp6'; clear * - hpcp6'; omega)
      ⟨fun h => absurd h (by decide), by simpa [Nat.add_assoc] using hr3_6, by rw [hm6', hm5', hm4', hm3', hm2', hm1', hm0', h10_S1]⟩ hrun6'
  obtain ⟨fe0, ste0, hfe0, hse0, hpce0, hqe0, hrune0⟩ :=
    exec_emitSetReg_ne0 (pc := pc + 139) (dst := 1) (val := 0) (by decide) (by decide) hcFE0 fp7' st7' (by simp at hpcp7'; clear * - hpcp7'; omega) trivial hrun7'
  obtain ⟨fe1, ste1, hfe1, hse1, hpce1, ⟨_, hqe1⟩, hrune1⟩ := exec_loadMem (codeAt_head hcFE5) fe0 ste0 hpce0 trivial hrune0
  obtain ⟨fe2, ste2, hfe2, hse2, hpce2, hqe2, hrune2⟩ := exec_addi 16 (codeAt_head (codeAt_tail hcFE5)) fe1 ste1 hpce1 trivial hrune1
  obtain ⟨fe3, ste3, hfe3, hse3, hpce3, hqe3, hrune3⟩ := exec_ext5FromR0 (codeAt_head (codeAt_tail (codeAt_tail hcFE5))) fe2 ste2 hpce2 trivial hrune2
  obtain ⟨fe4, ste4, hfe4, hse4, hpce4, ⟨_, hqe4⟩, hrune4⟩ := exec_storeMem (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hcFE5)))) fe3 ste3 hpce3 trivial hrune3
  obtain ⟨fe5, ste5, hfe5, hse5, hpce5, hqe5, hrune5⟩ :=
    exec_jmp (pc := pc + 145) (target := pc + 220) (by clear * - hpcOrd; omega)
      (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hcFE5)))))
      fe4 ste4 (by clear * - hpce4; omega) trivial hrune4
  have hm10_vals : ∀ k (hk : k < 16), (sta10.mem (base + (16 * blkIdx + k))).c0 = vals[16 * blkIdx + k]'(by omega) := fun k hk => by
    have hnf := hbaseDisj (16 * blkIdx + k) (by omega)
    have hne : base + (16 * blkIdx + k) ≠ StdRam.S4 ∧ base + (16 * blkIdx + k) ≠ StdRam.S2 := by
      unfold HvsFootprint at hnf
      exact ⟨fun h => hnf (by simp [h]), fun h => hnf (by simp [h])⟩
    rw [hsa10_eq.2.2, memWrite_ne hne.1, memWrite_ne hne.2, hKFr _ hnf, hVals _ (by omega)]
  have hpackFast : packTableBlock tape.packTable hCur.toNat = bytesBlock (pushValsBytes vals) (128 * blkIdx) := by
    apply packTableBlock_eq_of_pairs
    intro q hq
    rw [blockWord_pushValsBytes vals blkIdx (2 * q) (by omega),
        blockWord_pushValsBytes vals blkIdx (2 * q + 1) (by omega)]
    have hq1 : 16 * blkIdx + 2 * q < vals.length := by omega
    have hq2 : 16 * blkIdx + (2 * q + 1) < vals.length := by omega
    simp only [hq1, hq2, ↓reduceDIte]
    have hqc : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6 ∨ q = 7 := by omega
    rcases hqc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have h0 := hm10_vals 0 (by decide)
      have h1 := hm10_vals 1 (by decide)
      simp only [Nat.add_zero] at h0
      simp only [← Nat.add_assoc] at h1
      simpa only [Nat.mul_zero, Nat.add_zero, Nat.zero_add, h0, h1] using hp0
    · simpa only [hm0', Nat.add_assoc, hm10_vals 2 (by decide), hm10_vals 3 (by decide)] using hp1
    · simpa only [hm1', hm0', Nat.add_assoc, hm10_vals 4 (by decide), hm10_vals 5 (by decide)] using hp2
    · simpa only [hm2', hm1', hm0', Nat.add_assoc, hm10_vals 6 (by decide), hm10_vals 7 (by decide)] using hp3
    · simpa only [hm3', hm2', hm1', hm0', Nat.add_assoc, hm10_vals 8 (by decide), hm10_vals 9 (by decide)] using hp4
    · simpa only [hm4', hm3', hm2', hm1', hm0', Nat.add_assoc, hm10_vals 10 (by decide), hm10_vals 11 (by decide)] using hp5
    · simpa only [hm5', hm4', hm3', hm2', hm1', hm0', Nat.add_assoc, hm10_vals 12 (by decide), hm10_vals 13 (by decide)] using hp6
    · simpa only [hm6', hm5', hm4', hm3', hm2', hm1', hm0', Nat.add_assoc, hm10_vals 14 (by decide), hm10_vals 15 (by decide)] using hp7
  have hme5 : ste5.r1 = Goldilocks.ofNat 0 ∧
      ste5.mem = memWrite sta10.mem StdRam.S1 (GoldilocksExt5.embed (Goldilocks.ofNat (base + 16 * blkIdx + 16))) := by
    have hm7eq : st7'.mem = sta10.mem := by rw [hm7', hm6', hm5', hm4', hm3', hm2', hm1', hm0']
    rw [hqe5, hqe4, hqe3, hqe2, hqe1, hqe0]
    simp [VmState.setReg, hm7eq, ofNat_toNat_hvs (a := StdRam.S1) (by decide), h10_S1, GoldilocksExt5.embed, gl_add_ofNat_eq]
  refine ⟨fe5, ste5,
    by clear * - hfa0 hfa1 hfa2 hfa3 hfa4 hfa5 hfa6 hfa7 hfa8 hfa9 hfa10 hfp0' hfp1' hfp2' hfp3' hfp4' hfp5' hfp6' hfp7' hfe0 hfe1 hfe2 hfe3 hfe4 hfe5; omega,
    by clear * - hsa0 hsa1 hsa2 hsa3 hsa4 hsa5 hsa6 hsa7 hsa8 hsa9 hsa10 hsp0' hsp1' hsp2' hsp3' hsp4' hsp5' hsp6' hsp7' hse0 hse1 hse2 hse3 hse4 hse5; omega,
    hpce5, hme5.1, hpackFast,
    by rw [hme5.2, memWrite_ne (by decide), hsa10_eq.2.2, memWrite_ne (by decide), memWrite_ne (by decide), hKS15],
    by rw [hme5.2, memWrite_ne (by decide), hsa10_eq.2.2, memWrite_ne (by decide), memWrite_ne (by decide), hKS0],
    by rw [hme5.2, memWrite_same],
    by rw [hme5.2, memWrite_ne (by decide), hsa10_eq.2.2, memWrite_ne (by decide), memWrite_same],
    by rw [hme5.2, memWrite_ne (by decide), hsa10_eq.2.2, memWrite_ne (by decide), memWrite_ne (by decide), hKS3],
    by rw [hme5.2, memWrite_ne (by decide), hsa10_eq.2.2, memWrite_same],
    by rw [hme5.2, memWrite_ne (by decide), hsa10_eq.2.2, memWrite_ne (by decide), memWrite_ne (by decide), hKS5],
    by rw [hme5.2, memWrite_ne (by decide), hsa10_eq.2.2, memWrite_ne (by decide), memWrite_ne (by decide), hKBN],
    ?_, hrune5⟩
  intro a ha
  have hne : a ≠ StdRam.S1 ∧ a ≠ StdRam.S4 ∧ a ≠ StdRam.S2 := by
    unfold HvsFootprint at ha
    exact ⟨fun h => ha (by simp [h]), fun h => ha (by simp [h]), fun h => ha (by simp [h])⟩
  rw [hme5.2, memWrite_ne hne.1, hsa10_eq.2.2, memWrite_ne hne.2.1, memWrite_ne hne.2.2, hKFr a ha]

/-- Helper: execute the compress dispatch (`pc + 220 -> pc + 288` on last block or `pc + 17` on mid block). -/
private theorem exec_hvs_compress_with_bound {pc retPc domId base blkIdx : Nat} {hCur : Goldilocks}
    {vals : List Goldilocks} {mem0 : Nat → GoldilocksExt5} {b2Next0 : Nat}
    (hpcOrd : pc + 295 < Goldilocks.order) (hdom : domId < numBlake2bDomains)
    (hlen : 8 * vals.length < 2 ^ 32)
    (hblkOk : blkIdx = 0 ∨ 16 * blkIdx < vals.length) (hblkLe : 16 * blkIdx ≤ vals.length)
    (hhCurOrd : 8 * hCur.toNat + 8 < Goldilocks.order)
    (hb2Eq : hCur.toNat = b2Next0 + 26 * blkIdx)
    (hcCompHdr : CodeAt prog (pc + 220) [insLoadMem StdRam.S2, insBeq 1 (pc + 259), insLoadMem StdRam.S3, insBeq 1 (pc + 238)])
    (hcC01 : CodeAt prog (pc + 224) (emitB2CompressInitClean StdRam.S5 StdRam.S4 false true StdRam.S0))
    (hcJ01 : CodeAt prog (pc + 237) [insJmp (pc + 251)])
    (hcC00 : CodeAt prog (pc + 238) (emitB2CompressInitClean StdRam.S5 StdRam.S4 false false StdRam.S0))
    (hcNB0 : CodeAt prog (pc + 251) (emitSetReg 1 0))
    (hcNB6 : CodeAt prog (pc + 253) [insMoviNat 0, insExt5FromR0, insStoreMem StdRam.S3, insLoadMem StdRam.S5, insStoreMem StdRam.S0, insJmp (pc + 17)])
    (hcLastHdr : CodeAt prog (pc + 259) [insLoadMem StdRam.S3, insBeq 1 (pc + 275)])
    (hcC11 : CodeAt prog (pc + 261) (emitB2CompressInitClean StdRam.S5 StdRam.S4 true true StdRam.S0))
    (hcJ11 : CodeAt prog (pc + 274) [insJmp (pc + 288)])
    (hcC10 : CodeAt prog (pc + 275) (emitB2CompressInitClean StdRam.S5 StdRam.S4 true false StdRam.S0))
    {fM : Nat} {stM : VmState}
    (hpcM : stM.pc = pc + 220) (hMR1 : stM.r1 = Goldilocks.ofNat 0)
    (hMPack : packTableBlock tape.packTable hCur.toNat = bytesBlock (pushValsBytes vals) (128 * blkIdx))
    (hMS15 : stM.mem StdRam.S15 = GoldilocksExt5.embed (Goldilocks.ofNat retPc))
    (hMS0 : if blkIdx = 0 then
        stM.mem StdRam.S0 = GoldilocksExt5.embed (Goldilocks.ofNat domId)
      else
        tape.b2Table (stM.mem StdRam.S0).c0.toNat =
          (chainBlocks (blake2bDomainH0 domId) (fun i => bytesBlock (pushValsBytes vals) (128 * i)) 0 0 0 blkIdx).1)
    (hMS1 : stM.mem StdRam.S1 = GoldilocksExt5.embed (Goldilocks.ofNat (base + 16 * blkIdx + min 16 (vals.length - 16 * blkIdx))))
    (hMS2 : stM.mem StdRam.S2 = GoldilocksExt5.embed (Goldilocks.ofNat (vals.length - 16 * blkIdx - min 16 (vals.length - 16 * blkIdx))))
    (hMS3 : stM.mem StdRam.S3 = GoldilocksExt5.embed (Goldilocks.ofNat (if blkIdx = 0 then 1 else 0)))
    (hMS4 : stM.mem StdRam.S4 = GoldilocksExt5.embed (Goldilocks.ofNat (128 * blkIdx + 8 * min 16 (vals.length - 16 * blkIdx))))
    (hMS5 : stM.mem StdRam.S5 = GoldilocksExt5.embed hCur)
    (hMBN : stM.mem Ram.B2_NEXT_H = GoldilocksExt5.embed (hCur.add (Goldilocks.ofNat 26)))
    (hMFr : MemAgreeOn (fun a => ¬ HvsFootprint a) mem0 stM.mem)
    (hrunM : runMicroVmFuel prog pubIo memSize tape fM stM = some true) :
    let h0 : Digest64 := blake2bDomainH0 domId
    let blkAt : Nat → Block := fun i => bytesBlock (pushValsBytes vals) (128 * i)
    (∃ f' st', f' < fM ∧ stM.step < st'.step ∧ st'.pc = pc + 288 ∧
      st'.mem StdRam.S15 = GoldilocksExt5.embed (Goldilocks.ofNat retPc) ∧
      tape.b2Table (st'.mem StdRam.S5).c0.toNat = Blake2b.hashWithInit h0 (pushValsBytes vals) ∧
      (st'.mem Ram.B2_NEXT_H).c0.toNat =
        b2Next0 + 26 * (b2NumFull (8 * vals.length) + 1) ∧
      MemAgreeOn (fun a => ¬ HvsFootprint a) mem0 st'.mem ∧
      runMicroVmFuel prog pubIo memSize tape f' st' = some true) ∨
    (∃ f' st', f' < fM ∧ stM.step < st'.step ∧ st'.pc = pc + 17 ∧
      16 * (blkIdx + 1) < vals.length ∧
      st'.mem StdRam.S15 = GoldilocksExt5.embed (Goldilocks.ofNat retPc) ∧
      st'.mem StdRam.S1 = GoldilocksExt5.embed (Goldilocks.ofNat (base + 16 * (blkIdx + 1))) ∧
      st'.mem StdRam.S2 = GoldilocksExt5.embed (Goldilocks.ofNat (vals.length - 16 * (blkIdx + 1))) ∧
      st'.mem StdRam.S3 = GoldilocksExt5.embed (Goldilocks.ofNat 0) ∧
      st'.mem StdRam.S4 = GoldilocksExt5.embed (Goldilocks.ofNat (128 * (blkIdx + 1))) ∧
      tape.b2Table (st'.mem StdRam.S0).c0.toNat = (chainBlocks h0 blkAt 0 0 0 (blkIdx + 1)).1 ∧
      (st'.mem Ram.B2_NEXT_H).c0.toNat = b2Next0 + 26 * (blkIdx + 1) ∧
      MemAgreeOn (fun a => ¬ HvsFootprint a) mem0 st'.mem ∧
      runMicroVmFuel prog pubIo memSize tape f' st' = some true) := by
  set h0 : Digest64 := blake2bDomainH0 domId
  set blkAt : Nat → Block := fun i => bytesBlock (pushValsBytes vals) (128 * i)
  set rem := vals.length - 16 * blkIdx
  set takeN := min 16 rem
  have hAS2 := zero_add_hvs (a := StdRam.S2) (by decide)
  have hAS3 := zero_add_hvs (a := StdRam.S3) (by decide)
  obtain ⟨fc1, stc1, hfc1, hsc1, hpcc1, ⟨_, hqc1⟩, hrunc1⟩ := exec_loadMem (codeAt_head hcCompHdr) fM stM hpcM trivial hrunM
  have hsc1_eq : stc1.r0 = Goldilocks.ofNat (rem - takeN) ∧ stc1.r1 = Goldilocks.ofNat 0 ∧ stc1.mem = stM.mem := by
    rw [hqc1]; simp [hMR1, hAS2, hMS2, GoldilocksExt5.embed]
  obtain ⟨fc2, stc2, hfc2, hsc2, hrunc2, hbrLast⟩ :=
    exec_beq_split (rs := 1) (target := pc + 259) (by decide) (by clear * - hpcOrd; omega)
      (codeAt_head (codeAt_tail hcCompHdr)) hpcc1 hrunc1
  have hHprev : (if blkIdx = 0 then h0 else tape.b2Table (stM.mem StdRam.S0).c0.toNat) =
      (chainBlocks h0 blkAt 0 0 0 blkIdx).1 := by
    by_cases h0b : blkIdx = 0
    · simp [h0b, chainBlocks]
    · simp only [h0b, ↓reduceIte] at hMS0 ⊢; exact hMS0
  rcases hbrLast with ⟨hremZ, hstc2⟩ | ⟨hremNz, hstc2⟩
  · simp only [VmState.getReg, hsc1_eq.1, hsc1_eq.2.1] at hremZ
    have hrz : rem - takeN = 0 := gl_ofNat_inj_of_lt (by rw [gl_order_val]; omega) (by rw [gl_order_val]; decide) hremZ
    have hnfEq : b2NumFull (pushValsBytes vals).size = blkIdx := by
      rw [pushValsBytes_size]; unfold b2NumFull
      by_cases hlen0 : vals.length = 0
      · simp [hlen0]; omega
      · have h8ne : 8 * vals.length ≠ 0 := by omega
        simp only [h8ne, ↓reduceIte]
        have hremLe16 : rem ≤ 16 := by dsimp only [takeN] at hrz; omega
        have hremPos : rem > 0 := by omega
        omega
    have hFinalCounter : (stM.mem Ram.B2_NEXT_H).c0.toNat =
        b2Next0 + 26 * (b2NumFull (8 * vals.length) + 1) := by
      have hfull := hnfEq
      rw [pushValsBytes_size] at hfull
      rw [hMBN, hfull]
      dsimp only [GoldilocksExt5.embed]
      rw [gl_add_toNat_of_lt (by
        rw [gl_toNat_ofNat_of_lt (by rw [gl_order_val]; decide)]
        have hord := gl_order_val
        clear * - hhCurOrd hord
        omega), gl_toNat_ofNat_of_lt (by rw [gl_order_val]; decide), hb2Eq]
      omega
    have hTotEq : 128 * blkIdx + 8 * takeN = (pushValsBytes vals).size := by
      rw [pushValsBytes_size]; dsimp only [takeN, rem] at hrz ⊢; omega
    obtain ⟨fc3, stc3, hfc3, hsc3, hpcc3, ⟨_, hqc3⟩, hrunc3⟩ :=
      exec_loadMem (codeAt_head hcLastHdr) fc2 stc2 (by rw [hstc2]) trivial hrunc2
    have hsc3_eq : stc3.r0 = Goldilocks.ofNat (if blkIdx = 0 then 1 else 0) ∧
        stc3.r1 = Goldilocks.ofNat 0 ∧ stc3.mem = stM.mem := by
      rw [hqc3, hstc2]; simp [hsc1_eq.2.1, hsc1_eq.2.2, hAS3, hMS3, GoldilocksExt5.embed]
    obtain ⟨fc4, stc4, hfc4, hsc4, hrunc4, hbrF⟩ :=
      exec_beq_split (rs := 1) (target := pc + 275) (by decide) (by clear * - hpcOrd; omega)
        (codeAt_head (codeAt_tail hcLastHdr)) hpcc3 hrunc3
    by_cases hb0 : blkIdx = 0
    · rcases hbrF with ⟨heq, _⟩ | ⟨_, hstc4⟩
      · simp only [VmState.getReg, hsc3_eq.1, hsc3_eq.2.1, hb0, ↓reduceIte] at heq
        exact absurd (gl_ofNat_inj_of_lt (by rw [gl_order_val]; decide) (by rw [gl_order_val]; decide) heq) (by decide)
      · obtain ⟨fc5, stc5, hfc5, hsc5, hpcc5, ⟨_, _, hcomp, hmc5⟩, hrunc5⟩ :=
          exec_emitB2CompressInitClean (pc := pc + 261) (hAddr := StdRam.S5)
            (tAddr := StdRam.S4) (dpAddr := StdRam.S0) (by decide) (by decide) (by decide) hcC11
            fc4 stc4 (by rw [hstc4]) trivial hrunc4
        obtain ⟨fc6, stc6, hfc6, hsc6, hpcc6, hqc6, hrunc6⟩ :=
          exec_jmp (pc := pc + 274) (target := pc + 288) (by clear * - hpcOrd; omega) (codeAt_head hcJ11)
            fc5 stc5 (by clear * - hpcc5; omega) trivial hrunc5
        have hm6 : stc6.mem = stM.mem := by rw [hqc6, hmc5, hstc4, hsc3_eq.2.2]
        have hDig : tape.b2Table (stc6.mem StdRam.S5).c0.toNat = Blake2b.hashWithInit h0 (pushValsBytes vals) := by
          have hm4 : stc4.mem = stM.mem := by rw [hstc4, hsc3_eq.2.2]
          have hS0d : (stM.mem StdRam.S0).c0.toNat = domId := by
            simp only [hb0, ↓reduceIte] at hMS0; rw [hMS0, GoldilocksExt5.embed]
            exact gl_toNat_ofNat_of_lt (by rw [gl_order_val]; unfold numBlake2bDomains at hdom; omega)
          have hS4t : (stM.mem StdRam.S4).c0.toNat = (pushValsBytes vals).size := by
            rw [hMS4, hTotEq, GoldilocksExt5.embed]
            exact gl_toNat_ofNat_of_lt (by rw [gl_order_val, pushValsBytes_size]; omega)
          simp only [hm4, hMS5, hS0d, hS4t, GoldilocksExt5.embed, hMPack] at hcomp
          rw [hm6, hMS5]; dsimp only [GoldilocksExt5.embed]; rw [hcomp]
          have hLz := hashWithInit_from_lazy h0 (pushValsBytes vals) (by rw [pushValsBytes_size]; exact hlen)
          simpa only [hnfEq, hb0, chainBlocks, h0, blkAt, ↓reduceIte] using hLz
        exact Or.inl ⟨fc6, stc6,
          by clear * - hfc1 hfc2 hfc3 hfc4 hfc5 hfc6; omega,
          by clear * - hsc1 hsc2 hsc3 hsc4 hsc5 hsc6; omega,
          hpcc6, by rw [hm6, hMS15], hDig, by rw [hm6, hFinalCounter],
          fun a ha => by rw [hm6, hMFr a ha], hrunc6⟩
    · rcases hbrF with ⟨_, hstc4⟩ | ⟨hne, _⟩
      · obtain ⟨fc5, stc5, hfc5, hsc5, hpcc5, ⟨_, _, hcomp, hmc5⟩, hrunc5⟩ :=
          exec_emitB2CompressInitClean (pc := pc + 275) (hAddr := StdRam.S5)
            (tAddr := StdRam.S4) (dpAddr := StdRam.S0) (by decide) (by decide) (by decide) hcC10
            fc4 stc4 (by rw [hstc4]) trivial hrunc4
        have hm5 : stc5.mem = stM.mem := by rw [hmc5, hstc4, hsc3_eq.2.2]
        have hDig : tape.b2Table (stc5.mem StdRam.S5).c0.toNat = Blake2b.hashWithInit h0 (pushValsBytes vals) := by
          have hm4 : stc4.mem = stM.mem := by rw [hstc4, hsc3_eq.2.2]
          have hS4t : (stM.mem StdRam.S4).c0.toNat = (pushValsBytes vals).size := by
            rw [hMS4, hTotEq, GoldilocksExt5.embed]
            exact gl_toNat_ofNat_of_lt (by rw [gl_order_val, pushValsBytes_size]; omega)
          simp only [hm4, hMS5, hS4t, GoldilocksExt5.embed, hMPack] at hcomp
          rw [hm5, hMS5]; dsimp only [GoldilocksExt5.embed]; rw [hcomp]
          simp only [hb0, ↓reduceIte] at hHprev
          rw [hHprev]
          have hLz := hashWithInit_from_lazy h0 (pushValsBytes vals) (by rw [pushValsBytes_size]; exact hlen)
          simpa only [hnfEq, blkAt, Bool.false_eq_true, ↓reduceIte] using hLz
        exact Or.inl ⟨fc5, stc5,
          by clear * - hfc1 hfc2 hfc3 hfc4 hfc5; omega,
          by clear * - hsc1 hsc2 hsc3 hsc4 hsc5; omega,
          by clear * - hpcc5; omega, by rw [hm5, hMS15], hDig, by rw [hm5, hFinalCounter],
          fun a ha => by rw [hm5, hMFr a ha], hrunc5⟩
      · simp only [VmState.getReg, hsc3_eq.1, hsc3_eq.2.1, hb0, ↓reduceIte] at hne
        exact absurd rfl hne
  · simp only [VmState.getReg, hsc1_eq.1, hsc1_eq.2.1] at hremNz
    have hremPos : rem - takeN > 0 := by
      by_contra h0
      have hz : rem - takeN = 0 := by omega
      exact hremNz (by rw [hz])
    have htake16 : takeN = 16 := by dsimp only [takeN] at hremPos ⊢; omega
    have hnextLt : 16 * (blkIdx + 1) < vals.length := by omega
    obtain ⟨fc3, stc3, hfc3, hsc3, hpcc3, ⟨_, hqc3⟩, hrunc3⟩ :=
      exec_loadMem (codeAt_head (codeAt_tail (codeAt_tail hcCompHdr))) fc2 stc2 (by rw [hstc2]) trivial hrunc2
    have hsc3_eq : stc3.r0 = Goldilocks.ofNat (if blkIdx = 0 then 1 else 0) ∧
        stc3.r1 = Goldilocks.ofNat 0 ∧ stc3.mem = stM.mem := by
      rw [hqc3, hstc2]; simp [hsc1_eq.2.1, hsc1_eq.2.2, hAS3, hMS3, GoldilocksExt5.embed]
    obtain ⟨fc4, stc4, hfc4, hsc4, hrunc4, hbrF⟩ :=
      exec_beq_split (rs := 1) (target := pc + 238) (by decide) (by clear * - hpcOrd; omega)
        (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hcCompHdr)))) hpcc3 hrunc3
    have hAtNext : ∃ fN stN, fN < fc4 ∧ stc4.step < stN.step ∧ stN.pc = pc + 251 ∧
        tape.b2Table hCur.toNat = (chainBlocks h0 blkAt 0 0 0 (blkIdx + 1)).1 ∧
        stN.mem = stM.mem ∧
        runMicroVmFuel prog pubIo memSize tape fN stN = some true := by
      have hcbStep : Blake2b.compress (chainBlocks h0 blkAt 0 0 0 blkIdx).1 (blkAt blkIdx)
          (128 * (blkIdx + 1)).toUInt64 0 false = (chainBlocks h0 blkAt 0 0 0 (blkIdx + 1)).1 := by
        rw [chainBlocks_split_last]
        have hct := chainBlocks_tLo h0 blkAt 0 blkIdx (by omega)
        rcases hcb : chainBlocks h0 blkAt 0 0 0 blkIdx with ⟨h1, t1, t2⟩
        rw [hcb] at hct; simp only [Prod.mk.injEq] at hct; rcases hct with ⟨rfl, rfl⟩
        dsimp only
        have h128 : (128 : UInt64) = (128 : Nat).toUInt64 := rfl
        rw [h128, addCounter_u32 (128 * blkIdx) 128 (by omega)]
        have hadd : 128 * blkIdx + 128 = 128 * (blkIdx + 1) := by omega
        simp [hadd]
      have hS4t : (stM.mem StdRam.S4).c0.toNat = 128 * (blkIdx + 1) := by
        rw [hMS4, htake16, GoldilocksExt5.embed]
        have h1 : 128 * blkIdx + 8 * 16 = 128 * (blkIdx + 1) := by omega
        rw [h1]; exact gl_toNat_ofNat_of_lt (by rw [gl_order_val]; omega)
      by_cases hb0 : blkIdx = 0
      · rcases hbrF with ⟨heq, _⟩ | ⟨_, hstc4⟩
        · simp only [VmState.getReg, hsc3_eq.1, hsc3_eq.2.1, hb0, ↓reduceIte] at heq
          exact absurd (gl_ofNat_inj_of_lt (by rw [gl_order_val]; decide) (by rw [gl_order_val]; decide) heq) (by decide)
        · obtain ⟨fc5, stc5, hfc5, hsc5, hpcc5, ⟨_, _, hcomp, hmc5⟩, hrunc5⟩ :=
            exec_emitB2CompressInitClean (pc := pc + 224) (hAddr := StdRam.S5)
              (tAddr := StdRam.S4) (dpAddr := StdRam.S0) (by decide) (by decide) (by decide) hcC01
              fc4 stc4 (by rw [hstc4]) trivial hrunc4
          obtain ⟨fc6, stc6, hfc6, hsc6, hpcc6, hqc6, hrunc6⟩ :=
            exec_jmp (pc := pc + 237) (target := pc + 251) (by clear * - hpcOrd; omega) (codeAt_head hcJ01)
              fc5 stc5 (by clear * - hpcc5; omega) trivial hrunc5
          have hm4 : stc4.mem = stM.mem := by rw [hstc4, hsc3_eq.2.2]
          have hS0d : (stM.mem StdRam.S0).c0.toNat = domId := by
            simp only [hb0, ↓reduceIte] at hMS0; rw [hMS0, GoldilocksExt5.embed]
            exact gl_toNat_ofNat_of_lt (by rw [gl_order_val]; unfold numBlake2bDomains at hdom; omega)
          simp only [hm4, hMS5, hS0d, hS4t, GoldilocksExt5.embed, hMPack] at hcomp
          exact ⟨fc6, stc6, by clear * - hfc5 hfc6; omega, by clear * - hsc5 hsc6; omega, hpcc6,
            by rw [hcomp, ← hcbStep]; simp [hb0, chainBlocks, h0, blkAt],
            by rw [hqc6, hmc5, hm4], hrunc6⟩
      · rcases hbrF with ⟨_, hstc4⟩ | ⟨hne, _⟩
        · obtain ⟨fc5, stc5, hfc5, hsc5, hpcc5, ⟨_, _, hcomp, hmc5⟩, hrunc5⟩ :=
            exec_emitB2CompressInitClean (pc := pc + 238) (hAddr := StdRam.S5)
              (tAddr := StdRam.S4) (dpAddr := StdRam.S0) (by decide) (by decide) (by decide) hcC00
              fc4 stc4 (by rw [hstc4]) trivial hrunc4
          have hm4 : stc4.mem = stM.mem := by rw [hstc4, hsc3_eq.2.2]
          simp only [hm4, hMS5, hS4t, GoldilocksExt5.embed, hMPack, Bool.false_eq_true, ↓reduceIte] at hcomp
          simp only [hb0, ↓reduceIte] at hHprev
          exact ⟨fc5, stc5, hfc5, hsc5, by clear * - hpcc5; omega,
            by rw [hcomp, hHprev]; exact hcbStep, by rw [hmc5, hm4], hrunc5⟩
        · simp only [VmState.getReg, hsc3_eq.1, hsc3_eq.2.1, hb0, ↓reduceIte] at hne
          exact absurd rfl hne
    obtain ⟨fN, stN, hfN, hsN, hpcN, hChainNext, hmN, hrunN⟩ := hAtNext
    obtain ⟨fn0, stn0, hfn0, hsn0, hpcn0, hqn0, hrunn0⟩ :=
      exec_emitSetReg_ne0 (pc := pc + 251) (dst := 1) (val := 0) (by decide) (by decide) hcNB0 fN stN hpcN trivial hrunN
    obtain ⟨fn1, stn1, hfn1, hsn1, hpcn1, hqn1, hrunn1⟩ := exec_moviNat 0 (codeAt_head hcNB6) fn0 stn0 hpcn0 trivial hrunn0
    obtain ⟨fn2, stn2, hfn2, hsn2, hpcn2, hqn2, hrunn2⟩ := exec_ext5FromR0 (codeAt_head (codeAt_tail hcNB6)) fn1 stn1 hpcn1 trivial hrunn1
    obtain ⟨fn3, stn3, hfn3, hsn3, hpcn3, ⟨_, hqn3⟩, hrunn3⟩ := exec_storeMem (codeAt_head (codeAt_tail (codeAt_tail hcNB6))) fn2 stn2 hpcn2 trivial hrunn2
    obtain ⟨fn4, stn4, hfn4, hsn4, hpcn4, ⟨_, hqn4⟩, hrunn4⟩ := exec_loadMem (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hcNB6)))) fn3 stn3 hpcn3 trivial hrunn3
    obtain ⟨fn5, stn5, hfn5, hsn5, hpcn5, ⟨_, hqn5⟩, hrunn5⟩ := exec_storeMem (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hcNB6))))) fn4 stn4 hpcn4 trivial hrunn4
    obtain ⟨fn6, stn6, hfn6, hsn6, hpcn6, hqn6, hrunn6⟩ :=
      exec_jmp (pc := pc + 258) (target := pc + 17) (by clear * - hpcOrd; omega)
        (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hcNB6))))))
        fn5 stn5 (by clear * - hpcn5; omega) trivial hrunn5
    have hm6 : stn6.mem = memWrite (memWrite stM.mem
        StdRam.S3 (GoldilocksExt5.embed (Goldilocks.ofNat 0)))
        StdRam.S0 (GoldilocksExt5.embed hCur) := by
      rw [hqn6, hqn5, hqn4, hqn3, hqn2, hqn1, hqn0]
      simp [VmState.setReg, hmN,
        zero_add_hvs (a := StdRam.S3) (by decide),
        zero_add_hvs (a := StdRam.S5) (by decide),
        zero_add_hvs (a := StdRam.S0) (by decide),
        memWrite_ne (show StdRam.S5 ≠ StdRam.S3 by decide), hMS5]
    refine Or.inr ⟨fn6, stn6,
      by clear * - hfc1 hfc2 hfc3 hfc4 hfN hfn0 hfn1 hfn2 hfn3 hfn4 hfn5 hfn6; omega,
      by clear * - hsc1 hsc2 hsc3 hsc4 hsN hsn0 hsn1 hsn2 hsn3 hsn4 hsn5 hsn6; omega,
      hpcn6, hnextLt,
      by rw [hm6, memWrite_ne (by decide), memWrite_ne (by decide), hMS15],
      (by rw [hm6, memWrite_ne (by decide), memWrite_ne (by decide), hMS1, htake16]; congr 2),
      (by rw [hm6, memWrite_ne (by decide), memWrite_ne (by decide), hMS2, htake16]; congr 2),
      by rw [hm6, memWrite_ne (by decide), memWrite_same],
      (by rw [hm6, memWrite_ne (by decide), memWrite_ne (by decide), hMS4, htake16]; congr 2),
      (by rw [hm6, memWrite_same]; exact hChainNext), ?_, ?_, hrunn6⟩
    · rw [hm6, memWrite_ne (by decide), memWrite_ne (by decide), hMBN]
      dsimp only [GoldilocksExt5.embed]
      rw [gl_add_toNat_of_lt (by rw [gl_toNat_ofNat_of_lt (by rw [gl_order_val]; decide)]; have hord := gl_order_val; clear * - hhCurOrd hord; omega),
          gl_toNat_ofNat_of_lt (by rw [gl_order_val]; decide), hb2Eq]; omega
    · intro a ha
      have hne : a ≠ StdRam.S0 ∧ a ≠ StdRam.S3 := by
        unfold HvsFootprint at ha; exact ⟨fun h => ha (by simp [h]), fun h => ha (by simp [h])⟩
      rw [hm6, memWrite_ne hne.1, memWrite_ne hne.2, hMFr a ha]

private theorem exec_hvs_compress {pc retPc domId base blkIdx : Nat} {hCur : Goldilocks}
    {vals : List Goldilocks} {mem0 : Nat → GoldilocksExt5} {b2Next0 : Nat}
    (hpcOrd : pc + 295 < Goldilocks.order) (hdom : domId < numBlake2bDomains)
    (hlen : 8 * vals.length < 2 ^ 32)
    (hblkOk : blkIdx = 0 ∨ 16 * blkIdx < vals.length) (hblkLe : 16 * blkIdx ≤ vals.length)
    (hhCurOrd : 8 * hCur.toNat + 8 < Goldilocks.order)
    (hb2Eq : hCur.toNat = b2Next0 + 26 * blkIdx)
    (hcCompHdr : CodeAt prog (pc + 220) [insLoadMem StdRam.S2, insBeq 1 (pc + 259), insLoadMem StdRam.S3, insBeq 1 (pc + 238)])
    (hcC01 : CodeAt prog (pc + 224) (emitB2CompressInitClean StdRam.S5 StdRam.S4 false true StdRam.S0))
    (hcJ01 : CodeAt prog (pc + 237) [insJmp (pc + 251)])
    (hcC00 : CodeAt prog (pc + 238) (emitB2CompressInitClean StdRam.S5 StdRam.S4 false false StdRam.S0))
    (hcNB0 : CodeAt prog (pc + 251) (emitSetReg 1 0))
    (hcNB6 : CodeAt prog (pc + 253) [insMoviNat 0, insExt5FromR0, insStoreMem StdRam.S3, insLoadMem StdRam.S5, insStoreMem StdRam.S0, insJmp (pc + 17)])
    (hcLastHdr : CodeAt prog (pc + 259) [insLoadMem StdRam.S3, insBeq 1 (pc + 275)])
    (hcC11 : CodeAt prog (pc + 261) (emitB2CompressInitClean StdRam.S5 StdRam.S4 true true StdRam.S0))
    (hcJ11 : CodeAt prog (pc + 274) [insJmp (pc + 288)])
    (hcC10 : CodeAt prog (pc + 275) (emitB2CompressInitClean StdRam.S5 StdRam.S4 true false StdRam.S0))
    {fM : Nat} {stM : VmState}
    (hpcM : stM.pc = pc + 220) (hMR1 : stM.r1 = Goldilocks.ofNat 0)
    (hMPack : packTableBlock tape.packTable hCur.toNat = bytesBlock (pushValsBytes vals) (128 * blkIdx))
    (hMS15 : stM.mem StdRam.S15 = GoldilocksExt5.embed (Goldilocks.ofNat retPc))
    (hMS0 : if blkIdx = 0 then
        stM.mem StdRam.S0 = GoldilocksExt5.embed (Goldilocks.ofNat domId)
      else
        tape.b2Table (stM.mem StdRam.S0).c0.toNat =
          (chainBlocks (blake2bDomainH0 domId) (fun i => bytesBlock (pushValsBytes vals) (128 * i)) 0 0 0 blkIdx).1)
    (hMS1 : stM.mem StdRam.S1 = GoldilocksExt5.embed (Goldilocks.ofNat (base + 16 * blkIdx + min 16 (vals.length - 16 * blkIdx))))
    (hMS2 : stM.mem StdRam.S2 = GoldilocksExt5.embed (Goldilocks.ofNat (vals.length - 16 * blkIdx - min 16 (vals.length - 16 * blkIdx))))
    (hMS3 : stM.mem StdRam.S3 = GoldilocksExt5.embed (Goldilocks.ofNat (if blkIdx = 0 then 1 else 0)))
    (hMS4 : stM.mem StdRam.S4 = GoldilocksExt5.embed (Goldilocks.ofNat (128 * blkIdx + 8 * min 16 (vals.length - 16 * blkIdx))))
    (hMS5 : stM.mem StdRam.S5 = GoldilocksExt5.embed hCur)
    (hMBN : stM.mem Ram.B2_NEXT_H = GoldilocksExt5.embed (hCur.add (Goldilocks.ofNat 26)))
    (hMFr : MemAgreeOn (fun a => ¬ HvsFootprint a) mem0 stM.mem)
    (hrunM : runMicroVmFuel prog pubIo memSize tape fM stM = some true) :
    let h0 : Digest64 := blake2bDomainH0 domId
    let blkAt : Nat → Block := fun i => bytesBlock (pushValsBytes vals) (128 * i)
    (∃ f' st', f' < fM ∧ stM.step < st'.step ∧ st'.pc = pc + 288 ∧
      st'.mem StdRam.S15 = GoldilocksExt5.embed (Goldilocks.ofNat retPc) ∧
      tape.b2Table (st'.mem StdRam.S5).c0.toNat = Blake2b.hashWithInit h0 (pushValsBytes vals) ∧
      MemAgreeOn (fun a => ¬ HvsFootprint a) mem0 st'.mem ∧
      runMicroVmFuel prog pubIo memSize tape f' st' = some true) ∨
    (∃ f' st', f' < fM ∧ stM.step < st'.step ∧ st'.pc = pc + 17 ∧
      16 * (blkIdx + 1) < vals.length ∧
      st'.mem StdRam.S15 = GoldilocksExt5.embed (Goldilocks.ofNat retPc) ∧
      st'.mem StdRam.S1 = GoldilocksExt5.embed (Goldilocks.ofNat (base + 16 * (blkIdx + 1))) ∧
      st'.mem StdRam.S2 = GoldilocksExt5.embed (Goldilocks.ofNat (vals.length - 16 * (blkIdx + 1))) ∧
      st'.mem StdRam.S3 = GoldilocksExt5.embed (Goldilocks.ofNat 0) ∧
      st'.mem StdRam.S4 = GoldilocksExt5.embed (Goldilocks.ofNat (128 * (blkIdx + 1))) ∧
      tape.b2Table (st'.mem StdRam.S0).c0.toNat = (chainBlocks h0 blkAt 0 0 0 (blkIdx + 1)).1 ∧
      (st'.mem Ram.B2_NEXT_H).c0.toNat = b2Next0 + 26 * (blkIdx + 1) ∧
      MemAgreeOn (fun a => ¬ HvsFootprint a) mem0 st'.mem ∧
      runMicroVmFuel prog pubIo memSize tape f' st' = some true) := by
  have result := exec_hvs_compress_with_bound (base := base) (vals := vals)
    hpcOrd hdom hlen hblkOk hblkLe hhCurOrd hb2Eq
    hcCompHdr hcC01 hcJ01 hcC00 hcNB0 hcNB6 hcLastHdr hcC11 hcJ11 hcC10
    hpcM hMR1 hMPack hMS15 hMS0 hMS1 hMS2 hMS3 hMS4 hMS5 hMBN hMFr hrunM
  rcases result with ⟨f, s, hf, hstep, hpc, h15, hDig, _, hFr, hrun⟩ | next
  · exact .inl ⟨f, s, hf, hstep, hpc, h15, hDig, hFr, hrun⟩
  · exact .inr next

/-- Exactly 26 handles are allocated per block, including the final block
even when the value slice is empty. -/
theorem exec_subB2HashValSlice_with_bound {pc retPc domId base : Nat} {vals : List Goldilocks}
    (hret : retPc < Goldilocks.order) (hpcOrd : pc + 295 < Goldilocks.order)
    (hdom : domId < numBlake2bDomains)
    (hlen : 8 * vals.length < 2 ^ 32)
    (hbaseOrd : base + vals.length + 16 < Goldilocks.order)
    (hbaseDisj : ∀ i < vals.length, ¬ HvsFootprint (base + i))
    (hcode : CodeAt prog pc (emitSubB2HashValSlice pc)) :
    ExecLeadsP prog pubIo memSize tape pc retPc
      (fun st => st.r3 = Goldilocks.ofNat retPc ∧
        st.mem Ram.ARG0 = GoldilocksExt5.embed (Goldilocks.ofNat domId) ∧
        st.mem Ram.ARG1 = GoldilocksExt5.embed (Goldilocks.ofNat base) ∧
        st.mem Ram.ARG2 = GoldilocksExt5.embed (Goldilocks.ofNat vals.length) ∧
        8 * ((st.mem Ram.B2_NEXT_H).c0.toNat + 26 * (vals.length / 16 + 2)) + 8 < Goldilocks.order ∧
        (∀ i (hi : i < vals.length), (st.mem (base + i)).c0 = vals[i]'hi))
      (fun st0 st1 =>
        (st1.mem Ram.B2_NEXT_H).c0.toNat =
          (st0.mem Ram.B2_NEXT_H).c0.toNat + 26 * (b2NumFull (8 * vals.length) + 1) ∧
        tape.b2Table (st1.mem Ram.RET0).c0.toNat =
          Blake2b.hashWithInit (blake2bDomainH0 domId) (pushValsBytes vals) ∧
        st1.r3 = st0.r3 ∧
        MemAgreeOn (fun a => ¬ HvsFootprint a) st0.mem st1.mem) := by
  intro fuel st0 hpc ⟨hr3, hArg0, hArg1, hArg2, hhBound, hVals⟩ hrun0
  -- Peel `emitSubB2HashValSlice` from the right along Lean's left-associated `++` spine (`O(1)`, zero `whnf`!).
  have hlen41 : (emitSubB2HashValSlice pc).length = 295 := emitSubB2HashValSlice_length pc
  unfold emitSubB2HashValSlice at hcode hlen41; dsimp only at hcode hlen41
  have hSRlen : (emitSetReg 1 0).length = 2 := by simp [emitSetReg]
  have ⟨p40, hcD5, l40⟩ := codeAt_peel_right hcode hlen41 (nx := 290) (ny := 5) rfl
  have ⟨p39, hcD0, l39⟩ := codeAt_peel_right p40 l40 (nx := 288) (ny := 2) hSRlen
  have ⟨p38, hcC10, l38⟩ := codeAt_peel_right p39 l39 (nx := 275) (ny := 13) (emitB2CompressInitClean_length ..)
  have ⟨p37, hcJ11, l37⟩ := codeAt_peel_right p38 l38 (nx := 274) (ny := 1) rfl
  have ⟨p36, hcC11, l36⟩ := codeAt_peel_right p37 l37 (nx := 261) (ny := 13) (emitB2CompressInitClean_length ..)
  have ⟨p35, hcLastHdr, l35⟩ := codeAt_peel_right p36 l36 (nx := 259) (ny := 2) rfl
  have ⟨p34, hcNB6, l34⟩ := codeAt_peel_right p35 l35 (nx := 253) (ny := 6) rfl
  have ⟨p33, hcNB0, l33⟩ := codeAt_peel_right p34 l34 (nx := 251) (ny := 2) hSRlen
  have ⟨p32, hcC00, l32⟩ := codeAt_peel_right p33 l33 (nx := 238) (ny := 13) (emitB2CompressInitClean_length ..)
  have ⟨p31, hcJ01, l31⟩ := codeAt_peel_right p32 l32 (nx := 237) (ny := 1) rfl
  have ⟨p30, hcC01, l30⟩ := codeAt_peel_right p31 l31 (nx := 224) (ny := 13) (emitB2CompressInitClean_length ..)
  have ⟨p29, hcCompHdr, l29⟩ := codeAt_peel_right p30 l30 (nx := 220) (ny := 4) rfl
  have ⟨p28, hcFeedP, l28⟩ := codeAt_peel_right p29 l29 (nx := 205) (ny := 15) rfl
  have ⟨p27, hcW1Z, l27⟩ := codeAt_peel_right p28 l28 (nx := 202) (ny := 3) rfl
  have ⟨p26, hcW1St, l26⟩ := codeAt_peel_right p27 l27 (nx := 200) (ny := 2) rfl
  have ⟨p25, hcW1S, l25⟩ := codeAt_peel_right p26 l26 (nx := 198) (ny := 2) hSRlen
  have ⟨p24, hcW1, l24⟩ := codeAt_peel_right p25 l25 (nx := 181) (ny := 17) rfl
  have ⟨p23, hcW0Z, l23⟩ := codeAt_peel_right p24 l24 (nx := 178) (ny := 3) rfl
  have ⟨p22, hcW0St, l22⟩ := codeAt_peel_right p23 l23 (nx := 176) (ny := 2) rfl
  have ⟨p21, hcW0S, l21⟩ := codeAt_peel_right p22 l22 (nx := 174) (ny := 2) hSRlen
  have ⟨p20, hcW0, l20⟩ := codeAt_peel_right p21 l21 (nx := 157) (ny := 17) rfl
  have ⟨p19, hcPH4, l19⟩ := codeAt_peel_right p20 l20 (nx := 153) (ny := 4) rfl
  have ⟨p18, hcPH0, l18⟩ := codeAt_peel_right p19 l19 (nx := 151) (ny := 2) hSRlen
  have ⟨p17, hcPI3, l17⟩ := codeAt_peel_right p18 l18 (nx := 148) (ny := 3) rfl
  have ⟨p16, hcPI0, l16⟩ := codeAt_peel_right p17 l17 (nx := 146) (ny := 2) hSRlen
  have ⟨p15, hcFE5, l15⟩ := codeAt_peel_right p16 l16 (nx := 141) (ny := 5) rfl
  have ⟨p14, hcFE0, l14⟩ := codeAt_peel_right p15 l15 (nx := 139) (ny := 2) hSRlen
  have ⟨p13, hcFP7, l13⟩ := codeAt_peel_right p14 l14 (nx := 129) (ny := 10) (by simp [emitHvsFastPair_length])
  have ⟨p12, hcFP6, l12⟩ := codeAt_peel_right p13 l13 (nx := 117) (ny := 12) (by simp [emitHvsFastPair_length])
  have ⟨p11, hcFP5, l11⟩ := codeAt_peel_right p12 l12 (nx := 105) (ny := 12) (by simp [emitHvsFastPair_length])
  have ⟨p10, hcFP4, l10⟩ := codeAt_peel_right p11 l11 (nx := 93) (ny := 12) (by simp [emitHvsFastPair_length])
  have ⟨p9, hcFP3, l9⟩ := codeAt_peel_right p10 l10 (nx := 81) (ny := 12) (by simp [emitHvsFastPair_length])
  have ⟨p8, hcFP2, l8⟩ := codeAt_peel_right p9 l9 (nx := 69) (ny := 12) (by simp [emitHvsFastPair_length])
  have ⟨p7, hcFP1, l7⟩ := codeAt_peel_right p8 l8 (nx := 57) (ny := 12) (by simp [emitHvsFastPair_length])
  have ⟨p6, hcFP0, l6⟩ := codeAt_peel_right p7 l7 (nx := 47) (ny := 10) (by simp [emitHvsFastPair_length])
  have ⟨p5, hcF10, l5⟩ := codeAt_peel_right p6 l6 (nx := 37) (ny := 10) rfl
  have ⟨p4, hcF0, l4⟩ := codeAt_peel_right p5 l5 (nx := 35) (ny := 2) hSRlen
  have ⟨p3, hcChk16, l3⟩ := codeAt_peel_right p4 l4 (nx := 25) (ny := 10) rfl
  have ⟨p2, hcAlloc, l2⟩ := codeAt_peel_right p3 l3 (nx := 17) (ny := 8) emitAllocB2H_length
  have ⟨hcProS, hcPro15, _⟩ := codeAt_peel_right p2 l2 (nx := 2) (ny := 15) rfl
  clear hcode hlen41 p40 l40 p39 l39 p38 l38 p37 l37 p36 l36 p35 l35 p34 l34 p33 l33 p32 l32 p31 l31
    p30 l30 p29 l29 p28 l28 p27 l27 p26 l26 p25 l25 p24 l24 p23 l23 p22 l22 p21 l21 p20 l20
    p19 l19 p18 l18 p17 l17 p16 l16 p15 l15 p14 l14 p13 l13 p12 l12 p11 l11 p10 l10 p9 l9
    p8 l8 p7 l7 p6 l6 p5 l5 p4 l4 p3 l3 p2 l2 hSRlen
  -- Execute prologue (`pc .. pc + 17`):
  obtain ⟨fp0, stp0, hfp0, hsp0, hpcp0, hqp0, hrunp0⟩ :=
    exec_emitSetReg_ne0 (dst := 1) (val := 0) (by decide) (by decide) hcProS fuel st0 hpc trivial hrun0
  have hAS15 := zero_add_hvs (a := StdRam.S15) (by decide)
  have hAA0 := zero_add_hvs (a := Ram.ARG0) (by decide)
  have hAA1 := zero_add_hvs (a := Ram.ARG1) (by decide)
  have hAA2 := zero_add_hvs (a := Ram.ARG2) (by decide)
  have hAS0 := zero_add_hvs (a := StdRam.S0) (by decide)
  have hAS1 := zero_add_hvs (a := StdRam.S1) (by decide)
  have hAS2 := zero_add_hvs (a := StdRam.S2) (by decide)
  have hAS3 := zero_add_hvs (a := StdRam.S3) (by decide)
  have hAS4 := zero_add_hvs (a := StdRam.S4) (by decide)
  have hAS5 := zero_add_hvs (a := StdRam.S5) (by decide)
  have hAS6 := zero_add_hvs (a := StdRam.S6) (by decide)
  have hARET := zero_add_hvs (a := Ram.RET0) (by decide)
  have ⟨hcP_a, hcP_rest⟩ := codeAt_split (show CodeAt prog (pc + 2)
      ([insMovToR0 3, insExt5FromR0, insStoreMem StdRam.S15, insLoadMem Ram.ARG0, insStoreMem StdRam.S0] ++
      [insLoadMem Ram.ARG1, insStoreMem StdRam.S1, insLoadMem Ram.ARG2, insStoreMem StdRam.S2,
       insMoviNat 1, insExt5FromR0, insStoreMem StdRam.S3, insMoviNat 0, insExt5FromR0, insStoreMem StdRam.S4])
      from hcPro15) (n := 5)
  have ⟨hcP_b, hcP_c⟩ := codeAt_split (show CodeAt prog (pc + 2 + 5)
      ([insLoadMem Ram.ARG1, insStoreMem StdRam.S1, insLoadMem Ram.ARG2, insStoreMem StdRam.S2] ++
      [insMoviNat 1, insExt5FromR0, insStoreMem StdRam.S3, insMoviNat 0, insExt5FromR0, insStoreMem StdRam.S4])
      from hcP_rest) (n := 4)
  obtain ⟨fp1, stp1, hfp1, hsp1, hpcp1, hqp1, hrunp1⟩ := exec_movToR0 3 (by decide) (codeAt_head hcP_a) fp0 stp0 hpcp0 trivial hrunp0
  obtain ⟨fp2, stp2, hfp2, hsp2, hpcp2, hqp2, hrunp2⟩ := exec_ext5FromR0 (codeAt_head (codeAt_tail hcP_a)) fp1 stp1 hpcp1 trivial hrunp1
  obtain ⟨fp3, stp3, hfp3, hsp3, hpcp3, ⟨_, hqp3⟩, hrunp3⟩ := exec_storeMem (codeAt_head (codeAt_tail (codeAt_tail hcP_a))) fp2 stp2 hpcp2 trivial hrunp2
  obtain ⟨fp4, stp4, hfp4, hsp4, hpcp4, ⟨_, hqp4⟩, hrunp4⟩ := exec_loadMem (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hcP_a)))) fp3 stp3 hpcp3 trivial hrunp3
  obtain ⟨fp5, stp5, hfp5, hsp5, hpcp5, ⟨_, hqp5⟩, hrunp5⟩ := exec_storeMem (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hcP_a))))) fp4 stp4 hpcp4 trivial hrunp4
  have hsp5_eq : stp5.r1 = Goldilocks.ofNat 0 ∧
      stp5.mem = memWrite (memWrite st0.mem StdRam.S15 (GoldilocksExt5.embed (Goldilocks.ofNat retPc)))
        StdRam.S0 (GoldilocksExt5.embed (Goldilocks.ofNat domId)) := by
    rw [hqp5, hqp4, hqp3, hqp2, hqp1, hqp0]
    simp [VmState.setReg, VmState.getReg, hr3, hAS15, hAA0, hAS0,
      memWrite_ne (show Ram.ARG0 ≠ StdRam.S15 by decide), hArg0]
  obtain ⟨fp6, stp6, hfp6, hsp6, hpcp6, ⟨_, hqp6⟩, hrunp6⟩ := exec_loadMem (codeAt_head hcP_b) fp5 stp5 (by clear * - hpcp5; omega) trivial hrunp5
  obtain ⟨fp7, stp7, hfp7, hsp7, hpcp7, ⟨_, hqp7⟩, hrunp7⟩ := exec_storeMem (codeAt_head (codeAt_tail hcP_b)) fp6 stp6 hpcp6 trivial hrunp6
  obtain ⟨fp8, stp8, hfp8, hsp8, hpcp8, ⟨_, hqp8⟩, hrunp8⟩ := exec_loadMem (codeAt_head (codeAt_tail (codeAt_tail hcP_b))) fp7 stp7 hpcp7 trivial hrunp7
  obtain ⟨fp9, stp9, hfp9, hsp9, hpcp9, ⟨_, hqp9⟩, hrunp9⟩ := exec_storeMem (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hcP_b)))) fp8 stp8 hpcp8 trivial hrunp8
  have hsp9_eq : stp9.r1 = Goldilocks.ofNat 0 ∧
      stp9.mem = memWrite (memWrite stp5.mem StdRam.S1 (GoldilocksExt5.embed (Goldilocks.ofNat base)))
        StdRam.S2 (GoldilocksExt5.embed (Goldilocks.ofNat vals.length)) := by
    rw [hqp9, hqp8, hqp7, hqp6]
    simp [hsp5_eq.1, hsp5_eq.2, hAA1, hAS1, hAA2, hAS2,
      memWrite_ne (show Ram.ARG1 ≠ StdRam.S0 by decide),
      memWrite_ne (show Ram.ARG1 ≠ StdRam.S15 by decide),
      memWrite_ne (show Ram.ARG2 ≠ StdRam.S1 by decide),
      memWrite_ne (show Ram.ARG2 ≠ StdRam.S0 by decide),
      memWrite_ne (show Ram.ARG2 ≠ StdRam.S15 by decide), hArg1, hArg2]
  obtain ⟨fp10, stp10, hfp10, hsp10, hpcp10, hqp10, hrunp10⟩ := exec_moviNat 1 (codeAt_head hcP_c) fp9 stp9 (by clear * - hpcp9; omega) trivial hrunp9
  obtain ⟨fp11, stp11, hfp11, hsp11, hpcp11, hqp11, hrunp11⟩ := exec_ext5FromR0 (codeAt_head (codeAt_tail hcP_c)) fp10 stp10 hpcp10 trivial hrunp10
  obtain ⟨fp12, stp12, hfp12, hsp12, hpcp12, ⟨_, hqp12⟩, hrunp12⟩ := exec_storeMem (codeAt_head (codeAt_tail (codeAt_tail hcP_c))) fp11 stp11 hpcp11 trivial hrunp11
  obtain ⟨fp13, stp13, hfp13, hsp13, hpcp13, hqp13, hrunp13⟩ := exec_moviNat 0 (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hcP_c)))) fp12 stp12 hpcp12 trivial hrunp12
  obtain ⟨fp14, stp14, hfp14, hsp14, hpcp14, hqp14, hrunp14⟩ := exec_ext5FromR0 (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hcP_c))))) fp13 stp13 hpcp13 trivial hrunp13
  obtain ⟨fp15, stp15, hfp15, hsp15, hpcp15, ⟨_, hqp15⟩, hrunp15⟩ := exec_storeMem (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hcP_c)))))) fp14 stp14 hpcp14 trivial hrunp14
  have hmp15 : stp15.mem = memWrite (memWrite (memWrite (memWrite (memWrite (memWrite st0.mem
      StdRam.S15 (GoldilocksExt5.embed (Goldilocks.ofNat retPc)))
      StdRam.S0 (GoldilocksExt5.embed (Goldilocks.ofNat domId)))
      StdRam.S1 (GoldilocksExt5.embed (Goldilocks.ofNat base)))
      StdRam.S2 (GoldilocksExt5.embed (Goldilocks.ofNat vals.length)))
      StdRam.S3 (GoldilocksExt5.embed (Goldilocks.ofNat 1)))
      StdRam.S4 (GoldilocksExt5.embed (Goldilocks.ofNat 0)) := by
    rw [hqp15, hqp14, hqp13, hqp12, hqp11, hqp10]; simp [hsp9_eq.1, hsp9_eq.2, hsp5_eq.2, hAS3, hAS4]
  let h0 : Digest64 := blake2bDomainH0 domId
  let blkAt : Nat → Block := fun i => bytesBlock (pushValsBytes vals) (128 * i)
  let BlkInv : VmState → Prop := fun st =>
    ∃ blkIdx : Nat,
      (blkIdx = 0 ∨ 16 * blkIdx < vals.length) ∧
      16 * blkIdx ≤ vals.length ∧
      st.mem StdRam.S15 = GoldilocksExt5.embed (Goldilocks.ofNat retPc) ∧
      st.mem StdRam.S1 = GoldilocksExt5.embed (Goldilocks.ofNat (base + 16 * blkIdx)) ∧
      st.mem StdRam.S2 = GoldilocksExt5.embed (Goldilocks.ofNat (vals.length - 16 * blkIdx)) ∧
      st.mem StdRam.S3 = GoldilocksExt5.embed (Goldilocks.ofNat (if blkIdx = 0 then 1 else 0)) ∧
      st.mem StdRam.S4 = GoldilocksExt5.embed (Goldilocks.ofNat (128 * blkIdx)) ∧
      (if blkIdx = 0 then
        st.mem StdRam.S0 = GoldilocksExt5.embed (Goldilocks.ofNat domId)
       else
        tape.b2Table (st.mem StdRam.S0).c0.toNat = (chainBlocks h0 blkAt 0 0 0 blkIdx).1) ∧
      (st.mem Ram.B2_NEXT_H).c0.toNat = (st0.mem Ram.B2_NEXT_H).c0.toNat + 26 * blkIdx ∧
      MemAgreeOn (fun a => ¬ HvsFootprint a) st0.mem st.mem
  let BlkDone : VmState → Prop := fun st =>
    (st.mem Ram.B2_NEXT_H).c0.toNat =
      (st0.mem Ram.B2_NEXT_H).c0.toNat + 26 * (b2NumFull (8 * vals.length) + 1) ∧
    st.mem StdRam.S15 = GoldilocksExt5.embed (Goldilocks.ofNat retPc) ∧
    tape.b2Table (st.mem StdRam.S5).c0.toNat = Blake2b.hashWithInit h0 (pushValsBytes vals) ∧
    MemAgreeOn (fun a => ¬ HvsFootprint a) st0.mem st.mem
  -- One outer-block iteration (`pc + 17` -> `pc + 17` or `pc + 288`):
  have hblkStep : ∀ (f : Nat) (st : VmState),
      st.pc = pc + 17 → BlkInv st →
      runMicroVmFuel prog pubIo memSize tape f st = some true →
      (∃ f' st', f' ≤ f ∧ st.step ≤ st'.step ∧ st'.pc = pc + 288 ∧ BlkDone st' ∧
        runMicroVmFuel prog pubIo memSize tape f' st' = some true) ∨
      (∃ f' st', f' < f ∧ st.step < st'.step ∧ st'.pc = pc + 17 ∧ BlkInv st' ∧
        (∀ stEnd, BlkDone stEnd → BlkDone stEnd) ∧
        runMicroVmFuel prog pubIo memSize tape f' st' = some true) := by
    intro f st hpcB ⟨blkIdx, hblkOk, hblkLe, hS15, hS1, hS2, hS3, hS4, hS0, hB2N, hFr⟩ hrunB
    have hblkMax : blkIdx ≤ vals.length / 16 := by omega
    have hhCurOrd : 8 * (st.mem Ram.B2_NEXT_H).c0.toNat + 8 < Goldilocks.order := by
      have : (st.mem Ram.B2_NEXT_H).c0.toNat ≤ (st0.mem Ram.B2_NEXT_H).c0.toNat + 26 * (vals.length / 16) := by
        rw [hB2N]; omega
      clear * - this hhBound; omega
    obtain ⟨fA, stA, hfA, hsA, hpcA, ⟨hr0A, hr1A, _, hmA⟩, hrunA⟩ :=
      exec_emitAllocB2H hcAlloc f st hpcB trivial hrunB
    set hCur := (st.mem Ram.B2_NEXT_H).c0
    have h8h : ((Goldilocks.ofNat 8).mul hCur).add (Goldilocks.ofNat 0) = Goldilocks.ofNat (8 * hCur.toNat) := by
      rw [gl_ofNat_zero, gl_add_zero]
      conv_lhs => rw [← gl_ofNat_toNat hCur]
      exact gl_mul_ofNat_eq 8 hCur.toNat
    have ⟨hcC5, hcC5b⟩ := codeAt_split (show CodeAt prog (pc + 25)
        ([insExt5FromR0, insStoreMem StdRam.S5, insScaleR0 8 0, insExt5FromR0, insStoreMem StdRam.S6] ++
         [insLoadMem StdRam.S2, insSubi 16, insSplitU64 splitModeU32, insMoviNat 0, insBne 1 (pc + 146)])
        from hcChk16) (n := 5)
    obtain ⟨fB, stB, hfB, hsB, hpcB', hqB, hrunB'⟩ := exec_ext5FromR0 (codeAt_head hcC5) fA stA (by clear * - hpcA; omega) trivial hrunA
    obtain ⟨fC, stC, hfC, hsC, hpcC, ⟨_, hqC⟩, hrunC⟩ := exec_storeMem (codeAt_head (codeAt_tail hcC5)) fB stB hpcB' trivial hrunB'
    obtain ⟨fD, stD, hfD, hsD, hpcD, hqD, hrunD⟩ := exec_scaleR0 8 0 (codeAt_head (codeAt_tail (codeAt_tail hcC5))) fC stC hpcC trivial hrunC
    obtain ⟨fE, stE, hfE, hsE, hpcE, hqE, hrunE⟩ := exec_ext5FromR0 (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hcC5)))) fD stD hpcD trivial hrunD
    obtain ⟨fF, stF, hfF, hsF, hpcF, ⟨_, hqF⟩, hrunF⟩ := exec_storeMem (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hcC5))))) fE stE hpcE trivial hrunE
    have hsF_eq : stF.r1 = Goldilocks.ofNat 0 ∧
        stF.mem = memWrite (memWrite (memWrite st.mem
          Ram.B2_NEXT_H (GoldilocksExt5.embed (hCur.add (Goldilocks.ofNat 26))))
          StdRam.S5 (GoldilocksExt5.embed hCur))
          StdRam.S6 (GoldilocksExt5.embed (Goldilocks.ofNat (8 * hCur.toNat))) := by
      have hsC : stC.r0 = hCur ∧ stC.r1 = Goldilocks.ofNat 0 ∧
          stC.mem = memWrite (memWrite st.mem
            Ram.B2_NEXT_H (GoldilocksExt5.embed (hCur.add (Goldilocks.ofNat 26))))
            StdRam.S5 (GoldilocksExt5.embed hCur) := by
        rw [hqC, hqB]; simp [hr0A, hr1A, hmA, hAS5]
      rw [hqF, hqE, hqD]; simp [hsC.1, hsC.2.1, hsC.2.2, hAS6, h8h]
    obtain ⟨fG, stG, hfG, hsG, hpcG, ⟨_, hqG⟩, hrunG⟩ := exec_loadMem (codeAt_head hcC5b) fF stF (by clear * - hpcF; omega) trivial hrunF
    obtain ⟨fH, stH, hfH, hsH, hpcH, hqH, hrunH⟩ := exec_subi 16 (codeAt_head (codeAt_tail hcC5b)) fG stG hpcG trivial hrunG
    obtain ⟨fI, stI, hfI, hsI, hpcI, hqI, hrunI⟩ := exec_splitU64_u32 (codeAt_head (codeAt_tail (codeAt_tail hcC5b))) fH stH hpcH trivial hrunH
    obtain ⟨fJ, stJ, hfJ, hsJ, hpcJ, hqJ, hrunJ⟩ := exec_moviNat 0 (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hcC5b)))) fI stI hpcI trivial hrunI
    set rem := vals.length - 16 * blkIdx
    set takeN := min 16 rem
    have hsJ_eq : stJ.r0 = Goldilocks.ofNat 0 ∧
        stJ.r1 = Goldilocks.ofNat (((Goldilocks.ofNat rem).sub (Goldilocks.ofNat 16)).toNat / 2 ^ 32) ∧
        stJ.mem = stF.mem := by
      rw [hqJ, hqI, hqH, hqG]; simp [hsF_eq.1, hsF_eq.2, hAS2,
        memWrite_ne (show StdRam.S2 ≠ StdRam.S6 by decide),
        memWrite_ne (show StdRam.S2 ≠ StdRam.S5 by decide),
        memWrite_ne (show StdRam.S2 ≠ Ram.B2_NEXT_H by decide), hS2, GoldilocksExt5.embed, rem]
    obtain ⟨fK, stK, hfK, hsK, hrunK, hbr16⟩ :=
      exec_bne_split (rs := 1) (target := pc + 146) (by decide) (by clear * - hpcOrd; omega)
        (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hcC5b))))) hpcJ hrunJ
    have hdiv0_iff : ((Goldilocks.ofNat rem).sub (Goldilocks.ofNat 16)).toNat / 2 ^ 32 = 0 ↔ 16 ≤ rem := by
      have h1 : (Goldilocks.ofNat rem).toNat = rem := gl_toNat_ofNat_of_lt (by rw [gl_order_val]; omega)
      have h2 : (Goldilocks.ofNat 16).toNat = 16 := gl_toNat_ofNat_of_lt (by rw [gl_order_val]; decide)
      have hiff := gl_sub_div_two32_eq_zero_iff (a := Goldilocks.ofNat rem) (b := Goldilocks.ofNat 16)
        (by rw [h1]; omega) (by rw [h2]; decide)
      simpa only [h1, h2] using hiff
    have hFfr : MemAgreeOn (fun a => ¬ HvsFootprint a) st0.mem stF.mem := fun a ha => by
      have hne : a ≠ StdRam.S6 ∧ a ≠ StdRam.S5 ∧ a ≠ Ram.B2_NEXT_H := by
        unfold HvsFootprint at ha
        exact ⟨fun h => ha (by simp [h]), fun h => ha (by simp [h]), fun h => ha (by simp [h])⟩
      rw [hsF_eq.2, memWrite_ne hne.1, memWrite_ne hne.2.1, memWrite_ne hne.2.2, hFr a ha]
    have hAtComp : ∃ fM stM, fM < fK ∧ stK.step < stM.step ∧ stM.pc = pc + 220 ∧
        stM.r1 = Goldilocks.ofNat 0 ∧
        packTableBlock tape.packTable hCur.toNat = blkAt blkIdx ∧
        stM.mem StdRam.S15 = GoldilocksExt5.embed (Goldilocks.ofNat retPc) ∧
        stM.mem StdRam.S0 = st.mem StdRam.S0 ∧
        stM.mem StdRam.S1 = GoldilocksExt5.embed (Goldilocks.ofNat (base + 16 * blkIdx + takeN)) ∧
        stM.mem StdRam.S2 = GoldilocksExt5.embed (Goldilocks.ofNat (rem - takeN)) ∧
        stM.mem StdRam.S3 = st.mem StdRam.S3 ∧
        stM.mem StdRam.S4 = GoldilocksExt5.embed (Goldilocks.ofNat (128 * blkIdx + 8 * takeN)) ∧
        stM.mem StdRam.S5 = GoldilocksExt5.embed hCur ∧
        stM.mem Ram.B2_NEXT_H = GoldilocksExt5.embed (hCur.add (Goldilocks.ofNat 26)) ∧
        MemAgreeOn (fun a => ¬ HvsFootprint a) st0.mem stM.mem ∧
        runMicroVmFuel prog pubIo memSize tape fM stM = some true := by
      rcases hbr16 with ⟨hne0, hstK⟩ | ⟨heq0, hstK⟩
      · have hremLt16 : rem < 16 := by
          by_contra hge
          have hdz := hdiv0_iff.mpr (by omega)
          simp only [VmState.getReg, hsJ_eq.1, hsJ_eq.2.1, hdz] at hne0
          exact hne0 rfl
        have htakeEq : takeN = rem := by simp [takeN]; omega
        have hmK : stK.mem = stF.mem := by rw [hstK, hsJ_eq.2.2]
        obtain ⟨fM, stM, hfM, hsM, hpcM, hR1, hPB, hD15, hD0, hD1, hD2, hD3, hD4, hD5, hDBN, hDFr, hrunM⟩ :=
          exec_hvs_partialPath (pc := pc) (retPc := retPc) (base := base) (blkIdx := blkIdx) (hCur := hCur)
            (vals := vals) (mem0 := st0.mem) (stS0 := st.mem StdRam.S0) (stS3 := st.mem StdRam.S3)
            hpcOrd hlen hblkLe hremLt16 hbaseOrd hhCurOrd hbaseDisj hVals
            hcPI0 hcPI3 hcPH0 hcPH4 hcW0 hcW0S hcW0St hcW0Z hcW1 hcW1S hcW1St hcW1Z hcFeedP
            (by rw [hstK])
            (by rw [hmK, hsF_eq.2, memWrite_ne (by decide), memWrite_ne (by decide), memWrite_ne (by decide), hS15])
            (by rw [hmK, hsF_eq.2, memWrite_ne (by decide), memWrite_ne (by decide), memWrite_ne (by decide)])
            (by rw [hmK, hsF_eq.2, memWrite_ne (by decide), memWrite_ne (by decide), memWrite_ne (by decide), hS1])
            (by rw [hmK, hsF_eq.2, memWrite_ne (by decide), memWrite_ne (by decide), memWrite_ne (by decide), hS2])
            (by rw [hmK, hsF_eq.2, memWrite_ne (by decide), memWrite_ne (by decide), memWrite_ne (by decide)])
            (by rw [hmK, hsF_eq.2, memWrite_ne (by decide), memWrite_ne (by decide), memWrite_ne (by decide), hS4])
            (by rw [hmK, hsF_eq.2, memWrite_ne (by decide), memWrite_same])
            (by rw [hmK, hsF_eq.2, memWrite_same])
            (by rw [hmK, hsF_eq.2, memWrite_ne (by decide), memWrite_ne (by decide), memWrite_same])
            (fun a ha => by rw [hmK, hFfr a ha]) hrunK
        exact ⟨fM, stM, hfM, hsM, hpcM, hR1, hPB, hD15, hD0,
          by rw [hD1, htakeEq], by rw [hD2, htakeEq, Nat.sub_self], hD3, by rw [hD4, htakeEq], hD5, hDBN, hDFr, hrunM⟩
      · simp only [VmState.getReg, hsJ_eq.1, hsJ_eq.2.1] at heq0
        have hdz : ((Goldilocks.ofNat rem).sub (Goldilocks.ofNat 16)).toNat / 2 ^ 32 = 0 := by
          have hlt : ((Goldilocks.ofNat rem).sub (Goldilocks.ofNat 16)).toNat / 2 ^ 32 < Goldilocks.order := by
            have := gl_toNat_lt_order ((Goldilocks.ofNat rem).sub (Goldilocks.ofNat 16))
            rw [gl_order_val] at *; omega
          exact (gl_ofNat_inj_of_lt (by rw [gl_order_val]; decide) hlt heq0).symm
        have hremGe16 : 16 ≤ rem := hdiv0_iff.mp hdz
        have htakeEq : takeN = 16 := by simp [takeN]; omega
        have hmK : stK.mem = stF.mem := by rw [hstK, hsJ_eq.2.2]
        obtain ⟨fM, stM, hfM, hsM, hpcM, hR1, hPB, hD15, hD0, hD1, hD2, hD3, hD4, hD5, hDBN, hDFr, hrunM⟩ :=
          exec_hvs_fast16Path (pc := pc) (retPc := retPc) (base := base) (blkIdx := blkIdx) (hCur := hCur)
            (vals := vals) (mem0 := st0.mem) (stS0 := st.mem StdRam.S0) (stS3 := st.mem StdRam.S3)
            hpcOrd hblkLe hremGe16 hbaseOrd hhCurOrd hbaseDisj hVals
            hcF0 hcF10 hcFP0 hcFP1 hcFP2 hcFP3 hcFP4 hcFP5 hcFP6 hcFP7 hcFE0 hcFE5
            (by rw [hstK])
            (by rw [hmK, hsF_eq.2, memWrite_ne (by decide), memWrite_ne (by decide), memWrite_ne (by decide), hS15])
            (by rw [hmK, hsF_eq.2, memWrite_ne (by decide), memWrite_ne (by decide), memWrite_ne (by decide)])
            (by rw [hmK, hsF_eq.2, memWrite_ne (by decide), memWrite_ne (by decide), memWrite_ne (by decide), hS1])
            (by rw [hmK, hsF_eq.2, memWrite_ne (by decide), memWrite_ne (by decide), memWrite_ne (by decide), hS2])
            (by rw [hmK, hsF_eq.2, memWrite_ne (by decide), memWrite_ne (by decide), memWrite_ne (by decide)])
            (by rw [hmK, hsF_eq.2, memWrite_ne (by decide), memWrite_ne (by decide), memWrite_ne (by decide), hS4])
            (by rw [hmK, hsF_eq.2, memWrite_ne (by decide), memWrite_same])
            (by rw [hmK, hsF_eq.2, memWrite_same])
            (by rw [hmK, hsF_eq.2, memWrite_ne (by decide), memWrite_ne (by decide), memWrite_same])
            (fun a ha => by rw [hmK, hFfr a ha]) hrunK
        exact ⟨fM, stM, hfM, hsM, hpcM, hR1, hPB, hD15, hD0,
          by rw [hD1, htakeEq], by rw [hD2, htakeEq], hD3, by rw [hD4, htakeEq], hD5, hDBN, hDFr, hrunM⟩
    -- Now at `pc + 220` (`compPc`): dispatch via `exec_hvs_compress_with_bound`.
    obtain ⟨fM, stM, hfM, hsM, hpcM, hMR1, hMPack, hMS15, hMS0, hMS1, hMS2, hMS3, hMS4, hMS5, hMBN, hMFr, hrunM⟩ := hAtComp
    have hCompRes := exec_hvs_compress_with_bound (pc := pc) (retPc := retPc) (domId := domId) (base := base)
      (blkIdx := blkIdx) (hCur := hCur) (vals := vals) (mem0 := st0.mem)
      (b2Next0 := (st0.mem Ram.B2_NEXT_H).c0.toNat)
      hpcOrd hdom hlen hblkOk hblkLe hhCurOrd hB2N
      hcCompHdr hcC01 hcJ01 hcC00 hcNB0 hcNB6 hcLastHdr hcC11 hcJ11 hcC10
      hpcM hMR1 hMPack hMS15 (by rw [hMS0]; exact hS0) hMS1 hMS2 (by rw [hMS3]; exact hS3) hMS4 hMS5 hMBN hMFr hrunM
    rcases hCompRes with
      ⟨f', st', hf', hs', hpc', h15', hDig', hnext', hFr', hrun'⟩ |
      ⟨f', st', hf', hs', hpc', hnxt', h15', h1', h2', h3', h4', h0', hbn', hFr', hrun'⟩
    · exact Or.inl ⟨f', st',
        by clear * - hfA hfB hfC hfD hfE hfF hfG hfH hfI hfJ hfK hfM hf'; omega,
        by clear * - hsA hsB hsC hsD hsE hsF hsG hsH hsI hsJ hsK hsM hs'; omega,
        hpc', ⟨hnext', h15', hDig', hFr'⟩, hrun'⟩
    · exact Or.inr ⟨f', st',
        by clear * - hfA hfB hfC hfD hfE hfF hfG hfH hfI hfJ hfK hfM hf'; omega,
        by clear * - hsA hsB hsC hsD hsE hsF hsG hsH hsI hsJ hsK hsM hs'; omega,
        hpc', ⟨blkIdx + 1, Or.inr hnxt', by omega, h15', h1', h2', by simpa using h3', h4',
          by simpa using h0', hbn', hFr'⟩, fun _ h => h, hrun'⟩
  have hBlkInv0 : BlkInv stp15 := by
    refine ⟨0, Or.inl rfl, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hmp15]; simp [memWrite, StdRam.S15, StdRam.S0, StdRam.S1, StdRam.S2, StdRam.S3, StdRam.S4]
    · rw [hmp15]; simp [memWrite, StdRam.S1, StdRam.S2, StdRam.S3, StdRam.S4]
    · rw [hmp15]; simp [memWrite, StdRam.S2, StdRam.S3, StdRam.S4]
    · rw [hmp15]; simp [memWrite, StdRam.S3, StdRam.S4]
    · rw [hmp15]; simp [memWrite]
    · simp only [↓reduceIte]; rw [hmp15]; simp [memWrite, StdRam.S0, StdRam.S1, StdRam.S2, StdRam.S3, StdRam.S4]
    · rw [hmp15, memWrite_ne (by decide), memWrite_ne (by decide), memWrite_ne (by decide),
          memWrite_ne (by decide), memWrite_ne (by decide), memWrite_ne (by decide)]; omega
    · intro a ha
      have hne : a ≠ StdRam.S4 ∧ a ≠ StdRam.S3 ∧ a ≠ StdRam.S2 ∧ a ≠ StdRam.S1 ∧ a ≠ StdRam.S0 ∧ a ≠ StdRam.S15 := by
        unfold HvsFootprint at ha
        exact ⟨fun h => ha (by simp [h]), fun h => ha (by simp [h]), fun h => ha (by simp [h]),
          fun h => ha (by simp [h]), fun h => ha (by simp [h]), fun h => ha (by simp [h])⟩
      rw [hmp15, memWrite_ne hne.1, memWrite_ne hne.2.1, memWrite_ne hne.2.2.1,
          memWrite_ne hne.2.2.2.1, memWrite_ne hne.2.2.2.2.1, memWrite_ne hne.2.2.2.2.2]
  obtain ⟨fEnd, stEnd, hfEnd, hsEnd, hpcEnd, ⟨hNextEnd, hES15, hEDig, hEFr⟩, hrunEnd⟩ :=
    execLeadsS_while (prog := prog) (pubIo := pubIo) (memSize := memSize) (tape := tape)
      (pcLoop := pc + 17) (pcExit := pc + 288) BlkInv (fun _ s => BlkDone s)
      hblkStep fp15 stp15 (by clear * - hpcp15; omega) hBlkInv0 hrunp15
  obtain ⟨fd0, std0, hfd0, hsd0, hpcd0, hqd0, hrund0⟩ :=
    exec_emitSetReg_ne0 (pc := pc + 288) (dst := 1) (val := 0) (by decide) (by decide) hcD0 fEnd stEnd hpcEnd trivial hrunEnd
  obtain ⟨fd1, std1, hfd1, hsd1, hpcd1, ⟨_, hqd1⟩, hrund1⟩ := exec_loadMem (codeAt_head hcD5) fd0 std0 hpcd0 trivial hrund0
  obtain ⟨fd2, std2, hfd2, hsd2, hpcd2, ⟨_, hqd2⟩, hrund2⟩ := exec_storeMem (codeAt_head (codeAt_tail hcD5)) fd1 std1 hpcd1 trivial hrund1
  obtain ⟨fd3, std3, hfd3, hsd3, hpcd3, ⟨_, hqd3⟩, hrund3⟩ := exec_loadMem (codeAt_head (codeAt_tail (codeAt_tail hcD5))) fd2 std2 hpcd2 trivial hrund2
  obtain ⟨fd4, std4, hfd4, hsd4, hpcd4, hqd4, hrund4⟩ := exec_movFromR0 3 (by decide) (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hcD5)))) fd3 std3 hpcd3 trivial hrund3
  have hsd4_eq : std4.r3 = Goldilocks.ofNat retPc ∧
      std4.mem = memWrite stEnd.mem Ram.RET0 (stEnd.mem StdRam.S5) := by
    rw [hqd4, hqd3, hqd2, hqd1, hqd0]
    simp [VmState.setReg, hAS5, hARET, hAS15,
      memWrite_ne (show StdRam.S15 ≠ Ram.RET0 by decide),
      hES15, GoldilocksExt5.embed]
  obtain ⟨fd5, std5, hfd5, hsd5, hpcd5, hqd5, hrund5⟩ :=
    exec_ret hret (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hcD5)))))
      fd4 std4 hpcd4 hsd4_eq.1 hrund4
  refine ⟨fd5, std5,
    by clear * - hfp0 hfp1 hfp2 hfp3 hfp4 hfp5 hfp6 hfp7 hfp8 hfp9 hfp10 hfp11 hfp12 hfp13 hfp14 hfp15 hfEnd hfd0 hfd1 hfd2 hfd3 hfd4 hfd5; omega,
    by clear * - hsp0 hsp1 hsp2 hsp3 hsp4 hsp5 hsp6 hsp7 hsp8 hsp9 hsp10 hsp11 hsp12 hsp13 hsp14 hsp15 hsEnd hsd0 hsd1 hsd2 hsd3 hsd4 hsd5; omega,
    hpcd5, ⟨?_, ?_, by rw [hqd5, hsd4_eq.1, hr3], ?_⟩, hrund5⟩
  · rw [hqd5, hsd4_eq.2, memWrite_ne (by decide), hNextEnd]
  · rw [hqd5, hsd4_eq.2, memWrite_same]; exact hEDig
  · intro a ha
    have hne : a ≠ Ram.RET0 := fun h => ha (by simp [HvsFootprint, h])
    rw [hqd5, hsd4_eq.2, memWrite_ne hne, hEFr a ha]

/-- **Certified `sub_b2_hash_val_slice` (`295` instrs, leaf):**
ANY accepting call with `ARG0 = domId`, `ARG1 = base`, `ARG2 = vals.length` and
`mem[base + i].c0 = vals[i]` (`0 ≤ i < vals.length`) computes the exact RFC 7693 digest
`tape.b2Table (st1.mem Ram.RET0).c0.toNat = Blake2b.hashWithInit (blake2bDomainH0 domId) (pushValsBytes vals)`! -/
theorem exec_subB2HashValSlice {pc retPc domId base : Nat} {vals : List Goldilocks}
    (hret : retPc < Goldilocks.order) (hpcOrd : pc + 295 < Goldilocks.order)
    (hdom : domId < numBlake2bDomains)
    (hlen : 8 * vals.length < 2 ^ 32)
    (hbaseOrd : base + vals.length + 16 < Goldilocks.order)
    (hbaseDisj : ∀ i < vals.length, ¬ HvsFootprint (base + i))
    (hcode : CodeAt prog pc (emitSubB2HashValSlice pc)) :
    ExecLeadsP prog pubIo memSize tape pc retPc
      (fun st => st.r3 = Goldilocks.ofNat retPc ∧
        st.mem Ram.ARG0 = GoldilocksExt5.embed (Goldilocks.ofNat domId) ∧
        st.mem Ram.ARG1 = GoldilocksExt5.embed (Goldilocks.ofNat base) ∧
        st.mem Ram.ARG2 = GoldilocksExt5.embed (Goldilocks.ofNat vals.length) ∧
        8 * ((st.mem Ram.B2_NEXT_H).c0.toNat + 26 * (vals.length / 16 + 2)) + 8 < Goldilocks.order ∧
        (∀ i (hi : i < vals.length), (st.mem (base + i)).c0 = vals[i]'hi))
      (fun st0 st1 =>
        tape.b2Table (st1.mem Ram.RET0).c0.toNat =
          Blake2b.hashWithInit (blake2bDomainH0 domId) (pushValsBytes vals) ∧
        st1.r3 = st0.r3 ∧
        MemAgreeOn (fun a => ¬ HvsFootprint a) st0.mem st1.mem) :=
  execLeadsP_conseq
    (exec_subB2HashValSlice_with_bound (vals := vals) hret hpcOrd hdom hlen hbaseOrd hbaseDisj hcode)
    (fun _ h => h) (fun _ _ _ post => post.2)

/-- The same handle accounting applies to the flattened claim rows read
during Hop 3 Phase 2. -/
theorem exec_subB2HashValSlice_v7ClaimDigest64_with_bound {pc retPc base : Nat}
    {claims : Array (Array Goldilocks)}
    (hret : retPc < Goldilocks.order) (hpcOrd : pc + 295 < Goldilocks.order)
    (hlen : 8 * (claims.toList.flatMap Array.toList).length < 2 ^ 32)
    (hbaseOrd : base + (claims.toList.flatMap Array.toList).length + 16 < Goldilocks.order)
    (hbaseDisj : ∀ i < (claims.toList.flatMap Array.toList).length, ¬ HvsFootprint (base + i))
    (hcode : CodeAt prog pc (emitSubB2HashValSlice pc)) :
    ExecLeadsP prog pubIo memSize tape pc retPc
      (fun st => st.r3 = Goldilocks.ofNat retPc ∧
        st.mem Ram.ARG0 = GoldilocksExt5.embed (Goldilocks.ofNat 16) ∧
        st.mem Ram.ARG1 = GoldilocksExt5.embed (Goldilocks.ofNat base) ∧
        st.mem Ram.ARG2 = GoldilocksExt5.embed (Goldilocks.ofNat (claims.toList.flatMap Array.toList).length) ∧
        8 * ((st.mem Ram.B2_NEXT_H).c0.toNat + 26 * ((claims.toList.flatMap Array.toList).length / 16 + 2)) + 8 < Goldilocks.order ∧
        (∀ i (hi : i < (claims.toList.flatMap Array.toList).length),
          (st.mem (base + i)).c0 = (claims.toList.flatMap Array.toList)[i]'hi))
      (fun st0 st1 =>
        (st1.mem Ram.B2_NEXT_H).c0.toNat =
          (st0.mem Ram.B2_NEXT_H).c0.toNat +
            26 * (b2NumFull (8 * (claims.toList.flatMap Array.toList).length) + 1) ∧
        tape.b2Table (st1.mem Ram.RET0).c0.toNat = v7ClaimDigest64 claims ∧
        st1.r3 = st0.r3 ∧
        MemAgreeOn (fun a => ¬ HvsFootprint a) st0.mem st1.mem) :=
  execLeadsP_conseq
    (exec_subB2HashValSlice_with_bound (domId := 16) (vals := claims.toList.flatMap Array.toList) hret hpcOrd (by decide) hlen hbaseOrd hbaseDisj hcode)
    (fun _ h => h)
    (fun _ _ _ ⟨hn, hDig, hr3, hFr⟩ =>
      ⟨hn, by rw [hDig, v7ClaimDigest64_eq_pushValsBytes], hr3, hFr⟩)

/-- **Phase 2 Direct Claim-Digest Corollary (`exec_subB2HashValSlice_v7ClaimDigest64`):**
Calling `sub_b2_hash_val_slice` with `ARG0 = 16` (`DOM_V7_VK`) on flattened shard claims
stored at `base` yields `tape.b2Table (st1.mem Ram.RET0).c0.toNat = v7ClaimDigest64 claims`! -/
theorem exec_subB2HashValSlice_v7ClaimDigest64 {pc retPc base : Nat}
    {claims : Array (Array Goldilocks)}
    (hret : retPc < Goldilocks.order) (hpcOrd : pc + 295 < Goldilocks.order)
    (hlen : 8 * (claims.toList.flatMap Array.toList).length < 2 ^ 32)
    (hbaseOrd : base + (claims.toList.flatMap Array.toList).length + 16 < Goldilocks.order)
    (hbaseDisj : ∀ i < (claims.toList.flatMap Array.toList).length, ¬ HvsFootprint (base + i))
    (hcode : CodeAt prog pc (emitSubB2HashValSlice pc)) :
    ExecLeadsP prog pubIo memSize tape pc retPc
      (fun st => st.r3 = Goldilocks.ofNat retPc ∧
        st.mem Ram.ARG0 = GoldilocksExt5.embed (Goldilocks.ofNat 16) ∧
        st.mem Ram.ARG1 = GoldilocksExt5.embed (Goldilocks.ofNat base) ∧
        st.mem Ram.ARG2 = GoldilocksExt5.embed (Goldilocks.ofNat (claims.toList.flatMap Array.toList).length) ∧
        8 * ((st.mem Ram.B2_NEXT_H).c0.toNat + 26 * ((claims.toList.flatMap Array.toList).length / 16 + 2)) + 8 < Goldilocks.order ∧
        (∀ i (hi : i < (claims.toList.flatMap Array.toList).length),
          (st.mem (base + i)).c0 = (claims.toList.flatMap Array.toList)[i]'hi))
      (fun st0 st1 =>
        tape.b2Table (st1.mem Ram.RET0).c0.toNat = v7ClaimDigest64 claims ∧
        st1.r3 = st0.r3 ∧
        MemAgreeOn (fun a => ¬ HvsFootprint a) st0.mem st1.mem) :=
  execLeadsP_conseq
    (exec_subB2HashValSlice_v7ClaimDigest64_with_bound (claims := claims)
      hret hpcOrd hlen hbaseOrd hbaseDisj hcode)
    (fun _ h => h) (fun _ _ _ post => post.2)

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.exec_subB2HashValSlice_with_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exec_subB2HashValSlice_with_bound

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.exec_subB2HashValSlice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exec_subB2HashValSlice

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.exec_subB2HashValSlice_v7ClaimDigest64_with_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exec_subB2HashValSlice_v7ClaimDigest64_with_bound

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.exec_subB2HashValSlice_v7ClaimDigest64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exec_subB2HashValSlice_v7ClaimDigest64

end HashValSliceProof

end Cryptix.CertiWHIR.Exec.Hop3Rom

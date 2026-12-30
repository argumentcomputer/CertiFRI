import CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase1VkHash

/-!
# `Hop 3` Phase 1 `DOM_V7_VK` Node / Zero / Lookup Loops & Full VK Authentication

Completes `Phase1VkHash`:
1. `exec_emitP1VhNodes` (`95` instrs, `+309..+404`): streams `c.graph.nodes.toList.flatMap v7NodeBytes`.
2. `exec_emitP1VhZeros` (`72` instrs, `+404..+476`): streams `encU64 zeros.size ++ encMany encU32 zeros`.
3. `exec_emitP1VhLookups` (`144` instrs, `+476..+620`): streams `encU64 lookups.size ++ lookups.flatMap v7LookupBytes`.
4. `exec_emitPhase1VkHash` (`839` instrs, `3624..4463`): proves
   **`DigestLimbsAt st1.mem Hop3ProdRam.v7VkDig (v7VkDigest64 sys vkMeta)`** and preserves `Hop3Phase1MemInv`!

Zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms.
-/

set_option autoImplicit false

namespace Cryptix.CertiWHIR.Exec.Hop3Rom

open Cryptix.CertiFRI
open Cryptix.CertiFRI.Fri
open Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.P3.Blake2b
open Cryptix.CertiFRI.P3.V7
open Cryptix.CertiWHIR.Blake2b512Air
open Cryptix.CertiWHIR.Hop4Air
open Cryptix.CertiWHIR.Hop3Air
open Cryptix.CertiWHIR.Exec.Ext5AirSound
open Cryptix.CertiWHIR.Exec.Hop4AirSound

section VkHashLoopProofs

variable {prog : Array VmInstr} {pubIo : PubIoMap} {memSize : Nat} {tape : VmTape}

private theorem lt_ord_vl {n : Nat} (h : n < 40000) : n < Goldilocks.order := by
  rw [gl_order_val]; omega

private theorem codeAt_peel_vl {base : Nat} {xs ys : List VmInstr} {nx ny : Nat}
    (h : CodeAt prog base (xs ++ ys)) (hLen : (xs ++ ys).length = nx + ny)
    (hy : ys.length = ny) :
    CodeAt prog base xs ∧ CodeAt prog (base + nx) ys ∧ xs.length = nx := by
  have hx : xs.length = nx := by rw [List.length_append, hy] at hLen; omega
  exact ⟨codeAt_append_left h, hx ▸ codeAt_append_right h, hx⟩

private theorem emitLoadCm_len_vl (circMetaBase ciAddr field : Nat) :
    (emitLoadCm circMetaBase ciAddr field).length = 6 := by
  simp only [emitLoadCm, List.length_append, List.length_cons, List.length_nil, emitLoadAbs_len]

private theorem encU8_len_vl (n : Nat) : (Wire.encU8 n).length = 1 := rfl
private theorem encU32_len_vl (n : Nat) : (Wire.encU32 n).length = 4 := rfl
private theorem encU64_len_vl (n : Nat) : (Wire.encU64 n).length = 8 := rfl

private theorem b2h_ord_mono_vl {a b c d e : Nat} (hle : b ≤ a + c)
    (hord : 8 * (a + d) + 8 < Goldilocks.order) (hce : c + e ≤ d) :
    8 * (b + e) + 8 < Goldilocks.order :=
  Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_left 8 (by omega)) 8) hord

private theorem zadd_vl {a : Nat} (ha : a < 40000) :
    ((Goldilocks.ofNat 0).add (Goldilocks.ofNat a)).toNat = a := by
  rw [gl_ofNat_zero, gl_zero_add, gl_toNat_ofNat_of_lt (lt_ord_vl ha)]

private theorem encFelt_ofNat_vl {n : Nat} (hn : n < Goldilocks.order) :
    Wire.encFelt (Goldilocks.ofNat n) = Wire.encU64 n := by
  unfold Wire.encFelt
  change Wire.encU64 (Goldilocks.ofNat n).toNat = _
  rw [gl_toNat_ofNat_of_lt hn]

/-- Helper: execute `[load_mem t[6], ext5_get_limb k, ext5_from_r0, store_mem ARG0, jal pushU32Pc]` (`5` instrs)
assuming `r1 = 0`. -/
private theorem exec_vhn_pushLimbU32 {pc sp limb val : Nat} {pcs : Hop3B2SubPcs} {bs : List UInt8}
    (hlimb : limb < 5) (hv : val < 2 ^ 32) (hLen : bs.length + 4 < 2 ^ 32)
    (hpcOrd : pc + 5 < Goldilocks.order)
    (hspLo : Ram.CALL_STACK_BASE ≤ sp) (hspHi : sp + 6 < Ram.CALL_STACK_BASE + 32)
    (hSubs : Hop3B2SubsCode prog pcs)
    (hcode : CodeAt prog pc [insLoadMem (Hop3ProdRam.t 6), insExt5GetLimb limb, insExt5FromR0,
      insStoreMem Ram.ARG0, insJal pcs.pushU32Pc]) :
    ExecLeadsP prog pubIo memSize tape pc (pc + 5)
      (fun st =>
        st.r1 = Goldilocks.ofNat 0 ∧
        st.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        ext5GetLimb (st.mem (Hop3ProdRam.t 6)) limb = Goldilocks.ofNat val ∧
        8 * ((st.mem Ram.B2_NEXT_H).c0.toNat + 104) + 8 < Goldilocks.order ∧
        B2StreamInv tape st.mem 16 bs)
      (fun st0 st1 =>
        st1.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        (st1.mem Ram.B2_NEXT_H).c0.toNat ≤ (st0.mem Ram.B2_NEXT_H).c0.toNat + 104 ∧
        B2StreamInv tape st1.mem 16 (bs ++ Wire.encU32 val) ∧
        MemAgreeOn (fun a => StdRam.APP_BASE ≤ a) st0.mem st1.mem) := by
  intro fuel st0 hpc ⟨hr1, hSP, hL, hhOrd, hInv⟩ hrun0
  obtain ⟨f0, st1, hf0, hs0, hpc1, ⟨_, hq1⟩, hrun1⟩ := exec_loadMem (codeAt_head hcode) fuel st0 hpc trivial hrun0
  obtain ⟨f1, st2, hf1, hs1, hpc2, hq2, hrun2⟩ := exec_ext5GetLimb limb hlimb (codeAt_head (codeAt_tail hcode)) f0 st1 hpc1 trivial hrun1
  obtain ⟨f2, st3, hf2, hs2, hpc3, hq3, hrun3⟩ := exec_ext5FromR0 (codeAt_head (codeAt_tail (codeAt_tail hcode))) f1 st2 hpc2 trivial hrun2
  obtain ⟨f3, st4, hf3, hs3, hpc4, ⟨_, hq4⟩, hrun4⟩ := exec_storeMem (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hcode)))) f2 st3 hpc3 trivial hrun3
  obtain ⟨f4, st5, hf4, hs4, hpc5, hq5, hrun5⟩ :=
    exec_jal (pc := pc + 4) (by clear * - hSubs; have := hSubs.pushU32Ord; omega)
      (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hcode))))) f3 st4 hpc4 trivial hrun4
  have hm5 : st5.r3 = Goldilocks.ofNat (pc + 5) ∧
      st5.mem = memWrite st0.mem Ram.ARG0 (GoldilocksExt5.embed (Goldilocks.ofNat val)) := by
    simp only [hq5, hq4, hq3, hq2, hq1, hr1, zadd_vl (a := Hop3ProdRam.t 6) (by decide),
      zadd_vl (a := Ram.ARG0) (by decide), hL, show pc + 4 + 1 = pc + 5 by clear * -; omega, and_self]
  have hInv5 : B2StreamInv tape st5.mem 16 bs :=
    b2StreamInv_congr_mem (m2 := st5.mem) (fun a ha => by rw [hm5.2, memWrite_ne (fun h => not_b2StreamFootprint_of_eq (Or.inl h) ha)]) hInv
  obtain ⟨f5, st6, hf5, hs5, hpc6, ⟨hSP6, hB6, hInv6, hFr6⟩, hrun6⟩ :=
    exec_subB2PushU32Le (pc := pcs.pushU32Pc) (pushBytePc := pcs.pushBytePc) (flushPc := pcs.flushPc)
      (zeroPc := pcs.zeroPc) (feed8Pc := pcs.feed8Pc) (feed5Pc := pcs.feed5Pc) (retPc := pc + 5)
      (sp := sp) (domId := 16) (v := val) hv hLen hpcOrd hSubs.pushU32Ord hSubs.pushBOrd hSubs.flushOrd
      hSubs.zeroOrd hSubs.feed8Ord hSubs.feed5Ord hspLo (by clear * - hspHi; omega)
      hSubs.cPushU32 hSubs.cPushB hSubs.cFlush hSubs.cZero hSubs.cFeed8 hSubs.cFeed5
      f4 st5 hpc5 ⟨hm5.1, by rw [hm5.2, memWrite_ne (by decide), hSP], by rw [hm5.2, memWrite_same],
        by rw [hm5.2, memWrite_ne (by decide)]; exact hhOrd, hInv5⟩ hrun5
  rw [hm5.2, memWrite_ne (by decide)] at hB6
  exact ⟨f5, st6, by clear * - hf0 hf1 hf2 hf3 hf4 hf5; omega, by clear * - hs0 hs1 hs2 hs3 hs4 hs5; omega, hpc6,
    ⟨hSP6, hB6, hInv6, fun a ha => by
      rw [hFr6 a (appAddr_not_b2PushWordFootprint hspHi ha), hm5.2,
          memWrite_ne (by clear * - ha; dsimp only [Ram.ARG0, StdRam.APP_BASE] at *; omega)]⟩, hrun6⟩

/-- Helper: execute `[load_mem t[6], ext5_get_limb k, ext5_from_r0, store_mem ARG0, jal pushBytePc]` (`5` instrs)
assuming `r1 = 0`. -/
private theorem exec_vhn_pushLimbByte {pc sp limb val : Nat} {pcs : Hop3B2SubPcs} {bs : List UInt8}
    (hlimb : limb < 5) (hv : val < 256) (hLen : bs.length + 1 < 2 ^ 32)
    (hpcOrd : pc + 5 < Goldilocks.order)
    (hspLo : Ram.CALL_STACK_BASE ≤ sp) (hspHi : sp + 6 < Ram.CALL_STACK_BASE + 32)
    (hSubs : Hop3B2SubsCode prog pcs)
    (hcode : CodeAt prog pc [insLoadMem (Hop3ProdRam.t 6), insExt5GetLimb limb, insExt5FromR0,
      insStoreMem Ram.ARG0, insJal pcs.pushBytePc]) :
    ExecLeadsP prog pubIo memSize tape pc (pc + 5)
      (fun st =>
        st.r1 = Goldilocks.ofNat 0 ∧
        st.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        ext5GetLimb (st.mem (Hop3ProdRam.t 6)) limb = Goldilocks.ofNat val ∧
        8 * ((st.mem Ram.B2_NEXT_H).c0.toNat + 26) + 8 < Goldilocks.order ∧
        B2StreamInv tape st.mem 16 bs)
      (fun st0 st1 =>
        st1.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        (st1.mem Ram.B2_NEXT_H).c0.toNat ≤ (st0.mem Ram.B2_NEXT_H).c0.toNat + 26 ∧
        B2StreamInv tape st1.mem 16 (bs ++ Wire.encU8 val) ∧
        MemAgreeOn (fun a => StdRam.APP_BASE ≤ a) st0.mem st1.mem) := by
  intro fuel st0 hpc ⟨hr1, hSP, hL, hhOrd, hInv⟩ hrun0
  obtain ⟨f0, st1, hf0, hs0, hpc1, ⟨_, hq1⟩, hrun1⟩ := exec_loadMem (codeAt_head hcode) fuel st0 hpc trivial hrun0
  obtain ⟨f1, st2, hf1, hs1, hpc2, hq2, hrun2⟩ := exec_ext5GetLimb limb hlimb (codeAt_head (codeAt_tail hcode)) f0 st1 hpc1 trivial hrun1
  obtain ⟨f2, st3, hf2, hs2, hpc3, hq3, hrun3⟩ := exec_ext5FromR0 (codeAt_head (codeAt_tail (codeAt_tail hcode))) f1 st2 hpc2 trivial hrun2
  obtain ⟨f3, st4, hf3, hs3, hpc4, ⟨_, hq4⟩, hrun4⟩ := exec_storeMem (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hcode)))) f2 st3 hpc3 trivial hrun3
  obtain ⟨f4, st5, hf4, hs4, hpc5, hq5, hrun5⟩ :=
    exec_jal (pc := pc + 4) (by clear * - hSubs; have := hSubs.pushBOrd; omega)
      (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hcode))))) f3 st4 hpc4 trivial hrun4
  have hm5 : st5.r3 = Goldilocks.ofNat (pc + 5) ∧
      st5.mem = memWrite st0.mem Ram.ARG0 (GoldilocksExt5.embed (Goldilocks.ofNat val)) := by
    simp only [hq5, hq4, hq3, hq2, hq1, hr1, zadd_vl (a := Hop3ProdRam.t 6) (by decide),
      zadd_vl (a := Ram.ARG0) (by decide), hL, show pc + 4 + 1 = pc + 5 by clear * -; omega, and_self]
  have hInv5 : B2StreamInv tape st5.mem 16 bs :=
    b2StreamInv_congr_mem (m2 := st5.mem) (fun a ha => by rw [hm5.2, memWrite_ne (fun h => not_b2StreamFootprint_of_eq (Or.inl h) ha)]) hInv
  obtain ⟨f5, st6, hf5, hs5, hpc6, ⟨hSP6, _, hB6, hInv6, hFr6⟩, hrun6⟩ :=
    exec_subB2PushByte (pc := pcs.pushBytePc) (flushPc := pcs.flushPc) (zeroPc := pcs.zeroPc)
      (feed8Pc := pcs.feed8Pc) (feed5Pc := pcs.feed5Pc) (retPc := pc + 5)
      (sp := sp) (domId := 16) (b := val) (bs := bs)
      hpcOrd hSubs.pushBOrd hSubs.flushOrd hSubs.zeroOrd hSubs.feed8Ord hSubs.feed5Ord
      hspLo (by clear * - hspHi; omega) hv hLen
      hSubs.cPushB hSubs.cFlush hSubs.cZero hSubs.cFeed8 hSubs.cFeed5
      f4 st5 hpc5 ⟨hm5.1, by rw [hm5.2, memWrite_ne (by decide), hSP], by rw [hm5.2, memWrite_same],
        by rw [hm5.2, memWrite_ne (by decide)]; exact hhOrd, hInv5⟩ hrun5
  rw [hm5.2, memWrite_ne (by decide)] at hB6
  exact ⟨f5, st6, by clear * - hf0 hf1 hf2 hf3 hf4 hf5; omega, by clear * - hs0 hs1 hs2 hs3 hs4 hs5; omega, hpc6,
    ⟨hSP6, hB6, hInv6, fun a ha => by
      rw [hFr6 a (appAddr_not_b2PushByteFootprint hspHi ha), hm5.2,
          memWrite_ne (by clear * - ha; dsimp only [Ram.ARG0, StdRam.APP_BASE] at *; omega)]⟩, hrun6⟩

/-- Helper: execute `emitP1VhZeros` (`72` instrs, `zStart .. zStart + 72`) streaming
`Wire.encU64 c.graph.zeros.size ++ Wire.encMany Wire.encU32 c.graph.zeros`. -/
theorem exec_emitP1VhZeros {zStart sp ci : Nat} {pcs : Hop3B2SubPcs}
    {fri : FriParams} {c : Circuit Goldilocks} {prepIdxOpt : Option Nat}
    {lkpPref userMax : Nat} {bs : List UInt8}
    (hpcOrd : zStart + 72 < Goldilocks.order)
    (hspLo : Ram.CALL_STACK_BASE ≤ sp) (hspHi : sp + 6 < Ram.CALL_STACK_BASE + 32)
    (hci : ci < Hop3ProdRam.maxCirc)
    (hLen : bs.length + 8 + 4 * c.graph.zeros.size < 2 ^ 32)
    (hSubs : Hop3B2SubsCode prog pcs)
    (hcode : CodeAt prog zStart (emitP1VhZeros zStart pcs)) :
    ExecLeadsP prog pubIo memSize tape zStart (zStart + 72)
      (fun st =>
        st.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        st.mem (Hop3ProdRam.t 0) = GoldilocksExt5.embed (Goldilocks.ofNat ci) ∧
        8 * ((st.mem Ram.B2_NEXT_H).c0.toNat + 208 + 104 * c.graph.zeros.size) + 8 < Goldilocks.order ∧
        B2StreamInv tape st.mem 16 bs ∧
        Hop3CircuitRamInv st.mem fri ci c prepIdxOpt lkpPref userMax)
      (fun st0 st1 =>
        st1.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        (st1.mem Ram.B2_NEXT_H).c0.toNat ≤ (st0.mem Ram.B2_NEXT_H).c0.toNat + 208 + 104 * c.graph.zeros.size ∧
        B2StreamInv tape st1.mem 16 (bs ++ Wire.encU64 c.graph.zeros.size ++ Wire.encMany Wire.encU32 c.graph.zeros) ∧
        MemAgreeOn (fun a => StdRam.APP_BASE ≤ a ∧ a ≠ Hop3ProdRam.t 3 ∧ a ≠ Hop3ProdRam.t 4 ∧ a ≠ Hop3ProdRam.t 5) st0.mem st1.mem) := by
  intro fuel st0 hpc ⟨hSP, hT0, hhOrd, hInv, hC⟩ hrun0
  rw [Nat.add_assoc] at hhOrd
  have hlen := emitP1VhZeros_length zStart pcs
  unfold emitP1VhZeros at hcode hlen; dsimp only at hcode hlen
  have ⟨p5, hcZInc, l5⟩ := codeAt_peel_vl hcode hlen (nx := 62) (ny := 10) (by simp only [List.length_append, List.length_cons, List.length_nil, emitLoadAbs_len, emitStoreR0Abs_len])
  have ⟨p4, hcZPush, l4⟩ := codeAt_peel_vl p5 l5 (nx := 45) (ny := 17) (by simp only [List.length_append, List.length_cons, List.length_nil, emitLoadAbs_len, emitStoreR0Abs_len])
  have ⟨p3, hcZGuard, l3⟩ := codeAt_peel_vl p4 l4 (nx := 37) (ny := 8) (by simp only [List.length_append, List.length_cons, List.length_nil, emitLoadAbs_len])
  have ⟨p2, hcZT5, l2⟩ := codeAt_peel_vl p3 l3 (nx := 31) (ny := 6) (by simp only [List.length_append, List.length_cons, List.length_nil, emitStoreR0Abs_len])
  have ⟨p1, hcZOff, l1⟩ := codeAt_peel_vl p2 l2 (nx := 20) (ny := 11) (by simp only [List.length_append, emitLoadCm_len_vl, emitStoreR0Abs_len])
  have ⟨hcZLen, hcPZLen, _⟩ := codeAt_peel_vl p1 l1 (nx := 11) (ny := 9) (emitB2PushValAddr_length _ _)
  clear hcode hlen p5 l5 p4 l4 p3 l3 p2 l2 p1 l1
  have hzBound : hC.zeroOff + c.graph.zeros.size ≤ Hop3ProdRam.maxZeros := hC.zeroOff_bound
  have hZLOrd : c.graph.zeros.size < Goldilocks.order := lt_ord_vl (by clear * - hzBound; unfold Hop3ProdRam.maxZeros at hzBound; omega)
  have hNOrd : c.graph.nodes.size < 2 ^ 32 := by have := hC.nodeOff_bound; unfold Hop3ProdRam.maxNodes at this; omega
  -- Init: `t[3] = zero_len`, push `t[3]`, `t[4] = zero_off`, `t[5] = 0`:
  have hcmApp : ∀ off, StdRam.APP_BASE ≤ Hop3ProdRam.circMeta + 16 * ci + off := fun _ => by unfold Hop3ProdRam.circMeta StdRam.APP_BASE; omega
  have ⟨ha1, hcZLSt, _⟩ := codeAt_peel_vl hcZLen (by simp only [List.length_append, emitLoadCm_len_vl, emitStoreR0Abs_len]) (nx := 6) (ny := 5) (emitStoreR0Abs_len _)
  have hci0 : (st0.mem (Hop3ProdRam.t 0)).c0.toNat = ci := by
    rw [hT0]; exact gl_toNat_ofNat_of_lt (lt_ord_vl (by clear * - hci; unfold Hop3ProdRam.maxCirc at hci; omega))
  obtain ⟨fa0, sta0, hfa0, hsa0, hpca0, ⟨_, _, hr0a0, hma0, _, _⟩, hruna0⟩ :=
    exec_emitLoadCm (lt_ord_vl (by decide)) ha1 fuel st0 hpc
      (by show 16 * (st0.mem (Hop3ProdRam.t 0)).c0.toNat + (Hop3ProdRam.circMeta + CmOff.ZERO_LEN) < Goldilocks.order
          rw [hci0]; exact lt_ord_vl (by clear * - hci; unfold Hop3ProdRam.circMeta CmOff.ZERO_LEN Hop3ProdRam.maxCirc at *; omega)) hrun0
  obtain ⟨fa1, sta1, hfa1, hsa1, hpca1, hqa1, hruna1⟩ := exec_emitStoreR0Abs (lt_ord_vl (by decide)) hcZLSt fa0 sta0 hpca0 trivial hruna0
  have hma1 : sta1.mem = memWrite st0.mem (Hop3ProdRam.t 3) (GoldilocksExt5.embed (Goldilocks.ofNat c.graph.zeros.size)) := by
    simp only [hqa1, hr0a0, hma0, hci0,
      show 16 * ci + (Hop3ProdRam.circMeta + CmOff.ZERO_LEN) = Hop3ProdRam.circMeta + 16 * ci + CmOff.ZERO_LEN by clear * -; omega,
      hC.cm_zeroLen, GoldilocksExt5.embed]
  have hInv1 : B2StreamInv tape sta1.mem 16 bs :=
    b2StreamInv_congr_mem (m2 := sta1.mem) (fun a ha => by rw [hma1, memWrite_ne (fun h => appAddr_not_b2StreamFootprint (by rw [h]; decide) ha)]) hInv
  obtain ⟨fa2, sta2, hfa2, hsa2, hpca2, ⟨hSP2, hB2, hInv2, hFr2⟩, hruna2⟩ :=
    exec_emitB2PushValAddr (pc := zStart + 11) (addr := Hop3ProdRam.t 3) (pushValPc := pcs.pushValPc)
      (pushU32WordPc := pcs.pushU32WPc) (flushPc := pcs.flushPc) (pushBytePc := pcs.pushBytePc)
      (zeroPc := pcs.zeroPc) (feed8Pc := pcs.feed8Pc) (feed5Pc := pcs.feed5Pc) (sp := sp) (domId := 16)
      (lt_ord_vl (by decide)) (by clear * - hpcOrd; omega) hSubs.pushValOrd hSubs.pushUWOrd hSubs.pushBOrd
      hSubs.flushOrd hSubs.zeroOrd hSubs.feed8Ord hSubs.feed5Ord hspLo (by clear * - hspHi; omega) (by clear * - hLen; omega)
      hcPZLen hSubs.cPushVal hSubs.cPushUW hSubs.cPushB hSubs.cFlush hSubs.cZero hSubs.cFeed8 hSubs.cFeed5
      fa1 sta1 hpca1 ⟨by rw [hma1, memWrite_ne (by decide), hSP], by rw [hma1, memWrite_ne (by decide)]; exact b2h_ord_mono_vl (c := 0) (by omega) hhOrd (by omega), hInv1⟩ hruna1
  rw [hma1, memWrite_same] at hInv2; dsimp only [GoldilocksExt5.embed] at hInv2; rw [encFelt_ofNat_vl hZLOrd] at hInv2
  have ⟨hb1, hcZOSt, _⟩ := codeAt_peel_vl hcZOff (by simp only [List.length_append, emitLoadCm_len_vl, emitStoreR0Abs_len]) (nx := 6) (ny := 5) (emitStoreR0Abs_len _)
  have hci2 : (sta2.mem (Hop3ProdRam.t 0)).c0.toNat = ci := by
    rw [hFr2 _ (appAddr_not_b2PushWordFootprint hspHi (by decide)), hma1, memWrite_ne (by decide), hci0]
  obtain ⟨fa3, sta3, hfa3, hsa3, hpca3, ⟨_, _, hr0a3, hma3, _, _⟩, hruna3⟩ :=
    exec_emitLoadCm (lt_ord_vl (by decide)) hb1 fa2 sta2 hpca2
      (by show 16 * (sta2.mem (Hop3ProdRam.t 0)).c0.toNat + (Hop3ProdRam.circMeta + CmOff.ZERO_OFF) < Goldilocks.order
          rw [hci2]; exact lt_ord_vl (by clear * - hci; unfold Hop3ProdRam.circMeta CmOff.ZERO_OFF Hop3ProdRam.maxCirc at *; omega)) hruna2
  obtain ⟨fa4, sta4, hfa4, hsa4, hpca4, hqa4, hruna4⟩ := exec_emitStoreR0Abs (lt_ord_vl (by decide)) hcZOSt fa3 sta3 hpca3 trivial hruna3
  have hma4 : sta4.mem = memWrite sta2.mem (Hop3ProdRam.t 4) (GoldilocksExt5.embed (Goldilocks.ofNat hC.zeroOff)) := by
    have hZO2 : sta2.mem (Hop3ProdRam.circMeta + 16 * ci + CmOff.ZERO_OFF) =
        GoldilocksExt5.embed (Goldilocks.ofNat hC.zeroOff) := by
      rw [hFr2 _ (appAddr_not_b2PushWordFootprint hspHi (hcmApp _)), hma1,
          memWrite_ne (by unfold Hop3ProdRam.circMeta CmOff.ZERO_OFF Hop3ProdRam.t Hop3ProdRam.tBase; omega)]
      unfold Hop3CircuitRamInv.zeroOff; exact hC.cm_zeroOff
    simp only [hqa4, hr0a3, hma3, hci2,
      show 16 * ci + (Hop3ProdRam.circMeta + CmOff.ZERO_OFF) = Hop3ProdRam.circMeta + 16 * ci + CmOff.ZERO_OFF by clear * -; omega,
      hZO2, GoldilocksExt5.embed]
  obtain ⟨fa5, sta5, hfa5, hsa5, hpca5, hqa5, hruna5⟩ := exec_moviNat 0 (codeAt_head hcZT5) fa4 sta4 hpca4 trivial hruna4
  obtain ⟨fa6, sta6, hfa6, hsa6, hpca6, hqa6, hruna6⟩ :=
    exec_emitStoreR0Abs (lt_ord_vl (by decide)) (codeAt_reidx (zStart + 32) (codeAt_append_right hcZT5) (by simp)) fa5 sta5 hpca5 trivial hruna5
  have hma6 : sta6.mem = memWrite sta4.mem (Hop3ProdRam.t 5) (GoldilocksExt5.embed (Goldilocks.ofNat 0)) := by
    simp only [hqa6, hqa5]
  -- Loop `p1_vh_z` (`zStart + 37 .. zStart + 72`):
  let zPref : Nat → List UInt8 := fun k =>
    (List.range k).flatMap fun i => Wire.encU32 (c.graph.zeros.getD i 0)
  have hzPrefLen : ∀ k, (zPref k).length = 4 * k := fun k => by
    induction k with
    | zero => simp [zPref]
    | succ k ih => simp only [zPref, List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append, encU32_len_vl]; rw [ih]; omega
  let ZInv : VmState → Prop := fun st =>
    ∃ k : Nat, k ≤ c.graph.zeros.size ∧
      st.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
      st.mem (Hop3ProdRam.t 3) = GoldilocksExt5.embed (Goldilocks.ofNat c.graph.zeros.size) ∧
      st.mem (Hop3ProdRam.t 4) = GoldilocksExt5.embed (Goldilocks.ofNat hC.zeroOff) ∧
      st.mem (Hop3ProdRam.t 5) = GoldilocksExt5.embed (Goldilocks.ofNat k) ∧
      (st.mem Ram.B2_NEXT_H).c0.toNat ≤ (st0.mem Ram.B2_NEXT_H).c0.toNat + 208 + 104 * k ∧
      B2StreamInv tape st.mem 16 (bs ++ Wire.encU64 c.graph.zeros.size ++ zPref k) ∧
      MemAgreeOn (fun a => StdRam.APP_BASE ≤ a ∧ a ≠ Hop3ProdRam.t 3 ∧ a ≠ Hop3ProdRam.t 4 ∧ a ≠ Hop3ProdRam.t 5) st0.mem st.mem
  let ZDone : VmState → Prop := fun st =>
    st.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
    (st.mem Ram.B2_NEXT_H).c0.toNat ≤ (st0.mem Ram.B2_NEXT_H).c0.toNat + 208 + 104 * c.graph.zeros.size ∧
    B2StreamInv tape st.mem 16 (bs ++ Wire.encU64 c.graph.zeros.size ++ zPref c.graph.zeros.size) ∧
    MemAgreeOn (fun a => StdRam.APP_BASE ≤ a ∧ a ≠ Hop3ProdRam.t 3 ∧ a ≠ Hop3ProdRam.t 4 ∧ a ≠ Hop3ProdRam.t 5) st0.mem st.mem
  -- Peel guard, body, inc:
  have ⟨g2, hcGBeq, lg2⟩ := codeAt_peel_vl hcZGuard (by simp only [List.length_append, List.length_cons, List.length_nil, emitLoadAbs_len]) (nx := 7) (ny := 1) rfl
  have ⟨g1, hcGLd5, lg1⟩ := codeAt_peel_vl g2 lg2 (nx := 4) (ny := 3) (emitLoadAbs_len _)
  have ⟨hcGLd3, hcGMv2, _⟩ := codeAt_peel_vl g1 lg1 (nx := 3) (ny := 1) rfl
  have ⟨zp5, hcZPJal, lzp5⟩ := codeAt_peel_vl hcZPush (by simp only [List.length_append, List.length_cons, List.length_nil, emitLoadAbs_len, emitStoreR0Abs_len]) (nx := 16) (ny := 1) rfl
  have ⟨zp4, hcZPSt0, lzp4⟩ := codeAt_peel_vl zp5 lzp5 (nx := 11) (ny := 5) (emitStoreR0Abs_len _)
  have ⟨zp3, hcZP4, lzp3⟩ := codeAt_peel_vl zp4 lzp4 (nx := 7) (ny := 4) rfl
  have ⟨zp2, hcZPLd5, lzp2⟩ := codeAt_peel_vl zp3 lzp3 (nx := 4) (ny := 3) (emitLoadAbs_len _)
  have ⟨hcZPLd4, hcZPMv2, _⟩ := codeAt_peel_vl zp2 lzp2 (nx := 3) (ny := 1) rfl
  have ⟨zi2, hcZIJmp, lzi2⟩ := codeAt_peel_vl hcZInc (by simp only [List.length_append, List.length_cons, List.length_nil, emitLoadAbs_len, emitStoreR0Abs_len]) (nx := 9) (ny := 1) rfl
  have ⟨zi1, hcZISt5, lzi1⟩ := codeAt_peel_vl zi2 lzi2 (nx := 4) (ny := 5) (emitStoreR0Abs_len _)
  have ⟨hcZILd5, hcZIAdd, _⟩ := codeAt_peel_vl zi1 lzi1 (nx := 3) (ny := 1) rfl
  have hZStep : ∀ (f : Nat) (st : VmState),
      st.pc = zStart + 37 → ZInv st →
      runMicroVmFuel prog pubIo memSize tape f st = some true →
      (∃ f' st', f' ≤ f ∧ st.step ≤ st'.step ∧ st'.pc = zStart + 72 ∧ ZDone st' ∧
        runMicroVmFuel prog pubIo memSize tape f' st' = some true) ∨
      (∃ f' st', f' < f ∧ st.step < st'.step ∧ st'.pc = zStart + 37 ∧ ZInv st' ∧
        (∀ stEnd, ZDone stEnd → ZDone stEnd) ∧
        runMicroVmFuel prog pubIo memSize tape f' st' = some true) := by
    intro f st hpcZ ⟨k, hkLe, hSPZ, hT3Z, hT4Z, hT5Z, hBZ, hInvZ, hFrZ⟩ hrunZ
    obtain ⟨fg0, stg0, hfg0, hsg0, hpcg0, hqg0, hrung0⟩ := exec_emitLoadAbs (lt_ord_vl (by decide)) hcGLd3 f st hpcZ trivial hrunZ
    obtain ⟨fg1, stg1, hfg1, hsg1, hpcg1, hqg1, hrung1⟩ := exec_movFromR0 2 (by decide) (codeAt_head hcGMv2) fg0 stg0 hpcg0 trivial hrung0
    obtain ⟨fg2, stg2, hfg2, hsg2, hpcg2, hqg2, hrung2⟩ := exec_emitLoadAbs (lt_ord_vl (by decide)) hcGLd5 fg1 stg1 hpcg1 trivial hrung1
    obtain ⟨fg3, stg3, hfg3, hsg3, hrung3, hbrZ⟩ :=
      exec_beq_split (rs := 2) (target := zStart + 72) (by decide) hpcOrd (codeAt_head hcGBeq) hpcg2 hrung2
    have hmg2 : stg2.r0 = Goldilocks.ofNat k ∧ stg2.r2 = Goldilocks.ofNat c.graph.zeros.size ∧ stg2.mem = st.mem := by
      simp only [hqg2, hqg1, hqg0, VmState.setReg, hT3Z, hT5Z, GoldilocksExt5.embed, and_self]
    rcases hbrZ with ⟨heq, hstg3⟩ | ⟨hne, hstg3⟩
    · simp only [VmState.getReg, hmg2.1, hmg2.2.1] at heq
      have hkEq : k = c.graph.zeros.size := gl_ofNat_inj_of_lt (lt_ord_vl (by clear * - hkLe hzBound; unfold Hop3ProdRam.maxZeros at hzBound; omega)) hZLOrd heq
      subst hkEq
      have hm3 : stg3.mem = st.mem := by rw [hstg3, hmg2.2.2]
      exact Or.inl ⟨fg3, stg3, by clear * - hfg0 hfg1 hfg2 hfg3; omega, by clear * - hsg0 hsg1 hsg2 hsg3; omega, by rw [hstg3],
        ⟨by rw [hm3, hSPZ], by rw [hm3]; exact hBZ, by rw [hm3]; exact hInvZ, fun a ha => by rw [hm3, hFrZ a ha]⟩, hrung3⟩
    · simp only [VmState.getReg, hmg2.1, hmg2.2.1] at hne
      have hkLt : k < c.graph.zeros.size := by
        by_contra hge; have hEq : k = c.graph.zeros.size := by clear * - hkLe hge; omega
        exact hne (by rw [hEq])
      have hm3 : stg3.mem = st.mem := by rw [hstg3, hmg2.2.2]
      obtain ⟨fp0, stp0, hfp0, hsp0, hpcp0, hqp0, hrunp0⟩ := exec_emitLoadAbs (lt_ord_vl (by decide)) hcZPLd4 fg3 stg3 (by rw [hstg3]) trivial hrung3
      obtain ⟨fp1, stp1, hfp1, hsp1, hpcp1, hqp1, hrunp1⟩ := exec_movFromR0 2 (by decide) (codeAt_head hcZPMv2) fp0 stp0 hpcp0 trivial hrunp0
      obtain ⟨fp2, stp2, hfp2, hsp2, hpcp2, hqp2, hrunp2⟩ := exec_emitLoadAbs (lt_ord_vl (by decide)) hcZPLd5 fp1 stp1 hpcp1 trivial hrunp1
      obtain ⟨fp3, stp3, hfp3, hsp3, hpcp3, hqp3, hrunp3⟩ := exec_addR 2 (by decide) (codeAt_head hcZP4) fp2 stp2 hpcp2 trivial hrunp2
      obtain ⟨fp4, stp4, hfp4, hsp4, hpcp4, hqp4, hrunp4⟩ := exec_addi Hop3ProdRam.zeros (codeAt_head (codeAt_tail hcZP4)) fp3 stp3 hpcp3 trivial hrunp3
      obtain ⟨fp5, stp5, hfp5, hsp5, hpcp5, hqp5, hrunp5⟩ := exec_movFromR0 1 (by decide) (codeAt_head (codeAt_tail (codeAt_tail hcZP4))) fp4 stp4 hpcp4 trivial hrunp4
      obtain ⟨fp6, stp6, hfp6, hsp6, hpcp6, ⟨_, hqp6⟩, hrunp6⟩ := exec_loadMem (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hcZP4)))) fp5 stp5 hpcp5 trivial hrunp5
      obtain ⟨fp7, stp7, hfp7, hsp7, hpcp7, hqp7, hrunp7⟩ := exec_emitStoreR0Abs (lt_ord_vl (by decide)) hcZPSt0 fp6 stp6 (by clear * - hpcp6; omega) trivial hrunp6
      obtain ⟨fp8, stp8, hfp8, hsp8, hpcp8, hqp8, hrunp8⟩ := exec_jal (pc := zStart + 61) (by clear * - hSubs; have := hSubs.pushU32Ord; omega) (codeAt_head hcZPJal) fp7 stp7 hpcp7 trivial hrunp7
      have hzk := hC.zeros_ok k hkLt
      have hAddrZ : (((Goldilocks.ofNat k).add (Goldilocks.ofNat hC.zeroOff)).add (Goldilocks.ofNat Hop3ProdRam.zeros)).add (Goldilocks.ofNat 0) =
          Goldilocks.ofNat (Hop3ProdRam.zeros + hC.zeroOff + k) := by
        rw [gl_ofNat_zero, gl_add_zero, gl_add_ofNat_eq, gl_add_ofNat_eq]; congr 1; clear * -; omega
      have hAddrZNat : ((((Goldilocks.ofNat k).add (Goldilocks.ofNat hC.zeroOff)).add (Goldilocks.ofNat Hop3ProdRam.zeros)).add (Goldilocks.ofNat 0)).toNat =
          Hop3ProdRam.zeros + hC.zeroOff + k := by
        rw [hAddrZ, gl_toNat_ofNat_of_lt (lt_ord_vl (by clear * - hkLt hzBound; unfold Hop3ProdRam.zeros Hop3ProdRam.maxZeros at *; omega))]
      have hZeroVal : st.mem (Hop3ProdRam.zeros + hC.zeroOff + k) = GoldilocksExt5.embed (Goldilocks.ofNat (c.graph.zeros[k]'hkLt)) := by
        rw [hFrZ _ ⟨by unfold Hop3ProdRam.zeros StdRam.APP_BASE; omega, by unfold Hop3ProdRam.zeros Hop3ProdRam.t Hop3ProdRam.tBase; omega,
                by unfold Hop3ProdRam.zeros Hop3ProdRam.t Hop3ProdRam.tBase; omega, by unfold Hop3ProdRam.zeros Hop3ProdRam.t Hop3ProdRam.tBase; omega⟩]
        exact hzk.2
      have hmp8 : stp8.r3 = Goldilocks.ofNat (zStart + 62) ∧
          stp8.mem = memWrite st.mem Ram.ARG0 (GoldilocksExt5.embed (Goldilocks.ofNat (c.graph.zeros[k]'hkLt))) := by
        simp only [hqp8, hqp7, hqp6, hqp5, hqp4, hqp3, hqp2, hqp1, hqp0, hm3,
          VmState.setReg, VmState.getReg, hT4Z, hT5Z, GoldilocksExt5.embed, hAddrZNat, hZeroVal,
          show zStart + 61 + 1 = zStart + 62 by clear * -; omega, and_self]
      have hInvP8 : B2StreamInv tape stp8.mem 16 (bs ++ Wire.encU64 c.graph.zeros.size ++ zPref k) :=
        b2StreamInv_congr_mem (m2 := stp8.mem) (fun a ha => by rw [hmp8.2, memWrite_ne (fun h => not_b2StreamFootprint_of_eq (Or.inl h) ha)]) hInvZ
      obtain ⟨fp9, stp9, hfp9, hsp9, hpcp9, ⟨hSPp9, hBp9, hInvp9, hFrp9⟩, hrunp9⟩ :=
        exec_subB2PushU32Le (pc := pcs.pushU32Pc) (pushBytePc := pcs.pushBytePc) (flushPc := pcs.flushPc)
          (zeroPc := pcs.zeroPc) (feed8Pc := pcs.feed8Pc) (feed5Pc := pcs.feed5Pc) (retPc := zStart + 62)
          (sp := sp) (domId := 16) (v := c.graph.zeros[k]'hkLt) (by clear * - hzk hNOrd; omega)
          (by simp only [List.length_append, encU64_len_vl, hzPrefLen]; clear * - hLen hkLt; omega)
          (by clear * - hpcOrd; omega) hSubs.pushU32Ord hSubs.pushBOrd hSubs.flushOrd hSubs.zeroOrd hSubs.feed8Ord hSubs.feed5Ord
          hspLo (by clear * - hspHi; omega) hSubs.cPushU32 hSubs.cPushB hSubs.cFlush hSubs.cZero hSubs.cFeed8 hSubs.cFeed5
          fp8 stp8 hpcp8 ⟨hmp8.1, by rw [hmp8.2, memWrite_ne (by decide), hSPZ], by rw [hmp8.2, memWrite_same],
            by rw [hmp8.2, memWrite_ne (by decide)]; exact b2h_ord_mono_vl (c := 208 + 104 * k) (by clear * - hBZ; omega) hhOrd (by clear * - hkLt; omega), hInvP8⟩ hrunp8
      have hAppP9 : MemAgreeOn (fun a => StdRam.APP_BASE ≤ a) st.mem stp9.mem := fun a ha => by
        rw [hFrp9 a (appAddr_not_b2PushWordFootprint hspHi ha), hmp8.2,
            memWrite_ne (by clear * - ha; dsimp only [Ram.ARG0, StdRam.APP_BASE] at *; omega)]
      obtain ⟨fi0, sti0, hfi0, hsi0, hpci0, hqi0, hruni0⟩ := exec_emitLoadAbs (lt_ord_vl (by decide)) hcZILd5 fp9 stp9 hpcp9 trivial hrunp9
      obtain ⟨fi1, sti1, hfi1, hsi1, hpci1, hqi1, hruni1⟩ := exec_addi 1 (codeAt_head hcZIAdd) fi0 sti0 hpci0 trivial hruni0
      obtain ⟨fi2, sti2, hfi2, hsi2, hpci2, hqi2, hruni2⟩ := exec_emitStoreR0Abs (lt_ord_vl (by decide)) hcZISt5 fi1 sti1 hpci1 trivial hruni1
      obtain ⟨fi3, sti3, hfi3, hsi3, hpci3, hqi3, hruni3⟩ := exec_jmp (pc := zStart + 71) (target := zStart + 37) (by clear * - hpcOrd; omega) (codeAt_head hcZIJmp) fi2 sti2 hpci2 trivial hruni2
      have hmi3 : sti3.mem = memWrite stp9.mem (Hop3ProdRam.t 5) (GoldilocksExt5.embed (Goldilocks.ofNat (k + 1))) := by
        have ht5p9 : stp9.mem (Hop3ProdRam.t 5) = GoldilocksExt5.embed (Goldilocks.ofNat k) := by rw [hAppP9 _ (by decide), hT5Z]
        simp only [hqi3, hqi2, hqi1, hqi0, ht5p9, GoldilocksExt5.embed, gl_add_ofNat_eq]
      have hPrefSucc : (bs ++ Wire.encU64 c.graph.zeros.size ++ zPref (k + 1)) =
          (bs ++ Wire.encU64 c.graph.zeros.size ++ zPref k) ++ Wire.encU32 (c.graph.zeros[k]'hkLt) := by
        have hgetD : c.graph.zeros.getD k 0 = c.graph.zeros[k]'hkLt := by simp [Array.getD, hkLt]
        simp only [zPref, List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, hgetD, List.append_assoc]
      rw [hmp8.2, memWrite_ne (by decide)] at hBp9
      refine Or.inr ⟨fi3, sti3,
        by clear * - hfg0 hfg1 hfg2 hfg3 hfp0 hfp1 hfp2 hfp3 hfp4 hfp5 hfp6 hfp7 hfp8 hfp9 hfi0 hfi1 hfi2 hfi3; omega,
        by clear * - hsg0 hsg1 hsg2 hsg3 hsp0 hsp1 hsp2 hsp3 hsp4 hsp5 hsp6 hsp7 hsp8 hsp9 hsi0 hsi1 hsi2 hsi3; omega,
        hpci3, ⟨k + 1, by clear * - hkLt; omega,
          by rw [hmi3, memWrite_ne (by decide), hSPp9],
          by rw [hmi3, memWrite_ne (by decide), hAppP9 _ (by decide), hT3Z],
          by rw [hmi3, memWrite_ne (by decide), hAppP9 _ (by decide), hT4Z],
          by rw [hmi3, memWrite_same],
          by rw [hmi3, memWrite_ne (by decide)]; clear * - hBZ hBp9; omega,
          by rw [hPrefSucc]; exact b2StreamInv_congr_mem (m2 := sti3.mem) (fun a ha => by
               rw [hmi3, memWrite_ne (fun h => appAddr_not_b2StreamFootprint (by rw [h]; decide) ha)]) hInvp9,
          fun a ha => by rw [hmi3, memWrite_ne ha.2.2.2, hAppP9 a ha.1, hFrZ a ha]⟩, fun _ h => h, hruni3⟩
  have hZInv0 : ZInv sta6 :=
    ⟨0, Nat.zero_le _,
     by rw [hma6, memWrite_ne (by decide), hma4, memWrite_ne (by decide), hSP2],
     by rw [hma6, memWrite_ne (by decide), hma4, memWrite_ne (by decide), hFr2 _ (appAddr_not_b2PushWordFootprint hspHi (by decide)), hma1, memWrite_same],
     by rw [hma6, memWrite_ne (by decide), hma4, memWrite_same],
     by rw [hma6, memWrite_same],
     by rw [hma6, memWrite_ne (by decide), hma4, memWrite_ne (by decide)]; rw [hma1, memWrite_ne (by decide)] at hB2; clear * - hB2; omega,
     by simp only [zPref, List.range_zero, List.flatMap_nil, List.append_nil]
        exact b2StreamInv_congr_mem (m2 := sta6.mem) (fun a ha => by
          rw [hma6, memWrite_ne (fun h => appAddr_not_b2StreamFootprint (by rw [h]; decide) ha),
              hma4, memWrite_ne (fun h => appAddr_not_b2StreamFootprint (by rw [h]; decide) ha)]) hInv2,
     fun a ⟨haApp, ha3, ha4, ha5⟩ => by
       rw [hma6, memWrite_ne ha5, hma4, memWrite_ne ha4, hFr2 a (appAddr_not_b2PushWordFootprint hspHi haApp), hma1, memWrite_ne ha3]⟩
  obtain ⟨fZ, stZ, hfZ, hsZ, hpcZ, ⟨hSPZ, hBZ, hInvZ, hFrZ⟩, hrunZ⟩ :=
    execLeadsS_while (prog := prog) (pubIo := pubIo) (memSize := memSize) (tape := tape)
      (pcLoop := zStart + 37) (pcExit := zStart + 72) ZInv (fun _ s => ZDone s) hZStep fa6 sta6 hpca6 hZInv0 hruna6
  have hEncManyEq : zPref c.graph.zeros.size = Wire.encMany Wire.encU32 c.graph.zeros := by
    have hgen : ∀ k (hk : k ≤ c.graph.zeros.size),
        zPref k = (c.graph.zeros.toList.take k).flatMap Wire.encU32 := fun k => by
      induction k with
      | zero => intro _; simp [zPref]
      | succ k ih =>
        intro hk
        have htk : c.graph.zeros.toList.take (k + 1) = c.graph.zeros.toList.take k ++ [c.graph.zeros[k]'(by omega)] := by
          rw [List.take_succ_eq_append_getElem (by simp; omega)]; rfl
        have hgetD : c.graph.zeros.getD k 0 = c.graph.zeros[k]'(by omega) := by simp [Array.getD, show k < c.graph.zeros.size by omega]
        rw [htk, List.flatMap_append, ← ih (by omega)]
        simp only [zPref, List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, hgetD]
    have hAll := hgen c.graph.zeros.size (le_refl _)
    rwa [List.take_of_length_le (by simp)] at hAll
  rw [hEncManyEq] at hInvZ
  exact ⟨fZ, stZ, by clear * - hfa0 hfa1 hfa2 hfa3 hfa4 hfa5 hfa6 hfZ; omega,
    by clear * - hsa0 hsa1 hsa2 hsa3 hsa4 hsa5 hsa6 hsZ; omega, hpcZ, ⟨hSPZ, hBZ, hInvZ, hFrZ⟩, hrunZ⟩

/-- Helper: skip one `[movi cVal, beq 2 tgt]` check when `tag ≠ cVal`. -/
private theorem exec_vhn_skipCheck {pcC tag cVal tgt : Nat}
    (htgt : tgt < Goldilocks.order) (hne : tag ≠ cVal) (htag : tag < 10) (hcLt : cVal < 10)
    (hcC : CodeAt prog pcC [insMoviNat cVal, insBeq 2 tgt]) :
    ExecLeadsP prog pubIo memSize tape pcC (pcC + 2)
      (fun st => st.r2 = Goldilocks.ofNat tag)
      (fun st0 st1 => st1.r1 = st0.r1 ∧ st1.r2 = st0.r2 ∧ st1.mem = st0.mem) := by
  intro fIn stIn hpcIn hr2In hrunIn
  obtain ⟨fx0, stx0, hfx0, hsx0, hpcx0, hqx0, hrunx0⟩ := exec_moviNat cVal (codeAt_head hcC) fIn stIn hpcIn trivial hrunIn
  obtain ⟨fx1, stx1, hfx1, hsx1, hrunx1, hbrC⟩ := exec_beq_split (rs := 2) (target := tgt) (by decide) htgt (codeAt_head (codeAt_tail hcC)) hpcx0 hrunx0
  rcases hbrC with ⟨heq, _⟩ | ⟨_, hstx1⟩
  · rw [hqx0] at heq; simp only [VmState.getReg, hr2In] at heq
    exact absurd (gl_ofNat_inj_of_lt (lt_ord_vl (by clear * - hcLt; omega)) (lt_ord_vl (by clear * - htag; omega)) heq).symm hne
  · exact ⟨fx1, stx1, by clear * - hfx0 hfx1; omega, by clear * - hsx0 hsx1; omega,
      by rw [hstx1],
      ⟨by simp only [hstx1, hqx0], by simp only [hstx1, hqx0], by simp only [hstx1, hqx0]⟩, hrunx1⟩

/-- Helper: take one `[movi cVal, beq 2 tgt]` branch when `tag = cVal`. -/
private theorem exec_vhn_takeCheck {pcC tag cVal tgt : Nat}
    (htgt : tgt < Goldilocks.order) (heq : tag = cVal)
    (hcC : CodeAt prog pcC [insMoviNat cVal, insBeq 2 tgt]) :
    ExecLeadsP prog pubIo memSize tape pcC tgt
      (fun st => st.r2 = Goldilocks.ofNat tag)
      (fun st0 st1 => st1.r1 = st0.r1 ∧ st1.mem = st0.mem) := by
  intro fIn stIn hpcIn hr2In hrunIn
  obtain ⟨fx0, stx0, hfx0, hsx0, hpcx0, hqx0, hrunx0⟩ := exec_moviNat cVal (codeAt_head hcC) fIn stIn hpcIn trivial hrunIn
  obtain ⟨fx1, stx1, hfx1, hsx1, hrunx1, hbrC⟩ := exec_beq_split (rs := 2) (target := tgt) (by decide) htgt (codeAt_head (codeAt_tail hcC)) hpcx0 hrunx0
  rcases hbrC with ⟨_, hstx1⟩ | ⟨hne, _⟩
  · exact ⟨fx1, stx1, by clear * - hfx0 hfx1; omega, by clear * - hsx0 hsx1; omega,
      by simp only [hstx1], ⟨by simp only [hstx1, hqx0], by simp only [hstx1, hqx0]⟩, hrunx1⟩
  · rw [hqx0] at hne; simp only [VmState.getReg, hr2In, heq] at hne; exact absurd rfl hne

/-- Helper: `sub_b2_push_val` only reads `(st.mem Ram.ARG0).c0` (limbs `c1..c4` are overwritten
by `ext5_from_r0` before jumping to `sub_b2_push_u32_word`). -/
private theorem exec_subB2PushVal_c0 {pc pushU32WordPc flushPc pushBytePc zeroPc feed8Pc feed5Pc retPc sp domId : Nat}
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
        (st.mem Ram.ARG0).c0 = a ∧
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
  have ⟨p3, hcStJ, l3⟩ := codeAt_peel_vl hcode hlen (nx := 11) (ny := 2) rfl
  have ⟨p2, hcSR2, l2⟩ := codeAt_peel_vl p3 l3 (nx := 9) (ny := 2) hSR
  have ⟨hcSR1, hcMid, _⟩ := codeAt_peel_vl p2 l2 (nx := 2) (ny := 7) rfl
  obtain ⟨f0, sta0, hf0, hs0, hpc0, hq0, hruna0⟩ := exec_emitSetReg_ne0 (dst := 1) (val := 0) (by decide) (by decide) hcSR1 fuel st0 hpc trivial hrun0
  obtain ⟨f1, sta1, hf1, hs1, hpc1, ⟨_, hq1⟩, hruna1⟩ := exec_loadMem (codeAt_head hcMid) f0 sta0 hpc0 trivial hruna0
  obtain ⟨f2, sta2, hf2, hs2, hpc2, hq2, hruna2⟩ := exec_splitU64_u32 (codeAt_head (codeAt_tail hcMid)) f1 sta1 hpc1 trivial hruna1
  obtain ⟨f3, sta3, hf3, hs3, hpc3, hq3, hruna3⟩ := exec_movFromR0 2 (by decide) (codeAt_head (codeAt_tail (codeAt_tail hcMid))) f2 sta2 hpc2 trivial hruna2
  obtain ⟨f4, sta4, hf4, hs4, hpc4, hq4, hruna4⟩ := exec_movToR0 1 (by decide) (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hcMid)))) f3 sta3 hpc3 trivial hruna3
  have hcM3 := codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hcMid)))
  obtain ⟨f5, sta5, hf5, hs5, hpc5, hq5, hruna5⟩ := exec_ext5FromR0 (codeAt_head hcM3) f4 sta4 hpc4 trivial hruna4
  obtain ⟨f6, sta6, hf6, hs6, hpc6, hq6, hruna6⟩ := exec_movToR0 2 (by decide) (codeAt_head (codeAt_tail hcM3)) f5 sta5 hpc5 trivial hruna5
  obtain ⟨f7, sta7, hf7, hs7, hpc7, hq7, hruna7⟩ := exec_ext5MulXAddR0 (codeAt_head (codeAt_tail (codeAt_tail hcM3))) f6 sta6 hpc6 (by show sta6.e.c4 = Goldilocks.zero; rw [hq6, hq5]; rfl) hruna6
  obtain ⟨f8, sta8, hf8, hs8, hpc8, hq8, hruna8⟩ := exec_emitSetReg_ne0 (pc := pc + 9) (dst := 1) (val := 0) (by decide) (by decide) hcSR2 f7 sta7 (by clear * - hpc7; omega) trivial hruna7
  obtain ⟨f9, sta9, hf9, hs9, hpc9, ⟨_, hq9⟩, hruna9⟩ := exec_storeMem (codeAt_head hcStJ) f8 sta8 hpc8 trivial hruna8
  obtain ⟨f10, sta10, hf10, hs10, hpc10, hq10, hruna10⟩ := exec_jmp (pc := pc + 12) (target := pushU32WordPc) (by clear * - hpuwOrd; omega) (codeAt_head (codeAt_tail hcStJ)) f9 sta9 (by clear * - hpc9; omega) trivial hruna9
  have hStA10 : sta10.r3 = Goldilocks.ofNat retPc ∧
      sta10.mem = memWrite st0.mem Ram.ARG0
        ⟨Goldilocks.ofNat (a.toNat % 2 ^ 32), Goldilocks.ofNat (a.toNat / 2 ^ 32), Goldilocks.zero, Goldilocks.zero, Goldilocks.zero⟩ := by
    have hStA4 : sta4.r0 = Goldilocks.ofNat (a.toNat / 2 ^ 32) ∧ sta4.r2 = Goldilocks.ofNat (a.toNat % 2 ^ 32) ∧
        sta4.r3 = Goldilocks.ofNat retPc ∧ sta4.mem = st0.mem := by
      simp only [hq4, hq3, hq2, hq1, hq0, VmState.setReg, VmState.getReg, hr3, zadd_vl (a := Ram.ARG0) (by decide), hArg0, and_self]
    simp only [hq10, hq9, hq8, hq7, hq6, hq5, VmState.setReg, VmState.getReg, hStA4.1, hStA4.2.1, hStA4.2.2.1, hStA4.2.2.2,
      zadd_vl (a := Ram.ARG0) (by decide), GoldilocksExt5.embed, and_self]
  have hlo : a.toNat % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hhi : a.toNat / 2 ^ 32 < 2 ^ 32 := by have := gl_toNat_lt_order a; rw [gl_order_val] at this; omega
  have hEqVal : a.toNat % 2 ^ 32 + 2 ^ 32 * (a.toNat / 2 ^ 32) = a.val.toNat := by
    change a.toNat % 2 ^ 32 + 2 ^ 32 * (a.toNat / 2 ^ 32) = a.toNat; omega
  have hInv10 : B2StreamInv tape sta10.mem domId bs :=
    b2StreamInv_congr_mem (m2 := sta10.mem) (fun x hx => by rw [hStA10.2, memWrite_ne (fun h => not_b2StreamFootprint_of_eq (Or.inl h) hx)]) hInv
  obtain ⟨f11, sta11, hf11, hs11, hpc11, ⟨hSP11, hB11, hInv11, hFr11⟩, hruna11⟩ :=
    exec_subB2PushU32Word (pc := pushU32WordPc) (flushPc := flushPc) (pushBytePc := pushBytePc)
      (zeroPc := zeroPc) (feed8Pc := feed8Pc) (feed5Pc := feed5Pc) (retPc := retPc) (sp := sp) (domId := domId)
      (lo := a.toNat % 2 ^ 32) (hi := a.toNat / 2 ^ 32) (bs := bs)
      hret hpuwOrd hpbOrd hflushOrd hzOrd hf8Ord hf5Ord hspLo hspHi hlo hhi hLen hPUW hPB hFlush hZero hFeed8 hFeed5
      f10 sta10 hpc10
      ⟨hStA10.1, by rw [hStA10.2, memWrite_ne (by decide), hSP], by rw [hStA10.2, memWrite_same],
       by rw [hStA10.2, memWrite_ne (by decide)]; exact hhOrd, hInv10⟩ hruna10
  exact ⟨f11, sta11,
    by clear * - hf0 hf1 hf2 hf3 hf4 hf5 hf6 hf7 hf8 hf9 hf10 hf11; omega,
    by clear * - hs0 hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8 hs9 hs10 hs11; omega,
    hpc11, ⟨hSP11, by rw [hStA10.2, memWrite_ne (by decide)] at hB11; exact hB11,
    by unfold Wire.encFelt; rw [← hEqVal]; exact hInv11,
    fun x hx => by rw [hFr11 x hx, hStA10.2, memWrite_ne (fun h => hx (Or.inl (Or.inr (Or.inl h))))]⟩, hruna11⟩

/-- Helper: tag 0 (`Node.const a`) payload (`9` instrs, `ndStart + 54 .. +63`, jumps to `ndStart + 88`). -/
private theorem exec_vhn_tag0 {ndStart sp cidx : Nat} {pcs : Hop3B2SubPcs}
    {cell : GoldilocksExt5} {a : Goldilocks} {bs : List UInt8}
    (hpcOrd : ndStart + 95 < Goldilocks.order)
    (hspLo : Ram.CALL_STACK_BASE ≤ sp) (hspHi : sp + 6 < Ram.CALL_STACK_BASE + 32)
    (hcidx : cidx < Hop3ProdRam.maxConsts) (hc1 : cell.c1 = Goldilocks.ofNat cidx)
    (hLen : bs.length + 8 < 2 ^ 32)
    (hSubs : Hop3B2SubsCode prog pcs)
    (hcTag0 : CodeAt prog (ndStart + 54)
      ([insLoadMem (Hop3ProdRam.t 6), insExt5GetLimb 1, insMovFromR0 1, insLoadMem Hop3ProdRam.constPool] ++
       emitSetReg 1 0 ++ [insStoreMem Ram.ARG0, insJal pcs.pushValPc, insJmp (ndStart + 88)])) :
    ExecLeadsP prog pubIo memSize tape (ndStart + 54) (ndStart + 88)
      (fun st =>
        st.r1 = Goldilocks.ofNat 0 ∧
        st.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        st.mem (Hop3ProdRam.t 6) = cell ∧
        (st.mem (Hop3ProdRam.constPool + cidx)).c0 = a ∧
        8 * ((st.mem Ram.B2_NEXT_H).c0.toNat + 208) + 8 < Goldilocks.order ∧
        B2StreamInv tape st.mem 16 bs)
      (fun st0 st1 =>
        st1.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        (st1.mem Ram.B2_NEXT_H).c0.toNat ≤ (st0.mem Ram.B2_NEXT_H).c0.toNat + 208 ∧
        B2StreamInv tape st1.mem 16 (bs ++ Wire.encFelt a) ∧
        MemAgreeOn (fun addr => StdRam.APP_BASE ≤ addr) st0.mem st1.mem) := by
  intro fIn stIn hpcIn ⟨hr1, hSP, hT6, hCp, hhOrd, hInv⟩ hrunIn
  have hSR : (emitSetReg 1 0).length = 2 := emitSetReg_ne0_len (by decide)
  have ⟨t0a, hcT0b, lt0a⟩ := codeAt_peel_vl hcTag0 (by simp only [List.length_append, List.length_cons, List.length_nil, hSR]) (nx := 6) (ny := 3) rfl
  have ⟨hcT0a, hcT0sr, _⟩ := codeAt_peel_vl t0a lt0a (nx := 4) (ny := 2) hSR
  obtain ⟨fx0, stx0, hfx0, hsx0, hpcx0, ⟨_, hqx0⟩, hrunx0⟩ := exec_loadMem (codeAt_head hcT0a) fIn stIn hpcIn trivial hrunIn
  obtain ⟨fx1, stx1, hfx1, hsx1, hpcx1, hqx1, hrunx1⟩ := exec_ext5GetLimb 1 (by decide) (codeAt_head (codeAt_tail hcT0a)) fx0 stx0 hpcx0 trivial hrunx0
  obtain ⟨fx2, stx2, hfx2, hsx2, hpcx2, hqx2, hrunx2⟩ := exec_movFromR0 1 (by decide) (codeAt_head (codeAt_tail (codeAt_tail hcT0a))) fx1 stx1 hpcx1 trivial hrunx1
  obtain ⟨fx3, stx3, hfx3, hsx3, hpcx3, ⟨_, hqx3⟩, hrunx3⟩ := exec_loadMem (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hcT0a)))) fx2 stx2 hpcx2 trivial hrunx2
  obtain ⟨fx4, stx4, hfx4, hsx4, hpcx4, hqx4, hrunx4⟩ := exec_emitSetReg_ne0 (dst := 1) (val := 0) (by decide) (by decide) hcT0sr fx3 stx3 (by clear * - hpcx3; omega) trivial hrunx3
  obtain ⟨fx5, stx5, hfx5, hsx5, hpcx5, ⟨_, hqx5⟩, hrunx5⟩ := exec_storeMem (codeAt_head hcT0b) fx4 stx4 hpcx4 trivial hrunx4
  obtain ⟨fx6, stx6, hfx6, hsx6, hpcx6, hqx6, hrunx6⟩ := exec_jal (pc := ndStart + 61) (by clear * - hSubs; have := hSubs.pushValOrd; omega) (codeAt_head (codeAt_tail hcT0b)) fx5 stx5 hpcx5 trivial hrunx5
  have hCpAddr : ((Goldilocks.ofNat cidx).add (Goldilocks.ofNat Hop3ProdRam.constPool)).toNat = Hop3ProdRam.constPool + cidx := by
    rw [gl_add_ofNat_eq, gl_toNat_ofNat_of_lt (lt_ord_vl (by clear * - hcidx; unfold Hop3ProdRam.constPool Hop3ProdRam.maxConsts at *; omega))]; clear * -; omega
  have hmx6 : stx6.r3 = Goldilocks.ofNat (ndStart + 62) ∧
      stx6.mem = memWrite stIn.mem Ram.ARG0 (stIn.mem (Hop3ProdRam.constPool + cidx)) := by
    simp only [hqx6, hqx5, hqx4, hqx3, hqx2, hqx1, hqx0, VmState.setReg, hr1,
      zadd_vl (a := Hop3ProdRam.t 6) (by decide), zadd_vl (a := Ram.ARG0) (by decide),
      hT6, ext5GetLimb, hc1, hCpAddr, show ndStart + 61 + 1 = ndStart + 62 by clear * -; omega, and_self]
  have hInvX6 : B2StreamInv tape stx6.mem 16 bs :=
    b2StreamInv_congr_mem (m2 := stx6.mem) (fun addr ha => by rw [hmx6.2, memWrite_ne (fun h => not_b2StreamFootprint_of_eq (Or.inl h) ha)]) hInv
  obtain ⟨fx7, stx7, hfx7, hsx7, hpcx7, ⟨hSPx7, hBx7, hInvx7, hFrx7⟩, hrunx7⟩ :=
    exec_subB2PushVal_c0 (pc := pcs.pushValPc) (pushU32WordPc := pcs.pushU32WPc) (flushPc := pcs.flushPc)
      (pushBytePc := pcs.pushBytePc) (zeroPc := pcs.zeroPc) (feed8Pc := pcs.feed8Pc) (feed5Pc := pcs.feed5Pc)
      (retPc := ndStart + 62) (sp := sp) (domId := 16) (a := a) (bs := bs)
      (by clear * - hpcOrd; omega) hSubs.pushUWOrd hSubs.pushBOrd hSubs.flushOrd hSubs.zeroOrd hSubs.feed8Ord hSubs.feed5Ord
      hspLo (by clear * - hspHi; omega) hLen
      hSubs.cPushVal hSubs.cPushUW hSubs.cPushB hSubs.cFlush hSubs.cZero hSubs.cFeed8 hSubs.cFeed5
      fx6 stx6 hpcx6 ⟨hmx6.1, by rw [hmx6.2, memWrite_ne (by decide), hSP],
        by rw [hmx6.2, memWrite_same, hCp], by rw [hmx6.2, memWrite_ne (by decide)]; exact hhOrd, hInvX6⟩ hrunx6
  obtain ⟨fx8, stx8, hfx8, hsx8, hpcx8, hqx8, hrunx8⟩ :=
    exec_jmp (pc := ndStart + 62) (target := ndStart + 88) (by clear * - hpcOrd; omega) (codeAt_head (codeAt_tail (codeAt_tail hcT0b))) fx7 stx7 hpcx7 trivial hrunx7
  rw [hmx6.2, memWrite_ne (by decide)] at hBx7
  exact ⟨fx8, stx8, by clear * - hfx0 hfx1 hfx2 hfx3 hfx4 hfx5 hfx6 hfx7 hfx8; omega,
    by clear * - hsx0 hsx1 hsx2 hsx3 hsx4 hsx5 hsx6 hsx7 hsx8; omega, hpcx8,
    ⟨by simp only [hqx8, hSPx7], by simp only [hqx8]; exact hBx7, by simp only [hqx8]; exact hInvx7,
     fun addr ha => by simp only [hqx8]; rw [hFrx7 addr (appAddr_not_b2PushWordFootprint hspHi ha), hmx6.2,
       memWrite_ne (by clear * - ha; dsimp only [Ram.ARG0, StdRam.APP_BASE] at *; omega)]⟩, hrunx8⟩

/-- Helper: tag 1 (`Node.var col`) payload (`20` instrs, `ndStart + 63 .. +83`, jumps to `ndStart + 88`). -/
private theorem exec_vhn_tag1 {ndStart sp : Nat} {pcs : Hop3B2SubPcs}
    {cell : GoldilocksExt5} {col : ColRef} {bs : List UInt8}
    (hpcOrd : ndStart + 95 < Goldilocks.order)
    (hspLo : Ram.CALL_STACK_BASE ≤ sp) (hspHi : sp + 6 < Ram.CALL_STACK_BASE + 32)
    (hc1 : cell.c1 = Goldilocks.ofNat (v7SourceCode col.source))
    (hc2 : cell.c2 = Goldilocks.ofNat (if col.next then 1 else 0))
    (hc3 : cell.c3 = Goldilocks.ofNat col.index)
    (hcolLt : col.index < Hop3ProdRam.maxWidth)
    (hLen : bs.length + 6 < 2 ^ 32)
    (hSubs : Hop3B2SubsCode prog pcs)
    (hcTag1 : CodeAt prog (ndStart + 63)
      ([insLoadMem (Hop3ProdRam.t 6), insExt5GetLimb 1, insExt5FromR0, insStoreMem Ram.ARG0, insJal pcs.pushBytePc] ++
       emitSetReg 1 0 ++
       [insLoadMem (Hop3ProdRam.t 6), insExt5GetLimb 2, insExt5FromR0, insStoreMem Ram.ARG0, insJal pcs.pushBytePc] ++
       emitSetReg 1 0 ++
       [insLoadMem (Hop3ProdRam.t 6), insExt5GetLimb 3, insExt5FromR0, insStoreMem Ram.ARG0, insJal pcs.pushU32Pc, insJmp (ndStart + 88)])) :
    ExecLeadsP prog pubIo memSize tape (ndStart + 63) (ndStart + 88)
      (fun st =>
        st.r1 = Goldilocks.ofNat 0 ∧
        st.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        st.mem (Hop3ProdRam.t 6) = cell ∧
        8 * ((st.mem Ram.B2_NEXT_H).c0.toNat + 156) + 8 < Goldilocks.order ∧
        B2StreamInv tape st.mem 16 bs)
      (fun st0 st1 =>
        st1.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        (st1.mem Ram.B2_NEXT_H).c0.toNat ≤ (st0.mem Ram.B2_NEXT_H).c0.toNat + 156 ∧
        B2StreamInv tape st1.mem 16 (bs ++ Wire.encU8 (v7SourceCode col.source) ++
          Wire.encU8 (if col.next then 1 else 0) ++ Wire.encU32 col.index) ∧
        MemAgreeOn (fun addr => StdRam.APP_BASE ≤ addr) st0.mem st1.mem) := by
  intro fIn stIn hpcIn ⟨hr1, hSP, hT6, hhOrd, hInv⟩ hrunIn
  have hSR : (emitSetReg 1 0).length = 2 := emitSetReg_ne0_len (by decide)
  have ⟨t1b, hcT1c, lt1b⟩ := codeAt_peel_vl hcTag1 (by simp only [List.length_append, List.length_cons, List.length_nil, hSR]) (nx := 14) (ny := 6) rfl
  have ⟨t1a, hcT1sr2, lt1a⟩ := codeAt_peel_vl t1b lt1b (nx := 12) (ny := 2) hSR
  have ⟨t10, hcT1b2, lt10⟩ := codeAt_peel_vl t1a lt1a (nx := 7) (ny := 5) rfl
  have ⟨hcT1b1, hcT1sr1, _⟩ := codeAt_peel_vl t10 lt10 (nx := 5) (ny := 2) hSR
  have ⟨hcT1u3, hcT1jmp⟩ := codeAt_split (show CodeAt prog (ndStart + 77)
    ([insLoadMem (Hop3ProdRam.t 6), insExt5GetLimb 3, insExt5FromR0, insStoreMem Ram.ARG0, insJal pcs.pushU32Pc] ++
     [insJmp (ndStart + 88)]) from hcT1c) (n := 5) (by rfl)
  have hSrcLt : v7SourceCode col.source < 256 := by cases col.source <;> decide
  have hNxtLt : (if col.next then 1 else 0) < 256 := by cases col.next <;> decide
  obtain ⟨fx1, stx1, hfx1, hsx1, hpcx1, ⟨hSPx1, hBx1, hInvx1, hFrx1⟩, hrunx1⟩ :=
    exec_vhn_pushLimbByte (pc := ndStart + 63) (sp := sp) (limb := 1) (val := v7SourceCode col.source)
      (by decide) hSrcLt (by clear * - hLen; omega) (by clear * - hpcOrd; omega) hspLo hspHi hSubs hcT1b1
      fIn stIn hpcIn ⟨hr1, hSP, by rw [hT6]; exact hc1, b2h_ord_mono_vl (c := 0) (by omega) hhOrd (by decide), hInv⟩ hrunIn
  obtain ⟨fx2, stx2, hfx2, hsx2, hpcx2, hqx2, hrunx2⟩ := exec_emitSetReg_ne0 (dst := 1) (val := 0) (by decide) (by decide) hcT1sr1 fx1 stx1 hpcx1 trivial hrunx1
  have hmx2 : stx2.r1 = Goldilocks.ofNat 0 ∧ stx2.mem = stx1.mem := by simp only [hqx2, VmState.setReg, and_self]
  obtain ⟨fx3, stx3, hfx3, hsx3, hpcx3, ⟨hSPx3, hBx3, hInvx3, hFrx3⟩, hrunx3⟩ :=
    exec_vhn_pushLimbByte (pc := ndStart + 70) (sp := sp) (limb := 2) (val := if col.next then 1 else 0)
      (bs := bs ++ Wire.encU8 (v7SourceCode col.source))
      (by decide) hNxtLt (by simp only [List.length_append, encU8_len_vl]; clear * - hLen; omega)
      (by clear * - hpcOrd; omega) hspLo hspHi hSubs hcT1b2 fx2 stx2 hpcx2
      ⟨hmx2.1, by rw [hmx2.2, hSPx1], by rw [hmx2.2, hFrx1 _ (by decide), hT6]; exact hc2,
        by rw [hmx2.2]; exact b2h_ord_mono_vl (c := 26) hBx1 hhOrd (by decide), by rw [hmx2.2]; exact hInvx1⟩ hrunx2
  obtain ⟨fx4, stx4, hfx4, hsx4, hpcx4, hqx4, hrunx4⟩ := exec_emitSetReg_ne0 (dst := 1) (val := 0) (by decide) (by decide) hcT1sr2 fx3 stx3 hpcx3 trivial hrunx3
  have hmx4 : stx4.r1 = Goldilocks.ofNat 0 ∧ stx4.mem = stx3.mem := by simp only [hqx4, VmState.setReg, and_self]
  rw [hmx2.2] at hBx3
  obtain ⟨fx5, stx5, hfx5, hsx5, hpcx5, ⟨hSPx5, hBx5, hInvx5, hFrx5⟩, hrunx5⟩ :=
    exec_vhn_pushLimbU32 (pc := ndStart + 77) (sp := sp) (limb := 3) (val := col.index)
      (bs := bs ++ Wire.encU8 (v7SourceCode col.source) ++ Wire.encU8 (if col.next then 1 else 0))
      (by decide) (by clear * - hcolLt; unfold Hop3ProdRam.maxWidth at hcolLt; omega)
      (by simp only [List.length_append, encU8_len_vl]; clear * - hLen; omega)
      (by clear * - hpcOrd; omega) hspLo hspHi hSubs hcT1u3 fx4 stx4 hpcx4
      ⟨hmx4.1, by rw [hmx4.2, hSPx3], by rw [hmx4.2, hFrx3 _ (by decide), hmx2.2, hFrx1 _ (by decide), hT6]; exact hc3,
        by rw [hmx4.2]; exact b2h_ord_mono_vl (c := 52) (by clear * - hBx1 hBx3; omega) hhOrd (by decide), by rw [hmx4.2]; exact hInvx3⟩ hrunx4
  obtain ⟨fx6, stx6, hfx6, hsx6, hpcx6, hqx6, hrunx6⟩ :=
    exec_jmp (pc := ndStart + 82) (target := ndStart + 88) (by clear * - hpcOrd; omega)
      (codeAt_head (codeAt_reidx (ndStart + 82) hcT1jmp (by omega))) fx5 stx5 hpcx5 trivial hrunx5
  rw [hmx4.2] at hBx5
  exact ⟨fx6, stx6, by clear * - hfx1 hfx2 hfx3 hfx4 hfx5 hfx6; omega,
    by clear * - hsx1 hsx2 hsx3 hsx4 hsx5 hsx6; omega, hpcx6,
    ⟨by simp only [hqx6, hSPx5], by simp only [hqx6]; clear * - hBx1 hBx3 hBx5; omega, by simp only [hqx6]; exact hInvx5,
     fun addr ha => by simp only [hqx6]; rw [hFrx5 addr ha, hmx4.2, hFrx3 addr ha, hmx2.2, hFrx1 addr ha]⟩, hrunx6⟩

/-- Helper: tags 6/7/8 (`add`/`sub`/`mul`) payload (`13` instrs, `ndStart + 41 .. +54`, jumps to `ndStart + 88`). -/
private theorem exec_vhn_tag678 {ndStart sp a b : Nat} {pcs : Hop3B2SubPcs}
    {cell : GoldilocksExt5} {bs : List UInt8}
    (hpcOrd : ndStart + 95 < Goldilocks.order)
    (hspLo : Ram.CALL_STACK_BASE ≤ sp) (hspHi : sp + 6 < Ram.CALL_STACK_BASE + 32)
    (ha : a < 2 ^ 32) (hb : b < 2 ^ 32)
    (hc1 : cell.c1 = Goldilocks.ofNat a) (hc2 : cell.c2 = Goldilocks.ofNat b)
    (hLen : bs.length + 8 < 2 ^ 32)
    (hSubs : Hop3B2SubsCode prog pcs)
    (hcTag678 : CodeAt prog (ndStart + 41)
      ([insLoadMem (Hop3ProdRam.t 6), insExt5GetLimb 1, insExt5FromR0, insStoreMem Ram.ARG0, insJal pcs.pushU32Pc] ++
       emitSetReg 1 0 ++
       [insLoadMem (Hop3ProdRam.t 6), insExt5GetLimb 2, insExt5FromR0, insStoreMem Ram.ARG0, insJal pcs.pushU32Pc, insJmp (ndStart + 88)])) :
    ExecLeadsP prog pubIo memSize tape (ndStart + 41) (ndStart + 88)
      (fun st =>
        st.r1 = Goldilocks.ofNat 0 ∧
        st.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        st.mem (Hop3ProdRam.t 6) = cell ∧
        8 * ((st.mem Ram.B2_NEXT_H).c0.toNat + 208) + 8 < Goldilocks.order ∧
        B2StreamInv tape st.mem 16 bs)
      (fun st0 st1 =>
        st1.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        (st1.mem Ram.B2_NEXT_H).c0.toNat ≤ (st0.mem Ram.B2_NEXT_H).c0.toNat + 208 ∧
        B2StreamInv tape st1.mem 16 (bs ++ Wire.encU32 a ++ Wire.encU32 b) ∧
        MemAgreeOn (fun addr => StdRam.APP_BASE ≤ addr) st0.mem st1.mem) := by
  intro fIn stIn hpcIn ⟨hr1, hSP, hT6, hhOrd, hInv⟩ hrunIn
  have hSR : (emitSetReg 1 0).length = 2 := emitSetReg_ne0_len (by decide)
  have ⟨t6a, hcT6b, lt6a⟩ := codeAt_peel_vl hcTag678 (by simp only [List.length_append, List.length_cons, List.length_nil, hSR]) (nx := 7) (ny := 6) rfl
  have ⟨hcT6a, hcT6sr, _⟩ := codeAt_peel_vl t6a lt6a (nx := 5) (ny := 2) hSR
  have ⟨hcT6u2, hcT6jmp⟩ := codeAt_split (show CodeAt prog (ndStart + 48)
    ([insLoadMem (Hop3ProdRam.t 6), insExt5GetLimb 2, insExt5FromR0, insStoreMem Ram.ARG0, insJal pcs.pushU32Pc] ++
     [insJmp (ndStart + 88)]) from hcT6b) (n := 5) (by rfl)
  obtain ⟨fx1, stx1, hfx1, hsx1, hpcx1, ⟨hSPx1, hBx1, hInvx1, hFrx1⟩, hrunx1⟩ :=
    exec_vhn_pushLimbU32 (pc := ndStart + 41) (sp := sp) (limb := 1) (val := a) (by decide) ha
      (by clear * - hLen; omega) (by clear * - hpcOrd; omega) hspLo hspHi hSubs hcT6a fIn stIn hpcIn
      ⟨hr1, hSP, by rw [hT6]; exact hc1, b2h_ord_mono_vl (c := 0) (by omega) hhOrd (by decide), hInv⟩ hrunIn
  obtain ⟨fx2, stx2, hfx2, hsx2, hpcx2, hqx2, hrunx2⟩ := exec_emitSetReg_ne0 (dst := 1) (val := 0) (by decide) (by decide) hcT6sr fx1 stx1 hpcx1 trivial hrunx1
  have hmx2 : stx2.r1 = Goldilocks.ofNat 0 ∧ stx2.mem = stx1.mem := by simp only [hqx2, VmState.setReg, and_self]
  obtain ⟨fx3, stx3, hfx3, hsx3, hpcx3, ⟨hSPx3, hBx3, hInvx3, hFrx3⟩, hrunx3⟩ :=
    exec_vhn_pushLimbU32 (pc := ndStart + 48) (sp := sp) (limb := 2) (val := b) (bs := bs ++ Wire.encU32 a) (by decide) hb
      (by simp only [List.length_append, encU32_len_vl]; clear * - hLen; omega)
      (by clear * - hpcOrd; omega) hspLo hspHi hSubs hcT6u2 fx2 stx2 hpcx2
      ⟨hmx2.1, by rw [hmx2.2, hSPx1], by rw [hmx2.2, hFrx1 _ (by decide), hT6]; exact hc2,
        by rw [hmx2.2]; exact b2h_ord_mono_vl (c := 104) hBx1 hhOrd (by decide), by rw [hmx2.2]; exact hInvx1⟩ hrunx2
  obtain ⟨fx4, stx4, hfx4, hsx4, hpcx4, hqx4, hrunx4⟩ :=
    exec_jmp (pc := ndStart + 53) (target := ndStart + 88) (by clear * - hpcOrd; omega)
      (codeAt_head (codeAt_reidx (ndStart + 53) hcT6jmp (by omega))) fx3 stx3 hpcx3 trivial hrunx3
  rw [hmx2.2] at hBx3
  exact ⟨fx4, stx4, by clear * - hfx1 hfx2 hfx3 hfx4; omega, by clear * - hsx1 hsx2 hsx3 hsx4; omega, hpcx4,
    ⟨by simp only [hqx4, hSPx3], by simp only [hqx4]; clear * - hBx1 hBx3; omega, by simp only [hqx4]; exact hInvx3,
     fun addr ha => by simp only [hqx4]; rw [hFrx3 addr ha, hmx2.2, hFrx1 addr ha]⟩, hrunx4⟩

/-- Helper: complete 10-way node payload dispatch (`ndStart + 24 .. ndStart + 88`). -/
private theorem exec_vhn_dispatch {ndStart sp : Nat} {pcs : Hop3B2SubPcs}
    {mem0 : Nat → GoldilocksExt5} {cell : GoldilocksExt5} {nd : Node Goldilocks} {deg : Nat} {bs : List UInt8}
    (hpcOrd : ndStart + 95 < Goldilocks.order)
    (hspLo : Ram.CALL_STACK_BASE ≤ sp) (hspHi : sp + 6 < Ram.CALL_STACK_BASE + 32)
    (hLen : bs.length + 9 < 2 ^ 32)
    (hNdCell : NodeCellOk mem0 cell nd deg)
    (hSubs : Hop3B2SubsCode prog pcs)
    (hcDisp : CodeAt prog (ndStart + 24)
      (emitSetReg 1 0 ++ [insLoadMem (Hop3ProdRam.t 7), insBeq 1 (ndStart + 54), insMovFromR0 2,
        insMoviNat 1, insBeq 2 (ndStart + 63), insMoviNat 2, insBeq 2 (ndStart + 83),
        insMoviNat 3, insBeq 2 (ndStart + 88), insMoviNat 4, insBeq 2 (ndStart + 88),
        insMoviNat 5, insBeq 2 (ndStart + 88), insMoviNat 9, insBeq 2 (ndStart + 83)]))
    (hcTag678 : CodeAt prog (ndStart + 41)
      ([insLoadMem (Hop3ProdRam.t 6), insExt5GetLimb 1, insExt5FromR0, insStoreMem Ram.ARG0, insJal pcs.pushU32Pc] ++
       emitSetReg 1 0 ++
       [insLoadMem (Hop3ProdRam.t 6), insExt5GetLimb 2, insExt5FromR0, insStoreMem Ram.ARG0, insJal pcs.pushU32Pc, insJmp (ndStart + 88)]))
    (hcTag0 : CodeAt prog (ndStart + 54)
      ([insLoadMem (Hop3ProdRam.t 6), insExt5GetLimb 1, insMovFromR0 1, insLoadMem Hop3ProdRam.constPool] ++
       emitSetReg 1 0 ++ [insStoreMem Ram.ARG0, insJal pcs.pushValPc, insJmp (ndStart + 88)]))
    (hcTag1 : CodeAt prog (ndStart + 63)
      ([insLoadMem (Hop3ProdRam.t 6), insExt5GetLimb 1, insExt5FromR0, insStoreMem Ram.ARG0, insJal pcs.pushBytePc] ++
       emitSetReg 1 0 ++
       [insLoadMem (Hop3ProdRam.t 6), insExt5GetLimb 2, insExt5FromR0, insStoreMem Ram.ARG0, insJal pcs.pushBytePc] ++
       emitSetReg 1 0 ++
       [insLoadMem (Hop3ProdRam.t 6), insExt5GetLimb 3, insExt5FromR0, insStoreMem Ram.ARG0, insJal pcs.pushU32Pc, insJmp (ndStart + 88)]))
    (hcTag29 : CodeAt prog (ndStart + 83)
      [insLoadMem (Hop3ProdRam.t 6), insExt5GetLimb 1, insExt5FromR0, insStoreMem Ram.ARG0, insJal pcs.pushU32Pc]) :
    ExecLeadsP prog pubIo memSize tape (ndStart + 24) (ndStart + 88)
      (fun st =>
        st.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        st.mem (Hop3ProdRam.t 6) = cell ∧
        st.mem (Hop3ProdRam.t 7) = GoldilocksExt5.embed (Goldilocks.ofNat (v7NodeTag nd)) ∧
        (∀ cidx < Hop3ProdRam.maxConsts, st.mem (Hop3ProdRam.constPool + cidx) = mem0 (Hop3ProdRam.constPool + cidx)) ∧
        8 * ((st.mem Ram.B2_NEXT_H).c0.toNat + 208) + 8 < Goldilocks.order ∧
        B2StreamInv tape st.mem 16 (bs ++ [UInt8.ofNat (v7NodeTag nd)]))
      (fun st0 st1 =>
        st1.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        (st1.mem Ram.B2_NEXT_H).c0.toNat ≤ (st0.mem Ram.B2_NEXT_H).c0.toNat + 208 ∧
        B2StreamInv tape st1.mem 16 (bs ++ v7NodeBytes nd) ∧
        MemAgreeOn (fun addr => StdRam.APP_BASE ≤ addr) st0.mem st1.mem) := by
  intro fIn stIn hpcIn ⟨hSP, hT6, hT7, hCpEq, hhOrd, hInv⟩ hrunIn
  have hSR : (emitSetReg 1 0).length = 2 := emitSetReg_ne0_len (by decide)
  have hTagLt : v7NodeTag nd < 10 := by cases nd <;> simp [v7NodeTag]
  obtain ⟨fd0, std0, hfd0, hsd0, hpcd0, hqd0, hrund0⟩ :=
    exec_emitSetReg_ne0 (dst := 1) (val := 0) (by decide) (by decide) (codeAt_append_left hcDisp) fIn stIn hpcIn trivial hrunIn
  have hcD15 := codeAt_reidx (ndStart + 26) (codeAt_append_right hcDisp) (by simp [hSR])
  obtain ⟨fd1, std1, hfd1, hsd1, hpcd1, ⟨_, hqd1⟩, hrund1⟩ := exec_loadMem (codeAt_head hcD15) fd0 std0 hpcd0 trivial hrund0
  obtain ⟨fd2, std2, hfd2, hsd2, hrund2, hbr0⟩ :=
    exec_beq_split (rs := 1) (target := ndStart + 54) (by decide) (by clear * - hpcOrd; omega) (codeAt_head (codeAt_tail hcD15)) hpcd1 hrund1
  have hmd1 : std1.r0 = Goldilocks.ofNat (v7NodeTag nd) ∧ std1.r1 = Goldilocks.ofNat 0 ∧ std1.mem = stIn.mem := by
    simp only [hqd1, hqd0, VmState.setReg, zadd_vl (a := Hop3ProdRam.t 7) (by decide), hT7, GoldilocksExt5.embed, and_self]
  have hcD13 := codeAt_tail (codeAt_tail hcD15)
  have hToDisp : v7NodeTag nd ≠ 0 →
      ∃ fd3 std3, fd3 < fd2 ∧ std1.step < std3.step ∧ std3.pc = ndStart + 29 ∧
        std3.r1 = Goldilocks.ofNat 0 ∧ std3.r2 = Goldilocks.ofNat (v7NodeTag nd) ∧
        std3.mem = stIn.mem ∧ runMicroVmFuel prog pubIo memSize tape fd3 std3 = some true := fun hTagNe0 => by
    rcases hbr0 with ⟨heq0, _⟩ | ⟨_, hstd2⟩
    · simp only [VmState.getReg, hmd1.1, hmd1.2.1] at heq0
      exact absurd (gl_ofNat_inj_of_lt (lt_ord_vl (by clear * - hTagLt; omega)) (lt_ord_vl (by decide)) heq0) hTagNe0
    · obtain ⟨fd3, std3, hfd3, hsd3, hpcd3, hqd3, hrund3⟩ := exec_movFromR0 2 (by decide) (codeAt_head hcD13) fd2 std2 (by rw [hstd2]) trivial hrund2
      exact ⟨fd3, std3, hfd3, by clear * - hsd2 hsd3; omega, hpcd3,
        by simp only [hqd3, hstd2, VmState.setReg, hmd1.2.1],
        by simp only [hqd3, hstd2, VmState.setReg, hmd1.1],
        by simp only [hqd3, hstd2, VmState.setReg, hmd1.2.2], hrund3⟩
  have ⟨hcChk1, hcRest1⟩ := codeAt_split (show CodeAt prog (ndStart + 29)
      ([insMoviNat 1, insBeq 2 (ndStart + 63)] ++ ([insMoviNat 2, insBeq 2 (ndStart + 83)] ++
        ([insMoviNat 3, insBeq 2 (ndStart + 88)] ++ ([insMoviNat 4, insBeq 2 (ndStart + 88)] ++
        ([insMoviNat 5, insBeq 2 (ndStart + 88)] ++ [insMoviNat 9, insBeq 2 (ndStart + 83)]))))) from codeAt_tail hcD13) (n := 2) (by rfl)
  have ⟨hcChk2, hcRest2⟩ := codeAt_split (codeAt_reidx (ndStart + 31) hcRest1 (by clear * -; omega)) (n := 2) (by rfl)
  have ⟨hcChk3, hcRest3⟩ := codeAt_split (codeAt_reidx (ndStart + 33) hcRest2 (by clear * -; omega)) (n := 2) (by rfl)
  have ⟨hcChk4, hcRest4⟩ := codeAt_split (codeAt_reidx (ndStart + 35) hcRest3 (by clear * -; omega)) (n := 2) (by rfl)
  have ⟨hcChk5, hcChk9⟩ := codeAt_split (codeAt_reidx (ndStart + 37) hcRest4 (by clear * -; omega)) (n := 2) (by rfl)
  have hcChk9' := codeAt_reidx (ndStart + 39) hcChk9 (by clear * -; omega)
  have hEnc1 : ∀ x, [UInt8.ofNat x] = Wire.encU8 x := fun _ => rfl
  cases nd with
  | const a =>
    rcases hNdCell.2.2 with ⟨_, cidx, hcidx, hc1, hcp⟩
    rcases hbr0 with ⟨_, hstd2⟩ | ⟨hne0, _⟩
    · have hm2 : std2.r1 = Goldilocks.ofNat 0 ∧ std2.mem = stIn.mem := by simp only [hstd2, hmd1.2.1, hmd1.2.2, and_self]
      obtain ⟨fx, stx, hfx, hsx, hpcx, ⟨hSPx, hBx, hInvx, hFrx⟩, hrunx⟩ :=
        exec_vhn_tag0 (a := a) (bs := bs ++ [UInt8.ofNat 0]) hpcOrd hspLo hspHi hcidx hc1
          (by simp only [List.length_append, List.length_cons, List.length_nil]; clear * - hLen; omega)
          hSubs hcTag0 fd2 std2 (by rw [hstd2]) ⟨hm2.1, by rw [hm2.2, hSP], by rw [hm2.2, hT6],
            by rw [hm2.2, hCpEq cidx hcidx, hcp], by rw [hm2.2]; exact hhOrd, by rw [hm2.2]; exact hInv⟩ hrund2
      rw [hm2.2] at hBx hFrx
      exact ⟨fx, stx, by clear * - hfd0 hfd1 hfd2 hfx; omega, by clear * - hsd0 hsd1 hsd2 hsx; omega, hpcx,
        ⟨hSPx, hBx, by simpa only [v7NodeBytes, v7NodeTag, ← hEnc1, List.append_assoc] using hInvx, hFrx⟩, hrunx⟩
    · simp only [VmState.getReg, hmd1.1, hmd1.2.1, v7NodeTag] at hne0; exact absurd rfl hne0
  | var col =>
    rcases hNdCell.2.2 with ⟨_, hc1, hc2, hc3, hcolLt⟩
    obtain ⟨fd3, std3, hfd3, hsd3, hpcd3, hr1_3, hr2_3, hm_3, hrund3⟩ := hToDisp (by simp [v7NodeTag])
    obtain ⟨ft, stt, hft, hst, hpct, ⟨hr1t, hmt⟩, hrunt⟩ :=
      exec_vhn_takeCheck (by clear * - hpcOrd; omega) (by simp [v7NodeTag]) hcChk1 fd3 std3 hpcd3 hr2_3 hrund3
    have hmt' : stt.r1 = Goldilocks.ofNat 0 ∧ stt.mem = stIn.mem := ⟨by rw [hr1t, hr1_3], by rw [hmt, hm_3]⟩
    obtain ⟨fx, stx, hfx, hsx, hpcx, ⟨hSPx, hBx, hInvx, hFrx⟩, hrunx⟩ :=
      exec_vhn_tag1 (bs := bs ++ [UInt8.ofNat 1]) hpcOrd hspLo hspHi hc1 hc2 hc3 hcolLt
        (by simp only [List.length_append, List.length_cons, List.length_nil]; clear * - hLen; omega)
        hSubs hcTag1 ft stt hpct ⟨hmt'.1, by rw [hmt'.2, hSP], by rw [hmt'.2, hT6],
          by rw [hmt'.2]; exact b2h_ord_mono_vl (c := 0) (by omega) hhOrd (by decide), by rw [hmt'.2]; exact hInv⟩ hrunt
    rw [hmt'.2] at hBx hFrx
    exact ⟨fx, stx, by clear * - hfd0 hfd1 hfd2 hfd3 hft hfx; omega, by clear * - hsd0 hsd1 hsd3 hst hsx; omega, hpcx,
      ⟨hSPx, by clear * - hBx; omega, by simpa only [v7NodeBytes, v7NodeTag, ← hEnc1, List.append_assoc] using hInvx, hFrx⟩, hrunx⟩
  | pub idx =>
    rcases hNdCell.2.2 with ⟨_, hc1, hidxLt⟩
    obtain ⟨fd3, std3, hfd3, hsd3, hpcd3, hr1_3, hr2_3, hm_3, hrund3⟩ := hToDisp (by simp [v7NodeTag])
    obtain ⟨fs1, sts1, hfs1, hss1, hpcs1, ⟨hr1s1, hr2s1, hms1⟩, hruns1⟩ :=
      exec_vhn_skipCheck (by clear * - hpcOrd; omega) (by simp [v7NodeTag]) hTagLt (by decide) hcChk1 fd3 std3 hpcd3 hr2_3 hrund3
    obtain ⟨ft, stt, hft, hst, hpct, ⟨hr1t, hmt⟩, hrunt⟩ :=
      exec_vhn_takeCheck (by clear * - hpcOrd; omega) rfl hcChk2 fs1 sts1 hpcs1 (by dsimp only; rw [hr2s1, hr2_3]; rfl) hruns1
    have hmt' : stt.r1 = Goldilocks.ofNat 0 ∧ stt.mem = stIn.mem := ⟨by rw [hr1t, hr1s1, hr1_3], by rw [hmt, hms1, hm_3]⟩
    obtain ⟨fx, stx, hfx, hsx, hpcx, ⟨hSPx, hBx, hInvx, hFrx⟩, hrunx⟩ :=
      exec_vhn_pushLimbU32 (pc := ndStart + 83) (sp := sp) (limb := 1) (val := idx) (bs := bs ++ [UInt8.ofNat 2])
        (by decide) (by clear * - hidxLt; omega)
        (by simp only [List.length_append, List.length_cons, List.length_nil]; clear * - hLen; omega)
        (by clear * - hpcOrd; omega) hspLo hspHi hSubs hcTag29 ft stt hpct
        ⟨hmt'.1, by rw [hmt'.2, hSP], by rw [hmt'.2, hT6]; exact hc1,
          by rw [hmt'.2]; exact b2h_ord_mono_vl (c := 0) (by omega) hhOrd (by decide), by rw [hmt'.2]; exact hInv⟩ hrunt
    rw [hmt'.2] at hBx hFrx
    exact ⟨fx, stx, by clear * - hfd0 hfd1 hfd2 hfd3 hfs1 hft hfx; omega, by clear * - hsd0 hsd1 hsd3 hss1 hst hsx; omega, hpcx,
      ⟨hSPx, by clear * - hBx; omega, by simpa only [v7NodeBytes, v7NodeTag, ← hEnc1, List.append_assoc] using hInvx, hFrx⟩, hrunx⟩
  | isFirstRow =>
    obtain ⟨fd3, std3, hfd3, hsd3, hpcd3, _, hr2_3, hm_3, hrund3⟩ := hToDisp (by simp [v7NodeTag])
    obtain ⟨fs1, sts1, hfs1, hss1, hpcs1, ⟨_, hr2s1, hms1⟩, hruns1⟩ :=
      exec_vhn_skipCheck (by clear * - hpcOrd; omega) (by simp [v7NodeTag]) hTagLt (by decide) hcChk1 fd3 std3 hpcd3 hr2_3 hrund3
    obtain ⟨fs2, sts2, hfs2, hss2, hpcs2, ⟨_, hr2s2, hms2⟩, hruns2⟩ :=
      exec_vhn_skipCheck (by clear * - hpcOrd; omega) (by simp [v7NodeTag]) hTagLt (by decide) hcChk2 fs1 sts1 hpcs1 (by dsimp only; rw [hr2s1, hr2_3]) hruns1
    obtain ⟨ft, stt, hft, hst, hpct, ⟨_, hmt⟩, hrunt⟩ :=
      exec_vhn_takeCheck (by clear * - hpcOrd; omega) rfl hcChk3 fs2 sts2 hpcs2 (by dsimp only; rw [hr2s2, hr2s1, hr2_3]; rfl) hruns2
    have hmt' : stt.mem = stIn.mem := by rw [hmt, hms2, hms1, hm_3]
    exact ⟨ft, stt, by clear * - hfd0 hfd1 hfd2 hfd3 hfs1 hfs2 hft; omega, by clear * - hsd0 hsd1 hsd3 hss1 hss2 hst; omega, hpct,
      ⟨by rw [hmt', hSP], by rw [hmt']; omega, by rw [hmt']; simpa only [v7NodeBytes, v7NodeTag, ← hEnc1] using hInv,
       fun addr _ => by rw [hmt']⟩, hrunt⟩
  | isLastRow =>
    obtain ⟨fd3, std3, hfd3, hsd3, hpcd3, _, hr2_3, hm_3, hrund3⟩ := hToDisp (by simp [v7NodeTag])
    obtain ⟨fs1, sts1, hfs1, hss1, hpcs1, ⟨_, hr2s1, hms1⟩, hruns1⟩ :=
      exec_vhn_skipCheck (by clear * - hpcOrd; omega) (by simp [v7NodeTag]) hTagLt (by decide) hcChk1 fd3 std3 hpcd3 hr2_3 hrund3
    obtain ⟨fs2, sts2, hfs2, hss2, hpcs2, ⟨_, hr2s2, hms2⟩, hruns2⟩ :=
      exec_vhn_skipCheck (by clear * - hpcOrd; omega) (by simp [v7NodeTag]) hTagLt (by decide) hcChk2 fs1 sts1 hpcs1 (by dsimp only; rw [hr2s1, hr2_3]) hruns1
    obtain ⟨fs3, sts3, hfs3, hss3, hpcs3, ⟨_, hr2s3, hms3⟩, hruns3⟩ :=
      exec_vhn_skipCheck (by clear * - hpcOrd; omega) (by simp [v7NodeTag]) hTagLt (by decide) hcChk3 fs2 sts2 hpcs2 (by dsimp only; rw [hr2s2, hr2s1, hr2_3]) hruns2
    obtain ⟨ft, stt, hft, hst, hpct, ⟨_, hmt⟩, hrunt⟩ :=
      exec_vhn_takeCheck (by clear * - hpcOrd; omega) rfl hcChk4 fs3 sts3 hpcs3 (by dsimp only; rw [hr2s3, hr2s2, hr2s1, hr2_3]; rfl) hruns3
    have hmt' : stt.mem = stIn.mem := by rw [hmt, hms3, hms2, hms1, hm_3]
    exact ⟨ft, stt, by clear * - hfd0 hfd1 hfd2 hfd3 hfs1 hfs2 hfs3 hft; omega, by clear * - hsd0 hsd1 hsd3 hss1 hss2 hss3 hst; omega, hpct,
      ⟨by rw [hmt', hSP], by rw [hmt']; omega, by rw [hmt']; simpa only [v7NodeBytes, v7NodeTag, ← hEnc1] using hInv,
       fun addr _ => by rw [hmt']⟩, hrunt⟩
  | isTransition =>
    obtain ⟨fd3, std3, hfd3, hsd3, hpcd3, _, hr2_3, hm_3, hrund3⟩ := hToDisp (by simp [v7NodeTag])
    obtain ⟨fs1, sts1, hfs1, hss1, hpcs1, ⟨_, hr2s1, hms1⟩, hruns1⟩ :=
      exec_vhn_skipCheck (by clear * - hpcOrd; omega) (by simp [v7NodeTag]) hTagLt (by decide) hcChk1 fd3 std3 hpcd3 hr2_3 hrund3
    obtain ⟨fs2, sts2, hfs2, hss2, hpcs2, ⟨_, hr2s2, hms2⟩, hruns2⟩ :=
      exec_vhn_skipCheck (by clear * - hpcOrd; omega) (by simp [v7NodeTag]) hTagLt (by decide) hcChk2 fs1 sts1 hpcs1 (by dsimp only; rw [hr2s1, hr2_3]) hruns1
    obtain ⟨fs3, sts3, hfs3, hss3, hpcs3, ⟨_, hr2s3, hms3⟩, hruns3⟩ :=
      exec_vhn_skipCheck (by clear * - hpcOrd; omega) (by simp [v7NodeTag]) hTagLt (by decide) hcChk3 fs2 sts2 hpcs2 (by dsimp only; rw [hr2s2, hr2s1, hr2_3]) hruns2
    obtain ⟨fs4, sts4, hfs4, hss4, hpcs4, ⟨_, hr2s4, hms4⟩, hruns4⟩ :=
      exec_vhn_skipCheck (by clear * - hpcOrd; omega) (by simp [v7NodeTag]) hTagLt (by decide) hcChk4 fs3 sts3 hpcs3 (by dsimp only; rw [hr2s3, hr2s2, hr2s1, hr2_3]) hruns3
    obtain ⟨ft, stt, hft, hst, hpct, ⟨_, hmt⟩, hrunt⟩ :=
      exec_vhn_takeCheck (by clear * - hpcOrd; omega) rfl hcChk5 fs4 sts4 hpcs4 (by dsimp only; rw [hr2s4, hr2s3, hr2s2, hr2s1, hr2_3]; rfl) hruns4
    have hmt' : stt.mem = stIn.mem := by rw [hmt, hms4, hms3, hms2, hms1, hm_3]
    exact ⟨ft, stt, by clear * - hfd0 hfd1 hfd2 hfd3 hfs1 hfs2 hfs3 hfs4 hft; omega, by clear * - hsd0 hsd1 hsd3 hss1 hss2 hss3 hss4 hst; omega, hpct,
      ⟨by rw [hmt', hSP], by rw [hmt']; omega, by rw [hmt']; simpa only [v7NodeBytes, v7NodeTag, ← hEnc1] using hInv,
       fun addr _ => by rw [hmt']⟩, hrunt⟩
  | neg a =>
    rcases hNdCell.2.2 with ⟨_, hc1, haLt⟩
    obtain ⟨fd3, std3, hfd3, hsd3, hpcd3, hr1_3, hr2_3, hm_3, hrund3⟩ := hToDisp (by simp [v7NodeTag])
    obtain ⟨fs1, sts1, hfs1, hss1, hpcs1, ⟨hr1s1, hr2s1, hms1⟩, hruns1⟩ :=
      exec_vhn_skipCheck (by clear * - hpcOrd; omega) (by simp [v7NodeTag]) hTagLt (by decide) hcChk1 fd3 std3 hpcd3 hr2_3 hrund3
    obtain ⟨fs2, sts2, hfs2, hss2, hpcs2, ⟨hr1s2, hr2s2, hms2⟩, hruns2⟩ :=
      exec_vhn_skipCheck (by clear * - hpcOrd; omega) (by simp [v7NodeTag]) hTagLt (by decide) hcChk2 fs1 sts1 hpcs1 (by dsimp only; rw [hr2s1, hr2_3]) hruns1
    obtain ⟨fs3, sts3, hfs3, hss3, hpcs3, ⟨hr1s3, hr2s3, hms3⟩, hruns3⟩ :=
      exec_vhn_skipCheck (by clear * - hpcOrd; omega) (by simp [v7NodeTag]) hTagLt (by decide) hcChk3 fs2 sts2 hpcs2 (by dsimp only; rw [hr2s2, hr2s1, hr2_3]) hruns2
    obtain ⟨fs4, sts4, hfs4, hss4, hpcs4, ⟨hr1s4, hr2s4, hms4⟩, hruns4⟩ :=
      exec_vhn_skipCheck (by clear * - hpcOrd; omega) (by simp [v7NodeTag]) hTagLt (by decide) hcChk4 fs3 sts3 hpcs3 (by dsimp only; rw [hr2s3, hr2s2, hr2s1, hr2_3]) hruns3
    obtain ⟨fs5, sts5, hfs5, hss5, hpcs5, ⟨hr1s5, hr2s5, hms5⟩, hruns5⟩ :=
      exec_vhn_skipCheck (by clear * - hpcOrd; omega) (by simp [v7NodeTag]) hTagLt (by decide) hcChk5 fs4 sts4 hpcs4 (by dsimp only; rw [hr2s4, hr2s3, hr2s2, hr2s1, hr2_3]) hruns4
    obtain ⟨ft, stt, hft, hst, hpct, ⟨hr1t, hmt⟩, hrunt⟩ :=
      exec_vhn_takeCheck (by clear * - hpcOrd; omega) rfl hcChk9' fs5 sts5 hpcs5 (by dsimp only; rw [hr2s5, hr2s4, hr2s3, hr2s2, hr2s1, hr2_3]; rfl) hruns5
    have hmt' : stt.r1 = Goldilocks.ofNat 0 ∧ stt.mem = stIn.mem :=
      ⟨by rw [hr1t, hr1s5, hr1s4, hr1s3, hr1s2, hr1s1, hr1_3], by rw [hmt, hms5, hms4, hms3, hms2, hms1, hm_3]⟩
    obtain ⟨fx, stx, hfx, hsx, hpcx, ⟨hSPx, hBx, hInvx, hFrx⟩, hrunx⟩ :=
      exec_vhn_pushLimbU32 (pc := ndStart + 83) (sp := sp) (limb := 1) (val := a) (bs := bs ++ [UInt8.ofNat 9]) (by decide)
        (by clear * - haLt; unfold Hop3ProdRam.maxNodes at haLt; omega)
        (by simp only [List.length_append, List.length_cons, List.length_nil]; clear * - hLen; omega)
        (by clear * - hpcOrd; omega) hspLo hspHi hSubs hcTag29 ft stt hpct
        ⟨hmt'.1, by rw [hmt'.2, hSP], by rw [hmt'.2, hT6]; exact hc1,
          by rw [hmt'.2]; exact b2h_ord_mono_vl (c := 0) (by omega) hhOrd (by decide), by rw [hmt'.2]; exact hInv⟩ hrunt
    rw [hmt'.2] at hBx hFrx
    exact ⟨fx, stx, by clear * - hfd0 hfd1 hfd2 hfd3 hfs1 hfs2 hfs3 hfs4 hfs5 hft hfx; omega,
      by clear * - hsd0 hsd1 hsd3 hss1 hss2 hss3 hss4 hss5 hst hsx; omega, hpcx,
      ⟨hSPx, by clear * - hBx; omega, by simpa only [v7NodeBytes, v7NodeTag, ← hEnc1, List.append_assoc] using hInvx, hFrx⟩, hrunx⟩
  | add a b | sub a b | mul a b =>
    rcases hNdCell.2.2 with ⟨_, hc1, hc2, haLt, hbLt⟩
    obtain ⟨fd3, std3, hfd3, hsd3, hpcd3, hr1_3, hr2_3, hm_3, hrund3⟩ := hToDisp (by simp [v7NodeTag])
    obtain ⟨fs1, sts1, hfs1, hss1, hpcs1, ⟨hr1s1, hr2s1, hms1⟩, hruns1⟩ :=
      exec_vhn_skipCheck (by clear * - hpcOrd; omega) (by simp [v7NodeTag]) hTagLt (by decide) hcChk1 fd3 std3 hpcd3 hr2_3 hrund3
    obtain ⟨fs2, sts2, hfs2, hss2, hpcs2, ⟨hr1s2, hr2s2, hms2⟩, hruns2⟩ :=
      exec_vhn_skipCheck (by clear * - hpcOrd; omega) (by simp [v7NodeTag]) hTagLt (by decide) hcChk2 fs1 sts1 hpcs1 (by dsimp only; rw [hr2s1, hr2_3]) hruns1
    obtain ⟨fs3, sts3, hfs3, hss3, hpcs3, ⟨hr1s3, hr2s3, hms3⟩, hruns3⟩ :=
      exec_vhn_skipCheck (by clear * - hpcOrd; omega) (by simp [v7NodeTag]) hTagLt (by decide) hcChk3 fs2 sts2 hpcs2 (by dsimp only; rw [hr2s2, hr2s1, hr2_3]) hruns2
    obtain ⟨fs4, sts4, hfs4, hss4, hpcs4, ⟨hr1s4, hr2s4, hms4⟩, hruns4⟩ :=
      exec_vhn_skipCheck (by clear * - hpcOrd; omega) (by simp [v7NodeTag]) hTagLt (by decide) hcChk4 fs3 sts3 hpcs3 (by dsimp only; rw [hr2s3, hr2s2, hr2s1, hr2_3]) hruns3
    obtain ⟨fs5, sts5, hfs5, hss5, hpcs5, ⟨hr1s5, hr2s5, hms5⟩, hruns5⟩ :=
      exec_vhn_skipCheck (by clear * - hpcOrd; omega) (by simp [v7NodeTag]) hTagLt (by decide) hcChk5 fs4 sts4 hpcs4 (by dsimp only; rw [hr2s4, hr2s3, hr2s2, hr2s1, hr2_3]) hruns4
    obtain ⟨fs6, sts6, hfs6, hss6, hpcs6, ⟨hr1s6, _, hms6⟩, hruns6⟩ :=
      exec_vhn_skipCheck (by clear * - hpcOrd; omega) (by simp [v7NodeTag]) hTagLt (by decide) hcChk9' fs5 sts5 hpcs5 (by dsimp only; rw [hr2s5, hr2s4, hr2s3, hr2s2, hr2s1, hr2_3]) hruns5
    have hms6' : sts6.r1 = Goldilocks.ofNat 0 ∧ sts6.mem = stIn.mem :=
      ⟨by rw [hr1s6, hr1s5, hr1s4, hr1s3, hr1s2, hr1s1, hr1_3], by rw [hms6, hms5, hms4, hms3, hms2, hms1, hm_3]⟩
    have hLen1 : ∀ b, (bs ++ [b]).length + 8 < 2 ^ 32 := fun _ => by
      simp only [List.length_append, List.length_cons, List.length_nil]; clear * - hLen; omega
    obtain ⟨fx, stx, hfx, hsx, hpcx, ⟨hSPx, hBx, hInvx, hFrx⟩, hrunx⟩ :=
      exec_vhn_tag678 hpcOrd hspLo hspHi
        (by clear * - haLt; unfold Hop3ProdRam.maxNodes at haLt; omega)
        (by clear * - hbLt; unfold Hop3ProdRam.maxNodes at hbLt; omega)
        hc1 hc2 (hLen1 _)
        hSubs hcTag678 fs6 sts6 hpcs6 ⟨hms6'.1, by rw [hms6'.2, hSP], by rw [hms6'.2, hT6],
          by rw [hms6'.2]; exact hhOrd, by rw [hms6'.2]; exact hInv⟩ hruns6
    rw [hms6'.2] at hBx hFrx
    exact ⟨fx, stx, by clear * - hfd0 hfd1 hfd2 hfd3 hfs1 hfs2 hfs3 hfs4 hfs5 hfs6 hfx; omega,
      by clear * - hsd0 hsd1 hsd3 hss1 hss2 hss3 hss4 hss5 hss6 hsx; omega, hpcx,
      ⟨hSPx, hBx, by simpa only [v7NodeBytes, v7NodeTag, ← hEnc1, List.append_assoc] using hInvx, hFrx⟩, hrunx⟩

/-- Certified `emitP1VhNodes` (`95` instrs, `ndStart .. ndStart + 95`): streams
`c.graph.nodes.toList.flatMap v7NodeBytes` assuming `t[3] = nodes.size` and `t[4] = nodeOff`. -/
theorem exec_emitP1VhNodes {ndStart sp ci : Nat} {pcs : Hop3B2SubPcs}
    {fri : FriParams} {c : Circuit Goldilocks} {prepIdxOpt : Option Nat}
    {lkpPref userMax : Nat} {bs : List UInt8}
    (hpcOrd : ndStart + 95 < Goldilocks.order)
    (hspLo : Ram.CALL_STACK_BASE ≤ sp) (hspHi : sp + 6 < Ram.CALL_STACK_BASE + 32)
    (hLen : bs.length + 9 * c.graph.nodes.size < 2 ^ 32)
    (hSubs : Hop3B2SubsCode prog pcs)
    (hcode : CodeAt prog ndStart (emitP1VhNodes ndStart pcs)) :
    ExecLeadsP prog pubIo memSize tape ndStart (ndStart + 95)
      (fun st =>
        st.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        st.mem (Hop3ProdRam.t 3) = GoldilocksExt5.embed (Goldilocks.ofNat c.graph.nodes.size) ∧
        (∃ hC : Hop3CircuitRamInv st.mem fri ci c prepIdxOpt lkpPref userMax,
          st.mem (Hop3ProdRam.t 4) = GoldilocksExt5.embed (Goldilocks.ofNat hC.nodeOff)) ∧
        8 * ((st.mem Ram.B2_NEXT_H).c0.toNat + 240 * c.graph.nodes.size) + 8 < Goldilocks.order ∧
        B2StreamInv tape st.mem 16 bs)
      (fun st0 st1 =>
        st1.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        (st1.mem Ram.B2_NEXT_H).c0.toNat ≤ (st0.mem Ram.B2_NEXT_H).c0.toNat + 240 * c.graph.nodes.size ∧
        B2StreamInv tape st1.mem 16 (bs ++ c.graph.nodes.toList.flatMap v7NodeBytes) ∧
        MemAgreeOn (fun a => StdRam.APP_BASE ≤ a ∧ a ≠ Hop3ProdRam.t 5 ∧ a ≠ Hop3ProdRam.t 6 ∧ a ≠ Hop3ProdRam.t 7) st0.mem st1.mem) := by
  intro fuel st0 hpc ⟨hSP, hT3, ⟨hC, hT4⟩, hhOrd, hInv⟩ hrun0
  have hlen := emitP1VhNodes_length ndStart pcs
  unfold emitP1VhNodes at hcode hlen; dsimp only at hcode hlen
  have hSR : (emitSetReg 1 0).length = 2 := emitSetReg_ne0_len (by decide)
  have ⟨p7, hcNxt, l7⟩ := codeAt_peel_vl hcode hlen (nx := 88) (ny := 7) (by simp only [List.length_append, List.length_cons, List.length_nil, hSR])
  have ⟨p6, hcTag29, l6⟩ := codeAt_peel_vl p7 l7 (nx := 83) (ny := 5) rfl
  have ⟨p5, hcTag1, l5⟩ := codeAt_peel_vl p6 l6 (nx := 63) (ny := 20) (by simp only [List.length_append, List.length_cons, List.length_nil, hSR])
  have ⟨p4, hcTag0, l4⟩ := codeAt_peel_vl p5 l5 (nx := 54) (ny := 9) (by simp only [List.length_append, List.length_cons, List.length_nil, hSR])
  have ⟨p3, hcTag678, l3⟩ := codeAt_peel_vl p4 l4 (nx := 41) (ny := 13) (by simp only [List.length_append, List.length_cons, List.length_nil, hSR])
  have ⟨p2, hcDisp, l2⟩ := codeAt_peel_vl p3 l3 (nx := 24) (ny := 17) (by simp only [List.length_append, List.length_cons, List.length_nil, hSR])
  have ⟨p1, hcPushTag, l1⟩ := codeAt_peel_vl p2 l2 (nx := 16) (ny := 8) (by simp only [List.length_append, List.length_cons, List.length_nil, hSR])
  have ⟨hcInit, hcLoadNd, _⟩ := codeAt_peel_vl p1 l1 (nx := 5) (ny := 11) (by simp only [List.length_append, List.length_cons, List.length_nil, hSR])
  clear hcode hlen p7 l7 p6 l6 p5 l5 p4 l4 p3 l3 p2 l2 p1 l1
  have hnb : hC.nodeOff + c.graph.nodes.size ≤ Hop3ProdRam.maxNodes := hC.nodeOff_bound
  have hNOrd : c.graph.nodes.size < Goldilocks.order := lt_ord_vl (by clear * - hnb; dsimp only [Hop3ProdRam.maxNodes] at hnb; omega)
  -- Init `t[5] = 0`:
  obtain ⟨fi0, sti0, hfi0, hsi0, hpci0, hqi0, hruni0⟩ :=
    exec_emitSetReg_ne0 (dst := 1) (val := 0) (by decide) (by decide) (codeAt_append_left hcInit) fuel st0 hpc trivial hrun0
  have hcInit3 := codeAt_reidx (ndStart + 2) (codeAt_append_right hcInit) (by simp [hSR])
  obtain ⟨fi1, sti1, hfi1, hsi1, hpci1, hqi1, hruni1⟩ := exec_moviNat 0 (codeAt_head hcInit3) fi0 sti0 hpci0 trivial hruni0
  obtain ⟨fi2, sti2, hfi2, hsi2, hpci2, hqi2, hruni2⟩ := exec_ext5FromR0 (codeAt_head (codeAt_tail hcInit3)) fi1 sti1 hpci1 trivial hruni1
  obtain ⟨fi3, sti3, hfi3, hsi3, hpci3, ⟨_, hqi3⟩, hruni3⟩ := exec_storeMem (codeAt_head (codeAt_tail (codeAt_tail hcInit3))) fi2 sti2 hpci2 trivial hruni2
  have hmi3 : sti3.mem = memWrite st0.mem (Hop3ProdRam.t 5) (GoldilocksExt5.embed (Goldilocks.ofNat 0)) := by
    simp only [hqi3, hqi2, hqi1, hqi0, VmState.setReg, zadd_vl (a := Hop3ProdRam.t 5) (by decide)]
  -- Prefix bytes helper:
  let ndPref : Nat → List UInt8 := fun k => (c.graph.nodes.toList.take k).flatMap v7NodeBytes
  have hndPrefLen : ∀ k, (ndPref k).length ≤ 9 * k := fun k => by
    have h1 : ∀ l : List (Node Goldilocks), (l.flatMap v7NodeBytes).length ≤ 9 * l.length := fun l => by
      induction l with
      | nil => simp
      | cons a t ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons]
        have ha := v7NodeBytes_length_le a; omega
    have h2 := h1 (c.graph.nodes.toList.take k)
    have h3 : (c.graph.nodes.toList.take k).length ≤ k := List.length_take_le k _
    exact Nat.le_trans h2 (Nat.mul_le_mul_left 9 h3)
  let NInv : VmState → Prop := fun st =>
    ∃ k : Nat, k ≤ c.graph.nodes.size ∧
      st.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
      st.mem (Hop3ProdRam.t 3) = GoldilocksExt5.embed (Goldilocks.ofNat c.graph.nodes.size) ∧
      st.mem (Hop3ProdRam.t 4) = GoldilocksExt5.embed (Goldilocks.ofNat hC.nodeOff) ∧
      st.mem (Hop3ProdRam.t 5) = GoldilocksExt5.embed (Goldilocks.ofNat k) ∧
      (st.mem Ram.B2_NEXT_H).c0.toNat ≤ (st0.mem Ram.B2_NEXT_H).c0.toNat + 240 * k ∧
      B2StreamInv tape st.mem 16 (bs ++ ndPref k) ∧
      MemAgreeOn (fun a => StdRam.APP_BASE ≤ a ∧ a ≠ Hop3ProdRam.t 5 ∧ a ≠ Hop3ProdRam.t 6 ∧ a ≠ Hop3ProdRam.t 7) st0.mem st.mem
  let NDone : VmState → Prop := fun st =>
    st.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
    (st.mem Ram.B2_NEXT_H).c0.toNat ≤ (st0.mem Ram.B2_NEXT_H).c0.toNat + 240 * c.graph.nodes.size ∧
    B2StreamInv tape st.mem 16 (bs ++ ndPref c.graph.nodes.size) ∧
    MemAgreeOn (fun a => StdRam.APP_BASE ≤ a ∧ a ≠ Hop3ProdRam.t 5 ∧ a ≠ Hop3ProdRam.t 6 ∧ a ≠ Hop3ProdRam.t 7) st0.mem st.mem
  have hNStep : ∀ (f : Nat) (st : VmState),
      st.pc = ndStart + 5 → NInv st →
      runMicroVmFuel prog pubIo memSize tape f st = some true →
      (∃ f' st', f' ≤ f ∧ st.step ≤ st'.step ∧ st'.pc = ndStart + 95 ∧ NDone st' ∧
        runMicroVmFuel prog pubIo memSize tape f' st' = some true) ∨
      (∃ f' st', f' < f ∧ st.step < st'.step ∧ st'.pc = ndStart + 5 ∧ NInv st' ∧
        (∀ stEnd, NDone stEnd → NDone stEnd) ∧
        runMicroVmFuel prog pubIo memSize tape f' st' = some true) := by
    intro f st hpcN ⟨k, hkLe, hSPN, hT3N, hT4N, hT5N, hBN, hInvN, hFrN⟩ hrunN
    obtain ⟨fa0, sta0, hfa0, hsa0, hpca0, hqa0, hruna0⟩ :=
      exec_emitSetReg_ne0 (dst := 1) (val := 0) (by decide) (by decide) (codeAt_append_left hcLoadNd) f st hpcN trivial hrunN
    have hcLd9 := codeAt_reidx (ndStart + 7) (codeAt_append_right hcLoadNd) (by simp [hSR])
    obtain ⟨fa1, sta1, hfa1, hsa1, hpca1, ⟨_, hqa1⟩, hruna1⟩ := exec_loadMem (codeAt_head hcLd9) fa0 sta0 hpca0 trivial hruna0
    obtain ⟨fa2, sta2, hfa2, hsa2, hpca2, hqa2, hruna2⟩ := exec_movFromR0 2 (by decide) (codeAt_head (codeAt_tail hcLd9)) fa1 sta1 hpca1 trivial hruna1
    obtain ⟨fa3, sta3, hfa3, hsa3, hpca3, ⟨_, hqa3⟩, hruna3⟩ := exec_loadMem (codeAt_head (codeAt_tail (codeAt_tail hcLd9))) fa2 sta2 hpca2 trivial hruna2
    obtain ⟨fa4, sta4, hfa4, hsa4, hruna4, hbrN⟩ :=
      exec_beq_split (rs := 2) (target := ndStart + 95) (by decide) hpcOrd (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hcLd9)))) hpca3 hruna3
    have hma3 : sta3.r0 = Goldilocks.ofNat k ∧ sta3.r1 = Goldilocks.ofNat 0 ∧
        sta3.r2 = Goldilocks.ofNat c.graph.nodes.size ∧ sta3.mem = st.mem := by
      simp only [hqa3, hqa2, hqa1, hqa0, VmState.setReg,
        zadd_vl (a := Hop3ProdRam.t 3) (by decide), zadd_vl (a := Hop3ProdRam.t 5) (by decide),
        hT3N, hT5N, GoldilocksExt5.embed, and_self]
    rcases hbrN with ⟨heq, hsta4⟩ | ⟨hne, hsta4⟩
    · simp only [VmState.getReg, hma3.1, hma3.2.2.1] at heq
      have hkEq : k = c.graph.nodes.size := gl_ofNat_inj_of_lt (lt_ord_vl (by clear * - hkLe hnb; unfold Hop3ProdRam.maxNodes at hnb; omega)) hNOrd heq
      subst hkEq
      have hm4 : sta4.mem = st.mem := by rw [hsta4, hma3.2.2.2]
      exact Or.inl ⟨fa4, sta4, by clear * - hfa0 hfa1 hfa2 hfa3 hfa4; omega, by clear * - hsa0 hsa1 hsa2 hsa3 hsa4; omega, by rw [hsta4],
        ⟨by rw [hm4, hSPN], by rw [hm4]; exact hBN, by rw [hm4]; exact hInvN, fun a ha => by rw [hm4, hFrN a ha]⟩, hruna4⟩
    · simp only [VmState.getReg, hma3.1, hma3.2.2.1] at hne
      have hkLt : k < c.graph.nodes.size := by
        by_contra hge; have hEq : k = c.graph.nodes.size := by clear * - hkLe hge; omega
        exact hne (by rw [hEq])
      set nd := c.graph.nodes[k]'hkLt
      obtain ⟨deg, hNdCell0⟩ := hC.nodes_ok k hkLt
      set cell := st0.mem (Hop3ProdRam.nodeMeta + hC.nodeOff + k)
      have hNdCell : NodeCellOk st0.mem cell nd deg := hNdCell0
      have hCellEq : st.mem (Hop3ProdRam.nodeMeta + hC.nodeOff + k) = cell :=
        hFrN _ ⟨by unfold Hop3ProdRam.nodeMeta StdRam.APP_BASE; omega, by unfold Hop3ProdRam.nodeMeta Hop3ProdRam.t Hop3ProdRam.tBase; omega,
                by unfold Hop3ProdRam.nodeMeta Hop3ProdRam.t Hop3ProdRam.tBase; omega, by unfold Hop3ProdRam.nodeMeta Hop3ProdRam.t Hop3ProdRam.tBase; omega⟩
      have hcLd5 := codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hcLd9)))
      obtain ⟨fa5, sta5, hfa5, hsa5, hpca5, hqa5, hruna5⟩ := exec_movFromR0 2 (by decide) (codeAt_head hcLd5) fa4 sta4 (by rw [hsta4]) trivial hruna4
      obtain ⟨fa6, sta6, hfa6, hsa6, hpca6, ⟨_, hqa6⟩, hruna6⟩ := exec_loadMem (codeAt_head (codeAt_tail hcLd5)) fa5 sta5 hpca5 trivial hruna5
      obtain ⟨fa7, sta7, hfa7, hsa7, hpca7, hqa7, hruna7⟩ := exec_addR 2 (by decide) (codeAt_head (codeAt_tail (codeAt_tail hcLd5))) fa6 sta6 hpca6 trivial hruna6
      obtain ⟨fa8, sta8, hfa8, hsa8, hpca8, hqa8, hruna8⟩ := exec_movFromR0 1 (by decide) (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hcLd5)))) fa7 sta7 hpca7 trivial hruna7
      obtain ⟨fa9, sta9, hfa9, hsa9, hpca9, ⟨_, hqa9⟩, hruna9⟩ := exec_loadMem (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hcLd5))))) fa8 sta8 hpca8 trivial hruna8
      have hNdAddr : ((Goldilocks.ofNat hC.nodeOff).add (Goldilocks.ofNat k)).add (Goldilocks.ofNat Hop3ProdRam.nodeMeta) =
          Goldilocks.ofNat (Hop3ProdRam.nodeMeta + hC.nodeOff + k) := by
        rw [gl_add_ofNat_eq, gl_add_ofNat_eq]; congr 1; clear * -; omega
      have hNdAddrNat : (((Goldilocks.ofNat hC.nodeOff).add (Goldilocks.ofNat k)).add (Goldilocks.ofNat Hop3ProdRam.nodeMeta)).toNat =
          Hop3ProdRam.nodeMeta + hC.nodeOff + k := by
        rw [hNdAddr, gl_toNat_ofNat_of_lt (lt_ord_vl (by clear * - hkLt hnb; unfold Hop3ProdRam.nodeMeta Hop3ProdRam.maxNodes at *; omega))]
      have hma9 : sta9.e = cell ∧ sta9.mem = st.mem := by
        simp only [hqa9, hqa8, hqa7, hqa6, hqa5, hsta4, VmState.setReg, VmState.getReg,
          hma3.1, hma3.2.1, hma3.2.2.2, zadd_vl (a := Hop3ProdRam.t 4) (by decide),
          hT4N, GoldilocksExt5.embed, hNdAddrNat, hCellEq, and_self]
      -- Push tag byte (`ndStart + 16 .. ndStart + 24`):
      have hTagEq : cell.c0 = Goldilocks.ofNat (v7NodeTag nd) := by
        unfold NodeCellOk at hNdCell
        cases hnd' : nd <;> rw [hnd'] at hNdCell <;> first | exact hNdCell.2.2.1 | exact hNdCell.2.2
      have hTagLt : v7NodeTag nd < 10 := by cases nd <;> simp [v7NodeTag]
      obtain ⟨fb0, stb0, hfb0, hsb0, hpcb0, hqb0, hrunb0⟩ :=
        exec_emitSetReg_ne0 (dst := 1) (val := 0) (by decide) (by decide) (codeAt_append_left hcPushTag) fa9 sta9 (by clear * - hpca9; omega) trivial hruna9
      have hcPT6 := codeAt_reidx (ndStart + 18) (codeAt_append_right hcPushTag) (by simp [hSR])
      obtain ⟨fb1, stb1, hfb1, hsb1, hpcb1, ⟨_, hqb1⟩, hrunb1⟩ := exec_storeMem (codeAt_head hcPT6) fb0 stb0 hpcb0 trivial hrunb0
      obtain ⟨fb2, stb2, hfb2, hsb2, hpcb2, hqb2, hrunb2⟩ := exec_ext5GetLimb 0 (by decide) (codeAt_head (codeAt_tail hcPT6)) fb1 stb1 hpcb1 trivial hrunb1
      obtain ⟨fb3, stb3, hfb3, hsb3, hpcb3, hqb3, hrunb3⟩ := exec_ext5FromR0 (codeAt_head (codeAt_tail (codeAt_tail hcPT6))) fb2 stb2 hpcb2 trivial hrunb2
      obtain ⟨fb4, stb4, hfb4, hsb4, hpcb4, ⟨_, hqb4⟩, hrunb4⟩ := exec_storeMem (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hcPT6)))) fb3 stb3 hpcb3 trivial hrunb3
      obtain ⟨fb5, stb5, hfb5, hsb5, hpcb5, ⟨_, hqb5⟩, hrunb5⟩ := exec_storeMem (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hcPT6))))) fb4 stb4 hpcb4 trivial hrunb4
      obtain ⟨fb6, stb6, hfb6, hsb6, hpcb6, hqb6, hrunb6⟩ := exec_jal (pc := ndStart + 23) (by clear * - hSubs; have := hSubs.pushBOrd; omega)
        (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hcPT6)))))) fb5 stb5 hpcb5 trivial hrunb5
      have hmb6 : stb6.r3 = Goldilocks.ofNat (ndStart + 24) ∧
          stb6.mem = memWrite (memWrite (memWrite st.mem (Hop3ProdRam.t 6) cell)
            (Hop3ProdRam.t 7) (GoldilocksExt5.embed (Goldilocks.ofNat (v7NodeTag nd))))
            Ram.ARG0 (GoldilocksExt5.embed (Goldilocks.ofNat (v7NodeTag nd))) := by
        simp only [hqb6, hqb5, hqb4, hqb3, hqb2, hqb1, hqb0, VmState.setReg, hma9.1, hma9.2,
          zadd_vl (a := Hop3ProdRam.t 6) (by decide), zadd_vl (a := Hop3ProdRam.t 7) (by decide),
          zadd_vl (a := Ram.ARG0) (by decide), ext5GetLimb, hTagEq,
          show ndStart + 23 + 1 = ndStart + 24 by clear * -; omega, and_self]
      have hInvB6 : B2StreamInv tape stb6.mem 16 (bs ++ ndPref k) :=
        b2StreamInv_congr_mem (m2 := stb6.mem) (fun a ha => by
          rw [hmb6.2, memWrite_ne (fun h => not_b2StreamFootprint_of_eq (Or.inl h) ha),
              memWrite_ne (fun h => appAddr_not_b2StreamFootprint (by rw [h]; decide) ha),
              memWrite_ne (fun h => appAddr_not_b2StreamFootprint (by rw [h]; decide) ha)]) hInvN
      obtain ⟨fb7, stb7, hfb7, hsb7, hpcb7, ⟨hSPb7, _, hBb7, hInvb7, hFrb7⟩, hrunb7⟩ :=
        exec_subB2PushByte (pc := pcs.pushBytePc) (flushPc := pcs.flushPc) (zeroPc := pcs.zeroPc)
          (feed8Pc := pcs.feed8Pc) (feed5Pc := pcs.feed5Pc) (retPc := ndStart + 24)
          (sp := sp) (domId := 16) (b := v7NodeTag nd) (bs := bs ++ ndPref k)
          (by clear * - hpcOrd; omega) hSubs.pushBOrd hSubs.flushOrd hSubs.zeroOrd hSubs.feed8Ord hSubs.feed5Ord
          hspLo (by clear * - hspHi; omega) (by clear * - hTagLt; omega)
          (by simp only [List.length_append]; have := hndPrefLen k; clear * - hLen this hkLt; omega)
          hSubs.cPushB hSubs.cFlush hSubs.cZero hSubs.cFeed8 hSubs.cFeed5
          fb6 stb6 hpcb6 ⟨hmb6.1, by rw [hmb6.2, memWrite_ne (by decide), memWrite_ne (by decide), memWrite_ne (by decide), hSPN],
            by rw [hmb6.2, memWrite_same],
            by rw [hmb6.2, memWrite_ne (by decide), memWrite_ne (by decide), memWrite_ne (by decide)]
               exact b2h_ord_mono_vl (c := 240 * k) hBN hhOrd (by clear * - hkLt; omega), hInvB6⟩ hrunb6
      have hBb7' : (stb7.mem Ram.B2_NEXT_H).c0.toNat ≤ (st0.mem Ram.B2_NEXT_H).c0.toNat + 240 * k + 26 := by
        rw [hmb6.2, memWrite_ne (by decide), memWrite_ne (by decide), memWrite_ne (by decide)] at hBb7
        clear * - hBN hBb7; omega
      have hAppB7 : MemAgreeOn (fun a => StdRam.APP_BASE ≤ a ∧ a ≠ Hop3ProdRam.t 6 ∧ a ≠ Hop3ProdRam.t 7) st.mem stb7.mem := fun a ⟨haApp, ha6, ha7⟩ => by
        rw [hFrb7 a (appAddr_not_b2PushByteFootprint hspHi haApp), hmb6.2,
            memWrite_ne (by clear * - haApp; dsimp only [Ram.ARG0, StdRam.APP_BASE] at *; omega),
            memWrite_ne ha7, memWrite_ne ha6]
      have hT6_b7 : stb7.mem (Hop3ProdRam.t 6) = cell := by
        rw [hFrb7 _ (appAddr_not_b2PushByteFootprint hspHi (by decide)), hmb6.2, memWrite_ne (by decide), memWrite_ne (by decide), memWrite_same]
      have hT7_b7 : stb7.mem (Hop3ProdRam.t 7) = GoldilocksExt5.embed (Goldilocks.ofNat (v7NodeTag nd)) := by
        rw [hFrb7 _ (appAddr_not_b2PushByteFootprint hspHi (by decide)), hmb6.2, memWrite_ne (by decide), memWrite_same]
      -- Dispatch on `v7NodeTag nd` (`ndStart + 24 .. ndStart + 88`):
      obtain ⟨fX, stX, hfX, hsX, hpcX, ⟨hSPX, hBX0, hInvX, hFrX0⟩, hrunX⟩ :=
        exec_vhn_dispatch hpcOrd hspLo hspHi
          (by simp only [List.length_append]; have := hndPrefLen k; clear * - hLen this hkLt; omega)
          hNdCell hSubs hcDisp hcTag678 hcTag0 hcTag1 hcTag29 fb7 stb7 hpcb7
          ⟨hSPb7, hT6_b7, hT7_b7, fun cidx _ => by
            rw [hAppB7 _ ⟨by unfold Hop3ProdRam.constPool StdRam.APP_BASE; omega,
                by unfold Hop3ProdRam.constPool Hop3ProdRam.t Hop3ProdRam.tBase; omega,
                by unfold Hop3ProdRam.constPool Hop3ProdRam.t Hop3ProdRam.tBase; omega⟩,
                hFrN _ ⟨by unfold Hop3ProdRam.constPool StdRam.APP_BASE; omega,
                by unfold Hop3ProdRam.constPool Hop3ProdRam.t Hop3ProdRam.tBase; omega,
                by unfold Hop3ProdRam.constPool Hop3ProdRam.t Hop3ProdRam.tBase; omega,
                by unfold Hop3ProdRam.constPool Hop3ProdRam.t Hop3ProdRam.tBase; omega⟩],
           b2h_ord_mono_vl (c := 240 * k + 26) hBb7' hhOrd (by clear * - hkLt; omega),
           hInvb7⟩ hrunb7
      have hBX : (stX.mem Ram.B2_NEXT_H).c0.toNat ≤ (st0.mem Ram.B2_NEXT_H).c0.toNat + 240 * (k + 1) := by
        clear * - hBb7' hBX0; omega
      have hFrX : MemAgreeOn (fun a => StdRam.APP_BASE ≤ a ∧ a ≠ Hop3ProdRam.t 6 ∧ a ≠ Hop3ProdRam.t 7) st.mem stX.mem :=
        fun addr ha => by rw [hFrX0 addr ha.1, hAppB7 addr ha]
      -- `p1_vhn_nxt` (`ndStart + 88 .. ndStart + 95`): increment `t[5]`, `jmp ndStart + 5`:
      obtain ⟨fn0, stn0, hfn0, hsn0, hpcn0, hqn0, hrunn0⟩ :=
        exec_emitSetReg_ne0 (dst := 1) (val := 0) (by decide) (by decide) (codeAt_append_left hcNxt) fX stX hpcX trivial hrunX
      have hcN5 := codeAt_reidx (ndStart + 90) (codeAt_append_right hcNxt) (by simp [hSR])
      obtain ⟨fn1, stn1, hfn1, hsn1, hpcn1, ⟨_, hqn1⟩, hrunn1⟩ := exec_loadMem (codeAt_head hcN5) fn0 stn0 hpcn0 trivial hrunn0
      obtain ⟨fn2, stn2, hfn2, hsn2, hpcn2, hqn2, hrunn2⟩ := exec_addi 1 (codeAt_head (codeAt_tail hcN5)) fn1 stn1 hpcn1 trivial hrunn1
      obtain ⟨fn3, stn3, hfn3, hsn3, hpcn3, hqn3, hrunn3⟩ := exec_ext5FromR0 (codeAt_head (codeAt_tail (codeAt_tail hcN5))) fn2 stn2 hpcn2 trivial hrunn2
      obtain ⟨fn4, stn4, hfn4, hsn4, hpcn4, ⟨_, hqn4⟩, hrunn4⟩ := exec_storeMem (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hcN5)))) fn3 stn3 hpcn3 trivial hrunn3
      obtain ⟨fn5, stn5, hfn5, hsn5, hpcn5, hqn5, hrunn5⟩ :=
        exec_jmp (pc := ndStart + 94) (target := ndStart + 5) (by clear * - hpcOrd; omega)
          (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hcN5))))) fn4 stn4 (by clear * - hpcn4; omega) trivial hrunn4
      have hmn5 : stn5.mem = memWrite stX.mem (Hop3ProdRam.t 5) (GoldilocksExt5.embed (Goldilocks.ofNat (k + 1))) := by
        have ht5X : stX.mem (Hop3ProdRam.t 5) = GoldilocksExt5.embed (Goldilocks.ofNat k) := by
          rw [hFrX _ ⟨by decide, by decide, by decide⟩, hT5N]
        simp only [hqn5, hqn4, hqn3, hqn2, hqn1, hqn0, VmState.setReg,
          zadd_vl (a := Hop3ProdRam.t 5) (by decide), ht5X, GoldilocksExt5.embed]
        rw [gl_add_ofNat_eq]
      have hPrefSucc : bs ++ ndPref (k + 1) = bs ++ ndPref k ++ v7NodeBytes nd := by
        have htk : c.graph.nodes.toList.take (k + 1) = c.graph.nodes.toList.take k ++ [nd] := by
          rw [List.take_succ_eq_append_getElem (by simp; exact hkLt)]; rfl
        simp only [ndPref, htk, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
      refine Or.inr ⟨fn5, stn5,
        by clear * - hfa0 hfa1 hfa2 hfa3 hfa4 hfa5 hfa6 hfa7 hfa8 hfa9 hfb0 hfb1 hfb2 hfb3 hfb4 hfb5 hfb6 hfb7 hfX hfn0 hfn1 hfn2 hfn3 hfn4 hfn5; omega,
        by clear * - hsa0 hsa1 hsa2 hsa3 hsa4 hsa5 hsa6 hsa7 hsa8 hsa9 hsb0 hsb1 hsb2 hsb3 hsb4 hsb5 hsb6 hsb7 hsX hsn0 hsn1 hsn2 hsn3 hsn4 hsn5; omega,
        hpcn5, ⟨k + 1, by clear * - hkLt; omega,
          by rw [hmn5, memWrite_ne (by decide), hSPX],
          by rw [hmn5, memWrite_ne (by decide), hFrX _ ⟨by decide, by decide, by decide⟩, hT3N],
          by rw [hmn5, memWrite_ne (by decide), hFrX _ ⟨by decide, by decide, by decide⟩, hT4N],
          by rw [hmn5, memWrite_same],
          by rw [hmn5, memWrite_ne (by decide)]; exact hBX,
          by rw [hPrefSucc]; exact b2StreamInv_congr_mem (m2 := stn5.mem) (fun addr ha => by
               rw [hmn5, memWrite_ne (fun h => appAddr_not_b2StreamFootprint (by rw [h]; decide) ha)]) hInvX,
          fun addr ⟨haApp, ha5, ha6, ha7⟩ => by rw [hmn5, memWrite_ne ha5, hFrX addr ⟨haApp, ha6, ha7⟩, hFrN addr ⟨haApp, ha5, ha6, ha7⟩]⟩,
        fun _ h => h, hrunn5⟩
  have hNInv0 : NInv sti3 :=
    ⟨0, Nat.zero_le _,
     by rw [hmi3, memWrite_ne (by decide), hSP],
     by rw [hmi3, memWrite_ne (by decide), hT3],
     by rw [hmi3, memWrite_ne (by decide), hT4],
     by rw [hmi3, memWrite_same],
     by rw [hmi3, memWrite_ne (by decide)]; clear * -; omega,
     by simp only [ndPref, List.take_zero, List.flatMap_nil, List.append_nil]
        exact b2StreamInv_congr_mem (m2 := sti3.mem) (fun addr ha => by rw [hmi3, memWrite_ne (fun h => appAddr_not_b2StreamFootprint (by rw [h]; decide) ha)]) hInv,
     fun addr ⟨_, ha5, _, _⟩ => by rw [hmi3, memWrite_ne ha5]⟩
  obtain ⟨fN, stN, hfN, hsN, hpcN, ⟨hSPN, hBN, hInvN, hFrN⟩, hrunN⟩ :=
    execLeadsS_while (prog := prog) (pubIo := pubIo) (memSize := memSize) (tape := tape)
      (pcLoop := ndStart + 5) (pcExit := ndStart + 95) NInv (fun _ s => NDone s) hNStep fi3 sti3 (by clear * - hpci3; omega) hNInv0 hruni3
  have hTakeAll : ndPref c.graph.nodes.size = c.graph.nodes.toList.flatMap v7NodeBytes := by
    simp only [ndPref, List.take_of_length_le (by simp : c.graph.nodes.toList.length ≤ c.graph.nodes.size)]
  rw [hTakeAll] at hInvN
  exact ⟨fN, stN, by clear * - hfi0 hfi1 hfi2 hfi3 hfN; omega,
    by clear * - hsi0 hsi1 hsi2 hsi3 hsN; omega, hpcN, ⟨hSPN, hBN, hInvN, hFrN⟩, hrunN⟩

end VkHashLoopProofs

end Cryptix.CertiWHIR.Exec.Hop3Rom

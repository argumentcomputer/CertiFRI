import CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase1VkHashLoops
import CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase1VkAuth

/-!
# `Hop 3` Phase 1 `DOM_V7_VK` Lookups Loop, End-to-End `exec_emitPhase1VkHash`, & Combined Auth

Completes the full Phase 1 verifying-key hashing and Option 1A authentication chain
(`3624..4841`, `1217` instructions):

1. `exec_emitP1VhLookups` (`144` instrs, `+476..+620`): streams
   `Wire.encU64 c.graph.lookups.size ++ c.graph.lookups.toList.flatMap v7LookupBytes`.
2. `exec_emitPhase1VkHash` (`839` instrs, `3624..4463`): given `Hop3Phase1MemInv st0.mem sys vkMeta`,
   streams the exact `v7VkDigestPreimage sys vkMeta` under `DOM_V7_VK = 16`, runs `sub_b2_finalize`,
   and writes **`DigestLimbsAt st1.mem Hop3ProdRam.v7VkDig (v7VkDigest64 sys vkMeta)`** while
   preserving `Hop3Phase1MemInv st1.mem sys vkMeta`!
3. `exec_emitPhase1VkHashAndAuth` (`1217` instrs, `3624..4841`): composes `exec_emitPhase1VkHash`
   with `exec_emitPhase1VkAuth`, proving BOTH
   **`DigestLimbsAt st1.mem Hop3ProdRam.v7VkDig (v7VkDigest64 sys vkMeta)`** AND
   **`v7VkAuthDigest64 sys vkMeta = innerVk`** unconditionally!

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

section VkHashFinalProofs

variable {prog : Array VmInstr} {pubIo : PubIoMap} {memSize : Nat} {tape : VmTape}

private theorem lt_ord_vf {n : Nat} (h : n < 40000) : n < Goldilocks.order := by
  rw [gl_order_val]; omega

private theorem codeAt_peel_vf {base : Nat} {xs ys : List VmInstr} {nx ny : Nat}
    (h : CodeAt prog base (xs ++ ys)) (hLen : (xs ++ ys).length = nx + ny)
    (hy : ys.length = ny) :
    CodeAt prog base xs ∧ CodeAt prog (base + nx) ys ∧ xs.length = nx := by
  have hx : xs.length = nx := by rw [List.length_append, hy] at hLen; omega
  exact ⟨codeAt_append_left h, hx ▸ codeAt_append_right h, hx⟩

private theorem encFelt_ofNat_vf {n : Nat} (hn : n < Goldilocks.order) :
    Wire.encFelt (Goldilocks.ofNat n) = Wire.encU64 n := by
  unfold Wire.encFelt
  change Wire.encU64 (Goldilocks.ofNat n).toNat = _
  rw [gl_toNat_ofNat_of_lt hn]

private theorem emitLoadCm_len_vf (circMetaBase ciAddr field : Nat) :
    (emitLoadCm circMetaBase ciAddr field).length = 6 := by
  simp only [emitLoadCm, List.length_append, List.length_cons, List.length_nil, emitLoadAbs_len]

private theorem emitReadB2Digest64_len_vf (hAddr dstBase : Nat) :
    (emitReadB2Digest64 hAddr dstBase).length = 200 := by
  simp only [emitReadB2Digest64, emitReadB2Lane, emitPackR0123, List.length_append, List.length_cons,
    List.length_nil, emitLoadAbs_len, emitStoreR0Abs_len, emitStoreAbs_len]

private theorem encU8_len_vf (n : Nat) : (Wire.encU8 n).length = 1 := rfl
private theorem encU32_len_vf (n : Nat) : (Wire.encU32 n).length = 4 := rfl
private theorem encU64_len_vf (n : Nat) : (Wire.encU64 n).length = 8 := rfl

private theorem b2h_ord_mono_vf {a b c d e : Nat} (hle : b ≤ a + c)
    (hord : 8 * (a + d) + 8 < Goldilocks.order) (hce : c + e ≤ d) :
    8 * (b + e) + 8 < Goldilocks.order :=
  Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_left 8 (by omega)) 8) hord

private theorem blake2bDomainH0_v7Vk_vf :
    blake2bDomainH0 16 = Blake2bDomain.v7VerifyingKey.initState := rfl

private theorem lookupArgsTotalBound {c : Circuit Goldilocks} {fri : FriParams} {ci lkpPref userMax : Nat}
    {prepIdxOpt : Option Nat} {mem : Nat → GoldilocksExt5}
    (hC : Hop3CircuitRamInv mem fri ci c prepIdxOpt lkpPref userMax) :
    ∀ j (hj : j < c.graph.lookups.size),
      (c.graph.lookups[j]'hj).args.size ≤ Hop3ProdRam.maxLkpArgs := by
  intro j hj
  obtain ⟨argOff, hBound, _⟩ := hC.lookups_ok j hj
  omega

/-- Helper: inner lookup-argument loop `p1_vh_lka` (`35` instrs, `aStart .. aStart + 35`). -/
private theorem exec_p1VhLkpArgs {aStart sp argOff : Nat} {pcs : Hop3B2SubPcs}
    {args : Array Nat} {baseBytes : List UInt8}
    (hpcOrd : aStart + 35 < Goldilocks.order)
    (hspLo : Ram.CALL_STACK_BASE ≤ sp) (hspHi : sp + 6 < Ram.CALL_STACK_BASE + 32)
    (hArgBound : argOff + args.size ≤ Hop3ProdRam.maxLkpArgs)
    (hLen : baseBytes.length + 4 * args.size < 2 ^ 32)
    (hSubs : Hop3B2SubsCode prog pcs)
    (hcLkaGuard : CodeAt prog aStart
      (emitLoadAbs (Hop3ProdRam.t 7) ++ [insMovFromR0 2] ++ emitLoadAbs (Hop3ProdRam.t 9) ++ [insBeq 2 (aStart + 35)]))
    (hcLkaPush : CodeAt prog (aStart + 8)
      (emitLoadAbs (Hop3ProdRam.t 8) ++ [insMovFromR0 2] ++ emitLoadAbs (Hop3ProdRam.t 9) ++
       [insAddR 2, insAddi Hop3ProdRam.lkpArgs, insMovFromR0 1, insLoadMem 0] ++
       emitStoreR0Abs Ram.ARG0 ++ [insJal pcs.pushU32Pc]))
    (hcLkaInc : CodeAt prog (aStart + 25)
      (emitLoadAbs (Hop3ProdRam.t 9) ++ [insAddi 1] ++ emitStoreR0Abs (Hop3ProdRam.t 9) ++ [insJmp aStart])) :
    ExecLeadsS prog pubIo memSize tape aStart (aStart + 35)
      (fun st =>
        st.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        st.mem (Hop3ProdRam.t 7) = GoldilocksExt5.embed (Goldilocks.ofNat args.size) ∧
        st.mem (Hop3ProdRam.t 8) = GoldilocksExt5.embed (Goldilocks.ofNat argOff) ∧
        st.mem (Hop3ProdRam.t 9) = GoldilocksExt5.embed (Goldilocks.ofNat 0) ∧
        (∀ k (hk : k < args.size),
          args[k]'hk < Hop3ProdRam.maxNodes ∧
          st.mem (Hop3ProdRam.lkpArgs + argOff + k) = GoldilocksExt5.embed (Goldilocks.ofNat (args[k]'hk))) ∧
        8 * ((st.mem Ram.B2_NEXT_H).c0.toNat + 104 * args.size) + 8 < Goldilocks.order ∧
        B2StreamInv tape st.mem 16 baseBytes)
      (fun st0 st1 =>
        st1.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        (st1.mem Ram.B2_NEXT_H).c0.toNat ≤ (st0.mem Ram.B2_NEXT_H).c0.toNat + 104 * args.size ∧
        B2StreamInv tape st1.mem 16 (baseBytes ++ Wire.encMany Wire.encU32 args) ∧
        MemAgreeOn (fun a => VkSaved a ∧ a ≠ Hop3ProdRam.t 9) st0.mem st1.mem) := by
  intro fuel st0 hpc0 ⟨hSP0, hT70, hT80, hT90, hArgsOk, hhOrd, hInv0⟩ hrun0
  have ⟨ag2, hcAGBeq, lag2⟩ := codeAt_peel_vf hcLkaGuard (by simp only [List.length_append, List.length_cons, List.length_nil, emitLoadAbs_len]) (nx := 7) (ny := 1) rfl
  have ⟨ag1, hcAGLd9, lag1⟩ := codeAt_peel_vf ag2 lag2 (nx := 4) (ny := 3) (emitLoadAbs_len _)
  have ⟨hcAGLd7, hcAGMv2, _⟩ := codeAt_peel_vf ag1 lag1 (nx := 3) (ny := 1) rfl
  have ⟨ap5, hcAPJal, lap5⟩ := codeAt_peel_vf hcLkaPush (by simp only [List.length_append, List.length_cons, List.length_nil, emitLoadAbs_len, emitStoreR0Abs_len]) (nx := 16) (ny := 1) rfl
  have ⟨ap4, hcAPSt0, lap4⟩ := codeAt_peel_vf ap5 lap5 (nx := 11) (ny := 5) (emitStoreR0Abs_len _)
  have ⟨ap3, hcAP4, lap3⟩ := codeAt_peel_vf ap4 lap4 (nx := 7) (ny := 4) rfl
  have ⟨ap2, hcAPLd9, lap2⟩ := codeAt_peel_vf ap3 lap3 (nx := 4) (ny := 3) (emitLoadAbs_len _)
  have ⟨hcAPLd8, hcAPMv2, _⟩ := codeAt_peel_vf ap2 lap2 (nx := 3) (ny := 1) rfl
  have ⟨ai2, hcAIJmp, lai2⟩ := codeAt_peel_vf hcLkaInc (by simp only [List.length_append, List.length_cons, List.length_nil, emitLoadAbs_len, emitStoreR0Abs_len]) (nx := 9) (ny := 1) rfl
  have ⟨ai1, hcAISt9, lai1⟩ := codeAt_peel_vf ai2 lai2 (nx := 4) (ny := 5) (emitStoreR0Abs_len _)
  have ⟨hcAILd9, hcAIAdd, _⟩ := codeAt_peel_vf ai1 lai1 (nx := 3) (ny := 1) rfl
  clear hcLkaGuard hcLkaPush hcLkaInc ag2 lag2 ag1 lag1 ap5 lap5 ap4 lap4 ap3 lap3 ap2 lap2 ai2 lai2 ai1 lai1
  let aPref : Nat → List UInt8 := fun k => (args.toList.take k).flatMap Wire.encU32
  have haPrefLen : ∀ k ≤ args.size, (aPref k).length = 4 * k := fun k hk => by
    induction k with
    | zero => simp [aPref]
    | succ k ih =>
      have htk : args.toList.take (k + 1) = args.toList.take k ++ [args[k]'(by omega)] := by
        rw [List.take_succ_eq_append_getElem (by simp; omega)]; rfl
      simp only [aPref, htk, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append, encU32_len_vf]
      have h1 := ih (by omega); dsimp only [aPref] at h1; omega
  let AInv : VmState → Prop := fun stA =>
    ∃ k : Nat, k ≤ args.size ∧
      stA.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
      stA.mem (Hop3ProdRam.t 7) = GoldilocksExt5.embed (Goldilocks.ofNat args.size) ∧
      stA.mem (Hop3ProdRam.t 8) = GoldilocksExt5.embed (Goldilocks.ofNat argOff) ∧
      stA.mem (Hop3ProdRam.t 9) = GoldilocksExt5.embed (Goldilocks.ofNat k) ∧
      (stA.mem Ram.B2_NEXT_H).c0.toNat ≤ (st0.mem Ram.B2_NEXT_H).c0.toNat + 104 * k ∧
      B2StreamInv tape stA.mem 16 (baseBytes ++ aPref k) ∧
      MemAgreeOn (fun a => VkSaved a ∧ a ≠ Hop3ProdRam.t 9) st0.mem stA.mem
  let ADone : VmState → Prop := fun stA =>
    stA.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
    (stA.mem Ram.B2_NEXT_H).c0.toNat ≤ (st0.mem Ram.B2_NEXT_H).c0.toNat + 104 * args.size ∧
    B2StreamInv tape stA.mem 16 (baseBytes ++ aPref args.size) ∧
    MemAgreeOn (fun a => VkSaved a ∧ a ≠ Hop3ProdRam.t 9) st0.mem stA.mem
  have hAStep : ∀ (fA : Nat) (stA : VmState),
      stA.pc = aStart → AInv stA →
      runMicroVmFuel prog pubIo memSize tape fA stA = some true →
      (∃ f' st', f' ≤ fA ∧ stA.step ≤ st'.step ∧ st'.pc = aStart + 35 ∧ ADone st' ∧
        runMicroVmFuel prog pubIo memSize tape f' st' = some true) ∨
      (∃ f' st', f' < fA ∧ stA.step < st'.step ∧ st'.pc = aStart ∧ AInv st' ∧
        (∀ stEnd, ADone stEnd → ADone stEnd) ∧
        runMicroVmFuel prog pubIo memSize tape f' st' = some true) := by
    intro fA stA hpcA ⟨k, hkLe, hSPA, hT7A, hT8A, hT9A, hBA, hInvA, hFrA⟩ hrunA
    obtain ⟨fq0, stq0, hfq0, hsq0, hpcq0, hqq0, hrunq0⟩ := exec_emitLoadAbs (lt_ord_vf (by decide)) hcAGLd7 fA stA hpcA trivial hrunA
    obtain ⟨fq1, stq1, hfq1, hsq1, hpcq1, hqq1, hrunq1⟩ := exec_movFromR0 2 (by decide) (codeAt_head hcAGMv2) fq0 stq0 hpcq0 trivial hrunq0
    obtain ⟨fq2, stq2, hfq2, hsq2, hpcq2, hqq2, hrunq2⟩ := exec_emitLoadAbs (lt_ord_vf (by decide)) hcAGLd9 fq1 stq1 hpcq1 trivial hrunq1
    obtain ⟨fq3, stq3, hfq3, hsq3, hrunq3, hbrA⟩ :=
      exec_beq_split (rs := 2) (target := aStart + 35) (by decide) hpcOrd (codeAt_head hcAGBeq) hpcq2 hrunq2
    have hmq2 : stq2.r0 = Goldilocks.ofNat k ∧ stq2.r2 = Goldilocks.ofNat args.size ∧ stq2.mem = stA.mem := by
      simp only [hqq2, hqq1, hqq0, VmState.setReg, hT7A, hT9A, GoldilocksExt5.embed, and_self]
    rcases hbrA with ⟨heq, hstq3⟩ | ⟨hne, hstq3⟩
    · simp only [VmState.getReg, hmq2.1, hmq2.2.1] at heq
      have hkEq : k = args.size := gl_ofNat_inj_of_lt
        (lt_ord_vf (by clear * - hkLe hArgBound; dsimp only [Hop3ProdRam.maxLkpArgs] at hArgBound; omega))
        (lt_ord_vf (by clear * - hArgBound; dsimp only [Hop3ProdRam.maxLkpArgs] at hArgBound; omega)) heq
      subst hkEq
      have hm3A : stq3.mem = stA.mem := by simp only [hstq3, hmq2.2.2]
      exact Or.inl ⟨fq3, stq3, by clear * - hfq0 hfq1 hfq2 hfq3; omega, by clear * - hsq0 hsq1 hsq2 hsq3; omega, by rw [hstq3],
        ⟨by rw [hm3A, hSPA], by rw [hm3A]; exact hBA, by rw [hm3A]; exact hInvA, fun a ha => by rw [hm3A, hFrA a ha]⟩, hrunq3⟩
    · simp only [VmState.getReg, hmq2.1, hmq2.2.1] at hne
      have hkLt : k < args.size := by
        by_contra hge
        have hEq : k = args.size := by clear * - hkLe hge; omega
        exact hne (congrArg Goldilocks.ofNat hEq)
      have hm3A : stq3.mem = stA.mem := by simp only [hstq3, hmq2.2.2]
      have hArgK := hArgsOk k hkLt
      obtain ⟨fr0, str0, hfr0, hsr0, hpcr0, hqr0, hrunr0⟩ := exec_emitLoadAbs (lt_ord_vf (by decide)) hcAPLd8 fq3 stq3 (by rw [hstq3]) trivial hrunq3
      obtain ⟨fr1, str1, hfr1, hsr1, hpcr1, hqr1, hrunr1⟩ := exec_movFromR0 2 (by decide) (codeAt_head hcAPMv2) fr0 str0 hpcr0 trivial hrunr0
      obtain ⟨fr2, str2, hfr2, hsr2, hpcr2, hqr2, hrunr2⟩ := exec_emitLoadAbs (lt_ord_vf (by decide)) hcAPLd9 fr1 str1 hpcr1 trivial hrunr1
      obtain ⟨fr3, str3, hfr3, hsr3, hpcr3, hqr3, hrunr3⟩ := exec_addR 2 (by decide) (codeAt_head hcAP4) fr2 str2 hpcr2 trivial hrunr2
      obtain ⟨fr4, str4, hfr4, hsr4, hpcr4, hqr4, hrunr4⟩ := exec_addi Hop3ProdRam.lkpArgs (codeAt_head (codeAt_tail hcAP4)) fr3 str3 hpcr3 trivial hrunr3
      obtain ⟨fr5, str5, hfr5, hsr5, hpcr5, hqr5, hrunr5⟩ := exec_movFromR0 1 (by decide) (codeAt_head (codeAt_tail (codeAt_tail hcAP4))) fr4 str4 hpcr4 trivial hrunr4
      obtain ⟨fr6, str6, hfr6, hsr6, hpcr6, ⟨_, hqr6⟩, hrunr6⟩ := exec_loadMem (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hcAP4)))) fr5 str5 hpcr5 trivial hrunr5
      obtain ⟨fr7, str7, hfr7, hsr7, hpcr7, hqr7, hrunr7⟩ := exec_emitStoreR0Abs (lt_ord_vf (by decide)) hcAPSt0 fr6 str6 (by clear * - hpcr6; omega) trivial hrunr6
      obtain ⟨fr8, str8, hfr8, hsr8, hpcr8, hqr8, hrunr8⟩ := exec_jal (pc := aStart + 24) (by clear * - hSubs; have := hSubs.pushU32Ord; omega) (codeAt_head hcAPJal) fr7 str7 hpcr7 trivial hrunr7
      have hArgAddr : ((((Goldilocks.ofNat k).add (Goldilocks.ofNat argOff)).add (Goldilocks.ofNat Hop3ProdRam.lkpArgs)).add (Goldilocks.ofNat 0)).toNat =
          Hop3ProdRam.lkpArgs + argOff + k := by
        rw [gl_ofNat_zero, gl_add_zero, gl_add_ofNat_eq, gl_add_ofNat_eq,
            gl_toNat_ofNat_of_lt (lt_ord_vf (by clear * - hkLt hArgBound; dsimp only [Hop3ProdRam.lkpArgs, Hop3ProdRam.maxLkpArgs] at *; omega))]
        clear * -; omega
      have hArgMem : stA.mem (Hop3ProdRam.lkpArgs + argOff + k) = GoldilocksExt5.embed (Goldilocks.ofNat (args[k]'hkLt)) := by
        rw [hFrA _ ⟨by right; unfold Hop3ProdRam.lkpArgs StdRam.APP_BASE; omega, by unfold Hop3ProdRam.lkpArgs Hop3ProdRam.t Hop3ProdRam.tBase; omega⟩]
        exact hArgK.2
      have hmr8 : str8.r3 = Goldilocks.ofNat (aStart + 25) ∧
          str8.mem = memWrite stA.mem Ram.ARG0 (GoldilocksExt5.embed (Goldilocks.ofNat (args[k]'hkLt))) := by
        simp only [hqr8, hqr7, hqr6, hqr5, hqr4, hqr3, hqr2, hqr1, hqr0, hm3A,
          VmState.setReg, VmState.getReg, hT8A, hT9A, GoldilocksExt5.embed, hArgAddr, hArgMem,
          show aStart + 24 + 1 = aStart + 25 by clear * -; omega, and_self]
      have hInvR8 : B2StreamInv tape str8.mem 16 (baseBytes ++ aPref k) :=
        b2StreamInv_congr_mem (m2 := str8.mem) (fun a ha => by rw [hmr8.2, memWrite_ne (fun h => not_b2StreamFootprint_of_eq (Or.inl h) ha)]) hInvA
      obtain ⟨fr9, str9, hfr9, hsr9, hpcr9, ⟨hSPr9, hBr9, hInvr9, hFrr9⟩, hrunr9⟩ :=
        exec_subB2PushU32Le (pc := pcs.pushU32Pc) (pushBytePc := pcs.pushBytePc) (flushPc := pcs.flushPc)
          (zeroPc := pcs.zeroPc) (feed8Pc := pcs.feed8Pc) (feed5Pc := pcs.feed5Pc) (retPc := aStart + 25)
          (sp := sp) (domId := 16) (v := args[k]'hkLt) (by have := hArgK.1; dsimp only [Hop3ProdRam.maxNodes] at this; omega)
          (by simp only [List.length_append, haPrefLen k hkLe]; clear * - hLen hkLt; omega)
          (by clear * - hpcOrd; omega) hSubs.pushU32Ord hSubs.pushBOrd hSubs.flushOrd hSubs.zeroOrd hSubs.feed8Ord hSubs.feed5Ord
          hspLo (by clear * - hspHi; omega) hSubs.cPushU32 hSubs.cPushB hSubs.cFlush hSubs.cZero hSubs.cFeed8 hSubs.cFeed5
          fr8 str8 hpcr8 ⟨hmr8.1, by rw [hmr8.2, memWrite_ne (by decide), hSPA], by rw [hmr8.2, memWrite_same],
            by rw [hmr8.2, memWrite_ne (by decide)]; exact b2h_ord_mono_vf (c := 104 * k) hBA hhOrd (by clear * - hkLt; omega), hInvR8⟩ hrunr8
      have hAppR9 : MemAgreeOn VkSaved stA.mem str9.mem := fun a ha => by
        rw [hFrr9 a (VkSaved.not_word ha), hmr8.2,
            memWrite_ne (VkSaved.ne_arg ha)]
      obtain ⟨fs0, sts0, hfs0, hss0, hpcs0, hqs0, hruns0⟩ := exec_emitLoadAbs (lt_ord_vf (by decide)) hcAILd9 fr9 str9 hpcr9 trivial hrunr9
      obtain ⟨fs1, sts1, hfs1, hss1, hpcs1, hqs1, hruns1⟩ := exec_addi 1 (codeAt_head hcAIAdd) fs0 sts0 hpcs0 trivial hruns0
      obtain ⟨fs2, sts2, hfs2, hss2, hpcs2, hqs2, hruns2⟩ := exec_emitStoreR0Abs (lt_ord_vf (by decide)) hcAISt9 fs1 sts1 hpcs1 trivial hruns1
      obtain ⟨fs3, sts3, hfs3, hss3, hpcs3, hqs3, hruns3⟩ := exec_jmp (pc := aStart + 34) (target := aStart) (by clear * - hpcOrd; omega) (codeAt_head hcAIJmp) fs2 sts2 hpcs2 trivial hruns2
      have hms3 : sts3.mem = memWrite str9.mem (Hop3ProdRam.t 9) (GoldilocksExt5.embed (Goldilocks.ofNat (k + 1))) := by
        have ht9 : str9.mem (Hop3ProdRam.t 9) = GoldilocksExt5.embed (Goldilocks.ofNat k) := by
          rw [hAppR9 _ (by decide), hT9A]
        simp only [hqs3, hqs2, hqs1, hqs0, ht9, GoldilocksExt5.embed, gl_add_ofNat_eq]
      have haSucc : baseBytes ++ aPref (k + 1) = (baseBytes ++ aPref k) ++ Wire.encU32 (args[k]'hkLt) := by
        have htk : args.toList.take (k + 1) = args.toList.take k ++ [args[k]'hkLt] := by
          rw [List.take_succ_eq_append_getElem (by simp; exact hkLt)]; rfl
        simp only [aPref, htk, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
      rw [hmr8.2, memWrite_ne (by decide)] at hBr9
      refine Or.inr ⟨fs3, sts3,
        by clear * - hfq0 hfq1 hfq2 hfq3 hfr0 hfr1 hfr2 hfr3 hfr4 hfr5 hfr6 hfr7 hfr8 hfr9 hfs0 hfs1 hfs2 hfs3; omega,
        by clear * - hsq0 hsq1 hsq2 hsq3 hsr0 hsr1 hsr2 hsr3 hsr4 hsr5 hsr6 hsr7 hsr8 hsr9 hss0 hss1 hss2 hss3; omega,
        hpcs3, ⟨k + 1, by clear * - hkLt; omega,
          by rw [hms3, memWrite_ne (by decide), hSPr9],
          by rw [hms3, memWrite_ne (by decide), hAppR9 _ (by decide), hT7A],
          by rw [hms3, memWrite_ne (by decide), hAppR9 _ (by decide), hT8A],
          by rw [hms3, memWrite_same],
          by rw [hms3, memWrite_ne (by decide)]; clear * - hBA hBr9; omega,
          by rw [haSucc]; exact b2StreamInv_congr_mem (m2 := sts3.mem) (fun a ha => by rw [hms3, memWrite_ne (fun h => appAddr_not_b2StreamFootprint (by rw [h]; decide) ha)]) hInvr9,
          fun a ⟨haApp, ha9⟩ => by rw [hms3, memWrite_ne ha9, hAppR9 a haApp, hFrA a ⟨haApp, ha9⟩]⟩,
        fun _ h => h, hruns3⟩
  have hAInv0 : AInv st0 :=
    ⟨0, Nat.zero_le _, hSP0, hT70, hT80, hT90, by omega,
     by simp only [aPref, List.take_zero, List.flatMap_nil, List.append_nil]; exact hInv0, fun _ _ => rfl⟩
  obtain ⟨fA, stA, hfA, hsA, hpcA, ⟨hSPA, hBA, hInvA, hFrA⟩, hrunA⟩ :=
    execLeadsS_while (prog := prog) (pubIo := pubIo) (memSize := memSize) (tape := tape)
      (pcLoop := aStart) (pcExit := aStart + 35) AInv (fun _ s => ADone s) hAStep fuel st0 hpc0 hAInv0 hrun0
  have haAll : aPref args.size = Wire.encMany Wire.encU32 args := by
    simp only [aPref, List.take_of_length_le (by simp : args.toList.length ≤ args.size)]; rfl
  rw [haAll] at hInvA
  exact ⟨fA, stA, hfA, hsA, hpcA, ⟨hSPA, hBA, hInvA, hFrA⟩, hrunA⟩

/-- Certified `emitP1VhLookups` (`144` instrs, `lkStart .. lkStart + 144`): streams
`Wire.encU64 c.graph.lookups.size ++ c.graph.lookups.toList.flatMap v7LookupBytes`. -/
theorem exec_emitP1VhLookups {lkStart sp ci : Nat} {pcs : Hop3B2SubPcs}
    {fri : FriParams} {c : Circuit Goldilocks} {prepIdxOpt : Option Nat}
    {lkpPref userMax : Nat} {bs : List UInt8}
    (hpcOrd : lkStart + 144 < Goldilocks.order)
    (hspLo : Ram.CALL_STACK_BASE ≤ sp) (hspHi : sp + 6 < Ram.CALL_STACK_BASE + 32)
    (hci : ci < Hop3ProdRam.maxCirc)
    (hLen : bs.length + 8 + c.graph.lookups.size * (12 + 4 * Hop3ProdRam.maxLkpArgs) < 2 ^ 32)
    (hSubs : Hop3B2SubsCode prog pcs)
    (hcode : CodeAt prog lkStart (emitP1VhLookups lkStart pcs)) :
    ExecLeadsP prog pubIo memSize tape lkStart (lkStart + 144)
      (fun st =>
        st.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        st.mem (Hop3ProdRam.t 0) = GoldilocksExt5.embed (Goldilocks.ofNat ci) ∧
        8 * ((st.mem Ram.B2_NEXT_H).c0.toNat + 208 + c.graph.lookups.size * (312 + 104 * Hop3ProdRam.maxLkpArgs)) + 8 < Goldilocks.order ∧
        B2StreamInv tape st.mem 16 bs ∧
        Hop3CircuitRamInv st.mem fri ci c prepIdxOpt lkpPref userMax)
      (fun st0 st1 =>
        st1.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        (st1.mem Ram.B2_NEXT_H).c0.toNat ≤ (st0.mem Ram.B2_NEXT_H).c0.toNat + 208 + c.graph.lookups.size * (312 + 104 * Hop3ProdRam.maxLkpArgs) ∧
        B2StreamInv tape st1.mem 16 (bs ++ Wire.encU64 c.graph.lookups.size ++ c.graph.lookups.toList.flatMap v7LookupBytes) ∧
        MemAgreeOn (fun a => VkSaved a ∧ ¬ (Hop3ProdRam.tBase + 3 ≤ a ∧ a < Hop3ProdRam.tBase + 10)) st0.mem st1.mem) := by
  intro fuel st0 hpc ⟨hSP, hT0, hhOrd, hInv, hC⟩ hrun0
  have hlen := emitP1VhLookups_length lkStart pcs
  unfold emitP1VhLookups at hcode hlen; dsimp only at hcode hlen
  have ⟨p11, hcLkInc, l11⟩ := codeAt_peel_vf hcode hlen (nx := 134) (ny := 10) (by simp only [List.length_append, List.length_cons, List.length_nil, emitLoadAbs_len, emitStoreR0Abs_len])
  have ⟨p10, hcLkaInc, l10⟩ := codeAt_peel_vf p11 l11 (nx := 124) (ny := 10) (by simp only [List.length_append, List.length_cons, List.length_nil, emitLoadAbs_len, emitStoreR0Abs_len])
  have ⟨p9, hcLkaPush, l9⟩ := codeAt_peel_vf p10 l10 (nx := 107) (ny := 17) (by simp only [List.length_append, List.length_cons, List.length_nil, emitLoadAbs_len, emitStoreR0Abs_len])
  have ⟨p8, hcLkaGuard, l8⟩ := codeAt_peel_vf p9 l9 (nx := 99) (ny := 8) (by simp only [List.length_append, List.length_cons, List.length_nil, emitLoadAbs_len])
  have ⟨p7, hcArgOff, l7⟩ := codeAt_peel_vf p8 l8 (nx := 84) (ny := 15) (by simp only [List.length_append, List.length_cons, List.length_nil, emitLoadAbs_len, emitStoreR0Abs_len])
  have ⟨p6, hcArgLen, l6⟩ := codeAt_peel_vf p7 l7 (nx := 66) (ny := 18) (by simp only [List.length_append, List.length_cons, List.length_nil, emitLoadAbs_len, emitStoreR0Abs_len, emitB2PushValAddr_length])
  have ⟨p5, hcMult, l5⟩ := codeAt_peel_vf p6 l6 (nx := 59) (ny := 7) (by simp only [List.length_append, List.length_cons, List.length_nil, emitStoreR0Abs_len])
  have ⟨p4, hcLkLoad, l4⟩ := codeAt_peel_vf p5 l5 (nx := 45) (ny := 14) (by simp only [List.length_append, List.length_cons, List.length_nil, emitLoadAbs_len, emitStoreAbs_len])
  have ⟨p3, hcLkGuard, l3⟩ := codeAt_peel_vf p4 l4 (nx := 37) (ny := 8) (by simp only [List.length_append, List.length_cons, List.length_nil, emitLoadAbs_len])
  have ⟨p2, hcLkT5, l2⟩ := codeAt_peel_vf p3 l3 (nx := 31) (ny := 6) (by simp only [List.length_append, List.length_cons, List.length_nil, emitStoreR0Abs_len])
  have ⟨p1, hcLkOff, l1⟩ := codeAt_peel_vf p2 l2 (nx := 20) (ny := 11) (by simp only [List.length_append, emitLoadCm_len_vf, emitStoreR0Abs_len])
  have ⟨hcLkLen, hcPLkLen, _⟩ := codeAt_peel_vf p1 l1 (nx := 11) (ny := 9) (emitB2PushValAddr_length _ _)
  clear hcode hlen p11 l11 p10 l10 p9 l9 p8 l8 p7 l7 p6 l6 p5 l5 p4 l4 p3 l3 p2 l2 p1 l1
  have hlb : hC.lkpOff + c.graph.lookups.size ≤ Hop3ProdRam.maxLookups := hC.lkpOff_bound
  have hLLOrd : c.graph.lookups.size < Goldilocks.order := lt_ord_vf (by clear * - hlb; dsimp only [Hop3ProdRam.maxLookups] at hlb; omega)
  let LkFr : Nat → Prop := fun a => VkSaved a ∧ ¬ (Hop3ProdRam.tBase + 3 ≤ a ∧ a < Hop3ProdRam.tBase + 10)
  have hcmApp : ∀ off, StdRam.APP_BASE ≤ Hop3ProdRam.circMeta + 16 * ci + off := fun _ => by unfold Hop3ProdRam.circMeta StdRam.APP_BASE; omega
  -- Init: `t[3] = lkp_len`, push `t[3]`, `t[4] = lkp_off`, `t[5] = 0`:
  have ⟨ha1, hcLLSt, _⟩ := codeAt_peel_vf hcLkLen (by simp only [List.length_append, emitLoadCm_len_vf, emitStoreR0Abs_len]) (nx := 6) (ny := 5) (emitStoreR0Abs_len _)
  have hci0 : (st0.mem (Hop3ProdRam.t 0)).c0.toNat = ci := by
    rw [hT0]; exact gl_toNat_ofNat_of_lt (lt_ord_vf (by clear * - hci; dsimp only [Hop3ProdRam.maxCirc] at hci; omega))
  obtain ⟨fa0, sta0, hfa0, hsa0, hpca0, ⟨_, _, hr0a0, hma0, _, _⟩, hruna0⟩ :=
    exec_emitLoadCm (lt_ord_vf (by decide)) ha1 fuel st0 hpc
      (by show 16 * (st0.mem (Hop3ProdRam.t 0)).c0.toNat + (Hop3ProdRam.circMeta + CmOff.LKP_LEN) < Goldilocks.order
          rw [hci0]; exact lt_ord_vf (by clear * - hci; dsimp only [Hop3ProdRam.circMeta, CmOff.LKP_LEN, Hop3ProdRam.maxCirc] at *; omega)) hrun0
  obtain ⟨fa1, sta1, hfa1, hsa1, hpca1, hqa1, hruna1⟩ := exec_emitStoreR0Abs (lt_ord_vf (by decide)) hcLLSt fa0 sta0 hpca0 trivial hruna0
  have hma1 : sta1.mem = memWrite st0.mem (Hop3ProdRam.t 3) (GoldilocksExt5.embed (Goldilocks.ofNat c.graph.lookups.size)) := by
    simp only [hqa1, hr0a0, hma0, hci0,
      show 16 * ci + (Hop3ProdRam.circMeta + CmOff.LKP_LEN) = Hop3ProdRam.circMeta + 16 * ci + CmOff.LKP_LEN by clear * -; omega,
      hC.cm_lkpLen, GoldilocksExt5.embed]
  have hInv1 : B2StreamInv tape sta1.mem 16 bs :=
    b2StreamInv_congr_mem (m2 := sta1.mem) (fun a ha => by rw [hma1, memWrite_ne (fun h => appAddr_not_b2StreamFootprint (by rw [h]; decide) ha)]) hInv
  obtain ⟨fa2, sta2, hfa2, hsa2, hpca2, ⟨hSP2, hB2, hInv2, hFr2⟩, hruna2⟩ :=
    exec_emitB2PushValAddr (pc := lkStart + 11) (addr := Hop3ProdRam.t 3) (pushValPc := pcs.pushValPc)
      (pushU32WordPc := pcs.pushU32WPc) (flushPc := pcs.flushPc) (pushBytePc := pcs.pushBytePc)
      (zeroPc := pcs.zeroPc) (feed8Pc := pcs.feed8Pc) (feed5Pc := pcs.feed5Pc) (sp := sp) (domId := 16)
      (lt_ord_vf (by decide)) (by clear * - hpcOrd; omega) hSubs.pushValOrd hSubs.pushUWOrd hSubs.pushBOrd
      hSubs.flushOrd hSubs.zeroOrd hSubs.feed8Ord hSubs.feed5Ord hspLo (by clear * - hspHi; omega) (by clear * - hLen; omega)
      hcPLkLen hSubs.cPushVal hSubs.cPushUW hSubs.cPushB hSubs.cFlush hSubs.cZero hSubs.cFeed8 hSubs.cFeed5
      fa1 sta1 hpca1 ⟨by rw [hma1, memWrite_ne (by decide), hSP],
        by rw [hma1, memWrite_ne (by decide)]; rw [Nat.add_assoc] at hhOrd; exact b2h_ord_mono_vf (c := 0) (by omega) hhOrd (by omega), hInv1⟩ hruna1
  rw [hma1, memWrite_same] at hInv2; dsimp only [GoldilocksExt5.embed] at hInv2; rw [encFelt_ofNat_vf hLLOrd] at hInv2
  have ⟨hb1, hcLOSt, _⟩ := codeAt_peel_vf hcLkOff (by simp only [List.length_append, emitLoadCm_len_vf, emitStoreR0Abs_len]) (nx := 6) (ny := 5) (emitStoreR0Abs_len _)
  have hci2 : (sta2.mem (Hop3ProdRam.t 0)).c0.toNat = ci := by
    rw [hFr2 _ (appAddr_not_b2PushWordFootprint hspHi (by decide)), hma1, memWrite_ne (by decide), hci0]
  obtain ⟨fa3, sta3, hfa3, hsa3, hpca3, ⟨_, _, hr0a3, hma3, _, _⟩, hruna3⟩ :=
    exec_emitLoadCm (lt_ord_vf (by decide)) hb1 fa2 sta2 hpca2
      (by show 16 * (sta2.mem (Hop3ProdRam.t 0)).c0.toNat + (Hop3ProdRam.circMeta + CmOff.LKP_OFF) < Goldilocks.order
          rw [hci2]; exact lt_ord_vf (by clear * - hci; dsimp only [Hop3ProdRam.circMeta, CmOff.LKP_OFF, Hop3ProdRam.maxCirc] at *; omega)) hruna2
  obtain ⟨fa4, sta4, hfa4, hsa4, hpca4, hqa4, hruna4⟩ := exec_emitStoreR0Abs (lt_ord_vf (by decide)) hcLOSt fa3 sta3 hpca3 trivial hruna3
  have hma4 : sta4.mem = memWrite sta2.mem (Hop3ProdRam.t 4) (GoldilocksExt5.embed (Goldilocks.ofNat hC.lkpOff)) := by
    have hLO2 : sta2.mem (Hop3ProdRam.circMeta + 16 * ci + CmOff.LKP_OFF) = GoldilocksExt5.embed (Goldilocks.ofNat hC.lkpOff) := by
      rw [hFr2 _ (appAddr_not_b2PushWordFootprint hspHi (hcmApp _)), hma1,
          memWrite_ne (by unfold Hop3ProdRam.circMeta CmOff.LKP_OFF Hop3ProdRam.t Hop3ProdRam.tBase; omega)]
      unfold Hop3CircuitRamInv.lkpOff; exact hC.cm_lkpOff
    simp only [hqa4, hr0a3, hma3, hci2,
      show 16 * ci + (Hop3ProdRam.circMeta + CmOff.LKP_OFF) = Hop3ProdRam.circMeta + 16 * ci + CmOff.LKP_OFF by clear * -; omega,
      hLO2, GoldilocksExt5.embed]
  obtain ⟨fa5, sta5, hfa5, hsa5, hpca5, hqa5, hruna5⟩ := exec_moviNat 0 (codeAt_head hcLkT5) fa4 sta4 hpca4 trivial hruna4
  obtain ⟨fa6, sta6, hfa6, hsa6, hpca6, hqa6, hruna6⟩ :=
    exec_emitStoreR0Abs (lt_ord_vf (by decide)) (codeAt_reidx (lkStart + 32) (codeAt_append_right hcLkT5) (by simp)) fa5 sta5 hpca5 trivial hruna5
  have hma6 : sta6.mem = memWrite sta4.mem (Hop3ProdRam.t 5) (GoldilocksExt5.embed (Goldilocks.ofNat 0)) := by simp only [hqa6, hqa5]
  -- Prefix helper:
  let lkPref : Nat → List UInt8 := fun j => (c.graph.lookups.toList.take j).flatMap v7LookupBytes
  have hlkPrefLen : ∀ j ≤ c.graph.lookups.size, (lkPref j).length ≤ j * (12 + 4 * Hop3ProdRam.maxLkpArgs) := by
    intro j hj
    induction j with
    | zero => simp [lkPref]
    | succ j ih =>
      have htk : c.graph.lookups.toList.take (j + 1) = c.graph.lookups.toList.take j ++ [c.graph.lookups[j]'(by omega)] := by
        rw [List.take_succ_eq_append_getElem (by simp; omega)]; rfl
      have hB := v7LookupBytes_length_le (lookupArgsTotalBound hC j (by omega))
      have hih := ih (by omega)
      simp only [lkPref, htk, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append]
      have hmul : (j + 1) * (12 + 4 * Hop3ProdRam.maxLkpArgs) = j * (12 + 4 * Hop3ProdRam.maxLkpArgs) + (12 + 4 * Hop3ProdRam.maxLkpArgs) := Nat.succ_mul _ _
      dsimp only [lkPref] at hih; omega
  -- Peel loop blocks once:
  have ⟨lg2, hcLGBeq, llg2⟩ := codeAt_peel_vf hcLkGuard (by simp only [List.length_append, List.length_cons, List.length_nil, emitLoadAbs_len]) (nx := 7) (ny := 1) rfl
  have ⟨lg1, hcLGLd5, llg1⟩ := codeAt_peel_vf lg2 llg2 (nx := 4) (ny := 3) (emitLoadAbs_len _)
  have ⟨hcLGLd3, hcLGMv2, _⟩ := codeAt_peel_vf lg1 llg1 (nx := 3) (ny := 1) rfl
  have ⟨ll4, hcLLSt6, lll4⟩ := codeAt_peel_vf hcLkLoad (by simp only [List.length_append, List.length_cons, List.length_nil, emitLoadAbs_len, emitStoreAbs_len]) (nx := 11) (ny := 3) (emitStoreAbs_len _)
  have ⟨ll3, hcLL4, lll3⟩ := codeAt_peel_vf ll4 lll4 (nx := 7) (ny := 4) rfl
  have ⟨ll2, hcLLLd5, lll2⟩ := codeAt_peel_vf ll3 lll3 (nx := 4) (ny := 3) (emitLoadAbs_len _)
  have ⟨hcLLLd4, hcLLMv2, _⟩ := codeAt_peel_vf ll2 lll2 (nx := 3) (ny := 1) rfl
  have ⟨ml1, hcMlJal, lml1⟩ := codeAt_peel_vf hcMult (by simp only [List.length_append, List.length_cons, List.length_nil, emitStoreR0Abs_len]) (nx := 6) (ny := 1) rfl
  have ⟨hcMlGet, hcMlSt0, _⟩ := codeAt_peel_vf ml1 lml1 (nx := 1) (ny := 5) (emitStoreR0Abs_len _)
  have ⟨al2, hcALP, lal2⟩ := codeAt_peel_vf hcArgLen (by simp only [List.length_append, List.length_cons, List.length_nil, emitLoadAbs_len, emitStoreR0Abs_len, emitB2PushValAddr_length]) (nx := 9) (ny := 9) (emitB2PushValAddr_length _ _)
  have ⟨al1, hcALSt7, lal1⟩ := codeAt_peel_vf al2 lal2 (nx := 4) (ny := 5) (emitStoreR0Abs_len _)
  have ⟨hcALLd6, hcALGet, _⟩ := codeAt_peel_vf al1 lal1 (nx := 3) (ny := 1) rfl
  have ⟨ao3, hcAOSt9, lao3⟩ := codeAt_peel_vf hcArgOff (by simp only [List.length_append, List.length_cons, List.length_nil, emitLoadAbs_len, emitStoreR0Abs_len]) (nx := 10) (ny := 5) (emitStoreR0Abs_len _)
  have ⟨ao2, hcAOM0, lao2⟩ := codeAt_peel_vf ao3 lao3 (nx := 9) (ny := 1) rfl
  have ⟨ao1, hcAOSt8, lao1⟩ := codeAt_peel_vf ao2 lao2 (nx := 4) (ny := 5) (emitStoreR0Abs_len _)
  have ⟨hcAOLd6, hcAOGet, _⟩ := codeAt_peel_vf ao1 lao1 (nx := 3) (ny := 1) rfl
  have ⟨li2, hcLIJmp, lli2⟩ := codeAt_peel_vf hcLkInc (by simp only [List.length_append, List.length_cons, List.length_nil, emitLoadAbs_len, emitStoreR0Abs_len]) (nx := 9) (ny := 1) rfl
  have ⟨li1, hcLISt5, lli1⟩ := codeAt_peel_vf li2 lli2 (nx := 4) (ny := 5) (emitStoreR0Abs_len _)
  have ⟨hcLILd5, hcLIAdd, _⟩ := codeAt_peel_vf li1 lli1 (nx := 3) (ny := 1) rfl
  clear hcLkGuard hcLkLoad hcMult hcArgLen hcArgOff hcLkInc lg2 llg2 lg1 llg1 ll4 lll4 ll3 lll3 ll2 lll2 ml1 lml1 al2 lal2 al1 lal1 ao3 lao3 ao2 lao2 ao1 lao1 li2 lli2 li1 lli1
  have hcLkaGuard' : CodeAt prog (lkStart + 99) (emitLoadAbs (Hop3ProdRam.t 7) ++ [insMovFromR0 2] ++ emitLoadAbs (Hop3ProdRam.t 9) ++ [insBeq 2 (lkStart + 99 + 35)]) := by
    rw [show lkStart + 99 + 35 = lkStart + 134 by omega]; exact hcLkaGuard
  have hcLkaPush' := codeAt_reidx (lkStart + 99 + 8) hcLkaPush (by clear * -; omega)
  have hcLkaInc' := codeAt_reidx (lkStart + 99 + 25) hcLkaInc (by clear * -; omega)
  clear hcLkaGuard hcLkaPush hcLkaInc
  let LInv : VmState → Prop := fun st =>
    ∃ j : Nat, j ≤ c.graph.lookups.size ∧
      st.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
      st.mem (Hop3ProdRam.t 3) = GoldilocksExt5.embed (Goldilocks.ofNat c.graph.lookups.size) ∧
      st.mem (Hop3ProdRam.t 4) = GoldilocksExt5.embed (Goldilocks.ofNat hC.lkpOff) ∧
      st.mem (Hop3ProdRam.t 5) = GoldilocksExt5.embed (Goldilocks.ofNat j) ∧
      (st.mem Ram.B2_NEXT_H).c0.toNat ≤ (st0.mem Ram.B2_NEXT_H).c0.toNat + 208 + j * (312 + 104 * Hop3ProdRam.maxLkpArgs) ∧
      B2StreamInv tape st.mem 16 (bs ++ Wire.encU64 c.graph.lookups.size ++ lkPref j) ∧
      MemAgreeOn LkFr st0.mem st.mem
  let LDone : VmState → Prop := fun st =>
    st.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
    (st.mem Ram.B2_NEXT_H).c0.toNat ≤ (st0.mem Ram.B2_NEXT_H).c0.toNat + 208 + c.graph.lookups.size * (312 + 104 * Hop3ProdRam.maxLkpArgs) ∧
    B2StreamInv tape st.mem 16 (bs ++ Wire.encU64 c.graph.lookups.size ++ lkPref c.graph.lookups.size) ∧
    MemAgreeOn LkFr st0.mem st.mem
  have hLStep : ∀ (f : Nat) (st : VmState),
      st.pc = lkStart + 37 → LInv st →
      runMicroVmFuel prog pubIo memSize tape f st = some true →
      (∃ f' st', f' ≤ f ∧ st.step ≤ st'.step ∧ st'.pc = lkStart + 144 ∧ LDone st' ∧
        runMicroVmFuel prog pubIo memSize tape f' st' = some true) ∨
      (∃ f' st', f' < f ∧ st.step < st'.step ∧ st'.pc = lkStart + 37 ∧ LInv st' ∧
        (∀ stEnd, LDone stEnd → LDone stEnd) ∧
        runMicroVmFuel prog pubIo memSize tape f' st' = some true) := by
    intro f st hpcL ⟨j, hjLe, hSPL, hT3L, hT4L, hT5L, hBL, hInvL, hFrL⟩ hrunL
    obtain ⟨fg0, stg0, hfg0, hsg0, hpcg0, hqg0, hrung0⟩ := exec_emitLoadAbs (lt_ord_vf (by decide)) hcLGLd3 f st hpcL trivial hrunL
    obtain ⟨fg1, stg1, hfg1, hsg1, hpcg1, hqg1, hrung1⟩ := exec_movFromR0 2 (by decide) (codeAt_head hcLGMv2) fg0 stg0 hpcg0 trivial hrung0
    obtain ⟨fg2, stg2, hfg2, hsg2, hpcg2, hqg2, hrung2⟩ := exec_emitLoadAbs (lt_ord_vf (by decide)) hcLGLd5 fg1 stg1 hpcg1 trivial hrung1
    obtain ⟨fg3, stg3, hfg3, hsg3, hrung3, hbrL⟩ :=
      exec_beq_split (rs := 2) (target := lkStart + 144) (by decide) hpcOrd (codeAt_head hcLGBeq) hpcg2 hrung2
    have hmg2 : stg2.r0 = Goldilocks.ofNat j ∧ stg2.r2 = Goldilocks.ofNat c.graph.lookups.size ∧ stg2.mem = st.mem := by
      rw [hqg2, hqg1, hqg0]; simp [VmState.setReg, hT3L, hT5L, GoldilocksExt5.embed]
    rcases hbrL with ⟨heq, hstg3⟩ | ⟨hne, hstg3⟩
    · simp only [VmState.getReg, hmg2.1, hmg2.2.1] at heq
      have hjEq : j = c.graph.lookups.size := gl_ofNat_inj_of_lt (lt_ord_vf (by clear * - hjLe hlb; dsimp only [Hop3ProdRam.maxLookups] at hlb; omega)) hLLOrd heq
      subst hjEq
      have hm3 : stg3.mem = st.mem := by rw [hstg3, hmg2.2.2]
      exact Or.inl ⟨fg3, stg3, by clear * - hfg0 hfg1 hfg2 hfg3; omega, by clear * - hsg0 hsg1 hsg2 hsg3; omega, by rw [hstg3],
        ⟨by rw [hm3, hSPL], by rw [hm3]; exact hBL, by rw [hm3]; exact hInvL, fun a ha => by rw [hm3, hFrL a ha]⟩, hrung3⟩
    · simp only [VmState.getReg, hmg2.1, hmg2.2.1] at hne
      have hjLt : j < c.graph.lookups.size := by
        by_contra hge; have hEq : j = c.graph.lookups.size := by clear * - hjLe hge; omega
        exact hne (by rw [hEq])
      have hm3 : stg3.mem = st.mem := by rw [hstg3, hmg2.2.2]
      set lkp := c.graph.lookups[j]'hjLt
      obtain ⟨argOff, hArgBound, hMultLt, hc0M, hc1M, hc2M, hArgsOk⟩ := hC.lookups_ok j hjLt
      set lcell := st0.mem (Hop3ProdRam.lkpMeta + hC.lkpOff + j)
      have hlcellEq : st.mem (Hop3ProdRam.lkpMeta + hC.lkpOff + j) = lcell :=
        hFrL _ ⟨by right; unfold Hop3ProdRam.lkpMeta StdRam.APP_BASE; omega, by unfold Hop3ProdRam.lkpMeta Hop3ProdRam.tBase; omega⟩
      -- Load `lkp_meta[lkpOff + j]` -> `t[6]`, push `u32(mult)`, `t[7] = arg_len`, push `t[7]`, `t[8] = arg_off`, `t[9] = 0`:
      obtain ⟨fl0, stl0, hfl0, hsl0, hpcl0, hql0, hrunl0⟩ := exec_emitLoadAbs (lt_ord_vf (by decide)) hcLLLd4 fg3 stg3 (by rw [hstg3]) trivial hrung3
      obtain ⟨fl1, stl1, hfl1, hsl1, hpcl1, hql1, hrunl1⟩ := exec_movFromR0 2 (by decide) (codeAt_head hcLLMv2) fl0 stl0 hpcl0 trivial hrunl0
      obtain ⟨fl2, stl2, hfl2, hsl2, hpcl2, hql2, hrunl2⟩ := exec_emitLoadAbs (lt_ord_vf (by decide)) hcLLLd5 fl1 stl1 hpcl1 trivial hrunl1
      obtain ⟨fl3, stl3, hfl3, hsl3, hpcl3, hql3, hrunl3⟩ := exec_addR 2 (by decide) (codeAt_head hcLL4) fl2 stl2 hpcl2 trivial hrunl2
      obtain ⟨fl4, stl4, hfl4, hsl4, hpcl4, hql4, hrunl4⟩ := exec_addi Hop3ProdRam.lkpMeta (codeAt_head (codeAt_tail hcLL4)) fl3 stl3 hpcl3 trivial hrunl3
      obtain ⟨fl5, stl5, hfl5, hsl5, hpcl5, hql5, hrunl5⟩ := exec_movFromR0 1 (by decide) (codeAt_head (codeAt_tail (codeAt_tail hcLL4))) fl4 stl4 hpcl4 trivial hrunl4
      obtain ⟨fl6, stl6, hfl6, hsl6, hpcl6, ⟨_, hql6⟩, hrunl6⟩ := exec_loadMem (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hcLL4)))) fl5 stl5 hpcl5 trivial hrunl5
      obtain ⟨fl7, stl7, hfl7, hsl7, hpcl7, hql7, hrunl7⟩ := exec_emitStoreAbs (lt_ord_vf (by decide)) hcLLSt6 fl6 stl6 (by clear * - hpcl6; omega) trivial hrunl6
      have hLkAddr : ((((Goldilocks.ofNat j).add (Goldilocks.ofNat hC.lkpOff)).add (Goldilocks.ofNat Hop3ProdRam.lkpMeta)).add (Goldilocks.ofNat 0)).toNat =
          Hop3ProdRam.lkpMeta + hC.lkpOff + j := by
        rw [gl_ofNat_zero, gl_add_zero, gl_add_ofNat_eq, gl_add_ofNat_eq,
            gl_toNat_ofNat_of_lt (lt_ord_vf (by clear * - hjLt hlb; dsimp only [Hop3ProdRam.lkpMeta, Hop3ProdRam.maxLookups] at *; omega))]
        clear * -; omega
      have hml7 : stl7.e = lcell ∧ stl7.mem = memWrite st.mem (Hop3ProdRam.t 6) lcell := by
        simp only [hql7, hql6, hql5, hql4, hql3, hql2, hql1, hql0, hm3,
          VmState.setReg, VmState.getReg, hT4L, hT5L, GoldilocksExt5.embed, hLkAddr, hlcellEq, and_self]
      obtain ⟨fm0, stm0, hfm0, hsm0, hpcm0, hqm0, hrunm0⟩ := exec_ext5GetLimb 0 (by decide) (codeAt_head hcMlGet) fl7 stl7 hpcl7 trivial hrunl7
      obtain ⟨fm1, stm1, hfm1, hsm1, hpcm1, hqm1, hrunm1⟩ := exec_emitStoreR0Abs (lt_ord_vf (by decide)) hcMlSt0 fm0 stm0 hpcm0 trivial hrunm0
      obtain ⟨fm2, stm2, hfm2, hsm2, hpcm2, hqm2, hrunm2⟩ := exec_jal (pc := lkStart + 65) (by clear * - hSubs; have := hSubs.pushU32Ord; omega) (codeAt_head hcMlJal) fm1 stm1 hpcm1 trivial hrunm1
      have hc0M' : lcell.c0 = Goldilocks.ofNat lkp.multiplicity := hc0M
      have hc1M' : lcell.c1 = Goldilocks.ofNat argOff := hc1M
      have hc2M' : lcell.c2 = Goldilocks.ofNat lkp.args.size := hc2M
      have hmm2 : stm2.r3 = Goldilocks.ofNat (lkStart + 66) ∧
          stm2.mem = memWrite (memWrite st.mem (Hop3ProdRam.t 6) lcell) Ram.ARG0 (GoldilocksExt5.embed (Goldilocks.ofNat lkp.multiplicity)) := by
        simp only [hqm2, hqm1, hqm0, hml7.1, hml7.2, ext5GetLimb, hc0M', show lkStart + 65 + 1 = lkStart + 66 by clear * -; omega, and_self]
      have hInvM2 : B2StreamInv tape stm2.mem 16 (bs ++ Wire.encU64 c.graph.lookups.size ++ lkPref j) :=
        b2StreamInv_congr_mem (m2 := stm2.mem) (fun a ha => by
          rw [hmm2.2, memWrite_ne (fun h => not_b2StreamFootprint_of_eq (Or.inl h) ha),
              memWrite_ne (fun h => appAddr_not_b2StreamFootprint (by rw [h]; decide) ha)]) hInvL
      have hLenJ := hlkPrefLen j hjLe
      have hMulStep : (j + 1) * (12 + 4 * Hop3ProdRam.maxLkpArgs) = j * (12 + 4 * Hop3ProdRam.maxLkpArgs) + (12 + 4 * Hop3ProdRam.maxLkpArgs) := Nat.succ_mul _ _
      have hMulB2Step : (j + 1) * (312 + 104 * Hop3ProdRam.maxLkpArgs) = j * (312 + 104 * Hop3ProdRam.maxLkpArgs) + (312 + 104 * Hop3ProdRam.maxLkpArgs) := Nat.succ_mul _ _
      have hMulLe : (j + 1) * (12 + 4 * Hop3ProdRam.maxLkpArgs) ≤ c.graph.lookups.size * (12 + 4 * Hop3ProdRam.maxLkpArgs) := Nat.mul_le_mul_right _ hjLt
      have hMulB2Le : (j + 1) * (312 + 104 * Hop3ProdRam.maxLkpArgs) ≤ c.graph.lookups.size * (312 + 104 * Hop3ProdRam.maxLkpArgs) := Nat.mul_le_mul_right _ hjLt
      have hhOrd' : 8 * ((st0.mem Ram.B2_NEXT_H).c0.toNat + (208 + c.graph.lookups.size * (312 + 104 * Hop3ProdRam.maxLkpArgs))) + 8 < Goldilocks.order := by
        rw [← Nat.add_assoc]; exact hhOrd
      obtain ⟨fm3, stm3, hfm3, hsm3, hpcm3, ⟨hSPm3, hBm3, hInvm3, hFrm3⟩, hrunm3⟩ :=
        exec_subB2PushU32Le (pc := pcs.pushU32Pc) (pushBytePc := pcs.pushBytePc) (flushPc := pcs.flushPc)
          (zeroPc := pcs.zeroPc) (feed8Pc := pcs.feed8Pc) (feed5Pc := pcs.feed5Pc) (retPc := lkStart + 66)
          (sp := sp) (domId := 16) (v := lkp.multiplicity) (by dsimp only [lkp]; clear * - hMultLt; dsimp only [Hop3ProdRam.maxNodes] at hMultLt; omega)
          (by simp only [List.length_append, encU64_len_vf]; clear * - hLen hLenJ hMulStep hMulLe; omega)
          (by clear * - hpcOrd; omega) hSubs.pushU32Ord hSubs.pushBOrd hSubs.flushOrd hSubs.zeroOrd hSubs.feed8Ord hSubs.feed5Ord
          hspLo (by clear * - hspHi; omega) hSubs.cPushU32 hSubs.cPushB hSubs.cFlush hSubs.cZero hSubs.cFeed8 hSubs.cFeed5
          fm2 stm2 hpcm2 ⟨hmm2.1, by rw [hmm2.2, memWrite_ne (by decide), memWrite_ne (by decide), hSPL],
            by rw [hmm2.2, memWrite_same],
            by rw [hmm2.2, memWrite_ne (by decide), memWrite_ne (by decide)]
               exact b2h_ord_mono_vf (a := (st0.mem Ram.B2_NEXT_H).c0.toNat) (c := 208 + j * (312 + 104 * Hop3ProdRam.maxLkpArgs))
                 (d := 208 + c.graph.lookups.size * (312 + 104 * Hop3ProdRam.maxLkpArgs)) (e := 104)
                 (by clear * - hBL; omega) hhOrd' (by clear * - hMulB2Step hMulB2Le; dsimp only [Hop3ProdRam.maxLkpArgs] at *; omega),
            hInvM2⟩ hrunm2
      have hBm3' : (stm3.mem Ram.B2_NEXT_H).c0.toNat ≤ (st0.mem Ram.B2_NEXT_H).c0.toNat + 208 + j * (312 + 104 * Hop3ProdRam.maxLkpArgs) + 104 := by
        rw [hmm2.2, memWrite_ne (by decide), memWrite_ne (by decide)] at hBm3; clear * - hBL hBm3; omega
      have hAppM3 : MemAgreeOn (fun a => VkSaved a ∧ a ≠ Hop3ProdRam.t 6) st.mem stm3.mem := fun a ⟨haApp, ha6⟩ => by
        rw [hFrm3 a (VkSaved.not_word haApp), hmm2.2,
            memWrite_ne (VkSaved.ne_arg haApp), memWrite_ne ha6]
      have hT6m3 : stm3.mem (Hop3ProdRam.t 6) = lcell := by
        rw [hFrm3 _ (appAddr_not_b2PushWordFootprint hspHi (by decide)), hmm2.2, memWrite_ne (by decide), memWrite_same]
      -- `t[7] = arg_len`, push `t[7]`:
      obtain ⟨fn0, stn0, hfn0, hsn0, hpcn0, hqn0, hrunn0⟩ := exec_emitLoadAbs (lt_ord_vf (by decide)) hcALLd6 fm3 stm3 hpcm3 trivial hrunm3
      obtain ⟨fn1, stn1, hfn1, hsn1, hpcn1, hqn1, hrunn1⟩ := exec_ext5GetLimb 2 (by decide) (codeAt_head hcALGet) fn0 stn0 hpcn0 trivial hrunn0
      obtain ⟨fn2, stn2, hfn2, hsn2, hpcn2, hqn2, hrunn2⟩ := exec_emitStoreR0Abs (lt_ord_vf (by decide)) hcALSt7 fn1 stn1 hpcn1 trivial hrunn1
      have hmn2 : stn2.mem = memWrite stm3.mem (Hop3ProdRam.t 7) (GoldilocksExt5.embed (Goldilocks.ofNat lkp.args.size)) := by
        simp only [hqn2, hqn1, hqn0, hT6m3, ext5GetLimb, hc2M']
      have hInvN2 : B2StreamInv tape stn2.mem 16 _ :=
        b2StreamInv_congr_mem (m2 := stn2.mem) (fun a ha => by rw [hmn2, memWrite_ne (fun h => appAddr_not_b2StreamFootprint (by rw [h]; decide) ha)]) hInvm3
      obtain ⟨fn3, stn3, hfn3, hsn3, hpcn3, ⟨hSPn3, hBn3, hInvn3, hFrn3⟩, hrunn3⟩ :=
        exec_emitB2PushValAddr (pc := lkStart + 75) (addr := Hop3ProdRam.t 7) (pushValPc := pcs.pushValPc)
          (pushU32WordPc := pcs.pushU32WPc) (flushPc := pcs.flushPc) (pushBytePc := pcs.pushBytePc)
          (zeroPc := pcs.zeroPc) (feed8Pc := pcs.feed8Pc) (feed5Pc := pcs.feed5Pc) (sp := sp) (domId := 16)
          (lt_ord_vf (by decide)) (by clear * - hpcOrd; omega) hSubs.pushValOrd hSubs.pushUWOrd hSubs.pushBOrd
          hSubs.flushOrd hSubs.zeroOrd hSubs.feed8Ord hSubs.feed5Ord hspLo (by clear * - hspHi; omega)
          (by simp only [List.length_append, encU64_len_vf, encU32_len_vf]; clear * - hLen hLenJ hMulStep hMulLe; omega)
          hcALP hSubs.cPushVal hSubs.cPushUW hSubs.cPushB hSubs.cFlush hSubs.cZero hSubs.cFeed8 hSubs.cFeed5
          fn2 stn2 hpcn2 ⟨by rw [hmn2, memWrite_ne (by decide), hSPm3],
            by rw [hmn2, memWrite_ne (by decide)]
               exact b2h_ord_mono_vf (a := (st0.mem Ram.B2_NEXT_H).c0.toNat) (c := 208 + j * (312 + 104 * Hop3ProdRam.maxLkpArgs) + 104)
                 (d := 208 + c.graph.lookups.size * (312 + 104 * Hop3ProdRam.maxLkpArgs)) (e := 208)
                 (by clear * - hBm3'; omega) hhOrd' (by clear * - hMulB2Step hMulB2Le; dsimp only [Hop3ProdRam.maxLkpArgs] at *; omega),
            hInvN2⟩ hrunn2
      rw [hmn2, memWrite_same] at hInvn3; dsimp only [GoldilocksExt5.embed] at hInvn3
      rw [encFelt_ofNat_vf (lt_ord_vf (by dsimp only [lkp]; clear * - hArgBound; dsimp only [Hop3ProdRam.maxLkpArgs] at hArgBound; omega))] at hInvn3
      have hBn3' : (stn3.mem Ram.B2_NEXT_H).c0.toNat ≤ (st0.mem Ram.B2_NEXT_H).c0.toNat + 208 + j * (312 + 104 * Hop3ProdRam.maxLkpArgs) + 312 := by
        rw [hmn2, memWrite_ne (by decide)] at hBn3; clear * - hBm3' hBn3; omega
      -- `t[8] = arg_off`, `t[9] = 0`:
      obtain ⟨fo0, sto0, hfo0, hso0, hpco0, hqo0, hruno0⟩ := exec_emitLoadAbs (lt_ord_vf (by decide)) hcAOLd6 fn3 stn3 hpcn3 trivial hrunn3
      obtain ⟨fo1, sto1, hfo1, hso1, hpco1, hqo1, hruno1⟩ := exec_ext5GetLimb 1 (by decide) (codeAt_head hcAOGet) fo0 sto0 hpco0 trivial hruno0
      obtain ⟨fo2, sto2, hfo2, hso2, hpco2, hqo2, hruno2⟩ := exec_emitStoreR0Abs (lt_ord_vf (by decide)) hcAOSt8 fo1 sto1 hpco1 trivial hruno1
      obtain ⟨fo3, sto3, hfo3, hso3, hpco3, hqo3, hruno3⟩ := exec_moviNat 0 (codeAt_head hcAOM0) fo2 sto2 hpco2 trivial hruno2
      obtain ⟨fo4, sto4, hfo4, hso4, hpco4, hqo4, hruno4⟩ := exec_emitStoreR0Abs (lt_ord_vf (by decide)) hcAOSt9 fo3 sto3 hpco3 trivial hruno3
      have hT6n3 : stn3.mem (Hop3ProdRam.t 6) = lcell := by
        rw [hFrn3 _ (appAddr_not_b2PushWordFootprint hspHi (by decide)), hmn2, memWrite_ne (by decide), hT6m3]
      have hmo4 : sto4.mem = memWrite (memWrite stn3.mem (Hop3ProdRam.t 8) (GoldilocksExt5.embed (Goldilocks.ofNat argOff)))
          (Hop3ProdRam.t 9) (GoldilocksExt5.embed (Goldilocks.ofNat 0)) := by
        simp only [hqo4, hqo3, hqo2, hqo1, hqo0, hT6n3, ext5GetLimb, hc1M']
      -- Inner loop `p1_vh_lka` (`lkStart + 99 .. lkStart + 134`):
      let baseBytes := ((bs ++ Wire.encU64 c.graph.lookups.size ++ lkPref j) ++ Wire.encU32 lkp.multiplicity) ++ Wire.encU64 lkp.args.size
      have hLkpArgSz : lkp.args.size ≤ Hop3ProdRam.maxLkpArgs := by dsimp only [lkp]; clear * - hArgBound; omega
      have h104Lkp : 104 * lkp.args.size ≤ 104 * Hop3ProdRam.maxLkpArgs := Nat.mul_le_mul_left 104 hLkpArgSz
      obtain ⟨fA, stA, hfA, hsA, hpcA, ⟨hSPA, hBA0, hInvA, hFrA⟩, hrunA⟩ :=
        exec_p1VhLkpArgs (aStart := lkStart + 99) (sp := sp) (argOff := argOff) (args := lkp.args) (baseBytes := baseBytes)
          (by clear * - hpcOrd; omega) hspLo hspHi hArgBound
          (by simp only [baseBytes, List.length_append, encU64_len_vf, encU32_len_vf]; clear * - hLen hLenJ hMulStep hMulLe hLkpArgSz; dsimp only [Hop3ProdRam.maxLkpArgs] at *; omega)
          hSubs hcLkaGuard' hcLkaPush' hcLkaInc' fo4 sto4 hpco4
          ⟨by rw [hmo4, memWrite_ne (by decide), memWrite_ne (by decide), hSPn3],
           by rw [hmo4, memWrite_ne (by decide), memWrite_ne (by decide), hFrn3 _ (appAddr_not_b2PushWordFootprint hspHi (by decide)), hmn2, memWrite_same],
           by rw [hmo4, memWrite_ne (by decide), memWrite_same],
           by rw [hmo4, memWrite_same],
           fun k hk =>
             ⟨(hArgsOk k hk).1, by
               rw [hmo4, memWrite_ne (by unfold Hop3ProdRam.lkpArgs Hop3ProdRam.t Hop3ProdRam.tBase; omega),
                   memWrite_ne (by unfold Hop3ProdRam.lkpArgs Hop3ProdRam.t Hop3ProdRam.tBase; omega),
                   hFrn3 _ (appAddr_not_b2PushWordFootprint hspHi (by unfold Hop3ProdRam.lkpArgs StdRam.APP_BASE; omega)),
                   hmn2, memWrite_ne (by unfold Hop3ProdRam.lkpArgs Hop3ProdRam.t Hop3ProdRam.tBase; omega),
                   hAppM3 _ ⟨by right; unfold Hop3ProdRam.lkpArgs StdRam.APP_BASE; omega, by unfold Hop3ProdRam.lkpArgs Hop3ProdRam.t Hop3ProdRam.tBase; omega⟩,
                   hFrL _ ⟨by right; unfold Hop3ProdRam.lkpArgs StdRam.APP_BASE; omega, by unfold Hop3ProdRam.lkpArgs Hop3ProdRam.tBase; omega⟩]
               exact (hArgsOk k hk).2⟩,
           by rw [hmo4, memWrite_ne (by decide), memWrite_ne (by decide)]
              have hSumLe : (stn3.mem Ram.B2_NEXT_H).c0.toNat + 104 * lkp.args.size ≤
                  (st0.mem Ram.B2_NEXT_H).c0.toNat + (208 + c.graph.lookups.size * (312 + 104 * Hop3ProdRam.maxLkpArgs)) :=
                calc (stn3.mem Ram.B2_NEXT_H).c0.toNat + 104 * lkp.args.size
                  _ ≤ ((st0.mem Ram.B2_NEXT_H).c0.toNat + 208 + j * (312 + 104 * Hop3ProdRam.maxLkpArgs) + 312) + 104 * Hop3ProdRam.maxLkpArgs :=
                      Nat.add_le_add hBn3' h104Lkp
                  _ = (st0.mem Ram.B2_NEXT_H).c0.toNat + (208 + (j * (312 + 104 * Hop3ProdRam.maxLkpArgs) + (312 + 104 * Hop3ProdRam.maxLkpArgs))) := by
                      clear * -; omega
                  _ = (st0.mem Ram.B2_NEXT_H).c0.toNat + (208 + (j + 1) * (312 + 104 * Hop3ProdRam.maxLkpArgs)) := by
                      rw [← hMulB2Step]
                  _ ≤ (st0.mem Ram.B2_NEXT_H).c0.toNat + (208 + c.graph.lookups.size * (312 + 104 * Hop3ProdRam.maxLkpArgs)) :=
                      Nat.add_le_add_left (Nat.add_le_add_left hMulB2Le 208) _
              exact Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_left 8 hSumLe) 8) hhOrd',
           b2StreamInv_congr_mem (m2 := sto4.mem) (fun a ha => by
             rw [hmo4, memWrite_ne (fun h => appAddr_not_b2StreamFootprint (by rw [h]; decide) ha),
                 memWrite_ne (fun h => appAddr_not_b2StreamFootprint (by rw [h]; decide) ha)]) hInvn3⟩ hruno4
      have hBA : (stA.mem Ram.B2_NEXT_H).c0.toNat ≤ (st0.mem Ram.B2_NEXT_H).c0.toNat + 208 + (j + 1) * (312 + 104 * Hop3ProdRam.maxLkpArgs) := by
        rw [hmo4, memWrite_ne (by decide), memWrite_ne (by decide)] at hBA0
        clear * - hBn3' hBA0 hLkpArgSz hMulB2Step; dsimp only [Hop3ProdRam.maxLkpArgs] at *; omega
      -- Increment `t[5]`, `jmp lkStart + 37`:
      obtain ⟨ft0, stt0, hft0, hst0, hpct0, hqt0, hrunt0⟩ := exec_emitLoadAbs (lt_ord_vf (by decide)) hcLILd5 fA stA (by clear * - hpcA; omega) trivial hrunA
      obtain ⟨ft1, stt1, hft1, hst1, hpct1, hqt1, hrunt1⟩ := exec_addi 1 (codeAt_head hcLIAdd) ft0 stt0 hpct0 trivial hrunt0
      obtain ⟨ft2, stt2, hft2, hst2, hpct2, hqt2, hrunt2⟩ := exec_emitStoreR0Abs (lt_ord_vf (by decide)) hcLISt5 ft1 stt1 hpct1 trivial hrunt1
      obtain ⟨ft3, stt3, hft3, hst3, hpct3, hqt3, hrunt3⟩ := exec_jmp (pc := lkStart + 143) (target := lkStart + 37) (by clear * - hpcOrd; omega) (codeAt_head hcLIJmp) ft2 stt2 hpct2 trivial hrunt2
      have hKeep5 : ∀ a, VkSaved a → a ≠ Hop3ProdRam.t 6 → a ≠ Hop3ProdRam.t 7 → a ≠ Hop3ProdRam.t 8 → a ≠ Hop3ProdRam.t 9 →
          stA.mem a = st.mem a := fun a haApp ha6 ha7 ha8 ha9 => by
        rw [hFrA a ⟨haApp, ha9⟩, hmo4, memWrite_ne ha9, memWrite_ne ha8,
            hFrn3 a (VkSaved.not_word haApp), hmn2, memWrite_ne ha7, hAppM3 a ⟨haApp, ha6⟩]
      have hmt3 : stt3.mem = memWrite stA.mem (Hop3ProdRam.t 5) (GoldilocksExt5.embed (Goldilocks.ofNat (j + 1))) := by
        have ht5A : stA.mem (Hop3ProdRam.t 5) = GoldilocksExt5.embed (Goldilocks.ofNat j) := by
          rw [hKeep5 _ (by decide) (by decide) (by decide) (by decide) (by decide), hT5L]
        simp only [hqt3, hqt2, hqt1, hqt0, ht5A, GoldilocksExt5.embed, gl_add_ofNat_eq]
      have hLkSucc : bs ++ Wire.encU64 c.graph.lookups.size ++ lkPref (j + 1) = baseBytes ++ Wire.encMany Wire.encU32 lkp.args := by
        have htk : c.graph.lookups.toList.take (j + 1) = c.graph.lookups.toList.take j ++ [lkp] := by
          rw [List.take_succ_eq_append_getElem (by simp; exact hjLt)]; rfl
        simp only [lkPref, htk, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          v7LookupBytes, baseBytes, List.append_assoc]
      refine Or.inr ⟨ft3, stt3,
        by clear * - hfg0 hfg1 hfg2 hfg3 hfl0 hfl1 hfl2 hfl3 hfl4 hfl5 hfl6 hfl7 hfm0 hfm1 hfm2 hfm3 hfn0 hfn1 hfn2 hfn3 hfo0 hfo1 hfo2 hfo3 hfo4 hfA hft0 hft1 hft2 hft3; omega,
        by clear * - hsg0 hsg1 hsg2 hsg3 hsl0 hsl1 hsl2 hsl3 hsl4 hsl5 hsl6 hsl7 hsm0 hsm1 hsm2 hsm3 hsn0 hsn1 hsn2 hsn3 hso0 hso1 hso2 hso3 hso4 hsA hst0 hst1 hst2 hst3; omega,
        hpct3, ⟨j + 1, by clear * - hjLt; omega,
          by rw [hmt3, memWrite_ne (by decide), hSPA],
          by rw [hmt3, memWrite_ne (by decide), hKeep5 _ (by decide) (by decide) (by decide) (by decide) (by decide), hT3L],
          by rw [hmt3, memWrite_ne (by decide), hKeep5 _ (by decide) (by decide) (by decide) (by decide) (by decide), hT4L],
          by rw [hmt3, memWrite_same],
          by rw [hmt3, memWrite_ne (by decide)]; exact hBA,
          by rw [hLkSucc]; exact b2StreamInv_congr_mem (m2 := stt3.mem) (fun a ha => by rw [hmt3, memWrite_ne (fun h => appAddr_not_b2StreamFootprint (by rw [h]; decide) ha)]) hInvA,
          fun a ha => by
            have hne5 : a ≠ Hop3ProdRam.t 5 := fun h => ha.2 (by rw [h]; unfold Hop3ProdRam.t Hop3ProdRam.tBase; omega)
            have hne6 : a ≠ Hop3ProdRam.t 6 := fun h => ha.2 (by rw [h]; unfold Hop3ProdRam.t Hop3ProdRam.tBase; omega)
            have hne7 : a ≠ Hop3ProdRam.t 7 := fun h => ha.2 (by rw [h]; unfold Hop3ProdRam.t Hop3ProdRam.tBase; omega)
            have hne8 : a ≠ Hop3ProdRam.t 8 := fun h => ha.2 (by rw [h]; unfold Hop3ProdRam.t Hop3ProdRam.tBase; omega)
            have hne9 : a ≠ Hop3ProdRam.t 9 := fun h => ha.2 (by rw [h]; unfold Hop3ProdRam.t Hop3ProdRam.tBase; omega)
            rw [hmt3, memWrite_ne hne5, hKeep5 a ha.1 hne6 hne7 hne8 hne9, hFrL a ha]⟩,
        fun _ h => h, hrunt3⟩
  have hLInv0 : LInv sta6 :=
    ⟨0, Nat.zero_le _,
     by rw [hma6, memWrite_ne (by decide), hma4, memWrite_ne (by decide), hSP2],
     by rw [hma6, memWrite_ne (by decide), hma4, memWrite_ne (by decide), hFr2 _ (appAddr_not_b2PushWordFootprint hspHi (by decide)), hma1, memWrite_same],
     by rw [hma6, memWrite_ne (by decide), hma4, memWrite_same],
     by rw [hma6, memWrite_same],
     by rw [hma6, memWrite_ne (by decide), hma4, memWrite_ne (by decide)]; rw [hma1, memWrite_ne (by decide)] at hB2; clear * - hB2; omega,
     by simp only [lkPref, List.take_zero, List.flatMap_nil, List.append_nil]
        exact b2StreamInv_congr_mem (m2 := sta6.mem) (fun a ha => by
          rw [hma6, memWrite_ne (fun h => appAddr_not_b2StreamFootprint (by rw [h]; decide) ha),
              hma4, memWrite_ne (fun h => appAddr_not_b2StreamFootprint (by rw [h]; decide) ha)]) hInv2,
     fun a ha => by
       have hne3 : a ≠ Hop3ProdRam.t 3 := fun h => ha.2 (by rw [h]; unfold Hop3ProdRam.t Hop3ProdRam.tBase; omega)
       have hne4 : a ≠ Hop3ProdRam.t 4 := fun h => ha.2 (by rw [h]; unfold Hop3ProdRam.t Hop3ProdRam.tBase; omega)
       have hne5 : a ≠ Hop3ProdRam.t 5 := fun h => ha.2 (by rw [h]; unfold Hop3ProdRam.t Hop3ProdRam.tBase; omega)
       rw [hma6, memWrite_ne hne5, hma4, memWrite_ne hne4, hFr2 a (VkSaved.not_word ha.1), hma1, memWrite_ne hne3]⟩
  obtain ⟨fL, stL, hfL, hsL, hpcL, ⟨hSPL, hBL, hInvL, hFrL⟩, hrunL⟩ :=
    execLeadsS_while (prog := prog) (pubIo := pubIo) (memSize := memSize) (tape := tape)
      (pcLoop := lkStart + 37) (pcExit := lkStart + 144) LInv (fun _ s => LDone s) hLStep fa6 sta6 hpca6 hLInv0 hruna6
  have hTakeAll : lkPref c.graph.lookups.size = c.graph.lookups.toList.flatMap v7LookupBytes := by
    simp only [lkPref, List.take_of_length_le (by simp : c.graph.lookups.toList.length ≤ c.graph.lookups.size)]
  rw [hTakeAll] at hInvL
  exact ⟨fL, stL, by clear * - hfa0 hfa1 hfa2 hfa3 hfa4 hfa5 hfa6 hfL; omega,
    by clear * - hsa0 hsa1 hsa2 hsa3 hsa4 hsa5 hsa6 hsL; omega, hpcL, ⟨hSPL, hBL, hInvL, hFrL⟩, hrunL⟩

/-- `B2StreamInv` only reads `BLK_TOTAL_BYTES`, `BLK_IS_FIRST`, `BLK_DOM_OR_HPREV`, `BLK_WORD_IDX`,
`BLK_BYTE_IN_WORD`, `BLK_TMP`, `BLK_BYTE_MUL`, `BLK_CUR_LO`, `BLK_CUR_HI`, and `BLK_W + 0..15`
(never `ARG0`, `ARG1`, `RET0`, `B2_NEXT_H`, or app RAM `≥ 224`). -/
theorem b2StreamInv_congr_blk {tape : VmTape} {mem1 mem2 : Nat → GoldilocksExt5} {domId : Nat} {bs : List UInt8}
    (hAgree : ∀ a, (a = Ram.BLK_TOTAL_BYTES ∨ a = Ram.BLK_IS_FIRST ∨ a = Ram.BLK_DOM_OR_HPREV ∨
      a = Ram.BLK_WORD_IDX ∨ a = Ram.BLK_BYTE_IN_WORD ∨ a = Ram.BLK_TMP ∨ a = Ram.BLK_BYTE_MUL ∨
      a = Ram.BLK_CUR_LO ∨ a = Ram.BLK_CUR_HI ∨ (Ram.BLK_W ≤ a ∧ a < Ram.BLK_W + 16)) → mem2 a = mem1 a)
    (hInv : B2StreamInv tape mem1 domId bs) : B2StreamInv tape mem2 domId bs := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := hInv
  refine ⟨h1, h2,
    by rw [hAgree _ (Or.inl rfl)]; exact h3,
    by rw [hAgree _ (Or.inr (Or.inl rfl))]; exact h4,
    by rw [hAgree _ (Or.inr (Or.inr (Or.inl rfl)))]; exact h5,
    by rw [hAgree _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))]; exact h6,
    by rw [hAgree _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))]; exact h7,
    by rw [hAgree _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))]; exact h8,
    by rw [hAgree _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))]; exact h9,
    fun w hw => by
      have hw16 : w < 16 := by
        have hle : bs.length - 128 * b2NumFull bs.length ≤ 128 := (b2NumFull_le_rem bs.length).2
        omega
      rw [hAgree _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)))))))))]; exact h10 w hw,
    fun w hw1 hw2 => by
      rw [hAgree _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)))))))))]; exact h11 w hw1 hw2,
    by rw [hAgree _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))),
           hAgree _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))]
       exact h12⟩

/-- Per-circuit B2 handle budget upper bound (`≤ 420_000_000` handles per circuit -> `≤ 1.35e10` total across 32 circuits,
so `8 * (b2NextH + 1.4e10) + 8 < 2^64 - 2^32 + 1` with 100,000,000x headroom!). -/
def vhCircHandleBudget : Nat := 420000000

/-- **Certified Phase 1 `DOM_V7_VK` Preimage Hasher (`exec_emitPhase1VkHash`, `839` instrs, `3624..4463`):**
Given `Hop3Phase1MemInv st0.mem sys vkMeta`, ANY accepting execution of `emitPhase1VkHash`
streams the exact `v7VkDigestPreimage sys vkMeta` under `DOM_V7_VK = 16`, finalizes it,
and writes **`DigestLimbsAt st1.mem Hop3ProdRam.v7VkDig (v7VkDigest64 sys vkMeta)`** while
preserving `Hop3Phase1MemInv st1.mem sys vkMeta`, cell 42 and all app RAM outside `{t[0..9], v7VkDig[0..15]}`! -/
theorem exec_emitPhase1VkHash {pc sp : Nat} {pcs : Hop3B2SubPcs}
    {sys : System Goldilocks Digest64} {vkMeta : V7VkDigestMeta}
    (hpcOrd : pc + 839 < Goldilocks.order)
    (hspLo : Ram.CALL_STACK_BASE ≤ sp) (hspHi : sp + 6 < Ram.CALL_STACK_BASE + 32)
    (hSubs : Hop3B2SubsCode prog pcs)
    (hcode : CodeAt prog pc (emitPhase1VkHash pc pcs)) :
    ExecLeadsP prog pubIo memSize tape pc (pc + 839)
      (fun st =>
        st.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        8 * ((st.mem Ram.B2_NEXT_H).c0.toNat + 1000 + sys.circuits.size * vhCircHandleBudget + 26) + 8 < Goldilocks.order ∧
        Hop3Phase1MemInv st.mem sys vkMeta)
      (fun st0 st1 =>
        DigestLimbsAt st1.mem Hop3ProdRam.v7VkDig (v7VkDigest64 sys vkMeta) ∧
        Hop3Phase1MemInv st1.mem sys vkMeta ∧
        st1.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        (st1.mem Ram.B2_NEXT_H).c0.toNat ≤ (st0.mem Ram.B2_NEXT_H).c0.toNat + 1000 + sys.circuits.size * vhCircHandleBudget + 26 ∧
        MemAgreeOn (fun a => VhAppFrame a ∧ ¬ (Hop3ProdRam.v7VkDig ≤ a ∧ a < Hop3ProdRam.v7VkDig + 16)) st0.mem st1.mem) := by
  intro fuel st0 hpc ⟨hSP, hhOrd, hP1⟩ hrun0
  have hlen := emitPhase1VkHash_length pc pcs
  unfold emitPhase1VkHash at hcode hlen; dsimp only at hcode hlen
  have ⟨p7, hcFinBlk, l7⟩ := codeAt_peel_vf hcode hlen (nx := 630) (ny := 209) (by simp only [List.length_append, List.length_cons, List.length_nil, emitLoadAbs_len, emitStoreR0Abs_len, emitReadB2Digest64_len_vf])
  have ⟨p6, hcOuterInc, l6⟩ := codeAt_peel_vf p7 l7 (nx := 620) (ny := 10) (by simp only [List.length_append, List.length_cons, List.length_nil, emitLoadAbs_len, emitStoreR0Abs_len])
  have ⟨p5, hcLk, l5⟩ := codeAt_peel_vf p6 l6 (nx := 476) (ny := 144) (emitP1VhLookups_length _ _)
  have ⟨p4, hcZ, l4⟩ := codeAt_peel_vf p5 l5 (nx := 404) (ny := 72) (emitP1VhZeros_length _ _)
  have ⟨p3, hcNd, l3⟩ := codeAt_peel_vf p4 l4 (nx := 309) (ny := 95) (emitP1VhNodes_length _ _)
  have ⟨p2, hcCHdr, l2⟩ := codeAt_peel_vf p3 l3 (nx := 157) (ny := 152) (emitP1VhCircHeader_length _)
  have ⟨p1, hcS2w, l1⟩ := codeAt_peel_vf p2 l2 (nx := 51) (ny := 106) (emitP1VhS2wCc_length _ _)
  have ⟨hcHdr, hcOGuard, _⟩ := codeAt_peel_vf p1 l1 (nx := 43) (ny := 8) (by simp only [List.length_append, List.length_cons, List.length_nil, emitLoadAbs_len])
  clear hcode hlen p7 l7 p6 l6 p5 l5 p4 l4 p3 l3 p2 l2 p1 l1
  have hncLe : sys.circuits.size ≤ Hop3ProdRam.maxCirc := hP1.ncirc_le
  -- 1. Execute header (`pc .. pc + 43`):
  obtain ⟨fH, stH, hfH, hsH, hpcH, ⟨hSPH, hT0H, hBH, hInvH, hFrH⟩, hrunH⟩ :=
    exec_emitP1VhHeader (by clear * - hpcOrd; omega) hspLo hspHi hncLe hSubs hcHdr
      fuel st0 hpc ⟨hSP, hP1.mem_nCirc, by clear * - hhOrd; omega⟩ hrun0
  -- 2. Outer circuit loop (`pc + 43 .. pc + 630`):
  let hdrB : List UInt8 := Wire.encU64 5 ++ Wire.encU8 1 ++ Wire.encU64 3 ++ Wire.encU64 sys.circuits.size
  let circPref : Nat → List UInt8 := fun ci =>
    (List.range ci).flatMap fun i =>
      let c := sys.circuits.getD i default
      v7CircuitBytes c (vkMeta.lookupPrefixLens.getD i c.graph.nodes.size) (vkMeta.userMaxes.getD i 0)
  have hCircLenLe : ∀ ci (hci : ci < sys.circuits.size),
      (v7CircuitBytes (sys.circuits[ci]'hci)
        (vkMeta.lookupPrefixLens.getD ci (sys.circuits[ci]'hci).graph.nodes.size)
        (vkMeta.userMaxes.getD ci 0)).length ≤ 17000000 := by
    intro ci hci
    have hC := hP1.circuits_ok ci hci
    set c := sys.circuits[ci]'hci
    have hN : (c.graph.nodes.toList.flatMap v7NodeBytes).length ≤ 9 * c.graph.nodes.size := by
      have h1 : ∀ l : List (Node Goldilocks), (l.flatMap v7NodeBytes).length ≤ 9 * l.length := fun l => by
        induction l with | nil => simp | cons a t ih => simp only [List.flatMap_cons, List.length_append, List.length_cons]; have := v7NodeBytes_length_le a; omega
      simpa [Array.length_toList] using h1 c.graph.nodes.toList
    have hZ : (Wire.encMany Wire.encU32 c.graph.zeros).length = 4 * c.graph.zeros.size := by
      unfold Wire.encMany; rw [List.length_flatMap]
      have h1 : ∀ l : List Nat, (l.map fun x => (Wire.encU32 x).length).sum = 4 * l.length := fun l => by
        induction l with | nil => simp | cons _ t ih => simp only [List.map_cons, List.sum_cons, List.length_cons]; rw [ih, encU32_len_vf]; omega
      simpa [Array.length_toList] using h1 c.graph.zeros.toList
    have hL : (c.graph.lookups.toList.flatMap v7LookupBytes).length ≤ c.graph.lookups.size * (12 + 4 * Hop3ProdRam.maxLkpArgs) := by
      have h1 : ∀ (l : List Lookup), (∀ x ∈ l, x.args.size ≤ Hop3ProdRam.maxLkpArgs) →
          (l.flatMap v7LookupBytes).length ≤ l.length * (12 + 4 * Hop3ProdRam.maxLkpArgs) := fun l hl => by
        induction l with
        | nil => simp
        | cons a t ih =>
          simp only [List.flatMap_cons, List.length_append, List.length_cons]
          have ha := v7LookupBytes_length_le (hl a (List.mem_cons_self ..))
          have ht := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
          have hm : (t.length + 1) * (12 + 4 * Hop3ProdRam.maxLkpArgs) = t.length * (12 + 4 * Hop3ProdRam.maxLkpArgs) + (12 + 4 * Hop3ProdRam.maxLkpArgs) := Nat.succ_mul _ _
          omega
      have hall : ∀ x ∈ c.graph.lookups.toList, x.args.size ≤ Hop3ProdRam.maxLkpArgs := fun x hx => by
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
        exact lookupArgsTotalBound hC j (by simpa [Array.length_toList] using hj)
      simpa [Array.length_toList] using h1 c.graph.lookups.toList hall
    have hnb := hC.nodeOff_bound; have hzb := hC.zeroOff_bound; have hlb := hC.lkpOff_bound
    unfold v7CircuitBytes
    simp only [List.length_append, encU64_len_vf, encU32_len_vf, hZ]
    have hLkB : c.graph.lookups.size * (12 + 4 * Hop3ProdRam.maxLkpArgs) ≤ Hop3ProdRam.maxLookups * (12 + 4 * Hop3ProdRam.maxLkpArgs) :=
      Nat.mul_le_mul_right _ (by clear * - hlb; omega)
    unfold Hop3ProdRam.maxNodes Hop3ProdRam.maxZeros Hop3ProdRam.maxLookups Hop3ProdRam.maxLkpArgs at *
    omega
  have hCircPrefLen : ∀ ci ≤ sys.circuits.size, (circPref ci).length ≤ ci * 17000000 := by
    intro ci hci
    induction ci with
    | zero => simp [circPref]
    | succ ci ih =>
      have hgetD : sys.circuits.getD ci default = sys.circuits[ci]'(by omega) := by simp [Array.getD, show ci < sys.circuits.size by omega]
      have h1 := hCircLenLe ci (by omega)
      have h2 := ih (by omega)
      simp only [circPref, List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append, hgetD]
      have hm : (ci + 1) * 17000000 = ci * 17000000 + 17000000 := Nat.succ_mul _ _
      dsimp only [circPref] at h2; omega
  have ⟨og2, hcOGBeq, log2⟩ := codeAt_peel_vf hcOGuard (by simp only [List.length_append, List.length_cons, List.length_nil, emitLoadAbs_len]) (nx := 7) (ny := 1) rfl
  have ⟨og1, hcOGLd0, log1⟩ := codeAt_peel_vf og2 log2 (nx := 4) (ny := 3) (emitLoadAbs_len _)
  have ⟨hcOGLdNC, hcOGMv2, _⟩ := codeAt_peel_vf og1 log1 (nx := 3) (ny := 1) rfl
  have ⟨oi2, hcOIJmp, loi2⟩ := codeAt_peel_vf hcOuterInc (by simp only [List.length_append, List.length_cons, List.length_nil, emitLoadAbs_len, emitStoreR0Abs_len]) (nx := 9) (ny := 1) rfl
  have ⟨oi1, hcOISt0, loi1⟩ := codeAt_peel_vf oi2 loi2 (nx := 4) (ny := 5) (emitStoreR0Abs_len _)
  have ⟨hcOILd0, hcOIAdd, _⟩ := codeAt_peel_vf oi1 loi1 (nx := 3) (ny := 1) rfl
  let OInv : VmState → Prop := fun st =>
    ∃ ci : Nat, ci ≤ sys.circuits.size ∧
      st.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
      st.mem (Hop3ProdRam.t 0) = GoldilocksExt5.embed (Goldilocks.ofNat ci) ∧
      (st.mem Ram.B2_NEXT_H).c0.toNat ≤ (st0.mem Ram.B2_NEXT_H).c0.toNat + 1000 + ci * vhCircHandleBudget ∧
      B2StreamInv tape st.mem 16 (hdrB ++ circPref ci) ∧
      MemAgreeOn VhAppFrame st0.mem st.mem
  let ODone : VmState → Prop := fun st =>
    st.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
    (st.mem Ram.B2_NEXT_H).c0.toNat ≤ (st0.mem Ram.B2_NEXT_H).c0.toNat + 1000 + sys.circuits.size * vhCircHandleBudget ∧
    B2StreamInv tape st.mem 16 (hdrB ++ circPref sys.circuits.size) ∧
    MemAgreeOn VhAppFrame st0.mem st.mem
  have hOStep : ∀ (f : Nat) (st : VmState),
      st.pc = pc + 43 → OInv st →
      runMicroVmFuel prog pubIo memSize tape f st = some true →
      (∃ f' st', f' ≤ f ∧ st.step ≤ st'.step ∧ st'.pc = pc + 630 ∧ ODone st' ∧
        runMicroVmFuel prog pubIo memSize tape f' st' = some true) ∨
      (∃ f' st', f' < f ∧ st.step < st'.step ∧ st'.pc = pc + 43 ∧ OInv st' ∧
        (∀ stEnd, ODone stEnd → ODone stEnd) ∧
        runMicroVmFuel prog pubIo memSize tape f' st' = some true) := by
    intro f st hpcO ⟨ci, hciLe, hSPO, hT0O, hBO, hInvO, hFrO⟩ hrunO
    have hP1O : Hop3Phase1MemInv st.mem sys vkMeta :=
      hop3Phase1MemInv_congr (fun a ⟨h1, h2⟩ => hFrO a ⟨by right; unfold Hop3ProdRam.prepCommit StdRam.APP_BASE at *; omega, h2⟩) hP1
    obtain ⟨fg0, stg0, hfg0, hsg0, hpcg0, hqg0, hrung0⟩ := exec_emitLoadAbs (lt_ord_vf (by decide)) hcOGLdNC f st hpcO trivial hrunO
    obtain ⟨fg1, stg1, hfg1, hsg1, hpcg1, hqg1, hrung1⟩ := exec_movFromR0 2 (by decide) (codeAt_head hcOGMv2) fg0 stg0 hpcg0 trivial hrung0
    obtain ⟨fg2, stg2, hfg2, hsg2, hpcg2, hqg2, hrung2⟩ := exec_emitLoadAbs (lt_ord_vf (by decide)) hcOGLd0 fg1 stg1 hpcg1 trivial hrung1
    obtain ⟨fg3, stg3, hfg3, hsg3, hrung3, hbrO⟩ :=
      exec_beq_split (rs := 2) (target := pc + 630) (by decide) (by clear * - hpcOrd; omega) (codeAt_head hcOGBeq) hpcg2 hrung2
    have hmg2 : stg2.r0 = Goldilocks.ofNat ci ∧ stg2.r2 = Goldilocks.ofNat sys.circuits.size ∧ stg2.mem = st.mem := by
      rw [hqg2, hqg1, hqg0]; simp [VmState.setReg, hP1O.mem_nCirc, hT0O, GoldilocksExt5.embed]
    rcases hbrO with ⟨heq, hstg3⟩ | ⟨hne, hstg3⟩
    · simp only [VmState.getReg, hmg2.1, hmg2.2.1] at heq
      have hciEq : ci = sys.circuits.size := gl_ofNat_inj_of_lt
        (lt_ord_vf (by clear * - hciLe hncLe; dsimp only [Hop3ProdRam.maxCirc] at hncLe; omega))
        (lt_ord_vf (by clear * - hncLe; dsimp only [Hop3ProdRam.maxCirc] at hncLe; omega)) heq
      subst hciEq
      have hm3 : stg3.mem = st.mem := by rw [hstg3, hmg2.2.2]
      exact Or.inl ⟨fg3, stg3, by clear * - hfg0 hfg1 hfg2 hfg3; omega, by clear * - hsg0 hsg1 hsg2 hsg3; omega, by rw [hstg3],
        ⟨by rw [hm3, hSPO], by rw [hm3]; exact hBO, by rw [hm3]; exact hInvO, fun a ha => by rw [hm3, hFrO a ha]⟩, hrung3⟩
    · simp only [VmState.getReg, hmg2.1, hmg2.2.1] at hne
      have hciLt : ci < sys.circuits.size := by
        by_contra hge; have hEq : ci = sys.circuits.size := by clear * - hciLe hge; omega
        exact hne (by rw [hEq])
      have hciMax : ci < Hop3ProdRam.maxCirc := Nat.lt_of_lt_of_le hciLt hncLe
      have hm3 : stg3.mem = st.mem := by rw [hstg3, hmg2.2.2]
      have hC := hP1O.circuits_ok ci hciLt
      have hnb : hC.nodeOff + (sys.circuits[ci]'hciLt).graph.nodes.size ≤ Hop3ProdRam.maxNodes := hC.nodeOff_bound
      have hzb : hC.zeroOff + (sys.circuits[ci]'hciLt).graph.zeros.size ≤ Hop3ProdRam.maxZeros := hC.zeroOff_bound
      have hlb : hC.lkpOff + (sys.circuits[ci]'hciLt).graph.lookups.size ≤ Hop3ProdRam.maxLookups := hC.lkpOff_bound
      have hPrefB := hCircPrefLen ci hciLe
      have hHdrLen : hdrB.length = 25 := by simp only [hdrB, List.length_append, encU64_len_vf, encU8_len_vf]
      have hStepB2 : (ci + 1) * vhCircHandleBudget = ci * vhCircHandleBudget + vhCircHandleBudget := Nat.succ_mul _ _
      have hStepB2Le : (ci + 1) * vhCircHandleBudget ≤ sys.circuits.size * vhCircHandleBudget := Nat.mul_le_mul_right _ hciLt
      have hhOrdO : 8 * ((st0.mem Ram.B2_NEXT_H).c0.toNat + (1000 + sys.circuits.size * vhCircHandleBudget + 26)) + 8 < Goldilocks.order := by
        simpa only [Nat.add_assoc] using hhOrd
      -- 2a. `emitP1VhS2wCc` (`+51..+157`):
      obtain ⟨f1, st1, hf1, hs1, hpc1, ⟨hT1_1, hT2_1, hFr1⟩, hrun1⟩ :=
        exec_emitP1VhS2wCc (by clear * - hpcOrd; omega) hciMax hSubs hcS2w fg3 stg3 (by rw [hstg3]) ⟨by rw [hm3, hT0O], by rw [hm3]; exact hC⟩ hrung3
      have hKeep1 : ∀ a, VhAppFrame a → st1.mem a = st0.mem a := fun a ha => by
        rw [hFr1 a ⟨VkSaved.ne_arg ha.1,
            by clear * - ha; dsimp only [VhAppFrame, VkSaved, Ram.CONST_ONE, Ram.ARG1, StdRam.APP_BASE] at *; omega,
            by clear * - ha; dsimp only [VhAppFrame, VkSaved, Ram.CONST_ONE, Ram.RET0, StdRam.APP_BASE] at *; omega,
            fun h => ha.2 (by rw [h]; unfold Hop3ProdRam.t Hop3ProdRam.tBase; omega),
            fun h => ha.2 (by rw [h]; unfold Hop3ProdRam.t Hop3ProdRam.tBase; omega),
            fun h => ha.2 (by rw [h]; unfold Hop3ProdRam.t Hop3ProdRam.tBase; omega),
            fun h => ha.2 (by rw [h]; unfold Hop3ProdRam.t Hop3ProdRam.tBase; omega)⟩, hm3, hFrO a ha]
      have hInv1 : B2StreamInv tape st1.mem 16 (hdrB ++ circPref ci) :=
        b2StreamInv_congr_blk (fun a ha => by
          have hne : a ≠ Ram.ARG0 ∧ a ≠ Ram.ARG1 ∧ a ≠ Ram.RET0 ∧
              a ≠ Hop3ProdRam.t 1 ∧ a ≠ Hop3ProdRam.t 2 ∧ a ≠ Hop3ProdRam.t 3 ∧ a ≠ Hop3ProdRam.t 4 := by
            rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨h1, h2⟩
            · exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
            · exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
            · exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
            · exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
            · exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
            · exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
            · exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
            · exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
            · exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
            · refine ⟨by clear * - h1 h2; dsimp only [Ram.BLK_W, Ram.ARG0] at *; omega,
                by clear * - h1 h2; dsimp only [Ram.BLK_W, Ram.ARG1] at *; omega,
                by clear * - h1 h2; dsimp only [Ram.BLK_W, Ram.RET0] at *; omega,
                by clear * - h1 h2; dsimp only [Ram.BLK_W, Hop3ProdRam.t, Hop3ProdRam.tBase] at *; omega,
                by clear * - h1 h2; dsimp only [Ram.BLK_W, Hop3ProdRam.t, Hop3ProdRam.tBase] at *; omega,
                by clear * - h1 h2; dsimp only [Ram.BLK_W, Hop3ProdRam.t, Hop3ProdRam.tBase] at *; omega,
                by clear * - h1 h2; dsimp only [Ram.BLK_W, Hop3ProdRam.t, Hop3ProdRam.tBase] at *; omega⟩
          rw [hFr1 a hne, hm3]) hInvO
      have hSP1 : st1.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) := by
        rw [hFr1 Ram.SP ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩, hm3, hSPO]
      have hT0_1 : st1.mem (Hop3ProdRam.t 0) = GoldilocksExt5.embed (Goldilocks.ofNat ci) := by
        rw [hFr1 (Hop3ProdRam.t 0) ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩, hm3, hT0O]
      have hB1 : (st1.mem Ram.B2_NEXT_H).c0.toNat ≤ (st0.mem Ram.B2_NEXT_H).c0.toNat + 1000 + ci * vhCircHandleBudget := by
        rw [hFr1 Ram.B2_NEXT_H ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩, hm3]; exact hBO
      have hP1_1 : Hop3Phase1MemInv st1.mem sys vkMeta :=
        hop3Phase1MemInv_congr (fun a ⟨h1, h2⟩ => hKeep1 a ⟨by right; unfold Hop3ProdRam.prepCommit StdRam.APP_BASE at *; omega, h2⟩) hP1
      -- 2b. `emitP1VhCircHeader` (`+157..+309`):
      obtain ⟨f2, st2, hf2, hs2, hpc2, ⟨hSP2, hT3_2, ⟨hC2, hT4_2⟩, hB2, hInv2, hFr2⟩, hrun2⟩ :=
        exec_emitP1VhCircHeader (by clear * - hpcOrd; omega) hspLo hspHi hciMax
          (by simp only [List.length_append, hHdrLen]; clear * - hPrefB hciLt hncLe; dsimp only [Hop3ProdRam.maxCirc] at hncLe; omega)
          hSubs hcCHdr f1 st1 hpc1
          ⟨hSP1, hT0_1, hT1_1, hT2_1,
           b2h_ord_mono_vf (a := (st0.mem Ram.B2_NEXT_H).c0.toNat) (c := 1000 + ci * vhCircHandleBudget)
             (d := 1000 + sys.circuits.size * vhCircHandleBudget + 26) (e := 2400)
             (by clear * - hB1; omega) hhOrdO
             (by clear * - hStepB2 hStepB2Le; dsimp only [vhCircHandleBudget] at *; omega),
           hInv1, hP1_1.circuits_ok ci hciLt⟩ hrun1
      have hKeep2 : ∀ a, VhAppFrame a → st2.mem a = st0.mem a := fun a ha => by
        rw [hFr2 a ⟨ha.1, fun h => ha.2 (by rw [h]; unfold Hop3ProdRam.t Hop3ProdRam.tBase; omega),
            fun h => ha.2 (by rw [h]; unfold Hop3ProdRam.t Hop3ProdRam.tBase; omega)⟩, hKeep1 a ha]
      have hB2' : (st2.mem Ram.B2_NEXT_H).c0.toNat ≤ (st0.mem Ram.B2_NEXT_H).c0.toNat + 1000 + ci * vhCircHandleBudget + 2400 := by
        clear * - hB1 hB2; omega
      have hT0_2 : st2.mem (Hop3ProdRam.t 0) = GoldilocksExt5.embed (Goldilocks.ofNat ci) := by
        rw [hFr2 _ ⟨by decide, by decide, by decide⟩, hT0_1]
      -- 2c. `emitP1VhNodes` (`+309..+404`):
      have hC2_at2 : Hop3CircuitRamInv st2.mem sys.fri ci (sys.circuits[ci]'hciLt) (sys.preprocessedIndices.getD ci none)
          (vkMeta.lookupPrefixLens.getD ci (sys.circuits[ci]'hciLt).graph.nodes.size) (vkMeta.userMaxes.getD ci 0) :=
        (hop3Phase1MemInv_congr (fun a ⟨h1, h2⟩ => hKeep2 a ⟨by right; unfold Hop3ProdRam.prepCommit StdRam.APP_BASE at *; omega, h2⟩) hP1).circuits_ok ci hciLt
      have hOffEq : hC2_at2.nodeOff = hC2.nodeOff := by
        have h1 := hC2_at2.cm_nodeOff
        have h2 := hC2.cm_nodeOff
        rw [hFr2 _ ⟨by right; unfold Hop3ProdRam.circMeta StdRam.APP_BASE; omega,
            by unfold Hop3ProdRam.circMeta Hop3ProdRam.t Hop3ProdRam.tBase; omega,
            by unfold Hop3ProdRam.circMeta Hop3ProdRam.t Hop3ProdRam.tBase; omega⟩] at h1
        have h3 := congrArg GoldilocksExt5.c0 (h1.symm.trans h2)
        dsimp only [GoldilocksExt5.embed] at h3
        exact gl_ofNat_inj_of_lt
          (lt_ord_vf (by unfold Hop3CircuitRamInv.nodeOff; have := hC2_at2.nodeOff_bound; dsimp only [Hop3ProdRam.maxNodes] at this; omega))
          (lt_ord_vf (by unfold Hop3CircuitRamInv.nodeOff; have := hC2.nodeOff_bound; dsimp only [Hop3ProdRam.maxNodes] at this; omega)) h3
      have hNd240 : 240 * (sys.circuits[ci]'hciLt).graph.nodes.size ≤ 240 * Hop3ProdRam.maxNodes :=
        Nat.mul_le_mul_left 240 (by clear * - hnb; omega)
      have hBudNd : 2400 + 240 * Hop3ProdRam.maxNodes ≤ vhCircHandleBudget := by decide
      obtain ⟨f3, st3, hf3, hs3, hpc3, ⟨hSP3, hB3, hInv3, hFr3⟩, hrun3⟩ :=
        exec_emitP1VhNodes (by clear * - hpcOrd; omega) hspLo hspHi
          (by simp only [List.length_append, hHdrLen, encU64_len_vf, encU32_len_vf]; clear * - hPrefB hnb hciLt hncLe; dsimp only [Hop3ProdRam.maxNodes, Hop3ProdRam.maxCirc] at *; omega)
          hSubs hcNd f2 st2 hpc2
          ⟨hSP2, hT3_2, ⟨hC2_at2, by rw [hOffEq]; exact hT4_2⟩,
           by have hSumLe : (st2.mem Ram.B2_NEXT_H).c0.toNat + 240 * (sys.circuits[ci]'hciLt).graph.nodes.size ≤
                  (st0.mem Ram.B2_NEXT_H).c0.toNat + (1000 + sys.circuits.size * vhCircHandleBudget + 26) :=
                calc (st2.mem Ram.B2_NEXT_H).c0.toNat + 240 * (sys.circuits[ci]'hciLt).graph.nodes.size
                  _ ≤ ((st0.mem Ram.B2_NEXT_H).c0.toNat + 1000 + ci * vhCircHandleBudget + 2400) + 240 * Hop3ProdRam.maxNodes :=
                      Nat.add_le_add hB2' hNd240
                  _ ≤ (st0.mem Ram.B2_NEXT_H).c0.toNat + (1000 + (ci * vhCircHandleBudget + vhCircHandleBudget) + 26) := by
                      clear * - hBudNd; omega
                  _ = (st0.mem Ram.B2_NEXT_H).c0.toNat + (1000 + (ci + 1) * vhCircHandleBudget + 26) := by
                      rw [← hStepB2]
                  _ ≤ (st0.mem Ram.B2_NEXT_H).c0.toNat + (1000 + sys.circuits.size * vhCircHandleBudget + 26) :=
                      Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_left hStepB2Le 1000) 26) _
              exact Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_left 8 hSumLe) 8) hhOrdO,
           hInv2⟩ hrun2
      have hKeep3 : ∀ a, VhAppFrame a → st3.mem a = st0.mem a := fun a ha => by
        rw [hFr3 a ⟨ha.1, fun h => ha.2 (by rw [h]; unfold Hop3ProdRam.t Hop3ProdRam.tBase; omega),
            fun h => ha.2 (by rw [h]; unfold Hop3ProdRam.t Hop3ProdRam.tBase; omega),
            fun h => ha.2 (by rw [h]; unfold Hop3ProdRam.t Hop3ProdRam.tBase; omega)⟩, hKeep2 a ha]
      have hB3' : (st3.mem Ram.B2_NEXT_H).c0.toNat ≤ (st0.mem Ram.B2_NEXT_H).c0.toNat + 1000 + ci * vhCircHandleBudget + 2400 + 240 * Hop3ProdRam.maxNodes := by
        clear * - hB2' hB3 hnb; omega
      have hT0_3 : st3.mem (Hop3ProdRam.t 0) = GoldilocksExt5.embed (Goldilocks.ofNat ci) := by
        rw [hFr3 _ ⟨by decide, by decide, by decide, by decide⟩, hT0_2]
      have hNdFlatLen : ((sys.circuits[ci]'hciLt).graph.nodes.toList.flatMap v7NodeBytes).length ≤ 9 * Hop3ProdRam.maxNodes := by
        have h1 : ∀ l : List (Node Goldilocks), (l.flatMap v7NodeBytes).length ≤ 9 * l.length := fun l => by
          induction l with | nil => simp | cons a t ih => simp only [List.flatMap_cons, List.length_append, List.length_cons]; have := v7NodeBytes_length_le a; omega
        have h2 := h1 (sys.circuits[ci]'hciLt).graph.nodes.toList
        simp only [Array.length_toList] at h2; clear * - h2 hnb; omega
      -- 2d. `emitP1VhZeros` (`+404..+476`):
      obtain ⟨f4, st4, hf4, hs4, hpc4, ⟨hSP4, hB4, hInv4, hFr4⟩, hrun4⟩ :=
        exec_emitP1VhZeros (by clear * - hpcOrd; omega) hspLo hspHi hciMax
          (by simp only [List.length_append, hHdrLen, encU64_len_vf, encU32_len_vf]; clear * - hPrefB hNdFlatLen hzb hciLt hncLe; dsimp only [Hop3ProdRam.maxNodes, Hop3ProdRam.maxZeros, Hop3ProdRam.maxCirc] at *; omega)
          hSubs hcZ f3 st3 hpc3
          ⟨hSP3, hT0_3,
           by rw [Nat.add_assoc]; exact b2h_ord_mono_vf (a := (st0.mem Ram.B2_NEXT_H).c0.toNat)
                (c := 1000 + ci * vhCircHandleBudget + 2400 + 240 * Hop3ProdRam.maxNodes)
                (d := 1000 + sys.circuits.size * vhCircHandleBudget + 26)
                (e := 208 + 104 * (sys.circuits[ci]'hciLt).graph.zeros.size)
                (by clear * - hB3'; omega) hhOrdO
                (by clear * - hzb hStepB2 hStepB2Le; dsimp only [vhCircHandleBudget, Hop3ProdRam.maxNodes, Hop3ProdRam.maxZeros] at *; omega),
           hInv3, (hop3Phase1MemInv_congr (fun a ⟨h1, h2⟩ => hKeep3 a ⟨by right; unfold Hop3ProdRam.prepCommit StdRam.APP_BASE at *; omega, h2⟩) hP1).circuits_ok ci hciLt⟩ hrun3
      have hKeep4 : ∀ a, VhAppFrame a → st4.mem a = st0.mem a := fun a ha => by
        rw [hFr4 a ⟨ha.1, fun h => ha.2 (by rw [h]; unfold Hop3ProdRam.t Hop3ProdRam.tBase; omega),
            fun h => ha.2 (by rw [h]; unfold Hop3ProdRam.t Hop3ProdRam.tBase; omega),
            fun h => ha.2 (by rw [h]; unfold Hop3ProdRam.t Hop3ProdRam.tBase; omega)⟩, hKeep3 a ha]
      have hB4' : (st4.mem Ram.B2_NEXT_H).c0.toNat ≤ (st0.mem Ram.B2_NEXT_H).c0.toNat + 1000 + ci * vhCircHandleBudget + 2608 + 240 * Hop3ProdRam.maxNodes + 104 * Hop3ProdRam.maxZeros := by
        clear * - hB3' hB4 hzb; omega
      have hT0_4 : st4.mem (Hop3ProdRam.t 0) = GoldilocksExt5.embed (Goldilocks.ofNat ci) := by
        rw [hFr4 _ ⟨by decide, by decide, by decide, by decide⟩, hT0_3]
      have hZEncLen : (Wire.encMany Wire.encU32 (sys.circuits[ci]'hciLt).graph.zeros).length ≤ 4 * Hop3ProdRam.maxZeros := by
        unfold Wire.encMany; rw [List.length_flatMap]
        have h1 : ∀ l : List Nat, (l.map fun x => (Wire.encU32 x).length).sum = 4 * l.length := fun l => by
          induction l with | nil => simp | cons _ t ih => simp only [List.map_cons, List.sum_cons, List.length_cons]; rw [ih, encU32_len_vf]; omega
        rw [h1, Array.length_toList]; clear * - hzb; omega
      -- 2e. `emitP1VhLookups` (`+476..+620`):
      have hLkMulLe : (sys.circuits[ci]'hciLt).graph.lookups.size * (12 + 4 * Hop3ProdRam.maxLkpArgs) ≤ Hop3ProdRam.maxLookups * (12 + 4 * Hop3ProdRam.maxLkpArgs) :=
        Nat.mul_le_mul_right _ (by clear * - hlb; omega)
      have hLkB2Le : (sys.circuits[ci]'hciLt).graph.lookups.size * (312 + 104 * Hop3ProdRam.maxLkpArgs) ≤ Hop3ProdRam.maxLookups * (312 + 104 * Hop3ProdRam.maxLkpArgs) :=
        Nat.mul_le_mul_right _ (by clear * - hlb; omega)
      obtain ⟨f5, st5, hf5, hs5, hpc5, ⟨hSP5, hB5, hInv5, hFr5⟩, hrun5⟩ :=
        exec_emitP1VhLookups (by clear * - hpcOrd; omega) hspLo hspHi hciMax
          (by simp only [List.length_append, hHdrLen, encU64_len_vf, encU32_len_vf]; clear * - hPrefB hNdFlatLen hZEncLen hLkMulLe hciLt hncLe
              dsimp only [Hop3ProdRam.maxNodes, Hop3ProdRam.maxZeros, Hop3ProdRam.maxLookups, Hop3ProdRam.maxLkpArgs, Hop3ProdRam.maxCirc] at *; omega)
          hSubs hcLk f4 st4 hpc4
          ⟨hSP4, hT0_4,
           by rw [Nat.add_assoc]; exact b2h_ord_mono_vf (a := (st0.mem Ram.B2_NEXT_H).c0.toNat)
                (c := 1000 + ci * vhCircHandleBudget + 2608 + 240 * Hop3ProdRam.maxNodes + 104 * Hop3ProdRam.maxZeros)
                (d := 1000 + sys.circuits.size * vhCircHandleBudget + 26)
                (e := 208 + (sys.circuits[ci]'hciLt).graph.lookups.size * (312 + 104 * Hop3ProdRam.maxLkpArgs))
                (by clear * - hB4'; omega) hhOrdO
                (by clear * - hLkB2Le hStepB2 hStepB2Le
                    dsimp only [vhCircHandleBudget, Hop3ProdRam.maxNodes, Hop3ProdRam.maxZeros, Hop3ProdRam.maxLookups, Hop3ProdRam.maxLkpArgs] at *; omega),
           hInv4, (hop3Phase1MemInv_congr (fun a ⟨h1, h2⟩ => hKeep4 a ⟨by right; unfold Hop3ProdRam.prepCommit StdRam.APP_BASE at *; omega, h2⟩) hP1).circuits_ok ci hciLt⟩ hrun4
      have hKeep5 : ∀ a, VhAppFrame a → st5.mem a = st0.mem a := fun a ha => by
        rw [hFr5 a ⟨ha.1, fun ⟨h1, h2⟩ => ha.2 ⟨by clear * - h1; omega, h2⟩⟩, hKeep4 a ha]
      have hB5' : (st5.mem Ram.B2_NEXT_H).c0.toNat ≤ (st0.mem Ram.B2_NEXT_H).c0.toNat + 1000 + (ci + 1) * vhCircHandleBudget := by
        clear * - hB4' hB5 hLkB2Le hStepB2
        dsimp only [vhCircHandleBudget, Hop3ProdRam.maxNodes, Hop3ProdRam.maxZeros, Hop3ProdRam.maxLookups, Hop3ProdRam.maxLkpArgs] at *; omega
      have hT0_5 : st5.mem (Hop3ProdRam.t 0) = GoldilocksExt5.embed (Goldilocks.ofNat ci) := by
        rw [hFr5 _ ⟨by decide, by unfold Hop3ProdRam.t Hop3ProdRam.tBase; omega⟩, hT0_4]
      -- 2f. Increment `t[0]`, `jmp pc + 43`:
      obtain ⟨fi0, sti0, hfi0, hsi0, hpci0, hqi0, hruni0⟩ := exec_emitLoadAbs (lt_ord_vf (by decide)) hcOILd0 f5 st5 hpc5 trivial hrun5
      obtain ⟨fi1, sti1, hfi1, hsi1, hpci1, hqi1, hruni1⟩ := exec_addi 1 (codeAt_head hcOIAdd) fi0 sti0 hpci0 trivial hruni0
      obtain ⟨fi2, sti2, hfi2, hsi2, hpci2, hqi2, hruni2⟩ := exec_emitStoreR0Abs (lt_ord_vf (by decide)) hcOISt0 fi1 sti1 hpci1 trivial hruni1
      obtain ⟨fi3, sti3, hfi3, hsi3, hpci3, hqi3, hruni3⟩ := exec_jmp (pc := pc + 629) (target := pc + 43) (by clear * - hpcOrd; omega) (codeAt_head hcOIJmp) fi2 sti2 hpci2 trivial hruni2
      have hmi3 : sti3.mem = memWrite st5.mem (Hop3ProdRam.t 0) (GoldilocksExt5.embed (Goldilocks.ofNat (ci + 1))) := by
        simp only [hqi3, hqi2, hqi1, hqi0, hT0_5, GoldilocksExt5.embed, gl_add_ofNat_eq]
      have hCircSucc : hdrB ++ circPref (ci + 1) =
          ((((hdrB ++ circPref ci) ++
            (Wire.encU64 (sys.circuits[ci]'hciLt).mainWidth ++ Wire.encU64 (sys.circuits[ci]'hciLt).preprocessedWidth ++ Wire.encU64 (sys.circuits[ci]'hciLt).preprocessedHeight ++
             Wire.encU64 (sys.circuits[ci]'hciLt).graph.lookups.size ++ Wire.encU64 (sys.circuits[ci]'hciLt).stage2Width ++ Wire.encU64 20 ++
             Wire.encU64 (sys.circuits[ci]'hciLt).lookupGroupSize ++ Wire.encU64 (sys.circuits[ci]'hciLt).constraintCount ++ Wire.encU64 (sys.circuits[ci]'hciLt).maxConstraintDegree ++
             Wire.encU64 (vkMeta.lookupPrefixLens.getD ci (sys.circuits[ci]'hciLt).graph.nodes.size) ++ Wire.encU32 (vkMeta.userMaxes.getD ci 0) ++
             Wire.encU64 (sys.circuits[ci]'hciLt).graph.nodes.size)) ++
           (sys.circuits[ci]'hciLt).graph.nodes.toList.flatMap v7NodeBytes) ++
          Wire.encU64 (sys.circuits[ci]'hciLt).graph.zeros.size ++ Wire.encMany Wire.encU32 (sys.circuits[ci]'hciLt).graph.zeros) ++
         Wire.encU64 (sys.circuits[ci]'hciLt).graph.lookups.size ++ (sys.circuits[ci]'hciLt).graph.lookups.toList.flatMap v7LookupBytes := by
        have hgetD : sys.circuits.getD ci default = sys.circuits[ci]'hciLt := by simp [Array.getD, hciLt]
        simp only [circPref, List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          hgetD, v7CircuitBytes, List.append_assoc]
      refine Or.inr ⟨fi3, sti3,
        by clear * - hfg0 hfg1 hfg2 hfg3 hf1 hf2 hf3 hf4 hf5 hfi0 hfi1 hfi2 hfi3; omega,
        by clear * - hsg0 hsg1 hsg2 hsg3 hs1 hs2 hs3 hs4 hs5 hsi0 hsi1 hsi2 hsi3; omega,
        hpci3, ⟨ci + 1, by clear * - hciLt; omega,
          by rw [hmi3, memWrite_ne (by decide), hSP5],
          by rw [hmi3, memWrite_same],
          by rw [hmi3, memWrite_ne (by decide)]; exact hB5',
          by rw [hCircSucc]; exact b2StreamInv_congr_mem (m2 := sti3.mem) (fun a ha => by
               rw [hmi3, memWrite_ne (fun h => appAddr_not_b2StreamFootprint (by rw [h]; decide) ha)]) hInv5,
          fun a ha => by
            have hne0 : a ≠ Hop3ProdRam.t 0 := fun h => ha.2 (by rw [h]; unfold Hop3ProdRam.t Hop3ProdRam.tBase; omega)
            rw [hmi3, memWrite_ne hne0, hKeep5 a ha]⟩, fun _ h => h, hruni3⟩
  have hOInv0 : OInv stH :=
    ⟨0, Nat.zero_le _, hSPH, hT0H, by clear * - hBH; omega,
     by simp only [circPref, List.range_zero, List.flatMap_nil, List.append_nil]; exact hInvH,
     fun a ha => hFrH a ⟨ha.1, fun h => ha.2 (by rw [h]; unfold Hop3ProdRam.t Hop3ProdRam.tBase; omega)⟩⟩
  obtain ⟨fO, stO, hfO, hsO, hpcO, ⟨hSPO, hBO, hInvO, hFrO⟩, hrunO⟩ :=
    execLeadsS_while (prog := prog) (pubIo := pubIo) (memSize := memSize) (tape := tape)
      (pcLoop := pc + 43) (pcExit := pc + 630) OInv (fun _ s => ODone s) hOStep fH stH hpcH hOInv0 hrunH
  -- 3. `sub_b2_finalize` + `emitReadB2Digest64 (t[0]) v7VkDig` (`pc + 630 .. pc + 839`):
  have ⟨fb2, hcReadDig, lfb2⟩ := codeAt_peel_vf hcFinBlk (by simp only [List.length_append, List.length_cons, List.length_nil, emitLoadAbs_len, emitStoreR0Abs_len, emitReadB2Digest64_len_vf]) (nx := 9) (ny := 200) (emitReadB2Digest64_len_vf _ _)
  have ⟨fb1, hcFinSt, lfb1⟩ := codeAt_peel_vf fb2 lfb2 (nx := 4) (ny := 5) (emitStoreR0Abs_len _)
  have ⟨hcFinJal, hcFinLd, _⟩ := codeAt_peel_vf fb1 lfb1 (nx := 1) (ny := 3) (emitLoadAbs_len _)
  have hPreEq : (v7VkDigestPreimage sys vkMeta).data.toList = hdrB ++ circPref sys.circuits.size := by
    simpa only [hdrB, circPref, List.append_assoc] using v7VkDigestPreimage_eq_range sys vkMeta
  rw [← hPreEq] at hInvO
  obtain ⟨fr0, str0, hfr0, hsr0, hpcr0, hqr0, hrunr0⟩ :=
    exec_jal (pc := pc + 630) (by clear * - hSubs; have := hSubs.finOrd; omega) (codeAt_head hcFinJal) fO stO hpcO trivial hrunO
  obtain ⟨fr1, str1, hfr1, hsr1, hpcr1, ⟨hDigFin, hSPFin, hBFin, hFrFin⟩, hrunr1⟩ :=
    exec_subB2Finalize (pc := pcs.finPc) (flushPc := pcs.flushPc) (feed5Pc := pcs.feed5Pc)
      (feed8Pc := pcs.feed8Pc) (zeroBlkPc := pcs.zeroPc) (retPc := pc + 631) (sp := sp) (domId := 16)
      (bs := (v7VkDigestPreimage sys vkMeta).data.toList)
      (by clear * - hpcOrd; omega) hSubs.finOrd hSubs.flushOrd hSubs.feed5Ord hSubs.feed8Ord hSubs.zeroOrd
      hspLo (by clear * - hspHi; omega) hSubs.cFeed5 hSubs.cFeed8 hSubs.cZero hSubs.cFlush hSubs.cFin
      fr0 str0 hpcr0 ⟨by simp only [hqr0], by simp only [hqr0, hSPO],
        by simp only [hqr0]
           exact Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_left 8 (by clear * - hBO; omega)) 8) hhOrd,
        by simp only [hqr0]; exact hInvO⟩ hrunr0
  obtain ⟨fr2, str2, hfr2, hsr2, hpcr2, hqr2, hrunr2⟩ := exec_emitLoadAbs (lt_ord_vf (by decide)) hcFinLd fr1 str1 hpcr1 trivial hrunr1
  obtain ⟨fr3, str3, hfr3, hsr3, hpcr3, hqr3, hrunr3⟩ := exec_emitStoreR0Abs (lt_ord_vf (by decide)) hcFinSt fr2 str2 hpcr2 trivial hrunr2
  have hmr3 : str3.mem = memWrite str1.mem (Hop3ProdRam.t 0) (GoldilocksExt5.embed (str1.mem Ram.RET0).c0) := by simp only [hqr3, hqr2]
  obtain ⟨fr4, str4, hfr4, hsr4, hpcr4, ⟨hDigAt, hFr4⟩, hrunr4⟩ :=
    exec_emitReadB2Digest64 (pc := pc + 639) (hAddr := Hop3ProdRam.t 0) (dstBase := Hop3ProdRam.v7VkDig)
      (lt_ord_vf (by decide)) (by decide) (lt_ord_vf (by decide)) ⟨by decide, by unfold Hop3ProdRam.v7VkDig Hop3ProdRam.t Hop3ProdRam.tBase; omega⟩
      hcReadDig fr3 str3 hpcr3 trivial hrunr3
  rw [hmr3, memWrite_same] at hDigAt
  dsimp only [GoldilocksExt5.embed] at hDigAt
  rw [hDigFin] at hDigAt
  have hDigEq : Blake2b.hashWithInit (blake2bDomainH0 16) ⟨(v7VkDigestPreimage sys vkMeta).data.toList.toArray⟩ =
      v7VkDigest64 sys vkMeta := by
    unfold v7VkDigest64 Blake2bDomain.hashBytes
    rw [blake2bDomainH0_v7Vk_vf]
  rw [hDigEq] at hDigAt
  have hAppFin : MemAgreeOn (fun a => VhAppFrame a ∧ ¬ (Hop3ProdRam.v7VkDig ≤ a ∧ a < Hop3ProdRam.v7VkDig + 16)) st0.mem str4.mem := by
    intro a ⟨haVh, haDig⟩
    have hneT0 : a ≠ Hop3ProdRam.t 0 := fun h => haVh.2 (by rw [h]; unfold Hop3ProdRam.t Hop3ProdRam.tBase; omega)
    rw [hFr4 a ⟨by clear * - haVh; dsimp only [VhAppFrame, VkSaved, Ram.CONST_ONE, Ram.SCRATCH0, StdRam.APP_BASE] at *; omega, haDig⟩,
        hmr3, memWrite_ne hneT0,
        hFrFin a ⟨VkSaved.ne_sp haVh.1,
          VkSaved.not_stream haVh.1,
          fun ⟨h1, h2⟩ => VkSaved.not_stack haVh.1 ⟨by clear * - hspLo h1; omega, h2⟩⟩]
    simp only [hqr0, hFrO a haVh]
  have hP1Out : Hop3Phase1MemInv str4.mem sys vkMeta :=
    hop3Phase1MemInv_congr (fun a ⟨h1, h2⟩ =>
      hAppFin a ⟨⟨by right; unfold Hop3ProdRam.prepCommit StdRam.APP_BASE at *; omega, h2⟩,
        fun ⟨_, hlt⟩ => by unfold Hop3ProdRam.prepCommit Hop3ProdRam.v7VkDig at *; omega⟩) hP1
  refine ⟨fr4, str4,
    by clear * - hfH hfO hfr0 hfr1 hfr2 hfr3 hfr4; omega,
    by clear * - hsH hsO hsr0 hsr1 hsr2 hsr3 hsr4; omega,
    by clear * - hpcr4; omega,
    ⟨hDigAt, hP1Out,
     by rw [hFr4 Ram.SP ⟨by decide, by unfold Hop3ProdRam.v7VkDig Ram.SP; omega⟩, hmr3, memWrite_ne (by decide), hSPFin]; simp only [hqr0, hSPO],
     by rw [hFr4 Ram.B2_NEXT_H ⟨by decide, by unfold Hop3ProdRam.v7VkDig Ram.B2_NEXT_H; omega⟩, hmr3, memWrite_ne (by decide), hBFin]
        simp only [hqr0]; clear * - hBO; omega,
     hAppFin⟩, hrunr4⟩

/-- **Certified Combined Phase 1 `DOM_V7_VK` + Option 1A `DOM_V7_VK_AUTH` (`1217` instrs, `3624..4841`):**
Composes `exec_emitPhase1VkHash` (`3624..4463`) and `exec_emitPhase1VkAuth` (`4463..4841`),
proving unconditionally that ANY accepting execution starting from `Hop3Phase1MemInv st0.mem sys vkMeta`
and `DigestLimbsAt st0.mem pubInnerVk innerVk` satisfies:
1. **`v7VkAuthDigest64 sys vkMeta = innerVk`**,
2. **`DigestLimbsAt st1.mem v7VkDig (v7VkDigest64 sys vkMeta)`**,
3. **`Hop3Phase1MemInv st1.mem sys vkMeta`** and preservation of `Ram.CONST_ONE` for Phase 2. -/
theorem exec_emitPhase1VkHashAndAuth {pc sp : Nat} {pcs : Hop3B2SubPcs}
    {sys : System Goldilocks Digest64} {vkMeta : V7VkDigestMeta} {innerVk : Digest64}
    (hpcOrd : pc + 1217 < Goldilocks.order)
    (hspLo : Ram.CALL_STACK_BASE ≤ sp) (hspHi : sp + 6 < Ram.CALL_STACK_BASE + 32)
    (hSubs : Hop3B2SubsCode prog pcs)
    (hHash : CodeAt prog pc (emitPhase1VkHash pc pcs))
    (hAuth : CodeAt prog (pc + 839) (emitPhase1VkAuth (pc + 839) pcs)) :
    ExecLeadsP prog pubIo memSize tape pc (pc + 1217)
      (fun st =>
        st.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        8 * ((st.mem Ram.B2_NEXT_H).c0.toNat + 28000 + sys.circuits.size * vhCircHandleBudget) + 8 < Goldilocks.order ∧
        Hop3Phase1MemInv st.mem sys vkMeta ∧
        DigestLimbsAt st.mem Hop3ProdRam.pubInnerVk innerVk)
      (fun st0 st1 =>
        v7VkAuthDigest64 sys vkMeta = innerVk ∧
        DigestLimbsAt st1.mem Hop3ProdRam.v7VkDig (v7VkDigest64 sys vkMeta) ∧
        Hop3Phase1MemInv st1.mem sys vkMeta ∧
        st1.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        (st1.mem Ram.B2_NEXT_H).c0.toNat ≤ (st0.mem Ram.B2_NEXT_H).c0.toNat + 28000 + sys.circuits.size * vhCircHandleBudget ∧
        MemAgreeOn (fun a => VhAppFrame a ∧ ¬ (Hop3ProdRam.v7VkDig ≤ a ∧ a < Hop3ProdRam.v7VkDig + 16)) st0.mem st1.mem) := by
  intro fuel st0 hpc ⟨hSP, hhOrd, hP1, hInnerVk⟩ hrun0
  obtain ⟨f1, st1, hf1, hs1, hpc1, ⟨hVkDig1, hP1_1, hSP1, hB1, hFr1⟩, hrun1⟩ :=
    exec_emitPhase1VkHash (pc := pc) (sp := sp) (pcs := pcs) (sys := sys) (vkMeta := vkMeta)
      (by clear * - hpcOrd; omega) hspLo hspHi hSubs hHash fuel st0 hpc
      ⟨hSP, by clear * - hhOrd; omega, hP1⟩ hrun0
  have hInner1 : DigestLimbsAt st1.mem Hop3ProdRam.pubInnerVk innerVk := fun w hw => by
    have h0 := hFr1 (Hop3ProdRam.pubInnerVk + 2 * w)
      ⟨⟨by right; unfold Hop3ProdRam.pubInnerVk StdRam.APP_BASE; omega,
        by unfold Hop3ProdRam.pubInnerVk Hop3ProdRam.tBase; omega⟩,
       by unfold Hop3ProdRam.pubInnerVk Hop3ProdRam.v7VkDig; omega⟩
    have h1 := hFr1 (Hop3ProdRam.pubInnerVk + 2 * w + 1)
      ⟨⟨by right; unfold Hop3ProdRam.pubInnerVk StdRam.APP_BASE; omega,
        by unfold Hop3ProdRam.pubInnerVk Hop3ProdRam.tBase; omega⟩,
       by unfold Hop3ProdRam.pubInnerVk Hop3ProdRam.v7VkDig; omega⟩
    rw [h0, h1]; exact hInnerVk w hw
  obtain ⟨f2, st2, hf2, hs2, hpc2, ⟨hAuthEq, hSP2, hB2, hFr2⟩, hrun2⟩ :=
    exec_emitPhase1VkAuth (pc := pc + 839) (sp := sp) (pcs := pcs)
      (sys := sys) (vkMeta := vkMeta) (vkDig := v7VkDigest64 sys vkMeta) (innerVk := innerVk)
      (by clear * - hpcOrd; omega) hspLo hspHi hSubs hAuth f1 st1 hpc1
      ⟨hSP1, by clear * - hhOrd hB1; omega, hP1_1, hVkDig1, hInner1⟩ hrun1
  have hVkDig2 : DigestLimbsAt st2.mem Hop3ProdRam.v7VkDig (v7VkDigest64 sys vkMeta) := fun w hw => by
    rw [hFr2 _ ⟨by right; unfold Hop3ProdRam.v7VkDig StdRam.APP_BASE; omega,
                by unfold Hop3ProdRam.v7VkDig Hop3ProdRam.t Hop3ProdRam.tBase; omega⟩,
        hFr2 _ ⟨by right; unfold Hop3ProdRam.v7VkDig StdRam.APP_BASE; omega,
                by unfold Hop3ProdRam.v7VkDig Hop3ProdRam.t Hop3ProdRam.tBase; omega⟩]
    exact hVkDig1 w hw
  have hP1_2 : Hop3Phase1MemInv st2.mem sys vkMeta :=
    hop3Phase1MemInv_congr (fun a ⟨h1, h2⟩ =>
      hFr2 a ⟨by right; unfold Hop3ProdRam.prepCommit StdRam.APP_BASE at *; omega,
              fun h => h2 (by rw [h]; unfold Hop3ProdRam.t Hop3ProdRam.tBase; omega)⟩) hP1_1
  refine ⟨f2, st2, by clear * - hf1 hf2; omega, by clear * - hs1 hs2; omega, by clear * - hpc2; omega,
    ⟨hAuthEq, hVkDig2, hP1_2, hSP2, by clear * - hB1 hB2; omega, fun a ⟨haVh, haDig⟩ => by
      rw [hFr2 a ⟨haVh.1, fun h => haVh.2 (by rw [h]; unfold Hop3ProdRam.t Hop3ProdRam.tBase; omega)⟩,
          hFr1 a ⟨haVh, haDig⟩]⟩, hrun2⟩

/-- Read the preserved constant cell directly from either VK hash result.
The caller can supply any initial contents for this cell. -/
theorem vkHashFrame_constOne {m₀ m₁ : Nat → GoldilocksExt5}
    (frame : MemAgreeOn (fun a => VhAppFrame a ∧
      ¬ (Hop3ProdRam.v7VkDig ≤ a ∧ a < Hop3ProdRam.v7VkDig + 16)) m₀ m₁) :
    m₁ Ram.CONST_ONE = m₀ Ram.CONST_ONE :=
  frame _ ⟨⟨Or.inl rfl, by decide⟩, by decide⟩

end VkHashFinalProofs

end Cryptix.CertiWHIR.Exec.Hop3Rom

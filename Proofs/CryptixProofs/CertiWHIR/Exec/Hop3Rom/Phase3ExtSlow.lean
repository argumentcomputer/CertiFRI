import CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3Observe

/-! # Slow extension-element write to the Hop 3 absorb stream

The unaligned path saves the complete extension in S11 before the first
call can overwrite ARG0. The five calls therefore read the original limbs
in order, even when a call flushes the current block.
-/

set_option autoImplicit false

namespace Cryptix.CertiWHIR.Exec.Hop3Rom

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Blake2b
open Cryptix.CertiFRI.P3.V7 Cryptix.CertiWHIR.Blake2b512Air
open Cryptix.CertiWHIR.Hop4Air Cryptix.CertiWHIR.Hop3Air
open Cryptix.CertiWHIR.Exec.Ext5AirSound Cryptix.CertiWHIR.Exec.Hop4AirSound
open ProductionRom (b2)
open private Observe.moveArg move_arg from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3Observe
open private DigestHandle.retain DigestHandle.untouched
  from CryptixProofs.CertiWHIR.Exec.Hop3Rom.PushDigestHandle

namespace ExtSlow

variable {prog : Array VmInstr} {pubIo : PubIoMap} {memSize : Nat} {tape : VmTape}
  {pc sp ret domId : Nat} {bs : List UInt8} {v : GoldilocksExt5}

private abbrev Mem := Nat → GoldilocksExt5
private abbrev cell (n : Nat) := GoldilocksExt5.embed (Goldilocks.ofNat n)
private abbrev handle (m : Mem) := (m Ram.B2_NEXT_H).c0.toNat

private def entry := emitPushRa ++ Observe.moveArg Ram.ARG0 StdRam.S11

private def limb (i : Nat) := emitSetReg 1 0 ++
  [insLoadMem StdRam.S11, insExt5GetLimb i, insExt5FromR0, insStoreMem Ram.ARG0, insJal b2.pushValPc]

private def limbs : Nat → List VmInstr
  | 0 => []
  | i+1 => limbs i ++ limb i

/-- The production slow branch at PCs 22826–22888. -/
def main : List VmInstr := entry ++ (limbs 5 ++ emitPopRaAndRet)

def bytes (v : GoldilocksExt5) : List UInt8 :=
  [v.c0,v.c1,v.c2,v.c3,v.c4].flatMap Wire.encFelt

def frame (sp a : Nat) : Prop :=
  (Ram.CALL_STACK_BASE ≤ a ∧ (a < sp ∨ a = 42)) ∨ (76 ≤ a ∧ a ≤ 99) ∨
    (110 ≤ a ∧ a < 115) ∨ StdRam.APP_BASE ≤ a

theorem main_length : main.length = 63 := by rfl

theorem bytes_length (v : GoldilocksExt5) : (bytes v).length = 40 := by rfl

private def appendLimbs (v : GoldilocksExt5) : Nat → List UInt8
  | 0 => []
  | i+1 => appendLimbs v i ++ Wire.encFelt (ext5GetLimb v i)

private theorem append_len (i : Nat) : (appendLimbs v i).length = 8*i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [appendLimbs,List.length_append,ih,show (Wire.encFelt (ext5GetLimb v i)).length = 8 from rfl]
    omega

private theorem appended (v : GoldilocksExt5) : appendLimbs v 5 = bytes v := by rfl

private def ready (tape : VmTape) (sp domId : Nat) (v : GoldilocksExt5)
    (bs : List UInt8) (m : Mem) : Prop :=
  m Ram.SP = cell sp ∧ m StdRam.S11 = v ∧ B2StreamInv tape m domId bs

private theorem kept {a : Nat} (hi : sp ≤ 42) (ha : frame sp a) :
    ¬ B2PushWordFootprint sp a := by
  unfold frame StdRam.APP_BASE Ram.CALL_STACK_BASE at ha
  intro bad
  unfold B2PushWordFootprint B2PushByteFootprint B2StreamFootprint at bad
  dsimp only [Ram.B2_NEXT_H, Ram.SCRATCH0, Ram.RET0, Ram.B2_S0, Ram.B2_S1, StdRam.S14,
    Ram.BLK_TOTAL_BYTES, Ram.BLK_IS_FIRST, Ram.BLK_DOM_OR_HPREV, Ram.BLK_LAST_H,
    Ram.BLK_WORD_IDX, Ram.BLK_BYTE_IN_WORD, Ram.BLK_CUR_LO, Ram.BLK_CUR_HI, Ram.BLK_BYTE_MUL,
    Ram.BLK_TMP, Ram.BLK_W, Ram.ARG0, Ram.SP, Ram.CALL_STACK_BASE, StdRam.S15,
    StdRam.S12, StdRam.S13] at bad
  omega

private theorem prepare_limb {i : Nat} (lim : i < 5) (code : CodeAt prog pc (limb i)) :
    ExecLeadsP prog pubIo memSize tape pc b2.pushValPc (fun _ => True)
      (fun s u => u.r3 = Goldilocks.ofNat (pc+7) ∧
        u.mem = memWrite s.mem Ram.ARG0 (GoldilocksExt5.embed (ext5GetLimb (s.mem StdRam.S11) i))) := by
  obtain ⟨clear,body⟩ := codeAt_split code (n := 2) rfl
  intro f s hp _ run
  obtain ⟨g,t,hg,ht,pt,et,rt⟩ :=
    exec_emitSetReg_ne0 (dst := 1) (val := 0) (by decide) (by decide) clear f s hp trivial run
  obtain ⟨j,u,hj,hu,pu,⟨_,eu⟩,ru⟩ := exec_loadMem (codeAt_head body) g t pt trivial rt
  obtain ⟨k,w,hk,hw,pw,ew,rw'⟩ :=
    exec_ext5GetLimb i lim (body 1 (by simp)) j u pu trivial ru
  obtain ⟨l,x,hl,hx,px,ex,rx⟩ := exec_ext5FromR0 (body 2 (by simp)) k w pw trivial rw'
  obtain ⟨r,y,hr,hy,py,⟨_,ey⟩,ry⟩ := exec_storeMem (body 3 (by simp)) l x px trivial rx
  obtain ⟨n,z,hn,hz,pz,ez,rz⟩ :=
    exec_jal (target := b2.pushValPc) (by decide) (body 4 (by simp)) r y py trivial ry
  refine ⟨n,z,by omega,by omega,pz,⟨by rw [ez],?_⟩,rz⟩
  rw [ez,ey,ex,ew,eu,et]
  simp only [VmState.setReg,zero_add_p (a := StdRam.S11) (by decide),
    zero_add_p (a := Ram.ARG0) (by decide)]

private theorem exec_limb {i : Nat} (lim : i < 5) (sub : Hop3B2SubsCode prog b2)
    (lo : 10 ≤ sp) (hi : sp+5 < 42) (len : bs.length+8 < 2^32)
    (ord : pc+7 < Goldilocks.order) (code : CodeAt prog pc (limb i)) :
    ExecLeadsP prog pubIo memSize tape pc (pc+7)
      (fun s => ready tape sp domId v bs s.mem ∧ 8*(handle s.mem+208)+8 < Goldilocks.order)
      (fun s u => ready tape sp domId v (bs ++ Wire.encFelt (ext5GetLimb v i)) u.mem ∧
        handle u.mem ≤ handle s.mem+208 ∧ MemAgreeOn (frame sp) s.mem u.mem) := by
  intro f s hp ⟨⟨stack,value,stream⟩,budget⟩ run
  obtain ⟨g,t,hg,ht,pt,⟨ra,mt⟩,rt⟩ := prepare_limb lim code f s hp trivial run
  rw [value] at mt
  have stream' : B2StreamInv tape t.mem domId bs := by
    apply DigestHandle.retain stream
    intro a _ upper
    rw [mt,memWrite_ne (by unfold Ram.ARG0; omega)]
  obtain ⟨j,u,hj,hu,pu,⟨ss,cost,done,keep⟩,ru⟩ :=
    exec_subB2PushVal (sp := sp) (a := ext5GetLimb v i) (domId := domId) (bs := bs)
      ord sub.pushUWOrd sub.pushBOrd sub.flushOrd sub.zeroOrd sub.feed8Ord sub.feed5Ord
      lo hi len sub.cPushVal sub.cPushUW sub.cPushB sub.cFlush sub.cZero sub.cFeed8 sub.cFeed5
      g t pt ⟨ra,by rw [mt,memWrite_ne (by decide),stack],by rw [mt,memWrite_same],
        by rw [mt,memWrite_ne (by decide)]; exact budget,stream'⟩ rt
  rw [mt,memWrite_ne (by decide)] at cost
  refine ⟨j,u,hj.trans hg,ht.trans hu,pu,⟨⟨ss,?_,done⟩,cost,?_⟩,ru⟩
  · rw [keep _ (DigestHandle.untouched (.inr (by decide))),mt,memWrite_ne (by decide),value]
  · intro a ha
    have ne : a ≠ Ram.ARG0 := by
      unfold frame Ram.CALL_STACK_BASE StdRam.APP_BASE at ha
      unfold Ram.ARG0
      omega
    rw [keep _ (kept (by omega) ha),mt,memWrite_ne ne]

private theorem exec_limbs (sub : Hop3B2SubsCode prog b2)
    (lo : 10 ≤ sp) (hi : sp+5 < 42) (n : Nat) (bound : n ≤ 5)
    (len : bs.length+8*n < 2^32) (ord : pc+(limbs n).length < Goldilocks.order)
    (code : CodeAt prog pc (limbs n)) :
    ExecLeadsS prog pubIo memSize tape pc (pc+(limbs n).length)
      (fun s => ready tape sp domId v bs s.mem ∧ 8*(handle s.mem+208*n)+8 < Goldilocks.order)
      (fun s u => ready tape sp domId v (bs ++ appendLimbs v n) u.mem ∧
        handle u.mem ≤ handle s.mem+208*n ∧ MemAgreeOn (frame sp) s.mem u.mem) := by
  induction n with
  | zero =>
    intro f s hp input run
    exact ⟨f,s,le_rfl,le_rfl,hp,⟨by rw [appendLimbs,List.append_nil]; exact input.1,
      le_rfl,memAgreeOn_refl⟩,run⟩
  | succ i ih =>
    have width : (limb i).length = 7 := rfl
    rw [limbs,List.length_append,width] at ord ⊢
    rw [limbs] at code
    intro f s hp ⟨initial,budget⟩ run
    obtain ⟨g,t,hg,ht,pt,⟨prev,cost,keep⟩,rt⟩ :=
      ih (by omega) (by omega) (by omega) (codeAt_append_left code)
        f s hp ⟨initial,by omega⟩ run
    obtain ⟨j,u,hj,hu,pu,⟨next,spent,keep'⟩,ru⟩ :=
      exec_limb (domId := domId) (v := v) (bs := bs ++ appendLimbs v i)
        (by omega) sub lo hi (by rw [List.length_append,append_len]; omega)
        (by omega) (codeAt_append_right code) g t pt ⟨prev,by omega⟩ rt
    refine ⟨j,u,by omega,by omega,by omega,⟨?_,by omega,memAgreeOn_trans keep keep'⟩,ru⟩
    rw [appendLimbs,← List.append_assoc]
    exact next

private theorem exec_entry (lo : 10 ≤ sp) (hi : sp+6 < 42) (code : CodeAt prog pc entry) :
    ExecLeadsP prog pubIo memSize tape pc (pc+18)
      (fun s => s.r3 = Goldilocks.ofNat ret ∧ s.mem Ram.SP = cell sp ∧ s.mem Ram.ARG0 = v ∧
        B2StreamInv tape s.mem domId bs)
      (fun s u => ready tape (sp+1) domId v bs u.mem ∧
        (u.mem sp).c0 = Goldilocks.ofNat ret ∧ handle u.mem = handle s.mem ∧
        MemAgreeOn (frame sp) s.mem u.mem) := by
  obtain ⟨push,save⟩ := codeAt_split code (n := 14) rfl
  intro f s hp ⟨ra,stack,value,stream⟩ run
  obtain ⟨g,t,hg,ht,pt,mt,rt⟩ :=
    exec_emitPushRa_at (sp := sp) (retPc := ret) lo (by change sp+1 < 42; omega)
      push f s hp ⟨ra,stack⟩ run
  obtain ⟨j,u,hj,hu,pu,mu,ru⟩ :=
    move_arg (by decide) (by decide) save g t pt trivial rt
  refine ⟨j,u,hj.trans hg,ht.trans hu,pu,⟨⟨?_,?_,?_⟩,?_,?_,?_⟩,ru⟩
  · rw [mu,memWrite_ne (by decide),mt,memWrite_ne (by unfold Ram.SP; omega),memWrite_same]
  · rw [mu,memWrite_same,mt,memWrite_ne (by unfold Ram.ARG0; omega),
      memWrite_ne (by decide),value]
  · apply DigestHandle.retain stream
    intro a lower upper
    rw [mu,memWrite_ne (by unfold StdRam.S11; omega),mt,memWrite_ne (by omega),
      memWrite_ne (by unfold Ram.SP; omega)]
  · rw [mu,memWrite_ne (by unfold StdRam.S11; omega),mt,memWrite_same]
    rfl
  · unfold handle
    rw [mu,memWrite_ne (by decide),mt,memWrite_ne (by unfold Ram.B2_NEXT_H; omega),
      memWrite_ne (by decide)]
  · intro a ha
    unfold frame Ram.CALL_STACK_BASE StdRam.APP_BASE at ha
    rw [mu,memWrite_ne (by unfold StdRam.S11; omega),mt,memWrite_ne (by omega),
      memWrite_ne (by unfold Ram.SP; omega)]

/-- A slow write calls the checked value serializer five times, restoring
the original return address and stack pointer. The handle bound includes
a potential flush in each call. -/
theorem exec_slow (sub : Hop3B2SubsCode prog b2) (lo : 10 ≤ sp)
    (hi : sp+6 < 42) (retOrd : ret < Goldilocks.order) (len : bs.length+40 < 2^32)
    (code : CodeAt prog 22826 main) :
    ExecLeadsP prog pubIo memSize tape 22826 ret
      (fun s => s.r3 = Goldilocks.ofNat ret ∧
        s.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        s.mem Ram.ARG0 = v ∧
        8*((s.mem Ram.B2_NEXT_H).c0.toNat+1040)+8 < Goldilocks.order ∧
        B2StreamInv tape s.mem domId bs)
      (fun s u => u.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        (u.mem Ram.B2_NEXT_H).c0.toNat ≤ (s.mem Ram.B2_NEXT_H).c0.toNat+1040 ∧
        B2StreamInv tape u.mem domId (bs ++ bytes v) ∧ MemAgreeOn (frame sp) s.mem u.mem) := by
  obtain ⟨setup,rest⟩ := codeAt_split code (n := 18) rfl
  obtain ⟨body,pop⟩ := codeAt_split rest (n := 35) rfl
  intro f s hp ⟨ra,stack,value,budget,stream⟩ run
  obtain ⟨g,t,hg,ht,pt,⟨initial,slot,count,app⟩,rt⟩ :=
    exec_entry (ret := ret) (v := v) (domId := domId) (bs := bs)
      lo hi setup f s hp ⟨ra,stack,value,stream⟩ run
  obtain ⟨j,u,hj,hu,pu,⟨⟨spU,_,done⟩,cost,kept'⟩,ru⟩ :=
    exec_limbs (sp := sp+1) (domId := domId) (v := v) (bs := bs)
      sub (by omega) hi 5 (by decide) len (by decide) body g t pt
      ⟨initial,by rw [count]; exact budget⟩ rt
  have saved : frame (sp+1) sp := .inl ⟨lo,.inl (Nat.lt_succ_self _)⟩
  obtain ⟨k,x,hk,hx,px,mx,rx⟩ :=
    exec_emitPopRaAndRet_at (sp := sp) (retPc := ret) lo (by change sp+1 < 42; omega)
      retOrd pop j u pu ⟨spU,by rw [kept' _ saved,slot]⟩ ru
  rw [appended] at done
  rw [count] at cost
  refine ⟨k,x,by omega,by omega,px,⟨?_,?_,?_,?_⟩,rx⟩
  · rw [mx,memWrite_same]
  · rw [mx,memWrite_ne (by decide)]
    exact cost
  · apply DigestHandle.retain done
    intro a lower _
    rw [mx,memWrite_ne (by unfold Ram.SP; omega)]
  · intro a ha
    have next : frame (sp+1) a := by unfold frame at *; omega
    have ne : a ≠ Ram.SP := by
      unfold frame Ram.CALL_STACK_BASE StdRam.APP_BASE at ha
      unfold Ram.SP
      omega
    rw [mx,memWrite_ne ne,kept' _ next,app _ ha]

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.ExtSlow.main_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms main_length

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.ExtSlow.bytes_length' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms bytes_length

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.ExtSlow.exec_slow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exec_slow

end ExtSlow

end Cryptix.CertiWHIR.Exec.Hop3Rom

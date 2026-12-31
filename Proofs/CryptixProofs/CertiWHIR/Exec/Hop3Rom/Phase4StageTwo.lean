import CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase4ActivePayload

/-! # Read and observe the second commitment on the Hop 3 shard tape

The installed caller uses the same sixteen-word destination for the
range-checked witness read and the subsequent digest observation. The
stream is already dirty after gamma and the shard number. The observer
therefore appends to that exact stream without restarting the round.
-/

set_option autoImplicit false
set_option maxRecDepth 8192

namespace Cryptix.CertiWHIR.Exec.Hop3Rom

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7
open Cryptix.CertiWHIR.Blake2b512Air Cryptix.CertiWHIR.Hop4Air Cryptix.CertiWHIR.Hop3Air
open Cryptix.CertiWHIR.Exec.Ext5AirSound Cryptix.CertiWHIR.Exec.Hop4AirSound
open ProductionRom (checkAt checkAt_iff)
open MessageAcc (t)
open NextRestart (Mem cell handle)
open ProductionRom (addresses b2)
open Observe (beginPc beginStream)
open ObserveVk (digestObserverPc digestObserver)
open private Initialize.exec_set from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3Init
open private unchanged from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3Observe
open private ObserveVk.saved ObserveVk.app_saved ObserveVk.digest_preserved ObserveVk.outside
  from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3Vk
open private Header.call_digest from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3Header
open private Pins.checked Pins.Checked.sub from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3Pinned

variable {prog : Array VmInstr} {pubIo : PubIoMap} {memSize : Nat} {tape : VmTape}
  {sp pc r i : Nat} {d : Digest64} {g : V7Challenger} {seen : List UInt8}
  {m u : Mem} {y : GoldilocksExt5}

namespace StageTwo

def main := emitB2PushValImm Hop3ProdRam.s2Commit addresses.readDig16Pc ++
  emitB2PushValImm Hop3ProdRam.s2Commit digestObserverPc

theorem main_length : main.length = 14 := rfl

structure Checked (prog : Array VmInstr) : Prop where
  subs : Hop3Phase2SubsCode prog addresses
  beginCode : CodeAt prog beginPc beginStream
  digest : CodeAt prog digestObserverPc digestObserver
  read : CodeAt prog 8001 (emitB2PushValImm Hop3ProdRam.s2Commit addresses.readDig16Pc)
  observe : CodeAt prog 8008 (emitB2PushValImm Hop3ProdRam.s2Commit digestObserverPc)

end StageTwo

def ProductionRom.checkStageTwo (prog : Array VmInstr) : Bool :=
  ProductionRom.checkActiveMap prog &&
    (checkAt prog 8001 StageTwo.main && checkAt prog digestObserverPc digestObserver)

namespace StageTwo

theorem checked (ok : ProductionRom.checkStageTwo prog = true) : Checked prog := by
  obtain ⟨maps,caller⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨code,dig⟩ := Bool.and_eq_true_iff.mp caller
  have shard := (Bool.and_eq_true_iff.mp maps).1
  have claims := (Bool.and_eq_true_iff.mp shard).1
  have lookup := LookupCalls.checked (Bool.and_eq_true_iff.mp (ClaimAcc.checked claims).message.lookup).1
  have pins := Pins.checked (Bool.and_eq_true_iff.mp lookup.pinned).1
  obtain ⟨read,observe⟩ := codeAt_split (checkAt_iff.mp code) (n := 7) rfl
  exact ⟨Pins.Checked.sub pins,lookup.dispatch.beginCode,checkAt_iff.mp dig,read,observe⟩

private theorem call {dst : Nat} (bound : dst < Goldilocks.order)
    (code : CodeAt prog pc (emitB2PushValImm Hop3ProdRam.s2Commit dst)) :
    ExecLeadsP prog pubIo memSize tape pc dst (fun _ => True)
      (fun s u => u.r3 = Goldilocks.ofNat (pc+7) ∧
        u.mem = memWrite s.mem Ram.ARG0 (cell Hop3ProdRam.s2Commit)) := by
  unfold emitB2PushValImm at code
  obtain ⟨set,jal⟩ := codeAt_split code (n := 6) rfl
  intro fuel s hp _ run
  obtain ⟨f,v,hf,hv,pv,⟨mv,_⟩,rv⟩ :=
    Initialize.exec_set (a := Ram.ARG0) (v := Hop3ProdRam.s2Commit) (by decide) set fuel s hp trivial run
  obtain ⟨j,w,hj,hw,pw,ew,rw'⟩ :=
    exec_jal (target := dst) bound (codeAt_head jal) f v pv trivial rv
  exact ⟨j,w,hj.trans hf,hv.trans hw,pw,by rw [ew,mv]; exact ⟨rfl,rfl⟩,rw'⟩

def frame (a : Nat) := VkSaved a ∧ ¬ (Hop3ProdRam.s2Commit ≤ a ∧ a < Hop3ProdRam.s2Commit+16)

theorem exec_read (rom : Checked prog) (lo : 10 ≤ sp) (hi : sp+7 < 42) :
    ExecLeadsP prog pubIo memSize tape 8001 8008
      (fun s => s.mem Ram.SP = cell sp ∧ NextRestart.Collecting tape s.mem g r seen)
      (fun s u => u.mem Ram.SP = cell sp ∧ handle u.mem = handle s.mem ∧
        NextRestart.Collecting tape u.mem g r seen ∧ MemAgreeOn frame s.mem u.mem ∧
        ∃ d : Digest64, DigestLimbsAt u.mem Hop3ProdRam.s2Commit d) := by
  intro f s hp ⟨stack,live⟩ run
  obtain ⟨j,v,hj,hv,pv,⟨ra,mv⟩,rv⟩ := call (by decide) rom.read f s hp trivial run
  have ss : v.mem Ram.SP = cell sp := by rw [mv,memWrite_ne (by decide),stack]
  obtain ⟨k,w,hk,hw,pw,⟨d,limbs,sw,app⟩,rw'⟩ :=
    exec_subH3ReadDigest16 (dst := Hop3ProdRam.s2Commit) (retPc := 8008)
      rom.subs.failTrap (by decide) rom.subs.readDigOrd (by decide)
      ⟨by decide,by decide,by decide,fun a ha => by
        unfold Ram.CALL_STACK_BASE at ha
        unfold Hop3ProdRam.s2Commit; omega⟩ rom.subs.cReadDig16 j v pv
      ⟨ra,by rw [mv,memWrite_same]; rfl,sp,ss,lo,by unfold Ram.CALL_STACK_BASE; omega⟩ rv
  refine ⟨k,w,hk.trans hj,hv.trans hw,pw,⟨sw.trans ss,?_,NextRestart.congr live ?_,?_,d,limbs⟩,rw'⟩
  · unfold handle
    rw [app _ (by decide),mv,memWrite_ne (by decide)]
  · intro a ha hb
    rw [app _ (by
      unfold Ram.SP Ram.CALL_STACK_BASE Ram.STD_S6 Ram.STD_S7 Hop3ProdRam.s2Commit; omega),
      mv,memWrite_ne (by unfold Ram.ARG0; omega)]
  · rintro a ⟨ha,out⟩
    have safe := ha
    unfold VkSaved Ram.CONST_ONE StdRam.APP_BASE at safe
    rw [app _ ⟨VkSaved.ne_sp ha,VkSaved.not_stack ha,
        by unfold Ram.STD_S6; omega,by unfold Ram.STD_S7; omega,out⟩,mv,
      memWrite_ne (VkSaved.ne_arg ha)]

/-- Observe a digest on any already-open round of the installed challenger.
The caller's memory and its physical limb representation remain linked. -/
theorem exec_digest {base ret : Nat}
    (lo : 10 ≤ sp) (hi : sp+7 < 42) (rom : Checked prog)
    (ord : ret < Goldilocks.order) (start : StdRam.APP_BASE ≤ base)
    (bound : base+16 < Goldilocks.order) (len : 72+seen.length+64 < 2^32)
    (state : NextRestart.Collecting tape m g r seen)
    (digest : DigestLimbsAt m base d) (ss : m Ram.SP = cell sp)
    (budget : 8 * (handle m + 1664) + 8 < Goldilocks.order) :
    ExecLeadsP prog pubIo memSize tape digestObserverPc ret
      (fun s => s.r3 = Goldilocks.ofNat ret ∧ s.mem = memWrite m Ram.ARG0 (cell base))
      (fun _ u => u.mem Ram.SP = cell sp ∧ handle u.mem ≤ handle m + 1664 ∧
        NextRestart.Collecting tape u.mem g r (seen ++ d.toBytes.data.toList) ∧
        MemAgreeOn VkSaved m u.mem) := by
  intro fuel s hp ⟨retAddr,argMem⟩ run
  have sub := rom.subs.cB2
  obtain ⟨f,t,hf,ht,pt,⟨ra,st,slot,arg,ft⟩,rt⟩ :=
    Header.call_digest (ret := ret) (base := base) lo hi rom.digest rom.beginCode
      fuel s hp ⟨retAddr,argMem,ss,state.dirty⟩ run
  have digestT : DigestLimbsAt t.mem base d :=
    ObserveVk.digest_preserved (fun j _ => ft _ (ObserveVk.app_saved hi (by omega))) digest
  have stream := unchanged (m' := t.mem) state.stream (fun a l h => ft _ (by
    unfold ObserveVk.saved Ram.ARG0 Ram.SP Ram.CH_S0
    omega))
  have size : (NextRestart.header r g ++ seen).length + 64 < 2^32 := by
    rw [List.length_append,NextRestart.header_length]
    exact len
  have ctr : t.mem Ram.B2_NEXT_H = m Ram.B2_NEXT_H := ft _ (by
    unfold ObserveVk.saved Ram.ARG0 Ram.SP Ram.CH_S0 Ram.B2_NEXT_H
    omega)
  obtain ⟨g',u,hg,hu,pu,⟨su,cost,buf,fu⟩,ru⟩ :=
    exec_subB2PushDigestLimbs (retPc := digestObserverPc+32) (sp := sp+1)
      (domId := 14) (base := base) (d := d) (bs := NextRestart.header r g ++ seen)
      (by decide) sub.pushDigOrd sub.pushUWOrd sub.pushBOrd sub.flushOrd sub.zeroOrd
      sub.feed8Ord sub.feed5Ord bound (by unfold Ram.CALL_STACK_BASE; omega) hi
      size (fun i _ => not_b2PushFootprint_of_ge (by omega))
      sub.cPushDig sub.cPushUW sub.cPushB sub.cFlush sub.cZero sub.cFeed8 sub.cFeed5
      f t pt ⟨ra,st,arg,by rw [ctr]; exact budget,digestT,stream⟩ rt
  have pop := codeAt_append_right (codeAt_append_right (codeAt_append_right rom.digest))
  obtain ⟨i,v,hi',hv,pv,mv,rv⟩ :=
    exec_emitPopRaAndRet_at (pc := digestObserverPc+32) (sp := sp) (retPc := ret)
      lo (by unfold Ram.CALL_STACK_BASE; omega) ord pop g' u pu
      ⟨su,by rw [fu _ (ObserveVk.outside hi _ (.inl rfl) lo),slot]; rfl⟩ ru
  have same (a : Nat) (l : 76 ≤ a) (h : a ≤ 95) : v.mem a = m a := by
    rw [mv,memWrite_ne (by unfold Ram.SP; omega),fu _ (ObserveVk.outside hi _ (.inr ⟨l,h⟩) lo),
      ft _ (by unfold ObserveVk.saved Ram.ARG0 Ram.SP Ram.CH_S0; omega)]
  refine ⟨i,v,by omega,by omega,pv,⟨?_,?_,NextRestart.change state same ?_,?_⟩,rv⟩
  · rw [mv,memWrite_same]
  · unfold handle
    rw [mv,memWrite_ne (by decide)]
    rw [ctr] at cost
    exact cost
  · rw [← List.append_assoc]
    exact unchanged buf (fun a l _ => by rw [mv,memWrite_ne (by unfold Ram.SP; omega)])
  · intro a ha
    rw [mv,memWrite_ne (VkSaved.ne_sp ha),fu _ (VkSaved.not_push ha),ft _ (ObserveVk.app_saved hi ha)]

def payload (y : GoldilocksExt5) (i : Nat) (d : Digest64) :=
  ShardStart.payload y i ++ d.toBytes.data.toList

theorem payload_length (y : GoldilocksExt5) (i : Nat) (d : Digest64) :
    (payload y i d).length = 112 := by
  rw [payload,List.length_append,ShardStart.payload_length,Digest64.toBytes_length]

theorem exec_commit (rom : Checked prog) (lo : 10 ≤ sp) (hi : sp+7 < 42) :
    ExecLeadsP prog pubIo memSize tape 8001 8015
      (fun s => s.mem Ram.SP = cell sp ∧ NextRestart.Collecting tape s.mem g 4 (ShardStart.payload y i) ∧
        8*(handle s.mem+1664)+8 < Goldilocks.order)
      (fun s u => ∃ d : Digest64, DigestLimbsAt u.mem Hop3ProdRam.s2Commit d ∧
        u.mem Ram.SP = cell sp ∧ handle u.mem ≤ handle s.mem+1664 ∧
        NextRestart.Collecting tape u.mem g 4 (payload y i d) ∧ MemAgreeOn frame s.mem u.mem) := by
  intro f s hp ⟨ss,live,room⟩ run
  obtain ⟨j,v,hj,hv,pv,⟨sv,count,next,keep,d,limbs⟩,rv⟩ :=
    exec_read (g := g) (r := 4) (seen := ShardStart.payload y i) rom lo hi f s hp ⟨ss,live⟩ run
  obtain ⟨k,w,hk,hw,pw,callArgs,rw'⟩ := call (by decide) rom.observe j v pv trivial rv
  obtain ⟨l,z,hl,hz,pz,⟨sz,cost,buf,same⟩,rz⟩ :=
    exec_digest (ret := 8015) lo hi rom (by decide) (by decide) (by decide)
      (by rw [ShardStart.payload_length]; decide) next limbs sv (by rw [count]; exact room)
      k w pw callArgs rw'
  rw [count] at cost
  refine ⟨l,z,by omega,by omega,pz,⟨d,?_,sz,cost,buf,?_⟩,rz⟩
  · exact ObserveVk.digest_preserved (fun a _ => same _ (.inr (Nat.le_trans (by decide)
      (Nat.le_add_right _ _)))) limbs
  · intro a ha
    exact (same a ha.1).trans (keep a ha)

end StageTwo

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.StageTwo.main_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms StageTwo.main_length

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.StageTwo.checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms StageTwo.checked

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.StageTwo.exec_read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms StageTwo.exec_read

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.StageTwo.exec_digest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms StageTwo.exec_digest

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.StageTwo.exec_commit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms StageTwo.exec_commit

end Cryptix.CertiWHIR.Exec.Hop3Rom

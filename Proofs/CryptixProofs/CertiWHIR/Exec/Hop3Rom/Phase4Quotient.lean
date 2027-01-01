import CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase4AlphaPayload

/-! # The quotient commitment and the fifth transcript round

After alpha the challenger is clean. The same digest observer used for
the stage-two commitment must now open a new stream, preserve the caller's
pointer across initialization, hash the previous state and increment the
round before appending the quotient digest.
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
open Observe (beginPc)
open ObserveVk (digestObserverPc digestObserver)
open private Initialize.exec_set Initialize.exec_copy
  from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3Init
open private call_addr unchanged from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3Observe
open private ObserveVk.digest_preserved ObserveVk.outside
  from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3Vk
open private Restart.fixed from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3Restart
open private NextRestart.exec_begin from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3NextRestart
open private LookupCalls.move from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3LookupCalls

variable {prog : Array VmInstr} {pubIo : PubIoMap} {memSize : Nat} {tape : VmTape}
  {sp pc : Nat} {d : Digest64} {g : V7Challenger} {m u : Mem}

namespace Quotient

def main := emitB2PushValImm Hop3ProdRam.qCommit addresses.readDig16Pc ++
  (emitB2PushValImm Hop3ProdRam.qCommit digestObserverPc ++
    ([insJal 24678] ++ LookupCalls.move Ram.RET0 Hop3ProdRam.zeta))

theorem main_length : main.length = 21 := rfl

structure Checked (prog : Array VmInstr) : Prop where
  subs : Hop3Phase2SubsCode prog addresses
  dispatch : ExtDispatch.Checked prog
  digest : CodeAt prog digestObserverPc digestObserver
  sample : ProductionRom.checkSample prog = true
  read : CodeAt prog 8068 (emitB2PushValImm Hop3ProdRam.qCommit addresses.readDig16Pc)
  observe : CodeAt prog 8075 (emitB2PushValImm Hop3ProdRam.qCommit digestObserverPc)
  draw : prog[8082]? = some (insJal 24678)
  save : CodeAt prog 8083 (LookupCalls.move Ram.RET0 Hop3ProdRam.zeta)

end Quotient

def ProductionRom.checkZeta (prog : Array VmInstr) : Bool :=
  ProductionRom.checkAlpha prog && checkAt prog 8068 Quotient.main

namespace Quotient

theorem checked (ok : ProductionRom.checkZeta prog = true) : Checked prog := by
  obtain ⟨alpha,code⟩ := Bool.and_eq_true_iff.mp ok
  have stage := StageTwo.checked (Bool.and_eq_true_iff.mp alpha).1
  have inter := Intermediate.checked alpha
  obtain ⟨read,c1⟩ := codeAt_split (checkAt_iff.mp code) (n := 7) rfl
  obtain ⟨observe,c2⟩ := codeAt_split c1 (n := 7) rfl
  obtain ⟨draw,save⟩ := codeAt_split c2 (n := 1) rfl
  exact ⟨stage.subs,inter.dispatch,stage.digest,inter.sample,read,observe,codeAt_head draw,save⟩

private theorem call {dst : Nat} (bound : dst < Goldilocks.order)
    (code : CodeAt prog pc (emitB2PushValImm Hop3ProdRam.qCommit dst)) :
    ExecLeadsP prog pubIo memSize tape pc dst (fun _ => True)
      (fun s u => u.r3 = Goldilocks.ofNat (pc+7) ∧
        u.mem = memWrite s.mem Ram.ARG0 (cell Hop3ProdRam.qCommit)) := by
  unfold emitB2PushValImm at code
  obtain ⟨set,jal⟩ := codeAt_split code (n := 6) rfl
  intro fuel s hp _ run
  obtain ⟨f,v,hf,hv,pv,⟨mv,_⟩,rv⟩ :=
    Initialize.exec_set (a := Ram.ARG0) (v := Hop3ProdRam.qCommit) (by decide) set fuel s hp trivial run
  obtain ⟨j,w,hj,hw,pw,ew,rw'⟩ :=
    exec_jal (target := dst) bound (codeAt_head jal) f v pv trivial rv
  exact ⟨j,w,hj.trans hf,hv.trans hw,pw,by rw [ew,mv]; exact ⟨rfl,rfl⟩,rw'⟩

def frame (a : Nat) := VkSaved a ∧ ¬ (Hop3ProdRam.qCommit ≤ a ∧ a < Hop3ProdRam.qCommit+16)

theorem exec_read (rom : Checked prog) (lo : 10 ≤ sp) (hi : sp+7 < 42) :
    ExecLeadsP prog pubIo memSize tape 8068 8075
      (fun s => s.mem Ram.SP = cell sp ∧ NextRestart.AfterDraw tape s.mem g 4)
      (fun s u => u.mem Ram.SP = cell sp ∧ handle u.mem = handle s.mem ∧
        NextRestart.AfterDraw tape u.mem g 4 ∧ MemAgreeOn frame s.mem u.mem ∧
        ∃ d : Digest64, DigestLimbsAt u.mem Hop3ProdRam.qCommit d) := by
  intro f s hp ⟨stack,live⟩ run
  obtain ⟨j,v,hj,hv,pv,⟨ra,mv⟩,rv⟩ := call (by decide) rom.read f s hp trivial run
  have ss : v.mem Ram.SP = cell sp := by rw [mv,memWrite_ne (by decide),stack]
  obtain ⟨k,w,hk,hw,pw,⟨d,limbs,sw,app⟩,rw'⟩ :=
    exec_subH3ReadDigest16 (dst := Hop3ProdRam.qCommit) (retPc := 8075)
      rom.subs.failTrap (by decide) rom.subs.readDigOrd (by decide)
      ⟨by decide,by decide,by decide,fun a ha => by
        unfold Ram.CALL_STACK_BASE at ha
        unfold Hop3ProdRam.qCommit; omega⟩ rom.subs.cReadDig16 j v pv
      ⟨ra,by rw [mv,memWrite_same]; rfl,sp,ss,lo,by unfold Ram.CALL_STACK_BASE; omega⟩ rv
  refine ⟨k,w,hk.trans hj,hv.trans hw,pw,⟨sw.trans ss,?_,NextRestart.keep_draw live ?_,?_,d,limbs⟩,rw'⟩
  · unfold handle
    rw [app _ (by decide),mv,memWrite_ne (by decide)]
  · intro a ha hb
    rw [app _ (by
      unfold Ram.SP Ram.CALL_STACK_BASE Ram.STD_S6 Ram.STD_S7 Hop3ProdRam.qCommit; omega),
      mv,memWrite_ne (by unfold Ram.ARG0; omega)]
  · rintro a ⟨ha,out⟩
    have safe := ha
    unfold VkSaved Ram.CONST_ONE StdRam.APP_BASE at safe
    rw [app _ ⟨VkSaved.ne_sp ha,VkSaved.not_stack ha,
        by unfold Ram.STD_S6; omega,by unfold Ram.STD_S7; omega,out⟩,mv,
      memWrite_ne (VkSaved.ne_arg ha)]

private theorem enter (rom : Checked prog) (lo : 10 ≤ sp) (hi : sp+8 < 42) :
    ExecLeadsP prog pubIo memSize tape 8075 beginPc
      (fun s => s.mem Ram.SP = cell sp ∧ NextRestart.AfterDraw tape s.mem g 4)
      (fun s u => u.r3 = Goldilocks.ofNat (digestObserverPc+23) ∧ u.mem Ram.SP = cell (sp+1) ∧
        u.mem sp = cell 8082 ∧ u.mem Ram.CH_S0 = cell Hop3ProdRam.qCommit ∧
        NextRestart.Ready tape u.mem g 4 ∧ handle u.mem = handle s.mem ∧
        MemAgreeOn VkSaved s.mem u.mem) := by
  have code := rom.digest
  unfold digestObserver at code
  obtain ⟨cp,c1⟩ := codeAt_split code (n := 14) rfl
  obtain ⟨save,_⟩ := codeAt_split c1 (n := 9) rfl
  obtain ⟨copy,jal⟩ := codeAt_split save (n := 8) rfl
  intro f s pc ⟨ss,after⟩ run
  obtain ⟨j,p,hj,ht,pp,⟨ra,mp⟩,rp⟩ := call (by decide) rom.observe f s pc trivial run
  obtain ⟨k,v,hk,hv,pv,mv,rv⟩ := exec_emitPushRa_at (sp := sp) (retPc := 8082)
    lo (by unfold Ram.CALL_STACK_BASE; omega) cp j p pp
    ⟨ra,by rw [mp,memWrite_ne (by decide),ss]⟩ rp
  obtain ⟨l,w,hl,hw,pw,mw,rw'⟩ :=
    Initialize.exec_copy (a := Ram.ARG0) (b := Ram.CH_S0) (by decide) (by decide) copy k v pv trivial rv
  obtain ⟨n,z,hn,hz,pz,ez,rz⟩ := exec_jal (target := beginPc)
    (by decide) (codeAt_head jal) l w pw trivial rw'
  have mz : z.mem = w.mem := by rw [ez]
  have keep (a : Nat) (safe : a ≠ Ram.CH_S0 ∧ a ≠ sp ∧ a ≠ Ram.SP ∧ a ≠ Ram.ARG0) :
      z.mem a = s.mem a := by
    rw [mz,mw,memWrite_ne safe.1,mv,memWrite_ne safe.2.1,memWrite_ne safe.2.2.1,
      mp,memWrite_ne safe.2.2.2]
  have ready : NextRestart.Ready tape s.mem g 4 :=
    ⟨after.absorb,after.squeeze,after.state,after.round,after.dirty,after.pending,
      after.empty,after.absorbDomain,after.squeezeDomain,after.round_eq⟩
  refine ⟨n,z,by omega,by omega,pz,⟨by rw [ez],?_,?_,?_,ready.keep ?_,?_,?_⟩,rz⟩
  · rw [mz,mw,memWrite_ne (by decide),mv,memWrite_ne (by unfold Ram.SP; omega),memWrite_same]
  · rw [mz,mw,memWrite_ne (by unfold Ram.CH_S0; omega),mv,memWrite_same]
  · rw [mz,mw,memWrite_same,mv,memWrite_ne (by unfold Ram.ARG0; omega),memWrite_ne (by decide),
      mp,memWrite_same]; rfl
  · intro a low high
    exact keep a (by unfold Ram.CH_S0 Ram.SP Ram.ARG0; omega)
  · unfold handle
    rw [keep _ (by unfold Ram.CH_S0 Ram.SP Ram.ARG0 Ram.B2_NEXT_H; omega)]
  · intro a ha
    unfold VkSaved Ram.CONST_ONE StdRam.APP_BASE at ha
    exact keep a (by unfold Ram.CH_S0 Ram.SP Ram.ARG0; omega)

private theorem opened (rom : Checked prog) (lo : 10 ≤ sp) (hi : sp+8 < 42) :
    ExecLeadsP prog pubIo memSize tape 8075 b2.pushDigPc
      (fun s => s.mem Ram.SP = cell sp ∧ NextRestart.AfterDraw tape s.mem g 4 ∧
        8*(handle s.mem+1872)+8 < Goldilocks.order)
      (fun s u => u.r3 = Goldilocks.ofNat (digestObserverPc+32) ∧ u.mem Ram.SP = cell (sp+1) ∧
        u.mem sp = cell 8082 ∧ u.mem Ram.ARG0 = cell Hop3ProdRam.qCommit ∧
        NextRestart.Collecting tape u.mem g 5 [] ∧ handle u.mem ≤ handle s.mem+1872 ∧
        MemAgreeOn VkSaved s.mem u.mem) := by
  intro f s pc ⟨ss,after,room⟩ run
  obtain ⟨j,p,hj,ht,pp,⟨ra,stack,slot,ptr,ready,cost,keep⟩,rp⟩ :=
    enter (g := g) rom lo hi f s pc ⟨ss,after⟩ run
  obtain ⟨k,v,hk,hv,pv,⟨sv,stream,spent,app⟩,rv⟩ :=
    NextRestart.exec_begin (back := digestObserverPc+23) (c := g) (r := 4) (by decide) (by decide)
      lo hi rom.subs.cB2 rom.dispatch.beginCode rom.dispatch.digest
      j p pp ⟨ra,stack,ready,by rw [cost]; exact room⟩ rp
  have tail := codeAt_append_right (codeAt_append_right rom.digest)
  obtain ⟨l,w,hl,hw,pw,⟨returnAddr,mw⟩,rw'⟩ :=
    call_addr (pc := digestObserverPc+23) (src := Ram.CH_S0) (dst := b2.pushDigPc)
      (by decide) (by decide) (codeAt_append_left tail) k v pv trivial rv
  rw [cost] at spent
  refine ⟨l,w,by omega,by omega,pw,⟨returnAddr,?_,?_,?_,NextRestart.congr stream ?_,?_,?_⟩,rw'⟩
  · rw [mw,memWrite_ne (by decide)]; exact sv
  · rw [mw,memWrite_ne (by unfold Ram.ARG0; omega),app _ (.inr (.inl rfl)),slot]
  · rw [mw,memWrite_same,app _ (.inr (.inr (.inl rfl))),ptr]; rfl
  · intro a _ high
    rw [mw,memWrite_ne (by unfold Ram.ARG0; omega)]
  · unfold handle
    rw [mw,memWrite_ne (by decide)]
    exact spent
  · intro a ha
    have fixed : Restart.fixed sp a := by
      unfold VkSaved Ram.CONST_ONE at ha
      apply Or.inl
      unfold Restart.frame
      omega
    rw [mw,memWrite_ne (VkSaved.ne_arg ha),app _ fixed,keep _ ha]

/-- Initialize round five from the state after alpha, then push exactly
the sixteen quotient limbs. The resulting stream has 64 pending bytes. -/
theorem exec_observe (rom : Checked prog) (lo : 10 ≤ sp) (hi : sp+8 < 42) :
    ExecLeadsP prog pubIo memSize tape 8075 8082
      (fun s => s.mem Ram.SP = cell sp ∧ NextRestart.AfterDraw tape s.mem g 4 ∧
        8*(handle s.mem+3536)+8 < Goldilocks.order ∧ DigestLimbsAt s.mem Hop3ProdRam.qCommit d)
      (fun s u => u.mem Ram.SP = cell sp ∧ handle u.mem ≤ handle s.mem+3536 ∧
        NextRestart.Collecting tape u.mem g 5 d.toBytes.data.toList ∧
        MemAgreeOn VkSaved s.mem u.mem) := by
  intro f s pc ⟨ss,after,room,digest⟩ run
  obtain ⟨j,p,hj,ht,pp,⟨ra,stack,slot,arg,live,cost,keep⟩,rp⟩ :=
    opened (g := g) rom lo hi f s pc ⟨ss,after,by omega⟩ run
  have stored : DigestLimbsAt p.mem Hop3ProdRam.qCommit d :=
    ObserveVk.digest_preserved (fun a _ => keep _ (.inr (Nat.le_trans (by decide)
      (Nat.le_add_right _ _)))) digest
  have sub := rom.subs.cB2
  obtain ⟨k,v,hk,hv,pv,⟨sv,spent,buf,app⟩,rv⟩ :=
    exec_subB2PushDigestLimbs (retPc := digestObserverPc+32) (sp := sp+1)
      (domId := 14) (base := Hop3ProdRam.qCommit) (d := d) (bs := NextRestart.header 5 g ++ [])
      (by decide) sub.pushDigOrd sub.pushUWOrd sub.pushBOrd sub.flushOrd sub.zeroOrd
      sub.feed8Ord sub.feed5Ord (by decide) (by unfold Ram.CALL_STACK_BASE; omega)
      (by unfold Ram.CALL_STACK_BASE; omega)
      (by rw [List.append_nil,NextRestart.header_length]; decide)
      (fun a _ => not_b2PushFootprint_of_ge (Nat.le_trans (by decide) (Nat.le_add_right _ _)))
      sub.cPushDig sub.cPushUW sub.cPushB sub.cFlush sub.cZero sub.cFeed8 sub.cFeed5
      j p pp ⟨ra,stack,arg,by unfold handle at cost room; omega,stored,live.stream⟩ rp
  have pop := codeAt_append_right (codeAt_append_right (codeAt_append_right rom.digest))
  obtain ⟨l,w,hl,hw,pw,mw,rw'⟩ :=
    exec_emitPopRaAndRet_at (pc := digestObserverPc+32) (sp := sp) (retPc := 8082)
      lo (by unfold Ram.CALL_STACK_BASE; omega) (by decide) pop k v pv
      ⟨sv,by rw [app _ (ObserveVk.outside (by omega) _ (.inl rfl) lo),slot]; rfl⟩ rv
  refine ⟨l,w,by omega,by omega,pw,⟨by rw [mw,memWrite_same],?_,NextRestart.change live ?_ ?_,?_⟩,rw'⟩
  · unfold handle at cost ⊢
    rw [mw,memWrite_ne (by decide)]
    omega
  · intro a low high
    rw [mw,memWrite_ne (by unfold Ram.SP; omega),
      app _ (ObserveVk.outside (by omega) _ (.inr ⟨low,high⟩) lo)]
  · rw [List.append_nil] at buf
    exact unchanged buf (fun a low _ => by rw [mw,memWrite_ne (by unfold Ram.SP; omega)])
  · intro a ha
    rw [mw,memWrite_ne (VkSaved.ne_sp ha),app _ (VkSaved.not_push ha),keep _ ha]

/-- Both caller sites use `qCommit`. The new digest is retained for
subsequent PCS opening checks. -/
theorem exec_commit (rom : Checked prog) (lo : 10 ≤ sp) (hi : sp+8 < 42) :
    ExecLeadsP prog pubIo memSize tape 8068 8082
      (fun s => s.mem Ram.SP = cell sp ∧ NextRestart.AfterDraw tape s.mem g 4 ∧
        8*(handle s.mem+3536)+8 < Goldilocks.order)
      (fun s u => ∃ d : Digest64, DigestLimbsAt u.mem Hop3ProdRam.qCommit d ∧
        u.mem Ram.SP = cell sp ∧ handle u.mem ≤ handle s.mem+3536 ∧
        NextRestart.Collecting tape u.mem g 5 d.toBytes.data.toList ∧ MemAgreeOn frame s.mem u.mem) := by
  intro f s pc ⟨ss,after,room⟩ run
  obtain ⟨j,p,hj,ht,pp,⟨stack,cost,live,keep,quot,limbs⟩,rp⟩ :=
    exec_read (g := g) rom lo (by omega) f s pc ⟨ss,after⟩ run
  obtain ⟨k,v,hk,hv,pv,⟨sv,spent,buf,app⟩,rv⟩ :=
    exec_observe (d := quot) (g := g) rom lo hi j p pp
      ⟨stack,live,by rw [cost]; exact room,limbs⟩ rp
  rw [cost] at spent
  refine ⟨k,v,hk.trans hj,ht.trans hv,pv,⟨quot,?_,sv,spent,buf,?_⟩,rv⟩
  · exact ObserveVk.digest_preserved (fun a _ => app _ (.inr (Nat.le_trans (by decide)
      (Nat.le_add_right _ _)))) limbs
  · intro a ha
    exact (app a ha.1).trans (keep a ha)

end Quotient

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.Quotient.main_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Quotient.main_length

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.Quotient.checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Quotient.checked

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.Quotient.exec_read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Quotient.exec_read

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.Quotient.exec_observe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Quotient.exec_observe

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.Quotient.exec_commit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Quotient.exec_commit

end Cryptix.CertiWHIR.Exec.Hop3Rom

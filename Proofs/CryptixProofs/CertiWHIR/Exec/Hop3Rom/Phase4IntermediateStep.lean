import CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase4StageTwoPayload

/-! # Reading an intermediate accumulator from the shard witness

Each iteration stores the entire extension taken at the current tape
step. The address used by the observer is loaded from the same scratch
cell. The observer appends the five coefficients to the open round.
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
open private Messages.test Messages.exec_test Messages.advance Messages.exec_advance
  from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3Messages
open private Initialize.setImm Initialize.exec_set
  from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3Init
open private LookupCalls.move LookupCalls.exec_move
  from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3LookupCalls

variable {prog : Array VmInstr} {pubIo : PubIoMap} {memSize : Nat} {tape : VmTape}
  {sp i n : Nat} {g : V7Challenger} {seen : List UInt8}

namespace Intermediate

private def read := [insReadWitExt5] ++ (emitStoreAbs (t 4) ++
  (emitStoreIdxFrom Hop3ProdRam.shardInterm (t 3) (t 4) ++
    (LookupCalls.move (t 4) Ram.ARG0 ++ [insJal 24330])))

def main := Initialize.setImm 0 (t 3) ++
  (Messages.test (t 1) (t 3) 8061 ++ (read ++ (Messages.advance (t 3) 8021 ++
    ([insJal 24678] ++ LookupCalls.move Ram.RET0 Hop3ProdRam.alpha))))

theorem main_length : main.length = 53 := rfl

structure Checked (prog : Array VmInstr) : Prop where
  dispatch : ExtDispatch.Checked prog
  sample : ProductionRom.checkSample prog = true
  reset : CodeAt prog 8015 (Initialize.setImm 0 (t 3))
  guard : CodeAt prog 8021 (Messages.test (t 1) (t 3) 8061)
  input : CodeAt prog 8029 read
  next : CodeAt prog 8051 (Messages.advance (t 3) 8021)
  draw : prog[8061]? = some (insJal 24678)
  save : CodeAt prog 8062 (LookupCalls.move Ram.RET0 Hop3ProdRam.alpha)

end Intermediate

def ProductionRom.checkAlpha (prog : Array VmInstr) : Bool :=
  ProductionRom.checkStageTwo prog && checkAt prog 8015 Intermediate.main

namespace Intermediate

theorem checked (ok : ProductionRom.checkAlpha prog = true) : Checked prog := by
  obtain ⟨stage,code⟩ := Bool.and_eq_true_iff.mp ok
  have maps := (Bool.and_eq_true_iff.mp stage).1
  have shard := (Bool.and_eq_true_iff.mp maps).1
  have claims := (Bool.and_eq_true_iff.mp shard).1
  have lookup := LookupCalls.checked (Bool.and_eq_true_iff.mp (ClaimAcc.checked claims).message.lookup).1
  obtain ⟨reset,c1⟩ := codeAt_split (checkAt_iff.mp code) (n := 6) rfl
  obtain ⟨guard,c2⟩ := codeAt_split c1 (n := 8) rfl
  obtain ⟨input,c3⟩ := codeAt_split c2 (n := 22) rfl
  obtain ⟨next,c4⟩ := codeAt_split c3 (n := 10) rfl
  obtain ⟨draw,save⟩ := codeAt_split c4 (n := 1) rfl
  exact ⟨lookup.dispatch,lookup.sample,reset,guard,input,next,codeAt_head draw,save⟩

theorem exec_reset (rom : Checked prog) :
    ExecLeadsP prog pubIo memSize tape 8015 8021 (fun _ => True)
      (fun s u => u.mem = memWrite s.mem (t 3) (cell 0)) := by
  intro f s pc _ run
  obtain ⟨k,v,hk,hv,pv,⟨mv,_⟩,rv⟩ :=
    Initialize.exec_set (by decide) rom.reset f s pc trivial run
  exact ⟨k,v,hk,hv,pv,mv,rv⟩

theorem exec_test (rom : Checked prog) (le : i ≤ n) (cap : n ≤ 32) :
    ExecLeadsP prog pubIo memSize tape 8021 (if i = n then 8061 else 8029)
      (fun s => s.mem (t 3) = cell i ∧ s.mem (t 1) = cell n)
      (fun s u => u.mem = s.mem) :=
  Messages.exec_test (by decide) (by decide) (by decide) rom.guard le (cap.trans_lt (by decide))

private theorem exec_read (rom : Checked prog) (lt : i < 32) :
    ExecLeadsP prog pubIo memSize tape 8029 24330
      (fun s => s.mem (t 3) = cell i)
      (fun s u => let val := tape.witExt5 s.step
        u.r3 = Goldilocks.ofNat 8051 ∧
        u.mem = memWrite (memWrite (memWrite s.mem (t 4) val)
          (Hop3ProdRam.shardInterm+i) val) Ram.ARG0 val) := by
  obtain ⟨wit,c1⟩ := codeAt_split rom.input (n := 1) rfl
  obtain ⟨tmp,c2⟩ := codeAt_split c1 (n := 3) rfl
  obtain ⟨put,c3⟩ := codeAt_split c2 (n := 11) rfl
  obtain ⟨arg,call⟩ := codeAt_split c3 (n := 6) rfl
  intro f s pc idx run
  obtain ⟨j,p,hj,ht,pp,ep,rp⟩ := exec_readWitExt5 (codeAt_head wit) f s pc trivial run
  obtain ⟨k,v,hk,hv,pv,ev,rv⟩ := exec_emitStoreAbs (by decide) tmp j p pp trivial rp
  have mv : v.mem = memWrite s.mem (t 4) (tape.witExt5 s.step) := by rw [ev,ep]
  have addr : (v.mem (t 3)).c0.toNat + Hop3ProdRam.shardInterm = Hop3ProdRam.shardInterm+i := by
    rw [mv,memWrite_ne (by decide),idx]
    change (Goldilocks.ofNat i).toNat + _ = _
    rw [gl_toNat_ofNat_of_lt (lt.trans (by decide)),Nat.add_comm]
  obtain ⟨l,w,hl,hw,pw,⟨_,mw,_⟩,rw'⟩ :=
    exec_emitStoreIdxFrom (by decide) (by decide) put k v pv
      (by dsimp only; rw [addr,gl_order_val]; unfold Hop3ProdRam.shardInterm; omega) rv
  rw [addr,mv,memWrite_same] at mw
  obtain ⟨h,q,hh,hq,pq,mq,rq⟩ :=
    LookupCalls.exec_move (by decide) (by decide) arg l w pw trivial rw'
  rw [mw,memWrite_ne (by unfold t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.shardInterm; omega),
    memWrite_same] at mq
  obtain ⟨b,z,hb,hz,pz,ez,rz⟩ :=
    exec_jal (target := 24330) (by decide) (codeAt_head call) h q pq trivial rq
  exact ⟨b,z,by omega,by omega,pz,by rw [ez,mq]; exact ⟨rfl,rfl⟩,rz⟩

/-- Later iterations preserve all earlier intermediate cells. -/
def frame (i a : Nat) := VkSaved a ∧ a ≠ t 3 ∧ a ≠ t 4 ∧
  (a < Hop3ProdRam.shardInterm+i ∨ Hop3ProdRam.actS1Mat ≤ a)

theorem exec_step (rom : Checked prog) (lo : 10 ≤ sp) (hi : sp+6 < 42) (lt : i < 32)
    (size : 72+seen.length+40 < 2^32) :
    ExecLeadsP prog pubIo memSize tape 8029 8021
      (fun s => s.mem Ram.SP = cell sp ∧ s.mem (t 3) = cell i ∧
        NextRestart.Collecting tape s.mem g 4 seen ∧
        8*(handle s.mem+1040)+8 < Goldilocks.order)
      (fun s u => u.mem Ram.SP = cell sp ∧ u.mem (t 3) = cell (i+1) ∧
        u.mem (Hop3ProdRam.shardInterm+i) = tape.witExt5 s.step ∧
        NextRestart.Collecting tape u.mem g 4 (seen ++ ExtSlow.bytes (tape.witExt5 s.step)) ∧
        handle u.mem ≤ handle s.mem+1040 ∧ MemAgreeOn (frame i) s.mem u.mem) := by
  intro f s pc ⟨ss,idx,state,room⟩ run
  obtain ⟨j,p,hj,ht,pp,⟨ra,mp⟩,rp⟩ := exec_read rom lt f s pc idx run
  have low (a : Nat) (ha : a < Ram.ARG0) : p.mem a = s.mem a := by
    unfold Ram.ARG0 at ha
    rw [mp,memWrite_ne (by unfold Ram.ARG0; omega),
      memWrite_ne (by unfold Hop3ProdRam.shardInterm; omega),
      memWrite_ne (by unfold t Hop3ProdRam.t Hop3ProdRam.tBase; omega)]
  have live := NextRestart.congr state (m' := p.mem) (fun a _ h => low a (h.trans_lt (by decide)))
  obtain ⟨k,v,hk,hv,pv,⟨sv,cost,buf,keep⟩,rv⟩ :=
    ExtDispatch.exec_dirty (ret := 8051) (v := tape.witExt5 s.step)
      (bs := NextRestart.header 4 g ++ seen) (dom := 14) rom.dispatch lo hi (by decide)
      (by rw [List.length_append,NextRestart.header_length]; exact size) j p pp
      ⟨ra,(low _ (by decide)).trans ss,by rw [mp,memWrite_same],live.dirty,
        by rw [low _ (by decide)]; exact room,live.stream⟩ rp
  have app (a : Nat) (ha : VkSaved a) : v.mem a = p.mem a := by
    apply keep
    unfold ExtSlow.frame Ram.CALL_STACK_BASE
    unfold VkSaved Ram.CONST_ONE at ha
    omega
  have ciV : v.mem (t 3) = cell i := by
    rw [app _ (by decide),mp,memWrite_ne (by decide),
      memWrite_ne (by unfold t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.shardInterm; omega),
      memWrite_ne (by decide),idx]
  obtain ⟨l,w,hl,hw,pw,mw,rw'⟩ :=
    Messages.exec_advance (i := i) (by decide) (by decide) rom.next k v pv ciV rv
  have low' (a : Nat) (ha : a ≤ 95) : w.mem a = v.mem a := by
    rw [mw,memWrite_ne (by unfold t Hop3ProdRam.t Hop3ProdRam.tBase; omega)]
  have vstate : NextRestart.Collecting tape v.mem g 4
      (seen ++ ExtSlow.bytes (tape.witExt5 s.step)) := by
    apply NextRestart.change live (fun a l h => keep _ (.inr (.inl ⟨l,by omega⟩)))
    rw [← List.append_assoc]
    exact buf
  refine ⟨l,w,by omega,by omega,pw,⟨(low' _ (by decide)).trans sv,by rw [mw,memWrite_same],
    ?_,NextRestart.congr vstate (fun a _ h => low' a h),?_,?_⟩,rw'⟩
  · rw [mw,memWrite_ne (by unfold t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.shardInterm; omega),
      app _ (.inr (Nat.le_trans (by decide) (Nat.le_add_right _ _))),mp,
      memWrite_ne (by unfold Ram.ARG0 Hop3ProdRam.shardInterm; omega),memWrite_same]
  · unfold handle
    rw [low' _ (by decide)]
    rw [low _ (by decide)] at cost
    exact cost
  · rintro a ⟨ha,n3,n4,bound⟩
    unfold Hop3ProdRam.shardInterm Hop3ProdRam.actS1Mat at bound
    rw [mw,memWrite_ne n3,app a ha,mp,memWrite_ne (VkSaved.ne_arg ha),
      memWrite_ne (by unfold Hop3ProdRam.shardInterm; omega),memWrite_ne n4]

end Intermediate

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.Intermediate.main_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Intermediate.main_length

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.Intermediate.checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Intermediate.checked

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.Intermediate.exec_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Intermediate.exec_step

end Cryptix.CertiWHIR.Exec.Hop3Rom

import CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3MessageFingerprint

/-! # The two subroutine calls in a lookup accumulation step

Read the offset and length from the same row, pass its actual cells
to the fingerprint routine and check the extension inverse. The same
31 instructions are also used in the claim loop with different arrays.
-/

set_option autoImplicit false
set_option maxRecDepth 8192

namespace Cryptix.CertiWHIR.Exec.Hop3Rom

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7
open Cryptix.CertiWHIR.Hop4Air Cryptix.CertiWHIR.Hop3Air
open Cryptix.CertiWHIR.Exec.Ext5AirSound Cryptix.CertiWHIR.Exec.Hop4AirSound
open ProductionRom (checkAt checkAt_iff addresses)
open NextRestart (Mem cell handle)
open private Messages.test Messages.readTo Messages.advance Messages.zero Messages.exec_read
  from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3Messages

variable {prog : Array VmInstr} {pubIo : PubIoMap} {memSize : Nat} {tape : VmTape}
  {pc sp base ret n : Nat} {x y acc : GoldilocksExt5} {xs : Array Goldilocks}
  {idx offs lens vals i off : Nat}

namespace MessageAcc

abbrev t := Hop3ProdRam.t

def beginCode := MessageFp.clear Hop3ProdRam.totalLogup ++ Messages.zero (t 0)

private def firstArg (idx offs vals : Nat) :=
  emitLoadIdx offs idx ++ ([insAddi vals] ++ emitStoreR0Abs Ram.ARG0)

private def callFp (idx offs lens vals : Nat) :=
  firstArg idx offs vals ++ (Messages.readTo lens idx Ram.ARG1 ++ [insJal 18158])

private def inverse := emitLoadAbs Ram.RET0 ++ (emitExt5AddAbs Hop3ProdRam.beta ++ [insJal 20945])

def calls (idx offs lens vals : Nat) := callFp idx offs lens vals ++ inverse

def update := emitLoadIdx Hop3ProdRam.msgMult (t 0) ++ ([insMovFromR0 2] ++
  (emitLoadAbs Ram.RET0 ++ ([insMovToR0 2,insExt5MulR0] ++
    (emitExt5AddAbs Hop3ProdRam.totalLogup ++ emitStoreAbs Hop3ProdRam.totalLogup))))

def main := beginCode ++ (Messages.test Hop3ProdRam.nMsgs (t 0) 7687 ++
  (calls (t 0) Hop3ProdRam.msgArgoff Hop3ProdRam.msgArglen Hop3ProdRam.msgVals ++
    (update ++ Messages.advance (t 0) 7620)))

theorem main_length : main.length = 78 := by rfl

structure Checked (prog : Array VmInstr) : Prop where
  lookup : ProductionRom.checkLookupLimbs prog = true
  fp : CodeAt prog 18158 MessageFp.main
  inv : CodeAt prog 20945 (emitSubExt5Inv addresses.failPc)
  trap : FailTrap prog addresses.failPc
  init : CodeAt prog 7609 beginCode
  guard : CodeAt prog 7620 (Messages.test Hop3ProdRam.nMsgs (t 0) 7687)
  body : CodeAt prog 7628 (calls (t 0) Hop3ProdRam.msgArgoff Hop3ProdRam.msgArglen Hop3ProdRam.msgVals)
  total : CodeAt prog 7659 update
  advance : CodeAt prog 7677 (Messages.advance (t 0) 7620)

end MessageAcc

def ProductionRom.checkMessageAccumulator (prog : Array VmInstr) : Bool :=
  ProductionRom.checkLookupLimbs prog &&
  checkAt prog 18158 MessageFp.main &&
  checkAt prog 20945 (emitSubExt5Inv addresses.failPc) &&
  checkAt prog 7609 MessageAcc.main

namespace MessageAcc

theorem checked (ok : ProductionRom.checkMessageAccumulator prog = true) : Checked prog := by
  simp only [ProductionRom.checkMessageAccumulator,Bool.and_eq_true,checkAt_iff] at ok
  obtain ⟨⟨⟨earlier,fp⟩,inv⟩,caller⟩ := ok
  have trap := (LookupCalls.checked (Bool.and_eq_true_iff.mp earlier).1).dispatch.sub.failTrap
  obtain ⟨init,c1⟩ := codeAt_split caller (n := 11) rfl
  obtain ⟨test,c2⟩ := codeAt_split c1 (n := 8) rfl
  obtain ⟨body,c3⟩ := codeAt_split c2 (n := 31) rfl
  obtain ⟨total,inc⟩ := codeAt_split c3 (n := 18) rfl
  exact ⟨earlier,fp,inv,trap,init,test,body,total,inc⟩

def callFrame (sp a : Nat) := MessageFp.frame sp a ∧ a ≠ Ram.ARG0 ∧ a ≠ Ram.ARG1

theorem call_app {a : Nat} (hi : sp+1 < 42) (ha : StdRam.APP_BASE ≤ a) : callFrame sp a := by
  unfold callFrame MessageFp.frame StdRam.S0 StdRam.S1 StdRam.S2 Ram.ARG0 Ram.ARG1
    Ram.SP Ram.RET0
  unfold StdRam.APP_BASE at ha
  omega

theorem call_one (hi : sp+1 < 42) : callFrame sp Ram.CONST_ONE := by
  unfold callFrame MessageFp.frame StdRam.S0 StdRam.S1 StdRam.S2 Ram.ARG0 Ram.ARG1
    Ram.SP Ram.RET0 Ram.CONST_ONE
  omega

private theorem exec_ptr (a : idx < Goldilocks.order) (ord : offs+i < Goldilocks.order)
    (code : CodeAt prog pc (firstArg idx offs vals)) :
    ExecLeadsP prog pubIo memSize tape pc (pc+12)
      (fun s => s.mem idx = cell i ∧ s.mem (offs+i) = cell off)
      (fun s u => u.mem = memWrite s.mem Ram.ARG0 (cell (vals+off))) := by
  obtain ⟨read,c1⟩ := codeAt_split code (n := 6) rfl
  obtain ⟨add,save⟩ := codeAt_split c1 (n := 1) rfl
  intro f s hp ⟨index,ptr⟩ run
  have addr : (s.mem idx).c0.toNat + offs = offs+i := by
    rw [index]
    change (Goldilocks.ofNat i).toNat + offs = _
    rw [gl_toNat_ofNat_of_lt (by omega),Nat.add_comm]
  obtain ⟨g,t,hg,ht,pt,⟨_,_,get,mt,_,_⟩,rt⟩ :=
    exec_emitLoadIdx a read f s hp (by dsimp only; rw [addr]; exact ord) run
  obtain ⟨j,u,hj,hu,pu,eu,ru⟩ := exec_addi vals (codeAt_head add) g t pt trivial rt
  obtain ⟨k,w,hk,hw,pw,ew,rw'⟩ := exec_emitStoreR0Abs (by decide) save j u pu trivial ru
  refine ⟨k,w,by omega,by omega,pw,?_,rw'⟩
  rw [ew,eu,mt,get,addr,ptr]
  simp only [cell,GoldilocksExt5.embed,gl_add_ofNat_eq,Nat.add_comm off]

private theorem exec_args (low : StdRam.APP_BASE ≤ idx) (tab : StdRam.APP_BASE ≤ lens)
    (a : idx < Goldilocks.order) (p : offs+i < Goldilocks.order) (q : lens+i < Goldilocks.order)
    (code : CodeAt prog pc (callFp idx offs lens vals)) :
    ExecLeadsP prog pubIo memSize tape pc 18158
      (fun s => s.mem idx = cell i ∧ s.mem (offs+i) = cell off ∧ s.mem (lens+i) = cell n)
      (fun s u => u.r3 = Goldilocks.ofNat (pc+24) ∧
        u.mem = memWrite (memWrite s.mem Ram.ARG0 (cell (vals+off))) Ram.ARG1 (cell n)) := by
  obtain ⟨ptr,c1⟩ := codeAt_split code (n := 12) rfl
  obtain ⟨len,call⟩ := codeAt_split c1 (n := 11) rfl
  intro f s hp ⟨index,atOff,atLen⟩ run
  obtain ⟨g,t,hg,ht,pt,mt,rt⟩ :=
    exec_ptr (off := off) a p ptr f s hp ⟨index,atOff⟩ run
  unfold StdRam.APP_BASE at low tab
  obtain ⟨j,u,hj,hu,pu,mu,ru⟩ :=
    Messages.exec_read (val := Goldilocks.ofNat n) (dst := Ram.ARG1) a (by decide) q
      len g t pt ⟨by rw [mt,memWrite_ne (by unfold Ram.ARG0; omega),index],
        by rw [mt,memWrite_ne (by unfold Ram.ARG0; omega),atLen]⟩ rt
  obtain ⟨k,w,hk,hw,pw,ew,rw'⟩ :=
    exec_jal (target := 18158) (by decide) (codeAt_head call) j u pu trivial ru
  exact ⟨k,w,by omega,by omega,pw,by rw [ew,mu,mt]; exact ⟨rfl,rfl⟩,rw'⟩

theorem comm (x y : GoldilocksExt5) : x.add y = y.add x := by
  apply toModel_injective
  rw [ext5_toModel_add,ext5_toModel_add,add_comm]

private theorem exec_inverse (rom : Checked prog)
    (retOrd : pc+7 < Goldilocks.order) (code : CodeAt prog pc inverse) :
    ExecLeadsP prog pubIo memSize tape pc (pc+7)
      (fun s => s.mem Ram.RET0 = acc ∧ s.mem Hop3ProdRam.beta = x ∧
        s.mem Ram.CONST_ONE = GoldilocksExt5.one)
      (fun s u => x.add acc ≠ GoldilocksExt5.zero ∧
        u.mem Ram.RET0 = (x.add acc).inv ∧
        MemAgreeOn (fun a => a ≠ StdRam.S0 ∧ a ≠ Ram.RET0) s.mem u.mem) := by
  obtain ⟨load,c1⟩ := codeAt_split code (n := 3) rfl
  obtain ⟨add,call⟩ := codeAt_split c1 (n := 3) rfl
  intro f s hp ⟨out,beta,one⟩ run
  obtain ⟨g,t,hg,ht,pt,et,rt⟩ := exec_emitLoadAbs (by decide) load f s hp trivial run
  obtain ⟨j,u,hj,hu,pu,⟨mu,eu⟩,ru⟩ := MessageFp.exec_add (by decide) add g t pt trivial rt
  obtain ⟨k,w,hk,hw,pw,ew,rw'⟩ :=
    exec_jal (target := 20945) (by decide) (codeAt_head call) j u pu trivial ru
  have mw : w.mem = s.mem := by rw [ew,mu,et]
  have val : w.e = x.add acc := by rw [ew,eu,et,out,beta,comm]
  obtain ⟨l,z,hl,hz,pz,⟨ne,_,inv,_,keep⟩,rz⟩ :=
    exec_subExt5Inv rom.trap retOrd rom.inv k w pw ⟨by rw [ew],by rw [mw,one]⟩ rw'
  rw [mw] at keep
  rw [val] at ne inv
  exact ⟨l,z,by omega,by omega,pz,⟨ne,inv,keep⟩,rz⟩

/-- The inputs come from the actual row addresses and cells. Acceptance
of the inverse call forces the denominator to be nonzero. -/
theorem exec_calls (rom : Checked prog) (lo : 10 ≤ sp) (hi : sp+1 < 42)
    (ord : pc+31 < Goldilocks.order) (low : StdRam.APP_BASE ≤ idx)
    (tab : StdRam.APP_BASE ≤ lens) (data : StdRam.APP_BASE ≤ vals)
    (a : idx < Goldilocks.order) (p : offs+i < Goldilocks.order) (q : lens+i < Goldilocks.order)
    (bound : vals+off+xs.size < Goldilocks.order)
    (code : CodeAt prog pc (calls idx offs lens vals)) :
    ExecLeadsP prog pubIo memSize tape pc (pc+31)
      (fun s => s.mem Ram.SP = cell sp ∧ s.mem Ram.CONST_ONE = GoldilocksExt5.one ∧
        s.mem Hop3ProdRam.beta = x ∧ s.mem Hop3ProdRam.gamma = y ∧
        s.mem idx = cell i ∧ s.mem (offs+i) = cell off ∧ s.mem (lens+i) = cell xs.size ∧
        MessageFp.Cells s.mem (vals+off) xs)
      (fun s u => u.mem Ram.SP = cell sp ∧ x.add (fingerprint y xs) ≠ GoldilocksExt5.zero ∧
        u.mem Ram.RET0 = (x.add (fingerprint y xs)).inv ∧ MemAgreeOn (callFrame sp) s.mem u.mem) := by
  obtain ⟨args,inv⟩ := codeAt_split code (n := 24) rfl
  intro f s hp ⟨stack,one,beta,gamma,index,ar,sz,cells⟩ run
  obtain ⟨g,t,hg,ht,pt,⟨ra,mt⟩,rt⟩ :=
    exec_args (n := xs.size) (off := off) low tab a p q args f s hp ⟨index,ar,sz⟩ run
  have held (j : Nat) (h : j ≠ Ram.ARG0 ∧ j ≠ Ram.ARG1) : t.mem j = s.mem j := by
    rw [mt,memWrite_ne h.2,memWrite_ne h.1]
  have read : MessageFp.Cells t.mem (vals+off) xs := by
    intro j hj
    rw [held _ (by unfold Ram.ARG0 Ram.ARG1; unfold StdRam.APP_BASE at data; omega),
      cells j hj]
  obtain ⟨j,u,hj,hu,pu,⟨su,result,keep⟩,ru⟩ :=
    MessageFp.exec_fp (xs := xs) (y := y) (ret := pc+24) lo hi (by omega)
      (by omega) bound rom.fp g t pt
      ⟨ra,(held _ (by decide)).trans stack,by rw [mt,memWrite_ne (by decide),memWrite_same],
        by rw [mt,memWrite_same],(held _ (by decide)).trans gamma,read⟩ rt
  have stable : MemAgreeOn (callFrame sp) s.mem u.mem :=
    fun i h => (keep _ h.1).trans (held i h.2)
  obtain ⟨k,w,hk,hw,pw,⟨ne,value,app⟩,rw'⟩ :=
    exec_inverse (pc := pc+24) (acc := fingerprint y xs) (x := x) rom ord inv j u pu
      ⟨result,(stable _ (call_app hi (by decide))).trans beta,
        (stable _ (call_one hi)).trans one⟩ ru
  exact ⟨k,w,by omega,by omega,pw,⟨(app _ (by decide)).trans su,ne,value,
    fun i h => (app i ⟨h.1.2.2.1,h.1.2.2.2.2.2⟩).trans (stable i h)⟩,rw'⟩

end MessageAcc

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.MessageAcc.checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MessageAcc.checked

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.MessageAcc.exec_calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MessageAcc.exec_calls

end Cryptix.CertiWHIR.Exec.Hop3Rom

import CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase4GuardPayload

/-! # Reading the three opening commitments

The first reader computes the selected shard's header address. The next
two readers use the stage-two and quotient cells from the challenge
transcript. All three copy individual low limbs into the same scratch
slot before the indexed write to the commitment table.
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
open private Initialize.test Initialize.exec_test Initialize.setImm Initialize.exec_set
  Initialize.copy Initialize.exec_copy
  from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3Init
open private Messages.advance Messages.exec_advance Messages.test Messages.exec_test
  from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3Messages
open private ObserveVk.digest_preserved from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3Vk

variable {prog : Array VmInstr} {pubIo : PubIoMap} {memSize : Nat} {tape : VmTape}
  {pc base i sh n : Nat}

namespace BatchCom

inductive Slot where
  | stage1 | stage2 | quotient

def source (slot : Slot) (sh : Nat) := match slot with
  | .stage1 => Hop3ProdRam.hdrS1Com + 16*sh
  | .stage2 => Hop3ProdRam.s2Commit
  | .quotient => Hop3ProdRam.qCommit

def dest (slot : Slot) := match slot with
  | .stage1 => Hop3ProdRam.batCom
  | .stage2 => Hop3ProdRam.batCom+16
  | .quotient => Hop3ProdRam.batCom+32

def width (slot : Slot) := match slot with
  | .stage1 => 11
  | _ => 6

private def first (base : Nat) := emitLoadAbs (t 0) ++
  ([insScaleR0 16 base,insMovFromR0 2] ++
    (emitLoadAbs (t 7) ++ [insAddR 2,insMovFromR0 1,insLoadMem 0]))

def read (slot : Slot) := match slot with
  | .stage1 => first Hop3ProdRam.hdrS1Com
  | .stage2 => emitLoadIdx Hop3ProdRam.s2Commit (t 7)
  | .quotient => emitLoadIdx Hop3ProdRam.qCommit (t 7)

theorem read_length (slot : Slot) : (read slot).length = width slot := by cases slot <;> rfl

def step (pc : Nat) (slot : Slot) :=
  read slot ++ (emitStoreR0Abs (t 8) ++
    (emitStoreR0IdxFrom (dest slot) (t 7) (t 8) ++ Messages.advance (t 7) pc))

def exitPc (pc : Nat) (slot : Slot) := pc + 34 + width slot

def copy (pc : Nat) (slot : Slot) := Initialize.setImm 0 (t 7) ++
  (Initialize.test (t 7) 16 (exitPc (pc+6) slot) ++ step (pc+6) slot)

def cursors := Initialize.setImm 0 (t 3) ++ (emitStoreR0Abs (t 4) ++ emitStoreR0Abs (t 5))

def start := Initialize.copy (t 3) Hop3ProdRam.batMatStart ++
  (Initialize.setImm 0 (t 7) ++ Messages.test (t 1) (t 7) 8936)

def main := cursors ++ (copy 8391 .stage1 ++ (copy 8442 .stage2 ++ (copy 8488 .quotient ++ start)))

theorem main_length : main.length = 181 := rfl

structure Checked (prog : Array VmInstr) : Prop where
  reset : CodeAt prog 8375 cursors
  first : CodeAt prog 8391 (copy 8391 .stage1)
  second : CodeAt prog 8442 (copy 8442 .stage2)
  quotient : CodeAt prog 8488 (copy 8488 .quotient)
  guard : CodeAt prog 8534 start

end BatchCom

def ProductionRom.checkBatchCom (prog : Array VmInstr) : Bool :=
  ProductionRom.checkPoints prog && checkAt prog 8375 BatchCom.main

namespace BatchCom

theorem checked (ok : ProductionRom.checkBatchCom prog = true) : Checked prog := by
  have code := checkAt_iff.mp (Bool.and_eq_true_iff.mp ok).2
  obtain ⟨reset,c1⟩ := codeAt_split code (n := 16) rfl
  obtain ⟨first,c2⟩ := codeAt_split c1 (n := 51) rfl
  obtain ⟨second,c3⟩ := codeAt_split c2 (n := 46) rfl
  obtain ⟨quot,guard⟩ := codeAt_split c3 (n := 46) rfl
  exact ⟨reset,first,second,quot,guard⟩

private theorem exec_first (bound : base+16*sh+i < Goldilocks.order) (code : CodeAt prog pc (first base)) :
    ExecLeadsP prog pubIo memSize tape pc (pc+11)
      (fun s => s.mem (t 0) = cell sh ∧ s.mem (t 7) = cell i)
      (fun s u => u.mem = s.mem ∧ u.r0 = (s.mem (base+16*sh+i)).c0) := by
  obtain ⟨num,c1⟩ := codeAt_split code (n := 3) rfl
  obtain ⟨compute,c2⟩ := codeAt_split c1 (n := 2) rfl
  obtain ⟨limb,ops⟩ := codeAt_split c2 (n := 3) rfl
  intro f s hp ⟨shard,idx⟩ run
  obtain ⟨f1,s1,h1,t1,p1,e1,r1⟩ := exec_emitLoadAbs (by decide) num f s hp trivial run
  obtain ⟨f2,s2,h2,t2,p2,e2,r2⟩ :=
    exec_scaleR0 16 base (codeAt_head compute) f1 s1 p1 trivial r1
  obtain ⟨f3,s3,h3,t3,p3,e3,r3⟩ :=
    exec_movFromR0 2 (by decide) (compute 1 (by change 1 < 2; decide)) f2 s2 p2 trivial r2
  obtain ⟨f4,s4,h4,t4,p4,e4,r4⟩ := exec_emitLoadAbs (by decide) limb f3 s3 p3 trivial r3
  obtain ⟨f5,s5,h5,t5,p5,e5,r5⟩ :=
    exec_addR 2 (by decide) (codeAt_head ops) f4 s4 p4 trivial r4
  obtain ⟨f6,s6,h6,t6,p6,e6,r6⟩ :=
    exec_movFromR0 1 (by decide) (ops 1 (by decide)) f5 s5 p5 trivial r5
  obtain ⟨f7,s7,h7,t7,p7,⟨_,e7⟩,r7⟩ := exec_loadMem (off := 0) (ops 2 (by decide)) f6 s6 p6 trivial r6
  have baseVal : s3.r2 = Goldilocks.ofNat (base+16*sh) := by
    rw [e3,e2,e1,shard]
    simp only [VmState.setReg,cell,GoldilocksExt5.embed,gl_mul_ofNat_eq,gl_add_ofNat_eq,Nat.add_comm (16*sh) base]
  have keep : s3.mem = s.mem := by rw [e3,e2,e1]; rfl
  have addr : (s6.r1.add (Goldilocks.ofNat 0)).toNat = base+16*sh+i := by
    rw [e6,e5,e4]
    simp only [VmState.setReg,VmState.getReg,keep,baseVal,idx,cell,GoldilocksExt5.embed,
      gl_ofNat_zero,gl_add_zero,gl_add_ofNat_eq,Nat.add_comm i (base+16*sh)]
    exact gl_toNat_ofNat_of_lt bound
  have same : s6.mem = s.mem := by rw [e6,e5,e4]; exact keep
  refine ⟨f7,s7,by omega,by omega,p7,?_,r7⟩
  rw [e7,addr,same]
  exact ⟨rfl,rfl⟩

private theorem exec_fixed (bound : base+i < Goldilocks.order)
    (code : CodeAt prog pc (emitLoadIdx base (t 7))) :
    ExecLeadsP prog pubIo memSize tape pc (pc+6)
      (fun s => s.mem (t 7) = cell i)
      (fun s u => u.mem = s.mem ∧ u.r0 = (s.mem (base+i)).c0) := by
  intro f s hp idx run
  have addr : (s.mem (t 7)).c0.toNat + base = base+i := by
    rw [idx]
    change (Goldilocks.ofNat i).toNat + _ = _
    rw [gl_toNat_ofNat_of_lt (by omega),Nat.add_comm]
  obtain ⟨j,p,hj,ht,pp,⟨_,_,val,mp,_⟩,rp⟩ :=
    exec_emitLoadIdx (by decide) code f s hp (by dsimp only; rw [addr]; exact bound) run
  rw [addr] at val
  exact ⟨j,p,hj,ht,pp,⟨mp,val⟩,rp⟩

theorem exec_read {slot : Slot} (valid : sh < 8) (lt : i < 16)
    (code : CodeAt prog pc (read slot)) :
    ExecLeadsP prog pubIo memSize tape pc (pc+width slot)
      (fun s => s.mem (t 0) = cell sh ∧ s.mem (t 7) = cell i)
      (fun s u => u.mem = s.mem ∧ u.r0 = (s.mem (source slot sh+i)).c0) := by
  intro f s hp ⟨shard,idx⟩ run
  cases slot with
  | stage1 =>
    exact exec_first (base := Hop3ProdRam.hdrS1Com) (i := i) (sh := sh)
      (by unfold Hop3ProdRam.hdrS1Com Goldilocks.order; omega) code f s hp ⟨shard,idx⟩ run
  | stage2 =>
    exact exec_fixed (base := Hop3ProdRam.s2Commit) (i := i)
      (by unfold Hop3ProdRam.s2Commit Goldilocks.order; omega) code f s hp idx run
  | quotient =>
    exact exec_fixed (base := Hop3ProdRam.qCommit) (i := i)
      (by unfold Hop3ProdRam.qCommit Goldilocks.order; omega) code f s hp idx run

end BatchCom

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.BatchCom.main_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BatchCom.main_length

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.BatchCom.checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BatchCom.checked

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.BatchCom.exec_read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BatchCom.exec_read

end Cryptix.CertiWHIR.Exec.Hop3Rom

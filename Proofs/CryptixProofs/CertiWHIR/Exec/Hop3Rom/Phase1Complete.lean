import CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase1Chunks

/-! # Optional preprocessing commitment at the end of the system decoder

The checked program accepts exactly the flags zero and one. The branch
must agree with the running rank of preprocessed circuits. Only the second
branch reads the sixteen commitment limbs. In either case the key hash
starts at the same PC with the original stack and allocation cursor.
-/

set_option autoImplicit false
set_option maxRecDepth 8192

namespace Cryptix.CertiWHIR.Exec.Hop3Rom

open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Blake2b Cryptix.CertiFRI.P3.V7
open Cryptix.CertiWHIR.Blake2b512Air Cryptix.CertiWHIR.Hop4Air Cryptix.CertiWHIR.Hop3Air
open Cryptix.CertiWHIR.Exec.Ext5AirSound Cryptix.CertiWHIR.Exec.Hop4AirSound
open ProductionRom (addresses checkAt checkAt_iff)
open private Nodes.scalar Nodes.exec_scalar from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase1Nodes
open private Initialize.setImm Initialize.exec_set from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3Init

variable {prog : Array VmInstr} {pubIo : PubIoMap} {tape : VmTape} {rank : Nat}

namespace Prep

private abbrev cell (n : Nat) := GoldilocksExt5.embed (Goldilocks.ofNat n)
private abbrev t := Hop3ProdRam.t
private abbrev exec (prog : Array VmInstr) (pubIo : PubIoMap) (tape : VmTape) :=
  ExecLeadsP prog pubIo hop3Cdhz25ProdConfig.memSize tape

private def select := Nodes.scalar Hop3ProdRam.hasPrep ++
  (emitBeqImm 0 3603 ++ (emitBeqImm 1 3610 ++ [insJmp addresses.failPc]))

private def absent := emitLoadAbs (t 6) ++ (emitBneImmFail 0 addresses.failPc ++ [insJmp 3624])

private def present := emitLoadAbs (t 6) ++ (emitBeqImm 0 addresses.failPc ++
  (Initialize.setImm Hop3ProdRam.prepCommit Ram.ARG0 ++ [insJal addresses.readDig16Pc]))

def main := select ++ (absent ++ present)

theorem main_length : main.length = 36 := by rfl

def frame (a : Nat) : Prop :=
  Zeros.protectedRam a ∧ a ≠ Hop3ProdRam.hasPrep ∧
    ¬ (Hop3ProdRam.prepCommit ≤ a ∧ a < Hop3ProdRam.prepCommit + 16)

def Result (m : Nat → GoldilocksExt5) (rank : Nat) : Prop :=
  (rank = 0 ∧ m Hop3ProdRam.hasPrep = cell 0) ∨
  (0 < rank ∧ m Hop3ProdRam.hasPrep = cell 1 ∧ ∃ d, DigestLimbsAt m Hop3ProdRam.prepCommit d)

end Prep

def ProductionRom.checkDecoder (prog : Array VmInstr) : Bool :=
  ProductionRom.checkChunks prog && checkAt prog 3588 Prep.main

namespace Prep

private theorem select_flag (subs : Hop3Phase2SubsCode prog addresses) (code : CodeAt prog 3588 select)
    {s : VmState} {f : Nat} (hp : s.pc = 3588)
    (run : runMicroVmFuel prog pubIo hop3Cdhz25ProdConfig.memSize tape f s = some true) :
    ∃ (g : Nat) (u : VmState), g < f ∧ s.step < u.step ∧
      ((u.pc = 3603 ∧ u.mem = memWrite s.mem Hop3ProdRam.hasPrep (cell 0)) ∨
       (u.pc = 3610 ∧ u.mem = memWrite s.mem Hop3ProdRam.hasPrep (cell 1))) ∧
      runMicroVmFuel prog pubIo hop3Cdhz25ProdConfig.memSize tape g u = some true := by
  obtain ⟨read,c1⟩ := codeAt_split code (n := 6) rfl
  obtain ⟨zero,c2⟩ := codeAt_split c1 (n := 4) rfl
  obtain ⟨one,fail⟩ := codeAt_split c2 (n := 4) rfl
  obtain ⟨i,b,hi,hb,pb,⟨x,bx,mb⟩,rb⟩ :=
    Nodes.exec_scalar (by decide) read f s hp trivial run
  obtain ⟨j,c,hj,hc,rc,branch⟩ := exec_emitBeqImm_split (by decide) zero pb rb
  rcases branch with ⟨eq,ec⟩ | ⟨_,ec⟩
  · exact ⟨j,c,hj.trans hi,hb.trans hc,.inl ⟨by rw [ec],by rw [ec]; dsimp only; rw [mb,← bx,eq]⟩,rc⟩
  obtain ⟨k,w,hk,hw,rw',choice⟩ :=
    exec_emitBeqImm_split (by decide) one (show c.pc = _ by rw [ec]) rc
  rcases choice with ⟨eq,ew⟩ | ⟨_,ew⟩
  · have same : b.r0 = Goldilocks.ofNat 1 := by rw [ec] at eq; exact eq
    exact ⟨k,w,by omega,by omega,.inr ⟨by rw [ew],by rw [ew,ec]; dsimp only; rw [mb,← bx,same]⟩,rw'⟩
  obtain ⟨g,u,_,_,pu,_,ru⟩ :=
    exec_jmp (by decide) (codeAt_head fail) k w (by rw [ew]) trivial rw'
  exact False.elim (subs.failTrap.never_accepts pu ru)

private theorem no_commit (subs : Hop3Phase2SubsCode prog addresses)
    (code : CodeAt prog 3603 absent) (bound : rank ≤ Hop3ProdRam.maxCirc) :
    exec prog pubIo tape 3603 3624 (fun s => s.mem (t 6) = cell rank)
      (fun s u => rank = 0 ∧ u.mem = s.mem) := by
  obtain ⟨read,c1⟩ := codeAt_split code (n := 3) rfl
  obtain ⟨test,jump⟩ := codeAt_split c1 (n := 3) rfl
  intro f s hp input run
  obtain ⟨g,u,hg,hu,pu,eu,ru⟩ := exec_emitLoadAbs (by decide) read f s hp trivial run
  obtain ⟨j,v,hj,hv,pv,⟨eq,ev⟩,rv⟩ := exec_emitBneImmFail subs.failTrap test g u pu trivial ru
  obtain ⟨l,w,hl,hw,pw,ew,rw'⟩ := exec_jmp (by decide) (codeAt_head jump) j v pv trivial rv
  rw [eu,input] at eq
  have value : Goldilocks.ofNat rank = Goldilocks.ofNat 0 := eq
  have small : rank < Goldilocks.order := bound.trans_lt (by decide)
  have n := congrArg Goldilocks.toNat value
  rw [gl_toNat_ofNat_of_lt small,gl_toNat_ofNat_of_lt (by decide)] at n
  exact ⟨l,w,by omega,by omega,pw,⟨n,by rw [ew,ev,eu]⟩,rw'⟩

private theorem with_commit (subs : Hop3Phase2SubsCode prog addresses)
    (code : CodeAt prog 3610 present) :
    exec prog pubIo tape 3610 3624
      (fun s => s.mem (t 6) = cell rank ∧ s.mem Ram.SP = cell Ram.CALL_STACK_BASE)
      (fun s u => 0 < rank ∧ (∃ d, DigestLimbsAt u.mem Hop3ProdRam.prepCommit d) ∧
        MemAgreeOn (fun a => Zeros.protectedRam a ∧
          ¬ (Hop3ProdRam.prepCommit ≤ a ∧ a < Hop3ProdRam.prepCommit+16)) s.mem u.mem) := by
  obtain ⟨read,c1⟩ := codeAt_split code (n := 3) rfl
  obtain ⟨test,c2⟩ := codeAt_split c1 (n := 4) rfl
  obtain ⟨arg,call⟩ := codeAt_split c2 (n := 6) rfl
  intro f s hp ⟨idx,sp⟩ run
  obtain ⟨g,u,hg,hu,pu,eu,ru⟩ := exec_emitLoadAbs (by decide) read f s hp trivial run
  obtain ⟨j,v,hj,hv,pv,⟨ne,ev⟩,rv⟩ := exec_emitBeqImm_fail subs.failTrap test g u pu trivial ru
  have pos : 0 < rank := Nat.pos_of_ne_zero (fun z => ne (by rw [eu,idx,z]; rfl))
  obtain ⟨k,w,hk,hw,pw,⟨mw,_⟩,rw'⟩ :=
    Initialize.exec_set (a := Ram.ARG0) (v := Hop3ProdRam.prepCommit) (by decide)
      arg j v pv trivial rv
  obtain ⟨l,y,hl,hy,py,ey,ry⟩ :=
    exec_jal (target := addresses.readDig16Pc) (by decide) (codeAt_head call) k w pw trivial rw'
  have before : y.mem = memWrite s.mem Ram.ARG0 (cell Hop3ProdRam.prepCommit) := by
    rw [ey]; dsimp only; rw [mw,ev,eu]
  obtain ⟨r,z,hr,hz,pz,⟨d,limbs,stack,app⟩,rz⟩ :=
    exec_subH3ReadDigest16 (dst := Hop3ProdRam.prepCommit) (retPc := 3624)
      subs.failTrap (by decide) subs.readDigOrd (by decide)
      ⟨by decide,by decide,by decide,fun a ha => by
        unfold Ram.CALL_STACK_BASE at ha
        unfold Hop3ProdRam.prepCommit; omega⟩ subs.cReadDig16 l y py
      ⟨by rw [ey],by rw [before,memWrite_same]; rfl,Ram.CALL_STACK_BASE,
        by rw [before,memWrite_ne (by decide),sp],le_rfl,by decide⟩ ry
  refine ⟨r,z,by omega,by omega,pz,⟨pos,⟨d,limbs⟩,?_⟩,rz⟩
  intro a ha
  obtain ⟨live,out⟩ := ha
  by_cases eq : a = Ram.SP
  · subst a; rw [stack,before,memWrite_ne (by decide)]
  unfold Zeros.protectedRam Ram.B2_NEXT_H Ram.CONST_ONE StdRam.APP_BASE at live
  rw [app a ⟨eq,by unfold Ram.CALL_STACK_BASE; unfold Ram.SP at eq live; omega,
      by unfold Ram.STD_S6; omega,by unfold Ram.STD_S7; omega,out⟩,
    before,memWrite_ne (by unfold Ram.ARG0; omega)]

end Prep

/-- Final system-parser branch, immediately before the key preimage.
The checked subroutine reads all limbs only when the circuit rank is positive. -/
theorem ProductionRom.commitment (ok : ProductionRom.checkDecoder prog = true)
    (bound : rank ≤ Hop3ProdRam.maxCirc) :
    ExecLeadsP prog pubIo hop3Cdhz25ProdConfig.memSize tape 3588 3624
      (fun s => s.mem (Hop3ProdRam.t 6) = GoldilocksExt5.embed (Goldilocks.ofNat rank) ∧
        s.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat Ram.CALL_STACK_BASE))
      (fun s u => Prep.Result u.mem rank ∧ MemAgreeOn Prep.frame s.mem u.mem) := by
  obtain ⟨all,code⟩ := Bool.and_eq_true_iff.mp ok
  simp only [ProductionRom.checkChunks,ProductionRom.checkWidths,ProductionRom.checkLookups,
    ProductionRom.checkZeros,ProductionRom.checkNodes,ProductionRom.checkEntry,Bool.and_eq_true] at all
  obtain ⟨_,_,_,subs,_⟩ := ProductionRom.checked all.1.1.1.1.1.1
  obtain ⟨select,body⟩ := codeAt_split (checkAt_iff.mp code) (n := 15) rfl
  obtain ⟨no,yes⟩ := codeAt_split body (n := 7) rfl
  intro f s hp ⟨idx,sp⟩ run
  obtain ⟨g,u,hg,hu,branch,ru⟩ := Prep.select_flag subs select hp run
  rcases branch with ⟨pu,mu⟩ | ⟨pu,mu⟩
  · obtain ⟨j,v,hj,hv,pv,⟨eq,mv⟩,rv⟩ :=
      Prep.no_commit subs no bound g u pu (by dsimp only; rw [mu,memWrite_ne (by decide)]; exact idx) ru
    refine ⟨j,v,hj.trans hg,hu.trans hv,pv,
      ⟨.inl ⟨eq,by rw [mv,mu,memWrite_same]⟩,?_⟩,rv⟩
    intro a ha
    rw [mv,mu,memWrite_ne ha.2.1]
  · obtain ⟨j,v,hj,hv,pv,⟨pos,dig,app⟩,rv⟩ :=
      Prep.with_commit (rank := rank) subs yes g u pu
        ⟨by rw [mu,memWrite_ne (by decide),idx],by rw [mu,memWrite_ne (by decide),sp]⟩ ru
    refine ⟨j,v,hj.trans hg,hu.trans hv,pv,⟨.inr ⟨pos,?_,dig⟩,?_⟩,rv⟩
    · rw [app _ (by unfold Zeros.protectedRam; decide),mu,memWrite_same]
    · intro a ha
      rw [app _ ⟨ha.1,ha.2.2⟩,mu,memWrite_ne ha.2.1]

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.Prep.main_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Prep.main_length

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.commitment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProductionRom.commitment

end Cryptix.CertiWHIR.Exec.Hop3Rom

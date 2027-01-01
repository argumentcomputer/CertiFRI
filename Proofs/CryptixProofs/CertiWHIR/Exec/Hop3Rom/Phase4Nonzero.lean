import CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase4ZetaPayload
import CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase1System

/-! # The five-limb nonzero guard

Every limb takes its own short-circuit branch. Only five zero limbs in
succession reach the production failure jump. The same guard rejects
points whose iterated square is one after subtracting the one cell.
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
open ProductionRom (addresses)

variable {prog : Array VmInstr} {pubIo : PubIoMap} {memSize : Nat} {tape : VmTape}
  {pc dst i addr : Nat} {x : GoldilocksExt5}

namespace PointCheck

private def limbs (dst : Nat) : Nat → Nat → Nat → List VmInstr
  | 0, _, _ => [insJmp addresses.failPc]
  | n+1, i, pc => [insExt5GetLimb i] ++
    (emitBneImmSkip 0 dst (pc+6) ++ limbs dst n (i+1) (pc+6))

def nonzero (pc : Nat) := limbs (pc+31) 5 0 pc

theorem nonzero_length (pc : Nat) : (nonzero pc).length = 31 := rfl

private theorem exec_limbs (fail : FailTrap prog addresses.failPc)
    (dest : dst < Goldilocks.order) (n : Nat) (size : i+n = 5)
    (small : pc+6*n < Goldilocks.order) (code : CodeAt prog pc (limbs dst n i pc)) :
    ExecLeadsP prog pubIo memSize tape pc dst
      (fun s => ∀ j, j < i → ext5GetLimb s.e j = Goldilocks.ofNat 0)
      (fun s u => u.mem = s.mem ∧ s.e ≠ GoldilocksExt5.zero) := by
  induction n generalizing pc i with
  | zero =>
    intro f s hp _ run
    rw [limbs] at code
    obtain ⟨j,p,_,_,pp,_,rp⟩ := exec_jmp fail.lt_order (codeAt_head code) f s hp trivial run
    exact False.elim (fail.never_accepts pp rp)
  | succ n ih =>
    intro f s hp seen run
    rw [limbs] at code
    obtain ⟨read,c1⟩ := codeAt_split code (n := 1) rfl
    obtain ⟨branch,tail⟩ := codeAt_split c1 (n := 5) rfl
    obtain ⟨j,p,hj,ht,pp,ep,rp⟩ :=
      exec_ext5GetLimb i (by omega) (codeAt_head read) f s hp trivial run
    obtain ⟨k,v,hk,hv,rv,jump⟩ :=
      exec_emitBneImmSkip_split (pc := pc+1) (val := 0) dest (by omega) branch pp rp
    have val : p.r0 = ext5GetLimb s.e i := by rw [ep]
    rcases jump with ⟨eq,ev⟩ | ⟨ne,ev⟩
    · have pv : v.pc = pc+6 := by rw [ev]
      have ext : v.e = s.e := by rw [ev,ep]
      have zero : ∀ j, j < i+1 → ext5GetLimb v.e j = Goldilocks.ofNat 0 := by
        intro j hj
        rw [ext]
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h|h
        · exact seen j h
        · rw [h,← val,eq]
      obtain ⟨l,w,hl,hw,pw,⟨mw,ok⟩,rw'⟩ :=
        ih (i := i+1) (pc := pc+6) (by omega) (by omega) tail k v pv zero rv
      exact ⟨l,w,by omega,by omega,pw,⟨by rw [mw,ev,ep],ext ▸ ok⟩,rw'⟩
    · refine ⟨k,v,hk.trans hj,ht.trans hv,by rw [ev],⟨by rw [ev,ep],?_⟩,rv⟩
      intro h
      apply ne
      rw [val,h]
      unfold ext5GetLimb
      split <;> rfl

theorem exec_nonzero (fail : FailTrap prog addresses.failPc)
    (small : pc+31 < Goldilocks.order) (code : CodeAt prog pc (nonzero pc)) :
    ExecLeadsP prog pubIo memSize tape pc (pc+31) (fun _ => True)
      (fun s u => u.mem = s.mem ∧ s.e ≠ GoldilocksExt5.zero) := by
  intro f s hp _ run
  exact exec_limbs (i := 0) fail small 5 rfl (by omega) code f s hp (by simp) run

def checkValue (pc addr : Nat) := emitLoadAbs addr ++ nonzero (pc+3)

theorem exec_value (fail : FailTrap prog addresses.failPc)
    (small : pc+34 < Goldilocks.order) (low : addr < Goldilocks.order)
    (code : CodeAt prog pc (checkValue pc addr)) :
    ExecLeadsP prog pubIo memSize tape pc (pc+34)
      (fun s => s.mem addr = x) (fun s u => u.mem = s.mem ∧ x ≠ GoldilocksExt5.zero) := by
  obtain ⟨load,test⟩ := codeAt_split code (n := 3) rfl
  intro f s hp value run
  obtain ⟨j,p,hj,ht,pp,ep,rp⟩ := exec_emitLoadAbs low load f s hp trivial run
  obtain ⟨k,v,hk,hv,pv,⟨mv,ok⟩,rv⟩ := exec_nonzero fail small test j p pp trivial rp
  have eq : p.e = x := by rw [ep]; exact value
  exact ⟨k,v,hk.trans hj,ht.trans hv,pv,⟨by rw [mv,ep],eq ▸ ok⟩,rv⟩

def checkPower (pc : Nat) :=
  emitLoadAbs Ram.RET0 ++ (emitExt5SubAbs Ram.CONST_ONE ++ nonzero (pc+6))

private theorem exec_sub (code : CodeAt prog pc (emitExt5SubAbs Ram.CONST_ONE)) :
    ExecLeadsP prog pubIo memSize tape pc (pc+3) (fun _ => True)
      (fun s u => u.mem = s.mem ∧ u.e = s.e.sub (s.mem Ram.CONST_ONE)) := by
  intro f s hp _ run
  obtain ⟨g,t,hg,ht,pt,et,rt⟩ :=
    exec_emitSetReg_ne0 (dst := 1) (by decide) (by decide) (codeAt_append_left code) f s hp trivial run
  obtain ⟨j,u,hj,hu,pu,⟨_,eu⟩,ru⟩ :=
    exec_ext5SubMem (codeAt_head (codeAt_append_right code)) g t pt trivial rt
  refine ⟨j,u,hj.trans hg,ht.trans hu,pu,?_,ru⟩
  rw [eu,et]
  simp only [VmState.setReg,gl_ofNat_zero,gl_add_zero,
    gl_toNat_ofNat_of_lt (show Ram.CONST_ONE < Goldilocks.order by decide),and_self]

theorem exec_power (fail : FailTrap prog addresses.failPc) (small : pc+37 < Goldilocks.order)
    (code : CodeAt prog pc (checkPower pc)) :
    ExecLeadsP prog pubIo memSize tape pc (pc+37)
      (fun s => s.mem Ram.RET0 = x ∧ s.mem Ram.CONST_ONE = GoldilocksExt5.one)
      (fun s u => u.mem = s.mem ∧ x ≠ GoldilocksExt5.one) := by
  obtain ⟨load,c1⟩ := codeAt_split code (n := 3) rfl
  obtain ⟨sub,test⟩ := codeAt_split c1 (n := 3) rfl
  intro f s hp ⟨value,one⟩ run
  obtain ⟨j,p,hj,ht,pp,ep,rp⟩ := exec_emitLoadAbs (by decide) load f s hp trivial run
  obtain ⟨k,v,hk,hv,pv,⟨mv,ev⟩,rv⟩ := exec_sub sub j p pp trivial rp
  obtain ⟨l,w,hl,hw,pw,⟨mw,ok⟩,rw'⟩ := exec_nonzero fail small test k v pv trivial rv
  refine ⟨l,w,by omega,by omega,pw,⟨by rw [mw,mv,ep],?_⟩,rw'⟩
  intro h
  apply ok
  rw [ev,ep]
  dsimp only
  rw [value,one,h]
  apply toModel_injective
  rw [ext5_toModel_sub,sub_self,ext5_toModel_zero]

end PointCheck

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.PointCheck.exec_nonzero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PointCheck.exec_nonzero

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.PointCheck.exec_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PointCheck.exec_value

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.PointCheck.exec_power' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PointCheck.exec_power

end Cryptix.CertiWHIR.Exec.Hop3Rom

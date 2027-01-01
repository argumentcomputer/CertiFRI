import CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase4Nonzero

/-! # Repeated squaring in the production point checks

The caller provides a field element in ARG0 and a bounded exponent
counter in ARG1. The checked routine at 20965 repeatedly squares RET0,
decrements S0, then returns through the actual saved stack slot.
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
open private Initialize.test Initialize.exec_test Initialize.copy Initialize.exec_copy
  from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3Init
open private LookupCalls.move LookupCalls.exec_move
  from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3LookupCalls
open private MessageFp.exec_mul from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3MessageFingerprint

variable {prog : Array VmInstr} {pubIo : PubIoMap} {memSize : Nat} {tape : VmTape}
  {sp n ret : Nat} {x : GoldilocksExt5}

namespace PointCheck

private def start := emitPushRa ++
  (LookupCalls.move Ram.ARG0 Ram.RET0 ++ Initialize.copy Ram.ARG1 StdRam.S0)

private def dec := [insSubi 1] ++ emitStoreR0Abs StdRam.S0

private def square := emitLoadAbs Ram.RET0 ++
  (emitExt5MulAbs Ram.RET0 ++ (emitStoreAbs Ram.RET0 ++ [insJmp 20993]))

private def body := Initialize.test StdRam.S0 0 21016 ++ (dec ++ square)

private theorem power_code : emitSubExt5Pow2 20965 = start ++ (body ++ emitPopRaAndRet) := rfl

private theorem dec_step (small : n+1 < Goldilocks.order) (code : CodeAt prog 21000 dec) :
    ExecLeadsP prog pubIo memSize tape 21000 21006
      (fun s => s.r0 = Goldilocks.ofNat (n+1))
      (fun s u => u.mem = memWrite s.mem StdRam.S0 (cell n)) := by
  intro f s hp value run
  obtain ⟨g,p,hg,ht,pp,ep,rp⟩ := exec_subi 1 (codeAt_head code) f s hp trivial run
  obtain ⟨k,w,hk,hw,pw,ew,rw'⟩ :=
    exec_emitStoreR0Abs (addr := StdRam.S0) (by decide) (codeAt_append_right code)
      g p pp trivial rp
  have sub : s.r0.sub (Goldilocks.ofNat 1) = Goldilocks.ofNat n := by
    rw [value]
    apply gl_eq_of_toNat_eq
    have a := gl_toNat_ofNat_of_lt small
    have b : (Goldilocks.ofNat 1).toNat = 1 := by decide
    rw [gl_sub_toNat_of_le (by rw [a,b]; omega),a,b,
      gl_toNat_ofNat_of_lt (show n < Goldilocks.order by omega),Nat.add_sub_cancel]
  exact ⟨k,w,hk.trans hg,ht.trans hw,pw,by rw [ew,ep]; simp only [sub,cell],rw'⟩

private theorem square_step (code : CodeAt prog 21006 square) :
    ExecLeadsP prog pubIo memSize tape 21006 20993
      (fun s => s.mem Ram.RET0 = x)
      (fun s u => u.mem = memWrite s.mem Ram.RET0 (x.mul x)) := by
  obtain ⟨load,c1⟩ := codeAt_split code (n := 3) rfl
  obtain ⟨mul,c2⟩ := codeAt_split c1 (n := 3) rfl
  obtain ⟨put,jump⟩ := codeAt_split c2 (n := 3) rfl
  intro f s hp value run
  obtain ⟨j,p,hj,ht,pp,ep,rp⟩ := exec_emitLoadAbs (by decide) load f s hp trivial run
  obtain ⟨k,v,hk,hv,pv,⟨mv,ev⟩,rv⟩ := MessageFp.exec_mul (by decide) mul j p pp trivial rp
  obtain ⟨l,w,hl,hw,pw,ew,rw'⟩ := exec_emitStoreAbs (by decide) put k v pv trivial rv
  obtain ⟨d,z,hd,hz,pz,ez,rz⟩ := exec_jmp (by decide) (codeAt_head jump) l w pw trivial rw'
  refine ⟨d,z,by omega,by omega,pz,?_,rz⟩
  rw [ez,ew,ev,mv,ep]
  dsimp only
  rw [value]

private def stable (a : Nat) := a ≠ Ram.RET0 ∧ a ≠ StdRam.S0

private theorem square_first {F : Type} [FieldOps F] (x : F) (n : Nat) :
    fieldPowTwo (x*x) n = fieldPowTwo x (n+1) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [fieldPowTwo,ih]; rfl

private theorem loop (code : CodeAt prog 20993 body) (small : n < Goldilocks.order) :
    ExecLeadsP prog pubIo memSize tape 20993 21016
      (fun s => s.mem Ram.RET0 = x ∧ s.mem StdRam.S0 = cell n)
      (fun s u => u.mem Ram.RET0 = fieldPowTwo x n ∧ MemAgreeOn stable s.mem u.mem) := by
  obtain ⟨test,c1⟩ := codeAt_split code (n := 7) rfl
  obtain ⟨decCode,squareCode⟩ := codeAt_split c1 (n := 6) rfl
  induction n generalizing x with
  | zero =>
    intro f s pc ⟨value,count⟩ run
    obtain ⟨j,p,hj,ht,pp,⟨mp,_⟩,rp⟩ := Initialize.exec_test (n := 0) (by decide) (by decide)
      small (by decide) test f s pc count run
    rw [ite_eq_left rfl] at pp
    exact ⟨j,p,hj,ht,pp,⟨by rw [mp,value]; rfl,by rw [mp]; exact memAgreeOn_refl⟩,rp⟩
  | succ n ih =>
    intro f s pc ⟨value,count⟩ run
    obtain ⟨j,p,hj,ht,pp,⟨mp,val⟩,rp⟩ := Initialize.exec_test (n := n+1) (by decide) (by decide)
      small (by decide) test f s pc count run
    rw [ite_eq_right (Nat.succ_ne_zero _)] at pp
    obtain ⟨k,v,hk,hv,pv,mv,rv⟩ := dec_step small decCode j p pp val rp
    obtain ⟨l,w,hl,hw,pw,mw,rw'⟩ := square_step (x := x) squareCode k v pv
      (by dsimp only; rw [mv,memWrite_ne (by decide),mp,value]) rv
    obtain ⟨d,z,hd,hz,pz,⟨out,keep⟩,rz⟩ :=
      ih (x := x.mul x) (by omega) l w pw
        ⟨by rw [mw,memWrite_same],by rw [mw,memWrite_ne (by decide),mv,memWrite_same]⟩ rw'
    refine ⟨d,z,by omega,by omega,pz,⟨out.trans (square_first x n),?_⟩,rz⟩
    intro a ha
    rw [keep _ ha,mw,memWrite_ne ha.1,mv,memWrite_ne ha.2,mp]

/-- This routine touches only RET0, the counter and the current stack
slot. In particular it preserves the challenger and all public tables. -/
def powerFrame (a : Nat) := a = Ram.B2_NEXT_H ∨ (42 ≤ a ∧ a < 100) ∨ StdRam.APP_BASE ≤ a

theorem exec_pow_two (code : CodeAt prog 20965 (emitSubExt5Pow2 20965))
    (lo : 10 ≤ sp) (hi : sp+1 < 42) (small : n < Goldilocks.order) (ord : ret < Goldilocks.order) :
    ExecLeadsP prog pubIo memSize tape 20965 ret
      (fun s => s.r3 = Goldilocks.ofNat ret ∧ s.mem Ram.SP = cell sp ∧
        s.mem Ram.ARG0 = x ∧ s.mem Ram.ARG1 = cell n)
      (fun s u => u.mem Ram.SP = cell sp ∧ u.mem Ram.RET0 = fieldPowTwo x n ∧
        MemAgreeOn powerFrame s.mem u.mem) := by
  rw [power_code] at code
  obtain ⟨init,c1⟩ := codeAt_split code (n := 28) rfl
  obtain ⟨push,c2⟩ := codeAt_split init (n := 14) rfl
  obtain ⟨copy,num⟩ := codeAt_split c2 (n := 6) rfl
  obtain ⟨loopCode,pop⟩ := codeAt_split c1 (n := 23) rfl
  intro f s pc ⟨ra,stack,arg,number⟩ run
  obtain ⟨j,p,hj,ht,pp,mp,rp⟩ :=
    exec_emitPushRa_at (sp := sp) (retPc := ret) lo hi push f s pc ⟨ra,stack⟩ run
  obtain ⟨k,v,hk,hv,pv,mv,rv⟩ :=
    LookupCalls.exec_move (by decide) (by decide) copy j p pp trivial rp
  obtain ⟨l,w,hl,hw,pw,mw,rw'⟩ :=
    Initialize.exec_copy (by decide) (by decide) num k v pv trivial rv
  have first : w.mem Ram.RET0 = x := by
    rw [mw,memWrite_ne (by decide),mv,memWrite_same,mp,
      memWrite_ne (by unfold Ram.ARG0; omega),memWrite_ne (by decide),arg]
  have count : w.mem StdRam.S0 = cell n := by
    rw [mw,memWrite_same,mv,memWrite_ne (by decide),mp,
      memWrite_ne (by unfold Ram.ARG1; omega),memWrite_ne (by decide),number]; rfl
  obtain ⟨d,z,hd,hz,pz,⟨out,keep⟩,rz⟩ := loop (x := x) loopCode small l w pw ⟨first,count⟩ rw'
  have low (a : Nat) (ha : a < 42) : z.mem a = p.mem a := by
    rw [keep _ (by unfold stable Ram.RET0 StdRam.S0; omega),
      mw,memWrite_ne (by unfold StdRam.S0; omega),mv,memWrite_ne (by unfold Ram.RET0; omega)]
  obtain ⟨b,q,hb,hq,pq,mq,rq⟩ := exec_emitPopRaAndRet_at (sp := sp) (retPc := ret)
    lo hi ord pop d z pz
    ⟨by rw [low _ (by decide),mp,memWrite_ne (by unfold Ram.SP; omega),memWrite_same],
      by rw [low _ (by omega),mp,memWrite_same]; rfl⟩ rz
  refine ⟨b,q,by omega,by omega,pq,⟨by rw [mq,memWrite_same],
    by rw [mq,memWrite_ne (by decide),out],?_⟩,rq⟩
  intro a ha
  unfold powerFrame StdRam.APP_BASE Ram.B2_NEXT_H at ha
  have safe : stable a := by unfold stable Ram.RET0 StdRam.S0; omega
  have other : a ≠ Ram.SP := by unfold Ram.SP; omega
  rw [mq,memWrite_ne other,keep _ safe,mw,memWrite_ne safe.2,mv,memWrite_ne safe.1,
    mp,memWrite_ne (by omega),memWrite_ne other]

end PointCheck

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.PointCheck.exec_pow_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PointCheck.exec_pow_two

end Cryptix.CertiWHIR.Exec.Hop3Rom

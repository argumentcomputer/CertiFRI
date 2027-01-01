import CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase4PowTwo

/-! # The three point tests in the production Hop 3 program

The two short calls use the active log degree. The last call adds the
decoded blowup and checks the unshifted pinning point. All three use
the same repeated-squaring code and the same five-limb rejection path.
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
open private Messages.test Messages.exec_test Messages.advance Messages.exec_advance
  Messages.sumTo Messages.exec_sum Messages.readTo Messages.exec_read
  from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3Messages
open private Initialize.copy Initialize.exec_copy Initialize.setImm Initialize.exec_set
  from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3Init
open private LookupCalls.move LookupCalls.exec_move
  from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3LookupCalls
open private MessageFp.exec_mul from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3MessageFingerprint

variable {prog : Array VmInstr} {pubIo : PubIoMap} {memSize : Nat} {tape : VmTape}
  {sp n addr pc k lb : Nat} {x z0 zeta : GoldilocksExt5} {wide : Bool}

namespace PointCheck

private def shift := emitLoadAbs Hop3ProdRam.z0 ++
  (emitExt5MulAbs Hop3ProdRam.constInv7 ++ emitStoreAbs (t 5))

private def index := Messages.sumTo (t 2) (t 3) (t 4) ++
  Messages.readTo Hop3ProdRam.hdrLogDeg (t 4) (t 6)

private def exponent (wide : Bool) :=
  if wide then Messages.sumTo Hop3ProdRam.pLb (t 6) Ram.ARG1 else Initialize.copy (t 6) Ram.ARG1

private def span (wide : Bool) := if wide then 13 else 8

private def usePower (pc addr : Nat) (wide : Bool) :=
  LookupCalls.move addr Ram.ARG0 ++ (exponent wide ++
    ([insJal 20965] ++ checkPower (pc+6+span wide+1)))

def main := checkValue 8089 Hop3ProdRam.zeta ++ (checkValue 8123 Hop3ProdRam.z0 ++
  (shift ++ (Initialize.setImm 0 (t 3) ++ (Messages.test (t 1) (t 3) 8375 ++
    (index ++ (usePower 8204 Hop3ProdRam.zeta false ++ (usePower 8256 Hop3ProdRam.z0 false ++
      (usePower 8308 (t 5) true ++ Messages.advance (t 3) 8172))))))))

theorem main_length : main.length = 286 := rfl

structure Checked (prog : Array VmInstr) : Prop where
  fail : FailTrap prog addresses.failPc
  power : CodeAt prog 20965 (emitSubExt5Pow2 20965)
  zeta : CodeAt prog 8089 (checkValue 8089 Hop3ProdRam.zeta)
  pin : CodeAt prog 8123 (checkValue 8123 Hop3ProdRam.z0)
  coset : CodeAt prog 8157 shift
  reset : CodeAt prog 8166 (Initialize.setImm 0 (t 3))
  test : CodeAt prog 8172 (Messages.test (t 1) (t 3) 8375)
  degree : CodeAt prog 8180 index
  zetaPower : CodeAt prog 8204 (usePower 8204 Hop3ProdRam.zeta false)
  pinPower : CodeAt prog 8256 (usePower 8256 Hop3ProdRam.z0 false)
  cosetPower : CodeAt prog 8308 (usePower 8308 (t 5) true)
  next : CodeAt prog 8365 (Messages.advance (t 3) 8172)

end PointCheck

def ProductionRom.checkPoints (prog : Array VmInstr) : Bool :=
  ProductionRom.checkZeta prog &&
    (checkAt prog 8089 PointCheck.main && checkAt prog 20965 (emitSubExt5Pow2 20965))

namespace PointCheck

theorem checked (ok : ProductionRom.checkPoints prog = true) : Checked prog := by
  obtain ⟨prior,code⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨block,power⟩ := Bool.and_eq_true_iff.mp code
  obtain ⟨a,c1⟩ := codeAt_split (checkAt_iff.mp block) (n := 34) rfl
  obtain ⟨b,c2⟩ := codeAt_split c1 (n := 34) rfl
  obtain ⟨c,c3⟩ := codeAt_split c2 (n := 9) rfl
  obtain ⟨d,c4⟩ := codeAt_split c3 (n := 6) rfl
  obtain ⟨e,c5⟩ := codeAt_split c4 (n := 8) rfl
  obtain ⟨f,c6⟩ := codeAt_split c5 (n := 24) rfl
  obtain ⟨g,c7⟩ := codeAt_split c6 (n := 52) rfl
  obtain ⟨h,c8⟩ := codeAt_split c7 (n := 52) rfl
  obtain ⟨i,j⟩ := codeAt_split c8 (n := 57) rfl
  exact ⟨(Quotient.checked prior).subs.failTrap,checkAt_iff.mp power,a,b,c,d,e,f,g,h,i,j⟩

def unshifted (z0 : GoldilocksExt5) :=
  z0 * ExtensionOps.embed (TwoAdicOps.cosetShift (F := Goldilocks))⁻¹

theorem exec_start (rom : Checked prog) :
    ExecLeadsP prog pubIo memSize tape 8089 8172
      (fun s => s.mem Hop3ProdRam.zeta = zeta ∧ s.mem Hop3ProdRam.z0 = z0 ∧
        s.mem Hop3ProdRam.constInv7 = GoldilocksExt5.embed inv7Gl)
      (fun s u => zeta ≠ GoldilocksExt5.zero ∧ z0 ≠ GoldilocksExt5.zero ∧
        u.mem = memWrite (memWrite s.mem (t 5) (unshifted z0)) (t 3) (cell 0)) := by
  obtain ⟨load,c1⟩ := codeAt_split rom.coset (n := 3) rfl
  obtain ⟨mul,save⟩ := codeAt_split c1 (n := 3) rfl
  intro f s pc ⟨point,pin,inv⟩ run
  obtain ⟨j,p,hj,ht,pp,⟨mp,nz⟩,rp⟩ :=
    exec_value (x := zeta) rom.fail (by decide) (by decide) rom.zeta f s pc point run
  obtain ⟨l,v,hl,hv,pv,⟨mv,np⟩,rv⟩ :=
    exec_value (x := z0) rom.fail (by decide) (by decide) rom.pin j p pp
      (by dsimp only; rw [mp,pin]) rp
  obtain ⟨b,w,hb,hw,pw,ew,rw'⟩ := exec_emitLoadAbs (by decide) load l v pv trivial rv
  obtain ⟨d,q,hd,hq,pq,⟨mq,eq⟩,rq⟩ := MessageFp.exec_mul (by decide) mul b w pw trivial rw'
  obtain ⟨h,r,hh,hr,pr,er,rr⟩ := exec_emitStoreAbs (by decide) save d q pq trivial rq
  obtain ⟨g,u,hg,hu,pu,⟨mu,_⟩,ru⟩ := Initialize.exec_set (by decide) rom.reset h r pr trivial rr
  refine ⟨g,u,by omega,by omega,pu,⟨nz,np,?_⟩,ru⟩
  rw [mu,er,mq,eq,ew]
  dsimp only
  rw [mv,mp,pin,inv]
  rfl

private def count (wide : Bool) (k lb : Nat) := if wide then k+lb else k

private theorem count_step (code : CodeAt prog pc (exponent wide)) :
    ExecLeadsP prog pubIo memSize tape pc (pc+span wide)
      (fun s => s.mem (t 6) = cell k ∧ s.mem Hop3ProdRam.pLb = cell lb)
      (fun s u => u.mem = memWrite s.mem Ram.ARG1 (cell (count wide k lb))) := by
  intro f s hp ⟨value,blowup⟩ run
  cases wide with
  | false =>
    obtain ⟨j,p,hj,ht,pp,mp,rp⟩ :=
      Initialize.exec_copy (a := t 6) (b := Ram.ARG1) (by decide) (by decide) code f s hp trivial run
    exact ⟨j,p,hj,ht,pp,by dsimp only; rw [mp,value]; rfl,rp⟩
  | true =>
    obtain ⟨j,p,hj,ht,pp,mp,rp⟩ :=
      Messages.exec_sum (a := Hop3ProdRam.pLb) (b := t 6) (dst := Ram.ARG1)
        (x := lb) (y := k) (by decide) (by decide) (by decide) code f s hp ⟨blowup,value⟩ run
    rw [Nat.add_comm lb k] at mp
    exact ⟨j,p,hj,ht,pp,mp,rp⟩

theorem exec_check (rom : Checked prog) (lo : 10 ≤ sp) (hi : sp+1 < 42)
    (low : addr < Goldilocks.order) (small : pc+6+span wide+1+37 < Goldilocks.order)
    (cap : k+lb ≤ 32) (code : CodeAt prog pc (usePower pc addr wide)) :
    ExecLeadsP prog pubIo memSize tape pc (pc+6+span wide+1+37)
      (fun s => s.mem Ram.SP = cell sp ∧ s.mem addr = x ∧ s.mem (t 6) = cell k ∧
        s.mem Hop3ProdRam.pLb = cell lb ∧ s.mem Ram.CONST_ONE = GoldilocksExt5.one)
      (fun s u => u.mem Ram.SP = cell sp ∧ fieldPowTwo x (count wide k lb) ≠ GoldilocksExt5.one ∧
        MemAgreeOn powerFrame s.mem u.mem) := by
  have length : (exponent wide).length = span wide := by cases wide <;> rfl
  obtain ⟨arg,c1⟩ := codeAt_split code (n := 6) rfl
  obtain ⟨num,c2⟩ := codeAt_split c1 length
  obtain ⟨jump,check⟩ := codeAt_split c2 (n := 1) rfl
  intro f s hp ⟨stack,val,kval,blowup,one⟩ run
  obtain ⟨j,p,hj,ht,pp,mp,rp⟩ := LookupCalls.exec_move low (by decide) arg f s hp trivial run
  rw [val] at mp
  obtain ⟨l,v,hl,hv,pv,mv,rv⟩ :=
    count_step (k := k) (lb := lb) num j p pp
      ⟨by rw [mp,memWrite_ne (by decide),kval],by rw [mp,memWrite_ne (by decide),blowup]⟩ rp
  obtain ⟨d,w,hd,hw,pw,ew,rw'⟩ := exec_jal (target := 20965)
    (by decide) (codeAt_head jump) l v pv trivial rv
  have mw : w.mem = v.mem := by rw [ew]
  have same (a : Nat) (ha : a ≠ Ram.ARG0 ∧ a ≠ Ram.ARG1) : w.mem a = s.mem a := by
    rw [mw,mv,memWrite_ne ha.2,mp,memWrite_ne ha.1]
  have limit : count wide k lb ≤ 32 := by unfold count; split <;> omega
  obtain ⟨r,b,hr,hb,pb,⟨sb,pow,keep⟩,rb⟩ :=
    exec_pow_two (x := x) (ret := pc+6+span wide+1)
      rom.power lo hi (limit.trans_lt (by decide)) (by omega) d w pw
      ⟨by rw [ew],(same _ (by decide)).trans stack,by rw [mw,mv,memWrite_ne (by decide),mp,memWrite_same],
        by rw [mw,mv,memWrite_same]⟩ rw'
  obtain ⟨h,u,hh,hu,pu,⟨mu,valid⟩,ru⟩ :=
    exec_power (x := fieldPowTwo x (count wide k lb)) rom.fail small check r b pb
      ⟨pow,(keep _ (by unfold powerFrame; decide)).trans ((same _ (by decide)).trans one)⟩ rb
  refine ⟨h,u,by omega,by omega,pu,⟨by rw [mu,sb],valid,?_⟩,ru⟩
  intro a ha
  rw [mu,keep a ha,same _ (by
    unfold powerFrame Ram.B2_NEXT_H StdRam.APP_BASE at ha
    unfold Ram.ARG0 Ram.ARG1; omega)]

end PointCheck

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.PointCheck.main_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PointCheck.main_length

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.PointCheck.checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PointCheck.checked

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.PointCheck.exec_start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PointCheck.exec_start

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.PointCheck.exec_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PointCheck.exec_check

end Cryptix.CertiWHIR.Exec.Hop3Rom

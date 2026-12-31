import CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase4GuardBlock

/-! # Out-of-domain and pinning checks over all active positions

Each iteration reads its own log degree from the decoded table and
checks the two points against the trace domain and the unshifted pin
against the larger evaluation domain. The final guard exits at PC 8375.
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
open private Messages.exec_test Messages.exec_advance Messages.exec_sum Messages.exec_read
  from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3Messages
open private PointCheck.index PointCheck.span PointCheck.count
  from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase4GuardBlock

variable {prog : Array VmInstr} {pubIo : PubIoMap} {memSize : Nat} {tape : VmTape}
  {sp i k base lb : Nat} {z0 zeta : GoldilocksExt5} {logs : Array Nat} {m u : Mem}

namespace PointCheck

def Pass (zeta z0 : GoldilocksExt5) (k lb : Nat) :=
  fieldPowTwo zeta k ≠ GoldilocksExt5.one ∧ fieldPowTwo z0 k ≠ GoldilocksExt5.one ∧
  fieldPowTwo (unshifted z0) (k+lb) ≠ GoldilocksExt5.one

private theorem powers (rom : Checked prog) (lo : 10 ≤ sp) (hi : sp+1 < 42) (cap : k+lb ≤ 32) :
    ExecLeadsP prog pubIo memSize tape 8204 8365
      (fun s => s.mem Ram.SP = cell sp ∧ s.mem (t 6) = cell k ∧
        s.mem Hop3ProdRam.pLb = cell lb ∧ s.mem Ram.CONST_ONE = GoldilocksExt5.one ∧
        s.mem Hop3ProdRam.zeta = zeta ∧ s.mem Hop3ProdRam.z0 = z0 ∧ s.mem (t 5) = unshifted z0)
      (fun s u => u.mem Ram.SP = cell sp ∧ Pass zeta z0 k lb ∧ MemAgreeOn powerFrame s.mem u.mem) := by
  intro f s pc ⟨ss,num,blowup,one,point,pin,shift⟩ run
  obtain ⟨j,p,hj,ht,pp,⟨ps,zp,mp⟩,rp⟩ :=
    exec_check (x := zeta) (wide := false) rom lo hi (by decide) (by unfold PointCheck.span; decide)
      cap rom.zetaPower f s pc ⟨ss,point,num,blowup,one⟩ run
  obtain ⟨l,v,hl,hv,pv,⟨vs,ppow,mv⟩,rv⟩ :=
    exec_check (x := z0) (wide := false) rom lo hi (by decide) (by unfold PointCheck.span; decide)
      cap rom.pinPower j p pp ⟨ps,(mp _ (by unfold powerFrame; decide)).trans pin,
        (mp _ (by unfold powerFrame; decide)).trans num,(mp _ (by unfold powerFrame; decide)).trans blowup,
        (mp _ (by unfold powerFrame; decide)).trans one⟩ rp
  have kept := memAgreeOn_trans mp mv
  obtain ⟨d,w,hd,hw,pw,⟨ws,coset,mw⟩,rw'⟩ :=
    exec_check (x := unshifted z0) (wide := true) rom lo hi (by decide) (by unfold PointCheck.span; decide)
      cap rom.cosetPower l v pv ⟨vs,(kept _ (by unfold powerFrame; decide)).trans shift,
        (kept _ (by unfold powerFrame; decide)).trans num,(kept _ (by unfold powerFrame; decide)).trans blowup,
        (kept _ (by unfold powerFrame; decide)).trans one⟩ rv
  exact ⟨d,w,by omega,by omega,pw,⟨ws,⟨zp,ppow,coset⟩,memAgreeOn_trans kept mw⟩,rw'⟩

private theorem degree (rom : Checked prog) (cap : base+i < 256) :
    ExecLeadsP prog pubIo memSize tape 8180 8204
      (fun s => s.mem (t 2) = cell base ∧ s.mem (t 3) = cell i ∧
        s.mem (Hop3ProdRam.hdrLogDeg+base+i) = cell k)
      (fun s u => u.mem = memWrite (memWrite s.mem (t 4) (cell (base+i))) (t 6) (cell k)) := by
  obtain ⟨sum,read⟩ := codeAt_split rom.degree (n := 13) rfl
  intro f s pc ⟨off,idx,value⟩ run
  obtain ⟨j,p,hj,ht,pp,mp,rp⟩ :=
    Messages.exec_sum (x := base) (y := i) (by decide) (by decide) (by decide)
      sum f s pc ⟨off,idx⟩ run
  obtain ⟨l,v,hl,hv,pv,mv,rv⟩ :=
    Messages.exec_read (val := Goldilocks.ofNat k) (i := base+i) (by decide) (by decide)
      (by unfold Hop3ProdRam.hdrLogDeg Goldilocks.order; omega) read j p pp
      ⟨by rw [mp,memWrite_same],by
        rw [mp,memWrite_ne (by unfold t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.hdrLogDeg; omega),
          ← Nat.add_assoc]; exact value⟩ rp
  rw [mp] at mv
  exact ⟨l,v,hl.trans hj,ht.trans hv,pv,mv,rv⟩

structure Inputs (m : Mem) (base lb : Nat) (logs : Array Nat) (zeta z0 : GoldilocksExt5) : Prop where
  point : m Hop3ProdRam.zeta = zeta
  pin : m Hop3ProdRam.z0 = z0
  one : m Ram.CONST_ONE = GoldilocksExt5.one
  blowup : m Hop3ProdRam.pLb = cell lb
  offset : m (t 2) = cell base
  count : m (t 1) = cell logs.size
  degrees : ∀ j (h : j < logs.size),
    m (Hop3ProdRam.hdrLogDeg+base+j) = cell logs[j] ∧ logs[j]+lb ≤ 32
  limit : logs.size ≤ 32
  fit : base+logs.size ≤ 256

def frame (addr : Nat) := powerFrame addr ∧ ¬ (t 3 ≤ addr ∧ addr < t 7)

private def stable (addr : Nat) := powerFrame addr ∧ addr ≠ t 3 ∧ addr ≠ t 4 ∧ addr ≠ t 6

private theorem widen {addr : Nat} (h : frame addr) : stable addr := by
  unfold frame t Hop3ProdRam.t at h
  unfold stable t Hop3ProdRam.t
  exact ⟨h.1,by omega,by omega,by omega⟩

private theorem Inputs.keep (data : Inputs m base lb logs zeta z0)
    (app : MemAgreeOn frame m u) : Inputs u base lb logs zeta z0 := by
  refine ⟨(app _ (by unfold frame powerFrame; decide)).trans data.point,
    (app _ (by unfold frame powerFrame; decide)).trans data.pin,
    (app _ (by unfold frame powerFrame; decide)).trans data.one,
    (app _ (by unfold frame powerFrame; decide)).trans data.blowup,
    (app _ (by unfold frame powerFrame; decide)).trans data.offset,
    (app _ (by unfold frame powerFrame; decide)).trans data.count,
    ?_,data.limit,data.fit⟩
  intro j h
  have safe : frame (Hop3ProdRam.hdrLogDeg+base+j) := by
    unfold frame powerFrame t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.hdrLogDeg StdRam.APP_BASE
    omega
  rw [app _ safe]
  exact data.degrees j h

private theorem exec_row (rom : Checked prog) (lo : 10 ≤ sp) (hi : sp+1 < 42) (lt : i < logs.size) :
    ExecLeadsP prog pubIo memSize tape 8180 8172
      (fun s => s.mem Ram.SP = cell sp ∧ s.mem (t 3) = cell i ∧ s.mem (t 5) = unshifted z0 ∧
        Inputs s.mem base lb logs zeta z0)
      (fun s u => u.mem Ram.SP = cell sp ∧ u.mem (t 3) = cell (i+1) ∧
        Pass zeta z0 logs[i] lb ∧ MemAgreeOn stable s.mem u.mem) := by
  intro f s pc ⟨ss,idx,shift,data⟩ run
  have fit := data.fit
  obtain ⟨read,cap⟩ := data.degrees i lt
  obtain ⟨j,p,hj,ht,pp,mp,rp⟩ :=
    degree (base := base) (i := i) (k := logs[i]) rom (by omega) f s pc ⟨data.offset,idx,read⟩ run
  have keep (a : Nat) (h : a ≠ t 6 ∧ a ≠ t 4) : p.mem a = s.mem a := by
    rw [mp,memWrite_ne h.1,memWrite_ne h.2]
  obtain ⟨l,v,hl,hv,pv,⟨sv,checks,mv⟩,rv⟩ :=
    powers (zeta := zeta) (z0 := z0) rom lo hi cap j p pp
      ⟨(keep _ (by decide)).trans ss,by rw [mp,memWrite_same],
        (keep _ (by decide)).trans data.blowup,(keep _ (by decide)).trans data.one,
        (keep _ (by decide)).trans data.point,(keep _ (by decide)).trans data.pin,
        (keep _ (by decide)).trans shift⟩ rp
  obtain ⟨d,w,hd,hw,pw,mw,rw'⟩ :=
    Messages.exec_advance (i := i) (by decide) (by decide) rom.next l v pv
      ((mv _ (by unfold powerFrame; decide)).trans ((keep _ (by decide)).trans idx)) rv
  refine ⟨d,w,by omega,by omega,pw,
    ⟨by rw [mw,memWrite_ne (by decide),sv],by rw [mw,memWrite_same],checks,?_⟩,rw'⟩
  rintro a ⟨ha,n3,n4,n6⟩
  rw [mw,memWrite_ne n3,mv _ ha,keep _ ⟨n6,n4⟩]

private theorem exec_loop (rom : Checked prog) (lo : 10 ≤ sp) (hi : sp+1 < 42)
    (rem : Nat) (eq : i+rem = logs.size) :
    ExecLeadsP prog pubIo memSize tape 8172 8375
      (fun s => s.mem Ram.SP = cell sp ∧ s.mem (t 3) = cell i ∧ s.mem (t 5) = unshifted z0 ∧
        Inputs s.mem base lb logs zeta z0)
      (fun s u => u.mem Ram.SP = cell sp ∧ u.mem (t 3) = cell logs.size ∧
        (∀ j (h : j < logs.size), i ≤ j → Pass zeta z0 logs[j] lb) ∧
        MemAgreeOn frame s.mem u.mem) := by
  induction rem generalizing i with
  | zero =>
    intro f s pc ⟨ss,idx,_,data⟩ run
    have full : i = logs.size := eq
    subst i
    obtain ⟨j,p,hj,ht,pp,mp,rp⟩ :=
      Messages.exec_test (by decide) (by decide) (by decide) rom.test le_rfl
        (data.limit.trans_lt (by decide)) f s pc ⟨idx,data.count⟩ run
    rw [ite_eq_left rfl] at pp
    refine ⟨j,p,hj,ht,pp,⟨by rw [mp,ss],by rw [mp,idx],?_,?_⟩,rp⟩
    · intro _ h le; omega
    · rw [mp]; exact memAgreeOn_refl
  | succ r ih =>
    intro f s pc ⟨ss,idx,shift,data⟩ run
    have lt : i < logs.size := by omega
    obtain ⟨j,p,hj,ht,pp,mp,rp⟩ :=
      Messages.exec_test (by decide) (by decide) (by decide) rom.test lt.le
        (data.limit.trans_lt (by decide)) f s pc ⟨idx,data.count⟩ run
    rw [ite_eq_right lt.ne] at pp
    obtain ⟨l,v,hl,hv,pv,⟨sv,inc,hit,keep⟩,rv⟩ :=
      exec_row (base := base) (lb := lb) (zeta := zeta) (z0 := z0) rom lo hi lt j p pp
        (by dsimp only; rw [mp]; exact ⟨ss,idx,shift,data⟩) rp
    rw [mp] at keep
    have pass : MemAgreeOn frame s.mem v.mem := fun _ ha => keep _ (widen ha)
    obtain ⟨d,w,hd,hw,pw,⟨sw,full,tail,app⟩,rw'⟩ :=
      ih (i := i+1) (by omega) l v pv
        ⟨sv,inc,(keep _ (by unfold stable powerFrame; decide)).trans shift,data.keep pass⟩ rv
    refine ⟨d,w,by omega,by omega,pw,⟨sw,full,?_,memAgreeOn_trans pass app⟩,rw'⟩
    intro k hk le
    rcases Nat.eq_or_lt_of_le le with h|h
    · subst k; exact hit
    · exact tail k hk h

structure Valid (logs : Array Nat) (lb : Nat) (zeta z0 : GoldilocksExt5) : Prop where
  point : zeta ≠ GoldilocksExt5.zero
  pin : z0 ≠ GoldilocksExt5.zero
  every : ∀ j (h : j < logs.size), Pass zeta z0 logs[j] lb

theorem exec_all (rom : Checked prog) (lo : 10 ≤ sp) (hi : sp+1 < 42) :
    ExecLeadsP prog pubIo memSize tape 8089 8375
      (fun s => s.mem Ram.SP = cell sp ∧ Inputs s.mem base lb logs zeta z0 ∧
        s.mem Hop3ProdRam.constInv7 = GoldilocksExt5.embed inv7Gl)
      (fun s u => u.mem Ram.SP = cell sp ∧ u.mem (t 3) = cell logs.size ∧
        Valid logs lb zeta z0 ∧ MemAgreeOn frame s.mem u.mem) := by
  intro f s pc ⟨ss,data,inv⟩ run
  obtain ⟨j,p,hj,ht,pp,⟨pt,pin,mp⟩,rp⟩ :=
    exec_start (zeta := zeta) (z0 := z0) rom f s pc ⟨data.point,data.pin,inv⟩ run
  have pass : MemAgreeOn frame s.mem p.mem := by
    intro addr ha
    unfold frame t Hop3ProdRam.t at ha
    rw [mp,memWrite_ne (by unfold t Hop3ProdRam.t; omega),
      memWrite_ne (by unfold t Hop3ProdRam.t; omega)]
  obtain ⟨l,v,hl,hv,pv,⟨sv,full,done,app⟩,rv⟩ :=
    exec_loop (base := base) (lb := lb) (zeta := zeta) (z0 := z0) (logs := logs) (i := 0)
      rom lo hi logs.size (Nat.zero_add _) j p pp
      ⟨by rw [mp,memWrite_ne (by decide),memWrite_ne (by decide),ss],by rw [mp,memWrite_same],
        by rw [mp,memWrite_ne (by decide),memWrite_same],data.keep pass⟩ rp
  exact ⟨l,v,hl.trans hj,ht.trans hv,pv,
    ⟨sv,full,⟨pt,pin,fun k hk => done k hk (Nat.zero_le _)⟩,memAgreeOn_trans pass app⟩,rv⟩

end PointCheck

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.PointCheck.exec_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PointCheck.exec_all

end Cryptix.CertiWHIR.Exec.Hop3Rom

import CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase4ShardPayload

/-! # The installed Hop 3 active-circuit loop

The branch reads a bit from the current shard's header. An inactive
circuit keeps the sentinel in the inverse table. An active circuit
overwrites it with the current position, writes the forward table, and
advances the position. Both paths advance the circuit counter.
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
  Messages.sumTo Messages.exec_sum
  from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3Messages
open private Initialize.setImm Initialize.exec_set Initialize.inc Initialize.exec_inc
  from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3Init

variable {prog : Array VmInstr} {pubIo : PubIoMap} {memSize : Nat} {tape : VmTape}
  {pc ci pos base n : Nat} {active : Bool} {m u : Mem}

namespace ActiveMap

def absent : Nat := 65535

private def testFlag := Messages.sumTo (t 2) (t 3) (t 4) ++
  (emitLoadIdx Hop3ProdRam.hdrActive (t 4) ++ emitBeqImm 0 7991)

def main := Messages.test Hop3ProdRam.nCirc (t 3) 8001 ++
  (Initialize.setImm absent (t 4) ++
    (emitStoreR0IdxFrom Hop3ProdRam.ciActPos (t 3) (t 4) ++
      (testFlag ++ (emitStoreR0IdxFrom Hop3ProdRam.shardActCi (t 1) (t 3) ++
        (emitStoreR0IdxFrom Hop3ProdRam.ciActPos (t 3) (t 1) ++
          (Initialize.inc (t 1) ++ Messages.advance (t 3) 7909))))))

theorem main_length : main.length = 92 := rfl

structure Checked (prog : Array VmInstr) : Prop where
  guard : CodeAt prog 7909 (Messages.test Hop3ProdRam.nCirc (t 3) 8001)
  sentinel : CodeAt prog 7917 (Initialize.setImm absent (t 4))
  clear : CodeAt prog 7923 (emitStoreR0IdxFrom Hop3ProdRam.ciActPos (t 3) (t 4))
  flag : CodeAt prog 7935 testFlag
  forward : CodeAt prog 7958 (emitStoreR0IdxFrom Hop3ProdRam.shardActCi (t 1) (t 3))
  reverse : CodeAt prog 7970 (emitStoreR0IdxFrom Hop3ProdRam.ciActPos (t 3) (t 1))
  position : CodeAt prog 7982 (Initialize.inc (t 1))
  next : CodeAt prog 7991 (Messages.advance (t 3) 7909)

end ActiveMap

def ProductionRom.checkActiveMap (prog : Array VmInstr) : Bool :=
  ProductionRom.checkShardStart prog && checkAt prog 7909 ActiveMap.main

namespace ActiveMap

theorem checked (ok : ProductionRom.checkActiveMap prog = true) : Checked prog := by
  have block := checkAt_iff.mp (Bool.and_eq_true_iff.mp ok).2
  obtain ⟨guard,c1⟩ := codeAt_split block (n := 8) rfl
  obtain ⟨sentinel,c2⟩ := codeAt_split c1 (n := 6) rfl
  obtain ⟨clear,c3⟩ := codeAt_split c2 (n := 12) rfl
  obtain ⟨flag,c4⟩ := codeAt_split c3 (n := 23) rfl
  obtain ⟨fwd,c5⟩ := codeAt_split c4 (n := 12) rfl
  obtain ⟨rev,c6⟩ := codeAt_split c5 (n := 12) rfl
  obtain ⟨position,next⟩ := codeAt_split c6 (n := 9) rfl
  exact ⟨guard,sentinel,clear,flag,fwd,rev,position,next⟩

theorem exec_test (rom : Checked prog) (le : ci ≤ n) (cap : n ≤ Hop3ProdRam.maxCirc) :
    ExecLeadsP prog pubIo memSize tape 7909 (if ci = n then 8001 else 7917)
      (fun s => s.mem (t 3) = cell ci ∧ s.mem Hop3ProdRam.nCirc = cell n)
      (fun s u => u.mem = s.mem) :=
  Messages.exec_test (by decide) (by decide) (by decide) rom.guard le (cap.trans_lt (by decide))

private theorem exec_put {idx src j v : Nat}
    (bound : base+j < Goldilocks.order)
    (hi : idx < Goldilocks.order) (hs : src < Goldilocks.order)
    (code : CodeAt prog pc (emitStoreR0IdxFrom base idx src)) :
    ExecLeadsP prog pubIo memSize tape pc (pc+12)
      (fun s => s.mem idx = cell j ∧ s.mem src = cell v)
      (fun s u => u.mem = memWrite s.mem (base+j) (cell v)) := by
  intro f s hp ⟨index,val⟩ run
  have addr : (s.mem idx).c0.toNat + base = base+j := by
    rw [index]
    change (Goldilocks.ofNat j).toNat + base = _
    rw [gl_toNat_ofNat_of_lt (by omega),Nat.add_comm]
  obtain ⟨k,w,hk,hw,pw,⟨_,mw,_⟩,rw'⟩ :=
    exec_emitStoreR0IdxFrom hi hs code f s hp (by dsimp only; rw [addr]; exact bound) run
  rw [addr,val] at mw
  exact ⟨k,w,hk,hw,pw,mw,rw'⟩

private theorem exec_flag (rom : Checked prog)
    (bound : base+ci < 256) :
    ExecLeadsP prog pubIo memSize tape 7935 (if active then 7958 else 7991)
      (fun s => s.mem (t 2) = cell base ∧ s.mem (t 3) = cell ci ∧
        s.mem (Hop3ProdRam.hdrActive+base+ci) = cell (if active then 1 else 0))
      (fun s u => u.mem = memWrite s.mem (t 4) (cell (base+ci))) := by
  obtain ⟨sum,c1⟩ := codeAt_split rom.flag (n := 13) rfl
  obtain ⟨read,branch⟩ := codeAt_split c1 (n := 6) rfl
  intro f s hp ⟨off,index,bit⟩ run
  obtain ⟨g,u,hg,hu,pu,mu,ru⟩ :=
    Messages.exec_sum (x := base) (y := ci) (by decide) (by decide) (by decide)
      sum f s hp ⟨off,index⟩ run
  have addr : (u.mem (t 4)).c0.toNat + Hop3ProdRam.hdrActive = Hop3ProdRam.hdrActive+base+ci := by
    rw [mu,memWrite_same]
    change (Goldilocks.ofNat (base+ci)).toNat + _ = _
    rw [gl_toNat_ofNat_of_lt (bound.trans (by decide))]
    omega
  obtain ⟨k,v,hk,hv,pv,⟨_,_,val,mv,_⟩,rv⟩ :=
    exec_emitLoadIdx (by decide) read g u pu
      (by dsimp only; rw [addr]; unfold Hop3ProdRam.hdrActive Goldilocks.order; omega) ru
  rw [addr,mu,memWrite_ne (by unfold Hop3ProdRam.hdrActive t Hop3ProdRam.t Hop3ProdRam.tBase; omega),
    bit] at val
  change v.r0 = Goldilocks.ofNat (if active then 1 else 0) at val
  obtain ⟨l,w,hl,hw,rw',jump⟩ := exec_emitBeqImm_split (by decide) branch pv rv
  have split : v.r0 = Goldilocks.ofNat 0 ↔ active = false := by
    rw [val]
    cases active <;> decide
  rcases jump with ⟨eq,ew⟩|⟨ne,ew⟩
  · exact ⟨l,w,by omega,by omega,by rw [split.mp eq,ew]; rfl,by rw [ew]; exact mv.trans mu,rw'⟩
  · have yes : active = true := by cases active with
      | true => rfl
      | false => exact False.elim (ne (split.mpr rfl))
    exact ⟨l,w,by omega,by omega,by rw [yes,ew]; rfl,by rw [ew]; exact mv.trans mu,rw'⟩


/-- Each iteration preserves earlier entries, the rest of the header
and all memory outside the five possible write locations. -/
def untouched (ci pos a : Nat) := a ≠ t 1 ∧ a ≠ t 3 ∧ a ≠ t 4 ∧
  a ≠ Hop3ProdRam.ciActPos+ci ∧ a ≠ Hop3ProdRam.shardActCi+pos

structure Step (m u : Mem) (ci pos : Nat) (active : Bool) : Prop where
  circuit : u (t 3) = cell (ci+1)
  position : u (t 1) = cell (if active then pos+1 else pos)
  inverse : u (Hop3ProdRam.ciActPos+ci) = cell (if active then pos else absent)
  forward : active = true → u (Hop3ProdRam.shardActCi+pos) = cell ci
  same : MemAgreeOn (untouched ci pos) m u

private theorem exec_hit (rom : Checked prog) (cp : pos < 32) (cc : ci < 32) :
    ExecLeadsP prog pubIo memSize tape 7958 7991
      (fun s => s.mem (t 1) = cell pos ∧ s.mem (t 3) = cell ci)
      (fun s u => u.mem (t 1) = cell (pos+1) ∧ u.mem (t 3) = cell ci ∧
        u.mem (Hop3ProdRam.ciActPos+ci) = cell pos ∧
        u.mem (Hop3ProdRam.shardActCi+pos) = cell ci ∧
        MemAgreeOn (untouched ci pos) s.mem u.mem) := by
  intro f s hp ⟨position,index⟩ run
  obtain ⟨k,v,hk,hv,pv,mv,rv⟩ :=
    exec_put (j := pos) (v := ci) (by unfold Hop3ProdRam.shardActCi Goldilocks.order; omega)
      (by decide) (by decide) rom.forward f s hp ⟨position,index⟩ run
  have keep (a : Nat) (h : a < Hop3ProdRam.shardActCi) : v.mem a = s.mem a := by
    rw [mv,memWrite_ne (by omega)]
  obtain ⟨l,w,hl,hw,pw,mw,rw'⟩ :=
    exec_put (j := ci) (v := pos) (by unfold Hop3ProdRam.ciActPos Goldilocks.order; omega)
      (by decide) (by decide) rom.reverse k v pv
      ⟨(keep _ (by decide)).trans index,(keep _ (by decide)).trans position⟩ rv
  have low (a : Nat) (h : a < Hop3ProdRam.shardActCi) : w.mem a = s.mem a := by
    rw [mw,memWrite_ne (by
      have : Hop3ProdRam.shardActCi ≤ Hop3ProdRam.ciActPos := by decide
      omega),keep _ h]
  obtain ⟨j,p,hj,ht,pp,mp,rp⟩ :=
    Initialize.exec_inc (v := pos) (by decide) rom.position l w pw
      ((low _ (by decide)).trans position) rw'
  refine ⟨j,p,by omega,by omega,pp,⟨?_,?_,?_,?_,?_⟩,rp⟩
  · rw [mp,memWrite_same]
  · rw [mp,memWrite_ne (by decide),low _ (by decide),index]
  · rw [mp,memWrite_ne (by unfold Hop3ProdRam.ciActPos t Hop3ProdRam.t Hop3ProdRam.tBase; omega),
      mw,memWrite_same]
  · rw [mp,memWrite_ne (by unfold Hop3ProdRam.shardActCi t Hop3ProdRam.t Hop3ProdRam.tBase; omega),
      mw,memWrite_ne (by unfold Hop3ProdRam.shardActCi Hop3ProdRam.ciActPos; omega),
      mv,memWrite_same]
  · rintro a ⟨n1,_,_,ni,nf⟩
    rw [mp,memWrite_ne n1,mw,memWrite_ne ni,mv,memWrite_ne nf]

theorem exec_step (rom : Checked prog) (bound : base+ci < 256)
    (cp : pos < 32) (cc : ci < 32) :
    ExecLeadsP prog pubIo memSize tape 7917 7909
      (fun s => s.mem (t 1) = cell pos ∧ s.mem (t 2) = cell base ∧ s.mem (t 3) = cell ci ∧
        s.mem (Hop3ProdRam.hdrActive+base+ci) = cell (if active then 1 else 0))
      (fun s u => Step s.mem u.mem ci pos active) := by
  intro f s hp ⟨position,off,index,bit⟩ run
  obtain ⟨g,u,hg,hu,pu,⟨mu,_⟩,ru⟩ :=
    Initialize.exec_set (by decide) rom.sentinel f s hp trivial run
  obtain ⟨k,v,hk,hv,pv,mv,rv⟩ :=
    exec_put (j := ci) (v := absent) (by unfold Hop3ProdRam.ciActPos Goldilocks.order; omega)
      (by decide) (by decide) rom.clear g u pu
      ⟨by rw [mu,memWrite_ne (by decide),index],by rw [mu,memWrite_same]⟩ ru
  have keep (a : Nat) (lo : a ≠ t 4) (hi : a ≠ Hop3ProdRam.ciActPos+ci) : v.mem a = s.mem a := by
    rw [mv,memWrite_ne hi,mu,memWrite_ne lo]
  have low (a : Nat) (h : a < t 4) : v.mem a = s.mem a :=
    keep a h.ne (by
      have small : t 4 < Hop3ProdRam.ciActPos := by decide
      omega)
  obtain ⟨l,w,hl,hw,pw,mw,rw'⟩ :=
    exec_flag (active := active) rom bound k v pv
      ⟨(low _ (by decide)).trans off,(low _ (by decide)).trans index,
       (keep _ (by unfold t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.hdrActive; omega)
         (by unfold Hop3ProdRam.hdrActive Hop3ProdRam.ciActPos; omega)).trans bit⟩ rv
  have ciW : w.mem (t 3) = cell ci := by
    rw [mw,memWrite_ne (by decide),low _ (by decide),index]
  have posW : w.mem (t 1) = cell pos := by
    rw [mw,memWrite_ne (by decide),low _ (by decide),position]
  have saved : MemAgreeOn (untouched ci pos) s.mem w.mem := by
    rintro a ⟨_,_,n4,ni,_⟩
    rw [mw,memWrite_ne n4,keep a n4 ni]
  have safe : Hop3ProdRam.ciActPos+ci ≠ t 3 := by
    unfold Hop3ProdRam.ciActPos t Hop3ProdRam.t Hop3ProdRam.tBase; omega
  cases active with
  | false =>
    obtain ⟨j,p,hj,ht,pp,mp,rp⟩ :=
      Messages.exec_advance (i := ci) (by decide) (by decide) rom.next l w pw ciW rw'
    refine ⟨j,p,by omega,by omega,pp,⟨by rw [mp,memWrite_same],?_,?_,by simp,?_⟩,rp⟩
    · rw [mp,memWrite_ne (by decide),posW]; rfl
    · rw [mp,memWrite_ne safe,mw,
        memWrite_ne (by unfold Hop3ProdRam.ciActPos t Hop3ProdRam.t Hop3ProdRam.tBase; omega),
        mv,memWrite_same]; rfl
    · intro a ha
      rw [mp,memWrite_ne ha.2.1,saved _ ha]
  | true =>
    obtain ⟨j,p,hj,ht,pp,⟨position',ciP,rev,fwd,pass⟩,rp⟩ :=
      exec_hit rom cp cc l w pw ⟨posW,ciW⟩ rw'
    obtain ⟨d,q,hd,hq,pq,mq,rq⟩ :=
      Messages.exec_advance (i := ci) (by decide) (by decide) rom.next j p pp ciP rp
    refine ⟨d,q,by omega,by omega,pq,⟨by rw [mq,memWrite_same],?_,?_,?_,?_⟩,rq⟩
    · rw [mq,memWrite_ne (by decide),position']; rfl
    · rw [mq,memWrite_ne safe,rev]; rfl
    · intro _
      rw [mq,memWrite_ne (by unfold Hop3ProdRam.shardActCi t Hop3ProdRam.t Hop3ProdRam.tBase; omega),fwd]
    · intro a ha
      rw [mq,memWrite_ne ha.2.1,pass _ ha,saved _ ha]

end ActiveMap

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.ActiveMap.main_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ActiveMap.main_length

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.ActiveMap.checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ActiveMap.checked

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.ActiveMap.exec_test' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ActiveMap.exec_test

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.ActiveMap.exec_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ActiveMap.exec_step

end Cryptix.CertiWHIR.Exec.Hop3Rom

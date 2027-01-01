import CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase4BatchCopy

/-! # The first opening batch in the installed Hop 3 verifier

Clear the three cursors, store the header, stage-two and quotient
commitments in their actual consecutive slots, and initialize the
stage-one matrix interval. A nonempty active set takes the body
branch on its first iteration.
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
open private Initialize.exec_zero from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3Init

variable {prog : Array VmInstr} {pubIo : PubIoMap} {memSize : Nat} {tape : VmTape}
  {sh n : Nat} {d q f : Digest64}

namespace BatchCom

private def resetFrame (a : Nat) := a ≠ t 3 ∧ a ≠ t 4 ∧ a ≠ t 5

private theorem exec_reset (rom : Checked prog) :
    ExecLeadsP prog pubIo memSize tape 8375 8391 (fun _ => True)
      (fun s u => u.mem (t 3) = cell 0 ∧ u.mem (t 4) = cell 0 ∧ u.mem (t 5) = cell 0 ∧
        MemAgreeOn resetFrame s.mem u.mem) := by
  obtain ⟨first,c1⟩ := codeAt_split rom.reset (n := 6) rfl
  obtain ⟨second,third⟩ := codeAt_split c1 (n := 5) rfl
  intro fuel s hp _ run
  obtain ⟨j,p,hj,ht,pp,⟨mp,zp⟩,rp⟩ :=
    Initialize.exec_set (by decide) first fuel s hp trivial run
  obtain ⟨l,v,hl,hv,pv,⟨mv,zv⟩,rv⟩ :=
    Initialize.exec_zero (by decide) second j p pp zp rp
  obtain ⟨b,w,hb,hw,pw,⟨mw,_⟩,rw'⟩ :=
    Initialize.exec_zero (by decide) third l v pv zv rv
  refine ⟨b,w,by omega,by omega,pw,⟨?_,?_,by rw [mw,memWrite_same],?_⟩,rw'⟩
  · rw [mw,memWrite_ne (by decide),mv,memWrite_ne (by decide),mp,memWrite_same]
  · rw [mw,memWrite_ne (by decide),mv,memWrite_same]
  · rintro a ⟨n3,n4,n5⟩
    rw [mw,memWrite_ne n5,mv,memWrite_ne n4,mp,memWrite_ne n3]

private def copies (a : Nat) := frame .stage1 a ∧ frame .stage2 a ∧ frame .quotient a

structure Digests (m : Mem) (f d q : Digest64) : Prop where
  first : DigestLimbsAt m Hop3ProdRam.batCom f
  second : DigestLimbsAt m (Hop3ProdRam.batCom + 16) d
  quotient : DigestLimbsAt m (Hop3ProdRam.batCom + 32) q

private theorem exec_copies (rom : Checked prog) (valid : sh < 8) :
    ExecLeadsP prog pubIo memSize tape 8391 8534
      (fun s => s.mem (t 0) = cell sh ∧ DigestLimbsAt s.mem (Hop3ProdRam.hdrS1Com+16*sh) f ∧
        DigestLimbsAt s.mem Hop3ProdRam.s2Commit d ∧ DigestLimbsAt s.mem Hop3ProdRam.qCommit q)
      (fun s u => Digests u.mem f d q ∧ MemAgreeOn copies s.mem u.mem) := by
  intro fuel s hp ⟨idx,header,second,quotient⟩ run
  obtain ⟨j,p,hj,ht,pp,⟨first,mp⟩,rp⟩ :=
    exec_copy (slot := .stage1) (d := f) valid (by decide) rom.first fuel s hp ⟨idx,header⟩ run
  have keep : DigestLimbsAt p.mem Hop3ProdRam.s2Commit d := by
    apply ObserveVk.digest_preserved _ second
    intro a ha
    apply mp
    simp only [frame,dest,t,Hop3ProdRam.t,Hop3ProdRam.tBase,Hop3ProdRam.s2Commit,Hop3ProdRam.batCom]
    omega
  have idP := (mp _ (by unfold frame; decide)).trans idx
  obtain ⟨l,v,hl,hv,pv,⟨mid,mv⟩,rv⟩ :=
    exec_copy (slot := .stage2) (d := d) valid (by decide) rom.second j p pp ⟨idP,keep⟩ rp
  have keep' : DigestLimbsAt v.mem Hop3ProdRam.qCommit q := by
    apply ObserveVk.digest_preserved _ quotient
    intro a ha
    apply Eq.trans (mv _ ?_) (mp _ ?_)
    all_goals
      simp only [frame,dest,t,Hop3ProdRam.t,Hop3ProdRam.tBase,Hop3ProdRam.qCommit,Hop3ProdRam.batCom]
      omega
  have idV := (mv _ (by unfold frame; decide)).trans idP
  obtain ⟨b,w,hb,hw,pw,⟨last,mw⟩,rw'⟩ :=
    exec_copy (slot := .quotient) (d := q) valid (by decide) rom.quotient l v pv ⟨idV,keep'⟩ rv
  refine ⟨b,w,by omega,by omega,pw,⟨⟨?_,?_,last⟩,?_⟩,rw'⟩
  · apply ObserveVk.digest_preserved _ first
    intro a ha
    apply Eq.trans (mw _ ?_) (mv _ ?_)
    all_goals
      simp only [frame,dest,t,Hop3ProdRam.t,Hop3ProdRam.tBase,Hop3ProdRam.batCom]
      omega
  · apply ObserveVk.digest_preserved _ mid
    intro a ha
    apply mw
    simp only [frame,dest,t,Hop3ProdRam.t,Hop3ProdRam.tBase,Hop3ProdRam.batCom]
    omega
  · rintro a ⟨ha,hb,hc⟩
    rw [mw _ hc,mv _ hb,mp _ ha]

private def lastFrame (a : Nat) := a ≠ Hop3ProdRam.batMatStart ∧ a ≠ t 7

private theorem exec_guard (rom : Checked prog) (pos : 0 < n) (bound : n ≤ 32) :
    ExecLeadsP prog pubIo memSize tape 8534 8556
      (fun s => s.mem (t 3) = cell 0 ∧ s.mem (t 1) = cell n)
      (fun s u => u.mem Hop3ProdRam.batMatStart = cell 0 ∧ u.mem (t 7) = cell 0 ∧
        MemAgreeOn lastFrame s.mem u.mem) := by
  obtain ⟨copy,c1⟩ := codeAt_split rom.guard (n := 8) rfl
  obtain ⟨reset,guard⟩ := codeAt_split c1 (n := 6) rfl
  intro fuel s hp ⟨zero,count⟩ run
  obtain ⟨j,p,hj,ht,pp,mp,rp⟩ :=
    Initialize.exec_copy (by decide) (by decide) copy fuel s hp trivial run
  rw [zero] at mp
  obtain ⟨l,v,hl,hv,pv,⟨mv,_⟩,rv⟩ :=
    Initialize.exec_set (by decide) reset j p pp trivial rp
  obtain ⟨b,w,hb,hw,pw,mw,rw'⟩ :=
    Messages.exec_test (i := 0) (by decide) (by decide) (by decide) guard pos.le
      (bound.trans_lt (by decide)) l v pv
      ⟨by rw [mv,memWrite_same],by rw [mv,memWrite_ne (by decide),mp,memWrite_ne (by decide),count]⟩ rv
  rw [ite_eq_right pos.ne] at pw
  refine ⟨b,w,by omega,by omega,pw,⟨?_,by rw [mw,mv,memWrite_same],?_⟩,rw'⟩
  · rw [mw,mv,memWrite_ne (by decide),mp,memWrite_same]; rfl
  · rintro a ⟨left,right⟩
    rw [mw,mv,memWrite_ne right,mp,memWrite_ne left]

/-- Only three digest slots, three initial cursors, the limb counter
and scratch cell, and the first matrix-start cell can change. -/
def kept (a : Nat) := resetFrame a ∧ copies a ∧ lastFrame a

structure Opened (m u : Mem) (f d q : Digest64) : Prop where
  digests : Digests u f d q
  matrices : u (t 3) = cell 0
  points : u (t 4) = cell 0
  claims : u (t 5) = cell 0
  first : u Hop3ProdRam.batMatStart = cell 0
  position : u (t 7) = cell 0
  same : MemAgreeOn kept m u

theorem exec_open (rom : Checked prog) (valid : sh < 8) (pos : 0 < n) (bound : n ≤ 32) :
    ExecLeadsP prog pubIo memSize tape 8375 8556
      (fun s => s.mem (t 0) = cell sh ∧ s.mem (t 1) = cell n ∧
        DigestLimbsAt s.mem (Hop3ProdRam.hdrS1Com+16*sh) f ∧ DigestLimbsAt s.mem Hop3ProdRam.s2Commit d ∧
        DigestLimbsAt s.mem Hop3ProdRam.qCommit q)
      (fun s u => Opened s.mem u.mem f d q) := by
  intro fuel s hp ⟨shard,count,first,second,quot⟩ run
  obtain ⟨j,p,hj,ht,pp,⟨mat,pt,cl,mp⟩,rp⟩ := exec_reset rom fuel s hp trivial run
  have firstP : DigestLimbsAt p.mem (Hop3ProdRam.hdrS1Com+16*sh) f := by
    apply ObserveVk.digest_preserved _ first
    intro i hi
    apply mp
    unfold resetFrame t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.hdrS1Com
    omega
  have secondP : DigestLimbsAt p.mem Hop3ProdRam.s2Commit d := by
    apply ObserveVk.digest_preserved _ second
    intro i hi
    apply mp
    unfold resetFrame t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.s2Commit
    omega
  have quotP : DigestLimbsAt p.mem Hop3ProdRam.qCommit q := by
    apply ObserveVk.digest_preserved _ quot
    intro i hi
    apply mp
    unfold resetFrame t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.qCommit
    omega
  obtain ⟨l,v,hl,hv,pv,⟨digests,mv⟩,rv⟩ :=
    exec_copies (f := f) (d := d) (q := q) rom valid j p pp
      ⟨(mp _ (by unfold resetFrame; decide)).trans shard,firstP,secondP,quotP⟩ rp
  have cursors (a : Nat) (h : 1 ≤ a ∧ a ≤ 5) : v.mem (t a) = p.mem (t a) := by
    apply mv
    simp only [copies,frame,dest,t,Hop3ProdRam.t,Hop3ProdRam.tBase,Hop3ProdRam.batCom]
    omega
  obtain ⟨b,w,hb,hw,pw,⟨start,zero,mw⟩,rw'⟩ :=
    exec_guard rom pos bound l v pv ⟨(cursors _ (by decide)).trans mat,
      (cursors _ (by decide)).trans ((mp _ (by unfold resetFrame; decide)).trans count)⟩ rv
  refine ⟨b,w,by omega,by omega,pw,⟨⟨ObserveVk.digest_preserved ?_ digests.first,
    ObserveVk.digest_preserved ?_ digests.second,ObserveVk.digest_preserved ?_ digests.quotient⟩,
    (mw _ (by unfold lastFrame; decide)).trans ((cursors _ (by decide)).trans mat),
    (mw _ (by unfold lastFrame; decide)).trans ((cursors _ (by decide)).trans pt),
    (mw _ (by unfold lastFrame; decide)).trans ((cursors _ (by decide)).trans cl),start,zero,?_⟩,rw'⟩
  · intro i hi; apply mw; unfold lastFrame t Hop3ProdRam.t Hop3ProdRam.tBase
    unfold Hop3ProdRam.batMatStart Hop3ProdRam.batCom; omega
  · intro i hi; apply mw; unfold lastFrame t Hop3ProdRam.t Hop3ProdRam.tBase
    unfold Hop3ProdRam.batMatStart Hop3ProdRam.batCom; omega
  · intro i hi; apply mw; unfold lastFrame t Hop3ProdRam.t Hop3ProdRam.tBase
    unfold Hop3ProdRam.batMatStart Hop3ProdRam.batCom; omega
  · rintro a ⟨ha,hb,hc⟩
    rw [mw _ hc,mv _ hb,mp _ ha]

end BatchCom

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.BatchCom.exec_open' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BatchCom.exec_open

end Cryptix.CertiWHIR.Exec.Hop3Rom

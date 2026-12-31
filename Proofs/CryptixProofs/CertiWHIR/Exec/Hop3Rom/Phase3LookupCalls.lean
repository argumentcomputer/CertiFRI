import CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3ExtObserve
import CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3NextRestartState

/-! # Lookup challenge calls and the clean fork

At PC 7482 the pinned message has been observed. The caller samples β,
stores its entire extension cell, observes that same cell and samples γ.
It then stores γ and saves the current state handle and round. Only the
two scalar fork slots are written through r0.
-/

set_option autoImplicit false
set_option maxRecDepth 8192

namespace Cryptix.CertiWHIR.Exec.Hop3Rom

open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Blake2b Cryptix.CertiFRI.P3.V7
open Cryptix.CertiWHIR.Blake2b512Air Cryptix.CertiWHIR.Hop4Air Cryptix.CertiWHIR.Hop3Air
open Cryptix.CertiWHIR.Exec.Ext5AirSound Cryptix.CertiWHIR.Exec.Hop4AirSound
open ProductionRom (checkAt checkAt_iff)
open NextRestart (Mem cell handle)
open private Initialize.copy Initialize.exec_copy
  from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3Init

variable {prog : Array VmInstr} {pubIo : PubIoMap} {memSize : Nat} {tape : VmTape}
  {sp pc : Nat} {c : V7Challenger} {x : GoldilocksExt5}
  {sys : System Goldilocks Digest64} {pre : BatchPreamble Goldilocks Digest64}
  {pins : Pins.Batch} {z0 : GoldilocksExt5}

namespace LookupCalls

private def move (src dst : Nat) := emitLoadAbs src ++ emitStoreAbs dst

private def sendBeta := move Ram.RET0 Hop3ProdRam.beta ++
  (move Hop3ProdRam.beta Ram.ARG0 ++ [insJal 24330])

private def saveFork := Initialize.copy Ram.CH_STATE_H Hop3ProdRam.forkStateH ++
  Initialize.copy Ram.CH_ROUND_ID Hop3ProdRam.forkRoundId

/-- The caller occupies the half-open interval [7482, 7519). -/
def main := [insJal 24678] ++ (sendBeta ++ ([insJal 24678] ++
  (move Ram.RET0 Hop3ProdRam.gamma ++ saveFork)))

theorem main_length : main.length = 37 := by rfl

structure Checked (prog : Array VmInstr) : Prop where
  pinned : ProductionRom.checkPinnedMessage prog = true
  sample : ProductionRom.checkSample prog = true
  dispatch : ExtDispatch.Checked prog
  betaCall : prog[7482]? = some (insJal 24678)
  betaSave : CodeAt prog 7483 sendBeta
  gammaCall : prog[7496]? = some (insJal 24678)
  gammaSave : CodeAt prog 7497 (move Ram.RET0 Hop3ProdRam.gamma)
  fork : CodeAt prog 7503 saveFork

end LookupCalls

/-- Check the full caller and the already linked sample, observer and pinned reader. -/
def ProductionRom.checkLookupCalls (prog : Array VmInstr) : Bool :=
  ProductionRom.checkPinnedMessage prog && checkAt prog 7482 LookupCalls.main

namespace LookupCalls

theorem checked (ok : ProductionRom.checkLookupCalls prog = true) : Checked prog := by
  obtain ⟨pinned,block⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨pins,slice⟩ := Bool.and_eq_true_iff.mp pinned
  obtain ⟨beta,c1⟩ := codeAt_split (checkAt_iff.mp block) (n := 1) rfl
  obtain ⟨store,c2⟩ := codeAt_split c1 (n := 13) rfl
  obtain ⟨gamma,c3⟩ := codeAt_split c2 (n := 1) rfl
  obtain ⟨save,fork⟩ := codeAt_split c3 (n := 6) rfl
  exact ⟨pinned,(Bool.and_eq_true_iff.mp pins).1,(ExtSlice.checked slice).dispatch,
    codeAt_head beta,store,codeAt_head gamma,save,fork⟩

private theorem exec_move {src dst : Nat} (hs : src < Goldilocks.order)
    (hd : dst < Goldilocks.order) (code : CodeAt prog pc (move src dst)) :
    ExecLeadsP prog pubIo memSize tape pc (pc+6) (fun _ => True)
      (fun s u => u.mem = memWrite s.mem dst (s.mem src)) := by
  intro f s hp _ run
  obtain ⟨g,t,hg,ht,pt,et,rt⟩ :=
    exec_emitLoadAbs hs (codeAt_append_left code) f s hp trivial run
  obtain ⟨j,u,hj,hu,pu,eu,ru⟩ :=
    exec_emitStoreAbs hd (codeAt_append_right code) g t pt trivial rt
  exact ⟨j,u,hj.trans hg,ht.trans hu,pu,by rw [eu,et],ru⟩

/-- β and γ call the same extension sampler. The return addresses differ. -/
private theorem call_sample (code : prog[pc]? = some (insJal 24678)) :
    ExecLeadsP prog pubIo memSize tape pc 24678 (fun _ => True)
      (fun s u => u.r3 = Goldilocks.ofNat (pc+1) ∧ u.mem = s.mem) := by
  intro f s hp _ run
  obtain ⟨g,t,hg,ht,pt,et,rt⟩ :=
    exec_jal (target := 24678) (by decide) code f s hp trivial run
  exact ⟨g,t,hg,ht,pt,by rw [et]; exact ⟨rfl,rfl⟩,rt⟩

theorem exec_call_beta (rom : Checked prog) :
    ExecLeadsP prog pubIo memSize tape 7482 24678 (fun _ => True)
      (fun s u => u.r3 = Goldilocks.ofNat 7483 ∧ u.mem = s.mem) :=
  call_sample rom.betaCall

theorem exec_call_gamma (rom : Checked prog) :
    ExecLeadsP prog pubIo memSize tape 7496 24678 (fun _ => True)
      (fun s u => u.r3 = Goldilocks.ofNat 7497 ∧ u.mem = s.mem) :=
  call_sample rom.gammaCall

/-- The exact value passed to the observer is the one just written to β. -/
theorem beta_writes (rom : Checked prog) :
    ExecLeadsP prog pubIo memSize tape 7483 24330 (fun _ => True)
      (fun s u => u.r3 = Goldilocks.ofNat 7496 ∧
        u.mem = memWrite (memWrite s.mem Hop3ProdRam.beta (s.mem Ram.RET0))
          Ram.ARG0 (s.mem Ram.RET0)) := by
  obtain ⟨save,rest⟩ := codeAt_split rom.betaSave (n := 6) rfl
  obtain ⟨arg,call⟩ := codeAt_split rest (n := 6) rfl
  intro f s hp _ run
  obtain ⟨g,t,hg,ht,pt,mt,rt⟩ :=
    exec_move (src := Ram.RET0) (dst := Hop3ProdRam.beta)
      (by decide) (by decide) save f s hp trivial run
  obtain ⟨j,u,hj,hu,pu,mu,ru⟩ :=
    exec_move (src := Hop3ProdRam.beta) (dst := Ram.ARG0)
      (by decide) (by decide) arg g t pt trivial rt
  obtain ⟨k,v,hk,hv,pv,ev,rv⟩ :=
    exec_jal (target := 24330) (by decide) (codeAt_head call) j u pu trivial ru
  rw [mt,memWrite_same] at mu
  exact ⟨k,v,by omega,by omega,pv,by rw [ev]; exact ⟨rfl,mu⟩,rv⟩

theorem gamma_write (rom : Checked prog) :
    ExecLeadsP prog pubIo memSize tape 7497 7503 (fun _ => True)
      (fun s u => u.mem = memWrite s.mem Hop3ProdRam.gamma (s.mem Ram.RET0)) :=
  exec_move (src := Ram.RET0) (dst := Hop3ProdRam.gamma)
    (by decide) (by decide) rom.gammaSave

/-- Copying the fork uses the low limbs, even if the source cells have
nonzero higher limbs. -/
theorem fork_writes (rom : Checked prog) :
    ExecLeadsP prog pubIo memSize tape 7503 7519 (fun _ => True)
      (fun s u => u.mem = memWrite (memWrite s.mem Hop3ProdRam.forkStateH
        (GoldilocksExt5.embed (s.mem Ram.CH_STATE_H).c0)) Hop3ProdRam.forkRoundId
        (GoldilocksExt5.embed (s.mem Ram.CH_ROUND_ID).c0)) := by
  obtain ⟨state,round⟩ := codeAt_split rom.fork (n := 8) rfl
  intro f s hp _ run
  obtain ⟨g,t,hg,ht,pt,mt,rt⟩ :=
    Initialize.exec_copy (a := Ram.CH_STATE_H) (b := Hop3ProdRam.forkStateH)
      (by decide) (by decide) state f s hp trivial run
  obtain ⟨j,u,hj,hu,pu,mu,ru⟩ :=
    Initialize.exec_copy (a := Ram.CH_ROUND_ID) (b := Hop3ProdRam.forkRoundId)
      (by decide) (by decide) round g t pt trivial rt
  rw [mt,memWrite_ne (show Ram.CH_ROUND_ID ≠ Hop3ProdRam.forkStateH by decide)] at mu
  exact ⟨j,u,hj.trans hg,ht.trans hu,pu,mu,ru⟩

/-- The checked pinned table supplies the complete nonempty payload at
the first sampling call, with no independent byte-list premise. -/
theorem prepare_beta {m u : Mem} (obs : Pins.Observed tape m u sys pre c z0 sp pins) :
    (Pins.flat pins).toList.flatMap ExtSlow.bytes ≠ [] ∧
    NextRestart.Collecting tape u c 2 ((Pins.flat pins).toList.flatMap ExtSlow.bytes) := by
  constructor
  · intro empty
    have len := ExtSlice.payload_length (Pins.flat pins).toList
    rw [empty,List.length_nil,Array.length_toList] at len
    have pos := obs.positive
    omega
  · have stream := NextRestart.of_second obs.stream
    rw [Pins.pending_pinned pins c obs.stream.empty] at stream
    exact stream

/-- After β is saved and reloaded for observation, every live field of
the clean second-round challenger and the caller's stack survives. -/
theorem exec_store_beta (rom : Checked prog) (hi : sp+9 < 42) :
    ExecLeadsP prog pubIo memSize tape 7483 24330
      (fun s => s.mem Ram.SP = cell sp ∧ s.mem Ram.RET0 = x ∧ NextRestart.AfterDraw tape s.mem c 2)
      (fun s u => u.r3 = Goldilocks.ofNat 7496 ∧ u.mem Ram.SP = cell sp ∧
        u.mem Ram.ARG0 = x ∧ NextRestart.AfterDraw tape u.mem c 2 ∧
        handle u.mem = handle s.mem ∧ u.mem Hop3ProdRam.beta = x ∧
        MemAgreeOn (fun a => Sample.extFrame sp a ∧ a ≠ Hop3ProdRam.beta) s.mem u.mem) := by
  intro f s hp ⟨stack,val,draw⟩ run
  obtain ⟨g,t,hg,ht,pt,⟨ra,mt⟩,rt⟩ := beta_writes rom f s hp trivial run
  rw [val] at mt
  have same (a : Nat) (arg : a ≠ Ram.ARG0) (beta : a ≠ Hop3ProdRam.beta) : t.mem a = s.mem a := by
    rw [mt,memWrite_ne arg,memWrite_ne beta]
  refine ⟨g,t,hg,ht,pt,⟨ra,(same _ (by decide) (by decide)).trans stack,
    by rw [mt,memWrite_same],?_,?_,by rw [mt,memWrite_ne (by decide),memWrite_same],?_⟩,rt⟩
  · apply NextRestart.keep_draw draw
    intro a _ upper
    exact same _ (by unfold Ram.ARG0; omega) (by unfold Hop3ProdRam.beta; omega)
  · unfold handle
    rw [same _ (by decide) (by decide)]
  · rintro a ⟨ha,ne⟩
    apply same _ _ ne
    unfold Sample.extFrame Ram.CALL_STACK_BASE StdRam.APP_BASE at ha
    unfold Ram.ARG0
    omega

/-- The γ store preserves the earlier β cell, Z₀, the pins and all other
application cells. The third-round output buffer is unchanged. -/
theorem exec_store_gamma (rom : Checked prog) :
    ExecLeadsP prog pubIo memSize tape 7497 7503
      (fun s => s.mem Ram.SP = cell sp ∧ s.mem Ram.RET0 = x ∧ NextRestart.AfterDraw tape s.mem c 3)
      (fun s u => u.mem Ram.SP = cell sp ∧ NextRestart.AfterDraw tape u.mem c 3 ∧
        handle u.mem = handle s.mem ∧ u.mem Hop3ProdRam.gamma = x ∧
        MemAgreeOn (fun a => Sample.extFrame sp a ∧ a ≠ Hop3ProdRam.gamma) s.mem u.mem) := by
  intro f s hp ⟨stack,val,draw⟩ run
  obtain ⟨g,t,hg,ht,pt,mt,rt⟩ := gamma_write rom f s hp trivial run
  rw [val] at mt
  have same (a : Nat) (ne : a ≠ Hop3ProdRam.gamma) : t.mem a = s.mem a := by
    rw [mt,memWrite_ne ne]
  refine ⟨g,t,hg,ht,pt,⟨(same _ (by decide)).trans stack,?_,?_,by rw [mt,memWrite_same],
    fun a ha => same a ha.2⟩,rt⟩
  · apply NextRestart.keep_draw draw
    intro a _ upper
    exact same _ (by unfold Hop3ProdRam.gamma; omega)
  · unfold handle
    rw [same _ (by decide)]

/-- Save the actual handle and round selected by the clean γ draw.
Reading the saved handle from this same tape recovers the challenger state. -/
theorem exec_fork (rom : Checked prog) :
    ExecLeadsP prog pubIo memSize tape 7503 7519
      (fun s => s.mem Ram.SP = cell sp ∧ NextRestart.AfterDraw tape s.mem c 3)
      (fun s u => u.mem Ram.SP = cell sp ∧ NextRestart.AfterDraw tape u.mem c 3 ∧
        handle u.mem = handle s.mem ∧
        u.mem Hop3ProdRam.forkStateH = GoldilocksExt5.embed (s.mem Ram.CH_STATE_H).c0 ∧
        tape.b2Table (u.mem Hop3ProdRam.forkStateH).c0.toNat = c.state ∧
        u.mem Hop3ProdRam.forkRoundId = cell 3 ∧
        MemAgreeOn (fun a => a ≠ Hop3ProdRam.forkStateH ∧ a ≠ Hop3ProdRam.forkRoundId)
          s.mem u.mem) := by
  intro f s hp ⟨stack,draw⟩ run
  obtain ⟨g,t,hg,ht,pt,mt,rt⟩ := fork_writes rom f s hp trivial run
  have same (a : Nat) (ne : a ≠ Hop3ProdRam.forkStateH ∧ a ≠ Hop3ProdRam.forkRoundId) :
      t.mem a = s.mem a := by
    rw [mt,memWrite_ne ne.2,memWrite_ne ne.1]
  have slot : t.mem Hop3ProdRam.forkStateH = GoldilocksExt5.embed (s.mem Ram.CH_STATE_H).c0 := by
    rw [mt,memWrite_ne (by decide),memWrite_same]
  refine ⟨g,t,hg,ht,pt,⟨(same _ (by decide)).trans stack,?_,?_,slot,?_,?_,same⟩,rt⟩
  · apply NextRestart.keep_draw draw
    intro a _ upper
    exact same _ (by unfold Hop3ProdRam.forkStateH Hop3ProdRam.forkRoundId; omega)
  · unfold handle
    rw [same _ (by decide)]
  · rw [slot]
    exact draw.state
  · rw [mt,memWrite_same,draw.round]
    rfl

/-- The two samples and the intervening observation preserve this region.
The caller writes four application cells in addition to scratch space. -/
def frame (sp a : Nat) : Prop := Sample.extFrame sp a ∧
  a ≠ Hop3ProdRam.beta ∧ a ≠ Hop3ProdRam.gamma ∧
  a ≠ Hop3ProdRam.forkStateH ∧ a ≠ Hop3ProdRam.forkRoundId

/-- Recover the pinned table, the earlier draw and the untouched part of the
original decoded application memory after the caller finishes. -/
theorem keep_observed {m u v : Mem} (obs : Pins.Observed tape m u sys pre c z0 sp pins)
    (keep : MemAgreeOn (frame sp) u v) :
    Pins.Stored v pins ∧ v Hop3ProdRam.z0 = z0 ∧
    MemAgreeOn (fun a => Pins.firstFrame a ∧ frame sp a) m v := by
  refine ⟨Pins.keep_stored ?_ obs.stored,?_,fun a ha => (keep a ha.2).trans (obs.keep a ha.1)⟩
  · intro a high
    apply keep
    unfold Hop3ProdRam.pinnedOff at high
    unfold frame Sample.extFrame StdRam.APP_BASE Hop3ProdRam.beta Hop3ProdRam.gamma
      Hop3ProdRam.forkStateH Hop3ProdRam.forkRoundId
    omega
  · exact (keep _ ⟨.inr (by decide),by decide⟩).trans obs.challenge

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.LookupCalls.main_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms main_length

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.LookupCalls.checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms checked

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.LookupCalls.exec_call_beta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exec_call_beta

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.LookupCalls.exec_call_gamma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exec_call_gamma

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.LookupCalls.beta_writes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms beta_writes

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.LookupCalls.gamma_write' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gamma_write

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.LookupCalls.fork_writes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fork_writes

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.LookupCalls.prepare_beta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms prepare_beta

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.LookupCalls.exec_store_beta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exec_store_beta

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.LookupCalls.exec_store_gamma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exec_store_gamma

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.LookupCalls.exec_fork' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exec_fork

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.LookupCalls.keep_observed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms keep_observed

end LookupCalls
end Cryptix.CertiWHIR.Exec.Hop3Rom

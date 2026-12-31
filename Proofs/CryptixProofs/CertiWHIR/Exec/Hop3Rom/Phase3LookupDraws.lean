import CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3LookupCallsLimbs
import CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3NextWord
import CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3NextRestart

/-! # The two successful lookup draws on the installed ROM

Start with the actual pinned observation at PC 7482. Both sampler calls,
the observation of β and the saved state at the clean fork use the same
tape. Successful bounded draws supply the two sample equations. The RAM
facts and the execution through the optional coordinate stores follow.
-/

set_option autoImplicit false
set_option maxRecDepth 8192

namespace Cryptix.CertiWHIR.Exec.Hop3Rom

open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Blake2b Cryptix.CertiFRI.P3.V7
open Cryptix.CertiWHIR.Blake2b512Air Cryptix.CertiWHIR.Hop4Air Cryptix.CertiWHIR.Hop3Air
open Cryptix.CertiWHIR.Exec.Ext5AirSound Cryptix.CertiWHIR.Exec.Hop4AirSound
open NextRestart (Mem cell handle)
open private ExtSlice.room_of_le from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3ExtObserve

namespace LookupCalls

variable {prog : Array VmInstr} {pubIo : PubIoMap} {tape : VmTape}
  {m : Mem} {sp : Nat} {c afterBeta afterGamma : V7Challenger} {x y z0 : GoldilocksExt5}
  {sys : System Goldilocks Digest64} {pre : BatchPreamble Goldilocks Digest64}
  {pins : Pins.Batch}

/-- The first memory is the input to the original Z₀ sampler. The second
is the state immediately after the pins, and the third is the output
at the clean fork or after copying its two coordinate vectors. -/
structure Drawn (tape : VmTape) (m s u : Mem) (sys : System Goldilocks Digest64)
    (pre : BatchPreamble Goldilocks Digest64) (afterBeta afterGamma : V7Challenger)
    (z0 x y : GoldilocksExt5) (sp : Nat) (pins : Pins.Batch) : Prop where
  valid : pinsOk sys pre pins = true
  stored : Pins.Stored u pins
  positive : 0 < (Pins.flat pins).size
  stack : u Ram.SP = cell sp
  challenge : u Hop3ProdRam.z0 = z0
  beta : u Hop3ProdRam.beta = x
  gamma : u Hop3ProdRam.gamma = y
  live : NextRestart.AfterDraw tape u afterGamma 3
  betaCounter : afterBeta.squeezeCtr.toNat ≤ 320
  counter : afterGamma.squeezeCtr.toNat ≤ 320
  forkHandle : u Hop3ProdRam.forkStateH = GoldilocksExt5.embed (u Ram.CH_STATE_H).c0
  forkState : tape.b2Table (u Hop3ProdRam.forkStateH).c0.toNat = afterGamma.state
  forkRound : u Hop3ProdRam.forkRoundId = cell 3
  handles : handle u ≤ handle s+36192
  total : handle u ≤ handle m+99320
  keep : MemAgreeOn (fun a => Pins.firstFrame a ∧ frame sp a ∧ LookupLimbs.frame a) m u

private theorem restart_keeps {a : Nat} (h : Sample.extFrame sp a) : Restart.frame sp a := by
  rcases h with h | h
  · exact .inl h
  · exact .inr (.inr (.inr h))

/-- The first call consumes the nonempty pinned payload. Its stored return
value is passed to the observer to start the next round. -/
private theorem draw_beta (rom : Checked prog) (lo : 10 ≤ sp) (hi : sp+9 < 42)
    (drawBeta : (c.observeBytes ⟨((Pins.flat pins).toList.flatMap ExtSlow.bytes).toArray⟩).sampleExt5Aux
      64 = (afterBeta,some x)) :
    ExecLeadsP prog pubIo hop3Cdhz25ProdConfig.memSize tape 7482 7496
      (fun s => Pins.Observed tape m s.mem sys pre c z0 sp pins ∧
        8*(handle s.mem+19552)+8 < Goldilocks.order)
      (fun s u => u.mem Ram.SP = cell sp ∧ u.mem Hop3ProdRam.beta = x ∧
        NextRestart.Collecting tape u.mem afterBeta 3 (ExtSlow.bytes x) ∧
        afterBeta.squeezeCtr.toNat ≤ 320 ∧ handle u.mem ≤ handle s.mem+19552 ∧
        MemAgreeOn (fun a => Sample.extFrame sp a ∧ a ≠ Hop3ProdRam.beta) s.mem u.mem) := by
  intro f s hp ⟨obs,room⟩ run
  obtain ⟨pending,stream⟩ := prepare_beta obs
  obtain ⟨g,t,hg,ht,pt,⟨ra,mt⟩,rt⟩ := exec_call_beta rom f s hp trivial run
  obtain ⟨j,u,hj,hu,pu,⟨stack,val,draw,count,cost,keep⟩,ru⟩ :=
    ProductionRom.sample_next (c := c) (ret := 7483) (r := 2) rom.sample lo hi
      (by decide) (by decide) pending drawBeta g t pt
      ⟨ra,mt ▸ obs.stack,mt ▸ stream,by
        rw [mt]
        exact ExtSlice.room_of_le (Nat.add_le_add_left (by decide) _) room⟩ rt
  rw [mt] at cost keep
  obtain ⟨k,v,hk,hv,pv,⟨ra',sv,arg,after,id,beta,same⟩,rv⟩ :=
    exec_store_beta (c := afterBeta) (x := x) rom hi j u pu ⟨stack,val,draw⟩ ru
  obtain ⟨l,w,hl,hw,pw,⟨sw,spent,collect,app⟩,rw'⟩ :=
    NextRestart.exec_beta (ret := 7496) (c := afterBeta) (v := x)
      rom.dispatch lo (by omega) (by decide) k v pv
      ⟨ra',sv,arg,after,ExtSlice.room_of_le (by clear * - id cost; omega) room⟩ rv
  refine ⟨l,w,by omega,by omega,pw,⟨sw,?_,collect,count,by omega,?_⟩,rw'⟩
  · exact (app _ (.inr (.inr (.inr (by decide))))).trans beta
  · intro a ha
    exact (app a (restart_keeps ha.1)).trans ((same a ha).trans (keep a ha.1))

private def gammaFrame (sp a : Nat) := Sample.extFrame sp a ∧ a ≠ Hop3ProdRam.gamma ∧
  a ≠ Hop3ProdRam.forkStateH ∧ a ≠ Hop3ProdRam.forkRoundId

/-- The γ draw starts from the newly observed β. Saving γ and the fork
uses no additional handles. -/
private theorem draw_gamma (rom : Checked prog) (lo : 10 ≤ sp) (hi : sp+9 < 42)
    (drawGamma : (afterBeta.observeBytes ⟨(ExtSlow.bytes x).toArray⟩).sampleExt5Aux 64 =
      (afterGamma,some y)) :
    ExecLeadsP prog pubIo hop3Cdhz25ProdConfig.memSize tape 7496 7519
      (fun s => s.mem Ram.SP = cell sp ∧
        NextRestart.Collecting tape s.mem afterBeta 3 (ExtSlow.bytes x) ∧
        8*(handle s.mem+16640)+8 < Goldilocks.order)
      (fun s u => u.mem Ram.SP = cell sp ∧ u.mem Hop3ProdRam.gamma = y ∧
        NextRestart.AfterDraw tape u.mem afterGamma 3 ∧ afterGamma.squeezeCtr.toNat ≤ 320 ∧
        u.mem Hop3ProdRam.forkStateH = GoldilocksExt5.embed (u.mem Ram.CH_STATE_H).c0 ∧
        tape.b2Table (u.mem Hop3ProdRam.forkStateH).c0.toNat = afterGamma.state ∧
        u.mem Hop3ProdRam.forkRoundId = cell 3 ∧ handle u.mem ≤ handle s.mem+16640 ∧
        MemAgreeOn (gammaFrame sp) s.mem u.mem) := by
  intro f s hp ⟨ss,stream,room⟩ run
  have pending : ExtSlow.bytes x ≠ [] := by
    intro empty
    have len := ExtSlow.bytes_length x
    rw [empty,List.length_nil] at len
    omega
  obtain ⟨g,t,hg,ht,pt,⟨ra,mt⟩,rt⟩ := exec_call_gamma rom f s hp trivial run
  obtain ⟨j,u,hj,hu,pu,⟨stack,val,draw,count,cost,keep⟩,ru⟩ :=
    ProductionRom.sample_next (c := afterBeta) (ret := 7497) (r := 3) rom.sample lo hi
      (by decide) (by decide) pending drawGamma g t pt
      ⟨ra,mt ▸ ss,mt ▸ stream,mt ▸ room⟩ rt
  rw [mt] at cost keep
  obtain ⟨k,v,hk,hv,pv,⟨sv,after,id,gamma,same⟩,rv⟩ :=
    exec_store_gamma (sp := sp) (c := afterGamma) (x := y) rom j u pu ⟨stack,val,draw⟩ ru
  obtain ⟨l,w,hl,hw,pw,⟨sw,clean,spent,slot,digest,round,app⟩,rw'⟩ :=
    exec_fork (sp := sp) (c := afterGamma) rom k v pv ⟨sv,after⟩ rv
  refine ⟨l,w,by omega,by omega,pw,⟨sw,(app _ (by decide)).trans gamma,clean,count,
    ?_,digest,round,by omega,?_⟩,rw'⟩
  · rw [app Ram.CH_STATE_H (by decide),slot]
  · intro a ha
    exact (app a ha.2.2).trans ((same a ⟨ha.1,ha.2.1⟩).trans (keep a ha.1))

/-- Execute both draws on the same bounded accepting computation,
including the β observation and the two clean fork stores. -/
theorem exec_draws (rom : Checked prog) (lo : 10 ≤ sp) (hi : sp+9 < 42)
    (drawBeta : (c.observeBytes ⟨((Pins.flat pins).toList.flatMap ExtSlow.bytes).toArray⟩).sampleExt5Aux
      64 = (afterBeta,some x))
    (drawGamma : (afterBeta.observeBytes ⟨(ExtSlow.bytes x).toArray⟩).sampleExt5Aux 64 =
      (afterGamma,some y)) :
    ExecLeadsP prog pubIo hop3Cdhz25ProdConfig.memSize tape 7482 7519
      (fun s => Pins.Observed tape m s.mem sys pre c z0 sp pins ∧
        8*(handle s.mem+36192)+8 < Goldilocks.order)
      (fun s u => Drawn tape m s.mem u.mem sys pre afterBeta afterGamma z0 x y sp pins ∧
        MemAgreeOn (frame sp) s.mem u.mem) := by
  intro f s hp ⟨obs,room⟩ run
  obtain ⟨g,t,hg,ht,pt,⟨st,beta,stream,ctrB,spent,keep⟩,rt⟩ :=
    draw_beta (m := m) (sys := sys) (pre := pre) (z0 := z0) (pins := pins) rom lo hi
      drawBeta f s hp ⟨obs,ExtSlice.room_of_le (Nat.add_le_add_left (by decide) _) room⟩ run
  obtain ⟨j,u,hj,hu,pu,⟨su,gamma,live,ctrG,slot,digest,round,cost,app⟩,ru⟩ :=
    draw_gamma (x := x) rom lo hi drawGamma g t pt
      ⟨st,stream,ExtSlice.room_of_le (by clear * - spent; omega) room⟩ rt
  have same : MemAgreeOn (frame sp) s.mem u.mem := by
    intro a ha
    exact (app a ⟨ha.1,ha.2.2⟩).trans (keep a ⟨ha.1,ha.2.1⟩)
  obtain ⟨stored,challenge,prior⟩ := keep_observed obs same
  have start : handle s.mem ≤ handle m+63128 := obs.handles
  refine ⟨j,u,hj.trans hg,ht.trans hu,pu,⟨⟨obs.valid,stored,obs.positive,su,challenge,?_,gamma,
    live,ctrB,ctrG,slot,digest,round,by omega,by omega,?_⟩,same⟩,ru⟩
  · exact (app _ ⟨.inr (by decide),by decide⟩).trans beta
  · exact fun a ha => prior a ⟨ha.1,ha.2.1⟩

/-- Continue the same execution to the next accumulator instruction,
with β and γ also available in verifier coordinate order. -/
theorem exec_draws_limbs (ok : ProductionRom.checkLookupLimbs prog = true)
    (lo : 10 ≤ sp) (hi : sp+9 < 42)
    (drawBeta : (c.observeBytes ⟨((Pins.flat pins).toList.flatMap ExtSlow.bytes).toArray⟩).sampleExt5Aux
      64 = (afterBeta,some x))
    (drawGamma : (afterBeta.observeBytes ⟨(ExtSlow.bytes x).toArray⟩).sampleExt5Aux 64 =
      (afterGamma,some y)) :
    ExecLeadsP prog pubIo hop3Cdhz25ProdConfig.memSize tape 7482 7609
      (fun s => Pins.Observed tape m s.mem sys pre c z0 sp pins ∧
        8*(handle s.mem+36192)+8 < Goldilocks.order)
      (fun s u => Drawn tape m s.mem u.mem sys pre afterBeta afterGamma z0 x y sp pins ∧
        LookupLimbs.Slots u.mem x y ∧
        MemAgreeOn (fun a => frame sp a ∧ LookupLimbs.frame a) s.mem u.mem) := by
  intro f s hp input run
  obtain ⟨g,t,hg,ht,pt,⟨draw,keep⟩,rt⟩ :=
    exec_draws (m := m) (sys := sys) (pre := pre) (z0 := z0) (pins := pins)
      (checked (Bool.and_eq_true_iff.mp ok).1) lo hi drawBeta drawGamma f s hp input run
  obtain ⟨j,u,hj,hu,pu,⟨stack,live,cost,beta,gamma,slots,app⟩,ru⟩ :=
    LookupLimbs.exec_clean (sp := sp) (c := afterGamma) (x := x) (y := y) ok g t pt
      ⟨draw.stack,draw.live,draw.beta,draw.gamma⟩ rt
  have prev := app Hop3ProdRam.forkStateH (by unfold LookupLimbs.frame; decide)
  refine ⟨j,u,hj.trans hg,ht.trans hu,pu,
    ⟨⟨draw.valid,LookupLimbs.keep_stored app draw.stored,draw.positive,stack,
      (app _ (by unfold LookupLimbs.frame; decide)).trans draw.challenge,beta,gamma,live,
      draw.betaCounter,draw.counter,?_,?_,?_,?_,?_,?_⟩,slots,?_⟩,ru⟩
  · rw [prev,app Ram.CH_STATE_H (by unfold LookupLimbs.frame; decide),draw.forkHandle]
  · rw [prev]
    exact draw.forkState
  · exact (app _ (by unfold LookupLimbs.frame; decide)).trans draw.forkRound
  · rw [cost]
    exact draw.handles
  · rw [cost]
    exact draw.total
  · exact fun a ha => (app a ha.2.2).trans (draw.keep a ha)
  · exact fun a ha => (app a ha.2).trans (keep a ha.1)

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.LookupCalls.exec_draws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exec_draws

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.LookupCalls.exec_draws_limbs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exec_draws_limbs

end LookupCalls
end Cryptix.CertiWHIR.Exec.Hop3Rom

import CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3MessageAccumulator
import CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3First

/-! # Message accumulation on the accepting Hop 3 tape

Recover the message rows and the saved count from the decoded tables at
PC 7263. Use the actual lookup draw and the same continuation at PC 7609.
Cell 42 survives the bounded draws and the pinned observations. Its
value at PC 7263 now suffices for every inverse check and survives to
the entry of the claims loop, even if the message table was empty.
-/

set_option autoImplicit false
set_option maxRecDepth 8192

namespace Cryptix.CertiWHIR.Exec.Hop3Rom

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7
open Cryptix.CertiWHIR.Hop4Air Cryptix.CertiWHIR.Hop3Air
open Cryptix.CertiWHIR.Exec.Ext5AirSound Cryptix.CertiWHIR.Exec.Hop4AirSound
open ProductionRom (checkAt checkAt_iff addresses)
open NextRestart (Mem cell handle)

variable {prog : Array VmInstr} {pubIo : PubIoMap} {tape : VmTape}
  {sp fuel : Nat} {x y z0 : GoldilocksExt5} {b g c : V7Challenger}
  {sys : System Goldilocks Digest64} {pre : BatchPreamble Goldilocks Digest64}
  {m u v w : Mem} {s : VmState} {pins : Pins.Batch} {vkMeta : V7VkDigestMeta}

/-- From the first extension sampler at PC 7263 through the coordinate
stores ending at PC 7609, the original constant cell is unchanged. -/
theorem LookupCalls.Drawn.const_one
    (draw : LookupCalls.Drawn tape m u v sys pre b g z0 x y sp pins) :
    v Ram.CONST_ONE = m Ram.CONST_ONE :=
  draw.keep _ ⟨by unfold Pins.firstFrame; decide,
    ⟨.inl ⟨by decide,.inr rfl⟩,by decide⟩,by unfold LookupLimbs.frame; decide⟩

namespace MessageAcc

/-- The sole low constant read by the message loop. -/
def Constant (m : Mem) (pre : BatchPreamble Goldilocks Digest64) : Prop :=
  pre.messages.size ≠ 0 → m Ram.CONST_ONE = GoldilocksExt5.one

private theorem original
    (draw : LookupCalls.Drawn tape m u v sys pre b g z0 x y sp pins)
    (a : Nat) (low : Hop3ProdRam.claimsOff ≤ a) (high : a < Hop3ProdRam.pinnedOff) :
    v a = m a := by
  apply draw.keep
  unfold Pins.firstFrame LookupCalls.frame LookupLimbs.frame Sample.extFrame
    StdRam.APP_BASE Hop3ProdRam.tBase Hop3ProdRam.beta Hop3ProdRam.gamma
    Hop3ProdRam.betaC Hop3ProdRam.gammaC Hop3ProdRam.forkStateH Hop3ProdRam.forkRoundId
    Hop3ProdRam.z0
  unfold Hop3ProdRam.claimsOff at low
  omega

/-- No independent message-table or challenge hypothesis is needed. -/
theorem inputs (start : First.Tables m sys vkMeta pre)
    (draw : LookupCalls.Drawn tape m u v sys pre b g z0 x y sp pins)
    (one : Constant v pre) : Inputs v pre.messages x y := by
  have atCount : v Hop3ProdRam.nMsgs = m Hop3ProdRam.nMsgs :=
    draw.keep _ ⟨by unfold Pins.firstFrame; decide,⟨.inr (by decide),by decide⟩,
      by unfold LookupLimbs.frame; decide⟩
  refine ⟨atCount.trans start.phase2.mem_nMsgs,
    start.messages.congr ?_,draw.beta,draw.gamma,one⟩
  intro a ha
  exact original draw a (Nat.le_trans (by decide) ha.1) ha.2

/-- Live state at the start of the claims loop. The fork is still clean,
all pin offsets and challenge limbs survive, and the handle count is unchanged. -/
structure Finished (tape : VmTape) (v w : Mem) (pre : BatchPreamble Goldilocks Digest64)
    (g : V7Challenger) (z0 x y : GoldilocksExt5) (sp : Nat) (pins : Pins.Batch) : Prop where
  stack : w Ram.SP = cell sp
  index : w (t 0) = cell pre.messages.size
  sum : messagesAccumulator x y (rows pre.messages) = (true,w Hop3ProdRam.totalLogup)
  same : MemAgreeOn (frame sp) v w
  input : Inputs w pre.messages x y
  shards : w Hop3ProdRam.nShards = cell pre.headers.size
  claims : Hop3Phase2ClaimsAt w pre.headers
  stored : Pins.Stored w pins
  challenge : w Hop3ProdRam.z0 = z0
  live : NextRestart.AfterDraw tape w g 3
  forkState : tape.b2Table (w Hop3ProdRam.forkStateH).c0.toNat = g.state
  forkRound : w Hop3ProdRam.forkRoundId = cell 3
  slots : LookupLimbs.Slots w x y
  handles : handle w = handle v

private theorem finish (start : First.Tables m sys vkMeta pre)
    (draw : LookupCalls.Drawn tape m u v sys pre b g z0 x y sp pins)
    (lo : 10 ≤ sp) (hi : sp+1 < 42) (slots : LookupLimbs.Slots v x y) (input : Inputs v pre.messages x y)
    (stack : w Ram.SP = cell sp) (idx : w (t 0) = cell pre.messages.size)
    (sum : messagesAccumulator x y (rows pre.messages) = (true,w Hop3ProdRam.totalLogup))
    (same : MemAgreeOn (frame sp) v w) : Finished tape v w pre g z0 x y sp pins := by
  have prior : v Hop3ProdRam.nShards = m Hop3ProdRam.nShards :=
    draw.keep _ ⟨by unfold Pins.firstFrame; decide,⟨.inr (by decide),by decide⟩,
      by unfold LookupLimbs.frame; decide⟩
  have small (a : Nat) (low : 76 ≤ a) (high : a ≤ 95) : w a = v a := by
    apply same
    unfold frame callFrame MessageFp.frame Ram.SP StdRam.S0 StdRam.S1 StdRam.S2 Ram.RET0
      Ram.ARG0 Ram.ARG1 Hop3ProdRam.totalLogup t Hop3ProdRam.t Hop3ProdRam.tBase
    omega
  have limb (a : Nat) (low : Hop3ProdRam.betaC ≤ a) (high : a < Hop3ProdRam.gammaC+5) :
      w a = v a := by
    apply same
    unfold Hop3ProdRam.betaC at low
    unfold Hop3ProdRam.gammaC at high
    exact app hi (by unfold StdRam.APP_BASE; omega) (by unfold Hop3ProdRam.totalLogup; omega)
      (by unfold t Hop3ProdRam.t Hop3ProdRam.tBase; omega)
  refine ⟨stack,idx,sum,same,input.keep hi same,?_,start.claims.congr ?_,
    Pins.keep_stored ?_ draw.stored,?_,NextRestart.keep_draw draw.live small,?_,?_,⟨?_,?_⟩,?_⟩
  · rw [same _ (app hi (by decide) (by decide) (by decide)),prior]
    exact start.phase2.mem_nShards
  · intro a ha
    rw [same _ (tables hi (Nat.le_trans (by decide) ha.1))]
    exact original draw a ha.1 (ha.2.trans_le (by decide))
  · intro a high
    exact same a (tables hi (Nat.le_trans (by decide) high))
  · exact (same _ (app hi (by decide) (by decide) (by decide))).trans draw.challenge
  · rw [same _ (app hi (by decide) (by decide) (by decide))]
    exact draw.forkState
  · exact (same _ (app hi (by decide) (by decide) (by decide))).trans draw.forkRound
  · intro j
    rw [limb _ (Nat.le_add_right _ _) (by unfold Hop3ProdRam.betaC Hop3ProdRam.gammaC; omega),
      slots.beta j]
  · intro j
    rw [limb _ (by unfold Hop3ProdRam.betaC Hop3ProdRam.gammaC; omega)
      (by omega),slots.gamma j]
  · unfold handle
    rw [same _ (by
      unfold frame callFrame MessageFp.frame Ram.B2_NEXT_H Ram.SP StdRam.S0 StdRam.S1
        StdRam.S2 Ram.RET0 Ram.ARG0 Ram.ARG1 Hop3ProdRam.totalLogup t Hop3ProdRam.t Hop3ProdRam.tBase
      omega)]

/-- Continue a successful lookup run using precisely its pinned rows,
lookup challenges and the original decoded message table. -/
theorem continue_draw (rom : Checked prog) (lo : 10 ≤ sp) (hi : sp+1 < 42)
    (start : First.Tables m sys vkMeta pre)
    (draw : LookupCalls.Drawn tape m u s.mem sys pre b g z0 x y sp pins)
    (slots : LookupLimbs.Slots s.mem x y) (one : Constant s.mem pre) (pc : s.pc = 7609)
    (run : runMicroVmFuel prog pubIo hop3Cdhz25ProdConfig.memSize tape fuel s = some true) :
    ∃ (k : Nat) (w : VmState), k < fuel ∧ s.step < w.step ∧ w.pc = 7687 ∧
      Finished tape s.mem w.mem pre g z0 x y sp pins ∧
      runMicroVmFuel prog pubIo hop3Cdhz25ProdConfig.memSize tape k w = some true := by
  have input := inputs start draw one
  obtain ⟨k,w,hk,hw,pw,⟨ss,idx,sum,same⟩,rw'⟩ :=
    exec_accumulate (msgs := pre.messages) (x := x) (y := y) rom lo hi
      fuel s pc ⟨draw.stack,input⟩ run
  exact ⟨k,w,hk,hw,pw,finish start draw lo hi slots input ss idx sum same,rw'⟩

/-- The accepting computation, with the preserved constant and the
full message result. Only the two bounded lookup samplers can exhaust. -/
def Completed (prog : Array VmInstr) (pubIo : PubIoMap) (tape : VmTape)
    (fuel : Nat) (s : VmState) (m : Mem) (sys : System Goldilocks Digest64)
    (pre : BatchPreamble Goldilocks Digest64) (c : V7Challenger) (z0 : GoldilocksExt5)
    (sp : Nat) (pins : Pins.Batch) : Prop :=
  LookupMessage.Exhausted c pins ∨
    ∃ (b g : V7Challenger) (x y : GoldilocksExt5) (k : Nat) (u : VmState),
      LookupMessage.installed c pins = (x,y,v7BatchChallenger.observe ⟨g,true⟩ (.ext y)) ∧
      (c.observeBytes ⟨(LookupMessage.payload pins).toArray⟩).sampleExt5Aux 64 = (b,some x) ∧
      (b.observeBytes ⟨(ExtSlow.bytes x).toArray⟩).sampleExt5Aux 64 = (g,some y) ∧
      k < fuel ∧ s.step < u.step ∧ u.pc = 7609 ∧
      LookupCalls.Drawn tape m s.mem u.mem sys pre b g z0 x y sp pins ∧
      LookupLimbs.Slots u.mem x y ∧
      MemAgreeOn (fun a => LookupCalls.frame sp a ∧ LookupLimbs.frame a) s.mem u.mem ∧
      runMicroVmFuel prog pubIo hop3Cdhz25ProdConfig.memSize tape k u = some true ∧
      u.mem Ram.CONST_ONE = GoldilocksExt5.one ∧
      ∃ (l : Nat) (w : VmState), l < k ∧ u.step < w.step ∧ w.pc = 7687 ∧
        Finished tape u.mem w.mem pre g z0 x y sp pins ∧
        w.mem Ram.CONST_ONE = GoldilocksExt5.one ∧
        runMicroVmFuel prog pubIo hop3Cdhz25ProdConfig.memSize tape l w = some true

end MessageAcc

/-- The initial value at PC 7263 suffices for both lookup draws and the
entire message loop. No later memory or denominator witness is needed. -/
theorem ProductionRom.message_payload_preserved
    (ok : ProductionRom.checkMessageAccumulator prog = true)
    (lo : 10 ≤ sp) (hi : sp+1 < 42) (start : First.Tables m sys vkMeta pre)
    (one : m Ram.CONST_ONE = GoldilocksExt5.one)
    (draws : LookupMessage.Outcome prog pubIo tape fuel s m sys pre c z0 sp pins) :
    MessageAcc.Completed prog pubIo tape fuel s m sys pre c z0 sp pins := by
  rcases draws with failed | ⟨b,g,x,y,k,u,eq,db,dg,hk,hu,pc,draw,slots,keep,run⟩
  · exact .inl failed
  have before := draw.const_one.trans one
  obtain ⟨l,w,hl,hw,pw,result,cont⟩ := MessageAcc.continue_draw (MessageAcc.checked ok)
    lo hi start draw slots (fun _ => before) pc run
  have after := (result.same _ ⟨MessageAcc.call_one hi,by decide,by decide⟩).trans before
  exact .inr ⟨b,g,x,y,k,u,eq,db,dg,hk,hu,pc,draw,slots,keep,run,before,
    l,w,hl,hw,pw,result,after,cont⟩

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.LookupCalls.Drawn.const_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LookupCalls.Drawn.const_one

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.message_payload_preserved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProductionRom.message_payload_preserved

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.MessageAcc.inputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MessageAcc.inputs

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.MessageAcc.continue_draw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MessageAcc.continue_draw


end Cryptix.CertiWHIR.Exec.Hop3Rom

import CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3ClaimAccumulator

/-! # The end of Phase 3 on the installed accepting tape

Continue from the message accumulator through the nested claims loop.
The saved fork, both lookup challenges, pinned values and message sum
occur on the same execution as all the per-shard sums. The next
instruction at 7826 starts the shard verifier.
-/

set_option autoImplicit false
set_option maxRecDepth 8192

namespace Cryptix.CertiWHIR.Exec.Hop3Rom

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7
open Cryptix.CertiWHIR.Hop4Air Cryptix.CertiWHIR.Hop3Air
open Cryptix.CertiWHIR.Exec.Ext5AirSound Cryptix.CertiWHIR.Exec.Hop4AirSound
open ProductionRom (checkAt checkAt_iff)
open MessageAcc (t callFrame call_app call_one)
open NextRestart (Mem cell handle)

variable {prog : Array VmInstr} {pubIo : PubIoMap} {tape : VmTape}
  {sp fuel : Nat} {x y z0 : GoldilocksExt5} {g c : V7Challenger}
  {sys : System Goldilocks Digest64} {pre : BatchPreamble Goldilocks Digest64}
  {m u v : Mem} {s : VmState} {pins : Pins.Batch}

namespace ClaimAcc

/-- State handed off to Phase 4. The message accumulator is unchanged and
each shard's own claim accumulator is at its indexed RAM address. -/
structure Finished (tape : VmTape) (u v : Mem) (pre : BatchPreamble Goldilocks Digest64)
    (g : V7Challenger) (z0 x y : GoldilocksExt5) (sp : Nat) (pins : Pins.Batch) : Prop where
  stack : v Ram.SP = cell sp
  index : v (t 0) = cell pre.headers.size
  results : Results v pre.headers x y pre.headers.size
  same : MemAgreeOn (frame sp) u v
  input : Inputs v pre.headers x y
  sum : messagesAccumulator x y (MessageAcc.rows pre.messages) = (true,v Hop3ProdRam.totalLogup)
  stored : Pins.Stored v pins
  challenge : v Hop3ProdRam.z0 = z0
  live : NextRestart.AfterDraw tape v g 3
  forkState : tape.b2Table (v Hop3ProdRam.forkStateH).c0.toNat = g.state
  forkRound : v Hop3ProdRam.forkRoundId = cell 3
  slots : LookupLimbs.Slots v x y
  handles : handle v = handle u

private theorem finish (prior : MessageAcc.Finished tape m u pre g z0 x y sp pins)
    (one : u Ram.CONST_ONE = GoldilocksExt5.one)
    (lo : 10 ≤ sp) (hi : sp+1 < 42)
    (stack : v Ram.SP = cell sp) (idx : v (t 0) = cell pre.headers.size)
    (results : Results v pre.headers x y pre.headers.size)
    (same : MemAgreeOn (frame sp) u v) :
    Finished tape u v pre g z0 x y sp pins := by
  have input : Inputs u pre.headers x y :=
    ⟨prior.shards,prior.claims,prior.input.beta,prior.input.gamma,one⟩
  have small (a : Nat) (low : 76 ≤ a) (high : a ≤ 95) : v a = u a := by
    apply same
    unfold frame baseFrame callFrame MessageFp.frame Ram.SP StdRam.S0 StdRam.S1 StdRam.S2
      Ram.RET0 Ram.ARG0 Ram.ARG1 t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.hdrShardAcc
      Hop3ProdRam.claimsOff
    omega
  have limb (a : Nat) (low : Hop3ProdRam.betaC ≤ a) (high : a < Hop3ProdRam.gammaC+5) :
      v a = u a := by
    apply same
    unfold Hop3ProdRam.betaC at low
    unfold Hop3ProdRam.gammaC at high
    exact app hi (by unfold StdRam.APP_BASE; omega)
      (by unfold t Hop3ProdRam.t Hop3ProdRam.tBase; omega)
      (by unfold Hop3ProdRam.hdrShardAcc Hop3ProdRam.claimsOff; omega)
  refine ⟨stack,idx,results,same,input.keep hi same,?_,Pins.keep_stored ?_ prior.stored,?_,
    NextRestart.keep_draw prior.live small,?_,?_,⟨?_,?_⟩,?_⟩
  · rw [same _ (app hi (by decide) (by decide) (by decide))]
    exact prior.sum
  · intro a low
    exact same a (high hi (Nat.le_trans (by decide) low))
  · exact (same _ (app hi (by decide) (by decide) (by decide))).trans prior.challenge
  · rw [same _ (app hi (by decide) (by decide) (by decide))]
    exact prior.forkState
  · exact (same _ (app hi (by decide) (by decide) (by decide))).trans prior.forkRound
  · intro j
    rw [limb _ (Nat.le_add_right _ _) (by unfold Hop3ProdRam.betaC Hop3ProdRam.gammaC; omega),
      prior.slots.beta j]
  · intro j
    rw [limb _ (by unfold Hop3ProdRam.betaC Hop3ProdRam.gammaC; omega)
      (by omega),prior.slots.gamma j]
  · unfold handle
    rw [same _ (by
      unfold frame baseFrame callFrame MessageFp.frame Ram.B2_NEXT_H Ram.SP StdRam.S0 StdRam.S1
        StdRam.S2 Ram.RET0 Ram.ARG0 Ram.ARG1 t Hop3ProdRam.t Hop3ProdRam.tBase
        Hop3ProdRam.hdrShardAcc Hop3ProdRam.claimsOff
      omega)]

/-- Continue directly from the verified message result. No additional
claim-table, fingerprint, or nonzero-denominator hypothesis is needed. -/
theorem continue_messages (rom : Checked prog) (lo : 10 ≤ sp) (hi : sp+1 < 42)
    (prior : MessageAcc.Finished tape m s.mem pre g z0 x y sp pins)
    (one : s.mem Ram.CONST_ONE = GoldilocksExt5.one)
    (pc : s.pc = 7687)
    (run : runMicroVmFuel prog pubIo hop3Cdhz25ProdConfig.memSize tape fuel s = some true) :
    ∃ (k : Nat) (u : VmState), k < fuel ∧ s.step < u.step ∧ u.pc = 7826 ∧
      Finished tape s.mem u.mem pre g z0 x y sp pins ∧
      runMicroVmFuel prog pubIo hop3Cdhz25ProdConfig.memSize tape k u = some true := by
  obtain ⟨k,u,hk,hu,pu,⟨su,idx,results,same⟩,ru⟩ :=
    exec_accumulate (hs := pre.headers) (x := x) (y := y) rom lo hi fuel s pc
      ⟨prior.stack,prior.shards,prior.claims,prior.input.beta,prior.input.gamma,one⟩ run
  exact ⟨k,u,hk,hu,pu,finish prior one lo hi su idx results same,ru⟩

/-- On a successful pair of lookup draws the stored sums and accepting
continuation through PC 7826 concern the very same tape and claim rows. -/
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
        MessageAcc.Finished tape u.mem w.mem pre g z0 x y sp pins ∧
        w.mem Ram.CONST_ONE = GoldilocksExt5.one ∧
        runMicroVmFuel prog pubIo hop3Cdhz25ProdConfig.memSize tape l w = some true ∧
        ∃ (n : Nat) (q : VmState), n < l ∧ w.step < q.step ∧ q.pc = 7826 ∧
          Finished tape w.mem q.mem pre g z0 x y sp pins ∧
          runMicroVmFuel prog pubIo hop3Cdhz25ProdConfig.memSize tape n q = some true

end ClaimAcc

/-- From the installed message payload, only the original lookup sampler
exhaustion remains as an alternative to the full claim results. -/
theorem ProductionRom.claim_payload (ok : ProductionRom.checkClaimAccumulator prog = true)
    (lo : 10 ≤ sp) (hi : sp+1 < 42)
    (done : MessageAcc.Completed prog pubIo tape fuel s m sys pre c z0 sp pins) :
    ClaimAcc.Completed prog pubIo tape fuel s m sys pre c z0 sp pins := by
  rcases done with failed | ⟨b,g,x,y,k,u,eq,db,dg,hk,hu,pc,draw,slots,keep,run,one,
      l,w,hl,hw,pw,prior,constant,cont⟩
  · exact .inl failed
  exact .inr ⟨b,g,x,y,k,u,eq,db,dg,hk,hu,pc,draw,slots,keep,run,one,
    l,w,hl,hw,pw,prior,constant,cont,
    ClaimAcc.continue_messages (ClaimAcc.checked ok) lo hi prior constant pw cont⟩

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.ClaimAcc.continue_messages' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ClaimAcc.continue_messages

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.claim_payload' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProductionRom.claim_payload

end Cryptix.CertiWHIR.Exec.Hop3Rom

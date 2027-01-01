import CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase4ShardCalls

/-! # The first shard on the accepting execution

Carry the fork, challenge values and both accumulators into Phase 4.
The shard index is the one written by the caller. The active map reads
the same header flags as the decoded preamble at PC 7263.
-/

set_option autoImplicit false
set_option maxRecDepth 8192

namespace Cryptix.CertiWHIR.Exec.Hop3Rom

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7
open Cryptix.CertiWHIR.Blake2b512Air Cryptix.CertiWHIR.Hop4Air Cryptix.CertiWHIR.Hop3Air
open Cryptix.CertiWHIR.Exec.Ext5AirSound Cryptix.CertiWHIR.Exec.Hop4AirSound
open ProductionRom (b2 checkAt checkAt_iff)
open MessageAcc (t)
open NextRestart (Mem cell handle)
open Observe (observePc observeVal)

variable {prog : Array VmInstr} {pubIo : PubIoMap} {tape : VmTape}
  {sp i fuel : Nat} {c b g : V7Challenger} {x y z0 : GoldilocksExt5}
  {sys : System Goldilocks Digest64} {pre : BatchPreamble Goldilocks Digest64}
  {pins : Pins.Batch} {vkMeta : V7VkDigestMeta} {m v u w q z : Mem} {s : VmState}

namespace ShardStart

/-- The circuit count and every header's original flag vector remain
available for the active-map loop. -/
structure Active (m : Mem) (sys : System Goldilocks Digest64)
    (pre : BatchPreamble Goldilocks Digest64) : Prop where
  count : m Hop3ProdRam.nCirc = cell sys.circuits.size
  positive : 1 ≤ sys.circuits.size
  cap : sys.circuits.size ≤ Hop3ProdRam.maxCirc
  valid : ∀ i (hi : i < pre.headers.size), P2ActOk sys pre.headers[i].active
  flags : ∀ i (hi : i < pre.headers.size) j, j < sys.circuits.size →
    m (Hop3ProdRam.hdrActive+i*Hop3ProdRam.maxCirc+j) =
      cell (if pre.headers[i].active.getD j false then 1 else 0)

def firstFrame (a : Nat) := frame a ∧ a ≠ t 0

private theorem before {a : Nat} (low : StdRam.APP_BASE ≤ a) (high : a < t 0) :
    firstFrame a := by
  refine ⟨⟨.inr low,?_⟩,high.ne⟩
  unfold t Hop3ProdRam.t at high
  unfold setupFrame t Hop3ProdRam.t
  omega

private theorem after {a : Nat} (low : Hop3ProdRam.circMeta ≤ a) :
    firstFrame a := by
  unfold Hop3ProdRam.circMeta at low
  unfold firstFrame frame VkSaved setupFrame t Hop3ProdRam.t Hop3ProdRam.tBase StdRam.APP_BASE
  omega

private theorem active (hi : sp+8 < 42)
    (start : First.Tables m sys vkMeta pre)
    (draw : LookupCalls.Drawn tape m v u sys pre b g z0 x y sp pins)
    (msgs : MessageAcc.Finished tape u w pre g z0 x y sp pins)
    (claims : ClaimAcc.Finished tape w q pre g z0 x y sp pins)
    (same : MemAgreeOn firstFrame q z) : Active z sys pre := by
  have cap := start.phase1.ncirc_le
  have small : sp+1 < 42 := by omega
  refine ⟨?_,start.phase1.ncirc_pos,cap,?_,?_⟩
  · rw [same _ (before (by decide) (by decide)),
      claims.same _ (ClaimAcc.app small (by decide) (by decide) (by decide)),
      msgs.same _ (MessageAcc.app small (by decide) (by decide) (by decide)),
      draw.keep _ ⟨by unfold Pins.firstFrame; decide,⟨.inr (by decide),by decide⟩,
        by unfold LookupLimbs.frame; decide⟩,start.phase1.mem_nCirc]
  · intro j hj
    exact (start.phase2.shards_ok j hj).1
  · intro j hj k hk
    have bound := hj.trans_le start.phase2.shards_le
    let a := Hop3ProdRam.hdrActive + j * Hop3ProdRam.maxCirc + k
    have low : Hop3ProdRam.circMeta ≤ a := Nat.le_trans (by decide)
      (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
    have high : a < Hop3ProdRam.hdrShardAcc := by
      unfold a Hop3ProdRam.hdrActive Hop3ProdRam.hdrShardAcc Hop3ProdRam.maxCirc
      unfold Hop3ProdRam.maxCirc at cap
      omega
    have old : Pins.firstFrame a ∧ LookupCalls.frame sp a ∧ LookupLimbs.frame a := by
      unfold Pins.firstFrame LookupCalls.frame LookupLimbs.frame Sample.extFrame
        StdRam.APP_BASE Hop3ProdRam.tBase Hop3ProdRam.beta Hop3ProdRam.gamma
        Hop3ProdRam.betaC Hop3ProdRam.gammaC Hop3ProdRam.forkStateH Hop3ProdRam.forkRoundId
        Hop3ProdRam.z0 Hop3ProdRam.pinnedOff
      unfold Hop3ProdRam.circMeta at low
      unfold Hop3ProdRam.hdrShardAcc at high
      omega
    have passed : ClaimAcc.frame sp a := by
      apply ClaimAcc.app small
      · exact Nat.le_trans (by decide) low
      · unfold t Hop3ProdRam.t Hop3ProdRam.tBase
        unfold Hop3ProdRam.circMeta at low
        omega
      · omega
    exact (same _ (after low)).trans ((claims.same _ passed).trans
      ((msgs.same _ (MessageAcc.tables small low)).trans
        ((draw.keep _ old).trans ((start.phase2.shards_ok j hj).2.2.2.2.1 k hk))))

/-- Initial state for the first active-map iteration, with the installed
challenger's exact observation sequence and the lookup results retained. -/
structure Entered (tape : VmTape) (m q z : Mem) (sys : System Goldilocks Digest64)
    (pre : BatchPreamble Goldilocks Digest64) (c g : V7Challenger) (z0 x y : GoldilocksExt5)
    (sp : Nat) (pins : Pins.Batch) : Prop where
  stack : z Ram.SP = cell sp
  shard : z (t 0) = cell 0
  position : z (t 1) = cell 0
  base : z (t 2) = cell 0
  circuit : z (t 3) = cell 0
  same : MemAgreeOn firstFrame q z
  active : Active z sys pre
  exactState : v7BatchChallenger.observe (LookupMessage.installed c pins).2.2 (observeNat 0) =
    ⟨g.observeBytes ⟨(payload y 0).toArray⟩,true⟩
  stream : NextRestart.Collecting tape z g 4 (payload y 0)
  fork : Fork tape z g
  claims : ClaimAcc.Results z pre.headers x y pre.headers.size
  sum : messagesAccumulator x y (MessageAcc.rows pre.messages) = (true,z Hop3ProdRam.totalLogup)
  challenges : z Hop3ProdRam.beta = x ∧ z Hop3ProdRam.gamma = y ∧ z Hop3ProdRam.z0 = z0
  slots : LookupLimbs.Slots z x y
  stored : Pins.Stored z pins
  handles : handle z ≤ handle m+102440

private theorem finish (hi : sp+8 < 42)
    (start : First.Tables m sys vkMeta pre)
    (lookup : LookupMessage.installed c pins = (x,y,v7BatchChallenger.observe ⟨g,true⟩ (.ext y)))
    (draw : LookupCalls.Drawn tape m v u sys pre b g z0 x y sp pins)
    (msgs : MessageAcc.Finished tape u w pre g z0 x y sp pins)
    (claims : ClaimAcc.Finished tape w q pre g z0 x y sp pins)
    (ss : z Ram.SP = cell sp) (idx : z (t 0) = cell 0) (pos : z (t 1) = cell 0)
    (base : z (t 2) = cell 0) (ci : z (t 3) = cell 0)
    (stream : NextRestart.Collecting tape z g 4 (payload y 0))
    (cost : handle z ≤ handle q + 3120)
    (same : MemAgreeOn firstFrame q z) :
    Entered tape m q z sys pre c g z0 x y sp pins := by
  have copy (a : Nat) (low : StdRam.APP_BASE ≤ a) (high : a < t 0) : z a = q a :=
    same _ (before low high)
  refine ⟨ss,idx,pos,base,ci,same,active hi start draw msgs claims same,
    observe_shard lookup (by decide),stream,
    ⟨?_,?_,stream.absorb,stream.squeeze,stream.pending,stream.empty,stream.absorbDomain,
      stream.squeezeDomain,claims.live.round_eq⟩,?_,?_,⟨?_,?_,?_⟩,⟨?_,?_⟩,
    Pins.keep_stored ?_ claims.stored,?_⟩
  · rw [copy _ (by decide) (by decide),claims.forkState]
  · exact (copy _ (by decide) (by decide)).trans claims.forkRound
  · intro j hj valid
    rw [same _ (after (Nat.le_trans (by decide) (Nat.le_add_right _ _)))]
    exact claims.results j hj valid
  · rw [copy _ (by decide) (by decide)]
    exact claims.sum
  · exact (copy _ (by decide) (by decide)).trans claims.input.beta
  · exact (copy _ (by decide) (by decide)).trans claims.input.gamma
  · exact (copy _ (by decide) (by decide)).trans claims.challenge
  · intro j
    rw [copy _ (Nat.le_trans (by decide) (Nat.le_add_right _ _))
      (by unfold t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.betaC; omega)]
    exact claims.slots.beta j
  · intro j
    rw [copy _ (Nat.le_trans (by decide) (Nat.le_add_right _ _))
      (by unfold t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.gammaC; omega)]
    exact claims.slots.gamma j
  · intro a low
    exact same a (after (Nat.le_trans (by decide) low))
  · have drawCost := draw.total
    rw [claims.handles,msgs.handles] at cost
    omega

/-- Enter the first shard on the original continuation. Positivity of
the shard count comes from the same decoded preamble, and the handle
budget includes both lookup draws, gamma and the shard number. -/
theorem first_shard (rom : Checked prog) (lo : 10 ≤ sp) (hi : sp+8 < 42)
    (start : First.Tables m sys vkMeta pre)
    (room : 8*(handle m+102440)+8 < Goldilocks.order)
    (lookup : LookupMessage.installed c pins = (x,y,v7BatchChallenger.observe ⟨g,true⟩ (.ext y)))
    (draw : LookupCalls.Drawn tape m v u sys pre b g z0 x y sp pins)
    (msgs : MessageAcc.Finished tape u w pre g z0 x y sp pins)
    (claims : ClaimAcc.Finished tape w s.mem pre g z0 x y sp pins)
    (pc : s.pc = 7826)
    (run : runMicroVmFuel prog pubIo hop3Cdhz25ProdConfig.memSize tape fuel s = some true) :
    ∃ (j : Nat) (p : VmState), j < fuel ∧ s.step < p.step ∧ p.pc = 7909 ∧
      Entered tape m s.mem p.mem sys pre c g z0 x y sp pins ∧
      runMicroVmFuel prog pubIo hop3Cdhz25ProdConfig.memSize tape j p = some true := by
  obtain ⟨f,r,hf,hr,pr,mr,rr⟩ := exec_zero rom fuel s pc trivial run
  have low (a : Nat) (small : a < t 0) : r.mem a = s.mem a := by
    rw [mr,memWrite_ne small.ne]
  have fork : Fork tape s.mem g :=
    ⟨claims.forkState,claims.forkRound,claims.live.absorb,claims.live.squeeze,
      claims.live.pending,claims.live.empty,claims.live.absorbDomain,claims.live.squeezeDomain,
      claims.live.round_eq⟩
  have cost0 : handle r.mem = handle s.mem := by unfold handle; rw [low _ (by decide)]
  have cost1 := draw.total
  have spent : 8*(handle r.mem+3120)+8 < Goldilocks.order := by
    rw [cost0,claims.handles,msgs.handles]
    omega
  obtain ⟨j,p,hj,ht,pp,⟨ss,shard,pos,base,ci,stream,cost,same⟩,rp⟩ :=
    exec_shard (i := 0) (n := pre.headers.size) (g := g) (y := y)
      rom lo hi start.phase2.shards_pos start.phase2.shards_le f r pr
      ⟨(low _ (by decide)).trans claims.stack,by rw [mr,memWrite_same],
        (low _ (by decide)).trans claims.input.count,(low _ (by decide)).trans claims.input.gamma,
        fork.keep low,spent⟩ rr
  rw [cost0] at cost
  rw [Nat.zero_mul] at base
  refine ⟨j,p,hj.trans hf,hr.trans ht,pp,
    finish hi start lookup draw msgs claims ss shard pos base ci stream cost ?_,rp⟩
  intro a ha
  rw [same _ ha.1,mr,memWrite_ne ha.2]

/-- Keep the old witnesses and extend that same accepting tape to the
first active-map iteration. -/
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
          ClaimAcc.Finished tape w.mem q.mem pre g z0 x y sp pins ∧
          runMicroVmFuel prog pubIo hop3Cdhz25ProdConfig.memSize tape n q = some true ∧
          ∃ (j : Nat) (p : VmState), j < n ∧ q.step < p.step ∧ p.pc = 7909 ∧
            Entered tape m q.mem p.mem sys pre c g z0 x y sp pins ∧
            runMicroVmFuel prog pubIo hop3Cdhz25ProdConfig.memSize tape j p = some true

end ShardStart

/-- Continue the checked claim results without an independent shard,
lookup challenge or transcript witness. -/
theorem ProductionRom.shard_start (ok : ProductionRom.checkShardStart prog = true)
    (lo : 10 ≤ sp) (hi : sp+8 < 42)
    (start : First.Tables m sys vkMeta pre)
    (room : 8*(handle m+102440)+8 < Goldilocks.order)
    (done : ClaimAcc.Completed prog pubIo tape fuel s m sys pre c z0 sp pins) :
    ShardStart.Completed prog pubIo tape fuel s m sys pre c z0 sp pins := by
  rcases done with failed | ⟨b,g,x,y,k,u,eq,db,dg,hk,hu,pc,draw,slots,keep,run,one,
      l,w,hl,hw,pw,msgs,constant,cont,n,q,hn,hq,pq,claims,rq⟩
  · exact .inl failed
  exact .inr ⟨b,g,x,y,k,u,eq,db,dg,hk,hu,pc,draw,slots,keep,run,one,
    l,w,hl,hw,pw,msgs,constant,cont,n,q,hn,hq,pq,claims,rq,
    ShardStart.first_shard (ShardStart.checked ok) lo hi start room eq draw msgs claims pq rq⟩

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.ShardStart.first_shard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ShardStart.first_shard

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.shard_start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProductionRom.shard_start

end Cryptix.CertiWHIR.Exec.Hop3Rom

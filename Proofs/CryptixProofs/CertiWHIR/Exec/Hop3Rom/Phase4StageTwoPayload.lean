import CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase4StageTwo

/-! # The first digest of the shard's second message

The digest extracted from the installed witness reader supplies both
the RAM representation and the next observation at the fork selected
by the earlier lookup draws. Every active position, pinned value and
accumulator survives the two calls.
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
open Cryptix.CertiWHIR.Exec.WhirVerSchedule (pushDigest64_empty_eq_toBytes)

variable {prog : Array VmInstr} {pubIo : PubIoMap} {tape : VmTape} {sp fuel i : Nat}
  {c g : V7Challenger} {x y z0 : GoldilocksExt5} {d : Digest64}
  {sys : System Goldilocks Digest64} {pre : BatchPreamble Goldilocks Digest64}
  {pins : Pins.Batch} {m v u z : Mem} {s : VmState}

namespace StageTwo

/-- Once the shard index is absorbed, the head of `secondMessage` appends
the 64 canonical bytes of the stored stage-two commitment. -/
theorem observe_commit (d : Digest64)
    (atShard : v7BatchChallenger.observe (LookupMessage.installed c pins).2.2 (observeNat i) =
      ⟨g.observeBytes ⟨(ShardStart.payload y i).toArray⟩,true⟩) :
    v7BatchChallenger.observe
      (v7BatchChallenger.observe (LookupMessage.installed c pins).2.2 (observeNat i))
      (.digest d) = ⟨g.observeBytes ⟨(payload y i d).toArray⟩,true⟩ := by
  have join : (⟨(ShardStart.payload y i).toArray⟩ : ByteArray) ++ d.toBytes =
      ⟨(payload y i d).toArray⟩ := by
    apply ByteArray.ext
    apply Array.toList_inj.mp
    simp [payload,ByteArray.data_append]
  rw [atShard]
  simp only [v7BatchChallenger,Bool.not_true,Bool.false_eq_true,↓reduceIte,
    V7Challenger.observeDigest64,V7Challenger.observeBytes,pushDigest64_empty_eq_toBytes,
    ByteArray.append_assoc,join]

private theorem high {a : Nat} (h : Hop3ProdRam.qCommit ≤ a) : frame a := by
  unfold Hop3ProdRam.qCommit at h
  unfold frame VkSaved StdRam.APP_BASE Hop3ProdRam.s2Commit
  omega

private theorem keep_map {bits : Array Bool} {ids : List Nat} {ci : Nat}
    (same : MemAgreeOn frame u z)
    (maps : ActiveMap.Tables u bits ci ids) : ActiveMap.Tables z bits ci ids := by
  refine ⟨(same _ (high (by decide))).trans maps.circuit,
    (same _ (high (by decide))).trans maps.position,?_,?_⟩
  · intro j k valid
    exact ⟨(same _ (high (Nat.le_trans (by decide) (Nat.le_add_right _ _)))).trans
        (maps.paired j k valid).1,
      (same _ (high (Nat.le_trans (by decide) (Nat.le_add_right _ _)))).trans
        (maps.paired j k valid).2⟩
  · intro k hk off
    exact (same _ (high (Nat.le_trans (by decide) (Nat.le_add_right _ _)))).trans
      (maps.inactive k hk off)

structure Finished (tape : VmTape) (m u z : Mem) (sys : System Goldilocks Digest64)
    (pre : BatchPreamble Goldilocks Digest64) (c g : V7Challenger) (z0 x y : GoldilocksExt5)
    (sp : Nat) (pins : Pins.Batch) (d : Digest64) : Prop where
  digest : DigestLimbsAt z Hop3ProdRam.s2Commit d
  exactState : v7BatchChallenger.observe
    (v7BatchChallenger.observe (LookupMessage.installed c pins).2.2 (observeNat 0))
    (.digest d) = ⟨g.observeBytes ⟨(payload y 0 d).toArray⟩,true⟩
  stream : NextRestart.Collecting tape z g 4 (payload y 0 d)
  header : 0 < pre.headers.size
  pinned : 0 < pins.size
  maps : ActiveMap.Tables z pre.headers[0].active pre.headers[0].active.size
    (Cryptix.CertiFRI.Stark.activeIndices pre.headers[0].active)
  logs : z (t 1) = cell pre.headers[0].logDegrees.size
  pinsCount : z (t 1) = cell pins[0].size
  stack : z Ram.SP = cell sp
  shard : z (t 0) = cell 0
  base : z (t 2) = cell 0
  same : MemAgreeOn frame u z
  active : ShardStart.Active z sys pre
  fork : ShardStart.Fork tape z g
  claims : ClaimAcc.Results z pre.headers x y pre.headers.size
  sum : messagesAccumulator x y (MessageAcc.rows pre.messages) = (true,z Hop3ProdRam.totalLogup)
  challenges : z Hop3ProdRam.beta = x ∧ z Hop3ProdRam.gamma = y ∧ z Hop3ProdRam.z0 = z0
  slots : LookupLimbs.Slots z x y
  stored : Pins.Stored z pins
  handles : handle z ≤ handle m+104104

private theorem finish
    (atShard : v7BatchChallenger.observe (LookupMessage.installed c pins).2.2 (observeNat 0) =
      ⟨g.observeBytes ⟨(ShardStart.payload y 0).toArray⟩,true⟩)
    (old : ActiveMap.Finished tape m v u sys pre g z0 x y sp pins)
    (digest : DigestLimbsAt z Hop3ProdRam.s2Commit d)
    (stack : z Ram.SP = cell sp) (cost : handle z ≤ handle u+1664)
    (stream : NextRestart.Collecting tape z g 4 (payload y 0 d))
    (same : MemAgreeOn frame u z) :
    Finished tape m u z sys pre c g z0 x y sp pins d := by
  have keep (a : Nat) (ha : Hop3ProdRam.qCommit ≤ a) := same a (high ha)
  refine ⟨digest,observe_commit d atShard,stream,old.header,old.pinned,keep_map same old.maps,
    (keep _ (by decide)).trans old.logs,(keep _ (by decide)).trans old.pinsCount,stack,
    (keep _ (by decide)).trans old.shard,(keep _ (by decide)).trans old.base,same,
    ⟨(keep _ (by decide)).trans old.active.count,old.active.positive,old.active.cap,old.active.valid,?_⟩,
    ⟨?_,(keep _ (by decide)).trans old.fork.round,stream.absorb,stream.squeeze,stream.pending,
      stream.empty,stream.absorbDomain,stream.squeezeDomain,old.fork.round_eq⟩,?_,?_,
    ⟨(keep _ (by decide)).trans old.challenges.1,(keep _ (by decide)).trans old.challenges.2.1,
      (keep _ (by decide)).trans old.challenges.2.2⟩,⟨?_,?_⟩,Pins.keep_stored ?_ old.stored,?_⟩
  · intro j hj k hk
    rw [keep _ (by unfold Hop3ProdRam.qCommit Hop3ProdRam.hdrActive; omega)]
    exact old.active.flags j hj k hk
  · rw [keep _ (by decide)]
    exact old.fork.state
  · intro j hj h
    rw [keep _ (Nat.le_trans (by decide) (Nat.le_add_right _ _))]
    exact old.claims j hj h
  · rw [keep _ (by decide)]
    exact old.sum
  · intro j
    rw [keep _ (Nat.le_trans (by decide) (Nat.le_add_right _ _))]
    exact old.slots.beta j
  · intro j
    rw [keep _ (Nat.le_trans (by decide) (Nat.le_add_right _ _))]
    exact old.slots.gamma j
  · intro a ha
    exact keep a (Nat.le_trans (by decide) ha)
  · have prev := old.handles
    omega

/-- The additional 1,664-handle allowance covers exactly the digest call.
Its witness was read on this run after the first shard's active-map loop. -/
theorem first_commit (rom : Checked prog) (lo : 10 ≤ sp) (hi : sp+7 < 42)
    (room : 8*(handle m+104104)+8 < Goldilocks.order)
    (atShard : v7BatchChallenger.observe (LookupMessage.installed c pins).2.2 (observeNat 0) =
      ⟨g.observeBytes ⟨(ShardStart.payload y 0).toArray⟩,true⟩)
    (old : ActiveMap.Finished tape m v s.mem sys pre g z0 x y sp pins)
    (pc : s.pc = 8001)
    (run : runMicroVmFuel prog pubIo hop3Cdhz25ProdConfig.memSize tape fuel s = some true) :
    ∃ (j : Nat) (p : VmState) (d : Digest64), j < fuel ∧ s.step < p.step ∧ p.pc = 8015 ∧
      Finished tape m s.mem p.mem sys pre c g z0 x y sp pins d ∧
      runMicroVmFuel prog pubIo hop3Cdhz25ProdConfig.memSize tape j p = some true := by
  have prev := old.handles
  obtain ⟨j,p,hj,ht,pp,⟨d,limbs,stack,cost,stream,same⟩,rp⟩ :=
    exec_commit (g := g) (y := y) (i := 0) rom lo hi fuel s pc
      ⟨old.stack,old.stream,by omega⟩ run
  exact ⟨j,p,d,hj,ht,pp,finish atShard old limbs stack cost stream same,rp⟩

/-- The original tape and all earlier failure alternatives remain visible. -/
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
            ShardStart.Entered tape m q.mem p.mem sys pre c g z0 x y sp pins ∧
            runMicroVmFuel prog pubIo hop3Cdhz25ProdConfig.memSize tape j p = some true ∧
            ∃ (d : Nat) (a : VmState), d < j ∧ p.step < a.step ∧ a.pc = 8001 ∧
              ActiveMap.Finished tape m p.mem a.mem sys pre g z0 x y sp pins ∧
              runMicroVmFuel prog pubIo hop3Cdhz25ProdConfig.memSize tape d a = some true ∧
              ∃ (h : Nat) (o : VmState) (dig : Digest64), h < d ∧ a.step < o.step ∧ o.pc = 8015 ∧
                Finished tape m a.mem o.mem sys pre c g z0 x y sp pins dig ∧
                runMicroVmFuel prog pubIo hop3Cdhz25ProdConfig.memSize tape h o = some true

end StageTwo

/-- Continue a checked shard through the first observation of its second message. -/
theorem ProductionRom.stage_two (ok : ProductionRom.checkStageTwo prog = true)
    (lo : 10 ≤ sp) (hi : sp+7 < 42)
    (room : 8*(handle m+104104)+8 < Goldilocks.order)
    (done : ActiveMap.Completed prog pubIo tape fuel s m sys pre c z0 sp pins) :
    StageTwo.Completed prog pubIo tape fuel s m sys pre c z0 sp pins := by
  rcases done with failed | ⟨b,g,x,y,k,u,eq,db,dg,hk,hu,pc,draw,slots,keep,run,one,
      l,w,hl,hw,pw,msgs,constant,cont,n,q,hn,hq,pq,claims,rq,j,p,hj,ht,pp,old,rp,d,a,hd,ha,pa,maps,ra⟩
  · exact .inl failed
  exact .inr ⟨b,g,x,y,k,u,eq,db,dg,hk,hu,pc,draw,slots,keep,run,one,
    l,w,hl,hw,pw,msgs,constant,cont,n,q,hn,hq,pq,claims,rq,j,p,hj,ht,pp,old,rp,d,a,hd,ha,pa,maps,ra,
    StageTwo.first_commit (StageTwo.checked ok) lo hi room old.exactState maps pa ra⟩

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.StageTwo.observe_commit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms StageTwo.observe_commit

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.StageTwo.first_commit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms StageTwo.first_commit

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.stage_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProductionRom.stage_two

end Cryptix.CertiWHIR.Exec.Hop3Rom

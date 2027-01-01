import CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase4BatchOpen

/-! # The opening commitment table on the original accepting tape

The first source is the actual header decoded before the first
challenger draw. The second and third sources are the commitments
read by the shard verifier. These are exactly the first three
commitments of `openingClaimsPinned`, including when an optional
preprocessing batch follows them.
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
open private BatchCom.resetFrame BatchCom.copies BatchCom.lastFrame
  from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase4BatchOpen
open private ObserveVk.digest_preserved from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3Vk

variable {prog : Array VmInstr} {pubIo : PubIoMap} {tape : VmTape}
  {sp fuel : Nat} {f d q : Digest64} {g c next : V7Challenger}
  {x y z0 a zeta : GoldilocksExt5} {pins : Pins.Batch} {steps : List Nat}
  {sys : System Goldilocks Digest64} {pre : BatchPreamble Goldilocks Digest64}
  {vkMeta : V7VkDigestMeta} {m v u z : Mem} {s : VmState}

namespace BatchCom

/-- Connect the three fixed commitment slots to the installed verifier.
The optional fourth commitment is filled separately. -/
def Ordered (sys : System Goldilocks Digest64) (zeta z0 : GoldilocksExt5)
    (f d q : Digest64) : Prop :=
  ∀ {IP CP : Type} (proof : Proof Goldilocks GoldilocksExt5 Digest64 IP CP)
    (rows : Array (Array GoldilocksExt5)),
    proof.stage1Commit = f → proof.stage2Commit = d → proof.quotientCommit = q →
    ((openingClaimsPinned sys proof zeta z0 rows).toList.take 3).map (fun b => b.commitment) =
      [f,d,q]

theorem ordered (sys : System Goldilocks Digest64) (zeta z0 : GoldilocksExt5)
    (f d q : Digest64) : Ordered sys zeta z0 f d q := by
  intro IP CP proof rows first second quot
  simp only [openingClaimsPinned,Array.toList_append,first,second,quot]
  rfl

private theorem high {addr : Nat} (h : Hop3ProdRam.circMeta ≤ addr) : kept addr := by
  unfold Hop3ProdRam.circMeta at h
  simp only [kept,BatchCom.resetFrame,BatchCom.copies,BatchCom.lastFrame,frame,dest,t,
    Hop3ProdRam.t,Hop3ProdRam.tBase,Hop3ProdRam.batCom,Hop3ProdRam.batMatStart]
  omega

private theorem low {addr : Nat} (h : addr < Hop3ProdRam.batCom) : kept addr := by
  unfold Hop3ProdRam.batCom at h
  simp only [kept,BatchCom.resetFrame,BatchCom.copies,BatchCom.lastFrame,frame,dest,t,
    Hop3ProdRam.t,Hop3ProdRam.tBase,Hop3ProdRam.batCom,Hop3ProdRam.batMatStart]
  omega

structure Finished (tape : VmTape) (m v z : Mem) (sys : System Goldilocks Digest64)
    (pre : BatchPreamble Goldilocks Digest64) (next : V7Challenger) (z0 x y a zeta : GoldilocksExt5)
    (sp : Nat) (pins : Pins.Batch) (d q : Digest64) (steps : List Nat) : Prop where
  header : 0 < pre.headers.size
  openBatch : Opened v z pre.headers[0].stage1Commit d q
  order : Ordered sys zeta z0 pre.headers[0].stage1Commit d q
  stack : z Ram.SP = cell sp
  state : NextRestart.AfterDraw tape z next 5
  count : z (t 1) = cell steps.length
  positive : 0 < steps.length
  limit : steps.length ≤ 32
  base : z (t 2) = cell 0
  shard : z (t 0) = cell 0
  intermediates : Intermediate.Stored tape z 0 steps
  paired : ∀ j k, (Alpha.ids pre.headers[0].active)[j]? = some k →
    z (Hop3ProdRam.shardActCi+j) = cell k ∧ z (Hop3ProdRam.ciActPos+k) = cell j
  inactive : ∀ k, k < pre.headers[0].active.size → pre.headers[0].active.getD k false = false →
    z (Hop3ProdRam.ciActPos+k) = cell ActiveMap.absent
  claims : ClaimAcc.Results z pre.headers x y pre.headers.size
  sum : messagesAccumulator x y (MessageAcc.rows pre.messages) = (true,z Hop3ProdRam.totalLogup)
  challenges : z Hop3ProdRam.beta = x ∧ z Hop3ProdRam.gamma = y ∧ z Hop3ProdRam.z0 = z0
  alpha : z Hop3ProdRam.alpha = a
  point : z Hop3ProdRam.zeta = zeta
  stored : Pins.Stored z pins
  handles : handle z ≤ handle m+174200

private theorem finish
    (old : PointCheck.Finished tape m u v sys pre next z0 x y a zeta sp pins d q steps)
    (shard : v (t 0) = cell 0) (pos : 0 < steps.length) (bound : steps.length ≤ 32)
    (ready : Opened v z (pre.headers[0]'old.header).stage1Commit d q) :
    Finished tape m v z sys pre next z0 x y a zeta sp pins d q steps := by
  have upper (addr : Nat) (h : Hop3ProdRam.circMeta ≤ addr) := ready.same addr (high h)
  have inner (addr : Nat) (h : 2600 ≤ addr) (k : addr ≤ 3006) (ne : addr ≠ 2992) :
      z addr = v addr := by
    apply ready.same
    simp only [kept,BatchCom.resetFrame,BatchCom.copies,BatchCom.lastFrame,frame,dest,t,
      Hop3ProdRam.t,Hop3ProdRam.tBase,Hop3ProdRam.batCom,Hop3ProdRam.batMatStart]
    omega
  refine ⟨old.header,ready,ordered _ _ _ _ _ _,(ready.same _ (low (by decide))).trans old.stack,
    NextRestart.keep_draw old.state ?_,
    (inner _ (by decide) (by decide) (by decide)).trans old.position,pos,bound,
    (inner _ (by decide) (by decide) (by decide)).trans old.base,
    (inner _ (by decide) (by decide) (by decide)).trans shard,
    old.intermediates.keep ?_,?_,?_,?_,?_,
    ⟨(inner _ (by decide) (by decide) (by decide)).trans old.challenges.1,
      (inner _ (by decide) (by decide) (by decide)).trans old.challenges.2.1,
      (inner _ (by decide) (by decide) (by decide)).trans old.challenges.2.2⟩,
    (inner _ (by decide) (by decide) (by decide)).trans old.alpha,
    (inner _ (by decide) (by decide) (by decide)).trans old.point,Pins.keep_stored ?_ old.stored,?_⟩
  · intro addr _ hi
    exact ready.same addr (low (hi.trans_lt (by decide)))
  · intro addr h; exact upper addr (Nat.le_trans (by decide) h)
  · intro j k h
    exact ⟨(upper _ (Nat.le_trans (by decide) (Nat.le_add_right _ _))).trans (old.paired j k h).1,
      (upper _ (Nat.le_trans (by decide) (Nat.le_add_right _ _))).trans (old.paired j k h).2⟩
  · intro k hk off
    exact (upper _ (Nat.le_trans (by decide) (Nat.le_add_right _ _))).trans (old.inactive k hk off)
  · intro j hj h
    rw [upper _ (Nat.le_trans (by decide) (Nat.le_add_right _ _))]
    exact old.claims j hj h
  · rw [inner _ (by decide) (by decide) (by decide)]
    exact old.sum
  · intro addr h; exact upper addr (Nat.le_trans (by decide) h)
  · unfold handle
    rw [ready.same _ (low (by decide))]
    exact old.handles

/-- The preamble supplies the first commitment and the nonempty active
set. Both are tied to the same header used by the preceding tests. -/
theorem first_batch (rom : Checked prog) (start : First.Tables m sys vkMeta pre)
    (prior : MemAgreeOn PointCheck.needed m v)
    (draw : Zeta.Finished tape m u v sys pre z0 x y a zeta pins d q steps)
    (old : PointCheck.Finished tape m v s.mem sys pre next z0 x y a zeta sp pins d q steps)
    (pc : s.pc = 8375)
    (run : runMicroVmFuel prog pubIo hop3Cdhz25ProdConfig.memSize tape fuel s = some true) :
    ∃ (j : Nat) (p : VmState), j < fuel ∧ s.step < p.step ∧ p.pc = 8556 ∧
      Finished tape m s.mem p.mem sys pre next z0 x y a zeta sp pins d q steps ∧
      runMicroVmFuel prog pubIo hop3Cdhz25ProdConfig.memSize tape j p = some true := by
  have first := old.header
  obtain ⟨active,_,digest,_⟩ := start.phase2.shards_ok 0 first
  have pos : 0 < steps.length := by rw [draw.count]; exact active.2.1
  have bound : steps.length ≤ 32 := by
    rw [draw.count]
    exact (List.length_filter_le _ _).trans (List.length_range.le.trans
      (active.1.le.trans draw.active.cap))
  have shard : s.mem (t 0) = cell 0 := by
    rw [old.same _ (by unfold PointCheck.frame PointCheck.powerFrame; decide),draw.shard]
  have header : DigestLimbsAt s.mem (Hop3ProdRam.hdrS1Com+16*0) pre.headers[0].stage1Commit := by
    apply ObserveVk.digest_preserved _ digest
    intro j hj
    rw [old.same _ (by
        unfold PointCheck.frame PointCheck.powerFrame t Hop3ProdRam.t Hop3ProdRam.tBase
          StdRam.APP_BASE Hop3ProdRam.hdrS1Com
        omega),
      prior _ (by unfold PointCheck.needed Hop3ProdRam.hdrS1Com; omega)]
  obtain ⟨j,p,hj,ht,pp,ready,rp⟩ :=
    exec_open (f := pre.headers[0].stage1Commit) (d := d) (q := q) (sh := 0)
      rom (by decide) pos bound fuel s pc ⟨shard,old.position,header,old.stageTwo,old.quotient⟩ run
  exact ⟨j,p,hj,ht,pp,finish old shard pos bound ready,rp⟩

def Continued (prog : Array VmInstr) (pubIo : PubIoMap) (tape : VmTape)
    (fuel : Nat) (s : VmState) (m : Mem) (sys : System Goldilocks Digest64)
    (pre : BatchPreamble Goldilocks Digest64) (c g : V7Challenger) (z0 x y a : GoldilocksExt5)
    (sp : Nat) (pins : Pins.Batch) (d : Digest64) (steps : List Nat) : Prop :=
  ∃ (q : Digest64) (j : Nat) (p : VmState), j < fuel ∧ s.step < p.step ∧ p.pc = 8082 ∧
    DigestLimbsAt p.mem Hop3ProdRam.qCommit q ∧ p.mem Ram.SP = cell sp ∧
    NextRestart.Collecting tape p.mem g 5 q.toBytes.data.toList ∧
    MemAgreeOn Quotient.frame s.mem p.mem ∧
    runMicroVmFuel prog pubIo hop3Cdhz25ProdConfig.memSize tape j p = some true ∧
    let vs := Intermediate.values tape steps
    let state := Zeta.input c pins d vs q
    state = ⟨g.observeBytes ⟨q.toBytes.data.toList.toArray⟩,true⟩ ∧
    (Alpha.Exhausted state ∨
      ∃ (next : V7Challenger) (zeta : GoldilocksExt5) (k : Nat) (u : VmState),
        state.inner.sampleExt5Aux 64 = (next,some zeta) ∧
        v7BatchChallenger.sampleExt state = (zeta,⟨next,true⟩) ∧
        Zeta.Agrees c pins d vs q a zeta next ∧ k < j ∧ p.step < u.step ∧ u.pc = 8089 ∧
        Zeta.Drawn tape p.mem u.mem next zeta sp ∧
        Zeta.Finished tape m s.mem u.mem sys pre z0 x y a zeta pins d q steps ∧
        runMicroVmFuel prog pubIo hop3Cdhz25ProdConfig.memSize tape k u = some true ∧
        ∃ (l : Nat) (r : VmState), l < k ∧ u.step < r.step ∧ r.pc = 8375 ∧
          PointCheck.Finished tape m u.mem r.mem sys pre next z0 x y a zeta sp pins d q steps ∧
          runMicroVmFuel prog pubIo hop3Cdhz25ProdConfig.memSize tape l r = some true ∧
          ∃ (b : Nat) (w : VmState), b < l ∧ r.step < w.step ∧ w.pc = 8556 ∧
            Finished tape m r.mem w.mem sys pre next z0 x y a zeta sp pins d q steps ∧
            runMicroVmFuel prog pubIo hop3Cdhz25ProdConfig.memSize tape b w = some true)

private theorem after_points (rom : Checked prog) (start : First.Tables m sys vkMeta pre)
    (prior : MemAgreeOn PointCheck.needed m s.mem)
    (done : PointCheck.Continued prog pubIo tape fuel s m sys pre c g z0 x y a sp pins d steps) :
    Continued prog pubIo tape fuel s m sys pre c g z0 x y a sp pins d steps := by
  obtain ⟨q,j,p,hj,ht,pp,limbs,stack,stream,keep,rp,eq,res⟩ := done
  refine ⟨q,j,p,hj,ht,pp,limbs,stack,stream,keep,rp,eq,?_⟩
  rcases res with failed | ⟨next,zeta,k,u,sample,installed,agree,hk,hu,pu,drawn,old,ru,
    l,r,hl,hr,pr,checked,rr⟩
  · exact .inl failed
  exact .inr ⟨next,zeta,k,u,sample,installed,agree,hk,hu,pu,drawn,old,ru,
    l,r,hl,hr,pr,checked,rr,first_batch rom start (PointCheck.through_zeta prior old) old checked pr rr⟩

def AfterAlpha (prog : Array VmInstr) (pubIo : PubIoMap) (tape : VmTape)
    (fuel : Nat) (s : VmState) (m : Mem) (sys : System Goldilocks Digest64)
    (pre : BatchPreamble Goldilocks Digest64) (c g : V7Challenger) (z0 x y : GoldilocksExt5)
    (sp : Nat) (pins : Pins.Batch) (d : Digest64) : Prop :=
  ∃ (first : 0 < pre.headers.size) (steps : List Nat) (j : Nat) (p : VmState),
    j < fuel ∧ s.step < p.step ∧ p.pc = 8061 ∧
    Intermediate.Result tape s p g (StageTwo.payload y 0 d) sp 0 (Alpha.nActive pre first) steps ∧
    runMicroVmFuel prog pubIo hop3Cdhz25ProdConfig.memSize tape j p = some true ∧
    let vs := Intermediate.values tape steps
    let challenge := Alpha.input c pins d vs
    challenge = ⟨g.observeBytes ⟨(Alpha.payload y d vs).toArray⟩,true⟩ ∧
    (Alpha.Exhausted challenge ∨
      ∃ (next : V7Challenger) (a : GoldilocksExt5) (k : Nat) (u : VmState),
        challenge.inner.sampleExt5Aux 64 = (next,some a) ∧
        v7BatchChallenger.sampleExt challenge = (a,⟨next,true⟩) ∧
        k < j ∧ p.step < u.step ∧ u.pc = 8068 ∧ Alpha.Drawn tape p.mem u.mem next a sp ∧
        Alpha.Finished tape m s.mem u.mem sys pre z0 x y pins d steps ∧
        runMicroVmFuel prog pubIo hop3Cdhz25ProdConfig.memSize tape k u = some true ∧
        Continued prog pubIo tape k u m sys pre c next z0 x y a sp pins d steps)

private theorem after_alpha (rom : Checked prog) (start : First.Tables m sys vkMeta pre)
    (prior : MemAgreeOn PointCheck.needed m s.mem)
    (done : PointCheck.AfterAlpha prog pubIo tape fuel s m sys pre c g z0 x y sp pins d) :
    AfterAlpha prog pubIo tape fuel s m sys pre c g z0 x y sp pins d := by
  obtain ⟨first,steps,j,p,hj,ht,pp,inter,run,eq,res⟩ := done
  refine ⟨first,steps,j,p,hj,ht,pp,inter,run,eq,?_⟩
  rcases res with failed | ⟨next,a,k,u,sample,installed,hk,hu,pu,drawn,old,ru,tail⟩
  · exact .inl failed
  exact .inr ⟨next,a,k,u,sample,installed,hk,hu,pu,drawn,old,ru,
    after_points rom start (PointCheck.through_alpha prior old) tail⟩

/-- Preserve all earlier observations and sampler failures on the same tape. -/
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
                StageTwo.Finished tape m a.mem o.mem sys pre c g z0 x y sp pins dig ∧
                runMicroVmFuel prog pubIo hop3Cdhz25ProdConfig.memSize tape h o = some true ∧
                AfterAlpha prog pubIo tape h o m sys pre c g z0 x y sp pins dig

end BatchCom

/-- Continue the same accepting tape to the first stage-one matrix body. -/
theorem ProductionRom.batch_commits (ok : ProductionRom.checkBatchCom prog = true)
    (hi : sp+1 < 42) (start : First.Tables m sys vkMeta pre)
    (done : PointCheck.Completed prog pubIo tape fuel s m sys pre c z0 sp pins) :
    BatchCom.Completed prog pubIo tape fuel s m sys pre c z0 sp pins := by
  rcases done with failed | ⟨b,g,x,y,k,u,eq,db,dg,hk,hu,pc,draw,slots,keep,run,oneU,
      l,w,hl,hw,pw,msgs,constant,cont,n,q,hn,hq,pq,claims,rq,j,p,hj,ht,pp,old,rp,d,a,hd,ha,pa,maps,ra,
      h,o,dig,hh,ho,po,stage,ro,alpha⟩
  · exact .inl failed
  have prior := PointCheck.through_stage hi draw msgs claims old maps stage
  exact .inr ⟨b,g,x,y,k,u,eq,db,dg,hk,hu,pc,draw,slots,keep,run,oneU,
    l,w,hl,hw,pw,msgs,constant,cont,n,q,hn,hq,pq,claims,rq,j,p,hj,ht,pp,old,rp,d,a,hd,ha,pa,maps,ra,
    h,o,dig,hh,ho,po,stage,ro,BatchCom.after_alpha (BatchCom.checked ok) start prior alpha⟩

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.BatchCom.ordered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BatchCom.ordered

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.BatchCom.first_batch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BatchCom.first_batch

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.batch_commits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProductionRom.batch_commits

end Cryptix.CertiWHIR.Exec.Hop3Rom

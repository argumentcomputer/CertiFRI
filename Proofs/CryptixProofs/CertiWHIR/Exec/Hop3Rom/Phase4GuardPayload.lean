import CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase4GuardRAM

/-! # Both point checks on the same accepting continuation

The opening phase starts with a nonzero zeta and a nonzero pinning
point satisfying every trace and coset test for the first header.
Retain all earlier bounded failures. No new commitment, degree vector,
or transcript is selected between the draw and these checks.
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
open private ObserveVk.digest_preserved from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3Vk

variable {prog : Array VmInstr} {pubIo : PubIoMap} {tape : VmTape}
  {sp fuel : Nat} {d q : Digest64} {g c next : V7Challenger}
  {x y z0 a zeta : GoldilocksExt5} {pins : Pins.Batch} {steps : List Nat}
  {sys : System Goldilocks Digest64} {pre : BatchPreamble Goldilocks Digest64}
  {vkMeta : V7VkDigestMeta} {m v u z w : Mem} {s : VmState}

namespace PointCheck

private theorem high {addr : Nat} (h : Hop3ProdRam.circMeta ≤ addr) : frame addr := by
  unfold Hop3ProdRam.circMeta at h
  unfold frame powerFrame t Hop3ProdRam.t Hop3ProdRam.tBase StdRam.APP_BASE
  omega

/-- The active-position counter has returned to the checked count and
the challenger is still positioned for the opening proof. -/
structure Finished (tape : VmTape) (m v z : Mem) (sys : System Goldilocks Digest64)
    (pre : BatchPreamble Goldilocks Digest64) (next : V7Challenger) (z0 x y a zeta : GoldilocksExt5)
    (sp : Nat) (pins : Pins.Batch) (d q : Digest64) (steps : List Nat) : Prop where
  header : 0 < pre.headers.size
  valid : Valid pre.headers[0].logDegrees sys.fri.logBlowup zeta z0
  accepted : Accepted pre.headers[0] sys.fri.logBlowup zeta z0
  stack : z Ram.SP = cell sp
  state : NextRestart.AfterDraw tape z next 5
  counter : z (t 3) = cell steps.length
  position : z (t 1) = cell steps.length
  base : z (t 2) = cell 0
  same : MemAgreeOn frame v z
  intermediates : Intermediate.Stored tape z 0 steps
  stageTwo : DigestLimbsAt z Hop3ProdRam.s2Commit d
  quotient : DigestLimbsAt z Hop3ProdRam.qCommit q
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
    (drawn : Zeta.Drawn tape w v next zeta sp)
    (old : Zeta.Finished tape m u v sys pre z0 x y a zeta pins d q steps)
    (stack : z Ram.SP = cell sp) (count : z (t 3) = cell (pre.headers[0]'old.header).logDegrees.size)
    (valid : Valid (pre.headers[0]'old.header).logDegrees sys.fri.logBlowup zeta z0)
    (same : MemAgreeOn frame v z) :
    Finished tape m v z sys pre next z0 x y a zeta sp pins d q steps := by
  have upper (addr : Nat) (h : Hop3ProdRam.circMeta ≤ addr) := same addr (high h)
  have low (addr : Nat) (h : StdRam.APP_BASE ≤ addr) (small : addr < t 3) : z addr = v addr :=
    same addr ⟨.inr (.inr h),by omega⟩
  refine ⟨old.header,valid,accepted (old.logCount.symm.trans old.count) valid,stack,
    NextRestart.keep_draw drawn.state ?_,by rw [count,old.logCount],
    (low _ (by decide) (by decide)).trans old.position,(low _ (by decide) (by decide)).trans old.base,
    same,old.intermediates.keep ?_,ObserveVk.digest_preserved ?_ old.stageTwo,
    ObserveVk.digest_preserved ?_ old.quotient,?_,?_,?_,?_,
    ⟨(low _ (by decide) (by decide)).trans old.challenges.1,
      (low _ (by decide) (by decide)).trans old.challenges.2.1,
      (low _ (by decide) (by decide)).trans old.challenges.2.2⟩,
    (low _ (by decide) (by decide)).trans old.alpha,(low _ (by decide) (by decide)).trans old.point,
    Pins.keep_stored ?_ old.stored,?_⟩
  · intro addr ha hb
    apply same
    unfold frame powerFrame t Hop3ProdRam.t Hop3ProdRam.tBase
    omega
  · intro addr h; exact upper addr (Nat.le_trans (by decide) h)
  · intro j hj
    exact low _ (Nat.le_trans (by decide) (Nat.le_add_right _ _))
      (by unfold t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.s2Commit; omega)
  · intro j hj
    exact low _ (Nat.le_trans (by decide) (Nat.le_add_right _ _))
      (by unfold t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.qCommit; omega)
  · intro j k h
    exact ⟨(upper _ (Nat.le_trans (by decide) (Nat.le_add_right _ _))).trans (old.paired j k h).1,
      (upper _ (Nat.le_trans (by decide) (Nat.le_add_right _ _))).trans (old.paired j k h).2⟩
  · intro k hk off
    exact (upper _ (Nat.le_trans (by decide) (Nat.le_add_right _ _))).trans (old.inactive k hk off)
  · intro j hj h
    rw [upper _ (Nat.le_trans (by decide) (Nat.le_add_right _ _))]
    exact old.claims j hj h
  · rw [low _ (by decide) (by decide)]
    exact old.sum
  · intro addr h; exact upper addr (Nat.le_trans (by decide) h)
  · unfold handle
    rw [same _ (by unfold frame powerFrame; decide)]
    exact old.handles

theorem first_points (rom : Checked prog) (lo : 10 ≤ sp) (hi : sp+1 < 42)
    (start : First.Tables m sys vkMeta pre) (one : m Ram.CONST_ONE = GoldilocksExt5.one)
    (inv : m Hop3ProdRam.constInv7 = GoldilocksExt5.embed inv7Gl)
    (prior : MemAgreeOn needed m u)
    (drawn : Zeta.Drawn tape w s.mem next zeta sp)
    (old : Zeta.Finished tape m u s.mem sys pre z0 x y a zeta pins d q steps)
    (pc : s.pc = 8089)
    (run : runMicroVmFuel prog pubIo hop3Cdhz25ProdConfig.memSize tape fuel s = some true) :
    ∃ (j : Nat) (p : VmState), j < fuel ∧ s.step < p.step ∧ p.pc = 8375 ∧
      Finished tape m s.mem p.mem sys pre next z0 x y a zeta sp pins d q steps ∧
      runMicroVmFuel prog pubIo hop3Cdhz25ProdConfig.memSize tape j p = some true := by
  have same := through_zeta prior old
  have data := inputs start one old same
  obtain ⟨j,p,hj,ht,pp,⟨stack,count,valid,app⟩,rp⟩ :=
    exec_all (base := 0) (lb := sys.fri.logBlowup) (logs := (pre.headers[0]'old.header).logDegrees)
      (zeta := zeta) (z0 := z0) rom lo hi fuel s pc
      ⟨drawn.stack,data,(same _ (by unfold needed; decide)).trans inv⟩ run
  exact ⟨j,p,hj,ht,pp,finish drawn old stack count valid app,rp⟩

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
          Finished tape m u.mem r.mem sys pre next z0 x y a zeta sp pins d q steps ∧
          runMicroVmFuel prog pubIo hop3Cdhz25ProdConfig.memSize tape l r = some true)

private theorem after_zeta (rom : Checked prog) (lo : 10 ≤ sp) (hi : sp+1 < 42)
    (start : First.Tables m sys vkMeta pre) (one : m Ram.CONST_ONE = GoldilocksExt5.one)
    (inv : m Hop3ProdRam.constInv7 = GoldilocksExt5.embed inv7Gl)
    (prior : MemAgreeOn needed m s.mem)
    (done : Zeta.Continued prog pubIo tape fuel s m sys pre c g z0 x y a sp pins d steps) :
    Continued prog pubIo tape fuel s m sys pre c g z0 x y a sp pins d steps := by
  obtain ⟨q,j,p,hj,ht,pp,limbs,stack,stream,keep,rp,eq,res⟩ := done
  refine ⟨q,j,p,hj,ht,pp,limbs,stack,stream,keep,rp,eq,?_⟩
  rcases res with failed | ⟨next,zeta,k,u,sample,installed,agree,hk,hu,pu,drawn,old,ru⟩
  · exact .inl failed
  exact .inr ⟨next,zeta,k,u,sample,installed,agree,hk,hu,pu,drawn,old,ru,
    first_points rom lo hi start one inv prior drawn old pu ru⟩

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
private theorem after_alpha (rom : Checked prog) (lo : 10 ≤ sp) (hi : sp+1 < 42)
    (start : First.Tables m sys vkMeta pre) (one : m Ram.CONST_ONE = GoldilocksExt5.one)
    (inv : m Hop3ProdRam.constInv7 = GoldilocksExt5.embed inv7Gl)
    (prior : MemAgreeOn needed m s.mem)
    (done : Zeta.AfterAlpha prog pubIo tape fuel s m sys pre c g z0 x y sp pins d) :
    AfterAlpha prog pubIo tape fuel s m sys pre c g z0 x y sp pins d := by
  obtain ⟨first,steps,j,p,hj,ht,pp,inter,run,eq,res⟩ := done
  refine ⟨first,steps,j,p,hj,ht,pp,inter,run,eq,?_⟩
  rcases res with failed | ⟨next,a,k,u,sample,installed,hk,hu,pu,drawn,old,ru,tail⟩
  · exact .inl failed
  exact .inr ⟨next,a,k,u,sample,installed,hk,hu,pu,drawn,old,ru,
    after_zeta rom lo hi start one inv (through_alpha prior old) tail⟩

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

end PointCheck

/-- The same accepting execution satisfies both installed point checks
for the first header when all the bounded samples succeed. -/
theorem ProductionRom.point_checks (ok : ProductionRom.checkPoints prog = true)
    (lo : 10 ≤ sp) (hi : sp+1 < 42)
    (start : First.Tables m sys vkMeta pre) (one : m Ram.CONST_ONE = GoldilocksExt5.one)
    (inv : m Hop3ProdRam.constInv7 = GoldilocksExt5.embed inv7Gl)
    (done : Zeta.Completed prog pubIo tape fuel s m sys pre c z0 sp pins) :
    PointCheck.Completed prog pubIo tape fuel s m sys pre c z0 sp pins := by
  rcases done with failed | ⟨b,g,x,y,k,u,eq,db,dg,hk,hu,pc,draw,slots,keep,run,oneU,
      l,w,hl,hw,pw,msgs,constant,cont,n,q,hn,hq,pq,claims,rq,j,p,hj,ht,pp,old,rp,d,a,hd,ha,pa,maps,ra,
      h,o,dig,hh,ho,po,stage,ro,alpha⟩
  · exact .inl failed
  have prior := PointCheck.through_stage hi draw msgs claims old maps stage
  exact .inr ⟨b,g,x,y,k,u,eq,db,dg,hk,hu,pc,draw,slots,keep,run,oneU,
    l,w,hl,hw,pw,msgs,constant,cont,n,q,hn,hq,pq,claims,rq,j,p,hj,ht,pp,old,rp,d,a,hd,ha,pa,maps,ra,
    h,o,dig,hh,ho,po,stage,ro,PointCheck.after_alpha (PointCheck.checked ok) lo hi start one inv prior alpha⟩

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.PointCheck.first_points' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PointCheck.first_points

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.point_checks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProductionRom.point_checks

end Cryptix.CertiWHIR.Exec.Hop3Rom

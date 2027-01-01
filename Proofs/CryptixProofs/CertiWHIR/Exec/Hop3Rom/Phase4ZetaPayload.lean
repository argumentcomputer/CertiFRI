import CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase4Zeta

/-! # Both main challenges on the installed first shard

The quotient commitment comes from the next sixteen range-checked
witness limbs on the same run. The successful path retains the exact
challenge pair and post-draw state, both commitments, the active maps
and the intermediate cells. The branch where the installed zeta sampler
exhausts its bound is retained separately.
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
open private ObserveVk.digest_preserved from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3Vk

variable {prog : Array VmInstr} {pubIo : PubIoMap} {tape : VmTape}
  {sp fuel : Nat} {d q : Digest64} {g c next : V7Challenger}
  {x y z0 a zeta : GoldilocksExt5} {pins : Pins.Batch} {steps : List Nat}
  {sys : System Goldilocks Digest64} {pre : BatchPreamble Goldilocks Digest64}
  {m v u z w : Mem} {s : VmState}

namespace Zeta

def kept (addr : Nat) := Quotient.frame addr ∧ addr ≠ Hop3ProdRam.zeta

private theorem high {addr : Nat} (h : Hop3ProdRam.zeta < addr) : kept addr := by
  unfold Hop3ProdRam.zeta at h
  unfold kept Quotient.frame VkSaved StdRam.APP_BASE Hop3ProdRam.qCommit Hop3ProdRam.zeta
  omega

structure Finished (tape : VmTape) (m u z : Mem) (sys : System Goldilocks Digest64)
    (pre : BatchPreamble Goldilocks Digest64) (z0 x y a zeta : GoldilocksExt5) (pins : Pins.Batch)
    (d q : Digest64) (steps : List Nat) : Prop where
  header : 0 < pre.headers.size
  pinned : 0 < pins.size
  count : steps.length = Alpha.nActive pre header
  logCount : steps.length = pre.headers[0].logDegrees.size
  pinCount : steps.length = pins[0].size
  intermediates : Intermediate.Stored tape z 0 steps
  stageTwo : DigestLimbsAt z Hop3ProdRam.s2Commit d
  quotient : DigestLimbsAt z Hop3ProdRam.qCommit q
  shard : z (t 0) = cell 0
  base : z (t 2) = cell 0
  position : z (t 1) = cell steps.length
  counter : z (t 3) = cell steps.length
  paired : ∀ j k, (Alpha.ids pre.headers[0].active)[j]? = some k →
    z (Hop3ProdRam.shardActCi+j) = cell k ∧ z (Hop3ProdRam.ciActPos+k) = cell j
  inactive : ∀ k, k < pre.headers[0].active.size → pre.headers[0].active.getD k false = false →
    z (Hop3ProdRam.ciActPos+k) = cell ActiveMap.absent
  same : MemAgreeOn kept u z
  active : ShardStart.Active z sys pre
  claims : ClaimAcc.Results z pre.headers x y pre.headers.size
  sum : messagesAccumulator x y (MessageAcc.rows pre.messages) = (true,z Hop3ProdRam.totalLogup)
  challenges : z Hop3ProdRam.beta = x ∧ z Hop3ProdRam.gamma = y ∧ z Hop3ProdRam.z0 = z0
  alpha : z Hop3ProdRam.alpha = a
  point : z Hop3ProdRam.zeta = zeta
  slots : LookupLimbs.Slots z x y
  stored : Pins.Stored z pins
  handles : handle z ≤ handle m+174200

private theorem finish (alpha : Alpha.Drawn tape w u g a sp)
    (old : Alpha.Finished tape m v u sys pre z0 x y pins d steps)
    {mid : Mem} (limbs : DigestLimbsAt mid Hop3ProdRam.qCommit q)
    (cost : handle mid ≤ handle u + 3536) (keep : MemAgreeOn Quotient.frame u mid)
    (drawn : Drawn tape mid z next zeta sp) :
    Finished tape m u z sys pre z0 x y a zeta pins d q steps := by
  have same : MemAgreeOn kept u z := by
    intro addr h
    exact (drawn.same _ ⟨h.1.1,h.2⟩).trans (keep _ h.1)
  have pass (addr : Nat) (hi : Hop3ProdRam.zeta < addr) := same addr (high hi)
  refine ⟨old.header,old.pinned,old.count,old.logCount,old.pinCount,old.intermediates.keep ?_,
    ObserveVk.digest_preserved ?_ old.digest,ObserveVk.digest_preserved ?_ limbs,
    (pass _ (by decide)).trans old.shard,(pass _ (by decide)).trans old.base,
    (pass _ (by decide)).trans old.position,(pass _ (by decide)).trans old.counter,
    ?_,?_,same,⟨(same _ (by unfold kept Quotient.frame; decide)).trans old.active.count,
      old.active.positive,old.active.cap,old.active.valid,?_⟩,?_,(by rw [pass _ (by decide)]; exact old.sum),
    ⟨(same _ (by unfold kept Quotient.frame; decide)).trans old.challenges.1,
      (same _ (by unfold kept Quotient.frame; decide)).trans old.challenges.2.1,
      (same _ (by unfold kept Quotient.frame; decide)).trans old.challenges.2.2⟩,
    (same _ (by unfold kept Quotient.frame; decide)).trans alpha.alpha,drawn.point,
    ⟨?_,?_⟩,Pins.keep_stored ?_ old.stored,?_⟩
  · intro addr h
    exact pass _ (Nat.lt_of_lt_of_le (by decide) h)
  · intro j hj
    apply same
    unfold kept Quotient.frame VkSaved StdRam.APP_BASE Hop3ProdRam.qCommit
      Hop3ProdRam.s2Commit Hop3ProdRam.zeta
    omega
  · intro j hj
    apply drawn.same
    unfold frame VkSaved StdRam.APP_BASE Hop3ProdRam.qCommit Hop3ProdRam.zeta
    omega
  · intro j k h
    exact ⟨(pass _ (Nat.lt_of_lt_of_le (by decide) (Nat.le_add_right _ _))).trans
        (old.paired j k h).1,
      (pass _ (Nat.lt_of_lt_of_le (by decide) (Nat.le_add_right _ _))).trans (old.paired j k h).2⟩
  · intro k hk off
    exact (pass _ (Nat.lt_of_lt_of_le (by decide) (Nat.le_add_right _ _))).trans
      (old.inactive k hk off)
  · intro j hj k hk
    rw [pass _ (by unfold Hop3ProdRam.zeta Hop3ProdRam.hdrActive; omega)]
    exact old.active.flags j hj k hk
  · intro j hj h
    rw [pass _ (Nat.lt_of_lt_of_le (by decide) (Nat.le_add_right _ _))]
    exact old.claims j hj h
  · intro j
    rw [pass _ (Nat.lt_of_lt_of_le (by decide) (Nat.le_add_right _ _))]
    exact old.slots.beta j
  · intro j
    rw [pass _ (Nat.lt_of_lt_of_le (by decide) (Nat.le_add_right _ _))]
    exact old.slots.gamma j
  · intro addr h
    exact pass _ (Nat.lt_of_lt_of_le (by decide) h)
  · have prev := old.handles
    have last := drawn.handles
    omega

/-- The challenge state is fixed by the second message at the alpha site,
followed by the observed digest from this quotient read. -/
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
    let state := input c pins d vs q
    state = ⟨g.observeBytes ⟨q.toBytes.data.toList.toArray⟩,true⟩ ∧
    (Alpha.Exhausted state ∨
      ∃ (next : V7Challenger) (zeta : GoldilocksExt5) (k : Nat) (u : VmState),
        state.inner.sampleExt5Aux 64 = (next,some zeta) ∧
        v7BatchChallenger.sampleExt state = (zeta,⟨next,true⟩) ∧
        Agrees c pins d vs q a zeta next ∧ k < j ∧ p.step < u.step ∧ u.pc = 8089 ∧
        Drawn tape p.mem u.mem next zeta sp ∧
        Finished tape m s.mem u.mem sys pre z0 x y a zeta pins d q steps ∧
        runMicroVmFuel prog pubIo hop3Cdhz25ProdConfig.memSize tape k u = some true)

theorem first_zeta (rom : Quotient.Checked prog) (lo : 10 ≤ sp) (hi : sp+9 < 42)
    (room : 8*(handle m+174200)+8 < Goldilocks.order)
    (alpha : Alpha.Drawn tape w s.mem g a sp)
    (installed : v7BatchChallenger.sampleExt (Alpha.input c pins d (Intermediate.values tape steps)) =
      (a,⟨g,true⟩))
    (old : Alpha.Finished tape m v s.mem sys pre z0 x y pins d steps)
    (pc : s.pc = 8068)
    (run : runMicroVmFuel prog pubIo hop3Cdhz25ProdConfig.memSize tape fuel s = some true) :
    Continued prog pubIo tape fuel s m sys pre c g z0 x y a sp pins d steps := by
  have prev := old.handles
  obtain ⟨j,p,hj,ht,pp,⟨q,limbs,stack,cost,stream,keep⟩,rp⟩ :=
    Quotient.exec_commit (g := g) rom lo (by omega) fuel s pc ⟨alpha.stack,alpha.state,by omega⟩ run
  have budget : 8*(handle p.mem+16640)+8 < Goldilocks.order := by
    have limit : handle p.mem+16640 ≤ handle m+174200 := by omega
    exact Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_left 8 limit) 8) room
  refine ⟨q,j,p,hj,ht,pp,limbs,stack,stream,keep,rp,observed q installed,?_⟩
  rcases draw rom lo hi pp stack stream installed budget rp with
    failed | ⟨next,zeta,k,u,sample,eq,matchProof,hk,hu,pu,drawn,ru⟩
  · exact .inl failed
  exact .inr ⟨next,zeta,k,u,sample,eq,matchProof,hk,hu,pu,drawn,
    finish alpha old limbs cost keep drawn,ru⟩

/-- The sampled extension and the witness read steps belong to this
continuation of the shard. Both alternatives use exactly the verifier
input obtained from the commitment and the ordered accumulator list. -/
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

private theorem after_alpha (rom : Quotient.Checked prog) (lo : 10 ≤ sp) (hi : sp+9 < 42)
    (room : 8*(handle m+174200)+8 < Goldilocks.order)
    (done : Alpha.Continued prog pubIo tape fuel s m sys pre c g z0 x y sp pins d) :
    AfterAlpha prog pubIo tape fuel s m sys pre c g z0 x y sp pins d := by
  obtain ⟨first,steps,j,p,hj,ht,pp,inter,run,eq,res⟩ := done
  refine ⟨first,steps,j,p,hj,ht,pp,inter,run,eq,?_⟩
  rcases res with failed | ⟨next,a,k,u,sample,installed,hk,hu,pu,drawn,old,ru⟩
  · exact .inl failed
  exact .inr ⟨next,a,k,u,sample,installed,hk,hu,pu,drawn,old,ru,
    first_zeta rom lo hi room drawn installed old pu ru⟩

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

end Zeta

/-- On the same accepting tape, preserve the outcomes of the earlier
draws and compute the quotient observation and zeta outcome. -/
theorem ProductionRom.zeta_payload (ok : ProductionRom.checkZeta prog = true)
    (lo : 10 ≤ sp) (hi : sp+9 < 42)
    (room : 8*(handle m+174200)+8 < Goldilocks.order)
    (done : Alpha.Completed prog pubIo tape fuel s m sys pre c z0 sp pins) :
    Zeta.Completed prog pubIo tape fuel s m sys pre c z0 sp pins := by
  rcases done with failed | ⟨b,g,x,y,k,u,eq,db,dg,hk,hu,pc,draw,slots,keep,run,one,
      l,w,hl,hw,pw,msgs,constant,cont,n,q,hn,hq,pq,claims,rq,j,p,hj,ht,pp,old,rp,d,a,hd,ha,pa,maps,ra,
      h,o,dig,hh,ho,po,stage,ro,alpha⟩
  · exact .inl failed
  exact .inr ⟨b,g,x,y,k,u,eq,db,dg,hk,hu,pc,draw,slots,keep,run,one,
    l,w,hl,hw,pw,msgs,constant,cont,n,q,hn,hq,pq,claims,rq,j,p,hj,ht,pp,old,rp,d,a,hd,ha,pa,maps,ra,
    h,o,dig,hh,ho,po,stage,ro,Zeta.after_alpha (Quotient.checked ok) lo hi room alpha⟩

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.Zeta.first_zeta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Zeta.first_zeta

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.zeta_payload' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProductionRom.zeta_payload

end Cryptix.CertiWHIR.Exec.Hop3Rom

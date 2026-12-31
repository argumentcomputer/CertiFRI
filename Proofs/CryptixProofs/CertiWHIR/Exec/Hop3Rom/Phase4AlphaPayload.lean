import CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase4Alpha

/-! # The first shard's intermediate cells and alpha

Use the count established by the active-map loop, then tie the exact
witness-read steps to the verifier's second message. The circuit counter
is now an active position. Both maps themselves survive, as do the
challenge slots, the pins and the two kinds of lookup sum.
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
open private ActiveMap.pin_count from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase4ActivePayload
open private ObserveVk.digest_preserved from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3Vk

variable {prog : Array VmInstr} {pubIo : PubIoMap} {tape : VmTape}
  {sp fuel : Nat} {d : Digest64} {g c next : V7Challenger}
  {x y z0 a : GoldilocksExt5} {pins : Pins.Batch} {steps : List Nat}
  {sys : System Goldilocks Digest64} {pre : BatchPreamble Goldilocks Digest64}
  {m v u z : Mem} {s p : VmState}

namespace Alpha

/-- Frame of the loop and sampler together. The position counter replaces
the old circuit counter at `t 3`. -/
def kept (addr : Nat) := Intermediate.frame 0 addr ∧ addr ≠ Hop3ProdRam.alpha

private theorem table {addr : Nat} (lo : Hop3ProdRam.hdrActive ≤ addr)
    (hi : addr < Hop3ProdRam.shardInterm) : kept addr := by
  unfold Hop3ProdRam.hdrActive at lo
  unfold kept Intermediate.frame VkSaved StdRam.APP_BASE t Hop3ProdRam.t Hop3ProdRam.tBase
    Hop3ProdRam.alpha
  omega

private theorem keep_offsets {base cursor : Nat} {batch : List Pins.Shard}
    (same : MemAgreeOn kept v z) (cap : base+batch.length*32 ≤ 256)
    (bound : ∀ r ∈ batch, r.size ≤ 32)
    (stored : Pins.Offsets v base cursor batch) : Pins.Offsets z base cursor batch := by
  have rows {xs : List Pins.Row} {idx cur : Nat} (size : idx+xs.length ≤ 256)
      (data : Pins.RowOffsets v idx cur xs) : Pins.RowOffsets z idx cur xs := by
    induction xs generalizing idx cur with
    | nil => trivial
    | cons row rs ih =>
      rw [List.length_cons] at size
      obtain ⟨head,tail⟩ := data
      refine ⟨?_,ih (by omega) tail⟩
      rw [same _ (table
        (by unfold Hop3ProdRam.hdrActive Hop3ProdRam.pinnedOff; omega)
        (by unfold Hop3ProdRam.shardInterm Hop3ProdRam.pinnedOff; omega)),head]
  induction batch generalizing base cursor with
  | nil => trivial
  | cons r rs ih =>
    rw [List.length_cons] at cap
    obtain ⟨head,tail⟩ := stored
    have size := bound r (List.mem_cons_self ..)
    refine ⟨rows ?_ head,ih ?_ (fun row h => bound row (List.mem_cons_of_mem _ h)) tail⟩
    · rw [Array.length_toList]; omega
    · unfold Hop3ProdRam.maxCirc; omega

private theorem keep_pins (same : MemAgreeOn kept v z) (cap : pre.headers.size ≤ 8)
    (data : ShardStart.Active v sys pre) (valid : pinsOk sys pre pins = true)
    (stored : Pins.Stored v pins) : Pins.Stored z pins := by
  have len : pins.size = pre.headers.size := by
    simp only [pinsOk,Bool.and_eq_true,beq_iff_eq] at valid
    exact valid.1
  refine ⟨stored.cap,?_,keep_offsets same ?_ ?_ stored.offsets⟩
  · intro i hi
    have limit : i < 2048 := hi.trans_le stored.cap
    rw [same _ (table
      (by unfold Hop3ProdRam.hdrActive Hop3ProdRam.pinnedVals; omega)
      (by unfold Hop3ProdRam.shardInterm Hop3ProdRam.pinnedVals; omega)),stored.cells i hi]
  · rw [Array.length_toList,len]; omega
  · intro row h
    obtain ⟨i,hi,rfl⟩ := Array.mem_iff_getElem.mp (show row ∈ pins from by simpa using h)
    have hp := hi.trans_eq len
    rw [ActiveMap.pin_count valid i hp hi]
    unfold Cryptix.CertiFRI.Stark.activeIndices
    exact (List.length_filter_le _ _).trans (List.length_range.le.trans
      ((data.valid i hp).1.le.trans data.cap))

abbrev ids (bits : Array Bool) := Cryptix.CertiFRI.Stark.activeIndices bits

private theorem ids_le (bits : Array Bool) : (ids bits).length ≤ bits.size :=
  (List.length_filter_le _ _).trans_eq List.length_range

def nActive (pre : BatchPreamble Goldilocks Digest64) (first : 0 < pre.headers.size) :=
  (ids pre.headers[0].active).length

structure Finished (tape : VmTape) (m u z : Mem) (sys : System Goldilocks Digest64)
    (pre : BatchPreamble Goldilocks Digest64) (z0 x y : GoldilocksExt5) (pins : Pins.Batch)
    (d : Digest64) (steps : List Nat) : Prop where
  header : 0 < pre.headers.size
  pinned : 0 < pins.size
  count : steps.length = nActive pre header
  logCount : steps.length = pre.headers[0].logDegrees.size
  pinCount : steps.length = pins[0].size
  intermediates : Intermediate.Stored tape z 0 steps
  digest : DigestLimbsAt z Hop3ProdRam.s2Commit d
  shard : z (t 0) = cell 0
  base : z (t 2) = cell 0
  position : z (t 1) = cell steps.length
  counter : z (t 3) = cell steps.length
  paired : ∀ j k, (ids pre.headers[0].active)[j]? = some k →
    z (Hop3ProdRam.shardActCi+j) = cell k ∧ z (Hop3ProdRam.ciActPos+k) = cell j
  inactive : ∀ k, k < pre.headers[0].active.size → pre.headers[0].active.getD k false = false →
    z (Hop3ProdRam.ciActPos+k) = cell ActiveMap.absent
  same : MemAgreeOn kept u z
  active : ShardStart.Active z sys pre
  claims : ClaimAcc.Results z pre.headers x y pre.headers.size
  sum : messagesAccumulator x y (MessageAcc.rows pre.messages) = (true,z Hop3ProdRam.totalLogup)
  challenges : z Hop3ProdRam.beta = x ∧ z Hop3ProdRam.gamma = y ∧ z Hop3ProdRam.z0 = z0
  slots : LookupLimbs.Slots z x y
  stored : Pins.Stored z pins
  handles : handle z ≤ handle m+154024

private theorem finish {vkMeta : V7VkDigestMeta}
    (start : First.Tables m sys vkMeta pre) (valid : pinsOk sys pre pins = true)
    (old : StageTwo.Finished tape m v s.mem sys pre c g z0 x y sp pins d)
    (inter : Intermediate.Result tape s p g (StageTwo.payload y 0 d) sp 0
      (nActive pre old.header) steps)
    (drawn : Drawn tape p.mem z next a sp) :
    Finished tape m s.mem z sys pre z0 x y pins d steps := by
  have same : MemAgreeOn kept s.mem z := by
    intro addr h
    exact (drawn.same _ ⟨h.1.1,h.2⟩).trans (inter.same _ h.1)
  have cap := start.phase2.shards_le
  have first := old.header
  have size : pre.headers[0].active.size ≤ 32 :=
    (old.active.valid 0 first).1.le.trans old.active.cap
  have count : nActive pre first ≤ 32 := (ids_le _).trans size
  have len : steps.length = nActive pre first := inter.length
  refine ⟨first,old.pinned,len,len.trans (start.phase2.shards_ok 0 first).2.1.1.symm,
    len.trans (ActiveMap.pin_count valid 0 first old.pinned).symm,
    inter.stored.keep ?_,ObserveVk.digest_preserved ?_ old.digest,
    (same _ (by unfold kept Intermediate.frame; decide)).trans old.shard,
    (same _ (by unfold kept Intermediate.frame; decide)).trans old.base,?_,?_,?_,?_,same,
    ⟨(same _ (by unfold kept Intermediate.frame; decide)).trans old.active.count,
      old.active.positive,old.active.cap,old.active.valid,?_⟩,?_,?_,
    ⟨(same _ (by unfold kept Intermediate.frame; decide)).trans old.challenges.1,
      (same _ (by unfold kept Intermediate.frame; decide)).trans old.challenges.2.1,
      (same _ (by unfold kept Intermediate.frame; decide)).trans old.challenges.2.2⟩,
    ⟨?_,?_⟩,keep_pins same cap old.active valid old.stored,?_⟩
  · intro addr h
    unfold Hop3ProdRam.shardInterm at h
    exact drawn.same _ ⟨.inr (by unfold StdRam.APP_BASE; omega),by unfold Hop3ProdRam.alpha; omega⟩
  · intro j hj
    apply same
    unfold kept Intermediate.frame VkSaved StdRam.APP_BASE t Hop3ProdRam.t Hop3ProdRam.tBase
      Hop3ProdRam.alpha Hop3ProdRam.s2Commit Hop3ProdRam.shardInterm
    omega
  · rw [same _ (by unfold kept Intermediate.frame; decide),len]
    exact old.maps.position
  · rw [drawn.same _ (by unfold frame; decide),len]
    exact inter.counter
  · intro j k h
    obtain ⟨hj,eq⟩ := List.getElem?_eq_some_iff.mp h
    have member : k ∈ ids pre.headers[0].active := eq ▸ List.getElem_mem hj
    have hk := (List.mem_range.mp (List.mem_filter.mp member).1).trans_le size
    have small := hj.trans_le ((ids_le _).trans size)
    refine ⟨?_,?_⟩
    · rw [same _ (table (by unfold Hop3ProdRam.hdrActive Hop3ProdRam.shardActCi; omega)
        (by unfold Hop3ProdRam.shardActCi Hop3ProdRam.shardInterm; omega))]
      exact (old.maps.paired j k h).1
    · rw [same _ (table (by unfold Hop3ProdRam.hdrActive Hop3ProdRam.ciActPos; omega)
        (by unfold Hop3ProdRam.ciActPos Hop3ProdRam.shardInterm; omega))]
      exact (old.maps.paired j k h).2
  · intro k hk off
    have small := hk.trans_le size
    rw [same _ (table (by unfold Hop3ProdRam.hdrActive Hop3ProdRam.ciActPos; omega)
      (by unfold Hop3ProdRam.ciActPos Hop3ProdRam.shardInterm; omega))]
    exact old.maps.inactive k hk off
  · intro j hj k hk
    have small := hk.trans_le old.active.cap
    unfold Hop3ProdRam.maxCirc at small
    rw [same _ (table (by omega)
      (by unfold Hop3ProdRam.hdrActive Hop3ProdRam.maxCirc Hop3ProdRam.shardInterm; omega))]
    exact old.active.flags j hj k hk
  · intro j hj h
    rw [same _ (table
      (by unfold Hop3ProdRam.hdrActive Hop3ProdRam.hdrShardAcc; omega)
      (by unfold Hop3ProdRam.shardInterm Hop3ProdRam.hdrShardAcc; omega))]
    exact old.claims j hj h
  · rw [same _ (by unfold kept Intermediate.frame; decide)]
    exact old.sum
  · intro j
    apply Eq.trans _ (old.slots.beta j)
    apply same
    unfold kept Intermediate.frame VkSaved StdRam.APP_BASE t Hop3ProdRam.t Hop3ProdRam.tBase
      Hop3ProdRam.alpha Hop3ProdRam.betaC Hop3ProdRam.shardInterm
    omega
  · intro j
    apply Eq.trans _ (old.slots.gamma j)
    apply same
    unfold kept Intermediate.frame VkSaved StdRam.APP_BASE t Hop3ProdRam.t Hop3ProdRam.tBase
      Hop3ProdRam.alpha Hop3ProdRam.gammaC Hop3ProdRam.shardInterm
    omega
  · have h1 := old.handles
    have h2 := inter.handles
    have h3 := drawn.handles
    omega

/-- The sampled extension and the witness read steps belong to this
continuation of the shard. Both alternatives use exactly the verifier
input obtained from the commitment and the ordered accumulator list. -/
def Continued (prog : Array VmInstr) (pubIo : PubIoMap) (tape : VmTape)
    (fuel : Nat) (s : VmState) (m : Mem) (sys : System Goldilocks Digest64)
    (pre : BatchPreamble Goldilocks Digest64) (c g : V7Challenger) (z0 x y : GoldilocksExt5)
    (sp : Nat) (pins : Pins.Batch) (d : Digest64) : Prop :=
  ∃ (first : 0 < pre.headers.size) (steps : List Nat) (j : Nat) (p : VmState),
    j < fuel ∧ s.step < p.step ∧ p.pc = 8061 ∧
    Intermediate.Result tape s p g (StageTwo.payload y 0 d) sp 0 (nActive pre first) steps ∧
    runMicroVmFuel prog pubIo hop3Cdhz25ProdConfig.memSize tape j p = some true ∧
    let vs := Intermediate.values tape steps
    let challenge := input c pins d vs
    challenge = ⟨g.observeBytes ⟨(payload y d vs).toArray⟩,true⟩ ∧
    (Exhausted challenge ∨
      ∃ (next : V7Challenger) (a : GoldilocksExt5) (k : Nat) (u : VmState),
        challenge.inner.sampleExt5Aux 64 = (next,some a) ∧
        v7BatchChallenger.sampleExt challenge = (a,⟨next,true⟩) ∧
        k < j ∧ p.step < u.step ∧ u.pc = 8068 ∧ Drawn tape p.mem u.mem next a sp ∧
        Finished tape m s.mem u.mem sys pre z0 x y pins d steps ∧
        runMicroVmFuel prog pubIo hop3Cdhz25ProdConfig.memSize tape k u = some true)

private theorem alpha_room {b x y n : Nat}
    (room : 8*(b+154024)+8 < Goldilocks.order)
    (spent : x ≤ b+104104) (used : y ≤ x+1040*(n-0)) (bound : n ≤ 32) :
    8*(y+16640)+8 < Goldilocks.order := by
  have limit : y+16640 ≤ b+154024 := by omega
  exact Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_left 8 limit) 8) room

theorem first_alpha {vkMeta : V7VkDigestMeta} (rom : Intermediate.Checked prog)
    (lo : 10 ≤ sp) (hi : sp+9 < 42) (room : 8*(handle m+154024)+8 < Goldilocks.order)
    (start : First.Tables m sys vkMeta pre) (valid : pinsOk sys pre pins = true)
    (old : StageTwo.Finished tape m v s.mem sys pre c g z0 x y sp pins d)
    (pc : s.pc = 8015)
    (run : runMicroVmFuel prog pubIo hop3Cdhz25ProdConfig.memSize tape fuel s = some true) :
    Continued prog pubIo tape fuel s m sys pre c g z0 x y sp pins d := by
  have first := old.header
  have bound : nActive pre first ≤ 32 := (ids_le _).trans
    ((old.active.valid 0 first).1.le.trans old.active.cap)
  have spent := old.handles
  obtain ⟨j,p,hj,ht,pp,⟨steps,inter⟩,rp⟩ :=
    Intermediate.exec_all (g := g) (seen := StageTwo.payload y 0 d) rom lo (by omega) bound
      (by rw [StageTwo.payload_length]; omega) fuel s pc
      ⟨old.stack,old.maps.position,old.stream,by omega⟩ run
  have eq := observed old.exactState (Intermediate.values tape steps)
  have used := inter.handles
  have budget := alpha_room room spent used bound
  have live : NextRestart.Collecting tape p.mem g 4
      (payload y d (Intermediate.values tape steps)) := inter.stream
  refine ⟨first,steps,j,p,hj,ht,pp,inter,rp,eq,?_⟩
  rcases draw rom lo hi pp inter.stack live eq budget rp with
    fail | ⟨next,a,k,u,sample,installed,hk,hu,pu,drawn,ru⟩
  · exact .inl fail
  exact .inr ⟨next,a,k,u,sample,installed,hk,hu,pu,drawn,finish start valid old inter drawn,ru⟩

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
                Continued prog pubIo tape h o m sys pre c g z0 x y sp pins dig

end Alpha

/-- Continue the installed execution through the shard's alpha draw. -/
theorem ProductionRom.alpha {vkMeta : V7VkDigestMeta} (ok : ProductionRom.checkAlpha prog = true)
    (lo : 10 ≤ sp) (hi : sp+9 < 42)
    (room : 8*(handle m+154024)+8 < Goldilocks.order)
    (start : First.Tables m sys vkMeta pre)
    (done : StageTwo.Completed prog pubIo tape fuel s m sys pre c z0 sp pins) :
    Alpha.Completed prog pubIo tape fuel s m sys pre c z0 sp pins := by
  rcases done with failed | ⟨b,g,x,y,k,u,eq,db,dg,hk,hu,pc,draw,slots,keep,run,one,
      l,w,hl,hw,pw,msgs,constant,cont,n,q,hn,hq,pq,claims,rq,j,p,hj,ht,pp,old,rp,d,a,hd,ha,pa,maps,ra,
      h,o,dig,hh,ho,po,stage,ro⟩
  · exact .inl failed
  exact .inr ⟨b,g,x,y,k,u,eq,db,dg,hk,hu,pc,draw,slots,keep,run,one,
    l,w,hl,hw,pw,msgs,constant,cont,n,q,hn,hq,pq,claims,rq,j,p,hj,ht,pp,old,rp,d,a,hd,ha,pa,maps,ra,
    h,o,dig,hh,ho,po,stage,ro,
    Alpha.first_alpha (Intermediate.checked ok) lo hi room start draw.valid stage po ro⟩

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.Alpha.first_alpha' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Alpha.first_alpha

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.alpha' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProductionRom.alpha

end Cryptix.CertiWHIR.Exec.Hop3Rom

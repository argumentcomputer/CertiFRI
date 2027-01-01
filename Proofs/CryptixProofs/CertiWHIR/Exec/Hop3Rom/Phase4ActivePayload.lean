import CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase4ActiveMap

/-! # The first shard's circuit maps on the same accepting tape

The position counter now agrees with the active circuit list, the log
degree vector and the pinned row count for the first decoded shard.
The two new maps begin exactly at the end of the pinned buffer. Bound
the offset and value regions separately before carrying the pins ahead.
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

variable {prog : Array VmInstr} {pubIo : PubIoMap} {tape : VmTape} {sp fuel : Nat}
  {c g : V7Challenger} {x y z0 : GoldilocksExt5}
  {sys : System Goldilocks Digest64} {pre : BatchPreamble Goldilocks Digest64}
  {pins : Pins.Batch} {vkMeta : V7VkDigestMeta} {m v u q z : Mem} {s : VmState}

namespace ActiveMap

private theorem below {a : Nat} (lo : Hop3ProdRam.hdrActive ≤ a)
    (hi : a < Hop3ProdRam.shardActCi) : frame a := by
  unfold Hop3ProdRam.hdrActive at lo
  unfold frame t Hop3ProdRam.t Hop3ProdRam.tBase
  omega

private theorem keep_rows {base cursor : Nat} {rows : List Pins.Row}
    (same : MemAgreeOn frame v z) (cap : base+rows.length ≤ 256)
    (stored : Pins.RowOffsets v base cursor rows) : Pins.RowOffsets z base cursor rows := by
  induction rows generalizing base cursor with
  | nil => trivial
  | cons r rs ih =>
    rw [List.length_cons] at cap
    obtain ⟨head,tail⟩ := stored
    refine ⟨?_,ih (by omega) tail⟩
    rw [same _ (below
      (by unfold Hop3ProdRam.hdrActive Hop3ProdRam.pinnedOff; omega)
      (by unfold Hop3ProdRam.shardActCi Hop3ProdRam.pinnedOff; omega)),head]

private theorem keep_offsets {base cursor : Nat} {batch : List Pins.Shard}
    (same : MemAgreeOn frame v z) (cap : base+batch.length*32 ≤ 256)
    (bound : ∀ r ∈ batch, r.size ≤ 32)
    (stored : Pins.Offsets v base cursor batch) : Pins.Offsets z base cursor batch := by
  induction batch generalizing base cursor with
  | nil => trivial
  | cons r rs ih =>
    rw [List.length_cons] at cap
    obtain ⟨head,tail⟩ := stored
    have size := bound r (List.mem_cons_self ..)
    refine ⟨keep_rows same ?_ head,ih ?_ (fun row h => bound row (List.mem_cons_of_mem _ h)) tail⟩
    · rw [Array.length_toList]; omega
    · unfold Hop3ProdRam.maxCirc; omega

private theorem pin_count (valid : pinsOk sys pre pins = true)
    (i : Nat) (hi : i < pre.headers.size) (hp : i < pins.size) :
    pins[i].size = (Cryptix.CertiFRI.Stark.activeIndices pre.headers[i].active).length := by
  simp only [pinsOk,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at valid
  have paired : (pre.headers[i],pins[i]) ∈ pre.headers.toList.zip pins.toList := by
    rw [List.mem_iff_getElem]
    exact ⟨i,by simp [hi,hp],by simp⟩
  have shape := valid.2 _ paired
  simp only [shardPinsOk,Bool.and_eq_true,beq_iff_eq] at shape
  exact shape.1

/-- The loop writes into the next region, so a bound on the offset table
is necessary in addition to the cap on the contiguous pinned values. -/
theorem keep_pins (same : MemAgreeOn frame v z) (cap : pre.headers.size ≤ 8)
    (data : ShardStart.Active v sys pre) (valid : pinsOk sys pre pins = true)
    (stored : Pins.Stored v pins) : Pins.Stored z pins := by
  have len : pins.size = pre.headers.size := by
    simp only [pinsOk,Bool.and_eq_true,beq_iff_eq] at valid
    exact valid.1
  refine ⟨stored.cap,?_,keep_offsets same ?_ ?_ stored.offsets⟩
  · intro i hi
    have limit : i < 2048 := hi.trans_le stored.cap
    rw [same _ (below
      (by unfold Hop3ProdRam.hdrActive Hop3ProdRam.pinnedVals; omega)
      (by unfold Hop3ProdRam.shardActCi Hop3ProdRam.pinnedVals; omega)),stored.cells i hi]
  · rw [Array.length_toList,len]; omega
  · intro row h
    obtain ⟨i,hi,rfl⟩ := Array.mem_iff_getElem.mp (show row ∈ pins from by simpa using h)
    have hp := hi.trans_eq len
    rw [pin_count valid i hp hi]
    unfold Cryptix.CertiFRI.Stark.activeIndices
    exact (List.length_filter_le _ _).trans (List.length_range.le.trans
      ((data.valid i hp).1.le.trans data.cap))

structure Finished (tape : VmTape) (m v z : Mem) (sys : System Goldilocks Digest64)
    (pre : BatchPreamble Goldilocks Digest64) (g : V7Challenger) (z0 x y : GoldilocksExt5)
    (sp : Nat) (pins : Pins.Batch) : Prop where
  header : 0 < pre.headers.size
  pinned : 0 < pins.size
  maps : Tables z pre.headers[0].active pre.headers[0].active.size
    (Cryptix.CertiFRI.Stark.activeIndices pre.headers[0].active)
  logs : z (t 1) = cell pre.headers[0].logDegrees.size
  pinsCount : z (t 1) = cell pins[0].size
  stack : z Ram.SP = cell sp
  shard : z (t 0) = cell 0
  base : z (t 2) = cell 0
  same : MemAgreeOn frame v z
  active : ShardStart.Active z sys pre
  stream : NextRestart.Collecting tape z g 4 (ShardStart.payload y 0)
  fork : ShardStart.Fork tape z g
  claims : ClaimAcc.Results z pre.headers x y pre.headers.size
  sum : messagesAccumulator x y (MessageAcc.rows pre.messages) = (true,z Hop3ProdRam.totalLogup)
  challenges : z Hop3ProdRam.beta = x ∧ z Hop3ProdRam.gamma = y ∧ z Hop3ProdRam.z0 = z0
  slots : LookupLimbs.Slots z x y
  stored : Pins.Stored z pins
  handles : handle z ≤ handle m+102440

private theorem finish (start : First.Tables m sys vkMeta pre)
    (valid : pinsOk sys pre pins = true)
    (old : ShardStart.Entered tape m q v sys pre c g z0 x y sp pins)
    (first : 0 < pre.headers.size)
    (maps : Tables z pre.headers[0].active pre.headers[0].active.size
      (Cryptix.CertiFRI.Stark.activeIndices pre.headers[0].active))
    (same : MemAgreeOn frame v z) :
    Finished tape m v z sys pre g z0 x y sp pins := by
  have count : 0 < pins.size := by
    have shape := valid
    simp only [pinsOk,Bool.and_eq_true,beq_iff_eq] at shape
    rw [shape.1]; exact first
  have low (a : Nat) (ha : a < t 1) : z a = v a := by
    apply same
    unfold t Hop3ProdRam.t Hop3ProdRam.tBase at ha
    unfold frame t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.shardActCi
    omega
  have cap := start.phase2.shards_le
  refine ⟨first,count,maps,?_,?_,(low _ (by decide)).trans old.stack,
    (low _ (by decide)).trans old.shard,(same _ (by unfold frame; decide)).trans old.base,
    same,⟨(low _ (by decide)).trans old.active.count,old.active.positive,old.active.cap,
      old.active.valid,?_⟩,NextRestart.congr old.stream ?_,old.fork.keep ?_,?_,?_,
    ⟨(low _ (by decide)).trans old.challenges.1,(low _ (by decide)).trans old.challenges.2.1,
      (low _ (by decide)).trans old.challenges.2.2⟩,⟨?_,?_⟩,
    keep_pins same cap old.active valid old.stored,?_⟩
  · rw [(start.phase2.shards_ok 0 first).2.1.1]
    exact maps.position
  · rw [pin_count valid 0 first count]
    exact maps.position
  · intro i hi j hj
    have small : j < 32 := hj.trans_le old.active.cap
    rw [same _ (below (by omega)
      (by unfold Hop3ProdRam.hdrActive Hop3ProdRam.maxCirc Hop3ProdRam.shardActCi; omega))]
    exact old.active.flags i hi j hj
  · intro a _ ha
    exact low _ (ha.trans_lt (by decide))
  · intro a ha
    exact low _ (ha.trans (by decide))
  · intro i hi h
    rw [same _ (below
      (by unfold Hop3ProdRam.hdrActive Hop3ProdRam.hdrShardAcc; omega)
      (by unfold Hop3ProdRam.shardActCi Hop3ProdRam.hdrShardAcc; omega))]
    exact old.claims i hi h
  · rw [low _ (by decide)]
    exact old.sum
  · intro j
    rw [low _ (by unfold t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.betaC; omega)]
    exact old.slots.beta j
  · intro j
    rw [low _ (by unfold t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.gammaC; omega)]
    exact old.slots.gamma j
  · unfold handle
    rw [low _ (by decide)]
    exact old.handles

/-- No separately supplied bitmap, map addresses, or table contents. -/
theorem first_map (rom : Checked prog) (start : First.Tables m sys vkMeta pre)
    (valid : pinsOk sys pre pins = true)
    (old : ShardStart.Entered tape m q s.mem sys pre c g z0 x y sp pins)
    (pc : s.pc = 7909)
    (run : runMicroVmFuel prog pubIo hop3Cdhz25ProdConfig.memSize tape fuel s = some true) :
    ∃ (j : Nat) (p : VmState), j < fuel ∧ s.step < p.step ∧ p.pc = 8001 ∧
      Finished tape m s.mem p.mem sys pre g z0 x y sp pins ∧
      runMicroVmFuel prog pubIo hop3Cdhz25ProdConfig.memSize tape j p = some true := by
  have first : 0 < pre.headers.size := start.phase2.shards_pos
  have size := (old.active.valid 0 first).1
  have inputs : Inputs s.mem 0 pre.headers[0].active := by
    refine ⟨by rw [size]; exact old.active.count,old.base,?_,by rw [size]; exact old.active.cap,?_⟩
    · intro i hi
      exact old.active.flags 0 first i (hi.trans_eq size)
    · rw [size,Nat.zero_add]
      exact old.active.cap.trans (by decide)
  obtain ⟨j,p,hj,ht,pp,⟨maps,same⟩,rp⟩ :=
    exec_map (bits := pre.headers[0].active) (base := 0) rom fuel s pc
      ⟨inputs,old.position,old.circuit⟩ run
  exact ⟨j,p,hj,ht,pp,finish start valid old first maps same,rp⟩

/-- Extend the original chain of states with the active-map result.
The bounded lookup failure remains an explicit alternative. -/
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
              Finished tape m p.mem a.mem sys pre g z0 x y sp pins ∧
              runMicroVmFuel prog pubIo hop3Cdhz25ProdConfig.memSize tape d a = some true

end ActiveMap

/-- Extend the same accepting run through the complete first header bitmap. -/
theorem ProductionRom.active_map (ok : ProductionRom.checkActiveMap prog = true)
    (start : First.Tables m sys vkMeta pre)
    (done : ShardStart.Completed prog pubIo tape fuel s m sys pre c z0 sp pins) :
    ActiveMap.Completed prog pubIo tape fuel s m sys pre c z0 sp pins := by
  rcases done with failed | ⟨b,g,x,y,k,u,eq,db,dg,hk,hu,pc,draw,slots,keep,run,one,
      l,w,hl,hw,pw,msgs,constant,cont,n,q,hn,hq,pq,claims,rq,j,p,hj,ht,pp,old,rp⟩
  · exact .inl failed
  exact .inr ⟨b,g,x,y,k,u,eq,db,dg,hk,hu,pc,draw,slots,keep,run,one,
    l,w,hl,hw,pw,msgs,constant,cont,n,q,hn,hq,pq,claims,rq,j,p,hj,ht,pp,old,rp,
    ActiveMap.first_map (ActiveMap.checked ok) start draw.valid old pp rp⟩

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.ActiveMap.keep_pins' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ActiveMap.keep_pins

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.ActiveMap.first_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ActiveMap.first_map

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.active_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProductionRom.active_map

end Cryptix.CertiWHIR.Exec.Hop3Rom

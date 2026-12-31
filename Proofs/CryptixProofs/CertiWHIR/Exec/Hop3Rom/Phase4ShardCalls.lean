import CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase4ShardStart

/-! # The two observations at the start of every shard

Restart the physical challenger from the saved round-three fork, then
absorb gamma and the shard index in the order of shardOkPinned. The
result is a streaming fourth round carrying the verifier's pending bytes.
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
open private LookupCalls.exec_move from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3LookupCalls
open private call_addr dirty_test kept kept_app safe unchanged
  from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3Observe
open private Shape.cast_nat from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3Shape

variable {prog : Array VmInstr} {pubIo : PubIoMap} {memSize : Nat} {tape : VmTape}
  {sp i n pc : Nat} {c g : V7Challenger} {x y z0 : GoldilocksExt5} {m u : Mem}

namespace ShardStart

/-- Exactly 40 bytes for the extension value and eight for the index. -/
def payload (y : GoldilocksExt5) (i : Nat) := ExtSlow.bytes y ++ Wire.encU64 i

theorem payload_length (y : GoldilocksExt5) (i : Nat) : (payload y i).length = 48 := by
  rw [payload,List.length_append,ExtSlow.bytes_length]
  rfl

/-- The fork is saved just before gamma is observed. The VM rebuilds
both observations in the same order as the installed challenger. -/
theorem observe_shard {pins : Pins.Batch}
    (lookup : LookupMessage.installed c pins = (x,y,v7BatchChallenger.observe ⟨g,true⟩ (.ext y)))
    (small : i < Goldilocks.order) :
    v7BatchChallenger.observe (LookupMessage.installed c pins).2.2 (observeNat i) =
      ⟨g.observeBytes ⟨(payload y i).toArray⟩,true⟩ := by
  rw [lookup]
  dsimp only
  rw [LookupMessage.observe_one]
  have enc : (Goldilocks.ofNat i).pushBytes ByteArray.empty = ⟨(Wire.encU64 i).toArray⟩ := by
    apply ByteArray.ext
    apply Array.toList_inj.mp
    have eq : ((Goldilocks.ofNat i).pushBytes ByteArray.empty).data.toList =
        Wire.encU64 (Goldilocks.ofNat i).toNat :=
      pushWord64_eq_append_encU64 ByteArray.empty (Goldilocks.ofNat i).val
    rw [gl_toNat_ofNat_of_lt small] at eq
    change _ = (Wire.encU64 i).toArray.toList
    rw [List.toList_toArray,eq]
  have join : (⟨(ExtSlow.bytes y).toArray⟩ : ByteArray) ++ ⟨(Wire.encU64 i).toArray⟩ =
      ⟨(payload y i).toArray⟩ := by
    apply ByteArray.ext
    apply Array.toList_inj.mp
    simp [payload,ByteArray.data_append]
  simp only [v7BatchChallenger, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    observeNat, Shape.cast_nat, V7Challenger.observeBase, V7Challenger.observeBytes,
    enc, ByteArray.append_assoc, join]

private theorem exec_gamma (rom : Checked prog) (lo : 10 ≤ sp) (hi : sp+8 < 42) :
    ExecLeadsP prog pubIo memSize tape 7873 7880
      (fun s => s.mem Ram.SP = cell sp ∧ s.mem Hop3ProdRam.gamma = y ∧
        NextRestart.Ready tape s.mem g 3 ∧ 8*(handle s.mem+2912)+8 < Goldilocks.order)
      (fun s u => u.mem Ram.SP = cell sp ∧ handle u.mem ≤ handle s.mem+2912 ∧
        NextRestart.Collecting tape u.mem g 4 (ExtSlow.bytes y) ∧
        MemAgreeOn VkSaved s.mem u.mem) := by
  obtain ⟨arg,call⟩ := codeAt_split rom.gamma (n := 6) rfl
  intro f s hp ⟨ss,gamma,ready,room⟩ run
  obtain ⟨h,r,hh,hr,pr,mr,rr⟩ :=
    LookupCalls.exec_move (by decide) (by decide) arg f s hp trivial run
  obtain ⟨j,v,hj,hv,pv,ev,rv⟩ :=
    exec_jal (target := 24330) (by decide) (codeAt_head call) h r pr trivial rr
  have mv : v.mem = memWrite s.mem Ram.ARG0 y := by rw [ev,mr,gamma]
  have low (a : Nat) (ha : a < 100) : v.mem a = s.mem a := by
    rw [mv,memWrite_ne (by unfold Ram.ARG0; omega)]
  obtain ⟨k,w,hk,hw,pw,⟨sw,spent,stream,stable⟩,rw'⟩ :=
    NextRestart.exec_ready (c := g) (r := 3) (v := y) (ret := 7880)
      rom.dispatch (by decide) lo hi (by decide) j v pv
      ⟨by rw [ev],(low _ (by decide)).trans ss,by rw [mv,memWrite_same],
        ready.keep (fun a _ h => low a (by omega)),by rw [low _ (by decide)]; exact room⟩ rv
  rw [low _ (by decide)] at spent
  refine ⟨k,w,by omega,by omega,pw,⟨sw,spent,stream,?_⟩,rw'⟩
  intro a ha
  have old : Restart.frame sp a := by
    unfold VkSaved Ram.CONST_ONE at ha
    unfold Restart.frame
    omega
  rw [stable _ old,mv,memWrite_ne ha.ne_arg]

/-- The dirty observer forwards the low field word into the current
stream without a flush or a new header. -/
theorem exec_number {seen : List UInt8} {r addr : Nat}
    (rom : Checked prog) (lo : 10 ≤ sp) (hi : sp + 5 < 42)
    (caller : CodeAt prog pc (emitB2PushValAddr addr observePc))
    (ord : pc+9 < Goldilocks.order) (atOrd : addr < Goldilocks.order)
    (small : i < Goldilocks.order) (len : 72 + seen.length + 8 < 2^32) :
    ExecLeadsP prog pubIo memSize tape pc (pc+9)
      (fun s => s.mem Ram.SP = cell sp ∧ (s.mem addr).c0 = Goldilocks.ofNat i ∧
        NextRestart.Collecting tape s.mem g r seen ∧ 8*(handle s.mem+208)+8 < Goldilocks.order)
      (fun s u => u.mem Ram.SP = cell sp ∧ handle u.mem ≤ handle s.mem+208 ∧
        NextRestart.Collecting tape u.mem g r (seen ++ Wire.encU64 i) ∧
        MemAgreeOn VkSaved s.mem u.mem) := by
  intro f s hp ⟨ss,read,state,budget⟩ run
  obtain ⟨j,t',hj,ht,pt,⟨ra,mt⟩,rt⟩ := call_addr atOrd (by decide) caller f s hp trivial run
  rw [read] at mt
  obtain ⟨h,u,hh,hu,pu,⟨mu,r3⟩,ru⟩ :=
    dirty_test (dirty := 1) (by decide) (codeAt_append_left rom.observe) j t' pt
      (by dsimp only; rw [mt,memWrite_ne (by decide),state.dirty]) rt
  obtain ⟨k,v,hk,hv,pv,ev,rv⟩ :=
    exec_jmp (target := b2.pushValPc) (by decide) (codeAt_head (codeAt_append_right rom.observe))
      h u pu trivial ru
  have mv : v.mem = memWrite s.mem Ram.ARG0 (cell i) := by rw [ev,mu,mt]
  have stream : B2StreamInv tape v.mem 14 (NextRestart.header r g ++ seen) :=
    unchanged state.stream fun a _ ha => by rw [mv,memWrite_ne (by unfold Ram.ARG0; omega)]
  have sub := rom.dispatch.sub
  obtain ⟨l,w,hl,hw,pw,⟨sw,cost,buf,frame⟩,rw'⟩ :=
    exec_subB2PushVal (retPc := pc+9) (sp := sp) (a := Goldilocks.ofNat i)
      (domId := 14) (bs := NextRestart.header r g ++ seen)
      ord sub.pushUWOrd sub.pushBOrd sub.flushOrd sub.zeroOrd sub.feed8Ord sub.feed5Ord
      lo hi (by rw [List.length_append,NextRestart.header_length]; exact len)
      sub.cPushVal sub.cPushUW sub.cPushB sub.cFlush sub.cZero sub.cFeed8 sub.cFeed5
      k v pv ⟨by rw [ev,r3,ra],by rw [mv,memWrite_ne (by decide),ss],by rw [mv,memWrite_same],
        by rw [mv,memWrite_ne (by decide)]; exact budget,stream⟩ rv
  have enc : Wire.encFelt (Goldilocks.ofNat i) = Wire.encU64 i :=
    congrArg Wire.encU64 (gl_toNat_ofNat_of_lt small)
  rw [enc,List.append_assoc] at buf
  rw [mv,memWrite_ne (by decide)] at cost
  have same : MemAgreeOn (kept sp) s.mem w.mem := by
    intro a ha
    have ne : a ≠ Ram.ARG0 := by
      unfold kept StdRam.APP_BASE at ha
      unfold Ram.ARG0
      omega
    rw [frame _ (safe (by omega) ha),mv,memWrite_ne ne]
  exact ⟨l,w,by omega,by omega,pw,⟨sw,cost,NextRestart.change state
    (fun a low high => same a (.inr (.inl ⟨low,by omega⟩))) buf,
    fun a ha => same _ (kept_app ha)⟩,rw'⟩

def frame (a : Nat) : Prop := VkSaved a ∧ setupFrame a

/-- For any current shard the fork is restored before gamma and the
index are absorbed. The position and circuit counters are zero on entry
to the active-map loop. The shard base is the shard index times 32. -/
theorem exec_shard (rom : Checked prog)
    (lo : 10 ≤ sp) (hi : sp+8 < 42) (lt : i < n) (cap : n ≤ 8) :
    ExecLeadsP prog pubIo memSize tape 7832 7909
      (fun s => s.mem Ram.SP = cell sp ∧ s.mem (t 0) = cell i ∧
        s.mem Hop3ProdRam.nShards = cell n ∧ s.mem Hop3ProdRam.gamma = y ∧
        Fork tape s.mem g ∧ 8*(handle s.mem+3120)+8 < Goldilocks.order)
      (fun s u => u.mem Ram.SP = cell sp ∧ u.mem (t 0) = cell i ∧
        u.mem (t 1) = cell 0 ∧ u.mem (t 2) = cell (i * Hop3ProdRam.maxCirc) ∧
        u.mem (t 3) = cell 0 ∧
        NextRestart.Collecting tape u.mem g 4 (payload y i) ∧
        handle u.mem ≤ handle s.mem + 3120 ∧ MemAgreeOn frame s.mem u.mem) := by
  intro f s hp ⟨ss,idx,count,gamma,fork,room⟩ run
  obtain ⟨a,p,ha,hp',pp,mp,rp⟩ :=
    exec_test rom lt.le cap f s hp ⟨idx,count⟩ run
  rw [ite_eq_right lt.ne] at pp
  obtain ⟨b,q,hb,hq,pq,⟨ready,_,_,reset⟩,rq⟩ :=
    exec_restore (g := g) rom a p pp (by dsimp only; rw [mp]; exact fork) rp
  rw [mp] at reset
  have cost0 : handle q.mem = handle s.mem := by
    unfold handle
    rw [reset _ (by decide)]
  obtain ⟨d,r,hd,hr,pr,⟨sr,cost1,observed,same⟩,rr⟩ :=
    exec_gamma (y := y) (g := g) rom lo hi b q pq
      ⟨(reset _ (by decide)).trans ss,(reset _ (by decide)).trans gamma,ready,
        by rw [cost0]; omega⟩ rq
  have idx' : r.mem (t 0) = cell i :=
    (same _ (by decide)).trans ((reset _ (by decide)).trans idx)
  obtain ⟨j,u,hj,hu,pu,⟨su,cost2,stream,keep⟩,ru⟩ :=
    exec_number (i := i) (seen := ExtSlow.bytes y) (r := 4) (g := g)
      rom lo (by omega) rom.number (by decide) (by decide)
      (lt.trans_le cap |>.trans (by decide)) (by rw [ExtSlow.bytes_length]; decide)
      d r pr ⟨sr,by rw [idx']; rfl,observed,by omega⟩ rr
  have atIndex : u.mem (t 0) = cell i := (keep _ (by decide)).trans idx'
  obtain ⟨k,w,hk,hw,pw,⟨pos,base,ci,setupKeep⟩,rw'⟩ :=
    exec_setup rom j u pu atIndex ru
  have low (a : Nat) (h : a < t 1) : w.mem a = u.mem a :=
    setupKeep _ (by unfold setupFrame; omega)
  have cost3 : handle w.mem = handle u.mem := by
    unfold handle
    rw [low _ (by decide)]
  refine ⟨k,w,by omega,by omega,pw,⟨(low _ (by decide)).trans su,
    (low _ (by decide)).trans atIndex,pos,base,ci,
    NextRestart.congr stream ?_,by omega,?_⟩,rw'⟩
  · intro a _ high
    apply low
    unfold t Hop3ProdRam.t Hop3ProdRam.tBase
    omega
  · intro a ha
    rw [setupKeep _ ha.2,keep _ ha.1,same _ ha.1]
    apply reset
    have old := ha.1
    unfold VkSaved StdRam.APP_BASE Ram.CONST_ONE at old
    omega

end ShardStart

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.ShardStart.payload_length' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ShardStart.payload_length

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.ShardStart.observe_shard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ShardStart.observe_shard

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.ShardStart.exec_number' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ShardStart.exec_number

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.ShardStart.exec_shard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ShardStart.exec_shard

end Cryptix.CertiWHIR.Exec.Hop3Rom

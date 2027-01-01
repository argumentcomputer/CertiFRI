import CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3ClaimPayload

/-! # Shard entry in the installed Hop 3 verifier

The caller clears the shard counter, checks it against the header count,
restores the saved state and round, and discards old squeeze data. After
the two observations the caller computes the active-table base and zeros
the active position and circuit counters.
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
open private Initialize.copy Initialize.exec_copy Initialize.setImm Initialize.exec_set
  from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3Init
open private Messages.test Messages.exec_test Messages.zero
  from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3Messages
open private LookupCalls.move from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3LookupCalls

variable {prog : Array VmInstr} {pubIo : PubIoMap} {memSize : Nat} {tape : VmTape}
  {sp i n pc : Nat} {c g : V7Challenger} {x y z0 : GoldilocksExt5} {m u : Mem}

namespace ShardStart

def restore := Initialize.copy Hop3ProdRam.forkStateH Ram.CH_STATE_H ++
  (Initialize.copy Hop3ProdRam.forkRoundId Ram.CH_ROUND_ID ++
    (Initialize.setImm 0 Ram.CH_DIRTY ++
      (emitStoreR0Abs Ram.CH_SQZ_CTR ++ Initialize.setImm 8 Ram.CH_OUT_POS)))

def sendGamma := LookupCalls.move Hop3ProdRam.gamma Ram.ARG0 ++ [insJal 24330]

def setup := emitLoadAbs (t 0) ++ ([insScaleR0 Hop3ProdRam.maxCirc 0] ++
  (emitStoreR0Abs (t 2) ++ (Messages.zero (t 1) ++ emitStoreR0Abs (t 3))))

def main := Messages.zero (t 0) ++ (Messages.test Hop3ProdRam.nShards (t 0) 17731 ++
  (restore ++ (sendGamma ++ (emitB2PushValAddr (t 0) observePc ++ setup))))

theorem main_length : main.length = 83 := rfl

structure Checked (prog : Array VmInstr) : Prop where
  dispatch : ExtDispatch.Checked prog
  observe : CodeAt prog observePc observeVal
  zero : CodeAt prog 7826 (Messages.zero (t 0))
  guard : CodeAt prog 7832 (Messages.test Hop3ProdRam.nShards (t 0) 17731)
  reset : CodeAt prog 7840 restore
  gamma : CodeAt prog 7873 sendGamma
  number : CodeAt prog 7880 (emitB2PushValAddr (t 0) observePc)
  counters : CodeAt prog 7889 setup

end ShardStart

def ProductionRom.checkShardStart (prog : Array VmInstr) : Bool :=
  ProductionRom.checkClaimAccumulator prog && checkAt prog 7826 ShardStart.main

namespace ShardStart

theorem checked (ok : ProductionRom.checkShardStart prog = true) : Checked prog := by
  obtain ⟨claims,block⟩ := Bool.and_eq_true_iff.mp ok
  have lookup := LookupCalls.checked (Bool.and_eq_true_iff.mp (ClaimAcc.checked claims).message.lookup).1
  have slice := (Bool.and_eq_true_iff.mp lookup.pinned).2
  have ext := (Bool.and_eq_true_iff.mp slice).1
  simp only [ProductionRom.checkExtDispatch,ProductionRom.checkObserve,Bool.and_eq_true] at ext
  obtain ⟨zero,c1⟩ := codeAt_split (checkAt_iff.mp block) (n := 6) rfl
  obtain ⟨guard,c2⟩ := codeAt_split c1 (n := 8) rfl
  obtain ⟨reset,c3⟩ := codeAt_split c2 (n := 33) rfl
  obtain ⟨gamma,c4⟩ := codeAt_split c3 (n := 7) rfl
  obtain ⟨number,counters⟩ := codeAt_split c4 (n := 9) rfl
  exact ⟨lookup.dispatch,checkAt_iff.mp ext.1.1.1.1.1.1.1.2,zero,guard,reset,gamma,number,counters⟩

/-- The saved fork and the two domains. Nothing from the current squeeze
buffer is needed to restore a shard. -/
structure Fork (tape : VmTape) (m : Mem) (g : V7Challenger) : Prop where
  state : tape.b2Table (m Hop3ProdRam.forkStateH).c0.toNat = g.state
  round : m Hop3ProdRam.forkRoundId = cell 3
  absorb : m Ram.CH_ABS_DOM = cell 14
  squeeze : m Ram.CH_SQZ_DOM = cell 15
  pending : m Ram.CH_PEND_LEN = cell 0
  empty : g.pending = ByteArray.empty
  absorbDomain : g.absorbDomain = .v7TranscriptAbsorbBatch
  squeezeDomain : g.squeezeDomain = .v7TranscriptSqueezeBatch
  round_eq : g.round = (3 : UInt64)

theorem Fork.keep (data : Fork tape m g)
    (same : ∀ a, a < t 0 → u a = m a) : Fork tape u g := by
  refine ⟨?_,?_,?_,?_,?_,data.empty,data.absorbDomain,data.squeezeDomain,data.round_eq⟩
  all_goals rw [same _ (by decide)]
  exact data.state
  exact data.round
  exact data.absorb
  exact data.squeeze
  exact data.pending

theorem exec_zero (rom : Checked prog) :
    ExecLeadsP prog pubIo memSize tape 7826 7832 (fun _ => True)
      (fun s u => u.mem = memWrite s.mem (t 0) (cell 0)) := by
  intro f s hp _ run
  obtain ⟨k,w,hk,hw,pw,⟨mw,_⟩,rw'⟩ :=
    Initialize.exec_set (a := t 0) (v := 0) (by decide) rom.zero f s hp trivial run
  exact ⟨k,w,hk,hw,pw,mw,rw'⟩

/-- The same authenticated guard is used on every shard and at loop exit. -/
theorem exec_test (rom : Checked prog) (le : i ≤ n) (cap : n ≤ 8) :
    ExecLeadsP prog pubIo memSize tape 7832 (if i = n then 17731 else 7840)
      (fun s => s.mem (t 0) = cell i ∧ s.mem Hop3ProdRam.nShards = cell n)
      (fun s u => u.mem = s.mem) :=
  Messages.exec_test (by decide) (by decide) (by decide) rom.guard le (cap.trans_lt (by decide))

/-- Both the saved round and the handle are read through their low limb.
All three physical reset writes are explicit in the postcondition. -/
theorem exec_restore (rom : Checked prog) :
    ExecLeadsP prog pubIo memSize tape 7840 7873 (fun s => Fork tape s.mem g)
      (fun s u => NextRestart.Ready tape u.mem g 3 ∧
        u.mem Ram.CH_SQZ_CTR = cell 0 ∧ u.mem Ram.CH_OUT_POS = cell 8 ∧
        MemAgreeOn (fun a => a < 78 ∨ 82 < a) s.mem u.mem) := by
  obtain ⟨state,c1⟩ := codeAt_split rom.reset (n := 8) rfl
  obtain ⟨round,c2⟩ := codeAt_split c1 (n := 8) rfl
  obtain ⟨dirty,c3⟩ := codeAt_split c2 (n := 6) rfl
  obtain ⟨ctr,out⟩ := codeAt_split c3 (n := 5) rfl
  intro f s hp fork run
  obtain ⟨f1,s1,h1,t1,p1,m1,r1⟩ :=
    Initialize.exec_copy (by decide) (by decide) state f s hp trivial run
  obtain ⟨f2,s2,h2,t2,p2,m2,r2⟩ :=
    Initialize.exec_copy (by decide) (by decide) round f1 s1 p1 trivial r1
  obtain ⟨f3,s3,h3,t3,p3,⟨m3,v3⟩,r3⟩ :=
    Initialize.exec_set (v := 0) (a := Ram.CH_DIRTY) (by decide) dirty f2 s2 p2 trivial r2
  obtain ⟨f4,s4,h4,t4,p4,e4,r4⟩ :=
    exec_emitStoreR0Abs (addr := Ram.CH_SQZ_CTR) (by decide) ctr f3 s3 p3 trivial r3
  obtain ⟨f5,s5,h5,t5,p5,⟨m5,_⟩,r5⟩ :=
    Initialize.exec_set (v := 8) (a := Ram.CH_OUT_POS) (by decide) out f4 s4 p4 trivial r4
  have m4 : s4.mem = memWrite s3.mem Ram.CH_SQZ_CTR (cell 0) := by rw [e4,v3]
  have kept : MemAgreeOn (fun a => a < 78 ∨ 82 < a) s.mem s5.mem := by
    intro a ha
    change a < 78 ∨ 82 < a at ha
    rw [m5,memWrite_ne (by unfold Ram.CH_OUT_POS; omega),
      m4,memWrite_ne (by unfold Ram.CH_SQZ_CTR; omega),m3,memWrite_ne (by unfold Ram.CH_DIRTY; omega),
      m2,memWrite_ne (by unfold Ram.CH_ROUND_ID; omega),m1,memWrite_ne (by unfold Ram.CH_STATE_H; omega)]
  refine ⟨f5,s5,by omega,by omega,p5,⟨⟨(kept _ (by decide)).trans fork.absorb,
    (kept _ (by decide)).trans fork.squeeze,?_,?_,?_,(kept _ (by decide)).trans fork.pending,
    fork.empty,fork.absorbDomain,fork.squeezeDomain,fork.round_eq⟩,?_,?_,kept⟩,r5⟩
  · rw [m5,memWrite_ne (by decide),m4,memWrite_ne (by decide),m3,memWrite_ne (by decide),
      m2,memWrite_ne (by decide),m1,memWrite_same]
    exact fork.state
  · rw [m5,memWrite_ne (by decide),m4,memWrite_ne (by decide),m3,memWrite_ne (by decide),
      m2,memWrite_same,m1,memWrite_ne (by decide),fork.round]
    rfl
  · rw [m5,memWrite_ne (by decide),m4,memWrite_ne (by decide),m3,memWrite_same]
  · rw [m5,memWrite_ne (by decide),m4,memWrite_same]
  · rw [m5,memWrite_same]

def setupFrame (a : Nat) : Prop := ¬ (t 1 ≤ a ∧ a < t 4)

theorem exec_setup (rom : Checked prog) :
    ExecLeadsP prog pubIo memSize tape 7889 7909 (fun s => s.mem (t 0) = cell i)
      (fun s u => u.mem (t 1) = cell 0 ∧ u.mem (t 2) = cell (i * Hop3ProdRam.maxCirc) ∧
        u.mem (t 3) = cell 0 ∧ MemAgreeOn setupFrame s.mem u.mem) := by
  obtain ⟨read,c1⟩ := codeAt_split rom.counters (n := 3) rfl
  obtain ⟨mul,c2⟩ := codeAt_split c1 (n := 1) rfl
  obtain ⟨save,c3⟩ := codeAt_split c2 (n := 5) rfl
  obtain ⟨zero,last⟩ := codeAt_split c3 (n := 6) rfl
  intro f s hp idx run
  obtain ⟨f1,s1,h1,t1,p1,e1,r1⟩ := exec_emitLoadAbs (by decide) read f s hp trivial run
  obtain ⟨f2,s2,h2,t2,p2,e2,r2⟩ :=
    exec_scaleR0 Hop3ProdRam.maxCirc 0 (codeAt_head mul) f1 s1 p1 trivial r1
  obtain ⟨f3,s3,h3,t3,p3,e3,r3⟩ :=
    exec_emitStoreR0Abs (addr := t 2) (by decide) save f2 s2 p2 trivial r2
  obtain ⟨f4,s4,h4,t4,p4,⟨m4,v4⟩,r4⟩ :=
    Initialize.exec_set (a := t 1) (v := 0) (by decide) zero f3 s3 p3 trivial r3
  obtain ⟨f5,s5,h5,t5,p5,e5,r5⟩ :=
    exec_emitStoreR0Abs (addr := t 3) (by decide) last f4 s4 p4 trivial r4
  have m5 : s5.mem = memWrite s4.mem (t 3) (cell 0) := by rw [e5,v4]
  have m3 : s3.mem = memWrite s.mem (t 2) (cell (i * Hop3ProdRam.maxCirc)) := by
    rw [e3,e2,e1,idx]
    simp only [cell,GoldilocksExt5.embed,gl_mul_ofNat_eq,gl_add_ofNat_eq,Nat.add_zero,
      Nat.mul_comm Hop3ProdRam.maxCirc]
  refine ⟨f5,s5,by omega,by omega,p5,⟨?_,?_,?_,?_⟩,r5⟩
  · rw [m5,memWrite_ne (by decide),m4,memWrite_same]
  · rw [m5,memWrite_ne (by decide),m4,memWrite_ne (by decide),m3,memWrite_same]
  · rw [m5,memWrite_same]
  · intro a ha
    unfold setupFrame t Hop3ProdRam.t at ha
    rw [m5,memWrite_ne (by unfold t Hop3ProdRam.t; omega),
      m4,memWrite_ne (by unfold t Hop3ProdRam.t; omega),m3,memWrite_ne (by unfold t Hop3ProdRam.t; omega)]

end ShardStart

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.ShardStart.main_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ShardStart.main_length

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.ShardStart.checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ShardStart.checked

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.ShardStart.exec_restore' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ShardStart.exec_restore

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.ShardStart.exec_setup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ShardStart.exec_setup

end Cryptix.CertiWHIR.Exec.Hop3Rom

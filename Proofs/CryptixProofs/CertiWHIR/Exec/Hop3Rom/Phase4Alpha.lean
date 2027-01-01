import CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase4Intermediate

/-! # The installed alpha draw

Connect the ordered intermediate cells to the rest of the verifier's
second message. A successful draw writes its extension to the alpha
slot. A bounded sampler failure records the actual failure flag, with
no claim about a return from the physical retry loop.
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
open private LookupCalls.exec_move LookupCalls.call_sample
  from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3LookupCalls
open private LookupMessage.after_head from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3LookupMessage
open private sample_cases from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3Ext

variable {prog : Array VmInstr} {pubIo : PubIoMap} {tape : VmTape}
  {sp fuel : Nat} {d : Digest64} {g c next : V7Challenger}
  {y a : GoldilocksExt5} {pins : Pins.Batch} {vs : List GoldilocksExt5} {s : VmState}

namespace Alpha

def input (c : V7Challenger) (pins : Pins.Batch) (d : Digest64) (vs : List GoldilocksExt5) :=
  v7BatchChallenger.observeAll
    (v7BatchChallenger.observe (LookupMessage.installed c pins).2.2 (observeNat 0))
    (.digest d :: vs.map .ext)

/-- This is the alpha input of `mainChallenges` when constructing the
first shard proof from its commitment and intermediate accumulators. -/
theorem input_of_proof {IP CP : Type} (c : V7Challenger) (pins : Pins.Batch)
    (p : Proof Goldilocks GoldilocksExt5 Digest64 IP CP) :
    input c pins p.stage2Commit p.intermediateAccumulators.toList =
      v7BatchChallenger.observeAll
        (v7BatchChallenger.observe (LookupMessage.installed c pins).2.2 (observeNat 0))
        (secondMessage p) := rfl

def payload (y : GoldilocksExt5) (d : Digest64) (vs : List GoldilocksExt5) :=
  StageTwo.payload y 0 d ++ vs.flatMap ExtSlow.bytes

theorem observed
    (atDigest : v7BatchChallenger.observe
      (v7BatchChallenger.observe (LookupMessage.installed c pins).2.2 (observeNat 0))
      (.digest d) = ⟨g.observeBytes ⟨(StageTwo.payload y 0 d).toArray⟩,true⟩)
    (vs : List GoldilocksExt5) :
    input c pins d vs = ⟨g.observeBytes ⟨(payload y d vs).toArray⟩,true⟩ := by
  rw [input,Challenger.observeAll,List.foldl_cons,atDigest]
  exact LookupMessage.after_head g _ vs

theorem nonempty (y : GoldilocksExt5) (d : Digest64) (vs : List GoldilocksExt5) :
    payload y d vs ≠ [] := by
  intro empty
  have len : (payload y d vs).length = 112 + 40*vs.length := by
    rw [payload,List.length_append,StageTwo.payload_length,ExtSlice.payload_length]
  rw [empty,List.length_nil] at len
  omega

def frame (addr : Nat) := VkSaved addr ∧ addr ≠ Hop3ProdRam.alpha

structure Drawn (tape : VmTape) (m u : Mem) (next : V7Challenger)
    (a : GoldilocksExt5) (sp : Nat) : Prop where
  stack : u Ram.SP = cell sp
  alpha : u Hop3ProdRam.alpha = a
  state : NextRestart.AfterDraw tape u next 4
  counter : next.squeezeCtr.toNat ≤ 320
  handles : handle u ≤ handle m + 16640
  same : MemAgreeOn frame m u

theorem exec_draw (rom : Intermediate.Checked prog) (lo : 10 ≤ sp) (hi : sp+9 < 42)
    (sample : (g.observeBytes ⟨(payload y d vs).toArray⟩).sampleExt5Aux 64 = (next,some a)) :
    ExecLeadsP prog pubIo hop3Cdhz25ProdConfig.memSize tape 8061 8068
      (fun s => s.mem Ram.SP = cell sp ∧ NextRestart.Collecting tape s.mem g 4 (payload y d vs) ∧
        8*(handle s.mem+16640)+8 < Goldilocks.order)
      (fun s u => Drawn tape s.mem u.mem next a sp) := by
  intro f s pc ⟨ss,live,room⟩ run
  obtain ⟨j,p,hj,ht,pp,⟨ra,mp⟩,rp⟩ := LookupCalls.call_sample rom.draw f s pc trivial run
  obtain ⟨k,v,hk,hv,pv,⟨sv,val,after,count,cost,kept⟩,rv⟩ :=
    ProductionRom.sample_next (c := g) (ret := 8062) (r := 4) rom.sample lo hi
      (by decide) (by decide) (nonempty y d vs) sample j p pp
      (by dsimp only; rw [mp]; exact ⟨ra,ss,live,room⟩) rp
  rw [mp] at cost kept
  obtain ⟨l,w,hl,hw,pw,mw,rw'⟩ :=
    LookupCalls.exec_move (by decide) (by decide) rom.save k v pv trivial rv
  rw [val] at mw
  have pass (b : Nat) (h : b ≠ Hop3ProdRam.alpha) : w.mem b = v.mem b := by rw [mw,memWrite_ne h]
  refine ⟨l,w,by omega,by omega,pw,⟨(pass _ (by decide)).trans sv,by rw [mw,memWrite_same],
    NextRestart.keep_draw after ?_,count,?_,?_⟩,rw'⟩
  · intro b _ hb
    exact pass b (by unfold Hop3ProdRam.alpha; omega)
  · unfold handle
    rw [pass _ (by decide)]
    exact cost
  · rintro b ⟨hb,ne⟩
    apply (pass _ ne).trans
    apply kept
    unfold Sample.extFrame Ram.CALL_STACK_BASE
    unfold VkSaved Ram.CONST_ONE at hb
    omega

def Exhausted (input : V7BatchChState) :=
  (input.inner.sampleExt5Aux 64).2 = none ∧ (v7BatchChallenger.sampleExt input).2.ok = false

/-- The equations expose exactly which alpha was returned and stored. -/
def Outcome (prog : Array VmInstr) (pubIo : PubIoMap) (tape : VmTape)
    (fuel : Nat) (s : VmState) (sp : Nat) (input : V7BatchChState) : Prop :=
  Exhausted input ∨
    ∃ (next : V7Challenger) (a : GoldilocksExt5) (k : Nat) (u : VmState),
      input.inner.sampleExt5Aux 64 = (next,some a) ∧
      v7BatchChallenger.sampleExt input = (a,⟨next,true⟩) ∧
      k < fuel ∧ s.step < u.step ∧ u.pc = 8068 ∧ Drawn tape s.mem u.mem next a sp ∧
      runMicroVmFuel prog pubIo hop3Cdhz25ProdConfig.memSize tape k u = some true

theorem draw (rom : Intermediate.Checked prog) (lo : 10 ≤ sp) (hi : sp+9 < 42)
    (pc : s.pc = 8061) (ss : s.mem Ram.SP = cell sp)
    (live : NextRestart.Collecting tape s.mem g 4 (payload y d vs))
    (equation : input c pins d vs = ⟨g.observeBytes ⟨(payload y d vs).toArray⟩,true⟩)
    (room : 8*(handle s.mem+16640)+8 < Goldilocks.order)
    (run : runMicroVmFuel prog pubIo hop3Cdhz25ProdConfig.memSize tape fuel s = some true) :
    Outcome prog pubIo tape fuel s sp (input c pins d vs) := by
  have good : (input c pins d vs).ok = true := by rw [equation]
  rcases sample_cases _ good with ⟨next,a,sample,eq⟩ | fail
  · have normalized := sample
    rw [equation] at normalized
    obtain ⟨k,u,hk,hu,pu,stored,ru⟩ := exec_draw (g := g) (d := d) (y := y) (vs := vs)
      (next := next) (a := a) rom lo hi normalized fuel s pc ⟨ss,live,room⟩ run
    exact .inr ⟨next,a,k,u,sample,eq,hk,hu,pu,stored,ru⟩
  · exact .inl fail

end Alpha

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.Alpha.observed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Alpha.observed

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.Alpha.exec_draw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Alpha.exec_draw

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.Alpha.draw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Alpha.draw

end Cryptix.CertiWHIR.Exec.Hop3Rom

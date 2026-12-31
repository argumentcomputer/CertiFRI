import CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase4Quotient

/-! # The sampled out-of-domain point

Observe the quotient commitment in the challenger returned by the
installed alpha draw. The bounded sampler either marks its own failure
or gives the stored zeta and the state for the opening proof.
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
open private LookupCalls.exec_move LookupCalls.call_sample
  from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3LookupCalls
open private sample_cases from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3Ext

variable {prog : Array VmInstr} {pubIo : PubIoMap} {tape : VmTape}
  {sp fuel : Nat} {d q : Digest64} {g c next : V7Challenger}
  {a zeta : GoldilocksExt5} {pins : Pins.Batch} {vs : List GoldilocksExt5} {s : VmState}

namespace Zeta

def input (c : V7Challenger) (pins : Pins.Batch) (d : Digest64)
    (vs : List GoldilocksExt5) (q : Digest64) :=
  v7BatchChallenger.observe (v7BatchChallenger.sampleExt (Alpha.input c pins d vs)).2 (.digest q)

theorem observed (q : Digest64)
    (alpha : v7BatchChallenger.sampleExt (Alpha.input c pins d vs) = (a,⟨g,true⟩)) :
    input c pins d vs q = ⟨g.observeBytes ⟨q.toBytes.data.toList.toArray⟩,true⟩ := by
  have buffer : (⟨q.toBytes.data.toList.toArray⟩ : ByteArray) = q.toBytes := by
    apply ByteArray.ext
    simp
  rw [input,alpha,buffer]
  simp only [v7BatchChallenger,Bool.not_true,Bool.false_eq_true,↓reduceIte,
    V7Challenger.observeDigest64,pushDigest64_empty_eq_toBytes]

/-- These three fields are all that `mainChallenges` consumes from the
shard proof. The remaining PCS data has not yet been read. -/
def Agrees (c : V7Challenger) (pins : Pins.Batch) (d : Digest64)
    (vs : List GoldilocksExt5) (q : Digest64) (a zeta : GoldilocksExt5) (next : V7Challenger) :=
  ∀ {IP CP : Type} (p : Proof Goldilocks GoldilocksExt5 Digest64 IP CP),
    p.stage2Commit = d → p.intermediateAccumulators.toList = vs → p.quotientCommit = q →
    mainChallenges v7BatchChallenger
      (v7BatchChallenger.observe (LookupMessage.installed c pins).2.2 (observeNat 0)) p =
      ⟨a,zeta,⟨next,true⟩⟩

theorem agrees
    (alpha : v7BatchChallenger.sampleExt (Alpha.input c pins d vs) = (a,⟨g,true⟩))
    (draw : v7BatchChallenger.sampleExt (input c pins d vs q) = (zeta,⟨next,true⟩)) :
    Agrees c pins d vs q a zeta next := by
  intro IP CP p stage inter quot
  simp only [input,alpha] at draw
  simp only [mainChallenges,← Alpha.input_of_proof c pins p,stage,inter,quot,alpha,draw]

def frame (addr : Nat) := VkSaved addr ∧ addr ≠ Hop3ProdRam.zeta

structure Drawn (tape : VmTape) (m u : Mem) (next : V7Challenger)
    (zeta : GoldilocksExt5) (sp : Nat) : Prop where
  stack : u Ram.SP = cell sp
  point : u Hop3ProdRam.zeta = zeta
  state : NextRestart.AfterDraw tape u next 5
  counter : next.squeezeCtr.toNat ≤ 320
  handles : handle u ≤ handle m + 16640
  same : MemAgreeOn frame m u

theorem exec_draw (rom : Quotient.Checked prog) (lo : 10 ≤ sp) (hi : sp+9 < 42)
    (sample : (g.observeBytes ⟨q.toBytes.data.toList.toArray⟩).sampleExt5Aux 64 =
      (next,some zeta)) :
    ExecLeadsP prog pubIo hop3Cdhz25ProdConfig.memSize tape 8082 8089
      (fun s => s.mem Ram.SP = cell sp ∧ NextRestart.Collecting tape s.mem g 5 q.toBytes.data.toList ∧
        8*(handle s.mem+16640)+8 < Goldilocks.order)
      (fun s u => Drawn tape s.mem u.mem next zeta sp) := by
  intro f s pc ⟨ss,live,room⟩ run
  have pending : q.toBytes.data.toList ≠ [] := by
    intro empty
    have len := Digest64.toBytes_length q
    rw [empty,List.length_nil] at len
    omega
  obtain ⟨j,p,hj,ht,pp,⟨ra,mp⟩,rp⟩ := LookupCalls.call_sample rom.draw f s pc trivial run
  obtain ⟨k,v,hk,hv,pv,⟨sv,val,after,count,cost,kept⟩,rv⟩ :=
    ProductionRom.sample_next (c := g) (ret := 8083) (r := 5) rom.sample lo hi
      (by decide) (by decide) pending sample j p pp
      (by dsimp only; rw [mp]; exact ⟨ra,ss,live,room⟩) rp
  rw [mp] at cost kept
  obtain ⟨l,w,hl,hw,pw,mw,rw'⟩ :=
    LookupCalls.exec_move (by decide) (by decide) rom.save k v pv trivial rv
  rw [val] at mw
  have pass (b : Nat) (h : b ≠ Hop3ProdRam.zeta) : w.mem b = v.mem b := by rw [mw,memWrite_ne h]
  refine ⟨l,w,by omega,by omega,pw,⟨(pass _ (by decide)).trans sv,by rw [mw,memWrite_same],
    NextRestart.keep_draw after ?_,count,?_,?_⟩,rw'⟩
  · intro b _ hb
    exact pass b (by unfold Hop3ProdRam.zeta; omega)
  · unfold handle
    rw [pass _ (by decide)]
    exact cost
  · rintro b ⟨hb,ne⟩
    apply (pass _ ne).trans
    apply kept
    unfold Sample.extFrame Ram.CALL_STACK_BASE
    unfold VkSaved Ram.CONST_ONE at hb
    omega

def Outcome (prog : Array VmInstr) (pubIo : PubIoMap) (tape : VmTape)
    (fuel : Nat) (s : VmState) (sp : Nat) (c : V7Challenger) (pins : Pins.Batch)
    (d : Digest64) (vs : List GoldilocksExt5) (q : Digest64) (a : GoldilocksExt5) : Prop :=
  let state := input c pins d vs q
  Alpha.Exhausted state ∨
    ∃ (next : V7Challenger) (zeta : GoldilocksExt5) (k : Nat) (u : VmState),
      state.inner.sampleExt5Aux 64 = (next,some zeta) ∧
      v7BatchChallenger.sampleExt state = (zeta,⟨next,true⟩) ∧ Agrees c pins d vs q a zeta next ∧
      k < fuel ∧ s.step < u.step ∧ u.pc = 8089 ∧ Drawn tape s.mem u.mem next zeta sp ∧
      runMicroVmFuel prog pubIo hop3Cdhz25ProdConfig.memSize tape k u = some true

theorem draw (rom : Quotient.Checked prog) (lo : 10 ≤ sp) (hi : sp+9 < 42)
    (pc : s.pc = 8082) (ss : s.mem Ram.SP = cell sp)
    (live : NextRestart.Collecting tape s.mem g 5 q.toBytes.data.toList)
    (alpha : v7BatchChallenger.sampleExt (Alpha.input c pins d vs) = (a,⟨g,true⟩))
    (room : 8*(handle s.mem+16640)+8 < Goldilocks.order)
    (run : runMicroVmFuel prog pubIo hop3Cdhz25ProdConfig.memSize tape fuel s = some true) :
    Outcome prog pubIo tape fuel s sp c pins d vs q a := by
  have eq := observed q alpha
  have good : (input c pins d vs q).ok = true := by rw [eq]
  rcases sample_cases _ good with ⟨next,zeta,sample,installed⟩ | fail
  · have normalized := sample
    rw [eq] at normalized
    obtain ⟨k,u,hk,hu,pu,stored,ru⟩ := exec_draw (g := g) (q := q)
      (next := next) (zeta := zeta) rom lo hi normalized fuel s pc ⟨ss,live,room⟩ run
    exact .inr ⟨next,zeta,k,u,sample,installed,agrees alpha installed,hk,hu,pu,stored,ru⟩
  · exact .inl fail

end Zeta

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.Zeta.observed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Zeta.observed

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.Zeta.agrees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Zeta.agrees

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.Zeta.exec_draw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Zeta.exec_draw

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.Zeta.draw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Zeta.draw

end Cryptix.CertiWHIR.Exec.Hop3Rom

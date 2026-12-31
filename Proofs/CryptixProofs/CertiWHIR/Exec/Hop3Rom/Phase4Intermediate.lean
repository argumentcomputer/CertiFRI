import CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase4IntermediateStep

/-! # The full intermediate accumulator loop

The witness values are indexed by the strictly increasing steps on the
accepting tape at which the installed reader executed. The same list
indexes RAM and the ordered byte stream passed to the alpha sampler.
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

variable {prog : Array VmInstr} {pubIo : PubIoMap} {memSize : Nat} {tape : VmTape}
  {sp i n : Nat} {g : V7Challenger} {seen : List UInt8} {m u : Mem} {steps : List Nat}

namespace Intermediate

def values (tape : VmTape) (steps : List Nat) : List GoldilocksExt5 :=
  steps.map tape.witExt5

def bytes (tape : VmTape) (steps : List Nat) := (values tape steps).flatMap ExtSlow.bytes

/-- The target addresses use active positions, with no gaps for inactive IDs. -/
def Stored (tape : VmTape) (m : Mem) (i : Nat) (steps : List Nat) : Prop :=
  ∀ j k, steps[j]? = some k → m (Hop3ProdRam.shardInterm+(i+j)) = tape.witExt5 k

theorem Stored.keep (data : Stored tape m i steps)
    (same : ∀ a, Hop3ProdRam.shardInterm ≤ a → u a = m a) : Stored tape u i steps := by
  intro j k hk
  rw [same _ (Nat.le_add_right _ _),data j k hk]

private theorem Stored.cons {k : Nat}
    (head : m (Hop3ProdRam.shardInterm+i) = tape.witExt5 k)
    (tail : Stored tape m (i+1) steps) : Stored tape m i (k::steps) := by
  intro j r h
  cases j with
  | zero =>
    have eq : k = r := Option.some.inj h
    subst r
    exact head
  | succ j =>
    rw [show i+j.succ = i+1+j by omega]
    exact tail j r h

structure Result (tape : VmTape) (s u : VmState) (g : V7Challenger)
    (seen : List UInt8) (sp i n : Nat) (steps : List Nat) : Prop where
  length : steps.length = n-i
  ordered : steps.Pairwise (· < ·)
  withinRun : ∀ k ∈ steps, s.step < k ∧ k < u.step
  stored : Stored tape u.mem i steps
  stack : u.mem Ram.SP = cell sp
  counter : u.mem (t 3) = cell n
  stream : NextRestart.Collecting tape u.mem g 4 (seen ++ bytes tape steps)
  handles : handle u.mem ≤ handle s.mem + 1040*(n-i)
  same : MemAgreeOn (frame i) s.mem u.mem

private theorem frame_next {a : Nat} (h : frame i a) : frame (i+1) a := by
  obtain ⟨ha,n3,n4,region⟩ := h
  exact ⟨ha,n3,n4,by omega⟩

private theorem here (i : Nat) : frame (i+1) (Hop3ProdRam.shardInterm+i) := by
  unfold frame VkSaved StdRam.APP_BASE t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.shardInterm
  omega

private theorem exec_loop (rom : Checked prog) (lo : 10 ≤ sp) (hi : sp+6 < 42)
    (cap : n ≤ 32) (rem : Nat) (eq : i+rem = n) (size : 72+seen.length+40*rem < 2^32) :
    ExecLeadsP prog pubIo memSize tape 8021 8061
      (fun s => s.mem Ram.SP = cell sp ∧ s.mem (t 3) = cell i ∧ s.mem (t 1) = cell n ∧
        NextRestart.Collecting tape s.mem g 4 seen ∧
        8*(handle s.mem+1040*rem)+8 < Goldilocks.order)
      (fun s u => ∃ steps : List Nat, Result tape s u g seen sp i n steps) := by
  induction rem generalizing i seen with
  | zero =>
    intro f s pc ⟨ss,idx,num,live,_⟩ run
    have full : i = n := eq
    subst i
    obtain ⟨k,v,hk,hv,pv,mv,rv⟩ := exec_test rom le_rfl cap f s pc ⟨idx,num⟩ run
    rw [ite_eq_left rfl] at pv
    refine ⟨k,v,hk,hv,pv,⟨[],by simp,by simp,by simp,?_,mv ▸ ss,mv ▸ idx,?_,?_,?_⟩,rv⟩
    · simp [Stored]
    · simpa only [mv,bytes,values,List.map_nil,List.flatMap_nil,List.append_nil] using
        (show NextRestart.Collecting tape s.mem g 4 seen from live)
    · simp [mv]
    · rw [mv]; exact memAgreeOn_refl
  | succ r ih =>
    intro f s pc ⟨ss,idx,num,live,room⟩ run
    have lt : i < n := by omega
    obtain ⟨j,p,hj,ht,pp,mp,rp⟩ := exec_test rom lt.le cap f s pc ⟨idx,num⟩ run
    rw [ite_eq_right lt.ne] at pp
    obtain ⟨k,v,hk,hv,pv,⟨sv,next,stored,observed,cost,kept⟩,rv⟩ :=
      exec_step (g := g) (seen := seen) rom lo hi (lt.trans_le cap) (by omega) j p pp
        (by dsimp only; rw [mp]; exact ⟨ss,idx,live,by omega⟩) rp
    rw [mp] at cost kept
    have count : v.mem (t 1) = cell n :=
      (kept _ (by unfold frame VkSaved t Hop3ProdRam.t Hop3ProdRam.tBase StdRam.APP_BASE
                    Hop3ProdRam.shardInterm; omega)).trans num
    obtain ⟨l,w,hl,hw,pw,⟨tail,rest⟩,rw'⟩ :=
      ih (i := i+1) (seen := seen ++ ExtSlow.bytes (tape.witExt5 p.step)) (by omega)
        (by rw [List.length_append,ExtSlow.bytes_length]; omega) k v pv
        ⟨sv,next,count,observed,by omega⟩ rv
    have first : w.mem (Hop3ProdRam.shardInterm+i) = tape.witExt5 p.step :=
      (rest.same _ (here i)).trans stored
    refine ⟨l,w,by omega,by omega,pw,⟨p.step::tail,?_,?_,?_,
      Stored.cons first rest.stored,rest.stack,rest.counter,?_,?_,?_⟩,rw'⟩
    · rw [List.length_cons,rest.length]; omega
    · exact List.pairwise_cons.mpr ⟨fun k h => hv.trans (rest.withinRun k h).1,rest.ordered⟩
    · intro k h
      rcases List.mem_cons.mp h with h | h
      · subst k; exact ⟨ht,hv.trans hw⟩
      · have := rest.withinRun k h
        omega
    · have stream := rest.stream
      simp only [bytes,values,List.map_cons,List.flatMap_cons,List.append_assoc] at stream ⊢
      exact stream
    · have := rest.handles
      omega
    · intro a ha
      exact (rest.same _ (frame_next ha)).trans (kept _ ha)

/-- Reset the active-position counter and execute all reads before sampling. -/
theorem exec_all (rom : Checked prog) (lo : 10 ≤ sp) (hi : sp+6 < 42)
    (cap : n ≤ 32) (size : 72+seen.length+40*n < 2^32) :
    ExecLeadsP prog pubIo memSize tape 8015 8061
      (fun s => s.mem Ram.SP = cell sp ∧ s.mem (t 1) = cell n ∧
        NextRestart.Collecting tape s.mem g 4 seen ∧
        8*(handle s.mem+1040*n)+8 < Goldilocks.order)
      (fun s u => ∃ steps : List Nat, Result tape s u g seen sp 0 n steps) := by
  intro f s pc ⟨ss,num,live,room⟩ run
  obtain ⟨j,p,hj,ht,pp,mp,rp⟩ := exec_reset rom f s pc trivial run
  have low (a : Nat) (ha : a < t 3) : p.mem a = s.mem a := by rw [mp,memWrite_ne ha.ne]
  have state := NextRestart.congr live (m' := p.mem) (fun a _ h => low a (h.trans_lt (by decide)))
  have equal : handle p.mem = handle s.mem := by unfold handle; rw [low _ (by decide)]
  obtain ⟨k,v,hk,hv,pv,⟨steps,res⟩,rv⟩ :=
    exec_loop (i := 0) (g := g) rom lo hi cap n (Nat.zero_add _) size j p pp
      ⟨(low _ (by decide)).trans ss,by rw [mp,memWrite_same],
        (low _ (by decide)).trans num,state,by rw [equal]; exact room⟩ rp
  refine ⟨k,v,hk.trans hj,ht.trans hv,pv,⟨steps,res.length,res.ordered,?_,
    res.stored,res.stack,res.counter,res.stream,?_,?_⟩,rv⟩
  · intro a ha
    exact ⟨ht.trans (res.withinRun a ha).1,(res.withinRun a ha).2⟩
  · rw [← equal]
    exact res.handles
  · intro a ha
    rw [res.same _ ha,mp,memWrite_ne ha.2.1]

end Intermediate

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.Intermediate.Stored.keep' depends on axioms: [propext, Classical.choice] -/
#guard_msgs (whitespace := lax) in
#print axioms Intermediate.Stored.keep

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.Intermediate.exec_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Intermediate.exec_all

end Cryptix.CertiWHIR.Exec.Hop3Rom

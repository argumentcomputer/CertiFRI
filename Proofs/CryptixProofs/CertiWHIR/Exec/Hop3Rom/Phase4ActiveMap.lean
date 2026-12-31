import CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase4ActiveStep

/-! # The active-circuit tables in verifier order

After the loop, the forward table lists exactly the filtered circuit IDs
used by the pinned verifier. Its inverse recovers each position and
uses the inactive sentinel on the complement. The same result applies
to any of the eight header slices.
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
  {ci pos base : Nat} {m u : Mem} {bits : Array Bool}

namespace ActiveMap

def frame (a : Nat) := a ≠ t 1 ∧ a ≠ t 3 ∧ a ≠ t 4 ∧
  (a < Hop3ProdRam.shardActCi ∨ Hop3ProdRam.shardInterm ≤ a)

private theorem preserve {a : Nat} (cc : ci < 32) (cp : pos < 32) (h : frame a) :
    untouched ci pos a := by
  obtain ⟨n1,n3,n4,safe⟩ := h
  unfold Hop3ProdRam.shardActCi Hop3ProdRam.shardInterm at safe
  exact ⟨n1,n3,n4,by unfold Hop3ProdRam.ciActPos; omega,by unfold Hop3ProdRam.shardActCi; omega⟩

private theorem earlier {i : Nat} (h : i < ci) (cp : pos < 32) :
    untouched ci pos (Hop3ProdRam.ciActPos+i) := by
  unfold untouched t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.ciActPos Hop3ProdRam.shardActCi
  omega

private theorem saved {j : Nat} (h : j < pos) (cp : pos < 32) :
    untouched ci pos (Hop3ProdRam.shardActCi+j) := by
  unfold untouched t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.ciActPos Hop3ProdRam.shardActCi
  omega

/-- The RAM read by the loop. `base` is the shard's offset in the rectangular bitmap. -/
structure Inputs (m : Mem) (base : Nat) (bits : Array Bool) : Prop where
  count : m Hop3ProdRam.nCirc = cell bits.size
  offset : m (t 2) = cell base
  flags : ∀ i, i < bits.size →
    m (Hop3ProdRam.hdrActive+base+i) = cell (if bits.getD i false then 1 else 0)
  cap : bits.size ≤ Hop3ProdRam.maxCirc
  fit : base+bits.size ≤ 256

private theorem Inputs.keep (data : Inputs m base bits) (same : MemAgreeOn frame m u) :
    Inputs u base bits := by
  refine ⟨(same _ (by unfold frame; decide)).trans data.count,
    (same _ (by unfold frame; decide)).trans data.offset,?_,data.cap,data.fit⟩
  intro j hj
  have safe : frame (Hop3ProdRam.hdrActive+base+j) := by
    have cap := data.fit
    unfold frame t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.hdrActive Hop3ProdRam.shardActCi
    omega
  exact (same _ safe).trans (data.flags j hj)

private def through (bits : Array Bool) (ci : Nat) :=
  (List.range ci).filter (fun k => bits.getD k false)

private theorem length_le (bits : Array Bool) (ci : Nat) : (through bits ci).length ≤ ci :=
  (List.length_filter_le _ _).trans_eq List.length_range

/-- Both tables are indexed from zero. The inverse is also specified for
every inactive ID, including consecutive or trailing inactive circuits. -/
structure Tables (m : Mem) (bits : Array Bool) (ci : Nat) (ids : List Nat) : Prop where
  circuit : m (t 3) = cell ci
  position : m (t 1) = cell ids.length
  paired : ∀ j k, ids[j]? = some k →
    m (Hop3ProdRam.shardActCi+j) = cell k ∧ m (Hop3ProdRam.ciActPos+k) = cell j
  inactive : ∀ k, k < ci → bits.getD k false = false →
    m (Hop3ProdRam.ciActPos+k) = cell absent

private theorem extend (cap : ci < 32)
    (old : Tables m bits ci (through bits ci))
    (step : Step m u ci (through bits ci).length (bits.getD ci false)) :
    Tables u bits (ci+1) (through bits (ci+1)) := by
  have cp := (length_le bits ci).trans_lt cap
  have prev (j k : Nat) (hj : (through bits ci)[j]? = some k) :
      u (Hop3ProdRam.shardActCi+j) = cell k ∧ u (Hop3ProdRam.ciActPos+k) = cell j := by
    obtain ⟨lim,eq⟩ := List.getElem?_eq_some_iff.mp hj
    have member : k ∈ through bits ci := eq ▸ List.getElem_mem lim
    have h : k < ci := List.mem_range.mp (List.mem_filter.mp member).1
    exact ⟨(step.same _ (saved lim cp)).trans (old.paired j k hj).1,
      (step.same _ (earlier h cp)).trans (old.paired j k hj).2⟩
  have add : through bits (ci+1) =
      if bits.getD ci false then through bits ci ++ [ci] else through bits ci := by
    unfold through
    rw [List.range_succ,List.filter_append,List.filter_cons,List.filter_nil]
    cases bits.getD ci false <;> simp
  refine ⟨step.circuit,?_,?_,?_⟩
  · rw [add,step.position]
    cases bits.getD ci false <;> simp
  · intro j k hj
    rw [add] at hj
    split at hj
    next yes =>
      by_cases h : j < (through bits ci).length
      · rw [List.getElem?_append_left h] at hj
        exact prev j k hj
      · have near := (List.getElem?_eq_some_iff.mp hj).choose
        rw [List.length_append,List.length_singleton] at near
        have last : j = (through bits ci).length := by omega
        rw [List.getElem?_append_right (le_of_not_gt h),last,Nat.sub_self] at hj
        have eq : ci = k := Option.some.inj hj
        subst k
        rw [last]
        exact ⟨step.forward yes,by rw [step.inverse,ite_eq_left yes]⟩
    next => exact prev j k hj
  · intro k hk no
    by_cases last : k = ci
    · subst k
      rw [step.inverse,no]; rfl
    · have lt : k < ci := by omega
      exact (step.same _ (earlier lt cp)).trans (old.inactive k lt no)

private theorem exec_loop (rom : Checked prog) (rem : Nat) (left : ci+rem = bits.size) :
    ExecLeadsP prog pubIo memSize tape 7909 8001
      (fun s => Inputs s.mem base bits ∧ Tables s.mem bits ci (through bits ci))
      (fun s u => Tables u.mem bits bits.size (Cryptix.CertiFRI.Stark.activeIndices bits) ∧
        MemAgreeOn frame s.mem u.mem) := by
  induction rem generalizing ci with
  | zero =>
    intro f s pc ⟨data,old⟩ run
    have full : ci = bits.size := left
    subst ci
    obtain ⟨j,p,hj,ht,pp,mp,rp⟩ :=
      exec_test rom le_rfl data.cap f s pc ⟨old.circuit,data.count⟩ run
    rw [ite_eq_left rfl] at pp
    exact ⟨j,p,hj,ht,pp,by dsimp only; rw [mp]; exact ⟨old,memAgreeOn_refl⟩,rp⟩
  | succ r ih =>
    intro f s pc ⟨data,old⟩ run
    have lt : ci < bits.size := by omega
    have bound : base+ci < 256 := by have := data.fit; omega
    have cc : ci < 32 := lt.trans_le data.cap
    have cp := (length_le bits ci).trans_lt cc
    obtain ⟨j,p,hj,ht,pp,mp,rp⟩ :=
      exec_test rom lt.le data.cap f s pc ⟨old.circuit,data.count⟩ run
    rw [ite_eq_right lt.ne] at pp
    obtain ⟨k,v,hk,hv,pv,step,rv⟩ :=
      exec_step (active := bits.getD ci false) rom bound cp cc j p pp
        (by dsimp only; rw [mp]; exact ⟨old.position,data.offset,old.circuit,data.flags ci lt⟩) rp
    rw [mp] at step
    have kept : MemAgreeOn frame s.mem v.mem := fun a ha => step.same _ (preserve cc cp ha)
    obtain ⟨d,q,hd,hq,pq,⟨done,pass⟩,rq⟩ :=
      ih (ci := ci+1) (by omega) k v pv ⟨data.keep kept,extend cc old step⟩ rv
    exact ⟨d,q,by omega,by omega,pq,⟨done,memAgreeOn_trans kept pass⟩,rq⟩

/-- Execute the entire loop up to the next digest read. All table entries
are tied to the verifier's own list of active circuits. -/
theorem exec_map (rom : Checked prog) :
    ExecLeadsP prog pubIo memSize tape 7909 8001
      (fun s => Inputs s.mem base bits ∧ s.mem (t 1) = cell 0 ∧ s.mem (t 3) = cell 0)
      (fun s u => Tables u.mem bits bits.size (Cryptix.CertiFRI.Stark.activeIndices bits) ∧
        MemAgreeOn frame s.mem u.mem) := by
  intro f s pc ⟨data,pos,ci⟩ run
  exact exec_loop (ci := 0) (base := base) (bits := bits) rom bits.size (Nat.zero_add _)
    f s pc ⟨data,ci,pos,by simp [through],by simp⟩ run

end ActiveMap

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.ActiveMap.exec_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ActiveMap.exec_map

end Cryptix.CertiWHIR.Exec.Hop3Rom

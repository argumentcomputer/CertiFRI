import CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase1ParseCore
import CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3ClaimFold

/-! # The shard-indexed claim accumulator array

Each shard loads its own saved row interval and starts its sum at zero.
The counter and index stores are checked through both nested loops.
Every completed accumulator remains intact while later shards execute.
-/

set_option autoImplicit false
set_option maxRecDepth 8192

namespace Cryptix.CertiWHIR.Exec.Hop3Rom

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7
open Cryptix.CertiWHIR.Hop4Air Cryptix.CertiWHIR.Hop3Air
open Cryptix.CertiWHIR.Exec.Ext5AirSound Cryptix.CertiWHIR.Exec.Hop4AirSound
open ProductionRom (checkAt checkAt_iff)
open MessageAcc (t callFrame call_app call_one)
open NextRestart (Mem cell handle)
open private Messages.exec_test Messages.exec_read Messages.exec_advance
  from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3Messages
open private Initialize.exec_set from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3Init

variable {prog : Array VmInstr} {pubIo : PubIoMap} {memSize : Nat} {tape : VmTape}
  {sp i j c v : Nat} {x y : GoldilocksExt5} {xs : Array (Array Goldilocks)}
  {m u : Mem}
  {hs : Array (ShardHeader Goldilocks Digest64)}

namespace ClaimAcc

def baseFrame (sp a : Nat) :=
  callFrame sp a ∧ ¬ (t 0 ≤ a ∧ a < t 6)

def frame (sp a : Nat) :=
  baseFrame sp a ∧ ¬ (Hop3ProdRam.hdrShardAcc ≤ a ∧ a < Hop3ProdRam.claimsOff)

theorem app {a : Nat} (hi : sp+1 < 42) (ha : StdRam.APP_BASE ≤ a)
    (scratch : ¬ (t 0 ≤ a ∧ a < t 6))
    (outputs : ¬ (Hop3ProdRam.hdrShardAcc ≤ a ∧ a < Hop3ProdRam.claimsOff)) :
    frame sp a :=
  ⟨⟨call_app hi ha,scratch⟩,outputs⟩

theorem high {a : Nat} (hi : sp+1 < 42) (low : Hop3ProdRam.claimsOff ≤ a) : frame sp a := by
  unfold Hop3ProdRam.claimsOff at low
  exact app hi (by unfold StdRam.APP_BASE; omega)
    (by unfold t Hop3ProdRam.t Hop3ProdRam.tBase; omega)
    (by unfold Hop3ProdRam.claimsOff; omega)

theorem keep_one (hi : sp+1 < 42) : frame sp Ram.CONST_ONE :=
  ⟨⟨call_one hi,by decide⟩,by decide⟩

structure Inputs (m : Mem) (hs : Array (ShardHeader Goldilocks Digest64))
    (x y : GoldilocksExt5) : Prop where
  count : m Hop3ProdRam.nShards = cell hs.size
  data : Hop3Phase2ClaimsAt m hs
  beta : m Hop3ProdRam.beta = x
  gamma : m Hop3ProdRam.gamma = y
  one : m Ram.CONST_ONE = GoldilocksExt5.one

theorem Inputs.keep (data : Inputs m hs x y) (hi : sp+1 < 42)
    (same : MemAgreeOn (frame sp) m u) : Inputs u hs x y := by
  refine ⟨(same _ (app hi (by decide) (by decide) (by decide))).trans data.count,
    data.data.congr ?_,(same _ (app hi (by decide) (by decide) (by decide))).trans data.beta,
    (same _ (app hi (by decide) (by decide) (by decide))).trans data.gamma,
    (same _ (keep_one hi)).trans data.one⟩
  intro a ha
  exact same a (high hi ha.1)

/-- Every slot below `n` agrees with both the validity flag and value
returned by the installed verifier for that header's claims. -/
def Results (m : Mem) (hs : Array (ShardHeader Goldilocks Digest64))
    (x y : GoldilocksExt5) (n : Nat) :=
  ∀ i, i < n → ∀ h : i < hs.size,
    claimsAccumulator x y (hs[i]'h).claims = (true,m (Hop3ProdRam.hdrShardAcc+i))

private theorem exec_begin (rom : Checked prog) (bound : j < 8) :
    ExecLeadsP prog pubIo memSize tape 7701 7734
      (fun s => s.mem (t 0) = cell j ∧ s.mem (Hop3ProdRam.claimsOff+j) = cell c ∧
        s.mem (Hop3ProdRam.claimsCnt+j) = cell xs.size)
      (fun s u => u.mem (t 1) = GoldilocksExt5.zero ∧ u.mem (t 2) = cell c ∧
        u.mem (t 3) = cell xs.size ∧ u.mem (t 4) = cell 0 ∧
        MemAgreeOn (fun a => ¬ (t 1 ≤ a ∧ a < t 5)) s.mem u.mem) := by
  obtain ⟨clear,c1⟩ := codeAt_split rom.beginShard (n := 5) rfl
  obtain ⟨off,c2⟩ := codeAt_split c1 (n := 11) rfl
  obtain ⟨len,zero⟩ := codeAt_split c2 (n := 11) rfl
  intro f s hp ⟨idx,ptr,num⟩ run
  obtain ⟨g,r,hg,hr,pr,mr,rr⟩ :=
    MessageFp.exec_clear (a := t 1) (by decide) clear f s hp trivial run
  obtain ⟨h,q,hh,hq,pq,mq,rq⟩ :=
    Messages.exec_read (val := Goldilocks.ofNat c) (i := j) (by decide) (by decide)
      (by rw [gl_order_val]; unfold Hop3ProdRam.claimsOff; omega) off g r pr
      ⟨by rw [mr,memWrite_ne (by decide),idx],
        by rw [mr,memWrite_ne (by unfold t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.claimsOff; omega),ptr]⟩ rr
  obtain ⟨k,w,hk,hw,pw,mw,rw'⟩ :=
    Messages.exec_read (val := Goldilocks.ofNat xs.size) (i := j) (by decide) (by decide)
      (by rw [gl_order_val]; unfold Hop3ProdRam.claimsCnt; omega) len h q pq
      ⟨by rw [mq,memWrite_ne (by decide),mr,memWrite_ne (by decide),idx],
        by rw [mq,memWrite_ne (by unfold t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.claimsCnt; omega),
             mr,memWrite_ne (by unfold t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.claimsCnt; omega),num]⟩ rq
  obtain ⟨l,z,hl,hz,pz,⟨mz,_⟩,rz⟩ :=
    Initialize.exec_set (a := t 4) (v := 0) (by decide) zero k w pw trivial rw'
  refine ⟨l,z,by omega,by omega,pz,⟨?_,?_,?_,?_,?_⟩,rz⟩
  · rw [mz,memWrite_ne (by decide),mw,memWrite_ne (by decide),mq,memWrite_ne (by decide),
      mr,memWrite_same]
  · rw [mz,memWrite_ne (by decide),mw,memWrite_ne (by decide),mq,memWrite_same]
  · rw [mz,memWrite_ne (by decide),mw,memWrite_same]
  · rw [mz,memWrite_same]
  · intro a ha
    change ¬ (t 1 ≤ a ∧ a < t 5) at ha
    unfold t Hop3ProdRam.t at ha
    rw [mz,memWrite_ne (by unfold t Hop3ProdRam.t; omega),
      mw,memWrite_ne (by unfold t Hop3ProdRam.t; omega),
      mq,memWrite_ne (by unfold t Hop3ProdRam.t; omega),
      mr,memWrite_ne (by unfold t Hop3ProdRam.t; omega)]

private theorem exec_store (rom : Checked prog) (bound : j < 8) :
    ExecLeadsP prog pubIo memSize tape 7805 7693 (fun s => s.mem (t 0) = cell j)
      (fun s u => u.mem = memWrite
        (memWrite s.mem (Hop3ProdRam.hdrShardAcc+j) (s.mem (t 1))) (t 0) (cell (j+1))) := by
  intro fuel s hp idx run
  have addr : (s.mem (t 0)).c0.toNat + Hop3ProdRam.hdrShardAcc = Hop3ProdRam.hdrShardAcc+j := by
    rw [idx]
    change (Goldilocks.ofNat j).toNat + _ = _
    rw [gl_toNat_ofNat_of_lt (by rw [gl_order_val]; omega),Nat.add_comm]
  obtain ⟨f,r,hf,hr,pr,⟨_,mr,_⟩,rr⟩ :=
    exec_emitStoreIdxFrom (by decide) (by decide) rom.store fuel s hp
      (by dsimp only; rw [addr,gl_order_val]; unfold Hop3ProdRam.hdrShardAcc; omega) run
  rw [addr] at mr
  obtain ⟨g,u,hg,hu,pu,mu,ru⟩ :=
    Messages.exec_advance (i := j) (by decide) (by decide) rom.next f r pr
      (by dsimp only; rw [mr,memWrite_ne
        (by unfold t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.hdrShardAcc; omega),idx]) rr
  exact ⟨g,u,hg.trans hf,hr.trans hu,pu,by dsimp only; rw [mu,mr],ru⟩

private theorem exec_shard (rom : Checked prog) (lo : 10 ≤ sp) (hi : sp+1 < 42)
    (lt : j < hs.size) :
    ExecLeadsP prog pubIo memSize tape 7701 7693
      (fun s => s.mem Ram.SP = cell sp ∧ s.mem (t 0) = cell j ∧
        Inputs s.mem hs x y ∧ Results s.mem hs x y j)
      (fun s u => u.mem Ram.SP = cell sp ∧ u.mem (t 0) = cell (j+1) ∧
        Results u.mem hs x y (j+1) ∧ MemAgreeOn (frame sp) s.mem u.mem) := by
  intro fuel s hp ⟨ss,idx,input,prior⟩ run
  obtain ⟨c,v,cb,vb,ptr,num,slices⟩ := input.data.cells j lt
  have bound := lt.trans_le input.data.shards_le
  obtain ⟨f,r,hf,hr,pr,⟨zero,start,count,index,keep⟩,rr⟩ :=
    exec_begin (c := c) (xs := hs[j].claims) rom bound fuel s hp ⟨idx,ptr,num⟩ run
  have rows : Rows r.mem hs[j].claims c v x y := by
    refine ⟨start,count,slices.congr ?_,(keep _ (by decide)).trans input.beta,
      (keep _ (by decide)).trans input.gamma,(keep _ (by decide)).trans input.one⟩
    intro a ha
    apply keep
    unfold t Hop3ProdRam.t Hop3ProdRam.tBase
    unfold claimSliceRange Hop3ProdRam.claimArgoff Hop3ProdRam.claimArglen Hop3ProdRam.claimVals at ha
    omega
  obtain ⟨g,u,hg,hu,pu,⟨su,acc,stable⟩,ru⟩ :=
    exec_rows (x := x) (y := y) rom lo hi cb vb f r pr
      ⟨(keep _ (by decide)).trans ss,index,zero,rows⟩ rr
  have returned : u.mem (t 0) = cell j :=
    (stable _ (row_app hi (by decide) (by decide))).trans ((keep _ (by decide)).trans idx)
  obtain ⟨h,q,hh,hq,pq,mq,rq⟩ := exec_store rom bound g u pu returned ru
  have same (a : Nat) (safe : baseFrame sp a) (ne : a ≠ Hop3ProdRam.hdrShardAcc+j) :
      q.mem a = s.mem a := by
    obtain ⟨base,outside⟩ := safe
    unfold t Hop3ProdRam.t at outside
    rw [mq,memWrite_ne (by unfold t Hop3ProdRam.t; omega),memWrite_ne ne,
      stable _ ⟨base,by unfold t Hop3ProdRam.t; omega,by unfold t Hop3ProdRam.t; omega,
        by unfold t Hop3ProdRam.t; omega⟩,
      keep _ (by unfold t Hop3ProdRam.t; omega)]
  refine ⟨h,q,by omega,by omega,pq,⟨?_,?_,?_,?_⟩,rq⟩
  · rw [mq,memWrite_ne (by decide),memWrite_ne
      (by unfold Ram.SP Hop3ProdRam.hdrShardAcc; omega),su]
  · rw [mq,memWrite_same]
  · intro i lt' valid
    by_cases last : i = j
    · subst i
      rw [mq,memWrite_ne (by unfold t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.hdrShardAcc; omega),
        memWrite_same]
      exact acc
    · rw [same _ ⟨call_app hi (by unfold StdRam.APP_BASE Hop3ProdRam.hdrShardAcc; omega),
          by unfold t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.hdrShardAcc; omega⟩ (by omega)]
      exact prior i (by omega) valid
  · intro a ha
    exact same _ ha.1 (by
      have h := ha.2
      unfold Hop3ProdRam.hdrShardAcc Hop3ProdRam.claimsOff at *
      omega)

private theorem exec_loop (rom : Checked prog) (lo : 10 ≤ sp) (hi : sp+1 < 42)
    (rem : Nat) (left : j + rem = hs.size) :
    ExecLeadsP prog pubIo memSize tape 7693 7826
      (fun s => s.mem Ram.SP = cell sp ∧ s.mem (t 0) = cell j ∧
        Inputs s.mem hs x y ∧ Results s.mem hs x y j)
      (fun s u => u.mem Ram.SP = cell sp ∧ u.mem (t 0) = cell hs.size ∧
        Results u.mem hs x y hs.size ∧ MemAgreeOn (frame sp) s.mem u.mem) := by
  induction rem generalizing j with
  | zero =>
    intro f s hp ⟨ss,idx,input,prior⟩ run
    have done : j = hs.size := left
    subst j
    have cap : hs.size < Goldilocks.order := input.data.shards_le.trans_lt (by decide)
    obtain ⟨g,u,hg,hu,pu,mu,ru⟩ :=
      Messages.exec_test (by decide) (by decide) (by decide) rom.guard le_rfl cap
        f s hp ⟨idx,input.count⟩ run
    rw [ite_eq_left rfl] at pu
    refine ⟨g,u,hg,hu,pu,?_,ru⟩
    dsimp only
    rw [mu]
    exact ⟨ss,idx,prior,memAgreeOn_refl⟩
  | succ rem ih =>
    intro f s hp ⟨ss,idx,input,prior⟩ run
    have cap : hs.size < Goldilocks.order := input.data.shards_le.trans_lt (by decide)
    have lt : j < hs.size := by omega
    obtain ⟨g,r,hg,hr,pr,mr,rr⟩ :=
      Messages.exec_test (by decide) (by decide) (by decide) rom.guard lt.le cap
        f s hp ⟨idx,input.count⟩ run
    rw [ite_eq_right lt.ne] at pr
    obtain ⟨a,u,ha,hu,pu,⟨su,index,more,keep⟩,ru⟩ :=
      exec_shard (x := x) (y := y) rom lo hi lt g r pr
        (by dsimp only; rw [mr]; exact ⟨ss,idx,input,prior⟩) rr
    rw [mr] at keep
    obtain ⟨k,w,hk,hw,pw,⟨sw,last,result,stable⟩,rw'⟩ :=
      ih (j := j+1) (by omega) a u pu ⟨su,index,input.keep hi keep,more⟩ ru
    exact ⟨k,w,by omega,by omega,pw,⟨sw,last,result,memAgreeOn_trans keep stable⟩,rw'⟩

/-- The full claims block starts its own shard counter and produces
one checked sum for each shard. Memory outside its footprint survives. -/
theorem exec_accumulate (rom : Checked prog) (lo : 10 ≤ sp) (hi : sp+1 < 42) :
    ExecLeadsP prog pubIo memSize tape 7687 7826
      (fun s => s.mem Ram.SP = cell sp ∧ Inputs s.mem hs x y)
      (fun s u => u.mem Ram.SP = cell sp ∧ u.mem (t 0) = cell hs.size ∧
        Results u.mem hs x y hs.size ∧ MemAgreeOn (frame sp) s.mem u.mem) := by
  intro f s hp ⟨ss,input⟩ run
  obtain ⟨g,r,hg,hr,pr,⟨mr,_⟩,rr⟩ :=
    Initialize.exec_set (a := t 0) (v := 0) (by decide) rom.zero f s hp trivial run
  have keep : MemAgreeOn (frame sp) s.mem r.mem := by
    intro a ha
    have low := ha.1.2
    unfold t Hop3ProdRam.t at low
    rw [mr,memWrite_ne (by unfold t Hop3ProdRam.t; omega)]
  obtain ⟨k,w,hk,hw,pw,⟨sw,last,result,stable⟩,rw'⟩ :=
    exec_loop (j := 0) (hs := hs) (x := x) (y := y) rom lo hi hs.size (Nat.zero_add _)
      g r pr ⟨by rw [mr,memWrite_ne (by decide),ss],by rw [mr,memWrite_same],
        input.keep hi keep,fun _ bad => False.elim (Nat.not_lt_zero _ bad)⟩ rr
  exact ⟨k,w,hk.trans hg,hr.trans hw,pw,⟨sw,last,result,memAgreeOn_trans keep stable⟩,rw'⟩

end ClaimAcc

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.ClaimAcc.exec_accumulate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ClaimAcc.exec_accumulate

end Cryptix.CertiWHIR.Exec.Hop3Rom

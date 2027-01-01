import CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3MessagePayload

/-! # The installed Hop 3 claim fold for a single shard

The row loop reads the offset and length of each claim, computes its
fingerprint with the lookup challenges, and adds the checked inverse to
the running sum. The postcondition uses the verifier's claimsAccumulator,
including its nonzero-denominator check.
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
open private Messages.test Messages.exec_test Messages.sumTo Messages.exec_sum
  Messages.readTo Messages.advance Messages.exec_advance Messages.zero
  from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3Messages
open private MessageAcc.step
  from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3MessageAccumulator

variable {prog : Array VmInstr} {pubIo : PubIoMap} {memSize : Nat} {tape : VmTape}
  {sp i j c v : Nat} {x y : GoldilocksExt5} {xs : Array (Array Goldilocks)}
  {m u : Mem}

namespace ClaimAcc

def init := MessageFp.clear (t 1) ++ (Messages.readTo Hop3ProdRam.claimsOff (t 0) (t 2) ++
    (Messages.readTo Hop3ProdRam.claimsCnt (t 0) (t 3) ++ Messages.zero (t 4)))

def rowCall := MessageAcc.calls (t 5) Hop3ProdRam.claimArgoff Hop3ProdRam.claimArglen
  Hop3ProdRam.claimVals

def update := emitLoadAbs Ram.RET0 ++ (emitExt5AddAbs (t 1) ++ emitStoreAbs (t 1))

def loop := Messages.test (t 3) (t 4) 7805 ++ (Messages.sumTo (t 2) (t 4) (t 5) ++
  (rowCall ++ (update ++ Messages.advance (t 4) 7734)))

def main := Messages.zero (t 0) ++ (Messages.test Hop3ProdRam.nShards (t 0) 7826 ++
  (init ++ (loop ++ (emitStoreIdxFrom Hop3ProdRam.hdrShardAcc (t 0) (t 1) ++
    Messages.advance (t 0) 7693))))

theorem main_length : main.length = 139 := rfl

structure Checked (prog : Array VmInstr) : Prop where
  message : MessageAcc.Checked prog
  zero : CodeAt prog 7687 (Messages.zero (t 0))
  guard : CodeAt prog 7693 (Messages.test Hop3ProdRam.nShards (t 0) 7826)
  beginShard : CodeAt prog 7701 init
  test : CodeAt prog 7734 (Messages.test (t 3) (t 4) 7805)
  index : CodeAt prog 7742 (Messages.sumTo (t 2) (t 4) (t 5))
  calls : CodeAt prog 7755 rowCall
  add : CodeAt prog 7786 update
  advance : CodeAt prog 7795 (Messages.advance (t 4) 7734)
  store : CodeAt prog 7805 (emitStoreIdxFrom Hop3ProdRam.hdrShardAcc (t 0) (t 1))
  next : CodeAt prog 7816 (Messages.advance (t 0) 7693)

end ClaimAcc

def ProductionRom.checkClaimAccumulator (prog : Array VmInstr) : Bool :=
  ProductionRom.checkMessageAccumulator prog && checkAt prog 7687 ClaimAcc.main

namespace ClaimAcc

theorem checked (ok : ProductionRom.checkClaimAccumulator prog = true) : Checked prog := by
  simp only [ProductionRom.checkClaimAccumulator,Bool.and_eq_true,checkAt_iff] at ok
  obtain ⟨msg,code⟩ := ok
  obtain ⟨zero,c1⟩ := codeAt_split code (n := 6) rfl
  obtain ⟨guard,c2⟩ := codeAt_split c1 (n := 8) rfl
  obtain ⟨start,c3⟩ := codeAt_split c2 (n := 33) rfl
  obtain ⟨inner,c4⟩ := codeAt_split c3 (n := 71) rfl
  obtain ⟨store,next⟩ := codeAt_split c4 (n := 11) rfl
  unfold loop at inner
  obtain ⟨test,c5⟩ := codeAt_split inner (n := 8) rfl
  obtain ⟨index,c6⟩ := codeAt_split c5 (n := 13) rfl
  obtain ⟨calls,c7⟩ := codeAt_split c6 (n := 31) rfl
  obtain ⟨add,advance⟩ := codeAt_split c7 (n := 9) rfl
  exact ⟨MessageAcc.checked msg,zero,guard,start,test,index,calls,add,advance,store,next⟩

/-- The inner loop alters the counter, sum and flattened index in addition
to the two shared subroutines' scratch space. -/
def rowFrame (sp a : Nat) := callFrame sp a ∧ a ≠ t 1 ∧ a ≠ t 4 ∧ a ≠ t 5

theorem row_app {a : Nat} (hi : sp+1 < 42)
    (ha : StdRam.APP_BASE ≤ a) (skip : ¬ (t 1 ≤ a ∧ a < t 6)) : rowFrame sp a := by
  refine ⟨call_app hi ha,?_⟩
  unfold t Hop3ProdRam.t at skip ⊢
  omega

private theorem row_table {a : Nat} (hi : sp+1 < 42)
    (ha : Hop3ProdRam.claimArgoff ≤ a) : rowFrame sp a := by
  unfold Hop3ProdRam.claimArgoff at ha
  exact row_app hi (by unfold StdRam.APP_BASE; omega)
    (by unfold t Hop3ProdRam.t Hop3ProdRam.tBase; omega)

structure Rows (m : Mem) (xs : Array (Array Goldilocks)) (c v : Nat)
    (x y : GoldilocksExt5) : Prop where
  start : m (t 2) = cell c
  count : m (t 3) = cell xs.size
  data : Hop3ClaimSlicesAt m c v xs
  beta : m Hop3ProdRam.beta = x
  gamma : m Hop3ProdRam.gamma = y
  one : m Ram.CONST_ONE = GoldilocksExt5.one

private theorem Rows.keep (r : Rows m xs c v x y) (hi : sp+1 < 42)
    (same : MemAgreeOn (rowFrame sp) m u) : Rows u xs c v x y := by
  refine ⟨(same _ ⟨call_app hi (by decide),by decide,by decide,by decide⟩).trans r.start,
    (same _ ⟨call_app hi (by decide),by decide,by decide,by decide⟩).trans r.count,
    r.data.congr ?_,(same _ (row_app hi (by decide) (by decide))).trans r.beta,
    (same _ (row_app hi (by decide) (by decide))).trans r.gamma,
    (same _ ⟨call_one hi,by decide,by decide,by decide⟩).trans r.one⟩
  intro a ha
  apply same
  apply row_table hi
  unfold claimSliceRange Hop3ProdRam.claimArgoff Hop3ProdRam.claimArglen Hop3ProdRam.claimVals at ha
  unfold Hop3ProdRam.claimArgoff
  omega

private theorem exec_update (rom : Checked prog) :
    ExecLeadsP prog pubIo memSize tape 7786 7795 (fun _ => True)
      (fun s u => u.mem = memWrite s.mem (t 1) ((s.mem (t 1)).add (s.mem Ram.RET0))) := by
  obtain ⟨a,c1⟩ := codeAt_split rom.add (n := 3) rfl
  obtain ⟨b,c2⟩ := codeAt_split c1 (n := 3) rfl
  intro f s hp _ run
  obtain ⟨g,r,hg,hr,pr,er,rr⟩ := exec_emitLoadAbs (by decide) a f s hp trivial run
  obtain ⟨h,q,hh,hq,pq,⟨mq,eq⟩,rq⟩ := MessageFp.exec_add (by decide) b g r pr trivial rr
  obtain ⟨k,w,hk,hw,pw,mw,rw'⟩ := exec_emitStoreAbs (by decide) c2 h q pq trivial rq
  refine ⟨k,w,by omega,by omega,pw,?_,rw'⟩
  rw [mw,eq,mq,er,MessageAcc.comm]

private theorem mul_one_word (z : GoldilocksExt5) :
    z.mul (GoldilocksExt5.embed 1) = z := by
  change z.mul GoldilocksExt5.one = z
  apply toModel_injective
  rw [ext5_toModel_mul,ext5_toModel_one,mul_one]

private theorem exec_item (rom : Checked prog) (lo : 10 ≤ sp) (hi : sp+1 < 42)
    (cb : c + xs.size ≤ Hop3ProdRam.maxClaims)
    (vb : v + (xs.toList.flatMap Array.toList).length ≤ Hop3ProdRam.maxClaimVals)
    (valid : i < xs.size) :
    ExecLeadsP prog pubIo memSize tape 7742 7734
      (fun s => s.mem Ram.SP = cell sp ∧ s.mem (t 4) = cell i ∧ Rows s.mem xs c v x y)
      (fun s u => u.mem Ram.SP = cell sp ∧ u.mem (t 4) = cell (i+1) ∧
        MessageAcc.step x y (true,s.mem (t 1)) (xs[i],1) = (true,u.mem (t 1)) ∧
        MemAgreeOn (rowFrame sp) s.mem u.mem) := by
  intro fuel s hp ⟨ss,idx,input⟩ run
  obtain ⟨off,_,stop,start,len,vals⟩ := input.data i valid
  unfold Hop3ProdRam.maxClaims at cb
  unfold Hop3ProdRam.maxClaimVals at vb
  obtain ⟨f,r,hf,hr,pr,mr,rr⟩ :=
    Messages.exec_sum (x := c) (y := i) (by decide) (by decide) (by decide)
      rom.index fuel s hp ⟨input.start,idx⟩ run
  have cells : MessageFp.Cells r.mem (Hop3ProdRam.claimVals+off) xs[i] := by
    intro j hj
    rw [mr,memWrite_ne (by unfold t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.claimVals; omega),
      vals j hj]
    rfl
  obtain ⟨g,u,hg,hu,pu,⟨su,ne,inv,keep⟩,ru⟩ :=
    MessageAcc.exec_calls (x := x) (y := y) (xs := xs[i]) (off := off)
      (pc := 7755) (idx := t 5) (offs := Hop3ProdRam.claimArgoff) (lens := Hop3ProdRam.claimArglen)
      (vals := Hop3ProdRam.claimVals) (i := c+i)
      rom.message lo hi (by decide) (by decide) (by decide) (by decide) (by decide)
      (by rw [gl_order_val]; unfold Hop3ProdRam.claimArgoff; omega)
      (by rw [gl_order_val]; unfold Hop3ProdRam.claimArglen; omega)
      (by rw [gl_order_val]; unfold Hop3ProdRam.claimVals; omega)
      rom.calls f r pr
      ⟨by rw [mr,memWrite_ne (by decide),ss],by rw [mr,memWrite_ne (by decide),input.one],
        by rw [mr,memWrite_ne (by decide),input.beta],by rw [mr,memWrite_ne (by decide),input.gamma],
        by rw [mr,memWrite_same],
        by rw [mr,memWrite_ne (by unfold t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.claimArgoff; omega),
          ← Nat.add_assoc,start],
        by rw [mr,memWrite_ne (by unfold t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.claimArglen; omega),
          ← Nat.add_assoc,len],cells⟩ rr
  obtain ⟨h,q,hh,hq,pq,mq,rq⟩ := exec_update rom g u pu trivial ru
  obtain ⟨k,w,hk,hw,pw,mw,rw'⟩ :=
    Messages.exec_advance (i := i) (by decide) (by decide) rom.advance h q pq
      (by dsimp only; rw [mq,memWrite_ne (by decide),keep _ (call_app hi (by decide)),
        mr,memWrite_ne (by decide),idx]) rq
  refine ⟨k,w,by omega,by omega,pw,⟨?_,?_,?_,?_⟩,rw'⟩
  · rw [mw,memWrite_ne (by decide),mq,memWrite_ne (by decide),su]
  · rw [mw,memWrite_same]
  · have ok : (x.add (fingerprint y xs[i]) == GoldilocksExt5.zero) = false :=
      Bool.eq_false_iff.mpr fun h => ne (toModel_injective
        ((GoldilocksExt5.beq_iff_toModel _ _).mp h))
    rw [mw,memWrite_ne (by decide),mq,memWrite_same,inv,
      keep _ (call_app hi (by decide : StdRam.APP_BASE ≤ t 1)),mr,memWrite_ne (by decide)]
    simp only [MessageAcc.step,ok,Bool.not_false,Bool.and_true,mul_one_word]
  · intro a ha
    rw [mw,memWrite_ne ha.2.2.1,mq,memWrite_ne ha.2.1,keep _ ha.1,mr,memWrite_ne ha.2.2.2]

private def inputs (xs : Array (Array Goldilocks)) :=
  xs.toList.map fun claim => (claim, (1 : Goldilocks))

private theorem exec_loop (rom : Checked prog) (lo : 10 ≤ sp) (hi : sp+1 < 42)
    (cb : c + xs.size ≤ Hop3ProdRam.maxClaims)
    (vb : v + (xs.toList.flatMap Array.toList).length ≤ Hop3ProdRam.maxClaimVals)
    (rem : Nat) (left : i + rem = xs.size) :
    ExecLeadsP prog pubIo memSize tape 7734 7805
      (fun s => s.mem Ram.SP = cell sp ∧ s.mem (t 4) = cell i ∧ Rows s.mem xs c v x y)
      (fun s u => u.mem Ram.SP = cell sp ∧
        ((inputs xs).drop i).foldl (MessageAcc.step x y) (true,s.mem (t 1)) = (true,u.mem (t 1)) ∧
        MemAgreeOn (rowFrame sp) s.mem u.mem) := by
  have cap : xs.size < Goldilocks.order :=
    lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left _ c) cb) (by decide)
  induction rem generalizing i with
  | zero =>
    intro f s hp ⟨ss,idx,input⟩ run
    have done : i = xs.size := left
    subst i
    obtain ⟨g,u,hg,hu,pu,mu,ru⟩ :=
      Messages.exec_test (by decide) (by decide) (by decide) rom.test le_rfl cap
        f s hp ⟨idx,input.count⟩ run
    rw [ite_eq_left rfl] at pu
    refine ⟨g,u,hg,hu,pu,?_,ru⟩
    dsimp only
    rw [mu,List.drop_eq_nil_of_le (by simp [inputs])]
    exact ⟨ss,rfl,memAgreeOn_refl⟩
  | succ rem ih =>
    intro f s hp ⟨ss,idx,input⟩ run
    have lt : i < xs.size := by omega
    obtain ⟨g,r,hg,hr,pr,mr,rr⟩ :=
      Messages.exec_test (by decide) (by decide) (by decide) rom.test lt.le cap
        f s hp ⟨idx,input.count⟩ run
    rw [ite_eq_right lt.ne] at pr
    obtain ⟨j,u,hj,hu,pu,⟨su,index,step,keep⟩,ru⟩ :=
      exec_item (x := x) (y := y) rom lo hi cb vb lt g r pr
        (by dsimp only; rw [mr]; exact ⟨ss,idx,input⟩) rr
    rw [mr] at step keep
    obtain ⟨k,w,hk,hw,pw,⟨sw,result,stable⟩,rw'⟩ :=
      ih (i := i+1) (by omega) j u pu ⟨su,index,input.keep hi keep⟩ ru
    have more : (inputs xs).drop i = (xs[i],1) :: (inputs xs).drop (i+1) := by
      have h : i < (inputs xs).length := by simpa [inputs] using lt
      rw [List.drop_eq_getElem_cons h]
      simp only [inputs,List.getElem_map,Array.getElem_toList]
    refine ⟨k,w,by omega,by omega,pw,⟨sw,?_,memAgreeOn_trans keep stable⟩,rw'⟩
    rw [more,List.foldl_cons,step,result]

/-- From zero initial sum and counter, execute every row including
zero-length claims. For a shard with zero claims the sum stays zero. -/
theorem exec_rows (rom : Checked prog) (lo : 10 ≤ sp) (hi : sp+1 < 42)
    (cb : c + xs.size ≤ Hop3ProdRam.maxClaims)
    (vb : v + (xs.toList.flatMap Array.toList).length ≤ Hop3ProdRam.maxClaimVals) :
    ExecLeadsP prog pubIo memSize tape 7734 7805
      (fun s => s.mem Ram.SP = cell sp ∧ s.mem (t 4) = cell 0 ∧
        s.mem (t 1) = GoldilocksExt5.zero ∧ Rows s.mem xs c v x y)
      (fun s u => u.mem Ram.SP = cell sp ∧ claimsAccumulator x y xs = (true,u.mem (t 1)) ∧
        MemAgreeOn (rowFrame sp) s.mem u.mem) := by
  intro f s hp ⟨ss,idx,zero,input⟩ run
  obtain ⟨g,u,hg,hu,pu,⟨su,step,keep⟩,ru⟩ :=
    exec_loop (i := 0) (x := x) (y := y) rom lo hi cb vb xs.size (Nat.zero_add _)
      f s hp ⟨ss,idx,input⟩ run
  rw [zero,List.drop_zero] at step
  exact ⟨g,u,hg,hu,pu,⟨su,step,keep⟩,ru⟩

end ClaimAcc

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.ClaimAcc.main_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ClaimAcc.main_length

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.ClaimAcc.checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ClaimAcc.checked

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.ClaimAcc.exec_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ClaimAcc.exec_rows

end Cryptix.CertiWHIR.Exec.Hop3Rom

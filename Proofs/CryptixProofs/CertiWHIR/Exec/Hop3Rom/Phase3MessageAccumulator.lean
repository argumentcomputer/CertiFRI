import CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3MessageCalls

/-! # The Hop 3 batch message accumulator

Before the claims loop the ROM processes every message in the decoded
table, including empty argument lists. Each accepting inverse call
certifies its own denominator. The empty table takes the exit immediately
and never reads the constant used by the inverse routine.
-/

set_option autoImplicit false
set_option maxRecDepth 8192

namespace Cryptix.CertiWHIR.Exec.Hop3Rom

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7
open Cryptix.CertiWHIR.Hop4Air Cryptix.CertiWHIR.Hop3Air
open Cryptix.CertiWHIR.Exec.Ext5AirSound Cryptix.CertiWHIR.Exec.Hop4AirSound
open ProductionRom (checkAt checkAt_iff addresses)
open NextRestart (Mem cell handle)
open private Messages.exec_test Messages.exec_advance
  from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3Messages
open private Initialize.exec_set from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3Init

variable {prog : Array VmInstr} {pubIo : PubIoMap} {memSize : Nat} {tape : VmTape}
  {sp i : Nat} {x y acc : GoldilocksExt5} {mult : Goldilocks}
  {msgs : Array (BatchMessage Goldilocks)}

namespace MessageAcc

/-- Besides the subroutine footprint, the accumulator writes just the
running extension sum and the scratch counter at t[0]. -/
def frame (sp a : Nat) := callFrame sp a ∧ a ≠ Hop3ProdRam.totalLogup ∧ a ≠ t 0

theorem app {a : Nat} (hi : sp+1 < 42) (ha : StdRam.APP_BASE ≤ a)
    (sum : a ≠ Hop3ProdRam.totalLogup) (idx : a ≠ t 0) : frame sp a :=
  ⟨call_app hi ha,sum,idx⟩

theorem tables {a : Nat} (hi : sp+1 < 42) (ha : Hop3ProdRam.circMeta ≤ a) : frame sp a := by
  unfold Hop3ProdRam.circMeta at ha
  exact app hi (by unfold StdRam.APP_BASE; omega)
    (by unfold Hop3ProdRam.totalLogup; omega) (by unfold t Hop3ProdRam.t Hop3ProdRam.tBase; omega)

structure Inputs (m : Mem) (msgs : Array (BatchMessage Goldilocks)) (x y : GoldilocksExt5) : Prop where
  count : m Hop3ProdRam.nMsgs = cell msgs.size
  data : Hop3Phase2MessagesAt m msgs
  beta : m Hop3ProdRam.beta = x
  gamma : m Hop3ProdRam.gamma = y
  one : msgs.size ≠ 0 → m Ram.CONST_ONE = GoldilocksExt5.one

theorem Inputs.keep {m u : Mem} (data : Inputs m msgs x y)
    (hi : sp+1 < 42) (same : MemAgreeOn (frame sp) m u) : Inputs u msgs x y := by
  refine ⟨(same _ (app hi (by decide) (by decide) (by decide))).trans data.count,
    data.data.congr ?_,(same _ (app hi (by decide) (by decide) (by decide))).trans data.beta,
    (same _ (app hi (by decide) (by decide) (by decide))).trans data.gamma,
    fun h => (same _ ⟨call_one hi,by decide,by decide⟩).trans (data.one h)⟩
  intro a ha
  exact same a (tables hi (Nat.le_trans (by decide) ha.1))

def rows (msgs : Array (BatchMessage Goldilocks)) :=
  msgs.toList.map fun v => (v.args, v.multiplicity)

private def step (x y : GoldilocksExt5) (out : Bool × GoldilocksExt5)
    (v : Array Goldilocks × Goldilocks) : Bool × GoldilocksExt5 :=
  let d := x.add (fingerprint y v.1)
  (out.1 && !(d == GoldilocksExt5.zero),
    out.2.add (d.inv.mul (GoldilocksExt5.embed v.2)))

private theorem exec_init (rom : Checked prog) :
    ExecLeadsP prog pubIo memSize tape 7609 7620 (fun _ => True)
      (fun s u => u.mem = memWrite (memWrite s.mem Hop3ProdRam.totalLogup GoldilocksExt5.zero)
        (t 0) (cell 0)) := by
  obtain ⟨a,b⟩ := codeAt_split rom.init (n := 5) rfl
  intro f s hp _ run
  obtain ⟨g,u,hg,hu,pu,mu,ru⟩ :=
    MessageFp.exec_clear (a := Hop3ProdRam.totalLogup) (by decide) a f s hp trivial run
  obtain ⟨j,w,hj,hw,pw,⟨mw,_⟩,rw'⟩ :=
    Initialize.exec_set (a := t 0) (v := 0) (by decide) b g u pu trivial ru
  exact ⟨j,w,hj.trans hg,hu.trans hw,pw,by dsimp only; rw [mw,mu],rw'⟩

private theorem exec_update (rom : Checked prog) (small : i < Hop3ProdRam.maxMsgs) :
    ExecLeadsP prog pubIo memSize tape 7659 7677
      (fun s => s.mem (t 0) = cell i ∧
        s.mem (Hop3ProdRam.msgMult+i) = GoldilocksExt5.embed mult)
      (fun s u => u.mem = memWrite s.mem Hop3ProdRam.totalLogup
        ((s.mem Hop3ProdRam.totalLogup).add ((s.mem Ram.RET0).mul (GoldilocksExt5.embed mult)))) := by
  obtain ⟨a,c1⟩ := codeAt_split rom.total (n := 6) rfl
  obtain ⟨b,c2⟩ := codeAt_split c1 (n := 1) rfl
  obtain ⟨d,c3⟩ := codeAt_split c2 (n := 3) rfl
  obtain ⟨ops,c4⟩ := codeAt_split c3 (n := 2) rfl
  obtain ⟨plus,save⟩ := codeAt_split c4 (n := 3) rfl
  intro f s hp ⟨idx,value⟩ run
  unfold Hop3ProdRam.maxMsgs at small
  have addr : (s.mem (t 0)).c0.toNat + Hop3ProdRam.msgMult = Hop3ProdRam.msgMult+i := by
    rw [idx]
    change (Goldilocks.ofNat i).toNat + _ = _
    rw [gl_toNat_ofNat_of_lt (by rw [gl_order_val]; omega),Nat.add_comm]
  obtain ⟨f1,s1,h1,t1,p1,⟨_,_,r0,m1,_,_⟩,q1⟩ :=
    exec_emitLoadIdx (idxAddr := t 0) (base := Hop3ProdRam.msgMult)
      (by decide) a f s hp
      (by dsimp only; rw [addr,gl_order_val]; unfold Hop3ProdRam.msgMult; omega) run
  rw [addr,value] at r0
  obtain ⟨f2,s2,h2,t2,p2,e2,q2⟩ :=
    exec_movFromR0 2 (by decide) (codeAt_head b) f1 s1 p1 trivial q1
  obtain ⟨f3,s3,h3,t3,p3,e3,q3⟩ := exec_emitLoadAbs (by decide) d f2 s2 p2 trivial q2
  obtain ⟨f4,s4,h4,t4,p4,e4,q4⟩ :=
    exec_movToR0 2 (by decide) (codeAt_head ops) f3 s3 p3 trivial q3
  obtain ⟨f5,s5,h5,t5,p5,e5,q5⟩ :=
    exec_ext5MulR0 (ops 1 (by decide)) f4 s4 p4 trivial q4
  obtain ⟨f6,s6,h6,t6,p6,⟨m6,v6⟩,q6⟩ := MessageFp.exec_add (by decide) plus f5 s5 p5 trivial q5
  obtain ⟨f7,s7,h7,t7,p7,e7,q7⟩ := exec_emitStoreAbs (by decide) save f6 s6 p6 trivial q6
  have m5 : s5.mem = s.mem := by rw [e5,e4,e3,e2]; exact m1
  have product : s5.e = (s.mem Ram.RET0).mul (GoldilocksExt5.embed mult) := by
    rw [e5,e4,e3,e2]
    simp only [VmState.setReg,VmState.getReg,r0,m1,GoldilocksExt5.embed]
  refine ⟨f7,s7,by omega,by omega,p7,?_,q7⟩
  rw [e7,m6,v6,product,m5,comm]

private theorem exec_item (rom : Checked prog) (lo : 10 ≤ sp) (hi : sp+1 < 42)
    (valid : i < msgs.size) :
    ExecLeadsP prog pubIo memSize tape 7628 7620
      (fun s => s.mem Ram.SP = cell sp ∧ s.mem (t 0) = cell i ∧ Inputs s.mem msgs x y)
      (fun s u => u.mem Ram.SP = cell sp ∧ u.mem (t 0) = cell (i+1) ∧
        step x y (true,s.mem Hop3ProdRam.totalLogup) (msgs[i].args,msgs[i].multiplicity) =
          (true,u.mem Hop3ProdRam.totalLogup) ∧ MemAgreeOn (frame sp) s.mem u.mem) := by
  intro fuel s hp ⟨ss,idx,input⟩ run
  obtain ⟨sum,ptr,len,mult,vals⟩ := input.data.cells i valid
  have count := valid.trans_le input.data.count_le
  have limit := input.data.total_le
  have small := count
  unfold Hop3ProdRam.maxMsgs at count
  unfold Hop3ProdRam.maxMsgVals at limit
  have cells : MessageFp.Cells s.mem (Hop3ProdRam.msgVals + msgArgOffset msgs i) msgs[i].args := by
    intro j hj
    rw [vals j hj]
    rfl
  obtain ⟨f,t',hf,ht,pt,⟨st,ne,inv,keep⟩,rt⟩ :=
    exec_calls (x := x) (y := y) (xs := msgs[i].args) (off := msgArgOffset msgs i)
      (pc := 7628) (idx := t 0) (offs := Hop3ProdRam.msgArgoff) (lens := Hop3ProdRam.msgArglen)
      (vals := Hop3ProdRam.msgVals) (i := i)
      rom lo hi (by decide) (by decide) (by decide) (by decide) (by decide)
      (by rw [gl_order_val]; unfold Hop3ProdRam.msgArgoff; omega)
      (by rw [gl_order_val]; unfold Hop3ProdRam.msgArglen; omega)
      (by rw [gl_order_val]; unfold Hop3ProdRam.msgVals; omega)
      rom.body fuel s hp
      ⟨ss,input.one (by omega),input.beta,input.gamma,idx,ptr,len,cells⟩ run
  have index := (keep _ (call_app hi (by decide : StdRam.APP_BASE ≤ t 0))).trans idx
  have value := (keep _ (call_app hi (Nat.le_trans
      (by decide : StdRam.APP_BASE ≤ Hop3ProdRam.msgMult) (Nat.le_add_right _ i)))).trans mult
  obtain ⟨g,u,hg,hu,pu,mu,ru⟩ :=
    exec_update (mult := msgs[i].multiplicity) rom small f t' pt ⟨index,value⟩ rt
  obtain ⟨j,w,hj,hw,pw,mw,rw'⟩ :=
    Messages.exec_advance (index := t 0) (dst := 7620) (i := i) (by decide) (by decide)
      rom.advance g u pu (by dsimp only; rw [mu,memWrite_ne (by decide),index]) ru
  refine ⟨j,w,by omega,by omega,pw,⟨?_,?_,?_,?_⟩,rw'⟩
  · rw [mw,memWrite_ne (by decide),mu,memWrite_ne (by decide),st]
  · rw [mw,memWrite_same]
  · have ok : (x.add (fingerprint y msgs[i].args) == GoldilocksExt5.zero) = false :=
      Bool.eq_false_iff.mpr fun h => ne (toModel_injective
        ((GoldilocksExt5.beq_iff_toModel _ _).mp h))
    rw [mw,memWrite_ne (by decide),mu,memWrite_same,inv,
      keep _ (call_app hi (by decide : StdRam.APP_BASE ≤ Hop3ProdRam.totalLogup))]
    simp only [step,ok,Bool.not_false,Bool.and_true]
  · intro a ha
    rw [mw,memWrite_ne ha.2.2,mu,memWrite_ne ha.2.1,keep _ ha.1]

private theorem exec_loop (rom : Checked prog) (lo : 10 ≤ sp) (hi : sp+1 < 42)
    (rem : Nat) (left : i + rem = msgs.size) :
    ExecLeadsP prog pubIo memSize tape 7620 7687
      (fun s => s.mem Ram.SP = cell sp ∧ s.mem (t 0) = cell i ∧ Inputs s.mem msgs x y)
      (fun s u => u.mem Ram.SP = cell sp ∧ u.mem (t 0) = cell msgs.size ∧
        ((rows msgs).drop i).foldl (step x y) (true,s.mem Hop3ProdRam.totalLogup) =
          (true,u.mem Hop3ProdRam.totalLogup) ∧ MemAgreeOn (frame sp) s.mem u.mem) := by
  induction rem generalizing i with
  | zero =>
    intro f s hp ⟨ss,idx,input⟩ run
    have done : i = msgs.size := left
    subst i
    have cap : msgs.size < Goldilocks.order := input.data.count_le.trans_lt (by decide)
    obtain ⟨g,u,hg,hu,pu,mu,ru⟩ :=
      Messages.exec_test (a := Hop3ProdRam.nMsgs) (b := t 0) (dst := 7687)
        (by decide) (by decide) (by decide) rom.guard le_rfl cap
        f s hp ⟨idx,input.count⟩ run
    rw [ite_eq_left rfl] at pu
    refine ⟨g,u,hg,hu,pu,?_,ru⟩
    dsimp only
    rw [mu,List.drop_eq_nil_of_le (by simp [rows])]
    exact ⟨ss,idx,rfl,memAgreeOn_refl⟩
  | succ rem ih =>
    intro f s hp ⟨ss,idx,input⟩ run
    have cap : msgs.size < Goldilocks.order := input.data.count_le.trans_lt (by decide)
    have lt : i < msgs.size := by omega
    obtain ⟨g,t',hg,ht,pt,mt,rt⟩ :=
      Messages.exec_test (a := Hop3ProdRam.nMsgs) (b := t 0) (dst := 7687)
        (by decide) (by decide) (by decide) rom.guard lt.le cap
        f s hp ⟨idx,input.count⟩ run
    rw [ite_eq_right lt.ne] at pt
    obtain ⟨j,u,hj,hu,pu,⟨su,index,entry,keep⟩,ru⟩ :=
      exec_item (x := x) (y := y) rom lo hi lt g t' pt
        (by dsimp only; rw [mt]; exact ⟨ss,idx,input⟩) rt
    rw [mt] at entry keep
    obtain ⟨k,w,hk,hw,pw,⟨sw,last,result,stable⟩,rw'⟩ :=
      ih (i := i+1) (by omega) j u pu ⟨su,index,input.keep hi keep⟩ ru
    have more : (rows msgs).drop i =
        (msgs[i].args,msgs[i].multiplicity) :: (rows msgs).drop (i+1) := by
      have h : i < (rows msgs).length := by simpa [rows] using lt
      rw [List.drop_eq_getElem_cons h]
      simp only [rows,List.getElem_map,Array.getElem_toList]
    refine ⟨k,w,by omega,by omega,pw,⟨sw,last,?_,memAgreeOn_trans keep stable⟩,rw'⟩
    rw [more,List.foldl_cons,entry,result]

/-- The accumulator agrees with both components of the installed
verifier: every denominator check passed and the value is the full sum. -/
theorem exec_accumulate (rom : Checked prog) (lo : 10 ≤ sp) (hi : sp+1 < 42) :
    ExecLeadsP prog pubIo memSize tape 7609 7687
      (fun s => s.mem Ram.SP = cell sp ∧ Inputs s.mem msgs x y)
      (fun s u => u.mem Ram.SP = cell sp ∧ u.mem (t 0) = cell msgs.size ∧
        messagesAccumulator x y (rows msgs) = (true,u.mem Hop3ProdRam.totalLogup) ∧
        MemAgreeOn (frame sp) s.mem u.mem) := by
  intro f s hp ⟨ss,input⟩ run
  obtain ⟨g,t',hg,ht,pt,mt,rt⟩ := exec_init rom f s hp trivial run
  have keep : MemAgreeOn (frame sp) s.mem t'.mem := by
    intro a ha
    rw [mt,memWrite_ne ha.2.2,memWrite_ne ha.2.1]
  obtain ⟨j,u,hj,hu,pu,⟨su,idx,result,stable⟩,ru⟩ :=
    exec_loop (x := x) (y := y) (i := 0) (msgs := msgs) rom lo hi msgs.size (Nat.zero_add _)
      g t' pt ⟨by rw [mt,memWrite_ne (by decide),memWrite_ne (by decide),ss],
        by rw [mt,memWrite_same],input.keep hi keep⟩ rt
  rw [mt,memWrite_ne (by decide),memWrite_same,List.drop_zero] at result
  exact ⟨j,u,hj.trans hg,ht.trans hu,pu,⟨su,idx,result,memAgreeOn_trans keep stable⟩,ru⟩

end MessageAcc

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.MessageAcc.exec_accumulate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MessageAcc.exec_accumulate

end Cryptix.CertiWHIR.Exec.Hop3Rom

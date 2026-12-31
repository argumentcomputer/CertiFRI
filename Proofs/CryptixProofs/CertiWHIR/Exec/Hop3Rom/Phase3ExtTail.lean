import CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3ExtSlice

/-! # Finishing a dirty extension slice

At PC 19706 an ordinary stream can have up to sixteen elements left.
Each pass reads one complete extension cell, advances the two cursors,
calls the observer and jumps back. The empty pass leaves the saved
return address in place for the epilogue at PC 19726.
-/

set_option autoImplicit false
set_option maxRecDepth 8192

namespace Cryptix.CertiWHIR.Exec.Hop3Rom.ExtSlice

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7
open Cryptix.CertiWHIR.Hop4Air Cryptix.CertiWHIR.Hop3Air
open Cryptix.CertiWHIR.Exec.Ext5AirSound Cryptix.CertiWHIR.Exec.Hop4AirSound

variable {prog : Array VmInstr} {pubIo : PubIoMap} {memSize : Nat} {tape : VmTape}
  {base sp : Nat} {seen : List UInt8} {xs : List GoldilocksExt5} {c : V7Challenger}

private theorem tail_step {n : Nat} {v : GoldilocksExt5}
    (rom : Checked prog) (lo : 10 ≤ sp) (hi : sp+6 < 42)
    (low : StdRam.APP_BASE ≤ base) (ord : base < Goldilocks.order)
    (small : n+1 < 2^32) (len : (Restart.header c ++ seen).length+40 < 2^32) :
    ExecLeadsP prog pubIo memSize tape 19706 19706
      (fun s => s.mem Ram.SP = cell sp ∧ s.mem Ram.CH_TMP0 = cell base ∧
        s.mem Ram.CH_TMP1 = cell (n+1) ∧ s.mem base = v ∧
        8*(handle s.mem+1040)+8 < Goldilocks.order ∧ Restart.Collecting tape s.mem c seen)
      (fun s u => u.mem Ram.SP = cell sp ∧ u.mem Ram.CH_TMP0 = cell (base+1) ∧
        u.mem Ram.CH_TMP1 = cell n ∧ handle u.mem ≤ handle s.mem+1040 ∧
        Restart.Collecting tape u.mem c (seen ++ ExtSlow.bytes v) ∧
        MemAgreeOn (Sample.extFrame sp) s.mem u.mem) := by
  intro fuel s hp ⟨ss,ptr,num,input,room,state⟩ run
  obtain ⟨f,t,hf,ht,pt,⟨mt,zero,count⟩,rt⟩ :=
    exec_test small rom.tail fuel s hp num run
  rw [ite_eq_right (Nat.succ_ne_zero n)] at pt
  obtain ⟨g,u,hg,hu,pu,⟨ra,cur,rem,arg,keep,_⟩,ru⟩ :=
    ExtDispatch.exec_step (Nat.succ_pos n) small low ord rom.dispatch.tailStep
      f t pt ⟨zero,count,by rw [mt,ptr]⟩ rt
  rw [mt] at arg keep
  have cost0 : handle u.mem = handle s.mem := by
    unfold handle
    rw [keep _ (by unfold ExtDispatch.stepFrame; decide)]
  obtain ⟨j,w,hj,hw,pw,⟨sw,cost,stream,same⟩,rw'⟩ :=
    ExtDispatch.exec_dirty (dom := 14) (ret := 19725) (v := v) rom.dispatch
      lo hi (by decide) len g u pu
      ⟨ra,(keep _ (by unfold ExtDispatch.stepFrame; decide)).trans ss,arg.trans input,
        (keep _ (by unfold ExtDispatch.stepFrame; decide)).trans state.dirty,
        by change 8*(handle u.mem+1040)+8 < _; rw [cost0]; exact room,
        ExtDispatch.keep_stream state.stream keep⟩ ru
  obtain ⟨k,x,hk,hx,px,ex,rx⟩ :=
    exec_jmp (target := 19706) (by decide) rom.tailBack j w pw trivial rw'
  change handle w.mem ≤ handle u.mem+1040 at cost
  rw [cost0] at cost
  refine ⟨k,x,by omega,by omega,px,?_,rx⟩
  rw [ex]
  refine ⟨sw,(same _ (.inr (.inl (by decide)))).trans cur,
    (same _ (.inr (.inl (by decide)))).trans rem,cost,?_,?_⟩
  · apply ExtDispatch.keep_collecting state
    · intro a ha
      unfold ExtDispatch.live Ram.CH_PEND_LEN at ha
      exact (same a (.inr (.inl (by omega)))).trans
        (keep a (by unfold ExtDispatch.stepFrame Ram.CH_TMP0 Ram.CH_TMP1 Ram.ARG0; omega))
    · rw [← List.append_assoc]
      exact stream
  · intro a ha
    have preserved : ExtSlow.frame sp a := by
      rcases ha with stack | app
      · exact .inl stack
      · exact .inr (.inr (.inr app))
    apply (same a preserved).trans
    apply keep
    unfold Sample.extFrame Ram.CALL_STACK_BASE StdRam.APP_BASE at ha
    unfold ExtDispatch.stepFrame Ram.CH_TMP0 Ram.CH_TMP1 Ram.ARG0
    omega

/-- Execute the ordinary tail, including the final zero-count branch.
The original stack frame and application cells survive every observation. -/
theorem exec_tail (rom : Checked prog) (lo : 10 ≤ sp) (hi : sp+6 < 42)
    (low : StdRam.APP_BASE ≤ base) (span : base+xs.length < Goldilocks.order)
    (bound : xs.length ≤ 16) (len : (Restart.header c ++ seen).length + 40*xs.length < 2^32) :
    ExecLeadsP prog pubIo memSize tape 19706 19726
      (fun s => s.mem Ram.SP = cell sp ∧ s.mem Ram.CH_TMP0 = cell base ∧
        s.mem Ram.CH_TMP1 = cell xs.length ∧ Cells s.mem base xs ∧
        8*(handle s.mem+1040*xs.length)+8 < Goldilocks.order ∧
        Restart.Collecting tape s.mem c seen)
      (fun s u => u.mem Ram.SP = cell sp ∧ u.mem Ram.CH_TMP0 = cell (base+xs.length) ∧
        u.mem Ram.CH_TMP1 = cell 0 ∧ handle u.mem ≤ handle s.mem+1040*xs.length ∧
        Restart.Collecting tape u.mem c (seen ++ xs.flatMap ExtSlow.bytes) ∧
        MemAgreeOn (Sample.extFrame sp) s.mem u.mem) := by
  induction xs generalizing base seen with
  | nil =>
    intro fuel s hp ⟨ss,ptr,num,_,_,state⟩ run
    obtain ⟨f,t,hf,ht,pt,⟨mt,_,_⟩,rt⟩ :=
      exec_test (rem := 0) (by decide) rom.tail fuel s hp num run
    refine ⟨f,t,hf,ht,pt,?_,rt⟩
    dsimp only
    rw [mt,List.flatMap_nil,List.append_nil]
    exact ⟨ss,ptr,num,le_rfl,state,memAgreeOn_refl⟩
  | cons v xs ih =>
    intro fuel s hp ⟨ss,ptr,num,data,room,state⟩ run
    rw [List.length_cons] at span bound len room
    obtain ⟨f,t,hf,ht,pt,⟨st,cur,rem,cost,next,keep⟩,rt⟩ :=
      tail_step (v := v) (n := xs.length) (seen := seen) (c := c)
        rom lo hi low (by omega) (by omega) (by omega)
        fuel s hp ⟨ss,ptr,num,data.head,by omega,state⟩ run
    obtain ⟨g,u,hg,hu,pu,⟨su,last,zero,spent,final,frame⟩,ru⟩ :=
      ih (base := base+1) (seen := seen ++ ExtSlow.bytes v) (by omega) (by omega) (by omega)
        (by rw [← List.append_assoc,List.length_append,ExtSlow.bytes_length]; omega)
        f t pt ⟨st,cur,rem,data.tail low keep,by omega,next⟩ rt
    refine ⟨g,u,hg.trans hf,ht.trans hu,pu,
      ⟨su,?_,zero,?_,?_,memAgreeOn_trans keep frame⟩,ru⟩
    · rw [List.length_cons,show base+(xs.length+1) = base+1+xs.length by omega]
      exact last
    · rw [List.length_cons]
      omega
    · rw [List.flatMap_cons,← List.append_assoc]
      exact final

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.ExtSlice.exec_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exec_tail

end Cryptix.CertiWHIR.Exec.Hop3Rom.ExtSlice

import CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3ExtSlice

/-! # Entering and leaving the direct extension loop

At PC 19090 the caller has filled the fourth block. Fewer than seventeen
extensions go straight to the tail. Otherwise the VM flushes the pending
block, absorbs non-final groups of sixteen and sends one further extension
to the scalar observer. Its five words restore the ordinary stream state
before the tail loop next reads the count.
-/

set_option autoImplicit false
set_option maxRecDepth 8192

namespace Cryptix.CertiWHIR.Exec.Hop3Rom

open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Blake2b Cryptix.CertiFRI.P3.V7
open Cryptix.CertiWHIR.Blake2b512Air Cryptix.CertiWHIR.Hop4Air Cryptix.CertiWHIR.Hop3Air
open Cryptix.CertiWHIR.Exec.Ext5AirSound Cryptix.CertiWHIR.Exec.Hop4AirSound
open ProductionRom (b2)
open private ExtBulk.guard_eq from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3ExtBulk
open private ExtSlice.exec_zero from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3ExtSlice
open private ReadState.get_zero ReadState.put_zero
  from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3ReadState
open private unchanged from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3Observe

variable {prog : Array VmInstr} {pubIo : PubIoMap} {memSize : Nat} {tape : VmTape}
  {sp base rem : Nat} {seen bs : List UInt8} {c : V7Challenger}
  {x : GoldilocksExt5} {xs : List GoldilocksExt5}

namespace ExtSlice

/-- The initial count comparison shares the subtraction and high-word
test with the loop guard. The caller has already cleared r1. -/
private theorem bulk_choice (rom : Checked prog) (small : rem < 2^32) :
    ExecLeadsP prog pubIo memSize tape 19090 (if rem < 17 then 19706 else 19095)
      (fun s => s.r1 = Goldilocks.ofNat 0 ∧ s.mem Ram.CH_TMP1 = cell rem)
      (fun s u => u.mem = s.mem ∧ (17 ≤ rem → u.r1 = Goldilocks.ofNat 0)) := by
  obtain ⟨code,_⟩ := codeAt_split rom.bulkGuard (n := 5) rfl
  intro f s hp ⟨zero,num⟩ run
  obtain ⟨g,u,hg,hu,pu,⟨mu,_,_,val,_⟩,ru⟩ :=
    ReadState.get_zero (a := Ram.CH_TMP1) (by decide) (codeAt_head code) f s hp zero run
  obtain ⟨j,v,hj,hv,pv,ev,rv⟩ := exec_subi 17 (code 1 (by decide)) g u pu trivial ru
  obtain ⟨k,w,hk,hw,pw,ew,rw'⟩ := exec_splitU64_u32 (code 2 (by decide)) j v pv trivial rv
  obtain ⟨l,t,hl,ht,pt,et,rt⟩ := exec_moviNat 0 (code 3 (by decide)) k w pw trivial rw'
  have branch : t.r0 = t.getReg 1 ↔ 17 ≤ rem := by
    rw [et,ew,ev]
    simp only [VmState.getReg,val,num,cell,GoldilocksExt5.embed,ExtBulk.guard_eq small]
  have mt : t.mem = s.mem := by rw [et,ew,ev]; exact mu
  obtain ⟨r,y,hr,hy,ry,choice⟩ :=
    exec_bne_split (rs := 1) (target := 19706) (by decide) (by decide) (code 4 (by decide)) pt rt
  rcases choice with ⟨ne,ey⟩ | ⟨eq,ey⟩
  · have lt := Nat.lt_of_not_ge (fun more => ne (branch.mpr more))
    rw [ite_eq_left lt]
    exact ⟨r,y,by omega,by omega,by rw [ey],⟨by rw [ey]; exact mt,by omega⟩,ry⟩
  · rw [ite_eq_right (Nat.not_lt.mpr (branch.mp eq))]
    refine ⟨r,y,by omega,by omega,by rw [ey],⟨by rw [ey]; exact mt,?_⟩,ry⟩
    intro _
    have read : t.r1 = t.r0 := eq.symm
    rw [ey]
    exact read.trans (by rw [et])

/-- Index sixteen forces the non-final flush. Its return PC is the
first instruction of the bulk loop. -/
private theorem start_bulk (rom : Checked prog) (lo : 10 ≤ sp) (hi : sp+6 < 42) :
    ExecLeadsP prog pubIo memSize tape 19095 19101
      (fun s => s.r1 = Goldilocks.ofNat 0 ∧ s.mem Ram.SP = cell sp ∧
        s.mem Ram.BLK_WORD_IDX = cell 16 ∧ 8*handle s.mem+8 < Goldilocks.order ∧
        B2StreamInv tape s.mem 14 bs)
      (fun s u => u.mem Ram.SP = cell sp ∧ handle u.mem = handle s.mem+26 ∧
        ExtBulk.Aligned tape u.mem 14 bs ∧ MemAgreeOn (ExtSlow.frame sp) s.mem u.mem) := by
  obtain ⟨_,body⟩ := codeAt_split rom.bulkGuard (n := 5) rfl
  obtain ⟨idx,send⟩ := codeAt_split body (n := 2) rfl
  intro f s hp ⟨zero,stack,index,room,stream⟩ run
  obtain ⟨g,u,hg,hu,pu,⟨mu,zu,_⟩,ru⟩ :=
    ExtSlice.exec_zero (pc := 19095) (n := 16) (a := Ram.BLK_WORD_IDX) (dst := 19101)
      (by decide) (by decide) (by decide) idx f s hp ⟨zero,index⟩ run
  obtain ⟨j,v,hj,hv,pv,ev,rv⟩ := exec_moviNat 0 (codeAt_head send) g u pu trivial ru
  obtain ⟨k,w,hk,hw,pw,ew,rw'⟩ := exec_ext5FromR0 (send 1 (by decide)) j v pv trivial rv
  obtain ⟨l,t,hl,ht,pt,⟨mt,_⟩,rt⟩ :=
    ReadState.put_zero (a := Ram.B2_S0) (by decide) (send 2 (by decide)) k w pw
      (by rw [ew,ev]; exact zu) rw'
  obtain ⟨r,y,hr,hy,py,ey,ry⟩ :=
    exec_jal (target := b2.flushPc) (by decide) (send 3 (by decide)) l t pt trivial rt
  have my : y.mem = memWrite s.mem Ram.B2_S0 (cell 0) := by
    rw [ey]
    change t.mem = _
    rw [mt,ew,ev]
    exact congrArg (fun m => memWrite m Ram.B2_S0 (cell 0)) mu
  have same (a : Nat) (ne : a ≠ Ram.B2_S0) : y.mem a = s.mem a := by
    rw [my,memWrite_ne ne]
  have id : handle y.mem = handle s.mem := by unfold handle; rw [same _ (by decide)]
  obtain ⟨b,z,hb,hz,pz,⟨sz,cost,state,app⟩,rz⟩ :=
    ExtBulk.exec_flush (dom := 14) (bs := bs) rom.dispatch.sub lo (by omega) r y py
      ⟨by rw [ey],(same _ (by decide)).trans stack,by rw [my,memWrite_same],
        (same _ (by decide)).trans index,by change 8*handle y.mem+8 < _; rw [id]; exact room,
        unchanged stream (fun a _ b => same a (by unfold Ram.B2_S0; omega))⟩ ry
  refine ⟨b,z,by omega,by omega,pz,⟨sz,?_,state,?_⟩,rz⟩
  · rw [← id]
    exact cost
  · intro a ha
    have ne : a ≠ Ram.B2_S0 := by
      unfold ExtSlow.frame StdRam.APP_BASE Ram.CALL_STACK_BASE at ha
      unfold Ram.B2_S0
      omega
    exact (app _ ha).trans (same _ ne)

/-- Caller cells and live challenger fields stay intact even though the
VM installs new loop cursors and a new argument to the scalar observer. -/
private def survives (sp a : Nat) := Sample.extFrame sp a ∨ ExtDispatch.live a

private theorem slow_keeps {a : Nat} (h : survives sp a) : ExtSlow.frame sp a := by
  unfold survives Sample.extFrame ExtDispatch.live Ram.CH_PEND_LEN at h
  unfold ExtSlow.frame
  omega

private theorem bulk_keeps {a : Nat} (hi : sp+6 < 42) (h : survives sp a) : ExtBulk.frame a := by
  unfold survives Sample.extFrame ExtDispatch.live Ram.CALL_STACK_BASE Ram.CH_PEND_LEN
    StdRam.APP_BASE at h
  unfold ExtBulk.frame Ram.CH_TMP0 Ram.CH_TMP1 Ram.BLK_TOTAL_BYTES Ram.B2_NEXT_H
    Ram.BLK_LAST_H Ram.BLK_DOM_OR_HPREV
  omega

private theorem step_keeps {a : Nat} (hi : sp+6 < 42) (h : survives sp a) :
    ExtDispatch.stepFrame a := by
  unfold survives Sample.extFrame ExtDispatch.live Ram.CALL_STACK_BASE Ram.CH_PEND_LEN
    StdRam.APP_BASE at h
  unfold ExtDispatch.stepFrame Ram.CH_TMP0 Ram.CH_TMP1 Ram.ARG0
  omega

/-- The first tail call after a direct feed starts with cleared staging
words. It consumes one value and restores the ordinary lazy-block state
without allocating a handle. -/
private theorem resume_stream (rom : Checked prog) (hi : sp+6 < 42)
    (low : StdRam.APP_BASE ≤ base) (ord : base < Goldilocks.order)
    (small : rem+1 < 2^32) (len : bs.length+40 < 2^32) :
    ExecLeadsP prog pubIo memSize tape 19706 19706
      (fun s => s.mem Ram.SP = cell sp ∧ s.mem Ram.CH_TMP0 = cell base ∧
        s.mem Ram.CH_TMP1 = cell (rem+1) ∧ s.mem base = x ∧ s.mem Ram.CH_DIRTY = cell 1 ∧
        ExtBulk.Aligned tape s.mem 14 bs)
      (fun s u => u.mem Ram.SP = cell sp ∧ u.mem Ram.CH_TMP0 = cell (base+1) ∧
        u.mem Ram.CH_TMP1 = cell rem ∧ handle u.mem = handle s.mem ∧
        B2StreamInv tape u.mem 14 (bs ++ ExtSlow.bytes x) ∧
        MemAgreeOn (survives sp) s.mem u.mem) := by
  intro f s hp ⟨stack,ptr,num,input,dirty,state⟩ run
  obtain ⟨g,u,hg,hu,pu,⟨mu,zero,count⟩,ru⟩ := exec_test small rom.tail f s hp num run
  rw [ite_eq_right (Nat.succ_ne_zero rem)] at pu
  obtain ⟨j,v,hj,hv,pv,⟨ra,cur,left,arg,step,_⟩,rv⟩ :=
    ExtDispatch.exec_step (Nat.succ_pos rem) small low ord rom.dispatch.tailStep
      g u pu ⟨zero,count,by rw [mu,ptr]⟩ ru
  rw [mu] at arg step
  have aligned : ExtBulk.Aligned tape v.mem 14 bs := by
    apply state.keep
    intro a _ high
    exact step _ (by unfold ExtDispatch.stepFrame Ram.CH_TMP0 Ram.CH_TMP1 Ram.ARG0; omega)
  obtain ⟨k,w,hk,hw,pw,⟨sw,cost,stream,app⟩,rw'⟩ :=
    ExtDispatch.exec_aligned (ret := 19725) (dom := 14) (v := x) rom.dispatch hi
      (by decide) len j v pv
      ⟨ra,(step _ (by unfold ExtDispatch.stepFrame; decide)).trans stack,
        arg.trans input,(step _ (by unfold ExtDispatch.stepFrame; decide)).trans dirty,aligned⟩ rv
  obtain ⟨l,t,hl,ht,pt,et,rt⟩ :=
    exec_jmp (target := 19706) (by decide) rom.tailBack k w pw trivial rw'
  have cost' : handle w.mem = handle s.mem := by
    unfold handle
    rw [cost,step _ (by unfold ExtDispatch.stepFrame; decide)]
  refine ⟨l,t,by omega,by omega,pt,?_,rt⟩
  rw [et]
  exact ⟨sw,(app _ (.inr (.inl (by decide)))).trans cur,
    (app _ (.inr (.inl (by decide)))).trans left,cost',stream,
    fun a ha => (app _ (slow_keeps ha)).trans (step _ (step_keeps hi ha))⟩

/-- Execute the checked bulk guard, optional non-final flush, direct
feeds and first ordinary write. The remaining suffix is ready for the
ordinary tail, including the case of an empty suffix. At most 127 groups
of five blocks plus the initial flush consume handles. -/
theorem exec_long (rom : Checked prog) (lo : 10 ≤ sp) (hi : sp+6 < 42)
    (low : StdRam.APP_BASE ≤ base) (span : base+xs.length < Goldilocks.order)
    (bound : xs.length ≤ 2037) (size : seen.length = 440) :
    ExecLeadsP prog pubIo memSize tape 19090 19706
      (fun s => s.r1 = Goldilocks.ofNat 0 ∧ s.mem Ram.SP = cell sp ∧
        s.mem Ram.CH_TMP0 = cell base ∧ s.mem Ram.CH_TMP1 = cell xs.length ∧
        Cells s.mem base xs ∧ s.mem Ram.BLK_WORD_IDX = cell 16 ∧
        8*(handle s.mem+16536)+8 < Goldilocks.order ∧ Restart.Collecting tape s.mem c seen)
      (fun s u => ∃ used tail : List GoldilocksExt5,
        xs = used ++ tail ∧ tail.length ≤ 16 ∧
        u.mem Ram.SP = cell sp ∧ u.mem Ram.CH_TMP0 = cell (base+used.length) ∧
        u.mem Ram.CH_TMP1 = cell tail.length ∧ Cells u.mem (base+used.length) tail ∧
        handle u.mem ≤ handle s.mem+16536 ∧
        Restart.Collecting tape u.mem c (seen ++ used.flatMap ExtSlow.bytes) ∧
        MemAgreeOn (Sample.extFrame sp) s.mem u.mem) := by
  intro f s hp ⟨zero,stack,ptr,num,data,index,room,state⟩ run
  have small : xs.length < 2^32 := by omega
  obtain ⟨g,u,hg,hu,pu,⟨mu,zu⟩,ru⟩ := bulk_choice rom small f s hp ⟨zero,num⟩ run
  by_cases short : xs.length < 17
  · rw [ite_eq_left short] at pu
    refine ⟨g,u,hg,hu,pu,⟨[],xs,rfl,by omega,?_⟩,ru⟩
    rw [mu,List.flatMap_nil,List.append_nil]
    exact ⟨stack,ptr,num,data,by omega,state,memAgreeOn_refl⟩
  rw [ite_eq_right short] at pu
  have more : 17 ≤ xs.length := Nat.le_of_not_gt short
  have total : (Restart.header c ++ seen).length = 512 := by
    rw [List.length_append,Restart.header_length,size]
  obtain ⟨j,v,hj,hv,pv,⟨sv,cost,aligned,keep⟩,rv⟩ :=
    start_bulk (bs := Restart.header c ++ seen) rom lo hi g u pu
      ⟨zu more,mu ▸ stack,mu ▸ index,by rw [mu]; omega,mu ▸ state.stream⟩ ru
  rw [mu] at cost keep
  have preserved : MemAgreeOn (Sample.extFrame sp) s.mem v.mem :=
    fun a ha => keep a (slow_keeps (.inl ha))
  obtain ⟨k,w,hk,hw,pw,⟨used,tail,parts,done,pos,limit,cur,left,read,spent,next,same⟩,rw'⟩ :=
    ExtBulk.exec_bulk (dom := 14) (bs := Restart.header c ++ seen) (by omega) small low span
      (by omega) rom.bulk j v pv
      ⟨(keep _ (.inr (.inl (by decide)))).trans ptr,
        (keep _ (.inr (.inl (by decide)))).trans num,data.keep low preserved,
        by change 8*(handle v.mem+130*((xs.length-1)/16))+8 < _; omega,aligned⟩ rv
  change handle w.mem = handle v.mem+130*((xs.length-1)/16) at spent
  have before : MemAgreeOn (survives sp) s.mem w.mem :=
    fun a ha => (same a (bulk_keeps hi ha)).trans (keep a (slow_keeps ha))
  have sw := (same _ (by unfold ExtBulk.frame; decide)).trans sv
  have dirty := (before _ (.inr (by unfold ExtDispatch.live; decide))).trans state.dirty
  cases tail with
  | nil => simp at pos
  | cons x rest =>
    have count : xs.length = used.length + (rest.length+1) := by
      rw [parts,List.length_append,List.length_cons]
    have low' : StdRam.APP_BASE ≤ base+used.length := by omega
    have read' : Cells w.mem (base+used.length) (x::rest) := read
    rw [List.length_cons] at limit
    obtain ⟨l,t,hl,ht,pt,⟨st,cur',left',charge,stream,saved⟩,rt⟩ :=
      resume_stream (x := x) (rem := rest.length)
        (bs := (Restart.header c ++ seen) ++ used.flatMap ExtSlow.bytes)
        rom hi low' (by omega) (by omega)
        (by rw [List.length_append,payload_length]; omega)
        k w pw ⟨sw,cur,left,read'.head,dirty,next⟩ rw'
    have after := memAgreeOn_trans before saved
    refine ⟨l,t,by omega,by omega,pt,
      ⟨used ++ [x],rest,?_,by omega,st,?_,left',?_,by omega,?_,fun a ha => after a (.inl ha)⟩,rt⟩
    · rw [List.append_assoc]
      exact parts
    · rw [List.length_append,← Nat.add_assoc]
      exact cur'
    · rw [List.length_append,← Nat.add_assoc]
      exact read'.tail low' (sp := sp) (fun a ha => saved a (.inl ha))
    · apply ExtDispatch.keep_collecting state (fun a ha => after a (.inr ha))
      simp only [List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,
        List.append_assoc] at stream ⊢
      exact stream

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.ExtSlice.exec_long' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exec_long

end ExtSlice
end Cryptix.CertiWHIR.Exec.Hop3Rom

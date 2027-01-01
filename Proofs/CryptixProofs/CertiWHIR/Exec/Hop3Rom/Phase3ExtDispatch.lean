import CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3ExtPush
import CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3Restart

/-! # Single extension observations in both slice loops

The clean path saves the return address, starts round two, restores the
extension and appends its five words. The dirty path jumps straight into
the serializer. After a bulk flush the first tail value restores the
ordinary stream invariant. Both callers advance the same two cursors
before passing the complete extension cell to the observer.
-/

set_option autoImplicit false
set_option maxRecDepth 8192

namespace Cryptix.CertiWHIR.Exec.Hop3Rom

open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Blake2b Cryptix.CertiFRI.P3.V7
open Cryptix.CertiWHIR.Blake2b512Air Cryptix.CertiWHIR.Hop4Air Cryptix.CertiWHIR.Hop3Air
open Cryptix.CertiWHIR.Exec.Ext5AirSound Cryptix.CertiWHIR.Exec.Hop4AirSound
open ProductionRom (b2 checkAt checkAt_iff)
open private ReadState.get_zero ReadState.put_zero
  from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3ReadState

variable {prog : Array VmInstr} {pubIo : PubIoMap} {memSize : Nat} {tape : VmTape}
  {pc sp ret dom base rem : Nat} {bs seen : List UInt8} {v : GoldilocksExt5} {c : V7Challenger}

namespace ExtDispatch

private abbrev Mem := Nat → GoldilocksExt5
private abbrev cell (n : Nat) := GoldilocksExt5.embed (Goldilocks.ofNat n)

private def test := emitSetReg 1 0 ++ [insLoadMem Ram.CH_DIRTY, insBeq 1 24335]

/-- The complete shared observer at 24330–24368. -/
def main := test ++ ([insJmp 22729] ++ (Restart.slow ++ emitPopRaAndRet))

private def decrease := [insSubi 1, insExt5FromR0, insStoreMem Ram.CH_TMP1]

private def advance := [insLoadMem Ram.CH_TMP0, insMovFromR0 2, insAddi 1,
  insExt5FromR0, insStoreMem Ram.CH_TMP0]

private def loadArg := [insMovToR0 2, insMovFromR0 1, insLoadMem 0] ++
  (emitSetReg 1 0 ++ [insStoreMem Ram.ARG0, insJal 24330])

/-- The alignment and tail loops enter with the remaining count in r0. -/
def step := decrease ++ (advance ++ loadArg)

theorem lengths : main.length = 39 ∧ step.length = 15 := ⟨rfl,rfl⟩

structure Checked (prog : Array VmInstr) : Prop where
  sub : Hop3B2SubsCode prog b2
  beginCode : CodeAt prog Observe.beginPc Observe.beginStream
  digest : CodeAt prog Observe.digestPc (emitSubB2PushDigestH b2.pushU32WPc)
  fast : CodeAt prog 22729 ExtFast.main
  slow : CodeAt prog 22826 ExtSlow.main
  observer : CodeAt prog 24330 main
  alignStep : CodeAt prog 19074 step
  tailStep : CodeAt prog 19710 step

end ExtDispatch

/-- The observer, both push branches and both step sites are checked on
the same production ROM as the initial challenger routines. -/
def ProductionRom.checkExtDispatch (prog : Array VmInstr) : Bool :=
  ProductionRom.checkObserve prog &&
  checkAt prog 22729 ExtFast.main && checkAt prog 22826 ExtSlow.main &&
  checkAt prog 24330 ExtDispatch.main &&
  checkAt prog 19074 ExtDispatch.step && checkAt prog 19710 ExtDispatch.step

namespace ExtDispatch

theorem checked (ok : ProductionRom.checkExtDispatch prog = true) : Checked prog := by
  simp only [ProductionRom.checkExtDispatch,ProductionRom.checkObserve,
    Bool.and_eq_true,checkAt_iff] at ok
  obtain ⟨⟨⟨⟨⟨earlier,fast⟩,slow⟩,obs⟩,align⟩,tail⟩ := ok
  obtain ⟨⟨⟨⟨valid,_⟩,_⟩,start⟩,digest⟩ := earlier
  obtain ⟨_,_,_,_,_,sub,_⟩ := ProductionRom.checked valid
  exact ⟨sub,start,digest,fast,slow,obs,align,tail⟩

/-- The branch and dirty tail jump preserve the caller's return address. -/
theorem exec_dispatch {dirty : Nat} (small : dirty < Goldilocks.order)
    (code : CodeAt prog 24330 main) :
    ExecLeadsP prog pubIo memSize tape 24330 (if dirty = 0 then 24335 else 22729)
      (fun s => s.mem Ram.CH_DIRTY = cell dirty)
      (fun s u => u.mem = s.mem ∧ u.r3 = s.r3) := by
  obtain ⟨probe,rest⟩ := codeAt_split code (n := 4) rfl
  obtain ⟨clear,body⟩ := codeAt_split probe (n := 2) rfl
  intro fuel s hp hd run
  obtain ⟨f,t,hf,ht,pt,et,rt⟩ :=
    exec_emitSetReg_ne0 (dst := 1) (val := 0) (by decide) (by decide) clear fuel s hp trivial run
  obtain ⟨g,u,hg,hu,pu,⟨_,eu⟩,ru⟩ :=
    exec_loadMem (codeAt_head body) f t pt trivial rt
  have eq : u.r0 = u.getReg 1 ↔ dirty = 0 := by
    rw [eu,et]
    simp only [VmState.setReg,VmState.getReg,zero_add_p (a := Ram.CH_DIRTY) (by decide),hd]
    exact ⟨gl_ofNat_inj_of_lt small (by decide),fun e => by rw [e]; rfl⟩
  obtain ⟨j,w,hj,hw,rw',branch⟩ := exec_beq_split (rs := 1) (target := 24335)
    (by decide) (by decide) (body 1 (by decide)) pu ru
  rcases branch with ⟨yes,ew⟩ | ⟨no,ew⟩
  · rw [ite_eq_left (eq.mp yes)]
    exact ⟨j,w,by omega,by omega,by rw [ew],by rw [ew,eu,et]; exact ⟨rfl,rfl⟩,rw'⟩
  · rw [ite_eq_right (mt eq.mpr no)]
    obtain ⟨k,x,hk,hx,px,ex,rx⟩ := exec_jmp (target := 22729) (by decide)
      (codeAt_head (codeAt_append_left rest)) j w (by rw [ew]) trivial rw'
    exact ⟨k,x,by omega,by omega,px,by rw [ex,ew,eu,et]; exact ⟨rfl,rfl⟩,rx⟩

/-- A dirty observation needs neither a second header nor an extra stack frame. -/
theorem exec_dirty (rom : Checked prog) (lo : 10 ≤ sp) (hi : sp+6 < 42)
    (retOrd : ret < Goldilocks.order) (len : bs.length+40 < 2^32) :
    ExecLeadsP prog pubIo memSize tape 24330 ret
      (fun s => s.r3 = Goldilocks.ofNat ret ∧ s.mem Ram.SP = cell sp ∧
        s.mem Ram.ARG0 = v ∧ s.mem Ram.CH_DIRTY = cell 1 ∧
        8*((s.mem Ram.B2_NEXT_H).c0.toNat+1040)+8 < Goldilocks.order ∧
        B2StreamInv tape s.mem dom bs)
      (fun s u => u.mem Ram.SP = cell sp ∧
        (u.mem Ram.B2_NEXT_H).c0.toNat ≤ (s.mem Ram.B2_NEXT_H).c0.toNat+1040 ∧
        B2StreamInv tape u.mem dom (bs ++ ExtSlow.bytes v) ∧
        MemAgreeOn (ExtSlow.frame sp) s.mem u.mem) := by
  intro f s hp ⟨ra,ss,input,dirty,budget,state⟩ run
  obtain ⟨g,t,hg,ht,pt,⟨mt,rt3⟩,rt⟩ :=
    exec_dispatch (dirty := 1) (by decide) rom.observer f s hp dirty run
  obtain ⟨j,u,hj,hu,pu,post,ru⟩ :=
    ExtPush.exec_push (dom := dom) (v := v) rom.sub lo hi retOrd len rom.fast rom.slow
      g t pt (by dsimp only; rw [mt]; exact ⟨rt3.trans ra,ss,input,budget,state⟩) rt
  rw [mt] at post
  exact ⟨j,u,hj.trans hg,ht.trans hu,pu,post,ru⟩

/-- The first tail element after a direct feed restores the lazy block
without allocating a handle. -/
theorem exec_aligned (rom : Checked prog) (hi : sp+6 < 42)
    (retOrd : ret < Goldilocks.order) (len : bs.length+40 < 2^32) :
    ExecLeadsP prog pubIo memSize tape 24330 ret
      (fun s => s.r3 = Goldilocks.ofNat ret ∧ s.mem Ram.SP = cell sp ∧
        s.mem Ram.ARG0 = v ∧ s.mem Ram.CH_DIRTY = cell 1 ∧
        ExtBulk.Aligned tape s.mem dom bs)
      (fun s u => u.mem Ram.SP = cell sp ∧ u.mem Ram.B2_NEXT_H = s.mem Ram.B2_NEXT_H ∧
        B2StreamInv tape u.mem dom (bs ++ ExtSlow.bytes v) ∧
        MemAgreeOn (ExtSlow.frame sp) s.mem u.mem) := by
  intro f s hp ⟨ra,ss,input,dirty,state⟩ run
  obtain ⟨g,t,hg,ht,pt,⟨mt,rt3⟩,rt⟩ :=
    exec_dispatch (dirty := 1) (by decide) rom.observer f s hp dirty run
  obtain ⟨j,u,hj,hu,pu,post,ru⟩ :=
    ExtPush.exec_after_flush (dom := dom) (v := v) hi retOrd len rom.fast
      g t pt (by dsimp only; rw [mt]; exact ⟨rt3.trans ra,ss,input,state⟩) rt
  rw [mt] at post
  exact ⟨j,u,hj.trans hg,ht.trans hu,pu,post,ru⟩

/-- The clean observer pays for the round header and exactly one extension.
Its caller's cursors and all application data survive both calls. -/
theorem exec_clean (rom : Checked prog) (lo : 10 ≤ sp) (hi : sp+8 < 42)
    (retOrd : ret < Goldilocks.order) :
    ExecLeadsP prog pubIo memSize tape 24330 ret
      (fun s => s.r3 = Goldilocks.ofNat ret ∧ s.mem Ram.SP = cell sp ∧
        s.mem Ram.ARG0 = v ∧ Sample.AfterDraw tape s.mem c ∧
        8*((s.mem Ram.B2_NEXT_H).c0.toNat+2912)+8 < Goldilocks.order)
      (fun s u => u.mem Ram.SP = cell sp ∧
        (u.mem Ram.B2_NEXT_H).c0.toNat ≤ (s.mem Ram.B2_NEXT_H).c0.toNat+2912 ∧
        Restart.Collecting tape u.mem c (ExtSlow.bytes v) ∧
        MemAgreeOn (Restart.frame sp) s.mem u.mem) := by
  obtain ⟨_,tail⟩ := codeAt_split rom.observer (n := 4) rfl
  obtain ⟨_,slow⟩ := codeAt_split tail (n := 1) rfl
  obtain ⟨startup,pop⟩ := codeAt_split slow (n := 24) rfl
  intro f s hp ⟨ra,ss,input,draw,budget⟩ run
  obtain ⟨g,t,hg,ht,pt,⟨mt,rt3⟩,rt⟩ :=
    exec_dispatch (dirty := 0) (by decide) rom.observer f s hp draw.dirty run
  obtain ⟨j,u,hj,hu,pu,⟨ra',su,slot,held,collect,init,keep⟩,ru⟩ :=
    Restart.exec_restart (ret := ret) (value := v) (c := c) lo hi rom.sub rom.beginCode
      rom.digest startup g t pt
      (by dsimp only; rw [mt]; exact ⟨rt3.trans ra,ss,input,draw,by omega⟩) rt
  rw [mt] at init keep
  have len : (Restart.header c ++ []).length+40 < 2^32 := by
    rw [List.append_nil,Restart.header_length]
    decide
  obtain ⟨k,w,hk,hw,pw,⟨sw,cost,stream,same⟩,rw'⟩ :=
    ExtPush.exec_push (v := v) (sp := sp+1) (ret := 24359) (dom := 14)
      rom.sub (by omega) (by omega) (by decide) len rom.fast rom.slow j u pu
      ⟨ra',su,held,by omega,collect.stream⟩ ru
  obtain ⟨l,x,hl,hx,px,mx,rx⟩ :=
    exec_emitPopRaAndRet_at (sp := sp) (retPc := ret) lo (by change sp+1 < 42; omega)
      retOrd pop k w pw ⟨sw,by rw [same _ (.inl ⟨lo,.inl (Nat.lt_succ_self _)⟩),slot]; rfl⟩ rw'
  have live : Restart.Collecting tape w.mem c (ExtSlow.bytes v) := by
    rw [List.append_nil] at stream
    exact Restart.change collect (fun a low high => same _ (.inr (.inl ⟨low,by omega⟩))) stream
  refine ⟨l,x,by omega,by omega,px,⟨?_,?_,?_,?_⟩,rx⟩
  · rw [mx,memWrite_same]
  · rw [mx,memWrite_ne (by decide)]
    omega
  · apply Restart.congr live
    intro a low _
    rw [mx,memWrite_ne (by unfold Ram.SP; omega)]
  · intro a ha
    have old : ExtSlow.frame (sp+1) a := by
      unfold ExtSlow.frame Ram.CALL_STACK_BASE
      unfold Restart.frame Ram.CH_TMP0 Ram.CH_TMP1 at ha
      omega
    have ne : a ≠ Ram.SP := by
      unfold Restart.frame Ram.CH_TMP0 Ram.CH_TMP1 StdRam.APP_BASE at ha
      unfold Ram.SP
      omega
    rw [mx,memWrite_ne ne,same _ old,keep _ ha]

/-- The shared step writes only the two loop cursors and the argument cell. -/
def stepFrame (a : Nat) : Prop :=
  a ≠ Ram.CH_TMP0 ∧ a ≠ Ram.CH_TMP1 ∧ a ≠ Ram.ARG0

private theorem exec_decrease (pos : 0 < rem) (small : rem < 2^32)
    (code : CodeAt prog pc decrease) :
    ExecLeadsP prog pubIo memSize tape pc (pc+3)
      (fun s => s.r1 = Goldilocks.ofNat 0 ∧ s.r0 = Goldilocks.ofNat rem)
      (fun s u => u.mem = memWrite s.mem Ram.CH_TMP1 (cell (rem-1)) ∧
        u.r1 = Goldilocks.ofNat 0) := by
  intro f s hp ⟨zero,num⟩ run
  obtain ⟨g,t,hg,ht,pt,et,rt⟩ := exec_subi 1 (codeAt_head code) f s hp trivial run
  obtain ⟨j,u,hj,hu,pu,eu,ru⟩ := exec_ext5FromR0 (code 1 (by decide)) g t pt trivial rt
  obtain ⟨k,w,hk,hw,pw,⟨mw,zw⟩,rw'⟩ :=
    ReadState.put_zero (a := Ram.CH_TMP1) (by decide) (code 2 (by decide)) j u pu
      (by rw [eu,et]; exact zero) ru
  have sub : (Goldilocks.ofNat rem).sub (Goldilocks.ofNat 1) = Goldilocks.ofNat (rem-1) := by
    apply gl_eq_of_toNat_eq
    have a := gl_toNat_ofNat_of_lt (small.trans gl_two32_lt_order)
    have b : (Goldilocks.ofNat 1).toNat = 1 := by decide
    rw [gl_sub_toNat_of_le (by rw [a,b]; exact pos),a,b,
      gl_toNat_ofNat_of_lt ((Nat.sub_le rem 1).trans_lt (small.trans gl_two32_lt_order))]
  refine ⟨k,w,by omega,by omega,pw,⟨?_,zw⟩,rw'⟩
  rw [mw,eu,et]
  change memWrite s.mem Ram.CH_TMP1 (GoldilocksExt5.embed (s.r0.sub (Goldilocks.ofNat 1))) = _
  rw [num,sub]

private theorem exec_advance (code : CodeAt prog pc advance) :
    ExecLeadsP prog pubIo memSize tape pc (pc+5)
      (fun s => s.r1 = Goldilocks.ofNat 0 ∧ s.mem Ram.CH_TMP0 = cell base)
      (fun s u => u.mem = memWrite s.mem Ram.CH_TMP0 (cell (base+1)) ∧
        u.r2 = Goldilocks.ofNat base) := by
  intro f s hp ⟨zero,ptr⟩ run
  obtain ⟨g,t,hg,ht,pt,⟨mt,zt,_,val,_⟩,rt⟩ :=
    ReadState.get_zero (a := Ram.CH_TMP0) (by decide) (codeAt_head code) f s hp zero run
  obtain ⟨j,u,hj,hu,pu,eu,ru⟩ :=
    exec_movFromR0 2 (by decide) (code 1 (by decide)) g t pt trivial rt
  obtain ⟨k,w,hk,hw,pw,ew,rw'⟩ := exec_addi 1 (code 2 (by decide)) j u pu trivial ru
  obtain ⟨l,x,hl,hx,px,ex,rx⟩ := exec_ext5FromR0 (code 3 (by decide)) k w pw trivial rw'
  obtain ⟨a,y,ha,hy,py,⟨_,ey⟩,ry⟩ := exec_storeMem (code 4 (by decide)) l x px trivial rx
  refine ⟨a,y,by omega,by omega,py,?_,ry⟩
  rw [ey,ex,ew,eu]
  simp only [VmState.setReg,mt,zt,zero_add_p (a := Ram.CH_TMP0) (by decide)]
  simp only [val,ptr,cell,GoldilocksExt5.embed,gl_add_ofNat_eq,and_self]

private theorem exec_pass (ord : base < Goldilocks.order) (code : CodeAt prog pc loadArg) :
    ExecLeadsP prog pubIo memSize tape pc 24330
      (fun s => s.r2 = Goldilocks.ofNat base)
      (fun s u => u.r3 = Goldilocks.ofNat (pc+7) ∧
        u.mem = memWrite s.mem Ram.ARG0 (s.mem base) ∧ base < memSize) := by
  obtain ⟨read,rest⟩ := codeAt_split code (n := 3) rfl
  obtain ⟨clear,call⟩ := codeAt_split rest (n := 2) rfl
  intro f s hp ptr run
  obtain ⟨g,t,hg,ht,pt,et,rt⟩ :=
    exec_movToR0 2 (by decide) (codeAt_head read) f s hp trivial run
  obtain ⟨j,u,hj,hu,pu,eu,ru⟩ :=
    exec_movFromR0 1 (by decide) (read 1 (by decide)) g t pt trivial rt
  obtain ⟨k,w,hk,hw,pw,⟨bound,ew⟩,rw'⟩ :=
    exec_loadMem (off := 0) (read 2 (by decide)) j u pu trivial ru
  have addr : (u.r1.add (Goldilocks.ofNat 0)).toNat = base := by
    rw [eu,et]
    change (s.r2.add (Goldilocks.ofNat 0)).toNat = base
    rw [ptr,gl_add_ofNat_eq,Nat.add_zero,gl_toNat_ofNat_of_lt ord]
  rw [addr] at bound ew
  obtain ⟨l,x,hl,hx,px,ex,rx⟩ :=
    exec_emitSetReg_ne0 (dst := 1) (val := 0) (by decide) (by decide) clear k w pw trivial rw'
  obtain ⟨a,y,ha,hy,py,⟨my,_⟩,ry⟩ :=
    ReadState.put_zero (a := Ram.ARG0) (by decide) (codeAt_head call)
      l x px (by rw [ex]; rfl) rx
  obtain ⟨b,z,hb,hz,pz,ez,rz⟩ :=
    exec_jal (target := 24330) (by decide) (call 1 (by decide)) a y py trivial ry
  exact ⟨b,z,by omega,by omega,pz,⟨by rw [ez],by rw [ez,my,ex,ew,eu,et]; rfl,bound⟩,rz⟩

/-- Enter the observer with the current element, after advancing the
pointer and decrementing the remaining count. The two return PCs are
19089 for alignment and 19725 for the tail. -/
theorem exec_step (pos : 0 < rem) (small : rem < 2^32)
    (low : StdRam.APP_BASE ≤ base) (ord : base < Goldilocks.order)
    (code : CodeAt prog pc step) :
    ExecLeadsP prog pubIo memSize tape pc 24330
      (fun s => s.r1 = Goldilocks.ofNat 0 ∧ s.r0 = Goldilocks.ofNat rem ∧
        s.mem Ram.CH_TMP0 = cell base)
      (fun s u => u.r3 = Goldilocks.ofNat (pc+15) ∧
        u.mem Ram.CH_TMP0 = cell (base+1) ∧ u.mem Ram.CH_TMP1 = cell (rem-1) ∧
        u.mem Ram.ARG0 = s.mem base ∧ MemAgreeOn stepFrame s.mem u.mem ∧ base < memSize) := by
  obtain ⟨dec,rest⟩ := codeAt_split code (n := 3) rfl
  obtain ⟨inc,send⟩ := codeAt_split rest (n := 5) rfl
  intro f s hp ⟨zero,num,ptr⟩ run
  obtain ⟨g,t,hg,ht,pt,⟨mt,zt⟩,rt⟩ := exec_decrease pos small dec f s hp ⟨zero,num⟩ run
  obtain ⟨j,u,hj,hu,pu,⟨mu,src⟩,ru⟩ :=
    exec_advance (base := base) inc g t pt ⟨zt,by rw [mt,memWrite_ne (by decide),ptr]⟩ rt
  obtain ⟨k,w,hk,hw,pw,⟨ra,mw,limit⟩,rw'⟩ := exec_pass ord send j u pu src ru
  refine ⟨k,w,by omega,by omega,pw,⟨ra,?_,?_,?_,?_,limit⟩,rw'⟩
  · rw [mw,memWrite_ne (by decide),mu,memWrite_same]
  · rw [mw,memWrite_ne (by decide),mu,memWrite_ne (by decide),mt,memWrite_same]
  · unfold StdRam.APP_BASE at low
    rw [mw,memWrite_same,mu,memWrite_ne (by unfold Ram.CH_TMP0; omega),
      mt,memWrite_ne (by unfold Ram.CH_TMP1; omega)]
  · intro a ha
    rw [mw,memWrite_ne ha.2.2,mu,memWrite_ne ha.1,mt,memWrite_ne ha.2.1]

/-- The observer is free to advance both cursors without changing the
challenger's domain words, state handle, counters or dirty flag. -/
def live (a : Nat) : Prop := (76 ≤ a ∧ a ≤ 82) ∨ a = Ram.CH_PEND_LEN

theorem keep_collecting {m u : Mem} {more : List UInt8}
    (state : Restart.Collecting tape m c seen) (same : MemAgreeOn live m u)
    (stream : B2StreamInv tape u 14 (Restart.header c ++ more)) :
    Restart.Collecting tape u c more := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,state.empty,state.absorbDomain,state.squeezeDomain,
    state.round_one,stream⟩
  all_goals rw [same _ (by unfold live; decide)]
  exact state.absorb
  exact state.squeeze
  exact state.state
  exact state.round
  exact state.ctr
  exact state.dirty
  exact state.pending
  exact state.index

/-- The first element has already been loaded when the clean branch
runs. The slice cursors and argument cell are outside the draw state. -/
theorem keep_draw {m u : Mem} (draw : Sample.AfterDraw tape m c)
    (same : MemAgreeOn stepFrame m u) : Sample.AfterDraw tape u c := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,draw.pos_le,draw.full,draw.empty,draw.absorbDomain,
    draw.squeezeDomain,draw.round_one⟩
  · rw [same _ (by unfold stepFrame; decide),draw.absorb]
  · rw [same _ (by unfold stepFrame; decide),draw.squeeze]
  · rw [same _ (by unfold stepFrame; decide),draw.state]
  · rw [same _ (by unfold stepFrame; decide),draw.round]
  · rw [same _ (by unfold stepFrame; decide),draw.ctr]
  · rw [same _ (by unfold stepFrame; decide),draw.dirty]
  · rw [same _ (by unfold stepFrame; decide),draw.pending]
  · rw [same _ (by unfold stepFrame; decide),draw.index]
  · intro i hi
    rw [same _ (by unfold stepFrame Ram.CH_WORDS Ram.CH_TMP0 Ram.CH_TMP1 Ram.ARG0; omega),draw.words i hi]

theorem keep_stream {m u : Mem} (state : B2StreamInv tape m dom bs)
    (same : MemAgreeOn stepFrame m u) : B2StreamInv tape u dom bs := by
  apply b2StreamInv_congr_blk _ state
  intro a ha
  dsimp only [Ram.BLK_TOTAL_BYTES,Ram.BLK_IS_FIRST,Ram.BLK_DOM_OR_HPREV,Ram.BLK_WORD_IDX,
    Ram.BLK_BYTE_IN_WORD,Ram.BLK_CUR_LO,Ram.BLK_CUR_HI,Ram.BLK_BYTE_MUL,Ram.BLK_TMP,Ram.BLK_W] at ha
  exact same a (by unfold stepFrame Ram.CH_TMP0 Ram.CH_TMP1 Ram.ARG0; omega)

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.ExtDispatch.lengths' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lengths

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.ExtDispatch.checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms checked

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.ExtDispatch.exec_dispatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exec_dispatch

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.ExtDispatch.exec_dirty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exec_dirty

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.ExtDispatch.exec_aligned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exec_aligned

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.ExtDispatch.exec_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exec_clean

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.ExtDispatch.exec_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exec_step

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.ExtDispatch.keep_collecting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms keep_collecting

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.ExtDispatch.keep_draw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms keep_draw

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.ExtDispatch.keep_stream' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms keep_stream

end ExtDispatch
end Cryptix.CertiWHIR.Exec.Hop3Rom

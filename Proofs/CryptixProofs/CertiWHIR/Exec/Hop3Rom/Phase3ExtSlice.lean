import CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3ExtDispatch
import CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3ExtBlocks

/-! # The extension slice wrapper and its ordinary prefix

The observer saves the return address, installs the pointer and count,
and appends up to eleven extension elements in order. With a 72-byte
round header the eleventh element fills the fourth block. The count
check precedes the alignment check, so a final full block stays pending.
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

open private Restart.clean_keep from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3Restart

variable {prog : Array VmInstr} {pubIo : PubIoMap} {memSize : Nat} {tape : VmTape}
  {pc sp ret base rem k : Nat} {seen : List UInt8} {c : V7Challenger}
  {x : GoldilocksExt5} {xs : List GoldilocksExt5}

namespace ExtSlice

abbrev Mem := Nat → GoldilocksExt5
abbrev cell (n : Nat) := GoldilocksExt5.embed (Goldilocks.ofNat n)
abbrev handle (m : Mem) := (m Ram.B2_NEXT_H).c0.toNat

def Cells (m : Mem) (base : Nat) (xs : List GoldilocksExt5) : Prop :=
  ∀ i (hi : i < xs.length), m (base+i) = xs[i]'hi

theorem Cells.head {m : Mem} (data : Cells m base (x::xs)) : m base = x :=
  data 0 (by simp)

theorem Cells.keep {m u : Mem} (data : Cells m base xs)
    (low : StdRam.APP_BASE ≤ base) (same : MemAgreeOn (Sample.extFrame sp) m u) :
    Cells u base xs := by
  intro i hi
  exact (same _ (.inr (by omega))).trans (data i hi)

theorem Cells.tail {m u : Mem} (data : Cells m base (x::xs))
    (low : StdRam.APP_BASE ≤ base) (same : MemAgreeOn (Sample.extFrame sp) m u) :
    Cells u (base+1) xs := by
  intro i hi
  rw [Nat.add_assoc,Nat.add_comm 1 i]
  exact data.keep low same (i+1) (by simp [hi])

theorem payload_length (vs : List GoldilocksExt5) :
    (vs.flatMap ExtSlow.bytes).length = 40*vs.length := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    rw [List.flatMap_cons,List.length_append,ExtSlow.bytes_length,ih,List.length_cons]
    omega

def enter := emitPushRa ++ (emitSetReg 1 0 ++
  [insLoadMem Ram.ARG0,insStoreMem Ram.CH_TMP0,insLoadMem Ram.ARG1,insStoreMem Ram.CH_TMP1])

def eqZero (a dst : Nat) := [insLoadMem a,insBeq 1 dst]

def testTail := emitSetReg 1 0 ++ eqZero Ram.CH_TMP1 19726

def testByte := [insLoadMem Ram.BLK_BYTE_IN_WORD,insBne 1 19073]

def testFull := [insMovFromR0 2,insMoviNat 16,insBeq 2 19090]

def checkBulk :=
  [insLoadMem Ram.CH_TMP1,insSubi 17,insSplitU64 splitModeU32,insMoviNat 0,insBne 1 19706] ++
  ([insLoadMem Ram.BLK_WORD_IDX,insBeq 1 19101] ++
    [insMoviNat 0,insExt5FromR0,insStoreMem Ram.B2_S0,insJal b2.flushPc])

def main := enter ++ (testTail ++ (eqZero Ram.CH_DIRTY 19073 ++
  (testByte ++ (eqZero Ram.BLK_WORD_IDX 19090 ++ (testFull ++
    ([insLoadMem Ram.CH_TMP1] ++ (ExtDispatch.step ++ ([insJmp 19060] ++
      (checkBulk ++ (ExtBulk.main ++ (testTail ++
        (ExtDispatch.step ++ ([insJmp 19706] ++ emitPopRaAndRet)))))))))))))

theorem main_length : main.length = 696 := by rfl

structure Checked (prog : Array VmInstr) : Prop where
  dispatch : ExtDispatch.Checked prog
  entry : CodeAt prog 19040 enter
  align : CodeAt prog 19060 testTail
  dirty : CodeAt prog 19064 (eqZero Ram.CH_DIRTY 19073)
  offset : CodeAt prog 19066 testByte
  index : CodeAt prog 19068 (eqZero Ram.BLK_WORD_IDX 19090)
  full : CodeAt prog 19070 testFull
  load : prog[19073]? = some (insLoadMem Ram.CH_TMP1)
  back : prog[19089]? = some (insJmp 19060)
  bulkGuard : CodeAt prog 19090 checkBulk
  bulk : CodeAt prog 19101 ExtBulk.main
  tail : CodeAt prog 19706 testTail
  tailBack : prog[19725]? = some (insJmp 19706)
  done : CodeAt prog 19726 emitPopRaAndRet

end ExtSlice

/-- Check the complete extension-slice subroutine including both shared
scalar steps, its direct block loop and the nested scalar serializer. -/
def ProductionRom.checkExtSlice (prog : Array VmInstr) : Bool :=
  ProductionRom.checkExtDispatch prog && checkAt prog 19040 ExtSlice.main

namespace ExtSlice

theorem checked (ok : ProductionRom.checkExtSlice prog = true) : Checked prog := by
  obtain ⟨dispatch,rom⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨entry,c1⟩ := codeAt_split (checkAt_iff.mp rom) (n := 20) rfl
  obtain ⟨align,c2⟩ := codeAt_split c1 (n := 4) rfl
  obtain ⟨dirty,c3⟩ := codeAt_split c2 (n := 2) rfl
  obtain ⟨offset,c4⟩ := codeAt_split c3 (n := 2) rfl
  obtain ⟨index,c5⟩ := codeAt_split c4 (n := 2) rfl
  obtain ⟨full,c6⟩ := codeAt_split c5 (n := 3) rfl
  obtain ⟨load,c7⟩ := codeAt_split c6 (n := 1) rfl
  obtain ⟨_,c8⟩ := codeAt_split c7 (n := 15) rfl
  obtain ⟨back,c9⟩ := codeAt_split c8 (n := 1) rfl
  obtain ⟨guardAt,c10⟩ := codeAt_split c9 (n := 11) rfl
  obtain ⟨bulk,c11⟩ := codeAt_split c10 (n := 605) ExtBulk.main_length
  obtain ⟨tail,c12⟩ := codeAt_split c11 (n := 4) rfl
  obtain ⟨_,c13⟩ := codeAt_split c12 (n := 15) rfl
  obtain ⟨tailBack,done⟩ := codeAt_split c13 (n := 1) rfl
  exact ⟨ExtDispatch.checked dispatch,entry,align,dirty,offset,index,full,codeAt_head load,
    codeAt_head back,guardAt,bulk,tail,codeAt_head tailBack,done⟩

private theorem exec_zero {n a dst : Nat} (addr : a < Goldilocks.order)
    (small : n < Goldilocks.order) (target : dst < Goldilocks.order)
    (code : CodeAt prog pc (eqZero a dst)) :
    ExecLeadsP prog pubIo memSize tape pc (if n = 0 then dst else pc+2)
      (fun s => s.r1 = Goldilocks.ofNat 0 ∧ s.mem a = cell n)
      (fun s u => u.mem = s.mem ∧ u.r1 = Goldilocks.ofNat 0 ∧ u.r0 = Goldilocks.ofNat n) := by
  intro f s hp ⟨zero,num⟩ run
  obtain ⟨g,t,hg,ht,pt,⟨memt,zt,_,val,_⟩,rt⟩ :=
    ReadState.get_zero addr (codeAt_head code) f s hp zero run
  have v : t.r0 = Goldilocks.ofNat n := by rw [val,num]; rfl
  have eq : t.r0 = t.getReg 1 ↔ n = 0 := by
    change t.r0 = t.r1 ↔ _
    rw [v,zt]
    exact ⟨gl_ofNat_inj_of_lt small (by decide),fun e => by rw [e]⟩
  obtain ⟨j,u,hj,hu,ru,branch⟩ := exec_beq_split (rs := 1)
    (by decide) target (codeAt_head (codeAt_tail code)) pt rt
  refine ⟨j,u,hj.trans hg,ht.trans hu,?_,?_,ru⟩
  · rcases branch with ⟨yes,eu⟩ | ⟨no,eu⟩
    · rw [ite_eq_left (eq.mp yes),eu]
    · rw [ite_eq_right (mt eq.mpr no),eu]
  · rcases branch with ⟨_,eu⟩ | ⟨_,eu⟩ <;> rw [eu] <;> exact ⟨memt,zt,v⟩

/-- The same empty-count branch is executed in both the alignment loop
and the ordinary tail. The nonzero branch retains the count in r0. -/
theorem exec_test (small : rem < 2^32) (code : CodeAt prog pc testTail) :
    ExecLeadsP prog pubIo memSize tape pc (if rem = 0 then 19726 else pc+4)
      (fun s => s.mem Ram.CH_TMP1 = cell rem)
      (fun s u => u.mem = s.mem ∧ u.r1 = Goldilocks.ofNat 0 ∧ u.r0 = Goldilocks.ofNat rem) := by
  obtain ⟨clear,test⟩ := codeAt_split code (n := 2) rfl
  intro f s hp num run
  obtain ⟨g,t,hg,ht,pt,et,rt⟩ :=
    exec_emitSetReg_ne0 (dst := 1) (val := 0) (by decide) (by decide) clear f s hp trivial run
  obtain ⟨j,u,hj,hu,pu,⟨mu,zu,val⟩,ru⟩ :=
    exec_zero (a := Ram.CH_TMP1) (dst := 19726) (by decide) (small.trans gl_two32_lt_order)
      (by decide) test g t pt ⟨by rw [et]; rfl,by rw [et]; exact num⟩ rt
  exact ⟨j,u,hj.trans hg,ht.trans hu,pu,⟨by rw [mu,et]; rfl,zu,val⟩,ru⟩

/-- At the common return site the final, possibly full, block stays
pending for the following draw. -/
theorem exec_done (rom : Checked prog) (lo : 10 ≤ sp) (hi : sp+1 < 42)
    (retOrd : ret < Goldilocks.order) :
    ExecLeadsP prog pubIo memSize tape 19726 ret
      (fun s => s.mem Ram.SP = cell (sp+1) ∧ s.mem sp = cell ret ∧
        Restart.Collecting tape s.mem c seen)
      (fun s u => u.mem Ram.SP = cell sp ∧ handle u.mem = handle s.mem ∧
        Restart.Collecting tape u.mem c seen ∧ MemAgreeOn (Sample.extFrame sp) s.mem u.mem) := by
  intro f s hp ⟨stack,slot,state⟩ run
  obtain ⟨g,u,hg,hu,pu,mu,ru⟩ :=
    exec_emitPopRaAndRet_at (sp := sp) (retPc := ret) lo hi retOrd rom.done
      f s hp ⟨stack,by rw [slot]; rfl⟩ run
  refine ⟨g,u,hg,hu,pu,⟨?_,?_,?_,?_⟩,ru⟩
  · rw [mu,memWrite_same]
  · unfold handle
    rw [mu,memWrite_ne (by decide)]
  · apply Restart.congr state
    intro a low _
    rw [mu,memWrite_ne (by unfold Ram.SP; omega)]
  · intro a ha
    unfold Sample.extFrame Ram.CALL_STACK_BASE StdRam.APP_BASE at ha
    rw [mu,memWrite_ne (by unfold Ram.SP; omega)]

private theorem exec_enter (rom : Checked prog) (lo : 10 ≤ sp) (hi : sp+1 < 42) :
    ExecLeadsP prog pubIo memSize tape 19040 19060
      (fun s => s.r3 = Goldilocks.ofNat ret ∧ s.mem Ram.SP = cell sp ∧
        s.mem Ram.ARG0 = cell base ∧ s.mem Ram.ARG1 = cell rem ∧ Sample.AfterDraw tape s.mem c)
      (fun s u => u.mem Ram.SP = cell (sp+1) ∧ u.mem sp = cell ret ∧
        u.mem Ram.CH_TMP0 = cell base ∧ u.mem Ram.CH_TMP1 = cell rem ∧
        handle u.mem = handle s.mem ∧ Sample.AfterDraw tape u.mem c ∧
        MemAgreeOn (Sample.extFrame sp) s.mem u.mem) := by
  obtain ⟨push,rest⟩ := codeAt_split rom.entry (n := 14) rfl
  obtain ⟨clear,copy⟩ := codeAt_split rest (n := 2) rfl
  intro f s hp ⟨ra,stack,arg0,arg1,draw⟩ run
  obtain ⟨g,t,hg,ht,pt,mt,rt⟩ :=
    exec_emitPushRa_at (sp := sp) (retPc := ret) lo hi push f s hp ⟨ra,stack⟩ run
  obtain ⟨j,u,hj,hu,pu,eu,ru⟩ :=
    exec_emitSetReg_ne0 (dst := 1) (val := 0) (by decide) (by decide) clear g t pt trivial rt
  obtain ⟨k,v,hk,hv,pv,⟨mv,zv,ep,_,_⟩,rv⟩ :=
    ReadState.get_zero (a := Ram.ARG0) (by decide) (codeAt_head copy)
      j u pu (by rw [eu]; rfl) ru
  obtain ⟨l,w,hl,hw,pw,⟨mw,zw⟩,rw'⟩ :=
    ReadState.put_zero (a := Ram.CH_TMP0) (by decide) (copy 1 (by decide)) k v pv zv rv
  obtain ⟨i,y,hi',hy,py,⟨my,zy,en,_,_⟩,ry⟩ :=
    ReadState.get_zero (a := Ram.ARG1) (by decide) (copy 2 (by decide)) l w pw zw rw'
  obtain ⟨a,z,ha,hz,pz,⟨mz,_⟩,rz⟩ :=
    ReadState.put_zero (a := Ram.CH_TMP1) (by decide) (copy 3 (by decide)) i y py zy ry
  have mu : u.mem = t.mem := by rw [eu]; rfl
  have high (a : Nat) (ha : 42 ≤ a) : t.mem a = s.mem a := by
    rw [mt,memWrite_ne (by omega),memWrite_ne (by unfold Ram.SP; omega)]
  have first : w.mem = memWrite t.mem Ram.CH_TMP0 (cell base) := by
    rw [mw,ep,mv,mu,high _ (by decide),arg0]
  have both : z.mem = memWrite (memWrite t.mem Ram.CH_TMP0 (cell base)) Ram.CH_TMP1 (cell rem) := by
    rw [mz,en,my,first,memWrite_ne (by decide),high _ (by decide),arg1]
  have same : MemAgreeOn ExtDispatch.stepFrame t.mem z.mem := by
    intro b h
    rw [both,memWrite_ne h.2.1,memWrite_ne h.1]
  refine ⟨a,z,by omega,by omega,pz,⟨?_,?_,?_,?_,?_,?_,?_⟩,rz⟩
  · rw [same _ (by unfold ExtDispatch.stepFrame; decide),mt,
      memWrite_ne (by unfold Ram.SP; omega),memWrite_same]
  · rw [same _ (by unfold ExtDispatch.stepFrame Ram.CH_TMP0 Ram.CH_TMP1 Ram.ARG0; omega),
      mt,memWrite_same]
  · rw [both,memWrite_ne (by decide),memWrite_same]
  · rw [both,memWrite_same]
  · unfold handle
    rw [same _ (by unfold ExtDispatch.stepFrame; decide),mt,
      memWrite_ne (by unfold Ram.B2_NEXT_H; omega),memWrite_ne (by decide)]
  · exact ExtDispatch.keep_draw (Restart.clean_keep draw (fun a low _ => high a (by omega))) same
  · intro b hb
    unfold Sample.extFrame StdRam.APP_BASE Ram.CALL_STACK_BASE at hb
    rw [same _ (by unfold ExtDispatch.stepFrame Ram.CH_TMP0 Ram.CH_TMP1 Ram.ARG0; omega),
      mt,memWrite_ne (by omega),memWrite_ne (by unfold Ram.SP; omega)]

private def pending (n : Nat) := n - 128 * b2NumFull n

private theorem position (le : k ≤ 11) :
    let n := pending (72+40*k)
    n % 8 = 0 ∧ 0 < n/8 ∧ n/8 ≤ 16 ∧ (n/8 = 16 ↔ k = 11) := by
  have all : ∀ i : Fin 12,
      let n := pending (72+40*i.val)
      n % 8 = 0 ∧ 0 < n/8 ∧ n/8 ≤ 16 ∧ (n/8 = 16 ↔ i.val = 11) := by decide
  exact all ⟨k,by omega⟩

private theorem layout {m : Mem} (le : k ≤ 11) (len : seen.length = 40*k)
    (state : Restart.Collecting tape m c seen) :
    m Ram.BLK_BYTE_IN_WORD = cell 0 ∧
      ∃ w : Nat, m Ram.BLK_WORD_IDX = cell w ∧ 0 < w ∧ w ≤ 16 ∧ (w = 16 ↔ k = 11) := by
  have idx : m Ram.BLK_WORD_IDX = cell (pending (Restart.header c ++ seen).length / 8) :=
    state.stream.2.2.2.2.2.1
  have off : m Ram.BLK_BYTE_IN_WORD = cell (pending (Restart.header c ++ seen).length % 8) :=
    state.stream.2.2.2.2.2.2.1
  rw [List.length_append,Restart.header_length,len] at idx off
  obtain ⟨zero,pos,limit,full⟩ := position le
  rw [zero] at off
  exact ⟨off,_,idx,pos,limit,full⟩

private theorem exec_byte (rom : Checked prog) :
    ExecLeadsP prog pubIo memSize tape 19066 19068
      (fun s => s.r1 = Goldilocks.ofNat 0 ∧ s.mem Ram.BLK_BYTE_IN_WORD = cell 0)
      (fun s u => u.mem = s.mem ∧ u.r1 = Goldilocks.ofNat 0) := by
  intro f s hp ⟨zero,off⟩ run
  obtain ⟨g,t,hg,ht,pt,⟨mem,zt,_,val,_⟩,rt⟩ :=
    ReadState.get_zero (a := Ram.BLK_BYTE_IN_WORD) (by decide) (codeAt_head rom.offset)
      f s hp zero run
  obtain ⟨j,u,hj,hu,ru,branch⟩ := exec_bne_split (rs := 1) (target := 19073)
    (by decide) (by decide) (rom.offset 1 (by decide)) pt rt
  rcases branch with ⟨ne,_⟩ | ⟨_,eu⟩
  · apply False.elim
    apply ne
    change t.r0 = t.r1
    rw [zt,val,off]; rfl
  · exact ⟨j,u,hj.trans hg,ht.trans hu,by rw [eu],by rw [eu]; exact ⟨mem,zt⟩,ru⟩

private theorem exec_full {w : Nat} (rom : Checked prog) (le : w ≤ 16) :
    ExecLeadsP prog pubIo memSize tape 19070 (if w = 16 then 19090 else 19073)
      (fun s => s.r1 = Goldilocks.ofNat 0 ∧ s.r0 = Goldilocks.ofNat w)
      (fun s u => u.mem = s.mem ∧ u.r1 = Goldilocks.ofNat 0) := by
  intro f s hp ⟨zero,num⟩ run
  obtain ⟨g,t,hg,ht,pt,et,rt⟩ :=
    exec_movFromR0 2 (by decide) (codeAt_head rom.full) f s hp trivial run
  obtain ⟨j,v,hj,hv,pv,ev,rv⟩ :=
    exec_moviNat 16 (rom.full 1 (by decide)) g t pt trivial rt
  have eq : v.r0 = v.getReg 2 ↔ w = 16 := by
    rw [ev,et]
    change Goldilocks.ofNat 16 = s.r0 ↔ _
    rw [num]
    exact ⟨fun h => gl_ofNat_inj_of_lt (le.trans_lt (by decide)) (by decide) h.symm,
      fun h => by rw [h]⟩
  obtain ⟨l,u,hl,hu,ru,branch⟩ := exec_beq_split (rs := 2) (target := 19090)
    (by decide) (by decide) (rom.full 2 (by decide)) pv rv
  refine ⟨l,u,by omega,by omega,?_,?_,ru⟩
  · rcases branch with ⟨yes,eu⟩ | ⟨no,eu⟩
    · rw [ite_eq_left (eq.mp yes),eu]
    · rw [ite_eq_right (mt eq.mpr no),eu]
  · rcases branch with ⟨_,eu⟩ | ⟨_,eu⟩ <;> rw [eu,ev,et] <;> exact ⟨rfl,zero⟩

private def Before (tape : VmTape) (m : Mem) (c : V7Challenger)
    (k : Nat) (seen : List UInt8) : Prop :=
  (k = 0 ∧ Sample.AfterDraw tape m c) ∨ (0 < k ∧ Restart.Collecting tape m c seen)

/-- A nonempty suffix reaches the bulk decision exactly after eleven
ordinary observations. The empty suffix exits before looking at the block. -/
private theorem exec_route (rom : Checked prog) (le : k ≤ 11) (len : seen.length = 40*k)
    (pos : 0 < rem) (small : rem < 2^32) :
    ExecLeadsP prog pubIo memSize tape 19060 (if k = 11 then 19090 else 19073)
      (fun s => s.mem Ram.CH_TMP1 = cell rem ∧ Before tape s.mem c k seen)
      (fun s u => u.mem = s.mem ∧ u.r1 = Goldilocks.ofNat 0) := by
  intro f s hp ⟨num,before⟩ run
  obtain ⟨g,t,hg,ht,pt,⟨mem,zt,_⟩,rt⟩ := exec_test small rom.align f s hp num run
  rw [ite_eq_right (Nat.ne_of_gt pos)] at pt
  rcases before with ⟨rfl,draw⟩ | ⟨_,state⟩
  · obtain ⟨j,u,hj,hu,pu,⟨mu,zu,_⟩,ru⟩ :=
      exec_zero (a := Ram.CH_DIRTY) (n := 0) (dst := 19073)
        (by decide) (by decide) (by decide) rom.dirty g t pt ⟨zt,by rw [mem,draw.dirty]⟩ rt
    exact ⟨j,u,hj.trans hg,ht.trans hu,pu,⟨mu.trans mem,zu⟩,ru⟩
  obtain ⟨off,w,idx,nz,lim,full⟩ := layout le len state
  obtain ⟨j,u,hj,hu,pu,⟨mu,zu,_⟩,ru⟩ :=
    exec_zero (a := Ram.CH_DIRTY) (n := 1) (dst := 19073)
      (by decide) (by decide) (by decide) rom.dirty g t pt ⟨zt,by rw [mem,state.dirty]⟩ rt
  obtain ⟨l,y,hl,hy,py,⟨my,zy⟩,ry⟩ :=
    exec_byte rom j u pu ⟨zu,by rw [mu,mem,off]⟩ ru
  obtain ⟨i,z,hi,hz,pz,⟨mz,zz,value⟩,rz⟩ :=
    exec_zero (a := Ram.BLK_WORD_IDX) (n := w) (dst := 19090)
      (by decide) (lim.trans_lt (by decide)) (by decide) rom.index
      l y py ⟨zy,by rw [my,mu,mem,idx]⟩ ry
  rw [ite_eq_right (Nat.ne_of_gt nz)] at pz
  obtain ⟨n,q,hn,hq,pq,⟨mq,zq⟩,rq⟩ :=
    exec_full rom lim i z pz ⟨zz,value⟩ rz
  rw [if_congr full rfl rfl] at pq
  exact ⟨n,q,by omega,by omega,pq,⟨mq.trans (mz.trans (my.trans (mu.trans mem))),zq⟩,rq⟩

private theorem carry {m u : Mem} (state : Before tape m c k seen)
    (same : MemAgreeOn ExtDispatch.stepFrame m u) : Before tape u c k seen := by
  rcases state with ⟨zero,draw⟩ | ⟨pos,h⟩
  · exact .inl ⟨zero,ExtDispatch.keep_draw draw same⟩
  · refine .inr ⟨pos,ExtDispatch.keep_collecting h ?_ (ExtDispatch.keep_stream h.stream same)⟩
    intro a ha
    unfold ExtDispatch.live Ram.CH_PEND_LEN at ha
    exact same _ (by unfold ExtDispatch.stepFrame Ram.CH_TMP0 Ram.CH_TMP1 Ram.ARG0; omega)

/-- The header cost occurs on the first observation only. -/
private def reserve (k : Nat) := if k = 0 then 1872 else 0

private theorem exec_value (rom : Checked prog) (lo : 10 ≤ sp) (hi : sp+8 < 42)
    (lt : k < 11) (len : seen.length = 40*k) :
    ExecLeadsP prog pubIo memSize tape 24330 19089
      (fun s => s.r3 = Goldilocks.ofNat 19089 ∧ s.mem Ram.SP = cell sp ∧
        s.mem Ram.ARG0 = x ∧ 8*(handle s.mem+reserve k+1040)+8 < Goldilocks.order ∧
        Before tape s.mem c k seen)
      (fun s u => u.mem Ram.SP = cell sp ∧ handle u.mem ≤ handle s.mem+reserve k+1040 ∧
        Restart.Collecting tape u.mem c (seen ++ ExtSlow.bytes x) ∧
        MemAgreeOn (Restart.frame sp) s.mem u.mem) := by
  intro f s hp ⟨ra,stack,arg,budget,state⟩ run
  rcases state with ⟨rfl,draw⟩ | ⟨pos,dirty⟩
  · have empty : seen = [] := List.length_eq_zero_iff.mp (by omega)
    subst seen
    obtain ⟨g,u,hg,hu,pu,⟨su,cost,next,keep⟩,ru⟩ :=
      ExtDispatch.exec_clean (v := x) (c := c) (ret := 19089) rom.dispatch lo hi (by decide)
        f s hp ⟨ra,stack,arg,draw,by change 8*(handle s.mem+2912)+8 < _; exact budget⟩ run
    exact ⟨g,u,hg,hu,pu,⟨su,cost,next,keep⟩,ru⟩
  have no : reserve k = 0 := by unfold reserve; rw [ite_eq_right (Nat.ne_of_gt pos)]
  rw [no] at budget ⊢
  have fits : (Restart.header c ++ seen).length+40 < 2^32 := by
    rw [List.length_append,Restart.header_length]
    omega
  obtain ⟨g,u,hg,hu,pu,⟨su,cost,next,keep⟩,ru⟩ :=
    ExtDispatch.exec_dirty (v := x) (dom := 14) (ret := 19089) rom.dispatch lo (by omega)
      (by decide) fits f s hp ⟨ra,stack,arg,dirty.dirty,budget,dirty.stream⟩ run
  refine ⟨g,u,hg,hu,pu,⟨su,cost,?_,?_⟩,ru⟩
  · rw [List.append_assoc] at next
    exact Restart.change dirty (fun a low high => keep _ (.inr (.inl ⟨low,by omega⟩))) next
  · intro a ha
    unfold Restart.frame Ram.CH_TMP0 Ram.CH_TMP1 at ha
    exact keep _ (by unfold ExtSlow.frame Ram.CALL_STACK_BASE; omega)

private theorem exec_once (rom : Checked prog) (lo : 10 ≤ sp) (hi : sp+8 < 42)
    (low : StdRam.APP_BASE ≤ base) (ord : base < Goldilocks.order)
    (lt : k < 11) (len : seen.length = 40*k) (pos : 0 < rem) (small : rem < 2^32) :
    ExecLeadsP prog pubIo memSize tape 19060 19060
      (fun s => s.mem Ram.SP = cell sp ∧ s.mem Ram.CH_TMP0 = cell base ∧
        s.mem Ram.CH_TMP1 = cell rem ∧ s.mem base = x ∧
        8*(handle s.mem+reserve k+1040)+8 < Goldilocks.order ∧ Before tape s.mem c k seen)
      (fun s u => u.mem Ram.SP = cell sp ∧ u.mem Ram.CH_TMP0 = cell (base+1) ∧
        u.mem Ram.CH_TMP1 = cell (rem-1) ∧ handle u.mem ≤ handle s.mem+reserve k+1040 ∧
        Restart.Collecting tape u.mem c (seen ++ ExtSlow.bytes x) ∧
        MemAgreeOn (Sample.extFrame sp) s.mem u.mem) := by
  intro f s hp ⟨stack,ptr,num,value,budget,state⟩ run
  obtain ⟨g,t,hg,ht,pt,⟨mem,zt⟩,rt⟩ :=
    exec_route (c := c) rom lt.le len pos small f s hp ⟨num,state⟩ run
  rw [ite_eq_right (Nat.ne_of_lt lt)] at pt
  obtain ⟨j,u,hj,hu,pu,⟨mu,zu,_,read,_⟩,ru⟩ :=
    ReadState.get_zero (a := Ram.CH_TMP1) (by decide) rom.load g t pt zt rt
  obtain ⟨l,w,hl,hw,pw,⟨ra,cur,left,arg,same,_⟩,rw'⟩ :=
    ExtDispatch.exec_step pos small low ord rom.dispatch.alignStep j u pu
      ⟨zu,by rw [read,mem,num]; rfl,by rw [mu,mem,ptr]⟩ ru
  rw [mu,mem] at arg same
  have sw := (same Ram.SP (by unfold ExtDispatch.stepFrame; decide)).trans stack
  have cost : handle w.mem = handle s.mem := by
    unfold handle
    rw [same _ (by unfold ExtDispatch.stepFrame; decide)]
  obtain ⟨i,y,hi',hy,py,⟨sy,spent,next,kept⟩,ry⟩ :=
    exec_value (x := x) (c := c) rom lo hi lt len l w pw
      ⟨ra,sw,arg.trans value,by rw [cost]; exact budget,carry state same⟩ rw'
  obtain ⟨a,z,ha,hz,pz,ez,rz⟩ := exec_jmp (target := 19060) (by decide)
    rom.back i y py trivial ry
  have mz : z.mem = y.mem := by rw [ez]
  rw [cost] at spent
  refine ⟨a,z,by omega,by omega,pz,?_,rz⟩
  dsimp only
  rw [mz]
  refine ⟨sy,(kept _ (.inr (.inl rfl))).trans cur,
    (kept _ (.inr (.inr (.inl rfl)))).trans left,spent,next,?_⟩
  intro addr h
  unfold Sample.extFrame Ram.CALL_STACK_BASE StdRam.APP_BASE at h
  rw [kept _ (by unfold Restart.frame StdRam.APP_BASE; omega),
    same _ (by unfold ExtDispatch.stepFrame Ram.CH_TMP0 Ram.CH_TMP1 Ram.ARG0; omega)]

private theorem exec_exit (rom : Checked prog) (positive : 0 < k) (le : k ≤ 11)
    (len : seen.length = 40*k) (small : rem < 2^32) (long : 0 < rem → k = 11) :
    ExecLeadsP prog pubIo memSize tape 19060 (if rem = 0 then 19726 else 19090)
      (fun s => s.mem Ram.CH_TMP1 = cell rem ∧ Before tape s.mem c k seen)
      (fun s u => u.mem = s.mem ∧ u.r1 = Goldilocks.ofNat 0 ∧
        (0 < rem → u.mem Ram.BLK_WORD_IDX = cell 16) ∧ Restart.Collecting tape u.mem c seen) := by
  intro f s hp ⟨num,state⟩ run
  have dirty : Restart.Collecting tape s.mem c seen := by
    rcases state with ⟨zero,_⟩ | ⟨_,h⟩
    · omega
    · exact h
  by_cases empty : rem = 0
  · obtain ⟨g,t,hg,ht,pt,⟨mem,zt,_⟩,rt⟩ := exec_test small rom.align f s hp num run
    rw [ite_eq_left empty] at pt ⊢
    exact ⟨g,t,hg,ht,pt,⟨mem,zt,by omega,by rw [mem]; exact dirty⟩,rt⟩
  have pos := Nat.pos_of_ne_zero empty
  obtain ⟨g,t,hg,ht,pt,⟨mem,zt⟩,rt⟩ :=
    exec_route (c := c) rom le len pos small f s hp ⟨num,state⟩ run
  rw [ite_eq_left (long pos)] at pt
  rw [ite_eq_right empty]
  obtain ⟨_,w,idx,_,_,full⟩ := layout le len dirty
  exact ⟨g,t,hg,ht,pt,⟨mem,zt,fun _ => by rw [mem,idx,full.mpr (long pos)],
    by rw [mem]; exact dirty⟩,rt⟩

private theorem room_of_le {a b : Nat} (le : a ≤ b)
    (room : 8*b+8 < Goldilocks.order) : 8*a+8 < Goldilocks.order :=
  Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_left _ le) _) room

private theorem room_first {a seed n : Nat}
    (room : 8*(a+seed+1040*(n+1))+8 < Goldilocks.order) :
    8*(a+seed+1040)+8 < Goldilocks.order :=
  room_of_le (by omega) room

private theorem room_next {a b seed n : Nat} (cost : b ≤ a+seed+1040)
    (room : 8*(a+seed+1040*(n+1))+8 < Goldilocks.order) :
    8*(b+0+1040*n)+8 < Goldilocks.order :=
  room_of_le (by omega) room

private theorem exec_prefix_loop (rom : Checked prog) (lo : 10 ≤ sp) (hi : sp+8 < 42)
    (ys zs : List GoldilocksExt5) (positive : 0 < k+ys.length) (le : k+ys.length ≤ 11)
    (long : 0 < zs.length → k+ys.length = 11) (bound : ys.length+zs.length ≤ 2048)
    (low : StdRam.APP_BASE ≤ base) (span : base+(ys.length+zs.length) < Goldilocks.order)
    (len : seen.length = 40*k) :
    ExecLeadsP prog pubIo memSize tape 19060 (if zs.length = 0 then 19726 else 19090)
      (fun s => s.mem Ram.SP = cell sp ∧ s.mem Ram.CH_TMP0 = cell base ∧
        s.mem Ram.CH_TMP1 = cell (ys.length+zs.length) ∧ Cells s.mem base (ys ++ zs) ∧
        8*(handle s.mem+reserve k+1040*ys.length)+8 < Goldilocks.order ∧
        Before tape s.mem c k seen)
      (fun s u => u.r1 = Goldilocks.ofNat 0 ∧ u.mem Ram.SP = cell sp ∧
        u.mem Ram.CH_TMP0 = cell (base+ys.length) ∧ u.mem Ram.CH_TMP1 = cell zs.length ∧
        Cells u.mem (base+ys.length) zs ∧ (0 < zs.length → u.mem Ram.BLK_WORD_IDX = cell 16) ∧
        handle u.mem ≤ handle s.mem+reserve k+1040*ys.length ∧
        Restart.Collecting tape u.mem c (seen ++ ys.flatMap ExtSlow.bytes) ∧
        MemAgreeOn (Sample.extFrame sp) s.mem u.mem) := by
  induction ys generalizing k base seen with
  | nil =>
    intro f s hp ⟨stack,ptr,num,data,_,state⟩ run
    rw [List.length_nil,Nat.zero_add] at num
    obtain ⟨g,t,hg,ht,pt,⟨mem,zt,idx,dirty⟩,rt⟩ :=
      exec_exit (c := c) (rem := zs.length) rom positive le len (by omega) long
        f s hp ⟨num,state⟩ run
    rw [mem] at idx dirty
    refine ⟨g,t,hg,ht,pt,?_,rt⟩
    dsimp only
    rw [mem,List.flatMap_nil,List.append_nil]
    exact ⟨zt,stack,ptr,num,data,idx,by omega,dirty,memAgreeOn_refl⟩
  | cons v ys ih =>
    rw [List.length_cons] at positive le long bound span
    intro f s hp ⟨stack,ptr,num,data,room,state⟩ run
    rw [List.length_cons] at num room
    change Cells s.mem base (v::(ys ++ zs)) at data
    obtain ⟨g,t,hg,ht,pt,⟨st,cur,left,cost,dirty,keep⟩,rt⟩ :=
      exec_once (base := base) (c := c) (rem := ys.length+1+zs.length) (x := v)
        rom lo hi low (by omega) (by omega) len (by omega) (by omega)
        f s hp ⟨stack,ptr,num,data.head,room_first room,state⟩ run
    rw [show ys.length+1+zs.length-1 = ys.length+zs.length by omega] at left
    have no : reserve (k+1) = 0 := by simp [reserve]
    obtain ⟨j,u,hj,hu,pu,⟨zu,su,endPtr,endNum,rest,idx,spent,done,app⟩,ru⟩ :=
      ih (k := k+1) (base := base+1) (seen := seen ++ ExtSlow.bytes v)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by rw [List.length_append,ExtSlow.bytes_length,len]; omega)
        g t pt ⟨st,cur,left,data.tail low keep,by rw [no]; exact room_next cost room,.inr ⟨by omega,dirty⟩⟩ rt
    rw [no] at spent
    refine ⟨j,u,by omega,by omega,pu,?_,ru⟩
    dsimp only
    rw [List.length_cons,show base+(ys.length+1) = base+1+ys.length by omega,
      List.flatMap_cons,← List.append_assoc]
    exact ⟨zu,su,endPtr,endNum,rest,idx,by omega,done,memAgreeOn_trans keep app⟩

/-- Enter the slice and serialize its ordinary prefix. For longer inputs
the suffix starts at the current pointer, with the last block still full
and the caller's saved return address still on the stack. -/
theorem exec_prefix (rom : Checked prog) (lo : 10 ≤ sp) (hi : sp+9 < 42)
    (low : StdRam.APP_BASE ≤ base) (span : base+xs.length < Goldilocks.order)
    (pos : 0 < xs.length) (bound : xs.length ≤ 2048) :
    ExecLeadsP prog pubIo memSize tape 19040 (if xs.length ≤ 11 then 19726 else 19090)
      (fun s => s.r3 = Goldilocks.ofNat ret ∧ s.mem Ram.SP = cell sp ∧
        s.mem Ram.ARG0 = cell base ∧ s.mem Ram.ARG1 = cell xs.length ∧
        Cells s.mem base xs ∧ 8*(handle s.mem+13312)+8 < Goldilocks.order ∧
        Sample.AfterDraw tape s.mem c)
      (fun s u => u.r1 = Goldilocks.ofNat 0 ∧ u.mem Ram.SP = cell (sp+1) ∧
        u.mem sp = cell ret ∧ u.mem Ram.CH_TMP0 = cell (base+(xs.take 11).length) ∧
        u.mem Ram.CH_TMP1 = cell (xs.drop 11).length ∧
        Cells u.mem (base+(xs.take 11).length) (xs.drop 11) ∧
        (11 < xs.length → u.mem Ram.BLK_WORD_IDX = cell 16) ∧
        handle u.mem ≤ handle s.mem+13312 ∧
        Restart.Collecting tape u.mem c ((xs.take 11).flatMap ExtSlow.bytes) ∧
        MemAgreeOn (Sample.extFrame sp) s.mem u.mem) := by
  let ys := xs.take 11
  let zs := xs.drop 11
  have split : ys ++ zs = xs := List.take_append_drop 11 xs
  have total : ys.length + zs.length = xs.length := by rw [← List.length_append,split]
  have width : ys.length = min 11 xs.length := by simp [ys]
  have rest : zs.length = xs.length - 11 := List.length_drop
  have empty : zs.length = 0 ↔ xs.length ≤ 11 := by omega
  intro f s hp ⟨ra,stack,arg0,arg1,data,room,draw⟩ run
  obtain ⟨g,t,hg,ht,pt,⟨st,slot,ptr,num,init,state,app⟩,rt⟩ :=
    exec_enter (ret := ret) (base := base) (rem := xs.length) (c := c)
      rom lo (by omega) f s hp ⟨ra,stack,arg0,arg1,draw⟩ run
  obtain ⟨j,u,hj,hu,pu,⟨zu,su,cur,left,cells,idx,spent,done,keep⟩,ru⟩ :=
    exec_prefix_loop (sp := sp+1) (base := base) (k := 0) (seen := []) (c := c)
      rom (by omega) hi ys zs (by omega) (by omega) (by omega) (by omega)
      low (by omega) rfl g t pt
      ⟨st,ptr,by rw [total,num],by rw [split]; exact data.keep low app,by
        rw [init,show reserve 0 = 1872 from rfl]; exact room_of_le (by omega) room,.inl ⟨rfl,state⟩⟩ rt
  rw [if_congr empty rfl rfl] at pu
  rw [init,show reserve 0 = 1872 from rfl] at spent
  have saved : u.mem sp = cell ret := (keep _ (.inl ⟨lo,.inl (Nat.lt_succ_self _)⟩)).trans slot
  refine ⟨j,u,hj.trans hg,ht.trans hu,pu,⟨zu,su,saved,cur,left,cells,
    fun h => idx (by omega),by omega,done,?_⟩,ru⟩
  exact memAgreeOn_trans app (memAgreeOn_mono (fun a ha => by
    unfold Sample.extFrame at ha ⊢
    omega) keep)

/-- Complete scalar-only execution including the final return. -/
theorem exec_short (rom : Checked prog) (lo : 10 ≤ sp) (hi : sp+9 < 42)
    (retOrd : ret < Goldilocks.order) (low : StdRam.APP_BASE ≤ base)
    (span : base+xs.length < Goldilocks.order) (pos : 0 < xs.length)
    (bound : xs.length ≤ 11) :
    ExecLeadsP prog pubIo memSize tape 19040 ret
      (fun s => s.r3 = Goldilocks.ofNat ret ∧ s.mem Ram.SP = cell sp ∧
        s.mem Ram.ARG0 = cell base ∧ s.mem Ram.ARG1 = cell xs.length ∧
        Cells s.mem base xs ∧ 8*(handle s.mem+13312)+8 < Goldilocks.order ∧
        Sample.AfterDraw tape s.mem c)
      (fun s u => u.mem Ram.SP = cell sp ∧ handle u.mem ≤ handle s.mem+13312 ∧
        Restart.Collecting tape u.mem c (xs.flatMap ExtSlow.bytes) ∧
        MemAgreeOn (Sample.extFrame sp) s.mem u.mem) := by
  intro f s hp args run
  obtain ⟨g,t,hg,ht,pt,⟨_,st,slot,_,_,_,_,spent,state,keep⟩,rt⟩ :=
    exec_prefix (ret := ret) (c := c) rom lo hi low span pos (by omega) f s hp args run
  rw [ite_eq_left bound] at pt
  rw [List.take_of_length_le bound] at state
  obtain ⟨j,u,hj,hu,pu,⟨su,cost,done,app⟩,ru⟩ :=
    exec_done (c := c) (seen := xs.flatMap ExtSlow.bytes) rom lo (by omega) retOrd
      g t pt ⟨st,slot,state⟩ rt
  exact ⟨j,u,hj.trans hg,ht.trans hu,pu,⟨su,by rw [cost]; exact spent,done,memAgreeOn_trans keep app⟩,ru⟩

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.ExtSlice.Cells.head' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cells.head

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.ExtSlice.Cells.keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cells.keep

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.ExtSlice.Cells.tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cells.tail

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.ExtSlice.payload_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms payload_length

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.ExtSlice.main_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms main_length

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.ExtSlice.checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms checked

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.ExtSlice.exec_test' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exec_test

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.ExtSlice.exec_done' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exec_done

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.ExtSlice.exec_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exec_prefix

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.ExtSlice.exec_short' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exec_short

end ExtSlice
end Cryptix.CertiWHIR.Exec.Hop3Rom

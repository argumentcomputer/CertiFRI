import CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3ExtBulk
import CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3ExtAligned

/-! # Whole-block writes by the extension-slice loop

Each 16-cell chunk is exactly five consecutive 128-byte blocks. The
instructions allocate one handle per block, increment the byte counter
before compression, then advance the two caller cursors only once.
-/

set_option autoImplicit false
set_option maxRecDepth 8192

namespace Cryptix.CertiWHIR.Exec.Hop3Rom.ExtBulk

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Blake2b
open Cryptix.CertiFRI.P3.LittleEndian Cryptix.CertiFRI.P3.V7 Cryptix.CertiWHIR.Blake2b512Air
open Cryptix.CertiWHIR.Hop4Air Cryptix.CertiWHIR.Hop3Air
open Cryptix.CertiWHIR.Exec.Ext5AirSound Cryptix.CertiWHIR.Exec.Hop4AirSound

variable {prog : Array VmInstr} {pubIo : PubIoMap} {memSize : Nat} {tape : VmTape}
  {pc base h b dom rem : Nat} {bs : List UInt8} {xs : List GoldilocksExt5}

private abbrev Mem := Nat → GoldilocksExt5

/-- The four stream registers written by a full-block compression. -/
private def stable (a : Nat) : Prop :=
  a ≠ Ram.BLK_TOTAL_BYTES ∧ a ≠ Ram.B2_NEXT_H ∧ a ≠ Ram.BLK_LAST_H ∧ a ≠ Ram.BLK_DOM_OR_HPREV

private def counted (m : Mem) (n : Nat) : Mem :=
  memWrite (memWrite (memWrite m Ram.BLK_TOTAL_BYTES (cell (n+128)))
    Ram.B2_NEXT_H (cell (handle m + 26))) Ram.BLK_LAST_H (cell (handle m))

private theorem exec_setup {n : Nat} (code : CodeAt prog pc setup) :
    ExecLeadsP prog pubIo memSize tape pc (pc+16)
      (fun s => s.r1 = Goldilocks.ofNat 0 ∧ s.mem Ram.BLK_TOTAL_BYTES = cell n)
      (fun s u => u.mem = counted s.mem n ∧ u.r1 = Goldilocks.ofNat 0 ∧
        u.r3 = Goldilocks.ofNat (8*handle s.mem)) := by
  obtain ⟨counter,rest⟩ := codeAt_split code (n := 4) rfl
  obtain ⟨alloc,save⟩ := codeAt_split rest (n := 8) rfl
  intro fuel s hp ⟨zero,num⟩ run
  obtain ⟨f,t,hf,ht,pt,⟨_,et⟩,rt⟩ := exec_loadMem (codeAt_head counter) fuel s hp trivial run
  obtain ⟨g,u,hg,hu,pu,eu,ru⟩ := exec_addi 128 (counter 1 (by decide)) f t pt trivial rt
  obtain ⟨j,v,hj,hv,pv,ev,rv⟩ := exec_ext5FromR0 (counter 2 (by decide)) g u pu trivial ru
  obtain ⟨k,w,hk,hw,pw,⟨_,ew⟩,rw'⟩ := exec_storeMem (counter 3 (by decide)) j v pv trivial rv
  have mw : w.mem = memWrite s.mem Ram.BLK_TOTAL_BYTES (cell (n+128)) := by
    rw [ew,ev,eu,et]
    simp only [zero,zero_add_p (a := Ram.BLK_TOTAL_BYTES) (by decide),num]
    simp only [cell,GoldilocksExt5.embed,gl_add_ofNat_eq]
  obtain ⟨l,x,hl,hx,px,⟨id,clear,_,mx⟩,rx⟩ := exec_emitAllocB2H alloc k w pw trivial rw'
  obtain ⟨r,y,hr,hy,py,ey,ry⟩ := exec_ext5FromR0 (codeAt_head save) l x px trivial rx
  obtain ⟨a,z,ha,hz,pz,⟨_,ez⟩,rz⟩ := exec_storeMem (save 1 (by decide)) r y py trivial ry
  obtain ⟨c,q,hc,hq,pq,eq,rq⟩ := exec_scaleR0 8 0 (save 2 (by decide)) a z pz trivial rz
  obtain ⟨d,o,hd,ho,po,eo,ro⟩ := exec_movFromR0 3 (by decide) (save 3 (by decide)) c q pq trivial rq
  have src : (w.mem Ram.B2_NEXT_H).c0 = Goldilocks.ofNat (handle s.mem) := by
    rw [mw,memWrite_ne (by decide)]
    exact (gl_ofNat_toNat _).symm
  rw [src,gl_add_ofNat_eq] at mx
  rw [src] at id
  refine ⟨d,o,by omega,by omega,po,?_,ro⟩
  rw [eo,eq,ez,ey]
  simp [VmState.setReg,id,clear,mx,mw,gl_mul_ofNat_eq,
    zero_add_p (a := Ram.BLK_LAST_H) (by decide),counted,cell]
  rw [gl_ofNat_zero,gl_add_zero]

private theorem exec_finish (code : CodeAt prog pc finish) :
    ExecLeadsP prog pubIo memSize tape pc (pc+17) (fun _ => True)
      (fun s u =>
        let id := (s.mem Ram.BLK_LAST_H).c0.toNat
        let prev := (s.mem Ram.BLK_DOM_OR_HPREV).c0.toNat
        let total := (s.mem Ram.BLK_TOTAL_BYTES).c0.toNat
        tape.b2Table id = compress (tape.b2Table prev)
          (packTableBlock tape.packTable id) total.toUInt64 0 false ∧
        u.mem = memWrite s.mem Ram.BLK_DOM_OR_HPREV (s.mem Ram.BLK_LAST_H) ∧
        u.r1 = Goldilocks.ofNat 0) := by
  obtain ⟨apply,rest⟩ := codeAt_split code (n := 13) rfl
  obtain ⟨clear,copy⟩ := codeAt_split rest (n := 2) rfl
  intro fuel s hp _ run
  obtain ⟨f,t,hf,ht,pt,⟨_,_,comp,mem⟩,rt⟩ :=
    exec_emitB2CompressInitClean (by decide) (by decide) (by decide) apply fuel s hp trivial run
  obtain ⟨g,u,hg,hu,pu,eu,ru⟩ :=
    exec_emitSetReg_ne0 (dst := 1) (val := 0) (by decide) (by decide) clear f t pt trivial rt
  obtain ⟨j,v,hj,hv,pv,⟨_,ev⟩,rv⟩ := exec_loadMem (codeAt_head copy) g u pu trivial ru
  obtain ⟨k,w,hk,hw,pw,⟨_,ew⟩,rw'⟩ := exec_storeMem (copy 1 (by decide)) j v pv trivial rv
  refine ⟨k,w,by omega,by omega,pw,⟨comp,?_⟩,rw'⟩
  rw [ew,ev,eu]
  simp [VmState.setReg,mem,zero_add_p (a := Ram.BLK_LAST_H) (by decide),
    zero_add_p (a := Ram.BLK_DOM_OR_HPREV) (by decide)]

private theorem exec_begin (code : CodeAt prog pc (if b = 0 then [] else emitSetReg 1 0)) :
    ExecLeadsS prog pubIo memSize tape pc (pc+(if b = 0 then 0 else 2))
      (fun s => b = 0 → s.r1 = Goldilocks.ofNat 0)
      (fun s u => u.mem = s.mem ∧ u.r1 = Goldilocks.ofNat 0) := by
  intro f s hp init run
  by_cases fresh : b = 0
  · rw [ite_eq_left fresh]
    exact ⟨f,s,le_rfl,le_rfl,hp,⟨rfl,init fresh⟩,run⟩
  · rw [ite_eq_right fresh] at code ⊢
    obtain ⟨g,u,hg,hu,pu,eu,ru⟩ := exec_emitSetReg_ne0 (dst := 1) (val := 0)
      (by decide) (by decide) code f s hp trivial run
    exact ⟨g,u,hg.le,hu.le,pu,by rw [eu]; exact ⟨rfl,rfl⟩,ru⟩

private theorem exec_block (limit : b < 5) (size : xs.length = 16)
    (low : StdRam.APP_BASE ≤ base) (span : base + 16 < Goldilocks.order)
    (len : bs.length+128 < 2^32) (code : CodeAt prog pc (block b)) :
    ExecLeadsP prog pubIo memSize tape pc (pc+(block b).length)
      (fun s => (b = 0 → s.r1 = Goldilocks.ofNat 0) ∧ s.mem Ram.CH_TMP0 = cell base ∧
        (∀ i (hi : i < xs.length), s.mem (base+i) = xs[i]'hi) ∧
        8*(handle s.mem + 26)+8 < Goldilocks.order ∧ Aligned tape s.mem dom bs)
      (fun s u => u.r1 = Goldilocks.ofNat 0 ∧ handle u.mem = handle s.mem + 26 ∧
        Aligned tape u.mem dom (bs ++ part xs b) ∧ MemAgreeOn stable s.mem u.mem) := by
  have width : (if b = 0 then [] else emitSetReg 1 0).length = (if b = 0 then 0 else 2) := by
    split <;> rfl
  obtain ⟨clear,c1⟩ := codeAt_split code width
  obtain ⟨enter,c2⟩ := codeAt_split c1 (n := 16) rfl
  obtain ⟨data,close⟩ := codeAt_split c2 (n := (feed b 8).length) rfl
  intro f s hp ⟨init,ptr,read,room,state⟩ run
  obtain ⟨g,u,hg,hu,pu,⟨mu,zero⟩,ru⟩ := exec_begin clear f s hp init run
  obtain ⟨j,v,hj,hv,pv,⟨mv,zeroV,tag⟩,rv⟩ :=
    exec_setup (n := bs.length) enter g u pu ⟨zero,mu ▸ state.total⟩ ru
  rw [mu] at mv tag
  have before (a : Nat) (ha : stable a) : v.mem a = s.mem a := by
    rw [mv,counted,memWrite_ne ha.2.2.1,memWrite_ne ha.2.1,memWrite_ne ha.1]
  have ptrV := (before _ (by unfold stable; decide)).trans ptr
  have readV (i : Nat) (hi : i < xs.length) : v.mem (base+i) = xs[i] := by
    rw [before _ (by
      unfold stable Ram.BLK_TOTAL_BYTES Ram.B2_NEXT_H Ram.BLK_LAST_H Ram.BLK_DOM_OR_HPREV
      unfold StdRam.APP_BASE at low
      omega),read i hi]
  obtain ⟨k,w,hk,hw,pw,⟨mw,pack⟩,rw'⟩ :=
    exec_feed (h := handle s.mem) bs size limit span (by omega)
      data j v pv ⟨ptrV,zeroV,tag,readV⟩ rv
  obtain ⟨l,x,hl,hx,px,⟨comp,mx,zeroX⟩,rx⟩ := exec_finish close k w pw trivial rw'
  rw [mw] at comp mx
  have saved (a : Nat) (ha : stable a) : x.mem a = s.mem a := by
    rw [mx,memWrite_ne ha.2.2.2,before _ ha]
  have last : v.mem Ram.BLK_LAST_H = cell (handle s.mem) := by rw [mv,counted,memWrite_same]
  have total : v.mem Ram.BLK_TOTAL_BYTES = cell (bs.length+128) := by
    rw [mv,counted,memWrite_ne (by decide),memWrite_ne (by decide),memWrite_same]
  refine ⟨l,x,by omega,by omega,?_,⟨zeroX,?_,?_,saved⟩,rx⟩
  · rw [block,List.length_append,width,List.length_append,List.length_append]
    change x.pc = pc + ((if b = 0 then 0 else 2) + (16 + ((feed b 8).length + 17)))
    simpa only [Nat.add_assoc] using px
  · unfold handle
    rw [mx,memWrite_ne (by decide),mv,counted,memWrite_ne (by decide),memWrite_same]
    exact gl_toNat_ofNat_of_lt (by omega)
  · apply state.next (part_length size limit) len
    · rw [mx,memWrite_ne (by decide),total]
    · rw [mx,memWrite_same]
      have unchanged : v.mem Ram.BLK_DOM_OR_HPREV = s.mem Ram.BLK_DOM_OR_HPREV := by
        rw [mv,counted,memWrite_ne (by decide),memWrite_ne (by decide),memWrite_ne (by decide)]
      rw [unchanged] at comp
      rw [total,last] at comp
      rw [last]
      change tape.b2Table (Goldilocks.ofNat (handle s.mem)).toNat = _
      change tape.b2Table (Goldilocks.ofNat (handle s.mem)).toNat =
        compress _ (packTableBlock _ (Goldilocks.ofNat (handle s.mem)).toNat)
          (Goldilocks.ofNat (bs.length+128)).toNat.toUInt64 0 false at comp
      have hLt : handle s.mem < Goldilocks.order := by omega
      rw [gl_toNat_ofNat_of_lt hLt,pack,gl_toNat_ofNat_of_lt (len.trans (by decide))] at comp
      rw [gl_toNat_ofNat_of_lt hLt]
      exact comp
    · intro a lo _ t p l
      exact saved _ ⟨t,by unfold Ram.B2_NEXT_H; omega,l,p⟩

private theorem exec_blocks (n : Nat) (limit : n ≤ 5) (size : xs.length = 16)
    (low : StdRam.APP_BASE ≤ base) (span : base+16 < Goldilocks.order)
    (len : bs.length+128*n < 2^32) (code : CodeAt prog pc (blocks n)) :
    ExecLeadsS prog pubIo memSize tape pc (pc+(blocks n).length)
      (fun s => s.r1 = Goldilocks.ofNat 0 ∧ s.mem Ram.CH_TMP0 = cell base ∧
        (∀ i (hi : i < xs.length), s.mem (base+i) = xs[i]'hi) ∧
        8*(handle s.mem+26*n)+8 < Goldilocks.order ∧ Aligned tape s.mem dom bs)
      (fun s u => u.r1 = Goldilocks.ofNat 0 ∧ handle u.mem = handle s.mem+26*n ∧
        Aligned tape u.mem dom (bs ++ sent xs n) ∧ MemAgreeOn stable s.mem u.mem) := by
  induction n with
  | zero =>
    intro f s hp ⟨zero,_,_,_,state⟩ run
    exact ⟨f,s,le_rfl,le_rfl,hp,⟨zero,rfl,by simpa [sent] using state,memAgreeOn_refl⟩,run⟩
  | succ n ih =>
    rw [blocks] at code ⊢
    intro f s hp ⟨zero,ptr,read,room,state⟩ run
    obtain ⟨g,u,hg,hu,pu,⟨zeroU,cost,prev,same⟩,ru⟩ :=
      ih (by omega) (by omega) (codeAt_append_left code) f s hp ⟨zero,ptr,read,by omega,state⟩ run
    obtain ⟨j,v,hj,hv,pv,⟨reset,spent,done,preserve⟩,rv⟩ :=
      exec_block (base := base) (b := n) (bs := bs ++ sent xs n) (dom := dom) (by omega) size
        low span (by rw [List.length_append,sent_length size (by omega)]; omega)
        (codeAt_append_right code) g u pu
        ⟨fun _ => zeroU,(same _ (by unfold stable; decide)).trans ptr,fun i hi =>
          (same _ (by
            unfold stable Ram.BLK_TOTAL_BYTES Ram.B2_NEXT_H Ram.BLK_LAST_H Ram.BLK_DOM_OR_HPREV
            unfold StdRam.APP_BASE at low
            omega)).trans (read i hi),by omega,prev⟩ ru
    rw [sent_succ,← List.append_assoc,List.length_append,← Nat.add_assoc]
    exact ⟨j,v,by omega,by omega,pv,⟨reset,by omega,done,memAgreeOn_trans same preserve⟩,rv⟩

private theorem exec_advance (less : 16 ≤ rem) (bound : rem < 2^32)
    (code : CodeAt prog 19697 advance) :
    ExecLeadsP prog pubIo memSize tape 19697 19101
      (fun s => s.r1 = Goldilocks.ofNat 0 ∧ s.mem Ram.CH_TMP0 = cell base ∧
        s.mem Ram.CH_TMP1 = cell rem)
      (fun s u => u.mem = memWrite (memWrite s.mem Ram.CH_TMP0 (cell (base+16)))
        Ram.CH_TMP1 (cell (rem-16))) := by
  intro fuel s hp ⟨zero,ptr,num⟩ run
  obtain ⟨f,t,hf,ht,pt,⟨_,et⟩,rt⟩ := exec_loadMem (codeAt_head code) fuel s hp trivial run
  obtain ⟨g,u,hg,hu,pu,eu,ru⟩ := exec_addi 16 (code 1 (by decide)) f t pt trivial rt
  obtain ⟨j,v,hj,hv,pv,ev,rv⟩ := exec_ext5FromR0 (code 2 (by decide)) g u pu trivial ru
  obtain ⟨k,w,hk,hw,pw,⟨_,ew⟩,rw'⟩ := exec_storeMem (code 3 (by decide)) j v pv trivial rv
  have prev : w.mem = memWrite s.mem Ram.CH_TMP0 (cell (base+16)) ∧ w.r1 = Goldilocks.ofNat 0 := by
    rw [ew,ev,eu,et]
    simp only [zero,zero_add_p (a := Ram.CH_TMP0) (by decide),ptr]
    simp only [cell,GoldilocksExt5.embed,gl_add_ofNat_eq,and_self]
  obtain ⟨l,x,hl,hx,px,⟨_,ex⟩,rx⟩ := exec_loadMem (code 4 (by decide)) k w pw trivial rw'
  obtain ⟨r,y,hr,hy,py,ey,ry⟩ := exec_subi 16 (code 5 (by decide)) l x px trivial rx
  obtain ⟨a,z,ha,hz,pz,ez,rz⟩ := exec_ext5FromR0 (code 6 (by decide)) r y py trivial ry
  obtain ⟨c,q,hc,hq,pq,⟨_,eq⟩,rq⟩ := exec_storeMem (code 7 (by decide)) a z pz trivial rz
  obtain ⟨d,o,hd,ho,po,eo,ro⟩ :=
    exec_jmp (target := 19101) (by decide) (code 8 (by decide)) c q pq trivial rq
  have remain : (Goldilocks.ofNat rem).sub (Goldilocks.ofNat 16) =
      Goldilocks.ofNat (rem-16) := by
    apply gl_eq_of_toNat_eq
    have a := gl_toNat_ofNat_of_lt (bound.trans (by decide))
    have b : (Goldilocks.ofNat 16).toNat = 16 := by decide
    rw [gl_sub_toNat_of_le (by rw [a,b]; exact less),a,b,gl_toNat_ofNat_of_lt
      ((Nat.sub_le rem 16).trans_lt (bound.trans (by decide)))]
  refine ⟨d,o,by omega,by omega,po,?_,ro⟩
  rw [eo,eq,ez,ey,ex]
  simp only [prev.2,zero_add_p (a := Ram.CH_TMP1) (by decide),prev.1,
    memWrite_ne (show Ram.CH_TMP1 ≠ Ram.CH_TMP0 by decide),num]
  simp only [cell,GoldilocksExt5.embed,remain]

/-- Exact memory preserved when a complete chunk advances both cursors. -/
def frame (a : Nat) : Prop :=
  a ≠ Ram.CH_TMP0 ∧ a ≠ Ram.CH_TMP1 ∧ a ≠ Ram.BLK_TOTAL_BYTES ∧
  a ≠ Ram.B2_NEXT_H ∧ a ≠ Ram.BLK_LAST_H ∧ a ≠ Ram.BLK_DOM_OR_HPREV

/-- Process one non-final group of sixteen extension elements, streaming
their original eighty words and leaving the remaining element(s) for
subsequent iterations. -/
theorem exec_chunk (size : xs.length = 16)
    (low : StdRam.APP_BASE ≤ base) (span : base+16 < Goldilocks.order)
    (more : 17 ≤ rem) (bound : rem < 2^32)
    (len : bs.length+640 < 2^32) (code : CodeAt prog 19101 main) :
    ExecLeadsP prog pubIo memSize tape 19108 19101
      (fun s => s.r1 = Goldilocks.ofNat 0 ∧ s.mem Ram.CH_TMP0 = cell base ∧
        s.mem Ram.CH_TMP1 = cell rem ∧ (∀ i (hi : i < xs.length), s.mem (base+i) = xs[i]'hi) ∧
        8*(handle s.mem+130)+8 < Goldilocks.order ∧ Aligned tape s.mem dom bs)
      (fun s u => u.mem Ram.CH_TMP0 = cell (base+16) ∧ u.mem Ram.CH_TMP1 = cell (rem-16) ∧
        handle u.mem = handle s.mem+130 ∧ Aligned tape u.mem dom (bs ++ xs.flatMap ExtSlow.bytes) ∧
        MemAgreeOn frame s.mem u.mem) := by
  obtain ⟨_,body⟩ := codeAt_split code (n := 7) rfl
  obtain ⟨head,tail⟩ := codeAt_split body (n := 589) rfl
  intro f s hp ⟨zero,ptr,num,read,room,state⟩ run
  obtain ⟨g,t,hg,ht,pt,⟨reset,cost,aligned,keep⟩,rt⟩ :=
    exec_blocks (pc := 19108) (bs := bs) (dom := dom) 5 le_rfl size low span len head f s hp
      ⟨zero,ptr,read,room,state⟩ run
  obtain ⟨j,u,hj,hu,pu,mu,ru⟩ :=
    exec_advance (base := base) (by omega) bound tail g t pt
      ⟨reset,(keep _ (by unfold stable; decide)).trans ptr,(keep _ (by unfold stable; decide)).trans num⟩ rt
  rw [sent_all size] at aligned
  refine ⟨j,u,by omega,by omega,pu,⟨?_,?_,?_,aligned.keep ?_,?_⟩,ru⟩
  · rw [mu,memWrite_ne (by decide),memWrite_same]
  · rw [mu,memWrite_same]
  · unfold handle
    rw [mu,memWrite_ne (by decide),memWrite_ne (by decide)]
    exact cost
  · intro a _ hi
    rw [mu,memWrite_ne (by unfold Ram.CH_TMP1; omega),memWrite_ne (by unfold Ram.CH_TMP0; omega)]
  · intro a ha
    rw [mu,memWrite_ne ha.2.1,memWrite_ne ha.1,keep _ ha.2.2]

private theorem payload_length (vs : List GoldilocksExt5) :
    (vs.flatMap ExtSlow.bytes).length = 40*vs.length := by
  induction vs with
  | nil => rfl
  | cons x vs ih =>
    rw [List.flatMap_cons,List.length_append,ExtSlow.bytes_length,ih,List.length_cons]
    omega

private theorem later_cells {m u : Mem}
    (stable : MemAgreeOn frame m u) (low : StdRam.APP_BASE ≤ base)
    (data : ∀ i (hi : i < xs.length), m (base+i) = xs[i]'hi) :
    ∀ i (hi : i < (xs.drop 16).length), u (base+16+i) = (xs.drop 16)[i]'hi := by
  intro i hi
  rw [List.getElem_drop,Nat.add_assoc,stable _ (by
    unfold frame Ram.CH_TMP0 Ram.CH_TMP1 Ram.BLK_TOTAL_BYTES Ram.B2_NEXT_H Ram.BLK_LAST_H
      Ram.BLK_DOM_OR_HPREV
    unfold StdRam.APP_BASE at low
    omega)]
  exact data _ _

private theorem iterations (n : Nat) (chunks : (xs.length-1)/16 = n)
    (pos : 0 < xs.length) (bound : xs.length < 2^32)
    (low : StdRam.APP_BASE ≤ base) (span : base + xs.length < Goldilocks.order)
    (len : bs.length+40*xs.length < 2^32) (code : CodeAt prog 19101 main) :
    ExecLeadsP prog pubIo memSize tape 19101 19706
      (fun s => s.mem Ram.CH_TMP0 = cell base ∧ s.mem Ram.CH_TMP1 = cell xs.length ∧
        (∀ i (hi : i < xs.length), s.mem (base+i) = xs[i]'hi) ∧
        8*(handle s.mem+130*n)+8 < Goldilocks.order ∧ Aligned tape s.mem dom bs)
      (fun s u => ∃ used tail : List GoldilocksExt5,
        xs = used ++ tail ∧ used.length = 16*n ∧
        0 < tail.length ∧ tail.length ≤ 16 ∧
        u.mem Ram.CH_TMP0 = cell (base+used.length) ∧ u.mem Ram.CH_TMP1 = cell tail.length ∧
        (∀ i (hi : i < tail.length), u.mem (base+used.length+i) = tail[i]'hi) ∧
        handle u.mem = handle s.mem+130*n ∧ Aligned tape u.mem dom (bs ++ used.flatMap ExtSlow.bytes) ∧
        MemAgreeOn frame s.mem u.mem) := by
  induction n generalizing xs base bs with
  | zero =>
    intro f s hp ⟨ptr,num,read,_,state⟩ run
    obtain ⟨g,t,hg,ht,pt,⟨mt,_⟩,rt⟩ :=
      exec_guard bound (codeAt_append_left code) f s hp num run
    rw [ite_eq_left (by omega)] at pt
    refine ⟨g,t,hg,ht,pt,⟨[],xs,rfl,rfl,pos,by omega,?_⟩,rt⟩
    rw [mt,List.flatMap_nil,List.append_nil]
    exact ⟨ptr,num,read,rfl,state,memAgreeOn_refl⟩
  | succ n ih =>
    intro f s hp ⟨ptr,num,read,room,state⟩ run
    have more : 17 ≤ xs.length := by omega
    have size : (xs.take 16).length = 16 := by rw [List.length_take]; omega
    have rest : (xs.drop 16).length = xs.length-16 := List.length_drop
    obtain ⟨g,t,hg,ht,pt,⟨mt,zero⟩,rt⟩ :=
      exec_guard bound (codeAt_append_left code) f s hp num run
    rw [ite_eq_right (Nat.not_lt.mpr more)] at pt
    obtain ⟨j,v,hj,hv,pv,⟨cur,rem,cost,next,kept⟩,rv⟩ :=
      exec_chunk (dom := dom) (bs := bs) size low (by omega) more bound (by omega) code
        g t pt ⟨zero more,mt ▸ ptr,mt ▸ num,by
          intro i hi
          rw [mt,List.getElem_take]
          exact read _ _,by rw [mt]; omega,mt ▸ state⟩ rt
    rw [mt] at cost kept
    obtain ⟨k,w,hk,hw,pw,⟨used,tail,split,done,hpos,hsize,ptr',num',read',spent,final,app⟩,rw'⟩ :=
      ih (xs := xs.drop 16) (base := base+16) (bs := bs ++ (xs.take 16).flatMap ExtSlow.bytes)
        (by omega) (by omega) (by omega) (by omega) (by omega)
        (by rw [List.length_append,payload_length]; omega)
        j v pv ⟨cur,by rw [rest]; exact rem,later_cells kept low read,by omega,next⟩ rv
    refine ⟨k,w,by omega,by omega,pw,
      ⟨xs.take 16 ++ used,tail,?_,?_,hpos,hsize,?_,num',?_,?_,?_,memAgreeOn_trans kept app⟩,rw'⟩
    · rw [List.append_assoc,← split,List.take_append_drop]
    · rw [List.length_append,size,done]; omega
    · rw [List.length_append,size,← Nat.add_assoc]
      exact ptr'
    · rw [List.length_append,size,← Nat.add_assoc base]
      exact read'
    · omega
    · rw [List.flatMap_append,← List.append_assoc]
      exact final

/-- The bulk loop never consumes the last extension element. It exits at
the tail loop with between one and sixteen values in the same order and
with the exact stream digest for the consumed prefix. -/
theorem exec_bulk (pos : 0 < xs.length) (bound : xs.length < 2^32)
    (low : StdRam.APP_BASE ≤ base) (span : base + xs.length < Goldilocks.order)
    (len : bs.length+40*xs.length < 2^32) (code : CodeAt prog 19101 main) :
    ExecLeadsP prog pubIo memSize tape 19101 19706
      (fun s => s.mem Ram.CH_TMP0 = cell base ∧ s.mem Ram.CH_TMP1 = cell xs.length ∧
        (∀ i (hi : i < xs.length), s.mem (base+i) = xs[i]'hi) ∧
        8*(handle s.mem+130*((xs.length-1)/16))+8 < Goldilocks.order ∧ Aligned tape s.mem dom bs)
      (fun s u => ∃ used tail : List GoldilocksExt5,
        xs = used ++ tail ∧ used.length = 16*((xs.length-1)/16) ∧
        0 < tail.length ∧ tail.length ≤ 16 ∧
        u.mem Ram.CH_TMP0 = cell (base+used.length) ∧ u.mem Ram.CH_TMP1 = cell tail.length ∧
        (∀ i (hi : i < tail.length), u.mem (base+used.length+i) = tail[i]'hi) ∧
        handle u.mem = handle s.mem+130*((xs.length-1)/16) ∧
        Aligned tape u.mem dom (bs ++ used.flatMap ExtSlow.bytes) ∧
        MemAgreeOn frame s.mem u.mem) :=
  iterations _ rfl pos bound low span len code

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.ExtBulk.exec_chunk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exec_chunk

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.ExtBulk.exec_bulk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exec_bulk

end Cryptix.CertiWHIR.Exec.Hop3Rom.ExtBulk

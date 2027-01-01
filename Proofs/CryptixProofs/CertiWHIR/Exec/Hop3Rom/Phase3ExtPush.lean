import CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3ExtFast
import CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3ExtAligned

/-! # Five-limb streaming at ordinary and bulk block boundaries

At an ordinary boundary, the stream still owns the final buffered block.
A direct bulk feed has instead compressed that block and reset the word
index. The next extension input is nonempty and restores the ordinary
lazy invariant in both cases.
-/

set_option autoImplicit false
set_option maxRecDepth 8192

namespace Cryptix.CertiWHIR.Exec.Hop3Rom

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Blake2b
open Cryptix.CertiFRI.P3.LittleEndian Cryptix.CertiFRI.P3.V7
open Cryptix.CertiWHIR.Blake2b512Air Cryptix.CertiWHIR.Hop4Air Cryptix.CertiWHIR.Hop3Air
open Cryptix.CertiWHIR.Exec.Ext5AirSound Cryptix.CertiWHIR.Exec.Hop4AirSound
open private ExtFast.fill ExtFast.fill_stream ExtFast.stamp ExtFast.stamp_clean ExtFast.idx
  ExtFast.aligned ExtFast.fields ExtFast.reserved ExtFast.away ExtFast.entry
  from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3ExtFast

variable {prog : Array VmInstr} {tape : VmTape} {pubIo : PubIoMap} {memSize : Nat}
  {sp ret dom : Nat} {m : Nat → GoldilocksExt5} {bs : List UInt8} {v : GoldilocksExt5}

namespace ExtPush

private theorem first_word (x : Goldilocks) :
    word64 ⟨(bs ++ Wire.encFelt x).toArray⟩ bs.length = x.val := by
  let acc : ByteArray := ⟨bs.toArray⟩
  have eq : Goldilocks.pushBytes acc x = ⟨(bs ++ Wire.encFelt x).toArray⟩ := by
    apply ByteArray.ext
    apply Array.toList_inj.mp
    change (pushWord64 acc x.val).data.toList = _
    rw [pushWord64_eq_append_encU64]
    simp only [acc]
    rfl
  have size : acc.size = bs.length := by simp [acc,ByteArray.size]
  rw [← eq,← size]
  exact word64_pushBytes_here _ _

private theorem first (x : Goldilocks) (a : ExtBulk.Aligned tape m dom bs)
    (len : bs.length+8 < 2^32) :
    let dst := ExtFast.stamp (memWrite m (Ram.BLK_W+0) (ExtFast.entry x)) 1 (bs.length+8)
    B2StreamInv tape dst dom (bs ++ Wire.encFelt x) := by
  intro dst
  have pos := a.positive
  have eq := a.multiple
  have sz : (bs ++ Wire.encFelt x).length = bs.length + 8 := by rw [List.length_append]; rfl
  have n : b2NumFull (bs ++ Wire.encFelt x).length = bs.length / 128 := by
    rw [sz]
    unfold b2NumFull; split <;> omega
  have nonzero : bs.length / 128 ≠ 0 := by omega
  have rem : bs.length + 8 - 128*(bs.length/128) = 8 := by omega
  have kept (i : Nat) (a1 : i ≠ Ram.BLK_TOTAL_BYTES) (a2 : i ≠ Ram.BLK_WORD_IDX)
      (a3 : i ≠ Ram.BLK_W+0) : dst i = m i := by
    unfold dst ExtFast.stamp
    rw [memWrite_ne a1,memWrite_ne a2,memWrite_ne a3]
  unfold B2StreamInv
  dsimp only
  rw [n,sz,rem,ite_eq_right nonzero,ite_eq_right nonzero]
  refine ⟨a.domain,len,?_,(kept _ (by decide) (by decide) (by decide)).trans a.first,?_,?_,
    (kept _ (by decide) (by decide) (by decide)).trans a.offset,
    (kept _ (by decide) (by decide) (by decide)).trans a.tmp,
    (kept _ (by decide) (by decide) (by decide)).trans a.mul,?_,?_,?_⟩
  · unfold dst ExtFast.stamp; rw [memWrite_same]
  · rw [kept _ (by decide) (by decide) (by decide),a.chain]
    exact congrArg Prod.fst (chainBlocks_congr (blake2bDomainH0 dom) _ _ 0 0 0 (bs.length/128)
      (fun i hi => by rw [Nat.zero_add]; exact (bytesBlock_append_prefix bs _ i (by omega)).symm))
  · unfold dst ExtFast.stamp
    rw [memWrite_ne (by decide),memWrite_same]
  · intro i hi
    have zero : i = 0 := by omega
    subst i
    unfold dst ExtFast.stamp
    rw [memWrite_ne (by decide),memWrite_ne (by decide),memWrite_same,
      blockWord_bytesBlock _ _ _ (by decide),Nat.mul_zero,Nat.add_zero,← eq,first_word]
    rfl
  · intro i hi lim
    rw [kept _ (by unfold Ram.BLK_W Ram.BLK_TOTAL_BYTES; omega)
      (by unfold Ram.BLK_W Ram.BLK_WORD_IDX; omega) (by omega)]
    exact a.words _ lim
  · rw [ite_eq_left (by decide : 8 / 8 < 16),blockWord_bytesBlock _ _ _ (by decide),
      word64_zero_of_ge (by rw [sz]; omega)]
    exact ⟨(kept _ (by decide) (by decide) (by decide)).trans a.low,
      (kept _ (by decide) (by decide) (by decide)).trans a.high⟩

private theorem preserved {a : Nat} {left right : Nat → GoldilocksExt5}
    (h : left a = right a) (i : Nat) (xs : List Goldilocks) :
    ExtFast.fill left i xs a = ExtFast.fill right i xs a := by
  induction xs generalizing i left right with
  | nil => exact h
  | cons x xs ih =>
    apply ih
    by_cases eq : a = Ram.BLK_W+i
    · rw [eq,memWrite_same,memWrite_same]
    · rw [memWrite_ne eq,memWrite_ne eq,h]

private theorem recover (a : ExtBulk.Aligned tape m dom bs)
    (len : bs.length+40 < 2^32) (v : GoldilocksExt5) (ret : Nat) :
    B2StreamInv tape
      (ExtFast.fill (ExtFast.reserved m ret 0 bs.length v) 0 (ExtFast.fields v))
      dom (bs ++ ExtSlow.bytes v) := by
  have mult := a.multiple
  have sz : (bs ++ Wire.encFelt v.c0).length = bs.length+8 := by rw [List.length_append]; rfl
  have index : ExtFast.idx (bs ++ Wire.encFelt v.c0) = 1 := by
    unfold ExtFast.idx
    rw [sz]
    unfold b2NumFull
    split <;> omega
  have aligned : ExtFast.aligned (bs ++ Wire.encFelt v.c0) := by
    unfold ExtFast.aligned
    rw [sz]
    unfold b2NumFull
    split <;> omega
  let tail := [v.c1,v.c2,v.c3,v.c4]
  have n : tail.length = 4 := rfl
  have initial := first v.c0 a (by omega)
  dsimp only at initial
  have valid : B2StreamInv tape
      (ExtFast.stamp (memWrite m (Ram.BLK_W+0) (ExtFast.entry v.c0))
        (ExtFast.idx (bs ++ Wire.encFelt v.c0)) (bs ++ Wire.encFelt v.c0).length)
      dom (bs ++ Wire.encFelt v.c0) := by rw [index,sz]; exact initial
  have more := ExtFast.fill_stream tail valid aligned (by omega) (by omega)
  rw [index,sz,n,show bs.length+8+8*4 = bs.length+40 by omega,List.append_assoc] at more
  have whole : B2StreamInv tape
      (ExtFast.stamp (ExtFast.fill m 0 (ExtFast.fields v)) 5 (bs.length+40))
      dom (bs ++ ExtSlow.bytes v) := more
  refine b2StreamInv_congr_blk ?_ whole
  intro addr ha
  have small : addr ≤ 71 := by
    unfold Ram.BLK_TOTAL_BYTES Ram.BLK_IS_FIRST Ram.BLK_DOM_OR_HPREV Ram.BLK_WORD_IDX
      Ram.BLK_BYTE_IN_WORD Ram.BLK_TMP Ram.BLK_BYTE_MUL Ram.BLK_CUR_LO Ram.BLK_CUR_HI Ram.BLK_W at ha
    omega
  have n11 : addr ≠ StdRam.S11 := by unfold StdRam.S11; omega
  have n12 : addr ≠ StdRam.S12 := by unfold StdRam.S12; omega
  have space : 0 + (ExtFast.fields v).length ≤ 16 := by change 0 + 5 ≤ 16; decide
  by_cases total : addr = Ram.BLK_TOTAL_BYTES
  · subst addr
    rw [ExtFast.away (.inr (by decide)) _ space,ExtFast.reserved,memWrite_ne n11]
    unfold ExtFast.stamp
    rw [memWrite_same,memWrite_same]
  by_cases index : addr = Ram.BLK_WORD_IDX
  · subst addr
    rw [ExtFast.away (.inr (by decide)) _ space,ExtFast.reserved,memWrite_ne n11]
    unfold ExtFast.stamp
    simp only [memWrite_ne total,memWrite_same]
  unfold ExtFast.stamp
  rw [memWrite_ne total,memWrite_ne index]
  apply preserved
  unfold ExtFast.reserved ExtFast.stamp
  rw [memWrite_ne n11,memWrite_ne total,memWrite_ne index,memWrite_ne n12]

private theorem saved (hi : sp+6 < 42) {a : Nat} (keep : ExtSlow.frame sp a) : ExtFast.frame a := by
  unfold ExtSlow.frame Ram.CALL_STACK_BASE StdRam.APP_BASE at keep
  unfold ExtFast.frame StdRam.S11 StdRam.S12 Ram.BLK_TOTAL_BYTES Ram.BLK_WORD_IDX Ram.BLK_W
  omega

/-- Both production branches write exactly the same byte sequence. -/
theorem exec_push (sub : Hop3B2SubsCode prog ProductionRom.b2) (lo : 10 ≤ sp)
    (hi : sp+6 < 42) (retOrd : ret < Goldilocks.order) (len : bs.length+40 < 2^32)
    (fast : CodeAt prog 22729 ExtFast.main) (slow : CodeAt prog 22826 ExtSlow.main) :
    ExecLeadsP prog pubIo memSize tape 22729 ret
      (fun s => s.r3 = Goldilocks.ofNat ret ∧
        s.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧ s.mem Ram.ARG0 = v ∧
        8*((s.mem Ram.B2_NEXT_H).c0.toNat+1040)+8 < Goldilocks.order ∧
        B2StreamInv tape s.mem dom bs)
      (fun s u => u.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        (u.mem Ram.B2_NEXT_H).c0.toNat ≤ (s.mem Ram.B2_NEXT_H).c0.toNat+1040 ∧
        B2StreamInv tape u.mem dom (bs ++ ExtSlow.bytes v) ∧
        MemAgreeOn (ExtSlow.frame sp) s.mem u.mem) := by
  intro f s hp ⟨addr,stack,input,budget,inv⟩ run
  obtain ⟨g,u,hg,hu,branch,ru⟩ := ExtFast.dispatch retOrd len fast hp addr input inv run
  rcases branch with ⟨pu,mu,r3⟩ | ⟨pu,stream,app⟩
  · obtain ⟨j,y,hj,hy,py,post,ry⟩ :=
      ExtSlow.exec_slow (domId := dom) (v := v) sub lo hi retOrd len slow g u pu
        (by dsimp only; rw [mu]; exact ⟨r3.trans addr,stack,input,budget,inv⟩) ru
    rw [mu] at post
    exact ⟨j,y,hj.trans hg,hu.trans hy,py,post,ry⟩
  · exact ⟨g,u,hg,hu,pu,⟨(app _ (by unfold ExtFast.frame; decide)).trans stack,
      by rw [app _ (by unfold ExtFast.frame; decide)]; omega,stream,fun a ha => app a (saved hi ha)⟩,ru⟩

/-- After direct compression the first nonempty tail reestablishes the
ordinary invariant and does not allocate a new handle. -/
theorem exec_after_flush (hi : sp+6 < 42) (retOrd : ret < Goldilocks.order)
    (len : bs.length+40 < 2^32) (fast : CodeAt prog 22729 ExtFast.main) :
    ExecLeadsP prog pubIo memSize tape 22729 ret
      (fun s => s.r3 = Goldilocks.ofNat ret ∧
        s.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧ s.mem Ram.ARG0 = v ∧
        ExtBulk.Aligned tape s.mem dom bs)
      (fun s u => u.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        u.mem Ram.B2_NEXT_H = s.mem Ram.B2_NEXT_H ∧
        B2StreamInv tape u.mem dom (bs ++ ExtSlow.bytes v) ∧
        MemAgreeOn (ExtSlow.frame sp) s.mem u.mem) := by
  intro f s hp ⟨addr,stack,input,inv⟩ run
  obtain ⟨g,u,hg,hu,pu,⟨mu,app⟩,ru⟩ :=
    ExtFast.after_flush (v := v) (len := bs.length) retOrd fast f s hp
      ⟨addr,input,inv.index,inv.offset,inv.total⟩ run
  exact ⟨g,u,hg,hu,pu,⟨(app _ (by unfold ExtFast.frame; decide)).trans stack,
    app _ (by unfold ExtFast.frame; decide),by rw [mu]; exact recover inv len v ret,
    fun a ha => app a (saved hi ha)⟩,ru⟩

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.ExtPush.exec_push' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exec_push

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.ExtPush.exec_after_flush' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exec_after_flush

end ExtPush
end Cryptix.CertiWHIR.Exec.Hop3Rom

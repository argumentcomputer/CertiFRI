import CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3ExtSlow

/-! # Fully flushed block state in the extension slice loop

The ordinary stream retains the last block to set the final flag at
finalization. The bulk branch has confirmed at least one further element
and can compress the whole current block before streaming five more.
-/

set_option autoImplicit false

namespace Cryptix.CertiWHIR.Exec.Hop3Rom.ExtBulk

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Blake2b
open Cryptix.CertiFRI.P3.LittleEndian Cryptix.CertiFRI.P3.V7 Cryptix.CertiWHIR.Blake2b512Air
open Cryptix.CertiWHIR.Hop4Air Cryptix.CertiWHIR.Hop3Air
open Cryptix.CertiWHIR.Exec.Ext5AirSound Cryptix.CertiWHIR.Exec.Hop4AirSound
open ProductionRom (b2)
open private b2_chainBlocks_flush_pref from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Blake2bPushWord

variable {prog : Array VmInstr} {pubIo : PubIoMap} {memSize : Nat} {tape : VmTape}
  {sp dom : Nat} {bs : List UInt8}

/-- The exact state immediately after a non-final full-block flush. -/
structure Aligned (tape : VmTape) (m : Nat → GoldilocksExt5) (dom : Nat) (bs : List UInt8) : Prop where
  domain : dom < numBlake2bDomains
  size : bs.length < 2 ^ 32
  positive : 0 < bs.length
  multiple : bs.length = 128 * (bs.length / 128)
  total : m Ram.BLK_TOTAL_BYTES = GoldilocksExt5.embed (Goldilocks.ofNat bs.length)
  first : m Ram.BLK_IS_FIRST = GoldilocksExt5.embed (Goldilocks.ofNat 0)
  chain : tape.b2Table (m Ram.BLK_DOM_OR_HPREV).c0.toNat =
    (chainBlocks (blake2bDomainH0 dom) (fun i => bytesBlock ⟨bs.toArray⟩ (128*i)) 0 0 0 (bs.length/128)).1
  words : ∀ i < 16, m (Ram.BLK_W+i) = GoldilocksExt5.zero
  index : m Ram.BLK_WORD_IDX = GoldilocksExt5.embed (Goldilocks.ofNat 0)
  offset : m Ram.BLK_BYTE_IN_WORD = GoldilocksExt5.embed (Goldilocks.ofNat 0)
  low : m Ram.BLK_CUR_LO = GoldilocksExt5.embed (Goldilocks.ofNat 0)
  high : m Ram.BLK_CUR_HI = GoldilocksExt5.embed (Goldilocks.ofNat 0)
  tmp : m Ram.BLK_TMP = GoldilocksExt5.embed (Goldilocks.ofNat 0)
  mul : m Ram.BLK_BYTE_MUL = GoldilocksExt5.embed (Goldilocks.ofNat 1)

theorem Aligned.keep {m n : Nat → GoldilocksExt5} (state : Aligned tape m dom bs)
    (same : ∀ a, 46 ≤ a → a ≤ 71 → n a = m a) : Aligned tape n dom bs := by
  refine ⟨state.domain,state.size,state.positive,state.multiple,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [same _ (by decide) (by decide),state.total]
  · rw [same _ (by decide) (by decide),state.first]
  · rw [same _ (by decide) (by decide),state.chain]
  · intro i hi
    rw [same _ (by unfold Ram.BLK_W; omega) (by unfold Ram.BLK_W; omega),state.words i hi]
  · rw [same _ (by decide) (by decide),state.index]
  · rw [same _ (by decide) (by decide),state.offset]
  · rw [same _ (by decide) (by decide),state.low]
  · rw [same _ (by decide) (by decide),state.high]
  · rw [same _ (by decide) (by decide),state.tmp]
  · rw [same _ (by decide) (by decide),state.mul]

/-- Compute the state for the first bulk iteration. The complete last
buffer is flushed with the non-final flag selected by the slice routine. -/
theorem exec_flush (sub : Hop3B2SubsCode prog b2)
    (lo : 10 ≤ sp) (hi : sp+3 < 42) :
    ExecLeadsP prog pubIo memSize tape b2.flushPc 19101
      (fun s => s.r3 = Goldilocks.ofNat 19101 ∧
        s.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        s.mem Ram.B2_S0 = GoldilocksExt5.embed (Goldilocks.ofNat 0) ∧
        s.mem Ram.BLK_WORD_IDX = GoldilocksExt5.embed (Goldilocks.ofNat 16) ∧
        8*(s.mem Ram.B2_NEXT_H).c0.toNat+8 < Goldilocks.order ∧
        B2StreamInv tape s.mem dom bs)
      (fun s u => u.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        (u.mem Ram.B2_NEXT_H).c0.toNat = (s.mem Ram.B2_NEXT_H).c0.toNat+26 ∧
        Aligned tape u.mem dom bs ∧ MemAgreeOn (ExtSlow.frame sp) s.mem u.mem) := by
  intro f s hp ⟨ra,stack,mode,idx,room,stream⟩ run
  let nf := b2NumFull bs.length
  have ⟨_,rem⟩ := b2NumFull_le_rem bs.length
  have full : bs.length - 128*nf = 128 := by
    have eq := congrArg (fun w => w.c0.toNat) (stream.2.2.2.2.2.1.symm.trans idx)
    change (Goldilocks.ofNat ((bs.length - 128*nf)/8)).toNat = (Goldilocks.ofNat 16).toNat at eq
    change bs.length - 128*nf ≤ 128 at rem
    rw [gl_toNat_ofNat_of_lt (by rw [gl_order_val]; omega),gl_toNat_ofNat_of_lt (by decide)] at eq
    omega
  have ⟨_,pos,mul⟩ := b2NumFull_append_full full
  change bs.length = 128 * (nf+1) at mul
  have valid : 128*(nf+1) < 2^32 := by rw [← mul]; exact stream.2.1
  obtain ⟨g,u,hg,hu,pu,⟨_,_,comp,_,prev,first,total,next,zero,sp',app⟩,ru⟩ :=
    exec_subB2FlushBlock (retPc := 19101) (sp := sp) (isFirst := decide (nf = 0)) (f0 := false)
      (blk := bytesBlock ⟨bs.toArray⟩ (128*nf))
      (by decide) sub.flushOrd sub.feed5Ord (by decide) sub.feed8Ord sub.zeroOrd
      lo hi sub.cFeed5 sub.cFeed8 sub.cZero sub.cFlush f s hp
      ⟨ra,stack,room,by rw [stream.2.2.2.1]; simp [nf],mode,
        fun w hw => stream.2.2.2.2.2.2.2.2.2.1 w (by change w < (bs.length-128*nf)/8; omega)⟩ run
  have totalNat : (s.mem Ram.BLK_TOTAL_BYTES).c0.toNat = 128*(nf+1) := by
    rw [stream.2.2.1,← mul]
    exact gl_toNat_ofNat_of_lt (stream.2.1.trans (by decide))
  rw [totalNat] at comp
  obtain ⟨words,index,offset,low,high,tmp,scale⟩ := zero rfl
  refine ⟨g,u,hg,hu,pu,⟨sp'.trans stack,?_,⟨stream.1,stream.2.1,pos,by omega,
    total.trans stream.2.2.1,first,?_,words,index,offset,low,high,tmp,scale⟩,?_⟩,ru⟩
  · rw [next]
    change ((s.mem Ram.B2_NEXT_H).c0.add (Goldilocks.ofNat 26)).toNat = _
    have bound : (s.mem Ram.B2_NEXT_H).c0.toNat+26 < Goldilocks.order := by
      rw [gl_order_val] at room ⊢
      omega
    rw [← gl_toNat_ofNat_of_lt bound,← gl_add_ofNat_eq,gl_ofNat_toNat]
  · rw [prev,show bs.length/128 = nf+1 by omega]
    exact b2_chainBlocks_flush_pref (mem := s.mem) (bs := bs) stream.1 valid
      (fun _ _ => rfl) stream.2.2.2.2.1 comp
  · intro a ha
    apply app
    refine ⟨?_,?_,?_⟩
    · unfold ExtSlow.frame Ram.CALL_STACK_BASE StdRam.APP_BASE at ha
      unfold Ram.SP; omega
    · unfold ExtSlow.frame Ram.CALL_STACK_BASE StdRam.APP_BASE at ha
      unfold B2StreamFootprint
      dsimp only [Ram.B2_NEXT_H, Ram.SCRATCH0, Ram.RET0, Ram.B2_S0, Ram.B2_S1, StdRam.S14,
        Ram.BLK_TOTAL_BYTES, Ram.BLK_IS_FIRST, Ram.BLK_DOM_OR_HPREV, Ram.BLK_LAST_H,
        Ram.BLK_WORD_IDX, Ram.BLK_BYTE_IN_WORD, Ram.BLK_CUR_LO, Ram.BLK_CUR_HI,
        Ram.BLK_BYTE_MUL, Ram.BLK_TMP, Ram.BLK_W]
      omega
    · unfold ExtSlow.frame Ram.CALL_STACK_BASE StdRam.APP_BASE at ha
      unfold Ram.CALL_STACK_BASE
      omega

/-- Relate one additional non-final compression to the whole byte prefix.
The bulk instructions do not touch the cleared staging words. -/
theorem Aligned.next {m n : Nat → GoldilocksExt5} {more : List UInt8}
    (state : Aligned tape m dom bs) (width : more.length = 128)
    (len : bs.length + 128 < 2^32)
    (total : n Ram.BLK_TOTAL_BYTES = GoldilocksExt5.embed (Goldilocks.ofNat (bs.length + 128)))
    (comp : tape.b2Table (n Ram.BLK_DOM_OR_HPREV).c0.toNat =
      compress (tape.b2Table (m Ram.BLK_DOM_OR_HPREV).c0.toNat)
        (bytesBlock ⟨(bs ++ more).toArray⟩ bs.length) (bs.length+128).toUInt64 0 false)
    (same : ∀ a, 46 ≤ a → a ≤ 71 → a ≠ Ram.BLK_TOTAL_BYTES → a ≠ Ram.BLK_DOM_OR_HPREV →
      a ≠ Ram.BLK_LAST_H → n a = m a) :
    Aligned tape n dom (bs ++ more) := by
  have pos := state.positive
  have eq := state.multiple
  let k := bs.length/128
  have nz : k ≠ 0 := by unfold k; omega
  have longer : (bs ++ more).length = bs.length+128 := by rw [List.length_append,width]
  have size : (bs ++ more).length = 128 * (k+1) := by unfold k; omega
  refine ⟨state.domain,by omega,by omega,by omega,by rw [longer,total],?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [same _ (by decide) (by decide) (by decide) (by decide) (by decide),state.first]
  · rw [show (bs ++ more).length / 128 = k+1 by omega]
    apply b2_chainBlocks_flush_pref (nf := k) (mem := m) (bs := bs) state.domain (by omega)
    · intro i hi
      exact bytesBlock_append_prefix _ _ _ (by unfold k at hi; omega)
    · rw [ite_eq_right nz]
      exact state.chain
    · rw [ite_eq_right (by simpa using nz),show 128*k = bs.length from eq.symm,
        show 128*(k+1) = bs.length+128 by omega]
      exact comp
  · intro i hi
    rw [same _ (by unfold Ram.BLK_W; omega) (by unfold Ram.BLK_W; omega)
      (by unfold Ram.BLK_W Ram.BLK_TOTAL_BYTES; omega)
      (by unfold Ram.BLK_W Ram.BLK_DOM_OR_HPREV; omega)
      (by unfold Ram.BLK_W Ram.BLK_LAST_H; omega),state.words i hi]
  · rw [same _ (by decide) (by decide) (by decide) (by decide) (by decide),state.index]
  · rw [same _ (by decide) (by decide) (by decide) (by decide) (by decide),state.offset]
  · rw [same _ (by decide) (by decide) (by decide) (by decide) (by decide),state.low]
  · rw [same _ (by decide) (by decide) (by decide) (by decide) (by decide),state.high]
  · rw [same _ (by decide) (by decide) (by decide) (by decide) (by decide),state.tmp]
  · rw [same _ (by decide) (by decide) (by decide) (by decide) (by decide),state.mul]

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.ExtBulk.Aligned.keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aligned.keep

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.ExtBulk.exec_flush' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exec_flush

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.ExtBulk.Aligned.next' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aligned.next

end Cryptix.CertiWHIR.Exec.Hop3Rom.ExtBulk

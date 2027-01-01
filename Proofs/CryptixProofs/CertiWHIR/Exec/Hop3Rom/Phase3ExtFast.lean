import CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3ReadState

/-! # The aligned five-limb observation path

The fast branch writes all 40 bytes into an existing lazy block. A
representation with a partially filled word or fewer than five free
words instead enters the scalar path with the original input untouched.
-/

set_option autoImplicit false
set_option maxRecDepth 8192

namespace Cryptix.CertiWHIR.Exec.Hop3Rom

open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Blake2b Cryptix.CertiFRI.P3.V7
open Cryptix.CertiWHIR.Blake2b512Air Cryptix.CertiWHIR.Hop4Air Cryptix.CertiWHIR.Hop3Air
open Cryptix.CertiWHIR.Exec.Ext5AirSound Cryptix.CertiWHIR.Exec.Hop4AirSound
open private ReadState.get_zero ReadState.put_zero
  from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3ReadState

namespace ExtFast

private abbrev Mem := Nat → GoldilocksExt5
private abbrev cell (n : Nat) := GoldilocksExt5.embed (Goldilocks.ofNat n)

private def branch (n : Nat) := [insMoviNat n,insBeq 2 22826]
private def test := emitSetReg 1 0 ++ ([insLoadMem Ram.BLK_BYTE_IN_WORD,insBne 1 22826,
  insLoadMem Ram.BLK_WORD_IDX,insMovFromR0 2] ++
  (branch 12 ++ (branch 13 ++ (branch 14 ++ (branch 15 ++ branch 16)))))

private def counters := [insMovToR0 3,insExt5FromR0,insStoreMem StdRam.S12,insMovToR0 2,
  insMovFromR0 3,insAddi 5,insExt5FromR0,insStoreMem Ram.BLK_WORD_IDX,
  insLoadMem Ram.BLK_TOTAL_BYTES,insAddi 40,insExt5FromR0,insStoreMem Ram.BLK_TOTAL_BYTES,
  insLoadMem Ram.ARG0,insStoreMem StdRam.S11]

private def store (i : Nat) := [insExt5GetLimb i,insSplitU64 splitModeU32,
  insMovFromR0 2,insMovToR0 1,insExt5FromR0,insMovToR0 2,insExt5MulXAddR0,
  insMovToR0 3,insMovFromR0 1,insStoreMem (Ram.BLK_W+i)]
private def get (a : Nat) := emitSetReg 1 0 ++ [insLoadMem a]
private def rest (i : Nat) := get StdRam.S11 ++ store i
private def finish := get StdRam.S12 ++ [insMovFromR0 3,insRet]

def main := test ++ (counters ++ (store 0 ++ (rest 1 ++ (rest 2 ++ (rest 3 ++
  (rest 4 ++ finish))))))

theorem main_length : main.length = 97 := by rfl

private def idx (bs : List UInt8) := (bs.length - 128*b2NumFull bs.length)/8
private def aligned (bs : List UInt8) := (bs.length - 128*b2NumFull bs.length)%8 = 0
private def entry (x : Goldilocks) : GoldilocksExt5 :=
  ⟨Goldilocks.ofNat (x.toNat % 2^32), Goldilocks.ofNat (x.toNat / 2^32),
    Goldilocks.zero,Goldilocks.zero,Goldilocks.zero⟩

private def fields (v : GoldilocksExt5) := [v.c0,v.c1,v.c2,v.c3,v.c4]

def bytes (v : GoldilocksExt5) := (fields v).flatMap Wire.encFelt

private def stamp (m : Mem) (i len : Nat) :=
  memWrite (memWrite m Ram.BLK_WORD_IDX (cell i)) Ram.BLK_TOTAL_BYTES (cell len)

private def fill (m : Mem) (i : Nat) : List Goldilocks → Mem
  | [] => m
  | x::xs => fill (memWrite m (Ram.BLK_W+i) (entry x)) (i+1) xs

variable {prog : Array VmInstr} {tape : VmTape} {pubIo : PubIoMap} {memSize : Nat}
  {pc ret i w dom : Nat} {m : Mem} {bs : List UInt8} {v : GoldilocksExt5}

private theorem advance (a : aligned bs) (space : idx bs < 16) (x : Goldilocks) :
    aligned (bs ++ Wire.encFelt x) ∧ idx (bs ++ Wire.encFelt x) = idx bs+1 := by
  unfold aligned idx at *
  have le := (b2NumFull_le_rem bs.length).1
  rw [List.length_append,show (Wire.encFelt x).length = 8 by rfl]
  unfold b2NumFull at *
  split_ifs at * <;> omega

private theorem push (inv : B2StreamInv tape (stamp m (idx bs) bs.length) dom bs)
    (a : aligned bs) (space : idx bs < 16) (len : bs.length+8 < 2^32) (x : Goldilocks) :
    B2StreamInv tape
      (stamp (memWrite m (Ram.BLK_W+idx bs) (entry x)) (idx bs+1) (bs.length+8))
      dom (bs ++ Wire.encFelt x) := by
  let lo := x.toNat % 2^32
  let hi := x.toNat / 2^32
  have bound := gl_toNat_lt_order x
  rw [gl_order_val] at bound
  have e : Wire.encFelt x = Wire.encU64 (lo + 2^32*hi) := by
    change Wire.encU64 x.toNat = _
    rw [show lo + 2^32*hi = x.toNat by unfold lo hi; omega]
  rw [e]
  have saved (addr : Nat) (lower : Ram.BLK_W + 16 ≤ addr)
      (nw : addr ≠ Ram.BLK_WORD_IDX) (nt : addr ≠ Ram.BLK_TOTAL_BYTES) :
      stamp (memWrite m (Ram.BLK_W+idx bs) (entry x)) (idx bs+1) (bs.length+8) addr =
        stamp m (idx bs) bs.length addr := by
    unfold stamp
    simp only [memWrite_ne nt,memWrite_ne nw]
    rw [memWrite_ne (by omega)]
  refine b2StreamInv_append_u64_biw0 (lo := lo) (hi := hi) (by unfold lo; omega) (by unfold hi; omega)
    len inv a space ?_ (saved _ (by decide) (by decide) (by decide))
    (saved _ (by decide) (by decide) (by decide)) ?_
    (saved _ (by decide) (by decide) (by decide)) (saved _ (by decide) (by decide) (by decide))
    (saved _ (by decide) (by decide) (by decide)) (saved _ (by decide) (by decide) (by decide))
    (saved _ (by decide) (by decide) (by decide)) ?_
  · unfold stamp; rw [memWrite_same]
  · unfold stamp; rw [memWrite_ne (by decide),memWrite_same]; rfl
  · intro k hk
    have ne1 : Ram.BLK_W+k ≠ Ram.BLK_TOTAL_BYTES := by unfold Ram.BLK_W Ram.BLK_TOTAL_BYTES; omega
    have ne2 : Ram.BLK_W+k ≠ Ram.BLK_WORD_IDX := by unfold Ram.BLK_W Ram.BLK_WORD_IDX; omega
    change _ = if k = idx bs then _ else _
    unfold stamp
    simp only [memWrite_ne ne1,memWrite_ne ne2]
    split
    · rename_i eq
      rw [eq,memWrite_same]; rfl
    · rw [memWrite_ne (by omega)]

private theorem fill_stream (xs : List Goldilocks)
    (inv : B2StreamInv tape (stamp m (idx bs) bs.length) dom bs)
    (a : aligned bs) (space : idx bs + xs.length ≤ 16)
    (len : bs.length + 8*xs.length < 2^32) :
    B2StreamInv tape
      (stamp (fill m (idx bs) xs) (idx bs + xs.length) (bs.length + 8*xs.length))
      dom (bs ++ xs.flatMap Wire.encFelt) := by
  induction xs generalizing m bs with
  | nil => simpa only [fill,List.flatMap_nil,List.length_nil,Nat.mul_zero,Nat.add_zero,List.append_nil] using inv
  | cons x xs ih =>
    rw [List.length_cons] at space len
    have fits : idx bs < 16 := by omega
    have next := push inv a fits (by omega) x
    obtain ⟨aa,ii⟩ := advance a fits x
    have bytes : (bs ++ Wire.encFelt x).length = bs.length+8 := by rw [List.length_append]; rfl
    rw [← ii,← bytes] at next
    have further := ih next aa (by omega) (by omega)
    rw [ii,bytes,List.append_assoc] at further
    rw [fill,List.flatMap_cons,List.length_cons,Nat.mul_succ,
      show idx bs + (xs.length + 1) = idx bs + 1 + xs.length by omega,
      show bs.length + (8*xs.length + 8) = bs.length + 8 + 8*xs.length by omega]
    exact further

private theorem away {a : Nat} (safe : a < Ram.BLK_W ∨ Ram.BLK_W+16 ≤ a)
    (xs : List Goldilocks) (space : i + xs.length ≤ 16) :
    fill m i xs a = m a := by
  induction xs generalizing m i with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons] at space
    rw [fill,ih (by omega),memWrite_ne (by omega)]

private def reserved (m : Mem) (ret w len : Nat) (x : GoldilocksExt5) :=
  memWrite (stamp (memWrite m StdRam.S12 (cell ret)) (w+5) (len+40)) StdRam.S11 x

private theorem stamp_clean {a b : Nat}
    (atI : m Ram.BLK_WORD_IDX = cell a) (atN : m Ram.BLK_TOTAL_BYTES = cell b) :
    stamp m a b = m := by
  funext addr
  unfold stamp
  by_cases n : addr = Ram.BLK_TOTAL_BYTES
  · subst addr; rw [memWrite_same,atN]
  rw [memWrite_ne n]
  by_cases w : addr = Ram.BLK_WORD_IDX
  · subst addr; rw [memWrite_same,atI]
  rw [memWrite_ne w]

private theorem bytes_written (ret : Nat) (v : GoldilocksExt5)
    (inv : B2StreamInv tape m dom bs) (a : aligned bs) (space : idx bs ≤ 11)
    (len : bs.length + 40 < 2^32) :
    B2StreamInv tape (fill (reserved m ret (idx bs) bs.length v) (idx bs) (fields v))
      dom (bs ++ bytes v) := by
  let dst := reserved m ret (idx bs) bs.length v
  have init : B2StreamInv tape (stamp dst (idx bs) bs.length) dom bs := by
    have snapshot := inv
    obtain ⟨_,_,total,_,_,word,_⟩ := snapshot
    have restore := stamp_clean (m := m) (a := idx bs) (b := bs.length) word total
    apply b2StreamInv_congr_blk _ inv
    intro addr ha
    have small : addr ≤ 71 := by
      unfold Ram.BLK_TOTAL_BYTES Ram.BLK_IS_FIRST Ram.BLK_DOM_OR_HPREV Ram.BLK_WORD_IDX
        Ram.BLK_BYTE_IN_WORD Ram.BLK_TMP Ram.BLK_BYTE_MUL Ram.BLK_CUR_LO Ram.BLK_CUR_HI Ram.BLK_W at ha
      omega
    conv => rhs; rw [← restore]
    unfold dst reserved stamp
    by_cases eq : addr = Ram.BLK_TOTAL_BYTES
    · subst addr; rw [memWrite_same,memWrite_same]
    rw [memWrite_ne eq,memWrite_ne eq]
    by_cases hit : addr = Ram.BLK_WORD_IDX
    · subst addr; rw [memWrite_same,memWrite_same]
    simp only [memWrite_ne hit,memWrite_ne eq,
      memWrite_ne (show addr ≠ StdRam.S11 by unfold StdRam.S11; omega),
      memWrite_ne (show addr ≠ StdRam.S12 by unfold StdRam.S12; omega)]
  have fits : idx bs + (fields v).length ≤ 16 := by change idx bs + 5 ≤ 16; omega
  have result := fill_stream (fields v) init a fits len
  rw [stamp_clean (m := fill dst (idx bs) (fields v)) (by
      rw [away (.inr (by decide)) _ fits]
      unfold dst reserved stamp
      rw [memWrite_ne (by decide),memWrite_ne (by decide),memWrite_same]
      rfl) (by
      rw [away (.inr (by decide)) _ fits]
      unfold dst reserved stamp
      rw [memWrite_ne (by decide),memWrite_same]
      rfl)] at result
  exact result

private theorem tests (ns : List Nat) (nsOrd : ∀ j ∈ ns, j < Goldilocks.order)
    (wOrd : w < Goldilocks.order) (code : CodeAt prog pc (ns.flatMap branch))
    {f : Nat} {s : VmState} (hp : s.pc = pc) (atW : s.r2 = Goldilocks.ofNat w)
    (run : runMicroVmFuel prog pubIo memSize tape f s = some true) :
    ∃ g u, g ≤ f ∧ s.step ≤ u.step ∧ u.mem = s.mem ∧ u.r1 = s.r1 ∧
      u.r2 = s.r2 ∧ u.r3 = s.r3 ∧
      ((u.pc = 22826 ∧ w ∈ ns) ∨ (u.pc = pc+2*ns.length ∧ w ∉ ns)) ∧
      runMicroVmFuel prog pubIo memSize tape g u = some true := by
  induction ns generalizing pc f s with
  | nil => exact ⟨f,s,le_rfl,le_rfl,rfl,rfl,rfl,rfl,.inr ⟨hp,List.not_mem_nil⟩,run⟩
  | cons n ns ih =>
    rw [List.flatMap_cons] at code
    obtain ⟨pair,rest⟩ := codeAt_split code (n := 2) rfl
    obtain ⟨g,u,hg,hu,pu,eu,ru⟩ := exec_moviNat n (codeAt_head pair) f s hp trivial run
    obtain ⟨j,v,hj,hv,rv,choice⟩ :=
      exec_beq_split (rs := 2) (target := 22826) (by decide) (by decide)
        (pair 1 (by change 1 < 2; decide)) pu ru
    rcases choice with ⟨yes,ev⟩ | ⟨ne,ev⟩
    · rw [eu] at yes
      change Goldilocks.ofNat n = s.r2 at yes
      have eq := congrArg Goldilocks.toNat (atW.symm.trans yes.symm)
      rw [gl_toNat_ofNat_of_lt wOrd,gl_toNat_ofNat_of_lt (nsOrd n (by simp))] at eq
      refine ⟨j,v,by omega,by omega,?_,?_,?_,?_,.inl ⟨?_,by simp [eq]⟩,rv⟩ <;> rw [ev,eu]
    have diff : w ≠ n := fun eq => ne (by rw [eu]; change Goldilocks.ofNat n = s.r2; rw [atW,eq])
    obtain ⟨k,a,hk,ha,ma,a1,a2,a3,dst,ra⟩ :=
      ih (fun a ha => nsOrd a (List.mem_cons_of_mem _ ha)) rest (show v.pc = pc+2 by rw [ev]) (by rw [ev,eu]; exact atW) rv
    refine ⟨k,a,by omega,by omega,?_,?_,?_,?_,?_,ra⟩
    · rw [ma,ev,eu]
    · rw [a1,ev,eu]
    · rw [a2,ev,eu]
    · rw [a3,ev,eu]
    rcases dst with done | ⟨pos,other⟩
    · exact .inl ⟨done.1,List.mem_cons_of_mem _ done.2⟩
    · exact .inr ⟨by rw [List.length_cons]; omega,by simp [diff,other]⟩

/-- Fall through only on an aligned buffer with five available slots.
Taking the other branch preserves every input to the scalar routine. -/
private theorem choose {off : Nat} (code : CodeAt prog 22729 main)
    {f : Nat} {s : VmState} (hp : s.pc = 22729)
    (word : s.mem Ram.BLK_WORD_IDX = cell w) (bound : w ≤ 16)
    (byte : s.mem Ram.BLK_BYTE_IN_WORD = cell off) (smallOff : off < 8)
    (run : runMicroVmFuel prog pubIo memSize tape f s = some true) :
    ∃ g u, g < f ∧ s.step < u.step ∧ u.mem = s.mem ∧ u.r3 = s.r3 ∧
      ((u.pc = 22826 ∧ (off ≠ 0 ∨ w > 11)) ∨ (u.pc = 22745 ∧ u.r1 = Goldilocks.ofNat 0 ∧
        u.r2 = Goldilocks.ofNat w ∧ off = 0 ∧ w ≤ 11)) ∧
      runMicroVmFuel prog pubIo memSize tape g u = some true := by
  have body : CodeAt prog 22729 test := codeAt_append_left code
  obtain ⟨set,rest⟩ := codeAt_split body (n := 2) rfl
  obtain ⟨pre,branches⟩ := codeAt_split rest (n := 4) rfl
  obtain ⟨g,u,hg,hu,pu,eu,ru⟩ := exec_emitSetReg_ne0 (by decide) (by decide) set f s hp trivial run
  obtain ⟨j,v,hj,hv,pv,⟨_,ev⟩,rv⟩ :=
    exec_loadMem (off := Ram.BLK_BYTE_IN_WORD) (pre 0 (by decide)) g u pu trivial ru
  have b0 : (u.r1.add (Goldilocks.ofNat Ram.BLK_BYTE_IN_WORD)).toNat = Ram.BLK_BYTE_IN_WORD := by
    rw [eu]; rfl
  rw [b0] at ev
  obtain ⟨k,a,hk,ha,ra,branchResult⟩ :=
    exec_bne_split (rs := 1) (target := 22826) (by decide) (by decide) (pre 1 (by decide)) pv rv
  rcases branchResult with ⟨nonzero,ea⟩ | ⟨eq,ea⟩
  · have ne : off ≠ 0 := by
      intro h
      apply nonzero
      rw [ev,eu]
      change (s.mem Ram.BLK_BYTE_IN_WORD).c0 = Goldilocks.ofNat 0
      rw [byte,h]; rfl
    refine ⟨k,a,by omega,by omega,?_,?_,.inl ⟨?_,.inl ne⟩,ra⟩ <;> rw [ea,ev,eu] <;> rfl
  have clear : a.r1 = Goldilocks.ofNat 0 := by rw [ea,ev,eu]; rfl
  have start : a.mem = s.mem := by rw [ea,ev,eu]; rfl
  have ok : off = 0 := by
    rw [ev,eu] at eq
    change (s.mem Ram.BLK_BYTE_IN_WORD).c0 = Goldilocks.ofNat 0 at eq
    rw [byte] at eq
    have len := congrArg Goldilocks.toNat eq
    change (Goldilocks.ofNat off).toNat = (Goldilocks.ofNat 0).toNat at len
    rw [gl_toNat_ofNat_of_lt (by rw [gl_order_val]; omega),gl_toNat_ofNat_of_lt (by decide)] at len
    exact len
  obtain ⟨l,b,hl,hb,pb,⟨_,eb⟩,rb⟩ :=
    exec_loadMem (off := Ram.BLK_WORD_IDX) (pre 2 (by decide)) k a (by rw [ea]) trivial ra
  have atW : b.r0 = Goldilocks.ofNat w := by
    rw [eb,clear,start]
    change (s.mem Ram.BLK_WORD_IDX).c0 = _
    rw [word]; rfl
  obtain ⟨p,c,hpc,hc,pc',ec,rc⟩ :=
    exec_movFromR0 2 (by decide) (pre 3 (by decide)) l b pb trivial rb
  have atC : c.r2 = Goldilocks.ofNat w := by rw [ec]; exact atW
  obtain ⟨q,d,hq,hd,md,d1,d2,d3,gate,rd⟩ :=
    tests [12,13,14,15,16] (by
      intro j hj; simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
      rw [gl_order_val]; omega) (bound.trans_lt (by decide)) branches pc' atC rc
  refine ⟨q,d,by omega,by omega,?_,?_,?_,rd⟩
  · rw [md,ec,eb]; exact start
  · rw [d3,ec,eb,ea,ev,eu]; rfl
  rcases gate with hit | ⟨pos,small⟩
  · obtain ⟨done,high⟩ := hit
    simp only [List.mem_cons,List.not_mem_nil,or_false] at high
    exact .inl ⟨done,.inr (by omega)⟩
  · refine .inr ⟨pos,by rw [d1,ec,eb]; exact clear,d2.trans atC,ok,?_⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false] at small
    omega

private theorem setup {len : Nat} (code : CodeAt prog 22745 counters) :
    ExecLeadsP prog pubIo memSize tape 22745 22759
      (fun s => s.r1 = Goldilocks.ofNat 0 ∧ s.r2 = Goldilocks.ofNat w ∧
        s.r3 = Goldilocks.ofNat ret ∧ s.mem Ram.BLK_TOTAL_BYTES = cell len ∧ s.mem Ram.ARG0 = v)
      (fun s u => u.mem = reserved s.mem ret w len v ∧ u.r3 = Goldilocks.ofNat w ∧ u.e = v) := by
  intro fuel s hp ⟨zero,word,addr,total,arg⟩ run
  obtain ⟨f1,s1,hf1,hs1,p1,e1,r1⟩ :=
    exec_movToR0 3 (by decide) (code 0 (by decide)) fuel s hp trivial run
  obtain ⟨f2,s2,hf2,hs2,p2,e2,r2⟩ :=
    exec_ext5FromR0 (code 1 (by decide)) f1 s1 p1 trivial r1
  obtain ⟨f3,s3,hf3,hs3,p3,⟨_,e3⟩,r3⟩ :=
    exec_storeMem (off := StdRam.S12) (code 2 (by decide)) f2 s2 p2 trivial r2
  obtain ⟨f4,s4,hf4,hs4,p4,e4,r4⟩ :=
    exec_movToR0 2 (by decide) (code 3 (by decide)) f3 s3 p3 trivial r3
  obtain ⟨f5,s5,hf5,hs5,p5,e5,r5⟩ :=
    exec_movFromR0 3 (by decide) (code 4 (by decide)) f4 s4 p4 trivial r4
  obtain ⟨f6,s6,hf6,hs6,p6,e6,r6⟩ :=
    exec_addi 5 (code 5 (by decide)) f5 s5 p5 trivial r5
  obtain ⟨f7,s7,hf7,hs7,p7,e7,r7⟩ :=
    exec_ext5FromR0 (code 6 (by decide)) f6 s6 p6 trivial r6
  obtain ⟨f8,s8,hf8,hs8,p8,⟨_,e8⟩,r8⟩ :=
    exec_storeMem (off := Ram.BLK_WORD_IDX) (code 7 (by decide)) f7 s7 p7 trivial r7
  obtain ⟨f9,s9,hf9,hs9,p9,⟨_,e9⟩,r9⟩ :=
    exec_loadMem (off := Ram.BLK_TOTAL_BYTES) (code 8 (by decide)) f8 s8 p8 trivial r8
  obtain ⟨f10,s10,hf10,hs10,p10,e10,r10⟩ :=
    exec_addi 40 (code 9 (by decide)) f9 s9 p9 trivial r9
  obtain ⟨f11,s11,hf11,hs11,p11,e11,r11⟩ :=
    exec_ext5FromR0 (code 10 (by decide)) f10 s10 p10 trivial r10
  obtain ⟨f12,s12,hf12,hs12,p12,⟨_,e12⟩,r12⟩ :=
    exec_storeMem (off := Ram.BLK_TOTAL_BYTES) (code 11 (by decide)) f11 s11 p11 trivial r11
  obtain ⟨f13,s13,hf13,hs13,p13,⟨_,e13⟩,r13⟩ :=
    exec_loadMem (off := Ram.ARG0) (code 12 (by decide)) f12 s12 p12 trivial r12
  obtain ⟨f14,s14,hf14,hs14,p14,⟨_,e14⟩,r14⟩ :=
    exec_storeMem (off := StdRam.S11) (code 13 (by decide)) f13 s13 p13 trivial r13
  have clean : ∀ x, x < 300 → (s.r1.add (Goldilocks.ofNat x)).toNat = x := by
    intro x hx
    rw [zero,gl_add_ofNat_eq,Nat.zero_add,gl_toNat_ofNat_of_lt (by rw [gl_order_val]; omega)]
  have pre : s8.mem = memWrite (memWrite s.mem StdRam.S12 (cell ret))
      Ram.BLK_WORD_IDX (cell (w+5)) ∧ s8.r3 = Goldilocks.ofNat w ∧ s8.r1 = s.r1 := by
    rw [e8,e7,e6,e5,e4,e3,e2,e1]
    simp only [VmState.setReg, VmState.getReg,clean _ (by decide : StdRam.S12 < 300),
      clean _ (by decide : Ram.BLK_WORD_IDX < 300),addr,word,gl_add_ofNat_eq,cell]
    exact ⟨trivial,trivial,trivial⟩
  have initial : s8.mem Ram.BLK_TOTAL_BYTES = cell len := by
    rw [pre.1,memWrite_ne (by decide),memWrite_ne (by decide),total]
  have post : s12.mem = stamp (memWrite s.mem StdRam.S12 (cell ret)) (w+5) (len+40) ∧
      s12.r3 = Goldilocks.ofNat w ∧ s12.r1 = s.r1 := by
    rw [e12,e11,e10,e9]
    dsimp only
    rw [pre.2.2,clean _ (by decide),initial,pre.1,pre.2.1]
    change memWrite _ _ (GoldilocksExt5.embed ((Goldilocks.ofNat len).add (Goldilocks.ofNat 40))) = _ ∧ _
    rw [gl_add_ofNat_eq]
    exact ⟨rfl,rfl,rfl⟩
  have input : s12.mem Ram.ARG0 = v := by
    rw [post.1]
    unfold stamp
    rw [memWrite_ne (by decide),memWrite_ne (by decide),memWrite_ne (by decide),arg]
  refine ⟨f14,s14,by omega,by omega,p14,?_,r14⟩
  rw [e14,e13]
  dsimp only
  rw [post.2.2,clean _ (by decide),clean _ (by decide),input,post.1,post.2.1]
  exact ⟨rfl,rfl,rfl⟩

private theorem write_limb (code : CodeAt prog pc (store i))
    (limb : i < 5) (fit : w ≤ 11) :
    ExecLeadsP prog pubIo memSize tape pc (pc+10)
      (fun s => s.r3 = Goldilocks.ofNat w ∧ s.e = v)
      (fun s u => u.mem = memWrite s.mem (Ram.BLK_W+(w+i)) (entry (ext5GetLimb v i)) ∧
        u.r3 = Goldilocks.ofNat w) := by
  intro fuel s hp ⟨word,val⟩ run
  obtain ⟨f1,s1,hf1,hs1,p1,e1,r1⟩ :=
    exec_ext5GetLimb i limb (code 0 (by change 0 < 10; decide)) fuel s hp trivial run
  obtain ⟨f2,s2,hf2,hs2,p2,e2,r2⟩ :=
    exec_splitU64_u32 (code 1 (by change 1 < 10; decide)) f1 s1 p1 trivial r1
  obtain ⟨f3,s3,hf3,hs3,p3,e3,r3⟩ :=
    exec_movFromR0 2 (by decide) (code 2 (by change 2 < 10; decide)) f2 s2 p2 trivial r2
  obtain ⟨f4,s4,hf4,hs4,p4,e4,r4⟩ :=
    exec_movToR0 1 (by decide) (code 3 (by change 3 < 10; decide)) f3 s3 p3 trivial r3
  obtain ⟨f5,s5,hf5,hs5,p5,e5,r5⟩ :=
    exec_ext5FromR0 (code 4 (by change 4 < 10; decide)) f4 s4 p4 trivial r4
  obtain ⟨f6,s6,hf6,hs6,p6,e6,r6⟩ :=
    exec_movToR0 2 (by decide) (code 5 (by change 5 < 10; decide)) f5 s5 p5 trivial r5
  obtain ⟨f7,s7,hf7,hs7,p7,e7,r7⟩ :=
    exec_ext5MulXAddR0 (code 6 (by change 6 < 10; decide)) f6 s6 p6 (by rw [e6,e5]; rfl) r6
  obtain ⟨f8,s8,hf8,hs8,p8,e8,r8⟩ :=
    exec_movToR0 3 (by decide) (code 7 (by change 7 < 10; decide)) f7 s7 p7 trivial r7
  obtain ⟨f9,s9,hf9,hs9,p9,e9,r9⟩ :=
    exec_movFromR0 1 (by decide) (code 8 (by change 8 < 10; decide)) f8 s8 p8 trivial r8
  obtain ⟨f10,s10,hf10,hs10,p10,⟨_,e10⟩,r10⟩ :=
    exec_storeMem (off := Ram.BLK_W+i) (code 9 (by change 9 < 10; decide)) f9 s9 p9 trivial r9
  have rhs : s9.r1 = Goldilocks.ofNat w ∧ s9.r3 = Goldilocks.ofNat w ∧ s9.mem = s.mem ∧
      s9.e = entry (ext5GetLimb v i) := by
    rw [e9,e8,e7,e6,e5,e4,e3,e2,e1]
    simp only [VmState.getReg,VmState.setReg,word,val,GoldilocksExt5.embed,entry]
    repeat constructor
  have addr : (s9.r1.add (Goldilocks.ofNat (Ram.BLK_W+i))).toNat = Ram.BLK_W + (w+i) := by
    rw [rhs.1,gl_add_ofNat_eq,gl_toNat_ofNat_of_lt (by unfold Ram.BLK_W Goldilocks.order; omega)]
    omega
  refine ⟨f10,s10,by omega,by omega,p10,?_,r10⟩
  rw [e10]; dsimp only
  rw [addr,rhs.2.2.1,rhs.2.2.2,rhs.2.1]
  exact ⟨rfl,rfl⟩

private theorem read (a : Nat) (small : a < Goldilocks.order)
    (code : CodeAt prog pc (get a)) :
    ExecLeadsP prog pubIo memSize tape pc (pc+3) (fun _ => True)
      (fun s u => u.mem = s.mem ∧ u.e = s.mem a ∧ u.r0 = (s.mem a).c0 ∧ u.r3 = s.r3) := by
  intro f s hp _ run
  obtain ⟨g,u,hg,hu,pu,eu,ru⟩ :=
    exec_emitSetReg_ne0 (by decide) (by decide) (codeAt_append_left code) f s hp trivial run
  obtain ⟨j,v,hj,hv,pv,⟨_,ev⟩,rv⟩ :=
    exec_loadMem (off := a) (codeAt_head (codeAt_append_right code)) g u pu trivial ru
  have addr : (u.r1.add (Goldilocks.ofNat a)).toNat = a := by
    rw [eu]
    change ((Goldilocks.ofNat 0).add _).toNat = _
    rw [gl_add_ofNat_eq,Nat.zero_add,gl_toNat_ofNat_of_lt small]
  rw [addr] at ev
  exact ⟨j,v,hj.trans hg,hu.trans hv,pv,by rw [ev,eu]; exact ⟨rfl,rfl,rfl,rfl⟩,rv⟩

private theorem next_limb (code : CodeAt prog pc (rest i))
    (limb : i < 5) (fit : w ≤ 11) :
    ExecLeadsP prog pubIo memSize tape pc (pc+13)
      (fun s => s.r3 = Goldilocks.ofNat w ∧ s.mem StdRam.S11 = v)
      (fun s u => u.mem = memWrite s.mem (Ram.BLK_W+(w+i)) (entry (ext5GetLimb v i)) ∧
        u.r3 = Goldilocks.ofNat w ∧ u.mem StdRam.S11 = v) := by
  obtain ⟨getVal,write⟩ := codeAt_split code (n := 3) rfl
  intro f s hp ⟨word,val⟩ run
  obtain ⟨g,u,hg,hu,pu,⟨mu,e,_,r⟩,ru⟩ := read _ (by decide) getVal f s hp trivial run
  obtain ⟨j,z,hj,hz,pz,⟨mz,r3⟩,rz⟩ :=
    write_limb (v := v) write limb fit g u pu ⟨r.trans word,e.trans val⟩ ru
  rw [mu] at mz
  refine ⟨j,z,hj.trans hg,hu.trans hz,pz,⟨mz,r3,?_⟩,rz⟩
  rw [mz,memWrite_ne (by unfold StdRam.S11 Ram.BLK_W; omega),val]

private theorem write_all (fit : w ≤ 11)
    (code : CodeAt prog 22759 (store 0 ++ (rest 1 ++ (rest 2 ++ (rest 3 ++ rest 4))))) :
    ExecLeadsP prog pubIo memSize tape 22759 22821
      (fun s => s.r3 = Goldilocks.ofNat w ∧ s.e = v ∧ s.mem StdRam.S11 = v)
      (fun s u => u.mem = fill s.mem w (fields v)) := by
  obtain ⟨start,c1⟩ := codeAt_split code (n := 10) rfl
  obtain ⟨b,c2⟩ := codeAt_split c1 (n := 13) rfl
  obtain ⟨c,c3⟩ := codeAt_split c2 (n := 13) rfl
  obtain ⟨d,e⟩ := codeAt_split c3 (n := 13) rfl
  intro f s hp ⟨word,val,saved⟩ run
  obtain ⟨g,u,hg,hu,pu,⟨mu,ru⟩,go⟩ :=
    write_limb (v := v) start (by decide) fit f s hp ⟨word,val⟩ run
  have copy : u.mem StdRam.S11 = v := by
    rw [mu,memWrite_ne (by unfold StdRam.S11 Ram.BLK_W; omega),saved]
  obtain ⟨j,x,hj,hx,px,⟨mx,a1,a2⟩,rx⟩ :=
    next_limb (v := v) b (by decide) fit g u pu ⟨ru,copy⟩ go
  obtain ⟨k,y,hk,hy,py,⟨my,b1,b2⟩,ry⟩ :=
    next_limb (v := v) c (by decide) fit j x px ⟨a1,a2⟩ rx
  obtain ⟨l,z,hl,hz,pz,⟨mz,c1,c2⟩,rz⟩ :=
    next_limb (v := v) d (by decide) fit k y py ⟨b1,b2⟩ ry
  obtain ⟨n,q,hn,hq,pq,⟨mq,_,_⟩,rq⟩ :=
    next_limb (v := v) e (by decide) fit l z pz ⟨c1,c2⟩ rz
  exact ⟨n,q,by omega,by omega,pq,by dsimp only; rw [mq,mz,my,mx,mu]; rfl,rq⟩

private theorem restore (retOrd : ret < Goldilocks.order)
    (code : CodeAt prog 22821 finish) :
    ExecLeadsP prog pubIo memSize tape 22821 ret
      (fun s => s.mem StdRam.S12 = cell ret)
      (fun s u => u.mem = s.mem) := by
  obtain ⟨loader,tail⟩ := codeAt_split code (n := 3) rfl
  intro f s hp saved run
  obtain ⟨g,u,hg,hu,pu,⟨mu,_,out,_⟩,ru⟩ :=
    read _ (by decide) loader f s hp trivial run
  obtain ⟨j,v,hj,hv,pv,ev,rv⟩ :=
    exec_movFromR0 3 (by decide) (codeAt_head tail) g u pu trivial ru
  obtain ⟨k,z,hk,hz,pz,ez,rz⟩ :=
    exec_ret retOrd (tail 1 (by decide)) j v pv (by rw [ev,out,saved]; rfl) rv
  exact ⟨k,z,by omega,by omega,pz,by dsimp only; rw [ez,ev]; exact mu,rz⟩

/-- Functional effect of the 81 instructions following the alignment tests.
It also applies to the first write after a bulk flush, at word offset zero. -/
theorem exec_writes {len : Nat} (retOrd : ret < Goldilocks.order)
    (fit : w ≤ 11) (code : CodeAt prog 22729 main) :
    ExecLeadsP prog pubIo memSize tape 22745 ret
      (fun s => s.r1 = Goldilocks.ofNat 0 ∧ s.r2 = Goldilocks.ofNat w ∧
        s.r3 = Goldilocks.ofNat ret ∧ s.mem Ram.BLK_TOTAL_BYTES = cell len ∧ s.mem Ram.ARG0 = v)
      (fun s u => u.mem = fill (reserved s.mem ret w len v) w (fields v)) := by
  have body := codeAt_append_right code
  obtain ⟨counter,restCode⟩ := codeAt_split body (n := 14) rfl
  have whole : CodeAt prog 22759 ((store 0 ++ (rest 1 ++ (rest 2 ++ (rest 3 ++ rest 4)))) ++ finish) := by
    rw [show 22729 + test.length + 14 = 22759 by rfl] at restCode
    simpa only [List.append_assoc] using restCode
  obtain ⟨writes,retCode⟩ := codeAt_split whole (n := 62) rfl
  intro f s hp before run
  obtain ⟨g,u,hg,hu,pu,⟨mu,word,arg⟩,ru⟩ :=
    setup (len := len) (w := w) (ret := ret) (v := v) counter f s hp before run
  obtain ⟨j,y,hj,hy,py,my,ry⟩ := write_all (v := v) fit writes g u pu
    ⟨word,arg,by rw [mu,reserved,memWrite_same]⟩ ru
  have copied : y.mem StdRam.S12 = cell ret := by
    have space : w + (fields v).length ≤ 16 := by change w + 5 ≤ 16; omega
    rw [my,away (.inr (by decide)) _ space,mu,reserved,stamp,
      memWrite_ne (by decide),memWrite_ne (by decide),memWrite_ne (by decide),memWrite_same]
  obtain ⟨k,z,hk,hz,pz,mz,rz⟩ := restore retOrd retCode j y py copied ry
  exact ⟨k,z,by omega,by omega,pz,by dsimp only; rw [mz,my,mu],rz⟩

/-- Only the two temporaries saving the extension and return address
and the current block can change on this branch. -/
def frame (a : Nat) := a ≠ StdRam.S11 ∧ a ≠ StdRam.S12 ∧
  a ≠ Ram.BLK_TOTAL_BYTES ∧ a ≠ Ram.BLK_WORD_IDX ∧ (a < Ram.BLK_W ∨ Ram.BLK_W+16 ≤ a)

private theorem write_frame (ret len : Nat) (v : GoldilocksExt5) (space : w ≤ 11) :
    MemAgreeOn frame m (fill (reserved m ret w len v) w (fields v)) := by
  intro a ha
  obtain ⟨tmp,ra,total,word,range⟩ := ha
  rw [away range _ (show w+(fields v).length ≤ 16 by change w+5 ≤ 16; omega),
      reserved,stamp,memWrite_ne tmp,memWrite_ne total,memWrite_ne word,memWrite_ne ra]

/-- The aligned branch restores the return address and streams the five
limbs in order. If the guard selects the scalar branch, its entry gets
the original memory and return address. -/
theorem dispatch (retOrd : ret < Goldilocks.order)
    (len : bs.length+40 < 2^32) (code : CodeAt prog 22729 main)
    {f : Nat} {s : VmState} (hp : s.pc = 22729) (addr : s.r3 = Goldilocks.ofNat ret)
    (arg : s.mem Ram.ARG0 = v) (inv : B2StreamInv tape s.mem dom bs)
    (run : runMicroVmFuel prog pubIo memSize tape f s = some true) :
    ∃ g u, g < f ∧ s.step < u.step ∧
      ((u.pc = 22826 ∧ u.mem = s.mem ∧ u.r3 = s.r3) ∨
       (u.pc = ret ∧ B2StreamInv tape u.mem dom (bs ++ bytes v) ∧ MemAgreeOn frame s.mem u.mem)) ∧
      runMicroVmFuel prog pubIo memSize tape g u = some true := by
  have bound : idx bs ≤ 16 := by
    have := (b2NumFull_le_rem bs.length).2
    unfold idx; omega
  have snapshot := inv
  obtain ⟨_,_,total,_,_,word,byte,_⟩ := snapshot
  obtain ⟨g,u,hg,hu,mu,r,branch,ru⟩ :=
    choose code hp word bound byte (Nat.mod_lt _ (by decide)) run
  rcases branch with ⟨slow,_⟩ | ⟨fast,zero,offset,a,space⟩
  · exact ⟨g,u,hg,hu,.inl ⟨slow,mu,r⟩,ru⟩
  obtain ⟨j,y,hj,hy,py,my,ry⟩ :=
    exec_writes (len := bs.length) (v := v) retOrd space code g u fast
      ⟨zero,offset,r.trans addr,by rw [mu]; exact total,by rw [mu,arg]⟩ ru
  rw [mu] at my
  refine ⟨j,y,hj.trans hg,hu.trans hy,.inr ⟨py,?_,?_⟩,ry⟩
  · rw [my]; exact bytes_written ret v inv a space len
  · rw [my]; exact write_frame _ _ _ space

/-- The zero offset after a direct full-block feed necessarily selects
the aligned path. The exact write relation is also useful before the
ordinary lazy-stream invariant is restored. -/
theorem after_flush {len : Nat} (retOrd : ret < Goldilocks.order)
    (code : CodeAt prog 22729 main) :
    ExecLeadsP prog pubIo memSize tape 22729 ret
      (fun s => s.r3 = Goldilocks.ofNat ret ∧ s.mem Ram.ARG0 = v ∧
        s.mem Ram.BLK_WORD_IDX = cell 0 ∧ s.mem Ram.BLK_BYTE_IN_WORD = cell 0 ∧
        s.mem Ram.BLK_TOTAL_BYTES = cell len)
      (fun s u => u.mem = fill (reserved s.mem ret 0 len v) 0 (fields v) ∧
        MemAgreeOn frame s.mem u.mem) := by
  intro f s hp ⟨addr,arg,idx0,byte,total⟩ run
  obtain ⟨g,u,hg,hu,mu,r,branch,ru⟩ := choose code hp idx0 (by decide) byte (by decide) run
  rcases branch with ⟨_,bad⟩ | ⟨fast,zero,offset,_,space⟩
  · omega
  obtain ⟨j,y,hj,hy,py,my,ry⟩ :=
    exec_writes (len := len) (v := v) retOrd space code g u fast
      ⟨zero,offset,r.trans addr,by rw [mu,total],by rw [mu,arg]⟩ ru
  rw [mu] at my
  exact ⟨j,y,hj.trans hg,hu.trans hy,py,⟨my,by rw [my]; exact write_frame _ _ _ space⟩,ry⟩

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.ExtFast.main_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms main_length

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.ExtFast.exec_writes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exec_writes

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.ExtFast.dispatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms dispatch

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.ExtFast.after_flush' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms after_flush

end ExtFast
end Cryptix.CertiWHIR.Exec.Hop3Rom

import CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3ReadState

/-! # Hop 3 counter-mode squeeze

At PC 24483 the flush has returned. The next 103 instructions encode
the round, the eight state words and the squeeze counter, invoke the
single-block compression under the batch squeeze domain, and fill the
eight-word output buffer. See `vm_stdlib.rs:2168–2205`.
-/

set_option autoImplicit false
set_option maxRecDepth 8192

namespace Cryptix.CertiWHIR.Exec.Hop3Rom

open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Blake2b Cryptix.CertiFRI.P3.V7
open Cryptix.CertiWHIR.Blake2b512Air Cryptix.CertiWHIR.Hop4Air Cryptix.CertiWHIR.Hop3Air
open Cryptix.CertiWHIR.Exec.Ext5AirSound Cryptix.CertiWHIR.Exec.Hop4AirSound
open ProductionRom (b2 checkAt checkAt_iff)
open private Sample.read Sample.readTo Sample.blockWord Sample.alloc Sample.feedZero
  Sample.zeros Sample.compress Sample.advanceCounter Sample.exec_read
  from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3Sample
open private ReadState.put_zero from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3ReadState

variable {prog : Array VmInstr} {pubIo : PubIoMap} {memSize : Nat} {tape : VmTape}
  {pc sp ret round ctr : Nat} {d : Digest64}

namespace Sample

/-- Logical digest of a counter-mode batch squeeze. -/
def counterDigest (round ctr : Nat) (d : Digest64) : Digest64 :=
  Blake2bDomain.v7TranscriptSqueezeBatch.hashBytes
    (pushU64LE (pushDigest64 (pushU64LE ByteArray.empty round.toUInt64) d) ctr.toUInt64)

/-- Cells used after a refill. Saved base-field limbs start at 110. -/
def refillFrame (sp a : Nat) : Prop :=
  frame sp a ∨ (Ram.CH_ABS_DOM ≤ a ∧ a ≤ Ram.CH_ROUND_ID) ∨
    a = Ram.CH_DIRTY ∨ a = Ram.CH_PEND_LEN

end Sample

namespace Refill

private abbrev Mem := Nat → GoldilocksExt5
private abbrev cell (n : Nat) := GoldilocksExt5.embed (Goldilocks.ofNat n)
private abbrev handle (m : Mem) := (m Ram.B2_NEXT_H).c0.toNat
private abbrev stack (m : Mem) (sp : Nat) := m Ram.SP = cell sp
private abbrev words (m : Mem) (dst : Nat) (d : Digest64) :=
  ∀ i, i < 8 → m (dst+i) = u64AsWordCell ((digest64Words d).getD i 0)

private def block (round ctr : Nat) (d : Digest64) : Block :=
  ⟨round.toUInt64,d.w0,d.w1,d.w2,d.w3,d.w4,d.w5,d.w6,d.w7,ctr.toUInt64,0,0,0,0,0,0⟩

open Cryptix.CertiWHIR.Exec.WhirVerSchedule
  (pushU64LE_eq_pushWord64 pushWord64_eq_append pushDigest64_eq_append pushWords64
    pushWords64_append pushWords64_size bytesBlock_pushWords64 hashWithInit_of_chain) in
private theorem digest_eq (round ctr : Nat) (d : Digest64) :
    Blake2b.compress (blake2bDomainH0 15) (block round ctr d) 80 0 true =
      Sample.counterDigest round ctr d := by
  let ws : List UInt64 :=
    [round.toUInt64,d.w0,d.w1,d.w2,d.w3,d.w4,d.w5,d.w6,d.w7,ctr.toUInt64]
  have msg : pushU64LE (pushDigest64 (pushU64LE ByteArray.empty round.toUInt64) d)
      ctr.toUInt64 = pushWords64 ws := by
    rw [pushU64LE_eq_pushWord64,pushWord64_eq_append,pushDigest64_eq_append,
      pushU64LE_eq_pushWord64,
      show LittleEndian.pushWord64 ByteArray.empty round.toUInt64 = pushWords64 [round.toUInt64] from rfl,
      show LittleEndian.pushWord64 ByteArray.empty ctr.toUInt64 = pushWords64 [ctr.toUInt64] from rfl,
      ← pushWords64_append,← pushWords64_append]
    rfl
  rw [Sample.counterDigest,msg]
  have sz : (pushWords64 ws).size = 80 := by rw [pushWords64_size]; rfl
  have b : bytesBlock (pushWords64 ws) (128*0) = block round ctr d := by
    rw [bytesBlock_pushWords64]
    rfl
  have eq := hashWithInit_of_chain (h0 := blake2bDomainH0 15) (acc := pushWords64 ws)
    (q := 0) (finalBlk := block round ctr d) (by rw [sz]; decide) (fun h => by omega)
    (fun _ => by rw [sz]) (fun h => by omega) (fun _ => b.symm)
  rw [sz] at eq
  simp only [↓reduceIte] at eq
  exact eq

private theorem encode_pair (w : UInt64) :
    b2PackU32 (u64AsWordCell w).c0.toNat (u64AsWordCell w).c1.toNat = w := by
  have lt : w.toNat < 2^64 := w.toBitVec.isLt
  have low : (u64AsWordCell w).c0.toNat = w.toNat % 2^32 :=
    gl_toNat_ofNat_of_lt (by rw [gl_order_val]; omega)
  have high : (u64AsWordCell w).c1.toNat = w.toNat / 2^32 :=
    gl_toNat_ofNat_of_lt (by rw [gl_order_val]; omega)
  rw [low,high,b2PackU32_of_u64]

private theorem exec_word {addr i : Nat} (small : addr < Goldilocks.order)
    (dst : Ram.BLK_W+i < Goldilocks.order) (code : CodeAt prog pc (Sample.blockWord addr i)) :
    ExecLeadsP prog pubIo memSize tape pc (pc+12) (fun _ => True)
      (fun s u => u.mem = memWrite s.mem (Ram.BLK_W+i) (u64AsWordCell (s.mem addr).c0.val)) := by
  unfold Sample.blockWord at code
  obtain ⟨rd,c1⟩ := codeAt_split code (n := 3) rfl
  obtain ⟨ops,store⟩ := codeAt_split c1 (n := 6) rfl
  intro f s hp _ run
  obtain ⟨f1,s1,hf1,hs1,p1,e1,r1⟩ := exec_emitLoadAbs small rd f s hp trivial run
  obtain ⟨f2,s2,hf2,hs2,p2,e2,r2⟩ := exec_splitU64_u32 (codeAt_head ops) f1 s1 p1 trivial r1
  obtain ⟨f3,s3,hf3,hs3,p3,e3,r3⟩ := exec_movFromR0 2 (by decide) (ops 1 (by decide)) f2 s2 p2 trivial r2
  obtain ⟨f4,s4,hf4,hs4,p4,e4,r4⟩ := exec_movToR0 1 (by decide) (ops 2 (by decide)) f3 s3 p3 trivial r3
  obtain ⟨f5,s5,hf5,hs5,p5,e5,r5⟩ := exec_ext5FromR0 (ops 3 (by decide)) f4 s4 p4 trivial r4
  obtain ⟨f6,s6,hf6,hs6,p6,e6,r6⟩ := exec_movToR0 2 (by decide) (ops 4 (by decide)) f5 s5 p5 trivial r5
  obtain ⟨f7,s7,hf7,hs7,p7,e7,r7⟩ :=
    exec_ext5MulXAddR0 (ops 5 (by decide)) f6 s6 p6 (by rw [e6,e5]; rfl) r6
  obtain ⟨g,u,hg,hu,pu,eu,ru⟩ := exec_emitStoreAbs dst store f7 s7 p7 trivial r7
  exact ⟨g,u,by omega,by omega,pu,by rw [eu,e7,e6,e5,e4,e3,e2,e1]; rfl,ru⟩

private def outside (sp dst a : Nat) : Prop :=
  a ≠ sp ∧ a ≠ Ram.SP ∧ a ≠ Ram.B2_S2 ∧ a ≠ Ram.B2_S3 ∧ a ≠ Ram.SCRATCH0 ∧
  a ≠ Ram.SCRATCH1 ∧ ¬ (dst ≤ a ∧ a < dst+8) ∧ a ≠ Ram.ARG0 ∧ a ≠ Ram.ARG1

private theorem exec_readTo {src dst : Nat} (lo : 10 ≤ sp) (hi : sp+1 < 42)
    (ord : pc+8 < Goldilocks.order) (small : src < Goldilocks.order)
    (dest : dst = Ram.BLK_W+1 ∨ dst = Ram.CH_WORDS)
    (reader : CodeAt prog 21561 Sample.readState)
    (code : CodeAt prog pc (Sample.readTo src dst)) :
    ExecLeadsP prog pubIo memSize tape pc (pc+8)
      (fun s => stack s.mem sp ∧ tape.b2Table (s.mem src).c0.toNat = d)
      (fun s u => stack u.mem sp ∧ words u.mem dst d ∧ MemAgreeOn (outside sp dst) s.mem u.mem) := by
  unfold Sample.readTo at code
  obtain ⟨rd,ops⟩ := codeAt_split code (n := 3) rfl
  intro f s hp ⟨ss,srcVal⟩ run
  obtain ⟨f1,s1,hf1,hs1,p1,⟨m1,_,z1,e1,_⟩,r1⟩ := Sample.exec_read small rd f s hp trivial run
  obtain ⟨f2,s2,hf2,hs2,p2,⟨m2,z2⟩,r2⟩ :=
    ReadState.put_zero (by decide) (codeAt_head ops) f1 s1 p1 z1 r1
  obtain ⟨f3,s3,hf3,hs3,p3,e3,r3⟩ := exec_moviNat dst (ops 1 (by simp)) f2 s2 p2 trivial r2
  obtain ⟨f4,s4,hf4,hs4,p4,e4,r4⟩ := exec_ext5FromR0 (ops 2 (by simp)) f3 s3 p3 trivial r3
  obtain ⟨f5,s5,hf5,hs5,p5,⟨m5,_⟩,r5⟩ :=
    ReadState.put_zero (by decide) (ops 3 (by simp)) f4 s4 p4 (by rw [e4,e3]; exact z2) r4
  obtain ⟨f6,s6,hf6,hs6,p6,e6,r6⟩ := exec_jal (target := 21561) (by decide)
    (ops 4 (by simp)) f5 s5 p5 trivial r5
  have mem : s6.mem = memWrite (memWrite s.mem Ram.ARG0 (s.mem src)) Ram.ARG1 (cell dst) := by
    rw [e6,m5,e4,e3]
    dsimp only
    rw [m2,m1,e1]
  obtain ⟨g,u,hg,hu,pu,⟨su,ws,keep⟩,ru⟩ :=
    Sample.exec_readState (d := d) lo hi ord dest reader f6 s6 p6
      ⟨by rw [e6],by rw [mem,memWrite_ne (by decide),memWrite_ne (by decide)]; exact ss,
        by rw [mem,memWrite_ne (by decide),memWrite_same,srcVal],by rw [mem,memWrite_same]⟩ r6
  refine ⟨g,u,by omega,by omega,pu,⟨su,ws,?_⟩,ru⟩
  intro a ⟨n1,n2,n3,n4,n5,n6,n7,n8,n9⟩
  rw [keep _ ⟨n1,n2,n3,n4,n5,n6,n7⟩,mem,memWrite_ne n9,memWrite_ne n8]


private abbrev persistent (sp a : Nat) :=
  Sample.refillFrame sp a ∨ a = Ram.CH_SQZ_CTR

private theorem location {a : Nat} (ha : persistent sp a) :
    (10 ≤ a ∧ (a < sp ∨ a = 42)) ∨ (76 ≤ a ∧ a ≤ 82) ∨ a = 95 ∨ 110 ≤ a := by
  unfold persistent Sample.refillFrame Sample.frame Ram.CALL_STACK_BASE Ram.STD_S0
    StdRam.APP_BASE Ram.CH_ABS_DOM Ram.CH_ROUND_ID Ram.CH_DIRTY Ram.CH_PEND_LEN Ram.CH_SQZ_CTR at ha
  omega

private theorem safe_read {a dst : Nat} (lo : 10 ≤ sp) (hi : sp < 42)
    (dest : dst = Ram.BLK_W+1 ∨ dst = Ram.CH_WORDS)
    (ha : persistent sp a ∨ a = Ram.B2_NEXT_H) : outside sp dst a := by
  unfold outside Ram.SP Ram.B2_S2 Ram.B2_S3 Ram.SCRATCH0 Ram.SCRATCH1 Ram.ARG0 Ram.ARG1
  unfold Ram.BLK_W Ram.CH_WORDS at dest
  rcases ha with h | rfl
  · have := location h
    omega
  · unfold Ram.B2_NEXT_H
    omega

private theorem as_word {n : Nat} (small : n < Goldilocks.order) :
    (cell n).c0.val = n.toUInt64 := by
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  change (Goldilocks.ofNat n).toNat = n.toUInt64.toNat
  rw [gl_toNat_ofNat_of_lt small]
  rw [gl_order_val] at small
  simp [Nat.toUInt64]
  omega

private def prepare := Sample.blockWord Ram.CH_ROUND_ID 0 ++
  (Sample.readTo Ram.CH_STATE_H (Ram.BLK_W+1) ++ Sample.blockWord Ram.CH_SQZ_CTR 9)

private abbrev dataAt (m : Mem) (b : Block) :=
  ∀ i, i < 10 → m (Ram.BLK_W+i) = u64AsWordCell (blockWord b i)

private theorem data_cells {m : Mem}
    (first : m Ram.BLK_W = u64AsWordCell round.toUInt64)
    (mid : words m (Ram.BLK_W+1) d)
    (last : m (Ram.BLK_W+9) = u64AsWordCell ctr.toUInt64) : dataAt m (block round ctr d) := by
  intro i hi
  have cases : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact first
  · exact mid 0 (by decide)
  · exact mid 1 (by decide)
  · exact mid 2 (by decide)
  · exact mid 3 (by decide)
  · exact mid 4 (by decide)
  · exact mid 5 (by decide)
  · exact mid 6 (by decide)
  · exact mid 7 (by decide)
  · exact last

private theorem exec_prepare (lo : 10 ≤ sp) (hi : sp+1 < 42)
    (r : round < Goldilocks.order) (c : ctr < Goldilocks.order)
    (reader : CodeAt prog 21561 Sample.readState) (code : CodeAt prog 24483 prepare) :
    ExecLeadsP prog pubIo memSize tape 24483 24515
      (fun s => stack s.mem sp ∧ s.mem Ram.CH_ROUND_ID = cell round ∧
        s.mem Ram.CH_SQZ_CTR = cell ctr ∧ tape.b2Table (s.mem Ram.CH_STATE_H).c0.toNat = d)
      (fun s u => stack u.mem sp ∧ handle u.mem = handle s.mem ∧
        dataAt u.mem (block round ctr d) ∧ MemAgreeOn (persistent sp) s.mem u.mem) := by
  unfold prepare at code
  obtain ⟨ca,rest⟩ := codeAt_split code (n := 12) rfl
  obtain ⟨cb,cc⟩ := codeAt_split rest (n := 8) rfl
  intro fuel s hp ⟨ss,rnd,num,dig⟩ run
  obtain ⟨f,u,hf,hu,pu,mu,ru⟩ :=
    exec_word (by decide) (by decide) ca fuel s hp trivial run
  rw [rnd,as_word r] at mu
  obtain ⟨g,v,hg,hv,pv,⟨sv,ws,same⟩,rv⟩ :=
    exec_readTo (d := d) lo hi (by decide) (by decide) (.inl rfl) reader cb f u pu
      ⟨by unfold stack; rw [mu,memWrite_ne (by decide)]; exact ss,
       by rw [mu,memWrite_ne (by decide),dig]⟩ ru
  obtain ⟨j,w,hj,hw,pw,mw,rw'⟩ :=
    exec_word (by decide) (by decide) cc g v pv trivial rv
  have count : v.mem Ram.CH_SQZ_CTR = cell ctr := by
    rw [same _ (safe_read lo (by omega) (.inl rfl) (.inl (.inr rfl))),mu,memWrite_ne (by decide),num]
  rw [count,as_word c] at mw
  refine ⟨j,w,by omega,by omega,pw,⟨?_,?_,data_cells ?_ ?_ ?_,?_⟩,rw'⟩
  · unfold stack at sv ⊢
    rw [mw,memWrite_ne (by decide),sv]
  · unfold handle
    rw [mw,memWrite_ne (by decide),same _ (safe_read lo (by omega) (.inl rfl) (.inr rfl)),
        mu,memWrite_ne (by decide)]
  · rw [mw,memWrite_ne (by decide),same _ (by
          unfold outside Ram.BLK_W Ram.SP Ram.B2_S2 Ram.B2_S3 Ram.SCRATCH0 Ram.SCRATCH1 Ram.ARG0 Ram.ARG1
          omega),mu,Nat.add_zero,memWrite_same]
  · intro i h
    rw [mw,memWrite_ne (by omega),ws i h]
  · rw [mw,memWrite_same]
  · intro a ha
    have place := location ha
    rw [mw,memWrite_ne (by unfold Ram.BLK_W; omega),same _ (safe_read lo (by omega) (.inl rfl) (.inl ha)),
        mu,memWrite_ne (by unfold Ram.BLK_W; omega)]

private theorem exec_alloc (code : CodeAt prog 24515 Sample.alloc) :
    ExecLeadsP prog pubIo memSize tape 24515 b2.feed5Pc (fun _ => True)
      (fun s u => u.r3 = Goldilocks.ofNat 24535 ∧
        u.mem = memWrite (memWrite (memWrite s.mem Ram.B2_NEXT_H (cell (handle s.mem+26)))
          Ram.CH_TMP0 (cell (handle s.mem))) Ram.B2_S1 (cell (8*handle s.mem))) := by
  unfold Sample.alloc at code
  obtain ⟨ca,c1⟩ := codeAt_split code (n := 8) rfl
  obtain ⟨cb,c2⟩ := codeAt_split c1 (n := 5) rfl
  obtain ⟨cc,c3⟩ := codeAt_split c2 (n := 1) rfl
  obtain ⟨cd,ce⟩ := codeAt_split c3 (n := 5) rfl
  intro fuel s hp _ run
  obtain ⟨f,u,hf,hu,pu,⟨h,_,_,mu⟩,ru⟩ := exec_emitAllocB2H ca fuel s hp trivial run
  obtain ⟨g,v,hg,hv,pv,ev,rv⟩ := exec_emitStoreR0Abs (by decide) cb f u pu trivial ru
  obtain ⟨j,w,hj,hw,pw,ew,rw'⟩ := exec_scaleR0 8 0 (codeAt_head cc) g v pv trivial rv
  obtain ⟨k,x,hk,hx,px,ex,rx⟩ := exec_emitStoreR0Abs (by decide) cd j w pw trivial rw'
  obtain ⟨l,z,hl,hz,pz,ez,rz⟩ := exec_jal (by decide) (codeAt_head ce) k x px trivial rx
  have initial : (s.mem Ram.B2_NEXT_H).c0 = Goldilocks.ofNat (handle s.mem) :=
    (gl_ofNat_toNat _).symm
  refine ⟨l,z,by omega,by omega,pz,⟨by rw [ez],?_⟩,rz⟩
  rw [ez,ex,ew,ev]
  dsimp only
  rw [mu,h,initial,gl_add_ofNat_eq,gl_ofNat_zero,gl_add_zero,gl_mul_ofNat_eq]

private def pairs (tape : VmTape) (h : Nat) (b : Block) : Prop :=
  ∀ p, p < 5 → tape.packTable (8*h+p) = (blockWord b (2*p),blockWord b (2*p+1))

private theorem exec_feed {b : Block}
    (lo : 10 ≤ sp) (hi : sp+1 < 42)
    (feed : CodeAt prog b2.feed5Pc emitSubB2Feed5Pairs)
    (code : CodeAt prog 24515 Sample.alloc) :
    ExecLeadsP prog pubIo memSize tape 24515 24535
      (fun s => stack s.mem sp ∧ 8*handle s.mem+8 < Goldilocks.order ∧ dataAt s.mem b)
      (fun s u => stack u.mem sp ∧ handle u.mem = handle s.mem+26 ∧
        u.mem Ram.CH_TMP0 = cell (handle s.mem) ∧ u.mem Ram.B2_S1 = cell (8*handle s.mem) ∧
        pairs tape (handle s.mem) b ∧ MemAgreeOn (persistent sp) s.mem u.mem) := by
  intro fuel s hp ⟨ss,budget,dataW⟩ run
  obtain ⟨f,u,hf,hu,pu,⟨ra,mu⟩,ru⟩ := exec_alloc code fuel s hp trivial run
  have idx : (u.mem Ram.B2_S1).c0.toNat = 8*handle s.mem := by
    rw [mu,memWrite_same]
    exact gl_toNat_ofNat_of_lt (by omega)
  have su : stack u.mem sp := by
    unfold stack
    rw [mu,memWrite_ne (by decide),memWrite_ne (by decide),memWrite_ne (by decide)]
    exact ss
  obtain ⟨g,v,hg,hv,pv,⟨fed,sv,app⟩,rv⟩ :=
    exec_subB2Feed5Pairs (retPc := 24535) (sp := sp) (by decide) lo hi feed
      f u pu ⟨ra,by rw [idx]; exact budget,su⟩ ru
  have safe (a : Nat) (ha : a = 0 ∨ a = 73 ∨ a = 83 ∨ persistent sp a) :
      v.mem a = u.mem a := by
    apply app
    unfold Ram.SP Ram.SCRATCH0 Ram.CALL_STACK_BASE
    rcases ha with rfl|rfl|rfl|ha
    all_goals try omega
    have := location ha
    omega
  have cells (i : Nat) (lt : i < 10) :
      u.mem (Ram.BLK_W+i) = u64AsWordCell (blockWord b i) := by
    rw [mu,memWrite_ne (by unfold Ram.BLK_W Ram.B2_S1; omega),
      memWrite_ne (by unfold Ram.BLK_W Ram.CH_TMP0; omega),
      memWrite_ne (by unfold Ram.BLK_W Ram.B2_NEXT_H; omega),dataW i lt]
  refine ⟨g,v,hg.trans hf,hu.trans hv,pv,⟨sv.trans su,?_,?_,?_,?_,?_⟩,rv⟩
  · unfold handle
    rw [safe Ram.B2_NEXT_H (.inl rfl),mu,memWrite_ne (by decide),memWrite_ne (by decide),memWrite_same]
    exact gl_toNat_ofNat_of_lt (by rw [gl_order_val] at budget ⊢; unfold handle at *; omega)
  · rw [safe Ram.CH_TMP0 (.inr (.inr (.inl rfl))),mu,memWrite_ne (by decide),memWrite_same]
  · rw [safe Ram.B2_S1 (.inr (.inl rfl)),mu,memWrite_same]
  · intro p lt
    have hp' := fed p lt
    dsimp only at hp'
    rw [idx,Nat.add_assoc Ram.BLK_W (2*p) 1,cells (2*p) (by omega),
      cells (2*p+1) (by omega),encode_pair,encode_pair] at hp'
    exact hp'
  · intro a ha
    have := location ha
    rw [safe _ (.inr (.inr (.inr ha))),mu,memWrite_ne (by unfold Ram.B2_S1; omega),
      memWrite_ne (by unfold Ram.CH_TMP0; omega),memWrite_ne (by unfold Ram.B2_NEXT_H; omega)]

private theorem exec_zero {h p : Nat} (limit : 8*h+p < Goldilocks.order)
    (code : CodeAt prog pc (Sample.feedZero p)) :
    ExecLeadsP prog pubIo memSize tape pc (pc+3)
      (fun s => s.r1 = Goldilocks.ofNat 0 ∧ s.r2 = Goldilocks.ofNat 0 ∧ s.mem Ram.B2_S1 = cell (8*h))
      (fun s u => u.mem = s.mem ∧ u.r1 = Goldilocks.ofNat 0 ∧ u.r2 = Goldilocks.ofNat 0 ∧
        tape.packTable (8*h+p) = (0,0)) := by
  unfold Sample.feedZero at code
  intro fuel s hp ⟨r1,r2,idx⟩ run
  obtain ⟨f,u,hf,hu,pu,⟨_,eu⟩,ru⟩ :=
    exec_loadMem (off := Ram.B2_S1) (codeAt_head code) fuel s hp trivial run
  have addr : (s.r1.add (Goldilocks.ofNat Ram.B2_S1)).toNat = Ram.B2_S1 := by
    rw [r1,gl_add_ofNat_eq,Nat.zero_add,gl_toNat_ofNat_of_lt (by decide)]
  rw [addr,idx] at eu
  obtain ⟨g,v,hg,hv,pv,ev,rv⟩ := exec_addi p (code 1 (by simp)) f u pu trivial ru
  obtain ⟨j,w,hj,hw,pw,⟨fed,ew⟩,rw'⟩ := exec_b2FeedValPair (code 2 (by simp)) g v pv trivial rv
  have pos : v.r0.toNat = 8*h+p := by
    rw [ev,eu]
    simp only [cell,GoldilocksExt5.embed,gl_add_ofNat_eq,gl_toNat_ofNat_of_lt limit]
  have v1 : v.r1 = Goldilocks.ofNat 0 := by rw [ev,eu]; exact r1
  have v2 : v.r2 = Goldilocks.ofNat 0 := by rw [ev,eu]; exact r2
  rw [pos,v1,v2] at fed
  exact ⟨j,w,by omega,by omega,pw,
    ⟨by rw [ew,ev,eu],by rw [ew]; exact v1,by rw [ew]; exact v2,fed⟩,rw'⟩

private theorem exec_zeros {h : Nat} (budget : 8*h+8 < Goldilocks.order)
    (code : CodeAt prog 24535 Sample.zeros) :
    ExecLeadsP prog pubIo memSize tape 24535 24548
      (fun s => s.mem Ram.B2_S1 = cell (8*h))
      (fun s u => u.mem = s.mem ∧ tape.packTable (8*h+5) = (0,0) ∧
        tape.packTable (8*h+6) = (0,0) ∧ tape.packTable (8*h+7) = (0,0)) := by
  unfold Sample.zeros at code
  obtain ⟨ca,c1⟩ := codeAt_split code (n := 2) rfl
  obtain ⟨cb,c2⟩ := codeAt_split c1 (n := 2) rfl
  obtain ⟨cc,c3⟩ := codeAt_split c2 (n := 3) rfl
  obtain ⟨cd,ce⟩ := codeAt_split c3 (n := 3) rfl
  intro fuel s hp idx run
  obtain ⟨f,u,hf,hu,pu,eu,ru⟩ := exec_emitSetReg_ne0 (by decide) (by decide) ca fuel s hp trivial run
  obtain ⟨g,v,hg,hv,pv,ev,rv⟩ := exec_emitSetReg_ne0 (by decide) (by decide) cb f u pu trivial ru
  have mv : v.mem = s.mem := by rw [ev,eu]; rfl
  obtain ⟨j,w,hj,hw,pw,⟨mw,a,b,f5⟩,rw'⟩ :=
    exec_zero (h := h) (by omega) cc g v pv
      ⟨by rw [ev,eu]; rfl,by rw [ev]; rfl,by rw [mv]; exact idx⟩ rv
  obtain ⟨k,x,hk,hx,px,⟨mx,c,d,f6⟩,rx⟩ :=
    exec_zero (h := h) (by omega) cd j w pw ⟨a,b,by rw [mw,mv]; exact idx⟩ rw'
  obtain ⟨n,z,hn,hz,pz,⟨mz,_,_,f7⟩,rz⟩ :=
    exec_zero (h := h) (by omega) ce k x px ⟨c,d,by rw [mx,mw,mv]; exact idx⟩ rx
  exact ⟨n,z,by omega,by omega,pz,⟨by rw [mz,mx,mw,mv],f5,f6,f7⟩,rz⟩

private theorem exec_compress {h : Nat} (ord : h < Goldilocks.order)
    (code : CodeAt prog 24548 Sample.compress) :
    ExecLeadsP prog pubIo memSize tape 24548 24559
      (fun s => s.mem Ram.CH_TMP0 = cell h ∧ s.mem Ram.CH_SQZ_DOM = cell 15)
      (fun s u => u.mem = s.mem ∧ tape.b2Table h =
        Blake2b.compress (blake2bDomainH0 15) (packTableBlock tape.packTable h) 80 0 true) := by
  unfold Sample.compress at code
  obtain ⟨ca,c1⟩ := codeAt_split code (n := 3) rfl
  obtain ⟨cb,c2⟩ := codeAt_split c1 (n := 2) rfl
  obtain ⟨cc,c3⟩ := codeAt_split c2 (n := 2) rfl
  obtain ⟨cd,ce⟩ := codeAt_split c3 (n := 2) rfl
  intro f s hp ⟨addr,dom⟩ run
  obtain ⟨f1,s1,hf1,hs1,p1,⟨m1,v1,z1,_⟩,r1⟩ :=
    Sample.exec_read (by decide) ca f s hp trivial run
  obtain ⟨f2,s2,hf2,hs2,p2,e2,r2⟩ := exec_movFromR0 3 (by decide) (codeAt_head cb) f1 s1 p1 trivial r1
  obtain ⟨f3,s3,hf3,hs3,p3,⟨_,e3⟩,r3⟩ := exec_loadMem (off := Ram.CH_TMP0) (cb 1 (by decide))
    f2 s2 p2 trivial r2
  have a : (s2.r1.add (Goldilocks.ofNat Ram.CH_TMP0)).toNat = Ram.CH_TMP0 := by
    rw [e2]
    simp only [VmState.setReg,z1,gl_add_ofNat_eq,Nat.zero_add,gl_toNat_ofNat_of_lt (by decide : Ram.CH_TMP0 < Goldilocks.order)]
  rw [a] at e3
  obtain ⟨f4,s4,hf4,hs4,p4,e4,r4⟩ := exec_emitSetReg_ne0 (by decide) (by decide) cc f3 s3 p3 trivial r3
  obtain ⟨f5,s5,hf5,hs5,p5,e5,r5⟩ := exec_emitSetReg_ne0 (by decide) (by decide) cd f4 s4 p4 trivial r4
  obtain ⟨f6,s6,hf6,hs6,p6,e6,r6⟩ := exec_ext5GetLimb 0 (by decide) (codeAt_head ce) f5 s5 p5 trivial r5
  have ready : s6.r0 = Goldilocks.ofNat h ∧ s6.r1 = Goldilocks.ofNat 80 ∧
      s6.r2 = Goldilocks.ofNat 1 ∧ s6.r3 = Goldilocks.ofNat 15 ∧ s6.mem = s.mem := by
    rw [e6,e5,e4,e3,e2]
    simp only [VmState.setReg,ext5GetLimb,m1,addr,v1,dom,cell,GoldilocksExt5.embed,and_self]
  obtain ⟨g,u,hg,hu,pu,⟨_,_,_,dig,eu⟩,ru⟩ :=
    exec_b2CompressInit true (ce 1 (by decide)) f6 s6 p6 trivial r6
  rw [ready.1,ready.2.1,ready.2.2.1,ready.2.2.2.1,gl_toNat_ofNat_of_lt ord] at dig
  exact ⟨g,u,by omega,by omega,pu,⟨by rw [eu]; exact ready.2.2.2.2,dig⟩,ru⟩

private def mix := Sample.alloc ++ (Sample.zeros ++ Sample.compress)

private theorem exec_mix (lo : 10 ≤ sp) (hi : sp+1 < 42)
    (feed : CodeAt prog b2.feed5Pc emitSubB2Feed5Pairs)
    (code : CodeAt prog 24515 mix) :
    ExecLeadsP prog pubIo memSize tape 24515 24559
      (fun s => stack s.mem sp ∧ 8*handle s.mem+8 < Goldilocks.order ∧
        s.mem Ram.CH_SQZ_DOM = cell 15 ∧ dataAt s.mem (block round ctr d))
      (fun s u => stack u.mem sp ∧ handle u.mem = handle s.mem+26 ∧
        tape.b2Table (u.mem Ram.CH_TMP0).c0.toNat = Sample.counterDigest round ctr d ∧
        MemAgreeOn (persistent sp) s.mem u.mem) := by
  unfold mix at code
  obtain ⟨a,c1⟩ := codeAt_split code (n := 20) rfl
  obtain ⟨b,c⟩ := codeAt_split c1 (n := 13) rfl
  intro fuel s hp ⟨ss,budget,dom,values⟩ run
  obtain ⟨f,u,hf,hu,pu,⟨su,cost,address,idx,first,stable⟩,ru⟩ :=
    exec_feed (b := block round ctr d) lo hi feed a fuel s hp ⟨ss,budget,values⟩ run
  obtain ⟨g,v,hg,hv,pv,⟨mv,z5,z6,z7⟩,rv⟩ := exec_zeros budget b f u pu idx ru
  have ord : handle s.mem < Goldilocks.order := by omega
  obtain ⟨j,w,hj,hw,pw,⟨mw,dig⟩,rw'⟩ := exec_compress ord c g v pv
    ⟨by rw [mv,address],by rw [mv,stable _ (.inl (.inr (.inl (by decide)))),dom]⟩ rv
  have packed : packTableBlock tape.packTable (handle s.mem) = block round ctr d := by
    apply packTableBlock_eq_of_pairs
    intro p lt
    by_cases low : p < 5
    · exact first p low
    have high : p=5 ∨ p=6 ∨ p=7 := by omega
    rcases high with rfl|rfl|rfl
    · exact z5
    · exact z6
    · exact z7
  rw [packed,digest_eq] at dig
  refine ⟨j,w,by omega,by omega,pw,?_,rw'⟩
  dsimp only
  rw [mw,mv,address]
  have readHandle : (cell (handle s.mem)).c0.toNat = handle s.mem := gl_toNat_ofNat_of_lt ord
  rw [readHandle]
  exact ⟨su,cost,dig,stable⟩

private theorem exec_counter (code : CodeAt prog 24567 Sample.advanceCounter) :
    ExecLeadsP prog pubIo memSize tape 24567 24576
      (fun s => s.mem Ram.CH_SQZ_CTR = cell ctr)
      (fun s u => u.mem = memWrite (memWrite s.mem Ram.CH_SQZ_CTR (cell (ctr+1))) Ram.CH_OUT_POS (cell 0)) := by
  unfold Sample.advanceCounter at code
  obtain ⟨rd,ops⟩ := codeAt_split code (n := 3) rfl
  intro f s hp num run
  obtain ⟨f1,s1,hf1,hs1,p1,⟨m1,val,z1,_⟩,r1⟩ := Sample.exec_read (by decide) rd f s hp trivial run
  obtain ⟨f2,s2,hf2,hs2,p2,e2,r2⟩ := exec_addi 1 (codeAt_head ops) f1 s1 p1 trivial r1
  obtain ⟨f3,s3,hf3,hs3,p3,e3,r3⟩ := exec_ext5FromR0 (ops 1 (by decide)) f2 s2 p2 trivial r2
  obtain ⟨f4,s4,hf4,hs4,p4,⟨m4,z4⟩,r4⟩ := ReadState.put_zero (by decide) (ops 2 (by decide))
    f3 s3 p3 (by rw [e3,e2]; exact z1) r3
  obtain ⟨f5,s5,hf5,hs5,p5,e5,r5⟩ := exec_moviNat 0 (ops 3 (by decide)) f4 s4 p4 trivial r4
  obtain ⟨f6,s6,hf6,hs6,p6,e6,r6⟩ := exec_ext5FromR0 (ops 4 (by decide)) f5 s5 p5 trivial r5
  obtain ⟨g,u,hg,hu,pu,⟨mu,_⟩,ru⟩ := ReadState.put_zero (by decide) (ops 5 (by decide)) f6 s6 p6
    (by rw [e6,e5]; exact z4) r6
  refine ⟨g,u,by omega,by omega,pu,?_,ru⟩
  dsimp only
  rw [mu,e6,e5]
  dsimp only
  rw [m4,e3,e2]
  simp only [m1,val,num,cell,GoldilocksExt5.embed,gl_add_ofNat_eq]


private theorem run_body (lo : 10 ≤ sp) (hi : sp+2 < 42)
    (retOrd : ret < Goldilocks.order) (r : round < Goldilocks.order)
    (c : ctr < Goldilocks.order) (reader : CodeAt prog 21561 Sample.readState)
    (feed : CodeAt prog b2.feed5Pc emitSubB2Feed5Pairs)
    (code : CodeAt prog 24483 Sample.blockBody) :
    ExecLeadsP prog pubIo memSize tape 24483 ret
      (fun s => stack s.mem (sp+1) ∧ s.mem sp = cell ret ∧
        s.mem Ram.CH_ROUND_ID = cell round ∧ s.mem Ram.CH_SQZ_CTR = cell ctr ∧
        s.mem Ram.CH_SQZ_DOM = cell 15 ∧ tape.b2Table (s.mem Ram.CH_STATE_H).c0.toNat = d ∧
        8*handle s.mem+8 < Goldilocks.order)
      (fun s u => stack u.mem sp ∧ handle u.mem = handle s.mem+26 ∧
        u.mem Ram.CH_SQZ_CTR = cell (ctr+1) ∧ u.mem Ram.CH_OUT_POS = cell 0 ∧
        words u.mem Ram.CH_WORDS (Sample.counterDigest round ctr d) ∧
        MemAgreeOn (Sample.refillFrame sp) s.mem u.mem) := by
  have h : CodeAt prog 24483 (prepare ++ (mix ++
      (Sample.readTo Ram.CH_TMP0 Ram.CH_WORDS ++ (Sample.advanceCounter ++ emitPopRaAndRet)))) := by
    simpa only [Sample.blockBody,prepare,mix,List.append_assoc] using code
  obtain ⟨ca,c1⟩ := codeAt_split h (n := 32) rfl
  obtain ⟨cb,c2⟩ := codeAt_split c1 (n := 44) rfl
  obtain ⟨cc,c3⟩ := codeAt_split c2 (n := 8) rfl
  obtain ⟨cd,ce⟩ := codeAt_split c3 (n := 9) rfl
  intro fuel s hp ⟨ss,save,rnd,num,dom,dig,budget⟩ run
  obtain ⟨f,u,hf,hu,pu,⟨su,cost,blockW,keep⟩,ru⟩ :=
    exec_prepare (sp := sp+1) (d := d) (by omega) hi r c reader ca
      fuel s hp ⟨ss,rnd,num,dig⟩ run
  obtain ⟨g,v,hg,hv,pv,⟨sv,used,hash,app⟩,rv⟩ :=
    exec_mix (sp := sp+1) (d := d) (round := round) (ctr := ctr) (by omega) hi feed cb
      f u pu ⟨su,by rw [cost]; exact budget,by rw [keep _ (by
        unfold persistent Sample.refillFrame
        exact .inl (.inr (.inl (by decide)))),dom],blockW⟩ ru
  obtain ⟨j,w,hj,hw,pw,⟨sw,ws,stable⟩,rw'⟩ :=
    exec_readTo (d := Sample.counterDigest round ctr d) (sp := sp+1)
      (by omega) hi (by decide) (by decide) (.inr rfl) reader cc g v pv ⟨sv,hash⟩ rv
  have all : MemAgreeOn (persistent (sp+1)) s.mem w.mem :=
    memAgreeOn_trans (memAgreeOn_trans keep app)
      (fun _ ha => stable _ (safe_read (by omega) (by omega) (.inr rfl) (.inl ha)))
  obtain ⟨k,x,hk,hx,px,mx,rx⟩ :=
    exec_counter (ctr := ctr) cd j w pw (by dsimp only; rw [all _ (.inr rfl),num]) rw'
  have low (a : Nat) (ha : a < 42) : x.mem a = w.mem a := by
    rw [mx,memWrite_ne (by unfold Ram.CH_OUT_POS; omega),
      memWrite_ne (by unfold Ram.CH_SQZ_CTR; omega)]
  have slot : persistent (sp+1) sp := .inl (.inl (.inl ⟨lo,by omega⟩))
  obtain ⟨n,z,hn,hz,pz,mz,rz⟩ :=
    exec_emitPopRaAndRet_at (sp := sp) lo (by unfold Ram.CALL_STACK_BASE; omega) retOrd ce k x px
      ⟨by rw [low _ (by decide)]; exact sw,by rw [low _ (by omega),all _ slot,save]; rfl⟩ rx
  refine ⟨n,z,by omega,by omega,pz,⟨?_,?_,?_,?_,?_,?_⟩,rz⟩
  · unfold stack
    rw [mz,memWrite_same]
  · unfold handle at used cost ⊢
    rw [mz,memWrite_ne (by decide),low _ (by decide),stable _
        (safe_read (by omega) (by omega) (.inr rfl) (.inr rfl)),used,cost]
  · rw [mz,memWrite_ne (by decide),mx,memWrite_ne (by decide),memWrite_same]
  · rw [mz,memWrite_ne (by decide),mx,memWrite_same]
  · intro i lt
    rw [mz,memWrite_ne (by unfold Ram.CH_WORDS Ram.SP; omega),
        mx,memWrite_ne (by unfold Ram.CH_WORDS Ram.CH_OUT_POS; omega),
        memWrite_ne (by unfold Ram.CH_WORDS Ram.CH_SQZ_CTR; omega),ws i lt]
  · intro a ha
    have h' : persistent (sp+1) a := by
      unfold persistent Sample.refillFrame Sample.frame
      unfold Sample.refillFrame Sample.frame at ha
      omega
    unfold Sample.refillFrame Sample.frame Ram.CALL_STACK_BASE Ram.STD_S0 StdRam.APP_BASE
      Ram.CH_ABS_DOM Ram.CH_ROUND_ID Ram.CH_DIRTY Ram.CH_PEND_LEN at ha
    rw [mz,memWrite_ne (by unfold Ram.SP; omega),mx,
        memWrite_ne (by unfold Ram.CH_OUT_POS; omega),memWrite_ne (by unfold Ram.CH_SQZ_CTR; omega),
        all _ h']

end Refill

/-- Counter-mode block after the flush, on the live call stack. The caller
provides a field-representable round and squeeze counter. The counter
increment is stored as a field value, exactly as in the VM. -/
theorem Sample.exec_blockBody (lo : 10 ≤ sp) (hi : sp+2 < 42)
    (retOrd : ret < Goldilocks.order) (r : round < Goldilocks.order)
    (c : ctr < Goldilocks.order) (reader : CodeAt prog 21561 Sample.readState)
    (feed : CodeAt prog b2.feed5Pc emitSubB2Feed5Pairs)
    (code : CodeAt prog 24483 Sample.blockBody) :
    ExecLeadsP prog pubIo memSize tape 24483 ret
      (fun s => s.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat (sp+1)) ∧
        s.mem sp = GoldilocksExt5.embed (Goldilocks.ofNat ret) ∧
        s.mem Ram.CH_ROUND_ID = GoldilocksExt5.embed (Goldilocks.ofNat round) ∧
        s.mem Ram.CH_SQZ_CTR = GoldilocksExt5.embed (Goldilocks.ofNat ctr) ∧
        s.mem Ram.CH_SQZ_DOM = GoldilocksExt5.embed (Goldilocks.ofNat 15) ∧
        tape.b2Table (s.mem Ram.CH_STATE_H).c0.toNat = d ∧
        8*(s.mem Ram.B2_NEXT_H).c0.toNat+8 < Goldilocks.order)
      (fun s u => u.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        (u.mem Ram.B2_NEXT_H).c0.toNat = (s.mem Ram.B2_NEXT_H).c0.toNat+26 ∧
        u.mem Ram.CH_SQZ_CTR = GoldilocksExt5.embed (Goldilocks.ofNat (ctr+1)) ∧
        u.mem Ram.CH_OUT_POS = GoldilocksExt5.embed (Goldilocks.ofNat 0) ∧
        (∀ i, i < 8 → u.mem (Ram.CH_WORDS+i) =
          u64AsWordCell ((digest64Words (Sample.counterDigest round ctr d)).getD i 0)) ∧
        MemAgreeOn (Sample.refillFrame sp) s.mem u.mem) :=
  Refill.run_body lo hi retOrd r c reader feed code

/-- The remaining return PCs after the squeeze block has been popped. -/
structure Sample.WordCaller (m : Nat → GoldilocksExt5) (sp : Nat) : Prop where
  pointer : m Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat (sp+3))
  extension : m sp = GoldilocksExt5.embed (Goldilocks.ofNat 7264)
  base : m (sp+1) = GoldilocksExt5.embed (Goldilocks.ofNat 24693)
  word : m (sp+2) = GoldilocksExt5.embed (Goldilocks.ofNat 24648)

/-- A checked first squeeze returns to the word sampler before any
canonicality test. No successful rejection-sampling outcome is assumed. -/
theorem ProductionRom.sample_block {sys : System Goldilocks Digest64}
    {pre : BatchPreamble Goldilocks Digest64}
    (ok : ProductionRom.checkSample prog = true)
    (lo : Ram.CALL_STACK_BASE ≤ sp) (hi : sp+9 < Ram.CALL_STACK_BASE+32) :
    ExecLeadsP prog pubIo hop3Cdhz25ProdConfig.memSize tape 7263 24609
      (fun s => s.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        Hop3Phase3Absorbing tape s.mem sys.fri (Sample.beforeSample sys pre d).inner.pending.data.toList ∧
        8*((s.mem Ram.B2_NEXT_H).c0.toNat+26)+8 < Goldilocks.order)
      (fun s u => Sample.WordCaller u.mem sp ∧
        (u.mem Ram.B2_NEXT_H).c0.toNat = (s.mem Ram.B2_NEXT_H).c0.toNat+52 ∧
        u.mem Ram.CH_SQZ_CTR = GoldilocksExt5.embed (Goldilocks.ofNat 1) ∧
        u.mem Ram.CH_OUT_POS = GoldilocksExt5.embed (Goldilocks.ofNat 0) ∧
        tape.b2Table (u.mem Ram.CH_STATE_H).c0.toNat =
          (Sample.beforeSample sys pre d).inner.flushIfPending.state ∧
        (∀ i, i < 8 → u.mem (Ram.CH_WORDS+i) =
          u64AsWordCell ((Sample.beforeSample sys pre d).inner.squeezeBlock.2.getD i 0)) ∧
        MemAgreeOn (Sample.frame sp) s.mem u.mem) := by
  intro fuel s hp ⟨ss,state,budget⟩ run
  obtain ⟨f,u,hf,hu,pu,⟨saved,cost,done,keep⟩,ru⟩ :=
    ProductionRom.sample_flush (sys := sys) (pre := pre) (d := d) ok lo hi
      fuel s hp ⟨ss,state,by omega⟩ run
  simp only [ProductionRom.checkSample,ProductionRom.checkMessages,ProductionRom.checkObserve,
    Bool.and_eq_true,checkAt_iff] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨baseOk,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,reader⟩,_⟩,sq⟩,_⟩,_⟩,_⟩ := ok
  obtain ⟨_,_,_,_,_,sub,_⟩ := ProductionRom.checked baseOk
  unfold Ram.CALL_STACK_BASE at lo hi
  obtain ⟨g,v,hg,hv,pv,⟨sv,used,num,pos,ws,app⟩,rv⟩ :=
    Sample.exec_blockBody (sp := sp+3) (ret := 24609) (round := 1) (ctr := 0)
      (d := (Sample.beforeSample sys pre d).inner.flushIfPending.state)
      (by omega) (by omega) (by decide) (by decide) (by decide)
      reader sub.cFeed5 (codeAt_append_right sq) f u pu
      ⟨saved.pointer,saved.block,done.round,done.ctr,done.squeeze,done.state,by omega⟩ ru
  have stackSlot (a : Nat) (lower : sp ≤ a) (upper : a < sp+3) : v.mem a = u.mem a :=
    app _ (.inl (.inl ⟨by unfold Ram.CALL_STACK_BASE; omega,.inl upper⟩))
  refine ⟨g,v,hg.trans hf,hu.trans hv,pv,
    ⟨⟨sv,(stackSlot _ (by omega) (by omega)).trans saved.extension,
      (stackSlot _ (by omega) (by omega)).trans saved.base,
      (stackSlot _ (by omega) (by omega)).trans saved.word⟩,by omega,num,pos,?_,?_,?_⟩,rv⟩
  · rw [app _ (.inr (.inl (by decide))),done.state]
  · have spec := Sample.first_flush sys pre d
    dsimp only at spec
    rw [V7Challenger.squeezeBlock,spec]
    rw [spec] at ws
    exact ws
  · intro a ha
    have ha' : Sample.frame (sp+3) a := by unfold Sample.frame at *; omega
    rw [app _ (.inl ha'),keep _ ha]

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.Sample.exec_blockBody' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Sample.exec_blockBody

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.sample_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProductionRom.sample_block

end Cryptix.CertiWHIR.Exec.Hop3Rom

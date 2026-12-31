import CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3Sample

/-! # Hop 3 shared digest reader

The two squeeze calls read the same four interleaved tape lanes into
different destination buffers. Each iteration writes the upper word first,
reloads the packed lane, then writes the lower word. This proof follows
the 226 production instructions at PCs 21561 through 21786.
-/

set_option autoImplicit false
set_option maxRecDepth 8192

namespace Cryptix.CertiWHIR.Exec.Hop3Rom

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Blake2b
open Cryptix.CertiFRI.P3.V7 Cryptix.CertiWHIR.Blake2b512Air
open Cryptix.CertiWHIR.Hop4Air Cryptix.CertiWHIR.Hop3Air
open Cryptix.CertiWHIR.Exec.Ext5AirSound Cryptix.CertiWHIR.Exec.Hop4AirSound
open private Sample.read Sample.lane Sample.extract Sample.place
  from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3Sample
open private DigestHandle.packed DigestHandle.pair
  from CryptixProofs.CertiWHIR.Exec.Hop3Rom.PushDigestHandle

variable {prog : Array VmInstr} {pubIo : PubIoMap} {memSize : Nat} {tape : VmTape}
  {pc sp ret dst i : Nat} {d : Digest64}

namespace ReadState

private abbrev Mem := Nat → GoldilocksExt5
private abbrev cell (n : Nat) := GoldilocksExt5.embed (Goldilocks.ofNat n)
private abbrev word (d : Digest64) (i : Nat) := u64AsWordCell ((digest64Words d).getD i 0)

private theorem get_zero {a : Nat} (small : a < Goldilocks.order)
    (code : prog[pc]? = some (insLoadMem a)) :
    ExecLeadsP prog pubIo memSize tape pc (pc+1)
      (fun s => s.r1 = Goldilocks.ofNat 0)
      (fun s u => u.mem = s.mem ∧ u.r1 = Goldilocks.ofNat 0 ∧
        u.e = s.mem a ∧ u.r0 = (s.mem a).c0 ∧ u.r2 = s.r2) := by
  intro f s hp zero run
  obtain ⟨g,u,hg,hu,pu,⟨_,eu⟩,ru⟩ := exec_loadMem code f s hp trivial run
  have addr : (s.r1.add (Goldilocks.ofNat a)).toNat = a := by
    rw [zero,gl_add_ofNat_eq,Nat.zero_add,gl_toNat_ofNat_of_lt small]
  rw [addr] at eu
  exact ⟨g,u,hg,hu,pu,by rw [eu]; exact ⟨rfl,zero,rfl,rfl,rfl⟩,ru⟩

private theorem put_zero {a : Nat} (small : a < Goldilocks.order)
    (code : prog[pc]? = some (insStoreMem a)) :
    ExecLeadsP prog pubIo memSize tape pc (pc+1)
      (fun s => s.r1 = Goldilocks.ofNat 0)
      (fun s u => u.mem = memWrite s.mem a s.e ∧ u.r1 = Goldilocks.ofNat 0) := by
  intro f s hp zero run
  obtain ⟨g,u,hg,hu,pu,⟨_,eu⟩,ru⟩ := exec_storeMem code f s hp trivial run
  have addr : (s.r1.add (Goldilocks.ofNat a)).toNat = a := by
    rw [zero,gl_add_ofNat_eq,Nat.zero_add,gl_toNat_ofNat_of_lt small]
  rw [addr] at eu
  exact ⟨g,u,hg,hu,pu,by rw [eu]; exact ⟨rfl,zero⟩,ru⟩

private theorem load {a : Nat} (small : a < Goldilocks.order)
    (code : CodeAt prog pc (Sample.read a)) :
    ExecLeadsP prog pubIo memSize tape pc (pc+3) (fun _ => True)
      (fun s u => u.mem = s.mem ∧ u.r1 = Goldilocks.ofNat 0 ∧
        u.e = s.mem a ∧ u.r0 = (s.mem a).c0) := by
  intro f s hp _ run
  obtain ⟨g,u,hg,hu,pu,eu,ru⟩ :=
    exec_emitSetReg_ne0 (by decide) (by decide) (codeAt_append_left code) f s hp trivial run
  obtain ⟨j,v,hj,hv,pv,⟨mv,zero,e,r,_⟩,rv⟩ :=
    get_zero small (codeAt_head (codeAt_append_right code)) g u pu (by rw [eu]; rfl) ru
  exact ⟨j,v,hj.trans hg,hu.trans hv,pv,⟨by rw [mv,eu]; rfl,zero,by rw [e,eu]; rfl,
    by rw [r,eu]; rfl⟩,rv⟩

private theorem extract (lim : i+1 < 5) (moves : CodeAt prog pc (Sample.extract i)) :
    ExecLeadsP prog pubIo memSize tape pc (pc+8) (fun _ => True)
      (fun s u => u.mem = s.mem ∧ u.r1 = s.r1 ∧ u.e = DigestHandle.pair s.e i) := by
  intro f1 t1 p1 _ r1
  unfold Sample.extract at moves
  obtain ⟨f2, t2, hf2, ht2, p2, e2, r2⟩ :=
    exec_ext5GetLimb i (by omega) (codeAt_head moves) f1 t1 p1 trivial r1
  obtain ⟨f3, t3, hf3, ht3, p3, e3, r3⟩ :=
    exec_movFromR0 2 (by decide) (moves 1 (by simp)) f2 t2 p2 trivial r2
  obtain ⟨f4, t4, hf4, ht4, p4, e4, r4⟩ :=
    exec_ext5GetLimb (i+1) lim (moves 2 (by simp)) f3 t3 p3 trivial r3
  obtain ⟨f5, t5, hf5, ht5, p5, e5, r5⟩ :=
    exec_movFromR0 3 (by decide) (moves 3 (by simp)) f4 t4 p4 trivial r4
  obtain ⟨f6, t6, hf6, ht6, p6, e6, r6⟩ :=
    exec_movToR0 2 (by decide) (moves 4 (by simp)) f5 t5 p5 trivial r5
  obtain ⟨f7, t7, hf7, ht7, p7, e7, r7⟩ :=
    exec_ext5FromR0 (moves 5 (by simp)) f6 t6 p6 trivial r6
  obtain ⟨f8, t8, hf8, ht8, p8, e8, r8⟩ :=
    exec_movToR0 3 (by decide) (moves 6 (by simp)) f7 t7 p7 trivial r7
  obtain ⟨f9, t9, hf9, ht9, p9, e9, r9⟩ :=
    exec_ext5MulXAddR0 (moves 7 (by simp)) f8 t8 p8 (by rw [e8, e7]; rfl) r8
  exact ⟨f9,t9,by omega,by omega,p9,
    by rw [e9,e8,e7,e6,e5,e4,e3,e2]; exact ⟨rfl,rfl,rfl⟩,r9⟩

private theorem pack (lim : i < 4)
    (code : CodeAt prog pc (Sample.read Ram.B2_S3 ++ ([insB2ReadOutLane i] ++
      emitPackR0123 Ram.SCRATCH0))) :
    ExecLeadsP prog pubIo memSize tape pc (pc+14)
      (fun s => tape.b2Table (s.mem Ram.B2_S3).c0.toNat = d)
      (fun s u => u.mem = memWrite s.mem Ram.SCRATCH0 (DigestHandle.packed d i) ∧
        u.e = DigestHandle.packed d i) := by
  obtain ⟨rd,tail⟩ := codeAt_split code (n := 3) rfl
  obtain ⟨lane,packed⟩ := codeAt_split tail (n := 1) rfl
  intro f s hp src run
  obtain ⟨g,u,hg,hu,pu,⟨mu,_,_,r⟩,ru⟩ := load (by decide) rd f s hp trivial run
  obtain ⟨j,v,hj,hv,pv,ev,rv⟩ :=
    exec_b2ReadOutLane i lim (codeAt_head lane) g u pu trivial ru
  obtain ⟨k,w,hk,hw,pw,ew,rw'⟩ :=
    exec_emitPackR0123 (by decide) packed j v pv trivial rv
  exact ⟨k,w,by omega,by omega,pw,by rw [ew,ev,r,src,mu]; exact ⟨rfl,rfl⟩,rw'⟩

end ReadState

namespace ReadState

private theorem place {j : Nat} (ord : dst+j < Goldilocks.order)
    (code : CodeAt prog pc (Sample.place j)) :
    ExecLeadsP prog pubIo memSize tape pc (pc+7)
      (fun s => s.r1 = Goldilocks.ofNat 0 ∧ s.mem Ram.B2_S2 = cell dst)
      (fun s u => u.mem = memWrite (memWrite s.mem Ram.SCRATCH1 s.e) (dst+j) s.e) := by
  unfold Sample.place at code
  intro f s hp ⟨zero,dest⟩ run
  obtain ⟨f1,s1,hf1,hs1,p1,⟨m1,z1⟩,r1⟩ :=
    put_zero (by decide) (codeAt_head code) f s hp zero run
  obtain ⟨f2,s2,hf2,hs2,p2,⟨m2,z2,_,d2,_⟩,r2⟩ :=
    get_zero (a := Ram.B2_S2) (by decide) (code 1 (by simp)) f1 s1 p1 z1 r1
  obtain ⟨f3,s3,hf3,hs3,p3,e3,r3⟩ :=
    exec_movFromR0 2 (by decide) (code 2 (by simp)) f2 s2 p2 trivial r2
  obtain ⟨f4,s4,hf4,hs4,p4,⟨m4,_,v4,_,d4⟩,r4⟩ :=
    get_zero (a := Ram.SCRATCH1) (by decide) (code 3 (by simp)) f3 s3 p3
      (by rw [e3]; exact z2) r3
  obtain ⟨f5,s5,hf5,hs5,p5,e5,r5⟩ :=
    exec_movToR0 2 (by decide) (code 4 (by simp)) f4 s4 p4 trivial r4
  obtain ⟨f6,s6,hf6,hs6,p6,e6,r6⟩ :=
    exec_movFromR0 1 (by decide) (code 5 (by simp)) f5 s5 p5 trivial r5
  obtain ⟨f7,s7,hf7,hs7,p7,⟨_,e7⟩,r7⟩ :=
    exec_storeMem (off := j) (code 6 (by simp)) f6 s6 p6 trivial r6
  have m3 : s3.mem = memWrite s.mem Ram.SCRATCH1 s.e := by rw [e3]; exact m2.trans m1
  have m6 : s6.mem = memWrite s.mem Ram.SCRATCH1 s.e := by rw [e6,e5]; exact m4.trans m3
  have d6 : s6.r1 = Goldilocks.ofNat dst := by
    rw [e6,e5]
    change s4.r2 = _
    rw [d4,e3]
    change s2.r0 = _
    rw [d2,m1,memWrite_ne (by decide),dest]
    rfl
  have v6 : s6.e = s.e := by
    rw [e6,e5]
    change s4.e = _
    rw [v4,m3,memWrite_same]
  exact ⟨f7,s7,by omega,by omega,p7,
    by rw [e7,d6,gl_add_ofNat_eq,gl_toNat_ofNat_of_lt ord,m6,v6],r7⟩

private theorem high (ord : dst+(4+i) < Goldilocks.order)
    (code : CodeAt prog pc (Sample.extract 0 ++ (emitSetReg 1 0 ++ Sample.place (4+i)))) :
    ExecLeadsP prog pubIo memSize tape pc (pc+17)
      (fun s => s.e = DigestHandle.packed d i ∧ s.mem Ram.B2_S2 = cell dst)
      (fun s u => u.mem = memWrite (memWrite s.mem Ram.SCRATCH1 (word d (4+i)))
        (dst+(4+i)) (word d (4+i))) := by
  obtain ⟨moves,tail⟩ := codeAt_split code (n := 8) rfl
  obtain ⟨zero,put⟩ := codeAt_split tail (n := 2) rfl
  intro f s hp ⟨packed,addr⟩ run
  obtain ⟨g,u,hg,hu,pu,⟨mu,_,val⟩,ru⟩ := extract (by decide) moves f s hp trivial run
  obtain ⟨j,v,hj,hv,pv,ev,rv⟩ :=
    exec_emitSetReg_ne0 (by decide) (by decide) zero g u pu trivial ru
  obtain ⟨k,w,hk,hw,pw,mw,rw'⟩ :=
    place ord put j v pv ⟨by rw [ev]; rfl,by rw [ev]; exact (congrFun mu _).trans addr⟩ rv
  have hi : v.e = word d (4+i) := by rw [ev]; exact val.trans (by rw [packed]; rfl)
  have same : v.mem = s.mem := by rw [ev]; exact mu
  exact ⟨k,w,by omega,by omega,pw,by dsimp only; rw [mw,same,hi],rw'⟩

private theorem low (ord : dst+i < Goldilocks.order)
    (code : CodeAt prog pc (Sample.read Ram.SCRATCH0 ++ (Sample.extract 2 ++ Sample.place i))) :
    ExecLeadsP prog pubIo memSize tape pc (pc+18)
      (fun s => s.mem Ram.SCRATCH0 = DigestHandle.packed d i ∧ s.mem Ram.B2_S2 = cell dst)
      (fun s u => u.mem = memWrite (memWrite s.mem Ram.SCRATCH1 (word d i))
        (dst+i) (word d i)) := by
  obtain ⟨rd,tail⟩ := codeAt_split code (n := 3) rfl
  obtain ⟨moves,put⟩ := codeAt_split tail (n := 8) rfl
  intro f s hp ⟨packed,addr⟩ run
  obtain ⟨g,u,hg,hu,pu,⟨mu,zero,val,_⟩,ru⟩ := load (by decide) rd f s hp trivial run
  obtain ⟨j,v,hj,hv,pv,⟨mv,zv,pair⟩,rv⟩ := extract (by decide) moves g u pu trivial ru
  obtain ⟨k,w,hk,hw,pw,mw,rw'⟩ :=
    place ord put j v pv ⟨zv.trans zero,by rw [mv,mu,addr]⟩ rv
  have lo : v.e = word d i := by rw [pair,val,packed]; rfl
  exact ⟨k,w,by omega,by omega,pw,by dsimp only; rw [mw,mv,mu,lo],rw'⟩

private def outside (dst a : Nat) : Prop :=
  a ≠ Ram.SCRATCH0 ∧ a ≠ Ram.SCRATCH1 ∧ ¬ (dst ≤ a ∧ a < dst+8)

private def done (d : Digest64) (dst i : Nat) (m : Mem) : Prop :=
  ∀ j < i, m (dst+j) = word d j ∧ m (dst+(4+j)) = word d (4+j)

private theorem copy_lane (bound : i < 4) (dest : dst = Ram.BLK_W+1 ∨ dst = Ram.CH_WORDS)
    (code : CodeAt prog pc (Sample.lane i)) :
    ExecLeadsP prog pubIo memSize tape pc (pc+49)
      (fun s => tape.b2Table (s.mem Ram.B2_S3).c0.toNat = d ∧
        s.mem Ram.B2_S2 = cell dst ∧ done d dst i s.mem)
      (fun s u => done d dst (i+1) u.mem ∧ MemAgreeOn (outside dst) s.mem u.mem) := by
  unfold Sample.lane at code
  have code' : CodeAt prog pc
      ((Sample.read Ram.B2_S3 ++ ([insB2ReadOutLane i] ++ emitPackR0123 Ram.SCRATCH0)) ++
       ((Sample.extract 0 ++ (emitSetReg 1 0 ++ Sample.place (4+i))) ++
        (Sample.read Ram.SCRATCH0 ++ (Sample.extract 2 ++ Sample.place i)))) := by
    simpa only [← List.append_assoc] using code
  obtain ⟨read,tail⟩ := codeAt_split code' (n := 14) rfl
  obtain ⟨top,bot⟩ := codeAt_split tail (n := 17) rfl
  intro f s hp ⟨src,addr,prev⟩ run
  unfold Ram.BLK_W Ram.CH_WORDS at dest
  obtain ⟨g,u,hg,hu,pu,⟨mu,packed⟩,ru⟩ := pack (d := d) bound read f s hp src run
  obtain ⟨j,v,hj,hv,pv,mv,rv⟩ :=
    high (d := d) (dst := dst) (by unfold Goldilocks.order; omega) top g u pu
      ⟨packed,by rw [mu,memWrite_ne (by decide),addr]⟩ ru
  obtain ⟨k,w,hk,hw,pw,mw,rw'⟩ :=
    low (d := d) (dst := dst) (by unfold Goldilocks.order; omega) bot j v pv
      ⟨by rw [mv,memWrite_ne (by unfold Ram.SCRATCH0; omega),memWrite_ne (by decide),mu,memWrite_same],
       by rw [mv,memWrite_ne (by unfold Ram.B2_S2; omega),memWrite_ne (by decide),mu,
         memWrite_ne (by decide),addr]⟩ rv
  have same (a : Nat) (nz : a ≠ Ram.SCRATCH0) (ns : a ≠ Ram.SCRATCH1)
      (lo : a ≠ dst+i) (hi : a ≠ dst+(4+i)) : w.mem a = s.mem a := by
    rw [mw,memWrite_ne lo,memWrite_ne ns,mv,memWrite_ne hi,memWrite_ne ns,mu,memWrite_ne nz]
  refine ⟨k,w,by omega,by omega,pw,⟨?_,?_⟩,rw'⟩
  · intro a ha
    by_cases eq : a = i
    · subst a
      exact ⟨by rw [mw,memWrite_same],
        by rw [mw,memWrite_ne (by omega),memWrite_ne (by unfold Ram.SCRATCH1; omega),mv,memWrite_same]⟩
    · rw [same _ (by unfold Ram.SCRATCH0; omega) (by unfold Ram.SCRATCH1; omega) (by omega) (by omega),
        same _ (by unfold Ram.SCRATCH0; omega) (by unfold Ram.SCRATCH1; omega) (by omega) (by omega)]
      exact prev a (by omega)
  · intro a ha
    obtain ⟨nz,ns,range⟩ := ha
    exact same _ nz ns (by omega) (by omega)

end ReadState

namespace ReadState

private theorem size (n : Nat) : ((List.range n).flatMap Sample.lane).length = 49*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      List.length_append,ih,show (Sample.lane n).length = 49 from rfl,Nat.mul_succ]

private theorem lanes (bound : i ≤ 4) (dest : dst = Ram.BLK_W+1 ∨ dst = Ram.CH_WORDS)
    (code : CodeAt prog pc ((List.range i).flatMap Sample.lane)) :
    ExecLeadsS prog pubIo memSize tape pc (pc+49*i)
      (fun s => tape.b2Table (s.mem Ram.B2_S3).c0.toNat = d ∧ s.mem Ram.B2_S2 = cell dst)
      (fun s u => done d dst i u.mem ∧ MemAgreeOn (outside dst) s.mem u.mem) := by
  induction i with
  | zero =>
    intro f s hp _ run
    exact ⟨f,s,le_rfl,le_rfl,hp,⟨fun j hj => by omega,memAgreeOn_refl⟩,run⟩
  | succ i ih =>
    rw [List.range_succ,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil] at code
    obtain ⟨first,last⟩ := codeAt_split code (size i)
    intro f s hp ⟨src,addr⟩ run
    obtain ⟨g,u,hg,hu,pu,⟨prev,app⟩,ru⟩ :=
      ih (by omega) first f s hp ⟨src,addr⟩ run
    have keep2 : outside dst Ram.B2_S2 := by
      rcases dest with h|h <;> rw [h] <;> unfold outside <;> decide
    have keep3 : outside dst Ram.B2_S3 := by
      rcases dest with h|h <;> rw [h] <;> unfold outside <;> decide
    obtain ⟨j,v,hj,hv,pv,⟨all,app'⟩,rv⟩ :=
      copy_lane (d := d) (by omega) dest last g u pu
        ⟨by rw [app _ keep3,src],by rw [app _ keep2,addr],prev⟩ ru
    exact ⟨j,v,by omega,by omega,by rw [Nat.mul_succ,← Nat.add_assoc]; exact pv,
      ⟨all,memAgreeOn_trans app app'⟩,rv⟩

private theorem setup (code : CodeAt prog pc (Sample.read Ram.ARG0 ++
    [insStoreMem Ram.B2_S3,insLoadMem Ram.ARG1,insStoreMem Ram.B2_S2])) :
    ExecLeadsP prog pubIo memSize tape pc (pc+6) (fun _ => True)
      (fun s u => u.mem = memWrite (memWrite s.mem Ram.B2_S3 (s.mem Ram.ARG0))
        Ram.B2_S2 (s.mem Ram.ARG1)) := by
  obtain ⟨rd,moves⟩ := codeAt_split code (n := 3) rfl
  intro f s hp _ run
  obtain ⟨g,u,hg,hu,pu,⟨mu,zero,value,_⟩,ru⟩ := load (by decide) rd f s hp trivial run
  obtain ⟨j,v,hj,hv,pv,⟨mv,zv⟩,rv⟩ := put_zero (by decide) (codeAt_head moves) g u pu zero ru
  obtain ⟨k,w,hk,hw,pw,⟨mw,zw,addr,_,_⟩,rw'⟩ :=
    get_zero (a := Ram.ARG1) (by decide) (moves 1 (by decide)) j v pv zv rv
  obtain ⟨l,x,hl,hx,px,⟨mx,_⟩,rx⟩ :=
    put_zero (a := Ram.B2_S2) (by decide) (moves 2 (by decide)) k w pw zw rw'
  exact ⟨l,x,by omega,by omega,px,
    by dsimp only; rw [mx,addr,mw,mv,memWrite_ne (by decide),mu,value],rx⟩

private theorem completed {m : Mem} (all : done d dst 4 m) :
    ∀ i < 8, m (dst+i) = word d i := by
  intro j hj
  by_cases small : j < 4
  · exact (all j small).1
  · have upper := (all (j-4) (by omega)).2
    rw [show 4+(j-4) = j by omega] at upper
    exact upper

end ReadState

/-- Execute the same shared state reader at both calls from the production
squeeze routine. All eight words come from the single input handle. Only
the two designated scratch cells, the two saved arguments, the return stack
and the eight destination cells are excluded from the frame. -/
theorem Sample.exec_readState (lo : 10 ≤ sp) (hi : sp+1 < 42)
    (retOrd : ret < Goldilocks.order) (dest : dst = Ram.BLK_W+1 ∨ dst = Ram.CH_WORDS)
    (code : CodeAt prog 21561 Sample.readState) :
    ExecLeadsP prog pubIo memSize tape 21561 ret
      (fun s => s.r3 = Goldilocks.ofNat ret ∧
        s.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        tape.b2Table (s.mem Ram.ARG0).c0.toNat = d ∧
        s.mem Ram.ARG1 = GoldilocksExt5.embed (Goldilocks.ofNat dst))
      (fun s u => u.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        (∀ i, i < 8 → u.mem (dst+i) = u64AsWordCell ((digest64Words d).getD i 0)) ∧
        MemAgreeOn (fun a => a ≠ sp ∧ a ≠ Ram.SP ∧ a ≠ Ram.B2_S2 ∧ a ≠ Ram.B2_S3 ∧
          a ≠ Ram.SCRATCH0 ∧ a ≠ Ram.SCRATCH1 ∧ ¬ (dst ≤ a ∧ a < dst+8)) s.mem u.mem) := by
  unfold Sample.readState at code
  obtain ⟨push,rest⟩ := codeAt_split code (n := 14) rfl
  obtain ⟨setup,tail⟩ := codeAt_split rest (n := 6) rfl
  obtain ⟨lanes,pop⟩ := codeAt_split tail (n := 196) rfl
  intro f s hp ⟨ra,stack,src,addr⟩ run
  obtain ⟨g,u,hg,hu,pu,mu,ru⟩ :=
    exec_emitPushRa_at (sp := sp) (retPc := ret) lo hi push f s hp ⟨ra,stack⟩ run
  obtain ⟨j,v,hj,hv,pv,mv,rv⟩ := ReadState.setup setup g u pu trivial ru
  obtain ⟨k,w,hk,hw,pw,⟨all,app⟩,rw'⟩ :=
    ReadState.lanes (d := d) (by decide) dest lanes j v pv
      ⟨by rw [mv,memWrite_ne (by decide),memWrite_same,mu,memWrite_ne (by unfold Ram.ARG0; omega),
         memWrite_ne (by decide),src],
       by rw [mv,memWrite_same,mu,memWrite_ne (by unfold Ram.ARG1; omega),memWrite_ne (by decide),addr]⟩ rv
  unfold Ram.BLK_W Ram.CH_WORDS at dest
  have keepSlot : ReadState.outside dst sp := by
    unfold ReadState.outside Ram.SCRATCH0 Ram.SCRATCH1
    omega
  have keepSP : ReadState.outside dst Ram.SP := by
    unfold ReadState.outside Ram.SCRATCH0 Ram.SCRATCH1 Ram.SP
    omega
  obtain ⟨l,x,hl,hx,px,mx,rx⟩ :=
    exec_emitPopRaAndRet_at (sp := sp) lo hi retOrd pop k w pw
      ⟨by rw [app _ keepSP,mv,memWrite_ne (by decide),memWrite_ne (by decide),mu,
         memWrite_ne (by unfold Ram.SP; omega),memWrite_same],
       by rw [app _ keepSlot,mv,memWrite_ne (by unfold Ram.B2_S2; omega),
          memWrite_ne (by unfold Ram.B2_S3; omega),mu,memWrite_same]; rfl⟩ rw'
  refine ⟨l,x,by omega,by omega,px,⟨by rw [mx,memWrite_same],?_,?_⟩,rx⟩
  · intro a ha
    rw [mx,memWrite_ne (by unfold Ram.SP; omega)]
    exact ReadState.completed all a ha
  · intro a ha
    obtain ⟨slot,spNe,s2,s3,rest⟩ := ha
    rw [mx,memWrite_ne spNe,app _ rest,mv,memWrite_ne s2,memWrite_ne s3,
      mu,memWrite_ne slot,memWrite_ne spNe]

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.Sample.exec_readState' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Sample.exec_readState

end Cryptix.CertiWHIR.Exec.Hop3Rom

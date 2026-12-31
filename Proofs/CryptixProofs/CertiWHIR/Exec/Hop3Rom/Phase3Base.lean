import CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3Canonical

/-! # Hop 3 bounded base-field sampling

The word sampler either uses a buffered word or enters the shared squeeze
routine. After the word call, the base-field loop returns on the first
canonical word. At bounded exhaustion the VM is poised to sample another
word and still has its caller's return address on the stack.
-/

set_option autoImplicit false
set_option maxRecDepth 8192

namespace Cryptix.CertiWHIR.Exec.Hop3Rom

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Blake2b
open Cryptix.CertiFRI.P3.V7 Cryptix.CertiWHIR.Blake2b512Air
open Cryptix.CertiWHIR.Hop4Air Cryptix.CertiWHIR.Hop3Air
open Cryptix.CertiWHIR.Exec.Ext5AirSound Cryptix.CertiWHIR.Exec.Hop4AirSound
open private Sample.exec_read Sample.posGuard Sample.takeWord Sample.exec_push_call
  Sample.pushed Sample.push_sp Sample.push_same Sample.push_preserved
  from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3Sample

variable {prog : Array VmInstr} {pubIo : PubIoMap} {memSize : Nat} {tape : VmTape}
  {sp ret pos : Nat} {w : UInt64}

namespace BaseCall

private abbrev Mem := Nat → GoldilocksExt5
private abbrev cell (n : Nat) := GoldilocksExt5.embed (Goldilocks.ofNat n)
private abbrev handle (m : Mem) := (m Ram.B2_NEXT_H).c0.toNat
private abbrev stack (m : Mem) (sp : Nat) := m Ram.SP = cell sp

end BaseCall

open BaseCall

/-- Select a refill only when the output cursor is exactly eight. The
buffered branch restores the cursor in the register used by the word load. -/
theorem Sample.exec_word_prefix (lo : 10 ≤ sp) (hi : sp+1 < 42)
    (valid : pos ≤ 8) (code : CodeAt prog 24486 Sample.sampleU64) :
    ExecLeadsP prog pubIo memSize tape 24486 (if pos = 8 then 24368 else 24512)
      (fun s => s.r3 = Goldilocks.ofNat ret ∧ stack s.mem sp ∧ s.mem Ram.CH_OUT_POS = cell pos)
      (fun s u => u.mem = memWrite (memWrite s.mem Ram.SP (cell (sp+1))) sp (cell ret) ∧
        (if pos = 8 then u.r3 = Goldilocks.ofNat 24509 else u.r0 = Goldilocks.ofNat pos)) := by
  obtain ⟨push,c1⟩ := codeAt_split code (n := 14) rfl
  obtain ⟨test,c2⟩ := codeAt_split c1 (n := 8) rfl
  obtain ⟨load,branch⟩ := codeAt_split test (n := 3) rfl
  intro fuel s hp ⟨ra,ss,cursor⟩ run
  obtain ⟨f,u,hf,hu,pu,mu,ru⟩ :=
    exec_emitPushRa_at (sp := sp) (retPc := ret) lo hi push fuel s hp ⟨ra,ss⟩ run
  obtain ⟨g,v,hg,hv,pv,⟨mv,value,_⟩,rv⟩ :=
    Sample.exec_read (by decide) load f u pu trivial ru
  have read : v.r0 = Goldilocks.ofNat pos := by
    rw [value,mu,memWrite_ne (by unfold Ram.CH_OUT_POS; omega),memWrite_ne (by decide),cursor]
    rfl
  obtain ⟨j,z,hj,hz,rz,jump⟩ := exec_emitBneImmSkip_split
    (target := 24512) (val := 8) (by decide) (by decide) branch pv rv
  rcases jump with ⟨eq,ez⟩ | ⟨ne,ez⟩
  · have maxed := gl_ofNat_inj_of_lt (valid.trans_lt (by decide)) (by decide) (read.symm.trans eq)
    obtain ⟨k,x,hk,hx,px,ex,rx⟩ :=
      exec_jal (target := 24368) (by decide) (codeAt_head c2) j z (by rw [ez]) trivial rz
    exact ⟨k,x,by omega,by omega,by rw [ite_eq_left maxed]; exact px,
      ⟨by rw [ex,ez]; exact mv.trans mu,by rw [ite_eq_left maxed,ex]⟩,rx⟩
  · have buffered : pos ≠ 8 := fun h => ne (by rw [read,h])
    exact ⟨j,z,by omega,by omega,by rw [ite_eq_right buffered,ez],
      ⟨by rw [ez]; exact mv.trans mu,by rw [ite_eq_right buffered,ez]; exact read⟩,rz⟩

namespace BaseCall

private theorem take (valid : pos < 8) (code : CodeAt prog 24512 Sample.takeWord) :
    ExecLeadsP prog pubIo memSize tape 24512 24523
      (fun s => s.r0 = Goldilocks.ofNat pos ∧ s.mem (Ram.CH_WORDS + pos) = u64AsWordCell w)
      (fun s u => u.mem = memWrite (memWrite s.mem Ram.RET0 (u64AsWordCell w))
        Ram.CH_OUT_POS (cell (pos+1))) := by
  unfold Sample.takeWord at code
  obtain ⟨read,tail⟩ := codeAt_split code (n := 4) rfl
  obtain ⟨zero,store⟩ := codeAt_split tail (n := 2) rfl
  intro f s hp ⟨index,word⟩ run
  obtain ⟨f1,s1,hf1,hs1,p1,e1,r1⟩ :=
    exec_movFromR0 2 (by decide) (codeAt_head read) f s hp trivial run
  obtain ⟨f2,s2,hf2,hs2,p2,e2,r2⟩ :=
    exec_addi Ram.CH_WORDS (read 1 (by decide)) f1 s1 p1 trivial r1
  obtain ⟨f3,s3,hf3,hs3,p3,e3,r3⟩ :=
    exec_movFromR0 1 (by decide) (read 2 (by decide)) f2 s2 p2 trivial r2
  obtain ⟨f4,s4,hf4,hs4,p4,⟨_,e4⟩,r4⟩ :=
    exec_loadMem (off := 0) (read 3 (by decide)) f3 s3 p3 trivial r3
  have addr : (s3.r1.add (Goldilocks.ofNat 0)).toNat = Ram.CH_WORDS + pos := by
    simp only [e3,e2,e1,VmState.setReg,index,gl_add_ofNat_eq,Nat.add_zero]
    rw [gl_toNat_ofNat_of_lt (by unfold Ram.CH_WORDS Goldilocks.order; omega),Nat.add_comm]
  rw [addr] at e4
  obtain ⟨f5,s5,hf5,hs5,p5,e5,r5⟩ :=
    exec_emitSetReg_ne0 (by decide) (by decide) zero f4 s4 p4 trivial r4
  obtain ⟨f6,s6,hf6,hs6,p6,⟨_,e6⟩,r6⟩ :=
    exec_storeMem (off := Ram.RET0) (codeAt_head store) f5 s5 p5 trivial r5
  have atRet : (s5.r1.add (Goldilocks.ofNat Ram.RET0)).toNat = Ram.RET0 := by rw [e5]; rfl
  rw [atRet] at e6
  obtain ⟨f7,s7,hf7,hs7,p7,e7,r7⟩ :=
    exec_movToR0 2 (by decide) (store 1 (by decide)) f6 s6 p6 trivial r6
  obtain ⟨f8,s8,hf8,hs8,p8,e8,r8⟩ :=
    exec_addi 1 (store 2 (by decide)) f7 s7 p7 trivial r7
  obtain ⟨f9,s9,hf9,hs9,p9,e9,r9⟩ :=
    exec_ext5FromR0 (store 3 (by decide)) f8 s8 p8 trivial r8
  obtain ⟨g,u,hg,hu,pu,⟨_,eu⟩,ru⟩ :=
    exec_storeMem (off := Ram.CH_OUT_POS) (store 4 (by decide)) f9 s9 p9 trivial r9
  have atCursor : (s9.r1.add (Goldilocks.ofNat Ram.CH_OUT_POS)).toNat = Ram.CH_OUT_POS := by
    rw [e9,e8,e7,e6,e5]; rfl
  rw [atCursor] at eu
  refine ⟨g,u,by omega,by omega,pu,?_,ru⟩
  simp only [eu,e9,e8,e7,e6,e5,e4,e3,e2,e1,VmState.getReg,VmState.setReg,index,word,
    gl_add_ofNat_eq,cell]

end BaseCall

/-- Consume one word from the output array and restore the word caller's
stack. Both paths, buffered and newly refilled, join here. -/
theorem Sample.exec_takeWord (lo : 10 ≤ sp) (hi : sp+1 < 42) (retOrd : ret < Goldilocks.order)
    (valid : pos < 8) (code : CodeAt prog 24486 Sample.sampleU64) :
    ExecLeadsP prog pubIo memSize tape 24512 ret
      (fun s => s.r0 = Goldilocks.ofNat pos ∧ s.mem (Ram.CH_WORDS+pos) = u64AsWordCell w ∧
        stack s.mem (sp+1) ∧ s.mem sp = cell ret)
      (fun s u => u.mem = memWrite (memWrite (memWrite s.mem Ram.RET0 (u64AsWordCell w))
        Ram.CH_OUT_POS (cell (pos+1))) Ram.SP (cell sp)) := by
  have tail := codeAt_append_right (codeAt_append_right (codeAt_append_right
    (codeAt_append_right code)))
  obtain ⟨take,pop⟩ := codeAt_split tail (n := 11) rfl
  intro f s hp ⟨index,word,ss,slot⟩ run
  obtain ⟨g,u,hg,hu,pu,mu,ru⟩ := BaseCall.take (w := w) valid take f s hp ⟨index,word⟩ run
  obtain ⟨j,v,hj,hv,pv,mv,rv⟩ := exec_emitPopRaAndRet_at (sp := sp) lo hi retOrd pop g u pu
    ⟨by rw [mu,memWrite_ne (by decide),memWrite_ne (by decide)]; exact ss,
     by rw [mu,memWrite_ne (by unfold Ram.CH_OUT_POS; omega),
       memWrite_ne (by unfold Ram.RET0; omega),slot]; rfl⟩ ru
  rw [mu] at mv
  exact ⟨j,v,hj.trans hg,hu.trans hv,pv,mv,rv⟩

namespace Sample

/-- The challenger invariant depends only on the streaming and challenger
cells. Saving the return address and writing RET0 preserve those cells. -/
def WordStable (Inv : (Nat → GoldilocksExt5) → V7Challenger → Prop) : Prop :=
  ∀ {m n : Nat → GoldilocksExt5} {c : V7Challenger}, Inv m c → MemAgreeOn (fun a => 46 ≤ a ∧ a ≤ 99) m n → Inv n c

/-- Execution interface of a single raw-word call, including the refill
cost and preservation of earlier stack slots and saved extension limbs. -/
def WordStep (prog : Array VmInstr) (pubIo : PubIoMap) (memSize : Nat) (tape : VmTape)
    (Inv : (Nat → GoldilocksExt5) → V7Challenger → Prop) : Prop :=
  ∀ {sp ret : Nat} {c next : V7Challenger} {w : UInt64}, 10 ≤ sp → sp+7 < 42 →
    ret < Goldilocks.order → c.squeezeCtr.toNat+1 < Goldilocks.order →
    c.sampleU64 = (next,w) →
    ExecLeadsP prog pubIo memSize tape 24486 ret
      (fun s => s.r3 = Goldilocks.ofNat ret ∧ stack s.mem sp ∧ Inv s.mem c ∧
        8*(handle s.mem+52)+8 < Goldilocks.order)
      (fun s u => stack u.mem sp ∧ u.mem Ram.RET0 = u64AsWordCell w ∧ Inv u.mem next ∧
        next.squeezeCtr.toNat ≤ c.squeezeCtr.toNat+1 ∧ handle u.mem ≤ handle s.mem+52 ∧
        MemAgreeOn (frame sp) s.mem u.mem)

/-- A missing value at the bound leaves the VM at the next word call.
The saved return address stays on the stack in that case. -/
def basePC (ret : Nat) (value : Option Goldilocks) : Nat :=
  match value with
  | some _ => ret
  | none => 24486

def baseExit (sp ret : Nat) (value : Option Goldilocks) (u : VmState) : Prop :=
  match value with
  | some x => stack u.mem sp ∧ u.mem Ram.RET0 = GoldilocksExt5.embed x
  | none => u.r3 = Goldilocks.ofNat 24548 ∧ stack u.mem (sp+1) ∧ u.mem sp = cell ret

end Sample

variable {Inv : (Nat → GoldilocksExt5) → V7Challenger → Prop}
  {n : Nat} {c next : V7Challenger} {value : Option Goldilocks}

namespace BaseCall

private theorem liftFrame {a : Nat} (ha : Sample.frame sp a) : Sample.frame (sp+1) a := by
  unfold Sample.frame at *
  omega

private theorem restore {m m' : Mem} {x : Goldilocks}
    (hi : sp < 42) (stable : Sample.WordStable Inv) (state : Inv m c)
    (write : m' = memWrite (memWrite m Ram.RET0 (GoldilocksExt5.embed x)) Ram.SP (cell sp)) :
    (stack m' sp ∧ m' Ram.RET0 = GoldilocksExt5.embed x) ∧ Inv m' c ∧
      handle m' = handle m ∧ MemAgreeOn (Sample.frame sp) m m' := by
  refine ⟨⟨?_,?_⟩,stable state ?_,?_,?_⟩
  · unfold stack; rw [write,memWrite_same]
  · rw [write,memWrite_ne (by decide),memWrite_same]
  · intro a ha
    rw [write,memWrite_ne (by unfold Ram.SP; omega),memWrite_ne (by unfold Ram.RET0; omega)]
  · unfold handle; rw [write,memWrite_ne (by decide),memWrite_ne (by decide)]
  · intro a ha
    unfold Sample.frame Ram.STD_S0 StdRam.APP_BASE Ram.CALL_STACK_BASE at ha
    rw [write,memWrite_ne (by unfold Ram.SP; omega),memWrite_ne (by unfold Ram.RET0; omega)]

private theorem loop (stable : Sample.WordStable Inv)
    (word : Sample.WordStep prog pubIo memSize tape Inv)
    (lo : 10 ≤ sp) (hi : sp+8 < 42) (retOrd : ret < Goldilocks.order)
    (code : CodeAt prog 24533 Sample.sampleBase)
    (cap : c.squeezeCtr.toNat+n < Goldilocks.order)
    (sample : c.sampleBaseAux n = (next,value)) :
    ExecLeadsS prog pubIo memSize tape 24486 (Sample.basePC ret value)
      (fun s => s.r3 = Goldilocks.ofNat 24548 ∧ stack s.mem (sp+1) ∧ s.mem sp = cell ret ∧
        Inv s.mem c ∧ 8*(handle s.mem+52*n)+8 < Goldilocks.order)
      (fun s u => Sample.baseExit sp ret value u ∧ Inv u.mem next ∧
        next.squeezeCtr.toNat ≤ c.squeezeCtr.toNat+n ∧ handle u.mem ≤ handle s.mem+52*n ∧
        MemAgreeOn (Sample.frame sp) s.mem u.mem) := by
  induction n generalizing c with
  | zero =>
    rw [V7Challenger.sampleBaseAux] at sample
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj sample
    intro f s hp ⟨ra,ss,slot,state,_⟩ run
    exact ⟨f,s,le_rfl,le_rfl,hp,⟨⟨ra,ss,slot⟩,state,le_rfl,le_rfl,memAgreeOn_refl⟩,run⟩
  | succ n ih =>
    intro f s hp ⟨ra,ss,slot,state,budget⟩ run
    obtain ⟨after,w,draw⟩ : ∃ a b, c.sampleU64 = (a,b) :=
      ⟨c.sampleU64.1,c.sampleU64.2,rfl⟩
    obtain ⟨g,u,hg,hu,pu,⟨su,val,live,count,cost,keep⟩,ru⟩ :=
      word (sp := sp+1) (ret := 24548) (by omega) hi (by decide) (by omega) draw
        f s hp ⟨ra,ss,state,by omega⟩ run
    have saved : u.mem sp = cell ret :=
      (keep _ (.inl ⟨lo,by omega⟩)).trans slot
    have same : MemAgreeOn (Sample.frame sp) s.mem u.mem := fun a ha => keep a (liftFrame ha)
    obtain ⟨j,v,hj,hv,pv,post,rv⟩ :=
      Sample.exec_base_attempt lo (by omega) retOrd code draw g u pu ⟨su,saved,val⟩ ru
    cases canon : Goldilocks.ofCanonical? w with
    | none =>
      rw [canon] at post pv
      obtain ⟨call,mv,_,more⟩ := post
      rw [more n] at sample
      obtain ⟨k,z,hk,hz,pz,⟨exit,live',count',spent,kept⟩,rz⟩ :=
        ih (c := after) (by omega) sample j v pv
          (by dsimp only; rw [mv]; exact ⟨call,su,saved,live,by omega⟩) rv
      rw [mv] at spent kept
      exact ⟨k,z,by omega,by omega,pz,
        ⟨exit,live',by omega,by omega,memAgreeOn_trans same kept⟩,rz⟩
    | some x =>
      rw [canon] at post pv
      obtain ⟨mv,success⟩ := post
      rw [success n] at sample
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj sample
      obtain ⟨exit,live',eq,kept⟩ := restore (Inv := Inv) (c := after) (by omega) stable live mv
      exact ⟨j,v,by omega,by omega,pv,
        ⟨exit,live',by omega,by omega,memAgreeOn_trans same kept⟩,rv⟩

end BaseCall

/-- The full base subroutine, with the live word sampler as an explicit
input. Exhaustion is represented by a suspended retry at PC 24486. -/
theorem Sample.exec_base_bounded (stable : Sample.WordStable Inv)
    (word : Sample.WordStep prog pubIo memSize tape Inv)
    (lo : 10 ≤ sp) (hi : sp+8 < 42) (retOrd : ret < Goldilocks.order)
    (code : CodeAt prog 24533 Sample.sampleBase)
    (cap : c.squeezeCtr.toNat+n < Goldilocks.order)
    (sample : c.sampleBaseAux n = (next,value)) :
    ExecLeadsP prog pubIo memSize tape 24533 (Sample.basePC ret value)
      (fun s => s.r3 = Goldilocks.ofNat ret ∧ stack s.mem sp ∧ Inv s.mem c ∧
        8*(handle s.mem+52*n)+8 < Goldilocks.order)
      (fun s u => Sample.baseExit sp ret value u ∧ Inv u.mem next ∧
        next.squeezeCtr.toNat ≤ c.squeezeCtr.toNat+n ∧ handle u.mem ≤ handle s.mem+52*n ∧
        MemAgreeOn (Sample.frame sp) s.mem u.mem) := by
  intro f s hp ⟨ra,ss,state,budget⟩ run
  obtain ⟨g,u,hg,hu,pu,⟨addr,mu⟩,ru⟩ :=
    Sample.exec_push_call (ret := ret) lo (by omega) (by decide) (codeAt_append_left code)
      f s hp ⟨ra,ss⟩ run
  have unchanged (a : Nat) (ha : a < 9 ∨ 42 ≤ a) : u.mem a = s.mem a := by
    rw [mu,Sample.push_preserved lo (by omega) ha]
  have live : Inv u.mem c := stable state (fun a ha => unchanged _ (.inr (by omega)))
  have same : handle u.mem = handle s.mem := by unfold handle; rw [unchanged _ (.inl (by decide))]
  obtain ⟨j,v,hj,hv,pv,⟨exit,live',count,cost,keep⟩,rv⟩ :=
    BaseCall.loop (Inv := Inv) stable word lo hi retOrd code cap sample g u pu
      ⟨addr,by rw [mu]; exact Sample.push_sp lo,
       by rw [mu,Sample.pushed,memWrite_same],live,by rw [same]; exact budget⟩ ru
  rw [same] at cost
  refine ⟨j,v,by omega,by omega,pv,⟨exit,live',count,cost,?_⟩,rv⟩
  intro a ha
  rw [keep _ ha,mu]
  unfold Sample.frame Ram.CALL_STACK_BASE Ram.STD_S0 StdRam.APP_BASE at ha
  exact Sample.push_same (by omega) (by unfold Ram.SP; omega)

/-- A successful bounded sample returns the exact field element to the
caller. The number of counter increments and handle allowance are bounded
by the number of permitted word draws. -/
theorem Sample.exec_base {x : Goldilocks} (stable : Sample.WordStable Inv)
    (word : Sample.WordStep prog pubIo memSize tape Inv)
    (lo : 10 ≤ sp) (hi : sp+8 < 42) (retOrd : ret < Goldilocks.order)
    (code : CodeAt prog 24533 Sample.sampleBase)
    (cap : c.squeezeCtr.toNat+n < Goldilocks.order)
    (sample : c.sampleBaseAux n = (next,some x)) :
    ExecLeadsP prog pubIo memSize tape 24533 ret
      (fun s => s.r3 = Goldilocks.ofNat ret ∧ s.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        Inv s.mem c ∧ 8*((s.mem Ram.B2_NEXT_H).c0.toNat+52*n)+8 < Goldilocks.order)
      (fun s u => u.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        u.mem Ram.RET0 = GoldilocksExt5.embed x ∧ Inv u.mem next ∧
        next.squeezeCtr.toNat ≤ c.squeezeCtr.toNat+n ∧
        (u.mem Ram.B2_NEXT_H).c0.toNat ≤ (s.mem Ram.B2_NEXT_H).c0.toNat+52*n ∧
        MemAgreeOn (Sample.frame sp) s.mem u.mem) := by
  intro f s hp input run
  obtain ⟨g,u,hg,hu,pu,⟨⟨su,val⟩,post⟩,ru⟩ :=
    Sample.exec_base_bounded (Inv := Inv) stable word lo hi retOrd code cap sample f s hp input run
  exact ⟨g,u,hg,hu,pu,⟨su,val,post⟩,ru⟩

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.Sample.exec_word_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Sample.exec_word_prefix

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.Sample.exec_takeWord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Sample.exec_takeWord

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.Sample.exec_base_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Sample.exec_base_bounded

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.Sample.exec_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Sample.exec_base

end Cryptix.CertiWHIR.Exec.Hop3Rom

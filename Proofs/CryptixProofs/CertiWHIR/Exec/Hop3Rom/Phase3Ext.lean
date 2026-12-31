import CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3Base
import CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3ReadState

/-! # Hop 3 extension-field sampling

The production extension routine calls the base sampler five times. It
saves the five results, then packs them in reverse order so the first
draw is the constant coefficient. A successful bounded draw supplies
the five successful base draws. Exhaustion is kept separate.
-/

set_option autoImplicit false
set_option maxRecDepth 8192

namespace Cryptix.CertiWHIR.Exec.Hop3Rom

open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Blake2b Cryptix.CertiFRI.P3.V7
open Cryptix.CertiWHIR.Blake2b512Air Cryptix.CertiWHIR.Hop4Air Cryptix.CertiWHIR.Hop3Air
open Cryptix.CertiWHIR.Exec.Ext5AirSound Cryptix.CertiWHIR.Exec.Hop4AirSound
open private Sample.exec_read Sample.storeLimb Sample.packLimb
  from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3Sample
open private ReadState.get_zero ReadState.put_zero
  from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3ReadState

variable {prog : Array VmInstr} {pubIo : PubIoMap} {memSize : Nat} {tape : VmTape}
  {pc sp ret n k : Nat} {c next : V7Challenger} {x : GoldilocksExt5}
  {Inv : (Nat → GoldilocksExt5) → V7Challenger → Prop}

/-- Sampling overwrites the five saved-limb slots. All older return
addresses, the constant at address 42 and all application cells survive. -/
def Sample.extFrame (sp a : Nat) : Prop :=
  (Ram.CALL_STACK_BASE ≤ a ∧ (a < sp ∨ a = 42)) ∨ StdRam.APP_BASE ≤ a

namespace ExtCall

private abbrev Mem := Nat → GoldilocksExt5
private abbrev cell (n : Nat) := GoldilocksExt5.embed (Goldilocks.ofNat n)
private abbrev handle (m : Mem) := (m Ram.B2_NEXT_H).c0.toNat
private abbrev stack (m : Mem) (sp : Nat) := m Ram.SP = cell sp

private def limb (k : Nat) := [insJal 24633] ++ Sample.storeLimb k

private def collect : Nat → Nat → List VmInstr
  | _, 0 => []
  | k, j+1 => limb k ++ collect (k+1) j

private def pack := [insLoadMem (Ram.STD_S0+4),insStoreMem Ram.RET0] ++
  (Sample.packLimb 3 ++ (Sample.packLimb 2 ++ (Sample.packLimb 1 ++ Sample.packLimb 0)))

private theorem ext_eq : Sample.sampleExt = emitPushRa ++
    (collect 0 5 ++ (pack ++ emitPopRaAndRet)) := by rfl

private def draws (n : Nat) (c : V7Challenger) : List Goldilocks → V7Challenger → Prop
  | [], out => c = out
  | a::as, out => ∃ c', c.sampleBaseAux n = (c',some a) ∧ draws n c' as out

private def limbs (x : GoldilocksExt5) := [x.c0,x.c1,x.c2,x.c3,x.c4]

private theorem decompose (sample : c.sampleExt5Aux n = (next,some x)) :
    draws n c (limbs x) next := by
  unfold V7Challenger.sampleExt5Aux at sample
  cases h0 : c.sampleBaseAux n with
  | mk c1 a =>
    cases h1 : c1.sampleBaseAux n with
    | mk c2 b =>
      cases h2 : c2.sampleBaseAux n with
      | mk c3 e =>
        cases h3 : c3.sampleBaseAux n with
        | mk c4 g =>
          cases h4 : c4.sampleBaseAux n with
          | mk c5 i =>
            simp only [h0,h1,h2,h3,h4] at sample
            split at sample
            · obtain ⟨rfl,eq⟩ := Prod.mk.inj sample
              obtain rfl := Option.some.inj eq
              exact ⟨_,h0,_,h1,_,h2,_,h3,_,h4,rfl⟩
            · simp at sample

private def prepend (v : Goldilocks) (y : GoldilocksExt5) : GoldilocksExt5 :=
  ⟨v,y.c0,y.c1,y.c2,y.c3⟩

private theorem start_pack (code : CodeAt prog pc
    [insLoadMem (Ram.STD_S0+4),insStoreMem Ram.RET0]) :
    ExecLeadsP prog pubIo memSize tape pc (pc+2)
      (fun s => s.r1 = Goldilocks.ofNat 0)
      (fun s u => u.r1 = Goldilocks.ofNat 0 ∧
        u.mem = memWrite s.mem Ram.RET0 (s.mem (Ram.STD_S0+4))) := by
  intro f s hp zero run
  obtain ⟨g,u,hg,hu,pu,⟨mu,zu,eu,_⟩,ru⟩ :=
    ReadState.get_zero (by decide) (codeAt_head code) f s hp zero run
  obtain ⟨j,v,hj,hv,pv,⟨mv,zv⟩,rv⟩ :=
    ReadState.put_zero (a := Ram.RET0) (by decide) (code 1 (by decide)) g u pu zu ru
  exact ⟨j,v,hj.trans hg,hu.trans hv,pv,⟨zv,by rw [mv,mu,eu]⟩,rv⟩

private theorem pack_one (small : k < 4) (code : CodeAt prog pc (Sample.packLimb k)) :
    ExecLeadsP prog pubIo memSize tape pc (pc+6)
      (fun s => s.r1 = Goldilocks.ofNat 0 ∧ (s.mem Ram.RET0).c4 = Goldilocks.zero)
      (fun s u => u.r1 = Goldilocks.ofNat 0 ∧ u.mem = memWrite s.mem Ram.RET0
        (prepend (s.mem (Ram.STD_S0+k)).c0 (s.mem Ram.RET0))) := by
  unfold Sample.packLimb at code
  intro f s hp ⟨zero,room⟩ run
  obtain ⟨f1,s1,hf1,hs1,p1,⟨m1,z1,_,a1,_⟩,r1⟩ :=
    ReadState.get_zero (by unfold Ram.STD_S0 Goldilocks.order; omega)
      (codeAt_head code) f s hp zero run
  obtain ⟨f2,s2,hf2,hs2,p2,e2,r2⟩ :=
    exec_movFromR0 2 (by decide) (code 1 (by simp)) f1 s1 p1 trivial r1
  obtain ⟨f3,s3,hf3,hs3,p3,⟨m3,z3,v3,_,a3⟩,r3⟩ :=
    ReadState.get_zero (a := Ram.RET0) (by decide) (code 2 (by simp)) f2 s2 p2
      (by rw [e2]; exact z1) r2
  obtain ⟨f4,s4,hf4,hs4,p4,e4,r4⟩ :=
    exec_movToR0 2 (by decide) (code 3 (by simp)) f3 s3 p3 trivial r3
  have m2 : s2.mem = s.mem := by rw [e2]; exact m1
  rw [m2] at v3 m3
  obtain ⟨f5,s5,hf5,hs5,p5,e5,r5⟩ :=
    exec_ext5MulXAddR0 (code 4 (by simp)) f4 s4 p4
      (by rw [e4,v3]; exact room) r4
  obtain ⟨g,u,hg,hu,pu,⟨mu,zu⟩,ru⟩ :=
    ReadState.put_zero (a := Ram.RET0) (by decide) (code 5 (by simp)) f5 s5 p5
      (by rw [e5,e4]; exact z3) r5
  refine ⟨g,u,by omega,by omega,pu,⟨zu,?_⟩,ru⟩
  simp only [mu,e5,e4,VmState.getReg,m3,v3,a3,e2,VmState.setReg,a1,prepend]

private theorem overwrite (m : Mem) (x y : GoldilocksExt5) :
    memWrite (memWrite m Ram.RET0 x) Ram.RET0 y = memWrite m Ram.RET0 y := by
  funext a
  by_cases eq : a = Ram.RET0
  · rw [eq,memWrite_same,memWrite_same]
  · rw [memWrite_ne eq,memWrite_ne eq,memWrite_ne eq]

private theorem pack_next {m : Mem} {v : Goldilocks} {y : GoldilocksExt5}
    (small : k < 4) (code : CodeAt prog pc (Sample.packLimb k))
    (read : m (Ram.STD_S0+k) = GoldilocksExt5.embed v)
    (room : y.c4 = Goldilocks.zero) :
    ExecLeadsP prog pubIo memSize tape pc (pc+6)
      (fun s => s.r1 = Goldilocks.ofNat 0 ∧ s.mem = memWrite m Ram.RET0 y)
      (fun _ u => u.r1 = Goldilocks.ofNat 0 ∧ u.mem = memWrite m Ram.RET0 (prepend v y)) := by
  intro f s hp ⟨zero,mem⟩ run
  obtain ⟨g,u,hg,hu,pu,⟨zu,mu⟩,ru⟩ := pack_one small code f s hp
    ⟨zero,by rw [mem,memWrite_same,room]⟩ run
  rw [mem,memWrite_ne (by unfold Ram.STD_S0 Ram.RET0; omega),memWrite_same,read,overwrite] at mu
  exact ⟨g,u,hg,hu,pu,⟨zu,mu⟩,ru⟩

private theorem exec_pack (code : CodeAt prog pc pack) :
    ExecLeadsP prog pubIo memSize tape pc (pc+26)
      (fun s => s.r1 = Goldilocks.ofNat 0 ∧ ∀ i (h : i < (limbs x).length),
        s.mem (Ram.STD_S0+i) = GoldilocksExt5.embed ((limbs x)[i]'h))
      (fun s u => u.mem = memWrite s.mem Ram.RET0 x) := by
  obtain ⟨first,c1⟩ := codeAt_split code (n := 2) rfl
  obtain ⟨b3,c2⟩ := codeAt_split c1 (n := 6) rfl
  obtain ⟨b2,c3⟩ := codeAt_split c2 (n := 6) rfl
  obtain ⟨b1,b0⟩ := codeAt_split c3 (n := 6) rfl
  intro f s hp ⟨zero,saved⟩ run
  obtain ⟨g,u,hg,hu,pu,⟨zu,mu⟩,ru⟩ := start_pack first f s hp zero run
  have cells (i : Nat) (hi : i < 5) := saved i hi
  rw [cells 4 (by decide)] at mu
  obtain ⟨j,v,hj,hv,pv,postV,rv⟩ :=
    pack_next (y := GoldilocksExt5.embed x.c4) (by decide) b3 (cells 3 (by decide)) rfl
      g u pu ⟨zu,mu⟩ ru
  obtain ⟨l,w,hl,hw,pw,postW,rw'⟩ :=
    pack_next (y := prepend x.c3 (GoldilocksExt5.embed x.c4)) (by decide) b2 (cells 2 (by decide))
      rfl j v pv postV rv
  obtain ⟨r,z,hr,hz,pz,postZ,rz⟩ :=
    pack_next (y := prepend x.c2 (prepend x.c3 (GoldilocksExt5.embed x.c4)))
      (by decide) b1 (cells 1 (by decide)) rfl l w pw postW rw'
  obtain ⟨t,q,ht,hq,pq,⟨_,mq⟩,rq⟩ :=
    pack_next (y := prepend x.c1 (prepend x.c2 (prepend x.c3 (GoldilocksExt5.embed x.c4))))
      (by decide) b0 (cells 0 (by decide)) rfl r z pz postZ rz
  exact ⟨t,q,by omega,by omega,pq,mq,rq⟩

end ExtCall

namespace ExtCall

private theorem exec_limb {a : Goldilocks}
    (stable : Sample.WordStable Inv) (word : Sample.WordStep prog pubIo memSize tape Inv)
    (lo : 10 ≤ sp) (hi : sp+8 < 42) (ord : pc+1 < Goldilocks.order) (idx : k < 5)
    (base : CodeAt prog 24633 Sample.sampleBase) (code : CodeAt prog pc (limb k))
    (cap : c.squeezeCtr.toNat+n < Goldilocks.order)
    (sample : c.sampleBaseAux n = (next,some a)) :
    ExecLeadsP prog pubIo memSize tape pc (pc+5)
      (fun s => stack s.mem sp ∧ Inv s.mem c ∧ 8*(handle s.mem+52*n)+8 < Goldilocks.order)
      (fun s u => stack u.mem sp ∧ Inv u.mem next ∧ next.squeezeCtr.toNat ≤ c.squeezeCtr.toNat+n ∧
        handle u.mem ≤ handle s.mem+52*n ∧ u.r1 = Goldilocks.ofNat 0 ∧
        u.mem (Ram.STD_S0+k) = GoldilocksExt5.embed a ∧
        MemAgreeOn (fun b => Sample.frame sp b ∧ b ≠ Ram.STD_S0+k) s.mem u.mem) := by
  obtain ⟨jal,tail⟩ := codeAt_split code (n := 1) rfl
  obtain ⟨rd,store⟩ := codeAt_split tail (n := 3) rfl
  intro f s hp ⟨ss,state,budget⟩ run
  obtain ⟨g,u,hg,hu,pu,eu,ru⟩ :=
    exec_jal (target := 24633) (by decide) (codeAt_head jal) f s hp trivial run
  have mu : u.mem = s.mem := by rw [eu]
  obtain ⟨j,v,hj,hv,pv,⟨sv,val,live,count,cost,kept⟩,rv⟩ :=
    Sample.exec_base (Inv := Inv) stable word lo hi ord base cap sample g u pu
      (by dsimp only; rw [mu]; exact ⟨by rw [eu],ss,state,budget⟩) ru
  rw [mu] at cost kept
  obtain ⟨l,w,hl,hw,pw,⟨mw,_,zero,ew,_⟩,rw'⟩ :=
    Sample.exec_read (by decide) rd j v pv trivial rv
  obtain ⟨t,z,ht,hz,pz,⟨mz,zz⟩,rz⟩ :=
    ReadState.put_zero (by unfold Ram.STD_S0 Goldilocks.order; omega)
      (codeAt_head store) l w pw zero rw'
  rw [mw,ew,val] at mz
  refine ⟨t,z,by omega,by omega,pz,⟨?_,stable live ?_,count,?_,zz,by rw [mz,memWrite_same],?_⟩,rz⟩
  · unfold stack; rw [mz,memWrite_ne (by unfold Ram.SP Ram.STD_S0; omega),sv]
  · intro b hb
    rw [mz,memWrite_ne (by unfold Ram.STD_S0; omega)]
  · unfold handle; rw [mz,memWrite_ne (by unfold Ram.B2_NEXT_H Ram.STD_S0; omega)]; exact cost
  · intro b hb
    rw [mz,memWrite_ne hb.2,kept _ hb.1]

private def outside (sp k count a : Nat) :=
  Sample.frame sp a ∧ ¬ (Ram.STD_S0+k ≤ a ∧ a < Ram.STD_S0+k+count)

private theorem exec_collect {xs : List Goldilocks}
    (stable : Sample.WordStable Inv) (word : Sample.WordStep prog pubIo memSize tape Inv)
    (lo : 10 ≤ sp) (hi : sp+8 < 42) (ord : pc+5*xs.length < Goldilocks.order)
    (idx : k+xs.length ≤ 5) (base : CodeAt prog 24633 Sample.sampleBase)
    (code : CodeAt prog pc (collect k xs.length))
    (cap : c.squeezeCtr.toNat+n*xs.length < Goldilocks.order)
    (sample : draws n c xs next) :
    ExecLeadsS prog pubIo memSize tape pc (pc+5*xs.length)
      (fun s => stack s.mem sp ∧ Inv s.mem c ∧ 8*(handle s.mem+52*(n*xs.length))+8 < Goldilocks.order)
      (fun s u => stack u.mem sp ∧ Inv u.mem next ∧
        next.squeezeCtr.toNat ≤ c.squeezeCtr.toNat+n*xs.length ∧
        handle u.mem ≤ handle s.mem+52*(n*xs.length) ∧
        (u.r1 = if xs.length = 0 then s.r1 else Goldilocks.ofNat 0) ∧
        (∀ i (h : i < xs.length), u.mem (Ram.STD_S0+k+i) = GoldilocksExt5.embed (xs[i]'h)) ∧
        MemAgreeOn (outside sp k xs.length) s.mem u.mem) := by
  induction xs generalizing k pc c with
  | nil =>
    change c = next at sample
    subst next
    intro f s hp ⟨ss,state,_⟩ run
    exact ⟨f,s,le_rfl,le_rfl,hp,⟨ss,state,le_rfl,le_rfl,rfl,
      fun _ h => by simp at h,memAgreeOn_refl⟩,run⟩
  | cons a xs ih =>
    simp only [List.length_cons,Nat.mul_succ] at idx ord cap code ⊢
    obtain ⟨after,one,more⟩ := sample
    obtain ⟨start,rest⟩ := codeAt_split code (n := 5) rfl
    intro f s hp ⟨ss,state,budget⟩ run
    obtain ⟨g,u,hg,hu,pu,⟨su,live,count,cost,zero,saved,app⟩,ru⟩ :=
      exec_limb (Inv := Inv) stable word lo hi (by omega) (by omega) base start (by omega) one
        f s hp ⟨ss,state,by omega⟩ run
    obtain ⟨j,v,hj,hv,pv,⟨sv,live',count',spent,zero',saved',app'⟩,rv⟩ :=
      ih (k := k+1) (pc := pc+5) (c := after) (by omega) (by omega)
        rest (by omega) more g u pu ⟨su,live,by omega⟩ ru
    refine ⟨j,v,by omega,by omega,by omega,⟨sv,live',by omega,by omega,?_,?_,?_⟩,rv⟩
    · rw [zero',zero,ite_eq_right (show xs.length+1 ≠ 0 by omega)]
      split <;> rfl
    · intro i h
      cases i with
      | zero =>
        have prev : outside sp (k+1) xs.length (Ram.STD_S0+k) := by
          unfold outside Sample.frame
          exact ⟨.inr (.inl ⟨by omega,by omega⟩),by omega⟩
        rw [Nat.add_zero,app' _ prev,saved]
        rfl
      | succ i =>
        rw [show Ram.STD_S0+k+(i+1) = Ram.STD_S0+(k+1)+i by omega]
        exact saved' i (by omega)
    · intro b hb
      unfold outside at hb
      rw [app' _ ⟨hb.1,by omega⟩,app _ ⟨hb.1,by omega⟩]

end ExtCall

namespace ExtCall

private theorem save (stable : Sample.WordStable Inv)
    (lo : 10 ≤ sp) (hi : sp+9 < 42) (code : CodeAt prog 24678 emitPushRa) :
    ExecLeadsP prog pubIo memSize tape 24678 24692
      (fun s => s.r3 = Goldilocks.ofNat ret ∧ stack s.mem sp ∧ Inv s.mem c)
      (fun s u => stack u.mem (sp+1) ∧ u.mem sp = cell ret ∧ Inv u.mem c ∧ handle u.mem = handle s.mem ∧
        MemAgreeOn (Sample.extFrame sp) s.mem u.mem) := by
  intro f s hp ⟨ra,ss,state⟩ run
  obtain ⟨g,u,hg,hu,pu,mu,ru⟩ := exec_emitPushRa_at (sp := sp) (retPc := ret) lo
    (by unfold Ram.CALL_STACK_BASE; omega) code f s hp ⟨ra,ss⟩ run
  refine ⟨g,u,hg,hu,pu,⟨?_,by rw [mu,memWrite_same],stable state ?_,?_,?_⟩,ru⟩
  · unfold stack
    rw [mu,memWrite_ne (by unfold Ram.SP; omega),memWrite_same]
  · intro a ha
    rw [mu,memWrite_ne (by omega),memWrite_ne (by unfold Ram.SP; omega)]
  · unfold handle
    rw [mu,memWrite_ne (by unfold Ram.B2_NEXT_H; omega),memWrite_ne (by decide)]
  · intro a ha
    unfold Sample.extFrame Ram.CALL_STACK_BASE StdRam.APP_BASE at ha
    rw [mu,memWrite_ne (by omega),memWrite_ne (by unfold Ram.SP; omega)]

private theorem finish (stable : Sample.WordStable Inv)
    (lo : 10 ≤ sp) (hi : sp+9 < 42) (retOrd : ret < Goldilocks.order)
    (body : CodeAt prog 24717 pack) (pop : CodeAt prog 24743 emitPopRaAndRet) :
    ExecLeadsP prog pubIo memSize tape 24717 ret
      (fun s => stack s.mem (sp+1) ∧ s.mem sp = cell ret ∧ Inv s.mem next ∧
        s.r1 = Goldilocks.ofNat 0 ∧ ∀ i (h : i < (limbs x).length),
        s.mem (Ram.STD_S0+i) = GoldilocksExt5.embed ((limbs x)[i]'h))
      (fun s u => stack u.mem sp ∧ u.mem Ram.RET0 = x ∧ Inv u.mem next ∧
        handle u.mem = handle s.mem ∧ MemAgreeOn (Sample.extFrame sp) s.mem u.mem) := by
  intro f s hp ⟨ss,slot,state,ready⟩ run
  obtain ⟨g,u,hg,hu,pu,mu,ru⟩ := exec_pack (x := x) body f s hp ready run
  obtain ⟨j,v,hj,hv,pv,mv,rv⟩ := exec_emitPopRaAndRet_at (sp := sp) lo
    (by unfold Ram.CALL_STACK_BASE; omega) retOrd pop g u pu
    ⟨by rw [mu,memWrite_ne (by decide)]; exact ss,
      by rw [mu,memWrite_ne (by unfold Ram.RET0; omega),slot]; rfl⟩ ru
  rw [mu] at mv
  refine ⟨j,v,hj.trans hg,hu.trans hv,pv,
    ⟨?_,by rw [mv,memWrite_ne (by decide),memWrite_same],stable state ?_,?_,?_⟩,rv⟩
  · unfold stack; rw [mv,memWrite_same]
  · intro a ha
    rw [mv,memWrite_ne (by unfold Ram.SP; omega),memWrite_ne (by unfold Ram.RET0; omega)]
  · unfold handle; rw [mv,memWrite_ne (by decide),memWrite_ne (by decide)]
  · intro a ha
    unfold Sample.extFrame Ram.CALL_STACK_BASE StdRam.APP_BASE at ha
    rw [mv,memWrite_ne (by unfold Ram.SP; omega),memWrite_ne (by unfold Ram.RET0; omega)]

private theorem protected_cell (hi : sp+9 < 42) {a : Nat}
    (ha : Sample.extFrame sp a ∨ a = sp ∧ 10 ≤ sp) : outside (sp+1) 0 5 a := by
  unfold Sample.extFrame StdRam.APP_BASE Ram.CALL_STACK_BASE at ha
  unfold outside Sample.frame Ram.CALL_STACK_BASE Ram.STD_S0 StdRam.APP_BASE
  omega

end ExtCall

open ExtCall

/-- A successful bounded extension sample returns exactly the five
coefficients packed by the VM. The word-call specification is explicit. -/
theorem Sample.exec_ext (stable : Sample.WordStable Inv)
    (word : Sample.WordStep prog pubIo memSize tape Inv)
    (lo : 10 ≤ sp) (hi : sp+9 < 42) (retOrd : ret < Goldilocks.order)
    (base : CodeAt prog 24633 Sample.sampleBase) (code : CodeAt prog 24678 Sample.sampleExt)
    (cap : c.squeezeCtr.toNat+5*n < Goldilocks.order)
    (sample : c.sampleExt5Aux n = (next,some x)) :
    ExecLeadsP prog pubIo memSize tape 24678 ret
      (fun s => s.r3 = Goldilocks.ofNat ret ∧ s.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        Inv s.mem c ∧ 8*((s.mem Ram.B2_NEXT_H).c0.toNat+260*n)+8 < Goldilocks.order)
      (fun s u => u.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        u.mem Ram.RET0 = x ∧ Inv u.mem next ∧ next.squeezeCtr.toNat ≤ c.squeezeCtr.toNat+5*n ∧
        (u.mem Ram.B2_NEXT_H).c0.toNat ≤ (s.mem Ram.B2_NEXT_H).c0.toNat+260*n ∧
        MemAgreeOn (Sample.extFrame sp) s.mem u.mem) := by
  rw [ext_eq] at code
  obtain ⟨push,c1⟩ := codeAt_split code (n := 14) rfl
  obtain ⟨gather,tail⟩ := codeAt_split c1 (n := 25) rfl
  obtain ⟨body,pop⟩ := codeAt_split tail (n := 26) rfl
  intro f s hp ⟨ra,ss,state,budget⟩ run
  obtain ⟨g,u,hg,hu,pu,⟨su,slot,live,init,app⟩,ru⟩ :=
    save (Inv := Inv) (c := c) (ret := ret) stable lo hi push f s hp ⟨ra,ss,state⟩ run
  have len : (limbs x).length = 5 := rfl
  obtain ⟨j,v,hj,hv,pv,⟨sv,live',count,cost,zero,saved,kept⟩,rv⟩ :=
    exec_collect (Inv := Inv) (sp := sp+1) (k := 0) (xs := limbs x)
      stable word (by omega) hi (by rw [len]; decide) (by rw [len]) base gather
      (by rw [len]; omega) (decompose sample) g u pu
      ⟨su,live,by rw [init,len]; unfold handle; omega⟩ ru
  rw [len] at zero count cost kept
  have slot' := (kept sp (protected_cell hi (.inr ⟨rfl,lo⟩))).trans slot
  obtain ⟨l,z,hl,hz,pz,⟨sz,result,final,last,fr⟩,rz⟩ :=
    finish (Inv := Inv) (next := next) (x := x) stable lo hi retOrd body pop j v pv
      ⟨sv,slot',live',zero,saved⟩ rv
  refine ⟨l,z,by omega,by omega,pz,⟨sz,result,final,by omega,?_,?_⟩,rz⟩
  · unfold handle at init cost last
    omega
  · intro a ha
    rw [fr _ ha,kept _ (protected_cell hi (.inl ha)),app _ ha]

variable {sys : System Goldilocks Digest64} {pre : BatchPreamble Goldilocks Digest64}
  {d : Digest64}

/-- The caller stores just the returned extension in the challenge slot. -/
def Sample.firstFrame (sp a : Nat) := Sample.extFrame sp a ∧ a ≠ Hop3ProdRam.z0

/-- The installed challenger returns the packed extension and marks the
state valid exactly when its bounded first draw succeeds. -/
theorem Sample.first_ext_eq
    (sample : (Sample.beforeSample sys pre d).inner.sampleExt5Aux 64 = (next,some x)) :
    v7BatchChallenger.sampleExt (Sample.beforeSample sys pre d) = (x,⟨next,true⟩) := by
  have ok : (Sample.beforeSample sys pre d).ok = true := (Messages.before_sample sys pre d).1
  simp only [v7BatchChallenger,ok,Bool.not_true,Bool.false_eq_true,↓reduceIte,sample]

/-- Execute the first draw and its application store. The round starts
with counter zero and can use at most 320 raw-word calls. -/
theorem ProductionRom.exec_first_ext (stable : Sample.WordStable Inv)
    (word : Sample.WordStep prog pubIo memSize tape Inv)
    (ok : ProductionRom.checkSample prog = true) (lo : 10 ≤ sp) (hi : sp+9 < 42)
    (sample : (Sample.beforeSample sys pre d).inner.sampleExt5Aux 64 = (next,some x)) :
    ExecLeadsP prog pubIo memSize tape 7263 7270
      (fun s => s.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        Inv s.mem (Sample.beforeSample sys pre d).inner ∧
        8*((s.mem Ram.B2_NEXT_H).c0.toNat+16640)+8 < Goldilocks.order)
      (fun s u => u.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        u.mem Hop3ProdRam.z0 = x ∧ Inv u.mem next ∧ next.squeezeCtr.toNat ≤ 320 ∧
        (u.mem Ram.B2_NEXT_H).c0.toNat ≤ (s.mem Ram.B2_NEXT_H).c0.toNat+16640 ∧
        MemAgreeOn (Sample.firstFrame sp) s.mem u.mem) := by
  simp only [ProductionRom.checkSample,Bool.and_eq_true,ProductionRom.checkAt_iff] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨_,caller⟩,_⟩,_⟩,_⟩,_⟩,base⟩,ext⟩ := ok
  have start : (Sample.beforeSample sys pre d).inner.squeezeCtr = 0 :=
    (Messages.before_sample sys pre d).2.2.2.1
  obtain ⟨jal,tail⟩ := codeAt_split caller (n := 1) rfl
  obtain ⟨read,put⟩ := codeAt_split tail (n := 3) rfl
  intro f s hp ⟨ss,state,budget⟩ run
  obtain ⟨g,u,hg,hu,pu,eu,ru⟩ :=
    exec_jal (target := 24678) (by decide) (codeAt_head jal) f s hp trivial run
  have mu : u.mem = s.mem := by rw [eu]
  obtain ⟨j,v,hj,hv,pv,⟨sv,val,live,count,cost,kept⟩,rv⟩ :=
    Sample.exec_ext (Inv := Inv) (ret := 7264) stable word lo hi (by decide) base ext
      (by rw [start]; decide) sample g u pu
      (by dsimp only; rw [mu]; exact ⟨by rw [eu],ss,state,budget⟩) ru
  rw [mu] at cost kept
  rw [start] at count
  obtain ⟨k,w,hk,hw,pw,ew,rw'⟩ := exec_emitLoadAbs (by decide) read j v pv trivial rv
  obtain ⟨l,z,hl,hz,pz,ez,rz⟩ := exec_emitStoreAbs (by decide) put k w pw trivial rw'
  have mz : z.mem = memWrite v.mem Hop3ProdRam.z0 x := by rw [ez,ew,val]
  refine ⟨l,z,by omega,by omega,pz,⟨?_,by rw [mz,memWrite_same],stable live ?_,count,?_,?_⟩,rz⟩
  · rw [mz,memWrite_ne (by decide),sv]
  · intro a ha
    rw [mz,memWrite_ne (by unfold Hop3ProdRam.z0; omega)]
  · rw [mz,memWrite_ne (by decide)]
    exact cost
  · intro a ha
    rw [mz,memWrite_ne ha.2,kept _ ha.1]

private theorem sample_cases (s : V7BatchChState) (ok : s.ok = true) :
    (∃ next x, s.inner.sampleExt5Aux 64 = (next,some x) ∧
      v7BatchChallenger.sampleExt s = (x,⟨next,true⟩)) ∨
    (s.inner.sampleExt5Aux 64).2 = none ∧ (v7BatchChallenger.sampleExt s).2.ok = false := by
  cases h : s.inner.sampleExt5Aux 64 with
  | mk after value =>
    cases value with
    | some y => exact .inl ⟨after,y,rfl,by
      simp only [v7BatchChallenger,ok,Bool.not_true,Bool.false_eq_true,↓reduceIte,h]⟩
    | none =>
      exact .inr ⟨rfl,by
        simp only [v7BatchChallenger,ok,Bool.not_true,Bool.false_eq_true,↓reduceIte,h]⟩


/-- The installed first draw either succeeds within its prescribed bound
or sets the rejection flag. The latter case carries no assertion that
the VM has returned from its retry loop. -/
theorem Sample.first_ext_cases (sys : System Goldilocks Digest64)
    (pre : BatchPreamble Goldilocks Digest64) (d : Digest64) :
    let s := Sample.beforeSample sys pre d
    (∃ next x, s.inner.sampleExt5Aux 64 = (next,some x) ∧
      v7BatchChallenger.sampleExt s = (x,⟨next,true⟩)) ∨
    (s.inner.sampleExt5Aux 64).2 = none ∧ (v7BatchChallenger.sampleExt s).2.ok = false :=
  sample_cases _ (Messages.before_sample sys pre d).1

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.Sample.exec_ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Sample.exec_ext

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.Sample.first_ext_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Sample.first_ext_eq

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.exec_first_ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProductionRom.exec_first_ext

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.Sample.first_ext_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Sample.first_ext_cases

end Cryptix.CertiWHIR.Exec.Hop3Rom

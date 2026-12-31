import CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3Sample

/-! # Hop 3 canonical base-field sampling

After the sampled word returns to PC 24548, the two limb tests determine
whether the VM recombines the word or calls the word sampler again. The
VM retries even when the corresponding bounded sampler has no fuel left.
-/

set_option autoImplicit false
set_option maxRecDepth 8192

namespace Cryptix.CertiWHIR.Exec.Hop3Rom

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Blake2b
open Cryptix.CertiFRI.P3.V7 Cryptix.CertiWHIR.Blake2b512Air
open Cryptix.CertiWHIR.Hop4Air Cryptix.CertiWHIR.Hop3Air
open Cryptix.CertiWHIR.Exec.Ext5AirSound Cryptix.CertiWHIR.Exec.Hop4AirSound
open private Sample.exec_read Sample.retry Sample.canonical Sample.read Sample.pushCall
  from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3Sample

variable {prog : Array VmInstr} {pubIo : PubIoMap} {memSize : Nat} {tape : VmTape}
  {sp ret : Nat} {w : UInt64}

namespace Canonical

private abbrev cell (n : Nat) := GoldilocksExt5.embed (Goldilocks.ofNat n)

private theorem below (small : w.toNat < Goldilocks.order) :
    Goldilocks.ofCanonical? w = some (Goldilocks.ofNat w.toNat) := by
  have lt : w < 0xFFFFFFFF00000001 := UInt64.lt_iff_toNat_lt.mpr small
  unfold Goldilocks.ofCanonical?
  simp only [lt,↓reduceDIte,Option.some.injEq]
  apply Goldilocks.ext
  apply UInt64.toNat_inj.mp
  change w.toNat = (Goldilocks.ofNat w.toNat).toNat
  rw [gl_toNat_ofNat_of_lt small]

private theorem above (large : Goldilocks.order ≤ w.toNat) :
    Goldilocks.ofCanonical? w = none := by
  have ge : ¬ w < 0xFFFFFFFF00000001 := fun lt =>
    (Nat.not_lt.mpr large) (UInt64.lt_iff_toNat_lt.mp lt)
  unfold Goldilocks.ofCanonical?
  simp only [ge,↓reduceDIte]

private theorem canonical_value {x : Goldilocks} (ok : Goldilocks.ofCanonical? w = some x) :
    Goldilocks.ofNat w.toNat = x := by
  by_cases small : w.toNat < Goldilocks.order
  · exact Option.some.inj ((below small).symm.trans ok)
  · rw [above (Nat.le_of_not_gt small)] at ok
    contradiction

private theorem exec_guard (code : CodeAt prog 24548 Sample.retry) :
    ExecLeadsP prog pubIo memSize tape 24548
      (if (Goldilocks.ofCanonical? w).isSome then 24561 else 24547)
      (fun s => s.mem Ram.RET0 = u64AsWordCell w)
      (fun s u => u.mem = s.mem ∧ u.r1 = Goldilocks.ofNat 0 ∧
        u.r3 = Goldilocks.ofNat (w.toNat/2^32) ∧ u.e = u64AsWordCell w) := by
  unfold Sample.retry at code
  obtain ⟨load,tail⟩ := codeAt_split code (n := 3) rfl
  obtain ⟨test,skip⟩ := codeAt_split tail (n := 5) rfl
  intro f s hp word run
  obtain ⟨f1,s1,hf1,hs1,p1,⟨m1,_,z1,v1,_⟩,r1⟩ :=
    Sample.exec_read (by decide) load f s hp trivial run
  rw [word] at v1
  obtain ⟨f2,s2,hf2,hs2,p2,e2,r2⟩ :=
    exec_ext5GetLimb 1 (by decide) (codeAt_head test) f1 s1 p1 trivial r1
  obtain ⟨f3,s3,hf3,hs3,p3,e3,r3⟩ :=
    exec_movFromR0 3 (by decide) (test 1 (by decide)) f2 s2 p2 trivial r2
  obtain ⟨f4,s4,hf4,hs4,p4,e4,r4⟩ :=
    exec_moviNat 0xffffffff (test 2 (by decide)) f3 s3 p3 trivial r3
  have regs : s4.mem = s.mem ∧ s4.r1 = Goldilocks.ofNat 0 ∧
      s4.r3 = Goldilocks.ofNat (w.toNat/2^32) ∧ s4.e = u64AsWordCell w := by
    rw [e4,e3,e2,v1]
    exact ⟨m1,z1,rfl,rfl⟩
  have testHigh : s4.r0 = s4.getReg 3 ↔ w.toNat/2^32 = 0xffffffff := by
    change s4.r0 = s4.r3 ↔ _
    rw [regs.2.2.1,e4]
    change Goldilocks.ofNat 0xffffffff = Goldilocks.ofNat (w.toNat/2^32) ↔ _
    have bound : w.toNat < 2^64 := w.toBitVec.isLt
    exact ⟨fun eq => gl_ofNat_inj_of_lt (by unfold Goldilocks.order; omega) (by decide) eq.symm,
      fun eq => by rw [eq]⟩
  obtain ⟨f5,s5,hf5,hs5,r5,branch⟩ :=
    exec_bne_split (rs := 3) (target := 24561) (by decide) (by decide) (test 3 (by decide)) p4 r4
  have bound : w.toNat < 2^64 := w.toBitVec.isLt
  rcases branch with ⟨ne,e5⟩ | ⟨eq,e5⟩
  · have lim := mt testHigh.mpr ne
    have ok := below (w := w) (by unfold Goldilocks.order; omega)
    exact ⟨f5,s5,by omega,by omega,by rw [ok,e5]; rfl,by rw [e5]; exact regs,r5⟩
  · have high := testHigh.mp eq
    obtain ⟨f6,s6,hf6,hs6,p6,e6,r6⟩ :=
      exec_ext5GetLimb 0 (by decide) (test 4 (by decide)) f5 s5 (by rw [e5]) trivial r5
    have low : s6.r0 = Goldilocks.ofNat 0 ↔ w.toNat%2^32 = 0 := by
      rw [e6,e5]
      change ext5GetLimb s4.e 0 = _ ↔ _
      rw [regs.2.2.2]
      change Goldilocks.ofNat (w.toNat%2^32) = Goldilocks.ofNat 0 ↔ _
      exact ⟨gl_ofNat_inj_of_lt (by unfold Goldilocks.order; omega) (by decide),fun h => by rw [h]⟩
    obtain ⟨f7,s7,hf7,hs7,r7,jump⟩ := exec_emitBneImmSkip_split
      (val := 0) (target := 24547) (by decide) (by decide) skip p6 r6
    rcases jump with ⟨zero,e7⟩ | ⟨nz,e7⟩
    · have z := low.mp zero
      have ok := below (w := w) (by unfold Goldilocks.order; omega)
      exact ⟨f7,s7,by omega,by omega,by rw [ok,e7]; rfl,by rw [e7,e6,e5]; exact regs,r7⟩
    · have z := mt low.mpr nz
      have bad := above (w := w) (by unfold Goldilocks.order; omega)
      exact ⟨f7,s7,by omega,by omega,by rw [bad,e7]; rfl,by rw [e7,e6,e5]; exact regs,r7⟩

end Canonical

namespace Canonical

private theorem combine (code : CodeAt prog 24561 Sample.canonical) :
    ExecLeadsP prog pubIo memSize tape 24561 24568
      (fun s => s.r1 = Goldilocks.ofNat 0 ∧ s.r3 = Goldilocks.ofNat (w.toNat/2^32) ∧
        s.e = u64AsWordCell w)
      (fun s u => u.mem = memWrite s.mem Ram.RET0 (cell w.toNat)) := by
  unfold Sample.canonical at code
  intro f s hp ⟨zero,high,word⟩ run
  obtain ⟨f1,s1,hf1,hs1,p1,e1,r1⟩ :=
    exec_moviNat (2^32) (codeAt_head code) f s hp trivial run
  obtain ⟨f2,s2,hf2,hs2,p2,e2,r2⟩ :=
    exec_mulR 3 (by decide) (code 1 (by decide)) f1 s1 p1 trivial r1
  obtain ⟨f3,s3,hf3,hs3,p3,e3,r3⟩ :=
    exec_movFromR0 2 (by decide) (code 2 (by decide)) f2 s2 p2 trivial r2
  obtain ⟨f4,s4,hf4,hs4,p4,e4,r4⟩ :=
    exec_ext5GetLimb 0 (by decide) (code 3 (by decide)) f3 s3 p3 trivial r3
  obtain ⟨f5,s5,hf5,hs5,p5,e5,r5⟩ :=
    exec_addR 2 (by decide) (code 4 (by decide)) f4 s4 p4 trivial r4
  obtain ⟨f6,s6,hf6,hs6,p6,e6,r6⟩ :=
    exec_ext5FromR0 (code 5 (by decide)) f5 s5 p5 trivial r5
  obtain ⟨f7,s7,hf7,hs7,p7,⟨_,e7⟩,r7⟩ :=
    exec_storeMem (off := Ram.RET0) (code 6 (by decide)) f6 s6 p6 trivial r6
  have addr : (s6.r1.add (Goldilocks.ofNat Ram.RET0)).toNat = Ram.RET0 := by
    rw [e6,e5,e4,e3,e2,e1]
    change (s.r1.add (Goldilocks.ofNat Ram.RET0)).toNat = _
    rw [zero,gl_add_ofNat_eq,Nat.zero_add,gl_toNat_ofNat_of_lt (by decide)]
  have value : s6.e = cell w.toNat := by
    have low : ext5GetLimb s.e 0 = Goldilocks.ofNat (w.toNat%2^32) := by rw [word]; rfl
    simp only [e6,e5,e4,e3,e2,e1,VmState.getReg,VmState.setReg,low,high,cell,
      gl_mul_ofNat_eq,gl_add_ofNat_eq,Nat.mod_add_div]
  have same : s6.mem = s.mem := by rw [e6,e5,e4,e3,e2,e1]; rfl
  exact ⟨f7,s7,by omega,by omega,p7,by rw [e7,addr,same,value],r7⟩

end Canonical

/-- The production retry test is exactly canonical decoding. An accepted
word is reconstructed from both limbs and returned through the saved
stack slot. Rejection jumps to the next word call without changing RAM. -/
theorem Sample.exec_canonical (lo : 10 ≤ sp) (hi : sp+1 < 42)
    (retOrd : ret < Goldilocks.order) (code : CodeAt prog 24533 Sample.sampleBase) :
    ExecLeadsP prog pubIo memSize tape 24548
      (if (Goldilocks.ofCanonical? w).isSome then ret else 24547)
      (fun s => s.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat (sp+1)) ∧
        s.mem sp = GoldilocksExt5.embed (Goldilocks.ofNat ret) ∧ s.mem Ram.RET0 = u64AsWordCell w)
      (fun s u => match Goldilocks.ofCanonical? w with
        | none => u.mem = s.mem
        | some x => u.mem = memWrite (memWrite s.mem Ram.RET0 (GoldilocksExt5.embed x))
            Ram.SP (GoldilocksExt5.embed (Goldilocks.ofNat sp))) := by
  unfold Sample.sampleBase at code
  obtain ⟨_,tail⟩ := codeAt_split code (n := 15) rfl
  obtain ⟨tests,last⟩ := codeAt_split tail (n := 13) rfl
  obtain ⟨combine,pop⟩ := codeAt_split last (n := 7) rfl
  intro f s hp ⟨stack,slot,word⟩ run
  obtain ⟨g,u,hg,hu,pu,⟨mu,regs⟩,ru⟩ :=
    Canonical.exec_guard (w := w) tests f s hp word run
  cases h : Goldilocks.ofCanonical? w with
  | none =>
    rw [h] at pu
    exact ⟨g,u,hg,hu,pu,mu,ru⟩
  | some x =>
    rw [h] at pu
    obtain ⟨j,v,hj,hv,pv,mv,rv⟩ :=
      Canonical.combine (w := w) combine g u pu regs ru
    have result : v.mem = memWrite s.mem Ram.RET0 (GoldilocksExt5.embed x) := by
      rw [mv,mu,Canonical.cell,Canonical.canonical_value h]
    obtain ⟨k,z,hk,hz,pz,mz,rz⟩ :=
      exec_emitPopRaAndRet_at (sp := sp) lo hi retOrd pop j v pv
        ⟨by rw [result,memWrite_ne (by decide),stack],
         by rw [result,memWrite_ne (by unfold Ram.RET0; omega),slot]; rfl⟩ rv
    rw [result] at mz
    exact ⟨k,z,by omega,by omega,pz,mz,rz⟩

/-- The rejection branch of the ROM starts another sample even at the
last draw permitted by the bounded challenger. -/
theorem Sample.exec_retry_call (code : CodeAt prog 24533 Sample.sampleBase) :
    ExecLeadsP prog pubIo memSize tape 24547 24486 (fun _ => True)
      (fun s u => u.r3 = Goldilocks.ofNat 24548 ∧ u.mem = s.mem) := by
  have first := codeAt_append_left code
  have call := codeAt_head (codeAt_append_right first)
  intro f s hp _ run
  obtain ⟨g,u,hg,hu,pu,eu,ru⟩ := exec_jal (target := 24486) (by decide) call f s hp trivial run
  exact ⟨g,u,hg,hu,pu,by rw [eu]; exact ⟨rfl,rfl⟩,ru⟩

/-- One attempt after the word sampler returns. On success every positive
fuel bound agrees with the VM. On rejection the VM makes another call,
while a one-draw bound returns none at the next challenger state. -/
theorem Sample.exec_base_attempt {c next : V7Challenger}
    (lo : 10 ≤ sp) (hi : sp+1 < 42) (retOrd : ret < Goldilocks.order)
    (code : CodeAt prog 24533 Sample.sampleBase) (draw : c.sampleU64 = (next,w)) :
    ExecLeadsP prog pubIo memSize tape 24548
      (if (Goldilocks.ofCanonical? w).isSome then ret else 24486)
      (fun s => s.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat (sp+1)) ∧
        s.mem sp = GoldilocksExt5.embed (Goldilocks.ofNat ret) ∧ s.mem Ram.RET0 = u64AsWordCell w)
      (fun s u => match Goldilocks.ofCanonical? w with
        | none =>
          u.r3 = Goldilocks.ofNat 24548 ∧ u.mem = s.mem ∧
          c.sampleBaseAux 1 = (next,none) ∧
          ∀ n, c.sampleBaseAux (n+1) = next.sampleBaseAux n
        | some x =>
          u.mem = memWrite (memWrite s.mem Ram.RET0 (GoldilocksExt5.embed x))
            Ram.SP (GoldilocksExt5.embed (Goldilocks.ofNat sp)) ∧
          ∀ n, c.sampleBaseAux (n+1) = (next,some x)) := by
  intro f s hp input run
  obtain ⟨g,u,hg,hu,pu,post,ru⟩ :=
    Sample.exec_canonical (w := w) lo hi retOrd code f s hp input run
  cases h : Goldilocks.ofCanonical? w with
  | none =>
    rw [h] at pu post
    have retry (n : Nat) : c.sampleBaseAux (n+1) = next.sampleBaseAux n := by
      rw [V7Challenger.sampleBaseAux,draw]
      dsimp only
      rw [h]
    obtain ⟨j,v,hj,hv,pv,⟨ra,mv⟩,rv⟩ :=
      Sample.exec_retry_call code g u pu trivial ru
    exact ⟨j,v,hj.trans hg,hu.trans hv,pv,⟨ra,mv.trans post,retry 0,retry⟩,rv⟩
  | some x =>
    rw [h] at pu post
    refine ⟨g,u,hg,hu,pu,⟨post,?_⟩,ru⟩
    intro n
    rw [V7Challenger.sampleBaseAux,draw]
    dsimp only
    rw [h]

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.Sample.exec_canonical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Sample.exec_canonical

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.Sample.exec_retry_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Sample.exec_retry_call

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.Sample.exec_base_attempt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Sample.exec_base_attempt

end Cryptix.CertiWHIR.Exec.Hop3Rom

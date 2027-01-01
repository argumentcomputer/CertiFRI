import CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3NextRestartState

/-! # Finalizing a new round of the Hop 3 batch transcript

The observer has already streamed the new round word, the previous state
and the pending bytes. The dirty flush at PC 24411 finalizes that exact
stream, stores its digest handle and resets the output cursor. It keeps
the round written by the observer and preserves the caller's frame.
-/

set_option autoImplicit false
set_option maxRecDepth 8192

namespace Cryptix.CertiWHIR.Exec.Hop3Rom

open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Blake2b Cryptix.CertiFRI.P3.V7
open Cryptix.CertiWHIR.Blake2b512Air Cryptix.CertiWHIR.Hop4Air Cryptix.CertiWHIR.Hop3Air
open Cryptix.CertiWHIR.Exec.Ext5AirSound Cryptix.CertiWHIR.Exec.Hop4AirSound
open ProductionRom (b2 checkAt_iff)
open private Initialize.exec_copy Initialize.exec_set Initialize.exec_zero Initialize.exec_test
  from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3Init
open private Sample.pushed Sample.push_sp Sample.push_same Sample.push_preserved Sample.stream_safe
  Sample.finish from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3Sample

variable {prog : Array VmInstr} {pubIo : PubIoMap} {memSize : Nat} {tape : VmTape}
  {sp ret r : Nat} {seen : List UInt8} {c : V7Challenger}

namespace NextWord

private abbrev Mem := Nat → GoldilocksExt5
private abbrev cell (n : Nat) := GoldilocksExt5.embed (Goldilocks.ofNat n)
private abbrev stack (m : Mem) (sp : Nat) := m Ram.SP = cell sp
private abbrev handle (m : Mem) := (m Ram.B2_NEXT_H).c0.toNat

def absorbed (r : Nat) (c : V7Challenger) (seen : List UInt8) : Digest64 :=
  Blake2b.hashWithInit (blake2bDomainH0 14) ⟨(NextRestart.header r c ++ seen).toArray⟩

structure Flushed (tape : VmTape) (m : Nat → GoldilocksExt5) (r : Nat) (d : Digest64) : Prop where
  absorb : m Ram.CH_ABS_DOM = cell 14
  squeeze : m Ram.CH_SQZ_DOM = cell 15
  state : tape.b2Table (m Ram.CH_STATE_H).c0.toNat = d
  round : m Ram.CH_ROUND_ID = cell r
  ctr : m Ram.CH_SQZ_CTR = cell 0
  dirty : m Ram.CH_DIRTY = cell 0
  buffered : m Ram.CH_PEND_LEN = cell 0
  output : m Ram.CH_OUT_POS = cell 8

private theorem exec_finish (lo : 10 ≤ sp) (hi : sp+4 < 42)
    (sub : Hop3B2SubsCode prog b2) (code : CodeAt prog 24432 Sample.finish) :
    ExecLeadsP prog pubIo memSize tape 24432 24458
      (fun s => stack s.mem sp ∧ NextRestart.Collecting tape s.mem c r seen ∧
        8*handle s.mem+8 < Goldilocks.order)
      (fun s u => stack u.mem sp ∧ handle u.mem = handle s.mem+26 ∧
        Flushed tape u.mem r (absorbed r c seen) ∧ MemAgreeOn (Sample.frame sp) s.mem u.mem) := by
  unfold Sample.finish at code
  obtain ⟨cj,c1⟩ := codeAt_split code (n := 1) rfl
  obtain ⟨cc,c2⟩ := codeAt_split c1 (n := 8) rfl
  obtain ⟨cd,c3⟩ := codeAt_split c2 (n := 6) rfl
  obtain ⟨cs,co⟩ := codeAt_split c3 (n := 5) rfl
  intro fuel s hp ⟨ss,state,budget⟩ run
  obtain ⟨f,u,hf,hu,pu,eu,ru⟩ :=
    exec_jal (target := b2.finPc) (by decide) (codeAt_head cj) fuel s hp trivial run
  have mu : u.mem = s.mem := by rw [eu]
  obtain ⟨g,v,hg,hv,pv,⟨dig,sv,cost,kept⟩,rv⟩ :=
    exec_subB2Finalize (retPc := 24433) (domId := 14) (sp := sp)
      (bs := NextRestart.header r c ++ seen)
      (by decide) sub.finOrd sub.flushOrd sub.feed5Ord sub.feed8Ord sub.zeroOrd lo hi
      sub.cFeed5 sub.cFeed8 sub.cZero sub.cFlush sub.cFin
      f u pu (by dsimp only; rw [mu]; exact ⟨by rw [eu],ss,budget,state.stream⟩) ru
  rw [mu] at sv cost kept
  obtain ⟨j,w,hj,hw,pw,mw,rw'⟩ :=
    Initialize.exec_copy (by decide) (by decide) cc g v pv trivial rv
  obtain ⟨k,x,hk,hx,px,⟨mx,zero⟩,rx⟩ :=
    Initialize.exec_set (a := Ram.CH_DIRTY) (v := 0) (by decide) cd j w pw trivial rw'
  obtain ⟨l,y,hl,hy,py,⟨my,_⟩,ry⟩ :=
    Initialize.exec_zero (by decide) cs k x px zero rx
  obtain ⟨n,z,hn,hz,pz,⟨mz,_⟩,rz⟩ :=
    Initialize.exec_set (a := Ram.CH_OUT_POS) (v := 8) (by decide) co l y py trivial ry
  have same (a : Nat) (ha : a < 78 ∨ a = 79 ∨ 83 ≤ a ∨ Sample.frame sp a) : z.mem a = v.mem a := by
    unfold Sample.frame Ram.CALL_STACK_BASE Ram.STD_S0 StdRam.APP_BASE at ha
    rw [mz,my,mx,mw,memWrite_ne (by unfold Ram.CH_OUT_POS; omega),
        memWrite_ne (by unfold Ram.CH_SQZ_CTR; omega),memWrite_ne (by unfold Ram.CH_DIRTY; omega),
        memWrite_ne (by unfold Ram.CH_STATE_H; omega)]
  have ch (a : Nat) (ha : 76 ≤ a ∧ a ≤ 99) : v.mem a = s.mem a :=
    kept a (Sample.stream_safe (by omega) (.inr ha))
  refine ⟨n,z,by omega,by omega,pz,⟨?_,?_,?_,?_⟩,rz⟩
  · unfold stack
    rw [same _ (.inl (by decide)),sv]
    exact ss
  · unfold handle
    rw [same _ (.inl (by decide)),cost]
  · constructor
    · rw [same _ (.inl (by decide)),ch _ (by decide),state.absorb]
    · rw [same _ (.inl (by decide)),ch _ (by decide),state.squeeze]
    · rw [mz,my,mx,mw]
      exact dig
    · rw [same Ram.CH_ROUND_ID (.inr (.inl rfl)),ch _ (by decide),state.round]
    · rw [mz,my,memWrite_ne (by decide),memWrite_same]
    · rw [mz,my,mx,memWrite_ne (by decide),memWrite_ne (by decide),memWrite_same]
    · rw [same _ (.inr (.inr (.inl (by decide)))),ch _ (by decide),state.pending]
    · rw [mz,memWrite_same]
  · intro a ha
    rw [same _ (.inr (.inr (.inr ha))),kept _ (Sample.stream_safe (by omega) (.inl ha))]

/-- The dirty branch finalizes the exact streaming state. The old base
counter is charged once, and the saved extension limbs survive. -/
theorem exec_flush (lo : 10 ≤ sp) (hi : sp+5 < 42)
    (retOrd : ret < Goldilocks.order) (sub : Hop3B2SubsCode prog b2)
    (code : CodeAt prog 24411 Sample.flush) :
    ExecLeadsP prog pubIo memSize tape 24411 ret
      (fun s => s.r3 = Goldilocks.ofNat ret ∧ s.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        NextRestart.Collecting tape s.mem c r seen ∧
        8*(s.mem Ram.B2_NEXT_H).c0.toNat+8 < Goldilocks.order)
      (fun s u => u.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        (u.mem Ram.B2_NEXT_H).c0.toNat = (s.mem Ram.B2_NEXT_H).c0.toNat+26 ∧
        Flushed tape u.mem r (absorbed r c seen) ∧ MemAgreeOn (Sample.frame sp) s.mem u.mem) := by
  unfold Sample.flush at code
  obtain ⟨push,c1⟩ := codeAt_split code (n := 14) rfl
  obtain ⟨test,c2⟩ := codeAt_split c1 (n := 7) rfl
  obtain ⟨body,pop⟩ := codeAt_split c2 (n := 26) rfl
  intro fuel s hp ⟨ra,ss,state,budget⟩ run
  obtain ⟨f,u,hf,hu,pu,mu,ru⟩ :=
    exec_emitPushRa_at (sp := sp) (retPc := ret) lo (by unfold Ram.CALL_STACK_BASE; omega)
      push fuel s hp ⟨ra,ss⟩ run
  change u.mem = Sample.pushed s.mem sp ret at mu
  obtain ⟨g,v,hg,hv,pv,⟨mv,_⟩,rv⟩ :=
    Initialize.exec_test (a := Ram.CH_DIRTY) (n := 1) (v := 0) (dst := 24458)
      (by decide) (by decide) (by decide) (by decide) test f u pu
      (by dsimp only; rw [mu,Sample.push_preserved lo (by omega) (.inr (by decide)),state.dirty]) ru
  rw [mu] at mv
  obtain ⟨j,w,hj,hw,pw,⟨sw,cost,done,kept⟩,rw'⟩ :=
    exec_finish (sp := sp+1) (r := r) (c := c) (seen := seen) (by omega) hi sub body g v pv
      (by dsimp only; rw [mv]; exact ⟨Sample.push_sp lo,NextRestart.congr state
          (fun _ ha _ => Sample.push_preserved lo (by omega) (.inr (by omega))),by
            unfold handle
            rw [Sample.push_preserved lo (by omega) (.inl (by decide))]
            exact budget⟩) rv
  rw [mv] at kept cost
  have slot : Sample.frame (sp+1) sp := .inl ⟨lo,by omega⟩
  obtain ⟨k,x,hk,hx,px,mx,rx⟩ :=
    exec_emitPopRaAndRet_at lo (by unfold Ram.CALL_STACK_BASE; omega) retOrd pop j w pw
      ⟨sw,by rw [kept _ slot,Sample.pushed,memWrite_same]; rfl⟩ rw'
  refine ⟨k,x,by omega,by omega,px,⟨by rw [mx,memWrite_same],?_,?_,?_⟩,rx⟩
  · unfold handle at cost
    rw [Sample.push_preserved lo (by omega) (.inl (by decide))] at cost
    rw [mx,memWrite_ne (by decide)]
    exact cost
  · constructor
    all_goals rw [mx,memWrite_ne (by decide)]
    exact done.absorb
    exact done.squeeze
    exact done.state
    exact done.round
    exact done.ctr
    exact done.dirty
    exact done.buffered
    exact done.output
  · intro a ha
    have stable : Sample.frame (sp+1) a := by unfold Sample.frame at *; omega
    unfold Sample.frame Ram.CALL_STACK_BASE Ram.STD_S0 StdRam.APP_BASE at ha
    have neq : a ≠ Ram.SP := by unfold Ram.SP; omega
    rw [mx,memWrite_ne neq,kept _ stable,Sample.push_same (by omega) neq]

end NextWord

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.NextWord.exec_flush' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NextWord.exec_flush

end Cryptix.CertiWHIR.Exec.Hop3Rom

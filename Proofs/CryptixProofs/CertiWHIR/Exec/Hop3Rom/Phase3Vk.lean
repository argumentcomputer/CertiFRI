import CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3Observe
import CryptixProofs.CertiWHIR.Exec.WhirVerSchedule.AirPhase01

/-! # Hop 3 Phase 3 verifying-key digest and circuit count

At PC 6582 the absorb stream already contains the three protocol words.
The production digest observer saves its argument, enters the already-dirty
challenger, and streams the sixteen limbs from the verifying-key buffer.
The following call absorbs the circuit count as the first shape observation.
-/

set_option autoImplicit false
set_option maxRecDepth 8192

namespace Cryptix.CertiWHIR.Exec.Hop3Rom

open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Blake2b Cryptix.CertiFRI.P3.V7
open Cryptix.CertiWHIR.Blake2b512Air Cryptix.CertiWHIR.Hop4Air Cryptix.CertiWHIR.Hop3Air
open Cryptix.CertiWHIR.Exec.Ext5AirSound Cryptix.CertiWHIR.Exec.Hop4AirSound
open Cryptix.CertiWHIR.Exec.WhirVerSchedule (pushDigest64_empty_eq_toBytes)
open ProductionRom (b2 checkAt checkAt_iff)
open Observe (beginPc observePc observeVal beginStream)
open private Initialize.exec_set Initialize.exec_test Initialize.exec_copy
  from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3Init
open private kept kept_app call_addr dirty_test safe unchanged apply_value change_stream prefix_length pending_eq
  from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3Observe

variable {prog : Array VmInstr} {pubIo : PubIoMap} {memSize : Nat} {tape : VmTape}
  {pc sp : Nat} {fri : FriParams} {d : Digest64} {sys : System Goldilocks Digest64}
  {vkMeta : V7VkDigestMeta} {claimDig : Digest64}

namespace ObserveVk

def digestObserverPc : Nat := 24369

def main : List VmInstr :=
  emitB2PushValImm Hop3ProdRam.v7VkDig digestObserverPc ++
    emitB2PushValAddr Hop3ProdRam.nCirc observePc

def digestObserver : List VmInstr :=
  emitPushRa ++ ((emitLoadAbs Ram.ARG0 ++ emitStoreR0Abs Ram.CH_S0 ++ [insJal beginPc]) ++
    (emitB2PushValAddr Ram.CH_S0 b2.pushDigPc ++ emitPopRaAndRet))

end ObserveVk

/-- Check the caller's two additional observations and the complete
digest observer on the same pinned production ROM. -/
def ProductionRom.checkVk (prog : Array VmInstr) : Bool :=
  ProductionRom.checkObserve prog && checkAt prog 6582 ObserveVk.main &&
    checkAt prog ObserveVk.digestObserverPc ObserveVk.digestObserver

/-- Also check the two earlier code ranges that compute and authenticate
the verifying-key digest consumed by Phase 3. -/
def ProductionRom.checkVkAuth (prog : Array VmInstr) : Bool :=
  ProductionRom.checkVk prog &&
  checkAt prog 3624 (emitPhase1VkHash 3624 b2) &&
  checkAt prog 4463 (emitPhase1VkAuth 4463 b2)

namespace ObserveVk

private abbrev Mem := Nat → GoldilocksExt5
private abbrev cell (n : Nat) := GoldilocksExt5.embed (Goldilocks.ofNat n)
private abbrev handle (m : Mem) := (m Ram.B2_NEXT_H).c0.toNat
private abbrev stack (m : Mem) (sp : Nat) := m Ram.SP = cell sp

private theorem begin_dirty (lo : 10 ≤ sp) (hi : sp + 7 < 42)
    (code : CodeAt prog beginPc beginStream) :
    ExecLeadsP prog pubIo memSize tape beginPc (digestObserverPc+23)
      (fun s => s.r3 = Goldilocks.ofNat (digestObserverPc+23) ∧ stack s.mem (sp+1) ∧
        s.mem Ram.CH_DIRTY = cell 1)
      (fun s u => stack u.mem (sp+1) ∧
        MemAgreeOn (fun a => a ≠ Ram.SP ∧ a ≠ sp+1) s.mem u.mem) := by
  have cp := codeAt_append_left (codeAt_append_left code)
  have ct := codeAt_append_left (codeAt_append_right (codeAt_append_left code))
  have pop := codeAt_append_right (codeAt_append_right
    (codeAt_append_right (codeAt_append_right code)))
  intro fuel s hp ⟨ra,ss,dirty⟩ run
  obtain ⟨f,t,hf,ht,pt,mt,rt⟩ :=
    exec_emitPushRa_at (sp := sp+1) (retPc := digestObserverPc+23)
      (by unfold Ram.CALL_STACK_BASE; omega) (by unfold Ram.CALL_STACK_BASE; omega)
      cp fuel s hp ⟨ra,ss⟩ run
  obtain ⟨g,u,hg,hu,pu,⟨mu,_⟩,ru⟩ :=
    Initialize.exec_test (a := Ram.CH_DIRTY) (v := 1) (n := 1) (dst := beginPc+75)
      (by decide) (by decide) (by decide) (by decide) ct f t pt
      (by dsimp only; rw [mt, memWrite_ne (by unfold Ram.CH_DIRTY; omega),
        memWrite_ne (by decide), dirty]) rt
  obtain ⟨i,v,hi',hv,pv,mv,rv⟩ :=
    exec_emitPopRaAndRet_at (pc := beginPc+75) (sp := sp+1) (retPc := digestObserverPc+23)
      (by unfold Ram.CALL_STACK_BASE; omega) (by unfold Ram.CALL_STACK_BASE; omega)
      (by decide) pop g u pu
      ⟨by rw [mu, mt, memWrite_ne (by unfold Ram.SP; omega), memWrite_same],
       by rw [mu, mt, memWrite_same]; rfl⟩ ru
  refine ⟨i,v,by omega,by omega,pv,⟨?_,?_⟩,rv⟩
  · unfold stack
    rw [mv, memWrite_same]
  · intro a ha
    rw [mv, memWrite_ne ha.1, mu, mt, memWrite_ne ha.2, memWrite_ne ha.1]


private def saved (sp a : Nat) : Prop :=
  a ≠ Ram.SP ∧ a ≠ sp ∧ a ≠ sp+1 ∧ a ≠ Ram.CH_S0 ∧ a ≠ Ram.ARG0

/-- The two nested calls preserve the pointer to the sixteen key limbs
and return directly to the digest streamer when the challenger is dirty. -/
private theorem call_digest (lo : 10 ≤ sp) (hi : sp + 7 < 42)
    (caller : CodeAt prog 6582 main) (code : CodeAt prog digestObserverPc digestObserver)
    (beginCode : CodeAt prog beginPc beginStream) :
    ExecLeadsP prog pubIo memSize tape 6582 b2.pushDigPc
      (fun s => stack s.mem sp ∧ s.mem Ram.CH_DIRTY = cell 1)
      (fun s u => u.r3 = Goldilocks.ofNat (digestObserverPc+32) ∧ stack u.mem (sp+1) ∧
        u.mem sp = cell 6589 ∧ u.mem Ram.ARG0 = cell Hop3ProdRam.v7VkDig ∧
        MemAgreeOn (saved sp) s.mem u.mem) := by
  have imm := codeAt_append_left caller
  obtain ⟨set,jump⟩ := codeAt_split imm (n := 6) rfl
  unfold digestObserver at code
  obtain ⟨cp,c1⟩ := codeAt_split code (n := 14) rfl
  obtain ⟨save,c2⟩ := codeAt_split c1 (n := 9) rfl
  obtain ⟨copy,jal⟩ := codeAt_split save (n := 8) rfl
  intro fuel s hp ⟨ss,dirty⟩ run
  obtain ⟨f,t,hf,ht,pt,⟨mt,_⟩,rt⟩ :=
    Initialize.exec_set (a := Ram.ARG0) (v := Hop3ProdRam.v7VkDig)
      (by decide) set fuel s hp trivial run
  obtain ⟨g,u,hg,hu,pu,eu,ru⟩ := exec_jal (target := digestObserverPc)
    (by decide) (codeAt_head jump) f t pt trivial rt
  obtain ⟨i,v,hi',hv,pv,mv,rv⟩ := exec_emitPushRa_at (sp := sp) (retPc := 6589)
    lo (by unfold Ram.CALL_STACK_BASE; omega) cp g u pu
    ⟨by rw [eu],by rw [eu, mt, memWrite_ne (by decide)]; exact ss⟩ ru
  obtain ⟨j,w,hj,hw,pw,mw,rw'⟩ := Initialize.exec_copy (a := Ram.ARG0) (b := Ram.CH_S0)
    (by decide) (by decide) copy i v pv trivial rv
  obtain ⟨k,x,hk,hx,px,ex,rx⟩ := exec_jal (target := beginPc)
    (by decide) (codeAt_head jal) j w pw trivial rw'
  have mx : x.mem = w.mem := by rw [ex]
  have mu : u.mem = t.mem := by rw [eu]
  have sx : stack x.mem (sp+1) := by
    unfold stack
    rw [mx, mw, memWrite_ne (by decide), mv, memWrite_ne (by unfold Ram.SP; omega), memWrite_same]
  have dx : x.mem Ram.CH_DIRTY = cell 1 := by
    rw [mx, mw, memWrite_ne (by decide), mv, memWrite_ne (by unfold Ram.CH_DIRTY; omega),
      memWrite_ne (by decide), mu, mt, memWrite_ne (by decide), dirty]
  obtain ⟨l,y,hl,hy,py,⟨sy,fy⟩,ry⟩ :=
    begin_dirty lo hi beginCode k x px ⟨by rw [ex],sx,dx⟩ rx
  obtain ⟨n,z,hn,hz,pz,⟨ra,mz⟩,rz⟩ :=
    call_addr (pc := digestObserverPc+23) (src := Ram.CH_S0) (dst := b2.pushDigPc)
      (by decide) (by decide) (codeAt_append_left c2) l y py trivial ry
  refine ⟨n,z,by omega,by omega,pz,⟨ra,?_,?_,?_,?_⟩,rz⟩
  · unfold stack
    rw [mz, memWrite_ne (by decide)]
    exact sy
  · rw [mz, memWrite_ne (by unfold Ram.ARG0; omega), fy _ ⟨by unfold Ram.SP; omega,by omega⟩,
      mx, mw, memWrite_ne (by unfold Ram.CH_S0; omega), mv, memWrite_same]
  · rw [mz, memWrite_same, fy _ ⟨by decide,by unfold Ram.CH_S0; omega⟩,
      mx, mw, memWrite_same, mv, memWrite_ne (by unfold Ram.ARG0; omega),
      memWrite_ne (by decide), mu, mt, memWrite_same]
    rfl
  · intro a ha
    obtain ⟨spNe,slotNe,nextNe,tmpNe,argNe⟩ := ha
    rw [mz, memWrite_ne argNe, fy _ ⟨spNe,nextNe⟩, mx, mw, memWrite_ne tmpNe,
      mv, memWrite_ne slotNe, memWrite_ne spNe, mu, mt, memWrite_ne argNe]

private theorem app_saved (hi : sp + 7 < 42) {a : Nat} (ha : (a = 42 ∨ StdRam.APP_BASE ≤ a)) :
    saved sp a := by
  unfold saved Ram.SP Ram.CH_S0 Ram.ARG0
  unfold StdRam.APP_BASE at ha
  omega

private theorem digest_preserved {m n : Mem} {base : Nat}
    (agree : ∀ j, j < 16 → n (base + j) = m (base + j))
    (digest : DigestLimbsAt m base d) : DigestLimbsAt n base d := by
  intro i hi
  rw [agree _ (by omega), Nat.add_assoc base, agree _ (by omega)]
  exact digest i hi

private theorem outside (hi : sp + 7 < 42) (a : Nat)
    (ha : a = sp ∨ (76 ≤ a ∧ a ≤ 95)) (lo : 10 ≤ sp) :
    ¬ B2PushFootprint (sp+1) a := by
  have hw := safe (sp := sp+1) (a := a) (by omega)
    (by unfold kept Ram.CALL_STACK_BASE; omega)
  rintro (bad | bad | bad | bad | bad)
  · exact hw bad
  all_goals
    dsimp only [StdRam.S8, StdRam.S9, StdRam.S10, StdRam.S11] at bad
    omega


private theorem vk_pending (fri : FriParams) (d : Digest64) :
    (v7BatchInit (v7BatchSeedBytes 0 fri) d).inner.pending.data.toList =
      (batchPrefix fri).inner.pending.data.toList ++ d.toBytes.data.toList := by
  rw [← batchPrefix_next]
  change ((batchPrefix fri).inner.pending ++ pushDigest64 ByteArray.empty d).data.toList = _
  rw [ByteArray.data_append, Array.toList_append, pushDigest64_empty_eq_toBytes]

private theorem count_value {n : Nat} (hn : n ≤ Hop3ProdRam.maxCirc) :
    (fieldOfNat n : Goldilocks) = Goldilocks.ofNat n := by
  have values : ∀ i : Fin 33, (fieldOfNat i.val : Goldilocks) = Goldilocks.ofNat i.val := by
    decide +kernel
  exact values ⟨n, Nat.lt_succ_of_le hn⟩

/-- The first observation of the actual shape message directly follows
the verifying-key digest. -/
def withCount (sys : System Goldilocks Digest64) (d : Digest64) : V7BatchChState :=
  v7BatchChallenger.observe (v7BatchInit (v7BatchSeedBytes 0 sys.fri) d)
    (observeNat sys.circuits.size)

private theorem count_pending (hn : sys.circuits.size ≤ Hop3ProdRam.maxCirc) (d : Digest64) :
    (withCount sys d).inner.pending.data.toList =
      (v7BatchInit (v7BatchSeedBytes 0 sys.fri) d).inner.pending.data.toList ++
      Wire.encU64 sys.circuits.size := by
  let n := sys.circuits.size
  have small : sys.circuits.size < Goldilocks.order :=
    Nat.lt_of_le_of_lt hn (by decide)
  let c := v7BatchInit (v7BatchSeedBytes 0 sys.fri) d
  change (c.inner.pending ++ (fieldOfNat n : Goldilocks).pushBytes ByteArray.empty).data.toList = _
  rw [count_value hn, ByteArray.data_append, Array.toList_append]
  have enc := pushWord64_eq_append_encU64 ByteArray.empty (Goldilocks.ofNat n).val
  change ((Goldilocks.ofNat n).pushBytes ByteArray.empty).data.toList =
    [] ++ Wire.encU64 (Goldilocks.ofNat n).toNat at enc
  rw [enc, gl_toNat_ofNat_of_lt small, List.nil_append]

private theorem pending_length (fri : FriParams) (d : Digest64) :
    (v7BatchInit (v7BatchSeedBytes 0 fri) d).inner.pending.data.toList.length = 88 := by
  rw [vk_pending, pending_eq, List.length_append, Digest64.toBytes_length]
  rfl

end ObserveVk

/-- The state following these two observations is exactly the one used
to consume the remainder of the shape message. -/
theorem ObserveVk.shape_tail (sys : System Goldilocks Digest64) (d : Digest64) :
    v7BatchChallenger.observeAll (ObserveVk.withCount sys d) ((shapeMessage sys).drop 1) =
      v7BatchChallenger.observeAll (v7BatchInit (v7BatchSeedBytes 0 sys.fri) d)
        (shapeMessage sys) := by
  simp only [shapeMessage, ObserveVk.withCount, Challenger.observeAll,
    List.drop_succ_cons, List.drop_zero, List.foldl_cons]

namespace ObserveVk

private theorem stream_vk (lo : 10 ≤ sp) (hi : sp + 7 < 42)
    (sub : Hop3B2SubsCode prog b2) (caller : CodeAt prog 6582 main)
    (code : CodeAt prog digestObserverPc digestObserver)
    (beginCode : CodeAt prog beginPc beginStream) :
    ExecLeadsP prog pubIo memSize tape 6582 6589
      (fun s => stack s.mem sp ∧ DigestLimbsAt s.mem Hop3ProdRam.v7VkDig d ∧
        Hop3Phase3Absorbing tape s.mem fri (batchPrefix fri).inner.pending.data.toList ∧
        8 * (handle s.mem + 1664) + 8 < Goldilocks.order)
      (fun s u => stack u.mem sp ∧ handle u.mem ≤ handle s.mem + 1664 ∧
        Hop3Phase3Absorbing tape u.mem fri (v7BatchInit (v7BatchSeedBytes 0 fri) d).inner.pending.data.toList ∧
        MemAgreeOn (fun a => (a = 42 ∨ StdRam.APP_BASE ≤ a)) s.mem u.mem) := by
  intro fuel s hp ⟨ss,digest,state,budget⟩ run
  obtain ⟨f,t,hf,ht,pt,⟨ra,st,slot,arg,ft⟩,rt⟩ :=
    call_digest lo hi caller code beginCode fuel s hp ⟨ss,state.dirty⟩ run
  have digestT : DigestLimbsAt t.mem Hop3ProdRam.v7VkDig d :=
    digest_preserved (fun j _ => ft _ (app_saved hi (by
      unfold StdRam.APP_BASE Hop3ProdRam.v7VkDig
      omega))) digest
  have stream := unchanged (m' := t.mem) state.stream (fun a l h => ft _ (by
    unfold saved Ram.ARG0 Ram.SP Ram.CH_S0
    omega))
  have size : (observationPrefix fri ++ (batchPrefix fri).inner.pending.data.toList).length + 64 <
      2^32 := by
    rw [List.length_append, prefix_length, pending_eq]
    decide
  have ctr : t.mem Ram.B2_NEXT_H = s.mem Ram.B2_NEXT_H := ft _ (by
    unfold saved Ram.ARG0 Ram.SP Ram.CH_S0 Ram.B2_NEXT_H
    omega)
  obtain ⟨g,u,hg,hu,pu,⟨su,cost,buf,fu⟩,ru⟩ :=
    exec_subB2PushDigestLimbs (retPc := digestObserverPc+32) (sp := sp+1)
      (domId := 14) (base := Hop3ProdRam.v7VkDig) (d := d)
      (bs := observationPrefix fri ++ (batchPrefix fri).inner.pending.data.toList)
      (by decide) sub.pushDigOrd sub.pushUWOrd sub.pushBOrd sub.flushOrd sub.zeroOrd
      sub.feed8Ord sub.feed5Ord (by decide) (by unfold Ram.CALL_STACK_BASE; omega) hi
      size (fun i _ => not_b2PushFootprint_of_ge (by
        unfold StdRam.APP_BASE Hop3ProdRam.v7VkDig
        omega)) sub.cPushDig sub.cPushUW sub.cPushB sub.cFlush sub.cZero sub.cFeed8 sub.cFeed5
      f t pt ⟨ra,st,arg,by rw [ctr]; exact budget,digestT,stream⟩ rt
  have pop := codeAt_append_right (codeAt_append_right (codeAt_append_right code))
  obtain ⟨i,v,hi',hv,pv,mv,rv⟩ :=
    exec_emitPopRaAndRet_at (pc := digestObserverPc+32) (sp := sp) (retPc := 6589)
      lo (by unfold Ram.CALL_STACK_BASE; omega) (by decide) pop g u pu
      ⟨su,by rw [fu _ (outside hi _ (.inl rfl) lo), slot]; rfl⟩ ru
  have same (a : Nat) (h : 76 ≤ a ∧ a ≤ 95) : v.mem a = s.mem a := by
    rw [mv, memWrite_ne (by unfold Ram.SP; omega), fu _ (outside hi _ (.inr h) lo),
      ft _ (by unfold saved Ram.ARG0 Ram.SP Ram.CH_S0; omega)]
  refine ⟨i,v,by omega,by omega,pv,⟨?_,?_,?_,?_⟩,rv⟩
  · unfold stack
    rw [mv, memWrite_same]
  · unfold handle
    rw [mv, memWrite_ne (by decide)]
    rw [ctr] at cost
    exact cost
  · constructor
    · rw [same _ (by decide), state.absorb]
    · rw [same _ (by decide), state.squeeze]
    · rw [same _ (by decide), state.state]
    · rw [same _ (by decide), state.round]
    · rw [same _ (by decide), state.ctr]
    · rw [same _ (by decide), state.dirty]
    · rw [same _ (by decide), state.buffered]
    · rw [same _ (by decide), state.output]
    · rw [vk_pending, ← List.append_assoc]
      exact unchanged buf (fun a l _ => by rw [mv, memWrite_ne (by unfold Ram.SP; omega)])
  · intro a ha
    rw [mv, memWrite_ne (by unfold StdRam.APP_BASE at ha; unfold Ram.SP; omega),
      fu _ (VkSaved.not_push ha), ft _ (app_saved hi ha)]

end ObserveVk

/-- A dirty challenger tail-calls the word streamer after loading an
addressed value. The proof records both the exact appended bytes and the
preservation of all application cells for the next shape observation. -/
theorem exec_observe_addr {addr value : Nat} {seen : List UInt8}
    (lo : 10 ≤ sp) (hi : sp + 5 < 42)
    (sub : Hop3B2SubsCode prog b2) (obs : CodeAt prog observePc observeVal)
    (caller : CodeAt prog pc (emitB2PushValAddr addr observePc))
    (ord : pc+9 < Goldilocks.order) (atOrd : addr < Goldilocks.order)
    (small : value < Goldilocks.order) (len : 72 + seen.length + 8 < 2^32) :
    ExecLeadsP prog pubIo memSize tape pc (pc+9)
      (fun s => s.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        (s.mem addr).c0 = Goldilocks.ofNat value ∧ Hop3Phase3Absorbing tape s.mem fri seen ∧
        8 * ((s.mem Ram.B2_NEXT_H).c0.toNat + 208) + 8 < Goldilocks.order)
      (fun s u => u.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        (u.mem Ram.B2_NEXT_H).c0.toNat ≤ (s.mem Ram.B2_NEXT_H).c0.toNat + 208 ∧
        Hop3Phase3Absorbing tape u.mem fri (seen ++ Wire.encU64 value) ∧
        MemAgreeOn (fun a => (a = 42 ∨ StdRam.APP_BASE ≤ a)) s.mem u.mem) := by
  intro fuel s hp ⟨ss,read,state,budget⟩ run
  obtain ⟨f,t,hf,ht,pt,⟨ra,mt⟩,rt⟩ := call_addr atOrd (by decide) caller fuel s hp trivial run
  rw [read] at mt
  obtain ⟨g,u,hg,hu,pu,⟨mu,r3⟩,ru⟩ :=
    dirty_test (dirty := 1) (by decide) (codeAt_append_left obs) f t pt
      (by dsimp only; rw [mt, memWrite_ne (by decide), state.dirty]) rt
  obtain ⟨i,v,hi',hv,pv,ev,rv⟩ := exec_jmp (target := b2.pushValPc) (by decide)
    (codeAt_head (codeAt_append_right obs)) g u pu trivial ru
  obtain ⟨j,w,hj,hw,pw,⟨sw,cost,state',frame⟩,rw'⟩ :=
    apply_value lo hi sub ord small len state i v pv
      ⟨by rw [ev,r3,ra], by rw [ev,mu,mt],ss,budget⟩ rv
  exact ⟨j,w,by omega,by omega,pw,
    ⟨sw,cost,state',fun a ha => frame a (kept_app ha)⟩,rw'⟩

open ObserveVk

private theorem push_room {x y : Nat} (room : 8 * (x + 1872) + 8 < Goldilocks.order)
    (cost : y ≤ x + 1664) : 8 * (y + 208) + 8 < Goldilocks.order := by
  have le : y + 208 ≤ x + 1872 := calc
    _ ≤ x + 1664 + 208 := Nat.add_le_add_right cost _
    _ = _ := Nat.add_assoc x 1664 208
  exact Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_left 8 le) 8) room

/-- Consume the key digest and the first shape observation. The key pointer
is the fixed address 240 and the count is read from the decoded system. -/
theorem ProductionRom.observe_vk (ok : ProductionRom.checkVk prog = true)
    (lo : Ram.CALL_STACK_BASE ≤ sp) (hi : sp + 7 < Ram.CALL_STACK_BASE + 32) :
    ExecLeadsP prog pubIo hop3Cdhz25ProdConfig.memSize tape 6582 6598
      (fun s => s.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        Hop3Phase1MemInv s.mem sys vkMeta ∧ DigestLimbsAt s.mem Hop3ProdRam.v7VkDig d ∧
        Hop3Phase3Absorbing tape s.mem sys.fri (batchPrefix sys.fri).inner.pending.data.toList ∧
        8 * ((s.mem Ram.B2_NEXT_H).c0.toNat + 1872) + 8 < Goldilocks.order)
      (fun s u => u.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        (u.mem Ram.B2_NEXT_H).c0.toNat ≤ (s.mem Ram.B2_NEXT_H).c0.toNat + 1872 ∧
        Hop3Phase3Absorbing tape u.mem sys.fri (withCount sys d).inner.pending.data.toList ∧
        MemAgreeOn (fun a => (a = 42 ∨ StdRam.APP_BASE ≤ a)) s.mem u.mem) := by
  simp only [ProductionRom.checkVk, ProductionRom.checkObserve, Bool.and_eq_true, checkAt_iff] at ok
  obtain ⟨⟨⟨⟨⟨⟨base,_⟩,obs⟩,beginCode⟩,_⟩,caller⟩,code⟩ := ok
  obtain ⟨_,_,_,_,_,sub,_⟩ := ProductionRom.checked base
  intro fuel s hp ⟨ss,p1,vk,state,budget⟩ run
  have first : 8 * ((s.mem Ram.B2_NEXT_H).c0.toNat + 1664) + 8 < Goldilocks.order :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_right
      (Nat.mul_le_mul_left 8 (Nat.add_le_add_left (by decide : 1664 ≤ 1872) _)) 8) budget
  obtain ⟨f,t,hf,ht,pt,⟨st,cost,observed,frame⟩,rt⟩ :=
    stream_vk (fri := sys.fri) (d := d) lo hi sub caller code beginCode
      fuel s hp ⟨ss,vk,state,first⟩ run
  have count : (t.mem Hop3ProdRam.nCirc).c0 = Goldilocks.ofNat sys.circuits.size := by
    rw [frame _ (by decide), p1.mem_nCirc]
    rfl
  have length := pending_length sys.fri d
  obtain ⟨g,u,hg,hu,pu,⟨su,spent,full,fu⟩,ru⟩ :=
    exec_observe_addr (pc := 6589) (addr := Hop3ProdRam.nCirc) (value := sys.circuits.size)
      (fri := sys.fri) (seen := (v7BatchInit (v7BatchSeedBytes 0 sys.fri) d).inner.pending.data.toList)
      lo (by unfold Ram.CALL_STACK_BASE at hi; omega) sub obs (codeAt_append_right caller)
      (by decide) (by decide) (Nat.lt_of_le_of_lt p1.ncirc_le (by decide)) (by rw [length]; decide)
      f t pt ⟨st,count,observed,push_room budget cost⟩ rt
  refine ⟨g,u,hg.trans hf,ht.trans hu,pu,⟨su,?_,?_,memAgreeOn_trans frame fu⟩,ru⟩
  · exact spent.trans ((Nat.add_le_add_right cost _).trans (Nat.le_of_eq (Nat.add_assoc _ 1664 208)))
  · rw [count_pending p1.ncirc_le]
    exact full

/-- The packed message has 96 pending bytes. The stream includes the
72-byte prefix, so the second block holds precisely five full words. -/
theorem ObserveVk.buffer {m : Nat → GoldilocksExt5}
    (p1 : Hop3Phase1MemInv m sys vkMeta)
    (state : Hop3Phase3Absorbing tape m sys.fri (withCount sys d).inner.pending.data.toList) :
    (withCount sys d).inner.pending.data.toList =
      ((Wire.encU64 5 ++ Wire.encU64 1) ++ Wire.encU64 3) ++ d.toBytes.data.toList ++
        Wire.encU64 sys.circuits.size ∧
    (withCount sys d).inner.pending.size = 96 ∧
    m Ram.BLK_TOTAL_BYTES = GoldilocksExt5.embed (Goldilocks.ofNat 168) ∧
    m Ram.BLK_IS_FIRST = GoldilocksExt5.embed (Goldilocks.ofNat 0) ∧
    m Ram.BLK_WORD_IDX = GoldilocksExt5.embed (Goldilocks.ofNat 5) ∧
    m Ram.BLK_BYTE_IN_WORD = GoldilocksExt5.embed (Goldilocks.ofNat 0) := by
  have len : (withCount sys d).inner.pending.data.toList.length = 96 := by
    rw [count_pending p1.ncirc_le, List.length_append, pending_length]
    rfl
  have total : (observationPrefix sys.fri ++ (withCount sys d).inner.pending.data.toList).length =
      168 := by rw [List.length_append, prefix_length, len]
  obtain ⟨_, _, hbytes, first, _, index, byte, _⟩ := state.stream
  rw [total] at hbytes first index byte
  refine ⟨?_,?_,hbytes,first,index,byte⟩
  · rw [count_pending p1.ncirc_le, vk_pending, pending_eq]
  · rw [Array.length_toList] at len
    exact len

/-- Application frame passed through the claim decoder, seed initialization
and all observations preceding the circuit loop. -/
def ObserveVk.frame (a : Nat) : Prop :=
  (a = 42 ∨ StdRam.APP_BASE ≤ a) ∧ a < Hop3ProdRam.hdrActive ∧
    a ≠ Hop3ProdRam.nShards ∧ a ≠ Hop3ProdRam.nMsgs ∧ a ≠ Hop3ProdRam.totalClaims ∧
    ¬ (Hop3ProdRam.tBase ≤ a ∧ a < Hop3ProdRam.tBase + 10) ∧ phase3SeedFrame a

private theorem frame_digest {m n : Nat → GoldilocksExt5}
    (app : MemAgreeOn ObserveVk.frame m n) (vk : DigestLimbsAt m Hop3ProdRam.v7VkDig d) :
    DigestLimbsAt n Hop3ProdRam.v7VkDig d := by
  apply digest_preserved _ vk
  intro j hj
  apply app
  unfold ObserveVk.frame phase3SeedFrame StdRam.APP_BASE Hop3ProdRam.v7VkDig Hop3ProdRam.hdrActive
    Hop3ProdRam.nShards Hop3ProdRam.nMsgs Hop3ProdRam.totalClaims Hop3ProdRam.totalClaimVals Hop3ProdRam.tBase
    Ram.ARG0 Ram.ARG3 Hop3ProdRam.seedBytes Hop3ProdRam.constX
  omega

private theorem room_left {x a b : Nat} (room : 8 * (x + (a+b)) + 8 < Goldilocks.order) :
    8 * (x + a) + 8 < Goldilocks.order :=
  Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_left 8
    (Nat.add_le_add_left (Nat.le_add_right a b) x)) 8) room

private theorem room_right {x y a b : Nat}
    (room : 8 * (x + (a+b)) + 8 < Goldilocks.order) (used : y ≤ x + a) :
    8 * (y + b) + 8 < Goldilocks.order :=
  Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_left 8
    ((Nat.add_le_add_right used b).trans (Nat.le_of_eq (Nat.add_assoc x a b)))) 8) room

private theorem total_bound {x y z a b : Nat} (first : y ≤ x + a) (last : z ≤ y + b) :
    z ≤ x + (a + b) :=
  last.trans ((Nat.add_le_add_right first b).trans (Nat.le_of_eq (Nat.add_assoc x a b)))

/-- Compose the complete checked Phase 2 and initializer with the key
observation. The limbs at entry survive the writes into seed and scratch RAM. -/
theorem ProductionRom.through_vk_with_tables (ok : ProductionRom.checkVk prog = true)
    (lo : Ram.CALL_STACK_BASE ≤ sp) (hi : sp + 8 < Ram.CALL_STACK_BASE + 32) :
    ExecLeadsP prog pubIo hop3Cdhz25ProdConfig.memSize tape ProductionRom.start 6598
      (fun s =>
        s.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        8 * ((s.mem Ram.B2_NEXT_H).c0.toNat + 141934) + 8 < Goldilocks.order ∧
        Hop3Phase1MemInv s.mem sys vkMeta ∧ DigestLimbsAt s.mem Hop3ProdRam.pubClaimDig claimDig ∧
        DigestLimbsAt s.mem Hop3ProdRam.v7VkDig d)
      (fun s u =>
        ∃ pre : BatchPreamble Goldilocks Digest64,
          Hop3Phase2ClaimsAt u.mem pre.headers ∧
          Hop3Phase2MessagesAt u.mem pre.messages ∧
          Hop3Phase2MemInv u.mem sys pre ∧ Hop3Phase1MemInv u.mem sys vkMeta ∧
          Admissible.fixedActiveOk sys pre = true ∧
          v7ClaimDigest64 (flattenShardClaims pre.headers) = claimDig ∧
          DigestLimbsAt u.mem Hop3ProdRam.v7VkDig d ∧
          u.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
          Hop3Phase3Absorbing tape u.mem sys.fri (withCount sys d).inner.pending.data.toList ∧
          (u.mem Ram.B2_NEXT_H).c0.toNat ≤ (s.mem Ram.B2_NEXT_H).c0.toNat + 141934 ∧
          MemAgreeOn ObserveVk.frame s.mem u.mem) := by
  have base := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1
  intro fuel s hp ⟨ss,budget,input,claim,vk⟩ run
  obtain ⟨f,t,hf,ht,pt,⟨pre,rows,tables,p2,p1,active,auth,st,started,cost,ft⟩,rt⟩ :=
    ProductionRom.through_observations_with_tables (sys := sys) (vkMeta := vkMeta) (claimDig := claimDig)
      base lo hi fuel s hp ⟨ss,room_left (a := 140062) (b := 1872) budget,input,claim⟩ run
  have vt := frame_digest ft vk
  obtain ⟨g,u,hg,hu,pu,⟨su,used,observed,fu⟩,ru⟩ :=
    ProductionRom.observe_vk (sys := sys) (vkMeta := vkMeta) (d := d)
      ok lo (by omega) f t pt ⟨st,p1,vt,started,room_right (b := 1872) budget cost⟩ rt
  have preserve : MemAgreeOn (fun a => (a = 42 ∨ StdRam.APP_BASE ≤ a) ∧ phase3SeedFrame a) t.mem u.mem :=
    fun a ha => fu a ha.1
  have app : MemAgreeOn ObserveVk.frame s.mem u.mem := fun a ha => (fu a ha.1).trans (ft a ha)
  exact ⟨g,u,hg.trans hf,ht.trans hu,pu,
    ⟨pre,ProductionRom.keep_claims preserve rows,ProductionRom.keep_messages preserve tables,
      phase3_frame_phase2 preserve p2,
      phase3_frame_phase1 preserve p1,active,auth,
      frame_digest app vk,su,observed,total_bound cost used,app⟩,ru⟩

/-- The earlier postcondition follows by projecting away the claim index tables. -/
theorem ProductionRom.through_vk (ok : ProductionRom.checkVk prog = true)
    (lo : Ram.CALL_STACK_BASE ≤ sp) (hi : sp + 8 < Ram.CALL_STACK_BASE + 32) :
    ExecLeadsP prog pubIo hop3Cdhz25ProdConfig.memSize tape ProductionRom.start 6598
      (fun s =>
        s.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        8 * ((s.mem Ram.B2_NEXT_H).c0.toNat + 141934) + 8 < Goldilocks.order ∧
        Hop3Phase1MemInv s.mem sys vkMeta ∧ DigestLimbsAt s.mem Hop3ProdRam.pubClaimDig claimDig ∧
        DigestLimbsAt s.mem Hop3ProdRam.v7VkDig d)
      (fun s u =>
        ∃ pre : BatchPreamble Goldilocks Digest64,
          Hop3Phase2MessagesAt u.mem pre.messages ∧
          Hop3Phase2MemInv u.mem sys pre ∧ Hop3Phase1MemInv u.mem sys vkMeta ∧
          Admissible.fixedActiveOk sys pre = true ∧
          v7ClaimDigest64 (flattenShardClaims pre.headers) = claimDig ∧
          DigestLimbsAt u.mem Hop3ProdRam.v7VkDig d ∧
          u.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
          Hop3Phase3Absorbing tape u.mem sys.fri (withCount sys d).inner.pending.data.toList ∧
          (u.mem Ram.B2_NEXT_H).c0.toNat ≤ (s.mem Ram.B2_NEXT_H).c0.toNat + 141934 ∧
          MemAgreeOn ObserveVk.frame s.mem u.mem) := by
  intro fuel s hp init run
  obtain ⟨f, t, hf, ht, pt, ⟨pre, _, post⟩, rt⟩ :=
    ProductionRom.through_vk_with_tables (sys := sys) (vkMeta := vkMeta) (claimDig := claimDig) (d := d) ok lo hi fuel s hp init run
  exact ⟨f, t, hf, ht, pt, ⟨pre, post⟩, rt⟩

/-- Phase 1 writes the key digest but preserves the two adjacent public
digest buffers. -/
def ObserveVk.authFrame (a : Nat) : Prop :=
  ObserveVk.frame a ∧ ¬ (Hop3ProdRam.v7VkDig ≤ a ∧ a < Hop3ProdRam.v7VkDig + 16)

private theorem claim_saved {a : Nat}
    (lo : Hop3ProdRam.pubClaimDig ≤ a) (hi : a < Hop3ProdRam.pubClaimDig + 16) :
    ObserveVk.authFrame a := by
  unfold ObserveVk.authFrame ObserveVk.frame phase3SeedFrame StdRam.APP_BASE
    Hop3ProdRam.v7VkDig Hop3ProdRam.hdrActive Hop3ProdRam.nShards Hop3ProdRam.nMsgs
    Hop3ProdRam.totalClaims Hop3ProdRam.totalClaimVals Hop3ProdRam.tBase Ram.ARG0 Ram.ARG3 Hop3ProdRam.seedBytes
    Hop3ProdRam.constX
  unfold Hop3ProdRam.pubClaimDig at lo hi
  omega

private theorem inner_saved {a : Nat}
    (lo : Hop3ProdRam.pubInnerVk ≤ a) (hi : a < Hop3ProdRam.pubInnerVk + 16) :
    ObserveVk.authFrame a := by
  unfold ObserveVk.authFrame ObserveVk.frame phase3SeedFrame StdRam.APP_BASE
    Hop3ProdRam.v7VkDig Hop3ProdRam.hdrActive Hop3ProdRam.nShards Hop3ProdRam.nMsgs
    Hop3ProdRam.totalClaims Hop3ProdRam.totalClaimVals Hop3ProdRam.tBase Ram.ARG0 Ram.ARG3 Hop3ProdRam.seedBytes
    Hop3ProdRam.constX
  unfold Hop3ProdRam.pubInnerVk at lo hi
  omega

/-- Handle allowance for key hashing, authentication, Phase 2, seed
initialization and the observations through the circuit count. -/
def ObserveVk.handleBudget (circuits : Nat) : Nat :=
  (28000 + circuits * vhCircHandleBudget) + 141934

/-- Start where the production program computes its verifying-key
digest. The accepting run authenticates the key and the public claims.
The transcript absorbs the computed key digest. The separate public
authentication digest still binds the key. The loop over individual circuits begins next. -/
theorem ProductionRom.through_vk_auth_with_tables {innerVk : Digest64}
    (ok : ProductionRom.checkVkAuth prog = true)
    (lo : Ram.CALL_STACK_BASE ≤ sp) (hi : sp + 8 < Ram.CALL_STACK_BASE + 32) :
    ExecLeadsP prog pubIo hop3Cdhz25ProdConfig.memSize tape 3624 6598
      (fun s =>
        s.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        8 * ((s.mem Ram.B2_NEXT_H).c0.toNat + handleBudget sys.circuits.size) + 8 <
          Goldilocks.order ∧
        Hop3Phase1MemInv s.mem sys vkMeta ∧
        DigestLimbsAt s.mem Hop3ProdRam.pubInnerVk innerVk ∧
        DigestLimbsAt s.mem Hop3ProdRam.pubClaimDig claimDig)
      (fun s u =>
        ∃ pre : BatchPreamble Goldilocks Digest64,
          Hop3Phase2ClaimsAt u.mem pre.headers ∧
          Hop3Phase2MessagesAt u.mem pre.messages ∧
          Hop3Phase2MemInv u.mem sys pre ∧ Hop3Phase1MemInv u.mem sys vkMeta ∧
          Admissible.fixedActiveOk sys pre = true ∧
          v7VkAuthDigest64 sys vkMeta = innerVk ∧
          v7ClaimDigest64 (flattenShardClaims pre.headers) = claimDig ∧
          DigestLimbsAt u.mem Hop3ProdRam.pubInnerVk innerVk ∧
          DigestLimbsAt u.mem Hop3ProdRam.pubClaimDig claimDig ∧
          DigestLimbsAt u.mem Hop3ProdRam.v7VkDig (v7VkDigest64 sys vkMeta) ∧
          u.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
          Hop3Phase3Absorbing tape u.mem sys.fri
            (withCount sys (v7VkDigest64 sys vkMeta)).inner.pending.data.toList ∧
          u.mem Ram.BLK_TOTAL_BYTES = GoldilocksExt5.embed (Goldilocks.ofNat 168) ∧
          u.mem Ram.BLK_WORD_IDX = GoldilocksExt5.embed (Goldilocks.ofNat 5) ∧
          u.mem Ram.BLK_BYTE_IN_WORD = GoldilocksExt5.embed (Goldilocks.ofNat 0) ∧
          (u.mem Ram.B2_NEXT_H).c0.toNat ≤ (s.mem Ram.B2_NEXT_H).c0.toNat +
            handleBudget sys.circuits.size ∧
          MemAgreeOn ObserveVk.authFrame s.mem u.mem) := by
  simp only [ProductionRom.checkVkAuth, Bool.and_eq_true, checkAt_iff] at ok
  obtain ⟨⟨vkCheck, hash⟩, auth⟩ := ok
  have checks := vkCheck
  simp only [ProductionRom.checkVk, ProductionRom.checkObserve, Bool.and_eq_true] at checks
  obtain ⟨_,_,_,_,_,sub,_⟩ := ProductionRom.checked checks.1.1.1.1.1.1
  intro fuel s hp ⟨ss,budget,input,inner,claim⟩ run
  unfold handleBudget at budget
  have room := room_left budget
  rw [← Nat.add_assoc] at room
  obtain ⟨f,t,hf,ht,pt,⟨authOk,digest,p1,st,cost,ft⟩,rt⟩ :=
    exec_emitPhase1VkHashAndAuth (pc := 3624) (sp := sp) (sys := sys) (vkMeta := vkMeta)
      (innerVk := innerVk) (by decide) lo (by omega) sub hash auth
      fuel s hp ⟨ss,room,input,inner⟩ run
  rw [Nat.add_assoc] at cost
  have app : MemAgreeOn ObserveVk.authFrame s.mem t.mem := by
    intro a ha
    exact ft a ⟨⟨ha.1.1,ha.1.2.2.2.2.2.1⟩,ha.2⟩
  have claimT : DigestLimbsAt t.mem Hop3ProdRam.pubClaimDig claimDig :=
    digest_preserved (fun j hj => app _ (claim_saved (by omega) (by omega))) claim
  obtain ⟨g,u,hg,hu,pu,⟨pre,rows,tables,p2,p1',active,claimOk,dig,su,observed,used,fu⟩,ru⟩ :=
    ProductionRom.through_vk_with_tables (sys := sys) (vkMeta := vkMeta) (claimDig := claimDig)
      (d := v7VkDigest64 sys vkMeta) vkCheck lo hi f t pt
      ⟨st,room_right budget cost,p1,claimT,digest⟩ rt
  have frame : MemAgreeOn ObserveVk.authFrame s.mem u.mem :=
    fun a ha => (fu a ha.1).trans (app a ha)
  obtain ⟨_,_,total,_,words,offset⟩ := ObserveVk.buffer p1' observed
  exact ⟨g,u,hg.trans hf,ht.trans hu,pu,
    ⟨pre,rows,tables,p2,p1',active,authOk,claimOk,
      digest_preserved (fun j hj => frame _ (inner_saved (by omega) (by omega))) inner,
      digest_preserved (fun j hj => frame _ (claim_saved (by omega) (by omega))) claim,
      dig,su,observed,total,words,offset,total_bound cost used,frame⟩,ru⟩

/-- The earlier postcondition follows by projecting away the claim index tables. -/
theorem ProductionRom.through_vk_auth {innerVk : Digest64}
    (ok : ProductionRom.checkVkAuth prog = true)
    (lo : Ram.CALL_STACK_BASE ≤ sp) (hi : sp + 8 < Ram.CALL_STACK_BASE + 32) :
    ExecLeadsP prog pubIo hop3Cdhz25ProdConfig.memSize tape 3624 6598
      (fun s =>
        s.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        8 * ((s.mem Ram.B2_NEXT_H).c0.toNat + handleBudget sys.circuits.size) + 8 <
          Goldilocks.order ∧
        Hop3Phase1MemInv s.mem sys vkMeta ∧
        DigestLimbsAt s.mem Hop3ProdRam.pubInnerVk innerVk ∧
        DigestLimbsAt s.mem Hop3ProdRam.pubClaimDig claimDig)
      (fun s u =>
        ∃ pre : BatchPreamble Goldilocks Digest64,
          Hop3Phase2MessagesAt u.mem pre.messages ∧
          Hop3Phase2MemInv u.mem sys pre ∧ Hop3Phase1MemInv u.mem sys vkMeta ∧
          Admissible.fixedActiveOk sys pre = true ∧
          v7VkAuthDigest64 sys vkMeta = innerVk ∧
          v7ClaimDigest64 (flattenShardClaims pre.headers) = claimDig ∧
          DigestLimbsAt u.mem Hop3ProdRam.pubInnerVk innerVk ∧
          DigestLimbsAt u.mem Hop3ProdRam.pubClaimDig claimDig ∧
          DigestLimbsAt u.mem Hop3ProdRam.v7VkDig (v7VkDigest64 sys vkMeta) ∧
          u.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
          Hop3Phase3Absorbing tape u.mem sys.fri
            (withCount sys (v7VkDigest64 sys vkMeta)).inner.pending.data.toList ∧
          u.mem Ram.BLK_TOTAL_BYTES = GoldilocksExt5.embed (Goldilocks.ofNat 168) ∧
          u.mem Ram.BLK_WORD_IDX = GoldilocksExt5.embed (Goldilocks.ofNat 5) ∧
          u.mem Ram.BLK_BYTE_IN_WORD = GoldilocksExt5.embed (Goldilocks.ofNat 0) ∧
          (u.mem Ram.B2_NEXT_H).c0.toNat ≤ (s.mem Ram.B2_NEXT_H).c0.toNat +
            handleBudget sys.circuits.size ∧
          MemAgreeOn ObserveVk.authFrame s.mem u.mem) := by
  intro fuel s hp init run
  obtain ⟨f, t, hf, ht, pt, ⟨pre, _, post⟩, rt⟩ :=
    ProductionRom.through_vk_auth_with_tables (sys := sys) (vkMeta := vkMeta) (claimDig := claimDig)
      (innerVk := innerVk) ok lo hi fuel s hp init run
  exact ⟨f, t, hf, ht, pt, ⟨pre, post⟩, rt⟩

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.ObserveVk.shape_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ObserveVk.shape_tail

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.exec_observe_addr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exec_observe_addr

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.observe_vk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProductionRom.observe_vk

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.ObserveVk.buffer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ObserveVk.buffer

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.through_vk_with_tables' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProductionRom.through_vk_with_tables

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.through_vk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProductionRom.through_vk

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.through_vk_auth_with_tables' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProductionRom.through_vk_auth_with_tables

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.through_vk_auth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProductionRom.through_vk_auth

end Cryptix.CertiWHIR.Exec.Hop3Rom
